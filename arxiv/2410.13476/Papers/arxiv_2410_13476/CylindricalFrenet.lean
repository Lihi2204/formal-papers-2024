module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Dinkova, R. P. Encheva, A. A. Ali,
   "Focal Curves of Closed Toroidal Curves", arXiv:2410.13476 (v1),
   https://arxiv.org/abs/2410.13476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13476.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Frenet–Serret Invariants and Moving Frame of Cylindrical Curves

This module formalizes Sections 3 and 4 (Theorem 3.1 and Theorem 4.1) of Dinkova, Encheva, and
Ali (`arXiv:2410.13476v1`), expressing the Frenet curvature $\varkappa_\gamma$, Frenet torsion
$\tau_\gamma$, and Frenet–Serret frame $(T_\gamma, N_\gamma, B_\gamma)$ of a cylindrical space
curve $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ in terms of the base plane curve $\alpha$, its
signed curvature $K$, its speed $\dot{s} = \|\dot{\alpha}\|$, and the height function $f$. It
also provides explicit counterexamples on a circle demonstrating two typographical errors in Eqs.
`(9)` and `(11)` of Theorem 4.1.

## Main declarations

- `Papers.arxiv_2410_13476.deriv_cylindricalCurve_ne_zero`,
  `Papers.arxiv_2410_13476.curveNormalAccel_cylindricalCurve_ne_zero`: regularity and
  non-vanishing normal acceleration of $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$.
- `Papers.arxiv_2410_13476.frenetCurvature_cylindricalCurve`,
  `Papers.arxiv_2410_13476.frenetCurvature_cylindricalCurve_curvature`,
  `Papers.arxiv_2410_13476.frenetTorsion_cylindricalCurve`: Theorem 3.1 (Georgiev–Encheva–Dinkova
  2015, Eqs. `(6)` and `(7)`).
- `Papers.arxiv_2410_13476.curveTangent_cylindricalCurve`,
  `Papers.arxiv_2410_13476.principalNormal_cylindricalCurve`,
  `Papers.arxiv_2410_13476.curveBinormal_cylindricalCurve`: Theorem 4.1
  (`\label{frenet frame via base curve}`, Eqs. `(9)`–`(11)`, with repaired numerators in Eqs.
  `(9)` and `(11)`).
- `Papers.arxiv_2410_13476.erratum_eq_T_counterexample`,
  `Papers.arxiv_2410_13476.erratum_eq_B_counterexample`: circle counterexamples proving that the
  literal printed numerators in Eqs. `(9)` and `(11)` are invalid.

## Source correspondence

- Section 3 (`\label{sec:level5}`, Eqs. `\eqref{GENC}`–`\eqref{GENT}`):
  `frenetCurvature_cylindricalCurve`, `frenetCurvature_cylindricalCurve_curvature`,
  `frenetTorsion_cylindricalCurve`.
- Section 4 (`\label{frenet frame via base curve}`, Eqs. `\eqref{T}`–`\eqref{B}`):
  `curveTangent_cylindricalCurve`, `principalNormal_cylindricalCurve`,
  `curveBinormal_cylindricalCurve`.

## Formalization Notes

Two typographical errors in Theorem 4.1 are repaired and
demonstrated by explicit counterexamples (`erratum_eq_T_counterexample`,
`erratum_eq_B_counterexample`):
1. In Eq. `(9)` (`\eqref{T}`), the numerator prints the scalar speed $\dot{s}$ in place of the
   velocity vector $\dot{\alpha}$.
2. In Eq. `(11)` (`\eqref{B}`), the $\vec{e}_3$-coefficient in the numerator prints
   $\dot{s}^6 K^2$ in place of $\dot{s}^3 K$.
-/

public section

open Filter Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2410_13476

/-! ### Regularity and Non-Vanishing Normal Acceleration -/

/-- A cylindrical curve $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ over a regular plane curve $\alpha$
is regular ($\dot{\gamma}(t) \neq 0$). -/
theorem deriv_cylindricalCurve_ne_zero {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hf : DifferentiableAt ℝ f t) (hreg : deriv α t ≠ 0) :
    deriv (cylindricalCurve α f) t ≠ 0 := by
  intro h0
  have hp := congrArg projPlane h0
  rw [deriv_cylindricalCurve hα hf, projPlane_add, projPlane_embedPlane, projPlane_smul,
    projPlane_e3, smul_zero, add_zero, projPlane_zero] at hp
  exact hreg hp

/-- If $\alpha$ is $C^2$ at $t$ with $\dot{\alpha}(t) \neq 0$ and nonzero planar signed curvature
$K(t) \neq 0$, and $f$ is $C^2$ at $t$, then the cylindrical curve $\gamma(t) = \alpha(t) +
f(t)\vec{e}_3$ has non-vanishing normal acceleration $(\ddot{\gamma}(t))^\perp \neq 0$. -/
theorem curveNormalAccel_cylindricalCurve_ne_zero {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ}
    {t : ℝ} (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0)
    (hK : EuclideanGeometry.planarSignedCurvature α t ≠ 0) :
    InnerProductGeometry.curveNormalAccel (cylindricalCurve α f) t ≠ 0 := by
  have hdα : DifferentiableAt ℝ α t := hα.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f t := hf.differentiableAt (by norm_num)
  rw [InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero
    (deriv_cylindricalCurve_ne_zero hdα hdf hreg)]
  intro h0
  have hc2 := congrFun (congrArg ofLp h0) 2
  change toLp 2 (ofLp (deriv (cylindricalCurve α f) t) ⨯₃
    ofLp (deriv (deriv (cylindricalCurve α f)) t)) 2 = 0 at hc2
  rw [cross_cylindrical_deriv hα hf, inner_deriv_deriv_rot90_eq_norm_cube_mul_curvature hreg] at hc2
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_apply_two, mul_one,
    embedPlane_apply_two, sub_zero] at hc2
  exact mul_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg)) hK hc2

/-! ### Theorem 3.1: Curvature and Torsion of a Cylindrical Curve -/

/-- Theorem 3.1, Eq. `(6)` (`\eqref{GENC}`, Georgiev–Encheva–Dinkova 2015): Frenet curvature of
$\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ in terms of $\dot{\alpha}, \ddot{\alpha}, \dot{f},
\ddot{f}$. -/
theorem frenetCurvature_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (_hreg : deriv α t ≠ 0) :
    InnerProductGeometry.frenetCurvature (cylindricalCurve α f) t =
      Real.sqrt (⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ ^ 2 +
        ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2) /
      (Real.sqrt (‖deriv α t‖ ^ 2 + deriv f t ^ 2)) ^ 3 := by
  have hdα : DifferentiableAt ℝ α t := hα.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f t := hf.differentiableAt (by norm_num)
  rw [InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq_cross_cylindrical_deriv hα hf,
    norm_deriv_cylindricalCurve hdα hdf]

/-- Curvature-parameterized form of Theorem 3.1, Eq. `(6)` (`\eqref{GENC}`), replacing
$\langle \ddot{\alpha}, J\dot{\alpha}\rangle^2$ with $\dot{s}^6 K^2$. -/
theorem frenetCurvature_cylindricalCurve_curvature {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ}
    {t : ℝ} (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0) :
    InnerProductGeometry.frenetCurvature (cylindricalCurve α f) t =
      Real.sqrt (‖deriv α t‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α t ^ 2 +
        ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2) /
      (Real.sqrt (‖deriv α t‖ ^ 2 + deriv f t ^ 2)) ^ 3 := by
  rw [frenetCurvature_cylindricalCurve hα hf hreg,
    inner_deriv_deriv_rot90_eq_norm_cube_mul_curvature hreg]
  congr 2
  ring

/-- Theorem 3.1, Eq. `(7)` (`\eqref{GENT}`, Georgiev–Encheva–Dinkova 2015): Frenet torsion of
$\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ in terms of $\alpha, f$ and their derivatives up to third
order. -/
theorem frenetTorsion_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hf : ContDiffAt ℝ 3 f t) (hreg : deriv α t ≠ 0)
    (hK : EuclideanGeometry.planarSignedCurvature α t ≠ 0) :
    InnerProductGeometry.frenetTorsion (cylindricalCurve α f) t =
      (deriv (deriv (deriv f)) t * ⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ +
        deriv (deriv f) t * ⟪-EuclideanGeometry.rot90 (deriv α t), deriv (deriv (deriv α)) t⟫ +
        deriv f t * ⟪EuclideanGeometry.rot90 (deriv (deriv α) t), deriv (deriv (deriv α)) t⟫) /
      (⟪deriv (deriv α) t, EuclideanGeometry.rot90 (deriv α t)⟫ ^ 2 +
        ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2) := by
  have hdα : DifferentiableAt ℝ α t := hα.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f t := hf.differentiableAt (by norm_num)
  have hα2 : ContDiffAt ℝ 2 α t := hα.of_le (by norm_num)
  have hf2 : ContDiffAt ℝ 2 f t := hf.of_le (by norm_num)
  rw [InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div
      (contDiffAt_cylindricalCurve hα hf)
      (deriv_cylindricalCurve_ne_zero hdα hdf hreg)
      (curveNormalAccel_cylindricalCurve_ne_zero hα2 hf2 hreg hK),
    inner_cross_cylindrical_third_deriv hα hf,
    norm_sq_cross_cylindrical_deriv hα2 hf2]

/-! ### Theorem 4.1: Frenet–Serret Frame via the Base Curve -/

private lemma hasDerivAt_norm_sq_deriv_fin2 {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) :
    HasDerivAt (fun s ↦ ‖deriv α s‖ ^ 2) (2 * ⟪deriv (deriv α) t, deriv α t⟫) t := by
  have hd1 : DifferentiableAt ℝ (deriv α) t :=
    (hα.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fun s ↦ ‖deriv α s‖ ^ 2) = fun s ↦ ⟪deriv α s, deriv α s⟫ := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  refine (hd1.hasDerivAt.inner (𝕜 := ℝ) hd1.hasDerivAt).congr_deriv ?_
  rw [real_inner_comm (deriv α t)]
  ring

private lemma deriv_half_norm_sq_deriv {α : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) :
    deriv (fun s ↦ ‖deriv α s‖ ^ 2 / 2) t = ⟪deriv (deriv α) t, deriv α t⟫ := by
  rw [((hasDerivAt_norm_sq_deriv_fin2 hα).div_const 2).deriv]
  ring

private lemma hasDerivAt_sq_deriv_real {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (fun s ↦ deriv f s ^ 2) (2 * deriv f t * deriv (deriv f) t) t := by
  have hd1 : DifferentiableAt ℝ (deriv f) t :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (hd1.hasDerivAt.pow 2).congr_deriv ?_
  ring

private lemma half_deriv_speed_sq {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) :
    (1 / 2 : ℝ) * deriv (fun s ↦ ‖deriv α s‖ ^ 2 + deriv f s ^ 2) t =
      ⟪deriv (deriv α) t, deriv α t⟫ + deriv (deriv f) t * deriv f t := by
  rw [show (fun s ↦ ‖deriv α s‖ ^ 2 + deriv f s ^ 2) =
      (fun s ↦ ‖deriv α s‖ ^ 2) + (fun s ↦ deriv f s ^ 2) from rfl,
    ((hasDerivAt_norm_sq_deriv_fin2 hα).add (hasDerivAt_sq_deriv_real hf)).deriv]
  ring

/-- Theorem 4.1, Eq. `(9)` (`\eqref{T}`, repaired): unit tangent vector of
$\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ expressed via $\dot{\alpha}(t)$ and $\dot{f}(t)$. -/
theorem curveTangent_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hf : DifferentiableAt ℝ f t) (_hreg : deriv α t ≠ 0) :
    InnerProductGeometry.curveTangent (cylindricalCurve α f) t =
      (Real.sqrt (‖deriv α t‖ ^ 2 + deriv f t ^ 2))⁻¹ •
        (embedPlane (deriv α t) + deriv f t • e3) := by
  rw [InnerProductGeometry.curveTangent_def, norm_deriv_cylindricalCurve hα hf,
    deriv_cylindricalCurve hα hf]

/-- Theorem 4.1, Eq. `(11)` (`\eqref{B}`, repaired): binormal vector of
$\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ expressed via $\dot{\alpha}, \ddot{\alpha}, \dot{f},
\ddot{f}, \dot{s}, K$. -/
theorem curveBinormal_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0)
    (_hK : EuclideanGeometry.planarSignedCurvature α t ≠ 0) :
    InnerProductGeometry.curveBinormal (cylindricalCurve α f) t =
      (Real.sqrt (‖deriv α t‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α t ^ 2 +
        ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2))⁻¹ •
      (-embedPlane (EuclideanGeometry.rot90
        (deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t)) +
        (‖deriv α t‖ ^ 3 * EuclideanGeometry.planarSignedCurvature α t) • e3) := by
  rw [InnerProductGeometry.curveBinormal_eq_crossProduct_deriv,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq_cross_cylindrical_deriv_curvature hα hf hreg,
    cross_cylindrical_deriv hα hf, inner_deriv_deriv_rot90_eq_norm_cube_mul_curvature hreg]
  congr 1
  exact sub_eq_neg_add _ _

/-- Theorem 4.1, Eq. `(10)` (`\eqref{N}`): principal normal vector of
$\gamma(t) = \alpha(t) + f(t)\vec{e}_3$ expressed via $\dot{\alpha}, \ddot{\alpha}, \dot{f},
\ddot{f}, \dot{s}, K$. -/
theorem principalNormal_cylindricalCurve {α : ℝ → EuclideanSpace ℝ (Fin 2)} {f : ℝ → ℝ} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hf : ContDiffAt ℝ 2 f t) (hreg : deriv α t ≠ 0)
    (_hK : EuclideanGeometry.planarSignedCurvature α t ≠ 0) :
    InnerProductGeometry.principalNormal (cylindricalCurve α f) t =
      (Real.sqrt (‖deriv α t‖ ^ 2 + deriv f t ^ 2) *
        Real.sqrt (‖deriv α t‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α t ^ 2 +
          ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2))⁻¹ •
      (embedPlane ((‖deriv α t‖ ^ 2 + deriv f t ^ 2) • deriv (deriv α) t -
        ((1 / 2 : ℝ) * deriv (fun s ↦ ‖deriv α s‖ ^ 2 + deriv f s ^ 2) t) • deriv α t) +
        (deriv (deriv f) t * ‖deriv α t‖ ^ 2 -
          deriv f t * deriv (fun s ↦ ‖deriv α s‖ ^ 2 / 2) t) • e3) := by
  have hdα : DifferentiableAt ℝ α t := hα.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f t := hf.differentiableAt (by norm_num)
  let γ := cylindricalCurve α f
  let v : ℝ := ‖deriv α t‖ ^ 2 + deriv f t ^ 2
  let w : ℝ := ‖deriv α t‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α t ^ 2 +
    ‖deriv (deriv f) t • deriv α t - deriv f t • deriv (deriv α) t‖ ^ 2
  have hv_pos : 0 < v := by
    have hα_pos : 0 < ‖deriv α t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hreg)
    have hf_nonneg : 0 ≤ deriv f t ^ 2 := sq_nonneg _
    dsimp only [v]
    linarith
  have hsqrt_v : ‖deriv γ t‖ = Real.sqrt v := norm_deriv_cylindricalCurve hdα hdf
  have hsq_v : ‖deriv γ t‖ ^ 2 = v := norm_sq_deriv_cylindricalCurve hdα hdf
  have hsqrt_w : ‖toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))‖ = Real.sqrt w := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_cross_cylindrical_deriv_curvature hα hf hreg]
  have hacc_norm : Real.sqrt w = Real.sqrt v * ‖InnerProductGeometry.curveNormalAccel γ t‖ := by
    rw [← hsqrt_w, ← hsqrt_v,
      InnerProductGeometry.norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel]
  have hinv_eq : ‖InnerProductGeometry.curveNormalAccel γ t‖⁻¹ =
      (Real.sqrt v * Real.sqrt w)⁻¹ * v := by
    have hsv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    have hacc_eq : ‖InnerProductGeometry.curveNormalAccel γ t‖ = Real.sqrt w / Real.sqrt v := by
      rw [hacc_norm, mul_div_cancel_left₀ _ hsv_ne]
    have hv_sq : v = Real.sqrt v ^ 2 := (Real.sq_sqrt hv_pos.le).symm
    rw [hacc_eq, inv_div, mul_inv]
    nth_rw 3 [hv_sq]
    field_simp [hsv_ne]
  have hinner_γ : ⟪deriv (deriv γ) t, deriv γ t⟫ =
      ⟪deriv (deriv α) t, deriv α t⟫ + deriv (deriv f) t * deriv f t := by
    dsimp only [γ]
    rw [deriv_deriv_cylindricalCurve hα hf, deriv_cylindricalCurve hdα hdf]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_embedPlane_e3, inner_e3_embedPlane, inner_embedPlane, real_inner_self_eq_norm_sq,
      norm_e3]
    ring
  have hvec : v • InnerProductGeometry.curveNormalAccel γ t =
      embedPlane (v • deriv (deriv α) t -
        ((1 / 2 : ℝ) * deriv (fun s ↦ ‖deriv α s‖ ^ 2 + deriv f s ^ 2) t) • deriv α t) +
      (deriv (deriv f) t * ‖deriv α t‖ ^ 2 -
        deriv f t * deriv (fun s ↦ ‖deriv α s‖ ^ 2 / 2) t) • e3 := by
    rw [InnerProductGeometry.curveNormalAccel_def, smul_sub, smul_smul, hsq_v,
      mul_inv_cancel₀ hv_pos.ne', one_smul, half_deriv_speed_sq hα hf,
      deriv_half_norm_sq_deriv hα, hinner_γ]
    dsimp only [γ, v]
    rw [deriv_deriv_cylindricalCurve hα hf, deriv_cylindricalCurve hdα hdf]
    ext i
    fin_cases i <;>
      simp [embedPlane_def, e3_def, sub_eq_add_neg];
      ring
  rw [InnerProductGeometry.principalNormal_def]
  change ‖InnerProductGeometry.curveNormalAccel γ t‖⁻¹ •
      InnerProductGeometry.curveNormalAccel γ t =
    (Real.sqrt v * Real.sqrt w)⁻¹ • _
  rw [hinv_eq, mul_smul, hvec]

/-! ### Concrete Counterexamples for Eqs. `(9)` and `(11)` of Theorem 4.1 -/

private lemma hasDerivAt_toLp2 {g₁ g₂ : ℝ → ℝ} {g₁' g₂' t : ℝ}
    (hg₁ : HasDerivAt g₁ g₁' t) (hg₂ : HasDerivAt g₂ g₂' t) :
    HasDerivAt (fun s ↦ toLp 2 ![g₁ s, g₂ s]) (toLp 2 ![g₁', g₂']) t := by
  have hfun : (fun s ↦ toLp 2 ![g₁ s, g₂ s]) =
      fun s ↦ g₁ s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g₂ s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : toLp 2 ![g₁', g₂'] =
      g₁' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g₂' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hg₁.smul_const _).add (hg₂.smul_const _)

private lemma deriv_circle2 :
    deriv (fun s ↦ toLp 2 ![2 * Real.cos s, 2 * Real.sin s]) =
      fun s ↦ toLp 2 ![-(2 * Real.sin s), 2 * Real.cos s] :=
  funext fun s ↦ by
    simpa [mul_neg] using (hasDerivAt_toLp2
      ((Real.hasDerivAt_cos s).const_mul 2) ((Real.hasDerivAt_sin s).const_mul 2)).deriv

private lemma deriv_deriv_circle2_zero :
    deriv (deriv (fun s ↦ toLp 2 ![2 * Real.cos s, 2 * Real.sin s])) 0 = toLp 2 ![-2, 0] := by
  rw [deriv_circle2]
  simpa [mul_neg] using (hasDerivAt_toLp2
    (((Real.hasDerivAt_sin 0).const_mul 2).neg) ((Real.hasDerivAt_cos 0).const_mul 2)).deriv

private lemma norm_deriv_circle2_zero :
    ‖deriv (fun s ↦ toLp 2 ![2 * Real.cos s, 2 * Real.sin s]) 0‖ = 2 := by
  rw [deriv_circle2]
  have hsq : ‖(toLp 2 ![-(2 * Real.sin 0), 2 * Real.cos 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (toLp 2 ![-(2 * Real.sin 0), 2 * Real.cos 0] : EuclideanSpace ℝ (Fin 2))]

/-- Concrete counterexample on the circle $\alpha(t) = (2\cos t, 2\sin t)$ with height $f(t) = t$
at $t = 0$ demonstrating the typographical error in Eq. `(9)` (`\eqref{T}`), where the velocity
vector $\dot{\alpha}(t)$ in the numerator is printed as the scalar speed $\dot{s}(t) =
\|\dot{\alpha}(t)\|$: even when $\dot{s}(0)$ is placed along the first coordinate axis
$\vec{e}_1 = (1, 0, 0)$, the resulting vector disagrees with $T_\gamma(0)$. -/
theorem erratum_eq_T_counterexample :
    let α : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ toLp 2 ![2 * Real.cos t, 2 * Real.sin t]
    let f : ℝ → ℝ := fun t ↦ t
    let e1 : EuclideanSpace ℝ (Fin 3) := toLp 2 ![1, 0, 0]
    deriv α 0 ≠ 0 ∧
    EuclideanGeometry.planarSignedCurvature α 0 ≠ 0 ∧
    (Real.sqrt (‖deriv α 0‖ ^ 2 + deriv f 0 ^ 2))⁻¹ • (‖deriv α 0‖ • e1 + deriv f 0 • e3) ≠
      InnerProductGeometry.curveTangent (cylindricalCurve α f) 0 := by
  intro α f e1
  have hdα0 : deriv α 0 = toLp 2 ![0, 2] := by
    rw [deriv_circle2]; ext i; fin_cases i <;> simp
  have hs0 : ‖deriv α 0‖ = 2 := norm_deriv_circle2_zero
  have hK0 : EuclideanGeometry.planarSignedCurvature α 0 = 1 / 2 := by
    simpa [α] using EuclideanGeometry.planarSignedCurvature_circle (by norm_num : (0 : ℝ) < 2) 0
  have hreg : deriv α 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hs0; norm_num at hs0
  have hK_ne : EuclideanGeometry.planarSignedCurvature α 0 ≠ 0 := by
    rw [hK0]; norm_num
  have hdiffα : DifferentiableAt ℝ α 0 := by
    have h := hasDerivAt_toLp2 ((Real.hasDerivAt_cos 0).const_mul 2)
      ((Real.hasDerivAt_sin 0).const_mul 2)
    exact h.differentiableAt
  have hdifff : DifferentiableAt ℝ f 0 := differentiableAt_id
  refine ⟨hreg, hK_ne, ?_⟩
  rw [curveTangent_cylindricalCurve hdiffα hdifff hreg]
  intro heq
  have hc0 := congrFun (congrArg ofLp heq) 0
  change ((Real.sqrt (‖deriv α 0‖ ^ 2 + deriv f 0 ^ 2))⁻¹ •
      (‖deriv α 0‖ • e1 + deriv f 0 • e3)) 0 =
    ((Real.sqrt (‖deriv α 0‖ ^ 2 + deriv f 0 ^ 2))⁻¹ •
      (embedPlane (deriv α 0) + deriv f 0 • e3)) 0 at hc0
  rw [hs0, hdα0] at hc0
  simp only [f, deriv_id'', PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e1, e3_def,
    embedPlane_def, Matrix.cons_val_zero] at hc0
  have hsqrt_pos : 0 < Real.sqrt (2 ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hinv_ne : (Real.sqrt (2 ^ 2 + 1 ^ 2))⁻¹ ≠ 0 := inv_ne_zero hsqrt_pos.ne'
  have hc0' := mul_left_cancel₀ hinv_ne hc0
  norm_num at hc0'

/-- Concrete counterexample on the circle $\alpha(t) = (2\cos t, 2\sin t)$ with height $f(t) = t$
at $t = 0$ demonstrating the typographical error in Eq. `(11)` (`\eqref{B}`), where the vertical
coefficient $\dot{s}^3 K$ in the numerator is printed squared as $\dot{s}^6 K^2$: the literal
printed expression disagrees with $B_\gamma(0)$ and does not have unit norm. -/
theorem erratum_eq_B_counterexample :
    let α : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ toLp 2 ![2 * Real.cos t, 2 * Real.sin t]
    let f : ℝ → ℝ := fun t ↦ t
    let printedB : EuclideanSpace ℝ (Fin 3) :=
      (Real.sqrt (‖deriv α 0‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α 0 ^ 2 +
        ‖deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0‖ ^ 2))⁻¹ •
      (-embedPlane (EuclideanGeometry.rot90
        (deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0)) +
        (‖deriv α 0‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α 0 ^ 2) • e3)
    deriv α 0 ≠ 0 ∧
    EuclideanGeometry.planarSignedCurvature α 0 ≠ 0 ∧
    printedB ≠ InnerProductGeometry.curveBinormal (cylindricalCurve α f) 0 ∧
    ‖printedB‖ ≠ 1 := by
  intro α f printedB
  have hdα0 : deriv α 0 = toLp 2 ![0, 2] := by
    rw [deriv_circle2]; ext i; fin_cases i <;> simp
  have hd2α0 : deriv (deriv α) 0 = toLp 2 ![-2, 0] := deriv_deriv_circle2_zero
  have hs0 : ‖deriv α 0‖ = 2 := norm_deriv_circle2_zero
  have hK0 : EuclideanGeometry.planarSignedCurvature α 0 = 1 / 2 := by
    simpa [α] using EuclideanGeometry.planarSignedCurvature_circle (by norm_num : (0 : ℝ) < 2) 0
  have hreg : deriv α 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hs0; norm_num at hs0
  have hK_ne : EuclideanGeometry.planarSignedCurvature α 0 ≠ 0 := by
    rw [hK0]; norm_num
  have hα2 : ContDiffAt ℝ 2 α 0 := by
    have hfun : α = fun s ↦ (2 * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (2 * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext s i; fin_cases i <;> simp [α, EuclideanSpace.basisFun_apply]
    rw [hfun]
    exact (((contDiffAt_const.mul Real.contDiff_cos.contDiffAt).smul contDiffAt_const).add
      ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).smul contDiffAt_const))
  have hf2 : ContDiffAt ℝ 2 f 0 := contDiff_id.contDiffAt
  have hdf0 : deriv f 0 = 1 := congrFun deriv_id'' 0
  have hd2f0 : deriv (deriv f) 0 = 0 := by
    have hd : deriv f = fun _ ↦ (1 : ℝ) := deriv_id''
    rw [hd, deriv_const]
  have hvec_eq : deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0 =
      toLp 2 ![2, 0] := by
    rw [hd2f0, hdf0, hdα0, hd2α0]
    ext i; fin_cases i <;> simp
  have hnorm_vec : ‖deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0‖ = 2 := by
    rw [hvec_eq]
    have hsq : ‖(toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))]
  have hrot_eq : EuclideanGeometry.rot90
      (deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0) = toLp 2 ![0, 2] := by
    rw [hvec_eq]; ext i; fin_cases i <;> simp [EuclideanGeometry.rot90_def]
  have hprinted : printedB = (Real.sqrt 20)⁻¹ • toLp 2 ![0, -2, 16] := by
    dsimp only [printedB]
    rw [hs0, hK0, hnorm_vec, hrot_eq]
    have hnum : (2 : ℝ) ^ 6 * (1 / 2) ^ 2 + 2 ^ 2 = 20 := by norm_num
    rw [hnum]
    congr 1
    ext i; fin_cases i <;> simp [embedPlane_def, e3_def]; norm_num
  refine ⟨hreg, hK_ne, ?_, ?_⟩
  · rw [curveBinormal_cylindricalCurve hα2 hf2 hreg hK_ne, hprinted]
    intro heq
    have hc2 := congrFun (congrArg ofLp heq) 2
    change ((Real.sqrt 20)⁻¹ • (toLp 2 ![0, -2, 16] : EuclideanSpace ℝ (Fin 3))) 2 =
      ((Real.sqrt (‖deriv α 0‖ ^ 6 * EuclideanGeometry.planarSignedCurvature α 0 ^ 2 +
        ‖deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0‖ ^ 2))⁻¹ •
      (-embedPlane (EuclideanGeometry.rot90
        (deriv (deriv f) 0 • deriv α 0 - deriv f 0 • deriv (deriv α) 0)) +
        (‖deriv α 0‖ ^ 3 * EuclideanGeometry.planarSignedCurvature α 0) • e3)) 2 at hc2
    rw [hs0, hK0, hnorm_vec, hrot_eq] at hc2
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, embedPlane_def,
      e3_def, Matrix.cons_val] at hc2
    have hnum : (2 : ℝ) ^ 6 * (1 / 2) ^ 2 + 2 ^ 2 = 20 := by norm_num
    rw [hnum] at hc2
    have hsqrt_pos : 0 < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_ne : (Real.sqrt 20)⁻¹ ≠ 0 := inv_ne_zero hsqrt_pos.ne'
    have hc2' := mul_left_cancel₀ hinv_ne hc2
    norm_num at hc2'
  · rw [hprinted, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    intro h1
    have hsq : ((Real.sqrt 20)⁻¹ *
        ‖(toLp 2 ![0, -2, 16] : EuclideanSpace ℝ (Fin 3))‖) ^ 2 = 1 := by
      rw [h1, one_pow]
    have hv_sq : ‖(toLp 2 ![0, -2, 16] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 260 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
      norm_num
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20), hv_sq] at hsq
    norm_num at hsq

end Papers.arxiv_2410_13476
