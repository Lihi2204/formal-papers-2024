module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Agustin, Xavier Mestre, "Exploiting
   Multiple Polarizations in Extra Large Holographic MIMO", arXiv:2410.08839 (v1),
   https://arxiv.org/abs/2410.08839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08839.Defs
public import Papers.arxiv_2410_08839.UPAIntegrals

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Closed-Form Evaluation of Appendix C UPA Integrals

Formalizes the closed-form evaluation of the Appendix C single integrals
into the asymptotic UPA normalized Gramians `\overline{W}^{3\times 3}` and
`\overline{W}^{2\times 3}`, their equivalence with the 2D double-integral
representations, and the algebraic equivalence between the singularity-free and literal
`\overline{W}^{2\times 3}` expressions off the edge-aligned planes `x_0 = \pm L_x`,
`y_0 = \pm L_y` in Adrian Agustin and Xavier Mestre, *"Exploiting Multiple Polarizations in Extra
Large Holographic MIMO"* (`arXiv:2410.08839v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_08839

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ### 1. Slice Identities and Derivative Primitives (`sec:UPA3x32x3`) -/

section SingleIntegrals

private def upaS (x₀ z₀ x : ℝ) : ℝ := Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2)
private def upaR (a z₀ : ℝ) : ℝ := Real.sqrt (a ^ 2 + z₀ ^ 2)
private def upaGy (L_y x₀ y₀ z₀ x : ℝ) : ℝ :=
  Real.arctan ((L_y - y₀) / upaS x₀ z₀ x) + Real.arctan ((L_y + y₀) / upaS x₀ z₀ x)

private lemma upaS_def (x₀ z₀ x : ℝ) : upaS x₀ z₀ x = Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2) := rfl
private lemma upaR_def (a z₀ : ℝ) : upaR a z₀ = Real.sqrt (a ^ 2 + z₀ ^ 2) := rfl
private lemma upaGy_def (L_y x₀ y₀ z₀ x : ℝ) :
    upaGy L_y x₀ y₀ z₀ x =
      Real.arctan ((L_y - y₀) / upaS x₀ z₀ x) + Real.arctan ((L_y + y₀) / upaS x₀ z₀ x) := rfl

private lemma upaS_ne {z₀ : ℝ} (hz : 0 < z₀) (x₀ x : ℝ) : upaS x₀ z₀ x ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma upaR_ne {z₀ : ℝ} (hz : 0 < z₀) (a : ℝ) : upaR a z₀ ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma upaS_sq (x₀ z₀ x : ℝ) : upaS x₀ z₀ x ^ 2 = (x - x₀) ^ 2 + z₀ ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma upaS_cube (x₀ z₀ x : ℝ) :
    upaS x₀ z₀ x ^ 3 = ((x - x₀) ^ 2 + z₀ ^ 2) * upaS x₀ z₀ x := by
  rw [show upaS x₀ z₀ x ^ 3 = upaS x₀ z₀ x ^ 2 * upaS x₀ z₀ x by ring, upaS_sq]

private lemma upaS_four (x₀ z₀ x : ℝ) :
    upaS x₀ z₀ x ^ 4 = ((x - x₀) ^ 2 + z₀ ^ 2) ^ 2 := by
  rw [show upaS x₀ z₀ x ^ 4 = (upaS x₀ z₀ x ^ 2) ^ 2 by ring, upaS_sq]

private lemma upaR_sq (a z₀ : ℝ) : upaR a z₀ ^ 2 = a ^ 2 + z₀ ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma upaR_cube (a z₀ : ℝ) : upaR a z₀ ^ 3 = (a ^ 2 + z₀ ^ 2) * upaR a z₀ := by
  rw [show upaR a z₀ ^ 3 = upaR a z₀ ^ 2 * upaR a z₀ by ring, upaR_sq]

private lemma upaDen_eq (L_y x₀ y₀ z₀ x : ℝ) :
    (L_y ^ 2 + upaRxSq x₀ y₀ z₀ x) ^ 2 - (2 * L_y * y₀) ^ 2 =
      ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) *
        ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) := by rw [upaRxSq_def]; ring

private lemma upaPsi2_eq_slice (L_y x₀ y₀ z₀ x : ℝ) :
    upaPsi2 L_y x₀ y₀ z₀ x = (2 * L_y * upaS x₀ z₀ x)⁻¹ * upaGy L_y x₀ y₀ z₀ x := by
  rw [upaPsi2_def]; rfl

private lemma upaPsi3_eq_slice {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x : ℝ) :
    upaPsi3 L_y x₀ y₀ z₀ x =
      (4 * L_y)⁻¹ * (((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)⁻¹ -
        ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)⁻¹) := by
  rw [upaPsi3_def]; dsimp only; rw [upaDen_eq]
  have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hLy0 := hLy.ne'
  field_simp; ring

private lemma upaPsi4_eq_slice {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x : ℝ) :
    upaPsi4 L_y x₀ y₀ z₀ x =
      (2 * L_y)⁻¹ * ((2 * upaS x₀ z₀ x ^ 2)⁻¹ *
        ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
          (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) +
          upaGy L_y x₀ y₀ z₀ x / upaS x₀ z₀ x)) := by
  rw [upaPsi4_def]; dsimp only; rw [upaPsi2_eq_slice, upaDen_eq, upaS_sq]
  have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hs := upaS_ne hz x₀ x; have hs2 : (x - x₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hLy0 := hLy.ne'
  rw [show upaRxSq x₀ y₀ z₀ x - y₀ ^ 2 = (x - x₀) ^ 2 + z₀ ^ 2 by rw [upaRxSq_def]; ring]
  field_simp; rw [upaRxSq_def]; ring

private lemma upaPsi5_eq_slice {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x : ℝ) :
    upaPsi5 L_y x₀ y₀ z₀ x =
      (8 * L_y)⁻¹ * ((((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) ^ 2)⁻¹ -
        (((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) ^ 2)⁻¹) := by
  rw [upaPsi5_def]; dsimp only; rw [add_comm (upaRxSq x₀ y₀ z₀ x) (L_y ^ 2), upaDen_eq]
  have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hLy0 := hLy.ne'
  field_simp; rw [upaRxSq_def]; ring

private lemma upaPsi6_eq_slice {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x : ℝ) :
    upaPsi6 L_y x₀ y₀ z₀ x =
      (2 * L_y)⁻¹ * ((4 * upaS x₀ z₀ x ^ 2)⁻¹ *
        ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) ^ 2 +
          (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) ^ 2) +
        (3 / (8 * upaS x₀ z₀ x ^ 4)) *
          ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
            (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) +
            upaGy L_y x₀ y₀ z₀ x / upaS x₀ z₀ x)) := by
  rw [upaPsi6_def]; dsimp only
  rw [upaPsi2_eq_slice, add_comm (upaRxSq x₀ y₀ z₀ x) (L_y ^ 2), upaDen_eq]
  have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hs := upaS_ne hz x₀ x; have hs2 : (x - x₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hLy0 := hLy.ne'
  rw [show upaRxSq x₀ y₀ z₀ x - y₀ ^ 2 = (x - x₀) ^ 2 + z₀ ^ 2 by rw [upaRxSq_def]; ring]
  have h1 : (L_y ^ 2 + upaRxSq x₀ y₀ z₀ x) ^ 2 - 4 * y₀ ^ 2 * upaRxSq x₀ y₀ z₀ x =
      (2 * L_y)⁻¹ * ((L_y - y₀) * ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) ^ 2 +
        (L_y + y₀) * ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) ^ 2) := by
    rw [upaRxSq_def]; field_simp; ring
  have h2 : L_y ^ 2 + upaRxSq x₀ y₀ z₀ x - 2 * y₀ ^ 2 =
      (2 * L_y)⁻¹ * ((L_y - y₀) * ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) +
        (L_y + y₀) * ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)) := by
    rw [upaRxSq_def]; field_simp; ring
  rw [h1, h2, upaS_sq, upaS_four]; field_simp

private lemma hasDerivAt_u (x₀ x : ℝ) : HasDerivAt (fun t ↦ t - x₀) 1 x :=
  (hasDerivAt_id x).sub_const x₀

private lemma hasDerivAt_quad3 (x₀ b z₀ x : ℝ) :
    HasDerivAt (fun t ↦ (t - x₀) ^ 2 + b + z₀ ^ 2) (2 * (x - x₀)) x :=
  ((((hasDerivAt_id' x).sub_const x₀).fun_pow 2).add_const b |>.add_const (z₀ ^ 2)).congr_deriv
    (by simp)

private lemma hasDerivAt_upaS {z₀ : ℝ} (hz : 0 < z₀) (x₀ x : ℝ) :
    HasDerivAt (upaS x₀ z₀) ((x - x₀) / upaS x₀ z₀ x) x := by
  have hs2 : (x - x₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t ↦ (t - x₀) ^ 2 + z₀ ^ 2) (2 * (x - x₀)) x :=
    (((hasDerivAt_id' x).sub_const x₀).fun_pow 2).add_const (z₀ ^ 2) |>.congr_deriv (by simp)
  refine (h2.sqrt hs2).congr_deriv ?_; rw [upaS_def]; ring

private lemma hasDerivAt_arctan_div_upaS {z₀ : ℝ} (hz : 0 < z₀) (x₀ a x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (a / upaS x₀ z₀ t))
      (-((x - x₀) / upaS x₀ z₀ x) * (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2))) x := by
  have hs := upaS_ne hz x₀ x; have hq : (x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  refine ((Real.hasDerivAt_arctan (a / upaS x₀ z₀ x)).comp x
    ((hasDerivAt_const x a).div (hasDerivAt_upaS hz x₀ x) hs)).congr_deriv ?_
  have hden : 1 + (a / upaS x₀ z₀ x) ^ 2 ≠ 0 := by positivity
  field_simp; rw [upaS_sq]; ring

private lemma hasDerivAt_upaGy {z₀ : ℝ} (hz : 0 < z₀) (L_y x₀ y₀ x : ℝ) :
    HasDerivAt (upaGy L_y x₀ y₀ z₀)
      (-((x - x₀) / upaS x₀ z₀ x) *
        ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
          (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2))) x :=
  ((hasDerivAt_arctan_div_upaS hz x₀ (L_y - y₀) x).add
    (hasDerivAt_arctan_div_upaS hz x₀ (L_y + y₀) x)).congr_deriv (by ring)

private lemma hasDerivAt_arctan_sub_div_upaR {z₀ : ℝ} (hz : 0 < z₀) (x₀ a x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan ((t - x₀) / upaR a z₀))
      (upaR a z₀ / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)) x := by
  have hr := upaR_ne hz a; have hq : (x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  refine ((Real.hasDerivAt_arctan ((x - x₀) / upaR a z₀)).comp x
    ((hasDerivAt_u x₀ x).div_const (upaR a z₀))).congr_deriv ?_
  have hden : 1 + ((x - x₀) / upaR a z₀) ^ 2 ≠ 0 := by positivity
  field_simp; rw [upaR_sq]; ring

private lemma hasDerivAt_u_div_s_mul_gy {z₀ : ℝ} (hz : 0 < z₀) (L_y x₀ y₀ x : ℝ) :
    HasDerivAt (fun t ↦ ((t - x₀) / upaS x₀ z₀ t) * upaGy L_y x₀ y₀ z₀ t)
      ((z₀ ^ 2 / upaS x₀ z₀ x ^ 3) * upaGy L_y x₀ y₀ z₀ x -
        ((x - x₀) ^ 2 / upaS x₀ z₀ x ^ 2) *
          ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
            (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2))) x := by
  have hs := upaS_ne hz x₀ x
  have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hratio : HasDerivAt (fun t ↦ (t - x₀) / upaS x₀ z₀ t)
      (z₀ ^ 2 / upaS x₀ z₀ x ^ 3) x := by
    refine ((hasDerivAt_u x₀ x).div (hasDerivAt_upaS hz x₀ x) hs).congr_deriv ?_
    field_simp; rw [upaS_sq]; ring
  refine (hratio.fun_mul (hasDerivAt_upaGy hz L_y x₀ y₀ x)).congr_deriv ?_
  field_simp; ring

end SingleIntegrals

/-! ### 2. Closed-Form `3 × 3` Single-Integral Evaluation (`prop:UPA3x3`) -/

section Eval3x3

private lemma upaVertexDistPP_pos {z₀ : ℝ} (hz : 0 < z₀) (L_x L_y x₀ y₀ : ℝ) :
    0 < upaVertexDistPP L_x L_y x₀ y₀ z₀ := by
  rw [upaVertexDistPP_def]; exact Real.sqrt_pos.mpr (by positivity)

private lemma upaVertexDistPM_pos {z₀ : ℝ} (hz : 0 < z₀) (L_x L_y x₀ y₀ : ℝ) :
    0 < upaVertexDistPM L_x L_y x₀ y₀ z₀ := by
  rw [upaVertexDistPM_def]; exact Real.sqrt_pos.mpr (by positivity)

private lemma upaVertexDistMP_pos {z₀ : ℝ} (hz : 0 < z₀) (L_x L_y x₀ y₀ : ℝ) :
    0 < upaVertexDistMP L_x L_y x₀ y₀ z₀ := by
  rw [upaVertexDistMP_def]; exact Real.sqrt_pos.mpr (by positivity)

private lemma upaVertexDistMM_pos {z₀ : ℝ} (hz : 0 < z₀) (L_x L_y x₀ y₀ : ℝ) :
    0 < upaVertexDistMM L_x L_y x₀ y₀ z₀ := by
  rw [upaVertexDistMM_def]; exact Real.sqrt_pos.mpr (by positivity)

private lemma upaVertexDistPP_sq (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ 2 = (L_x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 := by
  rw [upaVertexDistPP_def, Real.sq_sqrt (by positivity)]

private lemma upaVertexDistPM_sq (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ 2 = (L_x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 := by
  rw [upaVertexDistPM_def, Real.sq_sqrt (by positivity)]

private lemma upaVertexDistMP_sq (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ 2 = (-L_x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 := by
  rw [upaVertexDistMP_def, Real.sq_sqrt (by positivity)]; ring

private lemma upaVertexDistMM_sq (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ 2 = (-L_x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 := by
  rw [upaVertexDistMM_def, Real.sq_sqrt (by positivity)]; ring

private lemma upaGy_at_pos (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaGy L_y x₀ y₀ z₀ L_x = upaGammaYPlus L_x L_y x₀ y₀ z₀ := by
  rw [upaGy_def, upaS_def, upaGammaYPlus_def]

private lemma upaGy_at_neg (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaGy L_y x₀ y₀ z₀ (-L_x) = upaGammaYMinus L_x L_y x₀ y₀ z₀ := by
  rw [upaGy_def, upaS_def, upaGammaYMinus_def, show (-L_x - x₀) ^ 2 = (L_x + x₀) ^ 2 by ring]

private lemma arctan_upaR_sub (L_x x₀ z₀ a : ℝ) :
    Real.arctan ((L_x - x₀) / upaR a z₀) - Real.arctan ((-L_x - x₀) / upaR a z₀) =
      Real.arctan ((L_x - x₀) / Real.sqrt (a ^ 2 + z₀ ^ 2)) +
        Real.arctan ((L_x + x₀) / Real.sqrt (a ^ 2 + z₀ ^ 2)) := by
  rw [upaR_def, show (-L_x - x₀) / Real.sqrt (a ^ 2 + z₀ ^ 2) =
    -((L_x + x₀) / Real.sqrt (a ^ 2 + z₀ ^ 2)) by ring, Real.arctan_neg, sub_neg_eq_add]

private lemma upaLogRatio_eq_log_quad {z₀ : ℝ} (hz : 0 < z₀) (L_x L_y x₀ y₀ : ℝ) :
    (Real.log ((L_x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) -
        Real.log ((L_x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)) -
      (Real.log ((-L_x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) -
        Real.log ((-L_x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)) =
      2 * upaLogRatio L_x L_y x₀ y₀ z₀ := by
  rw [← upaVertexDistMP_sq L_x, ← upaVertexDistMM_sq L_x,
    ← upaVertexDistPP_sq L_x, ← upaVertexDistPM_sq L_x, upaLogRatio_def]
  have hpp := upaVertexDistPP_pos hz L_x L_y x₀ y₀
  have hpm := upaVertexDistPM_pos hz L_x L_y x₀ y₀
  have hmp := upaVertexDistMP_pos hz L_x L_y x₀ y₀
  have hmm := upaVertexDistMM_pos hz L_x L_y x₀ y₀
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div (mul_pos hmm hpp).ne' (mul_pos hpm hmp).ne',
    Real.log_mul hmm.ne' hpp.ne', Real.log_mul hpm.ne' hmp.ne']
  push_cast; ring

private lemma integral_ftc {f F : ℝ → ℝ} (a b : ℝ)
    (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    (hf.intervalIntegrable (μ := volume) a b)

private lemma integral_add_half_psi2 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) {f F : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (f x - upaPsi2 L_y x₀ y₀ z₀ x / 2) x) (hf : Continuous f) :
    ∫ x in (-L_x)..L_x, f x = L_x * upaPhi2 L_x L_y x₀ y₀ z₀ + (F L_x - F (-L_x)) := by
  have hint1 : IntervalIntegrable (upaPsi2 L_y x₀ y₀ z₀) volume (-L_x) L_x :=
    (continuous_upaPsi2 hLy hz x₀ y₀).intervalIntegrable _ _
  have hint2 : IntervalIntegrable f volume (-L_x) L_x := hf.intervalIntegrable _ _
  have hadd : ∫ x in (-L_x)..L_x, f x =
      (∫ x in (-L_x)..L_x, upaPsi2 L_y x₀ y₀ z₀ x / 2) +
        ∫ x in (-L_x)..L_x, (f x - upaPsi2 L_y x₀ y₀ z₀ x / 2) := by
    rw [← intervalIntegral.integral_add (hint1.div_const 2) (hint2.sub (hint1.div_const 2))]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
  have hphi : ∫ x in (-L_x)..L_x, upaPsi2 L_y x₀ y₀ z₀ x / 2 =
      L_x * upaPhi2 L_x L_y x₀ y₀ z₀ := by
    rw [intervalIntegral.integral_div, upaPhi2_eq_integral_upaPsi2 hLx hLy hz]
    have hLx0 := hLx.ne'; field_simp
  rw [hadd, hphi, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    (hint2.sub (hint1.div_const 2))]

private lemma smul_of_mat3_map_eq (c : ℝ) (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℝ)
    (h00 : c * a00 = b00) (h01 : c * a01 = b01) (h02 : c * a02 = b02)
    (h10 : c * a10 = b10) (h11 : c * a11 = b11) (h12 : c * a12 = b12)
    (h20 : c * a20 = b20) (h21 : c * a21 = b21) (h22 : c * a22 = b22) :
    (c • Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).map
      Complex.ofReal =
      Matrix.of ![![(b00 : ℂ), (b01 : ℂ), (b02 : ℂ)],
        ![(b10 : ℂ), (b11 : ℂ), (b12 : ℂ)], ![(b20 : ℂ), (b21 : ℂ), (b22 : ℂ)]] := by
  subst h00 h01 h02 h10 h11 h12 h20 h21 h22
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Closed-form single integral for the `(0, 0)` entry of `upaSingleInt3x3`. -/
theorem integral_upaPsi2_sub_sq_mul_upaPsi4 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, (upaPsi2 L_y x₀ y₀ z₀ x - (x - x₀) ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x) =
      L_x * upaPhi2 L_x L_y x₀ y₀ z₀ +
        (4 * L_y)⁻¹ * (upaCosXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          upaCosXMinus L_x x₀ z₀ * upaGammaYMinus L_x L_y x₀ y₀ z₀) := by
  let F : ℝ → ℝ := fun t ↦ (4 * L_y)⁻¹ * (((t - x₀) / upaS x₀ z₀ t) * upaGy L_y x₀ y₀ z₀ t)
  have hF : ∀ x, HasDerivAt F
      ((upaPsi2 L_y x₀ y₀ z₀ x - (x - x₀) ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x) -
        upaPsi2 L_y x₀ y₀ z₀ x / 2) x := by
    intro x
    refine ((hasDerivAt_u_div_s_mul_gy hz L_y x₀ y₀ x).const_mul (4 * L_y)⁻¹).congr_deriv ?_
    rw [upaPsi2_eq_slice, upaPsi4_eq_slice hLy hz]
    have hs := upaS_ne hz x₀ x; have hLy0 := hLy.ne'
    have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    field_simp; simp only [upaS_sq]; ring
  rw [integral_add_half_psi2 hLx hLy hz x₀ y₀ hF ((continuous_upaPsi2 hLy hz x₀ y₀).sub
    (((continuous_id.sub continuous_const).pow 2).mul (continuous_upaPsi4 hLy hz x₀ y₀)))]
  dsimp only [F]
  rw [upaGy_at_neg, upaGy_at_pos, upaCosXPlus_def, upaCosXMinus_def, upaS_def, upaS_def,
    show (-L_x - x₀) ^ 2 = (L_x + x₀) ^ 2 by ring]
  ring

/-- Closed-form single integral for the `(0, 1)` entry of `upaSingleInt3x3`. -/
theorem integral_neg_sub_mul_upaPsi3 {L_x L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, -(x - x₀) * upaPsi3 L_y x₀ y₀ z₀ x =
      (4 * L_y)⁻¹ * upaLogRatio L_x L_y x₀ y₀ z₀ := by
  let F : ℝ → ℝ := fun t ↦
    (8 * L_y)⁻¹ * (Real.log ((t - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) -
      Real.log ((t - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2))
  have hF : ∀ x, HasDerivAt F (-(x - x₀) * upaPsi3 L_y x₀ y₀ z₀ x) x := by
    intro x
    have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hLy0 := hLy.ne'
    refine ((((hasDerivAt_quad3 x₀ ((L_y - y₀) ^ 2) z₀ x).log hdp).sub
      ((hasDerivAt_quad3 x₀ ((L_y + y₀) ^ 2) z₀ x).log hdm)).const_mul (8 * L_y)⁻¹).congr_deriv ?_
    rw [upaPsi3_eq_slice hLy hz]; field_simp; ring
  rw [integral_ftc (-L_x) L_x hF
    ((continuous_id.sub continuous_const).neg.mul (continuous_upaPsi3 hLy hz x₀ y₀))]
  dsimp only [F]; rw [← mul_sub, upaLogRatio_eq_log_quad hz]; ring

/-- Closed-form single integral for the `(0, 2)` entry of `upaSingleInt3x3`. -/
theorem integral_z0_mul_sub_mul_upaPsi4 {L_x L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, z₀ * (x - x₀) * upaPsi4 L_y x₀ y₀ z₀ x =
      -(4 * L_y)⁻¹ * (upaSinXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ -
        upaSinXMinus L_x x₀ z₀ * upaGammaYMinus L_x L_y x₀ y₀ z₀) := by
  let F : ℝ → ℝ := fun t ↦ -(4 * L_y)⁻¹ * ((z₀ / upaS x₀ z₀ t) * upaGy L_y x₀ y₀ z₀ t)
  have hF : ∀ x, HasDerivAt F (z₀ * (x - x₀) * upaPsi4 L_y x₀ y₀ z₀ x) x := by
    intro x
    have hs := upaS_ne hz x₀ x; have hLy0 := hLy.ne'
    have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hinv : HasDerivAt (fun t ↦ z₀ / upaS x₀ z₀ t)
        (-(z₀ * (x - x₀) / upaS x₀ z₀ x ^ 3)) x := by
      refine ((hasDerivAt_const x z₀).div (hasDerivAt_upaS hz x₀ x) hs).congr_deriv ?_
      field_simp; rw [upaS_sq]; ring
    refine ((hinv.fun_mul (hasDerivAt_upaGy hz L_y x₀ y₀ x)).const_mul
      (-(4 * L_y)⁻¹)).congr_deriv ?_
    rw [upaPsi4_eq_slice hLy hz]; field_simp; ring
  rw [integral_ftc (-L_x) L_x hF
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul
      (continuous_upaPsi4 hLy hz x₀ y₀))]
  dsimp only [F]
  rw [upaGy_at_neg, upaGy_at_pos, upaSinXPlus_def, upaSinXMinus_def, upaS_def, upaS_def,
    show (-L_x - x₀) ^ 2 = (L_x + x₀) ^ 2 by ring]
  ring

/-- Closed-form single integral for the `(1, 1)` entry of `upaSingleInt3x3`. -/
theorem integral_sq_add_z0_sq_mul_upaPsi4 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, ((x - x₀) ^ 2 + z₀ ^ 2) * upaPsi4 L_y x₀ y₀ z₀ x =
      L_x * upaPhi2 L_x L_y x₀ y₀ z₀ +
        (4 * L_y)⁻¹ * (upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          upaCosYMinus L_y y₀ z₀ * upaGammaXMinus L_x L_y x₀ y₀ z₀) := by
  let F : ℝ → ℝ := fun t ↦ (4 * L_y)⁻¹ *
    (((L_y - y₀) / upaR (L_y - y₀) z₀) * Real.arctan ((t - x₀) / upaR (L_y - y₀) z₀) +
      ((L_y + y₀) / upaR (L_y + y₀) z₀) * Real.arctan ((t - x₀) / upaR (L_y + y₀) z₀))
  have hF : ∀ x, HasDerivAt F
      (((x - x₀) ^ 2 + z₀ ^ 2) * upaPsi4 L_y x₀ y₀ z₀ x - upaPsi2 L_y x₀ y₀ z₀ x / 2) x := by
    intro x
    have h1 := (hasDerivAt_arctan_sub_div_upaR hz x₀ (L_y - y₀) x).const_mul
      ((L_y - y₀) / upaR (L_y - y₀) z₀)
    have h2 := (hasDerivAt_arctan_sub_div_upaR hz x₀ (L_y + y₀) x).const_mul
      ((L_y + y₀) / upaR (L_y + y₀) z₀)
    refine ((h1.add h2).const_mul (4 * L_y)⁻¹).congr_deriv ?_
    rw [upaPsi4_eq_slice hLy hz, upaPsi2_eq_slice]
    have hrp := upaR_ne hz (L_y - y₀); have hrm := upaR_ne hz (L_y + y₀)
    have hs := upaS_ne hz x₀ x; have hLy0 := hLy.ne'
    have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    field_simp; simp only [upaS_cube, upaS_sq]; ring
  rw [integral_add_half_psi2 hLx hLy hz x₀ y₀ hF
    ((((continuous_id.sub continuous_const).pow 2).add continuous_const).mul
      (continuous_upaPsi4 hLy hz x₀ y₀))]
  dsimp only [F]
  have hdiff : ∀ a b b' c d d' : ℝ,
      (4 * L_y)⁻¹ * (a * b + c * d) - (4 * L_y)⁻¹ * (a * b' + c * d') =
        (4 * L_y)⁻¹ * (a * (b - b') + c * (d - d')) := fun _ _ _ _ _ _ ↦ by ring
  rw [hdiff, arctan_upaR_sub, arctan_upaR_sub, upaCosYPlus_def, upaCosYMinus_def,
    upaGammaXPlus_def, upaGammaXMinus_def, upaR_def, upaR_def]

/-- Closed-form single integral for the `(1, 2)` entry of `upaSingleInt3x3`. -/
theorem integral_z0_mul_upaPsi3 {L_x L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, z₀ * upaPsi3 L_y x₀ y₀ z₀ x =
      -(4 * L_y)⁻¹ * (upaSinYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ -
        upaSinYMinus L_y y₀ z₀ * upaGammaXMinus L_x L_y x₀ y₀ z₀) := by
  let F : ℝ → ℝ := fun t ↦ -(4 * L_y)⁻¹ *
    ((z₀ / upaR (L_y - y₀) z₀) * Real.arctan ((t - x₀) / upaR (L_y - y₀) z₀) -
      (z₀ / upaR (L_y + y₀) z₀) * Real.arctan ((t - x₀) / upaR (L_y + y₀) z₀))
  have hF : ∀ x, HasDerivAt F (z₀ * upaPsi3 L_y x₀ y₀ z₀ x) x := by
    intro x
    have h1 := (hasDerivAt_arctan_sub_div_upaR hz x₀ (L_y - y₀) x).const_mul
      (z₀ / upaR (L_y - y₀) z₀)
    have h2 := (hasDerivAt_arctan_sub_div_upaR hz x₀ (L_y + y₀) x).const_mul
      (z₀ / upaR (L_y + y₀) z₀)
    refine ((h1.sub h2).const_mul (-(4 * L_y)⁻¹)).congr_deriv ?_
    rw [upaPsi3_eq_slice hLy hz]
    have hrp := upaR_ne hz (L_y - y₀); have hrm := upaR_ne hz (L_y + y₀)
    have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hLy0 := hLy.ne'; field_simp; ring
  rw [integral_ftc (-L_x) L_x hF (continuous_const.mul (continuous_upaPsi3 hLy hz x₀ y₀))]
  dsimp only [F]
  have hdiff : ∀ a b b' c d d' : ℝ,
      -(4 * L_y)⁻¹ * (a * b - c * d) - -(4 * L_y)⁻¹ * (a * b' - c * d') =
        -(4 * L_y)⁻¹ * (a * (b - b') - c * (d - d')) := fun _ _ _ _ _ _ ↦ by ring
  rw [hdiff, arctan_upaR_sub, arctan_upaR_sub, upaSinYPlus_def, upaSinYMinus_def,
    upaGammaXPlus_def, upaGammaXMinus_def, upaR_def, upaR_def]

private lemma ii_psi2_sub_sq_psi4 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ a b : ℝ) :
    IntervalIntegrable (fun x ↦ upaPsi2 L_y x₀ y₀ z₀ x -
      (x - x₀) ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x) volume a b :=
  ((continuous_upaPsi2 hLy hz x₀ y₀).sub
    (((continuous_id.sub continuous_const).pow 2).mul
      (continuous_upaPsi4 hLy hz x₀ y₀))).intervalIntegrable _ _

private lemma ii_sq_add_z0_sq_psi4 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ a b : ℝ) :
    IntervalIntegrable (fun x ↦ ((x - x₀) ^ 2 + z₀ ^ 2) *
      upaPsi4 L_y x₀ y₀ z₀ x) volume a b :=
  ((((continuous_id.sub continuous_const).pow 2).add continuous_const).mul
    (continuous_upaPsi4 hLy hz x₀ y₀)).intervalIntegrable _ _

private lemma ii_sq_z0_sq_psi6 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ a b : ℝ) :
    IntervalIntegrable (fun x ↦ (x - x₀) ^ 2 * z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) volume a b :=
  ((((continuous_id.sub continuous_const).pow 2).mul continuous_const).mul
    (continuous_upaPsi6 hLy hz x₀ y₀)).intervalIntegrable _ _

/-- Closed-form single integral for the `(2, 2)` entry of `upaSingleInt3x3`. -/
theorem integral_upaPsi2_sub_z0_sq_mul_upaPsi4 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, (upaPsi2 L_y x₀ y₀ z₀ x - z₀ ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x) =
      2 * L_x * upaPhi2 L_x L_y x₀ y₀ z₀ -
        (4 * L_y)⁻¹ * (upaCosXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          upaCosXMinus L_x x₀ z₀ * upaGammaYMinus L_x L_y x₀ y₀ z₀ +
          upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          upaCosYMinus L_y y₀ z₀ * upaGammaXMinus L_x L_y x₀ y₀ z₀) := by
  have hint2 : IntervalIntegrable (upaPsi2 L_y x₀ y₀ z₀) volume (-L_x) L_x :=
    (continuous_upaPsi2 hLy hz x₀ y₀).intervalIntegrable _ _
  have hint00 := ii_psi2_sub_sq_psi4 hLy hz x₀ y₀ (-L_x) L_x
  have hint11 := ii_sq_add_z0_sq_psi4 hLy hz x₀ y₀ (-L_x) L_x
  have htr : ∫ x in (-L_x)..L_x, (upaPsi2 L_y x₀ y₀ z₀ x - z₀ ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x) =
      2 * (∫ x in (-L_x)..L_x, upaPsi2 L_y x₀ y₀ z₀ x) -
        (∫ x in (-L_x)..L_x, (upaPsi2 L_y x₀ y₀ z₀ x - (x - x₀) ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x)) -
        (∫ x in (-L_x)..L_x, ((x - x₀) ^ 2 + z₀ ^ 2) * upaPsi4 L_y x₀ y₀ z₀ x) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint2.const_mul 2) hint00,
      ← intervalIntegral.integral_sub ((hint2.const_mul 2).sub hint00) hint11]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
  have hphi : ∫ x in (-L_x)..L_x, upaPsi2 L_y x₀ y₀ z₀ x =
      2 * L_x * upaPhi2 L_x L_y x₀ y₀ z₀ := by
    rw [upaPhi2_eq_integral_upaPsi2 hLx hLy hz, mul_inv_cancel_left₀ (by positivity)]
  rw [htr, hphi, integral_upaPsi2_sub_sq_mul_upaPsi4 hLx hLy hz,
    integral_sq_add_z0_sq_mul_upaPsi4 hLx hLy hz]
  ring

/-- Exact closed-form evaluation of `upaSingleInt3x3` into `\overline{W}^{3\times 3}`
(`prop:UPA3x3`, `sec:UPA3x32x3`). -/
theorem upaSingleInt3x3_eq_upaAsymGram3x3 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    (upaSingleInt3x3 L_x L_y x₀ y₀ z₀).map Complex.ofReal =
      upaAsymGram3x3 L_x L_y x₀ y₀ z₀ := by
  have hLx0 := hLx.ne'; have hLy0 := hLy.ne'
  rw [upaSingleInt3x3_def, upaAsymGram3x3_def]; dsimp only
  refine smul_of_mat3_map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (first
      | rw [integral_upaPsi2_sub_sq_mul_upaPsi4 hLx hLy hz]
      | rw [integral_neg_sub_mul_upaPsi3 hLy hz]
      | rw [integral_z0_mul_sub_mul_upaPsi4 hLy hz]
      | rw [integral_sq_add_z0_sq_mul_upaPsi4 hLx hLy hz]
      | rw [integral_z0_mul_upaPsi3 hLy hz]
      | rw [integral_upaPsi2_sub_z0_sq_mul_upaPsi4 hLx hLy hz]) <;>
    field_simp <;> ring

/-- Exact closed-form evaluation of `upaDoubleInt3x3` into `\overline{W}^{3\times 3}`. -/
theorem upaDoubleInt3x3_eq_upaAsymGram3x3 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    (upaDoubleInt3x3 L_x L_y x₀ y₀ z₀).map Complex.ofReal =
      upaAsymGram3x3 L_x L_y x₀ y₀ z₀ := by
  rw [upaDoubleInt3x3_eq_upaSingleInt3x3 hLx hLy hz,
    upaSingleInt3x3_eq_upaAsymGram3x3 hLx hLy hz]

end Eval3x3

/-! ### 3. Closed-Form `2 × 3` Single-Integral Evaluation (`prop:UPA2x3`) -/

section Eval2x3

private lemma hasDerivAt_edge_2x3_00 {z₀ : ℝ} (hz : 0 < z₀) (x₀ a x : ℝ) :
    HasDerivAt
      (fun t ↦ (a / upaR a z₀) * Real.arctan ((t - x₀) / upaR a z₀) -
        (z₀ ^ 2 * (t - x₀) / upaS x₀ z₀ t ^ 2) * (a / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)))
      ((3 * (x - x₀) ^ 2 * z₀ ^ 2 / upaS x₀ z₀ x ^ 4 +
          (x - x₀) ^ 4 / upaS x₀ z₀ x ^ 4) * (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)) +
        (2 * (x - x₀) ^ 2 * z₀ ^ 2 / upaS x₀ z₀ x ^ 2) *
          (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2)) x := by
  have hs := upaS_ne hz x₀ x; have hr := upaR_ne hz a
  have hq : (x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have h1 := (hasDerivAt_arctan_sub_div_upaR hz x₀ a x).const_mul (a / upaR a z₀)
  have h2 : HasDerivAt (fun t ↦ z₀ ^ 2 * (t - x₀) / upaS x₀ z₀ t ^ 2)
      (z₀ ^ 2 * (z₀ ^ 2 - (x - x₀) ^ 2) / upaS x₀ z₀ x ^ 4) x := by
    refine (((hasDerivAt_u x₀ x).const_mul (z₀ ^ 2)).div
      ((hasDerivAt_upaS hz x₀ x).fun_pow 2) (pow_ne_zero 2 hs)).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    field_simp; rw [upaS_sq]; ring
  have h3 : HasDerivAt (fun t ↦ a / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2))
      (-(2 * (x - x₀) * a) / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2) x := by
    refine ((hasDerivAt_const x a).div (hasDerivAt_quad3 x₀ (a ^ 2) z₀ x) hq).congr_deriv ?_
    field_simp; ring
  refine (h1.sub (h2.fun_mul h3)).congr_deriv ?_
  field_simp; simp only [upaS_four, upaS_sq]; ring

private lemma hasDerivAt_u_div_s_cube_mul_gy {z₀ : ℝ} (hz : 0 < z₀) (L_y x₀ y₀ x : ℝ) :
    HasDerivAt
      (fun t ↦ ((t - x₀) / upaS x₀ z₀ t) ^ 3 * upaGy L_y x₀ y₀ z₀ t)
      ((3 * (x - x₀) ^ 2 * z₀ ^ 2 / upaS x₀ z₀ x ^ 4) *
          (upaGy L_y x₀ y₀ z₀ x / upaS x₀ z₀ x) -
        ((x - x₀) ^ 4 / upaS x₀ z₀ x ^ 4) *
          ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
            (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2))) x := by
  have hs := upaS_ne hz x₀ x
  have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hratio : HasDerivAt (fun t ↦ (t - x₀) / upaS x₀ z₀ t)
      (z₀ ^ 2 / upaS x₀ z₀ x ^ 3) x := by
    refine ((hasDerivAt_u x₀ x).div (hasDerivAt_upaS hz x₀ x) hs).congr_deriv ?_
    field_simp; rw [upaS_sq]; ring
  refine ((hratio.fun_pow 3).fun_mul (hasDerivAt_upaGy hz L_y x₀ y₀ x)).congr_deriv ?_
  simp only [Nat.reduceSub, div_pow]
  field_simp; ring

private lemma alg_psi6_00_identity {L_y u z₀ y₀ s dp dm gy : ℝ}
    (hLy : L_y ≠ 0) (hs : s ≠ 0) (hdp : dp ≠ 0) (hdm : dm ≠ 0)
    (hs2 : s ^ 2 = u ^ 2 + z₀ ^ 2) :
    (16 * L_y)⁻¹ *
      (((3 * u ^ 2 * z₀ ^ 2 / s ^ 4 + u ^ 4 / s ^ 4) * ((L_y - y₀) / dp) +
          (2 * u ^ 2 * z₀ ^ 2 / s ^ 2) * ((L_y - y₀) / dp ^ 2)) +
        ((3 * u ^ 2 * z₀ ^ 2 / s ^ 4 + u ^ 4 / s ^ 4) * ((L_y + y₀) / dm) +
          (2 * u ^ 2 * z₀ ^ 2 / s ^ 2) * ((L_y + y₀) / dm ^ 2)) +
        ((3 * u ^ 2 * z₀ ^ 2 / s ^ 4) * (gy / s) -
          (u ^ 4 / s ^ 4) * ((L_y - y₀) / dp + (L_y + y₀) / dm))) =
      u ^ 2 * z₀ ^ 2 * ((2 * L_y)⁻¹ * ((4 * s ^ 2)⁻¹ *
        ((L_y - y₀) / dp ^ 2 + (L_y + y₀) / dm ^ 2) +
        (3 / (8 * s ^ 4)) * ((L_y - y₀) / dp + (L_y + y₀) / dm + gy / s))) := by
  have hs3 : s ^ 3 = s * (u ^ 2 + z₀ ^ 2) := by
    rw [show s ^ 3 = s * s ^ 2 by ring, hs2]
  field_simp
  simp only [hs2, hs3]
  ring

private lemma hasDerivAt_edge_sum_mul {F : ℝ → ℝ} {L_y z₀ : ℝ} (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) {f g h f' g' h' : ℝ → ℝ} (c : ℝ)
    (hF : ∀ t, F t = c * (f t + g t + h t))
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hh : ∀ x, HasDerivAt h (h' x) x) {rhs : ℝ → ℝ}
    (hrhs : ∀ x, upaS x₀ z₀ x ≠ 0 → L_y ≠ 0 →
      (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 →
      (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 →
      c * (f' x + g' x + h' x) = rhs x) :
    ∀ x, HasDerivAt F (rhs x) x := fun x ↦
  ((((hf x).add (hg x)).add (hh x)).const_mul c |>.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by rw [hF t]; rfl)).congr_deriv
    (hrhs x (upaS_ne hz x₀ x) hLy.ne' (by positivity) (by positivity))

private lemma sqrt_eval_00_identity {L_x L_y x₀ y₀ z₀ sxp sxm ryp rym dpp dpm dmp dmm
    gxp gxm gyp gym : ℝ} (hLy : L_y ≠ 0) (hsxp : sxp ≠ 0) (hsxm : sxm ≠ 0)
    (hryp : ryp ≠ 0) (hrym : rym ≠ 0) (hdpp : dpp ≠ 0) (hdpm : dpm ≠ 0)
    (hdmp : dmp ≠ 0) (hdmm : dmm ≠ 0)
    (hsxp2 : sxp ^ 2 = (L_x - x₀) ^ 2 + z₀ ^ 2)
    (hsxm2 : sxm ^ 2 = (L_x + x₀) ^ 2 + z₀ ^ 2)
    (_hdpp2 : dpp ^ 2 = (L_x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)
    (_hdpm2 : dpm ^ 2 = (L_x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)
    (_hdmp2 : dmp ^ 2 = (L_x + x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)
    (_hdmm2 : dmm ^ 2 = (L_x + x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2) :
    (16 * L_y)⁻¹ *
        (((L_y - y₀) / ryp) * gxp + ((L_y + y₀) / rym) * gxm +
          (((L_x - x₀) / sxp) ^ 3 * gyp - ((-L_x - x₀) / sxm) ^ 3 * gym) -
          (z₀ ^ 2 * (L_x - x₀) / ((L_x - x₀) ^ 2 + z₀ ^ 2) *
              ((L_y - y₀) / dpp ^ 2 + (L_y + y₀) / dpm ^ 2) -
            z₀ ^ 2 * (-L_x - x₀) / ((L_x + x₀) ^ 2 + z₀ ^ 2) *
              ((L_y - y₀) / dmp ^ 2 + (L_y + y₀) / dmm ^ 2))) =
      (16 * L_y)⁻¹ *
        (((L_y - y₀) / ryp) * gxp + ((L_y + y₀) / rym) * gxm +
          ((L_x - x₀) / sxp) ^ 3 * gyp + ((L_x + x₀) / sxm) ^ 3 * gym -
          (z₀ / sxp) ^ 2 * (((L_x - x₀) * (L_y - y₀)) / dpp ^ 2 +
              ((L_x - x₀) * (L_y + y₀)) / dpm ^ 2) -
          (z₀ / sxm) ^ 2 * (((L_x + x₀) * (L_y - y₀)) / dmp ^ 2 +
              ((L_x + x₀) * (L_y + y₀)) / dmm ^ 2)) := by
  have hsxp3 : sxp ^ 3 = sxp * ((L_x - x₀) ^ 2 + z₀ ^ 2) := by
    rw [show sxp ^ 3 = sxp * sxp ^ 2 by ring, hsxp2]
  have hsxm3 : sxm ^ 3 = sxm * ((L_x + x₀) ^ 2 + z₀ ^ 2) := by
    rw [show sxm ^ 3 = sxm * sxm ^ 2 by ring, hsxm2]
  rw [← hsxp2, ← hsxm2]; field_simp; ring

/-- Closed-form single integral for `(x - x₀)^2 * z₀^2 * ψ₆(x)`. -/
theorem integral_sq_mul_z0_sq_mul_upaPsi6 {L_x L_y z₀ : ℝ} (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, (x - x₀) ^ 2 * z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x =
      (16 * L_y)⁻¹ *
        (upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          upaCosYMinus L_y y₀ z₀ * upaGammaXMinus L_x L_y x₀ y₀ z₀ +
          upaCosXPlus L_x x₀ z₀ ^ 3 * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          upaCosXMinus L_x x₀ z₀ ^ 3 * upaGammaYMinus L_x L_y x₀ y₀ z₀ -
          upaSinXPlus L_x x₀ z₀ ^ 2 *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) -
          upaSinXMinus L_x x₀ z₀ ^ 2 *
            (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀)) := by
  let F : ℝ → ℝ := fun t ↦ (16 * L_y)⁻¹ *
    (((L_y - y₀) / upaR (L_y - y₀) z₀) * Real.arctan ((t - x₀) / upaR (L_y - y₀) z₀) +
      ((L_y + y₀) / upaR (L_y + y₀) z₀) * Real.arctan ((t - x₀) / upaR (L_y + y₀) z₀) +
      ((t - x₀) / upaS x₀ z₀ t) ^ 3 * upaGy L_y x₀ y₀ z₀ t -
      (z₀ ^ 2 * (t - x₀) / upaS x₀ z₀ t ^ 2) *
        ((L_y - y₀) / ((t - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
          (L_y + y₀) / ((t - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)))
  have hF : ∀ x, HasDerivAt F ((x - x₀) ^ 2 * z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) x :=
    hasDerivAt_edge_sum_mul hLy hz x₀ y₀ (16 * L_y)⁻¹ (fun t ↦ by simp only [F]; ring)
      (hasDerivAt_edge_2x3_00 hz x₀ (L_y - y₀))
      (hasDerivAt_edge_2x3_00 hz x₀ (L_y + y₀))
      (hasDerivAt_u_div_s_cube_mul_gy hz L_y x₀ y₀)
      fun x hs hLy0 hdp hdm ↦ by
        rw [upaPsi6_eq_slice hLy hz]
        exact alg_psi6_00_identity hLy0 hs hdp hdm (upaS_sq x₀ z₀ x)
  rw [integral_ftc (-L_x) L_x hF
    ((((continuous_id.sub continuous_const).pow 2).mul continuous_const).mul
      (continuous_upaPsi6 hLy hz x₀ y₀))]
  dsimp only [F]
  have hdiff : ∀ a b b' c d d' e e' f f' : ℝ,
      (16 * L_y)⁻¹ * (a * b + c * d + e - f) - (16 * L_y)⁻¹ * (a * b' + c * d' + e' - f') =
        (16 * L_y)⁻¹ * (a * (b - b') + c * (d - d') + (e - e') - (f - f')) :=
    fun _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hdiff, arctan_upaR_sub, arctan_upaR_sub, upaGy_at_neg, upaGy_at_pos, upaS_sq, upaS_sq,
    ← upaVertexDistMP_sq L_x, ← upaVertexDistMM_sq L_x,
    ← upaVertexDistPP_sq L_x, ← upaVertexDistPM_sq L_x,
    upaCosYPlus_def, upaCosYMinus_def, upaGammaXPlus_def, upaGammaXMinus_def,
    upaCosXPlus_def, upaCosXMinus_def, upaSinXPlus_def, upaSinXMinus_def,
    upaSigmaPP_def, upaSigmaPM_def, upaSigmaMP_def, upaSigmaMM_def,
    upaR_def, upaR_def, upaS_def, upaS_def, show (-L_x - x₀) ^ 2 = (L_x + x₀) ^ 2 by ring]
  exact sqrt_eval_00_identity hLy.ne' (by positivity) (by positivity) (by positivity)
    (by positivity) (upaVertexDistPP_pos hz L_x L_y x₀ y₀).ne'
    (upaVertexDistPM_pos hz L_x L_y x₀ y₀).ne'
    (upaVertexDistMP_pos hz L_x L_y x₀ y₀).ne'
    (upaVertexDistMM_pos hz L_x L_y x₀ y₀).ne'
    (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
    (upaVertexDistPP_sq L_x L_y x₀ y₀ z₀) (upaVertexDistPM_sq L_x L_y x₀ y₀ z₀)
    (by rw [upaVertexDistMP_sq]; ring) (by rw [upaVertexDistMM_sq]; ring)

/-- Closed-form single integral for the `(0, 0)` entry of `upaSingleInt2x3`. -/
theorem integral_upaPsi2_sub_sq_mul_upaPsi4_add_z0_sq_upaPsi6 {L_x L_y z₀ : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x,
        (upaPsi2 L_y x₀ y₀ z₀ x -
          (x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x)) =
      L_x * upaPhi2 L_x L_y x₀ y₀ z₀ +
        (16 * L_y)⁻¹ * (-upaCosYPlus L_y y₀ z₀ * upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosXPlus L_x x₀ z₀ ^ 2) * upaCosXPlus L_x x₀ z₀ *
            upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosXMinus L_x x₀ z₀ ^ 2) * upaCosXMinus L_x x₀ z₀ *
            upaGammaYMinus L_x L_y x₀ y₀ z₀ -
          upaCosYMinus L_y y₀ z₀ * upaGammaXMinus L_x L_y x₀ y₀ z₀ +
          upaSinXPlus L_x x₀ z₀ ^ 2 *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaPM L_x L_y x₀ y₀ z₀) +
          upaSinXMinus L_x x₀ z₀ ^ 2 *
            (upaSigmaMP L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀)) := by
  have hint1 := ii_psi2_sub_sq_psi4 hLy hz x₀ y₀ (-L_x) L_x
  have hint2 := ii_sq_z0_sq_psi6 hLy hz x₀ y₀ (-L_x) L_x
  have hsub : ∫ x in (-L_x)..L_x,
      (upaPsi2 L_y x₀ y₀ z₀ x -
        (x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x)) =
      (∫ x in (-L_x)..L_x,
        (upaPsi2 L_y x₀ y₀ z₀ x - (x - x₀) ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x)) -
      (∫ x in (-L_x)..L_x, (x - x₀) ^ 2 * z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
  rw [hsub, integral_upaPsi2_sub_sq_mul_upaPsi4 hLx hLy hz,
    integral_sq_mul_z0_sq_mul_upaPsi6 hLy hz]
  ring

/-- Closed-form single integral for the `(0, 1)` entry of `upaSingleInt2x3`. -/
theorem integral_neg_sub_mul_upaPsi3_add_z0_sq_upaPsi5 {L_x L_y z₀ : ℝ}
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x,
        -(x - x₀) * (upaPsi3 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi5 L_y x₀ y₀ z₀ x) =
      (16 * L_y)⁻¹ * (4 * upaLogRatio L_x L_y x₀ y₀ z₀ -
        z₀ ^ 2 * (upaVertexDistPP L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) +
          upaVertexDistMM L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) -
          upaVertexDistPM L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ) -
          upaVertexDistMP L_x L_y x₀ y₀ z₀ ^ (-2 : ℝ))) := by
  let F : ℝ → ℝ := fun t ↦ (16 * L_y)⁻¹ *
    (2 * (Real.log ((t - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) -
        Real.log ((t - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)) -
      z₀ ^ 2 * (((t - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)⁻¹ -
        ((t - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)⁻¹))
  have hF : ∀ x, HasDerivAt F
      (-(x - x₀) * (upaPsi3 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi5 L_y x₀ y₀ z₀ x)) x := by
    intro x
    have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
    have hLy0 := hLy.ne'
    have hqp := hasDerivAt_quad3 x₀ ((L_y - y₀) ^ 2) z₀ x
    have hqm := hasDerivAt_quad3 x₀ ((L_y + y₀) ^ 2) z₀ x
    refine (((((hqp.log hdp).sub (hqm.log hdm)).const_mul 2).sub
      (((hqp.inv hdp).sub (hqm.inv hdm)).const_mul (z₀ ^ 2))).const_mul
      (16 * L_y)⁻¹).congr_deriv ?_
    rw [upaPsi3_eq_slice hLy hz, upaPsi5_eq_slice hLy hz]; field_simp; ring
  rw [integral_ftc (-L_x) L_x hF
    ((continuous_id.sub continuous_const).neg.mul
      ((continuous_upaPsi3 hLy hz x₀ y₀).add
        (continuous_const.mul (continuous_upaPsi5 hLy hz x₀ y₀))))]
  dsimp only [F]
  have hsplit : ∀ a b a' b' c d c' d' : ℝ,
      (16 * L_y)⁻¹ * (2 * (a - b) - z₀ ^ 2 * (c - d)) -
        (16 * L_y)⁻¹ * (2 * (a' - b') - z₀ ^ 2 * (c' - d')) =
        (16 * L_y)⁻¹ * (2 * ((a - b) - (a' - b')) - z₀ ^ 2 * ((c + d') - (d + c'))) :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hsplit, upaLogRatio_eq_log_quad hz,
    ← upaVertexDistMP_sq L_x, ← upaVertexDistMM_sq L_x,
    ← upaVertexDistPP_sq L_x, ← upaVertexDistPM_sq L_x]
  have hpp := upaVertexDistPP_pos hz L_x L_y x₀ y₀
  have hpm := upaVertexDistPM_pos hz L_x L_y x₀ y₀
  have hmp := upaVertexDistMP_pos hz L_x L_y x₀ y₀
  have hmm := upaVertexDistMM_pos hz L_x L_y x₀ y₀
  rw [Real.rpow_neg hpp.le, Real.rpow_neg hmm.le, Real.rpow_neg hpm.le, Real.rpow_neg hmp.le,
    Real.rpow_two, Real.rpow_two, Real.rpow_two, Real.rpow_two]
  ring

private lemma hasDerivAt_z0_div_s_cube_mul_gy {z₀ : ℝ} (hz : 0 < z₀) (L_y x₀ y₀ x : ℝ) :
    HasDerivAt
      (fun t ↦ (z₀ / upaS x₀ z₀ t) ^ 3 * upaGy L_y x₀ y₀ z₀ t)
      (-(3 * (x - x₀) * z₀ ^ 3 / upaS x₀ z₀ x ^ 4) *
          (upaGy L_y x₀ y₀ z₀ x / upaS x₀ z₀ x) -
        ((x - x₀) * z₀ ^ 3 / upaS x₀ z₀ x ^ 4) *
          ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
            (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2))) x := by
  have hs := upaS_ne hz x₀ x
  have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hinv : HasDerivAt (fun t ↦ z₀ / upaS x₀ z₀ t)
      (-(z₀ * (x - x₀) / upaS x₀ z₀ x ^ 3)) x := by
    refine ((hasDerivAt_const x z₀).div (hasDerivAt_upaS hz x₀ x) hs).congr_deriv ?_
    field_simp; rw [upaS_sq]; ring
  refine ((hinv.fun_pow 3).fun_mul (hasDerivAt_upaGy hz L_y x₀ y₀ x)).congr_deriv ?_
  simp only [Nat.reduceSub, div_pow]
  field_simp; ring

private lemma hasDerivAt_edge_2x3_02 {z₀ : ℝ} (hz : 0 < z₀) (x₀ a x : ℝ) :
    HasDerivAt
      (fun t ↦ (z₀ ^ 3 / upaS x₀ z₀ t ^ 2) * (a / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)))
      (-(2 * (x - x₀) * z₀ ^ 3 / upaS x₀ z₀ x ^ 4) * (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)) -
        (2 * (x - x₀) * z₀ ^ 3 / upaS x₀ z₀ x ^ 2) *
          (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2)) x := by
  have hs := upaS_ne hz x₀ x; have hq : (x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t ↦ z₀ ^ 2 * (z₀ / upaS x₀ z₀ t ^ 2))
      (-(2 * (x - x₀) * z₀ ^ 3 / upaS x₀ z₀ x ^ 4)) x := by
    refine (((hasDerivAt_const x z₀).div
      ((hasDerivAt_upaS hz x₀ x).fun_pow 2) (pow_ne_zero 2 hs)).const_mul (z₀ ^ 2)).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    field_simp; rw [upaS_sq]; ring
  have h2 : HasDerivAt (fun t ↦ a / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2))
      (-(2 * (x - x₀) * a) / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2) x := by
    refine ((hasDerivAt_const x a).div (hasDerivAt_quad3 x₀ (a ^ 2) z₀ x) hq).congr_deriv ?_
    field_simp; ring
  refine ((h1.fun_mul h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · ring
  · field_simp; rw [upaS_sq]; ring

private lemma alg_psi6_02_identity {L_y u z₀ y₀ s dp dm gy : ℝ}
    (hLy : L_y ≠ 0) (hs : s ≠ 0) (hdp : dp ≠ 0) (hdm : dm ≠ 0)
    (hs2 : s ^ 2 = u ^ 2 + z₀ ^ 2) :
    -(16 * L_y)⁻¹ *
      ((-(2 * u * z₀ ^ 3 / s ^ 4) * ((L_y - y₀) / dp) -
          (2 * u * z₀ ^ 3 / s ^ 2) * ((L_y - y₀) / dp ^ 2)) +
        (-(2 * u * z₀ ^ 3 / s ^ 4) * ((L_y + y₀) / dm) -
          (2 * u * z₀ ^ 3 / s ^ 2) * ((L_y + y₀) / dm ^ 2)) +
        (-(3 * u * z₀ ^ 3 / s ^ 4) * (gy / s) -
          (u * z₀ ^ 3 / s ^ 4) * ((L_y - y₀) / dp + (L_y + y₀) / dm))) =
      u * z₀ ^ 3 * ((2 * L_y)⁻¹ * ((4 * s ^ 2)⁻¹ *
        ((L_y - y₀) / dp ^ 2 + (L_y + y₀) / dm ^ 2) +
        (3 / (8 * s ^ 4)) * ((L_y - y₀) / dp + (L_y + y₀) / dm + gy / s))) := by
  have hs3 : s ^ 3 = s * (u ^ 2 + z₀ ^ 2) := by
    rw [show s ^ 3 = s * s ^ 2 by ring, hs2]
  field_simp
  simp only [hs2, hs3]
  ring

/-- Closed-form single integral for the `(0, 2)` entry of `upaSingleInt2x3`. -/
theorem integral_sub_mul_z0_cube_mul_upaPsi6 {L_x L_y z₀ : ℝ} (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, (x - x₀) * z₀ ^ 3 * upaPsi6 L_y x₀ y₀ z₀ x =
      ((2 * L_x) / (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2)) *
        upaW2x3SmoothEntry13 L_x L_y x₀ y₀ z₀ := by
  by_cases hLx0 : L_x = 0
  · subst hLx0; simp
  let F : ℝ → ℝ := fun t ↦ -(16 * L_y)⁻¹ *
    ((z₀ ^ 3 / upaS x₀ z₀ t ^ 2) *
        ((L_y - y₀) / ((t - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
          (L_y + y₀) / ((t - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)) +
      (z₀ / upaS x₀ z₀ t) ^ 3 * upaGy L_y x₀ y₀ z₀ t)
  have hF : ∀ x, HasDerivAt F ((x - x₀) * z₀ ^ 3 * upaPsi6 L_y x₀ y₀ z₀ x) x :=
    hasDerivAt_edge_sum_mul hLy hz x₀ y₀ (-(16 * L_y)⁻¹) (fun t ↦ by simp only [F]; ring)
      (hasDerivAt_edge_2x3_02 hz x₀ (L_y - y₀))
      (hasDerivAt_edge_2x3_02 hz x₀ (L_y + y₀))
      (hasDerivAt_z0_div_s_cube_mul_gy hz L_y x₀ y₀)
      fun x hs hLy0 hdp hdm ↦ by
        rw [upaPsi6_eq_slice hLy hz]
        exact alg_psi6_02_identity hLy0 hs hdp hdm (upaS_sq x₀ z₀ x)
  rw [integral_ftc (-L_x) L_x hF
    (((continuous_id.sub continuous_const).mul continuous_const).mul
      (continuous_upaPsi6 hLy hz x₀ y₀)),
    upaW2x3SmoothEntry13_def]
  dsimp only [F]
  rw [upaGy_at_neg, upaGy_at_pos, upaS_sq, upaS_sq,
    ← upaVertexDistMP_sq L_x, ← upaVertexDistMM_sq L_x,
    ← upaVertexDistPP_sq L_x, ← upaVertexDistPM_sq L_x,
    upaSinXPlus_def, upaSinXMinus_def, upaS_def, upaS_def,
    show (-L_x - x₀) ^ 2 = (L_x + x₀) ^ 2 by ring]
  have hD : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hLy0 := hLy.ne'
  field_simp; ring

private lemma hasDerivAt_edge_2x3_11 {z₀ : ℝ} (hz : 0 < z₀) (x₀ a x : ℝ) :
    HasDerivAt
      (fun t ↦ (4 - (a / upaR a z₀) ^ 2) * (a / upaR a z₀) *
          Real.arctan ((t - x₀) / upaR a z₀) +
        (z₀ / upaR a z₀) ^ 2 * ((t - x₀) * a / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)))
      (((4 * (x - x₀) ^ 2 + 3 * z₀ ^ 2) / upaS x₀ z₀ x ^ 2) *
          (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)) +
        2 * z₀ ^ 2 * (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2) -
        ((x - x₀) ^ 2 / upaS x₀ z₀ x ^ 2) *
          (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2))) x := by
  have hr := upaR_ne hz a; have hs := upaS_ne hz x₀ x
  have hq : (x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have h1 := (hasDerivAt_arctan_sub_div_upaR hz x₀ a x).const_mul
    ((4 - (a / upaR a z₀) ^ 2) * (a / upaR a z₀))
  have h2 : HasDerivAt (fun t ↦ (t - x₀) * a / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2))
      (a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) -
        2 * (x - x₀) ^ 2 * a / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2) x := by
    refine (((hasDerivAt_u x₀ x).mul_const a).div
      (hasDerivAt_quad3 x₀ (a ^ 2) z₀ x) hq).congr_deriv ?_
    field_simp
  refine (h1.add (h2.const_mul ((z₀ / upaR a z₀) ^ 2))).congr_deriv ?_
  have haz : a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hsz : (x - x₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  rw [div_pow, upaR_sq]; field_simp; simp only [upaR_sq, upaS_sq]; ring

private lemma alg_psi6_11_identity {L_y u z₀ y₀ s dp dm gy : ℝ}
    (hLy : L_y ≠ 0) (hs : s ≠ 0) (hdp : dp ≠ 0) (hdm : dm ≠ 0)
    (hs2 : s ^ 2 = u ^ 2 + z₀ ^ 2) :
    (16 * L_y)⁻¹ *
      (-((z₀ ^ 2 / s ^ 3) * gy - (u ^ 2 / s ^ 2) * ((L_y - y₀) / dp + (L_y + y₀) / dm)) +
        (((4 * u ^ 2 + 3 * z₀ ^ 2) / s ^ 2) * ((L_y - y₀) / dp) +
          2 * z₀ ^ 2 * ((L_y - y₀) / dp ^ 2) - (u ^ 2 / s ^ 2) * ((L_y - y₀) / dp)) +
        (((4 * u ^ 2 + 3 * z₀ ^ 2) / s ^ 2) * ((L_y + y₀) / dm) +
          2 * z₀ ^ 2 * ((L_y + y₀) / dm ^ 2) - (u ^ 2 / s ^ 2) * ((L_y + y₀) / dm))) =
      u ^ 2 * ((2 * L_y)⁻¹ * ((2 * s ^ 2)⁻¹ * ((L_y - y₀) / dp + (L_y + y₀) / dm + gy / s)) +
          z₀ ^ 2 * ((2 * L_y)⁻¹ * ((4 * s ^ 2)⁻¹ * ((L_y - y₀) / dp ^ 2 + (L_y + y₀) / dm ^ 2) +
            (3 / (8 * s ^ 4)) * ((L_y - y₀) / dp + (L_y + y₀) / dm + gy / s)))) +
        z₀ ^ 4 * ((2 * L_y)⁻¹ * ((4 * s ^ 2)⁻¹ * ((L_y - y₀) / dp ^ 2 + (L_y + y₀) / dm ^ 2) +
          (3 / (8 * s ^ 4)) * ((L_y - y₀) / dp + (L_y + y₀) / dm + gy / s))) -
        ((2 * L_y * s)⁻¹ * gy) / 2 := by
  have hs3 : s ^ 3 = s * (u ^ 2 + z₀ ^ 2) := by
    rw [show s ^ 3 = s * s ^ 2 by ring, hs2]
  have hs4 : s ^ 4 = (u ^ 2 + z₀ ^ 2) ^ 2 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
  field_simp
  simp only [hs2, hs3, hs4]
  ring

private lemma hasDerivAt_neg_u_div_s_mul_gy {z₀ : ℝ} (hz : 0 < z₀) (L_y x₀ y₀ x : ℝ) :
    HasDerivAt (fun t ↦ -(((t - x₀) / upaS x₀ z₀ t) * upaGy L_y x₀ y₀ z₀ t))
      (-((z₀ ^ 2 / upaS x₀ z₀ x ^ 3) * upaGy L_y x₀ y₀ z₀ x -
        ((x - x₀) ^ 2 / upaS x₀ z₀ x ^ 2) *
          ((L_y - y₀) / ((x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2) +
            (L_y + y₀) / ((x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)))) x :=
  (hasDerivAt_u_div_s_mul_gy hz L_y x₀ y₀ x).neg

/-- Closed-form single integral for the `(1, 1)` entry of `upaSingleInt2x3`. -/
theorem integral_sq_mul_upaPsi4_add_z0_sq_upaPsi6_add_z0_pow4_upaPsi6 {L_x L_y z₀ : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x,
        ((x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) +
          z₀ ^ 4 * upaPsi6 L_y x₀ y₀ z₀ x) =
      L_x * upaPhi2 L_x L_y x₀ y₀ z₀ +
        (16 * L_y)⁻¹ * (-upaCosXPlus L_x x₀ z₀ * upaGammaYPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosYPlus L_y y₀ z₀ ^ 2) * upaCosYPlus L_y y₀ z₀ *
            upaGammaXPlus L_x L_y x₀ y₀ z₀ +
          (4 - upaCosYMinus L_y y₀ z₀ ^ 2) * upaCosYMinus L_y y₀ z₀ *
            upaGammaXMinus L_x L_y x₀ y₀ z₀ -
          upaCosXMinus L_x x₀ z₀ * upaGammaYMinus L_x L_y x₀ y₀ z₀ +
          upaSinYPlus L_y y₀ z₀ ^ 2 *
            (upaSigmaPP L_x L_y x₀ y₀ z₀ + upaSigmaMP L_x L_y x₀ y₀ z₀) +
          upaSinYMinus L_y y₀ z₀ ^ 2 *
            (upaSigmaPM L_x L_y x₀ y₀ z₀ + upaSigmaMM L_x L_y x₀ y₀ z₀)) := by
  let F : ℝ → ℝ := fun t ↦ (16 * L_y)⁻¹ *
    (-(((t - x₀) / upaS x₀ z₀ t) * upaGy L_y x₀ y₀ z₀ t) +
      (4 - ((L_y - y₀) / upaR (L_y - y₀) z₀) ^ 2) * ((L_y - y₀) / upaR (L_y - y₀) z₀) *
        Real.arctan ((t - x₀) / upaR (L_y - y₀) z₀) +
      (4 - ((L_y + y₀) / upaR (L_y + y₀) z₀) ^ 2) * ((L_y + y₀) / upaR (L_y + y₀) z₀) *
        Real.arctan ((t - x₀) / upaR (L_y + y₀) z₀) +
      (z₀ / upaR (L_y - y₀) z₀) ^ 2 *
        ((t - x₀) * (L_y - y₀) / ((t - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)) +
      (z₀ / upaR (L_y + y₀) z₀) ^ 2 *
        ((t - x₀) * (L_y + y₀) / ((t - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)))
  have hF : ∀ x, HasDerivAt F
      ((x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) +
        z₀ ^ 4 * upaPsi6 L_y x₀ y₀ z₀ x - upaPsi2 L_y x₀ y₀ z₀ x / 2) x :=
    hasDerivAt_edge_sum_mul hLy hz x₀ y₀ (16 * L_y)⁻¹ (fun t ↦ by dsimp only [F]; ring)
      (hasDerivAt_neg_u_div_s_mul_gy hz L_y x₀ y₀)
      (hasDerivAt_edge_2x3_11 hz x₀ (L_y - y₀))
      (hasDerivAt_edge_2x3_11 hz x₀ (L_y + y₀))
      fun x hs hLy0 hdp hdm ↦ by
        rw [upaPsi2_eq_slice, upaPsi4_eq_slice hLy hz, upaPsi6_eq_slice hLy hz]
        exact alg_psi6_11_identity hLy0 hs hdp hdm (upaS_sq x₀ z₀ x)
  rw [integral_add_half_psi2 hLx hLy hz x₀ y₀ hF
    ((((continuous_id.sub continuous_const).pow 2).mul
      ((continuous_upaPsi4 hLy hz x₀ y₀).add
        (continuous_const.mul (continuous_upaPsi6 hLy hz x₀ y₀)))).add
      (continuous_const.mul (continuous_upaPsi6 hLy hz x₀ y₀)))]
  dsimp only [F]
  have hdiff : ∀ a a' b c c' d e e' f f' g g' : ℝ,
      (16 * L_y)⁻¹ * (-a + b * c + d * e + f + g) -
        (16 * L_y)⁻¹ * (-a' + b * c' + d * e' + f' + g') =
        (16 * L_y)⁻¹ * ((a' - a) + b * (c - c') + d * (e - e') + (f - f') + (g - g')) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hdiff, arctan_upaR_sub, arctan_upaR_sub, upaGy_at_neg, upaGy_at_pos,
    ← upaVertexDistMP_sq L_x, ← upaVertexDistMM_sq L_x,
    ← upaVertexDistPP_sq L_x, ← upaVertexDistPM_sq L_x,
    upaCosXPlus_def, upaCosXMinus_def, upaCosYPlus_def, upaCosYMinus_def,
    upaGammaXPlus_def, upaGammaXMinus_def, upaSinYPlus_def, upaSinYMinus_def,
    upaSigmaPP_def, upaSigmaPM_def, upaSigmaMP_def, upaSigmaMM_def,
    upaR_def, upaR_def, upaS_def, upaS_def, show (-L_x - x₀) ^ 2 = (L_x + x₀) ^ 2 by ring]
  have hLy0 := hLy.ne'
  have hsxp : Real.sqrt ((L_x - x₀) ^ 2 + z₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsxm : Real.sqrt ((L_x + x₀) ^ 2 + z₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hryp : Real.sqrt ((L_y - y₀) ^ 2 + z₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrym : Real.sqrt ((L_y + y₀) ^ 2 + z₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdpp := (upaVertexDistPP_pos hz L_x L_y x₀ y₀).ne'
  have hdpm := (upaVertexDistPM_pos hz L_x L_y x₀ y₀).ne'
  have hdmp := (upaVertexDistMP_pos hz L_x L_y x₀ y₀).ne'
  have hdmm := (upaVertexDistMM_pos hz L_x L_y x₀ y₀).ne'
  field_simp; ring

private lemma hasDerivAt_edge_2x3_12 {z₀ : ℝ} (hz : 0 < z₀) (x₀ a x : ℝ) :
    HasDerivAt
      (fun t ↦ (z₀ ^ 3 / upaR a z₀ ^ 2) * ((t - x₀) / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2)) +
        (z₀ / upaR a z₀) ^ 3 * Real.arctan ((t - x₀) / upaR a z₀))
      (2 * z₀ ^ 3 / ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2) x := by
  have hr := upaR_ne hz a; have hq : (x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t ↦ (t - x₀) / ((t - x₀) ^ 2 + a ^ 2 + z₀ ^ 2))
      (((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2 - 2 * (x - x₀) ^ 2) /
        ((x - x₀) ^ 2 + a ^ 2 + z₀ ^ 2) ^ 2) x := by
    refine ((hasDerivAt_u x₀ x).div (hasDerivAt_quad3 x₀ (a ^ 2) z₀ x) hq).congr_deriv ?_
    field_simp
  refine ((h1.const_mul (z₀ ^ 3 / upaR a z₀ ^ 2)).add
    ((hasDerivAt_arctan_sub_div_upaR hz x₀ a x).const_mul ((z₀ / upaR a z₀) ^ 3))).congr_deriv ?_
  have haz : a ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  rw [div_pow]; field_simp; simp only [upaR_sq]; ring

/-- Closed-form single integral for the `(1, 2)` entry of `upaSingleInt2x3`. -/
theorem integral_z0_cube_mul_upaPsi5 {L_x L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, z₀ ^ 3 * upaPsi5 L_y x₀ y₀ z₀ x =
      ((2 * L_x) / (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2)) *
        upaW2x3SmoothEntry23 L_x L_y x₀ y₀ z₀ := by
  by_cases hLx0 : L_x = 0
  · subst hLx0; simp
  let F : ℝ → ℝ := fun t ↦ (16 * L_y)⁻¹ *
    ((z₀ ^ 3 / upaR (L_y + y₀) z₀ ^ 2) *
        ((t - x₀) / ((t - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2)) -
      (z₀ ^ 3 / upaR (L_y - y₀) z₀ ^ 2) *
        ((t - x₀) / ((t - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2)) +
      (z₀ / upaR (L_y + y₀) z₀) ^ 3 * Real.arctan ((t - x₀) / upaR (L_y + y₀) z₀) -
      (z₀ / upaR (L_y - y₀) z₀) ^ 3 * Real.arctan ((t - x₀) / upaR (L_y - y₀) z₀))
  have hF : ∀ x, HasDerivAt F (z₀ ^ 3 * upaPsi5 L_y x₀ y₀ z₀ x) x := by
    intro x
    have hm := hasDerivAt_edge_2x3_12 hz x₀ (L_y + y₀) x
    have hp := hasDerivAt_edge_2x3_12 hz x₀ (L_y - y₀) x
    refine (((hm.sub hp).const_mul (16 * L_y)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [F, Pi.sub_apply]; ring
    · rw [upaPsi5_eq_slice hLy hz]
      have hdp : (x - x₀) ^ 2 + (L_y - y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
      have hdm : (x - x₀) ^ 2 + (L_y + y₀) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
      have hLy0 := hLy.ne'; field_simp; ring
  rw [integral_ftc (-L_x) L_x hF (continuous_const.mul (continuous_upaPsi5 hLy hz x₀ y₀))]
  dsimp only [F]
  have hdiff : ∀ a a' b b' c d d' e f f' : ℝ,
      (16 * L_y)⁻¹ * (a - b + c * d - e * f) -
        (16 * L_y)⁻¹ * (a' - b' + c * d' - e * f') =
        (16 * L_y)⁻¹ * ((a - a') - (b - b') + c * (d - d') - e * (f - f')) :=
    fun _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [hdiff, arctan_upaR_sub, arctan_upaR_sub, upaW2x3SmoothEntry23_def]
  dsimp only
  rw [← upaVertexDistMP_sq L_x, ← upaVertexDistMM_sq L_x,
    ← upaVertexDistPP_sq L_x, ← upaVertexDistPM_sq L_x,
    upaSinYPlus_def, upaSinYMinus_def, upaGammaXPlus_def, upaGammaXMinus_def,
    upaR_sq, upaR_sq, upaR_def, upaR_def]
  have hD : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  have hLy0 := hLy.ne'
  field_simp; ring

/-- Closed-form single integral for the `(2, 2)` entry of `upaSingleInt2x3`. -/
theorem integral_z0_sq_mul_upaPsi4_sub_z0_sq_upaPsi6 {L_x L_y z₀ : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    ∫ x in (-L_x)..L_x, z₀ ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x - z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) =
      ((2 * L_x) / (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2)) * upaW2x3Entry33 L_x L_y x₀ y₀ z₀ := by
  have hint00_3 := ii_psi2_sub_sq_psi4 hLy hz x₀ y₀ (-L_x) L_x
  have hint11_3 := ii_sq_add_z0_sq_psi4 hLy hz x₀ y₀ (-L_x) L_x
  have hint00_2 : IntervalIntegrable (fun x ↦ upaPsi2 L_y x₀ y₀ z₀ x -
      (x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x)) volume
      (-L_x) L_x :=
    ((continuous_upaPsi2 hLy hz x₀ y₀).sub
      (((continuous_id.sub continuous_const).pow 2).mul
        ((continuous_upaPsi4 hLy hz x₀ y₀).add
          (continuous_const.mul (continuous_upaPsi6 hLy hz x₀ y₀))))).intervalIntegrable _ _
  have hint11_2 : IntervalIntegrable (fun x ↦ (x - x₀) ^ 2 *
      (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) +
        z₀ ^ 4 * upaPsi6 L_y x₀ y₀ z₀ x) volume (-L_x) L_x :=
    ((((continuous_id.sub continuous_const).pow 2).mul
      ((continuous_upaPsi4 hLy hz x₀ y₀).add
        (continuous_const.mul (continuous_upaPsi6 hLy hz x₀ y₀)))).add
      (continuous_const.mul (continuous_upaPsi6 hLy hz x₀ y₀))).intervalIntegrable _ _
  have htr : ∫ x in (-L_x)..L_x,
      z₀ ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x - z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) =
      (∫ x in (-L_x)..L_x, (upaPsi2 L_y x₀ y₀ z₀ x - (x - x₀) ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x)) +
      (∫ x in (-L_x)..L_x, ((x - x₀) ^ 2 + z₀ ^ 2) * upaPsi4 L_y x₀ y₀ z₀ x) -
      (∫ x in (-L_x)..L_x, (upaPsi2 L_y x₀ y₀ z₀ x -
        (x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x))) -
      (∫ x in (-L_x)..L_x,
        (x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) +
          z₀ ^ 4 * upaPsi6 L_y x₀ y₀ z₀ x) := by
    rw [← intervalIntegral.integral_add hint00_3 hint11_3,
      ← intervalIntegral.integral_sub (hint00_3.add hint11_3) hint00_2,
      ← intervalIntegral.integral_sub ((hint00_3.add hint11_3).sub hint00_2) hint11_2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
  rw [htr, integral_upaPsi2_sub_sq_mul_upaPsi4 hLx hLy hz,
    integral_sq_add_z0_sq_mul_upaPsi4 hLx hLy hz,
    integral_upaPsi2_sub_sq_mul_upaPsi4_add_z0_sq_upaPsi6 hLx hLy hz,
    integral_sq_mul_upaPsi4_add_z0_sq_upaPsi6_add_z0_pow4_upaPsi6 hLx hLy hz,
    upaW2x3Entry33_def]
  dsimp only
  have hLx0 := hLx.ne'; have hLy0 := hLy.ne'
  have hD : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact closed-form evaluation of `upaSingleInt2x3` into the singularity-free form
`upaAsymGram2x3Smooth` (`prop:UPA2x3`, `sec:UPA3x32x3`). -/
theorem upaSingleInt2x3_eq_upaAsymGram2x3Smooth {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    (upaSingleInt2x3 L_x L_y x₀ y₀ z₀).map Complex.ofReal =
      upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀ := by
  have hLx0 := hLx.ne'; have hLy0 := hLy.ne'
  have hD : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  rw [upaSingleInt2x3_def, upaAsymGram2x3Smooth_def]; dsimp only
  refine smul_of_mat3_map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [integral_upaPsi2_sub_sq_mul_upaPsi4_add_z0_sq_upaPsi6 hLx hLy hz, upaW2x3Entry11_def]
    dsimp only; field_simp; ring
  · rw [integral_neg_sub_mul_upaPsi3_add_z0_sq_upaPsi5 hLy hz, upaW2x3Entry12_def]
    dsimp only; field_simp; ring
  · rw [integral_sub_mul_z0_cube_mul_upaPsi6 hLy hz]; field_simp
  · rw [integral_neg_sub_mul_upaPsi3_add_z0_sq_upaPsi5 hLy hz, upaW2x3Entry12_def]
    dsimp only; field_simp; ring
  · rw [integral_sq_mul_upaPsi4_add_z0_sq_upaPsi6_add_z0_pow4_upaPsi6 hLx hLy hz,
      upaW2x3Entry22_def]
    dsimp only; field_simp; ring
  · rw [integral_z0_cube_mul_upaPsi5 hLy hz]; field_simp
  · rw [integral_sub_mul_z0_cube_mul_upaPsi6 hLy hz]; field_simp
  · rw [integral_z0_cube_mul_upaPsi5 hLy hz]; field_simp
  · rw [integral_z0_sq_mul_upaPsi4_sub_z0_sq_upaPsi6 hLx hLy hz]; field_simp

/-- Exact closed-form evaluation of `upaDoubleInt2x3` into `upaAsymGram2x3Smooth`. -/
theorem upaDoubleInt2x3_eq_upaAsymGram2x3Smooth {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    (upaDoubleInt2x3 L_x L_y x₀ y₀ z₀).map Complex.ofReal =
      upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀ := by
  rw [upaDoubleInt2x3_eq_upaSingleInt2x3 hLx hLy hz,
    upaSingleInt2x3_eq_upaAsymGram2x3Smooth hLx hLy hz]

end Eval2x3

/-! ### 4. Equivalence Between Singularity-Free and Literal `\overline{W}^{2×3}` (`prop:UPA2x3`) -/

section SmoothVsLiteral

private lemma smooth_edge_ratio_eq {a z₀ d₁ d₂ : ℝ} (hz : 0 < z₀) (ha : a ≠ 0)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (b₁ b₂ : ℝ) :
    let s := Real.sqrt (a ^ 2 + z₀ ^ 2)
    (z₀ ^ 3 / (a ^ 2 + z₀ ^ 2)) * (b₁ / d₁ ^ 2 + b₂ / d₂ ^ 2) =
      ((z₀ / s) ^ 3 / (a / s)) * (a * b₁ / d₁ ^ 2 + a * b₂ / d₂ ^ 2) := by
  intro s
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : s ^ 2 = a ^ 2 + z₀ ^ 2 := Real.sq_sqrt (by positivity)
  field_simp; rw [hs2]; ring

/-- Entrywise equivalence between `upaW2x3SmoothEntry13` and `upaW2x3Entry13` off `x₀ = ±L_x`. -/
theorem upaW2x3SmoothEntry13_eq_upaW2x3Entry13 {L_x L_y x₀ y₀ z₀ : ℝ} (hz : 0 < z₀)
    (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) :
    upaW2x3SmoothEntry13 L_x L_y x₀ y₀ z₀ = upaW2x3Entry13 L_x L_y x₀ y₀ z₀ := by
  rw [upaW2x3SmoothEntry13_def, upaW2x3Entry13_def]; dsimp only
  rw [upaSinXPlus_def, upaSinXMinus_def, upaCosXPlus_def, upaCosXMinus_def,
    upaSigmaPP_def, upaSigmaPM_def, upaSigmaMP_def, upaSigmaMM_def]
  have hpp : upaVertexDistPP L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistPP_def]; positivity
  have hpm : upaVertexDistPM L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistPM_def]; positivity
  have hmp : upaVertexDistMP L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistMP_def]; positivity
  have hmm : upaVertexDistMM L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistMM_def]; positivity
  rw [smooth_edge_ratio_eq hz (sub_ne_zero.mpr hxP.symm) hpp hpm,
    smooth_edge_ratio_eq hz (fun h ↦ hxM (by linarith)) hmp hmm]

/-- Entrywise equivalence between `upaW2x3SmoothEntry23` and `upaW2x3Entry23` off `y₀ = ±L_y`. -/
theorem upaW2x3SmoothEntry23_eq_upaW2x3Entry23 {L_x L_y x₀ y₀ z₀ : ℝ} (hz : 0 < z₀)
    (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    upaW2x3SmoothEntry23 L_x L_y x₀ y₀ z₀ = upaW2x3Entry23 L_x L_y x₀ y₀ z₀ := by
  rw [upaW2x3SmoothEntry23_def, upaW2x3Entry23_def]; dsimp only
  rw [upaSinYPlus_def, upaSinYMinus_def, upaCosYPlus_def, upaCosYMinus_def,
    upaSigmaPP_def, upaSigmaPM_def, upaSigmaMP_def, upaSigmaMM_def]
  have hpp : upaVertexDistPP L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistPP_def]; positivity
  have hpm : upaVertexDistPM L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistPM_def]; positivity
  have hmp : upaVertexDistMP L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistMP_def]; positivity
  have hmm : upaVertexDistMM L_x L_y x₀ y₀ z₀ ≠ 0 := by rw [upaVertexDistMM_def]; positivity
  rw [smooth_edge_ratio_eq hz (sub_ne_zero.mpr hyP.symm) hpp hmp,
    smooth_edge_ratio_eq hz (fun h ↦ hyM (by linarith)) hpm hmm]
  ring_nf

/-- Matrix equivalence between the singularity-free form `upaAsymGram2x3Smooth` and the literal
display `upaAsymGram2x3` (`prop:UPA2x3`) off the edge planes `x₀ = ±L_x`, `y₀ = ±L_y`. -/
theorem upaAsymGram2x3Smooth_eq_upaAsymGram2x3 {L_x L_y x₀ y₀ z₀ : ℝ} (hz : 0 < z₀)
    (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x) (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    upaAsymGram2x3Smooth L_x L_y x₀ y₀ z₀ = upaAsymGram2x3 L_x L_y x₀ y₀ z₀ := by
  rw [upaAsymGram2x3Smooth_def, upaAsymGram2x3_def,
    upaW2x3SmoothEntry13_eq_upaW2x3Entry13 hz hxP hxM,
    upaW2x3SmoothEntry23_eq_upaW2x3Entry23 hz hyP hyM]

/-- Closed-form evaluation of `upaSingleInt2x3` into the literal `\overline{W}^{2×3}` off
`x₀ = ±L_x`, `y₀ = ±L_y`. -/
theorem upaSingleInt2x3_eq_upaAsymGram2x3 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) {x₀ y₀ : ℝ} (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x)
    (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    (upaSingleInt2x3 L_x L_y x₀ y₀ z₀).map Complex.ofReal =
      upaAsymGram2x3 L_x L_y x₀ y₀ z₀ := by
  rw [upaSingleInt2x3_eq_upaAsymGram2x3Smooth hLx hLy hz,
    upaAsymGram2x3Smooth_eq_upaAsymGram2x3 hz hxP hxM hyP hyM]

/-- Closed-form evaluation of `upaDoubleInt2x3` into the literal `\overline{W}^{2×3}` off
`x₀ = ±L_x`, `y₀ = ±L_y`. -/
theorem upaDoubleInt2x3_eq_upaAsymGram2x3 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) {x₀ y₀ : ℝ} (hxP : x₀ ≠ L_x) (hxM : x₀ ≠ -L_x)
    (hyP : y₀ ≠ L_y) (hyM : y₀ ≠ -L_y) :
    (upaDoubleInt2x3 L_x L_y x₀ y₀ z₀).map Complex.ofReal =
      upaAsymGram2x3 L_x L_y x₀ y₀ z₀ := by
  rw [upaDoubleInt2x3_eq_upaAsymGram2x3Smooth hLx hLy hz,
    upaAsymGram2x3Smooth_eq_upaAsymGram2x3 hz hxP hxM hyP hyM]

end SmoothVsLiteral

end Papers.arxiv_2410_08839
end
