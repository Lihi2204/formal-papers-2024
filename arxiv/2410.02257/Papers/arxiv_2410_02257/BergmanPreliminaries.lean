module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Bergman Ball Metric, Holomorphic Automorphisms, and Invariant Measure

This module formalizes the Bergman unit-ball preliminaries of Section 2.1 and Section 2.2.2 of
Vladimir Jaćimović and David Kalaj, *"Conformal and holomorphic barycenters in hyperbolic balls"*
(`arXiv:2410.02257`):

* Involution property `ballAutomorphism_involutive` (`p_a(p_a(z)) = z`) and holomorphicity
  `differentiableOn_ballAutomorphism_compl` on `{z | ⟪a, z⟫_ℂ ≠ 1} ⊇ closedBall 0 1` for Rudin's
  explicit holomorphic ball automorphism `Complex.ballAutomorphism`.
* The Bergman hyperbolic distance `bergmanDist` (`d_B(z, w)`) and general holomorphic ball
  automorphisms `bergmanAut` (`U ∘ p_a`), together with symmetry, definiteness, the unitary
  conjugation law `p_{q(c)} ∘ q = U ∘ p_c`, and isometric invariance of `bergmanDist`.
* Real Jacobian determinant `abs_det_fderiv_real_ballAutomorphism` and holomorphic invariance of the
  Bergman hyperbolic volume measure `bergmanMeasure` (for both measurable and null-measurable sets).

## Main declarations

* `Papers.arxiv_2410_02257.bergmanDist`, `Papers.arxiv_2410_02257.bergmanAut`,
  `Papers.arxiv_2410_02257.bergmanMeasure`: Bergman ball distance, holomorphic automorphisms,
  and invariant hyperbolic measure.
* `Papers.arxiv_2410_02257.ballAutomorphism_involutive`,
  `Papers.arxiv_2410_02257.differentiableOn_ballAutomorphism_compl`,
  `Papers.arxiv_2410_02257.bergmanDist_comm`,
  `Papers.arxiv_2410_02257.bergmanAut_conj_ballAutomorphism`,
  `Papers.arxiv_2410_02257.bergmanDist_bergmanAut`,
  `Papers.arxiv_2410_02257.abs_det_fderiv_real_ballAutomorphism`,
  `Papers.arxiv_2410_02257.bergmanMeasure_image_bergmanAut`,
  `Papers.arxiv_2410_02257.bergmanMeasure_image_bergmanAut_nullMeasurable`,
  `Papers.arxiv_2410_02257.nullMeasurableSet_image_bergmanAut`,
  `Papers.arxiv_2410_02257.integral_image_bergmanAut_bergmanMeasure`,
  `Papers.arxiv_2410_02257.integral_image_bergmanAut_bergmanMeasure_nullMeasurable`,
  `Papers.arxiv_2410_02257.bergmanMeasure_real_dim_exponent_not_invariant`: involution,
  holomorphicity, symmetry, unitary conjugation, isometric invariance, Jacobian, measure-invariance
  theorems, and counterexample to the real-dimension exponent on the Bergman ball.

## Source correspondence

* `\ref{hyp_meas}` (Section 2.1): `bergmanMeasure`.
* `\ref{sub2}`, `\ref{Bergman_transf}`, `\ref{automob}`, `\ref{bergmet}`, `\ref{phia}`
  (Section 2.2.2): `bergmanDist`, `bergmanAut`, `ballAutomorphism_involutive`,
  `differentiableOn_ballAutomorphism_compl`, `bergmanAut_conj_ballAutomorphism`,
  `bergmanDist_bergmanAut`, `abs_det_fderiv_real_ballAutomorphism`.

## Formalization notes

* In `\ref{hyp_meas}` (`arXiv:2410.02257`), the exponent of `(1 - |z|^2)` in the Bergman ball
  hyperbolic measure on `ℂ^m` is printed as `n + 1` rather than `m + 1` (Section 2.2.2 uses `n`
  for the complex dimension); `bergmanMeasure` uses the genuine complex dimension
  `Module.finrank ℂ E + 1`, and `bergmanMeasure_real_dim_exponent_not_invariant` exhibits a
  concrete counterexample on `ℂ^2` showing the real-dimension exponent `n + 1 = 5` is not invariant.
-/

public section

namespace Papers.arxiv_2410_02257

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

section BergmanBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma one_sub_inner_ne_zero {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ⟪a, z⟫_ℂ ≠ 0 := by
  intro h
  have h1 : ‖⟪a, z⟫_ℂ‖ = 1 := by
    have : ⟪a, z⟫_ℂ = 1 := (sub_eq_zero.mp h).symm
    simp [this]
  have hle : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma inner_self_ballProjCLM (a z : E) :
    ⟪a, Complex.ballProjCLM a z⟫_ℂ = ⟪a, z⟫_ℂ := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hn : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    rw [Complex.ballProjCLM_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.ofReal_pow] at hn ⊢
    field_simp [hn]
    exact mul_div_cancel_right₀ ⟪a, z⟫_ℂ hn

private lemma inner_self_smul_ballProjCLM (a z : E) :
    ⟪a, z⟫_ℂ • a = ((‖a‖ ^ 2 : ℝ) : ℂ) • Complex.ballProjCLM a z := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hn : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    rw [Complex.ballProjCLM_apply, smul_smul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Involution property `p_a(p_a(z)) = z` for Rudin's holomorphic ball automorphism
`Complex.ballAutomorphism a` on the open unit ball. -/
theorem ballAutomorphism_involutive {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    Complex.ballAutomorphism a (Complex.ballAutomorphism a z) = z := by
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])
  have hs_sq : (s : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by nlinarith [norm_nonneg a] : 0 ≤ 1 - ‖a‖ ^ 2)
  let d : ℂ := 1 - ⟪a, z⟫_ℂ
  have hd : d ≠ 0 := one_sub_inner_ne_zero ha hz
  let w : E := Complex.ballAutomorphism a z
  have hw_def : w = d⁻¹ • (a - Complex.ballProjCLM a z - (s : ℂ) • (z - Complex.ballProjCLM a z)) :=
    rfl
  have haw : ⟪a, w⟫_ℂ = d⁻¹ * (((‖a‖ ^ 2 : ℝ) : ℂ) - ⟪a, z⟫_ℂ) := by
    rw [hw_def, inner_smul_right, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
      inner_self_ballProjCLM, inner_smul_right, inner_sub_right, inner_self_ballProjCLM, sub_self,
      mul_zero, sub_zero]
    push_cast
    rfl
  have h1aw : 1 - ⟪a, w⟫_ℂ = d⁻¹ * (s : ℂ) ^ 2 := by
    rw [haw, hs_sq]
    dsimp [d]
    push_cast
    have hd' : (1 : ℂ) - ⟪a, z⟫_ℂ ≠ 0 := hd
    have h1 : 1 + ⟪a, z⟫_ℂ * (1 - ⟪a, z⟫_ℂ)⁻¹ = (1 - ⟪a, z⟫_ℂ)⁻¹ := by
      field_simp [hd']; ring
    linear_combination h1
  have hPw : Complex.ballProjCLM a w = d⁻¹ • (a - Complex.ballProjCLM a z) := by
    rw [hw_def, map_smul, map_sub, map_sub, map_smul, map_sub, Complex.ballProjCLM_self,
      Complex.ballProjCLM_idem, sub_self, smul_zero, sub_zero]
  have hw_sub : w - Complex.ballProjCLM a w =
      (-(d⁻¹ * (s : ℂ))) • (z - Complex.ballProjCLM a z) := by
    have h1 : d⁻¹ • (a - Complex.ballProjCLM a z - (s : ℂ) • (z - Complex.ballProjCLM a z)) -
        d⁻¹ • (a - Complex.ballProjCLM a z) =
        (-(d⁻¹ * (s : ℂ))) • (z - Complex.ballProjCLM a z) := by
      rw [← smul_sub, sub_sub_cancel_left, smul_neg, neg_smul, smul_smul]
    change w - Complex.ballProjCLM a w = _
    rw [hPw]
    exact h1
  have hnum :
      a - Complex.ballProjCLM a w - (s : ℂ) • (w - Complex.ballProjCLM a w) =
        (d⁻¹ * (s : ℂ) ^ 2) • z := by
    have h1d : (1 : ℂ) - d⁻¹ = -(d⁻¹ * ⟪a, z⟫_ℂ) := by
      dsimp [d]
      calc
        (1 : ℂ) - (1 - ⟪a, z⟫_ℂ)⁻¹ = ((1 - ⟪a, z⟫_ℂ) - 1) * (1 - ⟪a, z⟫_ℂ)⁻¹ := by
          rw [sub_mul, one_mul, mul_inv_cancel₀ hd]
        _ = -((1 - ⟪a, z⟫_ℂ)⁻¹ * ⟪a, z⟫_ℂ) := by ring
    have ha_term : (1 - d⁻¹) • a + d⁻¹ • Complex.ballProjCLM a z =
        (d⁻¹ * (s : ℂ) ^ 2) • Complex.ballProjCLM a z := by
      rw [h1d, neg_smul, ← smul_smul, inner_self_smul_ballProjCLM, smul_smul,
        ← neg_smul, ← add_smul, hs_sq]
      push_cast
      congr 1
      ring
    have hz_term :
        (s : ℂ) • ((-(d⁻¹ * (s : ℂ))) • (z - Complex.ballProjCLM a z)) =
          -((d⁻¹ * (s : ℂ) ^ 2) • (z - Complex.ballProjCLM a z)) := by
      rw [neg_smul, smul_neg, smul_smul]
      congr 2
      ring
    have ha_sub :
        a - d⁻¹ • (a - Complex.ballProjCLM a z) =
          (1 - d⁻¹) • a + d⁻¹ • Complex.ballProjCLM a z := by
      module
    calc
      a - Complex.ballProjCLM a w - (s : ℂ) • (w - Complex.ballProjCLM a w)
        = a - d⁻¹ • (a - Complex.ballProjCLM a z) -
            (s : ℂ) • ((-(d⁻¹ * (s : ℂ))) • (z - Complex.ballProjCLM a z)) := by
          rw [hw_sub, hPw]
      _ = ((1 - d⁻¹) • a + d⁻¹ • Complex.ballProjCLM a z) +
            (d⁻¹ * (s : ℂ) ^ 2) • (z - Complex.ballProjCLM a z) := by
          rw [ha_sub, hz_term, sub_neg_eq_add]
      _ = (d⁻¹ * (s : ℂ) ^ 2) • Complex.ballProjCLM a z +
            (d⁻¹ * (s : ℂ) ^ 2) • (z - Complex.ballProjCLM a z) := by
          rw [ha_term]
      _ = (d⁻¹ * (s : ℂ) ^ 2) • z := by
          rw [← smul_add, add_sub_cancel]
  change Complex.ballAutomorphism a w = z
  rw [Complex.ballAutomorphism_def, h1aw, hnum, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero hd)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs_pos.ne'))), one_smul]

/-- Holomorphicity of `Complex.ballAutomorphism a` on the complement `{z | ⟪a, z⟫_ℂ ≠ 1}`,
which contains the closed unit ball whenever `‖a‖ < 1`. -/
theorem differentiableOn_ballAutomorphism_compl {a : E} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (Complex.ballAutomorphism a) {z : E | ⟪a, z⟫_ℂ ≠ 1} ∧
      closedBall (0 : E) 1 ⊆ {z : E | ⟪a, z⟫_ℂ ≠ 1} := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hfun : Complex.ballAutomorphism a = fun w : E ↦
        (1 - ⟪a, w⟫_ℂ)⁻¹ •
          (a - Complex.ballProjCLM a w -
            (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (w - Complex.ballProjCLM a w)) :=
      funext (Complex.ballAutomorphism_def a)
    rw [hfun]
    have hden_ne : 1 - ⟪a, z⟫_ℂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hden_diff : DifferentiableAt ℂ (fun w : E ↦ 1 - ⟪a, w⟫_ℂ) z := by
      have h := (((innerSL ℂ a).hasFDerivAt (x := z)).const_sub (1 : ℂ)).differentiableAt
      simpa only [innerSL_apply_apply] using h
    have hnum_diff : DifferentiableAt ℂ
        (fun w : E ↦ a - Complex.ballProjCLM a w -
          (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (w - Complex.ballProjCLM a w)) z := by
      have h1 : DifferentiableAt ℂ (fun w : E ↦ a - Complex.ballProjCLM a w) z :=
        (differentiableAt_const a).sub (Complex.ballProjCLM a).differentiableAt
      have h2 : DifferentiableAt ℂ
          (fun w : E ↦ (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (w - Complex.ballProjCLM a w)) z :=
        (differentiableAt_id.sub (Complex.ballProjCLM a).differentiableAt).const_smul _
      exact h1.sub h2
    exact ((hden_diff.inv hden_ne).smul hnum_diff).differentiableWithinAt
  · intro z hz hEq
    rw [mem_closedBall_zero_iff] at hz
    have h1 : ‖⟪a, z⟫_ℂ‖ = 1 := by simp [hEq]
    have hle : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
    nlinarith [norm_nonneg a, norm_nonneg z]

/-- Bergman hyperbolic distance `d_B(z, w) = (1 / 2) * log ((1 + ‖p_w(z)‖) / (1 - ‖p_w(z)‖))`
on the open unit ball (`\ref{bergmet}`). -/
@[expose] noncomputable def bergmanDist (z w : E) : ℝ :=
  (1 / 2 : ℝ) *
    Real.log ((1 + ‖Complex.ballAutomorphism w z‖) / (1 - ‖Complex.ballAutomorphism w z‖))

lemma bergmanDist_def (z w : E) :
    bergmanDist z w =
      (1 / 2 : ℝ) *
        Real.log ((1 + ‖Complex.ballAutomorphism w z‖) /
          (1 - ‖Complex.ballAutomorphism w z‖)) := rfl

@[simp] theorem bergmanDist_self (z : E) : bergmanDist z z = 0 := by
  simp [bergmanDist]

private lemma half_log_eq_log_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) := by
  rw [Real.log_sqrt hx]
  ring

/-- `artanh` formula `d_B(z, w) = Real.artanh ‖p_w(z)‖` on the open unit ball. -/
theorem bergmanDist_eq_artanh {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    bergmanDist z w = Real.artanh ‖Complex.ballAutomorphism w z‖ := by
  have hp_lt : ‖Complex.ballAutomorphism w z‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hw)
      (mem_ball_zero_iff.mpr hz))
  have hnonneg : 0 ≤ (1 + ‖Complex.ballAutomorphism w z‖) / (1 - ‖Complex.ballAutomorphism w z‖) :=
    div_nonneg (by positivity) (by linarith)
  rw [bergmanDist_def, Real.artanh, half_log_eq_log_sqrt hnonneg]

/-- Nonnegativity of `bergmanDist` on the open unit ball. -/
theorem bergmanDist_nonneg {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    0 ≤ bergmanDist z w := by
  rw [bergmanDist_eq_artanh hz hw]
  exact Real.artanh_nonneg (norm_nonneg _)

/-- Hyperbolic cosine squared identity
`cosh(d_B(z, w)) ^ 2 = ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))`. -/
theorem cosh_sq_bergmanDist {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.cosh (bergmanDist z w) ^ 2 =
      ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have hp_lt : ‖Complex.ballAutomorphism w z‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hw)
      (mem_ball_zero_iff.mpr hz))
  have hp_mem : ‖Complex.ballAutomorphism w z‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg (Complex.ballAutomorphism w z)], hp_lt⟩
  have h1p : 0 < 1 - ‖Complex.ballAutomorphism w z‖ ^ 2 := by
    nlinarith [norm_nonneg (Complex.ballAutomorphism w z)]
  have hcosh_mul :
      Real.cosh (bergmanDist z w) ^ 2 * (1 - ‖Complex.ballAutomorphism w z‖ ^ 2) = 1 := by
    rw [bergmanDist_eq_artanh hz hw]
    have h1 : Real.cosh (Real.artanh ‖Complex.ballAutomorphism w z‖) ^ 2 -
        Real.sinh (Real.artanh ‖Complex.ballAutomorphism w z‖) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    rw [Real.sinh_artanh hp_mem, div_pow, Real.sq_sqrt h1p.le] at h1
    field_simp [h1p.ne'] at h1 ⊢
    linarith
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hd : 0 < ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero hw hz)) 2
  rw [Complex.one_sub_norm_sq_ballAutomorphism hw hz, mul_div_assoc',
    div_eq_one_iff_eq hd.ne'] at hcosh_mul
  rw [eq_div_iff (mul_ne_zero hz1.ne' hw1.ne')]
  linarith

private lemma cosh_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x = Real.cosh y) : x = y := by
  have hlt : ∀ {a b : ℝ}, 0 ≤ a → a < b → Real.cosh a < Real.cosh b := by
    intro a b ha hab
    have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
    have h2 : Real.exp (-(a + b)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he1 : Real.exp (-(a + b)) * Real.exp a = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(a + b)) * Real.exp b = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, Real.cosh_eq]
    nlinarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd h (hlt hx hxy).ne
  · rfl
  · exact absurd h.symm (hlt hy hyx).ne

/-- Symmetry of `bergmanDist`: `bergmanDist z w = bergmanDist w z`. -/
theorem bergmanDist_comm {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    bergmanDist z w = bergmanDist w z := by
  have hnorm_eq : ‖1 - ⟪w, z⟫_ℂ‖ = ‖1 - ⟪z, w⟫_ℂ‖ := by
    have hconj : starRingEnd ℂ (1 - ⟪w, z⟫_ℂ) = 1 - ⟪z, w⟫_ℂ := by
      simp [inner_conj_symm]
    rw [← hconj, Complex.norm_conj]
  have hcosh_sq : Real.cosh (bergmanDist z w) ^ 2 = Real.cosh (bergmanDist w z) ^ 2 := by
    rw [cosh_sq_bergmanDist hz hw, cosh_sq_bergmanDist hw hz, hnorm_eq,
      mul_comm (1 - ‖z‖ ^ 2)]
  have h1 : 0 ≤ Real.cosh (bergmanDist z w) := (Real.cosh_pos _).le
  have h2 : 0 ≤ Real.cosh (bergmanDist w z) := (Real.cosh_pos _).le
  have hcosh : Real.cosh (bergmanDist z w) = Real.cosh (bergmanDist w z) := by nlinarith
  exact cosh_eq_of_nonneg (bergmanDist_nonneg hz hw) (bergmanDist_nonneg hw hz) hcosh

/-- Definiteness of `bergmanDist` on the open unit ball. -/
theorem bergmanDist_eq_zero_iff {z w : E} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    bergmanDist z w = 0 ↔ z = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bergmanDist_self w⟩
  have hp_lt : ‖Complex.ballAutomorphism w z‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hw)
      (mem_ball_zero_iff.mpr hz))
  have hp_mem : ‖Complex.ballAutomorphism w z‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg (Complex.ballAutomorphism w z)], hp_lt⟩
  rw [bergmanDist_eq_artanh hz hw] at h
  have htanh := congrArg Real.tanh h
  rw [Real.tanh_artanh hp_mem, Real.tanh_zero, norm_eq_zero] at htanh
  have hinv := congrArg (Complex.ballAutomorphism w) htanh
  rw [ballAutomorphism_involutive hw hz, Complex.ballAutomorphism_zero] at hinv
  exact hinv

/-- General holomorphic automorphism `q(z) = U (p_a(z))` of the open unit ball, decomposed into
Rudin's involutive automorphism `p_a` followed by a unitary linear isometry `U`. -/
@[expose] noncomputable def bergmanAut (U : E ≃ₗᵢ[ℂ] E) (a : E) (z : E) : E :=
  U (Complex.ballAutomorphism a z)

lemma bergmanAut_def (U : E ≃ₗᵢ[ℂ] E) (a z : E) :
    bergmanAut U a z = U (Complex.ballAutomorphism a z) := rfl

/-- `bergmanAut U a` maps `ball (0 : E) 1` into `ball (0 : E) 1` when `a ∈ ball (0 : E) 1`. -/
theorem mapsTo_bergmanAut_ball (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1) :
    MapsTo (bergmanAut U a) (ball (0 : E) 1) (ball (0 : E) 1) := by
  intro z hz
  rw [bergmanAut_def, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  exact mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism ha hz)

/-- `bergmanAut U a` is bijective on `ball (0 : E) 1` with inverse
`Complex.ballAutomorphism a ∘ U.symm`. -/
theorem bijOn_bergmanAut_ball (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1) :
    BijOn (bergmanAut U a) (ball (0 : E) 1) (ball (0 : E) 1) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  refine ⟨mapsTo_bergmanAut_ball U ha, ?_, ?_⟩
  · intro z hz w hw hzw
    rw [mem_ball_zero_iff] at hz hw
    have h1 := U.injective hzw
    rw [← ballAutomorphism_involutive ha' hz, ← ballAutomorphism_involutive ha' hw, h1]
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    have huw : ‖U.symm w‖ < 1 := by simpa using hw
    refine ⟨Complex.ballAutomorphism a (U.symm w),
      Complex.mapsTo_ballAutomorphism ha (mem_ball_zero_iff.mpr huw), ?_⟩
    simp [bergmanAut_def, ballAutomorphism_involutive ha' huw]

/-- Differentiability of `bergmanAut U a` on `ball (0 : E) 1` when `a ∈ ball (0 : E) 1`. -/
theorem differentiableOn_bergmanAut (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1) :
    DifferentiableOn ℂ (bergmanAut U a) (ball (0 : E) 1) :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn
    (Complex.differentiableOn_ballAutomorphism ha)

/-- Unitary conjugation law (`\ref{automob}`): for any holomorphic automorphism
`q = bergmanAut U₀ a₀` of the unit ball and any `c ∈ ball 0 1`, there exists a complex linear
isometry `U : E ≃ₗᵢ[ℂ] E` such that `p_{q(c)} (q z) = U (p_c z)` for all `z ∈ ball 0 1`. -/
theorem bergmanAut_conj_ballAutomorphism (U₀ : E ≃ₗᵢ[ℂ] E) {a₀ c : E}
    (ha₀ : ‖a₀‖ < 1) (hc : ‖c‖ < 1) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ z ∈ ball (0 : E) 1,
      Complex.ballAutomorphism (bergmanAut U₀ a₀ c) (bergmanAut U₀ a₀ z) =
        U (Complex.ballAutomorphism c z) := by
  set q := bergmanAut U₀ a₀
  have hq_maps : MapsTo q (ball (0 : E) 1) (ball (0 : E) 1) :=
    mapsTo_bergmanAut_ball U₀ (mem_ball_zero_iff.mpr ha₀)
  have hq_diff : DifferentiableOn ℂ q (ball (0 : E) 1) :=
    differentiableOn_bergmanAut U₀ (mem_ball_zero_iff.mpr ha₀)
  have hqc : ‖q c‖ < 1 := mem_ball_zero_iff.mp (hq_maps (mem_ball_zero_iff.mpr hc))
  let f : E → E := fun w ↦ Complex.ballAutomorphism (q c) (q (Complex.ballAutomorphism c w))
  let g : E → E := fun w ↦
    Complex.ballAutomorphism c
      (Complex.ballAutomorphism a₀ (U₀.symm (Complex.ballAutomorphism (q c) w)))
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by
    simp only [g, Complex.ballAutomorphism_zero]
    have hqc_eq : U₀.symm (q c) = Complex.ballAutomorphism a₀ c := by simp [q, bergmanAut_def]
    rw [hqc_eq, ballAutomorphism_involutive ha₀ hc, Complex.ballAutomorphism_self]
  have hf_maps : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1) :=
    (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hqc)).comp
      (hq_maps.comp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hc)))
  have hg_maps : MapsTo g (ball (0 : E) 1) (ball (0 : E) 1) := by
    intro w hw
    have h1 := Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hqc) hw
    have h2 : U₀.symm (Complex.ballAutomorphism (q c) w) ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.mp h1
    have h3 := Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr ha₀) h2
    exact Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hc) h3
  have hgf : ∀ w ∈ ball (0 : E) 1, g (f w) = w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hcw : ‖Complex.ballAutomorphism c w‖ < 1 :=
      mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hc)
        (mem_ball_zero_iff.mpr hw))
    have hqcw : ‖q (Complex.ballAutomorphism c w)‖ < 1 :=
      mem_ball_zero_iff.mp (hq_maps (mem_ball_zero_iff.mpr hcw))
    dsimp [f, g]
    rw [ballAutomorphism_involutive hqc hqcw]
    have hcancel : U₀.symm (q (Complex.ballAutomorphism c w)) =
        Complex.ballAutomorphism a₀ (Complex.ballAutomorphism c w) := by simp [q, bergmanAut_def]
    rw [hcancel, ballAutomorphism_involutive ha₀ hcw, ballAutomorphism_involutive hc hw]
  have hfg : ∀ w ∈ ball (0 : E) 1, f (g w) = w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h1 : ‖Complex.ballAutomorphism (q c) w‖ < 1 :=
      mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hqc)
        (mem_ball_zero_iff.mpr hw))
    have h2 : ‖U₀.symm (Complex.ballAutomorphism (q c) w)‖ < 1 := by simpa using h1
    have h3 : ‖Complex.ballAutomorphism a₀ (U₀.symm (Complex.ballAutomorphism (q c) w))‖ < 1 :=
      mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr ha₀)
        (mem_ball_zero_iff.mpr h2))
    dsimp [f, g]
    rw [ballAutomorphism_involutive hc h3]
    have hcancel :
        q (Complex.ballAutomorphism a₀ (U₀.symm (Complex.ballAutomorphism (q c) w))) =
          U₀ (Complex.ballAutomorphism a₀
            (Complex.ballAutomorphism a₀ (U₀.symm (Complex.ballAutomorphism (q c) w)))) := rfl
    rw [hcancel, ballAutomorphism_involutive ha₀ h2, LinearIsometryEquiv.apply_symm_apply,
      ballAutomorphism_involutive hqc hw]
  have hf_diff : DifferentiableOn ℂ f (ball (0 : E) 1) :=
    (Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hqc)).comp
      (hq_diff.comp (Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hc))
        (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hc)))
      (hq_maps.comp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hc)))
  have hg_diff : DifferentiableOn ℂ g (ball (0 : E) 1) := by
    refine (Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hc)).comp ?_ ?_
    · refine (Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr ha₀)).comp ?_ ?_
      · exact
          U₀.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn
            (Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hqc))
      · intro w hw
        have h1 := Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hqc) hw
        rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
        exact mem_ball_zero_iff.mp h1
    · intro w hw
      have h1 := Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hqc) hw
      have h2 : U₀.symm (Complex.ballAutomorphism (q c) w) ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
        exact mem_ball_zero_iff.mp h1
      exact Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr ha₀) h2
  have hf_norm : ∀ w, ‖w‖ < 1 → ‖f w‖ = ‖w‖ := by
    intro w hw
    have hle1 : ‖f w‖ ≤ ‖w‖ :=
      Complex.norm_le_norm_of_mapsTo_ball hf_diff
        (fun u hu ↦ ball_subset_closedBall (hf_maps hu)) hf0 hw
    have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.mp (hf_maps (mem_ball_zero_iff.mpr hw))
    have hle2 : ‖g (f w)‖ ≤ ‖f w‖ :=
      Complex.norm_le_norm_of_mapsTo_ball hg_diff
        (fun u hu ↦ ball_subset_closedBall (hg_maps hu)) hg0 hfw
    rw [hgf w (mem_ball_zero_iff.mpr hw)] at hle2
    exact le_antisymm hle1 hle2
  let T : E →L[ℂ] E := fderiv ℂ f 0
  have hf_linear : ∀ w ∈ ball (0 : E) 1, f w = T w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    by_cases hw0 : w = 0
    · subst hw0; simp [hf0]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : E := (‖w‖⁻¹ : ℝ) • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn, inv_mul_cancel₀ hwn.ne']
      let φ : ℂ → E := fun ζ ↦ f (ζ • u)
      have hline_maps : MapsTo (fun ζ : ℂ ↦ ζ • u) (ball (0 : ℂ) 1) (ball (0 : E) 1) := by
        intro ζ hζ
        rw [mem_ball_zero_iff] at hζ ⊢
        rw [norm_smul, hu_norm, mul_one]
        exact hζ
      have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
        hf_diff.comp (differentiable_id.smul_const u).differentiableOn hline_maps
      have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := by
        have hφ0 : φ 0 = 0 := by simp [φ, hf0]
        rw [hφ0]
        exact fun ζ hζ ↦ ball_subset_closedBall (hf_maps (hline_maps hζ))
      have hz0 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      have hdslope_norm : ‖dslope φ 0 (1 / 2 : ℂ)‖ = 1 / 1 := by
        have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
        rw [dslope_of_ne _ hne, slope_def_module, sub_zero, show φ 0 = 0 by simp [φ, hf0],
          sub_zero, norm_smul, norm_inv, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hnorm_half : ‖φ (1 / 2 : ℂ)‖ = 1 / 2 := by
          dsimp [φ]
          rw [hf_norm ((1 / 2 : ℂ) • u) (by rw [norm_smul, hu_norm, mul_one]; norm_num),
            norm_smul, hu_norm, mul_one]
          norm_num
        rw [hnorm_half]
        norm_num
      have _ : StrictConvexSpace ℝ E := by
        let _ := InnerProductSpace.rclikeToReal ℂ E
        exact UniformConvexSpace.toStrictConvexSpace
      have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
        hφ_diff hφ_maps hz0 hdslope_norm
      have hφ_eq : ∀ ζ ∈ ball (0 : ℂ) 1, φ ζ = ζ • dslope φ 0 (1 / 2 : ℂ) := by
        intro ζ hζ
        simpa [φ, hf0] using haff hζ
      have hT_u : T u = dslope φ 0 (1 / 2 : ℂ) := by
        have h0 : HasDerivAt (fun ζ : ℂ ↦ ζ • u) u 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const u
        have hf0_at : HasFDerivAt f T ((0 : ℂ) • u) := by
          simpa using (hf_diff.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by norm_num)))).hasFDerivAt
        have hcomp := hf0_at.comp_hasDerivAt 0 h0
        have hlin_at : HasDerivAt (fun ζ : ℂ ↦ ζ • dslope φ 0 (1 / 2 : ℂ))
            (dslope φ 0 (1 / 2 : ℂ)) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const (dslope φ 0 (1 / 2 : ℂ))
        have hev : (fun ζ : ℂ ↦ ζ • dslope φ 0 (1 / 2 : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
            (f ∘ fun ζ : ℂ ↦ ζ • u) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with ζ hζ
          exact (hφ_eq ζ hζ).symm
        exact (hlin_at.unique (hcomp.congr_of_eventuallyEq hev)).symm
      have hw_mem_disc : ((‖w‖ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hwn.le]
        exact hw
      have hw_eq : ((‖w‖ : ℝ) : ℂ) • u = w := by
        change (‖w‖ : ℝ) • (‖w‖⁻¹ : ℝ) • w = w
        rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
      calc
        f w = φ ((‖w‖ : ℝ) : ℂ) := by simp [φ, hw_eq]
        _ = ((‖w‖ : ℝ) : ℂ) • dslope φ 0 (1 / 2 : ℂ) := hφ_eq _ hw_mem_disc
        _ = ((‖w‖ : ℝ) : ℂ) • T u := by rw [hT_u]
        _ = T (((‖w‖ : ℝ) : ℂ) • u) := (map_smul T _ _).symm
        _ = T w := by rw [hw_eq]
  have hT_norm : ∀ z : E, ‖T z‖ = ‖z‖ := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let r : ℝ := 2 * ‖z‖
      have hr : 0 < r := by positivity
      let w : E := ((r⁻¹ : ℝ) : ℂ) • z
      have hw_lt : ‖w‖ < 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_lt_iff₀ hr, mul_one]
        dsimp [r]; linarith
      have hw_norm := hf_norm w hw_lt
      rw [hf_linear w (mem_ball_zero_iff.mpr hw_lt)] at hw_norm
      have hw_eq : w = ((r⁻¹ : ℝ) : ℂ) • z := rfl
      rw [hw_eq, map_smul, norm_smul, norm_smul, Complex.norm_real] at hw_norm
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (inv_ne_zero hr.ne')) hw_norm
  have hT_surj : Function.Surjective T := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨0, map_zero T⟩
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let r : ℝ := 2 * ‖y‖
      have hr : 0 < r := by positivity
      let w : E := ((r⁻¹ : ℝ) : ℂ) • y
      have hw_mem : w ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
        dsimp [r]; linarith
      refine ⟨((r : ℝ) : ℂ) • g w, ?_⟩
      rw [map_smul, ← hf_linear (g w) (hg_maps hw_mem), hfg w hw_mem]
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let lin : E →ₗᵢ[ℂ] E :=
    { toLinearMap := T.toLinearMap
      norm_map' := hT_norm }
  let U : E ≃ₗᵢ[ℂ] E :=
    { lin with
      invFun := Function.surjInv hT_surj
      left_inv := fun z ↦ lin.injective (Function.surjInv_eq hT_surj (T z))
      right_inv := Function.surjInv_eq hT_surj }
  refine ⟨U, fun z hz ↦ ?_⟩
  have hcz : Complex.ballAutomorphism c z ∈ ball (0 : E) 1 :=
    Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr hc) hz
  have hU_eq : U (Complex.ballAutomorphism c z) = f (Complex.ballAutomorphism c z) :=
    (hf_linear _ hcz).symm
  rw [hU_eq]
  simp only [f, ballAutomorphism_involutive hc (mem_ball_zero_iff.mp hz)]

/-- Isometric invariance of `bergmanDist` under holomorphic automorphisms `bergmanAut U₀ a₀`. -/
theorem bergmanDist_bergmanAut (U₀ : E ≃ₗᵢ[ℂ] E) {a₀ z w : E}
    (ha₀ : ‖a₀‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    bergmanDist (bergmanAut U₀ a₀ z) (bergmanAut U₀ a₀ w) = bergmanDist z w := by
  obtain ⟨U, hU⟩ := bergmanAut_conj_ballAutomorphism U₀ ha₀ hw
  rw [bergmanDist_def, bergmanDist_def, hU z (mem_ball_zero_iff.mpr hz),
    LinearIsometryEquiv.norm_map]

private lemma hasFDerivAt_ballAutomorphism_zero_real (a : E) :
    HasFDerivAt (Complex.ballAutomorphism a)
      ((-(1 - ‖a‖ ^ 2 : ℝ) • Complex.ballProjCLM a -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) •
          (ContinuousLinearMap.id ℂ E - Complex.ballProjCLM a)).restrictScalars ℝ) 0 := by
  have hden : 1 - ⟪a, (0 : E)⟫_ℂ ≠ 0 := by simp
  have hD : HasFDerivAt (fun x ↦ 1 - ⟪a, x⟫_ℂ) (-innerSL ℂ a) 0 := by
    have h := ((innerSL ℂ a).hasFDerivAt (x := (0 : E))).const_sub (1 : ℂ)
    simpa only [innerSL_apply_apply] using h
  have hDinv : HasFDerivAt (fun x ↦ (1 - ⟪a, x⟫_ℂ)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-((1 - ⟪a, (0 : E)⟫_ℂ) ^ 2)⁻¹)).comp (-innerSL ℂ a))
      0 :=
    (hasFDerivAt_inv hden).comp (0 : E) hD
  have hN : HasFDerivAt
      (fun x ↦ a - Complex.ballProjCLM a x -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (x - Complex.ballProjCLM a x))
      (-Complex.ballProjCLM a -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - Complex.ballProjCLM a))
      0 := by
    have h1 : HasFDerivAt (fun x ↦ a - Complex.ballProjCLM a x) (-Complex.ballProjCLM a) 0 :=
      (Complex.ballProjCLM a).hasFDerivAt.const_sub a
    have h2 : HasFDerivAt
        (fun x ↦ (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (x - Complex.ballProjCLM a x))
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (ContinuousLinearMap.id ℂ E - Complex.ballProjCLM a))
        0 :=
      ((hasFDerivAt_id (0 : E)).fun_sub (Complex.ballProjCLM a).hasFDerivAt).const_smul _
    exact h1.fun_sub h2
  have hprod := (hDinv.fun_smul hN).restrictScalars ℝ
  refine hprod.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_restrictScalars', inner_zero_right, sub_zero, inv_one,
    one_smul, map_zero, smul_zero, one_pow, add_apply, sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, smul_eq_mul, mul_neg, neg_neg, mul_one, ← Complex.coe_smul,
    inner_self_smul_ballProjCLM, Complex.ofReal_pow]
  module

/-! ### Bergman Hyperbolic Volume Measure and Real Jacobian Determinant -/

end BergmanBall

section BergmanMeasureDef

/-- Hyperbolic volume measure `dΛ(z) = (1 - ‖z‖ ^ 2) ^ (-(m + 1)) dλ(z)` on the open unit ball
`ball (0 : E) 1`, where `m = Module.finrank ℂ E` (`\ref{hyp_meas}`). -/
@[expose] noncomputable def bergmanMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [MeasureSpace E] : Measure E :=
  (volume.withDensity (fun z : E ↦
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (- ((Module.finrank ℂ E + 1 : ℕ) : ℝ))))).restrict
    (ball (0 : E) 1)

lemma bergmanMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasureSpace E] :
    bergmanMeasure E =
      (volume.withDensity (fun z : E ↦
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (- ((Module.finrank ℂ E + 1 : ℕ) : ℝ))))).restrict
        (ball (0 : E) 1) := rfl

end BergmanMeasureDef

section BergmanMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma finrank_real_complex_eq_two : Module.finrank ℝ ℂ = 2 := by
  rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]

private lemma abs_det_linearIsometryEquiv_complex_real (U : E ≃ₗᵢ[ℂ] E) :
    |(U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).det| = 1 := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  let U_real : E ≃ₗ[ℝ] E := U.toLinearEquiv.restrictScalars ℝ
  have hdet_ne : LinearMap.det U_real.toLinearMap ≠ 0 := by
    refine left_ne_zero_of_mul_eq_one (b := LinearMap.det U_real.symm.toLinearMap) ?_
    have hcomp : U_real.toLinearMap.comp U_real.symm.toLinearMap = LinearMap.id := by
      ext x
      simp [U_real]
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hpre : (U_real.toLinearMap : E → E) ⁻¹' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext x
    simp [U_real]
  have hmap_ball :
      (Measure.map U_real.toLinearMap volume) (ball (0 : E) 1) = volume (ball (0 : E) 1) := by
    have hmeas : Measurable (U_real.toLinearMap : E → E) := U.continuous.measurable
    rw [Measure.map_apply hmeas measurableSet_ball, hpre]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne] at hmap_ball
  have hpos : (0 : ℝ≥0∞) < volume (ball (0 : E) 1) :=
    measure_ball_pos volume (0 : E) zero_lt_one
  have hfin : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  simp only [smul_apply, smul_eq_mul] at hmap_ball
  have hof : ENNReal.ofReal |(LinearMap.det U_real.toLinearMap)⁻¹| = 1 :=
    (ENNReal.mul_eq_right hpos.ne' hfin).mp hmap_ball
  rw [ENNReal.ofReal_eq_one, abs_inv, inv_eq_one] at hof
  exact hof

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
private lemma abs_det_fderiv_real_ballAutomorphism_zero {a : E} (ha : ‖a‖ < 1) :
    |(fderiv ℝ (Complex.ballAutomorphism a) 0).det| =
      (1 - ‖a‖ ^ 2) ^ (Module.finrank ℂ E + 1) := by
  set m := Module.finrank ℂ E
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [(hasFDerivAt_ballAutomorphism_zero_real a).fderiv]
  by_cases ha0 : a = 0
  · subst ha0
    have hfinrank_real : Module.finrank ℝ E = 2 * m := by
      rw [← Module.finrank_mul_finrank ℝ ℂ E, finrank_real_complex_eq_two]
    have hmap_eq :
        ((-(1 - ‖(0 : E)‖ ^ 2 : ℝ) • Complex.ballProjCLM (0 : E) -
          (Real.sqrt (1 - ‖(0 : E)‖ ^ 2) : ℂ) •
            (ContinuousLinearMap.id ℂ E - Complex.ballProjCLM (0 : E))).restrictScalars ℝ) =
          (-1 : ℝ) • ContinuousLinearMap.id ℝ E := by
      ext v
      simp
    rw [hmap_eq, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul]
    change |(-1 : ℝ) ^ Module.finrank ℝ E * LinearMap.det (LinearMap.id (R := ℝ) (M := E))| = _
    rw [LinearMap.det_id, hfinrank_real, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    simp
  · have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ha1
    let e₀ : E := (‖a‖⁻¹ : ℝ) • a
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos han, inv_mul_cancel₀ han.ne']
    let L : Submodule ℂ E := Submodule.span ℂ {e₀}
    have hL_finrank : Module.finrank ℂ L = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero))
    have hL_orth_finrank : Module.finrank ℂ Lᗮ + 1 = m := by
      have := Submodule.finrank_add_finrank_orthogonal L
      omega
    have he₀_span : a ∈ L := by
      have ha_eq : ((‖a‖ : ℝ) : ℂ) • e₀ = a := by
        change (‖a‖ : ℝ) • (‖a‖⁻¹ : ℝ) • a = a
        rw [smul_smul, mul_inv_cancel₀ han.ne', one_smul]
      rw [← ha_eq]
      exact Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton e₀))
    have hP_on_L : ∀ x ∈ L, Complex.ballProjCLM a x = x := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      have ha_eq : e₀ = ((‖a‖⁻¹ : ℝ) : ℂ) • a := rfl
      rw [ha_eq, smul_smul, map_smul, Complex.ballProjCLM_self]
    have hP_on_L_orth : ∀ x ∈ Lᗮ, Complex.ballProjCLM a x = 0 := by
      intro x hx
      have hax : ⟪a, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal he₀_span hx
      rw [Complex.ballProjCLM_apply, hax, mul_zero, zero_smul]
    let T_c : E →L[ℂ] E :=
      -(1 - ‖a‖ ^ 2 : ℝ) • Complex.ballProjCLM a -
        (s : ℂ) • (ContinuousLinearMap.id ℂ E - Complex.ballProjCLM a)
    have hT_L : ∀ x ∈ L, T_c x = (-(1 - ‖a‖ ^ 2 : ℝ)) • x := by
      intro x hx
      dsimp [T_c]
      rw [sub_apply, smul_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        hP_on_L x hx, sub_self, smul_zero, sub_zero]
    have hT_L_orth : ∀ x ∈ Lᗮ, T_c x = (-s) • x := by
      intro x hx
      dsimp [T_c]
      rw [sub_apply, smul_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        hP_on_L_orth x hx, sub_zero, smul_zero, zero_sub, neg_smul]
    let e_prod : E ≃ₗ[ℝ] (L × Lᗮ) :=
      (Submodule.prodEquivOfIsCompl L Lᗮ L.isCompl_orthogonal).symm.restrictScalars ℝ
    have hconj :
        e_prod.toLinearMap.comp
            ((T_c.restrictScalars ℝ).toLinearMap.comp e_prod.symm.toLinearMap) =
          LinearMap.prodMap
            ((-(1 - ‖a‖ ^ 2 : ℝ)) • LinearMap.id (R := ℝ) (M := L))
            ((-s) • LinearMap.id (R := ℝ) (M := Lᗮ)) := by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply e_prod.symm.injective
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      change T_c ((x : E) + (y : E)) =
        (((-(1 - ‖a‖ ^ 2 : ℝ)) • x : L) : E) + (((-s) • y : Lᗮ) : E)
      rw [map_add, hT_L x.1 x.2, hT_L_orth y.1 y.2]
      rfl
    have _ : FiniteDimensional ℝ L := Module.Finite.trans (R := ℝ) (A := ℂ) (M := L)
    have _ : FiniteDimensional ℝ Lᗮ := Module.Finite.trans (R := ℝ) (A := ℂ) (M := Lᗮ)
    have hdet_eq :
        (T_c.restrictScalars ℝ).toLinearMap.det =
          (((-(1 - ‖a‖ ^ 2 : ℝ)) • LinearMap.id (R := ℝ) (M := L)).det) *
            (((-s) • LinearMap.id (R := ℝ) (M := Lᗮ)).det) := by
      rw [← LinearMap.det_conj (T_c.restrictScalars ℝ).toLinearMap e_prod, hconj,
        LinearMap.det_prodMap]
    have hL_real : Module.finrank ℝ L = 2 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ L, finrank_real_complex_eq_two, hL_finrank]
    have hL_orth_real : Module.finrank ℝ Lᗮ = 2 * (m - 1) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ Lᗮ, finrank_real_complex_eq_two]
      omega
    dsimp only [ContinuousLinearMap.det]
    rw [hdet_eq, LinearMap.det_smul, LinearMap.det_id,
      LinearMap.det_smul, LinearMap.det_id, hL_real, hL_orth_real, mul_one, mul_one, abs_mul,
      abs_pow, abs_pow, abs_neg, abs_neg, abs_of_pos ha1, abs_of_pos hs_pos]
    have hs_pow : s ^ (2 * (m - 1)) = (1 - ‖a‖ ^ 2) ^ (m - 1) := by
      rw [pow_mul, Real.sq_sqrt ha1.le]
    rw [hs_pow, ← pow_add]
    congr 1
    omega

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
private lemma abs_det_fderiv_real_ballAutomorphism_self {w : E} (hw : ‖w‖ < 1) :
    |(fderiv ℝ (Complex.ballAutomorphism w) w).det| =
      ((1 - ‖w‖ ^ 2) ^ (Module.finrank ℂ E + 1))⁻¹ := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  have h_eq_nhds :
      (Complex.ballAutomorphism w ∘ Complex.ballAutomorphism w) =ᶠ[𝓝 (0 : E)]
        (fun u : E ↦ u) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with u hu
    exact ballAutomorphism_involutive hw (mem_ball_zero_iff.mp hu)
  have hdf_0 :
      HasFDerivAt (Complex.ballAutomorphism w) (fderiv ℝ (Complex.ballAutomorphism w) 0) 0 :=
    (((Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hw)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).restrictScalars ℝ).hasFDerivAt
  have hdf_w :
      HasFDerivAt (Complex.ballAutomorphism w) (fderiv ℝ (Complex.ballAutomorphism w) w)
        (Complex.ballAutomorphism w 0) := by
    rw [Complex.ballAutomorphism_zero]
    exact (((Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hw)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))).restrictScalars ℝ).hasFDerivAt
  have hcomp := (hdf_w.comp (0 : E) hdf_0).congr_of_eventuallyEq h_eq_nhds.symm
  have hfd_eq := hcomp.unique (hasFDerivAt_id (0 : E))
  have habs := congrArg (fun L : E →L[ℝ] E ↦ |L.det|) hfd_eq
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, abs_mul] at habs
  have hid_det : |LinearMap.det (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E)| = 1 := by
    change |LinearMap.det (LinearMap.id (R := ℝ) (M := E))| = 1
    rw [LinearMap.det_id, abs_one]
  rw [hid_det] at habs
  have hw_zero := abs_det_fderiv_real_ballAutomorphism_zero hw
  dsimp only [ContinuousLinearMap.det] at hw_zero ⊢
  rw [hw_zero] at habs
  exact eq_inv_of_mul_eq_one_left habs

/-- Real Jacobian determinant identity (`\ref{phia}`) for `Complex.ballAutomorphism a` on the
open unit ball: `|(fderiv ℝ (Complex.ballAutomorphism a) z).det| =
((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ (m + 1)`. -/
theorem abs_det_fderiv_real_ballAutomorphism {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    |(fderiv ℝ (Complex.ballAutomorphism a) z).det| =
      ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ (Module.finrank ℂ E + 1) := by
  set m := Module.finrank ℂ E
  have hfz : ‖Complex.ballAutomorphism a z‖ < 1 :=
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism (mem_ball_zero_iff.mpr ha)
      (mem_ball_zero_iff.mpr hz))
  obtain ⟨U, hU⟩ := bergmanAut_conj_ballAutomorphism (LinearIsometryEquiv.refl ℂ E) ha hz
  have h_eq_nhds :
      (Complex.ballAutomorphism (Complex.ballAutomorphism a z) ∘ Complex.ballAutomorphism a) =ᶠ[𝓝 z]
        (fun w ↦ U (Complex.ballAutomorphism z w)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    simpa [bergmanAut_def] using hU w hw
  have hdf_a :
      HasFDerivAt (Complex.ballAutomorphism a) (fderiv ℝ (Complex.ballAutomorphism a) z) z :=
    (((Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr ha)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))).restrictScalars ℝ).hasFDerivAt
  have hdf_az : HasFDerivAt (Complex.ballAutomorphism (Complex.ballAutomorphism a z))
      (fderiv ℝ (Complex.ballAutomorphism (Complex.ballAutomorphism a z))
        (Complex.ballAutomorphism a z)) (Complex.ballAutomorphism a z) :=
    (((Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hfz)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hfz))).restrictScalars ℝ).hasFDerivAt
  have hdf_z : HasFDerivAt (Complex.ballAutomorphism z)
      (fderiv ℝ (Complex.ballAutomorphism z) z) z :=
    (((Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr hz)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))).restrictScalars ℝ).hasFDerivAt
  have hdf_lhs := hdf_az.comp z hdf_a
  have hdf_rhs :=
    (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp z hdf_z
  have hfd_eq :
      (fderiv ℝ (Complex.ballAutomorphism (Complex.ballAutomorphism a z))
          (Complex.ballAutomorphism a z)).comp
          (fderiv ℝ (Complex.ballAutomorphism a) z) =
        (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
          (fderiv ℝ (Complex.ballAutomorphism z) z) :=
    (hdf_lhs.congr_of_eventuallyEq h_eq_nhds.symm).unique hdf_rhs
  have habs := congrArg (fun L : E →L[ℝ] E ↦ |L.det|) hfd_eq
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    abs_mul] at habs
  have hself1 := abs_det_fderiv_real_ballAutomorphism_self hfz
  have hself2 := abs_det_fderiv_real_ballAutomorphism_self hz
  have hU_det := abs_det_linearIsometryEquiv_complex_real U
  dsimp only [ContinuousLinearMap.det] at hself1 hself2 hU_det
  rw [hself1, hself2, hU_det, one_mul] at habs
  have h1fz : 0 < 1 - ‖Complex.ballAutomorphism a z‖ ^ 2 := by
    nlinarith [norm_nonneg (Complex.ballAutomorphism a z)]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hpow_ne : (1 - ‖Complex.ballAutomorphism a z‖ ^ 2) ^ (m + 1) ≠ 0 :=
    pow_ne_zero (m + 1) h1fz.ne'
  have hdiv :
      |(fderiv ℝ (Complex.ballAutomorphism a) z).det| =
        ((1 - ‖Complex.ballAutomorphism a z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ^ (m + 1) := by
    dsimp only [ContinuousLinearMap.det]
    have hmul := congrArg (fun t : ℝ ↦ (1 - ‖Complex.ballAutomorphism a z‖ ^ 2) ^ (m + 1) * t) habs
    rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul] at hmul
    rw [hmul, div_pow, div_eq_mul_inv]
  rw [hdiv, Complex.one_sub_norm_sq_ballAutomorphism ha hz]
  congr 1
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd0 : ‖1 - ⟪a, z⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_inner_ne_zero ha hz)
  field_simp [ha1.ne', h1z.ne', hd0]

/-- Real Jacobian determinant of a general holomorphic automorphism `bergmanAut U a`. -/
theorem abs_det_fderiv_real_bergmanAut (U : E ≃ₗᵢ[ℂ] E) {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    |(fderiv ℝ (bergmanAut U a) z).det| =
      ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ (Module.finrank ℂ E + 1) := by
  have hdf : HasFDerivAt (bergmanAut U a)
      ((U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
        (fderiv ℝ (Complex.ballAutomorphism a) z)) z :=
    (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp z
      ((((Complex.differentiableOn_ballAutomorphism (mem_ball_zero_iff.mpr ha)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))).restrictScalars ℝ).hasFDerivAt)
  rw [hdf.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv_complex_real U, one_mul,
    abs_det_fderiv_real_ballAutomorphism ha hz]

/-- Holomorphic invariance of `bergmanMeasure` under automorphisms of `ball (0 : E) 1`. -/
theorem bergmanMeasure_image_bergmanAut (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {K : Set E} (hK : MeasurableSet K) (hK_sub : K ⊆ ball (0 : E) 1) :
    bergmanMeasure E (bergmanAut U a '' K) = bergmanMeasure E K := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set q := bergmanAut U a
  have hq_maps : MapsTo q (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_bergmanAut_ball U ha
  have hq_bij : BijOn q (ball (0 : E) 1) (ball (0 : E) 1) := bijOn_bergmanAut_ball U ha
  have hq_diff : DifferentiableOn ℝ q (ball (0 : E) 1) :=
    (differentiableOn_bergmanAut U ha).restrictScalars ℝ
  have hq_fderiv : ∀ z ∈ K, HasFDerivWithinAt q (fderiv ℝ q z) K z := fun z hz ↦
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds (hK_sub hz))).hasFDerivAt.hasFDerivWithinAt
  have himg_meas : MeasurableSet (q '' K) :=
    measurable_image_of_fderivWithin hK hq_fderiv (hq_bij.injOn.mono hK_sub)
  have himg_sub : q '' K ⊆ ball (0 : E) 1 := (image_mono hK_sub).trans hq_maps.image_subset
  rw [bergmanMeasure_def, Measure.restrict_apply' measurableSet_ball,
    Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr himg_sub,
    inter_eq_left.mpr hK_sub, withDensity_apply _ himg_meas, withDensity_apply _ hK,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK hq_fderiv (hq_bij.injOn.mono hK_sub)]
  refine setLIntegral_congr_fun hK fun z hz ↦ ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz)
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd : 0 < ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero ha' hz')) 2
  have h1qz : 1 - ‖q z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 := by
    dsimp [q]
    rw [bergmanAut_def, LinearIsometryEquiv.norm_map,
      Complex.one_sub_norm_sq_ballAutomorphism ha' hz']
  have h1qz_pos : 0 < 1 - ‖q z‖ ^ 2 := by rw [h1qz]; positivity
  rw [← ENNReal.ofReal_mul (abs_nonneg _),
    show |(fderiv ℝ q z).det| =
      ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ (Module.finrank ℂ E + 1) from
    abs_det_fderiv_real_bergmanAut U ha' hz']
  congr 1
  set k := Module.finrank ℂ E + 1
  rw [h1qz, Real.rpow_neg (by positivity), Real.rpow_neg h1z.le, Real.rpow_natCast,
    Real.rpow_natCast]
  simp only [div_pow, mul_pow, inv_div]
  field_simp [h1z.ne', ha1.ne', hd.ne']

/-- Change-of-variables formula for integrals with respect to `bergmanMeasure` under holomorphic
automorphisms of `ball (0 : E) 1`. -/
theorem integral_image_bergmanAut_bergmanMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {K : Set E} (hK : MeasurableSet K) (hK_sub : K ⊆ ball (0 : E) 1) (f : E → F) :
    ∫ y in bergmanAut U a '' K, f y ∂bergmanMeasure E =
      ∫ z in K, f (bergmanAut U a z) ∂bergmanMeasure E := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set q := bergmanAut U a
  have hq_maps : MapsTo q (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_bergmanAut_ball U ha
  have hq_bij : BijOn q (ball (0 : E) 1) (ball (0 : E) 1) := bijOn_bergmanAut_ball U ha
  have hq_diff : DifferentiableOn ℝ q (ball (0 : E) 1) :=
    (differentiableOn_bergmanAut U ha).restrictScalars ℝ
  have hq_fderiv : ∀ z ∈ K, HasFDerivWithinAt q (fderiv ℝ q z) K z := fun z hz ↦
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds (hK_sub hz))).hasFDerivAt.hasFDerivWithinAt
  have himg_meas : MeasurableSet (q '' K) :=
    measurable_image_of_fderivWithin hK hq_fderiv (hq_bij.injOn.mono hK_sub)
  have himg_sub : q '' K ⊆ ball (0 : E) 1 := (image_mono hK_sub).trans hq_maps.image_subset
  let w : E → ℝ≥0 := fun z ↦
    if ‖z‖ < 1 then
      Real.toNNReal ((1 - ‖z‖ ^ 2) ^ (- ((Module.finrank ℂ E + 1 : ℕ) : ℝ)))
    else 0
  have hw_meas : Measurable w := by
    refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const) ?_
      measurable_const
    exact ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const
      _).real_toNNReal
  have hdens_eq :
      bergmanMeasure E = (volume.withDensity (fun z ↦ (w z : ℝ≥0∞))).restrict
        (ball (0 : E) 1) := by
    rw [bergmanMeasure_def]
    ext S hS
    rw [Measure.restrict_apply' measurableSet_ball, Measure.restrict_apply' measurableSet_ball,
      withDensity_apply _ (hS.inter measurableSet_ball),
      withDensity_apply _ (hS.inter measurableSet_ball)]
    refine setLIntegral_congr_fun (hS.inter measurableSet_ball) fun z hz ↦ ?_
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.2
    simp [w, hz', ENNReal.ofReal]
  rw [hdens_eq, Measure.restrict_restrict himg_meas, Measure.restrict_restrict hK,
    inter_eq_left.mpr himg_sub, inter_eq_left.mpr hK_sub,
    setIntegral_withDensity_eq_setIntegral_smul hw_meas f himg_meas,
    setIntegral_withDensity_eq_setIntegral_smul hw_meas (fun z ↦ f (q z)) hK,
    integral_image_eq_integral_abs_det_fderiv_smul volume hK hq_fderiv (hq_bij.injOn.mono hK_sub)]
  refine setIntegral_congr_fun hK fun z hz ↦ ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz)
  have hqz' : ‖q z‖ < 1 := mem_ball_zero_iff.mp (himg_sub ⟨z, hz, rfl⟩)
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd : 0 < ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero ha' hz')) 2
  have h1qz : 1 - ‖q z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 := by
    dsimp [q]
    rw [bergmanAut_def, LinearIsometryEquiv.norm_map,
      Complex.one_sub_norm_sq_ballAutomorphism ha' hz']
  have h1qz_pos : 0 < 1 - ‖q z‖ ^ 2 := by rw [h1qz]; positivity
  rw [NNReal.smul_def, smul_smul]
  congr 1
  simp only [w, hz', hqz', ↓reduceIte, Real.coe_toNNReal _ (Real.rpow_nonneg h1qz_pos.le _),
    Real.coe_toNNReal _ (Real.rpow_nonneg h1z.le _)]
  rw [show |(fderiv ℝ q z).det| =
      ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ (Module.finrank ℂ E + 1) from
    abs_det_fderiv_real_bergmanAut U ha' hz']
  set k := Module.finrank ℂ E + 1
  rw [h1qz, Real.rpow_neg (by positivity), Real.rpow_neg h1z.le, Real.rpow_natCast,
    Real.rpow_natCast]
  simp only [div_pow, mul_pow, inv_div]
  field_simp [h1z.ne', ha1.ne', hd.ne']

private lemma exists_measurable_subset_image_ae_eq_bergmanAut (U : E ≃ₗᵢ[ℂ] E) {a : E}
    (ha : a ∈ ball (0 : E) 1) {K : Set E} (hK : NullMeasurableSet K (bergmanMeasure E))
    (hK_sub : K ⊆ ball (0 : E) 1) :
    ∃ K₀ ⊆ K, MeasurableSet K₀ ∧ MeasurableSet (bergmanAut U a '' K₀) ∧
      K₀ =ᵐ[bergmanMeasure E] K ∧
      bergmanAut U a '' K₀ =ᵐ[bergmanMeasure E] bergmanAut U a '' K := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  set μ := bergmanMeasure E
  set q := bergmanAut U a
  obtain ⟨K₀, hK₀_sub, hK₀_meas, hK₀_ae⟩ := hK.exists_measurable_subset_ae_eq
  have hK₀_ball : K₀ ⊆ ball (0 : E) 1 := hK₀_sub.trans hK_sub
  have hq_bij : BijOn q (ball (0 : E) 1) (ball (0 : E) 1) := bijOn_bergmanAut_ball U ha
  have hq_diff : DifferentiableOn ℝ q (ball (0 : E) 1) :=
    (differentiableOn_bergmanAut U ha).restrictScalars ℝ
  have hq_fderiv : ∀ z ∈ K₀, HasFDerivWithinAt q (fderiv ℝ q z) K₀ z := fun z hz ↦
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds (hK₀_ball hz))).hasFDerivAt.hasFDerivWithinAt
  have himgK₀_meas : MeasurableSet (q '' K₀) :=
    measurable_image_of_fderivWithin hK₀_meas hq_fderiv (hq_bij.injOn.mono hK₀_ball)
  set N := K \ K₀
  have hN_zero : μ N = 0 := (ae_eq_set.mp hK₀_ae).2
  set N' := toMeasurable μ N ∩ ball (0 : E) 1
  have hN_sub_N' : N ⊆ N' :=
    subset_inter (subset_toMeasurable μ N) (sdiff_subset.trans hK_sub)
  have hN'_meas : MeasurableSet N' := (measurableSet_toMeasurable μ N).inter measurableSet_ball
  have hN'_zero : μ N' = 0 :=
    measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact hN_zero)
  have himgN'_zero : μ (q '' N') = 0 := by
    rw [bergmanMeasure_image_bergmanAut U ha hN'_meas inter_subset_right, hN'_zero]
  have hdiff_sub : q '' K \ q '' K₀ ⊆ q '' N' := by
    rintro _ ⟨⟨z, hzK, rfl⟩, hz_not⟩
    refine ⟨z, hN_sub_N' ⟨hzK, fun hzK₀ ↦ hz_not ⟨z, hzK₀, rfl⟩⟩, rfl⟩
  have hdiff_zero : μ (q '' K \ q '' K₀) = 0 :=
    measure_mono_null hdiff_sub himgN'_zero
  have himg_ae : q '' K₀ =ᵐ[μ] q '' K := by
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr (image_mono hK₀_sub), measure_empty], hdiff_zero⟩
  exact ⟨K₀, hK₀_sub, hK₀_meas, himgK₀_meas, hK₀_ae, himg_ae⟩

/-- Holomorphic invariance of `bergmanMeasure` on null-measurable subsets of `ball (0 : E) 1`. -/
theorem bergmanMeasure_image_bergmanAut_nullMeasurable (U : E ≃ₗᵢ[ℂ] E) {a : E}
    (ha : a ∈ ball (0 : E) 1) {K : Set E} (hK : NullMeasurableSet K (bergmanMeasure E))
    (hK_sub : K ⊆ ball (0 : E) 1) :
    bergmanMeasure E (bergmanAut U a '' K) = bergmanMeasure E K := by
  obtain ⟨K₀, hK₀_sub, hK₀_meas, _, hK₀_ae, himg_ae⟩ :=
    exists_measurable_subset_image_ae_eq_bergmanAut U ha hK hK_sub
  rw [← measure_congr himg_ae, ← measure_congr hK₀_ae]
  exact bergmanMeasure_image_bergmanAut U ha hK₀_meas (hK₀_sub.trans hK_sub)

/-- Holomorphic automorphisms preserve `NullMeasurableSet` with respect to `bergmanMeasure`. -/
theorem nullMeasurableSet_image_bergmanAut (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {K : Set E} (hK : NullMeasurableSet K (bergmanMeasure E)) (hK_sub : K ⊆ ball (0 : E) 1) :
    NullMeasurableSet (bergmanAut U a '' K) (bergmanMeasure E) := by
  obtain ⟨_, _, _, himgK₀_meas, _, himg_ae⟩ :=
    exists_measurable_subset_image_ae_eq_bergmanAut U ha hK hK_sub
  exact himgK₀_meas.nullMeasurableSet.congr himg_ae

/-- Change-of-variables formula for integrals over null-measurable subsets of `ball (0 : E) 1`
with respect to `bergmanMeasure`. -/
theorem integral_image_bergmanAut_bergmanMeasure_nullMeasurable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℂ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {K : Set E} (hK : NullMeasurableSet K (bergmanMeasure E)) (hK_sub : K ⊆ ball (0 : E) 1)
    (f : E → F) :
    ∫ y in bergmanAut U a '' K, f y ∂bergmanMeasure E =
      ∫ z in K, f (bergmanAut U a z) ∂bergmanMeasure E := by
  obtain ⟨K₀, hK₀_sub, hK₀_meas, _, hK₀_ae, himg_ae⟩ :=
    exists_measurable_subset_image_ae_eq_bergmanAut U ha hK hK_sub
  rw [← setIntegral_congr_set himg_ae, ← setIntegral_congr_set hK₀_ae]
  exact integral_image_bergmanAut_bergmanMeasure U ha hK₀_meas (hK₀_sub.trans hK_sub) f

end BergmanMeasure

/-- Counterexample showing that replacing the complex dimension `m` with the real dimension
`n = 2 m` in the Bergman measure density `(1 - ‖z‖ ^ 2) ^ (-(n + 1))` violates holomorphic
invariance on `ℂ ^ 2` (`\eqref{hyp_meas}`). -/
theorem bergmanMeasure_real_dim_exponent_not_invariant :
    let E := EuclideanSpace ℂ (Fin 2)
    let a : E := WithLp.toLp 2 ![(1 / 2 : ℂ), 0]
    let μ_real : Measure E :=
      (volume.withDensity (fun z : E ↦
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ))))).restrict
        (ball (0 : E) 1)
    a ∈ ball (0 : E) 1 ∧
      μ_real (Complex.ballAutomorphism a '' ball (0 : E) (1 / 4)) ≠
        μ_real (ball (0 : E) (1 / 4)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let a : E := WithLp.toLp 2 ![(1 / 2 : ℂ), 0]
  let f : E → ℝ≥0∞ := fun z : E ↦
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)))
  let μ_real : Measure E := (volume.withDensity f).restrict (ball (0 : E) 1)
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  have ha_norm : ‖a‖ = 1 / 2 := by
    have hsq : ‖a‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a, Fin.sum_univ_two]
    nlinarith [norm_nonneg a]
  have ha_lt : ‖a‖ < 1 := by linarith
  have ha_mem : a ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr ha_lt
  refine ⟨ha_mem, ?_⟩
  have hdimC : Module.finrank ℂ E = 2 := by
    dsimp [E]
    exact finrank_euclideanSpace_fin
  have hdimR : Module.finrank ℝ E = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, finrank_real_complex_eq_two, hdimC]
  have hdimR5 : ((Module.finrank ℝ E + 1 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by
    rw [hdimR]
  set B : Set E := ball (0 : E) (1 / 4)
  set q : E → E := Complex.ballAutomorphism a
  have hB_sub : B ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hq_diff : DifferentiableOn ℝ q (ball (0 : E) 1) :=
    (Complex.differentiableOn_ballAutomorphism ha_mem).restrictScalars ℝ
  have hq_fderiv : ∀ z ∈ B, HasFDerivWithinAt q (fderiv ℝ q z) B z := fun z hz ↦
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds (hB_sub hz))).hasFDerivAt.hasFDerivWithinAt
  have hq_inj : InjOn q B := by
    have hbij := bijOn_bergmanAut_ball (LinearIsometryEquiv.refl ℂ E) ha_mem
    exact hbij.injOn.mono hB_sub
  have himg_meas : MeasurableSet (q '' B) :=
    measurable_image_of_fderivWithin hB_meas hq_fderiv hq_inj
  have himg_sub : q '' B ⊆ ball (0 : E) 1 :=
    (image_mono hB_sub).trans (Complex.mapsTo_ballAutomorphism ha_mem).image_subset
  have hμ_img :
      μ_real (q '' B) =
        ∫⁻ z in B, ENNReal.ofReal |(fderiv ℝ q z).det| * f (q z) ∂volume := by
    dsimp [μ_real]
    rw [Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr himg_sub,
      withDensity_apply _ himg_meas,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB_meas hq_fderiv hq_inj]
  have hμ_B : μ_real B = ∫⁻ z in B, f z ∂volume := by
    dsimp [μ_real]
    rw [Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr hB_sub,
      withDensity_apply _ hB_meas]
  have hratio :
      ENNReal.ofReal ((49 / 48 : ℝ) ^ 2) * μ_real B ≤ μ_real (q '' B) := by
    rw [hμ_img, hμ_B, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hB_meas fun z hz ↦ ?_
    have hz_q : ‖z‖ < 1 / 4 := mem_ball_zero_iff.mp hz
    have hz1 : ‖z‖ < 1 := by linarith
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1a : 1 - ‖a‖ ^ 2 = 3 / 4 := by rw [ha_norm]; norm_num
    have hinner_lt : ‖⟪a, z⟫_ℂ‖ < 1 / 8 := by
      calc
        ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
        _ < (1 / 2) * (1 / 4) := by rw [ha_norm]; nlinarith [norm_nonneg z]
        _ = 1 / 8 := by norm_num
    have hden_gt : 7 / 8 < ‖1 - ⟪a, z⟫_ℂ‖ := by
      have htri : (1 : ℝ) ≤ ‖1 - ⟪a, z⟫_ℂ‖ + ‖⟪a, z⟫_ℂ‖ := by
        calc
          (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
          _ = ‖(1 - ⟪a, z⟫_ℂ) + ⟪a, z⟫_ℂ‖ := by ring_nf
          _ ≤ ‖1 - ⟪a, z⟫_ℂ‖ + ‖⟪a, z⟫_ℂ‖ := norm_add_le _ _
      linarith
    have hden_pos : 0 < ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 := by positivity
    have h1qz : 1 - ‖q z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 :=
      Complex.one_sub_norm_sq_ballAutomorphism ha_lt hz1
    have h1qz_pos : 0 < 1 - ‖q z‖ ^ 2 := by rw [h1qz, h1a]; positivity
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_det_fderiv_real_ballAutomorphism ha_lt hz1, hdimC, hdimR5,
      Real.rpow_neg h1z.le, Real.rpow_neg h1qz_pos.le, Real.rpow_natCast, Real.rpow_natCast, h1qz]
    have hquot_ge : (49 / 48 : ℝ) ≤ ‖1 - ⟪a, z⟫_ℂ‖ ^ 2 / (1 - ‖a‖ ^ 2) := by
      rw [h1a]
      nlinarith
    have hfactor :
        ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ (2 + 1) *
            (((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪a, z⟫_ℂ‖ ^ 2) ^ 5)⁻¹ =
          (‖1 - ⟪a, z⟫_ℂ‖ ^ 2 / (1 - ‖a‖ ^ 2)) ^ 2 * ((1 - ‖z‖ ^ 2) ^ 5)⁻¹ := by
      have ha1_ne : (1 - ‖a‖ ^ 2 : ℝ) ≠ 0 := by rw [h1a]; norm_num
      simp only [div_pow, mul_pow, inv_div]
      field_simp [ha1_ne, h1z.ne', hden_pos.ne']
      ring
    rw [hfactor]
    have hsq_ge : (49 / 48 : ℝ) ^ 2 ≤ (‖1 - ⟪a, z⟫_ℂ‖ ^ 2 / (1 - ‖a‖ ^ 2)) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq_ge (by positivity)
  have hμ_B_pos : 0 < μ_real B := by
    have hvol_pos : (0 : ℝ≥0∞) < volume B := measure_ball_pos volume (0 : E) (by norm_num)
    have hle : volume B ≤ μ_real B := by
      rw [hμ_B, ← setLIntegral_one]
      refine setLIntegral_mono' hB_meas fun z hz ↦ ?_
      have hz_q : ‖z‖ < 1 / 4 := mem_ball_zero_iff.mp hz
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      dsimp only [f]
      rw [hdimR5, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg h1z_pos.le, Real.rpow_natCast, one_le_inv₀ (pow_pos h1z_pos 5)]
      exact pow_le_one₀ h1z_pos.le h1z_le
    exact hvol_pos.trans_le hle
  have hμ_B_lt_top : μ_real B < ⊤ := by
    have hle : μ_real B ≤ ENNReal.ofReal ((16 / 15 : ℝ) ^ 5) * volume B := by
      rw [hμ_B]
      calc
        ∫⁻ z in B, f z ∂volume ≤ ∫⁻ _ in B, ENNReal.ofReal ((16 / 15 : ℝ) ^ 5) ∂volume := by
          refine setLIntegral_mono' hB_meas fun z hz ↦ ?_
          have hz_q : ‖z‖ < 1 / 4 := mem_ball_zero_iff.mp hz
          have h1z_ge : (15 / 16 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by linarith
          dsimp only [f]
          rw [hdimR5]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_neg h1z_pos.le, Real.rpow_natCast]
          have hpow_ge : (15 / 16 : ℝ) ^ 5 ≤ (1 - ‖z‖ ^ 2) ^ 5 :=
            pow_le_pow_left₀ (by norm_num) h1z_ge 5
          have hinv_le : ((1 - ‖z‖ ^ 2) ^ 5)⁻¹ ≤ ((15 / 16 : ℝ) ^ 5)⁻¹ :=
            inv_anti₀ (by positivity) hpow_ge
          have hrew : ((15 / 16 : ℝ) ^ 5)⁻¹ = (16 / 15 : ℝ) ^ 5 := by norm_num
          exact hinv_le.trans_eq hrew
        _ = ENNReal.ofReal ((16 / 15 : ℝ) ^ 5) * volume B := setLIntegral_const B _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  intro hEq
  rw [hEq] at hratio
  have htr_pos : 0 < (μ_real B).toReal := ENNReal.toReal_pos hμ_B_pos.ne' hμ_B_lt_top.ne
  rw [← ENNReal.ofReal_toReal hμ_B_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff htr_pos.le] at hratio
  nlinarith

end Papers.arxiv_2410_02257
