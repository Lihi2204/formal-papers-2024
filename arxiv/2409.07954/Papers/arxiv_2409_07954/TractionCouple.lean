module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07954.SemiInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Boundary Tractions, Resultant Force, and Resultant Couple on the Punctured Lens

This module formalizes under standard Lean axioms the boundary traction, resultant force, and
resultant couple on the punctured lens `\Omega_a(c_2, c_1)` and its `a \to 0^+` limit on `\Omega`.

## Main declarations

* `Papers.arxiv_2409_07954.tractionVec`, `Papers.arxiv_2409_07954.airyCircleTraction`,
  `Papers.arxiv_2409_07954.airyInnerCircleTraction`, `Papers.arxiv_2409_07954.airyBallTraction`:
  Cauchy traction operator and boundary tractions with polar formulas, symmetries, and smoothness.
* `Papers.arxiv_2409_07954.resultantForce₁Ball`, `Papers.arxiv_2409_07954.resultantForce₂Ball`,
  `Papers.arxiv_2409_07954.paperT2a`, `Papers.arxiv_2409_07954.tendsto_resultantForce₁Ball`,
  `Papers.arxiv_2409_07954.tendsto_resultantForce₂Ball`,
  `Papers.arxiv_2409_07954.tendsto_paperT2a`: resultant tractions, equilibrium balances, closed
  forms, and zero `a \to 0^+` limits.
* `Papers.arxiv_2409_07954.pointwiseMoment`, `Papers.arxiv_2409_07954.momentOuterArc`,
  `Papers.arxiv_2409_07954.momentInnerArc`, `Papers.arxiv_2409_07954.outwardMomentOuterArc`,
  `Papers.arxiv_2409_07954.outwardMomentInnerArc`,
  `Papers.arxiv_2409_07954.outwardMomentBallArcs`, `Papers.arxiv_2409_07954.totalCoupleGamma`,
  `Papers.arxiv_2409_07954.total_force_and_couple_omegaDomain`,
  `Papers.arxiv_2409_07954.not_tendsto_totalCoupleGamma_four_pi_sq_sub_one`,
  `Papers.arxiv_2409_07954.counterexample_totalCoupleGamma_stronglyElliptic`: moments, couple
  balance, `a \to 0^+` limits, repaired total-load theorem, and counterexample.

## Source correspondence

* Section 6.2 (`\label{trac}`, lines 1025–1215 of `main.tex` in `arXiv:2409.07954v1`): circle
  tractions `(6.15)`–`(6.25)` (`\eqref{n}`–`\eqref{line}`), resultant force `(6.26)`–`(6.33)`
  (`\eqref{F2c1}`–`\eqref{resF2}`), moments `(6.34)`–`(6.37)` (`\eqref{pointmom}`–`\eqref{momt}`),
  and Proposition 6.1.

## Formalization Notes

* Limiting couple in `(6.37)` (`\eqref{momt}`, line 1202) and Proposition 6.1 (`\label{totalload}`,
  lines 1207–1209) of `arXiv:2409.07954v1`: the finite-`a` formula on line 1197
  (`totalCoupleGamma_eq`) simplifies via `\cos(2\theta_A) = a^2 / (2 c_1^2) - 1` to
  `\Gamma_a = 4 (a^2 + k) (\theta_A - \theta_D)` (`totalCoupleGamma_eq_four_add_sq`). Since
  `\cos(2\theta_A) \to \cos \pi = -1` (not `0`) as `a \to 0^+`, `\Gamma_a^{c_1} \to -2 \pi k`,
  `\Gamma_a^{c_2} \to 2 \pi k`, and `\Gamma_a \to 0` (`tendsto_totalCoupleGamma`) rather than
  `4 (R^2 - 1) \pi` (`not_tendsto_totalCoupleGamma_four_pi_sq_sub_one`).
-/

public section
noncomputable section

open Filter Real Set intervalIntegral
open scoped Real Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Cauchy Traction Operator and Circle Traction Evaluations -/

/-- Planar Cauchy traction `(\sigma_{11} n_1 + \sigma_{12} n_2, \sigma_{21} n_1 + \sigma_{22} n_2)`
across a curve with normal field `n`. -/
def tractionVec (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (σ x 0 0 * (n x).1 + σ x 0 1 * (n x).2, σ x 1 0 * (n x).1 + σ x 1 1 * (n x).2)
theorem tractionVec_def (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    tractionVec σ n x =
      (σ x 0 0 * (n x).1 + σ x 0 1 * (n x).2, σ x 1 0 * (n x).1 + σ x 1 1 * (n x).2) := by rfl
@[simp, grind =] theorem tractionVec_fst (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (n : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (tractionVec σ n x).1 = σ x 0 0 * (n x).1 + σ x 0 1 * (n x).2 := by rfl
@[simp, grind =] theorem tractionVec_snd (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (n : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (tractionVec σ n x).2 = σ x 1 0 * (n x).1 + σ x 1 1 * (n x).2 := by rfl
@[simp] theorem tractionVec_neg_normal (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (n : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : tractionVec σ (fun y ↦ -n y) x = -tractionVec σ n x := by
  ext <;> simp [tractionVec_def] <;> ring

/-- Outward traction vector of `airyStress (realAiryChi k)` across the outer circle `\psi_c = 1`. -/
def airyCircleTraction (k c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  tractionVec (airyStress (realAiryChi k)) (circleOutwardNormal c) x
theorem airyCircleTraction_def (k c : ℝ) (x : ℝ × ℝ) : airyCircleTraction k c x =
    tractionVec (airyStress (realAiryChi k)) (circleOutwardNormal c) x := by rfl

/-- Outward traction vector of `airyStress (realAiryChi k)` across the inner circle `\psi_c = 1`. -/
def airyInnerCircleTraction (k c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  tractionVec (airyStress (realAiryChi k)) (innerCircleOutwardNormal c) x
theorem airyInnerCircleTraction_def (k c : ℝ) (x : ℝ × ℝ) : airyInnerCircleTraction k c x =
    tractionVec (airyStress (realAiryChi k)) (innerCircleOutwardNormal c) x := by rfl
@[simp] theorem airyInnerCircleTraction_eq_neg (k c : ℝ) (x : ℝ × ℝ) :
    airyInnerCircleTraction k c x = -airyCircleTraction k c x := by
  have hn : innerCircleOutwardNormal c = fun y ↦ -circleOutwardNormal c y := by
    ext y <;> simp only [innerCircleOutwardNormal_def, circleOutwardNormal_def, Prod.fst_neg,
      Prod.snd_neg] <;> ring
  rw [airyInnerCircleTraction_def, hn, tractionVec_neg_normal, airyCircleTraction_def]

/-- Outward traction vector of `airyStress (realAiryChi k)` across `\partial B(0, a)`. -/
def airyBallTraction (k a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  tractionVec (airyStress (realAiryChi k)) (ballOutwardNormal a) x
theorem airyBallTraction_def (k a : ℝ) (x : ℝ × ℝ) : airyBallTraction k a x =
    tractionVec (airyStress (realAiryChi k)) (ballOutwardNormal a) x := by rfl

private theorem circleCurve_mem_circleSet_diff_zero {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : circleCurve c θ ∈ circleSet c \ {(0, 0)} := by
  refine ⟨circleCurve_mem_circleSet hc.ne' θ, fun h0 ↦ ?_⟩
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo hθ
  have hx₁ : 0 < (circleCurve c θ).1 := by
    rw [congrArg Prod.fst (circleCurve_eq_two_mul_cos c θ)]; positivity
  rw [mem_singleton_iff.mp h0] at hx₁; exact lt_irrefl 0 hx₁
private theorem polarAngle_circleCurve {c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    polarAngle (circleCurve c θ) = θ := by
  have hcos : cos θ ≠ 0 := (cos_pos_of_mem_Ioo hθ).ne'
  have hquot : (circleCurve c θ).2 / (circleCurve c θ).1 = tan θ := by
    rw [circleCurve_eq_two_mul_cos, tan_eq_sin_div_cos]; dsimp only; field_simp [hc.ne', hcos]
  rw [polarAngle_def, hquot, arctan_tan hθ.1 hθ.2]
private theorem polarRadius_circleCurve {c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    polarRadius (circleCurve c θ) = 2 * c * cos θ := by
  rw [polarRadius_eq_two_mul_cos_polarAngle hc (circleCurve_mem_circleSet_diff_zero hc hθ),
    polarAngle_circleCurve hc hθ]

/-- Horizontal traction `F₁(x) = -4 θ cos(2 θ)` on `circleSet c \ {(0, 0)}` (`0 < c`). -/
theorem airyCircleTraction_fst_of_mem_circleSet (k : ℝ) {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    (airyCircleTraction k c x).1 = -4 * polarAngle x * cos (2 * polarAngle x) := by
  have hx₁ : 0 < x.1 := ((mem_circleSet_iff_circleParam hx.2 hc).mp hx.1).1
  have hn : circleOutwardNormal c x = (cos (2 * polarAngle x), sin (2 * polarAngle x)) :=
    (congrArg (circleOutwardNormal c) (eq_circleCurve_polarAngle_of_mem_circleSet hc hx)).trans
      (circleOutwardNormal_circleCurve hc.ne' (polarAngle x))
  rw [airyCircleTraction_def, tractionVec_fst, hn, airyStress_realAiryChi_zero_zero k hx₁,
    airyStress_realAiryChi_zero_one k hx₁]; ring
/-- Vertical traction `F₂(x) = -4 θ sin(2 θ) + 2 (1 + k / r²)` on `circleSet c \ {(0, 0)}`
(`0 < c`). -/
theorem airyCircleTraction_snd_of_mem_circleSet (k : ℝ) {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) : (airyCircleTraction k c x).2 =
      -4 * polarAngle x * sin (2 * polarAngle x) + 2 * (1 + k / polarRadius x ^ 2) := by
  have hx₁ : 0 < x.1 := ((mem_circleSet_iff_circleParam hx.2 hc).mp hx.1).1
  have hr2 : polarRadius x ^ 2 ≠ 0 := pow_ne_zero 2 (polarRadius_pos_of_fst_pos hx₁).ne'
  have hn : circleOutwardNormal c x = (cos (2 * polarAngle x), sin (2 * polarAngle x)) :=
    (congrArg (circleOutwardNormal c) (eq_circleCurve_polarAngle_of_mem_circleSet hc hx)).trans
      (circleOutwardNormal_circleCurve hc.ne' (polarAngle x))
  rw [airyCircleTraction_def, tractionVec_snd, hn, airyStress_realAiryChi_one_zero k hx₁,
    airyStress_realAiryChi_one_one k hx₁, add_div, div_self hr2]
  linear_combination 2 * (1 + k / polarRadius x ^ 2) * cos_sq_add_sin_sq (2 * polarAngle x)

/-- Polar formula `(airyCircleTraction k c (circleCurve c θ)).1 = -4 θ cos(2 θ)`
(`0 < c`, `θ ∈ (-π / 2, π / 2)`). -/
theorem airyCircleTraction_circleCurve_fst (k : ℝ) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    (airyCircleTraction k c (circleCurve c θ)).1 = -4 * θ * cos (2 * θ) := by
  rw [airyCircleTraction_fst_of_mem_circleSet k hc (circleCurve_mem_circleSet_diff_zero hc hθ),
    polarAngle_circleCurve hc hθ]
/-- Polar formula `(airyCircleTraction k c (circleCurve c θ)).2 =
-4 θ sin(2 θ) + 2 (1 + k / (2 c cos θ)²)` (`0 < c`, `θ ∈ (-π / 2, π / 2)`). -/
theorem airyCircleTraction_circleCurve_snd (k : ℝ) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : (airyCircleTraction k c (circleCurve c θ)).2 =
      -4 * θ * sin (2 * θ) + 2 * (1 + k / (2 * c * cos θ) ^ 2) := by
  rw [airyCircleTraction_snd_of_mem_circleSet k hc (circleCurve_mem_circleSet_diff_zero hc hθ),
    polarAngle_circleCurve hc hθ, polarRadius_circleCurve hc hθ]

/-- Odd symmetry in `θ` of `(airyCircleTraction k c (circleCurve c θ)).1`
(`0 < c`, `θ ∈ (-π / 2, π / 2)`). -/
theorem airyCircleTraction_fst_neg (k : ℝ) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : (airyCircleTraction k c (circleCurve c (-θ))).1 =
      -(airyCircleTraction k c (circleCurve c θ)).1 := by
  have hneg : -θ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [airyCircleTraction_circleCurve_fst k hc hneg, airyCircleTraction_circleCurve_fst k hc hθ]
  simp only [mul_neg, neg_mul, neg_neg, cos_neg]
/-- Even symmetry in `θ` of `(airyCircleTraction k c (circleCurve c θ)).2`
(`0 < c`, `θ ∈ (-π / 2, π / 2)`). -/
theorem airyCircleTraction_snd_neg (k : ℝ) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) : (airyCircleTraction k c (circleCurve c (-θ))).2 =
      (airyCircleTraction k c (circleCurve c θ)).2 := by
  have hneg : -θ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [airyCircleTraction_circleCurve_snd k hc hneg, airyCircleTraction_circleCurve_snd k hc hθ]
  simp only [mul_neg, neg_mul, neg_neg, sin_neg, cos_neg]

/-- Smoothness (`C^n`) of `airyCircleTraction k c` on `circleSet c \ {(0, 0)}` (`0 < c`). -/
theorem contDiffOn_airyCircleTraction_circleSet (k : ℝ) {c : ℝ} {n : ℕ∞ω} (hc : 0 < c) :
    ContDiffOn ℝ n (airyCircleTraction k c) (circleSet c \ {(0, 0)}) := by
  have hrew : airyCircleTraction k c = fun x ↦
      (airyStress (realAiryChi k) x 0 0 * ((x.1 - c) / c) +
          airyStress (realAiryChi k) x 0 1 * (x.2 / c),
        airyStress (realAiryChi k) x 1 0 * ((x.1 - c) / c) +
          airyStress (realAiryChi k) x 1 1 * (x.2 / c)) := by
    ext x <;> simp only [airyCircleTraction_def, tractionVec_def, circleOutwardNormal_def]
  have hn1 : ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ (x.1 - c) / c) {x | 0 < x.1} :=
    (contDiffOn_fst.sub contDiffOn_const).div_const c
  have hn2 : ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ x.2 / c) {x | 0 < x.1} := contDiffOn_snd.div_const c
  rw [hrew]
  exact ((((contDiffOn_airyStress_realAiryChi k 0 0).mul hn1).add
      ((contDiffOn_airyStress_realAiryChi k 0 1).mul hn2)).prodMk
    (((contDiffOn_airyStress_realAiryChi k 1 0).mul hn1).add
      ((contDiffOn_airyStress_realAiryChi k 1 1).mul hn2))).mono
    fun _ hx ↦ ((mem_circleSet_iff_circleParam hx.2 hc).mp hx.1).1
/-- Continuity of `airyCircleTraction k c` on `circleSet c \ {(0, 0)}` (`0 < c`). -/
theorem continuousOn_airyCircleTraction_circleSet (k : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (airyCircleTraction k c) (circleSet c \ {(0, 0)}) :=
  (contDiffOn_airyCircleTraction_circleSet k (n := 0) hc).continuousOn

/-! ### 2. Divergence-Free Boundary Flux Helper and Horizontal Resultant Traction -/

private theorem integral_planarDiv_eq_zero_of_forall {X : ℝ × ℝ → ℝ × ℝ} {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1})
    (hdiv : ∀ x : ℝ × ℝ, 0 < x.1 → planarDiv X x = 0) :
    ∫ x in omegaPunctured c₂ c₁ a, ((fderiv ℝ X x (1, 0)).1 + (fderiv ℝ X x (0, 1)).2) = 0 := by
  have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hx₁ : 0 < x.1 := fst_pos_of_mem_lensRegion hc₂ hc (mem_omegaPunctured.mp hx).1
  have hdiff := (hX.contDiffAt (hopen.mem_nhds hx₁)).differentiableAt one_ne_zero
  have h0 : (fderiv ℝ X x (1, 0)).1 = partialDeriv 0 (Prod.fst ∘ X) x := by
    rw [← vecComp_zero_apply, ← basisVec_zero, ← partialDeriv_def,
      ← partialDeriv_vecComp_comp hdiff 0 0, vecComp_zero]
  have h1 : (fderiv ℝ X x (0, 1)).2 = partialDeriv 1 (Prod.snd ∘ X) x := by
    rw [← vecComp_one_apply, ← basisVec_one, ← partialDeriv_def,
      ← partialDeriv_vecComp_comp hdiff 1 1, vecComp_one]
  rw [h0, h1, ← planarDiv_def, hdiv x hx₁]
private theorem mem_Ioo_of_uIcc_thetaIntersect {c a θ : ℝ} (ha : 0 < a) (hac : a < 2 * c)
    (hθ : θ ∈ uIcc (-thetaIntersect c a) (thetaIntersect c a)) : θ ∈ Ioo (-(π / 2)) (π / 2) := by
  have hint := thetaIntersect_mem_Ioo ha hac
  rw [uIcc_of_le (by linarith [hint.1])] at hθ
  exact ⟨by linarith [hθ.1, hint.2], by linarith [hθ.2, hint.2]⟩
private theorem integral_airyCircleTraction_fst_thetaIntersect (k : ℝ) {c a : ℝ}
    (ha : 0 < a) (hac : a < 2 * c) : (∫ θ in -thetaIntersect c a..thetaIntersect c a,
      (airyCircleTraction k c (circleCurve c θ)).1 * (2 * c)) = 0 := by
  have hc : 0 < c := by linarith
  set α := thetaIntersect c a
  have hsym := integral_comp_neg
    (fun θ ↦ (airyCircleTraction k c (circleCurve c θ)).1 * (2 * c)) (a := -α) (b := α)
  have hodd : (∫ θ in -α..α, (airyCircleTraction k c (circleCurve c (-θ))).1 * (2 * c)) =
      -(∫ θ in -α..α, (airyCircleTraction k c (circleCurve c θ)).1 * (2 * c)) := by
    rw [← integral_neg]
    exact integral_congr fun θ hθ ↦ by
      rw [airyCircleTraction_fst_neg k hc (mem_Ioo_of_uIcc_thetaIntersect ha hac hθ), neg_mul]
  rw [neg_neg, hodd] at hsym; linarith

/-- Positive-arclength horizontal traction integral on `\partial \Omega_a^{c_1}` vanishes
(`0 < a < 2 c₁`). -/
theorem integral_airyCircleTraction_fst_outer (k : ℝ) {c₁ a : ℝ} (ha : 0 < a) (hac₁ : a < 2 * c₁) :
    (∫ θ in thetaB c₁ a..thetaA c₁ a,
      (airyCircleTraction k c₁ (circleCurve c₁ θ)).1 * (2 * c₁)) = 0 := by
  rw [thetaB_def, thetaA_def]; exact integral_airyCircleTraction_fst_thetaIntersect k ha hac₁
/-- Clockwise horizontal traction integral on `\partial \Omega_a^{c_1}` vanishes
(`0 < a < 2 c₁`). -/
theorem integral_airyCircleTraction_fst_outer_clockwise (k : ℝ) {c₁ a : ℝ}
    (ha : 0 < a) (hac₁ : a < 2 * c₁) : (∫ θ in thetaA c₁ a..thetaB c₁ a,
      (airyCircleTraction k c₁ (circleCurve c₁ θ)).1 * (2 * c₁)) = 0 := by
  rw [integral_symm, integral_airyCircleTraction_fst_outer k ha hac₁, neg_zero]
/-- Outward horizontal traction integral on `\partial \Omega_a^{c_2}` vanishes (`0 < a < 2 c₂`). -/
theorem integral_airyInnerCircleTraction_fst_inner (k : ℝ) {c₂ a : ℝ}
    (ha : 0 < a) (hac₂ : a < 2 * c₂) : (∫ θ in thetaC c₂ a..thetaD c₂ a,
      (airyInnerCircleTraction k c₂ (circleCurve c₂ θ)).1 * (2 * c₂)) = 0 := by
  simp only [airyInnerCircleTraction_eq_neg, Prod.fst_neg, neg_mul, integral_neg, thetaC_def,
    thetaD_def, integral_airyCircleTraction_fst_thetaIntersect k ha hac₂, neg_zero]

/-- Resultant outward horizontal traction across the upper and lower ball arcs. -/
def resultantForce₁Ball (k c₂ c₁ a : ℝ) : ℝ :=
  (∫ θ in thetaD c₂ a..thetaA c₁ a, (airyBallTraction k a (ballCurve a θ)).1 * a) +
    (∫ θ in thetaB c₁ a..thetaC c₂ a, (airyBallTraction k a (ballCurve a θ)).1 * a)
theorem resultantForce₁Ball_def (k c₂ c₁ a : ℝ) : resultantForce₁Ball k c₂ c₁ a =
    (∫ θ in thetaD c₂ a..thetaA c₁ a, (airyBallTraction k a (ballCurve a θ)).1 * a) +
      (∫ θ in thetaB c₁ a..thetaC c₂ a, (airyBallTraction k a (ballCurve a θ)).1 * a) := by rfl

/-- Horizontal equilibrium force balance on `omegaPunctured c₂ c₁ a`
(`0 < c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem equilibrium_force₁_omegaPunctured (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    (∫ θ in thetaB c₁ a..thetaA c₁ a,
        (airyCircleTraction k c₁ (circleCurve c₁ θ)).1 * (2 * c₁)) +
      (∫ θ in thetaC c₂ a..thetaD c₂ a,
        (airyInnerCircleTraction k c₂ (circleCurve c₂ θ)).1 * (2 * c₂)) +
      resultantForce₁Ball k c₂ c₁ a = 0 := by
  let X : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (airyStress (realAiryChi k) y 0 0, airyStress (realAiryChi k) y 0 1)
  have hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1} :=
    (contDiffOn_airyStress_realAiryChi k 0 0).prodMk (contDiffOn_airyStress_realAiryChi k 0 1)
  have hdiv : ∀ x : ℝ × ℝ, 0 < x.1 → planarDiv X x = 0 := fun x hx₁ ↦ by
    have heq := (isInEquilibrium_iff _ _).mp (isInEquilibrium_airyStress_realAiryChi k) x hx₁
    rw [planarDiv_def]; dsimp only [X, Function.comp_def]; rw [← stressDiv_fst, heq]
  have hflux := (integral_planarDiv_omegaPunctured hc₂ hc ha hac₂ hX).symm.trans
    (integral_planarDiv_eq_zero_of_forall hc₂ hc hX hdiv)
  simpa only [X, airyCircleTraction_def, airyInnerCircleTraction_def, airyBallTraction_def,
    tractionVec_fst, resultantForce₁Ball_def, add_assoc] using hflux
/-- Identical vanishing of `resultantForce₁Ball k c₂ c₁ a` for `0 < c₂ < c₁` and `0 < a < 2 c₂`. -/
theorem resultantForce₁Ball_eq_zero (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    resultantForce₁Ball k c₂ c₁ a = 0 := by
  have hbal := equilibrium_force₁_omegaPunctured k hc₂ hc ha hac₂
  rw [integral_airyCircleTraction_fst_outer k ha (by linarith),
    integral_airyInnerCircleTraction_fst_inner k ha hac₂] at hbal; linarith
/-- As `a \to 0^+`, `resultantForce₁Ball k c₂ c₁ a \to 0` for all `0 < c₂ < c₁` and `k : ℝ`. -/
theorem tendsto_resultantForce₁Ball (k : ℝ) {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (resultantForce₁Ball k c₂ c₁) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₂)] with a ha
  exact (resultantForce₁Ball_eq_zero k hc₂ hc ha.1 ha.2).symm

/-! ### 3. Vertical Resultant Traction Integrals, Force Balance, and `a → 0⁺` Limit -/

private theorem hasDerivAt_mul_cos_two_mul (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * cos (2 * t)) (cos (2 * θ) - 2 * θ * sin (2 * θ)) θ := by
  refine ((hasDerivAt_id θ).mul ((hasDerivAt_cos (2 * θ)).comp θ
    ((hasDerivAt_id θ).const_mul (2 : ℝ)))).congr_deriv ?_
  dsimp only [Function.comp_def, id_eq]; ring
private theorem integral_airyCircleTraction_snd_thetaIntersect (k : ℝ) {c a : ℝ}
    (ha : 0 < a) (hac : a < 2 * c) : (∫ θ in -thetaIntersect c a..thetaIntersect c a,
      (airyCircleTraction k c (circleCurve c θ)).2 * (2 * c)) =
      8 * c * thetaIntersect c a * cos (2 * thetaIntersect c a) -
        4 * c * sin (2 * thetaIntersect c a) + 8 * c * thetaIntersect c a +
        2 * (k / c) * tan (thetaIntersect c a) := by
  have hc : 0 < c := by linarith
  set α := thetaIntersect c a
  let F : ℝ → ℝ := fun θ ↦
    4 * c * (θ * cos (2 * θ)) - 2 * c * sin (2 * θ) + 4 * c * θ + (k / c) * tan θ
  let f : ℝ → ℝ := fun θ ↦ (-4 * θ * sin (2 * θ) + 2 * (1 + k / (2 * c * cos θ) ^ 2)) * (2 * c)
  have hcongr : (∫ θ in -α..α, (airyCircleTraction k c (circleCurve c θ)).2 * (2 * c)) =
      ∫ θ in -α..α, f θ := integral_congr fun θ hθ ↦ by
    rw [airyCircleTraction_circleCurve_snd k hc (mem_Ioo_of_uIcc_thetaIntersect ha hac hθ)]
  have hderiv : ∀ θ ∈ uIcc (-α) α, HasDerivAt F (f θ) θ := fun θ hθ ↦ by
    have hθ_ioo := mem_Ioo_of_uIcc_thetaIntersect ha hac hθ
    have hcos : cos θ ≠ 0 := (cos_pos_of_mem_Ioo hθ_ioo).ne'
    have hdsin :=
      ((hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul (2 * c)
    refine (((((hasDerivAt_mul_cos_two_mul θ).const_mul (4 * c)).sub hdsin).add
      ((hasDerivAt_id θ).const_mul (4 * c))).add
      ((hasDerivAt_tan_of_mem_Ioo hθ_ioo).const_mul (k / c))).congr_deriv ?_
    dsimp only [f, Function.comp_def, id_eq]; field_simp [hc.ne', hcos]; ring
  have hf_cont : ContinuousOn f (uIcc (-α) α) := by
    refine ContinuousOn.mul (ContinuousOn.add (by fun_prop) (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.div (by fun_prop) fun θ hθ ↦ ?_))))
      continuousOn_const
    exact pow_ne_zero 2 (mul_pos (by positivity)
      (cos_pos_of_mem_Ioo (mem_Ioo_of_uIcc_thetaIntersect ha hac hθ))).ne'
  rw [hcongr, integral_eq_sub_of_hasDerivAt hderiv hf_cont.intervalIntegrable]
  dsimp only [F]; simp only [mul_neg, neg_mul, cos_neg, sin_neg, tan_neg]; ring

/-- Positive-arclength outward vertical traction integral on `\partial \Omega_a^{c_1}`
(`0 < a < 2 c₁`). -/
theorem integral_airyCircleTraction_snd_outer (k : ℝ) {c₁ a : ℝ} (ha : 0 < a) (hac₁ : a < 2 * c₁) :
    (∫ θ in thetaB c₁ a..thetaA c₁ a, (airyCircleTraction k c₁ (circleCurve c₁ θ)).2 * (2 * c₁)) =
      8 * c₁ * thetaA c₁ a * cos (2 * thetaA c₁ a) - 4 * c₁ * sin (2 * thetaA c₁ a) +
        8 * c₁ * thetaA c₁ a + 2 * (k / c₁) * tan (thetaA c₁ a) := by
  rw [thetaB_def, thetaA_def]; exact integral_airyCircleTraction_snd_thetaIntersect k ha hac₁
/-- Clockwise vertical traction integral on `\partial \Omega_a^{c_1}` (`0 < a < 2 c₁`). -/
theorem integral_airyCircleTraction_snd_outer_clockwise (k : ℝ) {c₁ a : ℝ}
    (ha : 0 < a) (hac₁ : a < 2 * c₁) : (∫ θ in thetaA c₁ a..thetaB c₁ a,
      (airyCircleTraction k c₁ (circleCurve c₁ θ)).2 * (2 * c₁)) =
      -8 * c₁ * thetaA c₁ a * cos (2 * thetaA c₁ a) + 4 * c₁ * sin (2 * thetaA c₁ a) -
        8 * c₁ * thetaA c₁ a - 2 * (k / c₁) * tan (thetaA c₁ a) := by
  rw [integral_symm, integral_airyCircleTraction_snd_outer k ha hac₁]; ring
/-- Vertical integral of `airyCircleTraction k c₂` on `\partial \Omega_a^{c_2}` (`0 < a < 2 c₂`). -/
theorem integral_airyCircleTraction_snd_inner (k : ℝ) {c₂ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    (∫ θ in thetaC c₂ a..thetaD c₂ a, (airyCircleTraction k c₂ (circleCurve c₂ θ)).2 * (2 * c₂)) =
      8 * c₂ * thetaD c₂ a * cos (2 * thetaD c₂ a) - 4 * c₂ * sin (2 * thetaD c₂ a) +
        8 * c₂ * thetaD c₂ a + 2 * (k / c₂) * tan (thetaD c₂ a) := by
  rw [thetaC_def, thetaD_def]; exact integral_airyCircleTraction_snd_thetaIntersect k ha hac₂
/-- Outward-normal vertical traction integral on `\partial \Omega_a^{c_2}` (`0 < a < 2 c₂`). -/
theorem integral_airyInnerCircleTraction_snd_inner (k : ℝ) {c₂ a : ℝ}
    (ha : 0 < a) (hac₂ : a < 2 * c₂) : (∫ θ in thetaC c₂ a..thetaD c₂ a,
      (airyInnerCircleTraction k c₂ (circleCurve c₂ θ)).2 * (2 * c₂)) =
      -8 * c₂ * thetaD c₂ a * cos (2 * thetaD c₂ a) + 4 * c₂ * sin (2 * thetaD c₂ a) -
        8 * c₂ * thetaD c₂ a - 2 * (k / c₂) * tan (thetaD c₂ a) := by
  simp only [airyInnerCircleTraction_eq_neg, Prod.snd_neg, neg_mul, integral_neg,
    integral_airyCircleTraction_snd_inner k ha hac₂]; ring

/-- Resultant outward vertical traction across the upper and lower ball arcs. -/
def resultantForce₂Ball (k c₂ c₁ a : ℝ) : ℝ :=
  (∫ θ in thetaD c₂ a..thetaA c₁ a, (airyBallTraction k a (ballCurve a θ)).2 * a) +
    (∫ θ in thetaB c₁ a..thetaC c₂ a, (airyBallTraction k a (ballCurve a θ)).2 * a)
theorem resultantForce₂Ball_def (k c₂ c₁ a : ℝ) : resultantForce₂Ball k c₂ c₁ a =
    (∫ θ in thetaD c₂ a..thetaA c₁ a, (airyBallTraction k a (ballCurve a θ)).2 * a) +
      (∫ θ in thetaB c₁ a..thetaC c₂ a, (airyBallTraction k a (ballCurve a θ)).2 * a) := by rfl
/-- Vertical reaction force `T_{2a} = -resultantForce₂Ball k c₂ c₁ a` across the ball arcs. -/
def paperT2a (k c₂ c₁ a : ℝ) : ℝ := -resultantForce₂Ball k c₂ c₁ a
theorem paperT2a_def (k c₂ c₁ a : ℝ) : paperT2a k c₂ c₁ a = -resultantForce₂Ball k c₂ c₁ a := by
  rfl

/-- Vertical equilibrium force balance on `omegaPunctured c₂ c₁ a`
(`0 < c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem equilibrium_force₂_omegaPunctured (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    (∫ θ in thetaB c₁ a..thetaA c₁ a, (airyCircleTraction k c₁ (circleCurve c₁ θ)).2 * (2 * c₁)) +
      (∫ θ in thetaC c₂ a..thetaD c₂ a,
        (airyInnerCircleTraction k c₂ (circleCurve c₂ θ)).2 * (2 * c₂)) +
      resultantForce₂Ball k c₂ c₁ a = 0 := by
  let X : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (airyStress (realAiryChi k) y 1 0, airyStress (realAiryChi k) y 1 1)
  have hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1} :=
    (contDiffOn_airyStress_realAiryChi k 1 0).prodMk (contDiffOn_airyStress_realAiryChi k 1 1)
  have hdiv : ∀ x : ℝ × ℝ, 0 < x.1 → planarDiv X x = 0 := fun x hx₁ ↦ by
    have heq := (isInEquilibrium_iff _ _).mp (isInEquilibrium_airyStress_realAiryChi k) x hx₁
    rw [planarDiv_def]; dsimp only [X, Function.comp_def]; rw [← stressDiv_snd, heq]
  have hflux := (integral_planarDiv_omegaPunctured hc₂ hc ha hac₂ hX).symm.trans
    (integral_planarDiv_eq_zero_of_forall hc₂ hc hX hdiv)
  simpa only [X, airyCircleTraction_def, airyInnerCircleTraction_def, airyBallTraction_def,
    tractionVec_snd, resultantForce₂Ball_def, add_assoc] using hflux
/-- Equilibrium relation `T_{2a} + \int_{\theta_A}^{\theta_B} F_2 ds +
\int_{\theta_C}^{\theta_D} F_2 ds = 0` (`0 < c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem paperT2a_balance (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    paperT2a k c₂ c₁ a +
      (∫ θ in thetaA c₁ a..thetaB c₁ a, (airyCircleTraction k c₁ (circleCurve c₁ θ)).2 * (2 * c₁)) +
      (∫ θ in thetaC c₂ a..thetaD c₂ a,
        (airyCircleTraction k c₂ (circleCurve c₂ θ)).2 * (2 * c₂)) = 0 := by
  have hac₁ : a < 2 * c₁ := by linarith
  have hbal := equilibrium_force₂_omegaPunctured k hc₂ hc ha hac₂
  rw [paperT2a_def, integral_airyCircleTraction_snd_outer_clockwise k ha hac₁,
    integral_airyCircleTraction_snd_inner k ha hac₂]
  rw [integral_airyCircleTraction_snd_outer k ha hac₁,
    integral_airyInnerCircleTraction_snd_inner k ha hac₂] at hbal; linarith
/-- Closed-form expression for `paperT2a k c₂ c₁ a` (`0 < c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem paperT2a_eq (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) : paperT2a k c₂ c₁ a =
      -8 * (c₂ * thetaD c₂ a * cos (2 * thetaD c₂ a) - c₁ * thetaA c₁ a * cos (2 * thetaA c₁ a)) -
        4 * (c₁ * sin (2 * thetaA c₁ a) - c₂ * sin (2 * thetaD c₂ a)) -
        8 * (c₂ * thetaD c₂ a - c₁ * thetaA c₁ a) -
        2 * k * (tan (thetaD c₂ a) / c₂ - tan (thetaA c₁ a) / c₁) := by
  have hbal := paperT2a_balance k hc₂ hc ha hac₂
  rw [integral_airyCircleTraction_snd_outer_clockwise k ha (by linarith),
    integral_airyCircleTraction_snd_inner k ha hac₂] at hbal
  have hk_div : 2 * (k / c₂) * tan (thetaD c₂ a) - 2 * (k / c₁) * tan (thetaA c₁ a) =
      2 * k * (tan (thetaD c₂ a) / c₂ - tan (thetaA c₁ a) / c₁) := by ring
  linarith
/-- Closed-form expression for `resultantForce₂Ball k c₂ c₁ a` (`0 < c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem resultantForce₂Ball_eq (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    resultantForce₂Ball k c₂ c₁ a =
      8 * (c₂ * thetaD c₂ a * cos (2 * thetaD c₂ a) - c₁ * thetaA c₁ a * cos (2 * thetaA c₁ a)) +
        4 * (c₁ * sin (2 * thetaA c₁ a) - c₂ * sin (2 * thetaD c₂ a)) +
        8 * (c₂ * thetaD c₂ a - c₁ * thetaA c₁ a) +
        2 * k * (tan (thetaD c₂ a) / c₂ - tan (thetaA c₁ a) / c₁) := by
  have hp := paperT2a_eq k hc₂ hc ha hac₂; rw [paperT2a_def] at hp; linarith

private def circleRegularSnd (c a : ℝ) : ℝ :=
  8 * c * thetaIntersect c a * cos (2 * thetaIntersect c a) -
    4 * c * sin (2 * thetaIntersect c a) + 8 * c * thetaIntersect c a
private theorem tendsto_circleRegularSnd {c : ℝ} (hc : 0 < c) :
    Tendsto (circleRegularSnd c) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hθ := tendsto_thetaIntersect_nhdsWithin_zero hc
  have h2θ : Tendsto (fun a ↦ 2 * thetaIntersect c a) (nhdsWithin 0 (Ioi 0)) (nhds π) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hθ.const_mul 2
  have hcos : Tendsto (fun a ↦ cos (2 * thetaIntersect c a))
      (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
    simpa [Function.comp_def, cos_pi] using (continuous_cos.tendsto π).comp h2θ
  have hsin : Tendsto (fun a ↦ sin (2 * thetaIntersect c a)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [Function.comp_def, sin_pi] using (continuous_sin.tendsto π).comp h2θ
  unfold circleRegularSnd
  convert (((hθ.const_mul (8 * c)).mul hcos).sub (hsin.const_mul (4 * c))).add
    (hθ.const_mul (8 * c)) using 2; ring
/-- As `a \to 0^+`, `paperT2a k c₂ c₁ a \to 0` for all `0 < c₂ < c₁` and `k : ℝ`. -/
theorem tendsto_paperT2a (k : ℝ) {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (paperT2a k c₂ c₁) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have htan₁ :=
    ((tendsto_tan_thetaIntersect_sub_nhdsWithin_zero hc₁).div_const c₁).const_mul (2 * k)
  have htan₂ :=
    ((tendsto_tan_thetaIntersect_sub_nhdsWithin_zero hc₂).div_const c₂).const_mul (2 * k)
  have hsum : Tendsto (fun a ↦ circleRegularSnd c₁ a - circleRegularSnd c₂ a +
      2 * k * ((tan (thetaIntersect c₁ a) - 2 * c₁ / a) / c₁) -
      2 * k * ((tan (thetaIntersect c₂ a) - 2 * c₂ / a) / c₂))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using
      (((tendsto_circleRegularSnd hc₁).sub (tendsto_circleRegularSnd hc₂)).add htan₁).sub htan₂
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₂)] with a ha
  rw [paperT2a_eq k hc₂ hc ha.1 ha.2, thetaA_def, thetaD_def]; dsimp only [circleRegularSnd]
  have ha_ne : a ≠ 0 := ha.1.ne'; field_simp [hc₁.ne', hc₂.ne', ha_ne]; ring
/-- As `a \to 0^+`, `resultantForce₂Ball k c₂ c₁ a \to 0` for all `0 < c₂ < c₁` and `k : ℝ`. -/
theorem tendsto_resultantForce₂Ball (k : ℝ) {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (resultantForce₂Ball k c₂ c₁) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h : resultantForce₂Ball k c₂ c₁ = fun a ↦ -paperT2a k c₂ c₁ a := by
    ext a; simp [paperT2a_def]
  rw [h]; simpa using (tendsto_paperT2a k hc₂ hc).neg

/-! ### 4. Pointwise and Resultant Moments and Couple Balance -/

/-- Anti-clockwise planar moment `x₁ F₂ - x₂ F₁` of a force vector `F` acting at `x`. -/
def pointwiseMoment (x F : ℝ × ℝ) : ℝ := x.1 * F.2 - x.2 * F.1
theorem pointwiseMoment_def (x F : ℝ × ℝ) : pointwiseMoment x F = x.1 * F.2 - x.2 * F.1 := by rfl
@[simp] theorem pointwiseMoment_neg_right (x F : ℝ × ℝ) :
    pointwiseMoment x (-F) = -pointwiseMoment x F := by
  simp only [pointwiseMoment_def, Prod.fst_neg, Prod.snd_neg]; ring

/-- Pointwise moment `-4 c θ sin(2 θ) + 2 c (1 + cos(2 θ)) + k / c` on `circleSet c \ {(0, 0)}`
(`0 < c`). -/
theorem pointwiseMoment_airyCircleTraction_of_mem_circleSet (k : ℝ) {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 < c) (hx : x ∈ circleSet c \ {(0, 0)}) :
    pointwiseMoment x (airyCircleTraction k c x) =
      -4 * c * polarAngle x * sin (2 * polarAngle x) +
        2 * c * (1 + cos (2 * polarAngle x)) + k / c := by
  have hcos_pos : 0 < cos (polarAngle x) :=
    cos_pos_of_mem_Ioo (by simpa [neg_div] using polarAngle_mem_Ioo x)
  rw [pointwiseMoment_def, airyCircleTraction_fst_of_mem_circleSet k hc hx,
    airyCircleTraction_snd_of_mem_circleSet k hc hx,
    (fst_eq_circleCurve_of_mem_circleSet hc hx).1, (snd_eq_circleCurve_of_mem_circleSet hc hx).2,
    polarRadius_eq_two_mul_cos_polarAngle hc hx, cos_two_mul (polarAngle x)]
  field_simp [hc.ne', hcos_pos.ne']; ring
/-- Pointwise moment `-4 c θ sin(2 θ) + 2 c (1 + cos(2 θ)) + k / c` along `circleCurve c θ`
(`0 < c`, `θ ∈ (-π / 2, π / 2)`). -/
theorem pointwiseMoment_airyCircleTraction_circleCurve (k : ℝ) {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    pointwiseMoment (circleCurve c θ) (airyCircleTraction k c (circleCurve c θ)) =
      -4 * c * θ * sin (2 * θ) + 2 * c * (1 + cos (2 * θ)) + k / c := by
  rw [pointwiseMoment_airyCircleTraction_of_mem_circleSet k hc
    (circleCurve_mem_circleSet_diff_zero hc hθ), polarAngle_circleCurve hc hθ]

/-- Clockwise outer-arc moment integral `\Gamma_a^{c_1}` from `thetaA c₁ a` to `thetaB c₁ a`. -/
def momentOuterArc (k c₁ a : ℝ) : ℝ := ∫ θ in thetaA c₁ a..thetaB c₁ a,
  pointwiseMoment (circleCurve c₁ θ) (airyCircleTraction k c₁ (circleCurve c₁ θ)) * (2 * c₁)
theorem momentOuterArc_def (k c₁ a : ℝ) : momentOuterArc k c₁ a = ∫ θ in thetaA c₁ a..thetaB c₁ a,
    pointwiseMoment (circleCurve c₁ θ) (airyCircleTraction k c₁ (circleCurve c₁ θ)) * (2 * c₁) := by
  rfl
/-- Positive-arclength outward moment integral along `\partial \Omega_a^{c_1}`. -/
def outwardMomentOuterArc (k c₁ a : ℝ) : ℝ := ∫ θ in thetaB c₁ a..thetaA c₁ a,
  pointwiseMoment (circleCurve c₁ θ) (airyCircleTraction k c₁ (circleCurve c₁ θ)) * (2 * c₁)
theorem outwardMomentOuterArc_def (k c₁ a : ℝ) : outwardMomentOuterArc k c₁ a =
    ∫ θ in thetaB c₁ a..thetaA c₁ a,
      pointwiseMoment (circleCurve c₁ θ) (airyCircleTraction k c₁ (circleCurve c₁ θ)) *
        (2 * c₁) := by rfl
@[simp] theorem outwardMomentOuterArc_eq_neg_momentOuterArc (k c₁ a : ℝ) :
    outwardMomentOuterArc k c₁ a = -momentOuterArc k c₁ a := by
  rw [outwardMomentOuterArc_def, momentOuterArc_def, integral_symm]
/-- Inner-arc moment integral `\Gamma_a^{c_2}` of `airyCircleTraction k c₂` (`thetaC..thetaD`). -/
def momentInnerArc (k c₂ a : ℝ) : ℝ := ∫ θ in thetaC c₂ a..thetaD c₂ a,
  pointwiseMoment (circleCurve c₂ θ) (airyCircleTraction k c₂ (circleCurve c₂ θ)) * (2 * c₂)
theorem momentInnerArc_def (k c₂ a : ℝ) : momentInnerArc k c₂ a = ∫ θ in thetaC c₂ a..thetaD c₂ a,
    pointwiseMoment (circleCurve c₂ θ) (airyCircleTraction k c₂ (circleCurve c₂ θ)) * (2 * c₂) := by
  rfl
/-- Outward-normal moment integral along `\partial \Omega_a^{c_2}` (`thetaC..thetaD`). -/
def outwardMomentInnerArc (k c₂ a : ℝ) : ℝ := ∫ θ in thetaC c₂ a..thetaD c₂ a,
  pointwiseMoment (circleCurve c₂ θ) (airyInnerCircleTraction k c₂ (circleCurve c₂ θ)) * (2 * c₂)
theorem outwardMomentInnerArc_def (k c₂ a : ℝ) : outwardMomentInnerArc k c₂ a =
    ∫ θ in thetaC c₂ a..thetaD c₂ a,
      pointwiseMoment (circleCurve c₂ θ) (airyInnerCircleTraction k c₂ (circleCurve c₂ θ)) *
        (2 * c₂) := by rfl
@[simp] theorem outwardMomentInnerArc_eq_neg_momentInnerArc (k c₂ a : ℝ) :
    outwardMomentInnerArc k c₂ a = -momentInnerArc k c₂ a := by
  simp only [outwardMomentInnerArc_def, momentInnerArc_def, airyInnerCircleTraction_eq_neg,
    pointwiseMoment_neg_right, neg_mul, integral_neg]

private theorem integral_pointwiseMoment_thetaIntersect (k : ℝ) {c a : ℝ}
    (ha : 0 < a) (hac : a < 2 * c) : (∫ θ in -thetaIntersect c a..thetaIntersect c a,
      pointwiseMoment (circleCurve c θ) (airyCircleTraction k c (circleCurve c θ)) * (2 * c)) =
      8 * c ^ 2 * thetaIntersect c a * cos (2 * thetaIntersect c a) +
        4 * (k + 2 * c ^ 2) * thetaIntersect c a := by
  have hc : 0 < c := by linarith
  set α := thetaIntersect c a
  let F : ℝ → ℝ := fun θ ↦ 4 * c ^ 2 * (θ * cos (2 * θ)) + 2 * (k + 2 * c ^ 2) * θ
  let f : ℝ → ℝ := fun θ ↦ (-4 * c * θ * sin (2 * θ) + 2 * c * (1 + cos (2 * θ)) + k / c) * (2 * c)
  have hcongr : (∫ θ in -α..α,
      pointwiseMoment (circleCurve c θ) (airyCircleTraction k c (circleCurve c θ)) * (2 * c)) =
      ∫ θ in -α..α, f θ := integral_congr fun θ hθ ↦ by
    rw [pointwiseMoment_airyCircleTraction_circleCurve k hc
      (mem_Ioo_of_uIcc_thetaIntersect ha hac hθ)]
  have hderiv : ∀ θ ∈ uIcc (-α) α, HasDerivAt F (f θ) θ := fun θ _ ↦ by
    refine (((hasDerivAt_mul_cos_two_mul θ).const_mul (4 * c ^ 2)).add
      ((hasDerivAt_id θ).const_mul (2 * (k + 2 * c ^ 2)))).congr_deriv ?_
    dsimp only [f, id_eq]; field_simp [hc.ne']; ring
  have hint : IntervalIntegrable f MeasureTheory.volume (-α) α :=
    (by fun_prop : Continuous f).intervalIntegrable _ _
  rw [hcongr, integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; simp only [mul_neg, neg_mul, cos_neg]; ring
private theorem moment_thetaIntersect_eq_four_add_sq (k : ℝ) {c a : ℝ}
    (ha : 0 < a) (hac : a < 2 * c) : 8 * c ^ 2 * thetaIntersect c a * cos (2 * thetaIntersect c a) +
      4 * (k + 2 * c ^ 2) * thetaIntersect c a = 4 * (a ^ 2 + k) * thetaIntersect c a := by
  have hc : 0 < c := by linarith
  rw [cos_two_mul, cos_thetaIntersect ha hac]; field_simp [hc.ne']; ring

/-- Closed form `\Gamma_a^{c_1} = -8 c_1^2 \theta_A \cos(2 \theta_A) - 4 (k + 2 c_1^2) \theta_A`
(`0 < a < 2 c₁`). -/
theorem momentOuterArc_eq (k : ℝ) {c₁ a : ℝ} (ha : 0 < a) (hac₁ : a < 2 * c₁) :
    momentOuterArc k c₁ a =
      -8 * c₁ ^ 2 * thetaA c₁ a * cos (2 * thetaA c₁ a) - 4 * (k + 2 * c₁ ^ 2) * thetaA c₁ a := by
  rw [momentOuterArc_def, integral_symm, thetaB_def, thetaA_def,
    integral_pointwiseMoment_thetaIntersect k ha hac₁]; ring
/-- Positive-arclength outward moment on `\partial \Omega_a^{c_1}` (`0 < a < 2 c₁`). -/
theorem outwardMomentOuterArc_eq (k : ℝ) {c₁ a : ℝ} (ha : 0 < a) (hac₁ : a < 2 * c₁) :
    outwardMomentOuterArc k c₁ a =
      8 * c₁ ^ 2 * thetaA c₁ a * cos (2 * thetaA c₁ a) + 4 * (k + 2 * c₁ ^ 2) * thetaA c₁ a := by
  rw [outwardMomentOuterArc_eq_neg_momentOuterArc, momentOuterArc_eq k ha hac₁]; ring
/-- Closed form `\Gamma_a^{c_2} = 8 c_2^2 \theta_D \cos(2 \theta_D) + 4 (k + 2 c_2^2) \theta_D`
(`0 < a < 2 c₂`). -/
theorem momentInnerArc_eq (k : ℝ) {c₂ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    momentInnerArc k c₂ a =
      8 * c₂ ^ 2 * thetaD c₂ a * cos (2 * thetaD c₂ a) + 4 * (k + 2 * c₂ ^ 2) * thetaD c₂ a := by
  rw [momentInnerArc_def, thetaC_def, thetaD_def]
  exact integral_pointwiseMoment_thetaIntersect k ha hac₂
/-- Outward-normal moment on `\partial \Omega_a^{c_2}` (`0 < a < 2 c₂`). -/
theorem outwardMomentInnerArc_eq (k : ℝ) {c₂ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    outwardMomentInnerArc k c₂ a =
      -8 * c₂ ^ 2 * thetaD c₂ a * cos (2 * thetaD c₂ a) - 4 * (k + 2 * c₂ ^ 2) * thetaD c₂ a := by
  rw [outwardMomentInnerArc_eq_neg_momentInnerArc, momentInnerArc_eq k ha hac₂]; ring

/-- Resultant outward moment across `\partial_{AD} B(0, a) \cup \partial_{BC} B(0, a)`. -/
def outwardMomentBallArcs (k c₂ c₁ a : ℝ) : ℝ :=
  (∫ θ in thetaD c₂ a..thetaA c₁ a,
      pointwiseMoment (ballCurve a θ) (airyBallTraction k a (ballCurve a θ)) * a) +
    (∫ θ in thetaB c₁ a..thetaC c₂ a,
      pointwiseMoment (ballCurve a θ) (airyBallTraction k a (ballCurve a θ)) * a)
theorem outwardMomentBallArcs_def (k c₂ c₁ a : ℝ) : outwardMomentBallArcs k c₂ c₁ a =
    (∫ θ in thetaD c₂ a..thetaA c₁ a,
        pointwiseMoment (ballCurve a θ) (airyBallTraction k a (ballCurve a θ)) * a) +
      (∫ θ in thetaB c₁ a..thetaC c₂ a,
        pointwiseMoment (ballCurve a θ) (airyBallTraction k a (ballCurve a θ)) * a) := by rfl
/-- Total moment `\Gamma_a = -(\Gamma_a^{c_1} + \Gamma_a^{c_2})`. -/
def totalCoupleGamma (k c₂ c₁ a : ℝ) : ℝ := -(momentOuterArc k c₁ a + momentInnerArc k c₂ a)
theorem totalCoupleGamma_def (k c₂ c₁ a : ℝ) :
    totalCoupleGamma k c₂ c₁ a = -(momentOuterArc k c₁ a + momentInnerArc k c₂ a) := by rfl
/-- Defining moment balance identity `\Gamma_a + \Gamma_a^{c_1} + \Gamma_a^{c_2} = 0`. -/
theorem totalCoupleGamma_add_arcs_eq_zero (k c₂ c₁ a : ℝ) :
    totalCoupleGamma k c₂ c₁ a + momentOuterArc k c₁ a + momentInnerArc k c₂ a = 0 := by
  rw [totalCoupleGamma_def]; ring

/-- Angular-momentum equilibrium balance on `omegaPunctured c₂ c₁ a`
(`0 < c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem equilibrium_moment_omegaPunctured (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    outwardMomentBallArcs k c₂ c₁ a + outwardMomentOuterArc k c₁ a +
      outwardMomentInnerArc k c₂ a = 0 := by
  let X : ℝ × ℝ → ℝ × ℝ := fun y ↦
    (y.1 * airyStress (realAiryChi k) y 1 0 - y.2 * airyStress (realAiryChi k) y 0 0,
     y.1 * airyStress (realAiryChi k) y 1 1 - y.2 * airyStress (realAiryChi k) y 0 1)
  have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1} :=
    contDiffOn_moment (contDiffOn_airyStress_realAiryChi k)
  have hdiv : ∀ x : ℝ × ℝ, 0 < x.1 → planarDiv X x = 0 := fun x hx₁ ↦
    planarDiv_moment_eq_zero hopen (contDiffOn_airyStress_realAiryChi k)
      (fun y _ ↦ airyStress_isSymm (realAiryChi k) y) (isInEquilibrium_airyStress_realAiryChi k) hx₁
  have hflux := (integral_planarDiv_omegaPunctured hc₂ hc ha hac₂ hX).symm.trans
    (integral_planarDiv_eq_zero_of_forall hc₂ hc hX hdiv)
  have hpt : ∀ (y : ℝ × ℝ) (n : ℝ × ℝ → ℝ × ℝ), (X y).1 * (n y).1 + (X y).2 * (n y).2 =
      pointwiseMoment y (tractionVec (airyStress (realAiryChi k)) n y) := fun y n ↦ by
    rw [pointwiseMoment_def, tractionVec_fst, tractionVec_snd]; dsimp only [X]; ring
  simp_rw [hpt, ← airyCircleTraction_def, ← airyInnerCircleTraction_def, ← airyBallTraction_def,
    ← outwardMomentOuterArc_def, ← outwardMomentInnerArc_def] at hflux
  rw [outwardMomentBallArcs_def]; linarith
/-- By angular-momentum equilibrium on `omegaPunctured c₂ c₁ a` (`0 < c₂ < c₁`, `0 < a < 2 c₂`),
`totalCoupleGamma k c₂ c₁ a = -outwardMomentBallArcs k c₂ c₁ a`. -/
theorem totalCoupleGamma_eq_neg_outwardMomentBallArcs (k : ℝ) {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    totalCoupleGamma k c₂ c₁ a = -outwardMomentBallArcs k c₂ c₁ a := by
  have hbal := equilibrium_moment_omegaPunctured k hc₂ hc ha hac₂
  rw [outwardMomentOuterArc_eq_neg_momentOuterArc,
    outwardMomentInnerArc_eq_neg_momentInnerArc] at hbal
  rw [totalCoupleGamma_def]; linarith
/-- Closed-form trigonometric formula for `totalCoupleGamma k c₂ c₁ a`
(`c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem totalCoupleGamma_eq (k : ℝ) {c₂ c₁ a : ℝ}
    (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) : totalCoupleGamma k c₂ c₁ a =
      8 * (c₁ ^ 2 * thetaA c₁ a * cos (2 * thetaA c₁ a) -
          c₂ ^ 2 * thetaD c₂ a * cos (2 * thetaD c₂ a)) +
        4 * (k + 2 * c₁ ^ 2) * thetaA c₁ a - 4 * (k + 2 * c₂ ^ 2) * thetaD c₂ a := by
  rw [totalCoupleGamma_def, momentOuterArc_eq k ha (by linarith), momentInnerArc_eq k ha hac₂]; ring
/-- Simplified finite-`a` formula `\Gamma_a = 4 (a^2 + k) (\theta_A - \theta_D)`
(`c₂ < c₁`, `0 < a < 2 c₂`). -/
theorem totalCoupleGamma_eq_four_add_sq (k : ℝ) {c₂ c₁ a : ℝ}
    (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    totalCoupleGamma k c₂ c₁ a = 4 * (a ^ 2 + k) * (thetaA c₁ a - thetaD c₂ a) := by
  have hac₁ : a < 2 * c₁ := by linarith
  rw [totalCoupleGamma_def, momentOuterArc_eq k ha hac₁, momentInnerArc_eq k ha hac₂,
    thetaA_def, thetaD_def]
  linarith [moment_thetaIntersect_eq_four_add_sq k ha hac₁,
    moment_thetaIntersect_eq_four_add_sq k ha hac₂]

/-! ### 5. `a → 0⁺` Moment Limits, Repaired Total-Load Theorem, and Counterexample -/

private theorem tendsto_four_add_sq_mul_thetaIntersect (k : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ ↦ 4 * (a ^ 2 + k) * thetaIntersect c a)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * π * k)) := by
  have ha_sq : Tendsto (fun a : ℝ ↦ 4 * (a ^ 2 + k))
      (nhdsWithin 0 (Ioi 0)) (nhds (4 * ((0 : ℝ) ^ 2 + k))) :=
    ((continuous_pow 2 |>.add continuous_const).const_mul 4).tendsto 0 |>.mono_left
      nhdsWithin_le_nhds
  convert ha_sq.mul (tendsto_thetaIntersect_nhdsWithin_zero hc) using 2; ring
/-- As `a \to 0^+`, `\Gamma_a^{c_1} \to -2 \pi k` for every `0 < c₁` and `k : ℝ`. -/
theorem tendsto_momentOuterArc (k : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (momentOuterArc k c₁) (nhdsWithin 0 (Ioi 0)) (nhds (-2 * π * k)) := by
  have hlim : Tendsto (fun a : ℝ ↦ -(4 * (a ^ 2 + k) * thetaIntersect c₁ a))
      (nhdsWithin 0 (Ioi 0)) (nhds (-2 * π * k)) := by
    convert (tendsto_four_add_sq_mul_thetaIntersect k hc₁).neg using 2; ring
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₁)] with a ha
  rw [momentOuterArc_eq k ha.1 ha.2, thetaA_def]
  linarith [moment_thetaIntersect_eq_four_add_sq k ha.1 ha.2]
/-- As `a \to 0^+`, `outwardMomentOuterArc k c₁ a \to 2 \pi k` for every `0 < c₁` and `k : ℝ`. -/
theorem tendsto_outwardMomentOuterArc (k : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (outwardMomentOuterArc k c₁) (nhdsWithin 0 (Ioi 0)) (nhds (2 * π * k)) := by
  rw [funext (outwardMomentOuterArc_eq_neg_momentOuterArc k c₁)]
  convert (tendsto_momentOuterArc k hc₁).neg using 2; ring
/-- As `a \to 0^+`, `\Gamma_a^{c_2} \to 2 \pi k` for every `0 < c₂` and `k : ℝ`. -/
theorem tendsto_momentInnerArc (k : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (momentInnerArc k c₂) (nhdsWithin 0 (Ioi 0)) (nhds (2 * π * k)) := by
  refine (tendsto_four_add_sq_mul_thetaIntersect k hc₂).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₂)] with a ha
  rw [momentInnerArc_eq k ha.1 ha.2, thetaD_def, moment_thetaIntersect_eq_four_add_sq k ha.1 ha.2]
/-- As `a \to 0^+`, `outwardMomentInnerArc k c₂ a \to -2 \pi k` for every `0 < c₂` and `k : ℝ`. -/
theorem tendsto_outwardMomentInnerArc (k : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (outwardMomentInnerArc k c₂) (nhdsWithin 0 (Ioi 0)) (nhds (-2 * π * k)) := by
  rw [funext (outwardMomentInnerArc_eq_neg_momentInnerArc k c₂)]
  convert (tendsto_momentInnerArc k hc₂).neg using 2; ring
/-- As `a \to 0^+`, the net resultant couple `\Gamma_a` converges to `0` (`0 < c₂ < c₁`). -/
theorem tendsto_totalCoupleGamma (k : ℝ) {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (totalCoupleGamma k c₂ c₁) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [funext (totalCoupleGamma_def k c₂ c₁)]
  convert ((tendsto_momentOuterArc k (hc₂.trans hc)).add (tendsto_momentInnerArc k hc₂)).neg
    using 2; ring
/-- As `a \to 0^+`, `outwardMomentBallArcs k c₂ c₁ a \to 0` for all `0 < c₂ < c₁` and `k : ℝ`. -/
theorem tendsto_outwardMomentBallArcs (k : ℝ) {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Tendsto (outwardMomentBallArcs k c₂ c₁) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hlim : Tendsto (fun a ↦ -totalCoupleGamma k c₂ c₁ a) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (tendsto_totalCoupleGamma k hc₂ hc).neg
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c₂)] with a ha
  rw [totalCoupleGamma_eq_neg_outwardMomentBallArcs k hc₂ hc ha.1 ha.2, neg_neg]

/-- Repaired total-load theorem on `\Omega = \Omega(1, R)` (`1 < R`): the horizontal and vertical
resultant forces and the net resultant couple across the ball arcs converge to `0` as `a \to 0^+`,
while the outer and inner boundary circles carry limiting outward couples `\pm 2 \pi k`. -/
theorem total_force_and_couple_omegaDomain (k : ℝ) {R : ℝ} (hR : 1 < R) :
    Tendsto (resultantForce₁Ball k 1 R) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (resultantForce₂Ball k 1 R) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (paperT2a k 1 R) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (totalCoupleGamma k 1 R) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (outwardMomentBallArcs k 1 R) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (outwardMomentOuterArc k R) (nhdsWithin 0 (Ioi 0)) (nhds (2 * π * k)) ∧
      Tendsto (outwardMomentInnerArc k 1) (nhdsWithin 0 (Ioi 0)) (nhds (-2 * π * k)) :=
  ⟨tendsto_resultantForce₁Ball k zero_lt_one hR, tendsto_resultantForce₂Ball k zero_lt_one hR,
    tendsto_paperT2a k zero_lt_one hR, tendsto_totalCoupleGamma k zero_lt_one hR,
    tendsto_outwardMomentBallArcs k zero_lt_one hR,
    tendsto_outwardMomentOuterArc k (zero_lt_one.trans hR),
    tendsto_outwardMomentInnerArc k zero_lt_one⟩

/-- For `1 < R` and `k : ℝ`, `4 (R^2 - 1) \pi \neq 0`, and neither `totalCoupleGamma k 1 R a` nor
`|totalCoupleGamma k 1 R a|` converges to `4 (R^2 - 1) \pi` as `a \to 0^+`. -/
theorem not_tendsto_totalCoupleGamma_four_pi_sq_sub_one (k : ℝ) {R : ℝ} (hR : 1 < R) :
    4 * (R ^ 2 - 1) * π ≠ 0 ∧
      ¬ Tendsto (totalCoupleGamma k 1 R) (nhdsWithin 0 (Ioi 0)) (nhds (4 * (R ^ 2 - 1) * π)) ∧
      ¬ Tendsto (fun a ↦ |totalCoupleGamma k 1 R a|) (nhdsWithin 0 (Ioi 0))
          (nhds (4 * (R ^ 2 - 1) * π)) := by
  have hsq : 0 < R ^ 2 - 1 := by nlinarith
  have hpos : 0 < 4 * (R ^ 2 - 1) * π := mul_pos (by positivity) pi_pos
  have hne : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have h0 := tendsto_totalCoupleGamma k zero_lt_one hR
  have habs0 : Tendsto (fun a ↦ |totalCoupleGamma k 1 R a|) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using h0.abs
  exact ⟨hpos.ne', fun h ↦ hpos.ne' (tendsto_nhds_unique' hne h h0),
    fun h ↦ hpos.ne' (tendsto_nhds_unique' hne h habs0)⟩

/-- Concrete strongly elliptic equilibrium counterexample at `R = 2` and `k = 16` (`4 R^2 \le k`):
the displacement stress on `omegaDomain 2` is in zero-body-force equilibrium with strongly elliptic
Lamé parameters `(semiInverseLambda 16, semiInverseMu 16)`, `4 (2^2 - 1) \pi \neq 0`,
`totalCoupleGamma 16 1 2 \to 0` as `a \to 0^+`, and neither `totalCoupleGamma 16 1 2` nor its
magnitude converges to `4 (2^2 - 1) \pi`. -/
theorem counterexample_totalCoupleGamma_stronglyElliptic :
    (1 : ℝ) < 2 ∧ 4 * (2 : ℝ) ^ 2 ≤ 16 ∧
      IsInEquilibrium
        (isotropicDisplacementStress (semiInverseLambda 16) (semiInverseMu 16) adDisplacement)
        (omegaDomain 2) ∧
      IsStronglyEllipticOn (semiInverseLambda 16) (semiInverseMu 16) (omegaDomain 2) ∧
      4 * ((2 : ℝ) ^ 2 - 1) * π ≠ 0 ∧
      Tendsto (totalCoupleGamma 16 1 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ¬ Tendsto (totalCoupleGamma 16 1 2) (nhdsWithin 0 (Ioi 0))
          (nhds (4 * ((2 : ℝ) ^ 2 - 1) * π)) ∧
      ¬ Tendsto (fun a ↦ |totalCoupleGamma 16 1 2 a|) (nhdsWithin 0 (Ioi 0))
          (nhds (4 * ((2 : ℝ) ^ 2 - 1) * π)) := by
  have hR : (1 : ℝ) < 2 := by norm_num
  have hk : 4 * (2 : ℝ) ^ 2 ≤ 16 := by norm_num
  rcases not_tendsto_totalCoupleGamma_four_pi_sq_sub_one 16 hR with ⟨hne, hnot, hnot_abs⟩
  exact ⟨hR, hk, isInEquilibrium_semiInverse_adDisplacement_omegaDomain 16 hR,
    isStronglyEllipticOn_semiInverse_omegaDomain hR hk, hne,
    tendsto_totalCoupleGamma 16 zero_lt_one hR, hnot, hnot_abs⟩

end Papers.arxiv_2409_07954

end
