module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Papers.arxiv_2411_19499.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spacelike and Timelike Enneper Surfaces

Formalization of the spacelike and timelike Enneper surfaces (Section 1) of Seher Kaya and
Rafael López, *On intrinsic rotational surfaces in the Lorentz-Minkowski space*
(`arXiv:2411.19499v1`).

## Main declarations

- `spacelikeEnneper`, `spacelikeEnneperRho`, `spacelikeEnneper_hasTwistOn_Ioi`,
  `spacelikeEnneper_hasTwistOn_Iio`, `spacelikeEnneper_meanCurv_eq_zero`.
- `timelikeEnneper`, `timelikeEnneperRho`, `timelikeEnneper_hasTwistOn`,
  `timelikeEnneper_meanCurv_eq_zero`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 1 (spacelike and timelike Enneper surfaces).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2411_19499

/-! ### 4. Spacelike and Timelike Enneper Surfaces -/

section EnneperSurfaces

private lemma differentiableAt_coordPartial_update {X : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ} (hrot : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) (j i : Fin 2) :
    DifferentiableAt ℝ
      (fun t ↦ PseudoEuclidean.coordPartial j X (Function.update p i t)) (p i) := by
  have hdiff : DifferentiableAt ℝ
      (PseudoEuclidean.coordPartial j X) (Function.update p i (p i)) := by
    rw [Function.update_eq_self]
    exact ((hrot.coordPartial_contDiffOn j).contDiffAt
      (hrot.isOpen_rectDomain.mem_nhds hp)).differentiableAt (by decide)
  have hslice : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p i t) (p i) := by
    rw [differentiableAt_pi]; intro k; by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  exact hdiff.comp (p i) hslice

private lemma differentiableAt_update_of_contDiffOn {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (hN : ContDiffOn ℝ 2 N U) {p : Fin 2 → ℝ}
    (hp : p ∈ U) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ N (Function.update p i t)) (p i) := by
  have hdiff : DifferentiableAt ℝ N (Function.update p i (p i)) := by
    rw [Function.update_eq_self]
    exact (hN.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide)
  have hslice : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p i t) (p i) := by
    rw [differentiableAt_pi]; intro k; by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  exact hdiff.comp (p i) hslice

private lemma exp_two_mul_sub_one_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.exp (2 * u) - 1 ≠ 0 := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * u < 0)]
  · linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * u)]

/-- Spacelike Enneper surface parametrization in isothermal coordinates `(u, v)` (`u ≠ 0`). -/
noncomputable def spacelikeEnneper (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (p 0) * ((Real.exp (2 * p 0) * Real.cos (3 * p 1) + 3 * Real.cos (p 1)) / 3),
    Real.exp (p 0) * ((Real.exp (2 * p 0) * Real.sin (3 * p 1) - 3 * Real.sin (p 1)) / 3),
    -(Real.exp (2 * p 0) * Real.cos (2 * p 1))]

/-- Definitional unfolding of `spacelikeEnneper`. -/
theorem spacelikeEnneper_def (p : Fin 2 → ℝ) :
    spacelikeEnneper p =
      ![Real.exp (p 0) * ((Real.exp (2 * p 0) * Real.cos (3 * p 1) + 3 * Real.cos (p 1)) / 3),
        Real.exp (p 0) * ((Real.exp (2 * p 0) * Real.sin (3 * p 1) - 3 * Real.sin (p 1)) / 3),
        -(Real.exp (2 * p 0) * Real.cos (2 * p 1))] := rfl

@[simp, grind =] theorem spacelikeEnneper_apply (u v : ℝ) :
    spacelikeEnneper (uvVec u v) =
      ![Real.exp u * ((Real.exp (2 * u) * Real.cos (3 * v) + 3 * Real.cos v) / 3),
        Real.exp u * ((Real.exp (2 * u) * Real.sin (3 * v) - 3 * Real.sin v) / 3),
        -(Real.exp (2 * u) * Real.cos (2 * v))] := rfl

/-- Conformal factor `ρ(u) = eᵘ |e²ᵘ - 1|` of `spacelikeEnneper`. -/
noncomputable def spacelikeEnneperRho (u : ℝ) : ℝ := Real.exp u * |Real.exp (2 * u) - 1|

/-- Definitional unfolding of `spacelikeEnneperRho`. -/
theorem spacelikeEnneperRho_def (u : ℝ) :
    spacelikeEnneperRho u = Real.exp u * |Real.exp (2 * u) - 1| := rfl

@[simp, grind =] theorem spacelikeEnneperRho_apply (u : ℝ) :
    spacelikeEnneperRho u = Real.exp u * |Real.exp (2 * u) - 1| := rfl

private lemma contDiff_spacelikeEnneper : ContDiff ℝ 3 spacelikeEnneper := by
  have hp0 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ p 0) := contDiff_fin2_proj 0
  have hp1 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ p 1) := contDiff_fin2_proj 1
  have he1 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ Real.exp (p 0)) := hp0.exp
  have he2 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ Real.exp (2 * p 0)) :=
    (contDiff_const.mul hp0).exp
  refine contDiff_pi.mpr fun i ↦ ?_
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · exact he1.mul (((he2.mul (contDiff_const.mul hp1).cos).add
      (contDiff_const.mul hp1.cos)).div_const 3)
  · exact he1.mul (((he2.mul (contDiff_const.mul hp1).sin).sub
      (contDiff_const.mul hp1.sin)).div_const 3)
  · exact (he2.mul (contDiff_const.mul hp1).cos).neg

private lemma coordPartial_spacelikeEnneper (u v : ℝ) :
    PseudoEuclidean.coordPartial 0 spacelikeEnneper (uvVec u v) =
      ![Real.exp u * (Real.exp (2 * u) * Real.cos (3 * v) + Real.cos v),
        Real.exp u * (Real.exp (2 * u) * Real.sin (3 * v) - Real.sin v),
        -2 * Real.exp (2 * u) * Real.cos (2 * v)] ∧
    PseudoEuclidean.coordPartial 1 spacelikeEnneper (uvVec u v) =
      ![Real.exp u * (-(Real.exp (2 * u) * Real.sin (3 * v)) - Real.sin v),
        Real.exp u * (Real.exp (2 * u) * Real.cos (3 * v) - Real.cos v),
        2 * Real.exp (2 * u) * Real.sin (2 * v)] := by
  have he1 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
  have he2 : HasDerivAt (fun t ↦ Real.exp (2 * t)) (Real.exp (2 * u) * 2) u :=
    (((hasDerivAt_id' u).const_mul 2).congr_deriv (mul_one 2)).exp
  have he3 : HasDerivAt (fun t ↦ Real.exp (3 * t)) (Real.exp (3 * u) * 3) u :=
    (((hasDerivAt_id' u).const_mul 3).congr_deriv (mul_one 3)).exp
  have hexp3 : Real.exp (3 * u) = Real.exp u * Real.exp (2 * u) := by
    rw [show 3 * u = u + 2 * u by ring, Real.exp_add]
  constructor
  · refine hasDerivAt_uvVec_zero_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have hf : (fun t ↦ spacelikeEnneper (uvVec t v) 0) =
          fun t ↦ Real.exp (3 * t) * (Real.cos (3 * v) / 3) + Real.exp t * Real.cos v := by
        funext t; dsimp [spacelikeEnneper]
        rw [show 3 * t = t + 2 * t by ring, Real.exp_add]; ring
      rw [hf]; dsimp
      exact ((he3.mul_const _).add (he1.mul_const _)).congr_deriv (by rw [hexp3]; ring)
    · have hf : (fun t ↦ spacelikeEnneper (uvVec t v) 1) =
          fun t ↦ Real.exp (3 * t) * (Real.sin (3 * v) / 3) - Real.exp t * Real.sin v := by
        funext t; dsimp [spacelikeEnneper]
        rw [show 3 * t = t + 2 * t by ring, Real.exp_add]; ring
      rw [hf]; dsimp
      exact ((he3.mul_const _).sub (he1.mul_const _)).congr_deriv (by rw [hexp3]; ring)
    · dsimp
      exact ((he2.mul_const (Real.cos (2 * v))).neg).congr_deriv (by ring)
  · refine hasDerivAt_uvVec_one_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · dsimp
      have hc3 := (((hasDerivAt_id' v).const_mul 3).congr_deriv (mul_one 3)).cos
      have hc1 := Real.hasDerivAt_cos v
      exact ((((hc3.const_mul (Real.exp (2 * u))).add (hc1.const_mul 3)).div_const 3).const_mul
        (Real.exp u)).congr_deriv (by ring)
    · dsimp
      have hs3 := (((hasDerivAt_id' v).const_mul 3).congr_deriv (mul_one 3)).sin
      have hs1 := Real.hasDerivAt_sin v
      exact ((((hs3.const_mul (Real.exp (2 * u))).sub (hs1.const_mul 3)).div_const 3).const_mul
        (Real.exp u)).congr_deriv (by ring)
    · dsimp
      have hc2 := (((hasDerivAt_id' v).const_mul 2).congr_deriv (mul_one 2)).cos
      exact ((hc2.const_mul (Real.exp (2 * u))).neg).congr_deriv (by ring)

private lemma firstFundForm_spacelikeEnneper (u v : ℝ) :
    PseudoEuclidean.firstFundForm minkowski3Sign spacelikeEnneper (uvVec u v) =
      (spacelikeEnneperRho u) ^ 2 • Matrix.diagonal ![1, 1] := by
  obtain ⟨hp0, hp1⟩ := coordPartial_spacelikeEnneper u v
  have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hρsq : spacelikeEnneperRho u ^ 2 = Real.exp u ^ 2 * (Real.exp u ^ 2 - 1) ^ 2 := by
    simp only [spacelikeEnneperRho_apply, mul_pow, sq_abs, hexp2]
  have h1 : Real.cos (3 * v) ^ 2 + Real.sin (3 * v) ^ 2 = 1 := Real.cos_sq_add_sin_sq (3 * v)
  have h2 : Real.cos v ^ 2 + Real.sin v ^ 2 = 1 := Real.cos_sq_add_sin_sq v
  have hcos4 : Real.cos (3 * v) * Real.cos v - Real.sin (3 * v) * Real.sin v =
      2 * Real.cos (2 * v) ^ 2 - 1 := by
    rw [← Real.cos_add, show 3 * v + v = 2 * (2 * v) by ring, Real.cos_two_mul]
  have hsin4 : Real.cos (3 * v) * Real.cos v - Real.sin (3 * v) * Real.sin v =
      1 - 2 * Real.sin (2 * v) ^ 2 := by
    rw [← Real.cos_add, show 3 * v + v = 2 * (2 * v) by ring, Real.cos_two_mul_eq_one_sub]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp0, lorentzInner_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
        mul_one, hρsq, hexp2]
      linear_combination Real.exp u ^ 6 * h1 + Real.exp u ^ 2 * h2 + 2 * Real.exp u ^ 4 * hcos4
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp0, hp1,
        lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
        h01, ↓reduceIte, mul_zero, hexp2]
      have hs4 : Real.sin (3 * v) * Real.cos v + Real.cos (3 * v) * Real.sin v =
          2 * Real.sin (2 * v) * Real.cos (2 * v) := by
        rw [← Real.sin_add, show 3 * v + v = 2 * (2 * v) by ring, Real.sin_two_mul]
      linear_combination -(2 * Real.exp u ^ 4 * hs4)
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp0, hp1,
        lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
        h10, ↓reduceIte, mul_zero, hexp2]
      have hs4 : Real.sin (3 * v) * Real.cos v + Real.cos (3 * v) * Real.sin v =
          2 * Real.sin (2 * v) * Real.cos (2 * v) := by
        rw [← Real.sin_add, show 3 * v + v = 2 * (2 * v) by ring, Real.sin_two_mul]
      linear_combination -(2 * Real.exp u ^ 4 * hs4)
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp1, lorentzInner_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
        mul_one, hρsq, hexp2]
      linear_combination Real.exp u ^ 6 * h1 + Real.exp u ^ 2 * h2 - 2 * Real.exp u ^ 4 * hsin4

private noncomputable def spacelikeEnneperNormalExplicit (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![2 * Real.exp (p 0) * Real.cos (p 1) / (Real.exp (2 * p 0) - 1),
    2 * Real.exp (p 0) * Real.sin (p 1) / (Real.exp (2 * p 0) - 1),
    -(Real.exp (2 * p 0) + 1) / (Real.exp (2 * p 0) - 1)]

private lemma surfaceFrameNormal_spacelikeEnneper_eq {u v : ℝ} (hu : u ≠ 0) :
    surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho (uvVec u v) =
      spacelikeEnneperNormalExplicit (uvVec u v) := by
  obtain ⟨hp0, hp1⟩ := coordPartial_spacelikeEnneper u v
  have he2ne : Real.exp (2 * u) - 1 ≠ 0 := exp_two_mul_sub_one_ne_zero hu
  have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hρsq : spacelikeEnneperRho u ^ 2 = Real.exp u ^ 2 * (Real.exp (2 * u) - 1) ^ 2 := by
    simp only [spacelikeEnneperRho_apply, mul_pow, sq_abs]
  have hc32 : Real.cos (3 * v) * Real.cos (2 * v) + Real.sin (3 * v) * Real.sin (2 * v) =
      Real.cos v := by
    rw [← Real.cos_sub, show 3 * v - 2 * v = v by ring]
  have hc21 : Real.cos (2 * v) * Real.cos v + Real.sin (2 * v) * Real.sin v = Real.cos v := by
    rw [← Real.cos_sub, show 2 * v - v = v by ring]
  have hs32 : Real.sin (3 * v) * Real.cos (2 * v) - Real.cos (3 * v) * Real.sin (2 * v) =
      Real.sin v := by
    rw [← Real.sin_sub, show 3 * v - 2 * v = v by ring]
  have hs21 : Real.sin (2 * v) * Real.cos v - Real.cos (2 * v) * Real.sin v = Real.sin v := by
    rw [← Real.sin_sub, show 2 * v - v = v by ring]
  have h3sq : Real.cos (3 * v) ^ 2 + Real.sin (3 * v) ^ 2 = 1 := Real.cos_sq_add_sin_sq (3 * v)
  have h1sq : Real.cos v ^ 2 + Real.sin v ^ 2 = 1 := Real.cos_sq_add_sin_sq v
  have hcross0 : lorentzCross (PseudoEuclidean.coordPartial 0 spacelikeEnneper (uvVec u v))
      (PseudoEuclidean.coordPartial 1 spacelikeEnneper (uvVec u v)) 0 =
      2 * Real.exp (3 * u) * (Real.exp (2 * u) - 1) * Real.cos v := by
    rw [lorentzCross_apply_zero, hp0, hp1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hexp2, show Real.exp (3 * u) = Real.exp u ^ 3 by
      rw [show 3 * u = u + 2 * u by ring, Real.exp_add, hexp2]; ring]
    linear_combination 2 * Real.exp u ^ 5 * hc32 - 2 * Real.exp u ^ 3 * hc21
  have hcross1 : lorentzCross (PseudoEuclidean.coordPartial 0 spacelikeEnneper (uvVec u v))
      (PseudoEuclidean.coordPartial 1 spacelikeEnneper (uvVec u v)) 1 =
      2 * Real.exp (3 * u) * (Real.exp (2 * u) - 1) * Real.sin v := by
    rw [lorentzCross_apply_one, hp0, hp1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hexp2, show Real.exp (3 * u) = Real.exp u ^ 3 by
      rw [show 3 * u = u + 2 * u by ring, Real.exp_add, hexp2]; ring]
    linear_combination 2 * Real.exp u ^ 5 * hs32 - 2 * Real.exp u ^ 3 * hs21
  have hcross2 : lorentzCross (PseudoEuclidean.coordPartial 0 spacelikeEnneper (uvVec u v))
      (PseudoEuclidean.coordPartial 1 spacelikeEnneper (uvVec u v)) 2 =
      -(Real.exp (2 * u) * (Real.exp (4 * u) - 1)) := by
    rw [lorentzCross_apply_two, hp0, hp1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hexp2, show Real.exp (4 * u) = Real.exp u ^ 4 by
      rw [show 4 * u = 2 * u + 2 * u by ring, Real.exp_add, hexp2]; ring]
    linear_combination -(Real.exp u ^ 6 * h3sq) + Real.exp u ^ 2 * h1sq
  rw [surfaceFrameNormal_def, uvVec_zero, lorentzCross_smul_left, lorentzCross_smul_right,
    smul_smul]
  ext i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · simp only [Pi.smul_apply, smul_eq_mul, hcross0, spacelikeEnneperNormalExplicit,
      uvVec_zero, uvVec_one, Matrix.cons_val_zero]
    rw [show (1 / spacelikeEnneperRho u * (1 / spacelikeEnneperRho u)) =
      (spacelikeEnneperRho u ^ 2)⁻¹ by ring, hρsq,
      show Real.exp (3 * u) = Real.exp u * Real.exp (2 * u) by
        rw [show 3 * u = u + 2 * u by ring, Real.exp_add]]
    field_simp [he2ne, (Real.exp_pos u).ne']; rw [hexp2]
  · simp only [Pi.smul_apply, smul_eq_mul, hcross1, spacelikeEnneperNormalExplicit,
      uvVec_zero, uvVec_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / spacelikeEnneperRho u * (1 / spacelikeEnneperRho u)) =
      (spacelikeEnneperRho u ^ 2)⁻¹ by ring, hρsq,
      show Real.exp (3 * u) = Real.exp u * Real.exp (2 * u) by
        rw [show 3 * u = u + 2 * u by ring, Real.exp_add]]
    field_simp [he2ne, (Real.exp_pos u).ne']; rw [hexp2]
  · simp only [Pi.smul_apply, smul_eq_mul, hcross2, spacelikeEnneperNormalExplicit,
      uvVec_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show (1 / spacelikeEnneperRho u * (1 / spacelikeEnneperRho u)) =
      (spacelikeEnneperRho u ^ 2)⁻¹ by ring, hρsq,
      show Real.exp (4 * u) = Real.exp (2 * u) ^ 2 by
        rw [show 4 * u = 2 * u + 2 * u by ring, Real.exp_add, sq]]
    field_simp [he2ne, (Real.exp_pos u).ne']; rw [hexp2]; ring

private lemma hasTwistOn_spacelikeEnneper_interval {I : Set ℝ} (hI : IsOpenInterval I)
    (hI0 : ∀ u ∈ I, u ≠ 0) (hρcd : ContDiffOn ℝ 2 spacelikeEnneperRho I) :
    HasTwistOn spacelikeEnneper (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho)
      I Set.univ spacelikeEnneperRho 1 1 id
      (fun u ↦ 2 / (Real.exp (2 * u) - 1) ^ 2)
      (fun u ↦ -2 / (Real.exp (2 * u) - 1) ^ 2) := by
  have hrot : IsIntrinsicRotationalOn spacelikeEnneper I Set.univ spacelikeEnneperRho 1 1 :=
    ⟨hI, isOpenInterval_univ, contDiff_spacelikeEnneper.contDiffOn, hρcd,
      fun u hu ↦ mul_pos (Real.exp_pos u) (abs_pos.mpr (exp_two_mul_sub_one_ne_zero (hI0 u hu))),
      by norm_num, by norm_num, by rintro ⟨h1, _⟩; norm_num at h1,
      fun p _ ↦ by simpa [uvVec_eq] using firstFundForm_spacelikeEnneper (p 0) (p 1)⟩
  have hunit : ∀ p ∈ rectDomain I Set.univ,
      PseudoEuclidean.IsUnitNormalAt minkowski3Sign spacelikeEnneper
        (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho) p := fun p hp ↦
    hrot.isUnitNormalAt_surfaceFrameNormal hp
  refine ⟨hrot, hunit, hrot.contDiffOn_surfaceFrameNormal, contDiff_id, fun p hp ↦ ?_⟩
  have hopen := hrot.isOpen_rectDomain
  have hunit_nhds : ∀ᶠ y in nhds p, PseudoEuclidean.IsUnitNormalAt minkowski3Sign spacelikeEnneper
      (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho) y :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) fun y hy ↦ hunit y hy
  have he2ne : Real.exp (2 * p 0) - 1 ≠ 0 := exp_two_mul_sub_one_ne_zero (hI0 (p 0) hp.1)
  have hN_nhds : surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho =ᶠ[nhds p]
      spacelikeEnneperNormalExplicit := by
    filter_upwards [hopen.mem_nhds hp] with y hy
    simpa [uvVec_eq] using surfaceFrameNormal_spacelikeEnneper_eq (u := y 0) (v := y 1)
      (hI0 (y 0) hy.1)
  have hN0_coord : PseudoEuclidean.coordPartial 0
      (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho) p =
      ![-(2 * Real.exp (p 0) * (Real.exp (2 * p 0) + 1) * Real.cos (p 1) /
          (Real.exp (2 * p 0) - 1) ^ 2),
        -(2 * Real.exp (p 0) * (Real.exp (2 * p 0) + 1) * Real.sin (p 1) /
          (Real.exp (2 * p 0) - 1) ^ 2),
        4 * Real.exp (2 * p 0) / (Real.exp (2 * p 0) - 1) ^ 2] := by
    rw [PseudoEuclidean.coordPartial_congr_of_nhds hN_nhds]
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun i ↦ ?_)
    have he1 := Real.hasDerivAt_exp (p 0)
    have he2 : HasDerivAt (fun t ↦ Real.exp (2 * t)) (Real.exp (2 * p 0) * 2) (p 0) :=
      (((hasDerivAt_id' (p 0)).const_mul 2).congr_deriv (mul_one 2)).exp
    have hden := he2.sub_const 1
    have hexp2 : Real.exp (2 * p 0) = Real.exp (p 0) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · dsimp
      exact (((he1.const_mul 2).mul_const (Real.cos (p 1))).div hden he2ne).congr_deriv (by
        rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 he2ne) (pow_ne_zero 2 he2ne), hexp2]; ring)
    · dsimp
      exact (((he1.const_mul 2).mul_const (Real.sin (p 1))).div hden he2ne).congr_deriv (by
        rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 he2ne) (pow_ne_zero 2 he2ne), hexp2]; ring)
    · dsimp
      exact (((he2.add_const 1).neg.div hden he2ne).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
          simp only [Pi.neg_apply]
          rw [div_eq_div_iff (pow_ne_zero 2 he2ne) (pow_ne_zero 2 he2ne)]; ring)
  have hN1_coord : PseudoEuclidean.coordPartial 1
      (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho) p =
      ![-(2 * Real.exp (p 0) * Real.sin (p 1) / (Real.exp (2 * p 0) - 1)),
        2 * Real.exp (p 0) * Real.cos (p 1) / (Real.exp (2 * p 0) - 1), 0] := by
    rw [PseudoEuclidean.coordPartial_congr_of_nhds hN_nhds]
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · dsimp
      exact ((((Real.hasDerivAt_cos (p 1)).const_mul 2).mul_const (Real.exp (p 0))).div_const
        (Real.exp (2 * p 0) - 1)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp [spacelikeEnneperNormalExplicit]
            simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            ring) |>.congr_deriv (by ring)
    · dsimp
      exact ((((Real.hasDerivAt_sin (p 1)).const_mul 2).mul_const (Real.exp (p 0))).div_const
        (Real.exp (2 * p 0) - 1)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp [spacelikeEnneperNormalExplicit]
            simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            ring) |>.congr_deriv (by ring)
    · exact (hasDerivAt_const (p 1) _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp [spacelikeEnneperNormalExplicit]
          rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)])
  obtain ⟨hX0, hX1⟩ := coordPartial_spacelikeEnneper (p 0) (p 1)
  rw [uvVec_eq] at hX0 hX1
  have hII : PseudoEuclidean.secondFundForm minkowski3Sign spacelikeEnneper
      (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho) p =
      Matrix.of ![![2 * Real.exp (2 * p 0) * Real.cos (2 * p 1),
          -2 * Real.exp (2 * p 0) * Real.sin (2 * p 1)],
        ![-2 * Real.exp (2 * p 0) * Real.sin (2 * p 1),
          -2 * Real.exp (2 * p 0) * Real.cos (2 * p 1)]] := by
    have hc31 : Real.cos (3 * p 1) * Real.cos (p 1) + Real.sin (3 * p 1) * Real.sin (p 1) =
        Real.cos (2 * p 1) := by
      rw [← Real.cos_sub, show 3 * p 1 - p 1 = 2 * p 1 by ring]
    have hs31 : Real.sin (3 * p 1) * Real.cos (p 1) - Real.cos (3 * p 1) * Real.sin (p 1) =
        Real.sin (2 * p 1) := by
      rw [← Real.sin_sub, show 3 * p 1 - p 1 = 2 * p 1 by ring]
    have hcos2 : Real.cos (2 * p 1) = Real.cos (p 1) ^ 2 - Real.sin (p 1) ^ 2 :=
      Real.cos_two_mul' (p 1)
    have hsin2 : Real.sin (2 * p 1) = 2 * Real.sin (p 1) * Real.cos (p 1) :=
      Real.sin_two_mul (p 1)
    have hexp2 : Real.exp (2 * p 0) = Real.exp (p 0) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    ext i j
    rw [PseudoEuclidean.secondFundForm_eq_neg_of_isUnitNormalAt_nhds hunit_nhds
      (differentiableAt_coordPartial_update hrot hp j i)
      (differentiableAt_update_of_contDiffOn hopen hrot.contDiffOn_surfaceFrameNormal hp i),
      ← lorentzInner_def]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [hX0, hN0_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((Real.exp (p 0) * (Real.exp (2 * p 0) * Real.cos (3 * p 1) + Real.cos (p 1))) *
            (-(2 * Real.exp (p 0) * (Real.exp (2 * p 0) + 1) * Real.cos (p 1) /
              (Real.exp (2 * p 0) - 1) ^ 2)) +
            (Real.exp (p 0) * (Real.exp (2 * p 0) * Real.sin (3 * p 1) - Real.sin (p 1))) *
            (-(2 * Real.exp (p 0) * (Real.exp (2 * p 0) + 1) * Real.sin (p 1) /
              (Real.exp (2 * p 0) - 1) ^ 2)) -
            (-2 * Real.exp (2 * p 0) * Real.cos (2 * p 1)) *
            (4 * Real.exp (2 * p 0) / (Real.exp (2 * p 0) - 1) ^ 2)) =
          (2 * Real.exp (p 0) ^ 2 * (Real.exp (2 * p 0) + 1) *
            (Real.exp (2 * p 0) *
              (Real.cos (3 * p 1) * Real.cos (p 1) + Real.sin (3 * p 1) * Real.sin (p 1)) +
              (Real.cos (p 1) ^ 2 - Real.sin (p 1) ^ 2)) -
            8 * Real.exp (2 * p 0) ^ 2 * Real.cos (2 * p 1)) /
            (Real.exp (2 * p 0) - 1) ^ 2 by ring,
          div_eq_iff (pow_ne_zero 2 he2ne), hc31, ← hcos2, hexp2]
        ring
      · rw [hX1, hN0_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((Real.exp (p 0) * (-(Real.exp (2 * p 0) * Real.sin (3 * p 1)) -
              Real.sin (p 1))) *
            (-(2 * Real.exp (p 0) * (Real.exp (2 * p 0) + 1) * Real.cos (p 1) /
              (Real.exp (2 * p 0) - 1) ^ 2)) +
            (Real.exp (p 0) * (Real.exp (2 * p 0) * Real.cos (3 * p 1) - Real.cos (p 1))) *
            (-(2 * Real.exp (p 0) * (Real.exp (2 * p 0) + 1) * Real.sin (p 1) /
              (Real.exp (2 * p 0) - 1) ^ 2)) -
            (2 * Real.exp (2 * p 0) * Real.sin (2 * p 1)) *
            (4 * Real.exp (2 * p 0) / (Real.exp (2 * p 0) - 1) ^ 2)) =
          (-(2 * Real.exp (p 0) ^ 2 * (Real.exp (2 * p 0) + 1) *
            (Real.exp (2 * p 0) *
              (Real.sin (3 * p 1) * Real.cos (p 1) - Real.cos (3 * p 1) * Real.sin (p 1)) +
              2 * Real.sin (p 1) * Real.cos (p 1))) +
            8 * Real.exp (2 * p 0) ^ 2 * Real.sin (2 * p 1)) /
            (Real.exp (2 * p 0) - 1) ^ 2 by ring,
          div_eq_iff (pow_ne_zero 2 he2ne), hs31, ← hsin2, hexp2]
        ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [hX0, hN1_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((Real.exp (p 0) * (Real.exp (2 * p 0) * Real.cos (3 * p 1) + Real.cos (p 1))) *
            (-(2 * Real.exp (p 0) * Real.sin (p 1) / (Real.exp (2 * p 0) - 1))) +
            (Real.exp (p 0) * (Real.exp (2 * p 0) * Real.sin (3 * p 1) - Real.sin (p 1))) *
            (2 * Real.exp (p 0) * Real.cos (p 1) / (Real.exp (2 * p 0) - 1)) -
            (-2 * Real.exp (2 * p 0) * Real.cos (2 * p 1)) * 0) =
          (2 * Real.exp (p 0) ^ 2 *
            (-(Real.exp (2 * p 0) *
              (Real.sin (3 * p 1) * Real.cos (p 1) - Real.cos (3 * p 1) * Real.sin (p 1))) +
              2 * Real.sin (p 1) * Real.cos (p 1))) /
            (Real.exp (2 * p 0) - 1) by ring,
          div_eq_iff he2ne, hs31, ← hsin2, hexp2]
        ring
      · rw [hX1, hN1_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((Real.exp (p 0) * (-(Real.exp (2 * p 0) * Real.sin (3 * p 1)) -
              Real.sin (p 1))) *
            (-(2 * Real.exp (p 0) * Real.sin (p 1) / (Real.exp (2 * p 0) - 1))) +
            (Real.exp (p 0) * (Real.exp (2 * p 0) * Real.cos (3 * p 1) - Real.cos (p 1))) *
            (2 * Real.exp (p 0) * Real.cos (p 1) / (Real.exp (2 * p 0) - 1)) -
            (2 * Real.exp (2 * p 0) * Real.sin (2 * p 1)) * 0) =
          (2 * Real.exp (p 0) ^ 2 *
            (-(Real.exp (2 * p 0) *
              (Real.cos (3 * p 1) * Real.cos (p 1) + Real.sin (3 * p 1) * Real.sin (p 1))) +
              (Real.cos (p 1) ^ 2 - Real.sin (p 1) ^ 2))) /
            (Real.exp (2 * p 0) - 1) by ring,
          div_eq_iff he2ne, hc31, ← hcos2, hexp2]
        ring
  have hS : PseudoEuclidean.shapeOp minkowski3Sign spacelikeEnneper
      (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho) p =
      rotMatrix (-id (p 1)) *
        Matrix.diagonal ![2 / (Real.exp (2 * p 0) - 1) ^ 2,
          -2 / (Real.exp (2 * p 0) - 1) ^ 2] *
        rotMatrix (id (p 1)) := by
    refine PseudoEuclidean.shapeOp_eq_of_mul (hrot.isNonDegenerateAt hp) ?_
    rw [hrot.firstFundForm_eq hp, hII, rotMatrix_conj_diag]
    have hρsq : spacelikeEnneperRho (p 0) ^ 2 =
        Real.exp (2 * p 0) * (Real.exp (2 * p 0) - 1) ^ 2 := by
      simp only [spacelikeEnneperRho_apply, mul_pow, sq_abs]; rw [two_mul (p 0), Real.exp_add, sq]
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_one, h01, mul_zero,
          hρsq]
        field_simp [he2ne]; rw [Real.cos_two_mul']; ring
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_one, h01, mul_zero,
          hρsq]
        field_simp [he2ne]; ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_one, h10, mul_zero,
          hρsq]
        field_simp [he2ne]; ring
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_one, h10, mul_zero,
          hρsq]
        field_simp [he2ne]; rw [Real.cos_two_mul']; ring
  simpa using hS

/-- Spacelike Enneper surface on `(0, ∞) × ℝ` has twist `id` and principal curvatures
`± 2 / (e²ᵘ - 1)²`. -/
theorem spacelikeEnneper_hasTwistOn_Ioi :
    HasTwistOn spacelikeEnneper (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho)
      (Set.Ioi 0) Set.univ spacelikeEnneperRho 1 1 id
      (fun u ↦ 2 / (Real.exp (2 * u) - 1) ^ 2)
      (fun u ↦ -2 / (Real.exp (2 * u) - 1) ^ 2) := by
  refine hasTwistOn_spacelikeEnneper_interval (isOpenInterval_Ioi 0)
    (fun _ hu ↦ ne_of_gt hu) ?_
  have hcd : ContDiffOn ℝ 2 (fun u ↦ Real.exp u * (Real.exp (2 * u) - 1)) (Set.Ioi 0) :=
    (contDiff_id.exp.mul ((contDiff_const.mul contDiff_id).exp.sub contDiff_const)).contDiffOn
  refine hcd.congr fun u hu ↦ ?_
  have hgt : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
  simp [spacelikeEnneperRho_apply, abs_of_pos (sub_pos.mpr hgt)]

/-- Spacelike Enneper surface on `(-∞, 0) × ℝ` has twist `id` and principal curvatures
`± 2 / (e²ᵘ - 1)²`. -/
theorem spacelikeEnneper_hasTwistOn_Iio :
    HasTwistOn spacelikeEnneper (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho)
      (Set.Iio 0) Set.univ spacelikeEnneperRho 1 1 id
      (fun u ↦ 2 / (Real.exp (2 * u) - 1) ^ 2)
      (fun u ↦ -2 / (Real.exp (2 * u) - 1) ^ 2) := by
  refine hasTwistOn_spacelikeEnneper_interval (isOpenInterval_Iio 0)
    (fun _ hu ↦ ne_of_lt hu) ?_
  have hcd : ContDiffOn ℝ 2 (fun u ↦ Real.exp u * (1 - Real.exp (2 * u))) (Set.Iio 0) :=
    (contDiff_id.exp.mul (contDiff_const.sub (contDiff_const.mul contDiff_id).exp)).contDiffOn
  refine hcd.congr fun u hu ↦ ?_
  have hlt : Real.exp (2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Iio.mp hu])
  simp [spacelikeEnneperRho_apply, abs_of_neg (sub_neg.mpr hlt), neg_sub]

/-- Zero mean curvature (`H = 0`) of `spacelikeEnneper` for all `u ≠ 0`. -/
theorem spacelikeEnneper_meanCurv_eq_zero {p : Fin 2 → ℝ} (hp : p 0 ≠ 0) :
    PseudoEuclidean.meanCurv minkowski3Sign spacelikeEnneper
      (surfaceFrameNormal spacelikeEnneper spacelikeEnneperRho) p = 0 := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [spacelikeEnneper_hasTwistOn_Iio.meanCurv_eq (by simp [hlt])]; ring
  · rw [spacelikeEnneper_hasTwistOn_Ioi.meanCurv_eq (by simp [hgt])]; ring

/-- Timelike Enneper surface parametrization in paraconformal coordinates `(u, v) ∈ ℝ²`. -/
noncomputable def timelikeEnneper (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (2 * p 0) * Real.cosh (2 * p 1),
    Real.exp (p 0) * ((3 * Real.cosh (p 1) - Real.exp (2 * p 0) * Real.cosh (3 * p 1)) / 3),
    Real.exp (p 0) * ((3 * Real.sinh (p 1) + Real.exp (2 * p 0) * Real.sinh (3 * p 1)) / 3)]

/-- Definitional unfolding of `timelikeEnneper`. -/
theorem timelikeEnneper_def (p : Fin 2 → ℝ) :
    timelikeEnneper p =
      ![Real.exp (2 * p 0) * Real.cosh (2 * p 1),
        Real.exp (p 0) * ((3 * Real.cosh (p 1) - Real.exp (2 * p 0) * Real.cosh (3 * p 1)) / 3),
        Real.exp (p 0) * ((3 * Real.sinh (p 1) + Real.exp (2 * p 0) * Real.sinh (3 * p 1)) / 3)] :=
  rfl

@[simp, grind =] theorem timelikeEnneper_apply (u v : ℝ) :
    timelikeEnneper (uvVec u v) =
      ![Real.exp (2 * u) * Real.cosh (2 * v),
        Real.exp u * ((3 * Real.cosh v - Real.exp (2 * u) * Real.cosh (3 * v)) / 3),
        Real.exp u * ((3 * Real.sinh v + Real.exp (2 * u) * Real.sinh (3 * v)) / 3)] := rfl

/-- Conformal factor `ρ(u) = eᵘ (1 + e²ᵘ)` of `timelikeEnneper`. -/
noncomputable def timelikeEnneperRho (u : ℝ) : ℝ := Real.exp u * (1 + Real.exp (2 * u))

/-- Definitional unfolding of `timelikeEnneperRho`. -/
theorem timelikeEnneperRho_def (u : ℝ) :
    timelikeEnneperRho u = Real.exp u * (1 + Real.exp (2 * u)) := rfl

@[simp, grind =] theorem timelikeEnneperRho_apply (u : ℝ) :
    timelikeEnneperRho u = Real.exp u * (1 + Real.exp (2 * u)) := rfl

private lemma contDiff_timelikeEnneper : ContDiff ℝ 3 timelikeEnneper := by
  have hp0 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ p 0) := contDiff_fin2_proj 0
  have hp1 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ p 1) := contDiff_fin2_proj 1
  have he1 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ Real.exp (p 0)) := hp0.exp
  have he2 : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ Real.exp (2 * p 0)) :=
    (contDiff_const.mul hp0).exp
  refine contDiff_pi.mpr fun i ↦ ?_
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · exact he2.mul (contDiff_const.mul hp1).cosh
  · exact he1.mul (((contDiff_const.mul hp1.cosh).sub
      (he2.mul (contDiff_const.mul hp1).cosh)).div_const 3)
  · exact he1.mul (((contDiff_const.mul hp1.sinh).add
      (he2.mul (contDiff_const.mul hp1).sinh)).div_const 3)

private lemma coordPartial_timelikeEnneper (u v : ℝ) :
    PseudoEuclidean.coordPartial 0 timelikeEnneper (uvVec u v) =
      ![2 * Real.exp (2 * u) * Real.cosh (2 * v),
        Real.exp u * (Real.cosh v - Real.exp (2 * u) * Real.cosh (3 * v)),
        Real.exp u * (Real.sinh v + Real.exp (2 * u) * Real.sinh (3 * v))] ∧
    PseudoEuclidean.coordPartial 1 timelikeEnneper (uvVec u v) =
      ![2 * Real.exp (2 * u) * Real.sinh (2 * v),
        Real.exp u * (Real.sinh v - Real.exp (2 * u) * Real.sinh (3 * v)),
        Real.exp u * (Real.cosh v + Real.exp (2 * u) * Real.cosh (3 * v))] := by
  have he1 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
  have he2 : HasDerivAt (fun t ↦ Real.exp (2 * t)) (Real.exp (2 * u) * 2) u :=
    (((hasDerivAt_id' u).const_mul 2).congr_deriv (mul_one 2)).exp
  have he3 : HasDerivAt (fun t ↦ Real.exp (3 * t)) (Real.exp (3 * u) * 3) u :=
    (((hasDerivAt_id' u).const_mul 3).congr_deriv (mul_one 3)).exp
  have hexp3 : Real.exp (3 * u) = Real.exp u * Real.exp (2 * u) := by
    rw [show 3 * u = u + 2 * u by ring, Real.exp_add]
  constructor
  · refine hasDerivAt_uvVec_zero_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · dsimp
      exact (he2.mul_const (Real.cosh (2 * v))).congr_deriv (by ring)
    · have hf : (fun t ↦ timelikeEnneper (uvVec t v) 1) =
          fun t ↦ Real.exp t * Real.cosh v - Real.exp (3 * t) * (Real.cosh (3 * v) / 3) := by
        funext t; dsimp [timelikeEnneper]
        rw [show 3 * t = t + 2 * t by ring, Real.exp_add]; ring
      rw [hf]; dsimp
      exact ((he1.mul_const _).sub (he3.mul_const _)).congr_deriv (by rw [hexp3]; ring)
    · have hf : (fun t ↦ timelikeEnneper (uvVec t v) 2) =
          fun t ↦ Real.exp t * Real.sinh v + Real.exp (3 * t) * (Real.sinh (3 * v) / 3) := by
        funext t; dsimp [timelikeEnneper]
        rw [show 3 * t = t + 2 * t by ring, Real.exp_add]; ring
      rw [hf]; dsimp
      exact ((he1.mul_const _).add (he3.mul_const _)).congr_deriv (by rw [hexp3]; ring)
  · refine hasDerivAt_uvVec_one_coordPartial (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · dsimp
      have hc2 := (((hasDerivAt_id' v).const_mul 2).congr_deriv (mul_one 2)).cosh
      exact (hc2.const_mul (Real.exp (2 * u))).congr_deriv (by ring)
    · dsimp
      have hc3 := (((hasDerivAt_id' v).const_mul 3).congr_deriv (mul_one 3)).cosh
      have hc1 := Real.hasDerivAt_cosh v
      exact ((((hc1.const_mul 3).sub (hc3.const_mul (Real.exp (2 * u)))).div_const 3).const_mul
        (Real.exp u)).congr_deriv (by ring)
    · dsimp
      have hs3 := (((hasDerivAt_id' v).const_mul 3).congr_deriv (mul_one 3)).sinh
      have hs1 := Real.hasDerivAt_sinh v
      exact ((((hs1.const_mul 3).add (hs3.const_mul (Real.exp (2 * u)))).div_const 3).const_mul
        (Real.exp u)).congr_deriv (by ring)

private lemma firstFundForm_timelikeEnneper (u v : ℝ) :
    PseudoEuclidean.firstFundForm minkowski3Sign timelikeEnneper (uvVec u v) =
      (timelikeEnneperRho u) ^ 2 • Matrix.diagonal ![1, -1] := by
  obtain ⟨hp0, hp1⟩ := coordPartial_timelikeEnneper u v
  have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hρsq : timelikeEnneperRho u ^ 2 = Real.exp u ^ 2 * (1 + Real.exp u ^ 2) ^ 2 := by
    simp only [timelikeEnneperRho_apply, mul_pow, hexp2]
  have h1 : Real.cosh (3 * v) ^ 2 - Real.sinh (3 * v) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (3 * v)
  have h2 : Real.cosh v ^ 2 - Real.sinh v ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq v
  have h3 : Real.cosh (3 * v) * Real.cosh v + Real.sinh (3 * v) * Real.sinh v =
      2 * Real.cosh (2 * v) ^ 2 - 1 := by
    rw [← Real.cosh_add, show 3 * v + v = 2 * (2 * v) by ring, Real.cosh_two_mul]
    linear_combination -Real.cosh_sq_sub_sinh_sq (2 * v)
  have h4 : Real.cosh (3 * v) * Real.cosh v + Real.sinh (3 * v) * Real.sinh v =
      2 * Real.sinh (2 * v) ^ 2 + 1 := by
    rw [← Real.cosh_add, show 3 * v + v = 2 * (2 * v) by ring, Real.cosh_two_mul]
    linear_combination Real.cosh_sq_sub_sinh_sq (2 * v)
  have hs4 : Real.sinh (3 * v) * Real.cosh v + Real.cosh (3 * v) * Real.sinh v =
      2 * Real.sinh (2 * v) * Real.cosh (2 * v) := by
    rw [← Real.sinh_add, show 3 * v + v = 2 * (2 * v) by ring, Real.sinh_two_mul]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp0, lorentzInner_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
        mul_one, hρsq, hexp2]
      linear_combination Real.exp u ^ 6 * h1 + Real.exp u ^ 2 * h2 - 2 * Real.exp u ^ 4 * h3
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp0, hp1,
        lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
        h01, ↓reduceIte, mul_zero, hexp2]
      linear_combination -(2 * Real.exp u ^ 4 * hs4)
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp0, hp1,
        lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
        h10, ↓reduceIte, mul_zero, hexp2]
      linear_combination -(2 * Real.exp u ^ 4 * hs4)
    · simp only [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def, hp1, lorentzInner_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
        mul_neg, mul_one, hρsq, hexp2]
      linear_combination -(Real.exp u ^ 6 * h1) - Real.exp u ^ 2 * h2 - 2 * Real.exp u ^ 4 * h4

private noncomputable def timelikeEnneperNormalExplicit (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(1 - Real.exp (2 * p 0)) / (1 + Real.exp (2 * p 0)),
    -(2 * Real.exp (p 0) * Real.cosh (p 1)) / (1 + Real.exp (2 * p 0)),
    2 * Real.exp (p 0) * Real.sinh (p 1) / (1 + Real.exp (2 * p 0))]

private lemma surfaceFrameNormal_timelikeEnneper_eq (p : Fin 2 → ℝ) :
    surfaceFrameNormal timelikeEnneper timelikeEnneperRho p =
      timelikeEnneperNormalExplicit p := by
  obtain ⟨hp0, hp1⟩ := coordPartial_timelikeEnneper (p 0) (p 1)
  rw [uvVec_eq] at hp0 hp1
  have h1e : 1 + Real.exp (2 * p 0) ≠ 0 := by positivity
  have hexp2 : Real.exp (2 * p 0) = Real.exp (p 0) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hρsq : timelikeEnneperRho (p 0) ^ 2 = Real.exp (p 0) ^ 2 * (1 + Real.exp (2 * p 0)) ^ 2 := by
    simp only [timelikeEnneperRho_apply, mul_pow]
  have h1 : Real.cosh (3 * p 1) ^ 2 - Real.sinh (3 * p 1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (3 * p 1)
  have h2 : Real.cosh (p 1) ^ 2 - Real.sinh (p 1) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (p 1)
  have hc32 : Real.cosh (3 * p 1) * Real.cosh (2 * p 1) -
      Real.sinh (3 * p 1) * Real.sinh (2 * p 1) = Real.cosh (p 1) := by
    rw [← Real.cosh_sub, show 3 * p 1 - 2 * p 1 = p 1 by ring]
  have hc21 : Real.cosh (2 * p 1) * Real.cosh (p 1) -
      Real.sinh (2 * p 1) * Real.sinh (p 1) = Real.cosh (p 1) := by
    rw [← Real.cosh_sub, show 2 * p 1 - p 1 = p 1 by ring]
  have hs32 : Real.sinh (3 * p 1) * Real.cosh (2 * p 1) -
      Real.cosh (3 * p 1) * Real.sinh (2 * p 1) = Real.sinh (p 1) := by
    rw [← Real.sinh_sub, show 3 * p 1 - 2 * p 1 = p 1 by ring]
  have hs21 : Real.sinh (2 * p 1) * Real.cosh (p 1) -
      Real.cosh (2 * p 1) * Real.sinh (p 1) = Real.sinh (p 1) := by
    rw [← Real.sinh_sub, show 2 * p 1 - p 1 = p 1 by ring]
  have hcross0 : lorentzCross (PseudoEuclidean.coordPartial 0 timelikeEnneper p)
      (PseudoEuclidean.coordPartial 1 timelikeEnneper p) 0 =
      Real.exp (2 * p 0) * (1 - Real.exp (4 * p 0)) := by
    rw [lorentzCross_apply_zero, hp0, hp1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hexp2, show Real.exp (4 * p 0) = Real.exp (p 0) ^ 4 by
      rw [show 4 * p 0 = 2 * p 0 + 2 * p 0 by ring, Real.exp_add, hexp2]; ring]
    linear_combination Real.exp (p 0) ^ 2 * h2 - Real.exp (p 0) ^ 6 * h1
  have hcross1 : lorentzCross (PseudoEuclidean.coordPartial 0 timelikeEnneper p)
      (PseudoEuclidean.coordPartial 1 timelikeEnneper p) 1 =
      -(2 * Real.exp (3 * p 0) * (1 + Real.exp (2 * p 0)) * Real.cosh (p 1)) := by
    rw [lorentzCross_apply_one, hp0, hp1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hexp2, show Real.exp (3 * p 0) = Real.exp (p 0) ^ 3 by
      rw [show 3 * p 0 = p 0 + 2 * p 0 by ring, Real.exp_add, hexp2]; ring]
    linear_combination -(2 * Real.exp (p 0) ^ 5 * hc32) - 2 * Real.exp (p 0) ^ 3 * hc21
  have hcross2 : lorentzCross (PseudoEuclidean.coordPartial 0 timelikeEnneper p)
      (PseudoEuclidean.coordPartial 1 timelikeEnneper p) 2 =
      2 * Real.exp (3 * p 0) * (1 + Real.exp (2 * p 0)) * Real.sinh (p 1) := by
    rw [lorentzCross_apply_two, hp0, hp1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hexp2, show Real.exp (3 * p 0) = Real.exp (p 0) ^ 3 by
      rw [show 3 * p 0 = p 0 + 2 * p 0 by ring, Real.exp_add, hexp2]; ring]
    linear_combination 2 * Real.exp (p 0) ^ 5 * hs32 + 2 * Real.exp (p 0) ^ 3 * hs21
  rw [surfaceFrameNormal_def, lorentzCross_smul_left, lorentzCross_smul_right, smul_smul]
  ext i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · simp only [Pi.smul_apply, smul_eq_mul, hcross0, timelikeEnneperNormalExplicit,
      Matrix.cons_val_zero]
    rw [show (1 / timelikeEnneperRho (p 0) * (1 / timelikeEnneperRho (p 0))) =
      (timelikeEnneperRho (p 0) ^ 2)⁻¹ by ring, hρsq,
      show Real.exp (4 * p 0) = Real.exp (2 * p 0) ^ 2 by
        rw [show 4 * p 0 = 2 * p 0 + 2 * p 0 by ring, Real.exp_add, sq]]
    field_simp [h1e, (Real.exp_pos (p 0)).ne']; rw [hexp2]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hcross1, timelikeEnneperNormalExplicit,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / timelikeEnneperRho (p 0) * (1 / timelikeEnneperRho (p 0))) =
      (timelikeEnneperRho (p 0) ^ 2)⁻¹ by ring, hρsq,
      show Real.exp (3 * p 0) = Real.exp (p 0) * Real.exp (2 * p 0) by
        rw [show 3 * p 0 = p 0 + 2 * p 0 by ring, Real.exp_add]]
    field_simp [h1e, (Real.exp_pos (p 0)).ne']; rw [hexp2]
  · simp only [Pi.smul_apply, smul_eq_mul, hcross2, timelikeEnneperNormalExplicit,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show (1 / timelikeEnneperRho (p 0) * (1 / timelikeEnneperRho (p 0))) =
      (timelikeEnneperRho (p 0) ^ 2)⁻¹ by ring, hρsq,
      show Real.exp (3 * p 0) = Real.exp (p 0) * Real.exp (2 * p 0) by
        rw [show 3 * p 0 = p 0 + 2 * p 0 by ring, Real.exp_add]]
    field_simp [h1e, (Real.exp_pos (p 0)).ne']; rw [hexp2]

/-- Timelike Enneper surface on `ℝ²` has twist `id` and principal curvatures
`± 2 / (e²ᵘ + 1)²`. -/
theorem timelikeEnneper_hasTwistOn :
    HasTwistOn timelikeEnneper (surfaceFrameNormal timelikeEnneper timelikeEnneperRho)
      Set.univ Set.univ timelikeEnneperRho 1 (-1) id
      (fun u ↦ 2 / (Real.exp (2 * u) + 1) ^ 2)
      (fun u ↦ -2 / (Real.exp (2 * u) + 1) ^ 2) := by
  have hρcd : ContDiffOn ℝ 2 timelikeEnneperRho Set.univ :=
    (contDiff_id.exp.mul (contDiff_const.add (contDiff_const.mul contDiff_id).exp)).contDiffOn
  have hrot : IsIntrinsicRotationalOn timelikeEnneper Set.univ Set.univ timelikeEnneperRho 1 (-1) :=
    ⟨isOpenInterval_univ, isOpenInterval_univ, contDiff_timelikeEnneper.contDiffOn, hρcd,
      fun u _ ↦ mul_pos (Real.exp_pos u) (by positivity), by norm_num, by norm_num,
      by rintro ⟨h1, _⟩; norm_num at h1,
      fun p _ ↦ by simpa [uvVec_eq] using firstFundForm_timelikeEnneper (p 0) (p 1)⟩
  have hunit : ∀ p ∈ rectDomain Set.univ Set.univ,
      PseudoEuclidean.IsUnitNormalAt minkowski3Sign timelikeEnneper
        (surfaceFrameNormal timelikeEnneper timelikeEnneperRho) p := fun p hp ↦
    hrot.isUnitNormalAt_surfaceFrameNormal hp
  refine ⟨hrot, hunit, hrot.contDiffOn_surfaceFrameNormal, contDiff_id, fun p hp ↦ ?_⟩
  have hopen := hrot.isOpen_rectDomain
  have hunit_nhds : ∀ᶠ y in nhds p, PseudoEuclidean.IsUnitNormalAt minkowski3Sign timelikeEnneper
      (surfaceFrameNormal timelikeEnneper timelikeEnneperRho) y :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) fun y hy ↦ hunit y hy
  have h1e : 1 + Real.exp (2 * p 0) ≠ 0 := by positivity
  have hN_nhds : surfaceFrameNormal timelikeEnneper timelikeEnneperRho =ᶠ[nhds p]
      timelikeEnneperNormalExplicit :=
    Filter.Eventually.of_forall surfaceFrameNormal_timelikeEnneper_eq
  have hN0_coord : PseudoEuclidean.coordPartial 0
      (surfaceFrameNormal timelikeEnneper timelikeEnneperRho) p =
      ![-(4 * Real.exp (2 * p 0) / (1 + Real.exp (2 * p 0)) ^ 2),
        -(2 * Real.exp (p 0) * (1 - Real.exp (2 * p 0)) * Real.cosh (p 1) /
          (1 + Real.exp (2 * p 0)) ^ 2),
        2 * Real.exp (p 0) * (1 - Real.exp (2 * p 0)) * Real.sinh (p 1) /
          (1 + Real.exp (2 * p 0)) ^ 2] := by
    rw [PseudoEuclidean.coordPartial_congr_of_nhds hN_nhds]
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun i ↦ ?_)
    have he1 := Real.hasDerivAt_exp (p 0)
    have he2 : HasDerivAt (fun t ↦ Real.exp (2 * t)) (Real.exp (2 * p 0) * 2) (p 0) :=
      (((hasDerivAt_id' (p 0)).const_mul 2).congr_deriv (mul_one 2)).exp
    have hnum0 := (hasDerivAt_const (p 0) 1).sub he2
    have hden := (hasDerivAt_const (p 0) 1).add he2
    have hexp2 : Real.exp (2 * p 0) = Real.exp (p 0) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · dsimp
      exact ((hnum0.div hden h1e).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 h1e) (pow_ne_zero 2 h1e)]; ring)
    · dsimp
      exact ((((he1.const_mul 2).mul_const (Real.cosh (p 1))).neg.div hden
        h1e).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
          simp only [Pi.add_apply, Pi.neg_apply]
          rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 h1e) (pow_ne_zero 2 h1e), hexp2]; ring)
    · dsimp
      exact ((((he1.const_mul 2).mul_const (Real.sinh (p 1))).div hden
        h1e).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
          simp only [Pi.add_apply]
          rw [div_eq_div_iff (pow_ne_zero 2 h1e) (pow_ne_zero 2 h1e), hexp2]; ring)
  have hN1_coord : PseudoEuclidean.coordPartial 1
      (surfaceFrameNormal timelikeEnneper timelikeEnneperRho) p =
      ![0, -(2 * Real.exp (p 0) * Real.sinh (p 1) / (1 + Real.exp (2 * p 0))),
        2 * Real.exp (p 0) * Real.cosh (p 1) / (1 + Real.exp (2 * p 0))] := by
    rw [PseudoEuclidean.coordPartial_congr_of_nhds hN_nhds]
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun i ↦ ?_)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact (hasDerivAt_const (p 1) _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp [timelikeEnneperNormalExplicit]
          rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)])
    · dsimp
      exact ((((Real.hasDerivAt_cosh (p 1)).const_mul 2).mul_const (Real.exp (p 0))).neg.div_const
        (1 + Real.exp (2 * p 0))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp [timelikeEnneperNormalExplicit]
            simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            ring) |>.congr_deriv (by ring)
    · dsimp
      exact ((((Real.hasDerivAt_sinh (p 1)).const_mul 2).mul_const (Real.exp (p 0))).div_const
        (1 + Real.exp (2 * p 0))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp [timelikeEnneperNormalExplicit]
            simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            ring) |>.congr_deriv (by ring)
  obtain ⟨hX0, hX1⟩ := coordPartial_timelikeEnneper (p 0) (p 1)
  rw [uvVec_eq] at hX0 hX1
  have hII : PseudoEuclidean.secondFundForm minkowski3Sign timelikeEnneper
      (surfaceFrameNormal timelikeEnneper timelikeEnneperRho) p =
      Matrix.of ![![2 * Real.exp (2 * p 0) * Real.cosh (2 * p 1),
          2 * Real.exp (2 * p 0) * Real.sinh (2 * p 1)],
        ![2 * Real.exp (2 * p 0) * Real.sinh (2 * p 1),
          2 * Real.exp (2 * p 0) * Real.cosh (2 * p 1)]] := by
    have hc31 : Real.cosh (3 * p 1) * Real.cosh (p 1) - Real.sinh (3 * p 1) * Real.sinh (p 1) =
        Real.cosh (2 * p 1) := by
      rw [← Real.cosh_sub, show 3 * p 1 - p 1 = 2 * p 1 by ring]
    have hs31 : Real.sinh (3 * p 1) * Real.cosh (p 1) - Real.cosh (3 * p 1) * Real.sinh (p 1) =
        Real.sinh (2 * p 1) := by
      rw [← Real.sinh_sub, show 3 * p 1 - p 1 = 2 * p 1 by ring]
    have hcosh2 : Real.cosh (2 * p 1) = Real.cosh (p 1) ^ 2 + Real.sinh (p 1) ^ 2 :=
      Real.cosh_two_mul (p 1)
    have hsinh2 : Real.sinh (2 * p 1) = 2 * Real.sinh (p 1) * Real.cosh (p 1) :=
      Real.sinh_two_mul (p 1)
    have hexp2 : Real.exp (2 * p 0) = Real.exp (p 0) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    ext i j
    rw [PseudoEuclidean.secondFundForm_eq_neg_of_isUnitNormalAt_nhds hunit_nhds
      (differentiableAt_coordPartial_update hrot hp j i)
      (differentiableAt_update_of_contDiffOn hopen hrot.contDiffOn_surfaceFrameNormal hp i),
      ← lorentzInner_def]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [hX0, hN0_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((2 * Real.exp (2 * p 0) * Real.cosh (2 * p 1)) *
            (-(4 * Real.exp (2 * p 0) / (1 + Real.exp (2 * p 0)) ^ 2)) +
            (Real.exp (p 0) * (Real.cosh (p 1) - Real.exp (2 * p 0) * Real.cosh (3 * p 1))) *
            (-(2 * Real.exp (p 0) * (1 - Real.exp (2 * p 0)) * Real.cosh (p 1) /
              (1 + Real.exp (2 * p 0)) ^ 2)) -
            (Real.exp (p 0) * (Real.sinh (p 1) + Real.exp (2 * p 0) * Real.sinh (3 * p 1))) *
            (2 * Real.exp (p 0) * (1 - Real.exp (2 * p 0)) * Real.sinh (p 1) /
              (1 + Real.exp (2 * p 0)) ^ 2)) =
          (8 * Real.exp (2 * p 0) ^ 2 * Real.cosh (2 * p 1) +
            2 * Real.exp (p 0) ^ 2 * (1 - Real.exp (2 * p 0)) *
              ((Real.cosh (p 1) ^ 2 + Real.sinh (p 1) ^ 2) -
                Real.exp (2 * p 0) *
                  (Real.cosh (3 * p 1) * Real.cosh (p 1) -
                    Real.sinh (3 * p 1) * Real.sinh (p 1)))) /
            (1 + Real.exp (2 * p 0)) ^ 2 by ring,
          div_eq_iff (pow_ne_zero 2 h1e), hc31, ← hcosh2, hexp2]
        ring
      · rw [hX1, hN0_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((2 * Real.exp (2 * p 0) * Real.sinh (2 * p 1)) *
            (-(4 * Real.exp (2 * p 0) / (1 + Real.exp (2 * p 0)) ^ 2)) +
            (Real.exp (p 0) * (Real.sinh (p 1) - Real.exp (2 * p 0) * Real.sinh (3 * p 1))) *
            (-(2 * Real.exp (p 0) * (1 - Real.exp (2 * p 0)) * Real.cosh (p 1) /
              (1 + Real.exp (2 * p 0)) ^ 2)) -
            (Real.exp (p 0) * (Real.cosh (p 1) + Real.exp (2 * p 0) * Real.cosh (3 * p 1))) *
            (2 * Real.exp (p 0) * (1 - Real.exp (2 * p 0)) * Real.sinh (p 1) /
              (1 + Real.exp (2 * p 0)) ^ 2)) =
          (8 * Real.exp (2 * p 0) ^ 2 * Real.sinh (2 * p 1) +
            2 * Real.exp (p 0) ^ 2 * (1 - Real.exp (2 * p 0)) *
              (2 * Real.sinh (p 1) * Real.cosh (p 1) -
                Real.exp (2 * p 0) *
                  (Real.sinh (3 * p 1) * Real.cosh (p 1) -
                    Real.cosh (3 * p 1) * Real.sinh (p 1)))) /
            (1 + Real.exp (2 * p 0)) ^ 2 by ring,
          div_eq_iff (pow_ne_zero 2 h1e), hs31, ← hsinh2, hexp2]
        ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [hX0, hN1_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((2 * Real.exp (2 * p 0) * Real.cosh (2 * p 1)) * 0 +
            (Real.exp (p 0) * (Real.cosh (p 1) - Real.exp (2 * p 0) * Real.cosh (3 * p 1))) *
            (-(2 * Real.exp (p 0) * Real.sinh (p 1) / (1 + Real.exp (2 * p 0)))) -
            (Real.exp (p 0) * (Real.sinh (p 1) + Real.exp (2 * p 0) * Real.sinh (3 * p 1))) *
            (2 * Real.exp (p 0) * Real.cosh (p 1) / (1 + Real.exp (2 * p 0)))) =
          (2 * Real.exp (p 0) ^ 2 *
            (2 * Real.sinh (p 1) * Real.cosh (p 1) +
              Real.exp (2 * p 0) *
                (Real.sinh (3 * p 1) * Real.cosh (p 1) -
                  Real.cosh (3 * p 1) * Real.sinh (p 1)))) /
            (1 + Real.exp (2 * p 0)) by ring,
          div_eq_iff h1e, hs31, ← hsinh2, hexp2]
        ring
      · rw [hX1, hN1_coord, lorentzInner_apply]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [show -((2 * Real.exp (2 * p 0) * Real.sinh (2 * p 1)) * 0 +
            (Real.exp (p 0) * (Real.sinh (p 1) - Real.exp (2 * p 0) * Real.sinh (3 * p 1))) *
            (-(2 * Real.exp (p 0) * Real.sinh (p 1) / (1 + Real.exp (2 * p 0)))) -
            (Real.exp (p 0) * (Real.cosh (p 1) + Real.exp (2 * p 0) * Real.cosh (3 * p 1))) *
            (2 * Real.exp (p 0) * Real.cosh (p 1) / (1 + Real.exp (2 * p 0)))) =
          (2 * Real.exp (p 0) ^ 2 *
            ((Real.cosh (p 1) ^ 2 + Real.sinh (p 1) ^ 2) +
              Real.exp (2 * p 0) *
                (Real.cosh (3 * p 1) * Real.cosh (p 1) -
                  Real.sinh (3 * p 1) * Real.sinh (p 1)))) /
            (1 + Real.exp (2 * p 0)) by ring,
          div_eq_iff h1e, hc31, ← hcosh2, hexp2]
        ring
  have hS : PseudoEuclidean.shapeOp minkowski3Sign timelikeEnneper
      (surfaceFrameNormal timelikeEnneper timelikeEnneperRho) p =
      hypRotMatrix (-id (p 1)) *
        Matrix.diagonal ![2 / (Real.exp (2 * p 0) + 1) ^ 2,
          -2 / (Real.exp (2 * p 0) + 1) ^ 2] *
        hypRotMatrix (id (p 1)) := by
    refine PseudoEuclidean.shapeOp_eq_of_mul (hrot.isNonDegenerateAt hp) ?_
    rw [hrot.firstFundForm_eq hp, hII, hypRotMatrix_conj_diag]
    have hρsq : timelikeEnneperRho (p 0) ^ 2 =
        Real.exp (2 * p 0) * (Real.exp (2 * p 0) + 1) ^ 2 := by
      simp only [timelikeEnneperRho_apply, mul_pow]; rw [two_mul (p 0), Real.exp_add, sq]; ring
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_one, h01, mul_zero,
          hρsq]
        field_simp [h1e]; rw [Real.cosh_two_mul]; ring
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_one, h01, mul_zero,
          hρsq]
        field_simp [h1e]; ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_neg, mul_one, h10,
          mul_zero, hρsq]
        field_simp [h1e]; ring
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ↓reduceIte, mul_neg, mul_one, h10,
          mul_zero, hρsq]
        field_simp [h1e]; rw [Real.cosh_two_mul]; ring
  split_ifs with h1
  · norm_num at h1
  · exact hS

/-- Zero mean curvature (`H = 0`) of `timelikeEnneper` on `ℝ²`. -/
theorem timelikeEnneper_meanCurv_eq_zero (p : Fin 2 → ℝ) :
    PseudoEuclidean.meanCurv minkowski3Sign timelikeEnneper
      (surfaceFrameNormal timelikeEnneper timelikeEnneperRho) p = 0 := by
  rw [timelikeEnneper_hasTwistOn.meanCurv_eq (by simp)]; ring

end EnneperSurfaces

end Papers.arxiv_2411_19499
