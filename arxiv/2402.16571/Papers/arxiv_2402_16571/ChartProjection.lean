module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dahinden, Liang Jin, "On the causal
   discontinuity of Morse spacetimes", arXiv:2402.16571, https://arxiv.org/abs/2402.16571v1, DOI:
   https://doi.org/10.4310/ATMP.250611221012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16571.Model4D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Affine Plane Projection, Criteria C1 and C2, and Barrier Crossing

Formalizes the homogeneous radial projection `π(x₁, x₂, y) = (x₁ / y, x₂ / y)` onto the `y = 1`
affine plane, the angle criterion `lem:CriterionC1` (ll. 543--550), the `ζ = 2` algebraic
criterion `lem:CriterionC2` (ll. 563--570), positive and negative barrier vectors (`def:barrier`,
ll. 574--582), and the one-way barrier crossing inequalities for projected 3D and 4D Morse
future-timelike vectors of `main.tex` (`arXiv:2402.16571v1`).
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2402_16571

open Lorentzian TauCeti TauCeti.Manifold

private theorem norm_sq_e3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-! ### 3. Projective Reduction to `y = 1`, Criteria C1/C2, Barriers, and Regions -/

section AffinePlane

/-- Homogeneous projection `π(x₁, x₂, y) = (x₁ / y, x₂ / y)` onto the affine plane `y = 1`. -/
def projAffine (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (p 0 / p 2, p 1 / p 2)

theorem projAffine_def (p : EuclideanSpace ℝ (Fin 3)) : projAffine p = (p 0 / p 2, p 1 / p 2) := rfl

/-- Differential `Dπ(p)[w]` of `projAffine` at `p` (`p 2 ≠ 0`). -/
def dProjAffine (p w : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (w 0 / p 2 - p 0 * w 2 / p 2 ^ 2, w 1 / p 2 - p 1 * w 2 / p 2 ^ 2)

theorem dProjAffine_def (p w : EuclideanSpace ℝ (Fin 3)) :
    dProjAffine p w = (w 0 / p 2 - p 0 * w 2 / p 2 ^ 2, w 1 / p 2 - p 1 * w 2 / p 2 ^ 2) := rfl

theorem hasDerivWithinAt_projAffine_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ w s t) (hy : γ t 2 ≠ 0) :
    HasDerivWithinAt (fun r ↦ projAffine (γ r)) (dProjAffine (γ t) w) s t := by
  have hc : ∀ i : Fin 3, HasDerivWithinAt (fun r ↦ γ r i) (w i) s t := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt t hγ
  refine (((hc 0).div (hc 2) hy).prodMk ((hc 1).div (hc 2) hy)).congr_deriv ?_
  ext <;> simp only [dProjAffine] <;> field_simp [hy]

/-- Radial base point `ρ(x₁, x₂) = (x₁, x₂, 1)` on the affine plane `y = 1`. -/
def rhoVec (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x₁, x₂, 1]

theorem rhoVec_def (x₁ x₂ : ℝ) : rhoVec x₁ x₂ = !₂[x₁, x₂, 1] := rfl

/-- Cross product `(v₁, v₂, 0) × (x₁, x₂, 1) = (v₂, -v₁, v₁ x₂ - v₂ x₁)`. -/
def crossRho (x₁ x₂ v₁ v₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[v₂, -v₁, v₁ * x₂ - v₂ * x₁]

theorem crossRho_def (x₁ x₂ v₁ v₂ : ℝ) : crossRho x₁ x₂ v₁ v₂ = !₂[v₂, -v₁, v₁ * x₂ - v₂ * x₁] :=
  rfl

/-- Reduced gradient `∇(ι* f)(x₁, x₂, 1) = (-x₁, -b x₂, 1)` on `y = 1`. -/
def grad3DOne (b x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := grad3D b (rhoVec x₁ x₂)

theorem grad3DOne_def (b x₁ x₂ : ℝ) : grad3DOne b x₁ x₂ = grad3D b (rhoVec x₁ x₂) := rfl

@[simp] theorem projAffine_rhoVec (x₁ x₂ : ℝ) : projAffine (rhoVec x₁ x₂) = (x₁, x₂) := by
  simp [projAffine, rhoVec]

theorem crossRho_inner_grad3DOne (b x₁ x₂ v₁ v₂ : ℝ) :
    inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) = -2 * v₂ * x₁ + (b + 1) * v₁ * x₂ := by
  rw [grad3DOne, real_inner_comm, inner_grad3D]; simp [crossRho, rhoVec]; ring

theorem norm_sq_crossRho (x₁ x₂ v₁ v₂ : ℝ) :
    ‖crossRho x₁ x₂ v₁ v₂‖ ^ 2 = v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2 := by
  rw [norm_sq_e3]; simp [crossRho]; ring

theorem norm_sq_grad3DOne (b x₁ x₂ : ℝ) :
    ‖grad3DOne b x₁ x₂‖ ^ 2 = x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1 := by
  rw [grad3DOne, norm_sq_grad3D]; simp [rhoVec]

theorem grad3DOne_ne_zero (b x₁ x₂ : ℝ) : grad3DOne b x₁ x₂ ≠ 0 := fun h ↦ by
  have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) h
  simp [grad3DOne, grad3D_def, rhoVec] at this

theorem crossRho_ne_zero_iff (x₁ x₂ v₁ v₂ : ℝ) :
    crossRho x₁ x₂ v₁ v₂ ≠ 0 ↔ v₁ ≠ 0 ∨ v₂ ≠ 0 := by
  refine ⟨fun h ↦ by_contra fun h0 ↦ h ?_, fun h hz ↦ ?_⟩
  · push Not at h0; rcases h0 with ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp [crossRho]
  · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hz
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hz
    simp [crossRho] at h0 h1; tauto

/-- `C₁`-timelikeness: there exists a `C^±_ϱ`-timelike preimage in `(v₁, v₂, 0) + ℝ · ρ`. -/
def IsProjTimelike (b ζ x₁ x₂ v₁ v₂ : ℝ) : Prop :=
  ∃ s : ℝ, IsQuotientTimelike b ζ (rhoVec x₁ x₂) (!₂[v₁, v₂, 0] + s • rhoVec x₁ x₂)

/-- `C₁`-lightlikeness: no timelike preimage, and at least one `C^±_ϱ`-lightlike preimage. -/
def IsProjLightlike (b ζ x₁ x₂ v₁ v₂ : ℝ) : Prop :=
  ¬ IsProjTimelike b ζ x₁ x₂ v₁ v₂ ∧
    ∃ s : ℝ, IsQuotientLightlike b ζ (rhoVec x₁ x₂) (!₂[v₁, v₂, 0] + s • rhoVec x₁ x₂)

/-- `C₁`-spacelikeness: every preimage `(v₁, v₂, 0) + s · ρ` is `C^±_ϱ`-spacelike. -/
def IsProjSpacelike (b ζ x₁ x₂ v₁ v₂ : ℝ) : Prop :=
  ∀ s : ℝ, IsQuotientSpacelike b ζ (rhoVec x₁ x₂) (!₂[v₁, v₂, 0] + s • rhoVec x₁ x₂)

private def projDelta (b ζ x₁ x₂ v₁ v₂ : ℝ) : ℝ :=
  (ζ - 1) * ‖grad3DOne b x₁ x₂‖ ^ 2 * ‖crossRho x₁ x₂ v₁ v₂‖ ^ 2 -
    ζ * inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) ^ 2

private def projQuadA2 (b ζ x₁ x₂ : ℝ) : ℝ :=
  (x₁ ^ 2 + x₂ ^ 2 + 1) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) - ζ * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) ^ 2

private def projQuadB1 (b ζ x₁ x₂ v₁ v₂ : ℝ) : ℝ :=
  (v₁ * x₁ + v₂ * x₂) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) -
    ζ * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) * (-v₁ * x₁ - b * v₂ * x₂)

private def projQuadA0 (b ζ x₁ x₂ v₁ v₂ : ℝ) : ℝ :=
  (v₁ ^ 2 + v₂ ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) - ζ * (-v₁ * x₁ - b * v₂ * x₂) ^ 2

private def projQuadForm (b ζ x₁ x₂ v₁ v₂ s : ℝ) : ℝ :=
  ‖grad3D b (rhoVec x₁ x₂)‖ ^ 2 * ‖!₂[v₁, v₂, 0] + s • rhoVec x₁ x₂‖ ^ 2 -
    ζ * inner ℝ (grad3D b (rhoVec x₁ x₂)) (!₂[v₁, v₂, 0] + s • rhoVec x₁ x₂) ^ 2

private theorem proj_quad_identities (b ζ x₁ x₂ v₁ v₂ s : ℝ) :
    projQuadForm b ζ x₁ x₂ v₁ v₂ s =
      projQuadA2 b ζ x₁ x₂ * s ^ 2 + 2 * projQuadB1 b ζ x₁ x₂ v₁ v₂ * s +
        projQuadA0 b ζ x₁ x₂ v₁ v₂ ∧
    projQuadA2 b ζ x₁ x₂ * projQuadForm b ζ x₁ x₂ v₁ v₂ s =
      (projQuadA2 b ζ x₁ x₂ * s + projQuadB1 b ζ x₁ x₂ v₁ v₂) ^ 2 -
        (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) * projDelta b ζ x₁ x₂ v₁ v₂ ∧
    (x₁ ^ 2 + x₂ ^ 2 + 1) * projDelta b ζ x₁ x₂ v₁ v₂ +
        (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * projQuadA2 b ζ x₁ x₂ =
      ζ * ((x₁ ^ 2 + x₂ ^ 2 + 1) * (-v₁ * x₁ - b * v₂ * x₂) -
        (v₁ * x₁ + v₂ * x₂) * (-x₁ ^ 2 - b * x₂ ^ 2 + 1)) ^ 2 ∧
    (x₁ ^ 2 + x₂ ^ 2 + 1) * projQuadB1 b ζ x₁ x₂ v₁ v₂ =
      -ζ * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) * ((x₁ ^ 2 + x₂ ^ 2 + 1) * (-v₁ * x₁ - b * v₂ * x₂) -
        (v₁ * x₁ + v₂ * x₂) * (-x₁ ^ 2 - b * x₂ ^ 2 + 1)) +
      (v₁ * x₁ + v₂ * x₂) * projQuadA2 b ζ x₁ x₂ ∧
    (x₁ ^ 2 + x₂ ^ 2 + 1) ^ 2 * projQuadA0 b ζ x₁ x₂ v₁ v₂ =
      (x₁ ^ 2 + x₂ ^ 2 + 1) * (v₁ ^ 2 + v₂ ^ 2) * projQuadA2 b ζ x₁ x₂ +
      ((x₁ ^ 2 + x₂ ^ 2 + 1) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) - projQuadA2 b ζ x₁ x₂) *
        (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) -
      ζ * ((x₁ ^ 2 + x₂ ^ 2 + 1) * (-v₁ * x₁ - b * v₂ * x₂) -
        (v₁ * x₁ + v₂ * x₂) * (-x₁ ^ 2 - b * x₂ ^ 2 + 1)) *
        ((x₁ ^ 2 + x₂ ^ 2 + 1) * (-v₁ * x₁ - b * v₂ * x₂) +
          (v₁ * x₁ + v₂ * x₂) * (-x₁ ^ 2 - b * x₂ ^ 2 + 1)) := by
  have hQ : projQuadForm b ζ x₁ x₂ v₁ v₂ s =
      projQuadA2 b ζ x₁ x₂ * s ^ 2 + 2 * projQuadB1 b ζ x₁ x₂ v₁ v₂ * s +
        projQuadA0 b ζ x₁ x₂ v₁ v₂ := by
    rw [projQuadForm, norm_sq_grad3D, norm_sq_e3, inner_grad3D]
    simp only [projQuadA2, projQuadB1, projQuadA0, rhoVec, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨hQ, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hQ, projDelta, projQuadA2, projQuadB1, projQuadA0, norm_sq_grad3DOne,
      norm_sq_crossRho, crossRho_inner_grad3DOne] <;> ring

private theorem proj_N_pos {x₁ x₂ v₁ v₂ : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    0 < v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2 := by
  rcases hv with h1 | h2 <;> [nlinarith [sq_pos_of_ne_zero h1]; nlinarith [sq_pos_of_ne_zero h2]]

private theorem isProjTimelike_iff_projDelta_pos {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 0 < ζ)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) : IsProjTimelike b ζ x₁ x₂ v₁ v₂ ↔ 0 < projDelta b ζ x₁ x₂ v₁ v₂ := by
  have hA : 0 < x₁ ^ 2 + x₂ ^ 2 + 1 := by positivity
  have hG : 0 < x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1 := by positivity
  have hN : 0 < v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2 := proj_N_pos hv
  have hid := fun s ↦ proj_quad_identities b ζ x₁ x₂ v₁ v₂ s
  have hiff : IsProjTimelike b ζ x₁ x₂ v₁ v₂ ↔ ∃ s, projQuadForm b ζ x₁ x₂ v₁ v₂ s < 0 :=
    exists_congr fun s ↦ (isQuotientTimelike_iff _ _ _ _).trans sub_lt_zero.symm
  rw [hiff]
  rcases lt_trichotomy (projQuadA2 b ζ x₁ x₂) 0 with ha₂ | ha₂ | ha₂
  · refine ⟨fun _ ↦ by have := (hid 0).2.2.1; nlinarith [sq_nonneg ((x₁ ^ 2 + x₂ ^ 2 + 1) *
        (-v₁ * x₁ - b * v₂ * x₂) - (v₁ * x₁ + v₂ * x₂) * (-x₁ ^ 2 - b * x₂ ^ 2 + 1))], fun _ ↦ ?_⟩
    set s := (2 * |projQuadB1 b ζ x₁ x₂ v₁ v₂| + |projQuadA0 b ζ x₁ x₂ v₁ v₂| + 1) /
      (-projQuadA2 b ζ x₁ x₂) + 1
    have hs1 : 1 ≤ s := le_add_of_nonneg_left (div_nonneg (by positivity) (by linarith))
    have hmul : -projQuadA2 b ζ x₁ x₂ * s ≥
        2 * |projQuadB1 b ζ x₁ x₂ v₁ v₂| + |projQuadA0 b ζ x₁ x₂ v₁ v₂| + 1 := by
      dsimp [s]; rw [mul_add, mul_div_cancel₀ _ (by linarith)]; linarith
    refine ⟨s, ?_⟩; rw [(hid s).1]
    nlinarith [hs1, neg_le_abs (projQuadB1 b ζ x₁ x₂ v₁ v₂),
      le_abs_self (projQuadB1 b ζ x₁ x₂ v₁ v₂),
      le_abs_self (projQuadA0 b ζ x₁ x₂ v₁ v₂),
      le_mul_of_one_le_right (abs_nonneg (projQuadA0 b ζ x₁ x₂ v₁ v₂)) hs1,
      mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ s)]
  · have hC0 : -x₁ ^ 2 - b * x₂ ^ 2 + 1 ≠ 0 := fun hc ↦ by
      have h0 := ha₂; dsimp [projQuadA2] at h0; rw [hc] at h0; nlinarith [mul_pos hA hG]
    have hlin := (hid 0).2.2.2.1; rw [ha₂, mul_zero, add_zero] at hlin
    have hsq := (hid 0).2.2.1; rw [ha₂, mul_zero, add_zero] at hsq
    have hAD_iff : projQuadB1 b ζ x₁ x₂ v₁ v₂ ≠ 0 ↔
        (x₁ ^ 2 + x₂ ^ 2 + 1) * (-v₁ * x₁ - b * v₂ * x₂) -
          (v₁ * x₁ + v₂ * x₂) * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) ≠ 0 := by
      rw [ne_eq, ne_eq, not_iff_not, ← (mul_right_injective₀ hA.ne').eq_iff, mul_zero, hlin]
      simp [hζ.ne', hC0]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hΔ ↦ ?_⟩
    · rw [(hid s).1, ha₂, zero_mul, zero_add] at hs
      have hb1 : projQuadB1 b ζ x₁ x₂ v₁ v₂ ≠ 0 := fun h0 ↦ by
        have hAD := hAD_iff.not_left.mp (not_not.mpr h0)
        have ha0 := (hid 0).2.2.2.2
        simp only [ha₂, hAD, mul_zero, zero_mul, zero_add, sub_zero] at ha0
        rw [h0, mul_zero, zero_mul, zero_add] at hs; nlinarith [mul_pos (mul_pos hA hG) hN]
      exact (mul_pos_iff_of_pos_left hA).1 (hsq ▸ mul_pos hζ (sq_pos_of_ne_zero (hAD_iff.mp hb1)))
    · have hb1 : projQuadB1 b ζ x₁ x₂ v₁ v₂ ≠ 0 := hAD_iff.mpr fun h0 ↦ by
        simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hsq
        nlinarith [mul_pos hA hΔ]
      refine ⟨(-projQuadA0 b ζ x₁ x₂ v₁ v₂ - 1) / (2 * projQuadB1 b ζ x₁ x₂ v₁ v₂), ?_⟩
      rw [(hid _).1, ha₂, zero_mul, zero_add]
      have : 2 * projQuadB1 b ζ x₁ x₂ v₁ v₂ *
          ((-projQuadA0 b ζ x₁ x₂ v₁ v₂ - 1) / (2 * projQuadB1 b ζ x₁ x₂ v₁ v₂)) =
          -projQuadA0 b ζ x₁ x₂ v₁ v₂ - 1 := by field_simp [hb1]
      linarith
  · exact ⟨fun ⟨s, hs⟩ ↦ (mul_pos_iff_of_pos_left hG).1 (by
        have := mul_neg_of_pos_of_neg ha₂ hs; rw [(hid s).2.1] at this
        nlinarith [sq_nonneg (projQuadA2 b ζ x₁ x₂ * s + projQuadB1 b ζ x₁ x₂ v₁ v₂)]),
      fun hΔ ↦ ⟨-projQuadB1 b ζ x₁ x₂ v₁ v₂ / projQuadA2 b ζ x₁ x₂, by
        rw [← mul_lt_mul_iff_right₀ ha₂, mul_zero, (hid _).2.1,
          show projQuadA2 b ζ x₁ x₂ * (-projQuadB1 b ζ x₁ x₂ v₁ v₂ / projQuadA2 b ζ x₁ x₂) +
            projQuadB1 b ζ x₁ x₂ v₁ v₂ = 0 by field_simp [ha₂.ne']; ring, sq, zero_mul, zero_sub]
        exact neg_lt_zero.mpr (mul_pos hG hΔ)⟩⟩

private theorem isProjSpacelike_of_projDelta_neg {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 0 < ζ)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) (hΔ : projDelta b ζ x₁ x₂ v₁ v₂ < 0) :
    IsProjSpacelike b ζ x₁ x₂ v₁ v₂ := by
  intro s; rw [isQuotientSpacelike_iff, ← sub_pos]
  change 0 < projQuadForm b ζ x₁ x₂ v₁ v₂ s
  have hA : 0 < x₁ ^ 2 + x₂ ^ 2 + 1 := by positivity
  have hG : 0 < x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1 := by positivity
  have hN : 0 < v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2 := proj_N_pos hv
  have hid := proj_quad_identities b ζ x₁ x₂ v₁ v₂ s
  have ha₂ : 0 < projQuadA2 b ζ x₁ x₂ := by
    nlinarith [hid.2.2.1, mul_pos hA (neg_pos.mpr hΔ),
      sq_nonneg ((x₁ ^ 2 + x₂ ^ 2 + 1) * (-v₁ * x₁ - b * v₂ * x₂) -
        (v₁ * x₁ + v₂ * x₂) * (-x₁ ^ 2 - b * x₂ ^ 2 + 1))]
  have hmul : 0 < projQuadA2 b ζ x₁ x₂ * projQuadForm b ζ x₁ x₂ v₁ v₂ s := by
    rw [hid.2.1]; nlinarith [sq_nonneg (projQuadA2 b ζ x₁ x₂ * s + projQuadB1 b ζ x₁ x₂ v₁ v₂),
      mul_neg_of_pos_of_neg hG hΔ]
  exact pos_of_mul_pos_right hmul ha₂.le

private theorem isProj_rels_of_spacelike {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 0 < ζ)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) (hρ : IsQuotientSpacelike b ζ (rhoVec x₁ x₂) (rhoVec x₁ x₂)) :
    (IsProjLightlike b ζ x₁ x₂ v₁ v₂ ↔ projDelta b ζ x₁ x₂ v₁ v₂ = 0) ∧
      (IsProjSpacelike b ζ x₁ x₂ v₁ v₂ ↔ projDelta b ζ x₁ x₂ v₁ v₂ < 0) := by
  have ha₂ : 0 < projQuadA2 b ζ x₁ x₂ := by
    rw [isQuotientSpacelike_iff, norm_sq_grad3D, norm_sq_e3, inner_grad3D, ← sub_pos] at hρ
    simp only [rhoVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hρ
    dsimp [projQuadA2]; linarith
  have hG : 0 < x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1 := by positivity
  have hlight : IsProjLightlike b ζ x₁ x₂ v₁ v₂ ↔ projDelta b ζ x₁ x₂ v₁ v₂ = 0 := by
    rw [IsProjLightlike, isProjTimelike_iff_projDelta_pos hζ hv]
    constructor
    · rintro ⟨hnot, s, _, _, heq⟩
      have hfac := (proj_quad_identities b ζ x₁ x₂ v₁ v₂ s).2.1
      change projQuadA2 b ζ x₁ x₂ * projQuadForm b ζ x₁ x₂ v₁ v₂ s = _ at hfac
      have hq0 : projQuadForm b ζ x₁ x₂ v₁ v₂ s = 0 := sub_eq_zero.2 heq
      rw [hq0, mul_zero, eq_comm, sub_eq_zero] at hfac
      exact le_antisymm (not_lt.1 hnot) (nonneg_of_mul_nonneg_right (by rw [← hfac]; positivity) hG)
    · intro h0; refine ⟨by linarith, ?_⟩
      set s := -projQuadB1 b ζ x₁ x₂ v₁ v₂ / projQuadA2 b ζ x₁ x₂
      have hne : !₂[v₁, v₂, 0] + s • rhoVec x₁ x₂ ≠ 0 := fun hz ↦ by
        have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hz
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, rhoVec,
          Fin.isValue, Matrix.cons_val, zero_add, mul_one] at h2
        rw [h2, zero_smul, add_zero] at hz
        have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hz
        have h1' := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hz
        simp only [PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0' h1'
        rcases hv with h1 | h2 <;> contradiction
      refine ⟨s, hne, grad3DOne_ne_zero b x₁ x₂, ?_⟩
      have hfac := (proj_quad_identities b ζ x₁ x₂ v₁ v₂ s).2.1
      have hlin0 : projQuadA2 b ζ x₁ x₂ * s + projQuadB1 b ζ x₁ x₂ v₁ v₂ = 0 := by
        dsimp [s]; field_simp [ha₂.ne']; ring
      rw [h0, mul_zero, sub_zero, hlin0] at hfac
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hfac
      exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left ha₂.ne')
  refine ⟨hlight, ⟨fun hs ↦ ?_, isProjSpacelike_of_projDelta_neg hζ hv⟩⟩
  by_contra hge; rw [not_lt] at hge
  rcases eq_or_lt_of_le hge with h0 | hpos
  · obtain ⟨_, s, _, _, heq⟩ := hlight.2 h0.symm
    have hlt := hs s; rw [isQuotientSpacelike_iff, heq] at hlt; exact lt_irrefl _ hlt
  · obtain ⟨s, hs'⟩ := (isProjTimelike_iff_projDelta_pos hζ hv).2 hpos
    have hlt := hs s
    rw [isQuotientSpacelike_iff] at hlt; rw [isQuotientTimelike_iff] at hs'; linarith

private theorem projDelta_angle_rels {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 1 < ζ) (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    let α := InnerProductGeometry.angle (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂)
    let θ := Real.arccos (Real.sqrt ζ)⁻¹
    (0 < projDelta b ζ x₁ x₂ v₁ v₂ ↔ α ∈ Ioo (Real.pi / 2 - θ) (Real.pi / 2 + θ)) ∧
    (projDelta b ζ x₁ x₂ v₁ v₂ = 0 ↔ α = Real.pi / 2 - θ ∨ α = Real.pi / 2 + θ) ∧
    (projDelta b ζ x₁ x₂ v₁ v₂ < 0 ↔
      α ∈ Ico 0 (Real.pi / 2 - θ) ∪ Ioc (Real.pi / 2 + θ) Real.pi) := by
  set n := crossRho x₁ x₂ v₁ v₂; set g := grad3DOne b x₁ x₂
  set α := InnerProductGeometry.angle n g; set θ := Real.arccos (Real.sqrt ζ)⁻¹
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr ((crossRho_ne_zero_iff x₁ x₂ v₁ v₂).2 hv)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (grad3DOne_ne_zero b x₁ x₂)
  have hsqrt_gt : 1 < Real.sqrt ζ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hζ
  have hinv_pos : 0 < (Real.sqrt ζ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hsqrt_gt)
  have hinv_lt : (Real.sqrt ζ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hinv_lt
  have hθ2 : θ < Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) hinv_pos hinv_lt.le
  have hs_pos : 0 < Real.sin θ := by
    rw [Real.sin_arccos, Real.sqrt_pos]; nlinarith [sq_pos_of_pos hinv_pos]
  have hs_sq : Real.sin θ ^ 2 = (ζ - 1) / ζ := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith [sq_pos_of_pos hinv_pos]), inv_pow,
      Real.sq_sqrt (by linarith)]; field_simp [(by linarith : ζ ≠ 0)]
  have hcos_hi : Real.cos (Real.pi / 2 - θ) = Real.sin θ := Real.cos_pi_div_two_sub θ
  have hcos_lo : Real.cos (Real.pi / 2 + θ) = -Real.sin θ := by
    rw [add_comm, Real.cos_add_pi_div_two]
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg _ _
  have hαπ : α ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hmem_hi : Real.pi / 2 - θ ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hmem_lo : Real.pi / 2 + θ ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hmem_α : α ∈ Icc 0 Real.pi := ⟨hα0, hαπ⟩
  have hΔ_eq : projDelta b ζ x₁ x₂ v₁ v₂ =
      ζ * ‖g‖ ^ 2 * ‖n‖ ^ 2 * (Real.sin θ ^ 2 - Real.cos α ^ 2) := by
    dsimp [projDelta]; rw [(InnerProductGeometry.cos_angle_mul_norm_mul_norm n g).symm, hs_sq]
    field_simp [(by linarith : ζ ≠ 0)]; ring
  have hfac_pos : 0 < ζ * ‖g‖ ^ 2 * ‖n‖ ^ 2 :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos hg_pos)) (sq_pos_of_pos hn_pos)
  have hlt_hi : Real.pi / 2 - θ < α ↔ Real.cos α < Real.sin θ :=
    (hcos_hi ▸ Real.strictAntiOn_cos.lt_iff_gt hmem_α hmem_hi).symm
  have hlt_lo : α < Real.pi / 2 + θ ↔ -Real.sin θ < Real.cos α :=
    (hcos_lo ▸ Real.strictAntiOn_cos.lt_iff_gt hmem_lo hmem_α).symm
  have hgt_hi : α < Real.pi / 2 - θ ↔ Real.sin θ < Real.cos α :=
    (hcos_hi ▸ Real.strictAntiOn_cos.lt_iff_gt hmem_hi hmem_α).symm
  have hgt_lo : Real.pi / 2 + θ < α ↔ Real.cos α < -Real.sin θ :=
    (hcos_lo ▸ Real.strictAntiOn_cos.lt_iff_gt hmem_α hmem_lo).symm
  have heq_hi : α = Real.pi / 2 - θ ↔ Real.cos α = Real.sin θ :=
    hcos_hi ▸ (Real.strictAntiOn_cos.injOn.eq_iff hmem_α hmem_hi).symm
  have heq_lo : α = Real.pi / 2 + θ ↔ Real.cos α = -Real.sin θ :=
    hcos_lo ▸ (Real.strictAntiOn_cos.injOn.eq_iff hmem_α hmem_lo).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hΔ_eq, mul_pos_iff_of_pos_left hfac_pos, sub_pos, sq_lt_sq, abs_of_pos hs_pos,
      abs_lt, mem_Ioo, hlt_hi, hlt_lo, and_comm]
  · rw [hΔ_eq, mul_eq_zero, or_iff_right hfac_pos.ne', sub_eq_zero, eq_comm,
      sq_eq_sq_iff_eq_or_eq_neg, heq_hi, heq_lo]
  · rw [hΔ_eq]
    have hneg : ζ * ‖g‖ ^ 2 * ‖n‖ ^ 2 * (Real.sin θ ^ 2 - Real.cos α ^ 2) < 0 ↔
        Real.sin θ ^ 2 - Real.cos α ^ 2 < 0 :=
      ⟨fun h ↦ neg_of_mul_neg_right h hfac_pos.le, fun h ↦ mul_neg_of_pos_of_neg hfac_pos h⟩
    rw [hneg, sub_neg, sq_lt_sq, abs_of_pos hs_pos, lt_abs, lt_neg, mem_union, mem_Ico, mem_Ioc,
      hgt_hi, hgt_lo]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨hα0, h1⟩) (fun h2 ↦ Or.inr ⟨by linarith, hαπ⟩),
      fun h ↦ h.elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.1)⟩

/-- `lem:CriterionC1` (timelike case). -/
theorem criterionC1_timelike_iff {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 1 < ζ) (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    IsProjTimelike b ζ x₁ x₂ v₁ v₂ ↔
      InnerProductGeometry.angle (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) ∈
        Ioo (Real.pi / 2 - Real.arccos (Real.sqrt ζ)⁻¹)
          (Real.pi / 2 + Real.arccos (Real.sqrt ζ)⁻¹) :=
  (isProjTimelike_iff_projDelta_pos (by linarith) hv).trans (projDelta_angle_rels hζ hv).1

/-- `lem:CriterionC1` (non-timelike case). -/
theorem criterionC1_nonTimelike_iff {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 1 < ζ) (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    ¬ IsProjTimelike b ζ x₁ x₂ v₁ v₂ ↔
      InnerProductGeometry.angle (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) ∈
        Icc 0 (Real.pi / 2 - Real.arccos (Real.sqrt ζ)⁻¹) ∪
          Icc (Real.pi / 2 + Real.arccos (Real.sqrt ζ)⁻¹) Real.pi := by
  rw [criterionC1_timelike_iff hζ hv]
  have h0 := InnerProductGeometry.angle_nonneg (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂)
  have hπ := InnerProductGeometry.angle_le_pi (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂)
  simp only [mem_Ioo, mem_union, mem_Icc, not_and_or, not_lt]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h0, h1⟩) (fun h2 ↦ Or.inr ⟨h2, hπ⟩),
    fun h ↦ h.elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.1)⟩

/-- `lem:CriterionC1` (spacelike sufficiency from angle outside `[π/2 - θ, π/2 + θ]`). -/
theorem criterionC1_spacelike_of_angle {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 1 < ζ) (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (ha : InnerProductGeometry.angle (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) ∈
      Ico 0 (Real.pi / 2 - Real.arccos (Real.sqrt ζ)⁻¹) ∪
        Ioc (Real.pi / 2 + Real.arccos (Real.sqrt ζ)⁻¹) Real.pi) :
    IsProjSpacelike b ζ x₁ x₂ v₁ v₂ :=
  isProjSpacelike_of_projDelta_neg (by linarith) hv ((projDelta_angle_rels hζ hv).2.2.2 ha)

/-- `lem:CriterionC1` (lightlike equivalence on `Ccal`, requiring `ρ` spacelike; corrects
`main.tex:543--570, 587--592`, where `Ccal` is omitted and lightlike `ρ` gives a false claim). -/
theorem criterionC1_lightlike_iff_of_spacelike {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 1 < ζ)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) (hρ : IsQuotientSpacelike b ζ (rhoVec x₁ x₂) (rhoVec x₁ x₂)) :
    IsProjLightlike b ζ x₁ x₂ v₁ v₂ ↔
      InnerProductGeometry.angle (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) =
          Real.pi / 2 - Real.arccos (Real.sqrt ζ)⁻¹ ∨
        InnerProductGeometry.angle (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) =
          Real.pi / 2 + Real.arccos (Real.sqrt ζ)⁻¹ :=
  (isProj_rels_of_spacelike (by linarith) hv hρ).1.trans (projDelta_angle_rels hζ hv).2.1

/-- `lem:CriterionC1` (spacelike equivalence on `Ccal`, requiring `ρ` spacelike; corrects
`main.tex:543--570, 587--592`, where `Ccal` is omitted and `main.tex:591` denies spacelike
vectors). -/
theorem criterionC1_spacelike_iff_of_spacelike {b ζ x₁ x₂ v₁ v₂ : ℝ} (hζ : 1 < ζ)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) (hρ : IsQuotientSpacelike b ζ (rhoVec x₁ x₂) (rhoVec x₁ x₂)) :
    IsProjSpacelike b ζ x₁ x₂ v₁ v₂ ↔
      InnerProductGeometry.angle (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) ∈
        Ico 0 (Real.pi / 2 - Real.arccos (Real.sqrt ζ)⁻¹) ∪
          Ioc (Real.pi / 2 + Real.arccos (Real.sqrt ζ)⁻¹) Real.pi :=
  (isProj_rels_of_spacelike (by linarith) hv hρ).2.trans (projDelta_angle_rels hζ hv).2.2

private theorem projDelta_zeta_two (b x₁ x₂ v₁ v₂ : ℝ) :
    projDelta b 2 x₁ x₂ v₁ v₂ =
      (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) -
        2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2 := by
  simp only [projDelta, norm_sq_grad3DOne, norm_sq_crossRho, crossRho_inner_grad3DOne]; ring

/-- `lem:CriterionC2` (timelike case, `ζ = 2`). -/
theorem criterionC2_timelike_iff {b x₁ x₂ v₁ v₂ : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    IsProjTimelike b 2 x₁ x₂ v₁ v₂ ↔
      2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2 <
        (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) := by
  rw [isProjTimelike_iff_projDelta_pos zero_lt_two hv, projDelta_zeta_two, sub_pos]

/-- `lem:CriterionC2` (non-timelike case, `ζ = 2`). -/
theorem criterionC2_nonTimelike_iff {b x₁ x₂ v₁ v₂ : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    ¬ IsProjTimelike b 2 x₁ x₂ v₁ v₂ ↔
      (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) ≤
        2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2 := by
  rw [criterionC2_timelike_iff hv, not_lt]

/-- `lem:CriterionC2` (spacelike sufficiency, `ζ = 2`). -/
theorem criterionC2_spacelike_of_gt {b x₁ x₂ v₁ v₂ : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (h : (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) <
      2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2) : IsProjSpacelike b 2 x₁ x₂ v₁ v₂ :=
  isProjSpacelike_of_projDelta_neg zero_lt_two hv (by rw [projDelta_zeta_two]; linarith)

/-- `lem:CriterionC2` (lightlike equivalence on `Ccal`, `ζ = 2`, requiring `ρ` spacelike;
corrects `main.tex:543--570, 587--592`, where the `Ccal` domain condition is omitted). -/
theorem criterionC2_lightlike_iff_of_spacelike {b x₁ x₂ v₁ v₂ : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (hρ : IsQuotientSpacelike b 2 (rhoVec x₁ x₂) (rhoVec x₁ x₂)) :
    IsProjLightlike b 2 x₁ x₂ v₁ v₂ ↔
      2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2 =
        (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) := by
  rw [(isProj_rels_of_spacelike zero_lt_two hv hρ).1, projDelta_zeta_two, sub_eq_zero, eq_comm]

/-- `lem:CriterionC2` (spacelike equivalence on `Ccal`, `ζ = 2`, requiring `ρ` spacelike;
corrects `main.tex:543--570, 587--592`, where the `Ccal` domain condition is omitted). -/
theorem criterionC2_spacelike_iff_of_spacelike {b x₁ x₂ v₁ v₂ : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (hρ : IsQuotientSpacelike b 2 (rhoVec x₁ x₂) (rhoVec x₁ x₂)) :
    IsProjSpacelike b 2 x₁ x₂ v₁ v₂ ↔
      (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) <
        2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2 := by
  rw [(isProj_rels_of_spacelike zero_lt_two hv hρ).2, projDelta_zeta_two, sub_neg]

/-- Refutes the `Ccal`-free lightlike claims of `lem:CriterionC1` (`main.tex:543--550`),
`lem:CriterionC2` (`main.tex:563--570`), and the `ρ`-lightlike dichotomy (`main.tex:587--592`):
at each `x₁`-axis boundary apex `(x₁, 0) ∈ ∂Ω` (`x₁ = ±(√2 ± 1)`), `ρ` is lightlike and the
vertical vector `v = (0, 1)` satisfies the literal `lem:CriterionC1` lightlike angle and
`lem:CriterionC2` lightlike equation, yet `v` is `C₁`-spacelike (every preimage is strictly
`C^±_ϱ`-spacelike) and not `C₁`-lightlike. -/
theorem erratum_criterionC1_C2_lightlike_false (b : ℝ) {x₁ : ℝ}
    (hx : x₁ = Real.sqrt 2 + 1 ∨ x₁ = -(Real.sqrt 2 + 1) ∨
      x₁ = Real.sqrt 2 - 1 ∨ x₁ = -(Real.sqrt 2 - 1)) :
    IsQuotientLightlike b 2 (rhoVec x₁ 0) (rhoVec x₁ 0) ∧
      (InnerProductGeometry.angle (crossRho x₁ 0 0 1) (grad3DOne b x₁ 0) =
          Real.pi / 2 - Real.arccos (Real.sqrt 2)⁻¹ ∨
        InnerProductGeometry.angle (crossRho x₁ 0 0 1) (grad3DOne b x₁ 0) =
          Real.pi / 2 + Real.arccos (Real.sqrt 2)⁻¹) ∧
      2 * (-2 * (1 : ℝ) * x₁ + (b + 1) * 0 * 0) ^ 2 =
        (0 ^ 2 + 1 ^ 2 + (0 * 0 - 1 * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * 0 ^ 2 + 1) ∧
      IsProjSpacelike b 2 x₁ 0 0 1 ∧ ¬ IsProjLightlike b 2 x₁ 0 0 1 := by
  have hx4 : x₁ ^ 4 - 6 * x₁ ^ 2 + 1 = 0 := by
    have hsq := Real.sq_sqrt zero_le_two
    rcases hx with rfl | rfl | rfl | rfl
    · linear_combination (Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 2) * hsq
    · linear_combination (Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 2) * hsq
    · linear_combination (Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 2) * hsq
    · linear_combination (Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 2) * hsq
  have hrho : IsQuotientLightlike b 2 (rhoVec x₁ 0) (rhoVec x₁ 0) := by
    refine ⟨fun h0 ↦ ?_, grad3DOne_ne_zero b x₁ 0, ?_⟩
    · have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) h0
      simp [rhoVec] at h2
    · rw [norm_sq_grad3D, norm_sq_e3, inner_grad3D]
      simp only [rhoVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -hx4
  have hΔ : projDelta b 2 x₁ 0 0 1 = 0 := by
    rw [projDelta_zeta_two]; linear_combination hx4
  have hang := (projDelta_angle_rels one_lt_two (Or.inr one_ne_zero)).2.1.mp hΔ
  have hc2 : 2 * (-2 * (1 : ℝ) * x₁ + (b + 1) * 0 * 0) ^ 2 =
      (0 ^ 2 + 1 ^ 2 + (0 * 0 - 1 * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * 0 ^ 2 + 1) := by
    linear_combination -hx4
  have hsp : IsProjSpacelike b 2 x₁ 0 0 1 := by
    intro s; rw [isQuotientSpacelike_iff, ← sub_pos]
    change 0 < projQuadForm b 2 x₁ 0 0 1 s
    rw [(proj_quad_identities b 2 x₁ 0 0 1 s).1]
    have ha2 : projQuadA2 b 2 x₁ 0 = 0 := by dsimp [projQuadA2]; linear_combination -hx4
    have hb1 : projQuadB1 b 2 x₁ 0 0 1 = 0 := by dsimp [projQuadB1]; ring
    have ha0 : projQuadA0 b 2 x₁ 0 0 1 = x₁ ^ 2 + 1 := by dsimp [projQuadA0]; ring
    rw [ha2, hb1, ha0, zero_mul, mul_zero, zero_mul, zero_add, zero_add]
    positivity
  have hnlight : ¬ IsProjLightlike b 2 x₁ 0 0 1 := by
    rintro ⟨_, s, _, _, heq⟩
    have hlt := hsp s
    rw [isQuotientSpacelike_iff] at hlt
    linarith
  exact ⟨hrho, hang, hc2, hsp, hnlight⟩

/-- Positive barrier vector (`def:barrier`, `ζ = 2`): nonzero, non-timelike, `⟨v × ρ, ∇f⟩ < 0`. -/
def IsPosBarrierVec (b x₁ x₂ v₁ v₂ : ℝ) : Prop :=
  (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) < 0 ∧
    ¬ IsProjTimelike b 2 x₁ x₂ v₁ v₂

/-- Negative barrier vector (`def:barrier`, `ζ = 2`): nonzero, non-timelike, `⟨v × ρ, ∇f⟩ > 0`. -/
def IsNegBarrierVec (b x₁ x₂ v₁ v₂ : ℝ) : Prop :=
  (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ 0 < inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) ∧
    ¬ IsProjTimelike b 2 x₁ x₂ v₁ v₂

theorem isPosBarrierVec_iff (b x₁ x₂ v₁ v₂ : ℝ) :
    IsPosBarrierVec b x₁ x₂ v₁ v₂ ↔ -2 * v₂ * x₁ + (b + 1) * v₁ * x₂ < 0 ∧
      (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) ≤
        2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2 := by
  refine ⟨fun ⟨hv, hi, hn⟩ ↦ ⟨crossRho_inner_grad3DOne b x₁ x₂ v₁ v₂ ▸ hi,
      (criterionC2_nonTimelike_iff hv).1 hn⟩, fun ⟨hi, hle⟩ ↦ ?_⟩
  have hv : v₁ ≠ 0 ∨ v₂ ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hi
  exact ⟨hv, crossRho_inner_grad3DOne b x₁ x₂ v₁ v₂ ▸ hi, (criterionC2_nonTimelike_iff hv).2 hle⟩

theorem isNegBarrierVec_iff (b x₁ x₂ v₁ v₂ : ℝ) :
    IsNegBarrierVec b x₁ x₂ v₁ v₂ ↔ 0 < -2 * v₂ * x₁ + (b + 1) * v₁ * x₂ ∧
      (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) ≤
        2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2 := by
  refine ⟨fun ⟨hv, hi, hn⟩ ↦ ⟨crossRho_inner_grad3DOne b x₁ x₂ v₁ v₂ ▸ hi,
      (criterionC2_nonTimelike_iff hv).1 hn⟩, fun ⟨hi, hle⟩ ↦ ?_⟩
  have hv : v₁ ≠ 0 ∨ v₂ ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hi
  exact ⟨hv, crossRho_inner_grad3DOne b x₁ x₂ v₁ v₂ ▸ hi, (criterionC2_nonTimelike_iff hv).2 hle⟩

theorem isPosBarrierVec_neg_iff (b x₁ x₂ v₁ v₂ : ℝ) :
    IsPosBarrierVec b x₁ x₂ (-v₁) (-v₂) ↔ IsNegBarrierVec b x₁ x₂ v₁ v₂ := by
  rw [isPosBarrierVec_iff, isNegBarrierVec_iff]
  have h1 : -2 * (-v₂) * x₁ + (b + 1) * (-v₁) * x₂ = -(-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) := by ring
  have h2 : (-v₁) ^ 2 + (-v₂) ^ 2 + (-v₁ * x₂ - -v₂ * x₁) ^ 2 =
      v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2 := by ring
  rw [h1, h2, neg_lt_zero, neg_sq]

private theorem lagrange_perp_norm_sq (g u : EuclideanSpace ℝ (Fin 3)) :
    ‖‖g‖ ^ 2 • u - inner ℝ u g • g‖ ^ 2 =
      ‖g‖ ^ 2 * (‖g‖ ^ 2 * ‖u‖ ^ 2 - inner ℝ u g ^ 2) := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

private theorem abs_sub_lt_of_barrier {b x₁ x₂ v₁ v₂ : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (hnt : (v₁ ^ 2 + v₂ ^ 2 + (v₁ * x₂ - v₂ * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) ≤
      2 * (-2 * v₂ * x₁ + (b + 1) * v₁ * x₂) ^ 2)
    (hw : IsQuotientFutureTimelike b 2 (rhoVec x₁ x₂) w) :
    |‖grad3DOne b x₁ x₂‖ ^ 2 * inner ℝ (crossRho x₁ x₂ v₁ v₂) w -
        inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) * inner ℝ (grad3DOne b x₁ x₂) w| <
      |inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂)| * inner ℝ (grad3DOne b x₁ x₂) w := by
  set n := crossRho x₁ x₂ v₁ v₂; set g := grad3DOne b x₁ x₂
  have hG : 0 < ‖g‖ ^ 2 := by dsimp [g]; rw [norm_sq_grad3DOne]; positivity
  have hn_pos : 0 < ‖n‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 ((crossRho_ne_zero_iff x₁ x₂ v₁ v₂).2 hv))
  rcases hw with ⟨hw_tim, hw_pos⟩
  change ‖g‖ ^ 2 * ‖w‖ ^ 2 < 2 * inner ℝ g w ^ 2 at hw_tim
  change 0 < inner ℝ g w at hw_pos
  have hGN : ‖g‖ ^ 2 * ‖n‖ ^ 2 ≤ 2 * inner ℝ n g ^ 2 := by
    dsimp [g, n]; rw [norm_sq_crossRho, norm_sq_grad3DOne, crossRho_inner_grad3DOne]; linarith
  have hGng : 0 < ‖g‖ ^ 2 * inner ℝ n g ^ 2 := by nlinarith [mul_pos hG hn_pos]
  have hn_norm : ‖‖g‖ ^ 2 • n - inner ℝ n g • g‖ ^ 2 ≤ ‖g‖ ^ 2 * inner ℝ n g ^ 2 := by
    rw [lagrange_perp_norm_sq]; nlinarith [hG.le]
  have hw_norm : ‖‖g‖ ^ 2 • w - inner ℝ g w • g‖ ^ 2 < ‖g‖ ^ 2 * inner ℝ g w ^ 2 := by
    rw [real_inner_comm w g, lagrange_perp_norm_sq, real_inner_comm g w]; nlinarith [hG]
  have hinner_eq : inner ℝ (‖g‖ ^ 2 • n - inner ℝ n g • g) (‖g‖ ^ 2 • w - inner ℝ g w • g) =
      ‖g‖ ^ 2 * (‖g‖ ^ 2 * inner ℝ n w - inner ℝ n g * inner ℝ g w) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hcs : (‖g‖ ^ 2 * (‖g‖ ^ 2 * inner ℝ n w - inner ℝ n g * inner ℝ g w)) ^ 2 ≤
      ‖‖g‖ ^ 2 • n - inner ℝ n g • g‖ ^ 2 * ‖‖g‖ ^ 2 • w - inner ℝ g w • g‖ ^ 2 := by
    rw [← hinner_eq, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hstrict : (‖g‖ ^ 2 * (‖g‖ ^ 2 * inner ℝ n w - inner ℝ n g * inner ℝ g w)) ^ 2 <
      (‖g‖ ^ 2 * (|inner ℝ n g| * inner ℝ g w)) ^ 2 := by
    refine lt_of_le_of_lt hcs ?_
    rw [show (‖g‖ ^ 2 * (|inner ℝ n g| * inner ℝ g w)) ^ 2 =
      (‖g‖ ^ 2 * inner ℝ n g ^ 2) * (‖g‖ ^ 2 * inner ℝ g w ^ 2) by
        rw [mul_pow, mul_pow, sq_abs]; ring]
    exact (mul_le_mul_of_nonneg_right hn_norm (sq_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hw_norm hGng)
  rw [sq_lt_sq, abs_mul, abs_mul, abs_of_pos hG,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) hw_pos.le)] at hstrict
  exact (mul_lt_mul_iff_right₀ hG).1 hstrict

theorem inner_crossRho_neg_of_isPosBarrierVec {b x₁ x₂ v₁ v₂ : ℝ}
    (hb : IsPosBarrierVec b x₁ x₂ v₁ v₂) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : IsQuotientFutureTimelike b 2 (rhoVec x₁ x₂) w) :
    inner ℝ (crossRho x₁ x₂ v₁ v₂) w < 0 := by
  have h1 := (isPosBarrierVec_iff b x₁ x₂ v₁ v₂).1 hb
  have hlt := (abs_lt.1 (abs_sub_lt_of_barrier hb.1 h1.2 hw)).2
  have hng : inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) < 0 :=
    crossRho_inner_grad3DOne b x₁ x₂ v₁ v₂ ▸ h1.1
  rw [abs_of_neg hng] at hlt
  have hG : 0 < ‖grad3DOne b x₁ x₂‖ ^ 2 := by rw [norm_sq_grad3DOne]; positivity
  exact (mul_lt_mul_iff_right₀ hG).1 (by linarith)

theorem inner_crossRho_pos_of_isNegBarrierVec {b x₁ x₂ v₁ v₂ : ℝ}
    (hb : IsNegBarrierVec b x₁ x₂ v₁ v₂) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : IsQuotientFutureTimelike b 2 (rhoVec x₁ x₂) w) :
    0 < inner ℝ (crossRho x₁ x₂ v₁ v₂) w := by
  have h1 := (isNegBarrierVec_iff b x₁ x₂ v₁ v₂).1 hb
  have hlt := (abs_lt.1 (abs_sub_lt_of_barrier hb.1 h1.2 hw)).1
  have hng : 0 < inner ℝ (crossRho x₁ x₂ v₁ v₂) (grad3DOne b x₁ x₂) :=
    crossRho_inner_grad3DOne b x₁ x₂ v₁ v₂ ▸ h1.1
  rw [abs_of_pos hng] at hlt
  have hG : 0 < ‖grad3DOne b x₁ x₂‖ ^ 2 := by rw [norm_sq_grad3DOne]; positivity
  exact (mul_pos_iff_of_pos_right hG).1 (by linarith)

private theorem isQuotientFutureTimelike_smul_rhoVec {b ζ x₁ x₂ y : ℝ} (hy : 0 < y)
    {w : EuclideanSpace ℝ (Fin 3)} :
    IsQuotientFutureTimelike b ζ !₂[y * x₁, y * x₂, y] w ↔
      IsQuotientFutureTimelike b ζ (rhoVec x₁ x₂) w := by
  have hg : grad3D b !₂[y * x₁, y * x₂, y] = y • grad3DOne b x₁ x₂ := by
    ext i; fin_cases i <;> simp [grad3D_def, grad3DOne, rhoVec]; ring
  simp only [isQuotientFutureTimelike_iff, isQuotientTimelike_iff, hg, real_inner_smul_left,
    norm_smul, Real.norm_of_nonneg hy.le, mul_pow]
  rw [show y ^ 2 * ‖grad3DOne b x₁ x₂‖ ^ 2 * ‖w‖ ^ 2 =
      y ^ 2 * (‖grad3DOne b x₁ x₂‖ ^ 2 * ‖w‖ ^ 2) by ring,
    show ζ * (y ^ 2 * inner ℝ (grad3DOne b x₁ x₂) w ^ 2) =
      y ^ 2 * (ζ * inner ℝ (grad3DOne b x₁ x₂) w ^ 2) by ring]
  exact and_congr (mul_lt_mul_iff_right₀ (sq_pos_of_pos hy)) (mul_pos_iff_of_pos_left hy)

private theorem inner_crossRho_eq_det {x₁ x₂ v₁ v₂ y : ℝ} (hy : y ≠ 0)
    (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossRho x₁ x₂ v₁ v₂) w =
      y * (v₂ * (w 0 / y - x₁ * w 2 / y) - v₁ * (w 1 / y - x₂ * w 2 / y)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [crossRho, Fin.isValue, RCLike.inner_apply, conj_trivial]
  change w 0 * v₂ + w 1 * (-v₁) + w 2 * (v₁ * x₂ - v₂ * x₁) = _; field_simp [hy]; ring

theorem barrier_crossing_neg_gen {b x₁ x₂ v₁ v₂ y : ℝ} (hb : IsNegBarrierVec b x₁ x₂ v₁ v₂)
    (hy : 0 < y) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : IsQuotientFutureTimelike b 2 !₂[y * x₁, y * x₂, y] w) :
    v₁ * (w 1 / y - x₂ * w 2 / y) - v₂ * (w 0 / y - x₁ * w 2 / y) < 0 := by
  have hi :=
    inner_crossRho_pos_of_isNegBarrierVec hb ((isQuotientFutureTimelike_smul_rhoVec hy).1 hw)
  rw [inner_crossRho_eq_det hy.ne'] at hi; linarith [(mul_pos_iff_of_pos_left hy).1 hi]

theorem barrier_crossing_pos_gen {b x₁ x₂ v₁ v₂ y : ℝ} (hb : IsPosBarrierVec b x₁ x₂ v₁ v₂)
    (hy : 0 < y) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : IsQuotientFutureTimelike b 2 !₂[y * x₁, y * x₂, y] w) :
    0 < v₁ * (w 1 / y - x₂ * w 2 / y) - v₂ * (w 0 / y - x₁ * w 2 / y) := by
  have hi :=
    inner_crossRho_neg_of_isPosBarrierVec hb ((isQuotientFutureTimelike_smul_rhoVec hy).1 hw)
  rw [inner_crossRho_eq_det hy.ne'] at hi
  linarith [(mul_neg_iff.1 hi).elim (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ absurd hy h.asymm)]

theorem barrier_crossing_neg {b t γ_val v y : ℝ} (hb : IsNegBarrierVec b t γ_val 1 v)
    (hy : 0 < y) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : IsQuotientFutureTimelike b 2 !₂[y * t, y * γ_val, y] w) :
    (w 1 / y - γ_val * w 2 / y) - v * (w 0 / y - t * w 2 / y) < 0 := by
  simpa only [one_mul] using barrier_crossing_neg_gen hb hy hw

theorem barrier_crossing_pos {b t γ_val v y : ℝ} (hb : IsPosBarrierVec b t γ_val 1 v)
    (hy : 0 < y) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : IsQuotientFutureTimelike b 2 !₂[y * t, y * γ_val, y] w) :
    0 < (w 1 / y - γ_val * w 2 / y) - v * (w 0 / y - t * w 2 / y) := by
  simpa only [one_mul] using barrier_crossing_pos_gen hb hy hw

theorem barrier_crossing_neg_fourD {b t γ_val v y : ℝ} (hb : IsNegBarrierVec b t γ_val 1 v)
    (hy : 0 < y) {z u : EuclideanSpace ℝ (Fin 4)}
    (hz : radialQuotient z = !₂[y * t, y * γ_val, y])
    (hu : IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 z u) :
    let w := projQuotVel z u
    (w 1 / y - γ_val * w 2 / y) - v * (w 0 / y - t * w 2 / y) < 0 := by
  have hy_ne : z 2 ^ 2 + z 3 ^ 2 ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) hz
    simp [radialQuotient_def, h0] at h2; linarith
  exact barrier_crossing_neg hb hy (hz ▸ isQuotientFutureTimelike_projQuotVel hy_ne hu)

theorem barrier_crossing_pos_fourD {b t γ_val v y : ℝ} (hb : IsPosBarrierVec b t γ_val 1 v)
    (hy : 0 < y) {z u : EuclideanSpace ℝ (Fin 4)}
    (hz : radialQuotient z = !₂[y * t, y * γ_val, y])
    (hu : IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 z u) :
    let w := projQuotVel z u
    0 < (w 1 / y - γ_val * w 2 / y) - v * (w 0 / y - t * w 2 / y) := by
  have hy_ne : z 2 ^ 2 + z 3 ^ 2 ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) hz
    simp [radialQuotient_def, h0] at h2; linarith
  exact barrier_crossing_pos hb hy (hz ▸ isQuotientFutureTimelike_projQuotVel hy_ne hu)

end AffinePlane

end Papers.arxiv_2402_16571

end
