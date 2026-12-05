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

public import Papers.arxiv_2411_19499.Basic
public import Papers.arxiv_2411_19499.ConformalFactorODE
public import Papers.arxiv_2411_19499.Enneper
public import Papers.arxiv_2411_19499.MovingFrameCongruence
public import Papers.arxiv_2411_19499.TimelikeAssociate
public import Papers.arxiv_2411_19499.TwistTheorem
public import Papers.arxiv_2411_19499.WeierstrassTimelike

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp

/-!
# Classification of Timelike Intrinsic Rotational ZMC Surfaces (`δ = 1, ε = -1`)

Formalization of Section 3.2.1 of Seher Kaya and Rafael López, *On intrinsic rotational surfaces
in the Lorentz-Minkowski space* (`arXiv:2411.19499v1`), covering the timelike case where $E_1$ is
spacelike and $E_2$ is timelike ($\delta = 1, \varepsilon = -1$):

- The orthonormal moving frame `\eqref{normal-t}` and frame ODE `\eqref{sy2}`;
- Lemma 3.7, computing the base curves $c(u) = X(u, 0)$ in all three parameter
  regimes $B \neq \pm 2a$, $B = 2a$, and $B = -2a$;
- Theorem 3.8, giving explicit globally defined parametrizations on $\mathbb{R}^2$
  for all three cases, verifying their first fundamental forms, base curves, zero mean curvature,
  twist $\alpha(v) = a v$, and the match at $A = B = a = 1$ with the timelike Enneper surface;
- The complete unconditional classification `thm38_timelike_pos_classification` and its reduction
  from general non-constant twist `thm38_timelike_pos_classification_from_tmain`.

## Main declarations

- **Moving frame (`\eqref{sy2}`, `\eqref{normal-t}`)**: `timelikePosFrameE1`, `timelikePosFrameE2`,
  `timelikePosFrameE3`, `timelikePosFrameH`, `timelikePosFrame_orthonormal`,
  `timelikePosFrameH_eq_div_rho`, `timelikePosFrame_ode`.
- **Lemma 3.7**: `timelikePosBaseCurveGen`, `timelikePosBaseCurvePos`,
  `timelikePosBaseCurveNeg`, `lemma37_timelikePosBaseCurve_deriv`.
- **Theorem 3.8**: `thm38Case1`, `thm38Case2`, `thm38Case3`,
  `thm38Case1_properties`, `thm38Case2_properties`, `thm38Case3_properties`,
  `thm38Case1_enneper_match`, `thm38_timelike_pos_classification`,
  `thm38_timelike_pos_classification_from_tmain`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 3.2.1, lines 707–826 (Equations `\eqref{pq-t}`, `\eqref{sy2}`, `\eqref{normal-t}`,
  `\eqref{bs-t}`, Lemma 3.7 `\label{l-t}`, and Theorem 3.8 `\label{t38}`).

## Formalization Notes

None.
-/

public section

open Matrix PseudoEuclidean
open scoped ContDiff Real Topology

namespace Papers.arxiv_2411_19499

/-! ### 1. Moving Frame (`\eqref{sy2}`, `\eqref{normal-t}`) -/

section TimelikePosMovingFrame

/-- First moving frame vector `E₁(u)` of `\eqref{normal-t}` for the timelike `(1, -1)` case. -/
noncomputable def timelikePosFrameE1 (A B u : ℝ) : Fin 3 → ℝ :=
  ![2 * A * Real.exp (B * u) / (1 + A ^ 2 * Real.exp (2 * B * u)),
    (1 - A ^ 2 * Real.exp (2 * B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)),
    0]

/-- Definitional unfolding of `timelikePosFrameE1`. -/
theorem timelikePosFrameE1_def (A B u : ℝ) :
    timelikePosFrameE1 A B u =
      ![2 * A * Real.exp (B * u) / (1 + A ^ 2 * Real.exp (2 * B * u)),
        (1 - A ^ 2 * Real.exp (2 * B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)),
        0] := by
  unfold timelikePosFrameE1; rfl

/-- Second moving frame vector `E₂(u) = (0, 0, 1)` of `\eqref{normal-t}`. -/
def timelikePosFrameE2 : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional unfolding of `timelikePosFrameE2`. -/
theorem timelikePosFrameE2_def : timelikePosFrameE2 = ![0, 0, 1] := by
  unfold timelikePosFrameE2; rfl

/-- Third moving frame vector `E₃(u)` (spacelike normal) of `\eqref{normal-t}`. -/
noncomputable def timelikePosFrameE3 (A B u : ℝ) : Fin 3 → ℝ :=
  ![(1 - A ^ 2 * Real.exp (2 * B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)),
    -(2 * A * Real.exp (B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)),
    0]

/-- Definitional unfolding of `timelikePosFrameE3`. -/
theorem timelikePosFrameE3_def (A B u : ℝ) :
    timelikePosFrameE3 A B u =
      ![(1 - A ^ 2 * Real.exp (2 * B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)),
        -(2 * A * Real.exp (B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)),
        0] := by
  unfold timelikePosFrameE3; rfl

/-- Frame rotation coefficient `h(u) = 2 A B e^{Bu} / (1 + A² e^{2Bu})` in `\eqref{sy2}`. -/
noncomputable def timelikePosFrameH (A B u : ℝ) : ℝ :=
  2 * A * B * Real.exp (B * u) / (1 + A ^ 2 * Real.exp (2 * B * u))

/-- Definitional unfolding of `timelikePosFrameH`. -/
theorem timelikePosFrameH_def (A B u : ℝ) :
    timelikePosFrameH A B u =
      2 * A * B * Real.exp (B * u) / (1 + A ^ 2 * Real.exp (2 * B * u)) := by
  unfold timelikePosFrameH; rfl

private lemma one_add_sq_exp_pos (A B u : ℝ) : 0 < 1 + A ^ 2 * Real.exp (2 * B * u) := by
  have h0 : 0 ≤ A ^ 2 * Real.exp (2 * B * u) := mul_nonneg (sq_nonneg A) (Real.exp_pos _).le
  linarith

private lemma exp_two_mul_eq_sq (B u : ℝ) : Real.exp (2 * B * u) = Real.exp (B * u) ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

/-- The moving frame `{E₁, E₂, E₃}` of `\eqref{normal-t}` is Lorentz-orthonormal with causal
signature `(1, -1, 1)` and satisfies `E₁ ×_L E₂ = E₃`. -/
theorem timelikePosFrame_orthonormal (A B u : ℝ) :
    lorentzInner (timelikePosFrameE1 A B u) (timelikePosFrameE1 A B u) = 1 ∧
      lorentzInner timelikePosFrameE2 timelikePosFrameE2 = -1 ∧
      lorentzInner (timelikePosFrameE3 A B u) (timelikePosFrameE3 A B u) = 1 ∧
      lorentzInner (timelikePosFrameE1 A B u) timelikePosFrameE2 = 0 ∧
      lorentzInner (timelikePosFrameE1 A B u) (timelikePosFrameE3 A B u) = 0 ∧
      lorentzInner timelikePosFrameE2 (timelikePosFrameE3 A B u) = 0 ∧
      lorentzCross (timelikePosFrameE1 A B u) timelikePosFrameE2 = timelikePosFrameE3 A B u := by
  have hden : 1 + A ^ 2 * Real.exp (2 * B * u) ≠ 0 := (one_add_sq_exp_pos A B u).ne'
  have hexp : Real.exp (2 * B * u) = Real.exp (B * u) ^ 2 := exp_two_mul_eq_sq B u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [timelikePosFrameE1_def, lorentzInner_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hden]; rw [hexp]; ring
  · simp only [timelikePosFrameE2_def, lorentzInner_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
  · simp only [timelikePosFrameE3_def, lorentzInner_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hden]; rw [hexp]; ring
  · simp only [timelikePosFrameE1_def, timelikePosFrameE2_def, lorentzInner_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  · simp only [timelikePosFrameE1_def, timelikePosFrameE3_def, lorentzInner_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hden]; ring
  · simp only [timelikePosFrameE2_def, timelikePosFrameE3_def, lorentzInner_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  · ext k
    rw [lorentzCross_eq_vec, timelikePosFrameE1_def, timelikePosFrameE2_def, timelikePosFrameE3_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp
    · simp [neg_div]
    · simp

private lemma paperConformalFactor_neg_eq {a A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (u : ℝ) :
    paperConformalFactor (-1) a A B u =
      Real.exp (2 * a * u) * (1 + A ^ 2 * Real.exp (2 * B * u)) /
        (2 * A * B * Real.exp (B * u)) := by
  rw [paperConformalFactor_def]
  have hneg : Real.exp (-B * u) = (Real.exp (B * u))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h2 : Real.exp (2 * B * u) = Real.exp (B * u) ^ 2 := exp_two_mul_eq_sq B u
  have hene : Real.exp (B * u) ≠ 0 := (Real.exp_pos _).ne'
  rw [hneg, h2]
  field_simp [hA, hB, hene]
  ring

/-- Identification `e^{2au} / ρ(u) = h(u)` for `\eqref{r1}` with `ε = -1`. -/
theorem timelikePosFrameH_eq_div_rho {a A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (u : ℝ) :
    Real.exp (2 * a * u) / paperConformalFactor (-1) a A B u = timelikePosFrameH A B u := by
  have hden : 1 + A ^ 2 * Real.exp (2 * B * u) ≠ 0 := (one_add_sq_exp_pos A B u).ne'
  rw [paperConformalFactor_neg_eq hA hB u, timelikePosFrameH_def]
  have hene : Real.exp (2 * a * u) ≠ 0 := (Real.exp_pos _).ne'
  have heB : Real.exp (B * u) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hA, hB, hene, heB, hden]

/-- Moving-frame differential system `\eqref{sy2}`:
`E₁' = h E₃`, `E₂' = 0`, `E₃' = -h E₁`. -/
theorem timelikePosFrame_ode (A B u : ℝ) :
    HasDerivAt (timelikePosFrameE1 A B)
        (timelikePosFrameH A B u • timelikePosFrameE3 A B u) u ∧
      HasDerivAt (fun _ : ℝ ↦ timelikePosFrameE2) 0 u ∧
      HasDerivAt (timelikePosFrameE3 A B)
        (-(timelikePosFrameH A B u • timelikePosFrameE1 A B u)) u := by
  have hden : 1 + A ^ 2 * Real.exp (2 * B * u) ≠ 0 := (one_add_sq_exp_pos A B u).ne'
  have hexp : Real.exp (2 * B * u) = Real.exp (B * u) ^ 2 := exp_two_mul_eq_sq B u
  have hd_eB : HasDerivAt (fun t ↦ Real.exp (B * t)) (B * Real.exp (B * u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul B).exp
  have hd_e2B : HasDerivAt (fun t ↦ Real.exp (2 * B * t)) (2 * B * Real.exp (2 * B * u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 * B)).exp
  have hd_den : HasDerivAt (fun t ↦ 1 + A ^ 2 * Real.exp (2 * B * t))
      (2 * A ^ 2 * B * Real.exp (2 * B * u)) u := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hd_e2B.const_mul (A ^ 2)).const_add 1
  have hd_a : HasDerivAt (fun t ↦ 2 * A * Real.exp (B * t) / (1 + A ^ 2 * Real.exp (2 * B * t)))
      (timelikePosFrameH A B u *
        ((1 - A ^ 2 * Real.exp (2 * B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)))) u := by
    have hnum : HasDerivAt (fun t ↦ 2 * A * Real.exp (B * t))
        (2 * A * B * Real.exp (B * u)) u := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hd_eB.const_mul (2 * A)
    refine (hnum.div hd_den hden).congr_deriv ?_
    rw [timelikePosFrameH_def]; field_simp [hden]; ring
  have hd_b : HasDerivAt
      (fun t ↦ (1 - A ^ 2 * Real.exp (2 * B * t)) / (1 + A ^ 2 * Real.exp (2 * B * t)))
      (timelikePosFrameH A B u *
        (-(2 * A * Real.exp (B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u)))) u := by
    have hnum : HasDerivAt (fun t ↦ 1 - A ^ 2 * Real.exp (2 * B * t))
        (-(2 * A ^ 2 * B * Real.exp (2 * B * u))) u := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hd_e2B.const_mul (A ^ 2)).const_sub 1
    refine (hnum.div hd_den hden).congr_deriv ?_
    rw [timelikePosFrameH_def]; field_simp [hden]; rw [hexp]; ring
  refine ⟨?_, hasDerivAt_const u timelikePosFrameE2, ?_⟩
  · rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa [timelikePosFrameE1_def, timelikePosFrameE3_def] using hd_a
    · simpa [timelikePosFrameE1_def, timelikePosFrameE3_def] using hd_b
    · simpa [timelikePosFrameE1_def, timelikePosFrameE3_def] using hasDerivAt_const u (0 : ℝ)
  · rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · have h0 : HasDerivAt (fun t ↦ timelikePosFrameE3 A B t 0)
          (-(timelikePosFrameH A B u * timelikePosFrameE1 A B u 0)) u := by
        simpa [timelikePosFrameE1_def, timelikePosFrameE3_def, neg_div, mul_neg] using hd_b
      simpa using h0
    · have h1 : HasDerivAt (fun t ↦ timelikePosFrameE3 A B t 1)
          (-(timelikePosFrameH A B u * timelikePosFrameE1 A B u 1)) u := by
        have hneg : HasDerivAt (fun t ↦ -(2 * A * Real.exp (B * t) /
            (1 + A ^ 2 * Real.exp (2 * B * t))))
            (-(timelikePosFrameH A B u *
              ((1 - A ^ 2 * Real.exp (2 * B * u)) / (1 + A ^ 2 * Real.exp (2 * B * u))))) u :=
          hd_a.neg
        simpa [timelikePosFrameE1_def, timelikePosFrameE3_def, neg_div] using hneg
      simpa using h1
    · simpa [timelikePosFrameE1_def, timelikePosFrameE3_def] using hasDerivAt_const u (0 : ℝ)

end TimelikePosMovingFrame

/-! ### 2. Lemma 3.7: Base Curves -/

section Lemma37

/-- Base curve `c(u) = X(u, 0)` of Lemma 3.7 in the generic case `B ≠ ±2a`. -/
noncomputable def timelikePosBaseCurveGen (A B a u : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (2 * a * u) / (2 * a * B),
    -(A * Real.exp ((2 * a + B) * u)) / (2 * B * (2 * a + B)) +
      Real.exp ((2 * a - B) * u) / (2 * A * B * (2 * a - B)),
    0]

/-- Definitional unfolding of `timelikePosBaseCurveGen`. -/
theorem timelikePosBaseCurveGen_def (A B a u : ℝ) :
    timelikePosBaseCurveGen A B a u =
      ![Real.exp (2 * a * u) / (2 * a * B),
        -(A * Real.exp ((2 * a + B) * u)) / (2 * B * (2 * a + B)) +
          Real.exp ((2 * a - B) * u) / (2 * A * B * (2 * a - B)),
        0] := by
  unfold timelikePosBaseCurveGen; rfl

/-- Base curve `c(u) = X(u, 0)` of Lemma 3.7 in the resonant case `B = 2a`. -/
noncomputable def timelikePosBaseCurvePos (A a u : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (2 * a * u) / (4 * a ^ 2),
    -(A * Real.exp (4 * a * u)) / (16 * a ^ 2) + u / (4 * A * a),
    0]

/-- Definitional unfolding of `timelikePosBaseCurvePos`. -/
theorem timelikePosBaseCurvePos_def (A a u : ℝ) :
    timelikePosBaseCurvePos A a u =
      ![Real.exp (2 * a * u) / (4 * a ^ 2),
        -(A * Real.exp (4 * a * u)) / (16 * a ^ 2) + u / (4 * A * a),
        0] := by
  unfold timelikePosBaseCurvePos; rfl

/-- Base curve `c(u) = X(u, 0)` of Lemma 3.7 in the resonant case `B = -2a`. -/
noncomputable def timelikePosBaseCurveNeg (A a u : ℝ) : Fin 3 → ℝ :=
  ![-(Real.exp (2 * a * u) / (4 * a ^ 2)),
    -(Real.exp (4 * a * u) / (16 * a ^ 2 * A)) + A * u / (4 * a),
    0]

/-- Definitional unfolding of `timelikePosBaseCurveNeg`. -/
theorem timelikePosBaseCurveNeg_def (A a u : ℝ) :
    timelikePosBaseCurveNeg A a u =
      ![-(Real.exp (2 * a * u) / (4 * a ^ 2)),
        -(Real.exp (4 * a * u) / (16 * a ^ 2 * A)) + A * u / (4 * a),
        0] := by
  unfold timelikePosBaseCurveNeg; rfl

private lemma rho_smul_timelikePosFrameE1 {a A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (u : ℝ) :
    paperConformalFactor (-1) a A B u • timelikePosFrameE1 A B u =
      ![Real.exp (2 * a * u) / B,
        -(A * Real.exp ((2 * a + B) * u)) / (2 * B) +
          Real.exp ((2 * a - B) * u) / (2 * A * B),
        0] := by
  have hden : 1 + A ^ 2 * Real.exp (2 * B * u) ≠ 0 := (one_add_sq_exp_pos A B u).ne'
  have hneg : Real.exp (-B * u) = (Real.exp (B * u))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h2 : Real.exp (2 * B * u) = Real.exp (B * u) ^ 2 := exp_two_mul_eq_sq B u
  have hadd : Real.exp ((2 * a + B) * u) = Real.exp (2 * a * u) * Real.exp (B * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsub : Real.exp ((2 * a - B) * u) = Real.exp (2 * a * u) * (Real.exp (B * u))⁻¹ := by
    rw [← hneg, ← Real.exp_add]; congr 1; ring
  ext k
  rw [Pi.smul_apply, smul_eq_mul, paperConformalFactor_neg_eq hA hB u, timelikePosFrameE1_def]
  have heB : Real.exp (B * u) ≠ 0 := (Real.exp_pos _).ne'
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp only [Matrix.cons_val_zero]
    field_simp [hA, hB, heB, hden]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hadd, hsub, h2]
    field_simp [hA, hB, heB, hden]
    ring
  · simp

/-- Lemma 3.7: in all three cases (`B ≠ ±2a`, `B = 2a`, `B = -2a`), the base curve
satisfies `c'(u) = ρ(u) E₁(u)`. -/
theorem lemma37_timelikePosBaseCurve_deriv {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) (u : ℝ) :
    (∀ {B : ℝ}, B ≠ 0 → B ≠ 2 * a → B ≠ -2 * a →
      HasDerivAt (timelikePosBaseCurveGen A B a)
        (paperConformalFactor (-1) a A B u • timelikePosFrameE1 A B u) u) ∧
    HasDerivAt (timelikePosBaseCurvePos A a)
      (paperConformalFactor (-1) a A (2 * a) u • timelikePosFrameE1 A (2 * a) u) u ∧
    HasDerivAt (timelikePosBaseCurveNeg A a)
      (paperConformalFactor (-1) a A (-2 * a) u • timelikePosFrameE1 A (-2 * a) u) u := by
  have hd_exp : ∀ c : ℝ, HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * u)) u :=
    fun c ↦ by simpa [mul_comm] using ((hasDerivAt_id' u).const_mul c).exp
  refine ⟨?_, ?_, ?_⟩
  · intro B hB hBpos hBneg
    have hp : 2 * a + B ≠ 0 := fun h ↦ hBneg (by linarith)
    have hm : 2 * a - B ≠ 0 := fun h ↦ hBpos (by linarith)
    rw [rho_smul_timelikePosFrameE1 hA hB u, hasDerivAt_pi]
    intro k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [timelikePosBaseCurveGen_def, Matrix.cons_val_zero]
      refine ((hd_exp (2 * a)).div_const (2 * a * B)).congr_deriv ?_
      field_simp [ha, hB]
    · simp only [timelikePosBaseCurveGen_def, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 := (((hd_exp (2 * a + B)).const_mul A).neg).div_const (2 * B * (2 * a + B))
      have h2 := (hd_exp (2 * a - B)).div_const (2 * A * B * (2 * a - B))
      refine (h1.add h2).congr_deriv ?_
      field_simp [hA, hB, hp, hm]
    · simpa [timelikePosBaseCurveGen_def] using hasDerivAt_const u (0 : ℝ)
  · have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    rw [rho_smul_timelikePosFrameE1 hA h2a u, hasDerivAt_pi]
    intro k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [timelikePosBaseCurvePos_def, Matrix.cons_val_zero]
      refine ((hd_exp (2 * a)).div_const (4 * a ^ 2)).congr_deriv ?_
      field_simp [ha]; ring
    · simp only [timelikePosBaseCurvePos_def, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 := (((hd_exp (4 * a)).const_mul A).neg).div_const (16 * a ^ 2)
      have h2 := (hasDerivAt_id u).div_const (4 * A * a)
      refine (h1.add h2).congr_deriv ?_
      have h4a : (2 * a + 2 * a) * u = 4 * a * u := by ring
      have h0 : (2 * a - 2 * a) * u = 0 := by ring
      rw [h4a, h0, Real.exp_zero]
      field_simp [hA, ha]; ring
    · simpa [timelikePosBaseCurvePos_def] using hasDerivAt_const u (0 : ℝ)
  · have hm2a : -2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
    rw [rho_smul_timelikePosFrameE1 hA hm2a u, hasDerivAt_pi]
    intro k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [timelikePosBaseCurveNeg_def, Matrix.cons_val_zero]
      refine (((hd_exp (2 * a)).div_const (4 * a ^ 2)).neg).congr_deriv ?_
      field_simp [ha]; ring
    · simp only [timelikePosBaseCurveNeg_def, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 := ((hd_exp (4 * a)).div_const (16 * a ^ 2 * A)).neg
      have h2 := ((hasDerivAt_id u).const_mul A).div_const (4 * a)
      refine (h1.add h2).congr_deriv ?_
      have h0 : (2 * a + -2 * a) * u = 0 := by ring
      have h4a : (2 * a - -2 * a) * u = 4 * a * u := by ring
      rw [h0, h4a, Real.exp_zero]
      field_simp [hA, ha]; ring
    · simpa [timelikePosBaseCurveNeg_def] using hasDerivAt_const u (0 : ℝ)

end Lemma37

/-! ### 3. Theorem 3.8: Explicit Parametrizations & Enneper Match -/

section Theorem38Models

/-- Theorem 3.8 Case 1 (`B ≠ ±2a`) timelike `(1, -1)` ZMC surface parametrization. -/
noncomputable def thm38Case1 (A B a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1) / (2 * a * B),
    Real.exp ((2 * a - B) * p 0) *
      ((2 * a + B) * Real.cosh ((2 * a - B) * p 1) -
        A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.cosh ((2 * a + B) * p 1)) /
      (2 * A * B * (4 * a ^ 2 - B ^ 2)),
    -(Real.exp ((2 * a - B) * p 0) *
      (A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.sinh ((2 * a + B) * p 1) +
        (2 * a + B) * Real.sinh ((2 * a - B) * p 1)) /
      (2 * A * B * (4 * a ^ 2 - B ^ 2)))]

/-- Definitional unfolding of `thm38Case1`. -/
theorem thm38Case1_def (A B a : ℝ) (p : Fin 2 → ℝ) :
    thm38Case1 A B a p =
      ![Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1) / (2 * a * B),
        Real.exp ((2 * a - B) * p 0) *
          ((2 * a + B) * Real.cosh ((2 * a - B) * p 1) -
            A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.cosh ((2 * a + B) * p 1)) /
          (2 * A * B * (4 * a ^ 2 - B ^ 2)),
        -(Real.exp ((2 * a - B) * p 0) *
          (A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.sinh ((2 * a + B) * p 1) +
            (2 * a + B) * Real.sinh ((2 * a - B) * p 1)) /
          (2 * A * B * (4 * a ^ 2 - B ^ 2)))] := by
  unfold thm38Case1; rfl

/-- Theorem 3.8 Case 2 (`B = 2a`) timelike `(1, -1)` ZMC surface parametrization. -/
noncomputable def thm38Case2 (A a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1) / (4 * a ^ 2),
    (4 * a * p 0 - A ^ 2 * Real.exp (4 * a * p 0) * Real.cosh (4 * a * p 1)) / (16 * a ^ 2 * A),
    -((A ^ 2 * Real.exp (4 * a * p 0) * Real.sinh (4 * a * p 1) + 4 * a * p 1) /
      (16 * a ^ 2 * A))]

/-- Definitional unfolding of `thm38Case2`. -/
theorem thm38Case2_def (A a : ℝ) (p : Fin 2 → ℝ) :
    thm38Case2 A a p =
      ![Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1) / (4 * a ^ 2),
        (4 * a * p 0 - A ^ 2 * Real.exp (4 * a * p 0) * Real.cosh (4 * a * p 1)) /
          (16 * a ^ 2 * A),
        -((A ^ 2 * Real.exp (4 * a * p 0) * Real.sinh (4 * a * p 1) + 4 * a * p 1) /
          (16 * a ^ 2 * A))] := by
  unfold thm38Case2; rfl

/-- Theorem 3.8 Case 3 (`B = -2a`) timelike `(1, -1)` ZMC surface parametrization. -/
noncomputable def thm38Case3 (A a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-(Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1) / (4 * a ^ 2)),
    (4 * a * A ^ 2 * p 0 - Real.exp (4 * a * p 0) * Real.cosh (4 * a * p 1)) / (16 * a ^ 2 * A),
    (4 * a * A ^ 2 * p 1 + Real.exp (4 * a * p 0) * Real.sinh (4 * a * p 1)) / (16 * a ^ 2 * A)]

/-- Definitional unfolding of `thm38Case3`. -/
theorem thm38Case3_def (A a : ℝ) (p : Fin 2 → ℝ) :
    thm38Case3 A a p =
      ![-(Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1) / (4 * a ^ 2)),
        (4 * a * A ^ 2 * p 0 - Real.exp (4 * a * p 0) * Real.cosh (4 * a * p 1)) /
          (16 * a ^ 2 * A),
        (4 * a * A ^ 2 * p 1 + Real.exp (4 * a * p 0) * Real.sinh (4 * a * p 1)) /
          (16 * a ^ 2 * A)] := by
  unfold thm38Case3; rfl

private lemma isLorentzOrthogonal_minkowski3MetricMat :
    IsLorentzOrthogonal minkowski3MetricMat := by
  rw [isLorentzOrthogonal_iff_matrix, minkowski3MetricMat_transpose,
    minkowski3MetricMat_mul_self, Matrix.one_mul]

private lemma contDiff_real_cosh : ContDiff ℝ ∞ Real.cosh := by
  rw [show Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 from funext Real.cosh_eq]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_real_sinh : ContDiff ℝ ∞ Real.sinh := by
  rw [show Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 from funext Real.sinh_eq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_exp_coord (i : Fin 2) (c : ℝ) :
    ContDiff ℝ ∞ (fun p : Fin 2 → ℝ ↦ Real.exp (c * p i)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fin2_proj i))

private lemma contDiff_cosh_coord (i : Fin 2) (c : ℝ) :
    ContDiff ℝ ∞ (fun p : Fin 2 → ℝ ↦ Real.cosh (c * p i)) :=
  contDiff_real_cosh.comp (contDiff_const.mul (contDiff_fin2_proj i))

private lemma contDiff_sinh_coord (i : Fin 2) (c : ℝ) :
    ContDiff ℝ ∞ (fun p : Fin 2 → ℝ ↦ Real.sinh (c * p i)) :=
  contDiff_real_sinh.comp (contDiff_const.mul (contDiff_fin2_proj i))

private lemma thm38_weierstrass_phi_re_im {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (u v : ℝ) :
    let g : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ QuadraticAlgebra.C A * splitExp ((B : ℝ) • w)
    let f : SplitComplex ℝ → SplitComplex ℝ :=
      fun w ↦ QuadraticAlgebra.C (A * B)⁻¹ * splitExp ((2 * a - B : ℝ) • w)
    let w : SplitComplex ℝ := ⟨u, v⟩
    ((timelikeWeierstrassPhi g f w 0).re = Real.exp (2 * a * u) * Real.cosh (2 * a * v) / B ∧
      (timelikeWeierstrassPhi g f w 0).im = Real.exp (2 * a * u) * Real.sinh (2 * a * v) / B) ∧
    ((timelikeWeierstrassPhi g f w 1).re =
        (Real.exp ((2 * a - B) * u) * Real.cosh ((2 * a - B) * v) -
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) / (2 * A * B) ∧
      (timelikeWeierstrassPhi g f w 1).im =
        (Real.exp ((2 * a - B) * u) * Real.sinh ((2 * a - B) * v) -
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) / (2 * A * B)) ∧
    ((timelikeWeierstrassPhi g f w 2).re =
        (Real.exp ((2 * a - B) * u) * Real.sinh ((2 * a - B) * v) +
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) / (2 * A * B) ∧
      (timelikeWeierstrassPhi g f w 2).im =
        (Real.exp ((2 * a - B) * u) * Real.cosh ((2 * a - B) * v) +
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) / (2 * A * B)) := by
  intro g f w
  have hCmul : ∀ x y : ℝ,
      (QuadraticAlgebra.C x : SplitComplex ℝ) * QuadraticAlgebra.C y =
        QuadraticAlgebra.C (x * y) := fun x y ↦ by ext <;> simp
  have h2C : (2 : SplitComplex ℝ) = QuadraticAlgebra.C 2 := by
    rw [← one_add_one_eq_two]; ext <;> norm_num
  have h2re : ((2 : SplitComplex ℝ)).re = 2 := by rw [h2C, QuadraticAlgebra.re_C]
  have h2im : ((2 : SplitComplex ℝ)).im = 0 := by rw [h2C, QuadraticAlgebra.im_C]
  have hhalf : (1 / 2 : SplitComplex ℝ) = ⟨1 / 2, 0⟩ := by
    rw [div_eq_mul_inv]; ext <;>
      simp [SplitComplex.norm_eq_re_sq_sub_im_sq, h2re, h2im, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]; norm_num
  have homhalf : (QuadraticAlgebra.omega / 2 : SplitComplex ℝ) = ⟨0, 1 / 2⟩ := by
    rw [div_eq_mul_inv]; ext <;>
      simp [SplitComplex.norm_eq_re_sq_sub_im_sq, h2re, h2im]; norm_num
  have hmul0 : g w * f w = QuadraticAlgebra.C B⁻¹ * splitExp ⟨2 * a * u, 2 * a * v⟩ := by
    have hsm : (B : ℝ) • w + (2 * a - B : ℝ) • w = ⟨2 * a * u, 2 * a * v⟩ := by
      ext <;> simp [w] <;> ring
    have hc : QuadraticAlgebra.C A * (QuadraticAlgebra.C (A * B)⁻¹ : SplitComplex ℝ) =
        QuadraticAlgebra.C B⁻¹ := by
      rw [hCmul]; congr 1; field_simp [hA, hB]
    calc g w * f w
        = (QuadraticAlgebra.C A * QuadraticAlgebra.C (A * B)⁻¹) *
            (splitExp ((B : ℝ) • w) * splitExp ((2 * a - B : ℝ) • w)) := by dsimp [g, f]; ring
      _ = QuadraticAlgebra.C B⁻¹ * splitExp ⟨2 * a * u, 2 * a * v⟩ := by
            rw [hc, ← splitExp_add, hsm]
  have hmul2 : g w ^ 2 * f w =
      QuadraticAlgebra.C (A / B) * splitExp ⟨(2 * a + B) * u, (2 * a + B) * v⟩ := by
    have hsm : (B : ℝ) • w + (B : ℝ) • w + (2 * a - B : ℝ) • w =
        ⟨(2 * a + B) * u, (2 * a + B) * v⟩ := by
      ext <;> simp [w] <;> ring
    have hc : QuadraticAlgebra.C A ^ 2 * (QuadraticAlgebra.C (A * B)⁻¹ : SplitComplex ℝ) =
        QuadraticAlgebra.C (A / B) := by
      rw [sq, hCmul, hCmul]; congr 1; field_simp [hA, hB]
    calc g w ^ 2 * f w
        = (QuadraticAlgebra.C A ^ 2 * QuadraticAlgebra.C (A * B)⁻¹) *
            (splitExp ((B : ℝ) • w) * splitExp ((B : ℝ) • w) *
              splitExp ((2 * a - B : ℝ) • w)) := by dsimp [g, f]; ring
      _ = QuadraticAlgebra.C (A / B) * splitExp ⟨(2 * a + B) * u, (2 * a + B) * v⟩ := by
            rw [hc, ← splitExp_add, ← splitExp_add, hsm]
  have hf_eq : f w = QuadraticAlgebra.C (A * B)⁻¹ *
      splitExp ⟨(2 * a - B) * u, (2 * a - B) * v⟩ := by
    dsimp [f]; congr 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [timelikeWeierstrassPhi_zero, hmul0]; simp [div_eq_inv_mul]
  · rw [timelikeWeierstrassPhi_zero, hmul0]; simp [div_eq_inv_mul]
  · have h1 : timelikeWeierstrassPhi g f w 1 =
        (1 / 2 : SplitComplex ℝ) * (f w - g w ^ 2 * f w) := by
      rw [timelikeWeierstrassPhi_one]; ring
    rw [h1, hhalf, hmul2, hf_eq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_C,
      QuadraticAlgebra.im_C, re_splitExp]
    field_simp [hA, hB]; ring
  · have h1 : timelikeWeierstrassPhi g f w 1 =
        (1 / 2 : SplitComplex ℝ) * (f w - g w ^ 2 * f w) := by
      rw [timelikeWeierstrassPhi_one]; ring
    rw [h1, hhalf, hmul2, hf_eq]
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_C,
      QuadraticAlgebra.im_C, im_splitExp, zero_mul, add_zero]
    field_simp [hA, hB]
  · have h2 : timelikeWeierstrassPhi g f w 2 =
        (QuadraticAlgebra.omega / 2) * (f w + g w ^ 2 * f w) := by
      rw [timelikeWeierstrassPhi_two]; ring
    rw [h2, homhalf, hmul2, hf_eq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, im_splitExp, zero_mul, add_zero, one_mul,
      zero_add]
    field_simp [hA, hB]
  · have h2 : timelikeWeierstrassPhi g f w 2 =
        (QuadraticAlgebra.omega / 2) * (f w + g w ^ 2 * f w) := by
      rw [timelikeWeierstrassPhi_two]; ring
    rw [h2, homhalf, hmul2, hf_eq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, re_splitExp, zero_mul, add_zero, mul_zero]
    field_simp [hA, hB]; ring

private lemma thm38_weierstrass_to_hasTwistOn {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {A B a : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hX : ContDiff ℝ 3 X)
    (hX0 : ∀ u v : ℝ, coordPartial 0 X (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.cosh (2 * a * v) / B,
        (Real.exp ((2 * a - B) * u) * Real.cosh ((2 * a - B) * v) -
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) / (2 * A * B),
        -((Real.exp ((2 * a - B) * u) * Real.sinh ((2 * a - B) * v) +
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) / (2 * A * B))])
    (hX1 : ∀ u v : ℝ, coordPartial 1 X (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.sinh (2 * a * v) / B,
        (Real.exp ((2 * a - B) * u) * Real.sinh ((2 * a - B) * v) -
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) / (2 * A * B),
        -((Real.exp ((2 * a - B) * u) * Real.cosh ((2 * a - B) * v) +
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) / (2 * A * B))]) :
    let g : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ QuadraticAlgebra.C A * splitExp ((B : ℝ) • w)
    let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ minkowski3MetricMat.mulVec (timelikeStereoNormal g p)
    let ρ : ℝ → ℝ := paperConformalFactor (-1) a A B
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign X p = (ρ (p 0)) ^ 2 • Matrix.diagonal ![1, -1]) ∧
      ∀ {I J : Set ℝ}, IsOpenInterval I → IsOpenInterval J →
        HasTwistOn X N I J ρ 1 (-1) (fun v ↦ a * v)
          (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2)
          (fun u ↦ -(Real.exp (2 * a * u) / ρ u ^ 2)) ∧
        ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0 := by
  intro g N ρ
  let f : SplitComplex ℝ → SplitComplex ℝ :=
    fun w ↦ QuadraticAlgebra.C (A * B)⁻¹ * splitExp ((2 * a - B : ℝ) • w)
  let Y : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ minkowski3MetricMat.mulVec (X p)
  have hQ : IsLorentzOrthogonal minkowski3MetricMat := isLorentzOrthogonal_minkowski3MetricMat
  have hCmul : ∀ x y : ℝ,
      (QuadraticAlgebra.C x : SplitComplex ℝ) * QuadraticAlgebra.C y =
        QuadraticAlgebra.C (x * y) := fun x y ↦ by ext <;> simp
  have hnormC : ∀ x : ℝ, QuadraticAlgebra.norm (QuadraticAlgebra.C x : SplitComplex ℝ) = x ^ 2 :=
    fun x ↦ by rw [SplitComplex.norm_eq_re_sq_sub_im_sq]; simp
  have hJ_mulVec : ∀ v : Fin 3 → ℝ, minkowski3MetricMat.mulVec v = ![v 0, v 1, -v 2] := fun v ↦ by
    ext k; fin_cases k <;> simp [minkowski3MetricMat_def, Matrix.mulVec_diagonal]
  have hJY : ∀ p, minkowski3MetricMat.mulVec (Y p) + 0 = X p := fun p ↦ by
    simp only [Y, Matrix.mulVec_mulVec, minkowski3MetricMat_mul_self, Matrix.one_mulVec, add_zero]
  have hY_cd : ContDiff ℝ 3 Y := by
    have hL : ContDiff ℝ 3 (fun v : Fin 3 → ℝ ↦ minkowski3MetricMat.mulVec v) :=
      (Matrix.toLin' minkowski3MetricMat).toContinuousLinearMap.contDiff
    exact hL.comp hX
  have hρ_pos : ∀ u : ℝ, 0 < ρ u := fun u ↦ by
    dsimp only [ρ]; rw [paperConformalFactor_def]
    have h1 : 0 < Real.exp (2 * a * u) / (2 * B) := div_pos (Real.exp_pos _) (by positivity)
    have h2 : 0 < -(-1) * A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u) := by
      have ha1 : 0 < A * Real.exp (B * u) := mul_pos hA (Real.exp_pos _)
      have ha2 : 0 < A⁻¹ * Real.exp (-B * u) := mul_pos (inv_pos.mpr hA) (Real.exp_pos _)
      linarith
    exact mul_pos h1 h2
  have hY_twist : ∀ {I J : Set ℝ}, IsOpenInterval I → IsOpenInterval J →
      HasTwistOn Y (timelikeStereoNormal g) I J ρ 1 (-1) (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2)
        (fun u ↦ -(Real.exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign Y (timelikeStereoNormal g) p = 0 := by
    intro I J hI hJ
    have hmain := timelikeWeierstrass_hasTwistOn_const (X := Y) (g := g) (f := f)
      (g' := fun p ↦ QuadraticAlgebra.C (A * B) *
        splitExp ((B : ℝ) • (⟨p 0, p 1⟩ : SplitComplex ℝ)))
      (f' := fun p ↦ QuadraticAlgebra.C ((2 * a - B) / (A * B)) *
        splitExp ((2 * a - B : ℝ) • (⟨p 0, p 1⟩ : SplitComplex ℝ)))
      (I_u := I) (J_v := J) (ρ := ρ) (δ := 1) (a := a) (c := 1)
      hI hJ (by norm_num) hY_cd.contDiffOn
      ((contDiff_paperConformalFactor (-1) a A B).of_le (by simp)).contDiffOn
      (fun u _ ↦ hρ_pos u)
      ((((contDiff_const (c := A)).mul
        ((contDiff_exp_coord 0 B).mul (contDiff_cosh_coord 1 B))).of_le
        (by simp)).contDiffOn.congr fun p _ ↦ by
          simp only [g, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C,
            re_splitExp, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul,
            mul_zero, zero_mul, add_zero])
      ((((contDiff_const (c := A)).mul
        ((contDiff_exp_coord 0 B).mul (contDiff_sinh_coord 1 B))).of_le
        (by simp)).contDiffOn.congr fun p _ ↦ by
          simp only [g, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C,
            im_splitExp, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul,
            zero_mul, add_zero])
      (fun p _ ↦ by
        have h := (hasParaDerivAt_splitExp_smul B ⟨p 0, p 1⟩).const_mul (QuadraticAlgebra.C A)
        convert h using 1; rw [← mul_assoc, hCmul])
      (fun p _ ↦ by
        have h := (hasParaDerivAt_splitExp_smul (2 * a - B) ⟨p 0, p 1⟩).const_mul
          (QuadraticAlgebra.C (A * B)⁻¹)
        convert h using 1; rw [← mul_assoc, hCmul]; congr 2; field_simp [hA.ne', hB.ne'])
      (fun p _ ↦ by
        have hp_eq : p = uvVec (p 0) (p 1) := by ext i; fin_cases i <;> rfl
        have hdiff : DifferentiableAt ℝ (fun t ↦ X (Function.update p 0 t)) (p 0) := by
          have h1 : DifferentiableAt ℝ X p := (hX.differentiable (by decide)) p
          have hupd : HasDerivAt (fun t ↦ Function.update p 0 t) (Pi.single 0 1) (p 0) := by
            rw [hasDerivAt_pi]; intro i; fin_cases i
            · simpa using hasDerivAt_id' (p 0)
            · simpa using hasDerivAt_const (p 0) (p 1)
          have h2 : HasFDerivAt X (fderiv ℝ X p) (Function.update p 0 (p 0)) := by
            simpa [Function.update_eq_self] using h1.hasFDerivAt
          exact (h2.comp_hasDerivAt (p 0) hupd).differentiableAt
        have hrc : coordPartial 0 Y p = minkowski3MetricMat.mulVec (coordPartial 0 X p) := by
          simpa [Y] using rigidMotion_coordPartial (Q := minkowski3MetricMat) (0 : Fin 3 → ℝ)
            0 hdiff
        rw [hrc, hp_eq, hX0 (p 0) (p 1), hJ_mulVec]
        obtain ⟨⟨h0r, _⟩, ⟨h1r, _⟩, ⟨h2r, _⟩⟩ :=
          thm38_weierstrass_phi_re_im (a := a) hA.ne' hB.ne' (p 0) (p 1)
        ext k
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        · exact h0r.symm
        · exact h1r.symm
        · change -(-((Real.exp ((2 * a - B) * p 0) * Real.sinh ((2 * a - B) * p 1) +
              A ^ 2 * Real.exp ((2 * a + B) * p 0) * Real.sinh ((2 * a + B) * p 1)) /
              (2 * A * B))) = (timelikeWeierstrassPhi g f ⟨p 0, p 1⟩ 2).re
          rw [neg_neg]; exact h2r.symm)
      (fun p _ ↦ by
        have hp_eq : p = uvVec (p 0) (p 1) := by ext i; fin_cases i <;> rfl
        have hdiff : DifferentiableAt ℝ (fun t ↦ X (Function.update p 1 t)) (p 1) := by
          have h1 : DifferentiableAt ℝ X p := (hX.differentiable (by decide)) p
          have hupd : HasDerivAt (fun t ↦ Function.update p 1 t) (Pi.single 1 1) (p 1) := by
            rw [hasDerivAt_pi]; intro i; fin_cases i
            · simpa using hasDerivAt_const (p 1) (p 0)
            · simpa using hasDerivAt_id' (p 1)
          have h2 : HasFDerivAt X (fderiv ℝ X p) (Function.update p 1 (p 1)) := by
            simpa [Function.update_eq_self] using h1.hasFDerivAt
          exact (h2.comp_hasDerivAt (p 1) hupd).differentiableAt
        have hrc : coordPartial 1 Y p = minkowski3MetricMat.mulVec (coordPartial 1 X p) := by
          simpa [Y] using rigidMotion_coordPartial (Q := minkowski3MetricMat) (0 : Fin 3 → ℝ)
            1 hdiff
        rw [hrc, hp_eq, hX1 (p 0) (p 1), hJ_mulVec]
        obtain ⟨⟨_, h0i⟩, ⟨_, h1i⟩, ⟨_, h2i⟩⟩ :=
          thm38_weierstrass_phi_re_im (a := a) hA.ne' hB.ne' (p 0) (p 1)
        ext k
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        · exact h0i.symm
        · exact h1i.symm
        · change -(-((Real.exp ((2 * a - B) * p 0) * Real.cosh ((2 * a - B) * p 1) +
              A ^ 2 * Real.exp ((2 * a + B) * p 0) * Real.cosh ((2 * a + B) * p 1)) /
              (2 * A * B))) = (timelikeWeierstrassPhi g f ⟨p 0, p 1⟩ 2).im
          rw [neg_neg]; exact h2i.symm)
      (fun u _ v _ ↦ by
        dsimp only [g, f, ρ]
        rw [map_mul, map_mul, hnormC, hnormC, norm_splitExp, norm_splitExp,
          paperConformalFactor_neg_eq hA.ne' hB.ne' u]
        simp only [QuadraticAlgebra.re_smul, smul_eq_mul, one_mul]
        have h1 : Real.exp (2 * ((2 * a - B) * u)) =
            Real.exp (2 * a * u) ^ 2 * (Real.exp (B * u) ^ 2)⁻¹ := by
          rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
          congr 1; ring
        have h2 : Real.exp (2 * (B * u)) = Real.exp (2 * B * u) := by congr 1; ring
        have heB : Real.exp (B * u) ≠ 0 := (Real.exp_pos _).ne'
        rw [h1, h2]
        field_simp [hA.ne', hB.ne', heB]; ring)
      (fun u _ v _ ↦ by
        dsimp only [f, uvVec_def]
        have hsm : (2 * a - B : ℝ) • (⟨u, v⟩ : SplitComplex ℝ) +
            (B : ℝ) • (⟨u, v⟩ : SplitComplex ℝ) = ⟨2 * a * u, 2 * a * v⟩ := by
          ext <;> simp <;> ring
        have hc : (QuadraticAlgebra.C (A * B)⁻¹ : SplitComplex ℝ) * QuadraticAlgebra.C (A * B) =
            QuadraticAlgebra.C 1 := by
          rw [hCmul]; congr 1; exact inv_mul_cancel₀ (mul_ne_zero hA.ne' hB.ne')
        calc QuadraticAlgebra.C (A * B)⁻¹ * splitExp ((2 * a - B : ℝ) • (⟨u, v⟩ : SplitComplex ℝ)) *
              (QuadraticAlgebra.C (A * B) * splitExp ((B : ℝ) • (⟨u, v⟩ : SplitComplex ℝ)))
            = (QuadraticAlgebra.C (A * B)⁻¹ * QuadraticAlgebra.C (A * B)) *
                (splitExp ((2 * a - B : ℝ) • (⟨u, v⟩ : SplitComplex ℝ)) *
                  splitExp ((B : ℝ) • (⟨u, v⟩ : SplitComplex ℝ))) := by ring
          _ = QuadraticAlgebra.C 1 * splitExp ⟨2 * a * u, 2 * a * v⟩ := by
                rw [hc, ← splitExp_add, hsm])
    simpa only [one_mul] using hmain
  refine ⟨fun p ↦ ?_, fun hI hJ ↦ ?_⟩
  · have hinv := rigidMotion_invariants hQ (0 : Fin 3 → ℝ) isOpen_univ
      (hY_cd.of_le (by decide)).contDiffOn (Set.mem_univ p) (N := timelikeStereoNormal g)
    have hX_eq : (fun q ↦ minkowski3MetricMat.mulVec (Y q) + 0) = X := funext hJY
    rw [hX_eq] at hinv
    have hYuniv := (hY_twist isOpenInterval_univ isOpenInterval_univ).1
    rw [hinv.1, hYuniv.isIntrinsicRotational.firstFundForm_eq ⟨Set.mem_univ _, Set.mem_univ _⟩]
  · obtain ⟨htw, hmc⟩ := hY_twist hI hJ
    have hX_eq : (fun q ↦ minkowski3MetricMat.mulVec (Y q) + 0) = X := funext hJY
    refine ⟨?_, fun p hp ↦ ?_⟩
    · have hrm := rigidMotion_hasTwistOn hQ (0 : Fin 3 → ℝ) htw
      simpa only [hX_eq] using hrm
    · have hinv := rigidMotion_invariants hQ (0 : Fin 3 → ℝ)
        (isOpen_rectDomain hI.isOpen hJ.isOpen) (hY_cd.of_le (by decide)).contDiffOn hp
        (N := timelikeStereoNormal g)
      rw [hX_eq] at hinv
      exact hinv.2.2.2.trans (hmc p hp)

private lemma hasDerivAt_exp_cosh_u (c v u : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t) * Real.cosh (c * v))
      (c * Real.exp (c * u) * Real.cosh (c * v)) u := by
  have h := ((hasDerivAt_id' u).const_mul c).exp.mul_const (Real.cosh (c * v))
  refine h.congr_deriv ?_; ring

private lemma hasDerivAt_exp_sinh_u (c v u : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t) * Real.sinh (c * v))
      (c * Real.exp (c * u) * Real.sinh (c * v)) u := by
  have h := ((hasDerivAt_id' u).const_mul c).exp.mul_const (Real.sinh (c * v))
  refine h.congr_deriv ?_; ring

private lemma hasDerivAt_exp_cosh_v (c u v : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * u) * Real.cosh (c * t))
      (c * Real.exp (c * u) * Real.sinh (c * v)) v := by
  have h := (((hasDerivAt_id' v).const_mul c).cosh).const_mul (Real.exp (c * u))
  refine h.congr_deriv ?_; ring

private lemma hasDerivAt_exp_sinh_v (c u v : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * u) * Real.sinh (c * t))
      (c * Real.exp (c * u) * Real.cosh (c * v)) v := by
  have h := (((hasDerivAt_id' v).const_mul c).sinh).const_mul (Real.exp (c * u))
  refine h.congr_deriv ?_; ring

/-- Theorem 3.8 Case 1 (`B ≠ ±2a`): base curve match, first fundamental form, `HasTwistOn`, and
zero mean curvature on any open rectangle `I × J ⊆ ℝ²`. -/
theorem thm38Case1_properties {A B a : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : a ≠ 0)
    (hBpos : B ≠ 2 * a) (hBneg : B ≠ -2 * a) :
    let g : SplitComplex ℝ → SplitComplex ℝ := fun w ↦ QuadraticAlgebra.C A * splitExp ((B : ℝ) • w)
    let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ minkowski3MetricMat.mulVec (timelikeStereoNormal g p)
    let ρ : ℝ → ℝ := paperConformalFactor (-1) a A B
    (∀ u : ℝ, thm38Case1 A B a (uvVec u 0) = timelikePosBaseCurveGen A B a u) ∧
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm38Case1 A B a) p =
      (Real.exp ((4 * a - 2 * B) * p 0) * (A ^ 2 * Real.exp (2 * B * p 0) + 1) ^ 2 /
        (4 * A ^ 2 * B ^ 2)) • Matrix.diagonal ![1, -1]) ∧
    ∀ {I J : Set ℝ}, IsOpenInterval I → IsOpenInterval J →
      HasTwistOn (thm38Case1 A B a) N I J ρ 1 (-1) (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2)
        (fun u ↦ -(Real.exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm38Case1 A B a) N p = 0 := by
  intro g N ρ
  have h4 : 4 * a ^ 2 - B ^ 2 ≠ 0 := by
    have hf : 4 * a ^ 2 - B ^ 2 = (2 * a - B) * (2 * a + B) := by ring
    rw [hf]; exact mul_ne_zero (fun h ↦ hBpos (by linarith)) (fun h ↦ hBneg (by linarith))
  have h2aB : 2 * a + B ≠ 0 := fun h ↦ hBneg (by linarith)
  have h2amB : 2 * a - B ≠ 0 := fun h ↦ hBpos (by linarith)
  have hsplit : ∀ p : Fin 2 → ℝ, thm38Case1 A B a p =
      ![Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1) / (2 * a * B),
        Real.exp ((2 * a - B) * p 0) * Real.cosh ((2 * a - B) * p 1) / (2 * A * B * (2 * a - B)) -
          A ^ 2 * Real.exp ((2 * a + B) * p 0) * Real.cosh ((2 * a + B) * p 1) /
            (2 * A * B * (2 * a + B)),
        -(Real.exp ((2 * a - B) * p 0) * Real.sinh ((2 * a - B) * p 1) /
            (2 * A * B * (2 * a - B)) +
          A ^ 2 * Real.exp ((2 * a + B) * p 0) * Real.sinh ((2 * a + B) * p 1) /
            (2 * A * B * (2 * a + B)))] := fun p ↦ by
    have hexp : Real.exp ((2 * a - B) * p 0) * Real.exp (2 * B * p 0) =
        Real.exp ((2 * a + B) * p 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4eq : 4 * a ^ 2 - B ^ 2 = (2 * a - B) * (2 * a + B) := by ring
    ext k; rw [thm38Case1_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · rfl
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h4eq, ← hexp]
      field_simp [hA.ne', hB.ne', h2aB, h2amB]
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h4eq, ← hexp]
      field_simp [hA.ne', hB.ne', h2aB, h2amB]; ring
  have hX_cd : ContDiff ℝ 3 (thm38Case1 A B a) := by
    rw [funext hsplit, contDiff_pi]
    intro k; fin_cases k
    · exact (((contDiff_exp_coord 0 (2 * a)).mul (contDiff_cosh_coord 1 (2 * a))).div_const _).of_le
        (by simp)
    · exact ((((contDiff_exp_coord 0 (2 * a - B)).mul
          (contDiff_cosh_coord 1 (2 * a - B))).div_const _).sub
        ((((contDiff_const.mul (contDiff_exp_coord 0 (2 * a + B))).mul
          (contDiff_cosh_coord 1 (2 * a + B))).div_const _))).of_le (by simp)
    · exact (((((contDiff_exp_coord 0 (2 * a - B)).mul
          (contDiff_sinh_coord 1 (2 * a - B))).div_const _).add
        ((((contDiff_const.mul (contDiff_exp_coord 0 (2 * a + B))).mul
          (contDiff_sinh_coord 1 (2 * a + B))).div_const _))).neg).of_le (by simp)
  have hX0 : ∀ u v : ℝ, coordPartial 0 (thm38Case1 A B a) (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.cosh (2 * a * v) / B,
        (Real.exp ((2 * a - B) * u) * Real.cosh ((2 * a - B) * v) -
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) / (2 * A * B),
        -((Real.exp ((2 * a - B) * u) * Real.sinh ((2 * a - B) * v) +
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) / (2 * A * B))] := by
    intro u v
    apply hasDerivAt_uvVec_zero_coordPartial
    rw [hasDerivAt_pi]; intro k; simp only [hsplit, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [Matrix.cons_val_zero]
      refine ((hasDerivAt_exp_cosh_u (2 * a) v u).div_const (2 * a * B)).congr_deriv ?_
      field_simp [ha, hB.ne']
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 := (hasDerivAt_exp_cosh_u (2 * a - B) v u).div_const (2 * A * B * (2 * a - B))
      have h2 := ((hasDerivAt_exp_cosh_u (2 * a + B) v u).const_mul (A ^ 2)).div_const
        (2 * A * B * (2 * a + B))
      have h2' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp ((2 * a + B) * t) *
          Real.cosh ((2 * a + B) * v) / (2 * A * B * (2 * a + B)))
          (A ^ 2 * ((2 * a + B) * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) /
            (2 * A * B * (2 * a + B))) u := by simpa [mul_assoc] using h2
      refine (h1.sub h2').congr_deriv ?_
      field_simp [hA.ne', hB.ne', h2aB, h2amB]
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 := (hasDerivAt_exp_sinh_u (2 * a - B) v u).div_const (2 * A * B * (2 * a - B))
      have h2 := ((hasDerivAt_exp_sinh_u (2 * a + B) v u).const_mul (A ^ 2)).div_const
        (2 * A * B * (2 * a + B))
      have h2' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp ((2 * a + B) * t) *
          Real.sinh ((2 * a + B) * v) / (2 * A * B * (2 * a + B)))
          (A ^ 2 * ((2 * a + B) * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) /
            (2 * A * B * (2 * a + B))) u := by simpa [mul_assoc] using h2
      refine (h1.add h2').neg.congr_deriv ?_
      field_simp [hA.ne', hB.ne', h2aB, h2amB]
  have hX1 : ∀ u v : ℝ, coordPartial 1 (thm38Case1 A B a) (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.sinh (2 * a * v) / B,
        (Real.exp ((2 * a - B) * u) * Real.sinh ((2 * a - B) * v) -
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) / (2 * A * B),
        -((Real.exp ((2 * a - B) * u) * Real.cosh ((2 * a - B) * v) +
          A ^ 2 * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) / (2 * A * B))] := by
    intro u v
    apply hasDerivAt_uvVec_one_coordPartial
    rw [hasDerivAt_pi]; intro k; simp only [hsplit, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ((hasDerivAt_exp_cosh_v (2 * a) u v).div_const (2 * a * B)).congr_deriv ?_
      field_simp [ha, hB.ne']
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 := (hasDerivAt_exp_cosh_v (2 * a - B) u v).div_const (2 * A * B * (2 * a - B))
      have h2 := ((hasDerivAt_exp_cosh_v (2 * a + B) u v).const_mul (A ^ 2)).div_const
        (2 * A * B * (2 * a + B))
      have h2' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp ((2 * a + B) * u) *
          Real.cosh ((2 * a + B) * t) / (2 * A * B * (2 * a + B)))
          (A ^ 2 * ((2 * a + B) * Real.exp ((2 * a + B) * u) * Real.sinh ((2 * a + B) * v)) /
            (2 * A * B * (2 * a + B))) v := by simpa [mul_assoc] using h2
      refine (h1.sub h2').congr_deriv ?_
      field_simp [hA.ne', hB.ne', h2aB, h2amB]
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 := (hasDerivAt_exp_sinh_v (2 * a - B) u v).div_const (2 * A * B * (2 * a - B))
      have h2 := ((hasDerivAt_exp_sinh_v (2 * a + B) u v).const_mul (A ^ 2)).div_const
        (2 * A * B * (2 * a + B))
      have h2' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp ((2 * a + B) * u) *
          Real.sinh ((2 * a + B) * t) / (2 * A * B * (2 * a + B)))
          (A ^ 2 * ((2 * a + B) * Real.exp ((2 * a + B) * u) * Real.cosh ((2 * a + B) * v)) /
            (2 * A * B * (2 * a + B))) v := by simpa [mul_assoc] using h2
      refine (h1.add h2').neg.congr_deriv ?_
      field_simp [hA.ne', hB.ne', h2aB, h2amB]
  obtain ⟨hff, htw⟩ := thm38_weierstrass_to_hasTwistOn hA hB hX_cd hX0 hX1
  refine ⟨fun u ↦ ?_, fun p ↦ ?_, htw⟩
  · ext k; rw [hsplit, timelikePosBaseCurveGen_def, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.cosh_zero, mul_one]
      field_simp [hA.ne', hB.ne', h2aB, h2amB]; ring
    · simp
  · rw [hff p]
    congr 1
    rw [paperConformalFactor_neg_eq hA.ne' hB.ne' (p 0)]
    have h1 : Real.exp ((4 * a - 2 * B) * p 0) =
        Real.exp (2 * a * p 0) ^ 2 * (Real.exp (B * p 0) ^ 2)⁻¹ := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    have heB : Real.exp (B * p 0) ≠ 0 := (Real.exp_pos _).ne'
    rw [h1]
    field_simp [hA.ne', hB.ne', heB]; ring

/-- Theorem 3.8 Case 2 (`B = 2a`, `a > 0`): base curve match, first fundamental form, `HasTwistOn`,
and zero mean curvature on any open rectangle `I × J ⊆ ℝ²`. -/
theorem thm38Case2_properties {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    let g : SplitComplex ℝ → SplitComplex ℝ :=
      fun w ↦ QuadraticAlgebra.C A * splitExp ((2 * a : ℝ) • w)
    let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ minkowski3MetricMat.mulVec (timelikeStereoNormal g p)
    let ρ : ℝ → ℝ := paperConformalFactor (-1) a A (2 * a)
    (∀ u : ℝ, thm38Case2 A a (uvVec u 0) = timelikePosBaseCurvePos A a u) ∧
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm38Case2 A a) p =
      ((A ^ 2 * Real.exp (4 * a * p 0) + 1) ^ 2 / (16 * a ^ 2 * A ^ 2)) •
        Matrix.diagonal ![1, -1]) ∧
    ∀ {I J : Set ℝ}, IsOpenInterval I → IsOpenInterval J →
      HasTwistOn (thm38Case2 A a) N I J ρ 1 (-1) (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2)
        (fun u ↦ -(Real.exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm38Case2 A a) N p = 0 := by
  intro g N ρ
  have h2a : 0 < 2 * a := by positivity
  have hX_cd : ContDiff ℝ 3 (thm38Case2 A a) := by
    rw [funext (thm38Case2_def A a), contDiff_pi]
    intro k; fin_cases k
    · exact (((contDiff_exp_coord 0 (2 * a)).mul (contDiff_cosh_coord 1 (2 * a))).div_const _).of_le
        (by simp)
    · exact (((contDiff_const.mul (contDiff_fin2_proj 0)).sub
        ((contDiff_const.mul (contDiff_exp_coord 0 (4 * a))).mul
          (contDiff_cosh_coord 1 (4 * a)))).div_const _).of_le (by simp)
    · exact (((((contDiff_const.mul (contDiff_exp_coord 0 (4 * a))).mul
          (contDiff_sinh_coord 1 (4 * a))).add
        (contDiff_const.mul (contDiff_fin2_proj 1))).div_const _).neg).of_le (by simp)
  have hX0 : ∀ u v : ℝ, coordPartial 0 (thm38Case2 A a) (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.cosh (2 * a * v) / (2 * a),
        (Real.exp ((2 * a - 2 * a) * u) * Real.cosh ((2 * a - 2 * a) * v) -
          A ^ 2 * Real.exp ((2 * a + 2 * a) * u) * Real.cosh ((2 * a + 2 * a) * v)) /
          (2 * A * (2 * a)),
        -((Real.exp ((2 * a - 2 * a) * u) * Real.sinh ((2 * a - 2 * a) * v) +
          A ^ 2 * Real.exp ((2 * a + 2 * a) * u) * Real.sinh ((2 * a + 2 * a) * v)) /
          (2 * A * (2 * a)))] := by
    intro u v
    apply hasDerivAt_uvVec_zero_coordPartial
    rw [hasDerivAt_pi]; intro k; simp only [thm38Case2_def, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ((hasDerivAt_exp_cosh_u (2 * a) v u).div_const (4 * a ^ 2)).congr_deriv ?_
      field_simp [ha.ne']; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 := (hasDerivAt_id' u).const_mul (4 * a)
      have h2 := (hasDerivAt_exp_cosh_u (4 * a) v u).const_mul (A ^ 2)
      have h2' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp (4 * a * t) * Real.cosh (4 * a * v))
          (A ^ 2 * (4 * a * Real.exp (4 * a * u) * Real.cosh (4 * a * v))) u := by
        simpa [mul_assoc] using h2
      refine ((h1.sub h2').div_const (16 * a ^ 2 * A)).congr_deriv ?_
      have h4a : 2 * a + 2 * a = 4 * a := by ring
      rw [sub_self, zero_mul, zero_mul, Real.exp_zero, Real.cosh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 := (hasDerivAt_exp_sinh_u (4 * a) v u).const_mul (A ^ 2)
      have h1' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp (4 * a * t) * Real.sinh (4 * a * v))
          (A ^ 2 * (4 * a * Real.exp (4 * a * u) * Real.sinh (4 * a * v))) u := by
        simpa [mul_assoc] using h1
      refine (((h1'.add_const (4 * a * v)).div_const (16 * a ^ 2 * A)).neg).congr_deriv ?_
      have h4a : 2 * a + 2 * a = 4 * a := by ring
      rw [sub_self, zero_mul, zero_mul, Real.exp_zero, Real.sinh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
  have hX1 : ∀ u v : ℝ, coordPartial 1 (thm38Case2 A a) (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.sinh (2 * a * v) / (2 * a),
        (Real.exp ((2 * a - 2 * a) * u) * Real.sinh ((2 * a - 2 * a) * v) -
          A ^ 2 * Real.exp ((2 * a + 2 * a) * u) * Real.sinh ((2 * a + 2 * a) * v)) /
          (2 * A * (2 * a)),
        -((Real.exp ((2 * a - 2 * a) * u) * Real.cosh ((2 * a - 2 * a) * v) +
          A ^ 2 * Real.exp ((2 * a + 2 * a) * u) * Real.cosh ((2 * a + 2 * a) * v)) /
          (2 * A * (2 * a)))] := by
    intro u v
    apply hasDerivAt_uvVec_one_coordPartial
    rw [hasDerivAt_pi]; intro k; simp only [thm38Case2_def, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ((hasDerivAt_exp_cosh_v (2 * a) u v).div_const (4 * a ^ 2)).congr_deriv ?_
      field_simp [ha.ne']; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have h2 := (hasDerivAt_exp_cosh_v (4 * a) u v).const_mul (A ^ 2)
      have h2' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp (4 * a * u) * Real.cosh (4 * a * t))
          (A ^ 2 * (4 * a * Real.exp (4 * a * u) * Real.sinh (4 * a * v))) v := by
        simpa [mul_assoc] using h2
      refine ((h2'.const_sub (4 * a * u)).div_const (16 * a ^ 2 * A)).congr_deriv ?_
      have h4a : 2 * a + 2 * a = 4 * a := by ring
      rw [sub_self, zero_mul, zero_mul, Real.exp_zero, Real.sinh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 := (hasDerivAt_exp_sinh_v (4 * a) u v).const_mul (A ^ 2)
      have h1' : HasDerivAt (fun t ↦ A ^ 2 * Real.exp (4 * a * u) * Real.sinh (4 * a * t))
          (A ^ 2 * (4 * a * Real.exp (4 * a * u) * Real.cosh (4 * a * v))) v := by
        simpa [mul_assoc] using h1
      have h2 := (hasDerivAt_id' v).const_mul (4 * a)
      refine (((h1'.add h2).div_const (16 * a ^ 2 * A)).neg).congr_deriv ?_
      have h4a : 2 * a + 2 * a = 4 * a := by ring
      rw [sub_self, zero_mul, zero_mul, Real.exp_zero, Real.cosh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
  obtain ⟨hff, htw⟩ := thm38_weierstrass_to_hasTwistOn hA h2a hX_cd hX0 hX1
  refine ⟨fun u ↦ ?_, fun p ↦ ?_, htw⟩
  · ext k; rw [thm38Case2_def, timelikePosBaseCurvePos_def, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.cosh_zero, mul_one]
      field_simp [hA.ne', ha.ne']; ring
    · simp
  · rw [hff p]
    congr 1
    rw [paperConformalFactor_neg_eq hA.ne' h2a.ne' (p 0)]
    have h4 : 2 * (2 * a) * p 0 = 4 * a * p 0 := by ring
    have he : Real.exp (2 * a * p 0) ≠ 0 := (Real.exp_pos _).ne'
    rw [h4]
    field_simp [hA.ne', ha.ne', he]; ring

/-- Theorem 3.8 Case 3 (`B = -2a`, `a < 0`): base curve match, first fundamental form, `HasTwistOn`,
and zero mean curvature on any open rectangle `I × J ⊆ ℝ²`. -/
theorem thm38Case3_properties {A a : ℝ} (hA : 0 < A) (ha : a < 0) :
    let g : SplitComplex ℝ → SplitComplex ℝ :=
      fun w ↦ QuadraticAlgebra.C A * splitExp ((-2 * a : ℝ) • w)
    let N : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ minkowski3MetricMat.mulVec (timelikeStereoNormal g p)
    let ρ : ℝ → ℝ := paperConformalFactor (-1) a A (-2 * a)
    (∀ u : ℝ, thm38Case3 A a (uvVec u 0) = timelikePosBaseCurveNeg A a u) ∧
    (∀ p : Fin 2 → ℝ, firstFundForm minkowski3Sign (thm38Case3 A a) p =
      ((A ^ 2 + Real.exp (4 * a * p 0)) ^ 2 / (16 * a ^ 2 * A ^ 2)) •
        Matrix.diagonal ![1, -1]) ∧
    ∀ {I J : Set ℝ}, IsOpenInterval I → IsOpenInterval J →
      HasTwistOn (thm38Case3 A a) N I J ρ 1 (-1) (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2)
        (fun u ↦ -(Real.exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm38Case3 A a) N p = 0 := by
  intro g N ρ
  have hm2a : 0 < -2 * a := by linarith
  have hX_cd : ContDiff ℝ 3 (thm38Case3 A a) := by
    rw [funext (thm38Case3_def A a), contDiff_pi]
    intro k; fin_cases k
    · exact ((((contDiff_exp_coord 0 (2 * a)).mul
        (contDiff_cosh_coord 1 (2 * a))).div_const _).neg).of_le (by simp)
    · exact (((contDiff_const.mul (contDiff_fin2_proj 0)).sub
        ((contDiff_exp_coord 0 (4 * a)).mul (contDiff_cosh_coord 1 (4 * a)))).div_const _).of_le
        (by simp)
    · exact (((contDiff_const.mul (contDiff_fin2_proj 1)).add
        ((contDiff_exp_coord 0 (4 * a)).mul (contDiff_sinh_coord 1 (4 * a)))).div_const _).of_le
        (by simp)
  have hX0 : ∀ u v : ℝ, coordPartial 0 (thm38Case3 A a) (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.cosh (2 * a * v) / (-2 * a),
        (Real.exp ((2 * a - -2 * a) * u) * Real.cosh ((2 * a - -2 * a) * v) -
          A ^ 2 * Real.exp ((2 * a + -2 * a) * u) * Real.cosh ((2 * a + -2 * a) * v)) /
          (2 * A * (-2 * a)),
        -((Real.exp ((2 * a - -2 * a) * u) * Real.sinh ((2 * a - -2 * a) * v) +
          A ^ 2 * Real.exp ((2 * a + -2 * a) * u) * Real.sinh ((2 * a + -2 * a) * v)) /
          (2 * A * (-2 * a)))] := by
    intro u v
    apply hasDerivAt_uvVec_zero_coordPartial
    rw [hasDerivAt_pi]; intro k; simp only [thm38Case3_def, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine (((hasDerivAt_exp_cosh_u (2 * a) v u).div_const (4 * a ^ 2)).neg).congr_deriv ?_
      field_simp [ha.ne']; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 := (hasDerivAt_id' u).const_mul (4 * a * A ^ 2)
      have h2 := hasDerivAt_exp_cosh_u (4 * a) v u
      refine ((h1.sub h2).div_const (16 * a ^ 2 * A)).congr_deriv ?_
      have h0 : 2 * a + -2 * a = 0 := by ring
      have h4a : 2 * a - -2 * a = 4 * a := by ring
      rw [h0, zero_mul, zero_mul, Real.exp_zero, Real.cosh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h2 := hasDerivAt_exp_sinh_u (4 * a) v u
      refine ((h2.const_add (4 * a * A ^ 2 * v)).div_const (16 * a ^ 2 * A)).congr_deriv ?_
      have h0 : 2 * a + -2 * a = 0 := by ring
      have h4a : 2 * a - -2 * a = 4 * a := by ring
      rw [h0, zero_mul, zero_mul, Real.exp_zero, Real.sinh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
  have hX1 : ∀ u v : ℝ, coordPartial 1 (thm38Case3 A a) (uvVec u v) =
      ![Real.exp (2 * a * u) * Real.sinh (2 * a * v) / (-2 * a),
        (Real.exp ((2 * a - -2 * a) * u) * Real.sinh ((2 * a - -2 * a) * v) -
          A ^ 2 * Real.exp ((2 * a + -2 * a) * u) * Real.sinh ((2 * a + -2 * a) * v)) /
          (2 * A * (-2 * a)),
        -((Real.exp ((2 * a - -2 * a) * u) * Real.cosh ((2 * a - -2 * a) * v) +
          A ^ 2 * Real.exp ((2 * a + -2 * a) * u) * Real.cosh ((2 * a + -2 * a) * v)) /
          (2 * A * (-2 * a)))] := by
    intro u v
    apply hasDerivAt_uvVec_one_coordPartial
    rw [hasDerivAt_pi]; intro k; simp only [thm38Case3_def, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine (((hasDerivAt_exp_cosh_v (2 * a) u v).div_const (4 * a ^ 2)).neg).congr_deriv ?_
      field_simp [ha.ne']; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have h2 := hasDerivAt_exp_cosh_v (4 * a) u v
      refine ((h2.const_sub (4 * a * A ^ 2 * u)).div_const (16 * a ^ 2 * A)).congr_deriv ?_
      have h0 : 2 * a + -2 * a = 0 := by ring
      have h4a : 2 * a - -2 * a = 4 * a := by ring
      rw [h0, zero_mul, zero_mul, Real.exp_zero, Real.sinh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h1 := (hasDerivAt_id' v).const_mul (4 * a * A ^ 2)
      have h2 := hasDerivAt_exp_sinh_v (4 * a) u v
      refine ((h1.add h2).div_const (16 * a ^ 2 * A)).congr_deriv ?_
      have h0 : 2 * a + -2 * a = 0 := by ring
      have h4a : 2 * a - -2 * a = 4 * a := by ring
      rw [h0, zero_mul, zero_mul, Real.exp_zero, Real.cosh_zero, h4a]
      field_simp [hA.ne', ha.ne']; ring
  obtain ⟨hff, htw⟩ := thm38_weierstrass_to_hasTwistOn hA hm2a hX_cd hX0 hX1
  refine ⟨fun u ↦ ?_, fun p ↦ ?_, htw⟩
  · ext k; rw [thm38Case3_def, timelikePosBaseCurveNeg_def, uvVec_def]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.cosh_zero, mul_one]
      field_simp [hA.ne', ha.ne']; ring
    · simp
  · rw [hff p]
    congr 1
    rw [paperConformalFactor_neg_eq hA.ne' hm2a.ne' (p 0)]
    have hneg : Real.exp (-2 * a * p 0) = (Real.exp (2 * a * p 0))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h4 : Real.exp (2 * (-2 * a) * p 0) = (Real.exp (4 * a * p 0))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hsq : Real.exp (2 * a * p 0) ^ 2 = Real.exp (4 * a * p 0) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * a * p 0) ≠ 0 := (Real.exp_pos _).ne'
    rw [hneg, h4, ← hsq]
    field_simp [hA.ne', ha.ne', he2]; ring

/-- Match of Theorem 3.8 Case 1 at `A = B = a = 1` with the timelike Enneper surface `\eqref{ent}`
up to homothety by `2` and the Lorentzian reflection `J = diag(1, 1, -1)`. -/
theorem thm38Case1_enneper_match :
    IsLorentzOrthogonal minkowski3MetricMat ∧
      ∀ p : Fin 2 → ℝ,
        (2 : ℝ) • minkowski3MetricMat.mulVec (thm38Case1 1 1 1 p) = timelikeEnneper p := by
  refine ⟨isLorentzOrthogonal_minkowski3MetricMat, fun p ↦ ?_⟩
  ext k
  rw [Pi.smul_apply, smul_eq_mul, minkowski3MetricMat_def, Matrix.mulVec_diagonal,
    thm38Case1_def, timelikeEnneper_def]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp only [minkowski3Sign_zero, one_mul, Matrix.cons_val_zero]; ring
  · simp only [minkowski3Sign_one, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [minkowski3Sign_two, neg_mul, one_mul, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring

end Theorem38Models

/-! ### 4. Complete Unconditional Classification (Theorem 3.8) -/

section Theorem38Classification

private lemma hasTwistOn_congr_data {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ₁ ρ₂ α₁ α₂ l₁ l₁' l₂ l₂' : ℝ → ℝ} {δ ε : ℝ}
    (h : HasTwistOn X N I J ρ₁ δ ε α₁ l₁ l₂)
    (hρ_cd : ContDiffOn ℝ 2 ρ₂ I) (hρ_eq : ∀ u ∈ I, ρ₁ u = ρ₂ u)
    (hα_cd : ContDiff ℝ ∞ α₂) (hα_eq : ∀ v ∈ J, α₁ v = α₂ v)
    (hl1_eq : ∀ u ∈ I, l₁ u = l₁' u) (hl2_eq : ∀ u ∈ I, l₂ u = l₂' u) :
    HasTwistOn X N I J ρ₂ δ ε α₂ l₁' l₂' := by
  refine ⟨⟨h.isIntrinsicRotational.isOpenInterval_left,
      h.isIntrinsicRotational.isOpenInterval_right,
      h.isIntrinsicRotational.contDiffOn_X, hρ_cd,
      fun u hu ↦ by rw [← hρ_eq u hu]; exact h.isIntrinsicRotational.rho_pos hu,
      h.isIntrinsicRotational.delta_sq_eq_one, h.isIntrinsicRotational.eps_sq_eq_one,
      h.isIntrinsicRotational.not_both_neg_one, fun p hp ↦ ?_⟩,
    fun p hp ↦ h.isUnitNormalAt hp, h.contDiffOn_N, hα_cd, fun p hp ↦ ?_⟩
  · rw [← hρ_eq (p 0) hp.1]; exact h.isIntrinsicRotational.firstFundForm_eq hp
  · rw [h.shapeOp_eq hp, hα_eq (p 1) hp.2, hl1_eq (p 0) hp.1, hl2_eq (p 0) hp.1]

/-- Complete unconditional classification (Theorem 3.8 `\label{t38}`): every timelike `(1, -1)`
intrinsic rotational ZMC surface with linear twist `α(v) = a v` (`a ≠ 0`) and no open umbilic set
is homothetically Lorentz-congruent on `rectDomain I J` to `thm38Case1 A B a`, `thm38Case2 A a`,
or `thm38Case3 A a` for some `A > 0, B > 0`. -/
theorem thm38_timelike_pos_classification {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ lam1 lam2 : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : HasTwistOn X N I J ρ 1 (-1) (fun v ↦ a * v) lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) :
    ∃ s : ℝ, 0 < s ∧ ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
      ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ),
      IsLorentzOrthogonal Q ∧
      ((B ≠ 2 * a ∧ B ≠ -2 * a ∧
          ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (thm38Case1 A B a p) + c₀) ∨
        (B = 2 * a ∧
          ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (thm38Case2 A a p) + c₀) ∨
        (B = -2 * a ∧
          ∀ p ∈ rectDomain I J, X p = s • Q.mulVec (thm38Case3 A a p) + c₀)) := by
  obtain ⟨b, hb_ne, hlam1, hlam2, hode⟩ :=
    corollary_principalCurv_and_conformalODE_of_cmc_linear h humb (H := 0) (a := a) (c := 0) hH
      (fun v _ ↦ by ring)
  set N₁ : (Fin 2 → ℝ) → Fin 3 → ℝ := if 0 < b then N else -N
  have htw₁ : HasTwistOn X N₁ I J ρ 1 (-1) (fun v ↦ a * v)
      (fun u ↦ |b| / ρ u ^ 2 * Real.exp (2 * a * u))
      (fun u ↦ -(|b| / ρ u ^ 2 * Real.exp (2 * a * u))) := by
    by_cases hbp : 0 < b
    · have hN₁ : N₁ = N := by simp [N₁, hbp]
      rw [hN₁, abs_of_pos hbp]
      refine hasTwistOn_congr_data h h.isIntrinsicRotational.contDiffOn_rho (fun _ _ ↦ rfl)
        h.contDiff_alpha (fun _ _ ↦ rfl) ?_ ?_
      · intro u hu; rw [hlam1 u hu]; ring
      · intro u hu; rw [hlam2 u hu]; ring
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb_ne
      have hN₁ : N₁ = -N := by simp [N₁, hbp]
      rw [hN₁, abs_of_neg hbn]
      refine hasTwistOn_congr_data h.neg_normal h.isIntrinsicRotational.contDiffOn_rho
        (fun _ _ ↦ rfl) h.contDiff_alpha (fun _ _ ↦ rfl) ?_ ?_
      · intro u hu; rw [hlam1 u hu]; ring
      · intro u hu; rw [hlam2 u hu]; ring
  have habs_pos : 0 < |b| := abs_pos.mpr hb_ne
  have hs_pos : 0 < |b|⁻¹ := inv_pos.mpr habs_pos
  have htw_s := htw₁.homothety hs_pos
  let ρs : ℝ → ℝ := fun u ↦ |b|⁻¹ * ρ u
  have hode_s : IsConformalFactorODESolOn (-1) a ρs I := by
    refine ⟨contDiffOn_const.mul h.isIntrinsicRotational.contDiffOn_rho,
      fun u hu ↦ mul_pos hs_pos (h.isIntrinsicRotational.rho_pos hu), fun u hu ↦ ?_⟩
    have hd1 : ∀ x : ℝ, deriv ρs x = |b|⁻¹ * deriv ρ x := fun x ↦ deriv_const_mul_field |b|⁻¹
    have hd2 : deriv (deriv ρs) u = |b|⁻¹ * deriv (deriv ρ) u := by
      rw [show deriv ρs = fun x ↦ |b|⁻¹ * deriv ρ x from funext hd1]
      exact deriv_const_mul_field |b|⁻¹
    rw [hd1 u, hd2]
    have hode_u := hode u hu
    have hsq : |b| ^ 2 = b ^ 2 := sq_abs b
    have hinv_sq : (|b|⁻¹) ^ 2 * b ^ 2 = 1 := by
      rw [inv_pow, ← hsq, inv_mul_cancel₀ (pow_ne_zero 2 habs_pos.ne')]
    calc (|b|⁻¹ * ρ u) * (|b|⁻¹ * deriv (deriv ρ) u) - (|b|⁻¹ * deriv ρ u) ^ 2 +
          -1 * Real.exp (4 * a * u)
        = (|b|⁻¹) ^ 2 * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) - Real.exp (4 * a * u) := by ring
      _ = (|b|⁻¹) ^ 2 * (b ^ 2 * Real.exp (4 * a * u)) - Real.exp (4 * a * u) := by
            linear_combination (|b|⁻¹) ^ 2 * hode_u
      _ = ((|b|⁻¹) ^ 2 * b ^ 2 - 1) * Real.exp (4 * a * u) := by ring
      _ = 0 := by rw [hinv_sq, sub_self, zero_mul]
  obtain ⟨A, hA, B, hB, hρs_eq⟩ :=
    h.isIntrinsicRotational.isOpenInterval_left.conformalFactorODE_neg_classification hode_s
  let ρ_mod : ℝ → ℝ := paperConformalFactor (-1) a A B
  have htw_match : HasTwistOn (fun p ↦ |b|⁻¹ • X p) N₁ I J ρ_mod 1 (-1) (fun v ↦ a * v)
      (fun u ↦ Real.exp (2 * a * u) / ρ_mod u ^ 2)
      (fun u ↦ -(Real.exp (2 * a * u) / ρ_mod u ^ 2)) := by
    refine hasTwistOn_congr_data htw_s
      ((contDiff_paperConformalFactor (-1) a A B).of_le (by simp)).contDiffOn hρs_eq
      htw_s.contDiff_alpha (fun _ _ ↦ rfl) ?_ ?_
    · intro u hu
      have hρu : ρs u = ρ_mod u := hρs_eq u hu
      dsimp only [ρs] at hρu
      rw [← hρu]; field_simp [habs_pos.ne', (h.isIntrinsicRotational.rho_pos hu).ne']
    · intro u hu
      have hρu : ρs u = ρ_mod u := hρs_eq u hu
      dsimp only [ρs] at hρu
      rw [← hρu]; field_simp [habs_pos.ne', (h.isIntrinsicRotational.rho_pos hu).ne']
  have hI := h.isIntrinsicRotational.isOpenInterval_left
  have hJ := h.isIntrinsicRotational.isOpenInterval_right
  by_cases hBpos : B = 2 * a
  · subst hBpos
    have ha_pos : 0 < a := by linarith
    have hmod := ((thm38Case2_properties hA ha_pos).2.2 hI hJ).1
    obtain ⟨Q, c₀, hQ, hYX, _⟩ := hasTwistOn_congruence hmod htw_match
    refine ⟨|b|, habs_pos, A, hA, 2 * a, hB, Q, |b| • c₀, hQ, Or.inr (Or.inl ⟨rfl, fun p hp ↦ ?_⟩)⟩
    have h1 := congrArg (fun v ↦ |b| • v) (hYX p hp)
    simpa [smul_smul, mul_inv_cancel₀ habs_pos.ne', smul_add] using h1
  · by_cases hBneg : B = -2 * a
    · subst hBneg
      have ha_neg : a < 0 := by linarith
      have hmod := ((thm38Case3_properties hA ha_neg).2.2 hI hJ).1
      obtain ⟨Q, c₀, hQ, hYX, _⟩ := hasTwistOn_congruence hmod htw_match
      refine ⟨|b|, habs_pos, A, hA, -2 * a, hB, Q, |b| • c₀, hQ,
        Or.inr (Or.inr ⟨rfl, fun p hp ↦ ?_⟩)⟩
      have h1 := congrArg (fun v ↦ |b| • v) (hYX p hp)
      simpa [smul_smul, mul_inv_cancel₀ habs_pos.ne', smul_add] using h1
    · have hmod := ((thm38Case1_properties hA hB ha hBpos hBneg).2.2 hI hJ).1
      obtain ⟨Q, c₀, hQ, hYX, _⟩ := hasTwistOn_congruence hmod htw_match
      refine ⟨|b|, habs_pos, A, hA, B, hB, Q, |b| • c₀, hQ,
        Or.inl ⟨hBpos, hBneg, fun p hp ↦ ?_⟩⟩
      have h1 := congrArg (fun v ↦ |b| • v) (hYX p hp)
      simpa [smul_smul, mul_inv_cancel₀ habs_pos.ne', smul_add] using h1

/-- Full Theorem 3.8 classification starting from an arbitrary smooth non-constant twist function
`α`: via `main_twist_cmc_and_linear` and `exists_associateTimelike_zero_shift`, `α(v) = a v + c`
with `a ≠ 0`, and the zero-shift timelike associate surface `Y` is homothetically Lorentz-congruent
to one of the three Theorem 3.8 models. -/
theorem thm38_timelike_pos_classification_from_tmain {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ}
    (h : HasTwistOn X N I J ρ 1 (-1) α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hα_nonconst : ¬∃ c : ℝ, ∀ v ∈ J, α v = c) :
    ∃ a c : ℝ, a ≠ 0 ∧ (∀ v ∈ J, α v = a * v + c) ∧
      ∃ (Xstar Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ),
        let Y := associateTimelike X Xstar (-2 * c)
        ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J, coordPartial 0 Xstar p = coordPartial 1 X p ∧
          coordPartial 1 Xstar p = coordPartial 0 X p) ∧
        ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J, coordPartial 0 Ystar p = coordPartial 1 Y p ∧
          coordPartial 1 Ystar p = coordPartial 0 Y p) ∧
        X = associateTimelike Y Ystar (2 * c) ∧
        ∃ s : ℝ, 0 < s ∧ ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧
          ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ),
          IsLorentzOrthogonal Q ∧
          ((B ≠ 2 * a ∧ B ≠ -2 * a ∧
              ∀ p ∈ rectDomain I J, Y p = s • Q.mulVec (thm38Case1 A B a p) + c₀) ∨
            (B = 2 * a ∧
              ∀ p ∈ rectDomain I J, Y p = s • Q.mulVec (thm38Case2 A a p) + c₀) ∨
            (B = -2 * a ∧
              ∀ p ∈ rectDomain I J, Y p = s • Q.mulVec (thm38Case3 A a p) + c₀)) := by
  have hα_nz : ∃ v ∈ J, α v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hα_nonconst ⟨0, hall⟩
  obtain ⟨_, a, c, hα_lin⟩ := main_twist_cmc_and_linear h humb hα_nz (by norm_num)
  have ha : a ≠ 0 := by
    intro h0; exact hα_nonconst ⟨c, fun v hv ↦ by simpa [h0] using hα_lin v hv⟩
  have h_lin : HasTwistOn X N I J ρ 1 (-1) (fun v ↦ a * v + c) lam1 lam2 :=
    hasTwistOn_congr_data h h.isIntrinsicRotational.contDiffOn_rho (fun _ _ ↦ rfl)
      ((contDiff_const.mul contDiff_id).add contDiff_const) hα_lin
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨Xstar, Ystar, hXs_cd, hXcr, hY_tw, hY_H, hYs_cd, hYcr, hXY⟩ :=
    exists_associateTimelike_zero_shift (by norm_num : (1 : ℝ) * (-1) = -1) h_lin hH
  obtain ⟨s, hs, A, hA, B, hB, Q, c₀, hQ, hcases⟩ :=
    thm38_timelike_pos_classification ha hY_tw hY_H humb
  exact ⟨a, c, ha, hα_lin, Xstar, Ystar, hXs_cd, hXcr, hYs_cd, hYcr, hXY, s, hs, A, hA, B, hB,
    Q, c₀, hQ, hcases⟩

end Theorem38Classification

end Papers.arxiv_2411_19499
