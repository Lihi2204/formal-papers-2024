module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical Lotka–Volterra Competition ODE System and Steady-State Stability

This module formalizes the two-species nondimensional Lotka–Volterra competition ODE system
`u' = u (1 - u - b₁ v)`, `v' = r v (1 - v - b₂ u)` and proves the complete classification and
linear/nonlinear stability analysis of its four steady states:

1. **Vector field, Jacobian, and Fréchet differentiability**: `lotkaVolterraField`,
   `lotkaVolterraJacobian`, and the exact Fréchet derivative theorem
   `hasFDerivAt_lotkaVolterraField`.
2. **Steady-state classification**: `coexistenceState`, verification of all four equilibria
   (`lotkaVolterraField_zero`, `lotkaVolterraField_one_zero`, `lotkaVolterraField_zero_one`,
   `lotkaVolterraField_coexistenceState`), and the exhaustive characterization
   `lotkaVolterraField_eq_zero_iff` when `r ≠ 0` and `b₁ * b₂ ≠ 1`.
3. **Stability and instability of the four steady states**:
   - Mutual extinction `(0, 0)`: unconditional non-Hurwitz instability
     (`not_isHurwitzStable_lotkaVolterraJacobian_zero`) and failure of local exponential decay
     via an explicit logistic trajectory (`not_localExpDecay_lotkaVolterraField_zero`).
   - Second-species extinction `(1, 0)`: Hurwitz stability iff `1 < b₂`
     (`isHurwitzStable_lotkaVolterraJacobian_one_zero_iff`), local exponential decay for `1 < b₂`
     (`exists_ball_localExpDecay_one_zero`), and a strictly positive eigenvalue for `b₂ < 1`
     (`exists_pos_eigenvalue_one_zero_of_lt_one`).
   - First-species extinction `(0, 1)`: Hurwitz stability iff `1 < b₁`
     (`isHurwitzStable_lotkaVolterraJacobian_zero_one_iff`), local exponential decay for `1 < b₁`
     (`exists_ball_localExpDecay_zero_one`), and a strictly positive eigenvalue for `b₁ < 1`
     (`exists_pos_eigenvalue_zero_one_of_lt_one`).
   - Coexistence `coexistenceState b₁ b₂`: strict positivity in weak and strong competition
     (`coexistenceState_pos_of_weak`, `coexistenceState_pos_of_strong`), Hurwitz stability and
     local exponential decay in weak competition
     (`isHurwitzStable_lotkaVolterraJacobian_coexistence_of_weak`,
     `exists_ball_localExpDecay_coexistence_of_weak`), bidirectional Hurwitz stability iff
     `b₁ < 1 ∧ b₂ < 1` on positive coexistence states
     (`isHurwitzStable_lotkaVolterraJacobian_coexistence_iff_of_pos`), positive-eigenvalue saddle
     instability in strong competition (`exists_pos_eigenvalue_coexistence_of_strong`), and concrete
     weak/strong competition parameter witnesses.

## Main declarations

* `Papers.arxiv_2411_00724.lotkaVolterraField`,
  `Papers.arxiv_2411_00724.lotkaVolterraField_def`,
  `Papers.arxiv_2411_00724.lotkaVolterraField_apply_zero`,
  `Papers.arxiv_2411_00724.lotkaVolterraField_apply_one`.
* `Papers.arxiv_2411_00724.lotkaVolterraJacobian`,
  `Papers.arxiv_2411_00724.lotkaVolterraJacobian_def`,
  `Papers.arxiv_2411_00724.lotkaVolterraJacobian_apply_zero_zero`,
  `Papers.arxiv_2411_00724.lotkaVolterraJacobian_apply_zero_one`,
  `Papers.arxiv_2411_00724.lotkaVolterraJacobian_apply_one_zero`,
  `Papers.arxiv_2411_00724.lotkaVolterraJacobian_apply_one_one`,
  `Papers.arxiv_2411_00724.hasFDerivAt_lotkaVolterraField`.
* `Papers.arxiv_2411_00724.coexistenceState`, `Papers.arxiv_2411_00724.coexistenceState_def`,
  `Papers.arxiv_2411_00724.coexistenceState_apply_zero`,
  `Papers.arxiv_2411_00724.coexistenceState_apply_one`.
* `Papers.arxiv_2411_00724.lotkaVolterraField_zero`,
  `Papers.arxiv_2411_00724.lotkaVolterraField_one_zero`,
  `Papers.arxiv_2411_00724.lotkaVolterraField_zero_one`,
  `Papers.arxiv_2411_00724.lotkaVolterraField_coexistenceState`,
  `Papers.arxiv_2411_00724.lotkaVolterraField_eq_zero_iff`.
* `Papers.arxiv_2411_00724.not_isHurwitzStable_lotkaVolterraJacobian_zero`,
  `Papers.arxiv_2411_00724.not_localExpDecay_lotkaVolterraField_zero`.
* `Papers.arxiv_2411_00724.isHurwitzStable_lotkaVolterraJacobian_one_zero_iff`,
  `Papers.arxiv_2411_00724.exists_ball_localExpDecay_one_zero`,
  `Papers.arxiv_2411_00724.exists_pos_eigenvalue_one_zero_of_lt_one`.
* `Papers.arxiv_2411_00724.isHurwitzStable_lotkaVolterraJacobian_zero_one_iff`,
  `Papers.arxiv_2411_00724.exists_ball_localExpDecay_zero_one`,
  `Papers.arxiv_2411_00724.exists_pos_eigenvalue_zero_one_of_lt_one`.
* `Papers.arxiv_2411_00724.coexistenceState_pos_of_weak`,
  `Papers.arxiv_2411_00724.coexistenceState_pos_of_strong`,
  `Papers.arxiv_2411_00724.isHurwitzStable_lotkaVolterraJacobian_coexistence_of_weak`,
  `Papers.arxiv_2411_00724.exists_ball_localExpDecay_coexistence_of_weak`,
  `Papers.arxiv_2411_00724.isHurwitzStable_lotkaVolterraJacobian_coexistence_iff_of_pos`,
  `Papers.arxiv_2411_00724.exists_pos_eigenvalue_coexistence_of_strong`,
  `Papers.arxiv_2411_00724.weakCompetition_witness`,
  `Papers.arxiv_2411_00724.strongCompetition_witness`.

## Source correspondence

- Source paper: `manuscript_arxiv.tex` (`arXiv:2411.00724v1`),
  Section 1 (lines 67–80):
  - Eq. `\eqref{LW}`: `lotkaVolterraField`, `lotkaVolterraJacobian`,
    `hasFDerivAt_lotkaVolterraField`.
  - Section 1 steady-state classification (lines 74–80): `coexistenceState`,
    `lotkaVolterraField_zero`, `lotkaVolterraField_one_zero`, `lotkaVolterraField_zero_one`,
    `lotkaVolterraField_coexistenceState`, `lotkaVolterraField_eq_zero_iff`,
    `not_isHurwitzStable_lotkaVolterraJacobian_zero`,
    `not_localExpDecay_lotkaVolterraField_zero`,
    `isHurwitzStable_lotkaVolterraJacobian_one_zero_iff`, `exists_ball_localExpDecay_one_zero`,
    `exists_pos_eigenvalue_one_zero_of_lt_one`,
    `isHurwitzStable_lotkaVolterraJacobian_zero_one_iff`, `exists_ball_localExpDecay_zero_one`,
    `exists_pos_eigenvalue_zero_one_of_lt_one`,
    `coexistenceState_pos_of_weak`, `coexistenceState_pos_of_strong`,
    `isHurwitzStable_lotkaVolterraJacobian_coexistence_of_weak`,
    `exists_ball_localExpDecay_coexistence_of_weak`,
    `isHurwitzStable_lotkaVolterraJacobian_coexistence_iff_of_pos`,
    `exists_pos_eigenvalue_coexistence_of_strong`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial Set Topology

namespace Papers.arxiv_2411_00724

/-! ### 1. Vector Field, Jacobian, and Fréchet Differentiability -/

/-- The **Lotka–Volterra competition vector field**
`x ↦ ![x 0 * (1 - x 0 - b₁ * x 1), r * x 1 * (1 - x 1 - b₂ * x 0)]` on `Fin 2 → ℝ`. -/
def lotkaVolterraField (r b₁ b₂ : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x ↦ ![x 0 * (1 - x 0 - b₁ * x 1), r * x 1 * (1 - x 1 - b₂ * x 0)]

/-- Definitional expansion of `Papers.arxiv_2411_00724.lotkaVolterraField`. -/
theorem lotkaVolterraField_def (r b₁ b₂ : ℝ) (x : Fin 2 → ℝ) :
    lotkaVolterraField r b₁ b₂ x =
      ![x 0 * (1 - x 0 - b₁ * x 1), r * x 1 * (1 - x 1 - b₂ * x 0)] := rfl

@[simp, grind =]
theorem lotkaVolterraField_apply_zero (r b₁ b₂ : ℝ) (x : Fin 2 → ℝ) :
    lotkaVolterraField r b₁ b₂ x 0 = x 0 * (1 - x 0 - b₁ * x 1) := rfl

@[simp, grind =]
theorem lotkaVolterraField_apply_one (r b₁ b₂ : ℝ) (x : Fin 2 → ℝ) :
    lotkaVolterraField r b₁ b₂ x 1 = r * x 1 * (1 - x 1 - b₂ * x 0) := rfl

/-- The **Jacobian matrix** of `lotkaVolterraField r b₁ b₂` at `(u, v)`. -/
def lotkaVolterraJacobian (r b₁ b₂ u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - 2 * u - b₁ * v
    | 0, 1 => -b₁ * u
    | 1, 0 => -r * b₂ * v
    | 1, 1 => r * (1 - 2 * v - b₂ * u)

/-- Definitional expansion of `Papers.arxiv_2411_00724.lotkaVolterraJacobian`. -/
theorem lotkaVolterraJacobian_def (r b₁ b₂ u v : ℝ) :
    lotkaVolterraJacobian r b₁ b₂ u v =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - 2 * u - b₁ * v
        | 0, 1 => -b₁ * u
        | 1, 0 => -r * b₂ * v
        | 1, 1 => r * (1 - 2 * v - b₂ * u) := rfl

@[simp, grind =]
theorem lotkaVolterraJacobian_apply_zero_zero (r b₁ b₂ u v : ℝ) :
    lotkaVolterraJacobian r b₁ b₂ u v 0 0 = 1 - 2 * u - b₁ * v := rfl

@[simp, grind =]
theorem lotkaVolterraJacobian_apply_zero_one (r b₁ b₂ u v : ℝ) :
    lotkaVolterraJacobian r b₁ b₂ u v 0 1 = -b₁ * u := rfl

@[simp, grind =]
theorem lotkaVolterraJacobian_apply_one_zero (r b₁ b₂ u v : ℝ) :
    lotkaVolterraJacobian r b₁ b₂ u v 1 0 = -r * b₂ * v := rfl

@[simp, grind =]
theorem lotkaVolterraJacobian_apply_one_one (r b₁ b₂ u v : ℝ) :
    lotkaVolterraJacobian r b₁ b₂ u v 1 1 = r * (1 - 2 * v - b₂ * u) := rfl

/-- The Lotka–Volterra vector field `lotkaVolterraField r b₁ b₂` is Fréchet differentiable at every
`x : Fin 2 → ℝ` with derivative given by `lotkaVolterraJacobian r b₁ b₂ (x 0) (x 1)`. -/
theorem hasFDerivAt_lotkaVolterraField (r b₁ b₂ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (lotkaVolterraField r b₁ b₂)
      (LinearMap.toContinuousLinearMap
        (lotkaVolterraJacobian r b₁ b₂ (x 0) (x 1)).mulVecLin) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) p₁ x := p₁.hasFDerivAt
  have hlin₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 1 - y 0 - b₁ * y 1)
      ((-p₀) - b₁ • p₁) x :=
    (((hasFDerivAt_const (1 : ℝ) x).sub hp₀).sub (hp₁.const_mul b₁)).congr_fderiv
      (by ext v; simp [p₀, p₁])
  have hlin₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 1 - y 1 - b₂ * y 0)
      ((-p₁) - b₂ • p₀) x :=
    (((hasFDerivAt_const (1 : ℝ) x).sub hp₁).sub (hp₀.const_mul b₂)).congr_fderiv
      (by ext v; simp [p₀, p₁])
  have h₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ lotkaVolterraField r b₁ b₂ y 0)
      (p₀.comp (LinearMap.toContinuousLinearMap
        (lotkaVolterraJacobian r b₁ b₂ (x 0) (x 1)).mulVecLin)) x := by
    have hm := hp₀.mul hlin₀
    refine hm.congr_fderiv ?_
    ext v
    simp [p₀, p₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ lotkaVolterraField r b₁ b₂ y 1)
      (p₁.comp (LinearMap.toContinuousLinearMap
        (lotkaVolterraJacobian r b₁ b₂ (x 0) (x 1)).mulVecLin)) x := by
    have hm := (hp₁.const_mul r).mul hlin₁
    refine hm.congr_fderiv ?_
    ext v
    simp [p₀, p₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁

/-! ### 2. Steady-State Classification -/

/-- The **coexistence steady state**
`![(b₁ - 1) / (b₁ * b₂ - 1), (b₂ - 1) / (b₁ * b₂ - 1)]` of the Lotka–Volterra competition ODE. -/
noncomputable def coexistenceState (b₁ b₂ : ℝ) : Fin 2 → ℝ :=
  ![(b₁ - 1) / (b₁ * b₂ - 1), (b₂ - 1) / (b₁ * b₂ - 1)]

/-- Definitional expansion of `Papers.arxiv_2411_00724.coexistenceState`. -/
theorem coexistenceState_def (b₁ b₂ : ℝ) :
    coexistenceState b₁ b₂ = ![(b₁ - 1) / (b₁ * b₂ - 1), (b₂ - 1) / (b₁ * b₂ - 1)] := rfl

@[simp, grind =]
theorem coexistenceState_apply_zero (b₁ b₂ : ℝ) :
    coexistenceState b₁ b₂ 0 = (b₁ - 1) / (b₁ * b₂ - 1) := rfl

@[simp, grind =]
theorem coexistenceState_apply_one (b₁ b₂ : ℝ) :
    coexistenceState b₁ b₂ 1 = (b₂ - 1) / (b₁ * b₂ - 1) := rfl

/-- The origin `(0, 0)` is an equilibrium of `lotkaVolterraField r b₁ b₂`. -/
@[simp]
theorem lotkaVolterraField_zero (r b₁ b₂ : ℝ) : lotkaVolterraField r b₁ b₂ 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The boundary state `(1, 0)` is an equilibrium of `lotkaVolterraField r b₁ b₂`. -/
@[simp]
theorem lotkaVolterraField_one_zero (r b₁ b₂ : ℝ) :
    lotkaVolterraField r b₁ b₂ ![1, 0] = 0 := by
  ext i
  fin_cases i <;> simp

/-- The boundary state `(0, 1)` is an equilibrium of `lotkaVolterraField r b₁ b₂`. -/
@[simp]
theorem lotkaVolterraField_zero_one (r b₁ b₂ : ℝ) :
    lotkaVolterraField r b₁ b₂ ![0, 1] = 0 := by
  ext i
  fin_cases i <;> simp

/-- When `b₁ * b₂ ≠ 1`, `coexistenceState b₁ b₂` is an equilibrium of
`lotkaVolterraField r b₁ b₂`. -/
theorem lotkaVolterraField_coexistenceState (r b₁ b₂ : ℝ) (hb : b₁ * b₂ ≠ 1) :
    lotkaVolterraField r b₁ b₂ (coexistenceState b₁ b₂) = 0 := by
  have hden : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, lotkaVolterraField_apply_zero, coexistenceState_apply_zero,
      coexistenceState_apply_one, Pi.zero_apply]
    field_simp [hden]
    ring
  · simp only [Fin.mk_one, lotkaVolterraField_apply_one, coexistenceState_apply_zero,
      coexistenceState_apply_one, Pi.zero_apply]
    have hfac :
        1 - (b₂ - 1) / (b₁ * b₂ - 1) - b₂ * ((b₁ - 1) / (b₁ * b₂ - 1)) = 0 := by
      calc 1 - (b₂ - 1) / (b₁ * b₂ - 1) - b₂ * ((b₁ - 1) / (b₁ * b₂ - 1))
          = (b₁ * b₂ - 1) / (b₁ * b₂ - 1) - (b₂ - 1) / (b₁ * b₂ - 1) -
              b₂ * ((b₁ - 1) / (b₁ * b₂ - 1)) := by rw [div_self hden]
        _ = ((b₁ * b₂ - 1) - (b₂ - 1) - b₂ * (b₁ - 1)) / (b₁ * b₂ - 1) := by ring
        _ = 0 := by ring
    rw [hfac, mul_zero]

/-- **Exhaustive steady-state classification**: for `r ≠ 0` and `b₁ * b₂ ≠ 1`, a state
`x : Fin 2 → ℝ` is an equilibrium of `lotkaVolterraField r b₁ b₂` if and only if `x` is one of
`![0, 0]`, `![1, 0]`, `![0, 1]`, or `coexistenceState b₁ b₂`. -/
theorem lotkaVolterraField_eq_zero_iff {r b₁ b₂ : ℝ} (hr : r ≠ 0) (hb : b₁ * b₂ ≠ 1)
    (x : Fin 2 → ℝ) :
    lotkaVolterraField r b₁ b₂ x = 0 ↔
      x = ![0, 0] ∨ x = ![1, 0] ∨ x = ![0, 1] ∨ x = coexistenceState b₁ b₂ := by
  constructor
  · intro hx
    have h0 : x 0 * (1 - x 0 - b₁ * x 1) = 0 := by
      simpa [lotkaVolterraField_apply_zero] using congrFun hx 0
    have h1 : r * x 1 * (1 - x 1 - b₂ * x 0) = 0 := by
      simpa [lotkaVolterraField_apply_one] using congrFun hx 1
    have h1' : x 1 * (1 - x 1 - b₂ * x 0) = 0 := by
      rcases mul_eq_zero.mp h1 with hrx | hlin
      · rcases mul_eq_zero.mp hrx with hr0 | hx1
        · exact absurd hr0 hr
        · simp [hx1]
      · simp [hlin]
    rcases mul_eq_zero.mp h0 with hx0 | hl0 <;> rcases mul_eq_zero.mp h1' with hx1 | hl1
    · left
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · right; right; left
      rw [hx0, mul_zero, sub_zero] at hl1
      have hv1 : x 1 = 1 := by linarith
      ext i
      fin_cases i <;> simp [hx0, hv1]
    · right; left
      rw [hx1, mul_zero, sub_zero] at hl0
      have hu1 : x 0 = 1 := by linarith
      ext i
      fin_cases i <;> simp [hu1, hx1]
    · right; right; right
      have hden : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
      have hu : (b₁ * b₂ - 1) * x 0 = b₁ - 1 := by linear_combination hl0 - b₁ * hl1
      have hv : (b₁ * b₂ - 1) * x 1 = b₂ - 1 := by linear_combination hl1 - b₂ * hl0
      have hxu : x 0 = (b₁ - 1) / (b₁ * b₂ - 1) := (eq_div_iff hden).mpr (by linarith)
      have hxv : x 1 = (b₂ - 1) / (b₁ * b₂ - 1) := (eq_div_iff hden).mpr (by linarith)
      ext i
      fin_cases i <;> simp [hxu, hxv]
  · rintro (rfl | rfl | rfl | rfl)
    · have hz : ![(0 : ℝ), 0] = 0 := by ext i; fin_cases i <;> rfl
      rw [hz]
      exact lotkaVolterraField_zero r b₁ b₂
    · exact lotkaVolterraField_one_zero r b₁ b₂
    · exact lotkaVolterraField_zero_one r b₁ b₂
    · exact lotkaVolterraField_coexistenceState r b₁ b₂ hb

/-! ### 3. Instability Helper from Negative Determinant -/

private lemma exists_pos_eigenvalue_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det < 0) :
    ∃ μ : ℝ, 0 < μ ∧ aeval (μ : ℂ) M.charpoly = 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v) ∧ ¬ M.IsHurwitzStable := by
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨μ, hμ_pos, hroot⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet
  have haeval : aeval (μ : ℂ) M.charpoly = 0 := by
    have hmap : (M.map Complex.ofReal).charpoly.eval (μ : ℂ) = 0 :=
      (ODE.isPlanarCharRoot_iff_charpoly M μ).mpr hroot
    have hcast : aeval (μ : ℂ) M.charpoly = (M.map Complex.ofReal).charpoly.eval (μ : ℂ) := by
      have hm : M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) := rfl
      rw [hm, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rwa [hcast]
  have hevalR : M.charpoly.eval μ = 0 := by
    have hcast : aeval (μ : ℂ) M.charpoly = ((M.charpoly.eval μ : ℝ) : ℂ) := by
      change aeval (algebraMap ℝ ℂ μ) M.charpoly = algebraMap ℝ ℂ (M.charpoly.eval μ)
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
    rw [hcast] at haeval
    exact Complex.ofReal_eq_zero.mp haeval
  have heigvec : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hevalR
    obtain ⟨v, hv, hmv⟩ := hevalR
    refine ⟨v, hv, ?_⟩
    have hsub : (Matrix.scalar (Fin 2) μ - M) *ᵥ v = μ • v - M *ᵥ v := by
      simp [Matrix.sub_mulVec, Matrix.scalar_apply]
    rw [hsub, sub_eq_zero] at hmv
    exact hmv.symm
  have hnot : ¬ M.IsHurwitzStable := by
    intro hstab
    have hlt := Matrix.isHurwitzStable_iff.mp hstab (μ : ℂ) haeval
    simp only [Complex.ofReal_re] at hlt
    linarith
  exact ⟨μ, hμ_pos, haeval, heigvec, hnot⟩

/-! ### 4. Stability & Instability of `(0, 0)`, `(1, 0)`, and `(0, 1)` -/

/-- The mutual-extinction Jacobian `lotkaVolterraJacobian r b₁ b₂ 0 0` is unconditionally not
Hurwitz stable, as it has eigenvalue `1 > 0` with eigenvector `![1, 0]`. -/
theorem not_isHurwitzStable_lotkaVolterraJacobian_zero (r b₁ b₂ : ℝ) :
    ¬ (lotkaVolterraJacobian r b₁ b₂ 0 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro h
  have hv : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by
    simpa using congrFun h0 0
  have hmv :
      ((lotkaVolterraJacobian r b₁ b₂ 0 0).map (algebraMap ℝ ℂ)) *ᵥ ![(1 : ℂ), 0] =
        (1 : ℂ) • ![(1 : ℂ), 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlt := h 1 ![(1 : ℂ), 0] hv hmv
  norm_num at hlt

/-- **Nonlinear instability of `(0, 0)`**: for all parameters `r, b₁, b₂ : ℝ`, local exponential
decay fails near `0` along the explicit logistic trajectory
`t ↦ ![1 / (1 + ((1 - u₀) / u₀) * Real.exp (-t)), 0]` starting at `u₀ = min (δ / 2) (1 / 4)`. -/
theorem not_localExpDecay_lotkaVolterraField_zero (r b₁ b₂ : ℝ) :
    ∀ δ > (0 : ℝ), ∀ K ≥ (1 : ℝ), ∀ α > (0 : ℝ),
      ¬ (∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x (lotkaVolterraField r b₁ b₂ (x t)) (Set.Ici 0) t) →
          ‖x 0 - 0‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - 0‖) := by
  intro δ hδ K hK α hα hdec
  let u₀ : ℝ := min (δ / 2) (1 / 4)
  have hu₀_pos : 0 < u₀ := lt_min (half_pos hδ) (by norm_num)
  have hu₀_le_quarter : u₀ ≤ 1 / 4 := min_le_right _ _
  have hu₀_lt_one : u₀ < 1 := hu₀_le_quarter.trans_lt (by norm_num)
  let c : ℝ := (1 - u₀) / u₀
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hu₀_lt_one) hu₀_pos
  let d : ℝ → ℝ := fun t ↦ 1 + c * Real.exp (-t)
  let u : ℝ → ℝ := fun t ↦ 1 / d t
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![u t, 0]
  have hd_pos : ∀ t : ℝ, 0 < d t := fun t ↦ by
    dsimp [d]
    have hce : 0 < c * Real.exp (-t) := mul_pos hc_pos (Real.exp_pos (-t))
    linarith
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ div_pos one_pos (hd_pos t)
  have hx_cont : ContinuousOn x (Set.Ici 0) := by
    have hd_cont : Continuous d :=
      continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    have hu_cont : Continuous u := continuous_const.div hd_cont (fun t ↦ (hd_pos t).ne')
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simpa [x] using hu_cont
    · simpa [x] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  have hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (lotkaVolterraField r b₁ b₂ (x t)) (Set.Ici 0) t := by
    intro t _
    have hdt : d t ≠ 0 := (hd_pos t).ne'
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t hneg
    have hd_deriv : HasDerivAt d (-(c * Real.exp (-t))) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).add (hexp.const_mul c)
      refine h.congr_deriv ?_
      ring
    have hu_deriv : HasDerivAt u (u t * (1 - u t)) t := by
      have hdiv := (hasDerivAt_const t (1 : ℝ)).fun_div hd_deriv hdt
      refine hdiv.congr_deriv ?_
      dsimp [u, d]
      field_simp [hdt]
      ring
    have hpi : HasDerivAt x (lotkaVolterraField r b₁ b₂ (x t)) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · refine hu_deriv.congr_deriv ?_
        simp [x]
      · simpa [x] using hasDerivAt_const t (0 : ℝ)
    exact hpi.hasDerivWithinAt
  have hx0_val : x 0 = ![u₀, 0] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, x, u, d, neg_zero, Real.exp_zero, mul_one, c,
        Matrix.cons_val_zero]
      field_simp [hu₀_pos.ne']
      ring
    · simp [x]
  have hx0_norm : ‖x 0 - 0‖ = u₀ := by
    rw [sub_zero, hx0_val]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg hu₀_pos.le).mpr fun i ↦ ?_
      fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos hu₀_pos, hu₀_pos.le]
    · have h0 : ‖(![u₀, (0 : ℝ)] : Fin 2 → ℝ) 0‖ ≤ ‖(![u₀, (0 : ℝ)] : Fin 2 → ℝ)‖ :=
        norm_le_pi_norm ![u₀, (0 : ℝ)] 0
      simpa [Real.norm_eq_abs, abs_of_pos hu₀_pos] using h0
  have hx0_lt : ‖x 0 - 0‖ < δ := by
    rw [hx0_norm]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hbound := hdec x hx_cont hx_deriv hx0_lt
  have hu_le : ∀ t ≥ (0 : ℝ), u t ≤ K * Real.exp (-α * t) * ‖x 0 - 0‖ := by
    intro t ht
    have hpi_le : u t ≤ ‖x t - 0‖ := by
      have h0 : ‖(x t - 0) 0‖ ≤ ‖x t - 0‖ := norm_le_pi_norm (x t - 0) 0
      simpa [x, Real.norm_eq_abs, abs_of_pos (hu_pos t)] using h0
    exact hpi_le.trans (hbound t ht)
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hd_lim : Tendsto d atTop (𝓝 1) := by
      simpa [d] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
    simpa [u, one_div] using hd_lim.inv₀ one_ne_zero
  have hrhs_lim : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - 0‖) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero, zero_mul] using (tendsto_const_nhds.mul hexp).mul_const ‖x 0 - 0‖
  have hle : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hu_lim hrhs_lim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hu_le t ht)
  norm_num at hle

/-- For `0 < r`, the steady state `(1, 0)` has Hurwitz-stable Jacobian if and only if `1 < b₂`. -/
theorem isHurwitzStable_lotkaVolterraJacobian_one_zero_iff {r b₁ b₂ : ℝ} (hr : 0 < r) :
    (lotkaVolterraJacobian r b₁ b₂ 1 0).IsHurwitzStable ↔ 1 < b₂ := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [lotkaVolterraJacobian_apply_zero_zero, lotkaVolterraJacobian_apply_zero_one,
    lotkaVolterraJacobian_apply_one_zero, lotkaVolterraJacobian_apply_one_one]
  constructor
  · rintro ⟨_, hdet⟩
    have hmul : 0 < r * (b₂ - 1) := by linarith
    have hsub : 0 < b₂ - 1 := pos_of_mul_pos_right hmul hr.le
    linarith
  · intro hb₂
    refine ⟨by nlinarith, by nlinarith⟩

/-- **Local exponential stability of `(1, 0)`**: for `0 < r`, `1 < b₂`, and every prescribed radius
`ρ > 0`, solutions starting sufficiently close to `![1, 0]` remain in the `ρ`-ball around `![1, 0]`
and decay exponentially to `![1, 0]`. -/
theorem exists_ball_localExpDecay_one_zero {r b₁ b₂ ρ : ℝ}
    (hr : 0 < r) (hb₂ : 1 < b₂) (hρ : 0 < ρ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r b₁ b₂ (x t)) (Set.Ici 0) t) →
        ‖x 0 - ![1, 0]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![1, 0]‖ < ρ ∧
          ‖x t - ![1, 0]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![1, 0]‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hρ
    (lotkaVolterraField_one_zero r b₁ b₂)
    (by simpa using hasFDerivAt_lotkaVolterraField r b₁ b₂ ![1, 0])
    ((isHurwitzStable_lotkaVolterraJacobian_one_zero_iff hr).mpr hb₂)

/-- **Saddle instability of `(1, 0)`**: for `0 < r` and `b₂ < 1`, the Jacobian at `(1, 0)` has a
strictly positive real eigenvalue and is not Hurwitz stable. -/
theorem exists_pos_eigenvalue_one_zero_of_lt_one {r b₁ b₂ : ℝ} (hr : 0 < r) (hb₂ : b₂ < 1) :
    ∃ μ : ℝ, 0 < μ ∧
      aeval (μ : ℂ) (lotkaVolterraJacobian r b₁ b₂ 1 0).charpoly = 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (lotkaVolterraJacobian r b₁ b₂ 1 0) *ᵥ v = μ • v) ∧
      ¬ (lotkaVolterraJacobian r b₁ b₂ 1 0).IsHurwitzStable := by
  refine exists_pos_eigenvalue_of_det_neg ?_
  rw [Matrix.det_fin_two]
  simp only [lotkaVolterraJacobian_apply_zero_zero, lotkaVolterraJacobian_apply_zero_one,
    lotkaVolterraJacobian_apply_one_zero, lotkaVolterraJacobian_apply_one_one]
  nlinarith

/-- For `0 < r`, the steady state `(0, 1)` has Hurwitz-stable Jacobian if and only if `1 < b₁`. -/
theorem isHurwitzStable_lotkaVolterraJacobian_zero_one_iff {r b₁ b₂ : ℝ} (hr : 0 < r) :
    (lotkaVolterraJacobian r b₁ b₂ 0 1).IsHurwitzStable ↔ 1 < b₁ := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [lotkaVolterraJacobian_apply_zero_zero, lotkaVolterraJacobian_apply_zero_one,
    lotkaVolterraJacobian_apply_one_zero, lotkaVolterraJacobian_apply_one_one]
  constructor
  · rintro ⟨_, hdet⟩
    have hmul : 0 < r * (b₁ - 1) := by linarith
    have hsub : 0 < b₁ - 1 := pos_of_mul_pos_right hmul hr.le
    linarith
  · intro hb₁
    refine ⟨by nlinarith, by nlinarith⟩

/-- **Local exponential stability of `(0, 1)`**: for `0 < r`, `1 < b₁`, and every prescribed radius
`ρ > 0`, solutions starting sufficiently close to `![0, 1]` remain in the `ρ`-ball around `![0, 1]`
and decay exponentially to `![0, 1]`. -/
theorem exists_ball_localExpDecay_zero_one {r b₁ b₂ ρ : ℝ}
    (hr : 0 < r) (hb₁ : 1 < b₁) (hρ : 0 < ρ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r b₁ b₂ (x t)) (Set.Ici 0) t) →
        ‖x 0 - ![0, 1]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![0, 1]‖ < ρ ∧
          ‖x t - ![0, 1]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![0, 1]‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hρ
    (lotkaVolterraField_zero_one r b₁ b₂)
    (by simpa using hasFDerivAt_lotkaVolterraField r b₁ b₂ ![0, 1])
    ((isHurwitzStable_lotkaVolterraJacobian_zero_one_iff hr).mpr hb₁)

/-- **Saddle instability of `(0, 1)`**: for `0 < r` and `b₁ < 1`, the Jacobian at `(0, 1)` has a
strictly positive real eigenvalue and is not Hurwitz stable. -/
theorem exists_pos_eigenvalue_zero_one_of_lt_one {r b₁ b₂ : ℝ} (hr : 0 < r) (hb₁ : b₁ < 1) :
    ∃ μ : ℝ, 0 < μ ∧
      aeval (μ : ℂ) (lotkaVolterraJacobian r b₁ b₂ 0 1).charpoly = 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (lotkaVolterraJacobian r b₁ b₂ 0 1) *ᵥ v = μ • v) ∧
      ¬ (lotkaVolterraJacobian r b₁ b₂ 0 1).IsHurwitzStable := by
  refine exists_pos_eigenvalue_of_det_neg ?_
  rw [Matrix.det_fin_two]
  simp only [lotkaVolterraJacobian_apply_zero_zero, lotkaVolterraJacobian_apply_zero_one,
    lotkaVolterraJacobian_apply_one_zero, lotkaVolterraJacobian_apply_one_one]
  nlinarith

/-! ### 5. Positivity, Stability, and Instability of the Coexistence Steady State -/

/-- In the weak competition regime (`0 < b₁ < 1`, `0 < b₂ < 1`), both coordinates of
`coexistenceState b₁ b₂` are strictly positive. -/
theorem coexistenceState_pos_of_weak {b₁ b₂ : ℝ}
    (hb₁_pos : 0 < b₁) (hb₁ : b₁ < 1) (hb₂_pos : 0 < b₂) (hb₂ : b₂ < 1) :
    0 < coexistenceState b₁ b₂ 0 ∧ 0 < coexistenceState b₁ b₂ 1 := by
  have hprod : b₁ * b₂ < 1 := by
    simpa only [one_mul] using mul_lt_mul'' hb₁ hb₂ hb₁_pos.le hb₂_pos.le
  have hden : b₁ * b₂ - 1 < 0 := sub_neg.mpr hprod
  refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hb₁) hden,
    div_pos_of_neg_of_neg (sub_neg.mpr hb₂) hden⟩

/-- In the strong competition regime (`1 < b₁`, `1 < b₂`), both coordinates of
`coexistenceState b₁ b₂` are strictly positive. -/
theorem coexistenceState_pos_of_strong {b₁ b₂ : ℝ} (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) :
    0 < coexistenceState b₁ b₂ 0 ∧ 0 < coexistenceState b₁ b₂ 1 := by
  have hprod : 1 < b₁ * b₂ := by nlinarith
  have hden : 0 < b₁ * b₂ - 1 := sub_pos.mpr hprod
  refine ⟨div_pos (sub_pos.mpr hb₁) hden, div_pos (sub_pos.mpr hb₂) hden⟩

private lemma trace_lotkaVolterraJacobian_coexistence {r b₁ b₂ : ℝ} (hb : b₁ * b₂ ≠ 1) :
    (lotkaVolterraJacobian r b₁ b₂
      (coexistenceState b₁ b₂ 0) (coexistenceState b₁ b₂ 1)).trace =
      -(coexistenceState b₁ b₂ 0 + r * coexistenceState b₁ b₂ 1) := by
  have hden : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
  rw [Matrix.trace_fin_two]
  simp only [lotkaVolterraJacobian_apply_zero_zero, lotkaVolterraJacobian_apply_one_one,
    coexistenceState_apply_zero, coexistenceState_apply_one]
  field_simp [hden]
  ring

private lemma det_lotkaVolterraJacobian_coexistence {r b₁ b₂ : ℝ} (hb : b₁ * b₂ ≠ 1) :
    (lotkaVolterraJacobian r b₁ b₂
      (coexistenceState b₁ b₂ 0) (coexistenceState b₁ b₂ 1)).det =
      r * coexistenceState b₁ b₂ 0 * coexistenceState b₁ b₂ 1 * (1 - b₁ * b₂) := by
  have hden : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
  rw [Matrix.det_fin_two]
  simp only [lotkaVolterraJacobian_apply_zero_zero, lotkaVolterraJacobian_apply_zero_one,
    lotkaVolterraJacobian_apply_one_zero, lotkaVolterraJacobian_apply_one_one,
    coexistenceState_apply_zero, coexistenceState_apply_one]
  field_simp [hden]
  ring

/-- On any positive coexistence state (`0 < u₂`, `0 < v₂`) with `0 < r`, `0 < b₁`, `0 < b₂`, and
`b₁ * b₂ ≠ 1`, the coexistence Jacobian is Hurwitz stable if and only if `b₁ < 1 ∧ b₂ < 1`. -/
theorem isHurwitzStable_lotkaVolterraJacobian_coexistence_iff_of_pos {r b₁ b₂ : ℝ}
    (hr : 0 < r) (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb : b₁ * b₂ ≠ 1)
    (hu : 0 < coexistenceState b₁ b₂ 0) (hv : 0 < coexistenceState b₁ b₂ 1) :
    (lotkaVolterraJacobian r b₁ b₂
      (coexistenceState b₁ b₂ 0) (coexistenceState b₁ b₂ 1)).IsHurwitzStable ↔
      b₁ < 1 ∧ b₂ < 1 := by
  rw [Matrix.isHurwitzStable_fin_two_iff,
    trace_lotkaVolterraJacobian_coexistence hb,
    det_lotkaVolterraJacobian_coexistence hb]
  have htr : -(coexistenceState b₁ b₂ 0 + r * coexistenceState b₁ b₂ 1) < 0 := by
    nlinarith
  have hcoeff : 0 < r * coexistenceState b₁ b₂ 0 * coexistenceState b₁ b₂ 1 := by
    positivity
  constructor
  · rintro ⟨_, hdet⟩
    have h1m : 0 < 1 - b₁ * b₂ := pos_of_mul_pos_right hdet hcoeff.le
    have hden_neg : b₁ * b₂ - 1 < 0 := by linarith
    have hu_eq : coexistenceState b₁ b₂ 0 * (b₁ * b₂ - 1) = b₁ - 1 := by
      simp only [coexistenceState_apply_zero]
      exact div_mul_cancel₀ (b₁ - 1) hden_neg.ne
    have hv_eq : coexistenceState b₁ b₂ 1 * (b₁ * b₂ - 1) = b₂ - 1 := by
      simp only [coexistenceState_apply_one]
      exact div_mul_cancel₀ (b₂ - 1) hden_neg.ne
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hb₁, hb₂⟩
    have hprod : b₁ * b₂ < 1 := by
      simpa only [one_mul] using mul_lt_mul'' hb₁ hb₂ hb₁_pos.le hb₂_pos.le
    have h1m : 0 < 1 - b₁ * b₂ := sub_pos.mpr hprod
    exact ⟨htr, mul_pos hcoeff h1m⟩

/-- In the weak competition regime (`0 < r`, `0 < b₁ < 1`, `0 < b₂ < 1`), the Jacobian at
`coexistenceState b₁ b₂` is Hurwitz stable. -/
theorem isHurwitzStable_lotkaVolterraJacobian_coexistence_of_weak {r b₁ b₂ : ℝ}
    (hr : 0 < r) (hb₁_pos : 0 < b₁) (hb₁ : b₁ < 1) (hb₂_pos : 0 < b₂) (hb₂ : b₂ < 1) :
    (lotkaVolterraJacobian r b₁ b₂
      (coexistenceState b₁ b₂ 0) (coexistenceState b₁ b₂ 1)).IsHurwitzStable := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexistenceState_pos_of_weak hb₁_pos hb₁ hb₂_pos hb₂
  exact (isHurwitzStable_lotkaVolterraJacobian_coexistence_iff_of_pos
    hr hb₁_pos hb₂_pos hb hu hv).mpr ⟨hb₁, hb₂⟩

/-- **Local exponential stability of coexistence under weak competition**: for `0 < r`,
`0 < b₁ < 1`, `0 < b₂ < 1`, and every prescribed radius `ρ > 0`, solutions starting sufficiently
close to `coexistenceState b₁ b₂` stay in the `ρ`-ball and decay exponentially to
`coexistenceState b₁ b₂`. -/
theorem exists_ball_localExpDecay_coexistence_of_weak {r b₁ b₂ ρ : ℝ}
    (hr : 0 < r) (hb₁_pos : 0 < b₁) (hb₁ : b₁ < 1) (hb₂_pos : 0 < b₂) (hb₂ : b₂ < 1)
    (hρ : 0 < ρ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField r b₁ b₂ (x t)) (Set.Ici 0) t) →
        ‖x 0 - coexistenceState b₁ b₂‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - coexistenceState b₁ b₂‖ < ρ ∧
          ‖x t - coexistenceState b₁ b₂‖ ≤ K * Real.exp (-α * t) * ‖x 0 - coexistenceState b₁ b₂‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hρ
    (lotkaVolterraField_coexistenceState r b₁ b₂ (ne_of_lt (by nlinarith)))
    (hasFDerivAt_lotkaVolterraField r b₁ b₂ (coexistenceState b₁ b₂))
    (isHurwitzStable_lotkaVolterraJacobian_coexistence_of_weak hr hb₁_pos hb₁ hb₂_pos hb₂)

/-- **Saddle instability of coexistence under strong competition**: for `0 < r`, `1 < b₁`, and
`1 < b₂`, the Jacobian at `coexistenceState b₁ b₂` has a strictly positive real eigenvalue and is
not Hurwitz stable. -/
theorem exists_pos_eigenvalue_coexistence_of_strong {r b₁ b₂ : ℝ}
    (hr : 0 < r) (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) :
    ∃ μ : ℝ, 0 < μ ∧
      aeval (μ : ℂ) (lotkaVolterraJacobian r b₁ b₂
        (coexistenceState b₁ b₂ 0) (coexistenceState b₁ b₂ 1)).charpoly = 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        (lotkaVolterraJacobian r b₁ b₂
          (coexistenceState b₁ b₂ 0) (coexistenceState b₁ b₂ 1)) *ᵥ v = μ • v) ∧
      ¬ (lotkaVolterraJacobian r b₁ b₂
        (coexistenceState b₁ b₂ 0) (coexistenceState b₁ b₂ 1)).IsHurwitzStable := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_gt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexistenceState_pos_of_strong hb₁ hb₂
  refine exists_pos_eigenvalue_of_det_neg ?_
  rw [det_lotkaVolterraJacobian_coexistence hb]
  have hprod : 1 < b₁ * b₂ := by nlinarith
  have h1m : 1 - b₁ * b₂ < 0 := by linarith
  have hcoeff : 0 < r * coexistenceState b₁ b₂ 0 * coexistenceState b₁ b₂ 1 := by positivity
  exact mul_neg_of_pos_of_neg hcoeff h1m

/-! ### 6. Concrete Positive and Negative Parameter Witnesses -/

/-- **Weak competition witness** at `r = 1`, `b₁ = 0.5`, `b₂ = 0.5`:
`coexistenceState (1 / 2) (1 / 2) = ![2 / 3, 2 / 3]` is a positive, Hurwitz-stable equilibrium
admitting local exponential decay in the `(1 / 2)`-ball, while `(0, 0)`, `(1, 0)`, and `(0, 1)`
are all non-Hurwitz unstable. -/
theorem weakCompetition_witness :
    coexistenceState (1 / 2) (1 / 2) = ![2 / 3, 2 / 3] ∧
    0 < coexistenceState (1 / 2) (1 / 2) 0 ∧
    0 < coexistenceState (1 / 2) (1 / 2) 1 ∧
    lotkaVolterraField 1 (1 / 2) (1 / 2) (coexistenceState (1 / 2) (1 / 2)) = 0 ∧
    (lotkaVolterraJacobian 1 (1 / 2) (1 / 2)
      (coexistenceState (1 / 2) (1 / 2) 0) (coexistenceState (1 / 2) (1 / 2) 1)).IsHurwitzStable ∧
    (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField 1 (1 / 2) (1 / 2) (x t)) (Set.Ici 0) t) →
        ‖x 0 - coexistenceState (1 / 2) (1 / 2)‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - coexistenceState (1 / 2) (1 / 2)‖ < 1 / 2 ∧
          ‖x t - coexistenceState (1 / 2) (1 / 2)‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - coexistenceState (1 / 2) (1 / 2)‖) ∧
    ¬ (lotkaVolterraJacobian 1 (1 / 2) (1 / 2) 0 0).IsHurwitzStable ∧
    ¬ (lotkaVolterraJacobian 1 (1 / 2) (1 / 2) 1 0).IsHurwitzStable ∧
    ¬ (lotkaVolterraJacobian 1 (1 / 2) (1 / 2) 0 1).IsHurwitzStable := by
  have hcoex : coexistenceState (1 / 2) (1 / 2) = ![2 / 3, 2 / 3] := by
    ext i
    fin_cases i <;> norm_num [coexistenceState_def]
  obtain ⟨hu, hv⟩ := coexistenceState_pos_of_weak
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨hcoex, hu, hv,
    lotkaVolterraField_coexistenceState 1 (1 / 2) (1 / 2) (by norm_num),
    isHurwitzStable_lotkaVolterraJacobian_coexistence_of_weak
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    exists_ball_localExpDecay_coexistence_of_weak
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    not_isHurwitzStable_lotkaVolterraJacobian_zero 1 (1 / 2) (1 / 2), ?_, ?_⟩
  · rw [isHurwitzStable_lotkaVolterraJacobian_one_zero_iff one_pos]
    norm_num
  · rw [isHurwitzStable_lotkaVolterraJacobian_zero_one_iff one_pos]
    norm_num

/-- **Strong competition witness** at `r = 1`, `b₁ = 2`, `b₂ = 2`:
`coexistenceState 2 2 = ![1 / 3, 1 / 3]` is a positive equilibrium that is non-Hurwitz unstable
with a strictly positive real eigenvalue, `(0, 0)` is non-Hurwitz unstable, and both boundary
extinction states `(1, 0)` and `(0, 1)` are Hurwitz stable with local exponential decay. -/
theorem strongCompetition_witness :
    coexistenceState 2 2 = ![1 / 3, 1 / 3] ∧
    0 < coexistenceState 2 2 0 ∧
    0 < coexistenceState 2 2 1 ∧
    lotkaVolterraField 1 2 2 (coexistenceState 2 2) = 0 ∧
    ¬ (lotkaVolterraJacobian 1 2 2
      (coexistenceState 2 2 0) (coexistenceState 2 2 1)).IsHurwitzStable ∧
    (∃ μ : ℝ, 0 < μ ∧ aeval (μ : ℂ) (lotkaVolterraJacobian 1 2 2
      (coexistenceState 2 2 0) (coexistenceState 2 2 1)).charpoly = 0) ∧
    ¬ (lotkaVolterraJacobian 1 2 2 0 0).IsHurwitzStable ∧
    (lotkaVolterraJacobian 1 2 2 1 0).IsHurwitzStable ∧
    (lotkaVolterraJacobian 1 2 2 0 1).IsHurwitzStable ∧
    (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField 1 2 2 (x t)) (Set.Ici 0) t) →
        ‖x 0 - ![1, 0]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![1, 0]‖ < 1 / 2 ∧
          ‖x t - ![1, 0]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![1, 0]‖) ∧
    (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (lotkaVolterraField 1 2 2 (x t)) (Set.Ici 0) t) →
        ‖x 0 - ![0, 1]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![0, 1]‖ < 1 / 2 ∧
          ‖x t - ![0, 1]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![0, 1]‖) := by
  have hcoex : coexistenceState 2 2 = ![1 / 3, 1 / 3] := by
    ext i
    fin_cases i <;> norm_num [coexistenceState_def]
  obtain ⟨hu, hv⟩ := coexistenceState_pos_of_strong
    (b₁ := 2) (b₂ := 2) (by norm_num) (by norm_num)
  obtain ⟨μ, hμ_pos, hμ_char, _, hcoex_not⟩ :=
    exists_pos_eigenvalue_coexistence_of_strong
      (r := 1) (b₁ := 2) (b₂ := 2) one_pos (by norm_num) (by norm_num)
  exact ⟨hcoex, hu, hv,
    lotkaVolterraField_coexistenceState 1 2 2 (by norm_num),
    hcoex_not, ⟨μ, hμ_pos, hμ_char⟩,
    not_isHurwitzStable_lotkaVolterraJacobian_zero 1 2 2,
    (isHurwitzStable_lotkaVolterraJacobian_one_zero_iff one_pos).mpr (by norm_num),
    (isHurwitzStable_lotkaVolterraJacobian_zero_one_iff one_pos).mpr (by norm_num),
    exists_ball_localExpDecay_one_zero one_pos (by norm_num) (by norm_num),
    exists_ball_localExpDecay_zero_one one_pos (by norm_num) (by norm_num)⟩

end Papers.arxiv_2411_00724
