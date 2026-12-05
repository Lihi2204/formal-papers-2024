module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Grandati, Christiane Quesne, "$m$-step
   rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi
   polynomials", arXiv:2410.05003, https://arxiv.org/abs/2410.05003. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.ParaJacobi
public import Papers.arxiv_2410_05003.Basic
public import Papers.arxiv_2410_05003.SpectralTools

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Step Regular Rational Extensions of the TDPT Potential

Formalization of Section V.A–B of `arXiv:2410.05003v2` (*"$m$-step rational extensions of the
trigonometric Darboux–Pöschl–Teller potential based on para-Jacobi polynomials"*, Yves Grandati and
Christiane Quesne, J. Math. Phys. 66 (2025) 102101):

1. **Two-step regularity conditions (Eqs. (5.13)–(5.18))**: `twoStepFirstCond`, `twoStepSecondCond`,
   and the 8-case parameter condition `twoStepRegCond`, together with their explicit interval
   characterizations `twoStepFirstCond_iff`, `twoStepSecondCond_iff`, and `twoStepRegCond_iff`.
2. **Exact `2 × 2` boundary Wronskians and nodelessness equivalences (Eqs. (5.5)–(5.18))**:
   `twoStep_polyWronskian_eval_neg_one`, `twoStep_polyWronskian_eval_one`,
   `twoStep_polyWronskian_ne_zero_Icc_iff`, `twoStep_nodeless_Ioo_of_regCond`,
   `twoStep_nodeless_Ioo_iff`, and `twoStep_nodeless_Ioo_boundary_counterexample`.
3. **Extended potential, exceptional para-Jacobi polynomials, eigenstates, and `L²` orthogonality
   (Eqs. (5.19)–(5.34))**: `twoStepPolyT`, `twoStepPolyU`, `twoStepPolyV`, `twoStepPolyQ`,
   `twoStepPotential`, `twoStepPotential_eq`, `twoStepGroundWave1`, `twoStepGroundWave2`,
   `twoStepExcitedWave`, `twoStep_schrodingerOp`, and `twoStep_l2_orthogonality`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101), Section V.A–B: Eqs. (5.5)–(5.18)
  (regularity and boundary Wronskians), Eqs. (5.19)–(5.23) (`twoStepPotential`), Eqs. (5.24)–(5.33)
  (eigenstates and `Q_k^{(n₁,n₂)}`), and Eq. (5.34) (`twoStepMeasure`, `twoStep_l2_orthogonality`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### 1. Two-Step Regularity Conditions (Eqs. (5.13)–(5.18)) -/

/-- One-step regularity condition on the first para-Jacobi parameter `λ₁` (Eq. (4.1) / (5.14)):
`0 < λ₁ * ((-1)^M * ((-1)^{n₁ - N + 1} * λ₁ + λ_{n₁}^{(N, M)}))`. -/
def twoStepFirstCond (N M n₁ : ℕ) (lam₁ : ℝ) : Prop :=
  0 < lam₁ * ((-1 : ℝ) ^ M * ((-1 : ℝ) ^ (n₁ - N + 1) * lam₁ +
    Polynomial.paraJacobiCritParam ℝ N M n₁))

/-- Definitional formula for `twoStepFirstCond`. -/
theorem twoStepFirstCond_def (N M n₁ : ℕ) (lam₁ : ℝ) :
    twoStepFirstCond N M n₁ lam₁ =
      (0 < lam₁ * ((-1 : ℝ) ^ M * ((-1 : ℝ) ^ (n₁ - N + 1) * lam₁ +
        Polynomial.paraJacobiCritParam ℝ N M n₁))) := rfl

/-- Second-step regularity condition on `λ₂` (Eq. (5.15)):
`0 < λ₂ * ((-1)^M * ((-1)^{n₂ - N} * λ₂ - λ_{n₂}^{(N, M)}))`. -/
def twoStepSecondCond (N M n₂ : ℕ) (lam₂ : ℝ) : Prop :=
  0 < lam₂ * ((-1 : ℝ) ^ M * ((-1 : ℝ) ^ (n₂ - N) * lam₂ -
    Polynomial.paraJacobiCritParam ℝ N M n₂))

/-- Definitional formula for `twoStepSecondCond`. -/
theorem twoStepSecondCond_def (N M n₂ : ℕ) (lam₂ : ℝ) :
    twoStepSecondCond N M n₂ lam₂ =
      (0 < lam₂ * ((-1 : ℝ) ^ M * ((-1 : ℝ) ^ (n₂ - N) * lam₂ -
        Polynomial.paraJacobiCritParam ℝ N M n₂))) := rfl

private lemma mul_neg_self_add_pos_iff {x c : ℝ} (hc : 0 < c) :
    0 < x * (-x + c) ↔ 0 < x ∧ x < c := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact ⟨h1, by linarith⟩; linarith],
    fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by linarith⟩⟩

private lemma mul_self_add_pos_iff {x c : ℝ} (hc : 0 < c) :
    0 < x * (x + c) ↔ x < -c ∨ 0 < x := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact Or.inr h1; exact Or.inl (by linarith)],
    by rintro (h | h) <;> [exact Or.inr ⟨by linarith, by linarith⟩; exact Or.inl ⟨h, by linarith⟩]⟩

private lemma mul_self_sub_pos_iff {x c : ℝ} (hc : 0 < c) :
    0 < x * (x - c) ↔ x < 0 ∨ c < x := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact Or.inr (by linarith); exact Or.inl h1],
    by rintro (h | h) <;> [exact Or.inr ⟨h, by linarith⟩; exact Or.inl ⟨by linarith, by linarith⟩]⟩

private lemma mul_neg_self_sub_pos_iff {x c : ℝ} (hc : 0 < c) :
    0 < x * (-x - c) ↔ -c < x ∧ x < 0 := by
  rw [mul_pos_iff]
  exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [linarith; exact ⟨by linarith, h1⟩],
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, by linarith⟩⟩

/-- Explicit four-branch parity characterization of `twoStepFirstCond` (Eq. (4.1) / (5.14)). -/
theorem twoStepFirstCond_iff (N M n₁ : ℕ) (lam₁ : ℝ) :
    twoStepFirstCond N M n₁ lam₁ ↔
      if Even M then
        if Even (n₁ - N) then 0 < lam₁ ∧ lam₁ < Polynomial.paraJacobiCritParam ℝ N M n₁
        else lam₁ < -Polynomial.paraJacobiCritParam ℝ N M n₁ ∨ 0 < lam₁
      else
        if Even (n₁ - N) then lam₁ < 0 ∨ Polynomial.paraJacobiCritParam ℝ N M n₁ < lam₁
        else -Polynomial.paraJacobiCritParam ℝ N M n₁ < lam₁ ∧ lam₁ < 0 := by
  have hc := Polynomial.paraJacobiCritParam_pos ℝ N M n₁
  rw [twoStepFirstCond_def]
  by_cases hM : Even M <;> by_cases hn : Even (n₁ - N)
  · simp [hM, hn, hM.neg_one_pow, hn.add_one.neg_one_pow, mul_neg_self_add_pos_iff hc]
  · simp [hM, hn, hM.neg_one_pow, (Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow,
      mul_self_add_pos_iff hc]
  · simp only [hM, hn, ↓reduceIte, (Nat.not_even_iff_odd.mp hM).neg_one_pow, hn.add_one.neg_one_pow]
    rw [show lam₁ * (-1 * (-1 * lam₁ + Polynomial.paraJacobiCritParam ℝ N M n₁)) =
      lam₁ * (lam₁ - Polynomial.paraJacobiCritParam ℝ N M n₁) by ring]
    exact mul_self_sub_pos_iff hc
  · simp only [hM, hn, ↓reduceIte, (Nat.not_even_iff_odd.mp hM).neg_one_pow,
      (Nat.not_even_iff_odd.mp hn).add_one.neg_one_pow]
    rw [show lam₁ * (-1 * (1 * lam₁ + Polynomial.paraJacobiCritParam ℝ N M n₁)) =
      lam₁ * (-lam₁ - Polynomial.paraJacobiCritParam ℝ N M n₁) by ring]
    exact mul_neg_self_sub_pos_iff hc

/-- Explicit four-branch parity characterization of `twoStepSecondCond` (Eqs. (5.15)–(5.17)). -/
theorem twoStepSecondCond_iff (N M n₂ : ℕ) (lam₂ : ℝ) :
    twoStepSecondCond N M n₂ lam₂ ↔
      if Even M then
        if Even (n₂ - N) then lam₂ < 0 ∨ Polynomial.paraJacobiCritParam ℝ N M n₂ < lam₂
        else -Polynomial.paraJacobiCritParam ℝ N M n₂ < lam₂ ∧ lam₂ < 0
      else
        if Even (n₂ - N) then 0 < lam₂ ∧ lam₂ < Polynomial.paraJacobiCritParam ℝ N M n₂
        else lam₂ < -Polynomial.paraJacobiCritParam ℝ N M n₂ ∨ 0 < lam₂ := by
  have hc := Polynomial.paraJacobiCritParam_pos ℝ N M n₂
  rw [twoStepSecondCond_def]
  by_cases hM : Even M <;> by_cases hn : Even (n₂ - N)
  · simp [hM, hn, hM.neg_one_pow, hn.neg_one_pow, mul_self_sub_pos_iff hc]
  · simp [hM, hn, hM.neg_one_pow, (Nat.not_even_iff_odd.mp hn).neg_one_pow,
      mul_neg_self_sub_pos_iff hc]
  · simp only [hM, hn, ↓reduceIte, (Nat.not_even_iff_odd.mp hM).neg_one_pow, hn.neg_one_pow]
    rw [show lam₂ * (-1 * (1 * lam₂ - Polynomial.paraJacobiCritParam ℝ N M n₂)) =
      lam₂ * (-lam₂ + Polynomial.paraJacobiCritParam ℝ N M n₂) by ring]
    exact mul_neg_self_add_pos_iff hc
  · simp only [hM, hn, ↓reduceIte, (Nat.not_even_iff_odd.mp hM).neg_one_pow,
      (Nat.not_even_iff_odd.mp hn).neg_one_pow]
    rw [show lam₂ * (-1 * (-1 * lam₂ - Polynomial.paraJacobiCritParam ℝ N M n₂)) =
      lam₂ * (lam₂ + Polynomial.paraJacobiCritParam ℝ N M n₂) by ring]
    exact mul_self_add_pos_iff hc

/-- Eight-case two-step parameter regularity condition on `(λ₁, λ₂)` (Eq. (5.18)). -/
def twoStepRegCond (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : Prop :=
  let c₁ := Polynomial.paraJacobiCritParam ℝ N M n₁
  let c₂ := Polynomial.paraJacobiCritParam ℝ N M n₂
  if Even M then
    if Even (n₁ - N) then
      if Even (n₂ - N) then (0 < lam₁ ∧ lam₁ < c₁) ∧ (lam₂ < 0 ∨ c₂ < lam₂)
      else (0 < lam₁ ∧ lam₁ < c₁) ∧ (-c₂ < lam₂ ∧ lam₂ < 0)
    else if Even (n₂ - N) then (lam₁ < -c₁ ∨ 0 < lam₁) ∧ (lam₂ < 0 ∨ c₂ < lam₂)
      else (lam₁ < -c₁ ∨ 0 < lam₁) ∧ (-c₂ < lam₂ ∧ lam₂ < 0)
  else if Even (n₁ - N) then
    if Even (n₂ - N) then (lam₁ < 0 ∨ c₁ < lam₁) ∧ (0 < lam₂ ∧ lam₂ < c₂)
    else (lam₁ < 0 ∨ c₁ < lam₁) ∧ (lam₂ < -c₂ ∨ 0 < lam₂)
  else if Even (n₂ - N) then (-c₁ < lam₁ ∧ lam₁ < 0) ∧ (0 < lam₂ ∧ lam₂ < c₂)
    else (-c₁ < lam₁ ∧ lam₁ < 0) ∧ (lam₂ < -c₂ ∨ 0 < lam₂)

/-- Definitional formula for `twoStepRegCond`. -/
theorem twoStepRegCond_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    twoStepRegCond N M n₁ n₂ lam₁ lam₂ =
      (let c₁ := Polynomial.paraJacobiCritParam ℝ N M n₁
      let c₂ := Polynomial.paraJacobiCritParam ℝ N M n₂
      if Even M then
        if Even (n₁ - N) then
          if Even (n₂ - N) then (0 < lam₁ ∧ lam₁ < c₁) ∧ (lam₂ < 0 ∨ c₂ < lam₂)
          else (0 < lam₁ ∧ lam₁ < c₁) ∧ (-c₂ < lam₂ ∧ lam₂ < 0)
        else if Even (n₂ - N) then (lam₁ < -c₁ ∨ 0 < lam₁) ∧ (lam₂ < 0 ∨ c₂ < lam₂)
          else (lam₁ < -c₁ ∨ 0 < lam₁) ∧ (-c₂ < lam₂ ∧ lam₂ < 0)
      else if Even (n₁ - N) then
        if Even (n₂ - N) then (lam₁ < 0 ∨ c₁ < lam₁) ∧ (0 < lam₂ ∧ lam₂ < c₂)
        else (lam₁ < 0 ∨ c₁ < lam₁) ∧ (lam₂ < -c₂ ∨ 0 < lam₂)
      else if Even (n₂ - N) then (-c₁ < lam₁ ∧ lam₁ < 0) ∧ (0 < lam₂ ∧ lam₂ < c₂)
        else (-c₁ < lam₁ ∧ lam₁ < 0) ∧ (lam₂ < -c₂ ∨ 0 < lam₂)) := rfl

/-- Factorization of the 8-case regularity condition `twoStepRegCond` into `twoStepFirstCond` and
`twoStepSecondCond`. -/
theorem twoStepRegCond_iff (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    twoStepRegCond N M n₁ n₂ lam₁ lam₂ ↔
      twoStepFirstCond N M n₁ lam₁ ∧ twoStepSecondCond N M n₂ lam₂ := by
  rw [twoStepRegCond_def, twoStepFirstCond_iff, twoStepSecondCond_iff]
  by_cases hM : Even M <;> by_cases hn1 : Even (n₁ - N) <;> by_cases hn2 : Even (n₂ - N) <;>
    simp [hM, hn1, hn2]

/-! ### 2. Denominator, Auxiliary Polynomials, and Exact Boundary Wronskians -/

/-- Two-step denominator polynomial `T_{n₁n₂}^{(-N,-M)}(X; λ₁, λ₂)` (Eq. (5.31)). -/
def twoStepPolyT (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : ℝ[X] :=
  C (n₂ : ℝ) * Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ * Polynomial.paraJacobiPoly ℝ (N - 1)
      (M - 1) (n₂ - 1) (Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂) -
    C (n₁ : ℝ) * Polynomial.paraJacobiPoly ℝ (N - 1) (M - 1) (n₁ - 1)
      (Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) * Polynomial.paraJacobiPoly ℝ N M n₂ lam₂

/-- Definitional formula for `twoStepPolyT`. -/
theorem twoStepPolyT_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    twoStepPolyT N M n₁ n₂ lam₁ lam₂ =
      C (n₂ : ℝ) * Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ * Polynomial.paraJacobiPoly ℝ (N - 1)
          (M - 1) (n₂ - 1) (Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂) -
        C (n₁ : ℝ) * Polynomial.paraJacobiPoly ℝ (N - 1) (M - 1) (n₁ - 1)
          (Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) *
          Polynomial.paraJacobiPoly ℝ N M n₂ lam₂ := rfl

/-- First auxiliary Wronskian polynomial `U_{n₁n₂}^{(-N,-M)}(X; λ₁, λ₂)` (Eq. (5.32)). -/
def twoStepPolyU (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : ℝ[X] :=
  C ((n₂ : ℝ) * ((n₂ : ℝ) - 1)) * Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ *
      Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n₂ - 2) (Polynomial.paraJacobiShiftCoeff ℝ
        (N - 1) (M - 1) (n₂ - 1) * Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂) -
    C ((n₁ : ℝ) * ((n₁ : ℝ) - 1)) * Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n₁ - 2)
      (Polynomial.paraJacobiShiftCoeff ℝ (N - 1) (M - 1) (n₁ - 1) *
        Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) * Polynomial.paraJacobiPoly ℝ N M n₂ lam₂

/-- Definitional formula for `twoStepPolyU`. -/
theorem twoStepPolyU_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    twoStepPolyU N M n₁ n₂ lam₁ lam₂ =
      C ((n₂ : ℝ) * ((n₂ : ℝ) - 1)) * Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ *
          Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n₂ - 2) (Polynomial.paraJacobiShiftCoeff ℝ
            (N - 1) (M - 1) (n₂ - 1) * Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂) -
        C ((n₁ : ℝ) * ((n₁ : ℝ) - 1)) * Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n₁ - 2)
          (Polynomial.paraJacobiShiftCoeff ℝ (N - 1) (M - 1) (n₁ - 1) *
            Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) *
          Polynomial.paraJacobiPoly ℝ N M n₂ lam₂ := rfl

/-- Second auxiliary Wronskian polynomial `V_{n₁n₂}^{(-N,-M)}(X; λ₁, λ₂)` (Eq. (5.33)). -/
def twoStepPolyV (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : ℝ[X] :=
  C ((n₁ : ℝ) * (n₂ : ℝ) * ((n₂ : ℝ) - 1)) * Polynomial.paraJacobiPoly ℝ (N - 1) (M - 1)
      (n₁ - 1) (Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) *
      Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n₂ - 2) (Polynomial.paraJacobiShiftCoeff ℝ
        (N - 1) (M - 1) (n₂ - 1) * Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂) -
    C ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * (n₂ : ℝ)) * Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2)
      (n₁ - 2) (Polynomial.paraJacobiShiftCoeff ℝ (N - 1) (M - 1) (n₁ - 1) *
        Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) * Polynomial.paraJacobiPoly ℝ (N - 1)
        (M - 1) (n₂ - 1) (Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂)

/-- Definitional formula for `twoStepPolyV`. -/
theorem twoStepPolyV_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    twoStepPolyV N M n₁ n₂ lam₁ lam₂ =
      C ((n₁ : ℝ) * (n₂ : ℝ) * ((n₂ : ℝ) - 1)) * Polynomial.paraJacobiPoly ℝ (N - 1) (M - 1)
          (n₁ - 1) (Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) *
          Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n₂ - 2) (Polynomial.paraJacobiShiftCoeff ℝ
            (N - 1) (M - 1) (n₂ - 1) * Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂) -
        C ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * (n₂ : ℝ)) * Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2)
          (n₁ - 2) (Polynomial.paraJacobiShiftCoeff ℝ (N - 1) (M - 1) (n₁ - 1) *
            Polynomial.paraJacobiShiftCoeff ℝ N M n₁ * lam₁) * Polynomial.paraJacobiPoly ℝ (N - 1)
            (M - 1) (n₂ - 1) (Polynomial.paraJacobiShiftCoeff ℝ N M n₂ * lam₂) := rfl

/-- Two-step exceptional para-Jacobi polynomials `Q_k^{(n₁,n₂)}(X; N, M; λ₁, λ₂)` indexed by
`k ∈ {-(n₁ : ℤ) - 1, -(n₂ : ℤ) - 1} ∪ ℕ` (repaired Eqs. (5.28)–(5.30)). -/
def twoStepPolyQ (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : ℤ → ℝ[X]
  | Int.negSucc m =>
    if m = n₁ then Polynomial.paraJacobiPoly ℝ N M n₂ lam₂
    else if m = n₂ then Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ else 0
  | Int.ofNat k =>
    4 * C ((k : ℝ) + 1) * C ((k : ℝ) + 2) * twoStepPolyT N M n₁ n₂ lam₁ lam₂ *
        Polynomial.jacobiPoly ℝ ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) (k + 2) +
      2 * C ((k : ℝ) + 1) * twoStepPolyU N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) +
      twoStepPolyV N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) ^ 2 * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k

@[simp]
theorem twoStepPolyQ_neg_one (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) :
    twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (-(n₁ : ℤ) - 1) =
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂ := by
  rw [show -(n₁ : ℤ) - 1 = Int.negSucc n₁ by omega]; simp [twoStepPolyQ]

@[simp]
theorem twoStepPolyQ_neg_two (N M n₁ n₂ : ℕ) (hne : n₂ ≠ n₁) (lam₁ lam₂ : ℝ) :
    twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (-(n₂ : ℤ) - 1) =
      Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ := by
  rw [show -(n₂ : ℤ) - 1 = Int.negSucc n₂ by omega]; simp [twoStepPolyQ, hne]

/-- Evaluation of `twoStepPolyQ` at a nonnegative index `(k : ℤ)` (repaired Eq. (5.28)). -/
theorem twoStepPolyQ_nat (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (k : ℕ) :
    twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (k : ℤ) =
      4 * C ((k : ℝ) + 1) * C ((k : ℝ) + 2) * twoStepPolyT N M n₁ n₂ lam₁ lam₂ *
          Polynomial.jacobiPoly ℝ ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) (k + 2) +
        2 * C ((k : ℝ) + 1) * twoStepPolyU N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) *
          Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) +
        twoStepPolyV N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) ^ 2 *
          Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k := rfl

private lemma polyWronskian_two (P Q : ℝ[X]) :
    polyWronskian ![P, Q] = P * Q.derivative - P.derivative * Q := by
  rw [polyWronskian_def, polyWronskianMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Function.iterate_zero, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_one, Function.iterate_one]; ring

/-- Identification `T_{n₁n₂}^{(-N,-M)} = W(p_{n₁}^{(-N,-M)}, p_{n₂}^{(-N,-M)})` (Eq. (5.31)). -/
theorem twoStepPolyT_eq_polyWronskian (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ) :
    twoStepPolyT N M n₁ n₂ lam₁ lam₂ =
      polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
        Polynomial.paraJacobiPoly ℝ N M n₂ lam₂] := by
  rw [polyWronskian_two, twoStepPolyT_def,
    Polynomial.derivative_paraJacobiPoly ℝ N M n₁ hN hM hn1N hn1M lam₁,
    Polynomial.derivative_paraJacobiPoly ℝ N M n₂ hN hM hn2N hn2M lam₂]; ring

private lemma second_derivative_paraJacobiPoly (N M n : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hnN : N ≤ n) (hnM : M ≤ n) (lam : ℝ) :
    (Polynomial.paraJacobiPoly ℝ N M n lam).derivative.derivative =
      C ((n : ℝ) * ((n : ℝ) - 1)) *
        Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n - 2)
          ((Polynomial.paraJacobiShiftCoeff ℝ (N - 1) (M - 1) (n - 1) *
            Polynomial.paraJacobiShiftCoeff ℝ N M n) * lam) := by
  rw [Polynomial.derivative_paraJacobiPoly ℝ N M n (by omega) (by omega) hnN hnM lam,
    derivative_C_mul,
    Polynomial.derivative_paraJacobiPoly ℝ (N - 1) (M - 1) (n - 1) (by omega) (by omega)
      (by omega) (by omega),
    ← mul_assoc, ← map_mul, show N - 1 - 1 = N - 2 by omega, show M - 1 - 1 = M - 2 by omega,
    show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_assoc]

private lemma twoStepPolyU_eq_sub (N M n₁ n₂ : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ) :
    twoStepPolyU N M n₁ n₂ lam₁ lam₂ =
      Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ *
          (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).derivative.derivative -
        (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).derivative.derivative *
          Polynomial.paraJacobiPoly ℝ N M n₂ lam₂ := by
  rw [twoStepPolyU_def, second_derivative_paraJacobiPoly N M n₁ hN hM hn1N hn1M lam₁,
    second_derivative_paraJacobiPoly N M n₂ hN hM hn2N hn2M lam₂]; ring

private lemma twoStepPolyV_eq_sub (N M n₁ n₂ : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ) :
    twoStepPolyV N M n₁ n₂ lam₁ lam₂ =
      (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).derivative *
          (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).derivative.derivative -
        (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).derivative.derivative *
          (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).derivative := by
  rw [twoStepPolyV_def, second_derivative_paraJacobiPoly N M n₁ hN hM hn1N hn1M lam₁,
    second_derivative_paraJacobiPoly N M n₂ hN hM hn2N hn2M lam₂,
    Polynomial.derivative_paraJacobiPoly ℝ N M n₁ (by omega) (by omega) hn1N hn1M lam₁,
    Polynomial.derivative_paraJacobiPoly ℝ N M n₂ (by omega) (by omega) hn2N hn2M lam₂]
  simp only [map_mul]; ring

private lemma neg_one_pow_eq_of_even_sum {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b :=
  mul_right_cancel₀ (pow_ne_zero b (by norm_num : (-1 : ℝ) ≠ 0))
    (by rw [← pow_add, h.neg_one_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])

private lemma eval_neg_one_derivative_paraJacobiPoly (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : ℝ) :
    (Polynomial.paraJacobiPoly ℝ N M n lam).derivative.eval (-1) =
      (-1 : ℝ) ^ (n - 1) *
        ((n : ℝ) * ((N : ℝ) + (M : ℝ) - (n : ℝ) - 1) / (2 * ((M : ℝ) - 1))) *
        lam * Polynomial.paraJacobiBoundaryConst ℝ N M n := by
  rw [Polynomial.derivative_paraJacobiPoly ℝ N M n hN2 hM2 hN hM lam, eval_mul, eval_C]
  rcases lt_or_eq_of_le (by omega : n ≤ N + M - 1) with hlt | heq
  · rw [Polynomial.eval_neg_one_paraJacobiPoly ℝ (N - 1) (M - 1) (n - 1) (by omega) (by omega)
        (by omega) (by omega),
      Polynomial.paraJacobiBoundaryConst_pred ℝ N M n (by omega) hM2 hN hM,
      Polynomial.paraJacobiShiftCoeff_def]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : M ≠ 1))
    field_simp [hn_ne, hM1_ne]; ring
  · rw [Polynomial.eval_neg_one_paraJacobiPoly_of_le ℝ (N - 1) (M - 1) (n - 1) (by omega)
      (by omega) (by omega) (by omega), mul_zero]
    have hzero : (N : ℝ) + (M : ℝ) - (n : ℝ) - 1 = 0 := by
      have : (n : ℝ) + 1 = (N : ℝ) + (M : ℝ) := by exact_mod_cast (by omega : n + 1 = N + M)
      linarith
    simp [hzero]

private lemma eval_one_derivative_paraJacobiPoly (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : ℝ) :
    (Polynomial.paraJacobiPoly ℝ N M n lam).derivative.eval 1 =
      ((n : ℝ) * ((N : ℝ) + (M : ℝ) - (n : ℝ) - 1) / (2 * ((N : ℝ) - 1))) *
        Polynomial.paraJacobiBoundaryConst ℝ M N n *
        Polynomial.paraJacobiReflectMap ℝ N M n lam := by
  rw [Polynomial.derivative_paraJacobiPoly ℝ N M n hN2 hM2 hN hM lam, eval_mul, eval_C]
  rcases lt_or_eq_of_le (by omega : n ≤ N + M - 1) with hlt | heq
  · rw [Polynomial.eval_one_paraJacobiPoly ℝ (N - 1) (M - 1) (n - 1) (by omega) (by omega)
        (by omega) (by omega),
      Polynomial.paraJacobiBoundaryConst_pred ℝ M N n (by omega) hN2 hM hN,
      Polynomial.paraJacobiReflectMap_def, Polynomial.paraJacobiReflectMap_def,
      Polynomial.paraJacobiCritParam_pred ℝ N M n (by omega) (by omega) hN hM (by omega),
      show (n - 1) - (M - 1) = n - M by omega, show (n - 1) - (N - 1) + 1 = n - N + 1 by omega,
      Polynomial.paraJacobiShiftCoeff_def]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
    field_simp [hn_ne, hN1_ne]; ring
  · rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_le ℝ (N - 1) (M - 1) (n - 1) (by omega)
        (by omega) (by omega), eval_mul, eval_mul, eval_pow, eval_add, eval_X, eval_one,
      Polynomial.eval_one_jacobiPoly,
      show -((N - 1 : ℕ) : ℝ) + (((n - 1) - (M - 1) : ℕ) : ℝ) = 0 by
        rw [show n - 1 - (M - 1) = N - 1 by omega]; ring,
      show (n - 1) - (M - 1) = (N - 2) + 1 by omega, Ring.choose_zero_succ]
    have hzero : (N : ℝ) + (M : ℝ) - (n : ℝ) - 1 = 0 := by
      have : (n : ℝ) + 1 = (N : ℝ) + (M : ℝ) := by exact_mod_cast (by omega : n + 1 = N + M)
      linarith
    simp [hzero]

/-- Exact `2 × 2` polynomial Wronskian at `z = -1` (Eqs. (5.8)–(5.9)). -/
theorem twoStep_polyWronskian_eval_neg_one (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn1 : n₁ < N + M)
    (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (hn2 : n₂ < N + M) (lam₁ lam₂ : ℝ) :
    (polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂]).eval (-1) =
      (-1 : ℝ) ^ (n₁ + n₂ - 1) *
        (Polynomial.paraJacobiBoundaryConst ℝ N M n₁ *
          Polynomial.paraJacobiBoundaryConst ℝ N M n₂ / (8 * ((M : ℝ) - 1))) *
        (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂) * lam₁ * lam₂ := by
  rw [polyWronskian_two, eval_sub, eval_mul, eval_mul,
    Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n₁ (by omega) hn1N hn1M hn1 lam₁,
    Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n₂ (by omega) hn2N hn2M hn2 lam₂,
    eval_neg_one_derivative_paraJacobiPoly N M n₁ hN hM hn1N hn1M hn1 lam₁,
    eval_neg_one_derivative_paraJacobiPoly N M n₂ hN hM hn2N hn2M hn2 lam₂,
    tdptNegEnergy_sub_tdptNegEnergy]
  have hs1 : (-1 : ℝ) ^ n₁ * (-1 : ℝ) ^ (n₂ - 1) = (-1 : ℝ) ^ (n₁ + n₂ - 1) :=
    (pow_add (-1 : ℝ) n₁ (n₂ - 1)).symm ▸ neg_one_pow_eq_of_even_sum ⟨n₁ + n₂ - 1, by omega⟩
  have hs2 : (-1 : ℝ) ^ (n₁ - 1) * (-1 : ℝ) ^ n₂ = (-1 : ℝ) ^ (n₁ + n₂ - 1) :=
    (pow_add (-1 : ℝ) (n₁ - 1) n₂).symm ▸ neg_one_pow_eq_of_even_sum ⟨n₁ + n₂ - 1, by omega⟩
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : M ≠ 1))
  calc _ = ((-1 : ℝ) ^ n₁ * (-1 : ℝ) ^ (n₂ - 1)) *
          ((n₂ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₂ : ℝ) - 1) / (2 * ((M : ℝ) - 1))) *
          (Polynomial.paraJacobiBoundaryConst ℝ N M n₁ *
            Polynomial.paraJacobiBoundaryConst ℝ N M n₂ * lam₁ * lam₂) -
        ((-1 : ℝ) ^ (n₁ - 1) * (-1 : ℝ) ^ n₂) *
          ((n₁ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₁ : ℝ) - 1) / (2 * ((M : ℝ) - 1))) *
          (Polynomial.paraJacobiBoundaryConst ℝ N M n₁ *
            Polynomial.paraJacobiBoundaryConst ℝ N M n₂ * lam₁ * lam₂) := by ring
    _ = _ := by rw [hs1, hs2]; field_simp [hM1_ne]; ring

/-- Exact `2 × 2` polynomial Wronskian at `z = +1` (repaired Eq. (5.12) with swapped parameters
`(M, N)` in `Polynomial.paraJacobiBoundaryConst ℝ M N n_i`). -/
theorem twoStep_polyWronskian_eval_one (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn1 : n₁ < N + M)
    (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (hn2 : n₂ < N + M) (lam₁ lam₂ : ℝ) :
    (polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂]).eval 1 =
      (Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
        Polynomial.paraJacobiBoundaryConst ℝ M N n₂ / (8 * ((N : ℝ) - 1))) *
        (lam₁ + (-1 : ℝ) ^ (n₁ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₁) *
        (lam₂ + (-1 : ℝ) ^ (n₂ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₂) *
        (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂) := by
  rw [polyWronskian_two, eval_sub, eval_mul, eval_mul,
    Polynomial.eval_one_paraJacobiPoly ℝ N M n₁ (by omega) hn1N hn1M hn1 lam₁,
    Polynomial.eval_one_paraJacobiPoly ℝ N M n₂ (by omega) hn2N hn2M hn2 lam₂,
    eval_one_derivative_paraJacobiPoly N M n₁ hN hM hn1N hn1M hn1 lam₁,
    eval_one_derivative_paraJacobiPoly N M n₂ hN hM hn2N hn2M hn2 lam₂,
    tdptNegEnergy_sub_tdptNegEnergy]
  have hsq : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hM_eq : (-1 : ℝ) ^ (n₁ - M) * (-1 : ℝ) ^ (n₂ - M) =
      (-1 : ℝ) ^ (n₁ - N) * (-1 : ℝ) ^ (n₂ - N) := by
    rw [← pow_add, ← pow_add]
    exact neg_one_pow_eq_of_even_sum ⟨n₁ + n₂ - M - N, by omega⟩
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  rw [Polynomial.paraJacobiReflectMap_def, Polynomial.paraJacobiReflectMap_def,
    pow_succ (-1 : ℝ) (n₁ - N), pow_succ (-1 : ℝ) (n₂ - N)]
  set s₁ : ℝ := (-1 : ℝ) ^ (n₁ - N); set s₂ : ℝ := (-1 : ℝ) ^ (n₂ - N)
  have hs1 : s₁ ^ 2 = 1 := hsq _; have hs2 : s₂ ^ 2 = 1 := hsq _
  calc Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
        ((-1 : ℝ) ^ (n₁ - M) * (s₁ * -1 * lam₁ + Polynomial.paraJacobiCritParam ℝ N M n₁)) *
        ((n₂ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₂ : ℝ) - 1) / (2 * ((N : ℝ) - 1)) *
          Polynomial.paraJacobiBoundaryConst ℝ M N n₂ *
          ((-1 : ℝ) ^ (n₂ - M) * (s₂ * -1 * lam₂ + Polynomial.paraJacobiCritParam ℝ N M n₂))) -
      (n₁ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₁ : ℝ) - 1) / (2 * ((N : ℝ) - 1)) *
        Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
        ((-1 : ℝ) ^ (n₁ - M) * (s₁ * -1 * lam₁ + Polynomial.paraJacobiCritParam ℝ N M n₁)) *
        (Polynomial.paraJacobiBoundaryConst ℝ M N n₂ *
          ((-1 : ℝ) ^ (n₂ - M) * (s₂ * -1 * lam₂ + Polynomial.paraJacobiCritParam ℝ N M n₂)))
    = ((-1 : ℝ) ^ (n₁ - M) * (-1 : ℝ) ^ (n₂ - M)) *
        (Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
          Polynomial.paraJacobiBoundaryConst ℝ M N n₂) *
        (s₁ * -1 * lam₁ + Polynomial.paraJacobiCritParam ℝ N M n₁) *
        (s₂ * -1 * lam₂ + Polynomial.paraJacobiCritParam ℝ N M n₂) *
        (((n₂ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₂ : ℝ) - 1) -
          (n₁ : ℝ) * ((N : ℝ) + (M : ℝ) - (n₁ : ℝ) - 1)) / (2 * ((N : ℝ) - 1))) := by ring
    _ = _ := by
      rw [hM_eq]; field_simp [hN1_ne]; ring_nf; simp only [hs1, hs2]; ring

private lemma oneStep_nodeless_Icc_iff (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hnN : N ≤ n) (hnM : M ≤ n) (hnm : n < N + M) (lam : ℝ) :
    (∀ z ∈ Set.Icc (-1 : ℝ) 1, (Polynomial.paraJacobiPoly ℝ N M n lam).eval z ≠ 0) ↔
      twoStepFirstCond N M n lam := by
  let P := Polynomial.paraJacobiPoly ℝ N M n lam
  let ψ := tdptParaJacobiWave N M n lam
  have hψ_nz : ∃ x ∈ Set.Ioo 0 (π / 2), ψ x ≠ 0 := by
    by_contra hall; push Not at hall
    exact Polynomial.paraJacobiPoly_ne_zero ℝ N M n hnN hnM lam
      (Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun z hz ↦ by
          obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
          have h0 := hall x hx; dsimp only [ψ] at h0; rw [tdptParaJacobiWave_def, mul_eq_zero] at h0
          exact h0.resolve_left (tdptNegOne_ne_zero N M hx)))
  obtain ⟨hsimp, hsub⟩ := schrodinger_at_most_one_zero_and_simple_of_lt_energy
    (tdptNegEnergy_neg hnm) (continuousOn_tdptPotential N M)
    ((contDiffOn_tdptGround N M).of_le le_top)
    ((contDiffOn_tdptParaJacobiWave N M n lam).of_le le_top)
    (fun x hx ↦ by simpa using schrodingerOp_tdptGround N M hx)
    (fun x hx ↦ schrodingerOp_tdptParaJacobiWave N M n hnN hnM lam hx)
    (fun x hx ↦ tdptGround_ne_zero N M hx) hψ_nz
  rw [poly_nodeless_Icc_of_wronskian_factor (W := ψ) (c := tdptNegOne N M) (P := P)
    (fun x _ ↦ tdptParaJacobiWave_def N M n lam x)
    (fun x hx ↦ (contDiffAt_tdptNegOne N M hx).differentiableAt (by norm_num)) hsimp hsub]
  dsimp only [P]
  rw [Polynomial.eval_neg_one_paraJacobiPoly ℝ N M n hM1 hnN hnM hnm lam,
    Polynomial.eval_one_paraJacobiPoly ℝ N M n hN1 hnN hnM hnm lam,
    Polynomial.paraJacobiReflectMap_def, twoStepFirstCond_def]
  have hb1 := Polynomial.paraJacobiBoundaryConst_pos ℝ N M n
  have hb2 := Polynomial.paraJacobiBoundaryConst_pos ℝ M N n
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - M) = (-1 : ℝ) ^ M :=
    (pow_add (-1 : ℝ) n (n - M)).symm ▸ neg_one_pow_eq_of_even_sum ⟨n, by omega⟩
  rw [show (-1 : ℝ) ^ n * lam * Polynomial.paraJacobiBoundaryConst ℝ N M n *
        (Polynomial.paraJacobiBoundaryConst ℝ M N n *
          ((-1 : ℝ) ^ (n - M) *
            ((-1 : ℝ) ^ (n - N + 1) * lam + Polynomial.paraJacobiCritParam ℝ N M n))) =
      (Polynomial.paraJacobiBoundaryConst ℝ N M n *
          Polynomial.paraJacobiBoundaryConst ℝ M N n) *
        (lam * ((-1 : ℝ) ^ M *
          ((-1 : ℝ) ^ (n - N + 1) * lam + Polynomial.paraJacobiCritParam ℝ N M n))) by
      rw [← hsign]; ring]
  exact mul_pos_iff_of_pos_left (mul_pos hb1 hb2)

private lemma continuousOn_darbouxPotential_of_contDiffOn {V f : ℝ → ℝ}
    (hV : ContinuousOn V (Set.Ioo 0 (π / 2))) (hf : ContDiffOn ℝ ⊤ f (Set.Ioo 0 (π / 2)))
    (hnz : ∀ x ∈ Set.Ioo 0 (π / 2), f x ≠ 0) :
    ContinuousOn (ODE.darbouxPotential V f) (Set.Ioo 0 (π / 2)) := by
  refine hV.sub (continuousOn_const.mul fun x hx ↦ ?_)
  have hlog_eq : (fun t : ℝ ↦ Real.log |f t|) = fun t : ℝ ↦ Real.log (f t ^ 2) / 2 := by
    ext t; rw [← sq_abs, Real.log_pow]; push_cast; ring
  have hlog_cd : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ Real.log |f t|) x := by
    rw [hlog_eq]
    exact (((hf.contDiffAt (isOpen_Ioo.mem_nhds hx)).pow 2).log
      (pow_ne_zero 2 (hnz x hx))).div_const 2
  exact (((hlog_cd.of_le (by norm_num : (3 : ℕ∞ω) ≤ ⊤)).derivWithin (m := 2)
    (by norm_num)).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt

private lemma wronskian_paraJacobiWave_eq {N M n₁ n₂ : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ODE.analyticWronskian
        ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x =
      -2 * tdptNegOne N M x ^ 2 * Real.sin (2 * x) *
        (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x)) := by
  let F : Fin 2 → ℝ → ℝ :=
    ![fun z ↦ (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).eval z,
      fun z ↦ (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).eval z]
  have hfn : ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] =
      fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t)) := by
    ext j t; fin_cases j <;> simp [F, tdptParaJacobiWave_def]
  rw [hfn, analyticWronskian_tdptNegOne_mul_comp_cos2 N M F hx
    (fun j ↦ by fin_cases j <;> exact (contDiffAt_poly_eval _ _).of_le le_top),
    twoStepPolyT_eq_polyWronskian N M n₁ n₂ hN hM hn1N hn1M hn2N hn2M lam₁ lam₂,
    eval_polyWronskian,
    show (fun j t ↦ (![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂] j).eval t) = F from
        funext fun j ↦ funext fun t ↦ by fin_cases j <;> rfl]
  ring

private lemma twoStep_boundary_prod_pos_iff {N M n₁ n₂ : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (hn21 : n₂ < n₁) {lam₁ lam₂ : ℝ}
    (h1 : twoStepFirstCond N M n₁ lam₁) :
    0 < ((-1 : ℝ) ^ (n₁ + n₂ - 1) *
          (Polynomial.paraJacobiBoundaryConst ℝ N M n₁ *
            Polynomial.paraJacobiBoundaryConst ℝ N M n₂ / (8 * ((M : ℝ) - 1))) *
          (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂) * lam₁ * lam₂) *
        ((Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
            Polynomial.paraJacobiBoundaryConst ℝ M N n₂ / (8 * ((N : ℝ) - 1))) *
          (lam₁ + (-1 : ℝ) ^ (n₁ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₁) *
          (lam₂ + (-1 : ℝ) ^ (n₂ - N + 1) * Polynomial.paraJacobiCritParam ℝ N M n₂) *
          (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂)) ↔
      twoStepSecondCond N M n₂ lam₂ := by
  have hb1 := Polynomial.paraJacobiBoundaryConst_pos ℝ N M n₁
  have hb2 := Polynomial.paraJacobiBoundaryConst_pos ℝ N M n₂
  have hb1' := Polynomial.paraJacobiBoundaryConst_pos ℝ M N n₁
  have hb2' := Polynomial.paraJacobiBoundaryConst_pos ℝ M N n₂
  have hM_pos : (0 : ℝ) < 8 * ((M : ℝ) - 1) := by have : (2 : ℝ) ≤ M := mod_cast hM; linarith
  have hN_pos : (0 : ℝ) < 8 * ((N : ℝ) - 1) := by have : (2 : ℝ) ≤ N := mod_cast hN; linarith
  have hE_pos : 0 < tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂ :=
    sub_pos.mpr (tdptNegEnergy_lt_of_lt hn2N hn2M hn21)
  set P_const : ℝ :=
    (Polynomial.paraJacobiBoundaryConst ℝ N M n₁ *
      Polynomial.paraJacobiBoundaryConst ℝ N M n₂ / (8 * ((M : ℝ) - 1))) *
    (Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
      Polynomial.paraJacobiBoundaryConst ℝ M N n₂ / (8 * ((N : ℝ) - 1))) *
    (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂) ^ 2
  have hP_pos : 0 < P_const := by positivity
  rw [twoStepFirstCond_def] at h1; rw [twoStepSecondCond_def]
  have h1' : (-1 : ℝ) ^ (n₁ - N + 1) = -(-1 : ℝ) ^ (n₁ - N) := by rw [pow_succ]; ring
  have h2' : (-1 : ℝ) ^ (n₂ - N + 1) = -(-1 : ℝ) ^ (n₂ - N) := by rw [pow_succ]; ring
  have hsign : (-1 : ℝ) ^ (n₁ + n₂ - 1) = -((-1 : ℝ) ^ (n₁ - N) * (-1 : ℝ) ^ (n₂ - N)) := by
    rw [← pow_add, neg_one_pow_eq_of_even_sum (b := (n₁ - N + 1) + (n₂ - N))
      ⟨n₁ + n₂ - N, by omega⟩, show (n₁ - N + 1) + (n₂ - N) = (n₁ - N) + (n₂ - N) + 1 by omega,
      pow_succ]; ring
  have hsq : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [h1'] at h1
  set s₁ : ℝ := (-1 : ℝ) ^ (n₁ - N); set s₂ : ℝ := (-1 : ℝ) ^ (n₂ - N)
  have hs1 : s₁ ^ 2 = 1 := hsq _; have hs2 : s₂ ^ 2 = 1 := hsq _
  have hsM : (-1 : ℝ) ^ (M * 2) = 1 := by rw [mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [h2', h1', hsign, show (-(s₁ * s₂) * (Polynomial.paraJacobiBoundaryConst ℝ N M n₁ *
        Polynomial.paraJacobiBoundaryConst ℝ N M n₂ / (8 * ((M : ℝ) - 1))) *
      (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂) * lam₁ * lam₂) *
    ((Polynomial.paraJacobiBoundaryConst ℝ M N n₁ *
        Polynomial.paraJacobiBoundaryConst ℝ M N n₂ / (8 * ((N : ℝ) - 1))) *
      (lam₁ + -s₁ * Polynomial.paraJacobiCritParam ℝ N M n₁) *
      (lam₂ + -s₂ * Polynomial.paraJacobiCritParam ℝ N M n₂) *
      (tdptNegEnergy N M n₁ - tdptNegEnergy N M n₂)) =
    (P_const * (lam₁ * ((-1 : ℝ) ^ M * (-s₁ * lam₁ + Polynomial.paraJacobiCritParam ℝ N M n₁)))) *
    (lam₂ * ((-1 : ℝ) ^ M * (s₂ * lam₂ - Polynomial.paraJacobiCritParam ℝ N M n₂))) by
      dsimp only [P_const]; ring_nf; simp only [hs1, hs2, hsM]; ring]
  exact mul_pos_iff_of_pos_left (mul_pos hP_pos h1)

private lemma twoStepPolyT_ne_zero {N M n₁ n₂ : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (hne : n₁ ≠ n₂)
    (lam₁ lam₂ : ℝ) : twoStepPolyT N M n₁ n₂ lam₁ lam₂ ≠ 0 := by
  rw [twoStepPolyT_eq_polyWronskian N M n₁ n₂ hN hM hn1N hn1M hn2N hn2M lam₁ lam₂]
  have hdeg : ∀ j : Fin 2,
      (![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
        Polynomial.paraJacobiPoly ℝ N M n₂ lam₂] j).natDegree = if j = 0 then n₁ else n₂ := by
    intro j; fin_cases j <;> simp [Polynomial.natDegree_paraJacobiPoly, hn1N, hn1M, hn2N, hn2M]
  refine (natDegree_and_leadingCoeff_polyWronskian _
    (fun j ↦ by
      fin_cases j <;> [exact Polynomial.paraJacobiPoly_ne_zero ℝ N M n₁ hn1N hn1M lam₁;
        exact Polynomial.paraJacobiPoly_ne_zero ℝ N M n₂ hn2N hn2M lam₂])
    (fun j ↦ by rw [hdeg j]; split_ifs <;> omega)
    (fun j₁ j₂ h ↦ by
      have h' : (if j₁ = 0 then n₁ else n₂) = if j₂ = 0 then n₁ else n₂ := by
        simpa [hdeg j₁, hdeg j₂] using h
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all)).1

/-- Nodelessness of the denominator polynomial `T_{n₁n₂}^{(-N,-M)}` on `[-1, 1]` together with
one-step regularity of `λ₁` is equivalent to `twoStepRegCond`. -/
theorem twoStep_polyWronskian_ne_zero_Icc_iff (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hmax : max N M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) (lam₁ lam₂ : ℝ) :
    (twoStepFirstCond N M n₁ lam₁ ∧
      ∀ z ∈ Set.Icc (-1 : ℝ) 1, (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval z ≠ 0) ↔
      twoStepRegCond N M n₁ n₂ lam₁ lam₂ := by
  have hn2N : N ≤ n₂ := le_trans (le_max_left N M) hmax
  have hn2M : M ≤ n₂ := le_trans (le_max_right N M) hmax
  have hn1N : N ≤ n₁ := le_trans hn2N hn21.le
  have hn1M : M ≤ n₁ := le_trans hn2M hn21.le
  rw [twoStepRegCond_iff, and_congr_right_iff]
  intro h1
  have hP1_icc := (oneStep_nodeless_Icc_iff N M n₁ (by omega) (by omega) hn1N hn1M hn1 lam₁).mpr h1
  let ψ₁ := tdptParaJacobiWave N M n₁ lam₁
  let ψ₂ := tdptParaJacobiWave N M n₂ lam₂
  let T := twoStepPolyT N M n₁ n₂ lam₁ lam₂
  have hψ₁_nz : ∀ x ∈ Set.Ioo 0 (π / 2), ψ₁ x ≠ 0 := fun x hx ↦ by
    dsimp only [ψ₁]; rw [tdptParaJacobiWave_def]
    exact mul_ne_zero (tdptNegOne_ne_zero N M hx)
      (hP1_icc _ (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx)))
  let V₁ := ODE.darbouxPotential (tdptPotential N M) ψ₁
  let g₁ : ℝ → ℝ := fun x ↦ (ψ₁ x)⁻¹
  let u₂ : ℝ → ℝ := ODE.darbouxTransform ψ₁ ψ₂
  have hV₁_cont := continuousOn_darbouxPotential_of_contDiffOn (continuousOn_tdptPotential N M)
    (contDiffOn_tdptParaJacobiWave N M n₁ lam₁) hψ₁_nz
  have hcd1 : ∀ x ∈ Set.Ioo 0 (π / 2), ContDiffAt ℝ ⊤ ψ₁ x :=
    fun x hx ↦ contDiffAt_tdptParaJacobiWave N M n₁ lam₁ hx
  have hcd2 : ∀ x ∈ Set.Ioo 0 (π / 2), ContDiffAt ℝ ⊤ ψ₂ x :=
    fun x hx ↦ contDiffAt_tdptParaJacobiWave N M n₂ lam₂ hx
  have hode1 : ∀ x ∈ Set.Ioo 0 (π / 2),
      ODE.schrodingerOp (tdptPotential N M) ψ₁ =ᶠ[𝓝 x] fun t ↦ tdptNegEnergy N M n₁ * ψ₁ t :=
    fun x hx ↦ eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      schrodingerOp_tdptParaJacobiWave N M n₁ hn1N hn1M lam₁ ht
  have hode2 : ∀ x ∈ Set.Ioo 0 (π / 2),
      ODE.schrodingerOp (tdptPotential N M) ψ₂ =ᶠ[𝓝 x] fun t ↦ tdptNegEnergy N M n₂ * ψ₂ t :=
    fun x hx ↦ eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      schrodingerOp_tdptParaJacobiWave N M n₂ hn2N hn2M lam₂ ht
  have hg₁_cd : ContDiffOn ℝ 2 g₁ (Set.Ioo 0 (π / 2)) :=
    fun x hx ↦ ((hcd1 x hx).inv (hψ₁_nz x hx)).of_le le_top |>.contDiffWithinAt
  have hu₂_cd : ContDiffOn ℝ 2 u₂ (Set.Ioo 0 (π / 2)) := fun x hx ↦
    ((ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦ by
      fin_cases j <;> [exact (hcd1 x hx).of_le le_top; exact (hcd2 x hx).of_le le_top]).div
      ((hcd1 x hx).of_le le_top) (hψ₁_nz x hx)).contDiffWithinAt
  have hg₁_ode : ∀ x ∈ Set.Ioo 0 (π / 2), ODE.schrodingerOp V₁ g₁ x = tdptNegEnergy N M n₁ * g₁ x :=
    fun x hx ↦ schrodingerOp_darbouxPotential_inv
      ((hcd1 x hx).of_le le_top) (hψ₁_nz x hx) (hode1 x hx)
  have hu₂_ode : ∀ x ∈ Set.Ioo 0 (π / 2), ODE.schrodingerOp V₁ u₂ x = tdptNegEnergy N M n₂ * u₂ x :=
    fun x hx ↦ ODE.schrodingerOp_darbouxTransform
      ((hcd1 x hx).of_le le_top) ((hcd2 x hx).of_le le_top) (hψ₁_nz x hx) (hode1 x hx) (hode2 x hx)
  have hT_ne : T ≠ 0 := twoStepPolyT_ne_zero hN hM hn1N hn1M hn2N hn2M hn21.ne' lam₁ lam₂
  let c : ℝ → ℝ := fun x ↦ -2 * tdptNegOne N M x ^ 2 * Real.sin (2 * x) / ψ₁ x
  have hu₂_eq : ∀ x ∈ Set.Ioo 0 (π / 2), u₂ x = c x * T.eval (Real.cos (2 * x)) := fun x hx ↦ by
    dsimp only [u₂, c, T, ψ₁, ψ₂]
    rw [ODE.darbouxTransform_def,
      wronskian_paraJacobiWave_eq hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ hx]; ring
  have hc_ne : ∀ x ∈ Set.Ioo 0 (π / 2), c x ≠ 0 := fun x hx ↦
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (tdptNegOne_ne_zero N M hx)))
      (sin_two_mul_pos_of_mem_Ioo hx).ne') (hψ₁_nz x hx)
  have hu₂_nz : ∃ x ∈ Set.Ioo 0 (π / 2), u₂ x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hT_ne (Polynomial.eq_zero_of_infinite_isRoot T
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun z hz ↦ by
        obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo hz
        exact (mul_eq_zero.mp (by rw [← hu₂_eq x hx]; exact hall x hx)).resolve_left (hc_ne x hx)))
  obtain ⟨hsimp, hsub⟩ := schrodinger_at_most_one_zero_and_simple_of_lt_energy
    (tdptNegEnergy_lt_of_lt hn2N hn2M hn21) hV₁_cont hg₁_cd hu₂_cd hg₁_ode hu₂_ode
    (fun x hx ↦ inv_ne_zero (hψ₁_nz x hx)) hu₂_nz
  have hc_diff : ∀ x ∈ Set.Ioo 0 (π / 2), DifferentiableAt ℝ c x := fun x hx ↦
    ((((contDiffAt_tdptNegOne N M hx).differentiableAt (by norm_num)).pow 2 |>.const_mul
      (-2)).mul ((Real.hasDerivAt_sin (2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul 2)).differentiableAt).div
      ((hcd1 x hx).differentiableAt (by norm_num)) (hψ₁_nz x hx)
  rw [poly_nodeless_Icc_of_wronskian_factor hu₂_eq hc_diff hsimp hsub]
  dsimp only [T]
  rw [twoStepPolyT_eq_polyWronskian N M n₁ n₂ hN hM hn1N hn1M hn2N hn2M lam₁ lam₂,
    twoStep_polyWronskian_eval_neg_one N M n₁ n₂ hN hM hn1N hn1M hn1 hn2N hn2M (by omega) lam₁ lam₂,
    twoStep_polyWronskian_eval_one N M n₁ n₂ hN hM hn1N hn1M hn1 hn2N hn2M (by omega) lam₁ lam₂]
  exact twoStep_boundary_prod_pos_iff hN hM hn1N hn2N hn2M hn21 h1

/-- Sufficient condition: `twoStepRegCond` implies nodelessness of both the first seed
`ψ_{-n₁-1}` and the `2 × 2` Wronskian `W(ψ_{-n₁-1}, ψ_{-n₂-1})` on `(0, π/2)`. -/
theorem twoStep_nodeless_Ioo_of_regCond (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hmax : max N M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) (lam₁ lam₂ : ℝ)
    (hreg : twoStepRegCond N M n₁ n₂ lam₁ lam₂) :
    (∀ x ∈ Set.Ioo 0 (π / 2), tdptParaJacobiWave N M n₁ lam₁ x ≠ 0) ∧
      ∀ x ∈ Set.Ioo 0 (π / 2),
        ODE.analyticWronskian
          ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x ≠ 0 := by
  have hn2N : N ≤ n₂ := le_trans (le_max_left N M) hmax
  have hn2M : M ≤ n₂ := le_trans (le_max_right N M) hmax
  have hn1N : N ≤ n₁ := le_trans hn2N hn21.le
  have hn1M : M ≤ n₁ := le_trans hn2M hn21.le
  obtain ⟨h1, hT⟩ :=
    (twoStep_polyWronskian_ne_zero_Icc_iff N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂).mpr hreg
  have hP1 := (oneStep_nodeless_Icc_iff N M n₁ (by omega) (by omega) hn1N hn1M hn1 lam₁).mpr h1
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [tdptParaJacobiWave_def]
    exact mul_ne_zero (tdptNegOne_ne_zero N M hx)
      (hP1 _ (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx)))
  · rw [wronskian_paraJacobiWave_eq hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ hx]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (tdptNegOne_ne_zero N M hx)))
        (sin_two_mul_pos_of_mem_Ioo hx).ne') (hT _ (Ioo_subset_Icc_self (cos_two_mul_mem_Ioo hx)))

/-- Repaired open-interval nodelessness equivalence (Eqs. (5.5)–(5.18)): nonvanishing on
`(0, π/2)` together with nonvanishing of the polynomial Wronskian and first seed at the endpoints
`z = ±1` is equivalent to `twoStepRegCond`. -/
theorem twoStep_nodeless_Ioo_iff (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hmax : max N M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) (lam₁ lam₂ : ℝ) :
    ((∀ x ∈ Set.Ioo 0 (π / 2), tdptParaJacobiWave N M n₁ lam₁ x ≠ 0) ∧
      (∀ x ∈ Set.Ioo 0 (π / 2),
        ODE.analyticWronskian
          ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x ≠ 0) ∧
      (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).eval (-1) ≠ 0 ∧
      (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).eval 1 ≠ 0 ∧
      (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (-1) ≠ 0 ∧
      (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval 1 ≠ 0) ↔
      twoStepRegCond N M n₁ n₂ lam₁ lam₂ := by
  have hn2N : N ≤ n₂ := le_trans (le_max_left N M) hmax
  have hn2M : M ≤ n₂ := le_trans (le_max_right N M) hmax
  have hn1N : N ≤ n₁ := le_trans hn2N hn21.le
  have hn1M : M ≤ n₁ := le_trans hn2M hn21.le
  constructor
  · rintro ⟨hψ₁, hW, hm1, hp1, hTm1, hTp1⟩
    have hP1_icc : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).eval z ≠ 0 := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hlo; · exact hm1
      rcases eq_or_lt_of_le hz.2 with rfl | hhi; · exact hp1
      obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo ⟨hlo, hhi⟩
      have h0 := hψ₁ x hx; rw [tdptParaJacobiWave_def] at h0; exact right_ne_zero_of_mul h0
    have hT_icc : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval z ≠ 0 := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hlo; · exact hTm1
      rcases eq_or_lt_of_le hz.2 with rfl | hhi; · exact hTp1
      obtain ⟨x, hx, rfl⟩ := exists_cos_two_mul_eq_of_mem_Ioo ⟨hlo, hhi⟩
      have h0 := hW x hx
      rw [wronskian_paraJacobiWave_eq hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ hx] at h0
      exact right_ne_zero_of_mul h0
    exact (twoStep_polyWronskian_ne_zero_Icc_iff N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂).mp
      ⟨(oneStep_nodeless_Icc_iff N M n₁ (by omega) (by omega) hn1N hn1M hn1 lam₁).mp hP1_icc,
        hT_icc⟩
  · intro hreg
    obtain ⟨hψ₁, hW⟩ := twoStep_nodeless_Ioo_of_regCond N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂ hreg
    obtain ⟨h1, hT⟩ :=
      (twoStep_polyWronskian_ne_zero_Icc_iff N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂).mpr hreg
    have hP1 := (oneStep_nodeless_Icc_iff N M n₁ (by omega) (by omega) hn1N hn1M hn1 lam₁).mpr h1
    exact ⟨hψ₁, hW, hP1 (-1) (by norm_num), hP1 1 (by norm_num),
      hT (-1) (by norm_num), hT 1 (by norm_num)⟩

/-- Boundary-root counterexample showing why endpoint nonvanishing at `z = ±1` is necessary in
`twoStep_nodeless_Ioo_iff`: for `(N, M, n₁, n₂, λ₁, λ₂) = (3, 3, 4, 3, -1, 0)`, both `ψ_{-5}`
and `W(ψ_{-5}, ψ_{-4})` are nonzero everywhere on `(0, π/2)`, yet `twoStepRegCond` fails because
`T_{43}^{(-3,-3)}(-1; -1, 0) = 0`. -/
theorem twoStep_nodeless_Ioo_boundary_counterexample :
    (∀ x ∈ Set.Ioo 0 (π / 2), tdptParaJacobiWave 3 3 4 (-1) x ≠ 0) ∧
      (∀ x ∈ Set.Ioo 0 (π / 2),
        ODE.analyticWronskian
          ![tdptParaJacobiWave 3 3 4 (-1), tdptParaJacobiWave 3 3 3 0] x ≠ 0) ∧
      ¬ twoStepRegCond 3 3 4 3 (-1) 0 := by
  have hp4 : Polynomial.paraJacobiPoly ℝ 3 3 4 (-1) = X ^ 4 - 6 * X ^ 2 - 3 := by
    rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 3 3 4 (by norm_num) (by norm_num)
        (by norm_num) (-1), Polynomial.jacobiPoly_one, Polynomial.jacobiPoly_one]
    norm_num [Nat.factorial]; simp only [map_ofNat]; ring
  have hp3 : Polynomial.paraJacobiPoly ℝ 3 3 3 0 = (X + 1) ^ 3 := by
    rw [Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt ℝ 3 3 3 (by norm_num) (by norm_num)
        (by norm_num) 0, Polynomial.jacobiPoly_zero]
    norm_num [Nat.factorial]
  have hT_eq : twoStepPolyT 3 3 4 3 (-1) 0 =
      -(X + 1) ^ 2 * ((X ^ 2 + 2 * X - 1) ^ 2 + 4 * (X - 1) ^ 2 + 4) := by
    rw [twoStepPolyT_eq_polyWronskian 3 3 4 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (-1) 0, polyWronskian_two, hp4, hp3,
      show (X ^ 4 - 6 * X ^ 2 - 3 : ℝ[X]).derivative = 4 * X ^ 3 - 12 * X by
        simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_ofNat,
          map_natCast]; ring,
      show ((X + 1 : ℝ[X]) ^ 3).derivative = 3 * (X + 1) ^ 2 by
        rw [derivative_pow, show (X + 1 : ℝ[X]).derivative = 1 by simp]
        simp only [map_natCast]; ring]
    ring
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := cos_two_mul_mem_Ioo hx
    rw [tdptParaJacobiWave_def, hp4]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
    have hsq_lt : Real.cos (2 * x) ^ 2 < 1 := by nlinarith
    have hq_lt : Real.cos (2 * x) ^ 4 < 1 := by nlinarith [sq_nonneg (Real.cos (2 * x))]
    have hneg : Real.cos (2 * x) ^ 4 - 6 * Real.cos (2 * x) ^ 2 - 3 < 0 := by
      linarith [sq_nonneg (Real.cos (2 * x))]
    exact mul_ne_zero (tdptNegOne_ne_zero 3 3 hx) hneg.ne
  · obtain ⟨hlo, hhi⟩ := cos_two_mul_mem_Ioo hx
    rw [wronskian_paraJacobiWave_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (-1) 0 hx, hT_eq]
    simp only [eval_mul, eval_neg, eval_pow, eval_add, eval_sub, eval_X, eval_one, eval_ofNat]
    have h1 : 0 < (Real.cos (2 * x) + 1) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < (Real.cos (2 * x) ^ 2 + 2 * Real.cos (2 * x) - 1) ^ 2 +
        4 * (Real.cos (2 * x) - 1) ^ 2 + 4 := by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (tdptNegOne_ne_zero 3 3 hx))) (sin_two_mul_pos_of_mem_Ioo hx).ne')
      (mul_ne_zero (neg_ne_zero.mpr h1.ne') h2.ne')
  · rw [twoStepRegCond_iff, twoStepSecondCond_def]; simp

/-! ### 3. Two-Step Extended Potential, Eigenstates, and `L²` Orthogonality (Eqs. (5.19)–(5.34)) -/

/-- Two-step Darboux–Crum extended TDPT potential `V^{(-n₁-1,-n₂-1)}(x; N, M; λ₁, λ₂)`
(Eq. (5.19)). -/
def twoStepPotential (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (x : ℝ) : ℝ :=
  ODE.crumPotential (tdptPotential N M)
    ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x

/-- Definitional formula for `twoStepPotential`. -/
theorem twoStepPotential_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (x : ℝ) :
    twoStepPotential N M n₁ n₂ lam₁ lam₂ x =
      ODE.crumPotential (tdptPotential N M)
        ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x := rfl

/-- Rational-extension formula for `twoStepPotential` (Eq. (5.23)). -/
theorem twoStepPotential_eq (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2))
    (hT : (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x)) ≠ 0) :
    twoStepPotential N M n₁ n₂ lam₁ lam₂ x =
      tdptPotential ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) x + tdptStepEnergy N M 2 -
        8 * (1 - Real.cos (2 * x) ^ 2) *
          deriv (deriv (fun z ↦ Real.log |(twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval z|))
            (Real.cos (2 * x)) +
        8 * Real.cos (2 * x) *
          deriv (fun z ↦ Real.log |(twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval z|)
            (Real.cos (2 * x)) := by
  let F : Fin 2 → ℝ → ℝ :=
    ![fun z ↦ (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).eval z,
      fun z ↦ (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).eval z]
  have hfn : ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] =
      fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t)) := by
    ext j t; fin_cases j <;> simp [F, tdptParaJacobiWave_def]
  have hW_eq : ODE.analyticWronskian F = fun z ↦ (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval z := by
    ext z
    rw [twoStepPolyT_eq_polyWronskian N M n₁ n₂ hN hM hn1N hn1M hn2N hn2M lam₁ lam₂,
      eval_polyWronskian]
    congr 1; ext j t; fin_cases j <;> rfl
  rw [twoStepPotential_def, hfn, crumPotential_tdptNegOne_mul N M (by omega) hN hM F
    (fun j z _ ↦ by
      fin_cases j <;> exact ((contDiffAt_poly_eval _ z).of_le le_top).contDiffWithinAt)
    hx (by rw [hW_eq]; exact hT), hW_eq]

/-- First added ground/low-lying eigenstate `ψ_{-n₁-1}^{(-n₁-1,-n₂-1)}` at energy `E_{-n₁-1}`
(Eq. (5.25)). -/
def twoStepGroundWave1 (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (x : ℝ) : ℝ :=
  tdptParaJacobiWave N M n₂ lam₂ x /
    ODE.analyticWronskian ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x

/-- Definitional formula for `twoStepGroundWave1`. -/
theorem twoStepGroundWave1_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (x : ℝ) :
    twoStepGroundWave1 N M n₁ n₂ lam₁ lam₂ x =
      tdptParaJacobiWave N M n₂ lam₂ x /
        ODE.analyticWronskian
          ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x := rfl

/-- Second added ground/low-lying eigenstate `ψ_{-n₂-1}^{(-n₁-1,-n₂-1)}` at energy `E_{-n₂-1}`
(Eq. (5.26)). -/
def twoStepGroundWave2 (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (x : ℝ) : ℝ :=
  tdptParaJacobiWave N M n₁ lam₁ x /
    ODE.analyticWronskian ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x

/-- Definitional formula for `twoStepGroundWave2`. -/
theorem twoStepGroundWave2_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (x : ℝ) :
    twoStepGroundWave2 N M n₁ n₂ lam₁ lam₂ x =
      tdptParaJacobiWave N M n₁ lam₁ x /
        ODE.analyticWronskian
          ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂] x := rfl

/-- `k`-th excited eigenstate `ψ_k^{(-n₁-1,-n₂-1)}` at energy `E_k` (Eq. (5.24)). -/
def twoStepExcitedWave (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ODE.crumTransform ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂]
    (tdptWave (N : ℝ) (M : ℝ) k) x

/-- Definitional formula for `twoStepExcitedWave`. -/
theorem twoStepExcitedWave_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (k : ℕ) (x : ℝ) :
    twoStepExcitedWave N M n₁ n₂ lam₁ lam₂ k x =
      ODE.crumTransform ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂]
        (tdptWave (N : ℝ) (M : ℝ) k) x := rfl

private lemma tdptNegOne_mul_rpow_eq (N M : ℕ) (a b : ℝ)
    (ha : (-(N : ℝ) + 1 / 2) / 2 + a = (((N - 2 : ℕ) : ℝ) + 1 / 2) / 2)
    (hb : (-(M : ℝ) + 1 / 2) / 2 + b = (((M - 2 : ℕ) : ℝ) + 1 / 2) / 2)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    tdptNegOne N M x * (1 - Real.cos (2 * x)) ^ a * (1 + Real.cos (2 * x)) ^ b =
      tdptGround ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) x := by
  have h1 := one_sub_cos_two_mul_pos hx; have h2 := one_add_cos_two_mul_pos hx
  rw [tdptNegOne_def, tdptGround_def, tdptGround_def,
    show (1 - Real.cos (2 * x)) ^ ((-(N : ℝ) + 1 / 2) / 2) *
        (1 + Real.cos (2 * x)) ^ ((-(M : ℝ) + 1 / 2) / 2) *
        (1 - Real.cos (2 * x)) ^ a * (1 + Real.cos (2 * x)) ^ b =
      ((1 - Real.cos (2 * x)) ^ ((-(N : ℝ) + 1 / 2) / 2) * (1 - Real.cos (2 * x)) ^ a) *
      ((1 + Real.cos (2 * x)) ^ ((-(M : ℝ) + 1 / 2) / 2) * (1 + Real.cos (2 * x)) ^ b) by ring,
    ← Real.rpow_add h1, ← Real.rpow_add h2, ha, hb]

private lemma tdptNegOne_mul_sin_two_mul_inv (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    (tdptNegOne N M x * Real.sin (2 * x))⁻¹ =
      tdptGround ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) x := by
  have h1 := one_sub_cos_two_mul_pos hx; have h2 := one_add_cos_two_mul_pos hx
  have hs := sin_two_mul_pos_of_mem_Ioo hx
  have hsin : Real.sin (2 * x) =
      (1 - Real.cos (2 * x)) ^ (1 / 2 : ℝ) * (1 + Real.cos (2 * x)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow h1.le h2.le,
      show (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) = Real.sin (2 * x) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (2 * x)],
      ← Real.rpow_natCast (Real.sin (2 * x)) 2, ← Real.rpow_mul hs.le]; norm_num
  rw [tdptNegOne_def, tdptGround_def, hsin]
  simp only [mul_inv_rev, ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le]
  rw [Nat.cast_sub hN, Nat.cast_sub hM, Nat.cast_ofNat,
    show ((1 + Real.cos (2 * x)) ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (2 * x)) ^ (-(1 / 2 : ℝ))) *
        ((1 + Real.cos (2 * x)) ^ (-((-(M : ℝ) + 1 / 2) / 2)) *
          (1 - Real.cos (2 * x)) ^ (-((-(N : ℝ) + 1 / 2) / 2))) =
      ((1 - Real.cos (2 * x)) ^ (-(1 / 2 : ℝ)) *
        (1 - Real.cos (2 * x)) ^ (-((-(N : ℝ) + 1 / 2) / 2))) *
      ((1 + Real.cos (2 * x)) ^ (-(1 / 2 : ℝ)) *
        (1 + Real.cos (2 * x)) ^ (-((-(M : ℝ) + 1 / 2) / 2))) by ring,
    ← Real.rpow_add h1, ← Real.rpow_add h2]
  congr 1 <;> congr 1 <;> ring

/-- Rational representation of `twoStepGroundWave1` in terms of `twoStepPolyQ ... (-n₁ - 1)` and
`twoStepPolyT` (Eqs. (5.25) & (5.27)). -/
theorem twoStepGroundWave1_eq (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    twoStepGroundWave1 N M n₁ n₂ lam₁ lam₂ x =
      -(1 / 2 : ℝ) * tdptGround ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) x *
        ((twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (-(n₁ : ℤ) - 1)).eval (Real.cos (2 * x)) /
          (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x))) := by
  rw [twoStepGroundWave1_def, tdptParaJacobiWave_def,
    wronskian_paraJacobiWave_eq hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ hx,
    twoStepPolyQ_neg_one, ← tdptNegOne_mul_sin_two_mul_inv N M hN hM hx]
  have hne : tdptNegOne N M x ≠ 0 := tdptNegOne_ne_zero N M hx
  by_cases hT : (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x)) = 0
  · simp [hT]
  field_simp [hne, hT]

/-- Rational representation of `twoStepGroundWave2` in terms of `twoStepPolyQ ... (-n₂ - 1)` and
`twoStepPolyT` (Eqs. (5.26) & (5.27)). -/
theorem twoStepGroundWave2_eq (N M n₁ n₂ : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (hne : n₂ ≠ n₁)
    (lam₁ lam₂ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    twoStepGroundWave2 N M n₁ n₂ lam₁ lam₂ x =
      -(1 / 2 : ℝ) * tdptGround ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) x *
        ((twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (-(n₂ : ℤ) - 1)).eval (Real.cos (2 * x)) /
          (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x))) := by
  rw [twoStepGroundWave2_def, tdptParaJacobiWave_def,
    wronskian_paraJacobiWave_eq hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ hx,
    twoStepPolyQ_neg_two N M n₁ n₂ hne lam₁ lam₂, ← tdptNegOne_mul_sin_two_mul_inv N M hN hM hx]
  have hne1 : tdptNegOne N M x ≠ 0 := tdptNegOne_ne_zero N M hx
  by_cases hT : (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x)) = 0
  · simp [hT]
  field_simp [hne1, hT]

private lemma polyWronskian_three_jacobi_seed (N M n₁ n₂ k : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ) :
    polyWronskian
        ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁, Polynomial.paraJacobiPoly ℝ N M n₂ lam₂,
          (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
            Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k] =
      (1 - X : ℝ[X]) ^ (N - 2) * (1 + X : ℝ[X]) ^ (M - 2) *
        twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (k : ℤ) := by
  let R : ℝ[X] := (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
    Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
  have hdet : polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂, R] =
      twoStepPolyT N M n₁ n₂ lam₁ lam₂ * R.derivative.derivative -
        twoStepPolyU N M n₁ n₂ lam₁ lam₂ * R.derivative +
        twoStepPolyV N M n₁ n₂ lam₁ lam₂ * R := by
    rw [polyWronskian_def, polyWronskianMatrix_def, Matrix.det_fin_three,
      twoStepPolyT_eq_polyWronskian N M n₁ n₂ (by omega) (by omega) hn1N hn1M hn2N hn2M lam₁ lam₂,
      polyWronskian_two, twoStepPolyU_eq_sub N M n₁ n₂ hN hM hn1N hn1M hn2N hn2M lam₁ lam₂,
      twoStepPolyV_eq_sub N M n₁ n₂ hN hM hn1N hn1M hn2N hn2M lam₁ lam₂]
    simp only [Matrix.of_apply, Fin.val_zero, Function.iterate_zero, id_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Fin.val_one, Fin.val_two,
      Function.iterate_succ_apply', Matrix.vecTail, Matrix.vecHead, Function.comp_apply]
    ring
  have hR0 : R = (1 - X : ℝ[X]) ^ (N - 2) * (1 + X : ℝ[X]) ^ (M - 2) *
      ((1 - X ^ 2 : ℝ[X]) ^ 2 * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k) := by
    change (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M * _ = _
    rw [show (1 - X : ℝ[X]) ^ N = (1 - X : ℝ[X]) ^ (N - 2) * (1 - X : ℝ[X]) ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ N)],
      show (1 + X : ℝ[X]) ^ M = (1 + X : ℝ[X]) ^ (M - 2) * (1 + X : ℝ[X]) ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]]; ring
  have hR1 : R.derivative = (1 - X : ℝ[X]) ^ (N - 2) * (1 + X : ℝ[X]) ^ (M - 2) *
      (-(2 * C ((k : ℝ) + 1)) * (1 - X ^ 2 : ℝ[X]) *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1)) := by
    have hd := jacobiPoly_mul_pow_iteratedDeriv 1 N M k (by omega) (by omega)
    rw [Function.iterate_one, Polynomial.paraJacobiFalling_def, Nat.descFactorial_one] at hd
    change R.derivative = _
    rw [hd, show C ((-2 : ℝ) ^ 1 * ↑(k + 1)) = -2 * (C (k : ℝ) + 1) by
        rw [Nat.cast_add, Nat.cast_one]
        simp only [map_mul, map_pow, map_neg, map_add, map_one, map_ofNat]; ring,
      show N - 1 = (N - 2) + 1 by omega, pow_succ, show M - 1 = (M - 2) + 1 by omega, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have hR2 : R.derivative.derivative = (1 - X : ℝ[X]) ^ (N - 2) * (1 + X : ℝ[X]) ^ (M - 2) *
      (4 * C ((k : ℝ) + 1) * C ((k : ℝ) + 2) *
        Polynomial.jacobiPoly ℝ ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) (k + 2)) := by
    have hd := jacobiPoly_mul_pow_iteratedDeriv 2 N M k (by omega) (by omega)
    change R.derivative.derivative = _
    rw [show (derivative^[2] R) = R.derivative.derivative from rfl] at hd
    rw [hd, Polynomial.paraJacobiFalling_def, Nat.descFactorial_succ, Nat.descFactorial_one,
      show k + 2 - 1 = k + 1 by omega,
      show C ((-2 : ℝ) ^ 2 * ↑((k + 1) * (k + 2))) = 4 * (C (k : ℝ) + 1) * (C (k : ℝ) + 2) by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        simp only [map_mul, map_pow, map_neg, map_add, map_one, map_ofNat]; ring]
    simp only [map_add, map_one, map_ofNat]; ring
  exact hdet.trans (by rw [hR2, hR1, hR0, twoStepPolyQ_nat]; ring)

private lemma wronskian_three_paraJacobi_tdptWave {N M n₁ n₂ k : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ODE.analyticWronskian
        ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂,
          tdptWave (N : ℝ) (M : ℝ) k] x =
      -8 * tdptNegOne N M x ^ 3 * Real.sin (2 * x) ^ 3 *
        (1 - Real.cos (2 * x)) ^ (N - 2) * (1 + Real.cos (2 * x)) ^ (M - 2) *
        (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (k : ℤ)).eval (Real.cos (2 * x)) := by
  let R : ℝ[X] := (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
    Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
  let F : Fin 3 → ℝ → ℝ :=
    ![fun z ↦ (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).eval z,
      fun z ↦ (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).eval z, fun z ↦ R.eval z]
  rw [ODE.analyticWronskian_congr (g := fun j t ↦ tdptNegOne N M t * F j (Real.cos (2 * t)))
      (fun j ↦ eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ by
        fin_cases j
        · simp [F, tdptParaJacobiWave_def]
        · simp [F, tdptParaJacobiWave_def]
        · change tdptWave (N : ℝ) (M : ℝ) k t = tdptNegOne N M t * R.eval (Real.cos (2 * t))
          dsimp only [R]; simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
          rw [tdptWave_def, ← tdptNegOne_mul_pow_eq_tdptGround N M ht]; ring),
    analyticWronskian_tdptNegOne_mul_comp_cos2 N M F hx
      (fun j ↦ by fin_cases j <;> exact (contDiffAt_poly_eval _ _).of_le le_top)]
  have hF_poly : ODE.analyticWronskian F (Real.cos (2 * x)) =
      (polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
        Polynomial.paraJacobiPoly ℝ N M n₂ lam₂, R]).eval (Real.cos (2 * x)) := by
    rw [eval_polyWronskian]; congr 1; ext j t; fin_cases j <;> rfl
  rw [hF_poly, polyWronskian_three_jacobi_seed N M n₁ n₂ k hN hM hn1N hn1M hn2N hn2M lam₁ lam₂]
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]; norm_num; ring

/-- Rational representation of `twoStepExcitedWave` in terms of `twoStepPolyQ ... k` and
`twoStepPolyT` (Eqs. (5.24) & (5.27)). -/
theorem twoStepExcitedWave_eq (N M n₁ n₂ : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (lam₁ lam₂ : ℝ)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    twoStepExcitedWave N M n₁ n₂ lam₁ lam₂ k x =
      4 * tdptGround ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) x *
        ((twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (k : ℤ)).eval (Real.cos (2 * x)) /
          (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x))) := by
  have hsnoc : Fin.snoc ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂]
      (tdptWave (N : ℝ) (M : ℝ) k) =
      ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂,
        tdptWave (N : ℝ) (M : ℝ) k] := by ext j; fin_cases j <;> rfl
  rw [twoStepExcitedWave_def, ODE.crumTransform_def, hsnoc,
    wronskian_three_paraJacobi_tdptWave hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ hx,
    wronskian_paraJacobiWave_eq (by omega) (by omega) hn1N hn1M hn2N hn2M lam₁ lam₂ hx]
  have hne : tdptNegOne N M x ≠ 0 := tdptNegOne_ne_zero N M hx
  have hsne : Real.sin (2 * x) ≠ 0 := (sin_two_mul_pos_of_mem_Ioo hx).ne'
  by_cases hT : (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * x)) = 0
  · simp [hT]
  have hg_sub : tdptNegOne N M x * (1 - Real.cos (2 * x)) ^ (N - 1) *
      (1 + Real.cos (2 * x)) ^ (M - 1) =
      tdptGround ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) x := by
    rw [← Real.rpow_natCast (1 - Real.cos (2 * x)), ← Real.rpow_natCast (1 + Real.cos (2 * x))]
    exact tdptNegOne_mul_rpow_eq N M _ _
      (by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)]; ring)
      (by rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 2 ≤ M)]; ring) hx
  rw [← hg_sub, show N - 1 = (N - 2) + 1 by omega, pow_succ, show M - 1 = (M - 2) + 1 by omega,
    pow_succ, show Real.sin (2 * x) ^ 3 = (1 - Real.cos (2 * x)) * (1 + Real.cos (2 * x)) *
      Real.sin (2 * x) by linear_combination Real.sin (2 * x) * Real.sin_sq_add_cos_sq (2 * x)]
  field_simp [hne, hsne, hT]; ring

private lemma schrodingerOp_crumPotential_pair_div {U φ₁ φ₂ : ℝ → ℝ} {E₁ E₂ x : ℝ}
    (hφ₁ : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 3 φ₁ t) (hφ₂ : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 3 φ₂ t)
    (hW : ODE.analyticWronskian ![φ₁, φ₂] x ≠ 0)
    (hode₁ : ODE.schrodingerOp U φ₁ =ᶠ[𝓝 x] fun t ↦ E₁ * φ₁ t)
    (hode₂ : ODE.schrodingerOp U φ₂ =ᶠ[𝓝 x] fun t ↦ E₂ * φ₂ t) :
    ODE.schrodingerOp (ODE.crumPotential U ![φ₁, φ₂])
        (fun t ↦ φ₁ t / ODE.analyticWronskian ![φ₁, φ₂] t) x =
      E₂ * (φ₁ x / ODE.analyticWronskian ![φ₁, φ₂] x) := by
  let W : ℝ → ℝ := ODE.analyticWronskian ![φ₁, φ₂]
  have hd1 : ∀ {f : ℝ → ℝ} {t : ℝ}, ContDiffAt ℝ 3 f t → DifferentiableAt ℝ f t :=
    fun hf ↦ (hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).differentiableAt (by norm_num)
  have hd2 : ∀ {f : ℝ → ℝ} {t : ℝ}, ContDiffAt ℝ 3 f t → DifferentiableAt ℝ (deriv f) t :=
    fun hf ↦ ((hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by simp)
  have hW_cd : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 W t := by
    filter_upwards [hφ₁, hφ₂] with t ht₁ ht₂
    exact ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦ by fin_cases j <;> assumption
  have hW_d1 : ∀ᶠ t in 𝓝 x, deriv W t = (E₁ - E₂) * φ₁ t * φ₂ t := by
    filter_upwards [hode₁, hode₂, hφ₁, hφ₂] with t ht₁ ht₂ hc₁ hc₂
    have htW : W =ᶠ[𝓝 t] fun s ↦ φ₁ s * deriv φ₂ s - deriv φ₁ s * φ₂ s :=
      eventually_of_mem univ_mem fun s _ ↦ ODE.analyticWronskian_two ![φ₁, φ₂] s
    dsimp only [W]
    rw [htW.deriv_eq, (((hd1 hc₁).hasDerivAt.fun_mul (hd2 hc₂).hasDerivAt).fun_sub
      ((hd2 hc₁).hasDerivAt.fun_mul (hd1 hc₂).hasDerivAt)).deriv]
    rw [ODE.schrodingerOp_def] at ht₁ ht₂; linear_combination φ₂ t * ht₁ - φ₁ t * ht₂
  have hφ₁x := hφ₁.self_of_nhds; have hφ₂x := hφ₂.self_of_nhds; have hWx := hW_cd.self_of_nhds
  have hW_d2 : deriv (deriv W) x = (E₁ - E₂) * (deriv φ₁ x * φ₂ x + φ₁ x * deriv φ₂ x) := by
    rw [Filter.EventuallyEq.deriv_eq hW_d1,
      (((hd1 hφ₁x).hasDerivAt.const_mul (E₁ - E₂)).fun_mul (hd1 hφ₂x).hasDerivAt).deriv]; ring
  have hdiv_d1 : deriv (fun t ↦ φ₁ t / W t) =ᶠ[𝓝 x]
      fun t ↦ (deriv φ₁ t * W t - φ₁ t * deriv W t) / W t ^ 2 := by
    filter_upwards [hφ₁, hW_cd, hWx.continuousAt.eventually_ne hW] with t hc1 hcW htW
    exact ((hd1 hc1).hasDerivAt.fun_div (hcW.differentiableAt (by norm_num)).hasDerivAt htW).deriv
  have hW_d := hWx.differentiableAt (by norm_num)
  have hdW_d := (hWx.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdiv_d2 : deriv (deriv (fun t ↦ φ₁ t / W t)) x =
      (((deriv (deriv φ₁) x * W x - φ₁ x * deriv (deriv W) x) * W x ^ 2) -
        (deriv φ₁ x * W x - φ₁ x * deriv W x) * (2 * W x * deriv W x)) / W x ^ 4 := by
    rw [Filter.EventuallyEq.deriv_eq hdiv_d1,
      ((((hd2 hφ₁x).hasDerivAt.fun_mul hW_d.hasDerivAt).fun_sub
        ((hd1 hφ₁x).hasDerivAt.fun_mul hdW_d.hasDerivAt)).fun_div
        (hW_d.hasDerivAt.fun_pow 2) (pow_ne_zero 2 hW)).deriv]; ring
  have hpot : ODE.crumPotential U ![φ₁, φ₂] x =
      U x - 2 * ((deriv (deriv W) x * W x - deriv W x ^ 2) / W x ^ 2) := by
    rw [ODE.crumPotential_def, ODE.deriv_deriv_log_abs hWx hW]
  have hWx_eq : ODE.analyticWronskian ![φ₁, φ₂] x = φ₁ x * deriv φ₂ x - deriv φ₁ x * φ₂ x :=
    ODE.analyticWronskian_two ![φ₁, φ₂] x
  have hW' : ODE.analyticWronskian ![φ₁, φ₂] x ≠ 0 := hW
  have h1 := hode₁.self_of_nhds
  rw [ODE.schrodingerOp_def] at h1 ⊢
  rw [hpot, hdiv_d2, hW_d1.self_of_nhds, hW_d2,
    show deriv (deriv φ₁) x = (U x - E₁) * φ₁ x by linarith]
  dsimp only [W]
  field_simp [hW']
  rw [hWx_eq]; ring

/-- Exact Schrödinger eigenvalue equations for `twoStepGroundWave1` (energy `E_{-n₁-1}`),
`twoStepGroundWave2` (energy `E_{-n₂-1}`), and `twoStepExcitedWave` (energy `E_k`) on `(0, π/2)`
under `twoStepRegCond` (Eqs. (5.24)–(5.26)). -/
theorem twoStep_schrodingerOp (N M n₁ n₂ : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hmax : max N M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) (lam₁ lam₂ : ℝ)
    (hreg : twoStepRegCond N M n₁ n₂ lam₁ lam₂) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ODE.schrodingerOp (twoStepPotential N M n₁ n₂ lam₁ lam₂)
        (twoStepGroundWave1 N M n₁ n₂ lam₁ lam₂) x =
      tdptNegEnergy N M n₁ * twoStepGroundWave1 N M n₁ n₂ lam₁ lam₂ x ∧
    ODE.schrodingerOp (twoStepPotential N M n₁ n₂ lam₁ lam₂)
        (twoStepGroundWave2 N M n₁ n₂ lam₁ lam₂) x =
      tdptNegEnergy N M n₂ * twoStepGroundWave2 N M n₁ n₂ lam₁ lam₂ x ∧
    ∀ k : ℕ,
      ODE.schrodingerOp (twoStepPotential N M n₁ n₂ lam₁ lam₂)
          (twoStepExcitedWave N M n₁ n₂ lam₁ lam₂ k) x =
        tdptEnergy N M k * twoStepExcitedWave N M n₁ n₂ lam₁ lam₂ k x := by
  have hn2N : N ≤ n₂ := le_trans (le_max_left N M) hmax
  have hn2M : M ≤ n₂ := le_trans (le_max_right N M) hmax
  have hn1N : N ≤ n₁ := le_trans hn2N hn21.le
  have hn1M : M ≤ n₁ := le_trans hn2M hn21.le
  obtain ⟨hψ₁_nz, hW_nz⟩ :=
    twoStep_nodeless_Ioo_of_regCond N M n₁ n₂ (by omega) (by omega) hmax hn21 hn1 lam₁ lam₂ hreg
  let ψ₁ := tdptParaJacobiWave N M n₁ lam₁
  let ψ₂ := tdptParaJacobiWave N M n₂ lam₂
  have hpot_eq : twoStepPotential N M n₁ n₂ lam₁ lam₂ =
      ODE.crumPotential (tdptPotential N M) ![ψ₁, ψ₂] := rfl
  have hcd₁ : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 3 ψ₁ t := eventually_of_mem (isOpen_Ioo.mem_nhds hx)
    fun t ht ↦ (contDiffAt_tdptParaJacobiWave N M n₁ lam₁ ht).of_le le_top
  have hcd₂ : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 3 ψ₂ t := eventually_of_mem (isOpen_Ioo.mem_nhds hx)
    fun t ht ↦ (contDiffAt_tdptParaJacobiWave N M n₂ lam₂ ht).of_le le_top
  have hode₁ : ODE.schrodingerOp (tdptPotential N M) ψ₁ =ᶠ[𝓝 x]
      fun t ↦ tdptNegEnergy N M n₁ * ψ₁ t := eventually_of_mem (isOpen_Ioo.mem_nhds hx)
    fun t ht ↦ schrodingerOp_tdptParaJacobiWave N M n₁ hn1N hn1M lam₁ ht
  have hode₂ : ODE.schrodingerOp (tdptPotential N M) ψ₂ =ᶠ[𝓝 x]
      fun t ↦ tdptNegEnergy N M n₂ * ψ₂ t := eventually_of_mem (isOpen_Ioo.mem_nhds hx)
    fun t ht ↦ schrodingerOp_tdptParaJacobiWave N M n₂ hn2N hn2M lam₂ ht
  have hswap_W : ∀ t : ℝ, ODE.analyticWronskian ![ψ₂, ψ₁] t =
      -ODE.analyticWronskian ![ψ₁, ψ₂] t := fun t ↦ by
    rw [ODE.analyticWronskian_two, ODE.analyticWronskian_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hswap_pot : ODE.crumPotential (tdptPotential N M) ![ψ₁, ψ₂] x =
      ODE.crumPotential (tdptPotential N M) ![ψ₂, ψ₁] x := by
    rw [ODE.crumPotential_def, ODE.crumPotential_def,
      show (fun t : ℝ ↦ Real.log |ODE.analyticWronskian ![ψ₁, ψ₂] t|) =
        fun t : ℝ ↦ Real.log |ODE.analyticWronskian ![ψ₂, ψ₁] t| from
          funext fun t ↦ by rw [hswap_W, abs_neg]]
  refine ⟨?_, ?_, ?_⟩
  · have hg1_eq : twoStepGroundWave1 N M n₁ n₂ lam₁ lam₂ =
        fun t ↦ -(ψ₂ t / ODE.analyticWronskian ![ψ₂, ψ₁] t) := by
      ext t; rw [twoStepGroundWave1_def, hswap_W]; ring
    rw [hpot_eq, ODE.schrodingerOp_def, hswap_pot, ← ODE.schrodingerOp_def, hg1_eq,
      ODE.schrodingerOp_neg,
      schrodingerOp_crumPotential_pair_div hcd₂ hcd₁
        (by rw [hswap_W]; exact neg_ne_zero.mpr (hW_nz x hx)) hode₂ hode₁]
    ring
  · exact schrodingerOp_crumPotential_pair_div hcd₁ hcd₂ (hW_nz x hx) hode₁ hode₂
  · intro k
    have hexc_eq : twoStepExcitedWave N M n₁ n₂ lam₁ lam₂ k =
        ODE.crumTransform ![ψ₁, ψ₂] (tdptWave (N : ℝ) (M : ℝ) k) := rfl
    rw [hpot_eq, hexc_eq]
    refine ODE.schrodingerOp_crumTransform (m := 2)
      (Eψ := ![tdptNegEnergy N M n₁, tdptNegEnergy N M n₂]) (E := tdptEnergy N M k)
      (fun j ↦ by fin_cases j <;> exact (contDiffAt_tdptParaJacobiWave N M _ _ hx).of_le le_top)
      ((contDiffAt_tdptWave N M k hx).of_le le_top)
      (fun j ↦ by fin_cases j <;> [exact hode₁; exact hode₂])
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ schrodingerOp_tdptWave N M k ht)
      (fun j hj ↦ by
        rcases j with _ | _ | _ | j
        · rw [ODE.analyticWronskian_zero]; exact one_ne_zero
        · rw [ODE.analyticWronskian_one]; exact hψ₁_nz x hx
        · exact hW_nz x hx
        · omega)

/-- Discrete index set `{-(n₁ : ℤ) - 1, -(n₂ : ℤ) - 1} ∪ ℕ` for the two-step orthogonal
polynomial family `Q_k^{(n₁,n₂)}`. -/
def twoStepIndexSet (n₁ n₂ : ℕ) : Set ℤ :=
  {-(n₁ : ℤ) - 1, -(n₂ : ℤ) - 1} ∪ Set.range (Nat.cast : ℕ → ℤ)

/-- Orthogonality weight measure `(1 - z)^{N - 2} (1 + z)^{M - 2} / (T_{n₁n₂}^{(-N,-M)}(z))^2 dz`
on `(-1, 1)` (Eq. (5.34)). -/
def twoStepMeasure (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) : Measure ℝ :=
  Measure.withDensity (volume.restrict (Set.Ioo (-1 : ℝ) 1))
    (fun z ↦ ENNReal.ofReal
      ((1 - z) ^ (N - 2) * (1 + z) ^ (M - 2) /
        (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval z ^ 2))

private lemma twoStepPolyQ_exists_ne_zero_Ioo {N M n₁ n₂ : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hmax : max N M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) (lam₁ lam₂ : ℝ)
    {i : ℤ} (hi : i ∈ twoStepIndexSet n₁ n₂) :
    ∃ z₀ ∈ Set.Ioo (-1 : ℝ) 1, (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ i).eval z₀ ≠ 0 := by
  have hn2N : N ≤ n₂ := le_trans (le_max_left N M) hmax
  have hn2M : M ≤ n₂ := le_trans (le_max_right N M) hmax
  have hn1N : N ≤ n₁ := le_trans hn2N hn21.le
  have hn1M : M ≤ n₁ := le_trans hn2M hn21.le
  have hroot_Ioo : ∀ Q : ℝ[X], Q ≠ 0 → ∃ z₀ ∈ Set.Ioo (-1 : ℝ) 1, Q.eval z₀ ≠ 0 := fun Q hQ ↦ by
    by_contra! hall
    exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun z hz ↦ hall z hz))
  rcases hi with (rfl | rfl) | ⟨k, rfl⟩
  · rw [twoStepPolyQ_neg_one]
    exact hroot_Ioo _ (Polynomial.paraJacobiPoly_ne_zero ℝ N M n₂ hn2N hn2M lam₂)
  · rw [twoStepPolyQ_neg_two N M n₁ n₂ hn21.ne lam₁ lam₂]
    exact hroot_Ioo _ (Polynomial.paraJacobiPoly_ne_zero ℝ N M n₁ hn1N hn1M lam₁)
  · let R : ℝ[X] := (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M *
      Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
    have hR_ne : R ≠ 0 := by
      have hJ : Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun P : ℝ[X] ↦ P.coeff k) h0
        rw [Polynomial.coeff_jacobiPoly_self, coeff_zero,
          show (N : ℝ) + (M : ℝ) + 2 * (k : ℝ) = ((N + M + 2 * k : ℕ) : ℝ) by
            push_cast; ring, Ring.choose_natCast, div_eq_zero_iff] at hc
        exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ N + M + 2 * k)).ne')
          (hc.resolve_right (by positivity))
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero N (fun h0 ↦ by simpa using congrArg (eval 0) h0))
        (pow_ne_zero M (fun h0 ↦ by simpa using congrArg (eval 0) h0))) hJ
    let ψ : Fin 3 → ℝ → ℝ :=
      ![tdptParaJacobiWave N M n₁ lam₁, tdptParaJacobiWave N M n₂ lam₂,
        tdptWave (N : ℝ) (M : ℝ) k]
    let Eψ : Fin 3 → ℝ := ![tdptNegEnergy N M n₁, tdptNegEnergy N M n₂, tdptEnergy N M k]
    have hEk_nn : 0 ≤ tdptEnergy (N : ℝ) (M : ℝ) k := by rw [tdptEnergy_def]; positivity
    have hEinj : Function.Injective Eψ := by
      have hlt12 := tdptNegEnergy_lt_of_lt hn2N hn2M hn21
      have hlt13 := lt_of_lt_of_le (tdptNegEnergy_neg hn1) hEk_nn
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [Eψ] at hab ⊢ <;> linarith
    have hnot_zero : ∀ j c d, 0 ≤ c → c < d → d ≤ π / 2 → ¬ EqOn (ψ j) 0 (Set.Ioo c d) := by
      intro j c d hc hcd hd heq
      have hcd_sub : Set.Ioo c d ⊆ Set.Ioo 0 (π / 2) := Set.Ioo_subset_Ioo hc hd
      have hinj : InjOn (fun t : ℝ ↦ Real.cos (2 * t)) (Set.Ioo c d) := fun x hx y hy hxy ↦ by
        have h2 : 2 * x = 2 * y := Real.injOn_cos
          ⟨by linarith [(hcd_sub hx).1], by linarith [(hcd_sub hx).2]⟩
          ⟨by linarith [(hcd_sub hy).1], by linarith [(hcd_sub hy).2]⟩ hxy
        linarith
      have hinf_poly : ∀ Q : ℝ[X],
          (∀ x ∈ Set.Ioo c d, Q.eval (Real.cos (2 * x)) = 0) → Q = 0 := fun Q hQ ↦
        Polynomial.eq_zero_of_infinite_isRoot Q (((Set.Ioo_infinite hcd).image hinj).mono
          fun z hz ↦ by rcases hz with ⟨x, hx, rfl⟩; exact hQ x hx)
      fin_cases j
      · exact Polynomial.paraJacobiPoly_ne_zero ℝ N M n₁ hn1N hn1M lam₁ (hinf_poly _ fun x hx ↦
          (mul_eq_zero.mp (by rw [← tdptParaJacobiWave_def]; exact heq hx)).resolve_left
            (tdptNegOne_ne_zero N M (hcd_sub hx)))
      · exact Polynomial.paraJacobiPoly_ne_zero ℝ N M n₂ hn2N hn2M lam₂ (hinf_poly _ fun x hx ↦
          (mul_eq_zero.mp (by rw [← tdptParaJacobiWave_def]; exact heq hx)).resolve_left
            (tdptNegOne_ne_zero N M (hcd_sub hx)))
      · refine hR_ne (hinf_poly R fun x hx ↦ ?_)
        have h0 : tdptWave (N : ℝ) (M : ℝ) k x = 0 := heq hx
        rw [tdptWave_def, ← tdptNegOne_mul_pow_eq_tdptGround N M (hcd_sub hx)] at h0
        simp only [R, eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, mul_eq_zero]
          at h0 ⊢
        rcases h0 with ((h0 | h0) | h0) | h0
        · exact absurd h0 (tdptNegOne_ne_zero N M (hcd_sub hx))
        · exact absurd h0 (pow_ne_zero N (one_sub_cos_two_mul_pos (hcd_sub hx)).ne')
        · exact absurd h0 (pow_ne_zero M (one_add_cos_two_mul_pos (hcd_sub hx)).ne')
        · exact Or.inr h0
    have hW_not_zero := ODE.not_eqOn_zero_analyticWronskian_of_distinct_energies (m := 3)
      (fun j ↦ by
        fin_cases j <;> first
          | exact (contDiffOn_tdptParaJacobiWave N M _ _).of_le le_top
          | exact (contDiffOn_tdptWave N M k).of_le le_top)
      (fun j x hx ↦ by
        fin_cases j
        · exact schrodingerOp_tdptParaJacobiWave N M n₁ hn1N hn1M lam₁ hx
        · exact schrodingerOp_tdptParaJacobiWave N M n₂ hn2N hn2M lam₂ hx
        · exact schrodingerOp_tdptWave N M k hx)
      hEinj hnot_zero 3 le_rfl 0 (π / 2) le_rfl (by positivity) le_rfl
    obtain ⟨x₀, hx₀, hWx₀⟩ : ∃ x₀ ∈ Set.Ioo 0 (π / 2), ODE.analyticWronskian ψ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hW_not_zero fun x hx ↦ by simpa using hall x hx
    refine ⟨Real.cos (2 * x₀), cos_two_mul_mem_Ioo hx₀, ?_⟩
    rw [wronskian_three_paraJacobi_tdptWave hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ hx₀] at hWx₀
    intro hQ0; apply hWx₀; simp [hQ0]

/-- `L²((-1, 1), μ)` membership for every exceptional para-Jacobi polynomial
`Q_k^{(n₁,n₂)}` (`k ∈ {-(n₁ : ℤ) - 1, -(n₂ : ℤ) - 1} ∪ ℕ`) under `twoStepRegCond`. -/
theorem twoStepMemLp (N M n₁ n₂ : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hmax : max N M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) (lam₁ lam₂ : ℝ)
    (hreg : twoStepRegCond N M n₁ n₂ lam₁ lam₂)
    {i : ℤ} (hi : i ∈ twoStepIndexSet n₁ n₂) :
    MemLp (fun z ↦ (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ i).eval z) 2
      (twoStepMeasure N M n₁ n₂ lam₁ lam₂) := by
  have hT := ((twoStep_polyWronskian_ne_zero_Icc_iff N M n₁ n₂ (by omega) (by omega) hmax hn21 hn1
    lam₁ lam₂).mpr hreg).2
  exact (normSq_pos_and_memLp_on_Ioo_neg_one_one (N := N) (M := M) (m := 2) hT
    (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ i)
    (twoStepPolyQ_exists_ne_zero_Ioo hN hM hmax hn21 hn1 lam₁ lam₂ hi)).2

private def twoStepCoeff (n₁ n₂ : ℕ) (i : ℤ) : ℝ :=
  if i = -(n₁ : ℤ) - 1 then -(1 / 2) else if i = -(n₂ : ℤ) - 1 then -(1 / 2) else 4

private def twoStepEnergy (N M n₁ n₂ : ℕ) (i : ℤ) : ℝ :=
  if i = -(n₁ : ℤ) - 1 then tdptNegEnergy N M n₁
  else if i = -(n₂ : ℤ) - 1 then tdptNegEnergy N M n₂
  else tdptEnergy N M i.toNat

private lemma twoStepEnergy_injOn (N M n₁ n₂ : ℕ)
    (hn2N : N ≤ n₂) (hn2M : M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) :
    Set.InjOn (twoStepEnergy N M n₁ n₂) (twoStepIndexSet n₁ n₂) := by
  have hlt12 := tdptNegEnergy_lt_of_lt hn2N hn2M hn21
  have hEk_nn : ∀ k : ℕ, 0 ≤ tdptEnergy (N : ℝ) (M : ℝ) k := fun k ↦ by
    rw [tdptEnergy_def]; positivity
  have hlt1k : ∀ k : ℕ, tdptNegEnergy N M n₁ < tdptEnergy N M k := fun k ↦
    lt_of_lt_of_le (tdptNegEnergy_neg hn1) (hEk_nn k)
  have hlt2k : ∀ k : ℕ, tdptNegEnergy N M n₂ < tdptEnergy N M k := fun k ↦
    lt_of_lt_of_le (tdptNegEnergy_neg (by omega : n₂ < N + M)) (hEk_nn k)
  have hne12 : -(n₂ : ℤ) - 1 ≠ -(n₁ : ℤ) - 1 := by omega
  have hk1 : ∀ k : ℕ, (k : ℤ) ≠ -(n₁ : ℤ) - 1 := fun k ↦ by omega
  have hk2 : ∀ k : ℕ, (k : ℤ) ≠ -(n₂ : ℤ) - 1 := fun k ↦ by omega
  intro a ha b hb hab
  rcases ha with (rfl | rfl) | ⟨ka, rfl⟩ <;> rcases hb with (rfl | rfl) | ⟨kb, rfl⟩ <;>
    simp only [twoStepEnergy, hne12, hk1, hk2, ↓reduceIte, Int.toNat_natCast] at hab
  · rfl
  · exact absurd hab hlt12.ne'
  · exact absurd hab (hlt1k kb).ne
  · exact absurd hab hlt12.ne
  · rfl
  · exact absurd hab (hlt2k kb).ne
  · exact absurd hab (hlt1k ka).ne'
  · exact absurd hab (hlt2k ka).ne'
  · rw [(tdptEnergy_strictMono N M).injective hab]

/-- `L²((-1, 1), μ)` orthogonality and strict norm positivity for the two-step exceptional
para-Jacobi polynomials `Q_i^{(n₁,n₂)}`, `i ∈ {-n₁ - 1, -n₂ - 1} ∪ ℕ` (Eq. (5.34)). -/
theorem twoStep_l2_orthogonality (N M n₁ n₂ : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hmax : max N M ≤ n₂) (hn21 : n₂ < n₁) (hn1 : n₁ < N + M) (lam₁ lam₂ : ℝ)
    (hreg : twoStepRegCond N M n₁ n₂ lam₁ lam₂)
    {i j : ℤ} (hi : i ∈ twoStepIndexSet n₁ n₂) (hj : j ∈ twoStepIndexSet n₁ n₂) (hij : i ≠ j) :
    (∫ z in Set.Ioo (-1 : ℝ) 1,
      ((1 - z) ^ (N - 2) * (1 + z) ^ (M - 2) /
        (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval z ^ 2) *
        (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ i).eval z *
        (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ j).eval z = 0) ∧
    (@inner ℝ _ _
      ((twoStepMemLp N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂ hreg hi).toLp
        (fun z ↦ (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ i).eval z))
      ((twoStepMemLp N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂ hreg hj).toLp
        (fun z ↦ (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ j).eval z)) = 0 ∧
      0 < ‖(twoStepMemLp N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂ hreg hi).toLp
        (fun z ↦ (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ i).eval z)‖) := by
  have hn2N : N ≤ n₂ := le_trans (le_max_left N M) hmax
  have hn2M : M ≤ n₂ := le_trans (le_max_right N M) hmax
  have hn1N : N ≤ n₁ := le_trans hn2N hn21.le; have hn1M : M ≤ n₁ := le_trans hn2M hn21.le
  have hT := ((twoStep_polyWronskian_ne_zero_Icc_iff N M n₁ n₂ (by omega) (by omega) hmax hn21 hn1
    lam₁ lam₂).mpr hreg).2
  have hne12 : -(n₂ : ℤ) - 1 ≠ -(n₁ : ℤ) - 1 := by omega
  have hsubN : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - (2 : ℕ) := Nat.cast_sub (by omega : 2 ≤ N)
  have hsubM : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - (2 : ℕ) := Nat.cast_sub (by omega : 2 ≤ M)
  let f : ℤ → ℝ → ℝ := fun r t ↦ twoStepCoeff n₁ n₂ r *
    tdptGround ((N : ℝ) - (2 : ℕ)) ((M : ℝ) - (2 : ℕ)) t *
    ((twoStepPolyQ N M n₁ n₂ lam₁ lam₂ r).eval (Real.cos (2 * t)) /
      (twoStepPolyT N M n₁ n₂ lam₁ lam₂).eval (Real.cos (2 * t)))
  have hspec : ∀ {r : ℤ}, r ∈ twoStepIndexSet n₁ n₂ → twoStepCoeff n₁ n₂ r ≠ 0 ∧
      ∀ x ∈ Set.Ioo 0 (π / 2),
        ODE.schrodingerOp (twoStepPotential N M n₁ n₂ lam₁ lam₂) (f r) x =
          twoStepEnergy N M n₁ n₂ r * f r x := by
    intro r hr
    suffices h : ∃ w : ℝ → ℝ, twoStepCoeff n₁ n₂ r ≠ 0 ∧
        (∀ x ∈ Set.Ioo 0 (π / 2), w x = f r x) ∧
        (∀ x ∈ Set.Ioo 0 (π / 2), ODE.schrodingerOp
          (twoStepPotential N M n₁ n₂ lam₁ lam₂) w x = twoStepEnergy N M n₁ n₂ r * w x) by
      rcases h with ⟨w, hc, hw, hode⟩
      exact ⟨hc, fun x hx ↦ by
        rw [ODE.schrodingerOp_congr rfl
          (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ (hw t ht).symm),
          hode x hx, hw x hx]⟩
    rcases hr with (rfl | rfl) | ⟨k, rfl⟩
    · exact ⟨twoStepGroundWave1 N M n₁ n₂ lam₁ lam₂, by norm_num [twoStepCoeff],
        (fun x hx ↦ by dsimp only [f]; simp only [twoStepCoeff, ↓reduceIte, ← hsubN, ← hsubM]
                       exact twoStepGroundWave1_eq N M n₁ n₂ (by omega) (by omega)
                         hn1N hn1M hn2N hn2M lam₁ lam₂ hx),
        (fun x hx ↦ by simp only [twoStepEnergy, ↓reduceIte]
                       exact (twoStep_schrodingerOp N M n₁ n₂ hN hM hmax
                         hn21 hn1 lam₁ lam₂ hreg hx).1)⟩
    · exact ⟨twoStepGroundWave2 N M n₁ n₂ lam₁ lam₂, by norm_num [twoStepCoeff, hne12],
        (fun x hx ↦ by dsimp only [f]; simp only [twoStepCoeff, hne12, ↓reduceIte, ← hsubN, ← hsubM]
                       exact twoStepGroundWave2_eq N M n₁ n₂ (by omega) (by omega)
                         hn1N hn1M hn2N hn2M hn21.ne lam₁ lam₂ hx),
        (fun x hx ↦ by simp only [twoStepEnergy, hne12, ↓reduceIte]
                       exact (twoStep_schrodingerOp N M n₁ n₂ hN hM hmax
                         hn21 hn1 lam₁ lam₂ hreg hx).2.1)⟩
    · have hk1 : (k : ℤ) ≠ -(n₁ : ℤ) - 1 := by omega
      have hk2 : (k : ℤ) ≠ -(n₂ : ℤ) - 1 := by omega
      exact ⟨twoStepExcitedWave N M n₁ n₂ lam₁ lam₂ k, by norm_num [twoStepCoeff, hk1, hk2],
        (fun x hx ↦ by
          dsimp only [f]; simp only [twoStepCoeff, hk1, hk2, ↓reduceIte, ← hsubN, ← hsubM]
          exact twoStepExcitedWave_eq N M n₁ n₂ hN hM hn1N hn1M hn2N hn2M lam₁ lam₂ k hx),
        (fun x hx ↦ by simp only [twoStepEnergy, hk1, hk2, ↓reduceIte, Int.toNat_natCast]
                       exact (twoStep_schrodingerOp N M n₁ n₂ hN hM hmax
                         hn21 hn1 lam₁ lam₂ hreg hx).2.2 k)⟩
  obtain ⟨hci, hodei⟩ := hspec hi; obtain ⟨hcj, hodej⟩ := hspec hj
  have horth := orthogonality_on_Ioo_neg_one_one (N := N) (M := M) (m := 2) (by omega) (by omega)
    hT (V_ext := twoStepPotential N M n₁ n₂ lam₁ lam₂) hci hcj
    ((twoStepEnergy_injOn N M n₁ n₂ hn2N hn2M hn21 hn1).ne hi hj hij) hodei hodej
  exact ⟨horth, l2_inner_eq_zero_and_norm_pos
    (twoStepMemLp N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂ hreg hi)
    (twoStepMemLp N M n₁ n₂ hN hM hmax hn21 hn1 lam₁ lam₂ hreg hj) horth
    (normSq_pos_and_memLp_on_Ioo_neg_one_one (N := N) (M := M) (m := 2) hT
      (twoStepPolyQ N M n₁ n₂ lam₁ lam₂ i)
      (twoStepPolyQ_exists_ne_zero_Ioo hN hM hmax hn21 hn1 lam₁ lam₂ hi)).1⟩

end Papers.arxiv_2410_05003
