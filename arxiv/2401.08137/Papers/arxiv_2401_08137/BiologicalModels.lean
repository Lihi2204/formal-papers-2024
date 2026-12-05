module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.TridiagonalReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Concrete 4D Biological Models (Antithetic Controller & Lotka–Volterra)

This module formalizes the two concrete 4D biological cyclic feedback models from Section 1 and
Section 5.3 of Gao–Zhou (`main.tex` L165–176, L1481–1494):

1. **Positive orthant domain**: `posOrthant n`, openness, convexity, and nonemptiness.
2. **Antithetic integral feedback controller (`main.tex` L165–176)**:
   `antitheticField` and `isSimpleCyclicFeedbackField_antitheticField` proving that for all
   positive parameters `a : Fin 8 → ℝ`, the 4D antithetic integral feedback system is a reduced
   negative cyclic feedback (strongly `2`-cooperative) field on `posOrthant 4`.
3. **Time-periodic 4D Lotka–Volterra models (`main.tex` L1481–1494)**:
   `lotkaVolterraField` across all three feedback regimes:
   - `a₁₄ > 0`: `isSimpleCyclicFeedbackField_lotkaVolterra_neg` (`Δ = -1`),
   - `a₁₄ ≡ 0`: `isTridiagonalMetzlerMatrix_lotkaVolterra_zero` (tridiagonal Metzler Jacobian),
   - `a₁₄ < 0`: `isSimpleCyclicFeedbackField_lotkaVolterra_pos` (`Δ = 1`).
4. **Nontriviality witnesses**:
   positive and negative witnesses on `posOrthant 4`.

## Main declarations

- `Papers.arxiv_2401_08137.posOrthant`, `Papers.arxiv_2401_08137.antitheticField`,
  `Papers.arxiv_2401_08137.isSimpleCyclicFeedbackField_antitheticField`.
- `Papers.arxiv_2401_08137.lotkaVolterraField`,
  `Papers.arxiv_2401_08137.partialDeriv_lotkaVolterraField`,
  `Papers.arxiv_2401_08137.isSimpleCyclicFeedbackField_lotkaVolterra_neg`,
  `Papers.arxiv_2401_08137.isTridiagonalMetzlerMatrix_lotkaVolterra_zero`,
  `Papers.arxiv_2401_08137.isSimpleCyclicFeedbackField_lotkaVolterra_pos`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 unlabelled antithetic controller (L165–176): `antitheticField`,
  `isSimpleCyclicFeedbackField_antitheticField`.
- Section 5.3 Equations (5.3) and (5.4) (L1481–1494):
  `lotkaVolterraField`, `isSimpleCyclicFeedbackField_lotkaVolterra_neg`,
  `isTridiagonalMetzlerMatrix_lotkaVolterra_zero`, `isSimpleCyclicFeedbackField_lotkaVolterra_pos`.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Matrix Set Topology

section ConcreteModels

/-- Open positive orthant `{x : Fin n → ℝ | ∀ i, 0 < x i}` in `ℝⁿ`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i}

/-- Defining equality for `posOrthant`. -/
theorem posOrthant_def (n : ℕ) :
    posOrthant n = {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} := (rfl)

@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posOrthant n ↔ ∀ i : Fin n, 0 < x i := Iff.rfl

theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i} := by
    ext x; simp [posOrthant_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy a b ha hb hab i
  have h1 : 0 ≤ a * x i := mul_nonneg ha (mem_posOrthant_iff.mp hx i).le
  have h2 : 0 ≤ b * y i := mul_nonneg hb (mem_posOrthant_iff.mp hy i).le
  have hpos : 0 < a * x i + b * y i := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using mem_posOrthant_iff.mp hy i
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      linarith [mul_pos ha_pos (mem_posOrthant_iff.mp hx i)]
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpos

theorem nonempty_posOrthant (n : ℕ) : (posOrthant n).Nonempty :=
  ⟨fun _ ↦ 1, mem_posOrthant_iff.mpr fun _ ↦ one_pos⟩

private lemma hasFDerivAt_proj_mul_proj {n : ℕ} (x : Fin n → ℝ) (k l : Fin n) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y k * y l)
      (x l • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) k +
        x k • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) l) x := by
  have hk : HasFDerivAt (fun y : Fin n → ℝ ↦ y k)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) k).hasFDerivAt
  have hl : HasFDerivAt (fun y : Fin n → ℝ ↦ y l)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) l) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) l).hasFDerivAt
  rw [add_comm]
  exact hk.mul hl

private lemma cyclicPrev_fin4 (i : Fin 4) :
    ODE.cyclicPrev i =
      match i.val with
      | 0 => ⟨3, by decide⟩
      | 1 => ⟨0, by decide⟩
      | 2 => ⟨1, by decide⟩
      | _ => ⟨2, by decide⟩ := by
  fin_cases i <;> decide

private lemma cyclicNext_fin4 (i : Fin 4) :
    ODE.cyclicNext i =
      match i.val with
      | 0 => ⟨1, by decide⟩
      | 1 => ⟨2, by decide⟩
      | 2 => ⟨3, by decide⟩
      | _ => ⟨0, by decide⟩ := by
  fin_cases i <;> decide

/-- Antithetic integral feedback controller (`main.tex` L166–176):
`x₁' = a₁ - a₂ x₁ x₄`, `x₂' = a₃ x₁ - a₄ x₂`, `x₃' = a₅ x₂ - a₆ x₃`, `x₄' = a₇ x₃ - a₈ x₁ x₄`.
Indexed on `Fin 4` with parameter vector `a : Fin 8 → ℝ`. -/
def antitheticField (a : Fin 8 → ℝ) : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun _ x i ↦
    match i with
    | ⟨0, _⟩ => a 0 - a 1 * (x 0 * x 3)
    | ⟨1, _⟩ => a 2 * x 0 - a 3 * x 1
    | ⟨2, _⟩ => a 4 * x 1 - a 5 * x 2
    | ⟨3, _⟩ => a 6 * x 2 - a 7 * (x 0 * x 3)

/-- Defining equality for `antitheticField`. -/
theorem antitheticField_def (a : Fin 8 → ℝ) (t : ℝ) (x : Fin 4 → ℝ) :
    antitheticField a t x =
      fun i ↦
        match i with
        | ⟨0, _⟩ => a 0 - a 1 * (x 0 * x 3)
        | ⟨1, _⟩ => a 2 * x 0 - a 3 * x 1
        | ⟨2, _⟩ => a 4 * x 1 - a 5 * x 2
        | ⟨3, _⟩ => a 6 * x 2 - a 7 * (x 0 * x 3) := (rfl)

@[simp]
theorem antitheticField_zero (a : Fin 8 → ℝ) (t : ℝ) (x : Fin 4 → ℝ) :
    antitheticField a t x 0 = a 0 - a 1 * (x 0 * x 3) := (rfl)

@[simp]
theorem antitheticField_one (a : Fin 8 → ℝ) (t : ℝ) (x : Fin 4 → ℝ) :
    antitheticField a t x 1 = a 2 * x 0 - a 3 * x 1 := (rfl)

@[simp]
theorem antitheticField_two (a : Fin 8 → ℝ) (t : ℝ) (x : Fin 4 → ℝ) :
    antitheticField a t x 2 = a 4 * x 1 - a 5 * x 2 := (rfl)

@[simp]
theorem antitheticField_three (a : Fin 8 → ℝ) (t : ℝ) (x : Fin 4 → ℝ) :
    antitheticField a t x 3 = a 6 * x 2 - a 7 * (x 0 * x 3) := (rfl)

private lemma partialDeriv_antitheticField (a : Fin 8 → ℝ) (t : ℝ) (x : Fin 4 → ℝ)
    (i j : Fin 4) :
    partialDeriv (antitheticField a) t x i j =
      match i.val, j.val with
      | 0, 0 => -(a 1 * x 3)
      | 0, 3 => -(a 1 * x 0)
      | 1, 0 => a 2
      | 1, 1 => -a 3
      | 2, 1 => a 4
      | 2, 2 => -a 5
      | 3, 0 => -(a 7 * x 3)
      | 3, 2 => a 6
      | 3, 3 => -(a 7 * x 0)
      | _, _ => 0 := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  interval_cases iv
  · have hfd :=
      (hasFDerivAt_const (a 0) x).sub ((hasFDerivAt_proj_mul_proj x 0 3).const_mul (a 1))
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [Fin.ext_iff]
  · have hfd :=
      ((p 0).hasFDerivAt (x := x).const_mul (a 2)).sub
        ((p 1).hasFDerivAt (x := x).const_mul (a 3))
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [p, Fin.ext_iff]
  · have hfd :=
      ((p 1).hasFDerivAt (x := x).const_mul (a 4)).sub
        ((p 2).hasFDerivAt (x := x).const_mul (a 5))
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [p, Fin.ext_iff]
  · have hfd :=
      ((p 2).hasFDerivAt (x := x).const_mul (a 6)).sub
        ((hasFDerivAt_proj_mul_proj x 0 3).const_mul (a 7))
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [p, Fin.ext_iff]

/-- For strictly positive parameters `a : Fin 8 → ℝ` and any period `T > 0`, the antithetic
integral feedback controller is a reduced negative cyclic feedback field (`Δ = -1`) on the open
positive orthant `posOrthant 4`. -/
theorem isSimpleCyclicFeedbackField_antitheticField {a : Fin 8 → ℝ}
    (ha : ∀ k : Fin 8, 0 < a k) {T : ℝ} (hT : 0 < T) :
    IsSimpleCyclicFeedbackField (posOrthant 4) T (-1) (antitheticField a) := by
  refine isSimpleCyclicFeedbackField_iff.mpr
    ⟨Or.inr rfl, isCyclicFeedbackField_iff.mpr
      ⟨hT, isOpen_posOrthant 4, convex_posOrthant 4, nonempty_posOrthant 4,
        ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp [simpleSign_def]
  · refine ContDiff.contDiffOn ?_
    rw [contDiff_pi]; intro i
    have hx : ∀ k : Fin 4, ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2 k) :=
      fun k ↦ (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).comp contDiff_snd
    fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul ((hx 0).mul (hx 3)))
    · exact (contDiff_const.mul (hx 0)).sub (contDiff_const.mul (hx 1))
    · exact (contDiff_const.mul (hx 1)).sub (contDiff_const.mul (hx 2))
    · exact (contDiff_const.mul (hx 2)).sub (contDiff_const.mul ((hx 0).mul (hx 3)))
  · intro _ _ _; rfl
  · intro t x _ i j hij hprev hnext
    rw [partialDeriv_antitheticField]
    fin_cases i <;> fin_cases j <;>
      simp_all [ODE.cyclicPrev_def, ODE.cyclicNext_def]
  · intro t x hx i
    rw [cyclicPrev_fin4]
    rcases i with ⟨iv, hi⟩
    interval_cases iv
    · rw [partialDeriv_antitheticField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha 1) (mem_posOrthant_iff.mp hx 0)
    · rw [partialDeriv_antitheticField, simpleSign_def]
      dsimp only
      norm_num
      exact ha 2
    · rw [partialDeriv_antitheticField, simpleSign_def]
      dsimp only
      norm_num
      exact ha 4
    · rw [partialDeriv_antitheticField, simpleSign_def]
      dsimp only
      norm_num
      exact ha 6
  · intro t x hx i
    rw [cyclicNext_fin4]
    rcases i with ⟨iv, hi⟩
    interval_cases iv
    · rw [partialDeriv_antitheticField, simpleSign_def]; dsimp only; norm_num
    · rw [partialDeriv_antitheticField, simpleSign_def]; dsimp only; norm_num
    · rw [partialDeriv_antitheticField, simpleSign_def]; dsimp only; norm_num
    · rw [partialDeriv_antitheticField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_nonneg (ha 7).le (mem_posOrthant_iff.mp hx 3).le

/-- Four-dimensional time-periodic Lotka–Volterra vector field (`main.tex` Eq. (5.4),
L1481–1488):
- `x₁' = x₁ (γ₁(t) - a₁₁(t) x₁ - a₁₄(t) x₄)`
- `x₂' = x₂ (γ₂(t) + a₂₁(t) x₁ - a₂₂(t) x₂ + a₂₃(t) x₃)`
- `x₃' = x₃ (γ₃(t) + a₃₂(t) x₂ - a₃₃(t) x₃ + a₃₄(t) x₄)`
- `x₄' = x₄ (γ₄(t) + a₄₃(t) x₃ - a₄₄(t) x₄)`. -/
def lotkaVolterraField (γ : Fin 4 → ℝ → ℝ) (a : Fin 4 → Fin 4 → ℝ → ℝ) :
    ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun t x i ↦
    match i with
    | ⟨0, _⟩ => x 0 * (γ 0 t - a 0 0 t * x 0 - a 0 3 t * x 3)
    | ⟨1, _⟩ => x 1 * (γ 1 t + a 1 0 t * x 0 - a 1 1 t * x 1 + a 1 2 t * x 2)
    | ⟨2, _⟩ => x 2 * (γ 2 t + a 2 1 t * x 1 - a 2 2 t * x 2 + a 2 3 t * x 3)
    | ⟨3, _⟩ => x 3 * (γ 3 t + a 3 2 t * x 2 - a 3 3 t * x 3)

/-- Defining equality for `lotkaVolterraField`. -/
theorem lotkaVolterraField_def (γ : Fin 4 → ℝ → ℝ) (a : Fin 4 → Fin 4 → ℝ → ℝ)
    (t : ℝ) (x : Fin 4 → ℝ) :
    lotkaVolterraField γ a t x =
      fun i ↦
        match i with
        | ⟨0, _⟩ => x 0 * (γ 0 t - a 0 0 t * x 0 - a 0 3 t * x 3)
        | ⟨1, _⟩ => x 1 * (γ 1 t + a 1 0 t * x 0 - a 1 1 t * x 1 + a 1 2 t * x 2)
        | ⟨2, _⟩ => x 2 * (γ 2 t + a 2 1 t * x 1 - a 2 2 t * x 2 + a 2 3 t * x 3)
        | ⟨3, _⟩ => x 3 * (γ 3 t + a 3 2 t * x 2 - a 3 3 t * x 3) := (rfl)

@[simp]
theorem lotkaVolterraField_zero (γ : Fin 4 → ℝ → ℝ) (a : Fin 4 → Fin 4 → ℝ → ℝ)
    (t : ℝ) (x : Fin 4 → ℝ) :
    lotkaVolterraField γ a t x 0 = x 0 * (γ 0 t - a 0 0 t * x 0 - a 0 3 t * x 3) := (rfl)

@[simp]
theorem lotkaVolterraField_one (γ : Fin 4 → ℝ → ℝ) (a : Fin 4 → Fin 4 → ℝ → ℝ)
    (t : ℝ) (x : Fin 4 → ℝ) :
    lotkaVolterraField γ a t x 1 =
      x 1 * (γ 1 t + a 1 0 t * x 0 - a 1 1 t * x 1 + a 1 2 t * x 2) := (rfl)

@[simp]
theorem lotkaVolterraField_two (γ : Fin 4 → ℝ → ℝ) (a : Fin 4 → Fin 4 → ℝ → ℝ)
    (t : ℝ) (x : Fin 4 → ℝ) :
    lotkaVolterraField γ a t x 2 =
      x 2 * (γ 2 t + a 2 1 t * x 1 - a 2 2 t * x 2 + a 2 3 t * x 3) := (rfl)

@[simp]
theorem lotkaVolterraField_three (γ : Fin 4 → ℝ → ℝ) (a : Fin 4 → Fin 4 → ℝ → ℝ)
    (t : ℝ) (x : Fin 4 → ℝ) :
    lotkaVolterraField γ a t x 3 = x 3 * (γ 3 t + a 3 2 t * x 2 - a 3 3 t * x 3) := (rfl)

/-- Exact spatial partial derivatives of the 4D Lotka–Volterra vector field. -/
theorem partialDeriv_lotkaVolterraField (γ : Fin 4 → ℝ → ℝ) (a : Fin 4 → Fin 4 → ℝ → ℝ)
    (t : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    partialDeriv (lotkaVolterraField γ a) t x i j =
      match i.val, j.val with
      | 0, 0 => γ 0 t - 2 * a 0 0 t * x 0 - a 0 3 t * x 3
      | 0, 3 => -(a 0 3 t * x 0)
      | 1, 0 => a 1 0 t * x 1
      | 1, 1 => γ 1 t + a 1 0 t * x 0 - 2 * a 1 1 t * x 1 + a 1 2 t * x 2
      | 1, 2 => a 1 2 t * x 1
      | 2, 1 => a 2 1 t * x 2
      | 2, 2 => γ 2 t + a 2 1 t * x 1 - 2 * a 2 2 t * x 2 + a 2 3 t * x 3
      | 2, 3 => a 2 3 t * x 2
      | 3, 2 => a 3 2 t * x 3
      | 3, 3 => γ 3 t + a 3 2 t * x 2 - 2 * a 3 3 t * x 3
      | _, _ => 0 := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  interval_cases iv
  · have hlin :=
      ((hasFDerivAt_const (γ 0 t) x).sub ((p 0).hasFDerivAt.const_mul (a 0 0 t))).sub
        ((p 3).hasFDerivAt.const_mul (a 0 3 t))
    have hfd := (p 0).hasFDerivAt.mul hlin
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [p, Fin.ext_iff] <;> ring
  · have hlin :=
      (((hasFDerivAt_const (γ 1 t) x).add ((p 0).hasFDerivAt.const_mul (a 1 0 t))).sub
        ((p 1).hasFDerivAt.const_mul (a 1 1 t))).add
        ((p 2).hasFDerivAt.const_mul (a 1 2 t))
    have hfd := (p 1).hasFDerivAt.mul hlin
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [p, Fin.ext_iff] <;> ring
  · have hlin :=
      (((hasFDerivAt_const (γ 2 t) x).add ((p 1).hasFDerivAt.const_mul (a 2 1 t))).sub
        ((p 2).hasFDerivAt.const_mul (a 2 2 t))).add
        ((p 3).hasFDerivAt.const_mul (a 2 3 t))
    have hfd := (p 2).hasFDerivAt.mul hlin
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [p, Fin.ext_iff] <;> ring
  · have hlin :=
      ((hasFDerivAt_const (γ 3 t) x).add ((p 2).hasFDerivAt.const_mul (a 3 2 t))).sub
        ((p 3).hasFDerivAt.const_mul (a 3 3 t))
    have hfd := (p 3).hasFDerivAt.mul hlin
    rw [partialDeriv_eq_of_hasFDerivAt_coord hfd ⟨jv, hj⟩]
    interval_cases jv <;> dsimp only <;> simp [p, Fin.ext_iff] <;> ring

private lemma contDiff_uncurry_lotkaVolterraField {γ : Fin 4 → ℝ → ℝ}
    {a : Fin 4 → Fin 4 → ℝ → ℝ}
    (hγ_c1 : ∀ i : Fin 4, ContDiff ℝ 1 (γ i))
    (ha_c1 : ∀ i j : Fin 4, ContDiff ℝ 1 (a i j)) :
    ContDiff ℝ 1 (Function.uncurry (lotkaVolterraField γ a)) := by
  rw [contDiff_pi]
  intro i
  have hx : ∀ k : Fin 4, ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) ↦ p.2 k) := fun k ↦ by
    exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).comp contDiff_snd
  have hg : ∀ k : Fin 4, ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) ↦ γ k p.1) :=
    fun k ↦ (hγ_c1 k).comp contDiff_fst
  have ha' : ∀ k l : Fin 4, ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) ↦ a k l p.1) :=
    fun k l ↦ (ha_c1 k l).comp contDiff_fst
  fin_cases i
  · exact (hx 0).mul (((hg 0).sub ((ha' 0 0).mul (hx 0))).sub ((ha' 0 3).mul (hx 3)))
  · exact (hx 1).mul ((((hg 1).add ((ha' 1 0).mul (hx 0))).sub ((ha' 1 1).mul (hx 1))).add
      ((ha' 1 2).mul (hx 2)))
  · exact (hx 2).mul ((((hg 2).add ((ha' 2 1).mul (hx 1))).sub ((ha' 2 2).mul (hx 2))).add
      ((ha' 2 3).mul (hx 3)))
  · exact (hx 3).mul (((hg 3).add ((ha' 3 2).mul (hx 2))).sub ((ha' 3 3).mul (hx 3)))

private lemma periodic_lotkaVolterraField {γ : Fin 4 → ℝ → ℝ}
    {a : Fin 4 → Fin 4 → ℝ → ℝ} {T : ℝ}
    (hγ_per : ∀ i : Fin 4, Function.Periodic (γ i) T)
    (ha_per : ∀ i j : Fin 4, Function.Periodic (a i j) T)
    (t : ℝ) (x : Fin 4 → ℝ) :
    lotkaVolterraField γ a (t + T) x = lotkaVolterraField γ a t x := by
  ext i
  rw [lotkaVolterraField_def, lotkaVolterraField_def]
  fin_cases i
  · rw [hγ_per 0 t, ha_per 0 0 t, ha_per 0 3 t]
  · rw [hγ_per 1 t, ha_per 1 0 t, ha_per 1 1 t, ha_per 1 2 t]
  · rw [hγ_per 2 t, ha_per 2 1 t, ha_per 2 2 t, ha_per 2 3 t]
  · rw [hγ_per 3 t, ha_per 3 2 t, ha_per 3 3 t]

/-- **Section 5.3 Lotka–Volterra (Negative Feedback Regime)**: when `a₁₄(t) > 0` (together with
`a₂₁, a₃₂, a₄₃ > 0` and `a₂₃, a₃₄ ≥ 0`), the $T$-periodic 4D Lotka–Volterra system is a reduced
negative cyclic feedback field (`Δ = -1`) on `posOrthant 4`. -/
theorem isSimpleCyclicFeedbackField_lotkaVolterra_neg
    {γ : Fin 4 → ℝ → ℝ} {a : Fin 4 → Fin 4 → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ_c1 : ∀ i : Fin 4, ContDiff ℝ 1 (γ i))
    (ha_c1 : ∀ i j : Fin 4, ContDiff ℝ 1 (a i j))
    (hγ_per : ∀ i : Fin 4, Function.Periodic (γ i) T)
    (ha_per : ∀ i j : Fin 4, Function.Periodic (a i j) T)
    (ha03 : ∀ t, 0 < a 0 3 t) (ha10 : ∀ t, 0 < a 1 0 t)
    (ha21 : ∀ t, 0 < a 2 1 t) (ha32 : ∀ t, 0 < a 3 2 t)
    (ha12 : ∀ t, 0 ≤ a 1 2 t) (ha23 : ∀ t, 0 ≤ a 2 3 t) :
    IsSimpleCyclicFeedbackField (posOrthant 4) T (-1) (lotkaVolterraField γ a) := by
  refine isSimpleCyclicFeedbackField_iff.mpr
    ⟨Or.inr rfl, isCyclicFeedbackField_iff.mpr
      ⟨hT, isOpen_posOrthant 4, convex_posOrthant 4, nonempty_posOrthant 4,
        ?_, (contDiff_uncurry_lotkaVolterraField hγ_c1 ha_c1).contDiffOn,
        (fun t x _ ↦ periodic_lotkaVolterraField hγ_per ha_per t x), ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp [simpleSign_def]
  · intro t x _ i j hij hprev hnext
    rw [partialDeriv_lotkaVolterraField]
    fin_cases i <;> fin_cases j <;> simp_all [ODE.cyclicPrev_def, ODE.cyclicNext_def]
  · intro t x hx i
    rw [cyclicPrev_fin4]
    rcases i with ⟨iv, hi⟩
    interval_cases iv
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha03 t) (mem_posOrthant_iff.mp hx 0)
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha10 t) (mem_posOrthant_iff.mp hx 1)
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha21 t) (mem_posOrthant_iff.mp hx 2)
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha32 t) (mem_posOrthant_iff.mp hx 3)
  · intro t x hx i
    rw [cyclicNext_fin4]
    rcases i with ⟨iv, hi⟩
    interval_cases iv
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]; dsimp only; norm_num
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_nonneg (ha12 t) (mem_posOrthant_iff.mp hx 1).le
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_nonneg (ha23 t) (mem_posOrthant_iff.mp hx 2).le
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]; dsimp only; norm_num

/-- **Section 5.3 Lotka–Volterra (Tridiagonal Cooperative Regime)**: when `a₁₄(t) = 0` (and
`a₂₁, a₃₂, a₄₃, a₂₃, a₃₄ ≥ 0`), the Jacobian matrix of the 4D Lotka–Volterra system at every
point `x ∈ posOrthant 4` is tridiagonal Metzler ($1$-cooperative). -/
theorem isTridiagonalMetzlerMatrix_lotkaVolterra_zero
    {γ : Fin 4 → ℝ → ℝ} {a : Fin 4 → Fin 4 → ℝ → ℝ}
    (ha03 : ∀ t, a 0 3 t = 0)
    (ha10 : ∀ t, 0 ≤ a 1 0 t) (ha21 : ∀ t, 0 ≤ a 2 1 t) (ha32 : ∀ t, 0 ≤ a 3 2 t)
    (ha12 : ∀ t, 0 ≤ a 1 2 t) (ha23 : ∀ t, 0 ≤ a 2 3 t)
    (t : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ posOrthant 4) :
    IsTridiagonalMetzlerMatrix (jacobianMatrix (lotkaVolterraField γ a) t x) := by
  rw [isTridiagonalMetzlerMatrix_iff]
  constructor
  · intro i j hne hup hdn
    rw [jacobianMatrix_apply, partialDeriv_lotkaVolterraField]
    fin_cases i <;> fin_cases j <;> dsimp only
    all_goals first
      | rfl
      | exact absurd rfl hne
      | exact absurd rfl hup
      | exact absurd rfl hdn
      | simp only [ha03 t, zero_mul, neg_zero]
  · intro i j hadj
    rw [jacobianMatrix_apply, partialDeriv_lotkaVolterraField]
    fin_cases i <;> fin_cases j <;> dsimp only at hadj ⊢
    all_goals first
      | exact le_rfl
      | exact mul_nonneg (ha10 t) (mem_posOrthant_iff.mp hx 1).le
      | exact mul_nonneg (ha12 t) (mem_posOrthant_iff.mp hx 1).le
      | exact mul_nonneg (ha21 t) (mem_posOrthant_iff.mp hx 2).le
      | exact mul_nonneg (ha23 t) (mem_posOrthant_iff.mp hx 2).le
      | exact mul_nonneg (ha32 t) (mem_posOrthant_iff.mp hx 3).le
      | exact False.elim (by omega)

/-- **Section 5.3 Lotka–Volterra (Positive Feedback / Cooperative Regime)**: when `a₁₄(t) < 0`
(together with `a₂₁, a₃₂, a₄₃ > 0` and `a₂₃, a₃₄ ≥ 0`), the $T$-periodic 4D Lotka–Volterra system
is a reduced positive cyclic feedback (cooperative) field (`Δ = 1`) on `posOrthant 4`. -/
theorem isSimpleCyclicFeedbackField_lotkaVolterra_pos
    {γ : Fin 4 → ℝ → ℝ} {a : Fin 4 → Fin 4 → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ_c1 : ∀ i : Fin 4, ContDiff ℝ 1 (γ i))
    (ha_c1 : ∀ i j : Fin 4, ContDiff ℝ 1 (a i j))
    (hγ_per : ∀ i : Fin 4, Function.Periodic (γ i) T)
    (ha_per : ∀ i j : Fin 4, Function.Periodic (a i j) T)
    (ha03 : ∀ t, a 0 3 t < 0) (ha10 : ∀ t, 0 < a 1 0 t)
    (ha21 : ∀ t, 0 < a 2 1 t) (ha32 : ∀ t, 0 < a 3 2 t)
    (ha12 : ∀ t, 0 ≤ a 1 2 t) (ha23 : ∀ t, 0 ≤ a 2 3 t) :
    IsSimpleCyclicFeedbackField (posOrthant 4) T 1 (lotkaVolterraField γ a) := by
  refine isSimpleCyclicFeedbackField_iff.mpr
    ⟨Or.inl rfl, isCyclicFeedbackField_iff.mpr
      ⟨hT, isOpen_posOrthant 4, convex_posOrthant 4, nonempty_posOrthant 4,
        ?_, (contDiff_uncurry_lotkaVolterraField hγ_c1 ha_c1).contDiffOn,
        (fun t x _ ↦ periodic_lotkaVolterraField hγ_per ha_per t x), ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp [simpleSign_def]
  · intro t x _ i j hij hprev hnext
    rw [partialDeriv_lotkaVolterraField]
    fin_cases i <;> fin_cases j <;> simp_all [ODE.cyclicPrev_def, ODE.cyclicNext_def]
  · intro t x hx i
    rw [cyclicPrev_fin4]
    rcases i with ⟨iv, hi⟩
    interval_cases iv
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_neg_of_neg_of_pos (ha03 t) (mem_posOrthant_iff.mp hx 0)
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha10 t) (mem_posOrthant_iff.mp hx 1)
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha21 t) (mem_posOrthant_iff.mp hx 2)
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_pos (ha32 t) (mem_posOrthant_iff.mp hx 3)
  · intro t x hx i
    rw [cyclicNext_fin4]
    rcases i with ⟨iv, hi⟩
    interval_cases iv
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]; dsimp only; norm_num
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_nonneg (ha12 t) (mem_posOrthant_iff.mp hx 1).le
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]
      dsimp only
      norm_num
      exact mul_nonneg (ha23 t) (mem_posOrthant_iff.mp hx 2).le
    · rw [partialDeriv_lotkaVolterraField, simpleSign_def]; dsimp only; norm_num

end ConcreteModels

section Witnesses

/-- Positive witness for `IsSimpleCyclicFeedbackField` on the nontrivial carrier `Fin 4 → ℝ` via
the unit-parameter antithetic integral feedback controller. -/
theorem exists_isSimpleCyclicFeedbackField_witness :
    ∃ f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ),
      IsSimpleCyclicFeedbackField (posOrthant 4) 1 (-1) f :=
  ⟨antitheticField (fun _ ↦ 1),
    isSimpleCyclicFeedbackField_antitheticField (fun _ ↦ one_pos) one_pos⟩

/-- Positive witness for `IsCyclicFeedbackField` on the nontrivial carrier `Fin 4 → ℝ`. -/
theorem exists_isCyclicFeedbackField_witness :
    ∃ (δ : Fin 4 → ℝ) (f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      IsCyclicFeedbackField (posOrthant 4) 1 δ f :=
  ⟨simpleSign (-1), antitheticField (fun _ ↦ 1),
    (isSimpleCyclicFeedbackField_iff.mp
      (isSimpleCyclicFeedbackField_antitheticField (fun _ ↦ one_pos) one_pos)).2⟩

/-- Negative witness for `IsCyclicFeedbackField` on `Fin 4 → ℝ`: the zero vector field fails the
strict cyclic-predecessor sign condition. -/
theorem exists_not_isCyclicFeedbackField_witness :
    ∃ f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ),
      ∀ δ : Fin 4 → ℝ, ¬ IsCyclicFeedbackField (posOrthant 4) 1 δ f := by
  refine ⟨fun _ _ _ ↦ 0, fun δ h ↦ ?_⟩
  rcases isCyclicFeedbackField_iff.mp h with ⟨_, _, _, _, _, _, _, _, hprev, _⟩
  have h0 := hprev 0 (fun _ ↦ 1) (mem_posOrthant_iff.mpr fun _ ↦ one_pos) 0
  simp at h0

/-- Negative witness for `IsSimpleCyclicFeedbackField` on `Fin 4 → ℝ`: the zero vector field fails
for every `Δ : ℝ`. -/
theorem exists_not_isSimpleCyclicFeedbackField_witness :
    ∃ f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ),
      ∀ Δ : ℝ, ¬ IsSimpleCyclicFeedbackField (posOrthant 4) 1 Δ f := by
  obtain ⟨f, hf⟩ := exists_not_isCyclicFeedbackField_witness
  exact ⟨f, fun Δ h ↦ hf (simpleSign Δ) (isSimpleCyclicFeedbackField_iff.mp h).2⟩

end Witnesses

end Papers.arxiv_2401_08137
