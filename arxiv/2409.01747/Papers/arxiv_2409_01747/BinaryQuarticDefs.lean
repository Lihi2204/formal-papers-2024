module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of a
   class of cyclic symmetric tensors", arXiv:2409.01747, https://arxiv.org/abs/2409.01747.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import PaperLib.Algebra.Polynomial.RealNonnegative
public import Papers.arxiv_2409_01747.TensorBasics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Quartic Invariants, `lem:21` Conditions, and Polynomial Bridges

Invariants `\eta`, `\chi`, `\Delta`, exact `lem:21` predicate definitions, symmetric binary
quartic tensor builder, and univariate polynomial bridges for Section 2 of `arXiv:2409.01747`.

## Main declarations

* `quarticEta`, `quarticChi`, `quarticDelta`: binary quartic invariants (`main.tex:56-64`).
* `Lem21PosDefCond`, `Lem21PosSemidefCond`: exact conditions from `lem:21` (`main.tex:66-81`).
* `symmBinaryQuarticTensor`: canonical 5-parameter symmetric 4th-order 2-dimensional tensor.
* `quarticDelta_eq_mul_quarticDisc`, `quarticDisc_tensor2`: connections to `Polynomial.quarticDisc`.
* `isPosSemidef_two_iff_isNonnegRealPoly`, `isPosDef_two_iff_isPosRealPoly`: polynomial reduction.

## Source correspondence

* `main.tex` (`arXiv:2409.01747`), Section 2:
  - Eqs. `(56-64)`: `quarticEta`, `quarticChi`, `quarticDelta`.
  - Lemma 2.1 (`\label{lem:21}`, `main.tex:65-82`): `Lem21PosDefCond`, `Lem21PosSemidefCond`.

## Formalization Notes

None in the definitions module (`lem:21` errata are proved in `BinaryQuarticCriterion`).
-/

public section

namespace Papers.arxiv_2409_01747

open CubicTensor Polynomial

/-! ### Invariants, Statement Conditions & Symmetric Binary Builder -/

section Definitions

/-- Quartic invariant `\eta = t_{1111} t_{2222} - 4 t_{1112} t_{1222} + 3 t_{1122}^2`
(`main.tex:61`). -/
@[expose] def quarticEta {R : Type*} [Ring R] (T : CubicTensor 4 2 R) : R :=
  T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
    3 * T ![0, 0, 1, 1] ^ 2

theorem quarticEta_def {R : Type*} [Ring R] (T : CubicTensor 4 2 R) :
    quarticEta T = T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
      3 * T ![0, 0, 1, 1] ^ 2 := rfl

/-- Quartic invariant `\chi` (`main.tex:62`). -/
@[expose] def quarticChi {R : Type*} [Ring R] (T : CubicTensor 4 2 R) : R :=
  T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
    2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
    T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2 -
    T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1]

theorem quarticChi_def {R : Type*} [Ring R] (T : CubicTensor 4 2 R) :
    quarticChi T = T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
      2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
      T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2 -
      T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1] := rfl

/-- Scaled binary quartic discriminant `\Delta = 4 \cdot 12^3 (\eta^3 - 27 \chi^2)`
(`main.tex:56-60`). -/
@[expose] def quarticDelta {R : Type*} [Ring R] (T : CubicTensor 4 2 R) : R :=
  4 * 12 ^ 3 * (quarticEta T ^ 3 - 27 * quarticChi T ^ 2)

theorem quarticDelta_def {R : Type*} [Ring R] (T : CubicTensor 4 2 R) :
    quarticDelta T = 4 * 12 ^ 3 * (quarticEta T ^ 3 - 27 * quarticChi T ^ 2) := rfl

/-- Positive-definiteness condition of `lem:21` (`main.tex:66-73`). -/
@[expose] def Lem21PosDefCond (T : CubicTensor 4 2 ℝ) : Prop :=
  let a := T ![0, 0, 0, 0]
  let b := T ![0, 0, 0, 1]
  let c := T ![0, 0, 1, 1]
  let d := T ![0, 1, 1, 1]
  let e := T ![1, 1, 1, 1]
  let η := quarticEta T
  let χ := quarticChi T
  (η ^ 3 - 27 * χ ^ 2 = 0 ∧
    b * Real.sqrt e = d * Real.sqrt a ∧
    2 * b ^ 2 + a * Real.sqrt (a * e) = 3 * a * c ∧
    3 * a * c < 3 * a * Real.sqrt (a * e)) ∨
  (0 < η ^ 3 - 27 * χ ^ 2 ∧
    |b * Real.sqrt e - d * Real.sqrt a| ≤
      Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
    ((-Real.sqrt (a * e) < 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
      (Real.sqrt (a * e) < c ∧
        |b * Real.sqrt e + d * Real.sqrt a| ≤
          Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3)))))

theorem lem21PosDefCond_def (T : CubicTensor 4 2 ℝ) :
    Lem21PosDefCond T =
      ((quarticEta T ^ 3 - 27 * quarticChi T ^ 2 = 0 ∧
        T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) =
          T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) ∧
        2 * T ![0, 0, 0, 1] ^ 2 +
          T ![0, 0, 0, 0] * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) =
          3 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] ∧
        3 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] <
          3 * T ![0, 0, 0, 0] * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∨
      (0 < quarticEta T ^ 3 - 27 * quarticChi T ^ 2 ∧
        |T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) -
            T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])| ≤
          Real.sqrt (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
            2 * Real.sqrt ((T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ^ 3)) ∧
        ((-Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) < 3 * T ![0, 0, 1, 1] ∧
          3 * T ![0, 0, 1, 1] ≤ 3 * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∨
        (Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) < T ![0, 0, 1, 1] ∧
          |T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) +
              T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])| ≤
            Real.sqrt (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] -
              2 * Real.sqrt ((T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ^ 3)))))) := rfl

/-- Positive-semidefiniteness condition of `lem:21` (`main.tex:75-81`). -/
@[expose] def Lem21PosSemidefCond (T : CubicTensor 4 2 ℝ) : Prop :=
  let a := T ![0, 0, 0, 0]
  let b := T ![0, 0, 0, 1]
  let c := T ![0, 0, 1, 1]
  let d := T ![0, 1, 1, 1]
  let e := T ![1, 1, 1, 1]
  0 ≤ quarticEta T ^ 3 - 27 * quarticChi T ^ 2 ∧
  |b * Real.sqrt e - d * Real.sqrt a| ≤
    Real.sqrt (6 * a * c * e + 2 * Real.sqrt ((a * e) ^ 3)) ∧
  ((-Real.sqrt (a * e) ≤ 3 * c ∧ 3 * c ≤ 3 * Real.sqrt (a * e)) ∨
    (Real.sqrt (a * e) < c ∧
      |b * Real.sqrt e + d * Real.sqrt a| ≤
        Real.sqrt (6 * a * c * e - 2 * Real.sqrt ((a * e) ^ 3))))

theorem lem21PosSemidefCond_def (T : CubicTensor 4 2 ℝ) :
    Lem21PosSemidefCond T =
      (0 ≤ quarticEta T ^ 3 - 27 * quarticChi T ^ 2 ∧
        |T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) -
            T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])| ≤
          Real.sqrt (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
            2 * Real.sqrt ((T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ^ 3)) ∧
        ((-Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ≤ 3 * T ![0, 0, 1, 1] ∧
          3 * T ![0, 0, 1, 1] ≤ 3 * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∨
        (Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) < T ![0, 0, 1, 1] ∧
          |T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) +
              T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])| ≤
            Real.sqrt (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] -
              2 * Real.sqrt ((T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ^ 3))))) := rfl

/-- Symmetric 4th-order 2-dimensional tensor with `t₁₁₁₁ = c₄`, `t₁₁₁₂ = c₃`, `t₁₁₂₂ = c₂`,
`t₁₂₂₂ = c₁`, and `t₂₂₂₂ = c₀`. -/
@[expose] def symmBinaryQuarticTensor {R : Type*} (c₄ c₃ c₂ c₁ c₀ : R) : CubicTensor 4 2 R :=
  fun idx ↦ match (idx 0 : ℕ) + idx 1 + idx 2 + idx 3 with
    | 0 => c₄
    | 1 => c₃
    | 2 => c₂
    | 3 => c₁
    | _ => c₀

theorem symmBinaryQuarticTensor_isSymmetric {R : Type*} (c₄ c₃ c₂ c₁ c₀ : R) :
    (symmBinaryQuarticTensor c₄ c₃ c₂ c₁ c₀).IsSymmetric := by
  intro π idx
  dsimp [symmBinaryQuarticTensor]
  have hsum : (∑ k : Fin 4, ((idx ∘ π) k : ℕ)) = ∑ k : Fin 4, (idx k : ℕ) :=
    Equiv.sum_comp π (fun k ↦ (idx k : ℕ))
  simp only [Fin.sum_univ_four, Function.comp_apply] at hsum
  have hsum' : ((idx (π 0) : ℕ) + idx (π 1) + idx (π 2) + idx (π 3)) =
      ((idx 0 : ℕ) + idx 1 + idx 2 + idx 3) := by omega
  rw [hsum']

theorem symmBinaryQuarticTensor_entries {R : Type*} (c₄ c₃ c₂ c₁ c₀ : R) :
    symmBinaryQuarticTensor c₄ c₃ c₂ c₁ c₀ ![0, 0, 0, 0] = c₄ ∧
    symmBinaryQuarticTensor c₄ c₃ c₂ c₁ c₀ ![0, 0, 0, 1] = c₃ ∧
    symmBinaryQuarticTensor c₄ c₃ c₂ c₁ c₀ ![0, 0, 1, 1] = c₂ ∧
    symmBinaryQuarticTensor c₄ c₃ c₂ c₁ c₀ ![0, 1, 1, 1] = c₁ ∧
    symmBinaryQuarticTensor c₄ c₃ c₂ c₁ c₀ ![1, 1, 1, 1] = c₀ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical `const_zero` index helper for `Fin 4 → Fin 2`. -/
theorem const_zero_fin4_two_eq : (fun _ : Fin 4 ↦ (0 : Fin 2)) = ![0, 0, 0, 0] :=
  funext fun k ↦ by fin_cases k <;> rfl

/-- Canonical `const_one` index helper for `Fin 4 → Fin 2`. -/
theorem const_one_fin4_two_eq : (fun _ : Fin 4 ↦ (1 : Fin 2)) = ![1, 1, 1, 1] :=
  funext fun k ↦ by fin_cases k <;> rfl

end Definitions

/-! ### Polynomial Bridge -/

section PolynomialBridge

/-- Relation between `quarticDelta` (`main.tex:56-60`) and `Polynomial.quarticDisc`. -/
theorem quarticDelta_eq_mul_quarticDisc (T : CubicTensor 4 2 ℝ) :
    quarticDelta T =
      27 * Polynomial.quarticDisc (T ![0, 0, 0, 0]) (4 * T ![0, 0, 0, 1])
        (6 * T ![0, 0, 1, 1]) (4 * T ![0, 1, 1, 1]) (T ![1, 1, 1, 1]) := by
  simp only [quarticDelta_def, quarticEta_def, quarticChi_def, quarticDisc_def]
  ring

theorem quarticDisc_tensor2 (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    Polynomial.quarticDisc a₄ (4 * a₃) (6 * a₂) (4 * a₁) a₀ =
      256 * ((a₄ * a₀ - 4 * a₃ * a₁ + 3 * a₂ ^ 2) ^ 3 -
        27 * (a₄ * a₂ * a₀ + 2 * a₃ * a₂ * a₁ - a₂ ^ 3 - a₄ * a₁ ^ 2 - a₃ ^ 2 * a₀) ^ 2) := by
  simp only [quarticDisc_def]; ring

private lemma eval_quarticPoly_tensor2 (T : CubicTensor 4 2 ℝ) (t : ℝ) :
    (quarticPoly (T ![0, 0, 0, 0]) (4 * T ![0, 0, 0, 1]) (6 * T ![0, 0, 1, 1])
      (4 * T ![0, 1, 1, 1]) (T ![1, 1, 1, 1])).eval t =
      T ![0, 0, 0, 0] * t ^ 4 + 4 * T ![0, 0, 0, 1] * t ^ 3 +
        6 * T ![0, 0, 1, 1] * t ^ 2 + 4 * T ![0, 1, 1, 1] * t + T ![1, 1, 1, 1] := by
  simp only [quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]

private lemma homogForm_two_eq_eval {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    {x : Fin 2 → ℝ} (hx1 : x 1 ≠ 0) :
    T.homogForm x = x 1 ^ 4 * (quarticPoly (T ![0, 0, 0, 0]) (4 * T ![0, 0, 0, 1])
      (6 * T ![0, 0, 1, 1]) (4 * T ![0, 1, 1, 1]) (T ![1, 1, 1, 1])).eval (x 0 / x 1) := by
  rw [isSymm4_homogForm_two hT, eval_quarticPoly_tensor2]
  field_simp [hx1]

private lemma homogForm_two_vecCons_one {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) (t : ℝ) :
    T.homogForm ![t, 1] = (quarticPoly (T ![0, 0, 0, 0]) (4 * T ![0, 0, 0, 1])
      (6 * T ![0, 0, 1, 1]) (4 * T ![0, 1, 1, 1]) (T ![1, 1, 1, 1])).eval t := by
  rw [isSymm4_homogForm_two hT, eval_quarticPoly_tensor2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Polynomial characterization of positive semidefiniteness for 4th-order 2-dimensional
symmetric tensors. -/
theorem isPosSemidef_two_iff_isNonnegRealPoly {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) :
    T.IsPosSemidef ↔
      0 ≤ T ![0, 0, 0, 0] ∧
        (quarticPoly (T ![0, 0, 0, 0]) (4 * T ![0, 0, 0, 1]) (6 * T ![0, 0, 1, 1])
          (4 * T ![0, 1, 1, 1]) (T ![1, 1, 1, 1])).IsNonnegRealPoly := by
  constructor
  · intro hpsd
    have ha : 0 ≤ T ![0, 0, 0, 0] := by
      rw [← const_zero_fin4_two_eq]; exact hpsd.diag_nonneg 0
    refine ⟨ha, isNonnegRealPoly_iff.mpr fun t ↦ ?_⟩
    rw [← homogForm_two_vecCons_one hT t]
    exact hpsd ![t, 1]
  · rintro ⟨ha, hp⟩ x
    by_cases hx1 : x 1 = 0
    · rw [isSymm4_homogForm_two hT, hx1]
      have hx4 : 0 ≤ x 0 ^ 4 := by have := sq_nonneg (x 0 ^ 2); nlinarith only [this]
      nlinarith only [ha, hx4]
    · rw [homogForm_two_eq_eval hT hx1]
      have hx4 : 0 ≤ x 1 ^ 4 := by have := sq_nonneg (x 1 ^ 2); nlinarith only [this]
      exact mul_nonneg hx4 (isNonnegRealPoly_iff.mp hp _)

/-- Polynomial characterization of positive definiteness for 4th-order 2-dimensional
symmetric tensors. -/
theorem isPosDef_two_iff_isPosRealPoly {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric) :
    T.IsPosDef ↔
      0 < T ![0, 0, 0, 0] ∧
        (quarticPoly (T ![0, 0, 0, 0]) (4 * T ![0, 0, 0, 1]) (6 * T ![0, 0, 1, 1])
          (4 * T ![0, 1, 1, 1]) (T ![1, 1, 1, 1])).IsPosRealPoly := by
  constructor
  · intro hpd
    have ha : 0 < T ![0, 0, 0, 0] := by
      rw [← const_zero_fin4_two_eq]; exact hpd.diag_pos 0
    refine ⟨ha, isPosRealPoly_iff.mpr fun t ↦ ?_⟩
    rw [← homogForm_two_vecCons_one hT t]
    exact hpd ![t, 1] fun h0 ↦ by simpa using congrFun h0 1
  · rintro ⟨ha, hp⟩ x hx
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      rw [isSymm4_homogForm_two hT, hx1]
      have hx0_pow : 0 < x 0 ^ 4 := by have := sq_pos_of_ne_zero hx0; nlinarith only [this]
      nlinarith only [ha, hx0_pow]
    · rw [homogForm_two_eq_eval hT hx1]
      have hx1_pow : 0 < x 1 ^ 4 := by have := sq_pos_of_ne_zero hx1; nlinarith only [this]
      exact mul_pos hx1_pow (isPosRealPoly_iff.mp hp _)

end PolynomialBridge

end Papers.arxiv_2409_01747
