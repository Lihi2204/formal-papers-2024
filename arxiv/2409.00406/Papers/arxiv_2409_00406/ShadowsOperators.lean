module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Papers.arxiv_2409_00406.ShadowsBasic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Fourth-Order Linearized Operators `L_n` and `\tilde{L}_n`

Formalization under standard Lean axioms of the fourth-order linearized invariant difference
operators `L_n` and `\tilde{L}_n`, coefficient relations `\label{CnRelations}`, operator
factorization, and kernel membership for `shadowY1`, `shadowY2`, `shadowY3`, and `shadowY4Bar` from
Section 4 of Harrow and Hone, *Casting more light in the shadows: dual Somos-5 sequences*
(`arXiv:2409.00406v1`).

## Main declarations

* `dualJ1CoeffC_zero`, `dualJ1CoeffC_one`, `dualJ1CoeffC_two`, `dualJ1CoeffC_three`,
  `dualJ1CoeffC_four`: explicit coordinate formulas for `C_n^{(0)}, …, C_n^{(4)}`.
* `shadowOpL`, `shadowRhsF`, `dualJ1_eq_iff_shadowOpL`: the fourth-order linear difference
  operator `L_n`, the inhomogeneous forcing `F_n`, and equivalence with `J^{(1)} = J₁`.
* `dualJ1CoeffC_even_sum`, `dualJ1CoeffC_odd_sum`, `dualJ1CoeffC_sum`, `dualJ1CoeffC_two_eq`,
  `dualJ1CoeffC_three_eq`, `dualJ1CoeffC_four_eq`, `dualJ1CoeffC_weighted_sum`: coefficient
  identities and `\label{CnRelations}`.
* `tildeCoeff0`, `tildeCoeff1`, `shadowOpLTilde`, `shadowOpL_mul_eq_fiveProd_mul_shadowOpLTilde`:
  conjugate operator `\tilde{L}_n` and its multiplicative factorization
  `L_n(x_n Y_n) = x_n x_{n+1} x_{n+2} x_{n+3} x_{n+4} \tilde{L}_n(Y_n)`.
* `shadowOpLTilde_const`, `shadowOpLTilde_linear`, `shadowOpLTilde_alt`, `shadowOpL_shadowY1`,
  `shadowOpL_shadowY2`, `shadowOpL_self`, `shadowOpL_shadowY3`, `shadowOpL_shadowY4Bar`,
  `dualJ1_shadowY4Bar`: explicit kernel membership for all four basic shadows and `J^{(1)} = 0`
  for `shadowY4Bar`.

## Source correspondence

* `S5shadows.tex` `\label{LnFull}`, `\label{CnRelations}`
  (`S5shadows.tex:671–741`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

/-! ### 3. Fourth-order operators `L_n` and `\tilde{L}_n`, coefficient relations, and kernels -/

section FourthOrderOperators

variable {R : Type*} [CommRing R]

/-- Explicit formula for the coefficient `C_n^{(0)}` of `L_n`. -/
theorem dualJ1CoeffC_zero (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 0 =
      α₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) +
        β₀ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) - x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) :=
  rfl

/-- Explicit formula for the coefficient `C_n^{(1)}` of `L_n`. -/
theorem dualJ1CoeffC_one (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 1 =
      α₀ * (x n * x (n + 2) ^ 2 * x (n + 3) ^ 2 -
        x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4)) +
        x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) - x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 :=
  rfl

/-- Explicit formula for the coefficient `C_n^{(2)}` of `L_n`. -/
theorem dualJ1CoeffC_two (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 2 =
      x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) + x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 -
        α₀ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) +
          x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) -
        2 * β₀ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) :=
  rfl

/-- Explicit formula for the coefficient `C_n^{(3)}` of `L_n`. -/
theorem dualJ1CoeffC_three (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 3 =
      α₀ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) -
        x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
        x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 - x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) :=
  rfl

/-- Explicit formula for the coefficient `C_n^{(4)}` of `L_n`. -/
theorem dualJ1CoeffC_four (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 4 =
      α₀ * x n * x (n + 2) ^ 2 * x (n + 3) ^ 2 +
        β₀ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) - x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 :=
  rfl

/-- Fourth-order linear difference operator `L_n(y_n) = \sum_{j=0}^4 C_n^{(j)} x_{n+j}^{-1} y_{n+j}`
(`S5shadows.tex:674`). -/
noncomputable def shadowOpL (α₀ β₀ : R) (x y : ℤ → R) (n : ℤ) : R :=
  ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)

theorem shadowOpL_def (α₀ β₀ : R) (x y : ℤ → R) :
    shadowOpL α₀ β₀ x y =
      fun n ↦ ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j) := by
  rfl

@[simp, grind =]
theorem shadowOpL_apply (α₀ β₀ : R) (x y : ℤ → R) (n : ℤ) :
    shadowOpL α₀ β₀ x y n =
      ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j) := by
  rfl

/-- Right-hand side `F_n = D_n - J^{(1)} x_n x_{n+1} x_{n+2} x_{n+3} x_{n+4}` of `\eqref{LnFull}`
(`S5shadows.tex:675`). -/
def shadowRhsF (α₁ β₁ J₁ : R) (x : ℤ → R) (n : ℤ) : R :=
  dualJ1NumD α₁ β₁ x n - J₁ * fiveProd x n

theorem shadowRhsF_def (α₁ β₁ J₁ : R) (x : ℤ → R) :
    shadowRhsF α₁ β₁ J₁ x = fun n ↦ dualJ1NumD α₁ β₁ x n - J₁ * fiveProd x n := by
  rfl

@[simp, grind =]
theorem shadowRhsF_apply (α₁ β₁ J₁ : R) (x : ℤ → R) (n : ℤ) :
    shadowRhsF α₁ β₁ J₁ x n = dualJ1NumD α₁ β₁ x n - J₁ * fiveProd x n := by
  rfl

private lemma isUnit_fiveProd_of_window {x : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    IsUnit (fiveProd x n) := by
  rw [fiveProd_def]
  simpa using ((((hu 0).mul (hu 1)).mul (hu 2)).mul (hu 3)).mul (hu 4)

/-- Equivalence between `J^{(1)} = J₁` (`\eqref{DualJDefinition}`) and the fourth-order linear
inhomogeneous difference equation `L_n(y_n) = F_n`. -/
theorem dualJ1_eq_iff_shadowOpL {α₀ β₀ α₁ β₁ J₁ : R} {x y : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    dualJ1 α₀ β₀ α₁ β₁ x y n = J₁ ↔
      shadowOpL α₀ β₀ x y n = shadowRhsF α₁ β₁ J₁ x n := by
  have h5 : IsUnit (fiveProd x n) := isUnit_fiveProd_of_window hu
  rw [dualJ1_def, ← shadowOpL_apply, shadowRhsF_apply]
  constructor
  · intro h
    have hm := congrArg (· * fiveProd x n) h
    rw [mul_assoc, Ring.inverse_mul_cancel _ h5, mul_one] at hm
    linear_combination -hm
  · intro h
    apply h5.mul_right_cancel
    rw [mul_assoc, Ring.inverse_mul_cancel _ h5, mul_one]
    linear_combination -h

/-- Even-index coefficient identity `C_n^{(0)} + C_n^{(2)} + C_n^{(4)} = 0` (`S5shadows.tex:701`).
-/
theorem dualJ1CoeffC_even_sum (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 0 + dualJ1CoeffC α₀ β₀ x n 2 + dualJ1CoeffC α₀ β₀ x n 4 = 0 := by
  rw [dualJ1CoeffC_zero, dualJ1CoeffC_two, dualJ1CoeffC_four]
  ring

/-- Odd-index coefficient identity `C_n^{(1)} + C_n^{(3)} = 0` (`S5shadows.tex:700`). -/
theorem dualJ1CoeffC_odd_sum (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 1 + dualJ1CoeffC α₀ β₀ x n 3 = 0 := by
  rw [dualJ1CoeffC_one, dualJ1CoeffC_three]
  ring

/-- Total coefficient sum `\sum_{j=0}^4 C_n^{(j)} = 0` (`S5shadows.tex:708`). -/
theorem dualJ1CoeffC_sum (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j = 0 := by
  rw [Fin.sum_univ_five]
  linear_combination dualJ1CoeffC_even_sum α₀ β₀ x n + dualJ1CoeffC_odd_sum α₀ β₀ x n

/-- First relation in `\label{CnRelations}`: `C_n^{(2)} = -2 C_n^{(0)} - C_n^{(1)}`. -/
theorem dualJ1CoeffC_two_eq (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 2 = -2 * dualJ1CoeffC α₀ β₀ x n 0 - dualJ1CoeffC α₀ β₀ x n 1 := by
  rw [dualJ1CoeffC_zero, dualJ1CoeffC_one, dualJ1CoeffC_two]
  ring

/-- Second relation in `\label{CnRelations}`: `C_n^{(3)} = -C_n^{(1)}`. -/
theorem dualJ1CoeffC_three_eq (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 3 = -dualJ1CoeffC α₀ β₀ x n 1 := by
  linear_combination dualJ1CoeffC_odd_sum α₀ β₀ x n

/-- Third relation in `\label{CnRelations}`: `C_n^{(4)} = C_n^{(0)} + C_n^{(1)}`. -/
theorem dualJ1CoeffC_four_eq (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    dualJ1CoeffC α₀ β₀ x n 4 = dualJ1CoeffC α₀ β₀ x n 0 + dualJ1CoeffC α₀ β₀ x n 1 := by
  rw [dualJ1CoeffC_zero, dualJ1CoeffC_one, dualJ1CoeffC_four]
  ring

/-- First-moment coefficient identity `\sum_{j=0}^4 C_n^{(j)} (n + j) = 0` (`S5shadows.tex:710`). -/
theorem dualJ1CoeffC_weighted_sum (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * ((n : R) + j) = 0 := by
  rw [Fin.sum_univ_five]
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [dualJ1CoeffC_two_eq, dualJ1CoeffC_three_eq, dualJ1CoeffC_four_eq]
  ring

/-- Coefficient `\tilde{C}_n^{(0)}` of the factored operator `\tilde{L}_n` (`S5shadows.tex:734`). -/
noncomputable def tildeCoeff0 (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₀ * (x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
    β₀ * (x (n + 2) ^ 2 * Ring.inverse (x n * x (n + 4))) -
    x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2))

theorem tildeCoeff0_def (α₀ β₀ : R) (x : ℤ → R) :
    tildeCoeff0 α₀ β₀ x = fun n ↦
      α₀ * (x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
        β₀ * (x (n + 2) ^ 2 * Ring.inverse (x n * x (n + 4))) -
        x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) := by
  rfl

@[simp, grind =]
theorem tildeCoeff0_apply (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    tildeCoeff0 α₀ β₀ x n =
      α₀ * (x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
        β₀ * (x (n + 2) ^ 2 * Ring.inverse (x n * x (n + 4))) -
        x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) := by
  rfl

/-- Coefficient `\tilde{C}_n^{(1)}` of the factored operator `\tilde{L}_n` (`S5shadows.tex:735`). -/
noncomputable def tildeCoeff1 (α₀ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₀ * (x (n + 2) * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 4)) -
      x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
    x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) -
    x (n + 1) * x (n + 4) * Ring.inverse (x (n + 2) * x (n + 3))

theorem tildeCoeff1_def (α₀ : R) (x : ℤ → R) :
    tildeCoeff1 α₀ x = fun n ↦
      α₀ * (x (n + 2) * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 4)) -
          x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
        x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) -
        x (n + 1) * x (n + 4) * Ring.inverse (x (n + 2) * x (n + 3)) := by
  rfl

@[simp, grind =]
theorem tildeCoeff1_apply (α₀ : R) (x : ℤ → R) (n : ℤ) :
    tildeCoeff1 α₀ x n =
      α₀ * (x (n + 2) * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 4)) -
          x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
        x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) -
        x (n + 1) * x (n + 4) * Ring.inverse (x (n + 2) * x (n + 3)) := by
  rfl

/-- Factored fourth-order difference operator
`\tilde{L}_n(Y_n) = [\tilde{C}_n^{(0)}(\mathcal{S} + 1) + \tilde{C}_n^{(1)} \mathcal{S}]
(\mathcal{S} + 1)(\mathcal{S} - 1)^2 Y_n` (`S5shadows.tex:730`). -/
noncomputable def shadowOpLTilde (α₀ β₀ : R) (x Y : ℤ → R) (n : ℤ) : R :=
  let d2 := fun m : ℤ ↦ Y (m + 2) - 2 * Y (m + 1) + Y m
  let d3 := fun m : ℤ ↦ d2 (m + 1) + d2 m
  tildeCoeff0 α₀ β₀ x n * (d3 (n + 1) + d3 n) + tildeCoeff1 α₀ x n * d3 (n + 1)

theorem shadowOpLTilde_def (α₀ β₀ : R) (x Y : ℤ → R) :
    shadowOpLTilde α₀ β₀ x Y = fun n ↦
      let d2 := fun m : ℤ ↦ Y (m + 2) - 2 * Y (m + 1) + Y m
      let d3 := fun m : ℤ ↦ d2 (m + 1) + d2 m
      tildeCoeff0 α₀ β₀ x n * (d3 (n + 1) + d3 n) + tildeCoeff1 α₀ x n * d3 (n + 1) := by
  rfl

@[simp, grind =]
theorem shadowOpLTilde_apply (α₀ β₀ : R) (x Y : ℤ → R) (n : ℤ) :
    shadowOpLTilde α₀ β₀ x Y n =
      tildeCoeff0 α₀ β₀ x n *
        (((Y (n + 1 + 1 + 2) - 2 * Y (n + 1 + 1 + 1) + Y (n + 1 + 1)) +
            (Y (n + 1 + 2) - 2 * Y (n + 1 + 1) + Y (n + 1))) +
          ((Y (n + 1 + 2) - 2 * Y (n + 1 + 1) + Y (n + 1)) +
            (Y (n + 2) - 2 * Y (n + 1) + Y n))) +
      tildeCoeff1 α₀ x n *
        ((Y (n + 1 + 1 + 2) - 2 * Y (n + 1 + 1 + 1) + Y (n + 1 + 1)) +
          (Y (n + 1 + 2) - 2 * Y (n + 1 + 1) + Y (n + 1))) := by
  rfl

private lemma fiveProd_mul_tildeCoeff0 {α₀ β₀ : R} {x : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    fiveProd x n * tildeCoeff0 α₀ β₀ x n = dualJ1CoeffC α₀ β₀ x n 0 := by
  have hi03 : Ring.inverse (x n * x (n + 3)) * (x n * x (n + 3)) = 1 :=
    Ring.inverse_mul_cancel _ (by simpa using (hu 0).mul (hu 3))
  have hi04 : Ring.inverse (x n * x (n + 4)) * (x n * x (n + 4)) = 1 :=
    Ring.inverse_mul_cancel _ (by simpa using (hu 0).mul (hu 4))
  have hi12 : Ring.inverse (x (n + 1) * x (n + 2)) * (x (n + 1) * x (n + 2)) = 1 :=
    Ring.inverse_mul_cancel _ (by simpa using (hu 1).mul (hu 2))
  rw [fiveProd_def, tildeCoeff0_apply, dualJ1CoeffC_zero]
  calc x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) *
        (α₀ * (x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
          β₀ * (x (n + 2) ^ 2 * Ring.inverse (x n * x (n + 4))) -
          x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)))
      = α₀ * x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) *
          (Ring.inverse (x n * x (n + 3)) * (x n * x (n + 3))) +
        β₀ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) *
          (Ring.inverse (x n * x (n + 4)) * (x n * x (n + 4))) -
        x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) *
          (Ring.inverse (x (n + 1) * x (n + 2)) * (x (n + 1) * x (n + 2))) := by ring
    _ = _ := by rw [hi03, hi04, hi12]; ring

private lemma fiveProd_mul_tildeCoeff1 {α₀ : R} {x : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    fiveProd x n * tildeCoeff1 α₀ x n = dualJ1CoeffC α₀ 0 x n 1 := by
  have hi14 : Ring.inverse (x (n + 1) * x (n + 4)) * (x (n + 1) * x (n + 4)) = 1 :=
    Ring.inverse_mul_cancel _ (by simpa using (hu 1).mul (hu 4))
  have hi03 : Ring.inverse (x n * x (n + 3)) * (x n * x (n + 3)) = 1 :=
    Ring.inverse_mul_cancel _ (by simpa using (hu 0).mul (hu 3))
  have hi12 : Ring.inverse (x (n + 1) * x (n + 2)) * (x (n + 1) * x (n + 2)) = 1 :=
    Ring.inverse_mul_cancel _ (by simpa using (hu 1).mul (hu 2))
  have hi23 : Ring.inverse (x (n + 2) * x (n + 3)) * (x (n + 2) * x (n + 3)) = 1 :=
    Ring.inverse_mul_cancel _ (by simpa using (hu 2).mul (hu 3))
  rw [fiveProd_def, tildeCoeff1_apply, dualJ1CoeffC_one]
  calc x n * x (n + 1) * x (n + 2) * x (n + 3) * x (n + 4) *
        (α₀ * (x (n + 2) * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 4)) -
            x (n + 1) * x (n + 2) * Ring.inverse (x n * x (n + 3))) +
          x n * x (n + 3) * Ring.inverse (x (n + 1) * x (n + 2)) -
          x (n + 1) * x (n + 4) * Ring.inverse (x (n + 2) * x (n + 3)))
      = α₀ * (x n * x (n + 2) ^ 2 * x (n + 3) ^ 2 *
            (Ring.inverse (x (n + 1) * x (n + 4)) * (x (n + 1) * x (n + 4))) -
          x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) *
            (Ring.inverse (x n * x (n + 3)) * (x n * x (n + 3)))) +
        x n ^ 2 * x (n + 3) ^ 2 * x (n + 4) *
          (Ring.inverse (x (n + 1) * x (n + 2)) * (x (n + 1) * x (n + 2))) -
        x n * x (n + 1) ^ 2 * x (n + 4) ^ 2 *
          (Ring.inverse (x (n + 2) * x (n + 3)) * (x (n + 2) * x (n + 3))) := by ring
    _ = _ := by rw [hi14, hi03, hi12, hi23]; ring

/-- Operator factorization `L_n(x_n Y_n) = x_n x_{n+1} x_{n+2} x_{n+3} x_{n+4} \tilde{L}_n(Y_n)`
(`S5shadows.tex:725`). -/
theorem shadowOpL_mul_eq_fiveProd_mul_shadowOpLTilde (α₀ β₀ : R) {x : ℤ → R} (Y : ℤ → R) {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    shadowOpL α₀ β₀ x (fun m ↦ x m * Y m) n =
      fiveProd x n * shadowOpLTilde α₀ β₀ x Y n := by
  have hcancel :
      ∀ j : Fin 5, Ring.inverse (x (n + j)) * (x (n + j) * Y (n + j)) = Y (n + j) :=
    fun j ↦ by rw [← mul_assoc, Ring.inverse_mul_cancel _ (hu j), one_mul]
  have hc1_indep : dualJ1CoeffC α₀ 0 x n 1 = dualJ1CoeffC α₀ β₀ x n 1 := by
    rw [dualJ1CoeffC_one, dualJ1CoeffC_one]
  rw [shadowOpL_apply, Finset.sum_congr rfl (fun j _ ↦ by
      rw [mul_assoc, hcancel j]),
    Fin.sum_univ_five]
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero]
  rw [dualJ1CoeffC_two_eq, dualJ1CoeffC_three_eq, dualJ1CoeffC_four_eq, shadowOpLTilde_apply,
    show n + 1 + 1 + 2 = n + 4 by ring, show n + 1 + 1 + 1 = n + 3 by ring,
    show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring]
  calc dualJ1CoeffC α₀ β₀ x n 0 * Y n + dualJ1CoeffC α₀ β₀ x n 1 * Y (n + 1) +
        (-2 * dualJ1CoeffC α₀ β₀ x n 0 - dualJ1CoeffC α₀ β₀ x n 1) * Y (n + 2) +
        -dualJ1CoeffC α₀ β₀ x n 1 * Y (n + 3) +
        (dualJ1CoeffC α₀ β₀ x n 0 + dualJ1CoeffC α₀ β₀ x n 1) * Y (n + 4)
      = (fiveProd x n * tildeCoeff0 α₀ β₀ x n) * (Y (n + 4) - 2 * Y (n + 2) + Y n) +
        (fiveProd x n * tildeCoeff1 α₀ x n) *
          (Y (n + 4) - Y (n + 3) - Y (n + 2) + Y (n + 1)) := by
        rw [fiveProd_mul_tildeCoeff0 hu, fiveProd_mul_tildeCoeff1 hu, hc1_indep]; ring
    _ = _ := by ring

/-- Constant sequence `Y_m = c` lies in `\ker \tilde{L}_n` (`S5shadows.tex:738`). -/
theorem shadowOpLTilde_const (α₀ β₀ : R) (x : ℤ → R) (c : R) (n : ℤ) :
    shadowOpLTilde α₀ β₀ x (fun _ ↦ c) n = 0 := by
  rw [shadowOpLTilde_apply]
  ring

/-- Linear sequence `Y_m = m` lies in `\ker \tilde{L}_n` (`S5shadows.tex:738`). -/
theorem shadowOpLTilde_linear (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    shadowOpLTilde α₀ β₀ x (fun m ↦ (m : R)) n = 0 := by
  rw [shadowOpLTilde_apply]
  push_cast
  ring

private lemma mod_two_window_even (n : ℤ) (h : n % 2 = 0) :
    (n + 1) % 2 ≠ 0 ∧ (n + 2) % 2 = 0 ∧ (n + 3) % 2 ≠ 0 ∧ (n + 4) % 2 = 0 := by
  omega

private lemma mod_two_window_odd (n : ℤ) (h : n % 2 ≠ 0) :
    (n + 1) % 2 = 0 ∧ (n + 2) % 2 ≠ 0 ∧ (n + 3) % 2 = 0 ∧ (n + 4) % 2 ≠ 0 := by
  omega

/-- Alternating sequence `Y_m = (-1)^m` (written parity-wise over any `CommRing R`) lies in
`\ker \tilde{L}_n` (`S5shadows.tex:738`). -/
theorem shadowOpLTilde_alt (α₀ β₀ : R) (x : ℤ → R) (n : ℤ) :
    shadowOpLTilde α₀ β₀ x (fun m ↦ if m % 2 = 0 then (1 : R) else -1) n = 0 := by
  rw [shadowOpLTilde_apply,
    show n + 1 + 1 + 2 = n + 4 by ring, show n + 1 + 1 + 1 = n + 3 by ring,
    show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring]
  by_cases h : n % 2 = 0
  · obtain ⟨h1, h2, h3, h4⟩ := mod_two_window_even n h
    simp only [h, h1, h2, h3, h4, ite_true, ite_false]
    ring
  · obtain ⟨h1, h2, h3, h4⟩ := mod_two_window_odd n h
    simp only [h, h1, h2, h3, h4, ite_true, ite_false]
    ring

/-- `shadowY1 x` lies in `\ker L_n` (`S5shadows.tex:698–703`). -/
theorem shadowOpL_shadowY1 (α₀ β₀ : R) {x : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    shadowOpL α₀ β₀ x (shadowY1 x) n = 0 := by
  have hterm : ∀ j : Fin 5,
      dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * shadowY1 x (n + j) =
        if (n + j) % 2 = 0 then dualJ1CoeffC α₀ β₀ x n j else 0 := fun j ↦ by
    rw [shadowY1_apply]
    split_ifs
    · rw [mul_assoc, Ring.inverse_mul_cancel _ (hu j), mul_one]
    · ring
  rw [shadowOpL_apply, Finset.sum_congr rfl (fun j _ ↦ hterm j), Fin.sum_univ_five]
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero]
  by_cases h : n % 2 = 0
  · obtain ⟨h1, h2, h3, h4⟩ := mod_two_window_even n h
    simp only [h, h1, h2, h3, h4, ite_true, ite_false]
    linear_combination dualJ1CoeffC_even_sum α₀ β₀ x n
  · obtain ⟨h1, h2, h3, h4⟩ := mod_two_window_odd n h
    simp only [h, h1, h2, h3, h4, ite_true, ite_false]
    linear_combination dualJ1CoeffC_odd_sum α₀ β₀ x n

/-- `shadowY2 x` lies in `\ker L_n` (`S5shadows.tex:704`). -/
theorem shadowOpL_shadowY2 (α₀ β₀ : R) {x : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    shadowOpL α₀ β₀ x (shadowY2 x) n = 0 := by
  have hterm : ∀ j : Fin 5,
      dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * shadowY2 x (n + j) =
        if (n + j) % 2 = 0 then 0 else dualJ1CoeffC α₀ β₀ x n j := fun j ↦ by
    rw [shadowY2_apply]
    split_ifs
    · ring
    · rw [mul_assoc, Ring.inverse_mul_cancel _ (hu j), mul_one]
  rw [shadowOpL_apply, Finset.sum_congr rfl (fun j _ ↦ hterm j), Fin.sum_univ_five]
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero]
  by_cases h : n % 2 = 0
  · obtain ⟨h1, h2, h3, h4⟩ := mod_two_window_even n h
    simp only [h, h1, h2, h3, h4, ite_true, ite_false]
    linear_combination dualJ1CoeffC_odd_sum α₀ β₀ x n
  · obtain ⟨h1, h2, h3, h4⟩ := mod_two_window_odd n h
    simp only [h, h1, h2, h3, h4, ite_true, ite_false]
    linear_combination dualJ1CoeffC_even_sum α₀ β₀ x n

/-- `x` itself lies in `\ker L_n` (`S5shadows.tex:707`). -/
theorem shadowOpL_self (α₀ β₀ : R) {x : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    shadowOpL α₀ β₀ x x n = 0 := by
  have hfac := shadowOpL_mul_eq_fiveProd_mul_shadowOpLTilde α₀ β₀ (x := x) (fun _ ↦ (1 : R)) hu
  have heq : (fun m ↦ x m * (1 : R)) = x := by ext m; exact mul_one (x m)
  rw [heq, shadowOpLTilde_const, mul_zero] at hfac
  exact hfac

/-- `shadowY3 x` lies in `\ker L_n` (`S5shadows.tex:709–712`). -/
theorem shadowOpL_shadowY3 (α₀ β₀ : R) {x : ℤ → R} {n : ℤ}
    (hu : ∀ j : Fin 5, IsUnit (x (n + j))) :
    shadowOpL α₀ β₀ x (shadowY3 x) n = 0 := by
  have heq : shadowY3 x = fun m ↦ x m * (m : R) := by ext m; rw [shadowY3_apply, mul_comm]
  rw [heq, shadowOpL_mul_eq_fiveProd_mul_shadowOpLTilde α₀ β₀ _ hu, shadowOpLTilde_linear, mul_zero]

/-- `shadowY4Bar x` lies in `\ker L_n` along any Somos-5 sequence of units. -/
theorem shadowOpL_shadowY4Bar {α₀ β₀ : R} {x : ℤ → R} (hx : IsSomos5 α₀ β₀ x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    shadowOpL α₀ β₀ x (shadowY4Bar x) n = 0 := by
  have h5 : IsUnit (fiveProd x n) := isUnit_fiveProd_of_window (fun j ↦ hu (n + j))
  apply h5.mul_right_cancel
  rw [zero_mul, shadowOpL_apply, Finset.sum_congr rfl (fun j _ ↦ by
      rw [shadowY4Bar_apply, mul_assoc, ← mul_assoc (Ring.inverse _),
        Ring.inverse_mul_cancel _ (hu (n + j)), one_mul]),
    Fin.sum_univ_five]
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero]
  set S0 := intPrefixSum (volterraSub x) n
  have hS1 : intPrefixSum (volterraSub x) (n + 1) = S0 + volterraSub x n :=
    intPrefixSum_add_one _ n
  have hS2 : intPrefixSum (volterraSub x) (n + 2) =
      S0 + volterraSub x n + volterraSub x (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 by ring, intPrefixSum_add_one, hS1]
  have hS3 : intPrefixSum (volterraSub x) (n + 3) =
      S0 + volterraSub x n + volterraSub x (n + 1) + volterraSub x (n + 2) := by
    rw [show n + 3 = (n + 2) + 1 by ring, intPrefixSum_add_one, hS2]
  have hS4 : intPrefixSum (volterraSub x) (n + 4) =
      S0 + volterraSub x n + volterraSub x (n + 1) + volterraSub x (n + 2) +
        volterraSub x (n + 3) := by
    rw [show n + 4 = (n + 3) + 1 by ring, intPrefixSum_add_one, hS3]
  have hw_diff_02 : (volterraSub x (n + 2) - volterraSub x n) * fiveProd x n =
      -dualJ1CoeffC α₀ β₀ x n 4 := by
    have hw2 : volterraSub x (n + 2) * (x (n + 3) * x (n + 2)) = x (n + 4) * x (n + 1) := by
      rw [volterraSub_apply, show n + 2 + 2 = n + 4 by ring, show n + 2 - 1 = n + 1 by ring,
        show n + 2 + 1 = n + 3 by ring, mul_assoc,
        Ring.inverse_mul_cancel _ ((hu (n + 3)).mul (hu (n + 2))), mul_one]
    have hw0 : volterraSub x n * (x (n + 1) * x n) = x (n + 2) * x (n - 1) := by
      rw [volterraSub_apply, mul_assoc, Ring.inverse_mul_cancel _ ((hu (n + 1)).mul (hu n)),
        mul_one]
    have e_m1 : x (n - 1) * x (n + 4) = α₀ * x n * x (n + 3) + β₀ * x (n + 1) * x (n + 2) := by
      simpa only [show n - 1 + 5 = n + 4 by ring, show n - 1 + 1 = n by ring,
        show n - 1 + 4 = n + 3 by ring, show n - 1 + 2 = n + 1 by ring,
        show n - 1 + 3 = n + 2 by ring] using isSomos5_iff.mp hx (n - 1)
    rw [fiveProd_def, dualJ1CoeffC_four]
    linear_combination x n * x (n + 1) * x (n + 4) * hw2 -
      x (n + 2) * x (n + 3) * x (n + 4) * hw0 - x (n + 2) ^ 2 * x (n + 3) * e_m1
  have hw_diff_13 : (volterraSub x (n + 3) - volterraSub x (n + 1)) * fiveProd x n =
      dualJ1CoeffC α₀ β₀ x n 0 := by
    have hw3 : volterraSub x (n + 3) * (x (n + 4) * x (n + 3)) = x (n + 5) * x (n + 2) := by
      rw [volterraSub_apply, show n + 3 + 2 = n + 5 by ring, show n + 3 - 1 = n + 2 by ring,
        show n + 3 + 1 = n + 4 by ring, mul_assoc,
        Ring.inverse_mul_cancel _ ((hu (n + 4)).mul (hu (n + 3))), mul_one]
    have hw1 : volterraSub x (n + 1) * (x (n + 2) * x (n + 1)) = x (n + 3) * x n := by
      rw [volterraSub_apply, show n + 1 + 2 = n + 3 by ring, show n + 1 - 1 = n by ring,
        show n + 1 + 1 = n + 2 by ring, mul_assoc,
        Ring.inverse_mul_cancel _ ((hu (n + 2)).mul (hu (n + 1))), mul_one]
    have e_0 : x n * x (n + 5) = α₀ * x (n + 1) * x (n + 4) + β₀ * x (n + 2) * x (n + 3) :=
      isSomos5_iff.mp hx n
    rw [fiveProd_def, dualJ1CoeffC_zero]
    linear_combination x n * x (n + 1) * x (n + 2) * hw3 -
      x n * x (n + 3) * x (n + 4) * hw1 + x (n + 1) * x (n + 2) ^ 2 * e_0
  rw [hS1, hS2, hS3, hS4, dualJ1CoeffC_two_eq, dualJ1CoeffC_three_eq, dualJ1CoeffC_four_eq]
  rw [dualJ1CoeffC_four_eq] at hw_diff_02
  linear_combination
    dualJ1CoeffC α₀ β₀ x n 0 * hw_diff_02 +
      (dualJ1CoeffC α₀ β₀ x n 0 + dualJ1CoeffC α₀ β₀ x n 1) * hw_diff_13

/-- Along any Somos-5 sequence of units, `shadowY4Bar x` has vanishing odd invariant `J^{(1)} = 0`
(`S5shadows.tex:684–689`). -/
theorem dualJ1_shadowY4Bar {α₀ β₀ : R} {x : ℤ → R} (hx : IsSomos5 α₀ β₀ x)
    (hu : ∀ m : ℤ, IsUnit (x m)) (n : ℤ) :
    dualJ1 α₀ β₀ 0 0 x (shadowY4Bar x) n = 0 := by
  rw [dualJ1_eq_iff_shadowOpL (fun j ↦ hu (n + j)), shadowOpL_shadowY4Bar hx hu n,
    shadowRhsF_apply, dualJ1NumD_def]
  ring

end FourthOrderOperators

end Papers.arxiv_2409_00406

end
