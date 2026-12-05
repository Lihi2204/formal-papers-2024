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
public import Papers.arxiv_2409_00406.ShadowsOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Discrete Variation of Parameters for Odd Dual Somos-5 Sequences

Formalization under standard Lean axioms of Theorem 4.4 (discrete variation of parameters for
the fourth-order linear difference equation `L_n(y_n) = F_n` and equivalence with the fifth-order
odd dual Somos-5 recurrence over an arbitrary field `K`) from Section 4 of Harrow and Hone,
*Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `shadowCasoratian`, `shadowMinor3`, `vopCofactorVec`,
  `shadowCasoratian_mulVec_vopCofactorVec`: the `4 × 4` Casoratian matrix, `3 × 3` minors
  `d(a, b, c)`, and exact row-4 Laplace cofactor vector with alternating signs.
* `vopDelta`, `vopCoeff`, `vopSolution`, `shadowCasoratian_mulVec_vopDelta`,
  `vopSolution_shift_constraints`, `vopSolution_window_eq`: first-difference forcing vector
  `\delta_n`, summed coefficients `f_n^{(j)}`, variation-of-parameters ansatz `y_n`, and the shift
  constraints `\label{kconstr}`.
* `shadowOpL_vopSolution`, `dualJ1_vopSolution`, `dualJ1_add_one_of_isOddDualSomos5`,
  `dualJ1_eq_of_isOddDualSomos5`: inhomogeneous operator evaluation `L_n(y_n) = F_n`, constant
  invariant `J^{(1)} = J₁`, and conservation of `J^{(1)}` along every `IsOddDualSomos5` orbit.
* `isOddDualSomos5_vopSolution`, `existsUnique_vopSolution_of_isOddDualSomos5`,
  `isOddDualSomos5_iff_exists_vopSolution`: Theorem 4.4 sufficiency, completeness/uniqueness, and
  equivalence characterization.

## Source correspondence

* `S5shadows.tex` Theorem 4.4, `\label{kconstr}` (`S5shadows.tex:743–842`).

## Formalization Notes

* In `S5shadows.tex:795–807` (Theorem 4.4), the cofactor column omits the alternating Laplace
  signs `(-1)^{4+j}` along row 4 of the Casoratian determinant; `vopCofactorVec` includes the
  exact signs `![-d(1,2,3), d(0,2,3), -d(0,1,3), d(0,1,2)]`.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt
open scoped Matrix

/-! ### 4. Theorem 4.4: Discrete variation of parameters over an arbitrary field -/

section VariationOfParameters

/-- Four-by-four Casoratian matrix `(y_{n+1+r}^{(c)})_{r, c \in \mathrm{Fin}\,4}` of four
sequences (`S5shadows.tex:796–800`). -/
def shadowCasoratian {K : Type*} (ys : Fin 4 → ℤ → K) (n : ℤ) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun r c ↦ ys c (n + 1 + (r : ℤ))

theorem shadowCasoratian_def {K : Type*} (ys : Fin 4 → ℤ → K) (n : ℤ) :
    shadowCasoratian ys n = Matrix.of fun (r c : Fin 4) ↦ ys c (n + 1 + (r : ℤ)) := by
  rfl

@[simp, grind =]
theorem shadowCasoratian_apply {K : Type*} (ys : Fin 4 → ℤ → K) (n : ℤ) (r c : Fin 4) :
    shadowCasoratian ys n r c = ys c (n + 1 + (r : ℤ)) := by
  rfl

variable {K : Type*} [Field K]

/-- Three-by-three Casoratian subdeterminant `d(a, b, c)` at rows `n + 1, n + 2, n + 3`
(`S5shadows.tex:810–814`). -/
def shadowMinor3 (ys : Fin 4 → ℤ → K) (n : ℤ) (a b c : Fin 4) : K :=
  (Matrix.of fun (r c' : Fin 3) ↦ ys (![a, b, c] c') (n + 1 + (r : ℤ))).det

theorem shadowMinor3_def (ys : Fin 4 → ℤ → K) (n : ℤ) (a b c : Fin 4) :
    shadowMinor3 ys n a b c =
      (Matrix.of fun (r c' : Fin 3) ↦ ys (![a, b, c] c') (n + 1 + (r : ℤ))).det := by
  rfl

/-- Row-4 Cramer cofactor vector `![-d(1,2,3), d(0,2,3), -d(0,1,3), d(0,1,2)]` with the exact
alternating Laplace signs `(-1)^{4+j}` (`S5shadows.tex:801–806` repaired). -/
def vopCofactorVec (ys : Fin 4 → ℤ → K) (n : ℤ) : Fin 4 → K :=
  ![-shadowMinor3 ys n 1 2 3, shadowMinor3 ys n 0 2 3,
    -shadowMinor3 ys n 0 1 3, shadowMinor3 ys n 0 1 2]

theorem vopCofactorVec_def (ys : Fin 4 → ℤ → K) (n : ℤ) :
    vopCofactorVec ys n =
      ![-shadowMinor3 ys n 1 2 3, shadowMinor3 ys n 0 2 3,
        -shadowMinor3 ys n 0 1 3, shadowMinor3 ys n 0 1 2] := by
  rfl

@[simp]
theorem vopCofactorVec_zero (ys : Fin 4 → ℤ → K) (n : ℤ) :
    vopCofactorVec ys n 0 = -shadowMinor3 ys n 1 2 3 := by rfl

@[simp]
theorem vopCofactorVec_one (ys : Fin 4 → ℤ → K) (n : ℤ) :
    vopCofactorVec ys n 1 = shadowMinor3 ys n 0 2 3 := by rfl

@[simp]
theorem vopCofactorVec_two (ys : Fin 4 → ℤ → K) (n : ℤ) :
    vopCofactorVec ys n 2 = -shadowMinor3 ys n 0 1 3 := by rfl

@[simp]
theorem vopCofactorVec_three (ys : Fin 4 → ℤ → K) (n : ℤ) :
    vopCofactorVec ys n 3 = shadowMinor3 ys n 0 1 2 := by rfl

/-- Exact Laplace cofactor identity
`shadowCasoratian ys n *ᵥ vopCofactorVec ys n = ![0, 0, 0, det]`. -/
theorem shadowCasoratian_mulVec_vopCofactorVec (ys : Fin 4 → ℤ → K) (n : ℤ) :
    shadowCasoratian ys n *ᵥ vopCofactorVec ys n =
      ![0, 0, 0, (shadowCasoratian ys n).det] := by
  ext r
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, vopCofactorVec_zero, vopCofactorVec_one,
    vopCofactorVec_two, vopCofactorVec_three, shadowMinor3_def, shadowMinor3_def, shadowMinor3_def,
    shadowMinor3_def, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three]
  fin_cases r
  · simp [shadowCasoratian_apply]; ring
  · simp [shadowCasoratian_apply]; ring
  · simp [shadowCasoratian_apply]; ring
  · change shadowCasoratian ys n 3 0 * _ + shadowCasoratian ys n 3 1 * _ +
        shadowCasoratian ys n 3 2 * _ + shadowCasoratian ys n 3 3 * _ = (shadowCasoratian ys n).det
    rw [Matrix.det_succ_row (shadowCasoratian ys n) 3, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove, shadowCasoratian_apply]
    ring

/-- First-difference vector `\delta_n = f_{n+1} - f_n` in Theorem 4.4 (`S5shadows.tex:789–807`). -/
noncomputable def vopDelta (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K) (n : ℤ) :
    Fin 4 → K :=
  ((x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4) /
    (shadowCasoratian ys n).det) • vopCofactorVec ys n

theorem vopDelta_def (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K) (n : ℤ) :
    vopDelta α₀ β₀ α₁ β₁ J₁ x ys n =
      ((x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4) /
        (shadowCasoratian ys n).det) • vopCofactorVec ys n := by
  rfl

@[simp, grind =]
theorem vopDelta_apply (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K) (n : ℤ)
    (j : Fin 4) :
    vopDelta α₀ β₀ α₁ β₁ J₁ x ys n j =
      ((x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4) /
        (shadowCasoratian ys n).det) * vopCofactorVec ys n j := by
  rfl

/-- Variation-of-parameters coefficient sequence `f_n^{(j)} = f_0^{(j)} + \sum_{k=0}^{n-1}
\delta_k^{(j)}` (`S5shadows.tex:784`). -/
noncomputable def vopCoeff (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) (n : ℤ) (j : Fin 4) : K :=
  f₀ j + intPrefixSum (fun k ↦ vopDelta α₀ β₀ α₁ β₁ J₁ x ys k j) n

theorem vopCoeff_def (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K) (f₀ : Fin 4 → K) :
    vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ =
      fun n j ↦ f₀ j + intPrefixSum (fun k ↦ vopDelta α₀ β₀ α₁ β₁ J₁ x ys k j) n := by
  rfl

@[simp, grind =]
theorem vopCoeff_apply (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) (n : ℤ) (j : Fin 4) :
    vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j =
      f₀ j + intPrefixSum (fun k ↦ vopDelta α₀ β₀ α₁ β₁ J₁ x ys k j) n := by
  rfl

/-- At `n = 0`, the variation-of-parameters coefficient equals `f₀ j`. -/
theorem vopCoeff_zero (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) (j : Fin 4) :
    vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ 0 j = f₀ j := by
  simp [vopCoeff_apply]

/-- First-difference identity `f_{n+1}^{(j)} - f_n^{(j)} = \delta_n^{(j)}` for `vopCoeff`. -/
theorem vopCoeff_sub (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) (n : ℤ) (j : Fin 4) :
    vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 1) j - vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j =
      vopDelta α₀ β₀ α₁ β₁ J₁ x ys n j := by
  rw [vopCoeff_apply, vopCoeff_apply, intPrefixSum_add_one]
  ring

/-- General variation-of-parameters solution `y_n = \sum_{j=0}^3 f_n^{(j)} y_n^{(j)}`
(`S5shadows.tex:780`). -/
noncomputable def vopSolution (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) (n : ℤ) : K :=
  ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j n

theorem vopSolution_def (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K) (f₀ : Fin 4 → K) :
    vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ =
      fun n ↦ ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j n := by
  rfl

@[simp, grind =]
theorem vopSolution_apply (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) (n : ℤ) :
    vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ n =
      ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j n := by
  rfl

/-- Linear system proof of Theorem 4.4 (`S5shadows.tex:820–838`): `shadowCasoratian ys n *ᵥ
vopDelta ... n = ![0, 0, 0, x_{n+4} F_n / C_n^{(4)}]`. -/
theorem shadowCasoratian_mulVec_vopDelta (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    {n : ℤ} (hdet : (shadowCasoratian ys n).det ≠ 0) :
    shadowCasoratian ys n *ᵥ vopDelta α₀ β₀ α₁ β₁ J₁ x ys n =
      ![0, 0, 0, x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4] := by
  rw [vopDelta_def, Matrix.mulVec_smul, shadowCasoratian_mulVec_vopCofactorVec]
  ext r
  fin_cases r <;> simp [div_mul_cancel₀ _ hdet]

/-- Homogeneous shift constraints `\sum_j (f_{n+1}^{(j)} - f_n^{(j)}) y_{n+1+r}^{(j)} = 0` for
`r = 0, 1, 2` (`k = 1, 2, 3`). -/
theorem vopSolution_shift_constraints (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) {n : ℤ} (hdet : (shadowCasoratian ys n).det ≠ 0) (r : Fin 3) :
    ∑ j : Fin 4,
      (vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 1) j - vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j) *
        ys j (n + 1 + (r : ℤ)) = 0 := by
  have hm := congrFun
    (shadowCasoratian_mulVec_vopDelta α₀ β₀ α₁ β₁ J₁ x ys hdet) ⟨r.1, by omega⟩
  rw [Matrix.mulVec, dotProduct] at hm
  have hsum : (∑ j : Fin 4,
        (vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 1) j - vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j) *
          ys j (n + 1 + (r : ℤ))) =
      ∑ j : Fin 4, shadowCasoratian ys n ⟨r.1, by omega⟩ j *
        vopDelta α₀ β₀ α₁ β₁ J₁ x ys n j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [vopCoeff_sub, shadowCasoratian_apply, mul_comm]
  rw [hsum, hm]
  fin_cases r <;> rfl

/-- Window evaluation `y_{n+k} = \sum_j f_n^{(j)} y_{n+k}^{(j)}` for `k = 0, 1, 2, 3`
(`S5shadows.tex:761`). -/
theorem vopSolution_window_eq (α₀ β₀ α₁ β₁ J₁ : K) (x : ℤ → K) (ys : Fin 4 → ℤ → K)
    (f₀ : Fin 4 → K) {n : ℤ} (hdet : ∀ m : ℤ, (shadowCasoratian ys m).det ≠ 0) (k : Fin 4) :
    vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + (k : ℤ)) =
      ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + (k : ℤ)) := by
  rw [vopSolution_apply]
  have hstep : ∀ (m : ℤ) (r : Fin 3),
      (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (m + 1) j * ys j (m + 1 + (r : ℤ))) =
        ∑ j : Fin 4,
          vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ m j * ys j (m + 1 + (r : ℤ)) := fun m r ↦ by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [sub_mul] using vopSolution_shift_constraints α₀ β₀ α₁ β₁ J₁ x ys f₀ (hdet m) r
  have h0 : ∀ m : ℤ,
      (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (m + 1) j * ys j (m + 1)) =
        ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ m j * ys j (m + 1) := fun m ↦ by
    simpa only [Fin.val_zero, Nat.cast_zero, add_zero] using hstep m 0
  have h1 : ∀ m : ℤ,
      (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (m + 1) j * ys j (m + 2)) =
        ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ m j * ys j (m + 2) := fun m ↦ by
    simpa only [Fin.val_one, Nat.cast_one, add_assoc, one_add_one_eq_two] using hstep m 1
  have h2 : ∀ m : ℤ,
      (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (m + 1) j * ys j (m + 3)) =
        ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ m j * ys j (m + 3) := fun m ↦ by
    simpa only [Fin.val_two, Nat.cast_ofNat, add_assoc,
      show (1 : ℤ) + 2 = 3 by rfl] using hstep m 2
  fin_cases k
  · simp only [Nat.cast_zero, add_zero]
  · simp only [Nat.cast_one]; exact h0 n
  · simp only [Nat.cast_ofNat]
    calc ∑ j, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 2) j * ys j (n + 2)
        = ∑ j, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 1) j * ys j (n + 2) := by
            simpa only [show n + 1 + 1 = n + 2 by ring] using h0 (n + 1)
      _ = ∑ j, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 2) := h1 n
  · simp only [Nat.cast_ofNat]
    calc ∑ j, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 3) j * ys j (n + 3)
        = ∑ j, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 2) j * ys j (n + 3) := by
            simpa only [show n + 2 + 1 = n + 3 by ring] using h0 (n + 2)
      _ = ∑ j, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 1) j * ys j (n + 3) := by
            simpa only [show n + 1 + 1 = n + 2 by ring,
              show n + 1 + 2 = n + 3 by ring] using h1 (n + 1)
      _ = ∑ j, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 3) := h2 n

/-- Inhomogeneous fourth-order operator theorem (`S5shadows.tex:763–772`): when `ys 0..3` lie in
`\ker L_n`, `vopSolution` solves `L_n(y_n) = F_n`. -/
theorem shadowOpL_vopSolution (α₀ β₀ α₁ β₁ J₁ : K) {x : ℤ → K} {ys : Fin 4 → ℤ → K}
    (f₀ : Fin 4 → K) {n : ℤ}
    (hker : ∀ j : Fin 4, shadowOpL α₀ β₀ x (ys j) n = 0)
    (hdet : ∀ m : ℤ, (shadowCasoratian ys m).det ≠ 0)
    (hC4 : dualJ1CoeffC α₀ β₀ x n 4 ≠ 0) (hx4 : x (n + 4) ≠ 0) :
    shadowOpL α₀ β₀ x (vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀) n =
      shadowRhsF α₁ β₁ J₁ x n := by
  have hw0 : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ n =
      ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j n := by
    simpa only [Fin.val_zero, Nat.cast_zero, add_zero] using
      vopSolution_window_eq α₀ β₀ α₁ β₁ J₁ x ys f₀ hdet (n := n) 0
  have hw1 : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 1) =
      ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 1) := by
    simpa only [Fin.val_one, Nat.cast_one] using
      vopSolution_window_eq α₀ β₀ α₁ β₁ J₁ x ys f₀ hdet (n := n) 1
  have hw2 : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 2) =
      ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 2) := by
    simpa only [Fin.val_two, Nat.cast_ofNat] using
      vopSolution_window_eq α₀ β₀ α₁ β₁ J₁ x ys f₀ hdet (n := n) 2
  have hw3 : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 3) =
      ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 3) := by
    simpa only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_ofNat] using
      vopSolution_window_eq α₀ β₀ α₁ β₁ J₁ x ys f₀ hdet (n := n) 3
  have hw4 : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 4) =
      (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 4)) +
        x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4 := by
    have hshift : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 4) =
        ∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ (n + 1) j * ys j (n + 4) := by
      simpa only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_ofNat,
        show n + 1 + 3 = n + 4 by ring] using
        vopSolution_window_eq α₀ β₀ α₁ β₁ J₁ x ys f₀ hdet (n := n + 1) 3
    have hrow3 := congrFun (shadowCasoratian_mulVec_vopDelta α₀ β₀ α₁ β₁ J₁ x ys (hdet n)) 3
    rw [Matrix.mulVec, dotProduct] at hrow3
    have hdelta4 : (∑ j : Fin 4, vopDelta α₀ β₀ α₁ β₁ J₁ x ys n j * ys j (n + 4)) =
        x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4 := by
      have hval3 : (![0, 0, 0, x (n + 4) * shadowRhsF α₁ β₁ J₁ x n /
          dualJ1CoeffC α₀ β₀ x n 4] : Fin 4 → K) 3 =
          x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4 := rfl
      rw [hval3] at hrow3
      rw [← hrow3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shadowCasoratian_apply,
        show n + 1 + ((3 : Fin 4) : ℤ) = n + 4 by norm_num; ring, mul_comm]
    rw [hshift, ← hdelta4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination ys j (n + 4) * vopCoeff_sub α₀ β₀ α₁ β₁ J₁ x ys f₀ n j
  rw [shadowOpL_apply, Fin.sum_univ_five]
  simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero]
  rw [hw0, hw1, hw2, hw3, hw4]
  have hcomb :
      dualJ1CoeffC α₀ β₀ x n 0 * Ring.inverse (x n) *
          (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j n) +
        dualJ1CoeffC α₀ β₀ x n 1 * Ring.inverse (x (n + 1)) *
          (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 1)) +
        dualJ1CoeffC α₀ β₀ x n 2 * Ring.inverse (x (n + 2)) *
          (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 2)) +
        dualJ1CoeffC α₀ β₀ x n 3 * Ring.inverse (x (n + 3)) *
          (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 3)) +
        dualJ1CoeffC α₀ β₀ x n 4 * Ring.inverse (x (n + 4)) *
          ((∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * ys j (n + 4)) +
            x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4) =
      (∑ j : Fin 4, vopCoeff α₀ β₀ α₁ β₁ J₁ x ys f₀ n j * shadowOpL α₀ β₀ x (ys j) n) +
        dualJ1CoeffC α₀ β₀ x n 4 * Ring.inverse (x (n + 4)) *
          (x (n + 4) * shadowRhsF α₁ β₁ J₁ x n / dualJ1CoeffC α₀ β₀ x n 4) := by
    simp only [shadowOpL_apply, Fin.sum_univ_five, Fin.sum_univ_four,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      add_zero]
    ring
  rw [hcomb, Finset.sum_eq_zero (fun j _ ↦ by rw [hker j, mul_zero]), zero_add,
    Ring.inverse_eq_inv', inv_eq_one_div]
  field_simp [hC4, hx4]

/-- Consequently `vopSolution` has constant odd invariant `dualJ1 = J₁`. -/
theorem dualJ1_vopSolution (α₀ β₀ α₁ β₁ J₁ : K) {x : ℤ → K} {ys : Fin 4 → ℤ → K}
    (f₀ : Fin 4 → K) {n : ℤ}
    (hx_ne : ∀ j : Fin 5, x (n + j) ≠ 0)
    (hker : ∀ j : Fin 4, shadowOpL α₀ β₀ x (ys j) n = 0)
    (hdet : ∀ m : ℤ, (shadowCasoratian ys m).det ≠ 0)
    (hC4 : dualJ1CoeffC α₀ β₀ x n 4 ≠ 0) :
    dualJ1 α₀ β₀ α₁ β₁ x (vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀) n = J₁ := by
  rw [dualJ1_eq_iff_shadowOpL (fun j ↦ (hx_ne j).isUnit)]
  exact shadowOpL_vopSolution α₀ β₀ α₁ β₁ J₁ f₀ hker hdet hC4 (by simpa using hx_ne 4)

private lemma dualJ1CoeffC_zero_ne_zero_of_casoratian {α₀ β₀ : K} {x : ℤ → K}
    {ys : Fin 4 → ℤ → K} {n : ℤ}
    (hker : ∀ j : Fin 4, shadowOpL α₀ β₀ x (ys j) n = 0)
    (hdet : (shadowCasoratian ys n).det ≠ 0)
    (hC4 : dualJ1CoeffC α₀ β₀ x n 4 ≠ 0) (hx4 : x (n + 4) ≠ 0) :
    dualJ1CoeffC α₀ β₀ x n 0 ≠ 0 := by
  intro hC0
  let v : Fin 4 → K :=
    ![dualJ1CoeffC α₀ β₀ x n 1 * Ring.inverse (x (n + 1)),
      dualJ1CoeffC α₀ β₀ x n 2 * Ring.inverse (x (n + 2)),
      dualJ1CoeffC α₀ β₀ x n 3 * Ring.inverse (x (n + 3)),
      dualJ1CoeffC α₀ β₀ x n 4 * Ring.inverse (x (n + 4))]
  have hvM : v ᵥ* shadowCasoratian ys n = 0 := by
    ext c
    have hc := hker c
    rw [shadowOpL_apply, Fin.sum_univ_five] at hc
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      add_zero, hC0, zero_mul, zero_add] at hc
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    simp only [v, shadowCasoratian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, Pi.zero_apply,
      show n + 1 + (1 : ℤ) = n + 2 by ring, show n + 1 + (2 : ℤ) = n + 3 by ring,
      show n + 1 + (3 : ℤ) = n + 4 by ring]
    exact hc
  have hv3 : v 3 = 0 := congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hvM) 3
  have hv3' : dualJ1CoeffC α₀ β₀ x n 4 * (x (n + 4))⁻¹ = 0 := by
    simpa [v, Ring.inverse_eq_inv'] using hv3
  exact mul_ne_zero hC4 (inv_ne_zero hx4) hv3'

private lemma dualJ1_step_residual {α₀ β₀ α₁ β₁ : K} {x y : ℤ → K}
    (hx : IsSomos5 α₀ β₀ x) (hx_ne : ∀ m : ℤ, x m ≠ 0) (n : ℤ) :
    (dualJ1 α₀ β₀ α₁ β₁ x y (n + 1) - dualJ1 α₀ β₀ α₁ β₁ x y n) *
        (x n ^ 2 * fiveProd x (n + 1)) =
      dualJ1CoeffC α₀ β₀ x n 0 *
        ((x n * y (n + 5) + y n * x (n + 5) -
            α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
            β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3))) -
          (α₁ * x (n + 1) * x (n + 4) + β₁ * x (n + 2) * x (n + 3))) := by
  let X : ℤ → DualNumber K := fun m ↦ inl (x m) + inr (y m)
  let α : DualNumber K := inl α₀ + inr α₁
  let β : DualNumber K := inl β₀ + inr β₁
  have huX : ∀ m : ℤ, IsUnit (X m).fst := fun m ↦ by simpa [X] using (hx_ne m).isUnit
  have hJ0 := (somos5InvariantJ_dualNumber α β X n (fun j ↦ huX (n + j))).2
  have hJ1 := (somos5InvariantJ_dualNumber α β X (n + 1) (fun j ↦ huX (n + 1 + j))).2
  simp only [α, β, X, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
    zero_add] at hJ0 hJ1
  have hunit : ∀ m : ℤ, IsUnit (X m) := fun m ↦
    ⟨⟨X m, dualUnitInv (x m)⁻¹ (y m), mul_dualUnitInv (mul_inv_cancel₀ (hx_ne m)),
      by rw [mul_comm]; exact mul_dualUnitInv (mul_inv_cancel₀ (hx_ne m))⟩, rfl⟩
  have hu5 : ∀ k : ℤ, IsUnit (fiveProd X k) := fun k ↦ by
    rw [fiveProd_def]
    exact ((((hunit k).mul (hunit (k + 1))).mul (hunit (k + 2))).mul (hunit (k + 3))).mul
      (hunit (k + 4))
  have hpoly : (somos5InvariantJ α β X (n + 1) - somos5InvariantJ α β X n) *
        (X n * fiveProd X (n + 1)) =
      invariantJNum α β X (n + 1) * X n - invariantJNum α β X n * X (n + 5) := by
    have hf : X n * fiveProd X (n + 1) = fiveProd X n * X (n + 5) := by
      simp only [fiveProd_def, add_assoc]; norm_num; ring
    rw [sub_mul, somos5InvariantJ_def, mul_assoc (invariantJNum α β X (n + 1)),
      ← mul_assoc (Ring.inverse _), mul_comm (Ring.inverse _) (X n), mul_assoc (X n),
      Ring.inverse_mul_cancel _ (hu5 (n + 1)), mul_one, hf, somos5InvariantJ_def,
      mul_assoc (invariantJNum α β X n), ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ (hu5 n), one_mul]
  have hshift : invariantJNum α β X (n + 1) * X n - invariantJNum α β X n * X (n + 5) =
      (X (n + 1) * X (n + 2) ^ 2 * X (n + 5) - X n * X (n + 3) ^ 2 * X (n + 4)) *
        (X n * X (n + 5) - α * X (n + 1) * X (n + 4) - β * X (n + 2) * X (n + 3)) := by
    simp only [invariantJNum_def, add_assoc]; norm_num; ring
  have hdiff_fst : (somos5InvariantJ α β X (n + 1) - somos5InvariantJ α β X n).fst = 0 := by
    have hf0 := (somos5InvariantJ_dualNumber α β X n (fun j ↦ huX (n + j))).1
    have hf1 := (somos5InvariantJ_dualNumber α β X (n + 1) (fun j ↦ huX (n + 1 + j))).1
    have hinv := somos5InvariantJ_add_one (α := α₀) (β := β₀) (x := x) hx
      (fun m ↦ (hx_ne m).isUnit) n
    simp only [α, β, X, fst_add, fst_inl, fst_inr, add_zero, dualJ0_def] at hf0 hf1
    rw [TrivSqZeroExt.fst_sub, hf1, hf0, hinv, sub_self]
  have hres_fst : (X n * X (n + 5) - α * X (n + 1) * X (n + 4) -
      β * X (n + 2) * X (n + 3)).fst = 0 := by
    simp only [X, α, β, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    linear_combination isSomos5_iff.mp hx n
  have hsnd := congrArg TrivSqZeroExt.snd (hpoly.trans hshift)
  rw [DualNumber.snd_mul, hdiff_fst, zero_mul, zero_add, TrivSqZeroExt.snd_sub, hJ1, hJ0,
    DualNumber.snd_mul, hres_fst, mul_zero, add_zero] at hsnd
  have h5_fst : (X n * fiveProd X (n + 1)).fst = x n * fiveProd x (n + 1) := by
    simp [X, fiveProd_def]
  have hfac_fst : (X (n + 1) * X (n + 2) ^ 2 * X (n + 5) -
        X n * X (n + 3) ^ 2 * X (n + 4)).fst * x n = dualJ1CoeffC α₀ β₀ x n 0 := by
    simp only [X, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      dualJ1CoeffC_zero]
    linear_combination x (n + 1) * x (n + 2) ^ 2 * isSomos5_iff.mp hx n
  have hres_snd : (X n * X (n + 5) - α * X (n + 1) * X (n + 4) -
        β * X (n + 2) * X (n + 3)).snd =
      (x n * y (n + 5) + y n * x (n + 5) -
          α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
          β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3))) -
        (α₁ * x (n + 1) * x (n + 4) + β₁ * x (n + 2) * x (n + 3)) := by
    simp only [X, α, β, TrivSqZeroExt.snd_sub, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    ring
  rw [h5_fst, hres_snd] at hsnd
  calc (dualJ1 α₀ β₀ α₁ β₁ x y (n + 1) - dualJ1 α₀ β₀ α₁ β₁ x y n) *
          (x n ^ 2 * fiveProd x (n + 1))
      = (dualJ1 α₀ β₀ α₁ β₁ x y (n + 1) - dualJ1 α₀ β₀ α₁ β₁ x y n) *
          (x n * fiveProd x (n + 1)) * x n := by ring
    _ = (X (n + 1) * X (n + 2) ^ 2 * X (n + 5) - X n * X (n + 3) ^ 2 * X (n + 4)).fst * x n *
          ((x n * y (n + 5) + y n * x (n + 5) -
              α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
              β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3))) -
            (α₁ * x (n + 1) * x (n + 4) + β₁ * x (n + 2) * x (n + 3))) := by
        rw [hsnd]; ring
    _ = dualJ1CoeffC α₀ β₀ x n 0 *
          ((x n * y (n + 5) + y n * x (n + 5) -
              α₀ * (x (n + 1) * y (n + 4) + y (n + 1) * x (n + 4)) -
              β₀ * (x (n + 2) * y (n + 3) + y (n + 2) * x (n + 3))) -
            (α₁ * x (n + 1) * x (n + 4) + β₁ * x (n + 2) * x (n + 3))) := by
        rw [hfac_fst]

/-- Conservation of `dualJ1` along any solution of `IsOddDualSomos5` when `x` solves Somos-5
with nonzero entries (`S5shadows.tex:745`). -/
theorem dualJ1_add_one_of_isOddDualSomos5 {α₀ β₀ α₁ β₁ : K} {x y : ℤ → K}
    (hx : IsSomos5 α₀ β₀ x) (hx_ne : ∀ m : ℤ, x m ≠ 0)
    (hy : IsOddDualSomos5 α₀ β₀ α₁ β₁ x y) (n : ℤ) :
    dualJ1 α₀ β₀ α₁ β₁ x y (n + 1) = dualJ1 α₀ β₀ α₁ β₁ x y n := by
  have hres := dualJ1_step_residual (α₁ := α₁) (β₁ := β₁) hx hx_ne (y := y) n
  rw [isOddDualSomos5_iff.mp hy n, sub_self, mul_zero] at hres
  have h5 : x n ^ 2 * fiveProd x (n + 1) ≠ 0 := by
    rw [fiveProd_def]
    exact mul_ne_zero (pow_ne_zero 2 (hx_ne n)) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (hx_ne (n + 1)) (hx_ne (n + 1 + 1))) (hx_ne (n + 1 + 2)))
      (hx_ne (n + 1 + 3))) (hx_ne (n + 1 + 4)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hres).resolve_right h5)

/-- Global invariance of `dualJ1` along any solution of `IsOddDualSomos5` (`S5shadows.tex:745`).
-/
theorem dualJ1_eq_of_isOddDualSomos5 {α₀ β₀ α₁ β₁ : K} {x y : ℤ → K}
    (hx : IsSomos5 α₀ β₀ x) (hx_ne : ∀ m : ℤ, x m ≠ 0)
    (hy : IsOddDualSomos5 α₀ β₀ α₁ β₁ x y) (m n : ℤ) :
    dualJ1 α₀ β₀ α₁ β₁ x y m = dualJ1 α₀ β₀ α₁ β₁ x y n := by
  have h0 : ∀ k : ℤ, dualJ1 α₀ β₀ α₁ β₁ x y k = dualJ1 α₀ β₀ α₁ β₁ x y 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [dualJ1_add_one_of_isOddDualSomos5 hx hx_ne hy, ih]
    | pred k ih =>
      rw [← dualJ1_add_one_of_isOddDualSomos5 hx hx_ne hy (-(k : ℤ) - 1),
        show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih]
  rw [h0 m, h0 n]

/-- **Theorem 4.4 (Sufficiency)**: for any four kernel solutions `ys : Fin 4 → ℤ → K` with
nonvanishing Casoratian determinants and `C_n^{(4)} ≠ 0`, `vopSolution` solves the fifth-order
inhomogeneous odd dual Somos-5 recurrence `IsOddDualSomos5` (`S5shadows.tex:777–842`). -/
theorem isOddDualSomos5_vopSolution (α₀ β₀ α₁ β₁ J₁ : K) {x : ℤ → K} {ys : Fin 4 → ℤ → K}
    (f₀ : Fin 4 → K) (hx : IsSomos5 α₀ β₀ x) (hx_ne : ∀ m : ℤ, x m ≠ 0)
    (hker : ∀ j : Fin 4, ∀ m : ℤ, shadowOpL α₀ β₀ x (ys j) m = 0)
    (hdet : ∀ m : ℤ, (shadowCasoratian ys m).det ≠ 0)
    (hC4 : ∀ m : ℤ, dualJ1CoeffC α₀ β₀ x m 4 ≠ 0) :
    IsOddDualSomos5 α₀ β₀ α₁ β₁ x (vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀) := by
  rw [isOddDualSomos5_iff]
  intro n
  have hJ_n := dualJ1_vopSolution α₀ β₀ α₁ β₁ J₁ f₀ (fun j ↦ hx_ne (n + j)) (fun j ↦ hker j n)
    hdet (hC4 n)
  have hJ_n1 := dualJ1_vopSolution α₀ β₀ α₁ β₁ J₁ f₀ (fun j ↦ hx_ne (n + 1 + j))
    (fun j ↦ hker j (n + 1)) hdet (hC4 (n + 1))
  have hres := dualJ1_step_residual (α₁ := α₁) (β₁ := β₁) hx hx_ne
    (y := vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀) n
  rw [hJ_n, hJ_n1, sub_self, zero_mul] at hres
  have hC0 : dualJ1CoeffC α₀ β₀ x n 0 ≠ 0 :=
    dualJ1CoeffC_zero_ne_zero_of_casoratian (fun j ↦ hker j n)
      (hdet n) (hC4 n) (hx_ne (n + 4))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hres.symm).resolve_left hC0)

private lemma eq_of_isOddDualSomos5_init {α₀ β₀ α₁ β₁ : K} {x y₁ y₂ : ℤ → K}
    (hx_ne : ∀ m : ℤ, x m ≠ 0)
    (hy₁ : IsOddDualSomos5 α₀ β₀ α₁ β₁ x y₁) (hy₂ : IsOddDualSomos5 α₀ β₀ α₁ β₁ x y₂)
    (hinit : ∀ j : Fin 4, y₁ (1 + (j : ℤ)) = y₂ (1 + (j : ℤ))) :
    y₁ 0 = y₂ 0 → ∀ n : ℤ, y₁ n = y₂ n := by
  intro hy0
  have h04 : ∀ j : Fin 5, y₁ j = y₂ j := fun j ↦ by
    fin_cases j
    · exact hy0
    · simpa using hinit 0
    · simpa using hinit 1
    · simpa using hinit 2
    · simpa using hinit 3
  have hpos : ∀ m : ℕ, y₁ m = y₂ m := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm5 : m < 5
      · exact h04 ⟨m, hm5⟩
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 5 := ⟨m - 5, by omega⟩
        have e1 := isOddDualSomos5_iff.mp hy₁ k
        have e2 := isOddDualSomos5_iff.mp hy₂ k
        have hk0 : y₁ k = y₂ k := ih k (by omega)
        have hk1 : y₁ ((k : ℤ) + 1) = y₂ ((k : ℤ) + 1) := by
          simpa [Nat.cast_add] using ih (k + 1) (by omega)
        have hk2 : y₁ ((k : ℤ) + 2) = y₂ ((k : ℤ) + 2) := by
          simpa [Nat.cast_add] using ih (k + 2) (by omega)
        have hk3 : y₁ ((k : ℤ) + 3) = y₂ ((k : ℤ) + 3) := by
          simpa [Nat.cast_add] using ih (k + 3) (by omega)
        have hk4 : y₁ ((k : ℤ) + 4) = y₂ ((k : ℤ) + 4) := by
          simpa [Nat.cast_add] using ih (k + 4) (by omega)
        have hdiff : x k * y₁ ((k : ℤ) + 5) = x k * y₂ ((k : ℤ) + 5) := by
          rw [hk0, hk1, hk2, hk3, hk4] at e1
          linear_combination e1 - e2
        have h5 : y₁ ((k : ℤ) + 5) = y₂ ((k : ℤ) + 5) := mul_left_cancel₀ (hx_ne k) hdiff
        simpa [Nat.cast_add] using h5
  have hneg : ∀ m : ℕ, y₁ (-(m : ℤ)) = y₂ (-(m : ℤ)) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simpa using hy0
      | succ d =>
        have hk0 := isOddDualSomos5_iff.mp hy₁ (-((d + 1 : ℕ) : ℤ))
        have hk1 := isOddDualSomos5_iff.mp hy₂ (-((d + 1 : ℕ) : ℤ))
        have hidx : ∀ t : ℕ, 1 ≤ t → t ≤ 5 →
            y₁ (-((d + 1 : ℕ) : ℤ) + t) = y₂ (-((d + 1 : ℕ) : ℤ) + t) := fun t ht1 _ ↦ by
          by_cases hle : (d : ℤ) + 1 ≤ t
          · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = -((d + 1 : ℕ) : ℤ) + t :=
              ⟨(-((d + 1 : ℕ) : ℤ) + t).toNat, Int.toNat_of_nonneg (by omega)⟩
            rw [← hq]; exact hpos q
          · obtain ⟨q, hq⟩ : ∃ q : ℕ, -(q : ℤ) = -((d + 1 : ℕ) : ℤ) + t ∧ q ≤ d :=
              ⟨((d + 1 : ℕ) - t), by omega, by omega⟩
            rw [← hq.1]; exact ih q (by omega)
        have h1 := hidx 1 (by omega) (by omega)
        have h2 := hidx 2 (by omega) (by omega)
        have h3 := hidx 3 (by omega) (by omega)
        have h4 := hidx 4 (by omega) (by omega)
        have h5 := hidx 5 (by omega) (by omega)
        simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4 h5
        have hdiff : x (-((d + 1 : ℕ) : ℤ) + 5) * y₁ (-((d + 1 : ℕ) : ℤ)) =
            x (-((d + 1 : ℕ) : ℤ) + 5) * y₂ (-((d + 1 : ℕ) : ℤ)) := by
          rw [h1, h2, h3, h4, h5] at hk0
          linear_combination hk0 - hk1
        exact mul_left_cancel₀ (hx_ne (-((d + 1 : ℕ) : ℤ) + 5)) hdiff
  intro n
  by_cases hn : 0 ≤ n
  · rw [← Int.toNat_of_nonneg hn]; exact hpos n.toNat
  · have hnn : 0 ≤ -n := by omega
    have hn' := hneg (-n).toNat
    rwa [Int.toNat_of_nonneg hnn, neg_neg] at hn'

/-- **Theorem 4.4 (Completeness & Uniqueness)**: every solution `y` of `IsOddDualSomos5` agrees
with `vopSolution ... (dualJ1 ... x y 0) ... f₀` for a unique `f₀ : Fin 4 → K`
(`S5shadows.tex:777–842`). -/
theorem existsUnique_vopSolution_of_isOddDualSomos5 {α₀ β₀ α₁ β₁ : K} {x y : ℤ → K}
    {ys : Fin 4 → ℤ → K} (hx : IsSomos5 α₀ β₀ x) (hx_ne : ∀ m : ℤ, x m ≠ 0)
    (hy : IsOddDualSomos5 α₀ β₀ α₁ β₁ x y)
    (hker : ∀ j : Fin 4, ∀ m : ℤ, shadowOpL α₀ β₀ x (ys j) m = 0)
    (hdet : ∀ m : ℤ, (shadowCasoratian ys m).det ≠ 0)
    (hC4 : ∀ m : ℤ, dualJ1CoeffC α₀ β₀ x m 4 ≠ 0) :
    ∃! f₀ : Fin 4 → K,
      y = vopSolution α₀ β₀ α₁ β₁ (dualJ1 α₀ β₀ α₁ β₁ x y 0) x ys f₀ := by
  let J₁ := dualJ1 α₀ β₀ α₁ β₁ x y 0
  let M0 := shadowCasoratian ys 0
  let g0 : Fin 4 → K := fun j ↦ vopSolution α₀ β₀ α₁ β₁ J₁ x ys 0 (1 + (j : ℤ))
  let target : Fin 4 → K := fun j ↦ y (1 + (j : ℤ)) - g0 j
  let f₀ : Fin 4 → K := M0⁻¹ *ᵥ target
  have hf₀_mul : M0 *ᵥ f₀ = target := by
    dsimp [f₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M0 (hdet 0).isUnit, Matrix.one_mulVec]
  have hvop_split : ∀ (a : Fin 4 → K) (m : ℤ),
      vopSolution α₀ β₀ α₁ β₁ J₁ x ys a m =
        (∑ j : Fin 4, a j * ys j m) + vopSolution α₀ β₀ α₁ β₁ J₁ x ys 0 m := fun a m ↦ by
    rw [vopSolution_apply, vopSolution_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vopCoeff_apply, vopCoeff_apply, Pi.zero_apply, zero_add]
    ring
  have h14 : ∀ r : Fin 4,
      vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ (1 + (r : ℤ)) = y (1 + (r : ℤ)) := fun r ↦ by
    rw [hvop_split]
    have hrow := congrFun hf₀_mul r
    rw [Matrix.mulVec, dotProduct] at hrow
    have hsum : (∑ j : Fin 4, f₀ j * ys j (1 + (r : ℤ))) =
        ∑ j : Fin 4, M0 r j * f₀ j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show M0 r j = ys j (0 + 1 + (r : ℤ)) from shadowCasoratian_apply ys 0 r j,
          zero_add, mul_comm]
    rw [hsum, hrow]
    dsimp [target, g0]
    ring
  have hy_vop : IsOddDualSomos5 α₀ β₀ α₁ β₁ x (vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀) :=
    isOddDualSomos5_vopSolution α₀ β₀ α₁ β₁ J₁ f₀ hx hx_ne hker hdet hC4
  have hJ_vop : dualJ1 α₀ β₀ α₁ β₁ x (vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀) 0 = J₁ :=
    dualJ1_vopSolution α₀ β₀ α₁ β₁ J₁ f₀
      (fun j ↦ hx_ne (0 + j)) (fun j ↦ hker j 0) hdet (hC4 0)
  have hy0_eq : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ 0 = y 0 := by
    have hL1 := (dualJ1_eq_iff_shadowOpL (fun j ↦ (hx_ne (0 + j)).isUnit)).mp hJ_vop
    have hL2 := (dualJ1_eq_iff_shadowOpL (fun j ↦ (hx_ne (0 + j)).isUnit)).mp
      (rfl : dualJ1 α₀ β₀ α₁ β₁ x y 0 = J₁)
    have hdiffL := hL1.trans hL2.symm
    rw [shadowOpL_apply, shadowOpL_apply, Fin.sum_univ_five, Fin.sum_univ_five] at hdiffL
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add, add_zero] at hdiffL
    have h1' : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ 1 = y 1 := by simpa using h14 0
    have h2' : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ 2 = y 2 := by simpa using h14 1
    have h3' : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ 3 = y 3 := by simpa using h14 2
    have h4' : vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ 4 = y 4 := by simpa using h14 3
    rw [h1', h2', h3', h4'] at hdiffL
    have hC0 : dualJ1CoeffC α₀ β₀ x 0 0 ≠ 0 :=
      dualJ1CoeffC_zero_ne_zero_of_casoratian
        (fun j ↦ hker j 0) (hdet 0) (hC4 0) (hx_ne (0 + 4))
    have hterm : dualJ1CoeffC α₀ β₀ x 0 0 * Ring.inverse (x 0) *
        (vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ 0 - y 0) = 0 := by
      linear_combination hdiffL
    have hinv0 : Ring.inverse (x 0) ≠ 0 := by
      rw [Ring.inverse_eq_inv']; exact inv_ne_zero (hx_ne 0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (mul_ne_zero hC0 hinv0))
  have hall : ∀ n : ℤ, vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ n = y n :=
    eq_of_isOddDualSomos5_init hx_ne hy_vop hy (fun j ↦ h14 j) hy0_eq
  refine ⟨f₀, (funext hall).symm, ?_⟩
  intro f' hf'
  have hmat : M0 *ᵥ f' = M0 *ᵥ f₀ := by
    ext r
    have hval := congrFun hf' (1 + (r : ℤ))
    have hval0 := hall (1 + (r : ℤ))
    rw [hvop_split f' (1 + (r : ℤ))] at hval
    rw [hvop_split f₀ (1 + (r : ℤ))] at hval0
    have hsum : (∑ j : Fin 4, f' j * ys j (1 + (r : ℤ))) =
        ∑ j : Fin 4, f₀ j * ys j (1 + (r : ℤ)) :=
      add_right_cancel (hval.symm.trans hval0.symm)
    simp only [Matrix.mulVec, dotProduct, M0, shadowCasoratian_apply, zero_add]
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans
      (hsum.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _))
  have hinv_l : M0⁻¹ * M0 = 1 := Matrix.nonsing_inv_mul M0 (hdet 0).isUnit
  calc f' = (M0⁻¹ * M0) *ᵥ f' := by rw [hinv_l, Matrix.one_mulVec]
    _ = M0⁻¹ *ᵥ (M0 *ᵥ f') := by rw [← Matrix.mulVec_mulVec]
    _ = M0⁻¹ *ᵥ (M0 *ᵥ f₀) := by rw [hmat]
    _ = f₀ := by rw [Matrix.mulVec_mulVec, hinv_l, Matrix.one_mulVec]

/-- Complete equivalence characterization (`S5shadows.tex:778–785`): `y` solves `IsOddDualSomos5`
if and only if `y = vopSolution ... J₁ x ys f₀` for some `(J₁, f₀)`. -/
theorem isOddDualSomos5_iff_exists_vopSolution {α₀ β₀ α₁ β₁ : K} {x y : ℤ → K}
    {ys : Fin 4 → ℤ → K} (hx : IsSomos5 α₀ β₀ x) (hx_ne : ∀ m : ℤ, x m ≠ 0)
    (hker : ∀ j : Fin 4, ∀ m : ℤ, shadowOpL α₀ β₀ x (ys j) m = 0)
    (hdet : ∀ m : ℤ, (shadowCasoratian ys m).det ≠ 0)
    (hC4 : ∀ m : ℤ, dualJ1CoeffC α₀ β₀ x m 4 ≠ 0) :
    IsOddDualSomos5 α₀ β₀ α₁ β₁ x y ↔
      ∃ (J₁ : K) (f₀ : Fin 4 → K), y = vopSolution α₀ β₀ α₁ β₁ J₁ x ys f₀ := by
  constructor
  · intro hy
    obtain ⟨f₀, hf₀, _⟩ := existsUnique_vopSolution_of_isOddDualSomos5 hx hx_ne hy hker hdet hC4
    exact ⟨dualJ1 α₀ β₀ α₁ β₁ x y 0, f₀, hf₀⟩
  · rintro ⟨J₁, f₀, rfl⟩
    exact isOddDualSomos5_vopSolution α₀ β₀ α₁ β₁ J₁ f₀ hx hx_ne hker hdet hC4

end VariationOfParameters

end Papers.arxiv_2409_00406

end
