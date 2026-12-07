module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v3),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_01687.BivariateSeries
public import Papers.arxiv_2401_01687.PeakStats

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Word-Peak Generating Series: Paper Recurrences and Exact Transfer Matrices

Formalizes the word-peak generating series over $[k]^n$ for `arXiv:2401.01687v3`:

- **Paper's rational recurrences**: `paperWordSymPeakSeries` ($W_j(x, q)$) and
  `paperWordNonSymPeakSeries` ($\widetilde{W}_j(x, q)$), field-inverse
  specializations, $q = 1$ values $(1 - j X)^{-1}$, and partial derivatives
  $\frac{\partial}{\partial q}\big|_{q = 1}$.
- **Exact combinatorial word-peak generating series**: `wordSymPeakSeries`, `wordNonSymPeakSeries`,
  endpoint-refined nonempty word series `wordSymPeakSeriesFromTo`, `wordSymPeakSeriesFrom`,
  `wordNonSymPeakSeriesFromTo`, `wordNonSymPeakSeriesFrom`, exact rational transfer-matrix closed
  forms via `matrixGeomSeries`, small-$k$ agreement with $W_j$ and $\widetilde{W}_j$, and shared
  $q = 1$ specializations and $\frac{\partial}{\partial q}\big|_{q = 1}$ derivatives for all $k$.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open Finset PowerSeries

private lemma eq_of_mul_eq_one_left_wp {A : Type*} [CommRing A] {u x y : A}
    (hx : u * x = 1) (hy : u * y = 1) : x = y := by
  rw [← one_mul x, ← hy, mul_comm u y, mul_assoc, hx, mul_one]

private lemma smul_eq_C_mul_wp {A : Type*} [CommRing A] (r : A) (φ : A⟦X⟧) :
    r • φ = C r * φ := by
  ext n
  simp [coeff_C_mul]

/-! ### 1. Paper's rational recurrences $W_j(x, q)$ and $\widetilde{W}_j(x, q)$ -/

section PaperWordSeries
variable (R : Type*) [CommRing R]

/-- The paper's rational word-peak sequence $W_j(X, q) \in (R[q])\llbracket X \rrbracket$
(`main.tex`, lines 103–104). -/
noncomputable def paperWordSymPeakSeries : ℕ → (Polynomial R)⟦X⟧
  | 0 => 1
  | j + 1 => (X * (qVar R - 1) + (1 - X * (qVar R - 1)) * paperWordSymPeakSeries j) *
      invOfUnit (1 - X * (1 - qVar R) * (1 - (j : (Polynomial R)⟦X⟧) * X) -
        X * paperWordSymPeakSeries j *
          (X * (j : (Polynomial R)⟦X⟧) + qVar R * (1 - X * (j : (Polynomial R)⟦X⟧)))) 1

@[simp, grind =] theorem paperWordSymPeakSeries_zero : paperWordSymPeakSeries R 0 = 1 := rfl

/-- Step recurrence for `paperWordSymPeakSeries`. -/
theorem paperWordSymPeakSeries_succ (j : ℕ) : paperWordSymPeakSeries R (j + 1) =
    (X * (qVar R - 1) + (1 - X * (qVar R - 1)) * paperWordSymPeakSeries R j) *
      invOfUnit (1 - X * (1 - qVar R) * (1 - (j : (Polynomial R)⟦X⟧) * X) -
        X * paperWordSymPeakSeries R j *
          (X * (j : (Polynomial R)⟦X⟧) + qVar R * (1 - X * (j : (Polynomial R)⟦X⟧)))) 1 := rfl

/-- The paper's rational non-symmetric word-peak sequence $\widetilde{W}_j(X, q)$
(`main.tex`, lines 209–210). -/
noncomputable def paperWordNonSymPeakSeries : ℕ → (Polynomial R)⟦X⟧
  | 0 => 1
  | j + 1 => (X * (qVar R - 1) + (1 - X * (qVar R - 1)) * paperWordNonSymPeakSeries j) *
      invOfUnit (1 - X * (1 - qVar R) * (1 - 2 * X) -
        X * paperWordNonSymPeakSeries j * (2 * X + qVar R * (1 - 2 * X))) 1

@[simp, grind =] theorem paperWordNonSymPeakSeries_zero : paperWordNonSymPeakSeries R 0 = 1 := rfl

/-- Step recurrence for `paperWordNonSymPeakSeries`. -/
theorem paperWordNonSymPeakSeries_succ (j : ℕ) : paperWordNonSymPeakSeries R (j + 1) =
    (X * (qVar R - 1) + (1 - X * (qVar R - 1)) * paperWordNonSymPeakSeries R j) *
      invOfUnit (1 - X * (1 - qVar R) * (1 - 2 * X) -
        X * paperWordNonSymPeakSeries R j * (2 * X + qVar R * (1 - 2 * X))) 1 := rfl

@[simp, grind =] theorem constantCoeff_paperWordSymPeakSeries (j : ℕ) :
    constantCoeff (paperWordSymPeakSeries R j) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [paperWordSymPeakSeries_succ, map_mul, constantCoeff_invOfUnit]
    simp [ih]

@[simp, grind =] theorem constantCoeff_paperWordNonSymPeakSeries (j : ℕ) :
    constantCoeff (paperWordNonSymPeakSeries R j) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [paperWordNonSymPeakSeries_succ, map_mul, constantCoeff_invOfUnit]
    simp [ih]

variable {R}

/-- Field-inverse specialization of `paperWordSymPeakSeries` under `φ`. -/
theorem map_paperWordSymPeakSeries_succ {K : Type*} [Field K] (φ : Polynomial R →+* K) (j : ℕ) :
    map φ (paperWordSymPeakSeries R (j + 1)) =
      (X * (C (φ Polynomial.X) - 1) +
          (1 - X * (C (φ Polynomial.X) - 1)) * map φ (paperWordSymPeakSeries R j)) *
        (1 - X * (1 - C (φ Polynomial.X)) * (1 - (j : K⟦X⟧) * X) -
          X * map φ (paperWordSymPeakSeries R j) *
            (X * (j : K⟦X⟧) + C (φ Polynomial.X) * (1 - X * (j : K⟦X⟧))))⁻¹ := by
  rw [paperWordSymPeakSeries_succ, map_mul, map_invOfUnit_one φ (by simp),
    invOfUnit_eq' _ 1 (by simp)]
  simp [qVar_def]

/-- Field-inverse specialization of `paperWordNonSymPeakSeries` under `φ`. -/
theorem map_paperWordNonSymPeakSeries_succ {K : Type*} [Field K] (φ : Polynomial R →+* K) (j : ℕ) :
    map φ (paperWordNonSymPeakSeries R (j + 1)) =
      (X * (C (φ Polynomial.X) - 1) +
          (1 - X * (C (φ Polynomial.X) - 1)) * map φ (paperWordNonSymPeakSeries R j)) *
        (1 - X * (1 - C (φ Polynomial.X)) * (1 - 2 * X) -
          X * map φ (paperWordNonSymPeakSeries R j) *
            (2 * X + C (φ Polynomial.X) * (1 - 2 * X)))⁻¹ := by
  rw [paperWordNonSymPeakSeries_succ, map_mul, map_invOfUnit_one φ (by simp),
    invOfUnit_eq' _ 1 (by simp)]
  simp [qVar_def, map_ofNat]

private noncomputable def wordPeakStep (B W : (Polynomial R)⟦X⟧) : (Polynomial R)⟦X⟧ :=
  (X * (qVar R - 1) + (1 - X * (qVar R - 1)) * W) *
    invOfUnit (1 - X * (1 - qVar R) * (1 - B) - X * W * (B + qVar R * (1 - B))) 1

private lemma mul_invOfUnit_one_sub_X_mul (j : ℕ) :
    invOfUnit (1 - C (j : R) * X) 1 * invOfUnit (1 - X * invOfUnit (1 - C (j : R) * X) 1) 1 =
      invOfUnit (1 - C ((j + 1 : ℕ) : R) * X) 1 := by
  set Uj := invOfUnit (1 - C (j : R) * X) 1
  have hUj : (1 - C (j : R) * X) * Uj = 1 := mul_invOfUnit _ 1 (by simp)
  have hrel : 1 - X * Uj = (1 - C ((j + 1 : ℕ) : R) * X) * Uj := by
    calc 1 - X * Uj = (1 - C (j : R) * X) * Uj - X * Uj := by rw [hUj]
      _ = (1 - C ((j + 1 : ℕ) : R) * X) * Uj := by
        push_cast
        rw [map_add, map_one]
        ring
  exact eq_of_mul_eq_one_left_wp
    (by rw [← mul_assoc, ← hrel, mul_invOfUnit _ 1 (by simp)]) (mul_invOfUnit _ 1 (by simp))

private lemma evalQOne_wordPeakStep (j : ℕ) (B W : (Polynomial R)⟦X⟧)
    (hW : evalQOne W = invOfUnit (1 - C (j : R) * X) 1) :
    evalQOne (wordPeakStep B W) = invOfUnit (1 - C ((j + 1 : ℕ) : R) * X) 1 := by
  rw [wordPeakStep, map_mul, evalQOne_invOfUnit (by simp),
    show evalQOne (X * (qVar R - 1) + (1 - X * (qVar R - 1)) * W) = evalQOne W by simp,
    show evalQOne (1 - X * (1 - qVar R) * (1 - B) - X * W * (B + qVar R * (1 - B))) =
      1 - X * evalQOne W by simp, hW, mul_invOfUnit_one_sub_X_mul]

private lemma partialDerivQAtOne_wordPeakStep (j : ℕ) (m : R)
    (B W : (Polynomial R)⟦X⟧) (hB0 : evalQOne B = C m * X) (hB1 : partialDerivQAtOne B = 0)
    (hW0 : evalQOne W = invOfUnit (1 - C (j : R) * X) 1)
    (c : R) (hW1 : partialDerivQAtOne W = C c * (X ^ 3 * invOfUnit (1 - C (j : R) * X) 1 ^ 2)) :
    partialDerivQAtOne (wordPeakStep B W) = C (c - (j : R) * (m - ((j + 1 : ℕ) : R))) *
      (X ^ 3 * invOfUnit (1 - C ((j + 1 : ℕ) : R) * X) 1 ^ 2) := by
  set Uj := invOfUnit (1 - C (j : R) * X) 1
  have hUj : (1 - C (j : R) * X) * Uj = 1 := mul_invOfUnit _ 1 (by simp)
  set N := X * (qVar R - 1) + (1 - X * (qVar R - 1)) * W
  set D := 1 - X * (1 - qVar R) * (1 - B) - X * W * (B + qVar R * (1 - B))
  rw [wordPeakStep, partialDerivQAtOne_mul_invOfUnit N D (by simp [D])]
  have hD1 : partialDerivQAtOne D = X * (1 - C m * X) * (1 - Uj) - X * partialDerivQAtOne W := by
    have hterm2 : partialDerivQAtOne (X * W * (B + qVar R * (1 - B))) =
        X * partialDerivQAtOne W + X * Uj * (1 - C m * X) := by
      rw [partialDerivQAtOne_mul, show evalQOne (B + qVar R * (1 - B)) = 1 by simp,
        show partialDerivQAtOne (B + qVar R * (1 - B)) = 1 - C m * X by
          simp [partialDerivQAtOne_mul, hB0, hB1], partialDerivQAtOne_mul]
      simp [hW0, Uj]
    simp only [D, map_sub, partialDerivQAtOne_one, hterm2,
      show partialDerivQAtOne (X * (1 - qVar R) * (1 - B)) = -X * (1 - C m * X) by
        simp [partialDerivQAtOne_mul, hB0, hB1]]
    ring
  have h1subUj : 1 - Uj = -C (j : R) * X * Uj := by
    calc 1 - Uj = (1 - C (j : R) * X) * Uj - Uj := by rw [hUj]
      _ = -C (j : R) * X * Uj := by ring
  have hfactor2 : 1 - (1 + X - C m * X) * Uj = C (m - ((j + 1 : ℕ) : R)) * X * Uj := by
    calc 1 - (1 + X - C m * X) * Uj = (1 - C (j : R) * X) * Uj - (1 + X - C m * X) * Uj := by
          rw [hUj]
      _ = C (m - ((j + 1 : ℕ) : R)) * X * Uj := by
          push_cast
          simp only [map_sub, map_add, map_one]
          ring
  have hnum : partialDerivQAtOne N * evalQOne D - evalQOne N * partialDerivQAtOne D =
      partialDerivQAtOne W + X * (1 - Uj) * (1 - (1 + X - C m * X) * Uj) := by
    have hN1 : partialDerivQAtOne N = X * (1 - Uj) + partialDerivQAtOne W := by
      simp [N, partialDerivQAtOne_mul, hW0, Uj]
      ring
    rw [show evalQOne N = Uj by simp [N, hW0, Uj],
      show evalQOne D = 1 - X * Uj by simp [D, hW0, Uj], hN1, hD1]
    ring
  rw [hnum, h1subUj, hfactor2, hW1, show evalQOne D = 1 - X * Uj by simp [D, hW0, Uj]]
  calc (C c * (X ^ 3 * Uj ^ 2) +
        X * (-C (j : R) * X * Uj) * (C (m - ((j + 1 : ℕ) : R)) * X * Uj)) *
        invOfUnit (1 - X * Uj) 1 * invOfUnit (1 - X * Uj) 1
      = (C c - C (j : R) * C (m - ((j + 1 : ℕ) : R))) *
          (X ^ 3 * (Uj * invOfUnit (1 - X * Uj) 1) ^ 2) := by ring
    _ = C (c - (j : R) * (m - ((j + 1 : ℕ) : R))) *
          (X ^ 3 * invOfUnit (1 - C ((j + 1 : ℕ) : R) * X) 1 ^ 2) := by
          rw [mul_invOfUnit_one_sub_X_mul j, ← map_mul, ← map_sub]

variable (R)

@[simp, grind =] theorem evalQOne_paperWordSymPeakSeries (j : ℕ) :
    evalQOne (paperWordSymPeakSeries R j) = invOfUnit (1 - C (j : R) * X) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show paperWordSymPeakSeries R (j + 1) =
      wordPeakStep (X * (j : (Polynomial R)⟦X⟧)) (paperWordSymPeakSeries R j) by
        simp [paperWordSymPeakSeries_succ, wordPeakStep, mul_comm X (j : (Polynomial R)⟦X⟧)]]
    exact evalQOne_wordPeakStep j _ _ ih

@[simp, grind =] theorem evalQOne_paperWordNonSymPeakSeries (j : ℕ) :
    evalQOne (paperWordNonSymPeakSeries R j) = invOfUnit (1 - C (j : R) * X) 1 := by
  induction j with
  | zero => simp
  | succ j ih => exact evalQOne_wordPeakStep j (2 * X) _ ih

/-- Partial $q$-derivative $\frac{\partial}{\partial q} W_j(X, q)\big|_{q = 1}
= \binom{j}{2} \frac{X^3}{(1 - j X)^2}$ (`main.tex`, line 163). -/
theorem partialDerivQAtOne_paperWordSymPeakSeries (j : ℕ) :
    partialDerivQAtOne (paperWordSymPeakSeries R j) =
      (j.choose 2 : R) • (X ^ 3 * invOfUnit (1 - C (j : R) * X) 1 ^ 2) := by
  simp_rw [smul_eq_C_mul_wp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show paperWordSymPeakSeries R (j + 1) =
        wordPeakStep (X * (j : (Polynomial R)⟦X⟧)) (paperWordSymPeakSeries R j) by
          simp [paperWordSymPeakSeries_succ, wordPeakStep, mul_comm X (j : (Polynomial R)⟦X⟧)],
      partialDerivQAtOne_wordPeakStep j (j : R) _ _ (by ext n; simp [mul_comm])
        (by simp [partialDerivQAtOne_mul]) (evalQOne_paperWordSymPeakSeries R j) _ ih]
    congr 2
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

/-- Partial $q$-derivative $\frac{\partial}{\partial q} \widetilde{W}_j(X, q)\big|_{q = 1}
= 2 \binom{j}{3} \frac{X^3}{(1 - j X)^2}$ (`main.tex`, line 252). -/
theorem partialDerivQAtOne_paperWordNonSymPeakSeries (j : ℕ) :
    partialDerivQAtOne (paperWordNonSymPeakSeries R j) =
      (2 * j.choose 3 : R) • (X ^ 3 * invOfUnit (1 - C (j : R) * X) 1 ^ 2) := by
  simp_rw [smul_eq_C_mul_wp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show paperWordNonSymPeakSeries R (j + 1) =
        wordPeakStep (2 * X) (paperWordNonSymPeakSeries R j) from rfl,
      partialDerivQAtOne_wordPeakStep j (2 : R) _ _
        (by rw [map_mul, map_ofNat, evalQOne_X, map_ofNat]) (by simp [partialDerivQAtOne_mul])
        (evalQOne_paperWordNonSymPeakSeries R j) (2 * j.choose 3 : R) ih]
    congr 2
    have hchoose2 : ((2 * j.choose 2 : ℕ) : R) = -((j : R) * (2 - ((j + 1 : ℕ) : R))) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
      cases j
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [Nat.choose_succ_succ j 2]
    push_cast at hchoose2 ⊢
    linear_combination -hchoose2

/-- Explicit closed form $W_1(X, q) = (1 - X)^{-1}$. -/
theorem paperWordSymPeakSeries_one :
    paperWordSymPeakSeries R 1 = invOfUnit (1 - X) 1 := by
  rw [paperWordSymPeakSeries_succ, paperWordSymPeakSeries_zero]
  have hnum : (X : (Polynomial R)⟦X⟧) * (qVar R - 1) + (1 - X * (qVar R - 1)) * 1 = 1 := by ring
  have hden : (1 : (Polynomial R)⟦X⟧) - X * (1 - qVar R) *
      (1 - ((0 : ℕ) : (Polynomial R)⟦X⟧) * X) -
      X * 1 * (X * ((0 : ℕ) : (Polynomial R)⟦X⟧) +
        qVar R * (1 - X * ((0 : ℕ) : (Polynomial R)⟦X⟧))) = 1 - X := by
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add, mul_one]
    ring
  rw [hnum, hden, one_mul]

/-- Explicit closed form $\widetilde{W}_1(X, q) = (1 - X)^{-1}$. -/
theorem paperWordNonSymPeakSeries_one :
    paperWordNonSymPeakSeries R 1 = invOfUnit (1 - X) 1 := by
  rw [paperWordNonSymPeakSeries_succ, paperWordNonSymPeakSeries_zero]
  have hnum : (X : (Polynomial R)⟦X⟧) * (qVar R - 1) + (1 - X * (qVar R - 1)) * 1 = 1 := by ring
  have hden : (1 : (Polynomial R)⟦X⟧) - X * (1 - qVar R) * (1 - 2 * X) -
      X * 1 * (2 * X + qVar R * (1 - 2 * X)) = 1 - X := by ring
  rw [hnum, hden, one_mul]

/-- Explicit closed form $\widetilde{W}_2(X, q) = (1 - 2 X)^{-1}$. -/
theorem paperWordNonSymPeakSeries_two :
    paperWordNonSymPeakSeries R 2 = invOfUnit (1 - 2 * X) 1 := by
  rw [paperWordNonSymPeakSeries_succ, paperWordNonSymPeakSeries_one]
  set U1 := invOfUnit (1 - (X : (Polynomial R)⟦X⟧)) 1
  have hU1 : (1 - X) * U1 = 1 := mul_invOfUnit _ 1 (by simp)
  set N := X * (qVar R - 1) + (1 - X * (qVar R - 1)) * U1
  set D := 1 - X * (1 - qVar R) * (1 - 2 * X) - X * U1 * (2 * X + qVar R * (1 - 2 * X))
  have hN : (1 - X) * N = 1 - (qVar R - 1) * X ^ 2 := by
    calc (1 - X) * N = X * (qVar R - 1) * (1 - X) + (1 - X * (qVar R - 1)) * ((1 - X) * U1) := by
          dsimp [N]
          ring
      _ = 1 - (qVar R - 1) * X ^ 2 := by
          rw [hU1]
          ring
  have hD : (1 - X) * D = (1 - 2 * X) * (1 - (qVar R - 1) * X ^ 2) := by
    calc (1 - X) * D = (1 - X) * (1 - X * (1 - qVar R) * (1 - 2 * X)) -
            X * ((1 - X) * U1) * (2 * X + qVar R * (1 - 2 * X)) := by
          dsimp [D]
          ring
      _ = (1 - 2 * X) * (1 - (qVar R - 1) * X ^ 2) := by
          rw [hU1]
          ring
  have hinvD : D * invOfUnit D 1 = 1 := mul_invOfUnit _ 1 (by simp [D])
  refine eq_of_mul_eq_one_left_wp ?_ (mul_invOfUnit (1 - 2 * X) 1 (by simp))
  refine eq_of_mul_eq_one_left_wp
    (u := (1 - X) * (1 - (qVar R - 1) * X ^ 2) * invOfUnit (1 - (qVar R - 1) * X ^ 2) 1 *
      invOfUnit (1 - X) 1) ?_ ?_
  · calc (1 - X) * (1 - (qVar R - 1) * X ^ 2) * invOfUnit (1 - (qVar R - 1) * X ^ 2) 1 * U1 *
          ((1 - 2 * X) * (N * invOfUnit D 1))
        = ((1 - (qVar R - 1) * X ^ 2) * invOfUnit (1 - (qVar R - 1) * X ^ 2) 1) * U1 *
            ((1 - 2 * X) * ((1 - X) * N) * invOfUnit D 1) := by ring
      _ = U1 * (((1 - X) * D) * invOfUnit D 1) := by
          rw [mul_invOfUnit _ 1 (by simp), one_mul, hN, hD]
      _ = ((1 - X) * U1) * (D * invOfUnit D 1) := by ring
      _ = 1 := by rw [hU1, hinvD, mul_one]
  · calc (1 - X) * (1 - (qVar R - 1) * X ^ 2) * invOfUnit (1 - (qVar R - 1) * X ^ 2) 1 * U1 * 1
        = ((1 - X) * U1) *
            ((1 - (qVar R - 1) * X ^ 2) * invOfUnit (1 - (qVar R - 1) * X ^ 2) 1) := by ring
      _ = 1 := by rw [hU1, mul_invOfUnit _ 1 (by simp), mul_one]

end PaperWordSeries

/-! ### 2. Exact combinatorial word-peak series and endpoint refinements -/

section ExactWordSeries
variable (R : Type*) [CommRing R]

/-- Exact combinatorial generating series of words over `Fin k` by symmetric peaks. -/
noncomputable def wordSymPeakSeries (k : ℕ) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ ∑ w : Fin n → Fin k, (Polynomial.X : Polynomial R) ^ wordSymPeakCount w

/-- Definitional unfolding of `wordSymPeakSeries`. -/
theorem wordSymPeakSeries_def (k : ℕ) : wordSymPeakSeries R k = mk fun n ↦
    ∑ w : Fin n → Fin k, (Polynomial.X : Polynomial R) ^ wordSymPeakCount w := rfl

@[simp, grind =] theorem coeff_wordSymPeakSeries (k n : ℕ) : coeff n (wordSymPeakSeries R k) =
    ∑ w : Fin n → Fin k, (Polynomial.X : Polynomial R) ^ wordSymPeakCount w := by
  rw [wordSymPeakSeries_def, coeff_mk]

/-- Exact combinatorial generating series of words over `Fin k` by non-symmetric peaks. -/
noncomputable def wordNonSymPeakSeries (k : ℕ) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ ∑ w : Fin n → Fin k, (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w

/-- Definitional unfolding of `wordNonSymPeakSeries`. -/
theorem wordNonSymPeakSeries_def (k : ℕ) : wordNonSymPeakSeries R k = mk fun n ↦
    ∑ w : Fin n → Fin k, (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w := rfl

@[simp, grind =] theorem coeff_wordNonSymPeakSeries (k n : ℕ) :
    coeff n (wordNonSymPeakSeries R k) =
      ∑ w : Fin n → Fin k, (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w := by
  rw [wordNonSymPeakSeries_def, coeff_mk]

/-- Endpoint-refined nonempty word generating series over `Fin k` starting with `b` and ending with
`c`, weighted by symmetric peaks. -/
noncomputable def wordSymPeakSeriesFromTo (k : ℕ) (b c : Fin k) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦
    if hn : 1 ≤ n then
      ∑ w ∈ univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b ∧ w ⟨n - 1, by omega⟩ = c),
        (Polynomial.X : Polynomial R) ^ wordSymPeakCount w
    else 0

/-- Definitional unfolding of `wordSymPeakSeriesFromTo`. -/
theorem wordSymPeakSeriesFromTo_def (k : ℕ) (b c : Fin k) :
    wordSymPeakSeriesFromTo R k b c = mk fun n ↦
      if hn : 1 ≤ n then
        ∑ w ∈ univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b ∧ w ⟨n - 1, by omega⟩ = c),
          (Polynomial.X : Polynomial R) ^ wordSymPeakCount w
      else 0 := rfl

/-- First-letter-refined nonempty word generating series over `Fin k` starting with `b`, weighted
by symmetric peaks. -/
noncomputable def wordSymPeakSeriesFrom (k : ℕ) (b : Fin k) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦
    if hn : 1 ≤ n then
      ∑ w ∈ univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b),
        (Polynomial.X : Polynomial R) ^ wordSymPeakCount w
    else 0

/-- Endpoint-refined nonempty word generating series over `Fin k` starting with `b` and ending with
`c`, weighted by non-symmetric peaks. -/
noncomputable def wordNonSymPeakSeriesFromTo (k : ℕ) (b c : Fin k) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦
    if hn : 1 ≤ n then
      ∑ w ∈ univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b ∧ w ⟨n - 1, by omega⟩ = c),
        (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w
    else 0

/-- Definitional unfolding of `wordNonSymPeakSeriesFromTo`. -/
theorem wordNonSymPeakSeriesFromTo_def (k : ℕ) (b c : Fin k) :
    wordNonSymPeakSeriesFromTo R k b c = mk fun n ↦
      if hn : 1 ≤ n then
        ∑ w ∈ univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b ∧ w ⟨n - 1, by omega⟩ = c),
          (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w
      else 0 := rfl

/-- First-letter-refined nonempty word generating series over `Fin k` starting with `b`, weighted
by non-symmetric peaks. -/
noncomputable def wordNonSymPeakSeriesFrom (k : ℕ) (b : Fin k) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦
    if hn : 1 ≤ n then
      ∑ w ∈ univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b),
        (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w
    else 0

/-- Summing `wordSymPeakSeriesFromTo R k b c` over `c` gives `wordSymPeakSeriesFrom R k b`. -/
theorem sum_wordSymPeakSeriesFromTo (k : ℕ) (b : Fin k) :
    (∑ c : Fin k, wordSymPeakSeriesFromTo R k b c) = wordSymPeakSeriesFrom R k b := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_sum, wordSymPeakSeriesFrom, coeff_mk]
  simp only [wordSymPeakSeriesFromTo, coeff_mk]
  split_ifs with hn
  · symm
    rw [← sum_fiberwise_of_maps_to
      (s := univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b))
      (g := fun w : Fin n → Fin k ↦ w ⟨n - 1, by omega⟩) (t := univ)
      (fun _ _ ↦ mem_univ _)
      (f := fun w ↦ (Polynomial.X : Polynomial R) ^ wordSymPeakCount w)]
    refine sum_congr rfl fun c _ ↦ ?_
    congr 1
    ext w
    simp
  · simp

/-- Summing `wordNonSymPeakSeriesFromTo R k b c` over `c` gives `wordNonSymPeakSeriesFrom R k b`. -/
theorem sum_wordNonSymPeakSeriesFromTo (k : ℕ) (b : Fin k) :
    (∑ c : Fin k, wordNonSymPeakSeriesFromTo R k b c) = wordNonSymPeakSeriesFrom R k b := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_sum, wordNonSymPeakSeriesFrom, coeff_mk]
  simp only [wordNonSymPeakSeriesFromTo, coeff_mk]
  split_ifs with hn
  · symm
    rw [← sum_fiberwise_of_maps_to
      (s := univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b))
      (g := fun w : Fin n → Fin k ↦ w ⟨n - 1, by omega⟩) (t := univ)
      (fun _ _ ↦ mem_univ _)
      (f := fun w ↦ (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w)]
    refine sum_congr rfl fun c _ ↦ ?_
    congr 1
    ext w
    simp
  · simp

/-- Decomposing `wordSymPeakSeries R k` into the empty word plus nonempty words grouped by first
letter. -/
theorem one_add_sum_wordSymPeakSeriesFrom (k : ℕ) :
    1 + (∑ b : Fin k, wordSymPeakSeriesFrom R k b) = wordSymPeakSeries R k := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, map_sum, coeff_wordSymPeakSeries]
  cases n with
  | zero =>
    simp only [coeff_one, ↓reduceIte, wordSymPeakSeriesFrom, coeff_mk,
      show ¬ 1 ≤ 0 by omega, ↓reduceDIte, sum_const_zero, add_zero]
    have h0 : ∀ w : Fin 0 → Fin k, wordSymPeakCount w = 0 := fun _ ↦ by simp [wordSymPeakCount_def]
    simp [h0]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, wordSymPeakSeriesFrom,
      coeff_mk, hn, ↓reduceDIte]
    exact sum_fiberwise (s := (univ : Finset (Fin (m + 1) → Fin k)))
      (g := fun w : Fin (m + 1) → Fin k ↦ w ⟨0, hn⟩)
      (f := fun w ↦ (Polynomial.X : Polynomial R) ^ wordSymPeakCount w)

/-- Decomposing `wordNonSymPeakSeries R k` into the empty word plus nonempty words grouped by first
letter. -/
theorem one_add_sum_wordNonSymPeakSeriesFrom (k : ℕ) :
    1 + (∑ b : Fin k, wordNonSymPeakSeriesFrom R k b) = wordNonSymPeakSeries R k := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, map_sum, coeff_wordNonSymPeakSeries]
  cases n with
  | zero =>
    simp only [coeff_one, ↓reduceIte, wordNonSymPeakSeriesFrom, coeff_mk,
      show ¬ 1 ≤ 0 by omega, ↓reduceDIte, sum_const_zero, add_zero]
    have h0 : ∀ w : Fin 0 → Fin k, wordNonSymPeakCount w = 0 :=
      fun _ ↦ by simp [wordNonSymPeakCount_def]
    simp [h0]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, wordNonSymPeakSeriesFrom,
      coeff_mk, hn, ↓reduceDIte]
    exact sum_fiberwise (s := (univ : Finset (Fin (m + 1) → Fin k)))
      (g := fun w : Fin (m + 1) → Fin k ↦ w ⟨0, hn⟩)
      (f := fun w ↦ (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w)

private lemma card_words_starting_with {m k : ℕ} (b : Fin k) :
    #(univ.filter fun w : Fin (m + 1) → Fin k ↦ w ⟨0, Nat.succ_pos m⟩ = b) = k ^ m := by
  have hbij : #(univ.filter fun w : Fin (m + 1) → Fin k ↦ w ⟨0, Nat.succ_pos m⟩ = b) =
      #(univ : Finset (Fin m → Fin k)) :=
    Finset.card_bij (fun w _ i ↦ w i.succ) (fun _ _ ↦ mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ h ↦ by
        have h1 : w₁ 0 = b := (mem_filter.mp hw₁).2
        have h2 : w₂ 0 = b := (mem_filter.mp hw₂).2
        funext j
        refine Fin.cases ?_ (fun i ↦ congrFun h i) j
        exact h1.trans h2.symm)
      (fun u _ ↦ ⟨Fin.cons b u, mem_filter.mpr ⟨mem_univ _, rfl⟩, funext fun _ ↦ rfl⟩)
  rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

@[simp, grind =] theorem evalQOne_wordSymPeakSeriesFrom (k : ℕ) (b : Fin k) :
    evalQOne (wordSymPeakSeriesFrom R k b) = X * invOfUnit (1 - C (k : R) * X) 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_evalQOne, wordSymPeakSeriesFrom, coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    simp only [hn, ↓reduceDIte, coeff_succ_X_mul, coeff_invOfUnit_one_sub_C_mul_X,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      sum_const, nsmul_eq_mul, mul_one, card_words_starting_with b, Nat.cast_pow]

@[simp, grind =] theorem evalQOne_wordNonSymPeakSeriesFrom (k : ℕ) (b : Fin k) :
    evalQOne (wordNonSymPeakSeriesFrom R k b) = X * invOfUnit (1 - C (k : R) * X) 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_evalQOne, wordNonSymPeakSeriesFrom, coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    simp only [hn, ↓reduceDIte, coeff_succ_X_mul, coeff_invOfUnit_one_sub_C_mul_X,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      sum_const, nsmul_eq_mul, mul_one, card_words_starting_with b, Nat.cast_pow]

@[simp, grind =] theorem evalQOne_wordSymPeakSeries (k : ℕ) :
    evalQOne (wordSymPeakSeries R k) = invOfUnit (1 - C (k : R) * X) 1 := by
  ext n
  rw [wordSymPeakSeries_def,
    coeff_evalQOne_mk_sum_X_pow (fun m ↦ (univ : Finset (Fin m → Fin k)))
      (fun _ w ↦ wordSymPeakCount w) n,
    coeff_invOfUnit_one_sub_C_mul_X, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]

@[simp, grind =] theorem evalQOne_wordNonSymPeakSeries (k : ℕ) :
    evalQOne (wordNonSymPeakSeries R k) = invOfUnit (1 - C (k : R) * X) 1 := by
  ext n
  rw [wordNonSymPeakSeries_def,
    coeff_evalQOne_mk_sum_X_pow (fun m ↦ (univ : Finset (Fin m → Fin k)))
      (fun _ w ↦ wordNonSymPeakCount w) n,
    coeff_invOfUnit_one_sub_C_mul_X, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]

/-- Partial $q$-derivative of `wordSymPeakSeries` at $q = 1$ equals $\binom{k}{2} X^3/(1-kX)^2$. -/
theorem partialDerivQAtOne_wordSymPeakSeries (k : ℕ) :
    partialDerivQAtOne (wordSymPeakSeries R k) =
      (k.choose 2 : R) • (X ^ 3 * invOfUnit (1 - C (k : R) * X) 1 ^ 2) := by
  ext n
  rw [wordSymPeakSeries_def,
    coeff_partialDerivQAtOne_mk_sum_X_pow (fun m ↦ (univ : Finset (Fin m → Fin k)))
      (fun _ w ↦ wordSymPeakCount w) n,
    sum_wordSymPeakCount, coeff_smul, smul_eq_mul, coeff_X_pow_mul']
  split_ifs with hn3
  · rw [coeff_invOfUnit_one_sub_C_mul_X_sq, show n - 3 + 1 = n - 2 by omega]
    push_cast
    ring
  · simp [show n - 2 = 0 by omega]

/-- Partial $q$-derivative of `wordNonSymPeakSeries` at $q = 1$ equals
$2 \binom{k}{3} X^3 / (1 - k X)^2$. -/
theorem partialDerivQAtOne_wordNonSymPeakSeries (k : ℕ) :
    partialDerivQAtOne (wordNonSymPeakSeries R k) =
      (2 * k.choose 3 : R) • (X ^ 3 * invOfUnit (1 - C (k : R) * X) 1 ^ 2) := by
  ext n
  rw [wordNonSymPeakSeries_def,
    coeff_partialDerivQAtOne_mk_sum_X_pow (fun m ↦ (univ : Finset (Fin m → Fin k)))
      (fun _ w ↦ wordNonSymPeakCount w) n,
    sum_wordNonSymPeakCount, coeff_smul, smul_eq_mul, coeff_X_pow_mul']
  split_ifs with hn3
  · rw [coeff_invOfUnit_one_sub_C_mul_X_sq, show n - 3 + 1 = n - 2 by omega]
    push_cast
    ring
  · simp [show n - 2 = 0 by omega]

/-- Exact small-$k$ agreement $W_0(X, q) = \mathrm{wordSymPeakSeries}_0(X, q) = 1$. -/
theorem paperWordSymPeakSeries_zero_eq :
    paperWordSymPeakSeries R 0 = wordSymPeakSeries R 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [paperWordSymPeakSeries_zero, coeff_wordSymPeakSeries]
  cases n with
  | zero =>
    have h0 : ∀ w : Fin 0 → Fin 0, wordSymPeakCount w = 0 := fun _ ↦ by simp [wordSymPeakCount_def]
    simp [h0]
  | succ m =>
    have hemp : IsEmpty (Fin (m + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
    simp

/-- Exact small-$k$ agreement $W_1(X, q) = \mathrm{wordSymPeakSeries}_1(X, q) = (1 - X)^{-1}$. -/
theorem paperWordSymPeakSeries_one_eq :
    paperWordSymPeakSeries R 1 = wordSymPeakSeries R 1 := by
  rw [paperWordSymPeakSeries_one]
  refine PowerSeries.ext fun n ↦ ?_
  rw [show (1 : (Polynomial R)⟦X⟧) - X = 1 - C 1 * X by simp,
    coeff_invOfUnit_one_sub_C_mul_X, one_pow, coeff_wordSymPeakSeries]
  have h0 : ∀ w : Fin n → Fin 1, wordSymPeakCount w = 0 := fun w ↦ by
    rw [wordSymPeakCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨hi, hlt, -⟩
    exact absurd (Subsingleton.elim (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩)) hlt.ne
  simp [h0]

/-- Exact small-$k$ agreement $\widetilde{W}_0(X, q) = \mathrm{wordNonSymPeakSeries}_0(X, q)$. -/
theorem paperWordNonSymPeakSeries_zero_eq :
    paperWordNonSymPeakSeries R 0 = wordNonSymPeakSeries R 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [paperWordNonSymPeakSeries_zero, coeff_wordNonSymPeakSeries]
  cases n with
  | zero =>
    have h0 : ∀ w : Fin 0 → Fin 0, wordNonSymPeakCount w = 0 :=
      fun _ ↦ by simp [wordNonSymPeakCount_def]
    simp [h0]
  | succ m =>
    have hemp : IsEmpty (Fin (m + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
    simp

/-- Exact small-$k$ agreement $\widetilde{W}_1(X, q) = \mathrm{wordNonSymPeakSeries}_1(X, q)$. -/
theorem paperWordNonSymPeakSeries_one_eq :
    paperWordNonSymPeakSeries R 1 = wordNonSymPeakSeries R 1 := by
  rw [paperWordNonSymPeakSeries_one]
  refine PowerSeries.ext fun n ↦ ?_
  rw [show (1 : (Polynomial R)⟦X⟧) - X = 1 - C 1 * X by simp,
    coeff_invOfUnit_one_sub_C_mul_X, one_pow, coeff_wordNonSymPeakSeries]
  have h0 : ∀ w : Fin n → Fin 1, wordNonSymPeakCount w = 0 := fun w ↦ by
    rw [wordNonSymPeakCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨hi, hlt, -⟩
    exact absurd (Subsingleton.elim (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩)) hlt.ne
  simp [h0]

/-- Exact small-$k$ agreement $\widetilde{W}_2(X, q) = \mathrm{wordNonSymPeakSeries}_2(X, q)$. -/
theorem paperWordNonSymPeakSeries_two_eq :
    paperWordNonSymPeakSeries R 2 = wordNonSymPeakSeries R 2 := by
  rw [paperWordNonSymPeakSeries_two]
  refine PowerSeries.ext fun n ↦ ?_
  have h2 : (1 : (Polynomial R)⟦X⟧) - 2 * X = 1 - C (2 : Polynomial R) * X := by
    rw [map_ofNat]
  rw [h2, coeff_invOfUnit_one_sub_C_mul_X, coeff_wordNonSymPeakSeries]
  have h0 : ∀ w : Fin n → Fin 2, wordNonSymPeakCount w = 0 := fun w ↦ by
    rw [wordNonSymPeakCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨hi, h1, h2, hne⟩
    have hv1 : (w ⟨i, by omega⟩).val < (w ⟨i + 1, by omega⟩).val := h1
    have hv2 : (w ⟨i + 2, hi⟩).val < (w ⟨i + 1, by omega⟩).val := h2
    have hb : (w ⟨i + 1, by omega⟩).val < 2 := (w ⟨i + 1, by omega⟩).isLt
    exact hne (Fin.ext (by omega))
  simp [h0, Fintype.card_fin]

/-! ### 3. Exact rational transfer-matrix closed forms -/

/-- Transfer matrix on adjacent letter pairs `Fin k × Fin k` for symmetric peaks. -/
noncomputable def wordSymPeakMatrix (k : ℕ) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) (Polynomial R)⟦X⟧ :=
  Matrix.of fun p q ↦
    if p.2 = q.1 then C (if p.1 < p.2 ∧ q.2 < p.2 ∧ p.1 = q.2 then Polynomial.X else 1) * X else 0

/-- Transfer matrix on adjacent letter pairs `Fin k × Fin k` for non-symmetric peaks. -/
noncomputable def wordNonSymPeakMatrix (k : ℕ) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) (Polynomial R)⟦X⟧ :=
  Matrix.of fun p q ↦
    if p.2 = q.1 then C (if p.1 < p.2 ∧ q.2 < p.2 ∧ p.1 ≠ q.2 then Polynomial.X else 1) * X else 0

@[simp, grind =] theorem constantCoeff_wordSymPeakMatrix (k : ℕ) (p q : Fin k × Fin k) :
    constantCoeff (wordSymPeakMatrix R k p q) = 0 := by
  by_cases hpq : p.2 = q.1
  · simp [wordSymPeakMatrix, hpq]
  · simp [wordSymPeakMatrix, hpq]

@[simp, grind =] theorem constantCoeff_wordNonSymPeakMatrix (k : ℕ) (p q : Fin k × Fin k) :
    constantCoeff (wordNonSymPeakMatrix R k p q) = 0 := by
  by_cases hpq : p.2 = q.1
  · simp [wordNonSymPeakMatrix, hpq]
  · simp [wordNonSymPeakMatrix, hpq]

variable {R}

private noncomputable def wordTripleMatrix {k : ℕ} (wt : Fin k → Fin k → Fin k → Polynomial R) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) (Polynomial R)⟦X⟧ :=
  Matrix.of fun p q ↦ if p.2 = q.1 then C (wt p.1 p.2 q.2) * X else 0

private lemma snoc_lt {α : Type*} {n : ℕ} (p : Fin n → α) (x : α) (j : ℕ) (hj : j < n)
    (hj' : j < n + 1 := by omega) : Fin.snoc (α := fun _ ↦ α) p x ⟨j, hj'⟩ = p ⟨j, hj⟩ := by
  simp [Fin.snoc, hj]

private lemma snoc_eq {α : Type*} {n : ℕ} (p : Fin n → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x ⟨n, Nat.lt_succ_self n⟩ = x := by
  simp [Fin.snoc]

private lemma wordTripleMatrix_pow_apply {k : ℕ} (wt : Fin k → Fin k → Fin k → Polynomial R)
    (m : ℕ) (p q : Fin k × Fin k) :
    (wordTripleMatrix wt ^ m) p q =
      C (∑ w ∈ univ.filter (fun w : Fin (m + 2) → Fin k ↦
          (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = p ∧ (w ⟨m, by omega⟩, w ⟨m + 1, by omega⟩) = q),
        ∏ i : Fin m, wt (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩)) *
        X ^ m := by
  induction m generalizing q with
  | zero =>
    simp only [pow_zero, mul_one, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have huniq : univ.filter (fun w : Fin 2 → Fin k ↦
          (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = p ∧ (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = p) =
          {fun i : Fin 2 ↦ if i.1 = 0 then p.1 else p.2} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, and_self, mem_singleton, Prod.ext_iff]
        refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
        funext ⟨i, hi⟩
        interval_cases i
        · exact h0
        · exact h1
      rw [huniq, sum_singleton, univ_eq_empty, prod_empty, map_one]
    · simp only [hpq, ↓reduceIte]
      have hemp : univ.filter (fun w : Fin 2 → Fin k ↦
          (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = p ∧ (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = q) = ∅ := by
        ext w
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        exact hpq (h1.symm.trans h2)
      rw [hemp, sum_empty, map_zero]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hcollapse :
        (∑ r : Fin k × Fin k, (wordTripleMatrix wt ^ m) p r * wordTripleMatrix wt r q) =
        ∑ a : Fin k, (wordTripleMatrix wt ^ m) p (a, q.1) * (C (wt a q.1 q.2) * X) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_eq_single q.1 (fun b _ hbq ↦ by simp [wordTripleMatrix, hbq]) (by simp)]
      simp [wordTripleMatrix]
    have hpull : ∀ (a : Fin k) (s : Polynomial R),
        C s * (X : (Polynomial R)⟦X⟧) ^ m * (C (wt a q.1 q.2) * X) =
          C (s * wt a q.1 q.2) * (X ^ m * X) := fun _ _ ↦ by
      rw [map_mul]
      ring
    rw [hcollapse]
    simp_rw [ih, hpull, ← sum_mul, ← map_sum, sum_mul]
    congr 1
    congr 1
    rw [sum_sigma' univ (fun a : Fin k ↦ univ.filter fun w : Fin (m + 2) → Fin k ↦
      (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = p ∧ (w ⟨m, by omega⟩, w ⟨m + 1, by omega⟩) = (a, q.1))]
    refine sum_bij (fun su _ ↦ Fin.snoc su.2 q.2)
      (fun su hsu ↦ by
        simp only [mem_sigma, mem_univ, mem_filter, true_and, Prod.ext_iff] at hsu ⊢
        exact ⟨⟨(snoc_lt su.2 q.2 0 (by omega)).trans hsu.1.1,
          (snoc_lt su.2 q.2 1 (by omega)).trans hsu.1.2⟩,
          (snoc_lt su.2 q.2 (m + 1) (by omega)).trans hsu.2.2, snoc_eq su.2 q.2⟩)
      (fun su₁ hsu₁ su₂ hsu₂ h ↦ by
        simp only [mem_sigma, mem_univ, mem_filter, true_and, Prod.ext_iff] at hsu₁ hsu₂
        have hw_eq : su₁.2 = su₂.2 := funext fun j ↦ by
          have hj := congrFun h j.castSucc
          simp only [Fin.snoc_castSucc] at hj
          exact hj
        exact Sigma.ext (by rw [← hsu₁.2.1, ← hsu₂.2.1, hw_eq]) (heq_of_eq hw_eq))
      (fun w hw ↦ by
        simp only [mem_filter, mem_univ, true_and, Prod.ext_iff] at hw
        refine ⟨⟨w ⟨m, by omega⟩, fun j ↦ w j.castSucc⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_univ, mem_filter, true_and, Prod.ext_iff]
          exact ⟨hw.1, rfl, hw.2.1⟩
        · exact funext fun j ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hw.2.2.symm)
            (fun _ ↦ by simp [Fin.snoc_castSucc]) j)
      (fun su hsu ↦ by
        simp only [mem_sigma, mem_univ, mem_filter, true_and, Prod.ext_iff] at hsu
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine prod_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_castSucc]
          rw [snoc_lt su.2 q.2 i.1 (by omega), snoc_lt su.2 q.2 (i.1 + 1) (by omega),
            snoc_lt su.2 q.2 (i.1 + 2) (by omega)]
        · simp only [Fin.val_last]
          rw [snoc_lt su.2 q.2 m (by omega), snoc_lt su.2 q.2 (m + 1) (by omega),
            snoc_eq su.2 q.2, hsu.2.1, hsu.2.2])

private lemma coeff_matrixGeomSeries_wordTripleMatrix {k : ℕ}
    (wt : Fin k → Fin k → Fin k → Polynomial R) (m : ℕ) (p q : Fin k × Fin k) :
    coeff m (matrixGeomSeries (wordTripleMatrix wt) p q) =
      ∑ w ∈ univ.filter (fun w : Fin (m + 2) → Fin k ↦
          (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = p ∧ (w ⟨m, by omega⟩, w ⟨m + 1, by omega⟩) = q),
        ∏ i : Fin m, wt (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩) := by
  rw [coeff_matrixGeomSeries_apply, sum_eq_single m]
  · rw [wordTripleMatrix_pow_apply, mul_comm, coeff_X_pow_mul']
    split_ifs with h
    · simp
    · exact absurd le_rfl h
  · intro d _ hdm
    rw [wordTripleMatrix_pow_apply, mul_comm, coeff_X_pow_mul', coeff_C]
    split_ifs
    · omega
    · rfl
    · rfl
  · simp

private lemma mk_sum_prod_triple_fromTo_eq_matrixGeomSeries (k : ℕ) (b c : Fin k)
    (P : Fin k → Fin k → Fin k → Prop) [∀ x y z, Decidable (P x y z)] :
    (mk fun n ↦
        if hn : 1 ≤ n then
          ∑ w ∈ univ.filter (fun w : Fin n → Fin k ↦ w ⟨0, hn⟩ = b ∧ w ⟨n - 1, by omega⟩ = c),
            (Polynomial.X : Polynomial R) ^
              #(univ.filter fun i : Fin (n - 2) ↦
                P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩))
        else 0) =
      (if b = c then X else 0) +
        X ^ 2 * ∑ p₂ : Fin k, ∑ q₁ : Fin k,
          matrixGeomSeries (wordTripleMatrix fun x y z ↦
            if P x y z then (Polynomial.X : Polynomial R) else 1) (b, p₂) (q₁, c) := by
  let wt : Fin k → Fin k → Fin k → Polynomial R := fun x y z ↦ if P x y z then Polynomial.X else 1
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mk]
  rcases n with _ | _ | m
  · have h0 : ¬ 1 ≤ 0 := by omega
    simp only [h0, ↓reduceDIte, map_add, coeff_X_pow_mul', show ¬ 2 ≤ 0 by omega, ↓reduceIte,
      add_zero]
    split_ifs
    · rw [coeff_X]
      simp
    · rw [map_zero]
  · have hX2 : coeff 1 ((X : (Polynomial R)⟦X⟧) ^ 2 *
        ∑ p₂ : Fin k, ∑ q₁ : Fin k,
          matrixGeomSeries (wordTripleMatrix wt) (b, p₂) (q₁, c)) = 0 := by
      rw [coeff_X_pow_mul']
      simp
    rw [map_add, hX2, add_zero]
    have h1 : 1 ≤ 1 := le_rfl
    simp only [h1, ↓reduceDIte]
    have hpow0 : ∀ w : Fin 1 → Fin k,
        (Polynomial.X : Polynomial R) ^
          #(univ.filter fun i : Fin (1 - 2) ↦
            P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩)) = 1 :=
      fun _ ↦ by simp
    simp_rw [hpow0]
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte, coeff_X]
      have huniq : univ.filter (fun w : Fin 1 → Fin k ↦
          w ⟨0, h1⟩ = b ∧ w ⟨1 - 1, by omega⟩ = b) = {fun _ ↦ b} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, and_self, mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h, fun h ↦ by subst h; rfl⟩
      rw [huniq, sum_singleton]
    · simp only [hbc, ↓reduceIte, map_zero]
      have hemp : univ.filter (fun w : Fin 1 → Fin k ↦
          w ⟨0, h1⟩ = b ∧ w ⟨1 - 1, by omega⟩ = c) = ∅ := by
        ext w
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨h0, h0'⟩
        exact hbc (h0.symm.trans h0')
      rw [hemp, sum_empty]
  · have hlin : coeff (m + 2) (if b = c then (X : (Polynomial R)⟦X⟧) else 0) = 0 := by
      split_ifs
      · rw [coeff_X]
        simp
      · rw [map_zero]
    rw [map_add, hlin, zero_add, coeff_X_pow_mul']
    have hn : 1 ≤ m + 2 := by omega
    simp only [hn, ↓reduceDIte, Nat.le_add_left, ↓reduceIte, show m + 2 - 2 = m from rfl,
      show m + 2 - 1 = m + 1 from rfl, map_sum, coeff_matrixGeomSeries_wordTripleMatrix]
    have hfib : (∑ p₂ : Fin k, ∑ q₁ : Fin k,
          ∑ w ∈ univ.filter (fun w : Fin (m + 2) → Fin k ↦
              (w ⟨0, by omega⟩, w ⟨1, by omega⟩) = (b, p₂) ∧
              (w ⟨m, by omega⟩, w ⟨m + 1, by omega⟩) = (q₁, c)),
            ∏ i : Fin m, wt (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩)) =
        ∑ w ∈ univ.filter (fun w : Fin (m + 2) → Fin k ↦
            w ⟨0, hn⟩ = b ∧ w ⟨m + 1, by omega⟩ = c),
          ∏ i : Fin m, wt (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩) := by
      rw [← Fintype.sum_prod_type']
      symm
      rw [← sum_fiberwise_of_maps_to
        (s := univ.filter (fun w : Fin (m + 2) → Fin k ↦
          w ⟨0, hn⟩ = b ∧ w ⟨m + 1, by omega⟩ = c))
        (g := fun w : Fin (m + 2) → Fin k ↦ (w ⟨1, by omega⟩, w ⟨m, by omega⟩))
        (t := univ) (fun _ _ ↦ mem_univ _)
        (f := fun w ↦
          ∏ i : Fin m, wt (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩))]
      refine sum_congr rfl fun pq _ ↦ ?_
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
      tauto
    rw [hfib]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [wt, prod_ite, prod_const_one, mul_one, prod_const]
    rfl

variable (R)

/-- Exact rational transfer-matrix representation of `wordSymPeakSeriesFromTo` over `R`. -/
theorem wordSymPeakSeriesFromTo_eq_transferMatrix (k : ℕ) (b c : Fin k) :
    wordSymPeakSeriesFromTo R k b c = (if b = c then X else 0) +
      X ^ 2 * ∑ p₂ : Fin k, ∑ q₁ : Fin k,
        matrixGeomSeries (wordSymPeakMatrix R k) (b, p₂) (q₁, c) := by
  rw [wordSymPeakSeriesFromTo]
  simp_rw [wordSymPeakCount_eq_card_fin]
  exact mk_sum_prod_triple_fromTo_eq_matrixGeomSeries k b c
    (fun x y z ↦ x < y ∧ z < y ∧ x = z)

/-- Exact rational transfer-matrix representation of `wordNonSymPeakSeriesFromTo` over `R`. -/
theorem wordNonSymPeakSeriesFromTo_eq_transferMatrix (k : ℕ) (b c : Fin k) :
    wordNonSymPeakSeriesFromTo R k b c = (if b = c then X else 0) +
      X ^ 2 * ∑ p₂ : Fin k, ∑ q₁ : Fin k,
        matrixGeomSeries (wordNonSymPeakMatrix R k) (b, p₂) (q₁, c) := by
  rw [wordNonSymPeakSeriesFromTo]
  simp_rw [wordNonSymPeakCount_eq_card_fin]
  exact mk_sum_prod_triple_fromTo_eq_matrixGeomSeries k b c
    (fun x y z ↦ x < y ∧ z < y ∧ x ≠ z)

/-- Exact rational transfer-matrix representation of `wordSymPeakSeriesFrom` over `R`. -/
theorem wordSymPeakSeriesFrom_eq_transferMatrix (k : ℕ) (b : Fin k) :
    wordSymPeakSeriesFrom R k b = X +
      X ^ 2 * ∑ p₂ : Fin k, ∑ q : Fin k × Fin k,
        matrixGeomSeries (wordSymPeakMatrix R k) (b, p₂) q := by
  rw [← sum_wordSymPeakSeriesFromTo]
  simp_rw [wordSymPeakSeriesFromTo_eq_transferMatrix]
  rw [sum_add_distrib, sum_ite_eq, ← mul_sum]
  simp only [mem_univ, ↓reduceIte]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun p₂ _ ↦ ?_
  rw [Fintype.sum_prod_type, sum_comm]

/-- Exact rational transfer-matrix representation of `wordNonSymPeakSeriesFrom` over `R`. -/
theorem wordNonSymPeakSeriesFrom_eq_transferMatrix (k : ℕ) (b : Fin k) :
    wordNonSymPeakSeriesFrom R k b = X +
      X ^ 2 * ∑ p₂ : Fin k, ∑ q : Fin k × Fin k,
        matrixGeomSeries (wordNonSymPeakMatrix R k) (b, p₂) q := by
  rw [← sum_wordNonSymPeakSeriesFromTo]
  simp_rw [wordNonSymPeakSeriesFromTo_eq_transferMatrix]
  rw [sum_add_distrib, sum_ite_eq, ← mul_sum]
  simp only [mem_univ, ↓reduceIte]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun p₂ _ ↦ ?_
  rw [Fintype.sum_prod_type, sum_comm]

/-- Exact rational transfer-matrix representation of `wordSymPeakSeries` over `R`. -/
theorem wordSymPeakSeries_eq_transferMatrix (k : ℕ) :
    wordSymPeakSeries R k = 1 + (k : (Polynomial R)⟦X⟧) * X +
      X ^ 2 * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
        matrixGeomSeries (wordSymPeakMatrix R k) p q := by
  rw [← one_add_sum_wordSymPeakSeriesFrom]
  simp_rw [wordSymPeakSeriesFrom_eq_transferMatrix, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← add_assoc]
  congr 2
  rw [Fintype.sum_prod_type]

/-- Exact rational transfer-matrix representation of `wordNonSymPeakSeries` over `R`. -/
theorem wordNonSymPeakSeries_eq_transferMatrix (k : ℕ) :
    wordNonSymPeakSeries R k = 1 + (k : (Polynomial R)⟦X⟧) * X +
      X ^ 2 * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
        matrixGeomSeries (wordNonSymPeakMatrix R k) p q := by
  rw [← one_add_sum_wordNonSymPeakSeriesFrom]
  simp_rw [wordNonSymPeakSeriesFrom_eq_transferMatrix, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← add_assoc]
  congr 2
  rw [Fintype.sum_prod_type]

end ExactWordSeries

end Papers.arxiv_2401_01687
