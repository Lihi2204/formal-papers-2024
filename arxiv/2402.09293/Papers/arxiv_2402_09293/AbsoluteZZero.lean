module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "On the monogenity of totally
   complex pure octic fields", arXiv:2402.09293 (v1), https://arxiv.org/abs/2402.09293. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09293.RelativeQuartic

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-16 Index Form Equation in `y₀` and `Z = 0` Absolute Classification

This module formalizes the degree-`16` absolute index polynomial in `y₀` and proves the complete
classification of absolute power integral basis generators in the `Z = 0` branch (for all `m < 0`)
and in the `(X, Y) = (0, 0)` branch at `m = -1`:

1. Exact `8 × 8` transition matrix `zZeroAbsMatrix m y₀` of `(1, γ₀, ..., γ₀^7)` in
   `(1, β, ..., β^7)` for `γ₀ = β + y₀ β^4` (`β^8 = m`), and its closed-form block-Schur
   determinant `4096 m^6 y₀^16 + 2176 m^3 y₀^8 + 1`.
2. Positivity estimate showing that for `m < 0`, `4096 m^6 y₀^16 + 2176 m^3 y₀^8 + 1 = ±1` if and
   only if `y₀ = 0`.
3. Complete classification of all absolute power-integral-basis generators `γ = W + X α + Y α^2 +
   Z α^3` with `Z = 0` (`m < 0`), as well as `γ = W + Z α^3` (`X = Y = 0`) at `m = -1`, proving
   they are always `ℤ`-equivalent to the canonical generators (`α`, or `α, α^5, α^3, α^7` when
   `m = -1`).

## Main declarations

* `Papers.arxiv_2402_09293.zZeroAbsMatrix`,
  `Papers.arxiv_2402_09293.det_zZeroAbsMatrix`: `8 × 8` transition matrix for `β + y₀ β^4` and
  exact determinant `4096 m^6 y₀^16 + 2176 m^3 y₀^8 + 1`.
* `Papers.arxiv_2402_09293.isUnit_det_zZeroAbsMatrix_iff`,
  `Papers.arxiv_2402_09293.eq_zero_of_isRingMonogenizer_add_pow_four`: `y₀ = 0` criterion for
  `m < 0`.
* `Papers.arxiv_2402_09293.isPureOcticCanonicalGenerator_of_Z_eq_zero`: complete resolution of
  the `Z = 0` branch for all `m < 0`.
* `Papers.arxiv_2402_09293.isPureOcticCanonicalGenerator_neg_one_of_XY_eq_zero`: complete
  resolution of the `(X, Y) = (0, 0)` branch at `m = -1`.

## Source correspondence

Corresponds to Section 3 (`main.tex:212-221`), Equation (8) (`\label{possible}`,
`main.tex:289-293`), and Section 4.3 (`main.tex:500-524`) of
`main.tex` (`arXiv:2402.09293v1`).
-/

public section

open scoped NumberField QuadraticAlgebra
open Polynomial Matrix PaperLib

namespace Papers.arxiv_2402_09293

private def absBlockA (m y₀ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, m * y₀ ^ 2, 0;
     0, 1, 0, 3 * m * y₀ ^ 2;
     0, 0, 1, 0;
     0, 0, 0, 1]

private def absBlockAInv (m y₀ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, -(m * y₀ ^ 2), 0;
     0, 1, 0, -(3 * m * y₀ ^ 2);
     0, 0, 1, 0;
     0, 0, 0, 1]

private def absBlockB (m y₀ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![m ^ 2 * y₀ ^ 4, 5 * m * y₀, m ^ 3 * y₀ ^ 6, 35 * m ^ 2 * y₀ ^ 3;
     0, 5 * m ^ 2 * y₀ ^ 4, 6 * m * y₀, 7 * m ^ 3 * y₀ ^ 6;
     6 * m * y₀ ^ 2, 0, 15 * m ^ 2 * y₀ ^ 4, 7 * m * y₀;
     0, 10 * m * y₀ ^ 2, 0, 35 * m ^ 2 * y₀ ^ 4]

private def absBlockC (m y₀ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, y₀, 0, m * y₀ ^ 3;
     0, 0, 2 * y₀, 0;
     0, 0, 0, 3 * y₀;
     0, 0, 0, 0]

private def absBlockD (m y₀ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, m ^ 2 * y₀ ^ 5, 15 * m * y₀ ^ 2, m ^ 3 * y₀ ^ 7;
     4 * m * y₀ ^ 3, 1, 6 * m ^ 2 * y₀ ^ 5, 21 * m * y₀ ^ 2;
     0, 10 * m * y₀ ^ 3, 1, 21 * m ^ 2 * y₀ ^ 5;
     4 * y₀, 0, 20 * m * y₀ ^ 3, 1]

private def absSchur (m y₀ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 16 * m ^ 2 * y₀ ^ 5, 9 * m * y₀ ^ 2, 64 * m ^ 3 * y₀ ^ 7;
     -(8 * m * y₀ ^ 3), 1, -(24 * m ^ 2 * y₀ ^ 5), 7 * m * y₀ ^ 2;
     0, -(20 * m * y₀ ^ 3), 1, -(84 * m ^ 2 * y₀ ^ 5);
     4 * y₀, 0, 20 * m * y₀ ^ 3, 1]

/-- The `8 × 8` integer transition matrix of `(1, γ₀, ..., γ₀^7)` in `(1, β, ..., β^7)` for
`γ₀ = β + y₀ β^4` (`β^8 = m`). -/
def zZeroAbsMatrix (m y₀ : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, m * y₀ ^ 2, 0, m ^ 2 * y₀ ^ 4, 5 * m * y₀, m ^ 3 * y₀ ^ 6, 35 * m ^ 2 * y₀ ^ 3;
     0, 1, 0, 3 * m * y₀ ^ 2, 0, 5 * m ^ 2 * y₀ ^ 4, 6 * m * y₀, 7 * m ^ 3 * y₀ ^ 6;
     0, 0, 1, 0, 6 * m * y₀ ^ 2, 0, 15 * m ^ 2 * y₀ ^ 4, 7 * m * y₀;
     0, 0, 0, 1, 0, 10 * m * y₀ ^ 2, 0, 35 * m ^ 2 * y₀ ^ 4;
     0, y₀, 0, m * y₀ ^ 3, 1, m ^ 2 * y₀ ^ 5, 15 * m * y₀ ^ 2, m ^ 3 * y₀ ^ 7;
     0, 0, 2 * y₀, 0, 4 * m * y₀ ^ 3, 1, 6 * m ^ 2 * y₀ ^ 5, 21 * m * y₀ ^ 2;
     0, 0, 0, 3 * y₀, 0, 10 * m * y₀ ^ 3, 1, 21 * m ^ 2 * y₀ ^ 5;
     0, 0, 0, 0, 4 * y₀, 0, 20 * m * y₀ ^ 3, 1]

private theorem zZeroAbsMatrix_eq_reindex (m y₀ : ℤ) :
    zZeroAbsMatrix m y₀ =
      (Matrix.fromBlocks (absBlockA m y₀) (absBlockB m y₀) (absBlockC m y₀)
        (absBlockD m y₀)).reindex finSumFinEquiv finSumFinEquiv := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem absBlockAInv_mul_absBlockA (m y₀ : ℤ) :
    absBlockAInv m y₀ * absBlockA m y₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [absBlockAInv, absBlockA]

private theorem det_absBlockAInv (m y₀ : ℤ) :
    (absBlockAInv m y₀).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, absBlockAInv]

private theorem absSchur_eq (m y₀ : ℤ) :
    -(absBlockC m y₀ * absBlockAInv m y₀) * absBlockB m y₀ + absBlockD m y₀ =
      absSchur m y₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [absBlockC, absBlockAInv, absBlockB, absBlockD, absSchur] <;> ring

private theorem det_absSchur (m y₀ : ℤ) :
    (absSchur m y₀).det = 4096 * m ^ 6 * y₀ ^ 16 + 2176 * m ^ 3 * y₀ ^ 8 + 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, absSchur]
  ring

/-- **Exact Degree-16 Index Determinant for `γ₀ = β + y₀ β^4`**:
The transition matrix `zZeroAbsMatrix m y₀` has determinant
`4096 m^6 y₀^16 + 2176 m^3 y₀^8 + 1`. -/
theorem det_zZeroAbsMatrix (m y₀ : ℤ) :
    (zZeroAbsMatrix m y₀).det = 4096 * m ^ 6 * y₀ ^ 16 + 2176 * m ^ 3 * y₀ ^ 8 + 1 := by
  rw [zZeroAbsMatrix_eq_reindex, Matrix.det_reindex_self]
  let M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ :=
    Matrix.fromBlocks (absBlockA m y₀) (absBlockB m y₀) (absBlockC m y₀) (absBlockD m y₀)
  let L : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ :=
    Matrix.fromBlocks (absBlockAInv m y₀) (0 : Matrix (Fin 4) (Fin 4) ℤ)
      (-(absBlockC m y₀ * absBlockAInv m y₀)) (1 : Matrix (Fin 4) (Fin 4) ℤ)
  have hLdet : L.det = 1 := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂, det_absBlockAInv, Matrix.det_one, mul_one]
  have hLM : L * M = Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ)
      (absBlockAInv m y₀ * absBlockB m y₀) (0 : Matrix (Fin 4) (Fin 4) ℤ)
      (absSchur m y₀) := by
    dsimp [L, M]
    rw [Matrix.fromBlocks_multiply]
    simp only [absBlockAInv_mul_absBlockA, zero_mul, add_zero, one_mul]
    have h21 : -(absBlockC m y₀ * absBlockAInv m y₀) * absBlockA m y₀ + absBlockC m y₀ = 0 := by
      rw [neg_mul, mul_assoc, absBlockAInv_mul_absBlockA, mul_one, neg_add_cancel]
    rw [h21, absSchur_eq]
  have hdet_prod : (L * M).det = M.det := by
    rw [Matrix.det_mul, hLdet, one_mul]
  rw [← hdet_prod, hLM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_absSchur]

private theorem zZeroAbsMatrix_pow_eq {O : Type*} [CommRing O] (m y₀ : ℤ) (β : O)
    (hβ8 : β ^ 8 = (m : O)) (j : Fin 8) :
    (β + (y₀ : O) * β ^ 4) ^ (j : ℕ) =
      ∑ i : Fin 8, (zZeroAbsMatrix m y₀ i j) • β ^ (i : ℕ) := by
  have hm : β ^ 8 - (m : O) = 0 := sub_eq_zero.mpr hβ8
  rw [Fin.sum_univ_eight]
  fin_cases j
  · simp [zZeroAbsMatrix]
  · simp [zZeroAbsMatrix]
  · simp [zZeroAbsMatrix, zsmul_eq_mul]
    linear_combination (y₀ : O) ^ 2 * hm
  · simp [zZeroAbsMatrix, zsmul_eq_mul]
    linear_combination (3 * (y₀ : O) ^ 2 * β + (y₀ : O) ^ 3 * β ^ 4) * hm
  · simp [zZeroAbsMatrix, zsmul_eq_mul]
    linear_combination
      ((y₀ : O) ^ 4 * β ^ 8 + (y₀ : O) ^ 4 * (m : O) + 6 * (y₀ : O) ^ 2 * β ^ 2 +
        4 * (y₀ : O) ^ 3 * β ^ 5) * hm
  · simp [zZeroAbsMatrix, zsmul_eq_mul]
    linear_combination
      (5 * (y₀ : O) + 10 * (y₀ : O) ^ 2 * β ^ 3 + 10 * (y₀ : O) ^ 3 * β ^ 6 +
        5 * (y₀ : O) ^ 4 * β * (β ^ 8 + (m : O)) +
        (y₀ : O) ^ 5 * β ^ 4 * (β ^ 8 + (m : O))) * hm
  · simp [zZeroAbsMatrix, zsmul_eq_mul]
    linear_combination
      (6 * (y₀ : O) * β + 15 * (y₀ : O) ^ 2 * β ^ 4 + 20 * (y₀ : O) ^ 3 * β ^ 7 +
        15 * (y₀ : O) ^ 4 * β ^ 2 * (β ^ 8 + (m : O)) +
        6 * (y₀ : O) ^ 5 * β ^ 5 * (β ^ 8 + (m : O)) +
        (y₀ : O) ^ 6 * (β ^ 16 + (m : O) * β ^ 8 + (m : O) ^ 2)) * hm
  · simp [zZeroAbsMatrix, zsmul_eq_mul]
    linear_combination
      (7 * (y₀ : O) * β ^ 2 + 21 * (y₀ : O) ^ 2 * β ^ 5 +
        35 * (y₀ : O) ^ 3 * (β ^ 8 + (m : O)) +
        35 * (y₀ : O) ^ 4 * β ^ 3 * (β ^ 8 + (m : O)) +
        21 * (y₀ : O) ^ 5 * β ^ 6 * (β ^ 8 + (m : O)) +
        7 * (y₀ : O) ^ 6 * β * (β ^ 16 + (m : O) * β ^ 8 + (m : O) ^ 2) +
        (y₀ : O) ^ 7 * β ^ 4 * (β ^ 16 + (m : O) * β ^ 8 + (m : O) ^ 2)) * hm

/-- For `m < 0`, the degree-16 integer polynomial `4096 m^6 y₀^16 + 2176 m^3 y₀^8 + 1` is `±1` if
and only if `y₀ = 0`. -/
theorem isUnit_det_zZeroAbsMatrix_iff {m y₀ : ℤ} (hm : m < 0) :
    IsUnit (zZeroAbsMatrix m y₀).det ↔ y₀ = 0 := by
  rw [det_zZeroAbsMatrix, Int.isUnit_iff]
  constructor
  · intro h
    by_contra hy
    have hy2 : 1 ≤ y₀ ^ 2 := by
      rcases lt_or_gt_of_ne hy with hlt | hgt <;> nlinarith
    have hy8 : 1 ≤ y₀ ^ 8 := by
      have hy4 : 1 ≤ y₀ ^ 4 := by nlinarith
      nlinarith
    have hm3 : 1 ≤ (-m) ^ 3 := by
      have hm1 : 1 ≤ -m := by omega
      have hm2 : 1 ≤ (-m) ^ 2 := by nlinarith
      nlinarith
    set T : ℤ := (-m) ^ 3 * y₀ ^ 8
    have hT : 1 ≤ T := mul_le_mul hm3 hy8 (by decide) (by omega)
    have hpoly : 4096 * m ^ 6 * y₀ ^ 16 + 2176 * m ^ 3 * y₀ ^ 8 + 1 =
        4096 * T ^ 2 - 2176 * T + 1 := by
      dsimp [T]
      ring
    rw [hpoly] at h
    rcases h with h1 | hneg1 <;> nlinarith
  · rintro rfl
    left
    norm_num

/-- If `β : 𝓞 K` (`minpoly ℤ β = X^8 - C m`, `m < 0`) generates a power integral basis of `K`,
then `x₀ + y₀ β^4 ± β` generates a power integral basis of `K` only when `y₀ = 0`. -/
theorem eq_zero_of_isRingMonogenizer_add_pow_four {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm : m < 0) {β : 𝓞 K}
    (hmin : minpoly ℤ β = X ^ 8 - C m)
    (hβ : TauCeti.NumberField.IsRingMonogenizer β)
    (x₀ y₀ : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hmono : TauCeti.NumberField.IsRingMonogenizer
      ((x₀ : 𝓞 K) + (y₀ : 𝓞 K) * β ^ 4 + (s : 𝓞 K) * β)) :
    y₀ = 0 := by
  let b := pureOcticIntBasis hmin hβ
  have hβ8 := pow_eight_eq_intCast hmin
  have hmain : ∀ t : ℤ, TauCeti.NumberField.IsRingMonogenizer (β + (t : 𝓞 K) * β ^ 4) →
      t = 0 := by
    intro t ht
    rw [TauCeti.NumberField.isRingMonogenizer_def] at ht
    have hpow : ∀ j : Fin 8, (β + (t : 𝓞 K) * β ^ 4) ^ (j : ℕ) =
        ∑ i : Fin 8, zZeroAbsMatrix m t i j • b i := by
      intro j
      rw [zZeroAbsMatrix_pow_eq m t β hβ8 j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pureOcticIntBasis_apply hmin hβ i]
    have hu : IsUnit (zZeroAbsMatrix m t).det :=
      (adjoin_singleton_eq_top_iff_isUnit_det (by decide) b (β + (t : 𝓞 K) * β ^ 4)
        (zZeroAbsMatrix m t) hpow).mp ht
    exact (isUnit_det_zZeroAbsMatrix_iff hm).mp hu
  rcases hs with rfl | rfl
  · have heq : NumberField.PureOcticGeneratorEquiv
        ((x₀ : 𝓞 K) + (y₀ : 𝓞 K) * β ^ 4 + ((1 : ℤ) : 𝓞 K) * β)
        (β + (y₀ : 𝓞 K) * β ^ 4) := by
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      exact ⟨-x₀, Or.inl (by push_cast; ring)⟩
    exact hmain y₀ (heq.isRingMonogenizer_iff.mp hmono)
  · have heq : NumberField.PureOcticGeneratorEquiv
        ((x₀ : 𝓞 K) + (y₀ : 𝓞 K) * β ^ 4 + ((-1 : ℤ) : 𝓞 K) * β)
        (β + ((-y₀ : ℤ) : 𝓞 K) * β ^ 4) := by
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      exact ⟨x₀, Or.inr (by push_cast; ring)⟩
    have hneg := hmain (-y₀) (heq.isRingMonogenizer_iff.mp hmono)
    omega

private theorem minpoly_odd_pow_neg_one {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hmin : minpoly ℤ α = X ^ 8 - C (-1))
    {k : ℕ} (hk : k = 5 ∨ k = 3 ∨ k = 7) :
    minpoly ℤ (α ^ k) = X ^ 8 - C (-1) := by
  have h8 : α ^ 8 = -1 := by simpa using pow_eight_eq_intCast hmin
  have haeval : aeval (α ^ k) (X ^ 8 - C (-1 : ℤ) : ℤ[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast]
    rcases hk with rfl | rfl | rfl
    · calc
        (α ^ 5) ^ 8 - ((-1 : ℤ) : 𝓞 K) = (α ^ 8) ^ 5 + 1 := by push_cast; ring
        _ = 0 := by rw [h8]; ring
    · calc
        (α ^ 3) ^ 8 - ((-1 : ℤ) : 𝓞 K) = (α ^ 8) ^ 3 + 1 := by push_cast; ring
        _ = 0 := by rw [h8]; ring
    · calc
        (α ^ 7) ^ 8 - ((-1 : ℤ) : 𝓞 K) = (α ^ 8) ^ 7 + 1 := by push_cast; ring
        _ = 0 := by rw [h8]; ring
  have hdvd : minpoly ℤ (α ^ k) ∣ X ^ 8 - C (-1) :=
    minpoly.isIntegrallyClosed_dvd (α ^ k).isIntegral haeval
  have hirr : Irreducible (X ^ 8 - C (-1 : ℤ) : ℤ[X]) :=
    irreducible_X_pow_eight_sub_C_int (by decide) (by decide) (by
      rw [← Int.squarefree_natAbs]; exact squarefree_one)
  have hdiv' : X ^ 8 - C (-1) ∣ minpoly ℤ (α ^ k) :=
    (minpoly.irreducible (α ^ k).isIntegral).dvd_symm hirr hdvd
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (α ^ k).isIntegral)
    (monic_X_pow_sub_C (-1) (by decide)) (associated_of_dvd_dvd hdvd hdiv')

/-- **Complete Classification of the `Z = 0` Branch**:
For any `m < 0` with `minpoly ℤ α = X^8 - C m`, `Algebra.adjoin ℚ {α} = ⊤`, and
`IsRingMonogenizer α`, if `γ = W + X α + Y α^2 + Z α^3` (`W, X, Y, Z : QuadraticAlgebra ℤ m 0`)
has `Z = 0` and generates an absolute power integral basis (`IsRingMonogenizer γ`), then `γ` is a
canonical pure octic generator (`IsPureOcticCanonicalGenerator m α γ`). -/
theorem isPureOcticCanonicalGenerator_of_Z_eq_zero {K : Type*} [Field K] [NumberField K]
    {m : ℤ} {α : 𝓞 K} (hm : m < 0)
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α)
    {W X Y Z : QuadraticAlgebra ℤ m 0} (hZ : Z = 0)
    (hγ : TauCeti.NumberField.IsRingMonogenizer
      (quadToOctic hmin W + quadToOctic hmin X * α +
        quadToOctic hmin Y * α ^ 2 + quadToOctic hmin Z * α ^ 3)) :
    NumberField.IsPureOcticCanonicalGenerator m α
      (quadToOctic hmin W + quadToOctic hmin X * α +
        quadToOctic hmin Y * α ^ 2 + quadToOctic hmin Z * α ^ 3) := by
  let δ := quadToOctic hmin X * α + quadToOctic hmin Y * α ^ 2 + quadToOctic hmin Z * α ^ 3
  have hrel_γ : IsRelativeMonogenizer α (quadToOctic hmin W + δ) := by
    have heq : quadToOctic hmin W + quadToOctic hmin X * α +
        quadToOctic hmin Y * α ^ 2 + quadToOctic hmin Z * α ^ 3 = quadToOctic hmin W + δ := by
      dsimp [δ]
      ring
    exact isRelativeMonogenizer_of_isRingMonogenizer α (heq ▸ hγ)
  have hrel_δ : IsRelativeMonogenizer α δ := by
    have heqv : RelGeneratorEquiv α δ (quadToOctic hmin W + δ) := by
      rw [relGeneratorEquiv_iff]
      exact ⟨quadIntSubalgebraEquiv hmin W, 1, by simp [coe_quadIntSubalgebraEquiv]⟩
    exact heqv.isRelativeMonogenizer_iff.mpr hrel_γ
  obtain ⟨hU, hV⟩ := (isRelativeMonogenizer_pureOctic_iff hm hmin hmono X Y Z).mp hrel_δ
  obtain ⟨hXunit, hY0⟩ := pureOctic_Z_eq_zero_imp hm hU hV hZ
  subst hZ hY0
  simp only [map_zero, zero_mul, add_zero] at hγ ⊢
  by_cases hm1 : m = -1
  · subst hm1
    rw [NumberField.isPureOcticCanonicalGenerator_neg_one_iff]
    rcases (isUnit_quadraticAlgebra_neg_one_iff X).mp hXunit with rfl | rfl | rfl | rfl
    · left
      have hγ' : TauCeti.NumberField.IsRingMonogenizer
          ((W.re : 𝓞 K) + (W.im : 𝓞 K) * α ^ 4 + ((1 : ℤ) : 𝓞 K) * α) := by
        convert hγ using 1
        rw [map_one, quadToOctic_apply]
        push_cast
        ring
      have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin hmono W.re W.im
        (Or.inl rfl) hγ'
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      refine ⟨W.re, Or.inl ?_⟩
      rw [map_one, quadToOctic_apply, hy0]
      push_cast
      ring
    · left
      have hγ' : TauCeti.NumberField.IsRingMonogenizer
          ((W.re : 𝓞 K) + (W.im : 𝓞 K) * α ^ 4 + ((-1 : ℤ) : 𝓞 K) * α) := by
        convert hγ using 1
        rw [map_neg, map_one, quadToOctic_apply]
        push_cast
        ring
      have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin hmono W.re W.im
        (Or.inr rfl) hγ'
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      refine ⟨W.re, Or.inr ?_⟩
      rw [map_neg, map_one, quadToOctic_apply, hy0]
      push_cast
      ring
    · right; left
      have h8 : α ^ 8 = -1 := by simpa using pow_eight_eq_intCast hmin
      have hpow4 : (α ^ 5) ^ 4 = α ^ 4 := by
        calc
          (α ^ 5) ^ 4 = (α ^ 8) ^ 2 * α ^ 4 := by ring
          _ = α ^ 4 := by rw [h8]; ring
      have hmin5 := minpoly_odd_pow_neg_one hmin (Or.inl rfl)
      have hmono5 := (isRingMonogenizer_canonical_neg_one hmin hgen).2.1
      have hγ5 : TauCeti.NumberField.IsRingMonogenizer
          ((W.re : 𝓞 K) + (W.im : 𝓞 K) * (α ^ 5) ^ 4 + ((1 : ℤ) : 𝓞 K) * (α ^ 5)) := by
        rw [hpow4]
        convert hγ using 1
        rw [quadToOctic_omega, quadToOctic_apply]
        push_cast
        ring
      have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin5 hmono5 W.re W.im
        (Or.inl rfl) hγ5
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      refine ⟨W.re, Or.inl ?_⟩
      rw [quadToOctic_omega, quadToOctic_apply, hy0]
      push_cast
      ring
    · right; left
      have h8 : α ^ 8 = -1 := by simpa using pow_eight_eq_intCast hmin
      have hpow4 : (α ^ 5) ^ 4 = α ^ 4 := by
        calc
          (α ^ 5) ^ 4 = (α ^ 8) ^ 2 * α ^ 4 := by ring
          _ = α ^ 4 := by rw [h8]; ring
      have hmin5 := minpoly_odd_pow_neg_one hmin (Or.inl rfl)
      have hmono5 := (isRingMonogenizer_canonical_neg_one hmin hgen).2.1
      have hγ5 : TauCeti.NumberField.IsRingMonogenizer
          ((W.re : 𝓞 K) + (W.im : 𝓞 K) * (α ^ 5) ^ 4 + ((-1 : ℤ) : 𝓞 K) * (α ^ 5)) := by
        rw [hpow4]
        convert hγ using 1
        rw [map_neg, quadToOctic_omega, quadToOctic_apply]
        push_cast
        ring
      have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin5 hmono5 W.re W.im
        (Or.inr rfl) hγ5
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      refine ⟨W.re, Or.inr ?_⟩
      rw [map_neg, quadToOctic_omega, quadToOctic_apply, hy0]
      push_cast
      ring
  · have hlt : m < -1 := by omega
    rw [NumberField.isPureOcticCanonicalGenerator_iff_of_ne_neg_one hm1]
    rcases (isUnit_quadraticAlgebra_iff_of_lt_neg_one hlt X).mp hXunit with rfl | rfl
    · have hγ' : TauCeti.NumberField.IsRingMonogenizer
          ((W.re : 𝓞 K) + (W.im : 𝓞 K) * α ^ 4 + ((1 : ℤ) : 𝓞 K) * α) := by
        convert hγ using 1
        rw [map_one, quadToOctic_apply]
        push_cast
        ring
      have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four hm hmin hmono W.re W.im
        (Or.inl rfl) hγ'
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      refine ⟨W.re, Or.inl ?_⟩
      rw [map_one, quadToOctic_apply, hy0]
      push_cast
      ring
    · have hγ' : TauCeti.NumberField.IsRingMonogenizer
          ((W.re : 𝓞 K) + (W.im : 𝓞 K) * α ^ 4 + ((-1 : ℤ) : 𝓞 K) * α) := by
        convert hγ using 1
        rw [map_neg, map_one, quadToOctic_apply]
        push_cast
        ring
      have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four hm hmin hmono W.re W.im
        (Or.inr rfl) hγ'
      rw [NumberField.pureOcticGeneratorEquiv_iff]
      refine ⟨W.re, Or.inr ?_⟩
      rw [map_neg, map_one, quadToOctic_apply, hy0]
      push_cast
      ring

/-- **Complete Classification of the `(X, Y) = (0, 0)` Branch at `m = -1`**:
When `m = -1` and `γ = W + Z α^3` generates an absolute power integral basis
(`IsRingMonogenizer γ`), `γ` is `ℤ`-equivalent to `α^3` or `i α^3 = α^7`
(`IsPureOcticCanonicalGenerator (-1) α γ`). -/
theorem isPureOcticCanonicalGenerator_neg_one_of_XY_eq_zero {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hmin : minpoly ℤ α = X ^ 8 - C (-1))
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤)
    {W Z : QuadraticAlgebra ℤ (-1) 0}
    (hγ : TauCeti.NumberField.IsRingMonogenizer
      (quadToOctic hmin W + quadToOctic hmin Z * α ^ 3)) :
    NumberField.IsPureOcticCanonicalGenerator (-1) α
      (quadToOctic hmin W + quadToOctic hmin Z * α ^ 3) := by
  have hmono := (isRingMonogenizer_canonical_neg_one hmin hgen).1
  have h8 : α ^ 8 = -1 := by simpa using pow_eight_eq_intCast hmin
  have hrel_γ := isRelativeMonogenizer_of_isRingMonogenizer α hγ
  have hrel_δ : IsRelativeMonogenizer α
      (quadToOctic hmin 0 * α + quadToOctic hmin 0 * α ^ 2 + quadToOctic hmin Z * α ^ 3) := by
    have heqv : RelGeneratorEquiv α
        (quadToOctic hmin 0 * α + quadToOctic hmin 0 * α ^ 2 + quadToOctic hmin Z * α ^ 3)
        (quadToOctic hmin W + quadToOctic hmin Z * α ^ 3) := by
      rw [relGeneratorEquiv_iff]
      exact ⟨quadIntSubalgebraEquiv hmin W, 1, by simp [coe_quadIntSubalgebraEquiv]⟩
    exact heqv.isRelativeMonogenizer_iff.mpr hrel_γ
  obtain ⟨hU, _⟩ := (isRelativeMonogenizer_pureOctic_iff (by decide) hmin hmono 0 0 Z).mp hrel_δ
  have hZunit : IsUnit Z := by
    have h1 : IsUnit (-QuadraticAlgebra.omega * Z ^ 2) := by simpa using hU
    have h2 : IsUnit (Z ^ 2) := (IsUnit.mul_iff.mp h1).2
    exact (IsUnit.mul_iff.mp (sq Z ▸ h2)).1
  rw [NumberField.isPureOcticCanonicalGenerator_neg_one_iff]
  rcases (isUnit_quadraticAlgebra_neg_one_iff Z).mp hZunit with rfl | rfl | rfl | rfl
  · right; right; left
    have hpow4 : (α ^ 3) ^ 4 = -α ^ 4 := by
      calc
        (α ^ 3) ^ 4 = α ^ 8 * α ^ 4 := by ring
        _ = -α ^ 4 := by rw [h8]; ring
    have hmin3 := minpoly_odd_pow_neg_one hmin (Or.inr (Or.inl rfl))
    have hmono3 := (isRingMonogenizer_canonical_neg_one hmin hgen).2.2.1
    have hγ3 : TauCeti.NumberField.IsRingMonogenizer
        ((W.re : 𝓞 K) + ((-W.im : ℤ) : 𝓞 K) * (α ^ 3) ^ 4 + ((1 : ℤ) : 𝓞 K) * (α ^ 3)) := by
      rw [hpow4]
      convert hγ using 1
      rw [map_one, quadToOctic_apply]
      push_cast
      ring
    have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin3 hmono3 W.re (-W.im)
      (Or.inl rfl) hγ3
    have him0 : W.im = 0 := by omega
    rw [NumberField.pureOcticGeneratorEquiv_iff]
    refine ⟨W.re, Or.inl ?_⟩
    rw [map_one, quadToOctic_apply, him0]
    push_cast
    ring
  · right; right; left
    have hpow4 : (α ^ 3) ^ 4 = -α ^ 4 := by
      calc
        (α ^ 3) ^ 4 = α ^ 8 * α ^ 4 := by ring
        _ = -α ^ 4 := by rw [h8]; ring
    have hmin3 := minpoly_odd_pow_neg_one hmin (Or.inr (Or.inl rfl))
    have hmono3 := (isRingMonogenizer_canonical_neg_one hmin hgen).2.2.1
    have hγ3 : TauCeti.NumberField.IsRingMonogenizer
        ((W.re : 𝓞 K) + ((-W.im : ℤ) : 𝓞 K) * (α ^ 3) ^ 4 + ((-1 : ℤ) : 𝓞 K) * (α ^ 3)) := by
      rw [hpow4]
      convert hγ using 1
      rw [map_neg, map_one, quadToOctic_apply]
      push_cast
      ring
    have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin3 hmono3 W.re (-W.im)
      (Or.inr rfl) hγ3
    have him0 : W.im = 0 := by omega
    rw [NumberField.pureOcticGeneratorEquiv_iff]
    refine ⟨W.re, Or.inr ?_⟩
    rw [map_neg, map_one, quadToOctic_apply, him0]
    push_cast
    ring
  · right; right; right
    have hpow4 : (α ^ 7) ^ 4 = -α ^ 4 := by
      calc
        (α ^ 7) ^ 4 = (α ^ 8) ^ 3 * α ^ 4 := by ring
        _ = -α ^ 4 := by rw [h8]; ring
    have hmin7 := minpoly_odd_pow_neg_one hmin (Or.inr (Or.inr rfl))
    have hmono7 := (isRingMonogenizer_canonical_neg_one hmin hgen).2.2.2
    have hγ7 : TauCeti.NumberField.IsRingMonogenizer
        ((W.re : 𝓞 K) + ((-W.im : ℤ) : 𝓞 K) * (α ^ 7) ^ 4 + ((1 : ℤ) : 𝓞 K) * (α ^ 7)) := by
      rw [hpow4]
      convert hγ using 1
      rw [quadToOctic_omega, quadToOctic_apply]
      push_cast
      ring
    have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin7 hmono7 W.re (-W.im)
      (Or.inl rfl) hγ7
    have him0 : W.im = 0 := by omega
    rw [NumberField.pureOcticGeneratorEquiv_iff]
    refine ⟨W.re, Or.inl ?_⟩
    rw [quadToOctic_omega, quadToOctic_apply, him0]
    push_cast
    ring
  · right; right; right
    have hpow4 : (α ^ 7) ^ 4 = -α ^ 4 := by
      calc
        (α ^ 7) ^ 4 = (α ^ 8) ^ 3 * α ^ 4 := by ring
        _ = -α ^ 4 := by rw [h8]; ring
    have hmin7 := minpoly_odd_pow_neg_one hmin (Or.inr (Or.inr rfl))
    have hmono7 := (isRingMonogenizer_canonical_neg_one hmin hgen).2.2.2
    have hγ7 : TauCeti.NumberField.IsRingMonogenizer
        ((W.re : 𝓞 K) + ((-W.im : ℤ) : 𝓞 K) * (α ^ 7) ^ 4 + ((-1 : ℤ) : 𝓞 K) * (α ^ 7)) := by
      rw [hpow4]
      convert hγ using 1
      rw [map_neg, quadToOctic_omega, quadToOctic_apply]
      push_cast
      ring
    have hy0 := eq_zero_of_isRingMonogenizer_add_pow_four (by decide) hmin7 hmono7 W.re (-W.im)
      (Or.inr rfl) hγ7
    have him0 : W.im = 0 := by omega
    rw [NumberField.pureOcticGeneratorEquiv_iff]
    refine ⟨W.re, Or.inr ?_⟩
    rw [map_neg, quadToOctic_omega, quadToOctic_apply, him0]
    push_cast
    ring

end Papers.arxiv_2402_09293
