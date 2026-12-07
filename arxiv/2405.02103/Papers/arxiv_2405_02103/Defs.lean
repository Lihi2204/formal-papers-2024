module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Crumpton, Tim R. Würfel, "Spectral
   density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of
   elliptic Ginibre ensembles", arXiv:2405.02103 (v2), https://arxiv.org/abs/2405.02103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Elliptic Ginibre Ensembles: Definitions and Finite-`N` Algebraic Identities

This module defines the mathematical objects of Crumpton & Würfel (`arXiv:2405.02103v2`):
- the bi-orthogonal eigenvector overlap matrix `O_{mn}` (Eq. 1.2) and its fundamental properties;
- the complex and real elliptic Ginibre matrix joint probability density functions `eGinUE` and
  `eGinOE` (Eqs. 2.1–2.2);
- the scaled probabilists' Hermite polynomials `h_k(z, τ) = τ^{k/2} He_k(z / √τ)` unified across
  `τ ∈ [0, 1)` (including `τ = 0` where `h_k(z, 0) = z^k`);
- the finite-`N` complex eigenvalue spectral densities `ρ_N^{(eGinUE,c)}` and `ρ_N^{(eGinOE,c)}`
  (Eqs. 2.3–2.5) and finite-`N` mean eigenvector self-overlaps `O_N^{(eGinUE,c)}` and
  `O_N^{(eGinOE,c)}` (Eqs. 2.7–2.10), together with exact Abel-summation and recurrence identities;
- the strong non-Hermiticity (SNH) and weak non-Hermiticity (WNH) edge scalings and limiting
  functions (Eqs. 2.11–2.27).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_02103

open Complex Real MeasureTheory Set
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

/-! ### Section 1: Bi-Orthogonal Eigenvector Overlap Matrix (Eq. 1.2) -/

/-- The Chalker–Mehlig eigenvector overlap entry
`O_{mn} = (v_{L,m}† v_{L,n}) (v_{R,n}† v_{R,m})` (Eq. 1.2) for left/right eigenvectors in
`EuclideanSpace ℂ (Fin N)`. -/
def biorthogonalOverlap {N : ℕ} (vL vR : Fin N → EuclideanSpace ℂ (Fin N)) (m n : Fin N) : ℂ :=
  ⟪vL m, vL n⟫_ℂ * ⟪vR n, vR m⟫_ℂ

/-- Definitional expansion of `biorthogonalOverlap`. -/
theorem biorthogonalOverlap_def {N : ℕ} (vL vR : Fin N → EuclideanSpace ℂ (Fin N)) (m n : Fin N) :
    biorthogonalOverlap vL vR m n = ⟪vL m, vL n⟫_ℂ * ⟪vR n, vR m⟫_ℂ := by rfl

/-- The diagonal self-overlap `O_{nn} = ‖v_{L,n}‖² ‖v_{R,n}‖²` is real and nonnegative. -/
theorem biorthogonalOverlap_self {N : ℕ} (vL vR : Fin N → EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    biorthogonalOverlap vL vR n n = ((‖vL n‖ ^ 2 * ‖vR n‖ ^ 2 : ℝ) : ℂ) := by
  simp only [biorthogonalOverlap_def, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
  push_cast
  ring

/-- For bi-orthogonal eigenvectors (`⟪v_{L,n}, v_{R,n}⟫ = 1`), Cauchy–Schwarz gives
`1 ≤ Re(O_{nn})` (matching Eq. 1.2 and the remark below Eq. 1.3). -/
theorem one_le_re_biorthogonalOverlap_self {N : ℕ} (vL vR : Fin N → EuclideanSpace ℂ (Fin N))
    (n : Fin N) (hbi : ⟪vL n, vR n⟫_ℂ = 1) :
    1 ≤ (biorthogonalOverlap vL vR n n).re := by
  rw [biorthogonalOverlap_self, Complex.ofReal_re]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (vL n) (vR n)
  rw [hbi, norm_one] at hcs
  have hsq : (1 : ℝ) ^ 2 ≤ (‖vL n‖ * ‖vR n‖) ^ 2 :=
    pow_le_pow_left₀ zero_le_one hcs 2
  nlinarith [mul_pow (‖vL n‖) (‖vR n‖) 2]

/-- For orthonormal (normal-matrix) eigenvectors `v_{L,n} = v_{R,n}` with `‖v_{R,n}‖ = 1`,
the self-overlap equals `1`. -/
theorem biorthogonalOverlap_self_eq_one_of_orthonormal {N : ℕ}
    (vL vR : Fin N → EuclideanSpace ℂ (Fin N)) (n : Fin N)
    (heq : vL n = vR n) (hunit : ‖vR n‖ = 1) :
    biorthogonalOverlap vL vR n n = 1 := by
  rw [biorthogonalOverlap_self, heq, hunit]
  norm_num

/-! ### Section 2.1: Elliptic Ginibre Ensemble Matrix JPDFs (Eqs. 2.1–2.2) -/

/-- Normalization constant `D_{N,τ} = π^{N²} (1 - τ²)^{N² / 2}` for `eGinUE` (Eq. 2.1). -/
def eGinUENormConst (N : ℕ) (τ : ℝ) : ℝ :=
  Real.pi ^ (N ^ 2) * (1 - τ ^ 2) ^ ((N ^ 2 : ℝ) / 2)

/-- Definitional expansion of `eGinUENormConst`. -/
theorem eGinUENormConst_def (N : ℕ) (τ : ℝ) :
    eGinUENormConst N τ = Real.pi ^ (N ^ 2) * (1 - τ ^ 2) ^ ((N ^ 2 : ℝ) / 2) := by rfl

/-- Joint probability density function of `eGinUE` on `N × N` complex matrices (Eq. 2.1):
`P_{eGinUE}(X) = D_{N,τ}⁻¹ exp(-(1 - τ²)⁻¹ Tr(X X† - τ Re(X²)))`. -/
def eGinUEPDF (N : ℕ) (τ : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (eGinUENormConst N τ)⁻¹ *
    Real.exp (-(1 - τ ^ 2)⁻¹ * ((X * Xᴴ).trace.re - τ * (X * X).trace.re))

/-- Definitional expansion of `eGinUEPDF`. -/
theorem eGinUEPDF_def (N : ℕ) (τ : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    eGinUEPDF N τ X = (eGinUENormConst N τ)⁻¹ *
      Real.exp (-(1 - τ ^ 2)⁻¹ * ((X * Xᴴ).trace.re - τ * (X * X).trace.re)) := by rfl

/-- Positivity of `eGinUEPDF` for `τ ∈ (-1, 1)`. -/
theorem eGinUEPDF_pos {N : ℕ} {τ : ℝ} (hτ : |τ| < 1) (X : Matrix (Fin N) (Fin N) ℂ) :
    0 < eGinUEPDF N τ X := by
  rw [eGinUEPDF_def, eGinUENormConst_def]
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  positivity

/-- Normalization constant
`C_{N,τ} = (2π)^{N² / 2} (1 + τ)^{N(N+1)/4} (1 - τ)^{N(N-1)/4}` for `eGinOE` (Eq. 2.2). -/
def eGinOENormConst (N : ℕ) (τ : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((N ^ 2 : ℝ) / 2) *
    (1 + τ) ^ ((N : ℝ) * ((N : ℝ) + 1) / 4) *
    (1 - τ) ^ ((N : ℝ) * ((N : ℝ) - 1) / 4)

/-- Definitional expansion of `eGinOENormConst`. -/
theorem eGinOENormConst_def (N : ℕ) (τ : ℝ) :
    eGinOENormConst N τ =
      (2 * Real.pi) ^ ((N ^ 2 : ℝ) / 2) *
        (1 + τ) ^ ((N : ℝ) * ((N : ℝ) + 1) / 4) *
        (1 - τ) ^ ((N : ℝ) * ((N : ℝ) - 1) / 4) := by rfl

/-- Joint probability density function of `eGinOE` on `N × N` real matrices (Eq. 2.2):
`P_{eGinOE}(X) = C_{N,τ}⁻¹ exp(-(2(1 - τ²))⁻¹ Tr(X Xᵀ - τ X²))`. -/
def eGinOEPDF (N : ℕ) (τ : ℝ) (X : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (eGinOENormConst N τ)⁻¹ *
    Real.exp (-(2 * (1 - τ ^ 2))⁻¹ * ((X * Xᵀ).trace - τ * (X * X).trace))

/-- Definitional expansion of `eGinOEPDF`. -/
theorem eGinOEPDF_def (N : ℕ) (τ : ℝ) (X : Matrix (Fin N) (Fin N) ℝ) :
    eGinOEPDF N τ X = (eGinOENormConst N τ)⁻¹ *
      Real.exp (-(2 * (1 - τ ^ 2))⁻¹ * ((X * Xᵀ).trace - τ * (X * X).trace)) := by rfl

/-- Positivity of `eGinOEPDF` for `τ ∈ (-1, 1)`. -/
theorem eGinOEPDF_pos {N : ℕ} {τ : ℝ} (hτ : |τ| < 1) (X : Matrix (Fin N) (Fin N) ℝ) :
    0 < eGinOEPDF N τ X := by
  rw [eGinOEPDF_def, eGinOENormConst_def]
  have h1 : 0 < 1 + τ := by linarith [(abs_lt.mp hτ).1]
  have h2 : 0 < 1 - τ := by linarith [(abs_lt.mp hτ).2]
  positivity

/-! ### Scaled Probabilists' Hermite Polynomials `h_k(z, τ) = τ^{k/2} He_k(z / √τ)` -/

/-- Scaled probabilists' Hermite polynomial `h_k(z, τ) = τ^{k/2} He_k(z / √τ)`, defined smoothly
for all `τ : ℝ` (including `τ = 0`, where `h_k(z, 0) = z^k`) by the three-term recurrence
`h_{k+2}(z, τ) = z h_{k+1}(z, τ) - (k + 1) τ h_k(z, τ)`. -/
def scaledHermite : ℕ → ℂ → ℝ → ℂ
  | 0, _, _ => 1
  | 1, z, _ => z
  | k + 2, z, τ =>
      z * scaledHermite (k + 1) z τ - ((k + 1 : ℕ) : ℂ) * (τ : ℂ) * scaledHermite k z τ

@[simp] theorem scaledHermite_zero (z : ℂ) (τ : ℝ) : scaledHermite 0 z τ = 1 := by rfl
@[simp] theorem scaledHermite_one (z : ℂ) (τ : ℝ) : scaledHermite 1 z τ = z := by rfl

theorem scaledHermite_add_two (k : ℕ) (z : ℂ) (τ : ℝ) :
    scaledHermite (k + 2) z τ =
      z * scaledHermite (k + 1) z τ - ((k + 1 : ℕ) : ℂ) * (τ : ℂ) * scaledHermite k z τ := by rfl

/-- At `τ = 0` (classical Ginibre limit), `scaledHermite k z 0 = z ^ k`. -/
@[simp] theorem scaledHermite_zero_tau (k : ℕ) (z : ℂ) :
    scaledHermite k z 0 = z ^ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [scaledHermite_add_two, ih (m + 1) (by omega)]
      simp [pow_succ']

/-- Complex conjugation commutes with `scaledHermite`. -/
theorem scaledHermite_conj (k : ℕ) (z : ℂ) (τ : ℝ) :
    scaledHermite k (starRingEnd ℂ z) τ = starRingEnd ℂ (scaledHermite k z τ) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [scaledHermite_add_two, scaledHermite_add_two, ih (m + 1) (by omega), ih m (by omega)]
      simp [map_sub, map_mul]

/-- Exact equivalence `h_k(z, τ) = (√τ)^k He_k(z / √τ)` for `0 < τ`. -/
theorem scaledHermite_eq_sqrt_pow_mul_hermite (k : ℕ) (z : ℂ) {τ : ℝ} (hτ : 0 < τ) :
    scaledHermite k z τ =
      ((Real.sqrt τ : ℂ) ^ k) *
        Polynomial.aeval (z / (Real.sqrt τ : ℂ)) (Polynomial.hermite k) := by
  have hs_ne : (Real.sqrt τ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
  have hs_sq : (Real.sqrt τ : ℂ) ^ 2 = (τ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hτ.le]
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Polynomial.hermite_zero]
    | 1 =>
      simp only [scaledHermite_one, pow_one, Polynomial.hermite_one, Polynomial.aeval_X]
      exact (mul_div_cancel₀ z hs_ne).symm
    | m + 2 =>
      rw [scaledHermite_add_two, ih (m + 1) (by omega), ih m (by omega),
        Polynomial.hermite_add_two, map_sub, map_mul, Polynomial.aeval_X,
        map_nsmul, nsmul_eq_mul]
      push_cast
      have h1 : (Real.sqrt τ : ℂ) ^ (m + 2) * (z / (Real.sqrt τ : ℂ)) =
          z * (Real.sqrt τ : ℂ) ^ (m + 1) := by
        rw [pow_succ]
        field_simp [hs_ne]
      have h2 : (Real.sqrt τ : ℂ) ^ (m + 2) = (τ : ℂ) * (Real.sqrt τ : ℂ) ^ m := by
        rw [pow_add, hs_sq]; ring
      calc
        z * ((Real.sqrt τ : ℂ) ^ (m + 1) *
            Polynomial.aeval (z / (Real.sqrt τ : ℂ)) (Polynomial.hermite (m + 1))) -
          ((m : ℂ) + 1) * (τ : ℂ) * ((Real.sqrt τ : ℂ) ^ m *
            Polynomial.aeval (z / (Real.sqrt τ : ℂ)) (Polynomial.hermite m))
            = (Real.sqrt τ : ℂ) ^ (m + 2) * (z / (Real.sqrt τ : ℂ)) *
                Polynomial.aeval (z / (Real.sqrt τ : ℂ)) (Polynomial.hermite (m + 1)) -
              (Real.sqrt τ : ℂ) ^ (m + 2) * (((m : ℂ) + 1) *
                Polynomial.aeval (z / (Real.sqrt τ : ℂ)) (Polynomial.hermite m)) := by
              rw [h1, h2]; ring
        _ = _ := by ring

/-- Exact identity `h_k(z, τ) h_k(z̄, τ) = ‖h_k(z, τ)‖²`. -/
theorem scaledHermite_mul_conj (k : ℕ) (z : ℂ) (τ : ℝ) :
    scaledHermite k z τ * scaledHermite k (starRingEnd ℂ z) τ =
      ((‖scaledHermite k z τ‖ ^ 2 : ℝ) : ℂ) := by
  rw [scaledHermite_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Finite-`N` Spectral Densities and Mean Self-Overlaps (Eqs. 2.3–2.10) -/

/-- The finite-`N` eGinUE Hermite sum `S_N(z, τ) = ∑_{k=0}^{N-1} ‖h_k(z, τ)‖² / k!`. -/
def sumUE (N : ℕ) (z : ℂ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)

theorem sumUE_def (N : ℕ) (z : ℂ) (τ : ℝ) :
    sumUE N z τ = ∑ k ∈ Finset.range N, ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ) := by rfl

@[simp] theorem sumUE_zero (z : ℂ) (τ : ℝ) : sumUE 0 z τ = 0 := by
  simp [sumUE_def]

theorem sumUE_nonneg (N : ℕ) (z : ℂ) (τ : ℝ) : 0 ≤ sumUE N z τ := by
  rw [sumUE_def]
  exact Finset.sum_nonneg fun k _ => by positivity

theorem sumUE_pos {N : ℕ} (hN : 1 ≤ N) (z : ℂ) (τ : ℝ) : 0 < sumUE N z τ := by
  rw [sumUE_def]
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have hterm : (0 : ℝ) < ‖scaledHermite 0 z τ‖ ^ 2 / ((0 : ℕ).factorial : ℝ) := by simp
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun k => ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ))
      (fun k _ => by positivity) h0)

/-- The exponential-and-normalizing prefactor of `ρ_N^{(eGinUE,c)}(z)` (Eq. 2.3):
`(π √(1 - τ²))⁻¹ exp(-(|z|² - τ Re(z²)) / (1 - τ²))`. -/
def prefactorUE (τ : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * Real.sqrt (1 - τ ^ 2))⁻¹ *
    Real.exp (-((‖z‖ ^ 2 - τ * (z ^ 2).re) / (1 - τ ^ 2)))

theorem prefactorUE_def (τ : ℝ) (z : ℂ) :
    prefactorUE τ z = (Real.pi * Real.sqrt (1 - τ ^ 2))⁻¹ *
      Real.exp (-((‖z‖ ^ 2 - τ * (z ^ 2).re) / (1 - τ ^ 2))) := by rfl

/-- Equivalent Cartesian form of the `eGinUE` exponent:
`(|z|² - τ Re(z²)) / (1 - τ²) = Re(z)² / (1 + τ) + Im(z)² / (1 - τ)`. -/
theorem ue_exponent_eq {τ : ℝ} (hτ : |τ| < 1) (z : ℂ) :
    (‖z‖ ^ 2 - τ * (z ^ 2).re) / (1 - τ ^ 2) =
      z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ) := by
  have h1 : 1 + τ ≠ 0 := by linarith [(abs_lt.mp hτ).1]
  have h2 : 1 - τ ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  have h3 : 1 - τ ^ 2 ≠ 0 := by
    have hfac : 1 - τ ^ 2 = (1 - τ) * (1 + τ) := by ring
    rw [hfac]; exact mul_ne_zero h2 h1
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [hnorm, hre]
  field_simp [h1, h2, h3]
  ring

theorem prefactorUE_pos {τ : ℝ} (hτ : |τ| < 1) (z : ℂ) : 0 < prefactorUE τ z := by
  rw [prefactorUE_def]
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  positivity

/-- Finite-`N` complex eigenvalue spectral density `ρ_N^{(eGinUE,c)}(z)` (Eq. 2.3). -/
def rhoEGinUE (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  prefactorUE τ z * sumUE N z τ

theorem rhoEGinUE_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    rhoEGinUE N τ z = prefactorUE τ z * sumUE N z τ := by rfl

theorem rhoEGinUE_pos {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : |τ| < 1) (z : ℂ) :
    0 < rhoEGinUE N τ z :=
  mul_pos (prefactorUE_pos hτ z) (sumUE_pos hN z τ)

/-- Auxiliary sum `R_N(z, τ)` for the `eGinUE` self-overlap (Eq. 2.8). -/
def auxRN (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  prefactorUE τ z *
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)

theorem auxRN_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    auxRN N τ z = prefactorUE τ z *
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ) := by
  rfl

/-- Finite-`N` mean eigenvector self-overlap `O_N^{(eGinUE,c)}(z)` (Eq. 2.7). -/
def overlapEGinUE (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  rhoEGinUE N τ z +
    (1 - τ ^ 2) * (rhoEGinUE (N - 1) τ z + ((N - 2 : ℕ) : ℝ) * rhoEGinUE (N - 2) τ z -
      if 3 ≤ N then auxRN (N - 3) τ z else 0)

theorem overlapEGinUE_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    overlapEGinUE N τ z = rhoEGinUE N τ z +
      (1 - τ ^ 2) * (rhoEGinUE (N - 1) τ z + ((N - 2 : ℕ) : ℝ) * rhoEGinUE (N - 2) τ z -
        if 3 ≤ N then auxRN (N - 3) τ z else 0) := by rfl

/-- Finite-`N` mean conditional self-overlap `E_N^{(eGinUE,c)}(z) = O_N / ρ_N` (Eq. 1.4). -/
def condOverlapEGinUE (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  overlapEGinUE N τ z / rhoEGinUE N τ z

theorem condOverlapEGinUE_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    condOverlapEGinUE N τ z = overlapEGinUE N τ z / rhoEGinUE N τ z := by rfl

/-- **Exact Abel-summation identity** for `O_N^{(eGinUE,c)}(z)` (`N ≥ 2`):
`O_N^{(eGinUE,c)}(z) = ρ_N^{(eGinUE,c)}(z) + (1 - τ²) ∑_{m=1}^{N-1} ρ_m^{(eGinUE,c)}(z)`. -/
theorem overlapEGinUE_eq_sum_rhoEGinUE {N : ℕ} (hN : 2 ≤ N) (τ : ℝ) (z : ℂ) :
    overlapEGinUE N τ z =
      rhoEGinUE N τ z + (1 - τ ^ 2) * ∑ m ∈ Finset.Ico 1 N, rhoEGinUE m τ z := by
  have habel : ∀ M : ℕ,
      (M : ℝ) * sumUE M z τ -
        (if 1 ≤ M then
          ∑ k ∈ Finset.range M, (k : ℝ) * ‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)
        else 0) =
      ∑ m ∈ Finset.Ico 1 (M + 1), sumUE m z τ := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hrange : Finset.Ico 1 (M + 2) = insert (M + 1) (Finset.Ico 1 (M + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hpos : 1 ≤ M + 1 := Nat.succ_pos M
      simp only [hpos, ↓reduceIte]
      rw [Finset.sum_range_succ]
      have hstep : sumUE (M + 1) z τ =
          sumUE M z τ + ‖scaledHermite M z τ‖ ^ 2 / (M.factorial : ℝ) := by
        simp [sumUE_def, Finset.sum_range_succ]
      by_cases hM : 1 ≤ M
      · simp only [hM, ↓reduceIte] at ih
        rw [← ih, hstep]
        push_cast
        ring
      · have hM0 : M = 0 := by omega
        subst hM0
        simp [sumUE_def]
  rw [overlapEGinUE_def]
  have hIco : Finset.Ico 1 N = insert (N - 1) (Finset.Ico 1 (N - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)]
  congr 1
  congr 1
  have hM : N - 1 = (N - 2) + 1 := by omega
  have hsum : ∑ m ∈ Finset.Ico 1 (N - 1), rhoEGinUE m τ z =
      prefactorUE τ z * ∑ m ∈ Finset.Ico 1 (N - 2 + 1), sumUE m z τ := by
    rw [← hM, Finset.mul_sum]
    rfl
  rw [hsum, ← habel (N - 2), rhoEGinUE_def (N - 2), auxRN_def]
  by_cases h3 : 3 ≤ N
  · have h1 : 1 ≤ N - 2 := by omega
    have h2 : N - 3 + 1 = N - 2 := by omega
    simp only [h3, h1, h2, ↓reduceIte]
    ring
  · have hN2 : N = 2 := by omega
    subst hN2
    simp

/-- Auxiliary term `p_k(z, τ) = ∑_{j=0}^k τ^{k-j} ‖h_j(z, τ)‖² / j!` entering `P_N` and `T_N`. -/
def auxTermP (k : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), τ ^ (k - j) * (‖scaledHermite j z τ‖ ^ 2 / (j.factorial : ℝ))

theorem auxTermP_def (k : ℕ) (τ : ℝ) (z : ℂ) :
    auxTermP k τ z =
      ∑ j ∈ Finset.range (k + 1),
        τ ^ (k - j) * (‖scaledHermite j z τ‖ ^ 2 / (j.factorial : ℝ)) := by rfl

@[simp] theorem auxTermP_zero (τ : ℝ) (z : ℂ) : auxTermP 0 τ z = 1 := by
  simp [auxTermP_def]

/-- Exact recurrence `p_{k+1} = ‖h_{k+1}‖² / (k+1)! + τ p_k`. -/
theorem auxTermP_succ (k : ℕ) (τ : ℝ) (z : ℂ) :
    auxTermP (k + 1) τ z =
      ‖scaledHermite (k + 1) z τ‖ ^ 2 / ((k + 1).factorial : ℝ) + τ * auxTermP k τ z := by
  rw [auxTermP_def (k + 1), Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    auxTermP_def k, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - j = (k - j) + 1 := by omega
  rw [hsub, pow_succ']
  ring

theorem auxTermP_nonneg (k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (z : ℂ) : 0 ≤ auxTermP k τ z := by
  rw [auxTermP_def]
  exact Finset.sum_nonneg fun j _ => by positivity

/-- Exact equivalence with the divided-difference summand in Eq. (2.5) for `z.im ≠ 0`:
`(1 / (z̄ - z)) (1 / k!) (h_{k+1}(z̄) h_k(z) - h_{k+1}(z) h_k(z̄)) = auxTermP k τ z`. -/
theorem auxTermP_eq_divided_diff (k : ℕ) (τ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ((auxTermP k τ z : ℝ) : ℂ) =
      (starRingEnd ℂ z - z)⁻¹ * ((k.factorial : ℂ)⁻¹ *
        (scaledHermite (k + 1) (starRingEnd ℂ z) τ * scaledHermite k z τ -
          scaledHermite (k + 1) z τ * scaledHermite k (starRingEnd ℂ z) τ)) := by
  have hdiff : starRingEnd ℂ z - z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    exact hz (by linarith)
  induction k with
  | zero =>
    simp only [auxTermP_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      scaledHermite_zero, mul_one, Complex.ofReal_one]
    exact (inv_mul_cancel₀ hdiff).symm
  | succ k ih =>
    rw [auxTermP_succ, Complex.ofReal_add, Complex.ofReal_mul, ih, Complex.ofReal_div,
      Complex.ofReal_natCast, ← scaledHermite_mul_conj]
    rw [scaledHermite_add_two k (starRingEnd ℂ z) τ, scaledHermite_add_two k z τ]
    have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfac]
    field_simp [hdiff, hfac_ne, hk1_ne]
    ring

/-- The auxiliary polynomial sum `P_N(z, τ)` of Eq. (2.5) (defined smoothly for all `z ∈ ℂ` via
`auxTermP`, and proved equal to Eq. (2.5) for `z.im ≠ 0`). -/
def auxPN (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), auxTermP k τ z

theorem auxPN_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    auxPN N τ z = ∑ k ∈ Finset.range (N + 1), auxTermP k τ z := by rfl

theorem auxPN_nonneg (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (z : ℂ) : 0 ≤ auxPN N τ z := by
  rw [auxPN_def]
  exact Finset.sum_nonneg fun k _ => auxTermP_nonneg k hτ z

theorem auxPN_pos (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (z : ℂ) : 0 < auxPN N τ z := by
  rw [auxPN_def]
  have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  have hval : (0 : ℝ) < auxTermP 0 τ z := by simp
  exact lt_of_lt_of_le hval
    (Finset.single_le_sum (f := fun k => auxTermP k τ z)
      (fun k _ => auxTermP_nonneg k hτ z) h0)

/-- Exact match between `auxPN N τ z` and Eq. (2.5) for `z.im ≠ 0`. -/
theorem auxPN_eq_eq25 (N : ℕ) (τ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ((auxPN N τ z : ℝ) : ℂ) =
      (starRingEnd ℂ z - z)⁻¹ * ∑ k ∈ Finset.range (N + 1),
        (k.factorial : ℂ)⁻¹ *
          (scaledHermite (k + 1) (starRingEnd ℂ z) τ * scaledHermite k z τ -
            scaledHermite (k + 1) z τ * scaledHermite k (starRingEnd ℂ z) τ) := by
  rw [auxPN_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => auxTermP_eq_divided_diff k τ hz

/-- **Exact geometric-sum representation** of `P_M(z, τ)` in terms of `sumUE`:
`P_M(z, τ) = ∑_{m=1}^{M+1} τ^{M + 1 - m} S_m(z, τ)`. -/
theorem auxPN_eq_geometric_sum_sumUE (M : ℕ) (τ : ℝ) (z : ℂ) :
    auxPN M τ z = ∑ m ∈ Finset.Ico 1 (M + 2), τ ^ (M + 1 - m) * sumUE m z τ := by
  induction M with
  | zero =>
    simp [auxPN_def, sumUE_def]
  | succ M ih =>
    have hPN : auxPN (M + 1) τ z = sumUE (M + 2) z τ + τ * auxPN M τ z := by
      have hrec : ∀ k, auxTermP (k + 1) τ z =
          ‖scaledHermite (k + 1) z τ‖ ^ 2 / ((k + 1).factorial : ℝ) + τ * auxTermP k τ z :=
        fun k => auxTermP_succ k τ z
      have hS : sumUE (M + 2) z τ =
          (∑ k ∈ Finset.range (M + 1),
            ‖scaledHermite (k + 1) z τ‖ ^ 2 / ((k + 1).factorial : ℝ)) + 1 := by
        rw [sumUE_def (M + 2), Finset.sum_range_succ']
        simp
      rw [auxPN_def (M + 1), Finset.sum_range_succ', auxTermP_zero]
      simp_rw [hrec]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← auxPN_def M, hS]
      ring
    rw [hPN, ih, Finset.mul_sum]
    have hIco : Finset.Ico 1 (M + 3) = insert (M + 2) (Finset.Ico 1 (M + 2)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ M + 1 := by
      have := (Finset.mem_Ico.mp hm).2; omega
    have hsub : M + 2 - m = (M + 1 - m) + 1 := by omega
    rw [hsub, pow_succ']
    ring

/-- Auxiliary sum `T_N(z, τ)` of Eq. (2.10). -/
def auxTN (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (k : ℝ) * auxTermP k τ z

theorem auxTN_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    auxTN N τ z = ∑ k ∈ Finset.range (N + 1), (k : ℝ) * auxTermP k τ z := by rfl

/-- Exact match between `auxTN N τ z` and Eq. (2.10) for `z.im ≠ 0`. -/
theorem auxTN_eq_eq210 (N : ℕ) (τ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ((auxTN N τ z : ℝ) : ℂ) =
      (starRingEnd ℂ z - z)⁻¹ * ∑ k ∈ Finset.range (N + 1),
        ((k : ℂ) / (k.factorial : ℂ)) *
          (scaledHermite (k + 1) (starRingEnd ℂ z) τ * scaledHermite k z τ -
            scaledHermite (k + 1) z τ * scaledHermite k (starRingEnd ℂ z) τ) := by
  rw [auxTN_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, auxTermP_eq_divided_diff k τ hz]
  ring

/-- The prefactor of `ρ_N^{(eGinOE,c)}(z)` (Eq. 2.4, with `|Im(z)|` so it is nonnegative and
conjugation-symmetric across `Im(z) > 0` and `Im(z) < 0`; agrees identically with literal Eq. 2.4
whenever `0 ≤ z.im`). -/
def prefactorRhoOE (τ : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (|z.im| / (1 + τ)) *
    Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) *
    TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|)

theorem prefactorRhoOE_def (τ : ℝ) (z : ℂ) :
    prefactorRhoOE τ z =
      Real.sqrt (2 / Real.pi) * (|z.im| / (1 + τ)) *
        Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) *
        TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) := by rfl

theorem prefactorRhoOE_pos {τ : ℝ} (hτ : |τ| < 1) {z : ℂ} (hz : z.im ≠ 0) :
    0 < prefactorRhoOE τ z := by
  rw [prefactorRhoOE_def]
  have h1 : 0 < 1 + τ := by linarith [(abs_lt.mp hτ).1]
  have h2 : 0 < |z.im| := abs_pos.mpr hz
  have h3 : 0 < TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) :=
    TauCeti.Real.erfc_pos _
  positivity

/-- Finite-`N` complex eigenvalue spectral density `ρ_N^{(eGinOE,c)}(z)` (Eq. 2.4 with `|Im(z)|`,
for `N ≥ 2`). -/
def rhoEGinOE (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  if 2 ≤ N then prefactorRhoOE τ z * auxPN (N - 2) τ z else 0

theorem rhoEGinOE_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    rhoEGinOE N τ z = if 2 ≤ N then prefactorRhoOE τ z * auxPN (N - 2) τ z else 0 := by rfl

theorem rhoEGinOE_of_two_le {N : ℕ} (hN : 2 ≤ N) (τ : ℝ) (z : ℂ) :
    rhoEGinOE N τ z = prefactorRhoOE τ z * auxPN (N - 2) τ z := by
  simp [rhoEGinOE_def, hN]

/-- The literal signed formula written in Eq. (2.4) of `arXiv:2405.02103v2`, with `z.im` in place
of `|z.im|` in front of `erfc` (equals `rhoEGinOE` for `0 ≤ z.im`, and is strictly negative for
`z.im < 0`; see `README.md#formalization-notes`). -/
def rhoEGinOELiteral (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  if 2 ≤ N then
    Real.sqrt (2 / Real.pi) * (z.im / (1 + τ)) *
      Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) *
      TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) *
      auxPN (N - 2) τ z
  else 0

theorem rhoEGinOELiteral_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    rhoEGinOELiteral N τ z =
      if 2 ≤ N then
        Real.sqrt (2 / Real.pi) * (z.im / (1 + τ)) *
          Real.exp ((z.im ^ 2 - z.re ^ 2) / (1 + τ)) *
          TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|) *
          auxPN (N - 2) τ z
      else 0 := by rfl

theorem rhoEGinOELiteral_eq_of_nonneg (N : ℕ) (τ : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    rhoEGinOELiteral N τ z = rhoEGinOE N τ z := by
  simp only [rhoEGinOELiteral_def, rhoEGinOE_def, prefactorRhoOE_def, abs_of_nonneg hz]

/-- Prefactor of `O_N^{(eGinOE,c)}(z)` (first line of Eq. 2.9). -/
def prefactorOverlapOE (τ : ℝ) (z : ℂ) : ℝ :=
  Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) *
    Real.exp (-(z.re ^ 2 / (1 + τ)) - z.im ^ 2 / (1 - τ)) *
    (1 + Real.sqrt (Real.pi * (1 - τ ^ 2) / 2) *
      Real.exp (2 * z.im ^ 2 / (1 - τ ^ 2)) * (2 * |z.im|)⁻¹ *
      TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|))

theorem prefactorOverlapOE_def (τ : ℝ) (z : ℂ) :
    prefactorOverlapOE τ z =
      Real.pi⁻¹ * Real.sqrt ((1 - τ) / (1 + τ)) *
        Real.exp (-(z.re ^ 2 / (1 + τ)) - z.im ^ 2 / (1 - τ)) *
        (1 + Real.sqrt (Real.pi * (1 - τ ^ 2) / 2) *
          Real.exp (2 * z.im ^ 2 / (1 - τ ^ 2)) * (2 * |z.im|)⁻¹ *
          TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * |z.im|)) := by rfl

/-- Finite-`N` mean eigenvector self-overlap `O_N^{(eGinOE,c)}(z)` (Eq. 2.9, for `N ≥ 4`). -/
def overlapEGinOE (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  if 4 ≤ N then
    prefactorOverlapOE τ z *
      (auxPN (N - 2) τ z +
        (1 - τ ^ 2) * (auxPN (N - 3) τ z + ((N - 3 : ℕ) : ℝ) * auxPN (N - 4) τ z -
          auxTN (N - 4) τ z))
  else 0

theorem overlapEGinOE_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    overlapEGinOE N τ z =
      if 4 ≤ N then
        prefactorOverlapOE τ z *
          (auxPN (N - 2) τ z +
            (1 - τ ^ 2) * (auxPN (N - 3) τ z + ((N - 3 : ℕ) : ℝ) * auxPN (N - 4) τ z -
              auxTN (N - 4) τ z))
      else 0 := by rfl

/-- Finite-`N` mean conditional self-overlap `E_N^{(eGinOE,c)}(z) = O_N / ρ_N` (Eq. 1.4). -/
def condOverlapEGinOE (N : ℕ) (τ : ℝ) (z : ℂ) : ℝ :=
  overlapEGinOE N τ z / rhoEGinOE N τ z

theorem condOverlapEGinOE_def (N : ℕ) (τ : ℝ) (z : ℂ) :
    condOverlapEGinOE N τ z = overlapEGinOE N τ z / rhoEGinOE N τ z := by rfl

/-- **Exact Abel-summation identity** for the bracket in `O_N^{(eGinOE,c)}(z)` (`N ≥ 4`):
`P_{N-3} + (N - 3) P_{N-4} - T_{N-4} = ∑_{m=0}^{N-3} P_m`. -/
theorem overlapEGinOE_bracket_eq {N : ℕ} (hN : 4 ≤ N) (τ : ℝ) (z : ℂ) :
    auxPN (N - 3) τ z + ((N - 3 : ℕ) : ℝ) * auxPN (N - 4) τ z - auxTN (N - 4) τ z =
      ∑ m ∈ Finset.range (N - 2), auxPN m τ z := by
  have habel : ∀ M : ℕ,
      ((M + 1 : ℕ) : ℝ) * auxPN M τ z - auxTN M τ z =
        ∑ m ∈ Finset.range (M + 1), auxPN m τ z := by
    intro M
    induction M with
    | zero =>
      simp [auxPN_def, auxTN_def]
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hP : auxPN (M + 1) τ z = auxPN M τ z + auxTermP (M + 1) τ z := by
        simp [auxPN_def, Finset.sum_range_succ]
      have hT : auxTN (M + 1) τ z =
          auxTN M τ z + ((M + 1 : ℕ) : ℝ) * auxTermP (M + 1) τ z := by
        simp [auxTN_def, Finset.sum_range_succ]
      rw [hP, hT]
      push_cast
      ring
  have h1 : N - 2 = (N - 3) + 1 := by omega
  have h2 : N - 3 = (N - 4) + 1 := by omega
  rw [h1, Finset.sum_range_succ, h2, ← habel (N - 4), ← h2]
  ring

theorem overlapEGinOE_eq_sum_auxPN {N : ℕ} (hN : 4 ≤ N) (τ : ℝ) (z : ℂ) :
    overlapEGinOE N τ z =
      prefactorOverlapOE τ z *
        (auxPN (N - 2) τ z + (1 - τ ^ 2) * ∑ m ∈ Finset.range (N - 2), auxPN m τ z) := by
  rw [overlapEGinOE_def]
  simp only [hN, ↓reduceIte, overlapEGinOE_bracket_eq hN]

/-! ### Section 2.2.1: Strong Non-Hermiticity (SNH) Edge Scaling and Limits -/

/-- Elliptic edge normal factor `D(τ, θ) = √(1 + τ² - 2 τ cos(2θ))` (Eq. 2.12). -/
def snhNormFactor (τ θ : ℝ) : ℝ :=
  Real.sqrt (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ))

theorem snhNormFactor_def (τ θ : ℝ) :
    snhNormFactor τ θ = Real.sqrt (1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) := by rfl

/-- Exact trigonometric identity
`1 + τ² - 2 τ cos(2θ) = (1 - τ)² cos² θ + (1 + τ)² sin² θ`. -/
theorem snhNormFactor_sq_eq (τ θ : ℝ) :
    1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ) =
      (1 - τ) ^ 2 * Real.cos θ ^ 2 + (1 + τ) ^ 2 * Real.sin θ ^ 2 := by
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [two_mul, Real.cos_add]; ring
  have hpyth : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hcos]
  nlinarith

theorem snhNormFactor_pos {τ : ℝ} (hτ : |τ| < 1) (θ : ℝ) : 0 < snhNormFactor τ θ := by
  rw [snhNormFactor_def]
  apply Real.sqrt_pos.mpr
  rw [snhNormFactor_sq_eq]
  have h1 : 0 < (1 - τ) ^ 2 := sq_pos_of_pos (by linarith [(abs_lt.mp hτ).2])
  have h2 : 0 < (1 + τ) ^ 2 := sq_pos_of_pos (by linarith [(abs_lt.mp hτ).1])
  have hpyth : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hm : 0 < min ((1 - τ) ^ 2) ((1 + τ) ^ 2) := lt_min h1 h2
  calc
    0 < min ((1 - τ) ^ 2) ((1 + τ) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      rw [hpyth, mul_one]; exact hm
    _ = min ((1 - τ) ^ 2) ((1 + τ) ^ 2) * Real.cos θ ^ 2 +
          min ((1 - τ) ^ 2) ((1 + τ) ^ 2) * Real.sin θ ^ 2 := by ring
    _ ≤ (1 - τ) ^ 2 * Real.cos θ ^ 2 + (1 + τ) ^ 2 * Real.sin θ ^ 2 := by
      gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _

theorem snhNormFactor_sq (τ θ : ℝ) :
    snhNormFactor τ θ ^ 2 = 1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ) := by
  rw [snhNormFactor_def, Real.sq_sqrt]
  rw [snhNormFactor_sq_eq]
  positivity

/-- Real boundary coordinate `x_e(τ, θ) = (1 + τ) cos θ` (Eq. 2.13). -/
def snhEdgeXe (τ θ : ℝ) : ℝ := (1 + τ) * Real.cos θ

/-- Imaginary boundary coordinate `y_e(τ, θ) = (1 - τ) sin θ` (Eq. 2.13). -/
def snhEdgeYe (τ θ : ℝ) : ℝ := (1 - τ) * Real.sin θ

/-- Real normal perturbation `w_x(τ, θ, η) = η (1 - τ) cos θ / D(τ, θ)` (Eq. 2.13). -/
def snhEdgeWx (τ θ η : ℝ) : ℝ := η * (1 - τ) * Real.cos θ / snhNormFactor τ θ

/-- Imaginary normal perturbation `w_y(τ, θ, η) = η (1 + τ) sin θ / D(τ, θ)` (Eq. 2.13). -/
def snhEdgeWy (τ θ η : ℝ) : ℝ := η * (1 + τ) * Real.sin θ / snhNormFactor τ θ

/-- SNH edge-scaled complex point
`z_N(τ, θ, η) = (√N x_e + w_x) + i (√N y_e + w_y)` (Eq. 2.13). -/
def snhEdgePoint (N : ℕ) (τ θ η : ℝ) : ℂ :=
  ⟨Real.sqrt (N : ℝ) * snhEdgeXe τ θ + snhEdgeWx τ θ η,
   Real.sqrt (N : ℝ) * snhEdgeYe τ θ + snhEdgeWy τ θ η⟩

theorem snhEdgePoint_re (N : ℕ) (τ θ η : ℝ) :
    (snhEdgePoint N τ θ η).re =
      Real.sqrt (N : ℝ) * ((1 + τ) * Real.cos θ) +
        η * (1 - τ) * Real.cos θ / snhNormFactor τ θ := by rfl

theorem snhEdgePoint_im (N : ℕ) (τ θ η : ℝ) :
    (snhEdgePoint N τ θ η).im =
      Real.sqrt (N : ℝ) * ((1 - τ) * Real.sin θ) +
        η * (1 + τ) * Real.sin θ / snhNormFactor τ θ := by rfl

/-- Universal SNH edge limiting spectral density (Eqs. 2.14–2.15):
`ρ_{SNH,edge}(η) = (2π (1 - τ²))⁻¹ erfc(√(2 / (1 - τ²)) η)`. -/
def rhoSNHEdge (τ η : ℝ) : ℝ :=
  (2 * Real.pi * (1 - τ ^ 2))⁻¹ * TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * η)

theorem rhoSNHEdge_def (τ η : ℝ) :
    rhoSNHEdge τ η =
      (2 * Real.pi * (1 - τ ^ 2))⁻¹ *
        TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * η) := by rfl

theorem rhoSNHEdge_pos {τ : ℝ} (hτ : |τ| < 1) (η : ℝ) : 0 < rhoSNHEdge τ η := by
  rw [rhoSNHEdge_def]
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have h2 : 0 < TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * η) := TauCeti.Real.erfc_pos _
  positivity

/-- Universal SNH edge limiting mean self-overlap (Eqs. 2.17–2.18):
`O_{SNH,edge}(η, θ) = π⁻¹ √((1 + τ² - 2τ cos 2θ) / (1 - τ²))`
`  * [(2π)^{-1/2} exp(-2η² / (1 - τ²)) - (η / √(1 - τ²)) erfc(√(2 / (1 - τ²)) η)]`. -/
def overlapSNHEdge (τ θ η : ℝ) : ℝ :=
  Real.pi⁻¹ * Real.sqrt ((1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) / (1 - τ ^ 2)) *
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * η ^ 2) / (1 - τ ^ 2)) -
      (η / Real.sqrt (1 - τ ^ 2)) * TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * η))

theorem overlapSNHEdge_def (τ θ η : ℝ) :
    overlapSNHEdge τ θ η =
      Real.pi⁻¹ * Real.sqrt ((1 + τ ^ 2 - 2 * τ * Real.cos (2 * θ)) / (1 - τ ^ 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * η ^ 2) / (1 - τ ^ 2)) -
          (η / Real.sqrt (1 - τ ^ 2)) * TauCeti.Real.erfc (Real.sqrt (2 / (1 - τ ^ 2)) * η)) := by
  rfl

/-- Universal SNH edge mean weighted conditional self-overlap `Ẽ_{SNH,edge}(η̃)` (Eq. 2.19). -/
def weightedCondOverlapSNHEdge (ηTilde : ℝ) : ℝ :=
  (TauCeti.Real.erfc (Real.sqrt 2 * ηTilde))⁻¹ *
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * ηTilde ^ 2)) -
      ηTilde * TauCeti.Real.erfc (Real.sqrt 2 * ηTilde))

theorem weightedCondOverlapSNHEdge_def (ηTilde : ℝ) :
    weightedCondOverlapSNHEdge ηTilde =
      (TauCeti.Real.erfc (Real.sqrt 2 * ηTilde))⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * ηTilde ^ 2)) -
          ηTilde * TauCeti.Real.erfc (Real.sqrt 2 * ηTilde)) := by rfl

/-! ### Section 2.2.2: Weak Non-Hermiticity (WNH) Edge Scaling and Limits -/

/-- WNH ellipticity scaling `τ_N = 1 - κ / N` (Eq. 2.20). -/
def wnhTau (N : ℕ) (κ : ℝ) : ℝ :=
  1 - κ / (N : ℝ)

theorem wnhTau_def (N : ℕ) (κ : ℝ) : wnhTau N κ = 1 - κ / (N : ℝ) := by rfl

/-- WNH rightmost-edge complex scaling `z_N(x, y) = 2 √N + x N^{-1/6} + i y N^{-1/2}` (Eq. 2.21). -/
def wnhEdgePoint (N : ℕ) (x y : ℝ) : ℂ :=
  ⟨2 * Real.sqrt (N : ℝ) + x / (N : ℝ) ^ ((1 : ℝ) / 6),
   y / Real.sqrt (N : ℝ)⟩

theorem wnhEdgePoint_re (N : ℕ) (x y : ℝ) :
    (wnhEdgePoint N x y).re = 2 * Real.sqrt (N : ℝ) + x / (N : ℝ) ^ ((1 : ℝ) / 6) := by rfl

theorem wnhEdgePoint_im (N : ℕ) (x y : ℝ) :
    (wnhEdgePoint N x y).im = y / Real.sqrt (N : ℝ) := by rfl

/-- WNH edge limiting complex eigenvalue density for `eGinUE` (Eq. 2.22):
`(√(π κ))⁻¹ exp(-y² / κ) ∫_0^∞ Ai(x + t)² dt`. -/
def rhoWNHEdgeUE (κ x y : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
    ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) ^ 2

theorem rhoWNHEdgeUE_def (κ x y : ℝ) :
    rhoWNHEdgeUE κ x y =
      (Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
        ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) ^ 2 := by rfl

/-- WNH edge limiting complex eigenvalue density for `eGinOE` (Eq. 2.24):
`y erfc(y / √κ) ∫_0^∞ [Ai'(x + t)² - Ai(x + t) Ai''(x + t)] dt`. -/
def rhoWNHEdgeOE (κ x y : ℝ) : ℝ :=
  y * TauCeti.Real.erfc (y / Real.sqrt κ) *
    ∫ t in Set.Ioi (0 : ℝ),
      (deriv Real.airyAi (x + t) ^ 2 - Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t))

theorem rhoWNHEdgeOE_def (κ x y : ℝ) :
    rhoWNHEdgeOE κ x y =
      y * TauCeti.Real.erfc (y / Real.sqrt κ) *
        ∫ t in Set.Ioi (0 : ℝ),
          (deriv Real.airyAi (x + t) ^ 2 -
            Real.airyAi (x + t) * deriv (deriv Real.airyAi) (x + t)) := by rfl

/-- WNH edge limiting shifted conditional self-overlap for `eGinUE` (Eq. 2.26):
`(2 κ ∫_0^∞ t Ai(x + t)² dt) / (∫_0^∞ Ai(x + t)² dt)`. -/
def shiftedCondOverlapWNHEdgeUE (κ x : ℝ) : ℝ :=
  (2 * κ * ∫ t in Set.Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2) /
    ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) ^ 2

theorem shiftedCondOverlapWNHEdgeUE_def (κ x : ℝ) :
    shiftedCondOverlapWNHEdgeUE κ x =
      (2 * κ * ∫ t in Set.Ioi (0 : ℝ), t * Real.airyAi (x + t) ^ 2) /
        ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) ^ 2 := by rfl

/-- WNH edge limiting conditional self-overlap for `eGinOE` (Eq. 2.27):
`(y erfc(y / √κ))⁻¹ [√(κ / π) exp(-y² / κ) + (κ / (2 y)) erfc(y / √κ)]`. -/
def condOverlapWNHEdgeOE (κ y : ℝ) : ℝ :=
  (y * TauCeti.Real.erfc (y / Real.sqrt κ))⁻¹ *
    (Real.sqrt (κ / Real.pi) * Real.exp (-(y ^ 2 / κ)) +
      (κ / (2 * y)) * TauCeti.Real.erfc (y / Real.sqrt κ))

theorem condOverlapWNHEdgeOE_def (κ y : ℝ) :
    condOverlapWNHEdgeOE κ y =
      (y * TauCeti.Real.erfc (y / Real.sqrt κ))⁻¹ *
        (Real.sqrt (κ / Real.pi) * Real.exp (-(y ^ 2 / κ)) +
          (κ / (2 * y)) * TauCeti.Real.erfc (y / Real.sqrt κ)) := by rfl

end Papers.arxiv_2405_02103
