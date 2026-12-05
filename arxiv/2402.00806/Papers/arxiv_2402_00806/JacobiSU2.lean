module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. N. Makarov, K. A. Makarova, "Linearly
   coupled quantum harmonic oscillators and their quantum entanglement", arXiv:2402.00806 (v1),
   https://arxiv.org/abs/2402.00806. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi Polynomial Overlap Coefficients, SU(2) Representation, and Schmidt Modes

Formalizes the Jacobi-polynomial overlap coefficients, transition amplitudes, SU(2) symmetric
tensor representation, phase-invariant Schmidt mode probabilities, and diagonalization angle
composition identities for linearly coupled quantum harmonic oscillators.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_00806
open Finset

/-! ### Literal Paper Definitions -/

/-- Jacobi-polynomial overlap coefficient between Fock states and rotated eigenmodes. -/
def jacobiOverlap (n m k p : ℕ) (μ : ℝ) : ℝ :=
  μ ^ (k + n) * Real.sqrt ((Nat.factorial k * Nat.factorial p : ℕ) : ℝ) / ((1 + μ ^ 2) ^
    (((n + m : ℕ) : ℝ) / 2) * Real.sqrt ((Nat.factorial n * Nat.factorial m : ℕ) : ℝ)) *
    (Polynomial.jacobiPoly ℝ (-(1 + ((n + m : ℕ) : ℝ))) ((p : ℝ) - n) k).eval
      (-(2 + μ ^ 2) / μ ^ 2)
theorem jacobiOverlap_def : jacobiOverlap = fun n m k p μ ↦ μ ^ (k + n) *
    Real.sqrt ((Nat.factorial k * Nat.factorial p : ℕ) : ℝ) / ((1 + μ ^ 2) ^
      (((n + m : ℕ) : ℝ) / 2) * Real.sqrt ((Nat.factorial n * Nat.factorial m : ℕ) : ℝ)) *
    (Polynomial.jacobiPoly ℝ (-(1 + ((n + m : ℕ) : ℝ))) ((p : ℝ) - n) k).eval
      (-(2 + μ ^ 2) / μ ^ 2) := (rfl)
@[simp] theorem jacobiOverlap_apply (n m k p : ℕ) (μ : ℝ) : jacobiOverlap n m k p μ =
    μ ^ (k + n) * Real.sqrt ((Nat.factorial k * Nat.factorial p : ℕ) : ℝ) / ((1 + μ ^ 2) ^
      (((n + m : ℕ) : ℝ) / 2) * Real.sqrt ((Nat.factorial n * Nat.factorial m : ℕ) : ℝ)) *
    (Polynomial.jacobiPoly ℝ (-(1 + ((n + m : ℕ) : ℝ))) ((p : ℝ) - n) k).eval
      (-(2 + μ ^ 2) / μ ^ 2) := (rfl)

/-- Mixing parameter `μ` in terms of reflection coefficient `R` and phase `φ`. -/
def muParam (R φ : ℝ) : ℝ :=
  Real.sqrt (1 + (1 - R) / R * Real.cos φ ^ 2) - Real.cos φ * Real.sqrt ((1 - R) / R)
theorem muParam_def : muParam = fun R φ ↦
    Real.sqrt (1 + (1 - R) / R * Real.cos φ ^ 2) - Real.cos φ * Real.sqrt ((1 - R) / R) := (rfl)
@[simp] theorem muParam_apply (R φ : ℝ) : muParam R φ =
    Real.sqrt (1 + (1 - R) / R * Real.cos φ ^ 2) - Real.cos φ * Real.sqrt ((1 - R) / R) := (rfl)

/-- Mixing angle `arccos (√(1 - R) sin φ)`. -/
def thetaParam (R φ : ℝ) : ℝ := Real.arccos (Real.sqrt (1 - R) * Real.sin φ)
theorem thetaParam_def :
    thetaParam = fun R φ ↦ Real.arccos (Real.sqrt (1 - R) * Real.sin φ) := (rfl)
@[simp] theorem thetaParam_apply (R φ : ℝ) :
    thetaParam R φ = Real.arccos (Real.sqrt (1 - R) * Real.sin φ) := (rfl)

/-- Fock-state transition amplitude from initial excitation `(s₁, s₂)`. -/
def transitionCoeff (s₁ s₂ n m : ℕ) (R φ : ℝ) : ℂ := ∑ k ∈ range (s₁ + s₂ + 1),
  ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) (muParam R φ) *
      jacobiOverlap n m k (s₁ + s₂ - k) (muParam R φ) : ℝ) : ℂ) *
    Complex.exp (-(2 * (k : ℂ) * Complex.I * (thetaParam R φ : ℂ)))
theorem transitionCoeff_def : transitionCoeff = fun s₁ s₂ n m R φ ↦ ∑ k ∈ range (s₁ + s₂ + 1),
    ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) (muParam R φ) *
        jacobiOverlap n m k (s₁ + s₂ - k) (muParam R φ) : ℝ) : ℂ) *
      Complex.exp (-(2 * (k : ℂ) * Complex.I * (thetaParam R φ : ℂ))) := (rfl)
@[simp] theorem transitionCoeff_apply (s₁ s₂ n m : ℕ) (R φ : ℝ) : transitionCoeff s₁ s₂ n m R φ =
    ∑ k ∈ range (s₁ + s₂ + 1), ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) (muParam R φ) *
        jacobiOverlap n m k (s₁ + s₂ - k) (muParam R φ) : ℝ) : ℂ) *
      Complex.exp (-(2 * (k : ℂ) * Complex.I * (thetaParam R φ : ℂ))) := (rfl)

/-- Effective Rabi coupling frequency. -/
def rabiFreq (ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) : ℝ := Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) / ħ
theorem rabiFreq_def :
    rabiFreq = fun ħ A₁₂ A₂₁ B C ↦ Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) / ħ := (rfl)
@[simp] theorem rabiFreq_apply (ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) :
    rabiFreq ħ A₁₂ A₂₁ B C = Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) / ħ := (rfl)

/-- Dimensionless frequency detuning. -/
def detuningParam (ω₁ ω₂ Ω : ℝ) : ℝ := (ω₂ - ω₁) / Ω
theorem detuningParam_def : detuningParam = fun ω₁ ω₂ Ω ↦ (ω₂ - ω₁) / Ω := (rfl)
@[simp] theorem detuningParam_apply (ω₁ ω₂ Ω : ℝ) : detuningParam ω₁ ω₂ Ω = (ω₂ - ω₁) / Ω := (rfl)

/-- Time-dependent reflection coefficient. -/
def reflectionCoeff (Ω ε t : ℝ) : ℝ :=
  Real.sin (Ω * t / 2 * Real.sqrt (1 + ε ^ 2)) ^ 2 / (1 + ε ^ 2)
theorem reflectionCoeff_def : reflectionCoeff = fun Ω ε t ↦
    Real.sin (Ω * t / 2 * Real.sqrt (1 + ε ^ 2)) ^ 2 / (1 + ε ^ 2) := (rfl)
@[simp] theorem reflectionCoeff_apply (Ω ε t : ℝ) : reflectionCoeff Ω ε t =
    Real.sin (Ω * t / 2 * Real.sqrt (1 + ε ^ 2)) ^ 2 / (1 + ε ^ 2) := (rfl)

/-- Phase cosine `-ε √(R / (1 - R))`. -/
def phaseCos (ε R : ℝ) : ℝ := -ε * Real.sqrt (R / (1 - R))
theorem phaseCos_def : phaseCos = fun ε R ↦ -ε * Real.sqrt (R / (1 - R)) := (rfl)
@[simp] theorem phaseCos_apply (ε R : ℝ) : phaseCos ε R = -ε * Real.sqrt (R / (1 - R)) := (rfl)

/-- Two-angle overlap sum from diagonalization composition. -/
def appendixOverlapCoeff (s₁ s₂ k p : ℕ) (θ₁ θ₂ : ℝ) : ℂ := ∑ k₁ ∈ range (s₁ + s₂ + 1),
  (-Complex.I) ^ k₁ * ((jacobiOverlap s₁ s₂ k₁ (s₁ + s₂ - k₁) (Real.tan θ₁) : ℝ) : ℂ) *
    ((jacobiOverlap k p k₁ (s₁ + s₂ - k₁) (Real.tan θ₂) : ℝ) : ℂ)
theorem appendixOverlapCoeff_def : appendixOverlapCoeff = fun s₁ s₂ k p θ₁ θ₂ ↦
    ∑ k₁ ∈ range (s₁ + s₂ + 1), (-Complex.I) ^ k₁ *
      ((jacobiOverlap s₁ s₂ k₁ (s₁ + s₂ - k₁) (Real.tan θ₁) : ℝ) : ℂ) *
      ((jacobiOverlap k p k₁ (s₁ + s₂ - k₁) (Real.tan θ₂) : ℝ) : ℂ) := (rfl)
@[simp] theorem appendixOverlapCoeff_apply (s₁ s₂ k p : ℕ) (θ₁ θ₂ : ℝ) :
    appendixOverlapCoeff s₁ s₂ k p θ₁ θ₂ = ∑ k₁ ∈ range (s₁ + s₂ + 1), (-Complex.I) ^ k₁ *
      ((jacobiOverlap s₁ s₂ k₁ (s₁ + s₂ - k₁) (Real.tan θ₁) : ℝ) : ℂ) *
      ((jacobiOverlap k p k₁ (s₁ + s₂ - k₁) (Real.tan θ₂) : ℝ) : ℂ) := (rfl)

/-- Combined detuning parameter `ε₁ ε₂ / √(1 + ε₁² + ε₂²)`. -/
def appendixTotalDetuning (ε₁ ε₂ : ℝ) : ℝ := ε₁ * ε₂ / Real.sqrt (1 + ε₁ ^ 2 + ε₂ ^ 2)
theorem appendixTotalDetuning_def :
    appendixTotalDetuning = fun ε₁ ε₂ ↦ ε₁ * ε₂ / Real.sqrt (1 + ε₁ ^ 2 + ε₂ ^ 2) := (rfl)
@[simp] theorem appendixTotalDetuning_apply (ε₁ ε₂ : ℝ) :
    appendixTotalDetuning ε₁ ε₂ = ε₁ * ε₂ / Real.sqrt (1 + ε₁ ^ 2 + ε₂ ^ 2) := (rfl)

/-- The reflection coefficient lies in `[0, 1]`. -/
theorem reflectionCoeff_mem_Icc (Ω ε t : ℝ) :
    0 ≤ reflectionCoeff Ω ε t ∧ reflectionCoeff Ω ε t ≤ 1 := by
  rw [reflectionCoeff_apply]; refine ⟨div_nonneg (sq_nonneg _) (by positivity), ?_⟩
  rw [div_le_one (by positivity)]; exact (Real.sin_sq_le_one _).trans (by linarith [sq_nonneg ε])

/-- When `R ≤ 1 / (1 + ε²)` and `R < 1`, `|phaseCos ε R| ≤ 1`. -/
theorem phaseCos_mem_Icc {ε R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hbound : R ≤ 1 / (1 + ε ^ 2)) :
    |phaseCos ε R| ≤ 1 := by
  rw [phaseCos_apply, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
    ← sq_le_one_iff₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)), mul_pow, sq_abs,
    Real.sq_sqrt (div_nonneg hR0 (sub_nonneg.mpr hR1.le)), le_div_iff₀ (by positivity)] at *
  rw [mul_div_assoc', div_le_one (sub_pos.mpr hR1)]; linarith

/-- Compensated coupling (`A₁₂ = A₂₁` and `B = C`) yields zero Rabi frequency. -/
theorem rabiFreq_eq_zero_of_compensated (ħ : ℝ) {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂ = A₂₁) (hBC : B = C) :
    rabiFreq ħ A₁₂ A₂₁ B C = 0 := by
  rw [rabiFreq_apply, hA, hBC, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
    Real.sqrt_zero, zero_div]

/-- For `R ∈ (0, 1)`, `muParam R φ` is strictly positive. -/
theorem muParam_pos {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) : 0 < muParam R φ := by
  rw [muParam_apply]; have hq : 0 < (1 - R) / R := div_pos (sub_pos.mpr hR1) hR0
  have hlt : (Real.cos φ * Real.sqrt ((1 - R) / R)) ^ 2 < 1 + (1 - R) / R * Real.cos φ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le]; linarith
  linarith [le_abs_self (Real.cos φ * Real.sqrt ((1 - R) / R)),
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt :
      |Real.cos φ * Real.sqrt ((1 - R) / R)| < Real.sqrt (1 + (1 - R) / R * Real.cos φ ^ 2))]

/-! ### SU(2) Spin-`S/2` Symmetric Tensor Representation -/

/-- Bivariate homogeneous generating polynomial `(u₁₁ X₀ + u₁₂ X₁)^s₁ (v₁₁ X₀ + v₁₂ X₁)^s₂`. -/
def su2GenPoly (u₁₁ u₁₂ v₁₁ v₁₂ : ℂ) (s₁ s₂ : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.C u₁₁ * MvPolynomial.X 0 + MvPolynomial.C u₁₂ * MvPolynomial.X 1) ^ s₁ *
    (MvPolynomial.C v₁₁ * MvPolynomial.X 0 + MvPolynomial.C v₁₂ * MvPolynomial.X 1) ^ s₂
theorem su2GenPoly_def : su2GenPoly = fun u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ ↦ (MvPolynomial.C u₁₁ *
    MvPolynomial.X 0 + MvPolynomial.C u₁₂ * MvPolynomial.X 1) ^ s₁ * (MvPolynomial.C v₁₁ *
      MvPolynomial.X 0 + MvPolynomial.C v₁₂ * MvPolynomial.X 1) ^ s₂ := (rfl)
@[simp] theorem su2GenPoly_apply (u₁₁ u₁₂ v₁₁ v₁₂ : ℂ) (s₁ s₂ : ℕ) :
    su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ = (MvPolynomial.C u₁₁ * MvPolynomial.X 0 +
      MvPolynomial.C u₁₂ * MvPolynomial.X 1) ^ s₁ * (MvPolynomial.C v₁₁ * MvPolynomial.X 0 +
        MvPolynomial.C v₁₂ * MvPolynomial.X 1) ^ s₂ := (rfl)

/-- Normalized spin-`S/2` matrix entry of a `2 × 2` complex matrix acting on symmetric tensors. -/
def su2SpinCoeff (u₁₁ u₁₂ v₁₁ v₁₂ : ℂ) (s₁ s₂ n : ℕ) : ℂ :=
  (Real.sqrt (((Nat.factorial n * Nat.factorial (s₁ + s₂ - n) : ℕ) : ℝ) /
      ((Nat.factorial s₁ * Nat.factorial s₂ : ℕ) : ℝ)) : ℂ) *
    (su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂).coeff (Finsupp.single 0 n + Finsupp.single 1 (s₁ + s₂ - n))
theorem su2SpinCoeff_def : su2SpinCoeff = fun u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ n ↦
    (Real.sqrt (((Nat.factorial n * Nat.factorial (s₁ + s₂ - n) : ℕ) : ℝ) /
        ((Nat.factorial s₁ * Nat.factorial s₂ : ℕ) : ℝ)) : ℂ) * (su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂
          s₁ s₂).coeff (Finsupp.single 0 n + Finsupp.single 1 (s₁ + s₂ - n)) := (rfl)
@[simp] theorem su2SpinCoeff_apply (u₁₁ u₁₂ v₁₁ v₁₂ : ℂ) (s₁ s₂ n : ℕ) :
    su2SpinCoeff u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ n =
      (Real.sqrt (((Nat.factorial n * Nat.factorial (s₁ + s₂ - n) : ℕ) : ℝ) /
          ((Nat.factorial s₁ * Nat.factorial s₂ : ℕ) : ℝ)) : ℂ) * (su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂
            s₁ s₂).coeff (Finsupp.single 0 n + Finsupp.single 1 (s₁ + s₂ - n)) := (rfl)

/-- Spin-`S/2` SU(2) matrix element with rows `[[u₁₁, u₁₂], [-star u₁₂, star u₁₁]]`. -/
def su2MatrixEntry (u₁₁ u₁₂ : ℂ) (s₁ s₂ n : ℕ) : ℂ :=
  su2SpinCoeff u₁₁ u₁₂ (-star u₁₂) (star u₁₁) s₁ s₂ n
theorem su2MatrixEntry_def : su2MatrixEntry = fun u₁₁ u₁₂ s₁ s₂ n ↦
    su2SpinCoeff u₁₁ u₁₂ (-star u₁₂) (star u₁₁) s₁ s₂ n := (rfl)
@[simp] theorem su2MatrixEntry_apply (u₁₁ u₁₂ : ℂ) (s₁ s₂ n : ℕ) :
    su2MatrixEntry u₁₁ u₁₂ s₁ s₂ n = su2SpinCoeff u₁₁ u₁₂ (-star u₁₂) (star u₁₁) s₁ s₂ n := (rfl)

section PolyScope
open MvPolynomial (C X monomial)
open Complex (exp I)
open Real (sqrt)

private lemma star_ofReal (x : ℝ) : star (x : ℂ) = x := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma real_choose {a b : ℕ} (h : a ≤ b) :
    (b.choose a : ℝ) = (b.factorial : ℝ) / (a.factorial * (b - a).factorial) := by
  have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial h)
  push_cast at this; rw [eq_div_iff (by positivity)]; linarith

private lemma single2_eq_iff {d : Fin 2 →₀ ℕ} {a b : ℕ} :
    Finsupp.single 0 a + Finsupp.single 1 b = d ↔ d 0 = a ∧ d 1 = b := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun h ↦ by subst h; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm, add_zero, zero_add,
      and_self], fun ⟨h0, h1⟩ ↦ by ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [h0, h1, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm, add_zero, zero_add]⟩

private lemma single_add_single_eq_iff {a b c d : ℕ} :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) =
      (Finsupp.single 0 c + Finsupp.single 1 d) ↔ a = c ∧ b = d := by
  have h := (single2_eq_iff (d := Finsupp.single 0 c + Finsupp.single 1 d)).mp rfl
  rw [single2_eq_iff, h.1, h.2, eq_comm, eq_comm (a := d)]

private lemma X0_pow_mul_X1_pow (a b : ℕ) : (X (0 : Fin 2) ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℂ) =
    monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

private lemma su2GenPoly_eq_double_sum (u₁₁ u₁₂ v₁₁ v₁₂ : ℂ) (s₁ s₂ : ℕ) :
    su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ = ∑ j ∈ range (s₁ + 1), ∑ l ∈ range (s₂ + 1),
      C ((s₁.choose j : ℂ) * (s₂.choose l : ℂ) * u₁₁ ^ j * u₁₂ ^ (s₁ - j) * v₁₁ ^ l *
        v₁₂ ^ (s₂ - l)) * monomial (Finsupp.single 0 (j + l) +
          Finsupp.single 1 (s₁ + s₂ - (j + l))) 1 := by
  rw [su2GenPoly_apply, add_pow, add_pow, sum_mul]; refine sum_congr rfl fun j hj ↦ ?_
  have := Nat.lt_succ_iff.mp (mem_range.mp hj); rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
  have := Nat.lt_succ_iff.mp (mem_range.mp hl); simp only [mul_pow, ← MvPolynomial.C_eq_natCast,
    ← map_pow]
  rw [← X0_pow_mul_X1_pow, ← show s₁ - j + (s₂ - l) = s₁ + s₂ - (j + l) by omega,
    pow_add, pow_add]; simp only [map_mul]; ring

private lemma su2GenPoly_eq_sum_monomial (u₁₁ u₁₂ v₁₁ v₁₂ : ℂ) (s₁ s₂ : ℕ) :
    su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ = ∑ k ∈ range (s₁ + s₂ + 1),
      C ((su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂).coeff (Finsupp.single 0 k +
        Finsupp.single 1 (s₁ + s₂ - k))) * (X 0 ^ k * X 1 ^ (s₁ + s₂ - k)) := by
  ext d; rw [MvPolynomial.coeff_sum]; simp_rw [X0_pow_mul_X1_pow, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial, single2_eq_iff]
  by_cases hd : d 0 + d 1 = s₁ + s₂
  · symm; rw [sum_eq_single (d 0) (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'.1.symm h)
      (fun h ↦ absurd (mem_range.mpr (by omega)) h),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by omega⟩ h, single2_eq_iff.mpr ⟨rfl, by omega⟩]
  · rw [su2GenPoly_eq_double_sum, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, single2_eq_iff]
    rw [sum_eq_zero fun j hj ↦ sum_eq_zero fun l hl ↦ ite_eq_right_iff.mpr fun _ ↦ by
        have := mem_range.mp hj; have := mem_range.mp hl; omega]
    symm; exact sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun _ ↦ by
      have := mem_range.mp hk; omega

private lemma sqrt_div_mul_eq {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : x * a = y * b) :
    sqrt (a / b) * x = sqrt (b / a) * y := by
  rw [Real.sqrt_div ha.le, Real.sqrt_div hb.le]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]; linarith

private lemma su2SpinCoeff_of_monomial {u₁₁ u₁₂ v₁₁ v₁₂ c : ℂ} {s₁ s₂ n a b : ℕ}
    (hab : a + b = s₁ + s₂) (hfac : a.factorial * b.factorial = s₁.factorial * s₂.factorial)
    (hgen : su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ =
      C c * monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1) :
    su2SpinCoeff u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ n = if n = a then c else 0 := by
  rw [su2SpinCoeff_apply, hgen, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  simp only [single_add_single_eq_iff]; by_cases h : n = a
  · subst h; rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨rfl, by omega⟩ h',
      ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', show s₁ + s₂ - n = b by omega, hfac,
      div_self (by positivity), Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.1.symm h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h, mul_zero, mul_zero]

private lemma su2SpinCoeff_diag (a b : ℂ) (s₁ s₂ n : ℕ) :
    su2SpinCoeff a 0 0 b s₁ s₂ n = if n = s₁ then a ^ s₁ * b ^ s₂ else 0 := by
  refine su2SpinCoeff_of_monomial rfl rfl ?_
  rw [su2GenPoly_apply]; simp only [map_zero, zero_mul, add_zero, zero_add, mul_pow, ← map_pow,
    ← X0_pow_mul_X1_pow, map_mul]; ring

/-- Explicit binomial sum formula for `su2SpinCoeff` when `n ≤ s₁ + s₂`. -/
theorem su2SpinCoeff_eq_sum (u₁₁ u₁₂ v₁₁ v₁₂ : ℂ) {s₁ s₂ n : ℕ} (hn : n ≤ s₁ + s₂) :
    su2SpinCoeff u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ n =
      (sqrt (((Nat.factorial n * Nat.factorial (s₁ + s₂ - n) : ℕ) : ℝ) /
          ((Nat.factorial s₁ * Nat.factorial s₂ : ℕ) : ℝ)) : ℂ) *
        ∑ j ∈ range (min s₁ n + 1), (s₁.choose j : ℂ) * (s₂.choose (n - j) : ℂ) *
          u₁₁ ^ j * u₁₂ ^ (s₁ - j) * v₁₁ ^ (n - j) * v₁₂ ^ (s₂ - (n - j)) := by
  rw [su2SpinCoeff_apply]; congr 1
  rw [su2GenPoly_eq_double_sum, MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_sum,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, single_add_single_eq_iff]
  rw [← sum_subset (range_mono (Nat.succ_le_succ (min_le_left s₁ n))) (fun j hj hjn ↦
    sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      rw [mem_range] at hj hjn; omega)]
  refine sum_congr rfl fun j hj ↦ ?_; have hjn : j ≤ n := by rw [mem_range] at hj; omega
  by_cases hns : n - j ≤ s₂
  · rw [sum_eq_single (n - j) (fun _ _ h ↦ ite_eq_right_iff.mpr fun ⟨hl, _⟩ ↦ absurd (by omega) h)
      (fun h ↦ absurd (mem_range.mpr (by omega)) h),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h]
  · rw [Nat.choose_eq_zero_of_lt (by omega : s₂ < n - j), Nat.cast_zero, mul_zero, zero_mul,
      zero_mul, zero_mul, zero_mul]
    exact sum_eq_zero fun l hl ↦ ite_eq_right_iff.mpr fun ⟨hl', _⟩ ↦ by rw [mem_range] at hl; omega

/-- Representation composition law for `su2SpinCoeff` under `2 × 2` matrix multiplication. -/
theorem su2SpinCoeff_comp (u₁₁ u₁₂ v₁₁ v₁₂ w₁₁ w₁₂ z₁₁ z₁₂ : ℂ) (s₁ s₂ n : ℕ) :
    su2SpinCoeff (u₁₁ * w₁₁ + u₁₂ * z₁₁) (u₁₁ * w₁₂ + u₁₂ * z₁₂)
        (v₁₁ * w₁₁ + v₁₂ * z₁₁) (v₁₁ * w₁₂ + v₁₂ * z₁₂) s₁ s₂ n =
      ∑ k ∈ range (s₁ + s₂ + 1), su2SpinCoeff u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ k *
          su2SpinCoeff w₁₁ w₁₂ z₁₁ z₁₂ k (s₁ + s₂ - k) n := by
  let Φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![C w₁₁ * X 0 + C w₁₂ * X 1, C z₁₁ * X 0 + C z₁₂ * X 1]
  have hΦ : Φ (su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂) = su2GenPoly (u₁₁ * w₁₁ + u₁₂ * z₁₁)
      (u₁₁ * w₁₂ + u₁₂ * z₁₂) (v₁₁ * w₁₁ + v₁₂ * z₁₁) (v₁₁ * w₁₂ + v₁₂ * z₁₂) s₁ s₂ := by
    simp only [su2GenPoly_apply, Φ, map_mul, map_pow, map_add, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
    congr 2 <;> ring
  have hΦ_rhs : Φ (su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂) = ∑ k ∈ range (s₁ + s₂ + 1),
      C ((su2GenPoly u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂).coeff (Finsupp.single 0 k +
        Finsupp.single 1 (s₁ + s₂ - k))) * su2GenPoly w₁₁ w₁₂ z₁₁ z₁₂ k (s₁ + s₂ - k) := by
    conv_lhs => rw [su2GenPoly_eq_sum_monomial]
    simp only [Φ, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]; rfl
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦
      p.coeff (Finsupp.single 0 n + Finsupp.single 1 (s₁ + s₂ - n))) (hΦ.symm.trans hΦ_rhs)
  rw [MvPolynomial.coeff_sum] at hcoeff; simp_rw [MvPolynomial.coeff_C_mul] at hcoeff
  rw [su2SpinCoeff_apply, hcoeff, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkS := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [su2SpinCoeff_apply, su2SpinCoeff_apply, Nat.add_sub_cancel' hkS]
  rw [show sqrt (((n.factorial * (s₁ + s₂ - n).factorial : ℕ) : ℝ) /
        ((s₁.factorial * s₂.factorial : ℕ) : ℝ)) =
      sqrt (((k.factorial * (s₁ + s₂ - k).factorial : ℕ) : ℝ) /
          ((s₁.factorial * s₂.factorial : ℕ) : ℝ)) *
        sqrt (((n.factorial * (s₁ + s₂ - n).factorial : ℕ) : ℝ) /
          ((k.factorial * (s₁ + s₂ - k).factorial : ℕ) : ℝ)) by
      rw [← Real.sqrt_mul (by positivity)]; congr 1
      field_simp [(by positivity : ((s₁.factorial * s₂.factorial : ℕ) : ℝ) ≠ 0),
        (by positivity : ((k.factorial * (s₁ + s₂ - k).factorial : ℕ) : ℝ) ≠ 0)],
    Complex.ofReal_mul]; ring

private lemma su2SpinCoeff_mul_diag (u₁₁ u₁₂ v₁₁ v₁₂ a b : ℂ) {s₁ s₂ n : ℕ} (hn : n ≤ s₁ + s₂) :
    su2SpinCoeff u₁₁ u₁₂ v₁₁ v₁₂ s₁ s₂ n * (a ^ n * b ^ (s₁ + s₂ - n)) =
      su2SpinCoeff (u₁₁ * a) (u₁₂ * b) (v₁₁ * a) (v₁₂ * b) s₁ s₂ n := by
  have h := su2SpinCoeff_comp u₁₁ u₁₂ v₁₁ v₁₂ a 0 0 b s₁ s₂ n
  simp only [mul_zero, add_zero, zero_add] at h; rw [h, sum_eq_single n (fun _ _ hkn ↦ by
      rw [su2SpinCoeff_diag, ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hkn, mul_zero])
    (fun hm ↦ absurd (mem_range.mpr (by omega)) hm), su2SpinCoeff_diag,
    ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']

private lemma su2SpinCoeff_diag_mul (a b w₁₁ w₁₂ z₁₁ z₁₂ : ℂ) (s₁ s₂ n : ℕ) :
    a ^ s₁ * b ^ s₂ * su2SpinCoeff w₁₁ w₁₂ z₁₁ z₁₂ s₁ s₂ n =
      su2SpinCoeff (a * w₁₁) (a * w₁₂) (b * z₁₁) (b * z₁₂) s₁ s₂ n := by
  have h := su2SpinCoeff_comp a 0 0 b w₁₁ w₁₂ z₁₁ z₁₂ s₁ s₂ n
  simp only [zero_mul, add_zero, zero_add] at h; rw [h, sum_eq_single s₁ (fun _ _ hks ↦ by
      rw [su2SpinCoeff_diag, ite_eq_right_iff.mpr fun h' ↦ absurd h' hks, zero_mul])
    (fun hm ↦ absurd (mem_range.mpr (by omega)) hm), su2SpinCoeff_diag,
    ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', Nat.add_sub_cancel_left]

/-- Composition law for `su2MatrixEntry` under `SU(2)` matrix multiplication. -/
theorem su2MatrixEntry_comp (u₁₁ u₁₂ w₁₁ w₁₂ : ℂ) (s₁ s₂ n : ℕ) :
    su2MatrixEntry (u₁₁ * w₁₁ - u₁₂ * star w₁₂) (u₁₁ * w₁₂ + u₁₂ * star w₁₁) s₁ s₂ n =
      ∑ k ∈ range (s₁ + s₂ + 1),
        su2MatrixEntry u₁₁ u₁₂ s₁ s₂ k * su2MatrixEntry w₁₁ w₁₂ k (s₁ + s₂ - k) n := by
  have h := su2SpinCoeff_comp u₁₁ u₁₂ (-star u₁₂) (star u₁₁)
    w₁₁ w₁₂ (-star w₁₂) (star w₁₁) s₁ s₂ n
  rw [show u₁₁ * w₁₁ + u₁₂ * (-star w₁₂) = u₁₁ * w₁₁ - u₁₂ * star w₁₂ by ring,
    show (-star u₁₂) * w₁₁ + star u₁₁ * (-star w₁₂) = -star (u₁₁ * w₁₂ + u₁₂ * star w₁₁) by
      simp only [star_add, star_mul, star_star]; ring,
    show (-star u₁₂) * w₁₂ + star u₁₁ * star w₁₁ = star (u₁₁ * w₁₁ - u₁₂ * star w₁₂) by
      simp only [star_sub, star_mul, star_star]; ring] at h; exact h

/-- Diagonal phase matrix `diag(a, star a)` acts by `a ^ s₁ * (star a) ^ s₂ * δ_{n, s₁}`. -/
theorem su2MatrixEntry_diag_phase (a : ℂ) (s₁ s₂ n : ℕ) :
    su2MatrixEntry a 0 s₁ s₂ n = if n = s₁ then a ^ s₁ * star a ^ s₂ else 0 := by
  rw [su2MatrixEntry_apply, star_zero, neg_zero]; exact su2SpinCoeff_diag a (star a) s₁ s₂ n

/-- Identity `SU(2)` matrix acts as the Kronecker delta `δ_{n, s₁}`. -/
theorem su2MatrixEntry_one_zero (s₁ s₂ n : ℕ) :
    su2MatrixEntry 1 0 s₁ s₂ n = if n = s₁ then 1 else 0 := by
  rw [su2MatrixEntry_diag_phase, one_pow, star_one, one_pow, mul_one]

/-- Conjugate-transpose duality for `su2MatrixEntry`. -/
theorem su2MatrixEntry_conj_transpose (u₁₁ u₁₂ : ℂ) {k p n m : ℕ} (h : k + p = n + m) :
    star (su2MatrixEntry u₁₁ u₁₂ k p n) = su2MatrixEntry (star u₁₁) (-u₁₂) n m k := by
  rw [su2MatrixEntry_apply, su2SpinCoeff_eq_sum _ _ _ _ (by omega : n ≤ k + p),
    su2MatrixEntry_apply, su2SpinCoeff_eq_sum _ _ _ _ (by omega : k ≤ n + m),
    show k + p - n = m by omega, show n + m - k = p by omega, min_comm k n]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, star_sum, star_pow, star_natCast,
    star_neg, starRingEnd_self_apply]; rw [sum_mul, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
  have hj_n : j ≤ n := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
  have hj_k : j ≤ k := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_right _ _)
  by_cases hnp : n - j ≤ p
  · have hkm : k - j ≤ m := by omega
    have hC := congrArg Complex.ofReal (sqrt_div_mul_eq (by positivity) (by positivity) (by
      rw [real_choose hj_k, real_choose hnp, real_choose hj_n, real_choose hkm,
        show p - (n - j) = m - (k - j) by omega]
      push_cast; field_simp :
      ((k.choose j : ℝ) * (p.choose (n - j) : ℝ)) * ((n.factorial * m.factorial : ℕ) : ℝ) =
        ((n.choose j : ℝ) * (m.choose (k - j) : ℝ)) * ((k.factorial * p.factorial : ℕ) : ℝ)))
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hC
    rw [show p - (n - j) = m - (k - j) by omega]
    linear_combination (starRingEnd ℂ u₁₁ ^ j * (-u₁₂) ^ (n - j) * starRingEnd ℂ u₁₂ ^ (k - j) *
      u₁₁ ^ (m - (k - j))) * hC
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hnp),
      Nat.choose_eq_zero_of_lt (by omega : m < k - j)]
    simp only [Nat.cast_zero, mul_zero, zero_mul]

/-- Unitarity of the spin-`S/2` `SU(2)` matrix representation. -/
theorem su2MatrixEntry_unitary {u₁₁ u₁₂ : ℂ} (hu : ‖u₁₁‖ ^ 2 + ‖u₁₂‖ ^ 2 = 1)
    {s₁ s₂ s₁' s₂' : ℕ} (hS : s₁ + s₂ = s₁' + s₂') :
    ∑ n ∈ range (s₁ + s₂ + 1),
        su2MatrixEntry u₁₁ u₁₂ s₁ s₂ n * star (su2MatrixEntry u₁₁ u₁₂ s₁' s₂' n) =
      if s₁ = s₁' then 1 else 0 := by
  have huC : u₁₁ * star u₁₁ + u₁₂ * star u₁₂ = 1 := by
    simp only [Complex.star_def, Complex.mul_conj']; exact_mod_cast hu
  have hcomp := su2MatrixEntry_comp u₁₁ u₁₂ (star u₁₁) (-u₁₂) s₁ s₂ s₁'
  rw [show u₁₁ * star u₁₁ - u₁₂ * star (-u₁₂) = 1 by rw [star_neg]; linear_combination huC,
    show u₁₁ * (-u₁₂) + u₁₂ * star (star u₁₁) = 0 by rw [star_star]; ring,
    su2MatrixEntry_one_zero] at hcomp
  rw [sum_congr rfl (fun n hn ↦ congrArg (su2MatrixEntry u₁₁ u₁₂ s₁ s₂ n * ·)
    (su2MatrixEntry_conj_transpose u₁₁ u₁₂ (show s₁' + s₂' = n + (s₁ + s₂ - n) by
      have := Nat.lt_succ_iff.mp (mem_range.mp hn); omega))), ← hcomp]
  by_cases h : s₁ = s₁'
  · subst h; rw [ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm h, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Scaling `u₁₁` and `u₁₂` by unit-norm factors multiplies `su2MatrixEntry` by a pure phase. -/
theorem su2MatrixEntry_mul_unit {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (u₁₁ u₁₂ : ℂ) {s₁ s₂ n : ℕ} (hn : n ≤ s₁ + s₂) :
    su2MatrixEntry (α * u₁₁) (β * u₁₂) s₁ s₂ n =
      (α ^ n * star α ^ s₂ * β ^ s₁ * star β ^ n) * su2MatrixEntry u₁₁ u₁₂ s₁ s₂ n := by
  have hu : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := fun z hz ↦ by
    simp only [Complex.star_def, Complex.mul_conj', hz, one_pow, Complex.ofReal_one]
  rw [su2MatrixEntry_apply, su2MatrixEntry_apply, show α ^ n * star α ^ s₂ * β ^ s₁ * star β ^ n =
      (β ^ s₁ * star α ^ s₂) * ((α * star β) ^ n * (1 : ℂ) ^ (s₁ + s₂ - n)) by
        rw [one_pow, mul_one, mul_pow]; ring,
    mul_assoc, mul_comm ((α * star β) ^ n * _), su2SpinCoeff_mul_diag _ _ _ _ _ _ hn,
    su2SpinCoeff_diag_mul]
  congr 1; · linear_combination -u₁₁ * α * hu β hβ
  · ring
  · rw [star_mul]; linear_combination star β * star u₁₂ * hu α hα
  · rw [star_mul]; ring

/-- Diagonal phase conjugation shifts `su2MatrixEntry` by single-mode phases. -/
theorem su2MatrixEntry_diag_phase_conj (a b : ℝ) (u₁₁ u₁₂ : ℂ) {s₁ s₂ n : ℕ}
    (hn : n ≤ s₁ + s₂) :
    su2MatrixEntry (exp (I * a) * u₁₁) (exp (I * b) * u₁₂) s₁ s₂ n =
      exp (I * (((n : ℂ) - s₂) * a + ((s₁ : ℂ) - n) * b)) * su2MatrixEntry u₁₁ u₁₂ s₁ s₂ n := by
  have hnorm : ∀ x : ℝ, ‖exp (I * x)‖ = 1 := fun x ↦ by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  have hst : ∀ x : ℝ, star (exp (I * x)) = exp (-(I * x)) := fun x ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [su2MatrixEntry_mul_unit (hnorm a) (hnorm b) u₁₁ u₁₂ hn, hst a, hst b]
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; ring

/-- Multiplying `u₁₁` and `u₁₂` by unit-norm complex factors preserves `‖su2MatrixEntry‖`. -/
theorem norm_su2MatrixEntry_mul_unit {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (u₁₁ u₁₂ : ℂ) {s₁ s₂ n : ℕ} (hn : n ≤ s₁ + s₂) :
    ‖su2MatrixEntry (α * u₁₁) (β * u₁₂) s₁ s₂ n‖ = ‖su2MatrixEntry u₁₁ u₁₂ s₁ s₂ n‖ := by
  rw [su2MatrixEntry_mul_unit hα hβ u₁₁ u₁₂ hn]
  simp only [norm_mul, norm_pow, norm_star, hα, hβ, one_pow, mul_one, one_mul]

/-! ### Jacobi Overlap as SU(2), Transition Amplitude, and Appendix Composition -/

private lemma coeff_X1_pow_mul_linear (c : ℂ) {a b n m : ℕ} (h : a + b = n + m) :
    (X (1 : Fin 2) ^ a * (C c * X 0 + X 1) ^ b).coeff (Finsupp.single 0 n + Finsupp.single 1 m) =
      (b.choose n : ℂ) * c ^ n := by
  rw [add_pow, mul_sum, MvPolynomial.coeff_sum]
  have hrw : ∀ r ∈ range (b + 1), (X (1 : Fin 2) ^ a * ((C c * X 0) ^ r * X 1 ^ (b - r) *
      ((b.choose r : ℕ) : MvPolynomial (Fin 2) ℂ))).coeff
      (Finsupp.single 0 n + Finsupp.single 1 m) =
      if r = n then (b.choose n : ℂ) * c ^ n else 0 := fun r hr ↦ by
    have hrb := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [show X (1 : Fin 2) ^ a * ((C c * X 0) ^ r * X 1 ^ (b - r) * ((b.choose r : ℕ) :
        MvPolynomial (Fin 2) ℂ)) = C ((b.choose r : ℂ) * c ^ r) *
        monomial (Finsupp.single 0 r + Finsupp.single 1 (n + m - r)) 1 by
        rw [← MvPolynomial.C_eq_natCast, ← X0_pow_mul_X1_pow, mul_pow, ← map_pow,
          ← show a + (b - r) = n + m - r by omega, pow_add, map_mul]; ring,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]; simp only [single_add_single_eq_iff]
    by_cases hrn : r = n
    · subst hrn; rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨rfl, by omega⟩ h',
        ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', mul_one]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.1 hrn,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hrn, mul_zero]
  rw [sum_congr rfl hrw]; by_cases hnb : n ≤ b
  · rw [sum_eq_single n (fun _ _ hrn ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' hrn)
      (fun hm ↦ absurd (mem_range.mpr (by omega)) hm), ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hnb), Nat.cast_zero, zero_mul]
    exact sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun _ ↦
      by have := Nat.lt_succ_iff.mp (mem_range.mp hr); omega

/-- Exact Chu–Vandermonde identity equating `jacobiOverlap` with `su2MatrixEntry`. -/
theorem jacobiOverlap_eq_su2MatrixEntry {n m k p : ℕ} (h : k + p = n + m) {μ : ℝ} (hμ : μ ≠ 0) :
    ((jacobiOverlap n m k p μ : ℝ) : ℂ) =
      su2MatrixEntry (1 / sqrt (1 + μ ^ 2)) (-μ / sqrt (1 + μ ^ 2)) k p n := by
  have hk_add : k + p - n = m := by omega
  apply mul_left_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hμ))
  let s : ℂ := (sqrt (1 + μ ^ 2) : ℂ)
  let A : MvPolynomial (Fin 2) ℂ := X 0 - C (μ : ℂ) * X 1
  let B : MvPolynomial (Fin 2) ℂ := C (μ : ℂ) * X 0 + X 1
  have hsu2 : su2MatrixEntry (1 / sqrt (1 + μ ^ 2)) (-μ / sqrt (1 + μ ^ 2)) k p n =
      (sqrt (((n.factorial * m.factorial : ℕ) : ℝ) /
          ((k.factorial * p.factorial : ℕ) : ℝ)) : ℂ) * ((s ^ (k + p))⁻¹ *
        (A ^ k * B ^ p).coeff (Finsupp.single 0 n + Finsupp.single 1 m)) := by
    rw [su2MatrixEntry_apply, su2SpinCoeff_apply, su2GenPoly_apply, hk_add, star_div₀, star_neg,
      star_div₀, star_one, star_ofReal, star_ofReal, show -(-((μ : ℂ)) / s) = (μ : ℂ) / s by
        rw [neg_div, neg_neg],
      show (C (1 / s) * X (0 : Fin 2) + C (-(μ : ℂ) / s) * X 1) ^ k *
          (C ((μ : ℂ) / s) * X 0 + C (1 / s) * X 1) ^ p = C ((s ^ (k + p))⁻¹) * (A ^ k * B ^ p) by
        rw [show C (1 / s) * X (0 : Fin 2) + C (-(μ : ℂ) / s) * X 1 = C s⁻¹ * A by
            simp only [A, div_eq_inv_mul, map_mul, map_neg, map_one]; ring,
          show C ((μ : ℂ) / s) * X (0 : Fin 2) + C (1 / s) * X 1 = C s⁻¹ * B by
            simp only [B, div_eq_inv_mul, map_mul, map_one]; ring,
          mul_pow, mul_pow, ← map_pow, ← map_pow, mul_mul_mul_comm, ← map_mul, ← pow_add, inv_pow],
      MvPolynomial.coeff_C_mul]
  have hpoly : (μ : ℂ) ^ k * (A ^ k * B ^ p).coeff (Finsupp.single 0 n + Finsupp.single 1 m) =
      ∑ j ∈ range (k + 1), (k.choose j : ℂ) * (-1 : ℂ) ^ (k - j) * (1 + (μ : ℂ) ^ 2) ^ (k - j) *
        ((p + j).choose n : ℂ) * (μ : ℂ) ^ n := by
    rw [← MvPolynomial.coeff_C_mul, show C ((μ : ℂ) ^ k) * (A ^ k * B ^ p) =
        ∑ j ∈ range (k + 1), C ((k.choose j : ℂ) * (-1 : ℂ) ^ (k - j) *
          (1 + (μ : ℂ) ^ 2) ^ (k - j)) * (X 1 ^ (k - j) * B ^ (p + j)) by
        rw [← mul_assoc, map_pow, ← mul_pow, show C (μ : ℂ) * A = B - C (1 + (μ : ℂ) ^ 2) * X 1 by
            simp only [A, B, map_add, map_one, map_pow]; ring, sub_eq_add_neg, add_pow, sum_mul]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [neg_pow, show (-1 : MvPolynomial (Fin 2) ℂ) = C (-1) by simp only [map_neg, map_one],
          ← map_pow, mul_pow, ← map_pow, ← map_natCast C, pow_add]; simp only [map_mul]; ring,
      MvPolynomial.coeff_sum]
    refine sum_congr rfl fun j hj ↦ ?_; have := mem_range.mp hj
    rw [MvPolynomial.coeff_C_mul,
      coeff_X1_pow_mul_linear (μ : ℂ) (show k - j + (p + j) = n + m by omega)]; ring
  have hden : (1 + μ ^ 2) ^ (((n + m : ℕ) : ℝ) / 2) = sqrt (1 + μ ^ 2) ^ (k + p) := by
    symm; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h]; congr 1
    ring
  have hsqrt : sqrt ((k.factorial * p.factorial : ℕ) : ℝ) /
      sqrt ((n.factorial * m.factorial : ℕ) : ℝ) =
      sqrt (((n.factorial * m.factorial : ℕ) : ℝ) / ((k.factorial * p.factorial : ℕ) : ℝ)) *
        (((k.factorial * p.factorial : ℕ) : ℝ) / ((n.factorial * m.factorial : ℕ) : ℝ)) := by
    rw [← Real.sqrt_div (by positivity), ← mul_one (sqrt (_ / _))]
    refine sqrt_div_mul_eq (by positivity) (by positivity) ?_; field_simp
  have hjac_real : μ ^ k * jacobiOverlap n m k p μ = sqrt (((n.factorial * m.factorial : ℕ) : ℝ) /
      ((k.factorial * p.factorial : ℕ) : ℝ)) * ((sqrt (1 + μ ^ 2) ^ (k + p))⁻¹ *
        ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          (1 + μ ^ 2) ^ (k - j) * ((p + j).choose n : ℝ) * μ ^ n) := by
    rw [jacobiOverlap_apply, hden, Polynomial.jacobiPoly_def, Polynomial.eval_finsetSum,
      show μ ^ k * (μ ^ (k + n) * sqrt ((k.factorial * p.factorial : ℕ) : ℝ) /
          (sqrt (1 + μ ^ 2) ^ (k + p) * sqrt ((n.factorial * m.factorial : ℕ) : ℝ)) *
          ∑ j ∈ range (k + 1), _) = (sqrt ((k.factorial * p.factorial : ℕ) : ℝ) /
          sqrt ((n.factorial * m.factorial : ℕ) : ℝ)) * (sqrt (1 + μ ^ 2) ^ (k + p))⁻¹ *
          (μ ^ k * μ ^ (k + n) * ∑ j ∈ range (k + 1), _) by ring,
      hsqrt]
    simp only [mul_assoc]
    rw [mul_left_comm (((k.factorial * p.factorial : ℕ) : ℝ) /
      ((n.factorial * m.factorial : ℕ) : ℝ))]
    congr 2
    rw [← mul_assoc (μ ^ k), mul_sum, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hpk : (p : ℝ) + k = n + m := by exact_mod_cast (show p + k = n + m by omega)
    rw [show -(1 + ((n + m : ℕ) : ℝ)) + k = -((1 + p : ℕ) : ℝ) by
          have : n + m = k + p := h.symm; push_cast [this]; ring,
      show (p : ℝ) - n + k = m by linarith,
      show (2 : ℝ)⁻¹ * (-(2 + μ ^ 2) / μ ^ 2 - 1) = -(1 + μ ^ 2) / μ ^ 2 by field_simp [hμ]; ring,
      show (2 : ℝ)⁻¹ * (-(2 + μ ^ 2) / μ ^ 2 + 1) = -(1 : ℝ) / μ ^ 2 by field_simp [hμ]; ring,
      Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
      show ((1 + p : ℕ) : ℝ) + j - 1 = ((p + j : ℕ) : ℝ) by push_cast; ring,
      Ring.choose_natCast, Ring.choose_natCast,
      show -(1 + μ ^ 2) / μ ^ 2 = (-1 : ℝ) * ((1 + μ ^ 2) / μ ^ 2) by ring,
      show -(1 : ℝ) / μ ^ 2 = (-1 : ℝ) * (1 / μ ^ 2) by ring, mul_pow, mul_pow, div_pow, div_pow,
      one_pow]
    have hsgn : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ j) = (-1 : ℝ) ^ (k - j) := by
      rw [mul_left_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hμ2 : (μ ^ 2) ^ (k - j) * (μ ^ 2) ^ j = μ ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel hjk, ← pow_mul, mul_comm 2 k]
    by_cases hjm : k - j ≤ m
    · have hnp : n ≤ p + j := by omega
      have hC : ((k.factorial * p.factorial : ℕ) : ℝ) / ((n.factorial * m.factorial : ℕ) : ℝ) *
          (((p + j).choose j : ℝ) * (m.choose (k - j) : ℝ)) =
          (k.choose j : ℝ) * ((p + j).choose n : ℝ) := by
        rw [real_choose (le_add_self : j ≤ p + j), Nat.add_sub_cancel, real_choose hjm,
          real_choose hjk, real_choose hnp, show m - (k - j) = p + j - n by omega]
        push_cast; field_simp
      rw [show ((k.factorial * p.factorial : ℕ) : ℝ) / ((n.factorial * m.factorial : ℕ) : ℝ) * _ =
          (((k.factorial * p.factorial : ℕ) : ℝ) / ((n.factorial * m.factorial : ℕ) : ℝ) *
            (((p + j).choose j : ℝ) * (m.choose (k - j) : ℝ))) *
            ((μ ^ k * μ ^ (k + n)) * ((-1 : ℝ) ^ j * ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ j)) *
            (1 + μ ^ 2) ^ (k - j) / ((μ ^ 2) ^ (k - j) * (μ ^ 2) ^ j)) by ring,
        hC, hsgn, hμ2, show k + n = n + k by omega, pow_add, show 2 * k = k + k by omega, pow_add]
      field_simp [hμ]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hjm),
        Nat.choose_eq_zero_of_lt (by omega : p + j < n)]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
  have hjac_C := congrArg Complex.ofReal hjac_real
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_add] at hjac_C
  rw [hjac_C, hsu2]; dsimp only [s]
  rw [mul_left_comm ((μ : ℂ) ^ k), mul_left_comm ((μ : ℂ) ^ k), ← hpoly]

private lemma jacobiOverlap_conj_eq_su2MatrixEntry {s₁ s₂ k p : ℕ} (h : k + p = s₁ + s₂)
    {μ : ℝ} (hμ : μ ≠ 0) : ((jacobiOverlap s₁ s₂ k p μ : ℝ) : ℂ) =
      su2MatrixEntry (1 / sqrt (1 + μ ^ 2)) (μ / sqrt (1 + μ ^ 2)) s₁ s₂ k := by
  have h1 := jacobiOverlap_eq_su2MatrixEntry h hμ
  have h2 := su2MatrixEntry_conj_transpose (1 / sqrt (1 + μ ^ 2) : ℂ)
    (-μ / sqrt (1 + μ ^ 2) : ℂ) h
  rw [← h1] at h2
  simpa only [star_div₀, star_one, star_neg, star_ofReal, neg_div, neg_neg] using h2

/-- Exact Chu–Vandermonde identity equating `jacobiOverlap` with `su2SpinCoeff`. -/
theorem jacobiOverlap_eq_su2SpinCoeff {n m k p : ℕ} (h : k + p = n + m) {μ : ℝ} (hμ : μ ≠ 0) :
    ((jacobiOverlap n m k p μ : ℝ) : ℂ) =
      su2SpinCoeff (1 / sqrt (1 + μ ^ 2)) (-μ / sqrt (1 + μ ^ 2))
        (μ / sqrt (1 + μ ^ 2)) (1 / sqrt (1 + μ ^ 2)) k p n := by
  rw [jacobiOverlap_eq_su2MatrixEntry h hμ, su2MatrixEntry_apply]
  simp only [star_div₀, star_neg, star_one, star_ofReal, neg_div, neg_neg]

private lemma transition_matrix_entry_eq {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    let μ := muParam R φ; let θ := thetaParam R φ
    let r : ℂ := 1 / (sqrt (1 + μ ^ 2) : ℂ); let q : ℂ := -(μ : ℂ) / (sqrt (1 + μ ^ 2) : ℂ)
    r * exp (-I * (θ : ℂ)) * r - (-q) * exp (I * (θ : ℂ)) * q =
      (sqrt (1 - R) : ℂ) * (Real.sin φ - I * Real.cos φ) ∧
    r * exp (-I * (θ : ℂ)) * q + (-q) * exp (I * (θ : ℂ)) * r = I * (sqrt R : ℂ) := by
  intro μ θ r q
  have harg : |sqrt (1 - R) * Real.sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using mul_le_mul (Real.sqrt_le_one.mpr (by linarith)) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one
  have hcos_θ : Real.cos θ = sqrt (1 - R) * Real.sin φ :=
    Real.cos_arccos (abs_le.mp harg).1 (abs_le.mp harg).2
  have hsin_θ : Real.sin θ = sqrt (R + (1 - R) * Real.cos φ ^ 2) := by
    rw [show θ = thetaParam R φ from rfl, thetaParam_apply, Real.sin_arccos, mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hR1.le)]
    congr 1; linear_combination -(1 - R) * Real.sin_sq_add_cos_sq φ
  have hsq1 := Real.sq_sqrt (by positivity : 0 ≤ 1 + (1 - R) / R * Real.cos φ ^ 2)
  have hsq2 := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hR1.le) hR0.le)
  have hS_eq : sqrt (1 + (1 - R) / R * Real.cos φ ^ 2) = Real.sin θ / sqrt R := by
    rw [hsin_θ, ← Real.sqrt_div (by positivity)]; congr 1; field_simp [hR0.ne']
  have hμ_sq : 1 + μ ^ 2 = 2 * μ * (Real.sin θ / sqrt R) := by
    rw [← hS_eq]; dsimp only [μ]; rw [muParam_apply]
    linear_combination -hsq1 + Real.cos φ ^ 2 * hsq2
  have hμ_sub : μ ^ 2 - 1 = -2 * μ * Real.cos φ * sqrt ((1 - R) / R) := by
    dsimp only [μ]; rw [muParam_apply]; linear_combination hsq1 - Real.cos φ ^ 2 * hsq2
  have he_p : exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + I * Real.sin θ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have he_m : exp (-I * (θ : ℂ)) = (Real.cos θ : ℂ) - I * Real.sin θ := by
    rw [show -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hsr : sqrt R ≠ 0 := by positivity
  have hD : (sqrt (1 + μ ^ 2) : ℂ) ^ 2 = 1 + (μ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  have himC := congrArg Complex.ofReal (show (μ ^ 2 - 1) * Real.sin θ =
      -(1 + μ ^ 2) * sqrt (1 - R) * Real.cos φ by
    rw [hμ_sub, hμ_sq, Real.sqrt_div (sub_nonneg.mpr hR1.le) R]; field_simp [hsr])
  have hvalC := congrArg Complex.ofReal (show 2 * μ * Real.sin θ = (1 + μ ^ 2) * sqrt R by
    rw [hμ_sq]; field_simp [hsr])
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat] at himC hvalC
  have hs : (sqrt (1 + μ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_⟩ <;> dsimp [r, q] <;> rw [he_m, he_p, hcos_θ] <;> field_simp [hs] <;>
    rw [hD, Complex.ofReal_mul]
  · linear_combination I * himC
  · linear_combination I * hvalC

/-- Exact SU(2) representation of the transition amplitude `c_{n, s₁+s₂-n}` for all `φ`. -/
theorem transitionCoeff_eq_su2MatrixEntry (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    transitionCoeff s₁ s₂ n (s₁ + s₂ - n) R φ =
      exp (-((s₁ + s₂ : ℕ) : ℂ) * I * (thetaParam R φ : ℂ)) *
        su2MatrixEntry ((sqrt (1 - R) : ℂ) * (Real.sin φ - I * Real.cos φ))
          (I * (sqrt R : ℂ)) s₁ s₂ n := by
  let μ := muParam R φ; let θ := thetaParam R φ
  have hμ : μ ≠ 0 := (muParam_pos hR0 hR1 φ).ne'
  let r : ℂ := 1 / (sqrt (1 + μ ^ 2) : ℂ); let q : ℂ := -(μ : ℂ) / (sqrt (1 + μ ^ 2) : ℂ)
  have hr_st : star r = r := by
    change star (1 / (sqrt (1 + μ ^ 2) : ℂ)) = _; rw [star_div₀, star_one, star_ofReal]
  have hq_st : star q = q := by
    change star (-(μ : ℂ) / (sqrt (1 + μ ^ 2) : ℂ)) = _
    rw [star_div₀, star_neg, star_ofReal, star_ofReal]
  have hst_e : star (exp (-I * (θ : ℂ))) = exp (I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
  have hsum : ∀ k ∈ range (s₁ + s₂ + 1), ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) μ *
        jacobiOverlap n (s₁ + s₂ - n) k (s₁ + s₂ - k) μ : ℝ) : ℂ) *
        exp (-(2 * (k : ℂ) * I * (θ : ℂ))) = exp (-((s₁ + s₂ : ℕ) : ℂ) * I * (θ : ℂ)) *
        (su2MatrixEntry (r * exp (-I * (θ : ℂ))) ((-q) * exp (I * (θ : ℂ))) s₁ s₂ k *
          su2MatrixEntry r q k (s₁ + s₂ - k) n) := fun k hk ↦ by
    have hkS := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hL := jacobiOverlap_conj_eq_su2MatrixEntry (show k + (s₁ + s₂ - k) = s₁ + s₂ by omega) hμ
    rw [show (μ : ℂ) / sqrt (1 + μ ^ 2) = -q by dsimp [q]; rw [neg_div, neg_neg]] at hL
    have hR := jacobiOverlap_eq_su2MatrixEntry
      (show k + (s₁ + s₂ - k) = n + (s₁ + s₂ - n) by omega) hμ
    have hmid : su2MatrixEntry r (-q) s₁ s₂ k *
        (exp (-I * (θ : ℂ)) ^ k * exp (I * (θ : ℂ)) ^ (s₁ + s₂ - k)) =
        su2MatrixEntry (r * exp (-I * (θ : ℂ))) ((-q) * exp (I * (θ : ℂ))) s₁ s₂ k := by
      rw [su2MatrixEntry_apply, su2SpinCoeff_mul_diag _ _ _ _ _ _ hkS, su2MatrixEntry_apply,
        star_mul, star_neg, star_mul, hr_st, hq_st, hst_e,
        show star (exp (I * (θ : ℂ))) = exp (-I * (θ : ℂ)) by rw [← hst_e, star_star]]
      congr 1 <;> ring
    have hexp : exp (-(2 * (k : ℂ) * I * (θ : ℂ))) = exp (-((s₁ + s₂ : ℕ) : ℂ) * I * (θ : ℂ)) *
        (exp ((k : ℂ) * (-I * (θ : ℂ))) * exp (((s₁ + s₂ - k : ℕ) : ℂ) * (I * (θ : ℂ)))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [Nat.cast_sub hkS]; ring
    rw [Complex.ofReal_mul, hL, hR, ← hmid, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hexp]
    ring
  obtain ⟨h1, h2⟩ := transition_matrix_entry_eq hR0 hR1 φ
  rw [transitionCoeff_apply, sum_congr rfl hsum, ← mul_sum, ← su2MatrixEntry_comp, hr_st, hq_st,
    h1, h2]

/-- Exact SU(2) representation of the Appendix two-angle overlap sum. -/
theorem appendixOverlapCoeff_eq_su2MatrixEntry {s₁ s₂ k p : ℕ} (h : k + p = s₁ + s₂)
    {θ₁ θ₂ : ℝ} (hc₁ : 0 < Real.cos θ₁) (hc₂ : 0 < Real.cos θ₂)
    (ht₁ : Real.tan θ₁ ≠ 0) (ht₂ : Real.tan θ₂ ≠ 0) :
    appendixOverlapCoeff s₁ s₂ k p θ₁ θ₂ = (-I) ^ s₂ *
      su2MatrixEntry (-I * Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂)
        (I * Real.cos θ₁ * Real.sin θ₂ + Real.sin θ₁ * Real.cos θ₂) s₁ s₂ k := by
  have htan : ∀ θ : ℝ, 0 < Real.cos θ → 1 / sqrt (1 + Real.tan θ ^ 2) = Real.cos θ ∧
      Real.tan θ / sqrt (1 + Real.tan θ ^ 2) = Real.sin θ := fun θ hc ↦ by
    have hsq : sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hc.ne'),
        add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq, one_div, ← inv_pow,
        Real.sqrt_sq (inv_pos.mpr hc).le]
    exact ⟨by rw [hsq, one_div, inv_inv],
      by rw [hsq, div_inv_eq_mul, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']⟩
  obtain ⟨hc1, hs1⟩ := htan θ₁ hc₁; obtain ⟨hc2, hs2⟩ := htan θ₂ hc₂
  have hsum : ∀ k₁ ∈ range (s₁ + s₂ + 1), (-I) ^ k₁ *
      ((jacobiOverlap s₁ s₂ k₁ (s₁ + s₂ - k₁) (Real.tan θ₁) : ℝ) : ℂ) *
      ((jacobiOverlap k p k₁ (s₁ + s₂ - k₁) (Real.tan θ₂) : ℝ) : ℂ) =
      su2SpinCoeff (Real.cos θ₁) (Real.sin θ₁) (-Real.sin θ₁) (Real.cos θ₁) s₁ s₂ k₁ *
        su2SpinCoeff (-I * Real.cos θ₂) (I * Real.sin θ₂) (Real.sin θ₂) (Real.cos θ₂)
          k₁ (s₁ + s₂ - k₁) k := fun k₁ hk₁ ↦ by
    have := mem_range.mp hk₁
    have hA1 := jacobiOverlap_conj_eq_su2MatrixEntry (show k₁ + (s₁ + s₂ - k₁) = s₁ + s₂ by omega)
      ht₁
    rw [show (1 / (sqrt (1 + Real.tan θ₁ ^ 2) : ℂ)) = Real.cos θ₁ by exact_mod_cast hc1,
      show ((Real.tan θ₁ : ℂ) / sqrt (1 + Real.tan θ₁ ^ 2)) = Real.sin θ₁ by
        exact_mod_cast hs1, su2MatrixEntry_apply, star_ofReal, star_ofReal] at hA1
    have hA2 := jacobiOverlap_eq_su2MatrixEntry (show k₁ + (s₁ + s₂ - k₁) = k + p by omega) ht₂
    rw [show (1 / (sqrt (1 + Real.tan θ₂ ^ 2) : ℂ)) = Real.cos θ₂ by exact_mod_cast hc2,
      show (-(Real.tan θ₂ : ℂ) / sqrt (1 + Real.tan θ₂ ^ 2)) = -Real.sin θ₂ by
        rw [neg_div]; exact_mod_cast congrArg Neg.neg hs2,
      su2MatrixEntry_apply, star_neg, star_ofReal, neg_neg, star_ofReal] at hA2
    have hdiag := su2SpinCoeff_diag_mul (-I) 1
      (Real.cos θ₂) (-Real.sin θ₂) (Real.sin θ₂) (Real.cos θ₂) k₁ (s₁ + s₂ - k₁) k
    rw [one_pow, mul_one, one_mul, one_mul,
      show (-I * -(Real.sin θ₂ : ℂ)) = I * Real.sin θ₂ by ring] at hdiag
    rw [hA1, hA2, mul_assoc, mul_left_comm, hdiag]
  rw [appendixOverlapCoeff_apply, sum_congr rfl hsum, ← su2SpinCoeff_comp]
  let u₁₁ : ℂ := -I * Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂
  let u₁₂ : ℂ := I * Real.cos θ₁ * Real.sin θ₂ + Real.sin θ₁ * Real.cos θ₂
  trans su2SpinCoeff u₁₁ u₁₂ (-I * -star u₁₂) (-I * star u₁₁) s₁ s₂ k
  · congr 1
    · dsimp [u₁₁]; ring
    · dsimp [u₁₂]; ring
    · simp only [u₁₂, star_add, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      linear_combination Real.cos θ₁ * Real.sin θ₂ * Complex.I_sq
    · simp only [u₁₁, star_add, star_mul, star_neg, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]; linear_combination Real.cos θ₁ * Real.cos θ₂ * Complex.I_sq
  · have hd := su2SpinCoeff_diag_mul 1 (-I) u₁₁ u₁₂ (-star u₁₂) (star u₁₁) s₁ s₂ k
    rw [one_pow, one_mul, one_mul, one_mul] at hd; rw [← hd, su2MatrixEntry_apply]

/-- Two-angle composition identity for `tan (2 * Θ) = 1 / appendixTotalDetuning ε₁ ε₂`. -/
theorem appendix_eq_6C_tan {ε₁ ε₂ θ₁ θ₂ Θ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hc₁ : 0 < Real.cos (2 * θ₁)) (hc₂ : 0 < Real.cos (2 * θ₂))
    (ht₁ : Real.tan (2 * θ₁) = 1 / ε₁) (ht₂ : Real.tan (2 * θ₂) = 1 / ε₂)
    (hcΘ : 0 < Real.cos (2 * Θ)) (hsΘ : 0 ≤ Real.sin (2 * Θ))
    (hcos : Real.cos (2 * Θ) = Real.cos (2 * θ₁) * Real.cos (2 * θ₂)) :
    Real.tan (2 * Θ) = 1 / appendixTotalDetuning ε₁ ε₂ := by
  have hcos_sq : ∀ {θ ε : ℝ}, ε ≠ 0 → Real.cos (2 * θ) ≠ 0 → Real.tan (2 * θ) = 1 / ε →
      Real.cos (2 * θ) ^ 2 = ε ^ 2 / (1 + ε ^ 2) := fun {θ ε} hε hc ht ↦ by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hε, one_mul] at ht
    rw [eq_div_iff (by positivity)]
    have hsq : Real.sin (2 * θ) ^ 2 * ε ^ 2 = Real.cos (2 * θ) ^ 2 := by
      linear_combination (Real.sin (2 * θ) * ε + Real.cos (2 * θ)) * ht
    linear_combination -hsq + ε ^ 2 * Real.sin_sq_add_cos_sq (2 * θ)
  let ε := appendixTotalDetuning ε₁ ε₂
  have hε_pos : 0 < ε := by dsimp [ε]; rw [appendixTotalDetuning_apply]; positivity
  have hcΘ_sq : Real.cos (2 * Θ) ^ 2 = ε ^ 2 / (1 + ε ^ 2) := by
    rw [hcos, mul_pow, hcos_sq hε₁.ne' hc₁.ne' ht₁, hcos_sq hε₂.ne' hc₂.ne' ht₂,
      show ε ^ 2 = ε₁ ^ 2 * ε₂ ^ 2 / (1 + ε₁ ^ 2 + ε₂ ^ 2) by
        dsimp [ε]; rw [appendixTotalDetuning_apply, div_pow, Real.sq_sqrt (by positivity)]; ring]
    field_simp [(by positivity : (1 + ε₁ ^ 2 : ℝ) ≠ 0), (by positivity : (1 + ε₂ ^ 2 : ℝ) ≠ 0),
      (by positivity : (1 + ε₁ ^ 2 + ε₂ ^ 2 : ℝ) ≠ 0)]; ring
  have hsΘ_sq : Real.sin (2 * Θ) ^ 2 = 1 / (1 + ε ^ 2) := by
    have hsc := Real.sin_sq_add_cos_sq (2 * Θ)
    rw [hcΘ_sq] at hsc; field_simp [(by positivity : (1 + ε ^ 2 : ℝ) ≠ 0)] at hsc ⊢; linarith
  have htan_sq : Real.tan (2 * Θ) ^ 2 = (1 / ε) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, hsΘ_sq, hcΘ_sq]
    field_simp [(by positivity : (1 + ε ^ 2 : ℝ) ≠ 0), hε_pos.ne']
  rw [Real.tan_eq_sin_div_cos, ← Real.sqrt_sq (div_nonneg hsΘ hcΘ.le), ← Real.tan_eq_sin_div_cos,
    htan_sq, Real.sqrt_sq (by positivity)]

/-! ### Schmidt Modes, Phase Independence, Symmetries, and Special Cases -/

/-- Explicit Krawtchouk/binomial Schmidt mode probability `λ_n = |c_{n, s₁+s₂-n}|^2`. -/
def schmidtMode (s₁ s₂ n : ℕ) (R : ℝ) : ℝ :=
  (((Nat.factorial n * Nat.factorial (s₁ + s₂ - n) : ℕ) : ℝ) /
      ((Nat.factorial s₁ * Nat.factorial s₂ : ℕ) : ℝ)) * (∑ j ∈ range (min s₁ n + 1),
    (-1 : ℝ) ^ (n - j) * (s₁.choose j : ℝ) * (s₂.choose (n - j) : ℝ) *
      sqrt (1 - R) ^ (j + (s₂ - (n - j))) * sqrt R ^ ((s₁ - j) + (n - j))) ^ 2
theorem schmidtMode_def : schmidtMode = fun s₁ s₂ n R ↦
    (((Nat.factorial n * Nat.factorial (s₁ + s₂ - n) : ℕ) : ℝ) /
        ((Nat.factorial s₁ * Nat.factorial s₂ : ℕ) : ℝ)) * (∑ j ∈ range (min s₁ n + 1),
      (-1 : ℝ) ^ (n - j) * (s₁.choose j : ℝ) * (s₂.choose (n - j) : ℝ) *
        sqrt (1 - R) ^ (j + (s₂ - (n - j))) * sqrt R ^ ((s₁ - j) + (n - j))) ^ 2 := (rfl)
@[simp] theorem schmidtMode_apply (s₁ s₂ n : ℕ) (R : ℝ) : schmidtMode s₁ s₂ n R =
    (((Nat.factorial n * Nat.factorial (s₁ + s₂ - n) : ℕ) : ℝ) /
        ((Nat.factorial s₁ * Nat.factorial s₂ : ℕ) : ℝ)) * (∑ j ∈ range (min s₁ n + 1),
      (-1 : ℝ) ^ (n - j) * (s₁.choose j : ℝ) * (s₂.choose (n - j) : ℝ) *
        sqrt (1 - R) ^ (j + (s₂ - (n - j))) * sqrt R ^ ((s₁ - j) + (n - j))) ^ 2 := (rfl)

/-- `schmidtMode s₁ s₂ n R` equals `‖su2MatrixEntry (√(1 - R)) (√R) s₁ s₂ n‖ ^ 2`. -/
theorem schmidtMode_eq_normSq_su2MatrixEntry (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) (R : ℝ) :
    schmidtMode s₁ s₂ n R = ‖su2MatrixEntry (sqrt (1 - R)) (sqrt R) s₁ s₂ n‖ ^ 2 := by
  rw [su2MatrixEntry_apply, su2SpinCoeff_eq_sum _ _ _ _ hn]
  have hcast : ∀ j : ℕ, (s₁.choose j : ℂ) * (s₂.choose (n - j) : ℂ) * (sqrt (1 - R) : ℂ) ^ j *
      (sqrt R : ℂ) ^ (s₁ - j) * (-star (sqrt R : ℂ)) ^ (n - j) *
      star (sqrt (1 - R) : ℂ) ^ (s₂ - (n - j)) = (((-1 : ℝ) ^ (n - j) * (s₁.choose j : ℝ) *
      (s₂.choose (n - j) : ℝ) * sqrt (1 - R) ^ (j + (s₂ - (n - j))) *
      sqrt R ^ ((s₁ - j) + (n - j)) : ℝ) : ℂ) := fun j ↦ by
    rw [star_ofReal, star_ofReal, show (-(sqrt R : ℂ)) ^ (n - j) = ((((-1 : ℝ) ^ (n - j) *
      sqrt R ^ (n - j) : ℝ) : ℂ)) by push_cast; rw [← mul_pow]; congr 1; ring]
    push_cast; rw [pow_add, pow_add]; ring
  rw [sum_congr rfl fun j _ ↦ hcast j, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity),
    schmidtMode_apply]

/-- Strict `φ`-independence of the Schmidt mode probabilities `|c_{n, s₁+s₂-n}|^2`. -/
theorem normSq_transitionCoeff_eq_schmidtMode (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    ‖transitionCoeff s₁ s₂ n (s₁ + s₂ - n) R φ‖ ^ 2 = schmidtMode s₁ s₂ n R := by
  rw [transitionCoeff_eq_su2MatrixEntry s₁ s₂ hn hR0 hR1 φ, norm_mul,
    show ‖exp (-((s₁ + s₂ : ℕ) : ℂ) * I * (thetaParam R φ : ℂ))‖ = 1 by
      rw [show -((s₁ + s₂ : ℕ) : ℂ) * I * (thetaParam R φ : ℂ) =
        ((-((s₁ + s₂ : ℕ) * thetaParam R φ) : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _, one_mul, mul_comm (sqrt (1 - R) : ℂ),
    norm_su2MatrixEntry_mul_unit (by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
        Complex.mul_im, one_mul, zero_sub]; ring_nf; exact Real.sin_sq_add_cos_sq φ)
      Complex.norm_I (sqrt (1 - R)) (sqrt R) hn, schmidtMode_eq_normSq_su2MatrixEntry s₁ s₂ hn R]

/-- Schmidt mode probabilities are nonnegative. -/
theorem schmidtMode_nonneg (s₁ s₂ n : ℕ) (R : ℝ) : 0 ≤ schmidtMode s₁ s₂ n R := by
  rw [schmidtMode_apply]; positivity

/-- Probability normalization: Schmidt modes sum to `1` for every `R ∈ [0, 1]`. -/
theorem sum_schmidtMode_eq_one (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R = 1 := by
  have hU := su2MatrixEntry_unitary (by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hR1),
      Real.sq_sqrt hR0]; ring : ‖(sqrt (1 - R) : ℂ)‖ ^ 2 + ‖(sqrt R : ℂ)‖ ^ 2 = 1)
    (s₁' := s₁) (s₂' := s₂) rfl
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hU
  exact_mod_cast (show ((∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R : ℝ) : ℂ) = 1 by
    rw [Complex.ofReal_sum, ← hU]; refine sum_congr rfl fun n hn ↦ ?_
    rw [schmidtMode_eq_normSq_su2MatrixEntry s₁ s₂ (Nat.lt_succ_iff.mp (mem_range.mp hn)) R,
      Complex.star_def, Complex.mul_conj', Complex.ofReal_pow])

private lemma schmidtMode_eq_zero_of_lt {s₁ s₂ n : ℕ} (hn : s₁ + s₂ < n) (R : ℝ) :
    schmidtMode s₁ s₂ n R = 0 := by
  rw [schmidtMode_apply, sum_eq_zero (fun j hj ↦ by
    rw [mem_range, Nat.lt_succ_iff, Nat.le_min] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : s₂ < n - j)]
    simp only [Nat.cast_zero, mul_zero, zero_mul]), zero_pow two_ne_zero, mul_zero]

private lemma su2MatrixEntry_zero_one (s₁ s₂ k : ℕ) :
    su2MatrixEntry 0 1 s₁ s₂ k = if k = s₂ then (-1 : ℂ) ^ s₂ else 0 := by
  rw [su2MatrixEntry_apply]
  refine su2SpinCoeff_of_monomial (Nat.add_comm s₂ s₁) (Nat.mul_comm _ _) ?_
  rw [su2GenPoly_apply]; simp only [map_zero, zero_mul, zero_add, add_zero, star_one, star_zero,
    map_one, one_mul, map_neg]
  rw [show (-1 : MvPolynomial (Fin 2) ℂ) * X 0 = C (-1 : ℂ) * X 0 by simp only [map_neg, map_one],
    mul_pow, ← map_pow, mul_comm (X (1 : Fin 2) ^ s₁), mul_assoc, X0_pow_mul_X1_pow]

private lemma norm_su2_neg_fst (a b : ℂ) {s₁ s₂ n : ℕ} (hn : n ≤ s₁ + s₂) :
    ‖su2MatrixEntry (-a) b s₁ s₂ n‖ = ‖su2MatrixEntry a b s₁ s₂ n‖ := by
  simpa only [neg_one_mul, one_mul] using norm_su2MatrixEntry_mul_unit
    (by norm_num : ‖(-1 : ℂ)‖ = 1) (by norm_num : ‖(1 : ℂ)‖ = 1) a b hn

/-- Boundary evaluation at `R = 0`: `schmidtMode s₁ s₂ n 0 = δ_{n, s₁}`. -/
theorem schmidtMode_zero (s₁ s₂ n : ℕ) : schmidtMode s₁ s₂ n 0 = if n = s₁ then 1 else 0 := by
  by_cases hn : n ≤ s₁ + s₂
  · rw [schmidtMode_eq_normSq_su2MatrixEntry s₁ s₂ hn 0, sub_zero, Real.sqrt_one, Real.sqrt_zero,
      Complex.ofReal_one, Complex.ofReal_zero, su2MatrixEntry_one_zero]; split_ifs <;> norm_num
  · rw [schmidtMode_eq_zero_of_lt (Nat.lt_of_not_le hn),
      ite_eq_right_iff.mpr fun h' ↦ False.elim (hn (by omega))]

/-- Reflection symmetry `schmidtMode s₁ s₂ n (1 - R) = schmidtMode s₁ s₂ (s₁ + s₂ - n) R`. -/
theorem schmidtMode_one_sub (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) (R : ℝ) :
    schmidtMode s₁ s₂ n (1 - R) = schmidtMode s₁ s₂ (s₁ + s₂ - n) R := by
  rw [schmidtMode_eq_normSq_su2MatrixEntry s₁ s₂ hn (1 - R),
    schmidtMode_eq_normSq_su2MatrixEntry s₁ s₂ (Nat.sub_le _ _) R, show 1 - (1 - R) = R by ring]
  have hcomp := su2MatrixEntry_comp (sqrt (1 - R)) (sqrt R) 0 1 s₁ s₂ n
  simp only [mul_zero, star_one, mul_one, star_zero, zero_sub, add_zero,
    su2MatrixEntry_zero_one] at hcomp
  rw [sum_eq_single (s₁ + s₂ - n) (fun k hk hkne ↦ by
        rw [mem_range] at hk; rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hkne, mul_zero])
      (fun hm ↦ absurd (mem_range.mpr (by omega)) hm),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))] at hcomp
  have hnorm := congrArg (‖·‖ ^ 2) hcomp
  rwa [norm_su2_neg_fst _ _ hn, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one] at hnorm

/-- Swapping initial oscillator occupations reverses the Schmidt mode index. -/
theorem schmidtMode_swap (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) (R : ℝ) :
    schmidtMode s₂ s₁ n R = schmidtMode s₁ s₂ (s₁ + s₂ - n) R := by
  rw [schmidtMode_eq_normSq_su2MatrixEntry s₂ s₁ (by omega) R, ← schmidtMode_one_sub s₁ s₂ hn R,
    schmidtMode_eq_normSq_su2MatrixEntry s₁ s₂ hn (1 - R), show 1 - (1 - R) = R by ring]
  have hcomp := su2MatrixEntry_comp 0 1 (sqrt (1 - R)) (sqrt R) s₁ s₂ n
  simp only [zero_mul, one_mul, zero_sub, zero_add, su2MatrixEntry_zero_one] at hcomp
  rw [sum_eq_single s₂ (fun k _ hk ↦ by rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hk, zero_mul])
      (fun hm ↦ absurd (mem_range.mpr (by omega)) hm),
    ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', Nat.add_sub_cancel] at hcomp
  have hnorm := congrArg (‖·‖ ^ 2) hcomp
  rw [star_ofReal, star_ofReal, norm_su2_neg_fst _ _ hn, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul] at hnorm; exact hnorm.symm

/-- Boundary evaluation at `R = 1`: `schmidtMode s₁ s₂ n 1 = δ_{n, s₂}`. -/
theorem schmidtMode_one (s₁ s₂ n : ℕ) : schmidtMode s₁ s₂ n 1 = if n = s₂ then 1 else 0 := by
  by_cases hn : n ≤ s₁ + s₂
  · conv_lhs => rw [show (1 : ℝ) = 1 - 0 by ring, schmidtMode_one_sub s₁ s₂ hn 0, schmidtMode_zero]
    by_cases h : n = s₂
    · subst h; rw [Nat.add_sub_cancel, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h',
        ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (by omega) h,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
  · rw [schmidtMode_eq_zero_of_lt (Nat.lt_of_not_le hn),
      ite_eq_right_iff.mpr fun h' ↦ False.elim (hn (by omega))]

private lemma sqrt_pow_sq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (sqrt x ^ k) ^ 2 = x ^ k := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]

/-- Explicit binomial law for initial state `(s, 0)`. -/
theorem schmidtMode_s_zero (s : ℕ) {n : ℕ} (hn : n ≤ s) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtMode s 0 n R = (s.choose n : ℝ) * (1 - R) ^ n * R ^ (s - n) := by
  rw [schmidtMode_apply, add_zero, min_eq_right hn, sum_eq_single n]
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, add_zero, one_mul]
    rw [mul_pow, mul_pow, sqrt_pow_sq (sub_nonneg.mpr hR1), sqrt_pow_sq hR0, Nat.factorial_zero,
      mul_one, real_choose hn]; push_cast
    field_simp [(by positivity : (n.factorial : ℝ) ≠ 0),
      (by positivity : ((s - n).factorial : ℝ) ≠ 0)]
  · intro j hj _
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (by have := Nat.lt_succ_iff.mp (mem_range.mp hj); omega : n - j ≠ 0)
    rw [hm, Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  · intro hm; exact absurd (mem_range.mpr (by omega)) hm

/-- Explicit binomial law for initial state `(0, s)`. -/
theorem schmidtMode_zero_s (s : ℕ) {n : ℕ} (hn : n ≤ s) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtMode 0 s n R = (s.choose n : ℝ) * R ^ n * (1 - R) ^ (s - n) := by
  rw [schmidtMode_swap s 0 (by omega) R, add_zero, schmidtMode_s_zero s (Nat.sub_le s n) hR0 hR1,
    Nat.choose_symm hn, Nat.sub_sub_self hn]; ring

/-- Explicit Schmidt modes for `(s₁, s₂) = (1, 1)`. -/
theorem schmidtMode_one_one {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtMode 1 1 0 R = 2 * R * (1 - R) ∧ schmidtMode 1 1 1 R = (1 - 2 * R) ^ 2 ∧
      schmidtMode 1 1 2 R = 2 * R * (1 - R) := by
  have hs1 := Real.sq_sqrt (sub_nonneg.mpr hR1); have hs2 := Real.sq_sqrt hR0; refine ⟨?_, ?_, ?_⟩
  · rw [schmidtMode_apply, _root_.min_zero, sum_range_one]; norm_num [mul_pow, hs1, hs2]; ring
  · rw [schmidtMode_apply, show min 1 1 + 1 = 2 by rfl, sum_range_succ, sum_range_one]
    norm_num [mul_pow, ← pow_two]; rw [hs1, hs2]; ring
  · rw [schmidtMode_apply, show min 1 2 + 1 = 2 by rfl, sum_range_succ, sum_range_one]
    norm_num [mul_pow, ← pow_two]; rw [hs1, hs2]; ring

/-- Explicit Schmidt modes for `(s₁, s₂) = (0, 2)`. -/
theorem schmidtMode_zero_two {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtMode 0 2 0 R = (1 - R) ^ 2 ∧ schmidtMode 0 2 1 R = 2 * R * (1 - R) ∧
      schmidtMode 0 2 2 R = R ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [schmidtMode_zero_s 2 (by decide) hR0 hR1]; norm_num)

/-- Explicit Schmidt modes for `(s₁, s₂) = (2, 0)`. -/
theorem schmidtMode_two_zero {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtMode 2 0 0 R = R ^ 2 ∧ schmidtMode 2 0 1 R = 2 * R * (1 - R) ∧
      schmidtMode 2 0 2 R = (1 - R) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [schmidtMode_s_zero 2 (by decide) hR0 hR1]; norm_num); ring

private lemma schmidtMode_22_01 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    schmidtMode 2 2 0 t = 6 * t ^ 2 * (1 - t) ^ 2 ∧
      schmidtMode 2 2 1 t = 6 * (1 - 2 * t) ^ 2 * t * (1 - t) := by
  have hs1 := Real.sq_sqrt (sub_nonneg.mpr ht1); have hs2 := Real.sq_sqrt ht0; refine ⟨?_, ?_⟩
  · rw [schmidtMode_apply, _root_.min_zero, sum_range_one]
    norm_num [mul_pow, sqrt_pow_sq (sub_nonneg.mpr ht1), sqrt_pow_sq ht0]; ring
  · rw [schmidtMode_apply, show min 2 1 + 1 = 2 by rfl, sum_range_succ, sum_range_one]; norm_num
    rw [show sqrt (1 - t) ^ 3 = (1 - t) * sqrt (1 - t) by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hs1],
      show sqrt t ^ 3 = t * sqrt t by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hs2]]
    ring_nf; rw [hs1, hs2]; ring

/-- Explicit Schmidt modes for `(s₁, s₂) = (2, 2)`. -/
theorem schmidtMode_two_two {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtMode 2 2 0 R = 6 * R ^ 2 * (1 - R) ^ 2 ∧ schmidtMode 2 2 1 R = 6 * (1 - 2 * R) ^ 2 *
      R * (1 - R) ∧ schmidtMode 2 2 2 R = (1 - 6 * R * (1 - R)) ^ 2 ∧ schmidtMode 2 2 3 R =
      6 * (1 - 2 * R) ^ 2 * R * (1 - R) ∧ schmidtMode 2 2 4 R = 6 * R ^ 2 * (1 - R) ^ 2 := by
  have hs1 := Real.sq_sqrt (sub_nonneg.mpr hR1); have hs2 := Real.sq_sqrt hR0
  obtain ⟨h0, h1⟩ := schmidtMode_22_01 hR0 hR1
  obtain ⟨h0', h1'⟩ := schmidtMode_22_01 (sub_nonneg.mpr hR1) (by linarith)
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · rw [schmidtMode_apply, show min 2 2 + 1 = 3 by rfl, sum_range_succ, sum_range_succ,
      sum_range_one]
    norm_num [← pow_two, mul_pow, show sqrt (1 - R) ^ 4 = (1 - R) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs1],
      show sqrt R ^ 4 = R ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2], hs1, hs2]; ring
  · rw [← schmidtMode_one_sub 2 2 (by decide : 1 ≤ 4) R, h1']; ring
  · rw [← schmidtMode_one_sub 2 2 (by decide : 0 ≤ 4) R, h0']; ring

/-- Holland–Burnett balanced beam-splitter distribution for `(s, s)` at `R = 1 / 2`. -/
theorem schmidtMode_self_half (s : ℕ) {n : ℕ} (hn : n ≤ 2 * s) :
    schmidtMode s s n (1 / 2) =
      if Even n then ((n.choose (n / 2) * (2 * s - n).choose (s - n / 2) : ℕ) : ℝ) / 4 ^ s
      else 0 := by
  rw [schmidtMode_eq_normSq_su2MatrixEntry s s (by omega : n ≤ s + s) (1 / 2), su2MatrixEntry_apply,
    su2SpinCoeff_apply, su2GenPoly_apply, star_ofReal, star_ofReal,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  let a : ℂ := sqrt (1 / 2 : ℝ)
  have hgen : (C a * X (0 : Fin 2) + C a * X 1) ^ s * (C (-a) * X 0 + C a * X 1) ^ s =
      C ((1 / 2 : ℂ) ^ s) * (X 1 ^ 2 - X 0 ^ 2) ^ s := by
    rw [← mul_pow, show (C a * X (0 : Fin 2) + C a * X 1) * (C (-a) * X 0 + C a * X 1) =
        C (a ^ 2) * (X 1 ^ 2 - X 0 ^ 2) by simp only [map_neg, map_pow]; ring,
      mul_pow, ← map_pow, show a ^ 2 = (1 / 2 : ℂ) by
        dsimp [a]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl]
  have hexp : (X (1 : Fin 2) ^ 2 - X 0 ^ 2) ^ s = ∑ m ∈ range (s + 1), C ((s.choose m : ℂ) *
      (-1 : ℂ) ^ m) * monomial (Finsupp.single 0 (2 * m) + Finsupp.single 1 (2 * (s - m))) 1 := by
    rw [sub_eq_add_neg, add_comm (X 1 ^ 2), add_pow]; refine sum_congr rfl fun m _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : MvPolynomial (Fin 2) ℂ) = C (-1) by
        simp only [map_neg, map_one],
      ← map_pow, ← pow_mul, ← pow_mul, mul_comm 2 m, mul_comm 2 (s - m), ← X0_pow_mul_X1_pow]
    simp only [map_mul, map_pow, ← map_natCast C]; ring
  rw [hgen, hexp, mul_sum, MvPolynomial.coeff_sum]
  simp_rw [← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    single_add_single_eq_iff]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev; have hms : m ≤ s := by omega
    rw [sum_eq_single m (fun k _ hkm ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkm (by omega)), mul_zero])
        (fun hmem ↦ absurd (mem_range.mpr (by omega)) hmem),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h, mul_one,
      show s + s - (m + m) = 2 * (s - m) by omega, show m + m = 2 * m by omega,
      show (2 * m) / 2 = m by omega, show 2 * s - 2 * m = 2 * (s - m) by omega]
    rw [show (sqrt ((((2 * m).factorial * (2 * (s - m)).factorial : ℕ) : ℝ) /
          ((s.factorial * s.factorial : ℕ) : ℝ)) : ℂ) * ((1 / 2 : ℂ) ^ s * ((s.choose m : ℂ) *
          (-1 : ℂ) ^ m)) = ((sqrt ((((2 * m).factorial * (2 * (s - m)).factorial : ℕ) : ℝ) /
          ((s.factorial * s.factorial : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ s * (s.choose m : ℝ) *
          (-1 : ℝ) ^ m) : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity),
      mul_pow, mul_pow,
      show ((-1 : ℝ) ^ m) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
      mul_one, ← pow_mul, mul_comm s 2, pow_mul,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_pow, one_pow]
    simp_rw [Nat.cast_mul]
    rw [real_choose hms, real_choose (show m ≤ 2 * m by omega),
      real_choose (show s - m ≤ 2 * (s - m) by omega),
      show 2 * m - m = m by omega, show 2 * (s - m) - (s - m) = s - m by omega]
    field_simp [(by positivity : (s.factorial : ℝ) ≠ 0),
      (by positivity : (m.factorial : ℝ) ≠ 0), (by positivity : ((s - m).factorial : ℝ) ≠ 0)]
  · rw [sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hev ⟨x, by omega⟩), mul_zero],
      mul_zero, norm_zero, zero_pow two_ne_zero]

/-- Von Neumann entanglement entropy `S_N = -∑ n, λ_n ln λ_n` of the coupled-oscillator state. -/
def vonNeumannEntropyOsc (s₁ s₂ : ℕ) (R : ℝ) : ℝ :=
  ∑ n ∈ range (s₁ + s₂ + 1), Real.negMulLog (schmidtMode s₁ s₂ n R)
theorem vonNeumannEntropyOsc_def : vonNeumannEntropyOsc = fun s₁ s₂ R ↦
    ∑ n ∈ range (s₁ + s₂ + 1), Real.negMulLog (schmidtMode s₁ s₂ n R) := (rfl)
@[simp] theorem vonNeumannEntropyOsc_apply (s₁ s₂ : ℕ) (R : ℝ) :
    vonNeumannEntropyOsc s₁ s₂ R =
      ∑ n ∈ range (s₁ + s₂ + 1), Real.negMulLog (schmidtMode s₁ s₂ n R) := (rfl)

/-- Schmidt number (participation ratio) `K = (∑ n, λ_n^2)⁻¹` of the coupled-oscillator state. -/
def schmidtParam (s₁ s₂ : ℕ) (R : ℝ) : ℝ :=
  (∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R ^ 2)⁻¹
theorem schmidtParam_def : schmidtParam = fun s₁ s₂ R ↦
    (∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R ^ 2)⁻¹ := (rfl)
@[simp] theorem schmidtParam_apply (s₁ s₂ : ℕ) (R : ℝ) :
    schmidtParam s₁ s₂ R = (∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R ^ 2)⁻¹ := (rfl)

end PolyScope
end Papers.arxiv_2402_00806
