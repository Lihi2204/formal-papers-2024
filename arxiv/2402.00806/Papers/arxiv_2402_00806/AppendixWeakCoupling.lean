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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2402_00806.Hamiltonian
public import Papers.arxiv_2402_00806.JacobiSU2
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

/-!
# Weak-Coupling RWA Convergence, Second-Order Phase BCH Identities, and Appendix Errata

Formalizes two core analytical foundations of Section 2 and the Appendix of `arXiv:2402.00806` v1
under standard Lean axioms:

1. **Weak-coupling RWA justification (`{A₁₂, A₂₁, B, C} ≪ ħ ωᵢ`)**: on any finite Fock-space
   truncation `(Fin (M + 1) × Fin (M + 1))`, constructs the full Hermitian coupled-oscillator Fock
   matrix, its rotating-wave truncation, the counter-rotating commutator inverse solving
   `[H₀, W_cr] = V_cr`, and a non-asymptotic `ℓ²`-operator-norm and entrywise propagation bound
   proving convergence of `exp((-i t / ħ) H_full(λ))` to `exp((-i t / ħ) H_RWA(λ))` at Rabi
   timescales `t = τ / λ` as `λ → 0⁺`.
2. **Appendix BCH conjugation, diagonalization parameters, and errata**: proves exact second-order
   termination of `exp(i α x y)` conjugation on `∂₁₁`, `∂₂₂`, `∂₁₂` and on `eq1BHamiltonianOp`,
   proves the Appendix parameter identity `‖σ‖ / ω₁ = Ω √(1 + ε²)` of Eqs. (2B)–(5B), and
   proves standard-Lean-axioms discrepancy witnesses for Eq. (2B) degeneracies and resonance
   limits, Eq. (3B)/(4B) first-order `x ∂_x` terms vs. `hermiteTensor`, and the Eq. (1C) integral
   missing `1 / 2` Gaussian exponent factor.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_00806

open Finset Filter
open scoped Matrix Topology

/-! ## Finite-Cutoff Fock Matrices and Weak-Coupling RWA Convergence -/

/-- Uncoupled diagonal harmonic-oscillator Fock matrix on `Fin (M + 1) × Fin (M + 1)`. -/
def freeFockMatrix (ω₁ ω₂ ħ : ℝ) (M : ℕ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦ ((ħ * ω₁ * ((i.1.1 : ℝ) + 1 / 2) +
    ħ * ω₂ * ((i.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem freeFockMatrix_def :
    freeFockMatrix = fun ω₁ ω₂ ħ M ↦ Matrix.diagonal fun i : Fin (M + 1) × Fin (M + 1) ↦
      ((ħ * ω₁ * ((i.1.1 : ℝ) + 1 / 2) + ħ * ω₂ * ((i.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ) := (rfl)

@[simp]
theorem freeFockMatrix_apply (ω₁ ω₂ ħ : ℝ) (M : ℕ) (i j : Fin (M + 1) × Fin (M + 1)) :
    freeFockMatrix ω₁ ω₂ ħ M i j = if i = j then ((ħ * ω₁ * ((i.1.1 : ℝ) + 1 / 2) +
      ħ * ω₂ * ((i.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ) else 0 := by
  simp [freeFockMatrix_def, Matrix.diagonal_apply]

/-- Full Fock-space matrix of `dimlessHamiltonianOp` truncated at `0 ≤ n, m ≤ M`. -/
def fullFockMatrix (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦ fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C i.1.1 i.2.1 j.1.1 j.2.1

theorem fullFockMatrix_def :
    fullFockMatrix = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C M ↦
      Matrix.of fun (i j : Fin (M + 1) × Fin (M + 1)) ↦
        fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C i.1.1 i.2.1 j.1.1 j.2.1 := (rfl)

@[simp]
theorem fullFockMatrix_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ)
    (i j : Fin (M + 1) × Fin (M + 1)) :
    fullFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M i j =
      fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C i.1.1 i.2.1 j.1.1 j.2.1 := (rfl)

/-- Rotating-wave off-diagonal Fock interaction `V_rwa` (`β a₁ a₂† + γ a₁† a₂`). -/
def rwaPerturbFockMatrix (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦
    (if i.1.1 + 1 = j.1.1 ∧ i.2.1 = j.2.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
      (Real.sqrt ((j.1.1 : ℝ) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0) +
    (if i.1.1 = j.1.1 + 1 ∧ i.2.1 + 1 = j.2.1 then rwaGamma A₁₂ A₂₁ B C *
      (Real.sqrt (((j.1.1 : ℝ) + 1) * (j.2.1 : ℝ)) : ℂ) else 0)

theorem rwaPerturbFockMatrix_def :
    rwaPerturbFockMatrix = fun A₁₂ A₂₁ B C M ↦
      Matrix.of fun (i j : Fin (M + 1) × Fin (M + 1)) ↦
        (if i.1.1 + 1 = j.1.1 ∧ i.2.1 = j.2.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
          (Real.sqrt ((j.1.1 : ℝ) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0) +
        (if i.1.1 = j.1.1 + 1 ∧ i.2.1 + 1 = j.2.1 then rwaGamma A₁₂ A₂₁ B C *
          (Real.sqrt (((j.1.1 : ℝ) + 1) * (j.2.1 : ℝ)) : ℂ) else 0) := (rfl)

@[simp]
theorem rwaPerturbFockMatrix_apply (A₁₂ A₂₁ B C : ℂ) (M : ℕ)
    (i j : Fin (M + 1) × Fin (M + 1)) :
    rwaPerturbFockMatrix A₁₂ A₂₁ B C M i j =
      (if i.1.1 + 1 = j.1.1 ∧ i.2.1 = j.2.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
        (Real.sqrt ((j.1.1 : ℝ) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0) +
      (if i.1.1 = j.1.1 + 1 ∧ i.2.1 + 1 = j.2.1 then rwaGamma A₁₂ A₂₁ B C *
        (Real.sqrt (((j.1.1 : ℝ) + 1) * (j.2.1 : ℝ)) : ℂ) else 0) := (rfl)

/-- Truncated RWA Fock Hamiltonian `H₀ + V_rwa` on `Fin (M + 1) × Fin (M + 1)`. -/
def rwaTruncFockMatrix (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  freeFockMatrix ω₁ ω₂ ħ M + rwaPerturbFockMatrix A₁₂ A₂₁ B C M

theorem rwaTruncFockMatrix_def :
    rwaTruncFockMatrix = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C M ↦
      freeFockMatrix ω₁ ω₂ ħ M + rwaPerturbFockMatrix A₁₂ A₂₁ B C M := (rfl)

@[simp]
theorem rwaTruncFockMatrix_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ)
    (i j : Fin (M + 1) × Fin (M + 1)) :
    rwaTruncFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M i j =
      freeFockMatrix ω₁ ω₂ ħ M i j + rwaPerturbFockMatrix A₁₂ A₂₁ B C M i j := (rfl)

/-- Counter-rotating Fock interaction `V_cr` (`α a₁ a₂ + δ a₁† a₂†`). -/
def crFockMatrix (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦
    (if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then rwaAlpha A₁₂ A₂₁ B C *
      (Real.sqrt ((j.1.1 : ℝ) * (j.2.1 : ℝ)) : ℂ) else 0) +
    (if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1 then rwaDelta A₁₂ A₂₁ B C *
      (Real.sqrt (((j.1.1 : ℝ) + 1) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0)

theorem crFockMatrix_def :
    crFockMatrix = fun A₁₂ A₂₁ B C M ↦
      Matrix.of fun (i j : Fin (M + 1) × Fin (M + 1)) ↦
        (if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then rwaAlpha A₁₂ A₂₁ B C *
          (Real.sqrt ((j.1.1 : ℝ) * (j.2.1 : ℝ)) : ℂ) else 0) +
        (if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1 then rwaDelta A₁₂ A₂₁ B C *
          (Real.sqrt (((j.1.1 : ℝ) + 1) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0) := (rfl)

@[simp]
theorem crFockMatrix_apply (A₁₂ A₂₁ B C : ℂ) (M : ℕ) (i j : Fin (M + 1) × Fin (M + 1)) :
    crFockMatrix A₁₂ A₂₁ B C M i j =
      (if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then rwaAlpha A₁₂ A₂₁ B C *
        (Real.sqrt ((j.1.1 : ℝ) * (j.2.1 : ℝ)) : ℂ) else 0) +
      (if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1 then rwaDelta A₁₂ A₂₁ B C *
        (Real.sqrt (((j.1.1 : ℝ) + 1) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0) := (rfl)

/-- Commutator inverse `W_cr` solving `[H₀, W_cr] = V_cr`. -/
def crAntiCommMatrix (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦
    (if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then
      crFockMatrix A₁₂ A₂₁ B C M i j / (-((ħ * (ω₁ + ω₂) : ℝ) : ℂ)) else 0) +
    (if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1 then
      crFockMatrix A₁₂ A₂₁ B C M i j / ((ħ * (ω₁ + ω₂) : ℝ) : ℂ) else 0)

theorem crAntiCommMatrix_def :
    crAntiCommMatrix = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C M ↦
      Matrix.of fun (i j : Fin (M + 1) × Fin (M + 1)) ↦
        (if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then
          crFockMatrix A₁₂ A₂₁ B C M i j / (-((ħ * (ω₁ + ω₂) : ℝ) : ℂ)) else 0) +
        (if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1 then
          crFockMatrix A₁₂ A₂₁ B C M i j / ((ħ * (ω₁ + ω₂) : ℝ) : ℂ) else 0) := (rfl)

@[simp]
theorem crAntiCommMatrix_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ)
    (i j : Fin (M + 1) × Fin (M + 1)) :
    crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M i j =
      (if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then
        crFockMatrix A₁₂ A₂₁ B C M i j / (-((ħ * (ω₁ + ω₂) : ℝ) : ℂ)) else 0) +
      (if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1 then
        crFockMatrix A₁₂ A₂₁ B C M i j / ((ħ * (ω₁ + ω₂) : ℝ) : ℂ) else 0) := (rfl)

/-- Exact decomposition `H_full = H_RWA + V_cr`. -/
theorem fullFockMatrix_eq_rwaTrunc_add_cr (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    fullFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M =
      rwaTruncFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M + crFockMatrix A₁₂ A₂₁ B C M := by
  ext i j
  simp only [Matrix.add_apply, fullFockMatrix_apply, fockMatrixElem_apply, rwaTruncFockMatrix_apply,
    freeFockMatrix_apply, rwaPerturbFockMatrix_apply, crFockMatrix_apply]
  have h0 : (if i = j then ((ħ * ω₁ * ((i.1.1 : ℝ) + 1 / 2) +
      ħ * ω₂ * ((i.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ) else 0) =
      if i.1.1 = j.1.1 ∧ i.2.1 = j.2.1 then ((ħ * ω₁ * ((j.1.1 : ℝ) + 1 / 2) +
        ħ * ω₂ * ((j.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ¬(i.1.1 = j.1.1 ∧ i.2.1 = j.2.1) := fun ⟨h1, h2⟩ ↦
        hij (Prod.ext (Fin.ext h1) (Fin.ext h2))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have h1 : (if i.1.1 = j.1.1 - 1 ∧ i.2.1 = j.2.1 - 1 then rwaAlpha A₁₂ A₂₁ B C *
      (Real.sqrt ((j.1.1 : ℝ) * (j.2.1 : ℝ)) : ℂ) else 0) =
      if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then rwaAlpha A₁₂ A₂₁ B C *
        (Real.sqrt ((j.1.1 : ℝ) * (j.2.1 : ℝ)) : ℂ) else 0 := by
    by_cases hA : i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hA h]
    · by_cases hB : i.1.1 = j.1.1 - 1 ∧ i.2.1 = j.2.1 - 1
      · rcases (show j.1.1 = 0 ∨ j.2.1 = 0 by omega) with hj | hj <;>
          simp [hB, hj]
      · simp [hA, hB]
  have h2 : (if i.1.1 = j.1.1 - 1 ∧ i.2.1 = j.2.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
      (Real.sqrt ((j.1.1 : ℝ) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0) =
      if i.1.1 + 1 = j.1.1 ∧ i.2.1 = j.2.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
        (Real.sqrt ((j.1.1 : ℝ) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0 := by
    by_cases hA : i.1.1 + 1 = j.1.1 ∧ i.2.1 = j.2.1 + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hA h]
    · by_cases hB : i.1.1 = j.1.1 - 1 ∧ i.2.1 = j.2.1 + 1
      · have hj0 : j.1.1 = 0 := by omega
        simp [hB, hj0]
      · simp [hA, hB]
  have h3 : (if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 - 1 then rwaGamma A₁₂ A₂₁ B C *
      (Real.sqrt (((j.1.1 : ℝ) + 1) * (j.2.1 : ℝ)) : ℂ) else 0) =
      if i.1.1 = j.1.1 + 1 ∧ i.2.1 + 1 = j.2.1 then rwaGamma A₁₂ A₂₁ B C *
        (Real.sqrt (((j.1.1 : ℝ) + 1) * (j.2.1 : ℝ)) : ℂ) else 0 := by
    by_cases hA : i.1.1 = j.1.1 + 1 ∧ i.2.1 + 1 = j.2.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hA h]
    · by_cases hB : i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 - 1
      · have hj0 : j.2.1 = 0 := by omega
        simp [hB, hj0]
      · simp [hA, hB]
  rw [h0, h1, h2, h3]; ring

/-- On any fixed total-excitation sector `S ≤ M`, `rwaTruncFockMatrix` reproduces
`rwaFockMatrix`. -/
theorem rwaTruncFockMatrix_sector_eq (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) {M S : ℕ} (hSM : S ≤ M)
    (a b : Fin (S + 1)) :
    rwaTruncFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M
        (⟨a.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp a.2) hSM)⟩,
          ⟨S - a.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le S a.1) hSM)⟩)
        (⟨b.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp b.2) hSM)⟩,
          ⟨S - b.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le S b.1) hSM)⟩) =
      rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S a b := by
  rw [rwaTruncFockMatrix_apply, freeFockMatrix_apply, rwaPerturbFockMatrix_apply,
    rwaFockMatrix_apply, fockMatrixElem_apply]
  have ha := Nat.lt_succ_iff.mp a.2; have hb := Nat.lt_succ_iff.mp b.2
  have hdiag : (if (((⟨a.1, Nat.lt_succ_of_le (ha.trans hSM)⟩,
          ⟨S - a.1, Nat.lt_succ_of_le ((Nat.sub_le S a.1).trans hSM)⟩) :
            Fin (M + 1) × Fin (M + 1)) =
        (⟨b.1, Nat.lt_succ_of_le (hb.trans hSM)⟩,
          ⟨S - b.1, Nat.lt_succ_of_le ((Nat.sub_le S b.1).trans hSM)⟩)) then
        ((ħ * ω₁ * ((a.1 : ℝ) + 1 / 2) + ħ * ω₂ * ((S - a.1 : ℕ) + 1 / 2) : ℝ) : ℂ) else 0) =
      if a.1 = b.1 ∧ S - a.1 = S - b.1 then ((ħ * ω₁ * ((b.1 : ℝ) + 1 / 2) +
        ħ * ω₂ * ((S - b.1 : ℕ) + 1 / 2) : ℝ) : ℂ) else 0 := by
    by_cases hab : a.1 = b.1
    · have hEq : (((⟨a.1, Nat.lt_succ_of_le (ha.trans hSM)⟩,
            ⟨S - a.1, Nat.lt_succ_of_le ((Nat.sub_le S a.1).trans hSM)⟩) :
              Fin (M + 1) × Fin (M + 1)) =
          (⟨b.1, Nat.lt_succ_of_le (hb.trans hSM)⟩,
            ⟨S - b.1, Nat.lt_succ_of_le ((Nat.sub_le S b.1).trans hSM)⟩)) :=
        Prod.ext (Fin.ext hab) (Fin.ext (congrArg (S - ·) hab))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hEq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hab, congrArg (S - ·) hab⟩ h), hab]
    · have hNe : ¬(((⟨a.1, Nat.lt_succ_of_le (ha.trans hSM)⟩,
            ⟨S - a.1, Nat.lt_succ_of_le ((Nat.sub_le S a.1).trans hSM)⟩) :
              Fin (M + 1) × Fin (M + 1)) =
          (⟨b.1, Nat.lt_succ_of_le (hb.trans hSM)⟩,
            ⟨S - b.1, Nat.lt_succ_of_le ((Nat.sub_le S b.1).trans hSM)⟩)) := fun h ↦
        hab (congrArg (fun p : Fin (M + 1) × Fin (M + 1) ↦ p.1.1) h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hNe),
        ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ absurd h hab)]
  have hα : (if a.1 = b.1 - 1 ∧ S - a.1 = S - b.1 - 1 then rwaAlpha A₁₂ A₂₁ B C *
      (Real.sqrt ((b.1 : ℝ) * ((S - b.1 : ℕ) : ℝ)) : ℂ) else 0) = 0 := by
    split_ifs <;> [rcases (show b.1 = 0 ∨ S - b.1 = 0 by omega) with h | h <;> simp [h]; rfl]
  have hδ : (if a.1 = b.1 + 1 ∧ S - a.1 = S - b.1 + 1 then rwaDelta A₁₂ A₂₁ B C *
      (Real.sqrt (((b.1 : ℝ) + 1) * (((S - b.1 : ℕ) : ℝ) + 1)) : ℂ) else 0) = 0 := by
    split_ifs <;> [omega; rfl]
  have hβ : (if a.1 + 1 = b.1 ∧ S - a.1 = S - b.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
      (Real.sqrt ((b.1 : ℝ) * (((S - b.1 : ℕ) : ℝ) + 1)) : ℂ) else 0) =
      if a.1 = b.1 - 1 ∧ S - a.1 = S - b.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
        (Real.sqrt ((b.1 : ℝ) * (((S - b.1 : ℕ) : ℝ) + 1)) : ℂ) else 0 := by
    by_cases h1 : a.1 + 1 = b.1 ∧ S - a.1 = S - b.1 + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, h1.2⟩ h]
    · by_cases h2 : a.1 = b.1 - 1 ∧ S - a.1 = S - b.1 + 1
      · have hb0 : b.1 = 0 := by omega
        simp [h2, hb0]
      · simp [h1, h2]
  have hγ : (if a.1 = b.1 + 1 ∧ S - a.1 + 1 = S - b.1 then rwaGamma A₁₂ A₂₁ B C *
      (Real.sqrt (((b.1 : ℝ) + 1) * ((S - b.1 : ℕ) : ℝ)) : ℂ) else 0) =
      if a.1 = b.1 + 1 ∧ S - a.1 = S - b.1 - 1 then rwaGamma A₁₂ A₂₁ B C *
        (Real.sqrt (((b.1 : ℝ) + 1) * ((S - b.1 : ℕ) : ℝ)) : ℂ) else 0 := by
    by_cases h1 : a.1 = b.1 + 1 ∧ S - a.1 + 1 = S - b.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, by omega⟩ h]
    · by_cases h2 : a.1 = b.1 + 1 ∧ S - a.1 = S - b.1 - 1
      · have hb0 : S - b.1 = 0 := by omega
        simp [h2, hb0]
      · simp [h1, h2]
  rw [hdiag, hα, hδ, hβ, hγ]; ring

private lemma star_rwa_couplings {A₁₂ A₂₁ B C : ℂ} (hA₁₂ : A₁₂.re = 0) (hA₂₁ : A₂₁.re = 0)
    (hB : B.im = 0) (hC : C.im = 0) :
    star (rwaAlpha A₁₂ A₂₁ B C) = rwaDelta A₁₂ A₂₁ B C ∧
      star (rwaBeta A₁₂ A₂₁ B C) = rwaGamma A₁₂ A₂₁ B C := by
  have hconj : ∀ z : ℂ, z.re = 0 → star z = -z := fun z hz ↦ Complex.ext
    (by simp [hz]) (by simp)
  have hconjR : ∀ z : ℂ, z.im = 0 → star z = z := fun z hz ↦ Complex.ext
    (by simp) (by simp [hz])
  simp only [rwaAlpha_apply, rwaDelta_apply, rwaBeta_apply, rwaGamma_apply, star_div₀, star_add,
    star_sub, star_neg, hconj A₁₂ hA₁₂, hconj A₂₁ hA₂₁, hconjR B hB, hconjR C hC]
  rw [show star (2 : ℂ) = 2 by simp]
  exact ⟨by ring, by ring⟩

/-- `rwaTruncFockMatrix` is Hermitian whenever `A₁₂.re = A₂₁.re` and `B.im = C.im`. -/
theorem isHermitian_rwaTruncFockMatrix (ω₁ ω₂ ħ : ℝ) {A₁₂ A₂₁ B C : ℂ}
    (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im) (M : ℕ) :
    (rwaTruncFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M).IsHermitian := by
  have hbg : star (rwaBeta A₁₂ A₂₁ B C) = rwaGamma A₁₂ A₂₁ B C := by
    simp only [rwaBeta_apply, rwaGamma_apply, Complex.star_def, Complex.ext_iff,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.add_im, Complex.sub_im,
      Complex.neg_im]
    exact ⟨by linarith, by linarith⟩
  have hgb : star (rwaGamma A₁₂ A₂₁ B C) = rwaBeta A₁₂ A₂₁ B C := by rw [← hbg, star_star]
  ext i j
  simp only [Matrix.conjTranspose_apply, rwaTruncFockMatrix_apply, freeFockMatrix_apply,
    rwaPerturbFockMatrix_apply, star_add]
  have hd : star (if j = i then ((ħ * ω₁ * ((j.1.1 : ℝ) + 1 / 2) +
      ħ * ω₂ * ((j.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ) else 0) =
      if i = j then ((ħ * ω₁ * ((i.1.1 : ℝ) + 1 / 2) +
        ħ * ω₂ * ((i.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ) else 0 := by
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have h1 : star (if j.1.1 + 1 = i.1.1 ∧ j.2.1 = i.2.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
      (Real.sqrt ((i.1.1 : ℝ) * ((i.2.1 : ℝ) + 1)) : ℂ) else 0) =
      if i.1.1 = j.1.1 + 1 ∧ i.2.1 + 1 = j.2.1 then rwaGamma A₁₂ A₂₁ B C *
        (Real.sqrt (((j.1.1 : ℝ) + 1) * (j.2.1 : ℝ)) : ℂ) else 0 := by
    split_ifs with ha hb hb
    · rw [star_mul, hbg, Complex.star_def, Complex.conj_ofReal,
        show (i.1.1 : ℝ) = (j.1.1 : ℝ) + 1 by exact_mod_cast ha.1.symm,
        show (j.2.1 : ℝ) = (i.2.1 : ℝ) + 1 by exact_mod_cast ha.2]; ring_nf
    · exfalso; exact hb ⟨ha.1.symm, ha.2.symm⟩
    · exfalso; exact ha ⟨hb.1.symm, hb.2.symm⟩
    · simp
  have h2 : star (if j.1.1 = i.1.1 + 1 ∧ j.2.1 + 1 = i.2.1 then rwaGamma A₁₂ A₂₁ B C *
      (Real.sqrt (((i.1.1 : ℝ) + 1) * (i.2.1 : ℝ)) : ℂ) else 0) =
      if i.1.1 + 1 = j.1.1 ∧ i.2.1 = j.2.1 + 1 then rwaBeta A₁₂ A₂₁ B C *
        (Real.sqrt ((j.1.1 : ℝ) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0 := by
    split_ifs with ha hb hb
    · rw [star_mul, hgb, Complex.star_def, Complex.conj_ofReal,
        show (j.1.1 : ℝ) = (i.1.1 : ℝ) + 1 by exact_mod_cast ha.1,
        show (i.2.1 : ℝ) = (j.2.1 : ℝ) + 1 by exact_mod_cast ha.2.symm]; ring_nf
    · exfalso; exact hb ⟨ha.1.symm, ha.2.symm⟩
    · exfalso; exact ha ⟨hb.1.symm, hb.2.symm⟩
    · simp
  rw [hd, h1, h2]; ring

/-- `fullFockMatrix` is Hermitian for purely imaginary `A₁₂, A₂₁` and real `B, C`. -/
theorem isHermitian_fullFockMatrix_of_imag_real (ω₁ ω₂ ħ : ℝ) {A₁₂ A₂₁ B C : ℂ}
    (hA₁₂ : A₁₂.re = 0) (hA₂₁ : A₂₁.re = 0) (hB : B.im = 0) (hC : C.im = 0) (M : ℕ) :
    (fullFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M).IsHermitian := by
  have ⟨hαδ, _⟩ := star_rwa_couplings hA₁₂ hA₂₁ hB hC
  have hδα : star (rwaDelta A₁₂ A₂₁ B C) = rwaAlpha A₁₂ A₂₁ B C := by rw [← hαδ, star_star]
  have hrwa := isHermitian_rwaTruncFockMatrix ω₁ ω₂ ħ (hA₁₂.trans hA₂₁.symm) (hB.trans hC.symm) M
  rw [fullFockMatrix_eq_rwaTrunc_add_cr]
  refine hrwa.add ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, crFockMatrix_apply, star_add]
  have h1 : star (if j.1.1 + 1 = i.1.1 ∧ j.2.1 + 1 = i.2.1 then rwaAlpha A₁₂ A₂₁ B C *
      (Real.sqrt ((i.1.1 : ℝ) * (i.2.1 : ℝ)) : ℂ) else 0) =
      if i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1 then rwaDelta A₁₂ A₂₁ B C *
        (Real.sqrt (((j.1.1 : ℝ) + 1) * ((j.2.1 : ℝ) + 1)) : ℂ) else 0 := by
    split_ifs with ha hb hb
    · rw [star_mul, hαδ, Complex.star_def, Complex.conj_ofReal,
        show (i.1.1 : ℝ) = (j.1.1 : ℝ) + 1 by exact_mod_cast ha.1.symm,
        show (i.2.1 : ℝ) = (j.2.1 : ℝ) + 1 by exact_mod_cast ha.2.symm]; ring
    · exfalso; exact hb ⟨ha.1.symm, ha.2.symm⟩
    · exfalso; exact ha ⟨hb.1.symm, hb.2.symm⟩
    · simp
  have h2 : star (if j.1.1 = i.1.1 + 1 ∧ j.2.1 = i.2.1 + 1 then rwaDelta A₁₂ A₂₁ B C *
      (Real.sqrt (((i.1.1 : ℝ) + 1) * ((i.2.1 : ℝ) + 1)) : ℂ) else 0) =
      if i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1 then rwaAlpha A₁₂ A₂₁ B C *
        (Real.sqrt ((j.1.1 : ℝ) * (j.2.1 : ℝ)) : ℂ) else 0 := by
    split_ifs with ha hb hb
    · rw [star_mul, hδα, Complex.star_def, Complex.conj_ofReal,
        show (j.1.1 : ℝ) = (i.1.1 : ℝ) + 1 by exact_mod_cast ha.1,
        show (j.2.1 : ℝ) = (i.2.1 : ℝ) + 1 by exact_mod_cast ha.2]; ring
    · exfalso; exact hb ⟨ha.1.symm, ha.2.symm⟩
    · exfalso; exact ha ⟨hb.1.symm, hb.2.symm⟩
    · simp
  rw [h1, h2]; ring

/-- Exact commutator relation `[H₀, W_cr] = V_cr` whenever `ħ * (ω₁ + ω₂) ≠ 0`. -/
theorem freeFockMatrix_comm_crAntiCommMatrix {ω₁ ω₂ ħ : ℝ} (hħ : ħ ≠ 0) (hω : ω₁ + ω₂ ≠ 0)
    (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    freeFockMatrix ω₁ ω₂ ħ M * crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M -
      crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M * freeFockMatrix ω₁ ω₂ ħ M =
      crFockMatrix A₁₂ A₂₁ B C M := by
  have hdenom : ((ħ * (ω₁ + ω₂) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hħ hω)
  ext i j
  let E : Fin (M + 1) × Fin (M + 1) → ℂ := fun p ↦
    ((ħ * ω₁ * ((p.1.1 : ℝ) + 1 / 2) + ħ * ω₂ * ((p.2.1 : ℝ) + 1 / 2) : ℝ) : ℂ)
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    sum_eq_single i (fun k _ hki ↦ by simp [freeFockMatrix_apply, hki.symm])
      (fun hm ↦ absurd (mem_univ i) hm),
    sum_eq_single j (fun k _ hkj ↦ by simp [freeFockMatrix_apply, hkj])
      (fun hm ↦ absurd (mem_univ j) hm)]
  simp only [freeFockMatrix_apply, ↓reduceIte, crAntiCommMatrix_apply]
  change E i * _ - _ * E j = _
  by_cases h1 : i.1.1 + 1 = j.1.1 ∧ i.2.1 + 1 = j.2.1
  · have h2 : ¬(i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1) := by omega
    have hE : E i - E j = -((ħ * (ω₁ + ω₂) : ℝ) : ℂ) := by
      dsimp [E]; push_cast
      rw [show (j.1.1 : ℂ) = (i.1.1 : ℂ) + 1 by exact_mod_cast h1.1.symm,
        show (j.2.1 : ℂ) = (i.2.1 : ℂ) + 1 by exact_mod_cast h1.2.symm]; ring
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2),
      add_zero]
    rw [show E i * (crFockMatrix A₁₂ A₂₁ B C M i j / -((ħ * (ω₁ + ω₂) : ℝ) : ℂ)) -
        crFockMatrix A₁₂ A₂₁ B C M i j / -((ħ * (ω₁ + ω₂) : ℝ) : ℂ) * E j =
        (E i - E j) / -((ħ * (ω₁ + ω₂) : ℝ) : ℂ) * crFockMatrix A₁₂ A₂₁ B C M i j by ring,
      hE, div_self (neg_ne_zero.mpr hdenom), one_mul]
  · by_cases h2 : i.1.1 = j.1.1 + 1 ∧ i.2.1 = j.2.1 + 1
    · have hE : E i - E j = ((ħ * (ω₁ + ω₂) : ℝ) : ℂ) := by
        dsimp [E]; push_cast
        rw [show (i.1.1 : ℂ) = (j.1.1 : ℂ) + 1 by exact_mod_cast h2.1,
          show (i.2.1 : ℂ) = (j.2.1 : ℂ) + 1 by exact_mod_cast h2.2]; ring
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), zero_add]
      rw [show E i * (crFockMatrix A₁₂ A₂₁ B C M i j / ((ħ * (ω₁ + ω₂) : ℝ) : ℂ)) -
          crFockMatrix A₁₂ A₂₁ B C M i j / ((ħ * (ω₁ + ω₂) : ℝ) : ℂ) * E j =
          (E i - E j) / ((ħ * (ω₁ + ω₂) : ℝ) : ℂ) * crFockMatrix A₁₂ A₂₁ B C M i j by ring,
        hE, div_self hdenom, one_mul]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2), crFockMatrix_apply,
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]; ring

private lemma l2OpNorm_exp_hermitian_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (u : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖NormedSpace.exp ((Complex.I * (u : ℂ)) • H)‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  let U := NormedSpace.exp ((Complex.I * (u : ℂ)) • H)
  have hUstar : Uᴴ = NormedSpace.exp (-((Complex.I * (u : ℂ)) • H)) := by
    rw [← Matrix.exp_conjTranspose]; congr 1
    rw [Matrix.conjTranspose_smul, hH.eq, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, mul_neg, mul_comm (u : ℂ) Complex.I, neg_smul]
  have hUU : Uᴴ * U = 1 := by
    rw [hUstar, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl H).smul_left _).smul_right _).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, hUU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- Non-asymptotic `ℓ²`-operator-norm bound between full and RWA Fock propagators. -/
theorem norm_exp_fullFockMatrix_sub_rwaTrunc_le {ω₁ ω₂ ħ : ℝ} (hħ : ħ ≠ 0) (hω : ω₁ + ω₂ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA₁₂ : A₁₂.re = 0) (hA₂₁ : A₂₁.re = 0) (hB : B.im = 0) (hC : C.im = 0)
    (M : ℕ) (t : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖NormedSpace.exp
          (((-Complex.I * (t : ℂ) / (ħ : ℂ)) • fullFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M)) -
        NormedSpace.exp
          (((-Complex.I * (t : ℂ) / (ħ : ℂ)) • rwaTruncFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M))‖ ≤
      2 * ‖crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M‖ + |t / ħ| *
        ‖(rwaPerturbFockMatrix A₁₂ A₂₁ B C M + crFockMatrix A₁₂ A₂₁ B C M) *
            crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M -
          crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M * rwaPerturbFockMatrix A₁₂ A₂₁ B C M‖ := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ
      (Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let Hfull := fullFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M
  let Hrwa := rwaTruncFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M
  let W := crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M
  let Q := (rwaPerturbFockMatrix A₁₂ A₂₁ B C M + crFockMatrix A₁₂ A₂₁ B C M) * W -
    W * rwaPerturbFockMatrix A₁₂ A₂₁ B C M
  have hfullH : Hfull.IsHermitian :=
    isHermitian_fullFockMatrix_of_imag_real ω₁ ω₂ ħ hA₁₂ hA₂₁ hB hC M
  have hrwaH : Hrwa.IsHermitian :=
    isHermitian_rwaTruncFockMatrix ω₁ ω₂ ħ (hA₁₂.trans hA₂₁.symm) (hB.trans hC.symm) M
  let A_f : Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
    (-Complex.I * (t : ℂ) / (ħ : ℂ)) • Hfull
  let A_r : Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
    (-Complex.I * (t : ℂ) / (ħ : ℂ)) • Hrwa
  let g : ℝ → Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ := fun u ↦
    NormedSpace.exp ((1 - u) • A_f) * (1 - W) * NormedSpace.exp (u • A_r)
  have hderiv : ∀ u : ℝ, HasDerivAt g
      (((-(Complex.I * (t : ℂ) / (ħ : ℂ))) • (NormedSpace.exp ((1 - u) • A_f) * Q *
        NormedSpace.exp (u • A_r)))) u := fun u ↦ by
    have hL : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp ((1 - v) • A_f))
        (-(NormedSpace.exp ((1 - u) • A_f) * A_f)) u := by
      have hexp : ∀ v : ℝ, NormedSpace.exp ((1 - v) • A_f) =
          NormedSpace.exp A_f * NormedSpace.exp (v • (-A_f)) := fun v ↦ by
        rw [sub_smul, one_smul, sub_eq_add_neg, ← smul_neg]
        exact Matrix.exp_add_of_commute A_f (v • (-A_f))
          ((Commute.refl A_f).neg_right.smul_right v)
      simp_rw [hexp]
      refine ((hasDerivAt_exp_smul_const (-A_f) u).const_mul (NormedSpace.exp A_f)).congr_deriv ?_
      simp only [Matrix.mul_neg, ← Matrix.mul_assoc, ← hexp u]
    have hR : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • A_r))
        (NormedSpace.exp (u • A_r) * A_r) u := hasDerivAt_exp_smul_const A_r u
    refine (((hL.mul_const (1 - W)).mul hR).congr_deriv ?_)
    have hcomm : A_r * NormedSpace.exp (u • A_r) = NormedSpace.exp (u • A_r) * A_r := by
      rw [← smul_eq_mul, ← smul_eq_mul]; exact (hasDerivAt_exp_smul_const' A_r u).unique
        (hasDerivAt_exp_smul_const A_r u)
    have hcomm' : NormedSpace.exp (u • A_r) * A_r = A_r * NormedSpace.exp (u • A_r) := hcomm.symm
    have hMat : Hfull * (1 - W) - (1 - W) * Hrwa = -Q := by
      have hcommW := freeFockMatrix_comm_crAntiCommMatrix hħ hω A₁₂ A₂₁ B C M
      have hf : Hfull = freeFockMatrix ω₁ ω₂ ħ M +
          (rwaPerturbFockMatrix A₁₂ A₂₁ B C M + crFockMatrix A₁₂ A₂₁ B C M) := by
        dsimp [Hfull]; rw [fullFockMatrix_eq_rwaTrunc_add_cr, rwaTruncFockMatrix_def, add_assoc]
      have hr : Hrwa = freeFockMatrix ω₁ ω₂ ħ M + rwaPerturbFockMatrix A₁₂ A₂₁ B C M := rfl
      dsimp [Q, W]
      calc Hfull * (1 - W) - (1 - W) * Hrwa
          = (Hfull - Hrwa) - (Hfull * W - W * Hrwa) := by noncomm_ring
        _ = crFockMatrix A₁₂ A₂₁ B C M - (freeFockMatrix ω₁ ω₂ ħ M * W -
              W * freeFockMatrix ω₁ ω₂ ħ M + Q) := by
            rw [hf, hr]; dsimp [Q, W]; noncomm_ring
        _ = -Q := by rw [hcommW]; abel
    calc -(NormedSpace.exp ((1 - u) • A_f) * A_f) * (1 - W) * NormedSpace.exp (u • A_r) +
          NormedSpace.exp ((1 - u) • A_f) * (1 - W) * (NormedSpace.exp (u • A_r) * A_r)
        = NormedSpace.exp ((1 - u) • A_f) * (-A_f * (1 - W) + (1 - W) * A_r) *
            NormedSpace.exp (u • A_r) := by
          rw [hcomm']; simp only [Matrix.mul_assoc]; noncomm_ring
      _ = NormedSpace.exp ((1 - u) • A_f) *
            ((Complex.I * (t : ℂ) / (ħ : ℂ)) • (Hfull * (1 - W) - (1 - W) * Hrwa)) *
            NormedSpace.exp (u • A_r) := by
          congr 2; dsimp [A_f, A_r]
          rw [neg_mul, smul_mul_assoc, mul_smul_comm, ← smul_neg, ← smul_add,
            show -(Hfull * (1 - W)) + (1 - W) * Hrwa = -(Hfull * (1 - W) - (1 - W) * Hrwa) by
              abel,
            smul_neg, ← neg_smul]
          congr 1; ring
      _ = (-(Complex.I * (t : ℂ) / (ħ : ℂ))) •
            (NormedSpace.exp ((1 - u) • A_f) * Q * NormedSpace.exp (u • A_r)) := by
          rw [hMat, smul_neg, Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc,
            ← neg_smul]
  have hU_f : ∀ u : ℝ, ‖NormedSpace.exp ((1 - u) • A_f)‖ ≤ 1 := fun u ↦ by
    rw [show (1 - u) • A_f = (Complex.I * ((-t * (1 - u) / ħ : ℝ) : ℂ)) • Hfull by
      dsimp [A_f]; rw [← smul_assoc, Complex.real_smul]; congr 1; push_cast; ring]
    exact l2OpNorm_exp_hermitian_le_one hfullH _
  have hU_r : ∀ u : ℝ, ‖NormedSpace.exp (u • A_r)‖ ≤ 1 := fun u ↦ by
    rw [show u • A_r = (Complex.I * ((-t * u / ħ : ℝ) : ℂ)) • Hrwa by
      dsimp [A_r]; rw [← smul_assoc, Complex.real_smul]; congr 1; push_cast; ring]
    exact l2OpNorm_exp_hermitian_le_one hrwaH _
  have hmv : ‖g 1 - g 0‖ ≤ |t / ħ| * ‖Q‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u _ ↦ by
        rw [norm_smul, norm_neg, Complex.norm_div, Complex.norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hU_f u) (norm_nonneg Q)))
          (norm_nonneg _))).trans (by nlinarith [norm_nonneg Q, hU_r u]))
  have hdiff : NormedSpace.exp A_f - NormedSpace.exp A_r =
      (NormedSpace.exp A_f * W - W * NormedSpace.exp A_r) - (g 1 - g 0) := by
    dsimp [g]; simp only [sub_self, sub_zero, zero_smul, one_smul, NormedSpace.exp_zero,
      one_mul, mul_one]; noncomm_ring
  rw [hdiff]
  refine (norm_sub_le _ _).trans ?_
  have hW : ‖NormedSpace.exp A_f * W - W * NormedSpace.exp A_r‖ ≤ 2 * ‖W‖ := by
    have h1 := (norm_mul_le (NormedSpace.exp A_f) W).trans
      (mul_le_mul_of_nonneg_right (by simpa using hU_f 0) (norm_nonneg W))
    have h2 := (norm_mul_le W (NormedSpace.exp A_r)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hU_r 1) (norm_nonneg W))
    exact (norm_sub_le _ _).trans (by linarith)
  linarith [hmv]

/-- Entrywise weak-coupling error bound between full and RWA propagators on any finite
cutoff `M`. -/
theorem norm_entry_exp_full_sub_rwa_le {ω₁ ω₂ ħ : ℝ} (hħ : ħ ≠ 0) (hω : ω₁ + ω₂ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA₁₂ : A₁₂.re = 0) (hA₂₁ : A₂₁.re = 0) (hB : B.im = 0) (hC : C.im = 0)
    (M : ℕ) (t : ℝ) (i j : Fin (M + 1) × Fin (M + 1)) :
    open scoped Matrix.Norms.L2Operator in
    ‖NormedSpace.exp
          (((-Complex.I * (t : ℂ) / (ħ : ℂ)) • fullFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M)) i j -
        NormedSpace.exp
          (((-Complex.I * (t : ℂ) / (ħ : ℂ)) • rwaTruncFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M)) i j‖ ≤
      2 * ‖crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M‖ + |t / ħ| *
        ‖(rwaPerturbFockMatrix A₁₂ A₂₁ B C M + crFockMatrix A₁₂ A₂₁ B C M) *
            crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M -
          crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M * rwaPerturbFockMatrix A₁₂ A₂₁ B C M‖ :=
  (Matrix.norm_apply_le_l2_opNorm _ i j).trans
    (norm_exp_fullFockMatrix_sub_rwaTrunc_le hħ hω hA₁₂ hA₂₁ hB hC M t)

private lemma scale_rwaAlpha (lamC : ℂ) (A₁₂ A₂₁ B C : ℂ) :
    rwaAlpha (lamC * A₁₂) (lamC * A₂₁) (lamC * B) (lamC * C) =
      lamC * rwaAlpha A₁₂ A₂₁ B C := by
  simp only [rwaAlpha_apply]; ring
private lemma scale_rwaBeta (lamC : ℂ) (A₁₂ A₂₁ B C : ℂ) :
    rwaBeta (lamC * A₁₂) (lamC * A₂₁) (lamC * B) (lamC * C) =
      lamC * rwaBeta A₁₂ A₂₁ B C := by
  simp only [rwaBeta_apply]; ring
private lemma scale_rwaGamma (lamC : ℂ) (A₁₂ A₂₁ B C : ℂ) :
    rwaGamma (lamC * A₁₂) (lamC * A₂₁) (lamC * B) (lamC * C) =
      lamC * rwaGamma A₁₂ A₂₁ B C := by
  simp only [rwaGamma_apply]; ring
private lemma scale_rwaDelta (lamC : ℂ) (A₁₂ A₂₁ B C : ℂ) :
    rwaDelta (lamC * A₁₂) (lamC * A₂₁) (lamC * B) (lamC * C) =
      lamC * rwaDelta A₁₂ A₂₁ B C := by
  simp only [rwaDelta_apply]; ring

private lemma smul_rwaPerturbFockMatrix (lamR : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    rwaPerturbFockMatrix ((lamR : ℂ) * A₁₂) ((lamR : ℂ) * A₂₁)
        ((lamR : ℂ) * B) ((lamR : ℂ) * C) M =
      lamR • rwaPerturbFockMatrix A₁₂ A₂₁ B C M := by
  ext i j; simp only [rwaPerturbFockMatrix_apply, Matrix.smul_apply, Complex.real_smul,
    scale_rwaBeta, scale_rwaGamma]; split_ifs <;> ring

private lemma smul_crFockMatrix (lamR : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    crFockMatrix ((lamR : ℂ) * A₁₂) ((lamR : ℂ) * A₂₁) ((lamR : ℂ) * B) ((lamR : ℂ) * C) M =
      lamR • crFockMatrix A₁₂ A₂₁ B C M := by
  ext i j; simp only [crFockMatrix_apply, Matrix.smul_apply, Complex.real_smul,
    scale_rwaAlpha, scale_rwaDelta]; split_ifs <;> ring

private lemma smul_crAntiCommMatrix (lamR ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (M : ℕ) :
    crAntiCommMatrix ω₁ ω₂ ħ ((lamR : ℂ) * A₁₂) ((lamR : ℂ) * A₂₁)
        ((lamR : ℂ) * B) ((lamR : ℂ) * C) M =
      lamR • crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M := by
  ext i j; simp only [crAntiCommMatrix_apply, smul_crFockMatrix, Matrix.smul_apply,
    Complex.real_smul]; split_ifs <;> ring

/-- Weak-coupling asymptotic theorem: at Rabi timescale `t = τ / λ` as `λ → 0⁺`, every Fock
transition amplitude of `fullFockMatrix` converges to the corresponding `rwaTruncFockMatrix`
amplitude. -/
theorem tendsto_exp_fullFockMatrix_sub_rwa_zero {ω₁ ω₂ ħ : ℝ} (hħ : 0 < ħ) (hω₁ : 0 < ω₁)
    (hω₂ : 0 < ω₂) {A₁₂ A₂₁ B C : ℂ} (hA₁₂ : A₁₂.re = 0) (hA₂₁ : A₂₁.re = 0) (hB : B.im = 0)
    (hC : C.im = 0) (M : ℕ) (τ : ℝ) (i j : Fin (M + 1) × Fin (M + 1)) :
    Tendsto (fun lamR : ℝ ↦
      ‖NormedSpace.exp (((-Complex.I * ((τ / lamR : ℝ) : ℂ) / (ħ : ℂ)) •
          fullFockMatrix ω₁ ω₂ ħ ((lamR : ℂ) * A₁₂) ((lamR : ℂ) * A₂₁)
            ((lamR : ℂ) * B) ((lamR : ℂ) * C) M)) i j -
        NormedSpace.exp (((-Complex.I * ((τ / lamR : ℝ) : ℂ) / (ħ : ℂ)) •
          rwaTruncFockMatrix ω₁ ω₂ ħ ((lamR : ℂ) * A₁₂) ((lamR : ℂ) * A₂₁)
            ((lamR : ℂ) * B) ((lamR : ℂ) * C) M)) i j‖)
      (𝓝[>] 0) (𝓝 0) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ
      (Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let W0 := crAntiCommMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C M
  let Q0 := (rwaPerturbFockMatrix A₁₂ A₂₁ B C M + crFockMatrix A₁₂ A₂₁ B C M) * W0 -
    W0 * rwaPerturbFockMatrix A₁₂ A₂₁ B C M
  let K : ℝ := 2 * ‖W0‖ + |τ| / ħ * ‖Q0‖
  have hK : Tendsto (fun lamR : ℝ ↦ K * lamR) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := K)).mul
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK
  filter_upwards [self_mem_nhdsWithin] with lamR hlam
  have hlamPos : 0 < lamR := hlam
  have hA1 : ((lamR : ℂ) * A₁₂).re = 0 := by simp [hA₁₂]
  have hA2 : ((lamR : ℂ) * A₂₁).re = 0 := by simp [hA₂₁]
  have hB1 : ((lamR : ℂ) * B).im = 0 := by simp [hB]
  have hC1 : ((lamR : ℂ) * C).im = 0 := by simp [hC]
  have hbound := norm_entry_exp_full_sub_rwa_le hħ.ne' (by linarith : ω₁ + ω₂ ≠ 0)
    hA1 hA2 hB1 hC1 M (τ / lamR) i j
  rw [smul_rwaPerturbFockMatrix, smul_crFockMatrix, smul_crAntiCommMatrix, ← smul_add,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    ← smul_sub, ← smul_sub, smul_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlamPos,
    Real.norm_eq_abs, abs_of_pos (mul_pos hlamPos hlamPos)] at hbound
  have htau : |τ / lamR / ħ| = (|τ| / ħ) * lamR⁻¹ := by
    rw [abs_div, abs_div, abs_of_pos hlamPos, abs_of_pos hħ]; ring
  rw [htau] at hbound
  refine hbound.trans_eq ?_
  change _ = (2 * ‖W0‖ + |τ| / ħ * ‖Q0‖) * lamR
  dsimp [W0, Q0]; field_simp [hlamPos.ne', hħ.ne']

/-! ## Second-Order BCH Phase Conjugation and Appendix Parameters -/

private lemma partial₁_eq_fderiv_loc {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (q : ℝ × ℝ) :
    partial₁ ψ q = fderiv ℝ ψ q (1, 0) := by
  rw [partial₁_apply]
  exact ((hψ q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv

private lemma partial₂_eq_fderiv_loc {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (q : ℝ × ℝ) :
    partial₂ ψ q = fderiv ℝ ψ q (0, 1) := by
  rw [partial₂_apply]
  exact ((hψ q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv

private lemma partial₁_hasDerivAt_p1 {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (p : ℝ × ℝ) :
    HasDerivAt (fun u ↦ partial₁ ψ (u, p.2)) (partial₁₁ ψ p) p.1 := by
  have hd : Differentiable ℝ (partial₁ ψ) := by
    rw [show partial₁ ψ = fun q ↦ fderiv ℝ ψ q (1, 0) from
      funext (partial₁_eq_fderiv_loc (hψ.differentiable (by norm_num)))]
    exact ((hψ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const (1, 0))
  rw [partial₁₁_apply, partial₁_eq_fderiv_loc hd p]
  exact (hd p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma partial₂_hasDerivAt_p2 {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (p : ℝ × ℝ) :
    HasDerivAt (fun v ↦ partial₂ ψ (p.1, v)) (partial₂₂ ψ p) p.2 := by
  have hd : Differentiable ℝ (partial₂ ψ) := by
    rw [show partial₂ ψ = fun q ↦ fderiv ℝ ψ q (0, 1) from
      funext (partial₂_eq_fderiv_loc (hψ.differentiable (by norm_num)))]
    exact ((hψ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const (0, 1))
  rw [partial₂₂_apply, partial₂_eq_fderiv_loc hd p]
  exact (hd p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma partial₂_hasDerivAt_p1 {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (p : ℝ × ℝ) :
    HasDerivAt (fun u ↦ partial₂ ψ (u, p.2)) (partial₁₂ ψ p) p.1 := by
  have hd : Differentiable ℝ (partial₂ ψ) := by
    rw [show partial₂ ψ = fun q ↦ fderiv ℝ ψ q (0, 1) from
      funext (partial₂_eq_fderiv_loc (hψ.differentiable (by norm_num)))]
    exact ((hψ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const (0, 1))
  rw [partial₁₂_apply, partial₁_eq_fderiv_loc hd p]
  exact (hd p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- Exact second-order BCH conjugation of `∂₁₁` under `phaseMul α` (zero 3rd-order term). -/
theorem partial₁₁_phaseMul_conj (α : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (p : ℝ × ℝ) :
    phaseMul α (partial₁₁ (phaseMul (-α) ψ)) p = partial₁₁ ψ p -
      2 * Complex.I * (α : ℂ) * (p.2 : ℂ) * partial₁ ψ p -
      ((α ^ 2 * p.2 ^ 2 : ℝ) : ℂ) * ψ p := by
  have h1 : ∀ q, phaseMul α (partial₁ (phaseMul (-α) ψ)) q =
      partial₁ ψ q - Complex.I * (α : ℂ) * (q.2 : ℂ) * ψ q := fun q ↦
    partial₁_phaseMul_conj α (hψ.of_le (by norm_num)) q
  have hdψ : HasDerivAt (fun u ↦ ψ (u, p.2)) (partial₁ ψ p) p.1 := by
    rw [partial₁_eq_fderiv_loc (hψ.differentiable (by norm_num)) p]
    exact (hψ.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hcont : ContDiff ℝ 2 (fun r ↦ partial₁ ψ r - Complex.I * (α : ℂ) * (r.2 : ℂ) * ψ r) := by
    have hp1 : ContDiff ℝ 2 (partial₁ ψ) := by
      rw [show partial₁ ψ = fun q ↦ fderiv ℝ ψ q (1, 0) from
        funext (partial₁_eq_fderiv_loc (hψ.differentiable (by norm_num)))]
      exact (hψ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    exact hp1.sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
      (hψ.of_le (by norm_num)))
  have hsub := partial₁_phaseMul_conj α hcont p
  have hfn : partial₁ (phaseMul (-α) ψ) = fun q ↦ phaseMul (-α)
      (fun r ↦ partial₁ ψ r - Complex.I * (α : ℂ) * (r.2 : ℂ) * ψ r) q := funext fun q ↦ by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (Complex.I * (α : ℂ) * (q.1 : ℂ) * (q.2 : ℂ)))
    rw [← phaseMul_apply, h1 q, phaseMul_apply, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * (α : ℂ) * (q.1 : ℂ) * (q.2 : ℂ) +
        Complex.I * ((-α : ℝ) : ℂ) * (q.1 : ℂ) * (q.2 : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  conv_lhs => rw [phaseMul_apply, partial₁₁_apply, ← phaseMul_apply, hfn]
  rw [hsub]
  have hd_combo : partial₁ (fun r ↦ partial₁ ψ r - Complex.I * (α : ℂ) * (r.2 : ℂ) * ψ r) p =
      partial₁₁ ψ p - Complex.I * (α : ℂ) * (p.2 : ℂ) * partial₁ ψ p := by
    rw [partial₁_apply]
    exact ((partial₁_hasDerivAt_p1 hψ p).fun_sub (hdψ.const_mul
      (Complex.I * (α : ℂ) * (p.2 : ℂ)))).deriv
  rw [hd_combo]; push_cast
  linear_combination ((α : ℂ) ^ 2 * (p.2 : ℂ) ^ 2 * ψ p) * Complex.I_sq

/-- Exact second-order BCH conjugation of `∂₂₂` under `phaseMul α` (zero 3rd-order term). -/
theorem partial₂₂_phaseMul_conj (α : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (p : ℝ × ℝ) :
    phaseMul α (partial₂₂ (phaseMul (-α) ψ)) p = partial₂₂ ψ p -
      2 * Complex.I * (α : ℂ) * (p.1 : ℂ) * partial₂ ψ p -
      ((α ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * ψ p := by
  have h2 : ∀ q, phaseMul α (partial₂ (phaseMul (-α) ψ)) q =
      partial₂ ψ q - Complex.I * (α : ℂ) * (q.1 : ℂ) * ψ q := fun q ↦
    partial₂_phaseMul_conj α (hψ.of_le (by norm_num)) q
  have hdψ : HasDerivAt (fun v ↦ ψ (p.1, v)) (partial₂ ψ p) p.2 := by
    rw [partial₂_eq_fderiv_loc (hψ.differentiable (by norm_num)) p]
    exact (hψ.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hcont : ContDiff ℝ 2 (fun r ↦ partial₂ ψ r - Complex.I * (α : ℂ) * (r.1 : ℂ) * ψ r) := by
    have hp2 : ContDiff ℝ 2 (partial₂ ψ) := by
      rw [show partial₂ ψ = fun q ↦ fderiv ℝ ψ q (0, 1) from
        funext (partial₂_eq_fderiv_loc (hψ.differentiable (by norm_num)))]
      exact (hψ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    exact hp2.sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul
      (hψ.of_le (by norm_num)))
  have hsub := partial₂_phaseMul_conj α hcont p
  have hfn : partial₂ (phaseMul (-α) ψ) = fun q ↦ phaseMul (-α)
      (fun r ↦ partial₂ ψ r - Complex.I * (α : ℂ) * (r.1 : ℂ) * ψ r) q := funext fun q ↦ by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (Complex.I * (α : ℂ) * (q.1 : ℂ) * (q.2 : ℂ)))
    rw [← phaseMul_apply, h2 q, phaseMul_apply, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * (α : ℂ) * (q.1 : ℂ) * (q.2 : ℂ) +
        Complex.I * ((-α : ℝ) : ℂ) * (q.1 : ℂ) * (q.2 : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  conv_lhs => rw [phaseMul_apply, partial₂₂_apply, ← phaseMul_apply, hfn]
  rw [hsub]
  have hd_combo : partial₂ (fun r ↦ partial₂ ψ r - Complex.I * (α : ℂ) * (r.1 : ℂ) * ψ r) p =
      partial₂₂ ψ p - Complex.I * (α : ℂ) * (p.1 : ℂ) * partial₂ ψ p := by
    rw [partial₂_apply]
    exact ((partial₂_hasDerivAt_p2 hψ p).fun_sub (hdψ.const_mul
      (Complex.I * (α : ℂ) * (p.1 : ℂ)))).deriv
  rw [hd_combo]; push_cast
  linear_combination ((α : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 * ψ p) * Complex.I_sq

/-- Exact second-order BCH conjugation of `∂₁₂` under `phaseMul α` (zero 3rd-order term). -/
theorem partial₁₂_phaseMul_conj (α : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (p : ℝ × ℝ) :
    phaseMul α (partial₁₂ (phaseMul (-α) ψ)) p = partial₁₂ ψ p -
      Complex.I * (α : ℂ) * ((p.1 : ℂ) * partial₁ ψ p + (p.2 : ℂ) * partial₂ ψ p + ψ p) -
      ((α ^ 2 * p.1 * p.2 : ℝ) : ℂ) * ψ p := by
  have h2 : ∀ q, phaseMul α (partial₂ (phaseMul (-α) ψ)) q =
      partial₂ ψ q - Complex.I * (α : ℂ) * (q.1 : ℂ) * ψ q := fun q ↦
    partial₂_phaseMul_conj α (hψ.of_le (by norm_num)) q
  have hdψ : HasDerivAt (fun u ↦ ψ (u, p.2)) (partial₁ ψ p) p.1 := by
    rw [partial₁_eq_fderiv_loc (hψ.differentiable (by norm_num)) p]
    exact (hψ.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hcont : ContDiff ℝ 2 (fun r ↦ partial₂ ψ r - Complex.I * (α : ℂ) * (r.1 : ℂ) * ψ r) := by
    have hp2 : ContDiff ℝ 2 (partial₂ ψ) := by
      rw [show partial₂ ψ = fun q ↦ fderiv ℝ ψ q (0, 1) from
        funext (partial₂_eq_fderiv_loc (hψ.differentiable (by norm_num)))]
      exact (hψ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    exact hp2.sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul
      (hψ.of_le (by norm_num)))
  have hsub := partial₁_phaseMul_conj α hcont p
  have hfn : partial₂ (phaseMul (-α) ψ) = fun q ↦ phaseMul (-α)
      (fun r ↦ partial₂ ψ r - Complex.I * (α : ℂ) * (r.1 : ℂ) * ψ r) q := funext fun q ↦ by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (Complex.I * (α : ℂ) * (q.1 : ℂ) * (q.2 : ℂ)))
    rw [← phaseMul_apply, h2 q, phaseMul_apply, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * (α : ℂ) * (q.1 : ℂ) * (q.2 : ℂ) +
        Complex.I * ((-α : ℝ) : ℂ) * (q.1 : ℂ) * (q.2 : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  conv_lhs => rw [phaseMul_apply, partial₁₂_apply, ← phaseMul_apply, hfn]
  rw [hsub]
  have hd_u : HasDerivAt (fun u : ℝ ↦ Complex.I * (α : ℂ) * (u : ℂ) * ψ (u, p.2))
      (Complex.I * (α : ℂ) * (ψ p + (p.1 : ℂ) * partial₁ ψ p)) p.1 := by
    have hx := ((hasDerivAt_id p.1).ofReal_comp).const_mul (Complex.I * (α : ℂ))
    exact (hx.fun_mul hdψ).congr_deriv (by
      change Complex.I * (α : ℂ) * ((1 : ℝ) : ℂ) * ψ (p.1, p.2) +
          Complex.I * (α : ℂ) * (p.1 : ℂ) * partial₁ ψ p = _
      push_cast; ring)
  have hd_combo : partial₁ (fun r ↦ partial₂ ψ r - Complex.I * (α : ℂ) * (r.1 : ℂ) * ψ r) p =
      partial₁₂ ψ p - Complex.I * (α : ℂ) * (ψ p + (p.1 : ℂ) * partial₁ ψ p) := by
    rw [partial₁_apply]; exact ((partial₂_hasDerivAt_p1 hψ p).fun_sub hd_u).deriv
  rw [hd_combo]; push_cast
  linear_combination ((α : ℂ) ^ 2 * (p.1 : ℂ) * (p.2 : ℂ) * ψ p) * Complex.I_sq

/-- Exact second-order BCH conjugation of `eq1BHamiltonianOp` under `phaseMul α`. -/
theorem phaseMul_eq1BHamiltonianOp_conj (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ B C : ℂ) (θ δ α : ℝ)
    {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (p : ℝ × ℝ) :
    phaseMul α (eq1BHamiltonianOp ω₁ ω₂ A₁₂ A₂₁ B C θ δ (phaseMul (-α) ψ)) p =
      ((1 / 2 : ℝ) : ℂ) * ((ω₁xSq ω₁ ω₂ B θ δ + coeffB ω₁ ω₂ C θ δ * ((α ^ 2 : ℝ) : ℂ) -
          2 * Complex.I * (α : ℂ) * Ap12 ω₁ ω₂ A₁₂ A₂₁ θ δ) * ((p.1 ^ 2 : ℝ) : ℂ) * ψ p -
        coeffA ω₁ ω₂ C θ δ * partial₁₁ ψ p) +
      ((1 / 2 : ℝ) : ℂ) * ((ω₂ySq ω₁ ω₂ B θ δ + coeffA ω₁ ω₂ C θ δ * ((α ^ 2 : ℝ) : ℂ) -
          2 * Complex.I * (α : ℂ) * Ap21 ω₁ ω₂ A₁₂ A₂₁ θ δ) * ((p.2 ^ 2 : ℝ) : ℂ) * ψ p -
        coeffB ω₁ ω₂ C θ δ * partial₂₂ ψ p) +
      (Ap11 ω₁ ω₂ A₁₂ A₂₁ θ δ - Complex.I * (α : ℂ) * Cp ω₁ ω₂ C θ δ) *
        (p.1 : ℂ) * partial₁ ψ p +
      (Ap22 ω₁ ω₂ A₁₂ A₂₁ θ δ - Complex.I * (α : ℂ) * Cp ω₁ ω₂ C θ δ) *
        (p.2 : ℂ) * partial₂ ψ p +
      (Ap12 ω₁ ω₂ A₁₂ A₂₁ θ δ + Complex.I * (α : ℂ) * coeffB ω₁ ω₂ C θ δ) *
        (p.1 : ℂ) * partial₂ ψ p +
      (Ap21 ω₁ ω₂ A₁₂ A₂₁ θ δ + Complex.I * (α : ℂ) * coeffA ω₁ ω₂ C θ δ) *
        (p.2 : ℂ) * partial₁ ψ p +
      (Bp ω₁ ω₂ B θ δ - Cp ω₁ ω₂ C θ δ * ((α ^ 2 : ℝ) : ℂ) -
        Complex.I * (α : ℂ) * (Ap11 ω₁ ω₂ A₁₂ A₂₁ θ δ + Ap22 ω₁ ω₂ A₁₂ A₂₁ θ δ)) *
        (p.1 : ℂ) * (p.2 : ℂ) * ψ p +
      Cp ω₁ ω₂ C θ δ * partial₁₂ ψ p -
      Complex.I * (α : ℂ) * Cp ω₁ ω₂ C θ δ * ψ p := by
  have hp1 := partial₁_phaseMul_conj α (hψ.of_le (by norm_num)) p
  have hp2 := partial₂_phaseMul_conj α (hψ.of_le (by norm_num)) p
  have hp11 := partial₁₁_phaseMul_conj α hψ p
  have hp22 := partial₂₂_phaseMul_conj α hψ p
  have hp12 := partial₁₂_phaseMul_conj α hψ p
  have hcancel : phaseMul α (phaseMul (-α) ψ) p = ψ p := by
    rw [phaseMul_apply, phaseMul_apply, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * (α : ℂ) * (p.1 : ℂ) * (p.2 : ℂ) +
        Complex.I * ((-α : ℝ) : ℂ) * (p.1 : ℂ) * (p.2 : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  rw [phaseMul_apply, eq1BHamiltonianOp_apply]
  set e : ℂ := Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ) * (p.2 : ℂ))
  have hl0 : e * phaseMul (-α) ψ p = ψ p := by
    rw [← phaseMul_apply α (phaseMul (-α) ψ) p]; exact hcancel
  simp_rw [phaseMul_apply] at hp1 hp2 hp11 hp22 hp12
  have hl1 : e * partial₁ (phaseMul (-α) ψ) p =
      partial₁ ψ p - Complex.I * (α : ℂ) * (p.2 : ℂ) * ψ p := hp1
  have hl2 : e * partial₂ (phaseMul (-α) ψ) p =
      partial₂ ψ p - Complex.I * (α : ℂ) * (p.1 : ℂ) * ψ p := hp2
  have hl11 : e * partial₁₁ (phaseMul (-α) ψ) p = partial₁₁ ψ p -
      2 * Complex.I * (α : ℂ) * (p.2 : ℂ) * partial₁ ψ p -
      ((α ^ 2 * p.2 ^ 2 : ℝ) : ℂ) * ψ p := hp11
  have hl22 : e * partial₂₂ (phaseMul (-α) ψ) p = partial₂₂ ψ p -
      2 * Complex.I * (α : ℂ) * (p.1 : ℂ) * partial₂ ψ p -
      ((α ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * ψ p := hp22
  have hl12 : e * partial₁₂ (phaseMul (-α) ψ) p = partial₁₂ ψ p -
      Complex.I * (α : ℂ) * ((p.1 : ℂ) * partial₁ ψ p + (p.2 : ℂ) * partial₂ ψ p + ψ p) -
      ((α ^ 2 * p.1 * p.2 : ℝ) : ℂ) * ψ p := hp12
  linear_combination (norm := (push_cast; ring))
    ((1 / 2 : ℝ) : ℂ) * ω₁xSq ω₁ ω₂ B θ δ * ((p.1 ^ 2 : ℝ) : ℂ) * hl0 -
    ((1 / 2 : ℝ) : ℂ) * coeffA ω₁ ω₂ C θ δ * hl11 +
    ((1 / 2 : ℝ) : ℂ) * ω₂ySq ω₁ ω₂ B θ δ * ((p.2 ^ 2 : ℝ) : ℂ) * hl0 -
    ((1 / 2 : ℝ) : ℂ) * coeffB ω₁ ω₂ C θ δ * hl22 +
    Ap11 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) * hl1 +
    Ap22 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.2 : ℂ) * hl2 +
    Ap12 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) * hl2 +
    Ap21 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.2 : ℂ) * hl1 +
    Bp ω₁ ω₂ B θ δ * (p.1 : ℂ) * (p.2 : ℂ) * hl0 +
    Cp ω₁ ω₂ C θ δ * hl12

/-- Appendix Eq. (2B)–(5B) splitting parameter `ε₁ = Δω / (cos(2θ₁) ‖A₁₂ - A₂₁‖)`. -/
def appendixEps1 (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ B C : ℂ) : ℝ :=
  (ω₂ - ω₁) / (Real.cos (2 * (Real.arctan (‖B - C‖ / (ω₂ - ω₁)) / 2)) * ‖A₁₂ - A₂₁‖)

theorem appendixEps1_def :
    appendixEps1 = fun ω₁ ω₂ A₁₂ A₂₁ B C ↦
      (ω₂ - ω₁) / (Real.cos (2 * (Real.arctan (‖B - C‖ / (ω₂ - ω₁)) / 2)) * ‖A₁₂ - A₂₁‖) :=
  (rfl)

@[simp]
theorem appendixEps1_apply (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ B C : ℂ) :
    appendixEps1 ω₁ ω₂ A₁₂ A₂₁ B C =
      (ω₂ - ω₁) / (Real.cos (2 * (Real.arctan (‖B - C‖ / (ω₂ - ω₁)) / 2)) * ‖A₁₂ - A₂₁‖) :=
  (rfl)

/-- Appendix Eq. (5B) identity: `Ω √(1 + ε²) = ‖A₁₂ - A₂₁‖ √(1 + ε₁²)` when `Δω ≠ 0` and
`A₁₂ ≠ A₂₁`. -/
theorem appendix_eq5B_identity {ω₁ ω₂ : ℝ} (hΔ : ω₂ - ω₁ ≠ 0) {A₁₂ A₂₁ B C : ℂ}
    (hA : A₁₂ - A₂₁ ≠ 0) :
    Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) *
        Real.sqrt (1 + ((ω₂ - ω₁) / Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2)) ^ 2) =
      ‖A₁₂ - A₂₁‖ * Real.sqrt (1 + appendixEps1 ω₁ ω₂ A₁₂ A₂₁ B C ^ 2) := by
  have hcos : Real.cos (2 * (Real.arctan (‖B - C‖ / (ω₂ - ω₁)) / 2)) =
      1 / Real.sqrt (1 + (‖B - C‖ / (ω₂ - ω₁)) ^ 2) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arctan]
  have hnormA : ‖A₁₂ - A₂₁‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have hrad : Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) ≠ 0 := by positivity
  have heps_sq : appendixEps1 ω₁ ω₂ A₁₂ A₂₁ B C ^ 2 =
      ((ω₂ - ω₁) ^ 2 + ‖B - C‖ ^ 2) / ‖A₁₂ - A₂₁‖ ^ 2 := by
    rw [appendixEps1_apply, hcos, div_pow, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by positivity), div_pow]
    field_simp [hΔ, hnormA]
  have hrhs_sq : (‖A₁₂ - A₂₁‖ * Real.sqrt (1 + appendixEps1 ω₁ ω₂ A₁₂ A₂₁ B C ^ 2)) ^ 2 =
      (ω₂ - ω₁) ^ 2 + ‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), heps_sq]
    field_simp [hnormA]; ring
  have hlhs_sq : (Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) *
      Real.sqrt (1 + ((ω₂ - ω₁) / Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2)) ^ 2)) ^ 2 =
      (ω₂ - ω₁) ^ 2 + ‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
    simp (disch := positivity) only [Real.sq_sqrt]
    field_simp [hrad]; ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hlhs_sq.trans hrhs_sq.symm)

/-! ## Appendix Discrepancy Witnesses (Standard Lean Axioms Only) -/

private lemma cos_two_arctan_half_eq {x : ℝ} {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Real.cos (2 * (Real.arctan (x / Δ) / 2)) = |Δ| / Real.sqrt (Δ ^ 2 + x ^ 2) := by
  rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arctan]
  have hden : 1 + (x / Δ) ^ 2 = (Δ ^ 2 + x ^ 2) / Δ ^ 2 := by field_simp [hΔ]
  rw [hden, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, one_div_div]

/-- Discrepancy witness for Appendix Eq. (2B): (i) at resonance `ω₁ = ω₂` (`B ≠ C`), the
`tan 2θ₁ = ‖B - C‖ / Δω` equation has no real solution, `cos 2θ₁ → 0`, and `ε₁` exhibits a
nonzero jump discontinuity `±‖B - C‖ / ‖A₁₂ - A₂₁‖`; (ii) at `B = C` (`ω₁ ≠ ω₂`), `tan 2θ₁ = 0`
in `cot 2θ₁`; (iii) at `A₁₂ = A₂₁` (`ω₁ ≠ ω₂`), the denominator of `ε₁` vanishes; and (iv)
`schmidtMode` remains completely regular on all these degeneracies. -/
theorem appendix_eq2B_singularity :
    (∀ ω : ℝ, ∀ B C : ℂ, B ≠ C → (¬ ∃ t : ℝ, (ω - ω) * t = ‖B - C‖) ∧
      (∀ θ₁ : ℝ, (ω - ω) * Real.sin (2 * θ₁) = ‖B - C‖ * Real.cos (2 * θ₁) →
        Real.cos (2 * θ₁) = 0)) ∧
    (∀ {B C : ℂ}, B ≠ C →
      Tendsto (fun Δ : ℝ ↦ Real.cos (2 * (Real.arctan (‖B - C‖ / Δ) / 2))) (𝓝[≠] 0) (𝓝 0)) ∧
    (∀ ω : ℝ, ∀ {A₁₂ A₂₁ B C : ℂ}, B ≠ C → A₁₂ ≠ A₂₁ →
      Tendsto (fun Δ : ℝ ↦ appendixEps1 ω (ω + Δ) A₁₂ A₂₁ B C)
        (𝓝[>] 0) (𝓝 (‖B - C‖ / ‖A₁₂ - A₂₁‖)) ∧
      Tendsto (fun Δ : ℝ ↦ appendixEps1 ω (ω + Δ) A₁₂ A₂₁ B C)
        (𝓝[<] 0) (𝓝 (-(‖B - C‖ / ‖A₁₂ - A₂₁‖)))) ∧
    (∀ ω₁ ω₂ : ℝ, ω₁ ≠ ω₂ → ∀ B : ℂ,
      Real.tan (2 * (Real.arctan (‖B - B‖ / (ω₂ - ω₁)) / 2)) = 0) ∧
    (∀ ω₁ ω₂ : ℝ, ω₁ ≠ ω₂ → ∀ A B C : ℂ,
      Real.cos (2 * (Real.arctan (‖B - C‖ / (ω₂ - ω₁)) / 2)) * ‖A - A‖ = 0) ∧
    (∀ n : ℕ, n ≤ 2 →
      schmidtMode 1 1 n (reflectionCoeff (rabiFreq 1 0 0 1 0) 0 (Real.pi / 2)) =
        if n = 1 then 0 else 1 / 2) := by
  refine ⟨fun ω B C hBC ↦ ⟨fun ⟨t, ht⟩ ↦ ?_, fun θ₁ hθ ↦ ?_⟩,
    fun {B C} hBC ↦ ?_, fun ω {A₁₂ A₂₁ B C} hBC hA ↦ ?_,
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp, fun n hn ↦ ?_⟩
  · have hpos : 0 < ‖B - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC)
    simp only [sub_self, zero_mul] at ht; linarith
  · have hpos : ‖B - C‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hBC)
    simp only [sub_self, zero_mul] at hθ
    exact (mul_eq_zero.mp hθ.symm).resolve_left hpos
  · have hBC_pos : 0 < ‖B - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC)
    have hcont : Continuous (fun Δ : ℝ ↦ |Δ| / Real.sqrt (Δ ^ 2 + ‖B - C‖ ^ 2)) :=
      continuous_abs.div (Continuous.sqrt ((continuous_pow 2).add continuous_const))
        fun Δ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have h0 : |0| / Real.sqrt ((0 : ℝ) ^ 2 + ‖B - C‖ ^ 2) = 0 := by simp
    refine (h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
    exact (cos_two_arctan_half_eq hΔ).symm
  · have hBC_pos : 0 < ‖B - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC)
    have hA_pos : ‖A₁₂ - A₂₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA)
    have hcont_pos : Continuous
        (fun Δ : ℝ ↦ Real.sqrt (Δ ^ 2 + ‖B - C‖ ^ 2) / ‖A₁₂ - A₂₁‖) :=
      ((Continuous.sqrt ((continuous_pow 2).add continuous_const)).div_const _)
    have hcont_neg : Continuous
        (fun Δ : ℝ ↦ -(Real.sqrt (Δ ^ 2 + ‖B - C‖ ^ 2) / ‖A₁₂ - A₂₁‖)) := hcont_pos.neg
    have h0p : Real.sqrt ((0 : ℝ) ^ 2 + ‖B - C‖ ^ 2) / ‖A₁₂ - A₂₁‖ =
        ‖B - C‖ / ‖A₁₂ - A₂₁‖ := by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
    have h0n : -(Real.sqrt ((0 : ℝ) ^ 2 + ‖B - C‖ ^ 2) / ‖A₁₂ - A₂₁‖) =
        -(‖B - C‖ / ‖A₁₂ - A₂₁‖) := by rw [h0p]
    constructor
    · refine (h0p ▸ (hcont_pos.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
      rw [appendixEps1_apply, add_sub_cancel_left, cos_two_arctan_half_eq hΔ.ne',
        abs_of_pos hΔ]
      have hsq : Real.sqrt (Δ ^ 2 + ‖B - C‖ ^ 2) ≠ 0 := by positivity
      field_simp [hΔ.ne', hA_pos, hsq]
    · refine (h0n ▸ (hcont_neg.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ < 0)
      rw [appendixEps1_apply, add_sub_cancel_left, cos_two_arctan_half_eq hΔ.ne,
        abs_of_neg hΔ]
      have hsq : Real.sqrt (Δ ^ 2 + ‖B - C‖ ^ 2) ≠ 0 := by positivity
      field_simp [hΔ.ne, hA_pos, hsq]
  · have hR : reflectionCoeff (rabiFreq 1 0 0 1 0) 0 (Real.pi / 2) = 1 / 2 := by
      simp only [reflectionCoeff_apply, rabiFreq_apply, sub_zero, norm_one, one_pow, norm_zero,
        zero_pow two_ne_zero, add_zero, Real.sqrt_one, div_one, one_mul, mul_one]
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
        div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hR]
    have h11 := schmidtMode_one_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · rw [h11.1]; norm_num
    · rw [h11.2.1]; norm_num
    · rw [h11.2.2]; norm_num

/-- Any nonzero first-order term `c * x₁ * ∂₁` or `c * x₂ * ∂₂` (dropped in Eq. (4B)) fails to
preserve `hermiteTensor 0 0` up to a scalar eigenenergy. -/
theorem eq4B_first_order_not_hermite_eigen {c : ℂ} (hc : c ≠ 0) :
    (¬ ∃ E : ℂ, ∀ p : ℝ × ℝ,
        c * (p.1 : ℂ) * partial₁ (hermiteTensor 0 0) p = E * hermiteTensor 0 0 p) ∧
    (¬ ∃ E : ℂ, ∀ p : ℝ × ℝ,
        c * (p.2 : ℂ) * partial₂ (hermiteTensor 0 0) p = E * hermiteTensor 0 0 p) := by
  have hh0 : ∀ x : ℝ × ℝ, hermiteTensor 0 0 x ≠ 0 := fun x ↦ by
    rw [hermiteTensor_apply, TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_zero]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (div_ne_zero (Real.exp_pos _).ne' (by positivity))
      (div_ne_zero (Real.exp_pos _).ne' (by positivity)))
  have hp1 : ∀ x : ℝ × ℝ, partial₁ (hermiteTensor 0 0) x = -(x.1 : ℂ) * hermiteTensor 0 0 x := by
    intro x
    have h := annihilOp₁_hermiteTensor 0 0 x
    rw [annihilOp₁_apply] at h; simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero,
      zero_mul] at h
    have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h0 := (mul_eq_zero.mp h).resolve_left hs2
    linear_combination h0
  have hp2 : ∀ x : ℝ × ℝ, partial₂ (hermiteTensor 0 0) x = -(x.2 : ℂ) * hermiteTensor 0 0 x := by
    intro x
    have h := annihilOp₂_hermiteTensor 0 0 x
    rw [annihilOp₂_apply] at h; simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero,
      zero_mul] at h
    have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h0 := (mul_eq_zero.mp h).resolve_left hs2
    linear_combination h0
  constructor
  · rintro ⟨E, hE⟩
    have h00 := hE (0, 0)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul] at h00
    have hEz : E = 0 := (mul_eq_zero.mp h00.symm).resolve_right (hh0 (0, 0))
    have h10 := hE (1, 0)
    rw [hEz, zero_mul, hp1] at h10
    simp only [Complex.ofReal_one, mul_one, one_mul, neg_mul, mul_neg, neg_eq_zero] at h10
    exact (mul_ne_zero hc (hh0 (1, 0))) h10
  · rintro ⟨E, hE⟩
    have h00 := hE (0, 0)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul] at h00
    have hEz : E = 0 := (mul_eq_zero.mp h00.symm).resolve_right (hh0 (0, 0))
    have h01 := hE (0, 1)
    rw [hEz, zero_mul, hp2] at h01
    simp only [Complex.ofReal_one, mul_one, one_mul, neg_mul, mul_neg, neg_eq_zero] at h01
    exact (mul_ne_zero hc (hh0 (0, 1))) h01

/-- Discrepancy witness for Appendix Eqs. (3B)–(4B): (i) any nonzero first-order `x ∂_x` or
`y ∂_y` term fails to preserve `hermiteTensor 0 0` as claimed in Eq. (4B); (ii) the conjugated
`phaseMul_eq1BHamiltonianOp_conj` coefficient `Ap11 - I α Cp` does not generally vanish; and
(iii) the constant shift `-I α Cp` from conjugating `Cp ∂₁₂` has nonzero imaginary part for real
`α ≠ 0` and `C ≠ 0`. -/
theorem appendix_eq3B_eq4B_discrepancy :
    (∀ {c : ℂ}, c ≠ 0 →
      (¬ ∃ E : ℂ, ∀ p : ℝ × ℝ,
          c * (p.1 : ℂ) * partial₁ (hermiteTensor 0 0) p = E * hermiteTensor 0 0 p) ∧
      (¬ ∃ E : ℂ, ∀ p : ℝ × ℝ,
          c * (p.2 : ℂ) * partial₂ (hermiteTensor 0 0) p = E * hermiteTensor 0 0 p)) ∧
    (Ap11 1 1 Complex.I 0 (Real.pi / 4) 0 -
      Complex.I * ((1 : ℝ) : ℂ) * Cp 1 1 0 (Real.pi / 4) 0 ≠ 0) ∧
    (∀ {α C : ℝ}, α ≠ 0 → C ≠ 0 →
      (-Complex.I * (α : ℂ) * Cp 1 1 (C : ℂ) 0 0).im ≠ 0) := by
  refine ⟨fun hc ↦ eq4B_first_order_not_hermite_eigen hc, ?_, fun {α C} hα hC ↦ ?_⟩
  · simp only [Ap11_apply, Cp_apply, add_zero, div_one, mul_one, Real.sqrt_one,
      Complex.ofReal_one, zero_mul, mul_zero, show (2 * (Real.pi / 4) : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num [Complex.ext_iff]
  · simp only [Cp_apply, mul_zero, add_zero, Real.sin_zero, Real.cos_zero,
      Real.sqrt_one, Complex.ofReal_one, div_one, mul_one, zero_div, neg_zero]
    have him : (-Complex.I * (α : ℂ) * ((0 : ℝ) + (C : ℂ))).im = -(α * C) := by
      simp [Complex.mul_im]
    rw [him]; exact neg_ne_zero.mpr (mul_ne_zero hα hC)

/-- Literal `(n, m) = (0, 0)` Fourier-integral expression from Appendix Eq. (`1C`), printed with
exponent `-1 / (1 + α γ)` in place of `-1 / (2 (1 + α γ))`. -/
def eq1CLiteralZeroZero (α γ x y : ℝ) : ℂ :=
  ((1 / (Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi * Real.sqrt (1 + α * γ)) : ℝ) : ℂ) *
    ∫ p : ℝ, (Real.exp (-(p ^ 2 / 2)) : ℂ) *
      Complex.exp (Complex.I * (x : ℂ) * ((p / Real.sqrt (1 + α * γ) - α * y : ℝ) : ℂ)) *
      (Real.exp (-1 / (1 + α * γ) * (y + γ * p / Real.sqrt (1 + α * γ)) ^ 2) : ℂ)

theorem eq1CLiteralZeroZero_def :
    eq1CLiteralZeroZero = fun (α γ x y : ℝ) ↦
      ((1 / (Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi * Real.sqrt (1 + α * γ)) : ℝ) : ℂ) *
        ∫ p : ℝ, (Real.exp (-(p ^ 2 / 2)) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * ((p / Real.sqrt (1 + α * γ) - α * y : ℝ) : ℂ)) *
          (Real.exp (-1 / (1 + α * γ) * (y + γ * p / Real.sqrt (1 + α * γ)) ^ 2) : ℂ) :=
  (rfl)

@[simp]
theorem eq1CLiteralZeroZero_apply (α γ x y : ℝ) :
    eq1CLiteralZeroZero α γ x y =
      ((1 / (Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi * Real.sqrt (1 + α * γ)) : ℝ) : ℂ) *
        ∫ p : ℝ, (Real.exp (-(p ^ 2 / 2)) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * ((p / Real.sqrt (1 + α * γ) - α * y : ℝ) : ℂ)) *
          (Real.exp (-1 / (1 + α * γ) * (y + γ * p / Real.sqrt (1 + α * γ)) ^ 2) : ℂ) :=
  (rfl)

/-- Discrepancy witness for Appendix Eq. (1C): at `(α, γ, x, y) = (0, 0, 0, 1)`, the literal
Eq. (1C) integral (missing `1 / 2` in the second Gaussian exponent) evaluates to
`exp(-1) / √π ≠ exp(-1/2) / √π = hermiteTensor 0 0 (0, 1)`. -/
theorem appendix_eq1C_exponent_discrepancy :
    eq1CLiteralZeroZero 0 0 0 1 = ((Real.exp (-1) / Real.sqrt Real.pi : ℝ) : ℂ) ∧
    hermiteTensor 0 0 (0, 1) = ((Real.exp (-(1 / 2 : ℝ)) / Real.sqrt Real.pi : ℝ) : ℂ) ∧
    eq1CLiteralZeroZero 0 0 0 1 ≠ hermiteTensor 0 0 (0, 1) := by
  have hint : eq1CLiteralZeroZero 0 0 0 1 = ((Real.exp (-1) / Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [eq1CLiteralZeroZero_apply]
    simp only [mul_zero, add_zero, Real.sqrt_one, mul_one, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, div_one, one_pow]
    have hcast : (∫ p : ℝ, (Real.exp (-(p ^ 2 / 2)) : ℂ) * (Real.exp (-1 : ℝ) : ℂ)) =
        ((∫ p : ℝ, Real.exp (-(1 / 2 : ℝ) * p ^ 2) * Real.exp (-1 : ℝ) : ℝ) : ℂ) := by
      simp_rw [show ∀ p : ℝ, (Real.exp (-(p ^ 2 / 2)) : ℂ) * (Real.exp (-1 : ℝ) : ℂ) =
        ((Real.exp (-(1 / 2 : ℝ) * p ^ 2) * Real.exp (-1 : ℝ) : ℝ) : ℂ) from fun p ↦ by
          rw [show -(p ^ 2 / 2) = -(1 / 2 : ℝ) * p ^ 2 by ring, Complex.ofReal_mul]]
      exact integral_ofReal
    rw [hcast, MeasureTheory.integral_mul_const,
      integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    push_cast
    have hs2 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hs2]
  have hht : hermiteTensor 0 0 (0, 1) =
      ((Real.exp (-(1 / 2 : ℝ)) / Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [hermiteTensor_apply, TauCeti.hermiteFunction_zero, TauCeti.hermiteFunction_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, one_pow, one_div]
    have hsq : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) = Real.sqrt Real.pi :=
      Real.mul_self_sqrt (by positivity)
    rw [inv_mul_eq_div, div_div, hsq, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  refine ⟨hint, hht, ?_⟩
  rw [hint, hht, ne_eq, Complex.ofReal_inj]
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [div_eq_div_iff hpi hpi, mul_eq_mul_right_iff]
  simp [hpi]

end Papers.arxiv_2402_00806
