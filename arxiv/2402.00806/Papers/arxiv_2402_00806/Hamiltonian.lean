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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Coupled Quantum Harmonic Oscillator Hamiltonians and Diagonalization Algebra

Formalizes the physical and dimensionless coupled-oscillator Hamiltonian differential operators,
coordinate rescaling, ladder-operator representation, Hermite-Fock matrix elements, rotated/sheared
coordinate transformation, quadratic phase conjugation, parameter relations, and self-adjointness /
conservation counterexamples under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_00806
open MeasureTheory
open Real (sqrt sin cos)

/-! ## Partial Derivatives on `ℝ × ℝ → ℂ` and Linear Pullbacks -/

/-- First-coordinate partial derivative of a complex function on `ℝ × ℝ`. -/
def partial₁ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := deriv (fun u ↦ ψ (u, x.2)) x.1
theorem partial₁_def : partial₁ = fun ψ x ↦ deriv (fun u ↦ ψ (u, x.2)) x.1 := (rfl)
@[simp] theorem partial₁_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    partial₁ ψ x = deriv (fun u ↦ ψ (u, x.2)) x.1 := (rfl)

/-- Second-coordinate partial derivative of a complex function on `ℝ × ℝ`. -/
def partial₂ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := deriv (fun v ↦ ψ (x.1, v)) x.2
theorem partial₂_def : partial₂ = fun ψ x ↦ deriv (fun v ↦ ψ (x.1, v)) x.2 := (rfl)
@[simp] theorem partial₂_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    partial₂ ψ x = deriv (fun v ↦ ψ (x.1, v)) x.2 := (rfl)

/-- Pure second partial derivative in the first coordinate. -/
def partial₁₁ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := partial₁ (partial₁ ψ) x
theorem partial₁₁_def : partial₁₁ = fun ψ x ↦ partial₁ (partial₁ ψ) x := (rfl)
@[simp] theorem partial₁₁_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    partial₁₁ ψ x = partial₁ (partial₁ ψ) x := (rfl)

/-- Pure second partial derivative in the second coordinate. -/
def partial₂₂ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := partial₂ (partial₂ ψ) x
theorem partial₂₂_def : partial₂₂ = fun ψ x ↦ partial₂ (partial₂ ψ) x := (rfl)
@[simp] theorem partial₂₂_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    partial₂₂ ψ x = partial₂ (partial₂ ψ) x := (rfl)

/-- Mixed second partial derivative `∂₁(∂₂ ψ)`. -/
def partial₁₂ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := partial₁ (partial₂ ψ) x
theorem partial₁₂_def : partial₁₂ = fun ψ x ↦ partial₁ (partial₂ ψ) x := (rfl)
@[simp] theorem partial₁₂_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    partial₁₂ ψ x = partial₁ (partial₂ ψ) x := (rfl)

/-- Symmetry of mixed second partial derivatives for `C²` functions on `ℝ × ℝ`. -/
theorem partial₁₂_eq_partial₂₁ {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ × ℝ) :
    partial₁₂ ψ x = partial₂ (partial₁ ψ) x := by
  simp only [partial₁₂_apply, partial₁_apply, partial₂_apply]
  exact deriv_deriv_comm (hψ.contDiffAt.of_le (by simp))

private lemma partial₁_eq_fderiv {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (x : ℝ × ℝ) :
    partial₁ ψ x = fderiv ℝ ψ x (1, 0) := ((hψ x).hasFDerivAt.comp_hasDerivAt x.1
  ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv
private lemma partial₂_eq_fderiv {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (x : ℝ × ℝ) :
    partial₂ ψ x = fderiv ℝ ψ x (0, 1) := ((hψ x).hasFDerivAt.comp_hasDerivAt x.2
  ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv
private lemma hasDerivAt_p1 {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (x : ℝ × ℝ) :
    HasDerivAt (fun u ↦ ψ (u, x.2)) (partial₁ ψ x) x.1 := partial₁_eq_fderiv hψ x ▸
  (hψ x).hasFDerivAt.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
private lemma hasDerivAt_p2 {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (x : ℝ × ℝ) :
    HasDerivAt (fun v ↦ ψ (x.1, v)) (partial₂ ψ x) x.2 := partial₂_eq_fderiv hψ x ▸
  (hψ x).hasFDerivAt.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
private lemma differentiable_partial₁ {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    Differentiable ℝ (partial₁ ψ) := by
  rw [show partial₁ ψ = fun q ↦ fderiv ℝ ψ q (1, 0) from
    funext (partial₁_eq_fderiv (hψ.differentiable (by norm_num)))]
  exact ((hψ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).clm_apply
    (differentiable_const (1, 0))
private lemma differentiable_partial₂ {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    Differentiable ℝ (partial₂ ψ) := by
  rw [show partial₂ ψ = fun q ↦ fderiv ℝ ψ q (0, 1) from
    funext (partial₂_eq_fderiv (hψ.differentiable (by norm_num)))]
  exact ((hψ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).clm_apply
    (differentiable_const (0, 1))
private def linMap2 (a b c d : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (a * q.1 + b * q.2, c * q.1 + d * q.2)
private lemma hasDerivAt_linMap2_fst {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (a b c d : ℝ)
    (p : ℝ × ℝ) : HasDerivAt (fun u ↦ ψ (linMap2 a b c d (u, p.2))) ((a : ℂ) *
      partial₁ ψ (linMap2 a b c d p) + (c : ℂ) * partial₂ ψ (linMap2 a b c d p)) p.1 := by
  have h := (hψ (linMap2 a b c d p)).hasFDerivAt.comp_hasDerivAt p.1 (by
    simpa [linMap2] using (((hasDerivAt_id' p.1).const_mul a).add_const (b * p.2)).prodMk
      (((hasDerivAt_id' p.1).const_mul c).add_const (d * p.2)) :
    HasDerivAt (fun u ↦ linMap2 a b c d (u, p.2)) (a, c) p.1)
  rwa [show (a, c) = a • (1, 0) + c • (0, 1) from by ext <;> simp, map_add, map_smul, map_smul,
    ← partial₁_eq_fderiv hψ _, ← partial₂_eq_fderiv hψ _, Complex.real_smul,
    Complex.real_smul] at h
private lemma hasDerivAt_linMap2_snd {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) (a b c d : ℝ)
    (p : ℝ × ℝ) : HasDerivAt (fun v ↦ ψ (linMap2 a b c d (p.1, v))) ((b : ℂ) *
      partial₁ ψ (linMap2 a b c d p) + (d : ℂ) * partial₂ ψ (linMap2 a b c d p)) p.2 := by
  have h := (hψ (linMap2 a b c d p)).hasFDerivAt.comp_hasDerivAt p.2 (by
    simpa [linMap2] using (((hasDerivAt_id' p.2).const_mul b).const_add (a * p.1)).prodMk
      (((hasDerivAt_id' p.2).const_mul d).const_add (c * p.1)) :
    HasDerivAt (fun v ↦ linMap2 a b c d (p.1, v)) (b, d) p.2)
  rwa [show (b, d) = b • (1, 0) + d • (0, 1) from by ext <;> simp, map_add, map_smul, map_smul,
    ← partial₁_eq_fderiv hψ _, ← partial₂_eq_fderiv hψ _, Complex.real_smul,
    Complex.real_smul] at h
private lemma partial_linMap2 {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (a b c d : ℝ) (p : ℝ × ℝ) :
    let L := linMap2 a b c d; let y := L p
    partial₁ (fun q ↦ φ (L q)) p = (a : ℂ) * partial₁ φ y + (c : ℂ) * partial₂ φ y ∧
    partial₂ (fun q ↦ φ (L q)) p = (b : ℂ) * partial₁ φ y + (d : ℂ) * partial₂ φ y ∧
    partial₁₁ (fun q ↦ φ (L q)) p = ((a * a : ℝ) : ℂ) * partial₁₁ φ y + ((2 * a * c : ℝ) : ℂ) *
      partial₁₂ φ y + ((c * c : ℝ) : ℂ) * partial₂₂ φ y ∧
    partial₂₂ (fun q ↦ φ (L q)) p = ((b * b : ℝ) : ℂ) * partial₁₁ φ y + ((2 * b * d : ℝ) : ℂ) *
      partial₁₂ φ y + ((d * d : ℝ) : ℂ) * partial₂₂ φ y ∧
    partial₁₂ (fun q ↦ φ (L q)) p = ((a * b : ℝ) : ℂ) * partial₁₁ φ y + ((a * d + b * c : ℝ) : ℂ) *
      partial₁₂ φ y + ((c * d : ℝ) : ℂ) * partial₂₂ φ y := by
  intro L y; have hdφ := hφ.differentiable (by norm_num)
  have hd1 := differentiable_partial₁ hφ; have hd2 := differentiable_partial₂ hφ
  have hp1 (q) : partial₁ (fun r ↦ φ (L r)) q = (a : ℂ) * partial₁ φ (L q) +
      (c : ℂ) * partial₂ φ (L q) := (hasDerivAt_linMap2_fst hdφ a b c d q).deriv
  have hp2 (q) : partial₂ (fun r ↦ φ (L r)) q = (b : ℂ) * partial₁ φ (L q) +
      (d : ℂ) * partial₂ φ (L q) := (hasDerivAt_linMap2_snd hdφ a b c d q).deriv
  refine ⟨hp1 p, hp2 p, ?_, ?_, ?_⟩
  · rw [partial₁₁_apply, show partial₁ (fun q ↦ φ (L q)) = _ from funext hp1, partial₁_apply,
      (((hasDerivAt_linMap2_fst hd1 a b c d p).const_mul (a : ℂ)).fun_add ((hasDerivAt_linMap2_fst
        hd2 a b c d p).const_mul (c : ℂ))).deriv, ← partial₁₁_apply, ← partial₂₂_apply,
      ← partial₁₂_apply, ← partial₁₂_eq_partial₂₁ hφ y]; push_cast; ring
  · rw [partial₂₂_apply, show partial₂ (fun q ↦ φ (L q)) = _ from funext hp2, partial₂_apply,
      (((hasDerivAt_linMap2_snd hd1 a b c d p).const_mul (b : ℂ)).fun_add ((hasDerivAt_linMap2_snd
        hd2 a b c d p).const_mul (d : ℂ))).deriv, ← partial₁₁_apply, ← partial₂₂_apply,
      ← partial₁₂_apply, ← partial₁₂_eq_partial₂₁ hφ y]; push_cast; ring
  · rw [partial₁₂_apply, show partial₂ (fun q ↦ φ (L q)) = _ from funext hp2, partial₁_apply,
      (((hasDerivAt_linMap2_fst hd1 a b c d p).const_mul (b : ℂ)).fun_add ((hasDerivAt_linMap2_fst
        hd2 a b c d p).const_mul (d : ℂ))).deriv, ← partial₁₁_apply, ← partial₂₂_apply,
      ← partial₁₂_apply, ← partial₁₂_eq_partial₂₁ hφ y]; push_cast; ring

/-! ## Physical and Dimensionless Hamiltonians -/

/-- Dimensionless cross-coupling `A₁₂` from physical parameters. -/
def dimlessA12 (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₁ : ℂ) : ℂ :=
  (ħ : ℂ) * k₁ * (sqrt ((m₂ * ω₂) / (m₁ * ω₁)) : ℂ)
theorem dimlessA12_def : dimlessA12 = fun (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₁ : ℂ) ↦
    (ħ : ℂ) * k₁ * (sqrt ((m₂ * ω₂) / (m₁ * ω₁)) : ℂ) := (rfl)
@[simp] theorem dimlessA12_apply (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₁ : ℂ) : dimlessA12 m₁ m₂ ω₁ ω₂ ħ k₁ =
    (ħ : ℂ) * k₁ * (sqrt ((m₂ * ω₂) / (m₁ * ω₁)) : ℂ) := (rfl)

/-- Dimensionless cross-coupling `A₂₁` from physical parameters. -/
def dimlessA21 (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₂ : ℂ) : ℂ :=
  (ħ : ℂ) * k₂ * (sqrt ((m₁ * ω₁) / (m₂ * ω₂)) : ℂ)
theorem dimlessA21_def : dimlessA21 = fun (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₂ : ℂ) ↦
    (ħ : ℂ) * k₂ * (sqrt ((m₁ * ω₁) / (m₂ * ω₂)) : ℂ) := (rfl)
@[simp] theorem dimlessA21_apply (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₂ : ℂ) : dimlessA21 m₁ m₂ ω₁ ω₂ ħ k₂ =
    (ħ : ℂ) * k₂ * (sqrt ((m₁ * ω₁) / (m₂ * ω₂)) : ℂ) := (rfl)

/-- Dimensionless coordinate-coordinate coupling `B` from physical parameters. -/
def dimlessB (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₃ : ℂ) : ℂ := (ħ : ℂ) * k₃ / (sqrt (m₁ * ω₁ * m₂ * ω₂) : ℂ)
theorem dimlessB_def : dimlessB = fun (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₃ : ℂ) ↦
    (ħ : ℂ) * k₃ / (sqrt (m₁ * ω₁ * m₂ * ω₂) : ℂ) := (rfl)
@[simp] theorem dimlessB_apply (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₃ : ℂ) :
    dimlessB m₁ m₂ ω₁ ω₂ ħ k₃ = (ħ : ℂ) * k₃ / (sqrt (m₁ * ω₁ * m₂ * ω₂) : ℂ) := (rfl)

/-- Dimensionless momentum-momentum coupling `C` from physical parameters. -/
def dimlessC (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₄ : ℂ) : ℂ := (ħ : ℂ) * k₄ * (sqrt (m₁ * ω₁ * m₂ * ω₂) : ℂ)
theorem dimlessC_def : dimlessC = fun (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₄ : ℂ) ↦
    (ħ : ℂ) * k₄ * (sqrt (m₁ * ω₁ * m₂ * ω₂) : ℂ) := (rfl)
@[simp] theorem dimlessC_apply (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₄ : ℂ) :
    dimlessC m₁ m₂ ω₁ ω₂ ħ k₄ = (ħ : ℂ) * k₄ * (sqrt (m₁ * ω₁ * m₂ * ω₂) : ℂ) := (rfl)

/-- Physical Hamiltonian differential operator in coordinates `(x₁, x₂)`. -/
def physHamiltonianOp (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₁ k₂ k₃ k₄ : ℂ) (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  -((ħ ^ 2 / (2 * m₁) : ℝ) : ℂ) * partial₁₁ ψ x + ((m₁ * ω₁ ^ 2 / 2 : ℝ) : ℂ) * ((x.1 ^ 2 : ℝ) :
  ℂ) * ψ x - ((ħ ^ 2 / (2 * m₂) : ℝ) : ℂ) * partial₂₂ ψ x + ((m₂ * ω₂ ^ 2 / 2 : ℝ) : ℂ) * ((x.2 ^
  2 : ℝ) : ℂ) * ψ x + (ħ : ℂ) * k₁ * (x.1 : ℂ) * partial₂ ψ x + (ħ : ℂ) * k₂ * (x.2 : ℂ) *
  partial₁ ψ x + k₃ * (x.1 : ℂ) * (x.2 : ℂ) * ψ x + k₄ * ((ħ ^ 2 : ℝ) : ℂ) * partial₁₂ ψ x
theorem physHamiltonianOp_def : physHamiltonianOp = fun m₁ m₂ ω₁ ω₂ ħ k₁ k₂ k₃ k₄ ψ x ↦ -((ħ ^ 2 /
  (2 * m₁) : ℝ) : ℂ) * partial₁₁ ψ x + ((m₁ * ω₁ ^ 2 / 2 : ℝ) : ℂ) * ((x.1 ^ 2 : ℝ) : ℂ) * ψ x -
  ((ħ ^ 2 / (2 * m₂) : ℝ) : ℂ) * partial₂₂ ψ x + ((m₂ * ω₂ ^ 2 / 2 : ℝ) : ℂ) * ((x.2 ^ 2 : ℝ) :
  ℂ) * ψ x + (ħ : ℂ) * k₁ * (x.1 : ℂ) * partial₂ ψ x + (ħ : ℂ) * k₂ * (x.2 : ℂ) * partial₁ ψ x +
  k₃ * (x.1 : ℂ) * (x.2 : ℂ) * ψ x + k₄ * ((ħ ^ 2 : ℝ) : ℂ) * partial₁₂ ψ x := (rfl)
@[simp] theorem physHamiltonianOp_apply (m₁ m₂ ω₁ ω₂ ħ : ℝ) (k₁ k₂ k₃ k₄ : ℂ) (ψ : ℝ × ℝ → ℂ)
    (x : ℝ × ℝ) : physHamiltonianOp m₁ m₂ ω₁ ω₂ ħ k₁ k₂ k₃ k₄ ψ x = -((ħ ^ 2 / (2 * m₁) : ℝ) : ℂ) *
    partial₁₁ ψ x + ((m₁ * ω₁ ^ 2 / 2 : ℝ) : ℂ) * ((x.1 ^ 2 : ℝ) : ℂ) * ψ x - ((ħ ^ 2 / (2 *
    m₂) : ℝ) : ℂ) * partial₂₂ ψ x + ((m₂ * ω₂ ^ 2 / 2 : ℝ) : ℂ) * ((x.2 ^ 2 : ℝ) : ℂ) * ψ x +
    (ħ : ℂ) * k₁ * (x.1 : ℂ) * partial₂ ψ x + (ħ : ℂ) * k₂ * (x.2 : ℂ) * partial₁ ψ x + k₃ *
    (x.1 : ℂ) * (x.2 : ℂ) * ψ x + k₄ * ((ħ ^ 2 : ℝ) : ℂ) * partial₁₂ ψ x := (rfl)

/-- Dimensionless Hamiltonian differential operator. -/
def dimlessHamiltonianOp (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (φ : ℝ × ℝ → ℂ) (y : ℝ × ℝ) : ℂ :=
  ((ħ * ω₁ / 2 : ℝ) : ℂ) * (-partial₁₁ φ y + ((y.1 ^ 2 : ℝ) : ℂ) * φ y) + ((ħ * ω₂ / 2 : ℝ) : ℂ) *
  (-partial₂₂ φ y + ((y.2 ^ 2 : ℝ) : ℂ) * φ y) + A₁₂ * (y.1 : ℂ) * partial₂ φ y + A₂₁ * (y.2 : ℂ) *
  partial₁ φ y + B * (y.1 : ℂ) * (y.2 : ℂ) * φ y + C * partial₁₂ φ y
theorem dimlessHamiltonianOp_def : dimlessHamiltonianOp = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y ↦ ((ħ * ω₁ /
    2 : ℝ) : ℂ) * (-partial₁₁ φ y + ((y.1 ^ 2 : ℝ) : ℂ) * φ y) + ((ħ * ω₂ / 2 : ℝ) : ℂ) *
    (-partial₂₂ φ y + ((y.2 ^ 2 : ℝ) : ℂ) * φ y) + A₁₂ * (y.1 : ℂ) * partial₂ φ y + A₂₁ *
    (y.2 : ℂ) * partial₁ φ y + B * (y.1 : ℂ) * (y.2 : ℂ) * φ y + C * partial₁₂ φ y := (rfl)
@[simp] theorem dimlessHamiltonianOp_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (φ : ℝ × ℝ → ℂ)
    (y : ℝ × ℝ) : dimlessHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y = ((ħ * ω₁ / 2 : ℝ) : ℂ) *
    (-partial₁₁ φ y + ((y.1 ^ 2 : ℝ) : ℂ) * φ y) + ((ħ * ω₂ / 2 : ℝ) : ℂ) * (-partial₂₂ φ y +
    ((y.2 ^ 2 : ℝ) : ℂ) * φ y) + A₁₂ * (y.1 : ℂ) * partial₂ φ y + A₂₁ * (y.2 : ℂ) * partial₁ φ y +
    B * (y.1 : ℂ) * (y.2 : ℂ) * φ y + C * partial₁₂ φ y := (rfl)

/-- Coordinate rescaling from physical coordinates to dimensionless coordinates. -/
def dimlessRescale (m₁ m₂ ω₁ ω₂ ħ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (sqrt (m₁ * ω₁ / ħ) * x.1, sqrt (m₂ * ω₂ / ħ) * x.2)
theorem dimlessRescale_def : dimlessRescale = fun m₁ m₂ ω₁ ω₂ ħ x ↦
    (sqrt (m₁ * ω₁ / ħ) * x.1, sqrt (m₂ * ω₂ / ħ) * x.2) := (rfl)
@[simp] theorem dimlessRescale_apply (m₁ m₂ ω₁ ω₂ ħ : ℝ) (x : ℝ × ℝ) : dimlessRescale m₁ m₂ ω₁
    ω₂ ħ x = (sqrt (m₁ * ω₁ / ħ) * x.1, sqrt (m₂ * ω₂ / ħ) * x.2) := (rfl)

/-- Pulling back a `C²` function along `dimlessRescale` gives `dimlessHamiltonianOp`. -/
theorem physHamiltonianOp_pullback_eq_dimless {m₁ m₂ ω₁ ω₂ ħ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hħ : 0 < ħ) (k₁ k₂ k₃ k₄ : ℂ)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (x : ℝ × ℝ) :
    physHamiltonianOp m₁ m₂ ω₁ ω₂ ħ k₁ k₂ k₃ k₄ (fun p ↦ φ (dimlessRescale m₁ m₂ ω₁ ω₂ ħ p)) x =
      dimlessHamiltonianOp ω₁ ω₂ ħ (dimlessA12 m₁ m₂ ω₁ ω₂ ħ k₁) (dimlessA21 m₁ m₂ ω₁ ω₂ ħ k₂)
        (dimlessB m₁ m₂ ω₁ ω₂ ħ k₃) (dimlessC m₁ m₂ ω₁ ω₂ ħ k₄)
        φ (dimlessRescale m₁ m₂ ω₁ ω₂ ħ x) := by
  set a := sqrt (m₁ * ω₁ / ħ); set d := sqrt (m₂ * ω₂ / ħ); set y := dimlessRescale m₁ m₂ ω₁ ω₂ ħ x
  have hL : (fun p ↦ φ (dimlessRescale m₁ m₂ ω₁ ω₂ ħ p)) = fun p ↦ φ (linMap2 a 0 0 d p) :=
    funext fun p ↦ by simp [dimlessRescale_apply, linMap2, a, d]
  have hLy : linMap2 a 0 0 d x = y := by simp [dimlessRescale_apply, linMap2, a, d, y]
  obtain ⟨hp1, hp2, hp11, hp22, hp12⟩ := partial_linMap2 hφ a 0 0 d x
  rw [hLy] at hp1 hp2 hp11 hp22 hp12; rw [hL]
  have ha2 : (a : ℂ) ^ 2 = (m₁ : ℂ) * ω₁ / ħ := by exact_mod_cast Real.sq_sqrt (by positivity)
  have hd2 : (d : ℂ) ^ 2 = (m₂ : ℂ) * ω₂ / ħ := by exact_mod_cast Real.sq_sqrt (by positivity)
  have had : (sqrt (m₁ * ω₁ * m₂ * ω₂) : ℂ) = ħ * a * d := by
    exact_mod_cast (by
      rw [mul_assoc ħ a d, show a * d = sqrt (m₁ * ω₁ * m₂ * ω₂) / ħ by
        dsimp [a, d]; rw [← Real.sqrt_mul (by positivity), show m₁ * ω₁ / ħ * (m₂ * ω₂ / ħ) =
          m₁ * ω₁ * m₂ * ω₂ / ħ ^ 2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq hħ.le]]
      field_simp : sqrt (m₁ * ω₁ * m₂ * ω₂) = ħ * a * d)
  have hda : (sqrt ((m₂ * ω₂) / (m₁ * ω₁)) : ℂ) = d / a := by
    exact_mod_cast (by rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp :
      sqrt ((m₂ * ω₂) / (m₁ * ω₁)) = d / a)
  have had_r : (sqrt ((m₁ * ω₁) / (m₂ * ω₂)) : ℂ) = a / d := by
    exact_mod_cast (by rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp :
      sqrt ((m₁ * ω₁) / (m₂ * ω₂)) = a / d)
  have hy1 : y.1 = a * x.1 := by simp [y, dimlessRescale_apply, a]
  have hy2 : y.2 = d * x.2 := by simp [y, dimlessRescale_apply, d]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hm1 : (m₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₁.ne'
  have hm2 : (m₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₂.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  change _ = dimlessHamiltonianOp ω₁ ω₂ ħ _ _ _ _ φ y
  simp only [physHamiltonianOp_apply, dimlessHamiltonianOp_apply, dimlessA12_apply,
    dimlessA21_apply, dimlessB_apply, dimlessC_apply, hp1, hp2, hp11, hp22, hp12, hLy, had, hda,
    had_r, hy1, hy2, zero_mul, mul_zero, add_zero, zero_add, Complex.ofReal_zero]
  push_cast; field_simp; ring_nf; simp only [ha2, hd2]; field_simp; ring

/-! ## Ladder Operators, Hermite Tensors, and Fock Matrix Elements -/

/-- Annihilation operator `a₁ = (x₁ + ∂₁) / √2`. -/
def annihilOp₁ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ((1 / sqrt 2 : ℝ) : ℂ) * ((x.1 : ℂ) * ψ x + partial₁ ψ x)
theorem annihilOp₁_def : annihilOp₁ = fun ψ x ↦
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.1 : ℂ) * ψ x + partial₁ ψ x) := (rfl)
@[simp] theorem annihilOp₁_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : annihilOp₁ ψ x =
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.1 : ℂ) * ψ x + partial₁ ψ x) := (rfl)

/-- Creation operator `a₁† = (x₁ - ∂₁) / √2`. -/
def createOp₁ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ((1 / sqrt 2 : ℝ) : ℂ) * ((x.1 : ℂ) * ψ x - partial₁ ψ x)
theorem createOp₁_def : createOp₁ = fun ψ x ↦
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.1 : ℂ) * ψ x - partial₁ ψ x) := (rfl)
@[simp] theorem createOp₁_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : createOp₁ ψ x =
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.1 : ℂ) * ψ x - partial₁ ψ x) := (rfl)

/-- Annihilation operator `a₂ = (x₂ + ∂₂) / √2`. -/
def annihilOp₂ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ((1 / sqrt 2 : ℝ) : ℂ) * ((x.2 : ℂ) * ψ x + partial₂ ψ x)
theorem annihilOp₂_def : annihilOp₂ = fun ψ x ↦
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.2 : ℂ) * ψ x + partial₂ ψ x) := (rfl)
@[simp] theorem annihilOp₂_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : annihilOp₂ ψ x =
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.2 : ℂ) * ψ x + partial₂ ψ x) := (rfl)

/-- Creation operator `a₂† = (x₂ - ∂₂) / √2`. -/
def createOp₂ (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ((1 / sqrt 2 : ℝ) : ℂ) * ((x.2 : ℂ) * ψ x - partial₂ ψ x)
theorem createOp₂_def : createOp₂ = fun ψ x ↦
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.2 : ℂ) * ψ x - partial₂ ψ x) := (rfl)
@[simp] theorem createOp₂_apply (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : createOp₂ ψ x =
    ((1 / sqrt 2 : ℝ) : ℂ) * ((x.2 : ℂ) * ψ x - partial₂ ψ x) := (rfl)

/-- Counter-rotating `a₁ a₂` ladder coupling `α`. -/
def rwaAlpha (A₁₂ A₂₁ B C : ℂ) : ℂ := (A₁₂ + A₂₁ + B + C) / 2
theorem rwaAlpha_def : rwaAlpha = fun A₁₂ A₂₁ B C ↦ (A₁₂ + A₂₁ + B + C) / 2 := (rfl)
@[simp] theorem rwaAlpha_apply (A₁₂ A₂₁ B C : ℂ) :
    rwaAlpha A₁₂ A₂₁ B C = (A₁₂ + A₂₁ + B + C) / 2 := (rfl)

/-- Rotating-wave `a₁ a₂†` ladder coupling `β`. -/
def rwaBeta (A₁₂ A₂₁ B C : ℂ) : ℂ := (-A₁₂ + A₂₁ + B - C) / 2
theorem rwaBeta_def : rwaBeta = fun A₁₂ A₂₁ B C ↦ (-A₁₂ + A₂₁ + B - C) / 2 := (rfl)
@[simp] theorem rwaBeta_apply (A₁₂ A₂₁ B C : ℂ) :
    rwaBeta A₁₂ A₂₁ B C = (-A₁₂ + A₂₁ + B - C) / 2 := (rfl)

/-- Rotating-wave `a₁† a₂` ladder coupling `γ`. -/
def rwaGamma (A₁₂ A₂₁ B C : ℂ) : ℂ := (A₁₂ - A₂₁ + B - C) / 2
theorem rwaGamma_def : rwaGamma = fun A₁₂ A₂₁ B C ↦ (A₁₂ - A₂₁ + B - C) / 2 := (rfl)
@[simp] theorem rwaGamma_apply (A₁₂ A₂₁ B C : ℂ) :
    rwaGamma A₁₂ A₂₁ B C = (A₁₂ - A₂₁ + B - C) / 2 := (rfl)

/-- Counter-rotating `a₁† a₂†` ladder coupling `δ`. -/
def rwaDelta (A₁₂ A₂₁ B C : ℂ) : ℂ := (-A₁₂ - A₂₁ + B + C) / 2
theorem rwaDelta_def : rwaDelta = fun A₁₂ A₂₁ B C ↦ (-A₁₂ - A₂₁ + B + C) / 2 := (rfl)
@[simp] theorem rwaDelta_apply (A₁₂ A₂₁ B C : ℂ) :
    rwaDelta A₁₂ A₂₁ B C = (-A₁₂ - A₂₁ + B + C) / 2 := (rfl)

/-- Ladder-operator representation of the dimensionless Hamiltonian without zero-point shift. -/
def ladderHamiltonianOp (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (φ : ℝ × ℝ → ℂ) (y : ℝ × ℝ) : ℂ :=
  ((ħ * ω₁ : ℝ) : ℂ) * createOp₁ (annihilOp₁ φ) y + ((ħ * ω₂ : ℝ) : ℂ) *
  createOp₂ (annihilOp₂ φ) y + rwaAlpha A₁₂ A₂₁ B C * annihilOp₁ (annihilOp₂ φ) y +
  rwaBeta A₁₂ A₂₁ B C * annihilOp₁ (createOp₂ φ) y + rwaGamma A₁₂ A₂₁ B C *
  createOp₁ (annihilOp₂ φ) y + rwaDelta A₁₂ A₂₁ B C * createOp₁ (createOp₂ φ) y
theorem ladderHamiltonianOp_def : ladderHamiltonianOp = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y ↦ ((ħ *
    ω₁ : ℝ) : ℂ) * createOp₁ (annihilOp₁ φ) y + ((ħ * ω₂ : ℝ) : ℂ) * createOp₂ (annihilOp₂ φ) y +
    rwaAlpha A₁₂ A₂₁ B C * annihilOp₁ (annihilOp₂ φ) y + rwaBeta A₁₂ A₂₁ B C *
    annihilOp₁ (createOp₂ φ) y + rwaGamma A₁₂ A₂₁ B C * createOp₁ (annihilOp₂ φ) y +
    rwaDelta A₁₂ A₂₁ B C * createOp₁ (createOp₂ φ) y := (rfl)
@[simp] theorem ladderHamiltonianOp_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (φ : ℝ × ℝ → ℂ)
    (y : ℝ × ℝ) : ladderHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y = ((ħ * ω₁ : ℝ) : ℂ) *
    createOp₁ (annihilOp₁ φ) y + ((ħ * ω₂ : ℝ) : ℂ) * createOp₂ (annihilOp₂ φ) y +
    rwaAlpha A₁₂ A₂₁ B C * annihilOp₁ (annihilOp₂ φ) y + rwaBeta A₁₂ A₂₁ B C *
    annihilOp₁ (createOp₂ φ) y + rwaGamma A₁₂ A₂₁ B C * createOp₁ (annihilOp₂ φ) y +
    rwaDelta A₁₂ A₂₁ B C * createOp₁ (createOp₂ φ) y := (rfl)

/-- For `C²` functions, `dimlessHamiltonianOp` equals `ladderHamiltonianOp + ħ(ω₁+ω₂)/2`. -/
theorem dimlessHamiltonianOp_eq_ladder (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (y : ℝ × ℝ) :
    dimlessHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y =
      ladderHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y + ((ħ * (ω₁ + ω₂) / 2 : ℝ) : ℂ) * φ y := by
  have h1 := hasDerivAt_p1 (hφ.differentiable (by norm_num)) y
  have h2 := hasDerivAt_p2 (hφ.differentiable (by norm_num)) y
  have h11 := hasDerivAt_p1 (differentiable_partial₁ hφ) y
  have h22 := hasDerivAt_p2 (differentiable_partial₂ hφ) y
  have h12 := hasDerivAt_p1 (differentiable_partial₂ hφ) y
  have hp11 : partial₁ (annihilOp₁ φ) y = ((1 / sqrt 2 : ℝ) : ℂ) * (φ y + (y.1 : ℂ) *
      partial₁ φ y + partial₁₁ φ y) := by
    rw [partial₁_apply]; simp only [annihilOp₁_apply, partial₁₁_apply]
    rw [(((((hasDerivAt_id' y.1).ofReal_comp).fun_mul h1).fun_add h11).const_mul
      ((1 / sqrt 2 : ℝ) : ℂ)).deriv]; push_cast; ring
  have hp22 : partial₂ (annihilOp₂ φ) y = ((1 / sqrt 2 : ℝ) : ℂ) * (φ y + (y.2 : ℂ) *
      partial₂ φ y + partial₂₂ φ y) := by
    rw [partial₂_apply]; simp only [annihilOp₂_apply, partial₂₂_apply]
    rw [(((((hasDerivAt_id' y.2).ofReal_comp).fun_mul h2).fun_add h22).const_mul
      ((1 / sqrt 2 : ℝ) : ℂ)).deriv]; push_cast; ring
  have hpa : partial₁ (annihilOp₂ φ) y = ((1 / sqrt 2 : ℝ) : ℂ) * ((y.2 : ℂ) * partial₁ φ y +
      partial₁₂ φ y) := by simpa [partial₁_apply, annihilOp₂_apply, partial₁₂_apply] using
    (((h1.const_mul (y.2 : ℂ)).fun_add h12).const_mul ((1 / sqrt 2 : ℝ) : ℂ)).deriv
  have hpc : partial₁ (createOp₂ φ) y = ((1 / sqrt 2 : ℝ) : ℂ) * ((y.2 : ℂ) * partial₁ φ y -
      partial₁₂ φ y) := by simpa [partial₁_apply, createOp₂_apply, partial₁₂_apply] using
    (((h1.const_mul (y.2 : ℂ)).fun_sub h12).const_mul ((1 / sqrt 2 : ℝ) : ℂ)).deriv
  have hs2 : (sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  simp only [dimlessHamiltonianOp_apply, ladderHamiltonianOp_apply, createOp₁_apply,
    annihilOp₁_apply, createOp₂_apply, annihilOp₂_apply, rwaAlpha_apply, rwaBeta_apply,
    rwaGamma_apply, rwaDelta_apply, hp11, hp22, hpa, hpc]
  push_cast; field_simp; ring_nf; rw [hsq]; ring

/-- Product Hermite tensor state `|n, m⟩(x₁, x₂) = ψₙ(x₁) ψₘ(x₂)` valued in `ℂ`. -/
def hermiteTensor (n m : ℕ) (x : ℝ × ℝ) : ℂ :=
  ((TauCeti.hermiteFunction n x.1 * TauCeti.hermiteFunction m x.2 : ℝ) : ℂ)
theorem hermiteTensor_def (n m : ℕ) : hermiteTensor n m = fun x : ℝ × ℝ ↦
    ((TauCeti.hermiteFunction n x.1 * TauCeti.hermiteFunction m x.2 : ℝ) : ℂ) := (rfl)
@[simp] theorem hermiteTensor_apply (n m : ℕ) (x : ℝ × ℝ) : hermiteTensor n m x =
    ((TauCeti.hermiteFunction n x.1 * TauCeti.hermiteFunction m x.2 : ℝ) : ℂ) := (rfl)

/-- Every product Hermite tensor state `hermiteTensor n m` is `C^∞`. -/
theorem contDiff_hermiteTensor (n m : ℕ) : ContDiff ℝ ⊤ (hermiteTensor n m) := by
  rw [hermiteTensor_def]
  exact Complex.ofRealCLM.contDiff.comp (((TauCeti.contDiff_hermiteFunction n).comp
    contDiff_fst).mul ((TauCeti.contDiff_hermiteFunction m).comp contDiff_snd))

private lemma partial₁_hermiteTensor (n m : ℕ) (x : ℝ × ℝ) : partial₁ (hermiteTensor n m) x =
    ((deriv (TauCeti.hermiteFunction n) x.1 * TauCeti.hermiteFunction m x.2 : ℝ) : ℂ) := by
  simp_rw [partial₁_apply, hermiteTensor_apply]
  rw [(((TauCeti.hasDerivAt_hermiteFunction n x.1).mul_const
    (TauCeti.hermiteFunction m x.2)).ofReal_comp).deriv, TauCeti.deriv_hermiteFunction]
private lemma partial₂_hermiteTensor (n m : ℕ) (x : ℝ × ℝ) : partial₂ (hermiteTensor n m) x =
    ((TauCeti.hermiteFunction n x.1 * deriv (TauCeti.hermiteFunction m) x.2 : ℝ) : ℂ) := by
  simp_rw [partial₂_apply, hermiteTensor_apply]
  rw [(((TauCeti.hasDerivAt_hermiteFunction m x.2).const_mul
    (TauCeti.hermiteFunction n x.1)).ofReal_comp).deriv, TauCeti.deriv_hermiteFunction]

/-- Action of `annihilOp₁` on `hermiteTensor n m`. -/
theorem annihilOp₁_hermiteTensor (n m : ℕ) (x : ℝ × ℝ) :
    annihilOp₁ (hermiteTensor n m) x = (sqrt n : ℂ) * hermiteTensor (n - 1) m x := by
  have hs2 : sqrt 2 ≠ 0 := by positivity
  rw [annihilOp₁_apply, partial₁_hermiteTensor, hermiteTensor_apply, hermiteTensor_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; rw [← mul_assoc x.1, ← add_mul, TauCeti.mul_add_deriv_hermiteFunction,
    Real.sqrt_mul (by norm_num)]; field_simp

/-- Action of `createOp₁` on `hermiteTensor n m`. -/
theorem createOp₁_hermiteTensor (n m : ℕ) (x : ℝ × ℝ) : createOp₁ (hermiteTensor n m) x =
    (sqrt ((n : ℝ) + 1) : ℂ) * hermiteTensor (n + 1) m x := by
  have hs2 : sqrt 2 ≠ 0 := by positivity
  rw [createOp₁_apply, partial₁_hermiteTensor, hermiteTensor_apply, hermiteTensor_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; rw [← mul_assoc x.1, ← sub_mul, TauCeti.mul_sub_deriv_hermiteFunction,
    Real.sqrt_mul (by norm_num)]; field_simp

/-- Action of `annihilOp₂` on `hermiteTensor n m`. -/
theorem annihilOp₂_hermiteTensor (n m : ℕ) (x : ℝ × ℝ) :
    annihilOp₂ (hermiteTensor n m) x = (sqrt m : ℂ) * hermiteTensor n (m - 1) x := by
  have hs2 : sqrt 2 ≠ 0 := by positivity
  rw [annihilOp₂_apply, partial₂_hermiteTensor, hermiteTensor_apply, hermiteTensor_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; rw [mul_left_comm x.2, ← mul_add, TauCeti.mul_add_deriv_hermiteFunction,
    Real.sqrt_mul (by norm_num)]; field_simp

/-- Action of `createOp₂` on `hermiteTensor n m`. -/
theorem createOp₂_hermiteTensor (n m : ℕ) (x : ℝ × ℝ) : createOp₂ (hermiteTensor n m) x =
    (sqrt ((m : ℝ) + 1) : ℂ) * hermiteTensor n (m + 1) x := by
  have hs2 : sqrt 2 ≠ 0 := by positivity
  rw [createOp₂_apply, partial₂_hermiteTensor, hermiteTensor_apply, hermiteTensor_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; rw [mul_left_comm x.2, ← mul_sub, TauCeti.mul_sub_deriv_hermiteFunction,
    Real.sqrt_mul (by norm_num)]; field_simp

private lemma mul_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (c x : ℂ) :
    c * ((sqrt b : ℂ) * ((sqrt a : ℂ) * x)) = c * (sqrt (a * b) : ℂ) * x := by
  have hs : (sqrt b : ℂ) * (sqrt a : ℂ) = (sqrt (a * b) : ℂ) := by
    exact_mod_cast (by rw [mul_comm, ← Real.sqrt_mul ha] : sqrt b * sqrt a = sqrt (a * b))
  rw [← mul_assoc (sqrt b : ℂ), hs, ← mul_assoc]
private lemma annihilOp₁_const_mul (c : ℂ) (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    annihilOp₁ (fun q ↦ c * ψ q) x = c * annihilOp₁ ψ x := by
  simp only [annihilOp₁_apply, partial₁_apply, deriv_const_mul_field]; ring
private lemma createOp₁_const_mul (c : ℂ) (ψ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    createOp₁ (fun q ↦ c * ψ q) x = c * createOp₁ ψ x := by
  simp only [createOp₁_apply, partial₁_apply, deriv_const_mul_field]; ring

/-- Action of `dimlessHamiltonianOp` on the Hermite product state `|n, m⟩`. -/
theorem dimlessHamiltonianOp_hermiteTensor (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ)
    (n m : ℕ) (y : ℝ × ℝ) :
    dimlessHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C (hermiteTensor n m) y =
      ((ħ * ω₁ * ((n : ℝ) + 1 / 2) + ħ * ω₂ * ((m : ℝ) + 1 / 2) : ℝ) : ℂ) *
        hermiteTensor n m y + rwaAlpha A₁₂ A₂₁ B C * (sqrt ((n : ℝ) * (m : ℝ)) : ℂ) *
        hermiteTensor (n - 1) (m - 1) y + rwaBeta A₁₂ A₂₁ B C *
        (sqrt ((n : ℝ) * ((m : ℝ) + 1)) : ℂ) * hermiteTensor (n - 1) (m + 1) y +
        rwaGamma A₁₂ A₂₁ B C * (sqrt (((n : ℝ) + 1) * (m : ℝ)) : ℂ) *
        hermiteTensor (n + 1) (m - 1) y + rwaDelta A₁₂ A₂₁ B C *
        (sqrt (((n : ℝ) + 1) * ((m : ℝ) + 1)) : ℂ) * hermiteTensor (n + 1) (m + 1) y := by
  rw [dimlessHamiltonianOp_eq_ladder _ _ _ _ _ _ _ ((contDiff_hermiteTensor n m).of_le (by simp)) y]
  have hnum1 : createOp₁ (annihilOp₁ (hermiteTensor n m)) y =
      ((n : ℝ) : ℂ) * hermiteTensor n m y := by
    rw [funext (annihilOp₁_hermiteTensor n m), createOp₁_const_mul, createOp₁_hermiteTensor]
    rcases n with _ | k; · simp
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
  have hnum2 : createOp₂ (annihilOp₂ (hermiteTensor n m)) y =
      ((m : ℝ) : ℂ) * hermiteTensor n m y := by
    rw [funext (annihilOp₂_hermiteTensor n m),
      show ∀ c (ψ : ℝ × ℝ → ℂ) x, createOp₂ (fun q ↦ c * ψ q) x = c * createOp₂ ψ x from
        fun c ψ x ↦ by simp only [createOp₂_apply, partial₂_apply, deriv_const_mul_field]; ring,
      createOp₂_hermiteTensor]
    rcases m with _ | k; · simp
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
  rw [ladderHamiltonianOp_apply, hnum1, hnum2, funext (annihilOp₂_hermiteTensor n m),
    funext (createOp₂_hermiteTensor n m), annihilOp₁_const_mul, annihilOp₁_hermiteTensor,
    annihilOp₁_const_mul, annihilOp₁_hermiteTensor, createOp₁_const_mul, createOp₁_hermiteTensor,
    createOp₁_const_mul, createOp₁_hermiteTensor, mul_sqrt_mul (by positivity : (0 : ℝ) ≤ n),
    mul_sqrt_mul (by positivity : (0 : ℝ) ≤ n),
    mul_sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
    mul_sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  push_cast; ring

/-- Exact Fock-basis matrix element `⟨n₁, m₁ | H | n₂, m₂⟩` of `dimlessHamiltonianOp`. -/
def fockMatrixElem (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (n₁ m₁ n₂ m₂ : ℕ) : ℂ := (if n₁ = n₂ ∧
    m₁ = m₂ then ((ħ * ω₁ * ((n₂ : ℝ) + 1 / 2) + ħ * ω₂ * ((m₂ : ℝ) + 1 / 2) : ℝ) : ℂ) else 0) +
  (if n₁ = n₂ - 1 ∧ m₁ = m₂ - 1 then rwaAlpha A₁₂ A₂₁ B C * (sqrt (n₂ * m₂) : ℂ) else 0) +
  (if n₁ = n₂ - 1 ∧ m₁ = m₂ + 1 then rwaBeta A₁₂ A₂₁ B C *
    (sqrt ((n₂ : ℝ) * ((m₂ : ℝ) + 1)) : ℂ) else 0) + (if n₁ = n₂ + 1 ∧ m₁ = m₂ - 1 then
    rwaGamma A₁₂ A₂₁ B C * (sqrt (((n₂ : ℝ) + 1) * (m₂ : ℝ)) : ℂ) else 0) + (if n₁ = n₂ + 1 ∧
    m₁ = m₂ + 1 then rwaDelta A₁₂ A₂₁ B C * (sqrt (((n₂ : ℝ) + 1) * ((m₂ : ℝ) + 1)) : ℂ) else 0)
theorem fockMatrixElem_def : fockMatrixElem = fun (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ)
    (n₁ m₁ n₂ m₂ : ℕ) ↦ (if n₁ = n₂ ∧ m₁ = m₂ then ((ħ * ω₁ * ((n₂ : ℝ) + 1 / 2) + ħ * ω₂ *
    ((m₂ : ℝ) + 1 / 2) : ℝ) : ℂ) else 0) + (if n₁ = n₂ - 1 ∧ m₁ = m₂ - 1 then rwaAlpha A₁₂ A₂₁ B C *
    (sqrt (n₂ * m₂) : ℂ) else 0) + (if n₁ = n₂ - 1 ∧ m₁ = m₂ + 1 then rwaBeta A₁₂ A₂₁ B C *
    (sqrt ((n₂ : ℝ) * ((m₂ : ℝ) + 1)) : ℂ) else 0) + (if n₁ = n₂ + 1 ∧ m₁ = m₂ - 1 then
    rwaGamma A₁₂ A₂₁ B C * (sqrt (((n₂ : ℝ) + 1) * (m₂ : ℝ)) : ℂ) else 0) + (if n₁ = n₂ + 1 ∧
    m₁ = m₂ + 1 then rwaDelta A₁₂ A₂₁ B C * (sqrt (((n₂ : ℝ) + 1) * ((m₂ : ℝ) + 1)) : ℂ) else 0) :=
  (rfl)
@[simp] theorem fockMatrixElem_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (n₁ m₁ n₂ m₂ : ℕ) :
    fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C n₁ m₁ n₂ m₂ = (if n₁ = n₂ ∧ m₁ = m₂ then ((ħ * ω₁ *
    ((n₂ : ℝ) + 1 / 2) + ħ * ω₂ * ((m₂ : ℝ) + 1 / 2) : ℝ) : ℂ) else 0) + (if n₁ = n₂ - 1 ∧
    m₁ = m₂ - 1 then rwaAlpha A₁₂ A₂₁ B C * (sqrt (n₂ * m₂) : ℂ) else 0) + (if n₁ = n₂ - 1 ∧
    m₁ = m₂ + 1 then rwaBeta A₁₂ A₂₁ B C * (sqrt ((n₂ : ℝ) * ((m₂ : ℝ) + 1)) : ℂ) else 0) +
    (if n₁ = n₂ + 1 ∧ m₁ = m₂ - 1 then rwaGamma A₁₂ A₂₁ B C * (sqrt (((n₂ : ℝ) + 1) * (m₂ : ℝ)) : ℂ)
    else 0) + (if n₁ = n₂ + 1 ∧ m₁ = m₂ + 1 then rwaDelta A₁₂ A₂₁ B C *
    (sqrt (((n₂ : ℝ) + 1) * ((m₂ : ℝ) + 1)) : ℂ) else 0) := (rfl)

private lemma integrable_hermitePair (a b : ℕ) : Integrable (fun x : ℝ ↦
    ((TauCeti.hermiteFunction a x * TauCeti.hermiteFunction b x : ℝ) : ℂ)) volume :=
  ((TauCeti.memLp_two_hermiteFunction a).integrable_mul
    (TauCeti.memLp_two_hermiteFunction b)).ofReal
private lemma integral_hermitePair (a b : ℕ) : (∫ x : ℝ, ((TauCeti.hermiteFunction a x *
    TauCeti.hermiteFunction b x : ℝ) : ℂ)) = if a = b then 1 else 0 := by
  have hint : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction a x * TauCeti.hermiteFunction b x)
      volume := (TauCeti.memLp_two_hermiteFunction a).integrable_mul
    (TauCeti.memLp_two_hermiteFunction b)
  rw [show (fun x ↦ ((TauCeti.hermiteFunction a x * TauCeti.hermiteFunction b x : ℝ) : ℂ)) =
    fun x ↦ Complex.ofRealCLM (TauCeti.hermiteFunction a x * TauCeti.hermiteFunction b x)
    from rfl, Complex.ofRealCLM.integral_comp_comm hint]
  simp [TauCeti.integral_hermiteFunction_mul_hermiteFunction]; split_ifs <;> simp
private lemma integral_x₂_hermiteTensor (n₁ m₁ p q : ℕ) (c : ℂ) : (∀ x₁ : ℝ, Integrable (fun
    x₂ : ℝ ↦ star (hermiteTensor n₁ m₁ (x₁, x₂)) * (c * hermiteTensor p q (x₁, x₂))) volume) ∧
    (∀ x₁ : ℝ, (∫ x₂ : ℝ, star (hermiteTensor n₁ m₁ (x₁, x₂)) * (c * hermiteTensor p q (x₁, x₂))) =
      (c * (if m₁ = q then 1 else 0)) * ((TauCeti.hermiteFunction n₁ x₁ *
        TauCeti.hermiteFunction p x₁ : ℝ) : ℂ)) := by
  have hsep : ∀ x₁ x₂ : ℝ, star (hermiteTensor n₁ m₁ (x₁, x₂)) * (c * hermiteTensor p q (x₁, x₂)) =
      (c * ((TauCeti.hermiteFunction n₁ x₁ * TauCeti.hermiteFunction p x₁ : ℝ) : ℂ)) *
        ((TauCeti.hermiteFunction m₁ x₂ * TauCeti.hermiteFunction q x₂ : ℝ) : ℂ) := fun x₁ x₂ ↦ by
    simp only [hermiteTensor_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hsep]; refine ⟨fun _ ↦ (integrable_hermitePair m₁ q).const_mul _, fun _ ↦ ?_⟩
  rw [integral_const_mul, integral_hermitePair]; ring
private lemma integral_hermiteTensor_mul_const (n₁ m₁ p q : ℕ) (c : ℂ) :
    (∫ x₁ : ℝ, ∫ x₂ : ℝ, star (hermiteTensor n₁ m₁ (x₁, x₂)) *
      (c * hermiteTensor p q (x₁, x₂))) = if n₁ = p ∧ m₁ = q then c else 0 := by
  simp_rw [(integral_x₂_hermiteTensor n₁ m₁ p q c).2, integral_const_mul, integral_hermitePair]
  by_cases hn : n₁ = p <;> by_cases hm : m₁ = q <;> simp [hn, hm]
private lemma integral_add5 {f0 f1 f2 f3 f4 : ℝ → ℂ} (h0 : Integrable f0) (h1 : Integrable f1)
    (h2 : Integrable f2) (h3 : Integrable f3) (h4 : Integrable f4) : (∫ x, f0 x + f1 x + f2 x +
      f3 x + f4 x) = (∫ x, f0 x) + (∫ x, f1 x) + (∫ x, f2 x) + (∫ x, f3 x) + (∫ x, f4 x) := by
  rw [integral_add (((h0.fun_add h1).fun_add h2).fun_add h3) h4,
    integral_add ((h0.fun_add h1).fun_add h2) h3, integral_add (h0.fun_add h1) h2,
    integral_add h0 h1]

/-- Exact Fock-basis inner product `⟨n₁, m₁ | H | n₂, m₂⟩ = fockMatrixElem ...`. -/
theorem integral_hermiteTensor_mul_dimlessHamiltonianOp
    (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (n₁ m₁ n₂ m₂ : ℕ) :
    (∫ x₁ : ℝ, ∫ x₂ : ℝ, star (hermiteTensor n₁ m₁ (x₁, x₂)) *
      dimlessHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C (hermiteTensor n₂ m₂) (x₁, x₂)) =
      fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C n₁ m₁ n₂ m₂ := by
  let c0 : ℂ := ((ħ * ω₁ * ((n₂ : ℝ) + 1 / 2) + ħ * ω₂ * ((m₂ : ℝ) + 1 / 2) : ℝ) : ℂ)
  let c1 := rwaAlpha A₁₂ A₂₁ B C * (sqrt ((n₂ : ℝ) * (m₂ : ℝ)) : ℂ)
  let c2 := rwaBeta A₁₂ A₂₁ B C * (sqrt ((n₂ : ℝ) * ((m₂ : ℝ) + 1)) : ℂ)
  let c3 := rwaGamma A₁₂ A₂₁ B C * (sqrt (((n₂ : ℝ) + 1) * (m₂ : ℝ)) : ℂ)
  let c4 := rwaDelta A₁₂ A₂₁ B C * (sqrt (((n₂ : ℝ) + 1) * ((m₂ : ℝ) + 1)) : ℂ)
  let t (p q : ℕ) (c : ℂ) (x₁ x₂ : ℝ) :=
    star (hermiteTensor n₁ m₁ (x₁, x₂)) * (c * hermiteTensor p q (x₁, x₂))
  have hin (x₁ : ℝ) : (∫ x₂ : ℝ, star (hermiteTensor n₁ m₁ (x₁, x₂)) * dimlessHamiltonianOp ω₁ ω₂ ħ
      A₁₂ A₂₁ B C (hermiteTensor n₂ m₂) (x₁, x₂)) = (∫ x₂, t n₂ m₂ c0 x₁ x₂) + (∫ x₂, t (n₂ - 1)
      (m₂ - 1) c1 x₁ x₂) + (∫ x₂, t (n₂ - 1) (m₂ + 1) c2 x₁ x₂) + (∫ x₂, t (n₂ + 1) (m₂ - 1) c3
      x₁ x₂) + (∫ x₂, t (n₂ + 1) (m₂ + 1) c4 x₁ x₂) := by
    rw [show (fun x₂ : ℝ ↦ star (hermiteTensor n₁ m₁ (x₁, x₂)) * dimlessHamiltonianOp ω₁ ω₂ ħ
        A₁₂ A₂₁ B C (hermiteTensor n₂ m₂) (x₁, x₂)) = fun x₂ ↦ t n₂ m₂ c0 x₁ x₂ + t (n₂ - 1)
        (m₂ - 1) c1 x₁ x₂ + t (n₂ - 1) (m₂ + 1) c2 x₁ x₂ + t (n₂ + 1) (m₂ - 1) c3 x₁ x₂ +
        t (n₂ + 1) (m₂ + 1) c4 x₁ x₂ from
      funext fun x₂ ↦ by dsimp [t]; rw [dimlessHamiltonianOp_hermiteTensor]; ring]
    exact integral_add5 ((integral_x₂_hermiteTensor _ _ _ _ _).1 x₁)
      ((integral_x₂_hermiteTensor _ _ _ _ _).1 x₁) ((integral_x₂_hermiteTensor _ _ _ _ _).1 x₁)
      ((integral_x₂_hermiteTensor _ _ _ _ _).1 x₁) ((integral_x₂_hermiteTensor _ _ _ _ _).1 x₁)
  have ho (p q : ℕ) (c : ℂ) : Integrable (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, t p q c x₁ x₂) volume := by
    simp_rw [t, (integral_x₂_hermiteTensor n₁ m₁ p q c).2]
    exact (integrable_hermitePair n₁ p).const_mul _
  simp_rw [hin]
  rw [integral_add5 (ho _ _ _) (ho _ _ _) (ho _ _ _) (ho _ _ _) (ho _ _ _)]
  simp only [t, integral_hermiteTensor_mul_const, fockMatrixElem_apply]; rfl

/-- Fixed-quantum-number `(S + 1) × (S + 1)` RWA Fock-space matrix block on `|n, S - n⟩`. -/
def rwaFockMatrix (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (S : ℕ) :
    Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ :=
  Matrix.of fun i j ↦ fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C i.1 (S - i.1) j.1 (S - j.1)
theorem rwaFockMatrix_def : rwaFockMatrix = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C S ↦
    Matrix.of fun i j ↦ fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C i.1 (S - i.1) j.1 (S - j.1) := (rfl)
@[simp] theorem rwaFockMatrix_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (S : ℕ)
    (i j : Fin (S + 1)) : rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S i j =
      fockMatrixElem ω₁ ω₂ ħ A₁₂ A₂₁ B C i.1 (S - i.1) j.1 (S - j.1) := (rfl)

private lemma rwaFockMatrix_entry_eq (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (S : ℕ)
    (i j : Fin (S + 1)) : rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S i j = (if i = j then ((ħ * ω₁ *
      ((j.1 : ℝ) + 1 / 2) + ħ * ω₂ * ((S - j.1 : ℕ) + 1 / 2) : ℝ) : ℂ) else 0) + (if i.1 + 1 = j.1
      then rwaBeta A₁₂ A₂₁ B C * (sqrt ((j.1 : ℝ) * ((S - j.1 : ℕ) + 1)) : ℂ) else 0) +
      (if i.1 = j.1 + 1 then rwaGamma A₁₂ A₂₁ B C *
        (sqrt (((j.1 : ℝ) + 1) * (S - j.1 : ℕ)) : ℂ) else 0) := by
  rw [rwaFockMatrix_apply, fockMatrixElem_apply]
  have hi : i.1 ≤ S := Nat.lt_succ_iff.mp i.2; have hj : j.1 ≤ S := Nat.lt_succ_iff.mp j.2
  have h1 : (i.1 = j.1 ∧ S - i.1 = S - j.1) ↔ i = j := ⟨fun ⟨h, _⟩ ↦ Fin.ext h, (· ▸ ⟨rfl, rfl⟩)⟩
  have h2 : (if i.1 = j.1 - 1 ∧ S - i.1 = S - j.1 - 1 then rwaAlpha A₁₂ A₂₁ B C *
      (sqrt ((j.1 : ℝ) * ((S - j.1 : ℕ) : ℝ)) : ℂ) else 0) = 0 := by
    split_ifs <;> [rcases (show j.1 = 0 ∨ S - j.1 = 0 by omega) with h0 | h0 <;> simp [h0]; rfl]
  have h5 : (if i.1 = j.1 + 1 ∧ S - i.1 = S - j.1 + 1 then rwaDelta A₁₂ A₂₁ B C *
      (sqrt (((j.1 : ℝ) + 1) * (((S - j.1 : ℕ) : ℝ) + 1)) : ℂ) else 0) = 0 := by
    split_ifs <;> [omega; rfl]
  rw [h2, h5, add_zero, add_zero]
  simp only [h1, (by omega : (i.1 = j.1 - 1 ∧ S - i.1 = S - j.1 + 1) ↔ i.1 + 1 = j.1),
    (by omega : (i.1 = j.1 + 1 ∧ S - i.1 = S - j.1 - 1) ↔ i.1 = j.1 + 1)]
private lemma star_rwaGamma_eq_rwaBeta_iff (A₁₂ A₂₁ B C : ℂ) :
    star (rwaGamma A₁₂ A₂₁ B C) = rwaBeta A₁₂ A₂₁ B C ↔ A₁₂.re = A₂₁.re ∧ B.im = C.im := by
  simp only [rwaGamma_apply, rwaBeta_apply, Complex.star_def, Complex.ext_iff,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.add_im, Complex.sub_im, Complex.neg_im]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma star_offdiag_rwa {x y : ℂ} (hxy : star x = y) (S : ℕ) (a b : Fin (S + 1)) :
    star (if b.1 + 1 = a.1 then x * (sqrt ((a.1 : ℝ) * ((S - a.1 : ℕ) + 1)) : ℂ) else 0) =
      if a.1 = b.1 + 1 then y * (sqrt (((b.1 : ℝ) + 1) * (S - b.1 : ℕ)) : ℂ) else 0 := by
  have ha : a.1 ≤ S := Nat.lt_succ_iff.mp a.2
  split_ifs with h1 h2 <;> [skip; omega; omega; simp]
  have hs1 : ((S - a.1 : ℕ) : ℝ) + 1 = ((S - b.1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : S - a.1 + 1 = S - b.1)
  have ha1 : (a.1 : ℝ) = (b.1 : ℝ) + 1 := by exact_mod_cast h1.symm
  rw [star_mul, hxy, Complex.star_def, Complex.conj_ofReal, hs1, ha1]; ring

/-- The RWA Fock block is Hermitian whenever `A₁₂.re = A₂₁.re` and `B.im = C.im`. -/
theorem isHermitian_rwaFockMatrix_of_re_eq (ω₁ ω₂ ħ : ℝ) {A₁₂ A₂₁ B C : ℂ}
    (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im) (S : ℕ) :
    (rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, rwaFockMatrix_entry_eq, rwaFockMatrix_entry_eq,
    star_add, star_add]
  have hbg := (star_rwaGamma_eq_rwaBeta_iff A₁₂ A₂₁ B C).mpr ⟨hA, hBC⟩
  have hgb : star (rwaBeta A₁₂ A₂₁ B C) = rwaGamma A₁₂ A₂₁ B C := by rw [← hbg, star_star]
  have hdiag : star (if j = i then ((ħ * ω₁ * ((i.1 : ℝ) + 1 / 2) + ħ * ω₂ * ((S - i.1 : ℕ) +
      1 / 2) : ℝ) : ℂ) else 0) = if i = j then ((ħ * ω₁ * ((j.1 : ℝ) + 1 / 2) + ħ * ω₂ *
      ((S - j.1 : ℕ) + 1 / 2) : ℝ) : ℂ) else 0 := by
    by_cases h : i = j; · subst h; simp
    · simp [h, Ne.symm h]
  have hsub2 := (congrArg star (star_offdiag_rwa hgb S j i)).symm.trans (star_star _)
  rw [hdiag, star_offdiag_rwa hgb S i j, hsub2]; ring

/-- For `S > 0`, `rwaFockMatrix` is Hermitian iff `A₁₂.re = A₂₁.re` and `B.im = C.im`. -/
theorem isHermitian_rwaFockMatrix_iff (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ)
    {S : ℕ} (hS : 0 < S) :
    (rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S).IsHermitian ↔ A₁₂.re = A₂₁.re ∧ B.im = C.im := by
  refine ⟨fun hH ↦ ?_, fun ⟨hA, hBC⟩ ↦ isHermitian_rwaFockMatrix_of_re_eq ω₁ ω₂ ħ hA hBC S⟩
  let i0 : Fin (S + 1) := ⟨0, Nat.succ_pos S⟩; let i1 : Fin (S + 1) := ⟨1, Nat.succ_lt_succ hS⟩
  have hent := congrArg (fun M : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ ↦ M i0 i1) hH
  rw [Matrix.conjTranspose_apply, rwaFockMatrix_entry_eq, rwaFockMatrix_entry_eq] at hent
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  have hS1 : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by exact_mod_cast Nat.sub_add_cancel hS
  simp only [i0, i1, h01, h01.symm, ↓reduceIte, Nat.cast_zero, zero_add, Nat.sub_zero,
    Nat.cast_one, one_mul, hS1] at hent
  have hstar : star (rwaGamma A₁₂ A₂₁ B C) * (sqrt S : ℂ) = rwaBeta A₁₂ A₂₁ B C * (sqrt S : ℂ) := by
    have hsc : star (sqrt S : ℂ) = (sqrt S : ℂ) := by simp
    simpa [star_mul, hsc, mul_comm] using hent
  have hsq0 : (sqrt S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (star_rwaGamma_eq_rwaBeta_iff A₁₂ A₂₁ B C).mp (mul_right_cancel₀ hsq0 hstar)

/-- `rwaFockMatrix` is Hermitian for purely imaginary `A₁₂, A₂₁` and real `B, C`. -/
theorem isHermitian_rwaFockMatrix_of_imag_real (ω₁ ω₂ ħ : ℝ) {A₁₂ A₂₁ B C : ℂ}
    (hA₁₂ : A₁₂.re = 0) (hA₂₁ : A₂₁.re = 0) (hB : B.im = 0) (hC : C.im = 0) (S : ℕ) :
    (rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S).IsHermitian :=
  isHermitian_rwaFockMatrix_of_re_eq ω₁ ω₂ ħ (hA₁₂.trans hA₂₁.symm) (hB.trans hC.symm) S

/-! ## Coordinate Transformation, Phase Conjugation, and Parameter Identities -/

/-- Transformed squared frequency coefficient `ω₁,x²` in rotated coordinates. -/
def ω₁xSq (ω₁ ω₂ : ℝ) (B : ℂ) (θ δ : ℝ) : ℂ := ((ω₁ ^ 2 * cos θ ^ 2 + ω₂ ^ 2 *
  (1 + δ) ^ 2 * sin θ ^ 2 : ℝ) : ℂ) - B * ((sqrt (ω₁ * ω₂) * sin (2 * θ) * (1 + δ) : ℝ) : ℂ)
theorem ω₁xSq_def : ω₁xSq = fun ω₁ ω₂ B θ δ ↦ ((ω₁ ^ 2 * cos θ ^ 2 + ω₂ ^ 2 *
    (1 + δ) ^ 2 * sin θ ^ 2 : ℝ) : ℂ) - B * ((sqrt (ω₁ * ω₂) * sin (2 * θ) * (1 + δ) : ℝ) : ℂ) :=
  (rfl)
@[simp] theorem ω₁xSq_apply (ω₁ ω₂ : ℝ) (B : ℂ) (θ δ : ℝ) : ω₁xSq ω₁ ω₂ B θ δ = ((ω₁ ^ 2 *
    cos θ ^ 2 + ω₂ ^ 2 * (1 + δ) ^ 2 * sin θ ^ 2 : ℝ) : ℂ) - B * ((sqrt (ω₁ * ω₂) *
    sin (2 * θ) * (1 + δ) : ℝ) : ℂ) := (rfl)

/-- Transformed squared frequency coefficient `ω₂,y²` in rotated coordinates. -/
def ω₂ySq (ω₁ ω₂ : ℝ) (B : ℂ) (θ δ : ℝ) : ℂ := ((ω₂ ^ 2 * cos θ ^ 2 * (1 + δ) ^ 2 +
  ω₁ ^ 2 * sin θ ^ 2 : ℝ) : ℂ) + B * ((sqrt (ω₁ * ω₂) * sin (2 * θ) * (1 + δ) : ℝ) : ℂ)
theorem ω₂ySq_def : ω₂ySq = fun ω₁ ω₂ B θ δ ↦ ((ω₂ ^ 2 * cos θ ^ 2 * (1 + δ) ^ 2 +
    ω₁ ^ 2 * sin θ ^ 2 : ℝ) : ℂ) + B * ((sqrt (ω₁ * ω₂) * sin (2 * θ) * (1 + δ) : ℝ) : ℂ) :=
  (rfl)
@[simp] theorem ω₂ySq_apply (ω₁ ω₂ : ℝ) (B : ℂ) (θ δ : ℝ) : ω₂ySq ω₁ ω₂ B θ δ = ((ω₂ ^ 2 *
    cos θ ^ 2 * (1 + δ) ^ 2 + ω₁ ^ 2 * sin θ ^ 2 : ℝ) : ℂ) + B * ((sqrt (ω₁ * ω₂) *
    sin (2 * θ) * (1 + δ) : ℝ) : ℂ) := (rfl)

/-- Transformed diagonal velocity coefficient `A'₁,₁`. -/
def Ap11 (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : ℂ := -((sin (2 * θ) / 2 : ℝ) : ℂ) *
  (A₁₂ / ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) + (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ))
theorem Ap11_def : Ap11 = fun ω₁ ω₂ A₁₂ A₂₁ θ δ ↦ -((sin (2 * θ) / 2 : ℝ) : ℂ) * (A₁₂ /
    ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) + (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ)) :=
  (rfl)
@[simp] theorem Ap11_apply (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : Ap11 ω₁ ω₂ A₁₂ A₂₁ θ δ =
    -((sin (2 * θ) / 2 : ℝ) : ℂ) * (A₁₂ / ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) +
    (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ)) := (rfl)

/-- Transformed diagonal velocity coefficient `A'₂,₂`. -/
def Ap22 (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : ℂ := ((sin (2 * θ) / 2 : ℝ) : ℂ) *
  (A₁₂ / ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) + (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ))
theorem Ap22_def : Ap22 = fun ω₁ ω₂ A₁₂ A₂₁ θ δ ↦ ((sin (2 * θ) / 2 : ℝ) : ℂ) * (A₁₂ /
    ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) + (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ)) :=
  (rfl)
@[simp] theorem Ap22_apply (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : Ap22 ω₁ ω₂ A₁₂ A₂₁ θ δ =
    ((sin (2 * θ) / 2 : ℝ) : ℂ) * (A₁₂ / ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) +
    (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ)) := (rfl)

/-- Transformed cross velocity coefficient `A'₁,₂`. -/
def Ap12 (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : ℂ := A₁₂ / ((1 + δ : ℝ) : ℂ) *
  (sqrt (ω₁ / ω₂) : ℂ) * ((cos θ ^ 2 : ℝ) : ℂ) - (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ *
  ((1 + δ : ℝ) : ℂ) * ((sin θ ^ 2 : ℝ) : ℂ)
theorem Ap12_def : Ap12 = fun ω₁ ω₂ A₁₂ A₂₁ θ δ ↦ A₁₂ / ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) *
    ((cos θ ^ 2 : ℝ) : ℂ) - (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ) *
    ((sin θ ^ 2 : ℝ) : ℂ) := (rfl)
@[simp] theorem Ap12_apply (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : Ap12 ω₁ ω₂ A₁₂ A₂₁ θ δ =
    A₁₂ / ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) * ((cos θ ^ 2 : ℝ) : ℂ) -
    (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ) * ((sin θ ^ 2 : ℝ) : ℂ) := (rfl)

/-- Transformed cross velocity coefficient `A'₂,₁`. -/
def Ap21 (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : ℂ := -(A₁₂ / ((1 + δ : ℝ) : ℂ) *
  (sqrt (ω₁ / ω₂) : ℂ) * ((sin θ ^ 2 : ℝ) : ℂ)) + (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ *
  ((1 + δ : ℝ) : ℂ) * ((cos θ ^ 2 : ℝ) : ℂ)
theorem Ap21_def : Ap21 = fun ω₁ ω₂ A₁₂ A₂₁ θ δ ↦ -(A₁₂ / ((1 + δ : ℝ) : ℂ) *
    (sqrt (ω₁ / ω₂) : ℂ) * ((sin θ ^ 2 : ℝ) : ℂ)) + (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ *
    ((1 + δ : ℝ) : ℂ) * ((cos θ ^ 2 : ℝ) : ℂ) := (rfl)
@[simp] theorem Ap21_apply (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ : ℂ) (θ δ : ℝ) : Ap21 ω₁ ω₂ A₁₂ A₂₁ θ δ =
    -(A₁₂ / ((1 + δ : ℝ) : ℂ) * (sqrt (ω₁ / ω₂) : ℂ) * ((sin θ ^ 2 : ℝ) : ℂ)) +
    (sqrt (ω₂ / ω₁) : ℂ) * A₂₁ * ((1 + δ : ℝ) : ℂ) * ((cos θ ^ 2 : ℝ) : ℂ) := (rfl)

/-- Transformed bilinear potential coefficient `B'`. -/
def Bp (ω₁ ω₂ : ℝ) (B : ℂ) (θ δ : ℝ) : ℂ :=
  ((sin (2 * θ) / 2 * (ω₁ ^ 2 - ω₂ ^ 2 * (1 + δ) ^ 2) : ℝ) : ℂ) +
  B * ((sqrt (ω₁ * ω₂) * (cos θ ^ 2 * (1 + δ) - sin θ ^ 2 * (1 + δ)) : ℝ) : ℂ)
theorem Bp_def : Bp = fun ω₁ ω₂ B θ δ ↦
    ((sin (2 * θ) / 2 * (ω₁ ^ 2 - ω₂ ^ 2 * (1 + δ) ^ 2) : ℝ) : ℂ) +
    B * ((sqrt (ω₁ * ω₂) * (cos θ ^ 2 * (1 + δ) - sin θ ^ 2 * (1 + δ)) : ℝ) : ℂ) := (rfl)
@[simp] theorem Bp_apply (ω₁ ω₂ : ℝ) (B : ℂ) (θ δ : ℝ) : Bp ω₁ ω₂ B θ δ =
    ((sin (2 * θ) / 2 * (ω₁ ^ 2 - ω₂ ^ 2 * (1 + δ) ^ 2) : ℝ) : ℂ) +
    B * ((sqrt (ω₁ * ω₂) * (cos θ ^ 2 * (1 + δ) - sin θ ^ 2 * (1 + δ)) : ℝ) : ℂ) := (rfl)

/-- Transformed mixed second-derivative coefficient `C'`. -/
def Cp (ω₁ ω₂ : ℝ) (C : ℂ) (θ δ : ℝ) : ℂ := ((-sin (2 * θ) / 2 + sin (2 * θ) /
  (2 * (1 + δ) ^ 2) : ℝ) : ℂ) + C / (sqrt (ω₁ * ω₂) : ℂ) * ((cos (2 * θ) / (1 + δ) : ℝ) : ℂ)
theorem Cp_def : Cp = fun ω₁ ω₂ C θ δ ↦ ((-sin (2 * θ) / 2 + sin (2 * θ) /
    (2 * (1 + δ) ^ 2) : ℝ) : ℂ) + C / (sqrt (ω₁ * ω₂) : ℂ) * ((cos (2 * θ) / (1 + δ) : ℝ) : ℂ) :=
  (rfl)
@[simp] theorem Cp_apply (ω₁ ω₂ : ℝ) (C : ℂ) (θ δ : ℝ) : Cp ω₁ ω₂ C θ δ = ((-sin (2 * θ) / 2 +
    sin (2 * θ) / (2 * (1 + δ) ^ 2) : ℝ) : ℂ) + C / (sqrt (ω₁ * ω₂) : ℂ) *
    ((cos (2 * θ) / (1 + δ) : ℝ) : ℂ) := (rfl)

/-- Transformed first-coordinate kinetic coefficient `a`. -/
def coeffA (ω₁ ω₂ : ℝ) (C : ℂ) (θ δ : ℝ) : ℂ := ((cos θ ^ 2 + sin θ ^ 2 / (1 + δ) ^ 2 : ℝ) : ℂ) +
  ((sin (2 * θ) / (1 + δ) : ℝ) : ℂ) * C / (sqrt (ω₁ * ω₂) : ℂ)
theorem coeffA_def : coeffA = fun ω₁ ω₂ C θ δ ↦ ((cos θ ^ 2 + sin θ ^ 2 / (1 + δ) ^ 2 : ℝ) : ℂ) +
    ((sin (2 * θ) / (1 + δ) : ℝ) : ℂ) * C / (sqrt (ω₁ * ω₂) : ℂ) := (rfl)
@[simp] theorem coeffA_apply (ω₁ ω₂ : ℝ) (C : ℂ) (θ δ : ℝ) : coeffA ω₁ ω₂ C θ δ =
    ((cos θ ^ 2 + sin θ ^ 2 / (1 + δ) ^ 2 : ℝ) : ℂ) +
    ((sin (2 * θ) / (1 + δ) : ℝ) : ℂ) * C / (sqrt (ω₁ * ω₂) : ℂ) := (rfl)

/-- Transformed second-coordinate kinetic coefficient `b`. -/
def coeffB (ω₁ ω₂ : ℝ) (C : ℂ) (θ δ : ℝ) : ℂ := ((sin θ ^ 2 + cos θ ^ 2 / (1 + δ) ^ 2 : ℝ) : ℂ) -
  ((sin (2 * θ) / (1 + δ) : ℝ) : ℂ) * C / (sqrt (ω₁ * ω₂) : ℂ)
theorem coeffB_def : coeffB = fun ω₁ ω₂ C θ δ ↦ ((sin θ ^ 2 + cos θ ^ 2 / (1 + δ) ^ 2 : ℝ) : ℂ) -
    ((sin (2 * θ) / (1 + δ) : ℝ) : ℂ) * C / (sqrt (ω₁ * ω₂) : ℂ) := (rfl)
@[simp] theorem coeffB_apply (ω₁ ω₂ : ℝ) (C : ℂ) (θ δ : ℝ) : coeffB ω₁ ω₂ C θ δ =
    ((sin θ ^ 2 + cos θ ^ 2 / (1 + δ) ^ 2 : ℝ) : ℂ) -
    ((sin (2 * θ) / (1 + δ) : ℝ) : ℂ) * C / (sqrt (ω₁ * ω₂) : ℂ) := (rfl)

/-- Coordinate change `(x, y) ↦ (√ω₁ (x cos θ + y sin θ), √ω₂ (-x sin θ + y cos θ)(1 + δ))`. -/
def coordTransform (ω₁ ω₂ θ δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (sqrt ω₁ * (p.1 * cos θ + p.2 * sin θ), sqrt ω₂ * (-p.1 * sin θ + p.2 * cos θ) * (1 + δ))
theorem coordTransform_def : coordTransform = fun ω₁ ω₂ θ δ p ↦ (sqrt ω₁ *
    (p.1 * cos θ + p.2 * sin θ), sqrt ω₂ * (-p.1 * sin θ + p.2 * cos θ) * (1 + δ)) := (rfl)
@[simp] theorem coordTransform_apply (ω₁ ω₂ θ δ : ℝ) (p : ℝ × ℝ) : coordTransform ω₁ ω₂ θ δ p =
    (sqrt ω₁ * (p.1 * cos θ + p.2 * sin θ),
      sqrt ω₂ * (-p.1 * sin θ + p.2 * cos θ) * (1 + δ)) := (rfl)

/-- Differential Hamiltonian operator in the rotated and sheared coordinates `(x, y)`. -/
def eq1BHamiltonianOp (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ B C : ℂ) (θ δ : ℝ)
    (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (ω₁xSq ω₁ ω₂ B θ δ * ((p.1 ^ 2 : ℝ) : ℂ) * f p - coeffA ω₁ ω₂ C θ δ *
  partial₁₁ f p) + ((1 / 2 : ℝ) : ℂ) * (ω₂ySq ω₁ ω₂ B θ δ * ((p.2 ^ 2 : ℝ) : ℂ) * f p -
  coeffB ω₁ ω₂ C θ δ * partial₂₂ f p) + Ap11 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) * partial₁ f p +
  Ap22 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.2 : ℂ) * partial₂ f p + Ap12 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) *
  partial₂ f p + Ap21 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.2 : ℂ) * partial₁ f p + Bp ω₁ ω₂ B θ δ * (p.1 : ℂ) *
  (p.2 : ℂ) * f p + Cp ω₁ ω₂ C θ δ * partial₁₂ f p
theorem eq1BHamiltonianOp_def : eq1BHamiltonianOp = fun ω₁ ω₂ A₁₂ A₂₁ B C θ δ f p ↦
    ((1 / 2 : ℝ) : ℂ) * (ω₁xSq ω₁ ω₂ B θ δ * ((p.1 ^ 2 : ℝ) : ℂ) * f p - coeffA ω₁ ω₂ C θ δ *
    partial₁₁ f p) + ((1 / 2 : ℝ) : ℂ) * (ω₂ySq ω₁ ω₂ B θ δ * ((p.2 ^ 2 : ℝ) : ℂ) * f p -
    coeffB ω₁ ω₂ C θ δ * partial₂₂ f p) + Ap11 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) * partial₁ f p +
    Ap22 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.2 : ℂ) * partial₂ f p + Ap12 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) *
    partial₂ f p + Ap21 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.2 : ℂ) * partial₁ f p + Bp ω₁ ω₂ B θ δ * (p.1 : ℂ) *
    (p.2 : ℂ) * f p + Cp ω₁ ω₂ C θ δ * partial₁₂ f p := (rfl)
@[simp] theorem eq1BHamiltonianOp_apply (ω₁ ω₂ : ℝ) (A₁₂ A₂₁ B C : ℂ) (θ δ : ℝ)
    (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : eq1BHamiltonianOp ω₁ ω₂ A₁₂ A₂₁ B C θ δ f p = ((1 / 2 : ℝ) : ℂ) *
    (ω₁xSq ω₁ ω₂ B θ δ * ((p.1 ^ 2 : ℝ) : ℂ) * f p - coeffA ω₁ ω₂ C θ δ * partial₁₁ f p) +
    ((1 / 2 : ℝ) : ℂ) * (ω₂ySq ω₁ ω₂ B θ δ * ((p.2 ^ 2 : ℝ) : ℂ) * f p - coeffB ω₁ ω₂ C θ δ *
    partial₂₂ f p) + Ap11 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) * partial₁ f p + Ap22 ω₁ ω₂ A₁₂ A₂₁ θ δ *
    (p.2 : ℂ) * partial₂ f p + Ap12 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.1 : ℂ) * partial₂ f p +
    Ap21 ω₁ ω₂ A₁₂ A₂₁ θ δ * (p.2 : ℂ) * partial₁ f p + Bp ω₁ ω₂ B θ δ * (p.1 : ℂ) * (p.2 : ℂ) *
    f p + Cp ω₁ ω₂ C θ δ * partial₁₂ f p := (rfl)

/-- Pulling back a `C²` function along `coordTransform` gives `dimlessHamiltonianOp` (`ħ = 1`). -/
theorem coordTransform_pullback_eq_1B
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (A₁₂ A₂₁ B C : ℂ)
    (θ : ℝ) {δ : ℝ} (hδ : 1 + δ ≠ 0) {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) (p : ℝ × ℝ) :
    eq1BHamiltonianOp ω₁ ω₂ A₁₂ A₂₁ B C θ δ (fun q ↦ g (coordTransform ω₁ ω₂ θ δ q)) p =
      dimlessHamiltonianOp ω₁ ω₂ 1 A₁₂ A₂₁ B C g (coordTransform ω₁ ω₂ θ δ p) := by
  set a := sqrt ω₁ * cos θ; set b := sqrt ω₁ * sin θ
  set c := -(sqrt ω₂ * sin θ * (1 + δ)); set d := sqrt ω₂ * cos θ * (1 + δ)
  set y := coordTransform ω₁ ω₂ θ δ p
  have hL : (fun q ↦ g (coordTransform ω₁ ω₂ θ δ q)) = fun q ↦ g (linMap2 a b c d q) :=
    funext fun q ↦ by simp only [coordTransform_apply, linMap2, a, b, c, d]; ring_nf
  have hLp : linMap2 a b c d p = y := by
    simp only [coordTransform_apply, linMap2, a, b, c, d, y]; ring_nf
  obtain ⟨hp1, hp2, hp11, hp22, hp12⟩ := partial_linMap2 hg a b c d p
  rw [hLp] at hp1 hp2 hp11 hp22 hp12; rw [hL]
  have hcos2 : cos (2 * θ) = cos θ ^ 2 - sin θ ^ 2 := by
    linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  simp only [eq1BHamiltonianOp_apply, dimlessHamiltonianOp_apply, ω₁xSq_apply, ω₂ySq_apply,
    Ap11_apply, Ap22_apply, Ap12_apply, Ap21_apply, Bp_apply, Cp_apply, coeffA_apply,
    coeffB_apply, hp1, hp2, hp11, hp22, hp12, hLp]
  rw [Real.sqrt_mul hω₁.le, Real.sqrt_div hω₁.le, Real.sqrt_div hω₂.le, Real.sin_two_mul θ, hcos2]
  have h1dC : (1 + (δ : ℂ)) ≠ 0 := by exact_mod_cast hδ
  have hw1C : (sqrt ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hw2C : (sqrt ω₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs1 : (sqrt ω₁ : ℂ) ^ 2 = (ω₁ : ℂ) := by exact_mod_cast Real.sq_sqrt hω₁.le
  have hs2 : (sqrt ω₂ : ℂ) ^ 2 = (ω₂ : ℂ) := by exact_mod_cast Real.sq_sqrt hω₂.le
  have htrig : (sin θ : ℂ) ^ 2 + (cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hy1 : (y.1 : ℂ) = (sqrt ω₁ : ℂ) * ((p.1 : ℂ) * (cos θ : ℂ) + (p.2 : ℂ) * (sin θ : ℂ)) := by
    simp [y, coordTransform_apply]
  have hy2 : (y.2 : ℂ) = (sqrt ω₂ : ℂ) * (-(p.1 : ℂ) * (sin θ : ℂ) + (p.2 : ℂ) * (cos θ : ℂ)) *
      (1 + (δ : ℂ)) := by simp [y, coordTransform_apply]
  simp only [a, b, c, d, hy1, hy2, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  set s : ℂ := (sin θ : ℂ); set co : ℂ := (cos θ : ℂ); set d1 : ℂ := 1 + (δ : ℂ)
  set w1 : ℂ := (sqrt ω₁ : ℂ); set w2 : ℂ := (sqrt ω₂ : ℂ)
  have hco2 : co ^ 2 = 1 - s ^ 2 := eq_sub_of_add_eq' htrig
  have hco3 : co ^ 3 = co * (1 - s ^ 2) := by rw [pow_succ, hco2]; ring
  have hco4 : co ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hco2]
  have hw13 : w1 ^ 3 = w1 * (ω₁ : ℂ) := by rw [pow_succ, hs1]; ring
  have hw23 : w2 ^ 3 = w2 * (ω₂ : ℂ) := by rw [pow_succ, hs2]; ring
  field_simp; ring_nf; simp only [hs1, hs2, hw13, hw23, hco2, hco3, hco4]; ring

/-- Multiplication by the quadratic phase factor `exp(i α x y)`. -/
def phaseMul (α : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ) * (p.2 : ℂ)) * ψ p
theorem phaseMul_def : phaseMul = fun (α : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) ↦
    Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ) * (p.2 : ℂ)) * ψ p := (rfl)
@[simp] theorem phaseMul_apply (α : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : phaseMul α ψ p =
    Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ) * (p.2 : ℂ)) * ψ p := (rfl)

private lemma hasDerivAt_cexp_mul {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (c : ℂ) : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) * f u)
      (Complex.exp (c * (x : ℂ)) * (f' + c * f x)) x := by
  have hl : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c
  have hce := hl.cexp
  convert hce.fun_mul hf using 1; ring
private lemma phaseMul_inv_eq_one (α : ℝ) (p : ℝ × ℝ) : Complex.exp (Complex.I * (α : ℂ) *
    (p.1 : ℂ) * (p.2 : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (p.1 : ℂ) * (p.2 : ℂ)) =
    1 := by
  rw [← Complex.exp_add, show Complex.I * (α : ℂ) * (p.1 : ℂ) * (p.2 : ℂ) +
    Complex.I * ((-α : ℝ) : ℂ) * (p.1 : ℂ) * (p.2 : ℂ) = 0 by push_cast; ring, Complex.exp_zero]

/-- Exact phase-conjugation identity for `∂₁` under `exp(i α x y)`. -/
theorem partial₁_phaseMul_conj (α : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (p : ℝ × ℝ) :
    phaseMul α (partial₁ (phaseMul (-α) ψ)) p =
      partial₁ ψ p - Complex.I * (α : ℂ) * (p.2 : ℂ) * ψ p := by
  have h := hasDerivAt_cexp_mul (hasDerivAt_p1 (hψ.differentiable (by norm_num)) p)
    (Complex.I * ((-α : ℝ) : ℂ) * (p.2 : ℂ))
  have hp : deriv (fun u : ℝ ↦ phaseMul (-α) ψ (u, p.2)) p.1 =
      Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (p.1 : ℂ) * (p.2 : ℂ)) *
        (partial₁ ψ p + Complex.I * ((-α : ℝ) : ℂ) * (p.2 : ℂ) * ψ p) := by
    rw [show (fun u : ℝ ↦ phaseMul (-α) ψ (u, p.2)) = fun u : ℝ ↦ Complex.exp
        (Complex.I * ((-α : ℝ) : ℂ) * (p.2 : ℂ) * (u : ℂ)) * ψ (u, p.2) from
      funext fun u ↦ by rw [phaseMul_apply]; ring_nf, h.deriv]; ring_nf
  have hinv := phaseMul_inv_eq_one α p
  push_cast at hp hinv ⊢; rw [phaseMul_apply, partial₁_apply, hp]
  linear_combination (partial₁ ψ p - Complex.I * (α : ℂ) * (p.2 : ℂ) * ψ p) * hinv

/-- Exact phase-conjugation identity for `∂₂` under `exp(i α x y)`. -/
theorem partial₂_phaseMul_conj (α : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (p : ℝ × ℝ) :
    phaseMul α (partial₂ (phaseMul (-α) ψ)) p =
      partial₂ ψ p - Complex.I * (α : ℂ) * (p.1 : ℂ) * ψ p := by
  have h := hasDerivAt_cexp_mul (hasDerivAt_p2 (hψ.differentiable (by norm_num)) p)
    (Complex.I * ((-α : ℝ) : ℂ) * (p.1 : ℂ))
  have hp : deriv (fun v : ℝ ↦ phaseMul (-α) ψ (p.1, v)) p.2 =
      Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (p.1 : ℂ) * (p.2 : ℂ)) *
        (partial₂ ψ p + Complex.I * ((-α : ℝ) : ℂ) * (p.1 : ℂ) * ψ p) :=
    (show (fun v : ℝ ↦ phaseMul (-α) ψ (p.1, v)) = fun v : ℝ ↦ Complex.exp (Complex.I *
        ((-α : ℝ) : ℂ) * (p.1 : ℂ) * (v : ℂ)) * ψ (p.1, v) from
      funext fun v ↦ by rw [phaseMul_apply]) ▸ h.deriv
  have hinv := phaseMul_inv_eq_one α p
  push_cast at hp hinv ⊢; rw [phaseMul_apply, partial₂_apply, hp]
  linear_combination (partial₂ ψ p - Complex.I * (α : ℂ) * (p.1 : ℂ) * ψ p) * hinv

/-- BCH cancellation identities for `α` and `γ` in terms of `ε₁ ≠ 0`. -/
theorem alpha_mul_one_add_alpha_gamma_add_gamma {ε₁ : ℝ} (hε : ε₁ ≠ 0) :
    let s : ℝ := if 0 < ε₁ then 1 else -1
    let α : ℝ := ε₁ - s * sqrt (1 + ε₁ ^ 2)
    let γ : ℝ := s / (2 * sqrt (1 + ε₁ ^ 2))
    α * (1 + α * γ) + γ = 0 ∧ 1 + α * γ = (1 + α ^ 2)⁻¹ := by
  intro s α γ
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs3 : s ^ 3 = s := by rw [pow_succ, hs2, one_mul]
  have hr0 : sqrt (1 + ε₁ ^ 2) ≠ 0 := by positivity
  have hr2 : sqrt (1 + ε₁ ^ 2) ^ 2 = 1 + ε₁ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨by dsimp [α, γ]; field_simp; ring_nf; simp only [hs2, hs3, hr2]; ring,
    eq_inv_of_mul_eq_one_left ?_⟩
  have h1 : 1 + α * γ = (sqrt (1 + ε₁ ^ 2) + s * ε₁) / (2 * sqrt (1 + ε₁ ^ 2)) := by
    dsimp [α, γ]; field_simp; linear_combination -sqrt (1 + ε₁ ^ 2) * hs2
  have h2 : 1 + α ^ 2 = 2 * sqrt (1 + ε₁ ^ 2) * (sqrt (1 + ε₁ ^ 2) - s * ε₁) := by
    dsimp [α]; linear_combination (s ^ 2 - 2) * hr2 + (1 + ε₁ ^ 2) * hs2
  rw [h1, h2]; field_simp; linear_combination hr2 - ε₁ ^ 2 * hs2

/-- Angle relation `2 α / (1 - α²) = -1 / ε₁`. -/
theorem two_mul_alpha_div_one_sub_alpha_sq {ε₁ : ℝ} (hε : ε₁ ≠ 0) :
    let s : ℝ := if 0 < ε₁ then 1 else -1
    let α : ℝ := ε₁ - s * sqrt (1 + ε₁ ^ 2)
    2 * α / (1 - α ^ 2) = -1 / ε₁ := by
  intro s α
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hr2 : sqrt (1 + ε₁ ^ 2) ^ 2 = 1 + ε₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hquad : 1 - α ^ 2 = -2 * ε₁ * α := by
    dsimp [α]; linear_combination -(1 + ε₁ ^ 2) * hs2 - s ^ 2 * hr2
  have ha0 : α ≠ 0 := by intro h; rw [h] at hquad; norm_num at hquad
  rw [hquad]; field_simp

/-- Composition law `ε₁ ε₂ / √(1 + ε₁² + ε₂²) = Δω / √(BC² + AA²)`. -/
theorem appendix_eps_composition {Δω BC AA : ℝ} (hΔ : 0 < Δω) (hBC : 0 < BC) (hAA : 0 < AA) :
    let ε₁ : ℝ := Δω / BC
    let ε₂ : ℝ := sqrt (Δω ^ 2 + BC ^ 2) / AA
    ε₁ * ε₂ / sqrt (1 + ε₁ ^ 2 + ε₂ ^ 2) = Δω / sqrt (BC ^ 2 + AA ^ 2) := by
  intro ε₁ ε₂
  have hrad : 1 + ε₁ ^ 2 + ε₂ ^ 2 = (Δω ^ 2 + BC ^ 2) * (BC ^ 2 + AA ^ 2) / (BC ^ 2 * AA ^ 2) := by
    dsimp [ε₁, ε₂]; rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  have hsqrt : sqrt (1 + ε₁ ^ 2 + ε₂ ^ 2) =
      sqrt (Δω ^ 2 + BC ^ 2) * sqrt (BC ^ 2 + AA ^ 2) / (BC * AA) := by
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      show sqrt (BC ^ 2 * AA ^ 2) = BC * AA by
        rw [show BC ^ 2 * AA ^ 2 = (BC * AA) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
  rw [hsqrt]; dsimp [ε₁, ε₂]
  have h1 : sqrt (Δω ^ 2 + BC ^ 2) ≠ 0 := by positivity
  have h2 : sqrt (BC ^ 2 + AA ^ 2) ≠ 0 := by positivity
  field_simp

/-- Equivalence between Rabi frequency `√(‖B - C‖² + ‖A₁₂ - A₂₁‖²)` and RWA norm. -/
theorem rabiFreq_eq_rwaBetaGamma (A₁₂ A₂₁ B C : ℂ) :
    sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) =
      sqrt 2 * sqrt (‖rwaBeta A₁₂ A₂₁ B C‖ ^ 2 + ‖rwaGamma A₁₂ A₂₁ B C‖ ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]; congr 1; rw [rwaBeta_apply, rwaGamma_apply]
  rw [show (-A₁₂ + A₂₁ + B - C) / 2 = ((B - C) - (A₁₂ - A₂₁)) / 2 by ring,
    show (A₁₂ - A₂₁ + B - C) / 2 = ((B - C) + (A₁₂ - A₂₁)) / 2 by ring,
    norm_div, norm_div, Complex.norm_two, div_pow, div_pow]
  linarith [parallelogram_law_with_norm ℝ (B - C) (A₁₂ - A₂₁)]

/-! ## Errata Counterexample Theorems (Standard Lean Axioms Only) -/

/-- Counterexample: literal real `k₁ = 1` coupling is non-Hermitian in Fock space. -/
theorem real_momentum_coupling_nonHermitian :
    let A₁₂ := dimlessA12 1 1 1 1 1 1; let A₂₁ := dimlessA21 1 1 1 1 1 0
    let B := dimlessB 1 1 1 1 1 0; let C := dimlessC 1 1 1 1 1 0
    fockMatrixElem 1 1 1 A₁₂ A₂₁ B C 0 1 1 0 ≠
      star (fockMatrixElem 1 1 1 A₁₂ A₂₁ B C 1 0 0 1) ∧
    ¬ (rwaFockMatrix 1 1 1 A₁₂ A₂₁ B C 1).IsHermitian := by
  intro A₁₂ A₂₁ B C
  rw [show A₁₂ = 1 by simp [A₁₂], show A₂₁ = 0 by simp [A₂₁],
    show B = 0 by simp [B], show C = 0 by simp [C]]
  exact ⟨by simp [fockMatrixElem_apply, rwaBeta_apply, rwaGamma_apply]; norm_num,
    by rw [isHermitian_rwaFockMatrix_iff 1 1 1 1 0 0 0 (by norm_num)]; norm_num⟩

/-- Counterexample: the unapproximated Hamiltonian maps `|0, 0⟩` to `(1 / 2) |1, 1⟩` (`k₃ = 1`). -/
theorem unapproximated_hamiltonian_not_number_conserving :
    let A₁₂ := dimlessA12 1 1 1 1 1 0; let A₂₁ := dimlessA21 1 1 1 1 1 0
    let B := dimlessB 1 1 1 1 1 1; let C := dimlessC 1 1 1 1 1 0
    fockMatrixElem 1 1 1 A₁₂ A₂₁ B C 1 1 0 0 = (1 / 2 : ℂ) ∧
    fockMatrixElem 1 1 1 A₁₂ A₂₁ B C 1 1 0 0 ≠ 0 := by
  intro A₁₂ A₂₁ B C
  rw [show A₁₂ = 0 by simp [A₁₂], show A₂₁ = 0 by simp [A₂₁],
    show B = 1 by simp [B], show C = 0 by simp [C]]
  simp only [fockMatrixElem_apply, rwaDelta_apply]; norm_num

end Papers.arxiv_2402_00806
