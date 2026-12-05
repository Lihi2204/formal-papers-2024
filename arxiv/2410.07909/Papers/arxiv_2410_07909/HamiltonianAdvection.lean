module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Over, Sergio Bengoechea, Peter
   Brearley, Sylvain Laizet, Thomas Rung, "Quantum Algorithm for the Advection-Diffusion
   Equation by Direct Block Encoding of the Time-Marching Operator", arXiv:2410.07909,
   https://arxiv.org/abs/2410.07909, DOI: https://doi.org/10.1103/d8hb-fv93. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2410_07909.BlockEncoding

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quantum Advection Algorithm via Hamiltonian Simulation

This module formalizes Section II.B (`sec:advection`, Eqs. (12)–(14)) of `arXiv:2410.07909`
(Over, Bengoechea, Brearley, Laizet, Rung): the Hermitian dilation Hamiltonian `H` of an
advection-like operator `Ahat`, the exact block-matrix trigonometric formula for `exp(-i H θ)`,
the explicit `θ = π / 2` block-encoding error bound `O(‖K‖²)` for `Ahat = I + K` with `Kᴴ = -K`,
and the near-unit postselection probability bound.

## Main definitions

* `Papers.arxiv_2410_07909.fromBlocksBool`: `2 × 2` block matrix on `Bool × ι`.
* `Papers.arxiv_2410_07909.advectionHamiltonian`: the Hermitian Hamiltonian
  `H = [[0, -i Ahatᴴ], [i Ahat, 0]]` (Eq. (12)).
* `Papers.arxiv_2410_07909.cosSqrtMul`, `Papers.arxiv_2410_07909.sincSqrtMul`: matrix
  trigonometric blocks `cos(√P θ)` and `sin(√P θ) / √P` defined via continuous functional
  calculus on positive semidefinite Hermitian matrices.
* `Papers.arxiv_2410_07909.advectionBlockUnitary`: the unitary `(X ⊗ I) exp(-i H θ)` placing
  the approximate advection block in the `(|0⟩, |0⟩)` position for LCU composition.

## Main results

* `Papers.arxiv_2410_07909.exp_advectionHamiltonian_eq_blocks`: exact `2 × 2` block-matrix
  trigonometric formula Eq. (14) for `exp(-i H θ)` for arbitrary complex matrices `Ahat` and
  arbitrary real evolution time `θ`.
* `Papers.arxiv_2410_07909.sincSqrtMul_eq_sin_mul_inv_sqrt`: identification of the
  functional-calculus block with `cfc (sin(√· θ)) P * (CFC.sqrt P)⁻¹` whenever `P` is positive
  definite.
* `Papers.arxiv_2410_07909.norm_advectionBlock_sub_le`: explicit operator-norm error bound
  `‖A_tilde - Ahat‖ ≤ (1/2) ‖K‖² + (π²/32) ‖K‖⁴` at `θ = π / 2` for `Ahat = I + K`, `Kᴴ = -K`.
* `Papers.arxiv_2410_07909.norm_cosSqrtMul_pi_div_two_le`: bound `‖cos(√(Ahatᴴ Ahat) π/2)‖ ≤
  (π/4) ‖K‖²`, certifying near-certain postselection (`≥ 1 - (π²/16) ‖K‖⁴`).
-/

public section

namespace Papers.arxiv_2410_07909

open Matrix Cslib.Quantum
open scoped Matrix Kronecker ComplexOrder MatrixOrder

section BlockBoolBasic

variable {ι : Type*}

/-- Construct a `2 × 2` block matrix indexed by `Bool × ι` with `false` as top/left (`|0⟩`) and
`true` as bottom/right (`|1⟩`). -/
def fromBlocksBool (A B C D : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q =>
    match p.1, q.1 with
    | false, false => A p.2 q.2
    | false, true => B p.2 q.2
    | true, false => C p.2 q.2
    | true, true => D p.2 q.2

@[simp]
theorem fromBlocksBool_apply_ff (A B C D : Matrix ι ι ℂ) (i j : ι) :
    fromBlocksBool A B C D (false, i) (false, j) = A i j := by
  rfl

@[simp]
theorem fromBlocksBool_apply_ft (A B C D : Matrix ι ι ℂ) (i j : ι) :
    fromBlocksBool A B C D (false, i) (true, j) = B i j := by
  rfl

@[simp]
theorem fromBlocksBool_apply_tf (A B C D : Matrix ι ι ℂ) (i j : ι) :
    fromBlocksBool A B C D (true, i) (false, j) = C i j := by
  rfl

@[simp]
theorem fromBlocksBool_apply_tt (A B C D : Matrix ι ι ℂ) (i j : ι) :
    fromBlocksBool A B C D (true, i) (true, j) = D i j := by
  rfl

/-- Addition of `2 × 2` block matrices indexed by `Bool × ι`. -/
theorem fromBlocksBool_add (A B C D A' B' C' D' : Matrix ι ι ℂ) :
    fromBlocksBool A B C D + fromBlocksBool A' B' C' D' =
      fromBlocksBool (A + A') (B + B') (C + C') (D + D') := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> rfl

/-- Scalar multiplication of `fromBlocksBool`. -/
theorem fromBlocksBool_smul (c : ℂ) (A B C D : Matrix ι ι ℂ) :
    c • fromBlocksBool A B C D = fromBlocksBool (c • A) (c • B) (c • C) (c • D) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> rfl

/-- Conjugate transpose of `fromBlocksBool`. -/
theorem fromBlocksBool_conjTranspose (A B C D : Matrix ι ι ℂ) :
    (fromBlocksBool A B C D)ᴴ = fromBlocksBool Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> rfl

/-- Identity as a `fromBlocksBool` matrix. -/
theorem fromBlocksBool_one [DecidableEq ι] :
    fromBlocksBool (1 : Matrix ι ι ℂ) 0 0 1 = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [Matrix.one_apply]

/-- Pauli-`X` matrix on `Bool`. -/
def pauliXBool : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = !b then 1 else 0

/-- `pauliXBool` is unitary. -/
theorem pauliXBool_mem_unitaryGroup : pauliXBool ∈ Matrix.unitaryGroup Bool ℂ := by
  have hH : pauliXBool.IsHermitian := by
    change pauliXBoolᴴ = pauliXBool
    ext a b
    cases a <;> cases b <;> simp [pauliXBool]
  have h2 : pauliXBool * pauliXBool = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliXBool, Matrix.mul_apply]
  exact hH.mem_unitaryGroup_of_mul_self h2

/-- The Hermitian dilation Hamiltonian `H = [[0, -i Ahatᴴ], [i Ahat, 0]]` (Eq. (12) of
`arXiv:2410.07909`). -/
def advectionHamiltonian (Ahat : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  fromBlocksBool 0 ((-Complex.I) • Ahatᴴ) (Complex.I • Ahat) 0

@[simp]
theorem advectionHamiltonian_apply_ff (Ahat : Matrix ι ι ℂ) (i j : ι) :
    advectionHamiltonian Ahat (false, i) (false, j) = 0 := by
  rfl

@[simp]
theorem advectionHamiltonian_apply_ft (Ahat : Matrix ι ι ℂ) (i j : ι) :
    advectionHamiltonian Ahat (false, i) (true, j) = -Complex.I * star (Ahat j i) := by
  rfl

@[simp]
theorem advectionHamiltonian_apply_tf (Ahat : Matrix ι ι ℂ) (i j : ι) :
    advectionHamiltonian Ahat (true, i) (false, j) = Complex.I * Ahat i j := by
  rfl

@[simp]
theorem advectionHamiltonian_apply_tt (Ahat : Matrix ι ι ℂ) (i j : ι) :
    advectionHamiltonian Ahat (true, i) (true, j) = 0 := by
  rfl

/-- `advectionHamiltonian Ahat` is Hermitian for every matrix `Ahat`. -/
theorem advectionHamiltonian_isHermitian (Ahat : Matrix ι ι ℂ) :
    (advectionHamiltonian Ahat).IsHermitian := by
  change (advectionHamiltonian Ahat)ᴴ = advectionHamiltonian Ahat
  simp [advectionHamiltonian, fromBlocksBool_conjTranspose, conjTranspose_smul]

/-- Generator identity `-i θ H = [[0, -θ Ahatᴴ], [θ Ahat, 0]]` (Eq. (13) of
`arXiv:2410.07909`). -/
theorem neg_I_mul_advectionHamiltonian (Ahat : Matrix ι ι ℂ) (θ : ℝ) :
    ((-Complex.I) * (θ : ℂ)) • advectionHamiltonian Ahat =
      fromBlocksBool 0 (-(θ : ℂ) • Ahatᴴ) ((θ : ℂ) • Ahat) 0 := by
  rw [advectionHamiltonian, fromBlocksBool_smul]
  congr 1 <;> simp only [smul_zero, smul_smul]
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]

end BlockBoolBasic

section BlockBoolMul

variable {ι : Type*} [Fintype ι]

/-- Multiplication of `2 × 2` block matrices indexed by `Bool × ι`. -/
theorem fromBlocksBool_mul (A B C D A' B' C' D' : Matrix ι ι ℂ) :
    fromBlocksBool A B C D * fromBlocksBool A' B' C' D' =
      fromBlocksBool (A * A' + B * C') (A * B' + B * D')
        (C * A' + D * C') (C * B' + D * D') := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, add_comm]

/-- Multiplying `fromBlocksBool` on the left by `pauliXBool ⊗ₖ 1` swaps top and bottom rows. -/
theorem pauliXBool_kronecker_one_mul_fromBlocksBool [DecidableEq ι] (A B C D : Matrix ι ι ℂ) :
    (pauliXBool ⊗ₖ (1 : Matrix ι ι ℂ)) * fromBlocksBool A B C D = fromBlocksBool C D A B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, pauliXBool, Matrix.kroneckerMap_apply,
      Matrix.one_apply]

end BlockBoolMul

section HamiltonianExponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamiltonian evolution operator `exp(-i θ H)` is unitary for every real `θ` (Eq. (13)). -/
theorem exp_neg_I_advectionHamiltonian_mem_unitaryGroup (Ahat : Matrix ι ι ℂ) (θ : ℝ) :
    NormedSpace.exp (((-Complex.I) * (θ : ℂ)) • advectionHamiltonian Ahat) ∈
      Matrix.unitaryGroup (Bool × ι) ℂ := by
  have h := exp_I_smul_hermitian_mem_unitaryGroup (advectionHamiltonian_isHermitian Ahat) (-θ)
  have hsc : (-Complex.I) * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsc]
  exact h

/-- The scalar function `x ↦ sin(√x · θ) / √x` extended continuously at `x = 0` by `θ`. -/
noncomputable def sincSqrtReal (θ : ℝ) (x : ℝ) : ℝ :=
  if x = 0 then θ else Real.sin (Real.sqrt x * θ) / Real.sqrt x

/-- Matrix cosine of `√P · θ` defined via continuous functional calculus on a Hermitian matrix
`P`. -/
noncomputable def cosSqrtMul (P : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => Real.cos (Real.sqrt x * θ)) P

/-- Matrix `sin(√P · θ) / √P` defined via continuous functional calculus on a Hermitian matrix
`P`. -/
noncomputable def sincSqrtMul (P : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  cfc (sincSqrtReal θ) P

/-- Spectral expansion of `cfc f P` for a Hermitian matrix `P` into a finite real linear
combination of constant rank-one spectral projections `U · E_{kk} · Uᴴ`. -/
private lemma cfc_eq_sum_spectralProj {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (f : ℝ → ℝ) :
    cfc f P = ∑ k : ι, (f (hP.eigenvalues k) : ℂ) •
      ((hP.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single k k 1 *
        (hP.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) := by
  rw [hP.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  have hL :
      ∑ x, (∑ y, (hP.eigenvectorUnitary : Matrix ι ι ℂ) i y *
        (if y = x then (f (hP.eigenvalues y) : ℂ) else 0)) *
        (star (hP.eigenvectorUnitary : Matrix ι ι ℂ)) x j =
      ∑ k, (f (hP.eigenvalues k) : ℂ) *
        ((hP.eigenvectorUnitary : Matrix ι ι ℂ) i k *
          (hP.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ k j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [ite_true, Matrix.star_eq_conjTranspose]
      ring
    · intro y _ hyk; simp [hyk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hL]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro y _ hyk; simp [Ne.symm hyk]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro x _ hxk
    have : ∑ y, (hP.eigenvectorUnitary : Matrix ι ι ℂ) i y *
        (if k = y ∧ k = x then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxk]
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma hasDerivAt_cos_sqrt_mul {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (Real.sqrt x * t)) (-x * sincSqrtReal θ x) θ := by
  have hlin : HasDerivAt (fun t : ℝ => Real.sqrt x * t) (Real.sqrt x) θ := by
    simpa using (hasDerivAt_id θ).const_mul (Real.sqrt x)
  have hcos := hlin.cos
  convert hcos using 1
  by_cases hx0 : x = 0
  · subst hx0; simp [sincSqrtReal]
  · have hsq : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hx (Ne.symm hx0))
    simp only [sincSqrtReal, hx0, ite_false]
    calc
      -x * (Real.sin (Real.sqrt x * θ) / Real.sqrt x)
          = -(Real.sqrt x * Real.sqrt x) * (Real.sin (Real.sqrt x * θ) / Real.sqrt x) := by
            rw [Real.mul_self_sqrt hx]
      _ = -Real.sin (Real.sqrt x * θ) * Real.sqrt x := by
            field_simp [hsq]

private lemma hasDerivAt_sincSqrtReal {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => sincSqrtReal t x) (Real.cos (Real.sqrt x * θ)) θ := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [sincSqrtReal, ite_true, Real.sqrt_zero, zero_mul, Real.cos_zero]
    exact hasDerivAt_id θ
  · have hsq : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hx (Ne.symm hx0))
    have hlin : HasDerivAt (fun t : ℝ => Real.sqrt x * t) (Real.sqrt x) θ := by
      simpa using (hasDerivAt_id θ).const_mul (Real.sqrt x)
    have hsin := (hlin.sin).div_const (Real.sqrt x)
    have hfun : (fun t : ℝ => sincSqrtReal t x) =
        (fun t : ℝ => Real.sin (Real.sqrt x * t) / Real.sqrt x) := by
      funext t; simp [sincSqrtReal, hx0]
    rw [hfun]
    exact hsin.congr_deriv (mul_div_cancel_right₀ _ hsq)

/-- On any positive definite Hermitian matrix `P`, `sincSqrtMul P θ` coincides with the literal
functional-calculus ratio `sin(√P · θ) * (√P)⁻¹` (Eq. (14) of `arXiv:2410.07909`). -/
theorem sincSqrtMul_eq_sin_mul_inv_sqrt {P : Matrix ι ι ℂ} (hP : P.PosDef) (θ : ℝ) :
    sincSqrtMul P θ =
      cfc (fun x : ℝ => Real.sin (Real.sqrt x * θ)) P * (CFC.sqrt P)⁻¹ := by
  have hmul : sincSqrtMul P θ * CFC.sqrt P =
      cfc (fun x : ℝ => Real.sin (Real.sqrt x * θ)) P := by
    have hsqrt_eq : CFC.sqrt P = cfc Real.sqrt P := by
      rw [CFC.sqrt_eq_real_sqrt P, cfcₙ_eq_cfc]
    rw [sincSqrtMul, hsqrt_eq, hP.1.cfc_eq, hP.1.cfc_eq, hP.1.cfc_eq,
      Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
      ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      have hpos : 0 < hP.1.eigenvalues i := hP.eigenvalues_pos i
      have hsq : Real.sqrt (hP.1.eigenvalues i) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      simp only [sincSqrtReal, hpos.ne', ite_false]
      exact div_mul_cancel₀ _ hsq
    · simp [Matrix.diagonal_apply_ne _ hij]
  calc
    sincSqrtMul P θ = sincSqrtMul P θ * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hP.isUnit_det_sqrt, Matrix.mul_one]
    _ = (sincSqrtMul P θ * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by rw [Matrix.mul_assoc]
    _ = cfc (fun x : ℝ => Real.sin (Real.sqrt x * θ)) P * (CFC.sqrt P)⁻¹ := by rw [hmul]

/-- Value of `cosSqrtMul P 0` is `1`. -/
theorem cosSqrtMul_zero {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    cosSqrtMul P 0 = 1 := by
  rw [cosSqrtMul, hP.cfc_eq]
  simp only [mul_zero, Real.cos_zero, Matrix.IsHermitian.cfc, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one]
  rw [Matrix.diagonal_one, map_one]

/-- Value of `sincSqrtMul P 0` is `0`. -/
theorem sincSqrtMul_zero {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    sincSqrtMul P 0 = 0 := by
  have hzero : sincSqrtReal 0 = fun _ => (0 : ℝ) := by
    funext x
    by_cases hx : x = 0 <;> simp [sincSqrtReal, hx]
  rw [sincSqrtMul, hzero, hP.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_zero]
  rw [Matrix.diagonal_zero, map_zero]

/-- **Exact Block-Matrix Exponential Formula** (Eq. (14) of `arXiv:2410.07909`, Brearley–Laizet
2024): for any complex matrix `Ahat` and any real evolution time `θ`,
`exp(-i θ H) = [[cos(√(Ahatᴴ Ahat) θ), -Ahatᴴ sinc(√(Ahat Ahatᴴ) θ)],
                [Ahat sinc(√(Ahatᴴ Ahat) θ), cos(√(Ahat Ahatᴴ) θ)]]`. -/
theorem exp_advectionHamiltonian_eq_blocks (Ahat : Matrix ι ι ℂ) (θ : ℝ) :
    NormedSpace.exp (((-Complex.I) * (θ : ℂ)) • advectionHamiltonian Ahat) =
      fromBlocksBool
        (cosSqrtMul (Ahatᴴ * Ahat) θ)
        (-Ahatᴴ * sincSqrtMul (Ahat * Ahatᴴ) θ)
        (Ahat * sincSqrtMul (Ahatᴴ * Ahat) θ)
        (cosSqrtMul (Ahat * Ahatᴴ) θ) := by
  let P : Matrix ι ι ℂ := Ahatᴴ * Ahat
  let Q : Matrix ι ι ℂ := Ahat * Ahatᴴ
  have hP : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Ahat
  have hQ : Q.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Ahat
  let B : Matrix (Bool × ι) (Bool × ι) ℂ := fromBlocksBool 0 (-Ahatᴴ) Ahat 0
  let U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ := fun t =>
    fromBlocksBool
      (cosSqrtMul P t)
      (-Ahatᴴ * sincSqrtMul Q t)
      (Ahat * sincSqrtMul P t)
      (cosSqrtMul Q t)
  let e := Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ)
  let projP : ι → Matrix ι ι ℂ := fun k =>
    (hP.1.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single k k 1 *
      (hP.1.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  let projQ : ι → Matrix ι ι ℂ := fun k =>
    (hQ.1.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single k k 1 *
      (hQ.1.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  have hU_split : ∀ t : ℝ,
      e (U t) =
        (∑ k : ι, Real.cos (Real.sqrt (hP.1.eigenvalues k) * t) •
          e (fromBlocksBool (projP k) 0 0 0)) +
        (∑ k : ι, sincSqrtReal t (hQ.1.eigenvalues k) •
          e (fromBlocksBool 0 (-Ahatᴴ * projQ k) 0 0)) +
        (∑ k : ι, sincSqrtReal t (hP.1.eigenvalues k) •
          e (fromBlocksBool 0 0 (Ahat * projP k) 0)) +
        (∑ k : ι, Real.cos (Real.sqrt (hQ.1.eigenvalues k) * t) •
          e (fromBlocksBool 0 0 0 (projQ k))) := by
    intro t
    have hsmul_real : ∀ (r : ℝ) (M : Matrix (Bool × ι) (Bool × ι) ℂ),
        r • e M = e ((r : ℂ) • M) := fun r M => by
      rw [map_smul]
      ext x p
      simp [Complex.real_smul]
    simp_rw [hsmul_real, ← map_sum, ← map_add]
    congr 1
    dsimp only [U]
    rw [cosSqrtMul, cfc_eq_sum_spectralProj hP.1,
      sincSqrtMul, cfc_eq_sum_spectralProj hQ.1,
      sincSqrtMul, cfc_eq_sum_spectralProj hP.1,
      cosSqrtMul, cfc_eq_sum_spectralProj hQ.1]
    ext ⟨a, i⟩ ⟨b, j⟩
    cases a <;> cases b <;>
      simp [fromBlocksBool, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_sum, projP, projQ]
  have hBU_split : ∀ t : ℝ,
      e (B * U t) =
        (∑ k : ι, (-hP.1.eigenvalues k * sincSqrtReal t (hP.1.eigenvalues k)) •
          e (fromBlocksBool (projP k) 0 0 0)) +
        (∑ k : ι, Real.cos (Real.sqrt (hQ.1.eigenvalues k) * t) •
          e (fromBlocksBool 0 (-Ahatᴴ * projQ k) 0 0)) +
        (∑ k : ι, Real.cos (Real.sqrt (hP.1.eigenvalues k) * t) •
          e (fromBlocksBool 0 0 (Ahat * projP k) 0)) +
        (∑ k : ι, (-hQ.1.eigenvalues k * sincSqrtReal t (hQ.1.eigenvalues k)) •
          e (fromBlocksBool 0 0 0 (projQ k))) := by
    intro t
    have hsmul_real : ∀ (r : ℝ) (M : Matrix (Bool × ι) (Bool × ι) ℂ),
        r • e M = e ((r : ℂ) • M) := fun r M => by
      rw [map_smul]
      ext x p
      simp [Complex.real_smul]
    simp_rw [hsmul_real, ← map_sum, ← map_add]
    congr 1
    have hmul_eq : B * U t =
        fromBlocksBool
          (-P * sincSqrtMul P t)
          (-Ahatᴴ * cosSqrtMul Q t)
          (Ahat * cosSqrtMul P t)
          (-Q * sincSqrtMul Q t) := by
      simp only [B, U, fromBlocksBool_mul, zero_mul, zero_add, add_zero, neg_mul]
      congr 1
      · simp [P, Matrix.mul_assoc]
      · simp [Q, Matrix.mul_assoc]
    have hneg_cfc : ∀ (M : Matrix ι ι ℂ) (hM : M.IsHermitian),
        -M * sincSqrtMul M t = cfc (fun x : ℝ => -x * sincSqrtReal t x) M := by
      intro M hM
      rw [sincSqrtMul, hM.cfc_eq, hM.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
      conv_lhs => enter [1, 1]; rw [hM.spectral_theorem]
      rw [neg_mul, ← map_mul, ← map_neg, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Function.comp_apply]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hmul_eq, hneg_cfc P hP.1, hneg_cfc Q hQ.1,
      cfc_eq_sum_spectralProj hP.1,
      cosSqrtMul, cfc_eq_sum_spectralProj hQ.1,
      cosSqrtMul, cfc_eq_sum_spectralProj hP.1,
      cfc_eq_sum_spectralProj hQ.1]
    ext ⟨a, i⟩ ⟨b, j⟩
    cases a <;> cases b <;>
      simp [fromBlocksBool, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_sum, projP, projQ]
  -- Step 1: Differentiate `t ↦ e (U t)` and verify `d/dt (e (U t)) = e B * e (U t)`
  have hU_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => e (U s)) (e B * e (U t)) t := by
    intro t
    have h1 : HasDerivAt
        (fun s : ℝ => ∑ k : ι, Real.cos (Real.sqrt (hP.1.eigenvalues k) * s) •
          e (fromBlocksBool (projP k) 0 0 0))
        (∑ k : ι, (-hP.1.eigenvalues k * sincSqrtReal t (hP.1.eigenvalues k)) •
          e (fromBlocksBool (projP k) 0 0 0)) t :=
      HasDerivAt.fun_sum fun k _ =>
        (hasDerivAt_cos_sqrt_mul (hP.eigenvalues_nonneg k) t).smul_const _
    have h2 : HasDerivAt
        (fun s : ℝ => ∑ k : ι, sincSqrtReal s (hQ.1.eigenvalues k) •
          e (fromBlocksBool 0 (-Ahatᴴ * projQ k) 0 0))
        (∑ k : ι, Real.cos (Real.sqrt (hQ.1.eigenvalues k) * t) •
          e (fromBlocksBool 0 (-Ahatᴴ * projQ k) 0 0)) t :=
      HasDerivAt.fun_sum fun k _ =>
        (hasDerivAt_sincSqrtReal (hQ.eigenvalues_nonneg k) t).smul_const _
    have h3 : HasDerivAt
        (fun s : ℝ => ∑ k : ι, sincSqrtReal s (hP.1.eigenvalues k) •
          e (fromBlocksBool 0 0 (Ahat * projP k) 0))
        (∑ k : ι, Real.cos (Real.sqrt (hP.1.eigenvalues k) * t) •
          e (fromBlocksBool 0 0 (Ahat * projP k) 0)) t :=
      HasDerivAt.fun_sum fun k _ =>
        (hasDerivAt_sincSqrtReal (hP.eigenvalues_nonneg k) t).smul_const _
    have h4 : HasDerivAt
        (fun s : ℝ => ∑ k : ι, Real.cos (Real.sqrt (hQ.1.eigenvalues k) * s) •
          e (fromBlocksBool 0 0 0 (projQ k)))
        (∑ k : ι, (-hQ.1.eigenvalues k * sincSqrtReal t (hQ.1.eigenvalues k)) •
          e (fromBlocksBool 0 0 0 (projQ k))) t :=
      HasDerivAt.fun_sum fun k _ =>
        (hasDerivAt_cos_sqrt_mul (hQ.eigenvalues_nonneg k) t).smul_const _
    have hsum := ((h1.add h2).add h3).add h4
    have hfun : (fun s : ℝ => e (U s)) = fun s : ℝ =>
        (∑ k : ι, Real.cos (Real.sqrt (hP.1.eigenvalues k) * s) •
          e (fromBlocksBool (projP k) 0 0 0)) +
        (∑ k : ι, sincSqrtReal s (hQ.1.eigenvalues k) •
          e (fromBlocksBool 0 (-Ahatᴴ * projQ k) 0 0)) +
        (∑ k : ι, sincSqrtReal s (hP.1.eigenvalues k) •
          e (fromBlocksBool 0 0 (Ahat * projP k) 0)) +
        (∑ k : ι, Real.cos (Real.sqrt (hQ.1.eigenvalues k) * s) •
          e (fromBlocksBool 0 0 0 (projQ k))) := funext hU_split
    rw [hfun, ← map_mul, hBU_split t]
    exact hsum
  -- Step 2: Differentiate `g(t) = exp(t • (-e B)) * e (U t)` and show `g'(t) = 0`
  let g : ℝ → (EuclideanSpace ℂ (Bool × ι) →L[ℂ] EuclideanSpace ℂ (Bool × ι)) :=
    fun t => NormedSpace.exp (t • (-e B)) * e (U t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-e B)))
        (NormedSpace.exp (t • (-e B)) * (-e B)) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-e B) t
    have hprod := hexp.mul (hU_deriv t)
    convert hprod using 1
    simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hg_const : g θ = g 0 :=
    is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt)
      (fun t => (hg_deriv t).deriv) θ 0
  have hU0 : U 0 = 1 := by
    simp only [U, cosSqrtMul_zero hP.1, cosSqrtMul_zero hQ.1,
      sincSqrtMul_zero hP.1, sincSqrtMul_zero hQ.1, mul_zero, fromBlocksBool_one]
  have hg0 : g 0 = 1 := by
    simp [g, hU0, NormedSpace.exp_zero]
  rw [hg0] at hg_const
  -- Step 3: Multiply on the left by `exp(θ • e B)` and pull back along `e`
  have heU : e (U θ) = NormedSpace.exp (θ • e B) := by
    have hcomm : Commute (θ • e B) (θ • (-e B)) := by
      rw [smul_neg]
      exact Commute.neg_right rfl
    have hexp_mul : NormedSpace.exp (θ • e B) * NormedSpace.exp (θ • (-e B)) = 1 := by
      have h1 := Matrix.exp_add_of_commute ((θ : ℂ) • B) (-((θ : ℂ) • B))
        (Commute.neg_right rfl)
      rw [add_neg_cancel, NormedSpace.exp_zero] at h1
      have h2 := congrArg e h1
      rw [map_mul, map_one, Matrix.toEuclideanCLM_exp, Matrix.toEuclideanCLM_exp,
        map_neg, map_smul] at h2
      have hsc : (θ : ℂ) • e B = θ • e B := by
        ext x p
        simp [Complex.real_smul]
      rw [hsc, ← smul_neg] at h2
      exact h2.symm
    calc
      e (U θ) = 1 * e (U θ) := (one_mul _).symm
      _ = (NormedSpace.exp (θ • e B) * NormedSpace.exp (θ • (-e B))) * e (U θ) := by
            rw [hexp_mul]
      _ = NormedSpace.exp (θ • e B) * g θ := by rw [mul_assoc]
      _ = NormedSpace.exp (θ • e B) := by rw [hg_const, mul_one]
  have heExp : e (NormedSpace.exp (((-Complex.I) * (θ : ℂ)) • advectionHamiltonian Ahat)) =
      NormedSpace.exp (θ • e B) := by
    rw [neg_I_mul_advectionHamiltonian, Matrix.toEuclideanCLM_exp]
    congr 1
    have hB_smul : fromBlocksBool 0 (-(θ : ℂ) • Ahatᴴ) ((θ : ℂ) • Ahat) 0 = (θ : ℂ) • B := by
      ext ⟨a, i⟩ ⟨b, j⟩
      cases a <;> cases b <;> simp [B, fromBlocksBool]
    rw [hB_smul, map_smul]
    ext x p
    simp [Complex.real_smul, e]
  exact e.injective (heExp.trans heU.symm)

/-- Corollary of Eq. (14) when `Ahat` is invertible (so `Ahatᴴ Ahat` and `Ahat Ahatᴴ` are
positive definite): the off-diagonal blocks match the literal quotient
`sin(√(Ahatᴴ Ahat) θ) * (√(Ahatᴴ Ahat))⁻¹` of `main.tex:222–229`. -/
theorem exp_advectionHamiltonian_eq_blocks_posDef {Ahat : Matrix ι ι ℂ}
    (hP : (Ahatᴴ * Ahat).PosDef) (hQ : (Ahat * Ahatᴴ).PosDef) (θ : ℝ) :
    NormedSpace.exp (((-Complex.I) * (θ : ℂ)) • advectionHamiltonian Ahat) =
      fromBlocksBool
        (cosSqrtMul (Ahatᴴ * Ahat) θ)
        (-Ahatᴴ * (cfc (fun x : ℝ => Real.sin (Real.sqrt x * θ)) (Ahat * Ahatᴴ) *
          (CFC.sqrt (Ahat * Ahatᴴ))⁻¹))
        (Ahat * (cfc (fun x : ℝ => Real.sin (Real.sqrt x * θ)) (Ahatᴴ * Ahat) *
          (CFC.sqrt (Ahatᴴ * Ahat))⁻¹))
        (cosSqrtMul (Ahat * Ahatᴴ) θ) := by
  rw [exp_advectionHamiltonian_eq_blocks, sincSqrtMul_eq_sin_mul_inv_sqrt hP,
    sincSqrtMul_eq_sin_mul_inv_sqrt hQ]

/-- The unitary operator `(X ⊗ I) · exp(-i θ H)` placing the bottom-left block
`Ahat · sinc(√(Ahatᴴ Ahat) θ)` in the `(|0⟩, |0⟩)` position for direct LCU composition
(Sections II.B–II.C of `arXiv:2410.07909`). -/
noncomputable def advectionBlockUnitary (Ahat : Matrix ι ι ℂ) (θ : ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  (pauliXBool ⊗ₖ (1 : Matrix ι ι ℂ)) *
    NormedSpace.exp (((-Complex.I) * (θ : ℂ)) • advectionHamiltonian Ahat)

/-- `advectionBlockUnitary Ahat θ` is unitary for every matrix `Ahat` and real `θ`. -/
theorem advectionBlockUnitary_mem_unitaryGroup (Ahat : Matrix ι ι ℂ) (θ : ℝ) :
    advectionBlockUnitary Ahat θ ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
  Submonoid.mul_mem _
    (kronecker_mem_unitaryGroup pauliXBool_mem_unitaryGroup (Submonoid.one_mem _))
    (exp_neg_I_advectionHamiltonian_mem_unitaryGroup Ahat θ)

/-- The `(|0⟩, |0⟩)` block of `advectionBlockUnitary Ahat θ` is exactly
`Ahat * sincSqrtMul (Ahatᴴ * Ahat) θ`. -/
theorem advectionBlockUnitary_block_ff (Ahat : Matrix ι ι ℂ) (θ : ℝ) (i j : ι) :
    advectionBlockUnitary Ahat θ (false, i) (false, j) =
      (Ahat * sincSqrtMul (Ahatᴴ * Ahat) θ) i j := by
  rw [advectionBlockUnitary, exp_advectionHamiltonian_eq_blocks,
    pauliXBool_kronecker_one_mul_fromBlocksBool, fromBlocksBool_apply_ff]

/-- `advectionBlockUnitary Ahat θ` is a direct (`α = 1`, `a₀ = false`) unitary block encoding of
`Ahat * sincSqrtMul (Ahatᴴ * Ahat) θ`. -/
theorem isBlockEncoding_advectionBlockUnitary (Ahat : Matrix ι ι ℂ) (θ : ℝ) :
    IsBlockEncoding (advectionBlockUnitary Ahat θ)
      (Ahat * sincSqrtMul (Ahatᴴ * Ahat) θ) 1 false where
  unitary := advectionBlockUnitary_mem_unitaryGroup Ahat θ
  alpha_pos := one_pos
  block_eq i j := by
    rw [advectionBlockUnitary_block_ff]
    simp

end HamiltonianExponential

section ErrorAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operator-norm bound for `cfc f P` on a Hermitian matrix `P`: if `|f (λ_k)| ≤ C` for every
eigenvalue `λ_k` of `P` (with `0 ≤ C`), then `‖toEuclideanCLM (cfc f P)‖ ≤ C`. -/
theorem norm_toEuclideanCLM_cfc_le {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (f : ℝ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ι, |f (hP.eigenvalues k)| ≤ C) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cfc f P)‖ ≤ C := by
  rw [ContinuousLinearMap.opNorm_le_iff hC]
  intro x
  let b := hP.eigenvectorBasis
  have hmul_b : ∀ k : ι,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (cfc f P) (b k) = (f (hP.eigenvalues k) : ℂ) • b k := by
    intro k
    ext i
    rw [Matrix.ofLp_toEuclideanCLM, hP.cfc_eq f, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, PiLp.smul_apply, smul_eq_mul]
    have hvec : ((hP.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ f ∘ hP.eigenvalues) *
        star (hP.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ (b k).ofLp =
        (f (hP.eigenvalues k) : ℂ) • (b k).ofLp := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hP.star_eigenvectorUnitary_mulVec]
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ f ∘ hP.eigenvalues) *ᵥ Pi.single k (1 : ℂ) =
          (f (hP.eigenvalues k) : ℂ) • Pi.single k 1 := by
        ext j
        rw [Matrix.mulVec_diagonal]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      rw [hdiag, Matrix.mulVec_smul, hP.eigenvectorUnitary_mulVec]
    simpa [b] using congr_fun hvec i
  have hrepr : Matrix.toEuclideanCLM (𝕜 := ℂ) (cfc f P) x =
      ∑ k : ι, ((f (hP.eigenvalues k) : ℂ) * inner ℂ (b k) x) • b k := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hmul_b k, smul_smul, mul_comm]
  have hnorm_sum : ∀ (c : ι → ℂ), ‖∑ k : ι, c k • b k‖ ^ 2 = ∑ k : ι, ‖c k‖ ^ 2 := by
    intro c
    have h1 : ‖∑ k : ι, c k • b k‖ = ‖b.repr (∑ k : ι, c k • b k)‖ :=
      (b.repr.norm_map _).symm
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heval : (b.repr (∑ j : ι, c j • b j)).ofLp k = c k := by
      rw [map_sum]
      change (WithLp.linearEquiv 2 ℂ (ι → ℂ) (∑ j : ι, b.repr (c j • b j))) k = c k
      rw [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [map_smul, b.repr_self]
      · intro j _ hjk
        simp [map_smul, b.repr_self, Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [heval]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cfc f P) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hrepr, hnorm_sum, mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hle : |f (hP.eigenvalues k)| ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound k) 2
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg x))

/-- Eigenvalue range of `(1 + K)ᴴ * (1 + K)` when `K` is skew-Hermitian (`Kᴴ = -K`):
every eigenvalue lies in `[1, 1 + ‖toEuclideanCLM K‖²]`. -/
theorem eigenvalues_one_add_skewHermitian_bounds {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) :
    let Ahat := (1 : Matrix ι ι ℂ) + K
    let hP := Matrix.isHermitian_conjTranspose_mul_self Ahat
    ∀ k : ι, 1 ≤ hP.eigenvalues k ∧
      hP.eigenvalues k ≤ 1 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 2 := by
  intro Ahat hP k
  have hgram : Ahatᴴ * Ahat = 1 + Kᴴ * K := by
    simp only [Ahat, conjTranspose_add, conjTranspose_one, hK, add_mul, mul_add, one_mul,
      mul_one, neg_mul]
    abel
  let v := hP.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hP.eigenvectorBasis.orthonormal.1 k
  have heig : (hP.eigenvalues k : ℂ) =
      inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Ahatᴴ * Ahat) v) := by
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (Ahatᴴ * Ahat) v = (hP.eigenvalues k : ℂ) • v := by
      ext i
      rw [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul]
      have := congr_fun (hP.mulVec_eigenvectorBasis k) i
      simpa [v] using this
    rw [hmul, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hval : hP.eigenvalues k = 1 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K v‖ ^ 2 := by
    have h2 : inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Ahatᴴ * Ahat) v) =
        ((1 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hgram, map_add, map_one, add_apply, one_apply_eq_self,
        inner_add_right, inner_self_eq_norm_sq_to_K, hv_norm,
        ← norm_toEuclideanCLM_sq_eq_inner]
      push_cast
      ring
    exact Complex.ofReal_injective (heig.trans h2)
  rw [hval]
  refine ⟨by linarith [sq_nonneg ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K v‖], ?_⟩
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ := by
    simpa [hv_norm] using (Matrix.toEuclideanCLM (𝕜 := ℂ) K).le_opNorm v
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith

/-- `(1 + K)ᴴ * (1 + K)` is strictly positive definite whenever `K` is skew-Hermitian. -/
theorem posDef_one_add_skewHermitian {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) :
    (((1 : Matrix ι ι ℂ) + K)ᴴ * ((1 : Matrix ι ι ℂ) + K)).PosDef := by
  rw [Matrix.IsHermitian.posDef_iff_eigenvalues_pos (Matrix.isHermitian_conjTranspose_mul_self _)]
  intro k
  linarith [(eigenvalues_one_add_skewHermitian_bounds hK k).1]

/-- **Advection Block-Encoding Error Bound at `θ = π / 2`** (Section II.B, `main.tex:231`):
for `Ahat = 1 + K` with skew-Hermitian `K` (`Kᴴ = -K`), the bottom-left block
`A_tilde = Ahat * sinc(√(Ahatᴴ Ahat) π / 2)` of `exp(-i (π / 2) H)` satisfies
`‖A_tilde - Ahat‖ ≤ (1 / 2) ‖K‖² + (π² / 32) ‖K‖⁴`. -/
theorem norm_advectionBlock_sub_le {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) :
    let Ahat := (1 : Matrix ι ι ℂ) + K
    let A_tilde := Ahat * sincSqrtMul (Ahatᴴ * Ahat) (Real.pi / 2)
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A_tilde - Ahat)‖ ≤
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 2 +
        (Real.pi ^ 2 / 32) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 4 := by
  intro Ahat A_tilde
  let P := Ahatᴴ * Ahat
  have hP : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Ahat
  let M : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖
  let C : ℝ := (1 / 2 : ℝ) * M ^ 2 + (Real.pi ^ 2 / 32) * M ^ 4
  have hC : 0 ≤ C := by positivity
  rw [ContinuousLinearMap.opNorm_le_iff hC]
  intro x
  let D : Matrix ι ι ℂ := sincSqrtMul P (Real.pi / 2) - 1
  have hdiff : A_tilde - Ahat = Ahat * D := by
    simp [A_tilde, D, P, mul_sub]
  have hD_cfc : D = cfc (fun t : ℝ => sincSqrtReal (Real.pi / 2) t - 1) P := by
    change sincSqrtMul P (Real.pi / 2) - 1 = _
    rw [sincSqrtMul, hP.cfc_eq, hP.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
    rw [← map_one (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hP.eigenvectorUnitary),
      ← Matrix.diagonal_one, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hD_herm : D.IsHermitian := by
    rw [hD_cfc]
    exact cfc_predicate _ P
  have hgram : (A_tilde - Ahat)ᴴ * (A_tilde - Ahat) =
      cfc (fun t : ℝ => t * (sincSqrtReal (Real.pi / 2) t - 1) ^ 2) P := by
    rw [hdiff, conjTranspose_mul, hD_herm.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Ahatᴴ,
      hD_cfc, hP.cfc_eq, hP.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
    have hPspec : Ahatᴴ * Ahat =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hP.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hP.eigenvalues)) := hP.spectral_theorem
    conv_lhs => enter [2, 1]; rw [hPspec]
    rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      push_cast
      ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hscalar : ∀ k : ι,
      |hP.eigenvalues k * (sincSqrtReal (Real.pi / 2) (hP.eigenvalues k) - 1) ^ 2| ≤ C ^ 2 := by
    intro k
    obtain ⟨hge1, hleM⟩ := eigenvalues_one_add_skewHermitian_bounds hK k
    set t := hP.eigenvalues k
    have ht_pos : 0 < t := by linarith
    set s := Real.sqrt t
    have hs_ge1 : 1 ≤ s := by
      rw [Real.le_sqrt (by norm_num) ht_pos.le]
      linarith
    have hs_pos : 0 < s := by linarith
    set u := s - 1
    have hu_nonneg : 0 ≤ u := by linarith
    have hu_le : u ≤ M ^ 2 / 2 := by
      have hsq_eq : s ^ 2 - 1 = t - 1 := by rw [Real.sq_sqrt ht_pos.le]
      have hfac : u * (s + 1) = t - 1 := by
        calc
          u * (s + 1) = s ^ 2 - 1 := by ring
          _ = t - 1 := hsq_eq
      have hsp1 : 2 ≤ s + 1 := by linarith
      nlinarith
    have hval_eq : t * (sincSqrtReal (Real.pi / 2) t - 1) ^ 2 =
        (s - Real.cos (u * (Real.pi / 2))) ^ 2 := by
      simp only [sincSqrtReal, ht_pos.ne', ite_false]
      have hsin : Real.sin (s * (Real.pi / 2)) = Real.cos (u * (Real.pi / 2)) := by
        have : s * (Real.pi / 2) = u * (Real.pi / 2) + Real.pi / 2 := by ring
        rw [this, Real.sin_add_pi_div_two]
      change t * (Real.sin (s * (Real.pi / 2)) / s - 1) ^ 2 = _
      rw [hsin, show t = s ^ 2 from (Real.sq_sqrt ht_pos.le).symm]
      field_simp [hs_pos.ne']
      ring
    rw [hval_eq, abs_of_nonneg (sq_nonneg _)]
    have hcos_le1 : Real.cos (u * (Real.pi / 2)) ≤ 1 := Real.cos_le_one _
    have hcos_ge : 1 - (u * (Real.pi / 2)) ^ 2 / 2 ≤ Real.cos (u * (Real.pi / 2)) :=
      Real.one_sub_sq_div_two_le_cos
    have hgap_nonneg : 0 ≤ s - Real.cos (u * (Real.pi / 2)) := by linarith
    have hgap_le : s - Real.cos (u * (Real.pi / 2)) ≤ C := by
      have hu2 : u ^ 2 ≤ (M ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hu_nonneg hu_le 2
      have h1 : s - Real.cos (u * (Real.pi / 2)) ≤ u + (Real.pi ^ 2 / 8) * u ^ 2 := by
        have : (u * (Real.pi / 2)) ^ 2 / 2 = (Real.pi ^ 2 / 8) * u ^ 2 := by ring
        linarith
      have h2 : (Real.pi ^ 2 / 8) * u ^ 2 ≤ (Real.pi ^ 2 / 8) * (M ^ 2 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      have h3 : (Real.pi ^ 2 / 8) * (M ^ 2 / 2) ^ 2 = (Real.pi ^ 2 / 32) * M ^ 4 := by ring
      dsimp only [C]
      linarith
    exact pow_le_pow_left₀ hgap_nonneg hgap_le 2
  have hnorm_gram : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((A_tilde - Ahat)ᴴ * (A_tilde - Ahat))‖ ≤
      C ^ 2 := by
    rw [hgram]
    exact norm_toEuclideanCLM_cfc_le hP _ (sq_nonneg C) hscalar
  have hsq_x : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A_tilde - Ahat) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have hre : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A_tilde - Ahat) x‖ ^ 2 =
        Complex.re (inner ℂ x
          (Matrix.toEuclideanCLM (𝕜 := ℂ) ((A_tilde - Ahat)ᴴ * (A_tilde - Ahat)) x)) := by
      rw [← norm_toEuclideanCLM_sq_eq_inner]
      exact (Complex.ofReal_re _).symm
    rw [hre]
    calc
      Complex.re (inner ℂ x
          (Matrix.toEuclideanCLM (𝕜 := ℂ) ((A_tilde - Ahat)ᴴ * (A_tilde - Ahat)) x))
          ≤ ‖inner ℂ x
            (Matrix.toEuclideanCLM (𝕜 := ℂ) ((A_tilde - Ahat)ᴴ * (A_tilde - Ahat)) x)‖ :=
            Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((A_tilde - Ahat)ᴴ * (A_tilde - Ahat)) x‖ :=
            norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((A_tilde - Ahat)ᴴ * (A_tilde - Ahat))‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm x)
              (norm_nonneg x)
      _ ≤ ‖x‖ * (C ^ 2 * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm_gram (norm_nonneg x)) (norm_nonneg x)
      _ = (C * ‖x‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_x (mul_nonneg hC (norm_nonneg x))

/-- **Near-Certain Postselection Bound at `θ = π / 2`** (Section II.B, `main.tex:231`):
for `Ahat = 1 + K` with skew-Hermitian `K` (`Kᴴ = -K`), the unwanted top-left cosine block
`cos(√(Ahatᴴ Ahat) π / 2)` satisfies `‖cos(√(Ahatᴴ Ahat) π / 2)‖ ≤ (π / 4) ‖K‖²`, so
postselection onto `|1⟩` fails with probability at most `(π² / 16) ‖K‖⁴`. -/
theorem norm_cosSqrtMul_pi_div_two_le {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) :
    let Ahat := (1 : Matrix ι ι ℂ) + K
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cosSqrtMul (Ahatᴴ * Ahat) (Real.pi / 2))‖ ≤
      (Real.pi / 4) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 2 := by
  intro Ahat
  let P := Ahatᴴ * Ahat
  have hP : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Ahat
  let M : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖
  refine norm_toEuclideanCLM_cfc_le hP _ (by positivity) fun k => ?_
  obtain ⟨hge1, hleM⟩ := eigenvalues_one_add_skewHermitian_bounds hK k
  set t := hP.eigenvalues k
  have ht_pos : 0 < t := by linarith
  set s := Real.sqrt t
  have hs_ge1 : 1 ≤ s := by
    rw [Real.le_sqrt (by norm_num) ht_pos.le]
    linarith
  set u := s - 1
  have hu_nonneg : 0 ≤ u := by linarith
  have hu_le : u ≤ M ^ 2 / 2 := by
    have hsq_eq : s ^ 2 - 1 = t - 1 := by rw [Real.sq_sqrt ht_pos.le]
    have hfac : u * (s + 1) = t - 1 := by
      calc
        u * (s + 1) = s ^ 2 - 1 := by ring
        _ = t - 1 := hsq_eq
    have hsp1 : 2 ≤ s + 1 := by linarith
    nlinarith
  have hcos : Real.cos (s * (Real.pi / 2)) = -Real.sin (u * (Real.pi / 2)) := by
    have : s * (Real.pi / 2) = u * (Real.pi / 2) + Real.pi / 2 := by ring
    rw [this, Real.cos_add_pi_div_two]
  rw [hcos, abs_neg]
  calc
    |Real.sin (u * (Real.pi / 2))| ≤ |u * (Real.pi / 2)| := Real.abs_sin_le_abs
    _ = u * (Real.pi / 2) := abs_of_nonneg (mul_nonneg hu_nonneg (by positivity))
    _ ≤ (M ^ 2 / 2) * (Real.pi / 2) := mul_le_mul_of_nonneg_right hu_le (by positivity)
    _ = (Real.pi / 4) * M ^ 2 := by ring

end ErrorAnalysis

end Papers.arxiv_2410_07909
