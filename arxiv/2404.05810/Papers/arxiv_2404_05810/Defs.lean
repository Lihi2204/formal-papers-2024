module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Modjtaba Shokrian Zini,
   Juan Miguel Arrazola, Nathan Wiebe, "Ground State Preparation via Dynamical Cooling",
   arXiv:2404.05810, https://arxiv.org/abs/2404.05810. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Ground State Preparation via Dynamical Cooling

This module defines the fundamental operators, circuits, and time parameters introduced in
Sections 2 and 3 and Appendices A and B of Danial Motlagh, Modjtaba Shokrian Zini,
Juan Miguel Arrazola, and Nathan Wiebe, *Ground State Preparation via Dynamical Cooling*
(`arXiv:2404.05810`).

## Main definitions

* `su2Rotation`, `block2x2`, `gqspRotation`, `ctrlU`, `ctrlUAdj` — single-qubit rotation
  `R(θ, φ, λ)` and controlled-unitary blocks used in Theorem 1 (`thm:GQSP`, Eq. (1)).
* `reflection` — the subspace reflection `REF(P) := I - 2 P` (Eq. (2), `def:reflection`).
* `thresholdProjector` — the spectral projector `Π_{< E}(H)` onto eigenstates of a Hermitian matrix
  `H` with eigenvalue strictly below `E` (Eq. (3), `def:proj_threshold`).
* `bitstringNat`, `phaseGate`, `nQubitTensor`, `shiftHamiltonian` — the coherent spectral-shift
  Hamiltonian `SHIFT_n(H)` and phase gates (Eq. (4), `def:Shift_n`, Lemma 4).
* `perturbedHamiltonian`, `interactionGenerator`, `dysonOrderTerm` — the perturbed Hamiltonian
  `H̃ = REF(P) + (√δ / 2) A` and its interaction-picture Dyson series terms `U_k(t, 0)`
  (Appendix A).
* `leakageEvolutionTime`, `effectiveEvolutionTime` — evolution times `π ⌈1 / (π √δ)⌉` (Theorem 5)
  and `1 / √δ` (Theorem 6).
-/

public section

noncomputable section

open Matrix Complex
open scoped Kronecker

namespace Papers.arxiv_2404_05810

/-! ### Generalized Quantum Signal Processing Building Blocks (Eq. (1)) -/

/-- The single-qubit `2 × 2` unitary rotation matrix `R(θ, φ, λ)` from Eq. (1) (`eq:R`):
`[[e^{i(λ+φ)} cos θ, e^{iφ} sin θ], [e^{iλ} sin θ, -cos θ]]`. -/
def su2Rotation (θ φ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => Complex.exp (Complex.I * ((lam + φ : ℝ) : ℂ)) * (Real.cos θ : ℂ)
    | 0, 1 => Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)
    | 1, 0 => Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin θ : ℂ)
    | 1, 1 => -(Real.cos θ : ℂ)

/-- `(0, 0)` entry of `su2Rotation θ φ lam`. -/
@[simp]
theorem su2Rotation_zero_zero (θ φ lam : ℝ) :
    su2Rotation θ φ lam 0 0 = Complex.exp (Complex.I * ((lam + φ : ℝ) : ℂ)) * (Real.cos θ : ℂ) := by
  simp [su2Rotation]

/-- `(0, 1)` entry of `su2Rotation θ φ lam`. -/
@[simp]
theorem su2Rotation_zero_one (θ φ lam : ℝ) :
    su2Rotation θ φ lam 0 1 = Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ) := by
  simp [su2Rotation]

/-- `(1, 0)` entry of `su2Rotation θ φ lam`. -/
@[simp]
theorem su2Rotation_one_zero (θ φ lam : ℝ) :
    su2Rotation θ φ lam 1 0 = Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin θ : ℂ) := by
  simp [su2Rotation]

/-- `(1, 1)` entry of `su2Rotation θ φ lam`. -/
@[simp]
theorem su2Rotation_one_one (θ φ lam : ℝ) :
    su2Rotation θ φ lam 1 1 = -(Real.cos θ : ℂ) := by
  simp [su2Rotation]

/-- The `2 × 2` rotation `R(θ, φ, λ)` is unitary for all real angles `θ, φ, λ`. -/
theorem su2Rotation_mem_unitaryGroup (θ φ lam : ℝ) :
    su2Rotation θ φ lam ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    su2Rotation, Matrix.of_apply, Fin.sum_univ_two, Matrix.one_apply, star_def]
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hexp (r : ℝ) : starRingEnd ℂ (Complex.exp (Complex.I * (r : ℂ))) =
      Complex.exp (-Complex.I * (r : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [mul_comm]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, map_mul, map_neg, Complex.conj_ofReal,
      hexp, ite_true, ite_false, Fin.zero_ne_one, Fin.zero_ne_one.symm]
  · calc
      Complex.exp (-Complex.I * ↑(lam + φ)) * ↑(Real.cos θ) *
          (Complex.exp (Complex.I * ↑(lam + φ)) * ↑(Real.cos θ)) +
        Complex.exp (-Complex.I * ↑lam) * ↑(Real.sin θ) *
          (Complex.exp (Complex.I * ↑lam) * ↑(Real.sin θ))
        = (Complex.exp (-Complex.I * ↑(lam + φ)) * Complex.exp (Complex.I * ↑(lam + φ))) *
            (Real.cos θ : ℂ) ^ 2 +
          (Complex.exp (-Complex.I * ↑lam) * Complex.exp (Complex.I * ↑lam)) *
            (Real.sin θ : ℂ) ^ 2 := by ring
      _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            simp
      _ = 1 := hcs
  · calc
      Complex.exp (-Complex.I * ↑(lam + φ)) * ↑(Real.cos θ) *
          (Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)) +
        Complex.exp (-Complex.I * ↑lam) * ↑(Real.sin θ) * -↑(Real.cos θ)
        = (Complex.exp (-Complex.I * ↑(lam + φ)) * Complex.exp (Complex.I * ↑φ) -
            Complex.exp (-Complex.I * ↑lam)) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by ring
      _ = 0 := by
            rw [← Complex.exp_add]
            have h1 : -Complex.I * ((lam + φ : ℝ) : ℂ) + Complex.I * (φ : ℂ) =
                -Complex.I * (lam : ℂ) := by push_cast; ring
            rw [h1, sub_self, zero_mul, zero_mul]
  · calc
      Complex.exp (-Complex.I * ↑φ) * ↑(Real.sin θ) *
          (Complex.exp (Complex.I * ↑(lam + φ)) * ↑(Real.cos θ)) +
        -↑(Real.cos θ) * (Complex.exp (Complex.I * ↑lam) * ↑(Real.sin θ))
        = (Complex.exp (-Complex.I * ↑φ) * Complex.exp (Complex.I * ↑(lam + φ)) -
            Complex.exp (Complex.I * ↑lam)) * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by ring
      _ = 0 := by
            rw [← Complex.exp_add]
            have h1 : -Complex.I * (φ : ℂ) + Complex.I * ((lam + φ : ℝ) : ℂ) =
                Complex.I * (lam : ℂ) := by push_cast; ring
            rw [h1, sub_self, zero_mul, zero_mul]
  · calc
      Complex.exp (-Complex.I * ↑φ) * ↑(Real.sin θ) *
          (Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)) +
        -↑(Real.cos θ) * -↑(Real.cos θ)
        = (Complex.exp (-Complex.I * ↑φ) * Complex.exp (Complex.I * ↑φ)) *
            (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 := by ring
      _ = (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 := by
            rw [← Complex.exp_add]
            simp
      _ = 1 := by rw [add_comm]; exact hcs

/-- The `2 × 2` block matrix on `Fin 2 × ι` with blocks `A, B, C, D : Matrix ι ι ℂ`. -/
def block2x2 {ι : Type*} (A B C D : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun p q =>
    match p.1, q.1 with
    | 0, 0 => A p.2 q.2
    | 0, 1 => B p.2 q.2
    | 1, 0 => C p.2 q.2
    | 1, 1 => D p.2 q.2

/-- Extract the top-left `(0, 0)` block of a `Fin 2 × ι` matrix. -/
def topLeftBlock {ι : Type*} (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => M (0, i) (0, j)

/-- Top-left block extraction on `block2x2`. -/
@[simp]
theorem topLeftBlock_block2x2 {ι : Type*} (A B C D : Matrix ι ι ℂ) :
    topLeftBlock (block2x2 A B C D) = A := by
  ext i j
  rfl

/-- `block2x2 1 0 0 1 = 1`. -/
@[simp]
theorem block2x2_one {ι : Type*} [DecidableEq ι] :
    block2x2 (1 : Matrix ι ι ℂ) 0 0 1 = (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [block2x2, Matrix.one_apply]

/-- Multiplication of `2 × 2` block matrices. -/
theorem block2x2_mul {ι : Type*} [Fintype ι] (A B C D A' B' C' D' : Matrix ι ι ℂ) :
    block2x2 A B C D * block2x2 A' B' C' D' =
      block2x2 (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, block2x2, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> rfl

/-- Kronecker product `M ⊗ₖ I` written as a `2 × 2` block matrix. -/
theorem kronecker_one_eq_block2x2 {ι : Type*} [DecidableEq ι] (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ⊗ₖ (1 : Matrix ι ι ℂ) =
      block2x2 (M 0 0 • 1) (M 0 1 • 1) (M 1 0 • 1) (M 1 1 • 1) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.kroneckerMap_apply, block2x2, Matrix.smul_apply, Matrix.one_apply]

/-- The ancilla rotation `R(θ, φ, λ) = R_{2×2}(θ, φ, λ) ⊗ I` from Eq. (1). -/
def gqspRotation {ι : Type*} [DecidableEq ι] (θ φ lam : ℝ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  su2Rotation θ φ lam ⊗ₖ (1 : Matrix ι ι ℂ)

/-- Block-matrix expansion of `gqspRotation θ φ lam`. -/
theorem gqspRotation_eq_block2x2 {ι : Type*} [DecidableEq ι] (θ φ lam : ℝ) :
    gqspRotation (ι := ι) θ φ lam =
      block2x2 (su2Rotation θ φ lam 0 0 • 1) (su2Rotation θ φ lam 0 1 • 1)
        (su2Rotation θ φ lam 1 0 • 1) (su2Rotation θ φ lam 1 1 • 1) := by
  simpa [gqspRotation] using kronecker_one_eq_block2x2 (ι := ι) (su2Rotation θ φ lam)

/-- The controlled-`U` block `diag(U, I)` acting on ancilla ⊗ system (Theorem 1). -/
def ctrlU {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  block2x2 U 0 0 1

/-- Block-matrix form of `ctrlU`. -/
theorem ctrlU_eq_block2x2 {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    ctrlU U = block2x2 U 0 0 1 := by
  simp [ctrlU]

/-- The controlled-`U†` block `diag(I, U†)` acting on ancilla ⊗ system (Theorem 1). -/
def ctrlUAdj {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  block2x2 1 0 0 Uᴴ

/-- Block-matrix form of `ctrlUAdj`. -/
theorem ctrlUAdj_eq_block2x2 {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    ctrlUAdj U = block2x2 1 0 0 Uᴴ := by
  simp [ctrlUAdj]

/-! ### Reflections, Threshold Projectors, and Spectral Shifts (Eqs. (2)–(4)) -/

/-- The reflection about the subspace of a projector `P`: `REF(P) := I - 2 P` (Eq. (2)). -/
def reflection {B : Type*} [Ring B] (P : B) : B :=
  1 - (2 : B) * P

/-- Expansion `REF(P) = 1 - 2 * P`. -/
theorem reflection_eq_one_sub {B : Type*} [Ring B] (P : B) :
    reflection P = 1 - (2 : B) * P := by
  simp [reflection]

/-- `REF(P)` is self-adjoint when `P` is a star projection. -/
theorem isSelfAdjoint_reflection {B : Type*} [Ring B] [StarRing B] {P : B}
    (hP : IsStarProjection P) : IsSelfAdjoint (reflection P) := by
  rw [IsSelfAdjoint, reflection, star_sub, star_one, star_mul, hP.isSelfAdjoint.star_eq]
  simp only [star_ofNat]
  rw [show P * 2 = 2 * P by
    rw [show (2 : B) = 1 + 1 by norm_num, mul_add, add_mul, mul_one, one_mul]]

/-- `REF(P)² = 1` for any star projection `P`. -/
theorem reflection_sq {B : Type*} [Ring B] [StarRing B] {P : B}
    (hP : IsStarProjection P) : reflection P * reflection P = 1 := by
  have hid : P * P = P := hP.isIdempotentElem
  simp only [reflection]
  calc
    (1 - (2 : B) * P) * (1 - (2 : B) * P)
      = 1 - (2 : B) * P - (2 : B) * P + (4 : B) * (P * P) := by noncomm_ring
    _ = 1 - (2 : B) * P - (2 : B) * P + (4 : B) * P := by rw [hid]
    _ = 1 := by noncomm_ring

/-- `REF(P) * P = -P` (eigenvalue `-1` on the `P` subspace). -/
theorem reflection_mul_proj {B : Type*} [Ring B] [StarRing B] {P : B}
    (hP : IsStarProjection P) : reflection P * P = -P := by
  have hid : P * P = P := hP.isIdempotentElem
  calc
    reflection P * P = P - (2 : B) * (P * P) := by simp only [reflection]; noncomm_ring
    _ = P - (2 : B) * P := by rw [hid]
    _ = -P := by noncomm_ring

/-- `P * REF(P) = -P`. -/
theorem proj_mul_reflection {B : Type*} [Ring B] [StarRing B] {P : B}
    (hP : IsStarProjection P) : P * reflection P = -P := by
  have hid : P * P = P := hP.isIdempotentElem
  calc
    P * reflection P = P - (2 : B) * (P * P) := by simp only [reflection]; noncomm_ring
    _ = P - (2 : B) * P := by rw [hid]
    _ = -P := by noncomm_ring

/-- `REF(P) * (1 - P) = 1 - P` (eigenvalue `+1` on the `1 - P` subspace). -/
theorem reflection_mul_one_sub {B : Type*} [Ring B] [StarRing B] {P : B}
    (hP : IsStarProjection P) : reflection P * (1 - P) = 1 - P := by
  have hid : P * P = P := hP.isIdempotentElem
  calc
    reflection P * (1 - P) = 1 - (3 : B) * P + (2 : B) * (P * P) := by
      simp only [reflection]; noncomm_ring
    _ = 1 - (3 : B) * P + (2 : B) * P := by rw [hid]
    _ = 1 - P := by noncomm_ring

/-- `(1 - P) * REF(P) = 1 - P`. -/
theorem one_sub_mul_reflection {B : Type*} [Ring B] [StarRing B] {P : B}
    (hP : IsStarProjection P) : (1 - P) * reflection P = 1 - P := by
  have hid : P * P = P := hP.isIdempotentElem
  calc
    (1 - P) * reflection P = 1 - (3 : B) * P + (2 : B) * (P * P) := by
      simp only [reflection]; noncomm_ring
    _ = 1 - (3 : B) * P + (2 : B) * P := by rw [hid]
    _ = 1 - P := by noncomm_ring

/-- Exact closed form of `exp(z • REF(P))` for any star projection `P` in a C⋆-algebra:
`exp(z • REF(P)) = exp(z) • (1 - P) + exp(-z) • P`. -/
theorem exp_smul_reflection {B : Type*} [CStarAlgebra B] {P : B}
    (hP : IsStarProjection P) (z : ℂ) :
    NormedSpace.exp (z • reflection P) =
      Complex.exp z • (1 - P) + Complex.exp (-z) • P := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have h1 : Commute (z • (1 - P)) ((-z) • P) := by
    rw [Commute, SemiconjBy]
    simp only [smul_mul_assoc, mul_smul_comm, hP.one_sub_mul_self, hP.mul_one_sub_self, smul_zero]
  have hdecomp : z • reflection P = z • (1 - P) + (-z) • P := by
    simp only [reflection, smul_sub, neg_smul]
    rw [show (2 : B) * P = (2 : ℂ) • P by
      rw [two_smul, show (2 : B) = 1 + 1 by norm_num, add_mul, one_mul]]
    rw [smul_smul]
    have h2 : z * 2 = z + z := by ring
    rw [h2, add_smul]
    abel
  rw [hdecomp, NormedSpace.exp_add_of_commute h1]
  have hexp_proj : ∀ (q : B) (hq : IsStarProjection q) (w : ℂ),
      NormedSpace.exp (w • q) = (1 - q) + Complex.exp w • q := by
    intro q hq w
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    have hpow : ∀ n : ℕ, (w • q) ^ (n + 1) = w ^ (n + 1) • q := by
      intro n
      rw [smul_pow, hq.pow_succ_eq]
    have hsum_C : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ * w ^ n) := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) fun n => ?_
      simp [norm_inv, norm_pow, div_eq_inv_mul]
    have hsum_B : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (w • q) ^ n) := by
      refine Summable.of_norm_bounded
        ((Real.summable_pow_div_factorial ‖w • q‖).mul_left (max 1 ‖(1 : B)‖)) fun n => ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      cases n with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, div_one, mul_one]
        exact le_max_right 1 ‖(1 : B)‖
      | succ n =>
        have hnp : ‖(w • q) ^ (n + 1)‖ ≤ ‖w • q‖ ^ (n + 1) :=
          norm_pow_le' (w • q) (Nat.succ_pos n)
        have hpos : (0 : ℝ) ≤ ((n + 1).factorial : ℝ)⁻¹ := by positivity
        calc
          ((n + 1).factorial : ℝ)⁻¹ * ‖(w • q) ^ (n + 1)‖
            ≤ ((n + 1).factorial : ℝ)⁻¹ * ‖w • q‖ ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hnp hpos
          _ = 1 * (‖w • q‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring
          _ ≤ max 1 ‖(1 : B)‖ * (‖w • q‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
              gcongr; exact le_max_left 1 _
    have hsum_q : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * w ^ n) • q) :=
      hsum_C.smul_const q
    have htsum_C : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * w ^ n) = Complex.exp w := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      simp [smul_eq_mul]
    have hsplit : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (w • q) ^ n) =
        1 + ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (w • q) ^ (n + 1) := by
      rw [hsum_B.tsum_eq_zero_add]
      simp
    have hsmul_tsum : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * w ^ n) • q =
        ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * w ^ n) • q :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) q).map_tsum hsum_C
    have hsplit_q : Complex.exp w • q =
        q + ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ * w ^ (n + 1)) • q := by
      rw [← htsum_C, hsmul_tsum, hsum_q.tsum_eq_zero_add]
      simp
    have htail : (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (w • q) ^ (n + 1)) =
        ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹ * w ^ (n + 1)) • q := by
      congr 1; ext n; rw [hpow, smul_smul]
    rw [hsplit, htail, hsplit_q]
    abel
  rw [hexp_proj (1 - P) hP.one_sub z, hexp_proj P hP (-z)]
  have h1p : (1 - (1 - P)) = P := sub_sub_cancel 1 P
  have hidP : P * P = P := hP.isIdempotentElem
  have hid1P : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  rw [h1p]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hP.mul_one_sub_self,
    hP.one_sub_mul_self, hidP, hid1P, smul_zero, zero_add, add_zero]

/-- `(1 - P) * exp(z • REF(P)) = exp(z) • (1 - P)`. -/
theorem one_sub_mul_exp_smul_reflection {B : Type*} [CStarAlgebra B] {P : B}
    (hP : IsStarProjection P) (z : ℂ) :
    (1 - P) * NormedSpace.exp (z • reflection P) = Complex.exp z • (1 - P) := by
  rw [exp_smul_reflection hP, mul_add, mul_smul_comm, mul_smul_comm,
    hP.one_sub.isIdempotentElem, hP.one_sub_mul_self, smul_zero, add_zero]

/-- `P * exp(z • REF(P)) = exp(-z) • P`. -/
theorem proj_mul_exp_smul_reflection {B : Type*} [CStarAlgebra B] {P : B}
    (hP : IsStarProjection P) (z : ℂ) :
    P * NormedSpace.exp (z • reflection P) = Complex.exp (-z) • P := by
  rw [exp_smul_reflection hP, mul_add, mul_smul_comm, mul_smul_comm,
    hP.mul_one_sub_self, hP.isIdempotentElem, smul_zero, zero_add]

/-- `exp(z • REF(P)) * (1 - P) = exp(z) • (1 - P)`. -/
theorem exp_smul_reflection_mul_one_sub {B : Type*} [CStarAlgebra B] {P : B}
    (hP : IsStarProjection P) (z : ℂ) :
    NormedSpace.exp (z • reflection P) * (1 - P) = Complex.exp z • (1 - P) := by
  rw [exp_smul_reflection hP, add_mul, smul_mul_assoc, smul_mul_assoc,
    hP.one_sub.isIdempotentElem, hP.mul_one_sub_self, smul_zero, add_zero]

/-- `exp(z • REF(P)) * P = exp(-z) • P`. -/
theorem exp_smul_reflection_mul_proj {B : Type*} [CStarAlgebra B] {P : B}
    (hP : IsStarProjection P) (z : ℂ) :
    NormedSpace.exp (z • reflection P) * P = Complex.exp (-z) • P := by
  rw [exp_smul_reflection hP, add_mul, smul_mul_assoc, smul_mul_assoc,
    hP.one_sub_mul_self, hP.isIdempotentElem, smul_zero, zero_add]

/-- `exp(i t • REF(P))` has norm at most `1` for any real `t`. -/
theorem norm_exp_I_mul_reflection_le_one {B : Type*} [CStarAlgebra B] {P : B}
    (hP : IsStarProjection P) (t : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P)‖ ≤ 1 := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have hu : NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) *
      star (NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P)) = 1 := by
    rw [NormedSpace.star_exp, star_smul, (isSelfAdjoint_reflection hP).star_eq, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      show (-Complex.I * (t : ℂ)) • reflection P = -((Complex.I * (t : ℂ)) • reflection P) by
        rw [← neg_smul]; congr 1; ring]
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  have hsq : ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P)‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_self_mul_star, hu]
    exact IsStarProjection.norm_le (1 : B) (IsStarProjection.one B)
  nlinarith [norm_nonneg (NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P))]

/-- Spectral threshold projector `Π_{< E}(H) = ∑_{λ_j < E} |λ_j⟩⟨λ_j|` from Eq. (3)
(`def:proj_threshold`). -/
def thresholdProjector {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (E : ℝ) : Matrix ι ι ℂ :=
  hH.cfc (fun lam => if lam < E then (1 : ℝ) else 0)

/-- Functional-calculus representation of `thresholdProjector`. -/
theorem thresholdProjector_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (E : ℝ) :
    thresholdProjector hH E = hH.cfc (fun lam => if lam < E then (1 : ℝ) else 0) := by
  simp [thresholdProjector]

/-- The non-negative integer encoded in little-endian binary by an `n`-qubit computational basis
bitstring `b : Fin n → Fin 2`: `j(b) = ∑_{m=0}^{n-1} b_m 2^m`. -/
def bitstringNat {n : ℕ} (b : Fin n → Fin 2) : ℕ :=
  ∑ m : Fin n, (b m).val * 2 ^ (m : ℕ)

/-- Sum formula for `bitstringNat`. -/
theorem bitstringNat_eq_sum {n : ℕ} (b : Fin n → Fin 2) :
    bitstringNat b = ∑ m : Fin n, (b m).val * 2 ^ (m : ℕ) := by
  simp [bitstringNat]

/-- Single-qubit phase gate `Phase(θ) = diag(1, e^{-iθ})` from Lemma 4 (`lem:Shift_exponential`). -/
def phaseGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.exp (-Complex.I * (θ : ℂ))

/-- `(0, 0)` entry of `phaseGate θ`. -/
@[simp]
theorem phaseGate_zero_zero (θ : ℝ) : phaseGate θ 0 0 = 1 := by
  simp [phaseGate]

/-- `(0, 1)` entry of `phaseGate θ`. -/
@[simp]
theorem phaseGate_zero_one (θ : ℝ) : phaseGate θ 0 1 = 0 := by
  simp [phaseGate]

/-- `(1, 0)` entry of `phaseGate θ`. -/
@[simp]
theorem phaseGate_one_zero (θ : ℝ) : phaseGate θ 1 0 = 0 := by
  simp [phaseGate]

/-- `(1, 1)` entry of `phaseGate θ`. -/
@[simp]
theorem phaseGate_one_one (θ : ℝ) : phaseGate θ 1 1 = Complex.exp (-Complex.I * (θ : ℂ)) := by
  simp [phaseGate]

/-- Tensor product `⨂_{m=0}^{n-1} G_m` of `n` single-qubit operators in the `n`-qubit
computational basis `Fin n → Fin 2`. -/
def nQubitTensor {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ m : Fin n, G m (a m) (b m)

/-- Entrywise product formula for `nQubitTensor`. -/
theorem nQubitTensor_entry {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin n → Fin 2) :
    nQubitTensor G a b = ∏ m : Fin n, G m (a m) (b m) := by
  simp [nQubitTensor]

/-- Coherent spectral shift operator `SHIFT_n(H) = ∑_j |j⟩⟨j| ⊗ (H - (j · 2π / 2^n) I)` from
Eq. (4) (`def:Shift_n`). -/
def shiftHamiltonian {ι : Type*} [DecidableEq ι] (n : ℕ) (H : Matrix ι ι ℂ) :
    Matrix ((Fin n → Fin 2) × ι) ((Fin n → Fin 2) × ι) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      (H - (((bitstringNat p.1 : ℝ) * (2 * Real.pi) / (2 ^ n : ℝ) : ℝ) : ℂ) •
        (1 : Matrix ι ι ℂ)) p.2 q.2
    else 0

/-- Entrywise formula for `shiftHamiltonian`. -/
theorem shiftHamiltonian_entry {ι : Type*} [DecidableEq ι] (n : ℕ) (H : Matrix ι ι ℂ)
    (p q : (Fin n → Fin 2) × ι) :
    shiftHamiltonian n H p q =
      if p.1 = q.1 then
        (H - (((bitstringNat p.1 : ℝ) * (2 * Real.pi) / (2 ^ n : ℝ) : ℝ) : ℂ) •
          (1 : Matrix ι ι ℂ)) p.2 q.2
      else 0 := by
  simp [shiftHamiltonian]

/-! ### Perturbed Hamiltonian and Interaction-Picture Dyson Series (Appendices A–B) -/

/-- The perturbed Hamiltonian `H̃ = REF(P) + (√δ / 2) A` from Theorems 5 and 6. -/
def perturbedHamiltonian {B : Type*} [Ring B] [Algebra ℂ B] (P A : B) (δ : ℝ) : B :=
  reflection P + ((Real.sqrt δ / 2 : ℝ) : ℂ) • A

/-- Formula for `perturbedHamiltonian`. -/
theorem perturbedHamiltonian_eq {B : Type*} [Ring B] [Algebra ℂ B] (P A : B) (δ : ℝ) :
    perturbedHamiltonian P A δ = reflection P + ((Real.sqrt δ / 2 : ℝ) : ℂ) • A := by
  simp [perturbedHamiltonian]

/-- The interaction-picture generator `-i (√δ / 2) e^{i H_0 t} A e^{-i H_0 t}` with
`H_0 = REF(P)` from Eq. (20) (`appendix:first`). -/
def interactionGenerator {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (t : ℝ) : B :=
  (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) •
    (NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) * A *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P))

/-- Formula for `interactionGenerator`. -/
theorem interactionGenerator_eq {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (t : ℝ) :
    interactionGenerator P A δ t =
      (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) * A *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)) := by
  simp [interactionGenerator]

/-- The `k`-th order term `U_k(t, 0)` of the interaction-picture Dyson series (Eq. (22)):
`U_0(t, 0) = 1` and `U_{k+1}(t, 0) = ∫_0^t interactionGenerator P A δ s * U_k(s, 0) ds`. -/
def dysonOrderTerm {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) : ℕ → ℝ → B
  | 0 => fun _ => 1
  | k + 1 => fun t =>
      ∫ s in (0 : ℝ)..t, interactionGenerator P A δ s * dysonOrderTerm P A δ k s

/-- `U_0(t, 0) = 1`. -/
@[simp]
theorem dysonOrderTerm_zero {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (t : ℝ) :
    dysonOrderTerm P A δ 0 t = 1 := by
  simp [dysonOrderTerm]

/-- Recursion for `U_{k+1}(t, 0)`. -/
theorem dysonOrderTerm_succ {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ) (t : ℝ) :
    dysonOrderTerm P A δ (k + 1) t =
      ∫ s in (0 : ℝ)..t, interactionGenerator P A δ s * dysonOrderTerm P A δ k s := by
  simp [dysonOrderTerm]

/-- `U_{k+1}(0, 0) = 0`. -/
@[simp]
theorem dysonOrderTerm_succ_zero {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ) :
    dysonOrderTerm P A δ (k + 1) 0 = 0 := by
  rw [dysonOrderTerm_succ, intervalIntegral.integral_same]

/-- Evolution time `t = π ⌈1 / (π √δ)⌉` from Theorem 5 (`thm:hamLeak`). -/
def leakageEvolutionTime (δ : ℝ) : ℝ :=
  Real.pi * (Nat.ceil (1 / (Real.pi * Real.sqrt δ)) : ℝ)

/-- Formula for `leakageEvolutionTime`. -/
theorem leakageEvolutionTime_eq (δ : ℝ) :
    leakageEvolutionTime δ = Real.pi * (Nat.ceil (1 / (Real.pi * Real.sqrt δ)) : ℝ) := by
  simp [leakageEvolutionTime]

/-- Evolution time `t = 1 / √δ` from Theorem 6 (`thm:how_it_be`). -/
def effectiveEvolutionTime (δ : ℝ) : ℝ :=
  1 / Real.sqrt δ

/-- Formula for `effectiveEvolutionTime`. -/
theorem effectiveEvolutionTime_eq (δ : ℝ) :
    effectiveEvolutionTime δ = 1 / Real.sqrt δ := by
  simp [effectiveEvolutionTime]

end Papers.arxiv_2404_05810

end
