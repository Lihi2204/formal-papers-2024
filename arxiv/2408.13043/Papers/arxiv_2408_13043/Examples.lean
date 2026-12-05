module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Christian Offen, Sofya
   Maslovskaya, Sina Ober-Blöbaum, Pranav Singh, "Commutator-free Cayley methods",
   arXiv:2408.13043, https://arxiv.org/abs/2408.13043, DOI:
   https://doi.org/10.1016/j.cam.2025.117184. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2408_13043.CayleyTransform
public import Papers.arxiv_2408_13043.Defs

/-!
# Quantum Dynamical Examples (`arXiv:2408.13043`, Section 4)

This module formalizes the mathematical claims and properties of Section 4 of B. Wembe, C. Offen,
S. Maslovskaya, S. Ober-Blöbaum, and P. Singh, *"Commutator-free Cayley methods"*
(`arXiv:2408.13043`):

1. **Driven two-level quantum system** (Section 4.1, Eq. (25), `main_arxiv.tex:766–840`):
   - Hermiticity of the spin-$1/2$ magnetic-field Hamiltonian `spinHalfMagneticHamiltonian` and
     skew-Hermiticity of its Schrödinger generator `-I • spinHalfMagneticHamiltonian`.
   - Exact reduction of `spinHalfMagneticHamiltonian` under the periodic magnetic field
     $\vec{B}(t) = (2V \cos(2\omega t), 2V \sin(2\omega t), 2\Delta)$ to
     `drivenTwoLevelHamiltonian`, relation to the display formula `drivenTwoLevelPaperHamiltonian`
     (`main_arxiv.tex:780`), and an explicit derivative counterexample at $t = 0$ on the paper's
     benchmark parameters ($\Delta = 1/2, V = 1/2, \omega = 1$) showing that the factor of $1/2$ in
     `spinHalfMagneticHamiltonian` cancels the factor of $2$ in $\vec{B}(t)$.
   - Exact analytical solution `drivenTwoLevelSol` of the initial value problem
     $\dot{Y}(t) = A(t) Y(t)$, $Y(0) = I$: initial condition, unitarity in
     `Matrix.unitaryGroup (Fin 2) ℂ` and `quadraticLieGroup 1`, unit determinant, exact matrix ODE
     satisfaction, the Floquet stroboscopic power law
     $Y(\pi m / \omega) = Y(\pi / \omega)^m$ for all $m \in \mathbb{N}$, and the Breit–Wigner
     spin-flip transition probability formula
     $P(t) = |Y_{21}(t)|^2 = (V / \Lambda)^2 \sin^2(\Lambda t)$.
2. **Discretized linear time-dependent Schrödinger equation** (Section 4.2, Eq. (26),
   `main_arxiv.tex:843–914`):
   - The double-well potential `quarticDoubleWellPotential`, sinusoidal laser control profile
     `laserControlProfile`, total driven potential `drivenSchrodingerPotential`, and initial
     Gaussian wave-packet `gaussianWavePacket`.
   - Spatial discretization generator `schrodingerGenerator` and multi-step trajectories
     `cmtTrajectory` and `cfctTrajectory`.
   - Unconditional spectral admissibility (via Remark 1, without any step-size restriction on
     $\delta t$), unconditional preservation of unitarity (`Matrix.unitaryGroup n ℂ`), and exact
     discrete $L^2$-norm / inner-product conservation `star φ_k ⬝ᵥ φ_k = star φ₀ ⬝ᵥ φ₀` at every
     time step $k \in \mathbb{N}$ for both the CMT and CFCT schemes.
-/

public section

namespace Papers.arxiv_2408_13043

open Matrix
open scoped Matrix ComplexOrder Matrix.Norms.Operator

/-! ### Section 4.1: Spin-$1/2$ Magnetic-Field Hamiltonian and Driven Two-Level System -/

/-- Any Hermitian matrix $H$ multiplied by $-i$ belongs to the unitary Lie algebra
$\mathfrak{u}_n(\mathbb{C}) = \mathfrak{g}(I)$ (`main_arxiv.tex:790, 875`). -/
theorem isQuadraticLieAlgebraElem_neg_I_smul_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    IsQuadraticLieAlgebraElem 1 (-Complex.I • H) := by
  rw [isQuadraticLieAlgebraElem_one_iff, conjTranspose_smul, hH.eq]
  ext i j
  simp

/-- The spin-$1/2$ magnetic-field Hamiltonian `spinHalfMagneticHamiltonian Bx By Bz t` is
Hermitian for all real magnetic field components $B_x, B_y, B_z$ (`main_arxiv.tex:771–774`). -/
theorem isHermitian_spinHalfMagneticHamiltonian (Bx By Bz : ℝ → ℝ) (t : ℝ) :
    (spinHalfMagneticHamiltonian Bx By Bz t).IsHermitian := by
  rw [Matrix.IsHermitian, spinHalfMagneticHamiltonian_def, conjTranspose_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm, sub_eq_add_neg]

/-- The Schrödinger generator $-i H(t)$ of the spin-$1/2$ magnetic-field Hamiltonian belongs to the
unitary Lie algebra `quadraticLieAlgebra 1` (`main_arxiv.tex:771–774, 790`). -/
theorem isQuadraticLieAlgebraElem_neg_I_smul_spinHalfMagneticHamiltonian
    (Bx By Bz : ℝ → ℝ) (t : ℝ) :
    -Complex.I • spinHalfMagneticHamiltonian Bx By Bz t ∈ quadraticLieAlgebra 1 := by
  rw [mem_quadraticLieAlgebra_iff]
  exact isQuadraticLieAlgebraElem_neg_I_smul_of_isHermitian
    (isHermitian_spinHalfMagneticHamiltonian Bx By Bz t)

/-- Substituting the periodic magnetic field
$\vec{B}(t) = (2V \cos(2\omega t), 2V \sin(2\omega t), 2\Delta)$ into `spinHalfMagneticHamiltonian`
yields `drivenTwoLevelHamiltonian Δ V ω t` (`main_arxiv.tex:771–784`). -/
theorem spinHalfMagneticHamiltonian_periodic_eq_drivenTwoLevelHamiltonian (Δ V ω t : ℝ) :
    spinHalfMagneticHamiltonian
      (fun s => 2 * V * Real.cos (2 * ω * s))
      (fun s => 2 * V * Real.sin (2 * ω * s))
      (fun _ => 2 * Δ) t =
    drivenTwoLevelHamiltonian Δ V ω t := by
  rw [spinHalfMagneticHamiltonian_def, drivenTwoLevelHamiltonian_def]
  have hexp_pos :
      Complex.exp (2 * Complex.I * (ω : ℂ) * (t : ℂ)) =
        (Real.cos (2 * ω * t) : ℂ) + Complex.I * (Real.sin (2 * ω * t) : ℂ) := by
    have harg : 2 * Complex.I * (ω : ℂ) * (t : ℂ) = ((2 * ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm _ Complex.I]
  have hexp_neg :
      Complex.exp (-2 * Complex.I * (ω : ℂ) * (t : ℂ)) =
        (Real.cos (2 * ω * t) : ℂ) - Complex.I * (Real.sin (2 * ω * t) : ℂ) := by
    have harg : -2 * Complex.I * (ω : ℂ) * (t : ℂ) = ((-(2 * ω * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hexp_pos, hexp_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The display formula `drivenTwoLevelPaperHamiltonian` on `main_arxiv.tex:780` equals
$\frac{1}{2}$ times `drivenTwoLevelHamiltonian`. -/
theorem drivenTwoLevelPaperHamiltonian_eq_half_smul (Δ V ω t : ℝ) :
    drivenTwoLevelPaperHamiltonian Δ V ω t =
      (2⁻¹ : ℂ) • drivenTwoLevelHamiltonian Δ V ω t := by
  rw [drivenTwoLevelPaperHamiltonian_def]

/-- The driven two-level Hamiltonian `drivenTwoLevelHamiltonian Δ V ω t` is Hermitian. -/
theorem isHermitian_drivenTwoLevelHamiltonian (Δ V ω t : ℝ) :
    (drivenTwoLevelHamiltonian Δ V ω t).IsHermitian := by
  rw [← spinHalfMagneticHamiltonian_periodic_eq_drivenTwoLevelHamiltonian]
  exact isHermitian_spinHalfMagneticHamiltonian _ _ _ t

/-- The driven two-level generator `drivenTwoLevelGenerator Δ V ω t` belongs to the unitary Lie
algebra $\mathfrak{u}_2(\mathbb{C}) = \mathfrak{g}(I)$ (`main_arxiv.tex:790`). -/
theorem isQuadraticLieAlgebraElem_drivenTwoLevelGenerator (Δ V ω t : ℝ) :
    IsQuadraticLieAlgebraElem 1 (drivenTwoLevelGenerator Δ V ω t) := by
  rw [drivenTwoLevelGenerator_def]
  exact isQuadraticLieAlgebraElem_neg_I_smul_of_isHermitian
    (isHermitian_drivenTwoLevelHamiltonian Δ V ω t)

/-- At $t = 0$, the exact Floquet solution satisfies the initial condition $Y(0) = I$
(Eq. (25), `main_arxiv.tex:790, 796–801`). -/
@[simp, grind =]
theorem drivenTwoLevelSol_zero (Δ V ω : ℝ) :
    drivenTwoLevelSol Δ V ω 0 = 1 := by
  rw [drivenTwoLevelSol_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! #### Rotating-Frame Factorization of `drivenTwoLevelSol` -/

/-- Rotating-frame diagonal unitary factor
$D(\omega, t) = \mathrm{diag}(e^{-i\omega t}, e^{i\omega t})$. -/
private noncomputable def rotatingFrameDiag (ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)), 0;
     0, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))]

/-- Time-independent rotating-frame Hermitian matrix
$K = \begin{pmatrix} \Delta - \omega & V \\ V & -(\Delta - \omega) \end{pmatrix}$. -/
private noncomputable def rotatingFrameMatrix (Δ V ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Δ - ω : ℝ) : ℂ), (V : ℂ);
     (V : ℂ), -((Δ - ω : ℝ) : ℂ)]

/-- Rotating-frame propagator
$U_{\mathrm{rot}}(t) = \cos(\Lambda t) I - i \frac{\sin(\Lambda t)}{\Lambda} K$. -/
private noncomputable def rotatingFrameProp (Δ V ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Λ := drivenTwoLevelRabiFreq Δ V ω
  (Real.cos (Λ * t) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (Λ * t) / Λ : ℝ) : ℂ)) • rotatingFrameMatrix Δ V ω

private theorem drivenTwoLevelSol_eq_mul_rotatingFrame (Δ V ω t : ℝ) :
    drivenTwoLevelSol Δ V ω t = rotatingFrameDiag ω t * rotatingFrameProp Δ V ω t := by
  rw [drivenTwoLevelSol_def]
  dsimp only [rotatingFrameDiag, rotatingFrameProp, rotatingFrameMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem drivenTwoLevelRabiFreq_sq (Δ V ω : ℝ) :
    (drivenTwoLevelRabiFreq Δ V ω) ^ 2 = (Δ - ω) ^ 2 + V ^ 2 := by
  rw [drivenTwoLevelRabiFreq_def, Real.sq_sqrt (by positivity)]

private theorem rotatingFrameMatrix_mul_self (Δ V ω : ℝ) :
    rotatingFrameMatrix Δ V ω * rotatingFrameMatrix Δ V ω =
      (((drivenTwoLevelRabiFreq Δ V ω) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [drivenTwoLevelRabiFreq_sq]
  dsimp only [rotatingFrameMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem rotatingFrameDiag_zero (ω : ℝ) : rotatingFrameDiag ω 0 = 1 := by
  dsimp only [rotatingFrameDiag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem rotatingFrameDiag_add (ω t₁ t₂ : ℝ) :
    rotatingFrameDiag ω (t₁ + t₂) = rotatingFrameDiag ω t₁ * rotatingFrameDiag ω t₂ := by
  dsimp only [rotatingFrameDiag]
  have h1 : Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ + t₂ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (t₁ : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (t₂ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * (ω : ℂ) * ((t₁ + t₂ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (t₁ : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem rotatingFrameDiag_eq_add_smul (ω t : ℝ) :
    rotatingFrameDiag ω t =
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • !![(1 : ℂ), 0; 0, 0] +
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • !![0, 0; 0, (1 : ℂ)] := by
  dsimp only [rotatingFrameDiag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem rotatingFrameDiag_conjTranspose (ω t : ℝ) :
    (rotatingFrameDiag ω t)ᴴ = rotatingFrameDiag ω (-t) := by
  have h1 : star (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * (ω : ℂ) * ((-t : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp
  have h2 : star (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * (ω : ℂ) * ((-t : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp
  have hE1 : (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![(1 : ℂ), 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hE2 : (!![0, 0; 0, (1 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 0; 0, (1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [rotatingFrameDiag_eq_add_smul ω t, rotatingFrameDiag_eq_add_smul ω (-t),
    conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h1, h2, hE1, hE2]

private theorem rotatingFrameProp_zero (Δ V ω : ℝ) : rotatingFrameProp Δ V ω 0 = 1 := by
  dsimp only [rotatingFrameProp]
  simp

private theorem smul_one_sub_smul_mul {n : Type*} [Fintype n] [DecidableEq n]
    (a₁ b₁ a₂ b₂ : ℂ) (K : Matrix n n ℂ) :
    (a₁ • (1 : Matrix n n ℂ) - b₁ • K) * (a₂ • (1 : Matrix n n ℂ) - b₂ • K) =
      (a₁ * a₂) • 1 - (a₁ * b₂ + b₁ * a₂) • K + (b₁ * b₂) • (K * K) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, smul_sub, smul_smul, add_smul]
  rw [mul_comm a₂ a₁, mul_comm b₂ a₁, mul_comm a₂ b₁, mul_comm b₂ b₁]
  abel

private theorem neg_I_smul_mul_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    (a b : ℂ) (K : Matrix n n ℂ) :
    (-Complex.I • K) * (a • (1 : Matrix n n ℂ) - b • K) =
      (Complex.I * b) • (K * K) - (Complex.I * a) • K := by
  simp only [Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.mul_one,
    smul_sub, smul_smul, neg_mul, neg_smul]
  exact neg_sub _ _

private theorem rotatingFrameProp_add {Δ V ω : ℝ}
    (hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (t₁ t₂ : ℝ) :
    rotatingFrameProp Δ V ω (t₁ + t₂) =
      rotatingFrameProp Δ V ω t₁ * rotatingFrameProp Δ V ω t₂ := by
  set Λ := drivenTwoLevelRabiFreq Δ V ω
  have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
  have hcos : (Real.cos (Λ * (t₁ + t₂)) : ℂ) =
      (Real.cos (Λ * t₁) : ℂ) * (Real.cos (Λ * t₂) : ℂ) -
        (Real.sin (Λ * t₁) : ℂ) * (Real.sin (Λ * t₂) : ℂ) := by
    rw [mul_add, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  have hsin : Complex.I * ((Real.sin (Λ * (t₁ + t₂)) / Λ : ℝ) : ℂ) =
      (Real.cos (Λ * t₁) : ℂ) * (Complex.I * ((Real.sin (Λ * t₂) / Λ : ℝ) : ℂ)) +
        (Complex.I * ((Real.sin (Λ * t₁) / Λ : ℝ) : ℂ)) * (Real.cos (Λ * t₂) : ℂ) := by
    have hsinR : Real.sin (Λ * (t₁ + t₂)) / Λ =
        Real.cos (Λ * t₁) * (Real.sin (Λ * t₂) / Λ) +
          (Real.sin (Λ * t₁) / Λ) * Real.cos (Λ * t₂) := by
      rw [mul_add, Real.sin_add]
      ring
    rw [hsinR, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hsq :
      (Complex.I * ((Real.sin (Λ * t₁) / Λ : ℝ) : ℂ)) *
        (Complex.I * ((Real.sin (Λ * t₂) / Λ : ℝ) : ℂ)) * ((Λ ^ 2 : ℝ) : ℂ) =
      -((Real.sin (Λ * t₁) : ℂ) * (Real.sin (Λ * t₂) : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow]
    calc
      Complex.I * ((Real.sin (Λ * t₁) : ℂ) / (Λ : ℂ)) *
          (Complex.I * ((Real.sin (Λ * t₂) : ℂ) / (Λ : ℂ))) * (Λ : ℂ) ^ 2
        = (Complex.I * Complex.I) *
            (((Real.sin (Λ * t₁) : ℂ) / (Λ : ℂ)) * ((Real.sin (Λ * t₂) : ℂ) / (Λ : ℂ)) *
              (Λ : ℂ) ^ 2) := by
          ring
      _ = -((Real.sin (Λ * t₁) : ℂ) * (Real.sin (Λ * t₂) : ℂ)) := by
          rw [Complex.I_mul_I]
          field_simp [hΛC]
  change (Real.cos (Λ * (t₁ + t₂)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * ((Real.sin (Λ * (t₁ + t₂)) / Λ : ℝ) : ℂ)) • rotatingFrameMatrix Δ V ω =
    ((Real.cos (Λ * t₁) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * ((Real.sin (Λ * t₁) / Λ : ℝ) : ℂ)) • rotatingFrameMatrix Δ V ω) *
    ((Real.cos (Λ * t₂) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * ((Real.sin (Λ * t₂) / Λ : ℝ) : ℂ)) • rotatingFrameMatrix Δ V ω)
  rw [smul_one_sub_smul_mul, rotatingFrameMatrix_mul_self, smul_smul]
  change (Real.cos (Λ * (t₁ + t₂)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * ((Real.sin (Λ * (t₁ + t₂)) / Λ : ℝ) : ℂ)) • rotatingFrameMatrix Δ V ω =
    ((Real.cos (Λ * t₁) : ℂ) * (Real.cos (Λ * t₂) : ℂ)) • 1 -
      ((Real.cos (Λ * t₁) : ℂ) * (Complex.I * ((Real.sin (Λ * t₂) / Λ : ℝ) : ℂ)) +
        (Complex.I * ((Real.sin (Λ * t₁) / Λ : ℝ) : ℂ)) * (Real.cos (Λ * t₂) : ℂ)) •
        rotatingFrameMatrix Δ V ω +
      ((Complex.I * ((Real.sin (Λ * t₁) / Λ : ℝ) : ℂ)) *
        (Complex.I * ((Real.sin (Λ * t₂) / Λ : ℝ) : ℂ)) * ((Λ ^ 2 : ℝ) : ℂ)) • 1
  rw [hsq, hcos, hsin, sub_smul, neg_smul]
  abel

private theorem rotatingFrameMatrix_conjTranspose (Δ V ω : ℝ) :
    (rotatingFrameMatrix Δ V ω)ᴴ = rotatingFrameMatrix Δ V ω := by
  dsimp only [rotatingFrameMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem rotatingFrameProp_conjTranspose (Δ V ω t : ℝ) :
    (rotatingFrameProp Δ V ω t)ᴴ = rotatingFrameProp Δ V ω (-t) := by
  dsimp only [rotatingFrameProp]
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    rotatingFrameMatrix_conjTranspose]
  have h1 : star (Real.cos (drivenTwoLevelRabiFreq Δ V ω * t) : ℂ) =
      (Real.cos (drivenTwoLevelRabiFreq Δ V ω * -t) : ℂ) := by
    rw [mul_neg, Real.cos_neg, Complex.star_def, Complex.conj_ofReal]
  have h2 : star (Complex.I * ((Real.sin (drivenTwoLevelRabiFreq Δ V ω * t) /
        drivenTwoLevelRabiFreq Δ V ω : ℝ) : ℂ)) =
      Complex.I * ((Real.sin (drivenTwoLevelRabiFreq Δ V ω * -t) /
        drivenTwoLevelRabiFreq Δ V ω : ℝ) : ℂ) := by
    rw [mul_neg, Real.sin_neg, neg_div, Complex.ofReal_neg, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]
  rw [h1, h2]

/-- The exact solution `drivenTwoLevelSol Δ V ω t` is unitary (`∈ Matrix.unitaryGroup (Fin 2) ℂ`)
for all $t \in \mathbb{R}$ whenever $\Lambda \ne 0$ (`main_arxiv.tex:793`). -/
theorem drivenTwoLevelSol_mem_unitaryGroup {Δ V ω : ℝ}
    (hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (t : ℝ) :
    drivenTwoLevelSol Δ V ω t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [drivenTwoLevelSol_eq_mul_rotatingFrame]
  have hD : rotatingFrameDiag ω t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change rotatingFrameDiag ω t * (rotatingFrameDiag ω t)ᴴ = 1
    rw [rotatingFrameDiag_conjTranspose, ← rotatingFrameDiag_add, add_neg_cancel,
      rotatingFrameDiag_zero]
  have hU : rotatingFrameProp Δ V ω t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change rotatingFrameProp Δ V ω t * (rotatingFrameProp Δ V ω t)ᴴ = 1
    rw [rotatingFrameProp_conjTranspose, ← rotatingFrameProp_add hΛ, add_neg_cancel,
      rotatingFrameProp_zero]
  exact Submonoid.mul_mem _ hD hU

/-- The exact solution `drivenTwoLevelSol Δ V ω t` belongs to the quadratic matrix Lie group
$G(I)$ (`IsQuadraticLieGroupElem 1`) for all $t \in \mathbb{R}$ (`main_arxiv.tex:793`). -/
theorem isQuadraticLieGroupElem_drivenTwoLevelSol {Δ V ω : ℝ}
    (hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (t : ℝ) :
    IsQuadraticLieGroupElem 1 (drivenTwoLevelSol Δ V ω t) := by
  rw [isQuadraticLieGroupElem_one_iff_mem_unitaryGroup]
  exact drivenTwoLevelSol_mem_unitaryGroup hΛ t

/-- The exact solution `drivenTwoLevelSol Δ V ω t` has determinant $1$ (i.e. lies in
$\mathrm{SU}_2(\mathbb{C})$) for all $t \in \mathbb{R}$ whenever $\Lambda \ne 0$. -/
theorem det_drivenTwoLevelSol {Δ V ω : ℝ}
    (hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (t : ℝ) :
    (drivenTwoLevelSol Δ V ω t).det = 1 := by
  set Λ := drivenTwoLevelRabiFreq Δ V ω
  have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
  have hΛsq : ((Δ - ω : ℝ) : ℂ) ^ 2 + (V : ℂ) ^ 2 = (Λ : ℂ) ^ 2 := by
    exact_mod_cast (drivenTwoLevelRabiFreq_sq Δ V ω).symm
  have htrig : (Real.cos (Λ * t) : ℂ) ^ 2 + (Real.sin (Λ * t) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Λ * t)
  have hexp_prod :
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hsum : -Complex.I * (ω : ℂ) * (t : ℂ) + Complex.I * (ω : ℂ) * (t : ℂ) = 0 := by ring
    rw [hsum, Complex.exp_zero]
  rw [drivenTwoLevelSol_def]
  dsimp only
  rw [det_fin_two_of]
  change Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((Real.cos (Λ * t) : ℂ) -
          Complex.I * (((Δ - ω) / Λ : ℝ) : ℂ) * (Real.sin (Λ * t) : ℂ)) *
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((Real.cos (Λ * t) : ℂ) +
          Complex.I * (((Δ - ω) / Λ : ℝ) : ℂ) * (Real.sin (Λ * t) : ℂ))) -
    -Complex.I * ((V / Λ : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        (Real.sin (Λ * t) : ℂ) *
      (-Complex.I * ((V / Λ : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (Real.sin (Λ * t) : ℂ)) = 1
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_sub]
  calc
    Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((Real.cos (Λ * t) : ℂ) -
            Complex.I * (((Δ : ℂ) - (ω : ℂ)) / (Λ : ℂ)) * (Real.sin (Λ * t) : ℂ)) *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((Real.cos (Λ * t) : ℂ) +
            Complex.I * (((Δ : ℂ) - (ω : ℂ)) / (Λ : ℂ)) * (Real.sin (Λ * t) : ℂ))) -
      -Complex.I * ((V : ℂ) / (Λ : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          (Real.sin (Λ * t) : ℂ) *
        (-Complex.I * ((V : ℂ) / (Λ : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          (Real.sin (Λ * t) : ℂ))
      = (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) *
        ((Real.cos (Λ * t) : ℂ) ^ 2 -
          (Complex.I * Complex.I) *
            (((((Δ : ℂ) - (ω : ℂ)) ^ 2 + (V : ℂ) ^ 2) / (Λ : ℂ) ^ 2) *
              (Real.sin (Λ * t) : ℂ) ^ 2)) := by
        ring
    _ = (Real.cos (Λ * t) : ℂ) ^ 2 + (Real.sin (Λ * t) : ℂ) ^ 2 := by
        rw [hexp_prod, Complex.I_mul_I, ← Complex.ofReal_sub, hΛsq, div_self (pow_ne_zero 2 hΛC)]
        ring
    _ = 1 := htrig

/-- Stroboscopic Floquet property (`main_arxiv.tex:804`): for any $\omega \ne 0$, $\Lambda \ne 0$,
and $m \in \mathbb{N}$,
$Y(\pi m / \omega) = Y(\pi / \omega)^m$. -/
theorem drivenTwoLevelSol_floquet_pow {Δ V ω : ℝ}
    (hω : ω ≠ 0) (hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (m : ℕ) :
    drivenTwoLevelSol Δ V ω (Real.pi * (m : ℝ) / ω) =
      (drivenTwoLevelSol Δ V ω (Real.pi / ω)) ^ m := by
  have hD_pi : rotatingFrameDiag ω (Real.pi / ω) = -1 := by
    dsimp only [rotatingFrameDiag]
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have h1 : Complex.exp (-Complex.I * (ω : ℂ) * ((Real.pi / ω : ℝ) : ℂ)) = -1 := by
      have harg : -Complex.I * (ω : ℂ) * ((Real.pi / ω : ℝ) : ℂ) =
          -((Real.pi : ℂ) * Complex.I) := by
        rw [Complex.ofReal_div]; field_simp [hωC]
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have h2 : Complex.exp (Complex.I * (ω : ℂ) * ((Real.pi / ω : ℝ) : ℂ)) = -1 := by
      have harg : Complex.I * (ω : ℂ) * ((Real.pi / ω : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
        rw [Complex.ofReal_div]; field_simp [hωC]
      rw [harg, Complex.exp_pi_mul_I]
    rw [h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  induction m with
  | zero =>
    simp [drivenTwoLevelSol_zero]
  | succ k ih =>
    have htime : Real.pi * ((k + 1 : ℕ) : ℝ) / ω =
        Real.pi * (k : ℝ) / ω + Real.pi / ω := by
      push_cast; ring
    have hstep :
        drivenTwoLevelSol Δ V ω (Real.pi * (k : ℝ) / ω + Real.pi / ω) =
          drivenTwoLevelSol Δ V ω (Real.pi * (k : ℝ) / ω) *
            drivenTwoLevelSol Δ V ω (Real.pi / ω) := by
      simp only [drivenTwoLevelSol_eq_mul_rotatingFrame, rotatingFrameDiag_add,
        rotatingFrameProp_add hΛ, hD_pi]
      simp [Matrix.mul_assoc]
    rw [htime, hstep, ih, pow_succ]

/-- The analytical Floquet solution `drivenTwoLevelSol Δ V ω` satisfies the matrix differential
equation $\dot{Y}(t) = A(t) Y(t)$ (Eq. (25), `eq:syst-1`, `main_arxiv.tex:790, 796–803`). -/
theorem hasDerivAt_drivenTwoLevelSol {Δ V ω : ℝ}
    (hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (t : ℝ) :
    HasDerivAt (drivenTwoLevelSol Δ V ω)
      (drivenTwoLevelGenerator Δ V ω t * drivenTwoLevelSol Δ V ω t) t := by
  set Λ := drivenTwoLevelRabiFreq Δ V ω
  have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
  have h_idC : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hD : HasDerivAt (rotatingFrameDiag ω)
      ((-Complex.I • !![(ω : ℂ), 0; 0, -(ω : ℂ)]) * rotatingFrameDiag ω t) t := by
    have hexp_minus : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)))
        ((-Complex.I * (ω : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (ω : ℂ) * (s : ℂ))
          (-Complex.I * (ω : ℂ)) t := by
        simpa [mul_one] using h_idC.const_mul (-Complex.I * (ω : ℂ))
      simpa [mul_comm] using hlin.cexp
    have hexp_plus : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
        ((Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ => Complex.I * (ω : ℂ) * (s : ℂ))
          (Complex.I * (ω : ℂ)) t := by
        simpa [mul_one] using h_idC.const_mul (Complex.I * (ω : ℂ))
      simpa [mul_comm] using hlin.cexp
    have hD_raw : HasDerivAt (rotatingFrameDiag ω)
        (((-Complex.I * (ω : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) •
            !![(1 : ℂ), 0; 0, 0] +
          ((Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) •
            !![0, 0; 0, (1 : ℂ)]) t := by
      have hfun : rotatingFrameDiag ω = fun (s : ℝ) =>
          Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) • !![(1 : ℂ), 0; 0, 0] +
            Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) • !![0, 0; 0, (1 : ℂ)] :=
        funext (rotatingFrameDiag_eq_add_smul ω)
      rw [hfun]
      exact (hexp_minus.smul_const _).add (hexp_plus.smul_const _)
    have hD_rhs :
        ((-Complex.I * (ω : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) •
            !![(1 : ℂ), 0; 0, 0] +
          ((Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) •
            !![0, 0; 0, (1 : ℂ)] =
        (-Complex.I • !![(ω : ℂ), 0; 0, -(ω : ℂ)]) * rotatingFrameDiag ω t := by
      dsimp only [rotatingFrameDiag]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rwa [hD_rhs] at hD_raw
  have hU : HasDerivAt (rotatingFrameProp Δ V ω)
      ((-Complex.I • rotatingFrameMatrix Δ V ω) * rotatingFrameProp Δ V ω t) t := by
    have hcos : HasDerivAt (fun s : ℝ => (Real.cos (Λ * s) : ℂ))
        ((-Real.sin (Λ * t) * Λ : ℝ) : ℂ) t := by
      have h1 : HasDerivAt (fun s : ℝ => Λ * s) Λ t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul Λ
      exact h1.cos.ofReal_comp
    have hsin : HasDerivAt (fun s : ℝ => ((Real.sin (Λ * s) / Λ : ℝ) : ℂ))
        (Real.cos (Λ * t) : ℂ) t := by
      have h1 : HasDerivAt (fun s : ℝ => Λ * s) Λ t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul Λ
      have h2 : HasDerivAt (fun s : ℝ => Real.sin (Λ * s) / Λ) (Real.cos (Λ * t)) t := by
        simpa [mul_div_cancel_right₀ _ hΛ] using (h1.sin).div_const Λ
      exact h2.ofReal_comp
    have hU_raw : HasDerivAt (rotatingFrameProp Δ V ω)
        (((-Real.sin (Λ * t) * Λ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I * (Real.cos (Λ * t) : ℂ)) • rotatingFrameMatrix Δ V ω) t := by
      have hfun : rotatingFrameProp Δ V ω = fun s =>
          (Real.cos (Λ * s) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (Complex.I * ((Real.sin (Λ * s) / Λ : ℝ) : ℂ)) • rotatingFrameMatrix Δ V ω := rfl
      rw [hfun]
      exact (hcos.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub
        ((hsin.const_mul Complex.I).smul_const (rotatingFrameMatrix Δ V ω))
    have hRHS_eq :
        ((-Real.sin (Λ * t) * Λ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I * (Real.cos (Λ * t) : ℂ)) • rotatingFrameMatrix Δ V ω =
        (-Complex.I • rotatingFrameMatrix Δ V ω) * rotatingFrameProp Δ V ω t := by
      dsimp only [rotatingFrameProp]
      rw [neg_I_smul_mul_smul_one_sub, rotatingFrameMatrix_mul_self, smul_smul]
      have hscalar :
          Complex.I * (Complex.I * ((Real.sin (Λ * t) / Λ : ℝ) : ℂ)) * ((Λ ^ 2 : ℝ) : ℂ) =
            ((-Real.sin (Λ * t) * Λ : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg]
        calc
          Complex.I * (Complex.I * ((Real.sin (Λ * t) : ℂ) / (Λ : ℂ))) * (Λ : ℂ) ^ 2
            = (Complex.I * Complex.I) *
                (((Real.sin (Λ * t) : ℂ) / (Λ : ℂ)) * (Λ : ℂ) ^ 2) := by ring
          _ = -(Real.sin (Λ * t) : ℂ) * (Λ : ℂ) := by
              rw [Complex.I_mul_I]
              field_simp [hΛC]
      rw [hscalar]
    rwa [hRHS_eq] at hU_raw
  have hprod : HasDerivAt (fun s => rotatingFrameDiag ω s * rotatingFrameProp Δ V ω s)
      (((-Complex.I • !![(ω : ℂ), 0; 0, -(ω : ℂ)]) * rotatingFrameDiag ω t) *
          rotatingFrameProp Δ V ω t +
        rotatingFrameDiag ω t *
          ((-Complex.I • rotatingFrameMatrix Δ V ω) * rotatingFrameProp Δ V ω t)) t :=
    hD.mul hU
  have hEq : (fun s => rotatingFrameDiag ω s * rotatingFrameProp Δ V ω s) =
      drivenTwoLevelSol Δ V ω := by
    funext s
    exact (drivenTwoLevelSol_eq_mul_rotatingFrame Δ V ω s).symm
  rw [hEq] at hprod
  have hGen :
      ((-Complex.I • !![(ω : ℂ), 0; 0, -(ω : ℂ)]) * rotatingFrameDiag ω t) *
          rotatingFrameProp Δ V ω t +
        rotatingFrameDiag ω t *
          ((-Complex.I • rotatingFrameMatrix Δ V ω) * rotatingFrameProp Δ V ω t) =
      drivenTwoLevelGenerator Δ V ω t * drivenTwoLevelSol Δ V ω t := by
    rw [drivenTwoLevelSol_eq_mul_rotatingFrame,
      ← Matrix.mul_assoc (rotatingFrameDiag ω t),
      ← Matrix.add_mul,
      ← Matrix.mul_assoc (drivenTwoLevelGenerator Δ V ω t)]
    congr 1
    rw [drivenTwoLevelGenerator_def, drivenTwoLevelHamiltonian_def]
    dsimp only [rotatingFrameDiag, rotatingFrameMatrix]
    have hexp_pos :
        Complex.exp (2 * Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    have hexp_neg :
        Complex.exp (-2 * Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · rw [← hexp_neg]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · rw [← hexp_pos]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rwa [hGen] at hprod

/-- Concrete counterexample witness at $t = 0$ on the paper's benchmark parameters
$\Delta = 1/2, V = 1/2, \omega = 1$ (`main_arxiv.tex:780, 790, 821`):
the derivative of `drivenTwoLevelSol (1/2) (1/2) 1` at $t = 0$ equals
`-Complex.I • drivenTwoLevelHamiltonian (1/2) (1/2) 1 0`, which is distinct from
`-Complex.I • drivenTwoLevelPaperHamiltonian (1/2) (1/2) 1 0`. -/
theorem drivenTwoLevelPaperHamiltonian_ode_mismatch_at_zero :
    drivenTwoLevelRabiFreq (1 / 2) (1 / 2) 1 = 1 / √2 ∧
    HasDerivAt (drivenTwoLevelSol (1 / 2) (1 / 2) 1)
      (-Complex.I • drivenTwoLevelHamiltonian (1 / 2) (1 / 2) 1 0) 0 ∧
    -Complex.I • drivenTwoLevelHamiltonian (1 / 2) (1 / 2) 1 0 ≠
      -Complex.I • drivenTwoLevelPaperHamiltonian (1 / 2) (1 / 2) 1 0 ∧
    ¬ HasDerivAt (drivenTwoLevelSol (1 / 2) (1 / 2) 1)
      ((-Complex.I • drivenTwoLevelPaperHamiltonian (1 / 2) (1 / 2) 1 0) *
        drivenTwoLevelSol (1 / 2) (1 / 2) 1 0) 0 := by
  have hΛ_val : drivenTwoLevelRabiFreq (1 / 2) (1 / 2) 1 = 1 / √2 := by
    rw [drivenTwoLevelRabiFreq_def]
    have hnum : ((1 / 2 : ℝ) - 1) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
    rw [hnum, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hΛ_ne : drivenTwoLevelRabiFreq (1 / 2) (1 / 2) 1 ≠ 0 := by
    rw [hΛ_val]
    positivity
  have hderiv : HasDerivAt (drivenTwoLevelSol (1 / 2) (1 / 2) 1)
      (-Complex.I • drivenTwoLevelHamiltonian (1 / 2) (1 / 2) 1 0) 0 := by
    simpa [drivenTwoLevelGenerator_def, drivenTwoLevelSol_zero] using
      hasDerivAt_drivenTwoLevelSol hΛ_ne 0
  have hne :
      -Complex.I • drivenTwoLevelHamiltonian (1 / 2) (1 / 2) 1 0 ≠
        -Complex.I • drivenTwoLevelPaperHamiltonian (1 / 2) (1 / 2) 1 0 := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp [drivenTwoLevelPaperHamiltonian_def, drivenTwoLevelHamiltonian_def, Complex.ext_iff] at h00
  refine ⟨hΛ_val, hderiv, hne, ?_⟩
  intro hbad
  rw [drivenTwoLevelSol_zero, Matrix.mul_one] at hbad
  exact hne (hderiv.unique hbad)

/-- Breit–Wigner resonance transition probability formula (`main_arxiv.tex:807`):
$P(t) = |Y_{21}(t)|^2 = (V / \Lambda)^2 \sin^2(\Lambda t)$. -/
theorem drivenTwoLevelTransitionProb_eq {Δ V ω : ℝ}
    (_hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (t : ℝ) :
    drivenTwoLevelTransitionProb Δ V ω t =
      (V / drivenTwoLevelRabiFreq Δ V ω) ^ 2 *
        Real.sin (drivenTwoLevelRabiFreq Δ V ω * t) ^ 2 := by
  set Λ := drivenTwoLevelRabiFreq Δ V ω
  rw [drivenTwoLevelTransitionProb_def, drivenTwoLevelSol_def]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, norm_mul,
    norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp_norm : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
    have harg : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp_norm, mul_one, mul_pow, sq_abs, sq_abs]

/-! ### Section 4.2: Discretized Time-Dependent Schrödinger Equation & Norm Conservation -/

/-- The internal quartic double-well potential $V_0(x) = x^4 - 10 x^2$ in Section 4.2
(`main_arxiv.tex:863`). -/
def quarticDoubleWellPotential (x : ℝ) : ℝ :=
  x ^ 4 - 10 * x ^ 2

theorem quarticDoubleWellPotential_def (x : ℝ) :
    quarticDoubleWellPotential x = x ^ 4 - 10 * x ^ 2 := by
  rfl

/-- The sinusoidal laser control profile $u(t) = c \sin(\omega t)$ in Section 4.2
(`main_arxiv.tex:863`). -/
noncomputable def laserControlProfile (c ω t : ℝ) : ℝ :=
  c * Real.sin (ω * t)

theorem laserControlProfile_def (c ω t : ℝ) :
    laserControlProfile c ω t = c * Real.sin (ω * t) := by
  rfl

/-- The driven external potential $V(x, t) = V_0(x) + u(t) x$ of the 1D time-dependent
Schrödinger equation (`main_arxiv.tex:859–863`). -/
noncomputable def drivenSchrodingerPotential (c ω x t : ℝ) : ℝ :=
  quarticDoubleWellPotential x + laserControlProfile c ω t * x

theorem drivenSchrodingerPotential_def (c ω x t : ℝ) :
    drivenSchrodingerPotential c ω x t =
      quarticDoubleWellPotential x + laserControlProfile c ω t * x := by
  rfl

/-- The initial Gaussian wave-packet $\varphi_0(x) = \exp(-(x - x_0)^2 / (2\sigma^2))$
in Section 4.2 (`main_arxiv.tex:869`). -/
noncomputable def gaussianWavePacket (σ x₀ x : ℝ) : ℝ :=
  Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2))

theorem gaussianWavePacket_def (σ x₀ x : ℝ) :
    gaussianWavePacket σ x₀ x = Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- The spatially discretized Schrödinger generator $A(t) = -i H(t)$ associated with a
time-dependent Hamiltonian matrix $H(t)$ (`main_arxiv.tex:790, 875`). -/
noncomputable def schrodingerGenerator {n : Type*}
    (H : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  -Complex.I • H t

theorem schrodingerGenerator_def {n : Type*}
    (H : ℝ → Matrix n n ℂ) (t : ℝ) :
    schrodingerGenerator H t = -Complex.I • H t := by
  rfl

/-- If $H(t)$ is Hermitian at every time $t$, then `schrodingerGenerator H t` belongs to the
unitary Lie algebra $\mathfrak{u}_n(\mathbb{C}) = \mathfrak{g}(I)$ at every time $t$
(`main_arxiv.tex:875`). -/
theorem isQuadraticLieAlgebraElem_schrodingerGenerator {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℝ → Matrix n n ℂ} (hH : ∀ t, (H t).IsHermitian) (t : ℝ) :
    IsQuadraticLieAlgebraElem 1 (schrodingerGenerator H t) := by
  rw [schrodingerGenerator_def]
  exact isQuadraticLieAlgebraElem_neg_I_smul_of_isHermitian (hH t)

/-- Multi-step numerical trajectory $Y_k^{\mathrm{[CMT]}}$ generated by the Cayley–Magnus
Time-propagator (CMT) starting from $Y_0$ at $t_0$ with step size $\delta t$
(`main_arxiv.tex:526, 884`). -/
noncomputable def cmtTrajectory {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (Y₀ : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => Y₀
  | k + 1 => cmtStep A (t₀ + (k : ℝ) * δt) δt (cmtTrajectory A t₀ δt Y₀ k)

@[simp, grind =]
theorem cmtTrajectory_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (Y₀ : Matrix n n ℂ) :
    cmtTrajectory A t₀ δt Y₀ 0 = Y₀ := by
  rfl

theorem cmtTrajectory_succ {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (Y₀ : Matrix n n ℂ) (k : ℕ) :
    cmtTrajectory A t₀ δt Y₀ (k + 1) =
      cmtStep A (t₀ + (k : ℝ) * δt) δt (cmtTrajectory A t₀ δt Y₀ k) := by
  rfl

/-- Multi-step numerical trajectory $Y_k^{\mathrm{[CFCT]}}$ generated by the Commutator-Free
Cayley Time-propagator (CFCT) starting from $Y_0$ at $t_0$ with step size $\delta t$
(Eq. (24), `main_arxiv.tex:704–705, 816–818, 888`). -/
noncomputable def cfctTrajectory {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (Y₀ : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => Y₀
  | k + 1 => cfctStep A (t₀ + (k : ℝ) * δt) δt (cfctTrajectory A t₀ δt Y₀ k)

@[simp, grind =]
theorem cfctTrajectory_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (Y₀ : Matrix n n ℂ) :
    cfctTrajectory A t₀ δt Y₀ 0 = Y₀ := by
  rfl

theorem cfctTrajectory_succ {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ) (t₀ δt : ℝ) (Y₀ : Matrix n n ℂ) (k : ℕ) :
    cfctTrajectory A t₀ δt Y₀ (k + 1) =
      cfctStep A (t₀ + (k : ℝ) * δt) δt (cfctTrajectory A t₀ δt Y₀ k) := by
  rfl

/-- Whenever $A(t) \in \mathfrak{u}_n(\mathbb{C})$ for all $t$, the first Gauss–Legendre matrix
`gaussLegendreA1 A t_n δt` belongs to $\mathfrak{u}_n(\mathbb{C})$ for any
$t_n, \delta t \in \mathbb{R}$ (Eq. (14), `main_arxiv.tex:489, 894`). -/
theorem gaussLegendreA1_mem_unitaryLieAlgebra {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t)) (t_n δt : ℝ) :
    IsQuadraticLieAlgebraElem 1 (gaussLegendreA1 A t_n δt) := by
  rw [gaussLegendreA1_def, gaussEval1_def, gaussEval2_def]
  exact ((hA (t_n + gaussNode1 * δt)).add (hA (t_n + gaussNode2 * δt))).ofReal_smul (δt / 2)

/-- Whenever $A(t) \in \mathfrak{u}_n(\mathbb{C})$ for all $t$, the second Gauss–Legendre matrix
`gaussLegendreA2 A t_n δt` belongs to $\mathfrak{u}_n(\mathbb{C})$ for any
$t_n, \delta t \in \mathbb{R}$ (Eq. (14), `main_arxiv.tex:489, 894`). -/
theorem gaussLegendreA2_mem_unitaryLieAlgebra {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t)) (t_n δt : ℝ) :
    IsQuadraticLieAlgebraElem 1 (gaussLegendreA2 A t_n δt) := by
  rw [gaussLegendreA2_def, gaussEval1_def, gaussEval2_def]
  exact ((hA (t_n + gaussNode2 * δt)).sub
    (hA (t_n + gaussNode1 * δt))).ofReal_smul (δt * Real.sqrt 3 / 2)

/-- Unconditional spectral admissibility of the CMT generator on the unitary Lie algebra
(Remark 1 & Eq. (15), `main_arxiv.tex:307–312, 500, 884`): for any skew-Hermitian family $A(t)$ and
any step size $\delta t \in \mathbb{R}$,
`cmtGenerator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt)` lies in
`cayleyAlgDomain 1 (2⁻¹ : ℂ)`. -/
theorem cmtGenerator_mem_cayleyAlgDomain_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t)) (t_n δt : ℝ) :
    cmtGenerator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt) ∈
      cayleyAlgDomain 1 (2⁻¹ : ℂ) := by
  rw [cayleyAlgDomain_one_eq, mem_quadraticLieAlgebraSet_iff, cmtGenerator_def]
  have hA1 := gaussLegendreA1_mem_unitaryLieAlgebra hA t_n δt
  have hA2 := gaussLegendreA2_mem_unitaryLieAlgebra hA t_n δt
  have hcomm : IsQuadraticLieAlgebraElem 1
      ((6⁻¹ : ℂ) • matrixCommutator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt)) := by
    simpa using (hA1.matrixCommutator hA2).ofReal_smul (6⁻¹ : ℝ)
  have hcube : IsQuadraticLieAlgebraElem 1 ((12⁻¹ : ℂ) • (gaussLegendreA1 A t_n δt) ^ 3) := by
    simpa using hA1.pow_three.ofReal_smul (12⁻¹ : ℝ)
  exact (hA1.sub hcomm).sub hcube

/-- Unconditional spectral admissibility of the first CFCT stage matrix
$\Omega_1 = \alpha_{11} A_1 + \alpha_{12} A_2$ on the unitary Lie algebra
(Remark 1 & Eq. (24), `main_arxiv.tex:307–312, 704, 888`). -/
theorem cfctStage1_mem_cayleyAlgDomain_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t)) (t_n δt : ℝ) :
    cfctStage1 (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt) ∈
      cayleyAlgDomain 1 (2⁻¹ : ℂ) := by
  rw [cayleyAlgDomain_one_eq, mem_quadraticLieAlgebraSet_iff, cfctStage1_def]
  have hA1 := gaussLegendreA1_mem_unitaryLieAlgebra hA t_n δt
  have hA2 := gaussLegendreA2_mem_unitaryLieAlgebra hA t_n δt
  exact (hA1.ofReal_smul cfctAlpha11).add (hA2.ofReal_smul cfctAlpha12)

/-- Unconditional spectral admissibility of the second CFCT stage matrix
$\Omega_2 = \alpha_{21} A_1$ on the unitary Lie algebra
(Remark 1 & Eq. (24), `main_arxiv.tex:307–312, 704, 888`). -/
theorem cfctStage2_mem_cayleyAlgDomain_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t)) (t_n δt : ℝ) :
    cfctStage2 (gaussLegendreA1 A t_n δt) ∈ cayleyAlgDomain 1 (2⁻¹ : ℂ) := by
  rw [cayleyAlgDomain_one_eq, mem_quadraticLieAlgebraSet_iff, cfctStage2_def]
  exact (gaussLegendreA1_mem_unitaryLieAlgebra hA t_n δt).ofReal_smul cfctAlpha21

/-- Unconditional spectral admissibility of the third CFCT stage matrix
$\Omega_3 = \alpha_{11} A_1 - \alpha_{12} A_2$ on the unitary Lie algebra
(Remark 1 & Eq. (24), `main_arxiv.tex:307–312, 705, 888`). -/
theorem cfctStage3_mem_cayleyAlgDomain_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t)) (t_n δt : ℝ) :
    cfctStage3 (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt) ∈
      cayleyAlgDomain 1 (2⁻¹ : ℂ) := by
  rw [cayleyAlgDomain_one_eq, mem_quadraticLieAlgebraSet_iff, cfctStage3_def]
  have hA1 := gaussLegendreA1_mem_unitaryLieAlgebra hA t_n δt
  have hA2 := gaussLegendreA2_mem_unitaryLieAlgebra hA t_n δt
  exact (hA1.ofReal_smul cfctAlpha11).sub (hA2.ofReal_smul cfctAlpha12)

private theorem cayleyTransform_mem_unitaryGroup_of_mem_domain
    {n : Type*} [Fintype n] [DecidableEq n]
    {Ω : Matrix n n ℂ} (hΩ : Ω ∈ cayleyAlgDomain 1 (2⁻¹ : ℂ)) :
    cayleyTransform Ω ∈ Matrix.unitaryGroup n ℂ := by
  rw [← isQuadraticLieGroupElem_one_iff_mem_unitaryGroup, ← mem_quadraticLieGroup_iff,
    cayleyTransform_eq_cCayley]
  exact cCayley_mem_quadraticLieGroup isUnit_one (by norm_num : (2⁻¹ : ℂ) ≠ 0) hΩ

/-- One step of the CMT scheme unconditionally preserves membership in the unitary group
$\mathrm{U}_n(\mathbb{C})$ for any step size $\delta t \in \mathbb{R}$
(`main_arxiv.tex:526, 821, 884`). -/
theorem cmtStep_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t))
    (t_n δt : ℝ) {Y_n : Matrix n n ℂ} (hY : Y_n ∈ Matrix.unitaryGroup n ℂ) :
    cmtStep A t_n δt Y_n ∈ Matrix.unitaryGroup n ℂ := by
  rw [cmtStep_def]
  exact Submonoid.mul_mem _
    (cayleyTransform_mem_unitaryGroup_of_mem_domain
      (cmtGenerator_mem_cayleyAlgDomain_one hA t_n δt))
    hY

/-- One step of the CFCT scheme unconditionally preserves membership in the unitary group
$\mathrm{U}_n(\mathbb{C})$ for any step size $\delta t \in \mathbb{R}$
(Proposition 3.2, Remark 7, `main_arxiv.tex:726–731, 816–821, 888`). -/
theorem cfctStep_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t))
    (t_n δt : ℝ) {Y_n : Matrix n n ℂ} (hY : Y_n ∈ Matrix.unitaryGroup n ℂ) :
    cfctStep A t_n δt Y_n ∈ Matrix.unitaryGroup n ℂ := by
  rw [cfctStep_def, cfctPropagator_def]
  have h1 := cayleyTransform_mem_unitaryGroup_of_mem_domain
    (cfctStage1_mem_cayleyAlgDomain_one hA t_n δt)
  have h2 := cayleyTransform_mem_unitaryGroup_of_mem_domain
    (cfctStage2_mem_cayleyAlgDomain_one hA t_n δt)
  have h3 := cayleyTransform_mem_unitaryGroup_of_mem_domain
    (cfctStage3_mem_cayleyAlgDomain_one hA t_n δt)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) h3) hY

/-- Every iterate $Y_k^{\mathrm{[CMT]}}$ of the CMT trajectory remains in the unitary group
$\mathrm{U}_n(\mathbb{C})$ for all $k \in \mathbb{N}$ and all $\delta t \in \mathbb{R}$
(`main_arxiv.tex:821, 884`). -/
theorem cmtTrajectory_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t))
    (t₀ δt : ℝ) {Y₀ : Matrix n n ℂ} (hY₀ : Y₀ ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    cmtTrajectory A t₀ δt Y₀ k ∈ Matrix.unitaryGroup n ℂ := by
  induction k with
  | zero => exact hY₀
  | succ m ih => exact cmtStep_mem_unitaryGroup hA (t₀ + (m : ℝ) * δt) δt ih

/-- Every iterate $Y_k^{\mathrm{[CFCT]}}$ of the CFCT trajectory remains in the unitary group
$\mathrm{U}_n(\mathbb{C})$ for all $k \in \mathbb{N}$ and all $\delta t \in \mathbb{R}$
(`main_arxiv.tex:816–821, 888`). -/
theorem cfctTrajectory_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t))
    (t₀ δt : ℝ) {Y₀ : Matrix n n ℂ} (hY₀ : Y₀ ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    cfctTrajectory A t₀ δt Y₀ k ∈ Matrix.unitaryGroup n ℂ := by
  induction k with
  | zero => exact hY₀
  | succ m ih => exact cfctStep_mem_unitaryGroup hA (t₀ + (m : ℝ) * δt) δt ih

private theorem star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
    {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (φ : n → ℂ) :
    star (U *ᵥ φ) ⬝ᵥ (U *ᵥ φ) = star φ ⬝ᵥ φ := by
  have hUH : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    star (U *ᵥ φ) ⬝ᵥ (U *ᵥ φ) = (star φ ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ φ) := by rw [star_mulVec]
    _ = star φ ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ φ)) := by rw [← dotProduct_mulVec]
    _ = star φ ⬝ᵥ ((Uᴴ * U) *ᵥ φ) := by rw [mulVec_mulVec]
    _ = star φ ⬝ᵥ φ := by rw [hUH, one_mulVec]

/-- Unconditional discrete $L^2$-norm / inner-product conservation for the CMT trajectory
(`main_arxiv.tex:821, 884, 904`): for any skew-Hermitian generator family $A(t)$, step size
$\delta t \in \mathbb{R}$, initial state vector $\varphi_0 : n \to \mathbb{C}$, and step
$k \in \mathbb{N}$, the propagated state
$\varphi_k^{\mathrm{[CMT]}} = Y_k^{\mathrm{[CMT]}} \varphi_0$ satisfies
$\langle \varphi_k^{\mathrm{[CMT]}}, \varphi_k^{\mathrm{[CMT]}} \rangle =
\langle \varphi_0, \varphi_0 \rangle$. -/
theorem cmtTrajectory_preserves_l2Inner {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t))
    (t₀ δt : ℝ) (φ₀ : n → ℂ) (k : ℕ) :
    star ((cmtTrajectory A t₀ δt 1 k) *ᵥ φ₀) ⬝ᵥ ((cmtTrajectory A t₀ δt 1 k) *ᵥ φ₀) =
      star φ₀ ⬝ᵥ φ₀ :=
  star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
    (cmtTrajectory_mem_unitaryGroup hA t₀ δt (Submonoid.one_mem _) k) φ₀

/-- Unconditional discrete $L^2$-norm / inner-product conservation for the CFCT trajectory
(`main_arxiv.tex:821, 888, 904`): for any skew-Hermitian generator family $A(t)$, step size
$\delta t \in \mathbb{R}$, initial state vector $\varphi_0 : n \to \mathbb{C}$, and step
$k \in \mathbb{N}$, the propagated state
$\varphi_k^{\mathrm{[CFCT]}} = Y_k^{\mathrm{[CFCT]}} \varphi_0$ satisfies
$\langle \varphi_k^{\mathrm{[CFCT]}}, \varphi_k^{\mathrm{[CFCT]}} \rangle =
\langle \varphi_0, \varphi_0 \rangle$. -/
theorem cfctTrajectory_preserves_l2Inner {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} (hA : ∀ t, IsQuadraticLieAlgebraElem 1 (A t))
    (t₀ δt : ℝ) (φ₀ : n → ℂ) (k : ℕ) :
    star ((cfctTrajectory A t₀ δt 1 k) *ᵥ φ₀) ⬝ᵥ ((cfctTrajectory A t₀ δt 1 k) *ᵥ φ₀) =
      star φ₀ ⬝ᵥ φ₀ :=
  star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
    (cfctTrajectory_mem_unitaryGroup hA t₀ δt (Submonoid.one_mem _) k) φ₀

end Papers.arxiv_2408_13043
