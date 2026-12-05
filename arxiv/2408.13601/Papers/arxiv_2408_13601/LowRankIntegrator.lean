module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Alfio Borzì, Denis Janković,
   Jean-Gabriel Hartmann, Paul-Antoine Hervieux, "Full- and Low-Rank Exponential Euler
   Integrators for the Lindblad Equation", arXiv:2408.13601, https://arxiv.org/abs/2408.13601,
   DOI: https://doi.org/10.1137/24m1690795. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2408_13601.ColumnCompression
public import Papers.arxiv_2408_13601.FullRankContraction
public import Papers.arxiv_2408_13601.FullRankError
public import Papers.arxiv_2408_13601.LindbladFree
public import Papers.arxiv_2408_13601.SpinChainExamples
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Low-Rank Exponential Euler Integrator for the Lindblad Equation

Formalization in Lean 4 under standard Lean axioms of Section 5 (and the truncated Taylor
matrix-exponential approximant used in low-rank time stepping) of Chen, Borzì, Janković, Hartmann,
and Hervieux, *Full- and Low-Rank Exponential Euler Integrators for the Lindblad Equation*
(`arXiv:2408.13601`).

We construct the dynamic-rank Low-Rank Exponential Euler (LREE) integrator on rectangular factor
matrices $Z_n \in \mathbb{C}^{m \times r_n}$ representing low-rank density approximations
$\varrho_n = Z_n Z_n^\dagger$, prove its exact equivalence with the normalized perturbed
Full-Rank Exponential Euler (FREE) iteration, establish unconditional positive-semidefiniteness and
non-vanishing unit-trace preservation, prove the single-step Schatten-$1$ perturbation bound and
global first-order Schatten-$1$ error estimate without extra step-size smallness hypotheses, and
construct order-$p$ truncated Taylor matrix-exponential approximants with uniform step-independent
congruence error constants. Concrete $K$-qudit Ising-chain instantiations and initial-error
sharpness theorems are established in `Papers.arxiv_2408_13601.SpinChainConvergence`.

All matrix operator norms, derivatives, exponentials, and Bochner interval integrals on
`Matrix n n ℂ` use `Matrix.Norms.L2Operator` uniformly.

## Main declarations

- `LowRankMatrix`, `LowRankMatrix.toDensity`, `ghzLowRankFactor`, `lreeExpFactor`,
  `lreeTildeFactor`, `lreeHatCols`, `lreeHatFactor`, `lreeStep`, `lreeIter`, `lreeDensityIter`:
  dynamic low-rank factor carrier, $K$-qudit GHZ factor instantiation, and the four-stage LREE
  time-stepping scheme.
- `lreeTildeDensity`, `lreeHatDensity`, `lreePerturbation`, `isHermitian_lreePerturbation`,
  `lreeHatDensity_eq_sub_perturbation`, `lreeDensityIter_succ_eq_inv_trace_smul`: density-level
  perturbed FREE formulation and unconditional equivalence with the factor-level LREE iteration.
- `posSemidef_lreeDensityIter`, `isHermitian_lreeDensityIter`, `traceNorm_lreeDensityIter_le_one`,
  `trace_lreeDensityIter_succ_eq_one`, `traceNorm_lreeDensityIter_succ_eq_one`,
  `lreeHatFactor_ne_zero_of_perturbation_lt_one`,
  `trace_and_traceNorm_lreeDensityIter_eq_one_of_lt_one`: positivity, Schatten-$1$ stability, and
  unit-trace preservation of LREE iterates.
- `lreeExpConst`, `traceNorm_lreePerturbation_le_of_step_le`, `traceNorm_lreePerturbation_le`,
  `exists_pos_const_traceNorm_lreePerturbation_le`: single-step Schatten-$1$ perturbation estimate
  for quadrature, approximate matrix exponential, and SVD column compression.
- `lreeTotalConst`, `effGenTraceNormConst_pos_of_jumpTraceNormConst_pos`,
  `traceNorm_freeIter_sub_freeIter_le`, `traceNorm_freeIter_sub_lreeDensityIter_of_step_le`,
  `traceNorm_lindbladExactSol_sub_lreeDensityIter_of_nonneg_le`,
  `traceNorm_lindbladExactSol_sub_lreeDensityIter_le`, `traceNorm_sol_sub_lreeDensityIter_le`:
  global Schatten-$1$ convergence estimate of the LREE integrator.
- `taylorExpApprox`, `l2_opNorm_exp_sub_taylorExpApprox_le`, `taylorExpConst`,
  `traceNorm_exp_conj_sub_taylorExpApprox_conj_le`,
  `exists_pos_const_traceNorm_exp_sub_taylorExpApprox_le`: truncated Taylor approximate matrix
  exponential and operator/Schatten-$1$ congruence error bounds.

## Source correspondence

Corresponds to `EE_Lindbladv08.tex`, Section 5 (lines 425–622):
- `\label{equ5.1}`–`\label{equ5.4d}`, `\label{equ5.6a}`–`\label{equ5.6c}`: `LowRankMatrix`,
  `LowRankMatrix.toDensity`, `lreeExpFactor`, `lreeTildeFactor`, `lreeHatCols`, `lreeHatFactor`,
  `lreeStep`, `lreeIter`, `lreeDensityIter`, `lreeTildeDensity`, `lreeHatDensity`,
  `lreePerturbation`, `isHermitian_lreePerturbation`, `lreeHatDensity_eq_sub_perturbation`,
  `lreeDensityIter_succ_eq_inv_trace_smul`.
- `\label{equ5.5}` (lines 479–486): `posSemidef_lreeDensityIter`, `isHermitian_lreeDensityIter`,
  `traceNorm_lreeDensityIter_le_one`, `trace_lreeDensityIter_succ_eq_one`,
  `traceNorm_lreeDensityIter_succ_eq_one`, `lreeHatFactor_ne_zero_of_perturbation_lt_one`,
  `trace_and_traceNorm_lreeDensityIter_eq_one_of_lt_one`.
- `\label{thm5.0}`, `\label{equ5.7}`–`\label{equ5.7d}` (lines 499–565): `lreeExpConst`,
  `traceNorm_lreePerturbation_le_of_step_le`, `traceNorm_lreePerturbation_le`,
  `exists_pos_const_traceNorm_lreePerturbation_le`.
- `\label{thm5.1}`, `\label{equ5.8}`–`\label{equ5.12}` (lines 567–621): `lreeTotalConst`,
  `traceNorm_freeIter_sub_freeIter_le`, `traceNorm_freeIter_sub_lreeDensityIter_of_step_le`,
  `traceNorm_lindbladExactSol_sub_lreeDensityIter_le`, `traceNorm_sol_sub_lreeDensityIter_le`.
- Matrix-exponential approximation assumption (lines 458–459, 500–501, 573–574) and GHZ low-rank
  initial factor (line 731): `ghzLowRankFactor`, `taylorExpApprox`, `taylorExpConst`,
  `traceNorm_exp_conj_sub_taylorExpApprox_conj_le`,
  `exists_pos_const_traceNorm_exp_sub_taylorExpApprox_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2408_13601

/-! ### 1. Dynamic Low-Rank Factors, the LREE Scheme, and Density-Level Equivalence -/

section LREESchemeAndEquivalence

/-- Dynamic-rank rectangular factor matrix $Z \in \mathbb{C}^{m \times r}$ representing the
positive-semidefinite low-rank density operator $\varrho = Z Z^\dagger \in M_m(\mathbb{C})$. -/
structure LowRankMatrix (m : ℕ) where
  /-- Dynamic column count $r$ of the low-rank factor. -/
  cols : ℕ
  /-- Rectangular complex factor matrix $Z \in \mathbb{C}^{m \times r}$. -/
  mat : Matrix (Fin m) (Fin cols) ℂ

/-- Low-rank density matrix $\varrho = Z Z^\dagger \in M_m(\mathbb{C})$ generated by a rectangular
factor `Z : LowRankMatrix m`. -/
def LowRankMatrix.toDensity {m : ℕ} (Z : LowRankMatrix m) : Matrix (Fin m) (Fin m) ℂ :=
  Z.mat * Z.matᴴ

/-- Definitional expansion of `LowRankMatrix.toDensity`. -/
theorem LowRankMatrix.toDensity_def {m : ℕ} (Z : LowRankMatrix m) :
    Z.toDensity = Z.mat * Z.matᴴ := by rfl

/-- The density matrix `Z.toDensity = Z.mat * Z.matᴴ` is always positive semidefinite. -/
theorem LowRankMatrix.posSemidef_toDensity {m : ℕ} (Z : LowRankMatrix m) :
    Z.toDensity.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose Z.mat

/-- The density matrix `Z.toDensity` is always Hermitian. -/
theorem LowRankMatrix.isHermitian_toDensity {m : ℕ} (Z : LowRankMatrix m) :
    Z.toDensity.IsHermitian :=
  Z.posSemidef_toDensity.isHermitian

/-- Complex trace of `Z.toDensity` in terms of the squared Frobenius norm of `Z.mat`:
$\mathrm{Tr}(Z Z^\dagger) = \|Z\|_F^2$. -/
theorem LowRankMatrix.trace_toDensity_eq_frobeniusNorm_sq {m : ℕ} (Z : LowRankMatrix m) :
    Z.toDensity.trace = (frobeniusNorm Z.mat ^ 2 : ℂ) :=
  trace_mul_conjTranspose_eq_frobeniusNorm_sq Z.mat

/-- Schatten-$1$ (trace) norm of `Z.toDensity` in terms of the squared Frobenius norm of `Z.mat`:
$\|Z Z^\dagger\|_1 = \|Z\|_F^2$. -/
theorem LowRankMatrix.traceNorm_toDensity_eq_frobeniusNorm_sq {m : ℕ} (Z : LowRankMatrix m) :
    Z.toDensity.traceNorm = frobeniusNorm Z.mat ^ 2 :=
  traceNorm_mul_conjTranspose_eq_frobeniusNorm_sq Z.mat

/-- Any low-rank factor `Z` with $\mathrm{Tr}(Z Z^\dagger) = 1$ has unit Schatten-$1$ density norm
$\|Z Z^\dagger\|_1 = 1$. -/
theorem LowRankMatrix.traceNorm_toDensity_eq_one_of_trace_eq_one {m : ℕ} {Z : LowRankMatrix m}
    (htr : Z.toDensity.trace = 1) : Z.toDensity.traceNorm = 1 := by
  rw [Z.posSemidef_toDensity.traceNorm_eq_re_trace, RCLike.re_to_complex, htr, Complex.one_re]

/-- Canonical rank-$1$ Greenberger–Horne–Zeilinger low-rank factor
$Z_0 \in \mathbb{C}^{d^K \times 1}$ on a $K$-qudit Hilbert space. -/
def ghzLowRankFactor (K d : ℕ) : LowRankMatrix (d ^ K) :=
  ⟨1, ghzFactor K d⟩

/-- Definitional expansion of `ghzLowRankFactor`. -/
theorem ghzLowRankFactor_def (K d : ℕ) :
    ghzLowRankFactor K d = ⟨1, ghzFactor K d⟩ := by rfl

/-- The density matrix of `ghzLowRankFactor K d` coincides with `ghzState K d`. -/
@[simp, grind =]
theorem toDensity_ghzLowRankFactor (K d : ℕ) :
    (ghzLowRankFactor K d).toDensity = ghzState K d := by
  rw [ghzLowRankFactor_def, LowRankMatrix.toDensity_def, ghzState_def]

/-- For $d \ge 2$ and $K \ge 1$, `ghzLowRankFactor K d` has unit-trace density matrix. -/
theorem trace_toDensity_ghzLowRankFactor {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    (ghzLowRankFactor K d).toDensity.trace = 1 := by
  rw [toDensity_ghzLowRankFactor, trace_ghzState_eq_one hd hK]

/-- First sub-step $V_n = \mathfrak{e}^{\tau A} Z_n \in \mathbb{C}^{m \times r_n}$ of the LREE
integrator, applying the approximate matrix exponential `approxExp` to the factor `Z.mat`. -/
def lreeExpFactor {m : ℕ} (approxExp : Matrix (Fin m) (Fin m) ℂ) (Z : LowRankMatrix m) :
    Matrix (Fin m) (Fin Z.cols) ℂ :=
  approxExp * Z.mat

/-- Definitional expansion of `lreeExpFactor`. -/
theorem lreeExpFactor_def {m : ℕ} (approxExp : Matrix (Fin m) (Fin m) ℂ) (Z : LowRankMatrix m) :
    lreeExpFactor approxExp Z = approxExp * Z.mat := by rfl

/-- Second sub-step
$\tilde{Z}_{n+1} = [V_n, \sqrt{\gamma_1 \tau}\, L_1 V_n, \dots, \sqrt{\gamma_K \tau}\, L_K V_n]
\in \mathbb{C}^{m \times (K + 1) r_n}$ of the LREE integrator. -/
def lreeTildeFactor {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (Z : LowRankMatrix m) :
    Matrix (Fin m) (Fin ((K + 1) * Z.cols)) ℂ :=
  lreeConcatFactor γ L τ (lreeExpFactor approxExp Z)

/-- Definitional expansion of `lreeTildeFactor`. -/
theorem lreeTildeFactor_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (Z : LowRankMatrix m) :
    lreeTildeFactor γ L τ approxExp Z = lreeConcatFactor γ L τ (lreeExpFactor approxExp Z) := by
  rfl

/-- Compressed column count $r_{n+1} = \mathrm{truncSvdRank}(\tilde{Z}_{n+1}, \mathrm{tol}_2)$
produced in the third sub-step of the LREE integrator. -/
@[expose]
def lreeHatCols {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) : ℕ :=
  truncSvdRank (lreeTildeFactor γ L τ approxExp Z) tol₂

/-- Definitional expansion of `lreeHatCols`. -/
theorem lreeHatCols_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    lreeHatCols γ L τ approxExp tol₂ Z =
      truncSvdRank (lreeTildeFactor γ L τ approxExp Z) tol₂ := by rfl

/-- The compressed column count `lreeHatCols` never exceeds $(K + 1) r_n$. -/
theorem lreeHatCols_le {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    lreeHatCols γ L τ approxExp tol₂ Z ≤ (K + 1) * Z.cols :=
  truncSvdRank_le _ tol₂

/-- For nonnegative tolerance $\mathrm{tol}_2 \ge 0$, `lreeHatCols` never exceeds
$\min(m, (K + 1) r_n)$. -/
theorem lreeHatCols_le_min {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) {tol₂ : ℝ} (htol₂ : 0 ≤ tol₂)
    (Z : LowRankMatrix m) :
    lreeHatCols γ L τ approxExp tol₂ Z ≤ min m ((K + 1) * Z.cols) :=
  truncSvdRank_le_min _ htol₂

/-- Third sub-step $\hat{Z}_{n+1} = \mathcal{T}_{\mathrm{tol}_2}(\tilde{Z}_{n+1}) \in
\mathbb{C}^{m \times r_{n+1}}$ of the LREE integrator via thin SVD column compression. -/
def lreeHatFactor {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    Matrix (Fin m) (Fin (lreeHatCols γ L τ approxExp tol₂ Z)) ℂ :=
  colCompressSVD (lreeTildeFactor γ L τ approxExp Z) tol₂

/-- Definitional expansion of `lreeHatFactor`. -/
theorem lreeHatFactor_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    lreeHatFactor γ L τ approxExp tol₂ Z =
      colCompressSVD (lreeTildeFactor γ L τ approxExp Z) tol₂ := by rfl

/-- Fourth sub-step $Z_{n+1} = \hat{Z}_{n+1} / \|\hat{Z}_{n+1}\|_F$ assembling the normalized
dynamic low-rank factor of one LREE step. -/
@[expose]
def lreeStep {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    LowRankMatrix m :=
  ⟨lreeHatCols γ L τ approxExp tol₂ Z,
    ((frobeniusNorm (lreeHatFactor γ L τ approxExp tol₂ Z))⁻¹ : ℂ) •
      lreeHatFactor γ L τ approxExp tol₂ Z⟩

/-- Definitional expansion of `lreeStep`. -/
theorem lreeStep_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    lreeStep γ L τ approxExp tol₂ Z =
      ⟨lreeHatCols γ L τ approxExp tol₂ Z,
        ((frobeniusNorm (lreeHatFactor γ L τ approxExp tol₂ Z))⁻¹ : ℂ) •
          lreeHatFactor γ L τ approxExp tol₂ Z⟩ := by rfl

@[simp, grind =]
theorem lreeStep_cols {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    (lreeStep γ L τ approxExp tol₂ Z).cols = lreeHatCols γ L τ approxExp tol₂ Z := by rfl

@[simp, grind =]
theorem lreeStep_mat {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    (lreeStep γ L τ approxExp tol₂ Z).mat =
      ((frobeniusNorm (lreeHatFactor γ L τ approxExp tol₂ Z))⁻¹ : ℂ) •
        lreeHatFactor γ L τ approxExp tol₂ Z := by rfl

@[simp, grind =]
theorem toDensity_lreeStep {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z : LowRankMatrix m) :
    (lreeStep γ L τ approxExp tol₂ Z).toDensity =
      (((frobeniusNorm (lreeHatFactor γ L τ approxExp tol₂ Z))⁻¹ : ℂ) •
        lreeHatFactor γ L τ approxExp tol₂ Z) *
      (((frobeniusNorm (lreeHatFactor γ L τ approxExp tol₂ Z))⁻¹ : ℂ) •
        lreeHatFactor γ L τ approxExp tol₂ Z)ᴴ := by rfl

/-- Sequence of low-rank factor iterates $\{Z_n\}_{n \ge 0}$ generated by the LREE integrator from
initial low-rank factor `Z₀`. -/
def lreeIter {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ)
    (Z₀ : LowRankMatrix m) : ℕ → LowRankMatrix m
  | 0 => Z₀
  | n + 1 => lreeStep γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ n)

@[simp, grind =]
theorem lreeIter_zero {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z₀ : LowRankMatrix m) :
    lreeIter γ L τ approxExp tol₂ Z₀ 0 = Z₀ := by rfl

@[simp, grind =]
theorem lreeIter_succ {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ)
    (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreeIter γ L τ approxExp tol₂ Z₀ (n + 1) =
      lreeStep γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ n) := by rfl

/-- Iterate representation of `lreeIter` via `Function.iterate`. -/
theorem lreeIter_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ)
    (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreeIter γ L τ approxExp tol₂ Z₀ n = (lreeStep γ L τ approxExp tol₂)^[n] Z₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lreeIter_succ, ih, Function.iterate_succ_apply']

/-- Low-rank density-matrix sequence $\varrho_n = Z_n Z_n^\dagger \in M_m(\mathbb{C})$ generated
by the LREE integrator. -/
def lreeDensityIter {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ)
    (Z₀ : LowRankMatrix m) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (lreeIter γ L τ approxExp tol₂ Z₀ n).toDensity

/-- Definitional expansion of `lreeDensityIter`. -/
theorem lreeDensityIter_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ)
    (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreeDensityIter γ L τ approxExp tol₂ Z₀ n =
      (lreeIter γ L τ approxExp tol₂ Z₀ n).toDensity := by rfl

@[simp, grind =]
theorem lreeDensityIter_zero {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z₀ : LowRankMatrix m) :
    lreeDensityIter γ L τ approxExp tol₂ Z₀ 0 = Z₀.toDensity := by rfl

/-- Exact one-step FREE propagation $\tilde{\varrho}_{n+1} = \mathrm{freeStep}(H, \gamma, L, \tau,
\varrho_n)$ starting from the $n$-th low-rank density iterate $\varrho_n$. -/
def lreeTildeDensity {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  freeStep H γ L τ (lreeDensityIter γ L τ approxExp tol₂ Z₀ n)

/-- Definitional expansion of `lreeTildeDensity`. -/
theorem lreeTildeDensity_def {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n =
      freeStep H γ L τ (lreeDensityIter γ L τ approxExp tol₂ Z₀ n) := by rfl

/-- Unnormalized compressed Gram density matrix $\hat{\varrho}_{n+1} = \hat{Z}_{n+1}
\hat{Z}_{n+1}^\dagger$ prior to unit-trace normalization. -/
def lreeHatDensity {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ)
    (Z₀ : LowRankMatrix m) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  let Z_n := lreeIter γ L τ approxExp tol₂ Z₀ n
  lreeHatFactor γ L τ approxExp tol₂ Z_n * (lreeHatFactor γ L τ approxExp tol₂ Z_n)ᴴ

/-- Definitional expansion of `lreeHatDensity`. -/
theorem lreeHatDensity_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ)
    (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreeHatDensity γ L τ approxExp tol₂ Z₀ n =
      let Z_n := lreeIter γ L τ approxExp tol₂ Z₀ n
      lreeHatFactor γ L τ approxExp tol₂ Z_n * (lreeHatFactor γ L τ approxExp tol₂ Z_n)ᴴ := by
  rfl

/-- `lreeHatDensity` is always positive semidefinite. -/
theorem posSemidef_lreeHatDensity {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    (lreeHatDensity γ L τ approxExp tol₂ Z₀ n).PosSemidef := by
  rw [lreeHatDensity_def]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- `lreeHatDensity` is always Hermitian. -/
theorem isHermitian_lreeHatDensity {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    (lreeHatDensity γ L τ approxExp tol₂ Z₀ n).IsHermitian :=
  (posSemidef_lreeHatDensity γ L τ approxExp tol₂ Z₀ n).isHermitian

/-- Single-step density perturbation $\vartheta_{n+1} := \tilde{\varrho}_{n+1} -
\hat{\varrho}_{n+1}$ induced jointly by right-endpoint quadrature, approximate matrix
exponentiation, and SVD column compression. -/
def lreePerturbation {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n - lreeHatDensity γ L τ approxExp tol₂ Z₀ n

/-- Definitional expansion of `lreePerturbation`. -/
theorem lreePerturbation_def {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreePerturbation H γ L τ approxExp tol₂ Z₀ n =
      lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n -
        lreeHatDensity γ L τ approxExp tol₂ Z₀ n := by rfl

/-- The single-step LREE perturbation $\vartheta_{n+1}$ is Hermitian for all $H, \gamma, L, \tau$,
`approxExp`, `tol₂`, `Z₀`, and $n$. -/
theorem isHermitian_lreePerturbation {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    (lreePerturbation H γ L τ approxExp tol₂ Z₀ n).IsHermitian := by
  rw [lreePerturbation_def, lreeTildeDensity_def, lreeDensityIter_def]
  exact (isHermitian_freeStep H γ L τ
    (lreeIter γ L τ approxExp tol₂ Z₀ n).isHermitian_toDensity).sub
    (isHermitian_lreeHatDensity γ L τ approxExp tol₂ Z₀ n)

/-- Perturbed FREE decomposition $\hat{\varrho}_{n+1} = \tilde{\varrho}_{n+1} - \vartheta_{n+1}$. -/
theorem lreeHatDensity_eq_sub_perturbation {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    (approxExp : Matrix (Fin m) (Fin m) ℂ) (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreeHatDensity γ L τ approxExp tol₂ Z₀ n =
      lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n -
        lreePerturbation H γ L τ approxExp tol₂ Z₀ n := by
  rw [lreePerturbation_def, sub_sub_cancel]

/-- Exact equivalence between the factor-level normalization $Z_{n+1} = \hat{Z}_{n+1} /
\|\hat{Z}_{n+1}\|_F$ and the density-level trace normalization $\varrho_{n+1} =
\hat{\varrho}_{n+1} / \mathrm{Tr}(\hat{\varrho}_{n+1})$, holding unconditionally for every
$n \in \mathbb{N}$ (including when $\hat{Z}_{n+1} = 0$). -/
theorem lreeDensityIter_succ_eq_inv_trace_smul {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    lreeDensityIter γ L τ approxExp tol₂ Z₀ (n + 1) =
      (lreeHatDensity γ L τ approxExp tol₂ Z₀ n).trace⁻¹ •
        lreeHatDensity γ L τ approxExp tol₂ Z₀ n := by
  rw [lreeDensityIter_def, lreeIter_succ, toDensity_lreeStep, lreeHatDensity_def]
  dsimp only
  set Zhat := lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ n)
  rw [trace_mul_conjTranspose_eq_frobeniusNorm_sq Zhat, Matrix.conjTranspose_smul,
    RCLike.star_def, map_inv₀, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_inv]

/-! ### 2. Positivity, Schatten-1 Stability, and Unit-Trace Preservation -/

/-- Unconditional positive-semidefiniteness of all LREE density iterates $\varrho_n$. -/
theorem posSemidef_lreeDensityIter {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    (lreeDensityIter γ L τ approxExp tol₂ Z₀ n).PosSemidef :=
  (lreeIter γ L τ approxExp tol₂ Z₀ n).posSemidef_toDensity

/-- Unconditional Hermiticity of all LREE density iterates $\varrho_n$. -/
theorem isHermitian_lreeDensityIter {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ) :
    (lreeDensityIter γ L τ approxExp tol₂ Z₀ n).IsHermitian :=
  (posSemidef_lreeDensityIter γ L τ approxExp tol₂ Z₀ n).isHermitian

/-- Exact unit-trace preservation $\mathrm{Tr}(\varrho_{n+1}) = 1$ at step $n + 1$ whenever the
compressed factor $\hat{Z}_{n+1}$ is nonzero. -/
theorem trace_lreeDensityIter_succ_eq_one {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ)
    (hZ : lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ n) ≠ 0) :
    (lreeDensityIter γ L τ approxExp tol₂ Z₀ (n + 1)).trace = 1 := by
  rw [lreeDensityIter_def, lreeIter_succ, toDensity_lreeStep]
  exact (traceNorm_mul_conjTranspose_inv_frobeniusNorm_smul hZ).2

/-- Exact unit Schatten-$1$ norm preservation $\|\varrho_{n+1}\|_1 = 1$ at step $n + 1$ whenever
the compressed factor $\hat{Z}_{n+1}$ is nonzero. -/
theorem traceNorm_lreeDensityIter_succ_eq_one {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) (n : ℕ)
    (hZ : lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ n) ≠ 0) :
    (lreeDensityIter γ L τ approxExp tol₂ Z₀ (n + 1)).traceNorm = 1 := by
  rw [lreeDensityIter_def, lreeIter_succ, toDensity_lreeStep]
  exact (traceNorm_mul_conjTranspose_inv_frobeniusNorm_smul hZ).1

/-- Unconditional Schatten-$1$ stability $\|\varrho_n\|_1 \le 1$ for every $n \in \mathbb{N}$
whenever $\mathrm{Tr}(\varrho_0) = 1$. -/
theorem traceNorm_lreeDensityIter_le_one {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) {Z₀ : LowRankMatrix m} (htr₀ : Z₀.toDensity.trace = 1) (n : ℕ) :
    (lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm ≤ 1 := by
  cases n with
  | zero =>
    rw [lreeDensityIter_zero, Z₀.traceNorm_toDensity_eq_one_of_trace_eq_one htr₀]
  | succ k =>
    by_cases hZ : lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ k) = 0
    · rw [lreeDensityIter_def, lreeIter_succ, toDensity_lreeStep, hZ, smul_zero,
        Matrix.zero_mul, Matrix.traceNorm_zero]
      exact zero_le_one
    · rw [traceNorm_lreeDensityIter_succ_eq_one γ L τ approxExp tol₂ Z₀ k hZ]

private lemma lreeConcatFactor_zero {m K r : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) :
    lreeConcatFactor γ L τ (0 : Matrix (Fin m) (Fin r) ℂ) = 0 := by
  ext i j
  rw [lreeConcatFactor_apply]
  rcases (finProdFinEquiv.symm j) with ⟨b, c⟩
  exact Fin.cases (by simp) (fun k ↦ by simp) b

private lemma colCompressSVD_zero {m q : ℕ} (tol₂ : ℝ) :
    colCompressSVD (0 : Matrix (Fin m) (Fin q) ℂ) tol₂ = 0 := by
  let C := colCompressSVD (0 : Matrix (Fin m) (Fin q) ℂ) tol₂
  have hpsd := posSemidef_sub_colCompressSVD_gram (0 : Matrix (Fin m) (Fin q) ℂ) tol₂
  have hneg : (-(C * Cᴴ)).PosSemidef := by simpa [C] using hpsd
  have hnn : 0 ≤ (-(C * Cᴴ)).trace.re := (RCLike.le_iff_re_im.mp hneg.trace_nonneg).1
  rw [Matrix.trace_neg, Complex.neg_re,
    ← frobeniusNorm_sq_eq_re_trace_mul_conjTranspose] at hnn
  have hsq : frobeniusNorm C ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact frobeniusNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq)

private lemma colCompressSVD_eq_zero_of_eq_zero {m q : ℕ} {X : Matrix (Fin m) (Fin q) ℂ}
    (hX : X = 0) (tol₂ : ℝ) : colCompressSVD X tol₂ = 0 := by
  subst hX
  exact colCompressSVD_zero tol₂

private lemma lreeStep_mat_eq_zero_of_mat_eq_zero {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) {Z : LowRankMatrix m} (hZ : Z.mat = 0) :
    (lreeStep γ L τ approxExp tol₂ Z).mat = 0 := by
  have htilde : lreeTildeFactor γ L τ approxExp Z = 0 := by
    rw [lreeTildeFactor_def, lreeExpFactor_def, hZ, Matrix.mul_zero, lreeConcatFactor_zero]
  have hhat : lreeHatFactor γ L τ approxExp tol₂ Z = 0 :=
    colCompressSVD_eq_zero_of_eq_zero htilde tol₂
  dsimp only [lreeStep]
  rw [hhat, smul_zero]
  rfl

private lemma lreeIter_mat_eq_zero_of_ge {m K : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (approxExp : Matrix (Fin m) (Fin m) ℂ)
    (tol₂ : ℝ) (Z₀ : LowRankMatrix m) {k n : ℕ}
    (hk : (lreeIter γ L τ approxExp tol₂ Z₀ k).mat = 0) (hkn : k ≤ n) :
    (lreeIter γ L τ approxExp tol₂ Z₀ n).mat = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [Nat.add_succ, lreeIter_succ]
    exact lreeStep_mat_eq_zero_of_mat_eq_zero γ L τ approxExp tol₂ ih

end LREESchemeAndEquivalence

/-! ### 3. Single-Step Schatten-1 Perturbation Estimate -/

section SingleStepPerturbation

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma traceNorm_sum_le_fin {ι m q : Type*} [Fintype m] [Fintype q]
    (s : Finset ι) (f : ι → Matrix m q ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Matrix-exponential error amplification constant $c_2 := (1 + T C_1) C_3$ in the single-step
and global LREE error estimates. -/
def lreeExpConst {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (T C₃ : ℝ) : ℝ :=
  (1 + T * jumpTraceNormConst γ L) * C₃

/-- Definitional expansion of `lreeExpConst`. -/
theorem lreeExpConst_def {m K : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (T C₃ : ℝ) :
    lreeExpConst γ L T C₃ = (1 + T * jumpTraceNormConst γ L) * C₃ := by rfl

/-- Nonnegativity of $c_2 = \mathrm{lreeExpConst}(\gamma, L, T, C_3)$ for $\gamma_k \ge 0$,
$T \ge 0$, and $C_3 \ge 0$. -/
theorem lreeExpConst_nonneg {m K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) {T C₃ : ℝ} (hT : 0 ≤ T) (hC₃ : 0 ≤ C₃) :
    0 ≤ lreeExpConst γ L T C₃ := by
  have hC₁ := jumpTraceNormConst_nonneg hγ L
  rw [lreeExpConst_def]
  positivity

/-- Strict positivity of $c_2 = \mathrm{lreeExpConst}(\gamma, L, T, C_3)$ for $\gamma_k \ge 0$,
$T \ge 0$, and $C_3 > 0$. -/
theorem lreeExpConst_pos {m K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) {T C₃ : ℝ} (hT : 0 ≤ T) (hC₃ : 0 < C₃) :
    0 < lreeExpConst γ L T C₃ := by
  have hC₁ := jumpTraceNormConst_nonneg hγ L
  rw [lreeExpConst_def]
  positivity

/-- General step-size Schatten-$1$ bound on the single-step LREE perturbation $\vartheta_{n+1}$:
for Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$, initial low-rank factor $Z_0$ with
$\mathrm{Tr}(Z_0 Z_0^\dagger) = 1$, $0 \le \tau \le T$, $C_3 \ge 0$, $\mathrm{tol}_1 \ge 0$,
$\mathrm{tol}_2 \ge 0$, and any approximate exponential `approxExp` satisfying
$\|\mathrm{e}^{\tau A}\sigma\mathrm{e}^{\tau A^\dagger} -
\mathfrak{e}^{\tau A}\sigma(\mathfrak{e}^{\tau A})^\dagger\|_1 \le C_3\,\mathrm{tol}_1\,
\|\sigma\|_1$ for all $\sigma \in M_m(\mathbb{C})$, every step $n \in \mathbb{N}$ satisfies
$\|\vartheta_{n+1}\|_1 \le C_1 C_2 \tau^2 + c_2\,\mathrm{tol}_1 + \mathrm{tol}_2$. -/
theorem traceNorm_lreePerturbation_le_of_step_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {Z₀ : LowRankMatrix m} (htr₀ : Z₀.toDensity.trace = 1)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ tol₁ tol₂ : ℝ} (hC₃ : 0 ≤ C₃) (htol₁ : 0 ≤ tol₁) (htol₂ : 0 ≤ tol₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    (n : ℕ) :
    (lreePerturbation H γ L τ approxExp tol₂ Z₀ n).traceNorm ≤
      jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 +
        lreeExpConst γ L T C₃ * tol₁ + tol₂ := by
  let A := effGen H γ L
  let Z_n := lreeIter γ L τ approxExp tol₂ Z₀ n
  let ϱ_n := lreeDensityIter γ L τ approxExp tol₂ Z₀ n
  have hϱ_herm : ϱ_n.IsHermitian := isHermitian_lreeDensityIter γ L τ approxExp tol₂ Z₀ n
  have hϱ_tn : ϱ_n.traceNorm ≤ 1 := traceNorm_lreeDensityIter_le_one γ L τ approxExp tol₂ htr₀ n
  let E_ex := NormedSpace.exp (τ • A) * ϱ_n * (NormedSpace.exp (τ • A))ᴴ
  let E_ap := approxExp * ϱ_n * approxExpᴴ
  let ϕ : Matrix (Fin m) (Fin m) ℂ :=
    E_ex + ∑ k : Fin K, ((τ : ℂ) * (γ k : ℂ)) • (L k * E_ex * (L k)ᴴ)
  let φ : Matrix (Fin m) (Fin m) ℂ :=
    E_ap + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * E_ap * (L k)ᴴ)
  have h1 : (lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n - ϕ).traceNorm ≤
      jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 := by
    have hq := traceNorm_freeStep_sub_quadrature_le hH hγ L hϱ_herm hτ
    have hcoeff_nn : 0 ≤ jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 :=
      mul_nonneg (mul_nonneg (jumpTraceNormConst_nonneg hγ L)
        (effGenTraceNormConst_nonneg H γ L)) (sq_nonneg τ)
    rw [lreeTildeDensity_def]
    exact hq.trans ((mul_le_mul_of_nonneg_left hϱ_tn hcoeff_nn).trans_eq (mul_one _))
  let υ : Matrix (Fin m) (Fin m) ℂ := E_ex - E_ap
  have hυ_le : υ.traceNorm ≤ C₃ * tol₁ :=
    (hApprox ϱ_n).trans ((mul_le_mul_of_nonneg_left hϱ_tn (mul_nonneg hC₃ htol₁)).trans_eq
      (mul_one _))
  have hϕφ_eq : ϕ - φ = υ + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * υ * (L k)ᴴ) := by
    dsimp only [ϕ, φ, υ]
    have hsum_τ : (∑ k : Fin K, ((τ : ℂ) * (γ k : ℂ)) • (L k * E_ex * (L k)ᴴ)) =
        (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * E_ex * (L k)ᴴ) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (smul_smul (τ : ℂ) (γ k : ℂ) _).symm
    rw [hsum_τ]
    have hdiff_sum :
        (∑ k : Fin K, (γ k : ℂ) • (L k * E_ex * (L k)ᴴ)) -
          (∑ k : Fin K, (γ k : ℂ) • (L k * E_ap * (L k)ᴴ)) =
        ∑ k : Fin K, (γ k : ℂ) • (L k * (E_ex - E_ap) * (L k)ᴴ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
    calc (E_ex + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * E_ex * (L k)ᴴ)) -
            (E_ap + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * E_ap * (L k)ᴴ))
        = (E_ex - E_ap) + ((τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * E_ex * (L k)ᴴ) -
            (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * E_ap * (L k)ᴴ)) := by abel
      _ = (E_ex - E_ap) + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * (E_ex - E_ap) * (L k)ᴴ) := by
          rw [← smul_sub, hdiff_sum]
  have h2 : (ϕ - φ).traceNorm ≤ lreeExpConst γ L T C₃ * tol₁ := by
    rw [hϕφ_eq]
    have hdiss : (∑ k : Fin K, (γ k : ℂ) • (L k * υ * (L k)ᴴ)).traceNorm ≤
        jumpTraceNormConst γ L * υ.traceNorm := by
      calc (∑ k : Fin K, (γ k : ℂ) • (L k * υ * (L k)ᴴ)).traceNorm
          ≤ ∑ k : Fin K, ((γ k : ℂ) • (L k * υ * (L k)ᴴ)).traceNorm :=
            traceNorm_sum_le_fin Finset.univ _
        _ ≤ ∑ k : Fin K, (γ k * (L k).traceNorm ^ 2) * υ.traceNorm := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Matrix.traceNorm_smul, Complex.norm_of_nonneg (hγ k)]
            calc γ k * (L k * υ * (L k)ᴴ).traceNorm
                ≤ γ k * ((L k).traceNorm ^ 2 * υ.traceNorm) :=
                  mul_le_mul_of_nonneg_left (traceNorm_conj_le (L k) υ) (hγ k)
              _ = (γ k * (L k).traceNorm ^ 2) * υ.traceNorm := by ring
        _ = jumpTraceNormConst γ L * υ.traceNorm := by
            rw [← Finset.sum_mul, jumpTraceNormConst_def]
    have hC₁_nn := jumpTraceNormConst_nonneg hγ L
    have hT : 0 ≤ T := hτ.trans hτT
    calc (υ + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * υ * (L k)ᴴ)).traceNorm
        ≤ υ.traceNorm + ((τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * υ * (L k)ᴴ)).traceNorm :=
          Matrix.traceNorm_add_le _ _
      _ = υ.traceNorm + τ * (∑ k : Fin K, (γ k : ℂ) • (L k * υ * (L k)ᴴ)).traceNorm := by
          rw [Matrix.traceNorm_smul, Complex.norm_of_nonneg hτ]
      _ ≤ υ.traceNorm + τ * (jumpTraceNormConst γ L * υ.traceNorm) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiss hτ)
      _ = (1 + τ * jumpTraceNormConst γ L) * υ.traceNorm := by ring
      _ ≤ (1 + T * jumpTraceNormConst γ L) * (C₃ * tol₁) :=
          mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right hτT hC₁_nn)) hυ_le
            υ.traceNorm_nonneg (by positivity)
      _ = lreeExpConst γ L T C₃ * tol₁ := by rw [lreeExpConst_def]; ring
  have hφ_gram : φ = lreeTildeFactor γ L τ approxExp Z_n *
      (lreeTildeFactor γ L τ approxExp Z_n)ᴴ := by
    have hVV : lreeExpFactor approxExp Z_n * (lreeExpFactor approxExp Z_n)ᴴ = E_ap := by
      dsimp only [E_ap, ϱ_n, Z_n]
      rw [lreeExpFactor_def, lreeDensityIter_def, LowRankMatrix.toDensity_def]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [lreeTildeFactor_def, lreeConcatFactor_mul_conjTranspose γ L τ _ hγ hτ, hVV]
  have h3 : (φ - lreeHatDensity γ L τ approxExp tol₂ Z₀ n).traceNorm ≤ tol₂ := by
    rw [hφ_gram, lreeHatDensity_def]
    dsimp only
    rw [lreeHatFactor_def]
    exact traceNorm_sub_colCompressSVD_gram_le (lreeTildeFactor γ L τ approxExp Z_n) htol₂
  have hsplit : lreePerturbation H γ L τ approxExp tol₂ Z₀ n =
      (lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n - ϕ) + (ϕ - φ) +
        (φ - lreeHatDensity γ L τ approxExp tol₂ Z₀ n) := by
    rw [lreePerturbation_def]; abel
  rw [hsplit]
  calc ((lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n - ϕ) + (ϕ - φ) +
          (φ - lreeHatDensity γ L τ approxExp tol₂ Z₀ n)).traceNorm
      ≤ ((lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n - ϕ) + (ϕ - φ)).traceNorm +
          (φ - lreeHatDensity γ L τ approxExp tol₂ Z₀ n).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ ((lreeTildeDensity H γ L τ approxExp tol₂ Z₀ n - ϕ).traceNorm + (ϕ - φ).traceNorm) +
          (φ - lreeHatDensity γ L τ approxExp tol₂ Z₀ n).traceNorm :=
        add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- Single-step Schatten-$1$ perturbation bound on a uniform grid $\tau = T / N$: for $T > 0$,
$N > 0$, Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$, $\mathrm{Tr}(\varrho_0) = 1$,
$C_3 > 0$, $\mathrm{tol}_1 > 0$, $\mathrm{tol}_2 > 0$, and every $n \in \mathbb{N}$,
$\|\vartheta_{n+1}\|_1 \le C_1 C_2 \tau^2 + c_2\,\mathrm{tol}_1 + \mathrm{tol}_2$. -/
theorem traceNorm_lreePerturbation_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {Z₀ : LowRankMatrix m} (htr₀ : Z₀.toDensity.trace = 1)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : τ = T / (N : ℝ))
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ tol₁ tol₂ : ℝ} (hC₃ : 0 < C₃) (htol₁ : 0 < tol₁) (htol₂ : 0 < tol₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    (n : ℕ) :
    (lreePerturbation H γ L τ approxExp tol₂ Z₀ n).traceNorm ≤
      jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 +
        lreeExpConst γ L T C₃ * tol₁ + tol₂ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ τ := hτ ▸ div_nonneg hT.le hN_pos.le
  have hτ_le_T : τ ≤ T := hτ ▸ div_le_self hT.le (by exact_mod_cast Nat.succ_le_of_lt hN)
  exact traceNorm_lreePerturbation_le_of_step_le hH hγ L htr₀ hτ_nn hτ_le_T
    hC₃.le htol₁.le htol₂.le hApprox n

/-- Uniform existence formulation of the single-step LREE perturbation bound: there exists a
strictly positive constant $c_2 > 0$ depending only on $C_1, C_3, T$ (and independent of $N$,
$\tau$, $n$, $\mathrm{tol}_1$, $\mathrm{tol}_2$, and $Z_0$) such that
$\|\vartheta_{n+1}\|_1 \le C_1 C_2 \tau^2 + c_2\,\mathrm{tol}_1 + \mathrm{tol}_2$. -/
theorem exists_pos_const_traceNorm_lreePerturbation_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {T C₃ : ℝ} (hT : 0 < T) (hC₃ : 0 < C₃) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ ⦃N : ℕ⦄, 0 < N →
      ∀ ⦃Z₀ : LowRankMatrix m⦄, Z₀.toDensity.trace = 1 →
      ∀ ⦃approxExp : Matrix (Fin m) (Fin m) ℂ⦄ ⦃tol₁ tol₂ : ℝ⦄, 0 < tol₁ → 0 < tol₂ →
        (∀ σ : Matrix (Fin m) (Fin m) ℂ,
          (NormedSpace.exp ((T / (N : ℝ)) • effGen H γ L) * σ *
              (NormedSpace.exp ((T / (N : ℝ)) • effGen H γ L))ᴴ -
            approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm) →
      ∀ n : ℕ,
        (lreePerturbation H γ L (T / (N : ℝ)) approxExp tol₂ Z₀ n).traceNorm ≤
          jumpTraceNormConst γ L * effGenTraceNormConst H γ L * (T / (N : ℝ)) ^ 2 +
            c₂ * tol₁ + tol₂ :=
  ⟨lreeExpConst γ L T C₃, lreeExpConst_pos hγ L hT.le hC₃,
    fun _ hN _ htr₀ _ _ _ htol₁ htol₂ hApprox n ↦
      traceNorm_lreePerturbation_le hH hγ L htr₀ hT hN rfl hC₃ htol₁ htol₂ hApprox n⟩

/-- Automatic non-vanishing of all compressed LREE factors and unconditional preservation of unit
trace and unit Schatten-$1$ norm whenever the single-step perturbation bound satisfies
$C_1 C_2 \tau^2 + c_2\,\mathrm{tol}_1 + \mathrm{tol}_2 < 1$. -/
theorem trace_and_traceNorm_lreeDensityIter_eq_one_of_lt_one {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {Z₀ : LowRankMatrix m} (htr₀ : Z₀.toDensity.trace = 1)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ tol₁ tol₂ : ℝ} (hC₃ : 0 ≤ C₃) (htol₁ : 0 ≤ tol₁) (htol₂ : 0 ≤ tol₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    (hSmall :
      jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 +
        lreeExpConst γ L T C₃ * tol₁ + tol₂ < 1)
    (n : ℕ) :
    lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ n) ≠ 0 ∧
      (lreeDensityIter γ L τ approxExp tol₂ Z₀ n).trace = 1 ∧
      (lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm = 1 := by
  have htr_tn : ∀ k : ℕ,
      (lreeDensityIter γ L τ approxExp tol₂ Z₀ k).trace = 1 ∧
        (lreeDensityIter γ L τ approxExp tol₂ Z₀ k).traceNorm = 1 := by
    intro k
    induction k with
    | zero =>
      exact ⟨htr₀, Z₀.traceNorm_toDensity_eq_one_of_trace_eq_one htr₀⟩
    | succ j ih =>
      have hZ_ne :
          lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ j) ≠ 0 := by
        intro hZ0
        have hhat0 : lreeHatDensity γ L τ approxExp tol₂ Z₀ j = 0 := by
          rw [lreeHatDensity_def]; dsimp only; rw [hZ0, Matrix.zero_mul]
        have hpert_tr : (lreePerturbation H γ L τ approxExp tol₂ Z₀ j).trace = 1 := by
          rw [lreePerturbation_def, hhat0, sub_zero, lreeTildeDensity_def,
            trace_freeStep hH γ L hτ, ih.1]
        have hge1 : (1 : ℝ) ≤ (lreePerturbation H γ L τ approxExp tol₂ Z₀ j).traceNorm := by
          have hle := Matrix.norm_trace_le_traceNorm
            (lreePerturbation H γ L τ approxExp tol₂ Z₀ j)
          rwa [hpert_tr, norm_one] at hle
        have hle := traceNorm_lreePerturbation_le_of_step_le hH hγ L htr₀ hτ hτT
          hC₃ htol₁ htol₂ hApprox j
        linarith
      exact ⟨trace_lreeDensityIter_succ_eq_one γ L τ approxExp tol₂ Z₀ j hZ_ne,
        traceNorm_lreeDensityIter_succ_eq_one γ L τ approxExp tol₂ Z₀ j hZ_ne⟩
  refine ⟨?_, htr_tn n⟩
  intro hZ0
  have hhat0 : lreeHatDensity γ L τ approxExp tol₂ Z₀ n = 0 := by
    rw [lreeHatDensity_def]; dsimp only; rw [hZ0, Matrix.zero_mul]
  have hpert_tr : (lreePerturbation H γ L τ approxExp tol₂ Z₀ n).trace = 1 := by
    rw [lreePerturbation_def, hhat0, sub_zero, lreeTildeDensity_def,
      trace_freeStep hH γ L hτ, (htr_tn n).1]
  have hge1 : (1 : ℝ) ≤ (lreePerturbation H γ L τ approxExp tol₂ Z₀ n).traceNorm := by
    have hle := Matrix.norm_trace_le_traceNorm (lreePerturbation H γ L τ approxExp tol₂ Z₀ n)
    rwa [hpert_tr, norm_one] at hle
  have hle := traceNorm_lreePerturbation_le_of_step_le hH hγ L htr₀ hτ hτT
    hC₃ htol₁ htol₂ hApprox n
  linarith

/-- Non-vanishing of `lreeHatFactor` and preservation of unit trace and unit Schatten-$1$ norm on
a uniform grid $\tau = T / N$ whenever $C_1 C_2 \tau^2 + c_2\,\mathrm{tol}_1 + \mathrm{tol}_2 <
1$. -/
theorem lreeHatFactor_ne_zero_of_perturbation_lt_one {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {Z₀ : LowRankMatrix m} (htr₀ : Z₀.toDensity.trace = 1)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : τ = T / (N : ℝ))
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ tol₁ tol₂ : ℝ} (hC₃ : 0 < C₃) (htol₁ : 0 < tol₁) (htol₂ : 0 < tol₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    (hSmall :
      jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 +
        lreeExpConst γ L T C₃ * tol₁ + tol₂ < 1)
    (n : ℕ) :
    lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ n) ≠ 0 ∧
      (lreeDensityIter γ L τ approxExp tol₂ Z₀ n).trace = 1 ∧
      (lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ τ := hτ ▸ div_nonneg hT.le hN_pos.le
  have hτ_le_T : τ ≤ T := hτ ▸ div_le_self hT.le (by exact_mod_cast Nat.succ_le_of_lt hN)
  exact trace_and_traceNorm_lreeDensityIter_eq_one_of_lt_one hH hγ L htr₀ hτ_nn hτ_le_T
    hC₃.le htol₁.le htol₂.le hApprox hSmall n

end SingleStepPerturbation

/-! ### 4. Global First-Order Schatten-1 Error Estimate for the LREE Integrator -/

section GlobalLREEError

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Combined time-discretization error constant
$\tilde{c}_1 := c_1 + 2 C_1 C_2 = \mathrm{freeErrorConst}(H, \gamma, L, T) + 2 C_1 C_2$
for the Low-Rank Exponential Euler integrator on $[0, T]$. -/
def lreeTotalConst {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (T : ℝ) : ℝ :=
  freeErrorConst H γ L T + 2 * jumpTraceNormConst γ L * effGenTraceNormConst H γ L

/-- Definitional expansion of `lreeTotalConst`. -/
theorem lreeTotalConst_def {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (T : ℝ) :
    lreeTotalConst H γ L T =
      freeErrorConst H γ L T + 2 * jumpTraceNormConst γ L * effGenTraceNormConst H γ L := by rfl

/-- Nonnegativity of $\tilde{c}_1 = \mathrm{lreeTotalConst}(H, \gamma, L, T)$ for $\gamma_k \ge 0$
and $T \ge 0$. -/
theorem lreeTotalConst_nonneg {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ lreeTotalConst H γ L T := by
  have hc₁ := freeErrorConst_nonneg H hγ L hT
  have hC₁ := jumpTraceNormConst_nonneg hγ L
  have hC₂ := effGenTraceNormConst_nonneg H γ L
  rw [lreeTotalConst_def]
  positivity

/-- Strict positivity of $\tilde{c}_1 = \mathrm{lreeTotalConst}(H, \gamma, L, T)$ whenever
$\gamma_k \ge 0$, $C_1 > 0$, and $T \ge 0$. -/
theorem lreeTotalConst_pos {m K : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (hC₁ : 0 < jumpTraceNormConst γ L) {T : ℝ} (hT : 0 ≤ T) :
    0 < lreeTotalConst H γ L T := by
  have hc₁ := freeErrorConst_pos H L hC₁ hT
  have hC₁_nn := jumpTraceNormConst_nonneg hγ L
  have hC₂ := effGenTraceNormConst_nonneg H γ L
  rw [lreeTotalConst_def]
  positivity

/-- Whenever $H$ is Hermitian, $\gamma_k \ge 0$ for all $k$, and $C_1 > 0$, the effective-generator
Schatten-$1$ constant $C_2 = \|\mathrm{effGen}(H, \gamma, L)\|_1$ is strictly positive. -/
theorem effGenTraceNormConst_pos_of_jumpTraceNormConst_pos {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (hC₁ : 0 < jumpTraceNormConst γ L) :
    0 < effGenTraceNormConst H γ L := by
  rw [effGenTraceNormConst_def, Matrix.traceNorm_pos_iff_ne_zero]
  intro hA0
  have hsum_pos : ∃ k : Fin K, 0 < γ k * (L k).traceNorm ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hle : jumpTraceNormConst γ L ≤ 0 := by
      rw [jumpTraceNormConst_def]
      exact Finset.sum_nonpos fun k _ ↦ hnot k
    linarith
  obtain ⟨k₀, hk₀⟩ := hsum_pos
  have hLk_ne : L k₀ ≠ 0 := by
    intro h0
    rw [h0, Matrix.traceNorm_zero] at hk₀
    norm_num at hk₀
  have hγk_pos : 0 < γ k₀ := by
    by_contra hle
    have hle' : γ k₀ ≤ 0 := not_lt.mp hle
    have hnp : γ k₀ * (L k₀).traceNorm ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle' (sq_nonneg _)
    linarith
  have hdiss : ∑ k : Fin K, (γ k : ℂ) • ((L k)ᴴ * L k) = 0 := by
    have hAA := effGen_add_conjTranspose hH γ L
    rw [hA0, Matrix.conjTranspose_zero, add_zero] at hAA
    exact neg_eq_zero.mp hAA.symm
  have htr_re : (∑ k : Fin K, (γ k : ℂ) • ((L k)ᴴ * L k)).trace.re =
      ∑ k : Fin K, γ k * frobeniusNorm (L k) ^ 2 := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.trace_smul, Matrix.trace_mul_comm ((L k)ᴴ) (L k),
      trace_mul_conjTranspose_eq_frobeniusNorm_sq, smul_eq_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hzero_sum : ∑ k : Fin K, γ k * frobeniusNorm (L k) ^ 2 = 0 := by
    rw [← htr_re, hdiss, Matrix.trace_zero, Complex.zero_re]
  have hfrob_pos : 0 < frobeniusNorm (L k₀) := frobeniusNorm_pos_iff_ne_zero.mpr hLk_ne
  have hterm_pos : 0 < γ k₀ * frobeniusNorm (L k₀) ^ 2 := by positivity
  have hsingle_le : γ k₀ * frobeniusNorm (L k₀) ^ 2 ≤
      ∑ k : Fin K, γ k * frobeniusNorm (L k) ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin K ↦ γ k * frobeniusNorm (L k) ^ 2)
      (fun k _ ↦ mul_nonneg (hγ k) (sq_nonneg _)) (Finset.mem_univ k₀)
  linarith

/-- Stability of the FREE iterates with respect to initial-value perturbations: for Hermitian $H$,
nonnegative decay rates $\gamma_k \ge 0$, Hermitian initial matrices $\rho_0, \sigma_0$, and
$\tau \ge 0$, every step $n \in \mathbb{N}$ satisfies
$\|\mathrm{freeIter}(\rho_0, n) - \mathrm{freeIter}(\sigma_0, n)\|_1 \le
\|\rho_0 - \sigma_0\|_1$. -/
theorem traceNorm_freeIter_sub_freeIter_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {ρ₀ σ₀ : Matrix (Fin m) (Fin m) ℂ} (hρ₀ : ρ₀.IsHermitian) (hσ₀ : σ₀.IsHermitian) (n : ℕ) :
    (freeIter H γ L τ ρ₀ n - freeIter H γ L τ σ₀ n).traceNorm ≤ (ρ₀ - σ₀).traceNorm := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [freeIter_succ, freeIter_succ, ← freeStep_sub]
    have hdiff_herm : (freeIter H γ L τ ρ₀ k - freeIter H γ L τ σ₀ k).IsHermitian :=
      (isHermitian_freeIter H γ L τ hρ₀ k).sub (isHermitian_freeIter H γ L τ hσ₀ k)
    exact (traceNorm_freeStep_le hH hγ L hdiff_herm hτ).trans ih

/-- Unconditional Schatten-$1$ bound between the FREE iterates $\check{\rho}_n$ and LREE density
iterates $\varrho_n$ sharing the same unit-trace low-rank initial state
$\varrho_0 = Z_0 Z_0^\dagger$: for Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$,
$0 \le \tau \le T$, $C_3 \ge 0$, $\mathrm{tol}_1 \ge 0$, $\mathrm{tol}_2 \ge 0$, and `hApprox`,
every step $n \in \mathbb{N}$ satisfies
$\|\check{\rho}_n - \varrho_n\|_1 \le 2 n (C_1 C_2 \tau^2 + c_2\,\mathrm{tol}_1 + \mathrm{tol}_2)$
without any smallness restriction on $\tau$, $\mathrm{tol}_1$, or $\mathrm{tol}_2$. -/
theorem traceNorm_freeIter_sub_lreeDensityIter_of_step_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {Z₀ : LowRankMatrix m} (htr₀ : Z₀.toDensity.trace = 1)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ tol₁ tol₂ : ℝ} (hC₃ : 0 ≤ C₃) (htol₁ : 0 ≤ tol₁) (htol₂ : 0 ≤ tol₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    (n : ℕ) :
    (freeIter H γ L τ Z₀.toDensity n -
      lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm ≤
      2 * (n : ℝ) * (jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 +
        lreeExpConst γ L T C₃ * tol₁ + tol₂) := by
  classical
  set B := jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 +
    lreeExpConst γ L T C₃ * tol₁ + tol₂
  by_cases hAll : ∀ k < n,
      lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ k) ≠ 0
  · have htr_all : ∀ k ≤ n,
        (lreeDensityIter γ L τ approxExp tol₂ Z₀ k).trace = 1 ∧
          (lreeDensityIter γ L τ approxExp tol₂ Z₀ k).traceNorm = 1 := by
      intro k hk
      cases k with
      | zero => exact ⟨htr₀, Z₀.traceNorm_toDensity_eq_one_of_trace_eq_one htr₀⟩
      | succ j =>
        have hj : j < n := Nat.lt_of_succ_le hk
        exact ⟨trace_lreeDensityIter_succ_eq_one γ L τ approxExp tol₂ Z₀ j (hAll j hj),
          traceNorm_lreeDensityIter_succ_eq_one γ L τ approxExp tol₂ Z₀ j (hAll j hj)⟩
    have hind : ∀ k ≤ n,
        (freeIter H γ L τ Z₀.toDensity k -
          lreeDensityIter γ L τ approxExp tol₂ Z₀ k).traceNorm ≤ 2 * (k : ℝ) * B := by
      intro k hk
      induction k with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < n := Nat.lt_of_succ_le hk
        have hj_le : j ≤ n := hj_lt.le
        have hZ_ne := hAll j hj_lt
        let ρcheck_j := freeIter H γ L τ Z₀.toDensity j
        let ϱ_j := lreeDensityIter γ L τ approxExp tol₂ Z₀ j
        let ϱtilde := lreeTildeDensity H γ L τ approxExp tol₂ Z₀ j
        let ϱhat := lreeHatDensity γ L τ approxExp tol₂ Z₀ j
        let ϑ := lreePerturbation H γ L τ approxExp tol₂ Z₀ j
        let ϱ_succ := lreeDensityIter γ L τ approxExp tol₂ Z₀ (j + 1)
        have h1 : (freeIter H γ L τ Z₀.toDensity (j + 1) - ϱtilde).traceNorm ≤
            (ρcheck_j - ϱ_j).traceNorm := by
          dsimp only [ϱtilde, ρcheck_j, ϱ_j]
          rw [freeIter_succ, lreeTildeDensity_def, ← freeStep_sub]
          have hherm : (freeIter H γ L τ Z₀.toDensity j -
              lreeDensityIter γ L τ approxExp tol₂ Z₀ j).IsHermitian :=
            (isHermitian_freeIter H γ L τ Z₀.isHermitian_toDensity j).sub
              (isHermitian_lreeDensityIter γ L τ approxExp tol₂ Z₀ j)
          exact traceNorm_freeStep_le hH hγ L hherm hτ
        have h2 : ϑ.traceNorm ≤ B :=
          traceNorm_lreePerturbation_le_of_step_le hH hγ L htr₀ hτ hτT hC₃ htol₁ htol₂ hApprox j
        have hhat_tr_ne : ϱhat.trace ≠ 0 := by
          dsimp only [ϱhat]
          rw [lreeHatDensity_def]
          dsimp only
          rw [trace_mul_conjTranspose_eq_frobeniusNorm_sq, ← Complex.ofReal_pow,
            Complex.ofReal_ne_zero]
          exact pow_ne_zero 2 (frobeniusNorm_pos_iff_ne_zero.mpr hZ_ne).ne'
        have hhat_eq_smul : ϱhat = ϱhat.trace • ϱ_succ := by
          dsimp only [ϱ_succ, ϱhat]
          rw [lreeDensityIter_succ_eq_inv_trace_smul, smul_smul, mul_inv_cancel₀ hhat_tr_ne,
            one_smul]
        have htr_diff : ϱhat.trace - 1 = -ϑ.trace := by
          have hsub : ϱhat = ϱtilde - ϑ :=
            lreeHatDensity_eq_sub_perturbation H γ L τ approxExp tol₂ Z₀ j
          have htilde_tr : ϱtilde.trace = 1 := by
            dsimp only [ϱtilde]
            rw [lreeTildeDensity_def, trace_freeStep hH γ L hτ, (htr_all j hj_le).1]
          rw [hsub, Matrix.trace_sub, htilde_tr]
          ring
        have h3 : (ϱhat - ϱ_succ).traceNorm ≤ B := by
          have hsub_smul : ϱhat - ϱ_succ = (-ϑ.trace) • ϱ_succ := by
            calc ϱhat - ϱ_succ = ϱhat.trace • ϱ_succ - (1 : ℂ) • ϱ_succ := by
                  rw [← hhat_eq_smul, one_smul]
              _ = (ϱhat.trace - 1) • ϱ_succ := (sub_smul _ _ _).symm
              _ = (-ϑ.trace) • ϱ_succ := by rw [htr_diff]
          rw [hsub_smul, Matrix.traceNorm_smul, norm_neg, (htr_all (j + 1) hk).2, mul_one]
          exact (Matrix.norm_trace_le_traceNorm ϑ).trans h2
        have hdecomp : freeIter H γ L τ Z₀.toDensity (j + 1) - ϱ_succ =
            (freeIter H γ L τ Z₀.toDensity (j + 1) - ϱtilde) + ϑ + (ϱhat - ϱ_succ) := by
          dsimp only [ϑ]
          rw [lreePerturbation_def]
          abel
        rw [hdecomp]
        calc ((freeIter H γ L τ Z₀.toDensity (j + 1) - ϱtilde) + ϑ + (ϱhat - ϱ_succ)).traceNorm
            ≤ ((freeIter H γ L τ Z₀.toDensity (j + 1) - ϱtilde) + ϑ).traceNorm +
                (ϱhat - ϱ_succ).traceNorm := Matrix.traceNorm_add_le _ _
          _ ≤ ((freeIter H γ L τ Z₀.toDensity (j + 1) - ϱtilde).traceNorm + ϑ.traceNorm) +
                (ϱhat - ϱ_succ).traceNorm := add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
          _ ≤ (2 * (j : ℝ) * B + B) + B := add_le_add (add_le_add (h1.trans (ih hj_le)) h2) h3
          _ = 2 * ((j + 1 : ℕ) : ℝ) * B := by push_cast; ring
    exact hind n le_rfl
  · push Not at hAll
    let k₀ := Nat.find hAll
    have hk₀_spec := Nat.find_spec hAll
    have hk₀_lt : k₀ < n := hk₀_spec.1
    have hk₀_zero : lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ k₀) = 0 :=
      hk₀_spec.2
    have htr_k₀ : (lreeDensityIter γ L τ approxExp tol₂ Z₀ k₀).trace = 1 := by
      rcases eq_zero_or_pos k₀ with hk₀_eq | hk₀_pos
      · rw [hk₀_eq, lreeDensityIter_zero]; exact htr₀
      · obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
        have hj_lt_k₀ : j < k₀ := by omega
        have hj_lt_n : j < n := hj_lt_k₀.trans hk₀_lt
        have hj_ne :
            lreeHatFactor γ L τ approxExp tol₂ (lreeIter γ L τ approxExp tol₂ Z₀ j) ≠ 0 := by
          intro hj0
          exact Nat.find_min hAll hj_lt_k₀ ⟨hj_lt_n, hj0⟩
        rw [hj_eq]
        exact trace_lreeDensityIter_succ_eq_one γ L τ approxExp tol₂ Z₀ j hj_ne
    have hhat0 : lreeHatDensity γ L τ approxExp tol₂ Z₀ k₀ = 0 := by
      rw [lreeHatDensity_def]; dsimp only; rw [hk₀_zero, Matrix.zero_mul]
    have hpert_tr : (lreePerturbation H γ L τ approxExp tol₂ Z₀ k₀).trace = 1 := by
      rw [lreePerturbation_def, hhat0, sub_zero, lreeTildeDensity_def,
        trace_freeStep hH γ L hτ, htr_k₀]
    have hB_ge_one : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ (lreePerturbation H γ L τ approxExp tol₂ Z₀ k₀).traceNorm := by
        have hle := Matrix.norm_trace_le_traceNorm
          (lreePerturbation H γ L τ approxExp tol₂ Z₀ k₀)
        rwa [hpert_tr, norm_one] at hle
      exact h1.trans
        (traceNorm_lreePerturbation_le_of_step_le hH hγ L htr₀ hτ hτT hC₃ htol₁ htol₂ hApprox k₀)
    have hmat_succ_zero : (lreeIter γ L τ approxExp tol₂ Z₀ (k₀ + 1)).mat = 0 := by
      rw [lreeIter_succ]
      dsimp only [lreeStep]
      rw [hk₀_zero, smul_zero]
      rfl
    have hmat_n_zero : (lreeIter γ L τ approxExp tol₂ Z₀ n).mat = 0 :=
      lreeIter_mat_eq_zero_of_ge γ L τ approxExp tol₂ Z₀ hmat_succ_zero hk₀_lt
    have hϱ_n_zero : lreeDensityIter γ L τ approxExp tol₂ Z₀ n = 0 := by
      rw [lreeDensityIter_def, LowRankMatrix.toDensity_def, hmat_n_zero, Matrix.zero_mul]
    have hfree_psd : (freeIter H γ L τ Z₀.toDensity n).PosSemidef :=
      posSemidef_freeIter_of_nonneg H hγ L hτ Z₀.posSemidef_toDensity n
    have hfree_tr : (freeIter H γ L τ Z₀.toDensity n).trace = 1 :=
      (trace_freeIter_real hH γ L τ Z₀.toDensity n).trans htr₀
    have hfree_tn : (freeIter H γ L τ Z₀.toDensity n).traceNorm = 1 := by
      rw [hfree_psd.traceNorm_eq_re_trace, RCLike.re_to_complex, hfree_tr, Complex.one_re]
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [hϱ_n_zero, sub_zero, hfree_tn]
    nlinarith

/-- Global Schatten-$1$ error bound of the LREE integrator with nonnegative error tolerances
($\delta \ge 0$, $C_3 \ge 0$, $\varepsilon_1 \ge 0$, $\varepsilon_2 \ge 0$, covering exact
initial factorizations $\delta = 0$ and exact matrix exponentials $\varepsilon_1 = 0$): for
$T > 0$, $N > 0$, $\tau = T / N$, $\mathrm{tol}_1 = \tau \varepsilon_1$,
$\mathrm{tol}_2 = \tau \varepsilon_2$, and $n \le N$,
$\|\rho(n\tau) - \varrho_n\|_1 \le \tilde{c}_1 (n\tau)\tau + \delta + 2 c_2 (n\tau)\varepsilon_1 +
2 (n\tau)\varepsilon_2$. -/
theorem traceNorm_lindbladExactSol_sub_lreeDensityIter_of_nonneg_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {ρ₀ : Matrix (Fin m) (Fin m) ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {Z₀ : LowRankMatrix m} (htrZ₀ : Z₀.toDensity.trace = 1)
    {δ : ℝ} (hδ : (ρ₀ - Z₀.toDensity).traceNorm ≤ δ)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : τ = T / (N : ℝ))
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ ε₁ ε₂ tol₁ tol₂ : ℝ} (hC₃ : 0 ≤ C₃) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (htol₁ : tol₁ = τ * ε₁) (htol₂ : tol₂ = τ * ε₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    {n : ℕ} (hn : n ≤ N) :
    (lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) -
      lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm ≤
      lreeTotalConst H γ L T * ((n : ℝ) * τ) * τ + δ +
        2 * lreeExpConst γ L T C₃ * ((n : ℝ) * τ) * ε₁ +
        2 * ((n : ℝ) * τ) * ε₂ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ τ := hτ ▸ div_nonneg hT.le hN_pos.le
  have hτ_le_T : τ ≤ T := hτ ▸ div_le_self hT.le (by exact_mod_cast Nat.succ_le_of_lt hN)
  have htol₁_nn : 0 ≤ tol₁ := htol₁ ▸ mul_nonneg hτ_nn hε₁
  have htol₂_nn : 0 ≤ tol₂ := htol₂ ▸ mul_nonneg hτ_nn hε₂
  have h1 : (lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) - freeIter H γ L τ ρ₀ n).traceNorm ≤
      freeErrorConst H γ L T * ((n : ℝ) * τ) * τ := by
    subst hτ
    exact traceNorm_lindbladExactSol_sub_freeIter_le hH hγ L hρ₀ htr hT hN hn
  have h2 : (freeIter H γ L τ ρ₀ n - freeIter H γ L τ Z₀.toDensity n).traceNorm ≤ δ :=
    (traceNorm_freeIter_sub_freeIter_le hH hγ L hτ_nn hρ₀.isHermitian
      Z₀.isHermitian_toDensity n).trans hδ
  have h3 : (freeIter H γ L τ Z₀.toDensity n -
      lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm ≤
      2 * jumpTraceNormConst γ L * effGenTraceNormConst H γ L * ((n : ℝ) * τ) * τ +
        2 * lreeExpConst γ L T C₃ * ((n : ℝ) * τ) * ε₁ +
        2 * ((n : ℝ) * τ) * ε₂ :=
    (traceNorm_freeIter_sub_lreeDensityIter_of_step_le hH hγ L htrZ₀ hτ_nn hτ_le_T
      hC₃ htol₁_nn htol₂_nn hApprox n).trans_eq (by rw [htol₁, htol₂]; ring)
  have hsplit : lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) -
      lreeDensityIter γ L τ approxExp tol₂ Z₀ n =
      (lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) - freeIter H γ L τ ρ₀ n) +
        (freeIter H γ L τ ρ₀ n - freeIter H γ L τ Z₀.toDensity n) +
        (freeIter H γ L τ Z₀.toDensity n - lreeDensityIter γ L τ approxExp tol₂ Z₀ n) := by abel
  have hconst_exp : lreeTotalConst H γ L T * ((n : ℝ) * τ) * τ =
      freeErrorConst H γ L T * ((n : ℝ) * τ) * τ +
        2 * jumpTraceNormConst γ L * effGenTraceNormConst H γ L * ((n : ℝ) * τ) * τ := by
    rw [lreeTotalConst_def]; ring
  rw [hsplit, hconst_exp]
  calc ((lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) - freeIter H γ L τ ρ₀ n) +
          (freeIter H γ L τ ρ₀ n - freeIter H γ L τ Z₀.toDensity n) +
          (freeIter H γ L τ Z₀.toDensity n -
            lreeDensityIter γ L τ approxExp tol₂ Z₀ n)).traceNorm
      ≤ ((lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) - freeIter H γ L τ ρ₀ n) +
          (freeIter H γ L τ ρ₀ n - freeIter H γ L τ Z₀.toDensity n)).traceNorm +
          (freeIter H γ L τ Z₀.toDensity n -
            lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ ((lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) - freeIter H γ L τ ρ₀ n).traceNorm +
          (freeIter H γ L τ ρ₀ n - freeIter H γ L τ Z₀.toDensity n).traceNorm) +
          (freeIter H γ L τ Z₀.toDensity n -
            lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm :=
        add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- **Global Schatten-$1$ convergence estimate of the LREE integrator** for `lindbladExactSol` on
$[0, T]$ with uniform step size $\tau = T / N$: for Hermitian $H$, nonnegative decay rates
$\gamma_k \ge 0$, positive-semidefinite unit-trace initial state $\rho_0$, unit-trace low-rank
initial factor $Z_0$ satisfying $\|\rho_0 - Z_0 Z_0^\dagger\|_1 \le \delta$, $C_3 > 0$,
$\varepsilon_1 > 0$, $\varepsilon_2 > 0$, $\mathrm{tol}_1 = \tau \varepsilon_1$,
$\mathrm{tol}_2 = \tau \varepsilon_2$, and `hApprox`, every $n \le N$ satisfies
$\|\rho(t_n) - \varrho_n\|_1 \le \tilde{c}_1 t_n \tau + \delta + 2 c_2 t_n \varepsilon_1 +
2 t_n \varepsilon_2$ with $t_n = n \tau$. -/
theorem traceNorm_lindbladExactSol_sub_lreeDensityIter_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {ρ₀ : Matrix (Fin m) (Fin m) ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {Z₀ : LowRankMatrix m} (htrZ₀ : Z₀.toDensity.trace = 1)
    {δ : ℝ} (hδ : (ρ₀ - Z₀.toDensity).traceNorm ≤ δ)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : τ = T / (N : ℝ))
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ ε₁ ε₂ tol₁ tol₂ : ℝ} (hC₃ : 0 < C₃) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (htol₁ : tol₁ = τ * ε₁) (htol₂ : tol₂ = τ * ε₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    {n : ℕ} (hn : n ≤ N) :
    (lindbladExactSol H γ L ρ₀ ((n : ℝ) * τ) -
      lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm ≤
      lreeTotalConst H γ L T * ((n : ℝ) * τ) * τ + δ +
        2 * lreeExpConst γ L T C₃ * ((n : ℝ) * τ) * ε₁ +
        2 * ((n : ℝ) * τ) * ε₂ :=
  traceNorm_lindbladExactSol_sub_lreeDensityIter_of_nonneg_le hH hγ L hρ₀ htr htrZ₀ hδ hT hN hτ
    hC₃.le hε₁.le hε₂.le htol₁ htol₂ hApprox hn

/-- **Global Schatten-$1$ convergence estimate of the LREE integrator** for any classical solution
$\rho : \mathbb{R} \to M_m(\mathbb{C})$ of the Lindblad master equation on $[0, T]$ with
$\rho(0) = \rho_0$ and uniform step size $\tau = T / N$. -/
theorem traceNorm_sol_sub_lreeDensityIter_le {m K : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    {ρ₀ : Matrix (Fin m) (Fin m) ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {Z₀ : LowRankMatrix m} (htrZ₀ : Z₀.toDensity.trace = 1)
    {δ : ℝ} (hδ : (ρ₀ - Z₀.toDensity).traceNorm ≤ δ)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : τ = T / (N : ℝ))
    {ρ : ℝ → Matrix (Fin m) (Fin m) ℂ} (hρ0 : ρ 0 = ρ₀)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ρ (lindbladRhs H γ L (ρ t)) (Set.Icc 0 T) t)
    {approxExp : Matrix (Fin m) (Fin m) ℂ}
    {C₃ ε₁ ε₂ tol₁ tol₂ : ℝ} (hC₃ : 0 < C₃) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (htol₁ : tol₁ = τ * ε₁) (htol₂ : tol₂ = τ * ε₂)
    (hApprox : ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp (τ • effGen H γ L) * σ * (NormedSpace.exp (τ • effGen H γ L))ᴴ -
        approxExp * σ * approxExpᴴ).traceNorm ≤ C₃ * tol₁ * σ.traceNorm)
    {n : ℕ} (hn : n ≤ N) :
    (ρ ((n : ℝ) * τ) - lreeDensityIter γ L τ approxExp tol₂ Z₀ n).traceNorm ≤
      lreeTotalConst H γ L T * ((n : ℝ) * τ) * τ + δ +
        2 * lreeExpConst γ L T C₃ * ((n : ℝ) * τ) * ε₁ +
        2 * ((n : ℝ) * τ) * ε₂ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ τ := hτ ▸ div_nonneg hT.le hN_pos.le
  have htn_mem : (n : ℝ) * τ ∈ Set.Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg n) hτ_nn, ?_⟩
    calc (n : ℝ) * τ
        ≤ (N : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ_nn
      _ = T := by rw [hτ, mul_div_cancel₀ T hN_pos.ne']
  rw [eq_lindbladExactSol_of_hasDerivWithinAt_Icc H γ L ρ₀ hρ0 hderiv htn_mem]
  exact traceNorm_lindbladExactSol_sub_lreeDensityIter_le hH hγ L hρ₀ htr htrZ₀ hδ hT hN hτ
    hC₃ hε₁ hε₂ htol₁ htol₂ hApprox hn

end GlobalLREEError

/-! ### 5. Truncated Taylor Approximate Matrix Exponentials -/

section TaylorExponential

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Order-$p$ truncated Taylor polynomial $\sum_{j = 0}^p \frac{1}{j!} M^j$ approximating the
matrix exponential $\mathrm{e}^M$ on $M_m(\mathbb{C})$. -/
def taylorExpApprox {m : ℕ} (p : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ j ∈ Finset.range (p + 1), (j.factorial⁻¹ : ℂ) • M ^ j

/-- Definitional expansion of `taylorExpApprox`. -/
theorem taylorExpApprox_def {m : ℕ} (p : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) :
    taylorExpApprox p M = ∑ j ∈ Finset.range (p + 1), (j.factorial⁻¹ : ℂ) • M ^ j := by rfl

@[simp, grind =]
theorem taylorExpApprox_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    taylorExpApprox 0 M = 1 := by
  simp [taylorExpApprox]

/-- First-order Taylor approximant $\mathrm{taylorExpApprox}(1, M) = I + M$. -/
theorem taylorExpApprox_one {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    taylorExpApprox 1 M = 1 + M := by
  simp [taylorExpApprox, Finset.sum_range_succ]

private lemma factorial_mul_le_add_factorial (k b : ℕ) :
    k.factorial * b.factorial ≤ (k + b).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (k + 1).factorial * b.factorial
        = (k + 1) * (k.factorial * b.factorial) := by rw [Nat.factorial_succ, mul_assoc]
      _ ≤ (k + 1 + b) * (k + b).factorial := Nat.mul_le_mul (by omega) ih
      _ = (k + 1 + b).factorial := by rw [Nat.add_right_comm k 1 b, ← Nat.factorial_succ]

private lemma l2_opNorm_pow_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    ‖M ^ j‖ ≤ ‖M‖ ^ j := by
  cases j with
  | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le
  | succ k => exact norm_pow_le' M k.succ_pos

/-- Euclidean $\ell^2$ operator-norm bound $\|\mathrm{taylorExpApprox}(p, M)\| \le
\mathrm{e}^{\|M\|}$ for every order $p \in \mathbb{N}$ and matrix $M \in M_m(\mathbb{C})$. -/
theorem l2_opNorm_taylorExpApprox_le_exp {m : ℕ} (p : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) :
    ‖taylorExpApprox p M‖ ≤ Real.exp ‖M‖ := by
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖M‖
  rw [Real.exp_eq_exp_ℝ, ← hexp.tsum_eq, taylorExpApprox_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (p + 1), ‖(j.factorial⁻¹ : ℂ) • M ^ j‖
      ≤ ∑ j ∈ Finset.range (p + 1), (j.factorial⁻¹ : ℝ) • ‖M‖ ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (l2_opNorm_pow_le M j) (by positivity)
    _ ≤ ∑' j : ℕ, (j.factorial⁻¹ : ℝ) • ‖M‖ ^ j :=
        hexp.summable.sum_le_tsum (Finset.range (p + 1)) fun j _ ↦ by
          rw [smul_eq_mul]; positivity

/-- Sharp Euclidean $\ell^2$ operator-norm Taylor remainder bound:
$\|\mathrm{e}^M - \mathrm{taylorExpApprox}(p, M)\| \le \frac{1}{(p + 1)!} \mathrm{e}^{\|M\|}
\|M\|^{p + 1}$. -/
theorem l2_opNorm_exp_sub_taylorExpApprox_le {m : ℕ} (p : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) :
    ‖NormedSpace.exp M - taylorExpApprox p M‖ ≤
      ((p + 1).factorial : ℝ)⁻¹ * Real.exp ‖M‖ * ‖M‖ ^ (p + 1) := by
  have htail : HasSum
      (fun k : ℕ ↦ ((k + (p + 1)).factorial⁻¹ : ℂ) • M ^ (k + (p + 1)))
      (NormedSpace.exp M - taylorExpApprox p M) := by
    rw [taylorExpApprox_def]
    exact (hasSum_nat_add_iff' (p + 1)).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M)
  rw [← htail.tsum_eq]
  have hmajor : HasSum
      (fun k : ℕ ↦ (((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1)) *
        ((k.factorial⁻¹ : ℝ) • ‖M‖ ^ k))
      ((((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1)) * Real.exp ‖M‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖M‖).mul_left _
  have hbound : ‖∑' k : ℕ, ((k + (p + 1)).factorial⁻¹ : ℂ) • M ^ (k + (p + 1))‖ ≤
      (((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1)) * Real.exp ‖M‖ := by
    refine tsum_of_norm_bounded hmajor fun k ↦ ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
    have hfac_pos : (0 : ℝ) < (k.factorial * (p + 1).factorial : ℕ) := by
      exact_mod_cast Nat.mul_pos k.factorial_pos (p + 1).factorial_pos
    have hfac_le : ((k + (p + 1)).factorial : ℝ)⁻¹ ≤
        ((p + 1).factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
      calc ((k + (p + 1)).factorial : ℝ)⁻¹
          ≤ ((k.factorial * (p + 1).factorial : ℕ) : ℝ)⁻¹ :=
            inv_anti₀ hfac_pos (by exact_mod_cast factorial_mul_le_add_factorial k (p + 1))
        _ = ((p + 1).factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
            push_cast; rw [mul_inv, mul_comm]
    have hpow : ‖M ^ (k + (p + 1))‖ ≤ ‖M‖ ^ (p + 1) * ‖M‖ ^ k := by
      calc ‖M ^ (k + (p + 1))‖ ≤ ‖M‖ ^ (k + (p + 1)) := l2_opNorm_pow_le M _
        _ = ‖M‖ ^ (p + 1) * ‖M‖ ^ k := by rw [add_comm, pow_add]
    calc ((k + (p + 1)).factorial : ℝ)⁻¹ * ‖M ^ (k + (p + 1))‖
        ≤ (((p + 1).factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) * (‖M‖ ^ (p + 1) * ‖M‖ ^ k) :=
          mul_le_mul hfac_le hpow (norm_nonneg _) (by positivity)
      _ = (((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1)) * ((k.factorial : ℝ)⁻¹ * ‖M‖ ^ k) := by ring
  exact hbound.trans_eq (by ring)

private lemma traceNorm_conj_sub_conj_le_l2_opNorm {m : ℕ}
    (X Y σ : Matrix (Fin m) (Fin m) ℂ) :
    (X * σ * Xᴴ - Y * σ * Yᴴ).traceNorm ≤ ((‖X‖ + ‖Y‖) * ‖X - Y‖) * σ.traceNorm := by
  have hsplit : X * σ * Xᴴ - Y * σ * Yᴴ = (X - Y) * σ * Xᴴ + Y * σ * (X - Y)ᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]
    abel
  have h1 : ((X - Y) * σ * Xᴴ).traceNorm ≤ (‖X - Y‖ * σ.traceNorm) * ‖X‖ := by
    calc ((X - Y) * σ * Xᴴ).traceNorm
        ≤ ((X - Y) * σ).traceNorm * ‖Xᴴ‖ := traceNorm_mul_le_mul_l2_opNorm _ _
      _ = ((X - Y) * σ).traceNorm * ‖X‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ (‖X - Y‖ * σ.traceNorm) * ‖X‖ :=
          mul_le_mul_of_nonneg_right (traceNorm_mul_le_l2_opNorm_mul _ _) (norm_nonneg X)
  have h2 : (Y * σ * (X - Y)ᴴ).traceNorm ≤ (‖Y‖ * σ.traceNorm) * ‖X - Y‖ := by
    calc (Y * σ * (X - Y)ᴴ).traceNorm
        ≤ (Y * σ).traceNorm * ‖(X - Y)ᴴ‖ := traceNorm_mul_le_mul_l2_opNorm _ _
      _ = (Y * σ).traceNorm * ‖X - Y‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ (‖Y‖ * σ.traceNorm) * ‖X - Y‖ :=
          mul_le_mul_of_nonneg_right (traceNorm_mul_le_l2_opNorm_mul _ _) (norm_nonneg _)
  rw [hsplit]
  calc ((X - Y) * σ * Xᴴ + Y * σ * (X - Y)ᴴ).traceNorm
      ≤ ((X - Y) * σ * Xᴴ).traceNorm + (Y * σ * (X - Y)ᴴ).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ (‖X - Y‖ * σ.traceNorm) * ‖X‖ + (‖Y‖ * σ.traceNorm) * ‖X - Y‖ := add_le_add h1 h2
    _ = ((‖X‖ + ‖Y‖) * ‖X - Y‖) * σ.traceNorm := by ring

/-- Step-independent positive constant $C_3 > 0$ bounding the Schatten-$1$ congruence error of the
order-$p$ truncated Taylor approximant $\mathrm{taylorExpApprox}(p, \tau \cdot M)$ on $[0, T]$ with
tolerance $\mathrm{tol}_1 = \tau^{p + 1}$. -/
def taylorExpConst {m : ℕ} (p : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) (T : ℝ) : ℝ :=
  max (2 * Real.exp (2 * T * ‖M‖) * ((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1)) 1

/-- Definitional expansion of `taylorExpConst`. -/
theorem taylorExpConst_def {m : ℕ} (p : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) (T : ℝ) :
    taylorExpConst p M T =
      max (2 * Real.exp (2 * T * ‖M‖) * ((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1)) 1 := by rfl

/-- Strict positivity of `taylorExpConst p M T`. -/
theorem taylorExpConst_pos {m : ℕ} (p : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) (T : ℝ) :
    0 < taylorExpConst p M T :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

/-- Uniform step-independent Schatten-$1$ congruence bound for the order-$p$ truncated Taylor
approximant: for any $M \in M_m(\mathbb{C})$, $0 \le \tau \le T$, and $\sigma \in M_m(\mathbb{C})$,
$\|\mathrm{e}^{\tau M}\sigma (\mathrm{e}^{\tau M})^\dagger -
\mathrm{taylorExpApprox}(p, \tau M)\sigma\,\mathrm{taylorExpApprox}(p, \tau M)^\dagger\|_1 \le
\mathrm{taylorExpConst}(p, M, T)\, \tau^{p + 1}\, \|\sigma\|_1$. -/
theorem traceNorm_exp_conj_sub_taylorExpApprox_conj_le {m : ℕ} (p : ℕ)
    (M : Matrix (Fin m) (Fin m) ℂ) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (σ : Matrix (Fin m) (Fin m) ℂ) :
    (NormedSpace.exp (τ • M) * σ * (NormedSpace.exp (τ • M))ᴴ -
      taylorExpApprox p (τ • M) * σ * (taylorExpApprox p (τ • M))ᴴ).traceNorm ≤
      taylorExpConst p M T * τ ^ (p + 1) * σ.traceNorm := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin m) (Fin m) ℂ) := .restrictScalars ℚ ℂ _
  have hnorm_smul : ‖τ • M‖ = τ * ‖M‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ]
  have hτM_mul : τ * ‖M‖ ≤ T * ‖M‖ := mul_le_mul_of_nonneg_right hτT (norm_nonneg M)
  have hτM_le : ‖τ • M‖ ≤ T * ‖M‖ := hnorm_smul.trans_le hτM_mul
  have hexp_le : ‖NormedSpace.exp (τ • M)‖ ≤ Real.exp (T * ‖M‖) :=
    (TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le (τ • M)).trans
      (Real.exp_le_exp.mpr hτM_le)
  have htay_le : ‖taylorExpApprox p (τ • M)‖ ≤ Real.exp (T * ‖M‖) :=
    (l2_opNorm_taylorExpApprox_le_exp p (τ • M)).trans (Real.exp_le_exp.mpr hτM_le)
  have hdiff_le : ‖NormedSpace.exp (τ • M) - taylorExpApprox p (τ • M)‖ ≤
      ((p + 1).factorial : ℝ)⁻¹ * Real.exp (T * ‖M‖) * ‖M‖ ^ (p + 1) * τ ^ (p + 1) := by
    calc ‖NormedSpace.exp (τ • M) - taylorExpApprox p (τ • M)‖
        ≤ ((p + 1).factorial : ℝ)⁻¹ * Real.exp ‖τ • M‖ * ‖τ • M‖ ^ (p + 1) :=
          l2_opNorm_exp_sub_taylorExpApprox_le p (τ • M)
      _ ≤ ((p + 1).factorial : ℝ)⁻¹ * Real.exp (T * ‖M‖) * (τ * ‖M‖) ^ (p + 1) := by
          rw [hnorm_smul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hτM_mul) (by positivity))
            (by positivity)
      _ = ((p + 1).factorial : ℝ)⁻¹ * Real.exp (T * ‖M‖) * ‖M‖ ^ (p + 1) * τ ^ (p + 1) := by
          rw [mul_pow]; ring
  have hprod_le :
      (‖NormedSpace.exp (τ • M)‖ + ‖taylorExpApprox p (τ • M)‖) *
        ‖NormedSpace.exp (τ • M) - taylorExpApprox p (τ • M)‖ ≤
      taylorExpConst p M T * τ ^ (p + 1) := by
    calc (‖NormedSpace.exp (τ • M)‖ + ‖taylorExpApprox p (τ • M)‖) *
            ‖NormedSpace.exp (τ • M) - taylorExpApprox p (τ • M)‖
        ≤ (2 * Real.exp (T * ‖M‖)) *
            (((p + 1).factorial : ℝ)⁻¹ * Real.exp (T * ‖M‖) * ‖M‖ ^ (p + 1) * τ ^ (p + 1)) :=
          mul_le_mul (by linarith) hdiff_le (norm_nonneg _) (by positivity)
      _ = (2 * Real.exp (2 * T * ‖M‖) * ((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1)) *
            τ ^ (p + 1) := by
          have hexp_add : Real.exp (T * ‖M‖) * Real.exp (T * ‖M‖) = Real.exp (2 * T * ‖M‖) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (2 * Real.exp (T * ‖M‖)) *
                  (((p + 1).factorial : ℝ)⁻¹ * Real.exp (T * ‖M‖) * ‖M‖ ^ (p + 1) * τ ^ (p + 1))
              = 2 * (Real.exp (T * ‖M‖) * Real.exp (T * ‖M‖)) *
                  ((p + 1).factorial : ℝ)⁻¹ * ‖M‖ ^ (p + 1) * τ ^ (p + 1) := by ring
            _ = _ := by rw [hexp_add]
      _ ≤ taylorExpConst p M T * τ ^ (p + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ _)
  exact (traceNorm_conj_sub_conj_le_l2_opNorm _ _ σ).trans
    (mul_le_mul_of_nonneg_right hprod_le σ.traceNorm_nonneg)

/-- For any matrix $M \in M_m(\mathbb{C})$, truncation order $p \in \mathbb{N}$, and tolerance
$\mathrm{tol}_1 > 0$, there exists a strictly positive constant $C_3 > 0$ such that
`taylorExpApprox p M` satisfies the approximate-exponential congruence bound for all
$\sigma \in M_m(\mathbb{C})$. -/
theorem exists_pos_const_traceNorm_exp_sub_taylorExpApprox_le {m : ℕ} (p : ℕ)
    (M : Matrix (Fin m) (Fin m) ℂ) {tol₁ : ℝ} (htol₁ : 0 < tol₁) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ σ : Matrix (Fin m) (Fin m) ℂ,
      (NormedSpace.exp M * σ * (NormedSpace.exp M)ᴴ -
        taylorExpApprox p M * σ * (taylorExpApprox p M)ᴴ).traceNorm ≤
        C₃ * tol₁ * σ.traceNorm := by
  let K₀ := (‖NormedSpace.exp M‖ + ‖taylorExpApprox p M‖) *
    ‖NormedSpace.exp M - taylorExpApprox p M‖
  refine ⟨max (K₀ / tol₁) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun σ ↦ ?_⟩
  have hK₀ : K₀ ≤ max (K₀ / tol₁) 1 * tol₁ := by
    calc K₀ = (K₀ / tol₁) * tol₁ := (div_mul_cancel₀ K₀ htol₁.ne').symm
      _ ≤ max (K₀ / tol₁) 1 * tol₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) htol₁.le
  exact (traceNorm_conj_sub_conj_le_l2_opNorm _ _ σ).trans
    (mul_le_mul_of_nonneg_right hK₀ σ.traceNorm_nonneg)

end TaylorExponential

end Papers.arxiv_2408_13601
