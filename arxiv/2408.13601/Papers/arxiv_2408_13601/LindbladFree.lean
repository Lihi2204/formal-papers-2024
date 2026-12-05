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

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lindblad Master Equation and the Full-Rank Exponential Euler Integrator

Formalization in Lean 4 under standard Lean axioms of Sections 1, 2, and 3 of Chen, Borzì,
Janković, Hartmann, and Hervieux, *Full- and Low-Rank Exponential Euler Integrators for the
Lindblad Equation* (`arXiv:2408.13601`).

We establish the continuous-time Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) master equation,
its Kronecker-vectorized representation, the effective non-Hermitian generator decomposition,
exact and iterated variation-of-constants formulas, the Full-Rank Exponential Euler (FREE)
scheme, the standard exponential Euler scheme together with a concrete qubit witness of unit-trace
failure, the time-dependent Hamiltonian extension, the algebraic Lyapunov formulation with unique
solvability, and unconditional positivity, trace, and Schatten-$1$ stability of the FREE iterates.

All matrix norms, derivatives, exponentials, and Bochner interval integrals on `Matrix n n ℂ` use
`Matrix.Norms.L2Operator` uniformly across the formalization.

## Main declarations

- `lindbladRhs`, `lindbladSuperop`: right-hand side and $\mathbb{C}$-linear Lindblad superoperator,
  trace annihilation, $\dagger$-equivariance, and bridge to `Matrix.gklsGenerator`.
- `lindbladExactSol`: exact continuous-time trajectory, time derivative, continuity, ODE
  uniqueness on $[0, T]$ and $\mathbb{R}$, and positivity, trace, and unit trace-norm stability.
- `lindbladVecMatrix`: column-stacking Kronecker generator matrix, `vec_lindbladRhs`, and
  `hasDerivAt_vec_lindbladExactSol`.
- `effGen`, `conjTranspose_exp_smul`, `hasDerivAt_exp_smul_conj`,
  `hasDerivAt_exp_smul_conj_outer`, `lindbladRhs_eq_effGen`: effective generator
  $A = -\mathrm{i}H - \frac{1}{2}\sum_k \gamma_k L_k^\dagger L_k$ and exponential adjoint calculus.
- `lindbladExactSol_add_eq_variation_of_constants`, `freeRemainder1`,
  `lindbladExactSol_add_eq_iterated_voc`: exact and iterated Duhamel variation of constants.
- `freeStep`, `freeIter`: Full-Rank Exponential Euler single-step map and iterates.
- `stdExpEulerStep`, `stdExpEulerStep_eq_integral_exp_smul`, `posSemidef_stdExpEulerStep`,
  `exists_fin_two_trace_stdExpEulerStep_ne_one`: standard exponential Euler scheme and two-level
  amplitude-damping counterexample to unit-trace preservation.
- `freeStepTimeDep`, `freeIterTimeDep`: time-dependent Hamiltonian FREE integrator and stability.
- `freeLyapunovIntegral`, `lyapunov_eq_freeLyapunovIntegral`, `freeStep_eq_freeLyapunovIntegral`,
  `lyapunov_unique_of_posDef`, `existsUnique_lyapunov_of_posDef`: algebraic Lyapunov integral
  formulation and unique solvability under positive-definite total dissipation.
- `posSemidef_freeStep`, `isHermitian_freeIter`, `posSemidef_freeIter`, `trace_freeStep`,
  `trace_freeStep_real`, `trace_freeIter_eq_one`, `traceNorm_freeIter_eq_one`: unconditional
  positivity, unit-trace, and unit Schatten-$1$-norm preservation for FREE iterates.

## Source correspondence

Corresponds to `EE_Lindbladv08.tex`, Sections 1–3:
- Section 1: `lindbladRhs`, `lindbladSuperop`,
  `trace_lindbladRhs`, `conjTranspose_lindbladRhs`, `lindbladRhs_eq_gklsGenerator`,
  `lindbladExactSol`, `hasDerivAt_lindbladExactSol`, `eq_lindbladExactSol_of_hasDerivWithinAt_Icc`,
  `posSemidef_lindbladExactSol`, `trace_lindbladExactSol`, `traceNorm_lindbladExactSol_eq_one`,
  `lindbladVecMatrix`, `vec_lindbladRhs`, `hasDerivAt_vec_lindbladExactSol`.
- Section 2 (`\label{equ2.1}`–`\label{equ2.7b}`, Remarks 2.1–2.2): `effGen`,
  `conjTranspose_effGen`, `effGen_add_conjTranspose`, `conjTranspose_exp_smul`,
  `hasDerivAt_exp_smul_conj`, `lindbladRhs_eq_effGen`,
  `lindbladExactSol_add_eq_variation_of_constants`, `freeRemainder1`,
  `lindbladExactSol_add_eq_iterated_voc`, `freeStep`, `freeIter`, `stdExpEulerStep`,
  `stdExpEulerStep_eq_integral_exp_smul`, `posSemidef_stdExpEulerStep`,
  `exists_fin_two_trace_stdExpEulerStep_ne_one`, `freeStepTimeDep`, `freeIterTimeDep`,
  `freeLyapunovIntegral`, `lyapunov_eq_freeLyapunovIntegral`, `freeStep_eq_freeLyapunovIntegral`,
  `lyapunov_unique_of_posDef`, `existsUnique_lyapunov_of_posDef`.
- Section 3 (`\label{thm3.1}`, Remark 3.4):
  `posSemidef_freeStep`, `isHermitian_freeIter`, `posSemidef_freeIter_of_nonneg`,
  `posSemidef_freeIter`, `trace_freeStep_real`, `trace_freeStep`, `trace_freeIter_eq_one`,
  `traceNorm_freeIter_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_13601

/-! ### Norm-independent superoperator power-series bridge -/

open scoped Matrix.Norms.Frobenius in
private lemma hasSum_superopExp_apply {n : Type*} [Fintype n]
    (t : ℝ) (ℒ : Module.End ℂ (Matrix n n ℂ)) (ρ : Matrix n n ℂ) (i j : n) :
    HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) * (t : ℂ) ^ k) * ((ℒ ^ k) ρ i j))
      (Matrix.superopExp t ℒ ρ i j) := by
  let A : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := t • LinearMap.toContinuousLinearMap ℒ
  have hAapp (X : Matrix n n ℂ) : A X = (t : ℂ) • ℒ X := by ext a b; exact Complex.real_smul
  have hpow (k : ℕ) : (A ^ k) ρ = ((t : ℂ) ^ k) • ((ℒ ^ k) ρ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hL : (A ^ (k + 1)) ρ = A ((A ^ k) ρ) := by rw [pow_succ']; rfl
      have hR : ℒ ((ℒ ^ k) ρ) = (ℒ ^ (k + 1)) ρ := by rw [pow_succ']; rfl
      rw [hL, ih, map_smul, hAapp, hR, smul_smul, ← pow_succ]
  let ev : (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) →+ ℂ :=
    { toFun := fun Φ ↦ Φ ρ i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hev : Continuous ev :=
    (continuous_id.matrix_elem i j).comp (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) ρ).continuous
  have hev_app (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) : ev Φ = Φ ρ i j := rfl
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map ev hev).congr_fun fun k ↦ ?_
  rw [Function.comp_apply, hev_app, smul_apply, hpow]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-! ### Section 1: Continuous-time Lindblad master equation and vectorized form -/

section Section1Semigroup

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- Right-hand side of the Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) master equation
$-\mathrm{i}[H, \rho] + \sum_{k \in \kappa} \gamma_k \bigl(L_k \rho L_k^\dagger -
\tfrac{1}{2}\{L_k^\dagger L_k, \rho\}\bigr)$ on $M_n(\mathbb{C})$. -/
def lindbladRhs (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (H * ρ - ρ * H) +
    ∑ k : κ, (γ k : ℂ) •
      (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k))

/-- Definitional expansion of `lindbladRhs`. -/
theorem lindbladRhs_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) :
    lindbladRhs H γ L ρ = (-Complex.I) • (H * ρ - ρ * H) +
      ∑ k : κ, (γ k : ℂ) •
        (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k)) := by rfl

@[simp, grind =]
theorem lindbladRhs_zero (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    lindbladRhs H γ L 0 = 0 := by simp [lindbladRhs]

/-- Additivity of `lindbladRhs` in the state argument. -/
theorem lindbladRhs_add (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₁ ρ₂ : Matrix n n ℂ) :
    lindbladRhs H γ L (ρ₁ + ρ₂) = lindbladRhs H γ L ρ₁ + lindbladRhs H γ L ρ₂ := by
  have hcomm : (-Complex.I) • (H * (ρ₁ + ρ₂) - (ρ₁ + ρ₂) * H) =
      (-Complex.I) • (H * ρ₁ - ρ₁ * H) + (-Complex.I) • (H * ρ₂ - ρ₂ * H) := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]; abel
  have hsum : (∑ k : κ, (γ k : ℂ) • (L k * (ρ₁ + ρ₂) * (L k)ᴴ -
        (1 / 2 : ℂ) • ((L k)ᴴ * L k * (ρ₁ + ρ₂) + (ρ₁ + ρ₂) * (L k)ᴴ * L k))) =
      (∑ k : κ, (γ k : ℂ) • (L k * ρ₁ * (L k)ᴴ -
        (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ₁ + ρ₁ * (L k)ᴴ * L k))) +
      ∑ k : κ, (γ k : ℂ) • (L k * ρ₂ * (L k)ᴴ -
        (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ₂ + ρ₂ * (L k)ᴴ * L k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]; abel
  rw [lindbladRhs_def, lindbladRhs_def, lindbladRhs_def, hcomm, hsum]; abel

/-- $\mathbb{C}$-homogeneity of `lindbladRhs` in the state argument. -/
theorem lindbladRhs_smul (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (c : ℂ) (ρ : Matrix n n ℂ) :
    lindbladRhs H γ L (c • ρ) = c • lindbladRhs H γ L ρ := by
  rw [lindbladRhs_def, lindbladRhs_def, smul_add, Finset.smul_sum]
  congr 1
  · ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_smul,
      Matrix.smul_mul, smul_eq_mul]; ring

/-- Subtraction linearity of `lindbladRhs` in the state argument. -/
theorem lindbladRhs_sub (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₁ ρ₂ : Matrix n n ℂ) :
    lindbladRhs H γ L (ρ₁ - ρ₂) = lindbladRhs H γ L ρ₁ - lindbladRhs H γ L ρ₂ := by
  have hneg : lindbladRhs H γ L (-ρ₂) = -lindbladRhs H γ L ρ₂ := by
    simpa using lindbladRhs_smul H γ L (-1 : ℂ) ρ₂
  rw [sub_eq_add_neg, lindbladRhs_add, hneg, ← sub_eq_add_neg]

/-- Bundled $\mathbb{C}$-linear Lindblad superoperator $\mathcal{L} \in
\mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ associated with $(H, \gamma, L)$. -/
def lindbladSuperop (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun := lindbladRhs H γ L
  map_add' := lindbladRhs_add H γ L
  map_smul' := lindbladRhs_smul H γ L

/-- Definitional expansion of `lindbladSuperop`. -/
theorem lindbladSuperop_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    ⇑(lindbladSuperop H γ L) = lindbladRhs H γ L := by rfl

@[simp, grind =]
theorem lindbladSuperop_apply (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) : lindbladSuperop H γ L ρ = lindbladRhs H γ L ρ := by rfl

/-- The Lindblad generator annihilates matrix trace: $\mathrm{Tr}(\mathcal{L}(\rho)) = 0$ for
arbitrary $H$, $\gamma$, $L$, and $\rho$. -/
@[simp]
theorem trace_lindbladRhs (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) : (lindbladRhs H γ L ρ).trace = 0 := by
  rw [lindbladRhs_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 : (L k * ρ * (L k)ᴴ).trace = ((L k)ᴴ * L k * ρ).trace := by
    rw [Matrix.trace_mul_cycle (L k) ρ ((L k)ᴴ), Matrix.mul_assoc]
  have h2 : (ρ * (L k)ᴴ * L k).trace = ((L k)ᴴ * L k * ρ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm ρ ((L k)ᴴ * L k)]
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, h1, h2,
    smul_eq_mul, smul_eq_mul]; ring

/-- When $H$ is Hermitian, `lindbladRhs` commutes with conjugate transposition:
$\mathcal{L}(\rho)^\dagger = \mathcal{L}(\rho^\dagger)$. -/
theorem conjTranspose_lindbladRhs {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (lindbladRhs H γ L ρ)ᴴ = lindbladRhs H γ L ρᴴ := by
  simp only [lindbladRhs_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sum, hH.eq, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
    Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  congr 1
  · ext i j; dsimp; ring
  · exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_assoc, add_comm (ρᴴ * _)]

/-- When $H$ and $\rho$ are Hermitian, `lindbladRhs H γ L ρ` is Hermitian. -/
theorem isHermitian_lindbladRhs {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (lindbladRhs H γ L ρ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_lindbladRhs hH, hρ.eq]

/-- For nonnegative decay rates $\gamma_k \ge 0$, `lindbladRhs` coincides with
`Matrix.gklsGenerator` applied to the rescaled jump operators $\sqrt{\gamma_k}\, L_k$. -/
theorem lindbladRhs_eq_gklsGenerator (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    lindbladRhs H γ L ρ =
      Matrix.gklsGenerator H (fun k ↦ (Real.sqrt (γ k) : ℂ) • L k) ρ := by
  rw [lindbladRhs_def, Matrix.gklsGenerator_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : (Real.sqrt (γ k) : ℂ) * (Real.sqrt (γ k) : ℂ) = (γ k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hγ k)]
  simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq, smul_add, mul_comm (1 / 2 : ℂ) (γ k : ℂ), smul_sub]

/-- Operator-level identity between `lindbladSuperop` and `Matrix.gklsGenerator` when
$\gamma_k \ge 0$ for all $k$. -/
theorem lindbladSuperop_eq_gklsGenerator (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) :
    lindbladSuperop H γ L = Matrix.gklsGenerator H (fun k ↦ (Real.sqrt (γ k) : ℂ) • L k) :=
  LinearMap.ext (lindbladRhs_eq_gklsGenerator H hγ L)

/-- When $H$ is Hermitian and $\gamma_k \ge 0$ for all $k$, `lindbladSuperop H γ L` generates a
quantum dynamical semigroup of completely positive trace-preserving (CPTP) maps. -/
theorem isQDSGenerator_lindbladSuperop {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ) :
    Matrix.IsQDSGenerator (lindbladSuperop H γ L) := by
  rw [lindbladSuperop_eq_gklsGenerator H hγ L]
  exact Matrix.isQDSGenerator_gklsGenerator hH _

/-- Exact continuous-time solution $\rho(t) = \exp(t\mathcal{L})(\rho_0)$ of the Lindblad master
equation with initial matrix $\rho_0$. -/
def lindbladExactSol (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.superopExp t (lindbladSuperop H γ L) ρ₀

/-- Definitional expansion of `lindbladExactSol`. -/
theorem lindbladExactSol_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t : ℝ) :
    lindbladExactSol H γ L ρ₀ t = Matrix.superopExp t (lindbladSuperop H γ L) ρ₀ := by rfl

@[simp, grind =]
theorem lindbladExactSol_zero (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) : lindbladExactSol H γ L ρ₀ 0 = ρ₀ := by simp [lindbladExactSol]

/-- Semigroup flow property $\rho(t_0 + s) = \exp(s\mathcal{L})(\rho(t_0))$ of the exact Lindblad
solution. -/
theorem lindbladExactSol_add (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t₀ s : ℝ) :
    lindbladExactSol H γ L ρ₀ (t₀ + s) =
      lindbladExactSol H γ L (lindbladExactSol H γ L ρ₀ t₀) s := by
  rw [lindbladExactSol_def, add_comm t₀ s, Matrix.superopExp_add]; rfl

/-- The exact continuous-time Lindblad evolution preserves matrix trace for all $t \in \mathbb{R}$.
-/
@[simp]
theorem trace_lindbladExactSol (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t : ℝ) : (lindbladExactSol H γ L ρ₀ t).trace = ρ₀.trace :=
  Matrix.isTracePreserving_superopExp_of_trace_eq_zero (trace_lindbladRhs H γ L) t ρ₀

/-- If $\mathrm{Tr}(\rho_0) = 1$, the exact Lindblad solution has unit trace at every time $t$. -/
theorem trace_lindbladExactSol_eq_one (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (htr : ρ₀.trace = 1) (t : ℝ) :
    (lindbladExactSol H γ L ρ₀ t).trace = 1 :=
  (trace_lindbladExactSol H γ L ρ₀ t).trans htr

/-- For Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$, positive-semidefinite initial
state $\rho_0$, and $t \ge 0$, the exact Lindblad solution $\rho(t)$ is positive semidefinite. -/
theorem posSemidef_lindbladExactSol {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (lindbladExactSol H γ L ρ₀ t).PosSemidef :=
  (isQDSGenerator_lindbladSuperop hH hγ L t ht).1.posSemidef hρ₀

/-- For Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$, Hermitian initial matrix
$\rho_0$, and $t \ge 0$, the exact Lindblad solution $\rho(t)$ is Hermitian. -/
theorem isHermitian_lindbladExactSol {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    (lindbladExactSol H γ L ρ₀ t).IsHermitian :=
  (isQDSGenerator_lindbladSuperop hH hγ L t ht).1.isHermitian hρ₀

/-- For Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$, positive-semidefinite unit-trace
initial state $\rho_0$, and $t \ge 0$, the exact Lindblad solution satisfies $\|\rho(t)\|_1 = 1$. -/
theorem traceNorm_lindbladExactSol_eq_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    (lindbladExactSol H γ L ρ₀ t).traceNorm = 1 := by
  rw [(posSemidef_lindbladExactSol hH hγ L hρ₀ ht).traceNorm_eq_re_trace,
    trace_lindbladExactSol_eq_one H γ L htr t, RCLike.one_re]

/-- The exact continuous-time trajectory `lindbladExactSol H γ L ρ₀` satisfies the Lindblad
differential equation $\dot{\rho}(t) = \mathcal{L}(\rho(t))$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_lindbladExactSol (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (lindbladExactSol H γ L ρ₀)
      (lindbladRhs H γ L (lindbladExactSol H γ L ρ₀ t)) t := by
  classical
  let ℒ := lindbladSuperop H γ L
  let Lc := LinearMap.toContinuousLinearMap ℒ
  have heq (s : ℝ) : NormedSpace.exp (s • Lc) ρ₀ = lindbladExactSol H γ L ρ₀ s := by
    ext i j
    let A : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := s • Lc
    have hAapp (X : Matrix n n ℂ) : A X = (s : ℂ) • ℒ X := by ext a b; exact Complex.real_smul
    have hpow (k : ℕ) : (A ^ k) ρ₀ = ((s : ℂ) ^ k) • ((ℒ ^ k) ρ₀) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hL : (A ^ (k + 1)) ρ₀ = A ((A ^ k) ρ₀) := by rw [pow_succ']; rfl
        have hR : ℒ ((ℒ ^ k) ρ₀) = (ℒ ^ (k + 1)) ρ₀ := by rw [pow_succ']; rfl
        rw [hL, ih, map_smul, hAapp, hR, smul_smul, ← pow_succ]
    let ev : (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) →+ ℂ :=
      { toFun := fun Φ ↦ Φ ρ₀ i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hev : Continuous ev :=
      (continuous_id.matrix_elem i j).comp
        (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) ρ₀).continuous
    have hev_app (Φ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) : ev Φ = Φ ρ₀ i j := rfl
    have hsumL2 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) * (s : ℂ) ^ k) * ((ℒ ^ k) ρ₀ i j))
        (NormedSpace.exp A ρ₀ i j) := by
      refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map ev hev).congr_fun fun k ↦ ?_
      rw [Function.comp_apply, hev_app, smul_apply, hpow]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact hsumL2.unique (hasSum_superopExp_apply s ℒ ρ₀ i j)
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Lc) ρ₀)
      ((Lc * NormedSpace.exp (t • Lc)) ρ₀) t :=
    ((ContinuousLinearMap.apply ℂ (Matrix n n ℂ) ρ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_exp_smul_const' Lc t)
  simp_rw [heq] at hd
  exact hd

/-- Continuity of the exact Lindblad trajectory $t \mapsto \rho(t)$. -/
theorem continuous_lindbladExactSol (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) : Continuous (lindbladExactSol H γ L ρ₀) := by
  classical
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_lindbladExactSol H γ L ρ₀ t).continuousAt

private lemma eq_lindbladExactSol_of_hasDerivWithinAt_Icc_aux
    (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    {ρ : ℝ → Matrix n n ℂ} {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b) (hρ0 : ρ 0 = ρ₀)
    (hderiv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt ρ (lindbladRhs H γ L (ρ s)) (Set.Icc a b) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : ρ t = lindbladExactSol H γ L ρ₀ t := by
  classical
  let Lc : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap ((lindbladSuperop H γ L).restrictScalars ℝ)
  let B : (Matrix n n ℂ →L[ℝ] Matrix n n ℂ) →L[ℝ] Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (ContinuousLinearMap.apply ℝ (Matrix n n ℂ)).flip
  let δ : ℝ → Matrix n n ℂ := fun s ↦ ρ s - lindbladExactSol H γ L ρ₀ s
  let g : ℝ → Matrix n n ℂ := fun s ↦ B (NormedSpace.exp ((-s) • Lc)) (δ s)
  have hg_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt g 0 (Set.Icc a b) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • Lc))
        (-(NormedSpace.exp ((-s) • Lc) * Lc)) s := by
      convert (hasDerivAt_exp_smul_const Lc (-s)).scomp s (hasDerivAt_id s).neg using 1
      · rfl
      · simp
    have hδ : HasDerivWithinAt δ (Lc (δ s)) (Set.Icc a b) s := by
      convert (hderiv s hs).fun_sub (hasDerivAt_lindbladExactSol H γ L ρ₀ s).hasDerivWithinAt
        using 1
      exact lindbladRhs_sub H γ L (ρ s) _
    convert B.hasDerivWithinAt_of_bilinear hexp.hasDerivWithinAt hδ using 1
    change (0 : Matrix n n ℂ) = NormedSpace.exp ((-s) • Lc) (Lc (δ s)) +
      (-(NormedSpace.exp ((-s) • Lc) * Lc)) (δ s)
    simp
  have hbound : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun _ _ ↦ by simp) h0 ht
  have hgt0 : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
  have hg0 : g 0 = 0 := by simp [g, B, δ, hρ0]
  let Et : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := NormedSpace.exp (t • Lc)
  have hap : Et (g t) = 0 := by rw [hgt0, hg0, map_zero]
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ →L[ℝ] Matrix n n ℂ) :=
    TauCeti.normedAlgebraRatOfReal
  have hcancel : Et (g t) = δ t := by
    change (NormedSpace.exp (t • Lc) * NormedSpace.exp ((-t) • Lc)) (δ t) = δ t
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl Lc).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    rfl
  exact sub_eq_zero.mp (hcancel.symm.trans hap)

/-- Uniqueness of solutions to the Lindblad initial-value problem on $[0, T]$: any trajectory
$\rho : \mathbb{R} \to M_n(\mathbb{C})$ with $\rho(0) = \rho_0$ and within-interval derivative
$\mathcal{L}(\rho(s))$ on $[0, T]$ agrees with `lindbladExactSol H γ L ρ₀` on $[0, T]$. -/
theorem eq_lindbladExactSol_of_hasDerivWithinAt_Icc
    (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    {ρ : ℝ → Matrix n n ℂ} {T : ℝ} (hρ0 : ρ 0 = ρ₀)
    (hderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt ρ (lindbladRhs H γ L (ρ s)) (Set.Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ρ t = lindbladExactSol H γ L ρ₀ t :=
  eq_lindbladExactSol_of_hasDerivWithinAt_Icc_aux H γ L ρ₀ ⟨le_rfl, ht.1.trans ht.2⟩ hρ0 hderiv ht

/-- Uniqueness of solutions to the Lindblad initial-value problem on $[0, T]$ under `HasDerivAt`.
-/
theorem eq_lindbladExactSol_of_hasDerivAt_Icc
    (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    {ρ : ℝ → Matrix n n ℂ} {T : ℝ} (hρ0 : ρ 0 = ρ₀)
    (hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivAt ρ (lindbladRhs H γ L (ρ s)) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ρ t = lindbladExactSol H γ L ρ₀ t := by
  classical
  exact eq_lindbladExactSol_of_hasDerivWithinAt_Icc H γ L ρ₀ hρ0
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) ht

/-- Global uniqueness of solutions to the Lindblad ODE on $\mathbb{R}$. -/
theorem eq_lindbladExactSol_of_hasDerivAt
    (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    {ρ : ℝ → Matrix n n ℂ} (hρ0 : ρ 0 = ρ₀)
    (hderiv : ∀ s : ℝ, HasDerivAt ρ (lindbladRhs H γ L (ρ s)) s) (t : ℝ) :
    ρ t = lindbladExactSol H γ L ρ₀ t := by
  classical
  rcases le_total 0 t with ht | ht
  · exact eq_lindbladExactSol_of_hasDerivWithinAt_Icc_aux H γ L ρ₀ ⟨le_rfl, ht⟩ hρ0
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) ⟨ht, le_rfl⟩
  · exact eq_lindbladExactSol_of_hasDerivWithinAt_Icc_aux H γ L ρ₀ ⟨ht, le_rfl⟩ hρ0
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) ⟨le_rfl, ht⟩

end Section1Semigroup

section Section1Vec

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- Matrix representation of the Lindblad generator on column-stacked vectors $n \times n \to
\mathbb{C}$:
$-\mathrm{i}(I \otimes H) + \mathrm{i}(H^\top \otimes I) + \sum_{k \in \kappa} \gamma_k
\bigl(\overline{L_k} \otimes L_k - \tfrac{1}{2}(I \otimes L_k^\dagger L_k) -
\tfrac{1}{2}(L_k^\top \overline{L_k} \otimes I)\bigr)$. -/
def lindbladVecMatrix (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  (-Complex.I) • ((1 : Matrix n n ℂ) ⊗ₖ H) + Complex.I • (Hᵀ ⊗ₖ (1 : Matrix n n ℂ)) +
    ∑ k : κ, (γ k : ℂ) •
      ((L k).map star ⊗ₖ L k -
        (1 / 2 : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ ((L k)ᴴ * L k)) -
        (1 / 2 : ℂ) • (((L k)ᵀ * (L k).map star) ⊗ₖ (1 : Matrix n n ℂ)))

/-- Definitional expansion of `lindbladVecMatrix`. -/
theorem lindbladVecMatrix_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    lindbladVecMatrix H γ L =
      (-Complex.I) • ((1 : Matrix n n ℂ) ⊗ₖ H) + Complex.I • (Hᵀ ⊗ₖ (1 : Matrix n n ℂ)) +
        ∑ k : κ, (γ k : ℂ) •
          ((L k).map star ⊗ₖ L k -
            (1 / 2 : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ ((L k)ᴴ * L k)) -
            (1 / 2 : ℂ) • (((L k)ᵀ * (L k).map star) ⊗ₖ (1 : Matrix n n ℂ))) := by rfl

/-- Column-stacking vectorization turns `lindbladRhs H γ L ρ` into matrix-vector multiplication
by `lindbladVecMatrix H γ L`. -/
theorem vec_lindbladRhs (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) :
    (lindbladRhs H γ L ρ).vec = lindbladVecMatrix H γ L *ᵥ ρ.vec := by
  have hH1 : ((1 : Matrix n n ℂ) ⊗ₖ H) *ᵥ ρ.vec = (H * ρ).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
  have hH2 : (Hᵀ ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ ρ.vec = (ρ * H).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose]
  rw [lindbladRhs_def, lindbladVecMatrix_def, Matrix.vec_add, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hH1, hH2, Matrix.vec_smul,
    Matrix.vec_sub, Matrix.vec_sum, Matrix.sum_mulVec]
  congr 1
  · ext p; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hL1 : ((L k).map star ⊗ₖ L k) *ᵥ ρ.vec = (L k * ρ * (L k)ᴴ).vec := by
      rw [Matrix.kronecker_mulVec_vec]; rfl
    have hL2 : ((1 : Matrix n n ℂ) ⊗ₖ ((L k)ᴴ * L k)) *ᵥ ρ.vec = ((L k)ᴴ * L k * ρ).vec := by
      rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
    have hL3 : (((L k)ᵀ * (L k).map star) ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ ρ.vec =
        (ρ * (L k)ᴴ * L k).vec := by
      have htr : ((L k)ᵀ * (L k).map star)ᵀ = (L k)ᴴ * L k := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; rfl
      rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, htr, Matrix.mul_assoc]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hL1, hL2, hL3, Matrix.vec_smul, Matrix.vec_sub, Matrix.vec_smul,
      Matrix.vec_add]
    ext p; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Vectorized differential equation $\frac{\mathrm{d}}{\mathrm{d}t}|\rho(t)\rangle =
\mathcal{L}|\rho(t)\rangle$ for the exact Lindblad solution. -/
theorem hasDerivAt_vec_lindbladExactSol (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ (lindbladExactSol H γ L ρ₀ s).vec)
      (lindbladVecMatrix H γ L *ᵥ (lindbladExactSol H γ L ρ₀ t).vec) t := by
  let vecLin : Matrix n n ℂ →ₗ[ℝ] (n × n → ℂ) :=
    { toFun := Matrix.vec, map_add' := Matrix.vec_add, map_smul' := fun r X ↦ Matrix.vec_smul r X }
  let vecCLM : Matrix n n ℂ →L[ℝ] (n × n → ℂ) := LinearMap.toContinuousLinearMap vecLin
  have hd := vecCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_lindbladExactSol H γ L ρ₀ t)
  rw [← vec_lindbladRhs]
  exact hd

end Section1Vec

/-! ### Section 2: Effective generator, variation of constants, FREE integrator, and Lyapunov form
-/

section Section2EffGen

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- Effective non-Hermitian generator $A := -\mathrm{i}H - \frac{1}{2}\sum_{k \in \kappa}
\gamma_k L_k^\dagger L_k$ of the Lindblad equation. -/
def effGen (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • H - (1 / 2 : ℂ) • ∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k)

/-- Definitional expansion of `effGen`. -/
theorem effGen_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    effGen H γ L = (-Complex.I) • H - (1 / 2 : ℂ) • ∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k) := by rfl

/-- When $H$ is Hermitian, the conjugate transpose of `effGen H γ L` equals
$\mathrm{i}H - \frac{1}{2}\sum_{k \in \kappa} \gamma_k L_k^\dagger L_k$. -/
theorem conjTranspose_effGen {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    (effGen H γ L)ᴴ = Complex.I • H - (1 / 2 : ℂ) • ∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k) := by
  simp only [effGen_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
    RCLike.star_def, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, map_div₀, map_one,
    map_ofNat]

/-- When $H$ is Hermitian, $A + A^\dagger = -\sum_{k \in \kappa} \gamma_k L_k^\dagger L_k$. -/
theorem effGen_add_conjTranspose {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    effGen H γ L + (effGen H γ L)ᴴ = -∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k) := by
  rw [conjTranspose_effGen hH, effGen_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Standard-form decomposition of the Lindblad generator via $A = \mathrm{effGen}(H, \gamma, L)$:
for Hermitian $H$, $\mathcal{L}(\rho) = A\rho + \rho A^\dagger + \sum_{k \in \kappa}
\gamma_k L_k \rho L_k^\dagger$. -/
theorem lindbladRhs_eq_effGen {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    lindbladRhs H γ L ρ =
      effGen H γ L * ρ + ρ * (effGen H γ L)ᴴ +
        ∑ k : κ, (γ k : ℂ) • (L k * ρ * (L k)ᴴ) := by
  rw [lindbladRhs_def, conjTranspose_effGen hH, effGen_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    neg_mul]
  have hsum : (-(1 / 2 : ℂ) * ∑ k : κ, (γ k : ℂ) * ((L k)ᴴ * (L k * ρ)) i j) +
      (-(1 / 2 : ℂ) * ∑ k : κ, (γ k : ℂ) * (ρ * ((L k)ᴴ * L k)) i j) +
        ∑ k : κ, (γ k : ℂ) * (L k * (ρ * (L k)ᴴ)) i j =
      ∑ k : κ, (γ k : ℂ) * ((L k * (ρ * (L k)ᴴ)) i j -
        (1 / 2 : ℂ) * (((L k)ᴴ * (L k * ρ)) i j + (ρ * ((L k)ᴴ * L k)) i j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination -hsum

private lemma re_eigenvalue_neg_of_add_conjTranspose_eq_neg_posDef [DecidableEq n]
    {M G : Matrix n n ℂ} (hMG : M + Mᴴ = -G) (hG : G.PosDef)
    {μ : ℂ} (hroot : Polynomial.IsRoot M.charpoly μ) : μ.re < 0 := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  have hMv : M *ᵥ v = μ • v := by
    have hsc : Matrix.scalar n μ *ᵥ v = μ • v := by simp [Matrix.scalar_apply]
    rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at hzv
    exact hzv.symm
  have h1 : star v ⬝ᵥ (M *ᵥ v) = μ * (star v ⬝ᵥ v) := by
    rw [hMv, dotProduct_smul, smul_eq_mul]
  have hvv : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
  have h2 : star v ⬝ᵥ (Mᴴ *ᵥ v) = star μ * (star v ⬝ᵥ v) := by
    have hst : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum,
        star_mul', Pi.star_apply, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hst, h1, star_mul', hvv]
  have hsum : (μ + star μ) * (star v ⬝ᵥ v) = -(star v ⬝ᵥ (G *ᵥ v)) := by
    calc (μ + star μ) * (star v ⬝ᵥ v)
        = star v ⬝ᵥ ((M + Mᴴ) *ᵥ v) := by
          rw [add_mul, ← h1, ← h2, Matrix.add_mulVec, dotProduct_add]
      _ = -(star v ⬝ᵥ (G *ᵥ v)) := by rw [hMG, Matrix.neg_mulVec, dotProduct_neg]
  have hG_pos : 0 < (star v ⬝ᵥ (G *ᵥ v)).re := by simpa using hG.re_dotProduct_pos hv
  have hv_pos : 0 < (star v ⬝ᵥ v).re := by
    simpa using (Matrix.PosDef.one (n := n) (R := ℂ)).re_dotProduct_pos hv
  have hv_im : (star v ⬝ᵥ v).im = 0 := Complex.conj_eq_iff_im.mp (by rwa [← RCLike.star_def])
  have hre : 2 * μ.re * (star v ⬝ᵥ v).re = -(star v ⬝ᵥ (G *ᵥ v)).re := by
    have h0 := congrArg Complex.re hsum
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, RCLike.star_def, Complex.conj_re,
      Complex.conj_im, hv_im, mul_zero, sub_zero, Complex.neg_re] at h0
    linarith
  nlinarith

private lemma isCoprime_charpoly_effGen_neg_conjTranspose [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {γ : κ → ℝ} {L : κ → Matrix n n ℂ}
    (hPD : (∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k)).PosDef) :
    IsCoprime (effGen H γ L).charpoly (-(effGen H γ L)ᴴ).charpoly := by
  let A := effGen H γ L
  refine EuclideanDomain.isCoprime_of_dvd
    (fun h ↦ (Matrix.charpoly_monic A).ne_zero h.1) fun d hdu _ hp hq ↦ ?_
  have hd_deg : d.degree ≠ 0 := mt Polynomial.isUnit_iff_degree_eq_zero.mpr hdu
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root d hd_deg
  have hre_neg : μ.re < 0 :=
    re_eigenvalue_neg_of_add_conjTranspose_eq_neg_posDef
      (effGen_add_conjTranspose hH γ L) hPD (hμ.dvd hp)
  have hμB : Polynomial.IsRoot (-Aᴴ).charpoly μ := hμ.dvd hq
  have hμAH : Polynomial.IsRoot (Aᴴ).charpoly (-μ) := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hμB ⊢
    have hmat : Matrix.scalar n (-μ) - Aᴴ = -(Matrix.scalar n μ - (-Aᴴ)) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]; ring
    rw [hmat, Matrix.det_neg, hμB, mul_zero]
  have hAH_add : Aᴴ + (Aᴴ)ᴴ = -∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k) := by
    rw [Matrix.conjTranspose_conjTranspose, add_comm, effGen_add_conjTranspose hH γ L]
  have hre_pos : (-μ).re < 0 :=
    re_eigenvalue_neg_of_add_conjTranspose_eq_neg_posDef hAH_add hPD hμAH
  linarith [Complex.neg_re μ]

/-- Unique solvability of the algebraic Lyapunov equation $A W + W A^\dagger = C$ when $H$ is
Hermitian and $\sum_{k \in \kappa} \gamma_k L_k^\dagger L_k$ is positive definite. -/
theorem existsUnique_lyapunov_of_posDef {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} {L : κ → Matrix n n ℂ}
    (hPD : (∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k)).PosDef) (C : Matrix n n ℂ) :
    ∃! W : Matrix n n ℂ, effGen H γ L * W + W * (effGen H γ L)ᴴ = C := by
  classical
  have hcop := isCoprime_charpoly_effGen_neg_conjTranspose hH hPD
  simpa [sub_neg_eq_add] using
    Matrix.existsUnique_sylvester_of_isCoprime_charpoly (effGen H γ L) (-(effGen H γ L)ᴴ) hcop C

/-- Uniqueness of solutions to the algebraic Lyapunov equation $A W + W A^\dagger = C$ when $H$
is Hermitian and $\sum_{k \in \kappa} \gamma_k L_k^\dagger L_k$ is positive definite. -/
theorem lyapunov_unique_of_posDef {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} {L : κ → Matrix n n ℂ}
    (hPD : (∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k)).PosDef)
    {W₁ W₂ C : Matrix n n ℂ}
    (hW₁ : effGen H γ L * W₁ + W₁ * (effGen H γ L)ᴴ = C)
    (hW₂ : effGen H γ L * W₂ + W₂ * (effGen H γ L)ᴴ = C) : W₁ = W₂ :=
  (existsUnique_lyapunov_of_posDef hH hPD C).unique hW₁ hW₂

private lemma trace_sum_dissipator_eq_neg_lyapunov {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (W : Matrix n n ℂ) :
    (∑ k : κ, (γ k : ℂ) • (L k * W * (L k)ᴴ)).trace =
      -(effGen H γ L * W + W * (effGen H γ L)ᴴ).trace := by
  rw [Matrix.trace_sum]
  have hcyc (k : κ) : ((γ k : ℂ) • (L k * W * (L k)ᴴ)).trace =
      (((γ k : ℂ) • ((L k)ᴴ * L k)) * W).trace := by
    rw [Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_mul_cycle (L k) W ((L k)ᴴ), Matrix.mul_assoc]
  simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul]
  have hAA : ∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k) = -(effGen H γ L + (effGen H γ L)ᴴ) :=
    (neg_eq_iff_eq_neg.mpr (effGen_add_conjTranspose hH γ L)).symm
  rw [hAA, Matrix.neg_mul, Matrix.trace_neg, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_mul_comm ((effGen H γ L)ᴴ) W, ← Matrix.trace_add]

end Section2EffGen

section Section2Integrators

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Conjugate transposition commutes with real-time matrix exponentiation:
$(\exp(t M))^\dagger = \exp(t M^\dagger)$. -/
theorem conjTranspose_exp_smul (t : ℝ) (M : Matrix n n ℂ) :
    (NormedSpace.exp (t • M))ᴴ = NormedSpace.exp (t • Mᴴ) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial]

private lemma continuous_exp_smul (M : Matrix n n ℂ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • M)) :=
  (differentiable_exp_smul_const ℝ M).continuous

private lemma intervalIntegral_const_mul (M : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : ∫ s in a..b, M * f s = M * ∫ s in a..b, f s := by
  have hint : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b
  simpa using (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) M).intervalIntegral_comp_comm hint

private lemma intervalIntegral_mul_const (N : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : ∫ s in a..b, f s * N = (∫ s in a..b, f s) * N := by
  have hint : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b
  simpa using ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip N).intervalIntegral_comp_comm hint

private lemma intervalIntegral_conj_const (M N : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : ∫ s in a..b, M * f s * N = M * (∫ s in a..b, f s) * N := by
  have hM : Continuous (fun s ↦ M * f s) := continuous_const.mul hf
  rw [intervalIntegral_mul_const N hM a b, intervalIntegral_const_mul M hf a b]

private lemma conjTranspose_intervalIntegral {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : (∫ s in a..b, f s)ᴴ = ∫ s in a..b, (f s)ᴴ := by
  let starLin : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by simp }
  have hint : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b
  exact ((LinearMap.toContinuousLinearMap starLin).intervalIntegral_comp_comm hint).symm

private lemma posSemidef_intervalIntegral {f : ℝ → Matrix n n ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : Continuous f) (hpsd : ∀ s ∈ Set.Icc 0 τ, (f s).PosSemidef) :
    (∫ s in (0 : ℝ)..τ, f s).PosSemidef := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 τ := hf.intervalIntegrable 0 τ
  have hHerm : (∫ s in (0 : ℝ)..τ, f s).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_intervalIntegral hf 0 τ]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hτ] at hs; exact (hpsd s hs).isHermitian.eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let quadLin : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ star x ⬝ᵥ (M *ᵥ x)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply, Complex.real_smul] }
  let quadCLM : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap quadLin
  have hquad : star x ⬝ᵥ ((∫ s in (0 : ℝ)..τ, f s) *ᵥ x) =
      ∫ s in (0 : ℝ)..τ, star x ⬝ᵥ (f s *ᵥ x) := (quadCLM.intervalIntegral_comp_comm hint).symm
  have hq_int : IntervalIntegrable (fun s ↦ star x ⬝ᵥ (f s *ᵥ x)) MeasureTheory.volume 0 τ :=
    (quadCLM.continuous.comp hf).intervalIntegrable 0 τ
  have hre : (∫ s in (0 : ℝ)..τ, star x ⬝ᵥ (f s *ᵥ x)).re =
      ∫ s in (0 : ℝ)..τ, (star x ⬝ᵥ (f s *ᵥ x)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hq_int).symm
  have him : (∫ s in (0 : ℝ)..τ, star x ⬝ᵥ (f s *ᵥ x)).im =
      ∫ s in (0 : ℝ)..τ, (star x ⬝ᵥ (f s *ᵥ x)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hq_int).symm
  rw [hquad, Complex.nonneg_iff, hre, him]
  refine ⟨intervalIntegral.integral_nonneg hτ fun s hs ↦
      (Complex.nonneg_iff.mp ((hpsd s hs).dotProduct_mulVec_nonneg x)).1, ?_⟩
  have hzero : ∫ s in (0 : ℝ)..τ, (star x ⬝ᵥ (f s *ᵥ x)).im = ∫ _ in (0 : ℝ)..τ, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ] at hs
      exact (Complex.nonneg_iff.mp ((hpsd s hs).dotProduct_mulVec_nonneg x)).2.symm
  rw [hzero, intervalIntegral.integral_zero]

/-- Derivative of $s \mapsto \mathrm{e}^{sM} \rho \mathrm{e}^{sM^\dagger}$ in inner-generator
form $\mathrm{e}^{sM}(M\rho + \rho M^\dagger)\mathrm{e}^{sM^\dagger}$. -/
theorem hasDerivAt_exp_smul_conj (M ρ : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M) * ρ * (NormedSpace.exp (u • M))ᴴ)
      (NormedSpace.exp (s • M) * (M * ρ + ρ * Mᴴ) * (NormedSpace.exp (s • M))ᴴ) s := by
  have hL := (hasDerivAt_exp_smul_const M s).mul_const ρ
  have hR : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • M))ᴴ)
      (Mᴴ * (NormedSpace.exp (s • M))ᴴ) s := by
    simp_rw [conjTranspose_exp_smul]; exact hasDerivAt_exp_smul_const' (Mᴴ) s
  convert hL.fun_mul hR using 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Derivative of $s \mapsto \mathrm{e}^{sM} \rho \mathrm{e}^{sM^\dagger}$ in outer-Lyapunov
form $M(\mathrm{e}^{sM}\rho\mathrm{e}^{sM^\dagger}) +
(\mathrm{e}^{sM}\rho\mathrm{e}^{sM^\dagger})M^\dagger$. -/
theorem hasDerivAt_exp_smul_conj_outer (M ρ : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M) * ρ * (NormedSpace.exp (u • M))ᴴ)
      (M * (NormedSpace.exp (s • M) * ρ * (NormedSpace.exp (s • M))ᴴ) +
        (NormedSpace.exp (s • M) * ρ * (NormedSpace.exp (s • M))ᴴ) * Mᴴ) s := by
  have hL := (hasDerivAt_exp_smul_const' M s).mul_const ρ
  have hR : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • M))ᴴ)
      ((NormedSpace.exp (s • M))ᴴ * Mᴴ) s := by
    simp_rw [conjTranspose_exp_smul]; exact hasDerivAt_exp_smul_const (Mᴴ) s
  convert hL.fun_mul hR using 1
  simp only [Matrix.mul_assoc]

/-- Exact Duhamel variation-of-constants formula for the continuous-time Lindblad equation over
any time step $\tau \in \mathbb{R}$ starting at $t_0 \in \mathbb{R}$. -/
theorem lindbladExactSol_add_eq_variation_of_constants {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) (t₀ τ : ℝ) :
    let A := effGen H γ L
    lindbladExactSol H γ L ρ₀ (t₀ + τ) =
      NormedSpace.exp (τ • A) * lindbladExactSol H γ L ρ₀ t₀ * (NormedSpace.exp (τ • A))ᴴ +
        ∑ k : κ, (γ k : ℂ) •
          ∫ s in (0 : ℝ)..τ,
            NormedSpace.exp ((τ - s) • A) *
              (L k * lindbladExactSol H γ L ρ₀ (t₀ + s) * (L k)ᴴ) *
              (NormedSpace.exp ((τ - s) • A))ᴴ := by
  intro A
  let F : ℝ → Matrix n n ℂ := fun s ↦
    NormedSpace.exp ((τ - s) • A) * lindbladExactSol H γ L ρ₀ (t₀ + s) *
      (NormedSpace.exp ((τ - s) • A))ᴴ
  let G : κ → ℝ → Matrix n n ℂ := fun k s ↦
    NormedSpace.exp ((τ - s) • A) *
      (L k * lindbladExactSol H γ L ρ₀ (t₀ + s) * (L k)ᴴ) *
      (NormedSpace.exp ((τ - s) • A))ᴴ
  have hF_deriv (s : ℝ) : HasDerivAt F (∑ k : κ, (γ k : ℂ) • G k s) s := by
    have hsub : HasDerivAt (fun u : ℝ ↦ τ - u) (-1 : ℝ) s := (hasDerivAt_id s).const_sub τ
    have hadd : HasDerivAt (fun u : ℝ ↦ t₀ + u) (1 : ℝ) s := (hasDerivAt_id s).const_add t₀
    have hE1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((τ - u) • A))
        (-(NormedSpace.exp ((τ - s) • A) * A)) s := by
      convert (hasDerivAt_exp_smul_const A (τ - s)).scomp s hsub using 1
      · rfl
      · simp
    have hρ : HasDerivAt (fun u : ℝ ↦ lindbladExactSol H γ L ρ₀ (t₀ + u))
        (lindbladRhs H γ L (lindbladExactSol H γ L ρ₀ (t₀ + s))) s := by
      convert (hasDerivAt_lindbladExactSol H γ L ρ₀ (t₀ + s)).scomp s hadd using 1
      · rfl
      · simp
    have hE2 : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp ((τ - u) • A))ᴴ)
        (-(Aᴴ * (NormedSpace.exp ((τ - s) • A))ᴴ)) s := by
      simp_rw [conjTranspose_exp_smul]
      convert (hasDerivAt_exp_smul_const' (Aᴴ) (τ - s)).scomp s hsub using 1
      · rfl
      · simp
    convert (hE1.fun_mul hρ).fun_mul hE2 using 1
    rw [lindbladRhs_eq_effGen hH]
    simp only [G, A, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
      Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    abel
  have hG_cont (k : κ) : Continuous (G k) := by
    have hE : Continuous (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A)) :=
      (continuous_exp_smul A).comp (continuous_const.sub continuous_id)
    have hρ : Continuous (fun s : ℝ ↦ lindbladExactSol H γ L ρ₀ (t₀ + s)) :=
      (continuous_lindbladExactSol H γ L ρ₀).comp (continuous_const.add continuous_id)
    exact (hE.mul ((continuous_const.mul hρ).mul continuous_const)).mul (continuous_star.comp hE)
  have hsum_cont : Continuous (fun s : ℝ ↦ ∑ k : κ, (γ k : ℂ) • G k s) :=
    continuous_finsetSum _ fun k _ ↦ (hG_cont k).const_smul (γ k : ℂ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
    (hsum_cont.intervalIntegrable 0 τ)
  have hsum_int : ∫ s in (0 : ℝ)..τ, ∑ k : κ, (γ k : ℂ) • G k s =
      ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ, G k s := by
    rw [intervalIntegral.integral_finsetSum (f := fun k s ↦ (γ k : ℂ) • G k s) fun k _ ↦
      ((hG_cont k).const_smul (γ k : ℂ)).intervalIntegrable 0 τ]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_smul (γ k : ℂ) (G k)
  have hFτ : F τ = lindbladExactSol H γ L ρ₀ (t₀ + τ) := by
    simp [F, sub_self, NormedSpace.exp_zero]
  have hF0 : F 0 =
      NormedSpace.exp (τ • A) * lindbladExactSol H γ L ρ₀ t₀ * (NormedSpace.exp (τ • A))ᴴ := by
    simp [F]
  rw [hsum_int, hFτ, hF0] at hftc
  rw [sub_eq_iff_eq_add.mp hftc.symm, add_comm]

/-- Iterated variation-of-constants remainder $R_{n,1}$ over a step $[t_n, t_n + \tau]$. -/
def freeRemainder1 (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) : Matrix n n ℂ :=
  let A := effGen H γ L
  ∑ k : κ, ∑ j : κ, ((γ k : ℂ) * (γ j : ℂ)) •
    ∫ s in (0 : ℝ)..τ,
      NormedSpace.exp ((τ - s) • A) *
        (L k *
          (∫ v in (0 : ℝ)..s,
            NormedSpace.exp ((s - v) • A) *
              (L j * lindbladExactSol H γ L ρ₀ (t_n + v) * (L j)ᴴ) *
              (NormedSpace.exp ((s - v) • A))ᴴ) *
          (L k)ᴴ) *
        (NormedSpace.exp ((τ - s) • A))ᴴ

/-- Definitional expansion of `freeRemainder1`. -/
theorem freeRemainder1_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) :
    freeRemainder1 H γ L ρ₀ t_n τ =
      let A := effGen H γ L
      ∑ k : κ, ∑ j : κ, ((γ k : ℂ) * (γ j : ℂ)) •
        ∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - s) • A) *
            (L k *
              (∫ v in (0 : ℝ)..s,
                NormedSpace.exp ((s - v) • A) *
                  (L j * lindbladExactSol H γ L ρ₀ (t_n + v) * (L j)ᴴ) *
                  (NormedSpace.exp ((s - v) • A))ᴴ) *
              (L k)ᴴ) *
            (NormedSpace.exp ((τ - s) • A))ᴴ := by rfl

private lemma continuous_inner_voc_integral (A M H : Matrix n n ℂ) (γ : κ → ℝ)
    (L : κ → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) (t_n : ℝ) :
    Continuous fun s : ℝ ↦
      ∫ v in (0 : ℝ)..s,
        NormedSpace.exp ((s - v) • A) *
          (M * lindbladExactSol H γ L ρ₀ (t_n + v) * Mᴴ) *
          (NormedSpace.exp ((s - v) • A))ᴴ := by
  let g : ℝ → Matrix n n ℂ := fun v ↦
    NormedSpace.exp ((-v) • A) * (M * lindbladExactSol H γ L ρ₀ (t_n + v) * Mᴴ) *
      (NormedSpace.exp ((-v) • A))ᴴ
  have hg_cont : Continuous g := by
    have hE : Continuous (fun v : ℝ ↦ NormedSpace.exp ((-v) • A)) :=
      (continuous_exp_smul A).comp continuous_id.neg
    have hρ : Continuous (fun v : ℝ ↦ lindbladExactSol H γ L ρ₀ (t_n + v)) :=
      (continuous_lindbladExactSol H γ L ρ₀).comp (continuous_const.add continuous_id)
    exact (hE.mul ((continuous_const.mul hρ).mul continuous_const)).mul (continuous_star.comp hE)
  have hprim : Continuous (fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, g v) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  have heq (s : ℝ) : (∫ v in (0 : ℝ)..s,
        NormedSpace.exp ((s - v) • A) *
          (M * lindbladExactSol H γ L ρ₀ (t_n + v) * Mᴴ) *
          (NormedSpace.exp ((s - v) • A))ᴴ) =
      NormedSpace.exp (s • A) * (∫ v in (0 : ℝ)..s, g v) * (NormedSpace.exp (s • A))ᴴ := by
    rw [← intervalIntegral_conj_const _ _ hg_cont 0 s]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hexp : NormedSpace.exp ((s - v) • A) =
        NormedSpace.exp (s • A) * NormedSpace.exp ((-v) • A) := by
      rw [sub_eq_add_neg, add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right (-v))
    simp only [g, hexp, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [heq]
  exact ((continuous_exp_smul A).mul hprim).mul (continuous_star.comp (continuous_exp_smul A))

/-- Iterated variation-of-constants expansion of the exact Lindblad solution over $[t_n, t_n +
\tau]$ with remainder `freeRemainder1`. -/
theorem lindbladExactSol_add_eq_iterated_voc {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) :
    let A := effGen H γ L
    lindbladExactSol H γ L ρ₀ (t_n + τ) =
      NormedSpace.exp (τ • A) * lindbladExactSol H γ L ρ₀ t_n * (NormedSpace.exp (τ • A))ᴴ +
        (∑ k : κ, (γ k : ℂ) •
          ∫ s in (0 : ℝ)..τ,
            NormedSpace.exp ((τ - s) • A) *
              (L k *
                (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
                  (NormedSpace.exp (s • A))ᴴ) *
                (L k)ᴴ) *
              (NormedSpace.exp ((τ - s) • A))ᴴ) +
        freeRemainder1 H γ L ρ₀ t_n τ := by
  intro A
  rw [lindbladExactSol_add_eq_variation_of_constants hH γ L ρ₀ t_n τ, add_assoc]
  congr 1
  let T1 : κ → ℝ → Matrix n n ℂ := fun k s ↦
    NormedSpace.exp ((τ - s) • A) *
      (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
        (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) *
      (NormedSpace.exp ((τ - s) • A))ᴴ
  let T2 : κ → κ → ℝ → Matrix n n ℂ := fun k j s ↦
    NormedSpace.exp ((τ - s) • A) *
      (L k *
        (∫ v in (0 : ℝ)..s,
          NormedSpace.exp ((s - v) • A) *
            (L j * lindbladExactSol H γ L ρ₀ (t_n + v) * (L j)ᴴ) *
            (NormedSpace.exp ((s - v) • A))ᴴ) *
        (L k)ᴴ) *
      (NormedSpace.exp ((τ - s) • A))ᴴ
  have hE : Continuous (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A)) :=
    (continuous_exp_smul A).comp (continuous_const.sub continuous_id)
  have hT1_cont (k : κ) : Continuous (T1 k) := by
    have hinner : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
          (NormedSpace.exp (s • A))ᴴ) :=
      ((continuous_exp_smul A).mul continuous_const).mul
        (continuous_star.comp (continuous_exp_smul A))
    exact (hE.mul ((continuous_const.mul hinner).mul continuous_const)).mul
      (continuous_star.comp hE)
  have hT2_cont (k j : κ) : Continuous (T2 k j) :=
    (hE.mul ((continuous_const.mul
      (continuous_inner_voc_integral A (L j) H γ L ρ₀ t_n)).mul continuous_const)).mul
      (continuous_star.comp hE)
  have hsplit (k : κ) :
      (∫ s in (0 : ℝ)..τ,
        NormedSpace.exp ((τ - s) • A) *
          (L k * lindbladExactSol H γ L ρ₀ (t_n + s) * (L k)ᴴ) *
          (NormedSpace.exp ((τ - s) • A))ᴴ) =
      (∫ s in (0 : ℝ)..τ, T1 k s) + ∑ j : κ, (γ j : ℂ) • ∫ s in (0 : ℝ)..τ, T2 k j s := by
    have hpt (s : ℝ) :
        NormedSpace.exp ((τ - s) • A) *
          (L k * lindbladExactSol H γ L ρ₀ (t_n + s) * (L k)ᴴ) *
          (NormedSpace.exp ((τ - s) • A))ᴴ =
        T1 k s + ∑ j : κ, (γ j : ℂ) • T2 k j s := by
      rw [lindbladExactSol_add_eq_variation_of_constants hH γ L ρ₀ t_n s]
      simp only [T1, T2, A, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hpt]
    have hsum_cont : Continuous (fun s : ℝ ↦ ∑ j : κ, (γ j : ℂ) • T2 k j s) :=
      continuous_finsetSum _ fun j _ ↦ (hT2_cont k j).const_smul (γ j : ℂ)
    rw [intervalIntegral.integral_add ((hT1_cont k).intervalIntegrable 0 τ)
      (hsum_cont.intervalIntegrable 0 τ)]
    congr 1
    rw [intervalIntegral.integral_finsetSum (f := fun j s ↦ (γ j : ℂ) • T2 k j s) fun j _ ↦
      ((hT2_cont k j).const_smul (γ j : ℂ)).intervalIntegrable 0 τ]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_smul (γ j : ℂ) (T2 k j)
  have hsum_eq : (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
        NormedSpace.exp ((τ - s) • A) *
          (L k * lindbladExactSol H γ L ρ₀ (t_n + s) * (L k)ᴴ) *
          (NormedSpace.exp ((τ - s) • A))ᴴ) =
      (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ, T1 k s) +
        ∑ k : κ, (γ k : ℂ) • ∑ j : κ, (γ j : ℂ) • ∫ s in (0 : ℝ)..τ, T2 k j s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hsplit k, smul_add]
  change (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
      NormedSpace.exp ((τ - s) • A) *
        (L k * lindbladExactSol H γ L ρ₀ (t_n + s) * (L k)ᴴ) *
        (NormedSpace.exp ((τ - s) • A))ᴴ) =
    (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ, T1 k s) + freeRemainder1 H γ L ρ₀ t_n τ
  rw [hsum_eq]; congr 1; rw [freeRemainder1_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_smul (γ k : ℂ) (γ j : ℂ) _

/-- Single-step map of the Full-Rank Exponential Euler (FREE) integrator:
$\rho \mapsto \mathrm{e}^{\tau A} \rho \mathrm{e}^{\tau A^\dagger} + \sum_{k \in \kappa} \gamma_k
\int_0^\tau L_k \mathrm{e}^{s A} \rho \mathrm{e}^{s A^\dagger} L_k^\dagger \,\mathrm{d}s$. -/
def freeStep (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  let A := effGen H γ L
  NormedSpace.exp (τ • A) * ρ * (NormedSpace.exp (τ • A))ᴴ +
    ∑ k : κ, (γ k : ℂ) •
      ∫ s in (0 : ℝ)..τ,
        L k * (NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ

/-- Definitional expansion of `freeStep`. -/
theorem freeStep_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ : Matrix n n ℂ) :
    freeStep H γ L τ ρ =
      let A := effGen H γ L
      NormedSpace.exp (τ • A) * ρ * (NormedSpace.exp (τ • A))ᴴ +
        ∑ k : κ, (γ k : ℂ) •
          ∫ s in (0 : ℝ)..τ,
            L k * (NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ := by rfl

@[simp]
theorem freeStep_zero (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (τ : ℝ) :
    freeStep H γ L τ 0 = 0 := by simp [freeStep]

@[simp]
theorem freeStep_zero_step (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) : freeStep H γ L 0 ρ = ρ := by simp [freeStep, NormedSpace.exp_zero]

private lemma continuous_freeStep_integrand (A Lk ρ : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦
      Lk * (NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ) * Lkᴴ :=
  (continuous_const.mul (((continuous_exp_smul A).mul continuous_const).mul
    (continuous_star.comp (continuous_exp_smul A)))).mul continuous_const

/-- Additivity of the FREE single-step operator `freeStep` in $\rho$. -/
theorem freeStep_add (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₁ ρ₂ : Matrix n n ℂ) :
    freeStep H γ L τ (ρ₁ + ρ₂) = freeStep H γ L τ ρ₁ + freeStep H γ L τ ρ₂ := by
  let A := effGen H γ L
  rw [freeStep_def, freeStep_def, freeStep_def]; dsimp only
  have h1 : NormedSpace.exp (τ • A) * (ρ₁ + ρ₂) * (NormedSpace.exp (τ • A))ᴴ =
      NormedSpace.exp (τ • A) * ρ₁ * (NormedSpace.exp (τ • A))ᴴ +
        NormedSpace.exp (τ • A) * ρ₂ * (NormedSpace.exp (τ • A))ᴴ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  have h2 : (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
        L k * (NormedSpace.exp (s • A) * (ρ₁ + ρ₂) * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) =
      (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
        L k * (NormedSpace.exp (s • A) * ρ₁ * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) +
      ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
        L k * (NormedSpace.exp (s • A) * ρ₂ * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpt (s : ℝ) :
        L k * (NormedSpace.exp (s • A) * (ρ₁ + ρ₂) * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ =
          L k * (NormedSpace.exp (s • A) * ρ₁ * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ +
          L k * (NormedSpace.exp (s • A) * ρ₂ * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
      ((continuous_freeStep_integrand A (L k) ρ₁).intervalIntegrable 0 τ)
      ((continuous_freeStep_integrand A (L k) ρ₂).intervalIntegrable 0 τ), smul_add]
  change NormedSpace.exp (τ • A) * (ρ₁ + ρ₂) * (NormedSpace.exp (τ • A))ᴴ + _ =
    (NormedSpace.exp (τ • A) * ρ₁ * (NormedSpace.exp (τ • A))ᴴ + _) +
    (NormedSpace.exp (τ • A) * ρ₂ * (NormedSpace.exp (τ • A))ᴴ + _)
  rw [h1, h2]; abel

/-- $\mathbb{C}$-homogeneity of the FREE single-step operator `freeStep` in $\rho$. -/
theorem freeStep_smul (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (c : ℂ) (ρ : Matrix n n ℂ) :
    freeStep H γ L τ (c • ρ) = c • freeStep H γ L τ ρ := by
  let A := effGen H γ L
  rw [freeStep_def, freeStep_def]; dsimp only
  simp only [Matrix.mul_smul, Matrix.smul_mul, intervalIntegral.integral_smul, smul_add,
    Finset.smul_sum, smul_comm (γ _ : ℂ) c]

/-- Subtraction linearity of the FREE single-step operator `freeStep` in $\rho$. -/
theorem freeStep_sub (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₁ ρ₂ : Matrix n n ℂ) :
    freeStep H γ L τ (ρ₁ - ρ₂) = freeStep H γ L τ ρ₁ - freeStep H γ L τ ρ₂ := by
  have hneg : freeStep H γ L τ (-ρ₂) = -freeStep H γ L τ ρ₂ := by
    simpa using freeStep_smul H γ L τ (-1 : ℂ) ρ₂
  rw [sub_eq_add_neg, freeStep_add, hneg, ← sub_eq_add_neg]

/-- Conjugate transposition commutes with `freeStep`:
$(\mathrm{freeStep}(\rho))^\dagger = \mathrm{freeStep}(\rho^\dagger)$. -/
theorem conjTranspose_freeStep (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ : Matrix n n ℂ) :
    (freeStep H γ L τ ρ)ᴴ = freeStep H γ L τ ρᴴ := by
  rw [freeStep_def, freeStep_def]; dsimp only
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum]
  congr 1
  · simp [Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      conjTranspose_intervalIntegral (continuous_freeStep_integrand (effGen H γ L) (L k) ρ) 0 τ]
    congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [Matrix.mul_assoc]

/-- The FREE single-step operator preserves Hermitian matrices. -/
theorem isHermitian_freeStep (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (freeStep H γ L τ ρ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_freeStep, hρ.eq]

/-- Iterates $\{\rho_m\}_{m \ge 0}$ of the Full-Rank Exponential Euler (FREE) integrator with
step size $\tau$ and initial matrix $\rho_0$. -/
def freeIter (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => ρ₀
  | m + 1 => freeStep H γ L τ (freeIter H γ L τ ρ₀ m)

@[simp, grind =]
theorem freeIter_zero (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) : freeIter H γ L τ ρ₀ 0 = ρ₀ := by rfl

@[simp, grind =]
theorem freeIter_succ (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) :
    freeIter H γ L τ ρ₀ (m + 1) = freeStep H γ L τ (freeIter H γ L τ ρ₀ m) := by rfl

/-- Definitional iterate formula for `freeIter`. -/
theorem freeIter_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) :
    freeIter H γ L τ ρ₀ m = (freeStep H γ L τ)^[m] ρ₀ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [freeIter_succ, ih, Function.iterate_succ_apply']

/-! ### Standard exponential Euler scheme and qubit trace non-preservation witness -/

/-- Single-step map of the standard exponential Euler integrator obtained by freezing
$\rho(t_n + s) \approx \rho_n$ inside the exact variation-of-constants integral:
$\mathrm{e}^{\tau A}\rho\,\mathrm{e}^{\tau A^\dagger} + \sum_{k \in \kappa} \gamma_k \int_0^\tau
\mathrm{e}^{(\tau - s)A} L_k \rho L_k^\dagger \mathrm{e}^{(\tau - s)A^\dagger}\,\mathrm{d}s$. -/
def stdExpEulerStep (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  let A := effGen H γ L
  NormedSpace.exp (τ • A) * ρ * (NormedSpace.exp (τ • A))ᴴ +
    ∑ k : κ, (γ k : ℂ) •
      ∫ s in (0 : ℝ)..τ,
        NormedSpace.exp ((τ - s) • A) * (L k * ρ * (L k)ᴴ) * (NormedSpace.exp ((τ - s) • A))ᴴ

/-- Definitional expansion of `stdExpEulerStep`. -/
theorem stdExpEulerStep_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ : Matrix n n ℂ) :
    stdExpEulerStep H γ L τ ρ =
      let A := effGen H γ L
      NormedSpace.exp (τ • A) * ρ * (NormedSpace.exp (τ • A))ᴴ +
        ∑ k : κ, (γ k : ℂ) •
          ∫ s in (0 : ℝ)..τ,
            NormedSpace.exp ((τ - s) • A) * (L k * ρ * (L k)ᴴ) *
              (NormedSpace.exp ((τ - s) • A))ᴴ := by rfl

/-- Change-of-variables equivalence $u = \tau - s$ for `stdExpEulerStep`, rewriting the
convolution weight $\mathrm{e}^{(\tau - s)A}$ as $\mathrm{e}^{s A}$. -/
theorem stdExpEulerStep_eq_integral_exp_smul (H : Matrix n n ℂ) (γ : κ → ℝ)
    (L : κ → Matrix n n ℂ) (τ : ℝ) (ρ : Matrix n n ℂ) :
    stdExpEulerStep H γ L τ ρ =
      let A := effGen H γ L
      NormedSpace.exp (τ • A) * ρ * (NormedSpace.exp (τ • A))ᴴ +
        ∑ k : κ, (γ k : ℂ) •
          ∫ s in (0 : ℝ)..τ,
            NormedSpace.exp (s • A) * (L k * ρ * (L k)ᴴ) * (NormedSpace.exp (s • A))ᴴ := by
  let A := effGen H γ L
  rw [stdExpEulerStep_def]; dsimp only
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ congrArg ((γ k : ℂ) • ·) ?_
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ NormedSpace.exp (u • A) * (L k * ρ * (L k)ᴴ) * (NormedSpace.exp (u • A))ᴴ) τ
    (a := 0) (b := τ)
  simpa [sub_self, sub_zero] using hsub

/-- For positive-semidefinite $\rho$, nonnegative rates $\gamma_k \ge 0$, and $\tau \ge 0$,
`stdExpEulerStep` preserves positive semidefiniteness. -/
theorem posSemidef_stdExpEulerStep (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) {τ : ℝ} (hτ : 0 ≤ τ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (stdExpEulerStep H γ L τ ρ).PosSemidef := by
  let A := effGen H γ L
  rw [stdExpEulerStep_eq_integral_exp_smul]; dsimp only
  refine (hρ.mul_mul_conjTranspose_same (NormedSpace.exp (τ • A))).add ?_
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun k _ ↦ ?_
  have hint_cont : Continuous (fun s : ℝ ↦
      NormedSpace.exp (s • A) * (L k * ρ * (L k)ᴴ) * (NormedSpace.exp (s • A))ᴴ) :=
    ((continuous_exp_smul A).mul continuous_const).mul
      (continuous_star.comp (continuous_exp_smul A))
  have hint_psd : (∫ s in (0 : ℝ)..τ,
      NormedSpace.exp (s • A) * (L k * ρ * (L k)ᴴ) * (NormedSpace.exp (s • A))ᴴ).PosSemidef :=
    posSemidef_intervalIntegral hτ hint_cont fun s _ ↦
      (hρ.mul_mul_conjTranspose_same (L k)).mul_mul_conjTranspose_same (NormedSpace.exp (s • A))
  have hsmul (M : Matrix n n ℂ) : (γ k : ℂ) • M = γ k • M := by
    ext i j; exact Complex.real_smul.symm
  rw [hsmul]; exact hint_psd.smul (hγ k)

/-- Concrete two-level amplitude-damping counterexample demonstrating that `stdExpEulerStep`
does not preserve unit trace in general: for Hermitian $H = 0$ on `Fin 2`, a single decay channel
with $\gamma > 0$, jump operator $|0\rangle\langle 1|$, positive-semidefinite unit-trace initial
state $\rho_0 = |1\rangle\langle 1|$, and step size $\tau = 1 > 0$, the output trace equals
$2 + \mathrm{e}^{-2} \ne 1$. -/
theorem exists_fin_two_trace_stdExpEulerStep_ne_one :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (γ : Unit → ℝ) (L : Unit → Matrix (Fin 2) (Fin 2) ℂ)
      (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ),
      H.IsHermitian ∧ (∀ k, 0 ≤ γ k) ∧ ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧ 0 < τ ∧
        (stdExpEulerStep H γ L τ ρ₀).trace ≠ 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := 0
  let γ : Unit → ℝ := fun _ ↦ 2
  let L : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.single 0 1 1
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  refine ⟨H, γ, L, ρ₀, 1, Matrix.isHermitian_zero, fun _ ↦ by norm_num [γ], ?_, ?_,
    zero_lt_one, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> simp
  · simp [ρ₀, Matrix.trace, Fin.sum_univ_two]
  · have hLL : (L ())ᴴ * L () = Matrix.diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
    have hA : effGen H γ L = Matrix.diagonal ![0, -1] := by
      rw [effGen_def, Fintype.sum_unique, hLL]
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, γ]
    have hexp (s : ℝ) : NormedSpace.exp (s • effGen H γ L) =
        Matrix.diagonal ![1, (Real.exp (-s) : ℂ)] := by
      have hsmul : s • effGen H γ L = Matrix.diagonal ![(0 : ℂ), -(s : ℂ)] := by
        rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
      rw [hsmul, Matrix.exp_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, Complex.ofReal_exp]
    have hLρL : L () * ρ₀ * (L ())ᴴ = Matrix.diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, ρ₀, Matrix.mul_apply, Fin.sum_univ_two]
    have hterm1 : NormedSpace.exp ((1 : ℝ) • effGen H γ L) * ρ₀ *
        (NormedSpace.exp ((1 : ℝ) • effGen H γ L))ᴴ =
        Matrix.diagonal ![(0 : ℂ), (((Real.exp (-1)) ^ 2 : ℝ) : ℂ)] := by
      rw [hexp 1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ρ₀, Matrix.mul_apply, Fin.sum_univ_two, sq, RCLike.star_def, -Complex.ofReal_exp]
    have hint_const (s : ℝ) :
        NormedSpace.exp (s • effGen H γ L) * (L () * ρ₀ * (L ())ᴴ) *
          (NormedSpace.exp (s • effGen H γ L))ᴴ = Matrix.diagonal ![1, 0] := by
      rw [hexp s, hLρL]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [stdExpEulerStep_eq_integral_exp_smul]; dsimp only
    rw [Fintype.sum_unique, hterm1]; simp_rw [hint_const]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    intro htr; have hre := congrArg Complex.re htr
    simp only [γ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    linarith [sq_nonneg (Real.exp (-1))]

/-! ### Time-dependent Hamiltonian FREE integrator -/

/-- Single-step map of the Full-Rank Exponential Euler integrator for a time-dependent
Hamiltonian $H : \mathbb{R} \to M_n(\mathbb{C})$ frozen at $t_n$. -/
def freeStepTimeDep (H : ℝ → Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (t_n τ : ℝ) (ρ : Matrix n n ℂ) : Matrix n n ℂ := freeStep (H t_n) γ L τ ρ

/-- Definitional expansion of `freeStepTimeDep`. -/
theorem freeStepTimeDep_def (H : ℝ → Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (t_n τ : ℝ) (ρ : Matrix n n ℂ) :
    freeStepTimeDep H γ L t_n τ ρ =
      let A_n := effGen (H t_n) γ L
      NormedSpace.exp (τ • A_n) * ρ * (NormedSpace.exp (τ • A_n))ᴴ +
        ∑ k : κ, (γ k : ℂ) •
          ∫ s in (0 : ℝ)..τ,
            L k * (NormedSpace.exp (s • A_n) * ρ * (NormedSpace.exp (s • A_n))ᴴ) * (L k)ᴴ := by rfl

/-- Time-stepping sequence $\{\rho_m\}_{m \ge 0}$ of the time-dependent Hamiltonian FREE
integrator on uniform grid points $t_m = m\tau$. -/
def freeIterTimeDep (H : ℝ → Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => ρ₀
  | m + 1 => freeStepTimeDep H γ L ((m : ℝ) * τ) τ (freeIterTimeDep H γ L τ ρ₀ m)

@[simp, grind =]
theorem freeIterTimeDep_zero (H : ℝ → Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) : freeIterTimeDep H γ L τ ρ₀ 0 = ρ₀ := by rfl

@[simp, grind =]
theorem freeIterTimeDep_succ (H : ℝ → Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) :
    freeIterTimeDep H γ L τ ρ₀ (m + 1) =
      freeStepTimeDep H γ L ((m : ℝ) * τ) τ (freeIterTimeDep H γ L τ ρ₀ m) := by rfl

/-! ### Algebraic Lyapunov formulation -/

/-- Auxiliary Lyapunov integral $W = \int_0^\tau \mathrm{e}^{s A} \rho \mathrm{e}^{s A^\dagger}\,
\mathrm{d}s$ used in the algebraic implementation of the FREE integrator. -/
def freeLyapunovIntegral (A : Matrix n n ℂ) (τ : ℝ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ s in (0 : ℝ)..τ, NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ

/-- Definitional expansion of `freeLyapunovIntegral`. -/
theorem freeLyapunovIntegral_def (A : Matrix n n ℂ) (τ : ℝ) (ρ : Matrix n n ℂ) :
    freeLyapunovIntegral A τ ρ =
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ := by rfl

/-- `freeLyapunovIntegral A τ ρ` satisfies the algebraic Lyapunov equation
$A W + W A^\dagger = \mathrm{e}^{\tau A}\rho\,\mathrm{e}^{\tau A^\dagger} - \rho$. -/
theorem lyapunov_eq_freeLyapunovIntegral (A : Matrix n n ℂ) (τ : ℝ) (ρ : Matrix n n ℂ) :
    A * freeLyapunovIntegral A τ ρ + freeLyapunovIntegral A τ ρ * Aᴴ =
      NormedSpace.exp (τ • A) * ρ * (NormedSpace.exp (τ • A))ᴴ - ρ := by
  let f : ℝ → Matrix n n ℂ := fun s ↦ NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ
  have hcont : Continuous f :=
    ((continuous_exp_smul A).mul continuous_const).mul
      (continuous_star.comp (continuous_exp_smul A))
  have hL : Continuous (fun s ↦ A * f s) := continuous_const.mul hcont
  have hR : Continuous (fun s ↦ f s * Aᴴ) := hcont.mul continuous_const
  rw [freeLyapunovIntegral_def, ← intervalIntegral_const_mul A hcont 0 τ,
    ← intervalIntegral_mul_const (Aᴴ) hcont 0 τ,
    ← intervalIntegral.integral_add (hL.intervalIntegrable 0 τ) (hR.intervalIntegrable 0 τ)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_smul_conj_outer A ρ s) ((hL.add hR).intervalIntegrable 0 τ)
  simpa [f, NormedSpace.exp_zero] using hftc

/-- Algebraic Lyapunov reformulation of the FREE single-step map:
$\mathrm{freeStep}(H, \gamma, L, \tau, \rho) = \mathrm{e}^{\tau A}\rho\,\mathrm{e}^{\tau A^\dagger}
+ \sum_{k \in \kappa} \gamma_k L_k W L_k^\dagger$ with $W = \mathrm{freeLyapunovIntegral}(A, \tau,
\rho)$. -/
theorem freeStep_eq_freeLyapunovIntegral (H : Matrix n n ℂ) (γ : κ → ℝ)
    (L : κ → Matrix n n ℂ) (τ : ℝ) (ρ : Matrix n n ℂ) :
    let A := effGen H γ L
    freeStep H γ L τ ρ =
      NormedSpace.exp (τ • A) * ρ * (NormedSpace.exp (τ • A))ᴴ +
        ∑ k : κ, (γ k : ℂ) • (L k * freeLyapunovIntegral A τ ρ * (L k)ᴴ) := by
  intro A
  have hcont : Continuous (fun s : ℝ ↦
      NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ) :=
    ((continuous_exp_smul A).mul continuous_const).mul
      (continuous_star.comp (continuous_exp_smul A))
  rw [freeStep_def]; dsimp only; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (fun M : Matrix n n ℂ ↦ (γ k : ℂ) • M) ?_
  exact intervalIntegral_conj_const (L k) ((L k)ᴴ) hcont 0 τ

/-! ### Section 3: Unconditional positivity, trace, and Schatten-1 norm preservation -/

/-- For nonnegative decay rates $\gamma_k \ge 0$, nonnegative step size $\tau \ge 0$, and
positive-semidefinite $\rho$, `freeStep H γ L τ ρ` is positive semidefinite. -/
theorem posSemidef_freeStep (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) {τ : ℝ} (hτ : 0 ≤ τ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (freeStep H γ L τ ρ).PosSemidef := by
  let A := effGen H γ L
  rw [freeStep_def]; dsimp only
  refine (hρ.mul_mul_conjTranspose_same (NormedSpace.exp (τ • A))).add ?_
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun k _ ↦ ?_
  have hint_psd : (∫ s in (0 : ℝ)..τ,
      L k * (NormedSpace.exp (s • A) * ρ * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ).PosSemidef :=
    posSemidef_intervalIntegral hτ (continuous_freeStep_integrand A (L k) ρ) fun s _ ↦
      (hρ.mul_mul_conjTranspose_same (NormedSpace.exp (s • A))).mul_mul_conjTranspose_same (L k)
  have hsmul (M : Matrix n n ℂ) : (γ k : ℂ) • M = γ k • M := by
    ext i j; exact Complex.real_smul.symm
  rw [hsmul]; exact hint_psd.smul (hγ k)

/-- If $\rho_0$ is Hermitian, every FREE iterate `freeIter H γ L τ ρ₀ m` is Hermitian. -/
theorem isHermitian_freeIter (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsHermitian) (m : ℕ) :
    (freeIter H γ L τ ρ₀ m).IsHermitian := by
  induction m with
  | zero => exact hρ₀
  | succ _ ih => exact isHermitian_freeStep H γ L τ ih

/-- For nonnegative decay rates $\gamma_k \ge 0$, nonnegative step size $\tau \ge 0$, and
positive-semidefinite initial data $\rho_0$, every FREE iterate `freeIter H γ L τ ρ₀ m` is
positive semidefinite. -/
theorem posSemidef_freeIter_of_nonneg (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) {τ : ℝ} (hτ : 0 ≤ τ) {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef)
    (m : ℕ) : (freeIter H γ L τ ρ₀ m).PosSemidef := by
  induction m with
  | zero => exact hρ₀
  | succ _ ih => exact posSemidef_freeStep H hγ L hτ ih

/-- Unconditional positivity preservation of the Full-Rank Exponential Euler integrator: for
positive-semidefinite initial state $\rho_0$, nonnegative decay rates $\gamma_k \ge 0$, and any
positive step size $\tau > 0$, every iterate $\rho_m$ is Hermitian and positive semidefinite. -/
theorem posSemidef_freeIter (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) {τ : ℝ} (hτ : 0 < τ) {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef)
    (m : ℕ) : (freeIter H γ L τ ρ₀ m).IsHermitian ∧ (freeIter H γ L τ ρ₀ m).PosSemidef := by
  have hpsd := posSemidef_freeIter_of_nonneg H hγ L hτ.le hρ₀ m
  exact ⟨hpsd.isHermitian, hpsd⟩

/-- Exact trace invariance of the FREE single-step operator for all $t \in \mathbb{R}$ and
arbitrary $\varrho \in M_n(\mathbb{C})$ when $H$ is Hermitian. -/
theorem trace_freeStep_real {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (t : ℝ) (ϱ : Matrix n n ℂ) :
    (freeStep H γ L t ϱ).trace = ϱ.trace := by
  let A := effGen H γ L
  rw [freeStep_eq_freeLyapunovIntegral H γ L t ϱ]
  change (NormedSpace.exp (t • A) * ϱ * (NormedSpace.exp (t • A))ᴴ +
    ∑ k : κ, (γ k : ℂ) • (L k * freeLyapunovIntegral A t ϱ * (L k)ᴴ)).trace = ϱ.trace
  rw [Matrix.trace_add, trace_sum_dissipator_eq_neg_lyapunov hH γ L,
    lyapunov_eq_freeLyapunovIntegral A t ϱ, Matrix.trace_sub]; ring

/-- Trace invariance of the FREE single-step operator for Hermitian $H$, arbitrary
$\varrho \in M_n(\mathbb{C})$, and nonnegative time $t \ge 0$. -/
theorem trace_freeStep {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) (ϱ : Matrix n n ℂ) :
    (freeStep H γ L t ϱ).trace = ϱ.trace := by
  let A := effGen H γ L
  let f : ℝ → Matrix n n ℂ := fun s ↦ NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ
  have hcont : Continuous f :=
    ((continuous_exp_smul A).mul continuous_const).mul
      (continuous_star.comp (continuous_exp_smul A))
  have hL : Continuous (fun s ↦ A * f s) := continuous_const.mul hcont
  have hR : Continuous (fun s ↦ f s * Aᴴ) := hcont.mul continuous_const
  have hlyap : A * freeLyapunovIntegral A t ϱ + freeLyapunovIntegral A t ϱ * Aᴴ =
      NormedSpace.exp (t • A) * ϱ * (NormedSpace.exp (t • A))ᴴ - ϱ := by
    rw [freeLyapunovIntegral_def, ← intervalIntegral_const_mul A hcont 0 t,
      ← intervalIntegral_mul_const (Aᴴ) hcont 0 t,
      ← intervalIntegral.integral_add (hL.intervalIntegrable 0 t) (hR.intervalIntegrable 0 t)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont.continuousOn
      (fun s _ ↦ hasDerivAt_exp_smul_conj_outer A ϱ s) ((hL.add hR).intervalIntegrable 0 t)
    simpa [f, NormedSpace.exp_zero] using hftc
  rw [freeStep_eq_freeLyapunovIntegral H γ L t ϱ]
  change (NormedSpace.exp (t • A) * ϱ * (NormedSpace.exp (t • A))ᴴ +
    ∑ k : κ, (γ k : ℂ) • (L k * freeLyapunovIntegral A t ϱ * (L k)ᴴ)).trace = ϱ.trace
  rw [Matrix.trace_add, trace_sum_dissipator_eq_neg_lyapunov hH γ L, hlyap, Matrix.trace_sub]; ring

/-- Trace preservation of the FREE iterates for all $\tau \in \mathbb{R}$ when $H$ is Hermitian. -/
theorem trace_freeIter_real {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) :
    (freeIter H γ L τ ρ₀ m).trace = ρ₀.trace := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [freeIter_succ, trace_freeStep_real hH, ih]

/-- Unconditional unit-trace preservation of the Full-Rank Exponential Euler integrator: when $H$
is Hermitian, $\mathrm{Tr}(\rho_0) = 1$, and $\tau > 0$, every iterate satisfies
$\mathrm{Tr}(\rho_m) = 1$. -/
theorem trace_freeIter_eq_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) {ρ₀ : Matrix n n ℂ} (htr : ρ₀.trace = 1)
    {τ : ℝ} (hτ : 0 < τ) (m : ℕ) : (freeIter H γ L τ ρ₀ m).trace = 1 := by
  induction m with
  | zero => exact htr
  | succ _ ih => rw [freeIter_succ, trace_freeStep hH γ L hτ.le, ih]

/-- Unconditional Schatten-$1$ stability of the Full-Rank Exponential Euler integrator: when $H$
is Hermitian, $\gamma_k \ge 0$ for all $k$, $\rho_0$ is positive semidefinite with unit trace, and
$\tau > 0$, every iterate satisfies $\|\rho_m\|_1 = 1$. -/
theorem traceNorm_freeIter_eq_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {τ : ℝ} (hτ : 0 < τ) (m : ℕ) : (freeIter H γ L τ ρ₀ m).traceNorm = 1 := by
  rw [(posSemidef_freeIter H hγ L hτ hρ₀ m).2.traceNorm_eq_re_trace,
    trace_freeIter_eq_one hH γ L htr hτ m, RCLike.one_re]

/-- Unconditional positivity preservation for the time-dependent Hamiltonian FREE iterates
`freeIterTimeDep`. -/
theorem posSemidef_freeIterTimeDep (H : ℝ → Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) {τ : ℝ} (hτ : 0 ≤ τ) {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef)
    (m : ℕ) : (freeIterTimeDep H γ L τ ρ₀ m).PosSemidef := by
  induction m with
  | zero => exact hρ₀
  | succ m ih => exact posSemidef_freeStep (H ((m : ℝ) * τ)) hγ L hτ ih

/-- Unconditional unit-trace preservation for the time-dependent Hamiltonian FREE iterates
`freeIterTimeDep` when $H(t)$ is Hermitian at all times. -/
theorem trace_freeIterTimeDep_eq_one {H : ℝ → Matrix n n ℂ} (hH : ∀ t, (H t).IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) {ρ₀ : Matrix n n ℂ} (htr : ρ₀.trace = 1)
    (τ : ℝ) (m : ℕ) : (freeIterTimeDep H γ L τ ρ₀ m).trace = 1 := by
  induction m with
  | zero => exact htr
  | succ m ih =>
    rw [freeIterTimeDep_succ, freeStepTimeDep, trace_freeStep_real (hH ((m : ℝ) * τ)), ih]

/-- Unconditional unit Schatten-$1$-norm preservation for the time-dependent Hamiltonian FREE
iterates `freeIterTimeDep`. -/
theorem traceNorm_freeIterTimeDep_eq_one {H : ℝ → Matrix n n ℂ} (hH : ∀ t, (H t).IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) : (freeIterTimeDep H γ L τ ρ₀ m).traceNorm = 1 := by
  rw [(posSemidef_freeIterTimeDep H hγ L hτ hρ₀ m).traceNorm_eq_re_trace,
    trace_freeIterTimeDep_eq_one hH γ L htr τ m, RCLike.one_re]

end Section2Integrators

end Papers.arxiv_2408_13601
