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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_13601.FullRankContraction
public import Papers.arxiv_2408_13601.LindbladFree
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Global Trace-Norm Convergence of the Full-Rank Exponential Euler Integrator

Formalization in Lean 4 under standard Lean axioms of the local truncation error analysis and
global first-order convergence theorem in Section 4 of Chen, Borzì, Janković, Hartmann, and
Hervieux, *Full- and Low-Rank Exponential Euler Integrators for the Lindblad Equation*
(`arXiv:2408.13601`).

Building on the dissipative operator-norm contractions, Schatten-$1$ non-expansiveness of
`freeStep`, and structural error constants $C_1, C_2, c_1$ proved in
`Papers.arxiv_2408_13601.FullRankContraction`, we define the local truncation remainders
$R_{n,2}, R_{n,3}, R_{n,4}$ and combined remainder $R_n = R_{n,1} + R_{n,2} + R_{n,3} + R_{n,4}$,
prove the exact single-step local decomposition and global error recursion $E_{m+1} =
\mathrm{freeStep}(\tau, E_m) + R_m$, prove the sharp Schatten-$1$ bounds on $R_{n,1}, R_{n,2},
R_{n,3}, R_{n,4}$ and $R_n$, establish global first-order Schatten-$1$ convergence
$\|\rho(t_m) - \rho_m\|_1 \le c_1 t_m \tau$ for all $m \le N$ and all classical Lindblad
solutions $\rho$ on $[0, T]$, and verify non-vacuity and strict positive discretization error on a
concrete two-level bit-flip qubit benchmark.

All matrix operator norms, derivatives, exponentials, and Bochner interval integrals on
`Matrix n n ℂ` use `Matrix.Norms.L2Operator` uniformly.

## Main declarations

- `freeRemainder2`, `freeRemainder3`, `freeRemainder4`, `freeTotalRemainder`, `freeGlobalError`:
  local truncation remainders, exact single-step error decomposition
  `lindbladExactSol_add_eq_freeStep_add_freeTotalRemainder`, global error recursion
  `freeGlobalError_succ`, and Hermiticity `isHermitian_freeGlobalError`.
- `traceNorm_freeRemainder1_le`, `traceNorm_freeRemainder2_le`, `traceNorm_freeRemainder3_le`,
  `traceNorm_freeRemainder4_le`, `traceNorm_freeTotalRemainder_le`: sharp Schatten-$1$ local
  truncation estimates $\|R_{n,1}\|_1 \le \frac{1}{2}C_1^2 \tau^2$,
  $\|R_{n,2}\|_1, \|R_{n,3}\|_1 \le \frac{1}{2}C_1 C_2 \tau^2$,
  $\|R_{n,4}\|_1 \le \frac{1}{3}C_1 C_2^2 \tau^3$, and $\|R_n\|_1 \le c_1 \tau^2$.
- `traceNorm_lindbladExactSol_sub_freeIter_of_step_le`, `traceNorm_sol_sub_freeIter_le`,
  `traceNorm_lindbladExactSol_sub_freeIter_le`, `exists_pos_const_traceNorm_sol_sub_freeIter_le`:
  global first-order Schatten-$1$ convergence of the FREE integrator on $[0, T]$.
- `exists_fin_two_freeIter_error_pos`: concrete two-level bit-flip qubit benchmark witnessing joint
  hypothesis consistency, $0 < c_1$, and $0 < \|\rho(\tau) - \rho_1\|_1 \le c_1 \tau^2$.

## Source correspondence

Corresponds to `EE_Lindbladv08.tex`, Section 4 (lines 355–424):
- `\label{equ4.2}`, `\label{equ4.3}` (lines 370–388): `freeRemainder2`, `freeRemainder3`,
  `freeRemainder4`, `freeTotalRemainder`, `lindbladExactSol_add_eq_freeStep_add_freeTotalRemainder`,
  `freeGlobalError`, `freeGlobalError_succ`, `lindbladExactSol_sub_freeIter_succ`.
- `\label{equ4.4}`, `\label{equ4.7}` (lines 390–414):
  `traceNorm_freeRemainder1_le`, `traceNorm_freeRemainder2_le`, `traceNorm_freeRemainder3_le`,
  `traceNorm_freeRemainder4_le`, `traceNorm_freeTotalRemainder_le`.
- `\label{thm4.1}` (lines 358–363, 415–423): `traceNorm_lindbladExactSol_sub_freeIter_of_step_le`,
  `traceNorm_lindbladExactSol_sub_freeIter_le`, `traceNorm_sol_sub_freeIter_le`,
  `exists_pos_const_traceNorm_sol_sub_freeIter_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2408_13601

/-! ### 1. Local Truncation Remainders $R_{n,1}, R_{n,2}, R_{n,3}, R_{n,4}$ and Error Recursion -/

section LocalRemaindersAndRecursion

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma intervalIntegral_const_mul_local (M : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : ∫ s in a..b, M * f s = M * ∫ s in a..b, f s := by
  simpa using (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) M).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)

private lemma intervalIntegral_mul_const_local (N : Matrix n n ℂ) {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : ∫ s in a..b, f s * N = (∫ s in a..b, f s) * N := by
  simpa using ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip N).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)

private lemma conjTranspose_intervalIntegral_local {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : (∫ s in a..b, f s)ᴴ = ∫ s in a..b, (f s)ᴴ := by
  let starLin : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by simp }
  exact ((LinearMap.toContinuousLinearMap starLin).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

private lemma traceNorm_sum_le_local {ι m q : Type*} [Fintype m] [Fintype q]
    (s : Finset ι) (f : ι → Matrix m q ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma continuous_freeStep_jump_local (A Lk ϱ : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦
      Lk * (NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ) * Lkᴴ :=
  (continuous_const.mul ((((differentiable_exp_smul_const ℝ A).continuous).mul
    continuous_const).mul (continuous_star.comp
      (differentiable_exp_smul_const ℝ A).continuous))).mul continuous_const

/-- Left exponential-remainder local truncation term
$R_{n,2} := \sum_{k \in \kappa} \gamma_k \int_0^\tau \bigl(\int_s^\tau A \mathrm{e}^{(\tau - v) A}
\,\mathrm{d}v\bigr) L_k \mathrm{e}^{s A} \rho(t_n) \mathrm{e}^{s A^\dagger} L_k^\dagger\,
\mathrm{d}s$. -/
def freeRemainder2 (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) : Matrix n n ℂ :=
  let A := effGen H γ L
  ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
    (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
      (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
        (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ)

/-- Definitional expansion of `freeRemainder2`. -/
theorem freeRemainder2_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) :
    freeRemainder2 H γ L ρ₀ t_n τ = let A := effGen H γ L
      ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
        (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
          (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
            (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) := by rfl

/-- Right exponential-remainder local truncation term
$R_{n,3} := \sum_{k \in \kappa} \gamma_k \int_0^\tau L_k \mathrm{e}^{s A} \rho(t_n)
\mathrm{e}^{s A^\dagger} L_k^\dagger \bigl(\int_s^\tau A^\dagger \mathrm{e}^{(\tau - v) A^\dagger}
\,\mathrm{d}v\bigr)\,\mathrm{d}s$. -/
def freeRemainder3 (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) : Matrix n n ℂ :=
  let A := effGen H γ L
  ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
    (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
      (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) *
      (∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ))

/-- Definitional expansion of `freeRemainder3`. -/
theorem freeRemainder3_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) :
    freeRemainder3 H γ L ρ₀ t_n τ = let A := effGen H γ L
      ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
        (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
          (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) *
          (∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ)) := by rfl

/-- Bilinear exponential-remainder local truncation term
$R_{n,4} := \sum_{k \in \kappa} \gamma_k \int_0^\tau \bigl(\int_s^\tau A \mathrm{e}^{(\tau - v) A}
\,\mathrm{d}v\bigr) L_k \mathrm{e}^{s A} \rho(t_n) \mathrm{e}^{s A^\dagger} L_k^\dagger
\bigl(\int_s^\tau A^\dagger \mathrm{e}^{(\tau - v) A^\dagger}\,\mathrm{d}v\bigr)\,\mathrm{d}s$. -/
def freeRemainder4 (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) : Matrix n n ℂ :=
  let A := effGen H γ L
  ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
    (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
      (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
        (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) *
      (∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ))

/-- Definitional expansion of `freeRemainder4`. -/
theorem freeRemainder4_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) :
    freeRemainder4 H γ L ρ₀ t_n τ = let A := effGen H γ L
      ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ,
        (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
          (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
            (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) *
          (∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ)) := by rfl

/-- Combined single-step local truncation remainder
$R_n := R_{n,1} + R_{n,2} + R_{n,3} + R_{n,4}$ of the FREE integrator over $[t_n, t_n + \tau]$. -/
def freeTotalRemainder (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) : Matrix n n ℂ :=
  freeRemainder1 H γ L ρ₀ t_n τ + freeRemainder2 H γ L ρ₀ t_n τ +
    freeRemainder3 H γ L ρ₀ t_n τ + freeRemainder4 H γ L ρ₀ t_n τ

/-- Definitional expansion of `freeTotalRemainder`. -/
theorem freeTotalRemainder_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) :
    freeTotalRemainder H γ L ρ₀ t_n τ =
      freeRemainder1 H γ L ρ₀ t_n τ + freeRemainder2 H γ L ρ₀ t_n τ +
        freeRemainder3 H γ L ρ₀ t_n τ + freeRemainder4 H γ L ρ₀ t_n τ := by rfl

@[simp, grind =]
theorem freeRemainder1_zero_step (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n : ℝ) :
    freeRemainder1 H γ L ρ₀ t_n 0 = 0 := by rw [freeRemainder1_def]; simp

@[simp, grind =]
theorem freeRemainder2_zero_step (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n : ℝ) :
    freeRemainder2 H γ L ρ₀ t_n 0 = 0 := by rw [freeRemainder2_def]; simp

@[simp, grind =]
theorem freeRemainder3_zero_step (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n : ℝ) :
    freeRemainder3 H γ L ρ₀ t_n 0 = 0 := by rw [freeRemainder3_def]; simp

@[simp, grind =]
theorem freeRemainder4_zero_step (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n : ℝ) :
    freeRemainder4 H γ L ρ₀ t_n 0 = 0 := by rw [freeRemainder4_def]; simp

@[simp, grind =]
theorem freeTotalRemainder_zero_step (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n : ℝ) :
    freeTotalRemainder H γ L ρ₀ t_n 0 = 0 := by simp [freeTotalRemainder_def]

private lemma integral_effGen_exp_eq_sub_one (M : Matrix n n ℂ) (s τ : ℝ) :
    (∫ v in s..τ, M * NormedSpace.exp ((τ - v) • M)) = NormedSpace.exp ((τ - s) • M) - 1 := by
  rw [exp_sub_smul_eq_one_add_integral M s τ, add_sub_cancel_left]

private lemma continuous_integral_effGen_exp (M : Matrix n n ℂ) (τ : ℝ) :
    Continuous fun s : ℝ ↦ ∫ v in s..τ, M * NormedSpace.exp ((τ - v) • M) := by
  simp_rw [integral_effGen_exp_eq_sub_one M _ τ]
  exact (((differentiable_exp_smul_const ℝ M).continuous).comp
    (continuous_const.sub continuous_id)).sub continuous_const

/-- Conjugate-transpose duality between `freeRemainder2` and `freeRemainder3` when $\rho(t_n)$ is
Hermitian: $(R_{n,2})^\dagger = R_{n,3}$. -/
theorem conjTranspose_freeRemainder2 {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsHermitian) {t_n : ℝ} (ht_n : 0 ≤ t_n) (τ : ℝ) :
    (freeRemainder2 H γ L ρ₀ t_n τ)ᴴ = freeRemainder3 H γ L ρ₀ t_n τ := by
  let A := effGen H γ L
  have hρn := isHermitian_lindbladExactSol hH hγ L hρ₀ ht_n
  rw [freeRemainder2_def, freeRemainder3_def]; dsimp only; rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcont : Continuous fun s : ℝ ↦
      (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
        (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
          (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) :=
    (continuous_integral_effGen_exp A τ).mul
      (continuous_freeStep_jump_local A (L k) (lindbladExactSol H γ L ρ₀ t_n))
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    conjTranspose_intervalIntegral_local hcont 0 τ]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hIL : (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A))ᴴ =
      ∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ) := by
    rw [integral_effGen_exp_eq_sub_one A s τ, integral_effGen_exp_eq_sub_one (Aᴴ) s τ,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, conjTranspose_exp_smul]
  have hJ : (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
        (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ)ᴴ =
      L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
        (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρn.eq,
      Matrix.mul_assoc]
  rw [Matrix.conjTranspose_mul, hJ, hIL]

/-- Exact single-step local truncation decomposition of the Lindblad solution: when $H$ is
Hermitian,
$\rho(t_n + \tau) = \mathrm{freeStep}(H, \gamma, L, \tau, \rho(t_n)) +
\mathrm{freeTotalRemainder}(H, \gamma, L, \rho_0, t_n, \tau)$. -/
theorem lindbladExactSol_add_eq_freeStep_add_freeTotalRemainder {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (ρ₀ : Matrix n n ℂ) (t_n τ : ℝ) :
    lindbladExactSol H γ L ρ₀ (t_n + τ) =
      freeStep H γ L τ (lindbladExactSol H γ L ρ₀ t_n) +
        freeTotalRemainder H γ L ρ₀ t_n τ := by
  let A := effGen H γ L
  let ρ_n := lindbladExactSol H γ L ρ₀ t_n
  let J : κ → ℝ → Matrix n n ℂ := fun k s ↦
    L k * (NormedSpace.exp (s • A) * ρ_n * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ
  let IL : ℝ → Matrix n n ℂ := fun s ↦ ∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)
  let IR : ℝ → Matrix n n ℂ := fun s ↦ ∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ)
  have hJ_cont (k : κ) := continuous_freeStep_jump_local A (L k) ρ_n
  have hIL_cont := continuous_integral_effGen_exp A τ
  have hIR_cont := continuous_integral_effGen_exp (Aᴴ) τ
  have hsplit_k (k : κ) :
      (∫ s in (0 : ℝ)..τ,
        NormedSpace.exp ((τ - s) • A) * (J k s) * (NormedSpace.exp ((τ - s) • A))ᴴ) =
      ((∫ s in (0 : ℝ)..τ, J k s) + ∫ s in (0 : ℝ)..τ, IL s * J k s) +
        ((∫ s in (0 : ℝ)..τ, J k s * IR s) + ∫ s in (0 : ℝ)..τ, IL s * J k s * IR s) := by
    have hpt (s : ℝ) :
        NormedSpace.exp ((τ - s) • A) * (J k s) * (NormedSpace.exp ((τ - s) • A))ᴴ =
          (J k s + IL s * J k s) + (J k s * IR s + IL s * J k s * IR s) := by
      rw [conjTranspose_exp_sub_smul_eq_one_add_integral A s τ,
        exp_sub_smul_eq_one_add_integral A s τ]
      dsimp only [IL, IR]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    simp_rw [hpt]
    have hc1 : Continuous fun s ↦ J k s + IL s * J k s := (hJ_cont k).add (hIL_cont.mul (hJ_cont k))
    have hc2 : Continuous fun s ↦ J k s * IR s + IL s * J k s * IR s :=
      ((hJ_cont k).mul hIR_cont).add ((hIL_cont.mul (hJ_cont k)).mul hIR_cont)
    rw [intervalIntegral.integral_add (f := fun s ↦ J k s + IL s * J k s)
        (g := fun s ↦ J k s * IR s + IL s * J k s * IR s)
        (hc1.intervalIntegrable 0 τ) (hc2.intervalIntegrable 0 τ),
      intervalIntegral.integral_add (f := J k) (g := fun s ↦ IL s * J k s)
        ((hJ_cont k).intervalIntegrable 0 τ) ((hIL_cont.mul (hJ_cont k)).intervalIntegrable 0 τ),
      intervalIntegral.integral_add (f := fun s ↦ J k s * IR s)
        (g := fun s ↦ IL s * J k s * IR s) (((hJ_cont k).mul hIR_cont).intervalIntegrable 0 τ)
        (((hIL_cont.mul (hJ_cont k)).mul hIR_cont).intervalIntegrable 0 τ)]
  have hsum_split :
      (∑ k : κ, (γ k : ℂ) •
        ∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - s) • A) * (J k s) * (NormedSpace.exp ((τ - s) • A))ᴴ) =
      (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ, J k s) +
        freeRemainder2 H γ L ρ₀ t_n τ +
        freeRemainder3 H γ L ρ₀ t_n τ +
        freeRemainder4 H γ L ρ₀ t_n τ := by
    rw [freeRemainder2_def, freeRemainder3_def, freeRemainder4_def]; dsimp only
    calc (∑ k : κ, (γ k : ℂ) •
            ∫ s in (0 : ℝ)..τ,
              NormedSpace.exp ((τ - s) • A) * (J k s) * (NormedSpace.exp ((τ - s) • A))ᴴ)
        = ∑ k : κ,
            (((γ k : ℂ) • ∫ s in (0 : ℝ)..τ, J k s) +
              ((γ k : ℂ) • ∫ s in (0 : ℝ)..τ, IL s * J k s) +
              ((γ k : ℂ) • ∫ s in (0 : ℝ)..τ, J k s * IR s) +
              ((γ k : ℂ) • ∫ s in (0 : ℝ)..τ, IL s * J k s * IR s)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hsplit_k k, smul_add, smul_add, smul_add]; abel
      _ = _ := by simp only [Finset.sum_add_distrib]; rfl
  have hvoc := lindbladExactSol_add_eq_iterated_voc hH γ L ρ₀ t_n τ; dsimp only at hvoc
  rw [hvoc, freeStep_def, freeTotalRemainder_def]; dsimp only
  change NormedSpace.exp (τ • A) * ρ_n * (NormedSpace.exp (τ • A))ᴴ +
      (∑ k : κ, (γ k : ℂ) •
        ∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - s) • A) * (J k s) * (NormedSpace.exp ((τ - s) • A))ᴴ) +
      freeRemainder1 H γ L ρ₀ t_n τ =
    (NormedSpace.exp (τ • A) * ρ_n * (NormedSpace.exp (τ • A))ᴴ +
      ∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ, J k s) +
      (freeRemainder1 H γ L ρ₀ t_n τ + freeRemainder2 H γ L ρ₀ t_n τ +
        freeRemainder3 H γ L ρ₀ t_n τ + freeRemainder4 H γ L ρ₀ t_n τ)
  rw [hsum_split]; abel

/-- Global discretization error $E_m := \rho(m \tau) - \rho_m$ of the Full-Rank Exponential Euler
scheme at step $m$. -/
def freeGlobalError (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  lindbladExactSol H γ L ρ₀ ((m : ℝ) * τ) - freeIter H γ L τ ρ₀ m

/-- Definitional expansion of `freeGlobalError`. -/
theorem freeGlobalError_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) :
    freeGlobalError H γ L τ ρ₀ m =
      lindbladExactSol H γ L ρ₀ ((m : ℝ) * τ) - freeIter H γ L τ ρ₀ m := by rfl

@[simp, grind =]
theorem freeGlobalError_zero (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ)
    (τ : ℝ) (ρ₀ : Matrix n n ℂ) :
    freeGlobalError H γ L τ ρ₀ 0 = 0 := by simp [freeGlobalError_def]

/-- Exact global error recursion $E_{m + 1} = \mathrm{freeStep}(\tau, E_m) + R_m$ of the FREE
integrator when $H$ is Hermitian. -/
theorem freeGlobalError_succ {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) :
    freeGlobalError H γ L τ ρ₀ (m + 1) =
      freeStep H γ L τ (freeGlobalError H γ L τ ρ₀ m) +
        freeTotalRemainder H γ L ρ₀ ((m : ℝ) * τ) τ := by
  have ht : (((m + 1 : ℕ) : ℝ) * τ) = (m : ℝ) * τ + τ := by push_cast; ring
  rw [freeGlobalError_def, freeGlobalError_def, ht,
    lindbladExactSol_add_eq_freeStep_add_freeTotalRemainder hH γ L ρ₀ ((m : ℝ) * τ) τ,
    freeIter_succ, freeStep_sub]
  abel

/-- Unfolded statement of the global error recursion directly on `lindbladExactSol` and `freeIter`.
-/
theorem lindbladExactSol_sub_freeIter_succ {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (τ : ℝ) (ρ₀ : Matrix n n ℂ) (m : ℕ) :
    lindbladExactSol H γ L ρ₀ (((m + 1 : ℕ) : ℝ) * τ) - freeIter H γ L τ ρ₀ (m + 1) =
      freeStep H γ L τ (lindbladExactSol H γ L ρ₀ ((m : ℝ) * τ) - freeIter H γ L τ ρ₀ m) +
        freeTotalRemainder H γ L ρ₀ ((m : ℝ) * τ) τ :=
  freeGlobalError_succ hH γ L τ ρ₀ m

/-- Hermiticity of the global error `freeGlobalError` for Hermitian $H$, nonnegative rates
$\gamma_k \ge 0$, Hermitian $\rho_0$, and nonnegative step size $\tau \ge 0$. -/
theorem isHermitian_freeGlobalError {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {τ : ℝ} (hτ : 0 ≤ τ) {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsHermitian) (m : ℕ) :
    (freeGlobalError H γ L τ ρ₀ m).IsHermitian := by
  rw [freeGlobalError_def]
  exact (isHermitian_lindbladExactSol hH hγ L hρ₀ (mul_nonneg (Nat.cast_nonneg m) hτ)).sub
    (isHermitian_freeIter H γ L τ hρ₀ m)

private lemma integral_tau_sub_eq_local (τ : ℝ) : ∫ s in (0 : ℝ)..τ, (τ - s) = τ ^ 2 / 2 := by
  let F : ℝ → ℝ := fun s ↦ -(τ - s) ^ 2 / 2
  have hderiv (s : ℝ) : HasDerivAt F (τ - s) s := by
    have hsub : HasDerivAt (fun u : ℝ ↦ τ - u) (-1 : ℝ) s := (hasDerivAt_id s).const_sub τ
    convert ((hsub.pow 2).neg.div_const 2) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 τ)]
  simp only [F]; ring

private lemma integral_id_zero_to (τ : ℝ) : ∫ s in (0 : ℝ)..τ, s = τ ^ 2 / 2 := by
  have hderiv (s : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
    convert ((hasDerivAt_pow 2 s).div_const 2) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (continuous_id.intervalIntegrable 0 τ)]
  ring

private lemma integral_tau_sub_sq_eq (τ : ℝ) : ∫ s in (0 : ℝ)..τ, (τ - s) ^ 2 = τ ^ 3 / 3 := by
  have hderiv (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -(τ - u) ^ 3 / 3) ((τ - s) ^ 2) s := by
    have hsub : HasDerivAt (fun u : ℝ ↦ τ - u) (-1 : ℝ) s := (hasDerivAt_id s).const_sub τ
    convert ((hsub.pow 3).neg.div_const 3) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 τ)]
  ring

private lemma continuous_inner_voc_local (A M H : Matrix n n ℂ) (γ : κ → ℝ)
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
    have hE : Continuous fun v : ℝ ↦ NormedSpace.exp ((-v) • A) :=
      ((differentiable_exp_smul_const ℝ A).continuous).comp continuous_id.neg
    have hρ : Continuous fun v : ℝ ↦ lindbladExactSol H γ L ρ₀ (t_n + v) :=
      (continuous_lindbladExactSol H γ L ρ₀).comp (continuous_const.add continuous_id)
    exact (hE.mul ((continuous_const.mul hρ).mul continuous_const)).mul (continuous_star.comp hE)
  have hprim : Continuous fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, g v :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  have heq (s : ℝ) :
      (∫ v in (0 : ℝ)..s,
        NormedSpace.exp ((s - v) • A) *
          (M * lindbladExactSol H γ L ρ₀ (t_n + v) * Mᴴ) *
          (NormedSpace.exp ((s - v) • A))ᴴ) =
      NormedSpace.exp (s • A) * (∫ v in (0 : ℝ)..s, g v) * (NormedSpace.exp (s • A))ᴴ := by
    have hL := intervalIntegral_const_mul_local (NormedSpace.exp (s • A)) hg_cont 0 s
    have hR := intervalIntegral_mul_const_local ((NormedSpace.exp (s • A))ᴴ)
      (f := fun v : ℝ ↦ NormedSpace.exp (s • A) * g v) (continuous_const.mul hg_cont) 0 s
    rw [← hL, ← hR]; refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hexp : NormedSpace.exp ((s - v) • A) =
        NormedSpace.exp (s • A) * NormedSpace.exp ((-v) • A) := by
      rw [sub_eq_add_neg, add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right (-v))
    simp only [g, hexp, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [heq]
  exact (((differentiable_exp_smul_const ℝ A).continuous).mul hprim).mul
    (continuous_star.comp (differentiable_exp_smul_const ℝ A).continuous)

/-- Sharp Schatten-$1$ bound on the iterated Duhamel remainder $R_{n,1}$: for Hermitian $H$,
nonnegative decay rates $\gamma_k \ge 0$, positive-semidefinite unit-trace initial state $\rho_0$,
$t_n \ge 0$, and $\tau \ge 0$, $\|R_{n,1}\|_1 \le \frac{1}{2} C_1^2 \tau^2$. -/
theorem traceNorm_freeRemainder1_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {t_n τ : ℝ} (ht_n : 0 ≤ t_n) (hτ : 0 ≤ τ) :
    (freeRemainder1 H γ L ρ₀ t_n τ).traceNorm ≤
      (1 / 2 : ℝ) * jumpTraceNormConst γ L ^ 2 * τ ^ 2 := by
  let A := effGen H γ L
  let innerInt : κ → ℝ → Matrix n n ℂ := fun j s ↦
    ∫ v in (0 : ℝ)..s,
      NormedSpace.exp ((s - v) • A) *
        (L j * lindbladExactSol H γ L ρ₀ (t_n + v) * (L j)ᴴ) *
        (NormedSpace.exp ((s - v) • A))ᴴ
  let outerIntegrand : κ → κ → ℝ → Matrix n n ℂ := fun k j s ↦
    NormedSpace.exp ((τ - s) • A) * (L k * innerInt j s * (L k)ᴴ) *
      (NormedSpace.exp ((τ - s) • A))ᴴ
  have hE_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A) :=
    ((differentiable_exp_smul_const ℝ A).continuous).comp (continuous_const.sub continuous_id)
  have houter_cont (k j : κ) : Continuous (outerIntegrand k j) :=
    (hE_cont.mul ((continuous_const.mul (continuous_inner_voc_local A (L j) H γ L ρ₀ t_n)).mul
      continuous_const)).mul (continuous_star.comp hE_cont)
  have hinner_bound (j : κ) {s : ℝ} (hs : 0 ≤ s) :
      (innerInt j s).traceNorm ≤ s * (L j).traceNorm ^ 2 := by
    let g : ℝ → Matrix n n ℂ := fun v ↦
      NormedSpace.exp ((s - v) • A) *
        (L j * lindbladExactSol H γ L ρ₀ (t_n + v) * (L j)ᴴ) *
        (NormedSpace.exp ((s - v) • A))ᴴ
    have hg_cont : Continuous g := by
      have hEs : Continuous fun v : ℝ ↦ NormedSpace.exp ((s - v) • A) :=
        ((differentiable_exp_smul_const ℝ A).continuous).comp (continuous_const.sub continuous_id)
      have hρ : Continuous fun v : ℝ ↦ lindbladExactSol H γ L ρ₀ (t_n + v) :=
        (continuous_lindbladExactSol H γ L ρ₀).comp (continuous_const.add continuous_id)
      exact (hEs.mul ((continuous_const.mul hρ).mul continuous_const)).mul
        (continuous_star.comp hEs)
    calc (innerInt j s).traceNorm
        ≤ ∫ v in (0 : ℝ)..s, (g v).traceNorm :=
          traceNorm_intervalIntegral_le_of_continuous hs hg_cont
      _ ≤ ∫ _ in (0 : ℝ)..s, (L j).traceNorm ^ 2 := by
          refine intervalIntegral.integral_mono_on hs
            ((continuous_traceNorm.comp hg_cont).intervalIntegrable 0 s)
            intervalIntegrable_const fun v hv ↦ ?_
          have htnv : 0 ≤ t_n + v := add_nonneg ht_n hv.1
          have hρ_herm := ((posSemidef_lindbladExactSol hH hγ L hρ₀ htnv).mul_mul_conjTranspose_same
            (L j)).isHermitian
          calc (g v).traceNorm
              ≤ (L j * lindbladExactSol H γ L ρ₀ (t_n + v) * (L j)ᴴ).traceNorm :=
                traceNorm_exp_effGen_conj_le hH hγ L hρ_herm (sub_nonneg.mpr hv.2)
            _ ≤ (L j).traceNorm ^ 2 * (lindbladExactSol H γ L ρ₀ (t_n + v)).traceNorm :=
                traceNorm_conj_le (L j) _
            _ = (L j).traceNorm ^ 2 := by
                rw [traceNorm_lindbladExactSol_eq_one hH hγ L hρ₀ htr htnv, mul_one]
      _ = s * (L j).traceNorm ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have houter_bound (k j : κ) :
      (∫ s in (0 : ℝ)..τ, outerIntegrand k j s).traceNorm ≤
        ((L k).traceNorm ^ 2 * (L j).traceNorm ^ 2) * (τ ^ 2 / 2) := by
    calc (∫ s in (0 : ℝ)..τ, outerIntegrand k j s).traceNorm
        ≤ ∫ s in (0 : ℝ)..τ, (outerIntegrand k j s).traceNorm :=
          traceNorm_intervalIntegral_le_of_continuous hτ (houter_cont k j)
      _ ≤ ∫ s in (0 : ℝ)..τ, ((L k).traceNorm ^ 2 * (L j).traceNorm ^ 2) * s := by
          refine intervalIntegral.integral_mono_on hτ
            ((continuous_traceNorm.comp (houter_cont k j)).intervalIntegrable 0 τ)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 τ) fun s hs ↦ ?_
          calc (outerIntegrand k j s).traceNorm
              ≤ (L k * innerInt j s * (L k)ᴴ).traceNorm :=
                traceNorm_exp_effGen_conj_le_any hH hγ L _ (sub_nonneg.mpr hs.2)
            _ ≤ (L k).traceNorm ^ 2 * (innerInt j s).traceNorm := traceNorm_conj_le (L k) _
            _ ≤ (L k).traceNorm ^ 2 * (s * (L j).traceNorm ^ 2) :=
                mul_le_mul_of_nonneg_left (hinner_bound j hs.1) (sq_nonneg _)
            _ = ((L k).traceNorm ^ 2 * (L j).traceNorm ^ 2) * s := by ring
      _ = ((L k).traceNorm ^ 2 * (L j).traceNorm ^ 2) * (τ ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id_zero_to τ]
  rw [freeRemainder1_def]; dsimp only
  calc (∑ k : κ, ∑ j : κ, ((γ k : ℂ) * (γ j : ℂ)) •
          ∫ s in (0 : ℝ)..τ, outerIntegrand k j s).traceNorm
      ≤ ∑ k : κ, (∑ j : κ, ((γ k : ℂ) * (γ j : ℂ)) •
          ∫ s in (0 : ℝ)..τ, outerIntegrand k j s).traceNorm :=
        traceNorm_sum_le_local Finset.univ _
    _ ≤ ∑ k : κ, ∑ j : κ, (((γ k : ℂ) * (γ j : ℂ)) •
          ∫ s in (0 : ℝ)..τ, outerIntegrand k j s).traceNorm :=
        Finset.sum_le_sum fun k _ ↦ traceNorm_sum_le_local Finset.univ _
    _ ≤ ∑ k : κ, ∑ j : κ,
          (γ k * (L k).traceNorm ^ 2) * ((γ j * (L j).traceNorm ^ 2) * (τ ^ 2 / 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Complex.ofReal_mul, Matrix.traceNorm_smul,
          Complex.norm_of_nonneg (mul_nonneg (hγ k) (hγ j))]
        calc (γ k * γ j) * (∫ s in (0 : ℝ)..τ, outerIntegrand k j s).traceNorm
            ≤ (γ k * γ j) * (((L k).traceNorm ^ 2 * (L j).traceNorm ^ 2) * (τ ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (houter_bound k j) (mul_nonneg (hγ k) (hγ j))
          _ = (γ k * (L k).traceNorm ^ 2) * ((γ j * (L j).traceNorm ^ 2) * (τ ^ 2 / 2)) := by ring
    _ = (1 / 2 : ℝ) * jumpTraceNormConst γ L ^ 2 * τ ^ 2 := by
        have hsum_eq : (∑ k : κ, ∑ j : κ,
              (γ k * (L k).traceNorm ^ 2) * ((γ j * (L j).traceNorm ^ 2) * (τ ^ 2 / 2))) =
            (∑ k : κ, γ k * (L k).traceNorm ^ 2) *
              ((∑ j : κ, γ j * (L j).traceNorm ^ 2) * (τ ^ 2 / 2)) := by
          have hrow (k : κ) : (∑ j : κ,
              (γ k * (L k).traceNorm ^ 2) * ((γ j * (L j).traceNorm ^ 2) * (τ ^ 2 / 2))) =
              (γ k * (L k).traceNorm ^ 2) *
                ((∑ j : κ, γ j * (L j).traceNorm ^ 2) * (τ ^ 2 / 2)) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
          simp_rw [hrow, ← Finset.sum_mul]
        rw [hsum_eq, ← jumpTraceNormConst_def]; ring

private lemma traceNorm_jump_conj_exp_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {t_n s : ℝ} (ht_n : 0 ≤ t_n) (hs : 0 ≤ s) (Lk : Matrix n n ℂ) :
    (Lk * (NormedSpace.exp (s • effGen H γ L) * lindbladExactSol H γ L ρ₀ t_n *
      (NormedSpace.exp (s • effGen H γ L))ᴴ) * Lkᴴ).traceNorm ≤ Lk.traceNorm ^ 2 := by
  have hρn_herm := isHermitian_lindbladExactSol hH hγ L hρ₀.isHermitian ht_n
  have hρn_tn := traceNorm_lindbladExactSol_eq_one hH hγ L hρ₀ htr ht_n
  calc (Lk * (NormedSpace.exp (s • effGen H γ L) * lindbladExactSol H γ L ρ₀ t_n *
          (NormedSpace.exp (s • effGen H γ L))ᴴ) * Lkᴴ).traceNorm
      ≤ Lk.traceNorm ^ 2 *
          (NormedSpace.exp (s • effGen H γ L) * lindbladExactSol H γ L ρ₀ t_n *
            (NormedSpace.exp (s • effGen H γ L))ᴴ).traceNorm := traceNorm_conj_le Lk _
    _ ≤ Lk.traceNorm ^ 2 * (lindbladExactSol H γ L ρ₀ t_n).traceNorm :=
        mul_le_mul_of_nonneg_left (traceNorm_exp_effGen_conj_le hH hγ L hρn_herm hs) (sq_nonneg _)
    _ = Lk.traceNorm ^ 2 := by rw [hρn_tn, mul_one]

/-- Sharp Schatten-$1$ bound on the left exponential remainder $R_{n,2}$: for Hermitian $H$,
nonnegative decay rates $\gamma_k \ge 0$, positive-semidefinite unit-trace initial state $\rho_0$,
$t_n \ge 0$, and $\tau \ge 0$, $\|R_{n,2}\|_1 \le \frac{1}{2} C_1 C_2 \tau^2$. -/
theorem traceNorm_freeRemainder2_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {t_n τ : ℝ} (ht_n : 0 ≤ t_n) (hτ : 0 ≤ τ) :
    (freeRemainder2 H γ L ρ₀ t_n τ).traceNorm ≤
      (1 / 2 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 := by
  let A := effGen H γ L
  let F : κ → ℝ → Matrix n n ℂ := fun k s ↦
    (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
      (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
        (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ)
  have hF_cont (k : κ) := (continuous_integral_effGen_exp A τ).mul
    (continuous_freeStep_jump_local A (L k) (lindbladExactSol H γ L ρ₀ t_n))
  have hF_int_le (k : κ) :
      (∫ s in (0 : ℝ)..τ, F k s).traceNorm ≤ (A.traceNorm * (L k).traceNorm ^ 2) * (τ ^ 2 / 2) := by
    calc (∫ s in (0 : ℝ)..τ, F k s).traceNorm
        ≤ ∫ s in (0 : ℝ)..τ, (F k s).traceNorm :=
          traceNorm_intervalIntegral_le_of_continuous hτ (hF_cont k)
      _ ≤ ∫ s in (0 : ℝ)..τ, (A.traceNorm * (L k).traceNorm ^ 2) * (τ - s) := by
          refine intervalIntegral.integral_mono_on hτ
            ((continuous_traceNorm.comp (hF_cont k)).intervalIntegrable 0 τ)
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 τ)
            fun s hs ↦ ?_
          calc (F k s).traceNorm
              ≤ (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)).traceNorm *
                  (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
                    (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ).traceNorm := traceNorm_mul_le _ _
            _ ≤ (A.traceNorm * (τ - s)) * (L k).traceNorm ^ 2 :=
                mul_le_mul (traceNorm_integral_effGen_mul_exp_le hH hγ L hs.2)
                  (traceNorm_jump_conj_exp_le hH hγ L hρ₀ htr ht_n hs.1 (L k))
                  (Matrix.traceNorm_nonneg _) (mul_nonneg A.traceNorm_nonneg (sub_nonneg.mpr hs.2))
            _ = (A.traceNorm * (L k).traceNorm ^ 2) * (τ - s) := by ring
      _ = (A.traceNorm * (L k).traceNorm ^ 2) * (τ ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_tau_sub_eq_local τ]
  rw [freeRemainder2_def]; dsimp only
  calc (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ, F k s).traceNorm
      ≤ ∑ k : κ, ((γ k : ℂ) • ∫ s in (0 : ℝ)..τ, F k s).traceNorm :=
        traceNorm_sum_le_local Finset.univ _
    _ ≤ ∑ k : κ, (γ k * (L k).traceNorm ^ 2) * (A.traceNorm * (τ ^ 2 / 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Matrix.traceNorm_smul, Complex.norm_of_nonneg (hγ k)]
        calc γ k * (∫ s in (0 : ℝ)..τ, F k s).traceNorm
            ≤ γ k * ((A.traceNorm * (L k).traceNorm ^ 2) * (τ ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (hF_int_le k) (hγ k)
          _ = (γ k * (L k).traceNorm ^ 2) * (A.traceNorm * (τ ^ 2 / 2)) := by ring
    _ = (1 / 2 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 := by
        rw [← Finset.sum_mul, ← jumpTraceNormConst_def, ← effGenTraceNormConst_def]; ring

/-- Sharp Schatten-$1$ bound on the right exponential remainder $R_{n,3}$: for Hermitian $H$,
nonnegative decay rates $\gamma_k \ge 0$, positive-semidefinite unit-trace initial state $\rho_0$,
$t_n \ge 0$, and $\tau \ge 0$, $\|R_{n,3}\|_1 \le \frac{1}{2} C_1 C_2 \tau^2$. -/
theorem traceNorm_freeRemainder3_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {t_n τ : ℝ} (ht_n : 0 ≤ t_n) (hτ : 0 ≤ τ) :
    (freeRemainder3 H γ L ρ₀ t_n τ).traceNorm ≤
      (1 / 2 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 := by
  rw [← conjTranspose_freeRemainder2 hH hγ L hρ₀.isHermitian ht_n τ,
    Matrix.traceNorm_conjTranspose]
  exact traceNorm_freeRemainder2_le hH hγ L hρ₀ htr ht_n hτ

/-- Sharp Schatten-$1$ bound on the bilinear exponential remainder $R_{n,4}$: for Hermitian $H$,
nonnegative decay rates $\gamma_k \ge 0$, positive-semidefinite unit-trace initial state $\rho_0$,
$t_n \ge 0$, and $\tau \ge 0$, $\|R_{n,4}\|_1 \le \frac{1}{3} C_1 C_2^2 \tau^3$. -/
theorem traceNorm_freeRemainder4_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {t_n τ : ℝ} (ht_n : 0 ≤ t_n) (hτ : 0 ≤ τ) :
    (freeRemainder4 H γ L ρ₀ t_n τ).traceNorm ≤
      (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * τ ^ 3 := by
  let A := effGen H γ L
  let F : κ → ℝ → Matrix n n ℂ := fun k s ↦
    (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
      (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
        (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ) *
      (∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ))
  have hF_cont (k : κ) := ((continuous_integral_effGen_exp A τ).mul
    (continuous_freeStep_jump_local A (L k) (lindbladExactSol H γ L ρ₀ t_n))).mul
    (continuous_integral_effGen_exp (Aᴴ) τ)
  have hF_int_le (k : κ) :
      (∫ s in (0 : ℝ)..τ, F k s).traceNorm ≤
        (A.traceNorm ^ 2 * (L k).traceNorm ^ 2) * (τ ^ 3 / 3) := by
    calc (∫ s in (0 : ℝ)..τ, F k s).traceNorm
        ≤ ∫ s in (0 : ℝ)..τ, (F k s).traceNorm :=
          traceNorm_intervalIntegral_le_of_continuous hτ (hF_cont k)
      _ ≤ ∫ s in (0 : ℝ)..τ, (A.traceNorm ^ 2 * (L k).traceNorm ^ 2) * (τ - s) ^ 2 := by
          refine intervalIntegral.integral_mono_on hτ
            ((continuous_traceNorm.comp (hF_cont k)).intervalIntegrable 0 τ)
            ((continuous_const.mul
              ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 0 τ)
            fun s hs ↦ ?_
          have hLJ := (traceNorm_mul_le _ _).trans (mul_le_mul
            (traceNorm_integral_effGen_mul_exp_le hH hγ L hs.2)
            (traceNorm_jump_conj_exp_le hH hγ L hρ₀ htr ht_n hs.1 (L k))
            (Matrix.traceNorm_nonneg _) (mul_nonneg A.traceNorm_nonneg (sub_nonneg.mpr hs.2)))
          calc (F k s).traceNorm
              ≤ ((∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A)) *
                  (L k * (NormedSpace.exp (s • A) * lindbladExactSol H γ L ρ₀ t_n *
                    (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ)).traceNorm *
                  (∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ)).traceNorm :=
                traceNorm_mul_le _ _
            _ ≤ ((A.traceNorm * (τ - s)) * (L k).traceNorm ^ 2) * (A.traceNorm * (τ - s)) :=
                mul_le_mul hLJ (traceNorm_integral_conjTranspose_effGen_mul_exp_le hH hγ L hs.2)
                  (Matrix.traceNorm_nonneg _)
                  (mul_nonneg (mul_nonneg A.traceNorm_nonneg (sub_nonneg.mpr hs.2)) (sq_nonneg _))
            _ = (A.traceNorm ^ 2 * (L k).traceNorm ^ 2) * (τ - s) ^ 2 := by ring
      _ = (A.traceNorm ^ 2 * (L k).traceNorm ^ 2) * (τ ^ 3 / 3) := by
          rw [intervalIntegral.integral_const_mul, integral_tau_sub_sq_eq τ]
  rw [freeRemainder4_def]; dsimp only
  calc (∑ k : κ, (γ k : ℂ) • ∫ s in (0 : ℝ)..τ, F k s).traceNorm
      ≤ ∑ k : κ, ((γ k : ℂ) • ∫ s in (0 : ℝ)..τ, F k s).traceNorm :=
        traceNorm_sum_le_local Finset.univ _
    _ ≤ ∑ k : κ, (γ k * (L k).traceNorm ^ 2) * (A.traceNorm ^ 2 * (τ ^ 3 / 3)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Matrix.traceNorm_smul, Complex.norm_of_nonneg (hγ k)]
        calc γ k * (∫ s in (0 : ℝ)..τ, F k s).traceNorm
            ≤ γ k * ((A.traceNorm ^ 2 * (L k).traceNorm ^ 2) * (τ ^ 3 / 3)) :=
              mul_le_mul_of_nonneg_left (hF_int_le k) (hγ k)
          _ = (γ k * (L k).traceNorm ^ 2) * (A.traceNorm ^ 2 * (τ ^ 3 / 3)) := by ring
    _ = (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * τ ^ 3 := by
        rw [← Finset.sum_mul, ← jumpTraceNormConst_def, ← effGenTraceNormConst_def]; ring

/-- Combined Schatten-$1$ local truncation error bound $\|R_n\|_1 \le c_1 \tau^2$ for $0 \le \tau
\le T$. -/
theorem traceNorm_freeTotalRemainder_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {t_n τ T : ℝ} (ht_n : 0 ≤ t_n) (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    (freeTotalRemainder H γ L ρ₀ t_n τ).traceNorm ≤
      freeErrorConst H γ L T * τ ^ 2 := by
  have h1 := traceNorm_freeRemainder1_le hH hγ L hρ₀ htr ht_n hτ
  have h2 := traceNorm_freeRemainder2_le hH hγ L hρ₀ htr ht_n hτ
  have h3 := traceNorm_freeRemainder3_le hH hγ L hρ₀ htr ht_n hτ
  have h4 := traceNorm_freeRemainder4_le hH hγ L hρ₀ htr ht_n hτ
  have hC₁ : 0 ≤ jumpTraceNormConst γ L := jumpTraceNormConst_nonneg hγ L
  have hcoeff : 0 ≤ (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 := by
    positivity
  have h4T :
      (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * τ ^ 3 ≤
        (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * T * τ ^ 2 := by
    calc (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * τ ^ 3
        = ((1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * τ ^ 2) * τ := by
            ring
      _ ≤ ((1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * τ ^ 2) * T :=
            mul_le_mul_of_nonneg_left hτT (mul_nonneg hcoeff (sq_nonneg τ))
      _ = (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * T * τ ^ 2 := by
            ring
  rw [freeTotalRemainder_def, freeErrorConst_def]
  calc (freeRemainder1 H γ L ρ₀ t_n τ + freeRemainder2 H γ L ρ₀ t_n τ +
          freeRemainder3 H γ L ρ₀ t_n τ + freeRemainder4 H γ L ρ₀ t_n τ).traceNorm
      ≤ (freeRemainder1 H γ L ρ₀ t_n τ + freeRemainder2 H γ L ρ₀ t_n τ +
          freeRemainder3 H γ L ρ₀ t_n τ).traceNorm +
          (freeRemainder4 H γ L ρ₀ t_n τ).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ ((freeRemainder1 H γ L ρ₀ t_n τ + freeRemainder2 H γ L ρ₀ t_n τ).traceNorm +
          (freeRemainder3 H γ L ρ₀ t_n τ).traceNorm) +
          (freeRemainder4 H γ L ρ₀ t_n τ).traceNorm :=
        add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
    _ ≤ ((freeRemainder1 H γ L ρ₀ t_n τ).traceNorm +
          (freeRemainder2 H γ L ρ₀ t_n τ).traceNorm +
          (freeRemainder3 H γ L ρ₀ t_n τ).traceNorm) +
          (freeRemainder4 H γ L ρ₀ t_n τ).traceNorm :=
        add_le_add (add_le_add (Matrix.traceNorm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := by linarith

end LocalRemaindersAndRecursion

/-! ### 2. Global First-Order Schatten-1 Convergence of the FREE Integrator -/

section GlobalConvergence

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- General step-size global Schatten-$1$ error estimate for the FREE integrator: for Hermitian
$H$, nonnegative decay rates $\gamma_k \ge 0$, positive-semidefinite unit-trace initial state
$\rho_0$, step size $0 \le \tau \le T$, and any step index $m \in \mathbb{N}$,
$\|\rho(m\tau) - \rho_m\|_1 \le c_1 (m\tau) \tau$. -/
theorem traceNorm_lindbladExactSol_sub_freeIter_of_step_le {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (m : ℕ) :
    (lindbladExactSol H γ L ρ₀ ((m : ℝ) * τ) - freeIter H γ L τ ρ₀ m).traceNorm ≤
      freeErrorConst H γ L T * ((m : ℝ) * τ) * τ := by
  rw [← freeGlobalError_def]
  induction m with
  | zero => simp
  | succ m ih =>
    have hEm_herm := isHermitian_freeGlobalError hH hγ L hτ hρ₀.isHermitian m
    have htm_nn : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ
    rw [freeGlobalError_succ hH γ L τ ρ₀ m]
    calc (freeStep H γ L τ (freeGlobalError H γ L τ ρ₀ m) +
            freeTotalRemainder H γ L ρ₀ ((m : ℝ) * τ) τ).traceNorm
        ≤ (freeStep H γ L τ (freeGlobalError H γ L τ ρ₀ m)).traceNorm +
            (freeTotalRemainder H γ L ρ₀ ((m : ℝ) * τ) τ).traceNorm :=
          Matrix.traceNorm_add_le _ _
      _ ≤ (freeGlobalError H γ L τ ρ₀ m).traceNorm + freeErrorConst H γ L T * τ ^ 2 :=
          add_le_add (traceNorm_freeStep_le hH hγ L hEm_herm hτ)
            (traceNorm_freeTotalRemainder_le hH hγ L hρ₀ htr htm_nn hτ hτT)
      _ ≤ freeErrorConst H γ L T * ((m : ℝ) * τ) * τ + freeErrorConst H γ L T * τ ^ 2 :=
          add_le_add ih le_rfl
      _ = freeErrorConst H γ L T * (((m + 1 : ℕ) : ℝ) * τ) * τ := by push_cast; ring

/-- Global first-order Schatten-$1$ convergence of the Full-Rank Exponential Euler integrator to
any classical solution $\rho$ of the Lindblad master equation on $[0, T]$ with uniform step size
$\tau = T / N$: for $T > 0$, $N > 0$, Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$,
positive-semidefinite unit-trace initial state $\rho_0$, and $m \le N$,
$\|\rho(t_m) - \rho_m\|_1 \le c_1 t_m \tau$ with $t_m = m\tau$. -/
theorem traceNorm_sol_sub_freeIter_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {ρ : ℝ → Matrix n n ℂ} (hρ0 : ρ 0 = ρ₀)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ρ (lindbladRhs H γ L (ρ t)) (Set.Icc 0 T) t)
    {m : ℕ} (hm : m ≤ N) :
    (ρ ((m : ℝ) * (T / (N : ℝ))) - freeIter H γ L (T / (N : ℝ)) ρ₀ m).traceNorm ≤
      freeErrorConst H γ L T * ((m : ℝ) * (T / (N : ℝ))) * (T / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_nn : 0 ≤ T / (N : ℝ) := div_nonneg hT.le hN_pos.le
  have hτ_le_T : T / (N : ℝ) ≤ T := div_le_self hT.le (by exact_mod_cast Nat.succ_le_of_lt hN)
  have htm_mem : (m : ℝ) * (T / (N : ℝ)) ∈ Set.Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg m) hτ_nn, ?_⟩
    calc (m : ℝ) * (T / (N : ℝ))
        ≤ (N : ℝ) * (T / (N : ℝ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hτ_nn
      _ = T := mul_div_cancel₀ T hN_pos.ne'
  rw [eq_lindbladExactSol_of_hasDerivWithinAt_Icc H γ L ρ₀ hρ0 hderiv htm_mem]
  exact traceNorm_lindbladExactSol_sub_freeIter_of_step_le hH hγ L hρ₀ htr hτ_nn hτ_le_T m

/-- Explicit sharp global first-order Schatten-$1$ convergence bound of the FREE integrator for
`lindbladExactSol` on $[0, T]$ with uniform step size $\tau = T / N$ and $m \le N$. -/
theorem traceNorm_lindbladExactSol_sub_freeIter_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {m : ℕ} (hm : m ≤ N) :
    (lindbladExactSol H γ L ρ₀ ((m : ℝ) * (T / (N : ℝ))) -
      freeIter H γ L (T / (N : ℝ)) ρ₀ m).traceNorm ≤
      freeErrorConst H γ L T * ((m : ℝ) * (T / (N : ℝ))) * (T / (N : ℝ)) :=
  traceNorm_sol_sub_freeIter_le hH hγ L hρ₀ htr hT hN (lindbladExactSol_zero H γ L ρ₀)
    (fun t _ ↦ (hasDerivAt_lindbladExactSol H γ L ρ₀ t).hasDerivWithinAt) hm

/-- Uniform global first-order Schatten-$1$ convergence of the Full-Rank Exponential Euler
integrator: for any Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$, jump operators $L_k$,
and horizon $T > 0$, there exists a positive constant $c_1 > 0$ depending only on $C_1, C_2, T$
(and independent of $N$, $m$, and $\rho_0$) such that $\|\rho(t_m) - \rho_m\|_1 \le c_1 t_m \tau$
for every positive step count $N$, every positive-semidefinite unit-trace initial state $\rho_0$,
every classical Lindblad solution $\rho$ on $[0, T]$ with $\rho(0) = \rho_0$, and every $m \le N$.
-/
theorem exists_pos_const_traceNorm_sol_sub_freeIter_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ) {T : ℝ} (hT : 0 < T) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ ⦃N : ℕ⦄, 0 < N →
      ∀ ⦃ρ₀ : Matrix n n ℂ⦄, ρ₀.PosSemidef → ρ₀.trace = 1 →
      ∀ ⦃ρ : ℝ → Matrix n n ℂ⦄, ρ 0 = ρ₀ →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ρ (lindbladRhs H γ L (ρ t)) (Set.Icc 0 T) t) →
      ∀ ⦃m : ℕ⦄, m ≤ N →
        (ρ ((m : ℝ) * (T / (N : ℝ))) - freeIter H γ L (T / (N : ℝ)) ρ₀ m).traceNorm ≤
          c₁ * ((m : ℝ) * (T / (N : ℝ))) * (T / (N : ℝ)) := by
  refine ⟨max (freeErrorConst H γ L T) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun N hN ρ₀ hρ₀ htr ρ hρ0 hderiv m hm ↦ ?_⟩
  have hτ_nn : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (Nat.cast_nonneg N)
  exact (traceNorm_sol_sub_freeIter_le hH hγ L hρ₀ htr hT hN hρ0 hderiv hm).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg m) hτ_nn)) hτ_nn)

/-! ### 3. Concrete Qubit Benchmark Witnessing Non-Vacuity and Strict Discretization Error -/

section QubitBenchmark

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Concrete two-level bit-flip open quantum system witnessing joint hypothesis consistency and
strictly positive discretization error: for $H = 0$ on `Fin 2`, a single bit-flip channel
$L = \sigma_x$ with rate $\gamma = 1$, pure ground state $\rho_0 = |0\rangle\langle 0|$, $T = 1$,
and $N = 1$, all hypotheses of the FREE convergence theorem hold simultaneously,
$0 < \mathrm{freeErrorConst}(H, \gamma, L, T)$, and the single-step Schatten-$1$ error
$\|\rho(\tau) - \rho_1\|_1$ is strictly positive and bounded above by $c_1 \tau^2$. -/
theorem exists_fin_two_freeIter_error_pos :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (γ : Unit → ℝ) (L : Unit → Matrix (Fin 2) (Fin 2) ℂ)
      (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧ (∀ k, 0 ≤ γ k) ∧ ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
        0 < freeErrorConst H γ L 1 ∧
        0 < (lindbladExactSol H γ L ρ₀ 1 - freeIter H γ L 1 ρ₀ 1).traceNorm ∧
        (lindbladExactSol H γ L ρ₀ 1 - freeIter H γ L 1 ρ₀ 1).traceNorm ≤
          freeErrorConst H γ L 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := 0
  let γ : Unit → ℝ := fun _ ↦ 1
  let L : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![0, 1; 1, 0]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  have hH : H.IsHermitian := Matrix.isHermitian_zero
  have hγ : ∀ k, 0 ≤ γ k := fun _ ↦ zero_le_one
  have hρ₀ : ρ₀.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have htr : ρ₀.trace = 1 := by simp [ρ₀, Matrix.trace, Fin.sum_univ_two]
  have hL_ne : L () ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h; norm_num [L] at h01
  have hC₁_pos : 0 < jumpTraceNormConst γ L := by
    rw [jumpTraceNormConst_def, Fintype.sum_unique]
    have htn : 0 < (L ()).traceNorm := Matrix.traceNorm_pos_iff_ne_zero.mpr hL_ne
    dsimp only [γ]; positivity
  have hc₁_pos : 0 < freeErrorConst H γ L 1 := freeErrorConst_pos H L hC₁_pos zero_le_one
  let E0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let E1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let ρ_ex : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
    (((1 + Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • E0 +
      (((1 - Real.exp (-2 * t)) / 2 : ℝ) : ℂ) • E1
  have hρ_ex0 : ρ_ex 0 = ρ₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ_ex, E0, E1, ρ₀]
  have hLL : (L ())ᴴ * L () = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hL_E0_L : L () * E0 * (L ())ᴴ = E1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E0, E1, L, Matrix.mul_apply, Matrix.vecMul, Fin.sum_univ_two]
  have hL_E1_L : L () * E1 * (L ())ᴴ = E0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E0, E1, L, Matrix.mul_apply, Matrix.vecMul, Fin.sum_univ_two]
  have hderiv_ex (t : ℝ) : HasDerivAt ρ_ex (lindbladRhs H γ L (ρ_ex t)) t := by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
      ((hasDerivAt_id t).const_mul (-2 : ℝ) |>.congr_deriv (mul_one _)).exp
    have hd0 : HasDerivAt (fun s : ℝ ↦ (((1 + Real.exp (-2 * s)) / 2 : ℝ) : ℂ))
        (((-Real.exp (-2 * t) : ℝ) : ℂ)) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (-2 * s)) / 2) (-Real.exp (-2 * t)) t := by
        convert ((hd_exp.const_add 1).div_const 2) using 1; ring
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    have hd1 : HasDerivAt (fun s : ℝ ↦ (((1 - Real.exp (-2 * s)) / 2 : ℝ) : ℂ))
        (((Real.exp (-2 * t) : ℝ) : ℂ)) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) (Real.exp (-2 * t)) t := by
        convert ((hd_exp.const_sub 1).div_const 2) using 1; ring
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    convert (hd0.smul_const E0).add (hd1.smul_const E1) using 1
    rw [lindbladRhs_def, Fintype.sum_unique]
    simp only [H, γ, Matrix.zero_mul, Matrix.mul_zero, Complex.ofReal_one, one_smul, ρ_ex,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hLL,
      Matrix.mul_one, hL_E0_L, hL_E1_L]
    ext a b; fin_cases a <;> fin_cases b <;> simp [E0, E1, smul_eq_mul] <;> ring
  have hex_eq : lindbladExactSol H γ L ρ₀ 1 = ρ_ex 1 :=
    (eq_lindbladExactSol_of_hasDerivAt H γ L ρ₀ hρ_ex0 hderiv_ex 1).symm
  have hA : effGen H γ L = Matrix.diagonal ![(-1 / 2 : ℂ), (-1 / 2 : ℂ)] := by
    rw [effGen_def, Fintype.sum_unique, hLL]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, γ] <;> ring
  have hexp (s : ℝ) : NormedSpace.exp (s • effGen H γ L) =
      ((Real.exp (-s / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsmul : s • effGen H γ L =
        Matrix.diagonal ![((-s / 2 : ℝ) : ℂ), ((-s / 2 : ℝ) : ℂ)] := by
      rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
    rw [hsmul, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hiter1_00 : freeIter H γ L 1 ρ₀ 1 0 0 = (Real.exp (-1) : ℂ) := by
    have hmat : freeIter H γ L 1 ρ₀ 1 =
        NormedSpace.exp ((1 : ℝ) • effGen H γ L) * ρ₀ *
          (NormedSpace.exp ((1 : ℝ) • effGen H γ L))ᴴ +
        ∫ s in (0 : ℝ)..1, (((Real.exp (-s / 2)) ^ 2 : ℝ) : ℂ) • E1 := by
      rw [freeIter_succ, freeIter_zero, freeStep_def]; dsimp only
      rw [Fintype.sum_unique]; dsimp only [γ]
      have h1smul : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, ((1 : ℝ) : ℂ) • X = X := by simp
      rw [h1smul]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hexp s, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
        Complex.conj_ofReal]
      have hρ0_eq : ρ₀ = E0 := rfl
      rw [hρ0_eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hL_E0_L, smul_smul, ← sq, ← Complex.ofReal_pow]
    have hint00 :
        (∫ s in (0 : ℝ)..1, (((Real.exp (-s / 2)) ^ 2 : ℝ) : ℂ) • E1) 0 0 = 0 := by
      rw [intervalIntegral.integral_smul_const]; simp [E1]
    have hmain00 :
        (NormedSpace.exp ((1 : ℝ) • effGen H γ L) * ρ₀ *
          (NormedSpace.exp ((1 : ℝ) • effGen H γ L))ᴴ) 0 0 = (Real.exp (-1) : ℂ) := by
      rw [hexp 1, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      have hρ00 : ρ₀ 0 0 = 1 := by simp [ρ₀]
      have hhalf : -(1 : ℝ) / 2 + -1 / 2 = -1 := by norm_num
      simp [Matrix.smul_apply, hρ00, hhalf]
    rw [hmat, Matrix.add_apply, hmain00, hint00, add_zero]
  have hdiff_ne : lindbladExactSol H γ L ρ₀ 1 - freeIter H γ L 1 ρ₀ 1 ≠ 0 := by
    intro hzero
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hzero
    rw [Matrix.sub_apply, hex_eq, hiter1_00] at h00
    simp only [ρ_ex, E0, E1, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      mul_zero, add_zero, Matrix.zero_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.zero_re] at h00
    have hsq : (1 - Real.exp (-1)) ^ 2 = 0 := by
      have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hexp2] at h00; linarith
    linarith [sq_eq_zero_iff.mp hsq, Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨H, γ, L, ρ₀, hH, hγ, hρ₀, htr, hc₁_pos,
    Matrix.traceNorm_pos_iff_ne_zero.mpr hdiff_ne, ?_⟩
  simpa using traceNorm_lindbladExactSol_sub_freeIter_le hH hγ L hρ₀ htr zero_lt_one
    Nat.one_pos (le_rfl : 1 ≤ 1)

end QubitBenchmark

end GlobalConvergence

end Papers.arxiv_2408_13601
