module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shahriar Akbar Sakib, Shaowu Pan,
"Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD",
arXiv:2408.06607v2, https://arxiv.org/abs/2408.06607v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Stabilized Dissipative Koopman Parameterization and Spectral Stability

Formalization of the stabilized dissipative Koopman operator parameterization from Section II.G
(`sec:stabilized_formulation`) and Section V.A (`dis_vs_std`, `std_vs_dis`) of Sakib and Pan,
*Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD* (`arXiv:2408.06607`).

Given a square real matrix `Q`, real damping parameters `σ : ι → ℝ`, a sampling timestep `Δt ≥ 0`,
and an invertible coordinate transformation matrix `P`, the paper constructs:
1. the continuous-time dissipative generator
   `Ã = Q - Qᵀ + diag (-σ₁², …, -σ_n²)`,
2. the discrete-time matrix exponential `Â = exp (Δt • Ã)`,
3. the similarity-transformed discrete-time Koopman matrix `A = P Â P⁻¹`.

We prove under standard Lean axioms:
- Every complex eigenvalue `λ` of `Ã` lies in the closed left half-plane (`λ.re ≤ 0`), and when
  every `σ i ≠ 0`, `Ã` is strictly Hurwitz stable (`λ.re < 0`, `Matrix.IsHurwitzStable`).
- Every complex eigenvalue `μ` of `Â = exp (Δt • Ã)` and of `A = P Â P⁻¹` satisfies `‖μ‖ ≤ 1`
  for `Δt ≥ 0`, and `‖μ‖ < 1` whenever `Δt > 0` and every `σ i ≠ 0`.
- The complex spectral radius satisfies `spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ 1` (and `< 1`
  on nonempty index types under strict damping with `Δt > 0`), and `Â` is a Euclidean
  `ℓ²`-contraction (`‖Â‖ ≤ 1`) whose conjugate `A = P Â P⁻¹` has uniformly bounded powers
  `‖A ^ k‖ ≤ ‖P‖ * ‖P⁻¹‖` (and `IsSchurStable` under strict damping with `Δt > 0`).
- Nontrivial `Fin 2` witnesses (damped rotation with non-orthogonal similarity transformation `P`,
  purely oscillatory neutrally stable case `σ = 0`, and an unstable unconstrained matrix exceeding
  spectral radius `1` illustrating the contrast with the unconstrained standard Koopman model).

## Main declarations

- `Papers.arxiv_2408_06607.dampingDiagonal`, `Papers.arxiv_2408_06607.dissipativeGenerator`,
  `dissipativeDiscreteBase`, `dissipativeKoopmanMatrix`.
- `Papers.arxiv_2408_06607.re_eigenvalue_dissipativeGenerator_le_zero`,
  `Papers.arxiv_2408_06607.re_eigenvalue_dissipativeGenerator_lt_zero`,
  `Papers.arxiv_2408_06607.isHurwitzStable_dissipativeGenerator`.
- `Papers.arxiv_2408_06607.norm_eigenvalue_dissipativeDiscreteBase_le_one`,
  `Papers.arxiv_2408_06607.norm_eigenvalue_dissipativeKoopmanMatrix_le_one`,
  `Papers.arxiv_2408_06607.norm_eigenvalue_dissipativeKoopmanMatrix_lt_one`,
  `Papers.arxiv_2408_06607.spectralRadius_dissipativeKoopmanMatrix_le_one`,
  `Papers.arxiv_2408_06607.spectralRadius_dissipativeKoopmanMatrix_lt_one`.
- `Papers.arxiv_2408_06607.l2OpNorm_dissipativeDiscreteBase_le_one`,
  `Papers.arxiv_2408_06607.l2OpNorm_pow_dissipativeKoopmanMatrix_le`,
  `Papers.arxiv_2408_06607.isSchurStable_dissipativeKoopmanMatrix`.
- `dissipative_fin_two_witness`, `unconstrained_unstable_witness`.

## Source correspondence

Formalizes `root.tex`:
- Section II.G (`\label{sec:stabilized_formulation}`, lines 350–372): `dampingDiagonal`,
  `dissipativeGenerator`, `dissipativeDiscreteBase`, `dissipativeKoopmanMatrix`,
  `re_eigenvalue_dissipativeGenerator_le_zero`, `re_eigenvalue_dissipativeGenerator_lt_zero`,
  `isHurwitzStable_dissipativeGenerator`, `norm_eigenvalue_dissipativeDiscreteBase_le_one`,
  `norm_eigenvalue_dissipativeKoopmanMatrix_le_one`,
  `norm_eigenvalue_dissipativeKoopmanMatrix_lt_one`, `l2OpNorm_dissipativeDiscreteBase_le_one`,
  `l2OpNorm_pow_dissipativeKoopmanMatrix_le`, `isSchurStable_dissipativeKoopmanMatrix`.
- Section V.A (lines 757–775): `spectralRadius_dissipativeKoopmanMatrix_le_one`,
  `spectralRadius_dissipativeKoopmanMatrix_lt_one`, `dissipative_fin_two_witness`,
  `unconstrained_unstable_witness`.
-/

@[expose] public section

open Matrix NormedSpace Polynomial
open scoped Matrix ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2408_06607

section DefinitionsBasic

variable {ι : Type*} [DecidableEq ι]

/-- Negative semidefinite diagonal damping matrix $C = \mathrm{diag}(-\sigma_1^2, \dots,
-\sigma_{\tilde{n}}^2)$ with nonpositive real diagonal entries. -/
def dampingDiagonal (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ -(σ i) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2408_06607.dampingDiagonal`. -/
lemma dampingDiagonal_def (σ : ι → ℝ) :
    dampingDiagonal σ = Matrix.diagonal fun i ↦ -(σ i) ^ 2 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2408_06607.dampingDiagonal`. -/
@[simp, grind =]
lemma dampingDiagonal_apply (σ : ι → ℝ) (i j : ι) :
    dampingDiagonal σ i j = if i = j then -(σ i) ^ 2 else 0 := by
  simp [dampingDiagonal, Matrix.diagonal_apply]

/-- Symmetry of `Papers.arxiv_2408_06607.dampingDiagonal`. -/
lemma isSymm_dampingDiagonal (σ : ι → ℝ) : (dampingDiagonal σ).IsSymm := by
  ext i j
  by_cases h : i = j <;> simp [dampingDiagonal, h, eq_comm]

/-- Continuous-time dissipative Koopman generator
$\tilde{A} = Q - Q^\top + \mathrm{diag}(-\sigma_1^2, \dots, -\sigma_{\tilde{n}}^2)$. -/
def dissipativeGenerator (Q : Matrix ι ι ℝ) (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Q - Qᵀ + dampingDiagonal σ

/-- Definitional unfolding of `Papers.arxiv_2408_06607.dissipativeGenerator`. -/
lemma dissipativeGenerator_def (Q : Matrix ι ι ℝ) (σ : ι → ℝ) :
    dissipativeGenerator Q σ = Q - Qᵀ + dampingDiagonal σ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2408_06607.dissipativeGenerator`. -/
@[simp, grind =]
lemma dissipativeGenerator_apply (Q : Matrix ι ι ℝ) (σ : ι → ℝ) (i j : ι) :
    dissipativeGenerator Q σ i j = Q i j - Q j i + if i = j then -(σ i) ^ 2 else 0 := by
  simp [dissipativeGenerator]

/-- The symmetric part of `dissipativeGenerator Q σ` is `2 • dampingDiagonal σ`. -/
theorem dissipativeGenerator_add_transpose (Q : Matrix ι ι ℝ) (σ : ι → ℝ) :
    dissipativeGenerator Q σ + (dissipativeGenerator Q σ)ᵀ = (2 : ℝ) • dampingDiagonal σ := by
  ext i j
  by_cases h : i = j
  · subst h; simp [dissipativeGenerator]; ring
  · simp [dissipativeGenerator, h, Ne.symm h]

end DefinitionsBasic

section DefinitionsExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Discrete-time base Koopman matrix $\hat{A} = \exp(\Delta t \cdot \tilde{A})$ obtained by matrix
exponentiation of the continuous-time dissipative generator scaled by $\Delta t$. -/
noncomputable def dissipativeDiscreteBase (Q : Matrix ι ι ℝ) (σ : ι → ℝ) (Δt : ℝ) :
    Matrix ι ι ℝ :=
  exp (Δt • dissipativeGenerator Q σ)

/-- Definitional unfolding of `Papers.arxiv_2408_06607.dissipativeDiscreteBase`. -/
lemma dissipativeDiscreteBase_def (Q : Matrix ι ι ℝ) (σ : ι → ℝ) (Δt : ℝ) :
    dissipativeDiscreteBase Q σ Δt = exp (Δt • dissipativeGenerator Q σ) := rfl

/-- At timestep $\Delta t = 0$, `dissipativeDiscreteBase Q σ 0` is the identity matrix. -/
@[simp, grind =]
lemma dissipativeDiscreteBase_zero (Q : Matrix ι ι ℝ) (σ : ι → ℝ) :
    dissipativeDiscreteBase Q σ 0 = 1 := by
  simp [dissipativeDiscreteBase]

/-- Similarity-transformed discrete-time dissipative Koopman matrix $A = P \hat{A} P^{-1}$. -/
noncomputable def dissipativeKoopmanMatrix (P Q : Matrix ι ι ℝ) (σ : ι → ℝ) (Δt : ℝ) :
    Matrix ι ι ℝ :=
  P * dissipativeDiscreteBase Q σ Δt * P⁻¹

/-- Definitional unfolding of `Papers.arxiv_2408_06607.dissipativeKoopmanMatrix`. -/
lemma dissipativeKoopmanMatrix_def (P Q : Matrix ι ι ℝ) (σ : ι → ℝ) (Δt : ℝ) :
    dissipativeKoopmanMatrix P Q σ Δt = P * dissipativeDiscreteBase Q σ Δt * P⁻¹ := rfl

/-- At timestep $\Delta t = 0$, `dissipativeKoopmanMatrix P Q σ 0 = 1` for invertible `P`. -/
lemma dissipativeKoopmanMatrix_zero {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) (σ : ι → ℝ) :
    dissipativeKoopmanMatrix P Q σ 0 = 1 := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  simp [dissipativeKoopmanMatrix, Matrix.mul_nonsing_inv P hdet]

/-- `dissipativeKoopmanMatrix P Q σ Δt` equals the exponential of the conjugate generator
$P (\Delta t \cdot \tilde{A}) P^{-1}$ whenever $P$ is invertible. -/
theorem dissipativeKoopmanMatrix_eq_exp_conj {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) (σ : ι → ℝ) (Δt : ℝ) :
    dissipativeKoopmanMatrix P Q σ Δt = exp (P * (Δt • dissipativeGenerator Q σ) * P⁻¹) := by
  rw [dissipativeKoopmanMatrix, dissipativeDiscreteBase, Matrix.exp_conj P _ hP]

end DefinitionsExp

section SpectralStability

private lemma norm_sq_sum_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < ∑ i : ι, ‖v i‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, by positivity⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma re_conj_dotProduct_dissipativeGenerator_mulVec (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    (v : ι → ℂ) :
    (star v ⬝ᵥ ((dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) *ᵥ v)).re =
      -∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2 := by
  set M : Matrix ι ι ℂ := (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ)
  have hM_add : M + Mᴴ = (2 : ℂ) • (dampingDiagonal σ).map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [M, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        dissipativeGenerator_apply, dampingDiagonal_apply, ↓reduceIte, Matrix.smul_apply,
        smul_eq_mul, RCLike.star_def, sub_self, zero_add]
      change ((-(σ i) ^ 2 : ℝ) : ℂ) + (starRingEnd ℂ) ((-(σ i) ^ 2 : ℝ) : ℂ) =
        2 * ((-(σ i) ^ 2 : ℝ) : ℂ)
      rw [Complex.conj_ofReal]
      ring
    · simp [M, Matrix.conjTranspose_apply, dissipativeGenerator_apply, dampingDiagonal_apply,
        h, Ne.symm h]
  have hconj : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ v) := by
    change (starRingEnd ℂ) (∑ i : ι, (starRingEnd ℂ) (v i) * ∑ j : ι, M i j * v j) =
      ∑ j : ι, (starRingEnd ℂ) (v j) * ∑ i : ι, (starRingEnd ℂ) (M i j) * v i
    rw [map_sum]
    have h1 (i : ι) :
        (starRingEnd ℂ) ((starRingEnd ℂ) (v i) * ∑ j : ι, M i j * v j) =
          ∑ j : ι, v i * ((starRingEnd ℂ) (M i j) * (starRingEnd ℂ) (v j)) := by
      rw [map_mul, starRingEnd_self_apply, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htwo_re : ((2 : ℝ) * (star v ⬝ᵥ (M *ᵥ v)).re : ℂ) =
      star v ⬝ᵥ ((M + Mᴴ) *ᵥ v) := by
    have hsum : star v ⬝ᵥ (M *ᵥ v) + star (star v ⬝ᵥ (M *ᵥ v)) =
        ((2 : ℝ) * (star v ⬝ᵥ (M *ᵥ v)).re : ℂ) := by
      rw [RCLike.star_def, Complex.add_conj]
      push_cast
      ring
    rw [← hsum, hconj, Matrix.add_mulVec, dotProduct_add]
  have hrhs : star v ⬝ᵥ ((M + Mᴴ) *ᵥ v) =
      ((2 : ℝ) * (-∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2) : ℂ) := by
    rw [hM_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hsum_eq :
        star v ⬝ᵥ ((dampingDiagonal σ).map (algebraMap ℝ ℂ) *ᵥ v) =
          ((-∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      change ∑ i : ι, (starRingEnd ℂ) (v i) *
        ∑ j : ι, (algebraMap ℝ ℂ (dampingDiagonal σ i j)) * v j = _
      have hterm (i : ι) :
          (starRingEnd ℂ) (v i) *
            ∑ j : ι, (algebraMap ℝ ℂ (dampingDiagonal σ i j)) * v j =
            -((σ i : ℂ) ^ 2 * ((‖v i‖ ^ 2 : ℝ) : ℂ)) := by
        have hite : ∀ j : ι, (algebraMap ℝ ℂ (dampingDiagonal σ i j)) * v j =
            if j = i then ((-(σ i) ^ 2 : ℝ) : ℂ) * v i else 0 := fun j ↦ by
          by_cases h : i = j
          · subst h; simp
          · simp [dampingDiagonal_apply, h, Ne.symm h]
        rw [Finset.sum_congr rfl fun j _ ↦ hite j]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hnorm : (starRingEnd ℂ) (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          (starRingEnd ℂ) (v i) * (((-(σ i) ^ 2 : ℝ) : ℂ) * v i)
              = ((-(σ i) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (v i) * v i) := by ring
          _ = -((σ i : ℂ) ^ 2 * ((‖v i‖ ^ 2 : ℝ) : ℂ)) := by rw [hnorm]; push_cast; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib]
      push_cast
      ring
    rw [hsum_eq]
    push_cast
    ring
  have hcast : (((2 : ℝ) * (star v ⬝ᵥ (M *ᵥ v)).re : ℝ) : ℂ) =
      (((2 : ℝ) * (-∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2) : ℝ) : ℂ) := by
    calc
      (((2 : ℝ) * (star v ⬝ᵥ (M *ᵥ v)).re : ℝ) : ℂ)
          = ((2 : ℝ) : ℂ) * ((star v ⬝ᵥ (M *ᵥ v)).re : ℂ) := by push_cast; rfl
      _ = star v ⬝ᵥ ((M + Mᴴ) *ᵥ v) := htwo_re
      _ = ((2 : ℝ) : ℂ) * ((-∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
            simpa using hrhs
      _ = (((2 : ℝ) * (-∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  have hreal_eq := Complex.ofReal_injective hcast
  linarith

private lemma re_eigenpair_dissipativeGenerator_eq (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    {lam : ℂ} {v : ι → ℂ}
    (heig : (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    lam.re * ∑ i : ι, ‖v i‖ ^ 2 = -∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2 := by
  have hdot : star v ⬝ᵥ ((dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) *ᵥ v) =
      lam * ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre := re_conj_dotProduct_dissipativeGenerator_mulVec Q σ v
  rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact hre

/-- Every complex eigenpair `(lam, v)` of the continuous-time dissipative generator
`dissipativeGenerator Q σ` has `lam.re ≤ 0`. -/
theorem re_eigenpair_dissipativeGenerator_le_zero (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    {lam : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) *ᵥ v = lam • v) :
    lam.re ≤ 0 := by
  have hsum_pos := norm_sq_sum_pos_of_ne_zero hv
  have hrel := re_eigenpair_dissipativeGenerator_eq Q σ heig
  have hnonpos : -∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  nlinarith

/-- Every complex eigenvalue (root of the characteristic polynomial) of `dissipativeGenerator Q σ`
lies in the closed left half-plane `lam.re ≤ 0`. -/
theorem re_eigenvalue_dissipativeGenerator_le_zero (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    {lam : ℂ} (hlam : aeval lam (dissipativeGenerator Q σ).charpoly = 0) :
    lam.re ≤ 0 := by
  have haeval : ((dissipativeGenerator Q σ).map (algebraMap ℝ ℂ)).charpoly.eval lam = 0 := by
    rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at haeval
  obtain ⟨v, hv, hmv⟩ := haeval
  have heig : (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) *ᵥ v = lam • v := by
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv
  exact re_eigenpair_dissipativeGenerator_le_zero Q σ hv heig

/-- When every damping parameter is nonzero (`∀ i, σ i ≠ 0`), every complex eigenvalue of
`dissipativeGenerator Q σ` lies in the open left half-plane `lam.re < 0`. -/
theorem re_eigenvalue_dissipativeGenerator_lt_zero (Q : Matrix ι ι ℝ) {σ : ι → ℝ}
    (hσ : ∀ i, σ i ≠ 0) {lam : ℂ} (hlam : aeval lam (dissipativeGenerator Q σ).charpoly = 0) :
    lam.re < 0 := by
  have haeval : ((dissipativeGenerator Q σ).map (algebraMap ℝ ℂ)).charpoly.eval lam = 0 := by
    rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at haeval
  obtain ⟨v, hv, hmv⟩ := haeval
  have heig : (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) *ᵥ v = lam • v := by
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv
  have hsum_pos := norm_sq_sum_pos_of_ne_zero hv
  have hrel := re_eigenpair_dissipativeGenerator_eq Q σ heig
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hpos : 0 < ∑ i : ι, (σ i) ^ 2 * ‖v i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ by positivity)
      ⟨i₀, Finset.mem_univ _,
        mul_pos (sq_pos_of_ne_zero (hσ i₀)) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
  nlinarith

/-- When every damping parameter is nonzero (`∀ i, σ i ≠ 0`), `dissipativeGenerator Q σ` is
strictly Hurwitz stable (`Matrix.IsHurwitzStable`). -/
theorem isHurwitzStable_dissipativeGenerator (Q : Matrix ι ι ℝ) {σ : ι → ℝ}
    (hσ : ∀ i, σ i ≠ 0) :
    (dissipativeGenerator Q σ).IsHurwitzStable :=
  Matrix.isHurwitzStable_iff.mpr fun _ hlam ↦
    re_eigenvalue_dissipativeGenerator_lt_zero Q hσ hlam

private lemma map_exp_real_to_complex (M : Matrix ι ι ℝ) :
    (exp M).map (algebraMap ℝ ℂ) = exp (M.map (algebraMap ℝ ℂ)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := RingHom.mapMatrix (algebraMap ℝ ℂ)
  have hcont : Continuous φ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact NormedSpace.map_exp φ hcont M

private noncomputable def toEuclideanCLM_algEquiv (𝕜 : Type*) [RCLike 𝕜] :
    Matrix ι ι 𝕜 ≃ₐ[𝕜] (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) where
  toFun A := Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) A
  invFun T := (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm T
  left_inv A := (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm_apply_apply A
  right_inv T := (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).apply_symm_apply T
  map_mul' A B := by
    ext v i
    change ((Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (A * B)) v).ofLp i =
      ((Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) A)
        ((Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) B) v)).ofLp i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec_mulVec]
  map_add' A B := map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)) A B
  commutes' c := by
    ext v i
    change ((Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (algebraMap 𝕜 (Matrix ι ι 𝕜) c)) v).ofLp i =
      ((algebraMap 𝕜 (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) c) v).ofLp i
    rw [Matrix.ofLp_toEuclideanCLM, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private lemma toEuclideanCLM_exp {𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (exp M) =
      exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix ι ι 𝕜) := .restrictScalars ℚ 𝕜 _
  let : NormedAlgebra ℚ (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) := .restrictScalars ℚ 𝕜 _
  let φ : Matrix ι ι 𝕜 →+* (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
    (toEuclideanCLM_algEquiv (ι := ι) 𝕜).toRingHom
  have hcont : Continuous φ :=
    (toEuclideanCLM_algEquiv (ι := ι) 𝕜).toLinearEquiv.toContinuousLinearEquiv.continuous
  exact NormedSpace.map_exp φ hcont M

private lemma spectrum_matrix_eq_toEuclideanCLM (M : Matrix ι ι ℂ) :
    spectrum ℂ M = spectrum ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) :=
  (AlgEquiv.spectrum_eq (toEuclideanCLM_algEquiv (ι := ι) ℂ) M).symm

private lemma spectrum_exp_matrix (M : Matrix ι ι ℂ) :
    spectrum ℂ (exp M) = exp '' spectrum ℂ M := by
  rw [spectrum_matrix_eq_toEuclideanCLM (exp M), toEuclideanCLM_exp M,
    ContinuousLinearMap.spectrum_exp, ← spectrum_matrix_eq_toEuclideanCLM M]

private lemma mem_spectrum_complex_iff_isRoot_charpoly (M : Matrix ι ι ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ aeval z M.charpoly = 0 := by
  have haeval : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  rfl

/-- Every complex element in the spectrum of `dissipativeDiscreteBase Q σ Δt` has norm at most `1`
for every timestep `Δt ≥ 0`. -/
theorem norm_mem_spectrum_dissipativeDiscreteBase_le_one (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((dissipativeDiscreteBase Q σ Δt).map (algebraMap ℝ ℂ))) :
    ‖μ‖ ≤ 1 := by
  rw [dissipativeDiscreteBase, map_exp_real_to_complex, spectrum_exp_matrix] at hμ
  obtain ⟨z, hz, rfl⟩ := hμ
  have hmap_smul : (Δt • dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) =
      (Δt : ℂ) • (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [hmap_smul] at hz
  have hz_re : z.re ≤ 0 := by
    rcases hΔt.eq_or_lt with rfl | hΔt_pos
    · simp only [Complex.ofReal_zero, zero_smul] at hz
      have : z = 0 := by
        rcases isEmpty_or_nonempty ι with hE | hN
        · exfalso; rw [spectrum.of_subsingleton] at hz; exact hz
        · rwa [spectrum.zero_eq, Set.mem_singleton_iff] at hz
      simp [this]
    · have hne : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt_pos.ne'
      have hscaled :
          ((Δt : ℂ)⁻¹ * z) ∈ spectrum ℂ ((dissipativeGenerator Q σ).map (algebraMap ℝ ℂ)) := by
        have heq : (Δt : ℂ) • (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) =
            (Units.mk0 (Δt : ℂ) hne) • (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) := rfl
        rw [heq, spectrum.unit_smul_eq_smul] at hz
        rcases hz with ⟨w, hw, hwz⟩
        have : (Δt : ℂ)⁻¹ * z = w := by
          rw [← hwz]; simp [smul_eq_mul, inv_mul_cancel_left₀ hne]
        rwa [this]
      rw [mem_spectrum_complex_iff_isRoot_charpoly] at hscaled
      have hw_re := re_eigenvalue_dissipativeGenerator_le_zero Q σ hscaled
      have hre_calc : ((Δt : ℂ)⁻¹ * z).re = Δt⁻¹ * z.re := by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [hre_calc] at hw_re
      have hinv_pos : 0 < Δt⁻¹ := inv_pos.mpr hΔt_pos
      nlinarith
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr hz_re

/-- Every complex eigenvalue of `dissipativeDiscreteBase Q σ Δt` lies in the closed unit disk
`‖μ‖ ≤ 1` for every timestep `Δt ≥ 0`. -/
theorem norm_eigenvalue_dissipativeDiscreteBase_le_one (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {μ : ℂ}
    (hμ : aeval μ (dissipativeDiscreteBase Q σ Δt).charpoly = 0) :
    ‖μ‖ ≤ 1 :=
  norm_mem_spectrum_dissipativeDiscreteBase_le_one Q σ hΔt
    ((mem_spectrum_complex_iff_isRoot_charpoly _ _).mpr hμ)

/-- Under strict damping (`∀ i, σ i ≠ 0`) and positive timestep `Δt > 0`, every complex element in
the spectrum of `dissipativeDiscreteBase Q σ Δt` lies strictly inside the open unit disk `‖μ‖ < 1`.
-/
theorem norm_mem_spectrum_dissipativeDiscreteBase_lt_one (Q : Matrix ι ι ℝ) {σ : ι → ℝ}
    (hσ : ∀ i, σ i ≠ 0) {Δt : ℝ} (hΔt : 0 < Δt) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((dissipativeDiscreteBase Q σ Δt).map (algebraMap ℝ ℂ))) :
    ‖μ‖ < 1 := by
  rw [dissipativeDiscreteBase, map_exp_real_to_complex, spectrum_exp_matrix] at hμ
  obtain ⟨z, hz, rfl⟩ := hμ
  have hmap_smul : (Δt • dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) =
      (Δt : ℂ) • (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [hmap_smul] at hz
  have hne : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt.ne'
  have hscaled :
      ((Δt : ℂ)⁻¹ * z) ∈ spectrum ℂ ((dissipativeGenerator Q σ).map (algebraMap ℝ ℂ)) := by
    have heq : (Δt : ℂ) • (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) =
        (Units.mk0 (Δt : ℂ) hne) • (dissipativeGenerator Q σ).map (algebraMap ℝ ℂ) := rfl
    rw [heq, spectrum.unit_smul_eq_smul] at hz
    rcases hz with ⟨w, hw, hwz⟩
    have : (Δt : ℂ)⁻¹ * z = w := by
      rw [← hwz]; simp [smul_eq_mul, inv_mul_cancel_left₀ hne]
    rwa [this]
  rw [mem_spectrum_complex_iff_isRoot_charpoly] at hscaled
  have hw_re := re_eigenvalue_dissipativeGenerator_lt_zero Q hσ hscaled
  have hre_calc : ((Δt : ℂ)⁻¹ * z).re = Δt⁻¹ * z.re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hre_calc] at hw_re
  have hinv_pos : 0 < Δt⁻¹ := inv_pos.mpr hΔt
  have hz_re : z.re < 0 := by nlinarith
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  exact Real.exp_lt_one_iff.mpr hz_re

/-- Similarity transformation `P * M * P⁻¹` preserves the characteristic polynomial and hence the
complex spectrum when `P` is invertible. -/
theorem spectrum_dissipativeKoopmanMatrix_eq {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) (σ : ι → ℝ) (Δt : ℝ) :
    spectrum ℂ ((dissipativeKoopmanMatrix P Q σ Δt).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((dissipativeDiscreteBase Q σ Δt).map (algebraMap ℝ ℂ)) := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  ext z
  rw [mem_spectrum_complex_iff_isRoot_charpoly, mem_spectrum_complex_iff_isRoot_charpoly]
  have hchar : (dissipativeKoopmanMatrix P Q σ Δt).charpoly =
      (dissipativeDiscreteBase Q σ Δt).charpoly := by
    rw [dissipativeKoopmanMatrix, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
  rw [hchar]

/-- **Discrete-time eigenvalue stability of the dissipative Koopman operator.** For every invertible
coordinate transformation `P`, arbitrary real matrix `Q`, damping parameters `σ`, and sampling
timestep `Δt ≥ 0`, every complex eigenvalue `μ` of `A = P exp (Δt • (Q - Qᵀ + C)) P⁻¹` lies in
the closed unit disk `‖μ‖ ≤ 1`. -/
theorem norm_eigenvalue_dissipativeKoopmanMatrix_le_one {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) (σ : ι → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) {μ : ℂ}
    (hμ : aeval μ (dissipativeKoopmanMatrix P Q σ Δt).charpoly = 0) :
    ‖μ‖ ≤ 1 := by
  have hmem := (mem_spectrum_complex_iff_isRoot_charpoly _ _).mpr hμ
  rw [spectrum_dissipativeKoopmanMatrix_eq hP] at hmem
  exact norm_mem_spectrum_dissipativeDiscreteBase_le_one Q σ hΔt hmem

/-- **Strict discrete-time eigenvalue stability under positive damping.** Under the hypotheses of
`norm_eigenvalue_dissipativeKoopmanMatrix_le_one`, if `Δt > 0` and every `σ i ≠ 0`, then every
complex eigenvalue `μ` of `dissipativeKoopmanMatrix P Q σ Δt` lies strictly inside the open unit
disk `‖μ‖ < 1`. -/
theorem norm_eigenvalue_dissipativeKoopmanMatrix_lt_one {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) {Δt : ℝ} (hΔt : 0 < Δt) {μ : ℂ}
    (hμ : aeval μ (dissipativeKoopmanMatrix P Q σ Δt).charpoly = 0) :
    ‖μ‖ < 1 := by
  have hmem := (mem_spectrum_complex_iff_isRoot_charpoly _ _).mpr hμ
  rw [spectrum_dissipativeKoopmanMatrix_eq hP] at hmem
  exact norm_mem_spectrum_dissipativeDiscreteBase_lt_one Q hσ hΔt hmem

/-- **Spectral radius bound for the dissipative Koopman operator.** The complex spectral radius of
`dissipativeKoopmanMatrix P Q σ Δt` never exceeds `1` for any `Δt ≥ 0` and invertible `P`. -/
theorem spectralRadius_dissipativeKoopmanMatrix_le_one {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) (σ : ι → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    spectralRadius ℂ ((dissipativeKoopmanMatrix P Q σ Δt).map (algebraMap ℝ ℂ)) ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [spectrum_dissipativeKoopmanMatrix_eq hP] at hμ
  exact_mod_cast norm_mem_spectrum_dissipativeDiscreteBase_le_one Q σ hΔt hμ

/-- **Strict spectral radius bound under positive damping.** On a nonempty index type
`[Nonempty ι]`, when `∀ i, σ i ≠ 0` and `Δt > 0`, the complex spectral radius of
`dissipativeKoopmanMatrix P Q σ Δt` is strictly less than `1`. -/
theorem spectralRadius_dissipativeKoopmanMatrix_lt_one [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) {Δt : ℝ} (hΔt : 0 < Δt) :
    spectralRadius ℂ ((dissipativeKoopmanMatrix P Q σ Δt).map (algebraMap ℝ ℂ)) < 1 := by
  open scoped Matrix.Norms.L2Operator in
  refine spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ ?_
  rw [spectrum_dissipativeKoopmanMatrix_eq hP] at hμ
  exact_mod_cast norm_mem_spectrum_dissipativeDiscreteBase_lt_one Q hσ hΔt hμ

end SpectralStability

section ContractionAndPowerBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma real_inner_dissipativeGenerator_le_zero (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (dissipativeGenerator Q σ) v⟫_ℝ ≤ 0 := by
  rw [Matrix.inner_toEuclideanCLM]
  have hsymm := dissipativeGenerator_add_transpose Q σ
  have htr : v.ofLp ⬝ᵥ (dissipativeGenerator Q σ)ᵀ *ᵥ v.ofLp =
      v.ofLp ⬝ᵥ dissipativeGenerator Q σ *ᵥ v.ofLp := by
    calc
      v.ofLp ⬝ᵥ (dissipativeGenerator Q σ)ᵀ *ᵥ v.ofLp
          = (v.ofLp ᵥ* (dissipativeGenerator Q σ)ᵀ) ⬝ᵥ v.ofLp :=
            Matrix.dotProduct_mulVec v.ofLp _ v.ofLp
      _ = (dissipativeGenerator Q σ *ᵥ v.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.vecMul_transpose]
      _ = v.ofLp ⬝ᵥ dissipativeGenerator Q σ *ᵥ v.ofLp := dotProduct_comm _ _
  have htwo : 2 * (v.ofLp ⬝ᵥ dissipativeGenerator Q σ *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ ((2 : ℝ) • dampingDiagonal σ) *ᵥ v.ofLp := by
    rw [← hsymm, Matrix.add_mulVec, dotProduct_add, htr]
    ring
  have hrhs : v.ofLp ⬝ᵥ ((2 : ℝ) • dampingDiagonal σ) *ᵥ v.ofLp =
      ∑ i : ι, 2 * (-(σ i) ^ 2) * (v.ofLp i) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change 2 * ∑ i : ι, v.ofLp i * ((dampingDiagonal σ *ᵥ v.ofLp) i) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dampingDiagonal, Matrix.mulVec_diagonal]
    ring
  have hnonpos : ∑ i : ι, 2 * (-(σ i) ^ 2) * (v.ofLp i) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by nlinarith [sq_nonneg (σ i), sq_nonneg (v.ofLp i)]
  linarith

/-- **Energy dissipation along the continuous-time semigroup.** For every `t ≥ 0` and every vector
`x ∈ ℝⁿ`, the Euclidean norm of `exp (t • dissipativeGenerator Q σ) *ᵥ x` is at most `‖x‖`. -/
theorem norm_dissipativeDiscreteBase_mulVec_le (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (x : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (dissipativeDiscreteBase Q σ Δt) x‖ ≤ ‖x‖ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (dissipativeGenerator Q σ)
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ exp (t • L) x
  have hderiv : ∀ t : ℝ, HasDerivAt γ (L (γ t)) t := fun t ↦ by
    have h := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x)
    simpa [γ, mul_apply_eq_comp] using h
  have hnorm_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, L (γ t)⟫_ℝ) t :=
    fun t ↦ by
      have h := HasDerivAt.inner ℝ (hderiv t) (hderiv t)
      have hfun : (fun s ↦ ⟪γ s, γ s⟫_ℝ) = fun s ↦ ‖γ s‖ ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq (γ s)
      rw [hfun] at h
      simpa [real_inner_comm, two_mul] using h
  have hanti : Antitone (fun t : ℝ ↦ ‖γ t‖ ^ 2) :=
    antitone_of_deriv_nonpos (fun t ↦ (hnorm_deriv t).differentiableAt) fun t ↦ by
      rw [(hnorm_deriv t).deriv]
      have hdiss : ⟪γ t, L (γ t)⟫_ℝ ≤ 0 := real_inner_dissipativeGenerator_le_zero Q σ (γ t)
      linarith
  have hsq : ‖γ Δt‖ ^ 2 ≤ ‖γ 0‖ ^ 2 := hanti hΔt
  have h0 : γ 0 = x := by
    have h0_smul : (0 : ℝ) • L = 0 := zero_smul ℝ L
    change (exp ((0 : ℝ) • L)) x = x
    rw [h0_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hΔt_eq : γ Δt =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (dissipativeDiscreteBase Q σ Δt) x := by
    change exp (Δt • L) x = _
    have hsmul : Δt • L = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (Δt • dissipativeGenerator Q σ) :=
      (map_smul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) Δt _).symm
    rw [hsmul, ← toEuclideanCLM_exp]
    rfl
  rw [h0, hΔt_eq] at hsq
  nlinarith [norm_nonneg
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (dissipativeDiscreteBase Q σ Δt) x), norm_nonneg x]

open scoped Matrix.Norms.L2Operator in
/-- **Euclidean contraction of the discrete-time base Koopman matrix.** For every `Δt ≥ 0`,
`dissipativeDiscreteBase Q σ Δt` has Euclidean `ℓ²` operator norm at most `1`. -/
theorem l2OpNorm_dissipativeDiscreteBase_le_one (Q : Matrix ι ι ℝ) (σ : ι → ℝ)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ‖dissipativeDiscreteBase Q σ Δt‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa [one_mul] using norm_dissipativeDiscreteBase_mulVec_le Q σ hΔt x

open scoped Matrix.Norms.L2Operator in
/-- **Uniform Lyapunov power stability of the dissipative Koopman operator.** For every invertible
`P`, arbitrary `Q`, damping `σ`, timestep `Δt ≥ 0`, and rollout horizon `k : ℕ`, the `k`-th power
of `A = P Â P⁻¹` satisfies `‖A ^ k‖ ≤ ‖P‖ * ‖P⁻¹‖` in the Euclidean `ℓ²` operator norm. -/
theorem l2OpNorm_pow_dissipativeKoopmanMatrix_le {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) (σ : ι → ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (k : ℕ) :
    ‖(dissipativeKoopmanMatrix P Q σ Δt) ^ k‖ ≤ ‖P‖ * ‖P⁻¹‖ := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hpow : (dissipativeKoopmanMatrix P Q σ Δt) ^ k =
      P * (dissipativeDiscreteBase Q σ Δt) ^ k * P⁻¹ := by
    induction k with
    | zero =>
      simp [Matrix.mul_nonsing_inv P hdet]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, dissipativeKoopmanMatrix]
      calc
        P * dissipativeDiscreteBase Q σ Δt ^ k * P⁻¹ *
            (P * dissipativeDiscreteBase Q σ Δt * P⁻¹)
            = P * dissipativeDiscreteBase Q σ Δt ^ k * (P⁻¹ * P) *
                dissipativeDiscreteBase Q σ Δt * P⁻¹ := by
                  simp only [Matrix.mul_assoc]
        _ = P * (dissipativeDiscreteBase Q σ Δt ^ k * dissipativeDiscreteBase Q σ Δt) * P⁻¹ := by
              rw [Matrix.nonsing_inv_mul P hdet, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
  have hbase_pow : ‖(dissipativeDiscreteBase Q σ Δt) ^ k‖ ≤ 1 := by
    clear hpow
    induction k with
    | zero => simpa using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℝ)
    | succ k ih =>
      rw [pow_succ]
      calc
        ‖dissipativeDiscreteBase Q σ Δt ^ k * dissipativeDiscreteBase Q σ Δt‖
            ≤ ‖dissipativeDiscreteBase Q σ Δt ^ k‖ * ‖dissipativeDiscreteBase Q σ Δt‖ :=
              norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih (l2OpNorm_dissipativeDiscreteBase_le_one Q σ hΔt)
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  rw [hpow]
  calc
    ‖P * (dissipativeDiscreteBase Q σ Δt) ^ k * P⁻¹‖
        ≤ ‖P * (dissipativeDiscreteBase Q σ Δt) ^ k‖ * ‖P⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖(dissipativeDiscreteBase Q σ Δt) ^ k‖) * ‖P⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖P‖ * 1) * ‖P⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbase_pow (norm_nonneg _)) (norm_nonneg _)
    _ = ‖P‖ * ‖P⁻¹‖ := by rw [mul_one]

/-- **Discrete-time asymptotic (Schur) stability under strict damping.** When `P` is invertible,
`Δt > 0`, and every damping parameter satisfies `σ i ≠ 0`, the dissipative Koopman matrix
`dissipativeKoopmanMatrix P Q σ Δt` is Schur stable: `A ^ k → 0` as `k → ∞`. -/
theorem isSchurStable_dissipativeKoopmanMatrix {P : Matrix ι ι ℝ} (hP : IsUnit P)
    (Q : Matrix ι ι ℝ) {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) {Δt : ℝ} (hΔt : 0 < Δt) :
    (dissipativeKoopmanMatrix P Q σ Δt).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  have hmap : (dissipativeKoopmanMatrix P Q σ Δt).map Complex.ofRealHom =
      (dissipativeKoopmanMatrix P Q σ Δt).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, spectrum_dissipativeKoopmanMatrix_eq hP] at hμ
  exact norm_mem_spectrum_dissipativeDiscreteBase_lt_one Q hσ hΔt hμ

end ContractionAndPowerBounds

section Witnesses

/-- Non-degenerate `Fin 2` witness: with a non-orthogonal invertible similarity matrix `P`,
a skew-coupled generator `Q` (producing complex conjugate eigenvalues), positive damping `σ`,
and timestep `Δt = 1 / 10`, the dissipative Koopman matrix has spectral radius strictly less than
`1`, is Schur stable, and has uniformly bounded powers; while setting `σ = 0` yields a neutrally
stable orthogonal rotation with spectral radius `≤ 1`. -/
theorem dissipative_fin_two_witness :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      IsUnit P ∧ P ≠ 1 ∧ (Q - Qᵀ) ≠ 0 ∧ (∀ i, σ i ≠ 0) ∧
        (dissipativeGenerator Q σ).IsHurwitzStable ∧
        spectralRadius ℂ ((dissipativeKoopmanMatrix P Q σ (1 / 10)).map (algebraMap ℝ ℂ)) < 1 ∧
        (dissipativeKoopmanMatrix P Q σ (1 / 10)).IsSchurStable ∧
        spectralRadius ℂ ((dissipativeKoopmanMatrix P Q 0 (1 / 10)).map (algebraMap ℝ ℂ)) ≤ 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 1)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else 0
  let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  have hP_det : P.det = 2 := by
    simp [P, Matrix.det_fin_two]
  have hP_unit : IsUnit P :=
    (Matrix.isUnit_iff_isUnit_det P).mpr
      (by rw [hP_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hP_ne_one : P ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    norm_num [P] at this
  have hQ_skew : Q - Qᵀ ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Q, Matrix.of_apply] at this
    norm_num at this
  have hσ : ∀ i : Fin 2, σ i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [σ]
  have hdt_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hdt_nonneg : (0 : ℝ) ≤ 1 / 10 := by norm_num
  exact ⟨P, Q, σ, hP_unit, hP_ne_one, hQ_skew, hσ,
    isHurwitzStable_dissipativeGenerator Q hσ,
    spectralRadius_dissipativeKoopmanMatrix_lt_one hP_unit Q hσ hdt_pos,
    isSchurStable_dissipativeKoopmanMatrix hP_unit Q hσ hdt_pos,
    spectralRadius_dissipativeKoopmanMatrix_le_one hP_unit Q 0 hdt_nonneg⟩

/-- Contrast witness (Section V.A): an unconstrained standard Koopman matrix
`A : Matrix (Fin 2) (Fin 2) ℝ` can have an eigenvalue outside the unit circle and spectral radius
strictly greater than `1`, hence fail to be Schur stable. -/
theorem unconstrained_unstable_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ),
      aeval μ A.charpoly = 0 ∧ 1 < ‖μ‖ ∧
        1 < spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ∧ ¬ A.IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 2 else (1 / 2 : ℝ)
  have hmem : (2 : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) 2 - A.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp [A, Algebra.algebraMap_eq_smul_one]
    exact hdet
  have hroot : aeval (2 : ℂ) A.charpoly = 0 :=
    (mem_spectrum_complex_iff_isRoot_charpoly A 2).mp hmem
  have hnorm : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  have hρ : 1 < spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [spectralRadius_eq_of_unital]
    have hle :
        (‖(2 : ℂ)‖₊ : ENNReal) ≤ ⨆ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖z‖₊ : ENNReal) :=
      le_iSup₂_of_le (2 : ℂ) hmem le_rfl
    have h12 : (1 : ENNReal) < (‖(2 : ℂ)‖₊ : ENNReal) := by
      have : (1 : NNReal) < ‖(2 : ℂ)‖₊ := by
        rw [← NNReal.coe_lt_coe]; norm_num
      exact ENNReal.coe_lt_coe.mpr this
    exact h12.trans_le hle
  have hnot_schur : ¬ A.IsSchurStable := by
    intro hS
    have hspec := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hS (2 : ℂ) hmem
    linarith
  exact ⟨A, 2, hroot, hnorm, hρ, hnot_schur⟩

end Witnesses

end Papers.arxiv_2408_06607
