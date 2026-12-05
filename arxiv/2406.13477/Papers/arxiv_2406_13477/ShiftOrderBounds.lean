module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonas Schulze, Jens Saak,
"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences", arXiv:2406.13477 (v1), https://arxiv.org/abs/2406.13477.
Original paper copyright (c) 2024 Jonas Schulze, Jens Saak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ShiftedCayley

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Order of ADI Shifts and Spectral Radius Upper Bounds (`arXiv:2406.13477v1`, Appendix A)

Formalization of Appendix A (`\label{sec:app:shift order}`, lines 1684–1824) of Jonas Schulze and
Jens Saak, *"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences"* (`arXiv:2406.13477v1`):

1. **Symmetry-preserving Lyapunov ADI iteration operator & low-rank outer action**
   (lines 1694–1711): `lyapAdiIterOp`, low-rank congruence `lyapAdiIterOp_factored`, Hermitian
   preservation `IsHermitian.lyapAdiIterOp`, cumulative shifted Cayley product `cayleyProd`,
   and multi-step iteration map `lyapAdiIterProd`.
2. **Submultiplicative spectral radius upper bound `\hat{\rho}_k`**
   (`\label{eq:app:upper bound}`, lines 1711–1747): `cayleySpectralBound`, submultiplicativity
   `spectralRadius_cayleyProd_le`, spectral-radius and congruence convergence theorems, and the
   eigenvalue ratio formula `spectralRadius_shiftedCayley_formula`.
3. **Spectrum shifts, eigenvector null space, erratum disproof & repair, and non-sharpness of
   `\hat{\rho}_k`** (lines 1748–1767): unit-bound `cayleySpectralBound_le_one_of_mem_spectrum` for
   closed left half-plane spectrum shifts, counterexample
   `errata_appendix_eigenvector_nonreal_counterexample` to nonreal eigenvalue null-space membership
   together with its conjugate/real repair `appendix_eigenvector_annihilation_repaired`, and strict
   non-sharpness `complete_spectrum_annihilation_vs_bound_pos`.
4. **Endpoint permutation invariance & Penzl's heuristic objective**
   (`\label{eq:app:penzl}`, lines 1780–1815): permutation invariance `cayleySpectralBound_perm` at
   completion, Penzl's greedy objective `penzlObjective`, upper bound
   `penzlObjective_le_cayleySpectralBound` by `\hat{\rho}_{k-1}`, and strict inequality witness
   `penzlObjective_strict_lt_witness`.

## Main declarations

- `lyapAdiIterOp`, `lyapAdiIterOp_def`, `lyapAdiIterOp_apply`, `IsHermitian.lyapAdiIterOp`,
  `lyapAdiIterOp_factored`, `cayleyProd`, `cayleyProd_def`, `cayleyProd_zero`, `cayleyProd_succ`,
  `lyapAdiIterProd`, `lyapAdiIterProd_def`, `lyapAdiIterProd_zero`, `lyapAdiIterProd_succ`,
  `lyapAdiIterProd_factored`, `IsHermitian.lyapAdiIterProd`.
- `cayleySpectralBound`, `cayleySpectralBound_def`, `cayleySpectralBound_nonneg`,
  `cayleySpectralBound_zero`, `cayleySpectralBound_succ`, `spectralRadius_cayleyProd_le`,
  `tendsto_spectralRadius_cayleyProd_of_cayleySpectralBound_tendsto_zero`,
  `tendsto_lyapAdiIter_of_opNorm_le`, `tendsto_lyapAdiIter_of_diagonal`,
  `spectralRadius_shiftedCayley_formula`.
- `cayleySpectralBound_le_one_of_mem_spectrum`,
  `errata_appendix_eigenvector_nonreal_counterexample`,
  `appendix_eigenvector_annihilation_repaired`, `complete_spectrum_annihilation_vs_bound_pos`.
- `cayleySpectralBound_eq_of_bijOn`, `cayleySpectralBound_perm`, `penzlObjective`,
  `penzlObjective_def`, `penzlObjective_nonneg`, `penzlObjective_le_cayleySpectralBound`,
  `penzlObjective_strict_lt_witness`.

## Source correspondence

- `content.tex`, Appendix A (`\label{sec:app:shift order}`,
  lines 1684–1824):
  - Lines 1694–1711: `lyapAdiIterOp`, `IsHermitian.lyapAdiIterOp`, `lyapAdiIterOp_factored`,
    `cayleyProd`, `lyapAdiIterProd`.
  - Lines 1711–1747: `cayleySpectralBound`,
    `spectralRadius_cayleyProd_le`,
    `tendsto_spectralRadius_cayleyProd_of_cayleySpectralBound_tendsto_zero`,
    `tendsto_lyapAdiIter_of_opNorm_le`, `tendsto_lyapAdiIter_of_diagonal`,
    `spectralRadius_shiftedCayley_formula`.
  - Lines 1748–1767: `cayleySpectralBound_le_one_of_mem_spectrum`,
    `errata_appendix_eigenvector_nonreal_counterexample`,
    `appendix_eigenvector_annihilation_repaired`, `complete_spectrum_annihilation_vs_bound_pos`.
  - Lines 1780–1815 (`\label{eq:app:penzl}`, Footnote 8): `cayleySpectralBound_perm`,
    `penzlObjective`, `penzlObjective_le_cayleySpectralBound`, `penzlObjective_strict_lt_witness`.

## Formalization Notes

- Appendix A, line 1753: the text states that every eigenvector `v`
  of `A` for eigenvalue `λ` lies in the null space of `C(A, λ)`. Because
  `C(A, α) = (A + α I)⁻¹ (A - conj α I)`, one has `C(A, λ) v = ((λ - conj λ) / (λ + λ)) v`,
  which vanishes iff `λ ∈ ℝ`; for general `λ ∈ ℂ` (with `-conj λ ∉ Λ(A)`), `v` lies in the null
  space of `C(A, conj λ)`. Disproved on `Fin 1` by
  `errata_appendix_eigenvector_nonreal_counterexample` and repaired in
  `appendix_eigenvector_annihilation_repaired`.
-/

@[expose] public section

noncomputable section

open Filter Polynomial
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2406_13477

/-! ### 1. Symmetry-Preserving Lyapunov ADI Iteration Operator & Low-Rank Outer Action -/

section IterationOperator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Single-step symmetry-preserving Lyapunov ADI iteration map
`G_α(U) = C(A, α) * U * C(A, α)ᴴ` (Appendix A, line 1699). -/
def lyapAdiIterOp (A : Matrix n n ℂ) (α : ℂ) (U : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.shiftedCayley A α * U * (Matrix.shiftedCayley A α)ᴴ

/-- Definitional expansion of `lyapAdiIterOp`. -/
theorem lyapAdiIterOp_def (A : Matrix n n ℂ) (α : ℂ) (U : Matrix n n ℂ) :
    lyapAdiIterOp A α U = Matrix.shiftedCayley A α * U * (Matrix.shiftedCayley A α)ᴴ := rfl

/-- Application of `lyapAdiIterOp`. -/
@[simp, grind =]
theorem lyapAdiIterOp_apply (A : Matrix n n ℂ) (α : ℂ) (U : Matrix n n ℂ) :
    lyapAdiIterOp A α U = Matrix.shiftedCayley A α * U * (Matrix.shiftedCayley A α)ᴴ := rfl

/-- Symmetry preservation: `lyapAdiIterOp A α` maps Hermitian matrices to Hermitian matrices. -/
theorem IsHermitian.lyapAdiIterOp {A U : Matrix n n ℂ} (hU : U.IsHermitian)
    (α : ℂ) : (lyapAdiIterOp A α U).IsHermitian := by
  rw [lyapAdiIterOp_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hU.eq, Matrix.mul_assoc]

/-- Low-rank outer action (Appendix A, line 1710): on a symmetric low-rank factorization
`Z * Y * Zᴴ`, `lyapAdiIterOp A α` acts solely on the outer factor `Z`. -/
theorem lyapAdiIterOp_factored {z : Type*} [Fintype z] (A : Matrix n n ℂ) (α : ℂ)
    (Z : Matrix n z ℂ) (Y : Matrix z z ℂ) :
    lyapAdiIterOp A α (Z * Y * Zᴴ) =
      (Matrix.shiftedCayley A α * Z) * Y * (Matrix.shiftedCayley A α * Z)ᴴ := by
  rw [lyapAdiIterOp_def, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Cumulative shifted Cayley product `\prod_{i=0}^{k} C(A, \alpha_i)` over
`Finset.range (k + 1)` using unconditional pairwise commutativity of `Matrix.shiftedCayley`. -/
def cayleyProd (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) : Matrix n n ℂ :=
  (Finset.range (k + 1)).noncommProd (fun i ↦ Matrix.shiftedCayley A (α i))
    fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j)

/-- Definitional expansion of `cayleyProd`. -/
theorem cayleyProd_def (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) :
    cayleyProd A α k =
      (Finset.range (k + 1)).noncommProd (fun i ↦ Matrix.shiftedCayley A (α i))
        fun i _ j _ _ ↦ A.commute_shiftedCayley_self (α i) (α j) := rfl

/-- Base case `k = 0` for `cayleyProd`. -/
@[simp, grind =]
theorem cayleyProd_zero (A : Matrix n n ℂ) (α : ℕ → ℂ) :
    cayleyProd A α 0 = Matrix.shiftedCayley A (α 0) := by
  rw [cayleyProd_def, Finset.range_one]
  exact Finset.noncommProd_singleton _ _

/-- Step recurrence `cayleyProd A α (k + 1) = C(A, α (k + 1)) * cayleyProd A α k`. -/
theorem cayleyProd_succ (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) :
    cayleyProd A α (k + 1) = Matrix.shiftedCayley A (α (k + 1)) * cayleyProd A α k := by
  rw [cayleyProd_def, cayleyProd_def, Finset.range_add_one]
  exact Finset.noncommProd_insert_of_notMem (Finset.range (k + 1)) (k + 1)
    (fun i ↦ Matrix.shiftedCayley A (α i)) _ Finset.notMem_range_self

/-- Multi-step composition `G_k \circ \cdots \circ G_0` of the symmetry-preserving Lyapunov ADI
iteration map: `U ↦ cayleyProd A α k * U * (cayleyProd A α k)ᴴ`. -/
def lyapAdiIterProd (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) (U : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyProd A α k * U * (cayleyProd A α k)ᴴ

/-- Definitional expansion of `lyapAdiIterProd`. -/
theorem lyapAdiIterProd_def (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) (U : Matrix n n ℂ) :
    lyapAdiIterProd A α k U = cayleyProd A α k * U * (cayleyProd A α k)ᴴ := rfl

/-- Base case `k = 0` for `lyapAdiIterProd`. -/
@[simp, grind =]
theorem lyapAdiIterProd_zero (A : Matrix n n ℂ) (α : ℕ → ℂ) (U : Matrix n n ℂ) :
    lyapAdiIterProd A α 0 U = lyapAdiIterOp A (α 0) U := by
  rw [lyapAdiIterProd_def, cayleyProd_zero, lyapAdiIterOp_def]

/-- Step composition `lyapAdiIterProd A α (k + 1) U = lyapAdiIterOp A (α (k + 1))
(lyapAdiIterProd A α k U)`. -/
theorem lyapAdiIterProd_succ (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) (U : Matrix n n ℂ) :
    lyapAdiIterProd A α (k + 1) U = lyapAdiIterOp A (α (k + 1)) (lyapAdiIterProd A α k U) := by
  rw [lyapAdiIterProd_def, cayleyProd_succ, lyapAdiIterOp_def, lyapAdiIterProd_def,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Low-rank outer action for the multi-step ADI iteration map `lyapAdiIterProd`. -/
theorem lyapAdiIterProd_factored {z : Type*} [Fintype z] (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ)
    (Z : Matrix n z ℂ) (Y : Matrix z z ℂ) :
    lyapAdiIterProd A α k (Z * Y * Zᴴ) =
      (cayleyProd A α k * Z) * Y * (cayleyProd A α k * Z)ᴴ := by
  rw [lyapAdiIterProd_def, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Symmetry preservation across arbitrary multi-step ADI iterations. -/
theorem IsHermitian.lyapAdiIterProd {A U : Matrix n n ℂ} (hU : U.IsHermitian)
    (α : ℕ → ℂ) (k : ℕ) : (lyapAdiIterProd A α k U).IsHermitian := by
  induction k with
  | zero => rw [lyapAdiIterProd_zero]; exact IsHermitian.lyapAdiIterOp hU (α 0)
  | succ k ih => rw [lyapAdiIterProd_succ]; exact IsHermitian.lyapAdiIterOp ih (α (k + 1))

end IterationOperator

/-! ### 2. Submultiplicative Spectral Radius Upper Bound `\hat{\rho}_k` -/

section SpectralRadiusUpperBound

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Submultiplicative upper bound `\hat{\rho}_k = \prod_{i=0}^{k} \rho(C(A, \alpha_i))`
(`Appendix A`). -/
def cayleySpectralBound (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (k + 1), (spectralRadius ℂ (Matrix.shiftedCayley A (α i))).toReal

/-- Definitional expansion of `cayleySpectralBound`. -/
theorem cayleySpectralBound_def (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) :
    cayleySpectralBound A α k =
      ∏ i ∈ Finset.range (k + 1), (spectralRadius ℂ (Matrix.shiftedCayley A (α i))).toReal := rfl

/-- Nonnegativity of `cayleySpectralBound`. -/
theorem cayleySpectralBound_nonneg (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) :
    0 ≤ cayleySpectralBound A α k :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Base case `\hat{\rho}_0 = \rho(C(A, \alpha_0))` (Appendix A, line 1768). -/
@[simp, grind =]
theorem cayleySpectralBound_zero (A : Matrix n n ℂ) (α : ℕ → ℂ) :
    cayleySpectralBound A α 0 = (spectralRadius ℂ (Matrix.shiftedCayley A (α 0))).toReal := by
  rw [cayleySpectralBound_def, Finset.range_one, Finset.prod_singleton]

/-- Step recurrence `\hat{\rho}_{k+1} = \hat{\rho}_k \cdot \rho(C(A, \alpha_{k+1}))`. -/
theorem cayleySpectralBound_succ (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) :
    cayleySpectralBound A α (k + 1) =
      cayleySpectralBound A α k * (spectralRadius ℂ (Matrix.shiftedCayley A (α (k + 1)))).toReal :=
  Finset.prod_range_succ _ (k + 1)

/-- **Submultiplicative spectral radius upper bound** (`\label{eq:app:upper bound}`,
lines 1723–1735): `(spectralRadius ℂ (cayleyProd A α k)).toReal ≤ cayleySpectralBound A α k`. -/
theorem spectralRadius_cayleyProd_le (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) :
    (spectralRadius ℂ (cayleyProd A α k)).toReal ≤ cayleySpectralBound A α k := by
  open scoped Matrix.Norms.L2Operator in
  have hne : ∀ i ∈ Finset.range (k + 1),
      spectralRadius ℂ (Matrix.shiftedCayley A (α i)) ≠ ⊤ := fun i _ ↦
    ne_top_of_le_ne_top ENNReal.coe_ne_top
      (spectralRadius_le_nnNorm (Matrix.shiftedCayley A (α i)))
  have hle := Matrix.spectralRadius_range_noncommProd_shiftedCayley_le k A α
  rw [cayleySpectralBound_def, ← ENNReal.toReal_prod]
  exact ENNReal.toReal_mono (ENNReal.prod_ne_top hne) hle

/-- If `\hat{\rho}_k \to 0` as `k \to \infty`, then the spectral radius of the cumulative shifted
Cayley product `cayleyProd A α k` tends to `0` (Appendix A, lines 1712–1735). -/
theorem tendsto_spectralRadius_cayleyProd_of_cayleySpectralBound_tendsto_zero
    (A : Matrix n n ℂ) (α : ℕ → ℂ)
    (hbd : Tendsto (cayleySpectralBound A α) atTop (nhds 0)) :
    Tendsto (fun k ↦ (spectralRadius ℂ (cayleyProd A α k)).toReal) atTop (nhds 0) ∧
      Tendsto (fun k ↦ spectralRadius ℂ (cayleyProd A α k)) atTop (nhds 0) := by
  open scoped Matrix.Norms.L2Operator in
  have hreal : Tendsto (fun k ↦ (spectralRadius ℂ (cayleyProd A α k)).toReal) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
      (fun _ ↦ ENNReal.toReal_nonneg) (spectralRadius_cayleyProd_le A α)
  refine ⟨hreal, ?_⟩
  have hne : ∀ k : ℕ, spectralRadius ℂ (cayleyProd A α k) ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (cayleyProd A α k))
  have hofReal : Tendsto (fun k ↦ ENNReal.ofReal (spectralRadius ℂ (cayleyProd A α k)).toReal)
      atTop (nhds (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  rw [ENNReal.ofReal_zero] at hofReal
  exact hofReal.congr fun k ↦ ENNReal.ofReal_toReal (hne k)

/-- Under uniform `ℓ₂`-operator contraction `‖toEuclideanCLM (C(A, α_i))‖ ≤ r < 1`, both
`\hat{\rho}_k \to 0` and the multi-step ADI congruence `cayleyProd A α k * U * (cayleyProd A α k)ᴴ`
converge to `0`. -/
theorem tendsto_lyapAdiIter_of_opNorm_le (A U : Matrix n n ℂ) (α : ℕ → ℂ) {r : ℝ} (hr : r < 1)
    (hbd : ∀ i : ℕ, ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Matrix.shiftedCayley A (α i))‖ ≤ r) :
    Tendsto (cayleySpectralBound A α) atTop (nhds 0) ∧
      Tendsto (fun k ↦ cayleyProd A α k * U * (cayleyProd A α k)ᴴ) atTop (nhds 0) := by
  open scoped Matrix.Norms.L2Operator in
  have hr_nn : 0 ≤ r := (norm_nonneg _).trans (hbd 0)
  have hrho_le : ∀ i : ℕ, (spectralRadius ℂ (Matrix.shiftedCayley A (α i))).toReal ≤ r := by
    intro i
    have hspec : spectralRadius ℂ (Matrix.shiftedCayley A (α i)) ≤ ENNReal.ofReal r := by
      calc
        spectralRadius ℂ (Matrix.shiftedCayley A (α i))
            ≤ ‖Matrix.shiftedCayley A (α i)‖₊ := spectralRadius_le_nnNorm _
        _ ≤ ENNReal.ofReal r := by
          rw [ENNReal.ofReal_eq_coe_nnreal hr_nn]
          exact_mod_cast hbd i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hspec).trans_eq (ENNReal.toReal_ofReal hr_nn)
  have hbound_le : ∀ k : ℕ, cayleySpectralBound A α k ≤ r ^ (k + 1) := by
    intro k
    rw [cayleySpectralBound_def]
    calc
      ∏ i ∈ Finset.range (k + 1), (spectralRadius ℂ (Matrix.shiftedCayley A (α i))).toReal
          ≤ ∏ _i ∈ Finset.range (k + 1), r := by
        gcongr with i _
        exact hrho_le i
      _ = r ^ (k + 1) := by simp
  have hr_tend : Tendsto (fun k : ℕ ↦ r ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_tend
    (cayleySpectralBound_nonneg A α) hbound_le, ?_⟩
  exact Matrix.tendsto_noncommProd_shiftedCayley_mul_conjTranspose_of_opNorm_le A U α hr hbd

/-- For a diagonalizable matrix `V⁻¹ * A * V = diagonal d` with `-α i ∉ spectrum ℂ A`,
`\hat{\rho}_k \to 0` implies `cayleyProd A α k * U * (cayleyProd A α k)ᴴ \to 0`. -/
theorem tendsto_lyapAdiIter_of_diagonal (A U V : Matrix n n ℂ) (d : n → ℂ) (α : ℕ → ℂ)
    (hV : IsUnit V) (hdiag : V⁻¹ * A * V = Matrix.diagonal d)
    (hinv : ∀ i : ℕ, -α i ∉ spectrum ℂ A)
    (hbd : Tendsto (cayleySpectralBound A α) atTop (nhds 0)) :
    Tendsto (fun k ↦ cayleyProd A α k * U * (cayleyProd A α k)ᴴ) atTop (nhds 0) := by
  have hVdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hA_eq : A = V * Matrix.diagonal d * V⁻¹ := by
    calc
      A = (V * V⁻¹) * A * (V * V⁻¹) := by
        rw [Matrix.mul_nonsing_inv V hVdet, Matrix.one_mul, Matrix.mul_one]
      _ = V * (V⁻¹ * A * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d * V⁻¹ := by rw [hdiag]
  have hd_spec (r : n) : d r ∈ spectrum ℂ A := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    have hchar : A.charpoly = (Matrix.diagonal d).charpoly := by
      rw [hA_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hVdet,
        Matrix.one_mul]
    rw [hchar, Matrix.charpoly_diagonal d, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have hd_ne (i : ℕ) (r : n) : d r + α i ≠ 0 := fun h0 ↦
    hinv i (eq_neg_of_add_eq_zero_left h0 ▸ hd_spec r)
  have hconj_step (i : ℕ) :
      Matrix.shiftedCayley A (α i) =
        V * Matrix.diagonal (fun r ↦ (d r - star (α i)) / (d r + α i)) * V⁻¹ := by
    have hadd : A + α i • 1 = V * (Matrix.diagonal d + α i • 1) * V⁻¹ := by
      rw [hA_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv V hVdet]
    have hsub : A - star (α i) • 1 = V * (Matrix.diagonal d - star (α i) • 1) * V⁻¹ := by
      rw [hA_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_nonsing_inv V hVdet]
    have hinv_mat :
        (V * (Matrix.diagonal d + α i • 1) * V⁻¹)⁻¹ =
          V * (Matrix.diagonal d + α i • 1)⁻¹ * V⁻¹ := by
      have h1 : IsUnit (Matrix.diagonal d + α i • 1) :=
        (Matrix.isUnit_add_smul_one_iff _ _).mpr fun hmem ↦ by
          rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal d,
            IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hmem
          obtain ⟨r, _, hr⟩ := hmem
          simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hr
          exact hd_ne i r (add_eq_zero_iff_eq_neg.mpr hr.symm)
      have h1det : IsUnit (Matrix.diagonal d + α i • 1).det :=
        (Matrix.diagonal d + α i • 1).isUnit_iff_isUnit_det.mp h1
      refine Matrix.inv_eq_right_inv ?_
      calc
        (V * (Matrix.diagonal d + α i • 1) * V⁻¹) * (V * (Matrix.diagonal d + α i • 1)⁻¹ * V⁻¹)
            = V * (Matrix.diagonal d + α i • 1) * (V⁻¹ * V) *
                (Matrix.diagonal d + α i • 1)⁻¹ * V⁻¹ := by simp only [Matrix.mul_assoc]
        _ = V * ((Matrix.diagonal d + α i • 1) * (Matrix.diagonal d + α i • 1)⁻¹) * V⁻¹ := by
          rw [Matrix.nonsing_inv_mul V hVdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ h1det, Matrix.mul_one, Matrix.mul_nonsing_inv V hVdet]
    rw [Matrix.shiftedCayley_def, hadd, hinv_mat, hsub, ← Matrix.shiftedCayley_diagonal d (α i)
      (hd_ne i), Matrix.shiftedCayley_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹ V, Matrix.nonsing_inv_mul V hVdet, Matrix.one_mul]
  have hprod_eq (k : ℕ) :
      cayleyProd A α k =
        V * Matrix.diagonal (fun r ↦ ∏ i ∈ Finset.range (k + 1),
          (d r - star (α i)) / (d r + α i)) * V⁻¹ := by
    induction k with
    | zero =>
      rw [cayleyProd_zero, hconj_step 0]
      simp [Finset.range_one]
    | succ k ih =>
      rw [cayleyProd_succ, hconj_step (k + 1), ih]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V⁻¹ V, Matrix.nonsing_inv_mul V hVdet, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      simp only [← Matrix.mul_assoc]
      refine congrArg (fun M ↦ V * M * V⁻¹) ?_
      congr 1 with r
      rw [mul_comm]
      exact (Finset.prod_range_succ _ (k + 1)).symm
  have hdiag_tendsto :
      Tendsto (fun k ↦ Matrix.diagonal (fun r ↦ ∏ i ∈ Finset.range (k + 1),
        (d r - star (α i)) / (d r + α i))) atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [norm_prod, cayleySpectralBound_def]
      gcongr with i _
      have : Nonempty n := ⟨r⟩
      rw [Matrix.toReal_spectralRadius_shiftedCayley (hinv i), norm_div]
      refine le_csSup ?_ ⟨d r, hd_spec r, rfl⟩
      obtain ⟨μ₀, -, -, hmax⟩ := Matrix.exists_mem_spectrum_eq_spectralRadius_shiftedCayley (hinv i)
      exact ⟨‖μ₀ - star (α i)‖ / ‖μ₀ + α i‖, by rintro _ ⟨μ, hμ, rfl⟩; exact hmax μ hμ⟩
    · simp [Matrix.diagonal_apply_ne _ hrs]
  have hC_tendsto : Tendsto (cayleyProd A α) atTop (nhds 0) := by
    have hmul : Tendsto (fun k ↦ V * Matrix.diagonal (fun r ↦ ∏ i ∈ Finset.range (k + 1),
        (d r - star (α i)) / (d r + α i)) * V⁻¹) atTop (nhds (V * 0 * V⁻¹)) :=
      ((tendsto_const_nhds.mul hdiag_tendsto).mul tendsto_const_nhds)
    rw [Matrix.mul_zero, Matrix.zero_mul] at hmul
    exact hmul.congr fun k ↦ (hprod_eq k).symm
  exact Matrix.tendsto_noncommProd_shiftedCayley_mul_conjTranspose_atTop_nhds_zero A U α hC_tendsto

/-- Exact spectral radius formula for shifted Cayley transforms (Appendix A, line 1740; citing
Kürschner 2016, Proposition 2.16). -/
theorem spectralRadius_shiftedCayley_formula [Nonempty n] (A : Matrix n n ℂ) (α : ℂ)
    (hα : -α ∉ spectrum ℂ A) :
    (spectralRadius ℂ (Matrix.shiftedCayley A α)).toReal =
      sSup ((fun μ : ℂ ↦ ‖μ - star α‖ / ‖μ + α‖) '' spectrum ℂ A) :=
  Matrix.toReal_spectralRadius_shiftedCayley hα

end SpectralRadiusUpperBound

/-! ### 3. Spectrum Shifts, Eigenvector Null Space, Erratum 2 & Non-Sharpness -/

section SpectrumShiftsAndNonSharpness

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Spectrum-shift unit upper bound** (Appendix A, line 1750): when `A` has spectrum in the
closed left half-plane (`∀ μ ∈ spectrum ℂ A, μ.re ≤ 0`) and shifts `α_0, ..., α_k` are chosen
from `spectrum ℂ A` with `-α_i ∉ spectrum ℂ A`, each `ρ(C(A, α_i)) ≤ 1` and `\hat{\rho}_k ≤ 1`. -/
theorem cayleySpectralBound_le_one_of_mem_spectrum (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ)
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re ≤ 0)
    (hα_mem : ∀ i ≤ k, α i ∈ spectrum ℂ A)
    (hα_inv : ∀ i ≤ k, -α i ∉ spectrum ℂ A) :
    (∀ i ≤ k, (spectralRadius ℂ (Matrix.shiftedCayley A (α i))).toReal ≤ 1) ∧
      cayleySpectralBound A α k ≤ 1 := by
  have hstep : ∀ i ≤ k, (spectralRadius ℂ (Matrix.shiftedCayley A (α i))).toReal ≤ 1 := by
    intro i hi
    have hle := Matrix.spectralRadius_shiftedCayley_le_one hA
      (hA (α i) (hα_mem i hi)) (hα_inv i hi)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  refine ⟨hstep, ?_⟩
  rw [cayleySpectralBound_def]
  calc
    ∏ i ∈ Finset.range (k + 1), (spectralRadius ℂ (Matrix.shiftedCayley A (α i))).toReal
        ≤ ∏ _i ∈ Finset.range (k + 1), (1 : ℝ) := by
      gcongr with i hi
      exact hstep i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = 1 := by simp

/-- **Erratum 2 counterexample** (Appendix A, line 1753): for `A = diagonal ![I]` on `Fin 1`,
`λ = I`, and eigenvector `v = fun _ ↦ 1`, `-λ ∉ spectrum ℂ A` and `A *ᵥ v = λ • v`, yet
`C(A, λ) *ᵥ v = v ≠ 0`. -/
theorem errata_appendix_eigenvector_nonreal_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ Complex.I);
    let lam : ℂ := Complex.I;
    let v : Fin 1 → ℂ := fun _ ↦ 1;
    v ≠ 0 ∧ A *ᵥ v = lam • v ∧ -lam ∉ spectrum ℂ A ∧
      Matrix.shiftedCayley A lam *ᵥ v = v ∧ Matrix.shiftedCayley A lam *ᵥ v ≠ 0 := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ ↦ Complex.I)
  set lam : ℂ := Complex.I
  set v : Fin 1 → ℂ := fun _ ↦ 1
  have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
  have heig : A *ᵥ v = lam • v := by
    ext i
    fin_cases i
    simp [A, lam, v, Matrix.mulVec, dotProduct]
  have hspec : spectrum ℂ A = {Complex.I} := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal _,
      IsRoot.def, eval_prod, Finset.univ_unique]
    simp [sub_eq_zero]
  have hnot : -lam ∉ spectrum ℂ A := by
    rw [hspec, Set.mem_singleton_iff]
    intro h0
    have him := congrArg Complex.im h0
    simp [lam] at him
    linarith
  have hdiag_ne : ∀ i : Fin 1, (fun _ : Fin 1 ↦ Complex.I) i + lam ≠ 0 := fun i h0 ↦ by
    have him := congrArg Complex.im h0
    simp [lam] at him
  have hC : Matrix.shiftedCayley A lam = 1 := by
    rw [Matrix.shiftedCayley_diagonal _ lam hdiag_ne]
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, RCLike.star_def, Complex.conj_I,
      sub_neg_eq_add, lam]
    exact div_self (by norm_num [Complex.I_ne_zero])
  have hCv : Matrix.shiftedCayley A lam *ᵥ v = v := by rw [hC, Matrix.one_mulVec]
  exact ⟨hv0, heig, hnot, hCv, by rw [hCv]; exact hv0⟩

/-- **Repaired eigenvector annihilation** (Appendix A, line 1753): every eigenvector `v` of `A` for
eigenvalue `λ` lies in the null space of `C(A, conj λ)` (when `-conj λ ∉ spectrum ℂ A`), and in
particular in the null space of `C(A, λ)` when `λ.im = 0` and `-λ ∉ spectrum ℂ A`. -/
theorem appendix_eigenvector_annihilation_repaired (A : Matrix n n ℂ) (lam : ℂ) (v : n → ℂ)
    (hv : A *ᵥ v = lam • v) :
    (-star lam ∉ spectrum ℂ A → Matrix.shiftedCayley A (star lam) *ᵥ v = 0) ∧
      (lam.im = 0 → -lam ∉ spectrum ℂ A → Matrix.shiftedCayley A lam *ᵥ v = 0) :=
  ⟨fun hinv ↦ Matrix.shiftedCayley_star_mulVec_eq_zero
      ((Matrix.isUnit_add_smul_one_iff A (star lam)).mpr hinv) hv,
   fun him hinv ↦ Matrix.shiftedCayley_self_mulVec_eq_zero
      ((Matrix.isUnit_add_smul_one_iff A lam).mpr hinv) him hv⟩

/-- **Complete-spectrum annihilation vs strict positivity of `\hat{\rho}_k`**
(Appendix A, lines 1754–1767): for a real Hurwitz matrix `A : Matrix n n ℝ` having at least two
distinct complex eigenvalues, if `{α_0, ..., α_k}` covers `spectrum ℂ (A.map Complex.ofReal)` with
`(α_i).re ≤ 0`, then `spectralRadius ℂ (cayleyProd (A.map Complex.ofReal) α k) = 0` while every
individual factor has `(spectralRadius ℂ (C(A, α_i))).toReal > 0` and `0 < \hat{\rho}_k`. -/
theorem complete_spectrum_annihilation_vs_bound_pos [Nonempty n] (A : Matrix n n ℝ)
    (α : ℕ → ℂ) (k : ℕ)
    (hA : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re < 0)
    (hα_re : ∀ i ≤ k, (α i).re ≤ 0)
    (hcov : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), ∃ i ≤ k, α i = μ)
    (hdistinct : ∃ μ₁ ∈ spectrum ℂ (A.map Complex.ofReal),
      ∃ μ₂ ∈ spectrum ℂ (A.map Complex.ofReal), μ₁ ≠ μ₂) :
    spectralRadius ℂ (cayleyProd (A.map Complex.ofReal) α k) = 0 ∧
      (∀ i ≤ k, 0 < (spectralRadius ℂ
        (Matrix.shiftedCayley (A.map Complex.ofReal) (α i))).toReal) ∧
      0 < cayleySpectralBound (A.map Complex.ofReal) α k ∧
      (spectralRadius ℂ (cayleyProd (A.map Complex.ofReal) α k)).toReal <
        cayleySpectralBound (A.map Complex.ofReal) α k := by
  let B : Matrix n n ℂ := A.map Complex.ofReal
  have hinv : ∀ i ∈ Finset.range (k + 1), -α i ∉ spectrum ℂ B := fun i hi ↦
    Matrix.notMem_spectrum_neg_of_re_lt_zero hA
      (hα_re i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hcov' : ∀ μ ∈ spectrum ℂ B, ∃ i ∈ Finset.range (k + 1), α i = μ := by
    intro μ hμ
    obtain ⟨i, hik, rfl⟩ := hcov μ hμ
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hik), rfl⟩
  have hzero : spectralRadius ℂ (cayleyProd B α k) = 0 :=
    Matrix.spectralRadius_noncommProd_shiftedCayley_map_ofReal_eq_zero
      (Finset.range (k + 1)) A α hinv hcov'
  have hpos_each : ∀ i ≤ k, 0 < (spectralRadius ℂ (Matrix.shiftedCayley B (α i))).toReal := by
    intro i hik
    have hi_inv : -α i ∉ spectrum ℂ B :=
      Matrix.notMem_spectrum_neg_of_re_lt_zero hA (hα_re i hik)
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hne⟩ := hdistinct
    have hex : ∃ μ ∈ spectrum ℂ B, μ ≠ star (α i) := by
      by_cases h1 : μ₁ = star (α i)
      · exact ⟨μ₂, hμ₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨μ₁, hμ₁, h1⟩
    obtain ⟨μ, hμ_mem, hμ_ne⟩ := hex
    have hnum_pos : 0 < ‖μ - star (α i)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ_ne)
    have hden_pos : 0 < ‖μ + α i‖ :=
      norm_pos_iff.mpr fun h0 ↦ hi_inv (eq_neg_of_add_eq_zero_left h0 ▸ hμ_mem)
    rw [Matrix.toReal_spectralRadius_shiftedCayley hi_inv]
    refine lt_of_lt_of_le (div_pos hnum_pos hden_pos) (le_csSup ?_ ⟨μ, hμ_mem, rfl⟩)
    obtain ⟨μ₀, -, -, hmax⟩ := Matrix.exists_mem_spectrum_eq_spectralRadius_shiftedCayley hi_inv
    exact ⟨‖μ₀ - star (α i)‖ / ‖μ₀ + α i‖, by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz⟩
  have hpos_prod : 0 < cayleySpectralBound B α k :=
    Finset.prod_pos fun i hi ↦ hpos_each i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  refine ⟨hzero, hpos_each, hpos_prod, ?_⟩
  rw [hzero, ENNReal.toReal_zero]
  exact hpos_prod

end SpectrumShiftsAndNonSharpness

/-! ### 4. Endpoint Permutation Invariance & Penzl's Heuristic Objective -/

section PermutationAndPenzl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Completion permutation invariance** (Appendix A, line 1813): any bijection `π` on
`Finset.range (k + 1)` leaves `\hat{\rho}_k` invariant. -/
theorem cayleySpectralBound_eq_of_bijOn (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ) (π : ℕ → ℕ)
    (hπ : Set.BijOn π (Finset.range (k + 1)) (Finset.range (k + 1))) :
    cayleySpectralBound A (fun i ↦ α (π i)) k = cayleySpectralBound A α k :=
  Finset.prod_bij (fun i _ ↦ π i) (fun _ hi ↦ hπ.mapsTo hi)
    (fun _ hi₁ _ hi₂ h ↦ hπ.injOn hi₁ hi₂ h)
    (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := hπ.surjOn hb; exact ⟨a, ha, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Endpoint permutation invariance** (Appendix A, line 1813): permuting the first `k + 1`
shifts by any `σ : Equiv.Perm (Fin (k + 1))` leaves `\hat{\rho}_k` unchanged. -/
theorem cayleySpectralBound_perm (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ)
    (σ : Equiv.Perm (Fin (k + 1))) :
    cayleySpectralBound A
        (fun i ↦ if h : i < k + 1 then α (σ ⟨i, h⟩) else α i) k =
      cayleySpectralBound A α k := by
  let π : ℕ → ℕ := fun i ↦ if h : i < k + 1 then (σ ⟨i, h⟩).val else i
  have hπ : Set.BijOn π (Finset.range (k + 1)) (Finset.range (k + 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hlt : i < k + 1 := Finset.mem_range.mp hi
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only [π]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact (σ ⟨i, hlt⟩).isLt
    · intro i₁ hi₁ i₂ hi₂ heq
      have hlt₁ : i₁ < k + 1 := Finset.mem_range.mp hi₁
      have hlt₂ : i₂ < k + 1 := Finset.mem_range.mp hi₂
      dsimp only [π] at heq
      rw [dite_eq_left_of_eq_true (eq_true hlt₁),
        dite_eq_left_of_eq_true (eq_true hlt₂)] at heq
      have hfin : σ ⟨i₁, hlt₁⟩ = σ ⟨i₂, hlt₂⟩ := Fin.ext heq
      exact congrArg Fin.val (σ.injective hfin)
    · intro b hb
      have hlt : b < k + 1 := Finset.mem_range.mp hb
      let a : Fin (k + 1) := σ.symm ⟨b, hlt⟩
      refine ⟨a.val, Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt), ?_⟩
      dsimp only [π]
      rw [dite_eq_left_of_eq_true (eq_true a.isLt)]
      change (σ a).val = b
      simp [a]
  have hcongr : cayleySpectralBound A (fun i ↦ if h : i < k + 1 then α (σ ⟨i, h⟩) else α i) k =
      cayleySpectralBound A (fun i ↦ α (π i)) k := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hlt : i < k + 1 := Finset.mem_range.mp hi
    dsimp only [π]
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
  rw [hcongr]
  exact cayleySpectralBound_eq_of_bijOn A α k π hπ

/-- Penzl's greedy shift-selection objective
`\prod_{i=0}^{k-1} |\alpha_k - \alpha_i| / |\alpha_k + \alpha_i|`
(Appendix A, line 1781). -/
def penzlObjective (α : ℕ → ℂ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ‖α k - α i‖ / ‖α k + α i‖

/-- Definitional expansion of `penzlObjective`. -/
theorem penzlObjective_def (α : ℕ → ℂ) (k : ℕ) :
    penzlObjective α k = ∏ i ∈ Finset.range k, ‖α k - α i‖ / ‖α k + α i‖ := rfl

/-- Nonnegativity of `penzlObjective`. -/
theorem penzlObjective_nonneg (α : ℕ → ℂ) (k : ℕ) : 0 ≤ penzlObjective α k :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

/-- **Penzl objective upper bound by `\hat{\rho}_{k-1}`** (Appendix A, Footnote 8, lines 1793–1797):
when `1 ≤ k`, `α_k ∈ spectrum ℂ A`, and for all `i < k`, `α_i` is real (`(α_i).im = 0`) with
`-α_i ∉ spectrum ℂ A`, each factor in `penzlObjective α k` is bounded above by `ρ(C(A, α_i))`, so
`penzlObjective α k ≤ cayleySpectralBound A α (k - 1)`. -/
theorem penzlObjective_le_cayleySpectralBound (A : Matrix n n ℂ) (α : ℕ → ℂ) (k : ℕ)
    (hk : 1 ≤ k)
    (hαk : α k ∈ spectrum ℂ A)
    (him : ∀ i < k, (α i).im = 0)
    (hinv : ∀ i < k, -α i ∉ spectrum ℂ A) :
    penzlObjective α k ≤ cayleySpectralBound A α (k - 1) := by
  have hnonempty : Nonempty n := by
    by_contra hempty
    have : IsEmpty n := not_nonempty_iff.mp hempty
    rw [spectrum.of_subsingleton] at hαk
    exact hαk
  rw [penzlObjective_def, cayleySpectralBound_def, Nat.sub_add_cancel hk]
  gcongr with i hi
  have hik : i < k := Finset.mem_range.mp hi
  have hstar : star (α i) = α i := Complex.ext rfl (by simp [him i hik])
  rw [Matrix.toReal_spectralRadius_shiftedCayley (hinv i hik)]
  refine le_csSup ?_ ⟨α k, hαk, by simp [hstar]⟩
  obtain ⟨μ₀, -, -, hmax⟩ := Matrix.exists_mem_spectrum_eq_spectralRadius_shiftedCayley (hinv i hik)
  exact ⟨‖μ₀ - star (α i)‖ / ‖μ₀ + α i‖, by rintro _ ⟨μ, hμ, rfl⟩; exact hmax μ hμ⟩

/-- **Concrete strict inequality witness** for Footnote 8: for `A = diagonal ![-1, -4]` on `Fin 2`,
`α 0 = -1`, and `α 1 = -2`, `penzlObjective α 1 = 1 / 3 < 3 / 5 = cayleySpectralBound A α 0`. -/
theorem penzlObjective_strict_lt_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, -4];
    let α : ℕ → ℂ := fun i ↦ if i = 0 then -1 else -2;
    penzlObjective α 1 = 1 / 3 ∧
      cayleySpectralBound A α 0 = 3 / 5 ∧
      penzlObjective α 1 < cayleySpectralBound A α 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, -4]
  set α : ℕ → ℂ := fun i ↦ if i = 0 then -1 else -2
  have hpenzl : penzlObjective α 1 = 1 / 3 := by
    rw [penzlObjective_def, Finset.range_one, Finset.prod_singleton]
    have h1 : α 1 = -2 := by simp [α]
    have h0 : α 0 = -1 := by simp [α]
    rw [h1, h0]
    norm_num
  have hspec : spectrum ℂ A = {(-1 : ℂ), -4} := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal _,
      IsRoot.def, eval_prod, Fin.prod_univ_two]
    simp [add_eq_zero_iff_eq_neg]
  have hnot : -α 0 ∉ spectrum ℂ A := by
    have h0 : α 0 = -1 := by simp [α]
    rw [h0, hspec]
    simp only [neg_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
  have hbound : cayleySpectralBound A α 0 = 3 / 5 := by
    rw [cayleySpectralBound_zero, Matrix.toReal_spectralRadius_shiftedCayley hnot]
    have h0 : α 0 = -1 := by simp [α]
    rw [h0]
    have himg : ((fun μ : ℂ ↦ ‖μ - star (-1 : ℂ)‖ / ‖μ + (-1 : ℂ)‖) '' spectrum ℂ A) =
        {0, (3 / 5 : ℝ)} := by
      rw [hspec]
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, star_neg, star_one,
        sub_neg_eq_add]
      constructor
      · rintro ⟨μ, rfl | rfl, rfl⟩
        · left; norm_num
        · right; norm_num
      · rintro (rfl | rfl)
        · exact ⟨-1, Or.inl rfl, by norm_num⟩
        · exact ⟨-4, Or.inr rfl, by norm_num⟩
    rw [himg, csSup_pair]
    norm_num
  refine ⟨hpenzl, hbound, ?_⟩
  rw [hpenzl, hbound]
  norm_num

end PermutationAndPenzl

end Papers.arxiv_2406_13477
