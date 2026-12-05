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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_07909.OneDimensional

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Multidimensional Generalization and Complexity Analysis

This module formalizes Sections II.D (`sec:generalization`, Eqs. (19)–(20)) and III (Complexity,
`main.tex:302–310`) of `arXiv:2410.07909` (Over, Bengoechea, Brearley, Laizet, Rung):

1. `d`-dimensional periodic grids `(ZMod N_x)^d` (`N = N_x ^ d`), unitary coordinate shift
   operators `S_j`, and the `d`-dimensional spatially varying advection-diffusion time-marching
   operator `A_d`.
2. Exact matrix decomposition `A_d / (1 - 2 d r_h) = Ahat_d + ∑_j (2 r_h / (1 - 2 d r_h)) S_j`
   for arbitrary dimension `d ≥ 1` and spatially varying velocity fields.
3. Exact LCU normalization cancellation `∑_{j=0}^d κ_j = (1 - 2 d r_h)⁻¹` for all `d`, ancilla
   qubit count `n = ⌈log₂(d + 1)⌉ + 1`, existence of the unitary `V` (Eq. (19)), direct (`α = 1`)
   block-encoding theorem for the `d`-dimensional circuit (Eq. (20)), constant-velocity error bound
   at `θ = π / 2`, and `d`-dimensional Fourier–von Neumann stability (`r_h ≤ 1 / (2 d)`).
4. Complexity analysis (Section III): exact Hamiltonian row/column sparsity `s ≤ 1 + 2 d`
   (attaining `1 + 2 d` for `N_x ≥ 3`), max-entry norm `‖H‖_max = 1`, qubit count, `N^{2/d}`
   scaling, two-qubit gate scaling `O(T N^{2/d} d / ε)`, and classical-to-quantum exponent
   reduction factor `2 / (2 + d)`.

## Main definitions

* `Papers.arxiv_2410_07909.PeriodicGrid`: `d`-dimensional periodic grid `Fin d → ZMod N_x`.
* `Papers.arxiv_2410_07909.shiftOpDim`: unitary shift operator `S_j` along axis `j`.
* `Papers.arxiv_2410_07909.advectionDiffusionOpMD`,
  `Papers.arxiv_2410_07909.advectionLikeOpMD`: `d`-dimensional spatially varying operators.
* `Papers.arxiv_2410_07909.lcuAncillaCount`, `Papers.arxiv_2410_07909.lcuKappaMD`,
  `Papers.arxiv_2410_07909.lcuCircuitMD`: `d`-dimensional LCU ancilla count, weights, and
  unitary circuit.

## Main results

* `Papers.arxiv_2410_07909.advectionDiffusionOpMD_decomp`: exact `d`-dimensional matrix
  decomposition for spatially varying velocity fields.
* `Papers.arxiv_2410_07909.sum_lcuKappaMD`: exact cancellation `∑ κ_i = (1 - 2 d r_h)⁻¹`.
* `Papers.arxiv_2410_07909.lcuCircuitMD_isBlockEncoding`: direct (`α = 1`) unitary block
  encoding in `d` spatial dimensions (Eq. (20)).
* `Papers.arxiv_2410_07909.advectionHamiltonian_MD_row_sparsity_le` and
  `Papers.arxiv_2410_07909.advectionHamiltonian_MD_maxNorm_eq_one`: exact sparsity `1 + 2 d`
  and max-entry norm `1` (Section III).
* `Papers.arxiv_2410_07909.quantum_vs_classical_exponent_ratio`: exponent reduction factor
  `2 / (2 + d)` (Section III).
-/

public section

namespace Papers.arxiv_2410_07909

open Matrix Cslib.Quantum
open scoped Matrix Kronecker

section MultiDimOperators

/-- A `d`-dimensional uniform periodic grid with `N_x` points per spatial dimension
(`N = N_x ^ d` total points). -/
abbrev PeriodicGrid (d N_x : ℕ) : Type :=
  Fin d → ZMod N_x

/-- Cardinality of the `d`-dimensional periodic grid is `N_x ^ d`. -/
theorem card_periodicGrid (d N_x : ℕ) [NeZero N_x] :
    Fintype.card (PeriodicGrid d N_x) = N_x ^ d := by
  simp [PeriodicGrid]

/-- Unitary shift operator `S_j` along spatial axis `j : Fin d`:
`(S_j φ)(m) = φ(m + e_j)` (Section II.D, `main.tex:280`). -/
def shiftOpDim (d N_x : ℕ) (j : Fin d) :
    Matrix (PeriodicGrid d N_x) (PeriodicGrid d N_x) ℂ :=
  Matrix.of fun p q => if Function.update p j (p j + 1) = q then 1 else 0

@[simp]
theorem shiftOpDim_apply (d N_x : ℕ) (j : Fin d)
    (p q : PeriodicGrid d N_x) :
    shiftOpDim d N_x j p q = if Function.update p j (p j + 1) = q then 1 else 0 := by
  rfl

/-- Coordinate update by `+1` and `-1` are mutually inverse permutations of `PeriodicGrid d N_x`. -/
private def shiftPermDim (d N_x : ℕ) (j : Fin d) :
    Equiv.Perm (PeriodicGrid d N_x) where
  toFun p := Function.update p j (p j - 1)
  invFun p := Function.update p j (p j + 1)
  left_inv p := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  right_inv p := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]

/-- `shiftOpDim d N_x j` is a permutation matrix and hence unitary. -/
theorem shiftOpDim_mem_unitaryGroup (d N_x : ℕ) [NeZero N_x] (j : Fin d) :
    shiftOpDim d N_x j ∈ Matrix.unitaryGroup (PeriodicGrid d N_x) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    shiftOpDim_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (shiftPermDim d N_x j p)]
  · have h1 : Function.update (shiftPermDim d N_x j p) j (shiftPermDim d N_x j p j + 1) = p :=
      (shiftPermDim d N_x j).left_inv p
    simp [h1]
  · intro k _ hk
    have hne : ¬ Function.update k j (k j + 1) = p := by
      intro h
      apply hk
      rw [← h]
      exact ((shiftPermDim d N_x j).right_inv k).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `shiftOpDim d N_x j` on a grid field `φ`: `(S_j φ)(m) = φ(m + e_j)`. -/
theorem shiftOpDim_mulVec (d N_x : ℕ) [NeZero N_x] (j : Fin d)
    (φ : PeriodicGrid d N_x → ℂ) (m : PeriodicGrid d N_x) :
    (shiftOpDim d N_x j *ᵥ φ) m = φ (Function.update m j (m j + 1)) := by
  simp only [Matrix.mulVec, dotProduct, shiftOpDim_apply]
  rw [Finset.sum_eq_single (Function.update m j (m j + 1))]
  · simp
  · intro q _ hq; simp [Ne.symm hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `(shiftOpDim d N_x j)ᴴ` on a grid field `φ`: `(S_jᴴ φ)(m) = φ(m - e_j)`. -/
theorem shiftOpDim_conjTranspose_mulVec (d N_x : ℕ) [NeZero N_x] (j : Fin d)
    (φ : PeriodicGrid d N_x → ℂ) (m : PeriodicGrid d N_x) :
    ((shiftOpDim d N_x j)ᴴ *ᵥ φ) m = φ (Function.update m j (m j - 1)) := by
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, shiftOpDim_apply]
  rw [Finset.sum_eq_single (Function.update m j (m j - 1))]
  · simp
  · intro q _ hq
    have hne : ¬ Function.update q j (q j + 1) = m := by
      intro h
      apply hq
      rw [← h]
      exact ((shiftPermDim d N_x j).right_inv q).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Operator norm of `shiftOpDim d N_x j` is at most `1`. -/
theorem norm_toEuclideanCLM_shiftOpDim_le (d N_x : ℕ) [NeZero N_x] (j : Fin d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (shiftOpDim d N_x j)‖ ≤ 1 := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp
    (shiftOpDim_mem_unitaryGroup d N_x j), one_mul]

/-- Operator norm of `(shiftOpDim d N_x j)ᴴ` is at most `1`. -/
theorem norm_toEuclideanCLM_shiftOpDim_conjTranspose_le (d N_x : ℕ) [NeZero N_x] (j : Fin d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (shiftOpDim d N_x j)ᴴ‖ ≤ 1 := by
  have hU : (shiftOpDim d N_x j)ᴴ ∈ Matrix.unitaryGroup (PeriodicGrid d N_x) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (shiftOpDim_mem_unitaryGroup d N_x j)
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x
  rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU, one_mul]

/-- The `d`-dimensional periodic advection-diffusion time-marching operator `A_d` for an arbitrary
spatially varying advection parameter field `r_a : Fin d → PeriodicGrid d N_x → ℝ` and uniform
diffusion parameter `r_h : ℝ` (Sections II.D & IV of `arXiv:2410.07909`). -/
noncomputable def advectionDiffusionOpMD (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ) :
    Matrix (PeriodicGrid d N_x) (PeriodicGrid d N_x) ℂ :=
  ((1 - 2 * (d : ℝ) * r_h : ℝ) : ℂ) • (1 : Matrix (PeriodicGrid d N_x) (PeriodicGrid d N_x) ℂ) +
    ∑ j : Fin d,
      (Matrix.diagonal (fun m => ((r_h + r_a j m / 2 : ℝ) : ℂ)) * (shiftOpDim d N_x j)ᴴ +
        Matrix.diagonal (fun m => ((r_h - r_a j m / 2 : ℝ) : ℂ)) * shiftOpDim d N_x j)

/-- Action of `advectionDiffusionOpMD` on a grid field `φ`. -/
theorem advectionDiffusionOpMD_mulVec (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ)
    (φ : PeriodicGrid d N_x → ℂ) (m : PeriodicGrid d N_x) :
    (advectionDiffusionOpMD d N_x r_a r_h *ᵥ φ) m =
      ((1 - 2 * (d : ℝ) * r_h : ℝ) : ℂ) * φ m +
        ∑ j : Fin d,
          (((r_h + r_a j m / 2 : ℝ) : ℂ) * φ (Function.update m j (m j - 1)) +
            ((r_h - r_a j m / 2 : ℝ) : ℂ) * φ (Function.update m j (m j + 1))) := by
  simp only [advectionDiffusionOpMD, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.sum_mulVec, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, shiftOpDim_mulVec,
    shiftOpDim_conjTranspose_mulVec]

/-- Constant-field preservation: every row of `advectionDiffusionOpMD` sums to `1` regardless of
the spatially varying velocity field `r_a` (Section IV, `main.tex:336`). -/
theorem advectionDiffusionOpMD_mulVec_const (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ) (c : ℂ) :
    advectionDiffusionOpMD d N_x r_a r_h *ᵥ (fun _ => c) = fun _ => c := by
  ext m
  rw [advectionDiffusionOpMD_mulVec]
  have hsum : ∑ j : Fin d,
      (((r_h + r_a j m / 2 : ℝ) : ℂ) * c + ((r_h - r_a j m / 2 : ℝ) : ℂ) * c) =
      ((2 * (d : ℝ) * r_h : ℝ) : ℂ) * c := by
    have hterm : ∀ j : Fin d,
        ((r_h + r_a j m / 2 : ℝ) : ℂ) * c + ((r_h - r_a j m / 2 : ℝ) : ℂ) * c =
        ((2 * r_h : ℝ) : ℂ) * c := fun j => by
      push_cast
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum]
  push_cast
  ring

/-- The `d`-dimensional advection-like operator `Ahat_d` (Section II.D of `arXiv:2410.07909`). -/
noncomputable def advectionLikeOpMD (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ) :
    Matrix (PeriodicGrid d N_x) (PeriodicGrid d N_x) ℂ :=
  (1 : Matrix (PeriodicGrid d N_x) (PeriodicGrid d N_x) ℂ) +
    ∑ j : Fin d,
      Matrix.diagonal (fun m => (((r_h + r_a j m / 2) / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ)) *
        ((shiftOpDim d N_x j)ᴴ - shiftOpDim d N_x j)

/-- **Multidimensional Matrix Decomposition** (Section II.D, generalizing Eq. (9) to arbitrary
dimension `d` and spatially varying velocity `r_a`):
`A_d / (1 - 2 d r_h) = Ahat_d + ∑_j (2 r_h / (1 - 2 d r_h)) S_j`. -/
theorem advectionDiffusionOpMD_decomp (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ) (h : 1 - 2 * (d : ℝ) * r_h ≠ 0) :
    (((1 - 2 * (d : ℝ) * r_h)⁻¹ : ℝ) : ℂ) • advectionDiffusionOpMD d N_x r_a r_h =
      advectionLikeOpMD d N_x r_a r_h +
        ∑ j : Fin d, ((2 * r_h / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ) • shiftOpDim d N_x j := by
  have hc : (1 - 2 * (d : ℂ) * (r_h : ℂ)) ≠ 0 := by exact_mod_cast h
  ext p q
  simp only [advectionDiffusionOpMD, advectionLikeOpMD, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, smul_eq_mul]
  rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one, one_mul,
    Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp [hc]
  ring

/-- For spatially uniform velocity `r_a : Fin d → ℝ`, the off-diagonal part `Ahat_d - I` is
skew-Hermitian. -/
theorem advectionLikeOpMD_const_sub_one_skew (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → ℝ) (r_h : ℝ) :
    (advectionLikeOpMD d N_x (fun j _ => r_a j) r_h - 1)ᴴ =
      -(advectionLikeOpMD d N_x (fun j _ => r_a j) r_h - 1) := by
  have hsub : advectionLikeOpMD d N_x (fun j _ => r_a j) r_h - 1 =
      ∑ j : Fin d,
        (((r_h + r_a j / 2) / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ) •
          ((shiftOpDim d N_x j)ᴴ - shiftOpDim d N_x j) := by
    simp only [advectionLikeOpMD, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext p q
    simp [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hsub, conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, ← neg_sub (shiftOpDim d N_x j)ᴴ, smul_neg]

/-- Operator-norm bound on `K_d = Ahat_d - I` for constant velocity `r_a : Fin d → ℝ`. -/
theorem norm_advectionLikeOpMD_const_sub_one_le (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → ℝ) (r_h : ℝ) :
    ‖Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ)
        (advectionLikeOpMD d N_x (fun j _ => r_a j) r_h - 1)‖ ≤
      ∑ j : Fin d, |(2 * r_h + r_a j) / (1 - 2 * (d : ℝ) * r_h)| := by
  have hsub : advectionLikeOpMD d N_x (fun j _ => r_a j) r_h - 1 =
      ∑ j : Fin d,
        (((r_h + r_a j / 2) / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ) •
          ((shiftOpDim d N_x j)ᴴ - shiftOpDim d N_x j) := by
    simp only [advectionLikeOpMD, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext p q
    simp [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hsub, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, map_sub]
  have hdiff : ‖Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)ᴴ -
      Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)‖ ≤ 2 := by
    calc
      ‖Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)ᴴ -
          Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)‖
          ≤ ‖Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)ᴴ‖ +
            ‖Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)‖ :=
            norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_toEuclideanCLM_shiftOpDim_conjTranspose_le d N_x j)
            (norm_toEuclideanCLM_shiftOpDim_le d N_x j)
      _ = 2 := by norm_num
  calc
    |(r_h + r_a j / 2) / (1 - 2 * (d : ℝ) * r_h)| *
        ‖Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)ᴴ -
          Matrix.toEuclideanCLM (n := PeriodicGrid d N_x) (𝕜 := ℂ) (shiftOpDim d N_x j)‖
        ≤ |(r_h + r_a j / 2) / (1 - 2 * (d : ℝ) * r_h)| * 2 :=
          mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = |((r_h + r_a j / 2) / (1 - 2 * (d : ℝ) * r_h)) * 2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = |(2 * r_h + r_a j) / (1 - 2 * (d : ℝ) * r_h)| := by
          congr 1; ring

end MultiDimOperators

section MultiDimLCU

/-- Number of LCU ancilla basis states `2 ^ ⌈log₂(d + 1)⌉` in `d` spatial dimensions. -/
def lcuDim (d : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (d + 1)

/-- Number of ancilla qubits `n = ⌈log₂(d + 1)⌉ + 1` required in `d` spatial dimensions
(Section II.D, `main.tex:284`). -/
def lcuAncillaCount (d : ℕ) : ℕ :=
  Nat.clog 2 (d + 1) + 1

/-- The LCU register dimension `2 ^ ⌈log₂(d + 1)⌉` accommodates all `d + 1` operators. -/
theorem succ_le_lcuDim (d : ℕ) : d + 1 ≤ lcuDim d :=
  Nat.le_pow_clog (by norm_num) (d + 1)

/-- Explicit ancilla qubit counts for `d = 1, 2, 3` (`n = 2, 3, 3`, Sections II.C, II.D, IV). -/
theorem lcuAncillaCount_values :
    lcuAncillaCount 1 = 2 ∧ lcuAncillaCount 2 = 3 ∧ lcuAncillaCount 3 = 3 := by
  decide

/-- `d`-dimensional LCU coefficients `κ_i`: `κ₀ = 1`, `κ_1 = … = κ_d = 2 r_h / (1 - 2 d r_h)`,
and `κ_i = 0` for excess indices `i > d` (Section II.D, `main.tex:284`). -/
noncomputable def lcuKappaMD (d : ℕ) (r_h : ℝ) (i : Fin (lcuDim d)) : ℝ :=
  if i.1 = 0 then 1
  else if i.1 ≤ d then 2 * r_h / (1 - 2 * (d : ℝ) * r_h)
  else 0

/-- **Exact Multidimensional Normalization Cancellation** (Section II.D, `main.tex:291`):
`∑_{i=0}^{2^⌈log₂(d+1)⌉ - 1} κ_i = 1 / (1 - 2 d r_h)` holds for every natural number `d`
whenever `1 - 2 d r_h ≠ 0`. -/
theorem sum_lcuKappaMD (d : ℕ) {r_h : ℝ} (h : 1 - 2 * (d : ℝ) * r_h ≠ 0) :
    ∑ i : Fin (lcuDim d), lcuKappaMD d r_h i = (1 - 2 * (d : ℝ) * r_h)⁻¹ := by
  have hle : d + 1 ≤ lcuDim d := succ_le_lcuDim d
  let s0 : Finset (Fin (lcuDim d)) := {⟨0, by omega⟩}
  let s1 : Finset (Fin (lcuDim d)) :=
    Finset.univ.filter fun i : Fin (lcuDim d) => 1 ≤ i.1 ∧ i.1 ≤ d
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    simp
  have hzero : ∀ i : Fin (lcuDim d), i ∉ s0 ∪ s1 → lcuKappaMD d r_h i = 0 := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hi
    push Not at hi
    have h0 : i.1 ≠ 0 := by
      intro h0
      exact hi.1 (Fin.ext h0)
    have hgt : ¬ i.1 ≤ d := Nat.not_le.mpr (hi.2 (Finset.mem_univ i) (by omega))
    simp [lcuKappaMD, h0, hgt]
  rw [← Finset.sum_subset (Finset.subset_univ (s0 ∪ s1)) (fun i _ hi => hzero i hi),
    Finset.sum_union hdisj, Finset.sum_singleton]
  have hv0 : lcuKappaMD d r_h ⟨0, by omega⟩ = 1 := by simp [lcuKappaMD]
  have hv1 : ∀ i ∈ s1, lcuKappaMD d r_h i = 2 * r_h / (1 - 2 * (d : ℝ) * r_h) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have h0 : i.1 ≠ 0 := by omega
    simp [lcuKappaMD, h0, hi.2.2]
  have hcard : s1.card = d := by
    let emb : Fin d ↪ Fin (lcuDim d) :=
      { toFun := fun j => ⟨j.1 + 1, by omega⟩
        inj' := fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val hab)) }
    have hs1_eq : s1 = Finset.univ.map emb := by
      ext i
      simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro ⟨h1, hd⟩
        exact ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)⟩
      · rintro ⟨j, rfl⟩
        exact ⟨Nat.succ_pos j.1, j.2⟩
    rw [hs1_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hv0, Finset.sum_congr rfl hv1, Finset.sum_const, hcard, nsmul_eq_mul, ← mul_div_assoc,
    one_add_div h]
  have hnum : 1 - 2 * (d : ℝ) * r_h + (d : ℝ) * (2 * r_h) = 1 := by ring
  rw [hnum, one_div]

/-- Existence of a `d`-dimensional LCU state-preparation unitary `V` whose first column satisfies
Eq. (19) (`V_{i, 0} = √(κ_i / ∑_j κ_j)`) whenever `0 ≤ r_h` and `2 d r_h < 1`. -/
theorem exists_lcuPrepareMD (d : ℕ) {r_h : ℝ} (hr0 : 0 ≤ r_h) (hr1 : 2 * (d : ℝ) * r_h < 1) :
    ∃ V : Matrix (Fin (lcuDim d)) (Fin (lcuDim d)) ℂ,
      V ∈ Matrix.unitaryGroup (Fin (lcuDim d)) ℂ ∧
        ∀ i, V i ⟨0, by have := succ_le_lcuDim d; omega⟩ =
          (Real.sqrt (lcuKappaMD d r_h i / ∑ m, lcuKappaMD d r_h m) : ℂ) := by
  have hden : 1 - 2 * (d : ℝ) * r_h ≠ 0 := by linarith
  have hnonneg : ∀ i, 0 ≤ lcuKappaMD d r_h i := by
    intro i
    unfold lcuKappaMD
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have hpos : 0 < ∑ m, lcuKappaMD d r_h m := by
    rw [sum_lcuKappaMD d hden]
    exact inv_pos.mpr (by linarith)
  exact exists_prepareUnitary hnonneg hpos

/-- The actual operator implemented in the `(|0⟩^⊗n, |0⟩^⊗n)` block of the `d`-dimensional LCU
circuit at Hamiltonian evolution time `θ`. -/
noncomputable def lcuApproxOpMD (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h θ : ℝ) :
    Matrix (PeriodicGrid d N_x) (PeriodicGrid d N_x) ℂ :=
  let Ahat := advectionLikeOpMD d N_x r_a r_h
  ((1 - 2 * (d : ℝ) * r_h : ℝ) : ℂ) • (Ahat * sincSqrtMul (Ahatᴴ * Ahat) θ) +
    ∑ j : Fin d, ((2 * r_h : ℝ) : ℂ) • shiftOpDim d N_x j

/-- Branch unitaries of the `d`-dimensional LCU `SELECT` gate: index `0` applies the advection
Hamiltonian block unitary, indices `1..d` apply the spatial shifts `I ⊗ S_j`, and excess indices
`> d` apply the identity (with zero weight `κ_i = 0`). -/
noncomputable def lcuBranchesMD (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h θ : ℝ)
    (i : Fin (lcuDim d)) : Matrix (Bool × PeriodicGrid d N_x) (Bool × PeriodicGrid d N_x) ℂ :=
  if h0 : i.1 = 0 then
    advectionBlockUnitary (advectionLikeOpMD d N_x r_a r_h) θ
  else if h : i.1 ≤ d then
    (1 : Matrix Bool Bool ℂ) ⊗ₖ shiftOpDim d N_x ⟨i.1 - 1, by omega⟩
  else
    1

/-- Full `d`-dimensional LCU unitary circuit using any state-preparation unitary `V` satisfying
Eq. (19) (Section II.D, Eq. (20) of `arXiv:2410.07909`). -/
noncomputable def lcuCircuitMD (d N_x : ℕ) [NeZero N_x]
    (V : Matrix (Fin (lcuDim d)) (Fin (lcuDim d)) ℂ)
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h θ : ℝ) :
    Matrix ((Fin (lcuDim d) × Bool) × PeriodicGrid d N_x)
      ((Fin (lcuDim d) × Bool) × PeriodicGrid d N_x) ℂ :=
  Matrix.reindex (Equiv.prodAssoc (Fin (lcuDim d)) Bool (PeriodicGrid d N_x)).symm
    (Equiv.prodAssoc (Fin (lcuDim d)) Bool (PeriodicGrid d N_x)).symm
    (lcuUnitary V (lcuBranchesMD d N_x r_a r_h θ))

/-- **Exact `d`-Dimensional Ideal LCU Cancellation** (Eq. (20) of `arXiv:2410.07909`):
`(κ₀ Ahat_d + ∑_{j=1}^d κ_j S_j) / (∑ κ) = A_d` with unit subnormalization `α = 1`, for every
dimension `d` and arbitrary spatially varying velocity `r_a`. -/
theorem lcuIdealMD_eq (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ) (h : 1 - 2 * (d : ℝ) * r_h ≠ 0) :
    (((∑ m : Fin (lcuDim d), lcuKappaMD d r_h m)⁻¹ : ℝ) : ℂ) •
        (advectionLikeOpMD d N_x r_a r_h +
          ∑ j : Fin d, ((2 * r_h / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ) • shiftOpDim d N_x j) =
      advectionDiffusionOpMD d N_x r_a r_h := by
  rw [sum_lcuKappaMD d h, inv_inv]
  have hdec := advectionDiffusionOpMD_decomp d N_x r_a r_h h
  have hmul := congrArg (fun M => ((1 - 2 * (d : ℝ) * r_h : ℝ) : ℂ) • M) hdec
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul] at hmul
  exact hmul.symm

/-- **`d`-Dimensional Direct Block-Encoding Theorem** (Eq. (20) of `arXiv:2410.07909`):
for `0 ≤ r_h < 1 / (2 d)` and any unitary `V` whose first column satisfies Eq. (19),
`lcuCircuitMD d N_x V r_a r_h θ` is a genuine direct (`α = 1`) unitary block encoding of
`lcuApproxOpMD d N_x r_a r_h θ` on ancilla state `|0⟩^⊗n`. -/
theorem lcuCircuitMD_isBlockEncoding (d N_x : ℕ) [NeZero N_x]
    {V : Matrix (Fin (lcuDim d)) (Fin (lcuDim d)) ℂ}
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h θ : ℝ)
    (hr0 : 0 ≤ r_h) (hr1 : 2 * (d : ℝ) * r_h < 1)
    (hV : V ∈ Matrix.unitaryGroup (Fin (lcuDim d)) ℂ)
    (hcol : ∀ i, V i ⟨0, by have := succ_le_lcuDim d; omega⟩ =
      (Real.sqrt (lcuKappaMD d r_h i / ∑ m, lcuKappaMD d r_h m) : ℂ)) :
    IsBlockEncoding (lcuCircuitMD d N_x V r_a r_h θ) (lcuApproxOpMD d N_x r_a r_h θ) 1
      (⟨0, by have := succ_le_lcuDim d; omega⟩, false) := by
  have hle : d + 1 ≤ lcuDim d := succ_le_lcuDim d
  have hden : 1 - 2 * (d : ℝ) * r_h ≠ 0 := by linarith
  have hc : (1 - 2 * (d : ℂ) * (r_h : ℂ)) ≠ 0 := by exact_mod_cast hden
  have hκ_nonneg : ∀ i, 0 ≤ lcuKappaMD d r_h i := by
    intro i; unfold lcuKappaMD
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have hκ_pos : 0 < ∑ m, lcuKappaMD d r_h m := by
    rw [sum_lcuKappaMD d hden]; exact inv_pos.mpr (by linarith)
  have hU_unit : ∀ i, lcuBranchesMD d N_x r_a r_h θ i ∈
      Matrix.unitaryGroup (Bool × PeriodicGrid d N_x) ℂ := by
    intro i; unfold lcuBranchesMD
    split_ifs with h0 hd
    · exact advectionBlockUnitary_mem_unitaryGroup _ θ
    · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _) (shiftOpDim_mem_unitaryGroup d N_x _)
    · exact Submonoid.one_mem _
  let blocks : Fin (lcuDim d) → Matrix (PeriodicGrid d N_x) (PeriodicGrid d N_x) ℂ := fun i =>
    if h0 : i.1 = 0 then
      advectionLikeOpMD d N_x r_a r_h *
        sincSqrtMul ((advectionLikeOpMD d N_x r_a r_h)ᴴ * advectionLikeOpMD d N_x r_a r_h) θ
    else if h : i.1 ≤ d then
      shiftOpDim d N_x ⟨i.1 - 1, by omega⟩
    else
      1
  have hB : ∀ i p q, lcuBranchesMD d N_x r_a r_h θ i (false, p) (false, q) = blocks i p q := by
    intro i p q
    simp only [lcuBranchesMD, blocks]
    split_ifs with h0 hd
    · exact advectionBlockUnitary_block_ff _ θ p q
    · simp [Matrix.kroneckerMap_apply]
    · simp [Matrix.one_apply]
  have hnest := isBlockEncoding_lcuUnitary_nested hV hU_unit hB hκ_nonneg hκ_pos hcol
  refine ⟨hnest.unitary, one_pos, fun p q => ?_⟩
  dsimp only [lcuCircuitMD]
  rw [hnest.block_eq p q]
  simp only [Complex.ofReal_one, inv_one, one_mul, sum_lcuKappaMD d hden, Complex.ofReal_inv,
    inv_inv]
  let s0 : Finset (Fin (lcuDim d)) := {⟨0, by omega⟩}
  let s1 : Finset (Fin (lcuDim d)) :=
    Finset.univ.filter fun i : Fin (lcuDim d) => 1 ≤ i.1 ∧ i.1 ≤ d
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]; simp
  have hzero : ∀ i : Fin (lcuDim d), i ∉ s0 ∪ s1 →
      ((lcuKappaMD d r_h i : ℂ) • blocks i) p q = 0 := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hi
    push Not at hi
    have h0 : i.1 ≠ 0 := fun h0 => hi.1 (Fin.ext h0)
    have hgt : ¬ i.1 ≤ d := Nat.not_le.mpr (hi.2 (Finset.mem_univ i) (by omega))
    simp [lcuKappaMD, h0, hgt]
  rw [Matrix.sum_apply, ← Finset.sum_subset (Finset.subset_univ (s0 ∪ s1))
    (fun i _ hi => hzero i hi), Finset.sum_union hdisj, Finset.sum_singleton]
  let emb : Fin d ↪ Fin (lcuDim d) :=
    { toFun := fun j => ⟨j.1 + 1, by omega⟩
      inj' := fun a b hab => Fin.ext (Nat.succ.inj (congrArg Fin.val hab)) }
  have hs1_eq : s1 = Finset.univ.map emb := by
    ext i
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ⟨h1, hd⟩
      exact ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Nat.succ_pos j.1, j.2⟩
  rw [hs1_eq, Finset.sum_map]
  have hterm0 : ((lcuKappaMD d r_h ⟨0, by omega⟩ : ℂ) • blocks ⟨0, by omega⟩) p q =
      (advectionLikeOpMD d N_x r_a r_h *
        sincSqrtMul ((advectionLikeOpMD d N_x r_a r_h)ᴴ * advectionLikeOpMD d N_x r_a r_h) θ)
        p q := by
    simp [lcuKappaMD, blocks]
  have htermj : ∀ j : Fin d,
      ((lcuKappaMD d r_h (emb j) : ℂ) • blocks (emb j)) p q =
        ((2 * r_h / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ) * shiftOpDim d N_x j p q := by
    intro j
    have hval : (emb j).1 = j.1 + 1 := rfl
    have h1 : (emb j).1 ≠ 0 := by rw [hval]; omega
    have h2 : (emb j).1 ≤ d := by rw [hval]; omega
    have hfin : (⟨(emb j).1 - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; rw [hval]; omega)
    simp only [lcuKappaMD, blocks, h1, h2, ↓reduceDIte, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      hfin]
  rw [hterm0, Finset.sum_congr rfl fun j _ => htermj j]
  simp only [lcuApproxOpMD, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hden]

/-- **Explicit `d`-Dimensional Circuit Error Bound at `θ = π / 2`** for constant velocity:
for `0 ≤ r_h < 1 / (2 d)`, the operator-norm error of the `d`-dimensional LCU circuit is bounded
by `(1 - 2 d r_h) * ((1 / 2) r_eq² + (π² / 32) r_eq⁴)` where
`r_eq = ∑ j, |(2 r_h + r_a j) / (1 - 2 d r_h)|`. -/
theorem lcuCircuitMD_const_error_bound_pi_div_two (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → ℝ) (r_h : ℝ) (hr1 : 2 * (d : ℝ) * r_h < 1) :
    let r_eq := ∑ j : Fin d, |(2 * r_h + r_a j) / (1 - 2 * (d : ℝ) * r_h)|
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (lcuApproxOpMD d N_x (fun j _ => r_a j) r_h (Real.pi / 2) -
          advectionDiffusionOpMD d N_x (fun j _ => r_a j) r_h)‖ ≤
      (1 - 2 * (d : ℝ) * r_h) * ((1 / 2 : ℝ) * r_eq ^ 2 + (Real.pi ^ 2 / 32) * r_eq ^ 4) := by
  intro r_eq
  have hden : 1 - 2 * (d : ℝ) * r_h ≠ 0 := by linarith
  have hden_pos : 0 < 1 - 2 * (d : ℝ) * r_h := by linarith
  let Ahat := advectionLikeOpMD d N_x (fun j _ => r_a j) r_h
  let K := Ahat - 1
  have hAhat : Ahat = 1 + K := by simp [K]
  have hK : Kᴴ = -K := advectionLikeOpMD_const_sub_one_skew d N_x r_a r_h
  have hdiff : lcuApproxOpMD d N_x (fun j _ => r_a j) r_h (Real.pi / 2) -
      advectionDiffusionOpMD d N_x (fun j _ => r_a j) r_h =
      ((1 - 2 * (d : ℝ) * r_h : ℝ) : ℂ) •
        (Ahat * sincSqrtMul (Ahatᴴ * Ahat) (Real.pi / 2) - Ahat) := by
    have hA : advectionDiffusionOpMD d N_x (fun j _ => r_a j) r_h =
        ((1 - 2 * (d : ℝ) * r_h : ℝ) : ℂ) • Ahat +
          ∑ j : Fin d, ((2 * r_h : ℝ) : ℂ) • shiftOpDim d N_x j := by
      have hdec := advectionDiffusionOpMD_decomp d N_x (fun j _ => r_a j) r_h hden
      have hmul := congrArg (fun M => ((1 - 2 * (d : ℝ) * r_h : ℝ) : ℂ) • M) hdec
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hden, Complex.ofReal_one, one_smul,
        smul_add, Finset.smul_sum] at hmul
      rw [hmul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hden]
    rw [hA]
    simp only [lcuApproxOpMD, Ahat]
    rw [smul_sub]
    abel
  rw [hdiff, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
  have h1 := norm_advectionBlock_sub_le hK
  rw [← hAhat] at h1
  have hK_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ≤ r_eq :=
    norm_advectionLikeOpMD_const_sub_one_le d N_x r_a r_h
  have h2 : (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 2 +
      (Real.pi ^ 2 / 32) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K‖ ^ 4 ≤
      (1 / 2 : ℝ) * r_eq ^ 2 + (Real.pi ^ 2 / 32) * r_eq ^ 4 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hK_le 2
    have hq := pow_le_pow_left₀ (norm_nonneg _) hK_le 4
    nlinarith [sq_nonneg Real.pi]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hden_pos.le

end MultiDimLCU

section MultiDimStability

/-- `d`-dimensional Fourier–von Neumann amplification factor
`λ(θ) = 1 - 4 r_h ∑_j sin²(θ_j / 2) - i ∑_j r_{a, j} sin(θ_j)` (Section IV, `main.tex:336`). -/
noncomputable def vonNeumannFactorMD {d : ℕ} (r_a : Fin d → ℝ) (r_h : ℝ) (θ : Fin d → ℝ) : ℂ :=
  ((1 - 4 * r_h * ∑ j : Fin d, Real.sin (θ j / 2) ^ 2 : ℝ) : ℂ) -
    ((∑ j : Fin d, r_a j * Real.sin (θ j) : ℝ) : ℂ) * Complex.I

/-- **`d`-Dimensional Fourier–von Neumann Stability Bound** (`main.tex:336`):
if `0 ≤ r_h ≤ 1 / (2 d)` and `d * (r_a j)² ≤ 2 r_h` for every axis `j`, then
`‖vonNeumannFactorMD r_a r_h θ‖ ≤ 1` for all wavevectors `θ : Fin d → ℝ`. In particular, for
pure diffusion (`r_a = 0`), `0 ≤ r_h ≤ 1 / (2 d)` is both necessary and sufficient for stability. -/
theorem norm_vonNeumannFactorMD_le_one {d : ℕ} {r_a : Fin d → ℝ} {r_h : ℝ}
    (hr0 : 0 ≤ r_h) (hr1 : 2 * (d : ℝ) * r_h ≤ 1)
    (hra : ∀ j : Fin d, (d : ℝ) * (r_a j) ^ 2 ≤ 2 * r_h) (θ : Fin d → ℝ) :
    ‖vonNeumannFactorMD r_a r_h θ‖ ≤ 1 := by
  let s : Fin d → ℝ := fun j => Real.sin (θ j / 2) ^ 2
  have hnorm : ‖vonNeumannFactorMD r_a r_h θ‖ ^ 2 =
      (1 - 4 * r_h * ∑ j : Fin d, s j) ^ 2 + (∑ j : Fin d, r_a j * Real.sin (θ j)) ^ 2 := by
    rw [vonNeumannFactorMD, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, s]
    ring
  have hcs_s : (∑ j : Fin d, s j) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, s j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := s)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hcs_a : (∑ j : Fin d, r_a j * Real.sin (θ j)) ^ 2 ≤
      (d : ℝ) * ∑ j : Fin d, (r_a j * Real.sin (θ j)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => r_a j * Real.sin (θ j))
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hsin2 : ∀ j : Fin d, Real.sin (θ j) ^ 2 = 4 * s j * (1 - s j) := by
    intro j
    have hdbl : Real.sin (θ j) = 2 * Real.sin (θ j / 2) * Real.cos (θ j / 2) := by
      have := Real.sin_two_mul (θ j / 2)
      rwa [show 2 * (θ j / 2) = θ j by ring] at this
    rw [hdbl]
    have hpyth : Real.cos (θ j / 2) ^ 2 = 1 - s j := by
      have := Real.sin_sq_add_cos_sq (θ j / 2)
      dsimp only [s]; linarith
    calc
      (2 * Real.sin (θ j / 2) * Real.cos (θ j / 2)) ^ 2 =
          4 * s j * Real.cos (θ j / 2) ^ 2 := by dsimp only [s]; ring
      _ = 4 * s j * (1 - s j) := by rw [hpyth]
  have hdiff_ge :
      0 ≤ 1 - ‖vonNeumannFactorMD r_a r_h θ‖ ^ 2 := by
    rw [hnorm]
    have h1 : 16 * r_h ^ 2 * (∑ j : Fin d, s j) ^ 2 ≤
        16 * r_h ^ 2 * ((d : ℝ) * ∑ j : Fin d, s j ^ 2) :=
      mul_le_mul_of_nonneg_left hcs_s (by positivity)
    have hsum_terms :
        ∑ j : Fin d, (4 * s j * (1 - s j) * (2 * r_h - (d : ℝ) * r_a j ^ 2) +
          8 * s j ^ 2 * r_h * (1 - 2 * (d : ℝ) * r_h)) =
        8 * r_h * (∑ j : Fin d, s j) - 16 * r_h ^ 2 * ((d : ℝ) * ∑ j : Fin d, s j ^ 2) -
          (d : ℝ) * ∑ j : Fin d, (r_a j * Real.sin (θ j)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, hsin2 j]
      ring
    have hsum_nonneg :
        0 ≤ ∑ j : Fin d, (4 * s j * (1 - s j) * (2 * r_h - (d : ℝ) * r_a j ^ 2) +
          8 * s j ^ 2 * r_h * (1 - 2 * (d : ℝ) * r_h)) := by
      refine Finset.sum_nonneg fun j _ => ?_
      have hs0 : 0 ≤ s j := sq_nonneg _
      have hs1 : s j ≤ 1 := Real.sin_sq_le_one _
      have hja := hra j
      have t1 : 0 ≤ 4 * s j * (1 - s j) * (2 * r_h - (d : ℝ) * r_a j ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) (by linarith)) (by linarith)
      have t2 : 0 ≤ 8 * s j ^ 2 * r_h * (1 - 2 * (d : ℝ) * r_h) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hr0) (by linarith)
      linarith
    linarith
  exact le_of_sq_le_sq (by linarith) zero_le_one

/-- For pure diffusion (`r_a = 0`), stability `∀ θ, ‖λ(θ)‖ ≤ 1` holds if and only if
`0 ≤ r_h` and `2 d r_h ≤ 1` (Section IV, `main.tex:336`). -/
theorem pureDiffusion_vonNeumann_iff {d : ℕ} (hd : 0 < d) (r_h : ℝ) :
    (∀ θ : Fin d → ℝ, ‖vonNeumannFactorMD (fun _ => 0) r_h θ‖ ≤ 1) ↔
      0 ≤ r_h ∧ 2 * (d : ℝ) * r_h ≤ 1 := by
  constructor
  · intro h
    have hpi := h (fun _ => Real.pi)
    have hval : vonNeumannFactorMD (d := d) (fun _ => 0) r_h (fun _ => Real.pi) =
        ((1 - 4 * (d : ℝ) * r_h : ℝ) : ℂ) := by
      simp only [vonNeumannFactorMD, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
        sub_zero, Real.sin_pi_div_two, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      congr 1; ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_le] at hpi
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    refine ⟨by nlinarith [hpi.2], by linarith [hpi.1]⟩
  · intro ⟨hr0, hr1⟩ θ
    exact norm_vonNeumannFactorMD_le_one hr0 hr1 (fun _ => by nlinarith) θ

end MultiDimStability

section ComplexityAnalysis

/-- **Hamiltonian Row Sparsity Bound** (Section III, `main.tex:308`): every row of the
`d`-dimensional dilation Hamiltonian `H = advectionHamiltonian Ahat_d` has at most `1 + 2 d`
nonzero entries. -/
theorem advectionHamiltonian_MD_row_sparsity_le (d N_x : ℕ) [NeZero N_x]
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ)
    (p : Bool × PeriodicGrid d N_x) :
    (Finset.univ.filter fun q =>
      advectionHamiltonian (advectionLikeOpMD d N_x r_a r_h) p q ≠ 0).card ≤ 1 + 2 * d := by
  obtain ⟨a, m⟩ := p
  let Ahat := advectionLikeOpMD d N_x r_a r_h
  let nbrs : Finset (PeriodicGrid d N_x) :=
    insert m ((Finset.univ.image fun j : Fin d => Function.update m j (m j - 1)) ∪
      (Finset.univ.image fun j : Fin d => Function.update m j (m j + 1)))
  have hnbrs_card : nbrs.card ≤ 1 + 2 * d := by
    calc
      nbrs.card ≤ 1 + ((Finset.univ.image fun j : Fin d => Function.update m j (m j - 1)) ∪
          (Finset.univ.image fun j : Fin d => Function.update m j (m j + 1))).card := by
            have := Finset.card_insert_le m
              ((Finset.univ.image fun j : Fin d => Function.update m j (m j - 1)) ∪
                (Finset.univ.image fun j : Fin d => Function.update m j (m j + 1)))
            dsimp only [nbrs]
            omega
      _ ≤ 1 + ((Finset.univ.image fun j : Fin d => Function.update m j (m j - 1)).card +
            (Finset.univ.image fun j : Fin d => Function.update m j (m j + 1)).card) := by
            gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + (d + d) := by
            have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))
              (f := fun j => Function.update m j (m j - 1))
            have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))
              (f := fun j => Function.update m j (m j + 1))
            simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
            omega
      _ = 1 + 2 * d := by omega
  let supSet : Finset (Bool × PeriodicGrid d N_x) := nbrs.image fun q => (!a, q)
  have hsub :
      (Finset.univ.filter fun q => advectionHamiltonian Ahat (a, m) q ≠ 0) ⊆ supSet := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hne := hq.2
    obtain ⟨b, n⟩ := q
    have hne_ab : b = !a := by
      cases a <;> cases b <;> simp at hne ⊢
    subst hne_ab
    simp only [supSet, Finset.mem_image, Prod.mk.injEq, true_and]
    refine ⟨n, ?_, rfl⟩
    by_contra hnot
    simp only [nbrs, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hnot
    push Not at hnot
    obtain ⟨hnm, hminus, hplus⟩ := hnot
    have hshift_zero : ∀ j : Fin d, shiftOpDim d N_x j m n = 0 ∧ shiftOpDim d N_x j n m = 0 := by
      intro j
      refine ⟨?_, ?_⟩
      · simp only [shiftOpDim_apply, ite_eq_right_iff, one_ne_zero]
        intro h; exact hplus j h
      · simp only [shiftOpDim_apply, ite_eq_right_iff, one_ne_zero]
        intro h
        apply hminus j
        rw [← h]
        exact (shiftPermDim d N_x j).right_inv n
    have hA_zero : Ahat m n = 0 ∧ Ahat n m = 0 := by
      refine ⟨?_, ?_⟩
      · simp only [Ahat, advectionLikeOpMD, Matrix.add_apply, Matrix.one_apply, Ne.symm hnm,
          ite_false, zero_add, Matrix.sum_apply, Matrix.diagonal_mul, Matrix.sub_apply,
          conjTranspose_apply]
        exact Finset.sum_eq_zero fun j _ => by
          rw [(hshift_zero j).1, (hshift_zero j).2]
          simp
      · simp only [Ahat, advectionLikeOpMD, Matrix.add_apply, Matrix.one_apply, hnm,
          ite_false, zero_add, Matrix.sum_apply, Matrix.diagonal_mul, Matrix.sub_apply,
          conjTranspose_apply]
        exact Finset.sum_eq_zero fun j _ => by
          rw [(hshift_zero j).1, (hshift_zero j).2]
          simp
    cases a
    · simp [hA_zero.2] at hne
    · simp [hA_zero.1] at hne
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hnbrs_card)

/-- **Hamiltonian Max-Entry Norm** (Section III, `main.tex:308`): for `N_x ≥ 3`, if every
off-diagonal advection-like coefficient satisfies `|(r_h + r_a j m / 2) / (1 - 2 d r_h)| ≤ 1`,
then every entry of `H = advectionHamiltonian Ahat_d` has norm `≤ 1` and the norm `1` is
attained on the diagonal blocks `(true, m), (false, m)` (so `‖H‖_max = 1`). -/
theorem advectionHamiltonian_MD_maxNorm_eq_one {d N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x)
    (r_a : Fin d → PeriodicGrid d N_x → ℝ) (r_h : ℝ)
    (hcoeff : ∀ j m, |(r_h + r_a j m / 2) / (1 - 2 * (d : ℝ) * r_h)| ≤ 1) :
    (∀ p q, ‖advectionHamiltonian (advectionLikeOpMD d N_x r_a r_h) p q‖ ≤ 1) ∧
      ∀ m, ‖advectionHamiltonian (advectionLikeOpMD d N_x r_a r_h) (true, m) (false, m)‖ = 1 := by
  have h1ne0 : (1 : ZMod N_x) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h2ne0 : (2 : ZMod N_x) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have h2 : (2 : ZMod N_x).val = 2 % N_x := ZMod.val_natCast (n := N_x) 2
    rw [ZMod.val_zero, h2, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  -- Helper: at most one shift direction matches `(m, n)`, and `shift`/`shiftᴴ` are exclusive
  have hAhat_entry : ∀ m n : PeriodicGrid d N_x,
      ‖advectionLikeOpMD d N_x r_a r_h m n‖ ≤ 1 ∧
        (m = n → advectionLikeOpMD d N_x r_a r_h m n = 1) := by
    intro m n
    have hdiag_zero : ∀ j : Fin d, shiftOpDim d N_x j m m = 0 := by
      intro j
      simp only [shiftOpDim_apply, ite_eq_right_iff, one_ne_zero]
      intro h
      have hj := congr_fun h j
      simp only [Function.update_self] at hj
      exact h1ne0 (by linear_combination hj)
    constructor
    · by_cases hmn : m = n
      · subst hmn
        have hsum0 : ∑ j : Fin d,
            (Matrix.diagonal (fun m => (((r_h + r_a j m / 2) / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ)) *
              ((shiftOpDim d N_x j)ᴴ - shiftOpDim d N_x j)) m m = 0 :=
          Finset.sum_eq_zero fun j _ => by
            simp only [Matrix.diagonal_mul, Matrix.sub_apply, conjTranspose_apply, hdiag_zero j,
              star_zero, sub_self, mul_zero]
        simp only [advectionLikeOpMD, Matrix.add_apply, Matrix.sum_apply, hsum0, add_zero,
          Matrix.one_apply_eq, norm_one, le_refl]
      · -- Off-diagonal: at most one coordinate `j` can differ between `m` and `n`
        by_cases hex : ∃ j : Fin d,
            Function.update m j (m j + 1) = n ∨ Function.update n j (n j + 1) = m
        · obtain ⟨j₀, hj₀⟩ := hex
          have huniq : ∀ j : Fin d, j ≠ j₀ →
              shiftOpDim d N_x j m n = 0 ∧ shiftOpDim d N_x j n m = 0 := by
            intro j hjne
            have hdiff_j0 : m j₀ ≠ n j₀ := by
              rcases hj₀ with h | h
              · intro heq
                have := congr_fun h j₀
                simp only [Function.update_self] at this
                exact h1ne0 (by linear_combination this - heq)
              · intro heq
                have := congr_fun h j₀
                simp only [Function.update_self] at this
                exact h1ne0 (by linear_combination this + heq)
            refine ⟨?_, ?_⟩
            · simp only [shiftOpDim_apply, ite_eq_right_iff, one_ne_zero]
              intro h
              have := congr_fun h j₀
              simp only [Function.update_of_ne hjne.symm] at this
              exact hdiff_j0 this
            · simp only [shiftOpDim_apply, ite_eq_right_iff, one_ne_zero]
              intro h
              have := congr_fun h j₀
              simp only [Function.update_of_ne hjne.symm] at this
              exact hdiff_j0 this.symm
          have hval : advectionLikeOpMD d N_x r_a r_h m n =
              (((r_h + r_a j₀ m / 2) / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ) *
                (star (shiftOpDim d N_x j₀ n m) - shiftOpDim d N_x j₀ m n) := by
            simp only [advectionLikeOpMD, Matrix.add_apply, Matrix.one_apply, hmn, ite_false,
              zero_add, Matrix.sum_apply]
            rw [Finset.sum_eq_single j₀]
            · simp only [Matrix.diagonal_mul, Matrix.sub_apply, conjTranspose_apply]
            · intro j _ hne
              simp only [Matrix.diagonal_mul, Matrix.sub_apply, conjTranspose_apply,
                (huniq j hne).1, (huniq j hne).2, star_zero, sub_self, mul_zero]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hdiff_norm : ‖star (shiftOpDim d N_x j₀ n m) - shiftOpDim d N_x j₀ m n‖ = 1 := by
            rcases hj₀ with h | h
            · have hnot : ¬ Function.update n j₀ (n j₀ + 1) = m := by
                intro h'
                have h1 := congr_fun h j₀
                have h2 := congr_fun h' j₀
                simp only [Function.update_self] at h1 h2
                exact h2ne0 (by linear_combination h1 + h2)
              simp [shiftOpDim_apply, h, hnot]
            · have hnot : ¬ Function.update m j₀ (m j₀ + 1) = n := by
                intro h'
                have h1 := congr_fun h j₀
                have h2 := congr_fun h' j₀
                simp only [Function.update_self] at h1 h2
                exact h2ne0 (by linear_combination h1 + h2)
              simp [shiftOpDim_apply, h, hnot]
          rw [hdiff_norm, mul_one]
          exact hcoeff j₀ m
        · push Not at hex
          have hsum0 : ∑ j : Fin d,
              (Matrix.diagonal
                (fun m => (((r_h + r_a j m / 2) / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ)) *
                ((shiftOpDim d N_x j)ᴴ - shiftOpDim d N_x j)) m n = 0 :=
            Finset.sum_eq_zero fun j _ => by
              simp only [Matrix.diagonal_mul, Matrix.sub_apply, conjTranspose_apply,
                shiftOpDim_apply, (hex j).1, (hex j).2, ite_false, star_zero, sub_self, mul_zero]
          simp only [advectionLikeOpMD, Matrix.add_apply, Matrix.one_apply, hmn, ite_false,
            zero_add, Matrix.sum_apply, hsum0, norm_zero, zero_le_one]
    · intro hmn
      subst hmn
      have hsum0 : ∑ j : Fin d,
          (Matrix.diagonal (fun m => (((r_h + r_a j m / 2) / (1 - 2 * (d : ℝ) * r_h) : ℝ) : ℂ)) *
            ((shiftOpDim d N_x j)ᴴ - shiftOpDim d N_x j)) m m = 0 :=
        Finset.sum_eq_zero fun j _ => by
          simp only [Matrix.diagonal_mul, Matrix.sub_apply, conjTranspose_apply, hdiag_zero j,
            star_zero, sub_self, mul_zero]
      simp only [advectionLikeOpMD, Matrix.add_apply, Matrix.sum_apply, hsum0, add_zero,
        Matrix.one_apply_eq]
  refine ⟨fun ⟨a, m⟩ ⟨b, n⟩ => ?_, fun m => ?_⟩
  · cases a <;> cases b <;>
      simp [(hAhat_entry m n).1, (hAhat_entry n m).1]
  · simp [(hAhat_entry m m).2 rfl]

/-- **`N^{2/d}` Time-Step Scaling Identity** (Section III, `main.tex:305`):
for `N = N_x ^ d` with `d ≥ 1` and `N_x ≥ 1`, `(N : ℝ) ^ (2 / (d : ℝ)) = (N_x : ℝ) ^ 2`. -/
theorem grid_rpow_two_div_dim {d N_x : ℕ} (hd : 0 < d) :
    ((N_x ^ d : ℕ) : ℝ) ^ (2 / (d : ℝ)) = (N_x : ℝ) ^ 2 := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Nat.cast_pow, ← Real.rpow_natCast (N_x : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg N_x),
    mul_div_cancel₀ _ hdne, Real.rpow_two]

/-- **Classical vs. Quantum Polynomial Speedup Exponent Ratio** (Section III, `main.tex:309`):
1. `N * N^{2/d} = N^{(2 + d) / d}` for `N > 0`, `d ≥ 1`;
2. The quantum exponent `2 / d` reduces the classical exponent `(2 + d) / d` by the exact
   factor `2 / (2 + d)`. -/
theorem quantum_vs_classical_exponent_ratio {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) :
    N * N ^ (2 / (d : ℝ)) = N ^ ((2 + (d : ℝ)) / (d : ℝ)) ∧
      (2 / (d : ℝ)) / ((2 + (d : ℝ)) / (d : ℝ)) = 2 / (2 + (d : ℝ)) := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨?_, ?_⟩
  · conv_lhs => enter [1]; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1
    field_simp [hdne]
    ring
  · field_simp [hdne]

/-- **Two-Qubit Gate Complexity Scaling** (Section III, `main.tex:304–308`):
combining `N_T ≤ c * T * N_x² / ε` time steps with per-step Hamiltonian simulation cost
`s * ‖H‖_max * θ = (1 + 2 d) * 1 * (π / 2)` gives total gate bound
`≤ (3 π / 2) * c * (T * N^{2/d} * d / ε)` for `d ≥ 1` and `N = N_x ^ d`. -/
theorem twoQubitGate_complexity_bound {d N_x : ℕ} (hd : 1 ≤ d)
    {T ε c N_T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hε : 0 < ε)
    (hNT : N_T ≤ c * T * (N_x : ℝ) ^ 2 / ε) :
    N_T * ((1 + 2 * (d : ℝ)) * 1 * (Real.pi / 2)) ≤
      ((3 * Real.pi / 2) * c) * (T * ((N_x ^ d : ℕ) : ℝ) ^ (2 / (d : ℝ)) * (d : ℝ) / ε) := by
  rw [grid_rpow_two_div_dim (by omega : 0 < d)]
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have h12 : 1 + 2 * (d : ℝ) ≤ 3 * (d : ℝ) := by linarith
  have hstep_pos : 0 ≤ (1 + 2 * (d : ℝ)) * 1 * (Real.pi / 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hNT hstep_pos
  have h2 : c * T * (N_x : ℝ) ^ 2 / ε * ((1 + 2 * (d : ℝ)) * 1 * (Real.pi / 2)) ≤
      c * T * (N_x : ℝ) ^ 2 / ε * (3 * (d : ℝ) * (Real.pi / 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [Real.pi_pos]
  calc
    N_T * ((1 + 2 * (d : ℝ)) * 1 * (Real.pi / 2))
        ≤ c * T * (N_x : ℝ) ^ 2 / ε * (3 * (d : ℝ) * (Real.pi / 2)) := h1.trans h2
    _ = ((3 * Real.pi / 2) * c) * (T * (N_x : ℝ) ^ 2 * (d : ℝ) / ε) := by ring

/-- **Expected Attempts for a Successful Run** (Section III, `main.tex:304`):
with cumulative success probability `p = ‖φ(T)‖² / ‖φ(0)‖²`, the expected number of trials `1 / p`
equals `‖φ(0)‖² / ‖φ(T)‖²`. -/
theorem expected_attempts_eq {norm0 normT : ℝ} :
    (normT ^ 2 / norm0 ^ 2)⁻¹ = norm0 ^ 2 / normT ^ 2 :=
  inv_div _ _

end ComplexityAnalysis

end Papers.arxiv_2410_07909
