/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyu Zou, Ting Li, Jiandong Zhu,
   "Synchronization of High-Dimensional Linear Networks over Finite Fields", arXiv:2405.07558,
   https://arxiv.org/abs/2405.07558. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07558.GeneralSync
public import Papers.arxiv_2405_07558.InvariantSync

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Numerical Examples and Consensus Counterexamples

This module formalizes the three numerical examples from Section 4 of Zou, Li, and Zhu
(`arXiv:2405.07558`), together with explicit finite-field witnesses illustrating the omitted
nilpotent and zero-dimensional cases in the consensus criteria:

1. **Example 1 (`ex1`)**: a $2$-dimensional network with $n = 3$ agents over $\mathbb{F}_5$ whose
   synchronization subspace $\mathbb{S}$ is $A$-invariant with common block row sum
   $A_1 = \begin{bmatrix} 3 & 3 \\ 4 & 1 \end{bmatrix}$, $P_{A_1}(\lambda) = \lambda^2 + \lambda
   + 1$, and $P_A(\lambda) = \lambda^4 (\lambda^2 + \lambda + 1)$, achieving synchronization
   (`ex1_synchronization`).
2. **Example 2 (`ex2`)**: a $3$-dimensional network with $n = 3$ agents over $\mathbb{F}_3$ whose
   synchronization subspace $\mathbb{S}$ is not $A$-invariant (`ex2_not_isSyncInvariant`), with
   $\dim(\mathbb{W}_1) = 2$, restricted matrix $Q = \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix}$,
   $P_Q(\lambda) = \lambda^2 + 1$, and $P_A(\lambda) = \lambda^7 (\lambda^2 + 1)$, achieving
   synchronization (`ex2_synchronization`) and entering a $4$-cycle from $x(0)$ at $t = 7$
   (`ex2_trajectory_cycle`).
3. **Example 3 (`ex3`)**: a $3$-dimensional network with $n = 3$ agents over $\mathbb{F}_5$ with
   $\dim(\mathbb{W}_1) = 2$, $Q = I_2$, $\mu_{\mathbb{F}_5, Q}(\lambda) = \lambda - 1$, and
   $P_A(\lambda) = \lambda^7 (\lambda - 1)^2$, achieving consensus (`ex3_consensus`) and reaching
   the fixed point $\mathbf{1}_3 \otimes [4, 1, 0]^{\mathrm{T}}$ from $x(0)$ at $t = 6$
   (`ex3_trajectory_consensus`).
4. **Consensus counterexamples**: explicit $\mathbb{F}_2$ networks with $n = 2, m = 1$ showing that
   the unconditioned consensus equivalences fail both when $d = 1$ with $Q = 0$
   (`generalConsensus_nilpotent_counterexample`) and when $d = 0$ with $\mathbb{W} = \{0\}$
   (`generalConsensus_dim_zero_counterexample`).

## Main declarations

- `Papers.arxiv_2405_07558.instFactNatPrimeFive`: primality fact instance for $\mathbb{F}_5$.
- `Papers.arxiv_2405_07558.ex1Flat`, `Papers.arxiv_2405_07558.ex1Matrix`,
  `Papers.arxiv_2405_07558.ex1Block`, `Papers.arxiv_2405_07558.ex1_synchronization`
- `Papers.arxiv_2405_07558.ex2Flat`, `Papers.arxiv_2405_07558.ex2Matrix`,
  `Papers.arxiv_2405_07558.ex2Q`, `Papers.arxiv_2405_07558.ex2_not_isSyncInvariant`,
  `Papers.arxiv_2405_07558.ex2_synchronization`, `Papers.arxiv_2405_07558.ex2InitVec`,
  `Papers.arxiv_2405_07558.ex2Cyc0`, `Papers.arxiv_2405_07558.ex2Cyc1`,
  `Papers.arxiv_2405_07558.ex2Cyc2`, `Papers.arxiv_2405_07558.ex2Cyc3`,
  `Papers.arxiv_2405_07558.ex2_trajectory_cycle`
- `Papers.arxiv_2405_07558.ex3Flat`, `Papers.arxiv_2405_07558.ex3Matrix`,
  `Papers.arxiv_2405_07558.ex3W1Basis`, `Papers.arxiv_2405_07558.ex3_consensus`,
  `Papers.arxiv_2405_07558.ex3InitVec`, `Papers.arxiv_2405_07558.ex3TargetVec`,
  `Papers.arxiv_2405_07558.ex3_trajectory_consensus`
- `Papers.arxiv_2405_07558.generalConsensus_nilpotent_counterexample`,
  `Papers.arxiv_2405_07558.shearNil2x1`,
  `Papers.arxiv_2405_07558.generalConsensus_dim_zero_counterexample`

## Source correspondence

Corresponds to `ArXiv2024.tex` (`arXiv:2405.07558`), Section 4:
- Example `\label{exa1}` & `\eqref{eg-1}`: `ex1Matrix`, `ex1Block`, `ex1_synchronization`.
- Example `\label{exa2}` & `\eqref{eg-2}`: `ex2Matrix`, `ex2Q`, `ex2_not_isSyncInvariant`,
  `ex2_synchronization`, `ex2_trajectory_cycle`.
- Example `\label{exa3}` & `\eqref{eg-3}`: `ex3Matrix`, `ex3_consensus`,
  `ex3_trajectory_consensus`.
- Errata counterexamples for Corollary `\label{coro3.1}`:
  `generalConsensus_nilpotent_counterexample`, `generalConsensus_dim_zero_counterexample`.

## Formalization Notes

None beyond the consensus counterexamples documented in `InvariantSync`, `GeneralSync`, and
`README.md#formalization-notes`.
-/

@[expose] public section

open Module Polynomial Matrix

namespace Papers.arxiv_2405_07558

/-- Primality instance `Fact (Nat.Prime 5)` for the prime field
$\mathbb{F}_5 = \mathrm{ZMod}\ 5$. -/
instance instFactNatPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma charpoly_eq_X_pow_mul_of_conj_fromBlocks {p d k : ℕ} [Fact (Nat.Prime p)]
    {A : Matrix (Fin (d + k)) (Fin (d + k)) (ZMod p)}
    (T Tinv : Matrix (Fin (d + k)) (Fin (d + k)) (ZMod p))
    (Q : Matrix (Fin d) (Fin d) (ZMod p))
    (B12 : Matrix (Fin d) (Fin k) (ZMod p))
    (B22 : Matrix (Fin k) (Fin k) (ZMod p))
    (hTT : T * Tinv = 1) (hT'T : Tinv * T = 1)
    (hconj : Tinv * A * T =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Q B12 0 B22))
    (hB22 : B22 ^ k = 0) :
    A.charpoly = Polynomial.X ^ k * Q.charpoly := by
  let u : (Matrix (Fin (d + k)) (Fin (d + k)) (ZMod p))ˣ := ⟨Tinv, T, hT'T, hTT⟩
  have hinv : (u : Matrix (Fin (d + k)) (Fin (d + k)) (ZMod p))⁻¹ = T :=
    Matrix.inv_eq_right_inv hT'T
  have hnil : IsNilpotent B22 := ⟨k, hB22⟩
  have hB22_char : B22.charpoly = Polynomial.X ^ k :=
    ((nilpotent_tfae_zmod B22).out 3 2).mp hnil
  have huc := Matrix.charpoly_units_conj u A
  change (Tinv * A * (u : Matrix _ _ (ZMod p))⁻¹).charpoly = A.charpoly at huc
  rw [hinv, hconj, Matrix.charpoly_reindex finSumFinEquiv, Matrix.charpoly_fromBlocks_zero₂₁,
    hB22_char, mul_comm] at huc
  exact huc.symm

/-! ### 1. Example 1 ($m = 2, n = 3, p = 5$, $A$-invariant synchronization subspace) -/

section Example1

/-- The flattened $6 \times 6$ network matrix over $\mathbb{F}_5$ in Example 1. -/
def ex1Flat : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  !![4, 3, 4, 1, 0, 4;
     3, 3, 2, 2, 4, 1;
     4, 0, 4, 2, 0, 1;
     1, 3, 2, 4, 1, 4;
     4, 3, 4, 0, 0, 0;
     1, 3, 2, 4, 1, 4]

/-- The $6 \times 6$ network matrix over $\mathbb{F}_5$ for $n = 3$ agents of dimension $m = 2$. -/
noncomputable def ex1Matrix : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) (ZMod 5) :=
  (flatMatrixEquiv (ZMod 5) 3 2).symm ex1Flat

/-- Definitional expansion of `ex1Matrix`. -/
theorem ex1Matrix_def :
    ex1Matrix = (flatMatrixEquiv (ZMod 5) 3 2).symm ex1Flat := rfl

/-- The common $2 \times 2$ agent block row sum $\begin{bmatrix} 3 & 3 \\ 4 & 1 \end{bmatrix}$ over
$\mathbb{F}_5$. -/
def ex1Block : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  !![3, 3; 4, 1]

/-- Definitional expansion of `ex1Block`. -/
theorem ex1Block_def : ex1Block = !![3, 3; 4, 1] := rfl

private lemma ex1Matrix_entry (a b : Fin 3 × Fin 2) :
    ex1Matrix a b = ex1Flat (finProdFinEquiv a) (finProdFinEquiv b) := by
  rw [ex1Matrix_def, flatMatrixEquiv_def]
  rfl

private lemma ex1_rowBlockSum (i : Fin 3) : rowBlockSum ex1Matrix i = ex1Block := by
  ext r c
  rw [rowBlockSum_apply]
  simp_rw [ex1Matrix_entry]
  fin_cases i <;> fin_cases r <;> fin_cases c <;> decide +kernel

private lemma ex1_isSyncInvariant : IsSyncInvariant 3 2 ex1Matrix := by
  rw [isSyncInvariant_iff_rowBlockSum_eq]
  intro i j
  rw [ex1_rowBlockSum i, ex1_rowBlockSum j]

private lemma ex1Block_charpoly :
    ex1Block.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two]
  have htr : ex1Block.trace = 4 := by decide +kernel
  have hdet : ex1Block.det = 1 := by decide +kernel
  rw [htr, hdet, show (4 : ZMod 5) = -1 from rfl, map_neg, map_one]
  ring

private def ex1T : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     1, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 1]

private def ex1Tinv : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     4, 0, 1, 0, 0, 0;
     0, 4, 0, 1, 0, 0;
     4, 0, 0, 0, 1, 0;
     0, 4, 0, 0, 0, 1]

private def ex1B12 : Matrix (Fin 2) (Fin 4) (ZMod 5) :=
  !![4, 1, 0, 4;
     2, 2, 4, 1]

private def ex1B22 : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![0, 1, 0, 2;
     0, 2, 2, 3;
     0, 4, 0, 1;
     0, 2, 2, 3]

/-- Complete verification of Example 1: all block row sums equal `ex1Block`,
$P_{A_1}(\lambda) = \lambda^2 + \lambda + 1$, $P_A(\lambda) = \lambda^4(\lambda^2 + \lambda + 1)$,
and `ex1Matrix` achieves synchronization. -/
theorem ex1_synchronization :
    (∀ i : Fin 3, rowBlockSum ex1Matrix i = ex1Block) ∧
      ex1Block.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
      ex1Matrix.charpoly = Polynomial.X ^ 4 * (Polynomial.X ^ 2 + Polynomial.X + 1) ∧
      AchievesSynchronization 3 2 ex1Matrix := by
  have hchar : ex1Matrix.charpoly = Polynomial.X ^ 4 * ex1Block.charpoly := by
    rw [← charpoly_flatMatrixEquiv (ZMod 5) 3 2 ex1Matrix, ex1Matrix_def,
      AlgEquiv.apply_symm_apply]
    refine charpoly_eq_X_pow_mul_of_conj_fromBlocks (d := 2) (k := 4)
      ex1T ex1Tinv ex1Block ex1B12 ex1B22 ?_ ?_ ?_ ?_
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hsync : AchievesSynchronization 3 2 ex1Matrix := by
    rw [synchronization_iff_charpoly_of_isSyncInvariant 3 2 ex1Matrix ex1_isSyncInvariant,
      ex1_rowBlockSum 0]
    exact hchar
  rw [ex1Block_charpoly] at hchar
  exact ⟨ex1_rowBlockSum, ex1Block_charpoly, hchar, hsync⟩

end Example1

/-! ### 2. Example 2 ($m = 3, n = 3, p = 3$, non-invariant $\mathbb{S}$) -/

section Example2

/-- The flattened $9 \times 9$ network matrix over $\mathbb{F}_3$ in Example 2. -/
def ex2Flat : Matrix (Fin 9) (Fin 9) (ZMod 3) :=
  !![0, 0, 1, 0, 0, 1, 2, 0, 2;
     0, 2, 0, 1, 1, 0, 0, 2, 1;
     1, 0, 1, 2, 0, 2, 1, 0, 1;
     2, 2, 0, 1, 1, 0, 1, 2, 2;
     1, 0, 0, 0, 1, 0, 1, 2, 0;
     0, 2, 2, 0, 1, 0, 0, 2, 0;
     0, 1, 1, 0, 2, 0, 0, 1, 2;
     0, 1, 0, 0, 0, 0, 0, 0, 2;
     2, 1, 0, 1, 2, 2, 2, 1, 1]

/-- The $9 \times 9$ network matrix over $\mathbb{F}_3$ for $n = 3$ agents of dimension $m = 3$. -/
noncomputable def ex2Matrix : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (ZMod 3) :=
  (flatMatrixEquiv (ZMod 3) 3 3).symm ex2Flat

/-- Definitional expansion of `ex2Matrix`. -/
theorem ex2Matrix_def :
    ex2Matrix = (flatMatrixEquiv (ZMod 3) 3 3).symm ex2Flat := rfl

/-- The $2 \times 2$ restricted matrix $Q = \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix}$ over
$\mathbb{F}_3$. -/
def ex2Q : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  !![1, 1; 1, 2]

/-- Definitional expansion of `ex2Q`. -/
theorem ex2Q_def : ex2Q = !![1, 1; 1, 2] := rfl

private lemma ex2Matrix_entry (a b : Fin 3 × Fin 3) :
    ex2Matrix a b = ex2Flat (finProdFinEquiv a) (finProdFinEquiv b) := by
  rw [ex2Matrix_def, flatMatrixEquiv_def]
  rfl

/-- The synchronization subspace $\mathbb{S}$ of `ex2Matrix` is not $A$-invariant. -/
theorem ex2_not_isSyncInvariant : ¬ IsSyncInvariant 3 3 ex2Matrix := by
  rw [isSyncInvariant_iff_rowBlockSum_eq]
  push Not
  refine ⟨0, 1, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 3) ↦ M 0 0) heq
  rw [rowBlockSum_apply, rowBlockSum_apply] at h00
  simp_rw [ex2Matrix_entry] at h00
  revert h00
  decide +kernel

private def ex2BasisVec : Fin 2 → Fin 3 → ZMod 3
  | 0 => ![1, 2, 0]
  | 1 => ![1, 0, 1]

private lemma ex2BasisVec_mem (j : Fin 2) : ex2BasisVec j ∈ w1Submodule ex2Matrix := by
  rw [mem_w1Submodule_iff]
  intro i t
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, rowBlockSum_apply]
  simp_rw [ex2Matrix_entry]
  fin_cases j <;> fin_cases i <;> fin_cases t <;> fin_cases r <;> decide +kernel

private lemma ex2_diff_row1_apply (r c : Fin 3) :
    (rowBlockSum ex2Matrix 1 - rowBlockSum ex2Matrix 0) r c =
      (!![(2 : ZMod 3), 2, 1; 1, 1, 2; 2, 2, 1] : Matrix (Fin 3) (Fin 3) (ZMod 3)) r c := by
  rw [Matrix.sub_apply, rowBlockSum_apply, rowBlockSum_apply]
  simp_rw [ex2Matrix_entry]
  fin_cases r <;> fin_cases c <;> decide +kernel

private noncomputable def ex2W1Basis : Basis (Fin 2) (ZMod 3) (w1Submodule ex2Matrix) :=
  Basis.mk
    (v := fun j : Fin 2 ↦ (⟨ex2BasisVec j, ex2BasisVec_mem j⟩ : w1Submodule ex2Matrix))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h1 := congrArg (fun w : w1Submodule ex2Matrix ↦ (w : Fin 3 → ZMod 3) 1) hc
      have h2 := congrArg (fun w : w1Submodule ex2Matrix ↦ (w : Fin 3 → ZMod 3) 2) hc
      simp only [Submodule.coe_zero, Pi.zero_apply, Fin.sum_univ_two, ex2BasisVec] at h1 h2
      fin_cases j
      · have h1' : c 0 = 0 ∨ (2 : ZMod 3) = 0 := by simpa using h1
        rcases h1' with h0 | h20
        · exact h0
        · exact absurd h20 (by decide)
      · simpa using h2)
    (by
      rintro ⟨α, hα⟩ -
      have hrel : ((rowBlockSum ex2Matrix 1 - rowBlockSum ex2Matrix 0) *
          (rowBlockSum ex2Matrix 0) ^ (0 : Fin 3).val) *ᵥ α = 0 :=
        (mem_w1Submodule_iff ex2Matrix α).mp hα 1 0
      simp only [Fin.val_zero, pow_zero, mul_one] at hrel
      have hrow1 := congrFun hrel 1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_three,
        ex2_diff_row1_apply] at hrow1
      have h3 : (3 : ZMod 3) = 0 := by decide
      have hα0 : α 0 = 2 * α 1 + α 2 := by
        have h' : (1 : ZMod 3) * α 0 + 1 * α 1 + 2 * α 2 = 0 := by simpa using hrow1
        linear_combination h' - α 1 * h3 - α 2 * h3
      have hspan : (2 * α 1) • (⟨ex2BasisVec 0, ex2BasisVec_mem 0⟩ : w1Submodule ex2Matrix) +
          (α 2) • ⟨ex2BasisVec 1, ex2BasisVec_mem 1⟩ = ⟨α, hα⟩ := by
        ext r
        fin_cases r
        · simp [ex2BasisVec, hα0]
        · simp [ex2BasisVec]
          linear_combination α 1 * h3
        · simp [ex2BasisVec]
      rw [← hspan]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

private def ex2T : Matrix (Fin 9) (Fin 9) (ZMod 3) :=
  !![1, 1, 0, 0, 0, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 0, 0, 0;
     2, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 1, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 1, 0, 0;
     2, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 1]

private def ex2Tinv : Matrix (Fin 9) (Fin 9) (ZMod 3) :=
  !![0, 2, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, 0, 0;
     2, 2, 1, 0, 0, 0, 0, 0, 0;
     2, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 2, 0, 0, 1, 0, 0, 0, 0;
     2, 2, 0, 0, 0, 1, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 2, 0, 0, 0, 0, 0, 1, 0;
     2, 2, 0, 0, 0, 0, 0, 0, 1]

private def ex2B12 : Matrix (Fin 2) (Fin 7) (ZMod 3) :=
  !![0, 2, 2, 0, 0, 1, 2;
     1, 1, 1, 1, 2, 2, 0]

private def ex2B22 : Matrix (Fin 7) (Fin 7) (ZMod 3) :=
  !![0, 1, 2, 1, 2, 1, 1;
     2, 1, 1, 2, 2, 2, 0;
     0, 2, 0, 0, 1, 0, 2;
     1, 2, 0, 2, 1, 0, 0;
     0, 0, 2, 2, 1, 1, 0;
     0, 2, 2, 0, 0, 1, 1;
     2, 0, 1, 1, 0, 2, 1]

/-- Complete verification of Example 2: $\dim(\mathbb{W}_1) = 2$, $P_Q(\lambda) = \lambda^2 + 1$,
$P_A(\lambda) = \lambda^7(\lambda^2 + 1)$, and `ex2Matrix` achieves synchronization. -/
theorem ex2_synchronization :
    Module.finrank (ZMod 3) (w1Submodule ex2Matrix) = 2 ∧
      ex2Q.charpoly = Polynomial.X ^ 2 + 1 ∧
      ex2Matrix.charpoly = Polynomial.X ^ 7 * (Polynomial.X ^ 2 + 1) ∧
      AchievesSynchronization 3 3 ex2Matrix := by
  have hdim : Module.finrank (ZMod 3) (w1Submodule ex2Matrix) = 2 := by
    rw [Module.finrank_eq_card_basis ex2W1Basis, Fintype.card_fin]
  have hq_eq : qMatrix ex2W1Basis = ex2Q := by
    refine qMatrix_eq_of_rowBlockSum_mulVec ex2W1Basis ex2Q fun j ↦ ?_
    ext r
    simp only [Matrix.mulVec, dotProduct, rowBlockSum_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ex2W1Basis, Basis.coe_mk]
    simp_rw [ex2Matrix_entry]
    fin_cases j <;> fin_cases r <;> decide +kernel
  have hQ_char : ex2Q.charpoly = Polynomial.X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two]
    have htr : ex2Q.trace = 0 := by decide +kernel
    have hdet : ex2Q.det = 1 := by decide +kernel
    rw [htr, hdet]
    simp
  have hchar : ex2Matrix.charpoly = Polynomial.X ^ 7 * ex2Q.charpoly := by
    rw [← charpoly_flatMatrixEquiv (ZMod 3) 3 3 ex2Matrix, ex2Matrix_def,
      AlgEquiv.apply_symm_apply]
    refine charpoly_eq_X_pow_mul_of_conj_fromBlocks (d := 2) (k := 7)
      ex2T ex2Tinv ex2Q ex2B12 ex2B22 ?_ ?_ ?_ ?_
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hsync : AchievesSynchronization 3 3 ex2Matrix := by
    rw [synchronization_iff_charpoly 3 3 ex2Matrix ex2W1Basis, hq_eq]
    exact hchar
  rw [hQ_char] at hchar
  exact ⟨hdim, hQ_char, hchar, hsync⟩

/-- Initial state $x(0) = [1, 2, 2, 1, 0, 2, 0, 1, 2]^T$ in Example 2. -/
def ex2InitVec : Fin 9 → ZMod 3 :=
  ![1, 2, 2, 1, 0, 2, 0, 1, 2]

/-- First cycle vertex $[2, 0, 2, 2, 0, 2, 2, 0, 2]^T$ in Example 2. -/
def ex2Cyc0 : Fin 9 → ZMod 3 :=
  ![2, 0, 2, 2, 0, 2, 2, 0, 2]

/-- Second cycle vertex $[0, 1, 1, 0, 1, 1, 0, 1, 1]^T$ in Example 2. -/
def ex2Cyc1 : Fin 9 → ZMod 3 :=
  ![0, 1, 1, 0, 1, 1, 0, 1, 1]

/-- Third cycle vertex $[1, 0, 1, 1, 0, 1, 1, 0, 1]^T$ in Example 2. -/
def ex2Cyc2 : Fin 9 → ZMod 3 :=
  ![1, 0, 1, 1, 0, 1, 1, 0, 1]

/-- Fourth cycle vertex $[0, 2, 2, 0, 2, 2, 0, 2, 2]^T$ in Example 2. -/
def ex2Cyc3 : Fin 9 → ZMod 3 :=
  ![0, 2, 2, 0, 2, 2, 0, 2, 2]

/-- Trajectory verification for Example 2: starting from $x(0) = [1, 2, 2, 1, 0, 2, 0, 1, 2]^T$,
the state enters the synchronized $4$-cycle at $t = 7$. -/
theorem ex2_trajectory_cycle :
    (ex2Flat ^ 7) *ᵥ ex2InitVec = ex2Cyc0 ∧
      ex2Flat *ᵥ ex2Cyc0 = ex2Cyc1 ∧
      ex2Flat *ᵥ ex2Cyc1 = ex2Cyc2 ∧
      ex2Flat *ᵥ ex2Cyc2 = ex2Cyc3 ∧
      ex2Flat *ᵥ ex2Cyc3 = ex2Cyc0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Example2

/-! ### 3. Example 3 ($m = 3, n = 3, p = 5$, non-invariant $\mathbb{S}$) -/

section Example3

/-- The flattened $9 \times 9$ network matrix over $\mathbb{F}_5$ in Example 3. -/
def ex3Flat : Matrix (Fin 9) (Fin 9) (ZMod 5) :=
  !![1, 2, 0, 4, 3, 0, 3, 2, 0;
     3, 1, 3, 4, 4, 0, 3, 1, 2;
     0, 0, 1, 1, 0, 4, 4, 0, 1;
     3, 3, 0, 2, 2, 0, 0, 4, 0;
     2, 0, 3, 0, 0, 0, 2, 0, 2;
     4, 4, 1, 3, 1, 0, 2, 4, 0;
     2, 0, 0, 3, 0, 0, 2, 1, 0;
     4, 0, 0, 1, 0, 0, 4, 0, 0;
     2, 2, 1, 4, 3, 0, 1, 2, 0]

/-- The $9 \times 9$ network matrix over $\mathbb{F}_5$ for $n = 3$ agents of dimension $m = 3$. -/
noncomputable def ex3Matrix : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (ZMod 5) :=
  (flatMatrixEquiv (ZMod 5) 3 3).symm ex3Flat

/-- Definitional expansion of `ex3Matrix`. -/
theorem ex3Matrix_def :
    ex3Matrix = (flatMatrixEquiv (ZMod 5) 3 3).symm ex3Flat := rfl

private lemma ex3Matrix_entry (a b : Fin 3 × Fin 3) :
    ex3Matrix a b = ex3Flat (finProdFinEquiv a) (finProdFinEquiv b) := by
  rw [ex3Matrix_def, flatMatrixEquiv_def]
  rfl

/-- Basis vectors of $\mathbb{W}_1$ in Example 3. -/
def ex3BasisVec : Fin 2 → Fin 3 → ZMod 5
  | 0 => ![4, 1, 0]
  | 1 => ![0, 0, 1]

/-- Membership of `ex3BasisVec j` in `w1Submodule ex3Matrix`. -/
theorem ex3BasisVec_mem (j : Fin 2) : ex3BasisVec j ∈ w1Submodule ex3Matrix := by
  rw [mem_w1Submodule_iff]
  intro i t
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, rowBlockSum_apply]
  simp_rw [ex3Matrix_entry]
  fin_cases j <;> fin_cases i <;> fin_cases t <;> fin_cases r <;> decide +kernel

private lemma ex3_diff_row0_apply (r c : Fin 3) :
    (rowBlockSum ex3Matrix 1 - rowBlockSum ex3Matrix 0) r c =
      (!![(2 : ZMod 5), 2, 0; 4, 4, 0; 4, 4, 0] : Matrix (Fin 3) (Fin 3) (ZMod 5)) r c := by
  rw [Matrix.sub_apply, rowBlockSum_apply, rowBlockSum_apply]
  simp_rw [ex3Matrix_entry]
  fin_cases r <;> fin_cases c <;> decide +kernel

/-- Explicit basis $\{[4, 1, 0]^T, [0, 0, 1]^T\}$ of $\mathbb{W}_1$ in Example 3. -/
noncomputable def ex3W1Basis : Basis (Fin 2) (ZMod 5) (w1Submodule ex3Matrix) :=
  Basis.mk
    (v := fun j : Fin 2 ↦ (⟨ex3BasisVec j, ex3BasisVec_mem j⟩ : w1Submodule ex3Matrix))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h1 := congrArg (fun w : w1Submodule ex3Matrix ↦ (w : Fin 3 → ZMod 5) 1) hc
      have h2 := congrArg (fun w : w1Submodule ex3Matrix ↦ (w : Fin 3 → ZMod 5) 2) hc
      simp only [Submodule.coe_zero, Pi.zero_apply, Fin.sum_univ_two, ex3BasisVec] at h1 h2
      fin_cases j
      · simpa using h1
      · simpa using h2)
    (by
      rintro ⟨α, hα⟩ -
      have hrel : ((rowBlockSum ex3Matrix 1 - rowBlockSum ex3Matrix 0) *
          (rowBlockSum ex3Matrix 0) ^ (0 : Fin 3).val) *ᵥ α = 0 :=
        (mem_w1Submodule_iff ex3Matrix α).mp hα 1 0
      simp only [Fin.val_zero, pow_zero, mul_one] at hrel
      have hrow0 := congrFun hrel 0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_three,
        ex3_diff_row0_apply] at hrow0
      have h5 : (5 : ZMod 5) = 0 := by decide
      have hα0 : α 0 = 4 * α 1 := by
        have h' : (2 : ZMod 5) * α 0 + 2 * α 1 + 0 * α 2 = 0 := by simpa using hrow0
        linear_combination 3 * h' - α 0 * h5 - 2 * α 1 * h5
      have hspan : (α 1) • (⟨ex3BasisVec 0, ex3BasisVec_mem 0⟩ : w1Submodule ex3Matrix) +
          (α 2) • ⟨ex3BasisVec 1, ex3BasisVec_mem 1⟩ = ⟨α, hα⟩ := by
        ext r
        fin_cases r
        · simp [ex3BasisVec, hα0]
          ring
        · simp [ex3BasisVec]
        · simp [ex3BasisVec]
      rw [← hspan]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

private def ex3T : Matrix (Fin 9) (Fin 9) (ZMod 5) :=
  !![4, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     4, 0, 0, 1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 1, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 1]

private def ex3Tinv : Matrix (Fin 9) (Fin 9) (ZMod 5) :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 1, 0, 0, 0, 0, 0;
     0, 4, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 4, 0, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 1, 0, 0;
     0, 4, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 4, 0, 0, 0, 0, 0, 1]

private def ex3B12 : Matrix (Fin 2) (Fin 7) (ZMod 5) :=
  !![3, 4, 4, 0, 3, 1, 2;
     0, 1, 0, 4, 4, 0, 1]

private def ex3B22 : Matrix (Fin 7) (Fin 7) (ZMod 5) :=
  !![4, 3, 2, 0, 1, 3, 2;
     1, 1, 1, 0, 3, 0, 2;
     4, 1, 1, 0, 4, 4, 0;
     4, 2, 1, 1, 3, 4, 4;
     0, 2, 4, 0, 0, 2, 2;
     1, 2, 1, 0, 1, 4, 3;
     2, 3, 3, 1, 2, 2, 4]

/-- Complete verification of Example 3: $\dim(\mathbb{W}_1) = 2$, $Q = I_2$,
$\mu_{\mathbb{F}_5, Q}(\lambda) = \lambda - 1$, $P_A(\lambda) = \lambda^7(\lambda - 1)^2$, and
`ex3Matrix` achieves consensus. -/
theorem ex3_consensus :
    Module.finrank (ZMod 5) (w1Submodule ex3Matrix) = 2 ∧
      qMatrix ex3W1Basis = 1 ∧
      minpoly (ZMod 5) (qMatrix ex3W1Basis) = Polynomial.X - 1 ∧
      ex3Matrix.charpoly = Polynomial.X ^ 7 * (Polynomial.X - 1) ^ 2 ∧
      AchievesConsensus 3 3 ex3Matrix := by
  have hdim : Module.finrank (ZMod 5) (w1Submodule ex3Matrix) = 2 := by
    rw [Module.finrank_eq_card_basis ex3W1Basis, Fintype.card_fin]
  have hq_eq : qMatrix ex3W1Basis = 1 := by
    refine qMatrix_eq_of_rowBlockSum_mulVec ex3W1Basis 1 fun j ↦ ?_
    ext r
    simp only [Matrix.mulVec, dotProduct, rowBlockSum_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ex3W1Basis, Basis.coe_mk]
    simp_rw [ex3Matrix_entry]
    fin_cases j <;> fin_cases r <;> decide +kernel
  have hmin : minpoly (ZMod 5) (qMatrix ex3W1Basis) = Polynomial.X - 1 := by
    rw [hq_eq]
    exact minpoly.one (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5))
  have hchar :
      ex3Matrix.charpoly = Polynomial.X ^ 7 * (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)).charpoly := by
    rw [← charpoly_flatMatrixEquiv (ZMod 5) 3 3 ex3Matrix, ex3Matrix_def,
      AlgEquiv.apply_symm_apply]
    refine charpoly_eq_X_pow_mul_of_conj_fromBlocks (d := 2) (k := 7)
      ex3T ex3Tinv 1 ex3B12 ex3B22 ?_ ?_ ?_ ?_
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hchar' : ex3Matrix.charpoly = Polynomial.X ^ 7 * (Polynomial.X - 1) ^ 2 := by
    rw [hchar, Matrix.charpoly_one, Fintype.card_fin]
  have hnot_nil : ¬ IsNilpotent ex3Matrix := by
    intro hnil
    have hnil_flat : IsNilpotent (flatMatrixEquiv (ZMod 5) 3 3 ex3Matrix) :=
      hnil.map (flatMatrixEquiv (ZMod 5) 3 3).toAlgHom.toRingHom
    have hchar_nil : (flatMatrixEquiv (ZMod 5) 3 3 ex3Matrix).charpoly = Polynomial.X ^ 9 :=
      ((nilpotent_tfae_zmod (flatMatrixEquiv (ZMod 5) 3 3 ex3Matrix)).out 3 2).mp hnil_flat
    rw [charpoly_flatMatrixEquiv, hchar'] at hchar_nil
    have hev := congrArg (Polynomial.eval (1 : ZMod 5)) hchar_nil
    simp at hev
  have hcons : AchievesConsensus 3 3 ex3Matrix := by
    rw [consensus_iff_of_not_isNilpotent 3 3 ex3Matrix hnot_nil ex3W1Basis, hq_eq]
    refine ⟨hchar, ⟨0, by omega, ?_⟩⟩
    rw [pow_zero, one_mul]
    exact minpoly.one (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5))
  exact ⟨hdim, hq_eq, hmin, hchar', hcons⟩

/-- Initial state $x(0) = [3, 2, 4, 1, 4, 0, 2, 3, 1]^T$ in Example 3. -/
def ex3InitVec : Fin 9 → ZMod 5 :=
  ![3, 2, 4, 1, 4, 0, 2, 3, 1]

/-- Consensus fixed point $[4, 1, 0, 4, 1, 0, 4, 1, 0]^T$ in Example 3. -/
def ex3TargetVec : Fin 9 → ZMod 5 :=
  ![4, 1, 0, 4, 1, 0, 4, 1, 0]

/-- Trajectory verification for Example 3: starting from $x(0) = [3, 2, 4, 1, 4, 0, 2, 3, 1]^T$,
the state reaches the consensus fixed point $\mathbf{1}_3 \otimes [4, 1, 0]^T$ at $t = 6$ and
remains there for all $t \ge 6$. -/
theorem ex3_trajectory_consensus :
    ∀ t ≥ 6, (ex3Flat ^ t) *ᵥ ex3InitVec = ex3TargetVec := by
  have h6 : (ex3Flat ^ 6) *ᵥ ex3InitVec = ex3TargetVec := by decide +kernel
  have hfix : ex3Flat *ᵥ ex3TargetVec = ex3TargetVec := by decide +kernel
  intro t ht
  rw [← Nat.add_sub_cancel' ht]
  induction (t - 6) with
  | zero => simpa using h6
  | succ k ih =>
    rw [← add_assoc, add_comm (6 + k) 1, pow_add, pow_one, ← Matrix.mulVec_mulVec, ih, hfix]

end Example3

/-! ### 4. Consensus counterexamples for nilpotent and zero-dimensional invariant subspaces -/

section ConsensusCounterexamples

/-- Counterexample over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ with $n = 2, m = 1, A = 0$: here
$d = \dim(\mathbb{W}_1) = 1$, $Q = 0$, $P_A(\lambda) = \lambda^{2 - 1} P_Q(\lambda)$, and the
network achieves consensus, yet $\mu_{\mathbb{F}_2, Q}(\lambda) = \lambda \ne
\lambda^s(\lambda - 1)$ for every $s \le 0$. -/
theorem generalConsensus_nilpotent_counterexample :
    let A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) (ZMod 2) := 0
    ∃ (d : ℕ) (b : Basis (Fin d) (ZMod 2) (w1Submodule A)),
      d = 1 ∧
        AchievesConsensus 2 1 A ∧
        A.charpoly = Polynomial.X ^ (2 * 1 - d) * (qMatrix b).charpoly ∧
        ¬ ∃ s ≤ d - 1,
          minpoly (ZMod 2) (qMatrix b) = Polynomial.X ^ s * (Polynomial.X - 1) := by
  intro A
  have hw1 : w1Submodule A = ⊤ := by
    rw [eq_top_iff]
    intro α _
    rw [mem_w1Submodule_iff]
    intro i t
    ext r
    simp [A, rowBlockSum_def, couplingBlock_def]
  let b : Basis (Fin 1) (ZMod 2) (w1Submodule A) :=
    (Pi.basisFun (ZMod 2) (Fin 1)).map
      (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hw1.symm))
  have hq0 : qMatrix b = 0 := by
    refine qMatrix_eq_of_rowBlockSum_mulVec b 0 fun j ↦ ?_
    ext r
    rw [Matrix.mulVec, dotProduct]
    simp [A]
  have hcons : AchievesConsensus 2 1 A := by
    intro x₀
    refine ⟨0, 1, fun t ht ↦ ?_⟩
    have ht0 : t ≠ 0 := by omega
    simp only [A, zero_pow ht0, Matrix.zero_mulVec]
    rfl
  have hchar : A.charpoly = Polynomial.X ^ (2 * 1 - 1) * (qMatrix b).charpoly := by
    rw [hq0, ← charpoly_flatMatrixEquiv (ZMod 2) 2 1 A]
    have hAflat : flatMatrixEquiv (ZMod 2) 2 1 A = 0 := map_zero _
    rw [hAflat, Matrix.charpoly_zero, Matrix.charpoly_zero, Fintype.card_fin, Fintype.card_fin]
    norm_num
    ring
  refine ⟨1, b, rfl, hcons, hchar, fun ⟨s, hs, hmin⟩ ↦ ?_⟩
  have hs0 : s = 0 := by omega
  subst hs0
  rw [hq0, pow_zero, one_mul] at hmin
  have haev :
      Polynomial.aeval (0 : Matrix (Fin 1) (Fin 1) (ZMod 2))
        (Polynomial.X - 1 : (ZMod 2)[X]) = 0 := by
    rw [← hmin]
    exact minpoly.aeval _ _
  simp at haev

/-- Nilpotent $2 \times 2$ coupling matrix over $\mathbb{F}_2$ with trivial invariant subspace
$\mathbb{W}_1 = \{0\}$. -/
def shearNil2x1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) (ZMod 2) :=
  Matrix.of fun a b ↦ if a.1 = 1 ∧ b.1 = 0 then 1 else 0

/-- Counterexample over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ with $n = 2, m = 1$ and coupling matrix
$A = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$: here $\mathbb{W}_1 = \{0\}$ ($d = 0$) and the
network achieves consensus in $2$ steps, yet there is no $s \le d - 1$ with
$\mu_{\mathbb{F}_2, Q}(\lambda) = \lambda^s(\lambda - 1)$. -/
theorem generalConsensus_dim_zero_counterexample :
    ∃ (d : ℕ) (b : Basis (Fin d) (ZMod 2) (w1Submodule shearNil2x1)),
      d = 0 ∧
        AchievesConsensus 2 1 shearNil2x1 ∧
        shearNil2x1.charpoly =
          Polynomial.X ^ (2 * 1 - d) * (qMatrix b).charpoly ∧
        ¬ ∃ s ≤ d - 1,
          minpoly (ZMod 2) (qMatrix b) = Polynomial.X ^ s * (Polynomial.X - 1) := by
  have hw1 : w1Submodule shearNil2x1 = ⊥ := by
    rw [eq_bot_iff]
    intro α hα
    have hrel := (mem_w1Submodule_iff shearNil2x1 α).mp hα 1 0
    ext r
    fin_cases r
    have hpt := congrFun hrel 0
    simpa [shearNil2x1, Matrix.mulVec, dotProduct, rowBlockSum_apply] using hpt
  let e : (Fin 0 → ZMod 2) ≃ₗ[ZMod 2] w1Submodule shearNil2x1 :=
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      invFun := fun _ ↦ 0
      left_inv := fun f ↦ by ext i; exact Fin.elim0 i
      right_inv := fun ⟨x, hx⟩ ↦ by
        rw [hw1] at hx
        exact Subtype.ext ((Submodule.mem_bot (R := ZMod 2)).mp hx).symm }
  let b : Basis (Fin 0) (ZMod 2) (w1Submodule shearNil2x1) :=
    (Pi.basisFun (ZMod 2) (Fin 0)).map e
  have hsq : shearNil2x1 ^ 2 = 0 := by
    ext ⟨i, r⟩ ⟨j, c⟩
    fin_cases i <;> fin_cases r <;> fin_cases j <;> fin_cases c <;> decide
  have hcons : AchievesConsensus 2 1 shearNil2x1 := by
    intro x₀
    refine ⟨0, 2, fun t ht ↦ ?_⟩
    have hpow : shearNil2x1 ^ t = 0 := by
      rw [← Nat.add_sub_cancel' ht, pow_add, hsq, zero_mul]
    simp only [hpow, Matrix.zero_mulVec]
    rfl
  have hnil_flat : IsNilpotent (flatMatrixEquiv (ZMod 2) 2 1 shearNil2x1) :=
    ⟨2, by rw [← map_pow, hsq, map_zero]⟩
  have hchar : shearNil2x1.charpoly =
      Polynomial.X ^ (2 * 1 - 0) * (qMatrix b).charpoly := by
    have hchar_flat : (flatMatrixEquiv (ZMod 2) 2 1 shearNil2x1).charpoly = Polynomial.X ^ 2 :=
      ((nilpotent_tfae_zmod (flatMatrixEquiv (ZMod 2) 2 1 shearNil2x1)).out 3 2).mp hnil_flat
    rw [charpoly_flatMatrixEquiv] at hchar_flat
    rw [hchar_flat, Matrix.charpoly_isEmpty, mul_one]
  refine ⟨0, b, rfl, hcons, hchar, fun ⟨s, _, hmin⟩ ↦ ?_⟩
  have hdeg : (minpoly (ZMod 2) (qMatrix b)).natDegree = 0 := by
    have hdvd := minpoly.dvd (ZMod 2) (qMatrix b)
      (show Polynomial.aeval (qMatrix b) (1 : (ZMod 2)[X]) = 0 by
        ext i; exact Fin.elim0 i)
    exact Nat.eq_zero_of_le_zero (by simpa using Polynomial.natDegree_le_of_dvd hdvd one_ne_zero)
  have hdeg_rhs : (Polynomial.X ^ s * (Polynomial.X - 1 : (ZMod 2)[X])).natDegree = s + 1 := by
    have hmon1 : (Polynomial.X ^ s : (ZMod 2)[X]).Monic := Polynomial.monic_X_pow s
    have hmon2 : (Polynomial.X - 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_sub_C 1
    have hdeg2 : (Polynomial.X - 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    rw [hmon1.natDegree_mul hmon2, Polynomial.natDegree_X_pow, hdeg2]
  rw [hmin, hdeg_rhs] at hdeg
  omega

end ConsensusCounterexamples

end Papers.arxiv_2405_07558
