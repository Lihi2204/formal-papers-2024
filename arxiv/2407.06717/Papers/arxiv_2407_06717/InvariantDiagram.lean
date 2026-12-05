module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Acoustic axes conditions
   revised", arXiv:2407.06717 (v1), https://arxiv.org/abs/2407.06717. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06717.PolarizationAndEquiv

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Secular System, Levi-Civita Adjugate Contractions, and Complete Figure 2 Diagram

This module completes the tensorial and diagram-level equivalences for Yakov Itin,
*Acoustic axes conditions revised* (`arXiv:2407.06717v1`), under standard Lean axioms:

## Main declarations

- **Secular / eigenvalue system equivalence**: `det_smul_one_sub_eq_eval_charpoly`,
  `exists_eigenvector_iff_det_eq_zero`, and `exists_polarization_christoffel_iff_reduced`,
  connecting nontrivial wave polarizations to the secular determinant and its reduced shifted
  form.
- **Levi-Civita permutation contractions and adjugate invariants**:
  `leviCivita3_mul_eq_det`, `leviCivita3_contract_one`, `leviCivita3_contract_two`,
  `leviCivita3_contract_three`, `adjugate_apply_eq_leviCivita3`,
  `adjugate_apply_eq_leviCivita3_of_isSymm`, `adjugate_smul_one_sub_via_leviCivita3`,
  `adjoint_scalar_invariants_of_adjugate_zero`, and
  `adjoint_speedParam_and_discriminant_of_adjugate_zero`.
- **Unconstrained polarization and complete 9-box Figure 2 equivalence**:
  `polarization_exists_unit_iff_exists`, `isAcousticAxis_iff_polarization_unconstrained`,
  `isAcousticAxis_iff_exists_rank_le_one`, and `acousticAxis_nonSpherical_tfae`.
- **Oblique polarization recovery**: `polarization_oblique_sq` and
  `polarization_oblique_diag_sub`.

## Source correspondence

- Section 2 (`ac-ax4`–`ac-ax5` on lines 97–104; `ac-ax10`–`ac-ax12` and item (iii) on lines
  148–167).
- Section 3.1 (`ident01`–`ident03`, `adj-cond0`, `adj-cond`, `adj5`–`adj9`, and the discriminant
  sufficiency derivation on lines 286–346).
- Section 5.3 (Proposition 7 `min1-6aa` on lines 865–873).
- Section 6.2 (Figure 2 `equivalence-New1.jpg` on lines 940–948, all nine equivalence boxes).
- Section 6.3 (Computational Step (3) on line 1004).
-/

public section

namespace Papers.arxiv_2407_06717

open Matrix Polynomial

/-! ### 1. Secular Equation and Shifted Eigenvalue System -/

/-- Evaluating the characteristic polynomial of a $3 \times 3$ real matrix at $\lambda$ yields the
secular determinant $\det(\lambda \mathbf{I} - A)$. -/
theorem det_smul_one_sub_eq_eval_charpoly (A : Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) :
    (l • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = A.charpoly.eval l := by
  rw [Matrix.eval_charpoly]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The homogeneous wave-propagation system $(\lambda \mathbf{I} - A)\mathbf{U} = 0$ admits a
nontrivial polarization vector $\mathbf{U} \ne 0$ if and only if the secular equation
$\det(\lambda \mathbf{I} - A) = 0$ holds. -/
theorem exists_eigenvector_iff_det_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) :
    (∃ U : Fin 3 → ℝ, U ≠ 0 ∧ (l • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A) *ᵥ U = 0) ↔
      (l • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Equivalence of nontrivial polarization solutions between the full Christoffel eigenvalue
system $(\lambda \mathbf{I} - \Gamma)\mathbf{U} = 0$ and the reduced shifted system
$((\lambda - \gamma)\mathbf{I} - \mathbf{Y})\mathbf{U} = 0$. -/
theorem exists_polarization_christoffel_iff_reduced (Γ : Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) :
    (∃ U : Fin 3 → ℝ, U ≠ 0 ∧ (l • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Γ) *ᵥ U = 0) ↔
      (∃ U : Fin 3 → ℝ, U ≠ 0 ∧
        ((l - traceParam Γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - reducedChristoffel Γ) *ᵥ U = 0) := by
  have hmat :
      (l - traceParam Γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - reducedChristoffel Γ =
        l • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Γ := by
    rw [reducedChristoffel_eq, sub_smul]
    abel
  simp only [hmat]

/-! ### 2. 3D Levi-Civita Contractions and Tensorial Adjugate Identities -/

/-- Auxiliary matrix whose rows are the standard basis rows indexed by $(a, b, c)$, so its
determinant equals $\varepsilon_{abc}$. -/
private lemma det_basis_rows_eq_leviCivita3 (a b c : Fin 3) :
    (Matrix.of fun r k : Fin 3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) (![a, b, c] r) k).det =
      Matrix.leviCivita3 a b c := by
  rw [Matrix.det_fin_three_eq_leviCivita3]
  simp only [Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hi.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Product of two 3D Levi-Civita symbols as the $3 \times 3$ generalized Kronecker delta
determinant. -/
theorem leviCivita3_mul_eq_det (i i1 i2 j j1 j2 : Fin 3) :
    Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 =
      (Matrix.of fun r c : Fin 3 ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ) (![i, i1, i2] r) (![j, j1, j2] c)).det := by
  let E (a b c : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r k : Fin 3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) (![a, b, c] r) k
  have hgram :
      (Matrix.of fun r c : Fin 3 ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ) (![i, i1, i2] r) (![j, j1, j2] c)) =
        E i i1 i2 * (E j j1 j2)ᵀ := by
    ext r c
    simp only [E, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (![i, i1, i2] r)]
    · simp [eq_comm]
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, det_basis_rows_eq_leviCivita3,
    det_basis_rows_eq_leviCivita3]

/-- Single contraction of two 3D Levi-Civita symbols into Kronecker deltas:
$\sum_k \varepsilon_{i i_1 k} \varepsilon_{j j_1 k} =
\delta_{ij}\delta_{i_1 j_1} - \delta_{i j_1}\delta_{i_1 j}$. -/
theorem leviCivita3_contract_one (i i1 j j1 : Fin 3) :
    (∑ k : Fin 3, Matrix.leviCivita3 i i1 k * Matrix.leviCivita3 j j1 k) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) i1 j1 -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i1 j := by
  rw [Matrix.sum_leviCivita3_mul_leviCivita3]
  simp only [Matrix.one_apply]

/-- Double contraction of two 3D Levi-Civita symbols:
$\sum_{i_1, i_2} \varepsilon_{i i_1 i_2} \varepsilon_{j i_1 i_2} = 2 \delta_{ij}$. -/
theorem leviCivita3_contract_two (i j : Fin 3) :
    (∑ i1 : Fin 3, ∑ i2 : Fin 3, Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j i1 i2) =
      2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [Matrix.sum_sum_leviCivita3_mul_leviCivita3, Matrix.one_apply]
  split_ifs <;> ring

/-- Full triple contraction of two 3D Levi-Civita symbols:
$\sum_{i, i_1, i_2} \varepsilon_{i i_1 i_2} \varepsilon_{i i_1 i_2} = 6$. -/
theorem leviCivita3_contract_three :
    (∑ i : Fin 3, ∑ i1 : Fin 3, ∑ i2 : Fin 3,
      Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 i i1 i2) = 6 := by
  simpa only [sq] using Matrix.sum_sum_sum_leviCivita3_sq

/-- Tensorial expansion of the classical adjugate (transpose of the cofactor matrix) of an
arbitrary $3 \times 3$ real matrix in terms of `Matrix.leviCivita3`. -/
theorem adjugate_apply_eq_leviCivita3 (Z : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Z.adjugate i j =
      (1 / 2 : ℝ) * ∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
        Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 * Z j1 i1 * Z j2 i2 := by
  rw [← Matrix.cofactor3_apply, Matrix.cofactor3_apply_eq_leviCivita3]
  congr 1
  calc
    (∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ i1 : Fin 3, ∑ i2 : Fin 3,
        Matrix.leviCivita3 j j1 j2 * Matrix.leviCivita3 i i1 i2 * Z j1 i1 * Z j2 i2)
      = ∑ j1 : Fin 3, ∑ i1 : Fin 3, ∑ j2 : Fin 3, ∑ i2 : Fin 3,
          Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 * Z j1 i1 * Z j2 i2 := by
        refine Finset.sum_congr rfl fun j1 _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦
          Finset.sum_congr rfl fun i2 _ ↦ by ring
    _ = ∑ i1 : Fin 3, ∑ j1 : Fin 3, ∑ i2 : Fin 3, ∑ j2 : Fin 3,
          Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 * Z j1 i1 * Z j2 i2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_comm
    _ = ∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
          Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 * Z j1 i1 * Z j2 i2 := by
        refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_comm

/-- For a symmetric $3 \times 3$ matrix $Z$, the Levi-Civita expansion of `Z.adjugate` holds with
untransposed factors $Z_{i_1 j_1} Z_{i_2 j_2}$. -/
theorem adjugate_apply_eq_leviCivita3_of_isSymm {Z : Matrix (Fin 3) (Fin 3) ℝ} (hZ : Z.IsSymm)
    (i j : Fin 3) :
    Z.adjugate i j =
      (1 / 2 : ℝ) * ∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
        Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 * Z i1 j1 * Z i2 j2 := by
  rw [adjugate_apply_eq_leviCivita3]
  congr 1
  refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun i2 _ ↦
    Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ ?_
  have h1 : Z j1 i1 = Z i1 j1 := congrFun (congrFun hZ.eq i1) j1
  have h2 : Z j2 i2 = Z i2 j2 := congrFun (congrFun hZ.eq i2) j2
  rw [h1, h2]

/-- Tensorial Levi-Civita derivation of the general $3 \times 3$ shifted-adjugate expansion
$(\mathrm{adj}(r\mathbf{I} - Y))_{ij} =
r^2 \delta_{ij} - r(Y.\mathrm{trace}\,\delta_{ij} - Y_{ij}) + (\mathrm{adj}\,Y)_{ij}$. -/
theorem adjugate_smul_one_sub_via_leviCivita3 (Y : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ)
    (i j : Fin 3) :
    (r • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).adjugate i j =
      r ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
        r * (Y.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - Y i j) + Y.adjugate i j := by
  have hquad :
      (1 / 2 : ℝ) * ∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
          Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
            (1 : Matrix (Fin 3) (Fin 3) ℝ) j1 i1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) j2 i2 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have hsum :
        (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
            Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) j1 i1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) j2 i2) =
          ∑ i1 : Fin 3, ∑ i2 : Fin 3, Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j i1 i2 := by
      refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun i2 _ ↦ ?_
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single i2]
        · simp
        · intro j2 _ hj2; simp [Matrix.one_apply_ne hj2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j1 _ hj1
        exact Finset.sum_eq_zero fun j2 _ ↦ by simp [Matrix.one_apply_ne hj1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, leviCivita3_contract_two]
    ring
  have hlin1 :
      (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
          Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
            Y j1 i1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) j2 i2) =
        Y.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - Y i j := by
    have hstep1 :
        (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
            Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
              Y j1 i1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) j2 i2) =
          ∑ i1 : Fin 3, ∑ j1 : Fin 3,
            Y j1 i1 * ∑ i2 : Fin 3, Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 i2 := by
      refine Finset.sum_congr rfl fun i1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i2 _ ↦ ?_
      rw [Finset.sum_eq_single i2]
      · simp [mul_comm]
      · intro j2 _ hj2; simp [Matrix.one_apply_ne hj2]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep1]
    simp only [leviCivita3_contract_one, mul_sub, Finset.sum_sub_distrib]
    have hp1 :
        (∑ i1 : Fin 3, ∑ j1 : Fin 3,
            Y j1 i1 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) i1 j1)) =
          Y.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      rw [Matrix.trace, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i1 _ ↦ ?_
      rw [Finset.sum_eq_single i1]
      · simp [Matrix.diag_apply]
      · intro j1 _ hj1; simp [Matrix.one_apply_ne hj1.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hp2 :
        (∑ i1 : Fin 3, ∑ j1 : Fin 3,
            Y j1 i1 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j1 *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) i1 j)) =
          Y i j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j1 _ hj1; simp [Matrix.one_apply_ne hj1.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i1 _ hi1
        exact Finset.sum_eq_zero fun j1 _ ↦ by simp [Matrix.one_apply_ne hi1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hp1, hp2]
  have hlin2 :
      (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
          Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
            (1 : Matrix (Fin 3) (Fin 3) ℝ) j1 i1 * Y j2 i2) =
        Y.trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - Y i j := by
    rw [← hlin1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun i2 _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ ?_
    rw [Matrix.leviCivita3_swap_right i i2 i1, Matrix.leviCivita3_swap_right j j2 j1]
    ring
  rw [adjugate_apply_eq_leviCivita3, adjugate_apply_eq_leviCivita3 Y]
  have hexp :
      (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
          Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
            (r • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y) j1 i1 *
            (r • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y) j2 i2) =
        r ^ 2 * (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
            Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) j1 i1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) j2 i2) -
        r * (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
            Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) j1 i1 * Y j2 i2) -
        r * (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
            Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 *
              Y j1 i1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) j2 i2) +
        (∑ i1 : Fin 3, ∑ i2 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3,
            Matrix.leviCivita3 i i1 i2 * Matrix.leviCivita3 j j1 j2 * Y j1 i1 * Y j2 i2) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i1 _ ↦ Finset.sum_congr rfl fun i2 _ ↦
      Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
  rw [hexp, hlin1, hlin2]
  linear_combination r ^ 2 * hquad

/-- Scalar trace invariants extracted from $\mathrm{adj}(r\mathbf{I} - \mathbf{Y}) = 0$ for an
arbitrary traceless $3 \times 3$ matrix $\mathbf{Y}$:
$r^2 = \frac{1}{6}\,\mathrm{tr}(\mathbf{Y}^2)$ and
$r\,\mathrm{tr}(\mathbf{Y}^2) + 3\det \mathbf{Y} = 0$. -/
theorem adjoint_scalar_invariants_of_adjugate_zero {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : Y.trace = 0) {r : ℝ}
    (hadj : (r • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).adjugate = 0) :
    r ^ 2 = (1 / 6 : ℝ) * (Y ^ 2).trace ∧ r * (Y ^ 2).trace + 3 * Y.det = 0 := by
  rw [adjugate_smul_one_sub_traceless htr r] at hadj
  have htr_adj := congrArg Matrix.trace hadj
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, htr, mul_zero, add_zero, trace_adjugate_traceless htr,
    Matrix.trace_zero] at htr_adj
  have hmul : Y * (r ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + r • Y + Y.adjugate) = 0 := by
    rw [hadj, Matrix.mul_zero]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, ← sq,
    Matrix.mul_adjugate] at hmul
  have htr_mul := congrArg Matrix.trace hmul
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, htr, mul_zero, zero_add, Matrix.trace_zero] at htr_mul
  exact ⟨by linarith, by linarith⟩

/-- Eliminating $r$ from the adjoint scalar invariants yields $r = \mathrm{speedParam}\,Y$ when
$\mathrm{tr}(\mathbf{Y}^2) \ne 0$ and the vanishing of the depressed cubic discriminant
$27 (\det \mathbf{Y})^2 - \frac{1}{2} (\mathrm{tr}\,\mathbf{Y}^2)^3 = 0$ unconditionally. -/
theorem adjoint_speedParam_and_discriminant_of_adjugate_zero {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : Y.trace = 0) {r : ℝ}
    (hadj : (r • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).adjugate = 0) :
    ((Y ^ 2).trace ≠ 0 → r = speedParam Y) ∧
      27 * Y.det ^ 2 - (1 / 2 : ℝ) * (Y ^ 2).trace ^ 3 = 0 := by
  obtain ⟨hr2, hdet⟩ := adjoint_scalar_invariants_of_adjugate_zero htr hadj
  refine ⟨fun hne ↦ ?_, ?_⟩
  · rw [speedParam_def, eq_div_iff hne]
    linarith
  · have hsq : (r * (Y ^ 2).trace) ^ 2 = (-3 * Y.det) ^ 2 := by
      congr 1
      linarith
    calc
      27 * Y.det ^ 2 - (1 / 2 : ℝ) * (Y ^ 2).trace ^ 3
          = 3 * (-3 * Y.det) ^ 2 - 3 * ((1 / 6 : ℝ) * (Y ^ 2).trace) * (Y ^ 2).trace ^ 2 := by
            ring
      _ = 3 * (r * (Y ^ 2).trace) ^ 2 - 3 * r ^ 2 * (Y ^ 2).trace ^ 2 := by rw [← hsq, ← hr2]
      _ = 0 := by ring

/-! ### 3. Unconstrained Polarization and Complete 9-Box Figure 2 Equivalence -/

/-- For a traceless $3 \times 3$ matrix $\mathbf{Y}$, existence of a unit polarization vector
$q$ ($q \cdot q = 1$) with $\mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$ is equivalent to
existence of an unconstrained vector $q$, since taking the trace forces
$0 = 3\sigma(1 - q \cdot q)$. -/
theorem polarization_exists_unit_iff_exists {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    (∃ (σ : ℝ) (q : Fin 3 → ℝ),
      dotProduct q q = 1 ∧ Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)) ↔
    (∃ (σ : ℝ) (q : Fin 3 → ℝ), Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)) := by
  constructor
  · rintro ⟨σ, q, _, hY⟩
    exact ⟨σ, q, hY⟩
  · rintro ⟨σ, q, hY⟩
    by_cases hσ : σ = 0
    · refine ⟨0, ![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      simpa [hσ] using hY
    · refine ⟨σ, q, ?_, hY⟩
      have htrY := congrArg Matrix.trace hY
      have htrq : (Matrix.vecMulVec q q).trace = dotProduct q q := by
        simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
      rw [htr, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
        Fintype.card_fin, htrq] at htrY
      simp only [Nat.cast_ofNat, smul_eq_mul] at htrY
      have hsub : 3 - 3 * dotProduct q q = 0 :=
        (mul_eq_zero.mp htrY.symm).resolve_left hσ
      linarith

/-- Unconstrained-vector form of the polarization-vector acoustic-axis characterization: for a
symmetric traceless $3 \times 3$ matrix $\mathbf{Y}$, `IsAcousticAxis Y` holds if and only if
$\mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$ for some $\sigma \in \mathbb{R}$ and
$q \in \mathbb{R}^3$. -/
theorem isAcousticAxis_iff_polarization_unconstrained {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔
      ∃ (σ : ℝ) (q : Fin 3 → ℝ), Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q) :=
  (isAcousticAxis_iff_polarization hY htr).trans (polarization_exists_unit_iff_exists htr)

/-- Rank characterization covering both double ($\mathrm{rank} = 1$) and spherical
($\mathrm{rank} = 0$) acoustic axes: a symmetric traceless $3 \times 3$ matrix $\mathbf{Y}$
represents an acoustic axis if and only if $\mathrm{rank}(\sigma \mathbf{I} - \mathbf{Y}) \le 1$
for some $\sigma \in \mathbb{R}$. -/
theorem isAcousticAxis_iff_exists_rank_le_one {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔ ∃ σ : ℝ, (σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).rank ≤ 1 := by
  rw [isAcousticAxis_traceless_iff htr]
  refine exists_congr fun σ ↦ ?_
  rw [← adjugate_smul_one_sub_eq_zero_iff hY htr σ, Matrix.adjugate_eq_zero_iff, Fintype.card_fin]
  omega

/-- Complete 9-box logical equivalence diagram (Figure 2) for a non-spherical ($\mathbf{Y} \ne 0$)
real symmetric traceless $3 \times 3$ reduced Christoffel tensor:
1. Double root (`IsAcousticAxis Y`)
2. Discriminant condition $2 (\det \mathbf{Y})^2 = (\frac{1}{3}\,\mathrm{tr}\,\mathbf{Y}^2)^3$
3. Rank-1 condition $\exists \sigma,\, \mathrm{rank}(\sigma \mathbf{I} - \mathbf{Y}) = 1$
4. Adjoint condition $\exists \sigma,\, \mathrm{adj}(\sigma \mathbf{I} - \mathbf{Y}) = 0$
5. Alshits–Lothe condition (`SatisfiesAlshitsLothe Y`)
6. Minimal polynomial $\exists \sigma,\, \mathbf{Y}^2 + \sigma \mathbf{Y} - 2\sigma^2 \mathbf{I}
   = 0$
7. Norris tensor condition $\phi^{ijk}(\mathbf{Y}) = 0$
8. Orthogonal involution $\exists \sigma \ne 0$, $\mathbf{Z} = \frac{2}{3\sigma}\mathbf{Y} +
   \frac{1}{3}\mathbf{I}$ symmetric with $\mathrm{tr}\,\mathbf{Z} = 1$ and $\mathbf{Z}^2 =
   \mathbf{I}$
9. Polarization vector $\exists \sigma, q,\, q \cdot q = 1 \land
   \mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$. -/
theorem acousticAxis_nonSpherical_tfae {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) (hY0 : Y ≠ 0) :
    List.TFAE [
      IsAcousticAxis Y,
      2 * Y.det ^ 2 = ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3,
      ∃ σ : ℝ, (σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).rank = 1,
      ∃ σ : ℝ, (σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).adjugate = 0,
      SatisfiesAlshitsLothe Y,
      ∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0,
      norrisTensor Y = 0,
      ∃ σ : ℝ, σ ≠ 0 ∧
        (let Z := (2 / (3 * σ)) • Y + (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
         Z.IsSymm ∧ Z.trace = 1 ∧ Z ^ 2 = 1),
      ∃ (σ : ℝ) (q : Fin 3 → ℝ),
        dotProduct q q = 1 ∧ Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)
    ] := by
  tfae_have 1 ↔ 2 := isAcousticAxis_iff_discriminant hY htr
  tfae_have 1 ↔ 3 := by
    rw [isAcousticAxis_traceless_iff htr]
    refine exists_congr fun σ ↦ ?_
    rw [rank_smul_one_sub_eq_one_iff hY htr σ]
    refine ⟨fun hchar ↦ ⟨?_, hchar⟩, And.right⟩
    rintro rfl
    have hadj := (adjugate_smul_one_sub_eq_zero_iff hY htr 0).mpr hchar
    obtain ⟨hr2, _⟩ := adjoint_scalar_invariants_of_adjugate_zero htr hadj
    have htr2 : (Y ^ 2).trace = 0 := by linarith
    exact hY0 ((trace_sq_eq_zero_iff hY).mp htr2)
  tfae_have 1 ↔ 4 := by
    rw [isAcousticAxis_traceless_iff htr]
    exact exists_congr fun σ ↦ (adjugate_smul_one_sub_eq_zero_iff hY htr σ).symm
  tfae_have 1 ↔ 5 := isAcousticAxis_iff_alshitsLothe hY
  tfae_have 2 ↔ 6 := discriminant_iff_minpoly hY htr
  tfae_have 7 ↔ 6 := norrisTensor_eq_zero_iff_minpoly hY htr
  tfae_have 6 ↔ 8 := by
    refine exists_congr fun σ ↦ ?_
    constructor
    · intro hmin
      have hσ : σ ≠ 0 := by
        rintro rfl
        simp only [zero_smul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hmin
        exact hY0 ((sq_eq_zero_iff_of_isSymm hY).mp hmin)
      obtain ⟨hZsymm, hZtr, hZiff⟩ := involutory_transform_iff hY htr hσ
      exact ⟨hσ, hZsymm, hZtr, hZiff.mpr hmin⟩
    · rintro ⟨hσ, _, _, hZ2⟩
      exact (involutory_transform_iff hY htr hσ).2.2.mp hZ2
  tfae_have 1 ↔ 9 := isAcousticAxis_iff_polarization hY htr
  tfae_finish

/-! ### 4. Oblique Polarization Recovery -/

/-- When all three off-diagonal entries of $\mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$ are
nonzero, the speed parameter $\sigma$ is nonzero and the squared polarization components $q_i^2$
are uniquely recovered as ratios of off-diagonal entries. -/
theorem polarization_oblique_sq {Y : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ} {q : Fin 3 → ℝ}
    (hY : Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q))
    (hne : Y 0 1 * Y 0 2 * Y 1 2 ≠ 0) :
    σ ≠ 0 ∧
      q 0 ^ 2 = -(Y 0 1 * Y 0 2 / (3 * σ * Y 1 2)) ∧
      q 1 ^ 2 = -(Y 0 1 * Y 1 2 / (3 * σ * Y 0 2)) ∧
      q 2 ^ 2 = -(Y 0 2 * Y 1 2 / (3 * σ * Y 0 1)) := by
  have h01_02 : Y 0 1 * Y 0 2 ≠ 0 := left_ne_zero_of_mul hne
  have h12 : Y 1 2 ≠ 0 := right_ne_zero_of_mul hne
  have h01 : Y 0 1 ≠ 0 := left_ne_zero_of_mul h01_02
  have h02 : Y 0 2 ≠ 0 := right_ne_zero_of_mul h01_02
  have e01 : Y 0 1 = -3 * σ * (q 0 * q 1) := by
    subst hY; simp [Matrix.vecMulVec_apply]; ring
  have e02 : Y 0 2 = -3 * σ * (q 0 * q 2) := by
    subst hY; simp [Matrix.vecMulVec_apply]; ring
  have e12 : Y 1 2 = -3 * σ * (q 1 * q 2) := by
    subst hY; simp [Matrix.vecMulVec_apply]; ring
  have hσ : σ ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_mul] at e01
    exact h01 e01
  have hd12 : 3 * σ * Y 1 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hσ) h12
  have hd02 : 3 * σ * Y 0 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hσ) h02
  have hd01 : 3 * σ * Y 0 1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hσ) h01
  refine ⟨hσ, ?_, ?_, ?_⟩
  · rw [← neg_div, eq_div_iff hd12, e01, e02, e12]
    ring
  · rw [← neg_div, eq_div_iff hd02, e01, e02, e12]
    ring
  · rw [← neg_div, eq_div_iff hd01, e01, e02, e12]
    ring

/-- Substituting the oblique squared polarization components $q_i^2$ into the diagonal entries of
$\mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$ yields $Y_{ii} - \sigma$ directly in terms of
ratios of the off-diagonal entries. -/
theorem polarization_oblique_diag_sub {Y : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ} {q : Fin 3 → ℝ}
    (hY : Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q))
    (hne : Y 0 1 * Y 0 2 * Y 1 2 ≠ 0) :
    Y 0 0 - σ = Y 0 1 * Y 0 2 / Y 1 2 ∧
      Y 1 1 - σ = Y 0 1 * Y 1 2 / Y 0 2 ∧
      Y 2 2 - σ = Y 0 2 * Y 1 2 / Y 0 1 := by
  obtain ⟨hσ, hq0, hq1, hq2⟩ := polarization_oblique_sq hY hne
  have h01_02 : Y 0 1 * Y 0 2 ≠ 0 := left_ne_zero_of_mul hne
  have h12 : Y 1 2 ≠ 0 := right_ne_zero_of_mul hne
  have h01 : Y 0 1 ≠ 0 := left_ne_zero_of_mul h01_02
  have h02 : Y 0 2 ≠ 0 := right_ne_zero_of_mul h01_02
  have d0 : Y 0 0 - σ = -3 * σ * q 0 ^ 2 := by
    subst hY; simp [Matrix.vecMulVec_apply]; ring
  have d1 : Y 1 1 - σ = -3 * σ * q 1 ^ 2 := by
    subst hY; simp [Matrix.vecMulVec_apply]; ring
  have d2 : Y 2 2 - σ = -3 * σ * q 2 ^ 2 := by
    subst hY; simp [Matrix.vecMulVec_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [d0, hq0]; field_simp
  · rw [d1, hq1]; field_simp
  · rw [d2, hq2]; field_simp

end Papers.arxiv_2407_06717
