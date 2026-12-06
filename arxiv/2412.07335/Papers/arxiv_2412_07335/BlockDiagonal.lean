module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Qu, Lingchen Kong, Linglong Kong,
   Bei Jiang, "Fast Online $L_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update
   Strategy", arXiv:2412.07335, https://arxiv.org/abs/2412.07335, DOI:
   https://doi.org/10.1016/j.patcog.2025.112829. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# $\ell_0$ Elastic Net Subspace Clustering and Block Diagonal Property

This module formalizes the $\ell_0$ elastic net subspace clustering ($\ell_0$-ENSC) model of
Qu, Kong, Kong, and Jiang (`arXiv:2412.07335`, Section 2.1 and Appendix A.1), including:
- the entrywise matrix and vector $\ell_0$ counting functions (`l0Norm`, `vecL0Norm`),
- the Frobenius inner product and squared Frobenius norm (`frobInner`, `frobNormSq`),
- the $\ell_0$-ENSC objective (`oenscObj`), its special-case reductions to Least Squares
  Regression ($\lambda_1 = 0$) and $\ell_0$-Sparse Subspace Clustering ($\lambda_2 = 0$), and
  global minimizer existence (`exists_globalMin_oenscObj`) for $\lambda_1 \ge 0, \lambda_2 > 0$,
- the block-diagonal projection `blockDiagProj`, a self-contained proof of the Enforced Block
  Diagonal theorem (`ebd_general`), Theorem 2.1 (`blockDiag_property_of_indepSubspaces`), and
  a $2 \times 2$ counterexample (`erratum1_non_block_diag_without_self_expressiveness`) showing
  that alignment of the dictionary $D$ with the subspaces $\{\mathcal{S}_k\}$ is essential.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_07335

open scoped Matrix

section Norms

variable {p m n m' n' : Type*} [Fintype p] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

/-- Entrywise $\ell_0$ counting function $\|A\|_0 = |\{(i, j) : A_{ij} \neq 0\}|$. -/
@[expose, nolint defsWithUnderscore] noncomputable def l0Norm (A : Matrix m n ℝ) : ℕ :=
  ∑ i : m, ∑ j : n, @ite _ (A i j ≠ 0) (Classical.propDecidable _) 1 0

/-- Definitional equation for `l0Norm`. -/
theorem l0Norm_def (A : Matrix m n ℝ) :
    l0Norm A = ∑ i : m, ∑ j : n, @ite _ (A i j ≠ 0) (Classical.propDecidable _) 1 0 := rfl

/-- The $\ell_0$ count of the zero matrix is zero. -/
@[simp] theorem l0Norm_zero : l0Norm (0 : Matrix m n ℝ) = 0 := by simp [l0Norm_def]

/-- A matrix has $\ell_0$ count zero if and only if it is the zero matrix. -/
theorem l0Norm_eq_zero_iff (A : Matrix m n ℝ) : l0Norm A = 0 ↔ A = 0 := by
  simp only [l0Norm_def, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not]
  exact ⟨fun h => Matrix.ext fun i j => h i j, fun h => by subst h; simp⟩

/-- Reindexing rows and columns preserves `l0Norm`. -/
theorem l0Norm_reindex (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    l0Norm (A.reindex e₁ e₂) = l0Norm A := by
  simp only [l0Norm_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e₁.symm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Equiv.sum_comp e₂.symm]; rfl

/-- Vector $\ell_0$ counting function $\|\mathbf{x}\|_0 = |\{i : x_i \neq 0\}|$. -/
@[expose, nolint defsWithUnderscore] noncomputable def vecL0Norm (x : m → ℝ) : ℕ :=
  ∑ i : m, @ite _ (x i ≠ 0) (Classical.propDecidable _) 1 0

/-- Definitional equation for `vecL0Norm`. -/
theorem vecL0Norm_def (x : m → ℝ) :
    vecL0Norm x = ∑ i : m, @ite _ (x i ≠ 0) (Classical.propDecidable _) 1 0 := rfl

/-- The $\ell_0$ count of the zero vector is zero. -/
@[simp] theorem vecL0Norm_zero : vecL0Norm (0 : m → ℝ) = 0 := by simp [vecL0Norm_def]

/-- A vector has $\ell_0$ count zero if and only if it is the zero vector. -/
theorem vecL0Norm_eq_zero_iff (x : m → ℝ) : vecL0Norm x = 0 ↔ x = 0 := by
  simp only [vecL0Norm_def, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not]
  exact ⟨fun h => funext fun i => h i, fun h => by subst h; simp⟩

/-- The matrix $\ell_0$ count decomposes as the sum of column $\ell_0$ counts. -/
theorem l0Norm_eq_sum_col_vecL0Norm (A : Matrix m n ℝ) :
    l0Norm A = ∑ j : n, vecL0Norm (fun i => A i j) := by
  simp only [l0Norm_def, vecL0Norm_def]
  exact Finset.sum_comm

/-- Frobenius inner product $\langle A, B \rangle_F = \sum_{i,j} A_{ij} B_{ij}$. -/
@[expose, nolint defsWithUnderscore]
def frobInner (A B : Matrix m n ℝ) : ℝ := ∑ i : m, ∑ j : n, A i j * B i j

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$. -/
@[expose, nolint defsWithUnderscore]
def frobNormSq (A : Matrix m n ℝ) : ℝ := ∑ i : m, ∑ j : n, (A i j) ^ 2

/-- Definitional equation for `frobInner`. -/
theorem frobInner_def (A B : Matrix m n ℝ) : frobInner A B = ∑ i : m, ∑ j : n, A i j * B i j := rfl

/-- Definitional equation for `frobNormSq`. -/
theorem frobNormSq_def (A : Matrix m n ℝ) : frobNormSq A = ∑ i : m, ∑ j : n, (A i j) ^ 2 := rfl

/-- `frobInner A A` equals `frobNormSq A`. -/
theorem frobInner_self_eq_frobNormSq (A : Matrix m n ℝ) : frobInner A A = frobNormSq A := by
  simp only [frobInner_def, frobNormSq_def, sq]

/-- `frobNormSq A` is always nonnegative. -/
theorem frobNormSq_nonneg (A : Matrix m n ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared Frobenius norm of the zero matrix is zero. -/
@[simp] theorem frobNormSq_zero : frobNormSq (0 : Matrix m n ℝ) = 0 := by simp [frobNormSq_def]

/-- `frobNormSq A = 0` if and only if `A = 0`. -/
theorem frobNormSq_eq_zero_iff (A : Matrix m n ℝ) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobNormSq_def] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
      (h' i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hj j (Finset.mem_univ j))
  · rintro rfl; exact frobNormSq_zero

/-- Polarization expansion $\|A - B\|_F^2 = \|A\|_F^2 - 2\langle A, B \rangle_F + \|B\|_F^2$. -/
theorem frobNormSq_sub_expand (A B : Matrix m n ℝ) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  simp only [frobNormSq_def, frobInner_def, Matrix.sub_apply, sub_sq,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ i : m, ∑ j : n, 2 * A i j * B i j = 2 * ∑ i : m, ∑ j : n, A i j * B i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Adjoint identity $\langle D X, R \rangle_F = \langle X, D^\top R \rangle_F$. -/
theorem frobInner_mul_left (D : Matrix p m ℝ) (X : Matrix m n ℝ) (R : Matrix p n ℝ) :
    frobInner (D * X) R = frobInner X (Dᵀ * R) := by
  simp only [frobInner_def, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ i : p, ∑ j : n, (∑ k : m, D i k * X k j) * R i j
      = ∑ i : p, ∑ k : m, ∑ j : n, D i k * X k j * R i j :=
        Finset.sum_congr rfl fun i _ => by simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ k : m, ∑ i : p, ∑ j : n, D i k * X k j * R i j := Finset.sum_comm
    _ = ∑ k : m, ∑ j : n, X k j * ∑ i : p, D i k * R i j :=
        Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- Reindexing rows and columns preserves `frobNormSq`. -/
theorem frobNormSq_reindex (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    frobNormSq (A.reindex e₁ e₂) = frobNormSq A := by
  simp only [frobNormSq_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e₁.symm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Equiv.sum_comp e₂.symm]

/-- Columnwise decomposition $\|A\|_F^2 = \sum_j \sum_i A_{ij}^2$. -/
theorem frobNormSq_eq_sum_col_normSq (A : Matrix m n ℝ) :
    frobNormSq A = ∑ j : n, ∑ i : m, (A i j) ^ 2 := Finset.sum_comm

/-- Equivalence between `frobNormSq A` and the squared Mathlib Frobenius norm `‖A‖ ^ 2`. -/
theorem frobNormSq_eq_norm_sq (A : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in frobNormSq A = ‖A‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def]
  have hsum : (∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) = frobNormSq A :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul (frobNormSq_nonneg A)]; norm_num

end Norms

section Model

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]

/-- The $\ell_0$ elastic net penalty $\lambda_1 \|X\|_0 + \frac{\lambda_2}{2} \|X\|_F^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def elasticNetPenalty (lam1 lam2 : ℝ) (X : Matrix m n ℝ) : ℝ :=
  lam1 * (l0Norm X : ℝ) + (lam2 / 2) * frobNormSq X

/-- Definitional equation for `elasticNetPenalty`. -/
theorem elasticNetPenalty_def (lam1 lam2 : ℝ) (X : Matrix m n ℝ) :
    elasticNetPenalty lam1 lam2 X = lam1 * (l0Norm X : ℝ) + (lam2 / 2) * frobNormSq X := rfl

/-- The $\ell_0$-ENSC objective function (Eq. (1) in Qu et al.):
$\frac{1}{2} \|Z - D X\|_F^2 + \lambda_1 \|X\|_0 + \frac{\lambda_2}{2} \|X\|_F^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oenscObj (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (X : Matrix m n ℝ) : ℝ :=
  (1 / 2) * frobNormSq (Z - D * X) + elasticNetPenalty lam1 lam2 X

/-- Definitional equation for `oenscObj`. -/
theorem oenscObj_def (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (X : Matrix m n ℝ) :
    oenscObj Z D lam1 lam2 X = (1 / 2) * frobNormSq (Z - D * X) + elasticNetPenalty lam1 lam2 X :=
  rfl

/-- Setting $\lambda_1 = 0$ reduces $\ell_0$-ENSC to Least Squares Regression (LSR). -/
theorem oenscObj_zero_left (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam2 : ℝ)
    (X : Matrix m n ℝ) :
    oenscObj Z D 0 lam2 X = (1 / 2) * frobNormSq (Z - D * X) + (lam2 / 2) * frobNormSq X := by
  simp [oenscObj_def, elasticNetPenalty_def]

/-- Setting $\lambda_2 = 0$ reduces $\ell_0$-ENSC to $\ell_0$-Sparse Subspace Clustering
($\ell_0$-SSC). -/
theorem oenscObj_zero_right (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 : ℝ)
    (X : Matrix m n ℝ) :
    oenscObj Z D lam1 0 X = (1 / 2) * frobNormSq (Z - D * X) + lam1 * (l0Norm X : ℝ) := by
  simp [oenscObj_def, elasticNetPenalty_def]

private lemma lsc_entry_indicator {m n : Type*} (i : m) (j : n) {lam1 : ℝ} (hlam1 : 0 ≤ lam1) :
    LowerSemicontinuous fun X : Matrix m n ℝ =>
      lam1 * @ite _ (X i j ≠ 0) (Classical.propDecidable _) (1 : ℝ) 0 := by
  classical
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  have hpre : (fun X : Matrix m n ℝ =>
      lam1 * @ite _ (X i j ≠ 0) (Classical.propDecidable _) (1 : ℝ) 0) ⁻¹' Set.Ioi y =
      if y < 0 then Set.univ else if y < lam1 then {X : Matrix m n ℝ | X i j ≠ 0} else ∅ := by
    ext X
    simp only [Set.mem_preimage, Set.mem_Ioi]
    split_ifs <;> simp_all; linarith
  rw [hpre]
  split_ifs
  · exact isOpen_univ
  · exact isOpen_ne.preimage ((continuous_apply j).comp (continuous_apply i))
  · exact isOpen_empty

private lemma lsc_oenscObj (Z : Matrix p n ℝ) (D : Matrix p m ℝ) {lam1 : ℝ} (hlam1 : 0 ≤ lam1)
    (lam2 : ℝ) : LowerSemicontinuous (oenscObj Z D lam1 lam2) := by
  classical
  have hquad : Continuous fun X : Matrix m n ℝ =>
      (1 / 2) * frobNormSq (Z - D * X) + (lam2 / 2) * frobNormSq X := by
    simp only [frobNormSq_def, Matrix.sub_apply, Matrix.mul_apply]; fun_prop
  have hl0 : LowerSemicontinuous fun X : Matrix m n ℝ => lam1 * (l0Norm X : ℝ) := by
    have heq : (fun X : Matrix m n ℝ => lam1 * (l0Norm X : ℝ)) =
        fun X => ∑ i : m, ∑ j : n,
          lam1 * @ite ℝ (X i j ≠ 0) (Classical.propDecidable _) 1 0 := by
      ext X
      simp only [l0Norm_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    rw [heq]
    exact lowerSemicontinuous_sum fun i _ =>
      lowerSemicontinuous_sum fun j _ => lsc_entry_indicator i j hlam1
  have hobj : oenscObj Z D lam1 lam2 =
      (fun X => (1 / 2) * frobNormSq (Z - D * X) + (lam2 / 2) * frobNormSq X) +
        (fun X => lam1 * (l0Norm X : ℝ)) := by
    ext X; simp only [Pi.add_apply, oenscObj_def, elasticNetPenalty_def]; ring
  rw [hobj]; exact hquad.lowerSemicontinuous.add hl0

/-- Existence of a global minimizer for the $\ell_0$-ENSC objective when $\lambda_1 \ge 0$ and
$\lambda_2 > 0$, proved by lower semicontinuity and coercivity of the Frobenius penalty. -/
theorem exists_globalMin_oenscObj (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    ∃ Xstar : Matrix m n ℝ, IsMinOn (oenscObj Z D lam1 lam2) Set.univ Xstar := by
  let c0 : ℝ := oenscObj Z D lam1 lam2 0
  have hc0 : 0 ≤ c0 := by
    simp only [c0, oenscObj_def, elasticNetPenalty_def, Matrix.mul_zero, sub_zero,
      l0Norm_zero, Nat.cast_zero, mul_zero, frobNormSq_zero, add_zero]
    exact mul_nonneg (by norm_num) (frobNormSq_nonneg Z)
  let R : ℝ := Real.sqrt (2 * c0 / lam2) + 1
  have hR_pos : 0 < R := by positivity
  let box : Set (Matrix m n ℝ) :=
    Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-R) R
  have hcomp : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem_iff : ∀ X : Matrix m n ℝ, X ∈ box ↔ ∀ i j, X i j ∈ Set.Icc (-R) R := fun _ =>
    ⟨fun h i j => h i (Set.mem_univ i) j (Set.mem_univ j), fun h i _ j _ => h i j⟩
  have h0mem : (0 : Matrix m n ℝ) ∈ box := (hmem_iff 0).mpr fun _ _ => by
    simp only [Matrix.zero_apply, Set.mem_Icc]; constructor <;> linarith
  obtain ⟨Xstar, _, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨0, h0mem⟩ hcomp
    ((lsc_oenscObj Z D hlam1 lam2).lowerSemicontinuousOn box)
  refine ⟨Xstar, fun X _ => ?_⟩
  by_cases hX : X ∈ box
  · exact hmin hX
  · rw [hmem_iff] at hX; push Not at hX
    obtain ⟨i₀, j₀, hcoord⟩ := hX
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hcoord
    have habs : R < |X i₀ j₀| := by
      rcases hcoord with hlt | hgt
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hgt)
    have hsq_bound : 2 * c0 / lam2 < frobNormSq X := by
      have h1 : 2 * c0 / lam2 ≤ R ^ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 2 * c0 / lam2 by positivity),
          Real.sqrt_nonneg (2 * c0 / lam2)]
      have h2 : R ^ 2 < (X i₀ j₀) ^ 2 := by nlinarith [sq_abs (X i₀ j₀)]
      have h3 : (X i₀ j₀) ^ 2 ≤ frobNormSq X :=
        le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (X i₀ j)) (Finset.mem_univ j₀))
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (X i j))
            (Finset.mem_univ i₀))
      linarith
    have hcoercive : c0 < oenscObj Z D lam1 lam2 X := by
      rw [oenscObj_def, elasticNetPenalty_def]
      have hres : 0 ≤ (1 / 2) * frobNormSq (Z - D * X) :=
        mul_nonneg (by norm_num) (frobNormSq_nonneg _)
      have hl0 : 0 ≤ lam1 * (l0Norm X : ℝ) := mul_nonneg hlam1 (Nat.cast_nonneg _)
      have hmul := mul_lt_mul_of_pos_left hsq_bound hlam2
      rw [mul_div_cancel₀ _ hlam2.ne'] at hmul
      linarith
    exact le_trans (hmin h0mem) hcoercive.le

end Model

section BlockDiagonal

variable {K p : Type*} [DecidableEq K] {Idx Jdx : K → Type*}

/-- Block-diagonal projection $X^B$ zeroing out all off-diagonal blocks ($k \neq k'$). -/
@[expose, nolint defsWithUnderscore]
def blockDiagProj (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ :=
  Matrix.blockDiagonal' (Matrix.blockDiag' X)

/-- Definitional equation for `blockDiagProj`. -/
theorem blockDiagProj_def (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    blockDiagProj X = Matrix.blockDiagonal' (Matrix.blockDiag' X) := rfl

/-- `blockDiagProj X` equals `Matrix.blockDiagonal' (fun k => Matrix.blockDiag' X k)`. -/
theorem blockDiagProj_eq_blockDiagonal' (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    blockDiagProj X = Matrix.blockDiagonal' (fun k => Matrix.blockDiag' X k) := rfl

/-- Diagonal blocks of `blockDiagProj X` agree with `X`. -/
@[simp] theorem blockDiagProj_apply_eq (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ)
    (k : K) (i : Idx k) (j : Jdx k) :
    blockDiagProj X ⟨k, i⟩ ⟨k, j⟩ = X ⟨k, i⟩ ⟨k, j⟩ :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _

/-- Off-diagonal blocks of `blockDiagProj X` are zero. -/
theorem blockDiagProj_apply_ne (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ)
    {k k' : K} (i : Idx k) (j : Jdx k') (h : k ≠ k') :
    blockDiagProj X ⟨k, i⟩ ⟨k', j⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

/-- `blockDiagProj` is idempotent. -/
@[simp] theorem blockDiagProj_idempotent (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    blockDiagProj (blockDiagProj X) = blockDiagProj X := by simp [blockDiagProj_def]

section FintypeBlocks

variable [Fintype K] [∀ k, Fintype (Idx k)] [∀ k, Fintype (Jdx k)]

private lemma l0Norm_blockDiagProj_le (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    l0Norm (blockDiagProj X) ≤ l0Norm X := by
  refine Finset.sum_le_sum fun ⟨k, i⟩ _ => Finset.sum_le_sum fun ⟨k', j⟩ _ => ?_
  by_cases hk : k = k'
  · subst hk; simp only [blockDiagProj_apply_eq]; split_ifs <;> norm_num
  · simp only [blockDiagProj_apply_ne X i j hk, ne_eq, not_true_eq_false, ↓reduceIte,
      Nat.zero_le]

private lemma l0Norm_blockDiagProj_eq_iff (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    l0Norm (blockDiagProj X) = l0Norm X ↔ blockDiagProj X = X := by
  refine ⟨fun heq => ?_, fun h => by rw [h]⟩
  have hterm : ∀ (k k' : K) (i : Idx k) (j : Jdx k'),
      0 ≤ (@ite ℝ (X ⟨k, i⟩ ⟨k', j⟩ ≠ 0) (Classical.propDecidable _) 1 0 -
        @ite ℝ (blockDiagProj X ⟨k, i⟩ ⟨k', j⟩ ≠ 0) (Classical.propDecidable _) 1 0) :=
    fun k k' i j => by
      by_cases hk : k = k'
      · subst hk; simp only [blockDiagProj_apply_eq]; split_ifs <;> norm_num
      · simp only [blockDiagProj_apply_ne X i j hk, ne_eq, not_true_eq_false, ↓reduceIte,
          sub_zero]
        split_ifs <;> norm_num
  have hdiff : ∑ a : Σ k, Idx k, ∑ b : Σ k, Jdx k,
      (@ite ℝ (X a b ≠ 0) (Classical.propDecidable _) 1 0 -
        @ite ℝ (blockDiagProj X a b ≠ 0) (Classical.propDecidable _) 1 0) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have heqR : (l0Norm (blockDiagProj X) : ℝ) = (l0Norm X : ℝ) := congr_arg Nat.cast heq
    simp only [l0Norm_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at heqR
    have h1 : (∑ a : Σ k, Idx k, ∑ b : Σ k, Jdx k,
        @ite ℝ (X a b ≠ 0) (Classical.propDecidable _) 1 0) =
        ∑ a : Σ k, Idx k, ∑ b : Σ k, Jdx k, if X a b ≠ 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
    have h2 : (∑ a : Σ k, Idx k, ∑ b : Σ k, Jdx k,
        @ite ℝ (blockDiagProj X a b ≠ 0) (Classical.propDecidable _) 1 0) =
        ∑ a : Σ k, Idx k, ∑ b : Σ k, Jdx k,
          if blockDiagProj X a b ≠ 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
    rw [h1, h2]
    exact sub_eq_zero.mpr heqR.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ⟨k, i⟩ _ =>
    Finset.sum_nonneg fun ⟨k', j⟩ _ => hterm k k' i j] at hdiff
  ext ⟨k, i⟩ ⟨k', j⟩
  by_cases hk : k = k'
  · subst hk; exact blockDiagProj_apply_eq X k i j
  · rw [blockDiagProj_apply_ne X i j hk]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun ⟨k'', j'⟩ _ => hterm k k'' i j').mp
      (hdiff ⟨k, i⟩ (Finset.mem_univ _)) ⟨k', j⟩ (Finset.mem_univ _)
    simp only [blockDiagProj_apply_ne X i j hk, ne_eq, not_true_eq_false, ↓reduceIte, sub_zero,
      ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hrow
    exact hrow.symm

private lemma frobNormSq_blockDiagProj_le (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    frobNormSq (blockDiagProj X) ≤ frobNormSq X := by
  refine Finset.sum_le_sum fun ⟨k, i⟩ _ => Finset.sum_le_sum fun ⟨k', j⟩ _ => ?_
  by_cases hk : k = k'
  · subst hk; simp only [blockDiagProj_apply_eq, le_refl]
  · simp only [blockDiagProj_apply_ne X i j hk, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sq_nonneg]

private lemma frobNormSq_blockDiagProj_eq_iff (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    frobNormSq (blockDiagProj X) = frobNormSq X ↔ blockDiagProj X = X := by
  refine ⟨fun heq => ?_, fun h => by rw [h]⟩
  have hterm : ∀ (k k' : K) (i : Idx k) (j : Jdx k'),
      0 ≤ (X ⟨k, i⟩ ⟨k', j⟩) ^ 2 - (blockDiagProj X ⟨k, i⟩ ⟨k', j⟩) ^ 2 := fun k k' i j => by
    by_cases hk : k = k'
    · subst hk; simp only [blockDiagProj_apply_eq, sub_self, le_refl]
    · simp only [blockDiagProj_apply_ne X i j hk, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero, sq_nonneg]
  have hdiff : ∑ a : Σ k, Idx k, ∑ b : Σ k, Jdx k,
      ((X a b) ^ 2 - (blockDiagProj X a b) ^ 2) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [← frobNormSq_def, ← frobNormSq_def, heq, sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ⟨k, i⟩ _ =>
    Finset.sum_nonneg fun ⟨k', j⟩ _ => hterm k k' i j] at hdiff
  ext ⟨k, i⟩ ⟨k', j⟩
  by_cases hk : k = k'
  · subst hk; exact blockDiagProj_apply_eq X k i j
  · rw [blockDiagProj_apply_ne X i j hk]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun ⟨k'', j'⟩ _ => hterm k k'' i j').mp
      (hdiff ⟨k, i⟩ (Finset.mem_univ _)) ⟨k', j⟩ (Finset.mem_univ _)
    rw [blockDiagProj_apply_ne X i j hk] at hrow
    nlinarith

/-- Enforced Block Diagonal inequality: projecting onto block-diagonal form never increases the
$\ell_0$ elastic net penalty when $\lambda_1 \ge 0$ and $\lambda_2 \ge 0$. -/
theorem elasticNetPenalty_blockDiagProj_le {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    elasticNetPenalty lam1 lam2 (blockDiagProj X) ≤ elasticNetPenalty lam1 lam2 X := by
  simp only [elasticNetPenalty_def]
  have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l0Norm_blockDiagProj_le X)) hlam1
  have h2 := mul_le_mul_of_nonneg_left (frobNormSq_blockDiagProj_le X)
    (show 0 ≤ lam2 / 2 by linarith)
  linarith

/-- Strict Enforced Block Diagonal characterization: when $\lambda_1 \ge 0$, $\lambda_2 \ge 0$,
and $\lambda_1 + \lambda_2 > 0$, equality holds in `elasticNetPenalty_blockDiagProj_le` if and
only if $X$ is already block diagonal. -/
theorem elasticNetPenalty_blockDiagProj_eq_iff {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hpos : 0 < lam1 ∨ 0 < lam2)
    (X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ) :
    elasticNetPenalty lam1 lam2 (blockDiagProj X) = elasticNetPenalty lam1 lam2 X ↔
      blockDiagProj X = X := by
  refine ⟨fun heq => ?_, fun h => by rw [h]⟩
  have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l0Norm_blockDiagProj_le X)) hlam1
  have h2 := mul_le_mul_of_nonneg_left (frobNormSq_blockDiagProj_le X)
    (show 0 ≤ lam2 / 2 by linarith)
  simp only [elasticNetPenalty_def] at heq
  rcases hpos with hl1 | hl2
  · exact (l0Norm_blockDiagProj_eq_iff X).mp
      (Nat.cast_injective (mul_left_cancel₀ hl1.ne' (by linarith)))
  · exact (frobNormSq_blockDiagProj_eq_iff X).mp
      (mul_left_cancel₀ (show lam2 / 2 ≠ 0 by linarith) (by linarith))

omit [∀ k, Fintype (Jdx k)] in
private lemma mul_blockDiagProj_eq_of_indepSubspaces
    {S : K → Submodule ℝ (p → ℝ)} (hS : iSupIndep S)
    {Z : Matrix p (Σ k, Jdx k) ℝ} (hZ : ∀ (k : K) (j : Jdx k), (fun r => Z r ⟨k, j⟩) ∈ S k)
    {D : Matrix p (Σ k, Idx k) ℝ} (hD : ∀ (k : K) (i : Idx k), (fun r => D r ⟨k, i⟩) ∈ S k)
    {X : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ} (hfit : Z = D * X) :
    Z = D * blockDiagProj X := by
  ext r ⟨k', j⟩
  have hcol : (∑ k : K, if k = k'
      then (fun r' => Z r' ⟨k', j⟩) - ∑ i : Idx k, X ⟨k, i⟩ ⟨k', j⟩ • (fun r' => D r' ⟨k, i⟩)
      else -∑ i : Idx k, X ⟨k, i⟩ ⟨k', j⟩ • (fun r' => D r' ⟨k, i⟩)) = 0 := by
    ext r'
    have hentry := congr_fun (congr_fun hfit r') ⟨k', j⟩
    simp only [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma] at hentry
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k')] at hentry
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k')]
    simp only [Pi.add_apply, Pi.zero_apply, ↓reduceIte, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hdiag : ∑ i : Idx k', X ⟨k', i⟩ ⟨k', j⟩ * D r' ⟨k', i⟩ =
        ∑ i : Idx k', D r' ⟨k', i⟩ * X ⟨k', i⟩ ⟨k', j⟩ :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hoff : (∑ c ∈ Finset.univ.erase k',
        (if c = k'
         then (fun r' => Z r' ⟨k', j⟩) - ∑ i : Idx c, X ⟨c, i⟩ ⟨k', j⟩ • (fun r' => D r' ⟨c, i⟩)
         else -∑ i : Idx c, X ⟨c, i⟩ ⟨k', j⟩ • (fun r' => D r' ⟨c, i⟩)) r') =
        -∑ c ∈ Finset.univ.erase k', ∑ i : Idx c, D r' ⟨c, i⟩ * X ⟨c, i⟩ ⟨k', j⟩ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdiag, hoff]; linarith
  have hmem : ∀ k ∈ (Finset.univ : Finset K),
      (if k = k'
       then (fun r' => Z r' ⟨k', j⟩) - ∑ i : Idx k, X ⟨k, i⟩ ⟨k', j⟩ • (fun r' => D r' ⟨k, i⟩)
       else -∑ i : Idx k, X ⟨k, i⟩ ⟨k', j⟩ • (fun r' => D r' ⟨k, i⟩)) ∈ S k := by
    intro k _; split_ifs with hk
    · subst hk; exact (S k).sub_mem (hZ k j) ((S k).sum_mem fun i _ => (S k).smul_mem _ (hD k i))
    · exact (S k).neg_mem ((S k).sum_mem fun i _ => (S k).smul_mem _ (hD k i))
  have hk' := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero S).mp hS
    Finset.univ _ hmem hcol k' (Finset.mem_univ k')
  simp only [↓reduceIte, sub_eq_zero] at hk'
  have hval := congr_fun hk' r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
  rw [hval]
  simp only [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single k']
  · exact Finset.sum_congr rfl fun i _ => by rw [blockDiagProj_apply_eq, mul_comm]
  · intro k _ hk
    exact Finset.sum_eq_zero fun i _ => by rw [blockDiagProj_apply_ne X i j hk, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ k') habs

/-- General Enforced Block Diagonal theorem (Lu et al., IEEE TPAMI 2019, Theorem 3):
any regularizer $g$ strictly decreasing under `blockDiagProj` outside block-diagonal matrices
forces exact representations $Z = D X^*$ over independent subspaces $\{\mathcal{S}_k\}$ to be
block diagonal. -/
theorem ebd_general [Fintype p] {S : K → Submodule ℝ (p → ℝ)} (hS : iSupIndep S)
    {Z : Matrix p (Σ k, Jdx k) ℝ} (hZ : ∀ (k : K) (j : Jdx k), (fun r => Z r ⟨k, j⟩) ∈ S k)
    {D : Matrix p (Σ k, Idx k) ℝ} (hD : ∀ (k : K) (i : Idx k), (fun r => D r ⟨k, i⟩) ∈ S k)
    {g : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ → ℝ}
    (hEBD : ∀ X, g (blockDiagProj X) ≤ g X ∧ (g (blockDiagProj X) = g X → blockDiagProj X = X))
    {Omega : Set (Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ)}
    (hOmega : ∀ X ∈ Omega, blockDiagProj X ∈ Omega)
    {Xstar : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ} (hXstar_mem : Xstar ∈ Omega)
    (hfit : Z = D * Xstar)
    (hmin : IsMinOn (fun X => (1 / 2) * frobNormSq (Z - D * X) + g X) Omega Xstar) :
    blockDiagProj Xstar = Xstar := by
  have hfitB : Z = D * blockDiagProj Xstar :=
    mul_blockDiagProj_eq_of_indepSubspaces hS hZ hD hfit
  have hle : (1 / 2) * frobNormSq (Z - D * Xstar) + g Xstar ≤
      (1 / 2) * frobNormSq (Z - D * blockDiagProj Xstar) + g (blockDiagProj Xstar) :=
    hmin (hOmega Xstar hXstar_mem)
  rw [← hfit, ← hfitB, sub_self, frobNormSq_zero] at hle
  exact (hEBD Xstar).2 (le_antisymm (hEBD Xstar).1 (by linarith))

/-- Theorem 2.1 (Qu et al.): when data $Z$ and dictionary $D$ are adapted to
independent subspaces $\{\mathcal{S}_k\}_{k=1}^c$ (in particular under self-expressiveness
$D = Z$), any exact optimal solution $X^* \in \Omega$ of the $\ell_0$-ENSC model with
$\lambda_1 \ge 0$, $\lambda_2 \ge 0$, and $\lambda_1 + \lambda_2 > 0$ has the block-diagonal
structure `blockDiagProj Xstar = Xstar`. -/
theorem blockDiag_property_of_indepSubspaces [Fintype p]
    {S : K → Submodule ℝ (p → ℝ)} (hS : iSupIndep S)
    {Z : Matrix p (Σ k, Jdx k) ℝ} (hZ : ∀ (k : K) (j : Jdx k), (fun r => Z r ⟨k, j⟩) ∈ S k)
    {D : Matrix p (Σ k, Idx k) ℝ} (hD : ∀ (k : K) (i : Idx k), (fun r => D r ⟨k, i⟩) ∈ S k)
    {Omega : Set (Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ)}
    (hOmega : ∀ X ∈ Omega, blockDiagProj X ∈ Omega)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hpos : 0 < lam1 ∨ 0 < lam2)
    {Xstar : Matrix (Σ k, Idx k) (Σ k, Jdx k) ℝ} (hXstar_mem : Xstar ∈ Omega)
    (hfit : Z = D * Xstar) (hmin : IsMinOn (oenscObj Z D lam1 lam2) Omega Xstar) :
    blockDiagProj Xstar = Xstar :=
  ebd_general hS hZ hD
    (fun X => ⟨elasticNetPenalty_blockDiagProj_le hlam1 hlam2 X,
      (elasticNetPenalty_blockDiagProj_eq_iff hlam1 hlam2 hpos X).mp⟩)
    hOmega hXstar_mem hfit hmin

end FintypeBlocks

/-- Counterexample showing that Theorem 2.1 fails without dictionary
alignment (e.g., self-expressiveness $D = Z$): for orthogonal $1$-dimensional subspaces
$\mathcal{S}_0 = \mathbb{R} e_0$, $\mathcal{S}_1 = \mathbb{R} e_1$ in $\mathbb{R}^2$,
$Z = I_2$, $\Omega = \mathrm{Set.univ}$, and $\lambda_1 = \lambda_2 = \frac{1}{8}$, the
swapped dictionary $D = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ yields a unique global
minimizer $X^* = \begin{pmatrix} 0 & 8/9 \\ 8/9 & 0 \end{pmatrix}$ with $X^{*B} = 0 \neq X^*$. -/
theorem erratum1_non_block_diag_without_self_expressiveness :
    ∃ (S : Fin 2 → Submodule ℝ (Fin 2 → ℝ))
      (Z D : Matrix (Fin 2) (Σ _ : Fin 2, Unit) ℝ)
      (Xstar : Matrix (Σ _ : Fin 2, Unit) (Σ _ : Fin 2, Unit) ℝ),
      iSupIndep S ∧
      (∀ (k : Fin 2) (j : Unit), (fun r => Z r ⟨k, j⟩) ∈ S k) ∧
      (∀ X ∈ (Set.univ : Set (Matrix (Σ _ : Fin 2, Unit) (Σ _ : Fin 2, Unit) ℝ)),
        blockDiagProj X ∈ (Set.univ : Set _)) ∧
      IsMinOn (oenscObj Z D (1 / 8) (1 / 8)) Set.univ Xstar ∧
      blockDiagProj Xstar ≠ Xstar := by
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  let S : Fin 2 → Submodule ℝ (Fin 2 → ℝ) := ![Submodule.span ℝ {e₀}, Submodule.span ℝ {e₁}]
  let Z : Matrix (Fin 2) (Σ _ : Fin 2, Unit) ℝ := Matrix.of fun r c => if r = c.1 then 1 else 0
  let D : Matrix (Fin 2) (Σ _ : Fin 2, Unit) ℝ := Matrix.of fun r c => if r ≠ c.1 then 1 else 0
  let Xstar : Matrix (Σ _ : Fin 2, Unit) (Σ _ : Fin 2, Unit) ℝ :=
    Matrix.of fun a b => if a.1 ≠ b.1 then (8 / 9 : ℝ) else 0
  refine ⟨S, Z, D, Xstar, ?_, ?_, fun _ _ => trivial, ?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum k hk
    have hmem : ∀ i : Fin 2, (if i ∈ s then v i else 0) ∈ S i := fun i => by
      split_ifs with hi
      · exact hv i hi
      · exact (S i).zero_mem
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hmem 0)
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hmem 1)
    have hsum' : (if (0 : Fin 2) ∈ s then v 0 else 0) +
        (if (1 : Fin 2) ∈ s then v 1 else 0) = 0 := by
      have hite : ∑ i ∈ s, v i = ∑ i : Fin 2, (if i ∈ s then v i else 0) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hite, Fin.sum_univ_two] at hsum; exact hsum
    have hr0 := congr_fun hsum' 0
    have hr1 := congr_fun hsum' 1
    simp only [Pi.add_apply, Pi.zero_apply, ← hc₀, ← hc₁, Pi.smul_apply, smul_eq_mul,
      e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hr0 hr1
    fin_cases k <;> simp_all [show c₀ = 0 by linarith, show c₁ = 0 by linarith]
  · intro k j
    fin_cases k <;> fin_cases j
    · exact Submodule.mem_span_singleton.mpr ⟨1, by ext r; fin_cases r <;> simp [Z, e₀]⟩
    · exact Submodule.mem_span_singleton.mpr ⟨1, by ext r; fin_cases r <;> simp [Z, e₁]⟩
  · intro X _
    classical
    let i₀ : Σ _ : Fin 2, Unit := ⟨0, ()⟩
    let i₁ : Σ _ : Fin 2, Unit := ⟨1, ()⟩
    have huniv : (Finset.univ : Finset (Σ _ : Fin 2, Unit)) = {i₀, i₁} := by decide
    let termDiag : ℝ → ℝ := fun t => (9 / 16) * t ^ 2 + (1 / 8) * if t ≠ 0 then 1 else 0
    let termOff : ℝ → ℝ := fun t =>
      (1 / 2) * (1 - t) ^ 2 + (1 / 16) * t ^ 2 + (1 / 8) * if t ≠ 0 then 1 else 0
    have hexpand : ∀ Y : Matrix (Σ _ : Fin 2, Unit) (Σ _ : Fin 2, Unit) ℝ,
        oenscObj Z D (1 / 8) (1 / 8) Y =
          termDiag (Y i₀ i₀) + termDiag (Y i₁ i₁) + termOff (Y i₁ i₀) + termOff (Y i₀ i₁) := by
      intro Y
      simp only [oenscObj_def, elasticNetPenalty_def, frobNormSq_def, l0Norm_def,
        Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, huniv,
        Finset.sum_pair (by decide : i₀ ≠ i₁),
        Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Z, D, i₀, i₁,
        Matrix.of_apply, termDiag, termOff]
      by_cases h00 : Y ⟨0, ()⟩ ⟨0, ()⟩ = 0 <;> by_cases h11 : Y ⟨1, ()⟩ ⟨1, ()⟩ = 0 <;>
        by_cases h10 : Y ⟨1, ()⟩ ⟨0, ()⟩ = 0 <;> by_cases h01 : Y ⟨0, ()⟩ ⟨1, ()⟩ = 0 <;>
        simp [h00, h11, h10, h01] <;> ring
    have hdiag_bound : ∀ t : ℝ, 0 ≤ termDiag t := fun t => by
      dsimp [termDiag]; split_ifs <;> positivity
    have hoff_bound : ∀ t : ℝ, 13 / 72 ≤ termOff t := fun t => by
      dsimp [termOff]
      by_cases ht : t = 0
      · subst ht; norm_num
      · simp only [ht, not_false_eq_true, ↓reduceIte, mul_one]
        nlinarith [sq_nonneg (t - 8 / 9)]
    dsimp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq]
    rw [hexpand Xstar, hexpand X]
    have hstar_val :
        termDiag (Xstar i₀ i₀) + termDiag (Xstar i₁ i₁) +
          termOff (Xstar i₁ i₀) + termOff (Xstar i₀ i₁) = 13 / 36 := by
      simp [Xstar, i₀, i₁, termDiag, termOff]; norm_num
    linarith [hdiag_bound (X i₀ i₀), hdiag_bound (X i₁ i₁),
      hoff_bound (X i₁ i₀), hoff_bound (X i₀ i₁)]
  · intro heq
    have h01 := congr_fun (congr_fun heq ⟨0, ()⟩) ⟨1, ()⟩
    rw [blockDiagProj_apply_ne Xstar () () (by decide)] at h01
    simp only [Xstar, Matrix.of_apply, ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte] at h01
    norm_num at h01

end BlockDiagonal

end Papers.arxiv_2412_07335

end
