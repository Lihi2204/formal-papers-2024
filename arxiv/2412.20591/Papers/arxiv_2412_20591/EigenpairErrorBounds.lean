module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2412_20591.MatrixPerturbation

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Analytic Eigenpair Convergence, Theorem 2.7, and Sharpness Counterexample

This module formalizes the algebraic perturbation recurrence, power-series convergence of Bamieh's
perturbed eigenvalues and eigenvectors, Theorem 2.7, the unconditional Weyl
sorted-eigenvalue bound for general real Hermitian matrices, and the repeated-eigenvalue
eigenvector sharpness counterexample from Section 2.1 of Patrick Erik Bradley, *Local ultrametric
approximation of graph distance based Laplacian diffusion* (`arXiv:2412.20591`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20591.bamieh_recurrence_eq`: exact algebraic perturbation recurrence
  `A₀ * V_k + A₁ * V_{k - 1} = ∑_{ℓ = 0}^k V_ℓ * Λ_{k - ℓ}` under simple spectrum.
* `Papers.arxiv_2412_20591.bamiehMatrixV`, `Papers.arxiv_2412_20591.bamiehMatrixLambda`,
  `Papers.arxiv_2412_20591.bamiehEigenvalue`, `Papers.arxiv_2412_20591.bamiehEigenvector`,
  and `Papers.arxiv_2412_20591.bamiehUnitEigenvector`: convergent power-series eigenpairs of
  `A₀ + t • A₁` on `‖A₁‖ ≤ minSpectralGap lam₀ / 6`, `|t| ≤ 1`.
* `Papers.arxiv_2412_20591.bamieh_eigenpair_explicit_error_bound` and
  `Papers.arxiv_2412_20591.bamieh_eigenpair_error_bound`: uniform error bounds for eigenvalues
  and eigenvectors at `t = 1` when `‖A₁‖ < minSpectralGap lam₀ / 6` (Theorem 2.7).
* `Papers.arxiv_2412_20591.abs_eigenvalues₀_add_sub_le_frobenius_norm`,
  `Papers.arxiv_2412_20591.sorted_eigenvalue_error_bound`, and
  `Papers.arxiv_2412_20591.repeated_eigenvalue_eigenvector_counterexample`: unconditional Weyl
  sorted-eigenvalue error bound without simple spectrum, and sharpness of the simple-spectrum
  hypothesis for eigenvector approximation against a fixed eigenbasis `V₀`.

## Source correspondence

* Bamieh's higher-order recurrence — `bamieh_recurrence_eq`
* Theorem 2.7 — `affineLinearPencil_mul_bamiehMatrixV`,
  `bamieh_eigenpair_explicit_error_bound`, `bamieh_eigenpair_error_bound`,
  `sorted_eigenvalue_error_bound`, `repeated_eigenvalue_eigenvector_counterexample`

## Formalization Notes

Bamieh's recursion and Theorem 2.7
require simple spectrum (`Function.Injective lam₀`) for eigenvector convergence toward a fixed
unperturbed orthonormal eigenbasis `V₀`: while `sorted_eigenvalue_error_bound` holds for
arbitrary symmetric matrices without simplicity, `repeated_eigenvalue_eigenvector_counterexample`
shows on `A₀ = diag(0, 1, 1)` (`d_min = 1`) that for any fixed orthonormal eigenbasis `V₀` and
any `C_v > 0`, arbitrarily small positive-definite perturbations `A₁` rotate the repeated
eigenspace by `π / 4`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Topology RealInnerProductSpace

namespace Papers.arxiv_2412_20591

/-! ### Algebraic recurrence and analytic eigenpair series -/

/-- Exact algebraic perturbation recurrence for Bamieh's sequences `(V_k, Λ_k)` when `V₀` is an
orthonormal eigenbasis of `A₀` (`A₀ * V₀ = V₀ * diagonal lam₀`, `V₀ᵀ * V₀ = 1`) and `lam₀` is
injective (simple spectrum):
`A₀ * V_k + A₁ * V_{k - 1} = ∑_{ℓ = 0}^k V_ℓ * Λ_{k - ℓ}` for every `k ≥ 1`. -/
theorem bamieh_recurrence_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ : Matrix n n ℝ} (A₁ : Matrix n n ℝ) {lam₀ : n → ℝ}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) {k : ℕ} (hk : 1 ≤ k) :
    A₀ * bamiehV V₀ A₁ lam₀ k + A₁ * bamiehV V₀ A₁ lam₀ (k - 1) =
      ∑ ℓ ∈ Finset.range (k + 1), bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (k - ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hV₀_right : V₀ * V₀ᵀ = 1 := mul_eq_one_comm.mp hV₀
  have hV₀_A₀ : V₀ᵀ * A₀ = Matrix.diagonal lam₀ * V₀ᵀ := by
    calc
      V₀ᵀ * A₀ = V₀ᵀ * (A₀ * (V₀ * V₀ᵀ)) := by rw [hV₀_right, Matrix.mul_one]
      _ = V₀ᵀ * ((A₀ * V₀) * V₀ᵀ) := by rw [Matrix.mul_assoc A₀ V₀ V₀ᵀ]
      _ = (V₀ᵀ * V₀) * Matrix.diagonal lam₀ * V₀ᵀ := by rw [hA₀]; simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam₀ * V₀ᵀ := by rw [hV₀, Matrix.one_mul]
  let R : Matrix n n ℝ :=
    (∑ ℓ ∈ Finset.range (m + 1), bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ)) -
      A₁ * bamiehV V₀ A₁ lam₀ m
  have hV_eq : V₀ᵀ * bamiehV V₀ A₁ lam₀ (m + 1) = spectralGapMatrix lam₀ ⊙ (V₀ᵀ * R) := by
    rw [bamiehV_succ, ← Matrix.mul_assoc, hV₀, Matrix.one_mul]
  have hR_diag : ∀ i : n, (V₀ᵀ * R) i i = 0 := by
    intro i
    dsimp [R]
    rw [Matrix.mul_sub, Finset.mul_sum, Finset.sum_range_succ']
    simp only [bamiehV_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Matrix.sub_apply,
      Matrix.add_apply, Matrix.sum_apply]
    have h0 :
        (V₀ᵀ * (V₀ * bamiehLambda V₀ A₁ lam₀ (m + 1))) i i =
          (V₀ᵀ * A₁ * bamiehV V₀ A₁ lam₀ m) i i := by
      rw [← Matrix.mul_assoc, hV₀, Matrix.one_mul, bamiehLambda_succ, diagPart_apply_diag]
    have hrest :
        ∑ x ∈ Finset.range m,
            (V₀ᵀ * (bamiehV V₀ A₁ lam₀ (x + 1) * bamiehLambda V₀ A₁ lam₀ (m - x))) i i = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [← Matrix.mul_assoc, bamiehLambda_eq_diagonal V₀ A₁ lam₀ (m - x),
        Matrix.mul_diagonal, transpose_mul_bamiehV_diag_of_pos hV₀ A₁ lam₀ (by omega) i, zero_mul]
    rw [hrest, zero_add, h0, Matrix.mul_assoc, sub_self]
  have hcomm :
      Matrix.diagonal lam₀ * (V₀ᵀ * bamiehV V₀ A₁ lam₀ (m + 1)) -
          (V₀ᵀ * bamiehV V₀ A₁ lam₀ (m + 1)) * Matrix.diagonal lam₀ =
        V₀ᵀ * R := by
    rw [hV_eq]
    ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.hadamard_apply]
    by_cases hij : i = j
    · subst hij
      simp [spectralGapMatrix_diag, hR_diag i]
    · have hne : lam₀ i ≠ lam₀ j := hinj.ne hij
      have hsub_ne : lam₀ i - lam₀ j ≠ 0 := sub_ne_zero.mpr hne
      rw [spectralGapMatrix_of_ne lam₀ hne]
      calc
        lam₀ i * ((lam₀ i - lam₀ j)⁻¹ * (V₀ᵀ * R) i j) -
            (lam₀ i - lam₀ j)⁻¹ * (V₀ᵀ * R) i j * lam₀ j
          = ((lam₀ i - lam₀ j) * (lam₀ i - lam₀ j)⁻¹) * (V₀ᵀ * R) i j := by ring
        _ = (V₀ᵀ * R) i j := by rw [mul_inv_cancel₀ hsub_ne, one_mul]
  suffices hleft :
      V₀ᵀ * (A₀ * bamiehV V₀ A₁ lam₀ (m + 1) + A₁ * bamiehV V₀ A₁ lam₀ m) =
        V₀ᵀ * (∑ ℓ ∈ Finset.range (m + 1 + 1),
          bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ)) by
    calc
      A₀ * bamiehV V₀ A₁ lam₀ (m + 1) + A₁ * bamiehV V₀ A₁ lam₀ m
        = (V₀ * V₀ᵀ) * (A₀ * bamiehV V₀ A₁ lam₀ (m + 1) + A₁ * bamiehV V₀ A₁ lam₀ m) := by
          rw [hV₀_right, Matrix.one_mul]
      _ = V₀ * (V₀ᵀ * (A₀ * bamiehV V₀ A₁ lam₀ (m + 1) + A₁ * bamiehV V₀ A₁ lam₀ m)) :=
          Matrix.mul_assoc _ _ _
      _ = V₀ * (V₀ᵀ * ∑ ℓ ∈ Finset.range (m + 1 + 1),
            bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ)) := by rw [hleft]
      _ = (V₀ * V₀ᵀ) * ∑ ℓ ∈ Finset.range (m + 1 + 1),
            bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = ∑ ℓ ∈ Finset.range (m + 1 + 1),
            bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ) := by
          rw [hV₀_right, Matrix.one_mul]
  rw [Finset.sum_range_succ, Nat.sub_self, bamiehLambda_zero, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc V₀ᵀ A₀, hV₀_A₀, Matrix.mul_assoc (Matrix.diagonal lam₀),
    ← Matrix.mul_assoc V₀ᵀ (bamiehV V₀ A₁ lam₀ (m + 1))]
  have hR_expand :
      V₀ᵀ * R =
        V₀ᵀ * (∑ ℓ ∈ Finset.range (m + 1),
          bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ)) -
            V₀ᵀ * (A₁ * bamiehV V₀ A₁ lam₀ m) := by
    dsimp [R]; rw [Matrix.mul_sub]
  rw [hR_expand] at hcomm
  ext i j
  have hij := congrArg (fun M : Matrix n n ℝ ↦ M i j) hcomm
  simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
  linarith

/-- Power-series eigenvector matrix `V(t) = ∑_{k = 0}^∞ t^k • V_k`. -/
noncomputable def bamiehMatrixV {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (t : ℝ) : Matrix n n ℝ :=
  ∑' k : ℕ, t ^ k • bamiehV V₀ A₁ lam₀ k

/-- Unfolding identity for `bamiehMatrixV`. -/
theorem bamiehMatrixV_def {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (t : ℝ) :
    bamiehMatrixV V₀ A₁ lam₀ t = ∑' k : ℕ, t ^ k • bamiehV V₀ A₁ lam₀ k :=
  rfl

@[simp, grind =]
theorem bamiehMatrixV_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) :
    bamiehMatrixV V₀ A₁ lam₀ 0 = V₀ := by
  rw [bamiehMatrixV, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- Power-series diagonal eigenvalue matrix `Λ(t) = ∑_{k = 0}^∞ t^k • Λ_k`. -/
noncomputable def bamiehMatrixLambda {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (t : ℝ) : Matrix n n ℝ :=
  ∑' k : ℕ, t ^ k • bamiehLambda V₀ A₁ lam₀ k

/-- Unfolding identity for `bamiehMatrixLambda`. -/
theorem bamiehMatrixLambda_def {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (t : ℝ) :
    bamiehMatrixLambda V₀ A₁ lam₀ t = ∑' k : ℕ, t ^ k • bamiehLambda V₀ A₁ lam₀ k :=
  rfl

@[simp, grind =]
theorem bamiehMatrixLambda_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) :
    bamiehMatrixLambda V₀ A₁ lam₀ 0 = Matrix.diagonal lam₀ := by
  rw [bamiehMatrixLambda, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- `j`-th perturbed eigenvalue power series `λ_j(t) = ∑_{k = 0}^∞ (Λ_k)_{jj} t^k`. -/
noncomputable def bamiehEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) (t : ℝ) : ℝ :=
  ∑' k : ℕ, bamiehLambda V₀ A₁ lam₀ k j j * t ^ k

/-- Unfolding identity for `bamiehEigenvalue`. -/
theorem bamiehEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) (t : ℝ) :
    bamiehEigenvalue V₀ A₁ lam₀ j t = ∑' k : ℕ, bamiehLambda V₀ A₁ lam₀ k j j * t ^ k :=
  rfl

@[simp, grind =]
theorem bamiehEigenvalue_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) :
    bamiehEigenvalue V₀ A₁ lam₀ j 0 = lam₀ j := by
  rw [bamiehEigenvalue, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

/-- `j`-th perturbed eigenvector `v_j(t)` in `EuclideanSpace ℝ n`, defined as the `j`-th column of
`bamiehMatrixV V₀ A₁ lam₀ t`. -/
noncomputable def bamiehEigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) (t : ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ bamiehMatrixV V₀ A₁ lam₀ t i j)

/-- Unfolding identity for `bamiehEigenvector`. -/
theorem bamiehEigenvector_def {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) (t : ℝ) :
    bamiehEigenvector V₀ A₁ lam₀ j t = WithLp.toLp 2 (fun i ↦ bamiehMatrixV V₀ A₁ lam₀ t i j) :=
  rfl

@[simp, grind =]
theorem bamiehEigenvector_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) :
    bamiehEigenvector V₀ A₁ lam₀ j 0 = WithLp.toLp 2 (fun i ↦ V₀ i j) := by
  simp [bamiehEigenvector]

/-- Unit-normalized `j`-th perturbed eigenvector `‖v_j(t)‖⁻¹ • v_j(t)` in `EuclideanSpace ℝ n`. -/
noncomputable def bamiehUnitEigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) (t : ℝ) : EuclideanSpace ℝ n :=
  ‖bamiehEigenvector V₀ A₁ lam₀ j t‖⁻¹ • bamiehEigenvector V₀ A₁ lam₀ j t

/-- Unfolding identity for `bamiehUnitEigenvector`. -/
theorem bamiehUnitEigenvector_def {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (j : n) (t : ℝ) :
    bamiehUnitEigenvector V₀ A₁ lam₀ j t =
      ‖bamiehEigenvector V₀ A₁ lam₀ j t‖⁻¹ • bamiehEigenvector V₀ A₁ lam₀ j t :=
  rfl

private lemma continuous_matrix_entry {n : Type*} [Finite n] (i j : n) :
    Continuous (fun M : Matrix n n ℝ ↦ M i j) := by
  let _ := Fintype.ofFinite n
  refine LipschitzWith.continuous (K := 1) fun M N ↦ ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact Matrix.norm_apply_le_frobenius_norm (M - N) i j

private lemma matrix_tsum_apply {n : Type*} [Finite n] {f : ℕ → Matrix n n ℝ}
    (hf : Summable f) (i j : n) :
    (∑' k : ℕ, f k) i j = ∑' k : ℕ, f k i j := by
  let ev : Matrix n n ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact (hf.hasSum.map ev (continuous_matrix_entry i j)).tsum_eq.symm

/-- Absolute Frobenius-norm summability of `t^k • V_k` whenever `‖A₁‖ ≤ minSpectralGap lam₀ / 6`
and `|t| ≤ 1`. -/
theorem summable_norm_bamiehV_smul {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} (hV₀ : V₀ᵀ * V₀ = 1)
    (hgap : 0 < minSpectralGap lam₀) (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6)
    {t : ℝ} (ht : |t| ≤ 1) :
    Summable (fun k : ℕ ↦ ‖t ^ k • bamiehV V₀ A₁ lam₀ k‖) := by
  let r : ℝ := |t| * (minSpectralGap lam₀)⁻¹ * ‖A₁‖
  have hr0 : 0 ≤ r := by positivity
  have hr6 : r ≤ 1 / 6 := by
    dsimp [r]
    calc
      |t| * (minSpectralGap lam₀)⁻¹ * ‖A₁‖
        ≤ 1 * (minSpectralGap lam₀)⁻¹ * (minSpectralGap lam₀ / 6) := by
          gcongr
      _ = 1 / 6 := by field_simp [hgap.ne']
  have hmaj : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr6))
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc
    |t| ^ (k + 1) * ‖bamiehV V₀ A₁ lam₀ (k + 1)‖
      ≤ |t| ^ (k + 1) *
          ((perturbationCoeff (k + 1) : ℝ) * (minSpectralGap lam₀)⁻¹ ^ (k + 1) *
            ‖A₁‖ ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_bamiehV_le hV₀ A₁ hgap (by omega))
          (by positivity)
    _ = (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1) := by dsimp [r]; ring

/-- Absolute Frobenius-norm summability of `t^k • Λ_k` whenever `‖A₁‖ ≤ minSpectralGap lam₀ / 6`
and `|t| ≤ 1`. -/
theorem summable_norm_bamiehLambda_smul {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} (hV₀ : V₀ᵀ * V₀ = 1)
    (hgap : 0 < minSpectralGap lam₀) (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6)
    {t : ℝ} (ht : |t| ≤ 1) :
    Summable (fun k : ℕ ↦ ‖t ^ k • bamiehLambda V₀ A₁ lam₀ k‖) := by
  let r : ℝ := |t| * (minSpectralGap lam₀)⁻¹ * ‖A₁‖
  have hr0 : 0 ≤ r := by positivity
  have hr6 : r ≤ 1 / 6 := by
    dsimp [r]
    calc
      |t| * (minSpectralGap lam₀)⁻¹ * ‖A₁‖
        ≤ 1 * (minSpectralGap lam₀)⁻¹ * (minSpectralGap lam₀ / 6) := by
          gcongr
      _ = 1 / 6 := by field_simp [hgap.ne']
  rw [← summable_nat_add_iff 2]
  have hmaj : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr6))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hmaj.mul_left (|t| * ‖A₁‖))
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc
    |t| ^ (k + 2) * ‖bamiehLambda V₀ A₁ lam₀ (k + 2)‖
      ≤ |t| ^ (k + 2) *
          ((perturbationCoeff (k + 1) : ℝ) * (minSpectralGap lam₀)⁻¹ ^ (k + 1) *
            ‖A₁‖ ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_bamiehLambda_succ_le hV₀ A₁ hgap (by omega))
          (by positivity)
    _ = |t| * ‖A₁‖ * ((perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) := by dsimp [r]; ring

/-- Diagonal characterization `Λ(t) = Matrix.diagonal (fun j ↦ bamiehEigenvalue V₀ A₁ lam₀ j t)`
on the convergence disk `‖A₁‖ ≤ minSpectralGap lam₀ / 6`, `|t| ≤ 1`. -/
theorem bamiehMatrixLambda_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} (hV₀ : V₀ᵀ * V₀ = 1)
    (hgap : 0 < minSpectralGap lam₀) (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6)
    {t : ℝ} (ht : |t| ≤ 1) :
    bamiehMatrixLambda V₀ A₁ lam₀ t =
      Matrix.diagonal (fun j ↦ bamiehEigenvalue V₀ A₁ lam₀ j t) := by
  have hsum : Summable (fun k : ℕ ↦ t ^ k • bamiehLambda V₀ A₁ lam₀ k) :=
    (summable_norm_bamiehLambda_smul hV₀ hgap hA₁ ht).of_norm
  ext i j
  rw [bamiehMatrixLambda, matrix_tsum_apply hsum i j]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, bamiehEigenvalue]
    exact tsum_congr fun k ↦ by simp [mul_comm]
  · rw [Matrix.diagonal_apply_ne _ hij]
    simp [hij]

/-- Convergent matrix eigenpair equation `(A₀ + t • A₁) * V(t) = V(t) * Λ(t)` for all `|t| ≤ 1`
when `A₀ * V₀ = V₀ * diagonal lam₀`, `V₀ᵀ * V₀ = 1`, `lam₀` is injective, and
`‖A₁‖ ≤ minSpectralGap lam₀ / 6`. -/
theorem affineLinearPencil_mul_bamiehMatrixV {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6) {t : ℝ} (ht : |t| ≤ 1) :
    affineLinearPencil A₀ A₁ t * bamiehMatrixV V₀ A₁ lam₀ t =
      bamiehMatrixV V₀ A₁ lam₀ t * bamiehMatrixLambda V₀ A₁ lam₀ t := by
  let f : ℕ → Matrix n n ℝ := fun k ↦ t ^ k • bamiehV V₀ A₁ lam₀ k
  let g : ℕ → Matrix n n ℝ := fun k ↦ t ^ k • bamiehLambda V₀ A₁ lam₀ k
  have hf_norm : Summable (fun k ↦ ‖f k‖) := summable_norm_bamiehV_smul hV₀ hgap hA₁ ht
  have hg_norm : Summable (fun k ↦ ‖g k‖) := summable_norm_bamiehLambda_smul hV₀ hgap hA₁ ht
  have hprod :
      bamiehMatrixV V₀ A₁ lam₀ t * bamiehMatrixLambda V₀ A₁ lam₀ t =
        ∑' k : ℕ, ∑ ℓ ∈ Finset.range (k + 1), f ℓ * g (k - ℓ) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  have hcauchy_sum : Summable (fun k : ℕ ↦ ∑ ℓ ∈ Finset.range (k + 1), f ℓ * g (k - ℓ)) :=
    (summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).of_norm
  rw [hprod, hcauchy_sum.tsum_eq_zero_add]
  have hzero_term : (∑ ℓ ∈ Finset.range 1, f ℓ * g (0 - ℓ)) = A₀ * f 0 := by
    simp [f, g, hA₀]
  have hsucc_term :
      ∀ k : ℕ,
        (∑ ℓ ∈ Finset.range (k + 1 + 1), f ℓ * g (k + 1 - ℓ)) =
          A₀ * f (k + 1) + (t • A₁) * f k := by
    intro k
    have hfactor :
        (∑ ℓ ∈ Finset.range (k + 2), f ℓ * g (k + 1 - ℓ)) =
          t ^ (k + 1) • ∑ ℓ ∈ Finset.range (k + 2),
            bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (k + 1 - ℓ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ_le : ℓ ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      dsimp [f, g]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, Nat.add_sub_cancel' hℓ_le]
    rw [hfactor, ← bamieh_recurrence_eq A₁ hA₀ hV₀ hinj (by omega : 1 ≤ k + 1)]
    dsimp [f]
    rw [smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
  simp_rw [hzero_term, hsucc_term]
  have hA₀_sum : Summable (fun k : ℕ ↦ A₀ * f k) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hf_norm.mul_left ‖A₀‖))
    exact Matrix.frobenius_norm_mul A₀ (f k)
  have hA₁_sum : Summable (fun k : ℕ ↦ (t • A₁) * f k) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hf_norm.mul_left ‖t • A₁‖))
    exact Matrix.frobenius_norm_mul (t • A₁) (f k)
  have hA₀_shift : Summable (fun k : ℕ ↦ A₀ * f (k + 1)) :=
    (summable_nat_add_iff 1).mpr hA₀_sum
  rw [hA₀_shift.tsum_add hA₁_sum, ← add_assoc, ← hA₀_sum.tsum_eq_zero_add]
  change affineLinearPencil A₀ A₁ t * (∑' k : ℕ, f k) =
    (∑' k : ℕ, A₀ * f k) + ∑' k : ℕ, (t • A₁) * f k
  rw [affineLinearPencil_def, Matrix.add_mul]
  congr 1
  · exact (hf_norm.of_norm.hasSum.mul_left A₀).tsum_eq.symm
  · exact (hf_norm.of_norm.hasSum.mul_left (t • A₁)).tsum_eq.symm

/-- Columnwise eigenvector identity `A(t) *ᵥ v_j(t) = λ_j(t) • v_j(t)` for every `j : n` and
`|t| ≤ 1` when `‖A₁‖ ≤ minSpectralGap lam₀ / 6`. -/
theorem affineLinearPencil_mulVec_bamiehEigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6) (j : n) {t : ℝ} (ht : |t| ≤ 1) :
    affineLinearPencil A₀ A₁ t *ᵥ (bamiehEigenvector V₀ A₁ lam₀ j t).ofLp =
      bamiehEigenvalue V₀ A₁ lam₀ j t • (bamiehEigenvector V₀ A₁ lam₀ j t).ofLp := by
  have hmat := affineLinearPencil_mul_bamiehMatrixV hA₀ hV₀ hinj hgap hA₁ ht
  rw [bamiehMatrixLambda_eq_diagonal hV₀ hgap hA₁ ht] at hmat
  ext i
  have hentry := congrArg (fun M : Matrix n n ℝ ↦ M i j) hmat
  rw [Matrix.mul_diagonal] at hentry
  simpa [bamiehEigenvector, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    mul_comm (bamiehEigenvalue V₀ A₁ lam₀ j t)] using hentry

private lemma frobenius_norm_sq' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [sq]

private lemma euclidean_col_norm_le_frobenius_norm {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (j : n) :
    ‖WithLp.toLp 2 (fun i ↦ M i j)‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq']
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun j' _ ↦ sq_nonneg (M i j')) (Finset.mem_univ j)

private lemma euclidean_col_norm_of_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (j : n) :
    ‖WithLp.toLp 2 (fun i ↦ V₀ i j)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hjj : (V₀ᵀ * V₀) j j = 1 := by rw [hV₀, Matrix.one_apply_eq]
  rw [← hjj, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq]

private lemma inv_one_add_six_div_ge_half {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hlt : a < d / 6) :
    1 ≤ 2 * (1 + a / (d / 6))⁻¹ := by
  have hd6 : 0 < d / 6 := by linarith
  have hdiv_lt : a / (d / 6) < 1 := (div_lt_one hd6).mpr hlt
  have hden_pos : 0 < 1 + a / (d / 6) := by positivity
  have hden_lt : 1 + a / (d / 6) < 2 := by linarith
  rw [← div_eq_mul_inv, one_le_div hden_pos]
  linarith

/-- Strict proximity bound `‖v_j(1) - v_{0, j}‖ < 1` at `t = 1` whenever
`‖A₁‖ ≤ minSpectralGap lam₀ / 6`. -/
theorem norm_bamiehEigenvector_one_sub_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} (hV₀ : V₀ᵀ * V₀ = 1)
    (hgap : 0 < minSpectralGap lam₀) (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6) (j : n) :
    ‖bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ < 1 := by
  let r : ℝ := (minSpectralGap lam₀)⁻¹ * ‖A₁‖
  have hr0 : 0 ≤ r := by positivity
  have hr6 : r ≤ 1 / 6 := by
    dsimp [r]
    calc
      (minSpectralGap lam₀)⁻¹ * ‖A₁‖ ≤ (minSpectralGap lam₀)⁻¹ * (minSpectralGap lam₀ / 6) :=
        mul_le_mul_of_nonneg_left hA₁ (inv_nonneg.mpr hgap.le)
      _ = 1 / 6 := by field_simp [hgap.ne']
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(1 : ℝ) ^ k • bamiehV V₀ A₁ lam₀ k‖) :=
    summable_norm_bamiehV_smul hV₀ hgap hA₁ (by norm_num)
  have htail_norm : Summable (fun k : ℕ ↦ ‖bamiehV V₀ A₁ lam₀ (k + 1)‖) := by
    simpa using (summable_nat_add_iff 1).mpr hsum_norm
  have hsplit :
      bamiehMatrixV V₀ A₁ lam₀ 1 - V₀ = ∑' k : ℕ, bamiehV V₀ A₁ lam₀ (k + 1) := by
    have h0 := hsum_norm.of_norm.tsum_eq_zero_add
    simp only [one_pow, one_smul, bamiehV_zero] at h0
    rw [bamiehMatrixV]
    simp only [one_pow, one_smul]
    exact h0 ▸ add_sub_cancel_left V₀ (∑' k : ℕ, bamiehV V₀ A₁ lam₀ (k + 1))
  have hvec :
      bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j) =
        WithLp.toLp 2 (fun i ↦ (bamiehMatrixV V₀ A₁ lam₀ 1 - V₀) i j) := by
    ext i; simp [bamiehEigenvector]
  have hmaj : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr6))
  calc
    ‖bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖
      ≤ ‖bamiehMatrixV V₀ A₁ lam₀ 1 - V₀‖ := by
        rw [hvec]; exact euclidean_col_norm_le_frobenius_norm _ j
    _ = ‖∑' k : ℕ, bamiehV V₀ A₁ lam₀ (k + 1)‖ := by rw [hsplit]
    _ ≤ ∑' k : ℕ, ‖bamiehV V₀ A₁ lam₀ (k + 1)‖ := norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' k : ℕ, (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1) := by
        refine htail_norm.tsum_le_tsum (fun k ↦ ?_) hmaj
        refine (frobenius_norm_bamiehV_le hV₀ A₁ hgap (by omega)).trans_eq ?_
        dsimp [r]; ring
    _ < 1 := tsum_perturbationCoeff_succ_lt_one hr0 hr6

/-- Nonvanishing of the perturbed eigenvector `bamiehEigenvector V₀ A₁ lam₀ j 1 ≠ 0` whenever
`‖A₁‖ ≤ minSpectralGap lam₀ / 6`. -/
theorem bamiehEigenvector_one_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} (hV₀ : V₀ᵀ * V₀ = 1)
    (hgap : 0 < minSpectralGap lam₀) (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6) (j : n) :
    bamiehEigenvector V₀ A₁ lam₀ j 1 ≠ 0 := by
  intro hzero
  have hlt := norm_bamiehEigenvector_one_sub_lt_one hV₀ hgap hA₁ j
  rw [hzero, zero_sub, norm_neg, euclidean_col_norm_of_transpose_mul_self hV₀ j] at hlt
  exact lt_irrefl 1 hlt

/-- Unit Euclidean norm `‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1‖ = 1` whenever
`‖A₁‖ ≤ minSpectralGap lam₀ / 6`. -/
theorem norm_bamiehUnitEigenvector_one {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} (hV₀ : V₀ᵀ * V₀ = 1)
    (hgap : 0 < minSpectralGap lam₀) (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6) (j : n) :
    ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1‖ = 1 := by
  have hne := bamiehEigenvector_one_ne_zero hV₀ hgap hA₁ j
  rw [bamiehUnitEigenvector, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Explicit quantitative eigenpair convergence and error bounds with constants `C_λ = 4` and
`C_v = 24 / minSpectralGap lam₀` for every perturbation `A₁` satisfying
`‖A₁‖ < minSpectralGap lam₀ / 6`. -/
theorem bamieh_eigenpair_explicit_error_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hA₁ : ‖A₁‖ < minSpectralGap lam₀ / 6) (j : n) :
    (A₀ + A₁) *ᵥ (bamiehEigenvector V₀ A₁ lam₀ j 1).ofLp =
        bamiehEigenvalue V₀ A₁ lam₀ j 1 • (bamiehEigenvector V₀ A₁ lam₀ j 1).ofLp ∧
      (A₀ + A₁) *ᵥ (bamiehUnitEigenvector V₀ A₁ lam₀ j 1).ofLp =
        bamiehEigenvalue V₀ A₁ lam₀ j 1 • (bamiehUnitEigenvector V₀ A₁ lam₀ j 1).ofLp ∧
      ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1‖ = 1 ∧
      |bamiehEigenvalue V₀ A₁ lam₀ j 1 - lam₀ j| ≤
        4 * ‖A₁‖ * (1 + ‖A₁‖ / (minSpectralGap lam₀ / 6))⁻¹ ∧
      ‖bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ ≤
        (24 / minSpectralGap lam₀) * ‖A₁‖ * (1 + ‖A₁‖ / (minSpectralGap lam₀ / 6))⁻¹ ∧
      ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ ≤
        (24 / minSpectralGap lam₀) * ‖A₁‖ * (1 + ‖A₁‖ / (minSpectralGap lam₀ / 6))⁻¹ := by
  let d := minSpectralGap lam₀
  let r := d⁻¹ * ‖A₁‖
  have hr0 : 0 ≤ r := by positivity
  have hr6 : r ≤ 1 / 6 := by
    dsimp [r, d]
    calc
      (minSpectralGap lam₀)⁻¹ * ‖A₁‖ ≤ (minSpectralGap lam₀)⁻¹ * (minSpectralGap lam₀ / 6) :=
        mul_le_mul_of_nonneg_left hA₁.le (inv_nonneg.mpr hgap.le)
      _ = 1 / 6 := by field_simp [hgap.ne']
  have hinv_ge : 1 ≤ 2 * (1 + ‖A₁‖ / (d / 6))⁻¹ :=
    inv_one_add_six_div_ge_half (norm_nonneg A₁) hgap hA₁
  have heig_eq :
      (A₀ + A₁) *ᵥ (bamiehEigenvector V₀ A₁ lam₀ j 1).ofLp =
        bamiehEigenvalue V₀ A₁ lam₀ j 1 • (bamiehEigenvector V₀ A₁ lam₀ j 1).ofLp := by
    simpa using affineLinearPencil_mulVec_bamiehEigenvector hA₀ hV₀ hinj hgap hA₁.le j
      (t := 1) (by norm_num)
  have hunit_eig_eq :
      (A₀ + A₁) *ᵥ (bamiehUnitEigenvector V₀ A₁ lam₀ j 1).ofLp =
        bamiehEigenvalue V₀ A₁ lam₀ j 1 • (bamiehUnitEigenvector V₀ A₁ lam₀ j 1).ofLp := by
    rw [bamiehUnitEigenvector, WithLp.ofLp_smul, Matrix.mulVec_smul, heig_eq, smul_comm]
  have hunit_norm : ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1‖ = 1 :=
    norm_bamiehUnitEigenvector_one hV₀ hgap hA₁.le j
  have heig_bound : |bamiehEigenvalue V₀ A₁ lam₀ j 1 - lam₀ j| ≤
      4 * ‖A₁‖ * (1 + ‖A₁‖ / (d / 6))⁻¹ := by
    have hL_norm : Summable (fun k : ℕ ↦ ‖(1 : ℝ) ^ k • bamiehLambda V₀ A₁ lam₀ k‖) :=
      summable_norm_bamiehLambda_smul hV₀ hgap hA₁.le (by norm_num)
    have hjj_norm : Summable (fun k : ℕ ↦ ‖bamiehLambda V₀ A₁ lam₀ k j j‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hL_norm
      simpa using Matrix.norm_apply_le_frobenius_norm (bamiehLambda V₀ A₁ lam₀ k) j j
    have hsplit := hjj_norm.of_norm.tsum_eq_zero_add
    have hval : bamiehEigenvalue V₀ A₁ lam₀ j 1 - lam₀ j =
        ∑' k : ℕ, bamiehLambda V₀ A₁ lam₀ (k + 1) j j := by
      rw [bamiehEigenvalue]
      simp only [one_pow, mul_one]
      rw [hsplit]
      simp
    have htail_norm : Summable (fun k : ℕ ↦ ‖bamiehLambda V₀ A₁ lam₀ (k + 1) j j‖) :=
      (summable_nat_add_iff 1).mpr hjj_norm
    have hbase := summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr6)
    have hmaj : Summable (fun k : ℕ ↦ ‖A₁‖ * ((perturbationCoeff k : ℝ) * r ^ k)) :=
      hbase.mul_left ‖A₁‖
    have hle_two : |bamiehEigenvalue V₀ A₁ lam₀ j 1 - lam₀ j| ≤ 2 * ‖A₁‖ := by
      rw [hval, ← Real.norm_eq_abs]
      calc
        ‖∑' k : ℕ, bamiehLambda V₀ A₁ lam₀ (k + 1) j j‖
          ≤ ∑' k : ℕ, ‖bamiehLambda V₀ A₁ lam₀ (k + 1) j j‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' k : ℕ, ‖A₁‖ * ((perturbationCoeff k : ℝ) * r ^ k) := by
            refine htail_norm.tsum_le_tsum (fun k ↦ ?_) hmaj
            refine (Matrix.norm_apply_le_frobenius_norm _ j j).trans ?_
            rcases k with _ | m
            · simpa using frobenius_norm_bamiehLambda_one_le hV₀ A₁ lam₀
            · refine (frobenius_norm_bamiehLambda_succ_le hV₀ A₁ hgap (by omega)).trans_eq ?_
              dsimp [r, d]; ring
        _ = ‖A₁‖ * ∑' k : ℕ, (perturbationCoeff k : ℝ) * r ^ k := hbase.tsum_mul_left ‖A₁‖
        _ ≤ ‖A₁‖ * 2 :=
            mul_le_mul_of_nonneg_left (tsum_perturbationCoeff_le_two hr0 hr6) (norm_nonneg _)
        _ = 2 * ‖A₁‖ := by ring
    calc
      |bamiehEigenvalue V₀ A₁ lam₀ j 1 - lam₀ j|
        ≤ 2 * ‖A₁‖ * 1 := by linarith
      _ ≤ 2 * ‖A₁‖ * (2 * (1 + ‖A₁‖ / (d / 6))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ = 4 * ‖A₁‖ * (1 + ‖A₁‖ / (d / 6))⁻¹ := by ring
  have hvec_raw :
      ‖bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ ≤ 6 * r := by
    have hsum_norm : Summable (fun k : ℕ ↦ ‖(1 : ℝ) ^ k • bamiehV V₀ A₁ lam₀ k‖) :=
      summable_norm_bamiehV_smul hV₀ hgap hA₁.le (by norm_num)
    have htail_norm : Summable (fun k : ℕ ↦ ‖bamiehV V₀ A₁ lam₀ (k + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr hsum_norm
    have hsplit :
        bamiehMatrixV V₀ A₁ lam₀ 1 - V₀ = ∑' k : ℕ, bamiehV V₀ A₁ lam₀ (k + 1) := by
      have h0 := hsum_norm.of_norm.tsum_eq_zero_add
      simp only [one_pow, one_smul, bamiehV_zero] at h0
      rw [bamiehMatrixV]
      simp only [one_pow, one_smul]
      exact h0 ▸ add_sub_cancel_left V₀ (∑' k : ℕ, bamiehV V₀ A₁ lam₀ (k + 1))
    have hvec :
        bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j) =
          WithLp.toLp 2 (fun i ↦ (bamiehMatrixV V₀ A₁ lam₀ 1 - V₀) i j) := by
      ext i; simp [bamiehEigenvector]
    have hmaj : Summable (fun k : ℕ ↦ (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr
        (summable_perturbationCoeff_mul_pow (by rw [abs_of_nonneg hr0]; exact hr6))
    calc
      ‖bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖
        ≤ ‖bamiehMatrixV V₀ A₁ lam₀ 1 - V₀‖ := by
          rw [hvec]; exact euclidean_col_norm_le_frobenius_norm _ j
      _ = ‖∑' k : ℕ, bamiehV V₀ A₁ lam₀ (k + 1)‖ := by rw [hsplit]
      _ ≤ ∑' k : ℕ, ‖bamiehV V₀ A₁ lam₀ (k + 1)‖ := norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' k : ℕ, (perturbationCoeff (k + 1) : ℝ) * r ^ (k + 1) := by
          refine htail_norm.tsum_le_tsum (fun k ↦ ?_) hmaj
          refine (frobenius_norm_bamiehV_le hV₀ A₁ hgap (by omega)).trans_eq ?_
          dsimp [r, d]; ring
      _ ≤ 6 * r := tsum_perturbationCoeff_succ_le_six_mul hr0 hr6
  have hunit_raw :
      ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ ≤ 12 * r := by
    let v := bamiehEigenvector V₀ A₁ lam₀ j 1
    let v₀ := WithLp.toLp 2 (fun i ↦ V₀ i j)
    have hv_ne : v ≠ 0 := bamiehEigenvector_one_ne_zero hV₀ hgap hA₁.le j
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv₀_norm : ‖v₀‖ = 1 := euclidean_col_norm_of_transpose_mul_self hV₀ j
    have hscale_diff : ‖‖v‖⁻¹ • v - v‖ ≤ ‖v - v₀‖ := by
      have hsmul : ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v := by rw [sub_smul, one_smul]
      rw [hsmul, norm_smul, Real.norm_eq_abs]
      calc
        |‖v‖⁻¹ - 1| * ‖v‖ = |‖v‖⁻¹ - 1| * |‖v‖| := by rw [abs_of_pos hv_pos]
        _ = |(‖v‖⁻¹ - 1) * ‖v‖| := (abs_mul _ _).symm
        _ = |‖v‖ - ‖v₀‖| := by
            rw [sub_mul, inv_mul_cancel₀ hv_pos.ne', one_mul, ← hv₀_norm, abs_sub_comm]
        _ ≤ ‖v - v₀‖ := abs_norm_sub_norm_le v v₀
    have htri : ‖‖v‖⁻¹ • v - v₀‖ ≤ 2 * ‖v - v₀‖ := by
      calc
        ‖‖v‖⁻¹ • v - v₀‖ = ‖(‖v‖⁻¹ • v - v) + (v - v₀)‖ := by abel_nf
        _ ≤ ‖‖v‖⁻¹ • v - v‖ + ‖v - v₀‖ := norm_add_le _ _
        _ ≤ 2 * ‖v - v₀‖ := by linarith
    calc
      ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1 - v₀‖ ≤ 2 * ‖v - v₀‖ := htri
      _ ≤ 12 * r := by linarith [hvec_raw]
  have h12_to_24 : 12 * r ≤ (24 / d) * ‖A₁‖ * (1 + ‖A₁‖ / (d / 6))⁻¹ := by
    calc
      12 * r = (12 / d) * ‖A₁‖ * 1 := by dsimp [r]; ring
      _ ≤ (12 / d) * ‖A₁‖ * (2 * (1 + ‖A₁‖ / (d / 6))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ = (24 / d) * ‖A₁‖ * (1 + ‖A₁‖ / (d / 6))⁻¹ := by ring
  refine ⟨heig_eq, hunit_eig_eq, hunit_norm, heig_bound, ?_, hunit_raw.trans h12_to_24⟩
  exact (hvec_raw.trans (by linarith : 6 * r ≤ 12 * r)).trans h12_to_24

/-- Uniform perturbation error bound for Bamieh's analytic eigenpairs at `t = 1` on `[Nontrivial n]`
with simple spectrum (`Function.Injective lam₀`): there exist constants `C_λ > 0` and `C_v > 0`
depending only on `lam₀` (independent of `A₁` and `j`) such that for every matrix `A₁` with
`‖A₁‖ < minSpectralGap lam₀ / 6` and every index `j : n`, `bamiehEigenvalue` and both
`bamiehEigenvector` and `bamiehUnitEigenvector` form genuine eigenpairs of `A₀ + A₁` satisfying
the rational-factor error bounds. -/
theorem bamieh_eigenpair_error_bound {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {A₀ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) :
    ∃ C_lam C_v : ℝ, 0 < C_lam ∧ 0 < C_v ∧
      ∀ (A₁ : Matrix n n ℝ), ‖A₁‖ < minSpectralGap lam₀ / 6 → ∀ j : n,
        (A₀ + A₁) *ᵥ (bamiehEigenvector V₀ A₁ lam₀ j 1).ofLp =
            bamiehEigenvalue V₀ A₁ lam₀ j 1 • (bamiehEigenvector V₀ A₁ lam₀ j 1).ofLp ∧
          (A₀ + A₁) *ᵥ (bamiehUnitEigenvector V₀ A₁ lam₀ j 1).ofLp =
            bamiehEigenvalue V₀ A₁ lam₀ j 1 • (bamiehUnitEigenvector V₀ A₁ lam₀ j 1).ofLp ∧
          ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1‖ = 1 ∧
          |bamiehEigenvalue V₀ A₁ lam₀ j 1 - lam₀ j| ≤
            C_lam * ‖A₁‖ * (1 + ‖A₁‖ / (minSpectralGap lam₀ / 6))⁻¹ ∧
          ‖bamiehEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ ≤
            C_v * ‖A₁‖ * (1 + ‖A₁‖ / (minSpectralGap lam₀ / 6))⁻¹ ∧
          ‖bamiehUnitEigenvector V₀ A₁ lam₀ j 1 - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ ≤
            C_v * ‖A₁‖ * (1 + ‖A₁‖ / (minSpectralGap lam₀ / 6))⁻¹ := by
  have hgap : 0 < minSpectralGap lam₀ := minSpectralGap_pos_of_injective hinj
  refine ⟨4, 24 / minSpectralGap lam₀, by norm_num, by positivity, fun A₁ hA₁ j ↦ ?_⟩
  exact bamieh_eigenpair_explicit_error_bound hA₀ hV₀ hinj hgap hA₁ j

/-! ### Unconditional Weyl sorted-eigenvalue bound and repeated-eigenvalue counterexample -/

private lemma norm_toEuclideanLin_le_frobenius_norm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ := by
  have hmul :
      Matrix.replicateCol Unit (M *ᵥ x.ofLp) = M * Matrix.replicateCol Unit x.ofLp := by
    ext i u
    simp [Matrix.replicateCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hrep : ‖Matrix.toEuclideanLin M x‖ = ‖Matrix.replicateCol Unit (M *ᵥ x.ofLp)‖ := by
    change ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ = ‖Matrix.replicateCol Unit (M *ᵥ x.ofLp)‖
    rw [Matrix.frobenius_norm_replicateCol]
  rw [hrep, hmul]
  exact (Matrix.frobenius_norm_mul M (Matrix.replicateCol Unit x.ofLp)).trans_eq
    (by rw [Matrix.frobenius_norm_replicateCol])

/-- Unconditional Weyl perturbation bound in Frobenius norm for sorted eigenvalues of real
Hermitian matrices, requiring neither simple spectrum nor smallness of `‖A₁‖`. -/
theorem abs_eigenvalues₀_add_sub_le_frobenius_norm {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (k : Fin (Fintype.card n)) :
    |(hA₀.add hA₁).eigenvalues₀ k - hA₀.eigenvalues₀ k| ≤ ‖A₁‖ := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA₀.add hA₁))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₀)
    finrank_euclideanSpace (fun x ↦ ?_) k
  simpa only [LinearMap.sub_apply, map_add, add_sub_cancel_left] using
    norm_toEuclideanLin_le_frobenius_norm A₁ x

/-- Unconditional sorted-eigenvalue error bound for arbitrary real Hermitian matrices `A₀, A₁`
(allowing repeated eigenvalues of `A₀`): whenever `0 < hermitianMinSpectralGap hA₀` and
`‖A₁‖ < hermitianMinSpectralGap hA₀ / 6`, each sorted eigenvalue shifts by at most
`2 * ‖A₁‖ * (1 + ‖A₁‖ / (hermitianMinSpectralGap hA₀ / 6))⁻¹`. -/
theorem sorted_eigenvalue_error_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hgap : 0 < hermitianMinSpectralGap hA₀)
    (hnorm : ‖A₁‖ < hermitianMinSpectralGap hA₀ / 6)
    (k : Fin (Fintype.card n)) :
    |(hA₀.add hA₁).eigenvalues₀ k - hA₀.eigenvalues₀ k| ≤
      2 * ‖A₁‖ * (1 + ‖A₁‖ / (hermitianMinSpectralGap hA₀ / 6))⁻¹ := by
  have hweyl := abs_eigenvalues₀_add_sub_le_frobenius_norm hA₀ hA₁ k
  have hinv := inv_one_add_six_div_ge_half (norm_nonneg A₁) hgap hnorm
  calc
    |(hA₀.add hA₁).eigenvalues₀ k - hA₀.eigenvalues₀ k|
      ≤ ‖A₁‖ * 1 := by linarith
    _ ≤ ‖A₁‖ * (2 * (1 + ‖A₁‖ / (hermitianMinSpectralGap hA₀ / 6))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv (norm_nonneg A₁)
    _ = 2 * ‖A₁‖ * (1 + ‖A₁‖ / (hermitianMinSpectralGap hA₀ / 6))⁻¹ := by ring

/-- Repeated-eigenvalue counterexample showing that the simple-spectrum hypothesis cannot be
dropped from the eigenvector error bound against a fixed orthonormal eigenbasis `V₀`: for
`A₀ = Matrix.diagonal ![0, 1, 1]` (`minSpectralGap ![0, 1, 1] = 1`), any fixed orthonormal
eigenbasis `V₀` of `A₀`, and any candidate constant `C_v > 0`, there exists a positive-definite
perturbation `A₁` with `‖A₁‖ < 1 / 6` such that `A₀ + A₁` has simple spectrum (all unit
eigenvectors determined up to sign), yet for a `1`-eigenvalue column `j` of `V₀` and every unit
eigenvector `v` of `A₀ + A₁`, `‖v - col_j(V₀)‖ > C_v * ‖A₁‖ * (1 + ‖A₁‖ / (1 / 6))⁻¹`. -/
theorem repeated_eigenvalue_eigenvector_counterexample
    (V₀ : Matrix (Fin 3) (Fin 3) ℝ) (lam₀ : Fin 3 → ℝ)
    (hA₀ : Matrix.diagonal ![0, 1, 1] * V₀ = V₀ * Matrix.diagonal lam₀)
    (hV₀ : V₀ᵀ * V₀ = 1) {C_v : ℝ} (hC : 0 < C_v) :
    minSpectralGap (![0, 1, 1] : Fin 3 → ℝ) = 1 ∧
      ∃ (A₁ : Matrix (Fin 3) (Fin 3) ℝ),
        A₁.PosDef ∧
        ‖A₁‖ < 1 / 6 ∧
        ∃ j : Fin 3, lam₀ j = 1 ∧
          ∀ (μ : ℝ) (v : EuclideanSpace ℝ (Fin 3)),
            (Matrix.diagonal ![0, 1, 1] + A₁) *ᵥ v.ofLp = μ • v.ofLp →
            ‖v‖ = 1 →
            C_v * ‖A₁‖ * (1 + ‖A₁‖ / (1 / 6))⁻¹ <
              ‖v - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 1]
  have hgap_eq : minSpectralGap (![0, 1, 1] : Fin 3 → ℝ) = 1 := by
    refine le_antisymm ?_ ?_
    · have h01 : (![0, 1, 1] : Fin 3 → ℝ) 0 ≠ (![0, 1, 1] : Fin 3 → ℝ) 1 := by norm_num
      exact (minSpectralGap_le_abs_sub h01).trans_eq (by norm_num)
    · classical
      rw [minSpectralGap_def]
      split_ifs with h
      · refine Finset.le_inf' _ _ fun p hp ↦ ?_
        have hne := (Finset.mem_filter.mp hp).2
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp_all
      · exact absurd ⟨(0, 1), by norm_num⟩ h
  refine ⟨hgap_eq, ?_⟩
  have hV₀_right : V₀ * V₀ᵀ = 1 := mul_eq_one_comm.mp hV₀
  have hdiag_eq : V₀ᵀ * A₀ * V₀ = Matrix.diagonal lam₀ := by
    calc
      V₀ᵀ * A₀ * V₀ = V₀ᵀ * (A₀ * V₀) := Matrix.mul_assoc _ _ _
      _ = (V₀ᵀ * V₀) * Matrix.diagonal lam₀ := by rw [hA₀, Matrix.mul_assoc]
      _ = Matrix.diagonal lam₀ := by rw [hV₀, Matrix.one_mul]
  have hlam_formula : ∀ k : Fin 3, lam₀ k = (V₀ 1 k) ^ 2 + (V₀ 2 k) ^ 2 := fun k ↦ by
    have hk := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M k k) hdiag_eq
    simp [A₀, Matrix.mul_apply, Fin.sum_univ_three] at hk
    linarith
  have hcol_norm : ∀ k : Fin 3, (V₀ 0 k) ^ 2 + (V₀ 1 k) ^ 2 + (V₀ 2 k) ^ 2 = 1 := fun k ↦ by
    have hk := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M k k) hV₀
    simp [Matrix.mul_apply, Fin.sum_univ_three] at hk
    linarith
  have hrow0 : (V₀ 0 0) ^ 2 + (V₀ 0 1) ^ 2 + (V₀ 0 2) ^ 2 = 1 := by
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hV₀_right
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h0
    linarith
  have hzero_prod : ∀ k : Fin 3, V₀ 0 k * lam₀ k = 0 := fun k ↦ by
    have hk := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 k) hA₀
    simpa [A₀, Matrix.mul_apply, Matrix.diagonal_apply] using hk
  have hex_j₀ : ∃ j₀ : Fin 3, lam₀ j₀ = 0 := by
    by_cases h0 : V₀ 0 0 = 0
    · by_cases h1 : V₀ 0 1 = 0
      · have h2 : V₀ 0 2 ≠ 0 := by
          intro h2; rw [h0, h1, h2] at hrow0; norm_num at hrow0
        exact ⟨2, (mul_eq_zero.mp (hzero_prod 2)).resolve_left h2⟩
      · exact ⟨1, (mul_eq_zero.mp (hzero_prod 1)).resolve_left h1⟩
    · exact ⟨0, (mul_eq_zero.mp (hzero_prod 0)).resolve_left h0⟩
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  have hsum_lam : lam₀ 0 + lam₀ 1 + lam₀ 2 = 2 := by
    rw [hlam_formula 0, hlam_formula 1, hlam_formula 2]
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hV₀_right
    have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) hV₀_right
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h1 h2
    linarith
  have hlam_le_one : ∀ k : Fin 3, lam₀ k ≤ 1 := fun k ↦ by
    have hc := hcol_norm k
    have hl := hlam_formula k
    nlinarith [sq_nonneg (V₀ 0 k)]
  have hex_pair : ∃ j₁ j₂ : Fin 3, j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ ∧ lam₀ j₁ = 1 ∧ lam₀ j₂ = 1 := by
    fin_cases j₀ <;> simp at hj₀
    · refine ⟨1, 2, by decide, by decide, by decide, ?_, ?_⟩ <;>
        linarith [hlam_le_one 1, hlam_le_one 2, hj₀]
    · refine ⟨0, 2, by decide, by decide, by decide, ?_, ?_⟩ <;>
        linarith [hlam_le_one 0, hlam_le_one 2, hj₀]
    · refine ⟨0, 1, by decide, by decide, by decide, ?_, ?_⟩ <;>
        linarith [hlam_le_one 0, hlam_le_one 1, hj₀]
  obtain ⟨j₁, j₂, hj₀₁, hj₀₂, hj₁₂, hj₁, hj₂⟩ := hex_pair
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦
    if a = j₀ then (if b = j₀ then 1 else 0)
    else if a = j₁ then (if b = j₁ then 1 / s else if b = j₂ then -1 / s else 0)
    else if a = j₂ then (if b = j₁ then 1 / s else if b = j₂ then 1 / s else 0)
    else 0
  have huniv_triple : (Finset.univ : Finset (Fin 3)) = {j₀, j₁, j₂} := by
    symm
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
      Fintype.card_fin]
    · simpa using hj₁₂
    · simp [hj₀₁, hj₀₂]
  have hsum_triple : ∀ g : Fin 3 → ℝ, (∑ c : Fin 3, g c) = g j₀ + g j₁ + g j₂ := fun g ↦ by
    rw [huniv_triple, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simpa using hj₁₂
    · simp [hj₀₁, hj₀₂]
  have hR_orth : Rᵀ * R = 1 := by
    ext a b
    rw [Matrix.mul_apply, hsum_triple]
    have ha : a = j₀ ∨ a = j₁ ∨ a = j₂ := by
      have hm : a ∈ ({j₀, j₁, j₂} : Finset (Fin 3)) := huniv_triple ▸ Finset.mem_univ a
      simpa [or_assoc] using hm
    have hb : b = j₀ ∨ b = j₁ ∨ b = j₂ := by
      have hm : b ∈ ({j₀, j₁, j₂} : Finset (Fin 3)) := huniv_triple ▸ Finset.mem_univ b
      simpa [or_assoc] using hm
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [R, hj₀₁, hj₀₁.symm, hj₀₂, hj₀₂.symm, hj₁₂, hj₁₂.symm] <;>
      field_simp <;> nlinarith [hs_sq]
  have hR_right : R * Rᵀ = 1 := mul_eq_one_comm.mp hR_orth
  have hR_comm : Matrix.diagonal lam₀ * R = R * Matrix.diagonal lam₀ := by
    ext a b
    have ha : a = j₀ ∨ a = j₁ ∨ a = j₂ := by
      have hm : a ∈ ({j₀, j₁, j₂} : Finset (Fin 3)) := huniv_triple ▸ Finset.mem_univ a
      simpa [or_assoc] using hm
    have hb : b = j₀ ∨ b = j₁ ∨ b = j₂ := by
      have hm : b ∈ ({j₀, j₁, j₂} : Finset (Fin 3)) := huniv_triple ▸ Finset.mem_univ b
      simpa [or_assoc] using hm
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [R, Matrix.diagonal_mul, Matrix.mul_diagonal, hj₀, hj₁, hj₂,
        hj₀₁, hj₀₁.symm, hj₀₂, hj₀₂.symm, hj₁₂.symm]
  let W : Matrix (Fin 3) (Fin 3) ℝ := V₀ * R
  have hW_orth : Wᵀ * W = 1 := by
    calc
      Wᵀ * W = Rᵀ * (V₀ᵀ * V₀) * R := by simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV₀, Matrix.mul_one, hR_orth]
  have hW_right : W * Wᵀ = 1 := mul_eq_one_comm.mp hW_orth
  have hA₀_W : A₀ * W = W * Matrix.diagonal lam₀ := by
    calc
      A₀ * W = (A₀ * V₀) * R := (Matrix.mul_assoc _ _ _).symm
      _ = V₀ * (Matrix.diagonal lam₀ * R) := by rw [hA₀, Matrix.mul_assoc]
      _ = W * Matrix.diagonal lam₀ := by rw [hR_comm, ← Matrix.mul_assoc]
  let ε : ℝ := min (1 / 20) (1 / (8 * (C_v + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_20 : ε ≤ 1 / 20 := min_le_left _ _
  have hε_Cv : ε ≤ 1 / (8 * (C_v + 1)) := min_le_right _ _
  let d₁ : Fin 3 → ℝ := fun k ↦ if k = j₀ then ε / 2 else if k = j₁ then ε else 2 * ε
  have hd₁_pos : ∀ k : Fin 3, 0 < d₁ k := fun k ↦ by
    dsimp [d₁]; split_ifs <;> linarith
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := W * Matrix.diagonal d₁ * Wᵀ
  have hA₁_posDef : A₁.PosDef := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp [A₁, Matrix.IsHermitian, Matrix.mul_assoc]
    · have hmul : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A₁ i j * xj) =
          ∑ k : Fin 3, d₁ k * ((Wᵀ *ᵥ ⇑x) k) ^ 2 := by
        simp [Finsupp.sum_fintype, A₁, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, sq]
        ring
      have hx_fun : (⇑x : Fin 3 → ℝ) ≠ 0 := DFunLike.coe_injective.ne hx
      have hne_y : Wᵀ *ᵥ ⇑x ≠ 0 := by
        intro hy
        have hx0 : (⇑x : Fin 3 → ℝ) = 0 := by
          calc
            (⇑x : Fin 3 → ℝ) = (W * Wᵀ) *ᵥ ⇑x := by rw [hW_right, Matrix.one_mulVec]
            _ = W *ᵥ (Wᵀ *ᵥ ⇑x) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hy, Matrix.mulVec_zero]
        exact hx_fun hx0
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne_y
      rw [hmul]
      refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hd₁_pos k).le (sq_nonneg _))
        ⟨k₀, Finset.mem_univ k₀, mul_pos (hd₁_pos k₀) (sq_pos_of_ne_zero hk₀)⟩
  have hdiag_norm_le_3ε : ‖Matrix.diagonal d₁‖ ≤ 3 * ε := by
    have hd₁_sq : ‖Matrix.diagonal d₁‖ ^ 2 < (3 * ε) ^ 2 := by
      rw [frobenius_norm_sq']
      have hsum_le : ∑ i : Fin 3, ∑ j : Fin 3, (Matrix.diagonal d₁ i j) ^ 2 =
          (d₁ j₀) ^ 2 + (d₁ j₁) ^ 2 + (d₁ j₂) ^ 2 := by
        have hdiag_row : ∀ i : Fin 3, (∑ j : Fin 3, (Matrix.diagonal d₁ i j) ^ 2) = (d₁ i) ^ 2 :=
          fun i ↦ by
            rw [hsum_triple]
            have hi : i = j₀ ∨ i = j₁ ∨ i = j₂ := by
              have hm : i ∈ ({j₀, j₁, j₂} : Finset (Fin 3)) := huniv_triple ▸ Finset.mem_univ i
              simpa [or_assoc] using hm
            rcases hi with rfl | rfl | rfl <;>
              simp [hj₀₁, hj₀₁.symm, hj₀₂, hj₀₂.symm, hj₁₂, hj₁₂.symm]
        simp_rw [hdiag_row]
        exact hsum_triple fun i ↦ (d₁ i) ^ 2
      rw [hsum_le]
      have hj₀_d : d₁ j₀ = ε / 2 := by simp [d₁]
      have hj₁_d : d₁ j₁ = ε := by simp [d₁, hj₀₁.symm]
      have hj₂_d : d₁ j₂ = 2 * ε := by simp [d₁, hj₀₂.symm, hj₁₂.symm]
      rw [hj₀_d, hj₁_d, hj₂_d]
      nlinarith
    exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) hd₁_sq).le
  have hA₁_norm_le_3ε : ‖A₁‖ ≤ 3 * ε := by
    have hWT : (Wᵀ)ᵀ * Wᵀ = 1 := by simpa using hW_right
    have hnorm_eq : ‖A₁‖ = ‖Matrix.diagonal d₁‖ := by
      dsimp [A₁]
      rw [frobenius_norm_mul_right_of_transpose_mul_self hWT,
        frobenius_norm_mul_of_transpose_mul_self hW_orth]
    exact hnorm_eq.trans_le hdiag_norm_le_3ε
  have hA₁_norm_lt : ‖A₁‖ < 1 / 6 := by linarith
  refine ⟨A₁, hA₁_posDef, hA₁_norm_lt, j₁, hj₁, fun μ v heig hv_norm ↦ ?_⟩
  have htot : A₀ + A₁ = W * Matrix.diagonal (fun k ↦ lam₀ k + d₁ k) * Wᵀ := by
    calc
      A₀ + A₁ = A₀ * (W * Wᵀ) + W * Matrix.diagonal d₁ * Wᵀ := by
          rw [hW_right, Matrix.mul_one]
      _ = (A₀ * W) * Wᵀ + W * Matrix.diagonal d₁ * Wᵀ := by rw [Matrix.mul_assoc A₀ W Wᵀ]
      _ = W * (Matrix.diagonal lam₀ * Wᵀ) + W * (Matrix.diagonal d₁ * Wᵀ) := by
          rw [hA₀_W, Matrix.mul_assoc W (Matrix.diagonal lam₀) Wᵀ,
            Matrix.mul_assoc W (Matrix.diagonal d₁) Wᵀ]
      _ = W * ((Matrix.diagonal lam₀ + Matrix.diagonal d₁) * Wᵀ) := by
          rw [← Matrix.mul_add, ← Matrix.add_mul]
      _ = W * Matrix.diagonal (fun k ↦ lam₀ k + d₁ k) * Wᵀ := by
          rw [← Matrix.diagonal_add, ← Matrix.mul_assoc]
  let y : Fin 3 → ℝ := Wᵀ *ᵥ v.ofLp
  have hy_eig : ∀ i : Fin 3, (lam₀ i + d₁ i) * y i = μ * y i := by
    have h1 : Wᵀ *ᵥ ((A₀ + A₁) *ᵥ v.ofLp) = Wᵀ *ᵥ (μ • v.ofLp) := congrArg (Wᵀ *ᵥ ·) heig
    rw [htot, ← Matrix.mulVec_mulVec v.ofLp, ← Matrix.mulVec_mulVec (Wᵀ *ᵥ v.ofLp),
      Matrix.mulVec_mulVec, hW_orth, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    intro i
    have hi := congrFun h1 i
    simpa [y, Matrix.mulVec_diagonal] using hi
  have hy_norm : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = 1 := by
    have hinner : ∑ i : Fin 3, (y i) ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
      have hdot : dotProduct y y = dotProduct v.ofLp v.ofLp := by
        dsimp [y]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          hW_right, Matrix.one_mulVec]
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
    have hv2 : ∑ i : Fin 3, (v i) ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hv_norm
      rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    linarith [Fin.sum_univ_three (fun i ↦ (y i) ^ 2)]
  have hinj_tot : Function.Injective (fun k : Fin 3 ↦ lam₀ k + d₁ k) := by
    have hval0 : lam₀ j₀ + d₁ j₀ = ε / 2 := by simp [hj₀, d₁]
    have hval1 : lam₀ j₁ + d₁ j₁ = 1 + ε := by simp [hj₁, d₁, hj₀₁.symm]
    have hval2 : lam₀ j₂ + d₁ j₂ = 1 + 2 * ε := by simp [hj₂, d₁, hj₀₂.symm, hj₁₂.symm]
    intro a b hab
    have ha : a = j₀ ∨ a = j₁ ∨ a = j₂ := by
      have hm : a ∈ ({j₀, j₁, j₂} : Finset (Fin 3)) := huniv_triple ▸ Finset.mem_univ a
      simpa [or_assoc] using hm
    have hb : b = j₀ ∨ b = j₁ ∨ b = j₂ := by
      have hm : b ∈ ({j₀, j₁, j₂} : Finset (Fin 3)) := huniv_triple ▸ Finset.mem_univ b
      simpa [or_assoc] using hm
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · rfl
  have hex_k : ∃ k : Fin 3, y k ≠ 0 := by
    by_contra! hall
    rw [hall 0, hall 1, hall 2] at hy_norm
    norm_num at hy_norm
  obtain ⟨k, hk_ne⟩ := hex_k
  have hμ_eq : μ = lam₀ k + d₁ k := mul_right_cancel₀ hk_ne (hy_eig k).symm
  have hy_zero_of_ne : ∀ i : Fin 3, i ≠ k → y i = 0 := fun i hik ↦ by
    have hdiff : lam₀ i + d₁ i - μ ≠ 0 := sub_ne_zero.mpr (hμ_eq ▸ hinj_tot.ne hik)
    have hprod : (lam₀ i + d₁ i - μ) * y i = 0 := by linarith [hy_eig i]
    exact (mul_eq_zero.mp hprod).resolve_left hdiff
  have hyk_sq : (y k) ^ 2 = 1 := by
    fin_cases k <;> simpa [hy_zero_of_ne] using hy_norm
  have hyk_abs : |y k| = 1 := by
    have hsq : |y k| ^ 2 = 1 ^ 2 := by rw [sq_abs, hyk_sq, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  have hv_col : v.ofLp = y k • (fun i ↦ W i k) := by
    calc
      v.ofLp = (W * Wᵀ) *ᵥ v.ofLp := by rw [hW_right, Matrix.one_mulVec]
      _ = W *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
      _ = y k • (fun i ↦ W i k) := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
          fin_cases k <;> simp [hy_zero_of_ne, mul_comm]
  have hV₀_col : (fun i ↦ V₀ i j₁) = (1 / s) • (fun i ↦ W i j₁) - (1 / s) • (fun i ↦ W i j₂) := by
    have hV₀W : V₀ = W * Rᵀ := by
      calc
        V₀ = V₀ * (R * Rᵀ) := by rw [hR_right, Matrix.mul_one]
        _ = W * Rᵀ := (Matrix.mul_assoc _ _ _).symm
    ext i
    have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j₁) hV₀W
    rw [Matrix.mul_apply, hsum_triple] at hi
    have hi' : V₀ i j₁ = W i j₁ * (1 / s) + W i j₂ * (-1 / s) := by
      simpa [Matrix.transpose_apply, R, hj₀₁, hj₀₁.symm, hj₀₂, hj₁₂.symm] using hi
    rw [hi']
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hW_orth_col : ∀ a b : Fin 3,
      (∑ i : Fin 3, W i a * W i b) = if a = b then 1 else 0 := fun a b ↦ by
    have hab := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M a b) hW_orth
    by_cases h : a = b
    · subst h; simpa [Matrix.mul_apply, Fin.sum_univ_three] using hab
    · simpa [h, Matrix.mul_apply, Fin.sum_univ_three] using hab
  have hdist_sq : (1 / 2 : ℝ) ^ 2 < ‖v - WithLp.toLp 2 (fun i ↦ V₀ i j₁)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hexpand :
        ∑ i : Fin 3, ‖(v - WithLp.toLp 2 (fun i ↦ V₀ i j₁)) i‖ ^ 2 =
          ∑ i : Fin 3, (y k * W i k - ((1 / s) * W i j₁ - (1 / s) * W i j₂)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hvi : v i = y k * W i k := congrFun hv_col i
      have hV0i : V₀ i j₁ = (1 / s) * W i j₁ - (1 / s) * W i j₂ := congrFun hV₀_col i
      simp [hvi, hV0i]
    rw [hexpand]
    have hsum_id :
        (∑ i : Fin 3, (y k * W i k - ((1 / s) * W i j₁ - (1 / s) * W i j₂)) ^ 2) =
          (y k) ^ 2 * (∑ i : Fin 3, W i k * W i k) +
            (1 / s) ^ 2 * (∑ i : Fin 3, W i j₁ * W i j₁) +
            (1 / s) ^ 2 * (∑ i : Fin 3, W i j₂ * W i j₂) -
            2 * y k * (1 / s) * (∑ i : Fin 3, W i k * W i j₁) +
            2 * y k * (1 / s) * (∑ i : Fin 3, W i k * W i j₂) -
            2 * (1 / s) ^ 2 * (∑ i : Fin 3, W i j₁ * W i j₂) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_id, hW_orth_col k k, hW_orth_col j₁ j₁, hW_orth_col j₂ j₂,
      hW_orth_col k j₁, hW_orth_col k j₂, hW_orth_col j₁ j₂]
    simp only [↓reduceIte, hj₁₂, hyk_sq, mul_one, mul_zero, sub_zero]
    have hs_inv_sq : (1 / s) ^ 2 = 1 / 2 := by
      rw [one_div, inv_pow, hs_sq]
      norm_num
    have hs_lt : s < 3 / 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [hs_sq]; norm_num
    have hinv_le : 1 / s ≤ 1 := by
      rw [div_le_one hs_pos]
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hs_pos.le (by rw [hs_sq]; norm_num))
    by_cases hkj₁ : k = j₁
    · simp only [hkj₁, ↓reduceIte, hj₁₂, mul_one, mul_zero, add_zero, hs_inv_sq]
      have hterm : y j₁ * (1 / s) ≤ 1 * (1 / s) :=
        mul_le_mul_of_nonneg_right (le_abs_self (y j₁) |>.trans_eq (hkj₁ ▸ hyk_abs))
          (by positivity)
      have h2s : 2 * (1 / s) = s := by field_simp [hs_ne]; linarith [hs_sq]
      linarith
    · by_cases hkj₂ : k = j₂
      · simp only [hkj₂, hj₁₂.symm, ↓reduceIte, mul_one, mul_zero, sub_zero, hs_inv_sq]
        have hyj₂ : |y j₂| = 1 := hkj₂ ▸ hyk_abs
        have hterm : -(y j₂ * (1 / s)) ≤ 1 * (1 / s) :=
          (neg_le_abs _).trans (by rw [abs_mul, hyj₂, abs_of_pos (by positivity)])
        have h2s : 2 * (1 / s) = s := by field_simp [hs_ne]; linarith [hs_sq]
        linarith
      · simp only [hkj₁, hkj₂, ↓reduceIte, mul_zero, sub_zero, add_zero, hs_inv_sq]
        norm_num
  have hdist_gt_half : 1 / 2 < ‖v - WithLp.toLp 2 (fun i ↦ V₀ i j₁)‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hdist_sq
  have hbound_lt_half : C_v * ‖A₁‖ * (1 + ‖A₁‖ / (1 / 6))⁻¹ < 1 / 2 := by
    have hden_ge : 1 ≤ 1 + ‖A₁‖ / (1 / 6) := by
      linarith [show 0 ≤ ‖A₁‖ / (1 / 6) by positivity]
    have hinv_le1 : (1 + ‖A₁‖ / (1 / 6))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden_ge
    have hCv_3ε : C_v * (3 * ε) < 1 / 2 := by
      have h1 : C_v * ε ≤ C_v * (1 / (8 * (C_v + 1))) :=
        mul_le_mul_of_nonneg_left hε_Cv hC.le
      have h2 : C_v * (1 / (8 * (C_v + 1))) < 1 / 8 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    calc
      C_v * ‖A₁‖ * (1 + ‖A₁‖ / (1 / 6))⁻¹
        ≤ C_v * ‖A₁‖ * 1 := mul_le_mul_of_nonneg_left hinv_le1 (by positivity)
      _ ≤ C_v * (3 * ε) := by nlinarith
      _ < 1 / 2 := hCv_3ε
  linarith

end Papers.arxiv_2412_20591
