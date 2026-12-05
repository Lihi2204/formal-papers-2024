module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_03338.Defs
public import Papers.arxiv_2407_03338.LagrangeMass
public import Papers.arxiv_2407_03338.PeriodicDG
public import Papers.arxiv_2407_03338.DirichletStencil
public import Papers.arxiv_2407_03338.DirichletDG

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Dimensional Tensor-Product BFD Schemes and Energy Stability (`arXiv:2407.03338v1`)

Kronecker-sum semiboundedness and strict dissipativity, 2D and 3D periodic and Dirichlet block
finite difference (BFD) grids, mass matrices, and spatial operators, edge- and face-integrated
$\Theta$ functionals with exact Gauss–Legendre quadrature identities, 2D Dirichlet ghost
extrapolations and PDE boundary compatibility identities, and the boundary-source erratum
counterexample for *Error Inhibiting Methods for Finite Elements* (`arXiv:2407.03338v1`).
All results are proved under standard Lean axioms.

## Source correspondence & errata
* `16_05_2024.tex` (`arXiv:2407.03338v1`): §2.5 (lines 1497–1710)
  and §2.6 (lines 1711–1746).
* Erratum (§2.5.4, line 1675): $u_{xxxx}(\pi, y, t)$ prints $-F_{xx}(0, y, t)$ instead of
  $-F_{xx}(\pi, y, t)$; formalized by `dirichlet2D_uxxxx_pi_x` and
  `dirichlet2D_uxxxx_pi_literal_counterexample`.
-/

public section
noncomputable section
open Filter Set Matrix
open scoped Kronecker ContDiff
namespace Papers.arxiv_2407_03338

/-! ### 1. Abstract Kronecker Positive Definiteness, Semiboundedness & Strict Negativity -/

section AbstractKronecker
private lemma dotProduct_kronecker_swap {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (v : m × n → ℝ) : v ⬝ᵥ ((A ⊗ₖ B) *ᵥ v) =
    (fun p : n × m ↦ v (p.2, p.1)) ⬝ᵥ ((B ⊗ₖ A) *ᵥ fun p : n × m ↦ v (p.2, p.1)) := by
  simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact congr_arg (v (i₁, j₁) * ·)
    (Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring)

private lemma dotProduct_kronecker_right_eq_swap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (H₁ : Matrix m m ℝ) (H₂ Q₂ : Matrix n n ℝ) (v : m × n → ℝ) :
    v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ (((1 : Matrix m m ℝ) ⊗ₖ Q₂) *ᵥ v)) = (fun p : n × m ↦ v (p.2, p.1)) ⬝ᵥ
      ((H₂ ⊗ₖ H₁) *ᵥ ((Q₂ ⊗ₖ (1 : Matrix m m ℝ)) *ᵥ fun p : n × m ↦ v (p.2, p.1))) := by
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, mulVec_mulVec, ← mul_kronecker_mul,
    Matrix.mul_one, dotProduct_kronecker_swap]

private lemma hermitian_entry_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (j₁ j₂ : n) : H j₁ j₂ = ∑ k : n, hH.eigenvalues k *
    (hH.eigenvectorUnitary : Matrix n n ℝ) j₁ k * (hH.eigenvectorUnitary : Matrix n n ℝ) j₂ k := by
  rw [congr_fun (congr_fun hH.spectral_theorem j₁) j₂]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    star_eq_conjTranspose, conjTranspose_apply, star_trivial, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma dotProduct_kronecker_spectral {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) {H : Matrix n n ℝ} (hH : H.IsHermitian) (v : m × n → ℝ) :
    v ⬝ᵥ ((A ⊗ₖ H) *ᵥ v) = ∑ k : n, hH.eigenvalues k *
      ((fun i ↦ ∑ j : n, (hH.eigenvectorUnitary : Matrix n n ℝ) j k * v (i, j)) ⬝ᵥ
        (A *ᵥ fun i ↦ ∑ j : n, (hH.eigenvectorUnitary : Matrix n n ℝ) j k * v (i, j))) := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let f : n → m → n → m → n → ℝ := fun k i₁ j₁ i₂ j₂ ↦
    v (i₁, j₁) * (A i₁ i₂ * (hH.eigenvalues k * U j₁ k * U j₂ k) * v (i₂, j₂))
  have h1 : ∀ k, hH.eigenvalues k * ((fun i ↦ ∑ j, U j k * v (i, j)) ⬝ᵥ
      (A *ᵥ fun i ↦ ∑ j, U j k * v (i, j))) = ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, f k i₁ j₁ i₂ j₂ := by
    intro k; simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, f]
    refine Finset.sum_congr rfl fun i₁ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun j₂ _ ↦ by ring
  symm; rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_comm]
  simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [hermitian_entry_spectral hH j₁ j₂]; simp only [Finset.mul_sum, Finset.sum_mul, f, U]

private lemma exists_spectral_slice_ne_zero {m n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {v : m × n → ℝ} (hv : v ≠ 0) :
    ∃ k : n, (fun i : m ↦ ∑ j : n, (hH.eigenvectorUnitary : Matrix n n ℝ) j k * v (i, j)) ≠ 0 := by
  by_contra! hall; apply hv; ext ⟨i, j⟩; let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hunit : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hrec : ∑ k : n, U j k * (∑ j' : n, U j' k * v (i, j')) = v (i, j) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc _ = ∑ j' : n, ((U * Uᵀ) j j') * v (i, j') := Finset.sum_congr rfl fun j' _ ↦ by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by simp only [transpose_apply]; ring
      _ = v (i, j) := by rw [hunit]; simp [Matrix.one_apply]
  have hzero : ∑ k : n, U j k * (∑ j' : n, U j' k * v (i, j')) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [show (∑ j' : n, U j' k * v (i, j')) = 0 from congr_fun (hall k) i, mul_zero]
  change v (i, j) = 0; linarith

/-- Left Kronecker lifting of `IsMatrixSemibounded` by a positive semidefinite factor `H₂`. -/
theorem isMatrixSemibounded_kronecker_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H₁ Q₁ : Matrix m m ℝ} {H₂ : Matrix n n ℝ} {α₁ : ℝ}
    (hH₂ : H₂.PosSemidef) (hQ₁ : IsMatrixSemibounded H₁ Q₁ α₁) :
    IsMatrixSemibounded (H₁ ⊗ₖ H₂) (Q₁ ⊗ₖ (1 : Matrix n n ℝ)) α₁ := by
  rw [isMatrixSemibounded_iff] at hQ₁ ⊢; intro v
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one,
    dotProduct_kronecker_spectral (H₁ * Q₁) hH₂.isHermitian v,
    dotProduct_kronecker_spectral H₁ hH₂.isHermitian v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm α₁, mul_assoc, ← mulVec_mulVec]
  exact mul_le_mul_of_nonneg_left (hQ₁ _) (hH₂.eigenvalues_nonneg k)

/-- Right Kronecker lifting of `IsMatrixSemibounded` by a positive semidefinite factor `H₁`. -/
theorem isMatrixSemibounded_kronecker_right {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {H₁ : Matrix m m ℝ} {H₂ Q₂ : Matrix n n ℝ} {α₂ : ℝ}
    (hH₁ : H₁.PosSemidef) (hQ₂ : IsMatrixSemibounded H₂ Q₂ α₂) :
    IsMatrixSemibounded (H₁ ⊗ₖ H₂) ((1 : Matrix m m ℝ) ⊗ₖ Q₂) α₂ := by
  have hleft := (isMatrixSemibounded_iff _ _ _).mp (isMatrixSemibounded_kronecker_left hH₁ hQ₂)
  rw [isMatrixSemibounded_iff]; intro v
  rw [dotProduct_kronecker_right_eq_swap, dotProduct_kronecker_swap H₁ H₂ v]; exact hleft _

/-- Semiboundedness of `Matrix.kroneckerSum Q₁ Q₂` in `H₁ ⊗ₖ H₂`. -/
theorem isMatrixSemibounded_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {H₁ Q₁ : Matrix m m ℝ} {H₂ Q₂ : Matrix n n ℝ} {α₁ α₂ : ℝ}
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hQ₁ : IsMatrixSemibounded H₁ Q₁ α₁) (hQ₂ : IsMatrixSemibounded H₂ Q₂ α₂) :
    IsMatrixSemibounded (H₁ ⊗ₖ H₂) (Matrix.kroneckerSum Q₁ Q₂) (α₁ + α₂) := by
  have hL := (isMatrixSemibounded_iff _ _ _).mp (isMatrixSemibounded_kronecker_left hH₂ hQ₁)
  have hR := (isMatrixSemibounded_iff _ _ _).mp (isMatrixSemibounded_kronecker_right hH₁ hQ₂)
  rw [isMatrixSemibounded_iff]; intro v
  rw [Matrix.kroneckerSum_def, add_mulVec, mulVec_add, dotProduct_add, add_mul]
  exact add_le_add (hL v) (hR v)

/-- Semiboundedness of `Matrix.kroneckerSum3 Q₁ Q₂ Q₃` in `(H₁ ⊗ₖ H₂) ⊗ₖ H₃`. -/
theorem isMatrixSemibounded_kroneckerSum3 {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {H₁ Q₁ : Matrix m m ℝ} {H₂ Q₂ : Matrix n n ℝ} {H₃ Q₃ : Matrix p p ℝ} {α₁ α₂ α₃ : ℝ}
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) (hH₃ : H₃.PosSemidef)
    (hQ₁ : IsMatrixSemibounded H₁ Q₁ α₁) (hQ₂ : IsMatrixSemibounded H₂ Q₂ α₂)
    (hQ₃ : IsMatrixSemibounded H₃ Q₃ α₃) :
    IsMatrixSemibounded ((H₁ ⊗ₖ H₂) ⊗ₖ H₃) (Matrix.kroneckerSum3 Q₁ Q₂ Q₃) (α₁ + α₂ + α₃) := by
  rw [Matrix.kroneckerSum3_def]
  exact isMatrixSemibounded_kroneckerSum (hH₁.kronecker hH₂) hH₃
    (isMatrixSemibounded_kroneckerSum hH₁ hH₂ hQ₁ hQ₂) hQ₃

private lemma dotProduct_kronecker_left_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H₁ Q₁ : Matrix m m ℝ} {H₂ : Matrix n n ℝ} (hH₂ : H₂.PosDef)
    (hQ₁ : ∀ x : m → ℝ, x ≠ 0 → x ⬝ᵥ (H₁ *ᵥ (Q₁ *ᵥ x)) < 0) {v : m × n → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ ((Q₁ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ v)) < 0 := by
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one,
    dotProduct_kronecker_spectral (H₁ * Q₁) hH₂.isHermitian v]
  let w : n → m → ℝ := fun k i ↦
    ∑ j : n, (hH₂.isHermitian.eigenvectorUnitary : Matrix n n ℝ) j k * v (i, j)
  obtain ⟨k₀, hk₀⟩ := exists_spectral_slice_ne_zero hH₂.isHermitian hv
  have hpos := Finset.sum_pos' (s := Finset.univ)
    (f := fun k : n ↦ -(hH₂.isHermitian.eigenvalues k * (w k ⬝ᵥ ((H₁ * Q₁) *ᵥ w k))))
    (fun k _ ↦ by
      rw [← mulVec_mulVec]; by_cases hk : w k = 0
      · rw [hk, mulVec_zero, mulVec_zero, dotProduct_zero, mul_zero, neg_zero]
      · exact neg_nonneg.mpr (mul_neg_of_pos_of_neg (hH₂.eigenvalues_pos k) (hQ₁ _ hk)).le)
    ⟨k₀, Finset.mem_univ k₀, by
      rw [← mulVec_mulVec]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (hH₂.eigenvalues_pos k₀) (hQ₁ _ hk₀))⟩
  rw [Finset.sum_neg_distrib] at hpos
  change (∑ k : n, hH₂.isHermitian.eigenvalues k * (w k ⬝ᵥ ((H₁ * Q₁) *ᵥ w k))) < 0; linarith

/-- Strict energy negativity of a 2D Kronecker sum for positive definite `H₁, H₂`. -/
theorem dotProduct_kroneckerSum_mulVec_neg {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {H₁ Q₁ : Matrix m m ℝ} {H₂ Q₂ : Matrix n n ℝ}
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef)
    (hQ₁ : ∀ x : m → ℝ, x ≠ 0 → x ⬝ᵥ (H₁ *ᵥ (Q₁ *ᵥ x)) < 0)
    (hQ₂ : ∀ y : n → ℝ, y ≠ 0 → y ⬝ᵥ (H₂ *ᵥ (Q₂ *ᵥ y)) < 0)
    {v : m × n → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ (Matrix.kroneckerSum Q₁ Q₂ *ᵥ v)) < 0 := by
  rw [Matrix.kroneckerSum_def, add_mulVec, mulVec_add, dotProduct_add,
    dotProduct_kronecker_right_eq_swap]
  exact add_neg (dotProduct_kronecker_left_neg hH₂ hQ₁ hv)
    (dotProduct_kronecker_left_neg hH₁ hQ₂ fun h0 ↦ hv (funext fun p ↦ congr_fun h0 (p.2, p.1)))

/-- Strict energy negativity of a 3D Kronecker sum for positive definite `H₁, H₂, H₃`. -/
theorem dotProduct_kroneckerSum3_mulVec_neg {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {H₁ Q₁ : Matrix m m ℝ} {H₂ Q₂ : Matrix n n ℝ} {H₃ Q₃ : Matrix p p ℝ}
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef) (hH₃ : H₃.PosDef)
    (hQ₁ : ∀ x : m → ℝ, x ≠ 0 → x ⬝ᵥ (H₁ *ᵥ (Q₁ *ᵥ x)) < 0)
    (hQ₂ : ∀ y : n → ℝ, y ≠ 0 → y ⬝ᵥ (H₂ *ᵥ (Q₂ *ᵥ y)) < 0)
    (hQ₃ : ∀ z : p → ℝ, z ≠ 0 → z ⬝ᵥ (H₃ *ᵥ (Q₃ *ᵥ z)) < 0)
    {v : (m × n) × p → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ (((H₁ ⊗ₖ H₂) ⊗ₖ H₃) *ᵥ (Matrix.kroneckerSum3 Q₁ Q₂ Q₃ *ᵥ v)) < 0 := by
  rw [Matrix.kroneckerSum3_def]
  exact dotProduct_kroneckerSum_mulVec_neg (hH₁.kronecker hH₂) hH₃
    (fun _ hw ↦ dotProduct_kroneckerSum_mulVec_neg hH₁ hH₂ hQ₁ hQ₂ hw) hQ₃ hv
end AbstractKronecker

/-! ### 2. 2D Periodic Grid, Mass, Operator & Edge-$\Theta$ Stability (§2.5.1–§2.5.2) -/

section Periodic2D
/-- Four-point tensor-product block node `(x_{i ± 1/4}, y_{j ± 1/4})` on a 2D BFD cell. -/
def bfdBlockNode2D (h : ℝ) (i j : ℕ) (r s : Fin 2) : ℝ × ℝ :=
  (bfdBlockNode h i r, bfdBlockNode h j s)
theorem bfdBlockNode2D_def (h : ℝ) (i j : ℕ) (r s : Fin 2) :
    bfdBlockNode2D h i j r s = (bfdBlockNode h i r, bfdBlockNode h j s) := by rfl
@[simp, grind =] theorem bfdBlockNode2D_fst (h : ℝ) (i j : ℕ) (r s : Fin 2) :
    (bfdBlockNode2D h i j r s).1 = bfdBlockNode h i r := by rfl
@[simp, grind =] theorem bfdBlockNode2D_snd (h : ℝ) (i j : ℕ) (r s : Fin 2) :
    (bfdBlockNode2D h i j r s).2 = bfdBlockNode h j s := by rfl
/-- Every 2D periodic block node lies strictly inside `(0, 2π) × (0, 2π)`. -/
theorem bfdBlockNode2D_mem_Ioo {N i j : ℕ} (hi : i < N) (hj : j < N) (r s : Fin 2) :
    bfdBlockNode2D (bfdStep N) i j r s ∈ Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi) :=
  ⟨bfdBlockNode_mem_Ioo hi r, bfdBlockNode_mem_Ioo hj s⟩
/-- Every 2D Dirichlet block node lies strictly inside `(0, π) × (0, π)`. -/
theorem bfdBlockNode2D_dirichlet_mem_Ioo {N i j : ℕ} (hi : i < N) (hj : j < N) (r s : Fin 2) :
    bfdBlockNode2D (dirichletStep N) i j r s ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi :=
  ⟨bfdBlockNode_dirichlet_mem_Ioo hi r, bfdBlockNode_dirichlet_mem_Ioo hj s⟩

/-- Global 2D periodic tensor-product DG mass matrix `H ⊗ₖ H`. -/
def bfdPeriodicMass2D (N : ℕ) (h : ℝ) :
    Matrix ((ZMod N × Fin 2) × (ZMod N × Fin 2)) ((ZMod N × Fin 2) × (ZMod N × Fin 2)) ℝ :=
  bfdPeriodicMass N h ⊗ₖ bfdPeriodicMass N h
theorem bfdPeriodicMass2D_def (N : ℕ) (h : ℝ) :
    bfdPeriodicMass2D N h = bfdPeriodicMass N h ⊗ₖ bfdPeriodicMass N h := by rfl
@[simp, grind =] theorem bfdPeriodicMass2D_apply (N : ℕ) (h : ℝ)
    (p q : (ZMod N × Fin 2) × (ZMod N × Fin 2)) :
    bfdPeriodicMass2D N h p q = bfdPeriodicMass N h p.1 q.1 * bfdPeriodicMass N h p.2 q.2 := by rfl
/-- Strict positive definiteness of `bfdPeriodicMass2D N h` for `[NeZero N]` and `0 < h`. -/
theorem bfdPeriodicMass2D_posDef (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) :
    (bfdPeriodicMass2D N h).PosDef :=
  (bfdPeriodicMass_posDef N hh).kronecker (bfdPeriodicMass_posDef N hh)

/-- Global 2D periodic BFD Laplacian operator `Q ⊗ₖ 1 + 1 ⊗ₖ Q`. -/
def bfdPeriodicMatrix2D (N : ℕ) (h c : ℝ) :
    Matrix ((ZMod N × Fin 2) × (ZMod N × Fin 2)) ((ZMod N × Fin 2) × (ZMod N × Fin 2)) ℝ :=
  Matrix.kroneckerSum (bfdPeriodicMatrix N h c) (bfdPeriodicMatrix N h c)
theorem bfdPeriodicMatrix2D_def (N : ℕ) (h c : ℝ) : bfdPeriodicMatrix2D N h c =
    Matrix.kroneckerSum (bfdPeriodicMatrix N h c) (bfdPeriodicMatrix N h c) := by rfl
@[simp, grind =] theorem bfdPeriodicMatrix2D_apply (N : ℕ) (h c : ℝ)
    (p q : (ZMod N × Fin 2) × (ZMod N × Fin 2)) : bfdPeriodicMatrix2D N h c p q =
    (if p.2 = q.2 then bfdPeriodicMatrix N h c p.1 q.1 else 0) +
      (if p.1 = q.1 then bfdPeriodicMatrix N h c p.2 q.2 else 0) :=
  Matrix.kroneckerSum_apply _ _ p q

/-- Edge integral of a 1D four-point interface functional `θ` along `[y_c - h / 2, y_c + h / 2]`
for a `P_1` nodal interpolant in the transverse coordinate. -/
def thetaEdgeIntegral (θ : (Fin 4 → ℝ) → ℝ) (y_c h : ℝ) (x₀ x₁ : Fin 4 → ℝ) : ℝ :=
  ∫ y in (y_c - h / 2)..(y_c + h / 2), θ (fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y)
theorem thetaEdgeIntegral_def (θ : (Fin 4 → ℝ) → ℝ) (y_c h : ℝ) (x₀ x₁ : Fin 4 → ℝ) :
    thetaEdgeIntegral θ y_c h x₀ x₁ =
      ∫ y in (y_c - h / 2)..(y_c + h / 2), θ (fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y) := by rfl

private lemma intervalIntegral_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x ≤ 0) : (∫ x in a..b, f x) ≤ 0 := by
  have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
    (f := fun x ↦ -f x) fun x hx ↦ neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at h; linarith

private lemma cont_and_int_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hcs, his⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hci : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hci.add hcs, by
      rw [intervalIntegral.integral_add (hci.intervalIntegrable _ _)
        (hcs.intervalIntegrable _ _), his]⟩

private lemma dgCellInterp_cont (y_c h : ℝ) (u : Fin 2 → ℝ) :
    Continuous (dgCellInterp y_c h u) := by
  rw [show dgCellInterp y_c h u = fun y ↦ u 0 * (-(2 / h) * (y - (y_c + h / 4))) +
      u 1 * ((2 / h) * (y - (y_c - h / 4))) from funext fun y ↦ by
    simp [dgCellInterp_apply, dgLagrangeMinus_apply, dgLagrangePlus_apply]]; fun_prop

private lemma quadForm_dgCellInterp_cont {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (y_c h : ℝ) (x₀ x₁ : ι → ℝ) : Continuous fun y ↦
      (fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y) ⬝ᵥ
        (M *ᵥ fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y) := by
  simp only [dotProduct, mulVec]
  exact (cont_and_int_finset_sum (a := 0) (b := 0) Finset.univ fun k _ ↦
    (dgCellInterp_cont y_c h _).mul (cont_and_int_finset_sum (a := 0) (b := 0) Finset.univ
      fun l _ ↦ continuous_const.mul (dgCellInterp_cont y_c h _)).1).1

private lemma gaussLegendre2_dgCellInterp_mul {h : ℝ} (hh : h ≠ 0) (y_c : ℝ) (u v : Fin 2 → ℝ) :
    (h / 2) * (dgCellInterp y_c h u (y_c - h / (2 * Real.sqrt 3)) *
        dgCellInterp y_c h v (y_c - h / (2 * Real.sqrt 3)) +
      dgCellInterp y_c h u (y_c + h / (2 * Real.sqrt 3)) *
        dgCellInterp y_c h v (y_c + h / (2 * Real.sqrt 3))) = u ⬝ᵥ (bfdCellMass h *ᵥ v) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt : Real.sqrt 3 ≠ 0 := by positivity
  simp only [dgCellInterp_apply, dgLagrangeMinus_apply, dgLagrangePlus_apply, dotProduct, mulVec,
    Fin.sum_univ_two, Fin.isValue, bfdCellMass_zero_zero, bfdCellMass_zero_one,
    bfdCellMass_one_zero, bfdCellMass_one_one]
  field_simp [hh, hrt]; ring_nf; rw [hsq]; ring

private lemma int_quadForm_dgCellInterp {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (y_c h : ℝ) (x₀ x₁ : ι → ℝ) :
    (∫ y in (y_c - h / 2)..(y_c + h / 2), (fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y) ⬝ᵥ
        (M *ᵥ fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y)) =
      ∑ k : ι, ∑ l : ι, M k l * (![x₀ k, x₁ k] ⬝ᵥ (bfdCellMass h *ᵥ ![x₀ l, x₁ l])) := by
  have hfun : (fun y ↦ (fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y) ⬝ᵥ
      (M *ᵥ fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y)) = fun y ↦ ∑ k : ι, ∑ l : ι,
      M k l * (dgCellInterp y_c h ![x₀ k, x₁ k] y * dgCellInterp y_c h ![x₀ l, x₁ l] y) := by
    ext y; simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hc : ∀ k l : ι, Continuous fun y ↦ M k l * (dgCellInterp y_c h ![x₀ k, x₁ k] y *
      dgCellInterp y_c h ![x₀ l, x₁ l] y) := fun k l ↦
    continuous_const.mul ((dgCellInterp_cont y_c h _).mul (dgCellInterp_cont y_c h _))
  rw [hfun, (cont_and_int_finset_sum Finset.univ fun k _ ↦
    (cont_and_int_finset_sum (a := y_c - h / 2) (b := y_c + h / 2) Finset.univ fun l _ ↦
      hc k l).1).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(cont_and_int_finset_sum Finset.univ fun l _ ↦ hc k l).2]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_dgCellInterp_mul]

/-- Exact 2-point Gauss–Legendre quadrature identity for the edge integral of any quadratic
interface functional `x ↦ x ⬝ᵥ (M *ᵥ x)` along `[y_c - h / 2, y_c + h / 2]` (`0 < h`). -/
theorem thetaEdgeIntegral_eq_gaussLegendre2 (M : Matrix (Fin 4) (Fin 4) ℝ)
    {h : ℝ} (hh : 0 < h) (y_c : ℝ) (x₀ x₁ : Fin 4 → ℝ) :
    let q : ℝ → ℝ := fun y ↦ (fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y) ⬝ᵥ
      (M *ᵥ fun k ↦ dgCellInterp y_c h ![x₀ k, x₁ k] y)
    thetaEdgeIntegral (fun x ↦ x ⬝ᵥ (M *ᵥ x)) y_c h x₀ x₁ =
      (h / 2) * (q (y_c - h / (2 * Real.sqrt 3)) + q (y_c + h / (2 * Real.sqrt 3))) := by
  intro q; rw [thetaEdgeIntegral_def, int_quadForm_dgCellInterp]
  simp_rw [← gaussLegendre2_dgCellInterp_mul hh.ne' y_c]
  have hsum : ∀ y : ℝ, q y = ∑ k : Fin 4, ∑ l : Fin 4,
      M k l * (dgCellInterp y_c h ![x₀ k, x₁ k] y * dgCellInterp y_c h ![x₀ l, x₁ l] y) :=
    fun y ↦ by
      dsimp only [q, dotProduct, mulVec]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum, hsum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Non-positivity of `thetaEdgeIntegral` whenever `0 ≤ h` and `θ` is everywhere non-positive. -/
theorem thetaEdgeIntegral_nonpos {θ : (Fin 4 → ℝ) → ℝ} (hθ : ∀ x, θ x ≤ 0)
    {h : ℝ} (hh : 0 ≤ h) (y_c : ℝ) (x₀ x₁ : Fin 4 → ℝ) :
    thetaEdgeIntegral θ y_c h x₀ x₁ ≤ 0 := by
  rw [thetaEdgeIntegral_def]; exact intervalIntegral_nonpos (by linarith) fun y _ ↦ hθ _

private lemma dotProduct_kronecker_bfdPeriodicMass_eq_sum_edgeTheta {N : ℕ} [NeZero N]
    {h : ℝ} (hh : h ≠ 0) (α β c : ℝ) (v : (ZMod N × Fin 2) × (ZMod N × Fin 2) → ℝ) :
    v ⬝ᵥ (((bfdPeriodicMass N h * bfdPeriodicMatrix N h c) ⊗ₖ bfdPeriodicMass N h) *ᵥ v) =
      ∑ j : ZMod N, ∑ i : ZMod N, thetaEdgeIntegral
        (thetaPeriodic (bfdCellCenter h i.val) h α β bfdDgCoeffC1 (bfdDgCoeffC2 α) bfdDgCoeffD1
          (bfdDgCoeffD2 β) (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c) (bfdDgCoeffF2 c))
        (bfdCellCenter h j.val) h
        ![v ((i - 1, 0), (j, 0)), v ((i - 1, 1), (j, 0)), v ((i, 0), (j, 0)), v ((i, 1), (j, 0))]
        ![v ((i - 1, 0), (j, 1)), v ((i - 1, 1), (j, 1)), v ((i, 0), (j, 1)), v ((i, 1), (j, 1))] :=
by
  let A := bfdPeriodicMass N h * bfdPeriodicMatrix N h c
  let uY : ZMod N → ℝ → ZMod N × Fin 2 → ℝ := fun j y p ↦
    dgCellInterp (bfdCellCenter h j.val) h ![v (p, (j, 0)), v (p, (j, 1))] y
  have hstep1 : v ⬝ᵥ ((A ⊗ₖ bfdPeriodicMass N h) *ᵥ v) =
      ∑ j : ZMod N, ∫ y in (bfdCellCenter h j.val - h / 2)..(bfdCellCenter h j.val + h / 2),
        uY j y ⬝ᵥ (A *ᵥ uY j y) := by
    simp_rw [show ∀ j, (∫ y in (bfdCellCenter h j.val - h / 2)..(bfdCellCenter h j.val + h / 2),
          uY j y ⬝ᵥ (A *ᵥ uY j y)) = ∑ p₁, ∑ p₂, A p₁ p₂ * (![v (p₁, (j, 0)), v (p₁, (j, 1))] ⬝ᵥ
            (bfdCellMass h *ᵥ ![v (p₂, (j, 0)), v (p₂, (j, 1))])) from fun j ↦
      int_quadForm_dgCellInterp A _ h (fun p ↦ v (p, (j, 0))) (fun p ↦ v (p, (j, 1)))]
    have hlhs : v ⬝ᵥ ((A ⊗ₖ bfdPeriodicMass N h) *ᵥ v) =
        ∑ p₁ : ZMod N × Fin 2, ∑ j : ZMod N, ∑ s₁ : Fin 2, ∑ p₂ : ZMod N × Fin 2, ∑ s₂ : Fin 2,
          v (p₁, (j, s₁)) * (A p₁ p₂ * bfdCellMass h s₁ s₂ * v (p₂, (j, s₂))) := by
      simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
        Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [Finset.sum_eq_single j₁]
      · exact Finset.sum_congr rfl fun s₂ _ ↦ by simp [bfdPeriodicMass_apply]
      · intro j₂ _ hj; simp [bfdPeriodicMass_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one]; ring
  rw [hstep1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1d : ∀ y : ℝ, uY j y ⬝ᵥ (A *ᵥ uY j y) = ∑ i : ZMod N,
      thetaPeriodic (bfdCellCenter h i.val) h α β bfdDgCoeffC1 (bfdDgCoeffC2 α) bfdDgCoeffD1
        (bfdDgCoeffD2 β) (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c) (bfdDgCoeffF2 c)
        (fun k ↦ dgCellInterp (bfdCellCenter h j.val) h
          ![![v ((i - 1, 0), (j, 0)), v ((i - 1, 1), (j, 0)), v ((i, 0), (j, 0)),
              v ((i, 1), (j, 0))] k,
            ![v ((i - 1, 0), (j, 1)), v ((i - 1, 1), (j, 1)), v ((i, 0), (j, 1)),
              v ((i, 1), (j, 1))] k] y) := fun y ↦ by
    dsimp only [A]
    rw [← mulVec_mulVec, dotProduct_bfdPeriodicMass_bfdPeriodicMatrix_eq_sum_theta hh α β c]
    exact Finset.sum_congr rfl fun i _ ↦ congr_arg _ (funext fun k ↦ by fin_cases k <;> rfl)
  simp_rw [h1d]
  refine (cont_and_int_finset_sum Finset.univ fun i _ ↦ ?_).2
  simp_rw [thetaPeriodic_bfd_eq_quadForm hh]; exact quadForm_dgCellInterp_cont _ _ h _ _

/-- Global 2D periodic DG energy identity relating `bfdPeriodicMass2D`/`bfdPeriodicMatrix2D` to
the sum of x-edge and y-edge `thetaEdgeIntegral` functionals over all `N × N` cells. -/
theorem dotProduct_bfdPeriodicMass2D_bfdPeriodicMatrix2D_eq_sum_edgeTheta {N : ℕ} [NeZero N]
    {h : ℝ} (hh : h ≠ 0) (α β c : ℝ) (u : (ZMod N × Fin 2) × (ZMod N × Fin 2) → ℝ) :
    u ⬝ᵥ (bfdPeriodicMass2D N h *ᵥ (bfdPeriodicMatrix2D N h c *ᵥ u)) =
      (∑ j : ZMod N, ∑ i : ZMod N, thetaEdgeIntegral
        (thetaPeriodic (bfdCellCenter h i.val) h α β bfdDgCoeffC1 (bfdDgCoeffC2 α) bfdDgCoeffD1
          (bfdDgCoeffD2 β) (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c) (bfdDgCoeffF2 c))
        (bfdCellCenter h j.val) h
        ![u ((i - 1, 0), (j, 0)), u ((i - 1, 1), (j, 0)), u ((i, 0), (j, 0)), u ((i, 1), (j, 0))]
        ![u ((i - 1, 0), (j, 1)), u ((i - 1, 1), (j, 1)), u ((i, 0), (j, 1)), u ((i, 1), (j, 1))]) +
      (∑ i : ZMod N, ∑ j : ZMod N, thetaEdgeIntegral
        (thetaPeriodic (bfdCellCenter h j.val) h α β bfdDgCoeffC1 (bfdDgCoeffC2 α) bfdDgCoeffD1
          (bfdDgCoeffD2 β) (bfdDgCoeffE1 c) (bfdDgCoeffE2 c) (bfdDgCoeffF1 c) (bfdDgCoeffF2 c))
        (bfdCellCenter h i.val) h
        ![u ((i, 0), (j - 1, 0)), u ((i, 0), (j - 1, 1)), u ((i, 0), (j, 0)), u ((i, 0), (j, 1))]
        ![u ((i, 1), (j - 1, 0)), u ((i, 1), (j - 1, 1)),
          u ((i, 1), (j, 0)), u ((i, 1), (j, 1))]) := by
  rw [bfdPeriodicMass2D_def, bfdPeriodicMatrix2D_def, Matrix.kroneckerSum_def, add_mulVec,
    mulVec_add, dotProduct_add, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one,
    mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  · exact dotProduct_kronecker_bfdPeriodicMass_eq_sum_edgeTheta hh α β c u
  · rw [dotProduct_kronecker_swap]
    exact dotProduct_kronecker_bfdPeriodicMass_eq_sum_edgeTheta hh α β c fun p ↦ u (p.2, p.1)

/-- Matrix-level `bfdPeriodicMass2D`-semiboundedness (`α = 0`) of `bfdPeriodicMatrix2D N h c`. -/
theorem isMatrixSemibounded_bfdPeriodicMatrix2D (N : ℕ) [NeZero N]
    {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    IsMatrixSemibounded (bfdPeriodicMass2D N h) (bfdPeriodicMatrix2D N h c) 0 := by
  have h1 := isMatrixSemibounded_bfdPeriodicMatrix N hh hc_lo hc_hi
  have hM := (bfdPeriodicMass_posDef N hh).posSemidef
  simpa [bfdPeriodicMass2D_def, bfdPeriodicMatrix2D_def] using
    isMatrixSemibounded_kroneckerSum hM hM h1 h1

/-- Operator-level semiboundedness (`α = 0`) of `(bfdPeriodicMatrix2D N h c).toLin'`. -/
theorem isSemiboundedOp_bfdPeriodicMatrix2D (N : ℕ) [NeZero N]
    {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    @IsSemiboundedOp ((ZMod N × Fin 2) × (ZMod N × Fin 2) → ℝ)
      ((bfdPeriodicMass2D N h).toNormedAddCommGroup (bfdPeriodicMass2D_posDef N hh))
      ((bfdPeriodicMass2D N h).toInnerProductSpace (bfdPeriodicMass2D_posDef N hh).posSemidef)
      (bfdPeriodicMatrix2D N h c).toLin' 0 :=
  (isSemiboundedOp_toLin'_ofMatrix_iff (bfdPeriodicMass2D_posDef N hh) _ _).mpr
    (isMatrixSemibounded_bfdPeriodicMatrix2D N hh hc_lo hc_hi)
end Periodic2D

/-! ### 3. 2D Dirichlet Scheme, Ghost Extrapolations, PDE Compatibility & Erratum (§2.5.4) -/

section Dirichlet2D
/-- Global 2D Dirichlet tensor-product DG mass matrix `H_D ⊗ₖ H_D`. -/
def bfdDirichletMass2D (N : ℕ) (h : ℝ) :
    Matrix ((Fin N × Fin 2) × (Fin N × Fin 2)) ((Fin N × Fin 2) × (Fin N × Fin 2)) ℝ :=
  bfdDirichletMass N h ⊗ₖ bfdDirichletMass N h
theorem bfdDirichletMass2D_def (N : ℕ) (h : ℝ) :
    bfdDirichletMass2D N h = bfdDirichletMass N h ⊗ₖ bfdDirichletMass N h := by rfl
@[simp, grind =] theorem bfdDirichletMass2D_apply (N : ℕ) (h : ℝ)
    (p q : (Fin N × Fin 2) × (Fin N × Fin 2)) : bfdDirichletMass2D N h p q =
    bfdDirichletMass N h p.1 q.1 * bfdDirichletMass N h p.2 q.2 := by rfl
/-- Strict positive definiteness of `bfdDirichletMass2D N h` for `0 < h`. -/
theorem bfdDirichletMass2D_posDef (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (bfdDirichletMass2D N h).PosDef :=
  (bfdDirichletMass_posDef N hh).kronecker (bfdDirichletMass_posDef N hh)

/-- Global 2D homogeneous Dirichlet BFD Laplacian operator `Q_D ⊗ₖ 1 + 1 ⊗ₖ Q_D`. -/
def bfdDirichletMatrix2D (N : ℕ) (h c : ℝ) :
    Matrix ((Fin N × Fin 2) × (Fin N × Fin 2)) ((Fin N × Fin 2) × (Fin N × Fin 2)) ℝ :=
  Matrix.kroneckerSum (bfdDirichletMatrix N h c) (bfdDirichletMatrix N h c)
theorem bfdDirichletMatrix2D_def (N : ℕ) (h c : ℝ) : bfdDirichletMatrix2D N h c =
    Matrix.kroneckerSum (bfdDirichletMatrix N h c) (bfdDirichletMatrix N h c) := by rfl
@[simp, grind =] theorem bfdDirichletMatrix2D_apply (N : ℕ) (h c : ℝ)
    (p q : (Fin N × Fin 2) × (Fin N × Fin 2)) : bfdDirichletMatrix2D N h c p q =
    (if p.2 = q.2 then bfdDirichletMatrix N h c p.1 q.1 else 0) +
      (if p.1 = q.1 then bfdDirichletMatrix N h c p.2 q.2 else 0) :=
  Matrix.kroneckerSum_apply _ _ p q

/-- Strict DG energy negativity of `bfdDirichletMatrix2D N h c` for every nonzero vector `u`. -/
theorem bfdDirichletMatrix2D_energy_neg {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) {u : (Fin N × Fin 2) × (Fin N × Fin 2) → ℝ} (hu : u ≠ 0) :
    u ⬝ᵥ (bfdDirichletMass2D N h *ᵥ (bfdDirichletMatrix2D N h c *ᵥ u)) < 0 :=
  dotProduct_kroneckerSum_mulVec_neg (bfdDirichletMass_posDef N hh) (bfdDirichletMass_posDef N hh)
    (fun _ hx ↦ bfdDirichletMatrix_energy_neg hN hh hc hx)
    (fun _ hy ↦ bfdDirichletMatrix_energy_neg hN hh hc hy) hu
/-- Matrix-level `bfdDirichletMass2D`-semiboundedness (`α = 0`) of `bfdDirichletMatrix2D N h c`. -/
theorem isMatrixSemibounded_bfdDirichletMatrix2D {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    IsMatrixSemibounded (bfdDirichletMass2D N h) (bfdDirichletMatrix2D N h c) 0 := by
  have h1 := isMatrixSemibounded_bfdDirichletMatrix hN hh hc
  have hM := (bfdDirichletMass_posDef N hh).posSemidef
  simpa [bfdDirichletMass2D_def, bfdDirichletMatrix2D_def] using
    isMatrixSemibounded_kroneckerSum hM hM h1 h1
/-- Operator-level semiboundedness (`α = 0`) of `(bfdDirichletMatrix2D N h c).toLin'`. -/
theorem isSemiboundedOp_bfdDirichletMatrix2D {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    @IsSemiboundedOp ((Fin N × Fin 2) × (Fin N × Fin 2) → ℝ)
      ((bfdDirichletMass2D N h).toNormedAddCommGroup (bfdDirichletMass2D_posDef N hh))
      ((bfdDirichletMass2D N h).toInnerProductSpace (bfdDirichletMass2D_posDef N hh).posSemidef)
      (bfdDirichletMatrix2D N h c).toLin' 0 :=
  (isSemiboundedOp_toLin'_ofMatrix_iff (bfdDirichletMass2D_posDef N hh) _ _).mpr
    (isMatrixSemibounded_bfdDirichletMatrix2D hN hh hc)

/-- Sixth-order $O(h^6)$ Lagrange bounds for left-boundary x-ghost extrapolations. -/
theorem abs_ghostLeft_x_sub_le {u : ℝ × ℝ × ℝ → ℝ} {y t h M : ℝ}
    (hu : ContDiff ℝ 6 fun x ↦ u (x, y, t)) (hh : 0 ≤ h)
    (hM : ∀ x ∈ Icc (-3 * h / 4) (3 * h / 4), |iteratedDeriv 6 (fun ξ ↦ u (ξ, y, t)) x| ≤ M) :
    |ghostLeftOuter (u (3 * h / 4, y, t)) (u (0, y, t)) (iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) 0)
        (iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) 0) h - u (-3 * h / 4, y, t)| ≤
        M / 360 * (3 * h / 4) ^ 6 ∧
      |ghostLeftInner (u (h / 4, y, t)) (u (0, y, t)) (iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) 0)
        (iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) 0) h - u (-h / 4, y, t)| ≤
        M / 360 * (h / 4) ^ 6 :=
  ⟨abs_ghostLeftOuter_sub_le hu hh hM,
    abs_ghostLeftInner_sub_le hu hh fun x hx ↦ hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
/-- Sixth-order $O(h^6)$ Lagrange bounds for right-boundary x-ghost extrapolations. -/
theorem abs_ghostRight_x_sub_le {u : ℝ × ℝ × ℝ → ℝ} {y t h M : ℝ}
    (hu : ContDiff ℝ 6 fun x ↦ u (x, y, t)) (hh : 0 ≤ h)
    (hM : ∀ x ∈ Icc (Real.pi - 3 * h / 4) (Real.pi + 3 * h / 4),
      |iteratedDeriv 6 (fun ξ ↦ u (ξ, y, t)) x| ≤ M) :
    |ghostRightInner (u (Real.pi - h / 4, y, t)) (u (Real.pi, y, t))
        (iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) Real.pi)
        (iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) Real.pi) h - u (Real.pi + h / 4, y, t)| ≤
        M / 360 * (h / 4) ^ 6 ∧
      |ghostRightOuter (u (Real.pi - 3 * h / 4, y, t)) (u (Real.pi, y, t))
        (iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) Real.pi)
        (iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) Real.pi) h - u (Real.pi + 3 * h / 4, y, t)| ≤
        M / 360 * (3 * h / 4) ^ 6 :=
  ⟨abs_ghostRightInner_sub_le hu hh fun x hx ↦ hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    abs_ghostRightOuter_sub_le hu hh hM⟩
/-- Sixth-order $O(h^6)$ Lagrange bounds for bottom-boundary y-ghost extrapolations. -/
theorem abs_ghostLeft_y_sub_le {u : ℝ × ℝ × ℝ → ℝ} {x t h M : ℝ}
    (hu : ContDiff ℝ 6 fun y ↦ u (x, y, t)) (hh : 0 ≤ h)
    (hM : ∀ y ∈ Icc (-3 * h / 4) (3 * h / 4), |iteratedDeriv 6 (fun η ↦ u (x, η, t)) y| ≤ M) :
    |ghostLeftOuter (u (x, 3 * h / 4, t)) (u (x, 0, t)) (iteratedDeriv 2 (fun η ↦ u (x, η, t)) 0)
        (iteratedDeriv 4 (fun η ↦ u (x, η, t)) 0) h - u (x, -3 * h / 4, t)| ≤
        M / 360 * (3 * h / 4) ^ 6 ∧
      |ghostLeftInner (u (x, h / 4, t)) (u (x, 0, t)) (iteratedDeriv 2 (fun η ↦ u (x, η, t)) 0)
        (iteratedDeriv 4 (fun η ↦ u (x, η, t)) 0) h - u (x, -h / 4, t)| ≤
        M / 360 * (h / 4) ^ 6 :=
  ⟨abs_ghostLeftOuter_sub_le hu hh hM,
    abs_ghostLeftInner_sub_le hu hh fun y hy ↦ hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
/-- Sixth-order $O(h^6)$ Lagrange bounds for top-boundary y-ghost extrapolations. -/
theorem abs_ghostRight_y_sub_le {u : ℝ × ℝ × ℝ → ℝ} {x t h M : ℝ}
    (hu : ContDiff ℝ 6 fun y ↦ u (x, y, t)) (hh : 0 ≤ h)
    (hM : ∀ y ∈ Icc (Real.pi - 3 * h / 4) (Real.pi + 3 * h / 4),
      |iteratedDeriv 6 (fun η ↦ u (x, η, t)) y| ≤ M) :
    |ghostRightInner (u (x, Real.pi - h / 4, t)) (u (x, Real.pi, t))
        (iteratedDeriv 2 (fun η ↦ u (x, η, t)) Real.pi)
        (iteratedDeriv 4 (fun η ↦ u (x, η, t)) Real.pi) h - u (x, Real.pi + h / 4, t)| ≤
        M / 360 * (h / 4) ^ 6 ∧
      |ghostRightOuter (u (x, Real.pi - 3 * h / 4, t)) (u (x, Real.pi, t))
        (iteratedDeriv 2 (fun η ↦ u (x, η, t)) Real.pi)
        (iteratedDeriv 4 (fun η ↦ u (x, η, t)) Real.pi) h - u (x, Real.pi + 3 * h / 4, t)| ≤
        M / 360 * (3 * h / 4) ^ 6 :=
  ⟨abs_ghostRightInner_sub_le hu hh fun y hy ↦ hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    abs_ghostRightOuter_sub_le hu hh hM⟩

private lemma deriv_sub_sub {a b c : ℝ → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) :
    deriv (fun s ↦ a s - b s - c s) x = deriv a x - deriv b x - deriv c x := by
  change deriv ((a - b) - c) x = _; rw [deriv_sub (ha.sub hb) hc, deriv_sub ha hb]
private lemma iteratedDeriv_two_sub_sub {a b c : ℝ → ℝ} {x : ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c) :
    iteratedDeriv 2 (fun s ↦ a s - b s - c s) x =
      iteratedDeriv 2 a x - iteratedDeriv 2 b x - iteratedDeriv 2 c x := by
  have h1 : iteratedDeriv 2 ((fun s ↦ a s - b s) - c) x =
      iteratedDeriv 2 (fun s ↦ a s - b s) x - iteratedDeriv 2 c x :=
    iteratedDeriv_sub (ha.sub hb).contDiffAt hc.contDiffAt
  have h2 : iteratedDeriv 2 (a - b) x = iteratedDeriv 2 a x - iteratedDeriv 2 b x :=
    iteratedDeriv_sub ha.contDiffAt hb.contDiffAt
  exact h1.trans (by rw [show (fun s ↦ a s - b s) = a - b from rfl, h2])
private lemma deriv_partial_fst_2d {w : ℝ × ℝ → ℝ} (hw : Differentiable ℝ w) (a b : ℝ) :
    deriv (fun ξ ↦ w (ξ, b)) a = fderiv ℝ w (a, b) (1, 0) :=
  ((hw (a, b)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).deriv
private lemma deriv_partial_snd_2d {w : ℝ × ℝ → ℝ} (hw : Differentiable ℝ w) (a b : ℝ) :
    deriv (fun τ ↦ w (a, τ)) b = fderiv ℝ w (a, b) (0, 1) :=
  ((hw (a, b)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))).deriv
private lemma contDiff_partial_fst_2d {w : ℝ × ℝ → ℝ} {n : ℕ} (hw : ContDiff ℝ (n + 1) w) :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ w (ξ, p.2)) p.1 := by
  rw [funext fun p : ℝ × ℝ ↦ deriv_partial_fst_2d (hw.differentiable (by positivity)) p.1 p.2]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hw.fderiv_right le_rfl)
private lemma contDiff_partial_snd_2d {w : ℝ × ℝ → ℝ} {n : ℕ} (hw : ContDiff ℝ (n + 1) w) :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ deriv (fun τ ↦ w (p.1, τ)) p.2 := by
  rw [funext fun p : ℝ × ℝ ↦ deriv_partial_snd_2d (hw.differentiable (by positivity)) p.1 p.2]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hw.fderiv_right le_rfl)
private lemma deriv_partial_comm_2d {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) (a₀ b₀ : ℝ) :
    deriv (fun τ ↦ deriv (fun ξ ↦ w (ξ, τ)) a₀) b₀ =
      deriv (fun ξ ↦ deriv (fun τ ↦ w (ξ, τ)) b₀) a₀ := by
  have hd := hw.differentiable two_ne_zero
  have hdf := (hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (a₀, b₀)
  simp_rw [deriv_partial_fst_2d hd, deriv_partial_snd_2d hd]
  have e1 := (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (a₀, b₀)
    hdf.hasFDerivAt).comp_hasDerivAt b₀ ((hasDerivAt_const b₀ a₀).prodMk (hasDerivAt_id b₀))).deriv
  have e2 := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (a₀, b₀)
    hdf.hasFDerivAt).comp_hasDerivAt a₀ ((hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ b₀))).deriv
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply, id_eq] at e1 e2
  rw [e1, e2]; exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
private lemma deriv_snd_iteratedDeriv_two_fst_2d {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 3 w)
    (a₀ b₀ : ℝ) : deriv (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ w (ξ, τ)) a₀) b₀ =
      iteratedDeriv 2 (fun ξ ↦ deriv (fun τ ↦ w (ξ, τ)) b₀) a₀ := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hstep : (fun ξ ↦ deriv (fun τ ↦ deriv (fun ξ' ↦ w (ξ', τ)) ξ) b₀) =
      fun ξ ↦ deriv (fun ξ' ↦ deriv (fun τ ↦ w (ξ', τ)) b₀) ξ :=
    funext fun ξ ↦ deriv_partial_comm_2d (hw.of_le (by norm_num)) ξ b₀
  simpa [hstep] using deriv_partial_comm_2d (contDiff_partial_fst_2d (n := 2) hw) a₀ b₀
private lemma iteratedDeriv_two_snd_fst_comm {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 4 w) (a₀ b₀ : ℝ) :
    iteratedDeriv 2 (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ w (ξ, τ)) a₀) b₀ =
      iteratedDeriv 2 (fun ξ ↦ iteratedDeriv 2 (fun τ ↦ w (ξ, τ)) b₀) a₀ := by
  have h1 : deriv (fun s ↦ iteratedDeriv 2 (fun ξ ↦ w (ξ, s)) a₀) =
      fun τ ↦ iteratedDeriv 2 (fun ξ ↦ deriv (fun s ↦ w (ξ, s)) τ) a₀ :=
    funext fun τ ↦ deriv_snd_iteratedDeriv_two_fst_2d (hw.of_le (by norm_num)) a₀ τ
  rw [show iteratedDeriv 2 (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ w (ξ, τ)) a₀) b₀ =
      deriv (deriv fun s ↦ iteratedDeriv 2 (fun ξ ↦ w (ξ, s)) a₀) b₀ by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero], h1]
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    deriv_snd_iteratedDeriv_two_fst_2d (contDiff_partial_snd_2d (n := 3) hw) a₀ b₀

private lemma dirichlet2D_uxx_at {u F : ℝ × ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (hpde : ∀ x y t, deriv (fun s ↦ u (x, y, s)) t =
      iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x + iteratedDeriv 2 (fun η ↦ u (x, η, t)) y +
        F (x, y, t)) (hg : ∀ y t, u (x₀, y, t) = g (y, t)) (y t : ℝ) :
    iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x₀ =
      deriv (fun s ↦ g (y, s)) t - iteratedDeriv 2 (fun η ↦ g (η, t)) y - F (x₀, y, t) := by
  have hp := hpde x₀ y t
  rw [show (fun s ↦ u (x₀, y, s)) = fun s ↦ g (y, s) from funext fun s ↦ hg y s,
    show (fun η ↦ u (x₀, η, t)) = fun η ↦ g (η, t) from funext fun η ↦ hg η t] at hp; linarith

private lemma dirichlet2D_uxxxx_at {u F : ℝ × ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hpde : ∀ x y t, deriv (fun s ↦ u (x, y, s)) t =
      iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x + iteratedDeriv 2 (fun η ↦ u (x, η, t)) y +
        F (x, y, t)) (hg : ∀ y t, u (x₀, y, t) = g (y, t)) (y t : ℝ) :
    iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) x₀ = iteratedDeriv 2 (fun s ↦ g (y, s)) t -
      2 * deriv (fun s ↦ iteratedDeriv 2 (fun η ↦ g (η, s)) y) t - deriv (fun s ↦ F (x₀, y, s)) t +
      iteratedDeriv 4 (fun η ↦ g (η, t)) y + iteratedDeriv 2 (fun η ↦ F (x₀, η, t)) y -
      iteratedDeriv 2 (fun ξ ↦ F (ξ, y, t)) x₀ := by
  have hu_xt : ContDiff ℝ 4 fun p : ℝ × ℝ ↦ u (p.1, y, p.2) :=
    hu.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hu_xy : ContDiff ℝ 4 fun p : ℝ × ℝ ↦ u (p.1, p.2, t) :=
    hu.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hg_cd : ContDiff ℝ 4 g := by
    rw [show g = fun p : ℝ × ℝ ↦ u (x₀, p.1, p.2) from funext fun p ↦ (hg p.1 p.2).symm]
    exact hu.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hF_yt : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ F (x₀, p.1, p.2) :=
    hF.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hcomp4 : ∀ (f : ℝ → ℝ) (z : ℝ), iteratedDeriv 2 (iteratedDeriv 2 f) z =
      iteratedDeriv 4 f z := fun f z ↦ by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hstep1 : iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) x₀ =
      iteratedDeriv 2 (fun ξ ↦ deriv (fun s ↦ u (ξ, y, s)) t) x₀ -
        iteratedDeriv 2 (fun ξ ↦ iteratedDeriv 2 (fun η ↦ u (ξ, η, t)) y) x₀ -
        iteratedDeriv 2 (fun ξ ↦ F (ξ, y, t)) x₀ := by
    have hut_x : ContDiff ℝ 2 fun ξ ↦ deriv (fun s ↦ u (ξ, y, s)) t :=
      ((contDiff_partial_snd_2d (n := 3) hu_xt).of_le (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)
    have huyy_x : ContDiff ℝ 2 fun ξ ↦ iteratedDeriv 2 (fun η ↦ u (ξ, η, t)) y := by
      rw [show (fun ξ ↦ iteratedDeriv 2 (fun η ↦ u (ξ, η, t)) y) =
          fun ξ ↦ deriv (fun η ↦ deriv (fun η' ↦ u (ξ, η', t)) η) y by
        ext ξ; simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
      exact (contDiff_partial_snd_2d (n := 2) (contDiff_partial_snd_2d (n := 3) hu_xy)).comp
        (contDiff_id.prodMk contDiff_const)
    rw [← hcomp4, show iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) = fun ξ ↦
        deriv (fun s ↦ u (ξ, y, s)) t - iteratedDeriv 2 (fun η ↦ u (ξ, η, t)) y - F (ξ, y, t) from
      funext fun ξ ↦ by linarith [hpde ξ y t]]
    exact iteratedDeriv_two_sub_sub hut_x huyy_x
      (hF.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
  have hstep2 : iteratedDeriv 2 (fun ξ ↦ deriv (fun s ↦ u (ξ, y, s)) t) x₀ =
      iteratedDeriv 2 (fun s ↦ g (y, s)) t -
        deriv (fun s ↦ iteratedDeriv 2 (fun η ↦ g (η, s)) y) t -
        deriv (fun s ↦ F (x₀, y, s)) t := by
    rw [← deriv_snd_iteratedDeriv_two_fst_2d (hu_xt.of_le (by norm_num)) x₀ t,
      show (fun s ↦ iteratedDeriv 2 (fun ξ ↦ u (ξ, y, s)) x₀) = fun s ↦
          deriv (fun r ↦ g (y, r)) s - iteratedDeriv 2 (fun η ↦ g (η, s)) y - F (x₀, y, s) from
        funext fun s ↦ dirichlet2D_uxx_at hpde hg y s]
    have hgyy_s : DifferentiableAt ℝ (fun s ↦ iteratedDeriv 2 (fun η ↦ g (η, s)) y) t := by
      rw [show (fun s ↦ iteratedDeriv 2 (fun η ↦ g (η, s)) y) =
          fun s ↦ deriv (fun η ↦ deriv (fun η' ↦ g (η', s)) η) y by
        ext s; simp only [iteratedDeriv_succ, iteratedDeriv_zero]]
      exact ((contDiff_partial_fst_2d (n := 2) (contDiff_partial_fst_2d (n := 3) hg_cd)).comp
        (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero t
    have hgt_s : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ g (y, r)) s) t :=
      (((contDiff_partial_snd_2d (n := 3) hg_cd).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by positivity)) t
    have hFt_s : DifferentiableAt ℝ (fun s ↦ F (x₀, y, s)) t :=
      ((hF_yt.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero) t
    rw [deriv_sub_sub hgt_s hgyy_s hFt_s]; simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hstep3 : iteratedDeriv 2 (fun ξ ↦ iteratedDeriv 2 (fun η ↦ u (ξ, η, t)) y) x₀ =
      deriv (fun s ↦ iteratedDeriv 2 (fun η ↦ g (η, s)) y) t -
        iteratedDeriv 4 (fun η ↦ g (η, t)) y - iteratedDeriv 2 (fun η ↦ F (x₀, η, t)) y := by
    rw [← iteratedDeriv_two_snd_fst_comm hu_xy x₀ y,
      show (fun η ↦ iteratedDeriv 2 (fun ξ ↦ u (ξ, η, t)) x₀) = fun η ↦
          deriv (fun s ↦ g (η, s)) t - iteratedDeriv 2 (fun η' ↦ g (η', t)) η - F (x₀, η, t) from
        funext fun η ↦ dirichlet2D_uxx_at hpde hg η t]
    have hgt_y : ContDiff ℝ 2 fun η ↦ deriv (fun s ↦ g (η, s)) t :=
      ((contDiff_partial_snd_2d (n := 3) hg_cd).of_le (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)
    have hgyy_y : ContDiff ℝ 2 (iteratedDeriv 2 fun η' ↦ g (η', t)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hg_cd.comp (contDiff_id.prodMk contDiff_const)).iterate_deriv' 2 2
    have hFy_y : ContDiff ℝ 2 fun η ↦ F (x₀, η, t) := hF_yt.comp (contDiff_id.prodMk contDiff_const)
    rw [iteratedDeriv_two_sub_sub hgt_y hgyy_y hFy_y,
      ← deriv_snd_iteratedDeriv_two_fst_2d (hg_cd.of_le (by norm_num)) y t,
      hcomp4 (fun η ↦ g (η, t)) y]
  linarith [hstep1, hstep2, hstep3]

section Compatibility2D
variable {u F : ℝ × ℝ × ℝ → ℝ} {g₀ gpi h₀ hpi : ℝ × ℝ → ℝ}
  (hpde : ∀ x y t, deriv (fun s ↦ u (x, y, s)) t =
    iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x + iteratedDeriv 2 (fun η ↦ u (x, η, t)) y +
      F (x, y, t))
private lemma swapXY_cd {w : ℝ × ℝ × ℝ → ℝ} {n : ℕ} (hw : ContDiff ℝ n w) :
    ContDiff ℝ n fun p : ℝ × ℝ × ℝ ↦ w (p.2.1, p.1, p.2.2) :=
  hw.comp ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
include hpde
private lemma swapXY_pde : ∀ y x t, deriv (fun s ↦ u (x, y, s)) t =
    iteratedDeriv 2 (fun η ↦ u (x, η, t)) y + iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x +
      F (x, y, t) := fun y x t ↦ by linarith [hpde x y t]
/-- Second x-derivative compatibility at `x = 0` for `u_t = u_{xx} + u_{yy} + F`. -/
theorem dirichlet2D_uxx_zero_x (hg₀ : ∀ y t, u (0, y, t) = g₀ (y, t)) (y t : ℝ) :
    iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) 0 =
      deriv (fun s ↦ g₀ (y, s)) t - iteratedDeriv 2 (fun η ↦ g₀ (η, t)) y - F (0, y, t) :=
  dirichlet2D_uxx_at hpde hg₀ y t
/-- Second x-derivative compatibility at `x = π` for `u_t = u_{xx} + u_{yy} + F`. -/
theorem dirichlet2D_uxx_pi_x (hgpi : ∀ y t, u (Real.pi, y, t) = gpi (y, t)) (y t : ℝ) :
    iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) Real.pi =
      deriv (fun s ↦ gpi (y, s)) t - iteratedDeriv 2 (fun η ↦ gpi (η, t)) y - F (Real.pi, y, t) :=
  dirichlet2D_uxx_at hpde hgpi y t
/-- Fourth x-derivative compatibility at `x = 0` for a `C^4` solution of 2D heat equation. -/
theorem dirichlet2D_uxxxx_zero_x (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hg₀ : ∀ y t, u (0, y, t) = g₀ (y, t)) (y t : ℝ) :
    iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) 0 = iteratedDeriv 2 (fun s ↦ g₀ (y, s)) t -
      2 * deriv (fun s ↦ iteratedDeriv 2 (fun η ↦ g₀ (η, s)) y) t -
      deriv (fun s ↦ F (0, y, s)) t + iteratedDeriv 4 (fun η ↦ g₀ (η, t)) y +
      iteratedDeriv 2 (fun η ↦ F (0, η, t)) y - iteratedDeriv 2 (fun ξ ↦ F (ξ, y, t)) 0 :=
  dirichlet2D_uxxxx_at hu hF hpde hg₀ y t
/-- Repaired fourth x-derivative compatibility at `x = π` with the boundary source term
`-F_{xx}(π, y, t)`. -/
theorem dirichlet2D_uxxxx_pi_x (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hgpi : ∀ y t, u (Real.pi, y, t) = gpi (y, t)) (y t : ℝ) :
    iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) Real.pi = iteratedDeriv 2 (fun s ↦ gpi (y, s)) t -
      2 * deriv (fun s ↦ iteratedDeriv 2 (fun η ↦ gpi (η, s)) y) t -
      deriv (fun s ↦ F (Real.pi, y, s)) t + iteratedDeriv 4 (fun η ↦ gpi (η, t)) y +
      iteratedDeriv 2 (fun η ↦ F (Real.pi, η, t)) y -
      iteratedDeriv 2 (fun ξ ↦ F (ξ, y, t)) Real.pi :=
  dirichlet2D_uxxxx_at hu hF hpde hgpi y t
/-- Second y-derivative compatibility at `y = 0` for `u_t = u_{xx} + u_{yy} + F`. -/
theorem dirichlet2D_uyy_zero_y (hh₀ : ∀ x t, u (x, 0, t) = h₀ (x, t)) (x t : ℝ) :
    iteratedDeriv 2 (fun η ↦ u (x, η, t)) 0 =
      deriv (fun s ↦ h₀ (x, s)) t - iteratedDeriv 2 (fun ξ ↦ h₀ (ξ, t)) x - F (x, 0, t) :=
  dirichlet2D_uxx_at (u := fun p ↦ u (p.2.1, p.1, p.2.2)) (F := fun p ↦ F (p.2.1, p.1, p.2.2))
    (swapXY_pde hpde) hh₀ x t
/-- Second y-derivative compatibility at `y = π` for `u_t = u_{xx} + u_{yy} + F`. -/
theorem dirichlet2D_uyy_pi_y (hhpi : ∀ x t, u (x, Real.pi, t) = hpi (x, t)) (x t : ℝ) :
    iteratedDeriv 2 (fun η ↦ u (x, η, t)) Real.pi =
      deriv (fun s ↦ hpi (x, s)) t - iteratedDeriv 2 (fun ξ ↦ hpi (ξ, t)) x - F (x, Real.pi, t) :=
  dirichlet2D_uxx_at (u := fun p ↦ u (p.2.1, p.1, p.2.2)) (F := fun p ↦ F (p.2.1, p.1, p.2.2))
    (swapXY_pde hpde) hhpi x t
/-- Fourth y-derivative compatibility at `y = 0` for a `C^4` solution of 2D heat equation. -/
theorem dirichlet2D_uyyyy_zero_y (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hh₀ : ∀ x t, u (x, 0, t) = h₀ (x, t)) (x t : ℝ) :
    iteratedDeriv 4 (fun η ↦ u (x, η, t)) 0 = iteratedDeriv 2 (fun s ↦ h₀ (x, s)) t -
      2 * deriv (fun s ↦ iteratedDeriv 2 (fun ξ ↦ h₀ (ξ, s)) x) t -
      deriv (fun s ↦ F (x, 0, s)) t + iteratedDeriv 4 (fun ξ ↦ h₀ (ξ, t)) x +
      iteratedDeriv 2 (fun ξ ↦ F (ξ, 0, t)) x - iteratedDeriv 2 (fun η ↦ F (x, η, t)) 0 :=
  dirichlet2D_uxxxx_at (u := fun p ↦ u (p.2.1, p.1, p.2.2)) (F := fun p ↦ F (p.2.1, p.1, p.2.2))
    (swapXY_cd hu) (swapXY_cd hF) (swapXY_pde hpde) hh₀ x t
/-- Fourth y-derivative compatibility at `y = π` for a `C^4` solution of 2D heat equation. -/
theorem dirichlet2D_uyyyy_pi_y (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hhpi : ∀ x t, u (x, Real.pi, t) = hpi (x, t)) (x t : ℝ) :
    iteratedDeriv 4 (fun η ↦ u (x, η, t)) Real.pi = iteratedDeriv 2 (fun s ↦ hpi (x, s)) t -
      2 * deriv (fun s ↦ iteratedDeriv 2 (fun ξ ↦ hpi (ξ, s)) x) t -
      deriv (fun s ↦ F (x, Real.pi, s)) t + iteratedDeriv 4 (fun ξ ↦ hpi (ξ, t)) x +
      iteratedDeriv 2 (fun ξ ↦ F (ξ, Real.pi, t)) x -
      iteratedDeriv 2 (fun η ↦ F (x, η, t)) Real.pi :=
  dirichlet2D_uxxxx_at (u := fun p ↦ u (p.2.1, p.1, p.2.2)) (F := fun p ↦ F (p.2.1, p.1, p.2.2))
    (swapXY_cd hu) (swapXY_cd hF) (swapXY_pde hpde) hhpi x t
end Compatibility2D

/-- Counterexample showing that replacing `-F_{xx}(π, y, t)` by `-F_{xx}(0, y, t)` in the fourth
x-derivative compatibility formula at `x = π` fails for the smooth solution
`u(x, y, t) = x^5 / 120`, `F(x, y, t) = -x^3 / 6` of `u_t = u_{xx} + u_{yy} + F` (`0 ≠ π`). -/
theorem dirichlet2D_uxxxx_pi_literal_counterexample :
    ∃ u F : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ F ∧
      (∀ x y t, deriv (fun s ↦ u (x, y, s)) t =
        iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x +
          iteratedDeriv 2 (fun η ↦ u (x, η, t)) y + F (x, y, t)) ∧
      (∀ y t, iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) Real.pi = Real.pi ∧
        iteratedDeriv 2 (fun s ↦ u (Real.pi, y, s)) t -
          2 * deriv (fun s ↦ iteratedDeriv 2 (fun η ↦ u (Real.pi, η, s)) y) t -
          deriv (fun s ↦ F (Real.pi, y, s)) t + iteratedDeriv 4 (fun η ↦ u (Real.pi, η, t)) y +
          iteratedDeriv 2 (fun η ↦ F (Real.pi, η, t)) y -
          iteratedDeriv 2 (fun ξ ↦ F (ξ, y, t)) Real.pi = Real.pi ∧
        iteratedDeriv 2 (fun s ↦ u (Real.pi, y, s)) t -
          2 * deriv (fun s ↦ iteratedDeriv 2 (fun η ↦ u (Real.pi, η, s)) y) t -
          deriv (fun s ↦ F (Real.pi, y, s)) t + iteratedDeriv 4 (fun η ↦ u (Real.pi, η, t)) y +
          iteratedDeriv 2 (fun η ↦ F (Real.pi, η, t)) y -
          iteratedDeriv 2 (fun ξ ↦ F (ξ, y, t)) 0 ≠
            iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) Real.pi) := by
  let u : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 5 / 120; let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ -(p.1 ^ 3) / 6
  have hu_cd : ContDiff ℝ ∞ u := by fun_prop
  have hF_cd : ContDiff ℝ ∞ F := by fun_prop
  have hpow : ∀ (c : ℝ) (k n : ℕ) (x : ℝ),
      iteratedDeriv k (fun ξ : ℝ ↦ c * ξ ^ n) x = c * ((n.descFactorial k : ℝ) * x ^ (n - k)) := by
    intro c k n x
    rw [show (fun ξ : ℝ ↦ c * ξ ^ n) = c • fun ξ : ℝ ↦ ξ ^ n from rfl,
      iteratedDeriv_const_smul_field, iteratedDeriv_pow, smul_eq_mul]
  have huxx : ∀ x y t, iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x = x ^ 3 / 6 := fun x y t ↦ by
    rw [show (fun ξ : ℝ ↦ u (ξ, y, t)) = fun ξ : ℝ ↦ (1 / 120 : ℝ) * ξ ^ 5 from
      funext fun ξ ↦ by simp [u]; ring, hpow]; norm_num [Nat.descFactorial]; ring
  have huxxxx : ∀ x y t, iteratedDeriv 4 (fun ξ ↦ u (ξ, y, t)) x = x := fun x y t ↦ by
    rw [show (fun ξ : ℝ ↦ u (ξ, y, t)) = fun ξ : ℝ ↦ (1 / 120 : ℝ) * ξ ^ 5 from
      funext fun ξ ↦ by simp [u]; ring, hpow]; norm_num [Nat.descFactorial]; ring
  have hFxx : ∀ x y t, iteratedDeriv 2 (fun ξ ↦ F (ξ, y, t)) x = -x := fun x y t ↦ by
    rw [show (fun ξ : ℝ ↦ F (ξ, y, t)) = fun ξ : ℝ ↦ (-1 / 6 : ℝ) * ξ ^ 3 from
      funext fun ξ ↦ by simp [F]; ring, hpow]; norm_num [Nat.descFactorial]; ring
  have hpde : ∀ x y t, deriv (fun s ↦ u (x, y, s)) t = iteratedDeriv 2 (fun ξ ↦ u (ξ, y, t)) x +
      iteratedDeriv 2 (fun η ↦ u (x, η, t)) y + F (x, y, t) := fun x y t ↦ by
    rw [huxx]; simp [u, F, iteratedDeriv_const]; ring
  refine ⟨u, F, hu_cd, hF_cd, hpde, fun y t ↦ ?_⟩
  have hrep := dirichlet2D_uxxxx_pi_x hpde (gpi := fun p ↦ u (Real.pi, p.1, p.2))
    (hu_cd.of_le (by simp)) (hF_cd.of_le (by simp)) (fun _ _ ↦ rfl) y t
  refine ⟨huxxxx Real.pi y t, by rw [← hrep, huxxxx], ?_⟩
  rw [huxxxx, hFxx]; simp only [u, F, iteratedDeriv_const, deriv_const', mul_zero, sub_zero,
    neg_zero]; norm_num [Real.pi_ne_zero.symm]
end Dirichlet2D

/-! ### 4. 3D Periodic and Dirichlet Grids, Operators, Face-$\Theta$ & Non-Vacuity (§2.6) -/

section MultiDim3D
/-- Eight-point tensor-product block node `(x_{i ± 1/4}, y_{j ± 1/4}, z_{k ± 1/4})` on a 3D cell. -/
def bfdBlockNode3D (h : ℝ) (i j k : ℕ) (r s t : Fin 2) : ℝ × ℝ × ℝ :=
  (bfdBlockNode h i r, bfdBlockNode h j s, bfdBlockNode h k t)
theorem bfdBlockNode3D_def (h : ℝ) (i j k : ℕ) (r s t : Fin 2) :
    bfdBlockNode3D h i j k r s t = (bfdBlockNode h i r, bfdBlockNode h j s, bfdBlockNode h k t) :=
  by rfl
@[simp, grind =] theorem bfdBlockNode3D_fst (h : ℝ) (i j k : ℕ) (r s t : Fin 2) :
    (bfdBlockNode3D h i j k r s t).1 = bfdBlockNode h i r := by rfl
@[simp, grind =] theorem bfdBlockNode3D_snd_fst (h : ℝ) (i j k : ℕ) (r s t : Fin 2) :
    (bfdBlockNode3D h i j k r s t).2.1 = bfdBlockNode h j s := by rfl
@[simp, grind =] theorem bfdBlockNode3D_snd_snd (h : ℝ) (i j k : ℕ) (r s t : Fin 2) :
    (bfdBlockNode3D h i j k r s t).2.2 = bfdBlockNode h k t := by rfl
/-- Every 3D periodic block node lies strictly inside `(0, 2π)^3`. -/
theorem bfdBlockNode3D_mem_Ioo {N i j k : ℕ} (hi : i < N) (hj : j < N) (hk : k < N)
    (r s t : Fin 2) : bfdBlockNode3D (bfdStep N) i j k r s t ∈
      Ioo 0 (2 * Real.pi) ×ˢ (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) :=
  ⟨bfdBlockNode_mem_Ioo hi r, bfdBlockNode_mem_Ioo hj s, bfdBlockNode_mem_Ioo hk t⟩
/-- Every 3D Dirichlet block node lies strictly inside `(0, π)^3`. -/
theorem bfdBlockNode3D_dirichlet_mem_Ioo {N i j k : ℕ} (hi : i < N) (hj : j < N) (hk : k < N)
    (r s t : Fin 2) : bfdBlockNode3D (dirichletStep N) i j k r s t ∈
      Ioo 0 Real.pi ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) :=
  ⟨bfdBlockNode_dirichlet_mem_Ioo hi r, bfdBlockNode_dirichlet_mem_Ioo hj s,
    bfdBlockNode_dirichlet_mem_Ioo hk t⟩

/-- Global 3D periodic tensor-product DG mass matrix `(H ⊗ₖ H) ⊗ₖ H`. -/
def bfdPeriodicMass3D (N : ℕ) (h : ℝ) :
    Matrix (((ZMod N × Fin 2) × (ZMod N × Fin 2)) × (ZMod N × Fin 2))
      (((ZMod N × Fin 2) × (ZMod N × Fin 2)) × (ZMod N × Fin 2)) ℝ :=
  (bfdPeriodicMass N h ⊗ₖ bfdPeriodicMass N h) ⊗ₖ bfdPeriodicMass N h
theorem bfdPeriodicMass3D_def (N : ℕ) (h : ℝ) : bfdPeriodicMass3D N h =
    (bfdPeriodicMass N h ⊗ₖ bfdPeriodicMass N h) ⊗ₖ bfdPeriodicMass N h := by rfl
@[simp, grind =] theorem bfdPeriodicMass3D_apply (N : ℕ) (h : ℝ)
    (p q : ((ZMod N × Fin 2) × (ZMod N × Fin 2)) × (ZMod N × Fin 2)) : bfdPeriodicMass3D N h p q =
    (bfdPeriodicMass N h p.1.1 q.1.1 * bfdPeriodicMass N h p.1.2 q.1.2) *
      bfdPeriodicMass N h p.2 q.2 := by rfl
/-- Strict positive definiteness of `bfdPeriodicMass3D N h` for `[NeZero N]` and `0 < h`. -/
theorem bfdPeriodicMass3D_posDef (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) :
    (bfdPeriodicMass3D N h).PosDef :=
  (bfdPeriodicMass2D_posDef N hh).kronecker (bfdPeriodicMass_posDef N hh)
/-- Global 3D periodic BFD Laplacian operator `Matrix.kroneckerSum3 Q Q Q`. -/
def bfdPeriodicMatrix3D (N : ℕ) (h c : ℝ) :
    Matrix (((ZMod N × Fin 2) × (ZMod N × Fin 2)) × (ZMod N × Fin 2))
      (((ZMod N × Fin 2) × (ZMod N × Fin 2)) × (ZMod N × Fin 2)) ℝ :=
  Matrix.kroneckerSum3 (bfdPeriodicMatrix N h c) (bfdPeriodicMatrix N h c)
    (bfdPeriodicMatrix N h c)
theorem bfdPeriodicMatrix3D_def (N : ℕ) (h c : ℝ) : bfdPeriodicMatrix3D N h c =
    Matrix.kroneckerSum3 (bfdPeriodicMatrix N h c) (bfdPeriodicMatrix N h c)
      (bfdPeriodicMatrix N h c) := by rfl
/-- Matrix-level `bfdPeriodicMass3D`-semiboundedness (`α = 0`) of `bfdPeriodicMatrix3D N h c`. -/
theorem isMatrixSemibounded_bfdPeriodicMatrix3D (N : ℕ) [NeZero N]
    {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    IsMatrixSemibounded (bfdPeriodicMass3D N h) (bfdPeriodicMatrix3D N h c) 0 := by
  have h1 := isMatrixSemibounded_bfdPeriodicMatrix N hh hc_lo hc_hi
  have hM := (bfdPeriodicMass_posDef N hh).posSemidef
  simpa [bfdPeriodicMass3D_def, bfdPeriodicMatrix3D_def] using
    isMatrixSemibounded_kroneckerSum3 hM hM hM h1 h1 h1
/-- Operator-level semiboundedness (`α = 0`) of `(bfdPeriodicMatrix3D N h c).toLin'`. -/
theorem isSemiboundedOp_bfdPeriodicMatrix3D (N : ℕ) [NeZero N]
    {h c : ℝ} (hh : 0 < h) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    @IsSemiboundedOp (((ZMod N × Fin 2) × (ZMod N × Fin 2)) × (ZMod N × Fin 2) → ℝ)
      ((bfdPeriodicMass3D N h).toNormedAddCommGroup (bfdPeriodicMass3D_posDef N hh))
      ((bfdPeriodicMass3D N h).toInnerProductSpace (bfdPeriodicMass3D_posDef N hh).posSemidef)
      (bfdPeriodicMatrix3D N h c).toLin' 0 :=
  (isSemiboundedOp_toLin'_ofMatrix_iff (bfdPeriodicMass3D_posDef N hh) _ _).mpr
    (isMatrixSemibounded_bfdPeriodicMatrix3D N hh hc_lo hc_hi)

/-- Global 3D Dirichlet tensor-product DG mass matrix `(H_D ⊗ₖ H_D) ⊗ₖ H_D`. -/
def bfdDirichletMass3D (N : ℕ) (h : ℝ) :
    Matrix (((Fin N × Fin 2) × (Fin N × Fin 2)) × (Fin N × Fin 2))
      (((Fin N × Fin 2) × (Fin N × Fin 2)) × (Fin N × Fin 2)) ℝ :=
  (bfdDirichletMass N h ⊗ₖ bfdDirichletMass N h) ⊗ₖ bfdDirichletMass N h
theorem bfdDirichletMass3D_def (N : ℕ) (h : ℝ) : bfdDirichletMass3D N h =
    (bfdDirichletMass N h ⊗ₖ bfdDirichletMass N h) ⊗ₖ bfdDirichletMass N h := by rfl
@[simp, grind =] theorem bfdDirichletMass3D_apply (N : ℕ) (h : ℝ)
    (p q : ((Fin N × Fin 2) × (Fin N × Fin 2)) × (Fin N × Fin 2)) : bfdDirichletMass3D N h p q =
    (bfdDirichletMass N h p.1.1 q.1.1 * bfdDirichletMass N h p.1.2 q.1.2) *
      bfdDirichletMass N h p.2 q.2 := by rfl
/-- Strict positive definiteness of `bfdDirichletMass3D N h` for `0 < h`. -/
theorem bfdDirichletMass3D_posDef (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (bfdDirichletMass3D N h).PosDef :=
  (bfdDirichletMass2D_posDef N hh).kronecker (bfdDirichletMass_posDef N hh)
/-- Global 3D homogeneous Dirichlet BFD Laplacian operator `Matrix.kroneckerSum3 Q_D Q_D Q_D`. -/
def bfdDirichletMatrix3D (N : ℕ) (h c : ℝ) :
    Matrix (((Fin N × Fin 2) × (Fin N × Fin 2)) × (Fin N × Fin 2))
      (((Fin N × Fin 2) × (Fin N × Fin 2)) × (Fin N × Fin 2)) ℝ :=
  Matrix.kroneckerSum3 (bfdDirichletMatrix N h c) (bfdDirichletMatrix N h c)
    (bfdDirichletMatrix N h c)
theorem bfdDirichletMatrix3D_def (N : ℕ) (h c : ℝ) : bfdDirichletMatrix3D N h c =
    Matrix.kroneckerSum3 (bfdDirichletMatrix N h c) (bfdDirichletMatrix N h c)
      (bfdDirichletMatrix N h c) := by rfl
/-- Strict DG energy negativity of `bfdDirichletMatrix3D N h c` for every nonzero vector `u`. -/
theorem bfdDirichletMatrix3D_energy_neg {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1)
    {u : ((Fin N × Fin 2) × (Fin N × Fin 2)) × (Fin N × Fin 2) → ℝ} (hu : u ≠ 0) :
    u ⬝ᵥ (bfdDirichletMass3D N h *ᵥ (bfdDirichletMatrix3D N h c *ᵥ u)) < 0 :=
  dotProduct_kroneckerSum3_mulVec_neg (bfdDirichletMass_posDef N hh)
    (bfdDirichletMass_posDef N hh) (bfdDirichletMass_posDef N hh)
    (fun _ hx ↦ bfdDirichletMatrix_energy_neg hN hh hc hx)
    (fun _ hy ↦ bfdDirichletMatrix_energy_neg hN hh hc hy)
    (fun _ hz ↦ bfdDirichletMatrix_energy_neg hN hh hc hz) hu
/-- Matrix-level `bfdDirichletMass3D`-semiboundedness (`α = 0`) of `bfdDirichletMatrix3D N h c`. -/
theorem isMatrixSemibounded_bfdDirichletMatrix3D {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    IsMatrixSemibounded (bfdDirichletMass3D N h) (bfdDirichletMatrix3D N h c) 0 := by
  have h1 := isMatrixSemibounded_bfdDirichletMatrix hN hh hc
  have hM := (bfdDirichletMass_posDef N hh).posSemidef
  simpa [bfdDirichletMass3D_def, bfdDirichletMatrix3D_def] using
    isMatrixSemibounded_kroneckerSum3 hM hM hM h1 h1 h1
/-- Operator-level semiboundedness (`α = 0`) of `(bfdDirichletMatrix3D N h c).toLin'`. -/
theorem isSemiboundedOp_bfdDirichletMatrix3D {N : ℕ} (hN : 2 ≤ N) {h c : ℝ} (hh : 0 < h)
    (hc : -1 ≤ c ∧ c ≤ 1) :
    @IsSemiboundedOp (((Fin N × Fin 2) × (Fin N × Fin 2)) × (Fin N × Fin 2) → ℝ)
      ((bfdDirichletMass3D N h).toNormedAddCommGroup (bfdDirichletMass3D_posDef N hh))
      ((bfdDirichletMass3D N h).toInnerProductSpace (bfdDirichletMass3D_posDef N hh).posSemidef)
      (bfdDirichletMatrix3D N h c).toLin' 0 :=
  (isSemiboundedOp_toLin'_ofMatrix_iff (bfdDirichletMass3D_posDef N hh) _ _).mpr
    (isMatrixSemibounded_bfdDirichletMatrix3D hN hh hc)

/-- 2D face integral of a 1D four-point interface functional `θ` over
`[y_c - h / 2, y_c + h / 2] × [z_c - h / 2, z_c + h / 2]` for a bilinear `P_1 × P_1` nodal
interpolant. -/
def thetaFaceIntegral (θ : (Fin 4 → ℝ) → ℝ) (y_c z_c h : ℝ) (x₀₀ x₀₁ x₁₀ x₁₁ : Fin 4 → ℝ) : ℝ :=
  ∫ z in (z_c - h / 2)..(z_c + h / 2), ∫ y in (y_c - h / 2)..(y_c + h / 2),
    θ (fun k ↦ dgCellInterp z_c h
      ![dgCellInterp y_c h ![x₀₀ k, x₁₀ k] y, dgCellInterp y_c h ![x₀₁ k, x₁₁ k] y] z)
theorem thetaFaceIntegral_def (θ : (Fin 4 → ℝ) → ℝ) (y_c z_c h : ℝ)
    (x₀₀ x₀₁ x₁₀ x₁₁ : Fin 4 → ℝ) : thetaFaceIntegral θ y_c z_c h x₀₀ x₀₁ x₁₀ x₁₁ =
    ∫ z in (z_c - h / 2)..(z_c + h / 2), ∫ y in (y_c - h / 2)..(y_c + h / 2),
      θ (fun k ↦ dgCellInterp z_c h
        ![dgCellInterp y_c h ![x₀₀ k, x₁₀ k] y, dgCellInterp y_c h ![x₀₁ k, x₁₁ k] y] z) := by rfl

private lemma dgCellInterp_comm (y_c z_c h a₀₀ a₀₁ a₁₀ a₁₁ y z : ℝ) :
    dgCellInterp z_c h ![dgCellInterp y_c h ![a₀₀, a₁₀] y, dgCellInterp y_c h ![a₀₁, a₁₁] y] z =
    dgCellInterp y_c h ![dgCellInterp z_c h ![a₀₀, a₀₁] z, dgCellInterp z_c h ![a₁₀, a₁₁] z] y := by
  simp only [dgCellInterp_apply, cons_val_zero, cons_val_one]; ring

/-- Exact 4-point (`2 × 2`) tensor Gauss–Legendre quadrature identity for the 3D face integral of
any quadratic interface functional `x ↦ x ⬝ᵥ (M *ᵥ x)` (`0 < h`). -/
theorem thetaFaceIntegral_eq_gaussLegendre4 (M : Matrix (Fin 4) (Fin 4) ℝ)
    {h : ℝ} (hh : 0 < h) (y_c z_c : ℝ) (x₀₀ x₀₁ x₁₀ x₁₁ : Fin 4 → ℝ) :
    let q : ℝ → ℝ → ℝ := fun y z ↦
      (fun k ↦ dgCellInterp z_c h
        ![dgCellInterp y_c h ![x₀₀ k, x₁₀ k] y, dgCellInterp y_c h ![x₀₁ k, x₁₁ k] y] z) ⬝ᵥ
      (M *ᵥ fun k ↦ dgCellInterp z_c h
        ![dgCellInterp y_c h ![x₀₀ k, x₁₀ k] y, dgCellInterp y_c h ![x₀₁ k, x₁₁ k] y] z)
    let yM := y_c - h / (2 * Real.sqrt 3); let yP := y_c + h / (2 * Real.sqrt 3)
    let zM := z_c - h / (2 * Real.sqrt 3); let zP := z_c + h / (2 * Real.sqrt 3)
    thetaFaceIntegral (fun x ↦ x ⬝ᵥ (M *ᵥ x)) y_c z_c h x₀₀ x₀₁ x₁₀ x₁₁ =
      (h ^ 2 / 4) * (q yM zM + q yM zP + q yP zM + q yP zP) := by
  intro q yM yP zM zP; rw [thetaFaceIntegral_def]
  have hinner : ∀ z : ℝ,
      (∫ y in (y_c - h / 2)..(y_c + h / 2), q y z) = (h / 2) * (q yM z + q yP z) := fun z ↦ by
    have hgl := thetaEdgeIntegral_eq_gaussLegendre2 M hh y_c
      (fun k ↦ dgCellInterp z_c h ![x₀₀ k, x₀₁ k] z) (fun k ↦ dgCellInterp z_c h ![x₁₀ k, x₁₁ k] z)
    simpa only [thetaEdgeIntegral_def, q, dgCellInterp_comm, yM, yP] using hgl
  change (∫ z in (z_c - h / 2)..(z_c + h / 2), ∫ y in (y_c - h / 2)..(y_c + h / 2), q y z) = _
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((quadForm_dgCellInterp_cont M z_c h _ _).intervalIntegrable _ _)
    ((quadForm_dgCellInterp_cont M z_c h _ _).intervalIntegrable _ _)]
  have hglM := thetaEdgeIntegral_eq_gaussLegendre2 M hh z_c
    (fun k ↦ dgCellInterp y_c h ![x₀₀ k, x₁₀ k] yM) (fun k ↦ dgCellInterp y_c h ![x₀₁ k, x₁₁ k] yM)
  have hglP := thetaEdgeIntegral_eq_gaussLegendre2 M hh z_c
    (fun k ↦ dgCellInterp y_c h ![x₀₀ k, x₁₀ k] yP) (fun k ↦ dgCellInterp y_c h ![x₀₁ k, x₁₁ k] yP)
  rw [thetaEdgeIntegral_def] at hglM hglP
  change (h / 2) * ((∫ z in (z_c - h / 2)..(z_c + h / 2), q yM z) +
    ∫ z in (z_c - h / 2)..(z_c + h / 2), q yP z) = _
  rw [hglM, hglP]; dsimp only [q, zM, zP]; ring

/-- Non-positivity of `thetaFaceIntegral` whenever `0 ≤ h` and `θ` is everywhere non-positive. -/
theorem thetaFaceIntegral_nonpos {θ : (Fin 4 → ℝ) → ℝ} (hθ : ∀ x, θ x ≤ 0)
    {h : ℝ} (hh : 0 ≤ h) (y_c z_c : ℝ) (x₀₀ x₀₁ x₁₀ x₁₁ : Fin 4 → ℝ) :
    thetaFaceIntegral θ y_c z_c h x₀₀ x₀₁ x₁₀ x₁₁ ≤ 0 := by
  rw [thetaFaceIntegral_def]
  exact intervalIntegral_nonpos (by linarith) fun z _ ↦
    intervalIntegral_nonpos (by linarith) fun y _ ↦ hθ _

/-- Concrete intended-domain non-vacuity check for 2D and 3D periodic and Dirichlet BFD schemes at
`N = 2` and the optimal fifth-order parameter `c = -4 / 13 ∈ [-1, 1]`. -/
theorem bfd_multidim_optimal_nonvacuity :
    0 < bfdStep 2 ∧ 0 < dirichletStep 2 ∧
      (∀ i < 2, ∀ j < 2, ∀ r s : Fin 2,
        bfdBlockNode2D (bfdStep 2) i j r s ∈ Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi) ∧
        bfdBlockNode2D (dirichletStep 2) i j r s ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) ∧
      (∀ i < 2, ∀ j < 2, ∀ k < 2, ∀ r s t : Fin 2,
        bfdBlockNode3D (bfdStep 2) i j k r s t ∈
          Ioo 0 (2 * Real.pi) ×ˢ (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) ∧
        bfdBlockNode3D (dirichletStep 2) i j k r s t ∈
          Ioo 0 Real.pi ×ˢ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi)) ∧
      (bfdPeriodicMass2D 2 (bfdStep 2)).PosDef ∧ (bfdDirichletMass2D 2 (dirichletStep 2)).PosDef ∧
      (bfdPeriodicMass3D 2 (bfdStep 2)).PosDef ∧ (bfdDirichletMass3D 2 (dirichletStep 2)).PosDef ∧
      IsMatrixSemibounded (bfdPeriodicMass2D 2 (bfdStep 2))
        (bfdPeriodicMatrix2D 2 (bfdStep 2) (-4 / 13)) 0 ∧
      IsMatrixSemibounded (bfdDirichletMass2D 2 (dirichletStep 2))
        (bfdDirichletMatrix2D 2 (dirichletStep 2) (-4 / 13)) 0 ∧
      IsMatrixSemibounded (bfdPeriodicMass3D 2 (bfdStep 2))
        (bfdPeriodicMatrix3D 2 (bfdStep 2) (-4 / 13)) 0 ∧
      IsMatrixSemibounded (bfdDirichletMass3D 2 (dirichletStep 2))
        (bfdDirichletMatrix3D 2 (dirichletStep 2) (-4 / 13)) 0 ∧
      (∀ u : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ, u ≠ 0 → u ⬝ᵥ
        (bfdDirichletMass2D 2 (dirichletStep 2) *ᵥ
          (bfdDirichletMatrix2D 2 (dirichletStep 2) (-4 / 13) *ᵥ u)) < 0) ∧
      (∀ u : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × (Fin 2 × Fin 2) → ℝ, u ≠ 0 → u ⬝ᵥ
        (bfdDirichletMass3D 2 (dirichletStep 2) *ᵥ
          (bfdDirichletMatrix3D 2 (dirichletStep 2) (-4 / 13) *ᵥ u)) < 0) := by
  have hp : 0 < bfdStep 2 := bfdStep_pos (by decide)
  have hd : 0 < dirichletStep 2 := dirichletStep_pos (by decide)
  have hc : (-1 : ℝ) ≤ -4 / 13 ∧ (-4 / 13 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hp, hd,
    fun _ hi _ hj r s ↦ ⟨bfdBlockNode2D_mem_Ioo hi hj r s,
      bfdBlockNode2D_dirichlet_mem_Ioo hi hj r s⟩,
    fun _ hi _ hj _ hk r s t ↦ ⟨bfdBlockNode3D_mem_Ioo hi hj hk r s t,
      bfdBlockNode3D_dirichlet_mem_Ioo hi hj hk r s t⟩,
    bfdPeriodicMass2D_posDef 2 hp, bfdDirichletMass2D_posDef 2 hd,
    bfdPeriodicMass3D_posDef 2 hp, bfdDirichletMass3D_posDef 2 hd,
    isMatrixSemibounded_bfdPeriodicMatrix2D 2 hp hc.1 hc.2,
    isMatrixSemibounded_bfdDirichletMatrix2D (by decide) hd hc,
    isMatrixSemibounded_bfdPeriodicMatrix3D 2 hp hc.1 hc.2,
    isMatrixSemibounded_bfdDirichletMatrix3D (by decide) hd hc,
    fun _ hu ↦ bfdDirichletMatrix2D_energy_neg (by decide) hd hc hu,
    fun _ hu ↦ bfdDirichletMatrix3D_energy_neg (by decide) hd hc hu⟩
end MultiDim3D

end Papers.arxiv_2407_03338
