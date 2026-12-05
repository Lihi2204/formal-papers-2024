module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian

/-!
# Spatial Finite-Difference Operators and Rao–Nakra Stiffness Matrix

Formalization of the spatial discretization operators in Section 5 of Ammari, Komornik,
Sepúlveda, and Vera (`AKSO-RAO-NAKRA-2023.tex`).

## Main declarations

- `Papers.arxiv_2405_18619.fdD2`, `Papers.arxiv_2405_18619.fdD4`,
  `Papers.arxiv_2405_18619.fdD2_isSymm`, `Papers.arxiv_2405_18619.neg_fdD2_posDef`,
  `Papers.arxiv_2405_18619.fdD4_isSymm`, `Papers.arxiv_2405_18619.fdD4_posDef`,
  `Papers.arxiv_2405_18619.existsUnique_cholesky_neg_fdD2`,
  `Papers.arxiv_2405_18619.choleskyNegFdD2`.
- `Papers.arxiv_2405_18619.stressMatrix`, `Papers.arxiv_2405_18619.couplingMatrix`,
  `Papers.arxiv_2405_18619.literalCouplingMatrix`,
  `Papers.arxiv_2405_18619.literal_couplingMatrix_counterexample`,
  `Papers.arxiv_2405_18619.stiffnessMatrix`,
  `Papers.arxiv_2405_18619.stiffnessMatrix_isSymm`,
  `Papers.arxiv_2405_18619.dotProduct_mulVec_stiffnessMatrix`,
  `Papers.arxiv_2405_18619.stiffnessMatrix_posDef`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_18619

/-! ### 1. Spatial Finite-Difference Operators and Rao–Nakra Stiffness Matrix -/

section SpatialDiscretization

/-- The 1D Dirichlet second-order finite-difference operator `D²` on `Fin J → ℝ` with spacing
`δx`, given by `(D² u)_j = (u_{j-1} - 2 u_j + u_{j+1}) / δx²` with `u_0 = u_{J+1} = 0`,
equivalently `D² = -dirichletLaplacian1D J δx`. -/
noncomputable def fdD2 (J : ℕ) (δx : ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  -Matrix.dirichletLaplacian1D J δx

theorem fdD2_def (J : ℕ) (δx : ℝ) :
    fdD2 J δx = -Matrix.dirichletLaplacian1D J δx := rfl

@[simp, grind =]
theorem fdD2_apply (J : ℕ) (δx : ℝ) (i j : Fin J) :
    fdD2 J δx i j = -(1 / δx ^ 2) * Matrix.poissonTridiag J i j := by
  rw [fdD2_def, Matrix.neg_apply, Matrix.dirichletLaplacian1D_apply]; ring

/-- `fdD2 J δx` is symmetric. -/
theorem fdD2_isSymm (J : ℕ) (δx : ℝ) : (fdD2 J δx).IsSymm := by
  rw [fdD2_def]; exact (Matrix.isSymm_dirichletLaplacian1D J δx).neg

private lemma sum_fin_eq_nat (J : ℕ) (u : Fin J → ℝ) (k : ℕ) :
    (∑ j : Fin J, if j.1 = k then u j else 0) = if h : k < J then u ⟨k, h⟩ else 0 := by
  by_cases h : k < J
  · let j0 : Fin J := ⟨k, h⟩
    have hpt : ∀ j : Fin J, (if j.1 = k then u j else 0) = if j = j0 then u j0 else 0 := fun j ↦ by
      by_cases hj : j = j0
      · subst hj; simp [j0]
      · simp [hj, show j.1 ≠ k from fun heq ↦ hj (Fin.ext heq)]
    simp_rw [hpt]; simp [h, j0]
  · simp [show ∀ j : Fin J, j.1 ≠ k from fun j ↦ by omega, h]

private lemma sum_fin_add_eq_nat (J : ℕ) (u : Fin J → ℝ) (d r : ℕ) :
    (∑ j : Fin J, if r = j.1 + d then u j else 0) =
      if h : d ≤ r ∧ r - d < J then u ⟨r - d, h.2⟩ else 0 := by
  by_cases h : d ≤ r ∧ r - d < J
  · have heq : ∀ j : Fin J,
        (if r = j.1 + d then u j else 0) = if j.1 = r - d then u j else 0 := fun j ↦ by
      have : r = j.1 + d ↔ j.1 = r - d := by omega
      simp [this]
    simp_rw [heq]; rw [sum_fin_eq_nat J u (r - d), dite_eq_left h.2, dite_eq_left h]
  · simp [show ∀ j : Fin J, r ≠ j.1 + d from fun j ↦ by omega, h]

/-- Exact stencil action of `fdD2` with zero boundary extensions `u(-1) = u(J) = 0`. -/
theorem fdD2_mulVec_apply (J : ℕ) (δx : ℝ) (u : Fin J → ℝ) (i : Fin J) :
    (fdD2 J δx *ᵥ u) i =
      ((if h : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0) - 2 * u i +
        (if h : i.1 + 1 < J then u ⟨i.1 + 1, h⟩ else 0)) / δx ^ 2 := by
  have hrow : (Matrix.poissonTridiag J *ᵥ u) i =
      2 * u i - (if h : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0) -
        (if h : i.1 + 1 < J then u ⟨i.1 + 1, h⟩ else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.poissonTridiag_apply]
    have hsplit : ∀ j : Fin J,
        (if i.1 = j.1 then (2 : ℝ)
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * u j =
        (if j.1 = i.1 then 2 * u j else 0) + (if i.1 = j.1 + 1 then -u j else 0) +
          (if j.1 = i.1 + 1 then -u j else 0) := fun j ↦ by
      split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_fin_eq_nat J (fun j ↦ 2 * u j) i.1, dite_eq_left i.2,
      sum_fin_add_eq_nat J (fun j ↦ -u j) 1 i.1, sum_fin_eq_nat J (fun j ↦ -u j) (i.1 + 1)]
    have hi := i.2
    split_ifs <;> first | omega | ring
  rw [fdD2_def, Matrix.neg_mulVec, Pi.neg_apply, Matrix.dirichletLaplacian1D_def,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hrow]; ring

/-- Exact discrete summation-by-parts identity for `-fdD2`:
`uᵀ (-D²) u = (1 / δx²) (u_0² + ∑_{k=0}^{J-2} (u_{k+1} - u_k)² + u_{J-1}²)`. -/
theorem dotProduct_mulVec_neg_fdD2_succ (n : ℕ) (δx : ℝ) (u : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((-fdD2 (n + 1) δx) *ᵥ u) =
      (1 / δx ^ 2) *
        (u 0 ^ 2 + (∑ k : Fin n, (u k.succ - u k.castSucc) ^ 2) + u (Fin.last n) ^ 2) := by
  rw [fdD2_def, neg_neg, Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.dotProduct_mulVec_poissonTridiag_succ]

/-- `-fdD2 J δx` is symmetric positive definite whenever `δx ≠ 0`. -/
theorem neg_fdD2_posDef (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) : (-fdD2 J δx).PosDef := by
  rw [fdD2_def, neg_neg]; exact Matrix.posDef_dirichletLaplacian1D J hδx

/-- Existence and uniqueness of the upper-triangular positive-diagonal Cholesky factor `R`
satisfying `Rᵀ * R = -fdD2 J δx`. -/
theorem existsUnique_cholesky_neg_fdD2 (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) :
    ∃! R : Matrix (Fin J) (Fin J) ℝ,
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = -fdD2 J δx :=
  (neg_fdD2_posDef J hδx).existsUnique_isUpperTriangular_transpose_mul_self

/-- The unique upper-triangular Cholesky factor `R` of `-fdD2 J δx` with positive diagonal. -/
noncomputable def choleskyNegFdD2 (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) : Matrix (Fin J) (Fin J) ℝ :=
  (neg_fdD2_posDef J hδx).choleskyUpper

theorem choleskyNegFdD2_def (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) :
    choleskyNegFdD2 J hδx = (neg_fdD2_posDef J hδx).choleskyUpper := rfl

/-- `choleskyNegFdD2 J hδx` is upper triangular. -/
theorem choleskyNegFdD2_isUpperTriangular (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) :
    (choleskyNegFdD2 J hδx).IsUpperTriangular :=
  (neg_fdD2_posDef J hδx).isUpperTriangular_choleskyUpper

/-- Every diagonal entry of `choleskyNegFdD2 J hδx` is strictly positive. -/
theorem choleskyNegFdD2_diag_pos (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) (i : Fin J) :
    0 < choleskyNegFdD2 J hδx i i :=
  (neg_fdD2_posDef J hδx).choleskyUpper_diag_pos i

/-- Cholesky reconstruction identity `Rᵀ * R = -fdD2 J δx`. -/
@[simp, grind =]
theorem transpose_choleskyNegFdD2_mul_self (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) :
    (choleskyNegFdD2 J hδx)ᵀ * choleskyNegFdD2 J hδx = -fdD2 J δx :=
  (neg_fdD2_posDef J hδx).transpose_choleskyUpper_mul_self

/-- The `(J + 2) × J` discrete second-difference matrix `B₂` encoding clamped boundary
conditions `w_{-1} = w_0 = w_{J+1} = w_{J+2} = 0`, so `D⁴ = (1 / δx⁴) • (B₂ᵀ * B₂)`. -/
def clampedSecondDiffMatrix (J : ℕ) : Matrix (Fin (J + 2)) (Fin J) ℝ :=
  Matrix.of fun r j ↦
    (if r.1 = j.1 then (1 : ℝ) else 0) - (if r.1 = j.1 + 1 then 2 else 0) +
      (if r.1 = j.1 + 2 then 1 else 0)

theorem clampedSecondDiffMatrix_def (J : ℕ) :
    clampedSecondDiffMatrix J = Matrix.of fun r j ↦
      (if r.1 = j.1 then (1 : ℝ) else 0) - (if r.1 = j.1 + 1 then 2 else 0) +
        (if r.1 = j.1 + 2 then 1 else 0) := rfl

@[simp, grind =]
theorem clampedSecondDiffMatrix_apply (J : ℕ) (r : Fin (J + 2)) (j : Fin J) :
    clampedSecondDiffMatrix J r j =
      (if r.1 = j.1 then (1 : ℝ) else 0) - (if r.1 = j.1 + 1 then 2 else 0) +
        (if r.1 = j.1 + 2 then 1 else 0) := rfl

/-- Exact action of `clampedSecondDiffMatrix J` on `w : Fin J → ℝ`. -/
theorem clampedSecondDiffMatrix_mulVec_apply (J : ℕ) (w : Fin J → ℝ) (r : Fin (J + 2)) :
    (clampedSecondDiffMatrix J *ᵥ w) r =
      (if h : r.1 < J then w ⟨r.1, h⟩ else 0) -
        2 * (if h : 1 ≤ r.1 ∧ r.1 ≤ J then w ⟨r.1 - 1, by omega⟩ else 0) +
        (if h : 2 ≤ r.1 then w ⟨r.1 - 2, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, clampedSecondDiffMatrix_apply]
  have hsplit : ∀ j : Fin J,
      ((if r.1 = j.1 then (1 : ℝ) else 0) - (if r.1 = j.1 + 1 then 2 else 0) +
        (if r.1 = j.1 + 2 then 1 else 0)) * w j =
      (if j.1 = r.1 then w j else 0) + (if r.1 = j.1 + 1 then -(2 * w j) else 0) +
        (if r.1 = j.1 + 2 then w j else 0) := fun j ↦ by
    have hcomm : (r.1 = j.1) ↔ (j.1 = r.1) := eq_comm
    simp only [hcomm]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_fin_eq_nat J w r.1, sum_fin_add_eq_nat J (fun j ↦ -(2 * w j)) 1 r.1,
    sum_fin_add_eq_nat J w 2 r.1]
  have hr := r.2
  split_ifs <;> first | omega | ring

/-- `clampedSecondDiffMatrix J` has trivial kernel (injective `mulVec`). -/
theorem clampedSecondDiffMatrix_mulVec_injective (J : ℕ) :
    Function.Injective (clampedSecondDiffMatrix J).mulVec := by
  intro w₁ w₂ h
  have hsub : clampedSecondDiffMatrix J *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  suffices hzero : ∀ n : ℕ, ∀ hn : n < J, (w₁ - w₂) ⟨n, hn⟩ = 0 by
    ext i; exact sub_eq_zero.mp (hzero i.1 i.2)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hrow := congr_fun hsub ⟨n, by omega⟩
    rw [clampedSecondDiffMatrix_mulVec_apply, Pi.zero_apply, dite_eq_left hn] at hrow
    have ht1 : (if h : 1 ≤ n ∧ n ≤ J then (w₁ - w₂) ⟨n - 1, by omega⟩ else 0) = 0 := by
      split_ifs with h1
      · exact ih (n - 1) (by omega) (by omega)
      · rfl
    have ht2 : (if h : 2 ≤ n then (w₁ - w₂) ⟨n - 2, by omega⟩ else 0) = 0 := by
      split_ifs with h2
      · exact ih (n - 2) (by omega) (by omega)
      · rfl
    rw [ht1, ht2] at hrow; linarith

/-- The 1D clamped fourth-order finite-difference operator `D⁴` on `Fin J → ℝ` with spacing `δx`,
representing `(D⁴ w)_j = (w_{j-2} - 4 w_{j-1} + 6 w_j - 4 w_{j+1} + w_{j+2}) / δx⁴` with clamped
boundary conditions `w_{-1} = w_0 = w_{J+1} = w_{J+2} = 0`. -/
noncomputable def fdD4 (J : ℕ) (δx : ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j ↦
    (1 / δx ^ 4) *
      (if i.1 = j.1 then 6
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
        else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0)

theorem fdD4_def (J : ℕ) (δx : ℝ) :
    fdD4 J δx = Matrix.of fun i j ↦
      (1 / δx ^ 4) *
        (if i.1 = j.1 then 6
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
          else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0) := rfl

@[simp, grind =]
theorem fdD4_apply (J : ℕ) (δx : ℝ) (i j : Fin J) :
    fdD4 J δx i j =
      (1 / δx ^ 4) *
        (if i.1 = j.1 then 6
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
          else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0) := rfl

private lemma stencil_fourth_entry_eq (a b : ℕ) :
    (if a = b then (6 : ℝ) else if a + 1 = b ∨ b + 1 = a then -4
      else if a + 2 = b ∨ b + 2 = a then 1 else 0) =
    (if a = b then (1 : ℝ) else 0) - 2 * (if a = b + 1 then 1 else 0) +
      (if a = b + 2 then 1 else 0) - 2 * (if a + 1 = b then 1 else 0) +
      4 * (if a + 1 = b + 1 then 1 else 0) - 2 * (if a + 1 = b + 2 then 1 else 0) +
      (if a + 2 = b then 1 else 0) - 2 * (if a + 2 = b + 1 then 1 else 0) +
      (if a + 2 = b + 2 then 1 else 0) := by
  have h1 : (a + 1 = b + 1) ↔ (a = b) := by omega
  have h2 : (a + 2 = b + 2) ↔ (a = b) := by omega
  have h3 : (a + 1 = b + 2) ↔ (a = b + 1) := by omega
  have h4 : (a + 2 = b + 1) ↔ (a + 1 = b) := by omega
  simp only [h1, h2, h3, h4]
  split_ifs <;> first | omega | norm_num

/-- Exact Gram factorization `fdD4 J δx = (1 / δx⁴) • (B₂ᵀ * B₂)` via
`clampedSecondDiffMatrix`. -/
theorem fdD4_eq_smul_transpose_mul_clampedSecondDiff (J : ℕ) (δx : ℝ) :
    fdD4 J δx = (1 / δx ^ 4) • ((clampedSecondDiffMatrix J)ᵀ * clampedSecondDiffMatrix J) := by
  ext i j
  simp only [fdD4_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    clampedSecondDiffMatrix_apply]
  congr 1
  have hdelta : ∀ p q : ℕ, p < J + 2 →
      (∑ r : Fin (J + 2), (if r.1 = p then (1 : ℝ) else 0) * (if r.1 = q then 1 else 0)) =
        if p = q then 1 else 0 := fun p q hp ↦ by
    have hpt : ∀ r : Fin (J + 2),
        (if r.1 = p then (1 : ℝ) else 0) * (if r.1 = q then 1 else 0) =
          if r.1 = p then (if p = q then 1 else 0) else 0 := fun r ↦ by
      by_cases hr : r.1 = p
      · rw [ite_eq_left hr, ite_eq_left hr, ← hr]; split_ifs <;> ring
      · rw [ite_eq_right hr, ite_eq_right hr, zero_mul]
    simp_rw [hpt]
    rw [sum_fin_eq_nat (J + 2) (fun _ ↦ if p = q then (1 : ℝ) else 0) p, dite_eq_left hp]
  let f : ℕ → Fin (J + 2) → ℝ := fun p r ↦ if r.1 = p then 1 else 0
  have hrew : (∑ r : Fin (J + 2),
      ((if r.1 = i.1 then (1 : ℝ) else 0) - (if r.1 = i.1 + 1 then 2 else 0) +
        (if r.1 = i.1 + 2 then 1 else 0)) *
      ((if r.1 = j.1 then (1 : ℝ) else 0) - (if r.1 = j.1 + 1 then 2 else 0) +
        (if r.1 = j.1 + 2 then 1 else 0))) =
      (∑ r : Fin (J + 2), (f i.1 r - 2 * f (i.1 + 1) r + f (i.1 + 2) r) *
        (f j.1 r - 2 * f (j.1 + 1) r + f (j.1 + 2) r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [f]; split_ifs <;> ring
  have hsum :
      (∑ r : Fin (J + 2), (f i.1 r - 2 * f (i.1 + 1) r + f (i.1 + 2) r) *
        (f j.1 r - 2 * f (j.1 + 1) r + f (j.1 + 2) r)) =
      (∑ r, f i.1 r * f j.1 r) - 2 * (∑ r, f i.1 r * f (j.1 + 1) r) +
      (∑ r, f i.1 r * f (j.1 + 2) r) - 2 * (∑ r, f (i.1 + 1) r * f j.1 r) +
      4 * (∑ r, f (i.1 + 1) r * f (j.1 + 1) r) - 2 * (∑ r, f (i.1 + 1) r * f (j.1 + 2) r) +
      (∑ r, f (i.1 + 2) r * f j.1 r) - 2 * (∑ r, f (i.1 + 2) r * f (j.1 + 1) r) +
      (∑ r, f (i.1 + 2) r * f (j.1 + 2) r) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrew, hsum]
  dsimp only [f]
  have hi := i.2
  rw [hdelta i.1 j.1 (by omega), hdelta i.1 (j.1 + 1) (by omega),
    hdelta i.1 (j.1 + 2) (by omega), hdelta (i.1 + 1) j.1 (by omega),
    hdelta (i.1 + 1) (j.1 + 1) (by omega), hdelta (i.1 + 1) (j.1 + 2) (by omega),
    hdelta (i.1 + 2) j.1 (by omega), hdelta (i.1 + 2) (j.1 + 1) (by omega),
    hdelta (i.1 + 2) (j.1 + 2) (by omega)]
  exact stencil_fourth_entry_eq i.1 j.1

/-- `fdD4 J δx` is symmetric. -/
theorem fdD4_isSymm (J : ℕ) (δx : ℝ) : (fdD4 J δx).IsSymm := by
  rw [fdD4_eq_smul_transpose_mul_clampedSecondDiff]
  have hgram : ((clampedSecondDiffMatrix J)ᵀ * clampedSecondDiffMatrix J).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hgram.smul _

/-- Exact discrete biharmonic energy `wᵀ D⁴ w = (1 / δx⁴) ∑_{r=0}^{J+1} (B₂ w)_r²`. -/
theorem dotProduct_mulVec_fdD4 (J : ℕ) (δx : ℝ) (w : Fin J → ℝ) :
    w ⬝ᵥ (fdD4 J δx *ᵥ w) =
      (1 / δx ^ 4) * ∑ r : Fin (J + 2), ((clampedSecondDiffMatrix J *ᵥ w) r) ^ 2 := by
  rw [fdD4_eq_smul_transpose_mul_clampedSecondDiff, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  congr 1; simp [dotProduct, sq]

/-- `fdD4 J δx` is symmetric positive definite whenever `δx ≠ 0`. -/
theorem fdD4_posDef (J : ℕ) {δx : ℝ} (hδx : δx ≠ 0) : (fdD4 J δx).PosDef := by
  rw [fdD4_eq_smul_transpose_mul_clampedSecondDiff]
  have hgram : ((clampedSecondDiffMatrix J)ᵀ * clampedSecondDiffMatrix J).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (clampedSecondDiffMatrix J)
        (clampedSecondDiffMatrix_mulVec_injective J)
  exact hgram.smul (by positivity : (0 : ℝ) < 1 / δx ^ 4)

/-- The `3J × 3J` block-diagonal stress stiffness matrix `diag(-ϑ D², -χ D², ζ D⁴)` on
`Fin 3 × Fin J`. -/
noncomputable def stressMatrix (J : ℕ) (δx ϑ χ ζ : ℝ) :
    Matrix (Fin 3 × Fin J) (Fin 3 × Fin J) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      match p.1 with
      | ⟨0, _⟩ => (-ϑ) * fdD2 J δx p.2 q.2
      | ⟨1, _⟩ => (-χ) * fdD2 J δx p.2 q.2
      | ⟨2, _⟩ => ζ * fdD4 J δx p.2 q.2
    else 0

theorem stressMatrix_def (J : ℕ) (δx ϑ χ ζ : ℝ) :
    stressMatrix J δx ϑ χ ζ = Matrix.of fun p q ↦
      if p.1 = q.1 then
        match p.1 with
        | ⟨0, _⟩ => (-ϑ) * fdD2 J δx p.2 q.2
        | ⟨1, _⟩ => (-χ) * fdD2 J δx p.2 q.2
        | ⟨2, _⟩ => ζ * fdD4 J δx p.2 q.2
      else 0 := rfl

@[simp, grind =]
theorem stressMatrix_apply (J : ℕ) (δx ϑ χ ζ : ℝ) (p q : Fin 3 × Fin J) :
    stressMatrix J δx ϑ χ ζ p q =
      if p.1 = q.1 then
        match p.1 with
        | ⟨0, _⟩ => (-ϑ) * fdD2 J δx p.2 q.2
        | ⟨1, _⟩ => (-χ) * fdD2 J δx p.2 q.2
        | ⟨2, _⟩ => ζ * fdD4 J δx p.2 q.2
      else 0 := rfl

/-- The `J × (3J)` shear-coupling operator `S = [-I_J, I_J, γ R]` mapping `(u, v, w)` to
`-u + v + γ R w`. -/
def shearCouplingOp {J : ℕ} (γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (Fin J) (Fin 3 × Fin J) ℝ :=
  Matrix.of fun i q ↦
    match q.1 with
    | ⟨0, _⟩ => -(1 : Matrix (Fin J) (Fin J) ℝ) i q.2
    | ⟨1, _⟩ => (1 : Matrix (Fin J) (Fin J) ℝ) i q.2
    | ⟨2, _⟩ => γ * R i q.2

theorem shearCouplingOp_def {J : ℕ} (γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    shearCouplingOp γ R = Matrix.of fun i q ↦
      match q.1 with
      | ⟨0, _⟩ => -(1 : Matrix (Fin J) (Fin J) ℝ) i q.2
      | ⟨1, _⟩ => (1 : Matrix (Fin J) (Fin J) ℝ) i q.2
      | ⟨2, _⟩ => γ * R i q.2 := rfl

@[simp, grind =]
theorem shearCouplingOp_apply {J : ℕ} (γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ)
    (i : Fin J) (q : Fin 3 × Fin J) :
    shearCouplingOp γ R i q =
      match q.1 with
      | ⟨0, _⟩ => -(1 : Matrix (Fin J) (Fin J) ℝ) i q.2
      | ⟨1, _⟩ => (1 : Matrix (Fin J) (Fin J) ℝ) i q.2
      | ⟨2, _⟩ => γ * R i q.2 := rfl

/-- Action of `shearCouplingOp γ R`: `(S U) = -u + v + γ R w`. -/
theorem shearCouplingOp_mulVec {J : ℕ} (γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ)
    (U : Fin 3 × Fin J → ℝ) :
    shearCouplingOp γ R *ᵥ U =
      -(fun j ↦ U (0, j)) + (fun j ↦ U (1, j)) + γ • (R *ᵥ fun j ↦ U (2, j)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    shearCouplingOp_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (∑ j : Fin J, -(1 : Matrix (Fin J) (Fin J) ℝ) i j * U (0, j)) = -U (0, i) := by
    simp [Matrix.one_apply]
  have h1 : (∑ j : Fin J, (1 : Matrix (Fin J) (Fin J) ℝ) i j * U (1, j)) = U (1, i) := by
    simp [Matrix.one_apply]
  have h2 : (∑ j : Fin J, γ * R i j * U (2, j)) = γ * ∑ j : Fin J, R i j * U (2, j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h0, h1, h2]

/-- The `3J × 3J` Rao–Nakra coupling stiffness matrix `K_coupling = k • (Sᵀ * S)`, whose
quadratic form equals `k ‖-u + v + γ R w‖₂²`. -/
def couplingMatrix {J : ℕ} (k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (Fin 3 × Fin J) (Fin 3 × Fin J) ℝ :=
  k • ((shearCouplingOp γ R)ᵀ * shearCouplingOp γ R)

theorem couplingMatrix_def {J : ℕ} (k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    couplingMatrix k γ R = k • ((shearCouplingOp γ R)ᵀ * shearCouplingOp γ R) := rfl

/-- The `(2, 2)` block of `couplingMatrix k γ R` equals `k γ² (-fdD2)` when `Rᵀ * R = -fdD2`. -/
theorem couplingMatrix_block_two_two {J : ℕ} {δx : ℝ} (k γ : ℝ)
    {R : Matrix (Fin J) (Fin J) ℝ} (hR : Rᵀ * R = -fdD2 J δx) (i j : Fin J) :
    couplingMatrix k γ R (2, i) (2, j) = k * (-(γ ^ 2) * fdD2 J δx i j) := by
  have hent := congr_fun (congr_fun hR i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply] at hent
  simp only [couplingMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, shearCouplingOp_apply]
  have hsum : (∑ r : Fin J, γ * R r i * (γ * R r j)) = γ ^ 2 * ∑ r : Fin J, R r i * R r j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum, hent]; ring

/-- The full `3J × 3J` Rao–Nakra stiffness matrix `K = K_stress + K_coupling`. -/
noncomputable def stiffnessMatrix {J : ℕ} (δx ϑ χ ζ k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (Fin 3 × Fin J) (Fin 3 × Fin J) ℝ :=
  stressMatrix J δx ϑ χ ζ + couplingMatrix k γ R

theorem stiffnessMatrix_def {J : ℕ} (δx ϑ χ ζ k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    stiffnessMatrix δx ϑ χ ζ k γ R = stressMatrix J δx ϑ χ ζ + couplingMatrix k γ R := rfl

/-- `stressMatrix J δx ϑ χ ζ` is symmetric. -/
theorem stressMatrix_isSymm (J : ℕ) (δx ϑ χ ζ : ℝ) : (stressMatrix J δx ϑ χ ζ).IsSymm := by
  refine Matrix.IsSymm.ext fun p q ↦ ?_
  rcases p with ⟨⟨p1, hp1⟩, p2⟩; rcases q with ⟨⟨q1, hq1⟩, q2⟩
  simp only [stressMatrix_apply]
  by_cases h : (⟨p1, hp1⟩ : Fin 3) = ⟨q1, hq1⟩
  · cases h; simp only [↓reduceIte]
    have hD2 := (fdD2_isSymm J δx).apply p2 q2
    have hD4 := (fdD4_isSymm J δx).apply p2 q2
    match p1, hp1 with
    | 0, _ => rw [hD2]
    | 1, _ => rw [hD2]
    | 2, _ => rw [hD4]
  · simp [h, Ne.symm h]

/-- `couplingMatrix k γ R` is symmetric. -/
theorem couplingMatrix_isSymm {J : ℕ} (k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    (couplingMatrix k γ R).IsSymm := by
  rw [couplingMatrix_def]
  have hgram : ((shearCouplingOp γ R)ᵀ * shearCouplingOp γ R).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hgram.smul k

/-- `stiffnessMatrix δx ϑ χ ζ k γ R` is symmetric. -/
theorem stiffnessMatrix_isSymm {J : ℕ} (δx ϑ χ ζ k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    (stiffnessMatrix δx ϑ χ ζ k γ R).IsSymm :=
  (stressMatrix_isSymm J δx ϑ χ ζ).add (couplingMatrix_isSymm k γ R)

/-- Exact quadratic form of `stressMatrix`. -/
theorem dotProduct_mulVec_stressMatrix {J : ℕ} (δx ϑ χ ζ : ℝ) (U : Fin 3 × Fin J → ℝ) :
    U ⬝ᵥ (stressMatrix J δx ϑ χ ζ *ᵥ U) =
      ϑ * ((fun j ↦ U (0, j)) ⬝ᵥ ((-fdD2 J δx) *ᵥ fun j ↦ U (0, j))) +
        χ * ((fun j ↦ U (1, j)) ⬝ᵥ ((-fdD2 J δx) *ᵥ fun j ↦ U (1, j))) +
        ζ * ((fun j ↦ U (2, j)) ⬝ᵥ (fdD4 J δx *ᵥ fun j ↦ U (2, j))) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
    stressMatrix_apply, Matrix.neg_apply]
  have hmul : ∀ (c : ℝ) (A : Matrix (Fin J) (Fin J) ℝ) (x : Fin J → ℝ),
      (∑ i : Fin J, x i * ∑ j : Fin J, c * A i j * x j) =
        c * ∑ i : Fin J, x i * ∑ j : Fin J, A i j * x j := fun c A x ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h0 : (∑ i : Fin J, U (0, i) * ((∑ j : Fin J, (-ϑ) * fdD2 J δx i j * U (0, j)) + 0 + 0)) =
      ϑ * ∑ i : Fin J, U (0, i) * ∑ j : Fin J, -fdD2 J δx i j * U (0, j) := by
    simpa only [add_zero, Matrix.neg_apply, neg_mul, mul_neg] using
      hmul ϑ (-fdD2 J δx) (fun j ↦ U (0, j))
  have h1 : (∑ i : Fin J, U (1, i) * (0 + (∑ j : Fin J, (-χ) * fdD2 J δx i j * U (1, j)) + 0)) =
      χ * ∑ i : Fin J, U (1, i) * ∑ j : Fin J, -fdD2 J δx i j * U (1, j) := by
    simpa only [zero_add, add_zero, Matrix.neg_apply, neg_mul, mul_neg] using
      hmul χ (-fdD2 J δx) (fun j ↦ U (1, j))
  have h2 : (∑ i : Fin J, U (2, i) * (0 + 0 + ∑ j : Fin J, ζ * fdD4 J δx i j * U (2, j))) =
      ζ * ∑ i : Fin J, U (2, i) * ∑ j : Fin J, fdD4 J δx i j * U (2, j) := by
    simpa only [zero_add] using hmul ζ (fdD4 J δx) (fun j ↦ U (2, j))
  simpa using congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2

/-- Exact quadratic form of `couplingMatrix` in terms of `‖WithLp.toLp 2 (-u + v + γ R w)‖²`. -/
theorem dotProduct_mulVec_couplingMatrix {J : ℕ} (k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ)
    (U : Fin 3 × Fin J → ℝ) :
    U ⬝ᵥ (couplingMatrix k γ R *ᵥ U) =
      k * ‖WithLp.toLp 2 (-(fun j ↦ U (0, j)) + (fun j ↦ U (1, j)) +
        γ • (R *ᵥ fun j ↦ U (2, j)))‖ ^ 2 := by
  rw [couplingMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    shearCouplingOp_mulVec]
  congr 1; rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- **Exact Rao–Nakra discrete potential-energy quadratic form**:
`Uᵀ K U = ϑ (uᵀ (-D²) u) + χ (vᵀ (-D²) v) + ζ (wᵀ D⁴ w) + k ‖-u + v + γ R w‖₂²`. -/
theorem dotProduct_mulVec_stiffnessMatrix {J : ℕ} (δx ϑ χ ζ k γ : ℝ)
    (R : Matrix (Fin J) (Fin J) ℝ) (U : Fin 3 × Fin J → ℝ) :
    U ⬝ᵥ (stiffnessMatrix δx ϑ χ ζ k γ R *ᵥ U) =
      ϑ * ((fun j ↦ U (0, j)) ⬝ᵥ ((-fdD2 J δx) *ᵥ fun j ↦ U (0, j))) +
        χ * ((fun j ↦ U (1, j)) ⬝ᵥ ((-fdD2 J δx) *ᵥ fun j ↦ U (1, j))) +
        ζ * ((fun j ↦ U (2, j)) ⬝ᵥ (fdD4 J δx *ᵥ fun j ↦ U (2, j))) +
        k * ‖WithLp.toLp 2 (-(fun j ↦ U (0, j)) + (fun j ↦ U (1, j)) +
          γ • (R *ᵥ fun j ↦ U (2, j)))‖ ^ 2 := by
  rw [stiffnessMatrix_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_mulVec_stressMatrix, dotProduct_mulVec_couplingMatrix]

/-- `stiffnessMatrix δx ϑ χ ζ k γ R` is symmetric positive definite whenever `δx ≠ 0`,
`ϑ, χ, ζ > 0`, and `k ≥ 0`. -/
theorem stiffnessMatrix_posDef {J : ℕ} {δx ϑ χ ζ k : ℝ} (γ : ℝ)
    (R : Matrix (Fin J) (Fin J) ℝ) (hδx : δx ≠ 0) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    (stiffnessMatrix δx ϑ χ ζ k γ R).PosDef := by
  have hsymm : (stiffnessMatrix δx ϑ χ ζ k γ R).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (stiffnessMatrix_isSymm δx ϑ χ ζ k γ R).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun U hU ↦ ?_
  simp only [star_trivial]; rw [dotProduct_mulVec_stiffnessMatrix]
  have hD2 := neg_fdD2_posDef J hδx; have hD4 := fdD4_posDef J hδx
  let u : Fin J → ℝ := fun j ↦ U (0, j)
  let v : Fin J → ℝ := fun j ↦ U (1, j)
  let w : Fin J → ℝ := fun j ↦ U (2, j)
  have hu0 : 0 ≤ ϑ * (u ⬝ᵥ ((-fdD2 J δx) *ᵥ u)) :=
    mul_nonneg hϑ.le (by simpa [star_trivial] using hD2.posSemidef.dotProduct_mulVec_nonneg u)
  have hv0 : 0 ≤ χ * (v ⬝ᵥ ((-fdD2 J δx) *ᵥ v)) :=
    mul_nonneg hχ.le (by simpa [star_trivial] using hD2.posSemidef.dotProduct_mulVec_nonneg v)
  have hw0 : 0 ≤ ζ * (w ⬝ᵥ (fdD4 J δx *ᵥ w)) :=
    mul_nonneg hζ.le (by simpa [star_trivial] using hD4.posSemidef.dotProduct_mulVec_nonneg w)
  have hc0 : 0 ≤ k * ‖WithLp.toLp 2 (-u + v + γ • (R *ᵥ w))‖ ^ 2 := by positivity
  have hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    by_contra hall; push Not at hall; apply hU
    ext ⟨⟨c, hc⟩, j⟩
    match c, hc with
    | 0, _ => exact congr_fun hall.1 j
    | 1, _ => exact congr_fun hall.2.1 j
    | 2, _ => exact congr_fun hall.2.2 j
  rcases hne with hu | hv | hw
  · have hpos := mul_pos hϑ (by simpa [star_trivial] using hD2.dotProduct_mulVec_pos hu)
    linarith
  · have hpos := mul_pos hχ (by simpa [star_trivial] using hD2.dotProduct_mulVec_pos hv)
    linarith
  · have hpos := mul_pos hζ (by simpa [star_trivial] using hD4.dotProduct_mulVec_pos hw)
    linarith

/-- The literal coupling matrix from `AKSO-RAO-NAKRA-2023.tex` (lines 727–731), with off-diagonal
blocks `(0, 2) = +k γ R`, `(1, 2) = -k γ R`, `(2, 0) = +k γ Rᵀ`, `(2, 1) = -k γ Rᵀ`, and
`(2, 2) = k γ² Rᵀ R = -k γ² D²` when `Rᵀ * R = -fdD2`. -/
def literalCouplingMatrix {J : ℕ} (k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (Fin 3 × Fin J) (Fin 3 × Fin J) ℝ :=
  let S : Matrix (Fin J) (Fin 3 × Fin J) ℝ :=
    Matrix.of fun i q ↦
      match q.1 with
      | ⟨0, _⟩ => (1 : Matrix (Fin J) (Fin J) ℝ) i q.2
      | ⟨1, _⟩ => -(1 : Matrix (Fin J) (Fin J) ℝ) i q.2
      | ⟨2, _⟩ => γ * R i q.2
  k • (Sᵀ * S)

theorem literalCouplingMatrix_def {J : ℕ} (k γ : ℝ) (R : Matrix (Fin J) (Fin J) ℝ) :
    literalCouplingMatrix k γ R =
      let S : Matrix (Fin J) (Fin 3 × Fin J) ℝ :=
        Matrix.of fun i q ↦
          match q.1 with
          | ⟨0, _⟩ => (1 : Matrix (Fin J) (Fin J) ℝ) i q.2
          | ⟨1, _⟩ => -(1 : Matrix (Fin J) (Fin J) ℝ) i q.2
          | ⟨2, _⟩ => γ * R i q.2
      k • (Sᵀ * S) := rfl

/-- **Refutation of the literal off-diagonal signs in `K_coupling` (`AKSO-RAO-NAKRA-2023.tex`,
lines 727–731)**: on the genuine 1-node system `J = 1, δx = 1, k = 1, γ = 1` with the Cholesky
factor `R = choleskyNegFdD2 1 one_ne_zero`, `literalCouplingMatrix` disagrees with `couplingMatrix`
at the `(0, 0), (2, 0)` entry and its quadratic form disagrees with the discrete shear energy
`k ‖-u + v + γ R w‖₂²` (lines 948, 982) on the explicit nonzero vector `U = (1, 0, 1)`. -/
theorem literal_couplingMatrix_counterexample :
    let R : Matrix (Fin 1) (Fin 1) ℝ := choleskyNegFdD2 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    let U : Fin 3 × Fin 1 → ℝ := fun p ↦
      match p.1 with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 1
    U ≠ 0 ∧
      literalCouplingMatrix 1 1 R (0, 0) (2, 0) ≠ couplingMatrix 1 1 R (0, 0) (2, 0) ∧
      U ⬝ᵥ (literalCouplingMatrix 1 1 R *ᵥ U) ≠
        1 * ‖WithLp.toLp 2 (-(fun j ↦ U (0, j)) + (fun j ↦ U (1, j)) +
          (1 : ℝ) • (R *ᵥ fun j ↦ U (2, j)))‖ ^ 2 := by
  intro R U
  have hRpos : 0 < R 0 0 := choleskyNegFdD2_diag_pos 1 (one_ne_zero : (1 : ℝ) ≠ 0) 0
  refine ⟨?_, ?_, ?_⟩
  · intro hU
    have h0 := congr_fun hU (0, 0)
    norm_num [U] at h0
  · simp only [literalCouplingMatrix_def, couplingMatrix_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, shearCouplingOp_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq]
    linarith
  · rw [← dotProduct_mulVec_couplingMatrix 1 1 R U]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, literalCouplingMatrix_def,
      couplingMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, shearCouplingOp_apply, Matrix.one_apply_eq, U]
    nlinarith

end SpatialDiscretization

end Papers.arxiv_2405_18619
