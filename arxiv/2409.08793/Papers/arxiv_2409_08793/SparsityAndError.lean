module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2409_08793.FOM
public import Papers.arxiv_2409_08793.LPOD
public import Papers.arxiv_2409_08793.LOPODMatrix
public import Papers.arxiv_2409_08793.ROM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Data.ZMod.FinEquiv

/-!
# Operator Sparsity, Error Decomposition, and Projected FOM Equivalence

Formalization of Section 4.2 (operator sparsity bounds for `A = Φᵀ D Φ`) and Sections 5.1–5.4
(solution/ROM/projection error decomposition, Pythagorean orthogonality, and trajectory/spectral
equivalence with `P D P`) of Toby van Gastelen, Wouter Edeling, and Benjamin Sanderse, *Modeling
Advection-Dominated Flows with Space-Local Reduced-Order Models* (`arXiv:2409.08793`), verified
under standard Lean axioms:

1. **Matrix sparsity (`matrixNonzeroEntries`, `matrixNNZ`)**: dense `r²` G-POD bound, reindexing
   invariance, and block-neighbor `matrixNNZ_block_le`.
2. **Space-local sparsity**: 1D L-POD (`≤ 3 * q ^ 2 * I`), 1D LO-POD (`≤ 5 * q ^ 2 * I`), and
   2D L-POD (`≤ 5 * q ^ 2 * (I_x * I_y)`).
3. **Error decomposition**: `solutionError`, `romError`, `projectionError`, Euclidean
   orthogonality, and Pythagorean norm-squared identities.
4. **Projected FOM operator `P D P`**: `projectedFOMOperator`, skew-symmetry, forward and
   backward ODE trajectory equivalence with `IsROMSolution`, closed-form matrix-exponential
   projected-FOM energy conservation and trajectory/coordinate formulas, and real and complex (`ℂ`)
   operator-norm and purely-imaginary eigenvalue modulus bounds (`μ.re = 0`, `‖μ‖ ≤ C`).

## Main declarations

* `Papers.arxiv_2409_08793.matrixNonzeroEntries`, `Papers.arxiv_2409_08793.matrixNNZ`,
  `Papers.arxiv_2409_08793.IsNearestNeighborStencil`,
  `Papers.arxiv_2409_08793.lpodLiftMatrixZMod`,
  `Papers.arxiv_2409_08793.IsFivePointStencil2D`, `Papers.arxiv_2409_08793.lpod2DLiftMatrix`,
  `Papers.arxiv_2409_08793.matrixNNZ_lpod1D_romReducedOperator_le`,
  `Papers.arxiv_2409_08793.matrixNNZ_lopod1D_romReducedOperator_le`,
  `Papers.arxiv_2409_08793.matrixNNZ_lpod2D_romReducedOperator_le`.
* `Papers.arxiv_2409_08793.solutionError`, `Papers.arxiv_2409_08793.romError`,
  `Papers.arxiv_2409_08793.projectionError`, `Papers.arxiv_2409_08793.projectedFOMOperator`,
  `Papers.arxiv_2409_08793.solutionError_eq_romError_add_projectionError`,
  `Papers.arxiv_2409_08793.romError_dotProduct_projectionError_unnormalized`,
  `Papers.arxiv_2409_08793.norm_solutionError_sq_eq_romError_sq_add_projectionError_sq`,
  `Papers.arxiv_2409_08793.projectedFOMOperator_skewSymm`,
  `Papers.arxiv_2409_08793.isFOMSolution_projectedFOMOperator_of_isROMSolution`,
  `Papers.arxiv_2409_08793.isROMSolution_of_isFOMSolution_projectedFOMOperator`,
  `Papers.arxiv_2409_08793.discreteEnergy_fomExpSol_projectedFOMOperator_conserved`,
  `Papers.arxiv_2409_08793.fomExpSol_projectedFOMOperator_basis_mulVec`,
  `Papers.arxiv_2409_08793.romPodCoeff_fomExpSol_projectedFOMOperator`,
  `Papers.arxiv_2409_08793.norm_romProjector_mulVec_le`,
  `Papers.arxiv_2409_08793.norm_projectedFOMOperator_mulVec_le`,
  `Papers.arxiv_2409_08793.re_complex_eigenvalue_projectedFOMOperator_eq_zero`,
  `Papers.arxiv_2409_08793.norm_complex_eigenvalue_projectedFOMOperator_le_of_opBound`,
  `Papers.arxiv_2409_08793.norm_complex_eigenvalue_projectedFOMOperator_le_of_subspace`.

## Source correspondence

* `main.tex`, §4.2 & §5.5: reduced-operator sparsity bounds.
* `main.tex`, §§5.1–5.2 (`\eqref{eq:error}`): error decomposition
  and orthogonality.
* `main.tex`, §5.4 (line 711): projected FOM operator `P D P`,
  trajectory equivalence, and complex eigenvalue magnitude bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open Finset Matrix
open scoped BigOperators Matrix

/-! ### 1. Matrix Nonzero Support and Block Sparsity -/

section MatrixSparsity

/-- Finite set of index pairs `(i, j)` at which `M i j ≠ 0`. -/
noncomputable def matrixNonzeroEntries {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : Finset (m × n) :=
  @Finset.filter (m × n) (fun p ↦ M p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ

theorem matrixNonzeroEntries_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixNonzeroEntries M =
      @Finset.filter (m × n) (fun p ↦ M p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_matrixNonzeroEntries {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (p : m × n) : p ∈ matrixNonzeroEntries M ↔ M p.1 p.2 ≠ 0 := by
  simp [matrixNonzeroEntries_def]

/-- Number of nonzero entries (`nnz`) of a finite real matrix `M`. -/
noncomputable def matrixNNZ {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℕ :=
  (matrixNonzeroEntries M).card

theorem matrixNNZ_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixNNZ M = (matrixNonzeroEntries M).card := rfl

@[simp]
theorem matrixNNZ_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixNNZ (0 : Matrix m n ℝ) = 0 := by
  simp [matrixNNZ_def, matrixNonzeroEntries_def]

/-- Universal dense upper bound `matrixNNZ M ≤ |m| * |n|`. -/
theorem matrixNNZ_le_mul_card {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixNNZ M ≤ Fintype.card m * Fintype.card n := by
  simpa [matrixNNZ_def, Fintype.card_prod] using Finset.card_le_univ (matrixNonzeroEntries M)

/-- Dense G-POD scaling bound `matrixNNZ (romReducedOperator Φ D) ≤ r ^ 2`. -/
theorem matrixNNZ_romReducedOperator_le_sq {n r : Type*} [Fintype n] [Fintype r]
    (Φ : Matrix n r ℝ) (D : Matrix n n ℝ) :
    matrixNNZ (romReducedOperator Φ D) ≤ Fintype.card r ^ 2 := by
  simpa [sq] using matrixNNZ_le_mul_card (romReducedOperator Φ D)

/-- Reindexing rows and columns by equivalences preserves `matrixNNZ`. -/
theorem matrixNNZ_reindex {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℝ) :
    matrixNNZ (Matrix.reindex e₁ e₂ M) = matrixNNZ M := by
  rw [matrixNNZ_def, matrixNNZ_def]
  refine Finset.card_bij (fun p _ ↦ (e₁.symm p.1, e₂.symm p.2))
    (fun p hp ↦ by simpa [mem_matrixNonzeroEntries] using hp)
    (fun _ _ _ _ h ↦ Prod.ext (e₁.symm.injective (congrArg Prod.fst h))
      (e₂.symm.injective (congrArg Prod.snd h)))
    (fun p hp ↦ ⟨(e₁ p.1, e₂ p.2), by simpa [mem_matrixNonzeroEntries] using hp, by simp⟩)

/-- Block-neighbor sparsity bound: if `A (i₁, b₁) (i₂, b₂) ≠ 0 → i₂ ∈ N i₁` with
`(N i₁).card ≤ k`, then `matrixNNZ A ≤ k * q ^ 2 * Fintype.card B`. -/
theorem matrixNNZ_block_le {B : Type*} [Fintype B] {q k : ℕ}
    (A : Matrix (B × Fin q) (B × Fin q) ℝ) (N : B → Finset B) (hcard : ∀ i₁, (N i₁).card ≤ k)
    (hsupp : ∀ (i₁ i₂ : B) (b₁ b₂ : Fin q), A (i₁, b₁) (i₂, b₂) ≠ 0 → i₂ ∈ N i₁) :
    matrixNNZ A ≤ k * q ^ 2 * Fintype.card B := by
  classical
  let S : Finset ((B × Fin q) × (B × Fin q)) :=
    Finset.univ.biUnion fun i₁ : B ↦ (N i₁).biUnion fun i₂ ↦
      (Finset.univ : Finset (Fin q)).biUnion fun b₁ ↦
        (Finset.univ : Finset (Fin q)).image fun b₂ ↦ ((i₁, b₁), (i₂, b₂))
  have hsub : matrixNonzeroEntries A ⊆ S := fun ⟨⟨i₁, b₁⟩, ⟨i₂, b₂⟩⟩ hp ↦ by
    have hi₂ := hsupp i₁ i₂ b₁ b₂ ((mem_matrixNonzeroEntries A _).mp hp)
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨i₁, i₂, hi₂, b₁, b₂, rfl⟩
  have hS : S.card ≤ ∑ _i₁ : B, k * q ^ 2 := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i₁ _ ↦ ?_)
    have h1 : ((N i₁).biUnion fun i₂ ↦ (Finset.univ : Finset (Fin q)).biUnion fun b₁ ↦
        (Finset.univ : Finset (Fin q)).image fun b₂ ↦ ((i₁, b₁), (i₂, b₂))).card ≤
        ∑ _i₂ ∈ N i₁, q ^ 2 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i₂ _ ↦ ?_)
      have hq : ∀ b₁ : Fin q,
          ((Finset.univ : Finset (Fin q)).image fun b₂ ↦ ((i₁, b₁), (i₂, b₂))).card ≤ q :=
        fun _ ↦ Finset.card_image_le.trans (by simp)
      exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun b₁ _ ↦ hq b₁).trans (by simp [sq]))
    refine h1.trans ?_
    rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hcard i₁)
  exact (Finset.card_le_card hsub).trans (hS.trans (by simp [mul_comm]))

private lemma card_five_le {α : Type*} [DecidableEq α] (a b c d e : α) :
    ({a, b, c, d, e} : Finset α).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)) 1)

private lemma exists_nonzero_romReducedOperator {n r : Type*} [Fintype n]
    {Φ : Matrix n r ℝ} {D : Matrix n n ℝ} {p₁ p₂ : r} (hne : romReducedOperator Φ D p₁ p₂ ≠ 0) :
    ∃ g₁ g₂ : n, Φ g₁ p₁ ≠ 0 ∧ D g₁ g₂ ≠ 0 ∧ Φ g₂ p₂ ≠ 0 := by
  simp only [romReducedOperator_def, Matrix.mul_apply, Matrix.transpose_apply] at hne
  obtain ⟨g₂, _, hg₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨g₁, _, hg₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hg₂)
  exact ⟨g₁, g₂, left_ne_zero_of_mul hg₁, right_ne_zero_of_mul hg₁, right_ne_zero_of_mul hg₂⟩

end MatrixSparsity

/-! ### 2. Sparsity of Space-Local Reduced Operators -/

section LocalSparsity

/-- Nearest-neighbor periodic stencil predicate `|g₁ - g₂| ≤ 1` on `ZMod N`. -/
def IsNearestNeighborStencil {N : ℕ} (D : Matrix (ZMod N) (ZMod N) ℝ) : Prop :=
  ∀ g₁ g₂ : ZMod N, D g₁ g₂ ≠ 0 → g₂ = g₁ ∨ g₂ = g₁ + 1 ∨ g₂ = g₁ - 1

theorem isNearestNeighborStencil_def {N : ℕ} (D : Matrix (ZMod N) (ZMod N) ℝ) :
    IsNearestNeighborStencil D ↔
      ∀ g₁ g₂ : ZMod N, D g₁ g₂ ≠ 0 → g₂ = g₁ ∨ g₂ = g₁ + 1 ∨ g₂ = g₁ - 1 := Iff.rfl

@[simp, grind =]
theorem isNearestNeighborStencil_iff {N : ℕ} {D : Matrix (ZMod N) (ZMod N) ℝ} :
    IsNearestNeighborStencil D ↔
      ∀ g₁ g₂ : ZMod N, D g₁ g₂ ≠ 0 → g₂ = g₁ ∨ g₂ = g₁ + 1 ∨ g₂ = g₁ - 1 := Iff.rfl

/-- `centralDiffMatrix N h` has nearest-neighbor stencil for every `N : ℕ` and `h : ℝ`. -/
theorem isNearestNeighborStencil_centralDiffMatrix (N : ℕ) (h : ℝ) :
    IsNearestNeighborStencil (centralDiffMatrix N h) := fun g₁ g₂ hne ↦ by
  by_contra hnot; push Not at hnot
  exact hne (by simp [centralDiffMatrix_apply, hnot.2.1, hnot.2.2])

private lemma zmodGridEquiv_succ_subdomain {I m : ℕ} [NeZero I] [NeZero m]
    {i₁ i₂ : ZMod I} {k₁ k₂ : Fin m}
    (h : zmodGridEquiv I m (i₂, k₂) = zmodGridEquiv I m (i₁, k₁) + 1) :
    i₂ = i₁ ∨ i₂ = i₁ + 1 := by
  by_cases hI : 2 ≤ I
  · rcases Nat.lt_or_ge (k₁.val + 1) m with hk | hk
    · have heq : zmodGridEquiv I m (i₂, k₂) = zmodGridEquiv I m (i₁, ⟨k₁.val + 1, hk⟩) := by
        rw [h, zmodGridEquiv_apply, zmodGridEquiv_apply]; push_cast; ring
      exact Or.inl (congrArg Prod.fst ((zmodGridEquiv I m).injective heq))
    · have hv1 : (1 : ZMod I).val = 1 := by
        simpa using ZMod.val_natCast_of_lt (n := I) (a := 1) (by omega)
      have hwrap : (((i₁ + 1).val * m : ℕ) : ZMod (I * m)) =
          ((i₁.val * m + m : ℕ) : ZMod (I * m)) := by
        rcases Nat.lt_or_ge (i₁.val + 1) I with hi | hi
        · rw [ZMod.val_add, hv1, Nat.mod_eq_of_lt hi, Nat.add_mul, Nat.one_mul]
        · have hi_eq : i₁.val + 1 = I := le_antisymm i₁.val_lt hi
          have hrhs : i₁.val * m + m = I * m := by nlinarith
          rw [ZMod.val_add, hv1, hi_eq, Nat.mod_self, Nat.zero_mul, hrhs, Nat.cast_zero,
            ZMod.natCast_self]
      have heq : zmodGridEquiv I m (i₂, k₂) =
          zmodGridEquiv I m (i₁ + 1, ⟨0, NeZero.pos m⟩) := by
        rw [h, zmodGridEquiv_apply, zmodGridEquiv_apply, Nat.add_zero, hwrap,
          show i₁.val * m + m = i₁.val * m + k₁.val + 1 by have := k₁.isLt; omega]
        push_cast; ring
      exact Or.inr (congrArg Prod.fst ((zmodGridEquiv I m).injective heq))
  · have hI1 : I = 1 := by have := NeZero.pos I; omega
    subst hI1; exact Or.inl (Subsingleton.elim i₂ i₁)

private lemma zmodGridEquiv_stencil_subdomain {I m : ℕ} [NeZero I] [NeZero m]
    {i₁ i₂ : ZMod I} {k₁ k₂ : Fin m}
    (h : zmodGridEquiv I m (i₂, k₂) = zmodGridEquiv I m (i₁, k₁) ∨
      zmodGridEquiv I m (i₂, k₂) = zmodGridEquiv I m (i₁, k₁) + 1 ∨
      zmodGridEquiv I m (i₂, k₂) = zmodGridEquiv I m (i₁, k₁) - 1) :
    i₂ = i₁ ∨ i₂ = i₁ + 1 ∨ i₂ = i₁ - 1 := by
  rcases h with heq | hplus | hminus
  · exact Or.inl (congrArg Prod.fst ((zmodGridEquiv I m).injective heq))
  · exact (zmodGridEquiv_succ_subdomain hplus).imp id Or.inl
  · have hrev : zmodGridEquiv I m (i₁, k₁) = zmodGridEquiv I m (i₂, k₂) + 1 := by
      rw [hminus, sub_add_cancel]
    rcases zmodGridEquiv_succ_subdomain hrev with h0 | h1
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inr (by rw [h1, add_sub_cancel_right]))

/-- Periodic-grid 1D L-POD lift matrix `Matrix (ZMod (I * J)) (Fin (I * q)) ℝ`, obtained by
reindexing the rows of `lpodLiftMatrixFlat I Γhat` along `ZMod.finEquiv (I * J)`. -/
def lpodLiftMatrixZMod (I : ℕ) {J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) : Matrix (ZMod (I * J)) (Fin (I * q)) ℝ :=
  Matrix.reindex (ZMod.finEquiv (I * J)).toEquiv (Equiv.refl (Fin (I * q)))
    (lpodLiftMatrixFlat I Γhat)

theorem lpodLiftMatrixZMod_def (I : ℕ) {J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) :
    lpodLiftMatrixZMod I Γhat = Matrix.reindex (ZMod.finEquiv (I * J)).toEquiv
      (Equiv.refl (Fin (I * q))) (lpodLiftMatrixFlat I Γhat) := rfl

@[simp, grind =]
theorem lpodLiftMatrixZMod_apply (I : ℕ) {J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) (g : ZMod (I * J)) (p : Fin (I * q)) :
    lpodLiftMatrixZMod I Γhat g p = lpodLiftMatrixFlat I Γhat ((ZMod.finEquiv (I * J)).symm g) p :=
  rfl

/-- Subdomain-offset evaluation of `lpodLiftMatrixZMod` at `zmodGridEquiv I J (i₀, j₀)`. -/
theorem lpodLiftMatrixZMod_apply_eq (I : ℕ) {J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) (i₀ : ZMod I) (j₀ : Fin J) (i : Fin I) (b : Fin q) :
    lpodLiftMatrixZMod I Γhat (zmodGridEquiv I J (i₀, j₀)) (finProdFinEquiv (i, b)) =
      if i₀ = ZMod.finEquiv I i then Γhat j₀ b else 0 := by
  let u : Fin I := (ZMod.finEquiv I).symm i₀
  have hgrid : (ZMod.finEquiv (I * J)).symm (zmodGridEquiv I J (i₀, j₀)) =
      finProdFinEquiv (u, j₀) := by
    apply (ZMod.finEquiv (I * J)).injective
    rw [RingEquiv.apply_symm_apply, ZMod.finEquiv_apply, zmodGridEquiv_apply]
    have hnat : (finProdFinEquiv (u, j₀) : ℕ) = i₀.val * J + j₀.val := by
      change j₀.val + J * u.val = i₀.val * J + j₀.val; rw [ZMod.finEquiv_symm_apply_val i₀]; ring
    rw [hnat]
  rw [lpodLiftMatrixZMod_apply, hgrid, lpodLiftMatrixFlat_apply]
  have hiff : (u = i) ↔ (i₀ = ZMod.finEquiv I i) :=
    ⟨fun h ↦ by rw [← h]; exact (RingEquiv.apply_symm_apply (ZMod.finEquiv I) i₀).symm,
     fun h ↦ by dsimp only [u]; rw [h]; exact RingEquiv.symm_apply_apply (ZMod.finEquiv I) i⟩
  by_cases hui : u = i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hui h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hui) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hui),
      ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hui)]

/-- Orthonormality of `lpodLiftMatrixZMod` when `Γhatᵀ * Γhat = 1`. -/
theorem lpodLiftMatrixZMod_orthonormal (I : ℕ) {J q : ℕ} [NeZero I] [NeZero J]
    {Γhat : Matrix (Fin J) (Fin q) ℝ} (hΓ : Γhatᵀ * Γhat = 1) :
    (lpodLiftMatrixZMod I Γhat)ᵀ * lpodLiftMatrixZMod I Γhat = 1 := by
  ext p₁ p₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, lpodLiftMatrixZMod_apply]
  rw [← (ZMod.finEquiv (I * J)).toEquiv.sum_comp]
  have hc : ∀ i, (ZMod.finEquiv (I * J)).symm ((ZMod.finEquiv (I * J)).toEquiv i) = i :=
    fun i ↦ RingEquiv.symm_apply_apply (ZMod.finEquiv (I * J)) i
  simp_rw [hc]; exact congrFun (congrFun (lpodLiftMatrixFlat_orthonormal I hΓ) p₁) p₂

/-- **1D L-POD block-tridiagonal support** under `IsNearestNeighborStencil D`. -/
theorem lpod1D_romReducedOperator_support {I J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) {D : Matrix (ZMod (I * J)) (ZMod (I * J)) ℝ}
    (hD : IsNearestNeighborStencil D) (i₁ i₂ : Fin I) (b₁ b₂ : Fin q)
    (hne : romReducedOperator (lpodLiftMatrixZMod I Γhat) D
      (finProdFinEquiv (i₁, b₁)) (finProdFinEquiv (i₂, b₂)) ≠ 0) :
    ZMod.finEquiv I i₂ = ZMod.finEquiv I i₁ ∨
      ZMod.finEquiv I i₂ = ZMod.finEquiv I i₁ + 1 ∨
      ZMod.finEquiv I i₂ = ZMod.finEquiv I i₁ - 1 := by
  obtain ⟨g₁, g₂, hΦ₁, hDg, hΦ₂⟩ := exists_nonzero_romReducedOperator hne
  obtain ⟨⟨u₁, j₁⟩, rfl⟩ := (zmodGridEquiv I J).surjective g₁
  obtain ⟨⟨u₂, j₂⟩, rfl⟩ := (zmodGridEquiv I J).surjective g₂
  rw [lpodLiftMatrixZMod_apply_eq] at hΦ₁ hΦ₂
  have hu₁ : u₁ = ZMod.finEquiv I i₁ := by
    by_contra h; exact hΦ₁ (ite_eq_right_iff.mpr (fun heq ↦ absurd heq h))
  have hu₂ : u₂ = ZMod.finEquiv I i₂ := by
    by_contra h; exact hΦ₂ (ite_eq_right_iff.mpr (fun heq ↦ absurd heq h))
  subst hu₁ hu₂; exact zmodGridEquiv_stencil_subdomain (hD _ _ hDg)

/-- **1D L-POD exact NNZ bound:** `matrixNNZ A ≤ 3 * q ^ 2 * I`. -/
theorem matrixNNZ_lpod1D_romReducedOperator_le {I J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) {D : Matrix (ZMod (I * J)) (ZMod (I * J)) ℝ}
    (hD : IsNearestNeighborStencil D) :
    matrixNNZ (romReducedOperator (lpodLiftMatrixZMod I Γhat) D) ≤ 3 * q ^ 2 * I := by
  let e : ZMod I × Fin q ≃ Fin (I * q) :=
    ((ZMod.finEquiv I).symm.toEquiv.prodCongr (Equiv.refl (Fin q))).trans finProdFinEquiv
  let A' : Matrix (ZMod I × Fin q) (ZMod I × Fin q) ℝ :=
    Matrix.reindex e.symm e.symm (romReducedOperator (lpodLiftMatrixZMod I Γhat) D)
  rw [show matrixNNZ (romReducedOperator (lpodLiftMatrixZMod I Γhat) D) = matrixNNZ A' from
    (matrixNNZ_reindex e.symm e.symm _).symm]
  let N : ZMod I → Finset (ZMod I) := fun u₁ ↦ {u₁, u₁ + 1, u₁ - 1}
  have hcard : ∀ u₁ : ZMod I, (N u₁).card ≤ 3 := fun _ ↦ (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hsupp : ∀ (u₁ u₂ : ZMod I) (b₁ b₂ : Fin q), A' (u₁, b₁) (u₂, b₂) ≠ 0 → u₂ ∈ N u₁ := by
    intro u₁ u₂ b₁ b₂ hne
    have hmem := lpod1D_romReducedOperator_support Γhat hD
      ((ZMod.finEquiv I).symm u₁) ((ZMod.finEquiv I).symm u₂) b₁ b₂ (by simpa [A', e] using hne)
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hmem; simpa [N] using hmem
  simpa [ZMod.card] using matrixNNZ_block_le A' N hcard hsupp

/-- **1D L-POD two-neighbor scaling bound:** `matrixNNZ A ≤ ((2 + 1) * q) ^ 2 * I`. -/
theorem matrixNNZ_lpod1D_romReducedOperator_le_paper {I J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) {D : Matrix (ZMod (I * J)) (ZMod (I * J)) ℝ}
    (hD : IsNearestNeighborStencil D) :
    matrixNNZ (romReducedOperator (lpodLiftMatrixZMod I Γhat) D) ≤ ((2 + 1) * q) ^ 2 * I :=
  (matrixNNZ_lpod1D_romReducedOperator_le Γhat hD).trans (Nat.mul_le_mul_right I (by nlinarith))

/-- Specialization of the 1D L-POD `matrixNNZ` bound to `centralDiffMatrix (I * J) h`. -/
theorem matrixNNZ_lpod1D_centralDiff_le {I J q : ℕ} [NeZero I] [NeZero J]
    (Γhat : Matrix (Fin J) (Fin q) ℝ) (h : ℝ) :
    matrixNNZ (romReducedOperator (lpodLiftMatrixZMod I Γhat) (centralDiffMatrix (I * J) h)) ≤
      3 * q ^ 2 * I :=
  matrixNNZ_lpod1D_romReducedOperator_le Γhat (isNearestNeighborStencil_centralDiffMatrix _ h)

/-- **1D LO-POD block-pentadiagonal support** (`i₂ ∈ {i₁, i₁ + 1, i₁ - 1, i₁ + 2, i₁ - 2}`). -/
theorem lopod1D_romReducedOperator_support {I m q : ℕ} [NeZero I] [NeZero m]
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) {D : Matrix (ZMod (I * m)) (ZMod (I * m)) ℝ}
    (hD : IsNearestNeighborStencil D) (i₁ i₂ : ZMod I) (b₁ b₂ : Fin q)
    (hne : romReducedOperator (lopodLiftMatrix I m q Γhat) D (i₁, b₁) (i₂, b₂) ≠ 0) :
    i₂ = i₁ ∨ i₂ = i₁ + 1 ∨ i₂ = i₁ - 1 ∨ i₂ = i₁ + 2 ∨ i₂ = i₁ - 2 := by
  by_cases hI : 2 ≤ I
  · obtain ⟨g₁, g₂, hΓ₁, hDg, hΓ₂⟩ := exists_nonzero_romReducedOperator hne
    obtain ⟨⟨u₁, k₁⟩, rfl⟩ := (zmodGridEquiv I m).surjective g₁
    obtain ⟨⟨u₂, k₂⟩, rfl⟩ := (zmodGridEquiv I m).surjective g₂
    have hu₁ : i₁ = u₁ ∨ i₁ + 1 = u₁ := by
      by_contra hnot; push Not at hnot; apply hΓ₁
      rw [zmodGridEquiv_apply, lopodLiftMatrix_apply_eq hI,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.2), add_zero]
    have hu₂ : i₂ = u₂ ∨ i₂ + 1 = u₂ := by
      by_contra hnot; push Not at hnot; apply hΓ₂
      rw [zmodGridEquiv_apply, lopodLiftMatrix_apply_eq hI,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.2), add_zero]
    rcases hu₁ with h1a | h1b <;> rcases hu₂ with h2a | h2b <;>
      rcases zmodGridEquiv_stencil_subdomain (hD _ _ hDg) with hs0 | hs1 | hsm1
    · exact Or.inl (by linear_combination h2a + hs0 - h1a)
    · exact Or.inr (Or.inl (by linear_combination h2a + hs1 - h1a))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h2a + hsm1 - h1a)))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h2b + hs0 - h1a)))
    · exact Or.inl (by linear_combination h2b + hs1 - h1a)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination h2b + hsm1 - h1a))))
    · exact Or.inr (Or.inl (by linear_combination h2a + hs0 - h1b))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h2a + hs1 - h1b))))
    · exact Or.inl (by linear_combination h2a + hsm1 - h1b)
    · exact Or.inl (by linear_combination h2b + hs0 - h1b)
    · exact Or.inr (Or.inl (by linear_combination h2b + hs1 - h1b))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h2b + hsm1 - h1b)))
  · have hI1 : I = 1 := by have := NeZero.pos I; omega
    subst hI1; exact Or.inl (Subsingleton.elim i₂ i₁)

/-- **1D LO-POD exact NNZ bound:** `matrixNNZ A ≤ 5 * q ^ 2 * I`. -/
theorem matrixNNZ_lopod1D_romReducedOperator_le {I m q : ℕ} [NeZero I] [NeZero m]
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) {D : Matrix (ZMod (I * m)) (ZMod (I * m)) ℝ}
    (hD : IsNearestNeighborStencil D) :
    matrixNNZ (romReducedOperator (lopodLiftMatrix I m q Γhat) D) ≤ 5 * q ^ 2 * I := by
  let N : ZMod I → Finset (ZMod I) := fun i₁ ↦ {i₁, i₁ + 1, i₁ - 1, i₁ + 2, i₁ - 2}
  simpa [ZMod.card] using matrixNNZ_block_le (romReducedOperator (lopodLiftMatrix I m q Γhat) D) N
    (fun _ ↦ card_five_le _ _ _ _ _)
    (fun i₁ i₂ b₁ b₂ hne ↦ by
      simpa [N] using lopod1D_romReducedOperator_support Γhat hD i₁ i₂ b₁ b₂ hne)

/-- **1D LO-POD four-neighbor scaling bound:** `matrixNNZ A ≤ ((4 + 1) * q) ^ 2 * I`. -/
theorem matrixNNZ_lopod1D_romReducedOperator_le_paper {I m q : ℕ} [NeZero I] [NeZero m]
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) {D : Matrix (ZMod (I * m)) (ZMod (I * m)) ℝ}
    (hD : IsNearestNeighborStencil D) :
    matrixNNZ (romReducedOperator (lopodLiftMatrix I m q Γhat) D) ≤ ((4 + 1) * q) ^ 2 * I :=
  (matrixNNZ_lopod1D_romReducedOperator_le Γhat hD).trans (Nat.mul_le_mul_right I (by nlinarith))

/-- Specialization of the 1D LO-POD `matrixNNZ` bound to `centralDiffMatrix (I * m) h`. -/
theorem matrixNNZ_lopod1D_centralDiff_le {I m q : ℕ} [NeZero I] [NeZero m]
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) (h : ℝ) :
    matrixNNZ (romReducedOperator (lopodLiftMatrix I m q Γhat) (centralDiffMatrix (I * m) h)) ≤
      5 * q ^ 2 * I :=
  matrixNNZ_lopod1D_romReducedOperator_le Γhat (isNearestNeighborStencil_centralDiffMatrix _ h)

/-- 2D 5-point stencil predicate on `ZMod Nx × ZMod Ny`. -/
def IsFivePointStencil2D {Nx Ny : ℕ}
    (D : Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ) : Prop :=
  ∀ p₁ p₂ : ZMod Nx × ZMod Ny, D p₁ p₂ ≠ 0 →
    p₂ = p₁ ∨ p₂ = (p₁.1 + 1, p₁.2) ∨ p₂ = (p₁.1 - 1, p₁.2) ∨
      p₂ = (p₁.1, p₁.2 + 1) ∨ p₂ = (p₁.1, p₁.2 - 1)

/-- Definitional expansion of `IsFivePointStencil2D`. -/
theorem isFivePointStencil2D_def {Nx Ny : ℕ}
    (D : Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ) :
    IsFivePointStencil2D D ↔
      ∀ p₁ p₂ : ZMod Nx × ZMod Ny, D p₁ p₂ ≠ 0 →
        p₂ = p₁ ∨ p₂ = (p₁.1 + 1, p₁.2) ∨ p₂ = (p₁.1 - 1, p₁.2) ∨
          p₂ = (p₁.1, p₁.2 + 1) ∨ p₂ = (p₁.1, p₁.2 - 1) := Iff.rfl

@[simp, grind =]
theorem isFivePointStencil2D_iff {Nx Ny : ℕ}
    {D : Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ} :
    IsFivePointStencil2D D ↔
      ∀ p₁ p₂ : ZMod Nx × ZMod Ny, D p₁ p₂ ≠ 0 →
        p₂ = p₁ ∨ p₂ = (p₁.1 + 1, p₁.2) ∨ p₂ = (p₁.1 - 1, p₁.2) ∨
          p₂ = (p₁.1, p₁.2 + 1) ∨ p₂ = (p₁.1, p₁.2 - 1) := Iff.rfl

/-- Any directional sum `(Dx ⊗ I) + (I ⊗ Dy)` of 1D nearest-neighbor stencils satisfies
`IsFivePointStencil2D`. -/
theorem isFivePointStencil2D_directionalSum {Nx Ny : ℕ}
    {Dx : Matrix (ZMod Nx) (ZMod Nx) ℝ} {Dy : Matrix (ZMod Ny) (ZMod Ny) ℝ}
    (hDx : IsNearestNeighborStencil Dx) (hDy : IsNearestNeighborStencil Dy) :
    IsFivePointStencil2D (Matrix.of fun p₁ p₂ : ZMod Nx × ZMod Ny ↦
      (if p₂.2 = p₁.2 then Dx p₁.1 p₂.1 else 0) + (if p₂.1 = p₁.1 then Dy p₁.2 p₂.2 else 0)) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
  simp only [Matrix.of_apply] at hne
  by_cases hx0 : (if y₂ = y₁ then Dx x₁ x₂ else 0) ≠ 0
  · have hy : y₂ = y₁ := by by_contra h; exact hx0 (ite_eq_right_iff.mpr (fun heq ↦ absurd heq h))
    subst hy
    have hDx' : Dx x₁ x₂ ≠ 0 := by simpa using hx0
    rcases hDx x₁ x₂ hDx' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · push Not at hx0; rw [hx0, zero_add] at hne
    have hx : x₂ = x₁ := by by_contra h; exact hne (ite_eq_right_iff.mpr (fun heq ↦ absurd heq h))
    subst hx
    have hDy' : Dy y₁ y₂ ≠ 0 := by simpa using hne
    rcases hDy y₁ y₂ hDy' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Space-local 2D L-POD lift matrix on `ZMod (I_x * J_x) × ZMod (I_y * J_y)` with `I_x × I_y`
non-overlapping subdomains and `q` shared modes per subdomain. -/
def lpod2DLiftMatrix (I_x I_y : ℕ) {J_x J_y q : ℕ}
    [NeZero I_x] [NeZero J_x] [NeZero I_y] [NeZero J_y]
    (Γhat : Matrix (Fin J_x × Fin J_y) (Fin q) ℝ) :
    Matrix (ZMod (I_x * J_x) × ZMod (I_y * J_y)) ((ZMod I_x × ZMod I_y) × Fin q) ℝ :=
  fun g ⟨sub, b⟩ ↦
    let px := (zmodGridEquiv I_x J_x).symm g.1
    let py := (zmodGridEquiv I_y J_y).symm g.2
    if sub = (px.1, py.1) then Γhat (px.2, py.2) b else 0

/-- Definitional expansion of `lpod2DLiftMatrix`. -/
theorem lpod2DLiftMatrix_def (I_x I_y : ℕ) {J_x J_y q : ℕ}
    [NeZero I_x] [NeZero J_x] [NeZero I_y] [NeZero J_y]
    (Γhat : Matrix (Fin J_x × Fin J_y) (Fin q) ℝ) :
    lpod2DLiftMatrix I_x I_y Γhat = fun g ⟨sub, b⟩ ↦
      let px := (zmodGridEquiv I_x J_x).symm g.1
      let py := (zmodGridEquiv I_y J_y).symm g.2
      if sub = (px.1, py.1) then Γhat (px.2, py.2) b else 0 := rfl

@[simp, grind =]
theorem lpod2DLiftMatrix_apply (I_x I_y : ℕ) {J_x J_y q : ℕ}
    [NeZero I_x] [NeZero J_x] [NeZero I_y] [NeZero J_y]
    (Γhat : Matrix (Fin J_x × Fin J_y) (Fin q) ℝ)
    (g : ZMod (I_x * J_x) × ZMod (I_y * J_y)) (p : (ZMod I_x × ZMod I_y) × Fin q) :
    lpod2DLiftMatrix I_x I_y Γhat g p =
      if p.1 = (((zmodGridEquiv I_x J_x).symm g.1).1, ((zmodGridEquiv I_y J_y).symm g.2).1)
      then Γhat (((zmodGridEquiv I_x J_x).symm g.1).2, ((zmodGridEquiv I_y J_y).symm g.2).2) p.2
      else 0 := rfl

/-- Subdomain-offset evaluation of `lpod2DLiftMatrix` at `zmodGridEquiv` coordinates. -/
theorem lpod2DLiftMatrix_apply_eq (I_x I_y : ℕ) {J_x J_y q : ℕ}
    [NeZero I_x] [NeZero J_x] [NeZero I_y] [NeZero J_y]
    (Γhat : Matrix (Fin J_x × Fin J_y) (Fin q) ℝ)
    (ix₀ : ZMod I_x) (jx₀ : Fin J_x) (iy₀ : ZMod I_y) (jy₀ : Fin J_y)
    (sub : ZMod I_x × ZMod I_y) (b : Fin q) :
    lpod2DLiftMatrix I_x I_y Γhat
        (zmodGridEquiv I_x J_x (ix₀, jx₀), zmodGridEquiv I_y J_y (iy₀, jy₀)) (sub, b) =
      if sub = (ix₀, iy₀) then Γhat (jx₀, jy₀) b else 0 := by
  dsimp only [lpod2DLiftMatrix_def]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **2D L-POD 5-block face-neighbor support** under `IsFivePointStencil2D D`. -/
theorem lpod2D_romReducedOperator_support {I_x J_x I_y J_y q : ℕ}
    [NeZero I_x] [NeZero J_x] [NeZero I_y] [NeZero J_y]
    (Γhat : Matrix (Fin J_x × Fin J_y) (Fin q) ℝ)
    {D : Matrix (ZMod (I_x * J_x) × ZMod (I_y * J_y)) (ZMod (I_x * J_x) × ZMod (I_y * J_y)) ℝ}
    (hD : IsFivePointStencil2D D) (s₁ s₂ : ZMod I_x × ZMod I_y) (b₁ b₂ : Fin q)
    (hne : romReducedOperator (lpod2DLiftMatrix I_x I_y Γhat) D (s₁, b₁) (s₂, b₂) ≠ 0) :
    s₂ = s₁ ∨ s₂ = (s₁.1 + 1, s₁.2) ∨ s₂ = (s₁.1 - 1, s₁.2) ∨
      s₂ = (s₁.1, s₁.2 + 1) ∨ s₂ = (s₁.1, s₁.2 - 1) := by
  obtain ⟨⟨gx₁, gy₁⟩, ⟨gx₂, gy₂⟩, hΦ₁, hDg, hΦ₂⟩ := exists_nonzero_romReducedOperator hne
  obtain ⟨⟨ux₁, jx₁⟩, rfl⟩ := (zmodGridEquiv I_x J_x).surjective gx₁
  obtain ⟨⟨uy₁, jy₁⟩, rfl⟩ := (zmodGridEquiv I_y J_y).surjective gy₁
  obtain ⟨⟨ux₂, jx₂⟩, rfl⟩ := (zmodGridEquiv I_x J_x).surjective gx₂
  obtain ⟨⟨uy₂, jy₂⟩, rfl⟩ := (zmodGridEquiv I_y J_y).surjective gy₂
  rw [lpod2DLiftMatrix_apply_eq] at hΦ₁ hΦ₂
  have hs₁ : s₁ = (ux₁, uy₁) := by
    by_contra h; exact hΦ₁ (ite_eq_right_iff.mpr (fun heq ↦ absurd heq h))
  have hs₂ : s₂ = (ux₂, uy₂) := by
    by_contra h; exact hΦ₂ (ite_eq_right_iff.mpr (fun heq ↦ absurd heq h))
  subst hs₁ hs₂
  have hxstep (hx : zmodGridEquiv I_x J_x (ux₂, jx₂) = zmodGridEquiv I_x J_x (ux₁, jx₁) ∨
      zmodGridEquiv I_x J_x (ux₂, jx₂) = zmodGridEquiv I_x J_x (ux₁, jx₁) + 1 ∨
      zmodGridEquiv I_x J_x (ux₂, jx₂) = zmodGridEquiv I_x J_x (ux₁, jx₁) - 1)
      (hy : zmodGridEquiv I_y J_y (uy₂, jy₂) = zmodGridEquiv I_y J_y (uy₁, jy₁)) :
      (ux₂, uy₂) = (ux₁, uy₁) ∨ (ux₂, uy₂) = (ux₁ + 1, uy₁) ∨
        (ux₂, uy₂) = (ux₁ - 1, uy₁) := by
    have hy' := congrArg Prod.fst ((zmodGridEquiv I_y J_y).injective hy)
    rcases zmodGridEquiv_stencil_subdomain hx with h0 | h1 | hm1
    · exact Or.inl (Prod.ext h0 hy')
    · exact Or.inr (Or.inl (Prod.ext h1 hy'))
    · exact Or.inr (Or.inr (Prod.ext hm1 hy'))
  rcases hD _ _ hDg with heq | hxplus | hxminus | hyplus | hyminus
  · exact (hxstep (Or.inl (congrArg Prod.fst heq)) (congrArg Prod.snd heq)).imp id
      (Or.imp id Or.inl)
  · exact (hxstep (Or.inr (Or.inl (congrArg Prod.fst hxplus))) (congrArg Prod.snd hxplus)).imp id
      (Or.imp id Or.inl)
  · exact (hxstep (Or.inr (Or.inr (congrArg Prod.fst hxminus))) (congrArg Prod.snd hxminus)).imp id
      (Or.imp id Or.inl)
  · have hx := congrArg Prod.fst ((zmodGridEquiv I_x J_x).injective (congrArg Prod.fst hyplus))
    rcases zmodGridEquiv_succ_subdomain (congrArg Prod.snd hyplus) with hy0 | hy1
    · exact Or.inl (Prod.ext hx hy0)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hx hy1))))
  · have hx := congrArg Prod.fst ((zmodGridEquiv I_x J_x).injective (congrArg Prod.fst hyminus))
    rcases zmodGridEquiv_stencil_subdomain (Or.inr (Or.inr (congrArg Prod.snd hyminus))) with
      hy0 | hy1 | hym1
    · exact Or.inl (Prod.ext hx hy0)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hx hy1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext hx hym1))))

/-- **2D L-POD exact NNZ bound:** `matrixNNZ A_2D ≤ 5 * q ^ 2 * (I_x * I_y)`. -/
theorem matrixNNZ_lpod2D_romReducedOperator_le {I_x J_x I_y J_y q : ℕ}
    [NeZero I_x] [NeZero J_x] [NeZero I_y] [NeZero J_y]
    (Γhat : Matrix (Fin J_x × Fin J_y) (Fin q) ℝ)
    {D : Matrix (ZMod (I_x * J_x) × ZMod (I_y * J_y)) (ZMod (I_x * J_x) × ZMod (I_y * J_y)) ℝ}
    (hD : IsFivePointStencil2D D) :
    matrixNNZ (romReducedOperator (lpod2DLiftMatrix I_x I_y Γhat) D) ≤
      5 * q ^ 2 * (I_x * I_y) := by
  let N : ZMod I_x × ZMod I_y → Finset (ZMod I_x × ZMod I_y) := fun s ↦
    {s, (s.1 + 1, s.2), (s.1 - 1, s.2), (s.1, s.2 + 1), (s.1, s.2 - 1)}
  simpa [Fintype.card_prod, ZMod.card] using matrixNNZ_block_le
    (romReducedOperator (lpod2DLiftMatrix I_x I_y Γhat) D) N (fun _ ↦ card_five_le _ _ _ _ _)
    (fun s₁ s₂ b₁ b₂ hne ↦ by
      simpa [N] using lpod2D_romReducedOperator_support Γhat hD s₁ s₂ b₁ b₂ hne)

/-- **2D L-POD four-neighbor scaling bound:**
`matrixNNZ A_2D ≤ ((4 + 1) * q) ^ 2 * (I_x * I_y)`. -/
theorem matrixNNZ_lpod2D_romReducedOperator_le_paper {I_x J_x I_y J_y q : ℕ}
    [NeZero I_x] [NeZero J_x] [NeZero I_y] [NeZero J_y]
    (Γhat : Matrix (Fin J_x × Fin J_y) (Fin q) ℝ)
    {D : Matrix (ZMod (I_x * J_x) × ZMod (I_y * J_y)) (ZMod (I_x * J_x) × ZMod (I_y * J_y)) ℝ}
    (hD : IsFivePointStencil2D D) :
    matrixNNZ (romReducedOperator (lpod2DLiftMatrix I_x I_y Γhat) D) ≤
      ((4 + 1) * q) ^ 2 * (I_x * I_y) :=
  (matrixNNZ_lpod2D_romReducedOperator_le Γhat hD).trans
    (Nat.mul_le_mul_right (I_x * I_y) (by nlinarith))

end LocalSparsity

/-! ### 3. Solution, ROM, and Projection Error Decomposition -/

section ErrorDecomposition

private lemma norm_toLp_two_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma dotProduct_mulVec_left' {n r : Type*} [Fintype n] [Fintype r]
    (M : Matrix n r ℝ) (x : r → ℝ) (y : n → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- Normalized solution error `(Φ *ᵥ a_rom - u_fom) / ‖u_fom‖₂`. -/
noncomputable def solutionError {n r : Type*} [Fintype n] [Fintype r]
    (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) : n → ℝ :=
  (‖WithLp.toLp 2 u_fom‖)⁻¹ • (Φ *ᵥ a_rom - u_fom)

theorem solutionError_def {n r : Type*} [Fintype n] [Fintype r]
    (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) :
    solutionError Φ a_rom u_fom = (‖WithLp.toLp 2 u_fom‖)⁻¹ • (Φ *ᵥ a_rom - u_fom) := rfl

@[simp, grind =]
theorem solutionError_apply {n r : Type*} [Fintype n] [Fintype r]
    (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) (i : n) :
    solutionError Φ a_rom u_fom i = (‖WithLp.toLp 2 u_fom‖)⁻¹ * ((Φ *ᵥ a_rom) i - u_fom i) := rfl

/-- Normalized ROM time-integration error `(Φ *ᵥ a_rom - P *ᵥ u_fom) / ‖u_fom‖₂`. -/
noncomputable def romError {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) : n → ℝ :=
  (‖WithLp.toLp 2 u_fom‖)⁻¹ • (Φ *ᵥ a_rom - romProjector Φ *ᵥ u_fom)

theorem romError_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) :
    romError Φ a_rom u_fom = (‖WithLp.toLp 2 u_fom‖)⁻¹ • (Φ *ᵥ a_rom - romProjector Φ *ᵥ u_fom) :=
  rfl

@[simp, grind =]
theorem romError_apply {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) (i : n) :
    romError Φ a_rom u_fom i =
      (‖WithLp.toLp 2 u_fom‖)⁻¹ * ((Φ *ᵥ a_rom) i - (romProjector Φ *ᵥ u_fom) i) := rfl

/-- Normalized reduced-basis projection error `(P *ᵥ u_fom - u_fom) / ‖u_fom‖₂`. -/
noncomputable def projectionError {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (u_fom : n → ℝ) : n → ℝ :=
  (‖WithLp.toLp 2 u_fom‖)⁻¹ • (romProjector Φ *ᵥ u_fom - u_fom)

theorem projectionError_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (u_fom : n → ℝ) :
    projectionError Φ u_fom = (‖WithLp.toLp 2 u_fom‖)⁻¹ • (romProjector Φ *ᵥ u_fom - u_fom) := rfl

@[simp, grind =]
theorem projectionError_apply {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (u_fom : n → ℝ) (i : n) :
    projectionError Φ u_fom i =
      (‖WithLp.toLp 2 u_fom‖)⁻¹ * ((romProjector Φ *ᵥ u_fom) i - u_fom i) := rfl

/-- **Additive error decomposition:** `solutionError = romError + projectionError`. -/
theorem solutionError_eq_romError_add_projectionError {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) :
    solutionError Φ a_rom u_fom = romError Φ a_rom u_fom + projectionError Φ u_fom := by
  rw [solutionError_def, romError_def, projectionError_def, ← smul_add]; congr 1; abel

/-- At exact POD projection coordinates `a_rom = romPodCoeff Φ u_fom`, `romError` vanishes. -/
@[simp]
theorem romError_podCoeff {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (u_fom : n → ℝ) :
    romError Φ (romPodCoeff Φ u_fom) u_fom = 0 := by
  rw [romError_def, ← romProjector_mulVec_eq, sub_self, smul_zero]

/-- **Orthogonality of unnormalized ROM and projection errors** under
`Function.Injective Φ.mulVec`. -/
theorem romError_dotProduct_projectionError_unnormalized {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec)
    (a_rom : r → ℝ) (u_fom : n → ℝ) :
    (Φ *ᵥ a_rom - romProjector Φ *ᵥ u_fom) ⬝ᵥ (romProjector Φ *ᵥ u_fom - u_fom) = 0 := by
  have hcol : Φ *ᵥ a_rom - romProjector Φ *ᵥ u_fom = Φ *ᵥ (a_rom - romPodCoeff Φ u_fom) := by
    rw [romProjector_mulVec_eq, Matrix.mulVec_sub]
  rw [hcol, show romProjector Φ *ᵥ u_fom - u_fom = -(u_fom - romProjector Φ *ᵥ u_fom) by abel,
    dotProduct_neg, dotProduct_mulVec_left', basis_transpose_mulVec_sub_romProjector hΦ u_fom,
    dotProduct_zero, neg_zero]

/-- **Orthogonality of normalized ROM and projection errors** under
`Function.Injective Φ.mulVec`. -/
theorem romError_dotProduct_projectionError {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (a_rom : r → ℝ) (u_fom : n → ℝ) :
    romError Φ a_rom u_fom ⬝ᵥ projectionError Φ u_fom = 0 := by
  rw [romError_def, projectionError_def, smul_dotProduct, dotProduct_smul,
    romError_dotProduct_projectionError_unnormalized hΦ, smul_zero, smul_zero]

/-- **Pythagorean Euclidean norm-squared decomposition (unnormalized):**
`‖Φ a_rom - u_fom‖₂² = ‖Φ a_rom - P u_fom‖₂² + ‖P u_fom - u_fom‖₂²`. -/
theorem norm_sub_sq_eq_rom_add_proj_sq {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (a_rom : r → ℝ) (u_fom : n → ℝ) :
    ‖WithLp.toLp 2 (Φ *ᵥ a_rom - u_fom)‖ ^ 2 =
      ‖WithLp.toLp 2 (Φ *ᵥ a_rom - romProjector Φ *ᵥ u_fom)‖ ^ 2 +
        ‖WithLp.toLp 2 (romProjector Φ *ᵥ u_fom - u_fom)‖ ^ 2 := by
  rw [norm_toLp_two_sq, norm_toLp_two_sq, norm_toLp_two_sq]
  set x := Φ *ᵥ a_rom - romProjector Φ *ᵥ u_fom; set y := romProjector Φ *ᵥ u_fom - u_fom
  have horth : x ⬝ᵥ y = 0 := romError_dotProduct_projectionError_unnormalized hΦ a_rom u_fom
  have hyx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, horth]
  rw [show Φ *ᵥ a_rom - u_fom = x + y by dsimp [x, y]; abel,
    add_dotProduct, dotProduct_add, dotProduct_add, horth, hyx]; ring

/-- **Pythagorean Euclidean norm-squared decomposition for `solutionError`:**
under `Function.Injective Φ.mulVec`, `‖solutionError‖₂² = ‖romError‖₂² + ‖projectionError‖₂²`. -/
theorem norm_solutionError_sq_eq_romError_sq_add_projectionError_sq
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) (a_rom : r → ℝ) (u_fom : n → ℝ) :
    ‖WithLp.toLp 2 (solutionError Φ a_rom u_fom)‖ ^ 2 =
      ‖WithLp.toLp 2 (romError Φ a_rom u_fom)‖ ^ 2 +
        ‖WithLp.toLp 2 (projectionError Φ u_fom)‖ ^ 2 := by
  rw [norm_toLp_two_sq, norm_toLp_two_sq, norm_toLp_two_sq,
    solutionError_eq_romError_add_projectionError]
  set e_rom := romError Φ a_rom u_fom; set e_proj := projectionError Φ u_fom
  have horth : e_rom ⬝ᵥ e_proj = 0 := romError_dotProduct_projectionError hΦ a_rom u_fom
  have horth' : e_proj ⬝ᵥ e_rom = 0 := by rw [dotProduct_comm, horth]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, horth']; ring

/-- Relative Euclidean norm formula `‖solutionError‖₂ = ‖Φ a_rom - u_fom‖₂ / ‖u_fom‖₂`. -/
theorem norm_solutionError_eq_div {n r : Type*} [Fintype n] [Fintype r]
    (Φ : Matrix n r ℝ) (a_rom : r → ℝ) (u_fom : n → ℝ) :
    ‖WithLp.toLp 2 (solutionError Φ a_rom u_fom)‖ =
      ‖WithLp.toLp 2 (Φ *ᵥ a_rom - u_fom)‖ / ‖WithLp.toLp 2 u_fom‖ := by
  rw [solutionError_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), div_eq_inv_mul]

end ErrorDecomposition

/-! ### 4. Projected FOM Operator `P D P`, Trajectory Equivalence, and Spectral Bounds -/

section ProjectedFOM

private lemma hasDerivAt_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {u : ℝ → n → ℝ} {u' : n → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ M *ᵥ u s) (M *ᵥ u') t := by
  rw [hasDerivAt_pi] at hu ⊢
  exact fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ (hu j).const_mul (M i j)

/-- Unconditional idempotence `romProjector Φ * romProjector Φ = romProjector Φ` for any real
matrix `Φ` (reducing to `0 * 0 = 0` when `romGramMatrix Φ` is singular). -/
theorem romProjector_idem_any {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) : romProjector Φ * romProjector Φ = romProjector Φ := by
  by_cases hdet : IsUnit (romGramMatrix Φ).det
  · rw [romProjector_def]
    calc (Φ * (romGramMatrix Φ)⁻¹ * Φᵀ) * (Φ * (romGramMatrix Φ)⁻¹ * Φᵀ)
        = Φ * ((romGramMatrix Φ)⁻¹ * romGramMatrix Φ) * (romGramMatrix Φ)⁻¹ * Φᵀ := by
            simp [romGramMatrix_def, Matrix.mul_assoc]
      _ = Φ * (romGramMatrix Φ)⁻¹ * Φᵀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  · simp [romProjector_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet]

/-- Orthogonal decomposition `‖v‖₂² = ‖P v‖₂² + ‖v - P v‖₂²` for `P = romProjector Φ`. -/
theorem norm_toLp_two_sq_eq_romProjector_add_sub {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ : Matrix n r ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 =
      ‖WithLp.toLp 2 (romProjector Φ *ᵥ v)‖ ^ 2 +
        ‖WithLp.toLp 2 (v - romProjector Φ *ᵥ v)‖ ^ 2 := by
  rw [norm_toLp_two_sq, norm_toLp_two_sq, norm_toLp_two_sq]
  set P := romProjector Φ
  have horth : (P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) = 0 := by
    rw [dotProduct_sub, dotProduct_mulVec_left', dotProduct_mulVec_left',
      Matrix.mulVec_mulVec, romProjector_transpose, romProjector_idem_any, sub_self]
  have horth' : (v - P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by rw [dotProduct_comm, horth]
  conv_lhs => rw [show v = P *ᵥ v + (v - P *ᵥ v) by abel]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, horth']; ring

/-- **Euclidean contraction of `romProjector Φ`:** `‖P *ᵥ v‖₂ ≤ ‖v‖₂` for every `Φ` and `v`. -/
theorem norm_romProjector_mulVec_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (romProjector Φ *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_two_sq_eq_romProjector_add_sub Φ v]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- Projected full-order spatial operator `P * D * P ∈ ℝ^{n × n}`. -/
noncomputable def projectedFOMOperator {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (D : Matrix n n ℝ) : Matrix n n ℝ :=
  romProjector Φ * D * romProjector Φ

theorem projectedFOMOperator_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) (D : Matrix n n ℝ) :
    projectedFOMOperator Φ D = romProjector Φ * D * romProjector Φ := rfl

/-- **Skew-symmetry of `projectedFOMOperator`:** if `Dᵀ = -D`, then `(P D P)ᵀ = -(P D P)`. -/
theorem projectedFOMOperator_skewSymm {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) {D : Matrix n n ℝ} (hD : Dᵀ = -D) :
    (projectedFOMOperator Φ D)ᵀ = -(projectedFOMOperator Φ D) := by
  simp only [projectedFOMOperator_def, Matrix.transpose_mul, romProjector_transpose, hD,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Discrete energy conservation for trajectories of `projectedFOMOperator Φ D` when `Dᵀ = -D`. -/
theorem discreteEnergy_conserved_projectedFOMOperator {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ : Matrix n r ℝ) {D : Matrix n n ℝ} (hD : Dᵀ = -D) {c h : ℝ}
    {u : ℝ → n → ℝ} (hu : IsFOMSolution (projectedFOMOperator Φ D) c u) (t : ℝ) :
    discreteEnergy h (u t) = discreteEnergy h (u 0) :=
  discreteEnergy_conserved_of_skewSymm (projectedFOMOperator_skewSymm Φ hD) hu t

private lemma basis_mul_romEvolutionMatrix {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (c : ℝ) (Φ : Matrix n r ℝ) (D : Matrix n n ℝ) :
    Φ * romEvolutionMatrix c Φ D = -c • (projectedFOMOperator Φ D * Φ) := by
  by_cases hdet : IsUnit (romGramMatrix Φ).det
  · have hPΦ : romProjector Φ * Φ = Φ := by
      rw [romProjector_def]
      calc Φ * (romGramMatrix Φ)⁻¹ * Φᵀ * Φ
          = Φ * ((romGramMatrix Φ)⁻¹ * romGramMatrix Φ) := by
              simp [romGramMatrix_def, Matrix.mul_assoc]
        _ = Φ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    rw [projectedFOMOperator_def, Matrix.mul_assoc, hPΦ]
    simp [romEvolutionMatrix_def, romReducedOperator_def, romProjector_def, Matrix.mul_assoc]
  · simp [romEvolutionMatrix_def, projectedFOMOperator_def, romProjector_def,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet]

/-- **Forward ROM-to-projected-FOM trajectory equivalence:** if `a` solves the Galerkin ROM
`da/dt = -c S⁻¹ A a`, then `u(t) = Φ *ᵥ a(t)` solves `du/dt = -c (P D P) u`. -/
theorem isFOMSolution_projectedFOMOperator_of_isROMSolution
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {c : ℝ} {Φ : Matrix n r ℝ} {D : Matrix n n ℝ} {a : ℝ → r → ℝ} (ha : IsROMSolution c Φ D a) :
    IsFOMSolution (projectedFOMOperator Φ D) c (fun t ↦ Φ *ᵥ a t) := fun t ↦ by
  have hvec : Φ *ᵥ (romEvolutionMatrix c Φ D *ᵥ a t) =
      -c • (projectedFOMOperator Φ D *ᵥ (Φ *ᵥ a t)) := by
    rw [Matrix.mulVec_mulVec, basis_mul_romEvolutionMatrix, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
  simpa only [hvec] using hasDerivAt_mulVec Φ (ha t)

/-- **Backward projected-FOM-to-ROM trajectory equivalence:** if `Φ` has full column rank, `u`
solves `du/dt = -c (P D P) u`, and `u 0 = Φ *ᵥ a₀`, then `a(t) := romPodCoeff Φ (u t)` solves the
Galerkin ROM and reconstructs `u` identically (`Φ *ᵥ a(t) = u t`) for all `t : ℝ`. -/
theorem isROMSolution_of_isFOMSolution_projectedFOMOperator
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {c : ℝ} {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec) {D : Matrix n n ℝ}
    {u : ℝ → n → ℝ} {a₀ : r → ℝ}
    (hu : IsFOMSolution (projectedFOMOperator Φ D) c u) (h0 : u 0 = Φ *ᵥ a₀) :
    IsROMSolution c Φ D (fun t ↦ romPodCoeff Φ (u t)) ∧
      ∀ t : ℝ, Φ *ᵥ romPodCoeff Φ (u t) = u t := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmat : ((romGramMatrix Φ)⁻¹ * Φᵀ) * projectedFOMOperator Φ D =
        ((romGramMatrix Φ)⁻¹ * romReducedOperator Φ D) * ((romGramMatrix Φ)⁻¹ * Φᵀ) := by
      calc ((romGramMatrix Φ)⁻¹ * Φᵀ) * (romProjector Φ * D * romProjector Φ)
          = (romGramMatrix Φ)⁻¹ * (Φᵀ * romProjector Φ) * D * romProjector Φ := by
              simp [Matrix.mul_assoc]
        _ = ((romGramMatrix Φ)⁻¹ * romReducedOperator Φ D) * ((romGramMatrix Φ)⁻¹ * Φᵀ) := by
              rw [basis_transpose_mul_romProjector hΦ, romProjector_def]
              simp [romReducedOperator_def, Matrix.mul_assoc]
    have hvec : ((romGramMatrix Φ)⁻¹ * Φᵀ) *ᵥ (-c • (projectedFOMOperator Φ D *ᵥ u t)) =
        romEvolutionMatrix c Φ D *ᵥ romPodCoeff Φ (u t) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec,
        romEvolutionMatrix_def, romPodCoeff_def, Matrix.smul_mulVec]
    simpa only [romPodCoeff_def, hvec] using hasDerivAt_mulVec ((romGramMatrix Φ)⁻¹ * Φᵀ) (hu t)
  · rw [← romProjector_mulVec_eq]
    have hP_proj : romProjector Φ * projectedFOMOperator Φ D = projectedFOMOperator Φ D := by
      rw [projectedFOMOperator_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, romProjector_idem hΦ]
    let w : ℝ → n → ℝ := fun s ↦ romProjector Φ *ᵥ u s - u s
    have hw_deriv : ∀ i : n, ∀ s : ℝ, HasDerivAt (fun τ ↦ w τ i) 0 s := fun i s ↦ by
      have hP := hasDerivAt_mulVec (romProjector Φ) (hu s)
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP_proj] at hP
      exact ((hasDerivAt_pi.mp hP i).fun_sub (hasDerivAt_pi.mp (hu s) i)).congr_deriv (sub_self _)
    have hw0 : w 0 = 0 := by
      dsimp only [w]; rw [h0, Matrix.mulVec_mulVec, romProjector_mul_basis hΦ, sub_self]
    have hwt : w t = 0 := by
      ext i; simpa [hw0] using is_const_of_deriv_eq_zero
        (fun s ↦ (hw_deriv i s).differentiableAt) (fun s ↦ (hw_deriv i s).deriv) t 0
    exact sub_eq_zero.mp hwt

/-- Discrete energy conservation for the closed-form exponential trajectory
`fomExpSol (projectedFOMOperator Φ D) c u₀` when `Dᵀ = -D`. -/
theorem discreteEnergy_fomExpSol_projectedFOMOperator_conserved {n r : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) {D : Matrix n n ℝ}
    (hD : Dᵀ = -D) (c h : ℝ) (u₀ : n → ℝ) (t : ℝ) :
    discreteEnergy h (fomExpSol (projectedFOMOperator Φ D) c u₀ t) = discreteEnergy h u₀ := by
  rw [discreteEnergy_conserved_projectedFOMOperator Φ hD
    (isFOMSolution_fomExpSol (projectedFOMOperator Φ D) c u₀) t, fomExpSol_zero]

/-- Closed-form projected-FOM exponential trajectory starting on the reduced subspace `Φ *ᵥ a₀`
coincides with `Φ *ᵥ romExpSol c Φ D a₀ t`. -/
theorem fomExpSol_projectedFOMOperator_basis_mulVec {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (c : ℝ) (Φ : Matrix n r ℝ) (D : Matrix n n ℝ) (a₀ : r → ℝ)
    (t : ℝ) :
    fomExpSol (projectedFOMOperator Φ D) c (Φ *ᵥ a₀) t = Φ *ᵥ romExpSol c Φ D a₀ t := by
  have hsol :=
    isFOMSolution_projectedFOMOperator_of_isROMSolution (isROMSolution_romExpSol c Φ D a₀)
  have heq := isFOMSolution_eq_fomExpSol hsol t
  rw [romExpSol_zero] at heq
  exact heq.symm

/-- Closed-form POD coordinate recovery along the projected-FOM exponential trajectory starting at
`Φ *ᵥ a₀` when `Φ` has full column rank. -/
theorem romPodCoeff_fomExpSol_projectedFOMOperator {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (c : ℝ) {Φ : Matrix n r ℝ} (hΦ : Function.Injective Φ.mulVec)
    (D : Matrix n n ℝ) (a₀ : r → ℝ) (t : ℝ) :
    romPodCoeff Φ (fomExpSol (projectedFOMOperator Φ D) c (Φ *ᵥ a₀) t) = romExpSol c Φ D a₀ t := by
  rw [fomExpSol_projectedFOMOperator_basis_mulVec, romPodCoeff_mulVec_basis hΦ]

/-- **Euclidean operator-norm bound for `projectedFOMOperator`:** if `D` satisfies
`∀ w, ‖D *ᵥ w‖₂ ≤ C * ‖w‖₂`, then `‖(P D P) *ᵥ v‖₂ ≤ C * ‖v‖₂` for every `v : n → ℝ`. -/
theorem norm_projectedFOMOperator_mulVec_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ : Matrix n r ℝ) {D : Matrix n n ℝ} {C : ℝ}
    (hD : ∀ w : n → ℝ, ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ C * ‖WithLp.toLp 2 w‖) (v : n → ℝ) :
    ‖WithLp.toLp 2 (projectedFOMOperator Φ D *ᵥ v)‖ ≤ C * ‖WithLp.toLp 2 v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
      norm_pos_iff.mpr (fun h0 ↦ hv (WithLp.toLp_injective 2 (by simpa using h0)))
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD v)) hv_pos
    rw [projectedFOMOperator_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (norm_romProjector_mulVec_le Φ _).trans ((hD (romProjector Φ *ᵥ v)).trans
      (mul_le_mul_of_nonneg_left (norm_romProjector_mulVec_le Φ v) hC))

/-- **Subspace-localized operator-norm bound for `projectedFOMOperator`:** if `0 ≤ C` and
`‖D *ᵥ (Φ *ᵥ a)‖₂ ≤ C * ‖Φ *ᵥ a‖₂` on the reduced basis subspace, then
`‖(P D P) *ᵥ v‖₂ ≤ C * ‖v‖₂` for all `v : n → ℝ`. -/
theorem norm_projectedFOMOperator_mulVec_le_of_subspace {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ : Matrix n r ℝ) {D : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ a : r → ℝ, ‖WithLp.toLp 2 (D *ᵥ (Φ *ᵥ a))‖ ≤ C * ‖WithLp.toLp 2 (Φ *ᵥ a)‖)
    (v : n → ℝ) :
    ‖WithLp.toLp 2 (projectedFOMOperator Φ D *ᵥ v)‖ ≤ C * ‖WithLp.toLp 2 v‖ := by
  have hmul : projectedFOMOperator Φ D *ᵥ v =
      romProjector Φ *ᵥ (D *ᵥ (Φ *ᵥ romPodCoeff Φ v)) := by
    rw [← romProjector_mulVec_eq, projectedFOMOperator_def,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmul]
  calc ‖WithLp.toLp 2 (romProjector Φ *ᵥ (D *ᵥ (Φ *ᵥ romPodCoeff Φ v)))‖
      ≤ ‖WithLp.toLp 2 (D *ᵥ (Φ *ᵥ romPodCoeff Φ v))‖ := norm_romProjector_mulVec_le Φ _
    _ ≤ C * ‖WithLp.toLp 2 (Φ *ᵥ romPodCoeff Φ v)‖ := hsub (romPodCoeff Φ v)
    _ = C * ‖WithLp.toLp 2 (romProjector Φ *ᵥ v)‖ := by rw [romProjector_mulVec_eq]
    _ ≤ C * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_left (norm_romProjector_mulVec_le Φ v) hC

/-- **Eigenvalue modulus bound for `projectedFOMOperator`:** if
`‖projectedFOMOperator Φ D *ᵥ v‖₂ ≤ C * ‖v‖₂` and `projectedFOMOperator Φ D *ᵥ v = μ • v` with
`v ≠ 0`, then `|μ| ≤ C`. -/
theorem abs_eigenvalue_projectedFOMOperator_le {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ : Matrix n r ℝ} {D : Matrix n n ℝ} {C μ : ℝ} {v : n → ℝ}
    (hbnd : ‖WithLp.toLp 2 (projectedFOMOperator Φ D *ᵥ v)‖ ≤ C * ‖WithLp.toLp 2 v‖)
    (heig : projectedFOMOperator Φ D *ᵥ v = μ • v) (hv : v ≠ 0) :
    |μ| ≤ C := by
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr (fun h0 ↦ hv (WithLp.toLp_injective 2 (by simpa using h0)))
  rw [heig, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs] at hbnd
  exact le_of_mul_le_mul_right hbnd hv_pos

/-- Corollary combining `∀ w, ‖D *ᵥ w‖₂ ≤ C * ‖w‖₂` with `projectedFOMOperator Φ D *ᵥ v = μ • v`
(`v ≠ 0`) to conclude `|μ| ≤ C`. -/
theorem abs_eigenvalue_projectedFOMOperator_le_of_opBound {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ : Matrix n r ℝ) {D : Matrix n n ℝ} {C μ : ℝ}
    (hD : ∀ w : n → ℝ, ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ C * ‖WithLp.toLp 2 w‖) {v : n → ℝ}
    (heig : projectedFOMOperator Φ D *ᵥ v = μ • v) (hv : v ≠ 0) :
    |μ| ≤ C :=
  abs_eigenvalue_projectedFOMOperator_le (norm_projectedFOMOperator_mulVec_le Φ hD v) heig hv

private lemma map_ofReal_mulVec_re {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℂ) :
    (fun i ↦ ((M.map Complex.ofReal *ᵥ v) i).re) = M *ᵥ fun j ↦ (v j).re := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma map_ofReal_mulVec_im {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℂ) :
    (fun i ↦ ((M.map Complex.ofReal *ᵥ v) i).im) = M *ᵥ fun j ↦ (v j).im := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma complex_vec_normSq_pos {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    0 < (fun j ↦ (v j).re) ⬝ᵥ (fun j ↦ (v j).re) +
      (fun j ↦ (v j).im) ⬝ᵥ (fun j ↦ (v j).im) := by
  have hex : ∃ j : n, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm_pos : 0 < (v j₀).re * (v j₀).re + (v j₀).im * (v j₀).im := by
    by_cases hre : (v j₀).re = 0
    · have him : (v j₀).im ≠ 0 := fun him ↦ hj₀ (Complex.ext hre him)
      rw [hre, mul_zero, zero_add]
      exact mul_self_pos.mpr him
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hre) (mul_self_nonneg _)
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_pos'
    (fun j _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩

private lemma real_toLp_two_norm_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma norm_complex_eigenvalue_of_real_op_bound {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ x : n → ℝ, ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ C * ‖WithLp.toLp 2 x‖)
    {μ : ℂ} {v : n → ℂ} (heig : M.map Complex.ofReal *ᵥ v = μ • v) (hv : v ≠ 0) :
    ‖μ‖ ≤ C := by
  let x : n → ℝ := fun j ↦ (v j).re
  let y : n → ℝ := fun j ↦ (v j).im
  have hMx : M *ᵥ x = fun i ↦ (μ.re * x i - μ.im * y i) := by
    rw [← map_ofReal_mulVec_re, heig]
    ext i; simp [x, y, Complex.mul_re]
  have hMy : M *ᵥ y = fun i ↦ (μ.re * y i + μ.im * x i) := by
    rw [← map_ofReal_mulVec_im, heig]
    ext i; simp [x, y, Complex.mul_im]
  have hbx : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C ^ 2 * (x ⬝ᵥ x) := by
    have h1 := hbnd x
    have hsq : ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤ (C * ‖WithLp.toLp 2 x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [real_toLp_two_norm_sq, mul_pow, real_toLp_two_norm_sq] at hsq
  have hby : (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ C ^ 2 * (y ⬝ᵥ y) := by
    have h1 := hbnd y
    have hsq : ‖WithLp.toLp 2 (M *ᵥ y)‖ ^ 2 ≤ (C * ‖WithLp.toLp 2 y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [real_toLp_two_norm_sq, mul_pow, real_toLp_two_norm_sq] at hsq
  have hsum_eq :
      (M *ᵥ x) ⬝ᵥ (M *ᵥ x) + (M *ᵥ y) ⬝ᵥ (M *ᵥ y) =
        (μ.re ^ 2 + μ.im ^ 2) * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    rw [hMx, hMy]
    simp only [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hpos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := complex_vec_normSq_pos hv
  have hle_sq : μ.re ^ 2 + μ.im ^ 2 ≤ C ^ 2 := by
    have hsum_le : (μ.re ^ 2 + μ.im ^ 2) * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ C ^ 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
      linarith [hbx, hby, hsum_eq]
    exact le_of_mul_le_mul_right hsum_le hpos
  have hnorm_sq : ‖μ‖ * ‖μ‖ ≤ C * C := by
    have hns : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simpa only [sq] using (hns.trans_le hle_sq)
  exact nonneg_le_nonneg_of_sq_le_sq hC hnorm_sq

private lemma re_complex_eigenvalue_of_skewSymm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hMskew : Mᵀ = -M) {μ : ℂ} {v : n → ℂ}
    (heig : M.map Complex.ofReal *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ.re = 0 := by
  let x : n → ℝ := fun j ↦ (v j).re
  let y : n → ℝ := fun j ↦ (v j).im
  have hMx : M *ᵥ x = fun i ↦ (μ.re * x i - μ.im * y i) := by
    rw [← map_ofReal_mulVec_re, heig]
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, x, y]
  have hMy : M *ᵥ y = fun i ↦ (μ.re * y i + μ.im * x i) := by
    rw [← map_ofReal_mulVec_im, heig]
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, x, y]
  have hx0 : x ⬝ᵥ (M *ᵥ x) = 0 := skewSymm_dotProduct_mulVec_self hMskew x
  have hy0 : y ⬝ᵥ (M *ᵥ y) = 0 := skewSymm_dotProduct_mulVec_self hMskew y
  have hsum : x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y) = μ.re * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    rw [hMx, hMy]
    simp only [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hx0, hy0, zero_add] at hsum
  have hpos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := complex_vec_normSq_pos hv
  exact (mul_eq_zero.mp hsum.symm).resolve_right hpos.ne'

/-- Every complex eigenvalue `μ : ℂ` of the skew-symmetric projected FOM operator
`projectedFOMOperator Φ D` (`Dᵀ = -D`) is purely imaginary (`μ.re = 0`). -/
theorem re_complex_eigenvalue_projectedFOMOperator_eq_zero {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ : Matrix n r ℝ} {D : Matrix n n ℝ} (hD : Dᵀ = -D)
    {μ : ℂ} {v : n → ℂ}
    (heig : (projectedFOMOperator Φ D).map Complex.ofReal *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ.re = 0 :=
  re_complex_eigenvalue_of_skewSymm (projectedFOMOperator_skewSymm Φ hD) heig hv

/-- **Complex eigenvalue modulus bound from a global FOM operator bound:** if `0 ≤ C` and
`∀ w : n → ℝ, ‖D *ᵥ w‖₂ ≤ C * ‖w‖₂`, then every complex eigenvalue `μ : ℂ` of
`projectedFOMOperator Φ D` (`(P D P) *ᵥ v = μ • v`, `v ≠ 0`) satisfies `‖μ‖ ≤ C`. -/
theorem norm_complex_eigenvalue_projectedFOMOperator_le_of_opBound {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) {D : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ w : n → ℝ, ‖WithLp.toLp 2 (D *ᵥ w)‖ ≤ C * ‖WithLp.toLp 2 w‖)
    {μ : ℂ} {v : n → ℂ}
    (heig : (projectedFOMOperator Φ D).map Complex.ofReal *ᵥ v = μ • v) (hv : v ≠ 0) :
    ‖μ‖ ≤ C :=
  norm_complex_eigenvalue_of_real_op_bound hC (norm_projectedFOMOperator_mulVec_le Φ hD) heig hv

/-- **Subspace-localized complex eigenvalue modulus bound:** if `0 ≤ C` and
`∀ a : r → ℝ, ‖D *ᵥ (Φ *ᵥ a)‖₂ ≤ C * ‖Φ *ᵥ a‖₂` on the reduced basis subspace, then every complex
eigenvalue `μ : ℂ` of `projectedFOMOperator Φ D` (`(P D P) *ᵥ v = μ • v`, `v ≠ 0`) satisfies
`‖μ‖ ≤ C`. -/
theorem norm_complex_eigenvalue_projectedFOMOperator_le_of_subspace {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] (Φ : Matrix n r ℝ) {D : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hsub : ∀ a : r → ℝ, ‖WithLp.toLp 2 (D *ᵥ (Φ *ᵥ a))‖ ≤ C * ‖WithLp.toLp 2 (Φ *ᵥ a)‖)
    {μ : ℂ} {v : n → ℂ}
    (heig : (projectedFOMOperator Φ D).map Complex.ofReal *ᵥ v = μ • v) (hv : v ≠ 0) :
    ‖μ‖ ≤ C :=
  norm_complex_eigenvalue_of_real_op_bound hC
    (norm_projectedFOMOperator_mulVec_le_of_subspace Φ hC hsub) heig hv

end ProjectedFOM

end Papers.arxiv_2409_08793
