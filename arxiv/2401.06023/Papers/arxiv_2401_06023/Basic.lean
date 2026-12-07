/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v2 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.Maps
public import PaperLib.Optimization.Conic.SymmetricKronecker

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Properties of Copositive Matrices, `svec` Bridge, and Sections 1–2

Foundational properties of copositive matrices, the Frobenius/`svec` representation of
$\mathcal{CF}_n \subset \mathbb{R}^{n(n+1)/2}$, the $\mathcal{CF}_2$ parametrization, diagonal
scaling, and Lemma 1 from Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`,
2024-01-11):

* Algebraic and entrywise properties of `IsCopositive` (zero, sum, nonnegative scaling,
  nonnegative diagonal, off-diagonal $-\sqrt{a_{ii} a_{jj}} \le a_{ij}$, diagonal congruence).
* Cone, closedness, and convexity of `copositiveMatrices` ($\mathcal{CF}_n$),
  `unitDiagCopositiveMatrices3` ($\widehat{\mathcal{CF}}_3$), `copositiveSymmFrobenius`, and
  `copositiveSvecCone` ($\mathcal{CF}_n \subset \mathbb{R}^{n(n+1)/2}$ via `Matrix.svec`).
* Complete bijective parametrization of $\mathcal{CF}_2$ (`paramTwoMat_bijOn`).
* Diagonal scaling invariance (`isCopositive_iff_scaled_unitDiag`) and Lemma 1
  (`offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3`): $a_{ij} \ge -1$ on
  $\widehat{\mathcal{CF}}_3$.

## Main declarations

* `Papers.arxiv_2401_06023.IsCopositive.zero`, `Papers.arxiv_2401_06023.IsCopositive.add`,
  `Papers.arxiv_2401_06023.IsCopositive.smul`,
  `Papers.arxiv_2401_06023.IsCopositive.diag_nonneg`,
  `Papers.arxiv_2401_06023.IsCopositive.neg_sqrt_mul_le`,
  `Papers.arxiv_2401_06023.IsCopositive.conj_diagonal`,
  `Papers.arxiv_2401_06023.isCopositive_conj_diagonal_iff`,
  `Papers.arxiv_2401_06023.isCopositive_of_nonneg`,
  `Papers.arxiv_2401_06023.isCopositive_add_of_nonneg`.
* `Papers.arxiv_2401_06023.isClosed_copositiveMatrices`,
  `Papers.arxiv_2401_06023.convex_copositiveMatrices`,
  `Papers.arxiv_2401_06023.isClosed_unitDiagCopositiveMatrices3`,
  `Papers.arxiv_2401_06023.convex_unitDiagCopositiveMatrices3`.
* `Papers.arxiv_2401_06023.copositiveSymmFrobenius`,
  `Papers.arxiv_2401_06023.isClosed_copositiveSymmFrobenius`,
  `Papers.arxiv_2401_06023.convex_copositiveSymmFrobenius`,
  `Papers.arxiv_2401_06023.copositiveSvecCone`,
  `Papers.arxiv_2401_06023.isClosed_copositiveSvecCone`,
  `Papers.arxiv_2401_06023.convex_copositiveSvecCone`.
* `Papers.arxiv_2401_06023.paramTwoMat_mem_copositiveMatrices`,
  `Papers.arxiv_2401_06023.mem_copositiveMatrices_two_iff`,
  `Papers.arxiv_2401_06023.paramTwoMat_bijOn`.
* `Papers.arxiv_2401_06023.isCopositive_iff_scaled_unitDiag`,
  `Papers.arxiv_2401_06023.offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v2`, 2024-01-11):

* Section 1, Definition 1–2 (`paper.tex:59-75`): `copositiveSymmFrobenius`, `copositiveSvecCone`,
  `isClosed_copositiveMatrices`, `convex_copositiveMatrices`, `isClosed_copositiveSvecCone`,
  `convex_copositiveSvecCone`.
* Section 1, `CF_2` parametrization (`paper.tex:79-87`): `paramTwoMat_mem_copositiveMatrices`,
  `mem_copositiveMatrices_two_iff`, `paramTwoMat_bijOn`.
* Section 2, scaling, Definition 3, and Lemma 1 (`paper.tex:105-167`):
  `isCopositive_iff_scaled_unitDiag`, `isClosed_unitDiagCopositiveMatrices3`,
  `convex_unitDiagCopositiveMatrices3`, `offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### General properties of copositive matrices -/

section GeneralCopositive

variable {ι : Type*} [Fintype ι]

/-- The zero matrix is copositive. -/
theorem IsCopositive.zero : IsCopositive (0 : Matrix ι ι ℝ) :=
  isCopositive_iff.2 ⟨Matrix.isSymm_zero, fun _ _ ↦ by simp⟩

/-- Sum of two copositive matrices is copositive. -/
theorem IsCopositive.add {A B : Matrix ι ι ℝ} (hA : IsCopositive A) (hB : IsCopositive B) :
    IsCopositive (A + B) :=
  isCopositive_iff.2 ⟨hA.isSymm.add hB.isSymm, fun x hx ↦ by
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg hx) (hB.dotProduct_mulVec_nonneg hx)⟩

/-- Nonnegative scalar multiple of a copositive matrix is copositive. -/
theorem IsCopositive.smul {c : ℝ} (hc : 0 ≤ c) {A : Matrix ι ι ℝ} (hA : IsCopositive A) :
    IsCopositive (c • A) :=
  isCopositive_iff.2 ⟨hA.isSymm.smul c, fun x hx ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hA.dotProduct_mulVec_nonneg hx)⟩

/-- Diagonal entries of a copositive matrix are nonnegative. -/
theorem IsCopositive.diag_nonneg {A : Matrix ι ι ℝ} (hA : IsCopositive A) (i : ι) :
    0 ≤ A i i := by
  classical
  let x : ι → ℝ := fun k ↦ if k = i then 1 else 0
  have h := hA.dotProduct_mulVec_nonneg (x := x) fun k ↦ by
    dsimp only [x]; split_ifs <;> norm_num
  have heq : dotProduct x (A *ᵥ x) = A i i := by
    simp only [dotProduct, Matrix.mulVec, x, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rwa [heq] at h

private lemma dotProduct_ite_add_ite {A : Matrix ι ι ℝ} [DecidableEq ι]
    {i j : ι} (hsymm : A j i = A i j) (a b : ℝ) :
    let x : ι → ℝ := fun k ↦ (if k = i then a else 0) + (if k = j then b else 0)
    dotProduct x (A *ᵥ x) = a ^ 2 * A i i + b ^ 2 * A j j + 2 * a * b * A i j := by
  intro x
  have hmv : ∀ k : ι, (A *ᵥ x) k = a * A k i + b * A k j := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, x, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp only [dotProduct, x, hmv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsymm]
  ring

/-- Off-diagonal entry lower bound `-√(A i i * A j j) ≤ A i j` for any copositive matrix. -/
theorem IsCopositive.neg_sqrt_mul_le {A : Matrix ι ι ℝ} (hA : IsCopositive A) (i j : ι) :
    -(Real.sqrt (A i i * A j j)) ≤ A i j := by
  classical
  rcases eq_or_ne i j with rfl | _hij
  · have hii : 0 ≤ A i i := hA.diag_nonneg i
    linarith [Real.sqrt_nonneg (A i i * A i i)]
  · have hii : 0 ≤ A i i := hA.diag_nonneg i
    have hjj : 0 ≤ A j j := hA.diag_nonneg j
    let s₁ : ℝ := Real.sqrt (A j j)
    let s₂ : ℝ := Real.sqrt (A i i)
    have hsymm : A j i = A i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA.isSymm i) j
    let x : ι → ℝ := fun k ↦ (if k = i then s₁ else 0) + (if k = j then s₂ else 0)
    have hx_nn : ∀ k, 0 ≤ x k := fun k ↦
      add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    have hq := hA.dotProduct_mulVec_nonneg hx_nn
    rw [dotProduct_ite_add_ite hsymm s₁ s₂, Real.sq_sqrt hjj, Real.sq_sqrt hii] at hq
    have hprod : s₁ * s₂ = Real.sqrt (A i i * A j j) := by
      rw [mul_comm, ← Real.sqrt_mul hii]
    rcases (mul_nonneg hii hjj).eq_or_lt with h0 | hpos
    · have hcase : A i i = 0 ∨ A j j = 0 := mul_eq_zero.mp h0.symm
      rcases hcase with hi0 | hj0
      · have hprod0 : Real.sqrt (A i i * A j j) = 0 := by simp [hi0]
        rw [hprod0, neg_zero]
        by_contra hlt
        push Not at hlt
        let M : ℝ := (-A j j - 1) / (2 * A i j)
        have hM_pos : 0 < M := div_pos_of_neg_of_neg (by linarith) (by linarith)
        let y : ι → ℝ := fun k ↦ (if k = i then M else 0) + (if k = j then 1 else 0)
        have hy_nn : ∀ k, 0 ≤ y k := fun k ↦
          add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> norm_num)
        have hyq := hA.dotProduct_mulVec_nonneg hy_nn
        rw [dotProduct_ite_add_ite hsymm M 1, hi0] at hyq
        have hM_mul : M * A i j = (-A j j - 1) / 2 := by
          dsimp only [M]
          field_simp [(by linarith : A i j ≠ 0)]
        nlinarith [hM_mul]
      · have hprod0 : Real.sqrt (A i i * A j j) = 0 := by simp [hj0]
        rw [hprod0, neg_zero]
        by_contra hlt
        push Not at hlt
        let M : ℝ := (-A i i - 1) / (2 * A i j)
        have hM_pos : 0 < M := div_pos_of_neg_of_neg (by linarith) (by linarith)
        let y : ι → ℝ := fun k ↦ (if k = i then 1 else 0) + (if k = j then M else 0)
        have hy_nn : ∀ k, 0 ≤ y k := fun k ↦
          add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> linarith)
        have hyq := hA.dotProduct_mulVec_nonneg hy_nn
        rw [dotProduct_ite_add_ite hsymm 1 M, hj0] at hyq
        have hM_mul : M * A i j = (-A i i - 1) / 2 := by
          dsimp only [M]
          field_simp [(by linarith : A i j ≠ 0)]
        nlinarith [hM_mul]
    · have hrt_pos : 0 < Real.sqrt (A i i * A j j) := Real.sqrt_pos.2 hpos
      have hhq : 0 ≤ 2 * Real.sqrt (A i i * A j j) * (Real.sqrt (A i i * A j j) + A i j) := by
        have hsq : Real.sqrt (A i i * A j j) ^ 2 = A i i * A j j := Real.sq_sqrt hpos.le
        have h1 : s₁ ^ 2 * A i i + s₂ ^ 2 * A j j + 2 * s₁ * s₂ * A i j =
            2 * Real.sqrt (A i i * A j j) * (Real.sqrt (A i i * A j j) + A i j) := by
          calc s₁ ^ 2 * A i i + s₂ ^ 2 * A j j + 2 * s₁ * s₂ * A i j
              = A j j * A i i + A i i * A j j + 2 * (s₁ * s₂) * A i j := by
                rw [Real.sq_sqrt hjj, Real.sq_sqrt hii]; ring
            _ = 2 * (A i i * A j j) + 2 * Real.sqrt (A i i * A j j) * A i j := by
                rw [hprod]; ring
            _ = 2 * Real.sqrt (A i i * A j j) ^ 2 + 2 * Real.sqrt (A i i * A j j) * A i j := by
                rw [hsq]
            _ = 2 * Real.sqrt (A i i * A j j) * (Real.sqrt (A i i * A j j) + A i j) := by ring
        rw [Real.sq_sqrt hjj, Real.sq_sqrt hii] at h1
        linarith
      have hsum_nn := nonneg_of_mul_nonneg_right hhq (by positivity)
      linarith

/-- Nonnegative diagonal congruence preserves copositivity. -/
theorem IsCopositive.conj_diagonal {A : Matrix ι ι ℝ} (hA : IsCopositive A) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) [DecidableEq ι] :
    IsCopositive (Matrix.diagonal d * A * Matrix.diagonal d) := by
  refine isCopositive_iff.2 ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    have hsymm : A j i = A i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA.isSymm i) j
    simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hsymm]
    ring
  · have hmul : dotProduct x ((Matrix.diagonal d * A * Matrix.diagonal d) *ᵥ x) =
        dotProduct (fun i ↦ d i * x i) (A *ᵥ (fun i ↦ d i * x i)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    exact hA.dotProduct_mulVec_nonneg fun i ↦ mul_nonneg (hd i) (hx i)

/-- Positive diagonal congruence preserves and reflects copositivity. -/
theorem isCopositive_conj_diagonal_iff [DecidableEq ι] {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsCopositive (Matrix.diagonal d * A * Matrix.diagonal d) ↔ IsCopositive A := by
  refine ⟨fun h ↦ ?_, fun hA ↦ hA.conj_diagonal fun i ↦ (hd i).le⟩
  have heq : A = Matrix.diagonal (fun i ↦ (d i)⁻¹) *
      (Matrix.diagonal d * A * Matrix.diagonal d) * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp [(hd i).ne', (hd j).ne']
  rw [heq]
  exact h.conj_diagonal fun i ↦ inv_nonneg.2 (hd i).le

end GeneralCopositive

/-! ### Closure, convexity, symmetric nonnegative matrices, and `svec` bridge -/

/-- A symmetric matrix with all entries nonnegative is copositive. -/
theorem isCopositive_of_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) : IsCopositive A :=
  isCopositive_iff.2 ⟨hSymm, fun _ hx ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (hx j))⟩

/-- Adding a symmetric nonnegative-entry matrix to a copositive matrix preserves copositivity. -/
theorem isCopositive_add_of_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : IsCopositive A) (hBSymm : B.IsSymm) (hBnn : ∀ i j, 0 ≤ B i j) :
    IsCopositive (A + B) :=
  hA.add (isCopositive_of_nonneg hBSymm hBnn)

/-- The copositive matrix cone $\mathcal{CF}_n$ is closed. -/
theorem isClosed_copositiveMatrices (n : ℕ) : IsClosed (copositiveMatrices n) := by
  have hEq : copositiveMatrices n =
      (⋂ i : Fin n, ⋂ j : Fin n, {A : Matrix (Fin n) (Fin n) ℝ | A j i = A i j}) ∩
        ⋂ x ∈ {x : Fin n → ℝ | ∀ i, 0 ≤ x i},
          {A : Matrix (Fin n) (Fin n) ℝ | 0 ≤ dotProduct x (A *ᵥ x)} := by
    ext A
    simp only [mem_copositiveMatrices_iff, isCopositive_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Matrix.IsSymm, ← Matrix.ext_iff, Matrix.transpose_apply]
  rw [hEq]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (by fun_prop : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A j i)
      (by fun_prop)).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_)
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-- The copositive matrix cone $\mathcal{CF}_n$ is convex. -/
theorem convex_copositiveMatrices (n : ℕ) : Convex ℝ (copositiveMatrices n) := by
  intro A hA B hB a b ha hb _
  rw [mem_copositiveMatrices_iff] at hA hB ⊢
  exact (hA.smul ha).add (hB.smul hb)

/-- The copositive cone inside the Frobenius symmetric matrix space
`Matrix.SymmFrobenius (Fin n)`. -/
def copositiveSymmFrobenius (n : ℕ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {X | IsCopositive X.toMatrix}

/-- Definitional formula for `copositiveSymmFrobenius`. -/
theorem copositiveSymmFrobenius_def (n : ℕ) :
    copositiveSymmFrobenius n =
      {X : Matrix.SymmFrobenius (Fin n) | IsCopositive X.toMatrix} := by rfl

/-- Membership characterization for `copositiveSymmFrobenius`. -/
@[simp, grind =] theorem mem_copositiveSymmFrobenius_iff {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ copositiveSymmFrobenius n ↔ IsCopositive X.toMatrix := Iff.rfl

/-- The Frobenius copositive cone `copositiveSymmFrobenius n` is closed. -/
theorem isClosed_copositiveSymmFrobenius (n : ℕ) :
    IsClosed (copositiveSymmFrobenius n) := by
  have hEq : copositiveSymmFrobenius n =
      (Matrix.SymmFrobenius.toMatrix (n := Fin n)) ⁻¹' copositiveMatrices n := by
    ext X
    simp only [mem_copositiveSymmFrobenius_iff, Set.mem_preimage, mem_copositiveMatrices_iff]
  rw [hEq]
  exact (isClosed_copositiveMatrices n).preimage Matrix.SymmFrobenius.continuous_toMatrix

/-- The Frobenius copositive cone `copositiveSymmFrobenius n` is convex. -/
theorem convex_copositiveSymmFrobenius (n : ℕ) :
    Convex ℝ (copositiveSymmFrobenius n) := by
  intro X hX Y hY a b ha hb _
  rw [mem_copositiveSymmFrobenius_iff] at hX hY ⊢
  rw [map_add, map_smul, map_smul]
  exact (hX.smul ha).add (hY.smul hb)

/-- The vectorized copositive cone $\mathcal{CF}_n \subset \mathbb{R}^{n(n+1)/2}$ in
`EuclideanSpace ℝ (Matrix.UpperTriIdx n)`, where
`Fintype.card (Matrix.UpperTriIdx n) = n * (n + 1) / 2` (`Matrix.card_upperTriIdx`). -/
noncomputable def copositiveSvecCone (n : ℕ) : Set (EuclideanSpace ℝ (Matrix.UpperTriIdx n)) :=
  Matrix.SymmFrobenius.svecLinearIsometryEquiv n '' copositiveSymmFrobenius n

/-- Definitional formula for `copositiveSvecCone`. -/
theorem copositiveSvecCone_def (n : ℕ) :
    copositiveSvecCone n =
      Matrix.SymmFrobenius.svecLinearIsometryEquiv n '' copositiveSymmFrobenius n := by rfl

/-- Membership characterization for `copositiveSvecCone`. -/
@[simp, grind =] theorem mem_copositiveSvecCone_iff {n : ℕ}
    {v : EuclideanSpace ℝ (Matrix.UpperTriIdx n)} :
    v ∈ copositiveSvecCone n ↔ IsCopositive (Matrix.svecInv v.ofLp) := by
  rw [copositiveSvecCone_def]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [mem_copositiveSymmFrobenius_iff] at hX
    simpa [Matrix.svecInv_svec X.isSymm_toMatrix] using hX
  · intro hv
    refine ⟨(Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm v, ?_, ?_⟩
    · rw [mem_copositiveSymmFrobenius_iff,
        Matrix.SymmFrobenius.svecLinearIsometryEquiv_symm_apply]
      exact hv
    · simp

/-- Image characterization for `copositiveSvecCone`: `svecLinearIsometryEquiv n X` belongs to
`copositiveSvecCone n` if and only if `X` belongs to `copositiveSymmFrobenius n`. -/
theorem svecLinearIsometryEquiv_mem_copositiveSvecCone_iff {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin n)} :
    Matrix.SymmFrobenius.svecLinearIsometryEquiv n X ∈ copositiveSvecCone n ↔
      X ∈ copositiveSymmFrobenius n := by
  rw [mem_copositiveSvecCone_iff, mem_copositiveSymmFrobenius_iff,
    Matrix.SymmFrobenius.svecLinearIsometryEquiv_apply, Matrix.svecInv_svec X.isSymm_toMatrix]

/-- The vectorized copositive cone `copositiveSvecCone n` is closed. -/
theorem isClosed_copositiveSvecCone (n : ℕ) : IsClosed (copositiveSvecCone n) := by
  have hEq : copositiveSvecCone n =
      (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm ⁻¹' copositiveSymmFrobenius n := by
    ext v
    simp only [mem_copositiveSvecCone_iff, Set.mem_preimage, mem_copositiveSymmFrobenius_iff,
      Matrix.SymmFrobenius.svecLinearIsometryEquiv_symm_apply]
  rw [hEq]
  exact (isClosed_copositiveSymmFrobenius n).preimage
    (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).symm.continuous

/-- The vectorized copositive cone `copositiveSvecCone n` is convex. -/
theorem convex_copositiveSvecCone (n : ℕ) : Convex ℝ (copositiveSvecCone n) := by
  rw [copositiveSvecCone_def]
  exact (convex_copositiveSymmFrobenius n).linear_image
    (Matrix.SymmFrobenius.svecLinearIsometryEquiv n).toLinearEquiv.toLinearMap

/-- Zero lies in `copositiveSvecCone n`. -/
theorem zero_mem_copositiveSvecCone (n : ℕ) :
    (0 : EuclideanSpace ℝ (Matrix.UpperTriIdx n)) ∈ copositiveSvecCone n := by
  rw [mem_copositiveSvecCone_iff, WithLp.ofLp_zero, Matrix.svecInv_zero]
  exact IsCopositive.zero

/-- `copositiveSvecCone n` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_copositiveSvecCone {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {v : EuclideanSpace ℝ (Matrix.UpperTriIdx n)} (hv : v ∈ copositiveSvecCone n) :
    c • v ∈ copositiveSvecCone n := by
  rw [mem_copositiveSvecCone_iff] at hv ⊢
  rw [WithLp.ofLp_smul, Matrix.svecInv_smul]
  exact hv.smul hc

/-- The unit-diagonal slice $\widehat{\mathcal{CF}}_3$ is closed. -/
theorem isClosed_unitDiagCopositiveMatrices3 : IsClosed unitDiagCopositiveMatrices3 := by
  have hEq : unitDiagCopositiveMatrices3 =
      copositiveMatrices 3 ∩ ⋂ i : Fin 3, {A : Matrix (Fin 3) (Fin 3) ℝ | A i i = 1} := by
    ext A
    simp only [unitDiagCopositiveMatrices3_def, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [hEq]
  exact (isClosed_copositiveMatrices 3).inter
    (isClosed_iInter fun i ↦ isClosed_eq ((continuous_apply i).comp (continuous_apply i))
      continuous_const)

/-- The unit-diagonal slice $\widehat{\mathcal{CF}}_3$ is convex. -/
theorem convex_unitDiagCopositiveMatrices3 : Convex ℝ unitDiagCopositiveMatrices3 := by
  intro A hA B hB a b ha hb hab
  obtain ⟨hAcop, hAdiag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA
  obtain ⟨hBcop, hBdiag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hB
  refine mem_unitDiagCopositiveMatrices3_iff.2 ⟨(hAcop.smul ha).add (hBcop.smul hb), fun i ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hAdiag i, hBdiag i, mul_one]
  exact hab

/-! ### Section 1: Parametrization of $\mathcal{CF}_2$ (`paper.tex:79-87`) -/

/-- For nonnegative $t_1, t_2, \lambda$, `paramTwoMat t₁ t₂ lam` lies in $\mathcal{CF}_2$. -/
theorem paramTwoMat_mem_copositiveMatrices {t₁ t₂ lam : ℝ} (hlam : 0 ≤ lam) :
    paramTwoMat t₁ t₂ lam ∈ copositiveMatrices 2 := by
  rw [mem_copositiveMatrices_iff, isCopositive_iff]
  refine ⟨isSymm_paramTwoMat _ _ _, fun x hx ↦ ?_⟩
  rw [dotProduct_paramTwoMat_mulVec]
  have hsq : 0 ≤ (t₁ * x 0 - t₂ * x 1) ^ 2 := sq_nonneg _
  have hcr : 0 ≤ 2 * lam * x 0 * x 1 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam) (hx 0)) (hx 1)
  linarith

/-- Membership characterization of $\mathcal{CF}_2$ via `paramTwoMat`. -/
theorem mem_copositiveMatrices_two_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A ∈ copositiveMatrices 2 ↔
      ∃ t₁ ≥ 0, ∃ t₂ ≥ 0, ∃ lam ≥ 0, A = paramTwoMat t₁ t₂ lam := by
  constructor
  · intro hA
    have hAcop : IsCopositive A := mem_copositiveMatrices_iff.1 hA
    have h00 : 0 ≤ A 0 0 := hAcop.diag_nonneg 0
    have h11 : 0 ≤ A 1 1 := hAcop.diag_nonneg 1
    have hbound : -(Real.sqrt (A 0 0 * A 1 1)) ≤ A 0 1 := hAcop.neg_sqrt_mul_le 0 1
    refine ⟨Real.sqrt (A 0 0), Real.sqrt_nonneg _, Real.sqrt (A 1 1), Real.sqrt_nonneg _,
      A 0 1 + Real.sqrt (A 0 0) * Real.sqrt (A 1 1), ?_, ?_⟩
    · rw [← Real.sqrt_mul h00]
      linarith
    · have h10 : A 1 0 = A 0 1 := congrFun (congrFun hAcop.isSymm 0) 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Real.sq_sqrt h00, Real.sq_sqrt h11, h10]
  · rintro ⟨t₁, _, t₂, _, lam, hlam, rfl⟩
    exact paramTwoMat_mem_copositiveMatrices hlam

/-- The parametrization `paramTwoMat` maps $\mathbb{R}_{\ge 0}^3$ bijectively onto
$\mathcal{CF}_2$. -/
theorem paramTwoMat_bijOn :
    Set.BijOn (fun p : ℝ × ℝ × ℝ ↦ paramTwoMat p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}
      (copositiveMatrices 2) := by
  refine ⟨fun p hp ↦ paramTwoMat_mem_copositiveMatrices hp.2.2, ?_, ?_⟩
  · intro p hp q hq hpq
    have h00 : p.1 ^ 2 = q.1 ^ 2 := by
      simpa using congrFun (congrFun hpq 0) 0
    have h11 : p.2.1 ^ 2 = q.2.1 ^ 2 := by
      simpa using congrFun (congrFun hpq 1) 1
    have h01 : -p.1 * p.2.1 + p.2.2 = -q.1 * q.2.1 + q.2.2 := by
      simpa using congrFun (congrFun hpq 0) 1
    have ht1 : p.1 = q.1 := by nlinarith [hp.1, hq.1]
    have ht2 : p.2.1 = q.2.1 := by nlinarith [hp.2.1, hq.2.1]
    have hlam : p.2.2 = q.2.2 := by rw [ht1, ht2] at h01; linarith
    exact Prod.ext ht1 (Prod.ext ht2 hlam)
  · intro A hA
    obtain ⟨t₁, ht₁, t₂, ht₂, lam, hlam, rfl⟩ := mem_copositiveMatrices_two_iff.1 hA
    exact ⟨⟨t₁, t₂, lam⟩, ⟨ht₁, ht₂, hlam⟩, rfl⟩

/-! ### Section 2: Diagonal scaling and Lemma 1 (`paper.tex:105-167`) -/

private lemma diag_conj_diag_inv_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : A.IsSymm)
    (hdiag : ∀ i, 0 < A i i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
        Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) =
      unitDiagSymm3
        (A 0 1 / Real.sqrt (A 0 0 * A 1 1))
        (A 0 2 / Real.sqrt (A 0 0 * A 2 2))
        (A 1 2 / Real.sqrt (A 1 1 * A 2 2)) := by
  have h10 : A 1 0 = A 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 1
  have h20 : A 2 0 = A 0 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 2
  have h21 : A 2 1 = A 1 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 1) 2
  have hdiag_entry : ∀ i : Fin 3, (Real.sqrt (A i i))⁻¹ * A i i * (Real.sqrt (A i i))⁻¹ = 1 :=
    fun i ↦ by
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (hdiag i).le,
        inv_mul_cancel₀ (hdiag i).ne']
  have hoff_entry : ∀ i j : Fin 3,
      (Real.sqrt (A i i))⁻¹ * A i j * (Real.sqrt (A j j))⁻¹ =
        A i j / Real.sqrt (A i i * A j j) := fun i j ↦ by
    rw [div_eq_mul_inv, Real.sqrt_mul (hdiag i).le, mul_inv]
    ring
  have hoff_entry_symm : ∀ i j : Fin 3,
      (Real.sqrt (A j j))⁻¹ * A i j * (Real.sqrt (A i i))⁻¹ =
        A i j / Real.sqrt (A i i * A j j) := fun i j ↦ by
    rw [div_eq_mul_inv, Real.sqrt_mul (hdiag i).le, mul_inv]
    ring
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  match i, j with
  | 0, 0 => rw [unitDiagSymm3_diag]; exact hdiag_entry 0
  | 1, 1 => rw [unitDiagSymm3_diag]; exact hdiag_entry 1
  | 2, 2 => rw [unitDiagSymm3_diag]; exact hdiag_entry 2
  | 0, 1 => rw [unitDiagSymm3_apply_zero_one]; exact hoff_entry 0 1
  | 1, 0 => rw [unitDiagSymm3_apply_one_zero, h10]; exact hoff_entry_symm 0 1
  | 0, 2 => rw [unitDiagSymm3_apply_zero_two]; exact hoff_entry 0 2
  | 2, 0 => rw [unitDiagSymm3_apply_two_zero, h20]; exact hoff_entry_symm 0 2
  | 1, 2 => rw [unitDiagSymm3_apply_one_two]; exact hoff_entry 1 2
  | 2, 1 => rw [unitDiagSymm3_apply_two_one, h21]; exact hoff_entry_symm 1 2

private lemma diag_conj_unitDiag_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : A.IsSymm)
    (hdiag : ∀ i, 0 < A i i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (A i i)) *
        unitDiagSymm3
          (A 0 1 / Real.sqrt (A 0 0 * A 1 1))
          (A 0 2 / Real.sqrt (A 0 0 * A 2 2))
          (A 1 2 / Real.sqrt (A 1 1 * A 2 2)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (A i i)) = A := by
  have h10 : A 1 0 = A 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 1
  have h20 : A 2 0 = A 0 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 2
  have h21 : A 2 1 = A 1 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 1) 2
  have hdiag_entry : ∀ i : Fin 3, Real.sqrt (A i i) * 1 * Real.sqrt (A i i) = A i i := fun i ↦ by
    rw [mul_one, Real.mul_self_sqrt (hdiag i).le]
  have hoff_entry : ∀ i j : Fin 3,
      Real.sqrt (A i i) * (A i j / Real.sqrt (A i i * A j j)) * Real.sqrt (A j j) = A i j :=
    fun i j ↦ by
      have hrt : Real.sqrt (A i i) * Real.sqrt (A j j) = Real.sqrt (A i i * A j j) :=
        (Real.sqrt_mul (hdiag i).le _).symm
      have hne : Real.sqrt (A i i * A j j) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos (hdiag i) (hdiag j))).ne'
      calc Real.sqrt (A i i) * (A i j / Real.sqrt (A i i * A j j)) * Real.sqrt (A j j)
          = A i j * (Real.sqrt (A i i) * Real.sqrt (A j j)) / Real.sqrt (A i i * A j j) := by ring
        _ = A i j := by rw [hrt, mul_div_cancel_right₀ _ hne]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  match i, j with
  | 0, 0 => rw [unitDiagSymm3_diag]; exact hdiag_entry 0
  | 1, 1 => rw [unitDiagSymm3_diag]; exact hdiag_entry 1
  | 2, 2 => rw [unitDiagSymm3_diag]; exact hdiag_entry 2
  | 0, 1 => rw [unitDiagSymm3_apply_zero_one]; exact hoff_entry 0 1
  | 1, 0 =>
    rw [unitDiagSymm3_apply_one_zero, ← h10, mul_comm (A 0 0) (A 1 1)]
    exact hoff_entry 1 0
  | 0, 2 => rw [unitDiagSymm3_apply_zero_two]; exact hoff_entry 0 2
  | 2, 0 =>
    rw [unitDiagSymm3_apply_two_zero, ← h20, mul_comm (A 0 0) (A 2 2)]
    exact hoff_entry 2 0
  | 1, 2 => rw [unitDiagSymm3_apply_one_two]; exact hoff_entry 1 2
  | 2, 1 =>
    rw [unitDiagSymm3_apply_two_one, ← h21, mul_comm (A 1 1) (A 2 2)]
    exact hoff_entry 2 1

/-- Diagonal scaling equivalence: when all diagonal entries of a $3 \times 3$ matrix $A$ are
strictly positive, $A \in \mathcal{CF}_3$ if and only if its diagonally normalized matrix
$\left(\frac{a_{ij}}{\sqrt{a_{ii} a_{jj}}}\right)$ lies in $\mathcal{CF}_3$ and $A$ is
symmetric. -/
theorem isCopositive_iff_scaled_unitDiag {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : ∀ i, 0 < A i i) :
    A ∈ copositiveMatrices 3 ↔
      unitDiagSymm3
        (A 0 1 / Real.sqrt (A 0 0 * A 1 1))
        (A 0 2 / Real.sqrt (A 0 0 * A 2 2))
        (A 1 2 / Real.sqrt (A 1 1 * A 2 2)) ∈ copositiveMatrices 3 ∧ A.IsSymm := by
  let d : Fin 3 → ℝ := fun i ↦ Real.sqrt (A i i)
  have hd_pos : ∀ i, 0 < d i := fun i ↦ Real.sqrt_pos.2 (hdiag i)
  constructor
  · intro hA
    have hAcop : IsCopositive A := mem_copositiveMatrices_iff.1 hA
    refine ⟨?_, hAcop.isSymm⟩
    have hinv_pos : ∀ i, 0 < (d i)⁻¹ := fun i ↦ inv_pos.2 (hd_pos i)
    have hscaled := (isCopositive_conj_diagonal_iff hinv_pos).2 hAcop
    rw [diag_conj_diag_inv_eq hAcop.isSymm hdiag] at hscaled
    exact mem_copositiveMatrices_iff.2 hscaled
  · rintro ⟨hS, hSymm⟩
    rw [mem_copositiveMatrices_iff, ← diag_conj_unitDiag_eq hSymm hdiag]
    exact (isCopositive_conj_diagonal_iff hd_pos).2 (mem_copositiveMatrices_iff.1 hS)

/-- Every matrix $A \in \widehat{\mathcal{CF}}_3$ satisfies $a_{12}, a_{13}, a_{23} \ge -1$. -/
theorem offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ unitDiagCopositiveMatrices3) :
    -1 ≤ A 0 1 ∧ -1 ≤ A 0 2 ∧ -1 ≤ A 1 2 := by
  obtain ⟨hAcop, hAdiag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA
  have h01 := hAcop.neg_sqrt_mul_le 0 1
  have h02 := hAcop.neg_sqrt_mul_le 0 2
  have h12 := hAcop.neg_sqrt_mul_le 1 2
  simp only [hAdiag 0, hAdiag 1, hAdiag 2, mul_one, Real.sqrt_one] at h01 h02 h12
  exact ⟨h01, h02, h12⟩

end Papers.arxiv_2401_06023
