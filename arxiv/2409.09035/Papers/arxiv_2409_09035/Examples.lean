module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.Solutions
public import Papers.arxiv_2409_09035.PseudoinverseEq

/-!
# Examples on Tripotent Riccati Products and Column-Space Conditions

Formalizes Section 9 (*Examples*, `matlab.tex`) of Oskar Kędzierski, *The Reverse Order Law and
the Riccati Equation* (`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Tripotent non-idempotent Riccati products (`matlab.tex:1-15`)**:
   `example_riccati_tripotent_not_idempotent` exhibiting a rectangular `3 × 4` rank-`2` matrix `W`
   and Riccati solution `X` constructed via `riccati_iff_exists_svd_blockDiag` such that
   `X * W * Wᴴ * W * X = Wᴴ`, `X * W * X = W.pinv`, `(W * X) ^ 3 = W * X`, and
   `(X * W) ^ 3 = X * W`, while `(W * X) ^ 2 ≠ W * X` and `(X * W) ^ 2 ≠ X * W`.
2. **Unitary `W` and non-Hermitian involution `X * W = M` (`matlab.tex:17-20`)**:
   `riccati_of_mem_unitaryGroup_of_sq_eq_one` proving that for any square unitary matrix `W`
   (`W ∈ unitaryGroup (Fin n) 𝕜`) and any square matrix `M` with `M ^ 2 = 1`, `X = M * Wᴴ` solves
   the Riccati equation with `X * W = M`, together with `example_unitary_nonHermitian_mul` showing
   that `X * W = M` need not be Hermitian.
3. **Inequality of column spaces `range(B⁺ A⁺) ≠ range((A B)⁺)` in general (`matlab.tex:23-30`)**:
   `example_range_pinv_mul_ne` exhibiting `2 × 2` matrices `A, B` with
   `LinearMap.range (B.pinv * A.pinv).mulVecLin ≠ LinearMap.range (A * B).pinv.mulVecLin`.
4. **Equality of column spaces under surjective `Aᴴ` without the reverse order law
   (`matlab.tex:31-38`)**: `range_pinv_mul_pinv_eq_of_surjective_conjTranspose` proving that
   whenever `Function.Surjective Aᴴ.mulVecLin`, `LinearMap.range (B.pinv * A.pinv).mulVecLin` and
   `LinearMap.range (A * B).pinv.mulVecLin` both coincide with `LinearMap.range Bᴴ.mulVecLin` for
   every compatible matrix `B`, and `example_range_pinv_eq_not_rev_order` exhibiting `2 × 2`
   matrices `A, B` where `Aᴴ.mulVecLin` is surjective and the column spaces coincide, yet
   `B.pinv * A.pinv ≠ (A * B).pinv`.

## Source correspondence

- `matlab.tex` (`arXiv:2409.09035v1`, Section *Examples*):
  - Tripotent non-idempotent SVD Riccati example (`matlab.tex:1-15`):
    `example_riccati_tripotent_not_idempotent`.
  - Unitary `W` example (`matlab.tex:17-20`): `riccati_of_mem_unitaryGroup_of_sq_eq_one`,
    `example_unitary_nonHermitian_mul`.
  - `range(B⁺ A⁺) ≠ range((A B)⁺)` example (`matlab.tex:23-30`): `example_range_pinv_mul_ne`.
  - Surjective `Aᴴ` range equality vs failure of reverse order law (`matlab.tex:31-38`):
    `range_pinv_mul_pinv_eq_of_surjective_conjTranspose`,
    `example_range_pinv_eq_not_rev_order`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Tripotent Non-Idempotent Riccati Products (`matlab.tex:1-15`) -/

/-- Rectangular `3 × 4` rank-`2` example (`matlab.tex:1-15`) illustrating the main SVD Riccati
theorem with mixed `±1` signs and a nonzero null-space term: `X * W * Wᴴ * W * X = Wᴴ`,
`X * W * X = W.pinv`, `(W * X) ^ 3 = W * X`, and `(X * W) ^ 3 = X * W`, whereas
`(W * X) ^ 2 ≠ W * X` and `(X * W) ^ 2 ≠ X * W`. -/
theorem example_riccati_tripotent_not_idempotent :
    let W : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 2
        else if i = 1 ∧ j = 1 then 1
        else 0
    let X : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun j i ↦
        if j = 0 ∧ i = 0 then 1 / 2
        else if j = 1 ∧ i = 1 then -1
        else if j = 2 ∧ i = 2 then 3
        else 0
    X * W * Wᴴ * W * X = Wᴴ ∧
      X * W * X = W.pinv ∧
      (W * X) ^ 3 = W * X ∧
      (X * W) ^ 3 = X * W ∧
      (W * X) ^ 2 ≠ W * X ∧
      (X * W) ^ 2 ≠ X * W := by
  intro W X
  have hric : X * W * Wᴴ * W * X = Wᴴ := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      norm_num [W, X, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  have hpinv : X * W * X = W.pinv := mul_self_mul_eq_pinv_of_riccati hric
  obtain ⟨_, _, hWX3, hXW3⟩ := riccati_tripotent_and_projectors hric
  have hWX2_ne : (W * X) ^ 2 ≠ W * X := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    norm_num [W, X, sq, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] at h11
  have hXW2_ne : (X * W) ^ 2 ≠ X * W := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    norm_num [W, X, sq, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] at h11
  exact ⟨hric, hpinv, hWX3, hXW3, hWX2_ne, hXW2_ne⟩

/-! ### 2. Unitary `W` and Non-Hermitian `X * W` (`matlab.tex:17-20`) -/

/-- **Unitary Riccati example (`matlab.tex:17-20`)**: for any unitary matrix
`W ∈ unitaryGroup (Fin n) 𝕜` (which has unitary SVD `U = W`, `Σ = 1`, `V = 1`) and any square
matrix `M` satisfying `M ^ 2 = 1`, the matrix `X = M * Wᴴ` solves `X * W * Wᴴ * W * X = Wᴴ` and
satisfies `X * W = M`. -/
theorem riccati_of_mem_unitaryGroup_of_sq_eq_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {W M : Matrix (Fin n) (Fin n) 𝕜} (hW : W ∈ unitaryGroup (Fin n) 𝕜) (hM : M ^ 2 = 1) :
    let D : UnitarySVD 𝕜 n n := ⟨W, fun _ ↦ 1, 1⟩
    let X : Matrix (Fin n) (Fin n) 𝕜 := M * Wᴴ
    D.IsUnitarySVD W ∧ X * W * Wᴴ * W * X = Wᴴ ∧ X * W = M := by
  intro D X
  have hWW : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW
  have hWHW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hW
  have hD : D.IsUnitarySVD W := by
    refine ⟨hW, Submonoid.one_mem _, fun _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl, ?_⟩
    rw [UnitarySVD.eval_def]
    have hS : D.sigmaMatrix = 1 := by
      ext i j
      rw [UnitarySVD.sigmaMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [D]
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        rw [dite_eq_right hval, Matrix.one_apply_ne hij]
    dsimp only [D]
    rw [hS, conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  have hXW : X * W = M := by
    dsimp only [X]
    rw [Matrix.mul_assoc, hWHW, Matrix.mul_one]
  have hric : X * W * Wᴴ * W * X = Wᴴ := by
    have hM2 : M * M = 1 := by rwa [sq] at hM
    calc X * W * Wᴴ * W * X
        = (X * W) * (Wᴴ * W) * X := by simp only [Matrix.mul_assoc]
      _ = M * M * Wᴴ := by rw [hXW, hWHW, Matrix.mul_one]; dsimp only [X]; rw [Matrix.mul_assoc]
      _ = Wᴴ := by rw [hM2, Matrix.one_mul]
  exact ⟨hD, hric, hXW⟩

/-- Concrete `2 × 2` witness for `matlab.tex:17-20`: unitary `W = 1` and non-Hermitian involution
`M = !![1, 1; 0, -1]` satisfy `(M * Wᴴ) * W * Wᴴ * W * (M * Wᴴ) = Wᴴ`, `(M * Wᴴ) * W = M`, and
`¬ ((M * Wᴴ) * W).IsHermitian`. -/
theorem example_unitary_nonHermitian_mul :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then -1
        else 0
    let X : Matrix (Fin 2) (Fin 2) ℝ := M * Wᴴ
    W ∈ unitaryGroup (Fin 2) ℝ ∧
      M ^ 2 = 1 ∧
      X * W * Wᴴ * W * X = Wᴴ ∧
      X * W = M ∧
      ¬ (X * W).IsHermitian := by
  intro W M X
  have hW : W ∈ unitaryGroup (Fin 2) ℝ := Submonoid.one_mem _
  have hM : M ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨_, hric, hXW⟩ := riccati_of_mem_unitaryGroup_of_sq_eq_one hW hM
  have hnherm : ¬ (X * W).IsHermitian := by
    rw [hXW]
    intro hh
    have h01 := congrFun (congrFun hh 0) 1
    norm_num [M, conjTranspose_apply] at h01
  exact ⟨hW, hM, hric, hXW, hnherm⟩

/-! ### 3. Inequality and Equality of `range(B⁺ A⁺)` vs `range((A B)⁺)` (`matlab.tex:23-38`) -/

/-- Example (`matlab.tex:23-30`) showing that `range(B.pinv * A.pinv) ≠ range((A * B).pinv)` in
general: for `A = !![1, 1; 0, 0]` and `B = diagonal ![1, 2]`, `(B.pinv * A.pinv)` has column space
spanned by `![1, 1 / 2]`, whereas `(A * B).pinv` has column space `range (A * B)ᴴ` spanned by
`![1, 2]`. -/
theorem example_range_pinv_mul_ne :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    LinearMap.range (B.pinv * A.pinv).mulVecLin ≠
      LinearMap.range (A * B).pinv.mulVecLin := by
  intro A B hrange
  let A_pinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun _ i ↦ if i = 0 then 1 / 2 else 0
  let B_pinv : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 2]
  have hmpA : IsMoorePenroseInverse A A_pinv := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, A_pinv, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, A_pinv, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, A_pinv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, A_pinv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hmpB : IsMoorePenroseInverse B B_pinv := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, B_pinv, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, B_pinv, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, B_pinv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, B_pinv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← hmpA.eq_pinv, ← hmpB.eq_pinv, range_mulVecLin_pinv (A * B)] at hrange
  have hmem : (A * B)ᴴ.mulVecLin ![1, 0] ∈ LinearMap.range (B_pinv * A_pinv).mulVecLin := by
    rw [hrange]
    exact ⟨![1, 0], rfl⟩
  rcases hmem with ⟨y, hy⟩
  have hy0 := congrFun hy 0
  have hy1 := congrFun hy 1
  simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hy0 hy1
  norm_num [A, B, A_pinv, B_pinv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    at hy0 hy1
  linarith

/-- **Surjective `Aᴴ` implies `range(B.pinv * A.pinv) = range((A * B).pinv)` (`matlab.tex:31-33`)**:
whenever `Aᴴ.mulVecLin` is surjective, both `LinearMap.range (B.pinv * A.pinv).mulVecLin` and
`LinearMap.range (A * B).pinv.mulVecLin` equal `LinearMap.range Bᴴ.mulVecLin` for every compatible
matrix `B`. -/
theorem range_pinv_mul_pinv_eq_of_surjective_conjTranspose {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [Fintype n]
    {A : Matrix m k 𝕜} (hA : Function.Surjective Aᴴ.mulVecLin) (B : Matrix k n 𝕜) :
    LinearMap.range (B.pinv * A.pinv).mulVecLin = LinearMap.range (A * B).pinv.mulVecLin := by
  classical
  have hrange_Apinv : LinearMap.range A.pinv.mulVecLin = ⊤ := by
    rw [range_mulVecLin_pinv, LinearMap.range_eq_top]
    exact hA
  have hlhs : LinearMap.range (B.pinv * A.pinv).mulVecLin = LinearMap.range Bᴴ.mulVecLin := by
    rw [mulVecLin_mul, LinearMap.range_comp, hrange_Apinv, Submodule.map_top,
      range_mulVecLin_pinv]
  have hrhs : LinearMap.range (A * B).pinv.mulVecLin = LinearMap.range Bᴴ.mulVecLin := by
    rw [range_mulVecLin_pinv, conjTranspose_mul, mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hA, Submodule.map_top]
  exact hlhs.trans hrhs.symm

/-- Example (`matlab.tex:31-38`) showing that equality of column spaces
`range(B.pinv * A.pinv) = range((A * B).pinv)` (even via surjective `Aᴴ`) does **not** imply the
reverse order law `B.pinv * A.pinv = (A * B).pinv`. -/
theorem example_range_pinv_eq_not_rev_order :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    Function.Surjective Aᴴ.mulVecLin ∧
      LinearMap.range (B.pinv * A.pinv).mulVecLin = LinearMap.range (A * B).pinv.mulVecLin ∧
      B.pinv * A.pinv ≠ (A * B).pinv := by
  intro A B
  have hA_surj : Function.Surjective Aᴴ.mulVecLin := by
    intro v
    refine ⟨![v 0, v 1 - v 0], ?_⟩
    ext i
    rw [mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;>
      norm_num [A, conjTranspose_apply]
  have hrange :
      LinearMap.range (B.pinv * A.pinv).mulVecLin = LinearMap.range (A * B).pinv.mulVecLin :=
    range_pinv_mul_pinv_eq_of_surjective_conjTranspose hA_surj B
  have hne : B.pinv * A.pinv ≠ (A * B).pinv := by
    intro hrev
    have hric := (pinv_mul_eq_pinv_mul_pinv_iff_riccati A B).mp hrev.symm
    let A_inv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 1 then -1
        else if i = 1 ∧ j = 1 then 1
        else 0
    have hmpA : IsMoorePenroseInverse A A_inv := by
      rw [isMoorePenroseInverse_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [A, A_inv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [A, A_inv, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [A, A_inv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [A, A_inv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hmpB : IsMoorePenroseInverse B B := by
      rw [isMoorePenroseInverse_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [B, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [B, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← hmpA.eq_pinv, ← hmpB.eq_pinv] at hric
    have h01 := congrFun (congrFun hric 0) 1
    norm_num [A, B, A_inv, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Function.swap] at h01
  exact ⟨hA_surj, hrange, hne⟩

end Papers.arxiv_2409_09035
