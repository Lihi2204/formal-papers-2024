module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v1,
   https://arxiv.org/abs/2406.06942v1, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Pseudoinverse
public import Papers.arxiv_2406_06942.VarProPrototypes
public import Papers.arxiv_2406_06942.VectorizationBounds
public import Papers.arxiv_2406_06942.FundamentalDerivatives
public import Papers.arxiv_2406_06942.OperatorNormExamples
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Constant-Rank Slice Pseudoinverse Smoothness, Golub–Pereyra Perturbation, and `lem:gradX`

## Main declarations
- `orthRowScaleNeighborhood`, `exists_mem_orthogonalGroup_row_eq`: open row-norm neighborhood of
  `Matrix.orthogonalGroup n₃ ℝ` and Householder orthogonal unit-row extension.
- `contDiffAt_matrix_inv`, `contDiffOn_pinv_frontalSlice_mode3Prod`,
  `contDiffOn_starMOrth_pinv_mode3Prod`: `C^∞` smoothness of transform-domain slice Moore–Penrose
  pseudoinverses and `t`-linear regression solutions without full-rank assumptions.
- `hasFDerivAt_pinv_eq_golubPereyra`, `norm_fderiv_pinv_frontalSlice_mode3Prod_le`: Golub–Pereyra
  pseudoinverse Fréchet derivative and unconditional uniform norm bound on `O_{n₃}`.
- `gradXCounterexampleA`, `pinv_starMVecJac₅_gradXCounterexample_ne_deriv`,
  `pinv_starMVecJac₅_transpose_starM_self`, `norm_pinv_starMVecJac₅_transpose_starM_self_le`,
  `hasDerivAt_tensorVec_tLinRegSol_orthCurve_of_isStarMInvertible`,
  `norm_pinv_starMVecJac₅_mul_normalEqResidualJac_le`: rank-deficient `1 × 2 × 2` counterexample to
  Lemma H.6 (`\label{lem:gradX}`), unconditional `(H.43)`–`(H.45)` bounds, and full-column-rank
  repair of Lemma H.6.

## Source correspondence
- Section 3.6 (Theorem 3.1 `\label{thm:lipschitzContinuity}`) and Appendix H.4 (Lemma H.6
  `\label{lem:gradX}`, `(H.43)`–`(H.45)`, `\label{eq:jacAdjointBound}`) of `arXiv:2406.06942`.

## Formalization notes
- In Appendix H.4 Lemma H.6 (`\label{lem:gradX}`), left-multiplying the differentiated normal
  equations by `J_5(Aᵀ ⋆_M A, M)^†` requires full column rank of `A` (`gradXCounterexampleA`), the
  normal-equation chain rule requires `J_4(X(M), M) * ∂_M vec(Aᵀ ⋆_M A)` (`normalEqResidualJac`),
  and `(H.44)` scales quadratically in `C` (`norm_pinv_starMVecJac₅_transpose_starM_self_le`).
-/

public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Open Row-Norm Neighborhood & Householder Unit-Row Extension -/

/-- Open neighborhood of `Matrix.orthogonalGroup n₃ ℝ` consisting of square matrices whose rows all
have squared Euclidean norm strictly greater than `1 / 2`. -/
def orthRowScaleNeighborhood (n₃ : Type*) [Fintype n₃] : Set (Matrix n₃ n₃ ℝ) :=
  { M : Matrix n₃ n₃ ℝ | ∀ i : n₃, 1 / 2 < ∑ j : n₃, (M i j) ^ 2 }

theorem orthRowScaleNeighborhood_def (n₃ : Type*) [Fintype n₃] :
    orthRowScaleNeighborhood n₃ =
      { M : Matrix n₃ n₃ ℝ | ∀ i : n₃, 1 / 2 < ∑ j : n₃, (M i j) ^ 2 } := by rfl

@[simp] theorem mem_orthRowScaleNeighborhood {n₃ : Type*} [Fintype n₃] {M : Matrix n₃ n₃ ℝ} :
    M ∈ orthRowScaleNeighborhood n₃ ↔ ∀ i : n₃, 1 / 2 < ∑ j : n₃, (M i j) ^ 2 := by rfl

private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      rw [one_mul, Real.norm_eq_abs]; refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mp ?_
      rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [← sq]
      exact (Finset.single_le_sum (fun c _ ↦ sq_nonneg (M i c)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (M r c))
          (Finset.mem_univ i))

private lemma mem_orth_det {m : Type*} [Fintype m] [DecidableEq m] {Q : Matrix m m ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) : IsUnit Q.det :=
  Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' m ℝ).mp hQ)

/-- `orthRowScaleNeighborhood n₃` is open in `Matrix n₃ n₃ ℝ`. -/
theorem isOpen_orthRowScaleNeighborhood (n₃ : Type*) [Fintype n₃] :
    IsOpen (orthRowScaleNeighborhood n₃) := by
  have heq : orthRowScaleNeighborhood n₃ =
      ⋂ i : n₃, { M : Matrix n₃ n₃ ℝ | 1 / 2 < ∑ j : n₃, (M i j) ^ 2 } := by ext M; simp
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    ((ContDiff.sum fun j _ ↦ ((matrixEntryCLM i j).contDiff (n := ⊤)).pow 2).continuous)

/-- `Matrix.orthogonalGroup n₃ ℝ` is contained in `orthRowScaleNeighborhood n₃`. -/
theorem orthogonalGroup_subset_orthRowScaleNeighborhood (n₃ : Type*) [Fintype n₃]
    [DecidableEq n₃] :
    (Matrix.orthogonalGroup n₃ ℝ : Set (Matrix n₃ n₃ ℝ)) ⊆ orthRowScaleNeighborhood n₃ := by
  intro Q hQ i
  have hrow := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hQ) i) i
  have hsum : ∑ j : n₃, (Q i j) ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hrow
  linarith

/-- Householder unit-row extension: every unit vector `u : n₃ → ℝ` (`∑ j, (u j) ^ 2 = 1`) occurs as
the `i`-th row of an orthogonal matrix `Q ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem exists_mem_orthogonalGroup_row_eq {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
    (i : n₃) {u : n₃ → ℝ} (hu : ∑ j : n₃, (u j) ^ 2 = 1) :
    ∃ Q ∈ Matrix.orthogonalGroup n₃ ℝ, Q i = u := by
  let e : n₃ → ℝ := Pi.single i 1
  by_cases hue : u = e
  · exact ⟨1, Submonoid.one_mem _, funext fun j ↦ by
      rw [hue]; simp [e, Matrix.one_apply, Pi.single_apply, eq_comm]⟩
  · let v : n₃ → ℝ := u - e
    let d : ℝ := ∑ j : n₃, (v j) ^ 2
    obtain ⟨j₀, hj₀⟩ : ∃ j : n₃, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hue (funext fun j ↦ sub_eq_zero.mp (hall j))
    have hd_pos : 0 < d := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ j₀))
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have he_sq : ∑ j : n₃, (e j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i] <;> simp [e, Pi.single_apply]
    have hue_dot : ∑ j : n₃, u j * e j = u i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [e]
    have hd_eq : d = -2 * v i := by
      have hexp : d = ∑ j : n₃, (u j) ^ 2 - 2 * ∑ j : n₃, u j * e j + ∑ j : n₃, (e j) ^ 2 := by
        simp only [d, v, Pi.sub_apply]
        simp_rw [show ∀ j : n₃, (u j - e j) ^ 2 = (u j) ^ 2 - 2 * (u j * e j) + (e j) ^ 2 from
          fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [show v i = u i - 1 by simp [v, e]]
    let H : Matrix n₃ n₃ ℝ := 1 - (2 / d) • Matrix.vecMulVec v v
    have hH_symm : Hᵀ = H := by
      dsimp only [H]; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
      congr 2; ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
    have hvv : Matrix.vecMulVec v v * Matrix.vecMulVec v v = d • Matrix.vecMulVec v v := by
      ext a b; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
        smul_eq_mul, d, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hH_orth : H ∈ Matrix.orthogonalGroup n₃ ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, hH_symm]; dsimp only [H]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hvv, smul_smul,
        show 2 / d * (2 / d) * d = 2 / d + 2 / d by field_simp [hd_ne]; ring, add_smul]
      abel
    refine ⟨H, hH_orth, funext fun j ↦ ?_⟩
    have hscale : 2 / d * v i = -1 := by
      rw [hd_eq]; field_simp [show v i ≠ 0 from fun h0 ↦ hd_ne (by rw [hd_eq, h0, mul_zero])]
    have he1 : (1 : Matrix n₃ n₃ ℝ) i j = e j := by
      simp [e, Matrix.one_apply, Pi.single_apply, eq_comm]
    calc H i j = e j - (2 / d * v i) * v j := by
            simp only [H, Matrix.sub_apply, he1, Matrix.smul_apply, Matrix.vecMulVec_apply,
              smul_eq_mul, mul_assoc]
      _ = u j := by rw [hscale]; simp [v]

/-! ### 2. `C^∞` Matrix Inversion & Constant-Rank Smoothness of Slice Pseudoinverses -/

section SmoothPseudoinverse

private lemma isBoundedBilinearMap_matrixMul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] :
    IsBoundedBilinearMap ℝ (fun x : Matrix α β ℝ × Matrix β γ ℝ ↦ x.1 * x.2) where
  add_left A₁ A₂ B := Matrix.add_mul A₁ A₂ B
  smul_left c A B := Matrix.smul_mul c A B
  add_right A B₁ B₂ := Matrix.mul_add A B₁ B₂
  smul_right c A B := Matrix.mul_smul A c B
  bound := ⟨1, one_pos, fun A B ↦ by simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩

private noncomputable def matrixTransposeCLM' (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α β ℝ →L[ℝ] Matrix β α ℝ :=
  LinearMap.mkContinuous (Matrix.transposeLinearEquiv α β ℝ ℝ).toLinearMap 1 fun _ ↦ by simp

private noncomputable def sliceMode3CLM {q₁ q₂ n₃ : Type*} [Fintype q₁] [Fintype q₂] [Fintype n₃]
    (A : TubalArray q₁ q₂ n₃ ℝ) (l : n₃) : Matrix n₃ n₃ ℝ →L[ℝ] Matrix q₁ q₂ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun N ↦ (A.mode3Prod N).frontalSlice l
      map_add' := fun N₁ N₂ ↦ by
        ext i j; simp [frontalSlice_apply, mode3Prod_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c N ↦ by
        ext i j; simp [frontalSlice_apply, mode3Prod_apply, mul_assoc, Finset.mul_sum] }
    ‖A‖ fun N ↦ (norm_frontalSlice_le (A.mode3Prod N) l).trans
      ((TubalArray.norm_mode3Prod_le A N).trans_eq (mul_comm _ _))

@[simp] private lemma sliceMode3CLM_apply {q₁ q₂ n₃ : Type*} [Fintype q₁] [Fintype q₂] [Fintype n₃]
    (A : TubalArray q₁ q₂ n₃ ℝ) (l : n₃) (N : Matrix n₃ n₃ ℝ) :
    sliceMode3CLM A l N = (A.mode3Prod N).frontalSlice l := rfl

private lemma contDiffAt_matrix_of_entries {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {k : WithTop ℕ∞} {F : E → Matrix m n ℝ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ k (fun y ↦ F y i j) x) : ContDiffAt ℝ k F x := by
  classical
  have hsum : F = fun y ↦ ∑ i : m, ∑ j : n,
      F y i j • Matrix.of fun r c ↦ if r = i then if c = j then (1 : ℝ) else 0 else 0 := by
    ext y a b; simp [Matrix.sum_apply, mul_ite, eq_comm]
  rw [hsum]; exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ (h i j).smul contDiffAt_const

private lemma contDiff_matrix_of_entries {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {k : WithTop ℕ∞} {F : E → Matrix m n ℝ}
    (h : ∀ i j, ContDiff ℝ k (fun y ↦ F y i j)) : ContDiff ℝ k F :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_matrix_of_entries fun i j ↦ (h i j).contDiffAt

private lemma contDiffAt_matrix_mul {E m p n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype p] [Fintype n] {k : WithTop ℕ∞}
    {F : E → Matrix m p ℝ} {G : E → Matrix p n ℝ} {x : E}
    (hF : ContDiffAt ℝ k F x) (hG : ContDiffAt ℝ k G x) :
    ContDiffAt ℝ k (fun y ↦ F y * G y) x :=
  (isBoundedBilinearMap_matrixMul (α := m) (β := p) (γ := n)).contDiff.contDiffAt.comp x
    (hF.prodMk hG)

private lemma contDiffAt_matrix_transpose {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {k : WithTop ℕ∞} {F : E → Matrix m n ℝ} {x : E}
    (hF : ContDiffAt ℝ k F x) : ContDiffAt ℝ k (fun y ↦ (F y)ᵀ) x :=
  (matrixTransposeCLM' m n).contDiff.contDiffAt.comp x hF

private lemma contDiff_prod_univ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {k : WithTop ℕ∞} {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun x ↦ ∏ i : ι, f i x) := by
  classical
  suffices ∀ s : Finset ι, ContDiff ℝ k (fun x ↦ ∏ i ∈ s, f i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simpa only [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun _ ↦ Finset.prod_insert ha] using (hf a).mul ih

private lemma contDiff_matrix_det {m : Type*} [Fintype m] [DecidableEq m] :
    ContDiff ℝ ⊤ (Matrix.det : Matrix m m ℝ → ℝ) := by
  have heq : (Matrix.det : Matrix m m ℝ → ℝ) =
      fun M ↦ ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℝ) * ∏ i : m, M (σ i) i := by
    ext M; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ zsmul_eq_mul (∏ i : m, M (σ i) i) (Equiv.Perm.sign σ)
  rw [heq]; exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod_univ fun i ↦ (matrixEntryCLM (σ i) i).contDiff)

/-- Matrix nonsingular inversion `M ↦ M⁻¹` is `ContDiffAt ℝ ⊤` at any `M₀` with `IsUnit M₀.det`. -/
theorem contDiffAt_matrix_inv {m : Type*} [Fintype m] [DecidableEq m]
    {M₀ : Matrix m m ℝ} (hM₀ : IsUnit M₀.det) :
    ContDiffAt ℝ ⊤ (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) M₀ := by
  have hadj : ContDiff ℝ ⊤ (Matrix.adjugate : Matrix m m ℝ → Matrix m m ℝ) :=
    contDiff_matrix_of_entries fun i j ↦ by
      have hupd : ContDiff ℝ ⊤ (fun M : Matrix m m ℝ ↦ M.updateRow j (Pi.single i (1 : ℝ))) :=
        contDiff_matrix_of_entries fun r c ↦ by
          by_cases hr : r = j
          · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
          · simp only [Matrix.updateRow_ne hr]; exact (matrixEntryCLM r c).contDiff
      have heq : (fun M : Matrix m m ℝ ↦ M.adjugate i j) =
          Matrix.det ∘ (fun M : Matrix m m ℝ ↦ M.updateRow j (Pi.single i (1 : ℝ))) :=
        funext fun M ↦ Matrix.adjugate_apply M i j
      rw [heq]; exact contDiff_matrix_det.comp hupd
  have hinv_eq : (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]; exact (contDiff_matrix_det.contDiffAt.inv hM₀.ne_zero).smul hadj.contDiffAt

private lemma pinv_smul_real {q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂] {r : ℝ} (hr : r ≠ 0)
    (X : Matrix q₁ q₂ ℝ) : (r • X).pinv = r⁻¹ • X.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hMP := (Matrix.isMoorePenroseInverse_iff.mp (Matrix.isMoorePenroseInverse_pinv X))
  have h1 : r • X * r⁻¹ • X.pinv = X * X.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have h2 : r⁻¹ • X.pinv * r • X = X.pinv * X := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
  exact Matrix.isMoorePenroseInverse_iff.mpr ⟨by rw [h1, Matrix.mul_smul, hMP.1],
    by rw [h2, Matrix.mul_smul, hMP.2.1], h1 ▸ hMP.2.2.1, h2 ▸ hMP.2.2.2⟩

private lemma dotProduct_self_nonneg {α : Type*} [Fintype α] (v : α → ℝ) :
    0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_mulVec_self_le_frobenius {α β : Type*} [Fintype α] [Fintype β]
    (Y : Matrix α β ℝ) (v : β → ℝ) :
    dotProduct (Y *ᵥ v) (Y *ᵥ v) ≤ ‖Y‖ ^ 2 * dotProduct v v := by
  have hY : ‖Y‖ ^ 2 = ∑ i : α, ∑ j : β, (Y i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
  rw [hY, Finset.sum_mul]; simp only [dotProduct, Matrix.mulVec, ← sq]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

private lemma dotProduct_transpose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (v : β → ℝ) :
    dotProduct v ((Aᵀ * A) *ᵥ v) = dotProduct (A *ᵥ v) (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma isUnit_det_of_mulVec_inj {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hinj : ∀ v : α → ℝ, M *ᵥ v = 0 → v = 0) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]; intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv_ne (hinj v hv0)

private lemma symm_pinv_mul {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℝ) :
    (X.pinv * X)ᵀ = X.pinv * X := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_pinv_mul X

private lemma symm_mul_pinv {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℝ) :
    (X * X.pinv)ᵀ = X * X.pinv := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_pinv X

private lemma isUnit_det_gram_add_compl_pinv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : Matrix α β ℝ) : IsUnit (Xᵀ * X + (1 - X.pinv * X)).det := by
  refine isUnit_det_of_mulVec_inj fun v hv ↦ ?_
  let P := X.pinv * X
  have h1P_idem : (1 - P)ᵀ * (1 - P) = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, symm_pinv_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv, sub_self,
      sub_zero]
  have hdot : dotProduct (X *ᵥ v) (X *ᵥ v) + dotProduct ((1 - P) *ᵥ v) ((1 - P) *ᵥ v) = 0 := by
    have h0 : dotProduct v ((Xᵀ * X + (1 - P)) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rwa [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mul_self, ← h1P_idem,
      dotProduct_transpose_mul_self] at h0
  have hX0 : X *ᵥ v = 0 := dotProduct_self_eq_zero.mp
    (by linarith [dotProduct_self_nonneg (X *ᵥ v), dotProduct_self_nonneg ((1 - P) *ᵥ v)])
  have h1P0 : (1 - P) *ᵥ v = 0 := dotProduct_self_eq_zero.mp
    (by linarith [dotProduct_self_nonneg (X *ᵥ v), dotProduct_self_nonneg ((1 - P) *ᵥ v)])
  have hvP : v = P *ᵥ v := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using h1P0)
  rw [hvP]; dsimp only [P]; rw [← Matrix.mulVec_mulVec, hX0, Matrix.mulVec_zero]

private lemma pinv_eq_inv_gram_add_compl_mul_transpose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (X : Matrix α β ℝ) :
    X.pinv = (Xᵀ * X + (1 - X.pinv * X))⁻¹ * Xᵀ := by
  let B := Xᵀ * X + (1 - X.pinv * X)
  have hBX : B * X.pinv = Xᵀ := by
    dsimp only [B]; rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      show Xᵀ * X * X.pinv = Xᴴ * X * X.pinv by rw [Matrix.conjTranspose_eq_transpose_of_trivial],
      Matrix.conjTranspose_mul_self_mul_pinv, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.pinv_mul_self_mul_pinv, sub_self, add_zero]
  change X.pinv = B⁻¹ * Xᵀ
  rw [← hBX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B (isUnit_det_gram_add_compl_pinv X),
    Matrix.one_mul]

private lemma rowProj_eq_near_pinv_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {X X₀ : Matrix α β ℝ} {B_F : ℝ}
    (hB_pos : 0 < B_F) (hX : ‖X.pinv‖ < B_F) (hX₀ : ‖X₀.pinv‖ < B_F)
    (hdist : ‖X - X₀‖ ≤ B_F⁻¹) :
    let Q₀ := X₀ * X₀.pinv
    let R := Q₀ * X
    let D := R * Rᵀ + (1 - Q₀)
    IsUnit D.det ∧ Rᵀ * D⁻¹ * R = X.pinv * X := by
  classical
  intro Q₀ R D
  have hQ₀_symm : Q₀ᵀ = Q₀ := symm_mul_pinv X₀
  have hQ₀_idem : Q₀ * Q₀ = Q₀ := by
    dsimp only [Q₀]; rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have h1Q₀_idem : (1 - Q₀)ᵀ * (1 - Q₀) = 1 - Q₀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hQ₀_symm, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hQ₀_idem, sub_self, sub_zero]
  have hcontra : ∀ (Y E_mat : Matrix α β ℝ) (w : α → ℝ),
      ‖Y.pinv‖ < B_F → ‖E_mat‖ ≤ B_F⁻¹ → w = (Y.pinv)ᵀ *ᵥ (E_matᵀ *ᵥ w) → w = 0 :=
    fun Y E_mat w hY hE hw ↦ by
      by_contra hw_ne
      have hw_pos : 0 < dotProduct w w :=
        lt_of_le_of_ne (dotProduct_self_nonneg w) (Ne.symm (mt dotProduct_self_eq_zero.mp hw_ne))
      have hlt1 : ‖Y.pinv‖ * ‖E_mat‖ < 1 := (mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hY (inv_pos.mpr hB_pos)).trans_eq (mul_inv_cancel₀ hB_pos.ne'))
      have hsq_lt : (‖Y.pinv‖ * ‖E_mat‖) ^ 2 < 1 := by
        nlinarith [mul_nonneg (norm_nonneg Y.pinv) (norm_nonneg E_mat)]
      have hbd : dotProduct w w ≤ (‖Y.pinv‖ * ‖E_mat‖) ^ 2 * dotProduct w w := by
        conv_lhs => rw [hw]
        exact (dotProduct_mulVec_self_le_frobenius _ _).trans
          ((mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_frobenius _ _)
            (sq_nonneg _)).trans_eq (by
              rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; ring))
      linarith [mul_lt_mul_of_pos_right hsq_lt hw_pos]
  have hker : ∀ v : β → ℝ, R *ᵥ v = 0 → X *ᵥ v = 0 := fun v hv ↦ by
    let w := X *ᵥ v
    have hQw : Q₀ *ᵥ w = 0 := by simpa only [R, w, ← Matrix.mulVec_mulVec] using hv
    have hX₀Tw : X₀ᵀ *ᵥ w = 0 := by
      have h1 : X₀ᵀ * Q₀ = X₀ᵀ := by
        rw [← hQ₀_symm, ← Matrix.transpose_mul]; dsimp only [Q₀]; rw [Matrix.mul_pinv_mul_self]
      rw [← h1, ← Matrix.mulVec_mulVec, hQw, Matrix.mulVec_zero]
    refine hcontra X (X - X₀) w hX hdist ?_
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, hX₀Tw, sub_zero, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, symm_mul_pinv X]; dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hD_unit : IsUnit D.det := by
    refine isUnit_det_of_mulVec_inj fun u hu ↦ ?_
    have hdot :
        dotProduct (Rᵀ *ᵥ u) (Rᵀ *ᵥ u) + dotProduct ((1 - Q₀) *ᵥ u) ((1 - Q₀) *ᵥ u) = 0 := by
      have h0 : dotProduct u (D *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
      dsimp only [D] at h0
      rwa [Matrix.add_mulVec, dotProduct_add,
        show R * Rᵀ = Rᵀᵀ * Rᵀ by rw [Matrix.transpose_transpose],
        dotProduct_transpose_mul_self, ← h1Q₀_idem, dotProduct_transpose_mul_self] at h0
    have hRTu : Rᵀ *ᵥ u = 0 := dotProduct_self_eq_zero.mp
      (by linarith [dotProduct_self_nonneg (Rᵀ *ᵥ u), dotProduct_self_nonneg ((1 - Q₀) *ᵥ u)])
    have h1Q₀u : (1 - Q₀) *ᵥ u = 0 := dotProduct_self_eq_zero.mp
      (by linarith [dotProduct_self_nonneg (Rᵀ *ᵥ u), dotProduct_self_nonneg ((1 - Q₀) *ᵥ u)])
    have huQ : u = Q₀ *ᵥ u := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using h1Q₀u)
    have hXTu : Xᵀ *ᵥ u = 0 := by
      rwa [show Rᵀ = Xᵀ * Q₀ by dsimp only [R]; rw [Matrix.transpose_mul, hQ₀_symm],
        ← Matrix.mulVec_mulVec, ← huQ] at hRTu
    refine hcontra X₀ (X₀ - X) u hX₀ (by rwa [norm_sub_rev]) ?_
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, hXTu, sub_zero, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hQ₀_symm, ← huQ]
  refine ⟨hD_unit, ?_⟩
  let S := Rᵀ * D⁻¹ * R; let P := X.pinv * X
  have h1QR : (1 - Q₀) * R = 0 := by
    dsimp only [R]; rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hQ₀_idem, sub_self,
      Matrix.zero_mul]
  have h1QD : (1 - Q₀) * D = 1 - Q₀ := by
    dsimp only [D]; rw [Matrix.mul_add, ← Matrix.mul_assoc, h1QR, Matrix.zero_mul, zero_add]
    simpa only [Matrix.transpose_sub, Matrix.transpose_one, hQ₀_symm] using h1Q₀_idem
  have hDDinvR : D * (D⁻¹ * R) = R := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD_unit, Matrix.one_mul]
  have hRS : R * S = R := by
    have h1QDinvR : (1 - Q₀) * (D⁻¹ * R) = 0 := by rw [← h1QD, Matrix.mul_assoc, hDDinvR, h1QR]
    change R * (Rᵀ * D⁻¹ * R) = R
    calc R * (Rᵀ * D⁻¹ * R) = (D - (1 - Q₀)) * (D⁻¹ * R) := by
            dsimp only [D]; rw [add_sub_cancel_right]; simp only [Matrix.mul_assoc]
      _ = R := by rw [Matrix.sub_mul, hDDinvR, h1QDinvR, sub_zero]
  have hD_symm : Dᵀ = D := by
    dsimp only [D]; rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, Matrix.transpose_one, hQ₀_symm]
  have hDinv_symm : (D⁻¹)ᵀ = D⁻¹ := by
    have hmul : (D⁻¹)ᵀ * D = 1 := by
      simpa only [Matrix.transpose_mul, hD_symm, Matrix.transpose_one] using
        congrArg Matrix.transpose (Matrix.mul_nonsing_inv D hD_unit)
    calc (D⁻¹)ᵀ = ((D⁻¹)ᵀ * D) * D⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD_unit, Matrix.mul_one]
      _ = D⁻¹ := by rw [hmul, Matrix.one_mul]
  have hS_symm : Sᵀ = S := by
    calc (Rᵀ * D⁻¹ * R)ᵀ = Rᵀ * (Rᵀ * D⁻¹)ᵀ := Matrix.transpose_mul (Rᵀ * D⁻¹) R
      _ = Rᵀ * D⁻¹ * R := by
          rw [Matrix.transpose_mul Rᵀ D⁻¹, Matrix.transpose_transpose, hDinv_symm, Matrix.mul_assoc]
  have hSP : S = S * P := by
    have hR1P : R * (1 - P) = 0 := by
      dsimp only [R, P]; rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_pinv_mul_self, sub_self, Matrix.mul_zero]
    exact sub_eq_zero.mp (by
      simpa only [S, Matrix.mul_sub, Matrix.mul_one] using
        show Rᵀ * D⁻¹ * R * (1 - P) = 0 by rw [Matrix.mul_assoc, hR1P, Matrix.mul_zero])
  have hPS : P = P * S := by
    have hX1S : X * (1 - S) = 0 := by
      ext i j; have hv : (X * (1 - S)) *ᵥ Pi.single j 1 = 0 := by
        rw [← Matrix.mulVec_mulVec]; exact hker _ (by
          rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hRS, sub_self,
            Matrix.zero_mulVec])
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hv i
    exact sub_eq_zero.mp (by
      simpa only [P, Matrix.mul_sub, Matrix.mul_one] using
        show X.pinv * X * (1 - S) = 0 by rw [Matrix.mul_assoc, hX1S, Matrix.mul_zero])
  calc S = Sᵀ * Pᵀ := by rw [hS_symm, symm_pinv_mul, ← hSP]
    _ = P := by rw [← Matrix.transpose_mul, ← hPS, symm_pinv_mul]

/-- **Constant-rank `C^∞` smoothness of transform-domain slice pseudoinverses** without full-rank
assumptions: if `(A.starMPinv Q).starMOpNorm Q ≤ C` for all `Q ∈ Matrix.orthogonalGroup n₃ ℝ`,
then `M ↦ ((A.mode3Prod M).frontalSlice l).pinv` is `ContDiffOn ℝ ⊤` on
`orthRowScaleNeighborhood n₃` for every `l : n₃`. -/
theorem contDiffOn_pinv_frontalSlice_mode3Prod {n₁ p : ℕ} {n₃ : Type*} [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C)
    (l : n₃) :
    ContDiffOn ℝ ⊤ (fun M ↦ ((A.mode3Prod M).frontalSlice l).pinv)
      (orthRowScaleNeighborhood n₃) := by
  obtain ⟨C, hC_bound⟩ := hC
  let C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
  let B_F : ℝ := Real.sqrt 2 * (Real.sqrt ((min n₁ p : ℕ) : ℝ) * C₀) + 1
  have hB_pos : 0 < B_F := by positivity
  let Z : Matrix n₃ n₃ ℝ → Matrix (Fin n₁) (Fin p) ℝ := sliceMode3CLM A l
  have hZ_smooth : ContDiff ℝ ⊤ Z := (sliceMode3CLM A l).contDiff
  have hpinv_lt : ∀ M ∈ orthRowScaleNeighborhood n₃, ‖(Z M).pinv‖ < B_F := fun M hM ↦ by
    have hrow_gt : 1 / 2 < ∑ k : n₃, (M l k) ^ 2 := hM l
    let s : ℝ := Real.sqrt (∑ k : n₃, (M l k) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = ∑ k : n₃, (M l k) ^ 2 := Real.sq_sqrt (by linarith)
    have hu_unit : ∑ k : n₃, (s⁻¹ * M l k) ^ 2 = 1 := by
      have hsum : ∑ k : n₃, (s⁻¹ * M l k) ^ 2 = s⁻¹ ^ 2 * ∑ k : n₃, (M l k) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, ← hs_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne')]
    obtain ⟨Q, hQ_orth, hQl⟩ := exists_mem_orthogonalGroup_row_eq l hu_unit
    have hZM_eq : Z M = s • Z Q := by
      ext i j; simp only [Z, sliceMode3CLM_apply, frontalSlice_apply, mode3Prod_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, congr_fun hQl k, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    have hZQ_le : ‖(Z Q).pinv‖ ≤ Real.sqrt ((min n₁ p : ℕ) : ℝ) * C₀ :=
      norm_pinv_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le (mem_orth_det hQ_orth)
        ((hC_bound Q hQ_orth).trans (le_max_left C 0)) l
    have hsinv_le : s⁻¹ ≤ Real.sqrt 2 := by
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg 2)).mp ?_
      rw [Real.sq_sqrt (by positivity), inv_pow, hs_sq, inv_le_iff_one_le_mul₀' (by linarith)]
      linarith
    have hle : ‖(Z M).pinv‖ ≤ Real.sqrt 2 * (Real.sqrt ((min n₁ p : ℕ) : ℝ) * C₀) := by
      rw [hZM_eq, pinv_smul_real hs_pos.ne', norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      exact mul_le_mul hsinv_le hZQ_le (norm_nonneg _) (Real.sqrt_nonneg 2)
    dsimp only [B_F]; linarith
  intro M₀ hM₀; refine ContDiffAt.contDiffWithinAt ?_
  let Z₀ := Z M₀; let Q₀ := Z₀ * Z₀.pinv
  let R_fn := fun M ↦ Q₀ * Z M
  let D_fn := fun M ↦ R_fn M * (R_fn M)ᵀ + (1 - Q₀)
  let S_fn := fun M ↦ (R_fn M)ᵀ * (D_fn M)⁻¹ * R_fn M
  let B_fn := fun M ↦ (Z M)ᵀ * Z M + (1 - S_fn M)
  let F_fn := fun M ↦ (B_fn M)⁻¹ * (Z M)ᵀ
  have hR_at : ContDiffAt ℝ ⊤ R_fn M₀ :=
    contDiffAt_matrix_mul contDiffAt_const hZ_smooth.contDiffAt
  have hD_at : ContDiffAt ℝ ⊤ D_fn M₀ :=
    (contDiffAt_matrix_mul hR_at (contDiffAt_matrix_transpose hR_at)).add contDiffAt_const
  have hM₀_near := rowProj_eq_near_pinv_bound hB_pos (hpinv_lt M₀ hM₀) (hpinv_lt M₀ hM₀)
    (by rw [sub_self, norm_zero]; positivity)
  have hS_at : ContDiffAt ℝ ⊤ S_fn M₀ :=
    contDiffAt_matrix_mul (contDiffAt_matrix_mul (contDiffAt_matrix_transpose hR_at)
      ((contDiffAt_matrix_inv hM₀_near.1).comp M₀ hD_at)) hR_at
  have hB_at : ContDiffAt ℝ ⊤ B_fn M₀ :=
    (contDiffAt_matrix_mul (contDiffAt_matrix_transpose hZ_smooth.contDiffAt)
      hZ_smooth.contDiffAt).add (contDiffAt_const.sub hS_at)
  have hBM₀_unit : IsUnit (B_fn M₀).det := by
    dsimp only [B_fn, S_fn, D_fn, R_fn, Q₀]; rw [hM₀_near.2]
    exact isUnit_det_gram_add_compl_pinv Z₀
  have hF_at : ContDiffAt ℝ ⊤ F_fn M₀ :=
    contDiffAt_matrix_mul ((contDiffAt_matrix_inv hBM₀_unit).comp M₀ hB_at)
      (contDiffAt_matrix_transpose hZ_smooth.contDiffAt)
  have hU_open : IsOpen (orthRowScaleNeighborhood n₃ ∩ { M | ‖Z M - Z₀‖ < B_F⁻¹ }) :=
    (isOpen_orthRowScaleNeighborhood n₃).inter
      (isOpen_lt (hZ_smooth.continuous.sub continuous_const).norm continuous_const)
  have hM₀_mem : M₀ ∈ orthRowScaleNeighborhood n₃ ∩ { M | ‖Z M - Z₀‖ < B_F⁻¹ } :=
    ⟨hM₀, by change ‖Z M₀ - Z M₀‖ < B_F⁻¹; rw [sub_self, norm_zero]; positivity⟩
  refine hF_at.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hM₀_mem] with M ⟨hM_in, hM_dist⟩
  have hnear := rowProj_eq_near_pinv_bound hB_pos (hpinv_lt M hM_in) (hpinv_lt M₀ hM₀) hM_dist.le
  dsimp only [F_fn, B_fn, S_fn, D_fn, R_fn, Q₀]
  rw [hnear.2, ← pinv_eq_inv_gram_add_compl_mul_transpose (Z M)]; rfl

private lemma tubal_sum_apply {ι m₁ m₂ m₃ : Type*} (s : Finset ι)
    (g : ι → TubalArray m₁ m₂ m₃ ℝ) (i : m₁) (j : m₂) (l : m₃) :
    (∑ x ∈ s, g x) i j l = ∑ x ∈ s, g x i j l := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg _ ih

private lemma contDiffAt_tubalArray_of_entries {E m₁ m₂ m₃ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m₁] [Fintype m₂] [Fintype m₃]
    {F : E → TubalArray m₁ m₂ m₃ ℝ} {x : E}
    (h : ∀ i j l, ContDiffAt ℝ ⊤ (fun y ↦ F y i j l) x) : ContDiffAt ℝ ⊤ F x := by
  classical
  have hsum : F = fun y ↦ ∑ i : m₁, ∑ j : m₂, ∑ l : m₃, F y i j l •
      TubalArray.of fun r s t ↦ if r = i then if s = j then if t = l then (1 : ℝ) else 0
        else 0 else 0 := by
    ext y a b c
    rw [tubal_sum_apply]
    simp [tubal_sum_apply, TubalArray.of_apply, show ∀ (r : ℝ) (T : TubalArray m₁ m₂ m₃ ℝ) i' j' l',
      (r • T) i' j' l' = r * T i' j' l' from fun _ _ _ _ _ ↦ rfl, mul_ite, eq_comm]
  rw [hsum]
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun l _ ↦
    (h i j l).smul contDiffAt_const

private lemma contDiffAt_starMOrth_of_slices {q₁ p q₂ n₃ : Type*} [Fintype q₁] [Fintype p]
    [Fintype q₂] [Fintype n₃] (B : TubalArray q₁ q₂ n₃ ℝ)
    {H : Matrix n₃ n₃ ℝ → n₃ → Matrix p q₁ ℝ} {M₀ : Matrix n₃ n₃ ℝ}
    (hH : ∀ l : n₃, ContDiffAt ℝ ⊤ (fun M ↦ H M l) M₀) :
    ContDiffAt ℝ ⊤ (fun M ↦ (ofFrontalSlices (H M)).mode3Prod Mᵀ) M₀ ∧
      ContDiffAt ℝ ⊤ (fun M ↦ ((ofFrontalSlices (H M)).mode3Prod Mᵀ).starMOrth B M) M₀ := by
  have hHij : ∀ l i j, ContDiffAt ℝ ⊤ (fun M ↦ H M l i j) M₀ := fun l i j ↦
    (matrixEntryCLM i j).contDiff.contDiffAt.comp M₀ (hH l)
  have hM : ∀ a b, ContDiffAt ℝ ⊤ (fun M : Matrix n₃ n₃ ℝ ↦ M a b) M₀ := fun a b ↦
    (matrixEntryCLM a b).contDiff.contDiffAt
  have hP_ent : ∀ i j k, ContDiffAt ℝ ⊤
      (fun M ↦ ((ofFrontalSlices (H M)).mode3Prod Mᵀ) i j k) M₀ := fun i j k ↦ by
    simp only [mode3Prod_apply, Matrix.transpose_apply, ofFrontalSlices_apply]
    exact ContDiffAt.sum fun l _ ↦ (hM l k).mul (hHij l i j)
  refine ⟨contDiffAt_tubalArray_of_entries hP_ent, contDiffAt_tubalArray_of_entries fun i j k ↦ ?_⟩
  simp only [starMOrth_def, mode3Prod_apply, facewiseProd_apply, Matrix.transpose_apply]
  exact ContDiffAt.sum fun l _ ↦ (hM l k).mul (ContDiffAt.sum fun r _ ↦
    (ContDiffAt.sum fun s _ ↦ (hM l s).mul (hP_ent i r s)).mul
      (ContDiffAt.sum fun t _ ↦ (hM l t).mul contDiffAt_const))

/-- Under a uniform `⋆_M`-pseudoinverse operator-norm bound on `Matrix.orthogonalGroup n₃ ℝ`, the
ambient `Mᵀ`-pullback pseudoinverse
`M ↦ (ofFrontalSlices fun l ↦ ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod Mᵀ` is
`ContDiffOn ℝ ⊤` on `orthRowScaleNeighborhood n₃`. -/
theorem contDiffOn_ofFrontalSlices_pinv_mode3Prod {n₁ p : ℕ} {n₃ : Type*} [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ContDiffOn ℝ ⊤
      (fun M ↦ (ofFrontalSlices fun l ↦ ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod Mᵀ)
      (orthRowScaleNeighborhood n₃) := fun _ hM₀ ↦
  (contDiffAt_starMOrth_of_slices (0 : TubalArray (Fin n₁) (Fin 1) n₃ ℝ) fun l ↦
    (contDiffOn_pinv_frontalSlice_mode3Prod A hC l).contDiffAt
      ((isOpen_orthRowScaleNeighborhood n₃).mem_nhds hM₀)).1.contDiffWithinAt

/-- Under a uniform `⋆_M`-pseudoinverse operator-norm bound on `Matrix.orthogonalGroup n₃ ℝ`, the
ambient `t`-linear regression solution map
`M ↦ ((ofFrontalSlices fun l ↦ ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod Mᵀ).starMOrth B M`
is `ContDiffOn ℝ ⊤` on `orthRowScaleNeighborhood n₃`. -/
theorem contDiffOn_starMOrth_pinv_mode3Prod {n₁ p : ℕ} {n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    (hC : ∃ C : ℝ, ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C) :
    ContDiffOn ℝ ⊤
      (fun M ↦ ((ofFrontalSlices fun l ↦
        ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod Mᵀ).starMOrth B M)
      (orthRowScaleNeighborhood n₃) := fun _ hM₀ ↦
  (contDiffAt_starMOrth_of_slices B fun l ↦
    (contDiffOn_pinv_frontalSlice_mode3Prod A hC l).contDiffAt
      ((isOpen_orthRowScaleNeighborhood n₃).mem_nhds hM₀)).2.contDiffWithinAt

end SmoothPseudoinverse

/-! ### 3. Golub–Pereyra Pseudoinverse Fréchet Derivative & Unconditional Uniform Bound -/

section GolubPereyra

private lemma fderiv_matrix_mul_apply {E α β γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite α] [Fintype β] [Finite γ] {F : E → Matrix α β ℝ} {G : E → Matrix β γ ℝ}
    {F' : E →L[ℝ] Matrix α β ℝ} {G' : E →L[ℝ] Matrix β γ ℝ} {x : E}
    (hF : HasFDerivAt F F' x) (hG : HasFDerivAt G G' x) :
    ∃ H' : E →L[ℝ] Matrix α γ ℝ, HasFDerivAt (fun y ↦ F y * G y) H' x ∧
      ∀ v : E, H' v = F' v * G x + F x * G' v := by
  cases nonempty_fintype α; cases nonempty_fintype γ
  have hcomp :=
    ((isBoundedBilinearMap_matrixMul (α := α) (β := β) (γ := γ)).hasFDerivAt (F x, G x)).comp x
      (hF.prodMk hG)
  refine ⟨_, hcomp, fun v ↦ ?_⟩
  change F x * G' v + F' v * G x = F' v * G x + F x * G' v
  exact add_comm _ _

/-- **Golub–Pereyra Fréchet derivative formula**: if both `Z : E → Matrix α β ℝ` and
`y ↦ (Z y).pinv` are Fréchet differentiable at `x`, then the directional derivative of
`y ↦ (Z y).pinv` equals `-Z^† dZ Z^† + Z^† (Z^†)ᵀ dZᵀ (1 - Z Z^†) + (1 - Z^† Z) dZᵀ (Z^†)ᵀ Z^†`. -/
theorem hasFDerivAt_pinv_eq_golubPereyra {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {Z : E → Matrix α β ℝ} {Z' : E →L[ℝ] Matrix α β ℝ}
    {G' : E →L[ℝ] Matrix β α ℝ} {x : E}
    (hZ : HasFDerivAt Z Z' x) (hG : HasFDerivAt (fun y ↦ (Z y).pinv) G' x) (v : E) :
    G' v = -(Z x).pinv * Z' v * (Z x).pinv +
      (Z x).pinv * ((Z x).pinv)ᵀ * (Z' v)ᵀ * (1 - Z x * (Z x).pinv) +
      (1 - (Z x).pinv * Z x) * (Z' v)ᵀ * ((Z x).pinv)ᵀ * (Z x).pinv := by
  let G : E → Matrix β α ℝ := fun y ↦ (Z y).pinv
  let Z₀ := Z x; let G₀ := G x; let P := G₀ * Z₀; let Q := Z₀ * G₀
  let dZ := Z' v; let dG := G' v
  obtain ⟨Q', hQ_fd, hQ_app⟩ := fderiv_matrix_mul_apply hZ hG
  obtain ⟨P', hP_fd, hP_app⟩ := fderiv_matrix_mul_apply hG hZ
  obtain ⟨M1', hM1_fd, hM1_app⟩ := fderiv_matrix_mul_apply hQ_fd hZ
  obtain ⟨M2a', hM2a_fd, hM2a_app⟩ := fderiv_matrix_mul_apply hP_fd hG
  obtain ⟨M2b', hM2b_fd, hM2b_app⟩ := fderiv_matrix_mul_apply hG hQ_fd
  have hdQ_symm : (dZ * G₀ + Z₀ * dG)ᵀ = dZ * G₀ + Z₀ * dG := by
    have hu := (((matrixTransposeCLM' α α).hasFDerivAt.comp x hQ_fd).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y ↦ (symm_mul_pinv (Z y)).symm))).unique hQ_fd
    have huv := DFunLike.congr_fun hu v; change (Q' v)ᵀ = Q' v at huv; rwa [hQ_app] at huv
  have hdP_symm : (dG * Z₀ + G₀ * dZ)ᵀ = dG * Z₀ + G₀ * dZ := by
    have hu := (((matrixTransposeCLM' β β).hasFDerivAt.comp x hP_fd).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y ↦ (symm_pinv_mul (Z y)).symm))).unique hP_fd
    have huv := DFunLike.congr_fun hu v; change (P' v)ᵀ = P' v at huv; rwa [hP_app] at huv
  have hd1 : (dZ * G₀ + Z₀ * dG) * Z₀ + Q * dZ = dZ := by
    have hu := (hM1_fd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq
      (funext fun y ↦ (Matrix.mul_pinv_mul_self (Z y)).symm))).unique hZ
    simpa only [hM1_app, hQ_app] using DFunLike.congr_fun hu v
  have hd2a : (dG * Z₀ + G₀ * dZ) * G₀ + P * dG = dG := by
    have hu := (hM2a_fd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq
      (funext fun y ↦ (Matrix.pinv_mul_self_mul_pinv (Z y)).symm))).unique hG
    simpa only [hM2a_app, hP_app] using DFunLike.congr_fun hu v
  have hd2b : dG * Q + G₀ * (dZ * G₀ + Z₀ * dG) = dG := by
    have h2b_eq : G = fun y ↦ G y * (Z y * G y) :=
      funext fun y ↦ by dsimp only [G]; rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
    simpa only [hM2b_app, hQ_app] using DFunLike.congr_fun
      ((hM2b_fd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq h2b_eq)).unique hG) v
  have hPG₀ : P * G₀ = G₀ := Matrix.pinv_mul_self_mul_pinv Z₀
  have hG₀Q : G₀ * Q = G₀ := by
    dsimp only [Q, G₀]; rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have hterm1 : P * dG * Q = -(G₀ * dZ * G₀) := by
    have hmul := congrArg (fun M ↦ G₀ * M * G₀) hd1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      show G₀ * (dZ * G₀ * Z₀) * G₀ = G₀ * dZ * (P * G₀) by dsimp [P]; simp only [Matrix.mul_assoc],
      hPG₀, show G₀ * (Z₀ * dG * Z₀) * G₀ = P * dG * Q by
        dsimp [P, Q]; simp only [Matrix.mul_assoc],
      show G₀ * (Q * dZ) * G₀ = (G₀ * Q) * dZ * G₀ by simp only [Matrix.mul_assoc], hG₀Q] at hmul
    exact eq_neg_of_add_eq_zero_left (add_right_cancel (by
      calc (P * dG * Q + G₀ * dZ * G₀) + G₀ * dZ * G₀
          = G₀ * dZ * G₀ + P * dG * Q + G₀ * dZ * G₀ := by abel
        _ = 0 + G₀ * dZ * G₀ := by rw [hmul, zero_add]))
  have h1PP : (1 - P) * P = 0 := by
    dsimp only [P]; rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.pinv_mul_self_mul_pinv, sub_self]
  have h1PZ₀T : (1 - P) * Z₀ᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, show P * Z₀ᵀ = Z₀ᵀ by
      dsimp only [P, G₀, Z₀]; rw [← symm_pinv_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_pinv_mul_self], sub_self]
  have hterm3 : (1 - P) * dG = (1 - P) * dZᵀ * G₀ᵀ * G₀ := by
    have hmul := congrArg (fun M ↦ (1 - P) * M) hd2a.symm
    rw [Matrix.mul_add, ← Matrix.mul_assoc (1 - P) P dG, h1PP, Matrix.zero_mul, add_zero,
      ← hdP_symm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul] at hmul
    calc (1 - P) * dG = ((1 - P) * Z₀ᵀ) * dGᵀ * G₀ + (1 - P) * dZᵀ * G₀ᵀ * G₀ := by
            rw [hmul, Matrix.add_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = (1 - P) * dZᵀ * G₀ᵀ * G₀ := by rw [h1PZ₀T, Matrix.zero_mul, Matrix.zero_mul, zero_add]
  have hQ1Q : Q * (1 - Q) = 0 := by
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_pinv_mul_self, sub_self]
  have hZ₀T1Q : Z₀ᵀ * (1 - Q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, show Z₀ᵀ * Q = Z₀ᵀ by
      dsimp only [Q, G₀, Z₀]; rw [← symm_mul_pinv, ← Matrix.transpose_mul,
        Matrix.mul_pinv_mul_self], sub_self]
  have hterm2 : P * dG * (1 - Q) = G₀ * G₀ᵀ * dZᵀ * (1 - Q) := by
    have hmul := congrArg (fun M ↦ P * M * (1 - Q)) hd2b.symm
    rw [Matrix.mul_add, Matrix.add_mul, show P * (dG * Q) * (1 - Q) = P * dG * (Q * (1 - Q)) by
      simp only [Matrix.mul_assoc], hQ1Q, Matrix.mul_zero, zero_add, ← Matrix.mul_assoc P G₀,
      hPG₀, ← hdQ_symm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul] at hmul
    calc P * dG * (1 - Q) = G₀ * G₀ᵀ * dZᵀ * (1 - Q) + G₀ * dGᵀ * (Z₀ᵀ * (1 - Q)) := by
            rw [hmul, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = G₀ * G₀ᵀ * dZᵀ * (1 - Q) := by rw [hZ₀T1Q, Matrix.mul_zero, add_zero]
  calc dG = P * dG * Q + P * dG * (1 - Q) + (1 - P) * dG := by
          rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
            add_sub_cancel]
    _ = _ := by
          rw [hterm1, hterm2, hterm3]; dsimp only [G, G₀, Z₀, dZ, P, Q]
          rw [Matrix.neg_mul, Matrix.neg_mul]

private lemma frobenius_norm_mul_compl_symm_idem_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (X : Matrix α β ℝ) {P_mat : Matrix β β ℝ} (hP_symm : P_matᵀ = P_mat)
    (hP_idem : P_mat * P_mat = P_mat) : ‖X * (1 - P_mat)‖ ≤ ‖X‖ := by
  have horth : ⟪X * P_mat, X * (1 - P_mat)⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hP_symm,
      show P_mat * Xᵀ * (X * (1 - P_mat)) = (P_mat * Xᵀ * X) * (1 - P_mat) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm (P_mat * Xᵀ * X) (1 - P_mat),
      show (1 - P_mat) * (P_mat * Xᵀ * X) = 0 by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hP_idem,
          sub_self, Matrix.zero_mul, Matrix.zero_mul], Matrix.trace_zero]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ‖X‖ ^ 2 = ‖X * P_mat‖ ^ 2 + ‖X * (1 - P_mat)‖ ^ 2 := by
    conv_lhs => rw [show X = X * P_mat + X * (1 - P_mat) by
      rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖X * P_mat‖]

private lemma frobenius_norm_compl_symm_idem_mul_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {P_mat : Matrix α α ℝ} (hP_symm : P_matᵀ = P_mat)
    (hP_idem : P_mat * P_mat = P_mat) (X : Matrix α β ℝ) : ‖(1 - P_mat) * X‖ ≤ ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose ((1 - P_mat) * X), Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_one, hP_symm, ← Matrix.frobenius_norm_transpose X]
  exact frobenius_norm_mul_compl_symm_idem_le Xᵀ hP_symm hP_idem

/-- **Unconditional `M`-independent Frobenius norm bound on slice pseudoinverse derivatives**:
if `(A.starMPinv Q).starMOpNorm Q ≤ C` for all `Q ∈ Matrix.orthogonalGroup n₃ ℝ`, then for every
`M ∈ Matrix.orthogonalGroup n₃ ℝ`, `l : n₃`, and perturbation `δM : Matrix n₃ n₃ ℝ`,
`‖fderiv ℝ (fun M' ↦ ((A.mode3Prod M').frontalSlice l).pinv) M δM‖ ≤
  3 * min n₁ p * C ^ 2 * ‖A‖ * ‖δM‖`. -/
theorem norm_fderiv_pinv_frontalSlice_mode3Prod_le {n₁ p : ℕ} {n₃ : Type*} [Fintype n₃]
    [DecidableEq n₃] (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) {C : ℝ}
    (hC : ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, (A.starMPinv Q).starMOpNorm Q ≤ C)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (l : n₃)
    (δM : Matrix n₃ n₃ ℝ) :
    ‖fderiv ℝ (fun M' ↦ ((A.mode3Prod M').frontalSlice l).pinv) M δM‖ ≤
      3 * ((min n₁ p : ℕ) : ℝ) * C ^ 2 * ‖A‖ * ‖δM‖ := by
  have hC_nn : 0 ≤ C := starMOpNorm_nonneg.trans (hC M hM)
  have hdiff : DifferentiableAt ℝ (fun M' ↦ ((A.mode3Prod M').frontalSlice l).pinv) M :=
    ((contDiffOn_pinv_frontalSlice_mode3Prod A ⟨C, hC⟩ l).contDiffAt
      ((isOpen_orthRowScaleNeighborhood n₃).mem_nhds
        (orthogonalGroup_subset_orthRowScaleNeighborhood n₃ hM))).differentiableAt (by decide)
  have hGP := hasFDerivAt_pinv_eq_golubPereyra (sliceMode3CLM A l).hasFDerivAt hdiff.hasFDerivAt δM
  let Z₀ := sliceMode3CLM A l M; let G₀ := Z₀.pinv; let dZ := sliceMode3CLM A l δM
  have hG₀_le : ‖G₀‖ ≤ Real.sqrt ((min n₁ p : ℕ) : ℝ) * C :=
    norm_pinv_frontalSlice_mode3Prod_le_of_starMOpNorm_starMPinv_le (mem_orth_det hM) (hC M hM) l
  have hG₀_sq : ‖G₀‖ * ‖G₀‖ ≤ ((min n₁ p : ℕ) : ℝ) * C ^ 2 := by
    calc ‖G₀‖ * ‖G₀‖ ≤ (Real.sqrt ((min n₁ p : ℕ) : ℝ) * C) ^ 2 := by
            rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hG₀_le 2
      _ = ((min n₁ p : ℕ) : ℝ) * C ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hdZ_le : ‖dZ‖ ≤ ‖A‖ * ‖δM‖ := (norm_frontalSlice_le (A.mode3Prod δM) l).trans
    ((TubalArray.norm_mode3Prod_le A δM).trans_eq (mul_comm _ _))
  have hQ_idem : (Z₀ * G₀) * (Z₀ * G₀) = Z₀ * G₀ := by
    dsimp only [G₀]; rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hP_idem : (G₀ * Z₀) * (G₀ * Z₀) = G₀ * Z₀ := by
    dsimp only [G₀]; rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have ht1 : ‖-G₀ * dZ * G₀‖ ≤ ((min n₁ p : ℕ) : ℝ) * C ^ 2 * ‖dZ‖ := by
    rw [Matrix.neg_mul, Matrix.neg_mul, norm_neg]
    exact (Matrix.frobenius_norm_mul _ _).trans
      ((mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)).trans
        (by calc (‖G₀‖ * ‖dZ‖) * ‖G₀‖ = (‖G₀‖ * ‖G₀‖) * ‖dZ‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hG₀_sq (norm_nonneg _)))
  have ht2 : ‖G₀ * G₀ᵀ * dZᵀ * (1 - Z₀ * G₀)‖ ≤ ((min n₁ p : ℕ) : ℝ) * C ^ 2 * ‖dZ‖ :=
    (frobenius_norm_mul_compl_symm_idem_le _ (symm_mul_pinv Z₀) hQ_idem).trans
      ((Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)).trans
          (by rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
              exact mul_le_mul_of_nonneg_right hG₀_sq (norm_nonneg _))))
  have ht3 : ‖(1 - G₀ * Z₀) * dZᵀ * G₀ᵀ * G₀‖ ≤ ((min n₁ p : ℕ) : ℝ) * C ^ 2 * ‖dZ‖ := by
    rw [show (1 - G₀ * Z₀) * dZᵀ * G₀ᵀ * G₀ = (1 - G₀ * Z₀) * (dZᵀ * G₀ᵀ * G₀) by
      simp only [Matrix.mul_assoc]]
    exact (frobenius_norm_compl_symm_idem_mul_le (symm_pinv_mul Z₀) hP_idem _).trans
      ((Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)).trans
          (by rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
              calc (‖dZ‖ * ‖G₀‖) * ‖G₀‖ = (‖G₀‖ * ‖G₀‖) * ‖dZ‖ := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hG₀_sq (norm_nonneg _))))
  erw [hGP]
  have hsum_dZ : ‖-G₀ * dZ * G₀ + G₀ * G₀ᵀ * dZᵀ * (1 - Z₀ * G₀) +
      (1 - G₀ * Z₀) * dZᵀ * G₀ᵀ * G₀‖ ≤ 3 * ((min n₁ p : ℕ) : ℝ) * C ^ 2 * ‖dZ‖ := by
    linarith [norm_add_le (-G₀ * dZ * G₀ + G₀ * G₀ᵀ * dZᵀ * (1 - Z₀ * G₀))
      ((1 - G₀ * Z₀) * dZᵀ * G₀ᵀ * G₀),
      norm_add_le (-G₀ * dZ * G₀) (G₀ * G₀ᵀ * dZᵀ * (1 - Z₀ * G₀))]
  exact hsum_dZ.trans ((mul_le_mul_of_nonneg_left hdZ_le (by positivity)).trans_eq (by ring))

end GolubPereyra

/-! ### 4. Rank-Deficient `1 × 2 × 2` Counterexample to `lem:gradX` -/

/-- Rank-deficient `1 × 2 × 2` tensor `A` with frontal slices `[1, 0]` and `[0, 1]`, whose
transform slices under any `Q ∈ O_2` are unit row vectors of singular value `1`. -/
def gradXCounterexampleA : TubalArray (Fin 1) (Fin 2) (Fin 2) ℝ :=
  TubalArray.of fun _ j k ↦ if j = k then 1 else 0

theorem gradXCounterexampleA_def :
    gradXCounterexampleA = TubalArray.of fun _ j k ↦ if j = k then 1 else 0 := by rfl

/-- Right-hand side `1 × 1 × 2` tensor `B` with frontal slices `[1]` and `[0]`. -/
def gradXCounterexampleB : TubalArray (Fin 1) (Fin 1) (Fin 2) ℝ :=
  TubalArray.of fun _ _ k ↦ if k = 0 then 1 else 0

theorem gradXCounterexampleB_def :
    gradXCounterexampleB = TubalArray.of fun _ _ k ↦ if k = 0 then 1 else 0 := by rfl

private lemma pinv_frontalSlice_gradXCounterexampleA {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (l : Fin 2) :
    ((gradXCounterexampleA.mode3Prod Q).frontalSlice l).pinv =
      ((gradXCounterexampleA.mode3Prod Q).frontalSlice l)ᵀ := by
  let Z := (gradXCounterexampleA.mode3Prod Q).frontalSlice l
  have hZ_entry : ∀ j : Fin 2, Z 0 j = Q l j := fun j ↦ by
    fin_cases j <;> simp [Z, gradXCounterexampleA, frontalSlice_apply, mode3Prod_apply]
  have hZZT : Z * Zᵀ = 1 := by
    ext a b; fin_cases a; fin_cases b
    have hrow := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ) l) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hZ_entry] using hrow
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  simp only [Matrix.isMoorePenroseInverse_iff, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨by rw [hZZT, Matrix.one_mul], by rw [Matrix.mul_assoc, hZZT, Matrix.mul_one],
    by rw [hZZT, Matrix.transpose_one], by rw [Matrix.transpose_mul, Matrix.transpose_transpose]⟩

/-- For every `Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ`, `gradXCounterexampleA` has
`gradXCounterexampleA.starMPinv Q = gradXCounterexampleA.transpose`, uniform operator-norm bound
`(gradXCounterexampleA.starMPinv Q).starMOpNorm Q ≤ 1`, and rank deficiency
`gradXCounterexampleA.implicitRank Q ≤ 2 < 4`. -/
theorem starMOpNorm_starMPinv_gradXCounterexampleA_le {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    gradXCounterexampleA.starMPinv Q = gradXCounterexampleA.transpose ∧
      (gradXCounterexampleA.starMPinv Q).starMOpNorm Q ≤ 1 ∧
      gradXCounterexampleA.implicitRank Q ≤ 2 := by
  have hQdet := mem_orth_det hQ
  have hpinv_eq : gradXCounterexampleA.starMPinv Q = gradXCounterexampleA.transpose := by
    rw [← mode3Prod_inj hQdet]; refine ext_frontalSlice fun l ↦ ?_
    rw [frontalSlice_mode3Prod_starMPinv _ hQdet l, pinv_frontalSlice_gradXCounterexampleA hQ l,
      ← transpose_mode3Prod, frontalSlice_transpose]
  refine ⟨hpinv_eq, (starMOpNorm_le_iff zero_le_one).mpr fun l ↦ ?_,
    (implicitRank_le_card_mul_min gradXCounterexampleA Q).trans (by decide)⟩
  let ZT := ((gradXCounterexampleA.mode3Prod Q).frontalSlice l)ᵀ
  rw [frontalSlice_mode3Prod_starMPinv _ hQdet l, pinv_frontalSlice_gradXCounterexampleA hQ l]
  have hZT_norm : ‖ZT‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_one]
    have hrow := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ) l) l
    rw [show ZT 0 0 = Q l 0 by simp [ZT, gradXCounterexampleA, frontalSlice_apply, mode3Prod_apply],
      show ZT 1 0 = Q l 1 by simp [ZT, gradXCounterexampleA, frontalSlice_apply, mode3Prod_apply]]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using hrow
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hlhs : ‖ZT.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
      dotProduct (ZT *ᵥ v.ofLp) (ZT *ᵥ v.ofLp) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs, sq, abs_mul_abs_self]; rfl
  have hrhs : ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
    rw [PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs, sq, abs_mul_abs_self]; rfl
  rw [hlhs, hrhs]
  simpa only [hZT_norm, one_mul] using dotProduct_mulVec_self_le_frobenius ZT v.ofLp

/-- Explicit formula and nonzero initial velocity `-1` of entry `(0, 0, 1)` of
`tensorVec (tLinRegSol gradXCounterexampleA gradXCounterexampleB (rot2D θ))` at `θ = 0`. -/
theorem tLinRegSol_gradXCounterexample_rot2D :
    (∀ θ : ℝ, tensorVec (tLinRegSol gradXCounterexampleA gradXCounterexampleB (rot2D θ))
        (0, 0, 1) = -Real.cos θ ^ 2 * Real.sin θ + Real.sin θ ^ 2 * Real.cos θ) ∧
      deriv (fun θ ↦ tensorVec (tLinRegSol gradXCounterexampleA gradXCounterexampleB (rot2D θ))) 0
        (0, 0, 1) = -1 := by
  have hsol : ∀ θ : ℝ, tLinRegSol gradXCounterexampleA gradXCounterexampleB (rot2D θ) =
      gradXCounterexampleA.transpose.starMOrth gradXCounterexampleB (rot2D θ) := fun θ ↦ by
    have hQ := rot2D_mem_orthogonalGroup θ
    rw [tLinRegSol_def, (starMOpNorm_starMPinv_gradXCounterexampleA_le hQ).1,
      starM_eq_starMOrth _ _ hQ]
  have hentry : ∀ θ : ℝ,
      tensorVec (tLinRegSol gradXCounterexampleA gradXCounterexampleB (rot2D θ)) (0, 0, 1) =
        -Real.cos θ ^ 2 * Real.sin θ + Real.sin θ ^ 2 * Real.cos θ := fun θ ↦ by
    rw [hsol θ]
    simp only [tensorVec_apply, starMOrth_def, mode3Prod_apply, facewiseProd_apply,
      TubalArray.transpose_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      gradXCounterexampleA, gradXCounterexampleB, TubalArray.of_apply, rot2D_def]
    norm_num; ring
  refine ⟨hentry, ?_⟩
  let f : ℝ → Fin 2 × Fin 1 × Fin 2 → ℝ :=
    fun θ ↦ tensorVec (tLinRegSol gradXCounterexampleA gradXCounterexampleB (rot2D θ))
  have hrot_entry : ∀ i j : Fin 2, DifferentiableAt ℝ (fun θ ↦ rot2D θ i j) 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [rot2D_def, Matrix.of_apply]
    · exact Real.differentiableAt_cos
    · exact Real.differentiableAt_sin.neg
    · exact Real.differentiableAt_sin
    · exact Real.differentiableAt_cos
  have hf_diff : DifferentiableAt ℝ f 0 := differentiableAt_pi.mpr fun p ↦ by
    have hp_eq : (fun θ ↦ f θ p) = fun θ ↦
        (gradXCounterexampleA.transpose.starMOrth gradXCounterexampleB (rot2D θ))
          p.2.2 p.2.1 p.1 := funext fun θ ↦ by dsimp only [f]; rw [hsol θ]; rfl
    rw [hp_eq]
    simp only [starMOrth_def, mode3Prod_apply, facewiseProd_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
    have hterm : ∀ l : Fin 2, DifferentiableAt ℝ (fun θ ↦
        rot2D θ l p.1 * ((rot2D θ l 0 * gradXCounterexampleA.transpose p.2.2 0 0 +
          rot2D θ l 1 * gradXCounterexampleA.transpose p.2.2 0 1) *
          (rot2D θ l 0 * gradXCounterexampleB 0 p.2.1 0 +
            rot2D θ l 1 * gradXCounterexampleB 0 p.2.1 1))) 0 := fun l ↦
      (hrot_entry l p.1).fun_mul
        ((((hrot_entry l 0).fun_mul (differentiableAt_const _)).fun_add
          ((hrot_entry l 1).fun_mul (differentiableAt_const _))).fun_mul
          (((hrot_entry l 0).fun_mul (differentiableAt_const _)).fun_add
            ((hrot_entry l 1).fun_mul (differentiableAt_const _))))
    exact (hterm 0).fun_add (hterm 1)
  have h001 : HasDerivAt (fun θ ↦ f θ (0, 0, 1)) (-1) 0 := (funext hentry) ▸
    ((((Real.hasDerivAt_cos 0).pow 2).neg.mul (Real.hasDerivAt_sin 0)).add
      (((Real.hasDerivAt_sin 0).pow 2).mul (Real.hasDerivAt_cos 0))).congr_deriv (by simp)
  exact (hasDerivAt_pi.mp hf_diff.hasDerivAt (0, 0, 1)).unique h001

/-- **Rank-deficient `1 × 2 × 2` counterexample without full column rank**: at `M = 1 = rot2D 0`,
column `(0, 0, 1)` of `J_5(Aᵀ ⋆_1 A, 1)` vanishes on `(gradXCounterexampleA, gradXCounterexampleB)`,
so row `(0, 0, 1)` of `J_5(Aᵀ ⋆_1 A, 1)^†` vanishes and no left-multiplied expression
`J_5(Aᵀ ⋆_1 A, 1)^† * R_mat *ᵥ v` can equal the true derivative of `tensorVec (tLinRegSol A B)`
along `rot2D θ` at `θ = 0`. -/
theorem pinv_starMVecJac₅_gradXCounterexample_ne_deriv
    (R_mat : Matrix (Fin 2 × Fin 1 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (v : Fin 2 × Fin 2 → ℝ) :
    ((starMVecJac₅ (n₂ := Fin 1)
        (gradXCounterexampleA.transpose.starM gradXCounterexampleA 1) 1).pinv * R_mat) *ᵥ v ≠
      deriv (fun θ ↦ tensorVec (tLinRegSol gradXCounterexampleA gradXCounterexampleB (rot2D θ)))
        0 := by
  let G₁ := gradXCounterexampleA.transpose.starM gradXCounterexampleA 1
  let J₅ := starMVecJac₅ (n₂ := Fin 1) G₁ 1
  let c₀ : Fin 2 × Fin 1 × Fin 2 := (0, 0, 1)
  have hcol0 : ∀ r : Fin 2 × Fin 1 × Fin 2, J₅ r c₀ = 0 := fun r ↦ by
    let E : TubalArray (Fin 2) (Fin 1) (Fin 2) ℝ :=
      (tensorVecLinearEquiv ℝ (Fin 2) (Fin 1) (Fin 2)).symm (Pi.single c₀ 1)
    have hE : tensorVec E = Pi.single c₀ 1 :=
      (tensorVecLinearEquiv ℝ (Fin 2) (Fin 1) (Fin 2)).apply_symm_apply _
    have hmul : J₅ *ᵥ Pi.single c₀ 1 = tensorVec (G₁.starMOrth E 1) := by
      dsimp only [J₅]; rw [← hE, ← tensorVec_starMOrth_eq_starMVecJac₅_mulVec]
    have hval := congr_fun hmul r
    rw [show (J₅ *ᵥ Pi.single c₀ 1) r = J₅ r c₀ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]] at hval
    rw [hval]; rcases r with ⟨r₁, r₂, r₃⟩
    fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;>
      simp [E, G₁, c₀, starMOrth_def, starM_def, mode3Prod_one, facewiseProd_apply,
        TubalArray.transpose_apply, gradXCounterexampleA]
  have hpinv_row0 : ∀ k : Fin 2 × Fin 1 × Fin 2, J₅.pinv c₀ k = 0 := fun k ↦ by
    have hid : J₅.pinv = J₅ᵀ * ((J₅.pinv)ᵀ * J₅.pinv) := by
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, symm_pinv_mul, Matrix.pinv_mul_self_mul_pinv]
    rw [hid, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [Matrix.transpose_apply, hcol0 r, zero_mul]
  intro heq
  have hlhs : (((J₅.pinv * R_mat) *ᵥ v) c₀) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hpinv_row0 k, zero_mul]
  have hrhs := congr_fun heq c₀
  rw [hlhs, tLinRegSol_gradXCounterexample_rot2D.2] at hrhs
  norm_num at hrhs

/-! ### 5. Unconditional `(H.43)`–`(H.45)` Bounds & Full-Column-Rank `lem:gradX` -/

section RepairedGradX

private noncomputable def tensorVecCLM (m₁ m₂ m₃ : Type*) [Fintype m₁] [Fintype m₂]
    [Fintype m₃] : TubalArray m₁ m₂ m₃ ℝ →L[ℝ] (m₃ × m₂ × m₁ → ℝ) :=
  LinearMap.mkContinuous (tensorVecLinearEquiv ℝ m₁ m₂ m₃).toLinearMap 1 fun C ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg C)]; intro p
    rw [Real.norm_eq_abs]; refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg C)).mp ?_
    rw [sq_abs]; change (C p.2.2 p.2.1 p.1) ^ 2 ≤ ‖C‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, real_inner_eq_sum_mul]; simp_rw [← sq]
    exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (C p.2.2 p.2.1 k)) (Finset.mem_univ p.1)).trans
      ((Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (C p.2.2 j k))
        (Finset.mem_univ p.2.1)).trans
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          Finset.sum_nonneg fun k _ ↦ sq_nonneg (C i j k)) (Finset.mem_univ p.2.2)))

private lemma starMVecJac₅_transpose {q₁ q₂ n₂ n₃ : Type*} [Fintype q₁] [Fintype q₂] [Fintype n₂]
    [Fintype n₃] [DecidableEq q₁] [DecidableEq q₂] [DecidableEq n₂] [DecidableEq n₃]
    (G : TubalArray q₁ q₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    (starMVecJac₅ (n₂ := n₂) G M)ᵀ = starMVecJac₅ (n₂ := n₂) G.transpose M := by
  rw [starMVecJac₅_eq_kronecker_mul, starMVecJac₅_eq_kronecker_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_kronecker, Matrix.transpose_kronecker,
    Matrix.transpose_transpose, Matrix.transpose_one, Matrix.transpose_one,
    transpose_blockDiagSlice, ← Matrix.mul_assoc]
  rw [show (fun k ↦ ((1 : Matrix n₂ n₂ ℝ) ⊗ₖ (G.mode3Prod M).frontalSlice k)ᵀ) =
      fun k ↦ (1 : Matrix n₂ n₂ ℝ) ⊗ₖ (G.transpose.mode3Prod M).frontalSlice k from funext fun k ↦
    by rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← transpose_mode3Prod,
      frontalSlice_transpose]]

private lemma starMVecJac₅_mul {q₁ r q₂ n₂ n₃ : Type*} [Fintype q₁] [Fintype r] [Fintype q₂]
    [Fintype n₂] [Fintype n₃] [DecidableEq q₁] [DecidableEq r] [DecidableEq q₂] [DecidableEq n₂]
    [DecidableEq n₃] (A : TubalArray q₁ r n₃ ℝ) (B : TubalArray r q₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    starMVecJac₅ (n₂ := n₂) A M * starMVecJac₅ (n₂ := n₂) B M =
      starMVecJac₅ (n₂ := n₂) (A.starM B M) M := by
  ext p q
  have hv : (starMVecJac₅ (n₂ := n₂) A M * starMVecJac₅ (n₂ := n₂) B M) *ᵥ Pi.single q 1 =
      starMVecJac₅ (n₂ := n₂) (A.starM B M) M *ᵥ Pi.single q 1 := by
    let E : TubalArray q₂ n₂ n₃ ℝ := (tensorVecLinearEquiv ℝ q₂ n₂ n₃).symm (Pi.single q 1)
    have hE : tensorVec E = Pi.single q 1 := (tensorVecLinearEquiv ℝ q₂ n₂ n₃).apply_symm_apply _
    rw [← hE, ← Matrix.mulVec_mulVec, ← tensorVec_starM_eq_starMVecJac₅_mulVec B E hM,
      ← tensorVec_starM_eq_starMVecJac₅_mulVec A _ hM, ← starM_assoc A B E (mem_orth_det hM),
      tensorVec_starM_eq_starMVecJac₅_mulVec (A.starM B M) E hM]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hv p

private lemma starMVecJac₅_idTensor {q₁ n₂ n₃ : Type*} [Fintype q₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq q₁] [DecidableEq n₂] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    starMVecJac₅ (n₂ := n₂) (idTensor M : TubalArray q₁ q₁ n₃ ℝ) M = 1 := by
  ext p q
  have hv : starMVecJac₅ (n₂ := n₂) (idTensor M : TubalArray q₁ q₁ n₃ ℝ) M *ᵥ Pi.single q 1 =
      (1 : Matrix (n₃ × n₂ × q₁) (n₃ × n₂ × q₁) ℝ) *ᵥ Pi.single q 1 := by
    let E : TubalArray q₁ n₂ n₃ ℝ := (tensorVecLinearEquiv ℝ q₁ n₂ n₃).symm (Pi.single q 1)
    have hE : tensorVec E = Pi.single q 1 := (tensorVecLinearEquiv ℝ q₁ n₂ n₃).apply_symm_apply _
    rw [Matrix.one_mulVec, ← hE, ← tensorVec_starM_eq_starMVecJac₅_mulVec _ E hM,
      idTensor_starM (mem_orth_det hM)]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun hv p

/-- Moore–Penrose pseudoinverse compatibility for `starMVecJac₅` on `Matrix.orthogonalGroup n₃ ℝ`:
`(starMVecJac₅ G M).pinv = starMVecJac₅ (G.starMPinv M) M`. -/
theorem pinv_starMVecJac₅ {q₁ q₂ n₂ n₃ : Type*} [Fintype q₁] [Fintype q₂] [Fintype n₂]
    [Fintype n₃] [DecidableEq q₁] [DecidableEq q₂] [DecidableEq n₂] [DecidableEq n₃]
    (G : TubalArray q₁ q₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    (starMVecJac₅ (n₂ := n₂) G M).pinv = starMVecJac₅ (n₂ := n₂) (G.starMPinv M) M := by
  have hMP := isStarMMoorePenroseInverse_iff.mp
    (isStarMMoorePenroseInverse_starMPinv G (mem_orth_det hM))
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  simp only [Matrix.isMoorePenroseInverse_iff, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨by rw [starMVecJac₅_mul _ _ hM, starMVecJac₅_mul _ _ hM, hMP.1],
    by rw [starMVecJac₅_mul _ _ hM, starMVecJac₅_mul _ _ hM, hMP.2.1],
    by rw [starMVecJac₅_mul _ _ hM, starMVecJac₅_transpose, hMP.2.2.1],
    by rw [starMVecJac₅_mul _ _ hM, starMVecJac₅_transpose, hMP.2.2.2]⟩

/-- **Unconditional block-diagonal Kronecker formula** for
`(starMVecJac₅ (A.transpose.starM A M) M).pinv` on `Matrix.orthogonalGroup n₃ ℝ`. -/
theorem pinv_starMVecJac₅_transpose_starM_self {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p]
    [Fintype n₂] [Fintype n₃] [DecidableEq p] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    (starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M) M).pinv =
      mode3ToTensorPerm p n₂ n₃ ℝ * ((1 : Matrix (p × n₂) (p × n₂) ℝ) ⊗ₖ Mᵀ) *
        (mode3ToTensorPerm p n₂ n₃ ℝ)ᵀ *
        blockDiagSlice (fun i ↦ (1 : Matrix n₂ n₂ ℝ) ⊗ₖ
          (((A.mode3Prod M).frontalSlice i)ᵀ * (A.mode3Prod M).frontalSlice i).pinv) *
        mode3ToTensorPerm p n₂ n₃ ℝ * ((1 : Matrix (p × n₂) (p × n₂) ℝ) ⊗ₖ M) *
        (mode3ToTensorPerm p n₂ n₃ ℝ)ᵀ := by
  have hMdet := mem_orth_det hM
  have hbd : (fun i ↦ (1 : Matrix n₂ n₂ ℝ) ⊗ₖ
        (((A.transpose.starM A M).starMPinv M).mode3Prod M).frontalSlice i) =
      fun i ↦ (1 : Matrix n₂ n₂ ℝ) ⊗ₖ
        (((A.mode3Prod M).frontalSlice i)ᵀ * (A.mode3Prod M).frontalSlice i).pinv :=
    funext fun i ↦ by
      rw [frontalSlice_mode3Prod_starMPinv _ hMdet i, frontalSlice_mode3Prod_starM _ _ hMdet,
        ← transpose_mode3Prod, frontalSlice_transpose]
  rw [pinv_starMVecJac₅ _ hM, starMVecJac₅_def, hbd]

/-- **Frobenius norm identity and quadratic `C ^ 2` bound** for
`(starMVecJac₅ (A.transpose.starM A M) M).pinv` on `Matrix.orthogonalGroup n₃ ℝ`, together with the
`p ^ (11 / 2) * |n₃| ^ (5 / 2)` dimension-polynomial relaxation when `n₂ = Fin p`. -/
theorem norm_pinv_starMVecJac₅_transpose_starM_self_le {n₁ p : ℕ} {n₂ n₃ : Type*} [Fintype n₂]
    [Fintype n₃] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) {M : Matrix n₃ n₃ ℝ} {C : ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    ‖(starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M) M).pinv‖ =
        Real.sqrt (Fintype.card n₂) * ‖(A.transpose.starM A M).starMPinv M‖ ∧
      ‖(starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M) M).pinv‖ ≤
        Real.sqrt (Fintype.card n₂) *
          (Real.sqrt ((Fintype.card n₃ * min n₁ p : ℕ) : ℝ) * C ^ 2) ∧
      ‖(starMVecJac₅ (n₂ := Fin p) (A.transpose.starM A M) M).pinv‖ ≤
        (p : ℝ) ^ ((11 : ℝ) / 2) * (Fintype.card n₃ : ℝ) ^ ((5 : ℝ) / 2) *
          (C ^ 2 * Real.sqrt ((Fintype.card n₃ * min n₁ p : ℕ) : ℝ)) := by
  have heq₁ : ‖(starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M) M).pinv‖ =
      Real.sqrt (Fintype.card n₂) * ‖(A.transpose.starM A M).starMPinv M‖ := by
    rw [pinv_starMVecJac₅ _ hM, norm_starMVecJac₅ n₂ _ hM]
  have heq₂ : ‖(starMVecJac₅ (n₂ := Fin p) (A.transpose.starM A M) M).pinv‖ =
      Real.sqrt (Fintype.card (Fin p)) * ‖(A.transpose.starM A M).starMPinv M‖ := by
    rw [pinv_starMVecJac₅ _ hM, norm_starMVecJac₅ (Fin p) _ hM]
  have hgram := norm_starMPinv_transpose_starM_self_le_of_starMOpNorm_starMPinv_le hM hbound
  refine ⟨heq₁, heq₁.le.trans (mul_le_mul_of_nonneg_left hgram (Real.sqrt_nonneg _)), ?_⟩
  by_cases hp0 : p = 0 ∨ Fintype.card n₃ = 0
  · have hcard0 : Fintype.card (n₃ × Fin p × Fin p) = 0 := by
      rcases hp0 with rfl | hn₃ <;> simp [*]
    have : IsEmpty (n₃ × Fin p × Fin p) := Fintype.card_eq_zero_iff.mp hcard0
    have hmat0 : (starMVecJac₅ (n₂ := Fin p) (A.transpose.starM A M) M).pinv = 0 := by
      ext i; exact isEmptyElim i
    rw [hmat0, norm_zero]; positivity
  · push Not at hp0
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp0.1)
    have hn1 : (1 : ℝ) ≤ Fintype.card n₃ := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp0.2)
    have hsqrt_le : Real.sqrt (Fintype.card (Fin p)) ≤
        (p : ℝ) ^ ((11 : ℝ) / 2) * (Fintype.card n₃ : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [Fintype.card_fin, Real.sqrt_eq_rpow]
      exact (mul_one ((p : ℝ) ^ (1 / 2 : ℝ))).symm.le.trans
        ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
          zero_le_one).trans
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow hn1 (by norm_num)) (by positivity)))
    exact (heq₂.le.trans (mul_le_mul_of_nonneg_left hgram (Real.sqrt_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right hsqrt_le (by positivity)).trans_eq (by ring))

/-- Repaired normal-equation right-hand-side Jacobian matrix wrt `M.vec`:
`(J_1(Aᵀ,B,M) + J_2(Aᵀ,B,M) + J_3(Aᵀ,B,M)) -
  ((J_1(G,X,M) + J_2(G,X,M) + J_3(G,X,M)) + J_4(X,M) * (J_1(Aᵀ,A,M) + J_2(Aᵀ,A,M) + J_3(Aᵀ,A,M)))`
with `G = Aᵀ ⋆_M A` and `X = tLinRegSol A B M`. -/
noncomputable def normalEqResidualJac {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq p] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    Matrix (n₃ × n₂ × p) (n₃ × n₃) ℝ :=
  let G := A.transpose.starM A M; let X := tLinRegSol A B M
  (starMVecJac₁ A.transpose B M + starMVecJac₂ A.transpose B M + starMVecJac₃ A.transpose B M) -
    ((starMVecJac₁ G X M + starMVecJac₂ G X M + starMVecJac₃ G X M) +
      starMVecJac₄ X M *
        (starMVecJac₁ A.transpose A M + starMVecJac₂ A.transpose A M +
          starMVecJac₃ A.transpose A M))

theorem normalEqResidualJac_def {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq p] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    normalEqResidualJac A B M =
      let G := A.transpose.starM A M; let X := tLinRegSol A B M
      (starMVecJac₁ A.transpose B M + starMVecJac₂ A.transpose B M +
          starMVecJac₃ A.transpose B M) -
        ((starMVecJac₁ G X M + starMVecJac₂ G X M + starMVecJac₃ G X M) +
          starMVecJac₄ X M *
            (starMVecJac₁ A.transpose A M + starMVecJac₂ A.transpose A M +
              starMVecJac₃ A.transpose A M)) := by rfl

private lemma tensorVec_starMOrthFDerivM_eq_mulVec {q₁ r q₂ n₃ : Type*} [Fintype q₁] [Fintype r]
    [Fintype q₂] [Fintype n₃] [DecidableEq q₁] [DecidableEq r] [DecidableEq q₂] [DecidableEq n₃]
    (C : TubalArray q₁ r n₃ ℝ) (D : TubalArray r q₂ n₃ ℝ) (M δM : Matrix n₃ n₃ ℝ) :
    tensorVec (starMOrthFDerivM C D M δM) =
      (starMVecJac₁ C D M + starMVecJac₂ C D M + starMVecJac₃ C D M) *ᵥ δM.vec := by
  rw [starMOrthFDerivM_apply, tensorVec_add, tensorVec_add, ← starMVecJac₃_mulVec_vec,
    ← starMVecJac₁_mulVec_vec, ← starMVecJac₂_mulVec_vec, Matrix.add_mulVec, Matrix.add_mulVec]
  abel

/-- Implicitly differentiated vectorized normal equations along any orthogonal curve `γ`:
`J_5(Aᵀ ⋆_{γ t₀} A, γ t₀) *ᵥ tensorVec dX = normalEqResidualJac A B (γ t₀) *ᵥ Δ.vec`. -/
theorem starMVecJac₅_mulVec_deriv_tLinRegSol_orthCurve {n₁ p n₂ n₃ : Type*} [Fintype n₁]
    [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq p] [DecidableEq n₂]
    [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {γ : ℝ → Matrix n₃ n₃ ℝ} {Δ : Matrix n₃ n₃ ℝ} {dX : TubalArray p n₂ n₃ ℝ} {t₀ : ℝ}
    (hγ : ∀ t : ℝ, γ t ∈ Matrix.orthogonalGroup n₃ ℝ) (hγ' : HasDerivAt γ Δ t₀)
    (hX' : HasDerivAt (fun t ↦ tLinRegSol A B (γ t)) dX t₀) :
    HasDerivAt (fun t ↦ tensorVec (tLinRegSol A B (γ t))) (tensorVec dX) t₀ ∧
      starMVecJac₅ (n₂ := n₂) (A.transpose.starM A (γ t₀)) (γ t₀) *ᵥ tensorVec dX =
        normalEqResidualJac A B (γ t₀) *ᵥ Δ.vec := by
  refine ⟨(tensorVecCLM p n₂ n₃).hasFDerivAt.comp_hasDerivAt t₀ hX', ?_⟩
  let M₀ := γ t₀; let X₀ := tLinRegSol A B M₀
  have hG_fd : HasDerivAt (fun t ↦ A.transpose.starMOrth A (γ t))
      (starMOrthFDerivM A.transpose A M₀ Δ) t₀ :=
    (hasFDerivAt_starMOrth_matrix A.transpose A M₀).comp_hasDerivAt t₀ hγ'
  have hLHS_fd : HasDerivAt
      (fun t ↦ (A.transpose.starMOrth A (γ t)).starMOrth (tLinRegSol A B (γ t)) (γ t))
      ((starMOrthFDerivM A.transpose A M₀ Δ).starMOrth X₀ M₀ +
        (A.transpose.starMOrth A M₀).starMOrth dX M₀ +
        starMOrthFDerivM (A.transpose.starMOrth A M₀) X₀ M₀ Δ) t₀ :=
    (hasFDerivAt_starMOrth_comp hG_fd.hasFDerivAt hX'.hasFDerivAt
      hγ'.hasFDerivAt).hasDerivAt.congr_deriv (by
        change starMOrthCLMLeft X₀ M₀ ((1 : ℝ) • starMOrthFDerivM A.transpose A M₀ Δ) +
            starMOrthCLMRight (A.transpose.starMOrth A M₀) M₀ ((1 : ℝ) • dX) +
            starMOrthFDerivM (A.transpose.starMOrth A M₀) X₀ M₀ ((1 : ℝ) • Δ) = _
        simp only [one_smul, starMOrthCLMLeft_apply, starMOrthCLMRight_apply])
  have hRHS_fd : HasDerivAt (fun t ↦ A.transpose.starMOrth B (γ t))
      (starMOrthFDerivM A.transpose B M₀ Δ) t₀ :=
    (hasFDerivAt_starMOrth_matrix A.transpose B M₀).comp_hasDerivAt t₀ hγ'
  have hcurve_eq :
      (fun t ↦ (A.transpose.starMOrth A (γ t)).starMOrth (tLinRegSol A B (γ t)) (γ t)) =
        fun t ↦ A.transpose.starMOrth B (γ t) := funext fun t ↦ by
    have ht := hγ t
    rw [← starM_eq_starMOrth _ _ ht, ← starM_eq_starMOrth _ _ ht, ← starM_eq_starMOrth _ _ ht,
      tLinRegSol_normal_eq A B (mem_orth_det ht)]
  have hu := (hcurve_eq ▸ hLHS_fd).unique hRHS_fd
  have hderiv_eq : (A.transpose.starMOrth A M₀).starMOrth dX M₀ =
      starMOrthFDerivM A.transpose B M₀ Δ -
        (starMOrthFDerivM (A.transpose.starMOrth A M₀) X₀ M₀ Δ +
          (starMOrthFDerivM A.transpose A M₀ Δ).starMOrth X₀ M₀) :=
    eq_sub_of_add_eq (by rw [← hu]; abel)
  rw [(starM_eq_starMOrth A.transpose A (hγ t₀)).symm] at hderiv_eq
  have hvec := congrArg tensorVec hderiv_eq
  rwa [tensorVec_starMOrth_eq_starMVecJac₅_mulVec, tensorVec_sub, tensorVec_add,
    tensorVec_starMOrthFDerivM_eq_mulVec, tensorVec_starMOrthFDerivM_eq_mulVec,
    tensorVec_starMOrth_eq_starMVecJac₄_mulVec, tensorVec_starMOrthFDerivM_eq_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.sub_mulVec] at hvec

/-- **Full-column-rank normal-equation derivative formula**: when
`(A.transpose.starM A (γ t₀)).IsStarMInvertible (γ t₀)` (equivalently
`A.implicitRank (γ t₀) = Fintype.card n₃ * Fintype.card p`),
`starMVecJac₅ (A.transpose.starM A (γ t₀)) (γ t₀)` is invertible and `t ↦ tensorVec (tLinRegSol A B
(γ t))` has exact derivative
`((starMVecJac₅ (A.transpose.starM A (γ t₀)) (γ t₀)).pinv * normalEqResidualJac A B (γ t₀)) *ᵥ
  Δ.vec` along any orthogonal curve `γ` with `HasDerivAt γ Δ t₀`. -/
theorem hasDerivAt_tensorVec_tLinRegSol_orthCurve_of_isStarMInvertible {n₁ p n₂ n₃ : Type*}
    [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq p]
    [DecidableEq n₂] [DecidableEq n₃] (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {γ : ℝ → Matrix n₃ n₃ ℝ} {Δ : Matrix n₃ n₃ ℝ} {t₀ : ℝ}
    (hγ : ∀ t : ℝ, γ t ∈ Matrix.orthogonalGroup n₃ ℝ) (hγ' : HasDerivAt γ Δ t₀)
    (hinv : (A.transpose.starM A (γ t₀)).IsStarMInvertible (γ t₀)) :
    let M₀ := γ t₀
    (starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M₀) M₀).pinv *
        starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M₀) M₀ = 1 ∧
      HasDerivAt (fun t ↦ tensorVec (tLinRegSol A B (γ t)))
        (((starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M₀) M₀).pinv *
            normalEqResidualJac A B M₀) *ᵥ Δ.vec) t₀ := by
  intro M₀
  have hM₀ : M₀ ∈ Matrix.orthogonalGroup n₃ ℝ := hγ t₀
  have hM₀det := mem_orth_det hM₀
  have hleft_inv : (starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M₀) M₀).pinv *
      starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M₀) M₀ = 1 := by
    have hpinv_inv : (A.transpose.starM A M₀).starMPinv M₀ =
        (A.transpose.starM A M₀).starMInv M₀ := by
      rw [← mode3Prod_inj hM₀det]; refine ext_frontalSlice fun l ↦ ?_
      rw [frontalSlice_mode3Prod_starMPinv _ hM₀det l, frontalSlice_mode3Prod_starMInv _ hM₀det l]
      exact Matrix.IsUnit.pinv_eq_inv
        ((Matrix.isUnit_iff_isUnit_det _).mpr ((isStarMInvertible_iff_isUnit_det hM₀det).mp hinv l))
    rw [pinv_starMVecJac₅ _ hM₀, hpinv_inv, starMVecJac₅_mul _ _ hM₀, hinv.starMInv_starM hM₀det,
      starMVecJac₅_idTensor hM₀]
  refine ⟨hleft_inv, ?_⟩
  let Z_l : n₃ → Matrix n₃ n₃ ℝ → Matrix n₁ p ℝ := fun l ↦ sliceMode3CLM A l
  have hgram_unit₀ : ∀ l : n₃, IsUnit (((Z_l l M₀)ᵀ * Z_l l M₀)).det := fun l ↦ by
    have hd := (isStarMInvertible_iff_isUnit_det hM₀det).mp hinv l
    rwa [frontalSlice_mode3Prod_starM _ _ hM₀det, ← transpose_mode3Prod, frontalSlice_transpose]
      at hd
  let X_full : Matrix n₃ n₃ ℝ → TubalArray p n₂ n₃ ℝ := fun M ↦
    ((ofFrontalSlices fun l ↦ (((Z_l l M)ᵀ * Z_l l M))⁻¹ * (Z_l l M)ᵀ).mode3Prod Mᵀ).starMOrth B M
  have hX_diff : DifferentiableAt ℝ X_full M₀ :=
    (contDiffAt_starMOrth_of_slices B fun l ↦ by
      have hZl : ContDiffAt ℝ ⊤ (Z_l l) M₀ := (sliceMode3CLM A l).contDiff.contDiffAt
      have hG_at := contDiffAt_matrix_mul (contDiffAt_matrix_transpose hZl) hZl
      exact contDiffAt_matrix_mul ((contDiffAt_matrix_inv (hgram_unit₀ l)).comp M₀ hG_at)
        (contDiffAt_matrix_transpose hZl)).2.differentiableAt (by decide)
  let W : Set (Matrix n₃ n₃ ℝ) :=
    ⋂ l : n₃, { M : Matrix n₃ n₃ ℝ | (((Z_l l M)ᵀ * Z_l l M)).det ≠ 0 }
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun l ↦ isOpen_ne_fun
    (contDiff_matrix_det.continuous.comp (isBoundedBilinearMap_matrixMul.continuous.comp
      (((matrixTransposeCLM' n₁ p).continuous.comp (sliceMode3CLM A l).continuous).prodMk
        (sliceMode3CLM A l).continuous))) continuous_const
  have hev : (fun t ↦ X_full (γ t)) =ᶠ[nhds t₀] fun t ↦ tLinRegSol A B (γ t) := by
    filter_upwards [hγ'.continuousAt.preimage_mem_nhds
      (hW_open.mem_nhds (Set.mem_iInter.mpr fun l ↦ (hgram_unit₀ l).ne_zero))] with t ht
    have hγt := hγ t
    have hinv_eq : (γ t)⁻¹ = (γ t)ᵀ := by
      have hmul := (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hγt
      rw [← Matrix.one_mul (γ t)⁻¹, ← hmul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (mem_orth_det hγt), Matrix.mul_one]
    dsimp only [X_full]; rw [tLinRegSol_def, ← starM_eq_starMOrth _ _ hγt, starMPinv_def, hinv_eq]
    congr 2; refine ext_frontalSlice fun l ↦ ?_
    simp only [frontalSlice_ofFrontalSlices]
    have hUl : IsUnit (((Z_l l (γ t))ᵀ * Z_l l (γ t))).det :=
      isUnit_iff_ne_zero.mpr (Set.mem_iInter.mp ht l)
    have hnorm : ((Z_l l (γ t))ᵀ * Z_l l (γ t)) * (Z_l l (γ t)).pinv = (Z_l l (γ t))ᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.conjTranspose_mul_self_mul_pinv (Z_l l (γ t))
    calc (((Z_l l (γ t))ᵀ * Z_l l (γ t)))⁻¹ * (Z_l l (γ t))ᵀ
        = (((Z_l l (γ t))ᵀ * Z_l l (γ t)))⁻¹ *
            (((Z_l l (γ t))ᵀ * Z_l l (γ t)) * (Z_l l (γ t)).pinv) := by rw [hnorm]
      _ = ((A.mode3Prod (γ t)).frontalSlice l).pinv := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUl, Matrix.one_mul]; rfl
  have hsol_fd : HasDerivAt (fun t ↦ tLinRegSol A B (γ t)) (fderiv ℝ X_full M₀ Δ) t₀ :=
    (hX_diff.hasFDerivAt.comp_hasDerivAt t₀ hγ').congr_of_eventuallyEq hev.symm
  obtain ⟨htv_fd, hnorm_eq⟩ := starMVecJac₅_mulVec_deriv_tLinRegSol_orthCurve A B hγ hγ' hsol_fd
  have hsolve : tensorVec (fderiv ℝ X_full M₀ Δ) =
      ((starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M₀) M₀).pinv *
        normalEqResidualJac A B M₀) *ᵥ Δ.vec := by
    rw [← Matrix.one_mulVec (tensorVec (fderiv ℝ X_full M₀ Δ)), ← hleft_inv,
      ← Matrix.mulVec_mulVec, hnorm_eq, Matrix.mulVec_mulVec]
  rwa [hsolve] at htv_fd

private lemma norm_starMVecJac₁₂₃_add_le {q₁ r q₂ n₃ : Type*} [Fintype q₁] [Fintype r]
    [Fintype q₂] [Fintype n₃] [DecidableEq q₁] [DecidableEq r] [DecidableEq q₂] [DecidableEq n₃]
    (U : TubalArray q₁ r n₃ ℝ) (V : TubalArray r q₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    ‖starMVecJac₁ U V M + starMVecJac₂ U V M + starMVecJac₃ U V M‖ ≤
      (Real.sqrt (Fintype.card q₁ * Fintype.card n₃) +
        Real.sqrt (Fintype.card q₂ * Fintype.card n₃) +
        Real.sqrt (Fintype.card n₃)) * (‖U‖ * ‖V‖) := by
  linarith [norm_starMVecJac₁_le U V hM, norm_starMVecJac₂_le U V hM, norm_starMVecJac₃_le U V hM,
    norm_add_le (starMVecJac₁ U V M + starMVecJac₂ U V M) (starMVecJac₃ U V M),
    norm_add_le (starMVecJac₁ U V M) (starMVecJac₂ U V M),
    show Real.sqrt (Fintype.card q₁ * Fintype.card n₃) * ‖U‖ * ‖V‖ +
        Real.sqrt (Fintype.card q₂ * Fintype.card n₃) * ‖U‖ * ‖V‖ +
        Real.sqrt (Fintype.card n₃) * ‖U‖ * ‖V‖ =
      (Real.sqrt (Fintype.card q₁ * Fintype.card n₃) +
        Real.sqrt (Fintype.card q₂ * Fintype.card n₃) +
        Real.sqrt (Fintype.card n₃)) * (‖U‖ * ‖V‖) by ring]

/-- **Uniform `M`-independent Frobenius norm bound** on the normal-equation Jacobian matrix
`(starMVecJac₅ (A.transpose.starM A M) M).pinv * normalEqResidualJac A B M` across
`M ∈ Matrix.orthogonalGroup n₃ ℝ` under `(A.starMPinv M).starMOpNorm M ≤ C`. -/
theorem norm_pinv_starMVecJac₅_mul_normalEqResidualJac_le {n₁ p : ℕ} {n₂ n₃ : Type*} [Fintype n₂]
    [Fintype n₃] [DecidableEq n₂] [DecidableEq n₃]
    (A : TubalArray (Fin n₁) (Fin p) n₃ ℝ) (B : TubalArray (Fin n₁) n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} {C : ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hbound : (A.starMPinv M).starMOpNorm M ≤ C) :
    let s := Real.sqrt (p * Fintype.card n₃) + Real.sqrt (Fintype.card n₂ * Fintype.card n₃) +
      Real.sqrt (Fintype.card n₃)
    let K_rhs := s * ‖A‖ * ‖B‖ +
      (s + Real.sqrt p * (2 * Real.sqrt (p * Fintype.card n₃) + Real.sqrt (Fintype.card n₃))) *
        C * ‖A‖ ^ 2 * ‖B‖
    ‖normalEqResidualJac A B M‖ ≤ K_rhs ∧
      ‖(starMVecJac₅ (n₂ := n₂) (A.transpose.starM A M) M).pinv * normalEqResidualJac A B M‖ ≤
        Real.sqrt (Fintype.card n₂) *
          (Real.sqrt ((Fintype.card n₃ * min n₁ p : ℕ) : ℝ) * C ^ 2) * K_rhs := by
  intro s K_rhs
  have hC_nn : 0 ≤ C := starMOpNorm_nonneg.trans hbound
  let G := A.transpose.starM A M; let X := tLinRegSol A B M
  have hG_le : ‖G‖ ≤ ‖A‖ ^ 2 := by
    simpa only [G, TubalArray.norm_transpose, sq] using norm_starM_le A.transpose A hM
  have hX_le : ‖X‖ ≤ C * ‖B‖ := by
    simpa only [X, tLinRegSol_def] using
      norm_starMPinv_starM_le_of_starMOpNorm_starMPinv_le B hM hbound
  have hRHS1 : ‖starMVecJac₁ A.transpose B M + starMVecJac₂ A.transpose B M +
      starMVecJac₃ A.transpose B M‖ ≤ s * ‖A‖ * ‖B‖ := by
    have h0 := norm_starMVecJac₁₂₃_add_le A.transpose B hM
    rw [Fintype.card_fin, TubalArray.norm_transpose] at h0; exact h0.trans_eq (by ring)
  have hLHS1 : ‖starMVecJac₁ G X M + starMVecJac₂ G X M + starMVecJac₃ G X M‖ ≤
      s * (C * ‖A‖ ^ 2 * ‖B‖) := by
    have h0 := norm_starMVecJac₁₂₃_add_le G X hM; rw [Fintype.card_fin] at h0
    have hGX : ‖G‖ * ‖X‖ ≤ C * ‖A‖ ^ 2 * ‖B‖ :=
      (mul_le_mul hG_le hX_le (norm_nonneg X) (sq_nonneg ‖A‖)).trans_eq (by ring)
    exact h0.trans (mul_le_mul_of_nonneg_left hGX (by positivity))
  have hLHS2 : ‖starMVecJac₄ (n₁ := Fin p) X M *
      (starMVecJac₁ A.transpose A M + starMVecJac₂ A.transpose A M +
        starMVecJac₃ A.transpose A M)‖ ≤
      Real.sqrt p * (2 * Real.sqrt (p * Fintype.card n₃) + Real.sqrt (Fintype.card n₃)) *
        (C * ‖A‖ ^ 2 * ‖B‖) := by
    have hJ4 : ‖starMVecJac₄ (n₁ := Fin p) X M‖ ≤ Real.sqrt p * (C * ‖B‖) := by
      rw [norm_starMVecJac₄ (Fin p) X hM, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left hX_le (Real.sqrt_nonneg _)
    have hAA : ‖starMVecJac₁ A.transpose A M + starMVecJac₂ A.transpose A M +
        starMVecJac₃ A.transpose A M‖ ≤
        (2 * Real.sqrt (p * Fintype.card n₃) + Real.sqrt (Fintype.card n₃)) * ‖A‖ ^ 2 := by
      have h0 := norm_starMVecJac₁₂₃_add_le A.transpose A hM
      rw [Fintype.card_fin, TubalArray.norm_transpose] at h0; exact h0.trans_eq (by ring)
    exact (Matrix.frobenius_norm_mul _ _).trans
      ((mul_le_mul hJ4 hAA (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hres_le : ‖normalEqResidualJac A B M‖ ≤ K_rhs := by
    rw [normalEqResidualJac_def]
    linarith [norm_sub_le
      (starMVecJac₁ A.transpose B M + starMVecJac₂ A.transpose B M + starMVecJac₃ A.transpose B M)
      ((starMVecJac₁ G X M + starMVecJac₂ G X M + starMVecJac₃ G X M) +
        starMVecJac₄ X M *
          (starMVecJac₁ A.transpose A M + starMVecJac₂ A.transpose A M +
            starMVecJac₃ A.transpose A M)),
      norm_add_le (starMVecJac₁ G X M + starMVecJac₂ G X M + starMVecJac₃ G X M)
        (starMVecJac₄ X M *
          (starMVecJac₁ A.transpose A M + starMVecJac₂ A.transpose A M +
            starMVecJac₃ A.transpose A M)),
      show s * ‖A‖ * ‖B‖ + (s * (C * ‖A‖ ^ 2 * ‖B‖) +
          Real.sqrt p * (2 * Real.sqrt (p * Fintype.card n₃) + Real.sqrt (Fintype.card n₃)) *
            (C * ‖A‖ ^ 2 * ‖B‖)) = K_rhs by ring]
  refine ⟨hres_le, (Matrix.frobenius_norm_mul _ _).trans ?_⟩
  exact mul_le_mul (norm_pinv_starMVecJac₅_transpose_starM_self_le A hM hbound).2.1 hres_le
    (norm_nonneg _) (by positivity)

end RepairedGradX

end Papers.arxiv_2406_06942
