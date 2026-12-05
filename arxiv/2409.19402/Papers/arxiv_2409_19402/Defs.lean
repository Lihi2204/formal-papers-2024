module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Keegan, Elizabeth Newman,
   "Projected tensor-tensor products for efficient computation of optimal multiway data
   representations", arXiv:2409.19402, https://arxiv.org/abs/2409.19402, DOI:
   https://doi.org/10.1016/j.laa.2025.09.018. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent

/-!
# Order-3 Tensor Partitions, Frobenius Norm, Mode Unfoldings, and Mode Products

Foundational order-`3` tensor definitions and identities for Keegan–Newman (`arXiv:2409.19402`),
proved under standard Lean axioms:
1. **Slices, tubes, and Frobenius norm**: `Tensor3`, `frontalSlice`, `ofFrontalSlices`,
   `lateralSlice`, `tubeFiber`, `tubeVec`, `ofTubeVec`, `tubeVecLinearEquiv`, and `tensorFrobNorm`.
2. **Mode-`1`/`2`/`3` unfoldings and mode products**: `mode1ColEquiv`, `mode2ColEquiv`,
   `mode3ColEquiv`, `mode1Unfold` / `mode1Fold`, `mode2Unfold` / `mode2Fold`,
   `mode3Unfold` / `mode3Fold` (`mode1UnfoldLinearEquiv`, `mode2UnfoldLinearEquiv`,
   `mode3UnfoldLinearEquiv`), Frobenius norm invariance under unfolding, and `mode1Prod`,
   `mode2Prod`, `mode3Prod` with composition, linearity, and pairwise commutativity.

## Main declarations

- `Papers.arxiv_2409_19402.Tensor3`, `Papers.arxiv_2409_19402.frontalSlice`,
  `Papers.arxiv_2409_19402.ofFrontalSlices`, `Papers.arxiv_2409_19402.lateralSlice`,
  `Papers.arxiv_2409_19402.tubeFiber`, `Papers.arxiv_2409_19402.tubeVec`,
  `Papers.arxiv_2409_19402.ofTubeVec`, `Papers.arxiv_2409_19402.tubeVecLinearEquiv`,
  `Papers.arxiv_2409_19402.tensorFrobNorm`.
- `Papers.arxiv_2409_19402.mode3ColEquiv`, `Papers.arxiv_2409_19402.mode3Unfold`,
  `Papers.arxiv_2409_19402.mode3Fold`, `Papers.arxiv_2409_19402.mode3UnfoldLinearEquiv`,
  `Papers.arxiv_2409_19402.mode1ColEquiv`, `Papers.arxiv_2409_19402.mode1Unfold`,
  `Papers.arxiv_2409_19402.mode1Fold`, `Papers.arxiv_2409_19402.mode1UnfoldLinearEquiv`,
  `Papers.arxiv_2409_19402.mode2ColEquiv`, `Papers.arxiv_2409_19402.mode2Unfold`,
  `Papers.arxiv_2409_19402.mode2Fold`, `Papers.arxiv_2409_19402.mode2UnfoldLinearEquiv`,
  `Papers.arxiv_2409_19402.mode3Prod`, `Papers.arxiv_2409_19402.mode1Prod`,
  `Papers.arxiv_2409_19402.mode2Prod`.

## Source correspondence

- `02_background.tex`, `\label{sec:background}`:
  `Tensor3`, `frontalSlice`, `lateralSlice`, `tubeFiber`, `tensorFrobNorm`, `mode3Unfold`,
  `mode3Fold`, `mode3Prod`.
- `04_02_hosvd.tex`, `\label{sec:hosvd}`:
  `mode1Unfold`, `mode2Unfold`, `mode1Prod`, `mode2Prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. Order-3 Tensors, Slices, Tubes, and Tensor Frobenius Norm -/

/-- An order-`3` tensor of shape `n₁ × n₂ × n₃` with entries in `R`. -/
abbrev Tensor3 (n₁ n₂ n₃ : ℕ) (R : Type*) : Type _ := Fin n₁ → Fin n₂ → Fin n₃ → R

section Partitions

variable {n₁ n₂ n₃ : ℕ} {R S : Type*}

/-- The `k`-th frontal slice `A(:,:,k)` of an order-`3` tensor `A`, as an `n₁ × n₂` matrix. -/
def frontalSlice (A : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) : Matrix (Fin n₁) (Fin n₂) R :=
  Matrix.of fun i j ↦ A i j k
theorem frontalSlice_def (A : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) :
    frontalSlice A k = Matrix.of fun i j ↦ A i j k := by rfl
@[simp, grind =] theorem frontalSlice_apply (A : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃)
    (i : Fin n₁) (j : Fin n₂) : frontalSlice A k i j = A i j k := by rfl

/-- Assemble an order-`3` tensor from its `n₃` frontal slices. -/
def ofFrontalSlices (F : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) : Tensor3 n₁ n₂ n₃ R :=
  fun i j k ↦ F k i j
theorem ofFrontalSlices_def (F : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    ofFrontalSlices F = fun i j k ↦ F k i j := by rfl
@[simp, grind =] theorem ofFrontalSlices_apply (F : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) : ofFrontalSlices F i j k = F k i j := by rfl
@[simp, grind =] theorem frontalSlice_ofFrontalSlices
    (F : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (k : Fin n₃) :
    frontalSlice (ofFrontalSlices F) k = F k := by rfl
@[simp, grind =] theorem ofFrontalSlices_frontalSlice (A : Tensor3 n₁ n₂ n₃ R) :
    ofFrontalSlices (frontalSlice A) = A := by rfl

/-- Two order-`3` tensors are equal whenever all of their frontal slices coincide. -/
theorem eq_of_frontalSlice_eq {A B : Tensor3 n₁ n₂ n₃ R}
    (h : ∀ k : Fin n₃, frontalSlice A k = frontalSlice B k) : A = B := by
  funext i j k; exact congrArg (fun M ↦ M i j) (h k)

/-- The `j`-th lateral slice `A(:,j,:)` of an order-`3` tensor `A`, as an `n₁ × 1 × n₃` tensor. -/
def lateralSlice (A : Tensor3 n₁ n₂ n₃ R) (j : Fin n₂) : Tensor3 n₁ 1 n₃ R := fun i _ k ↦ A i j k
theorem lateralSlice_def (A : Tensor3 n₁ n₂ n₃ R) (j : Fin n₂) :
    lateralSlice A j = fun i _ k ↦ A i j k := by rfl
@[simp, grind =] theorem lateralSlice_apply (A : Tensor3 n₁ n₂ n₃ R) (j : Fin n₂)
    (i : Fin n₁) (u : Fin 1) (k : Fin n₃) : lateralSlice A j i u k = A i j k := by rfl

/-- The `(i, j)`-th tube fiber `A(i,j,:)` of an order-`3` tensor `A`, as a `1 × 1 × n₃` tensor. -/
def tubeFiber (A : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) : Tensor3 1 1 n₃ R :=
  fun _ _ k ↦ A i j k
theorem tubeFiber_def (A : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    tubeFiber A i j = fun _ _ k ↦ A i j k := by rfl
@[simp, grind =] theorem tubeFiber_apply (A : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂)
    (u v : Fin 1) (k : Fin n₃) : tubeFiber A i j u v k = A i j k := by rfl
@[simp] theorem tubeFiber_self (t : Tensor3 1 1 n₃ R) (u v : Fin 1) : tubeFiber t u v = t := by
  funext a b k; simp [Subsingleton.elim a u, Subsingleton.elim b v]

/-- Two order-`3` tensors are equal whenever all of their `(i, j)` tube fibers coincide. -/
theorem eq_of_tubeFiber_eq {A B : Tensor3 n₁ n₂ n₃ R}
    (h : ∀ (i : Fin n₁) (j : Fin n₂), tubeFiber A i j = tubeFiber B i j) : A = B := by
  funext i j k; exact congrArg (fun t ↦ t 0 0 k) (h i j)

/-- Vectorization `\mathrm{vec} : R^{1 × 1 × n₃} → R^{n₃}` of a tube tensor. -/
def tubeVec (t : Tensor3 1 1 n₃ R) : Fin n₃ → R := fun k ↦ t 0 0 k
theorem tubeVec_def (t : Tensor3 1 1 n₃ R) : tubeVec t = fun k ↦ t 0 0 k := by rfl
@[simp, grind =] theorem tubeVec_apply (t : Tensor3 1 1 n₃ R) (k : Fin n₃) :
    tubeVec t k = t 0 0 k := by rfl

/-- Inverse of `tubeVec`, embedding `v : Fin n₃ → R` as a `1 × 1 × n₃` tube. -/
def ofTubeVec (v : Fin n₃ → R) : Tensor3 1 1 n₃ R := fun _ _ k ↦ v k
theorem ofTubeVec_def (v : Fin n₃ → R) : ofTubeVec v = fun _ _ k ↦ v k := by rfl
@[simp, grind =] theorem ofTubeVec_apply (v : Fin n₃ → R) (u w : Fin 1) (k : Fin n₃) :
    ofTubeVec v u w k = v k := by rfl
@[simp, grind =] theorem tubeVec_ofTubeVec (v : Fin n₃ → R) : tubeVec (ofTubeVec v) = v := by rfl
@[simp, grind =] theorem ofTubeVec_tubeVec (t : Tensor3 1 1 n₃ R) :
    ofTubeVec (tubeVec t) = t := by
  funext u w k; simp [Subsingleton.elim u 0, Subsingleton.elim w 0]

@[simp] theorem frontalSlice_zero [Zero R] (k : Fin n₃) :
    frontalSlice (0 : Tensor3 n₁ n₂ n₃ R) k = 0 := by rfl
@[simp] theorem ofFrontalSlices_zero [Zero R] :
    ofFrontalSlices (0 : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) = 0 := by rfl
@[simp] theorem tubeFiber_zero [Zero R] (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (0 : Tensor3 n₁ n₂ n₃ R) i j = 0 := by rfl
@[simp] theorem frontalSlice_add [Add R] (A B : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) :
    frontalSlice (A + B) k = frontalSlice A k + frontalSlice B k := by rfl
@[simp] theorem ofFrontalSlices_add [Add R] (F G : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    ofFrontalSlices (F + G) = ofFrontalSlices F + ofFrontalSlices G := by rfl
@[simp] theorem tubeFiber_add [Add R] (A B : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (A + B) i j = tubeFiber A i j + tubeFiber B i j := by rfl
@[simp] theorem frontalSlice_sub [Sub R] (A B : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) :
    frontalSlice (A - B) k = frontalSlice A k - frontalSlice B k := by rfl
@[simp] theorem ofFrontalSlices_sub [Sub R] (F G : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    ofFrontalSlices (F - G) = ofFrontalSlices F - ofFrontalSlices G := by rfl
@[simp] theorem tubeFiber_sub [Sub R] (A B : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (A - B) i j = tubeFiber A i j - tubeFiber B i j := by rfl
@[simp] theorem frontalSlice_neg [Neg R] (A : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) :
    frontalSlice (-A) k = -frontalSlice A k := by rfl
@[simp] theorem ofFrontalSlices_neg [Neg R] (F : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    ofFrontalSlices (-F) = -ofFrontalSlices F := by rfl
@[simp] theorem tubeFiber_neg [Neg R] (A : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (-A) i j = -tubeFiber A i j := by rfl
@[simp] theorem frontalSlice_smul [SMul S R] (c : S) (A : Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) :
    frontalSlice (c • A) k = c • frontalSlice A k := by rfl
@[simp] theorem ofFrontalSlices_smul [SMul S R] (c : S)
    (F : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    ofFrontalSlices (c • F) = c • ofFrontalSlices F := by rfl
@[simp] theorem tubeFiber_smul [SMul S R] (c : S) (A : Tensor3 n₁ n₂ n₃ R)
    (i : Fin n₁) (j : Fin n₂) : tubeFiber (c • A) i j = c • tubeFiber A i j := by rfl
@[simp] theorem frontalSlice_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Tensor3 n₁ n₂ n₃ R) (k : Fin n₃) :
    frontalSlice (∑ x ∈ s, f x) k = ∑ x ∈ s, frontalSlice (f x) k := by
  ext i j; simp [Finset.sum_apply, Matrix.sum_apply]
@[simp] theorem ofFrontalSlices_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    ofFrontalSlices (∑ x ∈ s, f x) = ∑ x ∈ s, ofFrontalSlices (f x) := by
  funext i j k; simp [Finset.sum_apply, Matrix.sum_apply]
@[simp] theorem tubeFiber_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (∑ x ∈ s, f x) i j = ∑ x ∈ s, tubeFiber (f x) i j := by
  funext u v k; simp [Finset.sum_apply]

/-- `R`-linear equivalence `Tensor3 1 1 n₃ R ≃ₗ[R] (Fin n₃ → R)` realizing `\mathrm{vec}`. -/
def tubeVecLinearEquiv [Semiring R] : Tensor3 1 1 n₃ R ≃ₗ[R] (Fin n₃ → R) :=
  { toFun := tubeVec, invFun := ofTubeVec, left_inv := ofTubeVec_tubeVec,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem tubeVecLinearEquiv_apply [Semiring R] (t : Tensor3 1 1 n₃ R) :
    tubeVecLinearEquiv t = tubeVec t := by rfl
@[simp] theorem tubeVecLinearEquiv_symm_apply [Semiring R] (v : Fin n₃ → R) :
    tubeVecLinearEquiv.symm v = ofTubeVec v := by rfl

end Partitions

section TensorFrobNorm

variable {n₁ n₂ n₃ : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The Frobenius norm `√(∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2)` of an order-`3` tensor over `𝕜`. -/
noncomputable def tensorFrobNorm (A : Tensor3 n₁ n₂ n₃ 𝕜) : ℝ :=
  Real.sqrt (∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, ‖A i j k‖ ^ 2)
theorem tensorFrobNorm_def (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm A = Real.sqrt (∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, ‖A i j k‖ ^ 2) := by
  rfl

/-- `tensorFrobNorm` is unconditionally nonnegative. -/
theorem tensorFrobNorm_nonneg (A : Tensor3 n₁ n₂ n₃ 𝕜) : 0 ≤ tensorFrobNorm A := Real.sqrt_nonneg _

/-- Squared Frobenius norm of an order-`3` tensor as the triple sum of squared entry norms. -/
theorem tensorFrobNorm_sq (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm A ^ 2 = ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, ‖A i j k‖ ^ 2 :=
  Real.sq_sqrt <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius norm of an order-`3` tensor as the sum of squared frontal-slice norms. -/
theorem tensorFrobNorm_sq_eq_sum_frontalSlice (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm A ^ 2 = ∑ k : Fin n₃, matrixFrobNorm (frontalSlice A k) ^ 2 := by
  rw [tensorFrobNorm_sq]
  simp_rw [matrixFrobNorm_sq, frontalSlice_apply,
    Finset.sum_comm (f := fun (j : Fin n₂) (k : Fin n₃) ↦ ‖A _ j k‖ ^ 2)]
  exact Finset.sum_comm

@[simp] theorem tensorFrobNorm_zero : tensorFrobNorm (0 : Tensor3 n₁ n₂ n₃ 𝕜) = 0 := by
  simp [tensorFrobNorm_def]

@[simp] theorem tensorFrobNorm_eq_zero_iff {A : Tensor3 n₁ n₂ n₃ 𝕜} :
    tensorFrobNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ eq_of_frontalSlice_eq fun k ↦ ?_, fun h ↦ h ▸ tensorFrobNorm_zero⟩
  have hsq : ∑ l : Fin n₃, matrixFrobNorm (frontalSlice A l) ^ 2 = 0 := by
    rw [← tensorFrobNorm_sq_eq_sum_frontalSlice, h, sq, mul_zero]
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq k (Finset.mem_univ k)
  exact matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hk)

@[simp] theorem tensorFrobNorm_neg (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm (-A) = tensorFrobNorm A := by simp [tensorFrobNorm_def]

/-- Scalar homogeneity of `tensorFrobNorm`. -/
theorem tensorFrobNorm_smul (c : 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm (c • A) = ‖c‖ * tensorFrobNorm A := by
  rw [tensorFrobNorm_def, tensorFrobNorm_def, ← Real.sqrt_sq (norm_nonneg c),
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; simp_rw [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]

/-- Triangle inequality for `tensorFrobNorm`. -/
theorem tensorFrobNorm_add_le (A B : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm (A + B) ≤ tensorFrobNorm A + tensorFrobNorm B := by
  let flat : Tensor3 n₁ n₂ n₃ 𝕜 → Matrix (Fin n₁ × Fin n₂) (Fin n₃) 𝕜 :=
    fun X ↦ Matrix.of fun p k ↦ X p.1 p.2 k
  have hflat (X : Tensor3 n₁ n₂ n₃ 𝕜) : tensorFrobNorm X = matrixFrobNorm (flat X) := by
    refine (sq_eq_sq₀ (tensorFrobNorm_nonneg X) (matrixFrobNorm_nonneg (flat X))).mp ?_
    rw [tensorFrobNorm_sq, matrixFrobNorm_sq, Fintype.sum_prod_type]; rfl
  rw [hflat (A + B), hflat A, hflat B]; exact matrixFrobNorm_add_le (flat A) (flat B)

/-- Squared Frobenius norm of the `(i, j)`-th tube fiber as the mode-`3` sum of squared norms. -/
theorem tensorFrobNorm_tubeFiber_sq (A : Tensor3 n₁ n₂ n₃ 𝕜) (i : Fin n₁) (j : Fin n₂) :
    tensorFrobNorm (tubeFiber A i j) ^ 2 = ∑ k : Fin n₃, ‖A i j k‖ ^ 2 := by
  rw [tensorFrobNorm_sq]; simp

/-- Squared Frobenius norm of `A` as the double sum of squared tube-fiber Frobenius norms. -/
theorem tensorFrobNorm_sq_eq_sum_tubeFiber (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    tensorFrobNorm A ^ 2 = ∑ i : Fin n₁, ∑ j : Fin n₂, tensorFrobNorm (tubeFiber A i j) ^ 2 := by
  rw [tensorFrobNorm_sq]; simp_rw [tensorFrobNorm_tubeFiber_sq]

end TensorFrobNorm

/-! ### 2. Mode-1, Mode-2, and Mode-3 Unfoldings and Mode Products -/

private def colMajorEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.1 + p.2.1 * m, by
    calc p.1.1 + p.2.1 * m < m + p.2.1 * m := Nat.add_lt_add_right p.1.2 _
      _ = (p.2.1 + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.2.2)
      _ = m * n := Nat.mul_comm n m⟩
  invFun q :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at q; exact q.elim0
    (⟨q.1 % m, Nat.mod_lt q.1 hm⟩,
      ⟨q.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr (q.2.trans_eq (Nat.mul_comm m n))⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hm : 0 < m := i.pos
    ext <;> dsimp
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    · rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.2, Nat.zero_add]
  right_inv q := by ext; dsimp; rw [Nat.mul_comm (q.1 / m) m]; exact Nat.mod_add_div q.1 m

section Unfoldings

variable {n₁ n₂ n₃ : ℕ} {R : Type*}

/-- Column-major index bijection `Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂)` sending `(i, j)` to
`i + j * n₁` (`0`-indexed version of `J(i, j) = i + (j - 1) n₁`). -/
def mode3ColEquiv (n₁ n₂ : ℕ) : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := colMajorEquiv n₁ n₂
@[simp, grind =] theorem val_mode3ColEquiv (n₁ n₂ : ℕ) (i : Fin n₁) (j : Fin n₂) :
    ((mode3ColEquiv n₁ n₂ (i, j)) : ℕ) = i.1 + j.1 * n₁ := by rfl

/-- Mode-`3` unfolding `A_{(3)} ∈ R^{n₃ × (n₁ n₂)}` of an order-`3` tensor `A`. -/
def mode3Unfold (A : Tensor3 n₁ n₂ n₃ R) : Matrix (Fin n₃) (Fin (n₁ * n₂)) R :=
  Matrix.of fun k q ↦ A ((mode3ColEquiv n₁ n₂).symm q).1 ((mode3ColEquiv n₁ n₂).symm q).2 k
theorem mode3Unfold_def (A : Tensor3 n₁ n₂ n₃ R) : mode3Unfold A = Matrix.of fun k q ↦
    A ((mode3ColEquiv n₁ n₂).symm q).1 ((mode3ColEquiv n₁ n₂).symm q).2 k := by rfl
@[simp, grind =] theorem mode3Unfold_apply (A : Tensor3 n₁ n₂ n₃ R)
    (k : Fin n₃) (q : Fin (n₁ * n₂)) : mode3Unfold A k q =
      A ((mode3ColEquiv n₁ n₂).symm q).1 ((mode3ColEquiv n₁ n₂).symm q).2 k := by rfl

/-- Mode-`3` folding `\mathrm{fold}_{(3)}`, inverse to `mode3Unfold`. -/
def mode3Fold (M : Matrix (Fin n₃) (Fin (n₁ * n₂)) R) : Tensor3 n₁ n₂ n₃ R :=
  fun i j k ↦ M k (mode3ColEquiv n₁ n₂ (i, j))
theorem mode3Fold_def (M : Matrix (Fin n₃) (Fin (n₁ * n₂)) R) :
    mode3Fold M = fun i j k ↦ M k (mode3ColEquiv n₁ n₂ (i, j)) := by rfl
@[simp, grind =] theorem mode3Fold_apply (M : Matrix (Fin n₃) (Fin (n₁ * n₂)) R)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    mode3Fold M i j k = M k (mode3ColEquiv n₁ n₂ (i, j)) := by rfl

/-- Column `mode3ColEquiv n₁ n₂ (i, j)` of `mode3Unfold A` equals the vectorized `(i, j)` tube. -/
theorem mode3Unfold_col_eq_tubeVec (A : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (j : Fin n₂) :
    (mode3Unfold A).col (mode3ColEquiv n₁ n₂ (i, j)) = tubeVec (tubeFiber A i j) := by
  funext k; simp [Matrix.col]

@[simp, grind =] theorem mode3Fold_mode3Unfold (A : Tensor3 n₁ n₂ n₃ R) :
    mode3Fold (mode3Unfold A) = A := by funext i j k; simp
@[simp, grind =] theorem mode3Unfold_mode3Fold (M : Matrix (Fin n₃) (Fin (n₁ * n₂)) R) :
    mode3Unfold (mode3Fold M) = M := by ext k q; simp

/-- Column-major index bijection `Fin n₂ × Fin n₃ ≃ Fin (n₂ * n₃)` for mode-`1` unfolding. -/
def mode1ColEquiv (n₂ n₃ : ℕ) : Fin n₂ × Fin n₃ ≃ Fin (n₂ * n₃) := colMajorEquiv n₂ n₃
@[simp, grind =] theorem val_mode1ColEquiv (n₂ n₃ : ℕ) (j : Fin n₂) (k : Fin n₃) :
    ((mode1ColEquiv n₂ n₃ (j, k)) : ℕ) = j.1 + k.1 * n₂ := by rfl

/-- Mode-`1` unfolding `A_{(1)} ∈ R^{n₁ × (n₂ n₃)}` of an order-`3` tensor `A`. -/
def mode1Unfold (A : Tensor3 n₁ n₂ n₃ R) : Matrix (Fin n₁) (Fin (n₂ * n₃)) R :=
  Matrix.of fun i q ↦ A i ((mode1ColEquiv n₂ n₃).symm q).1 ((mode1ColEquiv n₂ n₃).symm q).2
theorem mode1Unfold_def (A : Tensor3 n₁ n₂ n₃ R) : mode1Unfold A = Matrix.of fun i q ↦
    A i ((mode1ColEquiv n₂ n₃).symm q).1 ((mode1ColEquiv n₂ n₃).symm q).2 := by rfl
@[simp, grind =] theorem mode1Unfold_apply (A : Tensor3 n₁ n₂ n₃ R)
    (i : Fin n₁) (q : Fin (n₂ * n₃)) : mode1Unfold A i q =
      A i ((mode1ColEquiv n₂ n₃).symm q).1 ((mode1ColEquiv n₂ n₃).symm q).2 := by rfl

/-- Mode-`1` folding `\mathrm{fold}_{(1)}`, inverse to `mode1Unfold`. -/
def mode1Fold (M : Matrix (Fin n₁) (Fin (n₂ * n₃)) R) : Tensor3 n₁ n₂ n₃ R :=
  fun i j k ↦ M i (mode1ColEquiv n₂ n₃ (j, k))
theorem mode1Fold_def (M : Matrix (Fin n₁) (Fin (n₂ * n₃)) R) :
    mode1Fold M = fun i j k ↦ M i (mode1ColEquiv n₂ n₃ (j, k)) := by rfl
@[simp, grind =] theorem mode1Fold_apply (M : Matrix (Fin n₁) (Fin (n₂ * n₃)) R)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    mode1Fold M i j k = M i (mode1ColEquiv n₂ n₃ (j, k)) := by rfl
@[simp, grind =] theorem mode1Fold_mode1Unfold (A : Tensor3 n₁ n₂ n₃ R) :
    mode1Fold (mode1Unfold A) = A := by funext i j k; simp
@[simp, grind =] theorem mode1Unfold_mode1Fold (M : Matrix (Fin n₁) (Fin (n₂ * n₃)) R) :
    mode1Unfold (mode1Fold M) = M := by ext i q; simp

/-- Column-major index bijection `Fin n₁ × Fin n₃ ≃ Fin (n₁ * n₃)` for mode-`2` unfolding. -/
def mode2ColEquiv (n₁ n₃ : ℕ) : Fin n₁ × Fin n₃ ≃ Fin (n₁ * n₃) := colMajorEquiv n₁ n₃
@[simp, grind =] theorem val_mode2ColEquiv (n₁ n₃ : ℕ) (i : Fin n₁) (k : Fin n₃) :
    ((mode2ColEquiv n₁ n₃ (i, k)) : ℕ) = i.1 + k.1 * n₁ := by rfl

/-- Mode-`2` unfolding `A_{(2)} ∈ R^{n₂ × (n₁ n₃)}` of an order-`3` tensor `A`. -/
def mode2Unfold (A : Tensor3 n₁ n₂ n₃ R) : Matrix (Fin n₂) (Fin (n₁ * n₃)) R :=
  Matrix.of fun j q ↦ A ((mode2ColEquiv n₁ n₃).symm q).1 j ((mode2ColEquiv n₁ n₃).symm q).2
theorem mode2Unfold_def (A : Tensor3 n₁ n₂ n₃ R) : mode2Unfold A = Matrix.of fun j q ↦
    A ((mode2ColEquiv n₁ n₃).symm q).1 j ((mode2ColEquiv n₁ n₃).symm q).2 := by rfl
@[simp, grind =] theorem mode2Unfold_apply (A : Tensor3 n₁ n₂ n₃ R)
    (j : Fin n₂) (q : Fin (n₁ * n₃)) : mode2Unfold A j q =
      A ((mode2ColEquiv n₁ n₃).symm q).1 j ((mode2ColEquiv n₁ n₃).symm q).2 := by rfl

/-- Mode-`2` folding `\mathrm{fold}_{(2)}`, inverse to `mode2Unfold`. -/
def mode2Fold (M : Matrix (Fin n₂) (Fin (n₁ * n₃)) R) : Tensor3 n₁ n₂ n₃ R :=
  fun i j k ↦ M j (mode2ColEquiv n₁ n₃ (i, k))
theorem mode2Fold_def (M : Matrix (Fin n₂) (Fin (n₁ * n₃)) R) :
    mode2Fold M = fun i j k ↦ M j (mode2ColEquiv n₁ n₃ (i, k)) := by rfl
@[simp, grind =] theorem mode2Fold_apply (M : Matrix (Fin n₂) (Fin (n₁ * n₃)) R)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    mode2Fold M i j k = M j (mode2ColEquiv n₁ n₃ (i, k)) := by rfl
@[simp, grind =] theorem mode2Fold_mode2Unfold (A : Tensor3 n₁ n₂ n₃ R) :
    mode2Fold (mode2Unfold A) = A := by funext i j k; simp
@[simp, grind =] theorem mode2Unfold_mode2Fold (M : Matrix (Fin n₂) (Fin (n₁ * n₃)) R) :
    mode2Unfold (mode2Fold M) = M := by ext j q; simp

end Unfoldings

section UnfoldLinearEquiv

variable {n₁ n₂ n₃ : ℕ} {R : Type*} [Semiring R]

/-- `R`-linear equivalence `Tensor3 n₁ n₂ n₃ R ≃ₗ[R] Matrix (Fin n₃) (Fin (n₁ * n₂)) R`. -/
def mode3UnfoldLinearEquiv : Tensor3 n₁ n₂ n₃ R ≃ₗ[R] Matrix (Fin n₃) (Fin (n₁ * n₂)) R :=
  { toFun := mode3Unfold, invFun := mode3Fold, left_inv := mode3Fold_mode3Unfold,
    right_inv := mode3Unfold_mode3Fold, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem mode3UnfoldLinearEquiv_apply (A : Tensor3 n₁ n₂ n₃ R) :
    mode3UnfoldLinearEquiv A = mode3Unfold A := by rfl
@[simp] theorem mode3UnfoldLinearEquiv_symm_apply (M : Matrix (Fin n₃) (Fin (n₁ * n₂)) R) :
    mode3UnfoldLinearEquiv.symm M = mode3Fold M := by rfl

/-- `R`-linear equivalence `Tensor3 n₁ n₂ n₃ R ≃ₗ[R] Matrix (Fin n₁) (Fin (n₂ * n₃)) R`. -/
def mode1UnfoldLinearEquiv : Tensor3 n₁ n₂ n₃ R ≃ₗ[R] Matrix (Fin n₁) (Fin (n₂ * n₃)) R :=
  { toFun := mode1Unfold, invFun := mode1Fold, left_inv := mode1Fold_mode1Unfold,
    right_inv := mode1Unfold_mode1Fold, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem mode1UnfoldLinearEquiv_apply (A : Tensor3 n₁ n₂ n₃ R) :
    mode1UnfoldLinearEquiv A = mode1Unfold A := by rfl
@[simp] theorem mode1UnfoldLinearEquiv_symm_apply (M : Matrix (Fin n₁) (Fin (n₂ * n₃)) R) :
    mode1UnfoldLinearEquiv.symm M = mode1Fold M := by rfl

/-- `R`-linear equivalence `Tensor3 n₁ n₂ n₃ R ≃ₗ[R] Matrix (Fin n₂) (Fin (n₁ * n₃)) R`. -/
def mode2UnfoldLinearEquiv : Tensor3 n₁ n₂ n₃ R ≃ₗ[R] Matrix (Fin n₂) (Fin (n₁ * n₃)) R :=
  { toFun := mode2Unfold, invFun := mode2Fold, left_inv := mode2Fold_mode2Unfold,
    right_inv := mode2Unfold_mode2Fold, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem mode2UnfoldLinearEquiv_apply (A : Tensor3 n₁ n₂ n₃ R) :
    mode2UnfoldLinearEquiv A = mode2Unfold A := by rfl
@[simp] theorem mode2UnfoldLinearEquiv_symm_apply (M : Matrix (Fin n₂) (Fin (n₁ * n₃)) R) :
    mode2UnfoldLinearEquiv.symm M = mode2Fold M := by rfl

end UnfoldLinearEquiv

section UnfoldFrobNorm

variable {n₁ n₂ n₃ : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_equiv_prod {a b : ℕ} (e : Fin a × Fin b ≃ Fin (a * b))
    (f : Fin (a * b) → ℝ) :
    ∑ q : Fin (a * b), f q = ∑ i : Fin a, ∑ j : Fin b, f (e (i, j)) := by
  rw [← e.sum_comp, Fintype.sum_prod_type]

/-- Mode-`3` unfolding preserves the Frobenius norm: `‖A_{(3)}‖_F = ‖A‖_F`. -/
theorem matrixFrobNorm_mode3Unfold (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    matrixFrobNorm (mode3Unfold A) = tensorFrobNorm A := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq, tensorFrobNorm_sq]
  simp_rw [sum_equiv_prod (mode3ColEquiv n₁ n₂), mode3Unfold_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Mode-`1` unfolding preserves the Frobenius norm: `‖A_{(1)}‖_F = ‖A‖_F`. -/
theorem matrixFrobNorm_mode1Unfold (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    matrixFrobNorm (mode1Unfold A) = tensorFrobNorm A := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq, tensorFrobNorm_sq]
  simp_rw [sum_equiv_prod (mode1ColEquiv n₂ n₃), mode1Unfold_apply, Equiv.symm_apply_apply]

/-- Mode-`2` unfolding preserves the Frobenius norm: `‖A_{(2)}‖_F = ‖A‖_F`. -/
theorem matrixFrobNorm_mode2Unfold (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    matrixFrobNorm (mode2Unfold A) = tensorFrobNorm A := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq, tensorFrobNorm_sq]
  simp_rw [sum_equiv_prod (mode2ColEquiv n₁ n₃), mode2Unfold_apply, Equiv.symm_apply_apply]
  exact Finset.sum_comm

end UnfoldFrobNorm

section ModeProducts

variable {n₁ n₂ n₃ p p₁ p₂ q : ℕ} {R S : Type*}

section Semiring

variable [Semiring R]

/-- The mode-`3` product `A ×₃ M = \mathrm{fold}_{(3)}(M A_{(3)})`. -/
def mode3Prod (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) : Tensor3 n₁ n₂ p R :=
  mode3Fold (M * mode3Unfold A)
theorem mode3Prod_def (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod A M = mode3Fold (M * mode3Unfold A) := by rfl
@[simp] theorem mode3Unfold_mode3Prod (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Unfold (mode3Prod A M) = M * mode3Unfold A := mode3Unfold_mode3Fold _
@[simp, grind =] theorem mode3Prod_apply (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R)
    (i : Fin n₁) (j : Fin n₂) (l : Fin p) :
    mode3Prod A M i j l = ∑ k : Fin n₃, M l k * A i j k := by simp [mode3Prod_def, Matrix.mul_apply]

/-- Each frontal slice of `mode3Prod A M` is a linear combination of the frontal slices of `A`. -/
theorem frontalSlice_mode3Prod (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R)
    (l : Fin p) : frontalSlice (mode3Prod A M) l = ∑ k : Fin n₃, M l k • frontalSlice A k := by
  ext i j; simp [Matrix.sum_apply, smul_eq_mul]

/-- Mode-`3` product commutes with extracting the `(i, j)`-th tube fiber. -/
theorem tubeFiber_mode3Prod (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R)
    (i : Fin n₁) (j : Fin n₂) :
    tubeFiber (mode3Prod A M) i j = mode3Prod (tubeFiber A i j) M := by funext u v l; simp

/-- Mode-`3` product acts on vectorized tube fibers by matrix-vector multiplication `M *ᵥ ·`. -/
theorem tubeVec_tubeFiber_mode3Prod (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R)
    (i : Fin n₁) (j : Fin n₂) :
    tubeVec (tubeFiber (mode3Prod A M) i j) = M *ᵥ tubeVec (tubeFiber A i j) := by
  funext l; simp [Matrix.mulVec, dotProduct]

@[simp] theorem mode3Prod_one (A : Tensor3 n₁ n₂ n₃ R) :
    mode3Prod A (1 : Matrix (Fin n₃) (Fin n₃) R) = A := by
  rw [mode3Prod_def, Matrix.one_mul, mode3Fold_mode3Unfold]

/-- Sequential mode-`3` products compose contravariantly: `(A ×₃ M₁) ×₃ M₂ = A ×₃ (M₂ * M₁)`. -/
theorem mode3Prod_mode3Prod (A : Tensor3 n₁ n₂ n₃ R)
    (M₁ : Matrix (Fin p) (Fin n₃) R) (M₂ : Matrix (Fin q) (Fin p) R) :
    mode3Prod (mode3Prod A M₁) M₂ = mode3Prod A (M₂ * M₁) := by
  rw [mode3Prod_def, mode3Unfold_mode3Prod, ← Matrix.mul_assoc, ← mode3Prod_def]

@[simp] theorem mode3Prod_zero_left (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (0 : Tensor3 n₁ n₂ n₃ R) M = 0 := by funext i j l; simp
@[simp] theorem mode3Prod_zero_right (A : Tensor3 n₁ n₂ n₃ R) :
    mode3Prod A (0 : Matrix (Fin p) (Fin n₃) R) = 0 := by funext i j l; simp
/-- Left additivity of `mode3Prod`. -/
theorem mode3Prod_add_left (A B : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (A + B) M = mode3Prod A M + mode3Prod B M := by
  funext i j l; simp [mul_add, Finset.sum_add_distrib]
/-- Right additivity of `mode3Prod`. -/
theorem mode3Prod_add_right (A : Tensor3 n₁ n₂ n₃ R) (M₁ M₂ : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod A (M₁ + M₂) = mode3Prod A M₁ + mode3Prod A M₂ := by
  funext i j l; simp [add_mul, Finset.sum_add_distrib]
/-- Scalar-left compatibility of `mode3Prod`. -/
theorem mode3Prod_smul_left [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (c • A) M = c • mode3Prod A M := by
  funext i j l; simp [mul_smul_comm, Finset.smul_sum]
/-- Scalar-right compatibility of `mode3Prod`. -/
theorem mode3Prod_smul_right [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod A (c • M) = c • mode3Prod A M := by
  funext i j l; simp [smul_mul_assoc, Finset.smul_sum]
/-- Finite-sum linearity of `mode3Prod` in the tensor argument. -/
theorem mode3Prod_sum_left {ι : Type*} (s : Finset ι) (f : ι → Tensor3 n₁ n₂ n₃ R)
    (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (∑ x ∈ s, f x) M = ∑ x ∈ s, mode3Prod (f x) M := by
  funext i j l
  simp only [mode3Prod_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The mode-`1` product `A ×₁ M₁ = \mathrm{fold}_{(1)}(M₁ A_{(1)})`. -/
def mode1Prod (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) : Tensor3 p₁ n₂ n₃ R :=
  mode1Fold (M₁ * mode1Unfold A)
theorem mode1Prod_def (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod A M₁ = mode1Fold (M₁ * mode1Unfold A) := by rfl
@[simp] theorem mode1Unfold_mode1Prod (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Unfold (mode1Prod A M₁) = M₁ * mode1Unfold A := mode1Unfold_mode1Fold _
@[simp, grind =] theorem mode1Prod_apply (A : Tensor3 n₁ n₂ n₃ R)
    (M₁ : Matrix (Fin p₁) (Fin n₁) R) (i' : Fin p₁) (j : Fin n₂) (k : Fin n₃) :
    mode1Prod A M₁ i' j k = ∑ i : Fin n₁, M₁ i' i * A i j k := by
  simp [mode1Prod_def, Matrix.mul_apply]

/-- Mode-`1` product multiplies every frontal slice on the left by `M₁`. -/
@[simp] theorem frontalSlice_mode1Prod (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R)
    (k : Fin n₃) : frontalSlice (mode1Prod A M₁) k = M₁ * frontalSlice A k := by
  ext i' j; simp [Matrix.mul_apply]

@[simp] theorem mode1Prod_one (A : Tensor3 n₁ n₂ n₃ R) :
    mode1Prod A (1 : Matrix (Fin n₁) (Fin n₁) R) = A := by
  rw [mode1Prod_def, Matrix.one_mul, mode1Fold_mode1Unfold]

/-- Sequential mode-`1` products compose via `(A ×₁ M₁) ×₁ M₂ = A ×₁ (M₂ * M₁)`. -/
theorem mode1Prod_mode1Prod (A : Tensor3 n₁ n₂ n₃ R)
    (M₁ : Matrix (Fin p₁) (Fin n₁) R) (M₂ : Matrix (Fin q) (Fin p₁) R) :
    mode1Prod (mode1Prod A M₁) M₂ = mode1Prod A (M₂ * M₁) := by
  rw [mode1Prod_def, mode1Unfold_mode1Prod, ← Matrix.mul_assoc, ← mode1Prod_def]

@[simp] theorem mode1Prod_zero_left (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod (0 : Tensor3 n₁ n₂ n₃ R) M₁ = 0 := by funext i' j k; simp
@[simp] theorem mode1Prod_zero_right (A : Tensor3 n₁ n₂ n₃ R) :
    mode1Prod A (0 : Matrix (Fin p₁) (Fin n₁) R) = 0 := by funext i' j k; simp
/-- Left additivity of `mode1Prod`. -/
theorem mode1Prod_add_left (A B : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod (A + B) M₁ = mode1Prod A M₁ + mode1Prod B M₁ := by
  funext i' j k; simp [mul_add, Finset.sum_add_distrib]
/-- Right additivity of `mode1Prod`. -/
theorem mode1Prod_add_right (A : Tensor3 n₁ n₂ n₃ R) (M₁ M₂ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod A (M₁ + M₂) = mode1Prod A M₁ + mode1Prod A M₂ := by
  funext i' j k; simp [add_mul, Finset.sum_add_distrib]
/-- Scalar-left compatibility of `mode1Prod`. -/
theorem mode1Prod_smul_left [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod (c • A) M₁ = c • mode1Prod A M₁ := by
  funext i' j k; simp [mul_smul_comm, Finset.smul_sum]
/-- Scalar-right compatibility of `mode1Prod`. -/
theorem mode1Prod_smul_right [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod A (c • M₁) = c • mode1Prod A M₁ := by
  funext i' j k; simp [smul_mul_assoc, Finset.smul_sum]
/-- Finite-sum linearity of `mode1Prod` in the tensor argument. -/
theorem mode1Prod_sum_left {ι : Type*} (s : Finset ι) (f : ι → Tensor3 n₁ n₂ n₃ R)
    (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod (∑ x ∈ s, f x) M₁ = ∑ x ∈ s, mode1Prod (f x) M₁ := by
  funext i' j k
  simp only [mode1Prod_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The mode-`2` product `A ×₂ M₂ = \mathrm{fold}_{(2)}(M₂ A_{(2)})`. -/
def mode2Prod (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) : Tensor3 n₁ p₂ n₃ R :=
  mode2Fold (M₂ * mode2Unfold A)
theorem mode2Prod_def (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod A M₂ = mode2Fold (M₂ * mode2Unfold A) := by rfl
@[simp] theorem mode2Unfold_mode2Prod (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Unfold (mode2Prod A M₂) = M₂ * mode2Unfold A := mode2Unfold_mode2Fold _
@[simp, grind =] theorem mode2Prod_apply (A : Tensor3 n₁ n₂ n₃ R)
    (M₂ : Matrix (Fin p₂) (Fin n₂) R) (i : Fin n₁) (j' : Fin p₂) (k : Fin n₃) :
    mode2Prod A M₂ i j' k = ∑ j : Fin n₂, M₂ j' j * A i j k := by
  simp [mode2Prod_def, Matrix.mul_apply]
@[simp] theorem mode2Prod_one (A : Tensor3 n₁ n₂ n₃ R) :
    mode2Prod A (1 : Matrix (Fin n₂) (Fin n₂) R) = A := by
  rw [mode2Prod_def, Matrix.one_mul, mode2Fold_mode2Unfold]

/-- Sequential mode-`2` products compose via `(A ×₂ M₁) ×₂ M₂ = A ×₂ (M₂ * M₁)`. -/
theorem mode2Prod_mode2Prod (A : Tensor3 n₁ n₂ n₃ R)
    (M₁ : Matrix (Fin p₂) (Fin n₂) R) (M₂ : Matrix (Fin q) (Fin p₂) R) :
    mode2Prod (mode2Prod A M₁) M₂ = mode2Prod A (M₂ * M₁) := by
  rw [mode2Prod_def, mode2Unfold_mode2Prod, ← Matrix.mul_assoc, ← mode2Prod_def]

@[simp] theorem mode2Prod_zero_left (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod (0 : Tensor3 n₁ n₂ n₃ R) M₂ = 0 := by funext i j' k; simp
@[simp] theorem mode2Prod_zero_right (A : Tensor3 n₁ n₂ n₃ R) :
    mode2Prod A (0 : Matrix (Fin p₂) (Fin n₂) R) = 0 := by funext i j' k; simp
/-- Left additivity of `mode2Prod`. -/
theorem mode2Prod_add_left (A B : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod (A + B) M₂ = mode2Prod A M₂ + mode2Prod B M₂ := by
  funext i j' k; simp [mul_add, Finset.sum_add_distrib]
/-- Right additivity of `mode2Prod`. -/
theorem mode2Prod_add_right (A : Tensor3 n₁ n₂ n₃ R) (M₁ M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod A (M₁ + M₂) = mode2Prod A M₁ + mode2Prod A M₂ := by
  funext i j' k; simp [add_mul, Finset.sum_add_distrib]
/-- Scalar-left compatibility of `mode2Prod`. -/
theorem mode2Prod_smul_left [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod (c • A) M₂ = c • mode2Prod A M₂ := by
  funext i j' k; simp [mul_smul_comm, Finset.smul_sum]
/-- Scalar-right compatibility of `mode2Prod`. -/
theorem mode2Prod_smul_right [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod A (c • M₂) = c • mode2Prod A M₂ := by
  funext i j' k; simp [smul_mul_assoc, Finset.smul_sum]
/-- Finite-sum linearity of `mode2Prod` in the tensor argument. -/
theorem mode2Prod_sum_left {ι : Type*} (s : Finset ι) (f : ι → Tensor3 n₁ n₂ n₃ R)
    (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod (∑ x ∈ s, f x) M₂ = ∑ x ∈ s, mode2Prod (f x) M₂ := by
  funext i j' k
  simp only [mode2Prod_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

end Semiring

section Ring

variable [Ring R]

@[simp] theorem mode3Prod_neg_left (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (-A) M = -mode3Prod A M := by funext i j l; simp
@[simp] theorem mode3Prod_neg_right (A : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod A (-M) = -mode3Prod A M := by funext i j l; simp
/-- Left subtraction compatibility of `mode3Prod`. -/
theorem mode3Prod_sub_left (A B : Tensor3 n₁ n₂ n₃ R) (M : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod (A - B) M = mode3Prod A M - mode3Prod B M := by
  rw [sub_eq_add_neg, mode3Prod_add_left, mode3Prod_neg_left, ← sub_eq_add_neg]
/-- Right subtraction compatibility of `mode3Prod`. -/
theorem mode3Prod_sub_right (A : Tensor3 n₁ n₂ n₃ R) (M₁ M₂ : Matrix (Fin p) (Fin n₃) R) :
    mode3Prod A (M₁ - M₂) = mode3Prod A M₁ - mode3Prod A M₂ := by
  rw [sub_eq_add_neg, mode3Prod_add_right, mode3Prod_neg_right, ← sub_eq_add_neg]

@[simp] theorem mode1Prod_neg_left (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod (-A) M₁ = -mode1Prod A M₁ := by funext i' j k; simp
@[simp] theorem mode1Prod_neg_right (A : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod A (-M₁) = -mode1Prod A M₁ := by funext i' j k; simp
/-- Left subtraction compatibility of `mode1Prod`. -/
theorem mode1Prod_sub_left (A B : Tensor3 n₁ n₂ n₃ R) (M₁ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod (A - B) M₁ = mode1Prod A M₁ - mode1Prod B M₁ := by
  rw [sub_eq_add_neg, mode1Prod_add_left, mode1Prod_neg_left, ← sub_eq_add_neg]
/-- Right subtraction compatibility of `mode1Prod`. -/
theorem mode1Prod_sub_right (A : Tensor3 n₁ n₂ n₃ R) (M₁ M₂ : Matrix (Fin p₁) (Fin n₁) R) :
    mode1Prod A (M₁ - M₂) = mode1Prod A M₁ - mode1Prod A M₂ := by
  rw [sub_eq_add_neg, mode1Prod_add_right, mode1Prod_neg_right, ← sub_eq_add_neg]

@[simp] theorem mode2Prod_neg_left (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod (-A) M₂ = -mode2Prod A M₂ := by funext i j' k; simp
@[simp] theorem mode2Prod_neg_right (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod A (-M₂) = -mode2Prod A M₂ := by funext i j' k; simp
/-- Left subtraction compatibility of `mode2Prod`. -/
theorem mode2Prod_sub_left (A B : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod (A - B) M₂ = mode2Prod A M₂ - mode2Prod B M₂ := by
  rw [sub_eq_add_neg, mode2Prod_add_left, mode2Prod_neg_left, ← sub_eq_add_neg]
/-- Right subtraction compatibility of `mode2Prod`. -/
theorem mode2Prod_sub_right (A : Tensor3 n₁ n₂ n₃ R) (M₁ M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode2Prod A (M₁ - M₂) = mode2Prod A M₁ - mode2Prod A M₂ := by
  rw [sub_eq_add_neg, mode2Prod_add_right, mode2Prod_neg_right, ← sub_eq_add_neg]

end Ring

section CommSemiring

variable [CommSemiring R]

/-- Over a commutative semiring, mode-`2` product multiplies every frontal slice on the right by
`M₂ᵀ`. -/
@[simp] theorem frontalSlice_mode2Prod (A : Tensor3 n₁ n₂ n₃ R) (M₂ : Matrix (Fin p₂) (Fin n₂) R)
    (k : Fin n₃) : frontalSlice (mode2Prod A M₂) k = frontalSlice A k * M₂ᵀ := by
  ext i j'; simp [Matrix.mul_apply, mul_comm]

/-- Mode-`1` and mode-`2` products commute over a commutative semiring. -/
theorem mode1Prod_mode2Prod_comm (A : Tensor3 n₁ n₂ n₃ R)
    (M₁ : Matrix (Fin p₁) (Fin n₁) R) (M₂ : Matrix (Fin p₂) (Fin n₂) R) :
    mode1Prod (mode2Prod A M₂) M₁ = mode2Prod (mode1Prod A M₁) M₂ := by
  refine eq_of_frontalSlice_eq fun k ↦ ?_; simp [Matrix.mul_assoc]

/-- Mode-`1` and mode-`3` products commute over a commutative semiring. -/
theorem mode1Prod_mode3Prod_comm (A : Tensor3 n₁ n₂ n₃ R)
    (M₁ : Matrix (Fin p₁) (Fin n₁) R) (M₃ : Matrix (Fin p) (Fin n₃) R) :
    mode1Prod (mode3Prod A M₃) M₁ = mode3Prod (mode1Prod A M₁) M₃ := by
  funext i' j l; simp only [mode1Prod_apply, mode3Prod_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Mode-`2` and mode-`3` products commute over a commutative semiring. -/
theorem mode2Prod_mode3Prod_comm (A : Tensor3 n₁ n₂ n₃ R)
    (M₂ : Matrix (Fin p₂) (Fin n₂) R) (M₃ : Matrix (Fin p) (Fin n₃) R) :
    mode2Prod (mode3Prod A M₃) M₂ = mode3Prod (mode2Prod A M₂) M₃ := by
  funext i j' l; simp only [mode2Prod_apply, mode3Prod_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end CommSemiring

end ModeProducts

end Papers.arxiv_2409_19402
