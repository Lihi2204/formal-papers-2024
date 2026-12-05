module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2402_10557.Defs
public import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Block-Join Matrix Algebra and Determinant Formulas

This submodule of `Papers.arxiv_2402_10557.DeterminantFormula` formalizes the Schur complement
and Sylvester determinant lemmas (`lem2`, `lem3`), the general block-diagonal low-rank perturbation
determinant identity, Theorem 1 (`premain`), and Theorem 2 (`mainn`, `\eqref{maine}`) for
arbitrary weighted/Hermitian block joins (`blockWeightJoin_*`, `blockHmJoin_*`) and `hmJoin`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2402_10557

/-! ### 1. Schur complement and Sylvester determinant lemmas (`lem2`, `lem3`) -/

section SchurSylvester

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- Schur complement determinant with invertible top-left block (Lemma `\ref{lem2}(a)`). -/
theorem det_fromBlocks_topLeft_unit {A : Matrix m m R} (hA : IsUnit A) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  let _ : Invertible A := hA.invertible
  simpa [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ A B C D

/-- Schur complement determinant with invertible bottom-right block (Lemma `\ref{lem2}(b)`). -/
theorem det_fromBlocks_botRight_unit (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    {D : Matrix n n R} (hD : IsUnit D) :
    (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  let _ : Invertible D := hD.invertible
  simpa [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₂₂ A B C D

/-- Sylvester identity `det (1 + U * Vᵀ) = det (1 + Vᵀ * U)` (Lemma `\ref{lem3}(a)`). -/
theorem det_one_add_mul_comm' (U Vmat : Matrix n m R) :
    (1 + U * Vmatᵀ).det = (1 + Vmatᵀ * U).det := by
  have h1 := det_fromBlocks_topLeft_unit (isUnit_one : IsUnit (1 : Matrix m m R)) (-Vmatᵀ) U
    (1 : Matrix n n R)
  have h2 := det_fromBlocks_botRight_unit (1 : Matrix m m R) (-Vmatᵀ) U
    (isUnit_one : IsUnit (1 : Matrix n n R))
  simp only [Matrix.det_one, one_mul, inv_one, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add] at h1 h2
  exact h1.symm.trans h2

/-- Sylvester identity `det (A + U * Vᵀ) = det A * det (1 + Vᵀ * A⁻¹ * U)` for invertible `A`
(Lemma `\ref{lem3}(b)`). -/
theorem det_add_mul_comm' {A : Matrix n n R} (hA : IsUnit A) (U Vmat : Matrix n m R) :
    (A + U * Vmatᵀ).det = A.det * (1 + Vmatᵀ * A⁻¹ * U).det := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : A + U * Vmatᵀ = A * (1 + (A⁻¹ * U) * Vmatᵀ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc A (A⁻¹ * U) Vmatᵀ,
      ← Matrix.mul_assoc A A⁻¹ U, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mul]
  rw [hmul, Matrix.det_mul, det_one_add_mul_comm', ← Matrix.mul_assoc]

end SchurSylvester

/-! ### 2. General block-diagonal low-rank perturbation determinant -/

section BlockPerturbation

variable {ι κ R : Type*} {V : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Fintype κ] [DecidableEq κ] [CommRing R]

/-- Key block-diagonal perturbation determinant identity:
`det (blockDiagonal' A + blockDiagonal' U * K * (blockDiagonal' Vmat)ᵀ)` equals
`(∏ i, (A i).det) * det (1 + blockDiagonal' (fun i ↦ (Vmat i)ᵀ * (A i)⁻¹ * U i) * K)`. -/
theorem det_blockDiagonal_add_mul_blockDiagonal (A : ∀ i, Matrix (V i) (V i) R)
    (hA : ∀ i, IsUnit (A i).det) (U Vmat : ∀ i, Matrix (V i) κ R)
    (K : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) :
    (Matrix.blockDiagonal' A +
        Matrix.blockDiagonal' U * K * (Matrix.blockDiagonal' Vmat)ᵀ).det =
      (∏ i, (A i).det) *
        (1 + Matrix.blockDiagonal' (fun i ↦ (Vmat i)ᵀ * (A i)⁻¹ * U i) * K).det := by
  have hAdiag : IsUnit (Matrix.blockDiagonal' A).det := by
    rw [Matrix.det_blockDiagonal']; exact IsUnit.prod_iff.mpr fun i _ ↦ hA i
  have h1 := Matrix.det_add_mul (Matrix.blockDiagonal' U * K)
    (Matrix.blockDiagonal' Vmat)ᵀ hAdiag
  rw [h1, Matrix.det_blockDiagonal', Matrix.blockDiagonal'_inv hA,
    Matrix.blockDiagonal'_transpose]
  congr 2
  simp only [← Matrix.mul_assoc, Matrix.blockDiagonal'_mul]

/-- Characteristic polynomial of `Matrix.blockDiagonal' M` equals `∏ i, (M i).charpoly`. -/
theorem charpoly_blockDiagonal' (M : ∀ i, Matrix (V i) (V i) R) :
    (Matrix.blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  have hcm : (Matrix.blockDiagonal' M).charmatrix =
      Matrix.blockDiagonal' (fun i ↦ (M i).charmatrix) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; by_cases hab : a = b
      · subst hab; simp [Matrix.charmatrix_apply_eq]
      · simp [hab]
    · have hne : (⟨i, a⟩ : Σ i, V i) ≠ ⟨j, b⟩ := by simp [hij]
      simp [hne, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal']; rfl

end BlockPerturbation

/-! ### 3. Theorem 1 (`premain`, `[msg]` Thm. 2, `\eqref{maineqn}`) -/

section Premain

variable {ι K R : Type*} {V : ι → Type*}

/-- Block matrix `A(M, u, ρ)` from Theorem `\ref{premain}` with diagonal blocks `M i` and
off-diagonal rank-one blocks `ρ i j • u_i v_jᵀ`. -/
def premainMatrix [DecidableEq ι] [Mul R]
    (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R) (ρ : ι → ι → R) :
    Matrix (Σ i, V i) (Σ i, V i) R :=
  Matrix.of fun x y ↦
    if h : x.1 = y.1 then M x.1 x.2 (h ▸ y.2) else ρ x.1 y.1 * u x.1 x.2 * v y.1 y.2

/-- Definitional expansion of `premainMatrix`. -/
theorem premainMatrix_def [DecidableEq ι] [Mul R]
    (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R) (ρ : ι → ι → R) :
    premainMatrix M u v ρ =
      Matrix.of fun x y ↦
        if h : x.1 = y.1 then M x.1 x.2 (h ▸ y.2)
        else ρ x.1 y.1 * u x.1 x.2 * v y.1 y.2 := by rfl

@[simp]
theorem premainMatrix_apply_same [DecidableEq ι] [Mul R]
    (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R) (ρ : ι → ι → R) (i : ι)
    (x y : V i) : premainMatrix M u v ρ ⟨i, x⟩ ⟨i, y⟩ = M i x y := by simp [premainMatrix_def]

@[simp]
theorem premainMatrix_apply_of_ne [DecidableEq ι] [Mul R]
    (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R) (ρ : ι → ι → R) {i j : ι}
    (hij : i ≠ j) (x : V i) (y : V j) :
    premainMatrix M u v ρ ⟨i, x⟩ ⟨j, y⟩ = ρ i j * u i x * v j y := by simp [premainMatrix_def, hij]

@[simp]
theorem premainMatrix_map [DecidableEq ι] [NonAssocSemiring R] {S : Type*} [NonAssocSemiring S]
    (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R) (ρ : ι → ι → R) (f : R →+* S) :
    (premainMatrix M u v ρ).map f =
      premainMatrix (fun i ↦ (M i).map f) (fun i x ↦ f (u i x)) (fun i y ↦ f (v i y))
        (fun i j ↦ f (ρ i j)) := by
  ext ⟨i, x⟩ ⟨j, y⟩; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, map_mul]

private lemma premainMatrix_eq_blockDiagonal [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R) (ρ : ι → ι → R) :
    premainMatrix M u v ρ =
      Matrix.blockDiagonal' M +
        Matrix.blockDiagonal' (fun i ↦ Matrix.replicateCol Unit (u i)) *
          Matrix.of (fun x y : Σ _ : ι, Unit ↦ if x.1 = y.1 then 0 else ρ x.1 y.1) *
          (Matrix.blockDiagonal' (fun i ↦ Matrix.replicateCol Unit (v i)))ᵀ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  have hrow (b : Σ _ : ι, Unit) :
      (Matrix.blockDiagonal' (fun k ↦ Matrix.replicateCol Unit (u k)) *
          Matrix.of (fun a c : Σ _ : ι, Unit ↦ if a.1 = c.1 then 0 else ρ a.1 c.1))
          ⟨i, x⟩ b = u i x * (if i = b.1 then 0 else ρ i b.1) := by
    rcases b with ⟨bi, bu⟩
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
    · simp [Matrix.blockDiagonal'_apply_eq]
    · intro k _ hk; exact Finset.sum_eq_zero fun a _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [Matrix.add_apply, Matrix.mul_apply]; simp_rw [hrow, Matrix.transpose_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single j]
  · simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.blockDiagonal'_apply_eq,
      Matrix.replicateCol_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.blockDiagonal'_apply_ne _ _ _ hij]; ring
  · intro k _ hk; exact Finset.sum_eq_zero fun a _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- Compressed matrix `\widetilde{A}(M, u, ρ)` over `RatFunc K` (Theorem `\ref{premain}`). -/
noncomputable def premainTildeRat [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Field K] (M : ∀ i, Matrix (V i) (V i) K) (u v : ∀ i, V i → K) (ρ : ι → ι → K) :
    Matrix ι ι (RatFunc K) :=
  Matrix.of fun i j ↦
    if i = j then 1
    else -RatFunc.C (ρ i j) *
      ratMainFunc (M i) (Matrix.replicateCol Unit (u i)) (Matrix.replicateCol Unit (v i)) () ()

/-- Definitional expansion of `premainTildeRat`. -/
theorem premainTildeRat_def [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Field K] (M : ∀ i, Matrix (V i) (V i) K) (u v : ∀ i, V i → K) (ρ : ι → ι → K) :
    premainTildeRat M u v ρ =
      Matrix.of fun i j ↦
        if i = j then 1
        else -RatFunc.C (ρ i j) *
          ratMainFunc (M i) (Matrix.replicateCol Unit (u i))
            (Matrix.replicateCol Unit (v i)) () () := by rfl

/-- Scalar specialization of `\widetilde{A}(M, u, ρ)` at `lam : R`. -/
noncomputable def premainTildeScalar [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [CommRing R] (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R)
    (ρ : ι → ι → R) (lam : R) : Matrix ι ι R :=
  Matrix.of fun i j ↦
    if i = j then 1
    else -ρ i j *
      scalarMainFunc (M i) (Matrix.replicateCol Unit (u i))
        (Matrix.replicateCol Unit (v i)) lam () ()

/-- Definitional expansion of `premainTildeScalar`. -/
theorem premainTildeScalar_def [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [CommRing R] (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R) (ρ : ι → ι → R)
    (lam : R) :
    premainTildeScalar M u v ρ lam =
      Matrix.of fun i j ↦
        if i = j then 1
        else -ρ i j *
          scalarMainFunc (M i) (Matrix.replicateCol Unit (u i))
            (Matrix.replicateCol Unit (v i)) lam () () := by rfl

@[simp]
theorem premainTildeRat_apply_same [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [Field K] (M : ∀ i, Matrix (V i) (V i) K) (u v : ∀ i, V i → K)
    (ρ : ι → ι → K) (i : ι) : premainTildeRat M u v ρ i i = 1 := by simp [premainTildeRat_def]

@[simp]
theorem premainTildeRat_apply_of_ne [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [Field K] (M : ∀ i, Matrix (V i) (V i) K) (u v : ∀ i, V i → K)
    (ρ : ι → ι → K) {i j : ι} (hij : i ≠ j) :
    premainTildeRat M u v ρ i j =
      -RatFunc.C (ρ i j) *
        ratMainFunc (M i) (Matrix.replicateCol Unit (u i))
          (Matrix.replicateCol Unit (v i)) () () := by simp [premainTildeRat_def, hij]

@[simp]
theorem premainTildeScalar_apply_same [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [CommRing R] (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R)
    (ρ : ι → ι → R) (lam : R) (i : ι) :
    premainTildeScalar M u v ρ lam i i = 1 := by simp [premainTildeScalar_def]

@[simp]
theorem premainTildeScalar_apply_of_ne [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [CommRing R] (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R)
    (ρ : ι → ι → R) (lam : R) {i j : ι} (hij : i ≠ j) :
    premainTildeScalar M u v ρ lam i j =
      -ρ i j *
        scalarMainFunc (M i) (Matrix.replicateCol Unit (u i))
          (Matrix.replicateCol Unit (v i)) lam () () := by simp [premainTildeScalar_def, hij]

/-- Scalar specialization of Theorem `\ref{premain}` at any `lam : R` for which every block
`lam • 1 - M i` is invertible. -/
theorem premain_det_scalar [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [CommRing R] (M : ∀ i, Matrix (V i) (V i) R) (u v : ∀ i, V i → R)
    (ρ : ι → ι → R) (lam : R) (hlam : ∀ i, IsUnit (lam • (1 : Matrix (V i) (V i) R) - M i)) :
    (lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - premainMatrix M u v ρ).det =
      (∏ i, (lam • (1 : Matrix (V i) (V i) R) - M i).det) *
        (premainTildeScalar M u v ρ lam).det := by
  let U : ∀ i, Matrix (V i) Unit R := fun i ↦ Matrix.replicateCol Unit (u i)
  let Vm : ∀ i, Matrix (V i) Unit R := fun i ↦ Matrix.replicateCol Unit (v i)
  let A : ∀ i, Matrix (V i) (V i) R := fun i ↦ lam • 1 - M i
  let Kr : Matrix (Σ _ : ι, Unit) (Σ _ : ι, Unit) R :=
    Matrix.of fun x y ↦ if x.1 = y.1 then 0 else -ρ x.1 y.1
  have hmat :
      lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - premainMatrix M u v ρ =
        Matrix.blockDiagonal' A +
          Matrix.blockDiagonal' U * Kr * (Matrix.blockDiagonal' Vm)ᵀ := by
    rw [premainMatrix_eq_blockDiagonal]
    have hK : Kr = -Matrix.of (fun a c : Σ _ : ι, Unit ↦ if a.1 = c.1 then 0 else ρ a.1 c.1) := by
      ext a c; by_cases hac : a.1 = c.1 <;> simp [Kr, hac]
    have hA' : lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - Matrix.blockDiagonal' M =
        Matrix.blockDiagonal' A := by
      ext ⟨i, x⟩ ⟨j, y⟩; by_cases hij : i = j
      · subst hij; by_cases hxy : x = y <;> simp [A, hxy]
      · simp [A, hij, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    rw [hK, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg, sub_add_eq_sub_sub, hA']
  rw [hmat, det_blockDiagonal_add_mul_blockDiagonal A
    (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hlam i)) U Vm Kr]
  congr 1
  let e : (Σ _ : ι, Unit) ≃ ι := Equiv.sigmaUnique ι (fun _ ↦ Unit)
  rw [← Matrix.det_reindex_self e]; congr 1; ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [Finset.univ_unique, Finset.sum_singleton, Kr]
    by_cases hij : i = j
    · subst hij; simp [e]
    · simp [e, hij, scalarMainFunc_def, U, Vm, A, mul_comm]
  · intro k _ hk; exact Finset.sum_eq_zero fun a _ ↦ by
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, e]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Theorem `\ref{premain}` (`[msg]` Thm. 2, `\eqref{maineqn}`) over `RatFunc K`:
`det (X • 1 - A(M, u, ρ)) = (∏ i, charpoly (M i)) * det (\widetilde{A}(M, u, ρ))`. -/
theorem premain_det_ratFunc [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [Field K] (M : ∀ i, Matrix (V i) (V i) K) (u v : ∀ i, V i → K)
    (ρ : ι → ι → K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
        (premainMatrix M u v ρ).map RatFunc.C).det =
      (∏ i, algebraMap K[X] (RatFunc K) (M i).charpoly) * (premainTildeRat M u v ρ).det := by
  have hsc := premain_det_scalar (fun i ↦ (M i).map RatFunc.C) (fun i x ↦ RatFunc.C (u i x))
    (fun i y ↦ RatFunc.C (v i y)) (fun i j ↦ RatFunc.C (ρ i j)) (RatFunc.X : RatFunc K)
    (fun i ↦ isUnit_ratFuncCharmatrix (M i))
  rw [premainMatrix_map, hsc]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ det_ratFuncCharmatrix (M i)
  · congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp
    · have hu : Matrix.replicateCol Unit (fun x ↦ RatFunc.C (u i x)) =
          (Matrix.replicateCol Unit (u i)).map RatFunc.C := by ext r c; simp
      have hv : Matrix.replicateCol Unit (fun y ↦ RatFunc.C (v i y)) =
          (Matrix.replicateCol Unit (v i)).map RatFunc.C := by ext r c; simp
      simp only [premainTildeScalar_apply_of_ne _ _ _ _ _ hij,
        premainTildeRat_apply_of_ne _ _ _ _ hij, scalarMainFunc_def, ratMainFunc_def, hu, hv]

end Premain

/-! ### 4. General weighted/Hermitian block-join and Theorem 2 (`mainn`, `\eqref{maine}`) -/

section BlockJoin

variable {ι κ K R : Type*} {V : ι → Type*}

private lemma matrix_map_add {m n R₀ S₀ : Type*} [NonAssocSemiring R₀] [NonAssocSemiring S₀]
    (f : R₀ →+* S₀) (A B : Matrix m n R₀) : (A + B).map f = A.map f + B.map f := by
  ext i j; simp [map_add]

private lemma matrix_map_mul {m n o R₀ S₀ : Type*} [Fintype n] [NonAssocSemiring R₀]
    [NonAssocSemiring S₀] (f : R₀ →+* S₀) (A : Matrix m n R₀) (B : Matrix n o R₀) :
    (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

/-- Block lift of an inter-component coupling matrix `W : Matrix ι ι R` to `Σ _ : ι, κ`,
vanishing on `i = j` and acting entrywise across matching coordinates `a = b`. -/
def joinWeightLift [DecidableEq ι] [DecidableEq κ] [Zero R] (W : Matrix ι ι R) :
    Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R :=
  Matrix.of fun x y ↦ if x.1 ≠ y.1 ∧ x.2 = y.2 then W x.1 y.1 else 0

/-- Definitional expansion of `joinWeightLift`. -/
theorem joinWeightLift_def [DecidableEq ι] [DecidableEq κ] [Zero R] (W : Matrix ι ι R) :
    joinWeightLift W =
      Matrix.of fun (x y : Σ _ : ι, κ) ↦
        if x.1 ≠ y.1 ∧ x.2 = y.2 then W x.1 y.1 else 0 := by rfl

@[simp]
theorem joinWeightLift_apply [DecidableEq ι] [DecidableEq κ] [Zero R] (W : Matrix ι ι R)
    (i j : ι) (a b : κ) :
    joinWeightLift W ⟨i, a⟩ ⟨j, b⟩ = if i ≠ j ∧ a = b then W i j else 0 := by rfl

@[simp]
theorem joinWeightLift_map [DecidableEq ι] [DecidableEq κ] [NonAssocSemiring R]
    {S : Type*} [NonAssocSemiring S] (W : Matrix ι ι R) (f : R →+* S) :
    (joinWeightLift W : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R).map f = joinWeightLift (W.map f) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i ≠ j ∧ a = b <;> simp [h]

@[simp]
theorem joinWeightLift_adjMatrix [DecidableEq ι] [DecidableEq κ] [NonAssocSemiring R]
    (H : SimpleGraph ι) [DecidableRel H.Adj] :
    (joinWeightLift (H.adjMatrix R) : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) = joinAdjLift H R := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp [SimpleGraph.adjMatrix_apply]
  · by_cases hab : a = b <;> simp [hij, hab]

/-- General weighted block-join matrix
`blockDiagonal' M + blockDiagonal' E * joinWeightLift W * (blockDiagonal' E)ᵀ`. -/
def blockWeightJoinMatrix [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (W : Matrix ι ι R) (M : ∀ i, Matrix (V i) (V i) R)
    (E : ∀ i, Matrix (V i) κ R) : Matrix (Σ i, V i) (Σ i, V i) R :=
  Matrix.blockDiagonal' M +
    Matrix.blockDiagonal' E * joinWeightLift W * (Matrix.blockDiagonal' E)ᵀ

/-- Definitional expansion of `blockWeightJoinMatrix`. -/
theorem blockWeightJoinMatrix_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (W : Matrix ι ι R) (M : ∀ i, Matrix (V i) (V i) R)
    (E : ∀ i, Matrix (V i) κ R) :
    blockWeightJoinMatrix W M E =
      Matrix.blockDiagonal' M +
        Matrix.blockDiagonal' E * joinWeightLift W * (Matrix.blockDiagonal' E)ᵀ := by rfl

@[simp]
theorem blockWeightJoinMatrix_map [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] {S : Type*} [CommSemiring S] (W : Matrix ι ι R)
    (M : ∀ i, Matrix (V i) (V i) R) (E : ∀ i, Matrix (V i) κ R) (f : R →+* S) :
    (blockWeightJoinMatrix W M E).map f =
      blockWeightJoinMatrix (W.map f) (fun i ↦ (M i).map f) (fun i ↦ (E i).map f) := by
  rw [blockWeightJoinMatrix_def, blockWeightJoinMatrix_def, matrix_map_add f,
    Matrix.blockDiagonal'_map _ f (map_zero f), matrix_map_mul f, matrix_map_mul f,
    Matrix.blockDiagonal'_map _ f (map_zero f), joinWeightLift_map, Matrix.transpose_map,
    Matrix.blockDiagonal'_map _ f (map_zero f)]

/-- Symmetry/Hermitian preservation for `blockWeightJoinMatrix` over `ℝ`. -/
theorem blockWeightJoinMatrix_isHermitian [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) {M : ∀ i, Matrix (V i) (V i) ℝ}
    (hM : ∀ i, (M i).IsHermitian) (E : ∀ i, Matrix (V i) κ ℝ) :
    (blockWeightJoinMatrix W M E).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    blockWeightJoinMatrix_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hdiag : (Matrix.blockDiagonal' M)ᵀ = Matrix.blockDiagonal' M := by
    rw [Matrix.blockDiagonal'_transpose]; congr 1; funext i
    have hi := (hM i).eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hi
  have hlift : (joinWeightLift W : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) ℝ)ᵀ = joinWeightLift W := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.transpose_apply, joinWeightLift_apply, joinWeightLift_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := fun h ↦ hij h.symm
      by_cases hab : b = a
      · subst hab; simp [hij, hji, hW.apply j i]
      · have hba : a ≠ b := fun h ↦ hab h.symm; simp [hij, hji, hab, hba]
  rw [hdiag, hlift, Matrix.mul_assoc]

/-- General block-$H_m$-join matrix associated to base graph `H`, diagonal blocks `M i`, and
coupling matrices `E i`. -/
abbrev blockJoinMatrix [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (H : SimpleGraph ι) [DecidableRel H.Adj] (M : ∀ i, Matrix (V i) (V i) R)
    (E : ∀ i, Matrix (V i) κ R) : Matrix (Σ i, V i) (Σ i, V i) R :=
  blockWeightJoinMatrix (H.adjMatrix R) M E

/-- Definitional expansion of `blockJoinMatrix`. -/
theorem blockJoinMatrix_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (H : SimpleGraph ι) [DecidableRel H.Adj]
    (M : ∀ i, Matrix (V i) (V i) R) (E : ∀ i, Matrix (V i) κ R) :
    blockJoinMatrix H M E =
      Matrix.blockDiagonal' M +
        Matrix.blockDiagonal' E * (joinAdjLift H R : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) *
          (Matrix.blockDiagonal' E)ᵀ := by
  dsimp only [blockJoinMatrix]; rw [blockWeightJoinMatrix_def, joinWeightLift_adjMatrix]

/-- `(hmJoin H G I).adjMatrix R` equals
`blockJoinMatrix H (fun i ↦ (G i).adjMatrix R) (fun i ↦ indexingMatrix (I i) R)`. -/
theorem hmJoin_adjMatrix_eq_blockJoinMatrix [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) (R : Type*)
    [CommSemiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] :
    (hmJoin H G I).adjMatrix R =
      blockJoinMatrix H (fun i ↦ (G i).adjMatrix R) (fun i ↦ indexingMatrix (I i) R) := by
  rw [hmJoin_adjMatrix, blockJoinMatrix_def]

/-- Hermitian property of `blockJoinMatrix` over `ℝ`. -/
theorem blockJoinMatrix_isHermitian [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : SimpleGraph ι) [DecidableRel H.Adj] {M : ∀ i, Matrix (V i) (V i) ℝ}
    (hM : ∀ i, (M i).IsHermitian) (E : ∀ i, Matrix (V i) κ ℝ) :
    (blockJoinMatrix H M E).IsHermitian :=
  blockWeightJoinMatrix_isHermitian (SimpleGraph.isSymm_adjMatrix H) hM E

/-- Compressed rational main-function matrix `\widetilde{A}` for general weighted block join
over `RatFunc K`. -/
noncomputable def blockWeightJoinTildeRat [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Field K] (W : Matrix ι ι K)
    (M : ∀ i, Matrix (V i) (V i) K) (E : ∀ i, Matrix (V i) κ K) :
    Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) (RatFunc K) :=
  1 - Matrix.blockDiagonal' (fun i ↦ ratMainFuncDiag (M i) (E i)) *
    (joinWeightLift (κ := κ) W).map RatFunc.C

/-- Definitional expansion of `blockWeightJoinTildeRat`. -/
theorem blockWeightJoinTildeRat_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Field K] (W : Matrix ι ι K)
    (M : ∀ i, Matrix (V i) (V i) K) (E : ∀ i, Matrix (V i) κ K) :
    blockWeightJoinTildeRat W M E =
      1 - Matrix.blockDiagonal' (fun i ↦ ratMainFuncDiag (M i) (E i)) *
        (joinWeightLift (κ := κ) W).map RatFunc.C := by rfl

/-- Scalar specialization of `\widetilde{A}` for general weighted block join at `lam : R`. -/
noncomputable def blockWeightJoinTildeScalar [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [CommRing R]
    (W : Matrix ι ι R) (M : ∀ i, Matrix (V i) (V i) R) (E : ∀ i, Matrix (V i) κ R)
    (lam : R) : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R :=
  1 - Matrix.blockDiagonal' (fun i ↦ scalarMainFuncDiag (M i) (E i) lam) *
    joinWeightLift (κ := κ) W

/-- Definitional expansion of `blockWeightJoinTildeScalar`. -/
theorem blockWeightJoinTildeScalar_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [CommRing R] (W : Matrix ι ι R)
    (M : ∀ i, Matrix (V i) (V i) R) (E : ∀ i, Matrix (V i) κ R) (lam : R) :
    blockWeightJoinTildeScalar W M E lam =
      1 - Matrix.blockDiagonal' (fun i ↦ scalarMainFuncDiag (M i) (E i) lam) *
        joinWeightLift (κ := κ) W := by rfl

/-- Compressed rational main-function matrix `\widetilde{A}` for an $H_m$-join
(Theorem `\ref{mainn}`). -/
noncomputable abbrev hmJoinTildeRat [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Field K] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (M : ∀ i, Matrix (V i) (V i) K) (E : ∀ i, Matrix (V i) κ K) :
    Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) (RatFunc K) :=
  blockWeightJoinTildeRat (H.adjMatrix K) M E

/-- Scalar specialization of `\widetilde{A}` for an $H_m$-join at `lam : R`. -/
noncomputable abbrev hmJoinTildeScalar [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [CommRing R] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (M : ∀ i, Matrix (V i) (V i) R) (E : ∀ i, Matrix (V i) κ R)
    (lam : R) : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R :=
  blockWeightJoinTildeScalar (H.adjMatrix R) M E lam

/-- General weighted block-join scalar determinant formula at `lam : R`. -/
theorem blockWeightJoin_det_scalar [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [CommRing R] (W : Matrix ι ι R)
    (M : ∀ i, Matrix (V i) (V i) R) (E : ∀ i, Matrix (V i) κ R) (lam : R)
    (hlam : ∀ i, IsUnit (lam • (1 : Matrix (V i) (V i) R) - M i)) :
    (lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - blockWeightJoinMatrix W M E).det =
      (∏ i, (lam • (1 : Matrix (V i) (V i) R) - M i).det) *
        (blockWeightJoinTildeScalar W M E lam).det := by
  let A : ∀ i, Matrix (V i) (V i) R := fun i ↦ lam • 1 - M i
  have hmat :
      lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - blockWeightJoinMatrix W M E =
        Matrix.blockDiagonal' A +
          Matrix.blockDiagonal' E * (-joinWeightLift (κ := κ) W) *
            (Matrix.blockDiagonal' E)ᵀ := by
    rw [blockWeightJoinMatrix_def]
    have hA' :
        lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - Matrix.blockDiagonal' M =
          Matrix.blockDiagonal' A := by
      ext ⟨i, x⟩ ⟨j, y⟩
      by_cases hij : i = j
      · subst hij; by_cases hxy : x = y <;> simp [A, hxy]
      · simp [A, hij, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    rw [sub_add_eq_sub_sub, hA', sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.neg_mul]
  rw [hmat, det_blockDiagonal_add_mul_blockDiagonal A
    (fun i ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hlam i)) E E (-joinWeightLift (κ := κ) W),
    blockWeightJoinTildeScalar_def]
  simp only [Matrix.mul_neg, ← sub_eq_add_neg, scalarMainFunc_def]
  dsimp only [A]

/-- General weighted block-join determinant formula over `RatFunc K`
(Theorem `\ref{mainn}`, `\eqref{maine}`). -/
theorem blockWeightJoin_det_ratFunc [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Field K] (W : Matrix ι ι K)
    (M : ∀ i, Matrix (V i) (V i) K) (E : ∀ i, Matrix (V i) κ K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
        (blockWeightJoinMatrix W M E).map RatFunc.C).det =
      (∏ i, algebraMap K[X] (RatFunc K) (M i).charpoly) *
        (blockWeightJoinTildeRat W M E).det := by
  have hsc := blockWeightJoin_det_scalar (W.map RatFunc.C) (fun i ↦ (M i).map RatFunc.C)
    (fun i ↦ (E i).map RatFunc.C) (RatFunc.X : RatFunc K)
    (fun i ↦ isUnit_ratFuncCharmatrix (M i))
  rw [blockWeightJoinMatrix_map, hsc]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ det_ratFuncCharmatrix (M i)
  · have hblk :
        (fun i ↦ scalarMainFuncDiag ((M i).map RatFunc.C) ((E i).map RatFunc.C)
            (RatFunc.X : RatFunc K)) =
          (fun i ↦ ratMainFuncDiag (M i) (E i)) := by
      funext i
      change scalarMainFunc _ _ _ _ = ratMainFunc _ _ _
      rw [scalarMainFunc_def, ratMainFunc_def]
    rw [blockWeightJoinTildeScalar_def, blockWeightJoinTildeRat_def, joinWeightLift_map, hblk]

/-- Theorem `\ref{mainn}` (`\eqref{maine}`) for general block matrices `M` over a base graph `H`.
-/
theorem blockHmJoin_det_ratFunc [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Field K] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (M : ∀ i, Matrix (V i) (V i) K) (E : ∀ i, Matrix (V i) κ K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
        (blockJoinMatrix H M E).map RatFunc.C).det =
      (∏ i, algebraMap K[X] (RatFunc K) (M i).charpoly) * (hmJoinTildeRat H M E).det :=
  blockWeightJoin_det_ratFunc (H.adjMatrix K) M E

/-- Scalar specialization of Theorem `\ref{mainn}` for `blockJoinMatrix H M E`. -/
theorem blockHmJoin_det_scalar [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [CommRing R] (H : SimpleGraph ι)
    [DecidableRel H.Adj] (M : ∀ i, Matrix (V i) (V i) R) (E : ∀ i, Matrix (V i) κ R) (lam : R)
    (hlam : ∀ i, IsUnit (lam • (1 : Matrix (V i) (V i) R) - M i)) :
    (lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - blockJoinMatrix H M E).det =
      (∏ i, (lam • (1 : Matrix (V i) (V i) R) - M i).det) *
        (hmJoinTildeScalar H M E lam).det :=
  blockWeightJoin_det_scalar (H.adjMatrix R) M E lam hlam

/-- Theorem `\ref{mainn}` (`\eqref{maine}`) specialized to `hmJoin H G I` over `RatFunc K`. -/
theorem hmJoin_charpoly_ratFunc [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [Field K] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] :
    ((RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
        ((hmJoin H G I).adjMatrix K).map RatFunc.C).det =
      (∏ i, algebraMap K[X] (RatFunc K) ((G i).adjMatrix K).charpoly) *
        (hmJoinTildeRat H (fun i ↦ (G i).adjMatrix K)
          (fun i ↦ indexingMatrix (I i) K)).det := by
  rw [hmJoin_adjMatrix_eq_blockJoinMatrix]
  exact blockHmJoin_det_ratFunc H (fun i ↦ (G i).adjMatrix K) (fun i ↦ indexingMatrix (I i) K)

/-- Scalar specialization of Theorem `\ref{mainn}` for `hmJoin H G I`. -/
theorem hmJoin_det_scalar [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [CommRing R] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] (lam : R)
    (hlam : ∀ i, IsUnit (lam • (1 : Matrix (V i) (V i) R) - (G i).adjMatrix R)) :
    (lam • (1 : Matrix (Σ i, V i) (Σ i, V i) R) - (hmJoin H G I).adjMatrix R).det =
      (∏ i, (lam • (1 : Matrix (V i) (V i) R) - (G i).adjMatrix R).det) *
        (hmJoinTildeScalar H (fun i ↦ (G i).adjMatrix R)
          (fun i ↦ indexingMatrix (I i) R) lam).det := by
  rw [hmJoin_adjMatrix_eq_blockJoinMatrix]
  exact blockHmJoin_det_scalar H (fun i ↦ (G i).adjMatrix R) (fun i ↦ indexingMatrix (I i) R)
    lam hlam

end BlockJoin

end Papers.arxiv_2402_10557
