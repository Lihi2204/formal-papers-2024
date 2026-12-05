module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v2,
   https://arxiv.org/abs/2406.06942v2, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Algebra
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Underlying Tensor Algebras, Transformation Invariances, and Structured Examples

Formalization of Sections 2.4–2.5 and Appendix B (Table 2, Rows 1–3: Identity, DFT, and Summation)
of Elizabeth Newman and Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable
Projection* (`arXiv:2406.06942`), characterizing the commutative matrix subalgebra operators
`TubalArray.tubalAlgMatrix M a = M⁻¹ * Matrix.diagonal (M *ᵥ a) * M`, negation and left
permutation invariances of the `⋆_M`-product, and explicit closed-form algebras for the identity,
unnormalized discrete Fourier transform, and lower-triangular summation transforms.

## Main declarations

* **Vectorized actions & scalar-multiple subalgebra invariance (Section 2.4)**:
  * `tubalMul_eq_vecMul_transpose`: transposed right-action identity
    `tubalMul M a b = a ᵥ* (tubalAlgMatrix M b)ᵀ` (Footnote 2).
  * `tubalAlgMatrix_smul_matrix`, `tubalMatrixSubalgebra_smul`: scaling `M` by a unit scalar `c`
    scales `tubalAlgMatrix (c • M) a = c • tubalAlgMatrix M a` and preserves
    `tubalMatrixSubalgebra`.
* **Negation & permutation invariance of the `⋆_M`-product (Section 2.5)**:
  * `mode3Prod_facewiseProd_neg_transform`, `starM_neg_transform`, `starMFactorChain`,
    `starMFactorChain_neg_transform`, `starMChain_neg_transform`: binary and `q`-factor chain
    sign laws under `M ↦ -M` (Lemma 2.1).
  * `tubalMul_mul_eq_inv_mulVec_tubalMul`, `starM_mul_eq_mode3Prod_starM`,
    `forall_tubalMul_eq_mul_iff_forall_tubalAlgMatrix_eq_diagonal`,
    `forall_tubalAlgMatrix_eq_diagonal_iff_isPermMatrix`,
    `starM_left_mul_eq_iff_isPermMatrix`: reduction of `⋆_{P M}` to `⋆_P` in transform space and
    sharp equivalence with `P.IsPermMatrix` (Theorem 2.2).
* **Identity, DFT, and Summation tensor algebras (Appendix B, Table 2, Rows 1–3)**:
  * `tubalAlgMatrix_one`, `tubalMul_one`, `starM_one`, `tubalAlgMatrix_one_fin_three`.
  * `unnormalizedDFT`, `unnormalizedDFTInv`, `complexDFT`, `tubalAlgMatrix_unnormalizedDFT`,
    `tubalMul_unnormalizedDFT`, `tubalAlgMatrix_complexDFT`, `tubalAlgMatrix_complexDFT_fin_three`.
  * `trilBand`, `lowerTriOnes`, `det_lowerTriOnes`, `tubalAlgMatrix_lowerTriOnes`,
    `tubalAlgMatrix_lowerTriOnes_fin_three`.

## Source correspondence

* `Newman_OptimalTensorAlgebras_ArXiv.tex` (`arXiv:2406.06942`):
  * Section 2.4 (`\label{sec:underlyingAlgebra}`, eq. `\label{eqn:starMtubalVectorized}`, and
    Footnote 2): `TubalArray.tubalMul_eq_mulVec`, `TubalArray.tubalAlgMatrix`,
    `TubalArray.tubalMatrixSubalgebra`, `tubalMul_eq_vecMul_transpose`,
    `tubalAlgMatrix_smul_matrix`, `tubalMatrixSubalgebra_smul`.
  * Section 2.5 (`\label{sec:invariantProduct}`, Lemma 2.1 `\label{lem:starMInvariance}`,
    Theorem 2.2 `\label{thm:starMInvariance}`, eqs. `\label{eq:productOfMatricesMprod}` and
    `\label{eq:pullOutM}`): `mode3Prod_facewiseProd_neg_transform`, `starM_neg_transform`,
    `starMFactorChain_neg_transform`, `starM_mul_eq_mode3Prod_starM`,
    `forall_tubalMul_eq_mul_iff_forall_tubalAlgMatrix_eq_diagonal`,
    `forall_tubalAlgMatrix_eq_diagonal_iff_isPermMatrix`, `starM_left_mul_eq_iff_isPermMatrix`.
* `sections/S_01_underlying_algebra.tex` (`arXiv:2406.06942`):
  * Appendix B (`\label{sec:underlyingStructure}`, Table 2 `\label{tab:underlyingStructure}`):
    * Row 1 (Identity): `tubalAlgMatrix_one`, `tubalMul_one`, `tubalAlgMatrix_one_fin_three`.
    * Row 2 (DFT): `unnormalizedDFT`, `complexDFT`, `tubalAlgMatrix_unnormalizedDFT`,
      `tubalAlgMatrix_complexDFT`, `tubalAlgMatrix_complexDFT_fin_three`.
    * Row 3 (Summation): `trilBand`, `lowerTriOnes`, `tubalAlgMatrix_lowerTriOnes`,
      `tubalAlgMatrix_lowerTriOnes_fin_three`.

## Formalization notes

None (Row 4 of Table 2 `\label{tab:underlyingStructure}` is treated separately in
`Papers/arxiv-2406.06942/FiniteDifferenceAlgebra.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Matrix

/-! ### 1. Section 2.4: Vectorized Right Action & Scalar-Multiple Subalgebra Invariance -/

section VectorizedAndScaling
variable {n₁ p n₂ n₃ R : Type*} [Fintype n₃] [DecidableEq n₃] [CommRing R]

/-- Transposed right-action vectorization identity `tubalMul M a b = a ᵥ* (tubalAlgMatrix M b)ᵀ`
for tubal multiplication. -/
theorem tubalMul_eq_vecMul_transpose (M : Matrix n₃ n₃ R) (a b : n₃ → R) :
    tubalMul M a b = a ᵥ* (tubalAlgMatrix M b)ᵀ := by
  rw [Matrix.vecMul_transpose, ← tubalMul_eq_mulVec, tubalMul_comm]

/-- Scaling an invertible transformation `M` by a unit scalar `c` scales `tubalAlgMatrix` by `c`. -/
theorem tubalAlgMatrix_smul_matrix {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) {c : R} (hc : IsUnit c)
    (a : n₃ → R) : tubalAlgMatrix (c • M) a = c • tubalAlgMatrix M a := by
  let cInv : R := ((hc.unit⁻¹ : Rˣ) : R)
  have hc_mul : c * cInv = 1 := IsUnit.mul_val_inv hc
  have hinv_mul : cInv * c = 1 := IsUnit.val_inv_mul hc
  have hinv : (c • M)⁻¹ = cInv • M⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hinv_mul, Matrix.mul_nonsing_inv M hM,
      one_smul]
  rw [tubalAlgMatrix_def, hinv, Matrix.smul_mulVec, Matrix.diagonal_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← tubalAlgMatrix_def]
  congr 1; rw [hc_mul, mul_one]

/-- Scaling an invertible transformation `M` by a unit scalar `c` leaves the underlying matrix
subalgebra `tubalMatrixSubalgebra` unchanged. -/
theorem tubalMatrixSubalgebra_smul {M : Matrix n₃ n₃ R} (hM : IsUnit M.det) {c : R} (hc : IsUnit c)
    (hcM : IsUnit (c • M).det) :
    tubalMatrixSubalgebra (c • M) hcM = tubalMatrixSubalgebra M hM := by
  ext X; simp only [mem_tubalMatrixSubalgebra_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨c • a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨((hc.unit⁻¹ : Rˣ) : R) • a, ?_⟩⟩
  · rw [tubalAlgMatrix_smul, ← tubalAlgMatrix_smul_matrix hM hc, ha]
  · rw [tubalAlgMatrix_smul_matrix hM hc, tubalAlgMatrix_smul, smul_smul,
      IsUnit.mul_val_inv hc, one_smul, ha]

end VectorizedAndScaling

/-! ### 2. Section 2.5: Negation Law & Left Permutation Invariance of the `⋆_M`-Product -/

section InvarianceTheory
variable {n₁ p m n₂ n₃ R : Type*} [Fintype n₃] [DecidableEq n₃] [CommRing R]

private lemma inv_mul_of_isUnit_det_right {M : Matrix n₃ n₃ R} (P : Matrix n₃ n₃ R)
    (hM : IsUnit M.det) : (P * M)⁻¹ = M⁻¹ * P⁻¹ := by
  by_cases hP : IsUnit P.det
  · exact Matrix.inv_eq_right_inv <| by
      calc (P * M) * (M⁻¹ * P⁻¹)
          = P * (M * M⁻¹) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * P⁻¹ := by rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv P hP
  · have hPM : ¬ IsUnit (P * M).det := fun h ↦
      hP (isUnit_of_mul_isUnit_left (Matrix.det_mul P M ▸ h))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hPM, Matrix.nonsing_inv_apply_not_isUnit _ hP,
      Matrix.mul_zero]

/-- Explicit three-occurrence mode-3 expansion under `M ↦ -M`:
`((Y₁ ×₃ (-M)) △ (Y₂ ×₃ (-M))) ×₃ (-M)⁻¹ = -(Y₁ ⋆_M Y₂)`. -/
theorem mode3Prod_facewiseProd_neg_transform [Fintype p]
    (Y₁ : TubalArray n₁ p n₃ R) (Y₂ : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    ((Y₁.mode3Prod (-M)).facewiseProd (Y₂.mode3Prod (-M))).mode3Prod (-M)⁻¹ =
      -(Y₁.starM Y₂ M) := by
  rw [← starM_def, starM_neg_matrix]

/-- Negating the transformation matrix negates the tensor `⋆_M`-product:
`Y₁ ⋆_{-M} Y₂ = -(Y₁ ⋆_M Y₂)`. -/
theorem starM_neg_transform [Fintype p]
    (Y₁ : TubalArray n₁ p n₃ R) (Y₂ : TubalArray p n₂ n₃ R) (M : Matrix n₃ n₃ R) :
    Y₁.starM Y₂ (-M) = -(Y₁.starM Y₂ M) := by
  rw [starM_def, mode3Prod_facewiseProd_neg_transform]

/-- Left-associated `q`-factor tubal `⋆_M`-product `Y 0 ⋆_M Y 1 ⋆_M ⋯ ⋆_M Y (q - 1)` for `1 ≤ q`. -/
noncomputable def starMFactorChain [Fintype m] (M : Matrix n₃ n₃ R) {q : ℕ} (hq : 1 ≤ q)
    (Y : Fin q → TubalArray m m n₃ R) : TubalArray m m n₃ R :=
  starMChain M fun i : Fin (q - 1 + 1) ↦ Y (Fin.cast (Nat.sub_add_cancel hq) i)

theorem starMFactorChain_def [Fintype m] (M : Matrix n₃ n₃ R) {q : ℕ} (hq : 1 ≤ q)
    (Y : Fin q → TubalArray m m n₃ R) :
    starMFactorChain M hq Y =
      starMChain M fun i : Fin (q - 1 + 1) ↦ Y (Fin.cast (Nat.sub_add_cancel hq) i) := rfl

@[simp, grind =] theorem starMFactorChain_one [Fintype m] (M : Matrix n₃ n₃ R)
    (Y : Fin 1 → TubalArray m m n₃ R) :
    starMFactorChain M le_rfl Y = Y 0 := rfl

/-- Two-factor specialization: `starMFactorChain M _ ![Y₁, Y₂] = Y₁ ⋆_M Y₂`. -/
theorem starMFactorChain_two [Fintype m] (M : Matrix n₃ n₃ R)
    (Y₁ Y₂ : TubalArray m m n₃ R) :
    starMFactorChain M (by decide : 1 ≤ 2) ![Y₁, Y₂] = Y₁.starM Y₂ M := rfl

/-- Multiplying `q ≥ 1` square-slice tensors under `-M` scales their `⋆_M`-product by
`(-1) ^ (q - 1)`. -/
theorem starMFactorChain_neg_transform [Fintype m] (M : Matrix n₃ n₃ R) {q : ℕ} (hq : 1 ≤ q)
    (Y : Fin q → TubalArray m m n₃ R) :
    starMFactorChain (-M) hq Y = (-1 : R) ^ (q - 1) • starMFactorChain M hq Y :=
  starMChain_neg_matrix M _

/-- `(q + 1)`-factor chain sign formula `starMChain (-M) F = (-1) ^ q • starMChain M F`. -/
theorem starMChain_neg_transform [Fintype m] (M : Matrix n₃ n₃ R) {q : ℕ}
    (F : Fin (q + 1) → TubalArray m m n₃ R) :
    starMChain (-M) F = (-1 : R) ^ q • starMChain M F :=
  starMChain_neg_matrix M F

/-- Transform-domain factorization of tubal multiplication under `P * M`: for invertible `M`,
`tubalMul (P * M) a b = M⁻¹ *ᵥ tubalMul P (M *ᵥ a) (M *ᵥ b)`. -/
theorem tubalMul_mul_eq_inv_mulVec_tubalMul {M : Matrix n₃ n₃ R} (P : Matrix n₃ n₃ R)
    (hM : IsUnit M.det) (a b : n₃ → R) :
    tubalMul (P * M) a b = M⁻¹ *ᵥ tubalMul P (M *ᵥ a) (M *ᵥ b) := by
  rw [tubalMul_def, tubalMul_def, inv_mul_of_isUnit_det_right P hM]
  simp only [Matrix.mulVec_mulVec]

/-- Transform-domain factorization of the tensor `⋆_{P * M}`-product: for invertible `M`,
`A ⋆_{P * M} B = ((A ×₃ M) ⋆_P (B ×₃ M)) ×₃ M⁻¹`. -/
theorem starM_mul_eq_mode3Prod_starM [Fintype p] {M : Matrix n₃ n₃ R} (P : Matrix n₃ n₃ R)
    (hM : IsUnit M.det) (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    A.starM B (P * M) = ((A.mode3Prod M).starM (B.mode3Prod M) P).mode3Prod M⁻¹ := by
  rw [starM_def, starM_def, mode3Prod_mode3Prod, mode3Prod_mode3Prod, mode3Prod_mode3Prod,
    inv_mul_of_isUnit_det_right P hM]

/-- Vectorized reduction of Hadamard equivalence: `tubalMul P y z = y * z` holds for all `y, z`
if and only if `tubalAlgMatrix P y = Matrix.diagonal y` holds for all `y`. -/
theorem forall_tubalMul_eq_mul_iff_forall_tubalAlgMatrix_eq_diagonal (P : Matrix n₃ n₃ R) :
    (∀ y z : n₃ → R, tubalMul P y z = y * z) ↔
      ∀ y : n₃ → R, tubalAlgMatrix P y = Matrix.diagonal y := by
  refine ⟨fun h y ↦ ?_, fun h y z ↦ ?_⟩
  · ext i j
    have hij := congr_fun (h y (Pi.single j 1)) i
    rw [tubalMul_eq_mulVec] at hij
    have hlhs : (tubalAlgMatrix P y *ᵥ Pi.single j 1) i = tubalAlgMatrix P y i j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hm; exact False.elim (hm (Finset.mem_univ j))
    have hrhs : ((y * Pi.single j (1 : R) : n₃ → R) i) = Matrix.diagonal y i j := by
      rw [Pi.mul_apply]
      by_cases hij_eq : i = j
      · subst hij_eq; simp
      · simp [hij_eq]
    exact hlhs.symm.trans (hij.trans hrhs)
  · rw [tubalMul_eq_mulVec, h y]
    ext k
    rw [Matrix.mulVec, dotProduct, Pi.mul_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Matrix.diagonal_apply_ne _ hjk.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ k))

/-- Over an integral domain, an invertible matrix `P` satisfies
`∀ y, tubalAlgMatrix P y = Matrix.diagonal y` if and only if `P` is a permutation matrix. -/
theorem forall_tubalAlgMatrix_eq_diagonal_iff_isPermMatrix [IsDomain R] {P : Matrix n₃ n₃ R}
    (hP : IsUnit P.det) :
    (∀ y : n₃ → R, tubalAlgMatrix P y = Matrix.diagonal y) ↔ P.IsPermMatrix := by
  rw [← forall_tubalMul_eq_mul_iff_forall_tubalAlgMatrix_eq_diagonal]
  refine ⟨fun h ↦ (Matrix.isPermMatrix_iff_mulVec_mul hP).mp fun u v ↦ ?_, fun hP' y z ↦ ?_⟩
  · have huv := congr_arg (fun w ↦ P *ᵥ w) (h u v)
    rw [tubalMul_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec] at huv
    exact huv.symm
  · have h1 := tubalMul_mul_of_isPermMatrix (1 : Matrix n₃ n₃ R) hP' y z
    simpa [Matrix.mul_one, tubalMul_def] using h1

/-- Left-multiplication invariance theorem for the `⋆_M`-product: over an integral domain with
nonempty spatial and contraction index types and invertible `M, P`, the products `⋆_{P * M}` and
`⋆_M` coincide on all compatible third-order tensors if and only if `P` is a permutation matrix. -/
theorem starM_left_mul_eq_iff_isPermMatrix [Fintype p] [Nonempty n₁] [Nonempty p] [Nonempty n₂]
    [IsDomain R] {M P : Matrix n₃ n₃ R} (hM : IsUnit M.det) (hP : IsUnit P.det) :
    (∀ (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R),
      A.starM B (P * M) = A.starM B M) ↔ P.IsPermMatrix := by
  refine ⟨fun h ↦ ?_, fun hP' A B ↦ starM_mul_of_isPermMatrix M hP' A B⟩
  refine (forall_tubalAlgMatrix_eq_diagonal_iff_isPermMatrix hP).mp ?_
  rw [← forall_tubalMul_eq_mul_iff_forall_tubalAlgMatrix_eq_diagonal]
  intro y z
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n₁›; obtain ⟨r₀⟩ := ‹Nonempty p›; obtain ⟨j₀⟩ := ‹Nonempty n₂›
  let a : n₃ → R := M⁻¹ *ᵥ y
  let b : n₃ → R := M⁻¹ *ᵥ z
  have hMa : M *ᵥ a = y := by
    dsimp [a]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  have hMb : M *ᵥ b = z := by
    dsimp [b]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let A : TubalArray n₁ p n₃ R := TubalArray.of fun _ r k ↦ if r = r₀ then a k else 0
  let B : TubalArray p n₂ n₃ R := TubalArray.of fun r _ k ↦ if r = r₀ then b k else 0
  have heval : ∀ N : Matrix n₃ n₃ R, (A.starM B N).tube i₀ j₀ = tubalMul N a b := fun N ↦ by
    rw [tube_starM, Finset.sum_eq_single r₀]
    · rw [show A.tube i₀ r₀ = a by ext k; simp [A], show B.tube r₀ j₀ = b by ext k; simp [B]]
    · intro r _ hr; rw [show A.tube i₀ r = 0 by ext k; simp [A, hr], zero_tubalMul]
    · intro hr₀; exact False.elim (hr₀ (Finset.mem_univ r₀))
  have htube := congr_arg (fun X ↦ M *ᵥ X.tube i₀ j₀) (h A B)
  rw [heval, heval, tubalMul_mul_eq_inv_mulVec_tubalMul P hM, hMa, hMb, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec, mulVec_tubalMul hM, hMa, hMb] at htube
  exact htube

end InvarianceTheory

/-! ### 3. Appendix B, Row 1: Identity Transformation (`M = 1`, Hadamard Algebra) -/

section IdentityAlgebra
variable {n₁ p n₂ n₃ R : Type*} [Fintype n₃] [DecidableEq n₃] [CommRing R]

/-- Under the identity transformation `M = 1`, `tubalAlgMatrix 1 a` equals `Matrix.diagonal a`. -/
@[scoped simp] theorem tubalAlgMatrix_one (a : n₃ → R) :
    tubalAlgMatrix (1 : Matrix n₃ n₃ R) a = Matrix.diagonal a := by
  rw [tubalAlgMatrix_def, inv_one, Matrix.one_mulVec, Matrix.one_mul, Matrix.mul_one]

/-- Under the identity transformation `M = 1`, tubal multiplication reduces to the entrywise
Hadamard product `a * b`. -/
@[scoped simp] theorem tubalMul_one (a b : n₃ → R) :
    tubalMul (1 : Matrix n₃ n₃ R) a b = a * b := by
  rw [tubalMul_def, inv_one, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]

/-- Under the identity transformation `M = 1`, `starM` reduces to `facewiseProd`. -/
@[scoped simp] theorem starM_one [Fintype p] (A : TubalArray n₁ p n₃ R)
    (B : TubalArray p n₂ n₃ R) : A.starM B (1 : Matrix n₃ n₃ R) = A.facewiseProd B := by
  rw [starM_def, inv_one, mode3Prod_one, mode3Prod_one, mode3Prod_one]

/-- Explicit `3 × 3` matrix form of `tubalAlgMatrix 1 a` for `a : Fin 3 → R`. -/
theorem tubalAlgMatrix_one_fin_three (a : Fin 3 → R) :
    tubalAlgMatrix (1 : Matrix (Fin 3) (Fin 3) R) a =
      Matrix.of ![![a 0, 0, 0], ![0, a 1, 0], ![0, 0, a 2]] := by
  rw [tubalAlgMatrix_one]; ext i j; fin_cases i <;> fin_cases j <;> simp

end IdentityAlgebra

/-! ### 4. Appendix B, Row 2: Unnormalized Discrete Fourier Transform & Circulant Algebra -/

section UnnormalizedDFT

/-- The unnormalized `n × n` discrete Fourier transform matrix generated by `ω : R`, with `(k, j)`
entry `ω ^ (k.val * j.val)`. -/
def unnormalizedDFT {n : ℕ} {R : Type*} [Semiring R] (ω : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k j ↦ ω ^ (k.val * j.val)

theorem unnormalizedDFT_def {n : ℕ} {R : Type*} [Semiring R] (ω : R) :
    (unnormalizedDFT ω : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun k j ↦ ω ^ (k.val * j.val) := rfl

@[simp, grind =] theorem unnormalizedDFT_apply {n : ℕ} {R : Type*} [Semiring R] (ω : R)
    (k j : Fin n) : unnormalizedDFT ω k j = ω ^ (k.val * j.val) := rfl

/-- Explicit inverse `((hn.unit⁻¹ : Rˣ) : R) • Matrix.of fun j k ↦ ω ^ ((n - (j * k) % n) % n)`
for `unnormalizedDFT ω` when `(n : R)` is a unit. -/
noncomputable def unnormalizedDFTInv {n : ℕ} {R : Type*} [CommRing R] (ω : R)
    (hn : IsUnit (n : R)) : Matrix (Fin n) (Fin n) R :=
  ((hn.unit⁻¹ : Rˣ) : R) • Matrix.of fun j k ↦ ω ^ ((n - (j.val * k.val) % n) % n)

theorem unnormalizedDFTInv_def {n : ℕ} {R : Type*} [CommRing R] (ω : R) (hn : IsUnit (n : R)) :
    (unnormalizedDFTInv ω hn : Matrix (Fin n) (Fin n) R) =
      ((hn.unit⁻¹ : Rˣ) : R) • Matrix.of fun j k ↦ ω ^ ((n - (j.val * k.val) % n) % n) := rfl

@[simp, grind =] theorem unnormalizedDFTInv_apply {n : ℕ} {R : Type*} [CommRing R] (ω : R)
    (hn : IsUnit (n : R)) (j k : Fin n) :
    unnormalizedDFTInv ω hn j k =
      ((hn.unit⁻¹ : Rˣ) : R) * ω ^ ((n - (j.val * k.val) % n) % n) := by
  simp [unnormalizedDFTInv]

private lemma pow_mod_eq_pow {R : Type*} [Monoid R] {n : ℕ} {ω : R} (hω : ω ^ n = 1) (m : ℕ) :
    ω ^ (m % n) = ω ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hω, one_pow, one_mul]

private lemma pow_mul_pow_compl_mod {R : Type*} [Monoid R] {n : ℕ} [NeZero n] {ω : R}
    (hω : ω ^ n = 1) (m : ℕ) : ω ^ m * ω ^ ((n - m % n) % n) = 1 := by
  rw [pow_mod_eq_pow hω (n - m % n), ← pow_mod_eq_pow hω m, ← pow_add,
    Nat.add_sub_of_le (Nat.mod_lt m (NeZero.pos n)).le, hω]

private lemma pow_fin_add_mul {R : Type*} [CommMonoid R] {n : ℕ} {ω : R} (hω : ω ^ n = 1)
    (x y : Fin n) (k : ℕ) : ω ^ ((x + y).val * k) = ω ^ (x.val * k) * ω ^ (y.val * k) := by
  rw [pow_mul, Fin.val_add, pow_mod_eq_pow hω, pow_add, mul_pow, ← pow_mul, ← pow_mul]

private lemma sum_pow_fin_eq {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n] {ω : R}
    (hω : IsPrimitiveRoot ω n) (x : Fin n) :
    ∑ k : Fin n, (ω ^ x.val) ^ k.val = if x = 0 then (n : R) else 0 := by
  split_ifs with hx
  · subst hx; simp
  · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx)
    set ζ : R := ω ^ x.val
    have hζ_ne : ζ ≠ 1 := fun h1 ↦
      Nat.not_dvd_of_pos_of_lt hx_pos x.isLt (hω.dvd_of_pow_eq_one x.val h1)
    have hζ_pow : ζ ^ n = 1 := by
      dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k)]
    have hmul : (∑ k ∈ Finset.range n, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)

section DomainPrimitiveRoot
variable {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R] {ω : R}

/-- Over an integral domain `R` with a primitive `n`-th root of unity `ω` and unit `(n : R)`,
`unnormalizedDFT ω * unnormalizedDFTInv ω hn = 1`. -/
theorem unnormalizedDFT_mul_unnormalizedDFTInv (hω : IsPrimitiveRoot ω n) (hn : IsUnit (n : R)) :
    unnormalizedDFT ω * unnormalizedDFTInv ω hn = 1 := by
  let nInv : R := ((hn.unit⁻¹ : Rˣ) : R)
  ext i l; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin n,
      unnormalizedDFT ω i k * unnormalizedDFTInv ω hn k l =
        nInv * (ω ^ (i - l).val) ^ k.val := fun k ↦ by
    rw [unnormalizedDFT_apply, unnormalizedDFTInv_apply]
    change ω ^ (i.val * k.val) * (nInv * ω ^ ((n - (k.val * l.val) % n) % n)) = _
    have hi : i = (i - l) + l := (sub_add_cancel i l).symm
    have hsplit : ω ^ (i.val * k.val) = ω ^ ((i - l).val * k.val) * ω ^ (l.val * k.val) := by
      conv_lhs => rw [hi]; exact pow_fin_add_mul hω.pow_eq_one (i - l) l k.val
    calc ω ^ (i.val * k.val) * (nInv * ω ^ ((n - (k.val * l.val) % n) % n))
        = nInv * (ω ^ ((i - l).val * k.val) *
            (ω ^ (l.val * k.val) * ω ^ ((n - (l.val * k.val) % n) % n))) := by
            rw [hsplit, Nat.mul_comm k.val l.val]; ring
      _ = nInv * (ω ^ (i - l).val) ^ k.val := by
            rw [pow_mul_pow_compl_mod hω.pow_eq_one, mul_one, pow_mul]
  simp_rw [hterm, ← Finset.mul_sum, sum_pow_fin_eq hω (i - l), sub_eq_zero]
  split_ifs with hil
  · exact IsUnit.val_inv_mul hn
  · simp

/-- Over an integral domain `R` with a primitive `n`-th root of unity `ω` and unit `(n : R)`,
`unnormalizedDFT ω` has unit determinant. -/
theorem isUnit_det_unnormalizedDFT (hω : IsPrimitiveRoot ω n) (hn : IsUnit (n : R)) :
    IsUnit (unnormalizedDFT ω : Matrix (Fin n) (Fin n) R).det :=
  Matrix.isUnit_det_of_right_inverse (unnormalizedDFT_mul_unnormalizedDFTInv hω hn)

/-- Explicit nonsingular inverse formula `(unnormalizedDFT ω)⁻¹ = unnormalizedDFTInv ω hn`. -/
theorem inv_unnormalizedDFT (hω : IsPrimitiveRoot ω n) (hn : IsUnit (n : R)) :
    (unnormalizedDFT ω)⁻¹ = unnormalizedDFTInv ω hn :=
  Matrix.inv_eq_right_inv (unnormalizedDFT_mul_unnormalizedDFTInv hω hn)

end DomainPrimitiveRoot

/-- Unnormalized `n × n` complex discrete Fourier transform matrix with primitive root
`exp (-2πi / n)`. -/
noncomputable def complexDFT (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  unnormalizedDFT (Complex.exp (-2 * Real.pi * Complex.I / n))

theorem complexDFT_def (n : ℕ) :
    complexDFT n = unnormalizedDFT (Complex.exp (-2 * Real.pi * Complex.I / n)) := rfl

@[simp, grind =] theorem complexDFT_apply (n : ℕ) (k j : Fin n) :
    complexDFT n k j = (Complex.exp (-2 * Real.pi * Complex.I / n)) ^ (k.val * j.val) := rfl

/-- For `[NeZero n]`, `exp (-2πi / n)` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_complexDFT_root (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (Complex.exp (-2 * Real.pi * Complex.I / n)) n := by
  have hexp : Complex.exp (-2 * Real.pi * Complex.I / n) =
      (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hexp]; exact (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).inv

/-- For `[NeZero n]`, `complexDFT n` has unit determinant over `ℂ`. -/
theorem isUnit_det_complexDFT (n : ℕ) [NeZero n] : IsUnit (complexDFT n).det :=
  isUnit_det_unnormalizedDFT (isPrimitiveRoot_complexDFT_root n)
    (Ne.isUnit (Nat.cast_ne_zero.mpr (NeZero.ne n)))

/-- Circulant diagonalization theorem: over an integral domain `R` with a primitive `n`-th root of
unity `ω` and unit `(n : R)`, the underlying tubal algebra matrix of `unnormalizedDFT ω` at any
tube `a : Fin n → R` equals `Matrix.circulant a` (`(Matrix.circulant a) i j = a (i - j)`). -/
theorem tubalAlgMatrix_unnormalizedDFT {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R]
    {ω : R} (hω : IsPrimitiveRoot ω n) (hn : IsUnit (n : R)) (a : Fin n → R) :
    tubalAlgMatrix (unnormalizedDFT ω) a = Matrix.circulant a := by
  let nInv : R := ((hn.unit⁻¹ : Rˣ) : R)
  rw [tubalAlgMatrix_def, inv_unnormalizedDFT hω hn]
  ext i j; rw [Matrix.mul_apply, Matrix.circulant_apply]
  simp only [Matrix.mul_diagonal, unnormalizedDFTInv_apply, unnormalizedDFT_apply,
    Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin n,
      nInv * ω ^ ((n - (i.val * k.val) % n) % n) *
          (∑ r : Fin n, ω ^ (k.val * r.val) * a r) * ω ^ (k.val * j.val) =
        ∑ r : Fin n, a r * (nInv * (ω ^ (r + j - i).val) ^ k.val) := fun k ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrj : r + j = (r + j - i) + i := (sub_add_cancel (r + j) i).symm
    have hprod : ω ^ (k.val * r.val) * ω ^ (k.val * j.val) =
        ω ^ ((r + j - i).val * k.val) * ω ^ (i.val * k.val) := by
      rw [Nat.mul_comm k.val r.val, Nat.mul_comm k.val j.val,
        ← pow_fin_add_mul hω.pow_eq_one r j k.val]
      conv_lhs => rw [hrj]; exact pow_fin_add_mul hω.pow_eq_one (r + j - i) i k.val
    calc nInv * ω ^ ((n - (i.val * k.val) % n) % n) *
            (ω ^ (k.val * r.val) * a r) * ω ^ (k.val * j.val)
        = a r * (nInv * (ω ^ ((r + j - i).val * k.val) *
            (ω ^ (i.val * k.val) * ω ^ ((n - (i.val * k.val) % n) % n)))) := by
            linear_combination a r * nInv * ω ^ ((n - (i.val * k.val) % n) % n) * hprod
      _ = a r * (nInv * (ω ^ (r + j - i).val) ^ k.val) := by
            rw [pow_mul_pow_compl_mod hω.pow_eq_one, mul_one, pow_mul]
  change (∑ k : Fin n, nInv * ω ^ ((n - (i.val * k.val) % n) % n) *
      (∑ r : Fin n, ω ^ (k.val * r.val) * a r) * ω ^ (k.val * j.val)) = a (i - j)
  simp_rw [hterm]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pow_fin_eq hω]
  have hcond : ∀ r : Fin n, (r + j - i = 0) ↔ r = i - j := fun r ↦ by
    rw [sub_eq_zero, eq_sub_iff_add_eq]
  simp_rw [hcond]; rw [Finset.sum_eq_single (i - j)]
  · have hn_mul : nInv * (n : R) = 1 := IsUnit.val_inv_mul hn
    simp [hn_mul]
  · intro r _ hr; simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Over an integral domain `R` with primitive `n`-th root `ω` and unit `(n : R)`, tubal
multiplication under `unnormalizedDFT ω` equals `Matrix.circulant a *ᵥ b`. -/
theorem tubalMul_unnormalizedDFT {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R]
    {ω : R} (hω : IsPrimitiveRoot ω n) (hn : IsUnit (n : R)) (a b : Fin n → R) :
    tubalMul (unnormalizedDFT ω) a b = Matrix.circulant a *ᵥ b := by
  rw [tubalMul_eq_mulVec, tubalAlgMatrix_unnormalizedDFT hω hn]

/-- For `[NeZero n]`, `tubalAlgMatrix (complexDFT n) a = Matrix.circulant a`. -/
theorem tubalAlgMatrix_complexDFT {n : ℕ} [NeZero n] (a : Fin n → ℂ) :
    tubalAlgMatrix (complexDFT n) a = Matrix.circulant a :=
  tubalAlgMatrix_unnormalizedDFT (isPrimitiveRoot_complexDFT_root n)
    (Ne.isUnit (Nat.cast_ne_zero.mpr (NeZero.ne n))) a

/-- Explicit `3 × 3` circulant matrix form of `tubalAlgMatrix (unnormalizedDFT ω) a`. -/
theorem tubalAlgMatrix_unnormalizedDFT_fin_three {R : Type*} [CommRing R] [IsDomain R] {ω : R}
    (hω : IsPrimitiveRoot ω 3) (h3 : IsUnit (3 : R)) (a : Fin 3 → R) :
    tubalAlgMatrix (unnormalizedDFT ω) a =
      Matrix.of ![![a 0, a 2, a 1], ![a 1, a 0, a 2], ![a 2, a 1, a 0]] := by
  rw [tubalAlgMatrix_unnormalizedDFT hω h3]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `3 × 3` circulant matrix form of `tubalAlgMatrix (complexDFT 3) a`. -/
theorem tubalAlgMatrix_complexDFT_fin_three (a : Fin 3 → ℂ) :
    tubalAlgMatrix (complexDFT 3) a =
      Matrix.of ![![a 0, a 2, a 1], ![a 1, a 0, a 2], ![a 2, a 1, a 0]] :=
  tubalAlgMatrix_unnormalizedDFT_fin_three (isPrimitiveRoot_complexDFT_root 3) (by norm_num) a

end UnnormalizedDFT

/-! ### 5. Appendix B, Row 3: Summation Transform (`S = tril(1 1ᵀ)`) & `Fin 3` Witnesses -/

section SummationAlgebra

/-- Lower-triangular band extraction `trilBand A k`: retains entries `(i, j)` with
`(j.val : ℤ) - (i.val : ℤ) ≤ k` (`k = 0` is the main diagonal; `k = -1` is the subdiagonal). -/
def trilBand {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if (j.val : ℤ) - (i.val : ℤ) ≤ k then A i j else 0

theorem trilBand_def {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    trilBand A k =
      Matrix.of fun (i j : Fin n) ↦ if (j.val : ℤ) - (i.val : ℤ) ≤ k then A i j else 0 := rfl

@[simp, grind =] theorem trilBand_apply {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℤ) (i j : Fin n) :
    trilBand A k i j = if (j.val : ℤ) - (i.val : ℤ) ≤ k then A i j else 0 := rfl

/-- Lower-triangular all-ones summation matrix `lowerTriOnes n R`, with `1` for `j ≤ i` and `0`
otherwise. -/
def lowerTriOnes (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

theorem lowerTriOnes_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    lowerTriOnes n R = Matrix.of fun i j ↦ if j ≤ i then 1 else 0 := rfl

@[simp, grind =] theorem lowerTriOnes_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    lowerTriOnes n R i j = if j ≤ i then 1 else 0 := rfl

/-- `lowerTriOnes n R` coincides with `trilBand (Matrix.vecMulVec 1 1) 0`. -/
theorem lowerTriOnes_eq_trilBand_vecMulVec_one (n : ℕ) (R : Type*) [Semiring R] :
    lowerTriOnes n R = trilBand (Matrix.vecMulVec (1 : Fin n → R) 1) 0 := by
  ext i j
  simp only [lowerTriOnes_apply, trilBand_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one,
    sub_le_iff_le_add, zero_add, Nat.cast_le, Fin.le_def]

/-- The summation matrix `lowerTriOnes n R` is unimodular: `(lowerTriOnes n R).det = 1`. -/
@[simp, grind =] theorem det_lowerTriOnes (n : ℕ) (R : Type*) [CommRing R] :
    (lowerTriOnes n R).det = 1 := by
  have hlow : (lowerTriOnes n R).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij; simp [not_le.mpr hij']
  rw [Matrix.det_of_isLowerTriangular _ hlow]; simp

/-- `lowerTriOnes n R` has unit determinant over any commutative ring. -/
theorem isUnit_det_lowerTriOnes (n : ℕ) (R : Type*) [CommRing R] :
    IsUnit (lowerTriOnes n R).det := by simp

/-- Under the summation transform `S = lowerTriOnes n R`, the underlying tubal algebra matrix
equals `trilBand (Matrix.vecMulVec a 1) (-1) + Matrix.diagonal (S *ᵥ a)`. -/
theorem tubalAlgMatrix_lowerTriOnes {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    tubalAlgMatrix (lowerTriOnes n R) a =
      trilBand (Matrix.vecMulVec a 1) (-1) + Matrix.diagonal (lowerTriOnes n R *ᵥ a) := by
  set S := lowerTriOnes n R
  set X := trilBand (Matrix.vecMulVec a 1) (-1) + Matrix.diagonal (S *ᵥ a)
  have hcomm : Matrix.diagonal (S *ᵥ a) * S = S * X := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [S, X, lowerTriOnes_apply, Matrix.add_apply, trilBand_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, mul_one, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    by_cases hji : j ≤ i
    · simp only [hji, ↓reduceIte]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hjband : ¬ ((j.val : ℤ) - (j.val : ℤ) ≤ -1) := by omega
      simp only [hji, hjband, ↓reduceIte, zero_add]
      have htail : ∑ k ∈ Finset.univ.erase j,
          (if k ≤ i then (if (j.val : ℤ) - (k.val : ℤ) ≤ -1 then a k else 0) +
            (if k = j then (lowerTriOnes n R *ᵥ a) k else 0) else (0 : R)) =
          ∑ r : Fin n, if j < r ∧ r ≤ i then a r else (0 : R) := by
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [lt_irrefl, false_and, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        by_cases hki : k ≤ i
        · by_cases hjk : j < k
          · have hband : (j.val : ℤ) - (k.val : ℤ) ≤ -1 := by
              have := Fin.lt_def.mp hjk; omega
            simp [hkj, hki, hjk, hband]
          · have hband : ¬ ((j.val : ℤ) - (k.val : ℤ) ≤ -1) := by
              intro hb; apply hjk; rw [Fin.lt_def]; omega
            simp [hkj, hki, hjk, hband]
        · simp [hki]
      rw [htail]
      simp only [Matrix.mulVec, dotProduct, lowerTriOnes_apply, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrj : r ≤ j
      · simp [hrj, le_trans hrj hji]
      · have hjr : j < r := lt_of_not_ge hrj
        by_cases hri : r ≤ i <;> simp [hrj, hjr, hri]
    · simp only [hji, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k ≤ i
      · have hkj : k < j := lt_of_le_of_lt hki (lt_of_not_ge hji)
        have hband : ¬ ((j.val : ℤ) - (k.val : ℤ) ≤ -1) := by
          have := Fin.lt_def.mp hkj; omega
        simp [hki, hband, hkj.ne]
      · simp [hki]
  rw [tubalAlgMatrix_def, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_lowerTriOnes n R), Matrix.one_mul]

/-- Explicit `3 × 3` matrix form of `tubalAlgMatrix (lowerTriOnes 3 R) a`. -/
theorem tubalAlgMatrix_lowerTriOnes_fin_three {R : Type*} [CommRing R] (a : Fin 3 → R) :
    tubalAlgMatrix (lowerTriOnes 3 R) a =
      Matrix.of ![![a 0, 0, 0], ![a 1, a 0 + a 1, 0], ![a 2, a 2, a 0 + a 1 + a 2]] := by
  rw [tubalAlgMatrix_lowerTriOnes]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Non-vacuity witness on `Fin 3` over `ℝ`: `lowerTriOnes 3 ℝ` has unit determinant and induces
a non-diagonal matrix algebra distinct from the identity algebra at `a = ![1, 2, 3]`. -/
theorem exists_distinct_identity_summation_tubalAlgMatrix_fin_three_real :
    ∃ a : Fin 3 → ℝ,
      IsUnit (lowerTriOnes 3 ℝ).det ∧
      tubalAlgMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) a ≠
        tubalAlgMatrix (lowerTriOnes 3 ℝ) a ∧
      ¬ (tubalAlgMatrix (lowerTriOnes 3 ℝ) a).IsDiag := by
  refine ⟨![1, 2, 3], isUnit_det_lowerTriOnes 3 ℝ, ?_, fun hdiag ↦ ?_⟩
  · intro h; have h10 := congr_fun (congr_fun h 1) 0
    rw [tubalAlgMatrix_one_fin_three, tubalAlgMatrix_lowerTriOnes_fin_three] at h10
    norm_num at h10
  · have h10 : tubalAlgMatrix (lowerTriOnes 3 ℝ) (![1, 2, 3] : Fin 3 → ℝ) 1 0 = 0 :=
      hdiag (by decide : (1 : Fin 3) ≠ 0)
    rw [tubalAlgMatrix_lowerTriOnes_fin_three] at h10
    norm_num at h10

/-- Non-vacuity witness on `Fin 3` over `ℂ`: `complexDFT 3` has unit determinant and sends
`![1, 2, 0]` to a non-diagonal `3 × 3` circulant matrix. -/
theorem exists_tubalAlgMatrix_complexDFT_not_isDiag_fin_three :
    ∃ a : Fin 3 → ℂ,
      IsUnit (complexDFT 3).det ∧
      tubalAlgMatrix (complexDFT 3) a = Matrix.circulant a ∧
      ¬ (tubalAlgMatrix (complexDFT 3) a).IsDiag := by
  refine ⟨![1, 2, 0], isUnit_det_complexDFT 3, tubalAlgMatrix_complexDFT _, fun hdiag ↦ ?_⟩
  have h10 : tubalAlgMatrix (complexDFT 3) (![1, 2, 0] : Fin 3 → ℂ) 1 0 = 0 :=
    hdiag (by decide : (1 : Fin 3) ≠ 0)
  rw [tubalAlgMatrix_complexDFT_fin_three] at h10
  norm_num at h10

end SummationAlgebra

end Papers.arxiv_2406_06942
