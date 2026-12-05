module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2409_09035.MainResult
public import Papers.arxiv_2409_09035.ReverseOrderLaw

/-!
# Uniqueness and Affine Family Dimensions of Algebraic Riccati Solutions

Formalizes the uniqueness lemma, reverse-order parameter uniqueness, Kronecker null-space
characterization, and simple-singular-value affine family decomposition from Section 7
(*Uniqueness of Solutions*, `unique.tex`) of Oskar Kędzierski, *The Reverse Order Law and the
Riccati Equation* (`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Uniqueness of the SVD core and null-space component (`\label{lem:uniqueness}`)**:
   `riccati_soln_unique` proving that if two Riccati solutions in a fixed unitary SVD `D` of `W`
   coincide, then `M₁ = M₂` and
   `(1 - W.pinv * W) * Y₁ * (1 - W * W.pinv) = (1 - W.pinv * W) * Y₂ * (1 - W * W.pinv)`.
2. **Reverse-order uniqueness corollary (`unique.tex:16-23`)**: `riccati_pinv_mul_unique_params`
   proving that whenever `X = B.pinv * A.pinv` solves the Riccati equation for `W = A * B`,
   `M = diagonal fun i ↦ if i.1 < (A * B).rank then 1 else 0` and
   `(1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv) = 0`.
3. **Kronecker null-space characterization and simple-singular-value family structure
   (`unique.tex:25-27`, repaired)**: `null_projector_sandwich_eq_zero_iff_kronecker`,
   `nullProjectorSandwichLin`, `finrank_range_null_projector_sandwich` (`(n - r) * (m - r)`),
   `finrank_ker_null_projector_sandwich` (`m * n - (m - r) * (n - r) = r * (m + n - r)`), and
   `simple_riccati_sign_families` (`2 ^ r` pairwise disjoint affine translates).
4. **Counterexample and `2 × 3` witness**: `unique_dim_erratum_counterexample` and
   `uniqueness_two_three_witness`.

## Source correspondence

- `unique.tex` (`arXiv:2409.09035v1`, Section *Uniqueness of
  Solutions*):
  - `\label{lem:uniqueness}` (`unique.tex:1-15`): `riccati_soln_unique`.
  - Corollary (`unique.tex:16-23`): `riccati_pinv_mul_unique_params`.
  - Kronecker / simple-singular-value dimension remark (`unique.tex:25-27`, repaired):
    `null_projector_sandwich_eq_zero_iff_kronecker`, `finrank_range_null_projector_sandwich`,
    `finrank_ker_null_projector_sandwich`, `simple_riccati_sign_families`,
    `unique_dim_erratum_counterexample`.

## Formalization notes

- Statement discrepancy in `unique.tex:25-27` (`arXiv:2409.09035v1`): for `W` with simple singular
  values, the remark writes the dimension of each of the `2 ^ r` disjoint solution families as
  `m * n - (m - r) * (n - r) = r * (m + n - r)`. That formula gives the dimension of the kernel
  `{Y | P_{ker W} * Y * P_{ker W*} = 0}` (`finrank_ker_null_projector_sandwich`), whereas each
  affine solution family is parameterized by the image `{P_{ker W} * Y * P_{ker W*}}` of
  dimension `(n - r) * (m - r)` (`finrank_range_null_projector_sandwich`), witnessed on an
  invertible `2 × 2` simple-singular-value matrix (`r = m = n = 2`, family dimension `0 ≠ 4`) in
  `unique_dim_erratum_counterexample`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Uniqueness of SVD Core and Null-Space Component -/

section Uniqueness

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- **Uniqueness of the Riccati SVD parametrization (`\label{lem:uniqueness}`)**: for any unitary
SVD `D` of `W` and any two core matrices `M₁, M₂` satisfying `IsRiccatiBlockDiag D W Mᵢ`,
equality of the full solutions forces `M₁ = M₂` and equality of the null-space terms. -/
theorem riccati_soln_unique
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {M₁ M₂ : Matrix (Fin m) (Fin m) 𝕜}
    (hM₁ : IsRiccatiBlockDiag D W M₁) (hM₂ : IsRiccatiBlockDiag D W M₂)
    {Y₁ Y₂ : Matrix (Fin n) (Fin m) 𝕜}
    (heq : D.V * D.pinvSigmaMatrix * M₁ * D.Uᴴ + (1 - W.pinv * W) * Y₁ * (1 - W * W.pinv) =
      D.V * D.pinvSigmaMatrix * M₂ * D.Uᴴ + (1 - W.pinv * W) * Y₂ * (1 - W * W.pinv)) :
    M₁ = M₂ ∧
      (1 - W.pinv * W) * Y₁ * (1 - W * W.pinv) = (1 - W.pinv * W) * Y₂ * (1 - W * W.pinv) := by
  let Z₁ := (1 - W.pinv * W) * Y₁ * (1 - W * W.pinv)
  let Z₂ := (1 - W.pinv * W) * Y₂ * (1 - W * W.pinv)
  have hP_Z : ∀ Y : Matrix (Fin n) (Fin m) 𝕜,
      (1 - W.pinv * W) * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) =
        (1 - W.pinv * W) * Y * (1 - W * W.pinv) := fun Y ↦ by
    calc (1 - W.pinv * W) * ((1 - W.pinv * W) * Y * (1 - W * W.pinv))
        = ((1 - W.pinv * W) * (1 - W.pinv * W)) * Y * (1 - W * W.pinv) := by
            simp only [Matrix.mul_assoc]
      _ = (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
            rw [(isIdempotentElem_one_sub_pinv_mul W).eq]
  have hZ_eq : Z₁ = Z₂ := by
    have hmul := congrArg ((1 - W.pinv * W) * ·) heq
    rw [Matrix.mul_add, Matrix.mul_add, hD.one_sub_pinv_mul_mul_svd_term M₁,
      hD.one_sub_pinv_mul_mul_svd_term M₂, zero_add, zero_add, hP_Z Y₁, hP_Z Y₂] at hmul
    exact hmul
  have hcore_eq : D.V * D.pinvSigmaMatrix * M₁ * D.Uᴴ = D.V * D.pinvSigmaMatrix * M₂ * D.Uᴴ := by
    have heq' : D.V * D.pinvSigmaMatrix * M₁ * D.Uᴴ + Z₁ =
        D.V * D.pinvSigmaMatrix * M₂ * D.Uᴴ + Z₂ := heq
    exact add_right_cancel (hZ_eq ▸ heq')
  refine ⟨?_, hZ_eq⟩
  have hmid : D.pinvSigmaMatrix * M₁ = D.pinvSigmaMatrix * M₂ := by
    have hconj := congrArg (fun A ↦ D.Vᴴ * A * D.U) hcore_eq
    have hsimp : ∀ M : Matrix (Fin m) (Fin m) 𝕜,
        D.Vᴴ * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) * D.U = D.pinvSigmaMatrix * M := fun M ↦ by
      calc D.Vᴴ * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) * D.U
          = (D.Vᴴ * D.V) * (D.pinvSigmaMatrix * M) * (D.Uᴴ * D.U) := by
              simp only [Matrix.mul_assoc]
        _ = D.pinvSigmaMatrix * M := by
              rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left, Matrix.one_mul,
                Matrix.mul_one]
    rwa [hsimp M₁, hsimp M₂] at hconj
  have hSM : ∀ {M : Matrix (Fin m) (Fin m) 𝕜}, IsRiccatiBlockDiag D W M →
      D.sigmaMatrix * (D.pinvSigmaMatrix * M) = M := by
    intro M hM
    rw [← Matrix.mul_assoc, hD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i.1 < W.rank
    · simp [hi]
    · simp [hi, hM.1 i j (Or.inl (not_lt.mp hi))]
  calc M₁ = D.sigmaMatrix * (D.pinvSigmaMatrix * M₁) := (hSM hM₁).symm
    _ = D.sigmaMatrix * (D.pinvSigmaMatrix * M₂) := by rw [hmid]
    _ = M₂ := hSM hM₂

/-- **Reverse-order uniqueness corollary (`unique.tex:16-23`)**: if `X = B.pinv * A.pinv` solves
the Riccati equation for `W = A * B` and is represented as
`D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` in a unitary SVD
`D` of `W = A * B` with `IsRiccatiBlockDiag D (A * B) M`, then `M = diag(i < (A * B).rank)` and
`(1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv) = 0`. -/
theorem riccati_pinv_mul_unique_params {k : ℕ}
    {A : Matrix (Fin m) (Fin k) 𝕜} {B : Matrix (Fin k) (Fin n) 𝕜}
    {D : UnitarySVD 𝕜 m n} (hD : D.IsUnitarySVD (A * B))
    {M : Matrix (Fin m) (Fin m) 𝕜} (hM : IsRiccatiBlockDiag D (A * B) M)
    {Y : Matrix (Fin n) (Fin m) 𝕜}
    (hric : (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ)
    (hrep : B.pinv * A.pinv =
      D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
        (1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv)) :
    M = (diagonal fun i : Fin m ↦ if i.1 < (A * B).rank then (1 : 𝕜) else 0) ∧
      (1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv) = 0 := by
  have hrev : (A * B).pinv = B.pinv * A.pinv :=
    (rev_order_law_riccati_and_svd_form A B).1.mpr hric
  obtain ⟨hM₀, hrep₀⟩ := (rev_order_law_riccati_and_svd_form A B).2 hrev hD
  have heq := hrep.symm.trans hrep₀
  obtain ⟨hMeq, hZeq⟩ := riccati_soln_unique hD hM hM₀ heq
  refine ⟨hMeq, ?_⟩
  simpa only [Matrix.mul_zero, Matrix.zero_mul] using hZeq

end Uniqueness

/-! ### 2. Kronecker Vectorization and Simple-Singular-Value Family Dimensions -/

section KroneckerAndDimensions

/-- Column-major Kronecker vectorization identity (`unique.tex:25-26`): for compatible matrices
`P : Matrix n n R`, `Y : Matrix n m R`, and `Q : Matrix m m R` over a commutative semiring `R`,
`P * Y * Q = 0` holds if and only if `(Qᵀ ⊗ₖ P) *ᵥ vec(Y) = 0`, where `vec(Y) (j, i) = Y i j`. -/
theorem null_projector_sandwich_eq_zero_iff_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (P : Matrix n n R) (Y : Matrix n m R) (Q : Matrix m m R) :
    P * Y * Q = 0 ↔
      kroneckerMap (· * ·) Qᵀ P *ᵥ (fun ji : m × n ↦ Y ji.2 ji.1) = 0 := by
  constructor
  · intro h
    ext ⟨j, i⟩
    have hij := congrFun (congrFun h i) j
    rw [Matrix.mul_apply, Matrix.zero_apply] at hij
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    calc ∑ a : m, ∑ b : n, kroneckerMap (· * ·) Qᵀ P (j, i) (a, b) * Y b a
        = ∑ a : m, (∑ b : n, P i b * Y b a) * Q a j := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [kroneckerMap_apply, transpose_apply]
            ring
      _ = ∑ a : m, (P * Y) i a * Q a j := rfl
      _ = 0 := hij
  · intro h
    ext i j
    have hij := congrFun h (j, i)
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hij
    rw [Matrix.mul_apply, Matrix.zero_apply]
    calc ∑ a : m, (P * Y) i a * Q a j
        = ∑ a : m, ∑ b : n, kroneckerMap (· * ·) Qᵀ P (j, i) (a, b) * Y b a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            change (∑ b : n, P i b * Y b a) * Q a j = _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [kroneckerMap_apply, transpose_apply]
            ring
      _ = 0 := hij

/-- Linear map `Y ↦ (1 - W.pinv * W) * Y * (1 - W * W.pinv)` sending `Matrix (Fin n) (Fin m) 𝕜`
onto the null-space sandwich subspace. -/
noncomputable def nullProjectorSandwichLin {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin m) 𝕜 →ₗ[𝕜] Matrix (Fin n) (Fin m) 𝕜 where
  toFun Y := (1 - W.pinv * W) * Y * (1 - W * W.pinv)
  map_add' Y₁ Y₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Evaluation of `nullProjectorSandwichLin`. -/
@[simp, grind =]
theorem nullProjectorSandwichLin_apply {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    nullProjectorSandwichLin W Y = (1 - W.pinv * W) * Y * (1 - W * W.pinv) := rfl

/-- The image of `nullProjectorSandwichLin W` has dimension `(n - W.rank) * (m - W.rank)`. -/
theorem finrank_range_null_projector_sandwich {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) 𝕜) :
    Module.finrank 𝕜 (LinearMap.range (nullProjectorSandwichLin W)) =
      (n - W.rank) * (m - W.rank) := by
  obtain ⟨D, hD⟩ := exists_unitarySVD W
  let P₀ : Matrix (Fin n) (Fin n) 𝕜 := 1 - D.pinvSigmaMatrix * D.sigmaMatrix
  let Q₀ : Matrix (Fin m) (Fin m) 𝕜 := 1 - D.sigmaMatrix * D.pinvSigmaMatrix
  let S_idx := {ji : Fin n × Fin m // W.rank ≤ ji.1.1 ∧ W.rank ≤ ji.2.1}
  have hcard_n : Fintype.card {j : Fin n // W.rank ≤ j.1} = n - W.rank := by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun j : Fin n ↦ W.rank ≤ j.1) (by simp)]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun j : Fin n ↦ W.rank ≤ j.1)
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ ¬ W.rank ≤ j.1) =
        Finset.univ.filter fun j : Fin n ↦ j.1 < W.rank := by ext j; simp
    rw [Finset.card_fin, hfilt, Fin.card_filter_val_lt] at hpart
    have hr_le : W.rank ≤ n := by simpa only [Fintype.card_fin] using W.rank_le_card_width
    omega
  have hcard_m : Fintype.card {i : Fin m // W.rank ≤ i.1} = m - W.rank := by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun i : Fin m ↦ W.rank ≤ i.1) (by simp)]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ W.rank ≤ i.1)
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ ¬ W.rank ≤ i.1) =
        Finset.univ.filter fun i : Fin m ↦ i.1 < W.rank := by ext i; simp
    rw [Finset.card_fin, hfilt, Fin.card_filter_val_lt] at hpart
    have hr_le : W.rank ≤ m := by simpa only [Fintype.card_fin] using W.rank_le_card_height
    omega
  have hS_card : Fintype.card S_idx = (n - W.rank) * (m - W.rank) := by
    let eqv : S_idx ≃ {j : Fin n // W.rank ≤ j.1} × {i : Fin m // W.rank ≤ i.1} :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_prod, hcard_n, hcard_m]
  have hPQ_entry : ∀ (B : Matrix (Fin n) (Fin m) 𝕜) (j : Fin n) (i : Fin m),
      (P₀ * B * Q₀) j i = if W.rank ≤ j.1 ∧ W.rank ≤ i.1 then B j i else 0 := by
    intro B j i
    dsimp only [P₀, Q₀]
    rw [hD.pinvSigmaMatrix_mul_sigmaMatrix_eq, hD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hj : j.1 < W.rank <;> by_cases hi : i.1 < W.rank <;>
      simp [hj, hi, not_lt.mp, not_le.mpr]
  let liftMat : (S_idx → 𝕜) → Matrix (Fin n) (Fin m) 𝕜 := fun f ↦
    Matrix.of fun j i ↦ if h : W.rank ≤ j.1 ∧ W.rank ≤ i.1 then f ⟨(j, i), h⟩ else 0
  have hmem_range : ∀ f : S_idx → 𝕜,
      D.V * liftMat f * D.Uᴴ ∈ LinearMap.range (nullProjectorSandwichLin W) := by
    intro f
    refine ⟨D.V * liftMat f * D.Uᴴ, ?_⟩
    rw [nullProjectorSandwichLin_apply, hD.one_sub_pinv_mul_eq, hD.one_sub_mul_pinv_eq]
    have hPBQ : P₀ * liftMat f * Q₀ = liftMat f := by
      ext j i
      rw [hPQ_entry]
      by_cases hji : W.rank ≤ j.1 ∧ W.rank ≤ i.1 <;> simp [liftMat, hji]
    calc D.V * P₀ * D.Vᴴ * (D.V * liftMat f * D.Uᴴ) * (D.U * Q₀ * D.Uᴴ)
        = D.V * P₀ * (D.Vᴴ * D.V) * liftMat f * (D.Uᴴ * D.U) * Q₀ * D.Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (P₀ * liftMat f * Q₀) * D.Uᴴ := by
            rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = D.V * liftMat f * D.Uᴴ := by rw [hPBQ]
  let toFunφ : LinearMap.range (nullProjectorSandwichLin W) → (S_idx → 𝕜) :=
    fun Z x ↦ (D.Vᴴ * Z.1 * D.U) x.1.1 x.1.2
  let invFunφ : (S_idx → 𝕜) → LinearMap.range (nullProjectorSandwichLin W) :=
    fun f ↦ ⟨D.V * liftMat f * D.Uᴴ, hmem_range f⟩
  have hleft_inv : Function.LeftInverse invFunφ toFunφ := by
    intro z
    obtain ⟨Y, hY⟩ := z.2
    apply Subtype.ext
    rw [nullProjectorSandwichLin_apply, hD.one_sub_pinv_mul_eq, hD.one_sub_mul_pinv_eq] at hY
    let B₀ : Matrix (Fin n) (Fin m) 𝕜 := D.Vᴴ * Y * D.U
    have hZ_eq : z.1 = D.V * (P₀ * B₀ * Q₀) * D.Uᴴ := by
      rw [← hY]
      dsimp only [B₀, P₀, Q₀]
      simp only [Matrix.mul_assoc]
    have hVZU : D.Vᴴ * z.1 * D.U = P₀ * B₀ * Q₀ := by
      rw [hZ_eq]
      calc D.Vᴴ * (D.V * (P₀ * B₀ * Q₀) * D.Uᴴ) * D.U
          = (D.Vᴴ * D.V) * (P₀ * B₀ * Q₀) * (D.Uᴴ * D.U) := by simp only [Matrix.mul_assoc]
        _ = P₀ * B₀ * Q₀ := by
              rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left, Matrix.one_mul,
                Matrix.mul_one]
    have hmat : liftMat (toFunφ z) = P₀ * B₀ * Q₀ := by
      ext j' i'
      dsimp only [liftMat, toFunφ]
      rw [hVZU, Matrix.of_apply, hPQ_entry B₀ j' i']
      by_cases hji : W.rank ≤ j'.1 ∧ W.rank ≤ i'.1 <;> simp [hji]
    dsimp only [invFunφ]
    rw [hmat, ← hZ_eq]
  have hright_inv : Function.RightInverse invFunφ toFunφ := by
    intro f
    ext ⟨⟨j, i⟩, hji⟩
    dsimp only [toFunφ, invFunφ]
    have hsimpl : D.Vᴴ * (D.V * liftMat f * D.Uᴴ) * D.U = liftMat f := by
      calc D.Vᴴ * (D.V * liftMat f * D.Uᴴ) * D.U
          = (D.Vᴴ * D.V) * liftMat f * (D.Uᴴ * D.U) := by simp only [Matrix.mul_assoc]
        _ = liftMat f := by
              rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left, Matrix.one_mul,
                Matrix.mul_one]
    rw [hsimpl]
    dsimp only [liftMat]
    rw [Matrix.of_apply, dite_eq_left hji]
  let φ : LinearMap.range (nullProjectorSandwichLin W) ≃ₗ[𝕜] (S_idx → 𝕜) :=
    { toFun := toFunφ
      invFun := invFunφ
      map_add' := fun Z₁ Z₂ ↦ by
        ext x; simp [toFunφ, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z ↦ by
        ext x; simp [toFunφ, Matrix.mul_smul, Matrix.smul_mul]
      left_inv := hleft_inv
      right_inv := hright_inv }
  rw [LinearEquiv.finrank_eq φ, Module.finrank_fintype_fun_eq_card, hS_card]

/-- The kernel `{Y | (1 - W.pinv * W) * Y * (1 - W * W.pinv) = 0}` has dimension
`m * n - (m - W.rank) * (n - W.rank) = W.rank * (m + n - W.rank)` (`unique.tex:25-27`). -/
theorem finrank_ker_null_projector_sandwich {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker (nullProjectorSandwichLin W)) =
      m * n - (m - W.rank) * (n - W.rank) ∧
      m * n - (m - W.rank) * (n - W.rank) = W.rank * (m + n - W.rank) := by
  have hsum := (nullProjectorSandwichLin W).finrank_range_add_finrank_ker
  rw [finrank_range_null_projector_sandwich, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, Nat.mul_one] at hsum
  have hr_m : W.rank ≤ m := by simpa only [Fintype.card_fin] using W.rank_le_card_height
  have hr_n : W.rank ≤ n := by simpa only [Fintype.card_fin] using W.rank_le_card_width
  have hker : Module.finrank 𝕜 (LinearMap.ker (nullProjectorSandwichLin W)) =
      m * n - (m - W.rank) * (n - W.rank) := by
    have hcomm1 : n * m = m * n := Nat.mul_comm n m
    have hcomm2 : (n - W.rank) * (m - W.rank) = (m - W.rank) * (n - W.rank) := Nat.mul_comm _ _
    omega
  refine ⟨hker, ?_⟩
  have hmn : (m - W.rank) * (n - W.rank) ≤ m * n := Nat.mul_le_mul (Nat.sub_le m _) (Nat.sub_le n _)
  have hrmn : W.rank ≤ m + n := le_trans hr_m (Nat.le_add_right m n)
  zify [hr_m, hr_n, hmn, hrmn]
  ring

/-- **Disjoint `2 ^ W.rank` affine solution families for simple singular values**
(`unique.tex:25-27`): when all strictly positive singular values of `W` are simple, the set of
Riccati solutions partitions into `2 ^ W.rank` pairwise disjoint affine translates of
`LinearMap.range (nullProjectorSandwichLin W)` indexed by sign vectors `ε : Fin W.rank → Bool`. -/
theorem simple_riccati_sign_families {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (hsimple : ∀ i j : Fin (min m n), i.1 < W.rank → j.1 < W.rank → D.σ i = D.σ j → i = j) :
    let base : (Fin W.rank → Bool) → Matrix (Fin n) (Fin m) 𝕜 := fun b ↦
      D.V * D.pinvSigmaMatrix *
        (diagonal fun i : Fin m ↦
          if hi : i.1 < W.rank then (if b ⟨i.1, hi⟩ then (1 : 𝕜) else -1) else 0) * D.Uᴴ
    let fam : (Fin W.rank → Bool) → Set (Matrix (Fin n) (Fin m) 𝕜) := fun b ↦
      (fun Z ↦ base b + Z) '' (LinearMap.range (nullProjectorSandwichLin W) : Set _)
    Fintype.card (Fin W.rank → Bool) = 2 ^ W.rank ∧
      Pairwise (fun b₁ b₂ ↦ Disjoint (fam b₁) (fam b₂)) ∧
      {X : Matrix (Fin n) (Fin m) 𝕜 | X * W * Wᴴ * W * X = Wᴴ} = ⋃ b, fam b := by
  intro base fam
  have hcard : Fintype.card (Fin W.rank → Bool) = 2 ^ W.rank := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hM_valid : ∀ b : Fin W.rank → Bool,
      IsRiccatiBlockDiag D W (diagonal fun i : Fin m ↦
        if hi : i.1 < W.rank then (if b ⟨i.1, hi⟩ then (1 : 𝕜) else -1) else 0) := fun b ↦ by
    refine (isRiccatiBlockDiag_iff_exists_sign_of_simple hsimple _).mpr
      ⟨fun k ↦ if b k then 1 else -1, fun k ↦ ?_, rfl⟩
    dsimp only
    cases b k
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨hcard, ?_, ?_⟩
  · intro b₁ b₂ hbne
    rw [Set.disjoint_left]
    rintro X ⟨Z₁, ⟨Y₁, rfl⟩, rfl⟩ ⟨Z₂, ⟨Y₂, rfl⟩, hXeq⟩
    obtain ⟨hMeq, _⟩ := riccati_soln_unique hD (hM_valid b₁) (hM_valid b₂) hXeq.symm
    apply hbne
    funext k
    have hr_le : W.rank ≤ min m n :=
      le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
    let ik : Fin m := ⟨k.1, lt_of_lt_of_le k.2 (le_trans hr_le (min_le_left m n))⟩
    have hik : ik.1 < W.rank := k.2
    have hk_eq := congrFun (congrFun hMeq ik) ik
    rw [diagonal_apply_eq, diagonal_apply_eq, dite_eq_left hik, dite_eq_left hik] at hk_eq
    have htwo : (1 : 𝕜) ≠ -1 := by
      intro h1
      have h2 : (2 : 𝕜) = 0 := by linear_combination h1
      exact two_ne_zero h2
    have hik_eq : (⟨ik.1, hik⟩ : Fin W.rank) = k := Fin.ext rfl
    rw [hik_eq] at hk_eq
    cases h1 : b₁ k <;> cases h2 : b₂ k
    · rfl
    · rw [h1, h2] at hk_eq; exact absurd hk_eq.symm htwo
    · rw [h1, h2] at hk_eq; exact absurd hk_eq htwo
    · rfl
  · ext X
    rw [Set.mem_ofPred_eq, riccati_iff_exists_sign_diagonal_of_simple hD hsimple X, Set.mem_iUnion]
    constructor
    · rintro ⟨ε, Y, hε, rfl⟩
      let b : Fin W.rank → Bool := fun k ↦ decide (ε k = 1)
      refine ⟨b, (1 - W.pinv * W) * Y * (1 - W * W.pinv), ⟨Y, rfl⟩, ?_⟩
      dsimp only [base]
      congr 3
      ext i j
      rw [diagonal_apply, diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl]
        by_cases hi : i.1 < W.rank
        · rw [dite_eq_left hi, dite_eq_left hi]
          rcases hε ⟨i.1, hi⟩ with h1 | hm1
          · simp [b, h1]
          · have hne1 : (-1 : 𝕜) ≠ 1 := by
              intro h1
              have h2 : (2 : 𝕜) = 0 := by linear_combination -h1
              exact two_ne_zero h2
            simp [b, hm1, hne1]
        · simp [hi]
      · simp [hij]
    · rintro ⟨b, _, ⟨Y, rfl⟩, rfl⟩
      refine ⟨fun k ↦ if b k then 1 else -1, Y, fun k ↦ ?_, rfl⟩
      dsimp only
      cases b k
      · exact Or.inr rfl
      · exact Or.inl rfl

end KroneckerAndDimensions

/-! ### 3. Counterexample for `unique.tex:25-27` and Concrete `2 × 3` Witness -/

section WitnessAndCounterexample

/-- Counterexample to the dimension formula in `unique.tex:25-27` (`arXiv:2409.09035v1`): on the
invertible `2 × 2` matrix `W = diagonal ![2, 1]` with simple singular values (`m = n = W.rank = 2`),
the solution set splits into `2 ^ 2 = 4` singleton affine families of dimension
`finrank_range_null_projector_sandwich W = 0`, whereas the kernel dimension formula
`W.rank * (2 + 2 - W.rank)` written in `unique.tex:27` evaluates to `4 ≠ 0`. -/
theorem unique_dim_erratum_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let D : UnitarySVD ℝ 2 2 := ⟨1, ![2, 1], 1⟩
    D.IsUnitarySVD W ∧
      W.rank = 2 ∧
      (∀ i j : Fin (min 2 2), i.1 < W.rank → j.1 < W.rank → D.σ i = D.σ j → i = j) ∧
      Module.finrank ℝ (LinearMap.range (nullProjectorSandwichLin W)) = 0 ∧
      W.rank * (2 + 2 - W.rank) = 4 ∧
      Module.finrank ℝ (LinearMap.range (nullProjectorSandwichLin W)) ≠
        W.rank * (2 + 2 - W.rank) := by
  intro W D
  have hD : D.IsUnitarySVD W := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]
    · rw [UnitarySVD.eval_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, D, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : W.rank = 2 := by
    rw [← hD.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < D.σ i) = Finset.univ := by
      ext i; fin_cases i <;> simp [D]
    rw [hfilt, Finset.card_fin]
    decide
  have hsimple : ∀ i j : Fin (min 2 2), i.1 < W.rank → j.1 < W.rank → D.σ i = D.σ j → i = j := by
    intro i j _ _ hσ
    fin_cases i <;> fin_cases j <;> simp_all [D]
  have hrange : Module.finrank ℝ (LinearMap.range (nullProjectorSandwichLin W)) = 0 := by
    rw [finrank_range_null_projector_sandwich, hrank]
  have hker_val : W.rank * (2 + 2 - W.rank) = 4 := by rw [hrank]
  exact ⟨hD, hrank, hsimple, hrange, hker_val, by rw [hrange, hker_val]; decide⟩

/-- Concrete `2 × 3` witness for Section 7 (`unique.tex`): for the rank-`1` rectangular matrix
`W = 2 E₀₀` of size `2 × 3` (`m = 2`, `n = 3`, `r = 1`), the `2 ^ 1 = 2` simple-singular-value
solution families each have affine dimension `(3 - 1) * (2 - 1) = 2`, while the null-sandwich
kernel has dimension `2 * 3 - 2 * 1 = 4`. -/
theorem uniqueness_two_three_witness :
    let W : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
    let D : UnitarySVD ℝ 2 3 := ⟨1, ![2, 0], 1⟩
    D.IsUnitarySVD W ∧
      W.rank = 1 ∧
      Module.finrank ℝ (LinearMap.range (nullProjectorSandwichLin W)) = 2 ∧
      Module.finrank ℝ (LinearMap.ker (nullProjectorSandwichLin W)) = 4 := by
  intro W D
  have hD : D.IsUnitarySVD W := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]
    · rw [UnitarySVD.eval_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, D, Matrix.mul_apply, Fin.sum_univ_three]
  have hrank : W.rank = 1 := by
    rw [← hD.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 3) ↦ 0 < D.σ i) = {⟨0, by decide⟩} := by
      ext i; fin_cases i <;> simp [D]
    rw [hfilt, Finset.card_singleton]
  have hrange : Module.finrank ℝ (LinearMap.range (nullProjectorSandwichLin W)) = 2 := by
    rw [finrank_range_null_projector_sandwich, hrank]
  have hker : Module.finrank ℝ (LinearMap.ker (nullProjectorSandwichLin W)) = 4 := by
    rw [(finrank_ker_null_projector_sandwich W).1, hrank]
  exact ⟨hD, hrank, hrange, hker⟩

end WitnessAndCounterexample

end Papers.arxiv_2409_09035
