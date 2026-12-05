module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.MainResultCore

/-!
# Main Result: Orthogonal Projectors, Tripotency, and Simple Singular Values

Formalizes the main theorems, basis-matrix recovery, tripotent projector corollaries, and simple
singular-value specialization from Section 5 (`riccati.tex`) of Oskar Kędzierski, *The Reverse
Order Law and the Riccati Equation* (`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Orthogonal-projector solution form, block involutivity, and Schur basis recovery**:
   `riccati_iff_exists_orthogonal_projection_soln`, `isRiccatiBlockDiag_block_involutive`, and
   `fromRows_riccati_basis_inv` (`\label{eq:eigenspace}`).
2. **Pseudoinverse and tripotent corollaries** (`\label{cor:equivalent}`,
   `\label{cor:tripotent}`): `mul_self_mul_eq_pinv_of_riccati`,
   `pow_two_mul_eq_mul_pinv_of_riccati`, `pow_two_mul_eq_pinv_mul_of_riccati`,
   `pow_three_mul_eq_self_of_riccati`, `pow_three_mul_left_eq_self_of_riccati`, and
   `riccati_tripotent_and_projectors`.
3. **Simple singular-value specialization** (`riccati.tex:102-106`):
   `isRiccatiBlockDiag_iff_exists_sign_of_simple` and
   `riccati_iff_exists_sign_diagonal_of_simple`.
4. **Concrete `2 × 3` witness**: `mainResult_two_three_witness`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

section MainTheorem

/-- Orthogonal-projector form of the main SVD solution formula, writing the null-space term with
`Submodule.starProjectionMatrix` onto `LinearMap.ker W.toEuclideanLin` and
`LinearMap.ker Wᴴ.toEuclideanLin`. -/
theorem riccati_iff_exists_orthogonal_projection_soln {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (X : Matrix (Fin n) (Fin m) 𝕜) :
    X * W * Wᴴ * W * X = Wᴴ ↔
      ∃ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜),
        IsRiccatiBlockDiag D W M ∧
          X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
            (LinearMap.ker W.toEuclideanLin).starProjectionMatrix * Y *
              (LinearMap.ker Wᴴ.toEuclideanLin).starProjectionMatrix := by
  rw [← one_sub_pinv_mul_eq_starProjectionMatrix W, ← one_sub_mul_pinv_eq_starProjectionMatrix W]
  exact riccati_iff_exists_svd_blockDiag hD X

/-- For any `M` satisfying `IsRiccatiBlockDiag D W M` and any strictly positive singular value
`s > 0`, the submatrix of `M` on the index block `{i : Fin (min m n) // D.σ i = s}` has size equal
to `Module.finrank 𝕜 (Module.End.eigenspace (W * Wᴴ).mulVecLin ((s ^ 2 : ℝ) : 𝕜))` and squares to
the identity matrix on that block. -/
theorem isRiccatiBlockDiag_block_involutive
    {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) {M : Matrix (Fin m) (Fin m) 𝕜} (hM : IsRiccatiBlockDiag D W M)
    {s : ℝ} (hs : 0 < s) :
    let idx := {i : Fin (min m n) // D.σ i = s}
    let emb : idx → Fin m := fun i ↦ Fin.castLE (min_le_left m n) i.1
    Fintype.card idx =
        Module.finrank 𝕜 (Module.End.eigenspace (W * Wᴴ).mulVecLin ((s ^ 2 : ℝ) : 𝕜)) ∧
      (M.submatrix emb emb) ^ 2 = 1 := by
  intro idx emb
  have hcard : Fintype.card idx =
      Module.finrank 𝕜 (Module.End.eigenspace (W * Wᴴ).mulVecLin ((s ^ 2 : ℝ) : 𝕜)) := by
    rw [hD.finrank_eigenspace_mul_conjTranspose_eq_card hs]
    exact Fintype.card_of_subtype (Finset.univ.filter fun i : Fin (min m n) ↦ D.σ i = s)
      (fun _ ↦ Finset.mem_filter_univ _)
  refine ⟨hcard, ?_⟩
  rw [sq]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi_lt : i.1 < W.rank := (hD.sigma_pos_iff_lt_rank i).mp (hi ▸ hs)
  have hM_sq := congrFun (congrFun hM.2.2 (emb ⟨i, hi⟩)) (emb ⟨j, hj⟩)
  rw [Matrix.mul_apply, diagonal_apply] at hM_sq
  have hsum_eq :
      (∑ k : idx, M (emb ⟨i, hi⟩) (emb k) * M (emb k) (emb ⟨j, hj⟩)) =
        ∑ r : Fin m, M (emb ⟨i, hi⟩) r * M r (emb ⟨j, hj⟩) := by
    symm
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.filter fun r : Fin m ↦ ∃ hrm : r.1 < min m n, D.σ ⟨r.1, hrm⟩ = s)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij'
        (fun r hr ↦
          let hp := (Finset.mem_filter.mp hr).2
          ⟨⟨r.1, hp.1⟩, hp.2⟩)
        (fun k _ ↦ emb k)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k.1.2, k.2⟩⟩)
        (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ Subtype.ext (Fin.ext rfl))
        (fun r hr ↦ ?_)
      rfl
    · intro r _ hr
      have hnr : ¬ ∃ hrm : r.1 < min m n, D.σ ⟨r.1, hrm⟩ = s := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hr
      by_cases hrr : r.1 < W.rank
      · have hr_le : W.rank ≤ min m n :=
          le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
            (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
        have hrm : r.1 < min m n := lt_of_lt_of_le hrr hr_le
        have hne : D.σ i ≠ D.σ ⟨r.1, hrm⟩ := fun heq ↦ hnr ⟨hrm, heq.symm.trans hi⟩
        have h0 := hM.2.1 i ⟨r.1, hrm⟩ hne
        have h0' : M (emb ⟨i, hi⟩) r = 0 := by
          simpa only [emb, show Fin.castLE (min_le_left m n) ⟨r.1, hrm⟩ = r from Fin.ext rfl]
            using h0
        rw [h0', zero_mul]
      · rw [hM.1 _ r (Or.inr (not_lt.mp hrr)), zero_mul]
  dsimp only [submatrix_apply]
  rw [hsum_eq, hM_sq]
  by_cases hij : (⟨i, hi⟩ : idx) = ⟨j, hj⟩
  · cases hij
    have hilt' : (emb ⟨i, hi⟩).1 < W.rank := hi_lt
    simp [hilt']
  · have hne_emb : emb ⟨i, hi⟩ ≠ emb ⟨j, hj⟩ := fun heq ↦
      hij (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)))
    rw [ite_eq_right hne_emb, ite_eq_right hij]

/-- Schur-method stacked basis representation (`\label{eq:eigenspace}`): for any unitary SVD `D`
of `W`, block-diagonal involutive `M`, and matrix `Y`, the stacked `(m + n) × m` matrix `Z` with
top block `D.U` and bottom block
`D.V * D.pinvSigmaMatrix * M + (1 - W.pinv * W) * Y * (1 - W * W.pinv) * D.U` spans the Riccati
invariant subspace of `X` and recovers `X = Z₂ * Z₁⁻¹`. -/
theorem fromRows_riccati_basis_inv {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {M : Matrix (Fin m) (Fin m) 𝕜} (hM : IsRiccatiBlockDiag D W M)
    (Y : Matrix (Fin n) (Fin m) 𝕜) :
    let X := D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)
    let Z₁ : Matrix (Fin m) (Fin m) 𝕜 := D.U
    let Z₂ : Matrix (Fin n) (Fin m) 𝕜 :=
      D.V * D.pinvSigmaMatrix * M + (1 - W.pinv * W) * Y * (1 - W * W.pinv) * D.U
    ∃ hric : X * W * Wᴴ * W * X = Wᴴ,
      IsUnit Z₁ ∧ Z₂ * Z₁⁻¹ = X ∧
        LinearMap.range (fromRows Z₁ Z₂).mulVecLin =
          (riccatiEquivInvariantSubspace W ⟨X, hric⟩).1 := by
  intro X Z₁ Z₂
  have hric : X * W * Wᴴ * W * X = Wᴴ :=
    (riccati_iff_exists_svd_blockDiag hD X).mpr ⟨M, Y, hM, rfl⟩
  have hU_unit : IsUnit Z₁ :=
    ⟨⟨D.U, D.Uᴴ, hD.mul_conjTranspose_left, hD.conjTranspose_mul_left⟩, rfl⟩
  have hZ₂_eq : Z₂ = X * Z₁ := by
    dsimp only [Z₂, X, Z₁]
    rw [Matrix.add_mul, Matrix.mul_assoc (D.V * D.pinvSigmaMatrix * M) D.Uᴴ D.U,
      hD.conjTranspose_mul_left, Matrix.mul_one]
  have hinv : Z₂ * Z₁⁻¹ = X := by
    rw [hZ₂_eq, Matrix.mul_assoc,
      mul_nonsing_inv Z₁ ((isUnit_iff_isUnit_det Z₁).mp hU_unit), Matrix.mul_one]
  refine ⟨hric, hU_unit, hinv, ?_⟩
  rw [riccatiEquivInvariantSubspace_apply_eq_range_fromRows, hZ₂_eq]
  simpa only [Matrix.one_mul] using
    range_fromRows_mul_unit_eq (1 : Matrix (Fin m) (Fin m) 𝕜) X hU_unit

end MainTheorem

section Corollaries

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Any solution `X` of `X * W * Wᴴ * W * X = Wᴴ` satisfies `X * W * X = W.pinv` (on `Fin`). -/
theorem mul_self_mul_eq_pinv_of_riccati_svd
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W)
    {X : Matrix (Fin n) (Fin m) 𝕜} (hric : X * W * Wᴴ * W * X = Wᴴ) :
    X * W * X = W.pinv := by
  obtain ⟨M, Y, hM, rfl⟩ := (riccati_iff_exists_svd_blockDiag h X).mp hric
  let X₀ : Matrix (Fin n) (Fin m) 𝕜 := D.V * D.pinvSigmaMatrix * M * D.Uᴴ
  let Z : Matrix (Fin n) (Fin m) 𝕜 := (1 - W.pinv * W) * Y * (1 - W * W.pinv)
  have hZW : Z * W = 0 := by
    calc Z * W = (1 - W.pinv * W) * Y * ((1 - W * W.pinv) * W) := by simp only [Z, Matrix.mul_assoc]
      _ = 0 := by rw [one_sub_mul_pinv_mul, Matrix.mul_zero]
  have hWZ : W * Z = 0 := by
    calc W * Z = (W * (1 - W.pinv * W)) * Y * (1 - W * W.pinv) := by simp only [Z, Matrix.mul_assoc]
      _ = 0 := by rw [mul_one_sub_pinv_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hXWX : (X₀ + Z) * W * (X₀ + Z) = X₀ * W * X₀ := by
    calc (X₀ + Z) * W * (X₀ + Z) = (X₀ * W + Z * W) * (X₀ + Z) := by rw [Matrix.add_mul]
      _ = (X₀ * W) * X₀ + X₀ * (W * Z) := by
          rw [hZW, add_zero, Matrix.mul_add, Matrix.mul_assoc X₀ W Z]
      _ = X₀ * W * X₀ := by rw [hWZ, Matrix.mul_zero, add_zero]
  rw [hXWX, h.pinv_eq, h.eq_eval, UnitarySVD.eval_def]
  have hSM : D.sigmaMatrix * D.pinvSigmaMatrix * M = M := by
    rw [h.sigmaMatrix_mul_pinvSigmaMatrix_eq]
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i.1 < W.rank
    · simp [hi]
    · simp [hi, hM.1 i j (Or.inl (not_lt.mp hi))]
  have hPM : D.pinvSigmaMatrix * (M * M) = D.pinvSigmaMatrix := by
    rw [hM.2.2]
    ext j i
    rw [Matrix.mul_diagonal, UnitarySVD.pinvSigmaMatrix_apply]
    by_cases hji : j.1 = i.1
    · rw [dite_eq_left hji]
      by_cases hi : i.1 < W.rank
      · simp [hi]
      · have hmin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hji ▸ j.2⟩
        have hσ0 : D.σ ⟨i.1, hmin⟩ = 0 := (h.sigma_eq_zero_iff _).mpr (not_lt.mp hi)
        have hσeq : D.σ ⟨j.1, Nat.lt_min.2 ⟨hji ▸ i.2, j.2⟩⟩ = D.σ ⟨i.1, hmin⟩ :=
          congrArg D.σ (Fin.ext hji)
        rw [hσeq, hσ0]; simp
    · rw [dite_eq_right hji, zero_mul]
  calc X₀ * (D.U * D.sigmaMatrix * D.Vᴴ) * X₀
      = D.V * D.pinvSigmaMatrix * M * (D.Uᴴ * D.U) * D.sigmaMatrix * (D.Vᴴ * D.V) *
          D.pinvSigmaMatrix * M * D.Uᴴ := by simp only [X₀, Matrix.mul_assoc]
    _ = D.V * (D.pinvSigmaMatrix * M * (D.sigmaMatrix * D.pinvSigmaMatrix * M)) * D.Uᴴ := by
          rw [h.conjTranspose_mul_left, h.conjTranspose_mul_right, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * (D.pinvSigmaMatrix * (M * M)) * D.Uᴴ := by
          simp only [Matrix.mul_assoc, hSM]
    _ = D.V * D.pinvSigmaMatrix * D.Uᴴ := by simp only [hPM, Matrix.mul_assoc]

end Corollaries

section GeneralCorollaries

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Every solution `X` of `X * W * Wᴴ * W * X = Wᴴ` satisfies `X * W * X = W.pinv`. -/
theorem mul_self_mul_eq_pinv_of_riccati {W : Matrix m n 𝕜} {X : Matrix n m 𝕜}
    (hric : X * W * Wᴴ * W * X = Wᴴ) : X * W * X = W.pinv := by
  let e₁ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let e₂ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let W' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) 𝕜 := reindex e₁ e₂ W
  let X' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) 𝕜 := reindex e₂ e₁ X
  obtain ⟨D, hSVD⟩ := exists_unitarySVD W'
  have hric' : X' * W' * W'ᴴ * W' * X' = W'ᴴ := by
    calc X' * W' * W'ᴴ * W' * X'
        = reindex e₂ e₁ (X * W * Wᴴ * W * X) := by
            dsimp only [X', W']
            rw [conjTranspose_reindex]
            simp only [reindex_apply, submatrix_mul_equiv]
      _ = reindex e₂ e₁ Wᴴ := by rw [hric]
      _ = W'ᴴ := conjTranspose_reindex e₁ e₂ W
  have hpinv' := mul_self_mul_eq_pinv_of_riccati_svd hSVD hric'
  have hre : reindex e₂ e₁ (X * W * X) = reindex e₂ e₁ W.pinv := by
    calc reindex e₂ e₁ (X * W * X) = X' * W' * X' := by
          simp only [X', W', reindex_apply, submatrix_mul_equiv]
      _ = W'.pinv := hpinv'
      _ = reindex e₂ e₁ W.pinv := reindex_pinv e₁ e₂ W
  exact (reindex e₂ e₁).injective hre

/-- Every solution `X` of `X * W * Wᴴ * W * X = Wᴴ` satisfies `(W * X) ^ 2 = W * W.pinv`. -/
theorem pow_two_mul_eq_mul_pinv_of_riccati [DecidableEq m] {W : Matrix m n 𝕜} {X : Matrix n m 𝕜}
    (hric : X * W * Wᴴ * W * X = Wᴴ) : (W * X) ^ 2 = W * W.pinv := by
  calc (W * X) ^ 2 = W * (X * W * X) := by rw [sq]; simp only [Matrix.mul_assoc]
    _ = W * W.pinv := by rw [mul_self_mul_eq_pinv_of_riccati hric]

/-- Every solution `X` of `X * W * Wᴴ * W * X = Wᴴ` satisfies `(X * W) ^ 2 = W.pinv * W`. -/
theorem pow_two_mul_eq_pinv_mul_of_riccati [DecidableEq n] {W : Matrix m n 𝕜} {X : Matrix n m 𝕜}
    (hric : X * W * Wᴴ * W * X = Wᴴ) : (X * W) ^ 2 = W.pinv * W := by
  calc (X * W) ^ 2 = (X * W * X) * W := by rw [sq]; simp only [Matrix.mul_assoc]
    _ = W.pinv * W := by rw [mul_self_mul_eq_pinv_of_riccati hric]

/-- Every solution `X` of `X * W * Wᴴ * W * X = Wᴴ` satisfies `(W * X) ^ 3 = W * X`. -/
theorem pow_three_mul_eq_self_of_riccati [DecidableEq m] {W : Matrix m n 𝕜} {X : Matrix n m 𝕜}
    (hric : X * W * Wᴴ * W * X = Wᴴ) : (W * X) ^ 3 = W * X := by
  calc (W * X) ^ 3 = (W * X) ^ 2 * (W * X) := by rw [pow_succ]
    _ = (W * W.pinv) * (W * X) := by rw [pow_two_mul_eq_mul_pinv_of_riccati hric]
    _ = (W * W.pinv * W) * X := by simp only [Matrix.mul_assoc]
    _ = W * X := by rw [mul_pinv_mul_self]

/-- Every solution `X` of `X * W * Wᴴ * W * X = Wᴴ` satisfies `(X * W) ^ 3 = X * W`. -/
theorem pow_three_mul_left_eq_self_of_riccati [DecidableEq n] {W : Matrix m n 𝕜} {X : Matrix n m 𝕜}
    (hric : X * W * Wᴴ * W * X = Wᴴ) : (X * W) ^ 3 = X * W := by
  classical
  let e₁ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let e₂ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let W' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) 𝕜 := reindex e₁ e₂ W
  let X' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) 𝕜 := reindex e₂ e₁ X
  obtain ⟨D, hSVD⟩ := exists_unitarySVD W'
  have hric' : X' * W' * W'ᴴ * W' * X' = W'ᴴ := by
    calc X' * W' * W'ᴴ * W' * X'
        = reindex e₂ e₁ (X * W * Wᴴ * W * X) := by
            dsimp only [X', W']
            rw [conjTranspose_reindex]
            simp only [reindex_apply, submatrix_mul_equiv]
      _ = reindex e₂ e₁ Wᴴ := by rw [hric]
      _ = W'ᴴ := conjTranspose_reindex e₁ e₂ W
  obtain ⟨M, Y, _, hX'⟩ := (riccati_iff_exists_svd_blockDiag hSVD X').mp hric'
  have hWX' : W'.pinv * W' * (X' * W') = X' * W' := by
    rw [hX']
    let X₀ := D.V * D.pinvSigmaMatrix * M * D.Uᴴ
    have hZ : ((1 - W'.pinv * W') * Y * (1 - W' * W'.pinv)) * W' = 0 := by
      calc ((1 - W'.pinv * W') * Y * (1 - W' * W'.pinv)) * W'
          = (1 - W'.pinv * W') * Y * ((1 - W' * W'.pinv) * W') := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [one_sub_mul_pinv_mul, Matrix.mul_zero]
    have hX₀ : (1 - W'.pinv * W') * X₀ = 0 := hSVD.one_sub_pinv_mul_mul_svd_term M
    have hproj : W'.pinv * W' * X₀ = X₀ := by
      rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hX₀
    rw [Matrix.add_mul, hZ, add_zero]
    change W'.pinv * W' * (X₀ * W') = X₀ * W'
    rw [← Matrix.mul_assoc (W'.pinv * W') X₀ W', hproj]
  have hWX : W.pinv * W * (X * W) = X * W := by
    apply (reindex e₂ e₂).injective
    dsimp only [W', X'] at hWX'
    rw [reindex_pinv e₁ e₂ W] at hWX'
    simpa only [reindex_apply, submatrix_mul_equiv] using hWX'
  calc (X * W) ^ 3 = (X * W) ^ 2 * (X * W) := by rw [pow_succ]
    _ = (W.pinv * W) * (X * W) := by rw [pow_two_mul_eq_pinv_mul_of_riccati hric]
    _ = X * W := hWX

end GeneralCorollaries

/-- **Projector-square and tripotent corollary (`\label{cor:tripotent}`)**: for any solution `X`
of `X * W * Wᴴ * W * X = Wᴴ`, `(W * X) ^ 2` and `(X * W) ^ 2` equal the orthogonal projections
onto `range W` and `range Wᴴ` (`W * W.pinv` and `W.pinv * W`), and both `W * X` and `X * W` are
tripotent. -/
theorem riccati_tripotent_and_projectors {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : Matrix m n 𝕜} {X : Matrix n m 𝕜} (hric : X * W * Wᴴ * W * X = Wᴴ) :
    (W * X) ^ 2 = (LinearMap.range W.toEuclideanLin).starProjectionMatrix ∧
      (X * W) ^ 2 = (LinearMap.range Wᴴ.toEuclideanLin).starProjectionMatrix ∧
      (W * X) ^ 3 = W * X ∧
      (X * W) ^ 3 = X * W :=
  ⟨(pow_two_mul_eq_mul_pinv_of_riccati hric).trans (mul_pinv_eq_starProjectionMatrix W),
    (pow_two_mul_eq_pinv_mul_of_riccati hric).trans (pinv_mul_eq_starProjectionMatrix W),
    pow_three_mul_eq_self_of_riccati hric,
    pow_three_mul_left_eq_self_of_riccati hric⟩

/-! ### 3. Simple Singular Values Specialization -/

section SimpleSingularValues

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- When `D.σ` is injective on `{i : Fin (min m n) | i.1 < W.rank}`, `IsRiccatiBlockDiag D W M`
holds if and only if `M` is diagonal with entries `± 1` on `{i : Fin m | i.1 < W.rank}` and `0`
elsewhere. -/
theorem isRiccatiBlockDiag_iff_exists_sign_of_simple
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (hsimple : ∀ i j : Fin (min m n), i.1 < W.rank → j.1 < W.rank → D.σ i = D.σ j → i = j)
    (M : Matrix (Fin m) (Fin m) 𝕜) :
    IsRiccatiBlockDiag D W M ↔
      ∃ ε : Fin W.rank → 𝕜,
        (∀ k : Fin W.rank, ε k = 1 ∨ ε k = -1) ∧
          M = diagonal fun i : Fin m ↦ if hi : i.1 < W.rank then ε ⟨i.1, hi⟩ else 0 := by
  have hr_le : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  constructor
  · intro hM
    have hdiag_zero : ∀ i j : Fin m, i ≠ j → M i j = 0 := by
      intro i j hij
      by_cases hi : i.1 < W.rank <;> by_cases hj : j.1 < W.rank
      · let i' : Fin (min m n) := ⟨i.1, lt_of_lt_of_le hi hr_le⟩
        let j' : Fin (min m n) := ⟨j.1, lt_of_lt_of_le hj hr_le⟩
        have hσne : D.σ i' ≠ D.σ j' := fun hσeq ↦ by
          have heq := hsimple i' j' hi hj hσeq
          exact hij (Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) heq))
        simpa only [i', j', show Fin.castLE (min_le_left m n) i' = i from Fin.ext rfl,
          show Fin.castLE (min_le_left m n) j' = j from Fin.ext rfl] using hM.2.1 i' j' hσne
      · exact hM.1 i j (Or.inr (not_lt.mp hj))
      · exact hM.1 i j (Or.inl (not_lt.mp hi))
      · exact hM.1 i j (Or.inl (not_lt.mp hi))
    let ε : Fin W.rank → 𝕜 := fun k ↦ M ⟨k.1, lt_of_lt_of_le k.2 (le_trans hr_le (min_le_left m n))⟩
      ⟨k.1, lt_of_lt_of_le k.2 (le_trans hr_le (min_le_left m n))⟩
    have hM_eq : M = diagonal fun i : Fin m ↦ if hi : i.1 < W.rank then ε ⟨i.1, hi⟩ else 0 := by
      ext i j
      rw [diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        by_cases hi : i.1 < W.rank
        · exact dite_eq_left hi ▸ rfl
        · rw [dite_eq_right hi]
          exact hM.1 i i (Or.inl (not_lt.mp hi))
      · rw [ite_eq_right hij]
        exact hdiag_zero i j hij
    refine ⟨ε, ?_, hM_eq⟩
    intro k
    let ik : Fin m := ⟨k.1, lt_of_lt_of_le k.2 (le_trans hr_le (min_le_left m n))⟩
    have hsq := congrFun (congrFun hM.2.2 ik) ik
    rw [hM_eq, Matrix.diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at hsq
    have hik : ik.1 < W.rank := k.2
    rw [dite_eq_left hik, ite_eq_left hik] at hsq
    exact sq_eq_one_iff.mp (by rwa [sq])
  · rintro ⟨ε, hε, rfl⟩
    rw [isRiccatiBlockDiag_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rw [diagonal_apply]
      by_cases heq : i = j
      · subst heq
        rcases hij with hi | hi <;> simp [not_lt.mpr hi]
      · exact ite_eq_right heq
    · intro i j hσne
      have hne : Fin.castLE (min_le_left m n) i ≠ Fin.castLE (min_le_left m n) j :=
        fun heq ↦ hσne (congrArg D.σ (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)))
      exact diagonal_apply_ne _ hne
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      by_cases hi : i.1 < W.rank
      · rw [dite_eq_left hi, ite_eq_left hi]
        rcases hε ⟨i.1, hi⟩ with h1 | hm1
        · rw [h1, mul_one]
        · rw [hm1]; ring
      · simp [hi]

/-- Simple singular-value Riccati solution formula (`riccati.tex:102-106`): when the positive
singular values of `W` are simple, `X` solves `X * W * Wᴴ * W * X = Wᴴ` if and only if
`X = D.V * D.pinvSigmaMatrix * diagonal (fun i ↦ if hi : i.1 < W.rank then ε ⟨i.1, hi⟩ else 0) *
D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` with `ε k ∈ {1, -1}`. -/
theorem riccati_iff_exists_sign_diagonal_of_simple
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (hsimple : ∀ i j : Fin (min m n), i.1 < W.rank → j.1 < W.rank → D.σ i = D.σ j → i = j)
    (X : Matrix (Fin n) (Fin m) 𝕜) :
    X * W * Wᴴ * W * X = Wᴴ ↔
      ∃ (ε : Fin W.rank → 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜),
        (∀ k : Fin W.rank, ε k = 1 ∨ ε k = -1) ∧
          X = D.V * D.pinvSigmaMatrix *
            (diagonal fun i : Fin m ↦ if hi : i.1 < W.rank then ε ⟨i.1, hi⟩ else 0) * D.Uᴴ +
            (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
  rw [riccati_iff_exists_svd_blockDiag hD X]
  constructor
  · rintro ⟨M, Y, hM, rfl⟩
    obtain ⟨ε, hε, rfl⟩ :=
      (isRiccatiBlockDiag_iff_exists_sign_of_simple hsimple M).mp hM
    exact ⟨ε, Y, hε, rfl⟩
  · rintro ⟨ε, Y, hε, rfl⟩
    exact ⟨_, Y,
      (isRiccatiBlockDiag_iff_exists_sign_of_simple hsimple _).mpr ⟨ε, hε, rfl⟩, rfl⟩

end SimpleSingularValues

/-! ### 4. Concrete `2 × 3` Repeated-Block and Simple-Singular-Value Witnesses -/

section Witness

/-- Concrete `2 × 3` witness verifying Theorem `riccati_iff_exists_svd_blockDiag` both on a
repeated singular value (`σ = ![2, 2]`, with a non-diagonal involutive `2 × 2` core `M_rep`
satisfying `M_rep ^ 2 = 1`) and on a simple singular value (`σ = ![3, 0]`, with sign choice `-1`
and non-zero null-space term), together with `X * W * X = W.pinv` and tripotency `(W * X) ^ 3 =
W * X`. -/
theorem mainResult_two_three_witness :
    let W_rep : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then 2 else 0
    let M_rep : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else 1
    let X_rep : Matrix (Fin 3) (Fin 2) ℝ :=
      (⟨1, ![2, 2], 1⟩ : UnitarySVD ℝ 2 3).V *
        (⟨1, ![2, 2], 1⟩ : UnitarySVD ℝ 2 3).pinvSigmaMatrix * M_rep *
        (⟨1, ![2, 2], 1⟩ : UnitarySVD ℝ 2 3).Uᴴ
    let W_simp : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else 0
    let X_simp : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -(1 / 3 : ℝ) else if i = 2 ∧ j = 1 then 5 else 0
    ((⟨1, ![2, 2], 1⟩ : UnitarySVD ℝ 2 3).IsUnitarySVD W_rep ∧
      IsRiccatiBlockDiag ⟨1, ![2, 2], 1⟩ W_rep M_rep ∧
      M_rep 0 1 = 1 ∧
      X_rep * W_rep * W_repᴴ * W_rep * X_rep = W_repᴴ ∧
      X_rep * W_rep * X_rep = W_rep.pinv ∧
      (W_rep * X_rep) ^ 3 = W_rep * X_rep) ∧
    (X_simp * W_simp * W_simpᴴ * W_simp * X_simp = W_simpᴴ ∧
      X_simp * W_simp * X_simp = W_simp.pinv ∧
      (W_simp * X_simp) ^ 3 = W_simp * X_simp ∧
      (W_simp * X_simp) ^ 2 ≠ W_simp * X_simp) := by
  intro W_rep M_rep X_rep W_simp X_simp
  let D_rep : UnitarySVD ℝ 2 3 := ⟨1, ![2, 2], 1⟩
  have hD_rep : D_rep.IsUnitarySVD W_rep := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D_rep]
    · intro i j _; fin_cases i <;> fin_cases j <;> norm_num [D_rep]
    · rw [UnitarySVD.eval_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W_rep, D_rep, Matrix.mul_apply, Fin.sum_univ_three]
  have hrank_rep : W_rep.rank = 2 := by
    rw [← hD_rep.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 3) ↦ 0 < D_rep.σ i) = Finset.univ := by
      ext i; fin_cases i <;> simp [D_rep]
    rw [hfilt, Finset.card_fin]
    decide
  have hM_rep : IsRiccatiBlockDiag D_rep W_rep M_rep := by
    rw [isRiccatiBlockDiag_iff, hrank_rep]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rcases hij with hi | hj
      · exact absurd i.2 (not_lt.mpr hi)
      · exact absurd j.2 (not_lt.mpr hj)
    · intro i j hne
      exfalso; apply hne
      fin_cases i <;> fin_cases j <;> rfl
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
      fin_cases i <;> fin_cases j <;> simp [M_rep]
  have hX_rep_ric : X_rep * W_rep * W_repᴴ * W_rep * X_rep = W_repᴴ := by
    refine (riccati_iff_exists_svd_blockDiag hD_rep X_rep).mpr ⟨M_rep, 0, hM_rep, ?_⟩
    simp [X_rep, D_rep]
  have hX_simp_ric : X_simp * W_simp * W_simpᴴ * W_simp * X_simp = W_simpᴴ := by
    have hgram : W_simp * W_simpᴴ * W_simp =
        Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (27 : ℝ) else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [W_simp, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
          Fin.sum_univ_three]
    have hassoc : X_simp * W_simp * W_simpᴴ * W_simp * X_simp =
        (X_simp * (W_simp * W_simpᴴ * W_simp)) * X_simp := by simp only [Matrix.mul_assoc]
    rw [hassoc, hgram]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X_simp, W_simp, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
        Fin.sum_univ_three]
  have hX_simp_ne2 : (W_simp * X_simp) ^ 2 ≠ W_simp * X_simp := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    norm_num [sq, W_simp, X_simp, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] at h00
  exact ⟨⟨hD_rep, hM_rep, by simp [M_rep], hX_rep_ric,
      mul_self_mul_eq_pinv_of_riccati hX_rep_ric,
      (riccati_tripotent_and_projectors hX_rep_ric).2.2.1⟩,
    ⟨hX_simp_ric, mul_self_mul_eq_pinv_of_riccati hX_simp_ric,
      (riccati_tripotent_and_projectors hX_simp_ric).2.2.1, hX_simp_ne2⟩⟩

end Witness


end Papers.arxiv_2409_09035
