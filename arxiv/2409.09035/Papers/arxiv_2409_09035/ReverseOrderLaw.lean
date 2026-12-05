module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.MainResult
public import Papers.arxiv_2409_09035.Greville

/-!
# The Reverse Order Law and Lowest-Rank Riccati Solutions

Formalizes Section 6 (*The Reverse Order Law*, `order_law.tex`) of Oskar Kędzierski, *The Reverse
Order Law and the Riccati Equation* (`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Lowest-rank Riccati solutions** (`\label{lem:lowest_rank_solutions}`):
   `range_conjTranspose_le_range_of_riccati`, `lowest_rank_riccati_iff_range_eq`,
   `lowest_rank_riccati_iff_rank_eq`, and `lowest_rank_riccati_svd_tfae`.
2. **Reverse-order Riccati identities and canonical SVD form** (`\label{lem:identities}`,
   `\label{thm:rev_and_riccati}`): `riccati_pinv_mul_identities` and
   `rev_order_law_riccati_and_svd_form`.
3. **Concrete `2 × 3` witness**: `lowestRank_revOrder_two_three_witness`.

## Source correspondence

- `order_law.tex`:
  - `\label{lem:lowest_rank_solutions}` (`order_law.tex:5-18`):
    `range_conjTranspose_le_range_of_riccati`, `lowest_rank_riccati_iff_range_eq`,
    `lowest_rank_riccati_iff_rank_eq`, `lowest_rank_riccati_svd_tfae`.
  - `\label{lem:identities}` (`order_law.tex:20-32`): `riccati_pinv_mul_identities`.
  - `\label{thm:rev_and_riccati}` (`order_law.tex:34-44`): `rev_order_law_riccati_and_svd_form`.
  - For the sharp repair of the concluding remark on `X * W * X = W.pinv`, see
    `Papers/arxiv_2409_09035/PseudoinverseEq.lean`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Lowest-Rank Solutions of the Riccati Equation -/

section LowestRankSolutions

/-- For any solution `X` of the algebraic Riccati equation `X * W * Wᴴ * W * X = Wᴴ`, the column
space of `Wᴴ` is contained in the column space of `X`. -/
theorem range_conjTranspose_le_range_of_riccati {𝕜 m n : Type*} [CommSemiring 𝕜] [Star 𝕜]
    [Fintype m] [Fintype n] {W : Matrix m n 𝕜} {X : Matrix n m 𝕜}
    (hric : X * W * Wᴴ * W * X = Wᴴ) :
    LinearMap.range Wᴴ.mulVecLin ≤ LinearMap.range X.mulVecLin := by
  rintro v ⟨y, rfl⟩
  refine ⟨(W * Wᴴ * W * X) *ᵥ y, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]
  conv_rhs => rw [← hric]
  simp only [Matrix.mul_assoc]

/-- For any Riccati solution `X * W * Wᴴ * W * X = Wᴴ`, `W * X * W = X.pinv` holds if and only
if `LinearMap.range Wᴴ.mulVecLin = LinearMap.range X.mulVecLin`. -/
theorem lowest_rank_riccati_iff_range_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {W : Matrix m n 𝕜} {X : Matrix n m 𝕜} (hric : X * W * Wᴴ * W * X = Wᴴ) :
    W * X * W = X.pinv ↔ LinearMap.range Wᴴ.mulVecLin = LinearMap.range X.mulVecLin := by
  classical
  rw [eq_pinv_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  have h2 : (W * X * W) * X * (W * X * W) = W * X * W := by
    calc (W * X * W) * X * (W * X * W)
        = (W * (X * W * X)) * (W * X * W) := by simp only [Matrix.mul_assoc]
      _ = (W * W.pinv * W) * X * W := by
            rw [mul_self_mul_eq_pinv_of_riccati hric]; simp only [Matrix.mul_assoc]
      _ = W * X * W := by rw [mul_pinv_mul_self]
  have h3 : (X * (W * X * W)).IsHermitian := by
    have hsq : X * (W * X * W) = (X * W) ^ 2 := by rw [sq]; simp only [Matrix.mul_assoc]
    rw [hsq, pow_two_mul_eq_pinv_mul_of_riccati hric]
    exact isHermitian_pinv_mul W
  have h4 : ((W * X * W) * X).IsHermitian := by
    have hsq : (W * X * W) * X = (W * X) ^ 2 := by rw [sq]; simp only [Matrix.mul_assoc]
    rw [hsq, pow_two_mul_eq_mul_pinv_of_riccati hric]
    exact isHermitian_mul_pinv W
  have h1_eq : X * (W * X * W) * X = (W.pinv * W) * X := by
    calc X * (W * X * W) * X = (X * W * X) * W * X := by simp only [Matrix.mul_assoc]
      _ = (W.pinv * W) * X := by rw [mul_self_mul_eq_pinv_of_riccati hric]
  have hle := range_conjTranspose_le_range_of_riccati hric
  constructor
  · rintro ⟨h1, _⟩
    refine le_antisymm hle ?_
    rintro v ⟨u, rfl⟩
    rw [h1_eq] at h1
    have hher : W.pinv * W = Wᴴ * W.pinvᴴ := by
      calc W.pinv * W = (W.pinv * W)ᴴ := (isHermitian_pinv_mul W).eq.symm
        _ = Wᴴ * W.pinvᴴ := conjTranspose_mul _ _
    refine ⟨W.pinvᴴ *ᵥ (X *ᵥ u), ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hher, mulVec_mulVec, h1]
  · intro hrange
    refine ⟨?_, h2, h3, h4⟩
    rw [h1_eq]
    ext j i
    have hmem : X *ᵥ Pi.single i (1 : 𝕜) ∈ LinearMap.range Wᴴ.mulVecLin := by
      rw [hrange]
      exact ⟨Pi.single i 1, rfl⟩
    have hcol := (pinv_mul_mulVec_eq_self_iff W (X *ᵥ Pi.single i (1 : 𝕜))).mpr hmem
    rw [mulVec_mulVec] at hcol
    have hji := congrFun hcol j
    simpa only [mulVec_single_one, col_apply] using hji

/-- For any Riccati solution `X * W * Wᴴ * W * X = Wᴴ`, `W * X * W = X.pinv` holds if and only
if `X.rank = W.rank`. -/
theorem lowest_rank_riccati_iff_rank_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {W : Matrix m n 𝕜} {X : Matrix n m 𝕜} (hric : X * W * Wᴴ * W * X = Wᴴ) :
    W * X * W = X.pinv ↔ X.rank = W.rank := by
  rw [lowest_rank_riccati_iff_range_eq hric]
  have hle := range_conjTranspose_le_range_of_riccati hric
  have hrk : Wᴴ.rank = W.rank := rank_conjTranspose W
  constructor
  · intro heq
    rw [← hrk, Matrix.rank, Matrix.rank, heq]
  · intro hrank
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [← Matrix.rank, ← Matrix.rank, hrk, hrank])

/-- Characterization of lowest-rank Riccati solutions in unitary SVD coordinates: for any
`X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` with
`IsRiccatiBlockDiag D W M`, TFAE:
1. `W * X * W = X.pinv`,
2. `LinearMap.range Wᴴ.mulVecLin = LinearMap.range X.mulVecLin`,
3. `(1 - W.pinv * W) * Y * (1 - W * W.pinv) = 0`. -/
theorem lowest_rank_riccati_svd_tfae {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {X Y : Matrix (Fin n) (Fin m) 𝕜} {M : Matrix (Fin m) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M)
    (hX : X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) :
    [W * X * W = X.pinv,
      LinearMap.range Wᴴ.mulVecLin = LinearMap.range X.mulVecLin,
      (1 - W.pinv * W) * Y * (1 - W * W.pinv) = 0].TFAE := by
  have hric : X * W * Wᴴ * W * X = Wᴴ := (riccati_iff_exists_svd_blockDiag hD X).mpr ⟨M, Y, hM, hX⟩
  tfae_have 1 ↔ 2 := lowest_rank_riccati_iff_range_eq hric
  tfae_have 2 → 3 := by
    intro hrange
    have hPX : (1 - W.pinv * W) * X = 0 := by
      ext j i
      have hmem : X *ᵥ Pi.single i (1 : 𝕜) ∈ LinearMap.range Wᴴ.mulVecLin := by
        rw [hrange]; exact ⟨Pi.single i 1, rfl⟩
      rcases hmem with ⟨u, hu⟩
      rw [mulVecLin_apply] at hu
      have hcol : ((1 - W.pinv * W) * X) *ᵥ Pi.single i (1 : 𝕜) = 0 := by
        calc ((1 - W.pinv * W) * X) *ᵥ Pi.single i (1 : 𝕜)
            = (1 - W.pinv * W) *ᵥ (X *ᵥ Pi.single i (1 : 𝕜)) := (mulVec_mulVec _ _ _).symm
          _ = (1 - W.pinv * W) *ᵥ (Wᴴ *ᵥ u) := by rw [← hu]
          _ = ((1 - W.pinv * W) * Wᴴ) *ᵥ u := mulVec_mulVec _ _ _
          _ = 0 := by rw [one_sub_pinv_mul_mul_conjTranspose, zero_mulVec]
      simpa only [mulVec_single_one, col_apply, Pi.zero_apply, Matrix.zero_apply] using
        congrFun hcol j
    have hPZ : (1 - W.pinv * W) * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) =
        (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
      calc (1 - W.pinv * W) * ((1 - W.pinv * W) * Y * (1 - W * W.pinv))
          = ((1 - W.pinv * W) * (1 - W.pinv * W)) * Y * (1 - W * W.pinv) := by
              simp only [Matrix.mul_assoc]
        _ = (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
              rw [(isIdempotentElem_one_sub_pinv_mul W).eq]
    rw [hX, Matrix.mul_add, hD.one_sub_pinv_mul_mul_svd_term M, zero_add, hPZ] at hPX
    exact hPX
  tfae_have 3 → 2 := by
    intro hZ
    have hX₀ : X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ := by rw [hX, hZ, add_zero]
    refine le_antisymm (range_conjTranspose_le_range_of_riccati hric) ?_
    rw [hX₀]
    exact hD.range_mulVecLin_svd_term_le M
  tfae_finish

end LowestRankSolutions

/-! ### 2. Riccati Identities and SVD Form for the Reverse Order Law -/

section ReverseOrderIdentities

private lemma svd_pinvSigma_mul_diag_rank {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W) :
    D.pinvSigmaMatrix * (diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) =
      D.pinvSigmaMatrix := by
  ext j i
  rw [Matrix.mul_diagonal, UnitarySVD.pinvSigmaMatrix_apply]
  by_cases hji : j.1 = i.1
  · rw [dite_eq_left hji]
    by_cases hi : i.1 < W.rank
    · simp [hi]
    · have hmin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hji ▸ j.2⟩
      have hσ0 : D.σ ⟨i.1, hmin⟩ = 0 := (hD.sigma_eq_zero_iff _).mpr (not_lt.mp hi)
      have hσeq : D.σ ⟨j.1, Nat.lt_min.2 ⟨hji ▸ i.2, j.2⟩⟩ = D.σ ⟨i.1, hmin⟩ :=
        congrArg D.σ (Fin.ext hji)
      rw [hσeq, hσ0]
      simp
  · rw [dite_eq_right hji, zero_mul]

/-- If `X = B.pinv * A.pinv` solves `X * (A * B) * (A * B)ᴴ * (A * B) * X = (A * B)ᴴ`, then
`(A * B) * (B.pinv * A.pinv) * (A * B) = (B.pinv * A.pinv).pinv` and
`(B.pinv * A.pinv) * (A * B) * (B.pinv * A.pinv) = (A * B).pinv`. -/
theorem riccati_pinv_mul_identities {𝕜 m k n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [Fintype n] (A : Matrix m k 𝕜) (B : Matrix k n 𝕜)
    (hric : (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ) :
    (A * B) * (B.pinv * A.pinv) * (A * B) = (B.pinv * A.pinv).pinv ∧
      (B.pinv * A.pinv) * (A * B) * (B.pinv * A.pinv) = (A * B).pinv :=
  ⟨(lowest_rank_riccati_iff_rank_eq hric).mpr (rank_pinv_mul_pinv A B),
    mul_self_mul_eq_pinv_of_riccati hric⟩

/-- **Riccati characterization and canonical SVD form of the reverse order law**:
`(A * B).pinv = B.pinv * A.pinv` holds if and only if `B.pinv * A.pinv` solves the algebraic
Riccati equation for `A * B`. In that case, in any unitary SVD `D` of `A * B`,
`B.pinv * A.pinv` has core block `M = diag(i < (A * B).rank)` satisfying
`IsRiccatiBlockDiag D (A * B) M` and null-space component `Y = 0`. -/
theorem rev_order_law_riccati_and_svd_form {𝕜 : Type*} [RCLike 𝕜] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin n) 𝕜) :
    ((A * B).pinv = B.pinv * A.pinv ↔
      (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ) ∧
    ((A * B).pinv = B.pinv * A.pinv →
      ∀ {D : UnitarySVD 𝕜 m n}, D.IsUnitarySVD (A * B) →
        let M : Matrix (Fin m) (Fin m) 𝕜 :=
          diagonal fun i : Fin m ↦ if i.1 < (A * B).rank then (1 : 𝕜) else 0
        let Y : Matrix (Fin n) (Fin m) 𝕜 := 0
        IsRiccatiBlockDiag D (A * B) M ∧
          B.pinv * A.pinv =
            D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
              (1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv)) := by
  refine ⟨pinv_mul_eq_pinv_mul_pinv_iff_riccati A B, ?_⟩
  intro hrev D hD M Y
  have hM : IsRiccatiBlockDiag D (A * B) M := by
    rw [isRiccatiBlockDiag_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases heq : i = j
      · subst heq
        rcases hij with h | h <;> simp [M, not_lt.mpr h]
      · simp [M, heq]
    · intro i j hne
      have hij : i ≠ j := fun h ↦ hne (congrArg D.σ h)
      have hcast : Fin.castLE (min_le_left m n) i ≠ Fin.castLE (min_le_left m n) j :=
        fun h ↦ hij (Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h))
      simp [M, hcast]
    · ext i j
      rw [Matrix.diagonal_mul_diagonal, diagonal_apply, diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.1 < (A * B).rank <;> simp [hi]
      · simp [hij]
  refine ⟨hM, ?_⟩
  have hPM : D.pinvSigmaMatrix * M = D.pinvSigmaMatrix := svd_pinvSigma_mul_diag_rank hD
  calc B.pinv * A.pinv = (A * B).pinv := hrev.symm
    _ = D.V * D.pinvSigmaMatrix * D.Uᴴ := hD.pinv_eq
    _ = D.V * (D.pinvSigmaMatrix * M) * D.Uᴴ := by rw [hPM]
    _ = D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
          (1 - (A * B).pinv * (A * B)) * Y * (1 - (A * B) * (A * B).pinv) := by
          simp [Y, Matrix.mul_assoc]

end ReverseOrderIdentities

/-! ### 3. Concrete `Fin 2 × Fin 3` Witness -/

section Witness

private def diag23 (a b : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0

private lemma isUnitarySVD_diag23 {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (⟨1, ![a, b], 1⟩ : UnitarySVD ℝ 2 3).IsUnitarySVD (diag23 a b) := by
  refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> [exact le_trans hb hba; exact hb]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.le_def] at hij <;>
      first | exact le_rfl | exact hba | omega
  · rw [UnitarySVD.eval_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diag23, Matrix.mul_apply, Fin.sum_univ_three]

private lemma pinv_diag23 {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (diag23 a b).pinv = Matrix.of fun j i ↦
      if j = 0 ∧ i = 0 then a⁻¹ else if j = 1 ∧ i = 1 then b⁻¹ else 0 := by
  rw [(isUnitarySVD_diag23 hb hba).pinv_eq]
  change (1 : Matrix (Fin 3) (Fin 3) ℝ) *
    (⟨1, ![a, b], 1⟩ : UnitarySVD ℝ 2 3).pinvSigmaMatrix * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ = _
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  ext j i; fin_cases j <;> fin_cases i <;> simp [UnitarySVD.pinvSigmaMatrix_apply]

private lemma diag23_mul_conjTranspose_mul_self (a b : ℝ) :
    diag23 a b * (diag23 a b)ᴴ * diag23 a b = diag23 (a ^ 3) (b ^ 3) := by
  have h1 : diag23 a b * (diag23 a b)ᴴ = diagonal ![a ^ 2, b ^ 2] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [diag23] <;> ring
  rw [h1]; ext i j
  fin_cases i <;> fin_cases j <;> simp [diag23, Matrix.diagonal_mul] <;> ring

private lemma witness_lowest_rank_part :
    let W₁ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
    let X₁ : Matrix (Fin 3) (Fin 2) ℝ := W₁.pinv
    let X₁' : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else if i = 2 ∧ j = 1 then 1 else 0
    (W₁ * X₁ * W₁ = X₁.pinv ∧ LinearMap.range W₁ᴴ.mulVecLin = LinearMap.range X₁.mulVecLin ∧
      X₁.rank = W₁.rank) ∧
    (X₁' * W₁ * W₁ᴴ * W₁ * X₁' = W₁ᴴ ∧ (1 - W₁.pinv * W₁) * X₁' * (1 - W₁ * W₁.pinv) ≠ 0 ∧
      W₁ * X₁' * W₁ ≠ X₁'.pinv ∧ LinearMap.range W₁ᴴ.mulVecLin ≠ LinearMap.range X₁'.mulVecLin ∧
      X₁'.rank ≠ W₁.rank) := by
  intro W₁ X₁ X₁'
  have hW₁_eq : W₁ = diag23 2 0 := by ext i j; simp [W₁, diag23]
  have hD₁ : (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).IsUnitarySVD W₁ := by
    rw [hW₁_eq]; exact isUnitarySVD_diag23 le_rfl (by norm_num)
  have hW₁_rank : W₁.rank = 1 := by
    rw [← hD₁.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 3) ↦
        0 < (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).σ i) = {⟨0, by decide⟩} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt, Finset.card_singleton]
  have hW₁_pinv : W₁.pinv = Matrix.of fun j i ↦ if j = 0 ∧ i = 0 then (1 / 2 : ℝ) else 0 := by
    rw [hW₁_eq, pinv_diag23 le_rfl (by norm_num)]; ext j i; fin_cases j <;> fin_cases i <;> norm_num
  have hric₁ : X₁ * W₁ * W₁ᴴ * W₁ * X₁ = W₁ᴴ := riccati_pinv W₁
  have hlow₁ : W₁ * X₁ * W₁ = X₁.pinv := by dsimp only [X₁]; rw [pinv_pinv, mul_pinv_mul_self]
  have hW₁_gram : W₁ * W₁ᴴ * W₁ = diag23 8 0 := by
    rw [hW₁_eq, diag23_mul_conjTranspose_mul_self]; norm_num
  have hric₁' : X₁' * W₁ * W₁ᴴ * W₁ * X₁' = W₁ᴴ := by
    have hassoc : X₁' * W₁ * W₁ᴴ * W₁ * X₁' = (X₁' * (W₁ * W₁ᴴ * W₁)) * X₁' := by
      simp only [Matrix.mul_assoc]
    have hstep : X₁' * diag23 8 0 =
        Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (4 : ℝ) else 0 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [X₁', diag23]
    rw [hassoc, hW₁_gram, hstep]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [X₁', W₁]
  have hWpW₁ : 1 - W₁.pinv * W₁ = diagonal ![0, 1, 1] := by
    rw [hW₁_pinv]; ext i j
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [W₁]
  have hWWp₁ : 1 - W₁ * W₁.pinv = diagonal ![0, 1] := by
    rw [hW₁_pinv]; ext i j
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [W₁]
  have hrem_eq : (1 - W₁.pinv * W₁) * X₁' * (1 - W₁ * W₁.pinv) =
      Matrix.of fun i j ↦ if i = 2 ∧ j = 1 then (1 : ℝ) else 0 := by
    rw [hWpW₁, hWWp₁]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [X₁', Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hrem₁' : (1 - W₁.pinv * W₁) * X₁' * (1 - W₁ * W₁.pinv) ≠ 0 := by
    rw [hrem_eq]; intro h0; have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 2 1) h0
    simp at h21
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 0]
  have hM₁ : IsRiccatiBlockDiag ⟨1, ![2, 0], 1⟩ W₁ M₁ := by
    rw [isRiccatiBlockDiag_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij; rw [hW₁_rank] at hij; fin_cases i <;> fin_cases j <;> simp [M₁] at hij ⊢
    · intro i j hne
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hne; simp [M₁]; simp [M₁]; exact absurd rfl hne]
    · rw [hW₁_rank]; ext i j; rw [Matrix.diagonal_mul_diagonal]
      fin_cases i <;> fin_cases j <;> norm_num [M₁]
  have hX₁'_svd : X₁' = (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).V *
      (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).pinvSigmaMatrix * M₁ *
      (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).Uᴴ +
      (1 - W₁.pinv * W₁) * X₁' * (1 - W₁ * W₁.pinv) := by
    have hcore : (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).V *
        (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).pinvSigmaMatrix * M₁ *
        (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).Uᴴ =
        Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else 0 := by
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) *
        (⟨1, ![2, 0], 1⟩ : UnitarySVD ℝ 2 3).pinvSigmaMatrix * M₁ *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ = _
      rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
      ext i j; rw [Matrix.mul_diagonal, UnitarySVD.pinvSigmaMatrix_apply]
      fin_cases i <;> fin_cases j <;> norm_num [M₁]
    rw [hcore, hrem_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [X₁']
  have htfae₁' := lowest_rank_riccati_svd_tfae hD₁ hM₁ hX₁'_svd
  have hlow₁'_ne : W₁ * X₁' * W₁ ≠ X₁'.pinv := fun h ↦ hrem₁' ((htfae₁'.out 1 3).mp h)
  exact ⟨⟨hlow₁, (lowest_rank_riccati_iff_range_eq hric₁).mp hlow₁,
      (lowest_rank_riccati_iff_rank_eq hric₁).mp hlow₁⟩,
    ⟨hric₁', hrem₁', hlow₁'_ne, fun h ↦ hrem₁' ((htfae₁'.out 2 3).mp h),
      fun h ↦ hlow₁'_ne ((lowest_rank_riccati_iff_rank_eq hric₁').mpr h)⟩⟩

private lemma witness_rev_order_part :
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 2 else 0
    let B : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![3, 3, 0]
    (A * B).pinv = B.pinv * A.pinv ∧
      (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ ∧
      (A * B) * (B.pinv * A.pinv) * (A * B) = (B.pinv * A.pinv).pinv ∧
      (B.pinv * A.pinv) * (A * B) * (B.pinv * A.pinv) = (A * B).pinv ∧
      ∃ D : UnitarySVD ℝ 2 3, D.IsUnitarySVD (A * B) ∧
        let M := diagonal fun i : Fin 2 ↦ if i.1 < (A * B).rank then (1 : ℝ) else 0
        IsRiccatiBlockDiag D (A * B) M ∧
        B.pinv * A.pinv = D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
          (1 - (A * B).pinv * (A * B)) * (0 : Matrix (Fin 3) (Fin 2) ℝ) *
            (1 - (A * B) * (A * B).pinv) := by
  intro A B
  have hA_eq : A = diag23 2 2 := rfl
  have hAB_eq : A * B = diag23 6 6 := by
    ext i j; rw [Matrix.mul_diagonal]; fin_cases i <;> fin_cases j <;> norm_num [A, B, diag23]
  have hD_AB : (⟨1, ![6, 6], 1⟩ : UnitarySVD ℝ 2 3).IsUnitarySVD (A * B) := by
    rw [hAB_eq]; exact isUnitarySVD_diag23 (by norm_num) le_rfl
  have hA_pinv : A.pinv = Matrix.of fun j i ↦
      if j = 0 ∧ i = 0 then (1 / 2 : ℝ) else if j = 1 ∧ i = 1 then 1 / 2 else 0 := by
    rw [hA_eq, pinv_diag23 (by norm_num) le_rfl]; ext j i; fin_cases j <;> fin_cases i <;> norm_num
  have hB_pinv : B.pinv = diagonal ![1 / 3, 1 / 3, 0] := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · simp only [B, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · simp only [B, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · simp only [B, Matrix.diagonal_mul_diagonal]
      rw [isHermitian_diagonal_iff]; intro i; fin_cases i <;> simp
    · simp only [B, Matrix.diagonal_mul_diagonal]
      rw [isHermitian_diagonal_iff]; intro i; fin_cases i <;> simp
  have hAB_pinv : (A * B).pinv = Matrix.of fun j i ↦
      if j = 0 ∧ i = 0 then (1 / 6 : ℝ) else if j = 1 ∧ i = 1 then 1 / 6 else 0 := by
    rw [hAB_eq, pinv_diag23 (by norm_num) le_rfl]; ext j i; fin_cases j <;> fin_cases i <;> norm_num
  have hrev_eq : (A * B).pinv = B.pinv * A.pinv := by
    rw [hAB_pinv, hB_pinv, hA_pinv]; ext i j; rw [Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> norm_num
  have hAB_ric := (rev_order_law_riccati_and_svd_form A B).1.mp hrev_eq
  obtain ⟨hid₁, hid₂⟩ := riccati_pinv_mul_identities A B hAB_ric
  obtain ⟨hM_AB, hsvd_AB⟩ := (rev_order_law_riccati_and_svd_form A B).2 hrev_eq hD_AB
  exact ⟨hrev_eq, hAB_ric, hid₁, hid₂, ⟨_, hD_AB, hM_AB, hsvd_AB⟩⟩

/-- Concrete `Fin 2 × Fin 3` witness verifying the lowest-rank Riccati characterization (both a
lowest-rank solution and a higher-rank Riccati solution) and the reverse-order Riccati identities
and canonical SVD form (`M = diag(i < (A * B).rank)` and `Y = 0`). -/
theorem lowestRank_revOrder_two_three_witness :
    let W₁ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
    let X₁ : Matrix (Fin 3) (Fin 2) ℝ := W₁.pinv
    let X₁' : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else if i = 2 ∧ j = 1 then 1 else 0
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 2 else 0
    let B : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![3, 3, 0]
    (W₁ * X₁ * W₁ = X₁.pinv ∧ LinearMap.range W₁ᴴ.mulVecLin = LinearMap.range X₁.mulVecLin ∧
      X₁.rank = W₁.rank) ∧
    (X₁' * W₁ * W₁ᴴ * W₁ * X₁' = W₁ᴴ ∧ (1 - W₁.pinv * W₁) * X₁' * (1 - W₁ * W₁.pinv) ≠ 0 ∧
      W₁ * X₁' * W₁ ≠ X₁'.pinv ∧ LinearMap.range W₁ᴴ.mulVecLin ≠ LinearMap.range X₁'.mulVecLin ∧
      X₁'.rank ≠ W₁.rank) ∧
    ((A * B).pinv = B.pinv * A.pinv ∧
      (B.pinv * A.pinv) * (A * B) * (A * B)ᴴ * (A * B) * (B.pinv * A.pinv) = (A * B)ᴴ ∧
      (A * B) * (B.pinv * A.pinv) * (A * B) = (B.pinv * A.pinv).pinv ∧
      (B.pinv * A.pinv) * (A * B) * (B.pinv * A.pinv) = (A * B).pinv ∧
      ∃ D : UnitarySVD ℝ 2 3, D.IsUnitarySVD (A * B) ∧
        let M := diagonal fun i : Fin 2 ↦ if i.1 < (A * B).rank then (1 : ℝ) else 0
        IsRiccatiBlockDiag D (A * B) M ∧
        B.pinv * A.pinv = D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
          (1 - (A * B).pinv * (A * B)) * (0 : Matrix (Fin 3) (Fin 2) ℝ) *
            (1 - (A * B) * (A * B).pinv)) :=
  ⟨witness_lowest_rank_part.1, witness_lowest_rank_part.2, witness_rev_order_part⟩

end Witness

end Papers.arxiv_2409_09035
