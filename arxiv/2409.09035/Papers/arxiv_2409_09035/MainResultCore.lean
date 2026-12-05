module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.SchurTrick

/-!
# Algebraic Matrix Riccati Equation: SVD Block-Diagonal Core

Formalizes the baseline pseudoinverse Riccati solution and the SVD block-diagonal core
characterization from Section 5 (`riccati.tex`) of Oskar Kędzierski, *The Reverse Order Law and
the Riccati Equation* (`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Moore–Penrose baseline**: `riccati_pinv`.
2. **SVD block-diagonal involutive core**: `IsRiccatiBlockDiag`, `isRiccatiBlockDiag_def`,
   `isRiccatiBlockDiag_iff`.
3. **Full SVD characterization (`\label{thm:main}`, `\label{eq:soln}`)**:
   `riccati_iff_exists_svd_blockDiag`.

## Source correspondence

- `riccati.tex`:
  - `riccati.tex:1`: `riccati_pinv`.
  - `\label{thm:main}`, `\label{eq:soln}` (`riccati.tex:3-69`): `IsRiccatiBlockDiag`,
    `riccati_iff_exists_svd_blockDiag`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

section BasicRiccati

/-- The Moore–Penrose pseudoinverse `W.pinv` always solves the algebraic Riccati equation
`X * W * Wᴴ * W * X = Wᴴ` (`riccati.tex:1`). -/
theorem riccati_pinv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (W : Matrix m n 𝕜) :
    W.pinv * W * Wᴴ * W * W.pinv = Wᴴ := by
  have h1 : W.pinv * W * Wᴴ = Wᴴ := by
    calc W.pinv * W * Wᴴ = (W.pinv * W)ᴴ * Wᴴ := by rw [(isHermitian_pinv_mul W).eq]
      _ = (W * (W.pinv * W))ᴴ := (conjTranspose_mul _ _).symm
      _ = (W * W.pinv * W)ᴴ := by rw [Matrix.mul_assoc]
      _ = Wᴴ := by rw [mul_pinv_mul_self]
  have h2 : Wᴴ * W * W.pinv = Wᴴ :=
    (isMoorePenroseInverse_pinv W).isLeastSquaresInverse.conjTranspose_mul_self_mul
  calc W.pinv * W * Wᴴ * W * W.pinv
      = (W.pinv * W * Wᴴ) * W * W.pinv := rfl
    _ = Wᴴ * W * W.pinv := by rw [h1]
    _ = Wᴴ := h2


end BasicRiccati

section SVDRiccati

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Block-diagonal involutive core predicate in SVD coordinates for `D : UnitarySVD 𝕜 m n` and
`W : Matrix (Fin m) (Fin n) 𝕜`: `M : Matrix (Fin m) (Fin m) 𝕜` vanishes outside the top-left
`W.rank × W.rank` block, vanishes between distinct singular values of `W`, and squares to
`diag(i < W.rank)`. -/
def IsRiccatiBlockDiag (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜)
    (M : Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  (∀ i j : Fin m, (W.rank ≤ i.1 ∨ W.rank ≤ j.1) → M i j = 0) ∧
    (∀ i j : Fin (min m n), D.σ i ≠ D.σ j →
      M (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_left m n) j) = 0) ∧
    M * M = diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0

/-- Definitional expansion of `Matrix.IsRiccatiBlockDiag`. -/
theorem isRiccatiBlockDiag_def (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜)
    (M : Matrix (Fin m) (Fin m) 𝕜) :
    IsRiccatiBlockDiag D W M ↔
      (∀ i j : Fin m, (W.rank ≤ i.1 ∨ W.rank ≤ j.1) → M i j = 0) ∧
        (∀ i j : Fin (min m n), D.σ i ≠ D.σ j →
          M (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_left m n) j) = 0) ∧
        M * M = diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0 := Iff.rfl

/-- Equivalence characterization of `Matrix.IsRiccatiBlockDiag`. -/
@[grind =]
theorem isRiccatiBlockDiag_iff {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    {M : Matrix (Fin m) (Fin m) 𝕜} :
    IsRiccatiBlockDiag D W M ↔
      (∀ i j : Fin m, (W.rank ≤ i.1 ∨ W.rank ≤ j.1) → M i j = 0) ∧
        (∀ i j : Fin (min m n), D.σ i ≠ D.σ j →
          M (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_left m n) j) = 0) ∧
        M * M = diagonal fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0 := Iff.rfl

private lemma isRiccatiBlockDiag_commute_sigma
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} {M : Matrix (Fin m) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M) :
    M * (D.sigmaMatrix * D.sigmaMatrixᴴ) = (D.sigmaMatrix * D.sigmaMatrixᴴ) * M := by
  rw [D.sigmaMatrix_mul_conjTranspose_self]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.1 < W.rank <;> by_cases hj : j.1 < W.rank
  · have hr_le : W.rank ≤ min m n :=
      le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
    have him : i.1 < min m n := lt_of_lt_of_le hi hr_le
    have hjm : j.1 < min m n := lt_of_lt_of_le hj hr_le
    rw [dite_eq_left him, dite_eq_left hjm]
    by_cases hs : D.σ ⟨i.1, him⟩ = D.σ ⟨j.1, hjm⟩
    · rw [hs, mul_comm]
    · have h0 := hM.2.1 ⟨i.1, him⟩ ⟨j.1, hjm⟩ hs
      have hM0 : M i j = 0 := by
        simpa only [show Fin.castLE (min_le_left m n) ⟨i.1, him⟩ = i from Fin.ext rfl,
          show Fin.castLE (min_le_left m n) ⟨j.1, hjm⟩ = j from Fin.ext rfl] using h0
      simp [hM0]
  · simp [hM.1 i j (Or.inr (not_lt.mp hj))]
  · simp [hM.1 i j (Or.inl (not_lt.mp hi))]
  · simp [hM.1 i j (Or.inl (not_lt.mp hi))]

private lemma pinvSigmaMatrix_mul_sigma_mul_conjTranspose
    (D : UnitarySVD 𝕜 m n) :
    D.pinvSigmaMatrix * (D.sigmaMatrix * D.sigmaMatrixᴴ) = D.sigmaMatrixᴴ := by
  rw [D.sigmaMatrix_mul_conjTranspose_self]
  ext j i
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, UnitarySVD.sigmaMatrix_apply]
  by_cases hji : j.1 = i.1
  · have hi_min : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hji ▸ j.2⟩
    rw [dite_eq_left hi_min, dite_eq_left hji.symm, UnitarySVD.pinvSigmaMatrix_apply,
      dite_eq_left hji]
    have hσeq : D.σ ⟨j.1, Nat.lt_min.2 ⟨hji ▸ i.2, j.2⟩⟩ = D.σ ⟨i.1, hi_min⟩ :=
      congrArg D.σ (Fin.ext hji)
    have hσeq' : D.σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hji.symm ▸ j.2⟩⟩ = D.σ ⟨i.1, hi_min⟩ := rfl
    rw [hσeq, hσeq', RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
    by_cases hs : D.σ ⟨i.1, hi_min⟩ = 0
    · simp [hs]
    · exact congrArg (fun x : ℝ ↦ (x : 𝕜)) (by field_simp [hs])
  · have hne : i.1 ≠ j.1 := fun he ↦ hji he.symm
    rw [UnitarySVD.pinvSigmaMatrix_apply, dite_eq_right hji, dite_eq_right hne, zero_mul, star_zero]

private lemma sigma_mul_pinvSigma_mul_sigma_mul_conj
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) :
    D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix * D.pinvSigmaMatrix =
      D.sigmaMatrix * D.sigmaMatrixᴴ := by
  rw [Matrix.mul_assoc _ D.sigmaMatrix, h.sigmaMatrix_mul_pinvSigmaMatrix_eq,
    D.sigmaMatrix_mul_conjTranspose_self]
  ext i j
  rw [Matrix.mul_diagonal, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hr : i.1 < W.rank
    · simp [hr]
    · by_cases hm : i.1 < min m n
      · have hσ0 : D.σ ⟨i.1, hm⟩ = 0 := (h.sigma_eq_zero_iff _).mpr (not_lt.mp hr)
        simp [hm, hσ0, hr]
      · simp [hm, hr]
  · rw [ite_eq_right hij, zero_mul]

private lemma mul_conjTranspose_mul_self_eq
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W) :
    W * Wᴴ * W = D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) * D.Vᴴ := by
  calc W * Wᴴ * W
      = (D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ) * (D.U * D.sigmaMatrix * D.Vᴴ) := by
          rw [h.mul_conjTranspose_eq, h.eq_eval, UnitarySVD.eval_def]
    _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ) * (D.Uᴴ * D.U) * D.sigmaMatrix * D.Vᴴ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) * D.Vᴴ := by
          rw [h.conjTranspose_mul_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma sigma_mul_conj_mul_sigma_apply
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W)
    (hr_le : W.rank ≤ min m n) (a : Fin m) (b : Fin n) :
    (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) a b =
      if hlt : a.1 < W.rank ∧ a.1 = b.1 then
        ((D.σ ⟨a.1, lt_of_lt_of_le hlt.1 hr_le⟩ ^ 3 : ℝ) : 𝕜)
      else 0 := by
  rw [Matrix.mul_apply, D.sigmaMatrix_mul_conjTranspose_self, Finset.sum_eq_single a]
  · rw [diagonal_apply_eq, UnitarySVD.sigmaMatrix_apply]
    by_cases ha : a.1 < min m n
    · rw [dite_eq_left ha]
      by_cases hab : a.1 = b.1
      · rw [dite_eq_left hab]
        by_cases har : a.1 < W.rank
        · rw [dite_eq_left ⟨har, hab⟩, ← RCLike.ofReal_mul]
          exact congrArg (fun x : ℝ ↦ (x : 𝕜)) (by
            have hσeq : D.σ ⟨a.1, ha⟩ = D.σ ⟨a.1, lt_of_lt_of_le har hr_le⟩ := rfl
            rw [hσeq]; ring)
        · have hnot : ¬ (a.1 < W.rank ∧ a.1 = b.1) := fun hlt ↦ har hlt.1
          have hσ0 : D.σ ⟨a.1, ha⟩ = 0 := (h.sigma_eq_zero_iff _).mpr (not_lt.mp har)
          rw [dite_eq_right hnot, hσ0]; simp
      · have hnot : ¬ (a.1 < W.rank ∧ a.1 = b.1) := fun hlt ↦ hab hlt.2
        rw [dite_eq_right hab, dite_eq_right hnot, mul_zero]
    · have har : ¬ a.1 < W.rank := fun hlt ↦ ha (lt_of_lt_of_le hlt hr_le)
      have hnot : ¬ (a.1 < W.rank ∧ a.1 = b.1) := fun hlt ↦ har hlt.1
      rw [dite_eq_right ha, dite_eq_right hnot, zero_mul]
  · intro c _ hc; rw [diagonal_apply, ite_eq_right hc.symm, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ a) hm

private lemma riccati_entry_of_riccati_coords
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W)
    {X : Matrix (Fin n) (Fin m) 𝕜} (hric : X * W * Wᴴ * W * X = Wᴴ)
    (hr_le : W.rank ≤ min m n) (j : Fin n) (i : Fin m) :
    let B : Matrix (Fin n) (Fin m) 𝕜 := D.Vᴴ * X * D.U
    let σr : Fin W.rank → ℝ := fun a ↦ D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩
    (∑ k : Fin W.rank,
      B j (Fin.castLE (le_trans hr_le (min_le_left m n)) k) * ((σr k ^ 3 : ℝ) : 𝕜) *
        B (Fin.castLE (le_trans hr_le (min_le_right m n)) k) i) = D.sigmaMatrixᴴ j i := by
  intro B σr
  have hX_eq : X = D.V * B * D.Uᴴ := by
    calc X = (D.V * D.Vᴴ) * X * (D.U * D.Uᴴ) := by
          rw [h.mul_conjTranspose_right, h.mul_conjTranspose_left, Matrix.one_mul, Matrix.mul_one]
      _ = D.V * B * D.Uᴴ := by simp only [B, Matrix.mul_assoc]
  have hB_ric : B * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) * B = D.sigmaMatrixᴴ := by
    have hconj : D.Vᴴ * (X * (W * Wᴴ * W) * X) * D.U = D.Vᴴ * Wᴴ * D.U :=
      congrArg (fun Z ↦ D.Vᴴ * Z * D.U) (by simpa only [Matrix.mul_assoc] using hric)
    have hlhs : D.Vᴴ * (X * (W * Wᴴ * W) * X) * D.U =
        B * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) * B := by
      rw [hX_eq, mul_conjTranspose_mul_self_eq h]
      calc D.Vᴴ * ((D.V * B * D.Uᴴ) * (D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) *
            D.Vᴴ) * (D.V * B * D.Uᴴ)) * D.U
          = (D.Vᴴ * D.V) * B * (D.Uᴴ * D.U) * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) *
              (D.Vᴴ * D.V) * B * (D.Uᴴ * D.U) := by simp only [Matrix.mul_assoc]
        _ = B * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) * B := by
              rw [h.conjTranspose_mul_right, h.conjTranspose_mul_left]
              simp only [Matrix.one_mul, Matrix.mul_one]
    have hrhs : D.Vᴴ * Wᴴ * D.U = D.sigmaMatrixᴴ := by
      rw [h.eq_eval, UnitarySVD.eval_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc D.Vᴴ * (D.V * (D.sigmaMatrixᴴ * D.Uᴴ)) * D.U
          = (D.Vᴴ * D.V) * D.sigmaMatrixᴴ * (D.Uᴴ * D.U) := by simp only [Matrix.mul_assoc]
        _ = D.sigmaMatrixᴴ := by
              rw [h.conjTranspose_mul_right, h.conjTranspose_mul_left, Matrix.one_mul,
                Matrix.mul_one]
    rw [hlhs, hrhs] at hconj
    exact hconj
  have heq := congrFun (congrFun hB_ric j) i
  rw [Matrix.mul_apply] at heq
  have hterm :
      (∑ c : Fin n, (B * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix)) j c * B c i) =
        ∑ c : Fin n, if hc : c.1 < W.rank then
          B j ⟨c.1, lt_of_lt_of_le hc (le_trans hr_le (min_le_left m n))⟩ *
            ((σr ⟨c.1, hc⟩ ^ 3 : ℝ) : 𝕜) * B c i
        else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.mul_apply]
    by_cases hc : c.1 < W.rank
    · have hcm : c.1 < m := lt_of_lt_of_le hc (le_trans hr_le (min_le_left m n))
      rw [dite_eq_left hc, Finset.sum_eq_single ⟨c.1, hcm⟩]
      · simp [sigma_mul_conj_mul_sigma_apply h hr_le, hc, σr]
      · intro a _ ha
        have hne : a.1 ≠ c.1 := fun he ↦ ha (Fin.ext he)
        have hnot : ¬ (a.1 < W.rank ∧ a.1 = c.1) := fun hlt ↦ hne hlt.2
        rw [sigma_mul_conj_mul_sigma_apply h hr_le, dite_eq_right hnot, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right hc]
      have hsum0 :
          ∑ a : Fin m, B j a * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) a c = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases hac : a.1 = c.1
        · have har : ¬ a.1 < W.rank := fun hlt ↦ hc (hac ▸ hlt)
          rw [sigma_mul_conj_mul_sigma_apply h hr_le, dite_eq_right (fun hlt ↦ har hlt.1), mul_zero]
        · rw [sigma_mul_conj_mul_sigma_apply h hr_le, dite_eq_right (fun hlt ↦ hac hlt.2), mul_zero]
      rw [hsum0, zero_mul]
  rw [hterm] at heq
  rw [← heq, ← Finset.sum_subset (s₁ := Finset.univ.filter fun c : Fin n ↦ c.1 < W.rank)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij'
      (fun k _ ↦ Fin.castLE (le_trans hr_le (min_le_right m n)) k)
      (fun c hc ↦ ⟨c.1, (Finset.mem_filter.mp hc).2⟩)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)
      (fun k _ ↦ ?_)
    rw [dite_eq_left (show (Fin.castLE (le_trans hr_le (min_le_right m n)) k).1 < W.rank from k.2)]
    rfl
  · intro c _ hc; rw [dite_eq_right (show ¬ c.1 < W.rank by simpa using hc)]

private lemma topLeft_riccati_core
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W)
    {B : Matrix (Fin n) (Fin m) 𝕜} (hr_le : W.rank ≤ min m n)
    (hB_entry : ∀ (j : Fin n) (i : Fin m),
      (∑ k : Fin W.rank,
        B j (Fin.castLE (le_trans hr_le (min_le_left m n)) k) *
          ((D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ ^ 3 : ℝ) : 𝕜) *
          B (Fin.castLE (le_trans hr_le (min_le_right m n)) k) i) = D.sigmaMatrixᴴ j i) :
    let σr : Fin W.rank → ℝ := fun a ↦ D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩
    let B₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := Matrix.of fun a b ↦
      B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
        (Fin.castLE (le_trans hr_le (min_le_left m n)) b)
    let Sr : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := diagonal fun k ↦ (σr k : 𝕜)
    let M₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := Sr * B₁₁
    (∀ a b : Fin W.rank, σr a ≠ σr b → B₁₁ a b = 0) ∧
      M₁₁ * M₁₁ = 1 ∧ IsUnit (B₁₁ * Sr ^ 3) ∧ IsUnit (Sr ^ 3 * B₁₁) := by
  intro σr B₁₁ Sr M₁₁
  have hσr_pos : ∀ a : Fin W.rank, 0 < σr a := fun a ↦
    (h.sigma_pos_iff_lt_rank ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩).mpr a.2
  have hSr_pow : ∀ p : ℕ, Sr ^ p = diagonal fun k ↦ ((σr k ^ p : ℝ) : 𝕜) := fun p ↦ by
    dsimp only [Sr]; rw [diagonal_pow]; congr 1; funext k; rw [Pi.pow_apply, ← RCLike.ofReal_pow]
  have hB₁₁_eq : B₁₁ * Sr ^ 3 * B₁₁ = Sr := by
    ext a b
    have h1 := hB_entry (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
      (Fin.castLE (le_trans hr_le (min_le_left m n)) b)
    rw [hSr_pow 3, Matrix.mul_apply]
    have hsum : (∑ x : Fin W.rank, (B₁₁ * diagonal fun k ↦ ((σr k ^ 3 : ℝ) : 𝕜)) a x * B₁₁ x b) =
        D.sigmaMatrixᴴ (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
          (Fin.castLE (le_trans hr_le (min_le_left m n)) b) := by
      rw [← h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_diagonal]; rfl
    dsimp only [Sr]
    rw [hsum, Matrix.conjTranspose_apply, UnitarySVD.sigmaMatrix_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, dite_eq_left
        (show (Fin.castLE (le_trans hr_le (min_le_left m n)) a).1 =
          (Fin.castLE (le_trans hr_le (min_le_right m n)) a).1 from rfl),
        RCLike.star_def, RCLike.conj_ofReal]
      exact congrArg (fun x ↦ (D.σ x : 𝕜)) (Fin.ext rfl)
    · have hval : (Fin.castLE (le_trans hr_le (min_le_left m n)) b).1 ≠
          (Fin.castLE (le_trans hr_le (min_le_right m n)) a).1 :=
        fun he ↦ hab (Fin.ext he.symm)
      rw [dite_eq_right hval, ite_eq_right hab, star_zero]
  let K : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := Sr ^ 3 * B₁₁
  have hK2 : K * K = Sr ^ 4 := by
    calc K * K = Sr ^ 3 * (B₁₁ * Sr ^ 3 * B₁₁) := by simp only [K, Matrix.mul_assoc]
      _ = Sr ^ 3 * Sr := by rw [hB₁₁_eq]
      _ = Sr ^ 4 := by rw [← pow_succ]
  have hK_comm : K * Sr ^ 4 = Sr ^ 4 * K := by
    calc K * Sr ^ 4 = K * (K * K) := by rw [hK2]
      _ = (K * K) * K := (Matrix.mul_assoc K K K).symm
      _ = Sr ^ 4 * K := by rw [hK2]
  have hK_block : ∀ a b : Fin W.rank, σr a ≠ σr b → K a b = 0 := by
    intro a b hne
    have heq := congrFun (congrFun hK_comm a) b
    rw [hSr_pow 4, Matrix.mul_diagonal, Matrix.diagonal_mul] at heq
    have hdiff : ((σr a ^ 4 - σr b ^ 4 : ℝ) : 𝕜) * K a b = 0 := by
      have h1 : (((σr a ^ 4 : ℝ) : 𝕜) - ((σr b ^ 4 : ℝ) : 𝕜)) * K a b = 0 := by
        linear_combination -heq
      simpa only [RCLike.ofReal_sub] using h1
    have hne4 : σr a ^ 4 - σr b ^ 4 ≠ 0 := fun h0 ↦ hne
      ((pow_left_inj₀ (hσr_pos a).le (hσr_pos b).le (by norm_num)).mp (sub_eq_zero.mp h0))
    have hc0 : ((σr a ^ 4 - σr b ^ 4 : ℝ) : 𝕜) ≠ 0 := by
      simpa only [ne_eq, RCLike.ofReal_eq_zero] using hne4
    exact (mul_eq_zero.mp hdiff).resolve_left hc0
  have hB₁₁_block : ∀ a b : Fin W.rank, σr a ≠ σr b → B₁₁ a b = 0 := by
    intro a b hne
    have hKa : K a b = ((σr a ^ 3 : ℝ) : 𝕜) * B₁₁ a b := by
      dsimp only [K]; rw [hSr_pow 3, Matrix.diagonal_mul]
    rw [hK_block a b hne] at hKa
    have hpos3 : ((σr a ^ 3 : ℝ) : 𝕜) ≠ 0 := by
      simpa only [ne_eq, RCLike.ofReal_eq_zero] using (pow_pos (hσr_pos a) 3).ne'
    exact (mul_eq_zero.mp hKa.symm).resolve_left hpos3
  have hB₁₁_comm : B₁₁ * Sr = Sr * B₁₁ := by
    ext a b; dsimp only [Sr]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hσ : σr a = σr b
    · rw [hσ, mul_comm]
    · rw [hB₁₁_block a b hσ, zero_mul, mul_zero]
  have hM₁₁_comm : M₁₁ * Sr = Sr * M₁₁ := by
    calc M₁₁ * Sr = Sr * (B₁₁ * Sr) := by simp only [M₁₁, Matrix.mul_assoc]
      _ = Sr * (Sr * B₁₁) := by rw [hB₁₁_comm]
  have hSr_unit : IsUnit Sr := by
    rw [isUnit_iff_isUnit_det, det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
    simpa only [ne_eq, RCLike.ofReal_eq_zero] using (hσr_pos k).ne'
  have hM₁₁_sq : M₁₁ * M₁₁ = 1 := by
    have hM_Sr2 : M₁₁ * Sr ^ 2 = Sr ^ 2 * M₁₁ := by
      calc M₁₁ * Sr ^ 2 = (M₁₁ * Sr) * Sr := by rw [sq, ← Matrix.mul_assoc]
        _ = (Sr * M₁₁) * Sr := by rw [hM₁₁_comm]
        _ = Sr * (M₁₁ * Sr) := Matrix.mul_assoc _ _ _
        _ = Sr * (Sr * M₁₁) := by rw [hM₁₁_comm]
        _ = Sr ^ 2 * M₁₁ := by rw [← Matrix.mul_assoc, ← sq]
    have hSr2_eq : Sr ^ 2 * (M₁₁ * M₁₁) = Sr ^ 2 * 1 := by
      calc Sr ^ 2 * (M₁₁ * M₁₁) = (Sr ^ 2 * M₁₁) * M₁₁ := (Matrix.mul_assoc _ _ _).symm
        _ = (M₁₁ * Sr ^ 2) * M₁₁ := by rw [hM_Sr2]
        _ = Sr * B₁₁ * Sr ^ 2 * (Sr * B₁₁) := by dsimp only [M₁₁]
        _ = Sr * (B₁₁ * (Sr ^ 2 * Sr) * B₁₁) := by simp only [Matrix.mul_assoc]
        _ = Sr * (B₁₁ * Sr ^ 3 * B₁₁) := by rw [← pow_succ]
        _ = Sr * Sr := by rw [hB₁₁_eq]
        _ = Sr ^ 2 * 1 := by rw [← sq, Matrix.mul_one]
    exact (hSr_unit.pow 2).mul_left_cancel hSr2_eq
  have hB₁₁_unit : IsUnit B₁₁ := by
    have hB_eq : B₁₁ = Sr⁻¹ * M₁₁ := by
      calc B₁₁ = (Sr⁻¹ * Sr) * B₁₁ := by
            rw [Sr.nonsing_inv_mul ((isUnit_iff_isUnit_det Sr).mp hSr_unit), Matrix.one_mul]
        _ = Sr⁻¹ * M₁₁ := by simp only [M₁₁, Matrix.mul_assoc]
    rw [hB_eq]
    exact (isUnit_nonsing_inv_iff.mpr hSr_unit).mul ⟨⟨M₁₁, M₁₁, hM₁₁_sq, hM₁₁_sq⟩, rfl⟩
  exact ⟨hB₁₁_block, hM₁₁_sq, hB₁₁_unit.mul (hSr_unit.pow 3), (hSr_unit.pow 3).mul hB₁₁_unit⟩

private lemma offDiag_zero_of_riccati_coords
    (D : UnitarySVD 𝕜 m n) {W : Matrix (Fin m) (Fin n) 𝕜} (hr_le : W.rank ≤ min m n)
    {B : Matrix (Fin n) (Fin m) 𝕜}
    (hB_entry : ∀ (j : Fin n) (i : Fin m),
      (∑ k : Fin W.rank,
        B j (Fin.castLE (le_trans hr_le (min_le_left m n)) k) *
          ((D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ ^ 3 : ℝ) : 𝕜) *
          B (Fin.castLE (le_trans hr_le (min_le_right m n)) k) i) = D.sigmaMatrixᴴ j i)
    (hBSr_unit : IsUnit ((Matrix.of fun a b : Fin W.rank ↦
        B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
          (Fin.castLE (le_trans hr_le (min_le_left m n)) b)) *
      (diagonal fun k : Fin W.rank ↦ (D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ : 𝕜)) ^ 3))
    (hSrB_unit : IsUnit ((diagonal fun k : Fin W.rank ↦
        (D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ : 𝕜)) ^ 3 *
      (Matrix.of fun a b : Fin W.rank ↦
        B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
          (Fin.castLE (le_trans hr_le (min_le_left m n)) b)))) :
    (∀ (a : Fin W.rank) (i : Fin m), W.rank ≤ i.1 →
      B (Fin.castLE (le_trans hr_le (min_le_right m n)) a) i = 0) ∧
    (∀ (j : Fin n) (b : Fin W.rank), W.rank ≤ j.1 →
      B j (Fin.castLE (le_trans hr_le (min_le_left m n)) b) = 0) := by
  let σr : Fin W.rank → ℝ := fun a ↦ D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩
  let B₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := Matrix.of fun a b ↦
    B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
      (Fin.castLE (le_trans hr_le (min_le_left m n)) b)
  let Sr : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := diagonal fun k ↦ (σr k : 𝕜)
  have hSr3 : Sr ^ 3 = diagonal fun k ↦ ((σr k ^ 3 : ℝ) : 𝕜) := by
    dsimp only [Sr]; rw [diagonal_pow]; congr 1; funext k; rw [Pi.pow_apply, ← RCLike.ofReal_pow]
  refine ⟨?_, ?_⟩
  · intro a i hi
    let v : Fin W.rank → 𝕜 := fun k ↦ B (Fin.castLE (le_trans hr_le (min_le_right m n)) k) i
    have hv : (B₁₁ * Sr ^ 3) *ᵥ v = 0 := by
      ext a'
      have h1 := hB_entry (Fin.castLE (le_trans hr_le (min_le_right m n)) a') i
      have hS0 : D.sigmaMatrixᴴ (Fin.castLE (le_trans hr_le (min_le_right m n)) a') i = 0 := by
        rw [Matrix.conjTranspose_apply, UnitarySVD.sigmaMatrix_apply]
        have hne : i.1 ≠ (Fin.castLE (le_trans hr_le (min_le_right m n)) a').1 :=
          fun he ↦ absurd (he ▸ a'.2) (not_lt.mpr hi)
        rw [dite_eq_right hne, star_zero]
      rw [hS0] at h1
      rw [Matrix.mulVec, dotProduct, hSr3, Pi.zero_apply]
      simpa only [Matrix.mul_diagonal, B₁₁, v, Matrix.of_apply] using h1
    exact congrFun ((mulVec_injective_of_isUnit hBSr_unit) (hv.trans (mulVec_zero _).symm)) a
  · intro j b hj
    let w : Fin W.rank → 𝕜 := fun k ↦ B j (Fin.castLE (le_trans hr_le (min_le_left m n)) k)
    have hw : w ᵥ* (Sr ^ 3 * B₁₁) = 0 := by
      ext b'
      have h1 := hB_entry j (Fin.castLE (le_trans hr_le (min_le_left m n)) b')
      have hS0 : D.sigmaMatrixᴴ j (Fin.castLE (le_trans hr_le (min_le_left m n)) b') = 0 := by
        rw [Matrix.conjTranspose_apply, UnitarySVD.sigmaMatrix_apply]
        have hne : (Fin.castLE (le_trans hr_le (min_le_left m n)) b').1 ≠ j.1 :=
          fun he ↦ absurd (he.symm ▸ b'.2) (not_lt.mpr hj)
        rw [dite_eq_right hne, star_zero]
      rw [hS0] at h1
      rw [Matrix.vecMul, dotProduct, hSr3, Pi.zero_apply, ← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diagonal_mul, mul_assoc]; rfl
    have hw0 : w = 0 := (Matrix.vecMul_injective_iff_isUnit.mpr hSrB_unit)
      (show w ᵥ* (Sr ^ 3 * B₁₁) = 0 ᵥ* (Sr ^ 3 * B₁₁) by rw [hw, zero_vecMul])
    exact congrFun hw0 b

private lemma isRiccatiBlockDiag_of_topLeft
    (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜) (hr_le : W.rank ≤ min m n)
    {B : Matrix (Fin n) (Fin m) 𝕜}
    (hB₁₁_block : ∀ a b : Fin W.rank,
      D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ ≠ D.σ ⟨b.1, lt_of_lt_of_le b.2 hr_le⟩ →
        B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
          (Fin.castLE (le_trans hr_le (min_le_left m n)) b) = 0)
    (hM₁₁_sq :
      ((diagonal fun k : Fin W.rank ↦ (D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ : 𝕜)) *
        Matrix.of fun a b : Fin W.rank ↦
          B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
            (Fin.castLE (le_trans hr_le (min_le_left m n)) b)) *
      ((diagonal fun k : Fin W.rank ↦ (D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ : 𝕜)) *
        Matrix.of fun a b : Fin W.rank ↦
          B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
            (Fin.castLE (le_trans hr_le (min_le_left m n)) b)) = 1) :
    let σr : Fin W.rank → ℝ := fun a ↦ D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩
    let B₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := Matrix.of fun a b ↦
      B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
        (Fin.castLE (le_trans hr_le (min_le_left m n)) b)
    let M₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := (diagonal fun k ↦ (σr k : 𝕜)) * B₁₁
    let M : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i₁ i₂ ↦
      if hi₁ : i₁.1 < W.rank then
        if hi₂ : i₂.1 < W.rank then M₁₁ ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ else 0
      else 0
    IsRiccatiBlockDiag D W M := by
  intro σr B₁₁ M₁₁ M
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hi
    rcases hi with h1 | h2 <;> simp [M, not_lt.mpr (by assumption)]
  · intro i j hne
    by_cases hi : i.1 < W.rank <;> by_cases hj : j.1 < W.rank
    · have h0 : M₁₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ = 0 := by
        dsimp only [M₁₁]
        rw [Matrix.diagonal_mul]
        exact mul_eq_zero_of_right _ (hB₁₁_block ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne)
      have hi' : (Fin.castLE (min_le_left m n) i).1 < W.rank := hi
      have hj' : (Fin.castLE (min_le_left m n) j).1 < W.rank := hj
      dsimp only [M]
      rw [Matrix.of_apply, dite_eq_left hi', dite_eq_left hj']
      simpa only [Fin.ext_iff, Fin.val_castLE] using h0
    · have hj' : ¬ (Fin.castLE (min_le_left m n) j).1 < W.rank := hj
      dsimp only [M]; rw [Matrix.of_apply]
      by_cases h1 : (Fin.castLE (min_le_left m n) i).1 < W.rank
      · rw [dite_eq_left h1, dite_eq_right hj']
      · rw [dite_eq_right h1]
    · have hi' : ¬ (Fin.castLE (min_le_left m n) i).1 < W.rank := hi
      dsimp only [M]; rw [Matrix.of_apply, dite_eq_right hi']
    · have hi' : ¬ (Fin.castLE (min_le_left m n) i).1 < W.rank := hi
      dsimp only [M]; rw [Matrix.of_apply, dite_eq_right hi']
  · ext i₁ i₂
    rw [Matrix.mul_apply, diagonal_apply]
    by_cases hi₁ : i₁.1 < W.rank <;> by_cases hi₂ : i₂.1 < W.rank
    · have hsum : (∑ k : Fin m, M i₁ k * M k i₂) =
          ∑ k : Fin W.rank, M₁₁ ⟨i₁.1, hi₁⟩ k * M₁₁ k ⟨i₂.1, hi₂⟩ := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin m ↦ k.1 < W.rank)
          (Finset.subset_univ _)]
        · refine Finset.sum_bij'
            (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin W.rank))
            (fun k _ ↦ Fin.castLE (le_trans hr_le (min_le_left m n)) k)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
            (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl)
            (fun k hk ↦ by simp [M, hi₁, hi₂, (Finset.mem_filter.mp hk).2])
        · intro k _ hk; simp [M, show ¬ k.1 < W.rank by simpa using hk]
      rw [hsum, ← Matrix.mul_apply, hM₁₁_sq, Matrix.one_apply]
      by_cases heq : i₁ = i₂
      · subst heq; simp [hi₁]
      · have hne' : (⟨i₁.1, hi₁⟩ : Fin W.rank) ≠ ⟨i₂.1, hi₂⟩ :=
          fun h ↦ heq (Fin.ext (congrArg (Fin.val : Fin W.rank → ℕ) h))
        rw [ite_eq_right heq, ite_eq_right hne']
    · rw [ite_eq_right (fun h : i₁ = i₂ ↦ hi₂ (h ▸ hi₁))]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [M, hi₂]
    · rw [ite_eq_right (fun h : i₁ = i₂ ↦ hi₁ (h ▸ hi₂))]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [M, hi₁]
    · by_cases heq : i₁ = i₂
      · subst heq; simp [M, hi₁]
      · rw [ite_eq_right heq]; exact Finset.sum_eq_zero fun k _ ↦ by simp [M, hi₁]

private lemma riccati_decomp_of_riccati_coords
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W)
    {X : Matrix (Fin n) (Fin m) 𝕜} (hr_le : W.rank ≤ min m n)
    (hB₁₂ : ∀ (a : Fin W.rank) (i : Fin m), W.rank ≤ i.1 →
      (D.Vᴴ * X * D.U) (Fin.castLE (le_trans hr_le (min_le_right m n)) a) i = 0)
    (hB₂₁ : ∀ (j : Fin n) (b : Fin W.rank), W.rank ≤ j.1 →
      (D.Vᴴ * X * D.U) j (Fin.castLE (le_trans hr_le (min_le_left m n)) b) = 0) :
    let B : Matrix (Fin n) (Fin m) 𝕜 := D.Vᴴ * X * D.U
    let σr : Fin W.rank → ℝ := fun a ↦ D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩
    let B₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := Matrix.of fun a b ↦
      B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
        (Fin.castLE (le_trans hr_le (min_le_left m n)) b)
    let M₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := (diagonal fun k ↦ (σr k : 𝕜)) * B₁₁
    let M : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i₁ i₂ ↦
      if hi₁ : i₁.1 < W.rank then
        if hi₂ : i₂.1 < W.rank then M₁₁ ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ else 0
      else 0
    X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * X * (1 - W * W.pinv) := by
  intro B σr B₁₁ M₁₁ M
  have hσr_pos : ∀ a : Fin W.rank, 0 < σr a := fun a ↦
    (h.sigma_pos_iff_lt_rank ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩).mpr a.2
  have hX_eq : X = D.V * B * D.Uᴴ := by
    calc X = (D.V * D.Vᴴ) * X * (D.U * D.Uᴴ) := by
          rw [h.mul_conjTranspose_right, h.mul_conjTranspose_left, Matrix.one_mul, Matrix.mul_one]
      _ = D.V * B * D.Uᴴ := by simp only [B, Matrix.mul_assoc]
  have hZ : (1 - W.pinv * W) * X * (1 - W * W.pinv) =
      D.V * ((1 - D.pinvSigmaMatrix * D.sigmaMatrix) * B *
        (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
    rw [h.one_sub_pinv_mul_eq, h.one_sub_mul_pinv_eq, hX_eq]
    calc D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ * (D.V * B * D.Uᴴ) *
          (D.U * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ)
        = D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * D.V) * B * (D.Uᴴ * D.U) *
            (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by simp only [Matrix.mul_assoc]
      _ = D.V * ((1 - D.pinvSigmaMatrix * D.sigmaMatrix) * B *
            (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
            rw [h.conjTranspose_mul_right, h.conjTranspose_mul_left]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hZ]
  nth_rw 1 [hX_eq]
  rw [Matrix.mul_assoc D.V D.pinvSigmaMatrix M, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext j i
  rw [Matrix.add_apply, h.pinvSigmaMatrix_mul_sigmaMatrix_eq,
    h.sigmaMatrix_mul_pinvSigmaMatrix_eq]
  let D₁ : Matrix (Fin n) (Fin n) 𝕜 := 1 - diagonal fun j' ↦ if j'.1 < W.rank then 1 else 0
  let D₂ : Matrix (Fin m) (Fin m) 𝕜 := 1 - diagonal fun i' ↦ if i'.1 < W.rank then 1 else 0
  have hproj : (D₁ * B * D₂) j i = if ¬ j.1 < W.rank ∧ ¬ i.1 < W.rank then B j i else 0 := by
    dsimp only [D₁, D₂]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hj : j.1 < W.rank <;> by_cases hi : i.1 < W.rank <;> simp [hj, hi]
  change B j i = (D.pinvSigmaMatrix * M) j i + (D₁ * B * D₂) j i
  rw [hproj]
  by_cases hj : j.1 < W.rank <;> by_cases hi : i.1 < W.rank
  · rw [ite_eq_right (fun hc ↦ hc.1 hj), add_zero, Matrix.mul_apply]
    have hj_m : j.1 < m := lt_of_lt_of_le hj (le_trans hr_le (min_le_left m n))
    rw [Finset.sum_eq_single ⟨j.1, hj_m⟩]
    · rw [UnitarySVD.pinvSigmaMatrix_apply, dite_eq_left (rfl : j.1 = j.1)]
      have hσeq : D.σ ⟨j.1, Nat.lt_min.2 ⟨hj_m, j.2⟩⟩ = σr ⟨j.1, hj⟩ := rfl
      have hMji : M ⟨j.1, hj_m⟩ i = M₁₁ ⟨j.1, hj⟩ ⟨i.1, hi⟩ := by simp [M, hj, hi]
      have hM11_ji : M₁₁ ⟨j.1, hj⟩ ⟨i.1, hi⟩ = (σr ⟨j.1, hj⟩ : 𝕜) * B j i := by
        dsimp only [M₁₁]; rw [Matrix.diagonal_mul]; rfl
      rw [hσeq, hMji, hM11_ji, ← mul_assoc, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ (hσr_pos ⟨j.1, hj⟩).ne', RCLike.ofReal_one, one_mul]
    · intro k _ hk
      simp [UnitarySVD.pinvSigmaMatrix_apply, show j.1 ≠ k.1 from fun hjk ↦ hk (Fin.ext hjk.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right (fun hc ↦ hc.1 hj), add_zero]
    nth_rw 1 [show j = Fin.castLE (le_trans hr_le (min_le_right m n)) ⟨j.1, hj⟩ from Fin.ext rfl]
    dsimp only [B]
    rw [hB₁₂ ⟨j.1, hj⟩ i (not_lt.mp hi), Matrix.mul_apply]
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [M, not_lt.mp hi]).symm
  · rw [ite_eq_right (fun hc ↦ hc.2 hi), add_zero]
    nth_rw 1 [show i = Fin.castLE (le_trans hr_le (min_le_left m n)) ⟨i.1, hi⟩ from Fin.ext rfl]
    dsimp only [B]
    rw [hB₂₁ j ⟨i.1, hi⟩ (not_lt.mp hj), Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hk : k.1 < W.rank
    · simp [UnitarySVD.pinvSigmaMatrix_apply, show j.1 ≠ k.1 from fun hjk ↦ hj (hjk ▸ hk)]
    · simp [M, hk]
  · rw [ite_eq_left ⟨hj, hi⟩]
    have h0 : (D.pinvSigmaMatrix * M) j i = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [M, not_lt.mp hi]
    rw [h0, zero_add]

private lemma riccati_of_svd_blockDiag
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (h : D.IsUnitarySVD W)
    {M : Matrix (Fin m) (Fin m) 𝕜} {Y : Matrix (Fin n) (Fin m) 𝕜}
    (hM : IsRiccatiBlockDiag D W M) :
    (D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) *
      W * Wᴴ * W *
      (D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) = Wᴴ := by
  let X₀ : Matrix (Fin n) (Fin m) 𝕜 := D.V * D.pinvSigmaMatrix * M * D.Uᴴ
  have hleft : W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) = 0 := by
    calc W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv))
        = (W * (1 - W.pinv * W)) * Y * (1 - W * W.pinv) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [mul_one_sub_pinv_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hright : ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W = 0 := by
    calc ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W
        = (1 - W.pinv * W) * Y * ((1 - W * W.pinv) * W) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [one_sub_mul_pinv_mul, Matrix.mul_zero]
  have hX_mid : (X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W * Wᴴ * W *
      (X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) = X₀ * (W * Wᴴ * W) * X₀ := by
    have h1 : (X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W = X₀ * W := by
      rw [Matrix.add_mul, hright, add_zero]
    have h2 : W * (X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) = W * X₀ := by
      rw [Matrix.mul_add, hleft, add_zero]
    calc (X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W * Wᴴ * W *
          (X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv))
        = ((X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W) * Wᴴ *
            (W * (X₀ + (1 - W.pinv * W) * Y * (1 - W * W.pinv))) := by
            simp only [Matrix.mul_assoc]
      _ = (X₀ * W) * Wᴴ * (W * X₀) := by rw [h1, h2]
      _ = X₀ * (W * Wᴴ * W) * X₀ := by simp only [Matrix.mul_assoc]
  rw [hX_mid, mul_conjTranspose_mul_self_eq h]
  calc X₀ * (D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) * D.Vᴴ) * X₀
      = D.V * D.pinvSigmaMatrix * M * (D.Uᴴ * D.U) *
          (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix) * (D.Vᴴ * D.V) *
          D.pinvSigmaMatrix * M * D.Uᴴ := by simp only [X₀, Matrix.mul_assoc]
    _ = D.V * (D.pinvSigmaMatrix * M *
          (D.sigmaMatrix * D.sigmaMatrixᴴ * D.sigmaMatrix * D.pinvSigmaMatrix) * M) * D.Uᴴ := by
          rw [h.conjTranspose_mul_left, h.conjTranspose_mul_right, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * (D.pinvSigmaMatrix * (M * (D.sigmaMatrix * D.sigmaMatrixᴴ)) * M) * D.Uᴴ := by
          rw [sigma_mul_pinvSigma_mul_sigma_mul_conj h]; simp only [Matrix.mul_assoc]
    _ = D.V * ((D.pinvSigmaMatrix * (D.sigmaMatrix * D.sigmaMatrixᴴ)) * (M * M)) * D.Uᴴ := by
          rw [isRiccatiBlockDiag_commute_sigma hM]; simp only [Matrix.mul_assoc]
    _ = D.V * (D.sigmaMatrixᴴ * (M * M)) * D.Uᴴ := by
          rw [pinvSigmaMatrix_mul_sigma_mul_conjTranspose D]
    _ = D.V * D.sigmaMatrixᴴ * D.Uᴴ := by
          have hS_M2 : D.sigmaMatrixᴴ * (M * M) = D.sigmaMatrixᴴ := by
            rw [hM.2.2]
            ext j i
            rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, UnitarySVD.sigmaMatrix_apply]
            by_cases hji : j.1 = i.1
            · rw [dite_eq_left hji.symm]
              by_cases hr : i.1 < W.rank
              · simp [hr]
              · have hmin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hji ▸ j.2⟩
                have hσ0 : D.σ ⟨i.1, hmin⟩ = 0 := (h.sigma_eq_zero_iff _).mpr (not_lt.mp hr)
                have hσeq : D.σ ⟨i.1, Nat.lt_min.2 ⟨i.2, hji.symm ▸ j.2⟩⟩ = D.σ ⟨i.1, hmin⟩ := rfl
                rw [hσeq, hσ0]; simp
            · rw [dite_eq_right (fun he ↦ hji he.symm), star_zero, zero_mul]
          rw [hS_M2, Matrix.mul_assoc]
    _ = Wᴴ := by
          rw [h.eq_eval, UnitarySVD.eval_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Main SVD characterization of the algebraic Riccati equation** (`\label{thm:main}`,
`\label{eq:soln}`): for any unitary SVD `D` of `W`, `X` solves `X * W * Wᴴ * W * X = Wᴴ` iff
`X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` with
`IsRiccatiBlockDiag D W M`. -/
theorem riccati_iff_exists_svd_blockDiag {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}
    (h : D.IsUnitarySVD W) (X : Matrix (Fin n) (Fin m) 𝕜) :
    X * W * Wᴴ * W * X = Wᴴ ↔
      ∃ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜),
        IsRiccatiBlockDiag D W M ∧
          X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
  constructor
  · intro hric
    have hr_le : W.rank ≤ min m n :=
      le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
    have hB_entry := riccati_entry_of_riccati_coords h hric hr_le
    obtain ⟨hB₁₁_block, hM₁₁_sq, hBSr_unit, hSrB_unit⟩ := topLeft_riccati_core h hr_le hB_entry
    obtain ⟨hB₁₂, hB₂₁⟩ := offDiag_zero_of_riccati_coords D hr_le hB_entry hBSr_unit hSrB_unit
    exact ⟨_, X, isRiccatiBlockDiag_of_topLeft D W hr_le hB₁₁_block hM₁₁_sq,
      riccati_decomp_of_riccati_coords h hr_le hB₁₂ hB₂₁⟩
  · rintro ⟨M, Y, hM, rfl⟩
    exact riccati_of_svd_blockDiag h hM

end SVDRiccati

end Papers.arxiv_2409_09035
