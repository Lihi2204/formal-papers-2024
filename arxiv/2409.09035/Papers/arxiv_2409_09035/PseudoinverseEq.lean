module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.MainResult

/-!
# Sharp Characterization of `X * W * X = W.pinv` vs the Riccati Equation

Formalizes the sharp characterization repairing the concluding remark in Section 6
(`order_law.tex:53-73`) of Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*
(`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **SVD involution characterization**: `mul_self_mul_eq_pinv_iff_svd_involution` showing that
   `X * W * X = W.pinv` holds iff `X` has top-left SVD block `M` squaring to
   `diag(i < W.rank)`, without the block-commutation condition between distinct singular values.
2. **Sharp singular-value equality criterion**:
   `forall_riccati_iff_mul_self_mul_eq_pinv_iff_singularValues_eq` proving that
   `∀ X, X * W * Wᴴ * W * X = Wᴴ ↔ X * W * X = W.pinv` holds iff all strictly positive singular
   values of `W` coincide.
3. **Concrete `2 × 3` witness**: `reverseOrderLaw_two_three_witness`.

## Source correspondence

- `order_law.tex`:
  - Concluding remark (`order_law.tex:53-73`, repaired):
    `mul_self_mul_eq_pinv_iff_svd_involution`,
    `forall_riccati_iff_mul_self_mul_eq_pinv_iff_singularValues_eq`,
    `reverseOrderLaw_two_three_witness`.

## Formalization notes

- Statement discrepancy in `order_law.tex:53-73` (`arXiv:2409.09035v1`): the concluding remark
  asserts the general equivalence `X * W * X = W.pinv ↔ X * W * Wᴴ * W * X = Wᴴ`. While the
  backward implication holds unconditionally (`mul_self_mul_eq_pinv_of_riccati`), the forward
  implication fails whenever `W` possesses at least two distinct strictly positive singular values:
  `X * W * X = W.pinv` constrains the SVD core matrix `M` to square to `diag(i < W.rank)` without
  forcing `M` to commute with the singular-value diagonal
  (`mul_self_mul_eq_pinv_iff_svd_involution`). Thus the universal equivalence over all `X` holds
  iff all strictly positive singular values of `W` coincide
  (`forall_riccati_iff_mul_self_mul_eq_pinv_iff_singularValues_eq`), witnessed on `Fin 2 × Fin 3`
  in `reverseOrderLaw_two_three_witness`.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Sharp Characterization of `X * W * X = W.pinv` vs the Riccati Equation -/

section RemarkRepair

private lemma svd_sigma_mul_pinvSigma_mul_of_le {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {M : Matrix (Fin m) (Fin m) 𝕜} (hM : ∀ i j : Fin m, W.rank ≤ i.1 → M i j = 0) :
    D.sigmaMatrix * D.pinvSigmaMatrix * M = M := by
  rw [hD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hi : i.1 < W.rank
  · simp [hi]
  · simp [hi, hM i j (not_lt.mp hi)]

private lemma svd_mul_proj_rem_zero {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) = 0 := by
  calc W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv))
      = (W * (1 - W.pinv * W)) * Y * (1 - W * W.pinv) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [mul_one_sub_pinv_mul, Matrix.zero_mul, Matrix.zero_mul]

private lemma svd_proj_rem_mul_zero {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜) :
    ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W = 0 := by
  calc ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) * W
      = (1 - W.pinv * W) * Y * ((1 - W * W.pinv) * W) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [one_sub_mul_pinv_mul, Matrix.mul_zero]

private lemma svd_pinvSigma_mul_diag_rank_eq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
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

private lemma svd_core_unique {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {M₁ M₂ : Matrix (Fin m) (Fin m) 𝕜} {Y₁ Y₂ : Matrix (Fin n) (Fin m) 𝕜}
    (hM₁ : ∀ i j : Fin m, W.rank ≤ i.1 → M₁ i j = 0)
    (hM₂ : ∀ i j : Fin m, W.rank ≤ i.1 → M₂ i j = 0)
    (heq : D.V * D.pinvSigmaMatrix * M₁ * D.Uᴴ + (1 - W.pinv * W) * Y₁ * (1 - W * W.pinv) =
      D.V * D.pinvSigmaMatrix * M₂ * D.Uᴴ + (1 - W.pinv * W) * Y₂ * (1 - W * W.pinv)) :
    M₁ = M₂ := by
  have hcomp : ∀ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜),
      (∀ i j : Fin m, W.rank ≤ i.1 → M i j = 0) →
      D.sigmaMatrix * D.Vᴴ *
        (D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)) *
        D.U = M := by
    intro M Y hM
    have hrem :
        D.sigmaMatrix * D.Vᴴ * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) * D.U = 0 := by
      have hW : D.sigmaMatrix * D.Vᴴ = D.Uᴴ * W := by
        rw [hD.eq_eval, UnitarySVD.eval_def]
        calc D.sigmaMatrix * D.Vᴴ
            = (D.Uᴴ * D.U) * D.sigmaMatrix * D.Vᴴ := by
                rw [hD.conjTranspose_mul_left, Matrix.one_mul]
          _ = D.Uᴴ * (D.U * D.sigmaMatrix * D.Vᴴ) := by simp only [Matrix.mul_assoc]
      rw [hW]
      calc D.Uᴴ * W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv)) * D.U
          = D.Uᴴ * (W * ((1 - W.pinv * W) * Y * (1 - W * W.pinv))) * D.U := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [svd_mul_proj_rem_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, hrem, add_zero]
    calc D.sigmaMatrix * D.Vᴴ * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) * D.U
        = D.sigmaMatrix * (D.Vᴴ * D.V) * D.pinvSigmaMatrix * M * (D.Uᴴ * D.U) := by
            simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix * D.pinvSigmaMatrix * M := by
            rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left, Matrix.mul_one,
              Matrix.mul_one]
      _ = M := svd_sigma_mul_pinvSigma_mul_of_le hD hM
  calc M₁ = D.sigmaMatrix * D.Vᴴ *
          (D.V * D.pinvSigmaMatrix * M₁ * D.Uᴴ + (1 - W.pinv * W) * Y₁ * (1 - W * W.pinv)) *
          D.U := (hcomp M₁ Y₁ hM₁).symm
    _ = D.sigmaMatrix * D.Vᴴ *
          (D.V * D.pinvSigmaMatrix * M₂ * D.Uᴴ + (1 - W.pinv * W) * Y₂ * (1 - W * W.pinv)) *
          D.U := by rw [heq]
    _ = M₂ := hcomp M₂ Y₂ hM₂

private lemma svd_pinv_entry_of_mul_self_mul_eq_pinv {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {X : Matrix (Fin n) (Fin m) 𝕜} (hXWX : X * W * X = W.pinv) (hr_le : W.rank ≤ min m n)
    (j : Fin n) (i : Fin m) :
    let B : Matrix (Fin n) (Fin m) 𝕜 := D.Vᴴ * X * D.U
    let σr : Fin W.rank → ℝ := fun a ↦ D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩
    (∑ k : Fin W.rank,
      B j (Fin.castLE (le_trans hr_le (min_le_left m n)) k) * (σr k : 𝕜) *
        B (Fin.castLE (le_trans hr_le (min_le_right m n)) k) i) = D.pinvSigmaMatrix j i := by
  intro B σr
  have hX_eq : X = D.V * B * D.Uᴴ := by
    calc X = (D.V * D.Vᴴ) * X * (D.U * D.Uᴴ) := by
          rw [hD.mul_conjTranspose_right, hD.mul_conjTranspose_left, Matrix.one_mul, Matrix.mul_one]
      _ = D.V * B * D.Uᴴ := by simp only [B, Matrix.mul_assoc]
  have hB_eq : B * D.sigmaMatrix * B = D.pinvSigmaMatrix := by
    have hconj : D.Vᴴ * (X * W * X) * D.U = D.Vᴴ * W.pinv * D.U :=
      congrArg (fun Z ↦ D.Vᴴ * Z * D.U) hXWX
    have hlhs : D.Vᴴ * (X * W * X) * D.U = B * D.sigmaMatrix * B := by
      rw [hX_eq, hD.eq_eval, UnitarySVD.eval_def]
      calc D.Vᴴ * ((D.V * B * D.Uᴴ) * (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * B * D.Uᴴ)) * D.U
          = (D.Vᴴ * D.V) * B * (D.Uᴴ * D.U) * D.sigmaMatrix * (D.Vᴴ * D.V) * B *
              (D.Uᴴ * D.U) := by simp only [Matrix.mul_assoc]
        _ = B * D.sigmaMatrix * B := by
              rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left]
              simp only [Matrix.one_mul, Matrix.mul_one]
    have hrhs : D.Vᴴ * W.pinv * D.U = D.pinvSigmaMatrix := by
      rw [hD.pinv_eq]
      calc D.Vᴴ * (D.V * D.pinvSigmaMatrix * D.Uᴴ) * D.U
          = (D.Vᴴ * D.V) * D.pinvSigmaMatrix * (D.Uᴴ * D.U) := by simp only [Matrix.mul_assoc]
        _ = D.pinvSigmaMatrix := by
              rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left, Matrix.one_mul,
                Matrix.mul_one]
    rwa [hlhs, hrhs] at hconj
  have hS : ∀ (a : Fin m) (b : Fin n),
      D.sigmaMatrix a b =
        if hlt : a.1 < W.rank ∧ a.1 = b.1 then
          (D.σ ⟨a.1, lt_of_lt_of_le hlt.1 hr_le⟩ : 𝕜)
        else 0 := by
    intro a b; rw [UnitarySVD.sigmaMatrix_apply]
    by_cases hab : a.1 = b.1
    · rw [dite_eq_left hab]
      by_cases har : a.1 < W.rank
      · rw [dite_eq_left ⟨har, hab⟩]
      · have hnot : ¬ (a.1 < W.rank ∧ a.1 = b.1) := fun h ↦ har h.1
        have hσ0 : D.σ ⟨a.1, Nat.lt_min.2 ⟨a.2, hab ▸ b.2⟩⟩ = 0 :=
          (hD.sigma_eq_zero_iff _).mpr (not_lt.mp har)
        rw [dite_eq_right hnot, hσ0, RCLike.ofReal_zero]
    · rw [dite_eq_right hab, dite_eq_right (fun h ↦ hab h.2)]
  have heq := congrFun (congrFun hB_eq j) i
  rw [Matrix.mul_apply] at heq
  have hterm :
      (∑ c : Fin n, (B * D.sigmaMatrix) j c * B c i) =
        ∑ c : Fin n, if hc : c.1 < W.rank then
          B j ⟨c.1, lt_of_lt_of_le hc (le_trans hr_le (min_le_left m n))⟩ *
            (σr ⟨c.1, hc⟩ : 𝕜) * B c i
        else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Matrix.mul_apply]
    by_cases hc : c.1 < W.rank
    · have hcm : c.1 < m := lt_of_lt_of_le hc (le_trans hr_le (min_le_left m n))
      rw [dite_eq_left hc, Finset.sum_eq_single ⟨c.1, hcm⟩]
      · rw [hS, dite_eq_left ⟨hc, rfl⟩]
      · intro a _ ha; rw [hS, dite_eq_right (fun h ↦ ha (Fin.ext h.2)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right hc]
      have hsum0 : ∑ a : Fin m, B j a * D.sigmaMatrix a c = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          have hnot : ¬ (a.1 < W.rank ∧ a.1 = c.1) := fun h ↦ hc (h.2 ▸ h.1)
          rw [hS, dite_eq_right hnot, mul_zero]
      rw [hsum0, zero_mul]
  rw [hterm] at heq
  rw [← heq, ← Finset.sum_subset (s₁ := Finset.univ.filter fun c : Fin n ↦ c.1 < W.rank)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij'
      (fun k _ ↦ Fin.castLE (le_trans hr_le (min_le_right m n)) k)
      (fun c hc ↦ ⟨c.1, (Finset.mem_filter.mp hc).2⟩)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun k _ ↦ ?_
    rw [dite_eq_left
      (show (Fin.castLE (le_trans hr_le (min_le_right m n)) k).1 < W.rank from k.2)]
    rfl
  · intro c _ hc; rw [dite_eq_right (show ¬ c.1 < W.rank by simpa using hc)]

private lemma svd_involution_topLeft_and_offDiag {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {B : Matrix (Fin n) (Fin m) 𝕜} (hr_le : W.rank ≤ min m n)
    (hB_entry : ∀ (j : Fin n) (i : Fin m),
      (∑ k : Fin W.rank,
        B j (Fin.castLE (le_trans hr_le (min_le_left m n)) k) *
          (D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ : 𝕜) *
          B (Fin.castLE (le_trans hr_le (min_le_right m n)) k) i) = D.pinvSigmaMatrix j i) :
    let σr : Fin W.rank → ℝ := fun a ↦ D.σ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩
    let B₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := Matrix.of fun a b ↦
      B (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
        (Fin.castLE (le_trans hr_le (min_le_left m n)) b)
    let M₁₁ : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := (diagonal fun k ↦ (σr k : 𝕜)) * B₁₁
    M₁₁ * M₁₁ = 1 ∧
      (∀ (a : Fin W.rank) (i : Fin m), W.rank ≤ i.1 →
        B (Fin.castLE (le_trans hr_le (min_le_right m n)) a) i = 0) ∧
      (∀ (j : Fin n) (b : Fin W.rank), W.rank ≤ j.1 →
        B j (Fin.castLE (le_trans hr_le (min_le_left m n)) b) = 0) := by
  intro σr B₁₁ M₁₁
  have hσr_pos : ∀ a : Fin W.rank, 0 < σr a := fun a ↦
    (hD.sigma_pos_iff_lt_rank ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩).mpr a.2
  let Sr : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := diagonal fun k ↦ (σr k : 𝕜)
  let SrInv : Matrix (Fin W.rank) (Fin W.rank) 𝕜 := diagonal fun k ↦ (((σr k)⁻¹ : ℝ) : 𝕜)
  have hSr_mul : Sr * SrInv = 1 := by
    ext a b; rw [Matrix.diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ite_eq_left rfl, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (hσr_pos a).ne', RCLike.ofReal_one]
    · simp [hab]
  have hSrInv_mul : SrInv * Sr = 1 := by
    ext a b; rw [Matrix.diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ite_eq_left rfl, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ (hσr_pos a).ne', RCLike.ofReal_one]
    · simp [hab]
  have hSr_unit : IsUnit Sr := ⟨⟨Sr, SrInv, hSr_mul, hSrInv_mul⟩, rfl⟩
  have hSrInv_unit : IsUnit SrInv := ⟨⟨SrInv, Sr, hSrInv_mul, hSr_mul⟩, rfl⟩
  have hB₁₁_eq : B₁₁ * Sr * B₁₁ = SrInv := by
    ext a b
    have h1 := hB_entry (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
      (Fin.castLE (le_trans hr_le (min_le_left m n)) b)
    rw [Matrix.mul_apply]
    have hsum : (∑ x : Fin W.rank, (B₁₁ * Sr) a x * B₁₁ x b) =
        D.pinvSigmaMatrix (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
          (Fin.castLE (le_trans hr_le (min_le_left m n)) b) := by
      rw [← h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_diagonal]; rfl
    dsimp only [SrInv]
    rw [hsum, UnitarySVD.pinvSigmaMatrix_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, dite_eq_left
        (show (Fin.castLE (le_trans hr_le (min_le_right m n)) a).1 =
          (Fin.castLE (le_trans hr_le (min_le_left m n)) a).1 from rfl)]
      exact congrArg (fun x ↦ (((D.σ x)⁻¹ : ℝ) : 𝕜)) (Fin.ext rfl)
    · have hval : (Fin.castLE (le_trans hr_le (min_le_right m n)) a).1 ≠
          (Fin.castLE (le_trans hr_le (min_le_left m n)) b).1 := fun he ↦ hab (Fin.ext he)
      rw [dite_eq_right hval, ite_eq_right hab]
  have hM₁₁_def : M₁₁ = Sr * B₁₁ := rfl
  have hM₁₁_sq : M₁₁ * M₁₁ = 1 := hSrInv_unit.mul_left_cancel (by
    calc SrInv * (M₁₁ * M₁₁) = (SrInv * Sr) * B₁₁ * Sr * B₁₁ := by
          simp only [hM₁₁_def, Matrix.mul_assoc]
      _ = SrInv * 1 := by rw [hSrInv_mul, Matrix.one_mul, hB₁₁_eq, Matrix.mul_one])
  have hB₁₁_unit : IsUnit B₁₁ := by
    have hB_fac : B₁₁ = SrInv * M₁₁ := by
      calc B₁₁ = (SrInv * Sr) * B₁₁ := by rw [hSrInv_mul, Matrix.one_mul]
        _ = SrInv * M₁₁ := by simp only [hM₁₁_def, Matrix.mul_assoc]
    rw [hB_fac]; exact hSrInv_unit.mul ⟨⟨M₁₁, M₁₁, hM₁₁_sq, hM₁₁_sq⟩, rfl⟩
  refine ⟨hM₁₁_sq, ?_, ?_⟩
  · intro a i hi
    let v : Fin W.rank → 𝕜 := fun k ↦ B (Fin.castLE (le_trans hr_le (min_le_right m n)) k) i
    have hv : (B₁₁ * Sr) *ᵥ v = 0 := by
      ext a'
      have h1 := hB_entry (Fin.castLE (le_trans hr_le (min_le_right m n)) a') i
      have hne : (Fin.castLE (le_trans hr_le (min_le_right m n)) a').1 ≠ i.1 :=
        fun he ↦ absurd (he ▸ a'.2) (not_lt.mpr hi)
      rw [UnitarySVD.pinvSigmaMatrix_apply, dite_eq_right hne] at h1
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      simpa only [Matrix.mul_diagonal, B₁₁, Sr, v, Matrix.of_apply] using h1
    exact congrFun ((mulVec_injective_of_isUnit (hB₁₁_unit.mul hSr_unit))
      (hv.trans (mulVec_zero _).symm)) a
  · intro j b hj
    let w : Fin W.rank → 𝕜 := fun k ↦ B j (Fin.castLE (le_trans hr_le (min_le_left m n)) k)
    have hw : w ᵥ* (Sr * B₁₁) = 0 := by
      ext b'
      have h1 := hB_entry j (Fin.castLE (le_trans hr_le (min_le_left m n)) b')
      have hne : j.1 ≠ (Fin.castLE (le_trans hr_le (min_le_left m n)) b').1 :=
        fun he ↦ absurd (he.symm ▸ b'.2) (not_lt.mpr hj)
      rw [UnitarySVD.pinvSigmaMatrix_apply, dite_eq_right hne] at h1
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.diagonal_mul, mul_assoc]; rfl
    have hw0 : w = 0 := (Matrix.vecMul_injective_iff_isUnit.mpr (hSr_unit.mul hB₁₁_unit))
      (show w ᵥ* (Sr * B₁₁) = 0 ᵥ* (Sr * B₁₁) by rw [hw, zero_vecMul])
    exact congrFun hw0 b

private lemma svd_involution_reconstruct {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {X : Matrix (Fin n) (Fin m) 𝕜} (hr_le : W.rank ≤ min m n)
    (hM₁₁_sq :
      ((diagonal fun k : Fin W.rank ↦ (D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ : 𝕜)) *
        Matrix.of fun a b : Fin W.rank ↦
          (D.Vᴴ * X * D.U) (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
            (Fin.castLE (le_trans hr_le (min_le_left m n)) b)) *
      ((diagonal fun k : Fin W.rank ↦ (D.σ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩ : 𝕜)) *
        Matrix.of fun a b : Fin W.rank ↦
          (D.Vᴴ * X * D.U) (Fin.castLE (le_trans hr_le (min_le_right m n)) a)
            (Fin.castLE (le_trans hr_le (min_le_left m n)) b)) = 1)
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
    (∀ i j : Fin m, (W.rank ≤ i.1 ∨ W.rank ≤ j.1) → M i j = 0) ∧
      M * M = diagonal (fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) ∧
      X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * X * (1 - W * W.pinv) := by
  intro B σr B₁₁ M₁₁ M
  have hσr_pos : ∀ a : Fin W.rank, 0 < σr a := fun a ↦
    (hD.sigma_pos_iff_lt_rank ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩).mpr a.2
  have hX_eq : X = D.V * B * D.Uᴴ := by
    calc X = (D.V * D.Vᴴ) * X * (D.U * D.Uᴴ) := by
          rw [hD.mul_conjTranspose_right, hD.mul_conjTranspose_left, Matrix.one_mul, Matrix.mul_one]
      _ = D.V * B * D.Uᴴ := by simp only [B, Matrix.mul_assoc]
  have hM_zero : ∀ i j : Fin m, (W.rank ≤ i.1 ∨ W.rank ≤ j.1) → M i j = 0 := by
    intro i₁ i₂ hi; rcases hi with h1 | h2 <;> simp [M, not_lt.mpr (by assumption)]
  have hM_sq : M * M = diagonal (fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) := by
    ext i₁ i₂; rw [Matrix.mul_apply, diagonal_apply]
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
      · rw [ite_eq_right heq, ite_eq_right
          (fun h : (⟨i₁.1, hi₁⟩ : Fin W.rank) = ⟨i₂.1, hi₂⟩ ↦
            heq (Fin.ext (congrArg (Fin.val : Fin W.rank → ℕ) h)))]
    · rw [ite_eq_right (fun h : i₁ = i₂ ↦ hi₂ (h ▸ hi₁))]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [M, hi₂]
    · rw [ite_eq_right (fun h : i₁ = i₂ ↦ hi₁ (h ▸ hi₂))]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [M, hi₁]
    · by_cases heq : i₁ = i₂
      · subst heq; simp [M, hi₁]
      · rw [ite_eq_right heq]; exact Finset.sum_eq_zero fun k _ ↦ by simp [M, hi₁]
  refine ⟨hM_zero, hM_sq, ?_⟩
  have hZ : (1 - W.pinv * W) * X * (1 - W * W.pinv) =
      D.V * ((1 - D.pinvSigmaMatrix * D.sigmaMatrix) * B *
        (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
    rw [hD.one_sub_pinv_mul_eq, hD.one_sub_mul_pinv_eq, hX_eq]
    calc D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ * (D.V * B * D.Uᴴ) *
          (D.U * (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ)
        = D.V * (1 - D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * D.V) * B * (D.Uᴴ * D.U) *
            (1 - D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by simp only [Matrix.mul_assoc]
      _ = D.V * ((1 - D.pinvSigmaMatrix * D.sigmaMatrix) * B *
            (1 - D.sigmaMatrix * D.pinvSigmaMatrix)) * D.Uᴴ := by
            rw [hD.conjTranspose_mul_right, hD.conjTranspose_mul_left]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hZ]; nth_rw 1 [hX_eq]
  rw [Matrix.mul_assoc D.V D.pinvSigmaMatrix M, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext j i
  rw [Matrix.add_apply, hD.pinvSigmaMatrix_mul_sigmaMatrix_eq,
    hD.sigmaMatrix_mul_pinvSigmaMatrix_eq]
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
      simp [UnitarySVD.pinvSigmaMatrix_apply, show j.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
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
    · simp [UnitarySVD.pinvSigmaMatrix_apply, show j.1 ≠ k.1 from fun h ↦ hj (h ▸ hk)]
    · simp [M, hk]
  · rw [ite_eq_left ⟨hj, hi⟩]
    have h0 : (D.pinvSigmaMatrix * M) j i = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [M, not_lt.mp hi]
    rw [h0, zero_add]

private lemma svd_involution_of_mul_self_mul_eq_pinv {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    {X : Matrix (Fin n) (Fin m) 𝕜} (hXWX : X * W * X = W.pinv) :
    ∃ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜),
      (∀ i j : Fin m, (W.rank ≤ i.1 ∨ W.rank ≤ j.1) → M i j = 0) ∧
        M * M = diagonal (fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) ∧
        X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
  have hr_le : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  have hB_entry := svd_pinv_entry_of_mul_self_mul_eq_pinv hD hXWX hr_le
  obtain ⟨hM₁₁_sq, hB₁₂, hB₂₁⟩ := svd_involution_topLeft_and_offDiag hD hr_le hB_entry
  obtain ⟨hM_zero, hM_sq, hX⟩ := svd_involution_reconstruct hD hr_le hM₁₁_sq hB₁₂ hB₂₁
  exact ⟨_, X, hM_zero, hM_sq, hX⟩

/-- **SVD involution characterization of `X * W * X = W.pinv`**: in any unitary SVD `D` of `W`,
`X * W * X = W.pinv` holds if and only if
`X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` where `M`
vanishes outside the top-left `W.rank × W.rank` block and squares to `diag(i < W.rank)`, with no
commutation constraint between distinct singular values. -/
theorem mul_self_mul_eq_pinv_iff_svd_involution {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W)
    (X : Matrix (Fin n) (Fin m) 𝕜) :
    X * W * X = W.pinv ↔
      ∃ (M : Matrix (Fin m) (Fin m) 𝕜) (Y : Matrix (Fin n) (Fin m) 𝕜),
        (∀ i j : Fin m, (W.rank ≤ i.1 ∨ W.rank ≤ j.1) → M i j = 0) ∧
          M * M = diagonal (fun i : Fin m ↦ if i.1 < W.rank then (1 : 𝕜) else 0) ∧
          X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv) := by
  refine ⟨svd_involution_of_mul_self_mul_eq_pinv hD, ?_⟩
  · rintro ⟨M, Y, hM_zero, hM_sq, rfl⟩
    let X₀ : Matrix (Fin n) (Fin m) 𝕜 := D.V * D.pinvSigmaMatrix * M * D.Uᴴ
    let Z : Matrix (Fin n) (Fin m) 𝕜 := (1 - W.pinv * W) * Y * (1 - W * W.pinv)
    have hXWX : (X₀ + Z) * W * (X₀ + Z) = X₀ * W * X₀ := by
      calc (X₀ + Z) * W * (X₀ + Z)
          = (X₀ * W + Z * W) * (X₀ + Z) := by rw [Matrix.add_mul]
        _ = (X₀ * W) * X₀ + X₀ * (W * Z) := by
            rw [svd_proj_rem_mul_zero, add_zero, Matrix.mul_add, Matrix.mul_assoc X₀ W Z]
        _ = X₀ * W * X₀ := by rw [svd_mul_proj_rem_zero, Matrix.mul_zero, add_zero]
    rw [hXWX, hD.pinv_eq, hD.eq_eval, UnitarySVD.eval_def]
    have hSM : D.sigmaMatrix * D.pinvSigmaMatrix * M = M :=
      svd_sigma_mul_pinvSigma_mul_of_le hD (fun i j hi ↦ hM_zero i j (Or.inl hi))
    have hPM : D.pinvSigmaMatrix * (M * M) = D.pinvSigmaMatrix := by
      rw [hM_sq]
      exact svd_pinvSigma_mul_diag_rank_eq hD
    calc X₀ * (D.U * D.sigmaMatrix * D.Vᴴ) * X₀
        = D.V * D.pinvSigmaMatrix * M * (D.Uᴴ * D.U) * D.sigmaMatrix * (D.Vᴴ * D.V) *
            D.pinvSigmaMatrix * M * D.Uᴴ := by simp only [X₀, Matrix.mul_assoc]
      _ = D.V * (D.pinvSigmaMatrix * M * (D.sigmaMatrix * D.pinvSigmaMatrix * M)) * D.Uᴴ := by
            rw [hD.conjTranspose_mul_left, hD.conjTranspose_mul_right, Matrix.mul_one,
              Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D.V * (D.pinvSigmaMatrix * (M * M)) * D.Uᴴ := by
            simp only [Matrix.mul_assoc, hSM]
      _ = D.V * D.pinvSigmaMatrix * D.Uᴴ := by simp only [hPM, Matrix.mul_assoc]

/-- **Sharp criterion for `X * W * Wᴴ * W * X = Wᴴ ↔ X * W * X = W.pinv`**: for any unitary SVD
`D` of `W`, the equivalence `X * W * Wᴴ * W * X = Wᴴ ↔ X * W * X = W.pinv` holds universally for
every `X : Matrix (Fin n) (Fin m) 𝕜` if and only if all strictly positive singular values of `W`
are equal. -/
theorem forall_riccati_iff_mul_self_mul_eq_pinv_iff_singularValues_eq {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} (hD : D.IsUnitarySVD W) :
    (∀ X : Matrix (Fin n) (Fin m) 𝕜, X * W * Wᴴ * W * X = Wᴴ ↔ X * W * X = W.pinv) ↔
      (∀ i j : Fin (min m n), i.1 < W.rank → j.1 < W.rank → D.σ i = D.σ j) := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i₀, j₀, hi₀, hj₀, hσne⟩
    let i' : Fin m := Fin.castLE (min_le_left m n) i₀
    let j' : Fin m := Fin.castLE (min_le_left m n) j₀
    let M : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun a b ↦
      if a.1 < W.rank ∧ b = Equiv.swap i' j' a then 1 else 0
    have hswap_lt : ∀ a : Fin m, (Equiv.swap i' j' a).1 < W.rank ↔ a.1 < W.rank := by
      intro a
      by_cases hai : a = i'
      · subst hai; simp [i', j', hi₀, hj₀]
      · by_cases haj : a = j'
        · subst haj; simp [i', j', hi₀, hj₀]
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
    have hM_zero : ∀ a b : Fin m, (W.rank ≤ a.1 ∨ W.rank ≤ b.1) → M a b = 0 := by
      intro a b hab
      dsimp only [M]
      rw [Matrix.of_apply, ite_eq_right]
      rintro ⟨ha, rfl⟩
      rcases hab with h1 | h2
      · exact (not_lt.mpr h1) ha
      · exact (not_lt.mpr h2) ((hswap_lt a).mpr ha)
    have hM_sq : M * M = diagonal (fun a : Fin m ↦ if a.1 < W.rank then (1 : 𝕜) else 0) := by
      ext a c
      rw [Matrix.mul_apply, diagonal_apply]
      by_cases ha : a.1 < W.rank
      · let b₀ : Fin m := Equiv.swap i' j' a
        have hb₀ : b₀.1 < W.rank := (hswap_lt a).mpr ha
        rw [Finset.sum_eq_single b₀]
        · have hb₀_swap : Equiv.swap i' j' b₀ = a := Equiv.swap_apply_self i' j' a
          by_cases hac : a = c
          · subst hac
            simp [M, ha, hb₀, b₀, hb₀_swap]
          · have hca : c ≠ a := fun h ↦ hac h.symm
            simp [M, ha, hb₀, b₀, hb₀_swap, hac, hca]
        · intro b _ hne
          have hnb : b ≠ Equiv.swap i' j' a := hne
          simp [M, ha, hnb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · by_cases hac : a = c
        · subst hac
          rw [ite_eq_left rfl, ite_eq_right ha]
          exact Finset.sum_eq_zero fun b _ ↦ by simp [M, ha]
        · rw [ite_eq_right hac]
          exact Finset.sum_eq_zero fun b _ ↦ by simp [M, ha]
    let X : Matrix (Fin n) (Fin m) 𝕜 := D.V * D.pinvSigmaMatrix * M * D.Uᴴ
    have hXWX : X * W * X = W.pinv :=
      (mul_self_mul_eq_pinv_iff_svd_involution hD X).mpr ⟨M, 0, hM_zero, hM_sq, by simp [X]⟩
    have hric : X * W * Wᴴ * W * X = Wᴴ := (hall X).mpr hXWX
    obtain ⟨M', Y', hM', hX'⟩ := (riccati_iff_exists_svd_blockDiag hD X).mp hric
    have hX_eq_form :
        D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
          (1 - W.pinv * W) * (0 : Matrix (Fin n) (Fin m) 𝕜) * (1 - W * W.pinv) =
        D.V * D.pinvSigmaMatrix * M' * D.Uᴴ + (1 - W.pinv * W) * Y' * (1 - W * W.pinv) := by
      simpa [X] using hX'
    have hMM' : M = M' := svd_core_unique hD
      (fun a b ha ↦ hM_zero a b (Or.inl ha))
      (fun a b ha ↦ hM'.1 a b (Or.inl ha))
      hX_eq_form
    have h1 : M i' j' = 1 := by
      dsimp only [M]; rw [Matrix.of_apply, ite_eq_left]
      exact ⟨hi₀, (Equiv.swap_apply_left i' j').symm⟩
    have h0 : M' i' j' = 0 := hM'.2.1 i₀ j₀ hσne
    exact one_ne_zero (by rw [← h1, hMM', h0] : (1 : 𝕜) = 0)
  · intro hσ_eq X
    refine ⟨mul_self_mul_eq_pinv_of_riccati, fun hXWX ↦ ?_⟩
    obtain ⟨M, Y, hM_zero, hM_sq, hX⟩ :=
      (mul_self_mul_eq_pinv_iff_svd_involution hD X).mp hXWX
    refine (riccati_iff_exists_svd_blockDiag hD X).mpr
      ⟨M, Y, ⟨hM_zero, fun i j hne ↦ hM_zero _ _ ?_, hM_sq⟩, hX⟩
    by_contra hlt; push Not at hlt; exact hne (hσ_eq i j hlt.1 hlt.2)

end RemarkRepair

/-! ### 2. Concrete `Fin 2 × Fin 3` Witness -/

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

/-- Concrete `Fin 2 × Fin 3` witness verifying the sharp singular-value criterion for
`∀ X, X * W * Wᴴ * W * X = Wᴴ ↔ X * W * X = W.pinv` (both equal-singular-value equivalence and
distinct-singular-value failure via an explicit swap matrix). -/
theorem reverseOrderLaw_two_three_witness :
    let W_eq : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 2 else 0
    let W_ne : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let X_swap : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
    (∀ X : Matrix (Fin 3) (Fin 2) ℝ, X * W_eq * W_eqᴴ * W_eq * X = W_eqᴴ ↔
      X * W_eq * X = W_eq.pinv) ∧
    (X_swap * W_ne * X_swap = W_ne.pinv ∧ X_swap * W_ne * W_neᴴ * W_ne * X_swap ≠ W_neᴴ ∧
      ¬ ∀ X : Matrix (Fin 3) (Fin 2) ℝ, X * W_ne * W_neᴴ * W_ne * X = W_neᴴ ↔
        X * W_ne * X = W_ne.pinv) := by
  intro W_eq W_ne X_swap
  have hW_eq_eq : W_eq = diag23 2 2 := rfl
  have hD_eq : (⟨1, ![2, 2], 1⟩ : UnitarySVD ℝ 2 3).IsUnitarySVD W_eq := by
    rw [hW_eq_eq]; exact isUnitarySVD_diag23 (by norm_num) le_rfl
  have hW_eq_all : ∀ X : Matrix (Fin 3) (Fin 2) ℝ,
      X * W_eq * W_eqᴴ * W_eq * X = W_eqᴴ ↔ X * W_eq * X = W_eq.pinv :=
    (forall_riccati_iff_mul_self_mul_eq_pinv_iff_singularValues_eq hD_eq).mpr (fun i j _ _ ↦ by
      fin_cases i <;> fin_cases j <;> rfl)
  have hW_ne_eq : W_ne = diag23 2 1 := rfl
  have hW_ne_pinv : W_ne.pinv = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [hW_ne_eq, pinv_diag23 (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hswap_left : X_swap * W_ne = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then 2 else 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [X_swap, W_ne]
  have hswap_eq : X_swap * W_ne * X_swap = W_ne.pinv := by
    rw [hswap_left, hW_ne_pinv]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [X_swap]
  have hW_ne_gram : W_ne * W_neᴴ * W_ne = diag23 8 1 := by
    rw [hW_ne_eq, diag23_mul_conjTranspose_mul_self]; norm_num
  have hswap_ric_ne : X_swap * W_ne * W_neᴴ * W_ne * X_swap ≠ W_neᴴ := by
    have hassoc : X_swap * W_ne * W_neᴴ * W_ne * X_swap =
        (X_swap * (W_ne * W_neᴴ * W_ne)) * X_swap := by simp only [Matrix.mul_assoc]
    have hstep : X_swap * diag23 8 1 = Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then 8 else 0 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [X_swap, diag23]
    rw [hassoc, hW_ne_gram, hstep]; intro h0
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h0
    rw [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] at h00
    norm_num [X_swap, W_ne] at h00
  exact ⟨hW_eq_all, ⟨hswap_eq, hswap_ric_ne, fun hall ↦ hswap_ric_ne ((hall X_swap).mpr hswap_eq)⟩⟩

end Witness

end Papers.arxiv_2409_09035
