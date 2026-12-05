module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.OrthogonalDecomposition
public import Papers.arxiv_2412_13990.OrthogonalExpInjectivity
public import Papers.arxiv_2412_13990.OrthogonalGeometry

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Basic

/-!
# Connected Component Parity and Riemannian Logarithm on $\mathbb{O}(n)$

This module formalizes the connected component parity criterion
and the Riemannian logarithm $\log_X(Y) = X \log_m(X^T Y)$ on
$\mathbb{O}(n)$, building on the exponential injectivity ball from
`Papers.arxiv_2412_13990.OrthogonalExpInjectivity` (Section 3 of Alimisis and Vandereycken,
`arXiv:2412.13990`).

## Main declarations

* `Papers.arxiv_2412_13990.det_mul_eq_neg_one_pow_n_pi`,
  `Papers.arxiv_2412_13990.no_orthSmoothCurve_of_odd_n_pi`: connected component parity
  characterization via the count $n_\pi$ of eigenvalues equal to $-1$.
* `Papers.arxiv_2412_13990.orthLog`, `Papers.arxiv_2412_13990.orthExp_orthLog`,
  `Papers.arxiv_2412_13990.orthLog_orthExp`: Riemannian logarithm $\log_X(Y)$ on the injectivity
  domain.

## Source correspondence

* `main.tex` Section 3: Lemma (`\label{lem:orth_group_misc}`,
  lines 159–170) and Riemannian logarithm (`\label{eq:Riem_logarithm}`, lines 188–191).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

/-! ### Connected Components Parity and Riemannian Logarithm on $\mathbb{O}(n)$ -/

section ConnectedAndLog

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_conj_orth (P : Matrix.orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      ‖(P : Matrix n n ℝ) * A * (P : Matrix n n ℝ)ᵀ‖) =
      (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  rw [show (P : Matrix n n ℝ)ᵀ = ((P⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
    l2_opNorm_mul_right_orth, l2_opNorm_mul_left_orth]

private lemma l2_opNorm_logBlockDiag_lt_pi (D : OrthBlockData n) :
    (open scoped Matrix.Norms.L2Operator in ‖D.logBlockDiag‖) < Real.pi := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  let M : ℝ := (Finset.univ.sup fun k : Fin D.m ↦ Real.toNNReal (D.angles k) : NNReal)
  have hM_nonneg : 0 ≤ M := NNReal.coe_nonneg _
  have hM_ge : ∀ k : Fin D.m, D.angles k ≤ M := fun k ↦ by
    have hle : Real.toNNReal (D.angles k) ≤
        Finset.univ.sup (fun j : Fin D.m ↦ Real.toNNReal (D.angles j)) :=
      Finset.le_sup (f := fun j : Fin D.m ↦ Real.toNNReal (D.angles j)) (Finset.mem_univ k)
    have hcoe : (Real.toNNReal (D.angles k) : ℝ) ≤ M := hle
    rwa [Real.coe_toNNReal _ (D.angles_pos k).le] at hcoe
  have hM_lt_pi : M < Real.pi := by
    have hpi_nn : (0 : NNReal) < Real.toNNReal Real.pi :=
      Real.toNNReal_pos.mpr Real.pi_pos
    have hsup_lt :
        (Finset.univ.sup fun k : Fin D.m ↦ Real.toNNReal (D.angles k)) < Real.toNNReal Real.pi := by
      rw [Finset.sup_lt_iff hpi_nn]
      intro k _
      exact (Real.toNNReal_lt_toNNReal_iff Real.pi_pos).mpr (D.angles_lt_pi k)
    have hcoe : M < (Real.toNNReal Real.pi : ℝ) := hsup_lt
    rwa [Real.coe_toNNReal _ Real.pi_pos.le] at hcoe
  have hle : ‖D.logBlockDiag.toEuclideanLin.toContinuousLinearMap‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun x ↦ ?_
    have hsq : ‖D.logBlockDiag.toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [← D.equiv.sum_comp (fun i ↦ (D.logBlockDiag *ᵥ x.ofLp) i ^ 2),
        ← D.equiv.sum_comp (fun i ↦ M ^ 2 * x.ofLp i ^ 2)]
      rw [D.logBlockDiag_def]
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sigma]
      have hzero_row : ∀ a : Fin D.n₀ ⊕ Fin D.n_pi,
          (∑ x_1 : n,
            (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
              (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ)) 0 0
              (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)))
              (Sum.inl a) (D.equiv.symm x_1) * x.ofLp x_1) = 0 := by
        intro a
        refine Finset.sum_eq_zero fun x_1 _ ↦ ?_
        rcases D.equiv.symm x_1 with (j₀ | jpi) | ⟨k, j2⟩ <;> simp
      refine add_le_add (add_le_add ?_ ?_) ?_
      · refine Finset.sum_le_sum fun i₀ _ ↦ ?_
        rw [hzero_row (Sum.inl i₀)]
        norm_num
        exact mul_nonneg (sq_nonneg M) (sq_nonneg _)
      · refine Finset.sum_le_sum fun ipi _ ↦ ?_
        rw [hzero_row (Sum.inr ipi)]
        norm_num
        exact mul_nonneg (sq_nonneg M) (sq_nonneg _)
      · refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        have hk : D.angles k ^ 2 ≤ M ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (D.angles_pos k), abs_of_nonneg hM_nonneg]; exact hM_ge k)
        have hrew : ∀ j2 : Fin 2,
            (∑ j : n,
              (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
                (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ)) 0 0
                (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)))
                (Sum.inr ⟨k, j2⟩) (D.equiv.symm j) * x.ofLp j) =
            ∑ b : BlockIdx D.n₀ D.n_pi D.m,
              (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
                (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ)) 0 0
                (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)))
                (Sum.inr ⟨k, j2⟩) b * x.ofLp (D.equiv b) := by
          intro j2
          rw [← D.equiv.sum_comp]
          simp only [Equiv.symm_apply_apply]
        have hsum_k :
            (∑ b : BlockIdx D.n₀ D.n_pi D.m,
              (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
                (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ)) 0 0
                (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)))
                (Sum.inr ⟨k, 0⟩) b * x.ofLp (D.equiv b)) ^ 2 +
            (∑ b : BlockIdx D.n₀ D.n_pi D.m,
              (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
                (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ)) 0 0
                (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)))
                (Sum.inr ⟨k, 1⟩) b * x.ofLp (D.equiv b)) ^ 2 =
            D.angles k ^ 2 *
              (x.ofLp (D.equiv (Sum.inr ⟨k, 0⟩)) ^ 2 + x.ofLp (D.equiv (Sum.inr ⟨k, 1⟩)) ^ 2) := by
          simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          simp_rw [Fintype.sum_sigma]
          rw [Finset.sum_eq_single k, Finset.sum_eq_single k, Fin.sum_univ_two, Fin.sum_univ_two]
          · simp [Matrix.blockDiagonal'_apply, skew2Block_apply]
            ring
          · intro b _ hb; simp [Matrix.blockDiagonal'_apply, Ne.symm hb]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
          · intro b _ hb; simp [Matrix.blockDiagonal'_apply, Ne.symm hb]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
        rw [hrew 0, hrew 1, hsum_k, ← mul_add]
        exact mul_le_mul_of_nonneg_right hk (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg x))).mp hsq
  exact lt_of_le_of_lt hle hM_lt_pi

/-- For `X, Y ∈ O(n)` with `Xᵀ * Y = P * D.blockDiag * Pᵀ`, `det (X * Y) = (-1) ^ D.n_pi`. -/
theorem det_mul_eq_neg_one_pow_n_pi (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ) :
    ((X : Matrix n n ℝ) * (Y : Matrix n n ℝ)).det = (-1 : ℝ) ^ D.n_pi := by
  have hXY_det : ((X : Matrix n n ℝ) * (Y : Matrix n n ℝ)).det =
      ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ).det := by
    change ((X : Matrix n n ℝ) * (Y : Matrix n n ℝ)).det =
      ((X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ)).det
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hP_det : (P : Matrix n n ℝ).det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det (orth_mul_transpose_self P)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
    exact h1
  rw [hXY_det, hdecomp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, D.det_blockDiag]
  calc
    (P : Matrix n n ℝ).det * (-1 : ℝ) ^ D.n_pi * (P : Matrix n n ℝ).det
      = (P : Matrix n n ℝ).det ^ 2 * (-1 : ℝ) ^ D.n_pi := by ring
    _ = (-1 : ℝ) ^ D.n_pi := by rw [hP_det, one_mul]

/-- When `D.n_pi` is odd, `det (X * Y) = -1` and no smooth curve in `O(n)` connects `X` to `Y`. -/
theorem no_orthSmoothCurve_of_odd_n_pi (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hodd : Odd D.n_pi) :
    ((X : Matrix n n ℝ) * (Y : Matrix n n ℝ)).det = -1 ∧
      ¬ ∃ γ : ℝ → Matrix n n ℝ,
        IsOrthSmoothCurve γ ∧ γ 0 = (X : Matrix n n ℝ) ∧ γ 1 = (Y : Matrix n n ℝ) := by
  have hdet_mul : ((X : Matrix n n ℝ) * (Y : Matrix n n ℝ)).det = -1 := by
    rw [det_mul_eq_neg_one_pow_n_pi X Y D P hdecomp, hodd.neg_one_pow]
  refine ⟨hdet_mul, ?_⟩
  rintro ⟨γ, hγ, h0, h1⟩
  have hdet_sq : ∀ t : ℝ, (γ t).det ^ 2 = 1 := fun t ↦ by
    have hmem := (Matrix.mem_orthogonalGroup_iff' (A := γ t)).mp (hγ.mem_orth t)
    have hd := congrArg Matrix.det hmem
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hd
    exact hd
  have hdet_vals : ∀ t : ℝ, (γ t).det = 1 ∨ (γ t).det = -1 := fun t ↦
    sq_eq_one_iff.mp (hdet_sq t)
  have hcont : Continuous fun t : ℝ ↦ (γ t).det :=
    (hγ.contDiff.continuous).matrix_det
  have hconst : (γ 0).det = (γ 1).det := by
    by_cases h0_one : (γ 0).det = 1
    · have hsub : (Set.univ : Set ℝ) ⊆ {t : ℝ | (γ t).det = 1} := by
        have hopen : IsOpen {t : ℝ | (γ t).det = 1} := by
          have heq : {t : ℝ | (γ t).det = 1} = {t : ℝ | -1 < (γ t).det} := by
            ext t
            rcases hdet_vals t with ht | ht
            · simp [ht]
            · norm_num [ht]
          rw [heq]
          exact isOpen_lt continuous_const hcont
        have hclosed : IsClosed {t : ℝ | (γ t).det = 1} :=
          isClosed_eq hcont continuous_const
        rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hemp | huniv
        · exfalso
          have : (0 : ℝ) ∈ (∅ : Set ℝ) := hemp ▸ h0_one
          exact this
        · exact huniv.symm.subset
      exact h0_one.trans (hsub (Set.mem_univ 1)).symm
    · have h0_neg : (γ 0).det = -1 := (hdet_vals 0).resolve_left h0_one
      have hopen : IsOpen {t : ℝ | (γ t).det = -1} := by
        have heq : {t : ℝ | (γ t).det = -1} = {t : ℝ | (γ t).det < 1} := by
          ext t
          rcases hdet_vals t with ht | ht
          · norm_num [ht]
          · simp [ht]
        rw [heq]
        exact isOpen_lt hcont continuous_const
      have hclosed : IsClosed {t : ℝ | (γ t).det = -1} :=
        isClosed_eq hcont continuous_const
      rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hemp | huniv
      · exfalso
        have : (0 : ℝ) ∈ (∅ : Set ℝ) := hemp ▸ h0_neg
        exact this
      · have h1_neg : (γ 1).det = -1 := by
          have : (1 : ℝ) ∈ {t : ℝ | (γ t).det = -1} := huniv ▸ Set.mem_univ (1 : ℝ)
          exact this
        exact h0_neg.trans h1_neg.symm
  rw [h0, h1] at hconst
  rw [Matrix.det_mul, ← hconst, ← sq] at hdet_mul
  have hX_sq : (X : Matrix n n ℝ).det ^ 2 = 1 := by
    have hmem := (Matrix.mem_orthogonalGroup_iff' (A := (X : Matrix n n ℝ))).mp X.2
    have hd := congrArg Matrix.det hmem
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hd
    exact hd
  linarith

private lemma det_one_add_rot2Block_pos {r : ℝ} (h0 : 0 < r) (hr : r < Real.pi) :
    0 < ((1 : Matrix (Fin 2) (Fin 2) ℝ) + rot2Block r).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, rot2Block_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add]
  have hcos : -1 < Real.cos r := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨h0.le, hr.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hr
  have hsc : Real.sin r ^ 2 + Real.cos r ^ 2 = 1 := Real.sin_sq_add_cos_sq r
  nlinarith

private lemma det_one_add_blockDiag_ne_zero_iff (D : OrthBlockData n) :
    ((1 : Matrix n n ℝ) + D.blockDiag).det ≠ 0 ↔ D.n_pi = 0 := by
  have h1 : (1 : Matrix n n ℝ) + D.blockDiag =
      Matrix.reindex D.equiv D.equiv
        (Matrix.fromBlocks
          (Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ)) 0 0
            (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
          0 0
          (Matrix.blockDiagonal' fun k : Fin D.m ↦
            (1 : Matrix (Fin 2) (Fin 2) ℝ) + rot2Block (D.angles k))) := by
    ext i j
    rw [D.blockDiag_def]
    simp only [Matrix.add_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    rcases hi : D.equiv.symm i with (i₀ | ipi) | ⟨k₁, j₁⟩ <;>
      rcases hj : D.equiv.symm j with (j₀ | jpi) | ⟨k₂, j₂⟩ <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.blockDiagonal'_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply, smul_eq_mul]
    · by_cases h : i₀ = j₀
      · have hij : i = j := D.equiv.symm.injective (by rw [hi, hj, h])
        simp [h, hij]; ring
      · have hij : i ≠ j := fun e ↦ h (by
          have := congrArg D.equiv.symm e; rw [hi, hj] at this
          injection this with h1; injection h1)
        simp [h, hij]
    · have hij : i ≠ j := fun e ↦ by
        have := congrArg D.equiv.symm e; rw [hi, hj] at this; cases this
      simp [hij]
    · have hij : i ≠ j := fun e ↦ by
        have := congrArg D.equiv.symm e; rw [hi, hj] at this; cases this
      simp [hij]
    · have hij : i ≠ j := fun e ↦ by
        have := congrArg D.equiv.symm e; rw [hi, hj] at this; cases this
      simp [hij]
    · by_cases h : ipi = jpi
      · have hij : i = j := D.equiv.symm.injective (by rw [hi, hj, h])
        simp [h, hij]
      · have hij : i ≠ j := fun e ↦ h (by
          have := congrArg D.equiv.symm e; rw [hi, hj] at this
          injection this with h1; injection h1)
        simp [h, hij]
    · have hij : i ≠ j := fun e ↦ by
        have := congrArg D.equiv.symm e; rw [hi, hj] at this; cases this
      simp [hij]
    · have hij : i ≠ j := fun e ↦ by
        have := congrArg D.equiv.symm e; rw [hi, hj] at this; cases this
      simp [hij]
    · have hij : i ≠ j := fun e ↦ by
        have := congrArg D.equiv.symm e; rw [hi, hj] at this; cases this
      simp [hij]
    · by_cases hk : k₁ = k₂
      · subst hk
        by_cases hj12 : j₁ = j₂
        · have hij : i = j := D.equiv.symm.injective (by rw [hi, hj, hj12])
          simp [hj12, hij]
        · have hij : i ≠ j := fun e ↦ hj12 (by
            have h0 := congrArg D.equiv.symm e
            rw [hi, hj] at h0
            exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h0)).2)
          simp [hj12, hij]
      · have hij : i ≠ j := fun e ↦ hk (by
          have h0 := congrArg D.equiv.symm e
          rw [hi, hj] at h0
          exact (Sigma.mk.inj_iff.mp (Sum.inr.inj h0)).1)
        simp [hk, hij]
  rw [h1, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rcases hpi_eq : D.n_pi with _ | m_pi
  · simp only [Matrix.det_isEmpty, mul_one, ne_eq, mul_eq_zero, pow_eq_zero_iff',
      OfNat.ofNat_ne_zero, false_and, false_or]
    have hprod : 0 < (Matrix.blockDiagonal' fun k : Fin D.m ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ) + rot2Block (D.angles k)).det := by
      rw [det_blockDiagonal'_fin_two]
      exact Finset.prod_pos fun k _ ↦ det_one_add_rot2Block_pos (D.angles_pos k) (D.angles_lt_pi k)
    exact iff_true_intro hprod.ne'
  · have : Nonempty (Fin (m_pi + 1)) := ⟨⟨0, Nat.succ_pos m_pi⟩⟩
    have hzero : (0 : Matrix (Fin (m_pi + 1)) (Fin (m_pi + 1)) ℝ).det = 0 := Matrix.det_zero
    simp [hzero]

/-- Riemannian logarithm $\log_X(Y) = X \log_m(X^T Y)$ on $\mathbb{O}(n)$, defined via the
canonical block-diagonal decomposition of `X⁻¹ * Y`.
-/
@[expose] noncomputable def orthLog (X Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ :=
  let h := exists_orthBlockData (X⁻¹ * Y)
  (X : Matrix n n ℝ) *
    ((h.choose_spec.choose : Matrix n n ℝ) * h.choose.logBlockDiag *
      (h.choose_spec.choose : Matrix n n ℝ)ᵀ)

/-- Definitional expansion of `orthLog`. -/
theorem orthLog_def (X Y : Matrix.orthogonalGroup n ℝ) :
    orthLog X Y =
      let h := exists_orthBlockData (X⁻¹ * Y)
      (X : Matrix n n ℝ) *
        ((h.choose_spec.choose : Matrix n n ℝ) * h.choose.logBlockDiag *
          (h.choose_spec.choose : Matrix n n ℝ)ᵀ) :=
  rfl

/-- Uniqueness of `orthLog X Y`: for any canonical decomposition
`Xᵀ * Y = P * D.blockDiag * Pᵀ` with `D.n_pi = 0`, `orthLog X Y = X * (P * D.logBlockDiag * Pᵀ)`.
-/
theorem orthLog_eq_of_decomp (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hpi : D.n_pi = 0) :
    orthLog X Y =
      (X : Matrix n n ℝ) * ((P : Matrix n n ℝ) * D.logBlockDiag * (P : Matrix n n ℝ)ᵀ) := by
  let h := exists_orthBlockData (X⁻¹ * Y)
  let D₀ := h.choose
  let P₀ := h.choose_spec.choose
  have hdecomp₀ : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P₀ : Matrix n n ℝ) * D₀.blockDiag * (P₀ : Matrix n n ℝ)ᵀ :=
    h.choose_spec.choose_spec
  have hdet_iff : ∀ (D' : OrthBlockData n) (P' : Matrix.orthogonalGroup n ℝ),
      ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        (P' : Matrix n n ℝ) * D'.blockDiag * (P' : Matrix n n ℝ)ᵀ →
      (((1 : Matrix n n ℝ) + ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ)).det ≠ 0 ↔
        D'.n_pi = 0) := by
    intro D' P' hd'
    have hconj : (1 : Matrix n n ℝ) + ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        (P' : Matrix n n ℝ) * ((1 : Matrix n n ℝ) + D'.blockDiag) * (P' : Matrix n n ℝ)ᵀ := by
      rw [hd', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, orth_mul_transpose_self P']
    have hP'_det : (P' : Matrix n n ℝ).det ^ 2 = 1 := by
      have hm := congrArg Matrix.det (orth_mul_transpose_self P')
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hm
      exact hm
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdet_eq :
        (P' : Matrix n n ℝ).det * ((1 : Matrix n n ℝ) + D'.blockDiag).det *
          (P' : Matrix n n ℝ).det = ((1 : Matrix n n ℝ) + D'.blockDiag).det := by
      calc
        (P' : Matrix n n ℝ).det * ((1 : Matrix n n ℝ) + D'.blockDiag).det *
            (P' : Matrix n n ℝ).det
          = (P' : Matrix n n ℝ).det ^ 2 * ((1 : Matrix n n ℝ) + D'.blockDiag).det := by ring
        _ = ((1 : Matrix n n ℝ) + D'.blockDiag).det := by rw [hP'_det, one_mul]
    rw [hdet_eq]
    exact det_one_add_blockDiag_ne_zero_iff D'
  have hpi₀ : D₀.n_pi = 0 := (hdet_iff D₀ P₀ hdecomp₀).mp ((hdet_iff D P hdecomp).mpr hpi)
  let Ω₀ := (P₀ : Matrix n n ℝ) * D₀.logBlockDiag * (P₀ : Matrix n n ℝ)ᵀ
  let Ω₁ := (P : Matrix n n ℝ) * D.logBlockDiag * (P : Matrix n n ℝ)ᵀ
  have hΩ₀_skew : Ω₀ᵀ = -Ω₀ := by
    simp only [Ω₀, Matrix.transpose_mul, Matrix.transpose_transpose, D₀.transpose_logBlockDiag,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hΩ₁_skew : Ω₁ᵀ = -Ω₁ := by
    simp only [Ω₁, Matrix.transpose_mul, Matrix.transpose_transpose, D.transpose_logBlockDiag,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hΩ₀_norm : (open scoped Matrix.Norms.L2Operator in ‖Ω₀‖) < Real.pi := by
    rw [l2_opNorm_conj_orth]
    exact l2_opNorm_logBlockDiag_lt_pi D₀
  have hΩ₁_norm : (open scoped Matrix.Norms.L2Operator in ‖Ω₁‖) < Real.pi := by
    rw [l2_opNorm_conj_orth]
    exact l2_opNorm_logBlockDiag_lt_pi D
  have hexp_eq : NormedSpace.exp Ω₀ = NormedSpace.exp Ω₁ := by
    have he₀ : NormedSpace.exp Ω₀ = ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) := by
      dsimp only [Ω₀]
      rw [← orth_inv_eq_transpose P₀, Matrix.exp_conj _ _ (orth_isUnit P₀),
        D₀.exp_logBlockDiag_of_n_pi_eq_zero hpi₀, orth_inv_eq_transpose P₀, hdecomp₀]
    have he₁ : NormedSpace.exp Ω₁ = ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) := by
      dsimp only [Ω₁]
      rw [← orth_inv_eq_transpose P, Matrix.exp_conj _ _ (orth_isUnit P),
        D.exp_logBlockDiag_of_n_pi_eq_zero hpi, orth_inv_eq_transpose P, hdecomp]
    exact he₀.trans he₁.symm
  have hΩ_eq : Ω₀ = Ω₁ :=
    exp_inj_on_skew_l2_opNorm_lt_pi hΩ₀_skew hΩ₁_skew hΩ₀_norm hΩ₁_norm hexp_eq
  rw [orthLog_def]
  exact congrArg ((X : Matrix n n ℝ) * ·) hΩ_eq

/-- When `D.n_pi = 0`, `orthLog X Y` is tangent at `X`, satisfies `orthExp X (orthLog X Y) = Y`,
and `‖Xᵀ * orthLog X Y‖₂ < π`. -/
theorem orthExp_orthLog (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hpi : D.n_pi = 0) :
    IsOrthTangent X (orthLog X Y) ∧
      (open scoped Matrix.Norms.L2Operator in ‖(X : Matrix n n ℝ)ᵀ * orthLog X Y‖) < Real.pi ∧
      orthExp X (orthLog X Y) = Y := by
  let Ω := (P : Matrix n n ℝ) * D.logBlockDiag * (P : Matrix n n ℝ)ᵀ
  have hlog : orthLog X Y = (X : Matrix n n ℝ) * Ω :=
    orthLog_eq_of_decomp X Y D P hdecomp hpi
  have hΩ_skew : Ωᵀ = -Ω := by
    simp only [Ω, Matrix.transpose_mul, Matrix.transpose_transpose, D.transpose_logBlockDiag,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hΩ_norm : (open scoped Matrix.Norms.L2Operator in ‖Ω‖) < Real.pi := by
    rw [l2_opNorm_conj_orth]
    exact l2_opNorm_logBlockDiag_lt_pi D
  have hXΩ : (X : Matrix n n ℝ)ᵀ * orthLog X Y = Ω := by
    rw [hlog, ← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlog]
    exact isOrthTangent_mul_of_transpose_eq_neg X hΩ_skew
  · rwa [hXΩ]
  · ext1
    rw [hlog, coe_orthExp_mul_of_transpose_eq_neg X hΩ_skew]
    have hexpΩ : NormedSpace.exp Ω = ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) := by
      dsimp only [Ω]
      rw [← orth_inv_eq_transpose P, Matrix.exp_conj _ _ (orth_isUnit P),
        D.exp_logBlockDiag_of_n_pi_eq_zero hpi, orth_inv_eq_transpose P, hdecomp]
    rw [hexpΩ]
    have hmul_val : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) := rfl
    rw [hmul_val, ← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul]

/-- Right/left inverse property `orthLog X (orthExp X (X * Ω)) = X * Ω` for skew-symmetric `Ω`
with `‖Ω‖₂ < π`. -/
theorem orthLog_orthExp (X : Matrix.orthogonalGroup n ℝ) {Ω : Matrix n n ℝ}
    (hΩ : Ωᵀ = -Ω) (hnorm : (open scoped Matrix.Norms.L2Operator in ‖Ω‖) < Real.pi) :
    orthLog X (orthExp X ((X : Matrix n n ℝ) * Ω)) = (X : Matrix n n ℝ) * Ω := by
  let Y := orthExp X ((X : Matrix n n ℝ) * Ω)
  obtain ⟨D, P, hdecomp⟩ := exists_orthBlockData (X⁻¹ * Y)
  have hdet_ne : (((1 : Matrix n n ℝ) +
      ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ))).det ≠ 0 := by
    have hXY : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) = NormedSpace.exp Ω := by
      change (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) = NormedSpace.exp Ω
      rw [coe_orthExp_mul_of_transpose_eq_neg X hΩ, ← Matrix.mul_assoc,
        orth_transpose_mul_self X, Matrix.one_mul]
    rw [hXY]
    obtain ⟨U, lam, hlam, _, _, hexpC⟩ := realToComplexMat_skew_spectral hΩ
    intro hdet0
    have hdetC0 :
        ((1 : Matrix n n ℂ) + NormedSpace.exp (realToComplexMat Ω)).det = 0 := by
      have hm : (1 : Matrix n n ℂ) + NormedSpace.exp (realToComplexMat Ω) =
          realToComplexMat ((1 : Matrix n n ℝ) + NormedSpace.exp Ω) := by
        rw [← realToComplexMat_exp]
        ext i j
        simp [realToComplexMat_apply, Matrix.one_apply, apply_ite Complex.ofReal]
      rw [hm]
      have hdet_map : (realToComplexMat ((1 : Matrix n n ℝ) + NormedSpace.exp Ω)).det =
          Complex.ofReal ((1 : Matrix n n ℝ) + NormedSpace.exp Ω).det := by
        change (((1 : Matrix n n ℝ) + NormedSpace.exp Ω).map Complex.ofRealHom).det =
          Complex.ofRealHom ((1 : Matrix n n ℝ) + NormedSpace.exp Ω).det
        exact (RingHom.map_det Complex.ofRealHom ((1 : Matrix n n ℝ) + NormedSpace.exp Ω)).symm
      rw [hdet_map, hdet0, Complex.ofReal_zero]
    have hconj : (1 : Matrix n n ℂ) + NormedSpace.exp (realToComplexMat Ω) =
        (U : Matrix n n ℂ) *
          Matrix.diagonal (fun i ↦ 1 + Complex.exp (-Complex.I * (lam i : ℂ))) *
          star (U : Matrix n n ℂ) := by
      rw [hexpC]
      have h1 : (U : Matrix n n ℂ) * (1 : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
        rw [Matrix.mul_one]
        exact congrArg Subtype.val (Unitary.mul_star_self U)
      have hadd :
          (U : Matrix n n ℂ) *
            ((1 : Matrix n n ℂ) +
              Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * (lam i : ℂ)))) *
            star (U : Matrix n n ℂ) =
          (U : Matrix n n ℂ) * (1 : Matrix n n ℂ) * star (U : Matrix n n ℂ) +
            (U : Matrix n n ℂ) *
              Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * (lam i : ℂ))) *
              star (U : Matrix n n ℂ) := by
        rw [Matrix.mul_add, Matrix.add_mul]
      rw [← h1, ← hadd]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdetC0
    have hU_unit : IsUnit (U : Matrix n n ℂ) :=
      ⟨⟨(U : Matrix n n ℂ), star (U : Matrix n n ℂ),
        congrArg Subtype.val (Unitary.mul_star_self U),
        congrArg Subtype.val (Unitary.star_mul_self U)⟩, rfl⟩
    have hU_ne : (U : Matrix n n ℂ).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hU_unit |>.ne_zero
    have hUs_ne : (star (U : Matrix n n ℂ)).det ≠ 0 := by
      change (U : Matrix n n ℂ)ᴴ.det ≠ 0
      rw [Matrix.det_conjTranspose]
      exact star_ne_zero.mpr hU_ne
    have hprod0 : (∏ i : n, (1 + Complex.exp (-Complex.I * (lam i : ℂ)))) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hdetC0).resolve_right hUs_ne)).resolve_left hU_ne
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hexp_neg1 :
        Complex.exp (-Complex.I * (lam i : ℂ)) = Complex.exp (Real.pi * Complex.I) := by
      rw [Complex.exp_pi_mul_I]
      exact eq_neg_of_add_eq_zero_right hi
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_neg1
    have him : -lam i = Real.pi + (m : ℝ) * (2 * Real.pi) := by
      have h2 := congrArg Complex.im hm
      simpa using h2
    have hb : |lam i| < Real.pi := lt_of_le_of_lt (hlam i) hnorm
    have hpi := Real.pi_pos
    rcases Int.lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
      nlinarith [abs_lt.mp hb]
    · simp at him
      linarith [abs_lt.mp hb]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith [abs_lt.mp hb]
  have hpi : D.n_pi = 0 := by
    have hconj : (1 : Matrix n n ℝ) + ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        (P : Matrix n n ℝ) * ((1 : Matrix n n ℝ) + D.blockDiag) * (P : Matrix n n ℝ)ᵀ := by
      rw [hdecomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, orth_mul_transpose_self P]
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_ne
    refine (det_one_add_blockDiag_ne_zero_iff D).mp fun h0 ↦ hdet_ne ?_
    simp [h0]
  obtain ⟨hT, hln, hexp_log⟩ := orthExp_orthLog X Y D P hdecomp hpi
  obtain ⟨Ω', hΩ', heq'⟩ := (isOrthTangent_iff X (orthLog X Y)).mp hT
  have hΩ'_norm : (open scoped Matrix.Norms.L2Operator in ‖Ω'‖) < Real.pi := by
    have h1 : (X : Matrix n n ℝ)ᵀ * orthLog X Y = Ω' := by
      rw [heq', ← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul]
    rwa [h1] at hln
  have hΩ'_eq : Ω' = Ω :=
    orthExp_inj_on_ball X hΩ' hΩ hΩ'_norm hnorm (heq' ▸ hexp_log)
  rw [heq', hΩ'_eq]

/-- Left-invariance of `orthLog`: `orthLog (U * X) (U * Y) = U * orthLog X Y`. -/
theorem orthLog_mul_left (U X Y : Matrix.orthogonalGroup n ℝ) :
    orthLog (U * X) (U * Y) = (U : Matrix n n ℝ) * orthLog X Y := by
  have hinv : (U * X)⁻¹ * (U * Y) = X⁻¹ * Y := by group
  rw [orthLog_def, orthLog_def, hinv]
  change ((U : Matrix n n ℝ) * (X : Matrix n n ℝ)) * _ =
    (U : Matrix n n ℝ) * ((X : Matrix n n ℝ) * _)
  rw [Matrix.mul_assoc]

end ConnectedAndLog

end Papers.arxiv_2412_13990
