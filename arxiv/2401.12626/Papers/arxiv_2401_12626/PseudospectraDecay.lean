module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12626.Defs
public import Papers.arxiv_2401_12626.Determinant
public import Papers.arxiv_2401_12626.TransferMatrix

import PaperLib.Analysis.Matrix.SchurTriangular
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Uniform Pseudospectral Decay on $\Omega^{1/r}$ via Upper-Triangular Transfer Matrix Powers

Uniform `ℓ²`-residual and eigenvector-decay estimates on `omegaUpper hk a b c r⁻¹` (`Ω^{1/r}`)
for all matrix dimensions `N ≥ 1`, supporting Theorem 3.2 (`Pseudo_spectra.tex`) of
Ammari--Barandun--De Bruijn--Liu--Thalhammer (`arXiv:2401.12626v1`):

- `nat_ceil_div_eq`: exact identity `⌈N / k⌉ = (N - 1) / k + 1` for `k ≥ 1`, `N ≥ 1`.
- `l2_opNorm_conj_unitary`: unitary conjugation invariance of the Euclidean `ℓ²` matrix norm.
- `omegaUpper_uniform_decay`: uniform-in-`N` (`1 ≤ N`) and uniform-in-`μ ∈ Ω^{1/r}` polynomial-by-
  geometric decay bounds via `periodTransferMatrix`, `2 × 2` Schur triangularization, and
  compactness of `closure (omegaUpper hk a b c r⁻¹)`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2401_12626

/-- Exact integer formula `⌈N / k⌉ = (N - 1) / k + 1` for positive integers `N, k ≥ 1`. -/
theorem nat_ceil_div_eq {k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N) :
    Nat.ceil ((N : ℝ) / (k : ℝ)) = (N - 1) / k + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdm := Nat.div_add_mod (N - 1) k
  have hml := Nat.mod_lt (N - 1) hk
  have h1 : (((N - 1) / k : ℕ) : ℝ) * (k : ℝ) < (N : ℝ) := by
    have : ((N - 1) / k) * k < N := by rw [mul_comm] at hdm; omega
    exact_mod_cast this
  have h2 : (N : ℝ) ≤ (((N - 1) / k + 1 : ℕ) : ℝ) * (k : ℝ) := by
    have : N ≤ ((N - 1) / k + 1) * k := by
      rw [mul_comm] at hdm
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast this
  exact ⟨(lt_div_iff₀ hk_pos).mpr h1, (div_le_iff₀ hk_pos).mpr h2⟩

/-- Unitary conjugation invariance of the Euclidean `ℓ²` operator norm on `Matrix ι ι ℂ`. -/
theorem l2_opNorm_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖(U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ‖ = ‖A‖ := by
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have hconj (x : EuclideanSpace ℂ ι) :
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).toEuclideanLin (e x) =
        e (A.toEuclideanLin x) := by
    apply WithLp.ofLp_injective 2
    have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := U.prop.1
    simp only [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc ((U : Matrix ι ι ℂ) * A), hUU, Matrix.mul_one]
  have h1 : ‖(U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ‖ ≤ ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hy := congrArg Norm.norm (hconj (e.symm y))
    rw [e.apply_symm_apply, e.norm_map] at hy
    rw [Matrix.toEuclideanCLM_apply, hy, ← Matrix.l2_opNorm_toEuclideanCLM,
      ← Matrix.toEuclideanCLM_apply]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (e.symm y)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖e.symm y‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖y‖ := by rw [e.symm.norm_map]
  have h2 : ‖A‖ ≤ ‖(U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx := congrArg Norm.norm (hconj x)
    rw [e.norm_map] at hx
    rw [Matrix.toEuclideanCLM_apply, ← hx, ← Matrix.l2_opNorm_toEuclideanCLM,
      ← Matrix.toEuclideanCLM_apply]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) (e x)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)‖ * ‖e x‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)).le_opNorm _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)‖ * ‖x‖ := by
          rw [e.norm_map]
  exact le_antisymm h1 h2

private lemma l2_opNorm_le_three_mul_entry {B : Matrix (Fin 2) (Fin 2) ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ i j : Fin 2, ‖B i j‖ ≤ M) : ‖B‖ ≤ 3 * M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  have hx_le : ∀ j : Fin 2, ‖x j‖ ≤ ‖x‖ := fun j ↦ PiLp.norm_apply_le x j
  have hrow : ∀ i : Fin 2, ‖B.toEuclideanLin x i‖ ≤ 2 * M * ‖x‖ := fun i ↦ by
    change ‖(B *ᵥ x.ofLp) i‖ ≤ _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc ‖B i 0 * x 0 + B i 1 * x 1‖
        ≤ ‖B i 0‖ * ‖x 0‖ + ‖B i 1‖ * ‖x 1‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ M * ‖x‖ + M * ‖x‖ :=
          add_le_add (mul_le_mul (hB i 0) (hx_le 0) (norm_nonneg _) hM)
            (mul_le_mul (hB i 1) (hx_le 1) (norm_nonneg _) hM)
      _ = 2 * M * ‖x‖ := by ring
  have hsq : ‖B.toEuclideanLin x‖ ^ 2 ≤ (3 * M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hrow 0)
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hrow 1)
    nlinarith [sq_nonneg (M * ‖x‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma upperTriangular_finTwo_pow_entries {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hR : R.IsUpperTriangular) {r K : ℝ} (hr : 0 ≤ r) (hd0 : ‖R 0 0‖ ≤ r) (hd1 : ‖R 1 1‖ ≤ r)
    (h01 : ‖R 0 1‖ ≤ K) (m : ℕ) :
    (R ^ m) 1 0 = 0 ∧ ‖(R ^ m) 0 0‖ ≤ r ^ m ∧ ‖(R ^ m) 1 1‖ ≤ r ^ m ∧
      ‖(R ^ m) 0 1‖ ≤ K * (m : ℝ) * r ^ (m - 1) := by
  have h10 : R 1 0 = 0 := hR (by decide : (0 : Fin 2) < 1)
  have hK : 0 ≤ K := (norm_nonneg _).trans h01
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨ih10, ih00, ih11, ih01⟩
    rw [pow_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ih10, h10]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero, norm_mul]
      rw [pow_succ]
      exact mul_le_mul ih00 hd0 (norm_nonneg _) (pow_nonneg hr m)
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ih10, zero_mul, zero_add, norm_mul]
      rw [pow_succ]
      exact mul_le_mul ih11 hd1 (norm_nonneg _) (pow_nonneg hr m)
    · cases m with
      | zero => simp [h01]
      | succ m' =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Nat.add_sub_cancel]
        rw [Nat.add_sub_cancel] at ih01
        have t1 : ‖(R ^ (m' + 1)) 0 0‖ * ‖R 0 1‖ ≤ r ^ (m' + 1) * K :=
          mul_le_mul ih00 h01 (norm_nonneg _) (pow_nonneg hr (m' + 1))
        have t2 : ‖(R ^ (m' + 1)) 0 1‖ * ‖R 1 1‖ ≤ (K * ((m' + 1 : ℕ) : ℝ) * r ^ m') * r :=
          mul_le_mul ih01 hd1 (norm_nonneg _) (by positivity)
        have hr_pow : r ^ m' * r = r ^ (m' + 1) := (pow_succ r m').symm
        rw [mul_assoc (K * ((m' + 1 : ℕ) : ℝ)), hr_pow] at t2
        have hstep : r ^ (m' + 1) * K + K * ((m' + 1 : ℕ) : ℝ) * r ^ (m' + 1) =
            K * ((m' + 1 + 1 : ℕ) : ℝ) * r ^ (m' + 1) := by
          push_cast; ring
        linarith

private lemma l2_opNorm_periodTransferMatrix_pow_le {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {r : ℝ} (hr0 : 0 < r)
    {K_M : ℝ} {μ : ℂ} (hμ : μ ∈ omegaUpper hk a b c r⁻¹)
    (hnorm_M : ‖periodTransferMatrix hk a b c μ‖ ≤ K_M) (m : ℕ) :
    ‖periodTransferMatrix hk a b c μ ^ m‖ ≤ 3 * max 1 (K_M / r) * ((m + 1 : ℕ) : ℝ) * r ^ m := by
  obtain ⟨z₁, z₂, hz₁, hz₂, hfac, hdiag⟩ :=
    charpoly_periodTransferMatrix_eq hk a b c hb hc μ
  obtain ⟨w₁, w₂, hw₁, _, hw₁_gt, hw₂_gt, hfac_w⟩ :=
    exists_roots_norm_gt_of_mem_omegaUpper hk a b c (inv_pos.mpr hr0) hb hc hμ
  have hc_ne : (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  have hpoly (z : ℂ) (hz : z ≠ 0) : (z - z₁) * (z - z₂) = (z - w₁) * (z - w₂) :=
    mul_left_cancel₀ (mul_ne_zero hc_ne (inv_ne_zero hz))
      (by linear_combination (hfac z hz).symm.trans (hfac_w z hz))
  have hsum : z₁ + z₂ = w₁ + w₂ := by
    have h1 := hpoly 1 one_ne_zero
    have h2 := hpoly 2 (by norm_num)
    linear_combination h1 - h2
  have hroots : (z₁ = w₁ ∧ z₂ = w₂) ∨ (z₁ = w₂ ∧ z₂ = w₁) := by
    have hq := hfac_w z₁ hz₁
    rw [hfac z₁ hz₁, sub_self, mul_zero, zero_mul] at hq
    have hmul0 : (z₁ - w₁) * (z₁ - w₂) = 0 := by
      have h1 : ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z₁⁻¹ ≠ 0 :=
        mul_ne_zero hc_ne (inv_ne_zero hz₁)
      rw [mul_assoc] at hq
      exact (mul_eq_zero.mp hq.symm).resolve_left h1
    rcases mul_eq_zero.mp hmul0 with h11 | h12
    · have hz1w1 : z₁ = w₁ := sub_eq_zero.mp h11
      exact Or.inl ⟨hz1w1, by linear_combination hsum - hz1w1⟩
    · have hz1w2 : z₁ = w₂ := sub_eq_zero.mp h12
      exact Or.inr ⟨hz1w2, by linear_combination hsum - hz1w2⟩
  have hz₁_lt : ‖z₁⁻¹‖ < r := by
    rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hz₁) hr0]
    rcases hroots with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hz₂_lt : ‖z₂⁻¹‖ < r := by
    rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hz₂) hr0]
    rcases hroots with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  let M := periodTransferMatrix hk a b c μ
  obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  let R := star U * M * U
  have hR_diag : (R 0 0 = z₁⁻¹ ∧ R 1 1 = z₂⁻¹) ∨ (R 0 0 = z₂⁻¹ ∧ R 1 1 = z₁⁻¹) :=
    hdiag U hU htri
  have hR00 : ‖R 0 0‖ ≤ r := by
    rcases hR_diag with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] <;> [exact hz₁_lt.le; exact hz₂_lt.le]
  have hR11 : ‖R 1 1‖ ≤ r := by
    rcases hR_diag with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;> [exact hz₂_lt.le; exact hz₁_lt.le]
  have hR_norm : ‖R‖ = ‖M‖ := by
    have hUstar : star U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, _root_.star_star]
      exact Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [R, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
      l2_opNorm_conj_unitary ⟨star U, hUstar⟩ M
  have hR01 : ‖R 0 1‖ ≤ K_M :=
    (Matrix.norm_apply_le_l2_opNorm R 0 1).trans (hR_norm.symm ▸ hnorm_M)
  have hM_pow : M ^ m = U * R ^ m * Uᴴ := by
    have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    induction m with
    | zero =>
      simp [show U * Uᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using hUU]
    | succ n ih =>
      rw [pow_succ', ih, pow_succ']
      calc M * (U * R ^ n * Uᴴ)
          = (U * star U) * M * (U * R ^ n * Uᴴ) := by rw [hUU, Matrix.one_mul]
        _ = U * ((star U * M * U) * R ^ n) * Uᴴ := by simp only [Matrix.mul_assoc]
  obtain ⟨h10_pow, h00, h11, h01⟩ := upperTriangular_finTwo_pow_entries htri hr0.le hR00 hR11 hR01 m
  let B : ℝ := max 1 (K_M / r) * ((m + 1 : ℕ) : ℝ) * r ^ m
  have hB : 0 ≤ B := by positivity
  have h_ent : ∀ i j : Fin 2, ‖(R ^ m) i j‖ ≤ B := fun i j ↦ by
    have h1_le : 1 ≤ max 1 (K_M / r) := le_max_left _ _
    have hK_le : K_M / r ≤ max 1 (K_M / r) := le_max_right _ _
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    fin_cases i <;> fin_cases j
    · exact h00.trans (by
        calc r ^ m = 1 * 1 * r ^ m := by ring
          _ ≤ max 1 (K_M / r) * ((m + 1 : ℕ) : ℝ) * r ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1_le hm1 zero_le_one (by positivity))
                (pow_nonneg hr0.le m))
    · cases m with
      | zero =>
        rw [pow_zero]
        change ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ≤ B
        rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), norm_zero]
        exact hB
      | succ m' =>
        rw [Nat.add_sub_cancel] at h01
        have hpow : K_M * ((m' + 1 : ℕ) : ℝ) * r ^ m' =
            (K_M / r) * ((m' + 1 : ℕ) : ℝ) * r ^ (m' + 1) := by
          rw [pow_succ']; field_simp [hr0.ne']
        have hm' : ((m' + 1 : ℕ) : ℝ) ≤ ((m' + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        exact h01.trans (by
          rw [hpow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hK_le hm' (Nat.cast_nonneg _) (by positivity))
            (pow_nonneg hr0.le _))
    · change ‖(R ^ m) 1 0‖ ≤ B
      rw [h10_pow, norm_zero]
      exact hB
    · exact h11.trans (by
        calc r ^ m = 1 * 1 * r ^ m := by ring
          _ ≤ max 1 (K_M / r) * ((m + 1 : ℕ) : ℝ) * r ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1_le hm1 zero_le_one (by positivity))
                (pow_nonneg hr0.le m))
  have hnorm_eq : ‖M ^ m‖ = ‖R ^ m‖ := by
    rw [hM_pow]; exact l2_opNorm_conj_unitary ⟨U, hU⟩ (R ^ m)
  rw [show periodTransferMatrix hk a b c μ ^ m = M ^ m from rfl, hnorm_eq]
  exact (l2_opNorm_le_three_mul_entry hB h_ent).trans_eq (by dsimp only [B]; ring)

private lemma compact_sup_bound {S : Set ℂ} (hS : IsCompact S) (f : ℂ → ℝ) (hf : Continuous f) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ ∈ S, f μ ≤ K := by
  by_cases hne : S.Nonempty
  · obtain ⟨μ₀, _, hmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
    refine ⟨max 1 (f μ₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun μ hμ ↦ ?_⟩
    exact (hmax hμ).trans (le_max_right _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun μ hμ ↦ by simp [hne] at hμ⟩

private lemma norm_transferSeq_bound {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {r : ℝ} (hr0 : 0 < r) :
    ∃ D₁ D₂ D₃ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ 0 < D₃ ∧
      ∀ μ ∈ omegaUpper hk a b c r⁻¹,
        ‖μ - a ⟨0, hk⟩‖ ≤ D₁ ∧
          (∀ n : ℕ, ‖transferSeq hk a b c μ n‖ ≤ D₂ * ((n / k + 1 : ℕ) : ℝ) * r ^ (n / k)) ∧
          ∀ N : ℕ, 1 ≤ N →
            ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖ ≤
              D₃ * ((Nat.ceil ((N : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                r ^ (Nat.ceil ((N : ℝ) / (k : ℝ)) - 1) := by
  have hcomp : IsCompact (closure (omegaUpper hk a b c r⁻¹)) :=
    isCompact_closure_omegaUpper hk a b c (inv_pos.mpr hr0)
  have hcont_M : Continuous fun μ : ℂ ↦ ‖periodTransferMatrix hk a b c μ‖ := by
    simp_rw [periodTransferMatrix_def]
    exact (continuous_prefixTransferMatrix hk a b c k).norm
  have hcont_P : Continuous fun μ : ℂ ↦
      ∑ s ∈ Finset.range (k + 1), ‖prefixTransferMatrix hk a b c μ s‖ := by
    induction (Finset.range (k + 1)) using Finset.cons_induction with
    | empty => simp [continuous_const]
    | cons a₀ s _ ih =>
      simp only [Finset.sum_cons]
      exact (continuous_prefixTransferMatrix hk a b c a₀).norm.add ih
  have hcont_v0 : Continuous fun μ : ℂ ↦
      ‖WithLp.toLp 2 ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, (1 : ℂ)]‖ :=
    Continuous.norm <| (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp <|
      continuous_pi fun i ↦ by fin_cases i <;>
        [exact (continuous_id.sub continuous_const).div_const _; exact continuous_const]
  have hcont_head : Continuous fun μ : ℂ ↦ ‖μ - a ⟨0, hk⟩‖ :=
    (continuous_id.sub continuous_const).norm
  obtain ⟨K_M, hKM, hKM_le⟩ := compact_sup_bound hcomp _ hcont_M
  obtain ⟨K_P, hKP, hKP_le⟩ := compact_sup_bound hcomp _ hcont_P
  obtain ⟨K_v0, hKv0, hKv0_le⟩ := compact_sup_bound hcomp _ hcont_v0
  obtain ⟨D₁, hD₁, hD₁_le⟩ := compact_sup_bound hcomp _ hcont_head
  let B_max : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i : Fin k ↦ ‖b i‖)
  let D₂ : ℝ := K_P * (3 * max 1 (K_M / r)) * K_v0
  let D₃ : ℝ := max 1 B_max * max 1 K_M * D₂
  have hB_le (i : Fin k) : ‖b i‖ ≤ B_max :=
    Finset.le_sup' (fun i : Fin k ↦ ‖b i‖) (Finset.mem_univ i)
  have hD₂ : 0 < D₂ := by positivity
  have hD₃ : 0 < D₃ := by positivity
  refine ⟨D₁, D₂, D₃, hD₁, hD₂, hD₃, fun μ hμ ↦ ?_⟩
  have hμ_cl : μ ∈ closure (omegaUpper hk a b c r⁻¹) := subset_closure hμ
  have hM_bound : ‖periodTransferMatrix hk a b c μ‖ ≤ K_M := hKM_le μ hμ_cl
  have hP_bound (s : ℕ) (hs : s ≤ k) : ‖prefixTransferMatrix hk a b c μ s‖ ≤ K_P := by
    have hs_mem : s ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (f := fun j ↦ ‖prefixTransferMatrix hk a b c μ j‖)
      (fun _ _ ↦ norm_nonneg _) hs_mem).trans (hKP_le μ hμ_cl)
  have hv0_bound : ‖WithLp.toLp 2 ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, (1 : ℂ)]‖ ≤ K_v0 :=
    hKv0_le μ hμ_cl
  have hseq (n : ℕ) :
      ‖transferSeq hk a b c μ n‖ ≤ D₂ * ((n / k + 1 : ℕ) : ℝ) * r ^ (n / k) := by
    let q := n / k
    let s := n % k
    have hs_lt : s < k := Nat.mod_lt n hk
    have hdivmod : q * k + s = n := by simpa [q, s, mul_comm] using Nat.div_add_mod n k
    let x₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, (1 : ℂ)]
    let Mat : Matrix (Fin 2) (Fin 2) ℂ :=
      prefixTransferMatrix hk a b c μ s * (periodTransferMatrix hk a b c μ) ^ q
    have hx_eq : transferSeq hk a b c μ n = (Mat.toEuclideanLin x₀) 1 := by
      rw [transferSeq_def]
      change (prefixTransferMatrix hk a b c μ n *ᵥ x₀.ofLp) 1 = (Mat *ᵥ x₀.ofLp) 1
      rw [← hdivmod, prefixTransferMatrix_add_mul_k hk a b c μ q s]
    have hcomp1 : ‖(Mat.toEuclideanLin x₀) 1‖ ≤ ‖Mat‖ * ‖x₀‖ := by
      calc ‖(Mat.toEuclideanLin x₀) 1‖
          ≤ ‖Mat.toEuclideanLin x₀‖ := PiLp.norm_apply_le _ 1
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mat x₀‖ := by rw [Matrix.toEuclideanCLM_apply]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mat‖ * ‖x₀‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℂ) Mat).le_opNorm _
        _ = ‖Mat‖ * ‖x₀‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    have hMat_le : ‖Mat‖ ≤ K_P * (3 * max 1 (K_M / r) * ((q + 1 : ℕ) : ℝ) * r ^ q) :=
      (norm_mul_le _ _).trans (mul_le_mul (hP_bound s hs_lt.le)
        (l2_opNorm_periodTransferMatrix_pow_le hk a b c hb hc hr0 hμ hM_bound q)
        (norm_nonneg _) hKP.le)
    rw [hx_eq]
    calc ‖(Mat.toEuclideanLin x₀) 1‖ ≤ ‖Mat‖ * ‖x₀‖ := hcomp1
      _ ≤ (K_P * (3 * max 1 (K_M / r) * ((q + 1 : ℕ) : ℝ) * r ^ q)) * K_v0 :=
          mul_le_mul hMat_le hv0_bound (norm_nonneg _) (by positivity)
      _ = D₂ * ((q + 1 : ℕ) : ℝ) * r ^ q := by dsimp only [D₂]; ring
  refine ⟨hD₁_le μ hμ_cl, hseq, fun N hN ↦ ?_⟩
  rw [nat_ceil_div_eq hk hN, Nat.add_sub_cancel]
  let q₀ := (N - 1) / k
  have hN_le : N / k ≤ q₀ + 1 := by
    have hdm : k * q₀ + (N - 1) % k = N - 1 := Nat.div_add_mod (N - 1) k
    have hdm' := Nat.div_add_mod N k
    have hml := Nat.mod_lt (N - 1) hk
    refine Nat.le_of_mul_le_mul_left ?_ hk
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdiv_case : N / k = q₀ ∨ N / k = q₀ + 1 := by
    have hge : q₀ ≤ N / k := Nat.div_le_div_right (Nat.sub_le N 1)
    omega
  have hb_le : ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩‖ ≤ max 1 B_max :=
    (hB_le _).trans (le_max_right _ _)
  rcases hdiv_case with hq | hq
  · have hq_seq := hseq N
    rw [hq] at hq_seq
    calc ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖
        = ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩‖ * ‖transferSeq hk a b c μ N‖ := norm_mul _ _
      _ ≤ max 1 B_max * (D₂ * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀) :=
          mul_le_mul hb_le hq_seq (norm_nonneg _) (by positivity)
      _ ≤ (max 1 B_max * max 1 K_M * D₂) * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ := by
          have h1M : 1 ≤ max 1 K_M := le_max_left _ _
          have hrq : 0 ≤ ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ :=
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _)
          calc max 1 B_max * (D₂ * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀)
              = max 1 B_max * 1 * D₂ * (((q₀ + 1 : ℕ) : ℝ) * r ^ q₀) := by ring
            _ ≤ max 1 B_max * max 1 K_M * D₂ * (((q₀ + 1 : ℕ) : ℝ) * r ^ q₀) := by gcongr
            _ = (max 1 B_max * max 1 K_M * D₂) * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ := by ring
  · have hmod0 : N % k = 0 := by
      have hdm : k * q₀ + (N - 1) % k = N - 1 := Nat.div_add_mod (N - 1) k
      have hdm' := Nat.div_add_mod N k
      have hml := Nat.mod_lt (N - 1) hk
      rw [hq, Nat.mul_add, Nat.mul_one] at hdm'
      omega
    have hN_eq : N = (q₀ + 1) * k := by
      have hdm' := Nat.div_add_mod N k
      rw [hq, hmod0, add_zero, mul_comm] at hdm'; exact hdm'.symm
    let x₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, (1 : ℂ)]
    let xq : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (periodTransferMatrix hk a b c μ ^ q₀ *ᵥ x₀.ofLp)
    have hstepN : transferSeq hk a b c μ N =
        ((periodTransferMatrix hk a b c μ).toEuclideanLin xq) 1 := by
      rw [transferSeq_def]
      change (prefixTransferMatrix hk a b c μ N *ᵥ x₀.ofLp) 1 =
        (periodTransferMatrix hk a b c μ *ᵥ (periodTransferMatrix hk a b c μ ^ q₀ *ᵥ x₀.ofLp)) 1
      rw [hN_eq, ← add_zero ((q₀ + 1) * k), prefixTransferMatrix_add_mul_k hk a b c μ (q₀ + 1) 0,
        prefixTransferMatrix_zero, Matrix.one_mul, pow_succ', Matrix.mulVec_mulVec]
    have hxq_le : ‖xq‖ ≤ 3 * max 1 (K_M / r) * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ * K_v0 := by
      have hpow_le := l2_opNorm_periodTransferMatrix_pow_le hk a b c hb hc hr0 hμ hM_bound q₀
      calc ‖xq‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (periodTransferMatrix hk a b c μ ^ q₀) x₀‖ :=
              rfl
        _ ≤ ‖periodTransferMatrix hk a b c μ ^ q₀‖ * ‖x₀‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM]
            exact (Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm x₀
        _ ≤ (3 * max 1 (K_M / r) * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀) * K_v0 :=
            mul_le_mul hpow_le hv0_bound (norm_nonneg _) (by positivity)
    have hxN_le : ‖transferSeq hk a b c μ N‖ ≤ max 1 K_M * D₂ * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ := by
      rw [hstepN]
      calc ‖((periodTransferMatrix hk a b c μ).toEuclideanLin xq) 1‖
          ≤ ‖(periodTransferMatrix hk a b c μ).toEuclideanLin xq‖ := PiLp.norm_apply_le _ 1
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (periodTransferMatrix hk a b c μ) xq‖ := by
            rw [Matrix.toEuclideanCLM_apply]
        _ ≤ ‖periodTransferMatrix hk a b c μ‖ * ‖xq‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM]
            exact (Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm xq
        _ ≤ max 1 K_M * (3 * max 1 (K_M / r) * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ * K_v0) :=
            mul_le_mul (hM_bound.trans (le_max_right _ _)) hxq_le (norm_nonneg _) (by positivity)
        _ ≤ max 1 K_M * D₂ * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ := by
            have h1P : 1 ≤ K_P := by
              have h0 : 1 = ‖prefixTransferMatrix hk a b c μ 0‖ := by simp
              have hs0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
              exact h0 ▸ (Finset.single_le_sum (f := fun j ↦ ‖prefixTransferMatrix hk a b c μ j‖)
                (fun _ _ ↦ norm_nonneg _) hs0).trans (hKP_le μ hμ_cl)
            dsimp only [D₂]
            nlinarith [mul_nonneg (by positivity : 0 ≤ max 1 K_M * (3 * max 1 (K_M / r)) * K_v0)
              (mul_nonneg (Nat.cast_nonneg (q₀ + 1)) (pow_nonneg hr0.le q₀))]
    calc ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖
        = ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩‖ * ‖transferSeq hk a b c μ N‖ := norm_mul _ _
      _ ≤ max 1 B_max * (max 1 K_M * D₂ * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀) :=
          mul_le_mul hb_le hxN_le (norm_nonneg _) (by positivity)
      _ = D₃ * ((q₀ + 1 : ℕ) : ℝ) * r ^ q₀ := by dsimp only [D₃]; ring

/-- Uniform pseudospectral residual and component-decay bounds on `Ω^{1/r}` for all `N ≥ 1`. -/
theorem omegaUpper_uniform_decay {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {r : ℝ} (hr0 : 0 < r) :
    ∃ C₃ C₄ C₅ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∀ N : ℕ, 1 ≤ N →
        let A := tridiagToeplitzMatrix hk a b c N
        let cN : ℕ := Nat.ceil ((N : ℝ) / (k : ℝ))
        ∀ μ ∈ omegaUpper hk a b c r⁻¹,
          ∃ v : EuclideanSpace ℂ (Fin N), v ≠ 0 ∧
            ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ / ‖v‖ ≤
              max C₃ ((cN : ℝ) * C₄) * r ^ (cN - 1) ∧
            (∃ i₀ : Fin N, (∀ i : Fin N, ‖v i‖ ≤ ‖v i₀‖) ∧ 0 < ‖v i₀‖ ∧
              ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ N) →
                ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                  C₅ * (cN : ℝ) * r ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) := by
  obtain ⟨D₁, D₂, D₃, hD₁, hD₂, hD₃, hbd⟩ := norm_transferSeq_bound hk a b c hb hc hr0
  refine ⟨D₁, D₃, D₂, hD₁, hD₃, hD₂, fun N hN μ hμ ↦ ?_⟩
  obtain ⟨hhead, hseq, hres⟩ := hbd μ hμ
  let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ transferSeq hk a b c μ i.1)
  have hv0 : v ⟨0, hN⟩ = 1 := by simp [v]
  have hv_norm_ge : 1 ≤ ‖v‖ := by
    have hsq : 1 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (1 : ℝ) = ‖v ⟨0, hN⟩‖ ^ 2 := by simp [hv0]
        _ ≤ ∑ i : Fin N, ‖v i‖ ^ 2 :=
            Finset.single_le_sum (f := fun i : Fin N ↦ ‖v i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
    nlinarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm_ge; linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun i ↦ ‖v i‖) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hi₀_ge : 1 ≤ ‖v i₀‖ := by
    calc (1 : ℝ) = ‖v ⟨0, hN⟩‖ := by simp [hv0]
      _ ≤ ‖v i₀‖ := hi₀ ⟨0, hN⟩ (Finset.mem_univ _)
  have hnorm_symm (B : Matrix (Fin N) (Fin N) ℂ) :
      ‖B.toEuclideanLin v‖ = ‖(-B).toEuclideanLin v‖ := by
    rw [map_neg, LinearMap.neg_apply, norm_neg]
  refine ⟨v, hv_ne, ?_, ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ _), lt_of_lt_of_le zero_lt_one hi₀_ge,
      fun j hj1 hjN ↦ ?_⟩⟩
  · rw [show tridiagToeplitzMatrix hk a b c N - μ • (1 : Matrix (Fin N) (Fin N) ℂ) =
      -(μ • (1 : Matrix (Fin N) (Fin N) ℂ) - tridiagToeplitzMatrix hk a b c N) by abel,
      ← hnorm_symm]
    by_cases hN1 : N = 1
    · subst hN1
      have hc1 : Nat.ceil (((1 : ℕ) : ℝ) / (k : ℝ)) = 1 :=
        (nat_ceil_div_eq hk le_rfl).trans (by norm_num)
      have hres1 : ‖((μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
          tridiagToeplitzMatrix hk a b c 1).toEuclideanLin v)‖ = ‖μ - a ⟨0, hk⟩‖ := by
        have hsq : ‖((μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
            tridiagToeplitzMatrix hk a b c 1).toEuclideanLin v)‖ ^ 2 = ‖μ - a ⟨0, hk⟩‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          have hv0' : v 0 = 1 := hv0
          have hent : (μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
              tridiagToeplitzMatrix hk a b c 1).toEuclideanLin v 0 = μ - a ⟨0, hk⟩ := by
            change ((μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
              tridiagToeplitzMatrix hk a b c 1) *ᵥ v.ofLp) 0 = _
            simp [Matrix.mulVec, dotProduct, hv0', tridiagToeplitzMatrix_apply]
          rw [hent]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hc1, Nat.sub_self, pow_zero, mul_one, hres1]
      exact (div_le_self (norm_nonneg _) hv_norm_ge).trans (hhead.trans (le_max_left _ _))
    · have hN2 : 2 ≤ N := by omega
      have hmul := tridiagToeplitzMatrix_sub_mulVec_transferSeq hk a b c μ hb hN2
      have hres_norm : ‖(μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
          tridiagToeplitzMatrix hk a b c N).toEuclideanLin v‖ =
          ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖ := by
        have hsq : ‖(μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
            tridiagToeplitzMatrix hk a b c N).toEuclideanLin v‖ ^ 2 =
            ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
          · have hlast := hmul ⟨N - 1, by omega⟩
            change (((μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
              tridiagToeplitzMatrix hk a b c N).toEuclideanLin v) ⟨N - 1, by omega⟩) = _ at hlast
            rw [hlast]; simp
          · intro i _ hi
            have hi' : i.1 ≠ N - 1 := fun h ↦ hi (Fin.ext h)
            have hi_eq := hmul i
            change (((μ • (1 : Matrix (Fin N) (Fin N) ℂ) -
              tridiagToeplitzMatrix hk a b c N).toEuclideanLin v) i) = _ at hi_eq
            rw [hi_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hi']
            simp
          · simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hres_norm]
      have hbdN := hres N hN
      have hdiv : ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖ / ‖v‖ ≤
          ((Nat.ceil ((N : ℝ) / (k : ℝ)) : ℕ) : ℝ) * D₃ *
            r ^ (Nat.ceil ((N : ℝ) / (k : ℝ)) - 1) := by
        calc ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖ / ‖v‖
            ≤ ‖b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N‖ :=
              div_le_self (norm_nonneg _) hv_norm_ge
          _ ≤ D₃ * ((Nat.ceil ((N : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
                r ^ (Nat.ceil ((N : ℝ) / (k : ℝ)) - 1) := hbdN
          _ = ((Nat.ceil ((N : ℝ) / (k : ℝ)) : ℕ) : ℝ) * D₃ *
                r ^ (Nat.ceil ((N : ℝ) / (k : ℝ)) - 1) := by ring
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr0.le _))
  · rw [nat_ceil_div_eq hk hj1, Nat.add_sub_cancel]
    have hbd_j := hseq (j - 1)
    have hdiv_le : ((j - 1) / k + 1 : ℕ) ≤ Nat.ceil ((N : ℝ) / (k : ℝ)) := by
      rw [nat_ceil_div_eq hk hN]
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    have hdiv_cast : (((j - 1) / k + 1 : ℕ) : ℝ) ≤ (Nat.ceil ((N : ℝ) / (k : ℝ)) : ℝ) := by
      exact_mod_cast hdiv_le
    calc ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖
        ≤ ‖transferSeq hk a b c μ (j - 1)‖ := div_le_self (norm_nonneg _) hi₀_ge
      _ ≤ D₂ * (((j - 1) / k + 1 : ℕ) : ℝ) * r ^ ((j - 1) / k) := hbd_j
      _ ≤ D₂ * (Nat.ceil ((N : ℝ) / (k : ℝ)) : ℝ) * r ^ ((j - 1) / k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_cast hD₂.le)
            (pow_nonneg hr0.le _)

end Papers.arxiv_2401_12626
end
