module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v2), https://arxiv.org/abs/2407.19446v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19446.ProximityBounds

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 5 Concentration, Step 1, and Step 3 Bounds (`arXiv:2407.19446v2`)

Reusable concentration scalings (`spectralNorm_rmcLoo_diagonal_le`,
`maxRowEuclideanNorm_rmcLooF_le_t`, `vec_bernstein_bound_of_p_ge`, `mat_bernstein_bound_of_p_ge`,
`bound2_scale_le`, `frobNorm_rmcLooScomm_zero_t_le`), Step 1 bounds
(`step1_centeredObsOp_L_sub_spectralNorm_le`, `step1_rmcLooE_spectralNorm_le`), and Step 3 bounds
(`step3_B1_frob_le`, `step3_B3_abstract`, `step3_B4_frob_le`) supporting Section 5
(`main.tex:661–1107`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Shared Concentration and Iterate Norm Helpers -/

section SharedHelpers

/-- Spectral norm bound $\lVert \Sigma^{t,i}\rVert_2 \le (1 + 1/C_0)\sigma_1^\star$ for $t \ge 1$.
-/
lemma spectralNorm_rmcLoo_diagonal_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₁₀ C₀ : ℝ} {t : ℕ}
    (hinc : P.IsIncoherent μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₀ : 8640 * C₁₀ ≤ C₀) (hC₁₀ : 21 ≤ C₁₀) (ht1 : 1 ≤ t)
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) (i : Fin (2 * n + 1)) :
    Matrix.spectralNorm (Matrix.diagonal (rmcLooσ P Ω T p β γ i t)) ≤ (1 + 1 / C₀) * P.σ1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  rw [rmcInductionHyp_def] at hind
  have hEi := hind.1 i; simp only [Nat.add_sub_cancel] at hEi
  have hC₀_pos : 0 < C₀ := by linarith
  have hE_C0 := spectralNorm_rmcLooE_le_div P Ω T hinc.one_le hγ0 hγ1 hC₀_pos le_rfl i s hEi
  have hE_half : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s) ≤ P.σr / 2 := by
    simpa only [one_div_mul_eq_div] using
      spectralNorm_rmcLooE_le_div P Ω T hinc.one_le hγ0 hγ1 two_pos (by linarith) i s hEi
  obtain ⟨-, -, -, -, hσ_norm⟩ := rmcLoo_svd_props_of_spectralNorm_le P Ω T p β γ i s hE_half
  linarith [hE_C0.trans (mul_le_mul_of_nonneg_left P.σr_le_σ1 (by positivity))]

/-- Row-$\ell_2$ norm bound $\lVert F^{t,i}\rVert_{2,\infty} \le (1 + 5 C_{10}/C_0)\sqrt{\mu r/n}$
under `RMCInductionHyp`. -/
lemma maxRowEuclideanNorm_rmcLooF_le_t {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₁₀ C₀ : ℝ} {t : ℕ}
    (hinc : P.IsIncoherent μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₀ : 8640 * C₁₀ ≤ C₀) (hC₁₀ : 21 ≤ C₁₀)
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) (i : Fin (2 * n + 1)) :
    (rmcLooF P Ω T p β γ i t).maxRowEuclideanNorm ≤
      (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) := by
  have hμ1 := hinc.one_le; have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hμr1 : 1 ≤ μ * r := by nlinarith
  have hγt : γ ^ t ≤ 1 := pow_le_one₀ hγ0.le hγ1; have hC₀_pos : 0 < C₀ := by linarith
  rw [rmcInductionHyp_def] at hind
  refine (maxRowEuclideanNorm_rmcLooF_le P Ω T p β γ hinc i t).trans ?_
  have hdiv : 1 / (μ * r) ≤ 1 := div_le_one_of_le₀ hμr1 (by positivity)
  have hΔ : (rmcLooDelta P Ω T p β γ i t).maxRowEuclideanNorm ≤
      (5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) := by
    refine (hind.2.1 i).trans ?_
    calc (5 * C₁₀ / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t
        = (5 * C₁₀ / C₀) * ((1 / (μ * r)) * γ ^ t) * Real.sqrt (μ * r / n) := by ring
      _ ≤ (5 * C₁₀ / C₀) * (1 * 1) * Real.sqrt (μ * r / n) := by gcongr
      _ = (5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) := by ring
  linarith

/-- Vector-Bernstein sampling scaling used in Step 2 ($\widetilde{T}_1$) and Step 3 ($B_4$). -/
lemma vec_bernstein_bound_of_p_ge {n r : ℕ} (P : RMCProblem n r)
    {p γ μ C₁₀ C₀ : ℝ} (hn : 2 ≤ n) (hμ1 : 1 ≤ μ) (hp0 : 0 < p) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    (hp2 : 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) ≤ p)
    {t : ℕ} (Z M : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) (Fin r) ℝ) (m₀ : Fin n)
    (hvb : (M * W).rowL2Norm m₀ ≤ C₁₀ * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
      (Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm)
    (hZ : maxAbsNorm Z ≤ (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ t) :
    (M * W).rowL2Norm m₀ ≤
      (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * W.maxRowEuclideanNorm := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hκ1 := P.one_le_κ; have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos
  have hσ1_pos := P.σ1_pos; have hμ_pos : 0 < μ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hW_nn := W.maxRowEuclideanNorm_nonneg; have hZ_nn := maxAbsNorm_nonneg Z
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  have hc : 1 ≤ C₁₀ ^ 2 := one_le_pow₀ (by linarith); have hk : 1 ≤ P.κ ^ 4 := one_le_pow₀ hκ1
  have hm : 1 ≤ μ ^ 2 := one_le_pow₀ hμ1; have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
  have hp_log : Real.log n / n ≤ p := by
    refine le_trans ?_ hp2
    have hbig : 1 ≤ 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hγ0), one_mul]
      nlinarith [(pow_le_one₀ hγ0.le hγ1 : γ ^ 2 ≤ 1),
        mul_le_mul (mul_le_mul hc hk (by positivity) (by positivity))
          (mul_le_mul hm hr2 (by positivity) (by positivity)) (by positivity) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hbig
  have hZ_row : Z.maxRowEuclideanNorm ≤ Real.sqrt n * maxAbsNorm Z := by
    simpa [Fintype.card_fin] using maxRowEuclideanNorm_le_sqrt_card_mul_maxAbsNorm Z
  have hlog_sqrt : Real.log n / p ≤ Real.sqrt (n * Real.log n / p) := by
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), div_pow, sq]
    calc Real.log n * Real.log n / p ^ 2 = (Real.log n / n) * (n * Real.log n / p) / p := by
          field_simp [hn_pos.ne', hp0.ne']
      _ ≤ p * (n * Real.log n / p) / p := by gcongr
      _ = n * Real.log n / p := by field_simp [hp0.ne']
  have hsqrt_eq : Real.sqrt (Real.log n / p) * Real.sqrt n = Real.sqrt (n * Real.log n / p) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hscalar : 2 * C₁₀ * Real.sqrt (n * Real.log n / p) * ((12 * C₁₀ / C₀) * (P.σ1 / n)) ≤
      (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hp_div : 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
        (Real.log n / n) / p ≤ 1 := (div_le_one hp0).mpr hp2
    have hκ_eq : P.σ1 = P.κ * P.σr := by rw [P.κ_def, div_mul_cancel₀ _ hσr_pos.ne']
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hκ_eq]
    calc _ = ((C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ) ^ 2 *
            (230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) / p) := by
          field_simp [hn_pos.ne', hC₀_pos.ne', hp0.ne', hκ_pos.ne', hσr_pos.ne', hγ0.ne',
            hμ_pos.ne', hr_pos.ne']; ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hp_div
  have h1 : C₁₀ * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
      (Real.log n / p) * maxAbsNorm Z) ≤ 2 * C₁₀ * Real.sqrt (n * Real.log n / p) * maxAbsNorm Z :=
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hZ_row (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hlog_sqrt hZ_nn)) (by positivity)).trans_eq
      (by rw [← mul_assoc, hsqrt_eq]; ring)
  calc (M * W).rowL2Norm m₀
      ≤ (2 * C₁₀ * Real.sqrt (n * Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm :=
        hvb.trans (mul_le_mul_of_nonneg_right h1 hW_nn)
    _ ≤ (2 * C₁₀ * Real.sqrt (n * Real.log n / p) * ((12 * C₁₀ / C₀) * (P.σ1 / n))) *
          γ ^ t * W.maxRowEuclideanNorm :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (by positivity)) hW_nn).trans_eq
          (by ring)
    _ ≤ ((C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ) * γ ^ t *
          W.maxRowEuclideanNorm := by gcongr
    _ = _ := by rw [pow_succ']; ring

/-- Matrix-Bernstein sampling scaling (`\eqref{eq:bernstein}`) parameterized by `c ≥ 20`. -/
lemma mat_bernstein_bound_of_p_ge {n r : ℕ} (Ω' : Fin n → Fin n → Bool)
    {p γ μ C₁₀ C₀ c Δmax : ℝ} (hn : 2 ≤ n) (hμ : 0 < μ) (hr : 1 ≤ r)
    (hp0 : 0 < p) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    (hc : 20 ≤ c) (hΔ : 0 ≤ Δmax)
    (hpc : c ^ 2 * C₁₀ ^ 2 * (μ * r * Real.log n / n) / γ ^ 2 ≤ p)
    (B C : Matrix (Fin n) (Fin r) ℝ) (mask : Fin n → Bool) (m₀ : Fin n)
    (hbern : Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω' p mask m₀ * C) ≤
      C₁₀ * (Real.sqrt (Real.log n / p) * max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
        (Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm))
    (hB : B.maxRowEuclideanNorm ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))
    (hC : C.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax) :
    Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω' p mask m₀ * C) ≤
      (20 * γ / (9 * c)) * Real.sqrt (n / (μ * r)) * (Real.sqrt (μ * r / n) + Δmax) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hC₀_pos : 0 < C₀ := by linarith
  have hc_pos : 0 < c := by linarith
  have hC₁₀_pos : 0 < C₁₀ := by linarith
  have hB_nn := B.maxRowEuclideanNorm_nonneg; have hC_nn := C.maxRowEuclideanNorm_nonneg
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have h5_le : 1 + 5 * C₁₀ / C₀ ≤ 2 := by
    have : 5 * C₁₀ / C₀ ≤ 1 := (div_le_one hC₀_pos).mpr (by linarith); linarith
  have hB2 : B.maxRowEuclideanNorm ≤ 2 * Real.sqrt (μ * r / n) :=
    hB.trans (mul_le_mul_of_nonneg_right h5_le (Real.sqrt_nonneg _))
  have hmax : max C.maxRowEuclideanNorm B.maxRowEuclideanNorm ≤
      2 * (Real.sqrt (μ * r / n) + Δmax) :=
    max_le (hC.trans (by linarith [Real.sqrt_nonneg (μ * r / n)]))
      (hB2.trans (by linarith [Real.sqrt_nonneg (μ * r / n)]))
  have hmu_r_log : μ * r * Real.log n / (n * p) ≤ γ ^ 2 / (c ^ 2 * C₁₀ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := (div_le_iff₀ (sq_pos_of_pos hγ0)).mp hpc
    calc μ * r * Real.log n * (c ^ 2 * C₁₀ ^ 2)
        = (c ^ 2 * C₁₀ ^ 2 * (μ * r * Real.log n / n)) * n := by field_simp [hn_pos.ne']
      _ ≤ (p * γ ^ 2) * n := mul_le_mul_of_nonneg_right h2 hn_pos.le
      _ = _ := by ring
  have hsqrt_le : Real.sqrt (μ * r * Real.log n / (n * p)) ≤ γ / (c * C₁₀) :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      (by rw [Real.sq_sqrt (by positivity), div_pow, mul_pow]; exact hmu_r_log)
  have hlin_le : μ * r * Real.log n / (n * p) ≤ (1 / 420) * (γ / (c * C₁₀)) := by
    have h420 : 420 ≤ c * C₁₀ := by nlinarith
    calc _ ≤ γ ^ 2 / (c ^ 2 * C₁₀ ^ 2) := hmu_r_log
      _ = (γ / (c * C₁₀)) * (γ / (c * C₁₀)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)) (by positivity)
  have hsqrt_decomp : Real.sqrt (Real.log n / p) =
      Real.sqrt (μ * r * Real.log n / (n * p)) * Real.sqrt (n / (μ * r)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hn_pos.ne', hμ.ne', hr_pos.ne']
  have hlin_decomp : (Real.log n / p) * Real.sqrt (μ * r / n) =
      (μ * r * Real.log n / (n * p)) * Real.sqrt (n / (μ * r)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hμ.ne', hr_pos.ne', hp0.ne']
  have hcoeff_le : 2 * C₁₀ * (Real.sqrt (μ * r * Real.log n / (n * p)) +
      μ * r * Real.log n / (n * p)) ≤ 20 * γ / (9 * c) :=
    calc _ ≤ 2 * C₁₀ * (γ / (c * C₁₀) + (1 / 420) * (γ / (c * C₁₀))) := by gcongr
      _ = (421 / 210) * (γ / c) := by field_simp [hC₁₀_pos.ne', hc_pos.ne']; ring
      _ ≤ (20 / 9) * (γ / c) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  refine hbern.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_left hB2 (by positivity)) hC (by positivity) (by positivity)))
    (by positivity)).trans ?_)
  have hrew : C₁₀ * (Real.sqrt (Real.log n / p) * (2 * (Real.sqrt (μ * r / n) + Δmax)) +
      Real.log n / p * (2 * Real.sqrt (μ * r / n)) * (Real.sqrt (μ * r / n) + Δmax)) =
      (2 * C₁₀ * (Real.sqrt (μ * r * Real.log n / (n * p)) + μ * r * Real.log n / (n * p))) *
        Real.sqrt (n / (μ * r)) * (Real.sqrt (μ * r / n) + Δmax) := by
    rw [show Real.log n / p * (2 * Real.sqrt (μ * r / n)) =
        2 * (Real.log n / p * Real.sqrt (μ * r / n)) by ring, hsqrt_decomp, hlin_decomp]
    ring
  rw [hrew]; gcongr

/-- `\label{lem:bound2}` scaling used in Step 2 ($\widetilde{T}_{2c}$) and Step 3
($\widetilde{B}_3$). -/
lemma bound2_scale_le {n r : ℕ} (P : RMCProblem n r)
    {p γ μ c₅ C₁₀ C₀ W_norm : ℝ} (hn : 2 ≤ n) (hμ1 : 1 ≤ μ) (hp0 : 0 < p) (hγ0 : 0 < γ)
    (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hW : 0 ≤ W_norm)
    (hp_b2 : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
      (Real.log n / n) ≤ p) (t : ℕ) :
    (c₅ * Real.sqrt (n * Real.log n / p)) *
        ((1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) * ((1 + 1 / C₀) * P.σ1)) *
        ((8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) * W_norm ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * W_norm := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos
  have hμ_pos : 0 < μ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hκ_eq : P.σ1 = P.κ * P.σr := by rw [P.κ_def, div_mul_cancel₀ _ hσr_pos.ne']
  have h8_le : 8 * (1 + 5 * C₁₀ / C₀) * (1 + 1 / C₀) ≤ 10 := by
    have h5 : 5 * C₁₀ / C₀ ≤ 1 / 100 := (div_le_iff₀ hC₀_pos).mpr (by linarith)
    have h1 : 1 / C₀ ≤ 1 / 100 := (div_le_iff₀ hC₀_pos).mpr (by linarith)
    calc 8 * (1 + 5 * C₁₀ / C₀) * (1 + 1 / C₀) ≤ 8 * (1 + 1 / 100) * (1 + 1 / 100) := by gcongr
      _ ≤ 10 := by norm_num
  have hsqrt_prod : Real.sqrt (n * Real.log n / p) *
      (Real.sqrt (μ * r / n) * Real.sqrt (μ * r / n)) =
      (μ * r) * Real.sqrt (Real.log n / (n * p)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne', hp0.ne']
  have hp_sqrt : c₅ * C₁₀ * P.κ * μ * r * Real.sqrt (Real.log n / (n * p)) ≤ γ / 20 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hp_div : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
        (Real.log n / n) / p ≤ 1 := (div_le_one hp0).mpr hp_b2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ = (γ / 20) ^ 2 * (400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
            (Real.log n / n) / p) := by field_simp [hn_pos.ne', hp0.ne', hγ0.ne']; ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hp_div
  refine mul_le_mul_of_nonneg_right ?_ hW
  calc _ = (8 * (1 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) * (1 / C₀) * P.σr *
          (c₅ * C₁₀ * P.κ * μ * r * Real.sqrt (Real.log n / (n * p))) *
          ((1 / (P.κ * μ * r)) * γ ^ t) := by
        rw [show (c₅ * Real.sqrt (n * Real.log n / p)) *
            ((1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) * ((1 + 1 / C₀) * P.σ1)) *
            ((8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) =
            (8 * (1 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) * (c₅ * C₁₀ / C₀) * (P.σ1 / (P.κ * μ * r)) *
            (Real.sqrt (n * Real.log n / p) * (Real.sqrt (μ * r / n) * Real.sqrt (μ * r / n))) *
            γ ^ t by ring, hsqrt_prod, hκ_eq]
        field_simp [hC₀_pos.ne', hκ_pos.ne', hσr_pos.ne', hμ_pos.ne', hr_pos.ne']
    _ ≤ 10 * (1 / C₀) * P.σr * (γ / 20) * ((1 / (P.κ * μ * r)) * γ ^ t) := by gcongr
    _ = _ := by rw [pow_succ']; ring

/-- Frobenius commutator bound $\lVert S^{t,m,0}\rVert_{\mathrm{F}}$ under `RMCInductionHyp`
(`\eqref{eq:S_F}`, `main.tex:931`). -/
lemma frobNorm_rmcLooScomm_zero_t_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₁₀ C₀ : ℝ} {t : ℕ}
    (ht1 : 1 ≤ t) (hinc : P.IsIncoherent μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₀ : 8 ≤ C₀)
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) (m : Fin (2 * n + 1)) :
    frobNorm (rmcLooScomm P Ω T p β γ m 0 t) ≤
      (8 * C₁₀ / C₀) * ((P.σr / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t := by
  have hκ_pos := P.κ_pos
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  rw [rmcInductionHyp_def] at hind
  have hE0 := hind.1 0; have hEm := hind.1 m; have hWF := hind.2.2.2 m
  simp only [Nat.add_sub_cancel] at hE0 hEm hWF
  refine (frobNorm_rmcLooScomm_zero_step_le P Ω T hinc.one_le hγ0 hγ1 hC₀ m s hE0 hEm).trans ?_
  refine (mul_le_mul_of_nonneg_left hWF (by positivity)).trans_eq ?_
  field_simp [hκ_pos.ne']; ring

end SharedHelpers

/-! ### 2. Step 1: Spectral Bound on $E^{t,i}$ and $\mathcal{H}_\Omega(L^{t,i} - L^\star)$ -/

section Step1

/-- Step 1 spectral bound on $\mathcal{H}_\Omega(L^{t,i} - L^\star)$ (`\eqref{eq:induct_op}`,
`main.tex:687–698`). -/
lemma step1_centeredObsOp_L_sub_spectralNorm_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ c₄ c₅ C₁₀ C₀ : ℝ} {T_max t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp1_step : 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) (i : Fin (2 * n + 1)) :
    Matrix.spectralNorm (centeredObsOp Ω p (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar)) ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos; have hσ1_pos := P.σ1_pos
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hinc.one_le
  have hC₀_pos : 0 < C₀ := by linarith
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hL_12 := (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind i).1
  have hrank : (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar).rank ≤ 2 * r := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    rw [sub_eq_add_neg]; refine (Matrix.rank_add_le _ _).trans ?_
    rw [Matrix.rank_neg, P.rank_Lstar]
    have hL := rmcLooL_rank_le P.Lstar P.Sstar Ω T p β γ r i s; omega
  have hlow := hgood.lowRank_centeredObsOp_le _ hrank
  have hκ_eq : P.σ1 = P.κ * P.σr := by rw [P.κ_def, div_mul_cancel₀ _ hσr_pos.ne']
  have hscalar : c₅ * Real.sqrt (((2 * r : ℕ) : ℝ) * n * Real.log n / p) *
      ((12 * C₁₀ / C₀) * (P.σ1 / n)) ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hp_div : 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
        (Real.log n / n) / p ≤ 1 := (div_le_one hp0).mpr hp1_step
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul, Nat.cast_two, hκ_eq]
    calc _ = ((1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ) ^ 2 *
            (1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
              (Real.log n / n) / p) := by
          field_simp [hn_pos.ne', hC₀_pos.ne', hp0.ne', hκ_pos.ne', hσr_pos.ne', hγ0.ne',
            hμ_pos.ne', hr_pos.ne']; ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hp_div
  calc Matrix.spectralNorm (centeredObsOp Ω p (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar))
      ≤ (c₅ * Real.sqrt (((2 * r : ℕ) : ℝ) * n * Real.log n / p) *
          ((12 * C₁₀ / C₀) * (P.σ1 / n))) * γ ^ t :=
        (hlow.trans (mul_le_mul_of_nonneg_left hL_12 (by positivity))).trans_eq (by ring)
    _ ≤ ((1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ) * γ ^ t := by gcongr
    _ = _ := by rw [pow_succ']; ring

/-- Step 1 spectral norm bound on $E^{t,i}$ (`main.tex:672–702`). -/
lemma step1_rmcLooE_spectralNorm_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ c₄ c₅ C₁₀ C₀ C_init : ℝ} {T_max t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hα0 : 0 ≤ α)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp1_step : 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hα_up1 : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) (i : Fin (2 * n + 1)) :
    Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hL_μr := (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind i).2
  have hE1 := rmcLooE1_spectralNorm_le P Ω hT hp0 hα0 hinc.one_le hγ0 hC_init hC₀_pos
    hβ_low hβ_up hSstar hα_up1 i t hL_μr
  have hE2 := (spectralNorm_centeredObsOpLOO_le Ω p i _).trans
    (step1_centeredObsOp_L_sub_spectralNorm_le P Ω T hn ht1 hinc hp0 hγ0 hγ1 hc₅ hC₁₀ hC₀ hgood
      hp1_step hind i)
  rw [rmcLooE_def, rmcLooE2_def]
  refine (Matrix.spectralNorm_sub_le _ _).trans ((add_le_add hE2 hE1).trans_eq ?_); ring

end Step1

/-! ### 3. Step 3 Deterministic Bounds ($B_1$, $B_3$, $B_4$) -/

section Step3Bounds

private lemma frobNorm_masked_mul_le {n r : ℕ} (Ssupp : Fin n → Fin n → Bool) {s : ℝ}
    (hs : 0 ≤ s)
    (hrow : ∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ Ssupp i j = true).card : ℝ) ≤ s)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i k : Fin n, Ssupp i k = false → M i k = 0)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm (M * W) ≤ frobNorm M * Real.sqrt (s * r) * W.maxRowEuclideanNorm := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (mul_nonneg (frobNorm_nonneg M)
    (Real.sqrt_nonneg _)) W.maxRowEuclideanNorm_nonneg)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  calc ∑ i : Fin n, ∑ l : Fin r, (M * W) i l ^ 2
      ≤ ∑ i : Fin n, ∑ l : Fin r,
          (∑ k : Fin n, M i k ^ 2) * (∑ k : Fin n, if Ssupp i k then W k l ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ by
          have hmul : (M * W) i l = ∑ k : Fin n, M i k * (if Ssupp i k then W k l else 0) := by
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            cases h : Ssupp i k <;> simp [h, hM i k]
          rw [hmul]
          refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ M i k)
            (fun k ↦ if Ssupp i k then W k l else 0)).trans_eq ?_
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [sq]
    _ ≤ ∑ i : Fin n, ∑ _l : Fin r, (∑ k : Fin n, M i k ^ 2) * (s * W.maxRowEuclideanNorm ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (row_mask_col_sq_le Ssupp hrow W i l)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = _ := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring

private lemma frobNorm_obsProj_L_sub_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₁₀ C₀ : ℝ} {t : ℕ}
    (ht1 : 1 ≤ t) (hinc : P.IsIncoherent μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t)
    (Ssupp : Fin n → Fin n → Bool) {α : ℝ} (hα0 : 0 ≤ α) (hp0 : 0 < p)
    (hrow : ∀ j : Fin n,
      ((Finset.univ.filter fun k : Fin n ↦ Ssupp j k = true).card : ℝ) ≤ 2 * α * p * n)
    (hcol : ∀ k : Fin n,
      ((Finset.univ.filter fun j : Fin n ↦ Ssupp j k = true).card : ℝ) ≤ 2 * α * p * n)
    (m : Fin (2 * n + 1)) :
    frobNorm (obsProj Ssupp
        (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t)) ≤
      Real.sqrt (2 * α * p * n) * (25 * (C₁₀ / C₀) * ((P.σr / (μ * r)) * Real.sqrt (μ * r / n)) *
        γ ^ t * ((1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos; have hσ1_pos := P.σ1_pos
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hinc.one_le
  have hC₀_pos : 0 < C₀ := by linarith
  have hκ_eq : P.σ1 = P.κ * P.σr := by rw [P.κ_def, div_mul_cancel₀ _ hσr_pos.ne']
  have hs_nn : 0 ≤ 2 * α * p * n := by positivity
  let R1 := (C₁₀ / C₀) * ((P.σr / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t
  let F1 := (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n)
  have hterm (A B : Matrix (Fin n) (Fin r) ℝ) {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
      (hle : min (frobNorm A ^ 2 * B.maxRowEuclideanNorm ^ 2)
        (A.maxRowEuclideanNorm ^ 2 * frobNorm B ^ 2) ≤ cA ^ 2 * cB ^ 2) :
      frobNorm (obsProj Ssupp (A * Bᵀ)) ≤ Real.sqrt (2 * α * p * n) * (cA * cB) := by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hs_nn]
    exact (frobenius_mask_outer_sq_le Ssupp hs_nn hrow hcol A B).trans
      (mul_le_mul_of_nonneg_left hle hs_nn)
  have hind' := hind; rw [rmcInductionHyp_def] at hind'
  have hDm := (frobNorm_rmcLooDU_le P Ω T p β γ m 0 t).trans (hind'.2.2.1 m 0)
  have hD0 := (frobNorm_rmcLooDV_le P Ω T p β γ 0 m t).trans (hind'.2.2.1 0 m)
  have hσm := spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind m
  have hσ0 := spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind 0
  have hVm := (maxRowEuclideanNorm_rmcLooV_le_rmcLooF P Ω T p β γ m t).trans
    (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind m)
  have hU0 := (maxRowEuclideanNorm_rmcLooU_le_rmcLooF P Ω T p β γ 0 t).trans
    (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind 0)
  have hScomm := frobNorm_rmcLooScomm_zero_t_le P Ω T ht1 hinc hγ0 hγ1 (by linarith) hind m
  have hDσ_eq : (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t *
      ((1 + 1 / C₀) * P.σ1) = (8 * (1 + 1 / C₀)) * R1 := by
    dsimp only [R1]; rw [hκ_eq]; field_simp [hκ_pos.ne']
  have hS_eq : (8 * C₁₀ / C₀) * ((P.σr / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t = 8 * R1 := by
    dsimp only [R1]; ring
  have hT1 := hterm _ _ (by positivity : 0 ≤ (8 * (1 + 1 / C₀)) * R1) (by positivity : 0 ≤ F1)
    ((min_le_left _ _).trans (mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg _) (hDσ_eq ▸
      (frobNorm_mul_le_mul_spectralNorm _ _).trans
        (mul_le_mul hDm hσm (Matrix.spectralNorm_nonneg _) (by positivity))) 2)
      (pow_le_pow_left₀ (Matrix.maxRowEuclideanNorm_nonneg _) hVm 2) (sq_nonneg _) (sq_nonneg _)))
  have hT2 := hterm _ _ (by positivity : 0 ≤ 8 * R1) (by positivity : 0 ≤ F1)
    ((min_le_left _ _).trans (mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg _)
      ((frobNorm_mul_le_spectralNorm_mul _ _).trans ((mul_le_mul
        (spectralNorm_rmcLooU_le_one P Ω T p β γ 0 t) (hScomm.trans_eq hS_eq) (frobNorm_nonneg _)
        zero_le_one).trans_eq (one_mul _))) 2)
      (pow_le_pow_left₀ (Matrix.maxRowEuclideanNorm_nonneg _) hVm 2) (sq_nonneg _) (sq_nonneg _)))
  have hT3 := hterm (rmcLooU P Ω T p β γ 0 t * Matrix.diagonal (rmcLooσ P Ω T p β γ 0 t))
    (rmcLooDV P Ω T p β γ 0 m t) (by positivity : 0 ≤ F1 * ((1 + 1 / C₀) * P.σ1))
    (by positivity : 0 ≤ (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    ((min_le_right _ _).trans (mul_le_mul (pow_le_pow_left₀ (Matrix.maxRowEuclideanNorm_nonneg _)
      ((maxRowEuclideanNorm_mul_le _ _).trans
        (mul_le_mul hU0 hσ0 (Matrix.spectralNorm_nonneg _) (by positivity))) 2)
      (pow_le_pow_left₀ (frobNorm_nonneg _) hD0 2) (sq_nonneg _) (sq_nonneg _)))
  have hT3' : frobNorm (obsProj Ssupp (rmcLooU P Ω T p β γ 0 t *
      Matrix.diagonal (rmcLooσ P Ω T p β γ 0 t) * (rmcLooDV P Ω T p β γ 0 m t)ᵀ)) ≤
      Real.sqrt (2 * α * p * n) * ((8 * (1 + 1 / C₀)) * R1 * F1) :=
    hT3.trans_eq (by dsimp only [R1, F1]; rw [hκ_eq]; field_simp [hκ_pos.ne'])
  rw [(rmcLooL_sub_decomp P Ω T p β γ m 0 t ht1).1, obsProj_sub, obsProj_add]
  have hc25 : 8 * (1 + 1 / C₀) + 8 + 8 * (1 + 1 / C₀) ≤ 25 := by
    have : 1 / C₀ ≤ 1 / 16 := (div_le_iff₀ hC₀_pos).mpr (by linarith); linarith
  have hsum : _ + _ + _ ≤
      Real.sqrt (2 * α * p * n) * ((8 * (1 + 1 / C₀) + 8 + 8 * (1 + 1 / C₀)) * (R1 * F1)) :=
    (add_le_add (add_le_add hT1 hT2) hT3').trans_eq (by dsimp only [R1, F1]; ring)
  refine (frobNorm_sub_le _ _).trans ((add_le_add (frobNorm_add_le _ _) le_rfl).trans
    (hsum.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc25
      (by dsimp only [R1, F1]; positivity)) (Real.sqrt_nonneg _)).trans_eq
        (by dsimp only [R1, F1]; ring))))

/-- Step 3 outlier difference bound $B_1$ (`main.tex:889–944`) for both `V^{t+1,m}` and
`U^{t+1,m}`. -/
lemma step3_B1_frob_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ C₁₀ C₀ C_init Δmax : ℝ} {t : ℕ}
    (ht1 : 1 ≤ t) (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hα0 : 0 ≤ α)
    (hγ0 : 0 < γ) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hγ1 : γ ≤ 1) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p) (hΔ : 0 ≤ Δmax)
    (hα_up2 : α ≤ (1 / (P.κ * μ * (r : ℝ) * Real.sqrt r)) * (γ / (2000 * K)))
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) (m : Fin (2 * n + 1))
    (hVm : (rmcLooV P Ω T p β γ m (t + 1)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax)
    (hUm : (rmcLooU P Ω T p β γ m (t + 1)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax) :
    let Sdiff := obsProjLOO Ω m
      (rmcLooS P.Lstar P.Sstar Ω T p β γ r m t - rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t)
    frobNorm (p⁻¹ • (Sdiff * rmcLooV P Ω T p β γ m (t + 1))) ≤
        (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) ∧
      frobNorm (p⁻¹ • (Sdiffᵀ * rmcLooU P Ω T p β γ m (t + 1))) ≤
        (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) := by
  intro Sdiff
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hμ1 := hinc.one_le; have hμ_pos : 0 < μ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hK_pos := hT.hK; have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos; have hσ1_pos := P.σ1_pos
  let Ssupp : Fin n → Fin n → Bool := fun j k ↦ decide (obsProj Ω P.Sstar j k ≠ 0)
  have hS_sp := hSstar; rw [isOutlierSparse_def, isRowColSparse_def] at hS_sp
  have hrow : ∀ j : Fin n,
      ((Finset.univ.filter fun k : Fin n ↦ Ssupp j k = true).card : ℝ) ≤ 2 * α * p * n :=
    fun j ↦ by simpa [Ssupp] using hS_sp.1 j
  have hcol : ∀ k : Fin n,
      ((Finset.univ.filter fun j : Fin n ↦ Ssupp j k = true).card : ℝ) ≤ 2 * α * p * n :=
    fun k ↦ by simpa [Ssupp] using hS_sp.2 k
  obtain ⟨hsupp_m, -⟩ := outlier_threshold_support_and_bound P Ω hT hμ_pos hγ0 hC_init hβ_low hβ_up
    m t (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind m).2
  obtain ⟨hsupp_0, -⟩ := outlier_threshold_support_and_bound P Ω hT hμ_pos hγ0 hC_init hβ_low hβ_up
    0 t (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind 0).2
  have hLoo_cases (j k : Fin n) : (∀ M, obsProjLOO Ω m M j k = 0) ∨
      (∀ M, obsProjLOO Ω m M j k = M j k ∧ obsProj Ω M j k = M j k) := by
    rcases looIdx_cases m with rfl | ⟨m₀, rfl⟩ | ⟨m₀, rfl⟩
    · by_cases h : Ω j k <;> [right; left] <;> intro M <;> simp [h]
    · by_cases hj : j = m₀
      · left; intro M; simp [hj]
      · by_cases h : Ω j k <;> [right; left] <;> intro M <;> simp [hj, h]
    · by_cases hk : k = m₀
      · left; intro M; simp [hk]
      · by_cases h : Ω j k <;> [right; left] <;> intro M <;> simp [hk, h]
  have hmask_zero : ∀ j k : Fin n, Ssupp j k = false → Sdiff j k = 0 := by
    intro j k hj
    have h0 : obsProj Ω P.Sstar j k = 0 := by simpa [Ssupp] using hj
    rcases hLoo_cases j k with hz | heq
    · exact hz _
    · have hm0 : obsProjLOO Ω m P.Sstar j k = 0 := by rw [(heq P.Sstar).1, ← (heq P.Sstar).2, h0]
      have hSm : rmcLooS P.Lstar P.Sstar Ω T p β γ r m t j k = 0 :=
        by_contra fun hne ↦ absurd hm0 (hsupp_m j k hne)
      have hS0 : rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t j k = 0 :=
        by_contra fun hne ↦ absurd h0 (by simpa using hsupp_0 j k hne)
      dsimp only [Sdiff]; rw [(heq _).1, Matrix.sub_apply, hSm, hS0, sub_zero]
  have hξ_pos := rmcThresholdParam_pos (lt_of_lt_of_le (by positivity) hβ_low) hγ0 t
  let Ldiff := rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t
  have hS_frob : frobNorm Sdiff ≤ K * frobNorm (obsProj Ssupp Ldiff) := by
    rw [← abs_of_pos hK_pos, ← frobNorm_smul]
    refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
    rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [← sq_abs (Sdiff j k), ← sq_abs ((K • obsProj Ssupp Ldiff) j k)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hK_pos]
    by_cases hs : Ssupp j k = false
    · rw [hmask_zero j k hs, abs_zero]; positivity
    · have hs_t : Ssupp j k = true := Bool.eq_true_of_not_eq_false hs
      rcases hLoo_cases j k with hz | heq
      · rw [show Sdiff j k = 0 from hz _, abs_zero]; positivity
      · have hact_m := (heq (P.Lstar + P.Sstar - rmcLooL P.Lstar P.Sstar Ω T p β γ r m t)).1
        have hact_0 : obsProjLOO Ω 0 (P.Lstar + P.Sstar -
            rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t) j k =
            (P.Lstar + P.Sstar - rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t) j k := by
          rw [obsProjLOO_zero]; exact (heq _).2
        dsimp only [Sdiff, Ldiff]
        rw [(heq _).1, Matrix.sub_apply, rmcLooS_def, rmcLooS_def, matThreshold_apply,
          matThreshold_apply, hact_m, hact_0]
        simp only [obsProj_apply, hs_t, ↓reduceIte]
        refine (hT.lipschitz hξ_pos _ _).trans_eq (congrArg (K * ·) ?_)
        simp only [Matrix.sub_apply, Matrix.add_apply]; rw [abs_sub_comm]; congr 1; ring
  let B0 := K * (Real.sqrt (2 * α * p * n) * (25 * (C₁₀ / C₀) * ((P.σr / (μ * r)) *
    Real.sqrt (μ * r / n)) * γ ^ t * ((1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))))
  have hS_bound : frobNorm Sdiff ≤ B0 := hS_frob.trans (mul_le_mul_of_nonneg_left
    (frobNorm_obsProj_L_sub_le P Ω T ht1 hinc hγ0 hγ1 hC₁₀ hC₀ hind Ssupp hα0 hp0 hrow hcol m)
    hK_pos.le)
  have hcoeff : p⁻¹ * B0 * Real.sqrt (2 * α * p * n * r) ≤
      (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) := by
    have hsqrt2 : Real.sqrt (2 * α * p * n) * Real.sqrt (2 * α * p * n * r) =
        2 * α * p * n * Real.sqrt r := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt hr_pos.le]; ring
    have h5_le : 1 + 5 * C₁₀ / C₀ ≤ 2 := by
      have : 5 * C₁₀ / C₀ ≤ 1 := (div_le_one hC₀_pos).mpr (by linarith); linarith
    have hmu_sq : Real.sqrt (μ * r / n) * Real.sqrt (μ * r / n) = μ * r / n := by
      rw [← sq, Real.sq_sqrt (by positivity)]
    have hKα : K * P.κ * μ * r * Real.sqrt r * α ≤ γ / 2000 :=
      calc _ ≤ K * P.κ * μ * r * Real.sqrt r *
              ((1 / (P.κ * μ * (r : ℝ) * Real.sqrt r)) * (γ / (2000 * K))) := by gcongr
        _ = γ / 2000 := by
            field_simp [hK_pos.ne', hκ_pos.ne', hμ_pos.ne', hr_pos.ne',
              (Real.sqrt_pos.mpr hr_pos).ne']
    calc p⁻¹ * B0 * Real.sqrt (2 * α * p * n * r)
        = (50 * (1 + 5 * C₁₀ / C₀)) * (K * P.κ * μ * r * Real.sqrt r * α) *
            (C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ t := by
          calc _ = 25 * (1 + 5 * C₁₀ / C₀) * K * (p⁻¹ * (Real.sqrt (2 * α * p * n) *
                    Real.sqrt (2 * α * p * n * r))) * (Real.sqrt (μ * r / n) *
                    Real.sqrt (μ * r / n)) * (C₁₀ / C₀) * (P.σr / (μ * r)) * γ ^ t := by
                dsimp only [B0]; ring
            _ = _ := by
                rw [hsqrt2, hmu_sq]
                field_simp [hp0.ne', hn_pos.ne', hκ_pos.ne', hμ_pos.ne', hr_pos.ne']; ring
      _ ≤ (50 * 2) * (γ / 2000) * (C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ t := by gcongr
      _ = _ := by rw [pow_succ']; ring
  have hfin (M : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) (Fin r) ℝ) (hM : frobNorm M ≤ B0)
      (hMW : frobNorm (M * W) ≤ frobNorm M * Real.sqrt (2 * α * p * n * r) * W.maxRowEuclideanNorm)
      (hW : W.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax) :
      frobNorm (p⁻¹ • (M * W)) ≤
        (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) := by
    have hW_nn := W.maxRowEuclideanNorm_nonneg
    rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hp0)]
    calc p⁻¹ * frobNorm (M * W)
        ≤ p⁻¹ * (frobNorm M * Real.sqrt (2 * α * p * n * r) * W.maxRowEuclideanNorm) := by gcongr
      _ ≤ (p⁻¹ * B0 * Real.sqrt (2 * α * p * n * r)) * (Real.sqrt (μ * r / n) + Δmax) := by
          calc _ ≤ p⁻¹ * (B0 * Real.sqrt (2 * α * p * n * r) * (Real.sqrt (μ * r / n) + Δmax)) := by
                gcongr
            _ = _ := by ring
      _ ≤ _ := by gcongr
  refine ⟨hfin Sdiff _ hS_bound (frobNorm_masked_mul_le Ssupp (by positivity) hrow Sdiff
    hmask_zero _) hVm, hfin Sdiffᵀ _ (by rwa [frobNorm_transpose])
    (frobNorm_masked_mul_le (fun k j ↦ Ssupp j k) (by positivity) hcol Sdiffᵀ
      (fun k j hk ↦ hmask_zero j k hk) _) hUm⟩

/-- Abstract Step 3 $B_3 = \widetilde{B}_1 + \widetilde{B}_2 + \widetilde{B}_3$ bound
(`main.tex:960–1040`). -/
lemma step3_B3_abstract {n r : ℕ} (P : RMCProblem n r) (Ω' : Fin n → Fin n → Bool)
    {p γ μ c₅ C₁₀ C₀ Δmax Dmax : ℝ} {t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc₅ : 0 < c₅)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hΔ : 0 ≤ Δmax) (hD : 0 ≤ Dmax)
    (hp_b2 : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp3 : 640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) ≤ p)
    (hdeg : ∀ j : Fin n, ((Finset.univ.filter fun k : Fin n ↦ Ω' j k = true).card : ℝ) ≤ 2 * p * n)
    (D₁ D₂ W_m W1_m Z₀ : Matrix (Fin n) (Fin r) ℝ) (σ_m σ₀ : Fin r → ℝ)
    (S_m0 : Matrix (Fin r) (Fin r) ℝ) (D_Wm D1_Wm W_j W1_j : Fin n → Matrix (Fin n) (Fin r) ℝ)
    (G_j G1_j : Fin n → Matrix (Fin r) (Fin r) ℝ)
    (hW_split : ∀ j, W_m = D_Wm j + W_j j * G_j j)
    (hW1_split : ∀ j, W1_m = D1_Wm j + W1_j j * G1_j j)
    (hG : ∀ j, Matrix.spectralNorm (G_j j) ≤ 1) (hG1 : ∀ j, Matrix.spectralNorm (G1_j j) ≤ 1)
    (hbern : ∀ j, Matrix.spectralNorm ((W_j j)ᵀ * rowCenteredDiag Ω' p (fun _ ↦ true) j * W1_j j) ≤
      C₁₀ * (Real.sqrt (Real.log n / p) * max (W1_j j).maxRowEuclideanNorm
        (W_j j).maxRowEuclideanNorm + (Real.log n / p) * (W_j j).maxRowEuclideanNorm *
          (W1_j j).maxRowEuclideanNorm))
    (hH1 : Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p))
    (hDW : ∀ j, frobNorm (D_Wm j) ≤
      (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hD1W : ∀ j, frobNorm (D1_Wm j) ≤ Dmax)
    (hWj : ∀ j, (W_j j).maxRowEuclideanNorm ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))
    (hW1j : ∀ j, (W1_j j).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax)
    (hD₁ : frobNorm D₁ ≤ (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hD₂ : frobNorm D₂ ≤ (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hσm : Matrix.spectralNorm (Matrix.diagonal σ_m) ≤ (1 + 1 / C₀) * P.σ1)
    (hσ0 : Matrix.spectralNorm (Matrix.diagonal σ₀) ≤ (1 + 1 / C₀) * P.σ1)
    (hSm0 : frobNorm S_m0 ≤ (8 * C₁₀ / C₀) * ((P.σr / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hZ0_sp : Matrix.spectralNorm Z₀ ≤ 1)
    (hZ0_row : Z₀.maxRowEuclideanNorm ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))
    (hW1m : W1_m.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax) :
    frobNorm (centeredObsOp Ω' p
      (D₁ * Matrix.diagonal σ_m * W_mᵀ + Z₀ * S_m0 * W_mᵀ - Z₀ * Matrix.diagonal σ₀ * D₂ᵀ) *
        W1_m) ≤
      (C₁₀ / (10 * C₀) + 1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
        (Real.sqrt (μ * r / n) + Δmax) + (P.σr / 16) * Dmax := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hμ1 := hinc.one_le; have hμ_pos : 0 < μ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos; have hσ1_pos := P.σ1_pos
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hκ_eq : P.σ1 = P.κ * P.σr := by rw [P.κ_def, div_mul_cancel₀ _ hσr_pos.ne']
  have hsq_nn : Real.sqrt (μ * r * n) = n * Real.sqrt (μ * r / n) := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']
  let S0 := Real.sqrt (μ * r / n) + Δmax
  let D0 := (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t
  let Rmax := (γ / (180 * P.κ)) * Real.sqrt (n / (μ * r)) * S0 + 5 * Real.sqrt (μ * r * n) * Dmax
  have hRmax : ∀ j : Fin n,
      Matrix.spectralNorm (W_mᵀ * rowCenteredDiag Ω' p (fun _ ↦ true) j * W1_m) ≤ Rmax := by
    intro j; let Hj := rowCenteredDiag Ω' p (fun _ ↦ true) j
    have hsplit : W_mᵀ * Hj * W1_m =
        (D_Wm j)ᵀ * Hj * D1_Wm j + (G_j j)ᵀ * ((W_j j)ᵀ * Hj * D1_Wm j) +
        (((D_Wm j)ᵀ * Hj * W1_j j) * G1_j j + (G_j j)ᵀ * ((W_j j)ᵀ * Hj * W1_j j) * G1_j j) := by
      conv_lhs => rw [hW_split j, hW1_split j, Matrix.transpose_add, Matrix.transpose_mul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have hκμr : 1 ≤ P.κ * μ * r := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le P.one_le_κ hμ1) (Nat.one_le_cast.mpr P.hr_pos)
    have h1 : Matrix.spectralNorm ((D_Wm j)ᵀ * Hj * D1_Wm j) ≤ Real.sqrt (μ * r * n) * Dmax := by
      have ha : 24 * C₁₀ / C₀ ≤ 1 := (div_le_one hC₀_pos).mpr (by linarith)
      have hb : 1 / (P.κ * μ * r) ≤ 1 := div_le_one_of_le₀ hκμr (by positivity)
      have hc : γ ^ t ≤ 1 := pow_le_one₀ hγ0.le hγ1
      refine (degree_weighted_outer_spectralNorm_le Ω' hp0 hp1 j (hdeg j) _ _).trans ?_
      calc _ ≤ 3 * n * D0 * Dmax := mul_le_mul (mul_le_mul_of_nonneg_left
            ((maxRowEuclideanNorm_le_frobNorm _).trans (hDW j)) (by positivity))
            ((maxRowEuclideanNorm_le_frobNorm _).trans (hD1W j))
            (Matrix.maxRowEuclideanNorm_nonneg _) (by positivity)
        _ = ((24 * C₁₀ / C₀) * (1 / (P.κ * μ * r)) * γ ^ t) * (n * Real.sqrt (μ * r / n)) *
              Dmax := by dsimp only [D0]; ring
        _ ≤ (1 * 1 * 1) * (n * Real.sqrt (μ * r / n)) * Dmax := by gcongr
        _ = _ := by simp only [one_mul, hsq_nn]
    have h2 : Matrix.spectralNorm ((G_j j)ᵀ * ((W_j j)ᵀ * Hj * D1_Wm j)) ≤
        4 * Real.sqrt (μ * r * n) * Dmax := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
      have h5 : 3 * (1 + 5 * C₁₀ / C₀) ≤ 4 := by
        have : 5 * C₁₀ / C₀ ≤ 1 / 100 := (div_le_iff₀ hC₀_pos).mpr (by linarith); linarith
      calc _ ≤ 1 * (3 * n * ((1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n)) * Dmax) :=
            mul_le_mul (hG j) ((degree_weighted_outer_spectralNorm_le Ω' hp0 hp1 j (hdeg j)
              _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hWj j) (by positivity))
              ((maxRowEuclideanNorm_le_frobNorm _).trans (hD1W j))
              (Matrix.maxRowEuclideanNorm_nonneg _) (by positivity)))
              (Matrix.spectralNorm_nonneg _) zero_le_one
        _ = (3 * (1 + 5 * C₁₀ / C₀)) * (n * Real.sqrt (μ * r / n)) * Dmax := by ring
        _ ≤ 4 * (n * Real.sqrt (μ * r / n)) * Dmax := by gcongr
        _ = _ := by rw [hsq_nn]
    have h3 : Matrix.spectralNorm (((D_Wm j)ᵀ * Hj * W1_j j) * G1_j j) ≤
        (γ / (360 * P.κ)) * Real.sqrt (n / (μ * r)) * S0 := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      refine (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) (hG1 j)).trans ?_
      refine (degree_weighted_outer_spectralNorm_le Ω' hp0 hp1 j (hdeg j) _ _).trans ?_
      have hc : 24 * C₁₀ / C₀ ≤ 1 / 360 := by rw [div_le_div_iff₀ hC₀_pos (by norm_num)]; linarith
      have hgt : γ ^ t ≤ γ := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1; rw [pow_succ']
        exact mul_le_of_le_one_right hγ0.le (pow_le_one₀ hγ0.le hγ1)
      have hsq_id : n * Real.sqrt (μ * r / n) / (μ * r) = Real.sqrt (n / (μ * r)) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hn_pos.ne', hμ_pos.ne', hr_pos.ne']
      calc _ ≤ 3 * n * D0 * S0 := mul_le_mul (mul_le_mul_of_nonneg_left
            ((maxRowEuclideanNorm_le_frobNorm _).trans (hDW j)) (by positivity))
            (hW1j j) (Matrix.maxRowEuclideanNorm_nonneg _) (by positivity)
        _ = ((24 * C₁₀ / C₀) * γ ^ t) / P.κ * (n * Real.sqrt (μ * r / n) / (μ * r)) * S0 := by
            dsimp only [D0]; field_simp [hκ_pos.ne', hμ_pos.ne', hr_pos.ne']; ring
        _ ≤ ((1 / 360) * γ) / P.κ * Real.sqrt (n / (μ * r)) * S0 := by rw [hsq_id]; gcongr
        _ = _ := by ring
    have h4 : Matrix.spectralNorm ((G_j j)ᵀ * ((W_j j)ᵀ * Hj * W1_j j) * G1_j j) ≤
        (γ / (360 * P.κ)) * Real.sqrt (n / (μ * r)) * S0 := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      refine (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) (hG1 j)).trans ?_
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
      refine (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _) (hG j)).trans ?_
      have hpc : (800 * P.κ) ^ 2 * C₁₀ ^ 2 * (μ * r * Real.log n / n) / γ ^ 2 ≤ p := by
        simpa [show (800 * P.κ) ^ 2 * C₁₀ ^ 2 * (μ * r * Real.log n / n) / γ ^ 2 =
          640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) by ring] using hp3
      have heq : 20 * γ / (9 * (800 * P.κ)) = γ / (360 * P.κ) := by
        field_simp [hκ_pos.ne']; norm_num
      dsimp only [Hj, S0]; rw [← heq]
      exact mat_bernstein_bound_of_p_ge Ω' hn hμ_pos P.hr_pos hp0 hγ0 hγ1 hC₁₀ hC₀
        (by linarith [P.one_le_κ]) hΔ hpc (W_j j) (W1_j j) (fun _ ↦ true) j (hbern j) (hWj j)
        (hW1j j)
    rw [hsplit]
    exact (Matrix.spectralNorm_add_le _ _).trans ((add_le_add (Matrix.spectralNorm_add_le _ _)
      (Matrix.spectralNorm_add_le _ _)).trans ((add_le_add (add_le_add h1 h2)
      (add_le_add h3 h4)).trans_eq (by dsimp only [Rmax]; ring)))
  let A_bnd := (1 + 1 / C₀) * (8 * C₁₀ / C₀) * ((P.σr / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t
  have hmain (A : Matrix (Fin n) (Fin r) ℝ) (hA : frobNorm A ≤ A_bnd) :
      frobNorm (centeredObsOp Ω' p (A * W_mᵀ) * W1_m) ≤
        (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * S0 +
          (P.σr / 32) * Dmax := by
    refine (frobenius_centeredObs_outer_le Ω' p A W_m W1_m (by positivity) hRmax).trans ?_
    refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans ?_; rw [mul_add]
    have h9_le : 8 * (1 + 1 / C₀) / 180 ≤ 1 / 20 := by
      have : 1 / C₀ ≤ 1 / 8 := (div_le_iff₀ hC₀_pos).mpr (by linarith); linarith
    have h40_le : 40 * (1 + 1 / C₀) * C₁₀ / C₀ ≤ 1 / 32 := by
      have h1 : 1 + 1 / C₀ ≤ 2 := by
        have : 1 / C₀ ≤ 1 := (div_le_one hC₀_pos).mpr (by linarith); linarith
      rw [div_le_iff₀ hC₀_pos]; nlinarith
    have hsqrt_id : Real.sqrt (μ * r / n) * Real.sqrt (n / (μ * r)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show μ * r / n * (n / (μ * r)) = 1 by field_simp [hn_pos.ne', hμ_pos.ne', hr_pos.ne'],
        Real.sqrt_one]
    have hsqrt_mul : Real.sqrt (μ * r / n) * Real.sqrt (μ * r * n) = μ * r := by
      rw [← Real.sqrt_mul (by positivity),
        show μ * r / n * (μ * r * n) = (μ * r) ^ 2 by field_simp [hn_pos.ne'],
        Real.sqrt_sq (by positivity)]
    have hγt : γ ^ t ≤ 1 := pow_le_one₀ hγ0.le hγ1
    have hpart1 : A_bnd * ((γ / (180 * P.κ)) * Real.sqrt (n / (μ * r)) * S0) ≤
        (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * S0 :=
      calc _ = (8 * (1 + 1 / C₀) / 180) * (C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * P.σr) *
              γ ^ (t + 1) * S0 := by
            rw [pow_succ']
            calc _ = (8 * (1 + 1 / C₀) / 180) * (C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * P.σr) *
                  (γ ^ t * γ) * (Real.sqrt (μ * r / n) * Real.sqrt (n / (μ * r))) * S0 := by
                    dsimp only [A_bnd]; ring
              _ = _ := by rw [hsqrt_id]; ring
        _ ≤ (1 / 20) * (C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * S0 := by gcongr
        _ = _ := by ring
    have hpart2 : A_bnd * (5 * Real.sqrt (μ * r * n) * Dmax) ≤ (P.σr / 32) * Dmax :=
      calc _ = (40 * (1 + 1 / C₀) * C₁₀ / C₀) * γ ^ t * P.σr * Dmax := by
            calc _ = (40 * (1 + 1 / C₀) * C₁₀ / C₀) * (P.σr / (μ * r)) *
                  (Real.sqrt (μ * r / n) * Real.sqrt (μ * r * n)) * γ ^ t * Dmax := by
                    dsimp only [A_bnd]; ring
              _ = _ := by rw [hsqrt_mul]; field_simp [hμ_pos.ne', hr_pos.ne']
        _ ≤ (1 / 32) * 1 * P.σr * Dmax := by gcongr
        _ = _ := by ring
    exact add_le_add hpart1 hpart2
  have hA1 : frobNorm (D₁ * Matrix.diagonal σ_m) ≤ A_bnd :=
    (frobNorm_mul_le_mul_spectralNorm _ _).trans ((mul_le_mul hD₁ hσm (Matrix.spectralNorm_nonneg _)
      (by positivity)).trans_eq (by dsimp only [A_bnd]; rw [hκ_eq]; field_simp [hκ_pos.ne']))
  have hA2 : frobNorm (Z₀ * S_m0) ≤ A_bnd := by
    have h1 : 1 ≤ 1 + 1 / C₀ := by linarith [one_div_nonneg.mpr hC₀_pos.le]
    calc _ ≤ Matrix.spectralNorm Z₀ * frobNorm S_m0 := frobNorm_mul_le_spectralNorm_mul _ _
      _ ≤ 1 * ((8 * C₁₀ / C₀) * ((P.σr / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) :=
          mul_le_mul hZ0_sp hSm0 (frobNorm_nonneg _) zero_le_one
      _ ≤ _ := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
          (by dsimp only [A_bnd]; ring)
  have hB3 : frobNorm (centeredObsOp Ω' p ((Z₀ * Matrix.diagonal σ₀) * D₂ᵀ) * W1_m) ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * S0 := by
    refine (frob_centeredObs_outer_bound2_le Ω' p (Z₀ * Matrix.diagonal σ₀) D₂ W1_m).trans ?_
    have hZσ := (maxRowEuclideanNorm_mul_le _ _).trans
      (mul_le_mul hZ0_row hσ0 (Matrix.spectralNorm_nonneg _) (by positivity))
    exact (mul_le_mul (mul_le_mul (mul_le_mul hH1 hZσ (Matrix.maxRowEuclideanNorm_nonneg _)
      (by positivity)) hD₂ (frobNorm_nonneg _) (by positivity)) hW1m
      (Matrix.maxRowEuclideanNorm_nonneg _) (by positivity)).trans
      (bound2_scale_le P hn hμ1 hp0 hγ0 hc₅ hC₁₀ hC₀ (by positivity) hp_b2 t)
  rw [centeredObsOp_sub, centeredObsOp_add, Matrix.sub_mul, Matrix.add_mul]
  exact (frobNorm_sub_le _ _).trans ((add_le_add (frobNorm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (hmain _ hA1) (hmain _ hA2)) hB3).trans_eq (by ring)))

private lemma frobNorm_sub_zeroRowCol_rowLOO_mul {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (m₀ : Fin n) (W : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm ((M - zeroRowCol (rowLOO m₀) M) * W) = (M * W).rowL2Norm m₀ := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) ((M * W).rowL2Norm_nonneg m₀)).mp ?_
  rw [frobNorm_sq_eq_sum_rowL2Norm_sq, Finset.sum_eq_single m₀]
  · have heq : ((M - zeroRowCol (rowLOO m₀) M) * W) m₀ = (M * W) m₀ := by
      ext l; simp [Matrix.mul_apply]
    rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def, heq]
  · intro j _ hjm
    have h0 : ((M - zeroRowCol (rowLOO m₀) M) * W).rowL2Norm j = 0 := by
      rw [Matrix.rowL2Norm_eq_zero_iff]; ext l; simp [Matrix.mul_apply, hjm]
    rw [h0, zero_pow two_ne_zero]
  · intro h; exact absurd (Finset.mem_univ m₀) h

private lemma frobNorm_sub_zeroRowCol_colLOO_mul_le {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (m₀ : Fin n) (W : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm ((M - zeroRowCol (colLOO m₀) M) * W) ≤
      Matrix.spectralNorm M * W.maxRowEuclideanNorm := by
  let W₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun k l ↦ if k = m₀ then W m₀ l else 0
  have heq : (M - zeroRowCol (colLOO m₀) M) * W = M * W₀ := by
    ext j l; rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = m₀ <;> simp [W₀, hk]
  have hW₀ : frobNorm W₀ = W.rowL2Norm m₀ := by
    refine (sq_eq_sq₀ (frobNorm_nonneg W₀) (W.rowL2Norm_nonneg m₀)).mp ?_
    rw [frobNorm_sq_eq_sum_sq, W.rowL2Norm_sq, Finset.sum_eq_single m₀]
    · simp [W₀]
    · intro k _ hkm; simp [W₀, hkm]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [heq]
  exact (frobNorm_mul_le_spectralNorm_mul M W₀).trans
    (mul_le_mul_of_nonneg_left (hW₀ ▸ W.rowL2Norm_le_maxRowEuclideanNorm m₀)
      (Matrix.spectralNorm_nonneg M))

/-- Combined Step 3 $B_4$ leave-one-out centered observation difference bound (`main.tex:1042–1056`)
for both `V^{t+1,m}` and `U^{t+1,m}`. -/
lemma step3_B4_frob_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ c₄ c₅ C₁₀ C₀ Δmax : ℝ}
    {T_max t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht : t < T_max) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc₅ : 0 < c₅)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hΔ : 0 ≤ Δmax)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp1_step : 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp2 : 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) ≤ p)
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) (m : Fin (2 * n + 1))
    (hVm : (rmcLooV P Ω T p β γ m (t + 1)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax)
    (hUm : (rmcLooU P Ω T p β γ m (t + 1)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax) :
    let Hdiff := centeredObsOp Ω p (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar) -
      centeredObsOpLOO Ω p m (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar)
    frobNorm (Hdiff * rmcLooV P Ω T p β γ m (t + 1)) +
        frobNorm (Hdiffᵀ * rmcLooU P Ω T p β γ m (t + 1)) ≤
      (C₁₀ / (20 * C₀) + 1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
        (Real.sqrt (μ * r / n) + Δmax) := by
  intro Hdiff
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos; have hμ1 := hinc.one_le
  have hμ_pos : 0 < μ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hsp := step1_centeredObsOp_L_sub_spectralNorm_le P Ω T hn ht1 hinc hp0 hγ0 hγ1 hc₅ hC₁₀ hC₀
    hgood hp1_step hind m
  have hLm := (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind m).1
  rcases looIdx_cases m with rfl | ⟨m₀, rfl⟩ | ⟨m₀, rfl⟩
  · have hz : Hdiff = 0 := by simp [Hdiff]
    simp only [hz, Matrix.transpose_zero, Matrix.zero_mul, frobNorm_zero, add_zero]; positivity
  · have hV : frobNorm (Hdiff * rmcLooV P Ω T p β γ (rowLOO m₀) (t + 1)) ≤
        (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) := by
      dsimp only [Hdiff]; rw [centeredObsOpLOO_def, frobNorm_sub_zeroRowCol_rowLOO_mul]
      have hvb := (hgood.vec_bernstein_loo_le ht hn hp0 hp1 hC₁₀ m₀).1 0 (rowLOO_ne_zero m₀).symm
      dsimp only at hvb; rw [centeredObsOpLOO_zero] at hvb
      exact (vec_bernstein_bound_of_p_ge P hn hμ1 hp0 hγ0 hγ1 hC₁₀ hC₀ hp2 _ _ _ m₀ hvb hLm).trans
        (mul_le_mul_of_nonneg_left hVm (by positivity))
    have hU : frobNorm (Hdiffᵀ * rmcLooU P Ω T p β γ (rowLOO m₀) (t + 1)) ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) := by
      dsimp only [Hdiff]
      rw [Matrix.transpose_sub, centeredObsOpLOO_def, zeroRowCol_transpose, swapLOO_rowLOO]
      refine (frobNorm_sub_zeroRowCol_colLOO_mul_le _ m₀ _).trans ?_
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_mul hsp hUm (Matrix.maxRowEuclideanNorm_nonneg _) (by positivity)
    exact (add_le_add hV hU).trans_eq (by ring)
  · have hV : frobNorm (Hdiff * rmcLooV P Ω T p β γ (colLOO m₀) (t + 1)) ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) := by
      dsimp only [Hdiff]; rw [centeredObsOpLOO_def]
      exact (frobNorm_sub_zeroRowCol_colLOO_mul_le _ m₀ _).trans
        (mul_le_mul hsp hVm (Matrix.maxRowEuclideanNorm_nonneg _) (by positivity))
    have hU : frobNorm (Hdiffᵀ * rmcLooU P Ω T p β γ (colLOO m₀) (t + 1)) ≤
        (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) := by
      dsimp only [Hdiff]
      rw [Matrix.transpose_sub, centeredObsOpLOO_def, zeroRowCol_transpose, swapLOO_colLOO,
        frobNorm_sub_zeroRowCol_rowLOO_mul]
      have hvb := (hgood.vec_bernstein_loo_le ht hn hp0 hp1 hC₁₀ m₀).2 0 (colLOO_ne_zero m₀).symm
      dsimp only at hvb; rw [centeredObsOpLOO_zero] at hvb
      have hLmT : maxAbsNorm ((rmcLooL P.Lstar P.Sstar Ω T p β γ r (colLOO m₀) t - P.Lstar)ᵀ) ≤
          (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ t := by rwa [maxAbsNorm_transpose]
      exact (vec_bernstein_bound_of_p_ge P hn hμ1 hp0 hγ0 hγ1 hC₁₀ hC₀ hp2 _ _ _ m₀ hvb
        hLmT).trans (mul_le_mul_of_nonneg_left hUm (by positivity))
    exact (add_le_add hV hU).trans_eq (by ring)

end Step3Bounds

end Papers.arxiv_2407_19446
