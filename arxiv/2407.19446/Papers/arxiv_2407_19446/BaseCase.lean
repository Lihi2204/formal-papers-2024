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

/-!
# Section 4 Initialization and Induction Base Case (`arXiv:2407.19446v2`)

Base case (`t = 1`) of the leave-one-out induction hypothesis (`rmc_induction_base_case`)
establishing Steps 1–3 of Section 4 in Wang & Wei (`arXiv:2407.19446v2`):

1. Step 1 (`\eqref{eq:base_op}`): spectral norm bound on $E^{0,i} = E_2^{0,i} - E_1^{0,i}$.
2. Step 2 (`\eqref{eq:2_infty}`): coupled row-$\ell_2$ bound for $\Delta^{1,i}$.
3. Step 3 (`\eqref{eq:WF_init_bound}`, `\eqref{eq:Frobenius}`): Frobenius proximity bound for
   $D^{1,i,m}$ and $\widehat{E^{0,0} - E^{0,m}} F^{1,m}$, and coupled linear resolution.

## Main declarations

* `rmc_induction_base_case`: establishes `RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ 1`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v2`):
* Section 4 (`\label{sec:base}`, `main.tex:389–660`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

section BaseCase

private lemma rowL2Norm_sub_le {m n : Type*} [Fintype n] (A B : Matrix m n ℝ) (i : m) :
    (A - B).rowL2Norm i ≤ A.rowL2Norm i + B.rowL2Norm i := by
  rw [sub_eq_add_neg]; exact (A.rowL2Norm_add_le (-B) i).trans_eq (by rw [Matrix.rowL2Norm_neg])

private lemma blockDilation_mul_fromRows_rowL2Norm {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ) (idx : Fin n ⊕ Fin n) :
    (Matrix.blockDilation E * Matrix.fromRows U V).rowL2Norm idx =
      Sum.elim (fun m ↦ (E * V).rowL2Norm m) (fun m ↦ (Eᵀ * U).rowL2Norm m) idx := by
  have hmul : Matrix.blockDilation E * Matrix.fromRows U V =
      Matrix.fromRows (E * V) (Eᵀ * U) := by
    rw [Matrix.blockDilation_def, show Eᴴ = Eᵀ by ext a b; simp [Matrix.conjTranspose_apply],
      Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero]
  rw [hmul]
  rcases idx with m | m <;> simp [Matrix.rowL2Norm_def]

private lemma base_log_sum_le_sampling {n r : ℕ} (P : RMCProblem n r) {p γ μ c₄ C₀ : ℝ}
    (hn : 2 ≤ n) (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₄ : 1 < c₄) (hC₀ : 1 ≤ C₀)
    (hp_base : (16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p)
    {a b : ℝ} (ha : a ≤ Real.sqrt (μ * r / n) * P.σ1) (hb : b ≤ (μ * r / n) * P.σ1) :
    c₄ * (Real.sqrt (Real.log n / p) * a + (Real.log n / p) * b) ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hμ1 : 1 ≤ μ := hinc.one_le
  have hμ_pos : 0 < μ := by linarith
  have hκ1 : 1 ≤ P.κ := P.one_le_κ
  have hκ_pos : 0 < P.κ := by linarith
  have hc₄_pos : 0 < c₄ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hσr_pos := P.σr_pos
  have hσ1_pos := P.σ1_pos
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  let x := μ * r * Real.log n / (n * p)
  have hx_nn : 0 ≤ x := by positivity
  have hp_div : (16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) / p ≤ 1 := (div_le_one hp0).mpr hp_base
  have hx16 : 16 * x ≤ 1 := by
    have hpow : 1 ≤ c₄ ^ 2 * C₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc₄.le) (one_le_pow₀ hC₀))
        (one_le_pow₀ hκ1)) (one_le_pow₀ hμ1)) (one_le_pow₀ hr1)
    have hfac : (16 : ℝ) ≤ 16 * c₄ ^ 2 * C₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hγ0 2)]; nlinarith [pow_le_one₀ (n := 2) hγ0.le hγ1, hpow]
    calc 16 * x ≤ (16 * c₄ ^ 2 * C₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2) * x :=
          mul_le_mul_of_nonneg_right hfac hx_nn
      _ = (16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) / p := by dsimp only [x]; ring
      _ ≤ 1 := hp_div
  have hx_sqrt : x ≤ Real.sqrt x :=
    (sq_le_sq₀ hx_nn (Real.sqrt_nonneg x)).mp (by rw [Real.sq_sqrt hx_nn]; nlinarith)
  have h1 : Real.sqrt (Real.log n / p) * a ≤ Real.sqrt x * P.σ1 := by
    calc Real.sqrt (Real.log n / p) * a
        ≤ Real.sqrt (Real.log n / p) * (Real.sqrt (μ * r / n) * P.σ1) :=
          mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
      _ = Real.sqrt ((Real.log n / p) * (μ * r / n)) * P.σ1 := by
          rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt x * P.σ1 := by congr 2; dsimp only [x]; ring
  have h2 : (Real.log n / p) * b ≤ Real.sqrt x * P.σ1 := by
    calc (Real.log n / p) * b ≤ (Real.log n / p) * ((μ * r / n) * P.σ1) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = x * P.σ1 := by dsimp only [x]; ring
      _ ≤ Real.sqrt x * P.σ1 := mul_le_mul_of_nonneg_right hx_sqrt P.σ1_pos.le
  have hmain : 2 * c₄ * Real.sqrt x * P.σ1 ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hsq_eq : ((1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ) ^ 2 *
        ((16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) * (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) /
          p) = (2 * c₄ * Real.sqrt x * P.σ1) ^ 2 := by
      rw [show (2 * c₄ * Real.sqrt x * P.σ1) ^ 2 = (2 * c₄) ^ 2 * (Real.sqrt x) ^ 2 * P.σ1 ^ 2
        by ring, Real.sq_sqrt hx_nn, P.κ_def]
      dsimp only [x]
      field_simp [hC₀_pos.ne', hγ0.ne', P.σr_pos.ne', P.σ1_pos.ne', hr_pos.ne', hp0.ne',
        hn_pos.ne', hμ_pos.ne']
      ring
    rw [← hsq_eq]
    exact mul_le_of_le_one_right (sq_nonneg _) hp_div
  calc c₄ * (Real.sqrt (Real.log n / p) * a + (Real.log n / p) * b)
      ≤ c₄ * (Real.sqrt x * P.σ1 + Real.sqrt x * P.σ1) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc₄_pos.le
    _ = 2 * c₄ * Real.sqrt x * P.σ1 := by ring
    _ ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := hmain

private lemma base_vec_bernstein_Lstar_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ c₄ c₅ C₁₀ C₀ : ℝ} {T_max : ℕ}
    (hn : 2 ≤ n) (hT_max : 1 ≤ T_max) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₄ : 1 < c₄) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 1 ≤ C₀)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp_base : (16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p)
    (m : Fin n) :
    (∀ i : Fin (2 * n + 1), i ≠ rowLOO m →
      (centeredObsOpLOO Ω p i P.Lstar * rmcLooV P Ω T p β γ (rowLOO m) 1).rowL2Norm m ≤
        (C₁₀ / (2 * c₄ * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ *
          (rmcLooV P Ω T p β γ (rowLOO m) 1).maxRowEuclideanNorm) ∧
    (∀ i : Fin (2 * n + 1), i ≠ colLOO m →
      ((centeredObsOpLOO Ω p i P.Lstar)ᵀ * rmcLooU P Ω T p β γ (colLOO m) 1).rowL2Norm m ≤
        (C₁₀ / (2 * c₄ * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ *
          (rmcLooU P Ω T p β γ (colLOO m) 1).maxRowEuclideanNorm) := by
  have hc₄_pos : 0 < c₄ := by linarith
  have hC₁₀_nn : 0 ≤ C₁₀ := by linarith
  have hbound (Z : Matrix (Fin n) (Fin n) ℝ)
      (hZr : Z.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) * P.σ1)
      (hZi : maxAbsNorm Z ≤ (μ * r / n) * P.σ1) :
      C₁₀ * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
          (Real.log n / p) * maxAbsNorm Z) ≤
        (C₁₀ / (2 * c₄ * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
    have hlog := base_log_sum_le_sampling P hn hinc hp0 hγ0 hγ1 hc₄ hC₀ hp_base hZr hZi
    calc C₁₀ * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
            (Real.log n / p) * maxAbsNorm Z)
        = (C₁₀ / c₄) * (c₄ * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
            (Real.log n / p) * maxAbsNorm Z)) := by field_simp [hc₄_pos.ne']
      _ ≤ (C₁₀ / c₄) * ((1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg hC₁₀_nn hc₄_pos.le)
      _ = (C₁₀ / (2 * c₄ * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by ring
  have hrow_b := hbound (-P.Lstar)
    (by rw [maxRowEuclideanNorm_neg]
        exact (le_max_left _ _).trans hinc.maxRowColEuclideanNorm_Lstar_le)
    (by rw [maxAbsNorm_neg]; exact hinc.maxAbsNorm_Lstar_le)
  have hcol_b := hbound (-(P.Lstarᵀ))
    (by rw [maxRowEuclideanNorm_neg]
        exact (le_max_right _ _).trans hinc.maxRowColEuclideanNorm_Lstar_le)
    (by rw [maxAbsNorm_neg, maxAbsNorm_transpose]; exact hinc.maxAbsNorm_Lstar_le)
  obtain ⟨hv_row, hv_col⟩ := hgood.vec_bernstein_loo_le (by omega : 0 < T_max) hn hp0 hp1 hC₁₀ m
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hv_row i hi
    simp only [rmcLooL_zero_step, zero_sub, centeredObsOpLOO_neg, Matrix.neg_mul,
      Matrix.rowL2Norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hrow_b (Matrix.maxRowEuclideanNorm_nonneg _))
  · have h := hv_col i hi
    simp only [rmcLooL_zero_step, zero_sub, centeredObsOpLOO_neg, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.rowL2Norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcol_b (Matrix.maxRowEuclideanNorm_nonneg _))

private lemma base_spectralNorm_E2_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ c₄ c₅ C₁₀ C₀ : ℝ} {T_max : ℕ}
    (hn : 2 ≤ n) (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₄ : 1 < c₄) (hC₀ : 1 ≤ C₀)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp_base : (16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p) :
    Matrix.spectralNorm (centeredObsOp Ω p P.Lstar) ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
  rw [rmcGoodEvent_def] at hgood
  have h1 := hgood.1; rw [add_comm] at h1
  exact h1.trans (base_log_sum_le_sampling P hn hinc hp0 hγ0 hγ1 hc₄ hC₀ hp_base
    hinc.maxRowColEuclideanNorm_Lstar_le hinc.maxAbsNorm_Lstar_le)

private lemma rowL2Norm_rmcLooE_rowLOO_mul {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    (rmcLooE P.Lstar P.Sstar Ω T p β γ r (rowLOO m) t * W).rowL2Norm m = 0 := by
  rw [rmcLooE_def, Matrix.sub_mul, rmcLooE2_def, rmcLooE1_def, Matrix.smul_mul]
  have h2 := rowL2Norm_centeredObsOpLOO_rowLOO_mul_self Ω p m
    (rmcLooL P.Lstar P.Sstar Ω T p β γ r (rowLOO m) t - P.Lstar) W
  have h1 := rowL2Norm_obsProjLOO_rowLOO_mul_self Ω m
    (rmcLooS P.Lstar P.Sstar Ω T p β γ r (rowLOO m) t - P.Sstar) W
  refine le_antisymm ((rowL2Norm_sub_le _ _ m).trans_eq ?_) (Matrix.rowL2Norm_nonneg _ m)
  rw [h2, Matrix.rowL2Norm_smul, h1, mul_zero, add_zero]

private lemma rowL2Norm_rmcLooE_transpose_colLOO_mul {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin n) (t : ℕ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    ((rmcLooE P.Lstar P.Sstar Ω T p β γ r (colLOO m) t)ᵀ * W).rowL2Norm m = 0 := by
  rw [rmcLooE_def, Matrix.transpose_sub, Matrix.sub_mul, rmcLooE2_def, rmcLooE1_def,
    Matrix.transpose_smul, centeredObsOpLOO_transpose, obsProjLOO_transpose,
    swapLOO_colLOO, Matrix.smul_mul]
  have h2 := rowL2Norm_centeredObsOpLOO_rowLOO_mul_self (fun j k ↦ Ω k j) p m
    (rmcLooL P.Lstar P.Sstar Ω T p β γ r (colLOO m) t - P.Lstar)ᵀ W
  have h1 := rowL2Norm_obsProjLOO_rowLOO_mul_self (fun j k ↦ Ω k j) m
    (rmcLooS P.Lstar P.Sstar Ω T p β γ r (colLOO m) t - P.Sstar)ᵀ W
  refine le_antisymm ((rowL2Norm_sub_le _ _ m).trans_eq ?_) (Matrix.rowL2Norm_nonneg _ m)
  rw [h2, Matrix.rowL2Norm_smul, h1, mul_zero, add_zero]

private lemma base_step2_T4_branch {n r : ℕ}
    (E1m E2m : Matrix (Fin n) (Fin n) ℝ) (Wi Wm : Matrix (Fin n) (Fin r) ℝ)
    (G : Matrix (Fin r) (Fin r) ℝ) (m : Fin n)
    {κ μ r_real σr γ c₄ C₁₀ C₀ s₀ Δmax Dmax : ℝ}
    (hκ : 1 ≤ κ) (hμ : 1 ≤ μ) (hr : 1 ≤ r_real) (hσr : 0 < σr)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc₄ : 1 < c₄) (hC₁₀ : 0 ≤ C₁₀) (hC₀ : 0 < C₀)
    (hWi : Wi.maxRowEuclideanNorm ≤ s₀ + Δmax)
    (hWm : Wm.maxRowEuclideanNorm ≤ s₀ + Δmax)
    (hE1 : (E1m * Wi).rowL2Norm m ≤
      (1 / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * Wi.maxRowEuclideanNorm)
    (hE2_G : (E2m * Wm).rowL2Norm m ≤
      (C₁₀ / (2 * c₄ * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * Wm.maxRowEuclideanNorm)
    (hG : Matrix.spectralNorm G ≤ 1)
    (hE2_sp : Matrix.spectralNorm E2m ≤ (1 / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ)
    (hD : frobNorm (Wi - Wm * G) ≤ Dmax) :
    ((E2m - E1m) * Wi).rowL2Norm m ≤
      ((1 + C₁₀) / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) +
        ((1 / (2 * C₀)) * σr) * Dmax := by
  have hκμr1 : 1 ≤ κ * μ * r_real :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hμ) hr
  have hE2_split : E2m * Wi = (E2m * Wm) * G + E2m * (Wi - Wm * G) := by
    rw [Matrix.mul_sub, Matrix.mul_assoc]; abel
  have h1 : (E1m * Wi).rowL2Norm m ≤
      (1 / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) :=
    hE1.trans (mul_le_mul_of_nonneg_left hWi (by positivity))
  have hc₄_le : C₁₀ / (2 * c₄ * C₀) ≤ C₁₀ / (2 * C₀) := by
    refine div_le_div_of_nonneg_left hC₁₀ (by positivity) ?_; nlinarith
  have h2 : ((E2m * Wm) * G).rowL2Norm m ≤
      (C₁₀ / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) := by
    refine (rowL2Norm_mul_le (E2m * Wm) G m).trans ?_
    refine (mul_le_of_le_one_right (Matrix.rowL2Norm_nonneg _ m) hG).trans (hE2_G.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₄_le (by positivity)) hγ0.le) hWm
      (Matrix.maxRowEuclideanNorm_nonneg _) (by positivity)
  have h3 : (E2m * (Wi - Wm * G)).rowL2Norm m ≤ ((1 / (2 * C₀)) * σr) * Dmax := by
    refine (rowL2Norm_le_frobNorm _ m).trans ((frobNorm_mul_le_spectralNorm_mul _ _).trans ?_)
    have hdiv : 1 / (κ * μ * r_real) ≤ 1 := div_le_one_of_le₀ hκμr1 (by positivity)
    have hsp : Matrix.spectralNorm E2m ≤ (1 / (2 * C₀)) * σr := hE2_sp.trans (by
      calc (1 / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ
          ≤ (1 / (2 * C₀)) * (1 * σr) * 1 := by gcongr
        _ = (1 / (2 * C₀)) * σr := by ring)
    exact mul_le_mul hsp hD (frobNorm_nonneg _) (by positivity)
  have htri : ((E2m - E1m) * Wi).rowL2Norm m ≤
      ((E2m * Wm) * G).rowL2Norm m + (E2m * (Wi - Wm * G)).rowL2Norm m +
        (E1m * Wi).rowL2Norm m := by
    rw [Matrix.sub_mul]
    refine (rowL2Norm_sub_le _ _ m).trans (add_le_add ?_ le_rfl)
    rw [hE2_split]; exact Matrix.rowL2Norm_add_le _ _ m
  linarith [show ((1 + C₁₀) / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) =
    (1 / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) +
      (C₁₀ / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) by ring]

private lemma base_step2_scale_T4 {κ μ r_real σr γ C₁₀ C₀ s₀ Δmax Dmax val : ℝ}
    (hκ : 1 ≤ κ) (hμ : 1 ≤ μ) (hr : 1 ≤ r_real) (hσr : 0 < σr)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₁₀ : 0 ≤ C₁₀) (hC₀ : 2 ≤ C₀)
    (hs₀ : 0 ≤ s₀) (hΔmax : 0 ≤ Δmax) (hDmax : 0 ≤ Dmax)
    (hval : val ≤ ((1 + C₁₀) / (2 * C₀)) * ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) +
      ((1 / (2 * C₀)) * σr) * Dmax) :
    (C₀ / ((C₀ - 1) * σr)) * val ≤
      ((1 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ +
        ((1 + C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₀1_pos : 0 < C₀ - 1 := by linarith
  have hκμr1 : 1 ≤ κ * μ * r_real :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hμ) hr
  have hC₀_half : C₀ / ((C₀ - 1) * σr) * ((1 / (2 * C₀)) * σr) ≤ 1 / C₀ := by
    rw [show C₀ / ((C₀ - 1) * σr) * ((1 / (2 * C₀)) * σr) = 1 / (2 * (C₀ - 1)) by
      field_simp [hC₀_pos.ne', hC₀1_pos.ne', hσr.ne']]
    exact one_div_le_one_div_of_le hC₀_pos (by linarith)
  have hdiv1 : 1 / (κ * μ * r_real) ≤ 1 / (μ * r_real) :=
    one_div_le_one_div_of_le (by positivity) (by
      calc μ * r_real = 1 * μ * r_real := by ring
        _ ≤ κ * μ * r_real := by gcongr)
  have hdiv2 : (1 / (κ * μ * r_real)) * γ ≤ 1 := by
    have h1 : 1 / (κ * μ * r_real) ≤ 1 := div_le_one_of_le₀ hκμr1 (by positivity)
    calc (1 / (κ * μ * r_real)) * γ ≤ 1 * 1 := mul_le_mul h1 hγ1 hγ0.le zero_le_one
      _ = 1 := one_mul 1
  calc (C₀ / ((C₀ - 1) * σr)) * val
      ≤ (C₀ / ((C₀ - 1) * σr) * ((1 / (2 * C₀)) * σr)) *
            ((1 + C₁₀) * ((1 / (κ * μ * r_real)) * γ) * (s₀ + Δmax)) +
          (C₀ / ((C₀ - 1) * σr) * ((1 / (2 * C₀)) * σr)) * Dmax := by
        calc (C₀ / ((C₀ - 1) * σr)) * val
            ≤ (C₀ / ((C₀ - 1) * σr)) * (((1 + C₁₀) / (2 * C₀)) *
                  ((1 / (κ * μ * r_real)) * σr) * γ * (s₀ + Δmax) +
                ((1 / (2 * C₀)) * σr) * Dmax) :=
              mul_le_mul_of_nonneg_left hval (by positivity)
          _ = _ := by ring
    _ ≤ (1 / C₀) * ((1 + C₁₀) * ((1 / (κ * μ * r_real)) * γ) * (s₀ + Δmax)) +
          (1 / C₀) * Dmax := by gcongr
    _ = ((1 + C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * s₀) * γ +
          ((1 + C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * γ) * Δmax + (1 / C₀) * Dmax := by ring
    _ ≤ ((1 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ +
          ((1 + C₁₀) / C₀) * 1 * Δmax + (1 / C₀) * Dmax := by gcongr
    _ = ((1 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ +
          ((1 + C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax := by ring

private lemma obsProjLOO_rmcLooS_zero_sub_eq_zero {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m : Fin (2 * n + 1)) :
    obsProjLOO Ω m
      (rmcLooS P.Lstar P.Sstar Ω T p β γ r m 0 - rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 0) =
      0 := by
  ext j k
  rw [obsProjLOO_sub, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero]
  rcases looIdx_cases m with rfl | ⟨m₀, rfl⟩ | ⟨m₀, rfl⟩
  · rfl
  · by_cases hj : j = m₀ <;> simp [hj, rmcLooS_def, rmcLooL_zero_step]
  · by_cases hk : k = m₀ <;> simp [hk, rmcLooS_def, rmcLooL_zero_step]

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

private lemma base_coupled_solve {κ μ r_real γ C₁₀ C₀ s₀ Δmax Dmax : ℝ}
    (hκ : 1 ≤ κ) (hμ : 1 ≤ μ) (hr : 1 ≤ r_real) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hs₀ : 0 ≤ s₀) (hΔmax : 0 ≤ Δmax)
    (hΔ : Δmax ≤ ((17 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ +
      ((1 + C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax)
    (hD : Dmax ≤ ((6 + 2 * C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * (s₀ + Δmax)) * γ) :
    Δmax ≤ (5 * C₁₀ / C₀) * ((1 / (μ * r_real)) * s₀) * γ := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hκμr1 : 1 ≤ κ * μ * r_real :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hμ) hr
  have h6 : (6 + 2 * C₁₀) / C₀ ≤ 1 := by rw [div_le_one hC₀_pos]; linarith
  have hdiv1 : 1 / (κ * μ * r_real) ≤ 1 / (μ * r_real) :=
    one_div_le_one_div_of_le (by positivity) (by
      calc μ * r_real = 1 * μ * r_real := by ring
        _ ≤ κ * μ * r_real := by gcongr)
  have hdiv2 : 1 / (κ * μ * r_real) ≤ 1 := div_le_one_of_le₀ hκμr1 (by positivity)
  have hD_le : Dmax ≤ (1 / (μ * r_real)) * s₀ * γ + Δmax := by
    calc Dmax ≤ ((6 + 2 * C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * s₀) * γ +
          ((6 + 2 * C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * Δmax) * γ := by
          linarith [hD, show ((6 + 2 * C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * (s₀ + Δmax)) * γ =
            ((6 + 2 * C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * s₀) * γ +
              ((6 + 2 * C₁₀) / C₀) * ((1 / (κ * μ * r_real)) * Δmax) * γ by ring]
      _ ≤ 1 * ((1 / (μ * r_real)) * s₀) * γ + 1 * (1 * Δmax) * 1 := by gcongr
      _ = (1 / (μ * r_real)) * s₀ * γ + Δmax := by ring
  have hΔ' : Δmax ≤
      ((18 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ + ((2 + C₁₀) / C₀) * Δmax := by
    have hD1 := mul_le_mul_of_nonneg_left hD_le (show 0 ≤ 1 / C₀ by positivity)
    linarith [show ((18 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ =
        ((17 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ +
          (1 / C₀) * ((1 / (μ * r_real)) * s₀) * γ by ring,
      show ((2 + C₁₀) / C₀) * Δmax = ((1 + C₁₀) / C₀) * Δmax + (1 / C₀) * Δmax by ring]
  have hden_pos : 0 < C₀ - 2 - C₁₀ := by linarith
  have hmul : (C₀ - 2 - C₁₀) * Δmax ≤ (18 + C₁₀) * ((1 / (μ * r_real)) * s₀) * γ := by
    have hmul_C₀ := mul_le_mul_of_nonneg_left hΔ' hC₀_pos.le
    rw [mul_add, show C₀ * (((18 + C₁₀) / C₀) * ((1 / (μ * r_real)) * s₀) * γ) =
        (18 + C₁₀) * ((1 / (μ * r_real)) * s₀) * γ by field_simp [hC₀_pos.ne'],
      show C₀ * (((2 + C₁₀) / C₀) * Δmax) = (2 + C₁₀) * Δmax by field_simp [hC₀_pos.ne']] at hmul_C₀
    linarith
  have hnum : 18 + C₁₀ ≤ (C₀ - 2 - C₁₀) * (5 * C₁₀ / C₀) := by
    rw [← mul_div_assoc, le_div_iff₀ hC₀_pos]; nlinarith
  have hfin : (C₀ - 2 - C₁₀) * Δmax ≤
      (C₀ - 2 - C₁₀) * ((5 * C₁₀ / C₀) * ((1 / (μ * r_real)) * s₀) * γ) :=
    calc (C₀ - 2 - C₁₀) * Δmax ≤ (18 + C₁₀) * (((1 / (μ * r_real)) * s₀) * γ) := by
          linarith [hmul]
      _ ≤ ((C₀ - 2 - C₁₀) * (5 * C₁₀ / C₀)) * (((1 / (μ * r_real)) * s₀) * γ) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (C₀ - 2 - C₁₀) * ((5 * C₁₀ / C₀) * ((1 / (μ * r_real)) * s₀) * γ) := by ring
  exact le_of_mul_le_mul_left hfin hden_pos

private lemma base_WF_init_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ c₄ C₁₀ C₀ C_init Δmax : ℝ}
    (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hα0 : 0 ≤ α) (hγ0 : 0 < γ)
    (hc₄ : 1 < c₄) (hC₁₀ : 21 ≤ C₁₀) (hC₀_pos : 0 < C₀) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hα_up : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (hL0_err : maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 0 - P.Lstar) ≤
      ((μ * r / n) * P.σ1) * γ ^ 0)
    (hH_sp : Matrix.spectralNorm (centeredObsOp Ω p P.Lstar) ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ)
    (hbern : ∀ m : Fin n,
      (∀ i : Fin (2 * n + 1), i ≠ rowLOO m →
        (centeredObsOpLOO Ω p i P.Lstar * rmcLooV P Ω T p β γ (rowLOO m) 1).rowL2Norm m ≤
          (C₁₀ / (2 * c₄ * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ *
            (rmcLooV P Ω T p β γ (rowLOO m) 1).maxRowEuclideanNorm) ∧
      (∀ i : Fin (2 * n + 1), i ≠ colLOO m →
        ((centeredObsOpLOO Ω p i P.Lstar)ᵀ * rmcLooU P Ω T p β γ (colLOO m) 1).rowL2Norm m ≤
          (C₁₀ / (2 * c₄ * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ *
            (rmcLooU P Ω T p β γ (colLOO m) 1).maxRowEuclideanNorm))
    (hV_le : ∀ j : Fin (2 * n + 1),
      (rmcLooV P Ω T p β γ j 1).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax)
    (hU_le : ∀ j : Fin (2 * n + 1),
      (rmcLooU P Ω T p β γ j 1).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax)
    (hΔmax_nn : 0 ≤ Δmax) (m : Fin (2 * n + 1)) :
    frobNorm (Matrix.blockDilation
        (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 0 - rmcLooE P.Lstar P.Sstar Ω T p β γ r m 0) *
        rmcLooF P Ω T p β γ m 1) ≤
      ((3 + C₁₀) / (2 * C₀)) * ((P.σr / (P.κ * μ * r)) * (Real.sqrt (μ * r / n) + Δmax)) *
        γ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hμ1 : 1 ≤ μ := hinc.one_le
  have hμ_pos : 0 < μ := by linarith
  have hκ_pos : 0 < P.κ := by linarith [P.one_le_κ]
  have hσr_pos := P.σr_pos
  let c : ℝ := (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ
  let R : ℝ := Real.sqrt (μ * r / n) + Δmax
  have hc_nn : 0 ≤ c := by positivity
  have hR_nn : 0 ≤ R := by positivity
  let DiffS := obsProj Ω (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 0 - P.Sstar) -
    obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 0 - P.Sstar)
  let DiffH := centeredObsOp Ω p P.Lstar - centeredObsOpLOO Ω p m P.Lstar
  have hEdiff : rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 0 -
      rmcLooE P.Lstar P.Sstar Ω T p β γ r m 0 = -(p⁻¹ • DiffS) - DiffH := by
    rw [rmcLooE_def, rmcLooE_def, rmcLooE1_def, rmcLooE1_def, rmcLooE2_def, rmcLooE2_def,
      rmcLooL_zero_step, rmcLooL_zero_step, zero_sub, centeredObsOpLOO_zero, centeredObsOp_neg,
      centeredObsOpLOO_neg, obsProjLOO_zero]
    have h1_sub : obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r m 0 - P.Sstar) =
        obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 0 - P.Sstar) := by
      rw [show rmcLooS P.Lstar P.Sstar Ω T p β γ r m 0 - P.Sstar =
          (rmcLooS P.Lstar P.Sstar Ω T p β γ r m 0 - rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 0) +
            (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 0 - P.Sstar) by abel,
        obsProjLOO_add, obsProjLOO_rmcLooS_zero_sub_eq_zero, zero_add]
    rw [h1_sub]; dsimp only [DiffS, DiffH]; simp only [smul_sub]; abel
  have hB1 := obsProj_sub_obsProjLOO_outlier_frob_le P Ω hT hp0 hα0 hμ1 hγ0 hC_init hC₀_pos
    hβ_low hβ_up hSstar hα_up m 0 hL0_err
  have hB1V : frobNorm (p⁻¹ • (DiffS * rmcLooV P Ω T p β γ m 1)) ≤ c * R := by
    have h := (hB1 (rmcLooV P Ω T p β γ m 1)).1; rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hV_le m) hc_nn)
  have hB1U : frobNorm (p⁻¹ • (DiffSᵀ * rmcLooU P Ω T p β γ m 1)) ≤ c * R := by
    have h := (hB1 (rmcLooU P Ω T p β γ m 1)).2; rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hU_le m) hc_nn)
  have hc₄_coeff : C₁₀ / (2 * c₄ * C₀) ≤ C₁₀ / (2 * C₀) := by
    refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_; nlinarith
  have hB2_sum : frobNorm (DiffH * rmcLooV P Ω T p β γ m 1) +
      frobNorm (DiffHᵀ * rmcLooU P Ω T p β γ m 1) ≤ (1 + C₁₀) * (c * R) := by
    rcases looIdx_cases m with rfl | ⟨m₀, rfl⟩ | ⟨m₀, rfl⟩
    · have hz : DiffH = 0 := by simp [DiffH]
      simp only [hz, Matrix.transpose_zero, Matrix.zero_mul, frobNorm_zero, add_zero]
      exact mul_nonneg (by linarith) (mul_nonneg hc_nn hR_nn)
    · have hV : frobNorm (DiffH * rmcLooV P Ω T p β γ (rowLOO m₀) 1) ≤ C₁₀ * (c * R) := by
        dsimp only [DiffH]; rw [centeredObsOpLOO_def, frobNorm_sub_zeroRowCol_rowLOO_mul]
        have h2 := (hbern m₀).1 0 (rowLOO_ne_zero m₀).symm; rw [centeredObsOpLOO_zero] at h2
        refine h2.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          hc₄_coeff (by positivity)) hγ0.le) (hV_le _) (Matrix.maxRowEuclideanNorm_nonneg _)
          (by positivity)).trans_eq (by dsimp only [c, R]; ring))
      have hU : frobNorm (DiffHᵀ * rmcLooU P Ω T p β γ (rowLOO m₀) 1) ≤ c * R := by
        dsimp only [DiffH]
        rw [Matrix.transpose_sub, centeredObsOpLOO_def, zeroRowCol_transpose, swapLOO_rowLOO]
        refine (frobNorm_sub_zeroRowCol_colLOO_mul_le _ m₀ _).trans ?_
        rw [Matrix.spectralNorm_transpose]
        exact mul_le_mul hH_sp (hU_le _) (Matrix.maxRowEuclideanNorm_nonneg _) hc_nn
      linarith [show (1 + C₁₀) * (c * R) = C₁₀ * (c * R) + c * R by ring]
    · have hV : frobNorm (DiffH * rmcLooV P Ω T p β γ (colLOO m₀) 1) ≤ c * R := by
        dsimp only [DiffH]; rw [centeredObsOpLOO_def]
        exact (frobNorm_sub_zeroRowCol_colLOO_mul_le _ m₀ _).trans
          (mul_le_mul hH_sp (hV_le _) (Matrix.maxRowEuclideanNorm_nonneg _) hc_nn)
      have hU : frobNorm (DiffHᵀ * rmcLooU P Ω T p β γ (colLOO m₀) 1) ≤ C₁₀ * (c * R) := by
        dsimp only [DiffH]
        rw [Matrix.transpose_sub, centeredObsOpLOO_def, zeroRowCol_transpose, swapLOO_colLOO,
          frobNorm_sub_zeroRowCol_rowLOO_mul]
        have h2 := (hbern m₀).2 0 (colLOO_ne_zero m₀).symm; rw [centeredObsOpLOO_zero] at h2
        refine h2.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          hc₄_coeff (by positivity)) hγ0.le) (hU_le _) (Matrix.maxRowEuclideanNorm_nonneg _)
          (by positivity)).trans_eq (by dsimp only [c, R]; ring))
      linarith [show (1 + C₁₀) * (c * R) = c * R + C₁₀ * (c * R) by ring]
  have hV_tot : frobNorm ((rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 0 -
        rmcLooE P.Lstar P.Sstar Ω T p β γ r m 0) * rmcLooV P Ω T p β γ m 1) ≤
      frobNorm (p⁻¹ • (DiffS * rmcLooV P Ω T p β γ m 1)) +
        frobNorm (DiffH * rmcLooV P Ω T p β γ m 1) := by
    rw [hEdiff, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul]
    exact (frobNorm_sub_le _ _).trans (add_le_add (by rw [frobNorm_neg]) le_rfl)
  have hU_tot : frobNorm ((rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 0 -
        rmcLooE P.Lstar P.Sstar Ω T p β γ r m 0)ᵀ * rmcLooU P Ω T p β γ m 1) ≤
      frobNorm (p⁻¹ • (DiffSᵀ * rmcLooU P Ω T p β γ m 1)) +
        frobNorm (DiffHᵀ * rmcLooU P Ω T p β γ m 1) := by
    rw [hEdiff, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul]
    exact (frobNorm_sub_le _ _).trans (add_le_add (by rw [frobNorm_neg]) le_rfl)
  rw [rmcLooF_def]
  refine (frobNorm_blockDilation_mul_fromRows_le _ _ _).trans ?_
  linarith [show ((3 + C₁₀) / (2 * C₀)) *
      ((P.σr / (P.κ * μ * r)) * (Real.sqrt (μ * r / n) + Δmax)) * γ =
    c * R + c * R + (1 + C₁₀) * (c * R) by dsimp only [c, R]; ring]

/-- Section 4 base case (`\label{sec:base}`, `main.tex:389–660`): establishes
`RMCInductionHyp` at iteration `t = 1`. -/
theorem rmc_induction_base_case {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ c₄ c₅ C₁₀ C₀ C_init : ℝ} {T_max : ℕ}
    (hn : 2 ≤ n) (hT_max : 1 ≤ T_max) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₄ : 1 < c₄) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp_base : (16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p)
    (hα_up : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init))) :
    RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hμ1 : 1 ≤ μ := hinc.one_le
  have hμ_pos : 0 < μ := by linarith
  have hκ1 : 1 ≤ P.κ := P.one_le_κ
  have hσr_pos := P.σr_pos
  have hC₀1 : 1 ≤ C₀ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hL0_err (i : Fin (2 * n + 1)) :
      maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r i 0 - P.Lstar) ≤
        ((μ * r / n) * P.σ1) * γ ^ 0 := by
    rw [rmcLooL_zero_step, zero_sub, maxAbsNorm_neg, pow_zero, mul_one]
    exact hinc.maxAbsNorm_Lstar_le
  have hH_sp := base_spectralNorm_E2_le P Ω T hn hinc hp0 hγ0 hγ1 hc₄ hC₀1 hgood hp_base
  have hE1_sp (i : Fin (2 * n + 1)) :
      Matrix.spectralNorm (rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i 0) ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
    simpa only [zero_add, pow_one] using rmcLooE1_spectralNorm_le P Ω hT hp0 hα0 hμ1 hγ0 hC_init
      hC₀_pos hβ_low hβ_up hSstar hα_up i 0 (hL0_err i)
  have hE2_sp (i : Fin (2 * n + 1)) :
      Matrix.spectralNorm (rmcLooE2 P.Lstar P.Sstar Ω T p β γ r i 0) ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ := by
    rw [rmcLooE2_def, rmcLooL_zero_step, zero_sub, centeredObsOpLOO_neg, Matrix.spectralNorm_neg]
    exact (spectralNorm_centeredObsOpLOO_le Ω p i P.Lstar).trans hH_sp
  have hE (i : Fin (2 * n + 1)) :
      Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i 0) ≤
        (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ 1 := by
    rw [rmcLooE_def, pow_one]
    refine (Matrix.spectralNorm_sub_le _ _).trans ?_
    linarith [hE2_sp i, hE1_sp i,
      show (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ =
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ +
          (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ by ring]
  let Δmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin (2 * n + 1) ↦ (rmcLooDelta P Ω T p β γ i 1).maxRowEuclideanNorm
  let Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun q : Fin (2 * n + 1) × Fin (2 * n + 1) ↦ frobNorm (rmcLooD P Ω T p β γ q.1 q.2 1)
  have hΔ_bound (i : Fin (2 * n + 1)) :
      (rmcLooDelta P Ω T p β γ i 1).maxRowEuclideanNorm ≤ Δmax :=
    Finset.le_sup' (fun i : Fin (2 * n + 1) ↦ (rmcLooDelta P Ω T p β γ i 1).maxRowEuclideanNorm)
      (Finset.mem_univ i)
  have hD_bound (a b : Fin (2 * n + 1)) : frobNorm (rmcLooD P Ω T p β γ a b 1) ≤ Dmax :=
    Finset.le_sup' (fun q : Fin (2 * n + 1) × Fin (2 * n + 1) ↦
      frobNorm (rmcLooD P Ω T p β γ q.1 q.2 1)) (Finset.mem_univ (a, b))
  have hΔmax_nn : 0 ≤ Δmax :=
    (rmcLooDelta P Ω T p β γ 0 1).maxRowEuclideanNorm_nonneg.trans (hΔ_bound 0)
  have hDmax_nn : 0 ≤ Dmax := (frobNorm_nonneg _).trans (hD_bound 0 0)
  have hF_le (j : Fin (2 * n + 1)) :
      (rmcLooF P Ω T p β γ j 1).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax :=
    (maxRowEuclideanNorm_rmcLooF_le P Ω T p β γ hinc j 1).trans (add_le_add le_rfl (hΔ_bound j))
  have hV_le (j : Fin (2 * n + 1)) :
      (rmcLooV P Ω T p β γ j 1).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax :=
    (maxRowEuclideanNorm_rmcLooV_le_rmcLooF P Ω T p β γ j 1).trans (hF_le j)
  have hU_le (j : Fin (2 * n + 1)) :
      (rmcLooU P Ω T p β γ j 1).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax :=
    (maxRowEuclideanNorm_rmcLooU_le_rmcLooF P Ω T p β γ j 1).trans (hF_le j)
  have hbern := base_vec_bernstein_Lstar_le P Ω T hn hT_max hinc hp0 hp1 hγ0 hγ1 hc₄ hC₁₀ hC₀1
    hgood hp_base
  have hΔ_eq : Δmax ≤ ((17 + C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ +
      ((1 + C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [(rmcLooDelta P Ω T p β γ i 1).maxRowEuclideanNorm_le_iff_rowL2Norm (by positivity)]
    intro idx
    have hstep := rmcLooDelta_rowL2Norm_step_le P Ω T hinc hγ0 hγ1 (by linarith) i 0 (hE i) idx
    have hT4 : (Matrix.blockDilation (rmcLooE P.Lstar P.Sstar Ω T p β γ r i 0) *
          rmcLooF P Ω T p β γ i 1).rowL2Norm idx ≤
        ((1 + C₁₀) / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ *
            (Real.sqrt (μ * r / n) + Δmax) + ((1 / (2 * C₀)) * P.σr) * Dmax := by
      rw [rmcLooF_def, blockDilation_mul_fromRows_rowL2Norm]
      rcases idx with m | m
      · by_cases hi : i = rowLOO m
        · subst hi; simp only [Sum.elim_inl, rowL2Norm_rmcLooE_rowLOO_mul]; positivity
        · have hE1 := (rmcLooE1_row_mul_le P Ω hT hp0 hα0 hμ1 hγ0 hC_init hC₀_pos hβ_low hβ_up
            hSstar hα_up i 0 (hL0_err i) (rmcLooV P Ω T p β γ i 1) m).1
          rw [pow_one] at hE1
          have hDV : frobNorm (rmcLooV P Ω T p β γ i 1 -
              rmcLooV P Ω T p β γ (rowLOO m) 1 * rmcLooGpair P Ω T p β γ i (rowLOO m) 1) ≤ Dmax :=
            (rmcLooDV_def P Ω T p β γ i (rowLOO m) 1 ▸
              frobNorm_rmcLooDV_le P Ω T p β γ i (rowLOO m) 1).trans (hD_bound i (rowLOO m))
          simp only [Sum.elim_inl]; rw [rmcLooE_def]
          exact base_step2_T4_branch _ _ _ _ (rmcLooGpair P Ω T p β γ i (rowLOO m) 1) m hκ1 hμ1
            hr1 hσr_pos hγ0 hγ1 hc₄ (by linarith) hC₀_pos (hV_le i) (hV_le (rowLOO m)) hE1
            (by rw [rmcLooE2_def, rmcLooL_zero_step, zero_sub, centeredObsOpLOO_neg,
              Matrix.neg_mul, Matrix.rowL2Norm_neg]; exact (hbern m).1 i hi)
            (spectralNorm_rmcLooGpair_le_one P Ω T p β γ i (rowLOO m) 1) (hE2_sp i) hDV
      · by_cases hi : i = colLOO m
        · subst hi; simp only [Sum.elim_inr, rowL2Norm_rmcLooE_transpose_colLOO_mul]; positivity
        · have hE1 := (rmcLooE1_row_mul_le P Ω hT hp0 hα0 hμ1 hγ0 hC_init hC₀_pos hβ_low hβ_up
            hSstar hα_up i 0 (hL0_err i) (rmcLooU P Ω T p β γ i 1) m).2
          rw [pow_one] at hE1
          have hDU : frobNorm (rmcLooU P Ω T p β γ i 1 -
              rmcLooU P Ω T p β γ (colLOO m) 1 * rmcLooGpair P Ω T p β γ i (colLOO m) 1) ≤ Dmax :=
            (rmcLooDU_def P Ω T p β γ i (colLOO m) 1 ▸
              frobNorm_rmcLooDU_le P Ω T p β γ i (colLOO m) 1).trans (hD_bound i (colLOO m))
          simp only [Sum.elim_inr]; rw [rmcLooE_def, Matrix.transpose_sub]
          exact base_step2_T4_branch _ _ _ _ (rmcLooGpair P Ω T p β γ i (colLOO m) 1) m hκ1 hμ1
            hr1 hσr_pos hγ0 hγ1 hc₄ (by linarith) hC₀_pos (hU_le i) (hU_le (colLOO m)) hE1
            (by rw [rmcLooE2_def, rmcLooL_zero_step, zero_sub, centeredObsOpLOO_neg,
              Matrix.transpose_neg, Matrix.neg_mul, Matrix.rowL2Norm_neg]; exact (hbern m).2 i hi)
            (spectralNorm_rmcLooGpair_le_one P Ω T p β γ i (colLOO m) 1)
            (by rw [Matrix.spectralNorm_transpose]; exact hE2_sp i) hDU
    have hT4_sc := base_step2_scale_T4 hκ1 hμ1 hr1 hσr_pos hγ0 hγ1 (by linarith) (by linarith)
      (Real.sqrt_nonneg _) hΔmax_nn hDmax_nn hT4
    rw [zero_add, pow_one] at hstep
    linarith [show ((17 + C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ =
      (16 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ +
        ((1 + C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ by ring]
  have hWF (m : Fin (2 * n + 1)) := base_WF_init_le P Ω hT hinc hp0 hα0 hγ0 hc₄ hC₁₀ hC₀_pos
    hC_init hβ_low hβ_up hSstar hα_up (hL0_err 0) hH_sp hbern hV_le hU_le hΔmax_nn m
  have hD0 (m : Fin (2 * n + 1)) : frobNorm (rmcLooD P Ω T p β γ 0 m 1) ≤
      ((3 + C₁₀) / C₀) * ((1 / (P.κ * μ * r)) * (Real.sqrt (μ * r / n) + Δmax)) * γ := by
    refine (frobNorm_rmcLooD_zero_step_le P Ω T hμ1 hγ0 hγ1 (by linarith) m 0 (hE 0) (hE m)).trans
      ((mul_le_mul_of_nonneg_left (hWF m) (by positivity)).trans_eq ?_)
    field_simp [P.σr_pos.ne', hC₀_pos.ne']
  have hD_eq : Dmax ≤
      ((6 + 2 * C₁₀) / C₀) * ((1 / (P.κ * μ * r)) * (Real.sqrt (μ * r / n) + Δmax)) * γ := by
    refine Finset.sup'_le _ _ fun q _ ↦
      (frobNorm_rmcLooD_triangle P Ω T p β γ q.1 q.2 1).trans ?_
    rw [frobNorm_rmcLooD_swap P Ω T p β γ 0 q.1 1]
    exact (add_le_add (hD0 q.1) (hD0 q.2)).trans_eq (by ring)
  have hΔ_final : Δmax ≤ (5 * C₁₀ / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ :=
    base_coupled_solve hκ1 hμ1 hr1 hγ0 hγ1 hC₁₀ hC₀ (Real.sqrt_nonneg _) hΔmax_nn hΔ_eq hD_eq
  have hsqrt_Δ : Real.sqrt (μ * r / n) + Δmax ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) := by
    have h1 : (1 / (μ * r)) * γ ≤ 1 := by
      have hdiv : 1 / (μ * r) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      calc (1 / (μ * r)) * γ ≤ 1 * 1 := mul_le_mul hdiv hγ1 hγ0.le zero_le_one
        _ = 1 := one_mul 1
    calc Real.sqrt (μ * r / n) + Δmax
        ≤ Real.sqrt (μ * r / n) + (5 * C₁₀ / C₀) * ((1 / (μ * r)) * γ) * Real.sqrt (μ * r / n) :=
          by linarith [hΔ_final]
      _ ≤ Real.sqrt (μ * r / n) + (5 * C₁₀ / C₀) * 1 * Real.sqrt (μ * r / n) := by gcongr
      _ = (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) := by ring
  have hWF_final (m : Fin (2 * n + 1)) :
      frobNorm (Matrix.blockDilation
          (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 0 - rmcLooE P.Lstar P.Sstar Ω T p β γ r m 0) *
          rmcLooF P Ω T p β γ m 1) ≤
        (2 * C₁₀ / C₀) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ 1 := by
    have hcoeff : ((3 + C₁₀) / (2 * C₀)) * (1 + 5 * C₁₀ / C₀) ≤ 2 * C₁₀ / C₀ := by
      have h1 : (3 + C₁₀) / 2 ≤ C₁₀ := by linarith
      have h2 : 1 + 5 * C₁₀ / C₀ ≤ 2 := by
        have : 5 * C₁₀ / C₀ ≤ 1 := by rw [div_le_one hC₀_pos]; linarith
        linarith
      rw [show ((3 + C₁₀) / (2 * C₀)) * (1 + 5 * C₁₀ / C₀) =
        ((3 + C₁₀) / 2) * (1 + 5 * C₁₀ / C₀) / C₀ by ring]
      exact (div_le_div_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by linarith))
        hC₀_pos.le).trans_eq (by ring)
    rw [pow_one]
    calc frobNorm (Matrix.blockDilation
            (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 0 - rmcLooE P.Lstar P.Sstar Ω T p β γ r m 0) *
            rmcLooF P Ω T p β γ m 1)
        ≤ ((3 + C₁₀) / (2 * C₀)) * ((P.σr / (P.κ * μ * r)) * (Real.sqrt (μ * r / n) + Δmax)) *
            γ := hWF m
      _ ≤ ((3 + C₁₀) / (2 * C₀)) *
            ((P.σr / (P.κ * μ * r)) * ((1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))) * γ := by
          gcongr
      _ = (((3 + C₁₀) / (2 * C₀)) * (1 + 5 * C₁₀ / C₀)) *
            ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ := by ring
      _ ≤ (2 * C₁₀ / C₀) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ := by gcongr
  have hD0_final (m : Fin (2 * n + 1)) :
      frobNorm (rmcLooD P Ω T p β γ 0 m 1) ≤
        (4 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ 1 := by
    refine (frobNorm_rmcLooD_zero_step_le P Ω T hμ1 hγ0 hγ1 (by linarith) m 0 (hE 0) (hE m)).trans
      ((mul_le_mul_of_nonneg_left (hWF_final m) (by positivity)).trans_eq ?_)
    simp only [pow_one]; field_simp [P.σr_pos.ne', hC₀_pos.ne']; ring
  rw [rmcInductionHyp_def]
  refine ⟨fun i ↦ by simpa only [Nat.sub_self] using hE i,
    fun i ↦ (hΔ_bound i).trans (by simpa only [pow_one] using hΔ_final),
    fun i m ↦ ?_,
    fun m ↦ by simpa only [Nat.sub_self] using hWF_final m⟩
  refine (frobNorm_rmcLooD_triangle P Ω T p β γ i m 1).trans ?_
  rw [frobNorm_rmcLooD_swap P Ω T p β γ 0 i 1]
  exact (add_le_add (hD0_final i) (hD0_final m)).trans_eq (by ring)

end BaseCase

end Papers.arxiv_2407_19446
