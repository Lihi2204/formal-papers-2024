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

public import Papers.arxiv_2407_19446.LOODecomposition

import PaperLib.Analysis.Matrix.FactorizationNormRank
import PaperLib.Probability.Concentration.MatrixBernstein.Rectangular
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deterministic Consequences of `RMCGoodEvent` (`arXiv:2407.19446v2`)

Reusable deterministic consequences of `RMCGoodEvent` shared across the base case (Section 4) and
the induction step (Section 5):

1. Uniform low-rank mask spectral bound (`\label{lem:uniform}`,
   `RMCGoodEvent.lowRank_centeredObsOp_le`).
2. Leave-one-out vector and `r × r` matrix Bernstein bounds (`RMCGoodEvent.vec_bernstein_loo_le`,
   `RMCGoodEvent.mat_bernstein_loo_le`), covering all indices `i` including `colLOO k₀`.
3. Degree-weighted outer-product spectral bound (`degree_weighted_outer_spectralNorm_le`,
   `main.tex:989–1001`).
4. Row-level and Frobenius `\label{lem:bound2}` consequences (`row_centeredObsLOO_outer_bound2_le`,
   `frob_centeredObs_outer_bound2_le`, `main.tex:831–842, 1026–1033`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped Matrix.Norms.L2Operator

section GoodEventConsequences

/-- Rank-one outer-product spectral norm bound:
$\lVert u v^{\mathsf{T}}\rVert_2 \le \lVert u\rVert_2 \lVert v\rVert_2$. -/
theorem spectralNorm_vecMulVec_le_rowL2Norm {n r₁ r₂ : ℕ}
    (B : Matrix (Fin n) (Fin r₁) ℝ) (C : Matrix (Fin n) (Fin r₂) ℝ) (k : Fin n) :
    Matrix.spectralNorm (Matrix.vecMulVec (B k) (C k)) ≤ B.rowL2Norm k * C.rowL2Norm k := by
  refine (spectralNorm_le_frobNorm _).trans ?_
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (B.rowL2Norm_nonneg k) (C.rowL2Norm_nonneg k))).mp ?_
  rw [frobNorm_sq_eq_sum_sq, mul_pow, B.rowL2Norm_sq, C.rowL2Norm_sq, Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.vecMulVec_apply]; ring

private lemma inv_p_le_two_log_div_p {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    1 / p ≤ 2 * (Real.log n / p) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2n : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hlogn : (1 : ℝ) / 2 ≤ Real.log n :=
    hlog2.trans (Real.log_le_log zero_lt_two h2n)
  calc 1 / p = 2 * ((1 / 2) / p) := by ring
    _ ≤ 2 * (Real.log n / p) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogn hp.le) zero_le_two

private lemma abs_one_sub_ite_div_p_le {b : Bool} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |1 - (if b then (1 : ℝ) else 0) / p| ≤ 1 / p := by
  have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  cases b
  · simpa using h1p
  · simp only [↓reduceIte]
    rw [abs_of_nonpos (sub_nonpos.mpr h1p)]
    linarith

/-- Uniform low-rank mask spectral bound: under `RMCGoodEvent`, any matrix
`A` of rank at most `k` satisfies
$\lVert \mathcal{H}_\Omega(A)\rVert_2 \le c_5 \sqrt{\frac{k n \log n}{p}} \lVert A\rVert_\infty$. -/
theorem RMCGoodEvent.lowRank_centeredObsOp_le {n r : ℕ} {P : RMCProblem n r}
    {Ω : Fin n → Fin n → Bool} {T : ℝ → ℝ → ℝ} {p β γ : ℝ} {T_max : ℕ} {c₄ c₅ C₁₀ : ℝ}
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hrank : A.rank ≤ k) :
    Matrix.spectralNorm (centeredObsOp Ω p A) ≤
      c₅ * Real.sqrt ((k : ℝ) * n * Real.log n / p) * maxAbsNorm A := by
  rw [rmcGoodEvent_def] at hgood
  let H1 : Matrix (Fin n) (Fin n) ℝ := centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ))
  have hhad : centeredObsOp Ω p A = A ⊙ H1 := by
    ext i j; simp [H1, centeredObsOp_apply, mul_comm]
  have h1 : Matrix.spectralNorm (A ⊙ H1) ≤ Real.sqrt k * maxAbsNorm A * Matrix.spectralNorm H1 := by
    rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm]
    exact Matrix.l2_opNorm_hadamard_le_sqrt_rank_mul_max_abs A H1 hrank (maxAbsNorm_nonneg A)
      (abs_apply_le_maxAbsNorm A)
  rw [hhad]
  calc Matrix.spectralNorm (A ⊙ H1)
      ≤ Real.sqrt k * maxAbsNorm A * Matrix.spectralNorm H1 := h1
    _ ≤ Real.sqrt k * maxAbsNorm A * (c₅ * Real.sqrt (n * Real.log n / p)) :=
        mul_le_mul_of_nonneg_left hgood.2.1 (mul_nonneg (Real.sqrt_nonneg _) (maxAbsNorm_nonneg A))
    _ = c₅ * (Real.sqrt k * Real.sqrt (n * Real.log n / p)) * maxAbsNorm A := by ring
    _ = c₅ * Real.sqrt ((k : ℝ) * n * Real.log n / p) * maxAbsNorm A := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg k),
          show (k : ℝ) * (n * Real.log n / p) = (k : ℝ) * n * Real.log n / p by ring]

private lemma vec_bernstein_loo_aux {n r : ℕ} (Ω' : Fin n → Fin n → Bool)
    {p C₁₀ : ℝ} (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC₁₀ : 21 ≤ C₁₀)
    (Z : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) (Fin r) ℝ) (m : Fin n)
    (hbase : (centeredObsOp Ω' p Z * W).rowL2Norm m ≤
      (C₁₀ / 2) * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
        (Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm)
    {i' : Fin (2 * n + 1)} (hi' : i' ≠ rowLOO m) :
    (centeredObsOpLOO Ω' p i' Z * W).rowL2Norm m ≤
      C₁₀ * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
        (Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm := by
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hZ_nn := maxAbsNorm_nonneg Z
  have hZr_nn := Z.maxRowEuclideanNorm_nonneg
  have hW_nn := W.maxRowEuclideanNorm_nonneg
  rcases looIdx_cases i' with rfl | ⟨j, rfl⟩ | ⟨k₀, rfl⟩
  · rw [centeredObsOpLOO_zero]
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hW_nn)
  · have hmj : m ≠ j := fun h ↦ hi' (congrArg rowLOO h.symm)
    have hrow_eq : (centeredObsOpLOO Ω' p (rowLOO j) Z * W) m = (centeredObsOp Ω' p Z * W) m := by
      ext l; simp [Matrix.mul_apply, hmj]
    have hnorm_eq : (centeredObsOpLOO Ω' p (rowLOO j) Z * W).rowL2Norm m =
        (centeredObsOp Ω' p Z * W).rowL2Norm m := by
      rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def, hrow_eq]
    rw [hnorm_eq]
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hW_nn)
  · let singleK : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun a b ↦ if b = k₀ then centeredObsOp Ω' p Z a b else 0
    have hsplit : centeredObsOpLOO Ω' p (colLOO k₀) Z * W =
        centeredObsOp Ω' p Z * W - singleK * W := by
      rw [← Matrix.sub_mul]
      congr 1; ext a b
      by_cases hb : b = k₀ <;> simp [singleK, hb]
    have hsingle_le : (singleK * W).rowL2Norm m ≤
        (1 / p) * maxAbsNorm Z * W.maxRowEuclideanNorm := by
      have hrow_k : (singleK * W) m = (centeredObsOp Ω' p Z m k₀) • W k₀ := by
        ext l
        rw [Matrix.mul_apply, Finset.sum_eq_single k₀ _ (fun h ↦ absurd (Finset.mem_univ k₀) h)]
        · simp [singleK]
        · intro b _ hbk₀; simp [singleK, hbk₀]
      have h1 : (singleK * W).rowL2Norm m = |centeredObsOp Ω' p Z m k₀| * W.rowL2Norm k₀ := by
        refine (sq_eq_sq₀ ((singleK * W).rowL2Norm_nonneg m)
          (mul_nonneg (abs_nonneg _) (W.rowL2Norm_nonneg k₀))).mp ?_
        rw [(singleK * W).rowL2Norm_sq, mul_pow, sq_abs, W.rowL2Norm_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl := congrFun hrow_k l
        simp only [Pi.smul_apply, smul_eq_mul] at hl
        rw [hl, mul_pow]
      rw [h1, centeredObsOp_apply, abs_mul]
      calc |1 - (if Ω' m k₀ then (1 : ℝ) else 0) / p| * |Z m k₀| * W.rowL2Norm k₀
          ≤ ((1 / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm :=
            mul_le_mul (mul_le_mul (abs_one_sub_ite_div_p_le hp0 hp1)
              (abs_apply_le_maxAbsNorm Z m k₀) (abs_nonneg _) (by positivity))
              (W.rowL2Norm_le_maxRowEuclideanNorm k₀) (W.rowL2Norm_nonneg k₀) (by positivity)
        _ = (1 / p) * maxAbsNorm Z * W.maxRowEuclideanNorm := by ring
    have hsub_row : (centeredObsOp Ω' p Z * W - singleK * W).rowL2Norm m ≤
        (centeredObsOp Ω' p Z * W).rowL2Norm m + (singleK * W).rowL2Norm m := by
      rw [sub_eq_add_neg]
      exact ((centeredObsOp Ω' p Z * W).rowL2Norm_add_le (-(singleK * W)) m).trans_eq
        (by rw [Matrix.rowL2Norm_neg])
    rw [hsplit]
    have h1p := inv_p_le_two_log_div_p hn hp0
    have hsingle_log : (singleK * W).rowL2Norm m ≤
        2 * ((Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm :=
      hsingle_le.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1p hZ_nn) hW_nn).trans_eq (by ring))
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm := by positivity
    have hC_half : C₁₀ / 2 + 2 ≤ C₁₀ := by linarith
    calc (centeredObsOp Ω' p Z * W - singleK * W).rowL2Norm m
        ≤ (centeredObsOp Ω' p Z * W).rowL2Norm m + (singleK * W).rowL2Norm m := hsub_row
      _ ≤ (C₁₀ / 2) * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
            (Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm +
          2 * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
            (Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm :=
          add_le_add hbase (hsingle_log.trans (mul_le_mul_of_nonneg_right (by linarith) hW_nn))
      _ = (C₁₀ / 2 + 2) * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
            (Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm := by ring
      _ ≤ C₁₀ * (Real.sqrt (Real.log n / p) * Z.maxRowEuclideanNorm +
            (Real.log n / p) * maxAbsNorm Z) * W.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_half (by positivity)) hW_nn

/-- Leave-one-out vector Bernstein consequences of `RMCGoodEvent` (`main.tex:541, 616, 745, 1044`)
for all `i ≠ rowLOO m` (including `i = 0` and `i = colLOO k₀`) and symmetrically for `i ≠ colLOO m`.
-/
theorem RMCGoodEvent.vec_bernstein_loo_le {n r : ℕ} {P : RMCProblem n r}
    {Ω : Fin n → Fin n → Bool} {T : ℝ → ℝ → ℝ} {p β γ : ℝ} {T_max : ℕ} {c₄ c₅ C₁₀ : ℝ}
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    {t : ℕ} (ht : t < T_max) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC₁₀ : 21 ≤ C₁₀)
    (m : Fin n) :
    (∀ i : Fin (2 * n + 1), i ≠ rowLOO m →
      let Zrow := rmcLooL P.Lstar P.Sstar Ω T p β γ r (rowLOO m) t - P.Lstar
      let Vrow := rmcLooV P Ω T p β γ (rowLOO m) (t + 1)
      (centeredObsOpLOO Ω p i Zrow * Vrow).rowL2Norm m ≤
        C₁₀ * (Real.sqrt (Real.log n / p) * Zrow.maxRowEuclideanNorm +
          (Real.log n / p) * maxAbsNorm Zrow) * Vrow.maxRowEuclideanNorm) ∧
    (∀ i : Fin (2 * n + 1), i ≠ colLOO m →
      let Zcol := (rmcLooL P.Lstar P.Sstar Ω T p β γ r (colLOO m) t - P.Lstar)ᵀ
      let Ucol := rmcLooU P Ω T p β γ (colLOO m) (t + 1)
      ((centeredObsOpLOO Ω p i
          (rmcLooL P.Lstar P.Sstar Ω T p β γ r (colLOO m) t - P.Lstar))ᵀ * Ucol).rowL2Norm m ≤
        C₁₀ * (Real.sqrt (Real.log n / p) * Zcol.maxRowEuclideanNorm +
          (Real.log n / p) * maxAbsNorm Zcol) * Ucol.maxRowEuclideanNorm) := by
  rw [rmcGoodEvent_def] at hgood
  obtain ⟨hv_row, hv_col⟩ := hgood.2.2.2.1 t ht m
  refine ⟨fun i hi ↦ vec_bernstein_loo_aux Ω hn hp0 hp1 hC₁₀ _ _ m hv_row hi,
    fun i hi ↦ ?_⟩
  intro Zcol Ucol
  have hswap_ne : swapLOO i ≠ rowLOO m := by
    intro h
    apply hi
    have := congrArg swapLOO h
    rwa [swapLOO_swapLOO, swapLOO_rowLOO] at this
  rw [centeredObsOpLOO_transpose]
  exact vec_bernstein_loo_aux (fun j k ↦ Ω k j) hn hp0 hp1 hC₁₀ Zcol Ucol m hv_col hswap_ne

private lemma mat_bernstein_loo_aux {n r : ℕ} (Ω' : Fin n → Fin n → Bool)
    {p C₁₀ : ℝ} (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC₁₀ : 21 ≤ C₁₀)
    (B C : Matrix (Fin n) (Fin r) ℝ) (m : Fin n)
    (hbase : Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω' p (fun _ ↦ true) m * C) ≤
      (C₁₀ / 2) * (Real.sqrt (Real.log n / p) *
          max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
        (Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm))
    {mask : Fin n → Bool}
    (hmask : mask = (fun _ ↦ true) ∨ ∃ k₀ : Fin n, mask = fun k ↦ k != k₀) :
    Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω' p mask m * C) ≤
      C₁₀ * (Real.sqrt (Real.log n / p) *
          max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
        (Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) := by
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hB_nn := B.maxRowEuclideanNorm_nonneg
  have hC_nn := C.maxRowEuclideanNorm_nonneg
  have hmax_nn : 0 ≤ max C.maxRowEuclideanNorm B.maxRowEuclideanNorm := le_max_of_le_left hC_nn
  rcases hmask with rfl | ⟨k₀, rfl⟩
  · exact hbase.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hdiff : Bᵀ * rowCenteredDiag Ω' p (fun k ↦ k != k₀) m * C =
        Bᵀ * rowCenteredDiag Ω' p (fun _ ↦ true) m * C -
          (1 - (if Ω' m k₀ then (1 : ℝ) else 0) / p) • Matrix.vecMulVec (B k₀) (C k₀) := by
      rw [rowCenteredDiag_transpose_mul_eq, rowCenteredDiag_transpose_mul_eq, eq_sub_iff_add_eq]
      have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
        (fun k ↦ (1 - (if Ω' m k then (1 : ℝ) else 0) / p) • Matrix.vecMulVec (B k) (C k))
        (Finset.mem_univ k₀)).symm
      simp only [↓reduceIte]
      rw [hsplit, add_comm]
      congr 1
      rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
        (f := fun k ↦ (if (k != k₀) = true then 1 - (if Ω' m k then (1 : ℝ) else 0) / p else 0) •
          Matrix.vecMulVec (B k) (C k)) (Finset.mem_univ k₀)]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      simp [hk_ne]
    have hr1 : Matrix.spectralNorm
        ((1 - (if Ω' m k₀ then (1 : ℝ) else 0) / p) • Matrix.vecMulVec (B k₀) (C k₀)) ≤
        2 * ((Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) := by
      rw [Matrix.spectralNorm_smul]
      calc |1 - (if Ω' m k₀ then (1 : ℝ) else 0) / p| *
              Matrix.spectralNorm (Matrix.vecMulVec (B k₀) (C k₀))
          ≤ (1 / p) * (B.rowL2Norm k₀ * C.rowL2Norm k₀) :=
            mul_le_mul (abs_one_sub_ite_div_p_le hp0 hp1)
              (spectralNorm_vecMulVec_le_rowL2Norm B C k₀) (Matrix.spectralNorm_nonneg _)
              (by positivity)
        _ ≤ (2 * (Real.log n / p)) * (B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) :=
            mul_le_mul (inv_p_le_two_log_div_p hn hp0)
              (mul_le_mul (B.rowL2Norm_le_maxRowEuclideanNorm k₀)
                (C.rowL2Norm_le_maxRowEuclideanNorm k₀) (C.rowL2Norm_nonneg _) hB_nn)
              (mul_nonneg (B.rowL2Norm_nonneg _) (C.rowL2Norm_nonneg _)) (by positivity)
        _ = 2 * ((Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) := by ring
    rw [hdiff]
    have hC_half : C₁₀ / 2 + 2 ≤ C₁₀ := by linarith
    calc Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω' p (fun _ ↦ true) m * C -
            (1 - (if Ω' m k₀ then (1 : ℝ) else 0) / p) • Matrix.vecMulVec (B k₀) (C k₀))
        ≤ Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω' p (fun _ ↦ true) m * C) +
            Matrix.spectralNorm
              ((1 - (if Ω' m k₀ then (1 : ℝ) else 0) / p) • Matrix.vecMulVec (B k₀) (C k₀)) :=
          Matrix.spectralNorm_sub_le _ _
      _ ≤ (C₁₀ / 2) * (Real.sqrt (Real.log n / p) *
              max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
            (Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) +
          2 * (Real.sqrt (Real.log n / p) *
              max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
            (Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) := by
          refine add_le_add hbase (hr1.trans ?_)
          have : 0 ≤ Real.sqrt (Real.log n / p) *
              max C.maxRowEuclideanNorm B.maxRowEuclideanNorm := by positivity
          linarith
      _ = (C₁₀ / 2 + 2) * (Real.sqrt (Real.log n / p) *
              max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
            (Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) := by ring
      _ ≤ C₁₀ * (Real.sqrt (Real.log n / p) *
              max C.maxRowEuclideanNorm B.maxRowEuclideanNorm +
            (Real.log n / p) * B.maxRowEuclideanNorm * C.maxRowEuclideanNorm) :=
          mul_le_mul_of_nonneg_right hC_half (by positivity)

/-- Leave-one-out `r × r` matrix Bernstein consequences of `RMCGoodEvent` (`main.tex:802, 1009`)
covering both `mask = fun _ ↦ true` and `mask = fun k ↦ k != k₀`. -/
theorem RMCGoodEvent.mat_bernstein_loo_le {n r : ℕ} {P : RMCProblem n r}
    {Ω : Fin n → Fin n → Bool} {T : ℝ → ℝ → ℝ} {p β γ : ℝ} {T_max : ℕ} {c₄ c₅ C₁₀ : ℝ}
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < T_max) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hC₁₀ : 21 ≤ C₁₀) (m : Fin n) {mask : Fin n → Bool}
    (hmask : mask = (fun _ ↦ true) ∨ ∃ k₀ : Fin n, mask = fun k ↦ k != k₀) :
    (let Vt := rmcLooV P Ω T p β γ (rowLOO m) t
      let Vt1 := rmcLooV P Ω T p β γ (rowLOO m) (t + 1)
      Matrix.spectralNorm (Vtᵀ * rowCenteredDiag Ω p mask m * Vt1) ≤
        C₁₀ * (Real.sqrt (Real.log n / p) *
            max Vt1.maxRowEuclideanNorm Vt.maxRowEuclideanNorm +
          (Real.log n / p) * Vt.maxRowEuclideanNorm * Vt1.maxRowEuclideanNorm)) ∧
    (let Ut := rmcLooU P Ω T p β γ (colLOO m) t
      let Ut1 := rmcLooU P Ω T p β γ (colLOO m) (t + 1)
      Matrix.spectralNorm (Utᵀ * rowCenteredDiag (fun j k ↦ Ω k j) p mask m * Ut1) ≤
        C₁₀ * (Real.sqrt (Real.log n / p) *
            max Ut1.maxRowEuclideanNorm Ut.maxRowEuclideanNorm +
          (Real.log n / p) * Ut.maxRowEuclideanNorm * Ut1.maxRowEuclideanNorm)) := by
  rw [rmcGoodEvent_def] at hgood
  obtain ⟨hm_row, hm_col⟩ := hgood.2.2.2.2 t ht1 ht m
  exact ⟨mat_bernstein_loo_aux Ω hn hp0 hp1 hC₁₀ _ _ m hm_row hmask,
    mat_bernstein_loo_aux (fun j k ↦ Ω k j) hn hp0 hp1 hC₁₀ _ _ m hm_col hmask⟩

/-- Deterministic degree-weighted outer-product bound (`main.tex:989–1001`): if row `j` of `Ω'` has
at most `2 * p * n` observed entries (`0 < p ≤ 1`), then
$\lVert X^{\mathsf{T}} H^{(j)} Y\rVert_2 \le 3 n \lVert X\rVert_{2,\infty}
\lVert Y\rVert_{2,\infty}$. -/
theorem degree_weighted_outer_spectralNorm_le {n r : ℕ} (Ω' : Fin n → Fin n → Bool)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (j : Fin n)
    (hdeg : ((Finset.univ.filter fun k : Fin n ↦ Ω' j k = true).card : ℝ) ≤ 2 * p * n)
    (X Y : Matrix (Fin n) (Fin r) ℝ) :
    Matrix.spectralNorm (Xᵀ * rowCenteredDiag Ω' p (fun _ ↦ true) j * Y) ≤
      3 * n * X.maxRowEuclideanNorm * Y.maxRowEuclideanNorm := by
  rw [rowCenteredDiag_transpose_mul_eq]
  have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  have htri : Matrix.spectralNorm (∑ k : Fin n,
        (if true then 1 - (if Ω' j k then (1 : ℝ) else 0) / p else 0) •
          Matrix.vecMulVec (X k) (Y k)) ≤
      ∑ k : Fin n, |1 - (if Ω' j k then (1 : ℝ) else 0) / p| *
        (X.maxRowEuclideanNorm * Y.maxRowEuclideanNorm) := by
    rw [Matrix.spectralNorm_eq_l2OpNorm]
    calc ‖∑ k : Fin n, (if true then 1 - (if Ω' j k then (1 : ℝ) else 0) / p else 0) •
            Matrix.vecMulVec (X k) (Y k)‖
        ≤ ∑ k : Fin n, ‖(1 - (if Ω' j k then (1 : ℝ) else 0) / p) •
            Matrix.vecMulVec (X k) (Y k)‖ := by simpa using norm_sum_le _ _
      _ ≤ ∑ k : Fin n, |1 - (if Ω' j k then (1 : ℝ) else 0) / p| *
            (X.maxRowEuclideanNorm * Y.maxRowEuclideanNorm) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, ← Matrix.spectralNorm_eq_l2OpNorm]
          exact mul_le_mul_of_nonneg_left
            ((spectralNorm_vecMulVec_le_rowL2Norm X Y k).trans
              (mul_le_mul (X.rowL2Norm_le_maxRowEuclideanNorm k)
                (Y.rowL2Norm_le_maxRowEuclideanNorm k) (Y.rowL2Norm_nonneg _)
                X.maxRowEuclideanNorm_nonneg))
            (abs_nonneg _)
  have hw_sum : ∑ k : Fin n, |1 - (if Ω' j k then (1 : ℝ) else 0) / p| ≤ 3 * n := by
    have hpt (k : Fin n) : |1 - (if Ω' j k then (1 : ℝ) else 0) / p| ≤
        1 + (if Ω' j k = true then (1 / p) else 0) := by
      cases h : Ω' j k
      · simp
      · simp only [↓reduceIte]
        rw [abs_of_nonpos (sub_nonpos.mpr h1p)]
        linarith
    calc ∑ k : Fin n, |1 - (if Ω' j k then (1 : ℝ) else 0) / p|
        ≤ ∑ k : Fin n, (1 + if Ω' j k = true then (1 / p) else 0) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (n : ℝ) + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ Ω' j k = true), (1 / p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter]; simp
      _ = (n : ℝ) + ((Finset.univ.filter fun k : Fin n ↦ Ω' j k = true).card : ℝ) * (1 / p) := by
          simp
      _ ≤ (n : ℝ) + (2 * p * n) * (1 / p) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hdeg (by positivity))
      _ = 3 * n := by field_simp [hp0.ne']; ring
  refine htri.trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hw_sum
    (mul_nonneg X.maxRowEuclideanNorm_nonneg Y.maxRowEuclideanNorm_nonneg)).trans_eq (by ring)

/-- Row-level `\label{lem:bound2}` consequence for $\widetilde{T}_{2c}$ (`main.tex:831–842`),
handling all `i' ≠ rowLOO m` (including `colLOO k₀`). -/
theorem row_centeredObsLOO_outer_bound2_le {n r : ℕ} (Ω' : Fin n → Fin n → Bool) (p : ℝ)
    {i' : Fin (2 * n + 1)} {m : Fin n} (hi' : i' ≠ rowLOO m)
    (A C D : Matrix (Fin n) (Fin r) ℝ) :
    (centeredObsOpLOO Ω' p i' (A * Cᵀ) * D).rowL2Norm m ≤
      Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
        A.maxRowEuclideanNorm * frobNorm C * D.maxRowEuclideanNorm := by
  have hfull (C₀ : Matrix (Fin n) (Fin r) ℝ) (hC₀ : frobNorm C₀ ≤ frobNorm C) :
      (centeredObsOp Ω' p (A * C₀ᵀ) * D).rowL2Norm m ≤
        Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
          A.maxRowEuclideanNorm * frobNorm C * D.maxRowEuclideanNorm := by
    let v := centeredObsOp Ω' p (A * C₀ᵀ) * D
    by_cases hv : v.rowL2Norm m = 0
    · rw [hv]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _)
        A.maxRowEuclideanNorm_nonneg) (frobNorm_nonneg C)) D.maxRowEuclideanNorm_nonneg
    · have hv_pos : 0 < v.rowL2Norm m := lt_of_le_of_ne (v.rowL2Norm_nonneg m) (Ne.symm hv)
      let B : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j l ↦ if j = m then v m l else 0
      have hB_frob : frobNorm B = v.rowL2Norm m := by
        refine (sq_eq_sq₀ (frobNorm_nonneg B) (v.rowL2Norm_nonneg m)).mp ?_
        rw [frobNorm_sq_eq_sum_sq, v.rowL2Norm_sq]
        rw [Finset.sum_eq_single m _ (fun h ↦ absurd (Finset.mem_univ m) h)]
        · simp [B]
        · intro j _ hjm; simp [B, hjm]
      have hsq_eq : v.rowL2Norm m ^ 2 =
          ∑ j : Fin n, ∑ k : Fin n, centeredObsOp Ω' p (A * C₀ᵀ) j k * (B * Dᵀ) j k := by
        rw [Finset.sum_eq_single m _ (fun h ↦ absurd (Finset.mem_univ m) h)]
        · rw [v.rowL2Norm_sq]
          calc ∑ l : Fin r, v m l ^ 2
              = ∑ l : Fin r, (∑ k : Fin n, centeredObsOp Ω' p (A * C₀ᵀ) m k * D k l) * v m l := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                change v m l ^ 2 = v m l * v m l
                exact sq (v m l)
            _ = ∑ k : Fin n, ∑ l : Fin r, centeredObsOp Ω' p (A * C₀ᵀ) m k * (v m l * D k l) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
            _ = ∑ k : Fin n, centeredObsOp Ω' p (A * C₀ᵀ) m k * (B * Dᵀ) m k := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [← Finset.mul_sum]; simp [B, Matrix.mul_apply]
        · intro j _ hjm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hBD0 : (B * Dᵀ) j k = 0 := by simp [B, Matrix.mul_apply, hjm]
          rw [hBD0, mul_zero]
      have hin := inner_centeredObs_outer_le Ω' p A B C₀ D
      rw [← hsq_eq, abs_of_nonneg (sq_nonneg _), hB_frob] at hin
      have hin_sq : v.rowL2Norm m * v.rowL2Norm m ≤
          Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
            (A.maxRowEuclideanNorm * v.rowL2Norm m) * (frobNorm C₀ * D.maxRowEuclideanNorm) := by
        linarith [sq (v.rowL2Norm m), hin]
      have hin' : v.rowL2Norm m * v.rowL2Norm m ≤
          (Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
            A.maxRowEuclideanNorm * frobNorm C * D.maxRowEuclideanNorm) * v.rowL2Norm m := by
        refine hin_sq.trans ?_
        have h1 : frobNorm C₀ * D.maxRowEuclideanNorm ≤ frobNorm C * D.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hC₀ D.maxRowEuclideanNorm_nonneg
        calc Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
                (A.maxRowEuclideanNorm * v.rowL2Norm m) * (frobNorm C₀ * D.maxRowEuclideanNorm)
            ≤ Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
                (A.maxRowEuclideanNorm * v.rowL2Norm m) *
                (frobNorm C * D.maxRowEuclideanNorm) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (Matrix.spectralNorm_nonneg _)
                (mul_nonneg A.maxRowEuclideanNorm_nonneg hv_pos.le))
          _ = (Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
                A.maxRowEuclideanNorm * frobNorm C * D.maxRowEuclideanNorm) * v.rowL2Norm m := by
              ring
      exact le_of_mul_le_mul_right hin' hv_pos
  rcases looIdx_cases i' with rfl | ⟨j, rfl⟩ | ⟨k₀, rfl⟩
  · rw [centeredObsOpLOO_zero]; exact hfull C le_rfl
  · have hmj : m ≠ j := fun h ↦ hi' (congrArg rowLOO h.symm)
    have hrow : (centeredObsOpLOO Ω' p (rowLOO j) (A * Cᵀ) * D) m =
        (centeredObsOp Ω' p (A * Cᵀ) * D) m := by
      ext l; simp [Matrix.mul_apply, hmj]
    have hnorm : (centeredObsOpLOO Ω' p (rowLOO j) (A * Cᵀ) * D).rowL2Norm m =
        (centeredObsOp Ω' p (A * Cᵀ) * D).rowL2Norm m := by
      rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def, hrow]
    rw [hnorm]; exact hfull C le_rfl
  · let C' : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun k l ↦ if k = k₀ then 0 else C k l
    have heq : centeredObsOpLOO Ω' p (colLOO k₀) (A * Cᵀ) = centeredObsOp Ω' p (A * C'ᵀ) := by
      ext j k
      by_cases hk : k = k₀ <;> simp [C', Matrix.mul_apply, hk, centeredObsOp_apply]
    have hC'_le : frobNorm C' ≤ frobNorm C := by
      refine (sq_le_sq₀ (frobNorm_nonneg C') (frobNorm_nonneg C)).mp ?_
      rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
      by_cases hk : k = k₀ <;> simp [C', hk, sq_nonneg]
    rw [heq]; exact hfull C' hC'_le

/-- Frobenius `\label{lem:bound2}` consequence for $\widetilde{B}_3$ (`main.tex:1026–1033`). -/
theorem frob_centeredObs_outer_bound2_le {n r : ℕ} (Ω' : Fin n → Fin n → Bool) (p : ℝ)
    (A C D : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm (centeredObsOp Ω' p (A * Cᵀ) * D) ≤
      Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
        A.maxRowEuclideanNorm * frobNorm C * D.maxRowEuclideanNorm := by
  let B := centeredObsOp Ω' p (A * Cᵀ) * D
  by_cases hB : frobNorm B = 0
  · change frobNorm B ≤ _
    rw [hB]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _)
      A.maxRowEuclideanNorm_nonneg) (frobNorm_nonneg C)) D.maxRowEuclideanNorm_nonneg
  · have hB_pos : 0 < frobNorm B := lt_of_le_of_ne (frobNorm_nonneg B) (Ne.symm hB)
    have hsq_eq : frobNorm B ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, centeredObsOp Ω' p (A * Cᵀ) i j * (B * Dᵀ) i j := by
      rw [frobNorm_sq_eq_sum_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ l : Fin r, B i l ^ 2
          = ∑ l : Fin r, (∑ j : Fin n, centeredObsOp Ω' p (A * Cᵀ) i j * D j l) * B i l := by
            refine Finset.sum_congr rfl fun l _ ↦ sq (B i l)
        _ = ∑ j : Fin n, ∑ l : Fin r, centeredObsOp Ω' p (A * Cᵀ) i j * (B i l * D j l) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ j : Fin n, centeredObsOp Ω' p (A * Cᵀ) i j * (B * Dᵀ) i j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]; simp [Matrix.mul_apply]
    have hin := inner_centeredObs_outer_le Ω' p A B C D
    rw [← hsq_eq, abs_of_nonneg (sq_nonneg _)] at hin
    exact le_of_mul_le_mul_right (by linarith [sq (frobNorm B)]) hB_pos

end GoodEventConsequences

end Papers.arxiv_2407_19446
