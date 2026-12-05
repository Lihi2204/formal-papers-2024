module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00655.Defs

import Papers.arxiv_2404_00655.GolubKahanTermination
import Mathlib.Analysis.Matrix.PosDef

/-!
# Approximate SVE/GSVD Tuples and Residual Bounds

This module formalizes Section 5.1 and Algorithm 2 of `arXiv:2404.00655v1` under standard Lean
axioms:

1. Approximate GSVD quantities `approxGSVDS`, `approxGSVDPA`, `approxGSVDX`, residual norm
   `gsvdResidualNorm`, and filtered output `ggkbGSVDApproxList` (`\label{alg:GSVD}`).
2. Approximate SVE residual identities (`sve_approx_residuals`, `\label{thm:sve_appr}`).
3. Approximate GSVD generalized-eigenvalue residual identity (`gsvd_approx_residual`,
   `\label{coro:gsvd_appr}`, Eq. (5.4)) and scaling-invariant relative residual norm upper bound
   (`gsvd_approx_rel_residual_bound`, `\label{res}`, Eq. (5.6)).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Section 5.1 (`\label{svd_B}`, `\label{thm:sve_appr}`, `\label{coro:gsvd_appr}`, `\label{res}`,
`\label{alg:GSVD}`).
-/

public section

namespace Papers.arxiv_2404_00655

open scoped Matrix

/-! ### 1. Approximate SVE / GSVD Tuples and Algorithm 2 Output -/

/-- Approximate sine factor $\bar{s}_i^{(k)} = \sqrt{1 - (\theta_i^{(k)})^2}$. -/
@[expose] noncomputable def approxGSVDS {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.sqrt (1 - θ i ^ 2)

/-- Definitional expansion of `approxGSVDS`. -/
theorem approxGSVDS_def {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) :
    approxGSVDS θ i = Real.sqrt (1 - θ i ^ 2) := rfl

@[simp, grind =]
theorem approxGSVDS_sq {k : ℕ} {θ : Fin k → ℝ} {i : Fin k} (hθ : θ i ^ 2 ≤ 1) :
    approxGSVDS θ i ^ 2 = 1 - θ i ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hθ)

/-- Approximate left generalized singular vector $\bar{p}_{A,i}^{(k)} = U_{k+1} y_i^{(k)}$. -/
@[expose] noncomputable def approxGSVDPA {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (i : Fin k) : Fin m → ℝ :=
  ggkbUMat A M 1 b (k + 1) *ᵥ (fun r ↦ Y_k r i)

/-- Definitional expansion of `approxGSVDPA`. -/
theorem approxGSVDPA_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (i : Fin k) :
    approxGSVDPA A M b Y_k i = ggkbUMat A M 1 b (k + 1) *ᵥ (fun r ↦ Y_k r i) := rfl

@[simp, grind =]
theorem approxGSVDPA_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (i : Fin k) (r : Fin m) :
    approxGSVDPA A M b Y_k i r = ∑ j : Fin (k + 1), ggkbU A M 1 b j.1 r * Y_k j i := rfl

/-- Approximate right generalized singular vector $\bar{x}_i^{(k)} = V_k h_i^{(k)}$. -/
@[expose] noncomputable def approxGSVDX {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (H_k : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) : Fin n → ℝ :=
  ggkbVMat A M 1 b k *ᵥ (fun r ↦ H_k r i)

/-- Definitional expansion of `approxGSVDX`. -/
theorem approxGSVDX_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (H_k : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    approxGSVDX A M b H_k i = ggkbVMat A M 1 b k *ᵥ (fun r ↦ H_k r i) := rfl

@[simp, grind =]
theorem approxGSVDX_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (H_k : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) (r : Fin n) :
    approxGSVDX A M b H_k i r = ∑ j : Fin k, ggkbV A M 1 b j.1 r * H_k j i := rfl

/-- Residual norm $\|r_i^{(k)}\|_2$ of an approximate GSVD tuple `(c, s, pA, x)` (Eq. (5.5)). -/
@[expose] noncomputable def gsvdResidualNorm {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (c s : ℝ) (pA : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt
    (‖WithLp.toLp 2 (A *ᵥ x - c • pA)‖ ^ 2 +
      ‖WithLp.toLp 2 (s ^ 2 • ((Aᵀ * A) *ᵥ x) - c ^ 2 • ((Lᵀ * L) *ᵥ x))‖ ^ 2)

/-- Definitional expansion of `gsvdResidualNorm`. -/
theorem gsvdResidualNorm_def {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (c s : ℝ) (pA : Fin m → ℝ) (x : Fin n → ℝ) :
    gsvdResidualNorm A L c s pA x =
      Real.sqrt
        (‖WithLp.toLp 2 (A *ᵥ x - c • pA)‖ ^ 2 +
          ‖WithLp.toLp 2 (s ^ 2 • ((Aᵀ * A) *ᵥ x) - c ^ 2 • ((Lᵀ * L) *ᵥ x))‖ ^ 2) := rfl

/-- Filtered list of approximate GSVD tuples $(\bar{c}_i^{(k)}, \bar{s}_i^{(k)},
\bar{p}_{A,i}^{(k)}, \bar{x}_i^{(k)})$ emitted by `Algorithm 2` (`\label{alg:GSVD}`)
for tolerance `tol`. -/
@[expose] noncomputable def ggkbGSVDApproxList {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (H_k : Matrix (Fin k) (Fin k) ℝ)
    (θ : Fin k → ℝ) (tol : ℝ) : List (ℝ × ℝ × (Fin m → ℝ) × (Fin n → ℝ)) :=
  (List.finRange k).filterMap fun i ↦
    let km : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2) Nat.one_pos⟩
    if ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k * |H_k km i| < tol then
      some (θ i, approxGSVDS θ i, approxGSVDPA A M b Y_k i, approxGSVDX A M b H_k i)
    else none

/-- Definitional expansion of `ggkbGSVDApproxList`. -/
theorem ggkbGSVDApproxList_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (H_k : Matrix (Fin k) (Fin k) ℝ)
    (θ : Fin k → ℝ) (tol : ℝ) :
    ggkbGSVDApproxList A M b Y_k H_k θ tol =
      (List.finRange k).filterMap fun i ↦
        let km : Fin k :=
          ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2) Nat.one_pos⟩
        if ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k * |H_k km i| < tol then
          some (θ i, approxGSVDS θ i, approxGSVDPA A M b Y_k i, approxGSVDX A M b H_k i)
        else none := rfl

/-! ### 2. Approximate SVE and GSVD Residual Identities (Theorems 5.1–5.2 and Eq. (5.6)) -/

private lemma col_transpose_mulVec {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) (i : Fin k) : Qᵀ *ᵥ (fun r ↦ Q r i) = Pi.single i 1 := by
  ext a; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
    eq_comm] using congrFun (congrFun hQ a) i

private lemma bidiag_svd_cols {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
    {Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {H_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hB : ggkbBidiag A M 1 b k = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1) (i : Fin k) :
    ggkbBidiag A M 1 b k *ᵥ (fun r ↦ H_k r i) = θ i • (fun r ↦ Y_k r i) ∧
      (ggkbBidiag A M 1 b k)ᵀ *ᵥ (fun r ↦ Y_k r i) = θ i • (fun r ↦ H_k r i) := by
  refine ⟨?_, ?_⟩
  · rw [hB, ← Matrix.mulVec_mulVec, col_transpose_mulVec hH i, ← Matrix.mulVec_mulVec]
    ext r; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]
  · have hBt : (ggkbBidiag A M 1 b k)ᵀ = H_k * Matrix.diagonal θ * Y_kᵀ := by
      rw [hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hBt, ← Matrix.mulVec_mulVec, col_transpose_mulVec hY i, ← Matrix.mulVec_mulVec]
    ext r; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]

private lemma gram_stack_posSemidef_and_proj {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) :
    (Aᵀ * A + Lᵀ * L).PosSemidef ∧
      (Aᵀ * A + Lᵀ * L) * (Aᵀ * A + Lᵀ * L).pinv * Aᵀ = Aᵀ := by
  have hAtA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hLtL : (Lᵀ * L).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  refine ⟨hAtA.add hLtL, ?_⟩
  let M := Aᵀ * A + Lᵀ * L; let P := (1 : Matrix (Fin n) (Fin n) ℝ) - M * M.pinv
  have hMP_symm : (M * M.pinv)ᵀ = M * M.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv M).eq
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_sub, Matrix.transpose_one, hMP_symm]
  have hsum0 : (A * P)ᵀ * (A * P) + (L * P)ᵀ * (L * P) = 0 := by
    calc (A * P)ᵀ * (A * P) + (L * P)ᵀ * (L * P) = Pᵀ * M * P := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = (M - M * M.pinv * M) * P := by rw [hP_symm]; simp [P, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have hAP0 : A * P = 0 := by
    ext i j; have hdiag := congrFun (congrFun hsum0 j) j
    change (∑ k : Fin m, (A * P) k j * (A * P) k j) +
      (∑ k : Fin p, (L * P) k j * (L * P) k j) = 0 at hdiag
    have h1 : 0 ≤ ∑ k : Fin m, (A * P) k j * (A * P) k j :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ ∑ k : Fin p, (L * P) k j * (L * P) k j :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun k _ ↦ mul_self_nonneg ((A * P) k j)).mp (by linarith) i (Finset.mem_univ i))
  have ht := congrArg Matrix.transpose (show A * (M * M.pinv) = A by
    simpa [P, Matrix.mul_sub, Matrix.mul_one] using congrArg (A - ·) hAP0)
  simpa [Matrix.transpose_mul, hMP_symm, Matrix.mul_assoc] using ht

private lemma ggkbAlpha_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : 0 ≤ ggkbAlpha A M 1 b i := by
  cases i <;> [rw [ggkbAlpha_zero]; rw [ggkbAlpha_succ]] <;> exact mNorm_nonneg _ _

private lemma ggkbBeta_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : 0 ≤ ggkbBeta A M 1 b i := by
  cases i <;> [rw [ggkbBeta_zero]; rw [ggkbBeta_succ]] <;> exact mNorm_nonneg _ _

/-- **Theorem 5.1 (`\label{thm:sve_appr}`)**: the approximate SVE triplet
$(\theta_i^{(k)}, \bar{p}_{A,i}^{(k)}, \bar{x}_i^{(k)})$ satisfies
`A *ᵥ approxGSVDX A M b H_k i - θ i • approxGSVDPA A M b Y_k i = 0` and
`inducedOpAdjointVec M 1 A (approxGSVDPA A M b Y_k i) - θ i • approxGSVDX A M b H_k i =`
`(ggkbAlpha A M 1 b k * Y_k (Fin.last k) i) • ggkbV A M 1 b k`. -/
theorem sve_approx_residuals {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (b : Fin m → ℝ)
    {Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {H_k : Matrix (Fin k) (Fin k) ℝ}
    {θ : Fin k → ℝ} (hB : ggkbBidiag A M 1 b k = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1) (i : Fin k) :
    A *ᵥ approxGSVDX A M b H_k i - θ i • approxGSVDPA A M b Y_k i = 0 ∧
      inducedOpAdjointVec M 1 A (approxGSVDPA A M b Y_k i) -
          θ i • approxGSVDX A M b H_k i =
        (ggkbAlpha A M 1 b k * Y_k (Fin.last k) i) • ggkbV A M 1 b k := by
  obtain ⟨_, hAV, hMAtU⟩ := ggkb_matrix_relations hM Matrix.PosDef.one b k
  rw [Matrix.mul_one] at hMAtU
  obtain ⟨hBh, hBty⟩ := bidiag_svd_cols hB hY hH i
  refine ⟨?_, ?_⟩
  · rw [approxGSVDX_def, approxGSVDPA_def, Matrix.mulVec_mulVec, hAV, ← Matrix.mulVec_mulVec,
      hBh, Matrix.mulVec_smul, sub_self]
  · rw [inducedOpAdjointVec_def, Matrix.one_mulVec, approxGSVDPA_def, approxGSVDX_def,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMAtU, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      hBty, Matrix.mulVec_smul, Matrix.smul_mulVec]
    ext row
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ggkbVMat_apply]
    rw [Finset.sum_eq_single (Fin.last k) (fun s _ hs ↦ by simp [hs.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Pi.single_eq_same, mul_one]; ring

/-- **Theorem 5.2 (`\label{coro:gsvd_appr}`, Eq. (5.4))**: for $M = A^\top A + L^\top L$,
the approximate GSVD tuple satisfies
$(\bar{s}_i^{(k)})^2 A^\top A \bar{x}_i^{(k)} - (\bar{c}_i^{(k)})^2 L^\top L \bar{x}_i^{(k)}
= \alpha_{k+1} \beta_{k+1} (e_k^\top h_i^{(k)}) M v_{k+1}$. -/
theorem gsvd_approx_residual {m n p k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (L : Matrix (Fin p) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (b : Fin m → ℝ)
    {Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {H_k : Matrix (Fin k) (Fin k) ℝ}
    {θ : Fin k → ℝ} (hB : ggkbBidiag A M 1 b k = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1)
    (hθ : ∀ j : Fin k, 0 < θ j ∧ θ j ≤ 1) (i : Fin k) :
    approxGSVDS θ i ^ 2 • ((Aᵀ * A) *ᵥ approxGSVDX A M b H_k i) -
        θ i ^ 2 • ((Lᵀ * L) *ᵥ approxGSVDX A M b H_k i) =
      (ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k *
        H_k ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2) Nat.one_pos⟩ i) •
        (M *ᵥ ggkbV A M 1 b k) := by
  obtain ⟨hM_psd, hMMAt⟩ := gram_stack_posSemidef_and_proj A L; rw [← hM] at hM_psd hMMAt
  obtain ⟨hSVE1, hSVE2⟩ := sve_approx_residuals hM_psd b hB hY hH i
  have hs_sq : approxGSVDS θ i ^ 2 = 1 - θ i ^ 2 :=
    approxGSVDS_sq (by nlinarith [(hθ i).1, (hθ i).2])
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hlast_row : θ i * Y_k (Fin.last k) i =
      ggkbBeta A M 1 b k * H_k ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ i := by
    have hrow := congrFun (bidiag_svd_cols hB hY hH i).1 (Fin.last k)
    simp only [Matrix.mulVec, dotProduct, ggkbBidiag_def, Matrix.lsqrBidiagMatrix_apply_last,
      Pi.smul_apply, smul_eq_mul] at hrow
    let km : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    rw [Finset.sum_eq_single km (fun s _ hc ↦ by
      simp [show s.1 + 1 ≠ k from fun h ↦ hc (Fin.ext (by dsimp [km]; omega))])
      (fun h ↦ absurd (Finset.mem_univ km) h)] at hrow
    simpa [show km.1 + 1 = k by dsimp [km]; omega] using hrow.symm
  have hLtL : Lᵀ * L = M - Aᵀ * A := by rw [hM]; abel
  have hAx := sub_eq_zero.mp hSVE1
  have hAtp : Aᵀ *ᵥ approxGSVDPA A M b Y_k i = M *ᵥ (θ i • approxGSVDX A M b H_k i +
      (ggkbAlpha A M 1 b k * Y_k (Fin.last k) i) • ggkbV A M 1 b k) := by
    have h1 := congrArg (M *ᵥ ·) (eq_add_of_sub_eq hSVE2)
    rw [inducedOpAdjointVec_def, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at h1
    change (M * M.pinv * Aᵀ) *ᵥ approxGSVDPA A M b Y_k i = _ at h1; rwa [hMMAt, add_comm] at h1
  calc approxGSVDS θ i ^ 2 • ((Aᵀ * A) *ᵥ approxGSVDX A M b H_k i) -
        θ i ^ 2 • ((Lᵀ * L) *ᵥ approxGSVDX A M b H_k i)
      = (Aᵀ * A) *ᵥ approxGSVDX A M b H_k i - θ i ^ 2 • (M *ᵥ approxGSVDX A M b H_k i) := by
        rw [hs_sq, hLtL, Matrix.sub_mulVec, sub_smul, one_smul, smul_sub]; abel
    _ = θ i • (Aᵀ *ᵥ approxGSVDPA A M b Y_k i) - θ i ^ 2 • (M *ᵥ approxGSVDX A M b H_k i) := by
        rw [← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul]
    _ = (ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k *
          H_k ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ i) • (M *ᵥ ggkbV A M 1 b k) := by
        rw [hAtp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul,
          smul_smul, ← sq, add_sub_cancel_left,
          show θ i * (ggkbAlpha A M 1 b k * Y_k (Fin.last k) i) =
            ggkbAlpha A M 1 b k * (θ i * Y_k (Fin.last k) i) by ring, hlast_row]
        congr 1; ring

/-- Relative residual norm upper bound (Eq. (5.6)):
`gsvdResidualNorm / ‖(Matrix.stackRows A L).toEuclideanLin.toContinuousLinearMap‖ ≤`
`ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k * |H_k ⟨k - 1, _⟩ i|`. -/
theorem gsvd_approx_rel_residual_bound {m n p k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (b : Fin m → ℝ)
    {Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {H_k : Matrix (Fin k) (Fin k) ℝ}
    {θ : Fin k → ℝ} (hB : ggkbBidiag A M 1 b k = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1)
    (hθ : ∀ j : Fin k, 0 < θ j ∧ θ j ≤ 1) (i : Fin k) :
    gsvdResidualNorm A L (θ i) (approxGSVDS θ i) (approxGSVDPA A M b Y_k i)
        (approxGSVDX A M b H_k i) /
        ‖(Matrix.stackRows A L).toEuclideanLin.toContinuousLinearMap‖ ≤
      ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k *
        |H_k ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2) Nat.one_pos⟩ i| := by
  obtain ⟨hM_psd, _⟩ := gram_stack_posSemidef_and_proj A L; rw [← hM] at hM_psd
  obtain ⟨hSVE1, _⟩ := sve_approx_residuals hM_psd b hB hY hH i
  have hres := gsvd_approx_residual L hM b hB hY hH hθ i
  let km : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2) Nat.one_pos⟩
  let K := Matrix.stackRows A L; let v := ggkbV A M 1 b k
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M *ᵥ v)
  let Kv : EuclideanSpace ℝ (Fin (m + p)) := K.toEuclideanLin (WithLp.toLp 2 v)
  have hK_gram : Kᵀ * K = M := by rw [hM]; exact Matrix.transpose_stackRows_mul_stackRows A L
  have hresNorm_eq : gsvdResidualNorm A L (θ i) (approxGSVDS θ i) (approxGSVDPA A M b Y_k i)
      (approxGSVDX A M b H_k i) = ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k * |H_k km i| * ‖z‖ := by
    rw [gsvdResidualNorm_def, hSVE1, hres]
    have h0 : ‖WithLp.toLp 2 (0 : Fin m → ℝ)‖ = 0 := by simp
    have hs : ∀ (a : ℝ) (w : Fin n → ℝ), WithLp.toLp 2 (a • w) = a • WithLp.toLp 2 w :=
      fun _ _ ↦ rfl
    rw [h0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _), hs, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ggkbAlpha_nonneg A M b k),
      abs_of_nonneg (ggkbBeta_nonneg A M b k)]
  have hv_mNorm : mNorm M v ≤ 1 := by
    have h_unit : ∀ w : Fin n → ℝ,
        mNorm M (if mNorm M w = 0 then 0 else (mNorm M w)⁻¹ • w) ≤ 1 := fun w ↦ by
      split_ifs with h0
      · simp
      · have hs_pos : 0 < mNorm M w := lt_of_le_of_ne (mNorm_nonneg _ _) (Ne.symm h0)
        exact (show mNorm M ((mNorm M w)⁻¹ • w) = 1 by
          rw [mNorm_def, mInner_smul_left, mInner_smul_right, ← mul_assoc,
            Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (inv_nonneg.mpr hs_pos.le),
            ← mNorm_def, inv_mul_cancel₀ h0]).le
    dsimp [v]; cases k with
    | zero => rw [ggkbV_zero]; exact h_unit _
    | succ _ => rw [ggkbV_succ]; exact h_unit _
  have hKv_norm_le : ‖Kv‖ ≤ 1 := by
    have hKv_sq : ‖Kv‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hdot : ∑ j : Fin (m + p), ‖Kv j‖ ^ 2 = dotProduct v (M *ᵥ v) := by
        simp only [Real.norm_eq_abs, sq_abs]
        rw [show ∑ j : Fin (m + p), Kv j ^ 2 = dotProduct (K *ᵥ v) (K *ᵥ v) from by
          simp only [dotProduct, sq]; rfl, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
          Matrix.mulVec_mulVec, hK_gram]
      have hnn : 0 ≤ dotProduct v (M *ᵥ v) := by
        simpa [star_trivial] using hM_psd.dotProduct_mulVec_nonneg v
      calc ∑ j : Fin (m + p), ‖Kv j‖ ^ 2 = (mNorm M v) ^ 2 := by
            rw [hdot, mNorm_def, mInner_def, Real.sq_sqrt hnn]
        _ ≤ 1 := by nlinarith [mNorm_nonneg M v]
    nlinarith [norm_nonneg Kv]
  have hMv_le_K : ‖z‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ := by
    have hinner_sq : ‖z‖ ^ 2 = inner ℝ Kv (K.toEuclideanLin z) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Kv,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, z]
      change dotProduct (M *ᵥ v) (M *ᵥ v) = dotProduct (K *ᵥ (M *ᵥ v)) (K *ᵥ v)
      rw [← Matrix.dotProduct_transpose_mulVec M v (M *ᵥ v), hM_psd.isHermitian.isSymm.eq,
        ← hK_gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec K v _]
    have hcs : ‖z‖ ^ 2 ≤ ‖Kv‖ * (‖K.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖) :=
      hinner_sq.le.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (K.toEuclideanLin.toContinuousLinearMap.le_opNorm z) (norm_nonneg Kv)))
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · rw [← hz0]; exact norm_nonneg _
    · have hmul : ‖z‖ * ‖z‖ ≤ (‖Kv‖ * ‖K.toEuclideanLin.toContinuousLinearMap‖) * ‖z‖ := by
        linarith [show ‖z‖ ^ 2 = ‖z‖ * ‖z‖ by ring]
      exact (le_of_mul_le_mul_right hmul hz_pos).trans (by
        simpa using mul_le_mul_of_nonneg_right hKv_norm_le
          (norm_nonneg K.toEuclideanLin.toContinuousLinearMap))
  have hcoeff_nn : 0 ≤ ggkbAlpha A M 1 b k * ggkbBeta A M 1 b k * |H_k km i| :=
    mul_nonneg (mul_nonneg (ggkbAlpha_nonneg A M b k) (ggkbBeta_nonneg A M b k)) (abs_nonneg _)
  dsimp [km] at hresNorm_eq hcoeff_nn; rw [hresNorm_eq]
  rcases eq_or_lt_of_le (norm_nonneg K.toEuclideanLin.toContinuousLinearMap) with hK0 | hK_pos
  · rw [← hK0, div_zero]; exact hcoeff_nn
  · rw [div_le_iff₀ hK_pos]; exact mul_le_mul_of_nonneg_left hMv_le_K hcoeff_nn

end Papers.arxiv_2404_00655
