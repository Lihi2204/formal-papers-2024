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

public import Papers.arxiv_2407_19446.StepBounds

/-!
# Shared Step-3 Davis–Kahan Proximity and Commutator Bounds (`arXiv:2407.19446v2`)

Reusable Step-3 perturbation bounds shared across the base case (Section 4) and the induction step
(Section 5):

* `frobNorm_blockDilation_mul_fromRows_le`: Frobenius norm bound on
  $\widehat{W} \cdot [U^{\mathsf{T}}, V^{\mathsf{T}}]^{\mathsf{T}}$ (`main.tex:583, 877`).
* `frobNorm_rmcLooD_zero_step_le`: Frobenius proximity bound on $D^{t+1,0,m}$
  (`\eqref{eq:WF_init}`, `\eqref{eq:WF_induction}`, `main.tex:582, 876`).
* `frobNorm_rmcLooScomm_zero_step_le`: Frobenius commutator bound on $S^{t+1,m,0}$
  (`\eqref{eq:S_F}`, `main.tex:931`).
* `spectralNorm_rmcLooScomm_step_le`: spectral commutator bound on $S^{t+1,m,i}$
  (`main.tex:822`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

section Step3DavisKahan

/-- Frobenius norm of $\widehat{W} \cdot [U^{\mathsf{T}}, V^{\mathsf{T}}]^{\mathsf{T}}$ is bounded
by $\lVert W V\rVert_{\mathrm{F}} + \lVert W^{\mathsf{T}} U\rVert_{\mathrm{F}}$
(`main.tex:583, 877`). -/
theorem frobNorm_blockDilation_mul_fromRows_le {n r : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm (Matrix.blockDilation W * Matrix.fromRows U V) ≤
      frobNorm (W * V) + frobNorm (Wᵀ * U) := by
  have heq : Matrix.blockDilation W * Matrix.fromRows U V =
      Matrix.fromRows (W * V) (Wᵀ * U) := by
    rw [Matrix.blockDilation_def, show Wᴴ = Wᵀ by ext i j; simp [Matrix.conjTranspose_apply],
      Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero]
  rw [heq]
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))).mp ?_
  rw [frobNorm_fromRows_sq, add_sq]
  linarith [mul_nonneg (frobNorm_nonneg (W * V)) (frobNorm_nonneg (Wᵀ * U))]

private lemma halfScale_rmcLooF_inner_eq {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m i : Fin (2 * n + 1)) (t : ℕ) :
    ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ m t)ᵀ *
        ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ i t) =
      (1 / 2 : ℝ) • ((rmcLooF P Ω T p β γ m t)ᵀ * rmcLooF P Ω T p β γ i t) := by
  have hs2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2]

private lemma blockDilation_svd_setup {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (idx : Fin (2 * n + 1)) (t : ℕ)
    (hE : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) ≤ P.σr / 2) :
    (Matrix.blockDilation (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t))ᵀ =
        Matrix.blockDilation (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) ∧
      ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ idx (t + 1)).IsOrthonormalCols ∧
      Matrix.blockDilation (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) *
          ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ idx (t + 1)) =
        ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ idx (t + 1)) *
          Matrix.diagonal (rmcLooσ P Ω T p β γ idx (t + 1)) ∧
      Matrix.spectralNorm
          (Matrix.blockDilation (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t)) ≤
        P.σ1 + Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) ∧
      (∀ k : Fin r, P.σr - Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) ≤
        rmcLooσ P Ω T p β γ idx (t + 1) k) ∧
      (∀ y ∈ (LinearMap.range
          ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ idx (t + 1)).toEuclideanLin)ᗮ,
        ⟪y, (Matrix.blockDilation
          (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t)).toEuclideanLin y⟫_ℝ ≤
          Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) * ‖y‖ ^ 2) := by
  let E := rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t
  let M := P.Lstar + E
  obtain ⟨hU, hV, hσ_pos, hσ_diff, -⟩ := rmcLoo_svd_props_of_spectralNorm_le P Ω T p β γ idx t hE
  have hr : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact P.hr_lt.le
  have hMV : M * rmcLooV P Ω T p β γ idx (t + 1) =
      rmcLooU P Ω T p β γ idx (t + 1) * Matrix.diagonal (rmcLooσ P Ω T p β γ idx (t + 1)) := by
    rw [rmcLooU_succ, rmcLooV_succ, rmcLooσ_succ]
    exact Matrix.mul_topRightSingularCols M hr
  have hMtU : Mᵀ * rmcLooU P Ω T p β γ idx (t + 1) =
      rmcLooV P Ω T p β γ idx (t + 1) * Matrix.diagonal (rmcLooσ P Ω T p β γ idx (t + 1)) := by
    rw [rmcLooU_succ, rmcLooV_succ, rmcLooσ_succ]
    exact Matrix.transpose_mul_topLeftSingularCols M hr
  have hsym : (Matrix.blockDilation M)ᵀ = Matrix.blockDilation M := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_blockDilation M
  have hF_orth : ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ idx (t + 1)).IsOrthonormalCols := by
    rw [rmcLooF_def]; exact Matrix.halfScaleFromRows_isOrthonormalCols hU hV
  have hAF : Matrix.blockDilation M * ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ idx (t + 1)) =
      ((1 / Real.sqrt 2) • rmcLooF P Ω T p β γ idx (t + 1)) *
        Matrix.diagonal (rmcLooσ P Ω T p β γ idx (t + 1)) := by
    rw [rmcLooF_def]; exact Matrix.blockDilation_mul_halfScaleFromRows M hMV hMtU
  have hA_norm : Matrix.spectralNorm (Matrix.blockDilation M) ≤ P.σ1 + Matrix.spectralNorm E := by
    have hLs_norm : Matrix.spectralNorm P.Lstar ≤ P.σ1 := by
      rw [P.hL_eq]
      calc Matrix.spectralNorm (P.Ustar * Matrix.diagonal P.σstar * P.Vstarᵀ)
          ≤ (Matrix.spectralNorm P.Ustar * Matrix.spectralNorm (Matrix.diagonal P.σstar)) *
              Matrix.spectralNorm P.Vstarᵀ :=
            (Matrix.spectralNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
                (Matrix.spectralNorm_nonneg _))
        _ ≤ (1 * P.σ1) * 1 := by
            rw [P.spectralNorm_diagonal_σstar, Matrix.spectralNorm_transpose]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (spectralNorm_le_one_of_orthonormalCols P.hU_orth)
                P.σ1_pos.le)
              (spectralNorm_le_one_of_orthonormalCols P.hV_orth) (Matrix.spectralNorm_nonneg _)
              (by linarith [P.σ1_pos])
        _ = P.σ1 := by ring
    rw [spectralNorm_blockDilation_eq]
    exact (Matrix.spectralNorm_add_le P.Lstar E).trans (add_le_add hLs_norm le_rfl)
  have hlow (k : Fin r) : P.σr - Matrix.spectralNorm E ≤ rmcLooσ P Ω T p β γ idx (t + 1) k := by
    linarith [(abs_sub_le_iff.mp (hσ_diff k)).2, P.σr_le_σstar k]
  have hsr_le : M.singularValue r ≤ Matrix.spectralNorm E := by
    have hLstar_r : P.Lstar.singularValue r = 0 := by
      have hrk : P.Lstar.rank ≤ r := by
        rw [P.hL_eq]
        exact (Matrix.rank_mul_le_left _ _).trans
          ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_width _))
      exact Matrix.singularValue_eq_zero_of_rank_le hrk
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le M P.Lstar r)).1
    rw [hLstar_r, sub_zero] at hw
    simpa only [M, add_sub_cancel_left] using hw
  have hM_pos (k : Fin r) : 0 < M.singularValue k := by
    have := hσ_pos k
    rwa [rmcLooσ_succ, Matrix.topSingularValues_apply] at this
  refine ⟨hsym, hF_orth, hAF, hA_norm, hlow, fun y hy ↦ ?_⟩
  rw [rmcLooF_def, rmcLooU_succ, rmcLooV_succ] at hy
  exact (Matrix.inner_blockDilation_le_singularValue_of_mem_orthogonal hM_pos hy).trans
    (mul_le_mul_of_nonneg_right hsr_le (sq_nonneg _))

/-- Shared Step-3 Frobenius proximity bound (`\eqref{eq:WF_init}`, `\eqref{eq:WF_induction}`,
`main.tex:582, 876`):
$\lVert D^{t+1,0,m}\rVert_{\mathrm{F}} \le \frac{2}{\sigma_r^\star}
\lVert \widehat{E^{t,0} - E^{t,m}} F^{t+1,m}\rVert_{\mathrm{F}}$. -/
theorem frobNorm_rmcLooD_zero_step_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₀ : ℝ}
    (hμ1 : 1 ≤ μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₀ : 8 ≤ C₀)
    (m : Fin (2 * n + 1)) (t : ℕ)
    (hE0 : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))
    (hEm : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)) :
    frobNorm (rmcLooD P Ω T p β γ 0 m (t + 1)) ≤
      (2 / P.σr) * frobNorm (Matrix.blockDilation
        (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t -
          rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) *
        rmcLooF P Ω T p β γ m (t + 1)) := by
  rcases eq_or_lt_of_le (Fin.zero_le m) with h0 | hm_pos
  · subst h0
    rw [rmcLooD_self, frobNorm_zero]
    exact mul_nonneg (by have := P.σr_pos; positivity) (frobNorm_nonneg _)
  have hE0' := spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 (by norm_num : (0 : ℝ) < 8) hC₀ 0 t hE0
  have hEm' := spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 (by norm_num : (0 : ℝ) < 8) hC₀ m t hEm
  obtain ⟨-, hFm_orth, hAFm, -, hlow_m, -⟩ :=
    blockDilation_svd_setup P Ω T p β γ m t (hEm'.trans (by linarith [P.σr_pos]))
  obtain ⟨hA0_sym, hF0_orth, hAF0, -, -, hup_0⟩ :=
    blockDilation_svd_setup P Ω T p β γ 0 t (hE0'.trans (by linarith [P.σr_pos]))
  let E0 := rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t
  let Em := rmcLooE P.Lstar P.Sstar Ω T p β γ r m t
  let W := Matrix.blockDilation (E0 - Em)
  have hAW : Matrix.blockDilation (P.Lstar + Em) + W = Matrix.blockDilation (P.Lstar + E0) := by
    dsimp only [W]
    rw [← Matrix.blockDilation_add]
    congr 1; abel
  let lamR := P.σr - Matrix.spectralNorm Em
  let lamNext := Matrix.spectralNorm E0 - Matrix.spectralNorm W
  have hden_ge : (3 / 4 : ℝ) * P.σr ≤ (lamR - lamNext) - Matrix.spectralNorm W := by
    dsimp only [lamR, lamNext]; linarith
  have hgap : Matrix.spectralNorm W < lamR - lamNext := by linarith [P.σr_pos]
  let Fm_half := (1 / Real.sqrt 2) • rmcLooF P Ω T p β γ m (t + 1)
  let F0_half := (1 / Real.sqrt 2) • rmcLooF P Ω T p β γ 0 (t + 1)
  have hH_eq := halfScale_rmcLooF_inner_eq P Ω T p β γ m 0 (t + 1)
  obtain ⟨A_H, B_H, σ_H, hAH, hBH, hσH, hSVD_H, hG_eq⟩ := exists_svd_svdPolar (Fm_halfᵀ * F0_half)
  have hGpair_eq : rmcLooGpair P Ω T p β γ 0 m (t + 1) = A_H * B_Hᵀ := by
    rw [rmcLooGpair_of_lt P Ω T p β γ hm_pos (t + 1), ← hH_eq]; exact hG_eq
  have hpro := Matrix.symmetric_procrustes_frobenius_le (by rwa [hAW]) hFm_orth hF0_orth hAFm
    (by rwa [hAW]) hlow_m
    (fun y hy ↦ by rw [hAW]; simpa [lamNext] using hup_0 y hy)
    hgap hAH hBH hσH hSVD_H
  have hlhs : ‖F0_half - Fm_half * (A_H * B_Hᵀ)‖ =
      (1 / Real.sqrt 2) * frobNorm (rmcLooD P Ω T p β γ 0 m (t + 1)) := by
    rw [rmcLooD_def, hGpair_eq, frobNorm_def]
    dsimp only [F0_half, Fm_half]
    rw [Matrix.smul_mul, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos))]
  have hrhs : Real.sqrt 2 * ‖W * Fm_half‖ =
      frobNorm (W * rmcLooF P Ω T p β γ m (t + 1)) := by
    dsimp only [Fm_half]
    rw [Matrix.mul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos)), ← frobNorm_def]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  rw [hlhs, hrhs] at hpro
  have hpro' : frobNorm (rmcLooD P Ω T p β γ 0 m (t + 1)) ≤
      (Real.sqrt 2 * frobNorm (W * rmcLooF P Ω T p β γ m (t + 1))) /
        ((lamR - lamNext) - Matrix.spectralNorm W) := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hmul := mul_le_mul_of_nonneg_left hpro hs2.le
    rw [← mul_assoc, mul_one_div_cancel hs2.ne', one_mul, mul_div_assoc'] at hmul
    exact hmul
  refine hpro'.trans ?_
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc (Real.sqrt 2 * frobNorm (W * rmcLooF P Ω T p β γ m (t + 1))) /
          ((lamR - lamNext) - Matrix.spectralNorm W)
      ≤ ((3 / 2 : ℝ) * frobNorm (W * rmcLooF P Ω T p β γ m (t + 1))) / ((3 / 4 : ℝ) * P.σr) :=
        div_le_div₀ (mul_nonneg (by norm_num) (frobNorm_nonneg _))
          (mul_le_mul_of_nonneg_right hs2_le (frobNorm_nonneg _))
          (by have := P.σr_pos; positivity) hden_ge
    _ = (2 / P.σr) * frobNorm (W * rmcLooF P Ω T p β γ m (t + 1)) := by
        field_simp [P.σr_pos.ne']; ring

/-- Shared Step-3 Frobenius commutator bound (`\eqref{eq:S_F}`, `main.tex:931`):
$\lVert S^{t+1,m,0}\rVert_{\mathrm{F}} \le 4\kappa
\lVert \widehat{E^{t,0} - E^{t,m}} F^{t+1,m}\rVert_{\mathrm{F}}$. -/
theorem frobNorm_rmcLooScomm_zero_step_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₀ : ℝ}
    (hμ1 : 1 ≤ μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₀ : 8 ≤ C₀)
    (m : Fin (2 * n + 1)) (t : ℕ)
    (hE0 : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))
    (hEm : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)) :
    frobNorm (rmcLooScomm P Ω T p β γ m 0 (t + 1)) ≤
      4 * P.κ * frobNorm (Matrix.blockDilation
        (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t -
          rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) *
        rmcLooF P Ω T p β γ m (t + 1)) := by
  rcases eq_or_lt_of_le (Fin.zero_le m) with h0 | hm_pos
  · subst h0
    have hz : rmcLooScomm P Ω T p β γ 0 0 (t + 1) = 0 := by
      rw [rmcLooScomm_def, rmcLooGpair_self, Matrix.one_mul, Matrix.mul_one, sub_self]
    rw [hz, frobNorm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) P.κ_pos.le) (frobNorm_nonneg _)
  have hκ1 := P.one_le_κ
  have hκ_pos := P.κ_pos
  have hE0' := spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 (by norm_num : (0 : ℝ) < 8) hC₀ 0 t hE0
  have hEm' := spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 (by norm_num : (0 : ℝ) < 8) hC₀ m t hEm
  obtain ⟨hAm_sym, hFm_orth, hAFm, hAm_norm, hlow_m, -⟩ :=
    blockDilation_svd_setup P Ω T p β γ m t (hEm'.trans (by linarith [P.σr_pos]))
  obtain ⟨hA0_sym, hF0_orth, hAF0, -, -, hup_0⟩ :=
    blockDilation_svd_setup P Ω T p β γ 0 t (hE0'.trans (by linarith [P.σr_pos]))
  let E0 := rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t
  let Em := rmcLooE P.Lstar P.Sstar Ω T p β γ r m t
  let W := Matrix.blockDilation (E0 - Em)
  have hAW : Matrix.blockDilation (P.Lstar + Em) + W = Matrix.blockDilation (P.Lstar + E0) := by
    dsimp only [W]
    rw [← Matrix.blockDilation_add]
    congr 1; abel
  have hW_le : Matrix.spectralNorm W ≤ (1 / 4) * P.σr := by
    rw [spectralNorm_blockDilation_eq]
    exact (Matrix.spectralNorm_sub_le E0 Em).trans (by linarith)
  let lamR := P.σr - Matrix.spectralNorm Em
  let lamNext := Matrix.spectralNorm E0 - Matrix.spectralNorm W
  have hden_ge : (3 / 4 : ℝ) * P.σr ≤ (lamR - lamNext) - Matrix.spectralNorm W := by
    dsimp only [lamR, lamNext]; linarith
  have hgap : Matrix.spectralNorm W < lamR - lamNext := by linarith [P.σr_pos]
  let Fm_half := (1 / Real.sqrt 2) • rmcLooF P Ω T p β γ m (t + 1)
  let F0_half := (1 / Real.sqrt 2) • rmcLooF P Ω T p β γ 0 (t + 1)
  have hH_eq := halfScale_rmcLooF_inner_eq P Ω T p β γ m 0 (t + 1)
  obtain ⟨A_H, B_H, σ_H, hAH, hBH, hσH, hSVD_H, hG_eq⟩ := exists_svd_svdPolar (Fm_halfᵀ * F0_half)
  have hGpair_eq : rmcLooGpair P Ω T p β γ 0 m (t + 1) = A_H * B_Hᵀ := by
    rw [rmcLooGpair_of_lt P Ω T p β γ hm_pos (t + 1), ← hH_eq]; exact hG_eq
  have hcom := Matrix.symmetric_eigen_procrustes_commutator_frobenius_le hAm_sym
    (by rwa [hAW]) hFm_orth hF0_orth hAFm (by rwa [hAW]) hAm_norm hlow_m
    (fun y hy ↦ by rw [hAW]; simpa [lamNext] using hup_0 y hy)
    hgap hAH hBH hσH hSVD_H
  rw [← frobNorm_transpose, rmcLooScomm_transpose, hGpair_eq, frobNorm_def]
  have hrhs_scale : ‖W * Fm_half‖ =
      (1 / Real.sqrt 2) * frobNorm (W * rmcLooF P Ω T p β γ m (t + 1)) := by
    dsimp only [Fm_half]
    rw [Matrix.mul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos)), ← frobNorm_def]
  rw [hrhs_scale] at hcom
  refine hcom.trans ?_
  have hnum_le : 2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W ≤
      (5 / 2 : ℝ) * P.σ1 := by linarith [P.σr_le_σ1]
  have hfrac : (2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
        ((lamR - lamNext) - Matrix.spectralNorm W) + 1 ≤ (13 / 3 : ℝ) * P.κ := by
    have h1 : (2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
          ((lamR - lamNext) - Matrix.spectralNorm W) ≤ (10 / 3 : ℝ) * P.κ := by
      calc (2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
              ((lamR - lamNext) - Matrix.spectralNorm W)
          ≤ ((5 / 2 : ℝ) * P.σ1) / ((3 / 4 : ℝ) * P.σr) :=
            div_le_div₀ (by linarith [P.σ1_pos]) hnum_le (by have := P.σr_pos; positivity) hden_ge
        _ = (10 / 3 : ℝ) * P.κ := by rw [P.κ_def]; field_simp [P.σr_pos.ne']; ring
    linarith
  have hs2_ge : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_s2 : 1 / Real.sqrt 2 ≤ 5 / 7 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr two_pos) (by norm_num)]; linarith
  calc (((2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
            ((lamR - lamNext) - Matrix.spectralNorm W) + 1) *
          ((1 / Real.sqrt 2) * frobNorm (W * rmcLooF P Ω T p β γ m (t + 1))))
      = (((2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
            ((lamR - lamNext) - Matrix.spectralNorm W) + 1) * (1 / Real.sqrt 2)) *
          frobNorm (W * rmcLooF P Ω T p β γ m (t + 1)) := by ring
    _ ≤ (((13 / 3 : ℝ) * P.κ) * (5 / 7 : ℝ)) *
          frobNorm (W * rmcLooF P Ω T p β γ m (t + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (frobNorm_nonneg _)
        exact mul_le_mul hfrac hinv_s2 (by positivity) (by positivity)
    _ ≤ 4 * P.κ * frobNorm (W * rmcLooF P Ω T p β γ m (t + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (frobNorm_nonneg _)

private lemma spectralNorm_rmcLooScomm_lt_aux {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₀ : ℝ}
    (hμ1 : 1 ≤ μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₀ : 20 ≤ C₀)
    {i m : Fin (2 * n + 1)} (hlt : i < m) (t : ℕ)
    (hEi : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))
    (hEm : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)) :
    Matrix.spectralNorm (rmcLooScomm P Ω T p β γ m i (t + 1)) ≤
      (8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hC₀_pos : 0 < C₀ := by linarith
  have hκ1 := P.one_le_κ
  have hκ_pos := P.κ_pos
  have hEi' :=
    spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 (by norm_num : (0 : ℝ) < 20) hC₀ i t hEi
  have hEm' :=
    spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 (by norm_num : (0 : ℝ) < 20) hC₀ m t hEm
  obtain ⟨hAm_sym, hFm_orth, hAFm, hAm_norm, hlow_m, -⟩ :=
    blockDilation_svd_setup P Ω T p β γ m t (hEm'.trans (by linarith [P.σr_pos]))
  obtain ⟨hAi_sym, hFi_orth, hAFi, -, -, hup_i⟩ :=
    blockDilation_svd_setup P Ω T p β γ i t (hEi'.trans (by linarith [P.σr_pos]))
  let Ei := rmcLooE P.Lstar P.Sstar Ω T p β γ r i t
  let Em := rmcLooE P.Lstar P.Sstar Ω T p β γ r m t
  let W := Matrix.blockDilation (Ei - Em)
  have hAW : Matrix.blockDilation (P.Lstar + Em) + W = Matrix.blockDilation (P.Lstar + Ei) := by
    dsimp only [W]
    rw [← Matrix.blockDilation_add]
    congr 1; abel
  have hW_le : Matrix.spectralNorm W ≤ (1 / 10) * P.σr := by
    rw [spectralNorm_blockDilation_eq]
    exact (Matrix.spectralNorm_sub_le Ei Em).trans (by linarith)
  let lamR := P.σr - Matrix.spectralNorm Em
  let lamNext := Matrix.spectralNorm Ei - Matrix.spectralNorm W
  have hden_ge : (9 / 10 : ℝ) * P.σr ≤ (lamR - lamNext) - Matrix.spectralNorm W := by
    dsimp only [lamR, lamNext]; linarith
  have hgap : Matrix.spectralNorm W < lamR - lamNext := by linarith [P.σr_pos]
  let Fm_half := (1 / Real.sqrt 2) • rmcLooF P Ω T p β γ m (t + 1)
  let Fi_half := (1 / Real.sqrt 2) • rmcLooF P Ω T p β γ i (t + 1)
  have hH_eq := halfScale_rmcLooF_inner_eq P Ω T p β γ m i (t + 1)
  obtain ⟨A_H, B_H, σ_H, hAH, hBH, hσH, hSVD_H, hG_eq⟩ := exists_svd_svdPolar (Fm_halfᵀ * Fi_half)
  have hGpair_eq : rmcLooGpair P Ω T p β γ i m (t + 1) = A_H * B_Hᵀ := by
    rw [rmcLooGpair_of_lt P Ω T p β γ hlt (t + 1), ← hH_eq]; exact hG_eq
  have hcom := Matrix.symmetric_eigen_procrustes_commutator_spectralNorm_le hAm_sym
    (by rwa [hAW]) hFm_orth hFi_orth hAFm (by rwa [hAW]) hAm_norm hlow_m
    (fun y hy ↦ by rw [hAW]; simpa [lamNext] using hup_i y hy)
    hgap hAH hBH hσH hSVD_H
  rw [← Matrix.spectralNorm_transpose, rmcLooScomm_transpose, hGpair_eq]
  refine hcom.trans ?_
  have hWF : Matrix.spectralNorm (W * Fm_half) ≤ Matrix.spectralNorm (Ei - Em) := by
    refine (Matrix.spectralNorm_mul_le W Fm_half).trans ?_
    rw [spectralNorm_blockDilation_eq]
    exact mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _)
      (spectralNorm_le_one_of_orthonormalCols (Matrix.isOrthonormalCols_iff.mp hFm_orth))
  have hfrac : (2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
        ((lamR - lamNext) - Matrix.spectralNorm W) + 1 ≤ 4 * P.κ := by
    have hnum_le : 2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W ≤
        (11 / 5 : ℝ) * P.σ1 := by linarith [P.σr_le_σ1]
    have h1 : (2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
          ((lamR - lamNext) - Matrix.spectralNorm W) ≤ (22 / 9 : ℝ) * P.κ := by
      calc (2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
              ((lamR - lamNext) - Matrix.spectralNorm W)
          ≤ ((11 / 5 : ℝ) * P.σ1) / ((9 / 10 : ℝ) * P.σr) :=
            div_le_div₀ (by linarith [P.σ1_pos]) hnum_le (by have := P.σr_pos; positivity) hden_ge
        _ = (22 / 9 : ℝ) * P.κ := by rw [P.κ_def]; field_simp [P.σr_pos.ne']; ring
    linarith
  have hdiff_E : Matrix.spectralNorm (Ei - Em) ≤
      (2 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) :=
    (Matrix.spectralNorm_sub_le Ei Em).trans ((add_le_add hEi hEm).trans_eq (by ring))
  calc ((2 * (P.σ1 + Matrix.spectralNorm Em) + Matrix.spectralNorm W) /
            ((lamR - lamNext) - Matrix.spectralNorm W) + 1) * Matrix.spectralNorm (W * Fm_half)
      ≤ (4 * P.κ) * Matrix.spectralNorm (Ei - Em) :=
        mul_le_mul hfrac hWF (Matrix.spectralNorm_nonneg _) (by positivity)
    _ ≤ (4 * P.κ) * ((2 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)) :=
        mul_le_mul_of_nonneg_left hdiff_E (by positivity)
    _ = (8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) := by
        field_simp [P.κ_pos.ne', hC₀_pos.ne', (by positivity : μ ≠ 0), hr_pos.ne']; ring

/-- Pairwise spectral norm bound on $S^{t+1,m,i}$ (`main.tex:822`) for all `m, i`:
$\lVert S^{t+1,m,i}\rVert_2 \le \frac{8}{C_0}\frac{\sigma_r^\star}{\mu r}\gamma^{t+1}$. -/
theorem spectralNorm_rmcLooScomm_step_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₀ : ℝ}
    (hμ1 : 1 ≤ μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₀ : 20 ≤ C₀)
    (m i : Fin (2 * n + 1)) (t : ℕ)
    (hEi : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))
    (hEm : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)) :
    Matrix.spectralNorm (rmcLooScomm P Ω T p β γ m i (t + 1)) ≤
      (8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) := by
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · exact spectralNorm_rmcLooScomm_lt_aux P Ω T hμ1 hγ0 hγ1 hC₀ hlt t hEi hEm
  · have hz : rmcLooScomm P Ω T p β γ i i (t + 1) = 0 := by
      rw [rmcLooScomm_def, rmcLooGpair_self, Matrix.one_mul, Matrix.mul_one, sub_self]
    rw [hz, Matrix.spectralNorm_zero]
    have hC₀_pos : 0 < C₀ := by linarith
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
    have := P.σr_pos
    positivity
  · have hsym : rmcLooScomm P Ω T p β γ m i (t + 1) =
        -(rmcLooScomm P Ω T p β γ i m (t + 1))ᵀ := by
      rw [rmcLooScomm_transpose, rmcLooScomm_def, neg_sub]
    rw [hsym, Matrix.spectralNorm_neg, Matrix.spectralNorm_transpose]
    exact spectralNorm_rmcLooScomm_lt_aux P Ω T hμ1 hγ0 hγ1 hC₀ hgt t hEm hEi

end Step3DavisKahan

end Papers.arxiv_2407_19446
