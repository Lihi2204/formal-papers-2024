module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v1), https://arxiv.org/abs/2407.19446v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19446.LOOBounds

/-!
# Shared Step-1 and Step-2 Perturbation Bounds (`arXiv:2407.19446v1`)

Reusable perturbation estimates for Steps 1 and 2 shared across the base case (Section 4), the
induction step (Section 5), and the main convergence theorem (Section 3):

1. Shared Step-1 $\ell_\infty$ bound (`rmcLooL_linf_err_of_induction`, `main.tex:376–378,
   674–676`) and perturbed singular-value properties (`rmcLoo_svd_props_of_spectralNorm_le`).
2. Shared Step-2 row-$\ell_2$ bound for $\Delta^{t+1,i}$ (`rmcLooDelta_rowL2Norm_step_le`,
   `main.tex:445–497, 706–716`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace

/-- Spectral norm of the Jordan–Wielandt block dilation equals the spectral norm of `X`. -/
theorem spectralNorm_blockDilation_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (Matrix.blockDilation X) = Matrix.spectralNorm X := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm]
  exact Matrix.l2_opNorm_blockDilation X

private lemma one_le_κ_mul_μ_mul_r {n r : ℕ} (P : RMCProblem n r) {μ : ℝ} (hμ1 : 1 ≤ μ) :
    1 ≤ P.κ * μ * r :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le P.one_le_κ hμ1)
    (Nat.one_le_cast.mpr P.hr_pos)

/-- Monotonicity helper reducing the inductive spectral bound on `rmcLooE` to `(1 / c) * P.σr`. -/
theorem spectralNorm_rmcLooE_le_div {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₀ c : ℝ}
    (hμ1 : 1 ≤ μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc_pos : 0 < c) (hc : c ≤ C₀)
    (idx : Fin (2 * n + 1)) (t : ℕ)
    (h : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)) :
    Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r idx t) ≤ (1 / c) * P.σr := by
  have hκμr := one_le_κ_mul_μ_mul_r P hμ1
  have hdiv : 1 / (P.κ * μ * r) ≤ 1 := div_le_one_of_le₀ hκμr (by linarith)
  have hγt : γ ^ (t + 1) ≤ 1 := pow_le_one₀ hγ0.le hγ1
  have hcc : 1 / C₀ ≤ 1 / c := one_div_le_one_div_of_le hc_pos hc
  refine h.trans ?_
  calc (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)
      ≤ (1 / c) * (1 * P.σr) * 1 := by
        have := P.σr_pos
        exact mul_le_mul
          (mul_le_mul hcc (mul_le_mul_of_nonneg_right hdiv P.σr_pos.le) (by positivity)
            (by positivity))
          hγt (by positivity) (by positivity)
    _ = (1 / c) * P.σr := by ring

/-! ### 1. Shared Step-1 $\ell_\infty$ Bound (`main.tex:376–378, 674–676`) -/

section Step1LInf

private lemma singularValue_Lstar_eq' {n r : ℕ} (P : RMCProblem n r) (k : Fin r) :
    Matrix.singularValue P.Lstar k = P.σstar k := by
  have hU : P.Ustar.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr P.hU_orth
  have hV : P.Vstar.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr P.hV_orth
  rw [P.hL_eq, Matrix.mul_assoc, hU.singularValue_mul_left, hV.singularValue_mul_transpose_right,
    Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_pos (P.hσ_pos _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℝ) P.σstar (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_pos (P.hσ_pos _)] using
        P.hσ_anti) k

/-- Perturbed singular-value bounds at step `s + 1` when $\lVert E^{s,i}\rVert_2 \le
\frac{1}{2}\sigma_r^\star$. -/
theorem rmcLoo_svd_props_of_spectralNorm_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (s : ℕ)
    (hE : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s) ≤ P.σr / 2) :
    (rmcLooU P Ω T p β γ i (s + 1)).IsOrthonormalCols ∧
      (rmcLooV P Ω T p β γ i (s + 1)).IsOrthonormalCols ∧
      (∀ k : Fin r, 0 < rmcLooσ P Ω T p β γ i (s + 1) k) ∧
      (∀ k : Fin r,
        |rmcLooσ P Ω T p β γ i (s + 1) k - P.σstar k| ≤
          Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s)) ∧
      Matrix.spectralNorm (Matrix.diagonal (rmcLooσ P Ω T p β γ i (s + 1))) ≤
        P.σ1 + Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s) := by
  let E := rmcLooE P.Lstar P.Sstar Ω T p β γ r i s
  let M := P.Lstar + E
  have hr : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact P.hr_lt.le
  have hdiff (k : Fin r) : |M.singularValue k - P.σstar k| ≤ Matrix.spectralNorm E := by
    rw [← singularValue_Lstar_eq' P k]
    simpa [M, add_sub_cancel_left] using Matrix.abs_singularValue_sub_le M P.Lstar k
  have hpos (k : Fin r) : 0 < M.singularValue k := by
    have hw := (abs_sub_le_iff.mp (hdiff k)).2
    linarith [P.σr_pos, P.σr_le_σstar k]
  rw [rmcLooU_succ, rmcLooV_succ, rmcLooσ_succ]
  refine ⟨Matrix.topLeftSingularCols_isOrthonormalCols hpos,
    Matrix.topRightSingularCols_isOrthonormalCols M hr,
    fun k ↦ by rw [Matrix.topSingularValues_apply]; exact hpos k,
    fun k ↦ by rw [Matrix.topSingularValues_apply]; exact hdiff k, ?_⟩
  have hup_nn : 0 ≤ P.σ1 + Matrix.spectralNorm E :=
    add_nonneg P.σ1_pos.le (Matrix.spectralNorm_nonneg E)
  refine (Matrix.spectralNorm_le_iff hup_nn).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hup_nn (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : M.singularValue k ≤ P.σ1 + Matrix.spectralNorm E := by
    linarith [(abs_sub_le_iff.mp (hdiff k)).1, P.σstar_le_σ1 k]
  have hcoord : ((Matrix.diagonal (Matrix.topSingularValues M r)).toEuclideanLin x).ofLp k =
      M.singularValue k * x.ofLp k := by
    change ((Matrix.diagonal (Matrix.topSingularValues M r)) *ᵥ x.ofLp) k = _
    rw [Matrix.mulVec_diagonal, Matrix.topSingularValues_apply]
  rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos k).le hk_le 2) (sq_nonneg _)

/-- Shared Step-1 $\ell_\infty$ bound (`main.tex:376–378, 674–676`): from `RMCInductionHyp` at
step `t ≥ 1`, deduces both the sharp $\frac{12 C_{10}}{C_0}\frac{\sigma_1^\star}{n}\gamma^t$ bound
and $\left(\frac{\mu r}{n}\sigma_1^\star\right)\gamma^t$. -/
theorem rmcLooL_linf_err_of_induction {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₁₀ C₀ : ℝ}
    (hinc : P.IsIncoherent μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    {t : ℕ} (ht : 1 ≤ t) (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t)
    (i : Fin (2 * n + 1)) :
    maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar) ≤
        (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ t ∧
      maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar) ≤
        ((μ * r / n) * P.σ1) * γ ^ t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [rmcInductionHyp_def] at hind
  obtain ⟨hE_ind, hΔ_ind, -, -⟩ := hind
  have hEi := hE_ind i
  simp only [Nat.add_sub_cancel] at hEi
  have hμ1 : 1 ≤ μ := hinc.one_le
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hκ1 : 1 ≤ P.κ := P.one_le_κ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hC₀_pos : 0 < C₀ := by linarith
  have hγt_le : γ ^ (s + 1) ≤ 1 := pow_le_one₀ hγ0.le hγ1
  have hEi_C0 : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s) ≤ (1 / C₀) * P.σr :=
    spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 hC₀_pos le_rfl i s hEi
  have hEi_half : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s) ≤ P.σr / 2 := by
    simpa only [one_div_mul_eq_div] using
      spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 two_pos (by linarith) i s hEi
  obtain ⟨hU, hV, hσ_pos, -, hσ_norm⟩ :=
    rmcLoo_svd_props_of_spectralNorm_le P Ω T p β γ i s hEi_half
  obtain ⟨A, B, σtilde, hA, hB, hσt, hSVD_half, hG_eq⟩ :=
    exists_svd_svdPolar (rmcLooH P Ω T p β γ i (s + 1))
  have hSVD_full : (Matrix.fromRows P.Ustar P.Vstar)ᵀ *
      Matrix.fromRows (rmcLooU P Ω T p β γ i (s + 1)) (rmcLooV P Ω T p β γ i (s + 1)) =
      A * Matrix.diagonal (fun k ↦ 2 * σtilde k) * Bᵀ := by
    have hdiag2 : Matrix.diagonal (fun k ↦ 2 * σtilde k) = (2 : ℝ) • Matrix.diagonal σtilde := by
      ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
    have h2 : (2 : ℝ) • rmcLooH P Ω T p β γ i (s + 1) =
        (Matrix.fromRows P.Ustar P.Vstar)ᵀ *
          Matrix.fromRows (rmcLooU P Ω T p β γ i (s + 1)) (rmcLooV P Ω T p β γ i (s + 1)) := by
      rw [rmcLooH_def, rmcFstar_def, rmcLooF_def, smul_smul]; norm_num
    rw [← h2, hSVD_half, hdiag2, Matrix.mul_smul, Matrix.smul_mul]
  have hσ_anti : Antitone (rmcLooσ P Ω T p β γ i (s + 1)) := by
    rw [rmcLooσ_succ]; exact Matrix.topSingularValues_antitone _ r
  have hlinf := linf_perturbation_bound P (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s)
    (Matrix.isOrthonormalCols_iff.mp hU) (Matrix.isOrthonormalCols_iff.mp hV)
    (fun k ↦ (hσ_pos k).le) hσ_anti
    (by rw [← rmcLooL_succ]; exact rmcLooL_succ_eq_svd P Ω T p β γ i s)
    hA hB (fun k ↦ mul_nonneg zero_le_two (hσt k)) hSVD_full hEi_half
  rw [← rmcLooL_succ] at hlinf
  have hG_match : A * Bᵀ = rmcLooG P Ω T p β γ i (s + 1) := by
    rw [rmcLooG_def, hG_eq]
  dsimp only at hlinf
  rw [hG_match, ← rmcFstar_def, ← rmcLooF_def, ← rmcLooDelta_def] at hlinf
  have hΔi := hΔ_ind i
  have hFs := maxRowEuclideanNorm_rmcFstar_le P hinc
  have hFi : (rmcLooF P Ω T p β γ i (s + 1)).maxRowEuclideanNorm ≤
      (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) := by
    refine (maxRowEuclideanNorm_rmcLooF_le P Ω T p β γ hinc i (s + 1)).trans ?_
    have h1 : (1 / (μ * r)) * Real.sqrt (μ * r / n) * γ ^ (s + 1) ≤ Real.sqrt (μ * r / n) := by
      have hdiv : 1 / (μ * r) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      calc (1 / (μ * r)) * Real.sqrt (μ * r / n) * γ ^ (s + 1)
          ≤ 1 * Real.sqrt (μ * r / n) * 1 := by gcongr
        _ = Real.sqrt (μ * r / n) := by ring
    calc Real.sqrt (μ * r / n) + (rmcLooDelta P Ω T p β γ i (s + 1)).maxRowEuclideanNorm
        ≤ Real.sqrt (μ * r / n) + (5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) :=
          add_le_add le_rfl (hΔi.trans (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)))
      _ = (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) := by ring
  have hSigma_i : Matrix.spectralNorm (Matrix.diagonal (rmcLooσ P Ω T p β γ i (s + 1))) ≤
      (1 + 1 / C₀) * P.σ1 := by
    refine hσ_norm.trans ?_
    have hE_σ1 : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s) ≤
        (1 / C₀) * P.σ1 :=
      hEi_C0.trans (mul_le_mul_of_nonneg_left P.σr_le_σ1 (by positivity))
    linarith
  have hsum_F_nn : 0 ≤ (rmcLooF P Ω T p β γ i (s + 1)).maxRowEuclideanNorm +
      (rmcFstar P).maxRowEuclideanNorm :=
    add_nonneg (rmcLooF P Ω T p β γ i (s + 1)).maxRowEuclideanNorm_nonneg
      (rmcFstar P).maxRowEuclideanNorm_nonneg
  have hterm1 : (rmcLooDelta P Ω T p β γ i (s + 1)).maxRowEuclideanNorm *
      ((rmcLooF P Ω T p β γ i (s + 1)).maxRowEuclideanNorm + (rmcFstar P).maxRowEuclideanNorm) *
      Matrix.spectralNorm (Matrix.diagonal (rmcLooσ P Ω T p β γ i (s + 1))) ≤
      ((5 * C₁₀ / C₀) * (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) * (P.σ1 / n) * γ ^ (s + 1) := by
    calc (rmcLooDelta P Ω T p β γ i (s + 1)).maxRowEuclideanNorm *
            ((rmcLooF P Ω T p β γ i (s + 1)).maxRowEuclideanNorm +
              (rmcFstar P).maxRowEuclideanNorm) *
            Matrix.spectralNorm (Matrix.diagonal (rmcLooσ P Ω T p β γ i (s + 1)))
        ≤ ((5 * C₁₀ / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (s + 1)) *
            ((2 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n)) * ((1 + 1 / C₀) * P.σ1) := by
          refine mul_le_mul (mul_le_mul hΔi (by linarith) hsum_F_nn (by positivity))
            hSigma_i (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = ((5 * C₁₀ / C₀) * (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) *
            ((1 / (μ * r)) * (Real.sqrt (μ * r / n) ^ 2) * P.σ1) * γ ^ (s + 1) := by ring
      _ = ((5 * C₁₀ / C₀) * (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) * (P.σ1 / n) * γ ^ (s + 1) := by
          rw [Real.sq_sqrt (by positivity)]
          field_simp [(by positivity : μ ≠ 0), (by positivity : (r : ℝ) ≠ 0), hn_pos.ne']
  have hterm2 : (3 + 4 * P.κ) * (rmcFstar P).maxRowEuclideanNorm ^ 2 *
      Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s) ≤
      (7 / C₀) * (P.σ1 / n) * γ ^ (s + 1) := by
    have h34 : 3 + 4 * P.κ ≤ 7 * P.κ := by linarith
    have hFs_sq : (rmcFstar P).maxRowEuclideanNorm ^ 2 ≤ μ * r / n :=
      (pow_le_pow_left₀ (rmcFstar P).maxRowEuclideanNorm_nonneg hFs 2).trans_eq
        (Real.sq_sqrt (by positivity))
    calc (3 + 4 * P.κ) * (rmcFstar P).maxRowEuclideanNorm ^ 2 *
            Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i s)
        ≤ (7 * P.κ) * (μ * r / n) *
            ((1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (s + 1)) := by
          refine mul_le_mul (mul_le_mul h34 hFs_sq (sq_nonneg _) (by positivity)) hEi
            (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = (7 / C₀) * (P.σr / n) * γ ^ (s + 1) := by
          field_simp [P.κ_pos.ne', (by positivity : μ ≠ 0), (by positivity : (r : ℝ) ≠ 0),
            hn_pos.ne', hC₀_pos.ne']
      _ ≤ (7 / C₀) * (P.σ1 / n) * γ ^ (s + 1) := by
          have hsr : P.σr ≤ P.σ1 := P.σr_le_σ1
          gcongr
  have h12 : (5 * C₁₀ / C₀) * (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀) + 7 / C₀ ≤ 12 * C₁₀ / C₀ := by
    have h5 : 5 * C₁₀ / C₀ ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hC₀_pos (by norm_num)]; linarith
    have h1 : 1 / C₀ ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hC₀_pos (by norm_num)]; linarith
    have hprod : (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀) ≤ 21 / 10 := by
      calc (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)
          ≤ (2 + 1 / 1000) * (1 + 1 / 1000) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
        _ ≤ 21 / 10 := by norm_num
    have hnum : (5 * C₁₀) * ((2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) + 7 ≤ 12 * C₁₀ := by nlinarith
    calc (5 * C₁₀ / C₀) * (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀) + 7 / C₀
        = ((5 * C₁₀) * ((2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) + 7) / C₀ := by ring
      _ ≤ (12 * C₁₀) / C₀ := div_le_div_of_nonneg_right hnum hC₀_pos.le
  have hmain : maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r i (s + 1) - P.Lstar) ≤
      (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ (s + 1) := by
    refine hlinf.trans ((add_le_add hterm1 hterm2).trans ?_)
    calc ((5 * C₁₀ / C₀) * (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀)) * (P.σ1 / n) * γ ^ (s + 1) +
            (7 / C₀) * (P.σ1 / n) * γ ^ (s + 1)
        = ((5 * C₁₀ / C₀) * (2 + 5 * C₁₀ / C₀) * (1 + 1 / C₀) + 7 / C₀) *
            ((P.σ1 / n) * γ ^ (s + 1)) := by ring
      _ ≤ (12 * C₁₀ / C₀) * ((P.σ1 / n) * γ ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right h12 (by have := P.σ1_pos; positivity)
      _ = (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ (s + 1) := by ring
  refine ⟨hmain, hmain.trans ?_⟩
  have hc1 : 12 * C₁₀ / C₀ ≤ 1 := by rw [div_le_one hC₀_pos]; linarith
  have hμr1 : 1 ≤ μ * r := by nlinarith
  have hσ1_pos := P.σ1_pos
  calc (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ (s + 1)
      ≤ 1 * ((μ * r) * (P.σ1 / n)) * γ ^ (s + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hc1 (le_mul_of_one_le_left (by positivity) hμr1)
          (by positivity) zero_le_one
    _ = ((μ * r / n) * P.σ1) * γ ^ (s + 1) := by ring

end Step1LInf

/-! ### 2. Shared Step-2 Row Bound for $\Delta^{t+1,i}$ (`main.tex:445–497, 706–716`) -/

section Step2Delta

private lemma spectralNorm_diagonal_le_of_nonneg {r : ℕ} {d : Fin r → ℝ} {c : ℝ}
    (hd : ∀ k : Fin r, 0 ≤ d k) (hle : ∀ k : Fin r, d k ≤ c) (hc : 0 ≤ c) :
    Matrix.spectralNorm (Matrix.diagonal d) ≤ c := by
  refine (Matrix.spectralNorm_le_iff hc).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp k = d k * x.ofLp k := by
    change ((Matrix.diagonal d) *ᵥ x.ofLp) k = _; rw [Matrix.mulVec_diagonal]
  rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd k) (hle k) 2) (sq_nonneg _)

/-- Shared Step-2 bound (`main.tex:445–497, 706–716`): for any `t, i` and row index `idx`, if
$\lVert E^{t,i}\rVert_2 \le \frac{1}{C_0}\frac{\sigma_r^\star}{\kappa\mu r}\gamma^{t+1}$ (`4 ≤ C₀`),
then $\lVert \Delta^{t+1,i}_{\mathrm{idx},:}\rVert_2 \le
\frac{16}{C_0}\frac{1}{\mu r}\sqrt{\frac{\mu r}{n}}\gamma^{t+1} +
\frac{C_0}{(C_0 - 1)\sigma_r^\star}\lVert (\widehat{E^{t,i}} F^{t+1,i})_{\mathrm{idx},:}\rVert_2$.
-/
theorem rmcLooDelta_rowL2Norm_step_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ C₀ : ℝ}
    (hinc : P.IsIncoherent μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC₀ : 4 ≤ C₀)
    (i : Fin (2 * n + 1)) (t : ℕ)
    (hE : Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) ≤
      (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))
    (idx : Fin n ⊕ Fin n) :
    (rmcLooDelta P Ω T p β γ i (t + 1)).rowL2Norm idx ≤
      (16 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (C₀ / ((C₀ - 1) * P.σr)) *
          (Matrix.blockDilation (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) *
            rmcLooF P Ω T p β γ i (t + 1)).rowL2Norm idx := by
  let E := rmcLooE P.Lstar P.Sstar Ω T p β γ r i t
  let M := P.Lstar + E
  let U := rmcLooU P Ω T p β γ i (t + 1)
  let V := rmcLooV P Ω T p β γ i (t + 1)
  let σ := rmcLooσ P Ω T p β γ i (t + 1)
  let F := rmcLooF P Ω T p β γ i (t + 1)
  let H := rmcLooH P Ω T p β γ i (t + 1)
  let G := rmcLooG P Ω T p β γ i (t + 1)
  have hμ1 : 1 ≤ μ := hinc.one_le
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₀1_pos : 0 < C₀ - 1 := by linarith
  have hE_C0 : Matrix.spectralNorm E ≤ (1 / C₀) * P.σr :=
    spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 hC₀_pos le_rfl i t hE
  have hE_half : Matrix.spectralNorm E ≤ P.σr / 2 := by
    simpa only [one_div_mul_eq_div] using
      spectralNorm_rmcLooE_le_div P Ω T hμ1 hγ0 hγ1 two_pos (by linarith) i t hE
  obtain ⟨hU, hV, hσ_pos, hσ_diff, -⟩ := rmcLoo_svd_props_of_spectralNorm_le P Ω T p β γ i t hE_half
  have hr : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact P.hr_lt.le
  have hMV : M * V = U * Matrix.diagonal σ := by
    dsimp only [M, U, V, σ]
    rw [rmcLooU_succ, rmcLooV_succ, rmcLooσ_succ]
    exact Matrix.mul_topRightSingularCols _ hr
  have hMtU : Mᵀ * U = V * Matrix.diagonal σ := by
    dsimp only [M, U, V, σ]
    rw [rmcLooU_succ, rmcLooV_succ, rmcLooσ_succ]
    exact Matrix.transpose_mul_topLeftSingularCols _ hr
  have hBL_F : Matrix.blockDilation M * F = F * Matrix.diagonal σ := by
    have hhalf := Matrix.blockDilation_mul_halfScaleFromRows M hMV hMtU
    rw [← rmcLooF_def, Matrix.mul_smul, Matrix.smul_mul] at hhalf
    exact smul_right_injective (Matrix (Fin n ⊕ Fin n) (Fin r) ℝ)
      (div_pos one_pos (Real.sqrt_pos.mpr two_pos)).ne' hhalf
  have hDinv : Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; by_cases h : a = b
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hσ_pos a).ne'
    · simp [Matrix.diagonal, h]
  have hDs_inv : Matrix.diagonal P.σstar * Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; by_cases h : a = b
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (P.hσ_pos a).ne'
    · simp [Matrix.diagonal, h]
  have hF_eq : F = Matrix.blockDilation M * F * Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
    rw [hBL_F, Matrix.mul_assoc, hDinv, Matrix.mul_one]
  let T₁ := rmcFstar P * ((Matrix.diagonal P.σstar * H - G * Matrix.diagonal P.σstar) *
    Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹))
  let T₂ := rmcFstar P * Matrix.diagonal P.σstar * H *
    (Matrix.diagonal (fun k ↦ (σ k)⁻¹) - Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹))
  let T₃ := rmcFtildeStar P * Matrix.diagonal P.σstar * ((rmcFtildeStar P)ᵀ * F) *
    Matrix.diagonal (fun k ↦ (σ k)⁻¹)
  let T₄ := Matrix.blockDilation E * F * Matrix.diagonal (fun k ↦ (σ k)⁻¹)
  have hDelta_decomp : rmcLooDelta P Ω T p β γ i (t + 1) =
      T₁ + T₂ - (1 / 2 : ℝ) • T₃ + T₄ := by
    rw [rmcLooDelta_def]
    change F - rmcFstar P * G = T₁ + T₂ - (1 / 2 : ℝ) • T₃ + T₄
    conv_lhs => rw [hF_eq, Matrix.blockDilation_add P.Lstar E, Matrix.add_mul, Matrix.add_mul,
      blockDilation_Lstar_eq P]
    have hH_expand : (1 / 2 : ℝ) • (rmcFstar P * Matrix.diagonal P.σstar * (rmcFstar P)ᵀ -
        rmcFtildeStar P * Matrix.diagonal P.σstar * (rmcFtildeStar P)ᵀ) * F *
        Matrix.diagonal (fun k ↦ (σ k)⁻¹) =
        rmcFstar P * Matrix.diagonal P.σstar * H * Matrix.diagonal (fun k ↦ (σ k)⁻¹) -
          (1 / 2 : ℝ) • T₃ := by
      dsimp only [H, T₃, F]; rw [rmcLooH_def]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_assoc, smul_sub]
    rw [hH_expand]
    have hT12 : T₁ + T₂ =
        rmcFstar P * Matrix.diagonal P.σstar * H * Matrix.diagonal (fun k ↦ (σ k)⁻¹) -
          rmcFstar P * G := by
      dsimp only [T₁, T₂]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [hDs_inv, Matrix.mul_one]
      abel
    rw [hT12]; dsimp only [T₄]; abel
  obtain ⟨A_H, B_H, σ_H, hAH, hBH, hσH, hSVD_H, hG_AB⟩ := exists_svd_svdPolar H
  have hSVD_H' : (1 / 2 : ℝ) • ((Matrix.fromRows P.Ustar P.Vstar)ᵀ * Matrix.fromRows U V) =
      A_H * Matrix.diagonal σ_H * B_Hᵀ := by
    rw [← rmcFstar_def, ← rmcLooF_def, ← rmcLooH_def]; exact hSVD_H
  have hM_pos (k : Fin r) : 0 < M.singularValue k := by
    have := hσ_pos k
    rwa [rmcLooσ_succ, Matrix.topSingularValues_apply] at this
  have hM_orth : ∀ z ∈ (LinearMap.range ((1 / Real.sqrt 2) • Matrix.fromRows U V).toEuclideanLin)ᗮ,
      ⟪z, (Matrix.blockDilation M).toEuclideanLin z⟫_ℝ ≤ M.singularValue r * ‖z‖ ^ 2 := by
    intro z hz
    dsimp only [U, V] at hz
    rw [rmcLooU_succ, rmcLooV_succ] at hz
    exact Matrix.inner_blockDilation_le_singularValue_of_mem_orthogonal hM_pos hz
  have hσ_eq (k : Fin r) : σ k = M.singularValue k := by
    dsimp only [σ]; rw [rmcLooσ_succ, Matrix.topSingularValues_apply]
  have hcomm := (Matrix.jordanWielandt_diagonal_commutator_le (L := M) rfl
    (Matrix.isOrthonormalCols_iff.mpr P.hU_orth) (Matrix.isOrthonormalCols_iff.mpr P.hV_orth)
    P.hL_eq P.hσ_anti P.σr_le_σstar P.σr_pos.le P.σ1_pos.le P.σstar_le_σ1 hU hV hMV hMtU
    hM_orth hσ_eq (lt_of_le_of_lt hE_half (half_lt_self P.σr_pos))
    hAH hBH hσH hSVD_H').2
  have hproc_op := Matrix.jordanWielandt_procrustes_spectralNorm_le (L := M) rfl
    (Matrix.isOrthonormalCols_iff.mpr P.hU_orth) (Matrix.isOrthonormalCols_iff.mpr P.hV_orth)
    P.hL_eq P.σr_pos P.σr_le_σstar hU hV hMV hMtU hM_orth hE_half hAH hBH hσH hSVD_H'
  rw [← rmcFstar_def, ← rmcLooF_def, ← rmcLooH_def, ← hG_AB, ← rmcLooG_def] at hcomm
  rw [← rmcFstar_def, ← rmcLooF_def, ← hG_AB, ← rmcLooG_def] at hproc_op
  have hσ_inv_C0 : Matrix.spectralNorm (Matrix.diagonal (fun k ↦ (σ k)⁻¹)) ≤
      C₀ / ((C₀ - 1) * P.σr) := by
    refine spectralNorm_diagonal_le_of_nonneg (fun k ↦ inv_nonneg.mpr (hσ_pos k).le)
      (fun k ↦ ?_) (by have := P.σr_pos; positivity)
    have hlow : ((C₀ - 1) / C₀) * P.σr ≤ σ k := by
      have hw := (abs_sub_le_iff.mp (hσ_diff k)).2
      have hsr := P.σr_le_σstar k
      have h1 : P.σr - (1 / C₀) * P.σr = ((C₀ - 1) / C₀) * P.σr := by field_simp [hC₀_pos.ne']
      linarith
    calc (σ k)⁻¹ ≤ (((C₀ - 1) / C₀) * P.σr)⁻¹ :=
          inv_anti₀ (by have := P.σr_pos; positivity) hlow
      _ = C₀ / ((C₀ - 1) * P.σr) := by field_simp [hC₀_pos.ne', hC₀1_pos.ne', P.σr_pos.ne']
  have hσ_inv_two : Matrix.spectralNorm (Matrix.diagonal (fun k ↦ (σ k)⁻¹)) ≤ 2 / P.σr :=
    hσ_inv_C0.trans (by
      have h1 : C₀ / (C₀ - 1) ≤ 2 := by rw [div_le_iff₀ hC₀1_pos]; linarith
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right h1 P.σr_pos.le)
  have hσs_inv : Matrix.spectralNorm (Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹)) ≤ 1 / P.σr :=
    spectralNorm_diagonal_le_of_nonneg (fun k ↦ inv_nonneg.mpr (P.hσ_pos k).le)
      (fun k ↦ by rw [one_div]; exact inv_anti₀ P.σr_pos (P.σr_le_σstar k))
      (by have := P.σr_pos; positivity)
  have hFs_idx : (rmcFstar P).rowL2Norm idx ≤ Real.sqrt (μ * r / n) :=
    ((rmcFstar P).rowL2Norm_le_maxRowEuclideanNorm idx).trans
      (maxRowEuclideanNorm_rmcFstar_le P hinc)
  have hFts_idx : (rmcFtildeStar P).rowL2Norm idx ≤ Real.sqrt (μ * r / n) :=
    ((rmcFtildeStar P).rowL2Norm_le_maxRowEuclideanNorm idx).trans
      (maxRowEuclideanNorm_rmcFtildeStar_le P hinc)
  have hT₁_le : T₁.rowL2Norm idx ≤
      (4 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
    have hκ1 := P.one_le_κ
    have hκ_pos := P.κ_pos
    have hden : P.σr / 2 ≤ P.σr - Matrix.spectralNorm E := by linarith
    have hcomm4 : Matrix.spectralNorm (Matrix.diagonal P.σstar * H - G * Matrix.diagonal P.σstar) ≤
        4 * P.κ * Matrix.spectralNorm E := by
      refine hcomm.trans ?_
      have hdiv : P.σ1 / (P.σr - Matrix.spectralNorm E) ≤ 2 * P.κ := by
        calc P.σ1 / (P.σr - Matrix.spectralNorm E)
            ≤ P.σ1 / (P.σr / 2) :=
              div_le_div_of_nonneg_left P.σ1_pos.le (half_pos P.σr_pos) hden
          _ = 2 * P.κ := by rw [P.κ_def]; ring
      exact mul_le_mul_of_nonneg_right (by linarith) (Matrix.spectralNorm_nonneg E)
    have hR : Matrix.spectralNorm ((Matrix.diagonal P.σstar * H - G * Matrix.diagonal P.σstar) *
        Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹)) ≤
        (4 / C₀) * (1 / (μ * r)) * γ ^ (t + 1) := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      calc Matrix.spectralNorm (Matrix.diagonal P.σstar * H - G * Matrix.diagonal P.σstar) *
              Matrix.spectralNorm (Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹))
          ≤ (4 * P.κ * Matrix.spectralNorm E) * (1 / P.σr) :=
            mul_le_mul hcomm4 hσs_inv (Matrix.spectralNorm_nonneg _)
              (mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg E))
        _ ≤ (4 * P.κ * ((1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))) * (1 / P.σr) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hE (by positivity)) (by have := P.σr_pos; positivity)
        _ = (4 / C₀) * (1 / (μ * r)) * γ ^ (t + 1) := by
            field_simp [P.κ_pos.ne', (by positivity : μ ≠ 0), (by positivity : (r : ℝ) ≠ 0),
              P.σr_pos.ne', hC₀_pos.ne']
    refine (rowL2Norm_mul_le _ _ idx).trans ?_
    exact (mul_le_mul hFs_idx hR (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT₂_le : T₂.rowL2Norm idx ≤
      (2 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
    have hH_norm : Matrix.spectralNorm H ≤ 1 := by
      have hs2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
      have heq : H = ((1 / Real.sqrt 2) • rmcFstar P)ᵀ * ((1 / Real.sqrt 2) • F) := by
        dsimp only [H, F]
        rw [rmcLooH_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2]
      have hF_orth : ((1 / Real.sqrt 2) • F).IsOrthonormalCols := by
        dsimp only [F]; rw [rmcLooF_def]; exact Matrix.halfScaleFromRows_isOrthonormalCols hU hV
      rw [heq]
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      rw [Matrix.spectralNorm_transpose]
      exact (mul_le_mul
        (spectralNorm_le_one_of_orthonormalCols
          (Matrix.isOrthonormalCols_iff.mp (rmcFstar_half_isOrthonormalCols P)))
        (spectralNorm_le_one_of_orthonormalCols (Matrix.isOrthonormalCols_iff.mp hF_orth))
        (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hinv_diff : Matrix.spectralNorm
        (Matrix.diagonal (fun k ↦ (σ k)⁻¹) - Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹)) ≤
        (2 / P.σr ^ 2) * Matrix.spectralNorm E := by
      have hdiag_sub : Matrix.diagonal (fun k ↦ (σ k)⁻¹) -
          Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹) =
          Matrix.diagonal fun k ↦ (σ k)⁻¹ - (P.σstar k)⁻¹ := by
        ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, h]
      have hup_nn : 0 ≤ (2 / P.σr ^ 2) * Matrix.spectralNorm E :=
        mul_nonneg (by have := P.σr_pos; positivity) (Matrix.spectralNorm_nonneg E)
      rw [hdiag_sub]
      refine (Matrix.spectralNorm_le_iff hup_nn).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hup_nn (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_abs : |(σ k)⁻¹ - (P.σstar k)⁻¹| ≤ (2 / P.σr ^ 2) * Matrix.spectralNorm E := by
        have h1 : (σ k)⁻¹ - (P.σstar k)⁻¹ = (P.σstar k - σ k) / (σ k * P.σstar k) :=
          inv_sub_inv (hσ_pos k).ne' (P.hσ_pos k).ne'
        have hσ_half : P.σr / 2 ≤ σ k := by
          linarith [(abs_sub_le_iff.mp (hσ_diff k)).2, P.σr_le_σstar k]
        have hprod_ge : P.σr ^ 2 / 2 ≤ σ k * P.σstar k := by
          nlinarith [P.σr_le_σstar k, P.σr_pos]
        rw [h1, abs_div, abs_of_pos (mul_pos (hσ_pos k) (P.hσ_pos k)), abs_sub_comm]
        calc |σ k - P.σstar k| / (σ k * P.σstar k)
            ≤ Matrix.spectralNorm E / (P.σr ^ 2 / 2) :=
              div_le_div₀ (Matrix.spectralNorm_nonneg E) (hσ_diff k)
                (by have := P.σr_pos; positivity) hprod_ge
          _ = (2 / P.σr ^ 2) * Matrix.spectralNorm E := by ring
      have hcoord : ((Matrix.diagonal fun j ↦ (σ j)⁻¹ - (P.σstar j)⁻¹).toEuclideanLin x).ofLp k =
          ((σ k)⁻¹ - (P.σstar k)⁻¹) * x.ofLp k := by
        change ((Matrix.diagonal fun j ↦ (σ j)⁻¹ - (P.σstar j)⁻¹) *ᵥ x.ofLp) k = _
        rw [Matrix.mulVec_diagonal]
      rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs,
        ← sq_abs ((σ k)⁻¹ - _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk_abs 2) (sq_nonneg _)
    have hT2_assoc : T₂ = rmcFstar P * (Matrix.diagonal P.σstar * H *
        (Matrix.diagonal (fun k ↦ (σ k)⁻¹) - Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹))) := by
      dsimp only [T₂]; simp only [Matrix.mul_assoc]
    have hmid : Matrix.spectralNorm (Matrix.diagonal P.σstar * H *
        (Matrix.diagonal (fun k ↦ (σ k)⁻¹) - Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹))) ≤
        (2 / C₀) * (1 / (μ * r)) * γ ^ (t + 1) := by
      calc Matrix.spectralNorm (Matrix.diagonal P.σstar * H *
              (Matrix.diagonal (fun k ↦ (σ k)⁻¹) - Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹)))
          ≤ (Matrix.spectralNorm (Matrix.diagonal P.σstar) * Matrix.spectralNorm H) *
              Matrix.spectralNorm
                (Matrix.diagonal (fun k ↦ (σ k)⁻¹) - Matrix.diagonal (fun k ↦ (P.σstar k)⁻¹)) :=
            (Matrix.spectralNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
                (Matrix.spectralNorm_nonneg _))
        _ ≤ P.σ1 * ((2 / P.σr ^ 2) * Matrix.spectralNorm E) := by
            rw [P.spectralNorm_diagonal_σstar]
            exact mul_le_mul (mul_le_of_le_one_right P.σ1_pos.le hH_norm) hinv_diff
              (Matrix.spectralNorm_nonneg _) P.σ1_pos.le
        _ ≤ P.σ1 * ((2 / P.σr ^ 2) *
              ((1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hE (by have := P.σr_pos; positivity)) P.σ1_pos.le
        _ = (2 / C₀) * (1 / (μ * r)) * γ ^ (t + 1) := by
            rw [P.κ_def]
            field_simp [P.σ1_pos.ne', P.σr_pos.ne', hC₀_pos.ne', (by positivity : μ ≠ 0),
              (by positivity : (r : ℝ) ≠ 0)]
    rw [hT2_assoc]
    exact ((rowL2Norm_mul_le _ _ idx).trans
      (mul_le_mul hFs_idx hmid (Matrix.spectralNorm_nonneg _) (by positivity))).trans_eq (by ring)
  have hT₃_le : (1 / 2 : ℝ) * T₃.rowL2Norm idx ≤
      (10 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
    have hFtF : Matrix.spectralNorm ((rmcFtildeStar P)ᵀ * F) ≤
        (8 / P.σr) * Matrix.spectralNorm E := by
      have horth0 : (rmcFtildeStar P)ᵀ * (rmcFstar P * G) = 0 := by
        rw [← Matrix.mul_assoc]
        have h0 : (rmcFtildeStar P)ᵀ * rmcFstar P = 0 := by
          simpa using congrArg Matrix.transpose (rmcFstar_transpose_mul_rmcFtildeStar P)
        rw [h0, Matrix.zero_mul]
      have hdiff_eq : (rmcFtildeStar P)ᵀ * F = (rmcFtildeStar P)ᵀ * (F - rmcFstar P * G) := by
        rw [Matrix.mul_sub, horth0, sub_zero]
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [hdiff_eq]
      calc Matrix.spectralNorm ((rmcFtildeStar P)ᵀ * (F - rmcFstar P * G))
          ≤ Matrix.spectralNorm (rmcFtildeStar P)ᵀ * Matrix.spectralNorm (F - rmcFstar P * G) :=
            Matrix.spectralNorm_mul_le _ _
        _ ≤ 2 * ((4 / P.σr) * Matrix.spectralNorm E) := by
            rw [Matrix.spectralNorm_transpose]
            exact mul_le_mul ((spectralNorm_rmcFtildeStar_le P).trans hsqrt2_le) hproc_op
              (Matrix.spectralNorm_nonneg _) zero_le_two
        _ = (8 / P.σr) * Matrix.spectralNorm E := by ring
    have hT3_assoc : T₃ = rmcFtildeStar P *
        (Matrix.diagonal P.σstar * ((rmcFtildeStar P)ᵀ * F) *
          Matrix.diagonal (fun k ↦ (σ k)⁻¹)) := by
      dsimp only [T₃]; simp only [Matrix.mul_assoc]
    have hmid : Matrix.spectralNorm
        (Matrix.diagonal P.σstar * ((rmcFtildeStar P)ᵀ * F) *
          Matrix.diagonal (fun k ↦ (σ k)⁻¹)) ≤
        (16 / C₀) * (1 / (μ * r)) * γ ^ (t + 1) := by
      calc Matrix.spectralNorm (Matrix.diagonal P.σstar * ((rmcFtildeStar P)ᵀ * F) *
              Matrix.diagonal (fun k ↦ (σ k)⁻¹))
          ≤ (Matrix.spectralNorm (Matrix.diagonal P.σstar) *
              Matrix.spectralNorm ((rmcFtildeStar P)ᵀ * F)) *
              Matrix.spectralNorm (Matrix.diagonal (fun k ↦ (σ k)⁻¹)) :=
            (Matrix.spectralNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
                (Matrix.spectralNorm_nonneg _))
        _ ≤ (P.σ1 * ((8 / P.σr) * Matrix.spectralNorm E)) * (2 / P.σr) := by
            rw [P.spectralNorm_diagonal_σstar]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hFtF P.σ1_pos.le) hσ_inv_two
              (Matrix.spectralNorm_nonneg _)
              (mul_nonneg P.σ1_pos.le (mul_nonneg (by have := P.σr_pos; positivity)
                (Matrix.spectralNorm_nonneg E)))
        _ ≤ (P.σ1 * ((8 / P.σr) *
              ((1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)))) * (2 / P.σr) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hE (by have := P.σr_pos; positivity)) P.σ1_pos.le)
              (by have := P.σr_pos; positivity)
        _ = (16 / C₀) * (1 / (μ * r)) * γ ^ (t + 1) := by
            rw [P.κ_def]
            field_simp [P.σ1_pos.ne', P.σr_pos.ne', hC₀_pos.ne', (by positivity : μ ≠ 0),
              (by positivity : (r : ℝ) ≠ 0)]; ring
    rw [hT3_assoc]
    have hrow3 := (rowL2Norm_mul_le _ _ idx).trans
      (mul_le_mul hFts_idx hmid (Matrix.spectralNorm_nonneg _) (by positivity))
    calc (1 / 2 : ℝ) * (rmcFtildeStar P *
            (Matrix.diagonal P.σstar * ((rmcFtildeStar P)ᵀ * F) *
              Matrix.diagonal (fun k ↦ (σ k)⁻¹))).rowL2Norm idx
        ≤ (1 / 2 : ℝ) * (Real.sqrt (μ * r / n) * ((16 / C₀) * (1 / (μ * r)) * γ ^ (t + 1))) :=
          mul_le_mul_of_nonneg_left hrow3 (by positivity)
      _ = (8 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by ring
      _ ≤ (10 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact div_le_div_of_nonneg_right (by norm_num) hC₀_pos.le
  have hT₄_le : T₄.rowL2Norm idx ≤
      (C₀ / ((C₀ - 1) * P.σr)) *
        (Matrix.blockDilation (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) *
          rmcLooF P Ω T p β γ i (t + 1)).rowL2Norm idx :=
    (rowL2Norm_mul_le (Matrix.blockDilation E * F) _ idx).trans
      ((mul_le_mul_of_nonneg_left hσ_inv_C0 ((Matrix.blockDilation E * F).rowL2Norm_nonneg idx))
        |>.trans_eq (mul_comm _ _))
  rw [hDelta_decomp]
  have htri : (T₁ + T₂ - (1 / 2 : ℝ) • T₃ + T₄).rowL2Norm idx ≤
      T₁.rowL2Norm idx + T₂.rowL2Norm idx + (1 / 2 : ℝ) * T₃.rowL2Norm idx + T₄.rowL2Norm idx := by
    have h1 := (T₁ + T₂ - (1 / 2 : ℝ) • T₃).rowL2Norm_add_le T₄ idx
    have h2 : (T₁ + T₂ - (1 / 2 : ℝ) • T₃).rowL2Norm idx ≤
        (T₁ + T₂).rowL2Norm idx + (1 / 2 : ℝ) * T₃.rowL2Norm idx := by
      rw [sub_eq_add_neg]
      refine ((T₁ + T₂).rowL2Norm_add_le (-((1 / 2 : ℝ) • T₃)) idx).trans ?_
      rw [Matrix.rowL2Norm_neg, Matrix.rowL2Norm_smul, abs_of_pos (by positivity)]
    have h3 := T₁.rowL2Norm_add_le T₂ idx
    linarith
  have hsum16 :
      (4 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (2 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (10 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) =
      (16 / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by ring
  linarith

end Step2Delta

end Papers.arxiv_2407_19446
