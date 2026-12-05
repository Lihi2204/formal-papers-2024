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

public import Papers.arxiv_2407_19446.Perturbation

/-!
# Outlier Thresholding Support and Perturbation Bounds (`arXiv:2407.19446v1`)

Outlier thresholding support inclusion and entrywise error bound (`\label{lem:thresh}`, Section 3
and Appendix A.3), together with spectral, row-$\ell_2$, and Frobenius leave-one-out difference
bounds for the outlier perturbation $E_1^{t,i}$.

## Main declarations

* `outlier_threshold_support_and_bound`: Lemma 2 (`\label{lem:thresh}`, Appendix A.3).
* `rmcLooE1_spectralNorm_le`: spectral norm bound on $E_1^{t,i}$ (`\eqref{eq:S_init_op}`).
* `rowL2Norm_sparse_mul_le`, `rmcLooE1_row_mul_le`: sparse row-$\ell_2$ bounds for $E_1^{t,i} W$.
* `obsProj_sub_obsProjLOO_outlier_frob_le`: Frobenius leave-one-out difference bound (`B_1`, `B_2`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v1`):
* Section 3, Appendix A.3, and Sections 4–5 outlier bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

section OutlierThresholding

/-- Outlier thresholding support inclusion and entrywise bound (`\label{lem:thresh}`, Appendix A.3):
if $\frac{\mu r}{n}\sigma_1^\star \le \beta \le C_{\mathrm{init}}\frac{\mu r}{n}\sigma_1^\star$ and
$\lVert L^{t,i} - L^\star\rVert_\infty \le (\frac{\mu r}{n}\sigma_1^\star)\gamma^t$, then
$\mathrm{Supp}(S^{t,i}) \subseteq \Omega^{(-i)} \cap \Omega_{S^\star}$ and
$\lVert \mathcal{P}_\Omega^{(-i)}(S^{t,i} - S^\star)\rVert_\infty \le
(K + B) C_{\mathrm{init}} (\frac{\mu r}{n}\sigma_1^\star)\gamma^t$. -/
theorem outlier_threshold_support_and_bound {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p β γ μ C_init : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (i : Fin (2 * n + 1)) (t : ℕ)
    (hL_err : maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar) ≤
      ((μ * r / n) * P.σ1) * γ ^ t) :
    (∀ j k : Fin n, rmcLooS P.Lstar P.Sstar Ω T p β γ r i t j k ≠ 0 →
      obsProjLOO Ω i P.Sstar j k ≠ 0) ∧
      maxAbsNorm (obsProjLOO Ω i (rmcLooS P.Lstar P.Sstar Ω T p β γ r i t - P.Sstar)) ≤
        ((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hσ1_pos := P.σ1_pos
  have hbase_pos : 0 < (μ * r / n) * P.σ1 := by positivity
  have hβ_pos : 0 < β := lt_of_lt_of_le hbase_pos hβ_low
  let ξ := rmcThresholdParam β γ t
  have hξ_pos : 0 < ξ := rmcThresholdParam_pos hβ_pos hγ t
  have hξ_low : ((μ * r / n) * P.σ1) * γ ^ t ≤ ξ := by
    dsimp only [ξ]; rw [rmcThresholdParam_def]
    exact mul_le_mul_of_nonneg_right hβ_low (pow_nonneg hγ.le t)
  have hξ_up : ξ ≤ C_init * (((μ * r / n) * P.σ1) * γ ^ t) := by
    dsimp only [ξ]; rw [rmcThresholdParam_def]
    calc β * γ ^ t ≤ (C_init * ((μ * r / n) * P.σ1)) * γ ^ t :=
          mul_le_mul_of_nonneg_right hβ_up (pow_nonneg hγ.le t)
      _ = C_init * (((μ * r / n) * P.σ1) * γ ^ t) := by ring
  have hT0 : T ξ 0 = 0 := hT.vanish hξ_pos (by simp [hξ_pos.le])
  let Lt := rmcLooL P.Lstar P.Sstar Ω T p β γ r i t
  have hentry_err (j k : Fin n) : |(P.Lstar - Lt) j k| ≤ ξ := by
    have h1 := (abs_apply_le_maxAbsNorm (Lt - P.Lstar) j k).trans (hL_err.trans hξ_low)
    rwa [Matrix.sub_apply, abs_sub_comm, ← Matrix.sub_apply] at h1
  have hmask_active (j k : Fin n) :
      obsProjLOO Ω i (P.Lstar + P.Sstar - Lt) j k = 0 ∨
        (obsProjLOO Ω i (P.Lstar + P.Sstar - Lt) j k = (P.Lstar + P.Sstar - Lt) j k ∧
          obsProjLOO Ω i P.Sstar j k = P.Sstar j k) := by
    rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · by_cases hω : Ω j k <;> simp [hω]
    · by_cases hjm : j = m
      · simp [hjm]
      · by_cases hω : Ω j k <;> simp [hjm, hω]
    · by_cases hkm : k = m
      · simp [hkm]
      · by_cases hω : Ω j k <;> simp [hkm, hω]
  refine ⟨fun j k hS_ne ↦ ?_, ?_⟩
  · intro hSstar_zero
    apply hS_ne
    rw [rmcLooS_def, matThreshold_apply]
    rcases hmask_active j k with hz | ⟨h1, h2⟩
    · rw [hz]; exact hT0
    · rw [h2] at hSstar_zero
      have hval : obsProjLOO Ω i (P.Lstar + P.Sstar - Lt) j k = (P.Lstar - Lt) j k := by
        rw [h1, Matrix.sub_apply, Matrix.add_apply, hSstar_zero, add_zero, ← Matrix.sub_apply]
      rw [hval]
      exact hT.vanish hξ_pos (hentry_err j k)
  · have hK_pos := hT.hK
    have hB_pos := hT.hB
    refine (maxAbsNorm_le_iff _ (by positivity)).mpr fun j k ↦ ?_
    have hobs_case :
        obsProjLOO Ω i (rmcLooS P.Lstar P.Sstar Ω T p β γ r i t - P.Sstar) j k = 0 ∨
          (obsProjLOO Ω i (rmcLooS P.Lstar P.Sstar Ω T p β γ r i t - P.Sstar) j k =
            T ξ ((P.Lstar + P.Sstar - Lt) j k) - P.Sstar j k) := by
      rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · by_cases hω : Ω j k
        · exact Or.inr (by simp [hω, rmcLooS_def, Lt, ξ])
        · exact Or.inl (by simp [hω])
      · by_cases hjm : j = m
        · exact Or.inl (by simp [hjm])
        · by_cases hω : Ω j k
          · exact Or.inr (by simp [hjm, hω, rmcLooS_def, Lt, ξ])
          · exact Or.inl (by simp [hjm, hω])
      · by_cases hkm : k = m
        · exact Or.inl (by simp [hkm])
        · by_cases hω : Ω j k
          · exact Or.inr (by simp [hkm, hω, rmcLooS_def, Lt, ξ])
          · exact Or.inl (by simp [hkm, hω])
    rcases hobs_case with hz | heq
    · rw [hz, abs_zero]; positivity
    · rw [heq]
      have hsplit : T ξ ((P.Lstar + P.Sstar - Lt) j k) - P.Sstar j k =
          (T ξ ((P.Lstar + P.Sstar - Lt) j k) - T ξ (P.Sstar j k)) +
            (T ξ (P.Sstar j k) - P.Sstar j k) := by ring
      have hdiff : (P.Lstar + P.Sstar - Lt) j k - P.Sstar j k = (P.Lstar - Lt) j k := by
        simp only [Matrix.sub_apply, Matrix.add_apply]; ring
      calc |T ξ ((P.Lstar + P.Sstar - Lt) j k) - P.Sstar j k|
          ≤ |T ξ ((P.Lstar + P.Sstar - Lt) j k) - T ξ (P.Sstar j k)| +
              |T ξ (P.Sstar j k) - P.Sstar j k| := by
            rw [hsplit]; exact abs_add_le _ _
        _ ≤ K * |(P.Lstar + P.Sstar - Lt) j k - P.Sstar j k| + B * ξ :=
            add_le_add (hT.lipschitz hξ_pos _ _) (hT.bias_bound hξ_pos _)
        _ ≤ K * ξ + B * ξ := by
            rw [hdiff]
            exact add_le_add_left (mul_le_mul_of_nonneg_left (hentry_err j k) hK_pos.le) _
        _ = (K + B) * ξ := by ring
        _ ≤ ((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t) := by
            calc (K + B) * ξ ≤ (K + B) * (C_init * (((μ * r / n) * P.σ1) * γ ^ t)) :=
                  mul_le_mul_of_nonneg_left hξ_up (by positivity)
              _ = ((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t) := by ring

/-- Support of $\mathcal{P}_\Omega^{(-i)}(S^{t,i} - S^\star)$ is contained in the support of
$\mathcal{P}_\Omega(S^\star)$ whenever $\mathrm{Supp}(S^{t,i}) \subseteq
\Omega^{(-i)} \cap \Omega_{S^\star}$. -/
theorem isRowColSparse_obsProjLOO_outlier_sub {n : ℕ} (Ω : Fin n → Fin n → Bool)
    {S Sstar : Matrix (Fin n) (Fin n) ℝ} {α p : ℝ} (i : Fin (2 * n + 1))
    (hSstar : IsOutlierSparse Ω Sstar α p)
    (hsupp : ∀ j k : Fin n, S j k ≠ 0 → obsProjLOO Ω i Sstar j k ≠ 0) :
    IsRowColSparse (obsProjLOO Ω i (S - Sstar)) (2 * α * p * n) := by
  rw [isOutlierSparse_def] at hSstar
  refine hSstar.of_support_subset fun j k hne ↦ ?_
  have h1 : obsProjLOO Ω i Sstar j k ≠ 0 := by
    by_cases hSj : S j k = 0
    · rw [obsProjLOO_sub, Matrix.sub_apply] at hne
      have hSj0 : obsProjLOO Ω i S j k = 0 := by
        rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [hSj]
      rw [hSj0, zero_sub, neg_ne_zero] at hne
      exact hne
    · exact hsupp j k hSj
  intro h0
  apply h1
  rcases looIdx_cases i with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa using h0
  · rw [obsProjLOO_rowLOO, h0, ite_self]
  · rw [obsProjLOO_colLOO, h0, ite_self]

private lemma outlier_scale_coeff_le {n r : ℕ} (P : RMCProblem n r)
    {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α γ μ C_init C₀ M : ℝ} (hp : 0 < p) (hα : 0 ≤ α) (hμ : 1 ≤ μ) (hγ : 0 < γ)
    (hC_init : 1 ≤ C_init) (hC₀ : 0 < C₀)
    (hα_up : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (t : ℕ) (hmax : M ≤ ((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t)) :
    p⁻¹ * ((2 * α * p * n) * M) ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hσ1_pos := P.σ1_pos
  have hKB_ne : K + B ≠ 0 := (add_pos hT.hK hT.hB).ne'
  have hCi_ne : C_init ≠ 0 := by positivity
  have hCth_pos : 0 < (K + B) * C_init := mul_pos (add_pos hT.hK hT.hB) (by positivity)
  have hs_nn : 0 ≤ 2 * α * p * n := by positivity
  calc p⁻¹ * ((2 * α * p * n) * M)
      ≤ p⁻¹ * ((2 * α * p * n) * (((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax hs_nn) (inv_nonneg.mpr hp.le)
    _ = 2 * α * ((K + B) * C_init) * (μ * r * P.σ1 * γ ^ t) := by
        field_simp [hp.ne', hn_pos.ne']
    _ ≤ 2 * ((1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
          (γ / ((K + B) * C_init))) * ((K + B) * C_init) * (μ * r * P.σ1 * γ ^ t) := by
        gcongr
    _ = (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) := by
        rw [P.κ_def]
        field_simp [hC₀.ne', hKB_ne, hCi_ne, P.σr_pos.ne', P.σ1_pos.ne', hr_pos.ne',
          (by positivity : μ ≠ 0)]
        rw [pow_succ]; ring

/-- Spectral norm bound on $E_1^{t,i}$ (`\eqref{eq:S_init_op}`, `main.tex:684`): under
Assumption 3 and $\alpha \le \frac{1}{4 C_0 \kappa^2 \mu^2 r^2}\frac{\gamma}{C_{\mathrm{thresh}}}$,
$\lVert E_1^{t,i}\rVert_2 \le \frac{1}{2 C_0}\frac{\sigma_r^\star}{\kappa \mu r}\gamma^{t+1}$. -/
theorem rmcLooE1_spectralNorm_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ C_init C₀ : ℝ} (hp : 0 < p) (hα : 0 ≤ α) (hμ : 1 ≤ μ) (hγ : 0 < γ)
    (hC_init : 1 ≤ C_init) (hC₀ : 0 < C₀)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hα_up : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (i : Fin (2 * n + 1)) (t : ℕ)
    (hL_err : maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar) ≤
      ((μ * r / n) * P.σ1) * γ ^ t) :
    Matrix.spectralNorm (rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i t) ≤
      (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) := by
  obtain ⟨hsupp, hmax⟩ := outlier_threshold_support_and_bound P Ω hT
    (lt_of_lt_of_le zero_lt_one hμ) hγ hC_init hβ_low hβ_up i t hL_err
  have hsparse := isRowColSparse_obsProjLOO_outlier_sub Ω i hSstar hsupp
  have hs_nn : 0 ≤ 2 * α * p * n := by positivity
  rw [rmcLooE1_def, Matrix.spectralNorm_smul, abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left (sparse_spectralNorm_le hs_nn hsparse)
    (inv_nonneg.mpr hp.le)).trans
    (outlier_scale_coeff_le P hT hp hα hμ hγ hC_init hC₀ hα_up t hmax)

/-- Sparse matrix row-multiplication bound: if $M$ is $s$-sparse, then
$\lVert (M W)_{m,:}\rVert_2 \le s \lVert M\rVert_\infty \lVert W\rVert_{2,\infty}$. -/
theorem rowL2Norm_sparse_mul_le {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hM : IsRowColSparse M s) (W : Matrix (Fin n) (Fin r) ℝ) (m : Fin n) :
    (M * W).rowL2Norm m ≤ s * maxAbsNorm M * W.maxRowEuclideanNorm := by
  rw [isRowColSparse_def] at hM
  let e := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  let u : Fin n → EuclideanSpace ℝ (Fin r) := fun k ↦ e (fun j ↦ W k j)
  let v : EuclideanSpace ℝ (Fin r) := e (fun j ↦ (M * W) m j)
  have hv_norm : (M * W).rowL2Norm m = ‖v‖ := by
    refine (sq_eq_sq₀ ((M * W).rowL2Norm_nonneg m) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, (M * W).rowL2Norm_sq m]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [v, e, Real.norm_eq_abs, sq_abs]
  have hu_norm (k : Fin n) : ‖u k‖ = W.rowL2Norm k := by
    refine (sq_eq_sq₀ (norm_nonneg _) (W.rowL2Norm_nonneg k)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, W.rowL2Norm_sq k]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [u, e, Real.norm_eq_abs, sq_abs]
  have hv_eq : v = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ M m k ≠ 0), M m k • u k := by
    dsimp only [v]
    simp_rw [u, ← map_smul, ← map_sum]
    apply congrArg e; ext j
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : M m k = 0 <;> simp [hk]
  rw [hv_norm, hv_eq]
  calc ‖∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ M m k ≠ 0), M m k • u k‖
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ M m k ≠ 0), ‖M m k • u k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ M m k ≠ 0),
          maxAbsNorm M * W.maxRowEuclideanNorm := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, hu_norm]
        exact mul_le_mul (abs_apply_le_maxAbsNorm M m k) (W.rowL2Norm_le_maxRowEuclideanNorm k)
          (W.rowL2Norm_nonneg k) (maxAbsNorm_nonneg M)
    _ = ((Finset.univ.filter fun k : Fin n ↦ M m k ≠ 0).card : ℝ) *
          (maxAbsNorm M * W.maxRowEuclideanNorm) := by simp
    _ ≤ s * (maxAbsNorm M * W.maxRowEuclideanNorm) :=
        mul_le_mul_of_nonneg_right (hM.1 m)
          (mul_nonneg (maxAbsNorm_nonneg M) W.maxRowEuclideanNorm_nonneg)
    _ = s * maxAbsNorm M * W.maxRowEuclideanNorm := by ring

/-- Row bound on $E_1^{t,i} W$ and $(E_1^{t,i})^{\mathsf{T}} W$ (`main.tex:513–517, 724`). -/
theorem rmcLooE1_row_mul_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ C_init C₀ : ℝ} (hp : 0 < p) (hα : 0 ≤ α) (hμ : 1 ≤ μ) (hγ : 0 < γ)
    (hC_init : 1 ≤ C_init) (hC₀ : 0 < C₀)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hα_up : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (i : Fin (2 * n + 1)) (t : ℕ)
    (hL_err : maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar) ≤
      ((μ * r / n) * P.σ1) * γ ^ t)
    (W : Matrix (Fin n) (Fin r) ℝ) (m : Fin n) :
    (rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i t * W).rowL2Norm m ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * W.maxRowEuclideanNorm ∧
      ((rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i t)ᵀ * W).rowL2Norm m ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * W.maxRowEuclideanNorm := by
  obtain ⟨hsupp, hmax⟩ := outlier_threshold_support_and_bound P Ω hT
    (lt_of_lt_of_le zero_lt_one hμ) hγ hC_init hβ_low hβ_up i t hL_err
  have hsparse := isRowColSparse_obsProjLOO_outlier_sub Ω i hSstar hsupp
  let D := obsProjLOO Ω i (rmcLooS P.Lstar P.Sstar Ω T p β γ r i t - P.Sstar)
  have hcoeff := outlier_scale_coeff_le P hT hp hα hμ hγ hC_init hC₀ hα_up t hmax
  refine ⟨?_, ?_⟩
  · rw [rmcLooE1_def, Matrix.smul_mul, Matrix.rowL2Norm_smul, abs_of_pos (inv_pos.mpr hp)]
    calc p⁻¹ * (D * W).rowL2Norm m
        ≤ p⁻¹ * ((2 * α * p * n) * maxAbsNorm D * W.maxRowEuclideanNorm) :=
          mul_le_mul_of_nonneg_left (rowL2Norm_sparse_mul_le hsparse W m)
            (inv_nonneg.mpr hp.le)
      _ = (p⁻¹ * ((2 * α * p * n) * maxAbsNorm D)) * W.maxRowEuclideanNorm := by ring
      _ ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
            W.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hcoeff W.maxRowEuclideanNorm_nonneg
  · rw [rmcLooE1_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.rowL2Norm_smul,
      abs_of_pos (inv_pos.mpr hp)]
    calc p⁻¹ * (Dᵀ * W).rowL2Norm m
        ≤ p⁻¹ * ((2 * α * p * n) * maxAbsNorm Dᵀ * W.maxRowEuclideanNorm) :=
          mul_le_mul_of_nonneg_left (rowL2Norm_sparse_mul_le hsparse.transpose W m)
            (inv_nonneg.mpr hp.le)
      _ = (p⁻¹ * ((2 * α * p * n) * maxAbsNorm D)) * W.maxRowEuclideanNorm := by
          rw [maxAbsNorm_transpose]; ring
      _ ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
            W.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hcoeff W.maxRowEuclideanNorm_nonneg

/-- Frobenius bound for $p^{-1}(\mathcal{P}_\Omega - \mathcal{P}_\Omega^{(-m)})(S^t - S^\star) W$
and its transpose (`B_1` in `main.tex:600–612`, `B_2` in `main.tex:946–958`). -/
theorem obsProj_sub_obsProjLOO_outlier_frob_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ C_init C₀ : ℝ} (hp : 0 < p) (hα : 0 ≤ α) (hμ : 1 ≤ μ) (hγ : 0 < γ)
    (hC_init : 1 ≤ C_init) (hC₀ : 0 < C₀)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hα_up : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (m : Fin (2 * n + 1)) (t : ℕ)
    (hL_err : maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t - P.Lstar) ≤
      ((μ * r / n) * P.σ1) * γ ^ t)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    let Diff := obsProj Ω (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar) -
      obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar)
    frobNorm (p⁻¹ • (Diff * W)) ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * W.maxRowEuclideanNorm ∧
      frobNorm (p⁻¹ • (Diffᵀ * W)) ≤
        (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) * W.maxRowEuclideanNorm := by
  intro Diff
  obtain ⟨hsupp, hmax⟩ := outlier_threshold_support_and_bound P Ω hT
    (lt_of_lt_of_le zero_lt_one hμ) hγ hC_init hβ_low hβ_up 0 t hL_err
  have hsparse := isRowColSparse_obsProjLOO_outlier_sub Ω 0 hSstar hsupp
  rw [obsProjLOO_zero] at hsparse hmax
  let D := obsProj Ω (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar)
  have hDiff_eq : Diff = D - zeroRowCol m D := by
    dsimp only [Diff, D]; rw [obsProjLOO_def]
  have hs_nn : 0 ≤ 2 * α * p * n := by positivity
  have hcoeff := outlier_scale_coeff_le P hT hp hα hμ hγ hC_init hC₀ hα_up t hmax
  have hgen {M : Matrix (Fin n) (Fin n) ℝ} (hM_sp : IsRowColSparse M (2 * α * p * n))
      (idx : Fin (2 * n + 1)) :
      frobNorm ((M - zeroRowCol idx M) * W) ≤
        (2 * α * p * n) * maxAbsNorm M * W.maxRowEuclideanNorm := by
    have hM_nn := maxAbsNorm_nonneg M
    have hW_nn := W.maxRowEuclideanNorm_nonneg
    rcases looIdx_cases idx with rfl | ⟨m₀, rfl⟩ | ⟨m₀, rfl⟩
    · simp only [zeroRowCol_zero, sub_self, Matrix.zero_mul, frobNorm_zero]; positivity
    · have hrow_only : frobNorm ((M - zeroRowCol (rowLOO m₀) M) * W) =
          (M * W).rowL2Norm m₀ := by
        refine (sq_eq_sq₀ (frobNorm_nonneg _) ((M * W).rowL2Norm_nonneg m₀)).mp ?_
        rw [frobNorm_sq_eq_sum_rowL2Norm_sq]
        rw [Finset.sum_eq_single m₀]
        · have heq_m₀ : ((M - zeroRowCol (rowLOO m₀) M) * W) m₀ = (M * W) m₀ := by
            ext l; simp [Matrix.mul_apply]
          rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def, heq_m₀]
        · intro j _ hjm₀
          have hz : ((M - zeroRowCol (rowLOO m₀) M) * W) j = 0 := by
            ext l; simp [Matrix.mul_apply, hjm₀]
          have h0 : ((M - zeroRowCol (rowLOO m₀) M) * W).rowL2Norm j = 0 := by
            rw [Matrix.rowL2Norm_eq_zero_iff]; exact hz
          rw [h0]; ring
        · intro h; exact absurd (Finset.mem_univ m₀) h
      rw [hrow_only]
      exact rowL2Norm_sparse_mul_le hM_sp W m₀
    · have hcol_eq : (M - zeroRowCol (colLOO m₀) M) * W =
          Matrix.of fun j l ↦ M j m₀ * W m₀ l := by
        ext j l
        rw [Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single m₀]
        · simp
        · intro k _ hkm₀; simp [hkm₀]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      rw [hcol_eq]
      have hsq : frobNorm (Matrix.of fun j l ↦ M j m₀ * W m₀ l) ^ 2 =
          (∑ j : Fin n, M j m₀ ^ 2) * W.rowL2Norm m₀ ^ 2 := by
        rw [frobNorm_sq_eq_sum_sq, W.rowL2Norm_sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by simp; ring
      have hcol_sum : ∑ j : Fin n, M j m₀ ^ 2 ≤ ((2 * α * p * n) * maxAbsNorm M) ^ 2 := by
        have h1 : ∑ j : Fin n, M j m₀ ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ M j m₀ ≠ 0), M j m₀ ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : M j m₀ = 0 <;> simp [hj]
        rw [h1]
        have hM_sp' := hM_sp
        rw [isRowColSparse_def] at hM_sp'
        have hcard := hM_sp'.2 m₀
        have hcard_ge_one_or_zero := Nat.eq_zero_or_pos
          (Finset.univ.filter fun j : Fin n ↦ M j m₀ ≠ 0).card
        rcases hcard_ge_one_or_zero with hc0 | hcpos
        · have hempty : (Finset.univ.filter fun j : Fin n ↦ M j m₀ ≠ 0) = ∅ :=
            Finset.card_eq_zero.mp hc0
          rw [hempty, Finset.sum_empty]; positivity
        · have h1le : (1 : ℝ) ≤ ((Finset.univ.filter fun j : Fin n ↦ M j m₀ ≠ 0).card : ℝ) :=
            Nat.one_le_cast.mpr hcpos
          have hs1 : 1 ≤ 2 * α * p * n := h1le.trans hcard
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ M j m₀ ≠ 0), M j m₀ ^ 2
              ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ M j m₀ ≠ 0), maxAbsNorm M ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_maxAbsNorm M j m₀) 2
            _ = ((Finset.univ.filter fun j : Fin n ↦ M j m₀ ≠ 0).card : ℝ) *
                  maxAbsNorm M ^ 2 := by simp
            _ ≤ (2 * α * p * n) * maxAbsNorm M ^ 2 :=
                mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
            _ ≤ (2 * α * p * n) ^ 2 * maxAbsNorm M ^ 2 :=
                mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
            _ = ((2 * α * p * n) * maxAbsNorm M) ^ 2 := by ring
      refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
      rw [hsq, mul_pow]
      exact mul_le_mul hcol_sum (pow_le_pow_left₀ (W.rowL2Norm_nonneg m₀)
        (W.rowL2Norm_le_maxRowEuclideanNorm m₀) 2) (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hp), hDiff_eq]
    calc p⁻¹ * frobNorm ((D - zeroRowCol m D) * W)
        ≤ p⁻¹ * ((2 * α * p * n) * maxAbsNorm D * W.maxRowEuclideanNorm) :=
          mul_le_mul_of_nonneg_left (hgen hsparse m) (inv_nonneg.mpr hp.le)
      _ = (p⁻¹ * ((2 * α * p * n) * maxAbsNorm D)) * W.maxRowEuclideanNorm := by ring
      _ ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
            W.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hcoeff W.maxRowEuclideanNorm_nonneg
  · have hDiffT : Diffᵀ = Dᵀ - zeroRowCol (swapLOO m) Dᵀ := by
      rw [hDiff_eq, Matrix.transpose_sub, zeroRowCol_transpose]
    rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hp), hDiffT]
    calc p⁻¹ * frobNorm ((Dᵀ - zeroRowCol (swapLOO m) Dᵀ) * W)
        ≤ p⁻¹ * ((2 * α * p * n) * maxAbsNorm Dᵀ * W.maxRowEuclideanNorm) :=
          mul_le_mul_of_nonneg_left (hgen hsparse.transpose (swapLOO m)) (inv_nonneg.mpr hp.le)
      _ = (p⁻¹ * ((2 * α * p * n) * maxAbsNorm D)) * W.maxRowEuclideanNorm := by
          rw [maxAbsNorm_transpose]; ring
      _ ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
            W.maxRowEuclideanNorm :=
          mul_le_mul_of_nonneg_right hcoeff W.maxRowEuclideanNorm_nonneg

end OutlierThresholding

end Papers.arxiv_2407_19446
