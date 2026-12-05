module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zander W. Blasingame, Chen Liu,
   "AdjointDEIS: Efficient Gradients for Diffusion Models", arXiv:2405.15020 (v1),
   https://arxiv.org/abs/2405.15020v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15020.ConvergenceFirstOrder

/-!
# Second-Order and Unified Global Convergence of AdjointDEIS Solvers

This module formalizes the second-order ($\mathcal{O}(h_{\max}^2)$) global convergence analysis of
`AdjointDEIS-2M` (including its repaired `AdjointDEIS-1` startup step from $t_0$ to $t_1$) across
all three augmented adjoint components
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$,
the unified order-$k$ solver wrapper `adjointDEISRun` ($k \in \{1, 2\}$) and repaired Theorem 2.1
(`adjointDEIS_converges_order_k`), and a simultaneous $k = 1, 2$ non-vacuity benchmark on
`EuclideanSpace ℝ (Fin 2)` under the linear variance-preserving (VP) noise schedule
$(\beta_0 = 1/10, \beta_1 = 20)$.

## Main declarations

* `Papers.arxiv_2405_15020.adjointDEIS2M_global_convergence`: $\mathcal{O}(h_{\max}^2)$ global
  convergence of `adjointDEIS2MRun` across all three adjoint components under $C^2$ regularity and
  the adjacent step-ratio lower bound $\rho_i \ge c > 0$.
* `Papers.arxiv_2405_15020.adjointDEISRun`: unified order-$k$ solver dispatch selecting
  `adjointDEIS1Run` for $k = 1$ and `adjointDEIS2MRun` for $k = 2$.
* `Papers.arxiv_2405_15020.adjointDEIS_converges_order_k`: repaired unified global convergence
  theorem establishing error $\mathcal{O}(h_{\max}^k)$ for $k \in \{1, 2\}$.
* `Papers.arxiv_2405_15020.benchmark_adjointDEIS_convergence`: concrete non-vacuity benchmark
  verifying all hypotheses and both $\mathcal{O}(h_{\max}^k)$ convergence bounds simultaneously
  for $k = 1$ and $k = 2$.

## Source correspondence

* Section 2.2, Theorem 2.1 (`\label{thm:adjointDEIS_converges}`, lines 474–477):
  `adjointDEISRun`, `adjointDEIS2M_global_convergence`, `adjointDEIS_converges_order_k`,
  `benchmark_adjointDEIS_convergence`.
* Appendix C.1, Assumptions C.1–C.4 (`\label{assump:exist_derivs}`, lines 1185–1207): regularity,
  Lipschitz, $M h_{\max} \le C_{\mathrm{grid}}$, and $\rho_i \ge c > 0$ binders in
  `adjointDEIS2M_global_convergence` and `adjointDEIS_converges_order_k`.
* Appendix C.4 (Eqs. C.8–C.11, lines 1256–1315): second-order global convergence across
  $(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$
  (`adjointDEIS2M_global_convergence`).

## Formalization notes

* Section 2.2, Theorem 2.1 (`\label{thm:adjointDEIS_converges}`, line 476) prints
  $\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_M) - \boldsymbol{a}_{\boldsymbol{x}}(T) =
  \mathcal{O}(h_{\max}^2)$ for $k = 1, 2$ (and $\max_{1 \le j \le M}(\lambda_{t_i} -
  \lambda_{t_{i-1}})$ with unbound subscript $i$ and negative step $\lambda_{t_j} -
  \lambda_{t_{j-1}} < 0$), whereas Appendix C.3 (line 1252) derives $\mathcal{O}(h_{\max})$ for
  $k = 1$. Repaired here to $\mathcal{O}(h_{\max}^k)$ with $h_{\max} = \max_j |\lambda_{t_j} -
  \lambda_{t_{j-1}}|$ (`adjointDEIS_converges_order_k`) and refuted at $k = 1$ by
  `adjointDEIS1_not_order_two_counterexample` in
  `Papers.arxiv_2405_15020.ConvergenceFirstOrder`.
-/

public section

namespace Papers.arxiv_2405_15020

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

section SecondOrderConvergence

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

private theorem norm_bufferComb_sub_taylor_two_le {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : ℝ → W →L[ℝ] ℝ} {V_tilde1 V_tilde0 : W →L[ℝ] ℝ}
    {lam_r lam_t lam_s c hm H M₁ M₂ : ℝ}
    (hc_pos : 0 < c) (hhm_nn : 0 ≤ hm) (hM₂_nn : 0 ≤ M₂)
    (hprev_le : |lam_t - lam_r| ≤ hm) (hcurr_le : |lam_s - lam_t| ≤ hm) (hhm_H : hm ≤ H)
    (hρ : c ≤ (lam_t - lam_r) / (lam_s - lam_t))
    (hd : ∀ m < 2, ∀ l ∈ uIcc lam_t lam_r, DifferentiableAt ℝ (iteratedDeriv m V) l)
    (hc_V : ContinuousOn (iteratedDeriv 2 V) (uIcc lam_t lam_r))
    (hM₁ : ‖deriv V lam_t‖ ≤ M₁)
    (hM₂ : ∀ l ∈ uIcc lam_t lam_r, ‖iteratedDeriv 2 V l‖ ≤ M₂) :
    let h_curr := lam_s - lam_t
    let ρ := (lam_t - lam_r) / h_curr
    ‖(Real.exp h_curr - 1) • adjointDEIS2MBufferComb ρ V_tilde1 V_tilde0 -
        ((Real.exp h_curr - 1) • V lam_t +
          (Real.exp h_curr - h_curr - 1) • deriv V lam_t)‖ ≤
      ((1 + 1 / (2 * c)) * Real.exp H * hm) * (‖V_tilde1 - V lam_t‖ + ‖V_tilde0 - V lam_r‖) +
        (Real.exp H * (M₁ / 4 + M₂ / (4 * c))) * hm ^ 3 := by
  intro h_curr ρ
  have hρ_pos : 0 < ρ := hc_pos.trans_le hρ
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hh_ne : h_curr ≠ 0 := by
    intro h0; have h0' : lam_s - lam_t = 0 := h0; rw [h0', div_zero] at hρ; linarith
  have hρh : lam_t - lam_r = ρ * h_curr := (div_mul_cancel₀ _ hh_ne).symm
  let R_sec : W →L[ℝ] ℝ := V lam_r - (V lam_t + (lam_r - lam_t) • deriv V lam_t)
  have hR_sec : ‖R_sec‖ ≤ (M₂ / 2) * hm ^ 2 := by
    have htay := norm_sub_sum_range_iteratedDeriv_le 2 hd hc_V hM₂ right_mem_uIcc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one, Nat.factorial_one,
      iteratedDeriv_zero, iteratedDeriv_one, show (2 : ℕ).factorial = 2 from rfl,
      Nat.cast_ofNat] at htay
    have hpow : |lam_r - lam_t| ^ 2 ≤ hm ^ 2 := by
      rw [abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hprev_le 2
    exact (htay.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hpow (div_nonneg hM₂_nn zero_le_two))
  let w_exp := (Real.exp h_curr - 1) / 2 - (Real.exp h_curr - h_curr - 1) / h_curr
  have hdecomp : (Real.exp h_curr - 1) • adjointDEIS2MBufferComb ρ V_tilde1 V_tilde0 -
      ((Real.exp h_curr - 1) • V lam_t + (Real.exp h_curr - h_curr - 1) • deriv V lam_t) =
      ((Real.exp h_curr - 1) * (1 + 1 / (2 * ρ))) • (V_tilde1 - V lam_t) -
        ((Real.exp h_curr - 1) / (2 * ρ)) • (V_tilde0 - V lam_r) +
        (h_curr * w_exp) • deriv V lam_t -
        ((Real.exp h_curr - 1) / (2 * ρ)) • R_sec := by
    have hrl : lam_r - lam_t = -(ρ * h_curr) := by linarith [hρh]
    ext v; simp only [adjointDEIS2MBufferComb_def, R_sec, w_exp, hrl, add_apply, sub_apply,
      smul_apply, smul_eq_mul]
    field_simp; ring
  have hexp_le : |Real.exp h_curr - 1| ≤ Real.exp H * hm :=
    (abs_expm1_le_exp_mul_abs h_curr).trans
      (mul_le_mul (Real.exp_le_exp.mpr (hcurr_le.trans hhm_H)) hcurr_le (abs_nonneg _)
        (Real.exp_pos _).le)
  have hinv_le : 1 / (2 * ρ) ≤ 1 / (2 * c) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1_nn : 0 ≤ 1 + 1 / (2 * ρ) := by positivity
  have h2_nn : 0 ≤ 1 / (2 * ρ) := by positivity
  have h1_le : ‖((Real.exp h_curr - 1) * (1 + 1 / (2 * ρ))) • (V_tilde1 - V lam_t)‖ ≤
      ((1 + 1 / (2 * c)) * Real.exp H * hm) * ‖V_tilde1 - V lam_t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1_nn]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc |Real.exp h_curr - 1| * (1 + 1 / (2 * ρ))
      _ ≤ (Real.exp H * hm) * (1 + 1 / (2 * c)) :=
          mul_le_mul hexp_le (by linarith) h1_nn (by positivity)
      _ = (1 + 1 / (2 * c)) * Real.exp H * hm := by ring
  have h2_le : ‖((Real.exp h_curr - 1) / (2 * ρ)) • (V_tilde0 - V lam_r)‖ ≤
      ((1 + 1 / (2 * c)) * Real.exp H * hm) * ‖V_tilde0 - V lam_r‖ := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, ← one_div, abs_of_nonneg h2_nn]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hinv' : 1 / (2 * ρ) ≤ 1 + 1 / (2 * c) :=
      hinv_le.trans (le_add_of_nonneg_left zero_le_one)
    calc |Real.exp h_curr - 1| * (1 / (2 * ρ))
      _ ≤ (Real.exp H * hm) * (1 + 1 / (2 * c)) :=
          mul_le_mul hexp_le hinv' h2_nn (by positivity)
      _ = (1 + 1 / (2 * c)) * Real.exp H * hm := by ring
  have h3_le : ‖(h_curr * w_exp) • deriv V lam_t‖ ≤ (Real.exp H * (M₁ / 4)) * hm ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hw_le : |w_exp| ≤ (Real.exp H / 4) * hm ^ 2 :=
      (expm1_div_two_sub_phi2_mul_bound hh_ne (hcurr_le.trans hhm_H)).trans
        (mul_le_mul_of_nonneg_left
          (by rw [← sq_abs h_curr]; exact pow_le_pow_left₀ (abs_nonneg _) hcurr_le 2)
          (by positivity))
    exact (mul_le_mul (mul_le_mul hcurr_le hw_le (abs_nonneg _) hhm_nn) hM₁ (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h4_le : ‖((Real.exp h_curr - 1) / (2 * ρ)) • R_sec‖ ≤
      (Real.exp H * (M₂ / (4 * c))) * hm ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, ← one_div, abs_of_nonneg h2_nn]
    calc |Real.exp h_curr - 1| * (1 / (2 * ρ)) * ‖R_sec‖
      _ ≤ ((Real.exp H * hm) * (1 / (2 * c))) * ((M₂ / 2) * hm ^ 2) :=
          mul_le_mul (mul_le_mul hexp_le hinv_le h2_nn (by positivity)) hR_sec
            (norm_nonneg _) (by positivity)
      _ = (Real.exp H * (M₂ / (4 * c))) * hm ^ 3 := by ring
  rw [hdecomp]
  calc ‖((Real.exp h_curr - 1) * (1 + 1 / (2 * ρ))) • (V_tilde1 - V lam_t) -
          ((Real.exp h_curr - 1) / (2 * ρ)) • (V_tilde0 - V lam_r) +
          (h_curr * w_exp) • deriv V lam_t - ((Real.exp h_curr - 1) / (2 * ρ)) • R_sec‖
      ≤ ‖((Real.exp h_curr - 1) * (1 + 1 / (2 * ρ))) • (V_tilde1 - V lam_t)‖ +
          ‖((Real.exp h_curr - 1) / (2 * ρ)) • (V_tilde0 - V lam_r)‖ +
          ‖(h_curr * w_exp) • deriv V lam_t‖ + ‖((Real.exp h_curr - 1) / (2 * ρ)) • R_sec‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ ((1 + 1 / (2 * c)) * Real.exp H * hm) * ‖V_tilde1 - V lam_t‖ +
          ((1 + 1 / (2 * c)) * Real.exp H * hm) * ‖V_tilde0 - V lam_r‖ +
          (Real.exp H * (M₁ / 4)) * hm ^ 3 + (Real.exp H * (M₂ / (4 * c))) * hm ^ 3 :=
        add_le_add (add_le_add (add_le_add h1_le h2_le) h3_le) h4_le
    _ = ((1 + 1 / (2 * c)) * Real.exp H * hm) * (‖V_tilde1 - V lam_t‖ + ‖V_tilde0 - V lam_r‖) +
          (Real.exp H * (M₁ / 4 + M₂ / (4 * c))) * hm ^ 3 := by ring

private theorem covector_deis2m_global_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : ℕ} (hM : 1 ≤ M) {α σ t_lam : ℝ → ℝ} {a_x : ℝ → X →L[ℝ] ℝ}
    {a_w : ℝ → W →L[ℝ] ℝ} {Jw : ℝ → W →L[ℝ] X} {V_w : ℝ → W →L[ℝ] ℝ}
    {t : Fin (M + 1) → ℝ} {run_x : Fin (M + 1) → X →L[ℝ] ℝ} {run_w : Fin (M + 1) → W →L[ℝ] ℝ}
    {t₀ T B_rat L_ε M₁ M₂ c C_δ2 C_grid : ℝ}
    (ht₀T : t₀ ≤ T) (ht0 : t 0 = t₀) (htM : t (Fin.last M) = T) (hmono : StrictMono t)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hax_cont : ContinuousOn a_x (Icc t₀ T)) (hJw_cont : ContinuousOn Jw (Icc t₀ T))
    (ha_w0 : a_w t₀ = 0)
    (ha_w : ∀ u ∈ Icc t₀ T, HasDerivAt a_w
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jw u))) u)
    (hVw_eq : ∀ l, V_w l = scaledVJPZ (α (t_lam l)) (a_x (t_lam l)) (Jw (t_lam l)))
    (hVw_diff : ∀ m < 2, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m V_w) l)
    (hVw2_cont : ContinuousOn (iteratedDeriv 2 V_w) (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hM₁ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T), ‖deriv V_w l‖ ≤ M₁)
    (hM₂ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T), ‖iteratedDeriv 2 V_w l‖ ≤ M₂)
    (hc_pos : 0 < c) (hBrat_pos : 0 < B_rat) (hLε_nn : 0 ≤ L_ε)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hCδ2_nn : 0 ≤ C_δ2)
    (hrat_le : ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat)
    (hJw_le : ∀ u ∈ Icc t₀ T, ‖Jw u‖ ≤ L_ε)
    (hrun_x0 : run_x 0 = a_x t₀)
    (hrun1 : run_w ⟨1, Nat.lt_succ_of_le hM⟩ =
      ((σ (t ⟨1, Nat.lt_succ_of_le hM⟩) / α (t ⟨1, Nat.lt_succ_of_le hM⟩)) *
        (Real.exp (hStep α σ t ⟨0, hM⟩) - 1)) •
          scaledVJPZ (α (t 0)) (run_x 0) (Jw (t 0)))
    (hrun_step : ∀ i (hi : i + 2 ≤ M),
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      run_w idx2 = run_w idx1 +
        ((σ (t idx2) / α (t idx2)) *
          (Real.exp (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) - 1)) •
            adjointDEIS2MBufferComb (stepRatio hi α σ t)
              (scaledVJPZ (α (t idx1)) (run_x idx1) (Jw (t idx1)))
              (scaledVJPZ (α (t idx0)) (run_x idx0) (Jw (t idx0))))
    (hρ_le : ∀ i (hi : i + 2 ≤ M), c ≤ stepRatio hi α σ t)
    (hδ_le : ∀ k : Fin (M + 1),
      ‖α (t k) • (run_x k - a_x (t k))‖ ≤ C_δ2 * (hMax hM α σ t) ^ 2)
    (hgrid : (M : ℝ) * hMax hM α σ t ≤ C_grid) :
    let H := |halfLogSNR α σ T - halfLogSNR α σ t₀|
    let C_step2 := B_rat * Real.exp H *
      ((1 + 1 / (2 * c)) * 2 * L_ε * C_δ2 + M₁ / 4 + M₂ / (4 * c) + M₂ / 6)
    ‖run_w (Fin.last M) - a_w T‖ ≤
      (B_rat * Real.exp H * (M₁ / 2) + C_step2 * C_grid) * (hMax hM α σ t) ^ 2 := by
  intro H C_step2
  set hm := hMax hM α σ t
  have hhm_nn : 0 ≤ hm := hMax_nonneg hM α σ t
  have hhm_H : hm ≤ H := hMax_le_total_variation hM ht0 htM hmono hlam_anti
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc t₀ T := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
  have hVw'_cont : ContinuousOn (deriv V_w) (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)) :=
    fun l hl ↦ by
      have hd1 := hVw_diff 1 one_lt_two l hl; rw [iteratedDeriv_one] at hd1
      exact hd1.continuousAt.continuousWithinAt
  let d₁ := (B_rat * Real.exp H * (M₁ / 2)) * hm ^ 2
  have hV_err : ∀ k : Fin (M + 1),
      ‖scaledVJPZ (α (t k)) (run_x k) (Jw (t k)) - V_w (halfLogSNR α σ (t k))‖ ≤
        L_ε * C_δ2 * hm ^ 2 := fun k ↦ by
    have htk := ht_mem k
    have heq : scaledVJPZ (α (t k)) (run_x k) (Jw (t k)) - V_w (halfLogSNR α σ (t k)) =
        (α (t k) • (run_x k - a_x (t k))).comp (Jw (t k)) := by
      rw [hVw_eq, ht_inv _ htk]; ext v; simp [scaledVJPZ_def]; ring
    rw [heq]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hδ_le k) (hJw_le _ htk) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hind : ∀ n (hn : n + 1 ≤ M),
      ‖run_w ⟨n + 1, Nat.lt_succ_of_le hn⟩ - a_w (t ⟨n + 1, Nat.lt_succ_of_le hn⟩)‖ ≤
        d₁ + (n : ℝ) * (C_step2 * hm ^ 3) := by
    intro n hn
    induction n with
    | zero =>
      let j0 : Fin M := ⟨0, hM⟩
      have hti := ht_mem 0; have hts := ht_mem j0.succ
      have hsub_t : uIcc (t 0) (t j0.succ) ⊆ Icc t₀ T := by
        rw [uIcc_of_le (hmono (show (0 : Fin (M + 1)) < j0.succ by simp [Fin.lt_def, j0])).le]
        exact Icc_subset_Icc hti.1 hts.2
      have hsub_lam : uIcc (halfLogSNR α σ (t 0)) (halfLogSNR α σ (t j0.succ)) ⊆
          uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) :=
        uIcc_subset_uIcc (halfLogSNR_mem_uIcc ht₀T hlam_anti hti)
          (halfLogSNR_mem_uIcc ht₀T hlam_anti hts)
      have hmap_sub : halfLogSNR α σ '' uIcc (t 0) (t j0.succ) ⊆
          uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) := by
        rintro _ ⟨u, hu, rfl⟩; exact halfLogSNR_mem_uIcc ht₀T hlam_anti (hsub_t hu)
      obtain ⟨R_w0, hRw0_eq, hRw0_norm⟩ :=
        adjoint_z_exact_logSNR_taylor (V_z := V_w) (M_k := M₁) 1
        (fun u hu ↦ hα u (hsub_t hu)) (fun u hu ↦ hσ u (hsub_t hu))
        (fun u hu ↦ hα_pos u (hsub_t hu)) (fun u hu ↦ hσ_pos u (hsub_t hu))
        (hlam'_cont.mono hsub_t) (fun u hu ↦ ht_inv u (hsub_t hu))
        (ht_cont.mono hmap_sub) (hax_cont.mono hsub_t) (hJw_cont.mono hsub_t)
        (fun u hu ↦ ha_w u (hsub_t hu)) (fun l _ ↦ hVw_eq l)
        (fun m' hm' l hl ↦ by
          obtain rfl := Nat.lt_one_iff.mp hm'; exact hVw_diff 0 zero_lt_two l (hsub_lam hl))
        (by simpa [iteratedDeriv_one] using hVw'_cont.mono hsub_lam)
        (fun l hl ↦ by simpa [iteratedDeriv_one] using hM₁ l (hsub_lam hl))
      have hidx1 : (⟨0 + 1, Nat.lt_succ_of_le hn⟩ : Fin (M + 1)) = j0.succ := rfl
      have hj0_eq : hStep α σ t j0 =
          halfLogSNR α σ (t j0.succ) - halfLogSNR α σ (t 0) := hStep_def α σ t j0
      have hex0 : a_w (t j0.succ) =
          ((σ (t j0.succ) / α (t j0.succ)) * (Real.exp (hStep α σ t j0) - 1)) •
            scaledVJPZ (α (t 0)) (run_x 0) (Jw (t 0)) + R_w0 := by
        rw [hRw0_eq, show a_w (t 0) = 0 from ht0 ▸ ha_w0, zero_add, ← hj0_eq]
        congr 1
        simp only [Finset.sum_range_one, zero_add, pow_one, iteratedDeriv_zero, hVw_eq,
          mul_assoc, mul_phiSeries_one_real]
        rw [ht_inv _ hti, hrun_x0, ht0]
      have hsub0 : run_w j0.succ - a_w (t j0.succ) = -R_w0 := by
        rw [show j0.succ = ⟨1, Nat.lt_succ_of_le hM⟩ from rfl] at hex0 ⊢; rw [hrun1, hex0]; abel
      rw [hidx1, hsub0, norm_neg, Nat.cast_zero, zero_mul, add_zero]
      have h1 : ‖R_w0‖ ≤
          ((σ (t j0.succ) / α (t j0.succ)) * Real.exp |hStep α σ t j0| * M₁ / 2) *
            |hStep α σ t j0| ^ 2 := by
        rw [← hj0_eq] at hRw0_norm
        simpa [show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] using hRw0_norm
      have hh0_le : |hStep α σ t j0| ≤ hm := abs_hStep_le_hMax hM α σ t j0
      refine h1.trans ?_
      have hp : (σ (t j0.succ) / α (t j0.succ)) * Real.exp |hStep α σ t j0| * M₁ / 2 ≤
          B_rat * Real.exp H * (M₁ / 2) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hrat_le _ hts) (Real.exp_le_exp.mpr (hh0_le.trans hhm_H))
            (Real.exp_pos _).le hBrat_pos.le) (by positivity)
      exact mul_le_mul hp (pow_le_pow_left₀ (abs_nonneg _) hh0_le 2) (sq_nonneg _) (by positivity)
    | succ i ih =>
      have hi2 : i + 2 ≤ M := hn
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      let j0 : Fin M := ⟨i, by omega⟩
      let j1 : Fin M := ⟨i + 1, by omega⟩
      have hti0 := ht_mem idx0; have hti1 := ht_mem idx1; have hti2 := ht_mem idx2
      have hsub_t : uIcc (t idx1) (t idx2) ⊆ Icc t₀ T := by
        rw [uIcc_of_le (hmono (show idx1 < idx2 by simp [idx1, idx2])).le]
        exact Icc_subset_Icc hti1.1 hti2.2
      have hsub_lam12 : uIcc (halfLogSNR α σ (t idx1)) (halfLogSNR α σ (t idx2)) ⊆
          uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) :=
        uIcc_subset_uIcc (halfLogSNR_mem_uIcc ht₀T hlam_anti hti1)
          (halfLogSNR_mem_uIcc ht₀T hlam_anti hti2)
      have hsub_lam10 : uIcc (halfLogSNR α σ (t idx1)) (halfLogSNR α σ (t idx0)) ⊆
          uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) :=
        uIcc_subset_uIcc (halfLogSNR_mem_uIcc ht₀T hlam_anti hti1)
          (halfLogSNR_mem_uIcc ht₀T hlam_anti hti0)
      have hmap_sub : halfLogSNR α σ '' uIcc (t idx1) (t idx2) ⊆
          uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) := by
        rintro _ ⟨u, hu, rfl⟩; exact halfLogSNR_mem_uIcc ht₀T hlam_anti (hsub_t hu)
      obtain ⟨R_w2, hRw2_eq, hRw2_norm⟩ :=
        adjoint_z_exact_logSNR_taylor (V_z := V_w) (M_k := M₂) 2
        (fun u hu ↦ hα u (hsub_t hu)) (fun u hu ↦ hσ u (hsub_t hu))
        (fun u hu ↦ hα_pos u (hsub_t hu)) (fun u hu ↦ hσ_pos u (hsub_t hu))
        (hlam'_cont.mono hsub_t) (fun u hu ↦ ht_inv u (hsub_t hu))
        (ht_cont.mono hmap_sub) (hax_cont.mono hsub_t) (hJw_cont.mono hsub_t)
        (fun u hu ↦ ha_w u (hsub_t hu)) (fun l _ ↦ hVw_eq l)
        (fun m' hm' l hl ↦ hVw_diff m' hm' l (hsub_lam12 hl))
        (hVw2_cont.mono hsub_lam12) (fun l hl ↦ hM₂ l (hsub_lam12 hl))
      set h_curr := halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)
      have hh_prev_le : |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t idx0)| ≤ hm := by
        have h1 := abs_hStep_le_hMax hM α σ t j0
        rw [hStep_def, show j0.castSucc = idx0 from rfl, show j0.succ = idx1 from rfl] at h1
        exact h1
      have hh_curr_le : |h_curr| ≤ hm := by
        have h1 := abs_hStep_le_hMax hM α σ t j1
        rw [hStep_def, show j1.castSucc = idx1 from rfl, show j1.succ = idx2 from rfl] at h1
        exact h1
      have hstep_ratio_eq : stepRatio hi2 α σ t =
          (halfLogSNR α σ (t idx1) - halfLogSNR α σ (t idx0)) / h_curr := by
        rw [stepRatio_def, hStep_def, hStep_def]; rfl
      have hbuf := norm_bufferComb_sub_taylor_two_le (V := V_w)
        (V_tilde1 := scaledVJPZ (α (t idx1)) (run_x idx1) (Jw (t idx1)))
        (V_tilde0 := scaledVJPZ (α (t idx0)) (run_x idx0) (Jw (t idx0)))
        hc_pos hhm_nn hM₂_nn hh_prev_le hh_curr_le hhm_H
        (by rw [← hstep_ratio_eq]; exact hρ_le i hi2)
        (fun m' hm' l hl ↦ hVw_diff m' hm' l (hsub_lam10 hl))
        (hVw2_cont.mono hsub_lam10)
        (hM₁ _ (halfLogSNR_mem_uIcc ht₀T hlam_anti hti1))
        (fun l hl ↦ hM₂ l (hsub_lam10 hl))
      have hex2 : a_w (t idx2) = a_w (t idx1) +
          (σ (t idx2) / α (t idx2)) •
            ((Real.exp h_curr - 1) • V_w (halfLogSNR α σ (t idx1)) +
              (Real.exp h_curr - h_curr - 1) • deriv V_w (halfLogSNR α σ (t idx1))) + R_w2 := by
        rw [hRw2_eq]; congr 1; congr 1
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
          show 1 + 1 = 2 from rfl, iteratedDeriv_zero, iteratedDeriv_one, mul_assoc,
          mul_phiSeries_one_real, sq_mul_phiSeries_two_real, smul_add, smul_smul, h_curr]
      have hsub2 : run_w idx2 - a_w (t idx2) = (run_w idx1 - a_w (t idx1)) +
          (σ (t idx2) / α (t idx2)) •
            ((Real.exp h_curr - 1) • adjointDEIS2MBufferComb (stepRatio hi2 α σ t)
                (scaledVJPZ (α (t idx1)) (run_x idx1) (Jw (t idx1)))
                (scaledVJPZ (α (t idx0)) (run_x idx0) (Jw (t idx0))) -
              ((Real.exp h_curr - 1) • V_w (halfLogSNR α σ (t idx1)) +
                (Real.exp h_curr - h_curr - 1) • deriv V_w (halfLogSNR α σ (t idx1)))) -
          R_w2 := by
        have hs' := hrun_step i hi2
        have e0 : (⟨i, by omega⟩ : Fin (M + 1)) = idx0 := rfl
        have e1 : (⟨i + 1, by omega⟩ : Fin (M + 1)) = idx1 := rfl
        have e2 : (⟨i + 2, by omega⟩ : Fin (M + 1)) = idx2 := rfl
        dsimp only [] at hs'; rw [e0, e1, e2] at hs'; rw [hs', hex2]; ext v
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, h_curr]; ring
      have hrat_le' : σ (t idx2) / α (t idx2) ≤ B_rat := hrat_le _ hti2
      have hrat_nn : 0 ≤ σ (t idx2) / α (t idx2) :=
        div_nonneg (hσ_pos _ hti2).le (hα_pos _ hti2).le
      have hRw2_le : ‖R_w2‖ ≤ (B_rat * Real.exp H * (M₂ / 6)) * hm ^ 3 := by
        have h1 : ‖R_w2‖ ≤
            ((σ (t idx2) / α (t idx2)) * Real.exp |h_curr| * M₂ / 6) * |h_curr| ^ 3 := by
          simpa [show ((2 + 1 : ℕ).factorial : ℝ) = 6 by norm_num, h_curr] using hRw2_norm
        refine h1.trans ?_
        have hp : (σ (t idx2) / α (t idx2)) * Real.exp |h_curr| * M₂ / 6 ≤
            B_rat * Real.exp H * (M₂ / 6) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hrat_le' (Real.exp_le_exp.mpr (hh_curr_le.trans hhm_H))
              (Real.exp_pos _).le hBrat_pos.le) (by positivity)
        exact mul_le_mul hp (pow_le_pow_left₀ (abs_nonneg _) hh_curr_le 3) (by positivity)
          (by positivity)
      have hbuf_comb : ‖(σ (t idx2) / α (t idx2)) •
            ((Real.exp h_curr - 1) • adjointDEIS2MBufferComb (stepRatio hi2 α σ t)
                (scaledVJPZ (α (t idx1)) (run_x idx1) (Jw (t idx1)))
                (scaledVJPZ (α (t idx0)) (run_x idx0) (Jw (t idx0))) -
              ((Real.exp h_curr - 1) • V_w (halfLogSNR α σ (t idx1)) +
                (Real.exp h_curr - h_curr - 1) • deriv V_w (halfLogSNR α σ (t idx1))))‖ ≤
          (B_rat * Real.exp H *
            ((1 + 1 / (2 * c)) * 2 * L_ε * C_δ2 + M₁ / 4 + M₂ / (4 * c))) * hm ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg hrat_nn]
        have hVsum : ‖scaledVJPZ (α (t idx1)) (run_x idx1) (Jw (t idx1)) -
              V_w (halfLogSNR α σ (t idx1))‖ +
            ‖scaledVJPZ (α (t idx0)) (run_x idx0) (Jw (t idx0)) -
              V_w (halfLogSNR α σ (t idx0))‖ ≤ 2 * L_ε * C_δ2 * hm ^ 2 := by
          linarith [hV_err idx1, hV_err idx0]
        have hbuf' : ‖(Real.exp h_curr - 1) • adjointDEIS2MBufferComb (stepRatio hi2 α σ t)
                (scaledVJPZ (α (t idx1)) (run_x idx1) (Jw (t idx1)))
                (scaledVJPZ (α (t idx0)) (run_x idx0) (Jw (t idx0))) -
              ((Real.exp h_curr - 1) • V_w (halfLogSNR α σ (t idx1)) +
                (Real.exp h_curr - h_curr - 1) • deriv V_w (halfLogSNR α σ (t idx1)))‖ ≤
            (Real.exp H * ((1 + 1 / (2 * c)) * 2 * L_ε * C_δ2 + M₁ / 4 + M₂ / (4 * c))) *
              hm ^ 3 := by
          rw [hstep_ratio_eq]
          refine hbuf.trans ?_
          have hmul := mul_le_mul_of_nonneg_left hVsum
            (show 0 ≤ (1 + 1 / (2 * c)) * Real.exp H * hm by positivity)
          linarith [hmul]
        exact (mul_le_mul hrat_le' hbuf' (norm_nonneg _) hBrat_pos.le).trans_eq (by ring)
      have hidx2_eq : (⟨i + 1 + 1, Nat.lt_succ_of_le hn⟩ : Fin (M + 1)) = idx2 := rfl
      have hidx1_eq : (⟨i + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ : Fin (M + 1)) =
          idx1 := rfl
      rw [hidx2_eq, hsub2]
      calc ‖(run_w idx1 - a_w (t idx1)) + _ - R_w2‖
          ≤ ‖run_w idx1 - a_w (t idx1)‖ + ‖(σ (t idx2) / α (t idx2)) • _‖ + ‖R_w2‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (d₁ + (i : ℝ) * (C_step2 * hm ^ 3)) +
              (B_rat * Real.exp H *
                ((1 + 1 / (2 * c)) * 2 * L_ε * C_δ2 + M₁ / 4 + M₂ / (4 * c))) * hm ^ 3 +
              (B_rat * Real.exp H * (M₂ / 6)) * hm ^ 3 := by
            refine add_le_add (add_le_add ?_ hbuf_comb) hRw2_le
            rw [← hidx1_eq]; exact ih (Nat.le_of_succ_le hn)
        _ = d₁ + ((i + 1 : ℕ) : ℝ) * (C_step2 * hm ^ 3) := by push_cast; dsimp [C_step2]; ring
  have hM_le := hind (M - 1) (by omega)
  have hlast : (⟨M - 1 + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (M + 1)) = Fin.last M := by
    ext; simp; omega
  rw [hlast, htM] at hM_le
  refine hM_le.trans ?_
  have hMm1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1)
  calc d₁ + ((M - 1 : ℕ) : ℝ) * (C_step2 * hm ^ 3)
      ≤ d₁ + (M : ℝ) * (C_step2 * hm ^ 3) := by
          have hC_nn : 0 ≤ C_step2 := by positivity
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hMm1 (by positivity))
    _ = d₁ + C_step2 * ((M : ℝ) * hm) * hm ^ 2 := by ring
    _ ≤ d₁ + C_step2 * C_grid * hm ^ 2 := by
        have hC_nn : 0 ≤ C_step2 := by positivity
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgrid hC_nn) (sq_nonneg hm))
    _ = (B_rat * Real.exp H * (M₁ / 2) + C_step2 * C_grid) * hm ^ 2 := by dsimp [d₁]; ring

private theorem state_deis2m_step_le {M : ℕ} (hM : 1 ≤ M)
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {t₀ T B_α B_rat L_ε M₁ M₂ c hm H a_c b_c : ℝ}
    {t : Fin (M + 1) → ℝ}
    {run : Fin (M + 1) → (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)}
    (ht₀T : t₀ ≤ T) (ht0 : t 0 = t₀) (htM : t (Fin.last M) = T) (hmono : StrictMono t)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hJx_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)) (Icc t₀ T))
    (ha_x : ∀ u ∈ Icc t₀ T, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun x' ↦ ε θ x' z u) (x u))) u)
    (hVx_diff : ∀ m < 2, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPX α t_lam ε θ x z a_x)) l)
    (hVx2_cont : ContinuousOn (iteratedDeriv 2 (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hM₁ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      ‖deriv (logSNRScaledVJPX α t_lam ε θ x z a_x) l‖ ≤ M₁)
    (hM₂ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      ‖iteratedDeriv 2 (logSNRScaledVJPX α t_lam ε θ x z a_x) l‖ ≤ M₂)
    (hc_pos : 0 < c) (hBα_pos : 0 < B_α) (hBrat_pos : 0 < B_rat)
    (hM₂_nn : 0 ≤ M₂) (hhm_nn : 0 ≤ hm)
    (hhm_eq : hm = hMax hM α σ t) (hH_eq : H = |halfLogSNR α σ T - halfLogSNR α σ t₀|)
    (ha_c_eq : a_c = B_rat * Real.exp H * (1 + 1 / (2 * c)) * B_α * L_ε)
    (hb_c_eq : b_c = B_rat * Real.exp H * (M₁ / 4 + M₂ / (4 * c) + M₂ / 6))
    (hα_le : ∀ u ∈ Icc t₀ T, α u ≤ B_α) (hrat_le : ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat)
    (hL_ε : ∀ u ∈ Icc t₀ T, ‖fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)‖ ≤ L_ε)
    {i : ℕ} (hi : i + 2 ≤ M)
    (hρi : c ≤ stepRatio hi α σ t)
    (hrun2 :
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      (run idx2).1 = (α (t idx1) / α (t idx2)) • (run idx1).1 +
        ((σ (t idx2) / α (t idx2) ^ 2) *
          (Real.exp (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) - 1)) •
          adjointDEIS2MBufferComb (stepRatio hi α σ t)
            (modelScaledVJPX α ε θ (x (t idx1)) z (run idx1).1 (t idx1))
            (modelScaledVJPX α ε θ (x (t idx0)) z (run idx0).1 (t idx0))) :
    let idx0 : Fin (M + 1) := ⟨i, by omega⟩
    let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
    let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
    ‖α (t idx2) • ((run idx2).1 - a_x (t idx2))‖ ≤
      ‖α (t idx1) • ((run idx1).1 - a_x (t idx1))‖ +
        (a_c * hm) * (‖α (t idx1) • ((run idx1).1 - a_x (t idx1))‖ +
          ‖α (t idx0) • ((run idx0).1 - a_x (t idx0))‖) +
        b_c * hm ^ 3 := by
  intro idx0 idx1 idx2
  let j0 : Fin M := ⟨i, by omega⟩; let j1 : Fin M := ⟨i + 1, by omega⟩
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc t₀ T := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
  have hti0 := ht_mem idx0; have hti1 := ht_mem idx1; have hti2 := ht_mem idx2
  have hα2 := hα_pos (t idx2) hti2
  let I_lam := uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)
  let V_x := logSNRScaledVJPX α t_lam ε θ x z a_x
  have hhm_H : hm ≤ H := by
    rw [hhm_eq, hH_eq]; exact hMax_le_total_variation hM ht0 htM hmono hlam_anti
  have hsub_t : uIcc (t idx1) (t idx2) ⊆ Icc t₀ T := by
    rw [uIcc_of_le (hmono (show idx1 < idx2 by simp [idx1, idx2])).le]
    exact Icc_subset_Icc hti1.1 hti2.2
  have hsub_lam10 : uIcc (halfLogSNR α σ (t idx1)) (halfLogSNR α σ (t idx0)) ⊆ I_lam :=
    uIcc_subset_uIcc (halfLogSNR_mem_uIcc ht₀T hlam_anti hti1)
      (halfLogSNR_mem_uIcc ht₀T hlam_anti hti0)
  obtain ⟨R_x2, hRx2_eq, hRx2_norm⟩ := adjoint_x_taylor_on_sub 2 ht₀T hsub_t hα hσ hα_pos hσ_pos
    hlam_anti hlam'_cont ht_inv ht_cont hJx_cont ha_x
    (fun m' hm' l hl ↦ hVx_diff m' hm' l hl) hVx2_cont hM₂
  set h_curr := halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)
  have hh_prev_le : |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t idx0)| ≤ hm := by
    have h1 := abs_hStep_le_hMax hM α σ t j0
    rw [hStep_def, show j0.castSucc = idx0 from rfl, show j0.succ = idx1 from rfl] at h1
    exact hhm_eq ▸ h1
  have hh_curr_le : |h_curr| ≤ hm := by
    have h1 := abs_hStep_le_hMax hM α σ t j1
    rw [hStep_def, show j1.castSucc = idx1 from rfl, show j1.succ = idx2 from rfl] at h1
    exact hhm_eq ▸ h1
  have hstep_ratio_eq : stepRatio hi α σ t =
      (halfLogSNR α σ (t idx1) - halfLogSNR α σ (t idx0)) / h_curr := by
    rw [stepRatio_def, hStep_def, hStep_def]
    rfl
  let Vt1 := modelScaledVJPX α ε θ (x (t idx1)) z (run idx1).1 (t idx1)
  let Vt0 := modelScaledVJPX α ε θ (x (t idx0)) z (run idx0).1 (t idx0)
  have hbuf := norm_bufferComb_sub_taylor_two_le (V := V_x) (V_tilde1 := Vt1) (V_tilde0 := Vt0)
    hc_pos hhm_nn hM₂_nn hh_prev_le hh_curr_le hhm_H
    (by rw [← hstep_ratio_eq]; exact hρi)
    (fun m' hm' l hl ↦ hVx_diff m' hm' l (hsub_lam10 hl))
    (hVx2_cont.mono hsub_lam10)
    (hM₁ _ (halfLogSNR_mem_uIcc ht₀T hlam_anti hti1))
    (fun l hl ↦ hM₂ l (hsub_lam10 hl))
  have hex2 : a_x (t idx2) = (α (t idx1) / α (t idx2)) • a_x (t idx1) +
      (σ (t idx2) / α (t idx2) ^ 2) •
        ((Real.exp h_curr - 1) • V_x (halfLogSNR α σ (t idx1)) +
          (Real.exp h_curr - h_curr - 1) • deriv V_x (halfLogSNR α σ (t idx1))) + R_x2 := by
    rw [hRx2_eq]; congr 1; congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
      show 1 + 1 = 2 from rfl, iteratedDeriv_zero, iteratedDeriv_one, mul_assoc,
      mul_phiSeries_one_real, sq_mul_phiSeries_two_real, smul_add, smul_smul, h_curr]
    congr 1 <;> (congr 1; field_simp)
  have hdiff_eq : α (t idx2) • ((run idx2).1 - a_x (t idx2)) =
      α (t idx1) • ((run idx1).1 - a_x (t idx1)) +
        (σ (t idx2) / α (t idx2)) •
          ((Real.exp h_curr - 1) • adjointDEIS2MBufferComb (stepRatio hi α σ t) Vt1 Vt0 -
            ((Real.exp h_curr - 1) • V_x (halfLogSNR α σ (t idx1)) +
              (Real.exp h_curr - h_curr - 1) • deriv V_x (halfLogSNR α σ (t idx1)))) -
        α (t idx2) • R_x2 := by
    have hr2 := hrun2
    dsimp only [] at hr2
    have e0 : (⟨i, by omega⟩ : Fin (M + 1)) = idx0 := rfl
    have e1 : (⟨i + 1, by omega⟩ : Fin (M + 1)) = idx1 := rfl
    have e2 : (⟨i + 2, by omega⟩ : Fin (M + 1)) = idx2 := rfl
    rw [e0, e1, e2] at hr2
    rw [hr2, hex2]; ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Vt1, Vt0, h_curr]
    have hne : α (t idx2) ≠ 0 := hα2.ne'; field_simp; ring
  have hVerr : ∀ (k : Fin (M + 1)) (hk : t k ∈ Icc t₀ T),
      ‖modelScaledVJPX α ε θ (x (t k)) z (run k).1 (t k) - V_x (halfLogSNR α σ (t k))‖ ≤
        (B_α * L_ε) * ‖α (t k) • ((run k).1 - a_x (t k))‖ := fun k hk ↦ by
    have heq : modelScaledVJPX α ε θ (x (t k)) z (run k).1 (t k) - V_x (halfLogSNR α σ (t k)) =
        α (t k) • ((α (t k) • ((run k).1 - a_x (t k))).comp
          (fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x (t k)))) := by
      dsimp only [V_x]
      rw [logSNRScaledVJPX_def, modelScaledVJPX_def, modelScaledVJPX_def, ht_inv _ hk]
      ext v; simp [scaledVJPX_def, sq]; ring
    rw [heq, norm_smul, Real.norm_of_nonneg (hα_pos _ hk).le]
    exact (mul_le_mul (hα_le _ hk)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hL_ε _ hk) (norm_nonneg _)))
      (norm_nonneg _) hBα_pos.le).trans_eq (by ring)
  have hVsum : ‖Vt1 - V_x (halfLogSNR α σ (t idx1))‖ +
        ‖Vt0 - V_x (halfLogSNR α σ (t idx0))‖ ≤
      (B_α * L_ε) * (‖α (t idx1) • ((run idx1).1 - a_x (t idx1))‖ +
        ‖α (t idx0) • ((run idx0).1 - a_x (t idx0))‖) := by
    linarith [hVerr idx1 hti1, hVerr idx0 hti0]
  have hrat_le' : σ (t idx2) / α (t idx2) ≤ B_rat := hrat_le _ hti2
  have hRx2_scaled : ‖α (t idx2) • R_x2‖ ≤ (B_rat * Real.exp H * (M₂ / 6)) * hm ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg hα2.le]
    have h1 : ‖R_x2‖ ≤ ((σ (t idx2) / α (t idx2) ^ 2) * Real.exp |h_curr| * M₂ / 6) *
        |h_curr| ^ 3 := by
      simpa [show ((2 + 1 : ℕ).factorial : ℝ) = 6 by norm_num, h_curr] using hRx2_norm
    have h2 := mul_le_mul_of_nonneg_left h1 hα2.le
    have hne : α (t idx2) ≠ 0 := hα2.ne'
    rw [show α (t idx2) * (((σ (t idx2) / α (t idx2) ^ 2) * Real.exp |h_curr| * M₂ / 6) *
        |h_curr| ^ 3) =
        (σ (t idx2) / α (t idx2)) * Real.exp |h_curr| * (M₂ / 6) * |h_curr| ^ 3 by field_simp]
      at h2
    exact h2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hrat_le' (Real.exp_le_exp.mpr (hh_curr_le.trans hhm_H))
          (Real.exp_pos _).le hBrat_pos.le) (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) hh_curr_le 3) (by positivity) (by positivity))
  rw [hdiff_eq]
  have hsm_buf : ‖(σ (t idx2) / α (t idx2)) •
        ((Real.exp h_curr - 1) • adjointDEIS2MBufferComb (stepRatio hi α σ t) Vt1 Vt0 -
          ((Real.exp h_curr - 1) • V_x (halfLogSNR α σ (t idx1)) +
            (Real.exp h_curr - h_curr - 1) • deriv V_x (halfLogSNR α σ (t idx1))))‖ ≤
      (a_c * hm) * (‖α (t idx1) • ((run idx1).1 - a_x (t idx1))‖ +
        ‖α (t idx0) • ((run idx0).1 - a_x (t idx0))‖) +
      (B_rat * Real.exp H * (M₁ / 4 + M₂ / (4 * c))) * hm ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos (hσ_pos _ hti2) hα2).le, hstep_ratio_eq]
    have hmul := mul_le_mul_of_nonneg_left hVsum
      (show 0 ≤ (1 + 1 / (2 * c)) * Real.exp H * hm by positivity)
    have hcomb := hbuf.trans (add_le_add hmul le_rfl)
    refine (mul_le_mul hrat_le' hcomb (norm_nonneg _) hBrat_pos.le).trans_eq ?_
    rw [ha_c_eq]; ring
  calc ‖α (t idx1) • ((run idx1).1 - a_x (t idx1)) +
          (σ (t idx2) / α (t idx2)) • _ - α (t idx2) • R_x2‖
      ≤ ‖α (t idx1) • ((run idx1).1 - a_x (t idx1))‖ +
          ‖(σ (t idx2) / α (t idx2)) • _‖ + ‖α (t idx2) • R_x2‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖α (t idx1) • ((run idx1).1 - a_x (t idx1))‖ +
          ((a_c * hm) * (‖α (t idx1) • ((run idx1).1 - a_x (t idx1))‖ +
            ‖α (t idx0) • ((run idx0).1 - a_x (t idx0))‖) +
            (B_rat * Real.exp H * (M₁ / 4 + M₂ / (4 * c))) * hm ^ 3) +
          (B_rat * Real.exp H * (M₂ / 6)) * hm ^ 3 :=
        add_le_add (add_le_add le_rfl hsm_buf) hRx2_scaled
    _ = _ := by rw [hb_c_eq]; ring

private theorem state_deis2m_global_le {M : ℕ} (hM : 1 ≤ M)
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_x0 : X →L[ℝ] ℝ}
    {t₀ T B_α B_rat L_ε M₁ M₂ c hm H d₁_c a_c b_c C_δ2 C_grid : ℝ}
    {t : Fin (M + 1) → ℝ}
    {run : Fin (M + 1) → (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ)}
    (ht₀T : t₀ ≤ T) (ht0 : t 0 = t₀) (htM : t (Fin.last M) = T) (hmono : StrictMono t)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hJx_cont : ContinuousOn (fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)) (Icc t₀ T))
    (ha_x0_eq : a_x t₀ = a_x0)
    (ha_x : ∀ u ∈ Icc t₀ T, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun x' ↦ ε θ x' z u) (x u))) u)
    (hVx_diff : ∀ m < 2, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPX α t_lam ε θ x z a_x)) l)
    (hVx2_cont : ContinuousOn (iteratedDeriv 2 (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hM₁ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      ‖deriv (logSNRScaledVJPX α t_lam ε θ x z a_x) l‖ ≤ M₁)
    (hM₂ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      ‖iteratedDeriv 2 (logSNRScaledVJPX α t_lam ε θ x z a_x) l‖ ≤ M₂)
    (hc_pos : 0 < c) (hBα_pos : 0 < B_α) (hBrat_pos : 0 < B_rat)
    (hLε_nn : 0 ≤ L_ε) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hhm_nn : 0 ≤ hm)
    (hhm_eq : hm = hMax hM α σ t) (hH_eq : H = |halfLogSNR α σ T - halfLogSNR α σ t₀|)
    (hd1_eq : d₁_c = B_rat * Real.exp H * (M₁ / 2))
    (ha_c_eq : a_c = B_rat * Real.exp H * (1 + 1 / (2 * c)) * B_α * L_ε)
    (hb_c_eq : b_c = B_rat * Real.exp H * (M₁ / 4 + M₂ / (4 * c) + M₂ / 6))
    (hCδ2_eq : C_δ2 = Real.exp (2 * a_c * C_grid) * (d₁_c + b_c * C_grid))
    (hα_le : ∀ u ∈ Icc t₀ T, α u ≤ B_α) (hrat_le : ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat)
    (hL_ε : ∀ u ∈ Icc t₀ T, ‖fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)‖ ≤ L_ε)
    (hρ : ∀ i (hi : i + 2 ≤ M), c ≤ stepRatio hi α σ t)
    (hrun0 : (run 0).1 = a_x0)
    (hrun1 : (run ⟨1, Nat.lt_succ_of_le hM⟩).1 = (α (t 0) / α (t ⟨1, Nat.lt_succ_of_le hM⟩)) •
        a_x0 + ((σ (t ⟨1, Nat.lt_succ_of_le hM⟩) / α (t ⟨1, Nat.lt_succ_of_le hM⟩) ^ 2) *
          (Real.exp (halfLogSNR α σ (t ⟨1, Nat.lt_succ_of_le hM⟩) - halfLogSNR α σ (t 0)) - 1)) •
            scaledVJPX (α (t 0)) a_x0 (fderiv ℝ (fun x' ↦ ε θ x' z (t 0)) (x (t 0))))
    (hrun2 : ∀ i (hi : i + 2 ≤ M),
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      (run idx2).1 = (α (t idx1) / α (t idx2)) • (run idx1).1 +
        ((σ (t idx2) / α (t idx2) ^ 2) *
          (Real.exp (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) - 1)) •
          adjointDEIS2MBufferComb (stepRatio hi α σ t)
            (modelScaledVJPX α ε θ (x (t idx1)) z (run idx1).1 (t idx1))
            (modelScaledVJPX α ε θ (x (t idx0)) z (run idx0).1 (t idx0)))
    (hgrid : (M : ℝ) * hm ≤ C_grid) :
    ∀ k : Fin (M + 1), ‖α (t k) • ((run k).1 - a_x (t k))‖ ≤ C_δ2 * hm ^ 2 := by
  have hH_nn : 0 ≤ H := by rw [hH_eq]; exact abs_nonneg _
  have hd1_nn : 0 ≤ d₁_c := by rw [hd1_eq]; positivity
  have ha_nn : 0 ≤ a_c := by rw [ha_c_eq]; positivity
  have hb_nn : 0 ≤ b_c := by rw [hb_c_eq]; positivity
  let I_lam := uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)
  let V_x := logSNRScaledVJPX α t_lam ε θ x z a_x
  have hVx1_cont : ContinuousOn (deriv V_x) I_lam := by
    intro l hl; have hd := hVx_diff 1 one_lt_two l hl
    rw [iteratedDeriv_one] at hd; exact hd.continuousAt.continuousWithinAt
  have hhm_H : hm ≤ H := by
    rw [hhm_eq, hH_eq]; exact hMax_le_total_variation hM ht0 htM hmono hlam_anti
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc t₀ T := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
  let δ : ℕ → ℝ := fun m ↦
    if hm_le : m ≤ M then
      ‖α (t ⟨m, Nat.lt_succ_of_le hm_le⟩) •
        ((run ⟨m, Nat.lt_succ_of_le hm_le⟩).1 - a_x (t ⟨m, Nat.lt_succ_of_le hm_le⟩))‖
    else 0
  have hδ_nn : ∀ m ≤ M, 0 ≤ δ m := fun m hm_le ↦ by
    dsimp only [δ]; rw [dite_eq_left hm_le]; exact norm_nonneg _
  have hδ_zero : δ 0 ≤ d₁_c * hm ^ 2 := by
    have h0 : δ 0 = 0 := by
      dsimp only [δ]; rw [dite_eq_left (Nat.zero_le M)]
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le M)⟩ : Fin (M + 1)) = 0 from rfl, hrun0, ht0,
        ha_x0_eq, sub_self, smul_zero, norm_zero]
    rw [h0]; positivity
  have hδ_one : δ 1 ≤ d₁_c * hm ^ 2 := by
    dsimp only [δ]; rw [dite_eq_left hM]
    let j0 : Fin M := ⟨0, hM⟩; let idx1 : Fin (M + 1) := ⟨1, Nat.lt_succ_of_le hM⟩
    have hti := ht_mem 0; have hts := ht_mem idx1
    have hαs := hα_pos (t idx1) hts
    have hsub_t : uIcc (t 0) (t idx1) ⊆ Icc t₀ T := by
      rw [uIcc_of_le (hmono (show (0 : Fin (M + 1)) < idx1 by simp [Fin.lt_def, idx1])).le]
      exact Icc_subset_Icc hti.1 hts.2
    have hsub_lam : uIcc (halfLogSNR α σ (t 0)) (halfLogSNR α σ (t idx1)) ⊆ I_lam :=
      uIcc_subset_uIcc (halfLogSNR_mem_uIcc ht₀T hlam_anti hti)
        (halfLogSNR_mem_uIcc ht₀T hlam_anti hts)
    have hmap_sub : halfLogSNR α σ '' uIcc (t 0) (t idx1) ⊆ I_lam := by
      rintro _ ⟨u, hu, rfl⟩; exact halfLogSNR_mem_uIcc ht₀T hlam_anti (hsub_t hu)
    obtain ⟨R_x, hRx_eq, hRx_norm⟩ := adjoint_x_exact_logSNR_taylor (V_x := V_x) (M_k := M₁) 1
      (fun u hu ↦ hα u (hsub_t hu)) (fun u hu ↦ hσ u (hsub_t hu))
      (fun u hu ↦ hα_pos u (hsub_t hu)) (fun u hu ↦ hσ_pos u (hsub_t hu))
      (hlam'_cont.mono hsub_t) (fun u hu ↦ ht_inv u (hsub_t hu))
      (ht_cont.mono hmap_sub) (hJx_cont.mono hsub_t) (fun u hu ↦ ha_x u (hsub_t hu))
      (fun l _ ↦ by dsimp only [V_x]; rw [logSNRScaledVJPX_def, modelScaledVJPX_def])
      (fun m' hm' l hl ↦ by
        obtain rfl := Nat.lt_one_iff.mp hm'; exact hVx_diff 0 zero_lt_two l (hsub_lam hl))
      (by simpa [iteratedDeriv_one] using hVx1_cont.mono hsub_lam)
      (fun l hl ↦ by simpa [iteratedDeriv_one] using hM₁ l (hsub_lam hl))
    have hVx0 : V_x (halfLogSNR α σ (t 0)) =
        scaledVJPX (α (t 0)) a_x0 (fderiv ℝ (fun x' ↦ ε θ x' z (t 0)) (x (t 0))) := by
      dsimp only [V_x]
      rw [logSNRScaledVJPX_def, modelScaledVJPX_def, ht_inv _ hti, ht0, ha_x0_eq]
    have hsub1 : (run idx1).1 - a_x (t idx1) = -R_x := by
      have he1 : a_x (t idx1) = (α (t 0) / α (t idx1)) • a_x0 +
          ((σ (t idx1) / α (t idx1) ^ 2) *
            (Real.exp (halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)) - 1)) •
              scaledVJPX (α (t 0)) a_x0 (fderiv ℝ (fun x' ↦ ε θ x' z (t 0)) (x (t 0))) + R_x := by
        rw [hRx_eq, ht0, ha_x0_eq]; congr 1; congr 1
        simp only [Finset.sum_range_one, zero_add, pow_one, iteratedDeriv_zero]
        rw [← ht0, hVx0, mul_assoc, mul_phiSeries_one_real, smul_smul]; congr 1; field_simp
      rw [hrun1, he1]; abel
    have hidx1_eq : (⟨1, Nat.lt_succ_of_le hM⟩ : Fin (M + 1)) = idx1 := rfl
    rw [hidx1_eq, hsub1, norm_smul, Real.norm_of_nonneg hαs.le, norm_neg]
    have hh0 : |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| ≤ hm := by
      have h1 := abs_hStep_le_hMax hM α σ t j0
      rw [hStep_def, show j0.castSucc = 0 from rfl, show j0.succ = idx1 from rfl] at h1
      exact hhm_eq ▸ h1
    have hRx1 : ‖R_x‖ ≤ ((σ (t idx1) / α (t idx1) ^ 2) *
        Real.exp |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| * M₁ / 2) *
        |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| ^ 2 := by
      simpa [show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] using hRx_norm
    have h1 := mul_le_mul_of_nonneg_left hRx1 hαs.le; have hne : α (t idx1) ≠ 0 := hαs.ne'
    rw [show α (t idx1) *
        (((σ (t idx1) / α (t idx1) ^ 2) *
          Real.exp |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| * M₁ / 2) *
          |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| ^ 2) =
        (σ (t idx1) / α (t idx1)) *
          Real.exp |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| * (M₁ / 2) *
          |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| ^ 2 by field_simp] at h1
    have hpref : (σ (t idx1) / α (t idx1)) *
        Real.exp |halfLogSNR α σ (t idx1) - halfLogSNR α σ (t 0)| * (M₁ / 2) ≤
        B_rat * Real.exp H * (M₁ / 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hrat_le _ hts) (Real.exp_le_exp.mpr (hh0.trans hhm_H))
          (Real.exp_pos _).le hBrat_pos.le) (div_nonneg hM₁_nn zero_le_two)
    refine (h1.trans (mul_le_mul hpref (pow_le_pow_left₀ (abs_nonneg _) hh0 2) (sq_nonneg _)
      (by positivity))).trans_eq (by rw [hd1_eq])
  have hδ_step : ∀ i (hi : i + 2 ≤ M),
      δ (i + 2) ≤ δ (i + 1) + (a_c * hm) * (δ (i + 1) + δ i) + b_c * hm ^ 3 := fun i hi ↦ by
    dsimp only [δ]
    rw [dite_eq_left hi, dite_eq_left (show i + 1 ≤ M by omega),
      dite_eq_left (show i ≤ M by omega)]
    exact state_deis2m_step_le hM ht₀T ht0 htM hmono hα hσ hα_pos hσ_pos hlam_anti hlam'_cont
      ht_inv ht_cont hJx_cont ha_x hVx_diff hVx2_cont hM₁ hM₂ hc_pos hBα_pos hBrat_pos
      hM₂_nn hhm_nn hhm_eq hH_eq ha_c_eq hb_c_eq hα_le hrat_le hL_ε hi (hρ i hi)
      (hrun2 i hi)
  intro k
  have hk_le : k.1 ≤ M := Fin.is_le k
  have hgr := two_step_gronwall_le (mul_nonneg ha_nn hhm_nn)
    (mul_nonneg hb_nn (by positivity)) hδ_nn hδ_zero hδ_one hδ_step k.1 hk_le
  have hexp_le : Real.exp ((M : ℝ) * (2 * (a_c * hm))) ≤ Real.exp (2 * a_c * C_grid) :=
    Real.exp_le_exp.mpr ((by ring : (M : ℝ) * (2 * (a_c * hm)) =
      2 * a_c * ((M : ℝ) * hm)).trans_le (mul_le_mul_of_nonneg_left hgrid (by positivity)))
  have hlin_le : d₁_c * hm ^ 2 + (M : ℝ) * (b_c * hm ^ 3) ≤ (d₁_c + b_c * C_grid) * hm ^ 2 := by
    have hmb : (M : ℝ) * (b_c * hm ^ 3) ≤ b_c * C_grid * hm ^ 2 :=
      ((by ring : (M : ℝ) * (b_c * hm ^ 3) = b_c * ((M : ℝ) * hm) * hm ^ 2).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrid hb_nn) (sq_nonneg hm)))
    linarith
  have h1 : δ k.1 ≤ C_δ2 * hm ^ 2 :=
    (hgr.trans (mul_le_mul hexp_le hlin_le (by positivity) (Real.exp_pos _).le)).trans_eq
      (by rw [hCδ2_eq]; ring)
  dsimp only [δ] at h1; rw [dite_eq_left hk_le] at h1; exact h1

private theorem adjointDEIS2M_covector_alg_eq {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a_w_curr a_w_next : W →L[ℝ] ℝ) (a_x_prev a_x_curr : X →L[ℝ] ℝ)
    (J_prev J_curr : W →L[ℝ] X) (α_r α_t α_s σ_s h_prev h_curr ρ : ℝ)
    (hρeq : ρ = h_prev / h_curr) (hρ0 : ρ ≠ 0)
    (h_eq : a_w_next = a_w_curr + (σ_s * (Real.exp h_curr - 1) * (α_t / α_s)) •
        a_x_curr.comp J_curr +
      (σ_s * ((Real.exp h_curr - 1) / (2 * (h_prev / h_curr)))) •
        ((α_t / α_s) • a_x_curr.comp J_curr - (α_r / α_s) • a_x_prev.comp J_prev)) :
    a_w_next = a_w_curr + ((σ_s / α_s) * (Real.exp h_curr - 1)) •
      adjointDEIS2MBufferComb ρ
        (scaledVJPZ α_t a_x_curr J_curr) (scaledVJPZ α_r a_x_prev J_prev) := by
  ext v; rw [h_eq, ← hρeq]
  simp only [adjointDEIS2MBufferComb_def, scaledVJPZ_apply, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp; ring

private theorem adjointDEIS2M_covector_final_le {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {M : ℕ} (hM : 1 ≤ M)
    {α σ t_lam : ℝ → ℝ} {a_x : ℝ → X →L[ℝ] ℝ} (a_w : ℝ → W →L[ℝ] ℝ)
    (Jw : ℝ → W →L[ℝ] X) (V_w : ℝ → W →L[ℝ] ℝ)
    {t : Fin (M + 1) → ℝ} (run_x : Fin (M + 1) → X →L[ℝ] ℝ)
    (run_w : Fin (M + 1) → W →L[ℝ] ℝ)
    {t₀ T B_rat L_ε M₁ M₂ c C_δ2 C_step2 C_grid C_total d₁_c H : ℝ}
    (ht₀T : t₀ < T) (ht0 : t 0 = t₀) (htM : t (Fin.last M) = T) (hmono : StrictMono t)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hax_cont : ContinuousOn a_x (Icc t₀ T)) (hJw_cont : ContinuousOn Jw (Icc t₀ T))
    (ha_w0_eq : a_w t₀ = 0)
    (ha_w : ∀ u ∈ Icc t₀ T, HasDerivAt a_w
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (a_x u).comp (Jw u))) u)
    (hVw_eq : ∀ l, V_w l = scaledVJPZ (α (t_lam l)) (a_x (t_lam l)) (Jw (t_lam l)))
    (hVw_diff : ∀ m < 2, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m V_w) l)
    (hVw2_cont : ContinuousOn (iteratedDeriv 2 V_w) (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hM₁ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T), ‖deriv V_w l‖ ≤ M₁)
    (hM₂ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T), ‖iteratedDeriv 2 V_w l‖ ≤ M₂)
    (hc_pos : 0 < c) (hBrat_pos : 0 < B_rat) (hLε_nn : 0 ≤ L_ε)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hCδ2_nn : 0 ≤ C_δ2)
    (hrat_le : ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat)
    (hJw_le : ∀ u ∈ Icc t₀ T, ‖Jw u‖ ≤ L_ε)
    (hrun_x0 : run_x 0 = a_x t₀)
    (hH_eq : H = |halfLogSNR α σ T - halfLogSNR α σ t₀|)
    (hd1_eq : d₁_c = B_rat * Real.exp H * (M₁ / 2))
    (hCst2_eq : C_step2 = B_rat * Real.exp H *
      ((1 + 1 / (2 * c)) * 2 * L_ε * C_δ2 + M₁ / 4 + M₂ / (4 * c) + M₂ / 6))
    (hCtot_r : d₁_c + C_step2 * C_grid ≤ C_total)
    (hrun1 : run_w ⟨1, Nat.lt_succ_of_le hM⟩ =
      ((σ (t ⟨1, Nat.lt_succ_of_le hM⟩) / α (t ⟨1, Nat.lt_succ_of_le hM⟩)) *
        (Real.exp (hStep α σ t ⟨0, hM⟩) - 1)) •
          scaledVJPZ (α (t 0)) (run_x 0) (Jw (t 0)))
    (hrun_step : ∀ i (hi : i + 2 ≤ M),
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      run_w idx2 = run_w idx1 +
        ((σ (t idx2) / α (t idx2)) *
          (Real.exp (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) - 1)) •
            adjointDEIS2MBufferComb (stepRatio hi α σ t)
              (scaledVJPZ (α (t idx1)) (run_x idx1) (Jw (t idx1)))
              (scaledVJPZ (α (t idx0)) (run_x idx0) (Jw (t idx0))))
    (hρ : ∀ i (hi : i + 2 ≤ M), c ≤ stepRatio hi α σ t)
    (hδ_fin : ∀ k : Fin (M + 1),
      ‖α (t k) • (run_x k - a_x (t k))‖ ≤ C_δ2 * (hMax hM α σ t) ^ 2)
    (hgrid : (M : ℝ) * hMax hM α σ t ≤ C_grid) :
    ‖run_w (Fin.last M) - a_w T‖ ≤ C_total * (hMax hM α σ t) ^ 2 := by
  have hcov := covector_deis2m_global_le hM ht₀T.le ht0 htM hmono hα hσ hα_pos hσ_pos hlam_anti
    hlam'_cont ht_inv ht_cont hax_cont hJw_cont ha_w0_eq ha_w hVw_eq hVw_diff hVw2_cont hM₁ hM₂
    hc_pos hBrat_pos hLε_nn hM₁_nn hM₂_nn hCδ2_nn hrat_le hJw_le hrun_x0 hrun1 hrun_step hρ
    hδ_fin hgrid
  have hle1 : ‖run_w (Fin.last M) - a_w T‖ ≤ (d₁_c + C_step2 * C_grid) * (hMax hM α σ t) ^ 2 :=
    hcov.trans_eq (by rw [← hH_eq, ← hd1_eq, ← hCst2_eq])
  exact hle1.trans (mul_le_mul_of_nonneg_right hCtot_r (sq_nonneg _))

/-- Second-order $\mathcal{O}(h_{\max}^2)$ global convergence of `adjointDEIS2MRun` (including its
`AdjointDEIS-1` startup step from $t_0$ to $t_1$) across all three adjoint components
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$,
under joint Fréchet differentiability and continuous joint Jacobian of
$\boldsymbol{\epsilon}_\theta$ with respect to $(\boldsymbol{x}, \boldsymbol{z}, \theta)$ along
$(\boldsymbol{x}(u), \boldsymbol{z}, \theta)$. The error constant $C$ depends only on the
continuous problem data, the step-ratio lower bound $c > 0$, and the grid constant
$C_{\mathrm{grid}}$, and is independent of $M$ and `t`. -/
theorem adjointDEIS2M_global_convergence
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ}
    {a_x0 : X →L[ℝ] ℝ} {t₀ T c C_grid : ℝ}
    (ht₀T : t₀ < T)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hε_diff : ∀ u ∈ Icc t₀ T,
      DifferentiableAt ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x u, z, θ))
    (hJ_cont : ContinuousOn
      (fun u ↦ fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x u, z, θ)) (Icc t₀ T))
    (ha_x0_eq : a_x t₀ = a_x0) (ha_z0_eq : a_z t₀ = 0) (ha_θ0_eq : a_θ t₀ = 0)
    (ha_x : ∀ u ∈ Icc t₀ T, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun x' ↦ ε θ x' z u) (x u))) u)
    (ha_z : ∀ u ∈ Icc t₀ T, HasDerivAt a_z
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z))) u)
    (ha_θ : ∀ u ∈ Icc t₀ T, HasDerivAt a_θ
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ))) u)
    (hVx_diff : ∀ m < 2, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPX α t_lam ε θ x z a_x)) l)
    (hVz_diff : ∀ m < 2, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPZ α t_lam ε θ x z a_x)) l)
    (hVθ_diff : ∀ m < 2, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPTheta α t_lam ε θ x z a_x)) l)
    (hVx2_cont : ContinuousOn (iteratedDeriv 2 (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVz2_cont : ContinuousOn (iteratedDeriv 2 (logSNRScaledVJPZ α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVθ2_cont : ContinuousOn (iteratedDeriv 2 (logSNRScaledVJPTheta α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hc_pos : 0 < c) (hCgrid_nn : 0 ≤ C_grid) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : ℕ} (hM : 1 ≤ M) (t : Fin (M + 1) → ℝ),
        t 0 = t₀ → t (Fin.last M) = T → StrictMono t →
        (M : ℝ) * hMax hM α σ t ≤ C_grid →
        (∀ i (hi : i + 2 ≤ M), c ≤ stepRatio hi α σ t) →
        let run := adjointDEIS2MRun α σ ε θ z t (fun k ↦ x (t k)) a_x0
        ‖(run (Fin.last M)).1 - a_x T‖ ≤ C * (hMax hM α σ t) ^ 2 ∧
        ‖(run (Fin.last M)).2.1 - a_z T‖ ≤ C * (hMax hM α σ t) ^ 2 ∧
        ‖(run (Fin.last M)).2.2 - a_θ T‖ ≤ C * (hMax hM α σ t) ^ 2 := by
  have hT_mem : T ∈ Icc t₀ T := ⟨ht₀T.le, le_rfl⟩
  obtain ⟨hJx_cont, hJz_cont, hJθ_cont⟩ :=
    partial_fderivs_continuousOn_of_joint hε_diff hJ_cont
  have hax_cont : ContinuousOn a_x (Icc t₀ T) :=
    fun u hu ↦ (ha_x u hu).continuousAt.continuousWithinAt
  let V_x := logSNRScaledVJPX α t_lam ε θ x z a_x
  let V_z := logSNRScaledVJPZ α t_lam ε θ x z a_x
  let V_θ := logSNRScaledVJPTheta α t_lam ε θ x z a_x
  let I_lam := uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)
  have hVx1_cont : ContinuousOn (deriv V_x) I_lam := fun l hl ↦ by
    have hd := hVx_diff 1 one_lt_two l hl; rw [iteratedDeriv_one] at hd
    exact hd.continuousAt.continuousWithinAt
  have hVz1_cont : ContinuousOn (deriv V_z) I_lam := fun l hl ↦ by
    have hd := hVz_diff 1 one_lt_two l hl; rw [iteratedDeriv_one] at hd
    exact hd.continuousAt.continuousWithinAt
  have hVθ1_cont : ContinuousOn (deriv V_θ) I_lam := fun l hl ↦ by
    have hd := hVθ_diff 1 one_lt_two l hl; rw [iteratedDeriv_one] at hd
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨⟨B_α, hBα_pos, hα_le⟩, ⟨B_inv, hBinv_pos, hinv_le⟩, ⟨B_rat, hBrat_pos, hrat_le⟩⟩ :=
    exists_schedule_sup_bounds ht₀T.le hα hσ hα_pos hσ_pos
  obtain ⟨L_ε, hLε_nn, hL_ε⟩ := exists_jacobian_sup_bound ht₀T.le hJx_cont hJz_cont hJθ_cont
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_vjp_deriv1_sup_bound hVx1_cont hVz1_cont hVθ1_cont
  obtain ⟨M₂, hM₂_nn, hM₂⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ l ∈ I_lam,
      ‖iteratedDeriv 2 V_x l‖ ≤ M₂ ∧ ‖iteratedDeriv 2 V_z l‖ ≤ M₂ ∧
      ‖iteratedDeriv 2 V_θ l‖ ≤ M₂ := by
    let M₀ := max (sSup ((fun l ↦ ‖iteratedDeriv 2 V_x l‖) '' I_lam))
      (max (sSup ((fun l ↦ ‖iteratedDeriv 2 V_z l‖) '' I_lam))
        (sSup ((fun l ↦ ‖iteratedDeriv 2 V_θ l‖) '' I_lam)))
    have hM : ∀ l ∈ I_lam,
        ‖iteratedDeriv 2 V_x l‖ ≤ M₀ ∧ ‖iteratedDeriv 2 V_z l‖ ≤ M₀ ∧
        ‖iteratedDeriv 2 V_θ l‖ ≤ M₀ := fun l hl ↦
      ⟨(le_sSup_norm_on_uIcc hVx2_cont hl).trans (le_max_left _ _),
       (le_sSup_norm_on_uIcc hVz2_cont hl).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (le_sSup_norm_on_uIcc hVθ2_cont hl).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    exact ⟨M₀, (norm_nonneg _).trans (hM _ left_mem_uIcc).1, hM⟩
  obtain ⟨H, hH_eq⟩ : ∃ H : ℝ, H = |halfLogSNR α σ T - halfLogSNR α σ t₀| := ⟨_, rfl⟩
  have hH_nn : 0 ≤ H := by rw [hH_eq]; exact abs_nonneg _
  obtain ⟨d₁_c, hd1_eq, hd1_nn⟩ : ∃ d₁_c : ℝ, d₁_c = B_rat * Real.exp H * (M₁ / 2) ∧ 0 ≤ d₁_c :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨a_c, ha_c_eq, ha_nn⟩ :
      ∃ a_c : ℝ, a_c = B_rat * Real.exp H * (1 + 1 / (2 * c)) * B_α * L_ε ∧ 0 ≤ a_c :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨b_c, hb_c_eq, hb_nn⟩ :
      ∃ b_c : ℝ, b_c = B_rat * Real.exp H * (M₁ / 4 + M₂ / (4 * c) + M₂ / 6) ∧ 0 ≤ b_c :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_δ2, hCδ2_eq, hCδ2_nn⟩ :
      ∃ C_δ2 : ℝ, C_δ2 = Real.exp (2 * a_c * C_grid) * (d₁_c + b_c * C_grid) ∧ 0 ≤ C_δ2 :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_step2, hCst2_eq, _⟩ :
      ∃ C_step2 : ℝ, C_step2 = B_rat * Real.exp H *
        ((1 + 1 / (2 * c)) * 2 * L_ε * C_δ2 + M₁ / 4 + M₂ / (4 * c) + M₂ / 6) ∧ 0 ≤ C_step2 :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_total, hCtot_eq, hCtot_nn⟩ :
      ∃ C_total : ℝ, C_total = max (B_inv * C_δ2) (d₁_c + C_step2 * C_grid) ∧ 0 ≤ C_total :=
    ⟨_, rfl, by positivity⟩
  refine ⟨C_total, hCtot_nn, ?_⟩
  intro M hM t ht0 htM hmono hgrid hρ run
  set hm := hMax hM α σ t
  have hhm_nn : 0 ≤ hm := hMax_nonneg hM α σ t
  have hrun0 : (run 0).1 = a_x0 := congrArg Prod.fst (adjointDEIS2MRun_zero α σ ε θ z t _ a_x0)
  have hrun1_all := adjointDEIS2MRun_one hM α σ ε θ z t (fun k ↦ x (t k)) a_x0
  have hrun1_x : (run ⟨1, Nat.lt_succ_of_le hM⟩).1 =
      (α (t 0) / α (t ⟨1, Nat.lt_succ_of_le hM⟩)) • a_x0 +
        ((σ (t ⟨1, Nat.lt_succ_of_le hM⟩) / α (t ⟨1, Nat.lt_succ_of_le hM⟩) ^ 2) *
          (Real.exp (halfLogSNR α σ (t ⟨1, Nat.lt_succ_of_le hM⟩) - halfLogSNR α σ (t 0)) - 1)) •
            scaledVJPX (α (t 0)) a_x0 (fderiv ℝ (fun x' ↦ ε θ x' z (t 0)) (x (t 0))) := by
    have h1 := congrArg Prod.fst hrun1_all
    rw [adjointDEIS1Step_def, adjointDEIS1StepX_eq_scaledVJP] at h1; exact h1
  have hrun2_x : ∀ i (hi : i + 2 ≤ M),
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      (run idx2).1 = (α (t idx1) / α (t idx2)) • (run idx1).1 +
        ((σ (t idx2) / α (t idx2) ^ 2) *
          (Real.exp (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) - 1)) •
          adjointDEIS2MBufferComb (stepRatio hi α σ t)
            (modelScaledVJPX α ε θ (x (t idx1)) z (run idx1).1 (t idx1))
            (modelScaledVJPX α ε θ (x (t idx0)) z (run idx0).1 (t idx0)) := fun i hi ↦ by
    have h1 := congrArg Prod.fst
      (adjointDEIS2MRun_succ_succ hi α σ ε θ z t (fun k ↦ x (t k)) a_x0).2
    rw [adjointDEIS2MStep_def, adjointDEIS2MStepX_def] at h1
    have hρpos : 0 < stepRatio hi α σ t := hc_pos.trans_le (hρ i hi)
    have hρne : (halfLogSNR α σ (t ⟨i + 1, by omega⟩) - halfLogSNR α σ (t ⟨i, by omega⟩)) /
        (halfLogSNR α σ (t ⟨i + 2, by omega⟩) - halfLogSNR α σ (t ⟨i + 1, by omega⟩)) ≠ 0 := by
      simpa [stepRatio_def, hStep_def] using hρpos.ne'
    ext v; dsimp only [run] at h1 ⊢; rw [h1]
    simp only [adjointDEIS2MBufferComb_def, modelScaledVJPX_apply, stepRatio_def, hStep_def,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have e0 : (⟨i, by omega⟩ : Fin (M + 1)) = (⟨i, by omega⟩ : Fin M).castSucc := rfl
    have e1 : (⟨i + 1, by omega⟩ : Fin (M + 1)) = (⟨i, by omega⟩ : Fin M).succ := rfl
    have e2 : (⟨i + 2, by omega⟩ : Fin (M + 1)) = (⟨i + 1, by omega⟩ : Fin M).succ := rfl
    rw [← e0, ← e1, ← e2]
    have halg : ∀ a_t J_r J_t α_r α_t α_s σ_s eh ρ : ℝ, ρ ≠ 0 →
        α_t / α_s * a_t + σ_s * (eh - 1) * (α_t ^ 2 / α_s ^ 2) * J_t +
          σ_s * ((eh - 1) / (2 * ρ)) * (α_t ^ 2 / α_s ^ 2 * J_t - α_r ^ 2 / α_s ^ 2 * J_r) =
        α_t / α_s * a_t + σ_s / α_s ^ 2 * (eh - 1) *
          ((1 + 1 / (2 * ρ)) * (α_t ^ 2 * J_t) - 1 / (2 * ρ) * (α_r ^ 2 * J_r)) := by
      intro _ _ _ _ _ _ _ _ _ hρ0; field_simp; ring
    exact halg _ _ _ _ _ _ _ _ _ hρne
  have hδ_fin : ∀ k : Fin (M + 1), ‖α (t k) • ((run k).1 - a_x (t k))‖ ≤ C_δ2 * hm ^ 2 :=
    state_deis2m_global_le hM ht₀T.le ht0 htM hmono hα hσ hα_pos hσ_pos hlam_anti hlam'_cont
      ht_inv ht_cont hJx_cont ha_x0_eq ha_x hVx_diff hVx2_cont (fun l hl ↦ (hM₁ l hl).1)
      (fun l hl ↦ (hM₂ l hl).1) hc_pos hBα_pos hBrat_pos hLε_nn hM₁_nn hM₂_nn hhm_nn
      rfl hH_eq hd1_eq ha_c_eq hb_c_eq hCδ2_eq hα_le hrat_le
      (fun _ hu ↦ (hL_ε _ hu).1) hρ hrun0 hrun1_x hrun2_x hgrid
  have hx_final : ‖(run (Fin.last M)).1 - a_x T‖ ≤ C_total * hm ^ 2 := by
    have hM_δ := hδ_fin (Fin.last M); rw [htM] at hM_δ
    have hαT := hα_pos T hT_mem
    have heq : (run (Fin.last M)).1 - a_x T =
        (1 / α T) • (α T • ((run (Fin.last M)).1 - a_x T)) := by
      rw [smul_smul, one_div_mul_cancel hαT.ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hαT).le]
    have hle1 : 1 / α T * ‖α T • ((run (Fin.last M)).1 - a_x T)‖ ≤ (B_inv * C_δ2) * hm ^ 2 :=
      (mul_le_mul (hinv_le T hT_mem) hM_δ (norm_nonneg _) hBinv_pos.le).trans_eq (by ring)
    have hle2 : B_inv * C_δ2 ≤ C_total := by rw [hCtot_eq]; exact le_max_left _ _
    exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (sq_nonneg hm))
  have hCtot_r : d₁_c + C_step2 * C_grid ≤ C_total := by rw [hCtot_eq]; exact le_max_right _ _
  have hz1 : (run ⟨1, Nat.lt_succ_of_le hM⟩).2.1 =
      ((σ (t ⟨1, Nat.lt_succ_of_le hM⟩) / α (t ⟨1, Nat.lt_succ_of_le hM⟩)) *
        (Real.exp (hStep α σ t ⟨0, hM⟩) - 1)) •
          scaledVJPZ (α (t 0)) (run 0).1 (fderiv ℝ (fun z' ↦ ε θ (x (t 0)) z' (t 0)) z) := by
    have h1 := congrArg (fun p ↦ p.2.1) hrun1_all
    rw [adjointDEIS1Step_def, adjointDEIS1StepZ_eq_scaledVJP] at h1
    rw [h1, hrun0, zero_add, hStep_def]; rfl
  have hz_step : ∀ i (hi : i + 2 ≤ M),
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      (run idx2).2.1 = (run idx1).2.1 +
        ((σ (t idx2) / α (t idx2)) *
          (Real.exp (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) - 1)) •
          adjointDEIS2MBufferComb (stepRatio hi α σ t)
            (scaledVJPZ (α (t idx1)) (run idx1).1
              (fderiv ℝ (fun z' ↦ ε θ (x (t idx1)) z' (t idx1)) z))
            (scaledVJPZ (α (t idx0)) (run idx0).1
              (fderiv ℝ (fun z' ↦ ε θ (x (t idx0)) z' (t idx0)) z)) := fun i hi ↦ by
    have h1 := congrArg (fun p ↦ p.2.1)
      (adjointDEIS2MRun_succ_succ hi α σ ε θ z t (fun k ↦ x (t k)) a_x0).2
    rw [adjointDEIS2MStep_def, adjointDEIS2MStepZ_def] at h1
    exact adjointDEIS2M_covector_alg_eq _ _ _ _ _ _ _ _ _ _ _ _ (stepRatio hi α σ t)
      (by simp [stepRatio_def, hStep_def]) (hc_pos.trans_le (hρ i hi)).ne' h1
  have hθ1 : (run ⟨1, Nat.lt_succ_of_le hM⟩).2.2 =
      ((σ (t ⟨1, Nat.lt_succ_of_le hM⟩) / α (t ⟨1, Nat.lt_succ_of_le hM⟩)) *
        (Real.exp (hStep α σ t ⟨0, hM⟩) - 1)) •
          scaledVJPZ (α (t 0)) (run 0).1 (fderiv ℝ (fun θ' ↦ ε θ' (x (t 0)) z (t 0)) θ) := by
    have h1 := congrArg (fun p ↦ p.2.2) hrun1_all
    rw [adjointDEIS1Step_def, adjointDEIS1StepTheta_eq_scaledVJP,
      scaledVJPTheta_def, ← scaledVJPZ_def] at h1
    rw [h1, hrun0, zero_add, hStep_def]; rfl
  have hθ_step : ∀ i (hi : i + 2 ≤ M),
      let idx0 : Fin (M + 1) := ⟨i, by omega⟩
      let idx1 : Fin (M + 1) := ⟨i + 1, by omega⟩
      let idx2 : Fin (M + 1) := ⟨i + 2, by omega⟩
      (run idx2).2.2 = (run idx1).2.2 +
        ((σ (t idx2) / α (t idx2)) *
          (Real.exp (halfLogSNR α σ (t idx2) - halfLogSNR α σ (t idx1)) - 1)) •
          adjointDEIS2MBufferComb (stepRatio hi α σ t)
            (scaledVJPZ (α (t idx1)) (run idx1).1
              (fderiv ℝ (fun θ' ↦ ε θ' (x (t idx1)) z (t idx1)) θ))
            (scaledVJPZ (α (t idx0)) (run idx0).1
              (fderiv ℝ (fun θ' ↦ ε θ' (x (t idx0)) z (t idx0)) θ)) := fun i hi ↦ by
    have h1 := congrArg (fun p ↦ p.2.2)
      (adjointDEIS2MRun_succ_succ hi α σ ε θ z t (fun k ↦ x (t k)) a_x0).2
    rw [adjointDEIS2MStep_def, adjointDEIS2MStepTheta_def] at h1
    exact adjointDEIS2M_covector_alg_eq _ _ _ _ _ _ _ _ _ _ _ _ (stepRatio hi α σ t)
      (by simp [stepRatio_def, hStep_def]) (hc_pos.trans_le (hρ i hi)).ne' h1
  have hz_final : ‖(run (Fin.last M)).2.1 - a_z T‖ ≤ C_total * hm ^ 2 :=
    adjointDEIS2M_covector_final_le hM a_z (fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z)
      V_z (fun k ↦ (run k).1) (fun k ↦ (run k).2.1) ht₀T ht0 htM hmono hα hσ hα_pos hσ_pos
      hlam_anti hlam'_cont ht_inv ht_cont hax_cont hJz_cont ha_z0_eq ha_z
      (fun _ ↦ by dsimp only [V_z]; rw [logSNRScaledVJPZ_def, modelScaledVJPZ_def])
      hVz_diff hVz2_cont (fun l hl ↦ (hM₁ l hl).2.1) (fun l hl ↦ (hM₂ l hl).2.1)
      hc_pos hBrat_pos hLε_nn hM₁_nn hM₂_nn hCδ2_nn hrat_le (fun _ hu ↦ (hL_ε _ hu).2.1)
      (hrun0.trans ha_x0_eq.symm) hH_eq hd1_eq hCst2_eq hCtot_r hz1 hz_step hρ hδ_fin hgrid
  have hθ_final : ‖(run (Fin.last M)).2.2 - a_θ T‖ ≤ C_total * hm ^ 2 :=
    adjointDEIS2M_covector_final_le hM a_θ (fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ)
      V_θ (fun k ↦ (run k).1) (fun k ↦ (run k).2.2) ht₀T ht0 htM hmono hα hσ hα_pos hσ_pos
      hlam_anti hlam'_cont ht_inv ht_cont hax_cont hJθ_cont ha_θ0_eq ha_θ
      (fun _ ↦ by dsimp only [V_θ]; rw [logSNRScaledVJPTheta_def, modelScaledVJPTheta_def,
        scaledVJPTheta_def, scaledVJPZ_def])
      hVθ_diff hVθ2_cont (fun l hl ↦ (hM₁ l hl).2.2) (fun l hl ↦ (hM₂ l hl).2.2)
      hc_pos hBrat_pos hLε_nn hM₁_nn hM₂_nn hCδ2_nn hrat_le (fun _ hu ↦ (hL_ε _ hu).2.2)
      (hrun0.trans ha_x0_eq.symm) hH_eq hd1_eq hCst2_eq hCtot_r hθ1 hθ_step hρ hδ_fin hgrid
  exact ⟨hx_final, hz_final, hθ_final⟩

/-- Unified order-$k$ AdjointDEIS solver trajectory (`k = 1` selects `adjointDEIS1Run`, `k = 2`
selects `adjointDEIS2MRun`). -/
noncomputable def adjointDEISRun {M : ℕ} (k : ℕ) (α σ : ℝ → ℝ)
    (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    Fin (M + 1) → (X →L[ℝ] ℝ) × (Z →L[ℝ] ℝ) × (Θ →L[ℝ] ℝ) :=
  if k = 1 then adjointDEIS1Run α σ ε θ z t x a_x0
  else adjointDEIS2MRun α σ ε θ z t x a_x0

/-- At `k = 1`, `adjointDEISRun` equals `adjointDEIS1Run`. -/
@[simp, grind =]
theorem adjointDEISRun_one {M : ℕ} (α σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    adjointDEISRun 1 α σ ε θ z t x a_x0 = adjointDEIS1Run α σ ε θ z t x a_x0 := by
  simp [adjointDEISRun]

/-- At `k = 2`, `adjointDEISRun` equals `adjointDEIS2MRun`. -/
@[simp, grind =]
theorem adjointDEISRun_two {M : ℕ} (α σ : ℝ → ℝ) (ε : Θ → X → Z → ℝ → X) (θ : Θ) (z : Z)
    (t : Fin (M + 1) → ℝ) (x : Fin (M + 1) → X) (a_x0 : X →L[ℝ] ℝ) :
    adjointDEISRun 2 α σ ε θ z t x a_x0 = adjointDEIS2MRun α σ ε θ z t x a_x0 := by
  simp [adjointDEISRun]

/-- Repaired unified global convergence theorem for order-$k$ AdjointDEIS solvers
($k \in \{1, 2\}$): for order $k \in \{1, 2\}$ under joint Fréchet differentiability and continuous
joint Jacobian of $\boldsymbol{\epsilon}_\theta$ along $(\boldsymbol{x}(u), \boldsymbol{z},
\theta)$ together with the order-$k$ regularity, Lipschitz, mesh-size, and (for $k = 2$) step-ratio
assumptions, the numerical adjoint trajectory `adjointDEISRun k` achieves global truncation error
$\mathcal{O}(h_{\max}^k)$ across all three components
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$. -/
theorem adjointDEIS_converges_order_k
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ}
    {a_x0 : X →L[ℝ] ℝ} {t₀ T c C_grid : ℝ} (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ht₀T : t₀ < T)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hε_diff : ∀ u ∈ Icc t₀ T,
      DifferentiableAt ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x u, z, θ))
    (hJ_cont : ContinuousOn
      (fun u ↦ fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x u, z, θ)) (Icc t₀ T))
    (ha_x0_eq : a_x t₀ = a_x0) (ha_z0_eq : a_z t₀ = 0) (ha_θ0_eq : a_θ t₀ = 0)
    (ha_x : ∀ u ∈ Icc t₀ T, HasDerivAt a_x
      (-(vpDrift α u • a_x u) - (vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun x' ↦ ε θ x' z u) (x u))) u)
    (ha_z : ∀ u ∈ Icc t₀ T, HasDerivAt a_z
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z))) u)
    (ha_θ : ∀ u ∈ Icc t₀ T, HasDerivAt a_θ
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x u).comp (fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ))) u)
    (hVx_diff : ∀ m < k, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPX α t_lam ε θ x z a_x)) l)
    (hVz_diff : ∀ m < k, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPZ α t_lam ε θ x z a_x)) l)
    (hVθ_diff : ∀ m < k, ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (iteratedDeriv m (logSNRScaledVJPTheta α t_lam ε θ x z a_x)) l)
    (hVxk_cont : ContinuousOn (iteratedDeriv k (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVzk_cont : ContinuousOn (iteratedDeriv k (logSNRScaledVJPZ α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVθk_cont : ContinuousOn (iteratedDeriv k (logSNRScaledVJPTheta α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hc_pos : k = 2 → 0 < c) (hCgrid_nn : 0 ≤ C_grid) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : ℕ} (hM : 1 ≤ M) (t : Fin (M + 1) → ℝ),
        t 0 = t₀ → t (Fin.last M) = T → StrictMono t →
        (M : ℝ) * hMax hM α σ t ≤ C_grid →
        (k = 2 → ∀ i (hi : i + 2 ≤ M), c ≤ stepRatio hi α σ t) →
        let run := adjointDEISRun k α σ ε θ z t (fun j ↦ x (t j)) a_x0
        ‖(run (Fin.last M)).1 - a_x T‖ ≤ C * (hMax hM α σ t) ^ k ∧
        ‖(run (Fin.last M)).2.1 - a_z T‖ ≤ C * (hMax hM α σ t) ^ k ∧
        ‖(run (Fin.last M)).2.2 - a_θ T‖ ≤ C * (hMax hM α σ t) ^ k := by
  rcases hk with rfl | rfl
  · obtain ⟨C, hC_nn, hC⟩ := adjointDEIS1_global_convergence ht₀T hα hσ hα_pos hσ_pos hlam_anti
      hlam'_cont ht_inv ht_cont hε_diff hJ_cont ha_x0_eq ha_z0_eq ha_θ0_eq
      ha_x ha_z ha_θ (fun l hl ↦ by simpa using hVx_diff 0 zero_lt_one l hl)
      (fun l hl ↦ by simpa using hVz_diff 0 zero_lt_one l hl)
      (fun l hl ↦ by simpa using hVθ_diff 0 zero_lt_one l hl)
      (by simpa [iteratedDeriv_one] using hVxk_cont)
      (by simpa [iteratedDeriv_one] using hVzk_cont)
      (by simpa [iteratedDeriv_one] using hVθk_cont) hCgrid_nn
    exact ⟨C, hC_nn, fun {M} hM t ht0 htM hmono hgrid _ ↦ by
      simpa [adjointDEISRun_one, pow_one] using hC hM t ht0 htM hmono hgrid⟩
  · obtain ⟨C, hC_nn, hC⟩ := adjointDEIS2M_global_convergence ht₀T hα hσ hα_pos hσ_pos hlam_anti
      hlam'_cont ht_inv ht_cont hε_diff hJ_cont ha_x0_eq ha_z0_eq ha_θ0_eq
      ha_x ha_z ha_θ hVx_diff hVz_diff hVθ_diff hVxk_cont hVzk_cont hVθk_cont
      (hc_pos rfl) hCgrid_nn
    exact ⟨C, hC_nn, fun {M} hM t ht0 htM hmono hgrid hρ ↦ by
      simpa [adjointDEISRun_two] using hC hM t ht0 htM hmono hgrid (hρ rfl)⟩

end SecondOrderConvergence

section Benchmark

/-- Concrete simultaneous $k = 1, 2$ non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` for the
linear VP noise schedule $(\beta_0 = 1/10, \beta_1 = 20)$ over $[1/4, 3/4]$: the concrete noise
network `benchmarkNoiseNet`, its exact adjoint trajectories `benchmarkAdjointX` and
`benchmarkAdjointZ - benchmarkAdjointZ (1/4)`, and uniform log-SNR grids jointly satisfy all
hypotheses and both global $\mathcal{O}(h_{\max}^k)$ bounds of `adjointDEIS_converges_order_k` for
$k = 1$ and $k = 2$. -/
theorem benchmark_adjointDEIS_convergence :
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    let t_lam := linearVPInvHalfLogSNR (1 / 10) 20
    let x_bm : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let θ_bm : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let z_bm : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let a_x0 := benchmarkAdjointX (1 / 4)
    let a_z_bm := fun u ↦ benchmarkAdjointZ u - benchmarkAdjointZ (1 / 4)
    let H := |halfLogSNR α σ (3 / 4) - halfLogSNR α σ (1 / 4)|
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ {M : ℕ} (hM : 1 ≤ M),
        let t := uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M
        let run1 := adjointDEISRun 1 α σ benchmarkNoiseNet θ_bm z_bm t (fun j ↦ x_bm (t j)) a_x0
        let run2 := adjointDEISRun 2 α σ benchmarkNoiseNet θ_bm z_bm t (fun j ↦ x_bm (t j)) a_x0
        t 0 = 1 / 4 ∧ t (Fin.last M) = 3 / 4 ∧ StrictMono t ∧
        (M : ℝ) * hMax hM α σ t ≤ H ∧
        (∀ i (hi : i + 2 ≤ M), (1 : ℝ) ≤ stepRatio hi α σ t) ∧
        ‖(run1 (Fin.last M)).1 - benchmarkAdjointX (3 / 4)‖ ≤ C₁ * hMax hM α σ t ∧
        ‖(run1 (Fin.last M)).2.1 - a_z_bm (3 / 4)‖ ≤ C₁ * hMax hM α σ t ∧
        ‖(run1 (Fin.last M)).2.2 - a_z_bm (3 / 4)‖ ≤ C₁ * hMax hM α σ t ∧
        ‖(run2 (Fin.last M)).1 - benchmarkAdjointX (3 / 4)‖ ≤ C₂ * (hMax hM α σ t) ^ 2 ∧
        ‖(run2 (Fin.last M)).2.1 - a_z_bm (3 / 4)‖ ≤ C₂ * (hMax hM α σ t) ^ 2 ∧
        ‖(run2 (Fin.last M)).2.2 - a_z_bm (3 / 4)‖ ≤ C₂ * (hMax hM α σ t) ^ 2) := by
  intro α σ t_lam x_bm θ_bm z_bm a_x0 a_z_bm H
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have ht₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have ht₀T : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  obtain ⟨hα_diff, hσ_diff, hα_pos, hσ_pos, hanti, hlam'_cont, ht_inv, ht_cont⟩ :=
    linearVP_schedule_props ht₀
  let Jx := fun u : ℝ ↦ (1 / α u) • benchmarkShiftOp
  let Jz := fun _ : ℝ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let Jθ := fun _ : ℝ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hJx_eq : ∀ u x', fderiv ℝ (fun x'' ↦ benchmarkNoiseNet θ_bm x'' z_bm u) x' = Jx u :=
    fun u x' ↦
      (((benchmarkShiftOp.hasFDerivAt.const_smul (1 / α u)).add_const z_bm).add_const
        θ_bm).fderiv
  have hJz_eq : ∀ u z', fderiv ℝ (fun z'' ↦ benchmarkNoiseNet θ_bm (x_bm u) z'' u) z' = Jz u :=
    fun u z' ↦
      (((hasFDerivAt_id z').const_add ((1 / α u) • benchmarkShiftOp (x_bm u))).add_const
        θ_bm).fderiv
  have hJθ_eq : ∀ u θ', fderiv ℝ (fun θ'' ↦ benchmarkNoiseNet θ'' (x_bm u) z_bm u) θ' = Jθ u :=
    fun u θ' ↦
      ((hasFDerivAt_id θ').const_add ((1 / α u) • benchmarkShiftOp (x_bm u) + z_bm)).fderiv
  let E := EuclideanSpace ℝ (Fin 2)
  let J_bm : ℝ → E × E × E →L[ℝ] E := fun u ↦
    ((1 / α u) • benchmarkShiftOp).comp (ContinuousLinearMap.fst ℝ E (E × E)) +
      (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)) +
      (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  have hε_bm_fun : ∀ u : ℝ,
      (fun p : E × E × E ↦ benchmarkNoiseNet p.2.2 p.1 p.2.1 u) = J_bm u := fun u ↦ by
    funext p; rfl
  have hε_diff : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), DifferentiableAt ℝ
      (fun p : E × E × E ↦ benchmarkNoiseNet p.2.2 p.1 p.2.1 u) (x_bm u, z_bm, θ_bm) :=
    fun u _ ↦ (hε_bm_fun u).symm ▸ (J_bm u).differentiableAt
  have hJ_cont : ContinuousOn (fun u ↦ fderiv ℝ
      (fun p : E × E × E ↦ benchmarkNoiseNet p.2.2 p.1 p.2.1 u) (x_bm u, z_bm, θ_bm))
      (Icc (1 / 4 : ℝ) (3 / 4)) := by
    have hα_cont : ContinuousOn α (Icc (1 / 4 : ℝ) (3 / 4)) :=
      fun u hu ↦ (hα_diff u hu).continuousAt.continuousWithinAt
    have hJx_cont : ContinuousOn Jx (Icc (1 / 4 : ℝ) (3 / 4)) :=
      (continuousOn_const.div hα_cont fun u hu ↦ (hα_pos u hu).ne').smul continuousOn_const
    have hJ_bm_cont : ContinuousOn J_bm (Icc (1 / 4 : ℝ) (3 / 4)) :=
      (((ContinuousLinearMap.precomp E
          (ContinuousLinearMap.fst ℝ E (E × E))).continuous.comp_continuousOn
        hJx_cont).add continuousOn_const).add continuousOn_const
    exact hJ_bm_cont.congr fun u _ ↦ by
      rw [hε_bm_fun u]; exact (J_bm u).hasFDerivAt.fderiv
  have hax_app : ∀ u v, benchmarkAdjointX u v =
      (1 / α u) * (benchmarkCovector1 v - (σ u / α u) * benchmarkCovector0 v) := fun u v ↦ rfl
  have hcomp_Jx : ∀ u : ℝ, (benchmarkAdjointX u).comp (Jx u) =
      (1 / α u ^ 2) • benchmarkCovector0 := by
    intro u; ext v
    change benchmarkAdjointX u ((1 / α u) • benchmarkShiftOp v) =
      (1 / α u ^ 2) * benchmarkCovector0 v
    rw [map_smul, smul_eq_mul, hax_app,
      show benchmarkCovector1 (benchmarkShiftOp v) = benchmarkCovector0 v from
        congrArg (· v) benchmarkCovector1_comp_shiftOp,
      show benchmarkCovector0 (benchmarkShiftOp v) = 0 from
        congrArg (· v) benchmarkCovector0_comp_shiftOp]
    ring
  have ha_x : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt benchmarkAdjointX
      (-(vpDrift α u • benchmarkAdjointX u) - (vpDiffusionSq α σ u / (2 * σ u)) •
        (benchmarkAdjointX u).comp
          (fderiv ℝ (fun x' ↦ benchmarkNoiseNet θ_bm x' z_bm u) (x_bm u))) u := by
    intro u hu
    rw [hJx_eq u (x_bm u)]
    have hαu := hα_diff u hu; have hσu := hσ_diff u hu
    have hα0 := (hα_pos u hu).ne'; have hσ0 := (hσ_pos u hu).ne'
    have hratio := hasDerivAt_sigma_div_alpha hαu hσu hα0 hσ0
    have hinv_α : HasDerivAt (fun s ↦ 1 / α s) (-(vpDrift α u) * (1 / α u)) u := by
      rw [vpDrift_eq_deriv_div hαu hα0]
      convert (hasDerivAt_const u (1 : ℝ)).div hαu.hasDerivAt hα0 using 1
      dsimp only [α]; field_simp; ring
    have hinter : HasDerivAt (fun s ↦ benchmarkCovector1 - (σ s / α s) • benchmarkCovector0)
        (((σ u / α u) * deriv (halfLogSNR α σ) u) • benchmarkCovector0) u := by
      have hsmul : HasDerivAt (fun s ↦ (σ s / α s) • benchmarkCovector0)
          ((-(σ u / α u) * deriv (halfLogSNR α σ) u) • benchmarkCovector0) u :=
        hratio.smul_const benchmarkCovector0
      convert (hasDerivAt_const u benchmarkCovector1).sub hsmul using 1; ext v; simp
    have hprod : HasDerivAt benchmarkAdjointX
        ((1 / α u) • (((σ u / α u) * deriv (halfLogSNR α σ) u) • benchmarkCovector0) +
          (-(vpDrift α u) * (1 / α u)) •
            (benchmarkCovector1 - (σ u / α u) • benchmarkCovector0)) u :=
      (hinv_α.smul hinter).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert hprod using 1
    rw [hcomp_Jx u]
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα0 hσ0
    ext v; simp only [sub_apply, neg_apply, smul_apply, add_apply, smul_eq_mul, hax_app]
    dsimp only [α, σ] at hvp ⊢
    have hvp' : -(vpDiffusionSq (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) u /
        (2 * linearVPSigma (1 / 10) 20 u)) * (1 / linearVPAlpha (1 / 10) 20 u ^ 2) =
        1 / linearVPAlpha (1 / 10) 20 u * (linearVPSigma (1 / 10) 20 u /
          linearVPAlpha (1 / 10) 20 u * deriv (halfLogSNR (linearVPAlpha (1 / 10) 20)
            (linearVPSigma (1 / 10) 20)) u) := by rw [hvp]; field_simp
    change -(vpDrift (linearVPAlpha (1 / 10) 20) u *
        (1 / linearVPAlpha (1 / 10) 20 u * (benchmarkCovector1 v -
          linearVPSigma (1 / 10) 20 u / linearVPAlpha (1 / 10) 20 u *
            benchmarkCovector0 v))) -
        vpDiffusionSq (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) u /
          (2 * linearVPSigma (1 / 10) 20 u) *
          (1 / linearVPAlpha (1 / 10) 20 u ^ 2 * benchmarkCovector0 v) =
      1 / linearVPAlpha (1 / 10) 20 u * (linearVPSigma (1 / 10) 20 u /
          linearVPAlpha (1 / 10) 20 u * deriv (halfLogSNR (linearVPAlpha (1 / 10) 20)
            (linearVPSigma (1 / 10) 20)) u * benchmarkCovector0 v) +
        -vpDrift (linearVPAlpha (1 / 10) 20) u * (1 / linearVPAlpha (1 / 10) 20 u) *
          (benchmarkCovector1 v - linearVPSigma (1 / 10) 20 u /
            linearVPAlpha (1 / 10) 20 u * benchmarkCovector0 v)
    linarith [congrArg (· * benchmarkCovector0 v) hvp']
  have ha_z_base : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt benchmarkAdjointZ
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (benchmarkAdjointX u).comp (Jz u))) u := by
    intro u hu
    have hαu := hα_diff u hu; have hσu := hσ_diff u hu
    have hα0 := (hα_pos u hu).ne'; have hσ0 := (hσ_pos u hu).ne'
    have hratio := hasDerivAt_sigma_div_alpha hαu hσu hα0 hσ0
    have hterm1 : HasDerivAt (fun s ↦ -(σ s / α s) • benchmarkCovector1)
        ((-(-(σ u / α u) * deriv (halfLogSNR α σ) u)) • benchmarkCovector1) u := by
      have hneg : HasDerivAt (fun s ↦ -(σ s / α s))
          (-(-(σ u / α u) * deriv (halfLogSNR α σ) u)) u := hratio.neg
      simpa only [neg_smul] using hneg.smul_const benchmarkCovector1
    have hterm2 : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * (σ s / α s) ^ 2) • benchmarkCovector0)
        (((1 / 2 : ℝ) * (2 * (σ u / α u) ^ (2 - 1) *
          (-(σ u / α u) * deriv (halfLogSNR α σ) u))) • benchmarkCovector0) u :=
      ((hratio.pow 2).const_mul (1 / 2 : ℝ)).smul_const benchmarkCovector0
    have hsum : HasDerivAt benchmarkAdjointZ _ u := hterm1.add hterm2
    convert hsum using 1
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα0 hσ0
    ext v
    change -(vpDiffusionSq α σ u / (2 * σ u) *
        (1 / α u * (benchmarkCovector1 v - σ u / α u * benchmarkCovector0 v))) =
      -(-(σ u / α u) * deriv (halfLogSNR α σ) u) * benchmarkCovector1 v +
        1 / 2 * (2 * (σ u / α u) ^ (2 - 1) * (-(σ u / α u) * deriv (halfLogSNR α σ) u)) *
          benchmarkCovector0 v
    rw [← neg_mul, hvp]; ring
  have ha_z : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_z_bm
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (benchmarkAdjointX u).comp
          (fderiv ℝ (fun z' ↦ benchmarkNoiseNet θ_bm (x_bm u) z' u) z_bm))) u := fun u hu ↦ by
    rw [hJz_eq u z_bm]; exact (ha_z_base u hu).sub_const _
  have ha_θ : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_z_bm
      (-((vpDiffusionSq α σ u / (2 * σ u)) • (benchmarkAdjointX u).comp
          (fderiv ℝ (fun θ' ↦ benchmarkNoiseNet θ' (x_bm u) z_bm u) θ_bm))) u := fun u hu ↦ by
    rw [hJθ_eq u θ_bm]; exact (ha_z_base u hu).sub_const _
  have hVx_eq : logSNRScaledVJPX α t_lam benchmarkNoiseNet θ_bm x_bm z_bm benchmarkAdjointX =
      fun _ ↦ benchmarkCovector0 := by
    funext l; ext v
    rw [logSNRScaledVJPX_def, modelScaledVJPX_def, hJx_eq, scaledVJPX_def, hcomp_Jx]
    have hαl : α (t_lam l) ≠ 0 := (linearVPAlpha_pos (1 / 10) 20 (t_lam l)).ne'
    simp only [smul_apply, smul_eq_mul]; field_simp
  have hVz_eq : logSNRScaledVJPZ α t_lam benchmarkNoiseNet θ_bm x_bm z_bm benchmarkAdjointX =
      fun l ↦ benchmarkCovector1 - Real.exp (-l) • benchmarkCovector0 := by
    funext l; ext v
    rw [logSNRScaledVJPZ_def, modelScaledVJPZ_def, hJz_eq, scaledVJPZ_def]
    have hαl : α (t_lam l) ≠ 0 := (linearVPAlpha_pos (1 / 10) 20 (t_lam l)).ne'
    have hrat := sigma_div_alpha_invHalfLogSNR hβ l
    dsimp only [α, σ, t_lam] at hrat hαl ⊢
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      smul_eq_mul, Jz, ContinuousLinearMap.id_apply]
    change linearVPAlpha (1 / 10) 20 (linearVPInvHalfLogSNR (1 / 10) 20 l) *
        ((1 / linearVPAlpha (1 / 10) 20 (linearVPInvHalfLogSNR (1 / 10) 20 l)) *
          (benchmarkCovector1 v -
            (linearVPSigma (1 / 10) 20 (linearVPInvHalfLogSNR (1 / 10) 20 l) /
              linearVPAlpha (1 / 10) 20 (linearVPInvHalfLogSNR (1 / 10) 20 l)) *
            benchmarkCovector0 v)) =
      benchmarkCovector1 v - Real.exp (-l) * benchmarkCovector0 v
    rw [hrat]; field_simp
  have hVθ_eq :
      logSNRScaledVJPTheta α t_lam benchmarkNoiseNet θ_bm x_bm z_bm benchmarkAdjointX =
        fun l ↦ benchmarkCovector1 - Real.exp (-l) • benchmarkCovector0 := by
    funext l; ext v
    rw [logSNRScaledVJPTheta_def, modelScaledVJPTheta_def, hJθ_eq, scaledVJPTheta_def]
    simpa [logSNRScaledVJPZ_def, modelScaledVJPZ_def, hJz_eq, scaledVJPZ_def,
      scaledVJPTheta_def] using congrArg (· v) (congrFun hVz_eq l)
  have hVx_cd : ContDiff ℝ (⊤ : ℕ∞)
      (logSNRScaledVJPX α t_lam benchmarkNoiseNet θ_bm x_bm z_bm benchmarkAdjointX) := by
    rw [hVx_eq]; exact contDiff_const
  have hVz_cd : ContDiff ℝ (⊤ : ℕ∞)
      (logSNRScaledVJPZ α t_lam benchmarkNoiseNet θ_bm x_bm z_bm benchmarkAdjointX) := by
    rw [hVz_eq]; exact contDiff_const.sub (((contDiff_neg.exp)).smul contDiff_const)
  have hVθ_cd : ContDiff ℝ (⊤ : ℕ∞)
      (logSNRScaledVJPTheta α t_lam benchmarkNoiseNet θ_bm x_bm z_bm benchmarkAdjointX) := by
    rw [hVθ_eq]; exact contDiff_const.sub (((contDiff_neg.exp)).smul contDiff_const)
  have hVx_m : ∀ m : ℕ, (m : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦
    WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := adjointDEIS_converges_order_k (c := 1) 1 (Or.inl rfl) ht₀T
    hα_diff hσ_diff hα_pos hσ_pos hanti hlam'_cont ht_inv ht_cont hε_diff hJ_cont
    rfl (sub_self _) (sub_self _) ha_x ha_z ha_θ
    (fun m _ l _ ↦ (hVx_cd.differentiable_iteratedDeriv m (hVx_m m)) l)
    (fun m _ l _ ↦ (hVz_cd.differentiable_iteratedDeriv m (hVx_m m)) l)
    (fun m _ l _ ↦ (hVθ_cd.differentiable_iteratedDeriv m (hVx_m m)) l)
    (hVx_cd.continuous_iteratedDeriv 1 (by simp)).continuousOn
    (hVz_cd.continuous_iteratedDeriv 1 (by simp)).continuousOn
    (hVθ_cd.continuous_iteratedDeriv 1 (by simp)).continuousOn (fun h ↦ by cases h) (abs_nonneg _)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := adjointDEIS_converges_order_k 2 (Or.inr rfl) ht₀T
    hα_diff hσ_diff hα_pos hσ_pos hanti hlam'_cont ht_inv ht_cont hε_diff hJ_cont
    rfl (sub_self _) (sub_self _) ha_x ha_z ha_θ
    (fun m _ l _ ↦ (hVx_cd.differentiable_iteratedDeriv m (hVx_m m)) l)
    (fun m _ l _ ↦ (hVz_cd.differentiable_iteratedDeriv m (hVx_m m)) l)
    (fun m _ l _ ↦ (hVθ_cd.differentiable_iteratedDeriv m (hVx_m m)) l)
    (hVx_cd.continuous_iteratedDeriv 2 (by simp)).continuousOn
    (hVz_cd.continuous_iteratedDeriv 2 (by simp)).continuousOn
    (hVθ_cd.continuous_iteratedDeriv 2 (by simp)).continuousOn (fun _ ↦ one_pos) (abs_nonneg _)
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, fun {M} hM ↦ ?_⟩
  obtain ⟨ht0_eq, htM_eq, hmono, _, _, hgrid_le, hρ⟩ := uniformLogSNRGrid_props hM ht₀ ht₀T
  have hb1 := hC₁ hM (uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M) ht0_eq htM_eq hmono hgrid_le
    (fun h ↦ by cases h)
  have hb2 := hC₂ hM (uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M) ht0_eq htM_eq hmono hgrid_le
    (fun _ ↦ hρ)
  simp only [pow_one] at hb1
  exact ⟨ht0_eq, htM_eq, hmono, hgrid_le, hρ, hb1.1, hb1.2.1, hb1.2.2, hb2.1, hb2.2.1, hb2.2.2⟩

end Benchmark

end Papers.arxiv_2405_15020
