module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zander W. Blasingame, Chen Liu,
   "AdjointDEIS: Efficient Gradients for Diffusion Models", arXiv:2405.15020 (v3),
   https://arxiv.org/abs/2405.15020v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15020.VJPLipschitz

/-!
# First-Order Global Convergence of AdjointDEIS-1 and Counterexample

This module formalizes the first-order ($k = 1$) global truncation error bounds of
`AdjointDEIS-1` ($\mathcal{O}(h_{\max})$) across all three augmented adjoint components
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$,
for both exact forward trajectories and $\mathcal{O}(h_{\max})$-approximate forward states under
explicit joint Fréchet differentiability of $\boldsymbol{\epsilon}_\theta$ with respect to
$(\boldsymbol{x}, \boldsymbol{z}, \theta)$, together with the genuine counterexample refuting
the printed $\mathcal{O}(h_{\max}^2)$ convergence rate for $k = 1$.

## Main declarations

* `Papers.arxiv_2405_15020.adjointDEIS1_global_convergence_approx`: global
  $\mathcal{O}(h_{\max})$ convergence of `adjointDEIS1Run` across all three adjoint components
  with $\mathcal{O}(h_{\max})$ approximate forward state error.
* `Papers.arxiv_2405_15020.adjointDEIS1_global_convergence`: global $\mathcal{O}(h_{\max})$
  convergence of `adjointDEIS1Run` along exact forward trajectories.
* `Papers.arxiv_2405_15020.adjointDEIS1_not_order_two_counterexample`: genuine counterexample
  on the linear VP schedule $(\beta_0 = 1/10, \beta_1 = 20)$ refuting the printed
  $\mathcal{O}(h_{\max}^2)$ error exponent when $k = 1$.

## Source correspondence

* Section 2.2, Theorem 2.1 (`\label{thm:adjointDEIS_converges}`, lines 474–477):
  `adjointDEIS1_global_convergence`, `adjointDEIS1_not_order_two_counterexample`.
* Appendix C.1, Assumptions C.1–C.4 (`\label{assump:exist_derivs}`, lines 1185–1207): regularity,
  Lipschitz, and $M h_{\max} \le C_{\mathrm{grid}}$ binders in `adjointDEIS1_global_convergence`
  and `adjointDEIS1_global_convergence_approx`.
* Appendix C.3 (Eqs. C.4–C.7, lines 1234–1273): first-order global error propagation across all
  three adjoint components (`adjointDEIS1_global_convergence_approx`,
  `adjointDEIS1_global_convergence`).

## Formalization notes

* Section 2.2, Theorem 2.1 (`\label{thm:adjointDEIS_converges}`, line 476) writes
  $\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_M) - \boldsymbol{a}_{\boldsymbol{x}}(T) =
  \mathcal{O}(h_{\max}^2)$ for $k = 1, 2$ (and $\max_{1 \le j \le M}(\lambda_{t_i} -
  \lambda_{t_{i-1}})$ with unbound subscript $i$ and negative difference $\lambda_{t_j} -
  \lambda_{t_{j-1}} < 0$), whereas Appendix C.3 (line 1252) derives $\mathcal{O}(h_{\max})$ for
  $k = 1$. The $\mathcal{O}(h_{\max}^2)$ rate does not hold at $k = 1$
  (`adjointDEIS1_not_order_two_counterexample`) and is repaired here with $\mathcal{O}(h_{\max})$
  (`adjointDEIS1_global_convergence`).
-/

public section

namespace Papers.arxiv_2405_15020

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

section FirstOrderConvergence

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

private theorem covector_step_error_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a_x_tilde a_x_true : X →L[ℝ] ℝ} {curr_tilde curr_true next_tilde next_true R_w : W →L[ℝ] ℝ}
    {J_tilde J_true : W →L[ℝ] X}
    {αi coeff B_rat H hm C_δ L_tilde B_α B_ax E_J M₁ prev_bound : ℝ}
    (hαi_pos : 0 < αi) (hαi_le : αi ≤ B_α) (hBα_pos : 0 < B_α)
    (hax_le : ‖a_x_true‖ ≤ B_ax) (hBax_nn : 0 ≤ B_ax)
    (hBrat_nn : 0 ≤ B_rat) (hCδ_nn : 0 ≤ C_δ) (hhm_nn : 0 ≤ hm)
    (hδ : ‖αi • (a_x_tilde - a_x_true)‖ ≤ C_δ * hm)
    (hcoeff : |coeff| ≤ B_rat * Real.exp H * hm)
    (hprev : ‖curr_tilde - curr_true‖ ≤ prev_bound)
    (hnext : next_tilde = curr_tilde + coeff • (αi • (a_x_tilde.comp J_tilde)))
    (hex : next_true = curr_true + coeff • (αi • (a_x_true.comp J_true)) + R_w)
    (hJt : ‖J_tilde‖ ≤ L_tilde) (hJd : ‖J_tilde - J_true‖ ≤ E_J * hm)
    (hRw : ‖R_w‖ ≤ (B_rat * Real.exp H * (M₁ / 2)) * hm ^ 2) :
    ‖next_tilde - next_true‖ ≤
      prev_bound +
        (B_rat * Real.exp H * (L_tilde * C_δ + B_α * B_ax * E_J + M₁ / 2)) * hm ^ 2 := by
  have hV_split : αi • (a_x_tilde.comp J_tilde) - αi • (a_x_true.comp J_true) =
      (αi • (a_x_tilde - a_x_true)).comp J_tilde + αi • (a_x_true.comp (J_tilde - J_true)) :=
    ContinuousLinearMap.ext fun _ ↦ by simp; ring
  have hV_norm : ‖αi • (a_x_tilde.comp J_tilde) - αi • (a_x_true.comp J_true)‖ ≤
      (L_tilde * C_δ + B_α * B_ax * E_J) * hm := by
    rw [hV_split]
    have hp1 : ‖(αi • (a_x_tilde - a_x_true)).comp J_tilde‖ ≤ L_tilde * (C_δ * hm) :=
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hδ hJt (norm_nonneg _) (mul_nonneg hCδ_nn hhm_nn))).trans_eq (mul_comm _ _)
    have hp2 : ‖αi • (a_x_true.comp (J_tilde - J_true))‖ ≤ B_α * B_ax * E_J * hm := by
      rw [norm_smul, Real.norm_of_nonneg hαi_pos.le]
      exact ((mul_le_mul hαi_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          hBα_pos.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hax_le hJd (norm_nonneg _) hBax_nn)
          hBα_pos.le)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have hsub_eq : next_tilde - next_true =
      (curr_tilde - curr_true) +
        coeff • (αi • (a_x_tilde.comp J_tilde) - αi • (a_x_true.comp J_true)) - R_w := by
    rw [hnext, hex, smul_sub]; abel
  rw [hsub_eq]
  calc ‖(curr_tilde - curr_true) +
        coeff • (αi • (a_x_tilde.comp J_tilde) - αi • (a_x_true.comp J_true)) - R_w‖
      ≤ ‖curr_tilde - curr_true‖ +
          ‖coeff • (αi • (a_x_tilde.comp J_tilde) - αi • (a_x_true.comp J_true))‖ + ‖R_w‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ prev_bound +
          (B_rat * Real.exp H * hm) * ((L_tilde * C_δ + B_α * B_ax * E_J) * hm) +
          (B_rat * Real.exp H * (M₁ / 2)) * hm ^ 2 := by
        refine add_le_add (add_le_add hprev ?_) hRw
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hcoeff hV_norm (norm_nonneg _) (by positivity)
    _ = prev_bound +
          (B_rat * Real.exp H * (L_tilde * C_δ + B_α * B_ax * E_J + M₁ / 2)) * hm ^ 2 := by ring

private theorem covector_deis1_global_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : ℕ} (hM : 1 ≤ M) {α σ t_lam : ℝ → ℝ} {a_x : ℝ → X →L[ℝ] ℝ}
    {a_w : ℝ → W →L[ℝ] ℝ} {Jw_tilde : Fin (M + 1) → W →L[ℝ] X} {Jw : ℝ → W →L[ℝ] X}
    {V_w : ℝ → W →L[ℝ] ℝ} {t : Fin (M + 1) → ℝ}
    {run_x : Fin (M + 1) → X →L[ℝ] ℝ} {run_w : Fin (M + 1) → W →L[ℝ] ℝ}
    {t₀ T B_α B_rat B_ax L_tilde E_J M₁ C_δ C_grid : ℝ}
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
    (hVw_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T), DifferentiableAt ℝ V_w l)
    (hVw'_cont : ContinuousOn (deriv V_w) (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hM₁ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T), ‖deriv V_w l‖ ≤ M₁)
    (hBα_pos : 0 < B_α) (hBrat_pos : 0 < B_rat) (hBax_nn : 0 ≤ B_ax) (hM₁_nn : 0 ≤ M₁)
    (hLtilde_nn : 0 ≤ L_tilde) (hEJ_nn : 0 ≤ E_J) (hCδ_nn : 0 ≤ C_δ)
    (hα_le : ∀ u ∈ Icc t₀ T, α u ≤ B_α) (hrat_le : ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat)
    (hax_le : ∀ u ∈ Icc t₀ T, ‖a_x u‖ ≤ B_ax)
    (hrun0 : run_w 0 = 0)
    (hrun_step : ∀ i : Fin M, run_w i.succ = run_w i.castSucc +
      ((σ (t i.succ) / α (t i.succ)) * (Real.exp (hStep α σ t i) - 1)) •
        (α (t i.castSucc) • (run_x i.castSucc).comp (Jw_tilde i.castSucc)))
    (hJt_le : ∀ k : Fin (M + 1), ‖Jw_tilde k‖ ≤ L_tilde)
    (hJd_le : ∀ k : Fin (M + 1), ‖Jw_tilde k - Jw (t k)‖ ≤ E_J * hMax hM α σ t)
    (hδ_le : ∀ k : Fin (M + 1),
      ‖α (t k) • (run_x k - a_x (t k))‖ ≤ C_δ * hMax hM α σ t)
    (hgrid : (M : ℝ) * hMax hM α σ t ≤ C_grid) :
    let H := |halfLogSNR α σ T - halfLogSNR α σ t₀|
    ‖run_w (Fin.last M) - a_w T‖ ≤
      (B_rat * Real.exp H * (L_tilde * C_δ + B_α * B_ax * E_J + M₁ / 2) * C_grid) *
        hMax hM α σ t := by
  intro H
  set hm := hMax hM α σ t
  have hhm_nn : 0 ≤ hm := hMax_nonneg hM α σ t
  have hhm_H : hm ≤ H := hMax_le_total_variation hM ht0 htM hmono hlam_anti
  let C_step := B_rat * Real.exp H * (L_tilde * C_δ + B_α * B_ax * E_J + M₁ / 2)
  have hind : ∀ m (hm_le : m ≤ M),
      ‖run_w ⟨m, Nat.lt_succ_of_le hm_le⟩ - a_w (t ⟨m, Nat.lt_succ_of_le hm_le⟩)‖ ≤
        (m : ℝ) * (C_step * hm ^ 2) := by
    intro m hm_le
    have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc t₀ T := fun k ↦
      ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
    induction m with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hm_le⟩ : Fin (M + 1)) = 0 := rfl
      simp [h0, hrun0, ht0, ha_w0]
    | succ m ih =>
      have hm_lt : m < M := Nat.lt_of_succ_le hm_le
      let i : Fin M := ⟨m, hm_lt⟩
      have hti := ht_mem i.castSucc; have hts := ht_mem i.succ
      have hsub_t : uIcc (t i.castSucc) (t i.succ) ⊆ Icc t₀ T := by
        rw [uIcc_of_le (hmono i.castSucc_lt_succ).le]; exact Icc_subset_Icc hti.1 hts.2
      have hsub_lam : uIcc (halfLogSNR α σ (t i.castSucc)) (halfLogSNR α σ (t i.succ)) ⊆
          uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) :=
        uIcc_subset_uIcc (halfLogSNR_mem_uIcc ht₀T hlam_anti hti)
          (halfLogSNR_mem_uIcc ht₀T hlam_anti hts)
      have hmap_sub : halfLogSNR α σ '' uIcc (t i.castSucc) (t i.succ) ⊆
          uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T) := by
        rintro _ ⟨u, hu, rfl⟩; exact halfLogSNR_mem_uIcc ht₀T hlam_anti (hsub_t hu)
      set hi := hStep α σ t i
      have hhi_le : |hi| ≤ hm := abs_hStep_le_hMax hM α σ t i
      have hhi_H : |hi| ≤ H := hhi_le.trans hhm_H
      obtain ⟨R_w, hRw_eq, hRw_norm⟩ := adjoint_z_exact_logSNR_taylor (V_z := V_w) (M_k := M₁) 1
        (fun u hu ↦ hα u (hsub_t hu)) (fun u hu ↦ hσ u (hsub_t hu))
        (fun u hu ↦ hα_pos u (hsub_t hu)) (fun u hu ↦ hσ_pos u (hsub_t hu))
        (hlam'_cont.mono hsub_t) (fun u hu ↦ ht_inv u (hsub_t hu))
        (ht_cont.mono hmap_sub) (hax_cont.mono hsub_t) (hJw_cont.mono hsub_t)
        (fun u hu ↦ ha_w u (hsub_t hu)) (fun l _ ↦ hVw_eq l)
        (fun m' hm' l hl ↦ by
          obtain rfl := Nat.lt_one_iff.mp hm'; simpa using hVw_diff l (hsub_lam hl))
        (by simpa [iteratedDeriv_one] using hVw'_cont.mono hsub_lam)
        (fun l hl ↦ by simpa [iteratedDeriv_one] using hM₁ l (hsub_lam hl))
      have hVw_ti : V_w (halfLogSNR α σ (t i.castSucc)) =
          α (t i.castSucc) • ((a_x (t i.castSucc)).comp (Jw (t i.castSucc))) := by
        rw [hVw_eq, scaledVJPZ_def, ht_inv _ hti]
      have hexpm1_le : |Real.exp hi - 1| ≤ Real.exp H * hm :=
        (abs_expm1_le_exp_mul_abs hi).trans
          (mul_le_mul (Real.exp_le_exp.mpr hhi_H) hhi_le (abs_nonneg _) (Real.exp_pos _).le)
      have hcoeff_le : |(σ (t i.succ) / α (t i.succ)) * (Real.exp hi - 1)| ≤
          B_rat * Real.exp H * hm := by
        rw [abs_mul, abs_of_nonneg (div_pos (hσ_pos _ hts) (hα_pos _ hts)).le]
        exact (mul_le_mul (hrat_le _ hts) hexpm1_le (abs_nonneg _) hBrat_pos.le).trans_eq
          (by ring)
      have hhi_eq : hi = halfLogSNR α σ (t i.succ) - halfLogSNR α σ (t i.castSucc) :=
        hStep_def α σ t i
      have hRw_le : ‖R_w‖ ≤ (B_rat * Real.exp H * (M₁ / 2)) * hm ^ 2 := by
        rw [← hhi_eq] at hRw_norm
        have h1 : ‖R_w‖ ≤ ((σ (t i.succ) / α (t i.succ)) * Real.exp |hi| * M₁ / 2) * hi ^ 2 := by
          simpa [show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] using hRw_norm
        refine h1.trans ?_
        have hpow : hi ^ 2 ≤ hm ^ 2 := by
          rw [← sq_abs hi]; exact pow_le_pow_left₀ (abs_nonneg _) hhi_le 2
        have hp : (σ (t i.succ) / α (t i.succ)) * Real.exp |hi| * M₁ / 2 ≤
            B_rat * Real.exp H * (M₁ / 2) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hrat_le _ hts) (Real.exp_le_exp.mpr hhi_H) (Real.exp_pos _).le
              hBrat_pos.le) (by positivity)
        exact mul_le_mul hp hpow (sq_nonneg _) (by positivity)
      have hstep_rw : a_w (t i.succ) = a_w (t i.castSucc) +
          ((σ (t i.succ) / α (t i.succ)) * (Real.exp hi - 1)) •
            V_w (halfLogSNR α σ (t i.castSucc)) + R_w := by
        rw [hRw_eq, ← hhi_eq]
        simp only [Finset.sum_range_one, zero_add, pow_one, iteratedDeriv_zero, mul_assoc,
          mul_phiSeries_one_real]
      have hi_succ : i.succ = ⟨m + 1, Nat.lt_succ_of_le hm_le⟩ := rfl
      rw [← hi_succ, show (m + 1 : ℕ) = (m : ℝ) + 1 by push_cast; rfl]
      exact (covector_step_error_le (hα_pos _ hti) (hα_le _ hti) hBα_pos (hax_le _ hti) hBax_nn
        hBrat_pos.le hCδ_nn hhm_nn (hδ_le i.castSucc) hcoeff_le (ih hm_lt.le) (hrun_step i)
        (by rw [hstep_rw, hVw_ti]; rfl)
        (hJt_le i.castSucc) (hJd_le i.castSucc) hRw_le).trans_eq
        (by dsimp [C_step]; ring)
  have hM_le := hind M le_rfl
  have hlast : (⟨M, Nat.lt_succ_of_le le_rfl⟩ : Fin (M + 1)) = Fin.last M := rfl
  rw [hlast, htM] at hM_le
  refine hM_le.trans ?_
  calc (M : ℝ) * (C_step * hm ^ 2) = C_step * ((M : ℝ) * hm) * hm := by ring
    _ ≤ C_step * C_grid * hm :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrid (by positivity)) hhm_nn

private theorem state_deis1_step_le {M : ℕ} (hM : 1 ≤ M)
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {t₀ T B_α B_rat B_ax L_ε L_tilde E_J M₁ hm H : ℝ}
    {t : Fin (M + 1) → ℝ} {x_tilde : Fin (M + 1) → X}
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
    (hVx_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPX α t_lam ε θ x z a_x) l)
    (hVx'_cont : ContinuousOn (deriv (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hBα_pos : 0 < B_α) (hBrat_pos : 0 < B_rat) (hBax_nn : 0 ≤ B_ax)
    (hEJ_nn : 0 ≤ E_J) (hM₁_nn : 0 ≤ M₁)
    (hhm_nn : 0 ≤ hm) (hhm_eq : hm = hMax hM α σ t)
    (hH_eq : H = |halfLogSNR α σ T - halfLogSNR α σ t₀|)
    (hα_le : ∀ u ∈ Icc t₀ T, α u ≤ B_α) (hrat_le : ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat)
    (hax_le : ∀ u ∈ Icc t₀ T, ‖a_x u‖ ≤ B_ax)
    (hL_ε : ∀ u ∈ Icc t₀ T, ‖fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)‖ ≤ L_ε)
    (hM₁ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      ‖deriv (logSNRScaledVJPX α t_lam ε θ x z a_x) l‖ ≤ M₁)
    (hLtilde_eq : L_tilde = L_ε + E_J * H)
    (hJ_err : ∀ k : Fin (M + 1),
      ‖fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x_tilde k) -
        fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x (t k))‖ ≤ E_J * hm)
    (hrun_succ : ∀ i : Fin M,
      (run i.succ).1 = (α (t i.castSucc) / α (t i.succ)) • (run i.castSucc).1 +
        ((σ (t i.succ) / α (t i.succ) ^ 2) * (Real.exp (hStep α σ t i) - 1)) •
          scaledVJPX (α (t i.castSucc)) (run i.castSucc).1
            (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x_tilde i.castSucc)))
    (i : Fin M) :
    ‖α (t i.succ) • ((run i.succ).1 - a_x (t i.succ))‖ ≤
      (1 + (B_rat * Real.exp H * B_α * L_tilde) * hm) *
        ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))‖ +
        (B_rat * Real.exp H * (B_α ^ 2 * B_ax * E_J + M₁ / 2)) * hm ^ 2 := by
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc t₀ T := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
  have hti := ht_mem i.castSucc; have hts := ht_mem i.succ
  have hαi := hα_pos (t i.castSucc) hti; have hαs := hα_pos (t i.succ) hts
  have hsub_t : uIcc (t i.castSucc) (t i.succ) ⊆ Icc t₀ T := by
    rw [uIcc_of_le (hmono i.castSucc_lt_succ).le]; exact Icc_subset_Icc hti.1 hts.2
  have hhm_H : hm ≤ H := by
    rw [hhm_eq, hH_eq]; exact hMax_le_total_variation hM ht0 htM hmono hlam_anti
  set hi := hStep α σ t i
  have hhi_le : |hi| ≤ hm := by rw [hhm_eq]; exact abs_hStep_le_hMax hM α σ t i
  have hhi_H : |hi| ≤ H := hhi_le.trans hhm_H
  let V_x := logSNRScaledVJPX α t_lam ε θ x z a_x
  obtain ⟨R_x, hRx_eq, hRx_norm⟩ := adjoint_x_taylor_on_sub 1 ht₀T hsub_t hα hσ hα_pos hσ_pos
    hlam_anti hlam'_cont ht_inv ht_cont hJx_cont ha_x
    (fun m' hm' l hl ↦ by obtain rfl := Nat.lt_one_iff.mp hm'; simpa using hVx_diff l hl)
    (by simpa [iteratedDeriv_one] using hVx'_cont)
    (fun l hl ↦ by simpa [iteratedDeriv_one] using hM₁ l hl)
  have hRx_norm' : ‖R_x‖ ≤ ((σ (t i.succ) / α (t i.succ) ^ 2) * Real.exp |hi| * M₁ / 2) *
      |hi| ^ 2 := by
    simpa [show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num, hi, hStep_def] using hRx_norm
  have hV_ti : V_x (halfLogSNR α σ (t i.castSucc)) = scaledVJPX (α (t i.castSucc))
      (a_x (t i.castSucc)) (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x (t i.castSucc))) := by
    dsimp only [V_x]; rw [logSNRScaledVJPX_def, modelScaledVJPX_def, ht_inv _ hti]
  have hexact_step : a_x (t i.succ) = (α (t i.castSucc) / α (t i.succ)) • a_x (t i.castSucc) +
      ((σ (t i.succ) / α (t i.succ) ^ 2) * (Real.exp hi - 1)) •
        scaledVJPX (α (t i.castSucc)) (a_x (t i.castSucc))
          (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x (t i.castSucc))) + R_x := by
    rw [hRx_eq]; congr 1; congr 1
    simp only [Finset.sum_range_one, zero_add, pow_one, iteratedDeriv_zero,
      mul_assoc, mul_phiSeries_one_real, smul_smul]
    change ((1 / α (t i.succ) * (σ (t i.succ) / α (t i.succ) *
        (Real.exp (halfLogSNR α σ (t i.succ) - halfLogSNR α σ (t i.castSucc)) - 1))) •
        V_x (halfLogSNR α σ (t i.castSucc))) = _
    rw [hV_ti, ← hStep_def α σ t i]; dsimp only [hi]; congr 1; field_simp
  let V_tilde := scaledVJPX (α (t i.castSucc)) (run i.castSucc).1
    (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x_tilde i.castSucc))
  let V_true := scaledVJPX (α (t i.castSucc)) (a_x (t i.castSucc))
    (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x (t i.castSucc)))
  have hdiff_eq : α (t i.succ) • ((run i.succ).1 - a_x (t i.succ)) =
      α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc)) +
        ((σ (t i.succ) / α (t i.succ)) * (Real.exp hi - 1)) • (V_tilde - V_true) -
        α (t i.succ) • R_x := by
    rw [hrun_succ i, hexact_step]; ext v
    simp only [V_tilde, V_true, add_apply, sub_apply, smul_apply, smul_eq_mul]
    have hne : α (t i.succ) ≠ 0 := hαs.ne'; field_simp; ring
  let J_tilde := fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x_tilde i.castSucc)
  let J_true := fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x (t i.castSucc))
  have hJtilde_le : ‖J_tilde‖ ≤ L_tilde := by
    have he := mul_le_mul_of_nonneg_left hhm_H hEJ_nn
    rw [hLtilde_eq]
    exact (norm_le_insert' _ _).trans ((add_le_add (hL_ε _ hti) (hJ_err i.castSucc)).trans
      (add_le_add le_rfl he))
  have hV_diff_norm : ‖V_tilde - V_true‖ ≤
      B_α * L_tilde * ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))‖ +
        B_α ^ 2 * B_ax * E_J * hm := by
    have hsplit_V : V_tilde - V_true =
        α (t i.castSucc) • ((α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))).comp
          J_tilde) + (α (t i.castSucc) ^ 2) • ((a_x (t i.castSucc)).comp (J_tilde - J_true)) :=
      ContinuousLinearMap.ext fun _ ↦ by
        simp [V_tilde, V_true, J_tilde, J_true, scaledVJPX_apply, sq]; ring
    rw [hsplit_V]
    have hp1 : ‖α (t i.castSucc) •
          ((α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))).comp J_tilde)‖ ≤
        B_α * L_tilde * ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))‖ := by
      rw [norm_smul, Real.norm_of_nonneg hαi.le]
      exact ((mul_le_mul (hα_le _ hti) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          hBα_pos.le).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJtilde_le (norm_nonneg _)) hBα_pos.le)).trans_eq (by ring)
    have hp2 : ‖(α (t i.castSucc) ^ 2) • ((a_x (t i.castSucc)).comp (J_tilde - J_true))‖ ≤
        B_α ^ 2 * B_ax * E_J * hm := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact ((mul_le_mul (pow_le_pow_left₀ hαi.le (hα_le _ hti) 2)
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (hax_le _ hti) (hJ_err i.castSucc) (norm_nonneg _) hBax_nn)
          (sq_nonneg _))).trans_eq (by ring)
    exact (norm_add_le _ _).trans (add_le_add hp1 hp2)
  have hexpm1_le : |Real.exp hi - 1| ≤ Real.exp H * hm :=
    (abs_expm1_le_exp_mul_abs hi).trans
      (mul_le_mul (Real.exp_le_exp.mpr hhi_H) hhi_le (abs_nonneg _) (Real.exp_pos _).le)
  have hRx_scaled : ‖α (t i.succ) • R_x‖ ≤ (B_rat * Real.exp H * (M₁ / 2)) * hm ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hαs.le]
    have h1 := mul_le_mul_of_nonneg_left hRx_norm' hαs.le
    have hne : α (t i.succ) ≠ 0 := hαs.ne'
    rw [show α (t i.succ) *
        (((σ (t i.succ) / α (t i.succ) ^ 2) * Real.exp |hi| * M₁ / 2) * |hi| ^ 2) =
        (σ (t i.succ) / α (t i.succ)) * Real.exp |hi| * (M₁ / 2) * |hi| ^ 2 by field_simp] at h1
    exact h1.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (hrat_le _ hts) (Real.exp_le_exp.mpr hhi_H) (Real.exp_pos _).le hBrat_pos.le)
        (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) hhi_le 2) (sq_nonneg _) (by positivity))
  have hcoeff_le : |(σ (t i.succ) / α (t i.succ)) * (Real.exp hi - 1)| ≤
      B_rat * Real.exp H * hm := by
    rw [abs_mul, abs_of_nonneg (div_pos (hσ_pos _ hts) hαs).le]
    exact (mul_le_mul (hrat_le _ hts) hexpm1_le (abs_nonneg _) hBrat_pos.le).trans_eq (by ring)
  rw [hdiff_eq]
  calc ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc)) +
          ((σ (t i.succ) / α (t i.succ)) * (Real.exp hi - 1)) • (V_tilde - V_true) -
          α (t i.succ) • R_x‖
      ≤ ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))‖ +
          ‖((σ (t i.succ) / α (t i.succ)) * (Real.exp hi - 1)) • (V_tilde - V_true)‖ +
          ‖α (t i.succ) • R_x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))‖ +
          (B_rat * Real.exp H * hm) *
            (B_α * L_tilde * ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))‖ +
              B_α ^ 2 * B_ax * E_J * hm) +
          (B_rat * Real.exp H * (M₁ / 2)) * hm ^ 2 := by
        refine add_le_add (add_le_add le_rfl ?_) hRx_scaled
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hcoeff_le hV_diff_norm (norm_nonneg _) (by positivity)
    _ = (1 + (B_rat * Real.exp H * B_α * L_tilde) * hm) *
          ‖α (t i.castSucc) • ((run i.castSucc).1 - a_x (t i.castSucc))‖ +
        (B_rat * Real.exp H * (B_α ^ 2 * B_ax * E_J + M₁ / 2)) * hm ^ 2 := by ring

private theorem state_deis1_global_le {M : ℕ} (hM : 1 ≤ M)
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_x0 : X →L[ℝ] ℝ}
    {t₀ T B_α B_rat B_ax L_ε E_J M₁ C_grid : ℝ}
    {t : Fin (M + 1) → ℝ} {x_tilde : Fin (M + 1) → X}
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
    (hVx_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPX α t_lam ε θ x z a_x) l)
    (hVx'_cont : ContinuousOn (deriv (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hBα_pos : 0 < B_α) (hBrat_pos : 0 < B_rat) (hBax_nn : 0 ≤ B_ax)
    (hLε_nn : 0 ≤ L_ε) (hEJ_nn : 0 ≤ E_J) (hM₁_nn : 0 ≤ M₁)
    (hα_le : ∀ u ∈ Icc t₀ T, α u ≤ B_α) (hrat_le : ∀ u ∈ Icc t₀ T, σ u / α u ≤ B_rat)
    (hax_le : ∀ u ∈ Icc t₀ T, ‖a_x u‖ ≤ B_ax)
    (hL_ε : ∀ u ∈ Icc t₀ T, ‖fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)‖ ≤ L_ε)
    (hM₁ : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      ‖deriv (logSNRScaledVJPX α t_lam ε θ x z a_x) l‖ ≤ M₁)
    (hJ_err : ∀ k : Fin (M + 1),
      ‖fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x_tilde k) -
        fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x (t k))‖ ≤ E_J * hMax hM α σ t)
    (hrun0 : (run 0).1 = a_x0)
    (hrun_succ : ∀ i : Fin M,
      (run i.succ).1 = (α (t i.castSucc) / α (t i.succ)) • (run i.castSucc).1 +
        ((σ (t i.succ) / α (t i.succ) ^ 2) * (Real.exp (hStep α σ t i) - 1)) •
          scaledVJPX (α (t i.castSucc)) (run i.castSucc).1
            (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x_tilde i.castSucc)))
    (hgrid : (M : ℝ) * hMax hM α σ t ≤ C_grid) :
    let H := |halfLogSNR α σ T - halfLogSNR α σ t₀|
    let K₁ := B_rat * Real.exp H * B_α * (L_ε + E_J * H)
    let K₂ := B_rat * Real.exp H * (B_α ^ 2 * B_ax * E_J + M₁ / 2)
    let C_δ := Real.exp (K₁ * C_grid) * (K₂ * C_grid)
    ∀ k : Fin (M + 1), ‖α (t k) • ((run k).1 - a_x (t k))‖ ≤ C_δ * hMax hM α σ t := by
  intro H K₁ K₂ C_δ
  set hm := hMax hM α σ t
  set L_tilde := L_ε + E_J * H
  have hhm_nn : 0 ≤ hm := hMax_nonneg hM α σ t
  have hH_nn : 0 ≤ H := abs_nonneg _
  have hLtilde_nn : 0 ≤ L_tilde := by positivity
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  let δ : ℕ → ℝ := fun m ↦
    if hm_le : m ≤ M then
      ‖α (t ⟨m, Nat.lt_succ_of_le hm_le⟩) •
        ((run ⟨m, Nat.lt_succ_of_le hm_le⟩).1 - a_x (t ⟨m, Nat.lt_succ_of_le hm_le⟩))‖
    else 0
  have hδ_nn : ∀ m ≤ M, 0 ≤ δ m := fun m hm_le ↦ by
    dsimp only [δ]; rw [dite_eq_left hm_le]; exact norm_nonneg _
  have hδ_zero : δ 0 ≤ 0 := by
    have h0 : δ 0 = 0 := by
      dsimp only [δ]; rw [dite_eq_left (Nat.zero_le M)]
      have hz0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le M)⟩ : Fin (M + 1)) = 0 := rfl
      rw [hz0, hrun0, ht0, ha_x0_eq, sub_self, smul_zero, norm_zero]
    exact h0.le
  have hδ_step : ∀ m < M, δ (m + 1) ≤ (1 + K₁ * hm) * δ m + K₂ * hm ^ 2 := fun m hm_lt ↦ by
    let i : Fin M := ⟨m, hm_lt⟩
    dsimp only [δ]
    rw [dite_eq_left hm_lt.le, dite_eq_left (Nat.succ_le_of_lt hm_lt)]
    exact state_deis1_step_le hM ht₀T ht0 htM hmono hα hσ hα_pos hσ_pos hlam_anti hlam'_cont
      ht_inv ht_cont hJx_cont ha_x hVx_diff hVx'_cont hBα_pos hBrat_pos hBax_nn hEJ_nn
      hM₁_nn hhm_nn rfl rfl hα_le hrat_le hax_le hL_ε hM₁ rfl hJ_err hrun_succ i
  intro k
  have hk_le : k.1 ≤ M := Fin.is_le k
  have hgr := discrete_gronwall_le (mul_nonneg hK₁_nn hhm_nn)
    (mul_nonneg hK₂_nn (sq_nonneg hm)) hδ_nn hδ_zero hδ_step k.1 hk_le
  have hm_grid : (k.1 : ℝ) * hm ≤ C_grid :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hhm_nn).trans hgrid
  have hexp_le : Real.exp ((k.1 : ℝ) * (K₁ * hm)) ≤ Real.exp (K₁ * C_grid) :=
    Real.exp_le_exp.mpr ((by ring : (k.1 : ℝ) * (K₁ * hm) = K₁ * ((k.1 : ℝ) * hm)).trans_le
      (mul_le_mul_of_nonneg_left hm_grid hK₁_nn))
  have hlin_le : (0 : ℝ) + (k.1 : ℝ) * (K₂ * hm ^ 2) ≤ K₂ * C_grid * hm := by
    rw [zero_add]
    exact ((by ring : (k.1 : ℝ) * (K₂ * hm ^ 2) = K₂ * ((k.1 : ℝ) * hm) * hm)).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_grid hK₂_nn) hhm_nn)
  have h1 : δ k.1 ≤ C_δ * hm := by
    refine (hgr.trans
      (mul_le_mul hexp_le hlin_le (by positivity) (Real.exp_pos _).le)).trans_eq ?_
    dsimp only [C_δ]; ring
  dsimp only [δ] at h1; rw [dite_eq_left hk_le] at h1
  exact h1

private def jointInX : X →L[ℝ] X × Z × Θ := ContinuousLinearMap.inl ℝ X (Z × Θ)

private def jointInZ : Z →L[ℝ] X × Z × Θ :=
  (ContinuousLinearMap.inr ℝ X (Z × Θ)).comp (ContinuousLinearMap.inl ℝ Z Θ)

private def jointInTheta : Θ →L[ℝ] X × Z × Θ :=
  (ContinuousLinearMap.inr ℝ X (Z × Θ)).comp (ContinuousLinearMap.inr ℝ Z Θ)

private lemma jointIn_opNorm_le :
    ‖(jointInX : X →L[ℝ] X × Z × Θ)‖ ≤ 1 ∧
    ‖(jointInZ : Z →L[ℝ] X × Z × Θ)‖ ≤ 1 ∧
    ‖(jointInTheta : Θ →L[ℝ] X × Z × Θ)‖ ≤ 1 :=
  ⟨(jointInX : X →L[ℝ] X × Z × Θ).opNorm_le_bound zero_le_one fun v ↦ by
      change ‖(v, ((0 : Z), (0 : Θ)))‖ ≤ 1 * ‖v‖
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_self,
        max_eq_left (norm_nonneg v), one_mul],
   (jointInZ : Z →L[ℝ] X × Z × Θ).opNorm_le_bound zero_le_one fun v ↦ by
      change ‖((0 : X), (v, (0 : Θ)))‖ ≤ 1 * ‖v‖
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_left (norm_nonneg v),
        max_eq_right (norm_nonneg v), one_mul],
   (jointInTheta : Θ →L[ℝ] X × Z × Θ).opNorm_le_bound zero_le_one fun v ↦ by
      change ‖((0 : X), ((0 : Z), v))‖ ≤ 1 * ‖v‖
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_right (norm_nonneg v),
        max_eq_right (norm_nonneg v), one_mul]⟩

private lemma jointIn_sub_comp_le {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J₁ J₂ : E →L[ℝ] X} {A₁ A₂ : W →L[ℝ] X} {ι : W →L[ℝ] E} {r : ℝ}
    (h₁ : A₁ = J₁.comp ι) (h₂ : A₂ = J₂.comp ι)
    (hJ : ‖J₁ - J₂‖ ≤ r) (hι : ‖ι‖ ≤ 1) (hr : 0 ≤ r) :
    ‖A₁ - A₂‖ ≤ r := by
  rw [h₁, h₂, ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hJ hι (norm_nonneg _) hr).trans_eq (mul_one _))

/-- Partial Fréchet derivatives of $\boldsymbol{\epsilon}_\theta$ with respect to $\boldsymbol{x}$,
$\boldsymbol{z}$, and $\theta$ expressed via composition of the joint derivative with the canonical
coordinate embeddings into $X \times Z \times \Theta$. -/
theorem partial_fderivs_of_joint_differentiableAt
    {ε : Θ → X → Z → ℝ → X} {θ : Θ} {x' : X} {z : Z} {u : ℝ}
    (hdiff : DifferentiableAt ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x', z, θ)) :
    let J := fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x', z, θ)
    fderiv ℝ (fun y ↦ ε θ y z u) x' = J.comp (ContinuousLinearMap.inl ℝ X (Z × Θ)) ∧
    fderiv ℝ (fun z' ↦ ε θ x' z' u) z =
      J.comp ((ContinuousLinearMap.inr ℝ X (Z × Θ)).comp (ContinuousLinearMap.inl ℝ Z Θ)) ∧
    fderiv ℝ (fun θ' ↦ ε θ' x' z u) θ =
      J.comp ((ContinuousLinearMap.inr ℝ X (Z × Θ)).comp (ContinuousLinearMap.inr ℝ Z Θ)) := by
  intro J
  have hd := hdiff.hasFDerivAt
  have hX : HasFDerivAt (fun y : X ↦ (y, z, θ)) (jointInX : X →L[ℝ] X × Z × Θ) x' := by
    simpa [jointInX] using
      (ContinuousLinearMap.hasFDerivAt (jointInX : X →L[ℝ] X × Z × Θ)).add_const ((0 : X), z, θ)
  have hZ : HasFDerivAt (fun z' : Z ↦ (x', z', θ)) (jointInZ : Z →L[ℝ] X × Z × Θ) z := by
    simpa [jointInZ] using
      (ContinuousLinearMap.hasFDerivAt (jointInZ : Z →L[ℝ] X × Z × Θ)).add_const (x', (0 : Z), θ)
  have hΘ : HasFDerivAt (fun θ' : Θ ↦ (x', z, θ')) (jointInTheta : Θ →L[ℝ] X × Z × Θ) θ := by
    simpa [jointInTheta] using
      (ContinuousLinearMap.hasFDerivAt (jointInTheta : Θ →L[ℝ] X × Z × Θ)).add_const
        (x', z, (0 : Θ))
  refine ⟨?_, ?_, ?_⟩
  · exact (HasFDerivAt.comp (f := fun y : X ↦ (y, z, θ)) x' hd hX).fderiv
  · exact (HasFDerivAt.comp (f := fun z' : Z ↦ (x', z', θ)) z hd hZ).fderiv
  · exact (HasFDerivAt.comp (f := fun θ' : Θ ↦ (x', z, θ')) θ hd hΘ).fderiv

/-- Continuity of the three partial Fréchet derivatives along $(\boldsymbol{x}(u), \boldsymbol{z},
\theta)$ derived from joint Fréchet differentiability and continuity of the joint Jacobian. -/
theorem partial_fderivs_continuousOn_of_joint
    {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ} {s : Set ℝ}
    (hε_diff : ∀ u ∈ s,
      DifferentiableAt ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x u, z, θ))
    (hJ_cont : ContinuousOn
      (fun u ↦ fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x u, z, θ)) s) :
    ContinuousOn (fun u ↦ fderiv ℝ (fun x' ↦ ε θ x' z u) (x u)) s ∧
    ContinuousOn (fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z) s ∧
    ContinuousOn (fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ) s :=
  ⟨((ContinuousLinearMap.precomp X (jointInX : X →L[ℝ] X × Z × Θ)).continuous.comp_continuousOn
      hJ_cont).congr fun u hu ↦ (partial_fderivs_of_joint_differentiableAt (hε_diff u hu)).1,
   ((ContinuousLinearMap.precomp X (jointInZ : Z →L[ℝ] X × Z × Θ)).continuous.comp_continuousOn
      hJ_cont).congr fun u hu ↦ (partial_fderivs_of_joint_differentiableAt (hε_diff u hu)).2.1,
   ((ContinuousLinearMap.precomp X
      (jointInTheta : Θ →L[ℝ] X × Z × Θ)).continuous.comp_continuousOn hJ_cont).congr
      fun u hu ↦ (partial_fderivs_of_joint_differentiableAt (hε_diff u hu)).2.2⟩

private lemma partial_fderivs_sub_opNorm_le
    {ε : Θ → X → Z → ℝ → X} {θ : Θ} {x₁ x₂ : X} {z : Z} {u r : ℝ}
    (hdiff₁ : DifferentiableAt ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x₁, z, θ))
    (hdiff₂ : DifferentiableAt ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x₂, z, θ))
    (hr : 0 ≤ r)
    (hJ : ‖fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x₁, z, θ) -
      fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x₂, z, θ)‖ ≤ r) :
    ‖fderiv ℝ (fun y ↦ ε θ y z u) x₁ - fderiv ℝ (fun y ↦ ε θ y z u) x₂‖ ≤ r ∧
    ‖fderiv ℝ (fun z' ↦ ε θ x₁ z' u) z - fderiv ℝ (fun z' ↦ ε θ x₂ z' u) z‖ ≤ r ∧
    ‖fderiv ℝ (fun θ' ↦ ε θ' x₁ z u) θ - fderiv ℝ (fun θ' ↦ ε θ' x₂ z u) θ‖ ≤ r := by
  obtain ⟨hx1, hz1, hθ1⟩ := partial_fderivs_of_joint_differentiableAt hdiff₁
  obtain ⟨hx2, hz2, hθ2⟩ := partial_fderivs_of_joint_differentiableAt hdiff₂
  obtain ⟨hinX, hinZ, hinΘ⟩ := jointIn_opNorm_le (X := X) (Z := Z) (Θ := Θ)
  exact ⟨jointIn_sub_comp_le hx1 hx2 hJ hinX hr,
    jointIn_sub_comp_le hz1 hz2 hJ hinZ hr,
    jointIn_sub_comp_le hθ1 hθ2 hJ hinΘ hr⟩

private theorem adjointDEIS1_global_convergence_core
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ}
    {a_x0 : X →L[ℝ] ℝ} {t₀ T E_J C_grid : ℝ}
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
    (hVx_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPX α t_lam ε θ x z a_x) l)
    (hVz_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPZ α t_lam ε θ x z a_x) l)
    (hVθ_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPTheta α t_lam ε θ x z a_x) l)
    (hVx'_cont : ContinuousOn (deriv (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVz'_cont : ContinuousOn (deriv (logSNRScaledVJPZ α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVθ'_cont : ContinuousOn (deriv (logSNRScaledVJPTheta α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hEJ_nn : 0 ≤ E_J) (hCgrid_nn : 0 ≤ C_grid) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : ℕ} (hM : 1 ≤ M) (t : Fin (M + 1) → ℝ) (x_tilde : Fin (M + 1) → X),
        t 0 = t₀ → t (Fin.last M) = T → StrictMono t →
        (M : ℝ) * hMax hM α σ t ≤ C_grid →
        (∀ k : Fin (M + 1),
          ‖fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x_tilde k) -
              fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x (t k))‖ ≤ E_J * hMax hM α σ t ∧
          ‖fderiv ℝ (fun z' ↦ ε θ (x_tilde k) z' (t k)) z -
              fderiv ℝ (fun z' ↦ ε θ (x (t k)) z' (t k)) z‖ ≤ E_J * hMax hM α σ t ∧
          ‖fderiv ℝ (fun θ' ↦ ε θ' (x_tilde k) z (t k)) θ -
              fderiv ℝ (fun θ' ↦ ε θ' (x (t k)) z (t k)) θ‖ ≤ E_J * hMax hM α σ t) →
        let run := adjointDEIS1Run α σ ε θ z t x_tilde a_x0
        ‖(run (Fin.last M)).1 - a_x T‖ ≤ C * hMax hM α σ t ∧
        ‖(run (Fin.last M)).2.1 - a_z T‖ ≤ C * hMax hM α σ t ∧
        ‖(run (Fin.last M)).2.2 - a_θ T‖ ≤ C * hMax hM α σ t := by
  have ht0_mem : t₀ ∈ Icc t₀ T := ⟨le_rfl, ht₀T.le⟩
  have hT_mem : T ∈ Icc t₀ T := ⟨ht₀T.le, le_rfl⟩
  obtain ⟨hJx_cont, hJz_cont, hJθ_cont⟩ :=
    partial_fderivs_continuousOn_of_joint hε_diff hJ_cont
  have hax_cont : ContinuousOn a_x (Icc t₀ T) :=
    fun u hu ↦ (ha_x u hu).continuousAt.continuousWithinAt
  let V_z := logSNRScaledVJPZ α t_lam ε θ x z a_x
  let V_θ := logSNRScaledVJPTheta α t_lam ε θ x z a_x
  obtain ⟨⟨B_α, hBα_pos, hα_le⟩, ⟨B_inv, hBinv_pos, hinv_le⟩, ⟨B_rat, hBrat_pos, hrat_le⟩⟩ :=
    exists_schedule_sup_bounds ht₀T.le hα hσ hα_pos hσ_pos
  obtain ⟨B_ax, hBax_nn, hax_le⟩ : ∃ B_ax : ℝ, 0 ≤ B_ax ∧ ∀ u ∈ Icc t₀ T, ‖a_x u‖ ≤ B_ax :=
    ⟨sSup ((fun u ↦ ‖a_x u‖) '' Icc t₀ T),
      (norm_nonneg _).trans (le_sSup_on_Icc hax_cont.norm ht0_mem),
      fun _ hu ↦ le_sSup_on_Icc hax_cont.norm hu⟩
  obtain ⟨L_ε, hLε_nn, hL_ε⟩ := exists_jacobian_sup_bound ht₀T.le hJx_cont hJz_cont hJθ_cont
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_vjp_deriv1_sup_bound hVx'_cont hVz'_cont hVθ'_cont
  let H := |halfLogSNR α σ T - halfLogSNR α σ t₀|
  let L_tilde := L_ε + E_J * H
  let K₁ := B_rat * Real.exp H * B_α * L_tilde
  let K₂ := B_rat * Real.exp H * (B_α ^ 2 * B_ax * E_J + M₁ / 2)
  let C_δ := Real.exp (K₁ * C_grid) * (K₂ * C_grid)
  let C_z_step := B_rat * Real.exp H * (L_tilde * C_δ + B_α * B_ax * E_J + M₁ / 2)
  let C_total := max (B_inv * C_δ) (C_z_step * C_grid)
  have hH_nn : 0 ≤ H := abs_nonneg _
  have hLtilde_nn : 0 ≤ L_tilde := by positivity
  have hCδ_nn : 0 ≤ C_δ := by positivity
  refine ⟨C_total, by positivity, ?_⟩
  intro M hM t x_tilde ht0 htM hmono hgrid hJ_err run
  set hm := hMax hM α σ t
  have hhm_nn : 0 ≤ hm := hMax_nonneg hM α σ t
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc t₀ T := fun k ↦
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
  have hhm_le_H : hm ≤ H := hMax_le_total_variation hM ht0 htM hmono hlam_anti
  have hJtilde_bound : ∀ k : Fin (M + 1),
      ‖fderiv ℝ (fun x' ↦ ε θ x' z (t k)) (x_tilde k)‖ ≤ L_tilde ∧
      ‖fderiv ℝ (fun z' ↦ ε θ (x_tilde k) z' (t k)) z‖ ≤ L_tilde ∧
      ‖fderiv ℝ (fun θ' ↦ ε θ' (x_tilde k) z (t k)) θ‖ ≤ L_tilde := fun k ↦ by
    have htk := ht_mem k; have he := mul_le_mul_of_nonneg_left hhm_le_H hEJ_nn
    exact ⟨(norm_le_insert' _ _).trans ((add_le_add (hL_ε _ htk).1 (hJ_err k).1).trans
        (add_le_add le_rfl he)),
      (norm_le_insert' _ _).trans ((add_le_add (hL_ε _ htk).2.1 (hJ_err k).2.1).trans
        (add_le_add le_rfl he)),
      (norm_le_insert' _ _).trans ((add_le_add (hL_ε _ htk).2.2 (hJ_err k).2.2).trans
        (add_le_add le_rfl he))⟩
  have hrun0 : (run 0).1 = a_x0 :=
    congrArg Prod.fst (adjointDEIS1Run_zero α σ ε θ z t x_tilde a_x0)
  have hrun_step : ∀ i : Fin M, (run i.succ).1 =
      (α (t i.castSucc) / α (t i.succ)) • (run i.castSucc).1 +
        ((σ (t i.succ) / α (t i.succ) ^ 2) * (Real.exp (hStep α σ t i) - 1)) •
          scaledVJPX (α (t i.castSucc)) (run i.castSucc).1
            (fderiv ℝ (fun x' ↦ ε θ x' z (t i.castSucc)) (x_tilde i.castSucc)) := fun i ↦ by
    have h1 := congrArg Prod.fst (adjointDEIS1Run_succ α σ ε θ z t x_tilde a_x0 i)
    rw [adjointDEIS1Step_def, adjointDEIS1StepX_eq_scaledVJP] at h1
    rwa [← hStep_def] at h1
  have hδ_fin : ∀ k : Fin (M + 1), ‖α (t k) • ((run k).1 - a_x (t k))‖ ≤ C_δ * hm :=
    state_deis1_global_le hM ht₀T.le ht0 htM hmono hα hσ hα_pos hσ_pos hlam_anti hlam'_cont
      ht_inv ht_cont hJx_cont ha_x0_eq ha_x hVx_diff hVx'_cont hBα_pos hBrat_pos hBax_nn hLε_nn
      hEJ_nn hM₁_nn hα_le hrat_le hax_le (fun u hu ↦ (hL_ε u hu).1) (fun l hl ↦ (hM₁ l hl).1)
      (fun k ↦ (hJ_err k).1) hrun0 hrun_step hgrid
  have hx_final : ‖(run (Fin.last M)).1 - a_x T‖ ≤ C_total * hm := by
    have hM_δ := hδ_fin (Fin.last M); rw [htM] at hM_δ
    have hαT := hα_pos T hT_mem
    have heq : (run (Fin.last M)).1 - a_x T =
        (1 / α T) • (α T • ((run (Fin.last M)).1 - a_x T)) := by
      rw [smul_smul, one_div_mul_cancel hαT.ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hαT).le]
    have hle1 : 1 / α T * ‖α T • ((run (Fin.last M)).1 - a_x T)‖ ≤ (B_inv * C_δ) * hm :=
      (mul_le_mul (hinv_le T hT_mem) hM_δ (norm_nonneg _) hBinv_pos.le).trans_eq (by ring)
    exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hhm_nn)
  have hCtot_r : C_z_step * C_grid ≤ C_total := le_max_right _ _
  let run_x : Fin (M + 1) → X →L[ℝ] ℝ := fun k ↦ (run k).1
  let run_z : Fin (M + 1) → Z →L[ℝ] ℝ := fun k ↦ (run k).2.1
  let run_θ : Fin (M + 1) → Θ →L[ℝ] ℝ := fun k ↦ (run k).2.2
  let Jz_tilde : Fin (M + 1) → Z →L[ℝ] X := fun k ↦
    fderiv ℝ (fun z' ↦ ε θ (x_tilde k) z' (t k)) z
  let Jz_true : ℝ → Z →L[ℝ] X := fun u ↦ fderiv ℝ (fun z' ↦ ε θ (x u) z' u) z
  let Jθ_tilde : Fin (M + 1) → Θ →L[ℝ] X := fun k ↦
    fderiv ℝ (fun θ' ↦ ε θ' (x_tilde k) z (t k)) θ
  let Jθ_true : ℝ → Θ →L[ℝ] X := fun u ↦ fderiv ℝ (fun θ' ↦ ε θ' (x u) z u) θ
  have hVz_eq : ∀ l, V_z l = scaledVJPZ (α (t_lam l)) (a_x (t_lam l)) (Jz_true (t_lam l)) :=
    fun _ ↦ by dsimp only [V_z]; rw [logSNRScaledVJPZ_def, modelScaledVJPZ_def]
  have hrz0 : run_z 0 = 0 :=
    congrArg (fun p ↦ p.2.1) (adjointDEIS1Run_zero α σ ε θ z t x_tilde a_x0)
  have hrz_step : ∀ i : Fin M, run_z i.succ = run_z i.castSucc +
      ((σ (t i.succ) / α (t i.succ)) * (Real.exp (hStep α σ t i) - 1)) •
        (α (t i.castSucc) • (run_x i.castSucc).comp (Jz_tilde i.castSucc)) := fun i ↦ by
    have h1 := congrArg (fun p ↦ p.2.1) (adjointDEIS1Run_succ α σ ε θ z t x_tilde a_x0 i)
    rw [adjointDEIS1Step_def, adjointDEIS1StepZ_eq_scaledVJP, scaledVJPZ_def] at h1
    rwa [← hStep_def] at h1
  have hz_final : ‖run_z (Fin.last M) - a_z T‖ ≤ C_total * hm :=
    (covector_deis1_global_le hM ht₀T.le ht0 htM hmono hα hσ hα_pos hσ_pos hlam_anti
      hlam'_cont ht_inv ht_cont hax_cont hJz_cont ha_z0_eq ha_z hVz_eq hVz_diff hVz'_cont
      (fun l hl ↦ (hM₁ l hl).2.1) hBα_pos hBrat_pos hBax_nn hM₁_nn hLtilde_nn hEJ_nn hCδ_nn
      hα_le hrat_le hax_le hrz0 hrz_step (fun k ↦ (hJtilde_bound k).2.1) (fun k ↦ (hJ_err k).2.1)
      hδ_fin hgrid).trans (mul_le_mul_of_nonneg_right hCtot_r hhm_nn)
  have hVθ_eq : ∀ l, V_θ l = scaledVJPZ (α (t_lam l)) (a_x (t_lam l)) (Jθ_true (t_lam l)) :=
    fun _ ↦ by
      dsimp only [V_θ]
      rw [logSNRScaledVJPTheta_def, modelScaledVJPTheta_def, scaledVJPTheta_def, scaledVJPZ_def]
  have hrθ0 : run_θ 0 = 0 :=
    congrArg (fun p ↦ p.2.2) (adjointDEIS1Run_zero α σ ε θ z t x_tilde a_x0)
  have hrθ_step : ∀ i : Fin M, run_θ i.succ = run_θ i.castSucc +
      ((σ (t i.succ) / α (t i.succ)) * (Real.exp (hStep α σ t i) - 1)) •
        (α (t i.castSucc) • (run_x i.castSucc).comp (Jθ_tilde i.castSucc)) := fun i ↦ by
    have h1 := congrArg (fun p ↦ p.2.2) (adjointDEIS1Run_succ α σ ε θ z t x_tilde a_x0 i)
    rw [adjointDEIS1Step_def, adjointDEIS1StepTheta_eq_scaledVJP, scaledVJPTheta_def] at h1
    rwa [← hStep_def] at h1
  have hθ_final : ‖run_θ (Fin.last M) - a_θ T‖ ≤ C_total * hm :=
    (covector_deis1_global_le hM ht₀T.le ht0 htM hmono hα hσ hα_pos hσ_pos hlam_anti
      hlam'_cont ht_inv ht_cont hax_cont hJθ_cont ha_θ0_eq ha_θ hVθ_eq hVθ_diff hVθ'_cont
      (fun l hl ↦ (hM₁ l hl).2.2) hBα_pos hBrat_pos hBax_nn hM₁_nn hLtilde_nn hEJ_nn hCδ_nn
      hα_le hrat_le hax_le hrθ0 hrθ_step (fun k ↦ (hJtilde_bound k).2.2) (fun k ↦ (hJ_err k).2.2)
      hδ_fin hgrid).trans (mul_le_mul_of_nonneg_right hCtot_r hhm_nn)
  exact ⟨hx_final, hz_final, hθ_final⟩

/-- First-order $\mathcal{O}(h_{\max})$ global convergence of `adjointDEIS1Run` across all three
adjoint components $(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}},
\boldsymbol{a}_\theta)$, allowing approximate forward states $\tilde{\boldsymbol{x}}_{t_i}$ with
$\|\tilde{\boldsymbol{x}}_{t_i} - \boldsymbol{x}(t_i)\| \le C_x h_{\max}$, under joint Fréchet
differentiability and Lipschitz continuity of the joint Jacobian of $\boldsymbol{\epsilon}_\theta$
with respect to $(\boldsymbol{x}, \boldsymbol{z}, \theta)$. The error constant $C$ depends only
on the continuous problem data and grid regularity constant $C_{\mathrm{grid}}$, and is independent
of the step count $M$ and grid `t`. -/
theorem adjointDEIS1_global_convergence_approx
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ}
    {a_x0 : X →L[ℝ] ℝ} {t₀ T L_J C_x C_grid : ℝ}
    (ht₀T : t₀ < T)
    (hα : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ α u) (hσ : ∀ u ∈ Icc t₀ T, DifferentiableAt ℝ σ u)
    (hα_pos : ∀ u ∈ Icc t₀ T, 0 < α u) (hσ_pos : ∀ u ∈ Icc t₀ T, 0 < σ u)
    (hlam_anti : AntitoneOn (halfLogSNR α σ) (Icc t₀ T))
    (hlam'_cont : ContinuousOn (deriv (halfLogSNR α σ)) (Icc t₀ T))
    (ht_inv : ∀ u ∈ Icc t₀ T, t_lam (halfLogSNR α σ u) = u)
    (ht_cont : ContinuousOn t_lam (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hε_diff : ∀ u ∈ Icc t₀ T, ∀ x' : X,
      DifferentiableAt ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x', z, θ))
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
    (hVx_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPX α t_lam ε θ x z a_x) l)
    (hVz_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPZ α t_lam ε θ x z a_x) l)
    (hVθ_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPTheta α t_lam ε θ x z a_x) l)
    (hVx'_cont : ContinuousOn (deriv (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVz'_cont : ContinuousOn (deriv (logSNRScaledVJPZ α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVθ'_cont : ContinuousOn (deriv (logSNRScaledVJPTheta α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hL_J_nn : 0 ≤ L_J) (hCx_nn : 0 ≤ C_x) (hCgrid_nn : 0 ≤ C_grid)
    (hL_J : ∀ u ∈ Icc t₀ T, ∀ x₁ x₂ : X,
      ‖fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x₁, z, θ) -
        fderiv ℝ (fun p : X × Z × Θ ↦ ε p.2.2 p.1 p.2.1 u) (x₂, z, θ)‖ ≤ L_J * ‖x₁ - x₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : ℕ} (hM : 1 ≤ M) (t : Fin (M + 1) → ℝ) (x_tilde : Fin (M + 1) → X),
        t 0 = t₀ → t (Fin.last M) = T → StrictMono t →
        (M : ℝ) * hMax hM α σ t ≤ C_grid →
        (∀ k : Fin (M + 1), ‖x_tilde k - x (t k)‖ ≤ C_x * hMax hM α σ t) →
        let run := adjointDEIS1Run α σ ε θ z t x_tilde a_x0
        ‖(run (Fin.last M)).1 - a_x T‖ ≤ C * hMax hM α σ t ∧
        ‖(run (Fin.last M)).2.1 - a_z T‖ ≤ C * hMax hM α σ t ∧
        ‖(run (Fin.last M)).2.2 - a_θ T‖ ≤ C * hMax hM α σ t := by
  obtain ⟨C, hC_nn, hC⟩ := adjointDEIS1_global_convergence_core (E_J := L_J * C_x)
    ht₀T hα hσ hα_pos hσ_pos hlam_anti hlam'_cont ht_inv ht_cont
    (fun u hu ↦ hε_diff u hu (x u)) hJ_cont
    ha_x0_eq ha_z0_eq ha_θ0_eq ha_x ha_z ha_θ hVx_diff hVz_diff hVθ_diff hVx'_cont hVz'_cont
    hVθ'_cont (mul_nonneg hL_J_nn hCx_nn) hCgrid_nn
  refine ⟨C, hC_nn, fun {M} hM t x_tilde ht0 htM hmono hgrid hx_err ↦
    hC hM t x_tilde ht0 htM hmono hgrid fun k ↦ ?_⟩
  have htk : t k ∈ Icc t₀ T :=
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le k), htM ▸ hmono.monotone (Fin.le_last k)⟩
  have hhm_nn : 0 ≤ hMax hM α σ t := hMax_nonneg hM α σ t
  exact partial_fderivs_sub_opNorm_le (hε_diff (t k) htk (x_tilde k))
    (hε_diff (t k) htk (x (t k))) (by positivity)
    ((hL_J _ htk _ _).trans ((mul_le_mul_of_nonneg_left (hx_err k) hL_J_nn).trans_eq (by ring)))

/-- First-order $\mathcal{O}(h_{\max})$ global convergence of `adjointDEIS1Run` along exact
forward states $\boldsymbol{x}(t_i)$ across all three adjoint components
$(\boldsymbol{a}_{\boldsymbol{x}}, \boldsymbol{a}_{\boldsymbol{z}}, \boldsymbol{a}_\theta)$,
under joint Fréchet differentiability and continuous joint Jacobian of
$\boldsymbol{\epsilon}_\theta$ with respect to $(\boldsymbol{x}, \boldsymbol{z}, \theta)$ along
$(\boldsymbol{x}(u), \boldsymbol{z}, \theta)$. -/
theorem adjointDEIS1_global_convergence
    {α σ t_lam : ℝ → ℝ} {ε : Θ → X → Z → ℝ → X} {x : ℝ → X} {z : Z} {θ : Θ}
    {a_x : ℝ → X →L[ℝ] ℝ} {a_z : ℝ → Z →L[ℝ] ℝ} {a_θ : ℝ → Θ →L[ℝ] ℝ}
    {a_x0 : X →L[ℝ] ℝ} {t₀ T C_grid : ℝ}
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
    (hVx_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPX α t_lam ε θ x z a_x) l)
    (hVz_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPZ α t_lam ε θ x z a_x) l)
    (hVθ_diff : ∀ l ∈ uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T),
      DifferentiableAt ℝ (logSNRScaledVJPTheta α t_lam ε θ x z a_x) l)
    (hVx'_cont : ContinuousOn (deriv (logSNRScaledVJPX α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVz'_cont : ContinuousOn (deriv (logSNRScaledVJPZ α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hVθ'_cont : ContinuousOn (deriv (logSNRScaledVJPTheta α t_lam ε θ x z a_x))
      (uIcc (halfLogSNR α σ t₀) (halfLogSNR α σ T)))
    (hCgrid_nn : 0 ≤ C_grid) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : ℕ} (hM : 1 ≤ M) (t : Fin (M + 1) → ℝ),
        t 0 = t₀ → t (Fin.last M) = T → StrictMono t →
        (M : ℝ) * hMax hM α σ t ≤ C_grid →
        let run := adjointDEIS1Run α σ ε θ z t (fun k ↦ x (t k)) a_x0
        ‖(run (Fin.last M)).1 - a_x T‖ ≤ C * hMax hM α σ t ∧
        ‖(run (Fin.last M)).2.1 - a_z T‖ ≤ C * hMax hM α σ t ∧
        ‖(run (Fin.last M)).2.2 - a_θ T‖ ≤ C * hMax hM α σ t := by
  obtain ⟨C, hC_nn, hC⟩ := adjointDEIS1_global_convergence_core (E_J := 0)
    ht₀T hα hσ hα_pos hσ_pos hlam_anti hlam'_cont ht_inv ht_cont hε_diff hJ_cont
    ha_x0_eq ha_z0_eq ha_θ0_eq ha_x ha_z ha_θ hVx_diff hVz_diff hVθ_diff hVx'_cont hVz'_cont
    hVθ'_cont le_rfl hCgrid_nn
  exact ⟨C, hC_nn, fun {M} hM t ht0 htM hmono hgrid ↦
    hC hM t (fun k ↦ x (t k)) ht0 htM hmono hgrid fun _ ↦ by simp⟩

end FirstOrderConvergence

section FirstOrderCounterexample

private theorem linearVP_log_ratio_deriv {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    HasDerivAt (fun s ↦ α (1 / 4) *
        (Real.log (α s / (σ s + 1)) - Real.log (α (1 / 4) / (σ (1 / 4) + 1))))
      (α (1 / 4) * (σ u * deriv (halfLogSNR α σ) u)) u := by
  intro α σ
  have hβ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have ht₀ : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨hα_diff, hσ_diff, hα_pos, hσ_pos, _, _, _, _⟩ := linearVP_schedule_props ht₀
  have hαu := hα_diff u hu; have hσu := hσ_diff u hu
  have hα0 := hα_pos u hu; have hσ0 := hσ_pos u hu
  have hσSq : 0 < linearVPSigmaSq (1 / 10) 20 u :=
    linearVPSigmaSq_pos hβ₀ hβ.le (ht₀.trans_le hu.1)
  have hlogα : HasDerivAt (fun s ↦ Real.log (α s)) (deriv α u / α u) u :=
    hαu.hasDerivAt.log hα0.ne'
  have hσ_add : HasDerivAt (fun s ↦ σ s + 1) (deriv σ u) u := by
    have hs := (hasDerivAt_linearVPSigma hσSq).add_const (1 : ℝ)
    rwa [← (hasDerivAt_linearVPSigma hσSq).deriv] at hs
  have hlogσ : HasDerivAt (fun s ↦ Real.log (σ s + 1)) (deriv σ u / (σ u + 1)) u :=
    hσ_add.log (by linarith)
  have hsub : HasDerivAt (fun s ↦ Real.log (α s / (σ s + 1)))
      (deriv α u / α u - deriv σ u / (σ u + 1)) u := by
    have heq : (fun s ↦ Real.log (α s / (σ s + 1))) =ᶠ[𝓝 u]
        fun s ↦ Real.log (α s) - Real.log (σ s + 1) := by
      have hcont_α : ContinuousAt α u := (hasDerivAt_linearVPAlpha (1 / 10) 20 u).continuousAt
      have hcont_add : ContinuousAt (fun s ↦ σ s + 1) u := hσu.continuousAt.add continuousAt_const
      filter_upwards [(hcont_α.eventually (Ioi_mem_nhds hα0)).and
        (hcont_add.eventually (Ioi_mem_nhds (by linarith : 0 < σ u + 1)))] with s ⟨hsα, hsσ⟩
      exact Real.log_div hsα.ne' hsσ.ne'
    exact (hlogα.sub hlogσ).congr_of_eventuallyEq heq
  convert (hsub.sub_const _).const_mul (α (1 / 4)) using 2
  have hσ_sq : σ u ^ 2 = 1 - α u ^ 2 := Real.sq_sqrt hσSq.le
  have hασ_rel : α u * deriv α u + σ u * deriv σ u = 0 := by
    have hsq_deriv : HasDerivAt (fun s ↦ α s ^ 2 + σ s ^ 2) 0 u := by
      have hev : (fun s ↦ α s ^ 2 + σ s ^ 2) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        have hcontSq : ContinuousAt (linearVPSigmaSq (1 / 10) 20) u :=
          (hasDerivAt_linearVPSigmaSq (1 / 10) 20 u).continuousAt
        filter_upwards [hcontSq.eventually (Ioi_mem_nhds hσSq)] with s hs
        change α s ^ 2 + (Real.sqrt (linearVPSigmaSq (1 / 10) 20 s)) ^ 2 = 1
        rw [Real.sq_sqrt hs.le, linearVPSigmaSq_def]; ring
      exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
    have hsum : HasDerivAt (fun s ↦ α s ^ 2 + σ s ^ 2)
        (2 * α u * deriv α u + 2 * σ u * deriv σ u) u := by
      convert (hαu.hasDerivAt.pow 2).add (hσu.hasDerivAt.pow 2) using 1; ring
    linarith [hsum.deriv, hsq_deriv.deriv]
  rw [deriv_halfLogSNR hαu hσu hα0.ne' hσ0.ne']
  have hα_ne := hα0.ne'; have hσ_ne := hσ0.ne'; have hσ1_ne : σ u + 1 ≠ 0 := by linarith
  dsimp only [α, σ] at hσ_sq hασ_rel hα_ne hσ_ne hσ1_ne ⊢
  field_simp
  linear_combination (-(linearVPAlpha (1 / 10) 20 u)) * hασ_rel +
    deriv (linearVPAlpha (1 / 10) 20) u * hσ_sq

/-- Genuine counterexample refuting the printed $\mathcal{O}(h_{\max}^2)$ error exponent for
first-order solvers ($k = 1$): on the linear VP schedule $(\beta_0 = 1/10, \beta_1 = 20)$ over
$[1/4, 3/4]$ with uniform log-SNR grids of $M \ge 1$ steps, the smooth bounded-Jacobian noise
model $\boldsymbol{\epsilon}_\theta(\boldsymbol{x}, \boldsymbol{z}, t) = N \boldsymbol{x} +
(z + \theta) e_1$ (with $N(v_0, v_1) = (0, v_0)$, $z = 0$, $\theta = 0$, $\boldsymbol{x}_t \equiv
0$, and $\boldsymbol{a}_{\boldsymbol{x}}(1/4) = e_1^*$) satisfies all hypotheses of
first-order convergence (including joint $(\boldsymbol{x}, \boldsymbol{z}, \theta)$
differentiability) across all three adjoint components, yet its `AdjointDEIS-1` error satisfies
$\|\tilde{\boldsymbol{a}}_{\boldsymbol{x}}(t_M) - \boldsymbol{a}_{\boldsymbol{x}}(3/4)\| \ge
c_0 h_{\max}$ for a fixed $c_0 > 0$ across all $M \ge 1$, refuting any $\mathcal{O}(h_{\max}^2)$
bound. -/
theorem adjointDEIS1_not_order_two_counterexample :
    let α := linearVPAlpha (1 / 10) 20
    let σ := linearVPSigma (1 / 10) 20
    let t_lam := linearVPInvHalfLogSNR (1 / 10) 20
    let ε_ce : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun θ x z _u ↦ benchmarkShiftOp x + (z + θ) • EuclideanSpace.single 1 1
    let x_ce : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let a_x0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := benchmarkCovector1
    let φ_ce : ℝ → ℝ := fun u ↦
      α (1 / 4) * (Real.log (α u / (σ u + 1)) - Real.log (α (1 / 4) / (σ (1 / 4) + 1)))
    let a_x_ce : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun u ↦
      (α (1 / 4) / α u) • benchmarkCovector1 + (φ_ce u / α u) • benchmarkCovector0
    let a_z_ce : ℝ → ℝ →L[ℝ] ℝ := fun u ↦
      (α (1 / 4) * (σ (1 / 4) / α (1 / 4) - σ u / α u)) • ContinuousLinearMap.id ℝ ℝ
    (∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ x' : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u) (x', 0, 0)) ∧
    ContinuousOn (fun u ↦ fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u) (x_ce u, 0, 0))
      (Icc (1 / 4 : ℝ) (3 / 4)) ∧
    (∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u)
          (x₁, 0, 0) -
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u)
          (x₂, 0, 0)‖ ≤ 0 * ‖x₁ - x₂‖) ∧
    a_x_ce (1 / 4) = a_x0 ∧
    a_z_ce (1 / 4) = 0 ∧
    (∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_x_ce
      (-(vpDrift α u • a_x_ce u) - (vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x_ce u).comp (fderiv ℝ (fun x' ↦ ε_ce 0 x' 0 u) (x_ce u))) u) ∧
    (∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_z_ce
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x_ce u).comp (fderiv ℝ (fun z' ↦ ε_ce 0 (x_ce u) z' u) 0))) u) ∧
    (∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_z_ce
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x_ce u).comp (fderiv ℝ (fun θ' ↦ ε_ce θ' (x_ce u) 0 u) 0))) u) ∧
    (∀ l ∈ uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4)),
      DifferentiableAt ℝ (logSNRScaledVJPX α t_lam ε_ce 0 x_ce 0 a_x_ce) l) ∧
    ContinuousOn (deriv (logSNRScaledVJPX α t_lam ε_ce 0 x_ce 0 a_x_ce))
      (uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4))) ∧
    (∀ l ∈ uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4)),
      DifferentiableAt ℝ (logSNRScaledVJPZ α t_lam ε_ce 0 x_ce 0 a_x_ce) l) ∧
    ContinuousOn (deriv (logSNRScaledVJPZ α t_lam ε_ce 0 x_ce 0 a_x_ce))
      (uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4))) ∧
    (∀ l ∈ uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4)),
      DifferentiableAt ℝ (logSNRScaledVJPTheta α t_lam ε_ce 0 x_ce 0 a_x_ce) l) ∧
    ContinuousOn (deriv (logSNRScaledVJPTheta α t_lam ε_ce 0 x_ce 0 a_x_ce))
      (uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4))) ∧
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {M : ℕ} (hM : 1 ≤ M),
      let t := uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M
      let run := adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0
      ‖(run (Fin.last M)).1 - a_x_ce (3 / 4)‖ ≤ C₁ * hMax hM α σ t) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {M : ℕ} (hM : 1 ≤ M),
      let t := uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M
      let run := adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0
      t 0 = 1 / 4 ∧ t (Fin.last M) = 3 / 4 ∧ StrictMono t ∧
      (M : ℝ) * hMax hM α σ t ≤ |halfLogSNR α σ (3 / 4) - halfLogSNR α σ (1 / 4)| ∧
      c₀ * hMax hM α σ t ≤ ‖(run (Fin.last M)).1 - a_x_ce (3 / 4)‖) ∧
    ¬ (∃ C : ℝ, ∀ {M : ℕ} (hM : 1 ≤ M),
      let t := uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M
      let run := adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0
      ‖(run (Fin.last M)).1 - a_x_ce (3 / 4)‖ ≤ C * (hMax hM α σ t) ^ 2) := by
  intro α σ t_lam ε_ce x_ce a_x0 φ_ce a_x_ce a_z_ce
  have hβ₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hβ : (1 / 10 : ℝ) < 20 := by norm_num
  have ht₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have ht₀T : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  obtain ⟨hα_diff, hσ_diff, hα_pos, hσ_pos, hanti, hlam'_cont, ht_inv, ht_cont⟩ :=
    linearVP_schedule_props ht₀
  have hb0_e0 : benchmarkCovector0 (EuclideanSpace.single 0 1) = 1 := by
    change EuclideanSpace.proj 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1; simp
  have hb0_e1 : benchmarkCovector0 (EuclideanSpace.single 1 1) = 0 := by
    change EuclideanSpace.proj 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0; simp
  have hb1_e0 : benchmarkCovector1 (EuclideanSpace.single 0 1) = 0 := by
    change EuclideanSpace.proj 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0; simp
  have hb1_e1 : benchmarkCovector1 (EuclideanSpace.single 1 1) = 1 := by
    change EuclideanSpace.proj 1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1; simp
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let J_ce : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    benchmarkShiftOp.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ)) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ))).smulRight e1
  have hε_ce_fun : ∀ u : ℝ,
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u) = J_ce := fun u ↦ by
    ext p i; simp [ε_ce, J_ce, e1]
  have hε_ce_diff : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ x' : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u) (x', 0, 0) :=
    fun u _ x' ↦ (hε_ce_fun u).symm ▸ J_ce.differentiableAt
  have hJ_ce_eq : ∀ u : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce q.2.2 q.1 q.2.1 u) p = J_ce :=
    fun u p ↦ by rw [hε_ce_fun u]; exact J_ce.hasFDerivAt.fderiv
  have hJ_ce_cont : ContinuousOn (fun u ↦ fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u) (x_ce u, 0, 0))
      (Icc (1 / 4 : ℝ) (3 / 4)) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ J_ce) (Icc (1 / 4 : ℝ) (3 / 4))).congr
      fun u _ ↦ hJ_ce_eq u (x_ce u, 0, 0)
  have hL_J_ce : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u) (x₁, 0, 0) -
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ε_ce p.2.2 p.1 p.2.1 u)
          (x₂, 0, 0)‖ ≤ 0 * ‖x₁ - x₂‖ := fun u _ x₁ x₂ ↦ by
    rw [hJ_ce_eq u (x₁, 0, 0), hJ_ce_eq u (x₂, 0, 0), sub_self, norm_zero, zero_mul]
  have ha_x0_eq : a_x_ce (1 / 4) = a_x0 := by
    ext v
    have hα_ne : α (1 / 4) ≠ 0 := (hα_pos (1 / 4) ⟨le_rfl, ht₀T.le⟩).ne'
    simp only [a_x_ce, a_x0, φ_ce, add_apply, smul_apply, smul_eq_mul, sub_self, mul_zero,
      zero_div, zero_mul, add_zero, div_self hα_ne, one_mul]
  have ha_z0_eq : a_z_ce (1 / 4) = 0 := by simp [a_z_ce]
  have hJx_const : ∀ u x', fderiv ℝ (fun x'' ↦ ε_ce 0 x'' 0 u) x' = benchmarkShiftOp :=
    fun u x' ↦ by
      have h1 : (fun x'' ↦ ε_ce 0 x'' 0 u) = fun x'' ↦ benchmarkShiftOp x'' := by
        ext x'' i; simp [ε_ce]
      rw [h1]; exact benchmarkShiftOp.hasFDerivAt.fderiv
  let Jz_ce : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight e1
  have hJz_const : ∀ u z', fderiv ℝ (fun z'' ↦ ε_ce 0 (x_ce u) z'' u) z' = Jz_ce := fun u z' ↦ by
    have heq : (fun z'' ↦ ε_ce 0 (x_ce u) z'' u) =
        fun z'' ↦ benchmarkShiftOp (x_ce u) + z'' • e1 := by ext z'' i; simp [ε_ce, e1]
    have hid : HasFDerivAt (fun z'' : ℝ ↦ benchmarkShiftOp (x_ce u) + z'' • e1) Jz_ce z' := by
      simpa [Jz_ce] using ((hasFDerivAt_id z').smul_const e1).const_add (benchmarkShiftOp (x_ce u))
    rw [heq]; exact hid.fderiv
  have hJθ_const : ∀ u θ', fderiv ℝ (fun θ'' ↦ ε_ce θ'' (x_ce u) 0 u) θ' = Jz_ce := fun u θ' ↦ by
    have heq : (fun θ'' ↦ ε_ce θ'' (x_ce u) 0 u) =
        fun θ'' ↦ benchmarkShiftOp (x_ce u) + θ'' • e1 := by ext θ'' i; simp [ε_ce, e1]
    have hid : HasFDerivAt (fun θ'' : ℝ ↦ benchmarkShiftOp (x_ce u) + θ'' • e1) Jz_ce θ' := by
      simpa [Jz_ce] using ((hasFDerivAt_id θ').smul_const e1).const_add (benchmarkShiftOp (x_ce u))
    rw [heq]; exact hid.fderiv
  have ha_x : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_x_ce
      (-(vpDrift α u • a_x_ce u) - (vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x_ce u).comp (fderiv ℝ (fun x' ↦ ε_ce 0 x' 0 u) (x_ce u))) u := by
    intro u hu
    have hαu := hα_diff u hu; have hσu := hσ_diff u hu
    have hα0 := hα_pos u hu; have hσ0 := hσ_pos u hu
    have hα_ne := hα0.ne'
    have hinv : HasDerivAt (fun s ↦ α (1 / 4) / α s)
        (-(vpDrift α u * (α (1 / 4) / α u))) u := by
      rw [vpDrift_eq_deriv_div hαu hα_ne]
      convert (hasDerivAt_const u (α (1 / 4))).div hαu.hasDerivAt hα_ne using 1
      dsimp only [α]; field_simp; ring
    have hquo : HasDerivAt (fun s ↦ φ_ce s / α s)
        ((α (1 / 4) * (σ u * deriv (halfLogSNR α σ) u) * α u - φ_ce u * deriv α u) /
          α u ^ 2) u :=
      (linearVP_log_ratio_deriv hu).div hαu.hasDerivAt hα_ne
    convert (hinv.smul_const benchmarkCovector1).add (hquo.smul_const benchmarkCovector0) using 1
    rw [hJx_const u (x_ce u)]
    have hcomp : (a_x_ce u).comp benchmarkShiftOp = (α (1 / 4) / α u) • benchmarkCovector0 := by
      ext v; simp [a_x_ce]
    rw [hcomp]
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα_ne hσ0.ne'
    have hdr := vpDrift_eq_deriv_div hαu hα_ne
    ext v
    simp only [a_x_ce, sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul]
    dsimp only [α, σ] at hα_ne ⊢
    rw [hdr]
    have hσ_ne : linearVPSigma (1 / 10) 20 u ≠ 0 := hσ0.ne'
    have hvp2 : vpDiffusionSq (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20) u =
        -(2 * linearVPSigma (1 / 10) 20 u ^ 2 *
          deriv (halfLogSNR (linearVPAlpha (1 / 10) 20) (linearVPSigma (1 / 10) 20)) u) := by
      field_simp at hvp; linarith
    rw [hvp2]; field_simp; ring
  have ha_z : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_z_ce
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x_ce u).comp (fderiv ℝ (fun z' ↦ ε_ce 0 (x_ce u) z' u) 0))) u := by
    intro u hu
    have hαu := hα_diff u hu; have hσu := hσ_diff u hu
    have hα0 := hα_pos u hu; have hσ0 := hσ_pos u hu
    have hratio := hasDerivAt_sigma_div_alpha hαu hσu hα0.ne' hσ0.ne'
    have hd1 : HasDerivAt (fun s ↦ α (1 / 4) * (σ (1 / 4) / α (1 / 4) - σ s / α s))
        (α (1 / 4) * (0 - -(σ u / α u) * deriv (halfLogSNR α σ) u)) u :=
      ((hasDerivAt_const u _).sub hratio).const_mul (α (1 / 4))
    convert hd1.smul_const (ContinuousLinearMap.id ℝ ℝ) using 1
    rw [hJz_const u 0]
    have hcomp : (a_x_ce u).comp Jz_ce =
        (α (1 / 4) / α u) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro w
      simp only [ContinuousLinearMap.comp_apply, Jz_ce, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, a_x_ce, add_apply, smul_apply, smul_eq_mul, map_smul, e1,
        hb1_e1, hb0_e1, mul_one, mul_zero, add_zero]
      ring
    rw [hcomp]
    have hvp := neg_vpDiffusionSq_div_two_sigma hαu hσu hα0.ne' hσ0.ne'
    apply ContinuousLinearMap.ext; intro w
    simp only [neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linarith [(by rw [hvp]; ring : -(vpDiffusionSq α σ u / (2 * σ u)) * (α (1 / 4) / α u * w) =
      α (1 / 4) * (0 - -(σ u / α u) * deriv (halfLogSNR α σ) u) * w)]
  have ha_θ : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt a_z_ce
      (-((vpDiffusionSq α σ u / (2 * σ u)) •
        (a_x_ce u).comp (fderiv ℝ (fun θ' ↦ ε_ce θ' (x_ce u) 0 u) 0))) u := fun u hu ↦ by
    rw [hJθ_const u 0, ← hJz_const u 0]; exact ha_z u hu
  let g_ce : ℝ → ℝ := fun l ↦ 1 / Real.sqrt (1 + Real.exp (-2 * l))
  have hg_eq : ∀ l, α (t_lam l) = g_ce l := fun l ↦ linearVPAlpha_invHalfLogSNR hβ l
  have hVx_eq : logSNRScaledVJPX α t_lam ε_ce 0 x_ce 0 a_x_ce =
      fun l ↦ (α (1 / 4) * g_ce l) • benchmarkCovector0 := by
    funext l; ext v
    rw [logSNRScaledVJPX_def, modelScaledVJPX_def, hJx_const (t_lam l) (x_ce (t_lam l))]
    have hcomp : (a_x_ce (t_lam l)).comp benchmarkShiftOp =
        (α (1 / 4) / α (t_lam l)) • benchmarkCovector0 := by
      ext w; simp [a_x_ce]
    rw [scaledVJPX_def, hcomp]
    have hαl : α (t_lam l) ≠ 0 := (linearVPAlpha_pos (1 / 10) 20 (t_lam l)).ne'
    simp only [smul_apply, smul_eq_mul]; rw [← hg_eq l]; field_simp
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_ce := by
    have hpos_arg : ∀ l : ℝ, 1 + Real.exp (-2 * l) ≠ 0 := fun l ↦ by
      linarith [Real.exp_pos (-2 * l)]
    have hden : ContDiff ℝ (⊤ : ℕ∞) (fun l : ℝ ↦ Real.sqrt (1 + Real.exp (-2 * l))) :=
      ContDiff.sqrt ((contDiff_const.add ((contDiff_const.mul contDiff_id).exp))) hpos_arg
    exact contDiff_const.div hden fun l ↦
      (Real.sqrt_pos.mpr (by linarith [Real.exp_pos (-2 * l)])).ne'
  have hVx_cd : ContDiff ℝ (⊤ : ℕ∞) (logSNRScaledVJPX α t_lam ε_ce 0 x_ce 0 a_x_ce) := by
    rw [hVx_eq]; exact (contDiff_const.mul hg_cd).smul contDiff_const
  have hVz_eq : logSNRScaledVJPZ α t_lam ε_ce 0 x_ce 0 a_x_ce =
      fun _ ↦ α (1 / 4) • ContinuousLinearMap.id ℝ ℝ := by
    funext l; apply ContinuousLinearMap.ext; intro w
    rw [logSNRScaledVJPZ_def, modelScaledVJPZ_def, hJz_const (t_lam l) 0, scaledVJPZ_def]
    have hcomp : (a_x_ce (t_lam l)).comp Jz_ce =
        (α (1 / 4) / α (t_lam l)) • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro w'
      simp only [ContinuousLinearMap.comp_apply, Jz_ce, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, a_x_ce, add_apply, smul_apply, smul_eq_mul, map_smul, e1,
        hb1_e1, hb0_e1, mul_one, mul_zero, add_zero]
      ring
    rw [hcomp]
    have hαl : α (t_lam l) ≠ 0 := (linearVPAlpha_pos (1 / 10) 20 (t_lam l)).ne'
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; field_simp
  have hVθ_eq : logSNRScaledVJPTheta α t_lam ε_ce 0 x_ce 0 a_x_ce =
      logSNRScaledVJPZ α t_lam ε_ce 0 x_ce 0 a_x_ce := by
    funext l; apply ContinuousLinearMap.ext; intro w
    rw [logSNRScaledVJPTheta_def, modelScaledVJPTheta_def, hJθ_const (t_lam l) 0,
      scaledVJPTheta_def, logSNRScaledVJPZ_def, modelScaledVJPZ_def, hJz_const (t_lam l) 0,
      scaledVJPZ_def]
  have hVz_cd : ContDiff ℝ (⊤ : ℕ∞) (logSNRScaledVJPZ α t_lam ε_ce 0 x_ce 0 a_x_ce) := by
    rw [hVz_eq]; exact contDiff_const
  have hg_deriv : ∀ l : ℝ, HasDerivAt g_ce
      (Real.exp (-2 * l) / (Real.sqrt (1 + Real.exp (-2 * l))) ^ 3) l := by
    intro l
    have hpos_arg : 0 < 1 + Real.exp (-2 * l) := by linarith [Real.exp_pos (-2 * l)]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-2 * s)) (-2 * Real.exp (-2 * l)) l := by
      simpa [mul_comm] using (((hasDerivAt_id l).const_mul (-2 : ℝ)).exp).const_add (1 : ℝ)
    have h2 := ((h1.sqrt hpos_arg.ne').inv (Real.sqrt_pos.mpr hpos_arg).ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ one_div _)
    convert h2 using 1
    have hsq_ne : Real.sqrt (1 + Real.exp (-2 * l)) ≠ 0 := (Real.sqrt_pos.mpr hpos_arg).ne'
    field_simp
  have hV_reg : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (V : ℝ → W →L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) V →
      (∀ l ∈ uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4)), DifferentiableAt ℝ V l) ∧
      ContinuousOn (deriv V) (uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4))) :=
    fun V hV ↦ ⟨fun l _ ↦ hV.differentiable (by simp) l,
      (by simpa [iteratedDeriv_one] using hV.continuous_iteratedDeriv 1 (by simp) :
        Continuous (deriv V)).continuousOn⟩
  obtain ⟨hVx_diff, hVx'_cont⟩ := hV_reg (W := EuclideanSpace ℝ (Fin 2)) _ hVx_cd
  obtain ⟨hVz_diff, hVz'_cont⟩ := hV_reg (W := ℝ) _ hVz_cd
  have hVθ_diff : ∀ l ∈ uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4)),
      DifferentiableAt ℝ (logSNRScaledVJPTheta α t_lam ε_ce 0 x_ce 0 a_x_ce) l :=
    hVθ_eq ▸ hVz_diff
  have hVθ'_cont : ContinuousOn (deriv (logSNRScaledVJPTheta α t_lam ε_ce 0 x_ce 0 a_x_ce))
      (uIcc (halfLogSNR α σ (1 / 4)) (halfLogSNR α σ (3 / 4))) := hVθ_eq ▸ hVz'_cont
  have hlam_lt : halfLogSNR α σ (3 / 4) < halfLogSNR α σ (1 / 4) :=
    halfLogSNR_linearVP_strictAntiOn hβ₀ hβ ht₀ (ht₀.trans ht₀T) ht₀T
  let H := |halfLogSNR α σ (3 / 4) - halfLogSNR α σ (1 / 4)|
  have hH_eq : H = halfLogSNR α σ (1 / 4) - halfLogSNR α σ (3 / 4) := by
    dsimp only [H]; rw [abs_of_neg (sub_neg.mpr hlam_lt), neg_sub]
  have hH_pos : 0 < H := by rw [hH_eq]; linarith
  let c_g : ℝ := Real.exp (-2 * halfLogSNR α σ (1 / 4)) /
    (Real.sqrt (1 + Real.exp (-2 * halfLogSNR α σ (3 / 4)))) ^ 3
  have hcg_pos : 0 < c_g := by positivity
  have hg_mono : ∀ l₁ l₂ : ℝ, halfLogSNR α σ (3 / 4) ≤ l₁ → l₁ ≤ l₂ →
      l₂ ≤ halfLogSNR α σ (1 / 4) → c_g * (l₂ - l₁) ≤ g_ce l₂ - g_ce l₁ := by
    intro l₁ l₂ hl₁ hl₁₂ hl₂
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc _ _)
      (hg_cd.continuous.continuousOn) (hg_cd.differentiable (by simp)).differentiableOn
      (fun l hl ↦ ?_) l₁ ⟨hl₁, hl₁₂.trans hl₂⟩ l₂ ⟨hl₁.trans hl₁₂, hl₂⟩ hl₁₂
    have hl_icc := interior_subset hl
    rw [(hg_deriv l).deriv]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [hl_icc.2]))
      (pow_pos (Real.sqrt_pos.mpr (by linarith [Real.exp_pos (-2 * l)])) 3)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by
        linarith [Real.exp_le_exp.mpr (by linarith [hl_icc.1] :
          -2 * l ≤ -2 * halfLogSNR α σ (3 / 4))])) 3)
  let c₀ : ℝ := (σ (1 / 4) * c_g * H / 2) / α (3 / 4)
  have hc₀_pos : 0 < c₀ := by
    have hαT := hα_pos (3 / 4) ⟨ht₀T.le, le_rfl⟩
    have hσ0 := hσ_pos (1 / 4) ⟨le_rfl, ht₀T.le⟩
    positivity
  have hc₀_lb : ∃ c₀' : ℝ, 0 < c₀' ∧ ∀ {M : ℕ} (hM : 1 ≤ M),
      let t := uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M
      let run := adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0
      t 0 = 1 / 4 ∧ t (Fin.last M) = 3 / 4 ∧ StrictMono t ∧
      (M : ℝ) * hMax hM α σ t ≤ |halfLogSNR α σ (3 / 4) - halfLogSNR α σ (1 / 4)| ∧
      c₀' * hMax hM α σ t ≤ ‖(run (Fin.last M)).1 - a_x_ce (3 / 4)‖ := by
    refine ⟨c₀, hc₀_pos, fun {M} hM ↦ ?_⟩
    obtain ⟨ht0_eq, htM_eq, hmono, hstep_eq, hmax_eq, hgrid_le, _⟩ :=
      uniformLogSNRGrid_props hM ht₀ ht₀T
    set t := uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M
    set run := adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0
    have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun k ↦
      ⟨ht0_eq ▸ hmono.monotone (Fin.zero_le k), htM_eq ▸ hmono.monotone (Fin.le_last k)⟩
    let S : ℕ → ℝ := Nat.rec 0 fun m acc ↦
      if _ : m < M then
        acc + (σ (t ⟨m + 1, by omega⟩) / α (t ⟨m + 1, by omega⟩)) *
          (Real.exp (hStep α σ t ⟨m, by omega⟩) - 1) *
          (α (1 / 4) * α (t ⟨m, by omega⟩))
      else acc
    have hS_step : ∀ i : Fin M, S (i.1 + 1) = S i.1 +
        (σ (t i.succ) / α (t i.succ)) * (Real.exp (hStep α σ t i) - 1) *
          (α (1 / 4) * α (t i.castSucc)) := fun i ↦ by
      dsimp [S]; rw [dite_eq_left i.isLt]; rfl
    have hrun_S : ∀ k : Fin (M + 1),
        (run k).1 = (α (1 / 4) / α (t k)) • benchmarkCovector1 +
          (S k.1 / α (t k)) • benchmarkCovector0 := by
      refine Fin.induction ?_ ?_
      · change (adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0 0).1 = _
        rw [adjointDEIS1Run_zero, Fin.val_zero, ht0_eq,
          div_self (hα_pos (1 / 4) ⟨le_rfl, ht₀T.le⟩).ne', one_smul]
        simp [S, a_x0]
      · intro i ih
        change (adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0 i.succ).1 = _
        rw [adjointDEIS1Run_succ, adjointDEIS1Step_def, adjointDEIS1StepX_def,
          hJx_const (t i.castSucc), ih]
        ext v
        simp only [Fin.val_castSucc, Fin.val_succ, add_apply, smul_apply, smul_eq_mul]
        rw [show (((α (1 / 4) / α (t i.castSucc)) • benchmarkCovector1 +
            (S i.1 / α (t i.castSucc)) • benchmarkCovector0).comp benchmarkShiftOp) v =
            (α (1 / 4) / α (t i.castSucc)) * benchmarkCovector0 v by simp,
          hS_step i, hStep_def]
        have hαi := (hα_pos _ (ht_mem i.castSucc)).ne'
        have hαs := (hα_pos _ (ht_mem i.succ)).ne'
        dsimp only [α, σ] at hαi hαs ⊢; field_simp; ring
    have hstep_gap : ∀ i : Fin M,
        ((σ (1 / 4) * c_g) / 2) * (hMax hM α σ t) ^ 2 ≤
          (φ_ce (t i.succ) - φ_ce (t i.castSucc)) - (S (i.1 + 1) - S i.1) := by
      intro i
      have hti := ht_mem i.castSucc; have hts := ht_mem i.succ
      have hsub_t : uIcc (t i.castSucc) (t i.succ) ⊆ Icc (1 / 4 : ℝ) (3 / 4) := by
        rw [uIcc_of_le (hmono i.castSucc_lt_succ).le]; exact Icc_subset_Icc hti.1 hts.2
      have hex := adjoint_x_exact_logSNR
        (fun u hu ↦ hα_diff u (hsub_t hu)) (fun u hu ↦ hσ_diff u (hsub_t hu))
        (fun u hu ↦ hα_pos u (hsub_t hu)) (fun u hu ↦ hσ_pos u (hsub_t hu))
        (hlam'_cont.mono hsub_t) (fun u hu ↦ ht_inv u (hsub_t hu))
        (ht_cont.mono (by
          rintro _ ⟨u, hu, rfl⟩; exact halfLogSNR_mem_uIcc ht₀T.le hanti (hsub_t hu)))
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ benchmarkShiftOp) _)
        (fun u hu ↦ by have h1 := ha_x u (hsub_t hu); rwa [hJx_const u (x_ce u)] at h1)
      have hex_e0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        α (t i.succ) * L (EuclideanSpace.single 0 1)) hex
      have hαs_pos := hα_pos _ hts; have hαi_pos := hα_pos _ hti
      have hax_e0 : ∀ k, α (t k) * a_x_ce (t k) (EuclideanSpace.single 0 1) = φ_ce (t k) := by
        intro k
        simp only [a_x_ce, add_apply, smul_apply, smul_eq_mul, hb1_e0, hb0_e0, mul_zero, mul_one,
          zero_add]
        exact mul_div_cancel₀ _ (hα_pos _ (ht_mem k)).ne'
      have hlhs := hax_e0 i.succ
      have hrhs1 : α (t i.succ) * ((α (t i.castSucc) / α (t i.succ)) *
          a_x_ce (t i.castSucc) (EuclideanSpace.single 0 1)) = φ_ce (t i.castSucc) := by
        rw [show α (t i.succ) * ((α (t i.castSucc) / α (t i.succ)) *
            a_x_ce (t i.castSucc) (EuclideanSpace.single 0 1)) =
            α (t i.castSucc) * a_x_ce (t i.castSucc) (EuclideanSpace.single 0 1) by
            have hαs_ne := hαs_pos.ne'; dsimp only [α] at hαs_ne ⊢; field_simp]
        exact hax_e0 i.castSucc
      have hcomp_l : ∀ l : ℝ, (a_x_ce (t_lam l)).comp benchmarkShiftOp =
          (α (1 / 4) / α (t_lam l)) • benchmarkCovector0 := fun l ↦ by ext w; simp [a_x_ce]
      have hint_eval :
          α (t i.succ) * ((1 / α (t i.succ)) *
            (∫ l in halfLogSNR α σ (t i.castSucc)..halfLogSNR α σ (t i.succ),
              (α (t_lam l) ^ 2 * Real.exp (-l)) •
                (a_x_ce (t_lam l)).comp benchmarkShiftOp) (EuclideanSpace.single 0 1)) =
          ∫ l in halfLogSNR α σ (t i.castSucc)..halfLogSNR α σ (t i.succ),
            Real.exp (-l) * (α (1 / 4) * g_ce l) := by
        rw [← mul_assoc, mul_one_div_cancel hαs_pos.ne', one_mul]
        have hev_cont : Continuous (fun l : ℝ ↦
            (α (t_lam l) ^ 2 * Real.exp (-l)) • (a_x_ce (t_lam l)).comp benchmarkShiftOp) := by
          rw [show (fun l : ℝ ↦ (α (t_lam l) ^ 2 * Real.exp (-l)) •
              (a_x_ce (t_lam l)).comp benchmarkShiftOp) =
              fun l : ℝ ↦ (Real.exp (-l) * (α (1 / 4) * g_ce l)) • benchmarkCovector0 by
            funext l; ext w; have hαl := (linearVPAlpha_pos (1 / 10) 20 (t_lam l)).ne'
            simp only [hcomp_l l, smul_apply, smul_eq_mul, hg_eq l]; field_simp]
          exact ((Real.continuous_exp.comp continuous_neg).mul
            (continuous_const.mul hg_cd.continuous)).smul continuous_const
        rw [ContinuousLinearMap.intervalIntegral_apply (hev_cont.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun l _ ↦ ?_
        have hαl := (linearVPAlpha_pos (1 / 10) 20 (t_lam l)).ne'
        simp only [hcomp_l l, smul_apply, smul_eq_mul, hb0_e0, hg_eq l, mul_one]; field_simp
      have hφ_inc : φ_ce (t i.succ) - φ_ce (t i.castSucc) =
          ∫ l in halfLogSNR α σ (t i.castSucc)..halfLogSNR α σ (t i.succ),
            Real.exp (-l) * (α (1 / 4) * g_ce l) := by
        simp only [add_apply, smul_apply, smul_eq_mul, mul_add] at hex_e0
        rw [hlhs, hrhs1, hint_eval] at hex_e0; linarith
      have hS_inc : S (i.1 + 1) - S i.1 =
          ∫ l in halfLogSNR α σ (t i.castSucc)..halfLogSNR α σ (t i.succ),
            Real.exp (-l) * (α (1 / 4) * g_ce (halfLogSNR α σ (t i.castSucc))) := by
        rw [hS_step i, add_sub_cancel_left, intervalIntegral.integral_mul_const,
          integral_halfLogSNR_exp_neg_zero (t i.castSucc) hαs_pos (hσ_pos _ hts),
          ← hStep_def α σ t i, ← hg_eq (halfLogSNR α σ (t i.castSucc))]
        have hinv_ti := ht_inv _ hti; dsimp only [α, σ, t_lam] at hinv_ti ⊢; rw [hinv_ti]
      rw [hφ_inc, hS_inc]
      set lam_i := halfLogSNR α σ (t i.castSucc)
      set lam_s := halfLogSNR α σ (t i.succ)
      have hlam_s_i : lam_s ≤ lam_i := hanti hti hts (hmono i.castSucc_lt_succ).le
      rw [← intervalIntegral.integral_sub
          (show IntervalIntegrable (fun l ↦ Real.exp (-l) * (α (1 / 4) * g_ce l)) volume _ _ from
            ((Real.continuous_exp.comp continuous_neg).mul
              (continuous_const.mul hg_cd.continuous)).intervalIntegrable _ _)
          (show IntervalIntegrable (fun l ↦ Real.exp (-l) * (α (1 / 4) * g_ce lam_i)) volume
              _ _ from
            ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable
              _ _),
        intervalIntegral.integral_symm lam_s lam_i, ← intervalIntegral.integral_neg,
        show (fun l ↦ -(Real.exp (-l) * (α (1 / 4) * g_ce l) -
            Real.exp (-l) * (α (1 / 4) * g_ce lam_i))) =
          fun l ↦ Real.exp (-l) * α (1 / 4) * (g_ce lam_i - g_ce l) by ext l; ring]
      have hlam_i_ub : lam_i ≤ halfLogSNR α σ (1 / 4) := hanti ⟨le_rfl, ht₀T.le⟩ hti hti.1
      have hlam_s_lb : halfLogSNR α σ (3 / 4) ≤ lam_s := hanti hts ⟨ht₀T.le, le_rfl⟩ hts.2
      have hmono_int : ∫ l in lam_s..lam_i, (σ (1 / 4) * c_g) * (lam_i - l) ≤
          ∫ l in lam_s..lam_i, Real.exp (-l) * α (1 / 4) * (g_ce lam_i - g_ce l) := by
        refine intervalIntegral.integral_mono_on hlam_s_i
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
          ((((Real.continuous_exp.comp continuous_neg).mul continuous_const).mul
            (continuous_const.sub hg_cd.continuous)).intervalIntegrable _ _) fun l hl ↦ ?_
        have hα0_pos := hα_pos (1 / 4) ⟨le_rfl, ht₀T.le⟩
        have hexp_mul : σ (1 / 4) ≤ Real.exp (-l) * α (1 / 4) := by
          have h1 := mul_le_mul_of_nonneg_right ((exp_neg_halfLogSNR hα0_pos
            (hσ_pos (1 / 4) ⟨le_rfl, ht₀T.le⟩)).symm ▸ Real.exp_le_exp.mpr
              (by linarith [hl.2, hlam_i_ub] : -halfLogSNR α σ (1 / 4) ≤ -l)) hα0_pos.le
          rwa [div_mul_cancel₀ _ hα0_pos.ne'] at h1
        calc (σ (1 / 4) * c_g) * (lam_i - l)
            = σ (1 / 4) * (c_g * (lam_i - l)) := by ring
          _ ≤ (Real.exp (-l) * α (1 / 4)) * (g_ce lam_i - g_ce l) :=
              mul_le_mul hexp_mul (hg_mono l lam_i (hlam_s_lb.trans hl.1) hl.2 hlam_i_ub)
                (mul_nonneg hcg_pos.le (sub_nonneg.mpr hl.2))
                (mul_nonneg (Real.exp_pos _).le hα0_pos.le)
          _ = Real.exp (-l) * α (1 / 4) * (g_ce lam_i - g_ce l) := by ring
      refine le_trans ?_ hmono_int
      rw [intervalIntegral.integral_const_mul,
        integral_comp_sub_left (fun y : ℝ ↦ y) lam_i, sub_self,
        show (∫ y in (0 : ℝ)..lam_i - lam_s, y) = (lam_i - lam_s) ^ 2 / 2 by simp,
        show (lam_i - lam_s) ^ 2 = (hMax hM α σ t) ^ 2 by
          rw [show lam_i - lam_s = -(hStep α σ t i) by
              dsimp only [lam_i, lam_s]; rw [hStep_def]; ring,
            neg_sq, hstep_eq i, hmax_eq, div_pow, div_pow, sq_abs]]
      exact (by ring : σ (1 / 4) * c_g / 2 * hMax hM α σ t ^ 2 =
        σ (1 / 4) * c_g * (hMax hM α σ t ^ 2 / 2)).le
    have hsum_gap : ∀ m (hm : m ≤ M),
        (m : ℝ) * (((σ (1 / 4) * c_g) / 2) * (hMax hM α σ t) ^ 2) ≤
          φ_ce (t ⟨m, Nat.lt_succ_of_le hm⟩) - S m := by
      intro m hm
      induction m with
      | zero => simp [ht0_eq, S, φ_ce]
      | succ m ih =>
        have hm_lt : m < M := Nat.lt_of_succ_le hm
        have hgi : (σ (1 / 4) * c_g / 2) * hMax hM α σ t ^ 2 ≤
            (φ_ce (t ⟨m + 1, Nat.lt_succ_of_le hm⟩) -
              φ_ce (t ⟨m, Nat.lt_succ_of_le hm_lt.le⟩)) - (S (m + 1) - S m) :=
          hstep_gap ⟨m, hm_lt⟩
        push_cast; linarith [ih hm_lt.le]
    have hM_gap := hsum_gap M le_rfl
    rw [show (⟨M, Nat.lt_succ_of_le le_rfl⟩ : Fin (M + 1)) = Fin.last M from rfl, htM_eq,
      show (M : ℝ) * (((σ (1 / 4) * c_g) / 2) * (hMax hM α σ t) ^ 2) =
        (σ (1 / 4) * c_g * H / 2) * hMax hM α σ t by
        rw [hmax_eq]; have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'; field_simp; ring]
      at hM_gap
    have hαT := hα_pos (3 / 4) ⟨ht₀T.le, le_rfl⟩
    have heval : ((run (Fin.last M)).1 - a_x_ce (3 / 4)) (EuclideanSpace.single 0 1) =
        (S M - φ_ce (3 / 4)) / α (3 / 4) := by
      have hr := hrun_S (Fin.last M); rw [htM_eq, Fin.val_last] at hr; rw [sub_apply, hr]
      simp only [a_x_ce, add_apply, smul_apply, smul_eq_mul, hb1_e0, hb0_e0,
        mul_zero, mul_one, zero_add]; ring
    have hnorm_lb :
        (φ_ce (3 / 4) - S M) / α (3 / 4) ≤ ‖(run (Fin.last M)).1 - a_x_ce (3 / 4)‖ := by
      have h1 := ((run (Fin.last M)).1 - a_x_ce (3 / 4)).le_opNorm (EuclideanSpace.single 0 1)
      rw [show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 from by simp [PiLp.norm_single],
        mul_one, heval, Real.norm_eq_abs] at h1
      exact ((by ring : (φ_ce (3 / 4) - S M) / α (3 / 4) =
        -((S M - φ_ce (3 / 4)) / α (3 / 4))) ▸ neg_le_abs _).trans h1
    exact ⟨ht0_eq, htM_eq, hmono, hgrid_le, (le_of_eq (by ring)).trans
      ((div_le_div_of_nonneg_right hM_gap hαT.le).trans hnorm_lb)⟩
  have hC₁_ub : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {M : ℕ} (hM : 1 ≤ M),
      let t := uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M
      let run := adjointDEIS1Run α σ ε_ce 0 0 t (fun k ↦ x_ce (t k)) a_x0
      ‖(run (Fin.last M)).1 - a_x_ce (3 / 4)‖ ≤ C₁ * hMax hM α σ t := by
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := adjointDEIS1_global_convergence_approx (L_J := 0) (C_x := 0)
      (C_grid := H) ht₀T hα_diff hσ_diff hα_pos hσ_pos hanti hlam'_cont ht_inv ht_cont
      hε_ce_diff hJ_ce_cont ha_x0_eq ha_z0_eq ha_z0_eq ha_x ha_z ha_θ hVx_diff hVz_diff hVθ_diff
      hVx'_cont hVz'_cont hVθ'_cont le_rfl le_rfl hH_pos.le hL_J_ce
    refine ⟨C₁, hC₁_nn, fun {M} hM ↦ ?_⟩
    obtain ⟨ht0_eq, htM_eq, hmono, _, _, hgrid_le, _⟩ := uniformLogSNRGrid_props hM ht₀ ht₀T
    exact (hC₁ hM _ (fun k ↦ x_ce (uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M k))
      ht0_eq htM_eq hmono hgrid_le (fun _ ↦ by simp [x_ce])).1
  refine ⟨hε_ce_diff, hJ_ce_cont, hL_J_ce, ha_x0_eq, ha_z0_eq, ha_x, ha_z, ha_θ,
    hVx_diff, hVx'_cont, hVz_diff, hVz'_cont, hVθ_diff, hVθ'_cont, hC₁_ub, hc₀_lb, ?_⟩
  rintro ⟨C, hC_bound⟩
  obtain ⟨c₀', hc₀'_pos, hc₀'_all⟩ := hc₀_lb
  let M : ℕ := max 1 (Nat.ceil (C * H / c₀') + 1)
  have hM : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_gt : C * H / c₀' < (M : ℝ) := by
    have h1 : C * H / c₀' ≤ Nat.ceil (C * H / c₀') := Nat.le_ceil _
    have h2 : ((Nat.ceil (C * H / c₀') + 1 : ℕ) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2; linarith
  obtain ⟨_, _, _, _, hmax_eq, _, _⟩ := uniformLogSNRGrid_props hM ht₀ ht₀T
  obtain ⟨_, _, _, _, hlow⟩ := hc₀'_all hM
  have hhm_pos : 0 < hMax hM α σ (uniformLogSNRGrid α σ t_lam (1 / 4) (3 / 4) M) := by
    rw [hmax_eq]; exact div_pos hH_pos hM_pos
  have hdiv : c₀' ≤ C * (H / (M : ℝ)) := by
    rw [← hmax_eq]
    exact le_of_mul_le_mul_right ((hlow.trans (hC_bound hM)).trans_eq (by rw [sq, ← mul_assoc]))
      hhm_pos
  have hmul : c₀' * (M : ℝ) ≤ C * H := by
    have h1 := mul_le_mul_of_nonneg_right hdiv hM_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hM_pos.ne'] at h1
  linarith [(div_lt_iff₀' hc₀'_pos).mp hM_gt]

end FirstOrderCounterexample

end Papers.arxiv_2405_15020
