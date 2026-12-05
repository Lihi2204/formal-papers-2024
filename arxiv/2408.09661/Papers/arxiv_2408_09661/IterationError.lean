module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v1, https://arxiv.org/abs/2408.09661v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.EBSASpecs
public import Papers.arxiv_2408_09661.SmoothingError

/-!
# EBSA Iterate Approximation Error Bounds

Quantitative iterate error estimates (Theorem 4.2, equations `(\ref{serr-1})` and
`(\ref{serr-2})`, with the Lemma 3.2 $\sqrt{m}$ repair) between $(y_{k+1}, s_{k+1})$ and both
$(y_{r_k}^{\rho_k}(x_k), s_{r_k}^{\rho_k}(x_k))$ and $(y(x_k), u(x_k))$, together with monotone
convergence of $\rho_k$ and stepwise $K_1$ norm bounds.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.IsEBSARun.antitone_ρ`,
  `BilevelProblem.IsEBSARun.exists_tendsto_ρ`: monotone convergence of $\rho_k \to \bar{\rho}$.
- `Papers.arxiv_2408_09661.BilevelProblem.IsEBSARun.norm_sbalMapC_le_of_inK1`,
  `BilevelProblem.IsEBSARun.norm_s_succ_sub_le_of_inK1`: stepwise $K_1$ residual and multiplier
  step estimates.
- `Papers.arxiv_2408_09661.BilevelProblem.norm_iterate_sub_smoothing_sol_le`,
  `BilevelProblem.eventually_err_solu_r_of_subseq`: Theorem 4.2 (`(\ref{serr-1})` and repaired
  `(\ref{serr-2})`).

## Source correspondence

- `arXiv:2408.09661v1`, Section 4.1 (`Theorem \ref{err-solu-r}`, lines 2300-2344).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sol (l m : ℕ) := WithLp 2 (Euc l × Euc m)

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Monotone Convergence of $\rho_k$ and Stepwise $K_1$ Estimates -/

/-- The lower-level augmented Lagrangian penalty sequence $\rho_k$ is monotone nonincreasing. -/
theorem IsEBSARun.antitone_ρ {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) :
    Antitone tr.ρ := antitone_nat_of_succ_le fun k ↦ by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hcfgD := (EBSASettings.wellFormed_def cfg).mp hcfg
  by_cases hK : tr.inK1 P k
  · rw [(hrunD.2.2.2.2 k hK).2.2.1]
  · rw [(hrunD.2.2.2.1 k hK).2.1]
    exact max_le (hrun.ρ_mem_Icc hcfg k).1 (mul_le_of_le_one_left (hrun.ρ_pos hcfg k).le
      hcfgD.2.2.2.2.2.2.2.1.le)

/-- Since $\rho_k$ is nonincreasing and bounded below by $\bar{\rho} > 0$, it converges to a
limit $\bar{\rho}^* \in [\bar{\rho}, \rho_0]$. -/
theorem IsEBSARun.exists_tendsto_ρ {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) :
    ∃ ρLim ∈ Set.Icc cfg.ρBar (tr.ρ 0), Tendsto tr.ρ atTop (𝓝 ρLim) := by
  refine ⟨⨅ k : ℕ, tr.ρ k, ⟨le_ciInf fun k ↦ (hrun.ρ_mem_Icc hcfg k).1,
    ciInf_le ⟨cfg.ρBar, by rintro _ ⟨k, rfl⟩; exact (hrun.ρ_mem_Icc hcfg k).1⟩ 0⟩, ?_⟩
  exact tendsto_atTop_ciInf (hrun.antitone_ρ hcfg)
    ⟨cfg.ρBar, by rintro _ ⟨k, rfl⟩; exact (hrun.ρ_mem_Icc hcfg k).1⟩

/-- For $k \in K_1$, $\|C^{r_k,\rho_k}(x_k, y_{k+1}, s_k)\| \le \sqrt{2}\,\gamma_k$. -/
theorem IsEBSARun.norm_sbalMapC_le_of_inK1 {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed)
    {k : ℕ} (hK : tr.inK1 P k) :
    ‖P.sbalMapC (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ≤
      Real.sqrt 2 * tr.γ k := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hγ := (hrun.γ_pos hcfg k).le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [sbalMapC_def, WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
  have hphi := pow_le_pow_left₀ (norm_nonneg _) (hrunD.2.1 k) 2
  have hpsi := pow_le_pow_left₀ (norm_nonneg _) (EBSASequence.inK1_iff.mp hK) 2
  change ‖P.sbalPhi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ^ 2 +
      ‖P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ^ 2 ≤ _
  linarith

/-- For $k \in K_1$, $\|s_{k+1} - s_k\| \le \gamma_k / \bar{\rho}$. -/
theorem IsEBSARun.norm_s_succ_sub_le_of_inK1 {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed)
    {k : ℕ} (hK : tr.inK1 P k) :
    ‖tr.s (k + 1) - tr.s k‖ ≤ tr.γ k / cfg.ρBar := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hρk := hrun.ρ_pos hcfg k
  have hρBar := ((EBSASettings.wellFormed_def cfg).mp hcfg).2.2.2.2.2.2.2.2.1
  have hdiff : tr.s (k + 1) - tr.s k =
      (tr.ρ k)⁻¹ • P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) := by
    ext i
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, (hrunD.2.2.2.2 k hK).2.2.2.1,
      hrunD.2.2.1 k i, sbalPsi_apply, P.sbalZ_add_lowerIneq_eq_sub]
    field_simp [hρk.ne']
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρk, ← div_eq_inv_mul]
  exact div_le_div₀ (hrun.γ_pos hcfg k).le (EBSASequence.inK1_iff.mp hK) hρBar
    (hrun.ρ_mem_Icc hcfg k).1

/-! ### Theorem 4.2: Iterate Error Bounds -/

private lemma factor_five_fourths_sqrt_two_le_two : (5 / 4 : ℝ) * Real.sqrt 2 ≤ 2 := by
  calc (5 / 4 : ℝ) * Real.sqrt 2 = Real.sqrt ((5 / 4 : ℝ) ^ 2 * 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

private lemma kkt_root_err_factor_le (m : ℕ) {C ρBar ρ₀ ρ r : ℝ} (hC : 0 ≤ C)
    (hρBar : 0 < ρBar) (hr : 0 ≤ r) (hρ_lo : ρBar ≤ ρ) (hρ_hi : ρ ≤ ρ₀) :
    (Real.sqrt m + (m : ℝ) * C / ρ) * Real.sqrt (r * ρ) ≤
      (Real.sqrt (m * ρ₀) + (m : ℝ) * C / Real.sqrt ρBar) * Real.sqrt r := by
  have hρ : 0 < ρ := lt_of_lt_of_le hρBar hρ_lo
  have hρ₀ : 0 < ρ₀ := lt_of_lt_of_le hρ hρ_hi
  rw [Real.sqrt_mul hr, Real.sqrt_mul (Nat.cast_nonneg m), add_mul, add_mul]
  refine add_le_add ?_ ?_
  · calc Real.sqrt m * (Real.sqrt r * Real.sqrt ρ) =
          (Real.sqrt m * Real.sqrt ρ) * Real.sqrt r := by ring
      _ ≤ (Real.sqrt m * Real.sqrt ρ₀) * Real.sqrt r := by
          have hsq : Real.sqrt ρ ≤ Real.sqrt ρ₀ := Real.sqrt_le_sqrt hρ_hi
          gcongr
  · have hdiv : ((m : ℝ) * C / ρ) * Real.sqrt ρ = (m : ℝ) * C / Real.sqrt ρ := by
      calc ((m : ℝ) * C / ρ) * Real.sqrt ρ =
            ((m : ℝ) * C * Real.sqrt ρ) / (Real.sqrt ρ * Real.sqrt ρ) := by
              rw [div_mul_eq_mul_div, Real.mul_self_sqrt hρ.le]
        _ = (m : ℝ) * C / Real.sqrt ρ := by
              field_simp [(Real.sqrt_pos.mpr hρ).ne']
    calc ((m : ℝ) * C / ρ) * (Real.sqrt r * Real.sqrt ρ) =
          (((m : ℝ) * C / ρ) * Real.sqrt ρ) * Real.sqrt r := by ring
      _ = ((m : ℝ) * C / Real.sqrt ρ) * Real.sqrt r := by rw [hdiv]
      _ ≤ ((m : ℝ) * C / Real.sqrt ρBar) * Real.sqrt r := by
          have hsq : Real.sqrt ρBar ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hρ_lo
          gcongr

/-- Local form of **Theorem 4.2**: inside a neighborhood of a strongly
regular KKT point $(\bar{x}, \bar{y}, \bar{u})$ with uniform inverse bound constant $\mu$, every
inner-accepted iterate $k \in K_1$ whose $(y_{k+1}, s_k)$ is within $\eta_1$ of $(y_{r_k}^{\rho_k}
(x_k), s_{r_k}^{\rho_k}(x_k))$ satisfies `(\ref{serr-1})` and repaired `(\ref{serr-2})`. -/
theorem norm_iterate_sub_smoothing_sol_le (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {L C : ℝ} (hbounds : P.HasLowerSmoothnessBounds L C)
    {cfg : EBSASettings} {tr : EBSASequence d l m p q} (hcfg : cfg.WellFormed)
    (hrun : P.IsEBSARun cfg tr) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)} {δ ρBar μ : ℝ}
    {yKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {uKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hinv : P.HasUniformInverseBound xBar yKkt uKkt δ ρBar μ)
    (hkkt_bar : yKkt xBar = yBar ∧ uKkt xBar = uBar)
    (hkkt_cont : ContinuousAt (fun x ↦ WithLp.toLp 2 (yKkt x, uKkt x)) xBar)
    (hkkt_on : ∀ x ∈ Metric.ball xBar δ, P.IsLowerKKT x (yKkt x) (uKkt x))
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_zero : ∀ ρ : ℝ, 0 < ρ →
      WithLp.toLp 2 ((0 : ℝ), ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, ySm 0 ρ x = yKkt x ∧ sSm 0 ρ x = uKkt x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε') :
    ∃ δ₁ > (0 : ℝ), ∃ η₁ > (0 : ℝ), δ₁ ≤ δ ∧ ∀ k : ℕ, tr.inK1 P k →
      WithLp.toLp 2 (tr.r k, tr.ρ k) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
      tr.x k ∈ Metric.ball xBar δ₁ →
      ‖WithLp.toLp 2 (tr.y (k + 1), tr.s k) -
        WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
          sSm (tr.r k) (tr.ρ k) (tr.x k))‖ < η₁ →
      ‖WithLp.toLp 2 (tr.y (k + 1), tr.s (k + 1)) -
          WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
            sSm (tr.r k) (tr.ρ k) (tr.x k))‖ ≤
        (2 * μ + 1 / cfg.ρBar) * tr.γ k ∧
      ‖WithLp.toLp 2 (tr.y (k + 1), tr.s (k + 1)) -
          WithLp.toLp 2 (yKkt (tr.x k), uKkt (tr.x k))‖ ≤
        (2 * μ + 1 / cfg.ρBar) * tr.γ k +
          2 * μ * (Real.sqrt (m * tr.ρ 0) + (m : ℝ) * C / Real.sqrt cfg.ρBar) *
            Real.sqrt (tr.r k) := by
  have hinv' := hinv; rw [P.hasUniformInverseBound_def] at hinv'
  rcases hinv' with ⟨_, hρBar, hμ, _, _⟩
  obtain ⟨η₀, hη₀, hstab⟩ := P.norm_sub_root_le_of_norm_sbalMapC_factor hsmooth hbounds hinv
    hkkt_bar (by norm_num : (1 : ℝ) < 5 / 4)
  obtain ⟨δ', hδ', hδ'_δ, hthm33⟩ := P.norm_smoothing_sol_sub_kkt_sol_le hsmooth hbounds hinv
    hkkt_bar hkkt_cont hkkt_on hsm_on hsm_zero hsm_tend
  obtain ⟨η_sm, hη_sm, hsm_b⟩ := hsm_tend (δ / 4) (by positivity)
  let δ₁ : ℝ := min (min δ' (ρBar / 2)) (min (δ / 4) η_sm)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min hδ' (half_pos hρBar)) (lt_min (by positivity) hη_sm)
  refine ⟨δ₁, hδ₁, η₀, hη₀, (min_le_left _ _).trans ((min_le_left _ _).trans hδ'_δ), ?_⟩
  intro k hK hrρ_mem hx_mem hclose
  have hrk := hrun.r_pos hcfg k; have hρk := hrun.ρ_pos hcfg k
  have hrρ_min : WithLp.toLp 2 (tr.r k, tr.ρ k) ∈
      Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) (min δ (ρBar / 2)) :=
    Metric.ball_subset_ball (le_min ((min_le_left _ _).trans ((min_le_left _ _).trans hδ'_δ))
      ((min_le_left _ _).trans (min_le_right _ _))) hrρ_mem
  have hrρ_sm : WithLp.toLp 2 (tr.r k, tr.ρ k) ∈
      Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η_sm :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hrρ_mem
  have hr_lt : tr.r k < η_sm := by
    have h1 : |tr.r k - 0| ≤ ‖WithLp.toLp 2 (tr.r k, tr.ρ k) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ := by
      simpa [Real.norm_eq_abs] using
        WithLp.norm_fst_le (x := WithLp.toLp 2 (tr.r k, tr.ρ k) - WithLp.toLp 2 ((0 : ℝ), ρBar))
    have hrρ_norm : ‖WithLp.toLp 2 (tr.r k, tr.ρ k) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ < η_sm := by
      simpa [Metric.mem_ball, dist_eq_norm] using hrρ_sm
    have h2 := h1.trans_lt hrρ_norm
    rwa [sub_zero, abs_of_pos hrk] at h2
  have hx_sm : tr.x k ∈ Metric.ball xBar η_sm :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx_mem
  have hys_b := hsm_b (tr.r k) (tr.ρ k) hrk hr_lt hρk hrρ_sm (tr.x k) hx_sm
  have hx_q : ‖tr.x k - xBar‖ < δ / 4 := by
    have hx_d : ‖tr.x k - xBar‖ < δ₁ := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hx_mem
    exact hx_d.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxys_ball : WithLp.toLp 2 (tr.x k, WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
      sSm (tr.r k) (tr.ρ k) (tr.x k))) ∈
      Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) (δ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, show WithLp.toLp 2 (tr.x k, WithLp.toLp 2
        (ySm (tr.r k) (tr.ρ k) (tr.x k), sSm (tr.r k) (tr.ρ k) (tr.x k))) -
        WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar)) = WithLp.toLp 2 (tr.x k - xBar,
        WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k), sSm (tr.r k) (tr.ρ k) (tr.x k)) -
        WithLp.toLp 2 (yBar, uBar)) from lpInj rfl rfl]
    exact (lpNormLe _ _).trans_lt (by linarith)
  have hC0 := hsm_on (tr.r k) (tr.ρ k) hrk hρk
    (Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans hδ'_δ)) hrρ_mem)
    (tr.x k) (Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans hδ'_δ))
      hx_mem)
  have hst := hstab hrk hρk hrρ_min hxys_ball hC0 hclose
  have hys_k : ‖WithLp.toLp 2 (tr.y (k + 1), tr.s k) -
      WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
        sSm (tr.r k) (tr.ρ k) (tr.x k))‖ ≤ 2 * μ * tr.γ k := by
    have hCbd := hrun.norm_sbalMapC_le_of_inK1 hcfg hK
    have hγ := (hrun.γ_pos hcfg k).le
    calc ‖WithLp.toLp 2 (tr.y (k + 1), tr.s k) - WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
          sSm (tr.r k) (tr.ρ k) (tr.x k))‖
        ≤ (5 / 4 : ℝ) * μ * ‖P.sbalMapC (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ :=
          hst
      _ ≤ (5 / 4 : ℝ) * μ * (Real.sqrt 2 * tr.γ k) := mul_le_mul_of_nonneg_left hCbd (by positivity)
      _ = ((5 / 4 : ℝ) * Real.sqrt 2) * (μ * tr.γ k) := by ring
      _ ≤ 2 * (μ * tr.γ k) :=
          mul_le_mul_of_nonneg_right factor_five_fourths_sqrt_two_le_two (by positivity)
      _ = 2 * μ * tr.γ k := by ring
  have hs_k : ‖WithLp.toLp 2 ((0 : Euc l), tr.s (k + 1) - tr.s k)‖ ≤ tr.γ k / cfg.ρBar := by
    rw [WithLp.norm_toLp_snd]; exact hrun.norm_s_succ_sub_le_of_inK1 hcfg hK
  have hserr1 : ‖WithLp.toLp 2 (tr.y (k + 1), tr.s (k + 1)) -
      WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
        sSm (tr.r k) (tr.ρ k) (tr.x k))‖ ≤ (2 * μ + 1 / cfg.ρBar) * tr.γ k := by
    have hsplit : WithLp.toLp 2 (tr.y (k + 1), tr.s (k + 1)) -
        WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k), sSm (tr.r k) (tr.ρ k) (tr.x k)) =
        (WithLp.toLp 2 (tr.y (k + 1), tr.s k) - WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
          sSm (tr.r k) (tr.ρ k) (tr.x k))) +
        WithLp.toLp 2 ((0 : Euc l), tr.s (k + 1) - tr.s k) := lpInj (by simp) (by simp)
    rw [hsplit]
    exact (norm_add_le _ _).trans (by
      calc ‖WithLp.toLp 2 (tr.y (k + 1), tr.s k) - WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k),
              sSm (tr.r k) (tr.ρ k) (tr.x k))‖ +
            ‖WithLp.toLp 2 ((0 : Euc l), tr.s (k + 1) - tr.s k)‖
          ≤ 2 * μ * tr.γ k + tr.γ k / cfg.ρBar := add_le_add hys_k hs_k
        _ = (2 * μ + 1 / cfg.ρBar) * tr.γ k := by ring)
  refine ⟨hserr1, ?_⟩
  have h33 := hthm33 (tr.r k) (tr.ρ k) hrk.le hρk
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hrρ_mem)
    (tr.x k) (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx_mem)
  have hC := (P.hasLowerSmoothnessBounds_def L C).mp hbounds |>.2.1.le
  have hρBar_pos := ((EBSASettings.wellFormed_def cfg).mp hcfg).2.2.2.2.2.2.2.2.1
  have hρ_icc := hrun.ρ_mem_Icc hcfg k
  rw [mul_assoc (2 * μ)] at h33
  have h33' : ‖WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k), sSm (tr.r k) (tr.ρ k) (tr.x k)) -
        WithLp.toLp 2 (yKkt (tr.x k), uKkt (tr.x k))‖ ≤
      2 * μ * (Real.sqrt (m * tr.ρ 0) + (m : ℝ) * C / Real.sqrt cfg.ρBar) * Real.sqrt (tr.r k) :=
    calc ‖WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k), sSm (tr.r k) (tr.ρ k) (tr.x k)) -
            WithLp.toLp 2 (yKkt (tr.x k), uKkt (tr.x k))‖
        ≤ 2 * μ * ((Real.sqrt m + (m : ℝ) * C / tr.ρ k) * Real.sqrt (tr.r k * tr.ρ k)) := h33
      _ ≤ 2 * μ * ((Real.sqrt (m * tr.ρ 0) + (m : ℝ) * C / Real.sqrt cfg.ρBar) *
            Real.sqrt (tr.r k)) :=
          mul_le_mul_of_nonneg_left
            (kkt_root_err_factor_le m hC hρBar_pos hrk.le hρ_icc.1 hρ_icc.2) (by positivity)
      _ = 2 * μ * (Real.sqrt (m * tr.ρ 0) + (m : ℝ) * C / Real.sqrt cfg.ρBar) *
            Real.sqrt (tr.r k) := by ring
  have htri : WithLp.toLp 2 (tr.y (k + 1), tr.s (k + 1)) -
      WithLp.toLp 2 (yKkt (tr.x k), uKkt (tr.x k)) =
      (WithLp.toLp 2 (tr.y (k + 1), tr.s (k + 1)) -
        WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k), sSm (tr.r k) (tr.ρ k) (tr.x k))) +
      (WithLp.toLp 2 (ySm (tr.r k) (tr.ρ k) (tr.x k), sSm (tr.r k) (tr.ρ k) (tr.x k)) -
        WithLp.toLp 2 (yKkt (tr.x k), uKkt (tr.x k))) := by abel
  rw [htri]; exact (norm_add_le _ _).trans (add_le_add hserr1 h33')

/-- Subsequential form of **Theorem 4.2**: along any convergent
$K_1$-subsequence $(x_{\varphi(j)}, y_{\varphi(j)+1}, s_{\varphi(j)+1}) \to
(\bar{x}, \bar{y}, \bar{u})$ at a strongly regular lower-level KKT point, $s_{\varphi(j)} \to
\bar{u}$ and both error bounds `(\ref{serr-1})` and repaired `(\ref{serr-2})` hold eventually. -/
theorem eventually_err_solu_r_of_subseq (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {L C : ℝ} (hbounds : P.HasLowerSmoothnessBounds L C)
    {cfg : EBSASettings} {tr : EBSASequence d l m p q} (hcfg : cfg.WellFormed)
    (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ) (hK1 : ∀ j, tr.inK1 P (φ j))
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ (δ μ ρLim : ℝ) (yKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
      (uKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
      (ySm sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → _),
      0 < δ ∧ 0 < μ ∧ ρLim ∈ Set.Icc cfg.ρBar (tr.ρ 0) ∧ Tendsto tr.ρ atTop (𝓝 ρLim) ∧
      (yKkt xBar = yBar ∧ uKkt xBar = uBar) ∧
      (∀ x ∈ Metric.ball xBar δ, P.IsLowerKKT x (yKkt x) (uKkt x)) ∧
      (∀ r ρ : ℝ, 0 ≤ r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρLim)) δ →
        ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0) ∧
      ∀ᶠ j in atTop,
        ‖WithLp.toLp 2 (tr.y (φ j + 1), tr.s (φ j + 1)) -
            WithLp.toLp 2 (ySm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)),
              sSm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)))‖ ≤
          (2 * μ + 1 / cfg.ρBar) * tr.γ (φ j) ∧
        ‖WithLp.toLp 2 (tr.y (φ j + 1), tr.s (φ j + 1)) -
            WithLp.toLp 2 (yKkt (tr.x (φ j)), uKkt (tr.x (φ j)))‖ ≤
          (2 * μ + 1 / cfg.ρBar) * tr.γ (φ j) +
            2 * μ * (Real.sqrt (m * tr.ρ 0) + (m : ℝ) * C / Real.sqrt cfg.ρBar) *
              Real.sqrt (tr.r (φ j)) := by
  obtain ⟨ρLim, hρLim_mem, hρ_lim⟩ := hrun.exists_tendsto_ρ hcfg
  have hρLim_pos : 0 < ρLim :=
    lt_of_lt_of_le ((EBSASettings.wellFormed_def cfg).mp hcfg).2.2.2.2.2.2.2.2.1 hρLim_mem.1
  obtain ⟨δ₀, hδ₀, ε₀, hε₀, _, yKkt, uKkt, hkkt_bar, hLip_kkt, hkkt_on⟩ :=
    P.exists_local_kkt_solution_mapping hsmooth hkkt hsr
  have hkkt_cont : ContinuousAt (fun x ↦ WithLp.toLp 2 (yKkt x, uKkt x)) xBar :=
    hLip_kkt.continuousOn.continuousAt (Metric.ball_mem_nhds xBar hδ₀)
  obtain ⟨δ_i, hδ_i, μ, hμ, hinv_i⟩ := P.hasUniformInverseBound_of_hasLowerStrongRegularity
    hsmooth hkkt hsr hρLim_pos hkkt_bar hkkt_cont
  obtain ⟨δ_s, hδ_s, _, _, Ks, ySm, sSm, hsm_bar, hsm_sol, hsm_lip, _⟩ :=
    P.exists_smoothing_solution_mapping hsmooth hkkt hsr hρLim_pos
  let δ := min δ₀ (min δ_i (min δ_s (ε₀ / ((Ks : ℝ) + 1))))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ_i (lt_min hδ_s (div_pos hε₀ (by positivity))))
  have hinv : P.HasUniformInverseBound xBar yKkt uKkt δ ρLim μ := by
    rw [P.hasUniformInverseBound_def] at hinv_i ⊢
    refine ⟨hδ, hρLim_pos, hμ,
      fun x hx W hW ↦ hinv_i.2.2.2.1 x
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) W hW,
      fun r ρ hr hρ hrρ xys hxys ↦ hinv_i.2.2.2.2 r ρ hr hρ
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hrρ) xys
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hxys)⟩
  have hkkt_on' : ∀ x ∈ Metric.ball xBar δ, P.IsLowerKKT x (yKkt x) (uKkt x) := fun x hx ↦
    (hkkt_on x (Metric.ball_subset_ball (min_le_left _ _) hx)).2.1
  have hsm_on' : ∀ r ρ : ℝ, 0 ≤ r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρLim)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0 :=
    fun r ρ hr hρ hrρ x hx ↦ (hsm_sol r ρ hr hρ
      (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))) hrρ) x
      (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))) hx)).2.1
  have hsm_zero : ∀ ρ : ℝ, 0 < ρ →
      WithLp.toLp 2 ((0 : ℝ), ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρLim)) δ →
      ∀ x ∈ Metric.ball xBar δ, ySm 0 ρ x = yKkt x ∧ sSm 0 ρ x = uKkt x := by
    intro ρ hρ hrρ x hx
    have hrρ_s := Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))) hrρ
    have hx_s := Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))) hx
    have hx_0 := Metric.ball_subset_ball (min_le_left _ _) hx
    have hsol := hsm_sol 0 ρ le_rfl hρ hrρ_s x hx_s
    have hC0 := (P.sbalMapC_eq_zero_iff le_rfl hρ x (ySm 0 ρ x) (sSm 0 ρ x)).mp hsol.2.1
    have hkkt_sm : P.IsLowerKKT x (ySm 0 ρ x) (sSm 0 ρ x) := P.isLowerKKT_iff_gradient.mpr
      ⟨fun i ↦ (hC0.2 i).1, fun i ↦ (hC0.2 i).2.1, fun i ↦ by simpa using (hC0.2 i).2.2, hC0.1⟩
    have hx_eps : ‖x - xBar‖ < ε₀ / ((Ks : ℝ) + 1) :=
      (dist_eq_norm x xBar ▸ Metric.mem_ball.mp hx).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hball_eps : WithLp.toLp 2 (ySm 0 ρ x, sSm 0 ρ x) ∈
        Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε₀ := by
      have hb := hsm_bar ρLim hρLim_pos (Metric.mem_ball_self hδ_s)
      have hl := hsm_lip 0 0 ρ ρLim le_rfl le_rfl hρ hρLim_pos hrρ_s (Metric.mem_ball_self hδ_s)
        x xBar hx_s (Metric.mem_ball_self hδ_s)
      rw [hb.1, hb.2, Real.sqrt_zero, sub_self, abs_zero, add_zero] at hl
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖WithLp.toLp 2 (ySm 0 ρ x, sSm 0 ρ x) - WithLp.toLp 2 (yBar, uBar)‖
          ≤ (Ks : ℝ) * ‖x - xBar‖ := hl
        _ ≤ ((Ks : ℝ) + 1) * ‖x - xBar‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < ((Ks : ℝ) + 1) * (ε₀ / ((Ks : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hx_eps (by positivity)
        _ = ε₀ := mul_div_cancel₀ ε₀ (by positivity)
    exact (hkkt_on x hx_0).2.2.1 (ySm 0 ρ x) (sSm 0 ρ x) hball_eps hkkt_sm
  have hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρLim)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε' := by
    intro ε' hε'
    let t : ℝ := ε' / (2 * ((Ks : ℝ) + 1))
    have ht : 0 < t := by positivity
    refine ⟨min δ_s (min t (t ^ 2)), lt_min hδ_s (lt_min ht (sq_pos_of_pos ht)),
      fun r ρ hr hrt hρ hrρ x hx ↦ ?_⟩
    have hx_ds := Metric.ball_subset_ball (min_le_left _ _) hx
    have hrρ_ds := Metric.ball_subset_ball (min_le_left _ _) hrρ
    have hb := hsm_bar ρLim hρLim_pos (Metric.mem_ball_self hδ_s)
    have hl := hsm_lip r 0 ρ ρLim hr.le le_rfl hρ hρLim_pos hrρ_ds (Metric.mem_ball_self hδ_s)
      x xBar hx_ds (Metric.mem_ball_self hδ_s)
    rw [hb.1, hb.2, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
    have hx_t : ‖x - xBar‖ < t :=
      (dist_eq_norm x xBar ▸ Metric.mem_ball.mp hx).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    have hsq_t : Real.sqrt r < t := by
      rw [← Real.sqrt_sq ht.le]
      exact Real.sqrt_lt_sqrt hr.le (hrt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    calc ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖
        ≤ (Ks : ℝ) * (‖x - xBar‖ + Real.sqrt r) := hl
      _ ≤ ((Ks : ℝ) + 1) * (‖x - xBar‖ + Real.sqrt r) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < ((Ks : ℝ) + 1) * (t + t) := mul_lt_mul_of_pos_left (add_lt_add hx_t hsq_t) (by positivity)
      _ = ε' := by dsimp [t]; field_simp [(by positivity : 0 < (Ks : ℝ) + 1)]; ring
  obtain ⟨δ₁, hδ₁, η₁, hη₁, _, herr⟩ := P.norm_iterate_sub_smoothing_sol_le hsmooth hbounds hcfg
    hrun hinv hkkt_bar hkkt_cont hkkt_on' (fun r ρ hr hρ ↦ hsm_on' r ρ hr.le hρ) hsm_zero hsm_tend
  have hInfK1 : Set.Infinite {k | tr.inK1 P k} :=
    (Set.infinite_range_of_injective hφ.injective).mono (by rintro _ ⟨j, rfl⟩; exact hK1 j)
  have hγ_sub := (hrun.tendsto_γ_zero_of_infinite_inK1 hcfg hInfK1).comp hφ.tendsto_atTop
  have hr_sub := (hrun.tendsto_r_zero hcfg).comp hφ.tendsto_atTop
  have hρ_sub := hρ_lim.comp hφ.tendsto_atTop
  have hrρ_sub : Tendsto (fun j ↦ WithLp.toLp 2 (tr.r (φ j), tr.ρ (φ j))) atTop
      (𝓝 (WithLp.toLp 2 ((0 : ℝ), ρLim))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp
      (hr_sub.prodMk_nhds hρ_sub)
  have hs_k_sub : Tendsto (fun j ↦ tr.s (φ j)) atTop (𝓝 uBar) := by
    have hnorm0 : Tendsto (fun j ↦ ‖tr.s (φ j + 1) - tr.s (φ j)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ hrun.norm_s_succ_sub_le_of_inK1 hcfg (hK1 j))
        (by simpa using hγ_sub.div_const cfg.ρBar)
    have hdiff0 : Tendsto (fun j ↦ tr.s (φ j) - tr.s (φ j + 1)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [norm_sub_rev] using hnorm0)
    simpa using hdiff0.add hconv_s
  have hsm_sub : Tendsto (fun j ↦ WithLp.toLp 2 (ySm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)),
      sSm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)))) atTop (𝓝 (WithLp.toLp 2 (yBar, uBar))) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    obtain ⟨η, hη, hηb⟩ := hsm_tend ε' hε'
    filter_upwards [hrρ_sub.eventually (Metric.ball_mem_nhds _ hη),
      hr_sub.eventually (Iio_mem_nhds hη),
      hconv_x.eventually (Metric.ball_mem_nhds _ hη)] with j hrρj hrj hxj
    rw [dist_eq_norm]
    exact hηb _ _ (hrun.r_pos hcfg _) hrj (hrun.ρ_pos hcfg _) hrρj _ hxj
  have hys_sub : Tendsto (fun j ↦ WithLp.toLp 2 (tr.y (φ j + 1), tr.s (φ j))) atTop
      (𝓝 (WithLp.toLp 2 (yBar, uBar))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc l) (Euc m)).symm.continuous.tendsto _).comp
      (hconv_y.prodMk_nhds hs_k_sub)
  have hclose_ev : ∀ᶠ j in atTop,
      ‖WithLp.toLp 2 (tr.y (φ j + 1), tr.s (φ j)) -
        WithLp.toLp 2 (ySm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)),
          sSm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)))‖ < η₁ := by
    have h0 : Tendsto (fun j ↦ WithLp.toLp 2 (tr.y (φ j + 1), tr.s (φ j)) -
        WithLp.toLp 2 (ySm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)),
          sSm (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)))) atTop (𝓝 0) := by
      simpa using hys_sub.sub hsm_sub
    filter_upwards [Metric.tendsto_nhds.mp h0 η₁ hη₁] with j hj
    simpa [Real.dist_eq, dist_zero_right] using hj
  refine ⟨δ, μ, ρLim, yKkt, uKkt, ySm, sSm, hδ, hμ, hρLim_mem, hρ_lim, hkkt_bar, hkkt_on',
    hsm_on', ?_⟩
  filter_upwards [hrρ_sub.eventually (Metric.ball_mem_nhds _ hδ₁),
    hconv_x.eventually (Metric.ball_mem_nhds _ hδ₁), hclose_ev] with j hrρj hxj hc_j
  exact herr (φ j) (hK1 j) hrρj hxj hc_j

end BilevelProblem

end Papers.arxiv_2408_09661

