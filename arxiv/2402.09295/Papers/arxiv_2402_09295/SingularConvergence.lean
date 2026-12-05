module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09295.SingularStepEstimates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Local Convergence of Adaptive Safeguarded Newton-Anderson at Singular Points (Theorem 3.1)

Local convergence analysis of the adaptive $\gamma$-safeguarded depth-$1$ Newton-Anderson
algorithm $\gamma\mathrm{NAA}(\hat{r})$ near a singular root $x^*$ with $\dim N = 1$ and
invertible 2-regularity operator $\hat{D}$ (`arXiv:2402.09295`, Section 3, Theorem 3.1),
formalized under standard Lean axioms.

## Main declarations

- `theorem_convergence_chap3`: Theorem 3.1 (`\label{thm:convergence-chap3}`,
  `\label{range-bd-main-chap3}`, `\label{null-rate-of-convergence-main-chap3}`), proving that
  for sufficiently small $\hat{\sigma} > 0$ and $\hat{\rho} > 0$ (depending on $\hat{\sigma}$),
  the $\gamma\mathrm{NAA}(\hat{r})$ iterates remain in $\hat{W}$ with nonsingular Jacobians,
  satisfy $W_{k+1} \subset \hat{W}$ (and $W_{k+1} \subset W_0$ whenever $\sigma_0 > 0$ and
  $\|e_0\|$ is sufficiently small relative to $\sigma_0$), converge to $x^*$, satisfy the
  quadratic range-component estimate (`\label{range-bd-main-chap3}`), and contract linearly in
  $N$ at rate $\kappa \theta_{k+1}^\lambda$ with $\kappa = 3 / 4 \in (1/2, 1)$
  (`\label{null-rate-of-convergence-main-chap3}`).
- `iterCone_subset_iterCone_zero`: explicit criterion $W_{k+1} \subset W_0$ when
  $\|e_{k+1}\| < \|e_0\|$ and $\sigma_{k+1} \le \sigma_0$.
- `exists_singular_convergence_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` for $f(v_0, v_1) = (v_0^2, v_1)$ at $x^* = 0$ with
  $\hat{r} = 1 / 2$.

## Source correspondence

- Section 3 (`DaPoRe24_ACSE.tex:720-738`), Theorem 3.1 (`\label{thm:convergence-chap3}`),
  Equation (`\label{range-bd-main-chap3}`), and Equation
  (`\label{null-rate-of-convergence-main-chap3}`): `theorem_convergence_chap3`,
  `iterCone_subset_iterCone_zero`.

## Formalization notes

- **Quantifier order for $\hat{\sigma}$ and $\hat{\rho}$ (`DaPoRe24_ACSE.tex:724-725`)**: Theorem
  3.1 requires $\hat{\rho}$ to be sufficiently small depending on $\hat{\sigma}$ (specifically
  $\hat{\rho} \le \hat{\sigma} / (K_\sigma + 1)$). If $\hat{\rho}$ were independent of
  $\hat{\sigma}$, then on $f(x_1, x_2) = (x_1^2, x_2 + x_1^3)$ starting at $x_0 = (\delta, 0)$
  with $\sigma_0 = 0 < \hat{\sigma}$, one Newton step produces $x_1 = (\delta/2, \delta^3/2)$
  with $\sigma_1 = \delta^2$, which exits $\hat{W}$ whenever $\hat{\sigma} < \delta^2$.
- **Cone inclusion $W_{k+1} \subset W_0$ (`DaPoRe24_ACSE.tex:727`)**: Theorem 3.1 writes
  $W_{k+1} \subset W_0$ for all $k \ge 0$, which fails when $\sigma_0 = 0$ (i.e. $x_0 - x^* \in N$,
  whereas $\sigma_1 > 0$ whenever $P_R(x_1 - x^*) \ne 0$) or more generally when
  $\sigma_0 < \sigma_1$. Unconditionally, $\|e_{k+1}\| < \|e_0\|$, $\sigma_{k+1} \le K_\sigma
  \|e_0\| < \hat{\sigma}$, and $W_{k+1} \subset \hat{W}$ hold for all $k \ge 0$, while
  $W_{k+1} \subset W_0$ holds for all $k \ge 0$ whenever $\sigma_0 > 0$ and
  $\|e_0\| \le \sigma_0 / K_\sigma$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2402_09295

section TheoremThreeOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Iterate cone containment (`\label{thm:convergence-chap3}`, `DaPoRe24_ACSE.tex:727`):
whenever $\|x_{k+1} - x^*\| < \|x_0 - x^*\|$ and $\sigma_{k+1} \le \sigma_0$, the iterate cone
$W_{k+1}$ is contained in $W_0$. -/
theorem iterCone_subset_iterCone_zero (A : E →L[ℝ] E) (xStar x0 xk1 : E)
    (hnorm : ‖xk1 - xStar‖ < ‖x0 - xStar‖)
    (hratio : coneRatio A (xk1 - xStar) ≤ coneRatio A (x0 - xStar)) :
    iterCone A xStar (xk1 - xStar) ⊆ iterCone A xStar (x0 - xStar) := by
  intro y hy
  rw [mem_iterCone_iff] at hy ⊢
  exact ⟨lt_trans hy.1 hnorm,
    lt_of_lt_of_le hy.2 (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))⟩

private lemma convergence_chap3_step_induction {f : E → E} {xStar φ₀ : E}
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hφ₀_norm : ‖φ₀‖ = 1)
    (hφ₀_rep : ∀ v : E,
      nullProj (fderiv ℝ f xStar) v = (inner ℝ (nullProj (fderiv ℝ f xStar) v) φ₀) • φ₀ ∧
      ‖nullProj (fderiv ℝ f xStar) v‖ = |inner ℝ (nullProj (fderiv ℝ f xStar) v) φ₀|)
    {rHat C_T C_R C_w c ε₀ sigmaHat rhoHat : ℝ}
    (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1)
    (hCT : 0 < C_T) (hCR : 0 < C_R) (hCw : 0 < C_w) (hc : 0 < c)
    (hε0 : 0 < ε₀) (hε_eighth : ε₀ ≤ 1 / 8)
    (hε_q : rHat * ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2 ≤ (1 + rHat) / 2)
    (hε_κ : ε₀ + 6 * ε₀ / min (1 - rHat) (1 / 2) ≤ 1 / 4)
    (hsigma0 : 0 < sigmaHat) (hsigma_le1 : sigmaHat ≤ 1)
    (hrho0 : 0 < rhoHat)
    (hε_bound : (C_T + 1) * sigmaHat + c * sigmaHat ^ 2 + 2 * c * rhoHat ≤ ε₀)
    (hKσ_rho_lt :
      (16 * C_R * (1 + 8 * C_w) / (1 - (1 + rHat) / 2)) * rhoHat < sigmaHat)
    (hCR_rho_lt : 2 * C_R * rhoHat / (1 - rHat) ≤ 1 / 4)
    (hCR_rho_eighth : C_R * rhoHat ≤ 1 / 8)
    (hexp_of_cone : ∀ {y : E},
      y ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat →
      HasConeStepExpansion f xStar C_T C_R C_w c y)
    {x : ℕ → E}
    (hN0 : nullProj (fderiv ℝ f xStar) (x 0 - xStar) ≠ 0)
    (hcone0 : coneRatio (fderiv ℝ f xStar) (x 0 - xStar) < sigmaHat)
    (hrho0_init : ‖x 0 - xStar‖ < rhoHat)
    (hx1 : x 1 = newtonNext f (x 0))
    (hx_rec : ∀ k : ℕ, 1 ≤ k →
      let w₂ := newtonStep f (x k)
      let w₁ := newtonStep f (x (k - 1))
      x (k + 1) = adaptiveGammaSafeguardStep rHat (x k) (x (k - 1)) w₂ w₁ (na1Gamma w₂ w₁)) :
    let A := fderiv ℝ f xStar
    let q := (1 + rHat) / 2
    let K_σ := 16 * C_R * (1 + 8 * C_w) / (1 - q)
    ∀ k : ℕ,
      x k ∈ singularCone A xStar rhoHat sigmaHat ∧
      IsUnit (fderiv ℝ f (x k)) ∧
      ‖x (k + 1) - xStar‖ < ‖x 0 - xStar‖ ∧
      ‖nullProj A (x (k + 1) - xStar)‖ ≤ (3 / 4 : ℝ) * ‖nullProj A (x k - xStar)‖ ∧
      0 < inner ℝ (nullProj A (x (k + 1) - xStar)) φ₀ *
        inner ℝ (nullProj A (x k - xStar)) φ₀ ∧
      coneRatio A (x (k + 1) - xStar) ≤ K_σ * ‖x 0 - xStar‖ ∧
      x (k + 1) ∈ singularCone A xStar rhoHat sigmaHat ∧
      (‖x k - xStar‖ ≤ ‖x 0 - xStar‖ ∧
        ∀ m ≤ k, ‖nullProj A (x (m + 1) - xStar)‖ ≤ (3 / 4 : ℝ) * ‖nullProj A (x m - xStar)‖) := by
  dsimp only
  let A := fderiv ℝ f xStar
  let q := (1 + rHat) / 2
  let C := 2 * C_R
  let κ := (3 / 4 : ℝ)
  let K_σ := 16 * C_R * (1 + 8 * C_w) / (1 - q)
  have h1r_pos : 0 < 1 - rHat := sub_pos.mpr hrHat1
  have hq1 : q < 1 := by dsimp [q]; linarith only [hrHat1]
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hKσ_pos : 0 < K_σ := by dsimp [K_σ]; positivity
  have he0N_pos : 0 < ‖nullProj A (x 0 - xStar)‖ := norm_pos_iff.mpr hN0
  have hx0_cone : x 0 ∈ singularCone A xStar rhoHat sigmaHat := by
    rw [mem_singularCone_iff, dist_eq_norm]
    exact ⟨hrho0_init, (div_lt_iff₀ he0N_pos).mp hcone0⟩
  have hcone_of_ratio : ∀ {y : E}, ‖y - xStar‖ < rhoHat →
      0 < ‖nullProj A (y - xStar)‖ → coneRatio A (y - xStar) < sigmaHat →
      y ∈ singularCone A xStar rhoHat sigmaHat := by
    intro y hy_norm hyN_pos hy_rat
    rw [mem_singularCone_iff, dist_eq_norm]
    exact ⟨hy_norm, (div_lt_iff₀ hyN_pos).mp hy_rat⟩
  have hstep_from_cones : ∀ {m : ℕ},
      x (m + 1) ∈ singularCone A xStar rhoHat sigmaHat →
      x m ∈ singularCone A xStar rhoHat sigmaHat →
      0 < inner ℝ (nullProj A (x (m + 1) - xStar)) φ₀ *
        inner ℝ (nullProj A (x m - xStar)) φ₀ →
      let w₂ := newtonStep f (x (m + 1))
      let w₁ := newtonStep f (x m)
      let γ := na1Gamma w₂ w₁
      let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
      ‖rangeProj A (x (m + 2) - xStar)‖ ≤
        C * max (|1 - lam * γ| * ‖x (m + 1) - xStar‖ ^ 2) (|lam * γ| * ‖x m - xStar‖ ^ 2) ∧
      0 < inner ℝ (nullProj A (x (m + 2) - xStar)) φ₀ *
        inner ℝ (nullProj A (x (m + 1) - xStar)) φ₀ ∧
      ‖nullProj A (x (m + 2) - xStar)‖ ≤
        κ * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x (m + 1) - xStar)‖ ∧
      coneRatio A (x (m + 2) - xStar) ≤ K_σ * max ‖x (m + 1) - xStar‖ ‖x m - xStar‖ := by
    intro m hxm1 hxm halign
    have hrec := hx_rec (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    have hsb := safeguarded_two_step_bounds hperp hφ₀_norm hφ₀_rep hrHat0 hrHat1
      hCT hCR hCw hc hrho0 hsigma0 hsigma_le1 hε0 hε_eighth hε_q hε_κ hε_bound hxm1 hxm halign
      (hexp_of_cone hxm1) (hexp_of_cone hxm)
    dsimp only at hsb ⊢
    rw [← hrec] at hsb
    exact hsb
  intro k
  induction k with
  | zero =>
    obtain ⟨hf0_unit, _, _, _, hnext0_R, hnext0_N_lo, hnext0_N_hi, _⟩ :=
      (hasConeStepExpansion_iff _ _ _ _ _ _ _).mp (hexp_of_cone hx0_cone)
    have hβ0_sign := (pointwise_cone_step_estimates hperp hφ₀_norm hφ₀_rep hCT hCw hc hrho0
      hsigma0 hsigma_le1 hε0.le (by linarith only [hε_eighth]) hε_bound hx0_cone
      (hexp_of_cone hx0_cone)).2.2.2.2.2.2.2.1
    have he1_norm_lt : ‖x 1 - xStar‖ < ‖x 0 - xStar‖ := by
      rw [hx1]
      calc ‖newtonNext f (x 0) - xStar‖
          ≤ ‖nullProj A (newtonNext f (x 0) - xStar)‖ +
              ‖rangeProj A (newtonNext f (x 0) - xStar)‖ :=
            norm_le_norm_nullProj_add_norm_rangeProj hperp _
        _ ≤ (3 / 4 : ℝ) * ‖nullProj A (x 0 - xStar)‖ + C_R * ‖x 0 - xStar‖ ^ 2 :=
            add_le_add hnext0_N_hi hnext0_R
        _ ≤ (3 / 4 : ℝ) * ‖x 0 - xStar‖ + C_R * (rhoHat * ‖x 0 - xStar‖) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (norm_nullProj_le A _) (by norm_num))
              (mul_le_mul_of_nonneg_left
                (by rw [sq]; exact mul_le_mul_of_nonneg_right hrho0_init.le (norm_nonneg _))
                hCR.le)
        _ = ((3 / 4 : ℝ) + C_R * rhoHat) * ‖x 0 - xStar‖ := by ring
        _ ≤ ((3 / 4 : ℝ) + 1 / 8) * ‖x 0 - xStar‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hCR_rho_eighth]) (norm_nonneg _)
        _ < ‖x 0 - xStar‖ := by
            have he0_pos : 0 < ‖x 0 - xStar‖ :=
              lt_of_lt_of_le he0N_pos (norm_nullProj_le A (x 0 - xStar))
            linarith only [he0_pos]
    have he1N_pos : 0 < ‖nullProj A (x 1 - xStar)‖ := by
      rw [hx1]; exact lt_of_lt_of_le (by positivity) hnext0_N_lo
    have hcone1_le : coneRatio A (x 1 - xStar) ≤ K_σ * ‖x 0 - xStar‖ := by
      rw [hx1, coneRatio_apply, div_le_iff₀ (by rw [← hx1]; exact he1N_pos)]
      have h8_le : 8 * C_R ≤ K_σ := by
        dsimp only [K_σ]; rw [le_div_iff₀ h1q_pos]
        calc (8 * C_R) * (1 - q)
            ≤ (8 * C_R) * 1 :=
              mul_le_mul_of_nonneg_left
                (by change 1 - (1 + rHat) / 2 ≤ 1; linarith only [hrHat0]) (by positivity)
          _ ≤ 16 * C_R * (1 + 8 * C_w) := by
              nlinarith only [hCR, hCw]
      have he0_le_2N : ‖x 0 - xStar‖ ≤ 2 * ‖nullProj A (x 0 - xStar)‖ :=
        (norm_sub_le_of_mem_singularCone hperp hx0_cone).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hsigma_le1]) (norm_nonneg _))
      calc ‖rangeProj A (newtonNext f (x 0) - xStar)‖
          ≤ C_R * (‖x 0 - xStar‖ * ‖x 0 - xStar‖) := by rw [← sq]; exact hnext0_R
        _ ≤ C_R * ((2 * ‖nullProj A (x 0 - xStar)‖) * ‖x 0 - xStar‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right he0_le_2N (norm_nonneg _)) hCR.le
        _ = (8 * C_R * ‖x 0 - xStar‖) * ((1 / 4 : ℝ) * ‖nullProj A (x 0 - xStar)‖) := by ring
        _ ≤ (K_σ * ‖x 0 - xStar‖) * ‖nullProj A (newtonNext f (x 0) - xStar)‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right h8_le (norm_nonneg _))
              hnext0_N_lo (by positivity) (by positivity)
    have hx1_cone : x 1 ∈ singularCone A xStar rhoHat sigmaHat :=
      hcone_of_ratio (lt_trans he1_norm_lt hrho0_init) he1N_pos
        (lt_of_le_of_lt hcone1_le ((mul_lt_mul_of_pos_left hrho0_init hKσ_pos).trans hKσ_rho_lt))
    have hN0_step : ‖nullProj A (x (0 + 1) - xStar)‖ ≤
        (3 / 4 : ℝ) * ‖nullProj A (x 0 - xStar)‖ := by
      rw [hx1]; exact hnext0_N_hi
    refine ⟨hx0_cone, hf0_unit, he1_norm_lt, hN0_step,
      by rw [hx1]; exact hβ0_sign, hcone1_le, hx1_cone, ⟨le_rfl, ?_⟩⟩
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact hN0_step
  | succ k ih =>
    rcases ih with ⟨hxk_cone, _, hxk1_norm_lt, hNk_contr, halign_k, _, hxk1_cone,
      hxk_norm_le, ih_steps⟩
    obtain ⟨hR_k1, halign_k1, hN_contr_k1, hcone_k1⟩ :=
      hstep_from_cones hxk1_cone hxk_cone halign_k
    have hN_step : ‖nullProj A (x (k + 2) - xStar)‖ ≤
        (3 / 4 : ℝ) * ‖nullProj A (x (k + 1) - xStar)‖ :=
      hN_contr_k1.trans (by
        have hθ := dampedOptGain_adaptiveGammaSafeguardFactor_le_one hrHat0
          (newtonStep f (x (k + 1))) (newtonStep f (x k))
        dsimp only [κ] at hN_contr_k1 ⊢
        calc (3 / 4 : ℝ) * dampedOptGain _ _ _ _ * ‖nullProj A (x (k + 1) - xStar)‖
            ≤ (3 / 4 : ℝ) * 1 * ‖nullProj A (x (k + 1) - xStar)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hθ (by norm_num)) (norm_nonneg _)
          _ = (3 / 4 : ℝ) * ‖nullProj A (x (k + 1) - xStar)‖ := by ring)
    have hcone_k2 : coneRatio A (x (k + 2) - xStar) ≤ K_σ * ‖x 0 - xStar‖ :=
      hcone_k1.trans
        (mul_le_mul_of_nonneg_left (max_le hxk1_norm_lt.le hxk_norm_le) hKσ_pos.le)
    have hsteps_k1 : ∀ m ≤ k + 1,
        ‖nullProj A (x (m + 1) - xStar)‖ ≤ (3 / 4 : ℝ) * ‖nullProj A (x m - xStar)‖ := by
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact hN_step
      · exact ih_steps m (by omega)
    have hek2_norm_lt : ‖x (k + 2) - xStar‖ < ‖x 0 - xStar‖ := by
      rcases k with _ | k'
      · have hN2 : ‖nullProj A (x (0 + 2) - xStar)‖ ≤ (9 / 16 : ℝ) * ‖x 0 - xStar‖ := by
          calc ‖nullProj A (x (0 + 2) - xStar)‖
              ≤ (3 / 4 : ℝ) * ‖nullProj A (x (0 + 1) - xStar)‖ := hN_step
            _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) * ‖nullProj A (x 0 - xStar)‖) :=
                mul_le_mul_of_nonneg_left hNk_contr (by norm_num)
            _ = (9 / 16 : ℝ) * ‖nullProj A (x 0 - xStar)‖ := by ring
            _ ≤ (9 / 16 : ℝ) * ‖x 0 - xStar‖ :=
                mul_le_mul_of_nonneg_left (norm_nullProj_le A (x 0 - xStar)) (by norm_num)
        have hw1_lo := (pointwise_cone_step_estimates hperp hφ₀_norm hφ₀_rep hCT hCw hc hrho0
          hsigma0 hsigma_le1 hε0.le (by linarith only [hε_eighth]) hε_bound hxk1_cone
          (hexp_of_cone hxk1_cone)).2.2.1
        have hw0_lo := (pointwise_cone_step_estimates hperp hφ₀_norm hφ₀_rep hCT hCw hc hrho0
          hsigma0 hsigma_le1 hε0.le (by linarith only [hε_eighth]) hε_bound hxk_cone
          (hexp_of_cone hxk_cone)).2.2.1
        obtain ⟨he1N_pos, _⟩ := nullProj_sub_ne_zero_of_mem_singularCone hsigma0 hxk1_cone
        set w₂₀ := newtonStep f (x (0 + 1))
        set w₁₀ := newtonStep f (x 0)
        have hw1_ne : w₂₀ ≠ 0 :=
          norm_pos_iff.mp
            (lt_of_lt_of_le (mul_pos (by linarith only [hε_eighth]) he1N_pos) hw1_lo)
        have hw0_ne : w₁₀ ≠ 0 :=
          norm_pos_iff.mp
            (lt_of_lt_of_le (mul_pos (by linarith only [hε_eighth]) he0N_pos) hw0_lo)
        obtain ⟨_, _, _, _, _, habs_μ, habs_1μ⟩ :=
          safeguarded_weight_bounds hrHat0 hrHat1 hw1_ne hw0_ne
        set γ₀ := na1Gamma w₂₀ w₁₀
        set lam₀ := adaptiveGammaSafeguardFactor rHat w₂₀ w₁₀ γ₀
        have hR2 : ‖rangeProj A (x (0 + 2) - xStar)‖ ≤ (1 / 4 : ℝ) * ‖x 0 - xStar‖ := by
          have hmax_term :
              max (|1 - lam₀ * γ₀| * ‖x (0 + 1) - xStar‖ ^ 2)
                  (|lam₀ * γ₀| * ‖x 0 - xStar‖ ^ 2) ≤
                (1 / (1 - rHat)) * ‖x 0 - xStar‖ ^ 2 := by
            refine max_le ?_ ?_
            · exact (mul_le_mul_of_nonneg_right habs_1μ (sq_nonneg _)).trans
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hxk1_norm_lt.le 2) (by positivity))
            · exact mul_le_mul_of_nonneg_right habs_μ (sq_nonneg _)
          have hR_k1' : ‖rangeProj A (x (0 + 2) - xStar)‖ ≤
              (2 * C_R) * max (|1 - lam₀ * γ₀| * ‖x (0 + 1) - xStar‖ ^ 2)
                (|lam₀ * γ₀| * ‖x 0 - xStar‖ ^ 2) := hR_k1
          calc ‖rangeProj A (x (0 + 2) - xStar)‖
              ≤ (2 * C_R) * ((1 / (1 - rHat)) * ‖x 0 - xStar‖ ^ 2) :=
                hR_k1'.trans (mul_le_mul_of_nonneg_left hmax_term (by positivity))
            _ = (2 * C_R * ‖x 0 - xStar‖ / (1 - rHat)) * ‖x 0 - xStar‖ := by ring
            _ ≤ (2 * C_R * rhoHat / (1 - rHat)) * ‖x 0 - xStar‖ :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrho0_init.le (by positivity)) h1r_pos.le)
                  (norm_nonneg _)
            _ ≤ (1 / 4 : ℝ) * ‖x 0 - xStar‖ :=
                mul_le_mul_of_nonneg_right hCR_rho_lt (norm_nonneg _)
        calc ‖x (0 + 2) - xStar‖
            ≤ ‖nullProj A (x (0 + 2) - xStar)‖ + ‖rangeProj A (x (0 + 2) - xStar)‖ :=
              norm_le_norm_nullProj_add_norm_rangeProj hperp _
          _ ≤ (9 / 16 : ℝ) * ‖x 0 - xStar‖ + (1 / 4 : ℝ) * ‖x 0 - xStar‖ := add_le_add hN2 hR2
          _ < ‖x 0 - xStar‖ := by
              have he0_pos : 0 < ‖x 0 - xStar‖ :=
                lt_of_lt_of_le he0N_pos (norm_nullProj_le A (x 0 - xStar))
              linarith only [he0_pos]
      · have hN_pow : ∀ m ≤ k' + 3,
            ‖nullProj A (x m - xStar)‖ ≤ (3 / 4 : ℝ) ^ m * ‖x 0 - xStar‖ := by
          intro m hm
          induction m with
          | zero => simpa using norm_nullProj_le A (x 0 - xStar)
          | succ m ihm =>
            calc ‖nullProj A (x (m + 1) - xStar)‖
                ≤ (3 / 4 : ℝ) * ‖nullProj A (x m - xStar)‖ := hsteps_k1 m (by omega)
              _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ m * ‖x 0 - xStar‖) :=
                  mul_le_mul_of_nonneg_left (ihm (by omega)) (by norm_num)
              _ = (3 / 4 : ℝ) ^ (m + 1) * ‖x 0 - xStar‖ := by ring
        have hpow_le : (3 / 4 : ℝ) ^ (k' + 3) ≤ (3 / 4 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hN_pos : 0 < ‖nullProj A (x (k' + 3) - xStar)‖ := by
          rw [(hφ₀_rep (x (k' + 3) - xStar)).2]
          exact abs_pos.mpr (left_ne_zero_of_mul halign_k1.ne')
        have hrat_lt : coneRatio A (x (k' + 3) - xStar) < sigmaHat :=
          lt_of_le_of_lt hcone_k2
            ((mul_lt_mul_of_pos_left hrho0_init hKσ_pos).trans hKσ_rho_lt)
        have hek2_cone_pre : ‖rangeProj A (x (k' + 3) - xStar)‖ ≤
            sigmaHat * ‖nullProj A (x (k' + 3) - xStar)‖ :=
          ((div_lt_iff₀ hN_pos).mp hrat_lt).le
        calc ‖x (k' + 3) - xStar‖
            ≤ ‖nullProj A (x (k' + 3) - xStar)‖ + ‖rangeProj A (x (k' + 3) - xStar)‖ :=
              norm_le_norm_nullProj_add_norm_rangeProj hperp _
          _ ≤ ‖nullProj A (x (k' + 3) - xStar)‖ + 1 * ‖nullProj A (x (k' + 3) - xStar)‖ :=
              add_le_add le_rfl
                (hek2_cone_pre.trans (mul_le_mul_of_nonneg_right hsigma_le1 (norm_nonneg _)))
          _ = 2 * ‖nullProj A (x (k' + 3) - xStar)‖ := by ring
          _ ≤ 2 * ((3 / 4 : ℝ) ^ (k' + 3) * ‖x 0 - xStar‖) :=
              mul_le_mul_of_nonneg_left (hN_pow (k' + 3) le_rfl) (by norm_num)
          _ ≤ 2 * ((3 / 4 : ℝ) ^ 3 * ‖x 0 - xStar‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) (by norm_num)
          _ < ‖x 0 - xStar‖ := by
              have he0_pos : 0 < ‖x 0 - xStar‖ :=
                lt_of_lt_of_le he0N_pos (norm_nullProj_le A (x 0 - xStar))
              linarith only [he0_pos]
    have hek2N_pos : 0 < ‖nullProj A (x (k + 2) - xStar)‖ := by
      rw [(hφ₀_rep (x (k + 2) - xStar)).2]
      exact abs_pos.mpr (left_ne_zero_of_mul halign_k1.ne')
    have hxk2_cone : x (k + 2) ∈ singularCone A xStar rhoHat sigmaHat :=
      hcone_of_ratio (lt_trans hek2_norm_lt hrho0_init) hek2N_pos
        (lt_of_le_of_lt hcone_k2 ((mul_lt_mul_of_pos_left hrho0_init hKσ_pos).trans hKσ_rho_lt))
    exact ⟨hxk1_cone,
      ((hasConeStepExpansion_iff _ _ _ _ _ _ _).mp (hexp_of_cone hxk1_cone)).1,
      hek2_norm_lt, hN_step, halign_k1, hcone_k2, hxk2_cone, ⟨hxk1_norm_lt.le, hsteps_k1⟩⟩

/-- **Local Convergence of Adaptive Safeguarded Newton-Anderson at Singular Points**
(`DaPoRe24_ACSE.tex:720-738`, Theorem 3.1, `\label{thm:convergence-chap3}`):
for $f \in C^3$ with $f(x^*) = 0$, $R \perp N$, $\dim N = 1$, $\hat{D}(\varphi)$ invertible, and
$\hat{r} \in (0, 1)$, there exist $\sigma_0 > 0$, $C > 0$, and $\kappa \in (1/2, 1)$ such that
for every $\hat{\sigma} \in (0, \sigma_0]$, there exists $\rho_0 > 0$ such that for every
$\hat{\rho} \in (0, \rho_0]$ and every $\gamma\mathrm{NAA}(\hat{r})$ sequence $(x_k)_{k \ge 0}$
initialized with $P_N(x_0 - x^*) \ne 0$, $\sigma_0 < \hat{\sigma}$, $\|x_0 - x^*\| < \hat{\rho}$,
$x_1 = x_0 + w_1$, and $x_{k+1} = x_{k+1}^{\mathrm{NA}}$ for $k \ge 1$:
1. $f'(x_k)$ is invertible and $x_k \in \hat{W}$ for all $k \ge 0$,
2. $\|x_{k+1} - x^*\| < \|x_0 - x^*\|$, $W_{k+1} \subset \hat{W}$, and
   $\sigma_{k+1} \le K_\sigma \|x_0 - x^*\|$ for all $k \ge 0$ (yielding $W_{k+1} \subset W_0$
   whenever $K_\sigma \|x_0 - x^*\| \le \sigma_0$),
3. $x_k \to x^*$ as $k \to \infty$,
4. $\|P_R e_{k+1}\| \le C \max\{|1 - \lambda_{k+1}\gamma_{k+1}|\,\|e_k\|^2,\,
   |\lambda_{k+1}\gamma_{k+1}|\,\|e_{k-1}\|^2\}$ for all $k \ge 1$
   (`\label{range-bd-main-chap3}`),
5. $\|P_N e_{k+1}\| \le \kappa \theta_{k+1}^\lambda \|P_N e_k\|$ for all $k \ge 1$
   (`\label{null-rate-of-convergence-main-chap3}`). -/
theorem theorem_convergence_chap3 {f : E → E} {xStar φ : E} {rHat : ℝ}
    (hf : ContDiff ℝ 3 f) (hf0 : f xStar = 0)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ))
    (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1) :
    ∃ sigma₀ > 0, ∃ C > 0, ∃ κ : ℝ, 1 / 2 < κ ∧ κ < 1 ∧
      ∀ {sigmaHat : ℝ}, 0 < sigmaHat → sigmaHat ≤ sigma₀ →
        ∃ rho₀ > 0, ∀ {rhoHat : ℝ}, 0 < rhoHat → rhoHat ≤ rho₀ →
          ∀ {x : ℕ → E},
            nullProj (fderiv ℝ f xStar) (x 0 - xStar) ≠ 0 →
            coneRatio (fderiv ℝ f xStar) (x 0 - xStar) < sigmaHat →
            ‖x 0 - xStar‖ < rhoHat →
            x 1 = newtonNext f (x 0) →
            (∀ k : ℕ, 1 ≤ k →
              let w₂ := newtonStep f (x k)
              let w₁ := newtonStep f (x (k - 1))
              x (k + 1) =
                adaptiveGammaSafeguardStep rHat (x k) (x (k - 1)) w₂ w₁ (na1Gamma w₂ w₁)) →
            (∀ k : ℕ, IsUnit (fderiv ℝ f (x k)) ∧
              x k ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat) ∧
            ((∀ k : ℕ, ‖x (k + 1) - xStar‖ < ‖x 0 - xStar‖ ∧
              iterCone (fderiv ℝ f xStar) xStar (x (k + 1) - xStar) ⊆
                singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat) ∧
              ∃ K_σ > 0, ∀ k : ℕ,
                coneRatio (fderiv ℝ f xStar) (x (k + 1) - xStar) ≤ K_σ * ‖x 0 - xStar‖) ∧
            Filter.Tendsto x Filter.atTop (nhds xStar) ∧
            (∀ k : ℕ, 1 ≤ k →
              let w₂ := newtonStep f (x k)
              let w₁ := newtonStep f (x (k - 1))
              let γ := na1Gamma w₂ w₁
              let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
              ‖rangeProj (fderiv ℝ f xStar) (x (k + 1) - xStar)‖ ≤
                C * max (|1 - lam * γ| * ‖x k - xStar‖ ^ 2)
                  (|lam * γ| * ‖x (k - 1) - xStar‖ ^ 2)) ∧
            (∀ k : ℕ, 1 ≤ k →
              let w₂ := newtonStep f (x k)
              let w₁ := newtonStep f (x (k - 1))
              let γ := na1Gamma w₂ w₁
              let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
              ‖nullProj (fderiv ℝ f xStar) (x (k + 1) - xStar)‖ ≤
                κ * dampedOptGain w₂ w₁ lam γ * ‖nullProj (fderiv ℝ f xStar) (x k - xStar)‖) := by
  obtain ⟨rho₁, hrho₁, sigma₁, hsigma₁, C_T, hCT, C_R, hCR, C_w, hCw, c, hc, hexp⟩ :=
    singular_newton_step_expansion hf hf0 hperp hdim hφ_mem hφ_ne hD_unit
  obtain ⟨φ₀, _, hφ₀_norm, hφ₀_rep⟩ := exists_unit_nullGen hdim hφ_mem hφ_ne
  let A := fderiv ℝ f xStar
  let q : ℝ := (1 + rHat) / 2
  let c_θ : ℝ := min (1 - rHat) (1 / 2)
  let ε₀ : ℝ := min (1 / 8 : ℝ) (min ((1 - rHat) / 36) (c_θ / 28))
  let sigma₀ : ℝ := min (min sigma₁ 1) (ε₀ / (2 * (C_T + 1 + c) + 1))
  let C : ℝ := 2 * C_R
  let κ : ℝ := 3 / 4
  let K_σ : ℝ := 16 * C_R * (1 + 8 * C_w) / (1 - q)
  have h1r_pos : 0 < 1 - rHat := sub_pos.mpr hrHat1
  have h1q_pos : 0 < 1 - q := by dsimp [q]; linarith
  have hcθ_pos : 0 < c_θ := lt_min h1r_pos (by norm_num)
  have hε0 : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε_eighth : ε₀ ≤ 1 / 8 := min_le_left _ _
  have hε_r : ε₀ ≤ (1 - rHat) / 36 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_cθ : ε₀ ≤ c_θ / 28 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_q : rHat * ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2 ≤ (1 + rHat) / 2 := by
    have hhalf_lo : 0 < 1 / 2 - ε₀ := by linarith
    have hrat_le : (1 / 2 + ε₀) / (1 / 2 - ε₀) ≤ 1 + 6 * ε₀ := by
      rw [div_le_iff₀ hhalf_lo]; nlinarith
    have hsq_le : ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2 ≤ 1 + 18 * ε₀ := by
      calc ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2 ≤ (1 + 6 * ε₀) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hrat_le 2
        _ ≤ 1 + 18 * ε₀ := by nlinarith
    calc rHat * ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2 ≤ rHat * (1 + 18 * ε₀) :=
          mul_le_mul_of_nonneg_left hsq_le hrHat0.le
      _ ≤ rHat + 18 * ε₀ := by nlinarith
      _ ≤ (1 + rHat) / 2 := by linarith
  have hε_κ : ε₀ + 6 * ε₀ / c_θ ≤ 1 / 4 := by
    have hcθ_half : c_θ ≤ 1 / 2 := min_le_right _ _
    have hdiv : (c_θ * ε₀ + 6 * ε₀) / c_θ ≤ 1 / 4 :=
      (div_le_iff₀ hcθ_pos).mpr (by nlinarith)
    have heq : ε₀ + 6 * ε₀ / c_θ = (c_θ * ε₀ + 6 * ε₀) / c_θ := by field_simp [hcθ_pos.ne']
    linarith
  have hKσ_pos : 0 < K_σ := by dsimp [K_σ]; positivity
  refine ⟨sigma₀, by dsimp [sigma₀]; positivity, C, by dsimp [C]; positivity,
    κ, by dsimp [κ]; norm_num, by dsimp [κ]; norm_num, ?_⟩
  intro sigmaHat hsigma0 hsigma
  let rho₀ : ℝ := min (min rho₁ 1)
    (min (ε₀ / (4 * c + 1)) (min (sigmaHat / (K_σ + 1)) ((1 - rHat) / (8 * C_R + 1))))
  refine ⟨rho₀, by dsimp [rho₀]; positivity, ?_⟩
  intro rhoHat hrho0 hrho x hN0 hcone0 hrho0_init hx1 hx_rec
  have hrho_le1 : rhoHat ≤ 1 := hrho.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsigma_le1 : sigmaHat ≤ 1 := hsigma.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrho_le_rho₁ : rhoHat ≤ rho₁ := hrho.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsigma_le_sigma₁ : sigmaHat ≤ sigma₁ :=
    hsigma.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_bound : (C_T + 1) * sigmaHat + c * sigmaHat ^ 2 + 2 * c * rhoHat ≤ ε₀ := by
    have hs_part : (C_T + 1) * sigmaHat + c * sigmaHat ^ 2 ≤ ε₀ / 2 := by
      have hs1 : sigmaHat ≤ ε₀ / (2 * (C_T + 1 + c) + 1) := hsigma.trans (min_le_right _ _)
      have hsq : sigmaHat ^ 2 ≤ sigmaHat :=
        (sq sigmaHat).le.trans
          ((mul_le_mul_of_nonneg_right hsigma_le1 hsigma0.le).trans (one_mul _).le)
      have hpos : 0 < 2 * (C_T + 1 + c) + 1 := by positivity
      calc (C_T + 1) * sigmaHat + c * sigmaHat ^ 2
          ≤ (C_T + 1 + c) * sigmaHat := by nlinarith
        _ ≤ (C_T + 1 + c) * (ε₀ / (2 * (C_T + 1 + c) + 1)) := by gcongr
        _ ≤ ε₀ / 2 := by rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]; nlinarith
    have hr_part : 2 * c * rhoHat ≤ ε₀ / 2 := by
      have hr1 : rhoHat ≤ ε₀ / (4 * c + 1) :=
        hrho.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hpos : 0 < 4 * c + 1 := by positivity
      calc 2 * c * rhoHat ≤ 2 * c * (ε₀ / (4 * c + 1)) := by gcongr
        _ ≤ ε₀ / 2 := by rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]; nlinarith
    linarith
  have hKσ_rho_lt : K_σ * rhoHat < sigmaHat := by
    have hr1 : rhoHat ≤ sigmaHat / (K_σ + 1) :=
      hrho.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc K_σ * rhoHat ≤ K_σ * (sigmaHat / (K_σ + 1)) := by gcongr
      _ < sigmaHat := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hCR_rho_lt : 2 * C_R * rhoHat / (1 - rHat) ≤ 1 / 4 := by
    have hr1 : rhoHat ≤ (1 - rHat) / (8 * C_R + 1) :=
      hrho.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 8 * C_R + 1 := by positivity
    calc 2 * C_R * rhoHat / (1 - rHat)
        ≤ 2 * C_R * ((1 - rHat) / (8 * C_R + 1)) / (1 - rHat) := by gcongr
      _ = (2 * C_R) / (8 * C_R + 1) := by field_simp [h1r_pos.ne']
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  have hCR_rho_eighth : C_R * rhoHat ≤ 1 / 8 := by
    have h1 : 2 * C_R * rhoHat ≤ (1 / 4) * (1 - rHat) := (div_le_iff₀ h1r_pos).mp hCR_rho_lt
    nlinarith
  have hexp_of_cone : ∀ {y : E}, y ∈ singularCone A xStar rhoHat sigmaHat →
      HasConeStepExpansion f xStar C_T C_R C_w c y := by
    intro y hy
    obtain ⟨h1, h2, _, h4, h5, h6, h7, h8, h9⟩ :=
      hexp hrho0 hrho_le_rho₁ hsigma0 hsigma_le_sigma₁ hy
    exact (hasConeStepExpansion_iff f xStar C_T C_R C_w c y).mpr
      ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩
  have hind := convergence_chap3_step_induction hperp hφ₀_norm hφ₀_rep hrHat0 hrHat1
    hCT hCR hCw hc hε0 hε_eighth hε_q hε_κ hsigma0 hsigma_le1 hrho0 hε_bound hKσ_rho_lt
    hCR_rho_lt hCR_rho_eighth hexp_of_cone hN0 hcone0 hrho0_init hx1 hx_rec
  dsimp only at hind
  have hstep_from_cones : ∀ {m : ℕ},
      x (m + 1) ∈ singularCone A xStar rhoHat sigmaHat →
      x m ∈ singularCone A xStar rhoHat sigmaHat →
      0 < inner ℝ (nullProj A (x (m + 1) - xStar)) φ₀ *
        inner ℝ (nullProj A (x m - xStar)) φ₀ →
      let w₂ := newtonStep f (x (m + 1))
      let w₁ := newtonStep f (x m)
      let γ := na1Gamma w₂ w₁
      let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
      ‖rangeProj A (x (m + 2) - xStar)‖ ≤
        C * max (|1 - lam * γ| * ‖x (m + 1) - xStar‖ ^ 2) (|lam * γ| * ‖x m - xStar‖ ^ 2) ∧
      0 < inner ℝ (nullProj A (x (m + 2) - xStar)) φ₀ *
        inner ℝ (nullProj A (x (m + 1) - xStar)) φ₀ ∧
      ‖nullProj A (x (m + 2) - xStar)‖ ≤
        κ * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x (m + 1) - xStar)‖ := by
    intro m hxm1 hxm halign
    have hrec := hx_rec (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    have hsb := safeguarded_two_step_bounds hperp hφ₀_norm hφ₀_rep hrHat0 hrHat1
      hCT hCR hCw hc hrho0 hsigma0 hsigma_le1 hε0 hε_eighth hε_q hε_κ hε_bound hxm1 hxm halign
      (hexp_of_cone hxm1) (hexp_of_cone hxm)
    dsimp only at hsb ⊢
    rw [← hrec] at hsb
    exact ⟨hsb.1, hsb.2.1, hsb.2.2.1⟩
  have h1 : ∀ k : ℕ, IsUnit (fderiv ℝ f (x k)) ∧
      x k ∈ singularCone A xStar rhoHat sigmaHat :=
    fun k ↦ ⟨(hind k).2.1, (hind k).1⟩
  have h2_sub : ∀ k : ℕ, ‖x (k + 1) - xStar‖ < ‖x 0 - xStar‖ ∧
      iterCone A xStar (x (k + 1) - xStar) ⊆ singularCone A xStar rhoHat sigmaHat := by
    intro k
    refine ⟨(hind k).2.2.1, fun y hy ↦ ?_⟩
    rw [mem_iterCone_iff] at hy
    rw [mem_singularCone_iff]
    have hxk1_cone := (hind k).2.2.2.2.2.2.1
    rw [mem_singularCone_iff, dist_eq_norm] at hxk1_cone
    have hrat_lt : coneRatio A (x (k + 1) - xStar) < sigmaHat :=
      lt_of_le_of_lt (hind k).2.2.2.2.2.1
        ((mul_lt_mul_of_pos_left hrho0_init hKσ_pos).trans hKσ_rho_lt)
    exact ⟨lt_trans hy.1 hxk1_cone.1,
      lt_of_lt_of_le hy.2 (mul_le_mul_of_nonneg_right hrat_lt.le (norm_nonneg _))⟩
  have h3_tendsto : Filter.Tendsto x Filter.atTop (nhds xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hN_pow : ∀ k : ℕ, ‖nullProj A (x k - xStar)‖ ≤ (3 / 4 : ℝ) ^ k * ‖x 0 - xStar‖ := by
      intro k
      induction k with
      | zero => simpa using norm_nullProj_le A (x 0 - xStar)
      | succ k ihk =>
        calc ‖nullProj A (x (k + 1) - xStar)‖
            ≤ (3 / 4 : ℝ) * ‖nullProj A (x k - xStar)‖ := (hind k).2.2.2.1
          _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ k * ‖x 0 - xStar‖) :=
              mul_le_mul_of_nonneg_left ihk (by norm_num)
          _ = (3 / 4 : ℝ) ^ (k + 1) * ‖x 0 - xStar‖ := by ring
    have hdom : ∀ k : ℕ, ‖x k - xStar‖ ≤ 2 * ‖x 0 - xStar‖ * (3 / 4 : ℝ) ^ k := by
      intro k
      calc ‖x k - xStar‖
          ≤ (1 + sigmaHat) * ‖nullProj A (x k - xStar)‖ :=
            norm_sub_le_of_mem_singularCone hperp (hind k).1
        _ ≤ 2 * ((3 / 4 : ℝ) ^ k * ‖x 0 - xStar‖) :=
            mul_le_mul (by linarith only [hsigma_le1]) (hN_pow k) (norm_nonneg _) (by norm_num)
        _ = 2 * ‖x 0 - xStar‖ * (3 / 4 : ℝ) ^ k := by ring
    have hlim : Filter.Tendsto (fun k : ℕ ↦ 2 * ‖x 0 - xStar‖ * (3 / 4 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
        (2 * ‖x 0 - xStar‖)
    exact squeeze_zero (fun k ↦ norm_nonneg _) hdom hlim
  have h45 : (∀ k : ℕ, 1 ≤ k →
      let w₂ := newtonStep f (x k)
      let w₁ := newtonStep f (x (k - 1))
      let γ := na1Gamma w₂ w₁
      let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
      ‖rangeProj A (x (k + 1) - xStar)‖ ≤
        C * max (|1 - lam * γ| * ‖x k - xStar‖ ^ 2) (|lam * γ| * ‖x (k - 1) - xStar‖ ^ 2)) ∧
      (∀ k : ℕ, 1 ≤ k →
      let w₂ := newtonStep f (x k)
      let w₁ := newtonStep f (x (k - 1))
      let γ := na1Gamma w₂ w₁
      let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
      ‖nullProj A (x (k + 1) - xStar)‖ ≤
        κ * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x k - xStar)‖) := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact (hstep_from_cones (hind m).2.2.2.2.2.2.1 (hind m).1 (hind m).2.2.2.2.1).1
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact (hstep_from_cones (hind m).2.2.2.2.2.2.1 (hind m).1 (hind m).2.2.2.2.1).2.2
  exact ⟨h1, ⟨h2_sub, K_σ, hKσ_pos, fun k ↦ (hind k).2.2.2.2.2.1⟩, h3_tendsto, h45.1, h45.2⟩

end TheoremThreeOne

section NonVacuityWitness

/-- Concrete non-vacuity witness for Theorem 3.1 (`\label{thm:convergence-chap3}`) on
`EuclideanSpace ℝ (Fin 2)` with $f(v_0, v_1) = (v_0^2, v_1)$ at $x^* = 0$ and $\hat{r} = 1 / 2$,
exhibiting the local constants $\sigma_0, C > 0$, $\kappa \in (1/2, 1)$, $\rho_0 > 0$, and an
explicit $\gamma\mathrm{NAA}(1/2)$ sequence $x : \mathbb{N} \to \mathbb{R}^2$ initialized along
the null direction $\varphi = (1, 0)$ satisfying all hypotheses and conclusions of
`theorem_convergence_chap3`. -/
theorem exists_singular_convergence_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦ !₂[v 0 ^ 2, v 1]
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let rHat : ℝ := 1 / 2
    ∃ sigma₀ > 0, ∃ C > 0, ∃ κ : ℝ, 1 / 2 < κ ∧ κ < 1 ∧
      ∃ rho₀ > 0, ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        IsAdaptiveGammaNASeq f rHat x ∧
        x 0 ∈ singularCone (fderiv ℝ f xStar) xStar rho₀ sigma₀ ∧
        (∀ k : ℕ, IsUnit (fderiv ℝ f (x k)) ∧
          x k ∈ singularCone (fderiv ℝ f xStar) xStar rho₀ sigma₀) ∧
        Filter.Tendsto x Filter.atTop (nhds xStar) ∧
        (∀ k : ℕ, 1 ≤ k →
          let w₂ := newtonStep f (x k)
          let w₁ := newtonStep f (x (k - 1))
          let γ := na1Gamma w₂ w₁
          let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
          ‖rangeProj (fderiv ℝ f xStar) (x (k + 1) - xStar)‖ ≤
            C * max (|1 - lam * γ| * ‖x k - xStar‖ ^ 2)
              (|lam * γ| * ‖x (k - 1) - xStar‖ ^ 2)) ∧
        (∀ k : ℕ, 1 ≤ k →
          let w₂ := newtonStep f (x k)
          let w₁ := newtonStep f (x (k - 1))
          let γ := na1Gamma w₂ w₁
          let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
          ‖nullProj (fderiv ℝ f xStar) (x (k + 1) - xStar)‖ ≤
            κ * dampedOptGain w₂ w₁ lam γ * ‖nullProj (fderiv ℝ f xStar) (x k - xStar)‖) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let f : E2 → E2 := fun v ↦ !₂[v 0 ^ 2, v 1]
  let xStar : E2 := 0
  let rHat : ℝ := 1 / 2
  let e₀ : E2 := !₂[1, 0]
  let e₁ : E2 := !₂[0, 1]
  let p₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hadd_lp : ∀ (u w : E2) (i : Fin 2), (u + w).ofLp i = u.ofLp i + w.ofLp i :=
    fun _ _ _ ↦ rfl
  have hsmul_lp : ∀ (c : ℝ) (u : E2) (i : Fin 2), (c • u).ofLp i = c * u.ofLp i :=
    fun _ _ _ ↦ rfl
  have he₀_0 : e₀.ofLp 0 = 1 := rfl
  have he₀_1 : e₀.ofLp 1 = 0 := rfl
  have he₁_0 : e₁.ofLp 0 = 0 := rfl
  have he₁_1 : e₁.ofLp 1 = 1 := rfl
  have hp₀_apply : ∀ v : E2, p₀ v = v.ofLp 0 := fun _ ↦ rfl
  have hp₁_apply : ∀ v : E2, p₁ v = v.ofLp 1 := fun _ ↦ rfl
  have hf_eq : f = fun v : E2 ↦ (p₀ v ^ 2) • e₀ + (p₁ v) • e₁ := by
    ext v i
    fin_cases i <;>
      simp [f, hp₀_apply, hp₁_apply, he₀_0, he₀_1, he₁_0, he₁_1, hadd_lp, hsmul_lp]
  have hp₀_diff : ∀ v : E2, HasFDerivAt p₀ p₀ v := fun _ ↦ ContinuousLinearMap.hasFDerivAt p₀
  have hp₁_diff : ∀ v : E2, HasFDerivAt p₁ p₁ v := fun _ ↦ ContinuousLinearMap.hasFDerivAt p₁
  have hf_diff : ∀ v : E2,
      HasFDerivAt f ((2 * p₀ v) • (p₀.smulRight e₀) + p₁.smulRight e₁) v := by
    intro v
    have h0 : HasFDerivAt (fun u : E2 ↦ (p₀ u ^ 2) • e₀)
        ((2 * p₀ v) • (p₀.smulRight e₀)) v := by
      have hp0 := ((hp₀_diff v).mul (hp₀_diff v)).smul_const e₀
      rw [show (fun u : E2 ↦ (p₀ u ^ 2) • e₀) = (fun u : E2 ↦ (p₀ u * p₀ u) • e₀) by
        ext u; simp [sq]]
      convert hp0 using 1
      ext u; simp [smul_smul]; ring_nf
    have h1 : HasFDerivAt (fun u : E2 ↦ (p₁ u) • e₁) (p₁.smulRight e₁) v :=
      (hp₁_diff v).smul_const e₁
    rw [hf_eq]
    exact h0.add h1
  have hfderiv_eq : fderiv ℝ f = fun v : E2 ↦
      (2 * p₀ v) • (p₀.smulRight e₀) + p₁.smulRight e₁ :=
    funext fun v ↦ (hf_diff v).fderiv
  have hf : ContDiff ℝ 3 f := by
    have hp₀_cd : ContDiff ℝ 3 p₀ := ContinuousLinearMap.contDiff p₀
    have hp₁_cd : ContDiff ℝ 3 p₁ := ContinuousLinearMap.contDiff p₁
    rw [hf_eq]
    simp_rw [sq]
    exact ((hp₀_cd.mul hp₀_cd).smul contDiff_const).add (hp₁_cd.smul contDiff_const)
  have hf0 : f xStar = 0 := by ext i; fin_cases i <;> simp [f, xStar]
  have hA_eq : fderiv ℝ f xStar = p₁.smulRight e₁ := by
    rw [hfderiv_eq]; simp [xStar, hp₀_apply]
  have hnull_iff : ∀ u : E2, u ∈ nullSubspace (fderiv ℝ f xStar) ↔ u.ofLp 1 = 0 := by
    intro u
    rw [nullSubspace_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hA_eq,
      ContinuousLinearMap.smulRight_apply, hp₁_apply]
    constructor
    · intro h
      have h1 := congrArg (fun w : E2 ↦ w.ofLp 1) h
      simpa [he₁_1, hsmul_lp] using h1
    · intro hu1
      simp [hu1]
  have hrange_iff : ∀ y : E2, y ∈ rangeSubspace (fderiv ℝ f xStar) ↔ y.ofLp 0 = 0 := by
    intro y
    rw [rangeSubspace_def, LinearMap.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      simp [hA_eq, he₁_0, hsmul_lp]
    · intro hy0
      refine ⟨(y.ofLp 1) • e₁, ?_⟩
      ext i
      fin_cases i <;>
        simp [hA_eq, hp₁_apply, he₁_0, he₁_1, hy0, hsmul_lp]
  have hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)) := by
    intro y hy u hu
    rw [hrange_iff] at hy; rw [hnull_iff] at hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [hy, hu]
  have he₀_mem : e₀ ∈ nullSubspace (fderiv ℝ f xStar) := (hnull_iff e₀).mpr he₀_1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun w : E2 ↦ w.ofLp 0) h
    simp [he₀_0] at h1
  have hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1 := by
    rw [finrank_eq_one_iff_of_ne_zero' ⟨e₀, he₀_mem⟩
      (fun h ↦ he₀_ne (congrArg Subtype.val h))]
    rintro ⟨u, hu⟩
    rw [hnull_iff] at hu
    refine ⟨u.ofLp 0, Subtype.ext ?_⟩
    ext i; fin_cases i <;> simp [he₀_0, he₀_1, hu, hsmul_lp]
  have hD_unit : IsUnit (twoRegularNullOp f xStar e₀) := by
    have hf2_diff : HasFDerivAt (fderiv ℝ f)
        ((2 : ℝ) • (p₀.smulRight (p₀.smulRight e₀))) xStar := by
      have h_eq : (fun v : E2 ↦ (2 * p₀ v) • (p₀.smulRight e₀) + p₁.smulRight e₁) =
          (fun v : E2 ↦ (2 : ℝ) • (p₀ v • p₀.smulRight e₀) + p₁.smulRight e₁) := by
        ext v u; simp [mul_smul]
      rw [hfderiv_eq, h_eq]
      exact (((hp₀_diff xStar).smul_const (p₀.smulRight e₀)).const_smul (2 : ℝ)).add_const
        (p₁.smulRight e₁)
    have hf2_eq : fderiv ℝ (fderiv ℝ f) xStar =
        (2 : ℝ) • (p₀.smulRight (p₀.smulRight e₀)) :=
      hf2_diff.fderiv
    have hD_eq : twoRegularNullOp f xStar e₀ =
        (2 : ℝ) • (1 : nullSubspace (fderiv ℝ f xStar) →L[ℝ] nullSubspace (fderiv ℝ f xStar)) := by
      ext ⟨u, hu⟩ : 2
      simp only [twoRegularNullOp_apply, smul_apply, one_apply_eq_self,
        Submodule.coe_smul_of_tower, hf2_eq, ContinuousLinearMap.smulRight_apply]
      have h2e₀ : (2 : ℝ) • p₀ e₀ • p₀ u • e₀ ∈ nullSubspace (fderiv ℝ f xStar) :=
        (nullSubspace _).smul_mem _
          ((nullSubspace _).smul_mem _ ((nullSubspace _).smul_mem _ he₀_mem))
      rw [nullProj_of_mem h2e₀]
      rw [hnull_iff] at hu
      ext i; fin_cases i <;> simp [hp₀_apply, he₀_0, he₀_1, hu, hsmul_lp]
    rw [hD_eq]
    let u2 : (nullSubspace (fderiv ℝ f xStar) →L[ℝ] nullSubspace (fderiv ℝ f xStar))ˣ :=
      { val := (2 : ℝ) • 1
        inv := (1 / 2 : ℝ) • 1
        val_inv := by ext w : 1; simp [smul_smul]
        inv_val := by ext w : 1; simp [smul_smul] }
    exact u2.isUnit
  obtain ⟨sigma₀, hsigma₀, C, hC, κ, hκ1, hκ2, hconv⟩ :=
    theorem_convergence_chap3 hf hf0 hperp hdim he₀_mem he₀_ne hD_unit
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨rho₀, hrho₀, hconv_rho⟩ := hconv hsigma₀ le_rfl
  let δ : ℝ := rho₀ / 2
  have hδ : 0 < δ := by positivity
  let stepPair : ℕ → E2 × E2 :=
    Nat.rec (δ • e₀, newtonNext f (δ • e₀)) fun _ p ↦
      let w₂ := newtonStep f p.2
      let w₁ := newtonStep f p.1
      (p.2, adaptiveGammaSafeguardStep rHat p.2 p.1 w₂ w₁ (na1Gamma w₂ w₁))
  let x : ℕ → E2 := fun k ↦ (stepPair k).1
  have hx0_eq : x 0 = δ • e₀ := rfl
  have hx1_eq : x 1 = newtonNext f (x 0) := rfl
  have hx_rec : ∀ k : ℕ, 1 ≤ k →
      let w₂ := newtonStep f (x k)
      let w₁ := newtonStep f (x (k - 1))
      x (k + 1) = adaptiveGammaSafeguardStep rHat (x k) (x (k - 1)) w₂ w₁ (na1Gamma w₂ w₁) := by
    intro k hk; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; rfl
  have hx0_null : nullProj (fderiv ℝ f xStar) (x 0 - xStar) = δ • e₀ := by
    rw [hx0_eq, sub_zero]; exact nullProj_of_mem ((nullSubspace _).smul_mem δ he₀_mem)
  have hN0 : nullProj (fderiv ℝ f xStar) (x 0 - xStar) ≠ 0 := by
    rw [hx0_null]; exact smul_ne_zero hδ.ne' he₀_ne
  have hcone0 : coneRatio (fderiv ℝ f xStar) (x 0 - xStar) < sigma₀ := by
    have hR0 : rangeProj (fderiv ℝ f xStar) (x 0 - xStar) = 0 := by
      rw [hx0_eq, sub_zero, ← nullProj_of_mem ((nullSubspace _).smul_mem δ he₀_mem),
        rangeProj_nullProj hperp]
    rw [coneRatio_apply, hR0, norm_zero, zero_div]; exact hsigma₀
  have hrho0_init : ‖x 0 - xStar‖ < rho₀ := by
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
    rw [hx0_eq, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, he₀_norm, mul_one]
    dsimp [δ]; linarith
  obtain ⟨h1, _, h3, h4, h5⟩ := hconv_rho hrho₀ le_rfl hN0 hcone0 hrho0_init hx1_eq hx_rec
  have hseq : IsAdaptiveGammaNASeq f rHat x :=
    ⟨(h1 0).1, hx1_eq, fun k hk ↦ ⟨(h1 k).1, hx_rec k hk⟩⟩
  exact ⟨sigma₀, hsigma₀, C, hC, κ, hκ1, hκ2, rho₀, hrho₀, x, hseq, (h1 0).2, h1, h3, h4, h5⟩

end NonVacuityWitness

end Papers.arxiv_2402_09295
