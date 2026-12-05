module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11775.AdmissibleDensity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Time-Dependent Maxwellian Evolution and Exact M-LB PDE Solutions

Exact velocity-space action of `pairwiseCollisionOp` on isotropic Maxwellians, pointwise time
derivatives of `maxwellian n (u t) (θ t)`, differentiation under the integral sign via dominated
convergence (`isSmoothTimeEvolution_maxwellian`), and exact sufficiency conditions reducing
`IsMLBSolution` for Maxwellian families to moment ODEs (`arXiv:2404.11775v1`, §§2–4).

## Main declarations

* `Papers.arxiv_2404_11775.hasDerivAt_maxwellian`: pointwise time derivative of a
  parameterized isotropic Maxwellian $M_{n, \mathbf{u}(t), \theta(t)}(\mathbf{v})$.
* `Papers.arxiv_2404_11775.pairwiseCollisionOp_maxwellian_eq`: closed-form evaluation of
  `pairwiseCollisionOp lam θ_mix u_mix (maxwellian n u θ) v`.
* `Papers.arxiv_2404_11775.isSmoothTimeEvolution_maxwellian`: `IsSmoothTimeEvolution` on any
  `UniqueDiffOn` set `I ⊆ U` for $C^1$ parameter trajectories `u, θ` with `0 < θ`.
* `Papers.arxiv_2404_11775.isMLBSolution_maxwellian`: exact M-LB PDE criterion for Maxwellian
  trajectories solving the bulk-velocity and thermal-speed ODEs.

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`), Sections 2–4.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open EuclideanSpace Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

section MaxwellianAction
variable {d : ℕ}

/-- Pointwise time derivative of a time-varying isotropic Maxwellian
`s ↦ maxwellian n (u s) (θ s) v` whenever `0 < θ t` and `u, θ` are differentiable at `t`. -/
theorem hasDerivAt_maxwellian (n : ℝ) {u : ℝ → Vel d} {u' : Vel d} {θ : ℝ → ℝ} {θ' : ℝ} {t : ℝ}
    (hθ_pos : 0 < θ t) (hu : HasDerivAt u u' t) (hθ : HasDerivAt θ θ' t) (v : Vel d) :
    HasDerivAt (fun s ↦ maxwellian n (u s) (θ s) v)
      (maxwellian n (u t) (θ t) v *
        ((θ' / (2 * θ t)) * (‖v - u t‖ ^ 2 / θ t - (d : ℝ)) +
          ⟪u', v - u t⟫ / θ t)) t := by
  have h2pi_pos : 0 < 2 * π * θ t := by positivity
  have hrpow_pos : 0 < (2 * π * θ t) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos h2pi_pos _
  have hden : HasDerivAt (fun s ↦ (2 * π * θ s) ^ ((d : ℝ) / 2))
      ((2 * π * θ') * ((d : ℝ) / 2) * (2 * π * θ t) ^ ((d : ℝ) / 2 - 1)) t :=
    (hθ.const_mul (2 * π)).rpow_const (Or.inl h2pi_pos.ne')
  have hinv_den : HasDerivAt (fun s ↦ ((2 * π * θ s) ^ ((d : ℝ) / 2))⁻¹)
      (-((2 * π * θ') * ((d : ℝ) / 2) * (2 * π * θ t) ^ ((d : ℝ) / 2 - 1)) /
        ((2 * π * θ t) ^ ((d : ℝ) / 2)) ^ 2) t := hden.inv hrpow_pos.ne'
  have hinv_sim : HasDerivAt (fun s ↦ ((2 * π * θ s) ^ ((d : ℝ) / 2))⁻¹)
      (-((d : ℝ) * θ' / (2 * θ t)) * ((2 * π * θ t) ^ ((d : ℝ) / 2))⁻¹) t := by
    refine hinv_den.congr_deriv ?_
    rw [Real.rpow_sub h2pi_pos, Real.rpow_one]
    field_simp [h2pi_pos.ne', hrpow_pos.ne', Real.pi_ne_zero]
  have hpre : HasDerivAt (fun s ↦ n / (2 * π * θ s) ^ ((d : ℝ) / 2))
      ((n / (2 * π * θ t) ^ ((d : ℝ) / 2)) * (-(d : ℝ) * θ' / (2 * θ t))) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv_sim.const_mul n
  have hnorm_sq : HasDerivAt (fun s ↦ ‖v - u s‖ ^ 2) (-2 * ⟪u', v - u t⟫) t := by
    convert ((hasDerivAt_const t v).sub hu).norm_sq using 1
    simp only [Pi.sub_apply, zero_sub, inner_neg_right, real_inner_comm]; ring
  have harg : HasDerivAt (fun s ↦ -‖v - u s‖ ^ 2 / (2 * θ s))
      (⟪u', v - u t⟫ / θ t + ‖v - u t‖ ^ 2 * θ' / (2 * θ t ^ 2)) t := by
    refine (hnorm_sq.fun_neg.fun_div (hθ.const_mul 2)
      (mul_ne_zero two_ne_zero hθ_pos.ne')).congr_deriv ?_
    field_simp [hθ_pos.ne']; ring
  have hexp : HasDerivAt (fun s ↦ exp (-‖v - u s‖ ^ 2 / (2 * θ s)))
      ((⟪u', v - u t⟫ / θ t + ‖v - u t‖ ^ 2 * θ' / (2 * θ t ^ 2)) *
        exp (-‖v - u t‖ ^ 2 / (2 * θ t))) t := by
    convert harg.exp using 1; ring
  convert (hpre.mul hexp).congr_deriv ?_ using 1
  · ext s; rw [congrFun (maxwellian_def n (u s) (θ s)) v]; rfl
  · rw [congrFun (maxwellian_def n (u t) (θ t)) v]
    field_simp [hθ_pos.ne']; ring

/-- Closed-form velocity-space action of `pairwiseCollisionOp` on an isotropic Maxwellian
`maxwellian n u θ`. -/
theorem pairwiseCollisionOp_maxwellian_eq {n θ θ_mix : ℝ} (hn : 0 < n) (hθ : 0 < θ)
    (hθ_mix : θ_mix ≠ 0) (lam : ℝ) (u u_mix v : Vel d) :
    pairwiseCollisionOp lam θ_mix u_mix (maxwellian n u θ) v =
      lam * maxwellian n u θ v *
        (((θ_mix - θ) / θ) * (‖v - u‖ ^ 2 / θ - (d : ℝ)) +
          ⟪u_mix - u, v - u⟫ / θ) := by
  let M := maxwellian n u θ
  have hM_cd : ContDiff ℝ ∞ M := maxwellian_contDiff u
  have hM_diff : DifferentiableAt ℝ M v := hM_cd.differentiable (by simp) v
  have hgradM (w : Vel d) : ∇ M w = M w • ((-θ⁻¹) • (w - u)) := by
    have hMd := hM_cd.differentiable (by simp) w
    have hlog := ((Real.hasDerivAt_log (maxwellian_pos hn hθ u w).ne').comp_hasGradientAt
      hMd.hasGradientAt).gradient
    have hsmul := congrArg (M w • ·) (hlog.symm.trans (gradient_log_maxwellian hn hθ u w))
    rwa [smul_smul, mul_inv_cancel₀ (maxwellian_pos hn hθ u w).ne', one_smul] at hsmul
  let c : ℝ := lam * (1 - θ_mix / θ)
  let F : Vel d → Vel d := fun w ↦ c • (w - u) + lam • (u - u_mix)
  have hF_lin : F = fun w : Vel d ↦ c • w + (lam • (u - u_mix) - c • u) :=
    funext fun w ↦ by dsimp [F]; module
  have hF_diff : DifferentiableAt ℝ F v :=
    hF_lin ▸ ((differentiableAt_fun_id.const_smul c).add_const _)
  have hdivF : vecDivergence F v = c * (d : ℝ) := by
    have hfd : fderiv ℝ F v = c • ContinuousLinearMap.id ℝ (Vel d) :=
      (hF_lin ▸ (((hasFDerivAt_id v : HasFDerivAt (fun w : Vel d ↦ w) _ v).const_smul c
        ).add_const _)).fderiv
    rw [vecDivergence_eq_sum, hfd]; simp [real_inner_smul_right, mul_comm]
  have hflux : (fun w ↦ (lam * θ_mix) • ((M w / θ_mix) • (w - u_mix) + ∇ M w)) =
      fun w ↦ M w • F w := by
    funext w; rw [hgradM w]; dsimp only [F, c]
    ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hθ_mix, hθ.ne']; ring
  rw [pairwiseCollisionOp_def, ← vecDivergence_const_smul (lam * θ_mix) _ v, hflux,
    vecDivergence_smul hM_diff hF_diff, hdivF, hgradM v]
  rw [real_inner_smul_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ⟪v - u, u - u_mix⟫ = -⟪u_mix - u, v - u⟫ by
      rw [real_inner_comm, ← neg_sub u_mix u, inner_neg_left]]
  dsimp only [M, c]; field_simp [hθ.ne']; ring

end MaxwellianAction

section MaxwellianSmoothness
variable {d N : ℕ}

private lemma maxwellian_uniform_domination {n : ℝ} (hn : 0 < n) {u u' : ℝ → Vel d}
    {θ θ' : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hu_cont : ContinuousOn u K) (hu'_cont : ContinuousOn u' K) (hθ_cont : ContinuousOn θ K)
    (hθ'_cont : ContinuousOn θ' K) (hθ_pos : ∀ s ∈ K, 0 < θ s) :
    ∃ (M₀ C₁ C₂ : ℝ), 0 < M₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ s ∈ K, ∀ v : Vel d,
      maxwellian n (u s) (θ s) v ≤ M₀ * exp (-‖v‖) ∧
      |maxwellian n (u s) (θ s) v *
        ((θ' s / (2 * θ s)) * (‖v - u s‖ ^ 2 / θ s - (d : ℝ)) +
          ⟪u' s, v - u s⟫ / θ s)| ≤ C₁ * M₀ * (1 + ‖v‖) ^ 2 * exp (-1 * ‖v‖) ∧
      |log (maxwellian n (u s) (θ s) v)| ≤ C₂ * (1 + ‖v‖) ^ 2 := by
  obtain ⟨t₁, ht₁, hmin⟩ := hK.exists_isMinOn hK_ne hθ_cont
  obtain ⟨t₂, ht₂, hmax⟩ := hK.exists_isMaxOn hK_ne hθ_cont
  obtain ⟨t₃, _, hu_max⟩ := hK.exists_isMaxOn hK_ne hu_cont.norm
  obtain ⟨t₄, _, hUp⟩ := hK.exists_isMaxOn hK_ne hu'_cont.norm
  obtain ⟨t₅, _, hΘp⟩ := hK.exists_isMaxOn hK_ne hθ'_cont.abs
  let θ_min := θ t₁; let θ_max := θ t₂; let U_max := ‖u t₃‖
  let Up_max := ‖u' t₄‖; let Θp_max := |θ' t₅|
  have hθ_min : 0 < θ_min := hθ_pos t₁ ht₁
  have hθ_minmax : θ_min ≤ θ_max := hmin ht₂
  have hθ_max : 0 < θ_max := lt_of_lt_of_le hθ_min hθ_minmax
  have hU_max : 0 ≤ U_max := norm_nonneg _
  let A_max : ℝ := n / (2 * π * θ_min) ^ ((d : ℝ) / 2)
  let M₀ : ℝ := A_max * exp ((1 / 2 : ℝ) * θ_max + U_max)
  let C₁ : ℝ := (Θp_max / (2 * θ_min)) * ((1 + U_max) ^ 2 / θ_min + (d : ℝ)) +
    (Up_max * (1 + U_max)) / θ_min
  let C₂ : ℝ := |log n| + ((d : ℝ) / 2) * (|log (2 * π)| + max |log θ_min| |log θ_max|) +
    (1 + U_max) ^ 2 / (2 * θ_min)
  refine ⟨M₀, C₁, C₂, by positivity, by positivity, by positivity, fun s hs v ↦ ?_⟩
  have hs_min : θ_min ≤ θ s := hmin hs
  have hs_max : θ s ≤ θ_max := hmax hs
  have hs_u : ‖u s‖ ≤ U_max := hu_max hs
  have hθs : 0 < θ s := hθ_pos s hs
  have hMf : maxwellian n (u s) (θ s) v ≤ M₀ * exp (-‖v‖) := by
    have hA_le : n / (2 * π * θ s) ^ ((d : ℝ) / 2) ≤ A_max :=
      div_le_div_of_nonneg_left hn.le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity))
    have hquad : -‖v - u s‖ ^ 2 / (2 * θ s) ≤ (1 / 2 : ℝ) * θ_max + U_max - ‖v‖ := by
      have h1 : -‖v - u s‖ ^ 2 / (2 * θ s) ≤ -‖v - u s‖ ^ 2 / (2 * θ_max) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h2 : -‖v - u s‖ ^ 2 / (2 * θ_max) ≤ (1 / 2 : ℝ) * θ_max - ‖v - u s‖ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖v - u s‖ - θ_max)]
      linarith [norm_sub_norm_le v (u s)]
    rw [congrFun (maxwellian_def n (u s) (θ s)) v]
    refine (mul_le_mul hA_le (exp_le_exp.mpr hquad) (exp_pos _).le (by positivity)).trans_eq ?_
    dsimp [M₀]; rw [sub_eq_add_neg, exp_add, mul_assoc]
  have hvu : ‖v - u s‖ ≤ (1 + U_max) * (1 + ‖v‖) := by
    nlinarith [norm_sub_le v (u s), norm_nonneg v, hs_u]
  have h1v : 1 ≤ (1 + ‖v‖) ^ 2 ∧ 1 + ‖v‖ ≤ (1 + ‖v‖) ^ 2 :=
    ⟨by nlinarith [norm_nonneg v], by nlinarith [norm_nonneg v]⟩
  have hsq_le : ‖v - u s‖ ^ 2 ≤ (1 + U_max) ^ 2 * (1 + ‖v‖) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hvu 2
  have hdf : |maxwellian n (u s) (θ s) v * ((θ' s / (2 * θ s)) * (‖v - u s‖ ^ 2 / θ s - (d : ℝ)) +
      ⟪u' s, v - u s⟫ / θ s)| ≤ C₁ * M₀ * (1 + ‖v‖) ^ 2 * exp (-1 * ‖v‖) := by
    have hterm1 : |θ' s / (2 * θ s)| * |‖v - u s‖ ^ 2 / θ s - (d : ℝ)| ≤
        (Θp_max / (2 * θ_min)) * ((1 + U_max) ^ 2 / θ_min + (d : ℝ)) * (1 + ‖v‖) ^ 2 := by
      have h_a : |θ' s / (2 * θ s)| ≤ Θp_max / (2 * θ_min) := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hθs)]
        exact div_le_div₀ (abs_nonneg _) (by exact hΘp hs) (by positivity) (by linarith)
      have h_b : |‖v - u s‖ ^ 2 / θ s - (d : ℝ)| ≤
          ((1 + U_max) ^ 2 / θ_min + (d : ℝ)) * (1 + ‖v‖) ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hθs.le), abs_of_nonneg (Nat.cast_nonneg d)]
        have hdiv : ‖v - u s‖ ^ 2 / θ s ≤ ((1 + U_max) ^ 2 / θ_min) * (1 + ‖v‖) ^ 2 := by
          rw [div_mul_eq_mul_div]; exact div_le_div₀ (by positivity) hsq_le hθ_min hs_min
        nlinarith [mul_le_mul_of_nonneg_left h1v.1 (Nat.cast_nonneg d)]
      calc |θ' s / (2 * θ s)| * |‖v - u s‖ ^ 2 / θ s - (d : ℝ)|
          ≤ (Θp_max / (2 * θ_min)) * (((1 + U_max) ^ 2 / θ_min + (d : ℝ)) * (1 + ‖v‖) ^ 2) :=
            mul_le_mul h_a h_b (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hterm2 : |⟪u' s, v - u s⟫ / θ s| ≤ ((Up_max * (1 + U_max)) / θ_min) * (1 + ‖v‖) ^ 2 := by
      rw [abs_div, abs_of_pos hθs]
      have hin : |⟪u' s, v - u s⟫| ≤ Up_max * (1 + U_max) * (1 + ‖v‖) ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hmul := mul_le_mul (hUp hs) hvu (norm_nonneg _) (norm_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left h1v.2 (by positivity : 0 ≤ Up_max * (1 + U_max))]
      calc |⟪u' s, v - u s⟫| / θ s ≤ (Up_max * (1 + U_max) * (1 + ‖v‖) ^ 2) / θ_min :=
            div_le_div₀ (by positivity) hin hθ_min hs_min
        _ = _ := by ring
    rw [abs_mul, abs_of_pos (maxwellian_pos hn hθs (u s) v)]
    have hfac : |θ' s / (2 * θ s) * (‖v - u s‖ ^ 2 / θ s - (d : ℝ)) + ⟪u' s, v - u s⟫ / θ s| ≤
        C₁ * (1 + ‖v‖) ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [hterm1, hterm2, show (Θp_max / (2 * θ_min)) * ((1 + U_max) ^ 2 / θ_min +
        (d : ℝ)) * (1 + ‖v‖) ^ 2 + ((Up_max * (1 + U_max)) / θ_min) * (1 + ‖v‖) ^ 2 =
        C₁ * (1 + ‖v‖) ^ 2 by dsimp [C₁]; ring]
    calc maxwellian n (u s) (θ s) v * |_| ≤ (M₀ * exp (-‖v‖)) * (C₁ * (1 + ‖v‖) ^ 2) :=
          mul_le_mul hMf hfac (abs_nonneg _) (by positivity)
      _ = C₁ * M₀ * (1 + ‖v‖) ^ 2 * exp (-1 * ‖v‖) := by rw [neg_one_mul]; ring
  have hlog_bd : |log (maxwellian n (u s) (θ s) v)| ≤ C₂ * (1 + ‖v‖) ^ 2 := by
    have hlog_θ : |log (θ s)| ≤ max |log θ_min| |log θ_max| := by
      rw [abs_le]
      have hlo := log_le_log hθ_min hs_min
      have hhi := log_le_log hθs hs_max
      exact ⟨by linarith [neg_abs_le (log θ_min), le_max_left |log θ_min| |log θ_max|],
        by linarith [le_abs_self (log θ_max), le_max_right |log θ_min| |log θ_max|]⟩
    have hlog_eq : log (maxwellian n (u s) (θ s) v) = log n - ((d : ℝ) / 2) *
        (log (2 * π) + log (θ s)) - ‖v - u s‖ ^ 2 / (2 * θ s) := by
      rw [congrFun (maxwellian_def n (u s) (θ s)) v, log_mul (by positivity) (exp_pos _).ne',
        log_exp, log_div hn.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        log_rpow (by positivity), log_mul (by positivity) hθs.ne']
      ring
    have hdiv :
        ‖v - u s‖ ^ 2 / (2 * θ s) ≤ ((1 + U_max) ^ 2 / (2 * θ_min)) * (1 + ‖v‖) ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hsq_le (by positivity) (by linarith)
    rw [hlog_eq]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _)
      (by rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]))).trans ?_
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) zero_le_two : 0 ≤ (d : ℝ) / 2)]
    have h2 := mul_le_mul_of_nonneg_left
      ((abs_add_le (log (2 * π)) (log (θ s))).trans (add_le_add le_rfl hlog_θ))
      (div_nonneg (Nat.cast_nonneg d) zero_le_two)
    dsimp [C₂]
    nlinarith [mul_le_mul_of_nonneg_left h1v.1 (abs_nonneg (log n)),
      mul_le_mul_of_nonneg_left h1v.1 (by positivity :
        0 ≤ ((d : ℝ) / 2) * (|log (2 * π)| + max |log θ_min| |log θ_max|))]
  exact ⟨hMf, hdf, hlog_bd⟩

private lemma single_species_maxwellian_evolution {U I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hU : IsOpen U) (hIU : I ⊆ U) {n : ℝ} (hn : 0 < n) {u u' : ℝ → Vel d} {θ θ' : ℝ → ℝ}
    (hθ_pos : ∀ s ∈ U, 0 < θ s) (hu_deriv : ∀ s ∈ U, HasDerivAt u (u' s) s)
    (hu'_cont : ContinuousOn u' U) (hθ_deriv : ∀ s ∈ U, HasDerivAt θ (θ' s) s)
    (hθ'_cont : ContinuousOn θ' U) :
    let f : ℝ → Vel d → ℝ := fun s ↦ maxwellian n (u s) (θ s)
    (∀ t ∈ I, IsAdmissibleVelocityDensity d (f t)) ∧
    (∀ t ∈ I, ∀ v : Vel d, DifferentiableWithinAt ℝ (fun s ↦ f s v) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt (fun s ↦ numberDensity (f s))
      (∫ v, derivWithin (fun s ↦ f s v) I t) I t) ∧
    (∀ t ∈ I, ∀ m : ℝ, HasDerivWithinAt (fun s ↦ massDensity m (f s) • bulkVelocity m (f s))
      (∫ v, (m * derivWithin (fun s ↦ f s v) I t) • v) I t) ∧
    (∀ t ∈ I, ∀ m : ℝ, HasDerivWithinAt (fun s ↦ kineticEnergyDensity m (f s))
      ((1 / 2 : ℝ) * ∫ v, m * ‖v‖ ^ 2 * derivWithin (fun s ↦ f s v) I t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt (fun s ↦ speciesEntropy (f s))
      (∫ v, log (f t v) * derivWithin (fun s ↦ f s v) I t) I t) := by
  intro f
  have hu_cont : ContinuousOn u U :=
    fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt
  have hθ_cont : ContinuousOn θ U :=
    fun s hs ↦ (hθ_deriv s hs).continuousAt.continuousWithinAt
  have hadm : ∀ s ∈ U, IsAdmissibleVelocityDensity d (f s) :=
    fun s hs ↦ isAdmissibleVelocityDensity_maxwellian hn (hθ_pos s hs) (u s)
  let df : ℝ → Vel d → ℝ := fun s v ↦ f s v *
    ((θ' s / (2 * θ s)) * (‖v - u s‖ ^ 2 / θ s - (d : ℝ)) + ⟪u' s, v - u s⟫ / θ s)
  have hdiff_pt : ∀ s ∈ U, ∀ v : Vel d, HasDerivAt (fun r ↦ f r v) (df s v) s :=
    fun s hs v ↦ hasDerivAt_maxwellian n (hθ_pos s hs) (hu_deriv s hs) (hθ_deriv s hs) v
  have hderiv_eq : ∀ t ∈ I, ∀ v : Vel d, derivWithin (fun s ↦ f s v) I t = df t v :=
    fun t ht v ↦ (hdiff_pt t (hIU ht) v).hasDerivWithinAt.derivWithin (hI t ht)
  have hdf_cont : ∀ t ∈ U, Continuous (df t) := fun t _ ↦ by
    have hvu : Continuous (fun v : Vel d ↦ v - u t) := continuous_id.sub continuous_const
    exact (maxwellian_contDiff (u t)).continuous.mul
      ((continuous_const.mul (((continuous_norm.comp hvu).pow 2).div_const _ |>.sub
        continuous_const)).add ((continuous_const.inner hvu).div_const _))
  refine ⟨fun t ht ↦ hadm t (hIU ht),
    fun t ht v ↦ (hdiff_pt t (hIU ht) v).hasDerivWithinAt.differentiableWithinAt,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t (hIU ht)
    have hK_sub : Metric.closedBall t (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    obtain ⟨M₀, C₁, _, hM₀, hC₁, _, hbd⟩ := maxwellian_uniform_domination hn
      (isCompact_closedBall t (ε / 2)) ⟨t, mem_closedBall_self (half_pos hε).le⟩
      (hu_cont.mono hK_sub) (hu'_cont.mono hK_sub) (hθ_cont.mono hK_sub)
      (hθ'_cont.mono hK_sub) (fun s hs ↦ hθ_pos s (hK_sub hs))
    have hd_num := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
      (bound := fun v ↦ C₁ * M₀ * (1 + ‖v‖) ^ 2 * exp (-1 * ‖v‖))
      (Metric.closedBall_mem_nhds t (half_pos hε))
      (Filter.Eventually.mono (hU.mem_nhds (hIU ht)) fun s hs ↦
        (hadm s hs).contDiff.continuous.aestronglyMeasurable)
      (hadm t (hIU ht)).integrable (hdf_cont t (hIU ht)).aestronglyMeasurable
      (ae_of_all _ fun v s hs ↦ (hbd s hs v).2.1)
      (by simpa only [mul_assoc] using
        (integrable_pow_mul_exp_neg_norm (d := d) zero_lt_one 2).const_mul (C₁ * M₀))
      (ae_of_all _ fun v s hs ↦ hdiff_pt s (hK_sub hs) v)).2
    exact hd_num.hasDerivWithinAt.congr_deriv (by congr 1; ext v; exact (hderiv_eq t ht v).symm)
  · intro t ht m
    by_cases hm0 : m = 0
    · subst hm0; simpa [massDensity_def] using hasDerivWithinAt_const t I (0 : Vel d)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t (hIU ht)
    have hK_sub : Metric.closedBall t (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    obtain ⟨M₀, C₁, _, hM₀, hC₁, _, hbd⟩ := maxwellian_uniform_domination hn
      (isCompact_closedBall t (ε / 2)) ⟨t, mem_closedBall_self (half_pos hε).le⟩
      (hu_cont.mono hK_sub) (hu'_cont.mono hK_sub) (hθ_cont.mono hK_sub)
      (hθ'_cont.mono hK_sub) (fun s hs ↦ hθ_pos s (hK_sub hs))
    have hd_mom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s v ↦ (m * f s v) • v) (F' := fun s v ↦ (m * df s v) • v)
      (bound := fun v ↦ |m| * C₁ * M₀ * (1 + ‖v‖) ^ 3 * exp (-1 * ‖v‖))
      (Metric.closedBall_mem_nhds t (half_pos hε))
      (Filter.Eventually.mono (hU.mem_nhds (hIU ht)) fun s hs ↦
        ((continuous_const.mul (hadm s hs).contDiff.continuous).smul
          continuous_id).aestronglyMeasurable)
      (((hadm t (hIU ht)).integrable_smul_id.smul m).congr (ae_of_all _ fun v ↦ by
        simp [mul_smul]))
      (((continuous_const.mul (hdf_cont t (hIU ht))).smul continuous_id).aestronglyMeasurable)
      (ae_of_all _ fun v s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |m| * |df s v| * ‖v‖
            ≤ |m| * (C₁ * M₀ * (1 + ‖v‖) ^ 2 * exp (-1 * ‖v‖)) * (1 + ‖v‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hbd s hs v).2.1 (abs_nonneg m))
                (by linarith [norm_nonneg v]) (norm_nonneg v) (by positivity)
          _ = |m| * C₁ * M₀ * (1 + ‖v‖) ^ 3 * exp (-1 * ‖v‖) := by ring)
      (by simpa only [mul_assoc] using
        (integrable_pow_mul_exp_neg_norm (d := d) zero_lt_one 3).const_mul (|m| * C₁ * M₀))
      (ae_of_all _ fun v s hs ↦ ((hdiff_pt s (hK_sub hs) v).const_mul m).smul_const v)).2
    have hmom_eq : ∀ s ∈ I, massDensity m (f s) • bulkVelocity m (f s) =
        ∫ v, (m * f s v) • v := fun s hs ↦ by
      have hρ : massDensity m (f s) ≠ 0 :=
        mul_ne_zero hm0 (hadm s (hIU hs)).numberDensity_pos.ne'
      rw [bulkVelocity_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]
    exact (hd_mom.hasDerivWithinAt.congr_of_mem hmom_eq ht).congr_deriv
      (by congr 1; ext v; rw [hderiv_eq t ht v])
  · intro t ht m
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t (hIU ht)
    have hK_sub : Metric.closedBall t (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    obtain ⟨M₀, C₁, _, hM₀, hC₁, _, hbd⟩ := maxwellian_uniform_domination hn
      (isCompact_closedBall t (ε / 2)) ⟨t, mem_closedBall_self (half_pos hε).le⟩
      (hu_cont.mono hK_sub) (hu'_cont.mono hK_sub) (hθ_cont.mono hK_sub)
      (hθ'_cont.mono hK_sub) (fun s hs ↦ hθ_pos s (hK_sub hs))
    have hd_kin := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s v ↦ m * ‖v‖ ^ 2 * f s v) (F' := fun s v ↦ m * ‖v‖ ^ 2 * df s v)
      (bound := fun v ↦ |m| * C₁ * M₀ * (1 + ‖v‖) ^ 4 * exp (-1 * ‖v‖))
      (Metric.closedBall_mem_nhds t (half_pos hε))
      (Filter.Eventually.mono (hU.mem_nhds (hIU ht)) fun s hs ↦
        ((continuous_const.mul (continuous_norm.pow 2)).mul
          (hadm s hs).contDiff.continuous).aestronglyMeasurable)
      (((hadm t (hIU ht)).integrable_norm_sq.const_mul m).congr (ae_of_all _ fun v ↦ by ring))
      (((continuous_const.mul (continuous_norm.pow 2)).mul
        (hdf_cont t (hIU ht))).aestronglyMeasurable)
      (ae_of_all _ fun v s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
        calc |m| * ‖v‖ ^ 2 * |df s v|
            ≤ |m| * (1 + ‖v‖) ^ 2 * (C₁ * M₀ * (1 + ‖v‖) ^ 2 * exp (-1 * ‖v‖)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg v) (by linarith) 2) (abs_nonneg m))
                (hbd s hs v).2.1 (abs_nonneg _) (by positivity)
          _ = |m| * C₁ * M₀ * (1 + ‖v‖) ^ 4 * exp (-1 * ‖v‖) := by ring)
      (by simpa only [mul_assoc] using
        (integrable_pow_mul_exp_neg_norm (d := d) zero_lt_one 4).const_mul (|m| * C₁ * M₀))
      (ae_of_all _ fun v s hs ↦ (hdiff_pt s (hK_sub hs) v).const_mul (m * ‖v‖ ^ 2))).2
    exact (hd_kin.const_mul (1 / 2 : ℝ)).hasDerivWithinAt.congr_deriv
      (by congr 2; ext v; rw [hderiv_eq t ht v])
  · intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t (hIU ht)
    have hK_sub : Metric.closedBall t (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    obtain ⟨M₀, C₁, C₂, hM₀, hC₁, hC₂, hbd⟩ := maxwellian_uniform_domination hn
      (isCompact_closedBall t (ε / 2)) ⟨t, mem_closedBall_self (half_pos hε).le⟩
      (hu_cont.mono hK_sub) (hu'_cont.mono hK_sub) (hθ_cont.mono hK_sub)
      (hθ'_cont.mono hK_sub) (fun s hs ↦ hθ_pos s (hK_sub hs))
    have hlog_t_cont : Continuous (fun v ↦ log (f t v)) :=
      continuous_iff_continuousAt.mpr fun v ↦
        (continuousAt_log (maxwellian_pos hn (hθ_pos t (hIU ht)) (u t) v).ne').comp
          (maxwellian_contDiff (u t)).continuous.continuousAt
    have hd_ent := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s v ↦ f s v * log (f s v) - f s v) (F' := fun s v ↦ log (f s v) * df s v)
      (bound := fun v ↦ C₂ * C₁ * M₀ * (1 + ‖v‖) ^ 4 * exp (-1 * ‖v‖))
      (Metric.closedBall_mem_nhds t (half_pos hε))
      (Filter.Eventually.mono (hU.mem_nhds (hIU ht)) fun s hs ↦
        (((hadm s hs).contDiff.continuous.mul (continuous_iff_continuousAt.mpr fun v ↦
          (continuousAt_log (maxwellian_pos hn (hθ_pos s hs) (u s) v).ne').comp
            (hadm s hs).contDiff.continuous.continuousAt)).sub
          (hadm s hs).contDiff.continuous).aestronglyMeasurable)
      (hadm t (hIU ht)).integrable_speciesEntropy
      (hlog_t_cont.mul (hdf_cont t (hIU ht))).aestronglyMeasurable
      (ae_of_all _ fun v s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |log (f s v)| * |df s v|
            ≤ (C₂ * (1 + ‖v‖) ^ 2) * (C₁ * M₀ * (1 + ‖v‖) ^ 2 * exp (-1 * ‖v‖)) :=
              mul_le_mul (hbd s hs v).2.2 (hbd s hs v).2.1 (abs_nonneg _) (by positivity)
          _ = C₂ * C₁ * M₀ * (1 + ‖v‖) ^ 4 * exp (-1 * ‖v‖) := by ring)
      (by simpa only [mul_assoc] using
        (integrable_pow_mul_exp_neg_norm (d := d) zero_lt_one 4).const_mul (C₂ * C₁ * M₀))
      (ae_of_all _ fun v s hs ↦ by
        have hfp := hdiff_pt s (hK_sub hs) v
        have hfpos : 0 < f s v := maxwellian_pos hn (hθ_pos s (hK_sub hs)) (u s) v
        refine ((hfp.mul (hfp.log hfpos.ne')).sub hfp).congr_deriv ?_
        field_simp [hfpos.ne']; ring)).2
    exact hd_ent.hasDerivWithinAt.congr_deriv (by congr 1; ext v; rw [hderiv_eq t ht v])

/-- Any multi-species family of $C^1$ Maxwellian trajectories `maxwellian (n i) (u i t) (θ i t)`
with `0 < n i` and `0 < θ i t` on an open set `U ⊇ I` satisfies `IsSmoothTimeEvolution d N I`. -/
theorem isSmoothTimeEvolution_maxwellian {U I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hU : IsOpen U)
    (hIU : I ⊆ U) {n : Fin N → ℝ} (hn : ∀ i, 0 < n i) {u u' : Fin N → ℝ → Vel d}
    {θ θ' : Fin N → ℝ → ℝ} (hθ_pos : ∀ i, ∀ s ∈ U, 0 < θ i s)
    (hu_deriv : ∀ i, ∀ s ∈ U, HasDerivAt (u i) (u' i s) s)
    (hu'_cont : ∀ i, ContinuousOn (u' i) U)
    (hθ_deriv : ∀ i, ∀ s ∈ U, HasDerivAt (θ i) (θ' i s) s)
    (hθ'_cont : ∀ i, ContinuousOn (θ' i) U) :
    IsSmoothTimeEvolution d N I (fun i s ↦ maxwellian (n i) (u i s) (θ i s)) := by
  have h (i : Fin N) := single_species_maxwellian_evolution (d := d) hI hU hIU (hn i)
    (hθ_pos i) (hu_deriv i) (hu'_cont i) (hθ_deriv i) (hθ'_cont i)
  exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2.1,
    fun i ↦ (h i).2.2.2.1, fun i ↦ (h i).2.2.2.2.1, fun i ↦ (h i).2.2.2.2.2⟩

/-- Exact characterization reducing `IsMLBSolution` for a Maxwellian trajectory family
`maxwellian (n i) (u i t) (θ i t)` to the bulk-velocity and thermal-speed ODEs. -/
theorem isMLBSolution_maxwellian {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (hd : d ≠ 0)
    {m n : Fin N → ℝ} (hm : ∀ i, m i ≠ 0) (hn : ∀ i, 0 < n i)
    {lam α β γ : ℝ → Fin N → Fin N → ℝ} {u u' : Fin N → ℝ → Vel d} {θ θ' : Fin N → ℝ → ℝ}
    (hθ_pos : ∀ i, ∀ t ∈ I, 0 < θ i t)
    (hu_deriv : ∀ i, ∀ t ∈ I, HasDerivAt (u i) (u' i t) t)
    (hθ_deriv : ∀ i, ∀ t ∈ I, HasDerivAt (θ i) (θ' i t) t)
    (hθm_ne : ∀ i j, ∀ t ∈ I, mixtureTheta (m i)
      (mixtureTemperature d (β t) (γ t) (fun k ↦ u k t) (fun k ↦ m k * θ k t) i j) ≠ 0)
    (hu_ode : ∀ i, ∀ t ∈ I,
      u' i t = ∑ j : Fin N, lam t i j • (mixtureBulkVelocity (α t) (fun k ↦ u k t) i j - u i t))
    (hθ_ode : ∀ i, ∀ t ∈ I, θ' i t / 2 = ∑ j : Fin N, lam t i j * (mixtureTheta (m i)
      (mixtureTemperature d (β t) (γ t) (fun k ↦ u k t) (fun k ↦ m k * θ k t) i j) - θ i t)) :
    IsMLBSolution I m lam α β γ (fun i s ↦ maxwellian (n i) (u i s) (θ i s)) := by
  intro i t ht v
  have hmom (k : Fin N) := moments_maxwellian (hn k) (hm k) (hθ_pos k t ht) hd (u k t)
  have hu_eq : (fun k ↦ bulkVelocity (m k) (maxwellian (n k) (u k t) (θ k t))) = fun k ↦ u k t :=
    funext fun k ↦ (hmom k).2.1
  have hT_eq : (fun k ↦ temperature d (m k) (maxwellian (n k) (u k t) (θ k t))) =
      fun k ↦ m k * θ k t :=
    funext fun k ↦ (hmom k).2.2.1
  rw [(hasDerivAt_maxwellian (n i) (hθ_pos i t ht) (hu_deriv i t ht)
    (hθ_deriv i t ht) v).hasDerivWithinAt.derivWithin (hI t ht), hu_eq, hT_eq,
    hu_ode i t ht]
  have hθ_ode' : θ' i t / (2 * θ i t) = ∑ j : Fin N, lam t i j * ((mixtureTheta (m i)
      (mixtureTemperature d (β t) (γ t) (fun k ↦ u k t) (fun k ↦ m k * θ k t) i j) - θ i t) /
      θ i t) := by
    rw [show θ' i t / (2 * θ i t) = (θ' i t / 2) / θ i t by ring, hθ_ode i t ht, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hθ_ode', sum_inner, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairwiseCollisionOp_maxwellian_eq (hn i) (hθ_pos i t ht) (hθm_ne i j t ht),
    real_inner_smul_left]
  ring

end MaxwellianSmoothness
end Papers.arxiv_2404_11775
