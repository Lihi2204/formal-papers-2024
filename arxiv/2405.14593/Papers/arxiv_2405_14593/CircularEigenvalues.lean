module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.CircularCritical

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigenvalue Modulus and Saddle Maximizer (`\ref{prop:origin_modulus_eigenvalue}`)

Eigenvalue branches `\hat{\lambda}_{\AV}(\sigma; \delta)` and `\lambda_{\AV}(\Gamma; L)`,
saddle maximizer `\Gamma_*(L)`, quantitative bounds, and center monotonicity of the circular
linearization from `arXiv:2405.14593v1` (compiled `Averaged.tex`, Proposition
`\ref{prop:origin_modulus_eigenvalue}`, Remark `\ref{rmk:first_expression_eigenvalues}`, Section
4.3).

## Main declarations

* `Mcal`, `hatMcal`, `hatLambdaAV`, `lambdaAV`, `Qstar`, `tildeSigmaStar`, `GammaStar`: eigenvalue
  modulus functions and cubic saddle-maximizer critical point.
* `Mcal_eq_hatMcal`, `Mcal_eq_cCirc`, `hatLambdaAV_sq`, `lambdaAV_sq`,
  `originJac_det_eq_neg_Mcal`, `charpoly_originJac_eval_eq_zero_iff`: exact eigenvalue formulas.
* `lambdaAV_saddle_pos`, `lambdaAV_center_pos`, `lambdaAV_parabolic_zero`, `norm_lambdaAV_eq`:
  spectral signs across stability regimes.
* `exists_unique_Qstar_root`, `GammaStar_mem_Ioo`, `lambdaAV_le_GammaStar`,
  `lambdaAV_GammaStar_unique`, `lambdaAV_GammaStar_bounds`: unique saddle maximizer and upper/lower
  bounds.
* `norm_lambdaAV_left_smooth_and_strictAnti`, `norm_lambdaAV_right_smooth_and_strictMono`,
  `prop_origin_modulus_eigenvalue`: center smoothness, monotonicity, and Proposition
  `\ref{prop:origin_modulus_eigenvalue}`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Topology

/-! ### Section 4: Eigenvalue Modulus and Saddle Maximizer -/

/-- Auxiliary squared-eigenvalue function `\mathcal{M}(\sigma; L)`. -/
noncomputable def Mcal (σ L : ℝ) : ℝ :=
  -(gCirc L) ^ 2 * (9 * L ^ 6 / 4) *
    ((betaCirc L) ^ 2 * (aCirc σ) ^ 2 - (tildeBetaCirc L) ^ 2 * (bCirc σ) ^ 2)
/-- Dimensionless squared-eigenvalue function `\widehat{\mathcal{M}}(\sigma; \delta)`. -/
noncomputable def hatMcal (σ d : ℝ) : ℝ := -(1 / 16 : ℝ) * aDeltaPlus σ d * aDeltaMinus σ d
/-- Dimensionless eigenvalue branch `\hat{\lambda}_{\AV}(\sigma; \delta)`. -/
noncomputable def hatLambdaAV (σ d : ℝ) : ℂ :=
  if 0 ≤ hatMcal σ d then (Real.sqrt (hatMcal σ d) : ℂ)
  else Complex.I * (Real.sqrt (-hatMcal σ d) : ℂ)
/-- Eigenvalue branch `\lambda_{\AV}(\Gamma; L)`. -/
noncomputable def lambdaAV (Γ L : ℝ) : ℂ :=
  ((3 * rho0 / (4 * L ^ 7) : ℝ) : ℂ) * hatLambdaAV (Γ / L) (delta L)
/-- Critical-point cubic numerator `Q_*(\sigma; \delta)`. -/
noncomputable def Qstar (σ d : ℝ) : ℝ :=
  (1 + (U2_00 / 2) * d) ^ 2 * (1600 * σ ^ 3 + 1920 * σ ^ 2 + 432 * σ - 32) +
    ((5 * U2_10 / 3) * d) ^ 2 * (16 * σ * (2 * σ + 3) ^ 2)

lemma Mcal_def (σ L : ℝ) :
    Mcal σ L = -(gCirc L) ^ 2 * (9 * L ^ 6 / 4) *
      ((betaCirc L) ^ 2 * (aCirc σ) ^ 2 - (tildeBetaCirc L) ^ 2 * (bCirc σ) ^ 2) := rfl
lemma hatMcal_def (σ d : ℝ) : hatMcal σ d = -(1 / 16 : ℝ) * aDeltaPlus σ d * aDeltaMinus σ d := rfl
lemma hatLambdaAV_def (σ d : ℝ) :
    hatLambdaAV σ d = if 0 ≤ hatMcal σ d then (Real.sqrt (hatMcal σ d) : ℂ)
      else Complex.I * (Real.sqrt (-hatMcal σ d) : ℂ) := rfl
lemma lambdaAV_def (Γ L : ℝ) :
    lambdaAV Γ L = ((3 * rho0 / (4 * L ^ 7) : ℝ) : ℂ) * hatLambdaAV (Γ / L) (delta L) := rfl
lemma Qstar_def (σ d : ℝ) :
    Qstar σ d = (1 + (U2_00 / 2) * d) ^ 2 * (1600 * σ ^ 3 + 1920 * σ ^ 2 + 432 * σ - 32) +
      ((5 * U2_10 / 3) * d) ^ 2 * (16 * σ * (2 * σ + 3) ^ 2) := rfl

/-- Reduction of `\mathcal{M}(\sigma; L)` to `\widehat{\mathcal{M}}(\sigma; \delta(L))`. -/
theorem Mcal_eq_hatMcal {σ L : ℝ} (hL : L ≠ 0) :
    Mcal σ L = (9 * rho0 ^ 2 / (16 * L ^ 14)) * hatMcal σ (delta L) := by
  rw [Mcal_def, hatMcal_def, ← calXPlus_eq_aDeltaPlus, ← calXMinus_eq_aDeltaMinus,
    calXPlus_def, calXMinus_def, gCirc_def, tildeBetaCirc_def]; field_simp [hL]; ring

/-- Explicit factored formula for `\mathcal{M}(\sigma; L)` in terms of `\mathbf{c}_\pm`. -/
theorem Mcal_eq_cCirc {σ L : ℝ} (hL : L ≠ 0) :
    Mcal σ L = -(9 * rho0 ^ 2 / (256 * L ^ 14)) *
      (aCirc σ + rho * (alpha L) ^ 3 * L ^ 4 * cCircMinus σ) *
      (aCirc σ + rho * (alpha L) ^ 3 * L ^ 4 * cCircPlus σ) := by
  rw [Mcal_eq_hatMcal hL, hatMcal_def, ← aDeltaPlus_eq_cCircPlus, ← aDeltaMinus_eq_cCircMinus,
    delta_def]; ring

lemma hatLambdaAV_sq (σ d : ℝ) : hatLambdaAV σ d ^ 2 = (hatMcal σ d : ℂ) := by
  rw [hatLambdaAV_def]; split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith),
      neg_one_mul, Complex.ofReal_neg, neg_neg]

lemma lambdaAV_sq {Γ L : ℝ} (hL : L ≠ 0) : lambdaAV Γ L ^ 2 = (Mcal (Γ / L) L : ℂ) := by
  rw [lambdaAV_def, mul_pow, hatLambdaAV_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Mcal_eq_hatMcal hL]; congr 1; field_simp [hL]; ring

lemma originJac_det_eq_neg_Mcal {Γ L : ℝ} (hL : 0 < L) :
    (originJac L Γ).det = -Mcal (Γ / L) L := by
  rw [originJac_det, Xxi_eq_div hL, Xeta_eq_div hL, Mcal_def,
    calXPlus_def, calXMinus_def, tildeBetaCirc_def]; ring

/-- Exact characterization of the eigenvalues of `originJac L \Gamma` as `\pm \lambda_{\AV}`. -/
theorem charpoly_originJac_eval_eq_zero_iff {Γ L : ℝ} (hL : 0 < L) (μ : ℂ) :
    ((originJac L Γ).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = lambdaAV Γ L ∨ μ = -lambdaAV Γ L := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.trace_fin_two,
    ← Matrix.det_fin_two, originJac_trace, originJac_det_eq_neg_Mcal hL, Complex.ofReal_zero,
    zero_mul, sub_zero, Complex.ofReal_neg, ← lambdaAV_sq hL.ne', ← sub_eq_add_neg,
    show μ ^ 2 - lambdaAV Γ L ^ 2 = (μ - lambdaAV Γ L) * (μ - -lambdaAV Γ L) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma hatMcal_pos_of_saddle {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo (GammaMinus L) (GammaPlus L)) : 0 < hatMcal (Γ / L) (delta L) := by
  have h1 : 0 < aDeltaPlus (Γ / L) (delta L) := by
    have hX := Xxi_sign_of_lt hL ((GammaMinus_mem_Ioo hL).1.trans hΓ.1).le hΓ.2
    rw [Xxi_eq_div hL.1, calXPlus_eq_aDeltaPlus] at hX
    exact (mul_pos_iff_of_pos_left (by positivity [hL.1])).mp hX
  have h2 : aDeltaMinus (Γ / L) (delta L) < 0 := by
    have hX := Xeta_sign_of_gt hL hΓ.1 (hΓ.2.trans (GammaPlus_mem_Ioo hL).2).le
    rw [Xeta_eq_div hL.1, calXMinus_eq_aDeltaMinus] at hX
    nlinarith [show 0 < (3 / 2 : ℝ) * L ^ 3 by positivity [hL.1]]
  rw [hatMcal_def]; nlinarith

private lemma hatMcal_neg_of_center {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo 0 (GammaMinus L) ∪ Set.Ioo (GammaPlus L) (L / 2)) :
    hatMcal (Γ / L) (delta L) < 0 := by
  have hdet := (originJac_det_pos_of_center hL hΓ).1
  rw [originJac_det_eq_neg_Mcal hL.1, Mcal_eq_hatMcal hL.1.ne'] at hdet
  nlinarith [show 0 < 9 * rho0 ^ 2 / (16 * L ^ 14) by positivity [rho0_pos, hL.1]]

private lemma re_lambdaAV_eq_of_nonneg {x L : ℝ} (hL : 0 < L) (hx : 0 ≤ hatMcal x (delta L)) :
    (lambdaAV (L * x) L).re = (3 * rho0 / (4 * L ^ 7)) * Real.sqrt (hatMcal x (delta L)) := by
  rw [lambdaAV_def, mul_div_cancel_left₀ _ hL.ne', hatLambdaAV_def]; split_ifs
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- In the saddle interval `(\Gamma_-(L), \Gamma_+(L))`, `\lambda_{\AV}` is real and positive. -/
theorem lambdaAV_saddle_pos {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo (GammaMinus L) (GammaPlus L)) :
    (lambdaAV Γ L).im = 0 ∧ 0 < (lambdaAV Γ L).re := by
  have hm := hatMcal_pos_of_saddle hL hΓ; have hnn : 0 ≤ hatMcal (Γ / L) (delta L) := hm.le
  rw [lambdaAV_def, hatLambdaAV_def]; split_ifs; rw [← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, mul_pos (by positivity [rho0_pos, hL.1]) (Real.sqrt_pos.mpr hm)⟩

/-- In the center intervals, `\lambda_{\AV}` is purely imaginary with `-i \lambda_{\AV} > 0`. -/
theorem lambdaAV_center_pos {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo 0 (GammaMinus L) ∪ Set.Ioo (GammaPlus L) (L / 2)) :
    (lambdaAV Γ L).re = 0 ∧ 0 < (lambdaAV Γ L).im ∧
      (-Complex.I * lambdaAV Γ L).im = 0 ∧ 0 < (-Complex.I * lambdaAV Γ L).re := by
  have hnot : ¬ 0 ≤ hatMcal (Γ / L) (delta L) := (hatMcal_neg_of_center hL hΓ).not_ge
  rw [lambdaAV_def, hatLambdaAV_def]; split_ifs
  have hp : 0 < 3 * rho0 / (4 * L ^ 7) := by positivity [rho0_pos, hL.1]
  have hs := Real.sqrt_pos.mpr (by linarith [hatMcal_neg_of_center hL hΓ] :
    0 < -hatMcal (Γ / L) (delta L))
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  refine ⟨by ring, ?_, by ring, ?_⟩ <;> nlinarith

/-- At `\Gamma = \Gamma_\pm(L)`, `\lambda_{\AV}(\Gamma; L) = 0`. -/
theorem lambdaAV_parabolic_zero {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ = GammaMinus L ∨ Γ = GammaPlus L) : lambdaAV Γ L = 0 := by
  have h0 : hatMcal (Γ / L) (delta L) = 0 := by
    rw [hatMcal_def]; rcases hΓ with rfl | rfl
    · have hm := sigmaMinus_mem_Ioo hL
      have hz := (calXMinus_eq_zero_iff ⟨hm.1.le, by linarith [hm.2, mResonance_bounds.2]⟩
        ⟨hL.1.le, hL.2⟩).mpr rfl
      rw [calXMinus_eq_aDeltaMinus, sigmaMinus_def] at hz
      rw [GammaMinus_def, mul_div_cancel_left₀ _ hL.1.ne', sigmaMinus_def, hz, mul_zero]
    · have hm := sigmaPlus_mem_Ioo hL
      have hz := (calXPlus_eq_zero_iff ⟨by linarith [hm.1, mResonance_pos], by linarith [hm.2]⟩
        ⟨hL.1.le, hL.2⟩).mpr rfl
      rw [calXPlus_eq_aDeltaPlus, sigmaPlus_def] at hz
      rw [GammaPlus_def, mul_div_cancel_left₀ _ hL.1.ne', sigmaPlus_def, hz, mul_zero, zero_mul]
  have hge : 0 ≤ hatMcal (Γ / L) (delta L) := h0.ge
  rw [lambdaAV_def, hatLambdaAV_def]; split_ifs
  rw [h0, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]

lemma norm_lambdaAV_eq {Γ L : ℝ} (hL : 0 < L) :
    ‖lambdaAV Γ L‖ = (3 * rho0 / (4 * L ^ 7)) * Real.sqrt |hatMcal (Γ / L) (delta L)| := by
  rw [lambdaAV_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity [rho0_pos, hL])]
  congr 1; rw [hatLambdaAV_def]; split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h]
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (lt_of_not_ge h)]

private noncomputable def hatMcalPoly (σ d : ℝ) : ℝ :=
  -(1 / 16 : ℝ) * ((1 + (U2_00 / 2) * d) ^ 2 * (aCirc σ) ^ 2 -
    ((5 * U2_10 / 3) * d) ^ 2 * (27 - 72 * σ ^ 2 - 64 * σ ^ 3 - 16 * σ ^ 4))

private lemma hatMcal_eq_hatMcalPoly {σ d : ℝ} (hs0 : -(3 / 2 : ℝ) ≤ σ) (hs1 : σ ≤ 1 / 2) :
    hatMcal σ d = hatMcalPoly σ d := by
  rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def, hatMcalPoly]
  linear_combination ((5 * U2_10 / 3) * d) ^ 2 * (1 / 16 : ℝ) * bCirc_sq_eq σ hs0 hs1

private lemma hatMcalPoly_hasDerivAt (σ d : ℝ) :
    HasDerivAt (fun t ↦ hatMcalPoly t d) (-(1 / 16 : ℝ) * Qstar σ d) σ := by
  simp_rw [hatMcalPoly, aCirc_def]
  have ha : HasDerivAt (fun t : ℝ ↦ 1 - 16 * t - 20 * t ^ 2) (-16 - 40 * σ) σ :=
    (((hasDerivAt_const σ (1 : ℝ)).sub ((hasDerivAt_id' σ).const_mul 16)).sub
      ((hasDerivAt_pow 2 σ).const_mul 20)).congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ 27 - 72 * t ^ 2 - 64 * t ^ 3 - 16 * t ^ 4)
      (-144 * σ - 192 * σ ^ 2 - 64 * σ ^ 3) σ :=
    ((((hasDerivAt_const σ (27 : ℝ)).sub ((hasDerivAt_pow 2 σ).const_mul 72)).sub
      ((hasDerivAt_pow 3 σ).const_mul 64)).sub ((hasDerivAt_pow 4 σ).const_mul 16)).congr_deriv
      (by norm_num; ring)
  exact (((ha.pow 2).const_mul _).sub (h2.const_mul _)).const_mul (-(1 / 16 : ℝ))
    |>.congr_deriv (by rw [Qstar_def]; norm_num; ring)

private lemma Qstar_strictMonoOn {d : ℝ} (hd : 0 ≤ d) :
    StrictMonoOn (fun σ ↦ Qstar σ d) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hU0 := U2_00_pos; have hb : 0 < (1 + (U2_00 / 2) * d) ^ 2 := by positivity
  have h3 := pow_lt_pow_left₀ hxy hx (by norm_num : 3 ≠ 0)
  have h2 := pow_lt_pow_left₀ hxy hx (by norm_num : 2 ≠ 0)
  have h1 : 1600 * x ^ 3 + 1920 * x ^ 2 + 432 * x - 32 <
      1600 * y ^ 3 + 1920 * y ^ 2 + 432 * y - 32 := by linarith
  have hq2 : 16 * x * (2 * x + 3) ^ 2 ≤ 16 * y * (2 * y + 3) ^ 2 := by
    have : 0 ≤ x := hx; nlinarith [sq_nonneg x, sq_nonneg y]
  dsimp only; rw [Qstar_def, Qstar_def]; nlinarith [sq_nonneg ((5 * U2_10 / 3) * d)]

private lemma Qstar_zero_neg {d : ℝ} (hd : 0 ≤ d) : Qstar 0 d < 0 := by
  have hU0 := U2_00_pos; rw [Qstar_def]; have : 0 < (1 + (U2_00 / 2) * d) ^ 2 := by positivity
  nlinarith

private lemma Qstar_mResonance_half_pos {d : ℝ} (hd : 0 < d) : 0 < Qstar (mResonance / 2) d := by
  have hpoly : 1600 * (mResonance / 2) ^ 3 + 1920 * (mResonance / 2) ^ 2 +
      432 * (mResonance / 2) - 32 = 0 := by
    linear_combination (40 * mResonance + 32) * mResonance_sq_eq
  have hU1 := U2_10_pos; have hm := mResonance_pos
  rw [Qstar_def, hpoly, mul_zero, zero_add]; positivity

/-- Existence and uniqueness of the root of `Qstar · d` on `[0, m / 2]` for `d > 0`. -/
lemma exists_unique_Qstar_root {d : ℝ} (hd : 0 < d) :
    ∃! s, s ∈ Set.Icc 0 (mResonance / 2) ∧ Qstar s d = 0 := by
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by linarith [mResonance_pos])
    (by simp_rw [Qstar_def]; fun_prop : ContinuousOn (fun s ↦ Qstar s d) _)
    ⟨(Qstar_zero_neg hd.le).le, (Qstar_mResonance_half_pos hd).le⟩
  exact ⟨s, ⟨hs, hfs⟩, fun t ⟨ht, hft⟩ ↦ (Qstar_strictMonoOn hd.le).injOn ht.1 hs.1
    (hft.trans hfs.symm)⟩

/-- Dimensionless saddle maximizer `\tilde{\sigma}_*(\delta)` for `\delta > 0`. -/
noncomputable def tildeSigmaStar (d : ℝ) : ℝ :=
  @dite ℝ (0 < d) (Classical.propDecidable _)
    (fun hd ↦ Classical.choose (exists_unique_Qstar_root hd).exists) (fun _ ↦ mResonance / 2)

/-- Unique saddle maximizer `\Gamma_*(L) = L \tilde{\sigma}_*(\delta(L))` of
`\lambda_{\AV}(\cdot; L)`. -/
noncomputable def GammaStar (L : ℝ) : ℝ := L * tildeSigmaStar (delta L)

lemma tildeSigmaStar_def (d : ℝ) :
    tildeSigmaStar d = @dite ℝ (0 < d) (Classical.propDecidable _)
      (fun hd ↦ Classical.choose (exists_unique_Qstar_root hd).exists)
      (fun _ ↦ mResonance / 2) := rfl
lemma GammaStar_def (L : ℝ) : GammaStar L = L * tildeSigmaStar (delta L) := rfl

private lemma tildeSigmaStar_spec {d : ℝ} (hd : 0 < d) :
    tildeSigmaStar d ∈ Set.Ioo 0 (mResonance / 2) ∧ Qstar (tildeSigmaStar d) d = 0 := by
  have hsp : tildeSigmaStar d ∈ Set.Icc 0 (mResonance / 2) ∧ Qstar (tildeSigmaStar d) d = 0 := by
    rw [tildeSigmaStar_def]; split_ifs
    exact Classical.choose_spec (exists_unique_Qstar_root hd).exists
  refine ⟨⟨lt_of_le_of_ne hsp.1.1 ?_, lt_of_le_of_ne hsp.1.2 ?_⟩, hsp.2⟩
  · intro heq; linarith [Qstar_zero_neg hd.le, heq.symm ▸ hsp.2]
  · intro heq; linarith [Qstar_mResonance_half_pos hd, heq.symm ▸ hsp.2]

private lemma hatMcalPoly_strictMonoOn_left {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (fun σ ↦ hatMcalPoly σ d) (Set.Icc 0 (tildeSigmaStar d)) := by
  have hsp := tildeSigmaStar_spec hd
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (by simp_rw [hatMcalPoly, aCirc_def]; fun_prop)
    (fun σ _ ↦ (hatMcalPoly_hasDerivAt σ d).hasDerivWithinAt) (fun σ hσ ↦ ?_)
  rw [interior_Icc] at hσ; have hq := Qstar_strictMonoOn hd.le hσ.1.le hsp.1.1.le hσ.2
  dsimp only at hq; rw [hsp.2] at hq; linarith

private lemma hatMcalPoly_strictAntiOn_right {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (fun σ ↦ hatMcalPoly σ d) (Set.Ici (tildeSigmaStar d)) := by
  have hsp := tildeSigmaStar_spec hd
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (by simp_rw [hatMcalPoly, aCirc_def]; fun_prop)
    (fun σ _ ↦ (hatMcalPoly_hasDerivAt σ d).hasDerivWithinAt) (fun σ hσ ↦ ?_)
  rw [interior_Ici] at hσ
  have hq := Qstar_strictMonoOn hd.le hsp.1.1.le (hsp.1.1.le.trans hσ.le) hσ
  dsimp only at hq; rw [hsp.2] at hq; linarith

private lemma hatMcal_lt_tildeSigmaStar_of_ne {s d : ℝ} (hd : 0 < d)
    (hs : s ∈ Set.Icc 0 (1 / 2)) (hne : s ≠ tildeSigmaStar d) :
    hatMcal s d < hatMcal (tildeSigmaStar d) d := by
  have hstar : tildeSigmaStar d ∈ Set.Icc 0 (1 / 2) :=
    ⟨(tildeSigmaStar_spec hd).1.1.le,
      (tildeSigmaStar_spec hd).1.2.le.trans (by linarith [mResonance_bounds.2])⟩
  rw [hatMcal_eq_hatMcalPoly (by linarith [hs.1]) hs.2,
    hatMcal_eq_hatMcalPoly (by linarith [hstar.1]) hstar.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hatMcalPoly_strictMonoOn_left hd ⟨hs.1, hlt.le⟩ ⟨hstar.1, le_rfl⟩ hlt
  · exact hatMcalPoly_strictAntiOn_right hd le_rfl hgt.le hgt

private lemma tildeSigmaMinus_lt_tildeSigmaStar {d : ℝ} (hd : d ∈ Set.Ioc 0 deltaMax) :
    tildeSigmaMinus d < tildeSigmaStar d := by
  by_contra hle; push Not at hle; have hm := tildeSigmaMinus_mem_Ioo hd
  have h0 : hatMcalPoly (tildeSigmaMinus d) d = 0 := by
    rw [← hatMcal_eq_hatMcalPoly (by linarith [hm.1]) (by linarith [hm.2, mResonance_bounds.2]),
      hatMcal_def, (tildeSigmaMinus_spec ⟨hd.1.le, hd.2⟩).2, mul_zero]
  have hm_pos : 0 < hatMcalPoly (mResonance / 2) d := by
    rw [← hatMcal_eq_hatMcalPoly (by linarith [mResonance_pos]) (by linarith [mResonance_bounds.2]),
      hatMcal_def, aDeltaPlus_def, aDeltaMinus_def, aCirc_mResonance_half]
    have hb := bCirc_pos (mResonance / 2) (by linarith [mResonance_pos])
      (by linarith [mResonance_bounds.2])
    have hU1 := U2_10_pos; have hd1 := hd.1; rw [zero_mul, zero_add, zero_sub]
    nlinarith [sq_pos_of_pos (by positivity : 0 < (5 * U2_10 / 3) * d * bCirc (mResonance / 2))]
  linarith [hatMcalPoly_strictAntiOn_right hd.1 hle (hle.trans hm.2.le) hm.2]

/-- Enclosure `\Gamma_*(L) \in (\Gamma_-(L), \Gamma_+(L))` for `L \in (0, L_{\max}]`. -/
theorem GammaStar_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    GammaStar L ∈ Set.Ioo (GammaMinus L) (GammaPlus L) := by
  have hd := delta_pos_and_le_deltaMax hL
  rw [GammaStar_def, GammaMinus_def, GammaPlus_def, sigmaMinus_def, sigmaPlus_def]
  exact ⟨mul_lt_mul_of_pos_left (tildeSigmaMinus_lt_tildeSigmaStar hd) hL.1,
    mul_lt_mul_of_pos_left
      ((tildeSigmaStar_spec hd.1).1.2.trans (tildeSigmaPlus_mem_Ioo hd).1) hL.1⟩

/-- Global maximization of `(\lambda_{\AV}(\Gamma; L)).\mathrm{re}` at `\Gamma_*(L)` on
`[\Gamma_-(L), \Gamma_+(L)]`. -/
theorem lambdaAV_le_GammaStar {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Icc (GammaMinus L) (GammaPlus L)) :
    (lambdaAV Γ L).re ≤ (lambdaAV (GammaStar L) L).re := by
  have hd := delta_pos_and_le_deltaMax hL; let d := delta L; let s := Γ / L
  have hs_mem : s ∈ Set.Icc 0 (1 / 2) :=
    ⟨div_nonneg ((GammaMinus_mem_Ioo hL).1.le.trans hΓ.1) hL.1.le,
      (div_le_iff₀ hL.1).mpr (by linarith [hΓ.2, (GammaPlus_mem_Ioo hL).2])⟩
  have hM_le : hatMcal s d ≤ hatMcal (tildeSigmaStar d) d := by
    rcases eq_or_ne s (tildeSigmaStar d) with heq | hne
    · rw [heq]
    · exact (hatMcal_lt_tildeSigmaStar_of_ne hd.1 hs_mem hne).le
  have hms := hatMcal_pos_of_saddle hL (GammaStar_mem_Ioo hL)
  rw [GammaStar_def, mul_div_cancel_left₀ _ hL.1.ne'] at hms
  have hs_nonneg : 0 ≤ hatMcal s d := by
    rcases eq_or_lt_of_le hΓ.1 with hgm | hgt
    · rw [show s = tildeSigmaMinus d by dsimp [s]; rw [← hgm, GammaMinus_def,
        mul_div_cancel_left₀ _ hL.1.ne', sigmaMinus_def], hatMcal_def,
        (tildeSigmaMinus_spec ⟨hd.1.le, hd.2⟩).2, mul_zero]
    · rcases eq_or_lt_of_le hΓ.2 with hgp | hlt
      · rw [show s = tildeSigmaPlus d by dsimp [s]; rw [hgp, GammaPlus_def,
          mul_div_cancel_left₀ _ hL.1.ne', sigmaPlus_def], hatMcal_def,
          (tildeSigmaPlus_spec ⟨hd.1.le, hd.2⟩).2, mul_zero, zero_mul]
      · exact (hatMcal_pos_of_saddle hL ⟨hgt, hlt⟩).le
  rw [show Γ = L * s by dsimp [s]; field_simp [hL.1.ne'], re_lambdaAV_eq_of_nonneg hL.1 hs_nonneg,
    GammaStar_def, re_lambdaAV_eq_of_nonneg hL.1 hms.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM_le) (by positivity [rho0_pos, hL.1])

/-- Uniqueness of the saddle maximizer `\Gamma_*(L)` on `(\Gamma_-(L), \Gamma_+(L))`. -/
theorem lambdaAV_GammaStar_unique {L Γ₁ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ₁ : Γ₁ ∈ Set.Ioo (GammaMinus L) (GammaPlus L))
    (hmax : ∀ Γ ∈ Set.Ioo (GammaMinus L) (GammaPlus L), (lambdaAV Γ L).re ≤ (lambdaAV Γ₁ L).re) :
    Γ₁ = GammaStar L := by
  by_contra hne
  have hd := delta_pos_and_le_deltaMax hL; let d := delta L; let s₁ := Γ₁ / L
  have hne_s : s₁ ≠ tildeSigmaStar d := fun h ↦ hne (by
    rw [GammaStar_def]; change Γ₁ = L * tildeSigmaStar d; rw [← h]; dsimp [s₁]
    field_simp [hL.1.ne'])
  have hs₁_mem : s₁ ∈ Set.Icc 0 (1 / 2) :=
    ⟨div_nonneg ((GammaMinus_mem_Ioo hL).1.trans hΓ₁.1).le hL.1.le,
      (div_le_iff₀ hL.1).mpr (by linarith [hΓ₁.2, (GammaPlus_mem_Ioo hL).2])⟩
  have hM_lt := hatMcal_lt_tildeSigmaStar_of_ne hd.1 hs₁_mem hne_s
  have hM1_pos := hatMcal_pos_of_saddle hL hΓ₁
  have hms := hatMcal_pos_of_saddle hL (GammaStar_mem_Ioo hL)
  rw [GammaStar_def, mul_div_cancel_left₀ _ hL.1.ne'] at hms
  have hlt_re : (lambdaAV Γ₁ L).re < (lambdaAV (GammaStar L) L).re := by
    rw [show Γ₁ = L * s₁ by dsimp [s₁]; field_simp [hL.1.ne'],
      re_lambdaAV_eq_of_nonneg hL.1 hM1_pos.le, GammaStar_def,
      re_lambdaAV_eq_of_nonneg hL.1 hms.le]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hM1_pos.le hM_lt)
      (by positivity [rho0_pos, hL.1])
  linarith [hmax (GammaStar L) (GammaStar_mem_Ioo hL)]

/-- Lower and upper bounds on `\lambda_{\AV}(\Gamma_*(L); L)` for `L \in (0, L_{\max}]`. -/
theorem lambdaAV_GammaStar_bounds {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    (5 * rho0 / (16 * L ^ 7)) * U2_10 * delta L * (mResonance + 3) *
        Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) ≤ (lambdaAV (GammaStar L) L).re ∧
      (lambdaAV (GammaStar L) L).re ≤
        (15 * Real.sqrt 3 * rho0 / (16 * L ^ 7)) * U2_10 * delta L := by
  have hd := delta_pos_and_le_deltaMax hL
  have hm_mem : L * (mResonance / 2) ∈ Set.Icc (GammaMinus L) (GammaPlus L) := by
    rw [GammaMinus_def, GammaPlus_def]
    exact ⟨mul_le_mul_of_nonneg_left (sigmaMinus_mem_Ioo hL).2.le hL.1.le,
      mul_le_mul_of_nonneg_left (sigmaPlus_mem_Ioo hL).1.le hL.1.le⟩
  have hlow_le := lambdaAV_le_GammaStar hL hm_mem
  have hm_hat : hatMcal (mResonance / 2) (delta L) =
      ((5 * U2_10 / 12) * delta L * (mResonance + 3) *
        Real.sqrt (3 - 2 * mResonance - mResonance ^ 2)) ^ 2 := by
    rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def, aCirc_mResonance_half, bCirc_def,
      show 2 * (mResonance / 2) + 3 = mResonance + 3 by ring,
      show 3 - 4 * (mResonance / 2) - 4 * (mResonance / 2) ^ 2 =
        3 - 2 * mResonance - mResonance ^ 2 by ring]
    set r := Real.sqrt (3 - 2 * mResonance - mResonance ^ 2); ring
  have hU := U2_10_pos; have hd0 := hd.1; have hm0 := mResonance_pos
  have hm_re : (lambdaAV (L * (mResonance / 2)) L).re =
      (5 * rho0 / (16 * L ^ 7)) * U2_10 * delta L * (mResonance + 3) *
        Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) := by
    rw [re_lambdaAV_eq_of_nonneg hL.1 (by rw [hm_hat]; positivity), hm_hat,
      Real.sqrt_sq (by positivity)]; ring
  have hstar_m := hatMcal_pos_of_saddle hL (GammaStar_mem_Ioo hL)
  rw [GammaStar_def, mul_div_cancel_left₀ _ hL.1.ne'] at hstar_m
  have hstar_s := tildeSigmaStar_spec hd.1
  have hb_le : bCirc (tildeSigmaStar (delta L)) ≤ 3 * Real.sqrt 3 := by
    simpa [bCirc_def] using bCirc_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨hstar_s.1.1.le, by linarith [hstar_s.1.2, mResonance_bounds.2]⟩ hstar_s.1.1.le
  have hhat_up : hatMcal (tildeSigmaStar (delta L)) (delta L) ≤
      ((5 * Real.sqrt 3 / 4) * U2_10 * delta L) ^ 2 := by
    rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]
    have h1 : -(1 / 16 : ℝ) * (aCirc (tildeSigmaStar (delta L)) * (1 + U2_00 / 2 * delta L) +
          5 * U2_10 / 3 * delta L * bCirc (tildeSigmaStar (delta L))) *
        (aCirc (tildeSigmaStar (delta L)) * (1 + U2_00 / 2 * delta L) -
          5 * U2_10 / 3 * delta L * bCirc (tildeSigmaStar (delta L))) ≤
        ((5 * U2_10 / 12) * delta L * bCirc (tildeSigmaStar (delta L))) ^ 2 := by
      nlinarith [sq_nonneg (aCirc (tildeSigmaStar (delta L)) * (1 + U2_00 / 2 * delta L))]
    have h2 : (5 * U2_10 / 12) * delta L * bCirc (tildeSigmaStar (delta L)) ≤
        (5 * Real.sqrt 3 / 4) * U2_10 * delta L :=
      (mul_le_mul_of_nonneg_left hb_le (by positivity)).trans_eq (by ring)
    have hb0 := bCirc_nonneg (tildeSigmaStar (delta L)) (by linarith [hstar_s.1.1])
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
  refine ⟨hm_re ▸ hlow_le, ?_⟩
  rw [GammaStar_def, re_lambdaAV_eq_of_nonneg hL.1 hstar_m.le]
  have hrhs_nn : 0 ≤ (5 * Real.sqrt 3 / 4) * U2_10 * delta L := by positivity
  exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hhat_up).trans_eq (Real.sqrt_sq hrhs_nn))
    (by positivity [rho0_pos, hL.1])).trans_eq (by ring)

private lemma div_mem_Icc_of_center {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo 0 (GammaMinus L) ∪ Set.Ioo (GammaPlus L) (L / 2)) :
    Γ / L ∈ Set.Icc (-(3 / 2 : ℝ)) (1 / 2) := by
  have hΓ_ge : 0 ≤ Γ := by rcases hΓ with h | h <;> linarith [h.1, (GammaPlus_mem_Ioo hL).1]
  have hΓ_le : Γ ≤ L / 2 := by rcases hΓ with h | h <;> linarith [h.2, (GammaMinus_mem_Ioo hL).2]
  exact ⟨by linarith [div_nonneg hΓ_ge hL.1.le], (div_le_iff₀ hL.1).mpr (by linarith)⟩

private lemma contDiffOn_norm_lambdaAV_center {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    {a b : ℝ} (hsub : Set.Ioo a b ⊆ Set.Ioo 0 (GammaMinus L) ∪ Set.Ioo (GammaPlus L) (L / 2)) :
    ContDiffOn ℝ ω (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo a b) := by
  have hcd : ContDiffOn ℝ ω
      (fun Γ ↦ (3 * rho0 / (4 * L ^ 7)) * Real.sqrt (-hatMcalPoly (Γ / L) (delta L)))
      (Set.Ioo a b) := fun Γ hΓ ↦ by
    have hmem := div_mem_Icc_of_center hL (hsub hΓ); have hneg := hatMcal_neg_of_center hL (hsub hΓ)
    rw [hatMcal_eq_hatMcalPoly hmem.1 hmem.2] at hneg
    exact (contDiffAt_const.mul ((by simp_rw [hatMcalPoly, aCirc_def]; fun_prop :
      ContDiffAt ℝ ω (fun t ↦ -hatMcalPoly (t / L) (delta L)) Γ).sqrt
      (by linarith))).contDiffWithinAt
  exact hcd.congr fun Γ hΓ ↦ by
    have hmem := div_mem_Icc_of_center hL (hsub hΓ)
    rw [norm_lambdaAV_eq hL.1, abs_of_neg (hatMcal_neg_of_center hL (hsub hΓ)),
      hatMcal_eq_hatMcalPoly hmem.1 hmem.2]

/-- Smoothness and strict monotonicity (decreasing) of `‖\lambda_{\AV}(\cdot; L)‖` on
`(0, \Gamma_-(L))`. -/
theorem norm_lambdaAV_left_smooth_and_strictAnti {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    ContDiffOn ℝ ω (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo 0 (GammaMinus L)) ∧
      StrictAntiOn (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo 0 (GammaMinus L)) := by
  have hd := delta_pos_and_le_deltaMax hL
  refine ⟨contDiffOn_norm_lambdaAV_center hL (fun _ hx ↦ Or.inl hx), fun x hx y hy hxy ↦ ?_⟩
  dsimp only; rw [norm_lambdaAV_eq hL.1, norm_lambdaAV_eq hL.1,
    abs_of_neg (hatMcal_neg_of_center hL (Or.inl hx)),
    abs_of_neg (hatMcal_neg_of_center hL (Or.inl hy))]
  have hmx := div_mem_Icc_of_center hL (Or.inl hx); have hmy := div_mem_Icc_of_center hL (Or.inl hy)
  have hlt : hatMcal (x / L) (delta L) < hatMcal (y / L) (delta L) := by
    rw [hatMcal_eq_hatMcalPoly hmx.1 hmx.2, hatMcal_eq_hatMcalPoly hmy.1 hmy.2]
    exact hatMcalPoly_strictMonoOn_left hd.1
      ⟨(div_pos hx.1 hL.1).le, ((div_lt_iff₀ hL.1).mpr (by
        simpa [GammaMinus_def, sigmaMinus_def, mul_comm] using hx.2)).le.trans
        (tildeSigmaMinus_lt_tildeSigmaStar hd).le⟩
      ⟨(div_pos hy.1 hL.1).le, ((div_lt_iff₀ hL.1).mpr (by
        simpa [GammaMinus_def, sigmaMinus_def, mul_comm] using hy.2)).le.trans
        (tildeSigmaMinus_lt_tildeSigmaStar hd).le⟩ (div_lt_div_of_pos_right hxy hL.1)
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by linarith [hatMcal_neg_of_center hL (Or.inl hy)]) (by linarith))
    (by positivity [rho0_pos, hL.1])

/-- Smoothness and strict monotonicity (increasing) of `‖\lambda_{\AV}(\cdot; L)‖` on
`(\Gamma_+(L), L/2)`. -/
theorem norm_lambdaAV_right_smooth_and_strictMono {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    ContDiffOn ℝ ω (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo (GammaPlus L) (L / 2)) ∧
      StrictMonoOn (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo (GammaPlus L) (L / 2)) := by
  have hd := delta_pos_and_le_deltaMax hL
  refine ⟨contDiffOn_norm_lambdaAV_center hL (fun _ hx ↦ Or.inr hx), fun x hx y hy hxy ↦ ?_⟩
  dsimp only; rw [norm_lambdaAV_eq hL.1, norm_lambdaAV_eq hL.1,
    abs_of_neg (hatMcal_neg_of_center hL (Or.inr hx)),
    abs_of_neg (hatMcal_neg_of_center hL (Or.inr hy))]
  have hstar_lt := (tildeSigmaStar_spec hd.1).1.2.trans (tildeSigmaPlus_mem_Ioo hd).1
  have hmx := div_mem_Icc_of_center hL (Or.inr hx); have hmy := div_mem_Icc_of_center hL (Or.inr hy)
  have hgt : hatMcal (y / L) (delta L) < hatMcal (x / L) (delta L) := by
    rw [hatMcal_eq_hatMcalPoly hmx.1 hmx.2, hatMcal_eq_hatMcalPoly hmy.1 hmy.2]
    exact hatMcalPoly_strictAntiOn_right hd.1
      (hstar_lt.le.trans ((lt_div_iff₀ hL.1).mpr
        (by simpa [GammaPlus_def, sigmaPlus_def, mul_comm] using hx.1)).le)
      (hstar_lt.le.trans ((lt_div_iff₀ hL.1).mpr
        (by simpa [GammaPlus_def, sigmaPlus_def, mul_comm] using hy.1)).le)
      (div_lt_div_of_pos_right hxy hL.1)
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (by linarith [hatMcal_neg_of_center hL (Or.inr hx)]) (by linarith))
    (by positivity [rho0_pos, hL.1])

/-- Uniqueness, quantitative bounds, eigenvalue sign conventions, scaling identity, and center
monotonicity of `\lambda_{\AV}(\cdot; L)` for `L \in [L_{\min}, L_{\max}]`
(Proposition `\ref{prop:origin_modulus_eigenvalue}`). -/
theorem prop_origin_modulus_eigenvalue {L : ℝ} (hL : L ∈ Set.Icc LMin LMax) :
    (GammaStar L ∈ Set.Ioo (GammaMinus L) (GammaPlus L) ∧
      (lambdaAV (GammaStar L) L).im = 0 ∧ 0 < (lambdaAV (GammaStar L) L).re ∧
      (∀ Γ ∈ Set.Ioo (GammaMinus L) (GammaPlus L),
        (lambdaAV Γ L).im = 0 ∧ 0 < (lambdaAV Γ L).re ∧
        (lambdaAV Γ L).re ≤ (lambdaAV (GammaStar L) L).re) ∧
      (∀ Γ₁ ∈ Set.Ioo (GammaMinus L) (GammaPlus L),
        (∀ Γ ∈ Set.Ioo (GammaMinus L) (GammaPlus L), (lambdaAV Γ L).re ≤ (lambdaAV Γ₁ L).re) →
        Γ₁ = GammaStar L) ∧
      (5 * rho0 / (16 * L ^ 7)) * U2_10 * delta L * (mResonance + 3) *
        Real.sqrt (3 - 2 * mResonance - mResonance ^ 2) ≤ (lambdaAV (GammaStar L) L).re ∧
      (lambdaAV (GammaStar L) L).re ≤ (15 * Real.sqrt 3 * rho0 / (16 * L ^ 7)) * U2_10 * delta L) ∧
    (ContDiffOn ℝ ω (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo 0 (GammaMinus L)) ∧
      StrictAntiOn (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo 0 (GammaMinus L))) ∧
    (ContDiffOn ℝ ω (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo (GammaPlus L) (L / 2)) ∧
      StrictMonoOn (fun Γ ↦ ‖lambdaAV Γ L‖) (Set.Ioo (GammaPlus L) (L / 2))) ∧
    (∀ Γ ∈ Set.Ioo 0 (GammaMinus L) ∪ Set.Ioo (GammaPlus L) (L / 2),
      (lambdaAV Γ L).re = 0 ∧ (-Complex.I * lambdaAV Γ L).im = 0 ∧
      0 < (-Complex.I * lambdaAV Γ L).re) ∧
    (lambdaAV (GammaMinus L) L = 0 ∧ lambdaAV (GammaPlus L) L = 0) ∧
    (∀ Γ : ℝ, ∀ μ : ℂ, ((originJac L Γ).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = lambdaAV Γ L ∨ μ = -lambdaAV Γ L) ∧
    (∀ Γ : ℝ,
      lambdaAV Γ L = ((3 * rho0 / (4 * L ^ 7) : ℝ) : ℂ) * hatLambdaAV (Γ / L) (delta L)) := by
  have hL' := Icc_LMin_LMax_subset_Ioc_zero_LMax hL
  have hbounds := lambdaAV_GammaStar_bounds hL'
  have hstar_pos := lambdaAV_saddle_pos hL' (GammaStar_mem_Ioo hL')
  exact ⟨⟨GammaStar_mem_Ioo hL', hstar_pos.1, hstar_pos.2,
      fun Γ hΓ ↦ let hs := lambdaAV_saddle_pos hL' hΓ
        ⟨hs.1, hs.2, lambdaAV_le_GammaStar hL' ⟨hΓ.1.le, hΓ.2.le⟩⟩,
      fun Γ₁ hΓ₁ hmax ↦ lambdaAV_GammaStar_unique hL' hΓ₁ hmax, hbounds.1, hbounds.2⟩,
    norm_lambdaAV_left_smooth_and_strictAnti hL',
    norm_lambdaAV_right_smooth_and_strictMono hL',
    fun Γ hΓ ↦ let hc := lambdaAV_center_pos hL' hΓ; ⟨hc.1, hc.2.2.1, hc.2.2.2⟩,
    ⟨lambdaAV_parabolic_zero hL' (Or.inl rfl), lambdaAV_parabolic_zero hL' (Or.inr rfl)⟩,
    fun Γ μ ↦ charpoly_originJac_eval_eq_zero_iff hL'.1 μ,
    fun Γ ↦ lambdaAV_def Γ L⟩

end Papers.arxiv_2405_14593

end
