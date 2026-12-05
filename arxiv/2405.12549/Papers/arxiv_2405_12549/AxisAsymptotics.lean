module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nektarios Vlahakis, "The Schwarzian
   Approach in Sturm-Liouville Problems", arXiv:2405.12549 (v1),
   https://arxiv.org/abs/2405.12549v1, DOI: https://doi.org/10.3390/sym16060648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12549.StabilitySystems

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Near-Axis Stability Asymptotics (Appendix C)

Formalizes **Appendix C** (`\label{appendixasymptaxis}`, lines 1061–1111) of Nektarios Vlahakis,
*"The Schwarzian Approach in Sturm-Liouville Problems"* (`arXiv:2405.12549v1`):
1. **$m \ne 0$ (lines 1064–1079)**: `axisLeadingCoeffsNonzeroM`, invariants ($\varpi \gamma_{1,2} =
   1/2$, $\varpi^2 b_{1,2} = -m^2$, $\varpi^2 \kappa_{1,2}^2 = 1/4 - m^2$), $g_{\mathrm{axis}} =
   \varpi^{2|m|}$ ($g' \to 0$), $(\mathcal{Y}_4, \mathcal{Y}_3, \Phi_1)$ ODE residuals,
   `stabilityPhiSplit`, branch limits, and line 1071 factor-$2$ counterexample.
2. **$m = 0$ (lines 1080–1106)**: `axisLeadingCoeffsZeroM`, $y_1$ ($\varpi \gamma_1 \to -1/2$,
   $b_1 \to -b_{12} b_{21}$, $\varpi^2 \kappa_1^2 \to -3/4$, `tendsto_deriv_axisPower_zeroM_y1`),
   quantized/non-quantized $\varpi^2 / Y$ limits, line 1097 counterexample, and $y_2$ ($\log'$).
-/

public section
noncomputable section
namespace Papers.arxiv_2405_12549
open Filter Topology Set

/-! ### 1. Shared Analytic Helpers -/

private lemma natAbs_sq_complex (m : ℤ) : (m.natAbs : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
  have h : ((m.natAbs : ℤ) : ℂ) ^ 2 = (m : ℂ) ^ 2 := by exact_mod_cast Int.natAbs_sq m
  simpa using h
private lemma hasDerivAt_ofReal_complex (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp
private lemma hasDerivAt_ofReal_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
  simpa [mul_one] using (hasDerivAt_ofReal_complex x).fun_pow n
private lemma deriv_ofReal_mul_pow (a : ℂ) (n : ℕ) :
    deriv (fun z : ℝ ↦ a * (z : ℂ) ^ n) = fun z : ℝ ↦ a * (n : ℂ) * (z : ℂ) ^ (n - 1) := by
  ext z; rw [((hasDerivAt_ofReal_pow n z).const_mul a).deriv]; ring
private lemma tendsto_ofReal_nhdsGT_zero : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
private lemma tendsto_const_mul_ofReal_pow (a : ℂ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ a * (ϖ : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
  simpa [zero_pow hk] using (tendsto_ofReal_nhdsGT_zero.pow k).const_mul a
private lemma tendsto_ofReal_pow_add_const (A c : ℂ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ A * (ϖ : ℂ) ^ k + c) (𝓝[>] 0) (𝓝 c) := by
  simpa using (tendsto_const_mul_ofReal_pow A hk).add_const c
private lemma tendsto_half_mul_cot_pow {C₀ : ℂ} (hC₀ : C₀ ≠ 0) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ (C₀ * (t : ℂ) ^ k / 2) * Complex.cot (C₀ * (t : ℂ) ^ k / 2))
      (𝓝[>] 0) (𝓝 1) := by
  have hsin : Tendsto (fun z : ℂ ↦ Complex.sin z / z) (𝓝[≠] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_sin 0)).congr fun z ↦ by
      simp [slope_def_field, div_eq_inv_mul]).trans_eq (by rw [Complex.cos_zero])
  have hzcot : Tendsto (fun z : ℂ ↦ z * Complex.cot z) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Complex.cot_eq_cos_div_sin, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hsin.inv₀ one_ne_zero).mul
        (Complex.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact hzcot.comp (tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_const_mul_ofReal_pow (C₀ / 2) hk.ne').congr fun t ↦ by ring,
      eventually_nhdsWithin_of_forall fun t ht ↦ div_ne_zero (mul_ne_zero hC₀
        (pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht.ne'))) two_ne_zero⟩)
private lemma tendsto_cot_add_pow {Φ_axis C C₀ : ℂ} {k : ℕ} (hk : 0 < k)
    (hsin : Complex.sin ((Φ_axis + C) / 2) ≠ 0) :
    Tendsto (fun t : ℝ ↦ Complex.cot ((Φ_axis + C + C₀ * (t : ℂ) ^ k) / 2))
      (𝓝[>] 0) (𝓝 (Complex.cot ((Φ_axis + C) / 2))) := by
  have harg : Tendsto (fun t : ℝ ↦ (Φ_axis + C + C₀ * (t : ℂ) ^ k) / 2) (𝓝[>] 0)
      (𝓝 ((Φ_axis + C) / 2)) :=
    (tendsto_ofReal_pow_add_const (C₀ / 2) ((Φ_axis + C) / 2) hk.ne').congr fun t ↦ by ring
  exact ((Complex.continuous_cos.continuousAt.tendsto.comp harg).div
    (Complex.continuous_sin.continuousAt.tendsto.comp harg) hsin).congr
    fun _ ↦ (Complex.cot_eq_cos_div_sin _).symm
private lemma cot_add_int_mul_pi_complex (z : ℂ) (n : ℤ) :
    Complex.cot (z + n * Real.pi) = Complex.cot z := by
  have hcos : Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_int_mul_pi, Complex.ofReal_zpow]; simp
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_add, Complex.sin_add,
    Complex.sin_int_mul_pi, hcos]; simp only [mul_zero, sub_zero, add_zero,
    mul_comm _ ((-1 : ℂ) ^ n)]; exact mul_div_mul_left _ _ (zpow_ne_zero n (by norm_num))
private lemma tendsto_sq_mul_log_nhdsGT_zero (a : ℂ) :
    Tendsto (fun ϖ : ℝ ↦ a * ((ϖ : ℂ) ^ 2 * (Real.log ϖ : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun ϖ : ℝ ↦ ϖ ^ 2 * Real.log ϖ) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero two_pos).congr'
      (eventually_nhdsWithin_of_forall fun ϖ _ ↦ by rw [Real.rpow_two]; ring)
  simpa using (((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).congr
    fun _ ↦ by simp).const_mul a)

/-! ### 2. Near-Axis Regime $m \ne 0$ (Appendix C, First Bullet) -/

section NonzeroM

/-- Leading near-axis coefficients ($m \ne 0$): $\mathcal{D} = \varpi$, $\mathcal{F}_{ij} =
d_{ij}$. -/
def axisLeadingCoeffsNonzeroM (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) : StabilityCoeffs ℝ ℂ :=
  ⟨fun ϖ ↦ (ϖ : ℂ), fun _ ↦ d₁₁, fun _ ↦ d₁₂, fun _ ↦ d₂₁, fun _ ↦ d₂₂⟩
/-- Definitional unfolding of `axisLeadingCoeffsNonzeroM`. -/
theorem axisLeadingCoeffsNonzeroM_def (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) : axisLeadingCoeffsNonzeroM d₁₁ d₁₂
    d₂₁ d₂₂ = ⟨fun ϖ ↦ (ϖ : ℂ), fun _ ↦ d₁₁, fun _ ↦ d₁₂, fun _ ↦ d₂₁, fun _ ↦ d₂₂⟩ := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsNonzeroM.D`. -/
@[simp] theorem axisLeadingCoeffsNonzeroM_D (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂).D ϖ = (ϖ : ℂ) := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsNonzeroM.F₁₁`. -/
@[simp] theorem axisLeadingCoeffsNonzeroM_F₁₁ (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂).F₁₁ ϖ = d₁₁ := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsNonzeroM.F₁₂`. -/
@[simp] theorem axisLeadingCoeffsNonzeroM_F₁₂ (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂).F₁₂ ϖ = d₁₂ := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsNonzeroM.F₂₁`. -/
@[simp] theorem axisLeadingCoeffsNonzeroM_F₂₁ (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂).F₂₁ ϖ = d₂₁ := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsNonzeroM.F₂₂`. -/
@[simp] theorem axisLeadingCoeffsNonzeroM_F₂₂ (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂).F₂₂ ϖ = d₂₂ := by rfl
private lemma axisLeadingCoeffsNonzeroM_swap (d₁₁ d₁₂ d₂₁ d₂₂ : ℂ) :
    (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂).swap =
      axisLeadingCoeffsNonzeroM d₂₂ d₂₁ d₁₂ d₁₁ := by ext ϖ <;> simp

/-- **Appendix C, line 1067**: $\varpi \gamma_1(\varpi) = 1/2$. -/
theorem stabilityGamma1_axisNonzeroM {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ} (htr : d₂₂ = -d₁₁)
    (hd₁₂ : d₁₂ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    (ϖ : ℂ) * stabilityGamma1 (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) ϖ = 1 / 2 := by
  rw [stabilityGamma1_apply]; simp [((hasDerivAt_ofReal_complex ϖ).div_const d₁₂).deriv, htr]
  field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']
/-- **Appendix C, line 1067**: $\varpi^2 b_1(\varpi) = -m^2$. -/
theorem stabilityB1_axisNonzeroM {m : ℤ} {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ} (htr : d₂₂ = -d₁₁)
    (hdet : d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    (ϖ : ℂ) ^ 2 * stabilityB1 (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) ϖ = -(m : ℂ) ^ 2 := by
  rw [stabilityB1_apply]; simp [deriv_const', htr]
  field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']; linear_combination -hdet
/-- **Appendix C, line 1067**: $\varpi^2 \kappa_1^2(\varpi) = 1/4 - m^2$. -/
theorem stabilityKappa1Sq_axisNonzeroM {m : ℤ} {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ} (htr : d₂₂ = -d₁₁)
    (hdet : d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2) (hd₁₂ : d₁₂ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    (ϖ : ℂ) ^ 2 * stabilityKappa1Sq (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) ϖ =
      1 / 4 - (m : ℂ) ^ 2 := by
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hγ_ev : stabilityGamma1 (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) =ᶠ[𝓝 ϖ]
      fun z : ℝ ↦ (1 / 2 : ℂ) * (z : ℂ)⁻¹ := (eventually_gt_nhds hϖ).mono fun z hz ↦ by
    dsimp only; rw [← div_eq_mul_inv, eq_div_iff (Complex.ofReal_ne_zero.mpr hz.ne')]
    linear_combination stabilityGamma1_axisNonzeroM (d₂₁ := d₂₁) htr hd₁₂ hz
  have hb : stabilityB1 (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) ϖ =
      -(m : ℂ) ^ 2 / (ϖ : ℂ) ^ 2 := (eq_div_iff_mul_eq (pow_ne_zero 2 hϖc)).mpr
    (by rw [mul_comm, stabilityB1_axisNonzeroM htr hdet hϖ])
  rw [stabilityKappa1Sq_apply, hγ_ev.deriv_eq, hγ_ev.eq_of_nhds,
    (((hasDerivAt_ofReal_complex ϖ).fun_inv hϖc).const_mul (1 / 2)).deriv, hb]; field_simp; ring
/-- **Appendix C, line 1077**: $\varpi \gamma_2(\varpi) = 1/2$. -/
theorem stabilityGamma2_axisNonzeroM {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ} (htr : d₂₂ = -d₁₁)
    (hd₂₁ : d₂₁ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    (ϖ : ℂ) * stabilityGamma2 (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) ϖ = 1 / 2 := by
  rw [← stabilityGamma1_swap, axisLeadingCoeffsNonzeroM_swap]
  exact stabilityGamma1_axisNonzeroM (d₂₁ := d₁₂) (by rw [htr, neg_neg]) hd₂₁ hϖ
/-- **Appendix C, line 1077**: $\varpi^2 b_2(\varpi) = -m^2$. -/
theorem stabilityB2_axisNonzeroM {m : ℤ} {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ} (htr : d₂₂ = -d₁₁)
    (hdet : d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    (ϖ : ℂ) ^ 2 * stabilityB2 (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) ϖ = -(m : ℂ) ^ 2 := by
  rw [← stabilityB1_swap, axisLeadingCoeffsNonzeroM_swap]
  exact stabilityB1_axisNonzeroM (by rw [htr, neg_neg])
    (by rw [htr, neg_sq, mul_comm d₂₁ d₁₂]; exact hdet) hϖ
/-- **Appendix C, line 1077**: $\varpi^2 \kappa_2^2(\varpi) = 1/4 - m^2$. -/
theorem stabilityKappa2Sq_axisNonzeroM {m : ℤ} {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ} (htr : d₂₂ = -d₁₁)
    (hdet : d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2) (hd₂₁ : d₂₁ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    (ϖ : ℂ) ^ 2 * stabilityKappa2Sq (axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂) ϖ =
      1 / 4 - (m : ℂ) ^ 2 := by
  rw [← stabilityKappa1Sq_swap, axisLeadingCoeffsNonzeroM_swap]
  exact stabilityKappa1Sq_axisNonzeroM (by rw [htr, neg_neg])
    (by rw [htr, neg_sq, mul_comm d₂₁ d₁₂]; exact hdet) hd₂₁ hϖ

private lemma tendsto_axis_invariants_aux {γ b : ℝ → ℂ} {c_γ b₀ : ℂ}
    (hγ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * γ ϖ) (𝓝[>] 0) (𝓝 c_γ))
    (hb : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * b ϖ) (𝓝[>] 0) (𝓝 b₀))
    (hd : Tendsto (fun ϖ : ℝ ↦ deriv (fun z : ℝ ↦ (z : ℂ) * γ z) ϖ * (ϖ : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hγ_diff : ∀ᶠ ϖ in 𝓝[>] 0, DifferentiableAt ℝ γ ϖ) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * (b ϖ - γ ϖ ^ 2 - deriv γ ϖ))
      (𝓝[>] 0) (𝓝 (b₀ - c_γ ^ 2 + c_γ)) := by
  have hk := ((hb.sub (hγ.pow 2)).add hγ).sub hd; rw [sub_zero] at hk
  refine hk.congr' ((hγ_diff.and eventually_mem_nhdsWithin).mono fun ϖ ⟨hdγ, _⟩ ↦ ?_)
  have hp := ((hasDerivAt_ofReal_complex ϖ).fun_mul hdγ.hasDerivAt).deriv
  dsimp only at hp ⊢; rw [hp]; ring

/-- Asymptotic transfer ($m \ne 0$) for $(\gamma_1, b_1, \kappa_1^2)$. -/
theorem axisNonzeroM_invariants_tendsto {c : StabilityCoeffs ℝ ℂ} {m : ℤ} {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ}
    (htr : d₂₂ = -d₁₁) (hdet : d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2)
    (hD_ne : ∀ᶠ ϖ in 𝓝[>] 0, c.D ϖ ≠ 0) (hF₁₂_ne : ∀ᶠ ϖ in 𝓝[>] 0, c.F₁₂ ϖ ≠ 0)
    (h₁₁ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₁₁ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₁₁))
    (h₁₂ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₁₂ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₁₂))
    (h₂₁ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₂₁ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₂₁))
    (h₂₂ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₂₂ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₂₂))
    (hlog : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * (c.F₁₂ ϖ / c.D ϖ) * deriv (fun z ↦ c.D z / c.F₁₂ z) ϖ)
      (𝓝[>] 0) (𝓝 (1 : ℂ)))
    (hd_ratio : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * (c.F₁₂ ϖ / c.D ϖ) *
      deriv (fun z ↦ c.F₁₁ z / c.F₁₂ z) ϖ) (𝓝[>] 0) (𝓝 (0 : ℂ)))
    (hd_gamma : Tendsto (fun ϖ : ℝ ↦ deriv (fun z : ℝ ↦ (z : ℂ) * stabilityGamma1 c z) ϖ *
      (ϖ : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)))
    (hγ_diff : ∀ᶠ ϖ in 𝓝[>] 0, DifferentiableAt ℝ (stabilityGamma1 c) ϖ) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * stabilityGamma1 c ϖ) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityB1 c ϖ) (𝓝[>] 0) (𝓝 (-(m : ℂ) ^ 2)) ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityKappa1Sq c ϖ)
        (𝓝[>] 0) (𝓝 (1 / 4 - (m : ℂ) ^ 2)) := by
  have hγ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * stabilityGamma1 c ϖ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h := ((h₁₁.add h₂₂).add hlog).div_const 2; rw [htr, add_neg_cancel, zero_add] at h
    exact h.congr fun ϖ ↦ by rw [stabilityGamma1_apply]; ring
  have hb : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityB1 c ϖ) (𝓝[>] 0) (𝓝 (-(m : ℂ) ^ 2)) := by
    have h := ((h₁₁.mul h₂₂).sub (h₁₂.mul h₂₁)).add hd_ratio
    rw [htr, add_zero, show d₁₁ * -d₁₁ - d₁₂ * d₂₁ = -(m : ℂ) ^ 2 by
      linear_combination -hdet] at h
    refine h.congr' ((hD_ne.and (hF₁₂_ne.and eventually_mem_nhdsWithin)).mono fun ϖ ⟨_, _, hϖ⟩ ↦ ?_)
    dsimp only; rw [stabilityB1_apply]; field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']
  have hk := tendsto_axis_invariants_aux hγ hb hd_gamma hγ_diff
  rw [show -(m : ℂ) ^ 2 - (1 / 2 : ℂ) ^ 2 + (1 / 2 : ℂ) = 1 / 4 - (m : ℂ) ^ 2 by ring] at hk
  exact ⟨hγ, hb, hk.congr fun ϖ ↦ by rw [stabilityKappa1Sq_apply]⟩
/-- Asymptotic transfer ($m \ne 0$) for $(\gamma_2, b_2, \kappa_2^2)$. -/
theorem axisNonzeroM_invariants_y2_tendsto {c : StabilityCoeffs ℝ ℂ} {m : ℤ} {d₁₁ d₁₂ d₂₁ d₂₂ : ℂ}
    (htr : d₂₂ = -d₁₁) (hdet : d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2)
    (hD_ne : ∀ᶠ ϖ in 𝓝[>] 0, c.D ϖ ≠ 0) (hF₂₁_ne : ∀ᶠ ϖ in 𝓝[>] 0, c.F₂₁ ϖ ≠ 0)
    (h₁₁ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₁₁ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₁₁))
    (h₁₂ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₁₂ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₁₂))
    (h₂₁ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₂₁ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₂₁))
    (h₂₂ : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * c.F₂₂ ϖ / c.D ϖ) (𝓝[>] 0) (𝓝 d₂₂))
    (hlog : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * (c.F₂₁ ϖ / c.D ϖ) * deriv (fun z ↦ c.D z / c.F₂₁ z) ϖ)
      (𝓝[>] 0) (𝓝 (1 : ℂ)))
    (hd_ratio : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * (c.F₂₁ ϖ / c.D ϖ) *
      deriv (fun z ↦ c.F₂₂ z / c.F₂₁ z) ϖ) (𝓝[>] 0) (𝓝 (0 : ℂ)))
    (hd_gamma : Tendsto (fun ϖ : ℝ ↦ deriv (fun z : ℝ ↦ (z : ℂ) * stabilityGamma2 c z) ϖ *
      (ϖ : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)))
    (hγ_diff : ∀ᶠ ϖ in 𝓝[>] 0, DifferentiableAt ℝ (stabilityGamma2 c) ϖ) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * stabilityGamma2 c ϖ) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityB2 c ϖ) (𝓝[>] 0) (𝓝 (-(m : ℂ) ^ 2)) ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityKappa2Sq c ϖ)
        (𝓝[>] 0) (𝓝 (1 / 4 - (m : ℂ) ^ 2)) := by
  simpa only [stabilityGamma1_swap, stabilityB1_swap, stabilityKappa1Sq_swap] using
    axisNonzeroM_invariants_tendsto (c := c.swap) (m := m) (d₁₁ := d₂₂) (d₁₂ := d₂₁)
      (d₂₁ := d₁₂) (d₂₂ := d₁₁) (by rw [htr, neg_neg]) (by rw [htr, neg_sq, mul_comm]; exact hdet)
      (by simpa using hD_ne) (by simpa using hF₂₁_ne) (by simpa using h₂₂) (by simpa using h₂₁)
      (by simpa using h₁₂) (by simpa using h₁₁) (by simpa using hlog) (by simpa using hd_ratio)
      (by simpa only [stabilityGamma1_swap] using hd_gamma)
      (by simpa only [stabilityGamma1_swap] using hγ_diff)

/-- **Appendix C, lines 1068 & 1078**: $\{\varpi^{2|m|}, \varpi\} = 2 (1/4 - m^2) / \varpi^2$. -/
theorem curveSchwarzian_axisPower_nonzeroM {m : ℤ} (hm : m ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ODE.curveSchwarzian (fun z : ℝ ↦ (z : ℂ) ^ (2 * m.natAbs)) ϖ =
      2 * (1 / 4 - (m : ℂ) ^ 2) / (ϖ : ℂ) ^ 2 := by
  set k : ℕ := 2 * m.natAbs
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : deriv (fun z : ℝ ↦ (z : ℂ) ^ k) = fun z : ℝ ↦ (k : ℂ) * (z : ℂ) ^ (k - 1) := by
    simpa using deriv_ofReal_mul_pow 1 k
  have hd2 : deriv (deriv (fun z : ℝ ↦ (z : ℂ) ^ k)) =
      fun z : ℝ ↦ (k : ℂ) * ((k - 1 : ℕ) : ℂ) * (z : ℂ) ^ (k - 2) := by
    simpa [hd1, show k - 1 - 1 = k - 2 by omega] using deriv_ofReal_mul_pow (k : ℂ) (k - 1)
  have hk_eq : (k : ℂ) ^ 2 = 4 * (m : ℂ) ^ 2 := by
    dsimp [k]; push_cast; linear_combination 4 * natAbs_sq_complex m
  rw [ODE.curveSchwarzian_eq_deriv, show deriv (deriv (deriv (fun z : ℝ ↦ (z : ℂ) ^ k))) ϖ =
      (k : ℂ) * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * (ϖ : ℂ) ^ (k - 3) by
    simpa [hd2, show k - 2 - 1 = k - 3 by omega, mul_assoc] using
      congrFun (deriv_ofReal_mul_pow ((k : ℂ) * ((k - 1 : ℕ) : ℂ)) (k - 2)) ϖ, hd2, hd1]
  by_cases hkeq2 : k = 2
  · have hm_sq4 : (m : ℂ) ^ 2 = 1 := by rw [hkeq2] at hk_eq; linear_combination hk_eq.symm / 4
    simp [hkeq2, hm_sq4]; field_simp; ring
  · have hne3 : (ϖ : ℂ) ^ (k - 3) ≠ 0 := pow_ne_zero _ hϖc
    dsimp only; rw [show (ϖ : ℂ) ^ (k - 1) = (ϖ : ℂ) ^ (k - 3) * (ϖ : ℂ) ^ 2 by
      rw [← pow_add, show k - 3 + 2 = k - 1 by omega], show (ϖ : ℂ) ^ (k - 2) =
      (ϖ : ℂ) ^ (k - 3) * (ϖ : ℂ) by rw [← pow_succ, show k - 3 + 1 = k - 2 by omega],
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; field_simp; linear_combination -4 * hk_eq
/-- **Appendix C, lines 1068 & 1078**: $(z^{2|m|})' = 2|m|\varpi^{2|m|-1} \to 0$. -/
theorem tendsto_deriv_axisPower_nonzeroM {m : ℤ} (hm : m ≠ 0) :
    (∀ ϖ : ℝ, deriv (fun z : ℝ ↦ (z : ℂ) ^ (2 * m.natAbs)) ϖ =
      ((2 * m.natAbs : ℕ) : ℂ) * (ϖ : ℂ) ^ (2 * m.natAbs - 1)) ∧
      Tendsto (deriv (fun z : ℝ ↦ (z : ℂ) ^ (2 * m.natAbs))) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun ϖ ↦ (hasDerivAt_ofReal_pow (2 * m.natAbs) ϖ).deriv,
    (tendsto_const_mul_ofReal_pow ((2 * m.natAbs : ℕ) : ℂ)
      (by have := Int.natAbs_pos.mpr hm; omega)).congr fun ϖ ↦
        (hasDerivAt_ofReal_pow (2 * m.natAbs) ϖ).deriv.symm⟩

/-- **Appendix C, line 1070**: $(\mathcal{Y}_4, \mathcal{Y}_3, \Phi_1)$ ODE equations and
$\varpi$-scaled $\mathcal{Y}_4'$ residual. -/
theorem axisNonzeroM_phiApprox_ode_residuals {m : ℤ} (hm : m ≠ 0)
    {d₁₁ d₁₂ d₂₁ d₂₂ Φ_axis C₀ : ℂ} (htr : d₂₂ = -d₁₁)
    (hdet : d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2) (hd₁₂ : d₁₂ ≠ 0) :
    let c := axisLeadingCoeffsNonzeroM d₁₁ d₁₂ d₂₁ d₂₂
    let Y₄ : ℝ → ℂ := fun _ ↦ ((m.natAbs : ℂ) - d₁₁) / d₁₂
    let Y₃ : ℝ → ℂ := fun ϖ ↦ C₀ * (m.natAbs : ℂ) / d₁₂ * (ϖ : ℂ) ^ (2 * m.natAbs)
    let Φ₁ : ℝ → ℂ := fun ϖ ↦ Φ_axis + C₀ * (ϖ : ℂ) ^ (2 * m.natAbs)
    (∀ ϖ : ℝ, 0 < ϖ →
      HasDerivAt Φ₁ (2 * Y₃ ϖ * (c.F₁₂ ϖ / c.D ϖ)) ϖ ∧
      HasDerivAt Y₃ (2 * Y₃ ϖ * Y₄ ϖ * (c.F₁₂ ϖ / c.D ϖ) +
        (c.F₁₁ ϖ - c.F₂₂ ϖ) / c.D ϖ * Y₃ ϖ) ϖ ∧
      HasDerivAt Y₄ (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ +
        (Y₄ ϖ ^ 2 - Y₃ ϖ ^ 2) * (c.F₁₂ ϖ / c.D ϖ) + Y₃ ϖ ^ 2 * (c.F₁₂ ϖ / c.D ϖ)) ϖ) ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * (deriv Y₄ ϖ -
        (-(c.F₂₁ ϖ / c.D ϖ) - (c.F₂₂ ϖ - c.F₁₁ ϖ) / c.D ϖ * Y₄ ϖ +
          (Y₄ ϖ ^ 2 - Y₃ ϖ ^ 2) * (c.F₁₂ ϖ / c.D ϖ)))) (𝓝[>] 0) (𝓝 0) := by
  intro c Y₄ Y₃ Φ₁
  have hnsq := natAbs_sq_complex m
  refine ⟨fun ϖ hϖ ↦ ?_, ?_⟩
  · have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
    have hpow : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ (2 * m.natAbs))
        ((2 * (m.natAbs : ℂ) / (ϖ : ℂ)) * (ϖ : ℂ) ^ (2 * m.natAbs)) ϖ := by
      refine (hasDerivAt_ofReal_pow (2 * m.natAbs) ϖ).congr_deriv ?_
      rw [show (ϖ : ℂ) ^ (2 * m.natAbs) = (ϖ : ℂ) ^ (2 * m.natAbs - 1) * (ϖ : ℂ) by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; push_cast; field_simp
    refine ⟨((hpow.const_mul C₀).const_add Φ_axis).congr_deriv (by simp [c, Y₃]; field_simp),
      (hpow.const_mul (C₀ * (m.natAbs : ℂ) / d₁₂)).congr_deriv
        (by simp [c, Y₃, Y₄, htr]; field_simp; ring),
      (hasDerivAt_const ϖ (((m.natAbs : ℂ) - d₁₁) / d₁₂)).congr_deriv (by
        simp only [c, Y₄, axisLeadingCoeffsNonzeroM_D, axisLeadingCoeffsNonzeroM_F₁₁,
          axisLeadingCoeffsNonzeroM_F₁₂, axisLeadingCoeffsNonzeroM_F₂₁,
          axisLeadingCoeffsNonzeroM_F₂₂, htr]; field_simp; linear_combination hdet - hnsq)⟩
  · have hY₃ : Tendsto Y₃ (𝓝[>] 0) (𝓝 0) := tendsto_const_mul_ofReal_pow
      (C₀ * (m.natAbs : ℂ) / d₁₂) (by have := Int.natAbs_pos.mpr hm; omega)
    refine (by simpa using (hY₃.pow 2).mul_const d₁₂ :
      Tendsto (fun ϖ : ℝ ↦ Y₃ ϖ ^ 2 * d₁₂) (𝓝[>] 0) (𝓝 0)).congr'
        (eventually_nhdsWithin_of_forall fun ϖ hϖ ↦ ?_)
    simp only [c, Y₄, deriv_const', zero_sub, axisLeadingCoeffsNonzeroM_D,
      axisLeadingCoeffsNonzeroM_F₁₁, axisLeadingCoeffsNonzeroM_F₁₂, axisLeadingCoeffsNonzeroM_F₂₁,
      axisLeadingCoeffsNonzeroM_F₂₂, htr]
    field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']; linear_combination hnsq - hdet

/-- **Sharp identity repairing Appendix C, line 1071**: `stabilityPhiSplit` omits the $2$. -/
theorem stabilityPhiSplit_axisNonzeroM_eq (m : ℤ) (d₁₁ d₁₂ Φ_axis C₀ C : ℂ) (ϖ : ℝ) :
    stabilityPhiSplit (fun _ : ℝ ↦ ((m.natAbs : ℂ) - d₁₁) / d₁₂)
        (fun t : ℝ ↦ C₀ * (m.natAbs : ℂ) / d₁₂ * (t : ℂ) ^ (2 * m.natAbs))
        (fun t : ℝ ↦ Φ_axis + C₀ * (t : ℂ) ^ (2 * m.natAbs)) C ϖ =
      -(C₀ * (m.natAbs : ℂ) / d₁₂) * (ϖ : ℂ) ^ (2 * m.natAbs) *
          Complex.cot ((Φ_axis + C + C₀ * (ϖ : ℂ) ^ (2 * m.natAbs)) / 2) +
        ((m.natAbs : ℂ) - d₁₁) / d₁₂ := by
  rw [stabilityPhiSplit_apply, show (Φ_axis + C₀ * (ϖ : ℂ) ^ (2 * m.natAbs) + C) / 2 =
    (Φ_axis + C + C₀ * (ϖ : ℂ) ^ (2 * m.natAbs)) / 2 by ring]; ring
/-- **Appendix C, line 1073 (non-quantized)**: tends to $(|m| - d_{11})/d_{12}$. -/
theorem tendsto_stabilityPhiSplit_axisNonzeroM_nonquantized {m : ℤ} (hm : m ≠ 0)
    {d₁₁ d₁₂ Φ_axis C₀ C : ℂ} (hsin : Complex.sin ((Φ_axis + C) / 2) ≠ 0) :
    Tendsto (stabilityPhiSplit (fun _ : ℝ ↦ ((m.natAbs : ℂ) - d₁₁) / d₁₂)
      (fun t : ℝ ↦ C₀ * (m.natAbs : ℂ) / d₁₂ * (t : ℂ) ^ (2 * m.natAbs))
      (fun t : ℝ ↦ Φ_axis + C₀ * (t : ℂ) ^ (2 * m.natAbs)) C) (𝓝[>] 0)
      (𝓝 (((m.natAbs : ℂ) - d₁₁) / d₁₂)) := by
  have hk : 0 < 2 * m.natAbs := by have := Int.natAbs_pos.mpr hm; omega
  simpa using (((tendsto_const_mul_ofReal_pow (-(C₀ * (m.natAbs : ℂ) / d₁₂)) hk.ne').mul
    (tendsto_cot_add_pow (C₀ := C₀) hk hsin)).add_const (((m.natAbs : ℂ) - d₁₁) / d₁₂)).congr
    fun t ↦ (stabilityPhiSplit_axisNonzeroM_eq m d₁₁ d₁₂ Φ_axis C₀ C t).symm
/-- **Appendix C, line 1074 (quantized repair of line 1071)**: tends to $-(|m|+d_{11})/d_{12}$. -/
theorem tendsto_stabilityPhiSplit_axisNonzeroM_quantized {m : ℤ} (hm : m ≠ 0)
    {d₁₁ d₁₂ Φ_axis C₀ C : ℂ} (hC₀ : C₀ ≠ 0) (hd₁₂ : d₁₂ ≠ 0) {n : ℤ}
    (hquant : Φ_axis + C = 2 * n * Real.pi) :
    Tendsto (stabilityPhiSplit (fun _ : ℝ ↦ ((m.natAbs : ℂ) - d₁₁) / d₁₂)
      (fun t : ℝ ↦ C₀ * (m.natAbs : ℂ) / d₁₂ * (t : ℂ) ^ (2 * m.natAbs))
      (fun t : ℝ ↦ Φ_axis + C₀ * (t : ℂ) ^ (2 * m.natAbs)) C) (𝓝[>] 0)
      (𝓝 (-((m.natAbs : ℂ) + d₁₁) / d₁₂)) := by
  have hk : 0 < 2 * m.natAbs := by have := Int.natAbs_pos.mpr hm; omega
  have hsum := ((tendsto_half_mul_cot_pow hC₀ hk).const_mul
    (-(2 * (m.natAbs : ℂ) / d₁₂))).add_const (((m.natAbs : ℂ) - d₁₁) / d₁₂)
  rw [show -(2 * (m.natAbs : ℂ) / d₁₂) * 1 + ((m.natAbs : ℂ) - d₁₁) / d₁₂ =
    -((m.natAbs : ℂ) + d₁₁) / d₁₂ by field_simp; ring] at hsum
  refine hsum.congr fun t ↦ ?_
  rw [stabilityPhiSplit_axisNonzeroM_eq, show (Φ_axis + C + C₀ * (t : ℂ) ^ (2 * m.natAbs)) / 2 =
      C₀ * (t : ℂ) ^ (2 * m.natAbs) / 2 + n * Real.pi by rw [hquant]; ring,
    cot_add_int_mul_pi_complex]; field_simp
/-- **Counterexample for Appendix C, line 1071**: the printed extra $2$ gives $0 \ne -1$. -/
theorem appendixC_line1071_extra_two_counterexample :
    let m : ℤ := 1; let d₁₁ : ℂ := 0; let d₁₂ : ℂ := 1; let d₂₁ : ℂ := 1; let d₂₂ : ℂ := 0
    let Φ_axis : ℂ := 0; let C : ℂ := 0; let C₀ : ℂ := 1; let n : ℤ := 0
    m ≠ 0 ∧ d₂₂ = -d₁₁ ∧ d₁₁ ^ 2 + d₁₂ * d₂₁ = (m : ℂ) ^ 2 ∧ d₁₂ ≠ 0 ∧ d₂₁ ≠ 0 ∧ C₀ ≠ 0 ∧
      Φ_axis + C = 2 * n * Real.pi ∧
      Tendsto (fun ϖ : ℝ ↦
        -(C₀ * (m.natAbs : ℂ) / (2 * d₁₂)) * (ϖ : ℂ) ^ (2 * m.natAbs) *
          Complex.cot ((Φ_axis + C + C₀ * (ϖ : ℂ) ^ (2 * m.natAbs)) / 2) +
          ((m.natAbs : ℂ) - d₁₁) / d₁₂) (𝓝[>] 0) (𝓝 (0 : ℂ)) ∧
      (0 : ℂ) ≠ -((m.natAbs : ℂ) + d₁₁) / d₁₂ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num⟩
  have hhalf := ((tendsto_stabilityPhiSplit_axisNonzeroM_quantized (m := (1 : ℤ)) (by norm_num)
    (d₁₁ := 0) (d₁₂ := 1) (Φ_axis := 0) (C₀ := 1) (C := 0) one_ne_zero one_ne_zero (n := 0)
    (by simp)).add_const (1 : ℂ)).div_const 2
  rw [show (-(((1 : ℤ).natAbs : ℂ) + 0) / 1 + 1) / 2 = (0 : ℂ) by norm_num] at hhalf
  exact hhalf.congr fun ϖ ↦ by rw [stabilityPhiSplit_axisNonzeroM_eq]; simp; ring
end NonzeroM

/-! ### 3. Near-Axis Regime $m = 0$ (Appendix C, Second Bullet) -/

section ZeroM

/-- Leading near-axis coefficients ($m = 0$): $\mathcal{D} = \varpi$, $\mathcal{F}_{11} =
b_{11}\varpi^2$, $\mathcal{F}_{12} = b_{12}\varpi^2$, $\mathcal{F}_{21} = b_{21}$,
$\mathcal{F}_{22} = b_{22}\varpi^2$. -/
def axisLeadingCoeffsZeroM (b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) : StabilityCoeffs ℝ ℂ :=
  ⟨fun ϖ ↦ (ϖ : ℂ), fun ϖ ↦ b₁₁ * (ϖ : ℂ) ^ 2, fun ϖ ↦ b₁₂ * (ϖ : ℂ) ^ 2,
    fun _ ↦ b₂₁, fun ϖ ↦ b₂₂ * (ϖ : ℂ) ^ 2⟩
/-- Definitional unfolding of `axisLeadingCoeffsZeroM`. -/
theorem axisLeadingCoeffsZeroM_def (b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) : axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁
    b₂₂ = ⟨fun ϖ ↦ (ϖ : ℂ), fun ϖ ↦ b₁₁ * (ϖ : ℂ) ^ 2, fun ϖ ↦ b₁₂ * (ϖ : ℂ) ^ 2,
      fun _ ↦ b₂₁, fun ϖ ↦ b₂₂ * (ϖ : ℂ) ^ 2⟩ := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsZeroM.D`. -/
@[simp] theorem axisLeadingCoeffsZeroM_D (b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).D ϖ = (ϖ : ℂ) := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsZeroM.F₁₁`. -/
@[simp] theorem axisLeadingCoeffsZeroM_F₁₁ (b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).F₁₁ ϖ = b₁₁ * (ϖ : ℂ) ^ 2 := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsZeroM.F₁₂`. -/
@[simp] theorem axisLeadingCoeffsZeroM_F₁₂ (b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).F₁₂ ϖ = b₁₂ * (ϖ : ℂ) ^ 2 := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsZeroM.F₂₁`. -/
@[simp] theorem axisLeadingCoeffsZeroM_F₂₁ (b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).F₂₁ ϖ = b₂₁ := by rfl
/-- Pointwise evaluation of `axisLeadingCoeffsZeroM.F₂₂`. -/
@[simp] theorem axisLeadingCoeffsZeroM_F₂₂ (b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) (ϖ : ℝ) :
    (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).F₂₂ ϖ = b₂₂ * (ϖ : ℂ) ^ 2 := by rfl

private lemma axisZeroM_gamma1_eq {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₁₂ : b₁₂ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    stabilityGamma1 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ =
      (b₁₁ + b₂₂) / 2 * (ϖ : ℂ) + (-1 / 2 : ℂ) * (ϖ : ℂ)⁻¹ := by
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hr : (fun z : ℝ ↦ (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).D z /
      (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).F₁₂ z) =ᶠ[𝓝 ϖ] fun z : ℝ ↦ b₁₂⁻¹ * (z : ℂ)⁻¹ :=
    (eventually_gt_nhds hϖ).mono fun z hz ↦ by simp; field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
  rw [stabilityGamma1_apply, hr.deriv_eq,
    (((hasDerivAt_ofReal_complex ϖ).fun_inv hϖc).const_mul b₁₂⁻¹).deriv]; simp; field_simp
private lemma axisZeroM_b1_eq {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₁₂ : b₁₂ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    stabilityB1 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ =
      b₁₁ * b₂₂ * (ϖ : ℂ) ^ 2 - b₁₂ * b₂₁ := by
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hr : (fun z : ℝ ↦ (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).F₁₁ z /
      (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂).F₁₂ z) =ᶠ[𝓝 ϖ] fun _ : ℝ ↦ b₁₁ / b₁₂ :=
    (eventually_gt_nhds hϖ).mono fun z hz ↦ by simp; field_simp [Complex.ofReal_ne_zero.mpr hz.ne']
  rw [stabilityB1_apply, hr.deriv_eq, deriv_const']; simp; field_simp
private lemma axisZeroM_gamma2_eq {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₂₁ : b₂₁ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    stabilityGamma2 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ =
      (b₁₁ + b₂₂) / 2 * (ϖ : ℂ) + (1 / 2 : ℂ) * (ϖ : ℂ)⁻¹ := by
  rw [stabilityGamma2_apply]; simp [((hasDerivAt_ofReal_complex ϖ).div_const b₂₁).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']
private lemma axisZeroM_b2_eq {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₂₁ : b₂₁ ≠ 0) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    stabilityB2 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ =
      b₁₁ * b₂₂ * (ϖ : ℂ) ^ 2 - b₁₂ * b₂₁ + 2 * b₂₂ := by
  rw [stabilityB2_apply]; simp [(((hasDerivAt_ofReal_pow 2 ϖ).const_mul b₂₂).div_const b₂₁).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']
private lemma tendsto_linear_inv_invariants {b γ : ℝ → ℂ} {A c b₀ : ℂ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 b₀))
    (hγ : ∀ ϖ : ℝ, 0 < ϖ → γ ϖ = A * (ϖ : ℂ) + c * (ϖ : ℂ)⁻¹) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * γ ϖ) (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * (b ϖ - γ ϖ ^ 2 - deriv γ ϖ))
        (𝓝[>] 0) (𝓝 (c - c ^ 2)) := by
  refine ⟨(tendsto_ofReal_pow_add_const A c two_ne_zero).congr'
    (eventually_nhdsWithin_of_forall fun ϖ hϖ ↦ by
      dsimp only; rw [hγ ϖ hϖ]; field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']), ?_⟩
  have hlim : Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * b ϖ - (A * (ϖ : ℂ) ^ 2 + c) ^ 2 -
      (A * (ϖ : ℂ) ^ 2 - c)) (𝓝[>] 0) (𝓝 (c - c ^ 2)) :=
    ((((tendsto_ofReal_nhdsGT_zero.pow 2).mul hb).sub
      ((tendsto_ofReal_pow_add_const A c two_ne_zero).pow 2)).sub
      (tendsto_ofReal_pow_add_const A (-c) two_ne_zero)).trans_eq (congrArg 𝓝 (by simp; ring))
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ϖ hϖ ↦ ?_)
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hγ_ev : γ =ᶠ[𝓝 ϖ] fun z : ℝ ↦ A * (z : ℂ) + c * (z : ℂ)⁻¹ :=
    (eventually_gt_nhds hϖ).mono fun z hz ↦ hγ z hz
  dsimp only; rw [hγ ϖ hϖ, hγ_ev.deriv_eq, (((hasDerivAt_ofReal_complex ϖ).const_mul A).fun_add
    (((hasDerivAt_ofReal_complex ϖ).fun_inv hϖc).const_mul c)).deriv]; field_simp; ring

/-- **Appendix C, line 1088**: $\varpi \gamma_1(\varpi) \to -1/2$. -/
theorem tendsto_stabilityGamma1_axisZeroM {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₁₂ : b₁₂ ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * stabilityGamma1 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ)
      (𝓝[>] 0) (𝓝 (-1 / 2)) :=
  (tendsto_linear_inv_invariants (b := fun _ ↦ (0 : ℂ)) tendsto_const_nhds
    fun _ hϖ ↦ axisZeroM_gamma1_eq (b₂₁ := b₂₁) hb₁₂ hϖ).1
/-- **Appendix C, line 1088**: $b_1(\varpi) \to -b_{12} b_{21}$. -/
theorem tendsto_stabilityB1_axisZeroM {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₁₂ : b₁₂ ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ stabilityB1 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ)
      (𝓝[>] 0) (𝓝 (-(b₁₂ * b₂₁))) :=
  (tendsto_ofReal_pow_add_const (b₁₁ * b₂₂) (-(b₁₂ * b₂₁)) two_ne_zero).congr'
    (eventually_nhdsWithin_of_forall fun ϖ hϖ ↦ by
      dsimp only; rw [axisZeroM_b1_eq hb₁₂ hϖ, sub_eq_add_neg])
/-- **Appendix C, line 1088**: $\varpi^2 \kappa_1^2(\varpi) \to -3/4$. -/
theorem tendsto_stabilityKappa1Sq_axisZeroM {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₁₂ : b₁₂ ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 *
      stabilityKappa1Sq (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ) (𝓝[>] 0) (𝓝 (-3 / 4)) :=
  (by ring : (-1 / 2 : ℂ) - (-1 / 2 : ℂ) ^ 2 = -3 / 4) ▸
    (tendsto_linear_inv_invariants (A := (b₁₁ + b₂₂) / 2) (c := (-1 / 2 : ℂ))
      (tendsto_stabilityB1_axisZeroM (b₁₁ := b₁₁) (b₂₁ := b₂₁) (b₂₂ := b₂₂) hb₁₂)
      fun _ hϖ ↦ axisZeroM_gamma1_eq (b₂₁ := b₂₁) hb₁₂ hϖ).2.congr fun ϖ ↦ by
        rw [stabilityKappa1Sq_apply]
/-- **Appendix C, line 1091 ($y_1$ works)**: $\{z \mapsto z^2, \varpi\} = 2(-3/4)/\varpi^2$. -/
theorem curveSchwarzian_axisPower_zeroM_y1 {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ODE.curveSchwarzian (fun z : ℝ ↦ (z : ℂ) ^ 2) ϖ = 2 * (-3 / 4 : ℂ) / (ϖ : ℂ) ^ 2 := by
  have h := curveSchwarzian_axisPower_nonzeroM (m := (1 : ℤ)) one_ne_zero hϖ
  simp only [Int.natAbs_one, mul_one, Int.cast_one, one_pow] at h; rw [h]; ring
/-- **Appendix C, line 1091**: $(z^2)' = 2\varpi \to 0$. -/
theorem tendsto_deriv_axisPower_zeroM_y1 :
    (∀ ϖ : ℝ, deriv (fun z : ℝ ↦ (z : ℂ) ^ 2) ϖ = 2 * (ϖ : ℂ)) ∧
      Tendsto (deriv (fun z : ℝ ↦ (z : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_deriv_axisPower_nonzeroM (m := (1 : ℤ)) one_ne_zero
/-- **Sharp repair of Appendix C, line 1097**: $\varpi^2 / Y \to -2 / b_{12}$ when
$\Phi_{\mathrm{axis}} + C = 2 n \pi$. -/
theorem tendsto_sq_mul_stabilityPhiSplit_axisZeroM_quantized {b₁₂ b₂₁ Φ_axis C₀ C : ℂ}
    (hC₀ : C₀ ≠ 0) (hb₁₂ : b₁₂ ≠ 0) {n : ℤ} (hquant : Φ_axis + C = 2 * n * Real.pi) :
    let Φ₁ : ℝ → ℂ := fun ϖ ↦ Φ_axis + C₀ * (ϖ : ℂ) ^ 2
    let Y₃ : ℝ → ℂ := fun _ ↦ C₀ / b₁₂
    let Y₄ : ℝ → ℂ := fun ϖ ↦ -b₂₁ * (Real.log ϖ : ℂ)
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityPhiSplit Y₄ Y₃ Φ₁ C ϖ)
      (𝓝[>] 0) (𝓝 (-2 / b₁₂)) := by
  intro Φ₁ Y₃ Y₄
  have hcomb := (tendsto_sq_mul_log_nhdsGT_zero (-b₂₁)).sub
    ((tendsto_half_mul_cot_pow hC₀ two_pos).const_mul (2 / b₁₂))
  rw [mul_one, zero_sub, show -(2 / b₁₂) = -2 / b₁₂ by ring] at hcomb
  refine hcomb.congr' (eventually_nhdsWithin_of_forall fun ϖ hϖ ↦ ?_)
  dsimp only; rw [stabilityPhiSplit_apply]; dsimp [Φ₁, Y₃, Y₄]
  rw [show (Φ_axis + C₀ * (ϖ : ℂ) ^ 2 + C) / 2 = C₀ * (ϖ : ℂ) ^ 2 / 2 + n * Real.pi by
    linear_combination hquant / 2, cot_add_int_mul_pi_complex]
  field_simp [Complex.ofReal_ne_zero.mpr hϖ.ne']
/-- **Non-quantized $m = 0$ limit**: $\varpi^2 / Y \to 0$ when
$\sin((\Phi_{\mathrm{axis}} + C)/2) \ne 0$. -/
theorem tendsto_sq_mul_stabilityPhiSplit_axisZeroM_nonquantized {b₁₂ b₂₁ Φ_axis C₀ C : ℂ}
    (hsin : Complex.sin ((Φ_axis + C) / 2) ≠ 0) :
    let Φ₁ : ℝ → ℂ := fun ϖ ↦ Φ_axis + C₀ * (ϖ : ℂ) ^ 2
    let Y₃ : ℝ → ℂ := fun _ ↦ C₀ / b₁₂
    let Y₄ : ℝ → ℂ := fun ϖ ↦ -b₂₁ * (Real.log ϖ : ℂ)
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityPhiSplit Y₄ Y₃ Φ₁ C ϖ)
      (𝓝[>] 0) (𝓝 0) := by
  intro Φ₁ Y₃ Y₄
  have hterm : Tendsto (fun ϖ : ℝ ↦ C₀ / b₁₂ * (ϖ : ℂ) ^ 2 *
      Complex.cot ((Φ_axis + C + C₀ * (ϖ : ℂ) ^ 2) / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((tendsto_const_mul_ofReal_pow (C₀ / b₁₂) two_ne_zero).mul
      (tendsto_cot_add_pow (C₀ := C₀) two_pos hsin)).trans_eq (congrArg 𝓝 (zero_mul _))
  have hdiff := (tendsto_sq_mul_log_nhdsGT_zero (-b₂₁)).sub hterm
  rw [sub_zero] at hdiff; refine hdiff.congr fun ϖ ↦ ?_
  rw [stabilityPhiSplit_apply]; dsimp [Φ₁, Y₃, Y₄]
  rw [show (Φ_axis + C₀ * (ϖ : ℂ) ^ 2 + C) / 2 = (Φ_axis + C + C₀ * (ϖ : ℂ) ^ 2) / 2 by ring]; ring
/-- **Counterexample for Appendix C, line 1097**: $\Phi_{\mathrm{axis}} + C_0 = 2n\pi$ fails to
prevent $\varpi^2 / Y \to 0 \ne -2$. -/
theorem appendixC_line1097_C0_vs_C_counterexample :
    let Φ_axis : ℂ := 0; let C₀ : ℂ := 2 * Real.pi; let C : ℂ := Real.pi
    let n : ℤ := 1; let b₁₂ : ℂ := 1; let b₂₁ : ℂ := 1
    let Φ₁ : ℝ → ℂ := fun ϖ ↦ Φ_axis + C₀ * (ϖ : ℂ) ^ 2
    let Y₃ : ℝ → ℂ := fun _ ↦ C₀ / b₁₂
    let Y₄ : ℝ → ℂ := fun ϖ ↦ -b₂₁ * (Real.log ϖ : ℂ)
    C₀ ≠ 0 ∧ b₁₂ ≠ 0 ∧ b₂₁ ≠ 0 ∧ Φ_axis + C₀ = 2 * n * Real.pi ∧
      Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 * stabilityPhiSplit Y₄ Y₃ Φ₁ C ϖ) (𝓝[>] 0) (𝓝 (0 : ℂ)) ∧
      (0 : ℂ) ≠ -2 / b₁₂ := by
  have hsin : Complex.sin (((0 : ℂ) + Real.pi) / 2) ≠ 0 := by
    rw [zero_add]; norm_cast; rw [Real.sin_pi_div_two]; exact one_ne_zero
  refine ⟨mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_ne_zero,
    one_ne_zero, by simp, tendsto_sq_mul_stabilityPhiSplit_axisZeroM_nonquantized hsin, by norm_num⟩
/-- **Appendix C, line 1103**: $\varpi \gamma_2(\varpi) \to 1/2$. -/
theorem tendsto_stabilityGamma2_axisZeroM {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₂₁ : b₂₁ ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) * stabilityGamma2 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ)
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
  (tendsto_linear_inv_invariants (b := fun _ ↦ (0 : ℂ)) tendsto_const_nhds
    fun _ hϖ ↦ axisZeroM_gamma2_eq (b₁₂ := b₁₂) hb₂₁ hϖ).1
/-- **Appendix C, line 1103**: $b_2(\varpi) \to -b_{12} b_{21} + 2 b_{22}$. -/
theorem tendsto_stabilityB2_axisZeroM {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₂₁ : b₂₁ ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ stabilityB2 (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ)
      (𝓝[>] 0) (𝓝 (-(b₁₂ * b₂₁) + 2 * b₂₂)) :=
  (tendsto_ofReal_pow_add_const (b₁₁ * b₂₂) (-(b₁₂ * b₂₁) + 2 * b₂₂) two_ne_zero).congr'
    (eventually_nhdsWithin_of_forall fun ϖ hϖ ↦ by dsimp only; rw [axisZeroM_b2_eq hb₂₁ hϖ]; ring)
/-- **Appendix C, line 1103**: $\varpi^2 \kappa_2^2(\varpi) \to 1/4$. -/
theorem tendsto_stabilityKappa2Sq_axisZeroM {b₁₁ b₁₂ b₂₁ b₂₂ : ℂ} (hb₂₁ : b₂₁ ≠ 0) :
    Tendsto (fun ϖ : ℝ ↦ (ϖ : ℂ) ^ 2 *
      stabilityKappa2Sq (axisLeadingCoeffsZeroM b₁₁ b₁₂ b₂₁ b₂₂) ϖ) (𝓝[>] 0) (𝓝 (1 / 4)) :=
  (by ring : (1 / 2 : ℂ) - (1 / 2 : ℂ) ^ 2 = 1 / 4) ▸
    (tendsto_linear_inv_invariants (A := (b₁₁ + b₂₂) / 2) (c := (1 / 2 : ℂ))
      (tendsto_stabilityB2_axisZeroM (b₁₁ := b₁₁) (b₁₂ := b₁₂) (b₂₂ := b₂₂) hb₂₁)
      fun _ hϖ ↦ axisZeroM_gamma2_eq (b₁₂ := b₁₂) hb₂₁ hϖ).2.congr fun ϖ ↦ by
        rw [stabilityKappa2Sq_apply]
/-- **Appendix C, lines 1104–1105 ($y_2$ fails for $m = 0$)**: $\{\log, \varpi\} =
2(1/4)/\varpi^2$, yet $\log'(\varpi) = \varpi^{-1} \to +\infty$ as $\varpi \to 0^+$. -/
theorem schwarzian_log_axisZeroM_y2_and_deriv_diverges :
    (∀ ϖ : ℝ, 0 < ϖ → Dynamics.schwarzian Real.log ϖ = 2 * (1 / 4) / ϖ ^ 2) ∧
      (∀ ϖ : ℝ, 0 < ϖ → deriv Real.log ϖ = ϖ⁻¹) ∧ Tendsto (deriv Real.log) (𝓝[>] 0) atTop :=
  ⟨fun ϖ hϖ ↦ by rw [ODE.curveSchwarzian_log_real hϖ.ne']; ring,
    fun ϖ _ ↦ Real.deriv_log ϖ, by rw [Real.deriv_log']; exact tendsto_inv_nhdsGT_zero⟩
end ZeroM
end Papers.arxiv_2405_12549
