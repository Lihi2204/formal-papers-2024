module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v2),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.MFPTAndStopStart

/-!
# Steady-State Positivity, Normalization, and Reflection Symmetries

This module formalizes the steady-state structural properties of Section III
(`Sec:ProbabilityDensities`) of `arXiv:2405.10698v2` (with asymptotic limits, Appendix B edge
cases, and the dimensionful scaling bridge in `SteadyStateLimits`):
1. Uniqueness of the diffusion-phase constants `A_D, B_D` (`diffConstants_unique`).
2. Strict positivity of $\tilde{P}_R$ on $(0, \ell)$ and boundary flux signs
   $\tilde{J}_R^{[1]}(0^+) < 0 < \tilde{J}_R^{[2]}(\ell^-)$ (`main.tex:240`, `348-352`).
3. Region probabilities $p_R^{[1]}, p_R^{[2]}$, exact closed-form integrals, normalization
   $p_D + p_R = 1$, and normalized densities (`eq:ProbabilityResettingPhase`,
   `eq:NormalisationCondition`).
4. Reflection symmetry $\delta \mapsto 1 - \delta$, $\tilde{x} \mapsto \ell - \tilde{x}$
   (`main.tex:203`, `364`).

## Source correspondence

* Section III (`Sec:ProbabilityDensities`), Eqs. `eq:BC_dimensionless`–`eq:NormalisationCondition`
  and text lines `203`, `213`–`365` of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

private lemma exp_sub_one_ne {u : ℝ} (hu : u ≠ 0) : Real.exp u - 1 ≠ 0 :=
  sub_ne_zero.mpr (mt (Real.exp_eq_one_iff u).mp hu)

/-! ### Diffusion-phase uniqueness -/

/-- Uniqueness of the integration constants `(A, B)` in
`eq:ProbabilityDensity_Diffusion_UnspecifiedConstants` from the periodic boundary condition
`eq:BC_dimensionless` and origin jump condition `eq:jumpcondition_D_main`. -/
theorem diffConstants_unique {p_D ℓ A B : ℝ} (hℓ : ℓ ≠ 0)
    (hbc : A * Real.exp 0 + B * Real.exp (-0) = A * Real.exp ℓ + B * Real.exp (-ℓ))
    (hjump : (A * Real.exp 0 - B * Real.exp (-0)) -
      (A * Real.exp ℓ - B * Real.exp (-ℓ)) = -p_D) :
    A = p_D / (2 * (Real.exp ℓ - 1)) ∧
      B = p_D * Real.exp ℓ / (2 * (Real.exp ℓ - 1)) ∧
      ∀ x : ℝ, A * Real.exp x + B * Real.exp (-x) = diffDensity p_D ℓ x := by
  have he : Real.exp ℓ - 1 ≠ 0 := exp_sub_one_ne hℓ
  have hex : Real.exp ℓ ≠ 0 := Real.exp_ne_zero ℓ
  rw [neg_zero, Real.exp_zero, mul_one, mul_one, Real.exp_neg] at hbc hjump
  have hA : A = p_D / (2 * (Real.exp ℓ - 1)) := by field_simp [he]; linarith
  have hB : B = p_D * Real.exp ℓ / (2 * (Real.exp ℓ - 1)) := by
    have hB_eq : 2 * B * (1 - (Real.exp ℓ)⁻¹) = p_D := by linarith
    field_simp [he, hex] at hB_eq ⊢; linarith
  exact ⟨hA, hB, fun x ↦ by rw [hA, hB, diffDensity_eq_AB p_D ℓ x hℓ]⟩

/-- Functional form of `diffConstants_unique` for any $P(x) = A e^x + B e^{-x}$ with derivative
$P'$ satisfying $P(0) = P(\ell)$ and $P'(0) - P'(\ell) = -p_D$. -/
theorem diffDensity_unique_of_exp {p_D ℓ A B : ℝ} {P P' : ℝ → ℝ} (hℓ : ℓ ≠ 0)
    (hP : ∀ x : ℝ, P x = A * Real.exp x + B * Real.exp (-x))
    (hP' : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hbc : P 0 = P ℓ) (hjump : P' 0 - P' ℓ = -p_D) :
    ∀ x : ℝ, P x = diffDensity p_D ℓ x := by
  have hderiv : ∀ x : ℝ, P' x = A * Real.exp x - B * Real.exp (-x) := fun x ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have hd := (((Real.hasDerivAt_exp x).const_mul A).fun_add
      (hexp.const_mul B)).congr_of_eventuallyEq (Eventually.of_forall hP)
    linarith [(hP' x).unique hd]
  rw [hP 0, hP ℓ] at hbc
  rw [hderiv 0, hderiv ℓ] at hjump
  obtain ⟨_, _, huniq⟩ := diffConstants_unique hℓ hbc hjump
  exact fun x ↦ by rw [hP x, huniq x]

/-! ### Positivity and boundary flux signs -/

private lemma resetDensity_ode_package {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ x ∈ Set.Ioo 0 (δ * ℓ), 0 < resetDensity1 p_D ℓ κ δ x) ∧
      (∀ x ∈ Set.Icc (δ * ℓ) ℓ, x < ℓ → 0 < resetDensity2 p_D ℓ κ δ x) ∧
      0 < resetDensity1Deriv p_D ℓ κ δ 0 ∧
      resetDensity2Deriv p_D ℓ κ δ ℓ < 0 := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hK : 0 ≤ κ / (ℓ * δ * (1 - δ)) := by have h1 : 0 < 1 - δ := sub_pos.mpr hδ1; positivity
  exact piecewise_ode_positivity_and_flux
    (u₁ := resetDensity1 p_D ℓ κ δ) (u₂ := resetDensity2 p_D ℓ κ δ)
    (u₁' := resetDensity1Deriv p_D ℓ κ δ) (u₂' := resetDensity2Deriv p_D ℓ κ δ)
    (q := diffDensity p_D ℓ) (c₁ := dimlessGrad1 κ ℓ δ) (c₂ := dimlessGrad2 κ ℓ δ)
    (m := δ * ℓ) (L := ℓ) (K := κ / (ℓ * δ * (1 - δ)))
    (mul_pos hδ0 hℓ) (mul_lt_of_lt_one_left hℓ hδ1) hK
    (continuous_resetDensity1 p_D ℓ κ δ).continuousOn
    (continuous_resetDensity2 p_D ℓ κ δ).continuousOn
    (continuous_resetDensity1Deriv p_D ℓ κ δ).continuousOn
    (continuous_resetDensity2Deriv p_D ℓ κ δ).continuousOn
    (fun _ _ ↦ hasDerivAt_resetDensity1 hℓ hκ hδ0)
    (fun _ _ ↦ hasDerivAt_resetDensity2 hℓ hκ hδ1)
    (fun _ _ ↦ hasDerivAt_resetDensity1Deriv hℓ hκ hδ0)
    (fun _ _ ↦ hasDerivAt_resetDensity2Deriv hℓ hκ hδ1)
    (fun x _ ↦ diffDensity_pos hp hℓ x) (fun x _ ↦ diffDensity_pos hp hℓ x)
    (resetDensity1_zero p_D ℓ κ δ) (resetDensity2_length hℓ.ne' h1δ)
    (resetDensity_apex hℓ.ne' hκ.ne' hδ0.ne' h1δ)
    (by rw [resetDensityDeriv_jump_apex hℓ.ne' hκ.ne' hδ0.ne' h1δ])

theorem resetDensity1_pos {p_D ℓ κ δ x : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ Set.Ioo 0 (δ * ℓ)) : 0 < resetDensity1 p_D ℓ κ δ x :=
  (resetDensity_ode_package hp hℓ hκ hδ0 hδ1).1 x hx

theorem resetDensity2_pos {p_D ℓ κ δ x : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx1 : δ * ℓ ≤ x) (hx2 : x < ℓ) : 0 < resetDensity2 p_D ℓ κ δ x :=
  (resetDensity_ode_package hp hℓ hκ hδ0 hδ1).2.1 x ⟨hx1, hx2.le⟩ hx2

theorem resetDensity1_apex_pos {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < resetDensity1 p_D ℓ κ δ (δ * ℓ) := by
  rw [resetDensity_apex hℓ.ne' hκ.ne' hδ0.ne' (sub_pos.mpr hδ1).ne']
  exact resetDensity2_pos hp hℓ hκ hδ0 hδ1 le_rfl (mul_lt_of_lt_one_left hℓ hδ1)

/-- Strict positivity $\tilde{P}_R(\tilde{x}) > 0$ on $(0, \ell)$. -/
theorem resetDensity_pos {p_D ℓ κ δ x : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ Set.Ioo 0 ℓ) : 0 < resetDensity p_D ℓ κ δ x := by
  rw [resetDensity_apply]
  split_ifs with hlt
  · exact resetDensity1_pos hp hℓ hκ hδ0 hδ1 ⟨hx.1, hlt⟩
  · exact resetDensity2_pos hp hℓ hκ hδ0 hδ1 (not_lt.mp hlt) hx.2

theorem resetDensity_nonneg {p_D ℓ κ δ x : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ Set.Icc 0 ℓ) : 0 ≤ resetDensity p_D ℓ κ δ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [resetDensity_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mul_pos hδ0 hℓ))),
      resetDensity1_zero]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxℓ
    · rw [resetDensity_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr
        (mul_le_of_le_one_left hℓ.le hδ1.le)) h)),
        resetDensity2_length hℓ.ne' (sub_pos.mpr hδ1).ne']
    · exact (resetDensity_pos hp hℓ hκ hδ0 hδ1 ⟨hx0, hxℓ⟩).le

theorem resetDensity1Deriv_zero_pos {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < resetDensity1Deriv p_D ℓ κ δ 0 :=
  (resetDensity_ode_package hp hℓ hκ hδ0 hδ1).2.2.1

theorem resetDensity2Deriv_length_neg {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    resetDensity2Deriv p_D ℓ κ δ ℓ < 0 :=
  (resetDensity_ode_package hp hℓ hκ hδ0 hδ1).2.2.2

/-- Boundary flux sign $\tilde{J}_R^{[1]}(0^+) < 0$ (`main.tex:240`). -/
theorem resetCurrent1_zero_neg {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    resetCurrent1 p_D ℓ κ δ 0 < 0 := by
  rw [resetCurrent1_def, resetDensity1_zero]
  linarith [resetDensity1Deriv_zero_pos hp hℓ hκ hδ0 hδ1]

/-- Boundary flux sign $\tilde{J}_R^{[2]}(\ell^-) > 0$ (`main.tex:240`). -/
theorem resetCurrent2_length_pos {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < resetCurrent2 p_D ℓ κ δ ℓ := by
  rw [resetCurrent2_def, resetDensity2_length hℓ.ne' (sub_pos.mpr hδ1).ne']
  linarith [resetDensity2Deriv_length_neg hp hℓ hκ hδ0 hδ1]

/-- Both terms $-\partial_{\tilde{x}}\tilde{P}_R^{[1]}$ and
$-\tilde{V}'^{[1]}\tilde{P}_R^{[1]}$ of $\tilde{J}_R^{[1]}$ are negative near $0^+$
(`main.tex:240`). -/
theorem resetCurrent1_nhdsWithin_zero {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      -resetDensity1Deriv p_D ℓ κ δ x < 0 ∧
        -dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ x < 0 ∧
        resetCurrent1 p_D ℓ κ δ x < 0 := by
  have hderiv : ∀ᶠ x in 𝓝[>] (0 : ℝ), -resetDensity1Deriv p_D ℓ κ δ x < 0 :=
    nhdsWithin_le_nhds ((continuous_resetDensity1Deriv p_D ℓ κ δ).neg.continuousAt.eventually
      (Iio_mem_nhds (neg_lt_zero.mpr (resetDensity1Deriv_zero_pos hp hℓ hκ hδ0 hδ1))))
  filter_upwards [hderiv, Ioo_mem_nhdsGT (mul_pos hδ0 hℓ)] with x hx_d hx_i
  have hdrift : -dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ x < 0 := by
    have h := mul_pos (dimlessGrad1_pos hℓ hκ hδ0) (resetDensity1_pos hp hℓ hκ hδ0 hδ1 hx_i)
    linarith
  refine ⟨hx_d, hdrift, ?_⟩
  rw [resetCurrent1_def]; linarith

/-- Both terms $-\partial_{\tilde{x}}\tilde{P}_R^{[2]}$ and
$-\tilde{V}'^{[2]}\tilde{P}_R^{[2]}$ of $\tilde{J}_R^{[2]}$ are positive near $\ell^-$
(`main.tex:240`). -/
theorem resetCurrent2_nhdsWithin_length {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ x in 𝓝[<] ℓ,
      0 < -resetDensity2Deriv p_D ℓ κ δ x ∧
        0 < -dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ x ∧
        0 < resetCurrent2 p_D ℓ κ δ x := by
  have hderiv : ∀ᶠ x in 𝓝[<] ℓ, 0 < -resetDensity2Deriv p_D ℓ κ δ x :=
    nhdsWithin_le_nhds ((continuous_resetDensity2Deriv p_D ℓ κ δ).neg.continuousAt.eventually
      (Ioi_mem_nhds (neg_pos.mpr (resetDensity2Deriv_length_neg hp hℓ hκ hδ0 hδ1))))
  filter_upwards [hderiv, Ioo_mem_nhdsLT (mul_lt_of_lt_one_left hℓ hδ1)] with x hx_d hx_i
  have hp2 := resetDensity2_pos hp hℓ hκ hδ0 hδ1 hx_i.1.le hx_i.2
  have hdrift : 0 < -dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ x :=
    mul_pos (neg_pos.mpr (dimlessGrad2_neg hℓ hκ hδ1)) hp2
  refine ⟨hx_d, hdrift, ?_⟩
  rw [resetCurrent2_def]; linarith

/-! ### Reset-phase probabilities, closed forms, and normalization -/

/-- Region-1 resetting-phase probability $p_R^{[1]} = \int_0^{\delta\ell} \tilde{P}_R^{[1]}$
(`eq:ProbabilityResettingPhase_Region1`). -/
noncomputable def resetProb1 (p_D ℓ κ δ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x

theorem resetProb1_def (p_D ℓ κ δ : ℝ) :
    resetProb1 p_D ℓ κ δ = ∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x := by rfl

/-- Region-2 resetting-phase probability $p_R^{[2]} = \int_{\delta\ell}^\ell \tilde{P}_R^{[2]}$
(`eq:ProbabilityResettingPhase_Region2`). -/
noncomputable def resetProb2 (p_D ℓ κ δ : ℝ) : ℝ :=
  ∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x

theorem resetProb2_def (p_D ℓ κ δ : ℝ) :
    resetProb2 p_D ℓ κ δ = ∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x := by rfl

/-- Total resetting-phase probability $p_R = p_R^{[1]} + p_R^{[2]}$. -/
noncomputable def resetProb (p_D ℓ κ δ : ℝ) : ℝ :=
  resetProb1 p_D ℓ κ δ + resetProb2 p_D ℓ κ δ

theorem resetProb_def (p_D ℓ κ δ : ℝ) :
    resetProb p_D ℓ κ δ = resetProb1 p_D ℓ κ δ + resetProb2 p_D ℓ κ δ := by rfl

theorem resetProb1_mul_left (c p_D ℓ κ δ : ℝ) :
    resetProb1 (c * p_D) ℓ κ δ = c * resetProb1 p_D ℓ κ δ := by
  rw [resetProb1_def, resetProb1_def,
    show (fun x ↦ resetDensity1 (c * p_D) ℓ κ δ x) = fun x ↦ c * resetDensity1 p_D ℓ κ δ x from
      funext (fun x ↦ resetDensity1_mul_left c p_D ℓ κ δ x),
    intervalIntegral.integral_const_mul]

theorem resetProb2_mul_left (c p_D ℓ κ δ : ℝ) :
    resetProb2 (c * p_D) ℓ κ δ = c * resetProb2 p_D ℓ κ δ := by
  rw [resetProb2_def, resetProb2_def,
    show (fun x ↦ resetDensity2 (c * p_D) ℓ κ δ x) = fun x ↦ c * resetDensity2 p_D ℓ κ δ x from
      funext (fun x ↦ resetDensity2_mul_left c p_D ℓ κ δ x),
    intervalIntegral.integral_const_mul]

theorem resetProb_mul_left (c p_D ℓ κ δ : ℝ) :
    resetProb (c * p_D) ℓ κ δ = c * resetProb p_D ℓ κ δ := by
  rw [resetProb_def, resetProb1_mul_left, resetProb2_mul_left, resetProb_def]; ring

theorem resetProb_eq_integral_resetDensity {p_D ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    resetProb p_D ℓ κ δ = ∫ x in (0 : ℝ)..ℓ, resetDensity p_D ℓ κ δ x := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have h1 : ∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x =
      ∫ x in (0 : ℝ)..(δ * ℓ), resetDensity p_D ℓ κ δ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (mul_pos hδ0 hℓ).le] at hx
    rw [resetDensity_apply]
    split_ifs with hlt
    · rfl
    · rw [le_antisymm hx.2 (not_lt.mp hlt), resetDensity_apex hℓ.ne' hκ.ne' hδ0.ne' h1δ]
  have h2 : ∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x =
      ∫ x in (δ * ℓ)..ℓ, resetDensity p_D ℓ κ δ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (mul_le_of_le_one_left hℓ.le hδ1.le)] at hx
    rw [resetDensity_apply]
    split_ifs with hlt
    · exact False.elim ((not_lt.mpr hx.1) hlt)
    · rfl
  have hc := continuousOn_resetDensity (p_D := p_D) hℓ hκ hδ0 hδ1
  have hint1 : IntervalIntegrable (resetDensity p_D ℓ κ δ) volume 0 (δ * ℓ) :=
    (hc.mono (Set.Icc_subset_Icc_right (mul_le_of_le_one_left hℓ.le
      hδ1.le))).intervalIntegrable_of_Icc (mul_pos hδ0 hℓ).le
  have hint2 : IntervalIntegrable (resetDensity p_D ℓ κ δ) volume (δ * ℓ) ℓ :=
    (hc.mono (Set.Icc_subset_Icc_left (mul_pos hδ0 hℓ).le)).intervalIntegrable_of_Icc
      (mul_le_of_le_one_left hℓ.le hδ1.le)
  rw [resetProb_def, resetProb1_def, resetProb2_def, h1, h2]
  exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2

theorem resetProb1_pos {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < resetProb1 p_D ℓ κ δ := by
  rw [resetProb1_def]
  refine intervalIntegral.integral_pos (mul_pos hδ0 hℓ)
    (continuous_resetDensity1 p_D ℓ κ δ).continuousOn (fun x hx ↦ ?_)
    ⟨δ * ℓ / 2, ⟨by linarith [mul_pos hδ0 hℓ], by linarith [mul_pos hδ0 hℓ]⟩,
      resetDensity1_pos hp hℓ hκ hδ0 hδ1 ⟨by linarith [mul_pos hδ0 hℓ],
        by linarith [mul_pos hδ0 hℓ]⟩⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · exact (resetDensity1_apex_pos hp hℓ hκ hδ0 hδ1).le
  · exact (resetDensity1_pos hp hℓ hκ hδ0 hδ1 ⟨hx.1, hx1⟩).le

theorem resetProb2_pos {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < resetProb2 p_D ℓ κ δ := by
  rw [resetProb2_def]
  have hm : δ * ℓ < ℓ := mul_lt_of_lt_one_left hℓ hδ1
  refine intervalIntegral.integral_pos hm
    (continuous_resetDensity2 p_D ℓ κ δ).continuousOn (fun x hx ↦ ?_)
    ⟨(δ * ℓ + ℓ) / 2, ⟨by linarith, by linarith⟩,
      resetDensity2_pos hp hℓ hκ hδ0 hδ1 (by linarith) (by linarith)⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hx2
  · rw [resetDensity2_length hℓ.ne' (sub_pos.mpr hδ1).ne']
  · exact (resetDensity2_pos hp hℓ hκ hδ0 hδ1 hx.1.le hx2).le

theorem resetProb_pos {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < resetProb p_D ℓ κ δ := by
  rw [resetProb_def]
  exact add_pos (resetProb1_pos hp hℓ hκ hδ0 hδ1) (resetProb2_pos hp hℓ hκ hδ0 hδ1)

/-- Closed-form integral of `resetParticular1` over `[0, δℓ]`. -/
noncomputable def resetParticular1Integral (p_D ℓ κ δ : ℝ) : ℝ :=
  if lambda1Minus ℓ κ δ = 0 then
    (p_D / 2) * ((4 * Real.exp ℓ - 2 * (2 + δ * ℓ) * Real.exp ((1 - δ) * ℓ) -
      (Real.exp (δ * ℓ) - 1)) / (2 * (Real.exp ℓ - 1)))
  else
    (p_D / 2) * (δ * ℓ / (Real.exp ℓ - 1)) *
      ((Real.exp ℓ - Real.exp ((1 - δ) * ℓ)) / lambda1Minus ℓ κ δ -
        (Real.exp (δ * ℓ) - 1) / lambda1Plus ℓ κ δ)

theorem resetParticular1Integral_def (p_D ℓ κ δ : ℝ) :
    resetParticular1Integral p_D ℓ κ δ =
      if lambda1Minus ℓ κ δ = 0 then
        (p_D / 2) * ((4 * Real.exp ℓ - 2 * (2 + δ * ℓ) * Real.exp ((1 - δ) * ℓ) -
          (Real.exp (δ * ℓ) - 1)) / (2 * (Real.exp ℓ - 1)))
      else
        (p_D / 2) * (δ * ℓ / (Real.exp ℓ - 1)) *
          ((Real.exp ℓ - Real.exp ((1 - δ) * ℓ)) / lambda1Minus ℓ κ δ -
            (Real.exp (δ * ℓ) - 1) / lambda1Plus ℓ κ δ) := by rfl

/-- Closed-form integral of `resetParticular2` over `[δℓ, ℓ]`. -/
noncomputable def resetParticular2Integral (p_D ℓ κ δ : ℝ) : ℝ :=
  if lambda2Minus ℓ κ δ = 0 then
    (p_D / 2) * ((2 * Real.exp ℓ * (2 - ℓ) + 1 -
      2 * Real.exp (δ * ℓ) * (2 - δ * ℓ) - Real.exp ((1 - δ) * ℓ)) /
      (2 * (Real.exp ℓ - 1)))
  else
    (p_D / 2) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
      ((Real.exp ℓ - Real.exp (δ * ℓ)) / lambda2Minus ℓ κ δ -
        (Real.exp ((1 - δ) * ℓ) - 1) / lambda2Plus ℓ κ δ)

theorem resetParticular2Integral_def (p_D ℓ κ δ : ℝ) :
    resetParticular2Integral p_D ℓ κ δ =
      if lambda2Minus ℓ κ δ = 0 then
        (p_D / 2) * ((2 * Real.exp ℓ * (2 - ℓ) + 1 -
          2 * Real.exp (δ * ℓ) * (2 - δ * ℓ) - Real.exp ((1 - δ) * ℓ)) /
          (2 * (Real.exp ℓ - 1)))
      else
        (p_D / 2) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
          ((Real.exp ℓ - Real.exp (δ * ℓ)) / lambda2Minus ℓ κ δ -
            (Real.exp ((1 - δ) * ℓ) - 1) / lambda2Plus ℓ κ δ) := by rfl

private lemma hasDerivAt_exp_sub_left (ℓ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (ℓ - t)) (-Real.exp (ℓ - x)) x :=
  (((hasDerivAt_id x).const_sub ℓ).exp).congr_deriv (by simp)

private lemma hasDerivAt_exp_mul_left (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
  simpa using ((hasDerivAt_id x).const_mul c).exp

theorem integral_resetParticular1 (p_D ℓ κ δ : ℝ) :
    ∫ x in (0 : ℝ)..(δ * ℓ), resetParticular1 p_D ℓ κ δ x =
      resetParticular1Integral p_D ℓ κ δ := by
  by_cases h1 : lambda1Minus ℓ κ δ = 0
  · rw [resetParticular1Integral_def, ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h1))]
    let F : ℝ → ℝ := fun t ↦
      (p_D / 2) * ((-2 * Real.exp (ℓ - t) * (2 + t) - Real.exp t) / (2 * (Real.exp ℓ - 1)))
    have hF : ∀ x ∈ Set.uIcc 0 (δ * ℓ),
        HasDerivAt F (resetParticular1 p_D ℓ κ δ x) x := fun x _ ↦ by
      rw [resetParticular1_eq_edge h1, resetParticular1Edge_def]
      have h2x : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 2
      have hnum := (((hasDerivAt_exp_sub_left ℓ x).const_mul (-2)).mul h2x).fun_sub
        (Real.hasDerivAt_exp x)
      exact ((hnum.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_resetParticular1 p_D ℓ κ δ).intervalIntegrable _ _)]
    dsimp only [F]; rw [sub_zero, Real.exp_zero, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]; ring
  · rw [resetParticular1Integral_def, ite_eq_right_iff.mpr (fun heq ↦ False.elim (h1 heq))]
    let F : ℝ → ℝ := fun t ↦
      (p_D / 2) * (δ * ℓ / (Real.exp ℓ - 1)) *
        (-Real.exp (ℓ - t) / lambda1Minus ℓ κ δ - Real.exp t / lambda1Plus ℓ κ δ)
    have hF : ∀ x ∈ Set.uIcc 0 (δ * ℓ),
        HasDerivAt F (resetParticular1 p_D ℓ κ δ x) x := fun x _ ↦ by
      rw [resetParticular1_eq_gen h1, resetParticular1Gen_def]
      exact ((((hasDerivAt_exp_sub_left ℓ x).neg.div_const (lambda1Minus ℓ κ δ)).fun_sub
        ((Real.hasDerivAt_exp x).div_const (lambda1Plus ℓ κ δ))).const_mul
          ((p_D / 2) * (δ * ℓ / (Real.exp ℓ - 1)))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_resetParticular1 p_D ℓ κ δ).intervalIntegrable _ _)]
    dsimp only [F]; rw [sub_zero, Real.exp_zero, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]; ring

theorem integral_resetParticular2 (p_D ℓ κ δ : ℝ) :
    ∫ x in (δ * ℓ)..ℓ, resetParticular2 p_D ℓ κ δ x =
      resetParticular2Integral p_D ℓ κ δ := by
  by_cases h2 : lambda2Minus ℓ κ δ = 0
  · rw [resetParticular2Integral_def, ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h2))]
    let F : ℝ → ℝ := fun t ↦
      (p_D / 2) * ((2 * Real.exp t * (2 - t) + Real.exp (ℓ - t)) / (2 * (Real.exp ℓ - 1)))
    have hF : ∀ x ∈ Set.uIcc (δ * ℓ) ℓ,
        HasDerivAt F (resetParticular2 p_D ℓ κ δ x) x := fun x _ ↦ by
      rw [resetParticular2_eq_edge h2, resetParticular2Edge_def]
      have h2x : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 2
      have hnum := (((Real.hasDerivAt_exp x).const_mul 2).mul h2x).fun_add
        (hasDerivAt_exp_sub_left ℓ x)
      exact ((hnum.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_resetParticular2 p_D ℓ κ δ).intervalIntegrable _ _)]
    dsimp only [F]; rw [sub_self, Real.exp_zero, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]; ring
  · rw [resetParticular2Integral_def, ite_eq_right_iff.mpr (fun heq ↦ False.elim (h2 heq))]
    let F : ℝ → ℝ := fun t ↦
      (p_D / 2) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
        (Real.exp t / lambda2Minus ℓ κ δ + Real.exp (ℓ - t) / lambda2Plus ℓ κ δ)
    have hF : ∀ x ∈ Set.uIcc (δ * ℓ) ℓ,
        HasDerivAt F (resetParticular2 p_D ℓ κ δ x) x := fun x _ ↦ by
      rw [resetParticular2_eq_gen h2, resetParticular2Gen_def]
      exact ((((Real.hasDerivAt_exp x).div_const (lambda2Minus ℓ κ δ)).fun_add
        ((hasDerivAt_exp_sub_left ℓ x).div_const (lambda2Plus ℓ κ δ))).const_mul
          ((p_D / 2) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_resetParticular2 p_D ℓ κ δ).intervalIntegrable _ _)]
    dsimp only [F]; rw [sub_self, Real.exp_zero, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]; ring

/-- Closed-form integral-free expression for $p_R^{[1]}$. -/
theorem resetProb1_eq {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) :
    resetProb1 p_D ℓ κ δ =
      resetParticular1Integral p_D ℓ κ δ +
        resetConstA1 p_D ℓ κ δ * (δ * ℓ / κ) * (1 - Real.exp (-κ)) +
        resetConstB1 p_D ℓ κ δ * (δ * ℓ) := by
  have hg1 : dimlessGrad1 κ ℓ δ ≠ 0 := by
    rw [dimlessGrad1_def]; exact div_ne_zero hκ (mul_ne_zero hδ0 hℓ)
  have hcA : Continuous (fun x : ℝ ↦
      resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).rexp)
  have hcongr : ∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x =
      ∫ x in (0 : ℝ)..(δ * ℓ), (resetParticular1 p_D ℓ κ δ x +
        (resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x) +
          resetConstB1 p_D ℓ κ δ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [resetDensity1_def]; ring
  have hadd1 := intervalIntegral.integral_add (μ := volume)
    (f := fun x ↦ resetParticular1 p_D ℓ κ δ x)
    (g := fun x ↦ resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x) +
      resetConstB1 p_D ℓ κ δ)
    ((continuous_resetParticular1 p_D ℓ κ δ).intervalIntegrable (0 : ℝ) (δ * ℓ))
    ((hcA.add continuous_const).intervalIntegrable (0 : ℝ) (δ * ℓ))
  have hadd2 := intervalIntegral.integral_add (μ := volume)
    (f := fun x ↦ resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x))
    (g := fun _ ↦ resetConstB1 p_D ℓ κ δ)
    (hcA.intervalIntegrable (0 : ℝ) (δ * ℓ))
    (continuous_const.intervalIntegrable (0 : ℝ) (δ * ℓ))
  rw [resetProb1_def, hcongr, hadd1, integral_resetParticular1, hadd2]
  have hexp_int : ∫ x in (0 : ℝ)..(δ * ℓ),
      resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x) =
      resetConstA1 p_D ℓ κ δ * (δ * ℓ / κ) * (1 - Real.exp (-κ)) := by
    let F : ℝ → ℝ := fun t ↦
      -(resetConstA1 p_D ℓ κ δ / dimlessGrad1 κ ℓ δ) * Real.exp (-dimlessGrad1 κ ℓ δ * t)
    have hF : ∀ x ∈ Set.uIcc 0 (δ * ℓ), HasDerivAt F
        (resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x)) x := fun x _ ↦
      ((hasDerivAt_exp_mul_left (-dimlessGrad1 κ ℓ δ) x).const_mul
        (-(resetConstA1 p_D ℓ κ δ / dimlessGrad1 κ ℓ δ))).congr_deriv (by field_simp [hg1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcA.intervalIntegrable _ _)]
    dsimp only [F]
    rw [mul_zero, Real.exp_zero, show -dimlessGrad1 κ ℓ δ * (δ * ℓ) = -κ by
        rw [dimlessGrad1_def]; field_simp [hδ0, hℓ],
      div_eq_mul_inv, show (dimlessGrad1 κ ℓ δ)⁻¹ = δ * ℓ / κ by rw [dimlessGrad1_def, inv_div]]
    ring
  rw [hexp_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Closed-form integral-free expression for $p_R^{[2]}$. -/
theorem resetProb2_eq {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetProb2 p_D ℓ κ δ =
      resetParticular2Integral p_D ℓ κ δ +
        resetConstA2 p_D ℓ κ δ * ((1 - δ) * ℓ / κ) *
          (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) +
        resetConstB2 p_D ℓ κ δ * ((1 - δ) * ℓ) := by
  have hg2 : dimlessGrad2 κ ℓ δ ≠ 0 := by
    rw [dimlessGrad2_def]; exact div_ne_zero (neg_ne_zero.mpr hκ) (mul_ne_zero hδ1 hℓ)
  have hcA : Continuous (fun x : ℝ ↦
      resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).rexp)
  have hcongr : ∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x =
      ∫ x in (δ * ℓ)..ℓ, (resetParticular2 p_D ℓ κ δ x +
        (resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x) +
          resetConstB2 p_D ℓ κ δ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [resetDensity2_def]; ring
  have hadd1 := intervalIntegral.integral_add (μ := volume)
    (f := fun x ↦ resetParticular2 p_D ℓ κ δ x)
    (g := fun x ↦ resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x) +
      resetConstB2 p_D ℓ κ δ)
    ((continuous_resetParticular2 p_D ℓ κ δ).intervalIntegrable (δ * ℓ) ℓ)
    ((hcA.add continuous_const).intervalIntegrable (δ * ℓ) ℓ)
  have hadd2 := intervalIntegral.integral_add (μ := volume)
    (f := fun x ↦ resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x))
    (g := fun _ ↦ resetConstB2 p_D ℓ κ δ)
    (hcA.intervalIntegrable (δ * ℓ) ℓ) (continuous_const.intervalIntegrable (δ * ℓ) ℓ)
  rw [resetProb2_def, hcongr, hadd1, integral_resetParticular2, hadd2]
  have hexp_int : ∫ x in (δ * ℓ)..ℓ,
      resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x) =
      resetConstA2 p_D ℓ κ δ * ((1 - δ) * ℓ / κ) *
        (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) := by
    let F : ℝ → ℝ := fun t ↦
      -(resetConstA2 p_D ℓ κ δ / dimlessGrad2 κ ℓ δ) * Real.exp (-dimlessGrad2 κ ℓ δ * t)
    have hF : ∀ x ∈ Set.uIcc (δ * ℓ) ℓ, HasDerivAt F
        (resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x)) x := fun x _ ↦
      ((hasDerivAt_exp_mul_left (-dimlessGrad2 κ ℓ δ) x).const_mul
        (-(resetConstA2 p_D ℓ κ δ / dimlessGrad2 κ ℓ δ))).congr_deriv (by field_simp [hg2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcA.intervalIntegrable _ _)]
    dsimp only [F]
    rw [show -dimlessGrad2 κ ℓ δ * ℓ = κ / (1 - δ) by rw [dimlessGrad2_def]; field_simp [hδ1, hℓ],
      show -dimlessGrad2 κ ℓ δ * (δ * ℓ) = δ * κ / (1 - δ) by
        rw [dimlessGrad2_def]; field_simp [hδ1, hℓ],
      div_eq_mul_inv, show (dimlessGrad2 κ ℓ δ)⁻¹ = -((1 - δ) * ℓ / κ) by
        rw [dimlessGrad2_def, neg_div, inv_neg, inv_div]]
    ring
  rw [hexp_int, intervalIntegral.integral_const, smul_eq_mul, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]
  ring

/-- Normalized diffusion-phase probability $p_D = 1 / (1 + \tilde{p}_R(1))$ from
`eq:NormalisationCondition`. -/
noncomputable def normDiffProb (ℓ κ δ : ℝ) : ℝ :=
  1 / (1 + resetProb 1 ℓ κ δ)

theorem normDiffProb_def (ℓ κ δ : ℝ) :
    normDiffProb ℓ κ δ = 1 / (1 + resetProb 1 ℓ κ δ) := by rfl

theorem normDiffProb_mem_Ioo {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normDiffProb ℓ κ δ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr : 0 < resetProb 1 ℓ κ δ := resetProb_pos zero_lt_one hℓ hκ hδ0 hδ1
  rw [normDiffProb_def]
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem normalisation_iff {p_D ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    p_D + resetProb p_D ℓ κ δ = 1 ↔ p_D = normDiffProb ℓ κ δ := by
  have hr : 0 < resetProb 1 ℓ κ δ := resetProb_pos zero_lt_one hℓ hκ hδ0 hδ1
  have hden : 1 + resetProb 1 ℓ κ δ ≠ 0 := by linarith
  have hlin : resetProb p_D ℓ κ δ = p_D * resetProb 1 ℓ κ δ := by
    have := resetProb_mul_left p_D 1 ℓ κ δ
    rwa [mul_one] at this
  rw [hlin, normDiffProb_def]
  constructor
  · intro hsum
    have hmul : p_D * (1 + resetProb 1 ℓ κ δ) = 1 := by linarith
    exact (eq_one_div_of_mul_eq_one_left hmul)
  · intro hp
    rw [hp]
    field_simp [hden]

/-- Normalized diffusion-phase steady-state density. -/
noncomputable def normDiffDensity (ℓ κ δ x : ℝ) : ℝ := diffDensity (normDiffProb ℓ κ δ) ℓ x

theorem normDiffDensity_def (ℓ κ δ x : ℝ) :
    normDiffDensity ℓ κ δ x = diffDensity (normDiffProb ℓ κ δ) ℓ x := by rfl

/-- Normalized resetting-phase steady-state density. -/
noncomputable def normResetDensity (ℓ κ δ x : ℝ) : ℝ := resetDensity (normDiffProb ℓ κ δ) ℓ κ δ x

theorem normResetDensity_def (ℓ κ δ x : ℝ) :
    normResetDensity ℓ κ δ x = resetDensity (normDiffProb ℓ κ δ) ℓ κ δ x := by rfl

/-- Normalized region-1 resetting-phase probability $p_R^{[1]}$. -/
noncomputable def normResetProb1 (ℓ κ δ : ℝ) : ℝ := resetProb1 (normDiffProb ℓ κ δ) ℓ κ δ

theorem normResetProb1_def (ℓ κ δ : ℝ) :
    normResetProb1 ℓ κ δ = resetProb1 (normDiffProb ℓ κ δ) ℓ κ δ := by rfl

/-- Normalized region-2 resetting-phase probability $p_R^{[2]}$. -/
noncomputable def normResetProb2 (ℓ κ δ : ℝ) : ℝ := resetProb2 (normDiffProb ℓ κ δ) ℓ κ δ

theorem normResetProb2_def (ℓ κ δ : ℝ) :
    normResetProb2 ℓ κ δ = resetProb2 (normDiffProb ℓ κ δ) ℓ κ δ := by rfl

/-- Normalized total resetting-phase probability $p_R = p_R^{[1]} + p_R^{[2]}$. -/
noncomputable def normResetProb (ℓ κ δ : ℝ) : ℝ := resetProb (normDiffProb ℓ κ δ) ℓ κ δ

theorem normResetProb_def (ℓ κ δ : ℝ) :
    normResetProb ℓ κ δ = resetProb (normDiffProb ℓ κ δ) ℓ κ δ := by rfl

theorem normDiffProb_add_normResetProb {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normDiffProb ℓ κ δ + normResetProb ℓ κ δ = 1 := by
  rw [normResetProb_def]; exact (normalisation_iff hℓ hκ hδ0 hδ1).mpr rfl

theorem normResetProb_mem_Ioo {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normResetProb ℓ κ δ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp := normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1
  have hsum := normDiffProb_add_normResetProb hℓ hκ hδ0 hδ1
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- Normalized diffusion-phase current $\tilde{J}_D(\tilde{x})$ at stationary $p_D$. -/
noncomputable def normDiffCurrent (ℓ κ δ x : ℝ) : ℝ :=
  diffCurrent (normDiffProb ℓ κ δ) ℓ x

theorem normDiffCurrent_def (ℓ κ δ x : ℝ) :
    normDiffCurrent ℓ κ δ x = diffCurrent (normDiffProb ℓ κ δ) ℓ x := by rfl

/-- Normalized resetting-phase current $\tilde{J}_R(\tilde{x})$ at stationary $p_D$. -/
noncomputable def normResetCurrent (ℓ κ δ x : ℝ) : ℝ :=
  resetCurrent (normDiffProb ℓ κ δ) ℓ κ δ x

theorem normResetCurrent_def (ℓ κ δ x : ℝ) :
    normResetCurrent ℓ κ δ x = resetCurrent (normDiffProb ℓ κ δ) ℓ κ δ x := by rfl

/-- Normalized steady-state net current $\tilde{J} = -(\kappa/\ell)\Delta B(p_D)$. -/
noncomputable def normNetCurrent (ℓ κ δ : ℝ) : ℝ :=
  -(κ / ℓ) * resetDeltaB (normDiffProb ℓ κ δ) ℓ κ δ

theorem normNetCurrent_def (ℓ κ δ : ℝ) :
    normNetCurrent ℓ κ δ = -(κ / ℓ) * resetDeltaB (normDiffProb ℓ κ δ) ℓ κ δ := by rfl

theorem normDiffCurrent_add_normResetCurrent {ℓ κ δ x : ℝ}
    (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    normDiffCurrent ℓ κ δ x + normResetCurrent ℓ κ δ x = normNetCurrent ℓ κ δ :=
  diffCurrent_add_resetCurrent hℓ hδ0 hδ1

/-! ### Reflection symmetry $\delta \mapsto 1 - \delta$, $\tilde{x} \mapsto \ell - \tilde{x}$ -/

theorem lambda1Plus_reflect (ℓ κ δ : ℝ) :
    lambda1Plus ℓ κ (1 - δ) = lambda2Plus ℓ κ δ := by
  rw [lambda1Plus_def, lambda2Plus_def]

theorem lambda1Minus_reflect (ℓ κ δ : ℝ) :
    lambda1Minus ℓ κ (1 - δ) = lambda2Minus ℓ κ δ := by
  rw [lambda1Minus_def, lambda2Minus_def]

theorem lambda2Plus_reflect (ℓ κ δ : ℝ) :
    lambda2Plus ℓ κ (1 - δ) = lambda1Plus ℓ κ δ := by
  rw [lambda2Plus_def, lambda1Plus_def]; ring

theorem lambda2Minus_reflect (ℓ κ δ : ℝ) :
    lambda2Minus ℓ κ (1 - δ) = lambda1Minus ℓ κ δ := by
  rw [lambda2Minus_def, lambda1Minus_def]; ring

theorem dimlessGrad1_reflect (κ ℓ δ : ℝ) :
    dimlessGrad1 κ ℓ (1 - δ) = -dimlessGrad2 κ ℓ δ := by
  rw [dimlessGrad1_def, dimlessGrad2_def]; ring

theorem dimlessGrad2_reflect (κ ℓ δ : ℝ) :
    dimlessGrad2 κ ℓ (1 - δ) = -dimlessGrad1 κ ℓ δ := by
  rw [dimlessGrad2_def, dimlessGrad1_def]; ring_nf

theorem resetParticular2_reflect_gen {p_D ℓ κ δ x : ℝ} (h1 : lambda1Minus ℓ κ δ ≠ 0) :
    resetParticular2 p_D ℓ κ (1 - δ) (ℓ - x) = resetParticular1 p_D ℓ κ δ x := by
  have h2 : lambda2Minus ℓ κ (1 - δ) ≠ 0 := by rwa [lambda2Minus_reflect]
  rw [resetParticular2_eq_gen h2, resetParticular1_eq_gen h1,
    resetParticular2Gen_def, resetParticular1Gen_def, lambda2Minus_reflect, lambda2Plus_reflect]
  rw [show (1 - (1 - δ) : ℝ) = δ by ring, show ℓ - (ℓ - x) = x by ring]

theorem resetParticular1_reflect_gen {p_D ℓ κ δ x : ℝ} (h2 : lambda2Minus ℓ κ δ ≠ 0) :
    resetParticular1 p_D ℓ κ (1 - δ) (ℓ - x) = resetParticular2 p_D ℓ κ δ x := by
  have h := resetParticular2_reflect_gen (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := 1 - δ) (x := ℓ - x)
    (by rwa [lambda1Minus_reflect])
  rw [show (1 - (1 - δ) : ℝ) = δ by ring, show ℓ - (ℓ - x) = x by ring] at h
  exact h.symm

private lemma resetParticular2_reflect_edge {p_D ℓ κ δ x : ℝ} (h1 : lambda1Minus ℓ κ δ = 0) :
    resetParticular2 p_D ℓ κ (1 - δ) (ℓ - x) =
      resetParticular1 p_D ℓ κ δ x - ((p_D / 2) * ℓ / (Real.exp ℓ - 1)) * Real.exp (ℓ - x) := by
  have h2 : lambda2Minus ℓ κ (1 - δ) = 0 := by rwa [lambda2Minus_reflect]
  rw [resetParticular2_eq_edge h2, resetParticular1_eq_edge h1,
    resetParticular2Edge_def, resetParticular1Edge_def, show ℓ - (ℓ - x) = x by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma resetParticular1_reflect_edge {p_D ℓ κ δ x : ℝ} (h2 : lambda2Minus ℓ κ δ = 0) :
    resetParticular1 p_D ℓ κ (1 - δ) (ℓ - x) =
      resetParticular2 p_D ℓ κ δ x + ((p_D / 2) * ℓ / (Real.exp ℓ - 1)) * Real.exp x := by
  have h1 : lambda1Minus ℓ κ (1 - δ) = 0 := by rwa [lambda1Minus_reflect]
  rw [resetParticular1_eq_edge h1, resetParticular2_eq_edge h2,
    resetParticular1Edge_def, resetParticular2Edge_def, show ℓ - (ℓ - x) = x by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem resetDeltaB_reflect (p_D ℓ κ δ : ℝ) :
    resetDeltaB p_D ℓ κ (1 - δ) = -resetDeltaB p_D ℓ κ δ := by
  rw [resetDeltaB_def, resetDeltaB_def]
  let E : ℝ → ℝ := fun y ↦ ((p_D / 2) * ℓ / (Real.exp ℓ - 1)) * Real.exp y
  have h1p0 : resetParticular1 p_D ℓ κ (1 - δ) 0 - resetParticular2 p_D ℓ κ δ ℓ =
      if lambda2Minus ℓ κ δ = 0 then E ℓ else 0 := by
    by_cases h2 : lambda2Minus ℓ κ δ = 0
    · have h := resetParticular1_reflect_edge (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := δ) (x := ℓ) h2
      rw [sub_self] at h
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h2)), h]; ring
    · have h := resetParticular1_reflect_gen (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := δ) (x := ℓ) h2
      rw [sub_self] at h
      rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h2 heq)), h]; ring
  have h2pL : resetParticular2 p_D ℓ κ (1 - δ) ℓ - resetParticular1 p_D ℓ κ δ 0 =
      if lambda1Minus ℓ κ δ = 0 then -E ℓ else 0 := by
    by_cases h1 : lambda1Minus ℓ κ δ = 0
    · have h := resetParticular2_reflect_edge (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := δ) (x := 0) h1
      rw [sub_zero] at h
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h1)), h]; ring
    · have h := resetParticular2_reflect_gen (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := δ) (x := 0) h1
      rw [sub_zero] at h
      rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h1 heq)), h]; ring
  have h1pa : resetParticular1 p_D ℓ κ (1 - δ) ((1 - δ) * ℓ) - resetParticular2 p_D ℓ κ δ (δ * ℓ) =
      if lambda2Minus ℓ κ δ = 0 then E (δ * ℓ) else 0 := by
    have ha : (1 - δ) * ℓ = ℓ - δ * ℓ := by ring
    by_cases h2 : lambda2Minus ℓ κ δ = 0
    · rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h2)), ha,
        resetParticular1_reflect_edge h2]; ring
    · rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h2 heq)), ha,
        resetParticular1_reflect_gen h2]; ring
  have h2pa : resetParticular2 p_D ℓ κ (1 - δ) ((1 - δ) * ℓ) - resetParticular1 p_D ℓ κ δ (δ * ℓ) =
      if lambda1Minus ℓ κ δ = 0 then -E ((1 - δ) * ℓ) else 0 := by
    have ha : (1 - δ) * ℓ = ℓ - δ * ℓ := by ring
    by_cases h1 : lambda1Minus ℓ κ δ = 0
    · rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h1)), ha,
        resetParticular2_reflect_edge h1]; ring
    · rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h1 heq)), ha,
        resetParticular2_reflect_gen h1]; ring
  have h_e1 : Real.exp (-κ) * (if lambda1Minus ℓ κ δ = 0 then -E ℓ else 0) -
      (if lambda1Minus ℓ κ δ = 0 then -E ((1 - δ) * ℓ) else 0) = 0 := by
    by_cases h1 : lambda1Minus ℓ κ δ = 0
    · have hκ : κ = δ * ℓ := by rw [lambda1Minus_def] at h1; linarith
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h1)),
        ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h1)), hκ]
      have hexp : Real.exp (-(δ * ℓ)) * Real.exp ℓ = Real.exp ((1 - δ) * ℓ) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [E]; linear_combination ((p_D / 2) * ℓ / (Real.exp ℓ - 1)) * (-hexp)
    · rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h1 heq)),
        ite_eq_right_iff.mpr (fun heq ↦ False.elim (h1 heq))]; ring
  have h_e2 : Real.exp (-κ) * (if lambda2Minus ℓ κ δ = 0 then E ℓ else 0) -
      (if lambda2Minus ℓ κ δ = 0 then E (δ * ℓ) else 0) = 0 := by
    by_cases h2 : lambda2Minus ℓ κ δ = 0
    · have hκ : κ = (1 - δ) * ℓ := by rw [lambda2Minus_def] at h2; linarith
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h2)),
        ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h2)), hκ]
      have hexp : Real.exp (-((1 - δ) * ℓ)) * Real.exp ℓ = Real.exp (δ * ℓ) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [E]; linear_combination ((p_D / 2) * ℓ / (Real.exp ℓ - 1)) * hexp
    · rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h2 heq)),
        ite_eq_right_iff.mpr (fun heq ↦ False.elim (h2 heq))]; ring
  have hcomb : Real.exp (-κ) * (resetParticular1 p_D ℓ κ (1 - δ) 0 -
        resetParticular2 p_D ℓ κ (1 - δ) ℓ) -
      (resetParticular1 p_D ℓ κ (1 - δ) ((1 - δ) * ℓ) -
        resetParticular2 p_D ℓ κ (1 - δ) ((1 - δ) * ℓ)) =
      -(Real.exp (-κ) * (resetParticular1 p_D ℓ κ δ 0 - resetParticular2 p_D ℓ κ δ ℓ) -
        (resetParticular1 p_D ℓ κ δ (δ * ℓ) - resetParticular2 p_D ℓ κ δ (δ * ℓ))) := by
    linear_combination Real.exp (-κ) * (h1p0 - h2pL) - (h1pa - h2pa) + h_e2 - h_e1
  rw [hcomb, neg_div]

theorem resetConstB1_reflect (p_D ℓ κ δ : ℝ) :
    resetConstB1 p_D ℓ κ (1 - δ) = resetConstB2 p_D ℓ κ δ := by
  rw [resetConstB1_def, resetConstB2_def, resetDeltaB_reflect]; ring

theorem resetConstB2_reflect (p_D ℓ κ δ : ℝ) :
    resetConstB2 p_D ℓ κ (1 - δ) = resetConstB1 p_D ℓ κ δ := by
  rw [resetConstB2_def, resetConstB1_def, resetDeltaB_reflect]; ring

theorem resetDensity2_reflect {p_D ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) :
    resetDensity2 p_D ℓ κ (1 - δ) (ℓ - x) = resetDensity1 p_D ℓ κ δ x := by
  rw [resetDensity2_def, resetDensity1_def, resetConstA2_def, resetConstA1_def,
    resetConstB2_reflect, dimlessGrad2_reflect]
  have hexp_eq : -(-dimlessGrad1 κ ℓ δ) * (ℓ - x) =
      dimlessGrad1 κ ℓ δ * ℓ - dimlessGrad1 κ ℓ δ * x := by ring
  have hcl : dimlessGrad1 κ ℓ δ * ℓ = κ / δ := by rw [dimlessGrad1_def]; field_simp [hδ0, hℓ]
  have hprod : Real.exp (-κ / δ) * Real.exp (κ / δ - dimlessGrad1 κ ℓ δ * x) =
      Real.exp (-dimlessGrad1 κ ℓ δ * x) := by rw [← Real.exp_add]; congr 1; ring
  rw [show (1 - (1 - δ) : ℝ) = δ by ring, hexp_eq, hcl]
  by_cases h1 : lambda1Minus ℓ κ δ = 0
  · have hg1 : dimlessGrad1 κ ℓ δ = 1 := by
      have hκ : κ = δ * ℓ := by rw [lambda1Minus_def] at h1; linarith
      rw [dimlessGrad1_def, hκ]; field_simp [hδ0, hℓ]
    have hex_edge : Real.exp (-dimlessGrad1 κ ℓ δ * x) * Real.exp ℓ = Real.exp (ℓ - x) := by
      rw [hg1, ← Real.exp_add]; congr 1; ring
    have h2L := resetParticular2_reflect_edge (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := δ) (x := 0) h1
    rw [sub_zero] at h2L
    rw [resetParticular2_reflect_edge h1, h2L]
    linear_combination (-resetParticular1 p_D ℓ κ δ 0 - resetConstB1 p_D ℓ κ δ) * hprod +
      ((p_D / 2) * ℓ / (Real.exp ℓ - 1)) * (Real.exp ℓ * hprod + hex_edge)
  · have h2L := resetParticular2_reflect_gen (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := δ) (x := 0) h1
    rw [sub_zero] at h2L
    rw [resetParticular2_reflect_gen h1, h2L]
    linear_combination (-resetParticular1 p_D ℓ κ δ 0 - resetConstB1 p_D ℓ κ δ) * hprod

theorem resetDensity1_reflect {p_D ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetDensity1 p_D ℓ κ (1 - δ) (ℓ - x) = resetDensity2 p_D ℓ κ δ x := by
  have h := resetDensity2_reflect (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := 1 - δ) (x := ℓ - x) hℓ hδ1
  rw [show (1 - (1 - δ) : ℝ) = δ by ring, show ℓ - (ℓ - x) = x by ring] at h
  exact h.symm

/-- Reflection symmetry $\tilde{P}_R(1-\delta, \ell - \tilde{x}) = \tilde{P}_R(\delta, \tilde{x})$
including at the apex $\tilde{x} = \delta\ell$. -/
theorem resetDensity_reflect {p_D ℓ κ δ x : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetDensity p_D ℓ κ (1 - δ) (ℓ - x) = resetDensity p_D ℓ κ δ x := by
  rw [resetDensity_apply, resetDensity_apply]
  rcases lt_trichotomy x (δ * ℓ) with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((by linarith : ¬ ℓ - x < (1 - δ) * ℓ) h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    exact resetDensity2_reflect hℓ hδ0
  · have heq : ℓ - δ * ℓ = (1 - δ) * ℓ := by ring
    rw [heq, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h)), ← heq,
      resetDensity2_reflect hℓ hδ0, resetDensity_apex hℓ hκ hδ0 hδ1]
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith : ℓ - x < (1 - δ) * ℓ))),
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((by linarith : ¬ x < δ * ℓ) h))]
    exact resetDensity1_reflect hℓ hδ1

theorem resetProb1_reflect {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetProb1 p_D ℓ κ (1 - δ) = resetProb2 p_D ℓ κ δ := by
  rw [resetProb1_def, resetProb2_def]
  have hcov : ∫ x in (δ * ℓ)..ℓ, resetDensity1 p_D ℓ κ (1 - δ) (ℓ - x) =
      ∫ y in (0 : ℝ)..((1 - δ) * ℓ), resetDensity1 p_D ℓ κ (1 - δ) y := by
    rw [intervalIntegral.integral_comp_sub_left (fun y ↦ resetDensity1 p_D ℓ κ (1 - δ) y) ℓ,
      sub_self, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring]
  rw [← hcov]
  exact intervalIntegral.integral_congr fun x _ ↦ resetDensity1_reflect hℓ hδ1

theorem resetProb2_reflect {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) :
    resetProb2 p_D ℓ κ (1 - δ) = resetProb1 p_D ℓ κ δ := by
  have h := resetProb1_reflect (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := 1 - δ) hℓ
    (by rw [show (1 - (1 - δ) : ℝ) = δ by ring]; exact hδ0)
  rw [show (1 - (1 - δ) : ℝ) = δ by ring] at h
  exact h.symm

theorem resetProb_reflect {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetProb p_D ℓ κ (1 - δ) = resetProb p_D ℓ κ δ := by
  rw [resetProb_def, resetProb_def, resetProb1_reflect hℓ hδ1, resetProb2_reflect hℓ hδ0]; ring

theorem normDiffProb_reflect {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    normDiffProb ℓ κ (1 - δ) = normDiffProb ℓ κ δ := by
  rw [normDiffProb_def, normDiffProb_def, resetProb_reflect hℓ hδ0 hδ1]

theorem normNetCurrent_reflect {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    normNetCurrent ℓ κ (1 - δ) = -normNetCurrent ℓ κ δ := by
  rw [normNetCurrent_def, normNetCurrent_def, normDiffProb_reflect hℓ hδ0 hδ1, resetDeltaB_reflect]
  ring

theorem resetProb1_half_eq {p_D ℓ κ : ℝ} (hℓ : ℓ ≠ 0) :
    resetProb1 p_D ℓ κ (1 / 2) = resetProb2 p_D ℓ κ (1 / 2) := by
  have h := resetProb1_reflect (p_D := p_D) (ℓ := ℓ) (κ := κ) (δ := 1 / 2) hℓ (by norm_num)
  norm_num at h; exact h

end

end Papers.arxiv_2405_10698

