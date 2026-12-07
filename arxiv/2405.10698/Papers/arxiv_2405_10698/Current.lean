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

public import Papers.arxiv_2405_10698.WeakFPAndModLinear

/-!
# Steady-State Net Current: Exact Formula, Symmetries, Sign, Bounds, and Drift Speed

This module formalizes the structural and quantitative properties of the steady-state net current
$\tilde{J}$ in Section IV (`Sec:Current`, `main.tex` lines 384–448) of `arXiv:2405.10698v2`:
1. Exact closed-form expression `eq:OverallCurrentFullExpression` (Eq. `(22)`).
2. Antisymmetry and spatial averages of $\tilde{J}_D$ and shifted $\tilde{J}_R - \tilde{J}$
   (`main.tex:402`).
3. Symmetry relation `eq:OverallCurrentSymmetryRelation` (Eq. `(23)`):
   $\tilde{J} = -\frac{1}{\ell} \int_0^\ell \tilde{V}' \tilde{P}_R =
   \frac{\kappa}{\ell^2}(\frac{p_R^{[2]}}{1 - \delta} - \frac{p_R^{[1]}}{\delta})$.
4. Exact integrating-factor integral representation of $\tilde{J}$, strict sign ($\tilde{J} > 0$
   for $\delta < 1/2$, $\tilde{J} = 0$ for $\delta = 1/2$, $\tilde{J} < 0$ for $\delta > 1/2$), and
   global bound $|\tilde{J}| < p_D / 2 < 1 / 2$ (and $|J| < r / 2$).
5. Dimensionful net current $J = r \tilde{J}$ and average drift speed
   $\langle \tilde{v} \rangle = \tilde{J} \ell$ (`eq:ParticleAverageSpeed`).

## Source correspondence

* Section IV (`Sec:Current`), Eqs. `eq:OverallCurrentFullExpression`,
  `eq:OverallCurrentSymmetryRelation`, `eq:ParticleAverageSpeed`, and text lines `384`–`448` of
  `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Closed-form net current formula `(22)` (`eq:OverallCurrentFullExpression`) -/

private lemma exp_sub_one_ne_of_pos {u : ℝ} (hu : 0 < u) : Real.exp u - 1 ≠ 0 :=
  sub_ne_zero.mpr (mt (Real.exp_eq_one_iff u).mp hu.ne')

private lemma one_sub_exp_neg_ne_of_pos {u : ℝ} (hu : 0 < u) : 1 - Real.exp (-u) ≠ 0 :=
  sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-u)).mp (neg_ne_zero.mpr hu.ne')))

/-- Exact closed-form net current expression `eq:OverallCurrentFullExpression` (Eq. `(22)`), valid
whenever $\lambda_-^{[1]} \neq 0$ and $\lambda_-^{[2]} \neq 0$. -/
theorem normNetCurrent_eq_explicit {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h1m : lambda1Minus ℓ κ δ ≠ 0) (h2m : lambda2Minus ℓ κ δ ≠ 0) :
    normNetCurrent ℓ κ δ =
      (normDiffProb ℓ κ δ / 2) *
        (κ ^ 2 / ((Real.exp ℓ - 1) * (1 - Real.exp κ) *
          lambda1Plus ℓ κ δ * lambda1Minus ℓ κ δ *
          lambda2Plus ℓ κ δ * lambda2Minus ℓ κ δ)) *
        (lambda1Minus ℓ κ δ * lambda2Plus ℓ κ δ * Real.exp (lambda1Plus ℓ κ δ) +
          (2 * δ - 1) * (lambda1Plus ℓ κ δ * lambda2Plus ℓ κ δ * Real.exp ℓ -
            lambda1Minus ℓ κ δ * lambda2Minus ℓ κ δ) -
          lambda1Plus ℓ κ δ * lambda2Minus ℓ κ δ * Real.exp (lambda2Plus ℓ κ δ)) := by
  have h1p : lambda1Plus ℓ κ δ ≠ 0 := (lambda1Plus_pos hℓ hκ hδ0).ne'
  have h2p : lambda2Plus ℓ κ δ ≠ 0 := (lambda2Plus_pos hℓ hκ hδ1).ne'
  have heℓ : Real.exp ℓ - 1 ≠ 0 := exp_sub_one_ne_of_pos hℓ
  have heκ1 : 1 - Real.exp κ ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff κ).mp hκ.ne'))
  have heκ_rel : 1 - Real.exp (-κ) = -(1 - Real.exp κ) * Real.exp (-κ) := by
    have hmul : Real.exp κ * Real.exp (-κ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have he1p : Real.exp κ * Real.exp (δ * ℓ) = Real.exp (lambda1Plus ℓ κ δ) := by
    rw [← Real.exp_add, lambda1Plus_def]
  have he2p : Real.exp κ * Real.exp ((1 - δ) * ℓ) = Real.exp (lambda2Plus ℓ κ δ) := by
    rw [← Real.exp_add, lambda2Plus_def]
  rw [normNetCurrent_def, resetDeltaB_def,
    resetParticular1_eq_gen h1m, resetParticular1_eq_gen h1m,
    resetParticular2_eq_gen h2m, resetParticular2_eq_gen h2m]
  simp only [resetParticular1Gen_def, resetParticular2Gen_def]
  rw [sub_zero, sub_self, Real.exp_zero, show ℓ - δ * ℓ = (1 - δ) * ℓ by ring, heκ_rel,
    ← he1p, ← he2p, Real.exp_neg]
  have hlam : lambda1Plus ℓ κ δ = κ + δ * ℓ ∧ lambda1Minus ℓ κ δ = κ - δ * ℓ ∧
      lambda2Plus ℓ κ δ = κ + (1 - δ) * ℓ ∧ lambda2Minus ℓ κ δ = κ - (1 - δ) * ℓ :=
    ⟨lambda1Plus_def _ _ _, lambda1Minus_def _ _ _, lambda2Plus_def _ _ _, lambda2Minus_def _ _ _⟩
  have hexκ : Real.exp κ ≠ 0 := Real.exp_ne_zero κ
  field_simp [hℓ.ne', hκ.ne', heℓ, heκ1, hexκ, h1p, h1m, h2p, h2m]
  rw [hlam.1, hlam.2.1, hlam.2.2.1, hlam.2.2.2]
  ring

/-! ### Current symmetries, spatial averages, and relation `(23)` -/

theorem normDiffCurrent_half (ℓ κ δ : ℝ) : normDiffCurrent ℓ κ δ (ℓ / 2) = 0 := by
  rw [normDiffCurrent_def, diffCurrent_half]

theorem normDiffCurrent_antisymm (ℓ κ δ x : ℝ) :
    normDiffCurrent ℓ κ δ x = -normDiffCurrent ℓ κ δ (ℓ - x) := by
  rw [normDiffCurrent_def, normDiffCurrent_def]; exact diffCurrent_antisymm _ _ _

theorem normDiffCurrent_antisymm_half (ℓ κ δ y : ℝ) :
    normDiffCurrent ℓ κ δ (ℓ / 2 + y) = -normDiffCurrent ℓ κ δ (ℓ / 2 - y) := by
  have h := normDiffCurrent_antisymm ℓ κ δ (ℓ / 2 + y)
  rwa [show ℓ - (ℓ / 2 + y) = ℓ / 2 - y by ring] at h

/-- Zero spatial integral of the diffusion-phase current (`main.tex:402`):
$\int_0^\ell \tilde{J}_D(\tilde{x})\,d\tilde{x} = 0$. -/
theorem integral_normDiffCurrent (ℓ κ δ : ℝ) :
    ∫ x in (0 : ℝ)..ℓ, normDiffCurrent ℓ κ δ x = 0 := by
  have hd : ∀ x ∈ Set.uIcc 0 ℓ,
      HasDerivAt (fun t ↦ -diffDensity (normDiffProb ℓ κ δ) ℓ t)
        (diffCurrent (normDiffProb ℓ κ δ) ℓ x) x := fun x _ ↦ by
    have h := (hasDerivAt_diffDensity (normDiffProb ℓ κ δ) ℓ x).neg
    convert h using 1; ring
  have hint : IntervalIntegrable (diffCurrent (normDiffProb ℓ κ δ) ℓ) volume 0 ℓ :=
    (continuous_diffCurrent (normDiffProb ℓ κ δ) ℓ).continuousOn.intervalIntegrable
  rw [show normDiffCurrent ℓ κ δ = diffCurrent (normDiffProb ℓ κ δ) ℓ from
      funext (normDiffCurrent_def ℓ κ δ),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, diffDensity_periodic,
    neg_sub_neg, sub_self]

/-- Shifted antisymmetry of the resetting current (`main.tex:402`):
$\tilde{J}_R(\tilde{x}) - \tilde{J} = -(\tilde{J}_R(\ell - \tilde{x}) - \tilde{J})$. -/
theorem normResetCurrent_antisymm {ℓ κ δ x : ℝ}
    (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    normResetCurrent ℓ κ δ x - normNetCurrent ℓ κ δ =
      -(normResetCurrent ℓ κ δ (ℓ - x) - normNetCurrent ℓ κ δ) := by
  have hx := normDiffCurrent_add_normResetCurrent (κ := κ) (x := x) hℓ hδ0 hδ1
  have hrx := normDiffCurrent_add_normResetCurrent (κ := κ) (x := ℓ - x) hℓ hδ0 hδ1
  have ha := normDiffCurrent_antisymm ℓ κ δ x
  linarith

theorem normResetCurrent_antisymm_half {ℓ κ δ y : ℝ}
    (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    normResetCurrent ℓ κ δ (ℓ / 2 + y) - normNetCurrent ℓ κ δ =
      -(normResetCurrent ℓ κ δ (ℓ / 2 - y) - normNetCurrent ℓ κ δ) := by
  have h := normResetCurrent_antisymm (κ := κ) (x := ℓ / 2 + y) hℓ hδ0 hδ1
  rwa [show ℓ - (ℓ / 2 + y) = ℓ / 2 - y by ring] at h

/-- Spatial average of the resetting current equals the net current (`main.tex:402`):
$\frac{1}{\ell} \int_0^\ell \tilde{J}_R(\tilde{x})\,d\tilde{x} = \tilde{J}$. -/
theorem integral_normResetCurrent {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, normResetCurrent ℓ κ δ x = normNetCurrent ℓ κ δ := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hcongr : (fun x ↦ normResetCurrent ℓ κ δ x) =
      fun x ↦ normNetCurrent ℓ κ δ - diffCurrent (normDiffProb ℓ κ δ) ℓ x := funext fun x ↦ by
    rw [← normDiffCurrent_def]
    linarith [normDiffCurrent_add_normResetCurrent (κ := κ) (x := x) hℓ.ne' hδ0.ne' h1δ]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ normNetCurrent ℓ κ δ) volume 0 ℓ :=
    intervalIntegrable_const
  have hint_d : IntervalIntegrable (diffCurrent (normDiffProb ℓ κ δ) ℓ) volume 0 ℓ :=
    (continuous_diffCurrent (normDiffProb ℓ κ δ) ℓ).continuousOn.intervalIntegrable
  have hd0 : ∫ x in (0 : ℝ)..ℓ, diffCurrent (normDiffProb ℓ κ δ) ℓ x = 0 := by
    rw [← funext (normDiffCurrent_def ℓ κ δ)]
    exact integral_normDiffCurrent ℓ κ δ
  rw [hcongr, intervalIntegral.integral_sub hint_c hint_d, hd0, sub_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hℓ.ne']

/-- Exact symmetry relation `eq:OverallCurrentSymmetryRelation` (Eq. `(23)`), second identity:
$\tilde{J} = \frac{\kappa}{\ell^2}\left(\frac{p_R^{[2]}}{1 - \delta} -
\frac{p_R^{[1]}}{\delta}\right)$. -/
theorem normNetCurrent_eq_prob_diff {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normNetCurrent ℓ κ δ =
      (κ / ℓ ^ 2) * (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb1 ℓ κ δ / δ) := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hm0 : 0 ≤ δ * ℓ := (mul_pos hδ0 hℓ).le
  have hmL : δ * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hδ1.le
  set p_D := normDiffProb ℓ κ δ
  have hI1 : ∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1Deriv p_D ℓ κ δ x =
      resetDensity1 p_D ℓ κ δ (δ * ℓ) - resetDensity1 p_D ℓ κ δ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_resetDensity1 hℓ hκ hδ0)
      ((continuous_resetDensity1Deriv p_D ℓ κ δ).intervalIntegrable 0 (δ * ℓ))
  have hI2 : ∫ x in (δ * ℓ)..ℓ, resetDensity2Deriv p_D ℓ κ δ x =
      resetDensity2 p_D ℓ κ δ ℓ - resetDensity2 p_D ℓ κ δ (δ * ℓ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_resetDensity2 hℓ hκ hδ1)
      ((continuous_resetDensity2Deriv p_D ℓ κ δ).intervalIntegrable (δ * ℓ) ℓ)
  have hJR1 : ∫ x in (0 : ℝ)..(δ * ℓ), resetCurrent1 p_D ℓ κ δ x =
      -resetDensity1 p_D ℓ κ δ (δ * ℓ) -
        dimlessGrad1 κ ℓ δ * normResetProb1 ℓ κ δ := by
    have hsplit : ∫ x in (0 : ℝ)..(δ * ℓ), resetCurrent1 p_D ℓ κ δ x =
        ∫ x in (0 : ℝ)..(δ * ℓ), (-resetDensity1Deriv p_D ℓ κ δ x -
          dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ x) := by
      simp_rw [resetCurrent1_def]
    have hf : IntervalIntegrable (fun x ↦ -resetDensity1Deriv p_D ℓ κ δ x) volume 0 (δ * ℓ) :=
      (continuous_resetDensity1Deriv p_D ℓ κ δ).neg.intervalIntegrable 0 (δ * ℓ)
    have hg : IntervalIntegrable (fun x ↦ dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ x)
        volume 0 (δ * ℓ) :=
      (continuous_const.mul (continuous_resetDensity1 p_D ℓ κ δ)).intervalIntegrable 0 (δ * ℓ)
    rw [hsplit, intervalIntegral.integral_sub hf hg,
      intervalIntegral.integral_neg, hI1, resetDensity1_zero, sub_zero,
      intervalIntegral.integral_const_mul, normResetProb1_def, resetProb1_def]
  have hJR2 : ∫ x in (δ * ℓ)..ℓ, resetCurrent2 p_D ℓ κ δ x =
      resetDensity2 p_D ℓ κ δ (δ * ℓ) -
        dimlessGrad2 κ ℓ δ * normResetProb2 ℓ κ δ := by
    have hsplit : ∫ x in (δ * ℓ)..ℓ, resetCurrent2 p_D ℓ κ δ x =
        ∫ x in (δ * ℓ)..ℓ, (-resetDensity2Deriv p_D ℓ κ δ x -
          dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ x) := by
      simp_rw [resetCurrent2_def]
    have hf : IntervalIntegrable (fun x ↦ -resetDensity2Deriv p_D ℓ κ δ x) volume (δ * ℓ) ℓ :=
      (continuous_resetDensity2Deriv p_D ℓ κ δ).neg.intervalIntegrable (δ * ℓ) ℓ
    have hg : IntervalIntegrable (fun x ↦ dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ x)
        volume (δ * ℓ) ℓ :=
      (continuous_const.mul (continuous_resetDensity2 p_D ℓ κ δ)).intervalIntegrable (δ * ℓ) ℓ
    rw [hsplit, intervalIntegral.integral_sub hf hg,
      intervalIntegral.integral_neg, hI2, resetDensity2_length hℓ.ne' h1δ, zero_sub, neg_neg,
      intervalIntegral.integral_const_mul, normResetProb2_def, resetProb2_def]
  have hint1 : IntervalIntegrable (normResetCurrent ℓ κ δ) volume 0 (δ * ℓ) := by
    refine ((continuous_resetCurrent1 p_D ℓ κ δ).intervalIntegrable 0 (δ * ℓ)).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le hm0] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [normResetCurrent_def, resetCurrent_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h)),
        resetCurrent_apex hℓ.ne' hδ0.ne' h1δ]
    · rw [normResetCurrent_def, resetCurrent_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
  have hint2 : IntervalIntegrable (normResetCurrent ℓ κ δ) volume (δ * ℓ) ℓ := by
    refine ((continuous_resetCurrent2 p_D ℓ κ δ).intervalIntegrable (δ * ℓ) ℓ).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le hmL] at hx
    rw [normResetCurrent_def, resetCurrent_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hx.1.le) h))]
  have heq1 : ∫ x in (0 : ℝ)..(δ * ℓ), normResetCurrent ℓ κ δ x =
      ∫ x in (0 : ℝ)..(δ * ℓ), resetCurrent1 p_D ℓ κ δ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hm0] at hx
    rw [normResetCurrent_def, resetCurrent_apply]
    split_ifs with hlt
    · rfl
    · rw [le_antisymm hx.2 (not_lt.mp hlt), resetCurrent_apex hℓ.ne' hδ0.ne' h1δ]
  have heq2 : ∫ x in (δ * ℓ)..ℓ, normResetCurrent ℓ κ δ x =
      ∫ x in (δ * ℓ)..ℓ, resetCurrent2 p_D ℓ κ δ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hmL] at hx
    rw [normResetCurrent_def, resetCurrent_apply]
    split_ifs with hlt
    · exact False.elim ((not_lt.mpr hx.1) hlt)
    · rfl
  rw [← integral_normResetCurrent hℓ hδ0 hδ1,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2, hJR1, hJR2,
    resetDensity_apex hℓ.ne' hκ.ne' hδ0.ne' h1δ, dimlessGrad1_def, dimlessGrad2_def]
  field_simp [hℓ.ne', hδ0.ne', h1δ]
  ring

/-- Exact symmetry relation `eq:OverallCurrentSymmetryRelation` (Eq. `(23)`), first identity:
$\tilde{J} = -\frac{1}{\ell} \int_0^\ell \tilde{V}'(\tilde{x}) \tilde{P}_R(\tilde{x})\,d\tilde{x}$.
-/
theorem normNetCurrent_eq_integral_grad {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normNetCurrent ℓ κ δ =
      -(1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, dimlessGrad κ ℓ δ x * normResetDensity ℓ κ δ x := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hm0 : 0 ≤ δ * ℓ := (mul_pos hδ0 hℓ).le
  have hmL : δ * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hδ1.le
  set p_D := normDiffProb ℓ κ δ
  have hae_ne : ∀ᵐ x ∂volume, x ≠ δ * ℓ :=
    ae_iff.mpr (by simp)
  have hae1_pt : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 (δ * ℓ) →
      dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ x =
        dimlessGrad κ ℓ δ x * normResetDensity ℓ κ δ x := by
    filter_upwards [hae_ne] with x hne hx
    rw [Set.uIoc_of_le hm0] at hx
    have hlt : x < δ * ℓ := lt_of_le_of_ne hx.2 hne
    dsimp only [p_D]
    simp only [dimlessGrad_apply, normResetDensity_def, resetDensity_apply, hlt, ↓reduceIte]
  have hae2_pt : ∀ᵐ x ∂volume, x ∈ Set.uIoc (δ * ℓ) ℓ →
      dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ x =
        dimlessGrad κ ℓ δ x * normResetDensity ℓ κ δ x := by
    filter_upwards with x hx
    rw [Set.uIoc_of_le hmL] at hx
    have hge : ¬ x < δ * ℓ := not_lt.mpr hx.1.le
    dsimp only [p_D]
    simp only [dimlessGrad_apply, normResetDensity_def, resetDensity_apply, hge, ↓reduceIte]
  have hint1 : IntervalIntegrable
      (fun x ↦ dimlessGrad κ ℓ δ x * normResetDensity ℓ κ δ x) volume 0 (δ * ℓ) :=
    ((continuous_const.mul (continuous_resetDensity1 p_D ℓ κ δ)).intervalIntegrable
      0 (δ * ℓ)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae1_pt)
  have hint2 : IntervalIntegrable
      (fun x ↦ dimlessGrad κ ℓ δ x * normResetDensity ℓ κ δ x) volume (δ * ℓ) ℓ :=
    ((continuous_const.mul (continuous_resetDensity2 p_D ℓ κ δ)).intervalIntegrable
      (δ * ℓ) ℓ).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae2_pt)
  have hI1 : ∫ x in (0 : ℝ)..(δ * ℓ), dimlessGrad κ ℓ δ x * normResetDensity ℓ κ δ x =
      dimlessGrad1 κ ℓ δ * normResetProb1 ℓ κ δ := by
    rw [← intervalIntegral.integral_congr_ae hae1_pt,
      intervalIntegral.integral_const_mul, normResetProb1_def, resetProb1_def]
  have hI2 : ∫ x in (δ * ℓ)..ℓ, dimlessGrad κ ℓ δ x * normResetDensity ℓ κ δ x =
      dimlessGrad2 κ ℓ δ * normResetProb2 ℓ κ δ := by
    rw [← intervalIntegral.integral_congr_ae hae2_pt,
      intervalIntegral.integral_const_mul, normResetProb2_def, resetProb2_def]
  rw [normNetCurrent_eq_prob_diff hℓ hκ hδ0 hδ1,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2,
    dimlessGrad1_def, dimlessGrad2_def]
  field_simp [hℓ.ne', hδ0.ne', h1δ]
  ring

theorem normNetCurrent_half {ℓ κ : ℝ} (hℓ : ℓ ≠ 0) :
    normNetCurrent ℓ κ (1 / 2) = 0 := by
  have h := normNetCurrent_reflect (ℓ := ℓ) (κ := κ) (δ := 1 / 2) hℓ (by norm_num) (by norm_num)
  norm_num at h
  linarith

theorem normResetCurrent_half_antisymm {ℓ κ x : ℝ} (hℓ : ℓ ≠ 0) :
    normResetCurrent ℓ κ (1 / 2) x = -normResetCurrent ℓ κ (1 / 2) (ℓ - x) := by
  have h := normResetCurrent_antisymm (ℓ := ℓ) (κ := κ) (δ := 1 / 2) (x := x)
    hℓ (by norm_num) (by norm_num)
  rw [normNetCurrent_half hℓ, sub_zero, sub_zero] at h
  exact h

/-! ### Integrating-factor representation, strict sign, and global bound `|J~| < 1 / 2` -/

/-- Integrating-factor kernel $H_{\ell,\delta}(t) = \delta\ell\sinh(\ell/2 - \delta\ell t) -
(1 - \delta)\ell\sinh(\ell/2 - (1 - \delta)\ell t)$ for $t \in [0, 1]$. -/
noncomputable def normNetCurrentKernel (ℓ δ t : ℝ) : ℝ :=
  δ * ℓ * Real.sinh (ℓ / 2 - δ * ℓ * t) -
    (1 - δ) * ℓ * Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t)

theorem normNetCurrentKernel_def (ℓ δ t : ℝ) :
    normNetCurrentKernel ℓ δ t =
      δ * ℓ * Real.sinh (ℓ / 2 - δ * ℓ * t) -
        (1 - δ) * ℓ * Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t) := by rfl

theorem continuous_normNetCurrentKernel (ℓ δ : ℝ) :
    Continuous (normNetCurrentKernel ℓ δ) := by
  rw [funext (normNetCurrentKernel_def ℓ δ)]
  continuity

theorem normNetCurrentKernel_reflect (ℓ δ t : ℝ) :
    normNetCurrentKernel ℓ (1 - δ) t = -normNetCurrentKernel ℓ δ t := by
  rw [normNetCurrentKernel_def, normNetCurrentKernel_def]
  have h1 : (1 - (1 - δ) : ℝ) = δ := by ring
  rw [h1]
  ring

theorem normNetCurrentKernel_one (ℓ δ : ℝ) :
    normNetCurrentKernel ℓ δ 1 = ℓ * Real.sinh ((1 - 2 * δ) * ℓ / 2) := by
  rw [normNetCurrentKernel_def, mul_one, mul_one]
  have h1 : ℓ / 2 - δ * ℓ = (1 - 2 * δ) * ℓ / 2 := by ring
  have h2 : ℓ / 2 - (1 - δ) * ℓ = -((1 - 2 * δ) * ℓ / 2) := by ring
  rw [h1, h2, Real.sinh_neg]
  ring

theorem integral_normNetCurrentKernel (ℓ δ : ℝ) :
    ∫ t in (0 : ℝ)..1, normNetCurrentKernel ℓ δ t = 0 := by
  let F : ℝ → ℝ := fun t ↦
    -Real.cosh (ℓ / 2 - δ * ℓ * t) + Real.cosh (ℓ / 2 - (1 - δ) * ℓ * t)
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (normNetCurrentKernel ℓ δ t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ℓ / 2 - δ * ℓ * s) (-(δ * ℓ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (δ * ℓ)).const_sub (ℓ / 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ ℓ / 2 - (1 - δ) * ℓ * s) (-((1 - δ) * ℓ)) t := by
      simpa using ((hasDerivAt_id t).const_mul ((1 - δ) * ℓ)).const_sub (ℓ / 2)
    refine (h1.cosh.neg.fun_add h2.cosh).congr_deriv ?_
    rw [normNetCurrentKernel_def]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_normNetCurrentKernel ℓ δ).intervalIntegrable 0 1)]
  dsimp only [F]
  simp only [mul_zero, sub_zero, mul_one]
  rw [show ℓ / 2 - (1 - δ) * ℓ = -(ℓ / 2 - δ * ℓ) by ring, Real.cosh_neg]
  ring

/-- Exact integrating-factor representation of the dimensionless net current:
$\tilde{J} = p_D \frac{\kappa}{\ell} \frac{e^{-\kappa}}{2 (1 - e^{-\kappa})\sinh(\ell/2)}
\int_0^1 e^{\kappa t} H_{\ell,\delta}(t)\,dt$. -/
theorem normNetCurrent_eq_integral {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normNetCurrent ℓ κ δ =
      normDiffProb ℓ κ δ * (κ / ℓ) *
        (Real.exp (-κ) / (2 * (1 - Real.exp (-κ)) * Real.sinh (ℓ / 2))) *
        ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  set u := δ * ℓ
  set v := (1 - δ) * ℓ
  have hu : u ≠ 0 := mul_ne_zero hδ0.ne' hℓ.ne'
  have hv : v ≠ 0 := mul_ne_zero h1δ hℓ.ne'
  set p_D := normDiffProb ℓ κ δ
  have hS : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  have h1mek : 1 - Real.exp (-κ) ≠ 0 := one_sub_exp_neg_ne_of_pos hκ
  have hc_exp1 : Continuous fun x : ℝ ↦ Real.exp ((κ / u) * x) :=
    ((continuous_const.mul continuous_id).rexp)
  have hc_exp2 : Continuous fun x : ℝ ↦ Real.exp ((κ / v) * (ℓ - x)) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).rexp)
  have hc_d : Continuous (diffCurrent p_D ℓ) := continuous_diffCurrent p_D ℓ
  have hd1 : ∀ x ∈ Set.uIcc 0 u,
      HasDerivAt (fun t ↦ Real.exp ((κ / u) * t) * resetParticular1 p_D ℓ κ δ t)
        (Real.exp ((κ / u) * x) * diffCurrent p_D ℓ x) x := fun x _ ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp ((κ / u) * t))
        (Real.exp ((κ / u) * x) * (κ / u)) x := by
      simpa using ((hasDerivAt_id x).const_mul (κ / u)).exp
    have hp := hasDerivAt_resetParticular1 (p_D := p_D) (x := x) hℓ hκ hδ0
    refine (he.mul hp).congr_deriv ?_
    rw [resetParticular1Deriv_def, dimlessGrad1_def, show δ * ℓ = u by rfl]
    ring
  have hd2 : ∀ x ∈ Set.uIcc u ℓ,
      HasDerivAt (fun t ↦ Real.exp ((κ / v) * (ℓ - t)) * resetParticular2 p_D ℓ κ δ t)
        (Real.exp ((κ / v) * (ℓ - x)) * diffCurrent p_D ℓ x) x := fun x _ ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp ((κ / v) * (ℓ - t)))
        (Real.exp ((κ / v) * (ℓ - x)) * (-(κ / v))) x := by
      simpa using (((hasDerivAt_id x).const_sub ℓ).const_mul (κ / v)).exp
    have hp := hasDerivAt_resetParticular2 (p_D := p_D) (x := x) hℓ hκ hδ1
    refine (he.mul hp).congr_deriv ?_
    rw [resetParticular2Deriv_def, dimlessGrad2_def, show (1 - δ) * ℓ = v by rfl]
    ring
  have hint1 : IntervalIntegrable (fun x ↦ Real.exp ((κ / u) * x) * diffCurrent p_D ℓ x)
      volume 0 u := (hc_exp1.mul hc_d).intervalIntegrable 0 u
  have hint2 : IntervalIntegrable (fun x ↦ Real.exp ((κ / v) * (ℓ - x)) * diffCurrent p_D ℓ x)
      volume u ℓ := (hc_exp2.mul hc_d).intervalIntegrable u ℓ
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hint2
  rw [mul_zero, Real.exp_zero, one_mul, show (κ / u) * u = κ by field_simp [hu]] at hftc1
  rw [sub_self, mul_zero, Real.exp_zero, one_mul,
    show ℓ - u = v by dsimp [u, v]; ring, show (κ / v) * v = κ by field_simp [hv]] at hftc2
  have hc_int1 : ∫ x in (0 : ℝ)..u, Real.exp ((κ / u) * x) * diffCurrent p_D ℓ x =
      u * ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (u * t) := by
    let f : ℝ → ℝ := fun y ↦ Real.exp ((κ / u) * y) * diffCurrent p_D ℓ y
    have hcov : ∫ t in (0 : ℝ)..1, f (u * t) = (1 / u) * ∫ x in (0 : ℝ)..u, f x := by
      simpa [mul_zero, mul_one, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left f (a := (0 : ℝ)) (b := 1) (c := u) hu
    have hcongr : ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (u * t) =
        ∫ t in (0 : ℝ)..1, f (u * t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [f]
      rw [show (κ / u) * (u * t) = κ * t by field_simp [hu]]
    calc ∫ x in (0 : ℝ)..u, Real.exp ((κ / u) * x) * diffCurrent p_D ℓ x
        = ∫ x in (0 : ℝ)..u, f x := rfl
      _ = u * ((1 / u) * ∫ x in (0 : ℝ)..u, f x) := by
          rw [← mul_assoc, mul_one_div_cancel hu, one_mul]
      _ = u * ∫ t in (0 : ℝ)..1, f (u * t) := by rw [← hcov]
      _ = u * ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (u * t) := by rw [hcongr]
  have hc_int2 : ∫ x in u..ℓ, Real.exp ((κ / v) * (ℓ - x)) * diffCurrent p_D ℓ x =
      -v * ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (v * t) := by
    let g : ℝ → ℝ := fun y ↦ Real.exp ((κ / v) * y) * (-diffCurrent p_D ℓ y)
    have hanti : ∫ x in u..ℓ, Real.exp ((κ / v) * (ℓ - x)) * diffCurrent p_D ℓ x =
        ∫ x in u..ℓ, g (ℓ - x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [g]
      have ha := diffCurrent_antisymm p_D ℓ x
      rw [ha]
    have hsub : ∫ x in u..ℓ, g (ℓ - x) = ∫ y in (0 : ℝ)..v, g y := by
      have h := intervalIntegral.integral_comp_sub_left g ℓ (a := u) (b := ℓ)
      rwa [sub_self, show ℓ - u = v by dsimp [u, v]; ring] at h
    have hcov : ∫ t in (0 : ℝ)..1, g (v * t) = (1 / v) * ∫ y in (0 : ℝ)..v, g y := by
      simpa [mul_zero, mul_one, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 1) (c := v) hv
    have hneg : ∫ t in (0 : ℝ)..1, g (v * t) =
        -(∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (v * t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [g]
      rw [show (κ / v) * (v * t) = κ * t by field_simp [hv]]
      ring
    calc ∫ x in u..ℓ, Real.exp ((κ / v) * (ℓ - x)) * diffCurrent p_D ℓ x
        = ∫ y in (0 : ℝ)..v, g y := by rw [hanti, hsub]
      _ = v * ((1 / v) * ∫ y in (0 : ℝ)..v, g y) := by
          rw [← mul_assoc, mul_one_div_cancel hv, one_mul]
      _ = v * ∫ t in (0 : ℝ)..1, g (v * t) := by rw [← hcov]
      _ = -v * ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (v * t) := by
          rw [hneg]; ring
  have hcomb : Real.exp (-κ) * (resetParticular1 p_D ℓ κ δ 0 - resetParticular2 p_D ℓ κ δ ℓ) -
      (resetParticular1 p_D ℓ κ δ u - resetParticular2 p_D ℓ κ δ u) =
      -Real.exp (-κ) * ∫ t in (0 : ℝ)..1, Real.exp (κ * t) *
        (u * diffCurrent p_D ℓ (u * t) - v * diffCurrent p_D ℓ (v * t)) := by
    have hmul1 := congrArg (Real.exp (-κ) * ·) hftc1
    have hmul2 := congrArg (Real.exp (-κ) * ·) hftc2
    have hekk : Real.exp (-κ) * Real.exp κ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [mul_sub, ← mul_assoc, hekk, one_mul, hc_int1] at hmul1
    rw [mul_sub, ← mul_assoc, hekk, one_mul, hc_int2] at hmul2
    have hin_u : IntervalIntegrable (fun t ↦ Real.exp (κ * t) * diffCurrent p_D ℓ (u * t))
        volume 0 1 :=
      (((continuous_const.mul continuous_id).rexp).mul
        (hc_d.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hin_v : IntervalIntegrable (fun t ↦ Real.exp (κ * t) * diffCurrent p_D ℓ (v * t))
        volume 0 1 :=
      (((continuous_const.mul continuous_id).rexp).mul
        (hc_d.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hsplit : ∫ t in (0 : ℝ)..1, Real.exp (κ * t) *
        (u * diffCurrent p_D ℓ (u * t) - v * diffCurrent p_D ℓ (v * t)) =
        u * (∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (u * t)) -
          v * (∫ t in (0 : ℝ)..1, Real.exp (κ * t) * diffCurrent p_D ℓ (v * t)) := by
      have hcongr : (fun t ↦ Real.exp (κ * t) *
          (u * diffCurrent p_D ℓ (u * t) - v * diffCurrent p_D ℓ (v * t))) =
          fun t ↦ u * (Real.exp (κ * t) * diffCurrent p_D ℓ (u * t)) -
            v * (Real.exp (κ * t) * diffCurrent p_D ℓ (v * t)) := funext fun t ↦ by ring
      rw [hcongr, intervalIntegral.integral_sub (hin_u.const_mul u) (hin_v.const_mul v),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit]
    linear_combination hmul1 + hmul2
  have hker : ∫ t in (0 : ℝ)..1, Real.exp (κ * t) *
      (u * diffCurrent p_D ℓ (u * t) - v * diffCurrent p_D ℓ (v * t)) =
      (p_D / (2 * Real.sinh (ℓ / 2))) *
        ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [diffCurrent_def, diffCurrent_def, normNetCurrentKernel_def,
      show u * t - ℓ / 2 = -(ℓ / 2 - δ * ℓ * t) by dsimp [u]; ring,
      show v * t - ℓ / 2 = -(ℓ / 2 - (1 - δ) * ℓ * t) by dsimp [v]; ring,
      Real.sinh_neg, Real.sinh_neg]
    dsimp [u, v]
    ring
  rw [normNetCurrent_def, resetDeltaB_def, show δ * ℓ = u by rfl, hcomb, hker]
  field_simp [hℓ.ne', h1mek, hS]

private lemma integral_exp_mul_kernel_pos {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    0 < ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t := by
  have hδ1 : δ < 1 := by linarith
  set u := δ * ℓ
  set v := (1 - δ) * ℓ
  have huv : u < v := mul_lt_mul_of_pos_right (by linarith) hℓ
  have h1δ_pos : 0 < 1 - δ := by linarith
  set t₁ := 1 / (2 * (1 - δ))
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₁_lt : t₁ < 1 := by
    dsimp only [t₁]
    rw [div_lt_one (by positivity)]
    linarith
  have hv_t₁ : v * t₁ = ℓ / 2 := by
    dsimp only [v, t₁]
    field_simp [h1δ_pos.ne']
  have hA_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ℓ / 2 - u * t := fun t ht ↦ by
    have : u * t ≤ u * 1 := mul_le_mul_of_nonneg_left ht.2 (mul_pos hδ0 hℓ).le
    have : u < ℓ / 2 := by dsimp [u]; nlinarith
    linarith
  have hker_right : ∀ t ∈ Set.Icc t₁ 1, 0 < normNetCurrentKernel ℓ δ t := fun t ht ↦ by
    have hA : 0 < ℓ / 2 - δ * ℓ * t := hA_pos t ⟨ht₁_pos.le.trans ht.1, ht.2⟩
    have hB : ℓ / 2 - (1 - δ) * ℓ * t ≤ 0 := by
      have : v * t₁ ≤ v * t := mul_le_mul_of_nonneg_left ht.1 (mul_pos h1δ_pos hℓ).le
      dsimp [v] at this hv_t₁
      linarith
    have hsA : 0 < Real.sinh (ℓ / 2 - δ * ℓ * t) := Real.sinh_pos_iff.mpr hA
    have hsB : Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t) ≤ 0 := Real.sinh_nonpos_iff.mpr hB
    have ht1 : 0 < δ * ℓ * Real.sinh (ℓ / 2 - δ * ℓ * t) := mul_pos (mul_pos hδ0 hℓ) hsA
    have ht2 : 0 ≤ -((1 - δ) * ℓ * Real.sinh (ℓ / 2 - (1 - δ) * ℓ * t)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_pos h1δ_pos hℓ).le hsB)
    rw [normNetCurrentKernel_def]
    linarith
  have hker_zero : normNetCurrentKernel ℓ δ 0 < 0 := by
    simp only [normNetCurrentKernel_def, mul_zero, sub_zero]
    have hs : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
    nlinarith
  have hker_t₁ : 0 < normNetCurrentKernel ℓ δ t₁ := hker_right t₁ ⟨le_rfl, ht₁_lt.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht₁_pos.le
    (continuous_normNetCurrentKernel ℓ δ).continuousOn ⟨hker_zero.le, hker_t₁.le⟩
  have ht₀_gt : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (by
    rintro rfl; exact hker_zero.ne ht₀_eq)
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.2 (by
    rintro rfl; exact hker_t₁.ne' ht₀_eq)
  have hB_pos : ∀ t ∈ Set.Ico (0 : ℝ) t₁, 0 < ℓ / 2 - (1 - δ) * ℓ * t := fun t ht ↦ by
    have : v * t < v * t₁ := mul_lt_mul_of_pos_left ht.2 (mul_pos h1δ_pos hℓ)
    dsimp [v] at this hv_t₁
    linarith
  let q : ℝ → ℝ := fun t ↦
    u * Real.sinh (ℓ / 2 - u * t) / Real.sinh (ℓ / 2 - v * t) - v
  have hcontA : Continuous (fun t : ℝ ↦ u * Real.sinh (ℓ / 2 - u * t)) := by continuity
  have hcontB : Continuous (fun t : ℝ ↦ Real.sinh (ℓ / 2 - v * t)) := by continuity
  have hq_cont : ContinuousOn q (Set.Ico 0 t₁) :=
    (hcontA.continuousOn.div hcontB.continuousOn fun t ht ↦
      Real.sinh_ne_zero.mpr (hB_pos t ht).ne').sub continuousOn_const
  have hq_mono : StrictMonoOn q (Set.Ico 0 t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 t₁) hq_cont ?_
    intro t ht
    rw [interior_Ico] at ht
    have hA : 0 < ℓ / 2 - u * t := hA_pos t ⟨ht.1.le, ht.2.le.trans ht₁_lt.le⟩
    have hB : 0 < ℓ / 2 - v * t := hB_pos t ⟨ht.1.le, ht.2⟩
    have hsA : 0 < Real.sinh (ℓ / 2 - u * t) := Real.sinh_pos_iff.mpr hA
    have hsB : 0 < Real.sinh (ℓ / 2 - v * t) := Real.sinh_pos_iff.mpr hB
    have hAB : 0 < (ℓ / 2 - u * t) - (ℓ / 2 - v * t) := by
      have : (ℓ / 2 - u * t) - (ℓ / 2 - v * t) = (v - u) * t := by ring
      rw [this]
      exact mul_pos (by linarith) ht.1
    have hdA : HasDerivAt (fun s : ℝ ↦ Real.sinh (ℓ / 2 - u * s))
        (Real.cosh (ℓ / 2 - u * t) * (-u)) t := by
      simpa using ((hasDerivAt_id t).const_mul u).const_sub (ℓ / 2) |>.sinh
    have hdB : HasDerivAt (fun s : ℝ ↦ Real.sinh (ℓ / 2 - v * s))
        (Real.cosh (ℓ / 2 - v * t) * (-v)) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub (ℓ / 2) |>.sinh
    have hdq : HasDerivAt q
        ((u * (Real.cosh (ℓ / 2 - u * t) * (-u)) * Real.sinh (ℓ / 2 - v * t) -
          u * Real.sinh (ℓ / 2 - u * t) * (Real.cosh (ℓ / 2 - v * t) * (-v))) /
          Real.sinh (ℓ / 2 - v * t) ^ 2) t :=
      ((hdA.const_mul u).div hdB hsB.ne').sub_const v
    rw [hdq.deriv]
    have hnum_id :
        u * (Real.cosh (ℓ / 2 - u * t) * (-u)) * Real.sinh (ℓ / 2 - v * t) -
          u * Real.sinh (ℓ / 2 - u * t) * (Real.cosh (ℓ / 2 - v * t) * (-v)) =
          u * ((v - u) * Real.sinh (ℓ / 2 - u * t) * Real.cosh (ℓ / 2 - v * t) +
            u * Real.sinh ((ℓ / 2 - u * t) - (ℓ / 2 - v * t))) := by
      rw [Real.sinh_sub (ℓ / 2 - u * t) (ℓ / 2 - v * t)]
      ring
    rw [hnum_id]
    have hu_pos : 0 < u := mul_pos hδ0 hℓ
    have hcB_pos : 0 < Real.cosh (ℓ / 2 - v * t) := Real.cosh_pos _
    have hsAB_pos : 0 < Real.sinh ((ℓ / 2 - u * t) - (ℓ / 2 - v * t)) :=
      Real.sinh_pos_iff.mpr hAB
    exact div_pos (mul_pos hu_pos (add_pos
      (mul_pos (mul_pos (by linarith) hsA) hcB_pos) (mul_pos hu_pos hsAB_pos)))
      (sq_pos_of_pos hsB)
  have hker_eq_q : ∀ t ∈ Set.Ico (0 : ℝ) t₁,
      normNetCurrentKernel ℓ δ t = Real.sinh (ℓ / 2 - v * t) * q t := fun t ht ↦ by
    have hsB : Real.sinh (ℓ / 2 - v * t) ≠ 0 := (Real.sinh_pos_iff.mpr (hB_pos t ht)).ne'
    rw [normNetCurrentKernel_def]
    dsimp only [q, u, v]
    rw [mul_sub, mul_div_cancel₀ _ hsB]
    ring
  have hq_t₀ : q t₀ = 0 := by
    have hsB : Real.sinh (ℓ / 2 - v * t₀) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (hB_pos t₀ ⟨ht₀_gt.le, ht₀_lt⟩)).ne'
    have h := hker_eq_q t₀ ⟨ht₀_gt.le, ht₀_lt⟩
    rw [ht₀_eq] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hsB
  let g : ℝ → ℝ := fun t ↦ (Real.exp (κ * t) - Real.exp (κ * t₀)) * normNetCurrentKernel ℓ δ t
  have hg_cont : Continuous g :=
    (((continuous_const.mul continuous_id).rexp).sub continuous_const).mul
      (continuous_normNetCurrentKernel ℓ δ)
  have hg_eq : ∫ t in (0 : ℝ)..1, g t =
      ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t := by
    have hsub : (fun t ↦ g t) = fun t ↦
        Real.exp (κ * t) * normNetCurrentKernel ℓ δ t -
          Real.exp (κ * t₀) * normNetCurrentKernel ℓ δ t := funext fun t ↦ by
      dsimp only [g]; ring
    have he1 : IntervalIntegrable (fun t ↦ Real.exp (κ * t) * normNetCurrentKernel ℓ δ t)
        volume 0 1 :=
      (((continuous_const.mul continuous_id).rexp).mul
        (continuous_normNetCurrentKernel ℓ δ)).intervalIntegrable 0 1
    have he2 : IntervalIntegrable (fun t ↦ Real.exp (κ * t₀) * normNetCurrentKernel ℓ δ t)
        volume 0 1 :=
      ((continuous_normNetCurrentKernel ℓ δ).const_mul _).intervalIntegrable 0 1
    rw [hsub, intervalIntegral.integral_sub he1 he2, intervalIntegral.integral_const_mul,
      integral_normNetCurrentKernel, mul_zero, sub_zero]
  rw [← hg_eq]
  refine intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn (fun t ht ↦ ?_)
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · dsimp only [g]
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hexp : Real.exp (κ * t) - Real.exp (κ * t₀) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
      have hqt : q t < 0 := hq_t₀ ▸ hq_mono ⟨ht.1.le, hlt.trans ht₀_lt⟩ ⟨ht₀_gt.le, ht₀_lt⟩ hlt
      have hkt : normNetCurrentKernel ℓ δ t ≤ 0 := by
        rw [hker_eq_q t ⟨ht.1.le, hlt.trans ht₀_lt⟩]
        exact mul_nonpos_of_nonneg_of_nonpos
          (Real.sinh_pos_iff.mpr (hB_pos t ⟨ht.1.le, hlt.trans ht₀_lt⟩)).le hqt.le
      exact mul_nonneg_of_nonpos_of_nonpos hexp hkt
    · simp [ht₀_eq]
    · have hexp : 0 ≤ Real.exp (κ * t) - Real.exp (κ * t₀) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      rcases lt_or_ge t t₁ with hlt₁ | hge₁
      · have hqt : 0 < q t := hq_t₀ ▸ hq_mono ⟨ht₀_gt.le, ht₀_lt⟩ ⟨ht.1.le, hlt₁⟩ hgt
        have hkt : 0 ≤ normNetCurrentKernel ℓ δ t := by
          rw [hker_eq_q t ⟨ht.1.le, hlt₁⟩]
          exact mul_nonneg (Real.sinh_pos_iff.mpr (hB_pos t ⟨ht.1.le, hlt₁⟩)).le hqt.le
        exact mul_nonneg hexp hkt
      · exact mul_nonneg hexp (hker_right t ⟨hge₁, ht.2⟩).le
  · dsimp only [g]
    have hexp : 0 < Real.exp (κ * 1) - Real.exp (κ * t₀) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [ht₀_lt.trans ht₁_lt]))
    exact mul_pos hexp (hker_right 1 ⟨ht₁_lt.le, le_rfl⟩)

/-- Strict positive current for left-skewed ratchets ($\delta < 1/2$, `main.tex:203, 417`). -/
theorem normNetCurrent_pos {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    0 < normNetCurrent ℓ κ δ := by
  have hδ1 : δ < 1 := by linarith
  rw [normNetCurrent_eq_integral hℓ hκ hδ0 hδ1]
  have hpD : 0 < normDiffProb ℓ κ δ := (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1
  have h1mek : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ))
  have hS : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hint : 0 < ∫ t in (0 : ℝ)..1, Real.exp (κ * t) * normNetCurrentKernel ℓ δ t :=
    integral_exp_mul_kernel_pos hℓ hκ hδ0 hδ_half
  exact mul_pos (mul_pos (mul_pos hpD (div_pos hκ hℓ))
    (div_pos (Real.exp_pos _) (mul_pos (mul_pos two_pos h1mek) hS))) hint

/-- Strict negative current for right-skewed ratchets ($\delta > 1/2$, `main.tex:203`). -/
theorem normNetCurrent_neg {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ_half : 1 / 2 < δ) (hδ1 : δ < 1) :
    normNetCurrent ℓ κ δ < 0 := by
  have hpos := normNetCurrent_pos hℓ hκ (sub_pos.mpr hδ1) (by linarith : 1 - δ < 1 / 2)
  rw [normNetCurrent_reflect hℓ.ne' (by linarith) (sub_pos.mpr hδ1).ne'] at hpos
  linarith

theorem normNetCurrent_eq_zero_iff {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normNetCurrent ℓ κ δ = 0 ↔ δ = 1 / 2 := by
  constructor
  · intro hj
    rcases lt_trichotomy δ (1 / 2) with hlt | rfl | hgt
    · exact False.elim ((normNetCurrent_pos hℓ hκ hδ0 hlt).ne' hj)
    · rfl
    · exact False.elim ((normNetCurrent_neg hℓ hκ hgt hδ1).ne hj)
  · rintro rfl; exact normNetCurrent_half hℓ.ne'

/-- Equal region probabilities $p_R^{[1]} = p_R^{[2]}$ occur if and only if $\delta = 1/2$
(`main.tex:408`). -/
theorem normResetProb1_eq_normResetProb2_iff {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    normResetProb1 ℓ κ δ = normResetProb2 ℓ κ δ ↔ δ = 1 / 2 := by
  constructor
  · intro heq
    by_contra hne
    have h23 := normNetCurrent_eq_prob_diff hℓ hκ hδ0 hδ1
    rw [heq] at h23
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hp2 : 0 < normResetProb2 ℓ κ δ := by
      rw [normResetProb2_def]
      exact resetProb2_pos (normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1).1 hℓ hκ hδ0 hδ1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj := normNetCurrent_pos hℓ hκ hδ0 hlt
      have hfrac : normResetProb2 ℓ κ δ / (1 - δ) - normResetProb2 ℓ κ δ / δ < 0 := by
        rw [sub_lt_zero]
        exact div_lt_div_of_pos_left hp2 hδ0 (by linarith)
      have hle : (κ / ℓ ^ 2) * (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb2 ℓ κ δ / δ) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hfrac
      linarith
    · have hj := normNetCurrent_neg hℓ hκ hgt hδ1
      have hfrac : 0 < normResetProb2 ℓ κ δ / (1 - δ) - normResetProb2 ℓ κ δ / δ := by
        rw [sub_pos]
        exact div_lt_div_of_pos_left hp2 h1δ (by linarith)
      have hge : 0 < (κ / ℓ ^ 2) * (normResetProb2 ℓ κ δ / (1 - δ) - normResetProb2 ℓ κ δ / δ) :=
        mul_pos (by positivity) hfrac
      linarith
  · rintro rfl
    rw [normResetProb1_def, normResetProb2_def]
    exact resetProb1_half_eq hℓ.ne'

/-- Global strict bound $|\tilde{J}| < p_D / 2 < 1 / 2$ (`main.tex:439`). -/
theorem abs_normNetCurrent_lt_half {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |normNetCurrent ℓ κ δ| < normDiffProb ℓ κ δ / 2 ∧ |normNetCurrent ℓ κ δ| < 1 / 2 := by
  have hp_mem := normDiffProb_mem_Ioo hℓ hκ hδ0 hδ1
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  set p_D := normDiffProb ℓ κ δ
  have h0 : normDiffCurrent ℓ κ δ 0 + normResetCurrent ℓ κ δ 0 = normNetCurrent ℓ κ δ :=
    normDiffCurrent_add_normResetCurrent (κ := κ) (x := 0) hℓ.ne' hδ0.ne' h1δ
  have hL : normDiffCurrent ℓ κ δ ℓ + normResetCurrent ℓ κ δ ℓ = normNetCurrent ℓ κ δ :=
    normDiffCurrent_add_normResetCurrent (κ := κ) (x := ℓ) hℓ.ne' hδ0.ne' h1δ
  have hd0 : normDiffCurrent ℓ κ δ 0 = p_D / 2 := by
    rw [normDiffCurrent_def, diffCurrent_zero p_D ℓ hℓ.ne']
  have hdL : normDiffCurrent ℓ κ δ ℓ = -(p_D / 2) := by
    rw [normDiffCurrent_def, diffCurrent_length p_D ℓ hℓ.ne']
  have hr0 : normResetCurrent ℓ κ δ 0 < 0 := by
    rw [normResetCurrent_def, resetCurrent_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mul_pos hδ0 hℓ)))]
    exact resetCurrent1_zero_neg hp_mem.1 hℓ hκ hδ0 hδ1
  have hrL : 0 < normResetCurrent ℓ κ δ ℓ := by
    rw [normResetCurrent_def, resetCurrent_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr (mul_le_of_le_one_left hℓ.le
        hδ1.le)) h))]
    exact resetCurrent2_length_pos hp_mem.1 hℓ hκ hδ0 hδ1
  have habs : |normNetCurrent ℓ κ δ| < p_D / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨habs, by linarith [abs_lt.mp habs, hp_mem.2]⟩

/-! ### Dimensionful net current and drift speed `(27)` -/

/-- Normalized dimensionful steady-state net current $J = r \tilde{J}$. -/
noncomputable def dimfulNetCurrent (L a h D₀ r : ℝ) : ℝ :=
  r * normNetCurrent (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)

theorem dimfulNetCurrent_def (L a h D₀ r : ℝ) : dimfulNetCurrent L a h D₀ r =
    r * normNetCurrent (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L) :=
  by rfl

theorem abs_dimfulNetCurrent_lt_half_rate {L a h D₀ r : ℝ}
    (ha0 : 0 < a) (haL : a < L) (hh : 0 < h) (hD : 0 < D₀) (hr : 0 < r) :
    |dimfulNetCurrent L a h D₀ r| < r / 2 := by
  have hL : 0 < L := ha0.trans haL
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  have hb := (abs_normNetCurrent_lt_half (rescaledLength_pos hL hD hr)
    (couplingStrength_pos hh hD) hδ.1 hδ.2).2
  rw [dimfulNetCurrent_def, abs_mul, abs_of_pos hr]
  nlinarith

/-- Dimensionless average drift speed $\langle \tilde{v} \rangle = \tilde{J} \ell$
(`eq:ParticleAverageSpeed`, Eq. `(27)`). -/
noncomputable def dimlessMeanSpeed (ℓ κ δ : ℝ) : ℝ :=
  normNetCurrent ℓ κ δ * ℓ

theorem dimlessMeanSpeed_def (ℓ κ δ : ℝ) :
    dimlessMeanSpeed ℓ κ δ = normNetCurrent ℓ κ δ * ℓ := by rfl

/-- Dimensionful average drift speed $\langle v \rangle = J L = \frac{\sigma}{\tau}
\langle \tilde{v} \rangle$. -/
noncomputable def dimfulMeanSpeed (L a h D₀ r : ℝ) : ℝ :=
  dimfulNetCurrent L a h D₀ r * L

theorem dimfulMeanSpeed_def (L a h D₀ r : ℝ) :
    dimfulMeanSpeed L a h D₀ r = dimfulNetCurrent L a h D₀ r * L := by rfl

theorem dimfulMeanSpeed_scaling {L a h D₀ r : ℝ} (hD : 0 < D₀) (hr : 0 < r) :
    dimfulMeanSpeed L a h D₀ r =
      (diffLengthScale D₀ r / meanResetWaitTime r) *
        dimlessMeanSpeed (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L) := by
  have hσ := (diffLengthScale_pos hD hr).ne'
  rw [dimfulMeanSpeed_def, dimfulNetCurrent_def, dimlessMeanSpeed_def,
    rescaledLength_def, meanResetWaitTime_def]
  field_simp [hσ, hr.ne']

end

end Papers.arxiv_2405_10698
