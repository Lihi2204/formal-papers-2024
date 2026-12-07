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

public import Papers.arxiv_2405_10698.Model

/-!
# Steady-State Probability Densities, Fokker-Planck BVPs, and Uniqueness

This module formalizes the core steady-state probability densities and boundary-value problems of
Section III (`Sec:ProbabilityDensities`) of `arXiv:2405.10698v2`: the diffusion-phase density
$\tilde{P}_D(\tilde{x})$ (`eq:ProbabilityDensity_Diffusion_Solution`), weak Dirac-delta PDE
`subeq:FP_diffusion_dimensionless`, the resetting-phase particular and homogeneous solutions
`eq:ProbabilityDensity_Resetting_Solution` (unified across $\lambda_-^{[i]} = 0$), absorbing
boundary conditions `subeq:PBC_Resetting_dimensionless`, apex continuity
`eq:Continuity_dimensionless_Resetting`, origin jump condition `eq:jumpcondition_R_main`,
uniqueness of the $4 \times 4$ constants, and spatial constancy of the total current
$\tilde{J}_D + \tilde{J}_R$.

## Source correspondence

* Section III (`Sec:ProbabilityDensities`), Eqs. `eq:FP_dimensionless`, `eq:continuityeq`,
  `eq:BC_dimensionless`, `eq:jumpcondition_D_main`, `eq:ProbabilityDensity_Diffusion_Solution`,
  `eq:ProbabilityDiffusionPhase`, `eq:Continuity_dimensionless_Resetting`,
  `eq:jumpcondition_R_main`, and `eq:ProbabilityDensity_Resetting_Solution` of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Diffusion-phase steady-state density and current -/

/-- Dimensionless steady-state diffusion-phase probability density
$\tilde{P}_D(\tilde{x}) = \frac{p_D}{2} \frac{\cosh(\tilde{x} - \ell/2)}{\sinh(\ell/2)}$. -/
noncomputable def diffDensity (p_D ℓ x : ℝ) : ℝ :=
  (p_D / 2) * (Real.cosh (x - ℓ / 2) / Real.sinh (ℓ / 2))

theorem diffDensity_def (p_D ℓ x : ℝ) :
    diffDensity p_D ℓ x = (p_D / 2) * (Real.cosh (x - ℓ / 2) / Real.sinh (ℓ / 2)) := by rfl

theorem diffDensity_mul_left (c p_D ℓ x : ℝ) :
    diffDensity (c * p_D) ℓ x = c * diffDensity p_D ℓ x := by
  simp only [diffDensity_def]
  ring

/-- Dimensionless steady-state diffusion-phase current
$\tilde{J}_D(\tilde{x}) = -\partial_{\tilde{x}} \tilde{P}_D(\tilde{x})$. -/
noncomputable def diffCurrent (p_D ℓ x : ℝ) : ℝ :=
  -(p_D / 2) * (Real.sinh (x - ℓ / 2) / Real.sinh (ℓ / 2))

theorem diffCurrent_def (p_D ℓ x : ℝ) :
    diffCurrent p_D ℓ x = -(p_D / 2) * (Real.sinh (x - ℓ / 2) / Real.sinh (ℓ / 2)) := by rfl

theorem diffCurrent_mul_left (c p_D ℓ x : ℝ) :
    diffCurrent (c * p_D) ℓ x = c * diffCurrent p_D ℓ x := by
  simp only [diffCurrent_def]
  ring

private lemma sinh_half_ne_zero {ℓ : ℝ} (hℓ : ℓ ≠ 0) : Real.sinh (ℓ / 2) ≠ 0 :=
  Real.sinh_ne_zero.mpr (div_ne_zero hℓ two_ne_zero)

private lemma exp_sub_one_ne_zero {ℓ : ℝ} (hℓ : ℓ ≠ 0) : Real.exp ℓ - 1 ≠ 0 :=
  sub_ne_zero.mpr (mt (Real.exp_eq_one_iff ℓ).mp hℓ)

theorem diffDensity_eq_exp (p_D ℓ x : ℝ) (hℓ : ℓ ≠ 0) :
    diffDensity p_D ℓ x =
      (p_D / 2) * ((Real.exp x + Real.exp (ℓ - x)) / (Real.exp ℓ - 1)) := by
  have hs : Real.sinh (ℓ / 2) ≠ 0 := sinh_half_ne_zero hℓ
  have he : Real.exp ℓ - 1 ≠ 0 := exp_sub_one_ne_zero hℓ
  have h1 : Real.exp (x - ℓ / 2) * Real.exp (ℓ / 2) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(x - ℓ / 2)) * Real.exp (ℓ / 2) = Real.exp (ℓ - x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (ℓ / 2) * Real.exp (ℓ / 2) = Real.exp ℓ := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-(ℓ / 2)) * Real.exp (ℓ / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hden : Real.sinh (ℓ / 2) * Real.exp (ℓ / 2) = (Real.exp ℓ - 1) / 2 := by
    rw [Real.sinh_eq]; linarith
  have hnum : Real.cosh (x - ℓ / 2) * Real.exp (ℓ / 2) = (Real.exp x + Real.exp (ℓ - x)) / 2 := by
    rw [Real.cosh_eq]; linarith
  rw [diffDensity_def]
  have hq : Real.cosh (x - ℓ / 2) / Real.sinh (ℓ / 2) =
      (Real.exp x + Real.exp (ℓ - x)) / (Real.exp ℓ - 1) := by
    refine (div_eq_div_iff hs he).mpr ?_
    apply mul_right_cancel₀ (Real.exp_ne_zero (ℓ / 2))
    calc Real.cosh (x - ℓ / 2) * (Real.exp ℓ - 1) * Real.exp (ℓ / 2)
        = (Real.cosh (x - ℓ / 2) * Real.exp (ℓ / 2)) * (Real.exp ℓ - 1) := by ring
      _ = ((Real.exp x + Real.exp (ℓ - x)) / 2) * (Real.exp ℓ - 1) := by rw [hnum]
      _ = ((Real.exp ℓ - 1) / 2) * (Real.exp x + Real.exp (ℓ - x)) := by ring
      _ = (Real.sinh (ℓ / 2) * Real.exp (ℓ / 2)) * (Real.exp x + Real.exp (ℓ - x)) := by rw [hden]
      _ = (Real.exp x + Real.exp (ℓ - x)) * Real.sinh (ℓ / 2) * Real.exp (ℓ / 2) := by ring
  rw [hq]

theorem diffDensity_eq_AB (p_D ℓ x : ℝ) (hℓ : ℓ ≠ 0) :
    diffDensity p_D ℓ x =
      (p_D / (2 * (Real.exp ℓ - 1))) * Real.exp x +
        (p_D * Real.exp ℓ / (2 * (Real.exp ℓ - 1))) * Real.exp (-x) := by
  have he : Real.exp ℓ - 1 ≠ 0 := exp_sub_one_ne_zero hℓ
  rw [diffDensity_eq_exp p_D ℓ x hℓ, Real.exp_sub, Real.exp_neg]
  have hex : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp [he, hex]

theorem diffCurrent_eq_exp (p_D ℓ x : ℝ) (hℓ : ℓ ≠ 0) :
    diffCurrent p_D ℓ x =
      (p_D / 2) * ((Real.exp (ℓ - x) - Real.exp x) / (Real.exp ℓ - 1)) := by
  have hs : Real.sinh (ℓ / 2) ≠ 0 := sinh_half_ne_zero hℓ
  have he : Real.exp ℓ - 1 ≠ 0 := exp_sub_one_ne_zero hℓ
  have h1 : Real.exp (x - ℓ / 2) * Real.exp (ℓ / 2) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(x - ℓ / 2)) * Real.exp (ℓ / 2) = Real.exp (ℓ - x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (ℓ / 2) * Real.exp (ℓ / 2) = Real.exp ℓ := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-(ℓ / 2)) * Real.exp (ℓ / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hden : Real.sinh (ℓ / 2) * Real.exp (ℓ / 2) = (Real.exp ℓ - 1) / 2 := by
    rw [Real.sinh_eq]; linarith
  have hnum : Real.sinh (x - ℓ / 2) * Real.exp (ℓ / 2) =
      (Real.exp x - Real.exp (ℓ - x)) / 2 := by
    rw [Real.sinh_eq]; linarith
  rw [diffCurrent_def]
  have hq : -Real.sinh (x - ℓ / 2) / Real.sinh (ℓ / 2) =
      (Real.exp (ℓ - x) - Real.exp x) / (Real.exp ℓ - 1) := by
    refine (div_eq_div_iff hs he).mpr ?_
    apply mul_right_cancel₀ (Real.exp_ne_zero (ℓ / 2))
    calc -Real.sinh (x - ℓ / 2) * (Real.exp ℓ - 1) * Real.exp (ℓ / 2)
        = -(Real.sinh (x - ℓ / 2) * Real.exp (ℓ / 2)) * (Real.exp ℓ - 1) := by ring
      _ = -((Real.exp x - Real.exp (ℓ - x)) / 2) * (Real.exp ℓ - 1) := by rw [hnum]
      _ = ((Real.exp ℓ - 1) / 2) * (Real.exp (ℓ - x) - Real.exp x) := by ring
      _ = (Real.sinh (ℓ / 2) * Real.exp (ℓ / 2)) * (Real.exp (ℓ - x) - Real.exp x) := by rw [hden]
      _ = (Real.exp (ℓ - x) - Real.exp x) * Real.sinh (ℓ / 2) * Real.exp (ℓ / 2) := by ring
  calc -(p_D / 2) * (Real.sinh (x - ℓ / 2) / Real.sinh (ℓ / 2))
      = (p_D / 2) * (-Real.sinh (x - ℓ / 2) / Real.sinh (ℓ / 2)) := by ring
    _ = (p_D / 2) * ((Real.exp (ℓ - x) - Real.exp x) / (Real.exp ℓ - 1)) := by rw [hq]

theorem hasDerivAt_diffDensity (p_D ℓ x : ℝ) :
    HasDerivAt (diffDensity p_D ℓ) (-diffCurrent p_D ℓ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh (t - ℓ / 2)) (Real.sinh (x - ℓ / 2) * 1) x :=
    ((hasDerivAt_id x).sub_const (ℓ / 2)).cosh
  have h2 := (h1.div_const (Real.sinh (ℓ / 2))).const_mul (p_D / 2)
  have hfun : (fun y : ℝ ↦ p_D / 2 * (Real.cosh (y - ℓ / 2) / Real.sinh (ℓ / 2))) =
      diffDensity p_D ℓ := rfl
  rw [hfun] at h2
  convert h2 using 1
  rw [diffCurrent_def]
  ring

theorem hasDerivAt_diffCurrent (p_D ℓ x : ℝ) :
    HasDerivAt (diffCurrent p_D ℓ) (-diffDensity p_D ℓ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh (t - ℓ / 2)) (Real.cosh (x - ℓ / 2) * 1) x :=
    ((hasDerivAt_id x).sub_const (ℓ / 2)).sinh
  have h2 := (h1.div_const (Real.sinh (ℓ / 2))).const_mul (-(p_D / 2))
  have hfun : (fun y : ℝ ↦ -(p_D / 2) * (Real.sinh (y - ℓ / 2) / Real.sinh (ℓ / 2))) =
      diffCurrent p_D ℓ := rfl
  rw [hfun] at h2
  convert h2 using 1
  rw [diffDensity_def]
  ring

theorem continuous_diffDensity (p_D ℓ : ℝ) : Continuous (diffDensity p_D ℓ) :=
  continuous_iff_continuousAt.mpr (fun x ↦ (hasDerivAt_diffDensity p_D ℓ x).continuousAt)

theorem continuous_diffCurrent (p_D ℓ : ℝ) : Continuous (diffCurrent p_D ℓ) :=
  continuous_iff_continuousAt.mpr (fun x ↦ (hasDerivAt_diffCurrent p_D ℓ x).continuousAt)

theorem diffDensity_periodic (p_D ℓ : ℝ) :
    diffDensity p_D ℓ 0 = diffDensity p_D ℓ ℓ := by
  rw [diffDensity_def, diffDensity_def, zero_sub]
  have hℓ : ℓ - ℓ / 2 = ℓ / 2 := by ring
  rw [hℓ, Real.cosh_neg]

theorem diffDensity_symm (p_D ℓ x : ℝ) :
    diffDensity p_D ℓ (ℓ - x) = diffDensity p_D ℓ x := by
  rw [diffDensity_def, diffDensity_def]
  have h : ℓ - x - ℓ / 2 = -(x - ℓ / 2) := by ring
  rw [h, Real.cosh_neg]

theorem diffCurrent_antisymm (p_D ℓ x : ℝ) :
    diffCurrent p_D ℓ x = -diffCurrent p_D ℓ (ℓ - x) := by
  rw [diffCurrent_def, diffCurrent_def]
  have h : ℓ - x - ℓ / 2 = -(x - ℓ / 2) := by ring
  rw [h, Real.sinh_neg]
  ring

theorem diffCurrent_half (p_D ℓ : ℝ) :
    diffCurrent p_D ℓ (ℓ / 2) = 0 := by
  simp [diffCurrent_def]

theorem diffCurrent_zero (p_D ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    diffCurrent p_D ℓ 0 = p_D / 2 := by
  have hs : Real.sinh (ℓ / 2) ≠ 0 := sinh_half_ne_zero hℓ
  rw [diffCurrent_def, zero_sub, Real.sinh_neg]
  field_simp [hs]

theorem diffCurrent_length (p_D ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    diffCurrent p_D ℓ ℓ = -(p_D / 2) := by
  have h := diffCurrent_antisymm p_D ℓ ℓ
  rw [sub_self, diffCurrent_zero p_D ℓ hℓ] at h
  exact h

theorem diffDensity_jump (p_D ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    (-diffCurrent p_D ℓ 0) - (-diffCurrent p_D ℓ ℓ) = -p_D := by
  rw [diffCurrent_zero p_D ℓ hℓ, diffCurrent_length p_D ℓ hℓ]
  ring

theorem diffDensity_pos {p_D ℓ : ℝ} (hp : 0 < p_D) (hℓ : 0 < ℓ) (x : ℝ) :
    0 < diffDensity p_D ℓ x := by
  rw [diffDensity_def]
  have hs : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  exact mul_pos (half_pos hp) (div_pos (Real.cosh_pos _) hs)

/-- Eq. `eq:ProbabilityDiffusionPhase`: $\int_0^\ell \tilde{P}_D(\tilde{x})\,d\tilde{x} = p_D$. -/
theorem integral_diffDensity (p_D ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    ∫ x in (0 : ℝ)..ℓ, diffDensity p_D ℓ x = p_D := by
  have hint : IntervalIntegrable (diffDensity p_D ℓ) volume 0 ℓ :=
    (continuous_diffDensity p_D ℓ).continuousOn.intervalIntegrable
  have hd : ∀ x ∈ Set.uIcc 0 ℓ,
      HasDerivAt (fun t ↦ -diffCurrent p_D ℓ t) (diffDensity p_D ℓ x) x := fun x _ ↦ by
    have h := (hasDerivAt_diffCurrent p_D ℓ x).neg
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, diffCurrent_length p_D ℓ hℓ,
    diffCurrent_zero p_D ℓ hℓ]
  ring

/-- Weak Dirac-delta Fokker-Planck equation `subeq:FP_diffusion_dimensionless` tested against
any periodic $C^1$ function $\varphi$ ($\varphi(0) = \varphi(\ell)$). -/
theorem diffDensity_weak_fp (p_D ℓ : ℝ) (hℓ : ℓ ≠ 0) {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc 0 ℓ))
    (hφ_deriv : ∀ x ∈ Set.Ioo (min 0 ℓ) (max 0 ℓ), HasDerivAt φ (φ' x) x)
    (hφ'_int : IntervalIntegrable φ' volume 0 ℓ)
    (hφ_per : φ 0 = φ ℓ) :
    (∫ x in (0 : ℝ)..ℓ, (φ' x * diffCurrent p_D ℓ x - φ x * diffDensity p_D ℓ x)) +
      p_D * φ 0 = 0 := by
  have hJD_cont : ContinuousOn (diffCurrent p_D ℓ) (Set.uIcc 0 ℓ) :=
    (continuous_diffCurrent p_D ℓ).continuousOn
  have hJD_int : IntervalIntegrable (fun x ↦ -diffDensity p_D ℓ x) volume 0 ℓ :=
    (continuous_diffDensity p_D ℓ).neg.continuousOn.intervalIntegrable
  have hJD_d : ∀ x ∈ Set.Ioo (min 0 ℓ) (max 0 ℓ),
      HasDerivAt (diffCurrent p_D ℓ) (-diffDensity p_D ℓ x) x :=
    fun x _ ↦ hasDerivAt_diffCurrent p_D ℓ x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hφ_cont hJD_cont hφ_deriv hJD_d hφ'_int hJD_int
  have h_eq1 :
      ∫ x in (0 : ℝ)..ℓ, φ x * (-diffDensity p_D ℓ x) =
        -(∫ x in (0 : ℝ)..ℓ, φ x * diffDensity p_D ℓ x) := by
    simp_rw [mul_neg]
    exact intervalIntegral.integral_neg
  have h_eq2 :
      ∫ x in (0 : ℝ)..ℓ, (φ' x * diffCurrent p_D ℓ x - φ x * diffDensity p_D ℓ x) =
        (∫ x in (0 : ℝ)..ℓ, φ' x * diffCurrent p_D ℓ x) -
          (∫ x in (0 : ℝ)..ℓ, φ x * diffDensity p_D ℓ x) :=
    intervalIntegral.integral_sub
      (hφ'_int.mul_continuousOn hJD_cont)
      ((hφ_cont.mul (continuous_diffDensity p_D ℓ).continuousOn).intervalIntegrable)
  rw [h_eq1] at hibp
  rw [h_eq2, diffCurrent_length p_D ℓ hℓ, diffCurrent_zero p_D ℓ hℓ, ← hφ_per] at *
  linarith

/-! ### Resetting-phase particular solutions (general and degenerate loci) -/

/-- General region-1 particular solution in Eq. `eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetParticular1Gen (p_D ℓ κ δ x : ℝ) : ℝ :=
  (p_D / 2) * (δ * ℓ / (Real.exp ℓ - 1)) *
    (Real.exp (ℓ - x) / lambda1Minus ℓ κ δ - Real.exp x / lambda1Plus ℓ κ δ)

/-- General region-2 particular solution in Eq. `eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetParticular2Gen (p_D ℓ κ δ x : ℝ) : ℝ :=
  (p_D / 2) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
    (Real.exp x / lambda2Minus ℓ κ δ - Real.exp (ℓ - x) / lambda2Plus ℓ κ δ)

/-- Degenerate Case (i)/(iii) region-1 particular solution ($\lambda_-^{[1]} = 0$). -/
noncomputable def resetParticular1Edge (p_D ℓ x : ℝ) : ℝ :=
  (p_D / 2) * ((2 * Real.exp (ℓ - x) * (1 + x) - Real.exp x) / (2 * (Real.exp ℓ - 1)))

/-- Corrected degenerate Case (ii)/(iii) region-2 particular solution ($\lambda_-^{[2]} = 0$). -/
noncomputable def resetParticular2Edge (p_D ℓ x : ℝ) : ℝ :=
  (p_D / 2) * ((2 * Real.exp x * (1 - x) - Real.exp (ℓ - x)) / (2 * (Real.exp ℓ - 1)))

/-- Unified region-1 particular solution handling both $\lambda_-^{[1]} \neq 0$ and
$\lambda_-^{[1]} = 0$. -/
noncomputable def resetParticular1 (p_D ℓ κ δ x : ℝ) : ℝ :=
  if lambda1Minus ℓ κ δ = 0 then resetParticular1Edge p_D ℓ x else resetParticular1Gen p_D ℓ κ δ x

/-- Unified region-2 particular solution handling both $\lambda_-^{[2]} \neq 0$ and
$\lambda_-^{[2]} = 0$. -/
noncomputable def resetParticular2 (p_D ℓ κ δ x : ℝ) : ℝ :=
  if lambda2Minus ℓ κ δ = 0 then resetParticular2Edge p_D ℓ x else resetParticular2Gen p_D ℓ κ δ x

theorem resetParticular1_eq_gen {p_D ℓ κ δ x : ℝ} (h : lambda1Minus ℓ κ δ ≠ 0) :
    resetParticular1 p_D ℓ κ δ x = resetParticular1Gen p_D ℓ κ δ x :=
  ite_eq_right_iff.mpr (fun heq ↦ False.elim (h heq))

theorem resetParticular2_eq_gen {p_D ℓ κ δ x : ℝ} (h : lambda2Minus ℓ κ δ ≠ 0) :
    resetParticular2 p_D ℓ κ δ x = resetParticular2Gen p_D ℓ κ δ x :=
  ite_eq_right_iff.mpr (fun heq ↦ False.elim (h heq))

theorem resetParticular1_eq_edge {p_D ℓ κ δ x : ℝ} (h : lambda1Minus ℓ κ δ = 0) :
    resetParticular1 p_D ℓ κ δ x = resetParticular1Edge p_D ℓ x :=
  ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h))

theorem resetParticular2_eq_edge {p_D ℓ κ δ x : ℝ} (h : lambda2Minus ℓ κ δ = 0) :
    resetParticular2 p_D ℓ κ δ x = resetParticular2Edge p_D ℓ x :=
  ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne h))

theorem resetParticular1_mul_left (c p_D ℓ κ δ x : ℝ) :
    resetParticular1 (c * p_D) ℓ κ δ x = c * resetParticular1 p_D ℓ κ δ x := by
  unfold resetParticular1 resetParticular1Edge resetParticular1Gen
  split_ifs <;> ring

theorem resetParticular2_mul_left (c p_D ℓ κ δ x : ℝ) :
    resetParticular2 (c * p_D) ℓ κ δ x = c * resetParticular2 p_D ℓ κ δ x := by
  unfold resetParticular2 resetParticular2Edge resetParticular2Gen
  split_ifs <;> ring

theorem continuous_resetParticular1 (p_D ℓ κ δ : ℝ) :
    Continuous (resetParticular1 p_D ℓ κ δ) := by
  unfold resetParticular1 resetParticular1Edge resetParticular1Gen
  split_ifs <;> continuity

theorem continuous_resetParticular2 (p_D ℓ κ δ : ℝ) :
    Continuous (resetParticular2 p_D ℓ κ δ) := by
  unfold resetParticular2 resetParticular2Edge resetParticular2Gen
  split_ifs <;> continuity

/-- First derivative of `resetParticular1` satisfying `J_{R,p}^{[1]} = -J_D`. -/
noncomputable def resetParticular1Deriv (p_D ℓ κ δ x : ℝ) : ℝ :=
  diffCurrent p_D ℓ x - dimlessGrad1 κ ℓ δ * resetParticular1 p_D ℓ κ δ x

/-- First derivative of `resetParticular2` satisfying `J_{R,p}^{[2]} = -J_D`. -/
noncomputable def resetParticular2Deriv (p_D ℓ κ δ x : ℝ) : ℝ :=
  diffCurrent p_D ℓ x - dimlessGrad2 κ ℓ δ * resetParticular2 p_D ℓ κ δ x

theorem hasDerivAt_resetParticular1 {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    HasDerivAt (resetParticular1 p_D ℓ κ δ) (resetParticular1Deriv p_D ℓ κ δ x) x := by
  have he : Real.exp ℓ - 1 ≠ 0 := exp_sub_one_ne_zero hℓ.ne'
  have hd_ex : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd_elx : HasDerivAt (fun t : ℝ ↦ Real.exp (ℓ - t)) (Real.exp (ℓ - x) * (-1)) x :=
    ((hasDerivAt_id x).const_sub ℓ).exp
  rw [resetParticular1Deriv, diffCurrent_eq_exp p_D ℓ x hℓ.ne']
  by_cases h1 : lambda1Minus ℓ κ δ = 0
  · have hfn : resetParticular1 p_D ℓ κ δ = resetParticular1Edge p_D ℓ :=
      funext (fun t ↦ resetParticular1_eq_edge h1)
    have hκeq : κ = δ * ℓ := by rw [lambda1Minus_def] at h1; linarith
    have hg1 : dimlessGrad1 κ ℓ δ = 1 := by
      rw [dimlessGrad1_def, hκeq]; field_simp [hδ0.ne', hℓ.ne']
    rw [hfn, hg1]
    have hd_num :
        HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (ℓ - t) * (1 + t) - Real.exp t)
          (2 * (Real.exp (ℓ - x) * (-1)) * (1 + x) + 2 * Real.exp (ℓ - x) * 1 - Real.exp x)
          x := by
      have h1x : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      exact ((hd_elx.const_mul 2).mul h1x).sub hd_ex
    have hd_all := (hd_num.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)
    have hfun :
        (fun y : ℝ ↦ p_D / 2 * ((2 * Real.exp (ℓ - y) * (1 + y) - Real.exp y) /
          (2 * (Real.exp ℓ - 1)))) = resetParticular1Edge p_D ℓ := rfl
    rw [hfun] at hd_all
    convert hd_all using 1
    rw [resetParticular1Edge]
    field_simp [he]
    ring
  · have hfn : resetParticular1 p_D ℓ κ δ = resetParticular1Gen p_D ℓ κ δ :=
      funext (fun t ↦ resetParticular1_eq_gen h1)
    have hp : lambda1Plus ℓ κ δ ≠ 0 := (lambda1Plus_pos hℓ hκ hδ0).ne'
    rw [hfn]
    have hd_inner :
        HasDerivAt (fun t : ℝ ↦ Real.exp (ℓ - t) / lambda1Minus ℓ κ δ -
            Real.exp t / lambda1Plus ℓ κ δ)
          (Real.exp (ℓ - x) * (-1) / lambda1Minus ℓ κ δ - Real.exp x / lambda1Plus ℓ κ δ) x :=
      (hd_elx.div_const _).sub (hd_ex.div_const _)
    have hd_all := hd_inner.const_mul ((p_D / 2) * (δ * ℓ / (Real.exp ℓ - 1)))
    have hfun :
        (fun y : ℝ ↦ p_D / 2 * (δ * ℓ / (Real.exp ℓ - 1)) *
          (Real.exp (ℓ - y) / lambda1Minus ℓ κ δ - Real.exp y / lambda1Plus ℓ κ δ)) =
        resetParticular1Gen p_D ℓ κ δ := rfl
    rw [hfun] at hd_all
    convert hd_all using 1
    have hdg : dimlessGrad1 κ ℓ δ * (δ * ℓ) = κ := by
      rw [dimlessGrad1_def]
      exact div_mul_cancel₀ κ (mul_ne_zero hδ0.ne' hℓ.ne')
    have hc1 : 1 - dimlessGrad1 κ ℓ δ * (δ * ℓ) / lambda1Minus ℓ κ δ =
        -(δ * ℓ) / lambda1Minus ℓ κ δ := by
      rw [hdg, one_sub_div h1, lambda1Minus_def]
      ring
    have hc2 : -1 + dimlessGrad1 κ ℓ δ * (δ * ℓ) / lambda1Plus ℓ κ δ =
        -(δ * ℓ) / lambda1Plus ℓ κ δ := by
      rw [hdg, neg_add_eq_sub, div_sub_one hp, lambda1Plus_def]
      ring
    rw [resetParticular1Gen]
    linear_combination
      (p_D / 2 * Real.exp (ℓ - x) / (Real.exp ℓ - 1)) * hc1 +
      (p_D / 2 * Real.exp x / (Real.exp ℓ - 1)) * hc2

theorem hasDerivAt_resetParticular2 {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ1 : δ < 1) :
    HasDerivAt (resetParticular2 p_D ℓ κ δ) (resetParticular2Deriv p_D ℓ κ δ x) x := by
  have he : Real.exp ℓ - 1 ≠ 0 := exp_sub_one_ne_zero hℓ.ne'
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hd_ex : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd_elx : HasDerivAt (fun t : ℝ ↦ Real.exp (ℓ - t)) (Real.exp (ℓ - x) * (-1)) x :=
    ((hasDerivAt_id x).const_sub ℓ).exp
  rw [resetParticular2Deriv, diffCurrent_eq_exp p_D ℓ x hℓ.ne']
  by_cases h2 : lambda2Minus ℓ κ δ = 0
  · have hfn : resetParticular2 p_D ℓ κ δ = resetParticular2Edge p_D ℓ :=
      funext (fun t ↦ resetParticular2_eq_edge h2)
    have hκeq : κ = (1 - δ) * ℓ := by rw [lambda2Minus_def] at h2; linarith
    have hg2 : dimlessGrad2 κ ℓ δ = -1 := by
      rw [dimlessGrad2_def, hκeq]; field_simp [h1δ, hℓ.ne']
    rw [hfn, hg2]
    have hd_num :
        HasDerivAt (fun t : ℝ ↦ 2 * Real.exp t * (1 - t) - Real.exp (ℓ - t))
          (2 * Real.exp x * (1 - x) + 2 * Real.exp x * (-1) - Real.exp (ℓ - x) * (-1)) x := by
      have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      exact ((hd_ex.const_mul 2).mul h1x).sub hd_elx
    have hd_all := (hd_num.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)
    have hfun :
        (fun y : ℝ ↦ p_D / 2 * ((2 * Real.exp y * (1 - y) - Real.exp (ℓ - y)) /
          (2 * (Real.exp ℓ - 1)))) = resetParticular2Edge p_D ℓ := rfl
    rw [hfun] at hd_all
    convert hd_all using 1
    rw [resetParticular2Edge]
    field_simp [he]
    ring
  · have hfn : resetParticular2 p_D ℓ κ δ = resetParticular2Gen p_D ℓ κ δ :=
      funext (fun t ↦ resetParticular2_eq_gen h2)
    have hp : lambda2Plus ℓ κ δ ≠ 0 := (lambda2Plus_pos hℓ hκ hδ1).ne'
    rw [hfn]
    have hd_inner :
        HasDerivAt (fun t : ℝ ↦ Real.exp t / lambda2Minus ℓ κ δ -
            Real.exp (ℓ - t) / lambda2Plus ℓ κ δ)
          (Real.exp x / lambda2Minus ℓ κ δ - Real.exp (ℓ - x) * (-1) / lambda2Plus ℓ κ δ) x :=
      (hd_ex.div_const _).sub (hd_elx.div_const _)
    have hd_all := hd_inner.const_mul ((p_D / 2) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)))
    have hfun :
        (fun y : ℝ ↦ p_D / 2 * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
          (Real.exp y / lambda2Minus ℓ κ δ - Real.exp (ℓ - y) / lambda2Plus ℓ κ δ)) =
        resetParticular2Gen p_D ℓ κ δ := rfl
    rw [hfun] at hd_all
    convert hd_all using 1
    have hdg : dimlessGrad2 κ ℓ δ * ((1 - δ) * ℓ) = -κ := by
      rw [dimlessGrad2_def]
      exact div_mul_cancel₀ (-κ) (mul_ne_zero h1δ hℓ.ne')
    have hc1 : -1 - dimlessGrad2 κ ℓ δ * ((1 - δ) * ℓ) / lambda2Minus ℓ κ δ =
        (1 - δ) * ℓ / lambda2Minus ℓ κ δ := by
      rw [hdg, neg_div, sub_neg_eq_add, neg_add_eq_sub, div_sub_one h2, lambda2Minus_def]
      ring
    have hc2 : 1 + dimlessGrad2 κ ℓ δ * ((1 - δ) * ℓ) / lambda2Plus ℓ κ δ =
        (1 - δ) * ℓ / lambda2Plus ℓ κ δ := by
      rw [hdg, neg_div, ← sub_eq_add_neg, one_sub_div hp, lambda2Plus_def]
      ring
    rw [resetParticular2Gen]
    linear_combination
      (p_D / 2 * Real.exp x / (Real.exp ℓ - 1)) * hc1 +
      (p_D / 2 * Real.exp (ℓ - x) / (Real.exp ℓ - 1)) * hc2

/-! ### Exact resetting-phase solution, boundary conditions, and uniqueness -/

/-- Auxiliary difference $B_R^{[1]} - B_R^{[2]} = -\frac{\ell}{\kappa}\tilde{J}$ fixing the
unique $4\times 4$ boundary-value solution across both general and degenerate regimes. -/
noncomputable def resetDeltaB (p_D ℓ κ δ : ℝ) : ℝ :=
  (Real.exp (-κ) * (resetParticular1 p_D ℓ κ δ 0 - resetParticular2 p_D ℓ κ δ ℓ) -
    (resetParticular1 p_D ℓ κ δ (δ * ℓ) - resetParticular2 p_D ℓ κ δ (δ * ℓ))) /
    (1 - Real.exp (-κ))

/-- Constant $B_R^{[1]}$ in Eq. `eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetConstB1 (p_D ℓ κ δ : ℝ) : ℝ :=
  δ * resetDeltaB p_D ℓ κ δ

/-- Constant $B_R^{[2]}$ in Eq. `eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetConstB2 (p_D ℓ κ δ : ℝ) : ℝ :=
  -(1 - δ) * resetDeltaB p_D ℓ κ δ

/-- Constant $A_R^{[1]}$ in Eq. `eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetConstA1 (p_D ℓ κ δ : ℝ) : ℝ :=
  -resetParticular1 p_D ℓ κ δ 0 - resetConstB1 p_D ℓ κ δ

/-- Constant $A_R^{[2]}$ in Eq. `eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetConstA2 (p_D ℓ κ δ : ℝ) : ℝ :=
  Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - resetConstB2 p_D ℓ κ δ)

theorem resetDeltaB_mul_left (c p_D ℓ κ δ : ℝ) :
    resetDeltaB (c * p_D) ℓ κ δ = c * resetDeltaB p_D ℓ κ δ := by
  simp only [resetDeltaB, resetParticular1_mul_left, resetParticular2_mul_left]
  ring

theorem resetConstB1_mul_left (c p_D ℓ κ δ : ℝ) :
    resetConstB1 (c * p_D) ℓ κ δ = c * resetConstB1 p_D ℓ κ δ := by
  simp only [resetConstB1, resetDeltaB_mul_left]; ring

theorem resetConstB2_mul_left (c p_D ℓ κ δ : ℝ) :
    resetConstB2 (c * p_D) ℓ κ δ = c * resetConstB2 p_D ℓ κ δ := by
  simp only [resetConstB2, resetDeltaB_mul_left]; ring

theorem resetConstA1_mul_left (c p_D ℓ κ δ : ℝ) :
    resetConstA1 (c * p_D) ℓ κ δ = c * resetConstA1 p_D ℓ κ δ := by
  simp only [resetConstA1, resetParticular1_mul_left, resetConstB1_mul_left]; ring

theorem resetConstA2_mul_left (c p_D ℓ κ δ : ℝ) :
    resetConstA2 (c * p_D) ℓ κ δ = c * resetConstA2 p_D ℓ κ δ := by
  simp only [resetConstA2, resetParticular2_mul_left, resetConstB2_mul_left]; ring

/-- Region-1 resetting-phase density $\tilde{P}_R^{[1]}(\tilde{x})$ of Eq.
`eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetDensity1 (p_D ℓ κ δ x : ℝ) : ℝ :=
  resetParticular1 p_D ℓ κ δ x +
    resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x) +
    resetConstB1 p_D ℓ κ δ

/-- Region-2 resetting-phase density $\tilde{P}_R^{[2]}(\tilde{x})$ of Eq.
`eq:ProbabilityDensity_Resetting_Solution`. -/
noncomputable def resetDensity2 (p_D ℓ κ δ x : ℝ) : ℝ :=
  resetParticular2 p_D ℓ κ δ x +
    resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x) +
    resetConstB2 p_D ℓ κ δ

/-- Piecewise resetting-phase density $\tilde{P}_R(\tilde{x})$ of Eq. `eq:Densities_Separate`. -/
noncomputable def resetDensity (p_D ℓ κ δ x : ℝ) : ℝ :=
  if x < δ * ℓ then resetDensity1 p_D ℓ κ δ x else resetDensity2 p_D ℓ κ δ x

theorem resetDensity1_mul_left (c p_D ℓ κ δ x : ℝ) :
    resetDensity1 (c * p_D) ℓ κ δ x = c * resetDensity1 p_D ℓ κ δ x := by
  simp only [resetDensity1, resetParticular1_mul_left, resetConstA1_mul_left, resetConstB1_mul_left]
  ring

theorem resetDensity2_mul_left (c p_D ℓ κ δ x : ℝ) :
    resetDensity2 (c * p_D) ℓ κ δ x = c * resetDensity2 p_D ℓ κ δ x := by
  simp only [resetDensity2, resetParticular2_mul_left, resetConstA2_mul_left, resetConstB2_mul_left]
  ring

theorem resetDensity_mul_left (c p_D ℓ κ δ x : ℝ) :
    resetDensity (c * p_D) ℓ κ δ x = c * resetDensity p_D ℓ κ δ x := by
  simp only [resetDensity, resetDensity1_mul_left, resetDensity2_mul_left]
  split_ifs <;> rfl

/-- Spatial derivative $\partial_{\tilde{x}} \tilde{P}_R^{[1]}(\tilde{x})$. -/
noncomputable def resetDensity1Deriv (p_D ℓ κ δ x : ℝ) : ℝ :=
  resetParticular1Deriv p_D ℓ κ δ x -
    dimlessGrad1 κ ℓ δ * resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x)

/-- Spatial derivative $\partial_{\tilde{x}} \tilde{P}_R^{[2]}(\tilde{x})$. -/
noncomputable def resetDensity2Deriv (p_D ℓ κ δ x : ℝ) : ℝ :=
  resetParticular2Deriv p_D ℓ κ δ x -
    dimlessGrad2 κ ℓ δ * resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x)

/-- Region-1 resetting current $\tilde{J}_R^{[1]}(\tilde{x}) =
-\partial_{\tilde{x}} \tilde{P}_R^{[1]} - \tilde{V}'^{[1]} \tilde{P}_R^{[1]}$. -/
noncomputable def resetCurrent1 (p_D ℓ κ δ x : ℝ) : ℝ :=
  -resetDensity1Deriv p_D ℓ κ δ x - dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ x

/-- Region-2 resetting current $\tilde{J}_R^{[2]}(\tilde{x}) =
-\partial_{\tilde{x}} \tilde{P}_R^{[2]} - \tilde{V}'^{[2]} \tilde{P}_R^{[2]}$. -/
noncomputable def resetCurrent2 (p_D ℓ κ δ x : ℝ) : ℝ :=
  -resetDensity2Deriv p_D ℓ κ δ x - dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ x

/-- Piecewise resetting-phase current $\tilde{J}_R(\tilde{x})$. -/
noncomputable def resetCurrent (p_D ℓ κ δ x : ℝ) : ℝ :=
  if x < δ * ℓ then resetCurrent1 p_D ℓ κ δ x else resetCurrent2 p_D ℓ κ δ x

theorem resetParticular1Gen_def (p_D ℓ κ δ x : ℝ) :
    resetParticular1Gen p_D ℓ κ δ x =
      (p_D / 2) * (δ * ℓ / (Real.exp ℓ - 1)) *
        (Real.exp (ℓ - x) / lambda1Minus ℓ κ δ - Real.exp x / lambda1Plus ℓ κ δ) := by rfl

theorem resetParticular2Gen_def (p_D ℓ κ δ x : ℝ) :
    resetParticular2Gen p_D ℓ κ δ x =
      (p_D / 2) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
        (Real.exp x / lambda2Minus ℓ κ δ - Real.exp (ℓ - x) / lambda2Plus ℓ κ δ) := by rfl

theorem resetParticular1Edge_def (p_D ℓ x : ℝ) :
    resetParticular1Edge p_D ℓ x =
      (p_D / 2) *
        ((2 * Real.exp (ℓ - x) * (1 + x) - Real.exp x) / (2 * (Real.exp ℓ - 1))) := by rfl

theorem resetParticular2Edge_def (p_D ℓ x : ℝ) :
    resetParticular2Edge p_D ℓ x =
      (p_D / 2) *
        ((2 * Real.exp x * (1 - x) - Real.exp (ℓ - x)) / (2 * (Real.exp ℓ - 1))) := by rfl

theorem resetParticular1_def (p_D ℓ κ δ x : ℝ) :
    resetParticular1 p_D ℓ κ δ x =
      if lambda1Minus ℓ κ δ = 0 then resetParticular1Edge p_D ℓ x
      else resetParticular1Gen p_D ℓ κ δ x := by rfl

theorem resetParticular2_def (p_D ℓ κ δ x : ℝ) :
    resetParticular2 p_D ℓ κ δ x =
      if lambda2Minus ℓ κ δ = 0 then resetParticular2Edge p_D ℓ x
      else resetParticular2Gen p_D ℓ κ δ x := by rfl

theorem resetParticular1Deriv_def (p_D ℓ κ δ x : ℝ) :
    resetParticular1Deriv p_D ℓ κ δ x =
      diffCurrent p_D ℓ x - dimlessGrad1 κ ℓ δ * resetParticular1 p_D ℓ κ δ x := by rfl

theorem resetParticular2Deriv_def (p_D ℓ κ δ x : ℝ) :
    resetParticular2Deriv p_D ℓ κ δ x =
      diffCurrent p_D ℓ x - dimlessGrad2 κ ℓ δ * resetParticular2 p_D ℓ κ δ x := by rfl

theorem resetDeltaB_def (p_D ℓ κ δ : ℝ) :
    resetDeltaB p_D ℓ κ δ =
      (Real.exp (-κ) * (resetParticular1 p_D ℓ κ δ 0 - resetParticular2 p_D ℓ κ δ ℓ) -
        (resetParticular1 p_D ℓ κ δ (δ * ℓ) - resetParticular2 p_D ℓ κ δ (δ * ℓ))) /
        (1 - Real.exp (-κ)) := by rfl

theorem resetConstB1_def (p_D ℓ κ δ : ℝ) :
    resetConstB1 p_D ℓ κ δ = δ * resetDeltaB p_D ℓ κ δ := by rfl

theorem resetConstB2_def (p_D ℓ κ δ : ℝ) :
    resetConstB2 p_D ℓ κ δ = -(1 - δ) * resetDeltaB p_D ℓ κ δ := by rfl

theorem resetConstA1_def (p_D ℓ κ δ : ℝ) :
    resetConstA1 p_D ℓ κ δ = -resetParticular1 p_D ℓ κ δ 0 - resetConstB1 p_D ℓ κ δ := by rfl

theorem resetConstA2_def (p_D ℓ κ δ : ℝ) :
    resetConstA2 p_D ℓ κ δ =
      Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - resetConstB2 p_D ℓ κ δ) := by
  rfl

theorem resetDensity1_def (p_D ℓ κ δ x : ℝ) :
    resetDensity1 p_D ℓ κ δ x =
      resetParticular1 p_D ℓ κ δ x +
        resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x) +
        resetConstB1 p_D ℓ κ δ := by rfl

theorem resetDensity2_def (p_D ℓ κ δ x : ℝ) :
    resetDensity2 p_D ℓ κ δ x =
      resetParticular2 p_D ℓ κ δ x +
        resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x) +
        resetConstB2 p_D ℓ κ δ := by rfl

theorem resetDensity_apply (p_D ℓ κ δ x : ℝ) :
    resetDensity p_D ℓ κ δ x =
      if x < δ * ℓ then resetDensity1 p_D ℓ κ δ x else resetDensity2 p_D ℓ κ δ x := by rfl

theorem resetDensity1Deriv_def (p_D ℓ κ δ x : ℝ) :
    resetDensity1Deriv p_D ℓ κ δ x =
      resetParticular1Deriv p_D ℓ κ δ x -
        dimlessGrad1 κ ℓ δ * resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x) := by
  rfl

theorem resetDensity2Deriv_def (p_D ℓ κ δ x : ℝ) :
    resetDensity2Deriv p_D ℓ κ δ x =
      resetParticular2Deriv p_D ℓ κ δ x -
        dimlessGrad2 κ ℓ δ * resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x) := by
  rfl

theorem resetCurrent1_def (p_D ℓ κ δ x : ℝ) :
    resetCurrent1 p_D ℓ κ δ x =
      -resetDensity1Deriv p_D ℓ κ δ x - dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ x := by rfl

theorem resetCurrent2_def (p_D ℓ κ δ x : ℝ) :
    resetCurrent2 p_D ℓ κ δ x =
      -resetDensity2Deriv p_D ℓ κ δ x - dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ x := by rfl

theorem resetCurrent_apply (p_D ℓ κ δ x : ℝ) :
    resetCurrent p_D ℓ κ δ x =
      if x < δ * ℓ then resetCurrent1 p_D ℓ κ δ x else resetCurrent2 p_D ℓ κ δ x := by rfl

theorem hasDerivAt_resetDensity1 {p_D ℓ κ δ x : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    HasDerivAt (resetDensity1 p_D ℓ κ δ) (resetDensity1Deriv p_D ℓ κ δ x) x := by
  have hd_exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-dimlessGrad1 κ ℓ δ * t))
        (Real.exp (-dimlessGrad1 κ ℓ δ * x) * (-dimlessGrad1 κ ℓ δ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-dimlessGrad1 κ ℓ δ)).exp
  have hd := ((hasDerivAt_resetParticular1 (p_D := p_D) hℓ hκ hδ0).fun_add
    (hd_exp.const_mul (resetConstA1 p_D ℓ κ δ))).add_const (resetConstB1 p_D ℓ κ δ)
  have hfun : (fun y : ℝ ↦ resetParticular1 p_D ℓ κ δ y +
      resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * y) +
      resetConstB1 p_D ℓ κ δ) = resetDensity1 p_D ℓ κ δ := rfl
  rw [hfun] at hd
  convert hd using 1
  rw [resetDensity1Deriv]
  ring

theorem hasDerivAt_resetDensity2 {p_D ℓ κ δ x : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ1 : δ < 1) :
    HasDerivAt (resetDensity2 p_D ℓ κ δ) (resetDensity2Deriv p_D ℓ κ δ x) x := by
  have hd_exp :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-dimlessGrad2 κ ℓ δ * t))
        (Real.exp (-dimlessGrad2 κ ℓ δ * x) * (-dimlessGrad2 κ ℓ δ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-dimlessGrad2 κ ℓ δ)).exp
  have hd := ((hasDerivAt_resetParticular2 (p_D := p_D) hℓ hκ hδ1).fun_add
    (hd_exp.const_mul (resetConstA2 p_D ℓ κ δ))).add_const (resetConstB2 p_D ℓ κ δ)
  have hfun : (fun y : ℝ ↦ resetParticular2 p_D ℓ κ δ y +
      resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * y) +
      resetConstB2 p_D ℓ κ δ) = resetDensity2 p_D ℓ κ δ := rfl
  rw [hfun] at hd
  convert hd using 1
  rw [resetDensity2Deriv]
  ring

theorem continuous_resetDensity1 (p_D ℓ κ δ : ℝ) : Continuous (resetDensity1 p_D ℓ κ δ) := by
  unfold resetDensity1
  exact ((continuous_resetParticular1 p_D ℓ κ δ).add
    (continuous_const.mul ((continuous_const.mul continuous_id).rexp))).add continuous_const

theorem continuous_resetDensity2 (p_D ℓ κ δ : ℝ) : Continuous (resetDensity2 p_D ℓ κ δ) := by
  unfold resetDensity2
  exact ((continuous_resetParticular2 p_D ℓ κ δ).add
    (continuous_const.mul ((continuous_const.mul continuous_id).rexp))).add continuous_const

theorem continuous_resetDensity1Deriv (p_D ℓ κ δ : ℝ) :
    Continuous (resetDensity1Deriv p_D ℓ κ δ) := by
  unfold resetDensity1Deriv resetParticular1Deriv
  exact ((continuous_diffCurrent p_D ℓ).sub
    (continuous_const.mul (continuous_resetParticular1 p_D ℓ κ δ))).sub
    (continuous_const.mul ((continuous_const.mul continuous_id).rexp))

theorem continuous_resetDensity2Deriv (p_D ℓ κ δ : ℝ) :
    Continuous (resetDensity2Deriv p_D ℓ κ δ) := by
  unfold resetDensity2Deriv resetParticular2Deriv
  exact ((continuous_diffCurrent p_D ℓ).sub
    (continuous_const.mul (continuous_resetParticular2 p_D ℓ κ δ))).sub
    (continuous_const.mul ((continuous_const.mul continuous_id).rexp))

theorem resetCurrent1_eq (p_D ℓ κ δ x : ℝ) :
    resetCurrent1 p_D ℓ κ δ x =
      -diffCurrent p_D ℓ x - dimlessGrad1 κ ℓ δ * resetConstB1 p_D ℓ κ δ := by
  unfold resetCurrent1 resetDensity1Deriv resetParticular1Deriv resetDensity1
  ring

theorem resetCurrent2_eq (p_D ℓ κ δ x : ℝ) :
    resetCurrent2 p_D ℓ κ δ x =
      -diffCurrent p_D ℓ x - dimlessGrad2 κ ℓ δ * resetConstB2 p_D ℓ κ δ := by
  unfold resetCurrent2 resetDensity2Deriv resetParticular2Deriv resetDensity2
  ring

theorem resetCurrent1_eq_deltaB {p_D ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) :
    resetCurrent1 p_D ℓ κ δ x =
      -diffCurrent p_D ℓ x - (κ / ℓ) * resetDeltaB p_D ℓ κ δ := by
  rw [resetCurrent1_eq, dimlessGrad1_def, resetConstB1]
  field_simp [hδ0, hℓ]

theorem resetCurrent2_eq_deltaB {p_D ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetCurrent2 p_D ℓ κ δ x =
      -diffCurrent p_D ℓ x - (κ / ℓ) * resetDeltaB p_D ℓ κ δ := by
  rw [resetCurrent2_eq, dimlessGrad2_def, resetConstB2]
  field_simp [hδ1, hℓ]

/-- Conservation of total current `eq:continuityeq`: $\tilde{J}_D(\tilde{x}) +
\tilde{J}_R(\tilde{x}) = -(\kappa / \ell) \Delta B$ is spatially constant on $\mathbb{R}$. -/
theorem diffCurrent_add_resetCurrent {p_D ℓ κ δ x : ℝ}
    (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    diffCurrent p_D ℓ x + resetCurrent p_D ℓ κ δ x = -(κ / ℓ) * resetDeltaB p_D ℓ κ δ := by
  rw [resetCurrent]
  split_ifs
  · rw [resetCurrent1_eq_deltaB hℓ hδ0]; ring
  · rw [resetCurrent2_eq_deltaB hℓ hδ1]; ring

/-- Region-1 resetting ODE `subeq:FP_resetting_dimensionless1`:
$(\tilde{P}_R^{[1]})'' + \tilde{V}'^{[1]} (\tilde{P}_R^{[1]})' = -\tilde{P}_D$. -/
theorem hasDerivAt_resetDensity1Deriv {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    HasDerivAt (resetDensity1Deriv p_D ℓ κ δ)
      (-dimlessGrad1 κ ℓ δ * resetDensity1Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x := by
  have h_eq : resetDensity1Deriv p_D ℓ κ δ =
      fun t ↦ diffCurrent p_D ℓ t - dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ t +
        dimlessGrad1 κ ℓ δ * resetConstB1 p_D ℓ κ δ := by
    ext t
    have hc := resetCurrent1_eq p_D ℓ κ δ t
    rw [resetCurrent1] at hc
    linarith
  have hd := (((hasDerivAt_diffCurrent p_D ℓ x).fun_sub
    ((hasDerivAt_resetDensity1 (p_D := p_D) hℓ hκ hδ0).const_mul (dimlessGrad1 κ ℓ δ))).add_const
    (dimlessGrad1 κ ℓ δ * resetConstB1 p_D ℓ κ δ)).congr_of_eventuallyEq
    (Eventually.of_forall (fun t ↦ congrFun h_eq t))
  convert hd using 1
  ring

/-- Region-2 resetting ODE `subeq:FP_resetting_dimensionless2`:
$(\tilde{P}_R^{[2]})'' + \tilde{V}'^{[2]} (\tilde{P}_R^{[2]})' = -\tilde{P}_D$. -/
theorem hasDerivAt_resetDensity2Deriv {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ1 : δ < 1) :
    HasDerivAt (resetDensity2Deriv p_D ℓ κ δ)
      (-dimlessGrad2 κ ℓ δ * resetDensity2Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x := by
  have h_eq : resetDensity2Deriv p_D ℓ κ δ =
      fun t ↦ diffCurrent p_D ℓ t - dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ t +
        dimlessGrad2 κ ℓ δ * resetConstB2 p_D ℓ κ δ := by
    ext t
    have hc := resetCurrent2_eq p_D ℓ κ δ t
    rw [resetCurrent2] at hc
    linarith
  have hd := (((hasDerivAt_diffCurrent p_D ℓ x).fun_sub
    ((hasDerivAt_resetDensity2 (p_D := p_D) hℓ hκ hδ1).const_mul (dimlessGrad2 κ ℓ δ))).add_const
    (dimlessGrad2 κ ℓ δ * resetConstB2 p_D ℓ κ δ)).congr_of_eventuallyEq
    (Eventually.of_forall (fun t ↦ congrFun h_eq t))
  convert hd using 1
  ring

/-- Absorbing boundary condition at $\tilde{x} = 0$, Eq. `subeq:PBC_Resetting_dimensionless`. -/
theorem resetDensity1_zero (p_D ℓ κ δ : ℝ) :
    resetDensity1 p_D ℓ κ δ 0 = 0 := by
  simp only [resetDensity1, mul_zero, Real.exp_zero, mul_one, resetConstA1]
  ring

/-- Absorbing boundary condition at $\tilde{x} = \ell$, Eq. `subeq:PBC_Resetting_dimensionless`. -/
theorem resetDensity2_length {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetDensity2 p_D ℓ κ δ ℓ = 0 := by
  have hexp : -dimlessGrad2 κ ℓ δ * ℓ = κ / (1 - δ) := by
    rw [dimlessGrad2_def]
    field_simp [hℓ, hδ1]
  rw [resetDensity2, resetConstA2, hexp]
  have hcomb : Real.exp (-κ / (1 - δ)) * Real.exp (κ / (1 - δ)) = 1 := by
    rw [← Real.exp_add]
    have h0 : -κ / (1 - δ) + κ / (1 - δ) = 0 := by ring
    rw [h0, Real.exp_zero]
  calc resetParticular2 p_D ℓ κ δ ℓ +
        Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - resetConstB2 p_D ℓ κ δ) *
          Real.exp (κ / (1 - δ)) +
        resetConstB2 p_D ℓ κ δ
      = resetParticular2 p_D ℓ κ δ ℓ +
          (Real.exp (-κ / (1 - δ)) * Real.exp (κ / (1 - δ))) *
            (-resetParticular2 p_D ℓ κ δ ℓ - resetConstB2 p_D ℓ κ δ) +
          resetConstB2 p_D ℓ κ δ := by ring
    _ = 0 := by rw [hcomb]; ring

/-- Density continuity at the apex $\tilde{x} = \delta\ell$, Eq.
`subeq:Continuity_Resetting_dimensionless`. -/
theorem resetDensity_apex {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0)
    (hδ1 : 1 - δ ≠ 0) :
    resetDensity1 p_D ℓ κ δ (δ * ℓ) = resetDensity2 p_D ℓ κ δ (δ * ℓ) := by
  have hexp1 : -dimlessGrad1 κ ℓ δ * (δ * ℓ) = -κ := by
    rw [dimlessGrad1_def]
    field_simp [hδ0, hℓ]
  have hexp2 : -dimlessGrad2 κ ℓ δ * (δ * ℓ) = δ * κ / (1 - δ) := by
    rw [dimlessGrad2_def]
    field_simp [hδ1, hℓ]
  have hexp_comb :
      Real.exp (-κ / (1 - δ)) * Real.exp (δ * κ / (1 - δ)) = Real.exp (-κ) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hδ1]
    ring
  have h1mexp : 1 - Real.exp (-κ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-κ)).mp (neg_ne_zero.mpr hκ)))
  rw [resetDensity1, resetDensity2, hexp1, hexp2, resetConstA1, resetConstA2]
  calc resetParticular1 p_D ℓ κ δ (δ * ℓ) +
        (-resetParticular1 p_D ℓ κ δ 0 - resetConstB1 p_D ℓ κ δ) * Real.exp (-κ) +
        resetConstB1 p_D ℓ κ δ
      = resetParticular1 p_D ℓ κ δ (δ * ℓ) - resetParticular1 p_D ℓ κ δ 0 * Real.exp (-κ) +
          (1 - Real.exp (-κ)) * resetConstB1 p_D ℓ κ δ := by ring
    _ = resetParticular2 p_D ℓ κ δ (δ * ℓ) +
          (Real.exp (-κ / (1 - δ)) * Real.exp (δ * κ / (1 - δ))) *
            (-resetParticular2 p_D ℓ κ δ ℓ - resetConstB2 p_D ℓ κ δ) +
          resetConstB2 p_D ℓ κ δ := by
        rw [hexp_comb, resetConstB1, resetConstB2, resetDeltaB]
        field_simp [h1mexp]
        ring
    _ = resetParticular2 p_D ℓ κ δ (δ * ℓ) +
          Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - resetConstB2 p_D ℓ κ δ) *
            Real.exp (δ * κ / (1 - δ)) +
          resetConstB2 p_D ℓ κ δ := by ring

/-- Current continuity at the apex $\tilde{x} = \delta\ell$, Eq.
`subeq:CurrentContinuity_Resetting_dimensionless`. -/
theorem resetCurrent_apex {p_D ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetCurrent1 p_D ℓ κ δ (δ * ℓ) = resetCurrent2 p_D ℓ κ δ (δ * ℓ) := by
  rw [resetCurrent1_eq_deltaB hℓ hδ0, resetCurrent2_eq_deltaB hℓ hδ1]

theorem resetDensityDeriv_jump_apex {p_D ℓ κ δ : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    resetDensity1Deriv p_D ℓ κ δ (δ * ℓ) - resetDensity2Deriv p_D ℓ κ δ (δ * ℓ) =
      -(κ / (ℓ * δ * (1 - δ)) * resetDensity1 p_D ℓ κ δ (δ * ℓ)) := by
  have hc : resetCurrent1 p_D ℓ κ δ (δ * ℓ) = resetCurrent2 p_D ℓ κ δ (δ * ℓ) :=
    resetCurrent_apex hℓ hδ0 hδ1
  have hp : resetDensity1 p_D ℓ κ δ (δ * ℓ) = resetDensity2 p_D ℓ κ δ (δ * ℓ) :=
    resetDensity_apex hℓ hκ hδ0 hδ1
  rw [resetCurrent1, resetCurrent2] at hc
  have hg := dimlessGrad1_sub_dimlessGrad2 (κ := κ) hℓ hδ0 hδ1
  rw [← hp] at hc
  linear_combination -hc - resetDensity1 p_D ℓ κ δ (δ * ℓ) * hg

/-- Origin jump condition `eq:jumpcondition_R_main`:
$\tilde{P}_R^{[1]\prime}(0^+) - \tilde{P}_R^{[2]\prime}(\ell^-) =
\tilde{J}_R^{[2]}(\ell^-) - \tilde{J}_R^{[1]}(0^+) = p_D$. -/
theorem resetDensity_origin_jump {p_D ℓ κ δ : ℝ}
    (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    (resetDensity1Deriv p_D ℓ κ δ 0 - resetDensity2Deriv p_D ℓ κ δ ℓ =
        resetCurrent2 p_D ℓ κ δ ℓ - resetCurrent1 p_D ℓ κ δ 0) ∧
      (resetCurrent2 p_D ℓ κ δ ℓ - resetCurrent1 p_D ℓ κ δ 0 = p_D) := by
  have hbc0 : resetDensity1 p_D ℓ κ δ 0 = 0 := resetDensity1_zero p_D ℓ κ δ
  have hbcL : resetDensity2 p_D ℓ κ δ ℓ = 0 := resetDensity2_length hℓ hδ1
  have h_deriv_eq :
      resetDensity1Deriv p_D ℓ κ δ 0 - resetDensity2Deriv p_D ℓ κ δ ℓ =
        resetCurrent2 p_D ℓ κ δ ℓ - resetCurrent1 p_D ℓ κ δ 0 := by
    rw [resetCurrent1, resetCurrent2, hbc0, hbcL]
    ring
  have h_val : resetCurrent2 p_D ℓ κ δ ℓ - resetCurrent1 p_D ℓ κ δ 0 = p_D := by
    rw [resetCurrent2_eq_deltaB hℓ hδ1, resetCurrent1_eq_deltaB hℓ hδ0,
      diffCurrent_length p_D ℓ hℓ, diffCurrent_zero p_D ℓ hℓ]
    ring
  exact ⟨h_deriv_eq, h_val⟩

/-- Uniqueness of the four integration constants `(A₁, B₁, A₂, B₂)` satisfying the absorbing BCs
`subeq:PBC_Resetting_dimensionless` and apex continuity `eq:Continuity_dimensionless_Resetting`. -/
theorem resetConstants_unique {p_D ℓ κ δ A₁ B₁ A₂ B₂ : ℝ}
    (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0)
    (hbc0 : resetParticular1 p_D ℓ κ δ 0 + A₁ * Real.exp (-dimlessGrad1 κ ℓ δ * 0) + B₁ = 0)
    (hbcL : resetParticular2 p_D ℓ κ δ ℓ + A₂ * Real.exp (-dimlessGrad2 κ ℓ δ * ℓ) + B₂ = 0)
    (hcont :
      resetParticular1 p_D ℓ κ δ (δ * ℓ) +
          A₁ * Real.exp (-dimlessGrad1 κ ℓ δ * (δ * ℓ)) + B₁ =
        resetParticular2 p_D ℓ κ δ (δ * ℓ) +
          A₂ * Real.exp (-dimlessGrad2 κ ℓ δ * (δ * ℓ)) + B₂)
    (hcurr :
      -diffCurrent p_D ℓ (δ * ℓ) - dimlessGrad1 κ ℓ δ * B₁ =
        -diffCurrent p_D ℓ (δ * ℓ) - dimlessGrad2 κ ℓ δ * B₂) :
    A₁ = resetConstA1 p_D ℓ κ δ ∧ B₁ = resetConstB1 p_D ℓ κ δ ∧
      A₂ = resetConstA2 p_D ℓ κ δ ∧ B₂ = resetConstB2 p_D ℓ κ δ := by
  have hB_rel : B₂ = -(1 - δ) / δ * B₁ := by
    rw [dimlessGrad1_def, dimlessGrad2_def] at hcurr
    have h1 : κ / (δ * ℓ) * B₁ = -κ / ((1 - δ) * ℓ) * B₂ := by linarith
    have hkℓ : κ / ℓ ≠ 0 := div_ne_zero hκ hℓ
    have h2 : (κ / ℓ) * (B₁ / δ) = (κ / ℓ) * (-B₂ / (1 - δ)) := by
      calc (κ / ℓ) * (B₁ / δ) = κ / (δ * ℓ) * B₁ := by ring
        _ = -κ / ((1 - δ) * ℓ) * B₂ := h1
        _ = (κ / ℓ) * (-B₂ / (1 - δ)) := by field_simp [hℓ, hδ1]
    have hB : B₁ / δ = -B₂ / (1 - δ) := mul_left_cancel₀ hkℓ h2
    field_simp [hδ0, hδ1] at hB ⊢
    linarith
  have hB_diff : B₁ - B₂ = B₁ / δ := by
    rw [hB_rel]
    field_simp [hδ0]
    ring
  have hA1_eq : A₁ = -resetParticular1 p_D ℓ κ δ 0 - B₁ := by
    simp only [mul_zero, Real.exp_zero, mul_one] at hbc0
    linarith
  have hexpL : -dimlessGrad2 κ ℓ δ * ℓ = κ / (1 - δ) := by
    rw [dimlessGrad2_def]
    field_simp [hℓ, hδ1]
  have hA2_eq : A₂ = Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - B₂) := by
    rw [hexpL] at hbcL
    have hmul := congrArg (· * Real.exp (-κ / (1 - δ))) (by linarith :
      A₂ * Real.exp (κ / (1 - δ)) = -resetParticular2 p_D ℓ κ δ ℓ - B₂)
    have hexp0 : Real.exp (κ / (1 - δ)) * Real.exp (-κ / (1 - δ)) = 1 := by
      rw [← Real.exp_add]
      have h0 : κ / (1 - δ) + -κ / (1 - δ) = 0 := by ring
      rw [h0, Real.exp_zero]
    calc A₂ = A₂ * (Real.exp (κ / (1 - δ)) * Real.exp (-κ / (1 - δ))) := by rw [hexp0, mul_one]
      _ = A₂ * Real.exp (κ / (1 - δ)) * Real.exp (-κ / (1 - δ)) := by ring
      _ = (-resetParticular2 p_D ℓ κ δ ℓ - B₂) * Real.exp (-κ / (1 - δ)) := hmul
      _ = Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - B₂) := by ring
  have hexp1 : -dimlessGrad1 κ ℓ δ * (δ * ℓ) = -κ := by
    rw [dimlessGrad1_def]; field_simp [hδ0, hℓ]
  have hexp2 : -dimlessGrad2 κ ℓ δ * (δ * ℓ) = δ * κ / (1 - δ) := by
    rw [dimlessGrad2_def]; field_simp [hδ1, hℓ]
  have hexp_comb :
      Real.exp (-κ / (1 - δ)) * Real.exp (δ * κ / (1 - δ)) = Real.exp (-κ) := by
    rw [← Real.exp_add]; congr 1; field_simp [hδ1]; ring
  rw [hexp1, hexp2, hA1_eq, hA2_eq] at hcont
  have h1mexp : 1 - Real.exp (-κ) ≠ 0 :=
    sub_ne_zero.mpr (ne_comm.mp (mt (Real.exp_eq_one_iff (-κ)).mp (neg_ne_zero.mpr hκ)))
  have h_comb : (1 - Real.exp (-κ)) * (B₁ - B₂) =
      Real.exp (-κ) * (resetParticular1 p_D ℓ κ δ 0 - resetParticular2 p_D ℓ κ δ ℓ) -
        (resetParticular1 p_D ℓ κ δ (δ * ℓ) - resetParticular2 p_D ℓ κ δ (δ * ℓ)) := by
    have hmulA2 :
        Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - B₂) *
            Real.exp (δ * κ / (1 - δ)) =
          Real.exp (-κ) * (-resetParticular2 p_D ℓ κ δ ℓ - B₂) := by
      calc Real.exp (-κ / (1 - δ)) * (-resetParticular2 p_D ℓ κ δ ℓ - B₂) *
              Real.exp (δ * κ / (1 - δ))
          = (Real.exp (-κ / (1 - δ)) * Real.exp (δ * κ / (1 - δ))) *
              (-resetParticular2 p_D ℓ κ δ ℓ - B₂) := by ring
        _ = Real.exp (-κ) * (-resetParticular2 p_D ℓ κ δ ℓ - B₂) := by rw [hexp_comb]
    rw [hmulA2] at hcont
    linarith
  have hB1 : B₁ = resetConstB1 p_D ℓ κ δ := by
    rw [hB_diff] at h_comb
    rw [resetConstB1, resetDeltaB]
    have h2 := congrArg (· * δ / (1 - Real.exp (-κ))) h_comb
    field_simp [hδ0, h1mexp] at h2 ⊢
    linarith
  have hB2 : B₂ = resetConstB2 p_D ℓ κ δ := by
    rw [hB1, resetConstB1] at hB_rel
    rw [hB_rel, resetConstB2]
    field_simp [hδ0]
  have hA1 : A₁ = resetConstA1 p_D ℓ κ δ := by rw [hA1_eq, hB1, resetConstA1]
  have hA2 : A₂ = resetConstA2 p_D ℓ κ δ := by rw [hA2_eq, hB2, resetConstA2]
  exact ⟨hA1, hB1, hA2, hB2⟩

theorem continuousOn_resetDensity {p_D ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContinuousOn (resetDensity p_D ℓ κ δ) (Set.Icc 0 ℓ) := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hc1 : ContinuousOn (resetDensity p_D ℓ κ δ) (Set.Icc 0 (δ * ℓ)) := by
    refine (continuous_resetDensity1 p_D ℓ κ δ).continuousOn.congr ?_
    intro x hx
    rw [resetDensity]
    split_ifs with hlt
    · rfl
    · have hxeq : x = δ * ℓ := le_antisymm hx.2 (not_lt.mp hlt)
      rw [hxeq, resetDensity_apex hℓ.ne' hκ.ne' hδ0.ne' h1δ]
  have hc2 : ContinuousOn (resetDensity p_D ℓ κ δ) (Set.Icc (δ * ℓ) ℓ) := by
    refine (continuous_resetDensity2 p_D ℓ κ δ).continuousOn.congr ?_
    intro x hx
    rw [resetDensity]
    split_ifs with hlt
    · exfalso; exact (not_lt.mpr hx.1) hlt
    · rfl
  have h_union := hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  refine h_union.mono ?_
  intro x hx
  rcases le_or_gt x (δ * ℓ) with hle | hgt
  · exact Or.inl ⟨hx.1, hle⟩
  · exact Or.inr ⟨hgt.le, hx.2⟩

end

end Papers.arxiv_2405_10698
