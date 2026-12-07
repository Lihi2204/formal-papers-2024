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

public import Papers.arxiv_2405_10698.SteadyStateDensities

/-!
# Resetting-Phase Mean First-Passage Time, Normalization Equivalence, and Stop-and-Start Model

Formalizes Appendices C, D, and E of `arXiv:2405.10698v2`:
1. Appendix E (`App:Sec:ResettingMFPT`): dimensionless MFPT $\tilde{T}_R(\tilde{x})$, backward
   Kolmogorov ODEs `(E1)`, absorbing BCs `(E2)`, apex $C^1$ matching `(E3)`, strict positivity on
   $(0, \ell)$, and $r$-independence of $T_R(x)$.
2. Appendix D (`app:sec:RelatingNormalisationConditions`): integration-by-parts identity
   $p_R = \int_0^\ell \tilde{P}_D(\tilde{x})\tilde{T}_R(\tilde{x})\,d\tilde{x}$ and equivalence
   between $p_D + p_R = 1$ and the MFPT renewal normalization formula.
3. Appendix C (`App:Sec:DeterministicRatchetModel`): regularized stop-and-start Fokker-Planck
   equations `(C2a)`--`(C2d)` with $\alpha = D_R / D_0$, modified jump condition `(C3)`, exact
   $\alpha = 1$ Boltzmann equilibrium construction, and explicit non-vacuity witness.

## Source correspondence

* Appendix C (`App:Sec:DeterministicRatchetModel`): `eq:FPequation_StopStartModel_nondimensional`,
  `eq:modified_jump_condition`.
* Appendix D (`app:sec:RelatingNormalisationConditions`):
  `eq:secondstep`--`eq:pR_Expression_appendix`, and
  `eq:NormalisationCondition`--`eq:NormalisationCondition_MFPT`.
* Appendix E (`App:Sec:ResettingMFPT`): `eq:MFPT_ResettingPhase`--`eq:MFPT_FinalExpression`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

private lemma exp_sub_one_ne_zero_of_ne {κ : ℝ} (hκ : κ ≠ 0) : Real.exp κ - 1 ≠ 0 :=
  sub_ne_zero.mpr (mt (Real.exp_eq_one_iff κ).mp hκ)

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
  simpa using ((hasDerivAt_id x).const_mul c).exp

/-! ### Appendix E: Resetting-phase mean first-passage time -/

/-- Region-1 dimensionless MFPT $\tilde{T}_R^{[1]}(\tilde{x})$ for
$0 \le \tilde{x} < \delta\ell$. -/
noncomputable def dimlessMFPT1 (ℓ κ δ x : ℝ) : ℝ :=
  (ℓ * δ / (κ ^ 2 * (Real.exp κ - 1))) *
    (ℓ * (1 - δ) * Real.exp (-κ) * (Real.exp (κ / (ℓ * δ) * x) - 1) +
      κ * x * (Real.exp κ - 1) -
      ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 - κ + δ * (2 * κ - 1)))

theorem dimlessMFPT1_def (ℓ κ δ x : ℝ) : dimlessMFPT1 ℓ κ δ x =
    (ℓ * δ / (κ ^ 2 * (Real.exp κ - 1))) *
      (ℓ * (1 - δ) * Real.exp (-κ) * (Real.exp (κ / (ℓ * δ) * x) - 1) +
        κ * x * (Real.exp κ - 1) -
        ℓ * (Real.exp (κ / (ℓ * δ) * x) - 1) * (1 - κ + δ * (2 * κ - 1))) := by rfl

/-- Region-2 dimensionless MFPT $\tilde{T}_R^{[2]}(\tilde{x})$ for
$\delta\ell \le \tilde{x} < \ell$. -/
noncomputable def dimlessMFPT2 (ℓ κ δ x : ℝ) : ℝ :=
  (ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1))) *
    (ℓ * δ * (Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) - Real.exp (-κ)) +
      Real.exp κ * κ * (ℓ - x) -
      ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) * (δ + κ - 2 * δ * κ) +
      (x * κ + ℓ * δ * (1 - 2 * κ)))

theorem dimlessMFPT2_def (ℓ κ δ x : ℝ) : dimlessMFPT2 ℓ κ δ x =
    (ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1))) *
      (ℓ * δ * (Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) - Real.exp (-κ)) +
        Real.exp κ * κ * (ℓ - x) -
        ℓ * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) * (δ + κ - 2 * δ * κ) +
        (x * κ + ℓ * δ * (1 - 2 * κ))) := by rfl

/-- Piecewise dimensionless MFPT $\tilde{T}_R(\tilde{x})$ on $[0, \ell]$. -/
noncomputable def dimlessMFPT (ℓ κ δ x : ℝ) : ℝ :=
  if x < δ * ℓ then dimlessMFPT1 ℓ κ δ x else dimlessMFPT2 ℓ κ δ x

@[simp]
theorem dimlessMFPT_apply (ℓ κ δ x : ℝ) : dimlessMFPT ℓ κ δ x =
    if x < δ * ℓ then dimlessMFPT1 ℓ κ δ x else dimlessMFPT2 ℓ κ δ x := by rfl

/-- Spatial derivative $\partial_{\tilde{x}} \tilde{T}_R^{[1]}(\tilde{x})$. -/
noncomputable def dimlessMFPT1Deriv (ℓ κ δ x : ℝ) : ℝ :=
  (ℓ / (κ * (Real.exp κ - 1))) * (δ * (Real.exp κ - 1) +
    ((1 - δ) * Real.exp (-κ) - (1 - κ + δ * (2 * κ - 1))) * Real.exp (κ / (ℓ * δ) * x))

theorem dimlessMFPT1Deriv_def (ℓ κ δ x : ℝ) : dimlessMFPT1Deriv ℓ κ δ x =
    (ℓ / (κ * (Real.exp κ - 1))) * (δ * (Real.exp κ - 1) +
      ((1 - δ) * Real.exp (-κ) - (1 - κ + δ * (2 * κ - 1))) * Real.exp (κ / (ℓ * δ) * x)) := by rfl

/-- Spatial derivative $\partial_{\tilde{x}} \tilde{T}_R^{[2]}(\tilde{x})$. -/
noncomputable def dimlessMFPT2Deriv (ℓ κ δ x : ℝ) : ℝ :=
  (ℓ / (κ * (Real.exp κ - 1))) * (-δ * Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) -
    (1 - δ) * (Real.exp κ - 1) +
    (δ + κ - 2 * δ * κ) * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)))

theorem dimlessMFPT2Deriv_def (ℓ κ δ x : ℝ) : dimlessMFPT2Deriv ℓ κ δ x =
    (ℓ / (κ * (Real.exp κ - 1))) * (-δ * Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) -
      (1 - δ) * (Real.exp κ - 1) +
      (δ + κ - 2 * δ * κ) * Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ))) := by rfl

theorem continuous_dimlessMFPT1 (ℓ κ δ : ℝ) : Continuous (dimlessMFPT1 ℓ κ δ) := by
  rw [funext (dimlessMFPT1_def ℓ κ δ)]; continuity

theorem continuous_dimlessMFPT2 (ℓ κ δ : ℝ) : Continuous (dimlessMFPT2 ℓ κ δ) := by
  rw [funext (dimlessMFPT2_def ℓ κ δ)]; continuity

theorem continuous_dimlessMFPT1Deriv (ℓ κ δ : ℝ) : Continuous (dimlessMFPT1Deriv ℓ κ δ) := by
  rw [funext (dimlessMFPT1Deriv_def ℓ κ δ)]; continuity

theorem continuous_dimlessMFPT2Deriv (ℓ κ δ : ℝ) : Continuous (dimlessMFPT2Deriv ℓ κ δ) := by
  rw [funext (dimlessMFPT2Deriv_def ℓ κ δ)]; continuity

private lemma hasDerivAt_mfpt2_exp1 (ℓ κ δ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * ((t / ℓ - δ) / (1 - δ))))
      (Real.exp (-κ * ((x / ℓ - δ) / (1 - δ))) * (-κ * (1 / ℓ / (1 - δ)))) x :=
  (((((hasDerivAt_id x).div_const ℓ).sub_const δ).div_const (1 - δ)).const_mul (-κ)).exp

private lemma hasDerivAt_mfpt2_exp2 (ℓ κ δ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (κ - (κ / (1 - δ)) * (t / ℓ - δ)))
      (Real.exp (κ - (κ / (1 - δ)) * (x / ℓ - δ)) * (-(κ / (1 - δ) * (1 / ℓ)))) x :=
  (((((hasDerivAt_id x).div_const ℓ).sub_const δ).const_mul (κ / (1 - δ))).const_sub κ).exp

theorem hasDerivAt_dimlessMFPT1 {ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) :
    HasDerivAt (dimlessMFPT1 ℓ κ δ) (dimlessMFPT1Deriv ℓ κ δ x) x := by
  have hexp := exp_sub_one_ne_zero_of_ne hκ
  have hd_sub := (hasDerivAt_exp_mul (κ / (ℓ * δ)) x).sub_const 1
  have hd_t2 := ((hasDerivAt_id x).const_mul κ).mul_const (Real.exp κ - 1)
  have hd_all := (((hd_sub.const_mul (ℓ * (1 - δ) * Real.exp (-κ))).fun_add hd_t2).fun_sub
    ((hd_sub.const_mul ℓ).mul_const (1 - κ + δ * (2 * κ - 1)))).const_mul
    (ℓ * δ / (κ ^ 2 * (Real.exp κ - 1)))
  refine hd_all.congr_deriv ?_
  rw [dimlessMFPT1Deriv_def]; field_simp [hℓ, hκ, hδ0, hexp]; ring

theorem hasDerivAt_dimlessMFPT2 {ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    HasDerivAt (dimlessMFPT2 ℓ κ δ) (dimlessMFPT2Deriv ℓ κ δ x) x := by
  have hexp := exp_sub_one_ne_zero_of_ne hκ
  have hd_t1 := ((hasDerivAt_mfpt2_exp1 ℓ κ δ x).sub_const (Real.exp (-κ))).const_mul (ℓ * δ)
  have hd_t2 := ((hasDerivAt_id x).const_sub ℓ).const_mul (Real.exp κ * κ)
  have hd_t3 := ((hasDerivAt_mfpt2_exp2 ℓ κ δ x).const_mul ℓ).mul_const (δ + κ - 2 * δ * κ)
  have hd_t4 := ((hasDerivAt_id x).mul_const κ).add_const (ℓ * δ * (1 - 2 * κ))
  have hd_all := (((hd_t1.fun_add hd_t2).fun_sub hd_t3).fun_add hd_t4).const_mul
    (ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1)))
  refine hd_all.congr_deriv ?_
  rw [dimlessMFPT2Deriv_def]; field_simp [hℓ, hκ, hδ1, hexp]; ring

/-- Region-1 backward Kolmogorov ODE satisfied by $\tilde{T}_R^{[1]}$. -/
theorem hasDerivAt_dimlessMFPT1Deriv {ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) :
    HasDerivAt (dimlessMFPT1Deriv ℓ κ δ)
      (dimlessGrad1 κ ℓ δ * dimlessMFPT1Deriv ℓ κ δ x - 1) x := by
  have hexp := exp_sub_one_ne_zero_of_ne hκ
  have hd_all := (((hasDerivAt_exp_mul (κ / (ℓ * δ)) x).const_mul
    ((1 - δ) * Real.exp (-κ) - (1 - κ + δ * (2 * κ - 1)))).const_add
      (δ * (Real.exp κ - 1))).const_mul (ℓ / (κ * (Real.exp κ - 1)))
  refine hd_all.congr_deriv ?_
  rw [dimlessGrad1_def, dimlessMFPT1Deriv_def]; field_simp [hℓ, hκ, hδ0, hexp]; ring

/-- Region-2 backward Kolmogorov ODE satisfied by $\tilde{T}_R^{[2]}$. -/
theorem hasDerivAt_dimlessMFPT2Deriv {ℓ κ δ x : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    HasDerivAt (dimlessMFPT2Deriv ℓ κ δ)
      (dimlessGrad2 κ ℓ δ * dimlessMFPT2Deriv ℓ κ δ x - 1) x := by
  have hexp := exp_sub_one_ne_zero_of_ne hκ
  have hd_all := ((((hasDerivAt_mfpt2_exp1 ℓ κ δ x).const_mul (-δ)).sub_const
    ((1 - δ) * (Real.exp κ - 1))).fun_add
      ((hasDerivAt_mfpt2_exp2 ℓ κ δ x).const_mul (δ + κ - 2 * δ * κ))).const_mul
    (ℓ / (κ * (Real.exp κ - 1)))
  refine hd_all.congr_deriv ?_
  rw [dimlessGrad2_def, dimlessMFPT2Deriv_def]; field_simp [hℓ, hκ, hδ1, hexp]; ring

/-- Absorbing boundary condition $\tilde{T}_R^{[1]}(0) = 0$. -/
theorem dimlessMFPT1_zero (ℓ κ δ : ℝ) : dimlessMFPT1 ℓ κ δ 0 = 0 := by simp [dimlessMFPT1_def]

/-- Absorbing boundary condition $\tilde{T}_R^{[2]}(\ell) = 0$. -/
theorem dimlessMFPT2_length {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ1 : 1 - δ ≠ 0) :
    dimlessMFPT2 ℓ κ δ ℓ = 0 := by
  rw [dimlessMFPT2_def]
  have h1 : (ℓ / ℓ - δ) / (1 - δ) = 1 := by rw [div_self hℓ, div_self hδ1]
  have h2 : κ - (κ / (1 - δ)) * (ℓ / ℓ - δ) = 0 := by
    rw [div_self hℓ]; field_simp [hδ1]; ring
  rw [h1, h2, mul_one, Real.exp_zero]; ring

private lemma mfpt_apex_exps {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) :
    κ / (ℓ * δ) * (δ * ℓ) = κ ∧ (δ * ℓ / ℓ - δ) / (1 - δ) = 0 ∧
      κ - (κ / (1 - δ)) * (δ * ℓ / ℓ - δ) = κ := by
  refine ⟨by field_simp [hℓ, hδ0], ?_, ?_⟩
  · rw [mul_div_cancel_right₀ δ hℓ, sub_self, zero_div]
  · rw [mul_div_cancel_right₀ δ hℓ, sub_self, mul_zero, sub_zero]

/-- Apex continuity $\tilde{T}_R^{[1]}(\delta\ell) = \tilde{T}_R^{[2]}(\delta\ell)$. -/
theorem dimlessMFPT_apex {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) :
    dimlessMFPT1 ℓ κ δ (δ * ℓ) = dimlessMFPT2 ℓ κ δ (δ * ℓ) := by
  have hexp := exp_sub_one_ne_zero_of_ne hκ
  obtain ⟨he1, he2, he3⟩ := mfpt_apex_exps (κ := κ) hℓ hδ0
  rw [dimlessMFPT1_def, dimlessMFPT2_def, he1, he2, he3, mul_zero, Real.exp_zero, Real.exp_neg]
  field_simp [hℓ, hκ, hδ0, hexp, Real.exp_ne_zero κ]; ring

/-- Apex derivative continuity $\tilde{T}_R^{[1]\prime}(\delta\ell) =
\tilde{T}_R^{[2]\prime}(\delta\ell)$. -/
theorem dimlessMFPTDeriv_apex {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) :
    dimlessMFPT1Deriv ℓ κ δ (δ * ℓ) = dimlessMFPT2Deriv ℓ κ δ (δ * ℓ) := by
  have hexp := exp_sub_one_ne_zero_of_ne hκ
  obtain ⟨he1, he2, he3⟩ := mfpt_apex_exps (κ := κ) hℓ hδ0
  rw [dimlessMFPT1Deriv_def, dimlessMFPT2Deriv_def, he1, he2, he3, mul_zero, Real.exp_zero,
    Real.exp_neg]
  field_simp [hℓ, hκ, hδ0, hexp, Real.exp_ne_zero κ]; ring

private lemma dimlessMFPT_eqOn_left {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hκ : κ ≠ 0) (hδ0 : δ ≠ 0) :
    Set.EqOn (dimlessMFPT ℓ κ δ) (dimlessMFPT1 ℓ κ δ) (Set.Icc 0 (δ * ℓ)) := fun x hx ↦ by
  rw [dimlessMFPT_apply]; split_ifs with hlt
  · rfl
  · rw [le_antisymm hx.2 (not_lt.mp hlt), dimlessMFPT_apex hℓ hκ hδ0]

private lemma dimlessMFPT_eqOn_right (ℓ κ δ : ℝ) :
    Set.EqOn (dimlessMFPT ℓ κ δ) (dimlessMFPT2 ℓ κ δ) (Set.Icc (δ * ℓ) ℓ) := fun x hx ↦ by
  rw [dimlessMFPT_apply]; split_ifs with hlt
  · exact False.elim ((not_lt.mpr hx.1) hlt)
  · rfl

theorem continuousOn_dimlessMFPT {ℓ κ δ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    ContinuousOn (dimlessMFPT ℓ κ δ) (Set.Icc 0 ℓ) := by
  have hc1 := (continuous_dimlessMFPT1 ℓ κ δ).continuousOn.congr
    (dimlessMFPT_eqOn_left hℓ.ne' hκ.ne' hδ0.ne')
  have hc2 := (continuous_dimlessMFPT2 ℓ κ δ).continuousOn.congr
    (dimlessMFPT_eqOn_right ℓ κ δ)
  refine (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono fun x hx ↦ ?_
  rcases le_or_gt x (δ * ℓ) with hle | hgt
  · exact Or.inl ⟨hx.1, hle⟩
  · exact Or.inr ⟨hgt.le, hx.2⟩

/-- Strict positivity $\tilde{T}_R(\tilde{x}) > 0$ on $(0, \ell)$, proved via
`piecewise_ode_positivity_and_flux`. -/
theorem dimlessMFPT_pos {ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ∈ Set.Ioo 0 ℓ) :
    0 < dimlessMFPT ℓ κ δ x := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hode := piecewise_ode_positivity_and_flux
    (u₁ := dimlessMFPT1 ℓ κ δ) (u₂ := dimlessMFPT2 ℓ κ δ)
    (u₁' := dimlessMFPT1Deriv ℓ κ δ) (u₂' := dimlessMFPT2Deriv ℓ κ δ)
    (q := fun _ ↦ (1 : ℝ)) (c₁ := -dimlessGrad1 κ ℓ δ) (c₂ := -dimlessGrad2 κ ℓ δ)
    (m := δ * ℓ) (L := ℓ) (K := 0) (mul_pos hδ0 hℓ) (mul_lt_of_lt_one_left hℓ hδ1) le_rfl
    (continuous_dimlessMFPT1 ℓ κ δ).continuousOn (continuous_dimlessMFPT2 ℓ κ δ).continuousOn
    (continuous_dimlessMFPT1Deriv ℓ κ δ).continuousOn
    (continuous_dimlessMFPT2Deriv ℓ κ δ).continuousOn
    (fun _ _ ↦ hasDerivAt_dimlessMFPT1 hℓ.ne' hκ.ne' hδ0.ne')
    (fun _ _ ↦ hasDerivAt_dimlessMFPT2 hℓ.ne' hκ.ne' h1δ)
    (fun y _ ↦ by simpa using hasDerivAt_dimlessMFPT1Deriv (x := y) hℓ.ne' hκ.ne' hδ0.ne')
    (fun y _ ↦ by simpa using hasDerivAt_dimlessMFPT2Deriv (x := y) hℓ.ne' hκ.ne' h1δ)
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    (dimlessMFPT1_zero ℓ κ δ) (dimlessMFPT2_length hℓ.ne' h1δ)
    (dimlessMFPT_apex hℓ.ne' hκ.ne' hδ0.ne')
    (by rw [dimlessMFPTDeriv_apex hℓ.ne' hκ.ne' hδ0.ne']; simp)
  rw [dimlessMFPT_apply]; split_ifs with hlt
  · exact hode.1 x ⟨hx.1, hlt⟩
  · exact hode.2.1 x ⟨not_lt.mp hlt, hx.2.le⟩ hx.2

theorem dimlessMFPT_nonneg {ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ∈ Set.Icc 0 ℓ) :
    0 ≤ dimlessMFPT ℓ κ δ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [dimlessMFPT_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h (mul_pos hδ0 hℓ)),
      dimlessMFPT1_zero]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxL
    · rw [dimlessMFPT_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt.mpr (mul_le_of_le_one_left hℓ.le
          hδ1.le)) h), dimlessMFPT2_length hℓ.ne' (sub_pos.mpr hδ1).ne']
    · exact (dimlessMFPT_pos hℓ hκ hδ0 hδ1 ⟨hx0, hxL⟩).le

/-- Scaling homogeneity $\tilde{T}_R(s\ell, \kappa, \delta, s\tilde{x}) =
s^2 \tilde{T}_R(\ell, \kappa, \delta, \tilde{x})$ for any $s > 0$. -/
theorem dimlessMFPT_scale {s : ℝ} (hs : 0 < s) (ℓ κ δ x : ℝ) :
    dimlessMFPT (s * ℓ) κ δ (s * x) = s ^ 2 * dimlessMFPT ℓ κ δ x := by
  have h1 : dimlessMFPT1 (s * ℓ) κ δ (s * x) = s ^ 2 * dimlessMFPT1 ℓ κ δ x := by
    rw [dimlessMFPT1_def, dimlessMFPT1_def]
    have hexp : κ / (s * ℓ * δ) * (s * x) = κ / (ℓ * δ) * x := by
      by_cases hℓδ : ℓ * δ = 0
      · simp [hℓδ, show s * ℓ * δ = 0 by linear_combination s * hℓδ]
      · field_simp [hs.ne', hℓδ]
    rw [hexp]; ring
  have h2 : dimlessMFPT2 (s * ℓ) κ δ (s * x) = s ^ 2 * dimlessMFPT2 ℓ κ δ x := by
    rw [dimlessMFPT2_def, dimlessMFPT2_def, mul_div_mul_left x ℓ hs.ne']; ring
  have hcmp : s * x < δ * (s * ℓ) ↔ x < δ * ℓ := by
    rw [show δ * (s * ℓ) = s * (δ * ℓ) by ring]; exact mul_lt_mul_iff_of_pos_left hs
  by_cases h : x < δ * ℓ
  · simp [dimlessMFPT_apply, hcmp.mpr h, h, h1]
  · simp [dimlessMFPT_apply, mt hcmp.mp h, h, h2]

/-- Dimensionful resetting-phase mean first-passage time $T_R(x)$. -/
noncomputable def dimfulMFPT (L a h D₀ x : ℝ) : ℝ :=
  (1 / 1) * dimlessMFPT (rescaledLength L D₀ 1) (couplingStrength h D₀)
    (asymmetryParam a L) (x / diffLengthScale D₀ 1)

theorem dimfulMFPT_def (L a h D₀ x : ℝ) : dimfulMFPT L a h D₀ x =
    (1 / 1) * dimlessMFPT (rescaledLength L D₀ 1) (couplingStrength h D₀)
      (asymmetryParam a L) (x / diffLengthScale D₀ 1) := by rfl

/-- Rate-independence of the dimensionful MFPT: $\tau \tilde{T}_R(\tilde{x}) = T_R(x)$ for any
resetting rate $r > 0$. -/
theorem dimfulMFPT_eq_of_rate {L a h D₀ r x : ℝ} (hr : 0 < r) (hD : 0 < D₀) :
    meanResetWaitTime r *
      dimlessMFPT (rescaledLength L D₀ r) (couplingStrength h D₀)
        (asymmetryParam a L) (x / diffLengthScale D₀ r) =
      dimfulMFPT L a h D₀ x := by
  have hσr := (diffLengthScale_pos hD hr).ne'
  have hsr_pos := Real.sqrt_pos.mpr hr
  have hσ_rel : diffLengthScale D₀ 1 = Real.sqrt r * diffLengthScale D₀ r := by
    rw [diffLengthScale_def, diffLengthScale_def, div_one, Real.sqrt_div hD.le]
    field_simp [hsr_pos.ne']
  have hℓ_rel : rescaledLength L D₀ r = Real.sqrt r * rescaledLength L D₀ 1 := by
    rw [rescaledLength_def, rescaledLength_def, hσ_rel]; field_simp [hσr, hsr_pos.ne']
  have hx_rel : x / diffLengthScale D₀ r = Real.sqrt r * (x / diffLengthScale D₀ 1) := by
    rw [hσ_rel]; field_simp [hσr, hsr_pos.ne']
  rw [hℓ_rel, hx_rel, dimlessMFPT_scale hsr_pos, Real.sq_sqrt hr.le, meanResetWaitTime_def,
    dimfulMFPT_def]
  field_simp [hr.ne']

/-! ### Appendix D: Equivalence of normalization conditions -/

private lemma hasDerivAt_appendixD_aux1 (p_D : ℝ) {ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) :
    HasDerivAt (fun t ↦ dimlessMFPT1 ℓ κ δ t *
        (resetDensity1Deriv p_D ℓ κ δ t + dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ t) -
        dimlessMFPT1Deriv ℓ κ δ t * resetDensity1 p_D ℓ κ δ t)
      (resetDensity1 p_D ℓ κ δ x - diffDensity p_D ℓ x * dimlessMFPT1 ℓ κ δ x) x := by
  have hP := hasDerivAt_resetDensity1 (p_D := p_D) (x := x) hℓ hκ hδ0
  have hJ : HasDerivAt (fun t ↦ resetDensity1Deriv p_D ℓ κ δ t +
      dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ t) (-diffDensity p_D ℓ x) x :=
    ((hasDerivAt_resetDensity1Deriv (p_D := p_D) (x := x) hℓ hκ hδ0).fun_add
      (hP.const_mul (dimlessGrad1 κ ℓ δ))).congr_deriv (by ring)
  refine (((hasDerivAt_dimlessMFPT1 hℓ.ne' hκ.ne' hδ0.ne').mul hJ).fun_sub
    ((hasDerivAt_dimlessMFPT1Deriv hℓ.ne' hκ.ne' hδ0.ne').mul hP)).congr_deriv ?_
  ring

private lemma hasDerivAt_appendixD_aux2 (p_D : ℝ) {ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ1 : δ < 1) :
    HasDerivAt (fun t ↦ dimlessMFPT2 ℓ κ δ t *
        (resetDensity2Deriv p_D ℓ κ δ t + dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ t) -
        dimlessMFPT2Deriv ℓ κ δ t * resetDensity2 p_D ℓ κ δ t)
      (resetDensity2 p_D ℓ κ δ x - diffDensity p_D ℓ x * dimlessMFPT2 ℓ κ δ x) x := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hP := hasDerivAt_resetDensity2 (p_D := p_D) (x := x) hℓ hκ hδ1
  have hJ : HasDerivAt (fun t ↦ resetDensity2Deriv p_D ℓ κ δ t +
      dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ t) (-diffDensity p_D ℓ x) x :=
    ((hasDerivAt_resetDensity2Deriv (p_D := p_D) (x := x) hℓ hκ hδ1).fun_add
      (hP.const_mul (dimlessGrad2 κ ℓ δ))).congr_deriv (by ring)
  refine (((hasDerivAt_dimlessMFPT2 hℓ.ne' hκ.ne' h1δ).mul hJ).fun_sub
    ((hasDerivAt_dimlessMFPT2Deriv hℓ.ne' hκ.ne' h1δ).mul hP)).congr_deriv ?_
  ring

/-- Integration-by-parts identity $p_R = \int_0^\ell \tilde{P}_D(\tilde{x}) \tilde{T}_R(\tilde{x})\,
d\tilde{x}$. -/
theorem resetProb_eq_integral_diffDensity_mul_mfpt (p_D : ℝ) {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x) +
        (∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x) =
      ∫ x in (0 : ℝ)..ℓ, diffDensity p_D ℓ x * dimlessMFPT ℓ κ δ x := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  let F1 : ℝ → ℝ := fun t ↦ dimlessMFPT1 ℓ κ δ t *
    (resetDensity1Deriv p_D ℓ κ δ t + dimlessGrad1 κ ℓ δ * resetDensity1 p_D ℓ κ δ t) -
    dimlessMFPT1Deriv ℓ κ δ t * resetDensity1 p_D ℓ κ δ t
  let F2 : ℝ → ℝ := fun t ↦ dimlessMFPT2 ℓ κ δ t *
    (resetDensity2Deriv p_D ℓ κ δ t + dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ t) -
    dimlessMFPT2Deriv ℓ κ δ t * resetDensity2 p_D ℓ κ δ t
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_appendixD_aux1 p_D hℓ hκ hδ0)
    (((continuous_resetDensity1 p_D ℓ κ δ).fun_sub
      ((continuous_diffDensity p_D ℓ).fun_mul
        (continuous_dimlessMFPT1 ℓ κ δ))).intervalIntegrable (0 : ℝ) (δ * ℓ))
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_appendixD_aux2 p_D hℓ hκ hδ1)
    (((continuous_resetDensity2 p_D ℓ κ δ).fun_sub
      ((continuous_diffDensity p_D ℓ).fun_mul
        (continuous_dimlessMFPT2 ℓ κ δ))).intervalIntegrable (δ * ℓ) ℓ)
  have hF1_zero : F1 0 = 0 := by simp [F1, dimlessMFPT1_zero, resetDensity1_zero]
  have hF2_len : F2 ℓ = 0 := by
    simp [F2, dimlessMFPT2_length hℓ.ne' h1δ, resetDensity2_length hℓ.ne' h1δ]
  have hF_apex : F1 (δ * ℓ) = F2 (δ * ℓ) := by
    have hP := resetDensity_apex (p_D := p_D) hℓ.ne' hκ.ne' hδ0.ne' h1δ
    have hjump := resetDensityDeriv_jump_apex (p_D := p_D) hℓ.ne' hκ.ne' hδ0.ne' h1δ
    rw [← dimlessGrad1_sub_dimlessGrad2 (κ := κ) hℓ.ne' hδ0.ne' h1δ] at hjump
    dsimp only [F1, F2]
    rw [dimlessMFPT_apex hℓ.ne' hκ.ne' hδ0.ne', dimlessMFPTDeriv_apex hℓ.ne' hκ.ne' hδ0.ne', hP,
      show resetDensity1Deriv p_D ℓ κ δ (δ * ℓ) +
          dimlessGrad1 κ ℓ δ * resetDensity2 p_D ℓ κ δ (δ * ℓ) =
        resetDensity2Deriv p_D ℓ κ δ (δ * ℓ) +
          dimlessGrad2 κ ℓ δ * resetDensity2 p_D ℓ κ δ (δ * ℓ) by rw [← hP]; linarith]
  have hsplit1 := intervalIntegral.integral_sub (μ := volume)
    ((continuous_resetDensity1 p_D ℓ κ δ).intervalIntegrable (0 : ℝ) (δ * ℓ))
    (((continuous_diffDensity p_D ℓ).fun_mul
      (continuous_dimlessMFPT1 ℓ κ δ)).intervalIntegrable (0 : ℝ) (δ * ℓ))
  have hsplit2 := intervalIntegral.integral_sub (μ := volume)
    ((continuous_resetDensity2 p_D ℓ κ δ).intervalIntegrable (δ * ℓ) ℓ)
    (((continuous_diffDensity p_D ℓ).fun_mul
      (continuous_dimlessMFPT2 ℓ κ δ)).intervalIntegrable (δ * ℓ) ℓ)
  have hcongr1 : ∫ x in (0 : ℝ)..(δ * ℓ), diffDensity p_D ℓ x * dimlessMFPT1 ℓ κ δ x =
      ∫ x in (0 : ℝ)..(δ * ℓ), diffDensity p_D ℓ x * dimlessMFPT ℓ κ δ x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (mul_pos hδ0 hℓ).le] at hx
      rw [dimlessMFPT_eqOn_left hℓ.ne' hκ.ne' hδ0.ne' hx]
  have hcongr2 : ∫ x in (δ * ℓ)..ℓ, diffDensity p_D ℓ x * dimlessMFPT2 ℓ κ δ x =
      ∫ x in (δ * ℓ)..ℓ, diffDensity p_D ℓ x * dimlessMFPT ℓ κ δ x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (mul_le_of_le_one_left hℓ.le hδ1.le)] at hx
      rw [dimlessMFPT_eqOn_right ℓ κ δ hx]
  have hcont : ContinuousOn (fun x ↦ diffDensity p_D ℓ x * dimlessMFPT ℓ κ δ x) (Set.Icc 0 ℓ) :=
    (continuous_diffDensity p_D ℓ).continuousOn.mul (continuousOn_dimlessMFPT hℓ hκ hδ0)
  have h_adj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont.mono (Set.Icc_subset_Icc_right (mul_le_of_le_one_left hℓ.le
      hδ1.le))).intervalIntegrable_of_Icc (mul_pos hδ0 hℓ).le)
    ((hcont.mono (Set.Icc_subset_Icc_left (mul_pos hδ0 hℓ).le)).intervalIntegrable_of_Icc
      (mul_le_of_le_one_left hℓ.le hδ1.le))
  linarith [hftc1, hftc2, hF1_zero, hF2_len, hF_apex, hsplit1, hsplit2, hcongr1, hcongr2, h_adj]

theorem integral_diffDensity_one_mul_dimlessMFPT_pos {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < ∫ x in (0 : ℝ)..ℓ, diffDensity 1 ℓ x * dimlessMFPT ℓ κ δ x :=
  intervalIntegral.integral_pos hℓ
    ((continuous_diffDensity 1 ℓ).continuousOn.mul (continuousOn_dimlessMFPT hℓ hκ hδ0))
    (fun x hx ↦ mul_nonneg (diffDensity_pos zero_lt_one hℓ x).le
      (dimlessMFPT_nonneg hℓ hκ hδ0 hδ1 ⟨hx.1.le, hx.2⟩))
    ⟨δ * ℓ, ⟨(mul_pos hδ0 hℓ).le, mul_le_of_le_one_left hℓ.le hδ1.le⟩,
      mul_pos (diffDensity_pos zero_lt_one hℓ (δ * ℓ))
        (dimlessMFPT_pos hℓ hκ hδ0 hδ1 ⟨mul_pos hδ0 hℓ, mul_lt_of_lt_one_left hℓ hδ1⟩)⟩

/-- Dimensionless equivalence between the probability normalization condition $p_D + p_R = 1$ and
the MFPT renewal normalization formula. -/
theorem normalisation_mfpt_iff {p_D τ ℓ κ δ : ℝ}
    (hpD : 0 < p_D) (hτ : 0 < τ) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    p_D + ((∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x) +
        (∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x)) = 1 ↔
      p_D = τ / (τ + ∫ x in (0 : ℝ)..ℓ,
        dimlessMFPT ℓ κ δ x * (diffDensity p_D ℓ x / p_D) * τ) := by
  let c : ℝ := ∫ x in (0 : ℝ)..ℓ, diffDensity 1 ℓ x * dimlessMFPT ℓ κ δ x
  have hc_pos : 0 < c := integral_diffDensity_one_mul_dimlessMFPT_pos hℓ hκ hδ0 hδ1
  have hpR_eq : (∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x) +
      (∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x) = p_D * c := by
    rw [resetProb_eq_integral_diffDensity_mul_mfpt p_D hℓ hκ hδ0 hδ1,
      show (fun x ↦ diffDensity p_D ℓ x * dimlessMFPT ℓ κ δ x) =
        fun x ↦ p_D * (diffDensity 1 ℓ x * dimlessMFPT ℓ κ δ x) from funext fun x ↦ by
        have hm := diffDensity_mul_left p_D 1 ℓ x; rw [mul_one] at hm; rw [hm]; ring,
      intervalIntegral.integral_const_mul]
  have hint_eq : ∫ x in (0 : ℝ)..ℓ,
      dimlessMFPT ℓ κ δ x * (diffDensity p_D ℓ x / p_D) * τ = τ * c := by
    rw [show (fun x ↦ dimlessMFPT ℓ κ δ x * (diffDensity p_D ℓ x / p_D) * τ) =
        fun x ↦ τ * (diffDensity 1 ℓ x * dimlessMFPT ℓ κ δ x) from funext fun x ↦ by
        have hm := diffDensity_mul_left p_D 1 ℓ x
        rw [mul_one] at hm; rw [hm]; field_simp [hpD.ne'],
      intervalIntegral.integral_const_mul]
  rw [hpR_eq, hint_eq]
  have hden : 0 < τ + τ * c := by positivity
  constructor
  · intro hsum
    rw [eq_div_iff hden.ne']
    have h1c : p_D * (1 + c) = 1 := by linarith
    calc p_D * (τ + τ * c) = τ * (p_D * (1 + c)) := by ring
      _ = τ := by rw [h1c, mul_one]
  · intro heq; rw [eq_div_iff hden.ne'] at heq; exact mul_left_cancel₀ hτ.ne' (by linarith)

/-- Dimensionful diffusion-phase density $P_D(x_0) = \sigma^{-1} \tilde{P}_D(x_0 / \sigma)$. -/
noncomputable def dimfulDiffDensity (p_D L D₀ r x₀ : ℝ) : ℝ :=
  diffDensity p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r

theorem dimfulDiffDensity_def (p_D L D₀ r x₀ : ℝ) : dimfulDiffDensity p_D L D₀ r x₀ =
    diffDensity p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r) /
      diffLengthScale D₀ r := by rfl

/-- Dimensionful equivalence between $p_D + p_R = 1$ and the MFPT normalization condition over
$x_0 \in [0, L]$ via $x_0 = \sigma \tilde{x}$. -/
theorem dimful_normalisation_mfpt_iff {p_D L a h D₀ r : ℝ}
    (hpD : 0 < p_D) (hL : 0 < L) (hh : 0 < h) (ha0 : 0 < a) (haL : a < L)
    (hD : 0 < D₀) (hr : 0 < r) :
    let ℓ := rescaledLength L D₀ r
    let κ := couplingStrength h D₀
    let δ := asymmetryParam a L
    p_D + ((∫ x in (0 : ℝ)..(δ * ℓ), resetDensity1 p_D ℓ κ δ x) +
        (∫ x in (δ * ℓ)..ℓ, resetDensity2 p_D ℓ κ δ x)) = 1 ↔
      p_D = meanResetWaitTime r / (meanResetWaitTime r +
        ∫ x₀ in (0 : ℝ)..L, dimfulMFPT L a h D₀ x₀ * (dimfulDiffDensity p_D L D₀ r x₀ / p_D)) := by
  intro ℓ κ δ
  have hσ := diffLengthScale_pos hD hr
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  let g : ℝ → ℝ := fun x ↦ meanResetWaitTime r * dimlessMFPT ℓ κ δ x *
    ((diffDensity p_D ℓ x / diffLengthScale D₀ r) / p_D)
  have hcov : ∫ x₀ in (0 : ℝ)..L,
      dimfulMFPT L a h D₀ x₀ * (dimfulDiffDensity p_D L D₀ r x₀ / p_D) =
      ∫ x in (0 : ℝ)..ℓ,
        dimlessMFPT ℓ κ δ x * (diffDensity p_D ℓ x / p_D) * meanResetWaitTime r := by
    rw [show (fun x₀ ↦ dimfulMFPT L a h D₀ x₀ * (dimfulDiffDensity p_D L D₀ r x₀ / p_D)) =
        fun x₀ ↦ g (x₀ / diffLengthScale D₀ r) from funext fun x₀ ↦ by
        rw [← dimfulMFPT_eq_of_rate hr hD, dimfulDiffDensity_def],
      intervalIntegral.integral_comp_div g hσ.ne', zero_div, ← rescaledLength_def, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [g]; field_simp [hσ.ne']
  rw [hcov]
  exact normalisation_mfpt_iff hpD (meanResetWaitTime_pos hr) (rescaledLength_pos hL hD hr)
    (couplingStrength_pos hh hD) hδ.1 hδ.2

/-! ### Appendix C: Stop-and-start model and `α = 1` Boltzmann equilibrium -/

/-- Region-1 diffusion-phase current $\tilde{J}_D^{[1]} =
-\tilde{P}_D^{[1]\prime} - \tilde{V}'^{[1]} \tilde{P}_D^{[1]}$. -/
noncomputable def stopStartDiffCurrent1 (κ ℓ δ : ℝ) (P_D1 P_D1' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -P_D1' x - dimlessGrad1 κ ℓ δ * P_D1 x

theorem stopStartDiffCurrent1_def (κ ℓ δ : ℝ) (P_D1 P_D1' : ℝ → ℝ) (x : ℝ) :
    stopStartDiffCurrent1 κ ℓ δ P_D1 P_D1' x = -P_D1' x - dimlessGrad1 κ ℓ δ * P_D1 x := by rfl

/-- Region-2 diffusion-phase current $\tilde{J}_D^{[2]} =
-\tilde{P}_D^{[2]\prime} - \tilde{V}'^{[2]} \tilde{P}_D^{[2]}$. -/
noncomputable def stopStartDiffCurrent2 (κ ℓ δ : ℝ) (P_D2 P_D2' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -P_D2' x - dimlessGrad2 κ ℓ δ * P_D2 x

theorem stopStartDiffCurrent2_def (κ ℓ δ : ℝ) (P_D2 P_D2' : ℝ → ℝ) (x : ℝ) :
    stopStartDiffCurrent2 κ ℓ δ P_D2 P_D2' x = -P_D2' x - dimlessGrad2 κ ℓ δ * P_D2 x := by rfl

/-- Region-1 resetting-phase current $\tilde{J}_R^{[1]} =
-\alpha \tilde{P}_R^{[1]\prime} - \tilde{V}'^{[1]} \tilde{P}_R^{[1]}$. -/
noncomputable def stopStartResetCurrent1 (α κ ℓ δ : ℝ) (P_R1 P_R1' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -α * P_R1' x - dimlessGrad1 κ ℓ δ * P_R1 x

theorem stopStartResetCurrent1_def (α κ ℓ δ : ℝ) (P_R1 P_R1' : ℝ → ℝ) (x : ℝ) :
    stopStartResetCurrent1 α κ ℓ δ P_R1 P_R1' x =
      -α * P_R1' x - dimlessGrad1 κ ℓ δ * P_R1 x := by rfl

/-- Region-2 resetting-phase current $\tilde{J}_R^{[2]} =
-\alpha \tilde{P}_R^{[2]\prime} - \tilde{V}'^{[2]} \tilde{P}_R^{[2]}$. -/
noncomputable def stopStartResetCurrent2 (α κ ℓ δ : ℝ) (P_R2 P_R2' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -α * P_R2' x - dimlessGrad2 κ ℓ δ * P_R2 x

theorem stopStartResetCurrent2_def (α κ ℓ δ : ℝ) (P_R2 P_R2' : ℝ → ℝ) (x : ℝ) :
    stopStartResetCurrent2 α κ ℓ δ P_R2 P_R2' x =
      -α * P_R2' x - dimlessGrad2 κ ℓ δ * P_R2 x := by rfl

/-- Modified jump condition `(C3)` (`eq:modified_jump_condition`, `main.tex:853`): given periodic
continuity $\tilde{P}_D^{[1]}(0) = \tilde{P}_D^{[2]}(\ell)$, the diffusive origin flux jump
$\tilde{J}_D^{[1]}(0^+) - \tilde{J}_D^{[2]}(\ell^-) = j_R$ holds if and only if
$\tilde{P}_D^{[1]\prime}(0) - \tilde{P}_D^{[2]\prime}(\ell) +
\frac{\kappa}{\ell \delta (1 - \delta)} \tilde{P}_D^{[1]}(0) = -j_R$. -/
theorem stopStart_modified_jump_iff {κ ℓ δ jR : ℝ} {P_D1 P_D2 P_D1' P_D2' : ℝ → ℝ}
    (hℓ : ℓ ≠ 0) (hδ0 : δ ≠ 0) (hδ1 : 1 - δ ≠ 0) (hper : P_D1 0 = P_D2 ℓ) :
    stopStartDiffCurrent1 κ ℓ δ P_D1 P_D1' 0 - stopStartDiffCurrent2 κ ℓ δ P_D2 P_D2' ℓ = jR ↔
      P_D1' 0 - P_D2' ℓ + (κ / (ℓ * δ * (1 - δ))) * P_D1 0 = -jR := by
  rw [stopStartDiffCurrent1_def, stopStartDiffCurrent2_def, ← hper]
  have hg := dimlessGrad1_sub_dimlessGrad2 (κ := κ) hℓ hδ0 hδ1
  constructor <;> intro h <;> linear_combination -h - P_D1 0 * hg

/-- Region-1 $\alpha = 1$ Boltzmann complement $\tilde{P}_D^{[1]}(0)e^{-\tilde{V}'^{[1]}\tilde{x}}
- \tilde{P}_D^{[1]}(\tilde{x})$. -/
noncomputable def stopStartBoltzmannR1 (κ ℓ δ : ℝ) (P_D1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  P_D1 0 * Real.exp (-dimlessGrad1 κ ℓ δ * x) - P_D1 x

theorem stopStartBoltzmannR1_def (κ ℓ δ : ℝ) (P_D1 : ℝ → ℝ) (x : ℝ) :
    stopStartBoltzmannR1 κ ℓ δ P_D1 x =
      P_D1 0 * Real.exp (-dimlessGrad1 κ ℓ δ * x) - P_D1 x := by rfl

/-- Region-2 $\alpha = 1$ Boltzmann complement $\tilde{P}_D^{[1]}(0)e^{\tilde{V}'^{[2]}(\ell -
\tilde{x})} - \tilde{P}_D^{[2]}(\tilde{x})$. -/
noncomputable def stopStartBoltzmannR2 (κ ℓ δ : ℝ) (P_D1 P_D2 : ℝ → ℝ) (x : ℝ) : ℝ :=
  P_D1 0 * Real.exp (dimlessGrad2 κ ℓ δ * (ℓ - x)) - P_D2 x

theorem stopStartBoltzmannR2_def (κ ℓ δ : ℝ) (P_D1 P_D2 : ℝ → ℝ) (x : ℝ) :
    stopStartBoltzmannR2 κ ℓ δ P_D1 P_D2 x =
      P_D1 0 * Real.exp (dimlessGrad2 κ ℓ δ * (ℓ - x)) - P_D2 x := by rfl

/-- Spatial derivative of `stopStartBoltzmannR1`. -/
noncomputable def stopStartBoltzmannR1Deriv (κ ℓ δ : ℝ) (P_D1 P_D1' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -dimlessGrad1 κ ℓ δ * P_D1 0 * Real.exp (-dimlessGrad1 κ ℓ δ * x) - P_D1' x

theorem stopStartBoltzmannR1Deriv_def (κ ℓ δ : ℝ) (P_D1 P_D1' : ℝ → ℝ) (x : ℝ) :
    stopStartBoltzmannR1Deriv κ ℓ δ P_D1 P_D1' x =
      -dimlessGrad1 κ ℓ δ * P_D1 0 * Real.exp (-dimlessGrad1 κ ℓ δ * x) - P_D1' x := by rfl

/-- Spatial derivative of `stopStartBoltzmannR2`. -/
noncomputable def stopStartBoltzmannR2Deriv (κ ℓ δ : ℝ) (P_D1 P_D2' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -dimlessGrad2 κ ℓ δ * P_D1 0 * Real.exp (dimlessGrad2 κ ℓ δ * (ℓ - x)) - P_D2' x

theorem stopStartBoltzmannR2Deriv_def (κ ℓ δ : ℝ) (P_D1 P_D2' : ℝ → ℝ) (x : ℝ) :
    stopStartBoltzmannR2Deriv κ ℓ δ P_D1 P_D2' x =
      -dimlessGrad2 κ ℓ δ * P_D1 0 * Real.exp (dimlessGrad2 κ ℓ δ * (ℓ - x)) - P_D2' x := by rfl

/-- Exact $\alpha = 1$ Boltzmann equilibrium theorem for the regularized stop-and-start system. -/
theorem stopStart_boltzmann_equilibrium {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P_D1 P_D2 P_D1' P_D2' : ℝ → ℝ}
    (hD1_cont : ContinuousOn P_D1 (Set.Icc 0 (δ * ℓ)))
    (hD2_cont : ContinuousOn P_D2 (Set.Icc (δ * ℓ) ℓ))
    (hD1'_cont : ContinuousOn P_D1' (Set.Icc 0 (δ * ℓ)))
    (hD2'_cont : ContinuousOn P_D2' (Set.Icc (δ * ℓ) ℓ))
    (hD1_d : ∀ x ∈ Set.Ioo 0 (δ * ℓ), HasDerivAt P_D1 (P_D1' x) x)
    (hD2_d : ∀ x ∈ Set.Ioo (δ * ℓ) ℓ, HasDerivAt P_D2 (P_D2' x) x)
    (hD1''_d : ∀ x ∈ Set.Ioo 0 (δ * ℓ),
      HasDerivAt P_D1' (-dimlessGrad1 κ ℓ δ * P_D1' x + P_D1 x) x)
    (hD2''_d : ∀ x ∈ Set.Ioo (δ * ℓ) ℓ,
      HasDerivAt P_D2' (-dimlessGrad2 κ ℓ δ * P_D2' x + P_D2 x) x)
    (hper : P_D1 0 = P_D2 ℓ) (hcont_apex : P_D1 (δ * ℓ) = P_D2 (δ * ℓ))
    (hcurr_apex : stopStartDiffCurrent1 κ ℓ δ P_D1 P_D1' (δ * ℓ) =
      stopStartDiffCurrent2 κ ℓ δ P_D2 P_D2' (δ * ℓ)) :
    let C := P_D1 0
    let P_R1 := stopStartBoltzmannR1 κ ℓ δ P_D1
    let P_R2 := stopStartBoltzmannR2 κ ℓ δ P_D1 P_D2
    let P_R1' := stopStartBoltzmannR1Deriv κ ℓ δ P_D1 P_D1'
    let P_R2' := stopStartBoltzmannR2Deriv κ ℓ δ P_D1 P_D2'
    ((∀ x ∈ Set.Icc 0 (δ * ℓ), P_D1 x + P_R1 x = C * Real.exp (-dimlessPotential κ ℓ δ x)) ∧
      (∀ x ∈ Set.Icc (δ * ℓ) ℓ, P_D2 x + P_R2 x = C * Real.exp (-dimlessPotential κ ℓ δ x))) ∧
    (ContinuousOn P_R1 (Set.Icc 0 (δ * ℓ)) ∧ ContinuousOn P_R2 (Set.Icc (δ * ℓ) ℓ) ∧
      ContinuousOn P_R1' (Set.Icc 0 (δ * ℓ)) ∧ ContinuousOn P_R2' (Set.Icc (δ * ℓ) ℓ)) ∧
    ((∀ x ∈ Set.Ioo 0 (δ * ℓ), HasDerivAt P_R1 (P_R1' x) x) ∧
      (∀ x ∈ Set.Ioo (δ * ℓ) ℓ, HasDerivAt P_R2 (P_R2' x) x) ∧
      (∀ x ∈ Set.Ioo 0 (δ * ℓ), HasDerivAt P_R1' (-dimlessGrad1 κ ℓ δ * P_R1' x - P_D1 x) x) ∧
      (∀ x ∈ Set.Ioo (δ * ℓ) ℓ, HasDerivAt P_R2' (-dimlessGrad2 κ ℓ δ * P_R2' x - P_D2 x) x)) ∧
    (P_R1 0 = 0 ∧ P_R2 ℓ = 0) ∧
    (P_R1 (δ * ℓ) = P_R2 (δ * ℓ) ∧
      stopStartResetCurrent1 1 κ ℓ δ P_R1 P_R1' (δ * ℓ) =
        stopStartResetCurrent2 1 κ ℓ δ P_R2 P_R2' (δ * ℓ)) ∧
    (P_D1' 0 - P_D2' ℓ + (κ / (ℓ * δ * (1 - δ))) * P_D1 0 =
      -(stopStartResetCurrent2 1 κ ℓ δ P_R2 P_R2' ℓ -
        stopStartResetCurrent1 1 κ ℓ δ P_R1 P_R1' 0)) := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hexp_apex : -dimlessGrad1 κ ℓ δ * (δ * ℓ) = dimlessGrad2 κ ℓ δ * (ℓ - δ * ℓ) := by
    rw [dimlessGrad1_def, dimlessGrad2_def]; field_simp [hℓ.ne', hδ0.ne', h1δ]
  have hboltz1 : ∀ x ∈ Set.Icc 0 (δ * ℓ), P_D1 x + stopStartBoltzmannR1 κ ℓ δ P_D1 x =
      P_D1 0 * Real.exp (-dimlessPotential κ ℓ δ x) := fun x hx ↦ by
    rw [stopStartBoltzmannR1_def]
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [dimlessPotential_eq_right hℓ hδ0 hδ1 le_rfl (mul_lt_of_lt_one_left hℓ hδ1).le,
        hexp_apex]; simp only [neg_mul, neg_neg]; ring
    · rw [dimlessPotential_eq_left hℓ hδ1 hx.1 hlt, neg_mul]; ring
  have hboltz2 : ∀ x ∈ Set.Icc (δ * ℓ) ℓ, P_D2 x + stopStartBoltzmannR2 κ ℓ δ P_D1 P_D2 x =
      P_D1 0 * Real.exp (-dimlessPotential κ ℓ δ x) := fun x hx ↦ by
    rw [stopStartBoltzmannR2_def, dimlessPotential_eq_right hℓ hδ0 hδ1 hx.1 hx.2]
    simp only [neg_mul, neg_neg]; ring
  have hc_e1 : Continuous fun t : ℝ ↦ Real.exp (-dimlessGrad1 κ ℓ δ * t) :=
    (continuous_const.mul continuous_id).rexp
  have hc_e2 : Continuous fun t : ℝ ↦ Real.exp (dimlessGrad2 κ ℓ δ * (ℓ - t)) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp
  have hd_e1 (x : ℝ) := hasDerivAt_exp_mul (-dimlessGrad1 κ ℓ δ) x
  have hd_e2 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (dimlessGrad2 κ ℓ δ * (ℓ - t)))
      (Real.exp (dimlessGrad2 κ ℓ δ * (ℓ - x)) * -dimlessGrad2 κ ℓ δ) x :=
    (((hasDerivAt_id x).const_sub ℓ).const_mul (dimlessGrad2 κ ℓ δ)).exp.congr_deriv
      (by simp only [id_eq]; ring)
  have hJR1_eq (x : ℝ) : stopStartResetCurrent1 1 κ ℓ δ (stopStartBoltzmannR1 κ ℓ δ P_D1)
      (stopStartBoltzmannR1Deriv κ ℓ δ P_D1 P_D1') x =
      -stopStartDiffCurrent1 κ ℓ δ P_D1 P_D1' x := by
    rw [stopStartResetCurrent1_def, stopStartBoltzmannR1_def, stopStartBoltzmannR1Deriv_def,
      stopStartDiffCurrent1_def]; ring
  have hJR2_eq (x : ℝ) : stopStartResetCurrent2 1 κ ℓ δ (stopStartBoltzmannR2 κ ℓ δ P_D1 P_D2)
      (stopStartBoltzmannR2Deriv κ ℓ δ P_D1 P_D2') x =
      -stopStartDiffCurrent2 κ ℓ δ P_D2 P_D2' x := by
    rw [stopStartResetCurrent2_def, stopStartBoltzmannR2_def, stopStartBoltzmannR2Deriv_def,
      stopStartDiffCurrent2_def]; ring
  refine ⟨⟨hboltz1, hboltz2⟩, ⟨(continuous_const.mul hc_e1).continuousOn.sub hD1_cont,
    (continuous_const.mul hc_e2).continuousOn.sub hD2_cont,
    (continuous_const.mul hc_e1).continuousOn.sub hD1'_cont,
    (continuous_const.mul hc_e2).continuousOn.sub hD2'_cont⟩, ⟨fun x hx ↦
    (((hd_e1 x).const_mul (P_D1 0)).fun_sub (hD1_d x hx)).congr_deriv
      (by rw [stopStartBoltzmannR1Deriv_def]; ring), fun x hx ↦
    (((hd_e2 x).const_mul (P_D1 0)).fun_sub (hD2_d x hx)).congr_deriv
      (by rw [stopStartBoltzmannR2Deriv_def]; ring), fun x hx ↦
    (((hd_e1 x).const_mul (-dimlessGrad1 κ ℓ δ * P_D1 0)).fun_sub (hD1''_d x hx)).congr_deriv
      (by rw [stopStartBoltzmannR1Deriv_def]; ring), fun x hx ↦
    (((hd_e2 x).const_mul (-dimlessGrad2 κ ℓ δ * P_D1 0)).fun_sub (hD2''_d x hx)).congr_deriv
      (by rw [stopStartBoltzmannR2Deriv_def]; ring)⟩,
    ⟨by simp [stopStartBoltzmannR1_def], by
      rw [stopStartBoltzmannR2_def, sub_self, mul_zero, Real.exp_zero, mul_one, ← hper, sub_self]⟩,
    ⟨by rw [stopStartBoltzmannR1_def, stopStartBoltzmannR2_def, hexp_apex, hcont_apex],
      by rw [hJR1_eq, hJR2_eq, hcurr_apex]⟩, ?_⟩
  rw [hJR1_eq, hJR2_eq, stopStartDiffCurrent1_def, stopStartDiffCurrent2_def, ← hper,
    ← dimlessGrad1_sub_dimlessGrad2 (κ := κ) hℓ.ne' hδ0.ne' h1δ]; ring

/-- Explicit symmetric region-1 witness at $\kappa = 3/2, \ell = 2, \delta = 1/2$. -/
noncomputable def stopStartWitnessPD1 (x : ℝ) : ℝ :=
  Real.exp (x / 2) + 4 * Real.exp (5 / 2) * Real.exp (-2 * x)

theorem stopStartWitnessPD1_def (x : ℝ) :
    stopStartWitnessPD1 x = Real.exp (x / 2) + 4 * Real.exp (5 / 2) * Real.exp (-2 * x) := by rfl

/-- Explicit symmetric region-2 witness at $\kappa = 3/2, \ell = 2, \delta = 1/2$. -/
noncomputable def stopStartWitnessPD2 (x : ℝ) : ℝ := stopStartWitnessPD1 (2 - x)

theorem stopStartWitnessPD2_def (x : ℝ) :
    stopStartWitnessPD2 x = stopStartWitnessPD1 (2 - x) := by rfl

/-- Spatial derivative of `stopStartWitnessPD1`. -/
noncomputable def stopStartWitnessPD1Deriv (x : ℝ) : ℝ :=
  (1 / 2) * Real.exp (x / 2) - 8 * Real.exp (5 / 2) * Real.exp (-2 * x)

theorem stopStartWitnessPD1Deriv_def (x : ℝ) : stopStartWitnessPD1Deriv x =
    (1 / 2) * Real.exp (x / 2) - 8 * Real.exp (5 / 2) * Real.exp (-2 * x) := by rfl

/-- Spatial derivative of `stopStartWitnessPD2`. -/
noncomputable def stopStartWitnessPD2Deriv (x : ℝ) : ℝ := -stopStartWitnessPD1Deriv (2 - x)

theorem stopStartWitnessPD2Deriv_def (x : ℝ) :
    stopStartWitnessPD2Deriv x = -stopStartWitnessPD1Deriv (2 - x) := by rfl

private lemma hasDerivAt_stopStartWitnessPD1 (x : ℝ) :
    HasDerivAt stopStartWitnessPD1 (stopStartWitnessPD1Deriv x) x := by
  have hd1 := ((hasDerivAt_id x).div_const 2).exp
  have hd2 := (hasDerivAt_exp_mul (-2) x).const_mul (4 * Real.exp (5 / 2))
  refine (hd1.fun_add hd2).congr_deriv ?_
  rw [stopStartWitnessPD1Deriv_def]; simp only [id_eq]; ring

private lemma hasDerivAt_stopStartWitnessPD1Deriv (x : ℝ) :
    HasDerivAt stopStartWitnessPD1Deriv
      (-dimlessGrad1 (3 / 2) 2 (1 / 2) * stopStartWitnessPD1Deriv x +
        stopStartWitnessPD1 x) x := by
  have hd1 := ((hasDerivAt_id x).div_const 2).exp.const_mul (1 / 2)
  have hd2 := (hasDerivAt_exp_mul (-2) x).const_mul (8 * Real.exp (5 / 2))
  refine (hd1.fun_sub hd2).congr_deriv ?_
  rw [dimlessGrad1_def, stopStartWitnessPD1Deriv_def, stopStartWitnessPD1_def]
  simp only [id_eq]; ring

/-- Non-vacuity witness for `stopStart_boltzmann_equilibrium` at $\kappa = 3/2, \ell = 2,
\delta = 1/2$ with $0 < \tilde{P}_D^{[1]}(0)$. -/
theorem stopStart_boltzmann_nonvacuous :
    0 < stopStartWitnessPD1 0 ∧
    ContinuousOn stopStartWitnessPD1 (Set.Icc 0 ((1 / 2 : ℝ) * 2)) ∧
    ContinuousOn stopStartWitnessPD2 (Set.Icc ((1 / 2 : ℝ) * 2) 2) ∧
    ContinuousOn stopStartWitnessPD1Deriv (Set.Icc 0 ((1 / 2 : ℝ) * 2)) ∧
    ContinuousOn stopStartWitnessPD2Deriv (Set.Icc ((1 / 2 : ℝ) * 2) 2) ∧
    (∀ x ∈ Set.Ioo 0 ((1 / 2 : ℝ) * 2),
      HasDerivAt stopStartWitnessPD1 (stopStartWitnessPD1Deriv x) x) ∧
    (∀ x ∈ Set.Ioo ((1 / 2 : ℝ) * 2) 2,
      HasDerivAt stopStartWitnessPD2 (stopStartWitnessPD2Deriv x) x) ∧
    (∀ x ∈ Set.Ioo 0 ((1 / 2 : ℝ) * 2),
      HasDerivAt stopStartWitnessPD1Deriv
        (-dimlessGrad1 (3 / 2) 2 (1 / 2) * stopStartWitnessPD1Deriv x +
          stopStartWitnessPD1 x) x) ∧
    (∀ x ∈ Set.Ioo ((1 / 2 : ℝ) * 2) 2,
      HasDerivAt stopStartWitnessPD2Deriv
        (-dimlessGrad2 (3 / 2) 2 (1 / 2) * stopStartWitnessPD2Deriv x +
          stopStartWitnessPD2 x) x) ∧
    stopStartWitnessPD1 0 = stopStartWitnessPD2 2 ∧
    stopStartWitnessPD1 ((1 / 2 : ℝ) * 2) = stopStartWitnessPD2 ((1 / 2 : ℝ) * 2) ∧
    stopStartDiffCurrent1 (3 / 2) 2 (1 / 2)
        stopStartWitnessPD1 stopStartWitnessPD1Deriv ((1 / 2 : ℝ) * 2) =
      stopStartDiffCurrent2 (3 / 2) 2 (1 / 2)
        stopStartWitnessPD2 stopStartWitnessPD2Deriv ((1 / 2 : ℝ) * 2) := by
  have hcont1 : Continuous stopStartWitnessPD1 := by
    rw [funext stopStartWitnessPD1_def]; continuity
  have hcont1' : Continuous stopStartWitnessPD1Deriv := by
    rw [funext stopStartWitnessPD1Deriv_def]; continuity
  have hsub (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) x :=
    ((hasDerivAt_id x).const_sub 2).congr_deriv (by ring)
  refine ⟨by rw [stopStartWitnessPD1_def]; positivity, hcont1.continuousOn,
    (by
      rw [funext stopStartWitnessPD2_def]
      exact hcont1.comp (continuous_const.sub continuous_id) :
      Continuous stopStartWitnessPD2).continuousOn,
    hcont1'.continuousOn,
    (by
      rw [funext stopStartWitnessPD2Deriv_def]
      exact (hcont1'.comp (continuous_const.sub continuous_id)).neg :
      Continuous stopStartWitnessPD2Deriv).continuousOn,
    fun x _ ↦ hasDerivAt_stopStartWitnessPD1 x,
    fun x _ ↦ ((hasDerivAt_stopStartWitnessPD1 (2 - x)).comp x (hsub x)).congr_deriv
      (by rw [stopStartWitnessPD2Deriv_def]; ring),
    fun x _ ↦ hasDerivAt_stopStartWitnessPD1Deriv x,
    fun x _ ↦ (((hasDerivAt_stopStartWitnessPD1Deriv (2 - x)).comp x (hsub x)).neg).congr_deriv
      (by rw [dimlessGrad2_def, dimlessGrad1_def, stopStartWitnessPD2Deriv_def,
        stopStartWitnessPD2_def]; ring),
    by rw [stopStartWitnessPD2_def]; norm_num, by rw [stopStartWitnessPD2_def]; norm_num, ?_⟩
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, stopStartDiffCurrent1_def,
    stopStartDiffCurrent2_def, dimlessGrad1_def, dimlessGrad2_def, stopStartWitnessPD2_def,
    stopStartWitnessPD2Deriv_def, show (2 - 1 : ℝ) = 1 by norm_num,
    stopStartWitnessPD1_def, stopStartWitnessPD1Deriv_def]
  have hexp : Real.exp (5 / 2) * Real.exp (-2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [show (-2 : ℝ) * 1 = -2 by ring, mul_assoc 4 _ _, hexp, mul_assoc 8 _ _, hexp]; ring

end

end Papers.arxiv_2405_10698
