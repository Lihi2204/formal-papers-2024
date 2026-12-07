module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2406_15945.ScalingClosedForms

/-!
# Antenna Radiation Patterns, Table I Scaling Laws, and $r^2(\theta)$ Expectations

This module formalizes the Section III.C and Appendix A.4 half-space isotropic and directive
antenna radiation patterns (`isoGainElevation`, `isoGainLocal`, `directiveExponent`, `dirGainLocal`,
`dirFieldFactor`), the Table I $r^2(\theta)$ scaling laws and angular expectations for
$L \in \{2, 3, 4\}$, and the Appendix A.5 / Table I $L = 4$ directive sign-flip erratum
counterexamples (`rateSqL4DirEq39a_ne_paperEq39b_counterexample`,
`rateSqL4DirEq39a_ne_tablePrinted_counterexample`).

## Main declarations

* `Papers.arxiv_2406_15945.isoGainElevation`, `isoGainLocal`,
  `isoGainElevation_abs_eq_isoGainLocal`, `directiveExponent`, `directiveExponent_pos`,
  `directiveExponent_three`, `directiveExponent_four`, `dirGainLocal`,
  `dirGainLocal_zero_eq_isoGainLocal`, `dirFieldFactor`,
  `rotToLocal_transpose_targetPos_div_norm`, `dirFieldFactor_sq_eq_dirGainLocal`,
  `dirFieldFactor_three_sq`, `dirFieldFactor_four_sq`:
  Isotropic and directive antenna gain patterns and far-field local direction cosine identity.
* `Papers.arxiv_2406_15945.integral_cos_sub_pi_div_six`, `integral_sin_phase2`:
  Elementary interval integrals over Phase 1 and Phase 2 for $L = 3$.
* `Papers.arxiv_2406_15945.tableRateSqL2`, `expectedRateSqL2`, `expectedRateSqL2_eq`,
  `tableRateSqL3IsoPhase1`, `tableRateSqL3IsoPhase2`, `expectedRateSqL3Iso`,
  `expectedRateSqL3Iso_eq`, `tableRateSqL3DirPhase1`, `tableRateSqL3DirPhase2`,
  `expectedRateSqL3Dir`, `expectedRateSqL3Dir_eq`, `expectedRateSqL3Dir_gt_L3Iso`,
  `expectedRateSqL3Dir_gt_L2`, `tableRateSqL4Iso`, `expectedRateSqL4Iso`,
  `expectedRateSqL4Iso_eq`, `cos_sub_sectorAngle_four_nonneg_of_mem_Icc`,
  `cos_shifted_four_nonneg_of_mem_Icc`, `probingPowerL4_dir_eq`:
  Table I scaling laws and $r^2(\theta)$ expectations for $L = 2, 3, 4$.
* `Papers.arxiv_2406_15945.rateSqL4DirEq39a`, `rateSqL4DirRepaired`, `rateSqL4DirPaperEq39b`,
  `tableRateSqL4DirPrinted`, `rateSqL4DirEq39a_ne_paperEq39b_counterexample`,
  `rateSqL4DirEq39a_ne_tablePrinted_counterexample`:
  Exact $L = 4$ directive rate formula and counterexamples to the printed sign-flipped displays.

## Source correspondence

* Section III.C: antenna patterns and scaling
  laws.
* Appendix A.4: antenna pattern gains and
  far-field direction cosine.
* Appendix A.5: directive scaling laws
  and angular expectations for $L = 3, 4$.

## Formalization Notes

* In Appendix A.5 `\label{eq_app_rate_L4N_scaling}` (arXiv:2406.15945v2, lines 815–822) and
  Table I `\label{tab2}` (line 486), line 817 (`rateSqL4DirEq39a`) evaluates identically to
  $\frac{\cos^2(2\theta) + 1}{128} \pi^2 N^3 = \frac{3 + \cos(4\theta)}{256} \pi^2 N^3$
  (`rateSqL4DirRepaired`), whereas line 821 writes $\frac{3 - \cos(4\theta)}{128} \pi^2 N^3$
  (`rateSqL4DirPaperEq39b`) and Table I line 486 writes $\frac{3 - \cos(4\theta)}{256} \pi^2 N^3$
  (`tableRateSqL4DirPrinted`). Both discrepancies are separated by explicit counterexamples at
  $N = 4$ (`rateSqL4DirEq39a_ne_paperEq39b_counterexample`,
  `rateSqL4DirEq39a_ne_tablePrinted_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix

/-! ### Section III.C & Appendix A.4: Isotropic and Directive Antenna Patterns -/

/-- Half-space isotropic antenna gain $G^{\mathrm{Iso}}(\Phi)$ in elevation angle $\Phi$. -/
noncomputable def isoGainElevation (Φ : ℝ) : ℝ := if 0 ≤ Φ ∧ Φ ≤ Real.pi / 2 then 2 else 0

/-- Definitional expansion of `isoGainElevation`. -/
theorem isoGainElevation_def (Φ : ℝ) :
    isoGainElevation Φ = if 0 ≤ Φ ∧ Φ ≤ Real.pi / 2 then 2 else 0 := rfl

/-- Half-space isotropic antenna gain $G^{\mathrm{Iso}}(\theta_l)$ in local coordinates. -/
noncomputable def isoGainLocal (θ_l : ℝ) : ℝ := if 0 ≤ Real.cos θ_l then 2 else 0

/-- Definitional expansion of `isoGainLocal`. -/
theorem isoGainLocal_def (θ_l : ℝ) :
    isoGainLocal θ_l = if 0 ≤ Real.cos θ_l then 2 else 0 := rfl

/-- Equivalence between `isoGainElevation |θ_l|` and `isoGainLocal θ_l` on $[-\pi, \pi]$. -/
theorem isoGainElevation_abs_eq_isoGainLocal (θ_l : ℝ) (h1 : -Real.pi ≤ θ_l)
    (h2 : θ_l ≤ Real.pi) : isoGainElevation |θ_l| = isoGainLocal θ_l := by
  unfold isoGainElevation isoGainLocal; congr 1
  refine propext ⟨fun ⟨_, hle⟩ ↦ ?_, fun hcos ↦ ⟨abs_nonneg θ_l, ?_⟩⟩
  · rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ_l], hle⟩
  · by_contra hgt; push Not at hgt
    have habs_le : |θ_l| ≤ Real.pi := abs_le.mpr ⟨h1, h2⟩
    have h_cos_eq : Real.cos |θ_l| = -Real.sin (|θ_l| - Real.pi / 2) := by
      conv_lhs => rw [show |θ_l| = (|θ_l| - Real.pi / 2) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
    have h_sin_pos : 0 < Real.sin (|θ_l| - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [← Real.cos_abs] at hcos; linarith

/-- Half-power beamwidth alignment exponent $\alpha_L = \frac{\log(1 / 2)}{\log(\cos(\pi / L))}$
for $L \ge 3$, and $0$ for $L \le 2$ (matching $\alpha_2 = 0$ without evaluating $\log 0$ or
dividing by zero). -/
noncomputable def directiveExponent (L : ℕ) : ℝ :=
  if L ≤ 2 then 0 else Real.log (1 / 2) / Real.log (Real.cos (Real.pi / (L : ℝ)))

/-- Definitional expansion of `directiveExponent`. -/
theorem directiveExponent_def (L : ℕ) :
    directiveExponent L =
      if L ≤ 2 then 0 else Real.log (1 / 2) / Real.log (Real.cos (Real.pi / (L : ℝ))) := rfl

/-- For $L \ge 3$, $0 < \cos(\pi / L) < 1$ so $\log(\cos(\pi / L)) < 0$ and the beamwidth
alignment exponent `directiveExponent L` is strictly positive without division-by-zero or
non-positive logarithm totalization. -/
theorem directiveExponent_pos {L : ℕ} (hL : 3 ≤ L) : 0 < directiveExponent L := by
  unfold directiveExponent
  rw [ite_eq_right (by omega)]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h_pos : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos hL_pos
  have h_le : Real.pi / (L : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hL)
  have hcos_pos : 0 < Real.cos (Real.pi / (L : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos_lt : Real.cos (Real.pi / (L : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h_pos
  exact div_pos_of_neg_of_neg (Real.log_neg (by norm_num) (by norm_num))
    (Real.log_neg hcos_pos hcos_lt)

/-- For $L = 3$, the directive antenna pattern exponent is $\alpha_3 = 1$. -/
theorem directiveExponent_three : directiveExponent 3 = 1 := by
  unfold directiveExponent; rw [ite_eq_right (by decide)]; push_cast; rw [Real.cos_pi_div_three]
  exact div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))

/-- For $L = 4$, the directive antenna pattern exponent is $\alpha_4 = 2$. -/
theorem directiveExponent_four : directiveExponent 4 = 2 := by
  unfold directiveExponent; rw [ite_eq_right (by decide)]; push_cast; rw [Real.cos_pi_div_four]
  have h_sq : (Real.sqrt 2 / 2 : ℝ) ^ (2 : ℕ) = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← h_sq, Real.log_pow]
  have h_ne_one : (Real.sqrt 2 / 2 : ℝ) ≠ 1 := fun h ↦ by
    have h3 : (Real.sqrt 2) ^ 2 = (2 : ℝ) ^ 2 := by rw [show Real.sqrt 2 = 2 by linarith]
    rw [Real.sq_sqrt (by norm_num)] at h3; norm_num at h3
  push_cast
  exact mul_div_cancel_right₀ 2 (Real.log_ne_zero_of_pos_of_ne_one (by positivity) h_ne_one)

/-- Half-space directive antenna gain $G^{\mathrm{Dir}}(\theta_l) =
2(\alpha_L + 1)\cos^{\alpha_L}(\theta_l)$ on $\cos(\theta_l) \ge 0$. -/
noncomputable def dirGainLocal (α_L θ_l : ℝ) : ℝ :=
  if 0 ≤ Real.cos θ_l then 2 * (α_L + 1) * Real.cos θ_l ^ α_L else 0

/-- Definitional expansion of `dirGainLocal`. -/
theorem dirGainLocal_def (α_L θ_l : ℝ) :
    dirGainLocal α_L θ_l =
      if 0 ≤ Real.cos θ_l then 2 * (α_L + 1) * Real.cos θ_l ^ α_L else 0 := rfl

/-- When $\alpha_L = 0$ ($L = 2$), `dirGainLocal 0` reduces identically to `isoGainLocal`. -/
theorem dirGainLocal_zero_eq_isoGainLocal (θ_l : ℝ) :
    dirGainLocal 0 θ_l = isoGainLocal θ_l := by
  unfold dirGainLocal isoGainLocal; rw [Real.rpow_zero]; ring_nf

/-- Far-field directive amplitude factor
$F(\theta, l) = \sqrt{2(\alpha_L + 1)} \cos(\theta - \phi_l)^{\alpha_L / 2}$ on the
illuminated half-space $\cos(\theta - \phi_l) \ge 0$, and $0$ otherwise. -/
noncomputable def dirFieldFactor (α_L θ φ_l : ℝ) : ℝ :=
  if 0 ≤ Real.cos (θ - φ_l) then
    Real.sqrt (2 * (α_L + 1)) * Real.cos (θ - φ_l) ^ (α_L / 2)
  else 0

/-- Definitional expansion of `dirFieldFactor`. -/
theorem dirFieldFactor_def (α_L θ φ_l : ℝ) :
    dirFieldFactor α_L θ φ_l =
      if 0 ≤ Real.cos (θ - φ_l) then
        Real.sqrt (2 * (α_L + 1)) * Real.cos (θ - φ_l) ^ (α_L / 2)
      else 0 := rfl

/-- Far-field local direction cosine identity: for $\rho > 0$,
$\frac{[\mathbf{Q}_l^T \mathbf{p}_{\mathrm{T}}]_1}{\|\mathbf{Q}_l^T \mathbf{p}_{\mathrm{T}}\|_2} =
\cos(\theta - \phi_l)$, so the normalized local $x_l$-component of `targetPos ρ θ` equals
$\cos(\theta - \phi_l)$. -/
theorem rotToLocal_transpose_targetPos_div_norm (ρ θ φ_l : ℝ) (hρ : 0 < ρ) :
    ((rotToLocal φ_l)ᵀ.mulVec (targetPos ρ θ) 0) /
      Real.sqrt (((rotToLocal φ_l)ᵀ.mulVec (targetPos ρ θ) 0) ^ 2 +
        ((rotToLocal φ_l)ᵀ.mulVec (targetPos ρ θ) 1) ^ 2) =
      Real.cos (θ - φ_l) := by
  have hv : (rotToLocal φ_l)ᵀ.mulVec (targetPos ρ θ) =
      ![ρ * Real.cos (θ - φ_l), ρ * Real.sin (θ - φ_l)] := by
    rw [← rotToGlobal_eq_transpose_rotToLocal, targetPos_def, Matrix.mulVec_smul,
      rotToGlobal_mulVec_unitDir]
    ext i; fin_cases i <;> simp
  rw [hv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq : (ρ * Real.cos (θ - φ_l)) ^ 2 + (ρ * Real.sin (θ - φ_l)) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq (θ - φ_l)
  rw [hsq, Real.sqrt_sq hρ.le, mul_div_cancel_left₀ _ hρ.ne']

/-- Squaring `dirFieldFactor` recovers `dirGainLocal` when $\cos(\theta - \phi_l) \ge 0$ and
$\alpha_L \ge -1$. -/
theorem dirFieldFactor_sq_eq_dirGainLocal (α_L θ φ_l : ℝ)
    (hcos : 0 ≤ Real.cos (θ - φ_l)) (hα : -1 ≤ α_L) :
    (dirFieldFactor α_L θ φ_l) ^ 2 = dirGainLocal α_L (θ - φ_l) := by
  unfold dirFieldFactor dirGainLocal
  rw [ite_eq_left hcos, ite_eq_left_iff.mpr fun h ↦ absurd hcos h, mul_pow,
    Real.sq_sqrt (by linarith)]
  congr 1; rw [← Real.rpow_natCast (Real.cos (θ - φ_l) ^ (α_L / 2)) 2, ← Real.rpow_mul hcos]
  congr 1; push_cast; ring

/-- For $L = 3$ ($\alpha_3 = 1$) with $\cos(\theta - \phi) \ge 0$,
`dirFieldFactor (directiveExponent 3) θ φ ^ 2 = 4 * Real.cos (θ - φ)`. -/
theorem dirFieldFactor_three_sq (θ φ : ℝ) (hcos : 0 ≤ Real.cos (θ - φ)) :
    (dirFieldFactor (directiveExponent 3) θ φ) ^ 2 = 4 * Real.cos (θ - φ) := by
  rw [dirFieldFactor_sq_eq_dirGainLocal _ _ _ hcos (by rw [directiveExponent_three]; norm_num),
    directiveExponent_three, dirGainLocal_def, ite_eq_left_iff.mpr fun h ↦ absurd hcos h,
    Real.rpow_one]
  ring

/-- For $L = 4$ ($\alpha_4 = 2$) on the illuminated half-space $\cos(\theta - \phi) \ge 0$,
`dirFieldFactor (directiveExponent 4) θ φ ^ 2 = 6 * Real.cos (θ - φ) ^ 2`. -/
theorem dirFieldFactor_four_sq (θ φ : ℝ) (hcos : 0 ≤ Real.cos (θ - φ)) :
    (dirFieldFactor (directiveExponent 4) θ φ) ^ 2 = 6 * Real.cos (θ - φ) ^ 2 := by
  unfold dirFieldFactor
  rw [ite_eq_left hcos, directiveExponent_four, show (2 : ℝ) / 2 = 1 by ring, Real.rpow_one,
    mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-! ### Section III.C & Appendix A.5: Scaling Laws and Exact Angular Expectations -/

/-- Exact interval integral $\int_0^{\pi / 3} \cos(\theta - \pi / 6)\,d\theta = 1$. -/
theorem integral_cos_sub_pi_div_six :
    ∫ θ in (0 : ℝ)..(Real.pi / 3), Real.cos (θ - Real.pi / 6) = 1 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 3),
      HasDerivAt (fun t ↦ Real.sin (t - Real.pi / 6)) (Real.cos (θ - Real.pi / 6)) θ :=
    fun θ _ ↦ by simpa using ((hasDerivAt_id θ).sub_const (Real.pi / 6)).sin
  have hc : ContinuousOn (fun θ ↦ Real.cos (θ - Real.pi / 6))
      (Set.uIcc (0 : ℝ) (Real.pi / 3)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    show Real.pi / 3 - Real.pi / 6 = Real.pi / 6 by ring,
    show (0 : ℝ) - Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
  ring

/-- Exact interval integral $\int_{\pi / 3}^{2\pi / 3} \sin(\theta)\,d\theta = 1$. -/
theorem integral_sin_phase2 :
    ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), Real.sin θ = 1 := by
  have hd : ∀ θ ∈ Set.uIcc (Real.pi / 3) (2 * Real.pi / 3),
      HasDerivAt (fun t ↦ -1 * Real.cos t) (Real.sin θ) θ := fun θ _ ↦ by
    convert (Real.hasDerivAt_cos θ).const_mul (-1) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_sin.continuousOn.intervalIntegrable),
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

/-- Highest-order squared angle rate $r^2(\theta) = \frac{\pi^2 N^3 \cos^2(\theta)}{48}$ for
$L = 2$ under isotropic and directive ($\alpha_2 = 0$) patterns. -/
noncomputable def tableRateSqL2 (N : ℕ) (θ : ℝ) : ℝ :=
  Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.cos θ ^ 2 / 48

/-- Definitional expansion of `tableRateSqL2`. -/
theorem tableRateSqL2_def (N : ℕ) (θ : ℝ) :
    tableRateSqL2 N θ = Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.cos θ ^ 2 / 48 := rfl

/-- Substituting $F(\theta, 2)^2 = 2$ into `angleRateSqLeadL2` yields `tableRateSqL2`. -/
theorem angleRateSqLeadL2_iso_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) (hF : (F θ 2) ^ 2 = 2) :
    angleRateSqLeadL2 N F θ = tableRateSqL2 N θ := by
  rw [angleRateSqLeadL2_def, tableRateSqL2_def, hF]; ring

/-- Angular expectation $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=2} =
\frac{1}{\pi} \int_{-\pi / 2}^{\pi / 2} \mathrm{tableRateSqL2}(N, \theta)\,d\theta$. -/
noncomputable def expectedRateSqL2 (N : ℕ) : ℝ :=
  (1 / Real.pi) * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), tableRateSqL2 N θ)

/-- Definitional expansion of `expectedRateSqL2`. -/
theorem expectedRateSqL2_def (N : ℕ) :
    expectedRateSqL2 N =
      (1 / Real.pi) * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), tableRateSqL2 N θ) := rfl

/-- Angular expectation $\frac{1}{\pi} \int_{-\pi / 2}^{\pi / 2} \frac{\pi^2 N^3 \cos^2(\theta)}
{48}\,d\theta = \frac{\pi^2}{96} N^3$ for $L = 2$. -/
theorem expectedRateSqL2_eq (N : ℕ) :
    expectedRateSqL2 N = (Real.pi ^ 2 / 96) * (N : ℝ) ^ 3 := by
  unfold expectedRateSqL2
  set C : ℝ := Real.pi ^ 2 * (N : ℝ) ^ 3 / 48
  set anti : ℝ → ℝ := fun θ ↦ C * (θ / 2 + Real.sin θ * Real.cos θ / 2)
  have h_deriv : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt anti (tableRateSqL2 N θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.cos t / 2)
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
    convert (h1.add h2).const_mul C using 1; unfold tableRateSqL2; simp only [C]
    linear_combination (Real.pi ^ 2 * (N : ℝ) ^ 3 / 96) * Real.cos_sq_add_sin_sq θ
  have h_int : ContinuousOn (tableRateSqL2 N) (Set.uIcc (-Real.pi / 2) (Real.pi / 2)) := by
    unfold tableRateSqL2; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int.intervalIntegrable]
  simp only [anti, C, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg,
    Real.cos_pi_div_two, mul_zero, zero_div, add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Squared angle rate $r^2(\theta) = \frac{\pi^2 N^3}{162}$ for $L = 3$ isotropic in Phase 1. -/
noncomputable def tableRateSqL3IsoPhase1 (N : ℕ) : ℝ := Real.pi ^ 2 * (N : ℝ) ^ 3 / 162

/-- Definitional expansion of `tableRateSqL3IsoPhase1`. -/
theorem tableRateSqL3IsoPhase1_def (N : ℕ) :
    tableRateSqL3IsoPhase1 N = Real.pi ^ 2 * (N : ℝ) ^ 3 / 162 := rfl

/-- Substituting $F_3^2 = 2$ into `angleRateSqLeadL3Phase1` yields `tableRateSqL3IsoPhase1`. -/
theorem angleRateSqLeadL3Phase1_iso_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) (hF : (F θ 3) ^ 2 = 2) :
    angleRateSqLeadL3Phase1 N F θ = tableRateSqL3IsoPhase1 N := by
  rw [angleRateSqLeadL3Phase1_def, tableRateSqL3IsoPhase1_def, hF]; ring

/-- Squared angle rate $r^2(\theta) = \frac{\pi^2 N^3}{81}$ for $L = 3$ isotropic in Phase 2. -/
noncomputable def tableRateSqL3IsoPhase2 (N : ℕ) : ℝ := Real.pi ^ 2 * (N : ℝ) ^ 3 / 81

/-- Definitional expansion of `tableRateSqL3IsoPhase2`. -/
theorem tableRateSqL3IsoPhase2_def (N : ℕ) :
    tableRateSqL3IsoPhase2 N = Real.pi ^ 2 * (N : ℝ) ^ 3 / 81 := rfl

/-- Substituting $F_1^2 = F_3^2 = 2$ into `angleRateSqLeadL3Phase2` yields
`tableRateSqL3IsoPhase2`. -/
theorem angleRateSqLeadL3Phase2_iso_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : (F θ 1) ^ 2 = 2) (h3 : (F θ 3) ^ 2 = 2) :
    angleRateSqLeadL3Phase2 N F θ = tableRateSqL3IsoPhase2 N := by
  rw [angleRateSqLeadL3Phase2_def, tableRateSqL3IsoPhase2_def, h1, h3]; ring

/-- Full-period angular expectation $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Iso}}$ over
$[0, 2\pi / 3]$ combining Phase 1 $[0, \pi / 3]$ and Phase 2 $[\pi / 3, 2\pi / 3]$. -/
noncomputable def expectedRateSqL3Iso (N : ℕ) : ℝ :=
  (3 / (2 * Real.pi)) *
    ((∫ _ in (0 : ℝ)..(Real.pi / 3), tableRateSqL3IsoPhase1 N) +
      (∫ _ in (Real.pi / 3)..(2 * Real.pi / 3), tableRateSqL3IsoPhase2 N))

/-- Definitional expansion of `expectedRateSqL3Iso`. -/
theorem expectedRateSqL3Iso_def (N : ℕ) :
    expectedRateSqL3Iso N =
      (3 / (2 * Real.pi)) *
        ((∫ _ in (0 : ℝ)..(Real.pi / 3), tableRateSqL3IsoPhase1 N) +
          (∫ _ in (Real.pi / 3)..(2 * Real.pi / 3), tableRateSqL3IsoPhase2 N)) := rfl

/-- Full-period angular expectation $\frac{\pi^2}{108} N^3$ for $L = 3$ isotropic over
$[0, 2\pi / 3]$. -/
theorem expectedRateSqL3Iso_eq (N : ℕ) :
    expectedRateSqL3Iso N = (Real.pi ^ 2 / 108) * (N : ℝ) ^ 3 := by
  unfold expectedRateSqL3Iso
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, tableRateSqL3IsoPhase1_def, tableRateSqL3IsoPhase2_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Squared angle rate $r^2(\theta) = \frac{\pi^2 N^3 \cos(\theta - \pi / 6)}{81}$ for $L = 3$
directive in Phase 1. -/
noncomputable def tableRateSqL3DirPhase1 (N : ℕ) (θ : ℝ) : ℝ :=
  Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.cos (θ - Real.pi / 6) / 81

/-- Definitional expansion of `tableRateSqL3DirPhase1`. -/
theorem tableRateSqL3DirPhase1_def (N : ℕ) (θ : ℝ) :
    tableRateSqL3DirPhase1 N θ =
      Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.cos (θ - Real.pi / 6) / 81 := rfl

/-- Squared angle rate $r^2(\theta) = \frac{\pi^2 N^3 \sin(\theta)}{81}$ for $L = 3$ directive in
Phase 2. -/
noncomputable def tableRateSqL3DirPhase2 (N : ℕ) (θ : ℝ) : ℝ :=
  Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.sin θ / 81

/-- Definitional expansion of `tableRateSqL3DirPhase2`. -/
theorem tableRateSqL3DirPhase2_def (N : ℕ) (θ : ℝ) :
    tableRateSqL3DirPhase2 N θ = Real.pi ^ 2 * (N : ℝ) ^ 3 * Real.sin θ / 81 := rfl

/-- Trigonometric sum identity $\cos(\theta - \pi / 6) + \cos(\theta - 5\pi / 6) = \sin(\theta)$. -/
theorem cos_sub_pi_div_six_add_cos_sub_five_pi_div_six (θ : ℝ) :
    Real.cos (θ - Real.pi / 6) + Real.cos (θ - 5 * Real.pi / 6) = Real.sin θ := by
  rw [show θ - 5 * Real.pi / 6 = (θ + Real.pi / 6) - Real.pi by ring, Real.cos_sub_pi,
    Real.cos_sub, Real.cos_add, Real.sin_pi_div_six]; ring

/-- Sector angle identity $\cos(\theta - \phi_3) + \cos(\theta - \phi_1) = \sin(\theta)$ for
$L = 3$. -/
theorem cos_sub_sectorAngle_three_three_add_one (θ : ℝ) :
    Real.cos (θ - sectorAngle 3 3) + Real.cos (θ - sectorAngle 3 1) = Real.sin θ := by
  rw [show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi,
    show θ - sectorAngle 3 1 = θ - 5 * Real.pi / 6 by rw [sectorAngle_def]; push_cast; ring,
    cos_sub_pi_div_six_add_cos_sub_five_pi_div_six]

/-- In Phase 1 ($\theta \in [0, \pi / 3]$), sector $3$ satisfies $\cos(\theta - \phi_3) \ge 0$. -/
theorem cos_sub_sectorAngle_three_three_nonneg_of_phase1 (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) : 0 ≤ Real.cos (θ - sectorAngle 3 3) := by
  rw [show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
    rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- In Phase 2 ($\theta \in [\pi / 3, 2\pi / 3]$), sectors $1$ and $3$ satisfy
$\cos(\theta - \phi_l) \ge 0$. -/
theorem cos_sub_sectorAngle_three_nonneg_of_phase2 (θ : ℝ)
    (h0 : Real.pi / 3 ≤ θ) (h1 : θ ≤ 2 * Real.pi / 3) :
    0 ≤ Real.cos (θ - sectorAngle 3 1) ∧ 0 ≤ Real.cos (θ - sectorAngle 3 3) := by
  refine ⟨?_, ?_⟩
  · rw [show θ - sectorAngle 3 1 = θ - 5 * Real.pi / 6 by rw [sectorAngle_def]; push_cast; ring]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- On $[0, \pi / 3]$, `dirFieldFactor (directiveExponent 3)` in `angleRateSqLeadL3Phase1` yields
`tableRateSqL3DirPhase1`. -/
theorem angleRateSqLeadL3Phase1_dir_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3)
    (hF3 : F θ 3 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 3)) :
    angleRateSqLeadL3Phase1 N F θ = tableRateSqL3DirPhase1 N θ := by
  rw [angleRateSqLeadL3Phase1_def, tableRateSqL3DirPhase1_def,
    hF3, dirFieldFactor_three_sq θ _ (cos_sub_sectorAngle_three_three_nonneg_of_phase1 θ h0 h1),
    show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi]; ring

/-- On $[0, \pi / 3]$, `dirFieldFactor (directiveExponent 3)` in `probingPowerL3Phase1` yields
$\frac{4}{3} P^{\mathrm{tr}} N \cos(\theta - \pi / 6)$. -/
theorem probingPowerL3Phase1_dir_eq (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3)
    (hF3 : F θ 3 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 3)) :
    probingPowerL3Phase1 P_tr N F θ = (4 / 3) * P_tr * (N : ℝ) * Real.cos (θ - Real.pi / 6) := by
  rw [probingPowerL3Phase1_def,
    hF3, dirFieldFactor_three_sq θ _ (cos_sub_sectorAngle_three_three_nonneg_of_phase1 θ h0 h1),
    show θ - sectorAngle 3 3 = (θ - Real.pi / 6) - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi]; ring

/-- On $[\pi / 3, 2\pi / 3]$, `dirFieldFactor (directiveExponent 3)` in `angleRateSqLeadL3Phase2`
yields `tableRateSqL3DirPhase2`. -/
theorem angleRateSqLeadL3Phase2_dir_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h0 : Real.pi / 3 ≤ θ) (h1 : θ ≤ 2 * Real.pi / 3)
    (hF1 : F θ 1 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 1))
    (hF3 : F θ 3 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 3)) :
    angleRateSqLeadL3Phase2 N F θ = tableRateSqL3DirPhase2 N θ := by
  obtain ⟨hc1, hc3⟩ := cos_sub_sectorAngle_three_nonneg_of_phase2 θ h0 h1
  rw [angleRateSqLeadL3Phase2_def, tableRateSqL3DirPhase2_def,
    hF1, hF3, dirFieldFactor_three_sq θ _ hc1, dirFieldFactor_three_sq θ _ hc3]
  linear_combination (Real.pi ^ 2 * (N : ℝ) ^ 3 / 81) * cos_sub_sectorAngle_three_three_add_one θ

/-- On $[\pi / 3, 2\pi / 3]$, `dirFieldFactor (directiveExponent 3)` in `probingPowerL3Phase2`
yields $\frac{4}{3} P^{\mathrm{tr}} N \sin(\theta)$. -/
theorem probingPowerL3Phase2_dir_eq (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h0 : Real.pi / 3 ≤ θ) (h1 : θ ≤ 2 * Real.pi / 3)
    (hF1 : F θ 1 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 1))
    (hF3 : F θ 3 = dirFieldFactor (directiveExponent 3) θ (sectorAngle 3 3)) :
    probingPowerL3Phase2 P_tr N F θ = (4 / 3) * P_tr * (N : ℝ) * Real.sin θ := by
  obtain ⟨hc1, hc3⟩ := cos_sub_sectorAngle_three_nonneg_of_phase2 θ h0 h1
  rw [probingPowerL3Phase2_def,
    hF1, hF3, dirFieldFactor_three_sq θ _ hc1, dirFieldFactor_three_sq θ _ hc3]
  linear_combination ((4 / 3) * P_tr * (N : ℝ)) * cos_sub_sectorAngle_three_three_add_one θ

/-- Full-period angular expectation $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Dir}}$ over
$[0, 2\pi / 3]$ combining Phase 1 $[0, \pi / 3]$ and Phase 2 $[\pi / 3, 2\pi / 3]$. -/
noncomputable def expectedRateSqL3Dir (N : ℕ) : ℝ :=
  (3 / (2 * Real.pi)) *
    ((∫ θ in (0 : ℝ)..(Real.pi / 3), tableRateSqL3DirPhase1 N θ) +
      (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), tableRateSqL3DirPhase2 N θ))

/-- Definitional expansion of `expectedRateSqL3Dir`. -/
theorem expectedRateSqL3Dir_def (N : ℕ) :
    expectedRateSqL3Dir N =
      (3 / (2 * Real.pi)) *
        ((∫ θ in (0 : ℝ)..(Real.pi / 3), tableRateSqL3DirPhase1 N θ) +
          (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), tableRateSqL3DirPhase2 N θ)) := rfl

/-- Angular expectation $\frac{\pi}{27} N^3$ for $L = 3$ directive in Phase 1. -/
theorem expectedRateSqL3DirPhase1_eq (N : ℕ) :
    (3 / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 3), tableRateSqL3DirPhase1 N θ) =
      (Real.pi / 27) * (N : ℝ) ^ 3 := by
  have h_eq : tableRateSqL3DirPhase1 N =
      fun θ ↦ (Real.pi ^ 2 * (N : ℝ) ^ 3 / 81) * Real.cos (θ - Real.pi / 6) := by
    ext θ; unfold tableRateSqL3DirPhase1; ring
  rw [h_eq, intervalIntegral.integral_const_mul, integral_cos_sub_pi_div_six, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Angular expectation $\frac{\pi}{27} N^3$ for $L = 3$ directive in Phase 2. -/
theorem expectedRateSqL3DirPhase2_eq (N : ℕ) :
    (3 / Real.pi) * (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), tableRateSqL3DirPhase2 N θ) =
      (Real.pi / 27) * (N : ℝ) ^ 3 := by
  have h_eq : tableRateSqL3DirPhase2 N =
      fun θ ↦ (Real.pi ^ 2 * (N : ℝ) ^ 3 / 81) * Real.sin θ := by
    ext θ; unfold tableRateSqL3DirPhase2; ring
  rw [h_eq, intervalIntegral.integral_const_mul, integral_sin_phase2, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Full-period angular expectation $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=3}^{\mathrm{Dir}} =
\frac{\pi}{27} N^3$ over $[0, 2\pi / 3]$. -/
theorem expectedRateSqL3Dir_eq (N : ℕ) :
    expectedRateSqL3Dir N = (Real.pi / 27) * (N : ℝ) ^ 3 := by
  unfold expectedRateSqL3Dir
  have h1 := expectedRateSqL3DirPhase1_eq N
  have h2 := expectedRateSqL3DirPhase2_eq N
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hi1 : (∫ θ in (0 : ℝ)..(Real.pi / 3), tableRateSqL3DirPhase1 N θ) =
      (Real.pi ^ 2 / 81) * (N : ℝ) ^ 3 := by
    field_simp [hpi] at h1 ⊢; linarith
  have hi2 : (∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), tableRateSqL3DirPhase2 N θ) =
      (Real.pi ^ 2 / 81) * (N : ℝ) ^ 3 := by
    field_simp [hpi] at h2 ⊢; linarith
  rw [hi1, hi2]; field_simp [hpi]; ring

/-- For $L = 3$ and $N > 0$, the directive expected squared angle rate `expectedRateSqL3Dir N`
($\frac{\pi}{27} N^3$) strictly exceeds the full-period isotropic expectation
`expectedRateSqL3Iso N` ($\frac{\pi^2}{108} N^3$). -/
theorem expectedRateSqL3Dir_gt_L3Iso (N : ℕ) (hN : 0 < N) :
    expectedRateSqL3Iso N < expectedRateSqL3Dir N := by
  rw [expectedRateSqL3Iso_eq, expectedRateSqL3Dir_eq]
  exact mul_lt_mul_of_pos_right (by nlinarith [Real.pi_pos, Real.pi_lt_four]) (by positivity)

/-- For $N > 0$, the $L = 3$ directive expected squared angle rate `expectedRateSqL3Dir N`
($\frac{\pi}{27} N^3$) strictly exceeds the $L = 2$ expected squared angle rate
`expectedRateSqL2 N` ($\frac{\pi^2}{96} N^3$). -/
theorem expectedRateSqL3Dir_gt_L2 (N : ℕ) (hN : 0 < N) :
    expectedRateSqL2 N < expectedRateSqL3Dir N := by
  rw [expectedRateSqL2_eq, expectedRateSqL3Dir_eq]
  exact mul_lt_mul_of_pos_right (by nlinarith [Real.pi_pos, Real.pi_lt_d2]) (by positivity)

/-- Squared angle rate $r^2(\theta) = \frac{\pi^2 N^3}{96}$ for $L = 4$ isotropic. -/
noncomputable def tableRateSqL4Iso (N : ℕ) : ℝ := Real.pi ^ 2 * (N : ℝ) ^ 3 / 96

/-- Definitional expansion of `tableRateSqL4Iso`. -/
theorem tableRateSqL4Iso_def (N : ℕ) :
    tableRateSqL4Iso N = Real.pi ^ 2 * (N : ℝ) ^ 3 / 96 := rfl

/-- Substituting $F_1^2 = F_4^2 = 2$ into `angleRateSqLeadL4` yields `tableRateSqL4Iso`. -/
theorem angleRateSqLeadL4_iso_eq (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (h1 : (F θ 1) ^ 2 = 2) (h4 : (F θ 4) ^ 2 = 2) :
    angleRateSqLeadL4 N F θ = tableRateSqL4Iso N := by
  rw [angleRateSqLeadL4_def, tableRateSqL4Iso_def, h1, h4]
  linear_combination (Real.pi ^ 2 * (N : ℝ) ^ 3 / 192) * sin_sq_sub_sectorAngle_four_one_add_four θ

/-- Angular expectation $\mathbb{E}_\theta\{r^2(\theta)\}|_{L=4}^{\mathrm{Iso}}$ over
$[-\pi / 4, \pi / 4]$. -/
noncomputable def expectedRateSqL4Iso (N : ℕ) : ℝ :=
  (2 / Real.pi) * (∫ _ in (-Real.pi / 4)..(Real.pi / 4), tableRateSqL4Iso N)

/-- Definitional expansion of `expectedRateSqL4Iso`. -/
theorem expectedRateSqL4Iso_def (N : ℕ) :
    expectedRateSqL4Iso N =
      (2 / Real.pi) * (∫ _ in (-Real.pi / 4)..(Real.pi / 4), tableRateSqL4Iso N) := rfl

/-- Angular expectation $\frac{\pi^2}{96} N^3$ for $L = 4$ isotropic over $[-\pi / 4, \pi / 4]$. -/
theorem expectedRateSqL4Iso_eq (N : ℕ) :
    expectedRateSqL4Iso N = (Real.pi ^ 2 / 96) * (N : ℝ) ^ 3 := by
  unfold expectedRateSqL4Iso tableRateSqL4Iso
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Probing power gain factor $\frac{3}{2}$ for $L = 4$ directive ($\Phi_1 = \pi / 4$,
$\Phi_4 = -\pi / 4$). -/
theorem probingPowerCoeffL4Dir_eq (θ : ℝ) :
    (6 * Real.cos (θ - Real.pi / 4) ^ 2 + 6 * Real.cos (θ + Real.pi / 4) ^ 2) / 4 = 3 / 2 := by
  rw [show θ + Real.pi / 4 = (θ - Real.pi / 4) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  linear_combination (3 / 2 : ℝ) * Real.cos_sq_add_sin_sq (θ - Real.pi / 4)

/-- On the illuminated quadrant $[\pi / 4, 3\pi / 4]$ for $L = 4$, sectors $1$ and $4$ satisfy
$\cos(\theta - \phi_l) \ge 0$. -/
theorem cos_sub_sectorAngle_four_nonneg_of_mem_Icc (θ : ℝ)
    (hθ : θ ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
    0 ≤ Real.cos (θ - sectorAngle 4 1) ∧ 0 ≤ Real.cos (θ - sectorAngle 4 4) := by
  refine ⟨?_, ?_⟩
  · rw [show θ - sectorAngle 4 1 = (θ - Real.pi / 2) - Real.pi / 4 by
      rw [sectorAngle_def]; push_cast; ring]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  · rw [show θ - sectorAngle 4 4 = (θ - Real.pi / 4) - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

/-- On the illuminated quadrant $[-\pi / 4, \pi / 4]$, shifted $L = 4$ sectors at $\pi / 4$ and
$-\pi / 4$ satisfy $\cos(\theta - \Phi_l) \ge 0$. -/
theorem cos_shifted_four_nonneg_of_mem_Icc (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4)) :
    0 ≤ Real.cos (θ - Real.pi / 4) ∧ 0 ≤ Real.cos (θ - -(Real.pi / 4)) :=
  ⟨Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩,
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩⟩

/-- On the illuminated quadrant $[\pi / 4, 3\pi / 4]$, substituting
`dirFieldFactor (directiveExponent 4)` into `probingPowerL4` yields
$\frac{3}{2} P^{\mathrm{tr}} N$. -/
theorem probingPowerL4_dir_eq (P_tr : ℝ) (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4))
    (hF1 : F θ 1 = dirFieldFactor (directiveExponent 4) θ (sectorAngle 4 1))
    (hF4 : F θ 4 = dirFieldFactor (directiveExponent 4) θ (sectorAngle 4 4)) :
    probingPowerL4 P_tr N F θ = (3 / 2) * P_tr * (N : ℝ) := by
  obtain ⟨hc1, hc4⟩ := cos_sub_sectorAngle_four_nonneg_of_mem_Icc θ hθ
  rw [probingPowerL4_def, hF1, hF4, dirFieldFactor_four_sq θ _ hc1,
    dirFieldFactor_four_sq θ _ hc4,
    show θ - sectorAngle 4 1 = (θ - Real.pi / 2) - Real.pi / 4 by
      rw [sectorAngle_def]; push_cast; ring,
    show θ - sectorAngle 4 4 = ((θ - Real.pi / 2) + Real.pi / 4) - 2 * Real.pi by
      rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi]
  linear_combination (P_tr * (N : ℝ)) * probingPowerCoeffL4Dir_eq (θ - Real.pi / 2)

/-- Unsimplified directive squared angle rate sum for $L = 4$ ($\Phi_1 = \pi / 4$,
$\Phi_4 = -\pi / 4$). -/
noncomputable def rateSqL4DirEq39a (N : ℕ) (θ : ℝ) : ℝ :=
  ((N : ℝ) ^ 3 * Real.pi ^ 2 / 768) *
    (6 * Real.cos (θ - Real.pi / 4) ^ 2 * (2 * Real.sin (θ - Real.pi / 4) ^ 2 + 1) +
      6 * Real.cos (θ + Real.pi / 4) ^ 2 * (2 * Real.sin (θ + Real.pi / 4) ^ 2 + 1))

/-- Definitional expansion of `rateSqL4DirEq39a`. -/
theorem rateSqL4DirEq39a_def (N : ℕ) (θ : ℝ) :
    rateSqL4DirEq39a N θ =
      ((N : ℝ) ^ 3 * Real.pi ^ 2 / 768) *
        (6 * Real.cos (θ - Real.pi / 4) ^ 2 * (2 * Real.sin (θ - Real.pi / 4) ^ 2 + 1) +
          6 * Real.cos (θ + Real.pi / 4) ^ 2 * (2 * Real.sin (θ + Real.pi / 4) ^ 2 + 1)) := rfl

/-- On the illuminated quadrant $[-\pi / 4, \pi / 4]$, evaluating
`dirFieldFactor (directiveExponent 4)` at $\Phi_1 = \pi / 4$, $\Phi_4 = -\pi / 4$ yields
`rateSqL4DirEq39a`. -/
theorem dirFieldFactor_four_shifted_eq_rateSqL4DirEq39a (N : ℕ) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4)) :
    (((dirFieldFactor (directiveExponent 4) θ (Real.pi / 4)) ^ 2 *
        (2 * Real.sin (θ - Real.pi / 4) ^ 2 + 1) +
      (dirFieldFactor (directiveExponent 4) θ (-(Real.pi / 4))) ^ 2 *
        (2 * Real.sin (θ - -(Real.pi / 4)) ^ 2 + 1)) * Real.pi ^ 2 / 768) *
      (N : ℝ) ^ 3 = rateSqL4DirEq39a N θ := by
  obtain ⟨hc1, hc4⟩ := cos_shifted_four_nonneg_of_mem_Icc θ hθ
  rw [dirFieldFactor_four_sq θ _ hc1, dirFieldFactor_four_sq θ _ hc4, sub_neg_eq_add]
  unfold rateSqL4DirEq39a; ring

/-- Exact double-angle reduction $r^2(\theta)|_{L=4} = \frac{3 + \cos(4\theta)}{256} \pi^2 N^3$. -/
noncomputable def rateSqL4DirRepaired (N : ℕ) (θ : ℝ) : ℝ :=
  ((3 + Real.cos (4 * θ)) / 256) * Real.pi ^ 2 * (N : ℝ) ^ 3

/-- Definitional expansion of `rateSqL4DirRepaired`. -/
theorem rateSqL4DirRepaired_def (N : ℕ) (θ : ℝ) :
    rateSqL4DirRepaired N θ = ((3 + Real.cos (4 * θ)) / 256) * Real.pi ^ 2 * (N : ℝ) ^ 3 := rfl

/-- `rateSqL4DirEq39a` simplifies identically to $\frac{\cos^2(2\theta) + 1}{128} \pi^2 N^3$. -/
theorem rateSqL4DirEq39a_eq_cos_sq_add_one (N : ℕ) (θ : ℝ) :
    rateSqL4DirEq39a N θ = ((Real.cos (2 * θ) ^ 2 + 1) / 128) * Real.pi ^ 2 * (N : ℝ) ^ 3 := by
  unfold rateSqL4DirEq39a; set u : ℝ := θ - Real.pi / 4
  rw [show θ + Real.pi / 4 = u + Real.pi / 2 by simp [u]; ring, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  have h_double : 2 * Real.sin u * Real.cos u = -Real.cos (2 * θ) := by
    rw [← Real.sin_two_mul, show 2 * u = 2 * θ - Real.pi / 2 by simp [u]; ring,
      Real.sin_sub_pi_div_two]
  have h_prod_sq : 4 * Real.sin u ^ 2 * Real.cos u ^ 2 = Real.cos (2 * θ) ^ 2 := by
    calc 4 * Real.sin u ^ 2 * Real.cos u ^ 2 = (2 * Real.sin u * Real.cos u) ^ 2 := by ring
      _ = Real.cos (2 * θ) ^ 2 := by rw [h_double]; ring
  linear_combination ((N : ℝ) ^ 3 * Real.pi ^ 2 / 128) * Real.cos_sq_add_sin_sq u +
    ((N : ℝ) ^ 3 * Real.pi ^ 2 / 128) * h_prod_sq

/-- Applying $\cos^2(2\theta) = \frac{1 + \cos(4\theta)}{2}$ reduces `rateSqL4DirEq39a` to
`rateSqL4DirRepaired`. -/
theorem rateSqL4DirEq39a_eq_repaired (N : ℕ) (θ : ℝ) :
    rateSqL4DirEq39a N θ = rateSqL4DirRepaired N θ := by
  rw [rateSqL4DirEq39a_eq_cos_sq_add_one]; unfold rateSqL4DirRepaired
  rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ)]; ring

/-- On the illuminated quadrant $[\pi / 4, 3\pi / 4]$, substituting
`dirFieldFactor (directiveExponent 4)` at `sectorAngle 4 1` and `sectorAngle 4 4` into
`angleRateSqLeadL4` yields `rateSqL4DirEq39a`. -/
theorem angleRateSqLeadL4_dir_eq_rateSqL4DirEq39a (N : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4))
    (hF1 : F θ 1 = dirFieldFactor (directiveExponent 4) θ (sectorAngle 4 1))
    (hF4 : F θ 4 = dirFieldFactor (directiveExponent 4) θ (sectorAngle 4 4)) :
    angleRateSqLeadL4 N F θ = rateSqL4DirEq39a N θ := by
  obtain ⟨hc1, hc4⟩ := cos_sub_sectorAngle_four_nonneg_of_mem_Icc θ hθ
  have h_shift : angleRateSqLeadL4 N F θ = rateSqL4DirEq39a N (θ - Real.pi / 2) := by
    rw [angleRateSqLeadL4_def, rateSqL4DirEq39a_def,
      hF1, hF4, dirFieldFactor_four_sq θ _ hc1, dirFieldFactor_four_sq θ _ hc4,
      show θ - sectorAngle 4 1 = (θ - Real.pi / 2) - Real.pi / 4 by
        rw [sectorAngle_def]; push_cast; ring,
      show θ - sectorAngle 4 4 = ((θ - Real.pi / 2) + Real.pi / 4) - 2 * Real.pi by
        rw [sectorAngle_def]; push_cast; ring, Real.cos_sub_two_pi, Real.sin_sub_two_pi]; ring
  rw [h_shift, rateSqL4DirEq39a_eq_repaired, rateSqL4DirEq39a_eq_repaired]
  unfold rateSqL4DirRepaired
  rw [show 4 * (θ - Real.pi / 2) = 4 * θ - 2 * Real.pi by ring, Real.cos_sub_two_pi]

/-- Un-halved sign-flipped expression $((3 - \cos(4\theta)) / 128) \pi^2 N^3$ printed for
$L = 4$. -/
noncomputable def rateSqL4DirPaperEq39b (N : ℕ) (θ : ℝ) : ℝ :=
  ((3 - Real.cos (4 * θ)) / 128) * Real.pi ^ 2 * (N : ℝ) ^ 3

/-- Definitional expansion of `rateSqL4DirPaperEq39b`. -/
theorem rateSqL4DirPaperEq39b_def (N : ℕ) (θ : ℝ) :
    rateSqL4DirPaperEq39b N θ = ((3 - Real.cos (4 * θ)) / 128) * Real.pi ^ 2 * (N : ℝ) ^ 3 := rfl

/-- Sign-flipped expression $\frac{3 - \cos(4\theta)}{256} \pi^2 N^3$ printed for $L = 4$. -/
noncomputable def tableRateSqL4DirPrinted (N : ℕ) (θ : ℝ) : ℝ :=
  ((3 - Real.cos (4 * θ)) / 256) * Real.pi ^ 2 * (N : ℝ) ^ 3

/-- Definitional expansion of `tableRateSqL4DirPrinted`. -/
theorem tableRateSqL4DirPrinted_def (N : ℕ) (θ : ℝ) :
    tableRateSqL4DirPrinted N θ =
      ((3 - Real.cos (4 * θ)) / 256) * Real.pi ^ 2 * (N : ℝ) ^ 3 := rfl

/-- Counterexample at $N = 4$, $\theta = \pi / 4$ distinguishing `rateSqL4DirEq39a` from
`rateSqL4DirPaperEq39b`. -/
theorem rateSqL4DirEq39a_ne_paperEq39b_counterexample :
    rateSqL4DirEq39a 4 (Real.pi / 4) ≠ rateSqL4DirPaperEq39b 4 (Real.pi / 4) := by
  rw [rateSqL4DirEq39a_eq_repaired]; unfold rateSqL4DirRepaired rateSqL4DirPaperEq39b
  rw [show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]
  intro h; push_cast at h; linarith [sq_pos_of_pos Real.pi_pos]

/-- Counterexample at $N = 4$, $\theta = 0$ distinguishing `rateSqL4DirEq39a` from
`tableRateSqL4DirPrinted`. -/
theorem rateSqL4DirEq39a_ne_tablePrinted_counterexample :
    rateSqL4DirEq39a 4 0 ≠ tableRateSqL4DirPrinted 4 0 := by
  rw [rateSqL4DirEq39a_eq_repaired]; unfold rateSqL4DirRepaired tableRateSqL4DirPrinted
  rw [mul_zero, Real.cos_zero]; intro h; push_cast at h; linarith [sq_pos_of_pos Real.pi_pos]

end Papers.arxiv_2406_15945
