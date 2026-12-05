module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Satish Vedula, Koto
   Omiloli, and Olugbenga Moses Anubi, "Fault-Ride-Through (FRT) Control of a grid-connected
   Fixed-Speed Wind Energy Conversion System using STATCOM", arXiv:2407.03429 (v1),
   https://arxiv.org/abs/2407.03429v1. Original paper copyright (c) 2024 Ayobami Olajube, Satish
   Vedula, Koto Omiloli, and Olugbenga Moses Anubi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2407_03429.ParkTransform
public import Papers.arxiv_2407_03429.WindTurbine

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shunt STATCOM $dq$ Filter Dynamics, Cascaded PI Controllers, and FRT Voltage Regulation

Lean 4 formalization of the shunt static synchronous compensator (STATCOM) state-space model,
cascaded proportional-integral (PI) DC-link and point-of-common-coupling (PCC) fault-ride-through
(FRT) control architecture, and Section VI three-phase fault simulation benchmark of Olajube,
Vedula, Omiloli, and Anubi (`arXiv:2407.03429v1`; all declarations in
`namespace Papers.arxiv_2407_03429`).

## Main declarations

- **Section IV-C STATCOM $dq$ filter dynamics, Park derivation, Assumption 1, and passivity**:
  - `statcomImpedanceMatrix`, `det_statcomImpedanceMatrix`, `isUnit_statcomImpedanceMatrix`,
    `isUnit_statcomImpedanceMatrix_of_pos`, `dotProduct_statcomImpedanceMatrix_mulVec`,
    `dotProduct_statcomImpedanceMatrix_mulVec_self`.
  - `IsStatcomDQTrajectory`, `isStatcomDQTrajectory_of_abc`,
    `isStatcomDQTrajectory_of_balanced_abc`.
  - `assumption1_capacitor_current_error_le`, `assumption1_zero_capacitance_current_eq`.
  - `statcomFilterEnergy`, `hasDerivAt_statcomFilterEnergy`, `statcom_matched_voltage_norm_sq_eq`.
  - `statcomSteadyStateVoltage`, `statcomSteadyStateVoltage_iff`, `isStatcomDQTrajectory_const_iff`.
  - `statcomActivePower`, `statcomReactivePower`, `statcomActivePower_aligned`,
    `statcomReactivePower_aligned`.
  - `pwmThreePhaseVoltageRef`, `isBalancedThreePhase_pwmThreePhaseVoltageRef`,
    `parkTransform_pwmThreePhaseVoltageRef`, `dotProduct_pwmThreePhaseVoltageRef_self`.
- **Section V cascaded PI controllers and internal-model zero steady-state error**:
  - `piController`, `idRefPI`, `iqRefPI`, `idRefPI_eq_piController`, `iqRefPI_eq_piController`.
  - `hasDerivAt_piController`, `hasDerivAt_idRefPI`, `hasDerivAt_iqRefPI`.
  - `eq_zero_of_tendsto_of_piController_bdd`, `vdc_lim_eq_of_idRefPI_bdd`,
    `vg_lim_eq_of_iqRefPI_bdd`.
- **Closed-loop STATCOM PI current convergence, outer voltage loops, and FRT benchmark**:
  - `IsClosedLoopStatcomPICurrent`, `IsDecoupledClosedLoopStatcomPICurrent`,
    `isClosedLoopStatcomPICurrent_zero_of_decoupled`, `closedLoopStatcomPICurrent_exp_decay`,
    `tendsto_closedLoopStatcomPICurrent`, `decoupledClosedLoopStatcomPICurrent_exp_decay`,
    `tendsto_decoupledClosedLoopStatcomPICurrent`.
  - `IsOuterDCLinkPILoop`, `outerDCLinkPILoop_exp_decay`, `tendsto_outerDCLinkPILoop`.
  - `pccSagAttenuationFactor`, `pccSagAttenuationFactor_bounds`, `pcc_pi_error_eq_attenuated`,
    `pcc_pi_postfault_voltage_eq`, `tendsto_pcc_pi_postfault_voltage`.
  - `benchmarkFaultSag`, `benchmarkVpccUncomp`, `benchmarkCompError`, `benchmarkVpccComp`,
    `frt_statcom_joint_benchmark_witness`.

## Source correspondence

- Section IV-C (`\label{statcom}`,
  Assumption 1, `main.tex` lines 264–273):
  - Synchronous-frame STATCOM filter equation
    $l_f \frac{d\mathbf{i}_t}{dt} = -(r_f - \omega l_f J)\mathbf{i}_t + \mathbf{v}_t - \mathbf{v}$
    and its Park derivation from balanced three-phase RL filter equations:
    `statcomImpedanceMatrix`, `IsStatcomDQTrajectory`, `isStatcomDQTrajectory_of_abc`,
    `isStatcomDQTrajectory_of_balanced_abc`, `statcomFilterEnergy`,
    `hasDerivAt_statcomFilterEnergy`, `statcom_matched_voltage_norm_sq_eq`,
    `statcomSteadyStateVoltage`.
  - Assumption 1 negligible filter-capacitor approximation ($C_f \approx 0 \implies
    \mathbf{v}_c \approx \mathbf{v}$): `assumption1_capacitor_current_error_le`,
    `assumption1_zero_capacitance_current_eq`.
- Section V (`\label{sec:lvrt control}`,
  `main.tex` lines 274–285):
  - Outer DC-link PI reference $i_{d\mathrm{ref}}$ and PCC reactive-current PI
    reference $i_{q\mathrm{ref}}$, inverse-Park PWM reference
    $v_{abc\mathrm{ref}}$, and closed-loop inner/outer PI exponential stability:
    `piController`, `idRefPI`, `iqRefPI`, `pwmThreePhaseVoltageRef`,
    `eq_zero_of_tendsto_of_piController_bdd`, `closedLoopStatcomPICurrent_exp_decay`,
    `outerDCLinkPILoop_exp_decay`, `pcc_pi_postfault_voltage_eq`.
- Section VI (`\label{sec:simulation results}`, `main.tex` lines 286–331):
  - Uncompensated vs. STATCOM-compensated PCC fault response across `[0.8, 0.82]` at rated
    $50\,\mathrm{Hz}$ grid frequency: `benchmarkFaultSag`, `benchmarkVpccUncomp`,
    `benchmarkCompError`, `benchmarkVpccComp`, `frt_statcom_joint_benchmark_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03429

/-! ### Private planar derivative and calculus helpers -/

private lemma hasDerivAt_dotProduct_fin2 {f g : ℝ → Fin 2 → ℝ} {df dg : Fin 2 → ℝ} {t : ℝ}
    (hf : ∀ k : Fin 2, HasDerivAt (fun s ↦ f s k) (df k) t)
    (hg : ∀ k : Fin 2, HasDerivAt (fun s ↦ g s k) (dg k) t) :
    HasDerivAt (fun s ↦ dotProduct (f s) (g s))
      (dotProduct df (g t) + dotProduct (f t) dg) t := by
  have h0 := (hf 0).mul (hg 0)
  have h1 := (hf 1).mul (hg 1)
  have hsum : HasDerivAt (fun s ↦ f s 0 * g s 0 + f s 1 * g s 1)
      ((df 0 * g t 0 + f t 0 * dg 0) + (df 1 * g t 1 + f t 1 * dg 1)) t :=
    h0.add h1
  have hfun : (fun s ↦ dotProduct (f s) (g s)) = fun s ↦ f s 0 * g s 0 + f s 1 * g s 1 := by
    ext s
    simp [dotProduct, Fin.sum_univ_two]
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Fin.sum_univ_two]
  ring

private lemma hasDerivAt_dotProduct_self_fin2 {f : ℝ → Fin 2 → ℝ} {df : Fin 2 → ℝ} {t : ℝ}
    (hf : ∀ k : Fin 2, HasDerivAt (fun s ↦ f s k) (df k) t) :
    HasDerivAt (fun s ↦ dotProduct (f s) (f s)) (2 * dotProduct (f t) df) t := by
  refine (hasDerivAt_dotProduct_fin2 hf hf).congr_deriv ?_
  simp only [dotProduct, Fin.sum_univ_two]
  ring

private lemma hasDerivAt_exp_linear (a b s : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (a * (u - b))) (Real.exp (a * (s - b)) * a) s :=
  (((hasDerivAt_id' s).sub_const b).const_mul a).exp.congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {γ : ℝ} (hγ : 0 < γ) (t0 : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (-γ * (t - t0))) Filter.atTop (nhds 0) := by
  have htop : Filter.Tendsto (fun t : ℝ ↦ γ * (t - t0)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-t0) Filter.tendsto_id).const_mul_atTop hγ
  have hbot : Filter.Tendsto (fun t : ℝ ↦ -γ * (t - t0)) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp htop).congr fun t ↦ by simp [Function.comp, neg_mul]
  exact (Real.tendsto_exp_atBot.comp hbot).congr fun _ ↦ rfl

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t0 t : ℝ) :
    f t = f t0 := by
  have hant : Antitone f := antitone_of_hasDerivAt_nonpos hf (fun _ ↦ le_rfl)
  have hneg : Antitone (fun s ↦ -f s) :=
    antitone_of_hasDerivAt_nonpos (fun s ↦ (hf s).fun_neg.congr_deriv neg_zero) (fun _ ↦ le_rfl)
  rcases le_total t0 t with hle | hle
  · exact le_antisymm (hant hle) (neg_le_neg_iff.mp (hneg hle))
  · exact le_antisymm (neg_le_neg_iff.mp (hneg hle)) (hant hle)

/-! ### Section IV-C STATCOM $dq$ filter dynamics and Assumption 1 reduction -/

/-- Synchronous-frame STATCOM filter impedance matrix $Z_f(\omega) = r_f I_2 - \omega l_f J$
coupling direct and quadrature filter currents at resistance `rf`, grid angular frequency `ω`,
and filter inductance `lf`. -/
def statcomImpedanceMatrix (rf ω lf : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rf • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (ω * lf) • skewJ

/-- Definitional equation for `statcomImpedanceMatrix`. -/
theorem statcomImpedanceMatrix_def (rf ω lf : ℝ) :
    statcomImpedanceMatrix rf ω lf =
      rf • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (ω * lf) • skewJ := by
  rfl

@[simp, grind =]
theorem statcomImpedanceMatrix_zero_zero (rf ω lf : ℝ) :
    statcomImpedanceMatrix rf ω lf 0 0 = rf := by
  rw [statcomImpedanceMatrix_def]
  simp

@[simp, grind =]
theorem statcomImpedanceMatrix_zero_one (rf ω lf : ℝ) :
    statcomImpedanceMatrix rf ω lf 0 1 = -(ω * lf) := by
  rw [statcomImpedanceMatrix_def]
  simp

@[simp, grind =]
theorem statcomImpedanceMatrix_one_zero (rf ω lf : ℝ) :
    statcomImpedanceMatrix rf ω lf 1 0 = ω * lf := by
  rw [statcomImpedanceMatrix_def]
  simp

@[simp, grind =]
theorem statcomImpedanceMatrix_one_one (rf ω lf : ℝ) :
    statcomImpedanceMatrix rf ω lf 1 1 = rf := by
  rw [statcomImpedanceMatrix_def]
  simp

/-- Determinant of the STATCOM filter impedance matrix:
$\det(r_f I_2 - \omega l_f J) = r_f^2 + (\omega l_f)^2$. -/
@[simp]
theorem det_statcomImpedanceMatrix (rf ω lf : ℝ) :
    (statcomImpedanceMatrix rf ω lf).det = rf ^ 2 + (ω * lf) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [statcomImpedanceMatrix_zero_zero, statcomImpedanceMatrix_one_one,
    statcomImpedanceMatrix_zero_one, statcomImpedanceMatrix_one_zero]
  ring

/-- The STATCOM filter impedance matrix is invertible whenever $r_f^2 + (\omega l_f)^2 \ne 0$. -/
theorem isUnit_statcomImpedanceMatrix {rf ω lf : ℝ} (h : rf ^ 2 + (ω * lf) ^ 2 ≠ 0) :
    IsUnit (statcomImpedanceMatrix rf ω lf) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_statcomImpedanceMatrix]
  exact Ne.isUnit h

/-- For strictly positive filter resistance $r_f > 0$, the STATCOM filter impedance matrix is
invertible at every frequency $\omega$ and inductance $l_f$. -/
theorem isUnit_statcomImpedanceMatrix_of_pos {rf : ℝ} (hrf : 0 < rf) (ω lf : ℝ) :
    IsUnit (statcomImpedanceMatrix rf ω lf) :=
  isUnit_statcomImpedanceMatrix (by positivity)

/-- Symmetric dissipation identity for the STATCOM filter impedance matrix:
$x^\top (r_f I_2 - \omega l_f J) x = r_f (x^\top x)$, independent of $\omega$ and $l_f$. -/
theorem dotProduct_statcomImpedanceMatrix_mulVec (rf ω lf : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x ((statcomImpedanceMatrix rf ω lf).mulVec x) = rf * dotProduct x x := by
  rw [statcomImpedanceMatrix_def]
  exact dotProduct_self_sub_skewJ_mulVec rf (ω * lf) x

/-- Euclidean norm-square identity for the STATCOM filter impedance matrix:
$\|(r_f I_2 - \omega l_f J) x\|_2^2 = (r_f^2 + (\omega l_f)^2) \|x\|_2^2$. -/
theorem dotProduct_statcomImpedanceMatrix_mulVec_self (rf ω lf : ℝ) (x : Fin 2 → ℝ) :
    dotProduct ((statcomImpedanceMatrix rf ω lf).mulVec x)
        ((statcomImpedanceMatrix rf ω lf).mulVec x) =
      (rf ^ 2 + (ω * lf) ^ 2) * dotProduct x x := by
  rw [statcomImpedanceMatrix_def]
  exact dotProduct_sub_skewJ_mulVec_self rf (ω * lf) x

/-- Predicate stating that two-axis synchronous-frame trajectories `(it, vt, v)` satisfy the
STATCOM filter differential equation
$l_f \frac{d\mathbf{i}_t}{dt}(t) = -(r_f I_2 - \omega(t) l_f J)\mathbf{i}_t(t)
+ \mathbf{v}_t(t) - \mathbf{v}(t)$ on $\mathbb{R}$. -/
def IsStatcomDQTrajectory (lf rf : ℝ) (ω : ℝ → ℝ) (it vt v : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dit : Fin 2 → ℝ,
    (∀ k : Fin 2, HasDerivAt (fun s ↦ it s k) (dit k) t) ∧
    lf • dit = -(statcomImpedanceMatrix rf (ω t) lf).mulVec (it t) + vt t - v t

/-- Definitional characterization of `IsStatcomDQTrajectory`. -/
theorem isStatcomDQTrajectory_def (lf rf : ℝ) (ω : ℝ → ℝ) (it vt v : ℝ → Fin 2 → ℝ) :
    IsStatcomDQTrajectory lf rf ω it vt v ↔
      ∀ t : ℝ, ∃ dit : Fin 2 → ℝ,
        (∀ k : Fin 2, HasDerivAt (fun s ↦ it s k) (dit k) t) ∧
        lf • dit = -(statcomImpedanceMatrix rf (ω t) lf).mulVec (it t) + vt t - v t := by
  rfl

@[simp, grind =]
theorem isStatcomDQTrajectory_iff (lf rf : ℝ) (ω : ℝ → ℝ) (it vt v : ℝ → Fin 2 → ℝ) :
    IsStatcomDQTrajectory lf rf ω it vt v ↔
      ∀ t : ℝ, ∃ dit : Fin 2 → ℝ,
        (∀ k : Fin 2, HasDerivAt (fun s ↦ it s k) (dit k) t) ∧
        lf • dit = -(statcomImpedanceMatrix rf (ω t) lf).mulVec (it t) + vt t - v t := by
  rfl

/-- Coordinate transformation of three-phase STATCOM RL filter dynamics
$l_f \dot{\mathbf{i}}_{t,abc}(t) = -r_f \mathbf{i}_{t,abc}(t) + \mathbf{v}_{t,abc}(t)
- \mathbf{v}_{abc}(t)$ into synchronous $dq$ coordinates under $\dot{\theta}(t) = \omega(t)$,
yielding the rotational coupling term $\omega(t) l_f J \mathbf{i}_{t,dq}(t)$. -/
theorem isStatcomDQTrajectory_of_abc {lf rf : ℝ} {θ ω : ℝ → ℝ}
    {it_abc vt_abc v_abc : ℝ → Fin 3 → ℝ}
    (hθ : ∀ t : ℝ, HasGridFrequency θ ω t)
    (habc : ∀ t : ℝ, ∃ dit_abc : Fin 3 → ℝ,
      (∀ j : Fin 3, HasDerivAt (fun s ↦ it_abc s j) (dit_abc j) t) ∧
      lf • dit_abc = -(rf • it_abc t) + vt_abc t - v_abc t) :
    IsStatcomDQTrajectory lf rf ω
      (fun t ↦ (parkDQProj (θ t)).mulVec (it_abc t))
      (fun t ↦ (parkDQProj (θ t)).mulVec (vt_abc t))
      (fun t ↦ (parkDQProj (θ t)).mulVec (v_abc t)) := by
  intro t
  obtain ⟨dit_abc, hderiv, heq⟩ := habc t
  refine ⟨ω t • skewJ.mulVec ((parkDQProj (θ t)).mulVec (it_abc t)) +
    (parkDQProj (θ t)).mulVec dit_abc,
    fun k ↦ (hθ t).hasDerivAt_parkDQProj_mulVec hderiv k, ?_⟩
  have hproj : (parkDQProj (θ t)).mulVec (lf • dit_abc) =
      (parkDQProj (θ t)).mulVec (-(rf • it_abc t) + vt_abc t - v_abc t) :=
    congr_arg (parkDQProj (θ t)).mulVec heq
  rw [Matrix.mulVec_smul] at hproj
  ext k
  have hk := congr_fun hproj k
  rw [statcomImpedanceMatrix_def]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hk ⊢
  have hlin : (parkDQProj (θ t)).mulVec (-(rf • it_abc t) + vt_abc t - v_abc t) k =
      -rf * ((parkDQProj (θ t)).mulVec (it_abc t) k) +
        (parkDQProj (θ t)).mulVec (vt_abc t) k -
        (parkDQProj (θ t)).mulVec (v_abc t) k := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin] at hk
  linarith

/-- Full balanced three-phase Park derivation of the STATCOM $dq$ state-space model: when the
three-phase filter currents and voltages are balanced and satisfy the RL filter ODE with
$\dot{\theta} = \omega$, their $dq$ projections satisfy `IsStatcomDQTrajectory` while all
zero-sequence ($0$-axis) components vanish identically. -/
theorem isStatcomDQTrajectory_of_balanced_abc {lf rf : ℝ} {θ ω : ℝ → ℝ}
    {it_abc vt_abc v_abc : ℝ → Fin 3 → ℝ}
    (hθ : ∀ t : ℝ, HasGridFrequency θ ω t)
    (habc : ∀ t : ℝ, ∃ dit_abc : Fin 3 → ℝ,
      (∀ j : Fin 3, HasDerivAt (fun s ↦ it_abc s j) (dit_abc j) t) ∧
      lf • dit_abc = -(rf • it_abc t) + vt_abc t - v_abc t)
    (hbal : ∀ t : ℝ, IsBalancedThreePhase (it_abc t) ∧
      IsBalancedThreePhase (vt_abc t) ∧ IsBalancedThreePhase (v_abc t)) :
    IsStatcomDQTrajectory lf rf ω
      (fun t ↦ (parkDQProj (θ t)).mulVec (it_abc t))
      (fun t ↦ (parkDQProj (θ t)).mulVec (vt_abc t))
      (fun t ↦ (parkDQProj (θ t)).mulVec (v_abc t)) ∧
    ∀ t : ℝ, parkTransform (θ t) (it_abc t) 2 = 0 ∧
      parkTransform (θ t) (vt_abc t) 2 = 0 ∧
      parkTransform (θ t) (v_abc t) 2 = 0 := by
  refine ⟨isStatcomDQTrajectory_of_abc hθ habc, fun t ↦ ?_⟩
  obtain ⟨hi, hvt, hv⟩ := hbal t
  exact ⟨(parkTransform_two_eq_zero_iff (θ t) (it_abc t)).mpr hi,
    (parkTransform_two_eq_zero_iff (θ t) (vt_abc t)).mpr hvt,
    (parkTransform_two_eq_zero_iff (θ t) (v_abc t)).mpr hv⟩

/-- Small-filter-capacitor current discrepancy bound: if a shunt filter capacitor $C_f \ge 0$
satisfies Kirchhoff's current law $C_f \dot{\mathbf{v}}_c = \mathbf{i}_t - \mathbf{i}_g$ with
componentwise voltage slew rate $|\dot{v}_{c,k}| \le B$, then $|i_{t,k} - i_{g,k}| \le C_f B$. -/
theorem assumption1_capacitor_current_error_le {Cf B : ℝ} {dvc it ig : Fin 2 → ℝ}
    (hCf : 0 ≤ Cf) (hkcl : Cf • dvc = it - ig) (hbdd : ∀ k : Fin 2, |dvc k| ≤ B) (k : Fin 2) :
    |it k - ig k| ≤ Cf * B := by
  have hk : Cf * dvc k = it k - ig k := by
    simpa [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using congr_fun hkcl k
  rw [← hk, abs_mul, abs_of_nonneg hCf]
  exact mul_le_mul_of_nonneg_left (hbdd k) hCf

/-- Exact vanishing-capacitance limit ($C_f = 0$, filter capacitor voltage locked to grid voltage):
the converter filter current $\mathbf{i}_t$ coincides identically with the grid-injected current
$\mathbf{i}_g$. -/
theorem assumption1_zero_capacitance_current_eq {dvc it ig : Fin 2 → ℝ}
    (hkcl : (0 : ℝ) • dvc = it - ig) : it = ig := by
  rw [zero_smul, eq_comm, sub_eq_zero] at hkcl
  exact hkcl

/-- Magnetic energy $E_f(\mathbf{i}_t) = \frac{1}{2} l_f \|\mathbf{i}_t\|_2^2$ stored in the
STATCOM coupling filter inductance $l_f$. -/
noncomputable def statcomFilterEnergy (lf : ℝ) (it : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * lf * dotProduct it it

/-- Definitional equation for `statcomFilterEnergy`. -/
theorem statcomFilterEnergy_def (lf : ℝ) (it : Fin 2 → ℝ) :
    statcomFilterEnergy lf it = (1 / 2) * lf * dotProduct it it := by
  rfl

/-- Open-loop passivity and power-balance identity along any STATCOM $dq$ trajectory with
arbitrary time-varying frequency $\omega(t)$:
$\frac{d}{dt}\left(\frac{1}{2} l_f \|\mathbf{i}_t(t)\|_2^2\right)
= -r_f \|\mathbf{i}_t(t)\|_2^2 + \mathbf{i}_t(t)^\top (\mathbf{v}_t(t) - \mathbf{v}(t))$. -/
theorem hasDerivAt_statcomFilterEnergy {lf rf : ℝ} {ω : ℝ → ℝ} {it vt v : ℝ → Fin 2 → ℝ}
    (h : IsStatcomDQTrajectory lf rf ω it vt v) (t : ℝ) :
    HasDerivAt (fun s ↦ statcomFilterEnergy lf (it s))
      (-rf * dotProduct (it t) (it t) + dotProduct (it t) (vt t - v t)) t := by
  obtain ⟨dit, hderiv, heq⟩ := h t
  have hdot := (hasDerivAt_dotProduct_self_fin2 hderiv).const_mul ((1 / 2) * lf)
  have hfun : (fun s ↦ statcomFilterEnergy lf (it s)) =
      fun s ↦ (1 / 2) * lf * dotProduct (it s) (it s) := by
    rfl
  rw [hfun]
  refine hdot.congr_deriv ?_
  have hscale : (1 / 2) * lf * (2 * dotProduct (it t) dit) = dotProduct (it t) (lf • dit) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hscale, heq]
  have hsplit : dotProduct (it t) (-(statcomImpedanceMatrix rf (ω t) lf).mulVec (it t) + vt t - v t)
      = -dotProduct (it t) ((statcomImpedanceMatrix rf (ω t) lf).mulVec (it t)) +
        dotProduct (it t) (vt t - v t) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [hsplit, dotProduct_statcomImpedanceMatrix_mulVec]
  ring

/-- Exact closed-form exponential evolution of $\|\mathbf{i}_t(t)\|_2^2$ under matched inverter and
grid voltages ($\mathbf{v}_t = \mathbf{v}$) for arbitrary time-varying frequency $\omega(t)$:
$\|\mathbf{i}_t(t)\|_2^2 = \exp\!\left(-\frac{2 r_f}{l_f}(t - t_0)\right)
\|\mathbf{i}_t(t_0)\|_2^2$. -/
theorem statcom_matched_voltage_norm_sq_eq {lf rf : ℝ} {ω : ℝ → ℝ} {it v : ℝ → Fin 2 → ℝ}
    (hlf : 0 < lf) (h : IsStatcomDQTrajectory lf rf ω it v v) (t0 t : ℝ) :
    dotProduct (it t) (it t) =
      Real.exp (-(2 * rf / lf) * (t - t0)) * dotProduct (it t0) (it t0) := by
  have hlf_ne : lf ≠ 0 := hlf.ne'
  let α : ℝ := 2 * rf / lf
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * dotProduct (it s) (it s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hE := hasDerivAt_statcomFilterEnergy h s
    have hnorm : HasDerivAt (fun u ↦ dotProduct (it u) (it u))
        (-α * dotProduct (it s) (it s)) s := by
      have hscaled := hE.const_mul (2 / lf)
      have hfun : (fun u ↦ (2 / lf) * statcomFilterEnergy lf (it u)) =
          fun u ↦ dotProduct (it u) (it u) := by
        ext u
        rw [statcomFilterEnergy_def]
        field_simp
      rw [hfun] at hscaled
      refine hscaled.congr_deriv ?_
      simp only [sub_self, dotProduct_zero, add_zero, α]
      field_simp
    have hexp : HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s :=
      ((hasDerivAt_id' s).const_mul α).exp.congr_deriv (by ring)
    exact (hexp.mul hnorm).congr_deriv (by ring)
  have hconst : g t = g t0 := eq_of_hasDerivAt_zero hg_deriv t0 t
  have hmul := congr_arg (fun z ↦ Real.exp (-(α * t)) * z) hconst
  dsimp only [g] at hmul
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add] at hmul
  have hexp_eq : -(α * t) + α * t0 = -(2 * rf / lf) * (t - t0) := by
    dsimp only [α]
    ring
  rwa [hexp_eq] at hmul

/-- Unique steady-state inverter output voltage
$\mathbf{v}_t^* = \mathbf{v} + (r_f I_2 - \omega l_f J) \mathbf{i}_{\mathrm{ref}}$ sustaining a
constant filter current equilibrium $\mathbf{i}_t \equiv \mathbf{i}_{\mathrm{ref}}$. -/
def statcomSteadyStateVoltage (rf ω lf : ℝ) (v iref : Fin 2 → ℝ) : Fin 2 → ℝ :=
  v + (statcomImpedanceMatrix rf ω lf).mulVec iref

/-- Definitional equation for `statcomSteadyStateVoltage`. -/
theorem statcomSteadyStateVoltage_def (rf ω lf : ℝ) (v iref : Fin 2 → ℝ) :
    statcomSteadyStateVoltage rf ω lf v iref =
      v + (statcomImpedanceMatrix rf ω lf).mulVec iref := by
  rfl

/-- Equilibrium characterization of the STATCOM filter vector field: the net voltage-current drift
vanishes at $\mathbf{i}_{\mathrm{ref}}$ if and only if
$\mathbf{v}_t = \mathrm{statcomSteadyStateVoltage}\,r_f\,\omega\,l_f\,\mathbf{v}\,
\mathbf{i}_{\mathrm{ref}}$. -/
theorem statcomSteadyStateVoltage_iff (rf ω lf : ℝ) (vt v iref : Fin 2 → ℝ) :
    -(statcomImpedanceMatrix rf ω lf).mulVec iref + vt - v = 0 ↔
      vt = statcomSteadyStateVoltage rf ω lf v iref := by
  rw [statcomSteadyStateVoltage_def]
  constructor <;> intro h <;> ext k
  · have hk := congr_fun h k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hk ⊢
    linarith
  · have hk := congr_fun h k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hk ⊢
    linarith

/-- Constant trajectories $(\mathbf{i}_t \equiv \mathbf{i}_{\mathrm{ref}}, \mathbf{v}_t \equiv
\mathbf{v}_t^*, \mathbf{v} \equiv \mathbf{v}_0)$ at constant frequency $\omega$ solve
`IsStatcomDQTrajectory` if and only if $\mathbf{v}_t^*$ equals `statcomSteadyStateVoltage`. -/
theorem isStatcomDQTrajectory_const_iff (lf rf ω : ℝ) (iref vt v : Fin 2 → ℝ) :
    IsStatcomDQTrajectory lf rf (fun _ ↦ ω) (fun _ ↦ iref) (fun _ ↦ vt) (fun _ ↦ v) ↔
      vt = statcomSteadyStateVoltage rf ω lf v iref := by
  rw [← statcomSteadyStateVoltage_iff rf ω lf vt v iref]
  constructor
  · intro h
    obtain ⟨dit, hderiv, heq⟩ := h 0
    have hdit : dit = 0 := by
      ext k
      exact (hderiv k).unique (hasDerivAt_const 0 (iref k))
    rw [hdit, smul_zero, eq_comm] at heq
    exact heq
  · intro h t
    exact ⟨0, fun k ↦ hasDerivAt_const t (iref k), by rw [smul_zero, h]⟩

/-- Instantaneous $dq$ active power $P = \mathbf{v}^\top \mathbf{i}_t$ exchanged between the
STATCOM and the PCC grid bus. -/
def statcomActivePower (v it : Fin 2 → ℝ) : ℝ :=
  dotProduct v it

/-- Definitional equation for `statcomActivePower`. -/
theorem statcomActivePower_def (v it : Fin 2 → ℝ) :
    statcomActivePower v it = dotProduct v it := by
  rfl

/-- Instantaneous $dq$ reactive power $Q = \mathbf{v}^\top J \mathbf{i}_t$ exchanged between the
STATCOM and the PCC grid bus. -/
def statcomReactivePower (v it : Fin 2 → ℝ) : ℝ :=
  dotProduct v (skewJ.mulVec it)

/-- Definitional equation for `statcomReactivePower`. -/
theorem statcomReactivePower_def (v it : Fin 2 → ℝ) :
    statcomReactivePower v it = dotProduct v (skewJ.mulVec it) := by
  rfl

/-- Under PLL $d$-axis grid-voltage alignment $\mathbf{v} = [v_d, 0]^\top$, active power reduces to
$v_d i_{td}$ and depends solely on the direct-axis STATCOM current. -/
theorem statcomActivePower_aligned (vd : ℝ) (it : Fin 2 → ℝ) :
    statcomActivePower ![vd, 0] it = vd * it 0 := by
  rw [statcomActivePower_def]
  simp [dotProduct, Fin.sum_univ_two]

/-- Under PLL $d$-axis grid-voltage alignment $\mathbf{v} = [v_d, 0]^\top$, reactive power reduces
to $v_d i_{tq}$ and depends solely on the quadrature-axis STATCOM current. -/
theorem statcomReactivePower_aligned (vd : ℝ) (it : Fin 2 → ℝ) :
    statcomReactivePower ![vd, 0] it = vd * it 1 := by
  rw [statcomReactivePower_def]
  simp [dotProduct, Fin.sum_univ_two]

/-- Three-phase STATCOM PWM voltage reference
$\mathbf{v}_{abc\mathrm{ref}} = T^\top(\theta) [v_{d\mathrm{ref}}, v_{q\mathrm{ref}}, 0]^\top$
synthesized from the synchronous-frame inner-loop voltage references with zero homopolar
component. -/
noncomputable def pwmThreePhaseVoltageRef (θ vdRef vqRef : ℝ) : Fin 3 → ℝ :=
  parkInverseTransform θ ![vdRef, vqRef, 0]

/-- Definitional equation for `pwmThreePhaseVoltageRef`. -/
theorem pwmThreePhaseVoltageRef_def (θ vdRef vqRef : ℝ) :
    pwmThreePhaseVoltageRef θ vdRef vqRef = parkInverseTransform θ ![vdRef, vqRef, 0] := by
  rfl

/-- Every synthesized three-phase PWM voltage reference is balanced ($v_a + v_b + v_c = 0$). -/
theorem isBalancedThreePhase_pwmThreePhaseVoltageRef (θ vdRef vqRef : ℝ) :
    IsBalancedThreePhase (pwmThreePhaseVoltageRef θ vdRef vqRef) := by
  rw [pwmThreePhaseVoltageRef_def, isBalancedThreePhase_parkInverseTransform_iff]
  rfl

/-- Forward Park transformation of `pwmThreePhaseVoltageRef` recovers $[v_{d\mathrm{ref}},
v_{q\mathrm{ref}}, 0]^\top$. -/
@[simp]
theorem parkTransform_pwmThreePhaseVoltageRef (θ vdRef vqRef : ℝ) :
    parkTransform θ (pwmThreePhaseVoltageRef θ vdRef vqRef) = ![vdRef, vqRef, 0] := by
  rw [pwmThreePhaseVoltageRef_def, parkTransform_parkInverseTransform]

/-- Euclidean norm-square preservation of the three-phase PWM voltage reference:
$\|\mathbf{v}_{abc\mathrm{ref}}\|_2^2 = v_{d\mathrm{ref}}^2 + v_{q\mathrm{ref}}^2$. -/
theorem dotProduct_pwmThreePhaseVoltageRef_self (θ vdRef vqRef : ℝ) :
    dotProduct (pwmThreePhaseVoltageRef θ vdRef vqRef)
        (pwmThreePhaseVoltageRef θ vdRef vqRef) =
      vdRef ^ 2 + vqRef ^ 2 := by
  rw [← dotProduct_parkTransform θ, parkTransform_pwmThreePhaseVoltageRef]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-! ### Section V cascaded PI controllers and zero steady-state error -/

/-- Continuous-time proportional-integral (PI) controller output
$u(t) = K_p e(t) + K_i \int_0^t e(\tau)\,d\tau$ driven by tracking error `err`. -/
noncomputable def piController (Kp Ki : ℝ) (err : ℝ → ℝ) (t : ℝ) : ℝ :=
  Kp * err t + Ki * ∫ τ in (0 : ℝ)..t, err τ

/-- Definitional equation for `piController`. -/
theorem piController_def (Kp Ki : ℝ) (err : ℝ → ℝ) (t : ℝ) :
    piController Kp Ki err t = Kp * err t + Ki * ∫ τ in (0 : ℝ)..t, err τ := by
  rfl

@[simp, grind =]
theorem piController_zero (Kp Ki : ℝ) (err : ℝ → ℝ) :
    piController Kp Ki err 0 = Kp * err 0 := by
  simp [piController]

/-- Outer-loop DC-link voltage PI controller generating the direct-axis current reference
$i_{d\mathrm{ref}}(t) = K_p (v_{dc\mathrm{ref}}(t) - v_{dc}(t))
+ K_i \int_0^t (v_{dc\mathrm{ref}}(\tau) - v_{dc}(\tau))\,d\tau$. -/
noncomputable def idRefPI (Kp Ki : ℝ) (vdcRef vdc : ℝ → ℝ) (t : ℝ) : ℝ :=
  Kp * (vdcRef t - vdc t) + Ki * ∫ τ in (0 : ℝ)..t, (vdcRef τ - vdc τ)

/-- Definitional equation for `idRefPI`. -/
theorem idRefPI_def (Kp Ki : ℝ) (vdcRef vdc : ℝ → ℝ) (t : ℝ) :
    idRefPI Kp Ki vdcRef vdc t =
      Kp * (vdcRef t - vdc t) + Ki * ∫ τ in (0 : ℝ)..t, (vdcRef τ - vdc τ) := by
  rfl

/-- `idRefPI` expressed via the generic `piController` applied to $v_{dc\mathrm{ref}} - v_{dc}$. -/
theorem idRefPI_eq_piController (Kp Ki : ℝ) (vdcRef vdc : ℝ → ℝ) (t : ℝ) :
    idRefPI Kp Ki vdcRef vdc t = piController Kp Ki (fun τ ↦ vdcRef τ - vdc τ) t := by
  rfl

@[simp, grind =]
theorem idRefPI_zero (Kp Ki : ℝ) (vdcRef vdc : ℝ → ℝ) :
    idRefPI Kp Ki vdcRef vdc 0 = Kp * (vdcRef 0 - vdc 0) := by
  simp [idRefPI]

/-- Outer-loop PCC AC voltage PI controller generating the quadrature-axis reactive current
reference $i_{q\mathrm{ref}}(t) = K_p (v_{\mathrm{ref}}(t) - v_g(t))
+ K_i \int_0^t (v_{\mathrm{ref}}(\tau) - v_g(\tau))\,d\tau$. -/
noncomputable def iqRefPI (Kp Ki : ℝ) (vRef vg : ℝ → ℝ) (t : ℝ) : ℝ :=
  Kp * (vRef t - vg t) + Ki * ∫ τ in (0 : ℝ)..t, (vRef τ - vg τ)

/-- Definitional equation for `iqRefPI`. -/
theorem iqRefPI_def (Kp Ki : ℝ) (vRef vg : ℝ → ℝ) (t : ℝ) :
    iqRefPI Kp Ki vRef vg t =
      Kp * (vRef t - vg t) + Ki * ∫ τ in (0 : ℝ)..t, (vRef τ - vg τ) := by
  rfl

/-- `iqRefPI` expressed via the generic `piController` applied to $v_{\mathrm{ref}} - v_g$. -/
theorem iqRefPI_eq_piController (Kp Ki : ℝ) (vRef vg : ℝ → ℝ) (t : ℝ) :
    iqRefPI Kp Ki vRef vg t = piController Kp Ki (fun τ ↦ vRef τ - vg τ) t := by
  rfl

@[simp, grind =]
theorem iqRefPI_zero (Kp Ki : ℝ) (vRef vg : ℝ → ℝ) :
    iqRefPI Kp Ki vRef vg 0 = Kp * (vRef 0 - vg 0) := by
  simp [iqRefPI]

/-- Time derivative of `piController Kp Ki err` for a continuous error signal `err` differentiable
at `t`: $\dot{u}(t) = K_p \dot{e}(t) + K_i e(t)$. -/
theorem hasDerivAt_piController {Kp Ki : ℝ} {err : ℝ → ℝ} {derr t : ℝ}
    (hc : Continuous err) (hd : HasDerivAt err derr t) :
    HasDerivAt (piController Kp Ki err) (Kp * derr + Ki * err t) t :=
  (hd.const_mul Kp).add (((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul Ki)

/-- Time derivative of the DC-link current reference `idRefPI` under continuous, differentiable
voltage signals `vdcRef` and `vdc`. -/
theorem hasDerivAt_idRefPI {Kp Ki : ℝ} {vdcRef vdc : ℝ → ℝ} {dvdcRef dvdc t : ℝ}
    (hcr : Continuous vdcRef) (hc : Continuous vdc)
    (hdr : HasDerivAt vdcRef dvdcRef t) (hd : HasDerivAt vdc dvdc t) :
    HasDerivAt (idRefPI Kp Ki vdcRef vdc)
      (Kp * (dvdcRef - dvdc) + Ki * (vdcRef t - vdc t)) t :=
  hasDerivAt_piController (hcr.sub hc) (hdr.sub hd)

/-- Time derivative of the reactive current reference `iqRefPI` under continuous, differentiable
voltage signals `vRef` and `vg`. -/
theorem hasDerivAt_iqRefPI {Kp Ki : ℝ} {vRef vg : ℝ → ℝ} {dvRef dvg t : ℝ}
    (hcr : Continuous vRef) (hc : Continuous vg)
    (hdr : HasDerivAt vRef dvRef t) (hd : HasDerivAt vg dvg t) :
    HasDerivAt (iqRefPI Kp Ki vRef vg)
      (Kp * (dvRef - dvg) + Ki * (vRef t - vg t)) t :=
  hasDerivAt_piController (hcr.sub hc) (hdr.sub hd)

private lemma false_of_pos_tendsto_of_piController_bdd {Kp Ki eLim : ℝ} {err : ℝ → ℝ}
    (he : 0 < eLim) (hc : Continuous err)
    (htend : Filter.Tendsto err Filter.atTop (nhds eLim))
    (hKi : Ki ≠ 0) (hbdd : ∃ M : ℝ, ∀ t ≥ 0, |piController Kp Ki err t| ≤ M) :
    False := by
  obtain ⟨M, hM⟩ := hbdd
  have hball : Metric.ball eLim (eLim / 2) ∈ nhds eLim := Metric.ball_mem_nhds eLim (by linarith)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (htend.eventually hball)
  let T : ℝ := max 0 T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  have herr_bounds : ∀ τ ≥ T, eLim / 2 ≤ err τ ∧ |err τ| ≤ (3 / 2) * eLim := by
    intro τ hτ
    have hdist : |err τ - eLim| < eLim / 2 := by
      simpa [Real.dist_eq] using hT₀ τ ((le_max_right 0 T₀).trans hτ)
    rw [abs_lt] at hdist
    refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let I₀ : ℝ := ∫ τ in (0 : ℝ)..T, err τ
  have hKi_pos : 0 < |Ki| := abs_pos.mpr hKi
  have hlin_bound : ∀ t ≥ T,
      |Ki| * (I₀ + (t - T) * (eLim / 2)) ≤ M + |Kp| * ((3 / 2) * eLim) := by
    intro t ht
    have ht0 : 0 ≤ t := hT_nonneg.trans ht
    have hsplit : ∫ τ in (0 : ℝ)..t, err τ = I₀ + ∫ τ in T..t, err τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 T) (hc.intervalIntegrable T t)).symm
    have hmono : (t - T) * (eLim / 2) ≤ ∫ τ in T..t, err τ := by
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
        (continuous_const.intervalIntegrable T t) (hc.intervalIntegrable T t)
        (fun τ hτ ↦ (herr_bounds τ hτ.1).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have hint_ge : I₀ + (t - T) * (eLim / 2) ≤ ∫ τ in (0 : ℝ)..t, err τ := by
      linarith
    have habs_int : |Ki| * (∫ τ in (0 : ℝ)..t, err τ) ≤ |Ki * ∫ τ in (0 : ℝ)..t, err τ| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg Ki)
    have hpi_eq : Ki * ∫ τ in (0 : ℝ)..t, err τ = piController Kp Ki err t - Kp * err t := by
      rw [piController_def]
      ring
    have herr_t : |Kp * err t| ≤ |Kp| * ((3 / 2) * eLim) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (herr_bounds t ht).2 (abs_nonneg Kp)
    have hpi_t : |piController Kp Ki err t - Kp * err t| ≤
        M + |Kp| * ((3 / 2) * eLim) :=
      (abs_sub _ _).trans (add_le_add (hM t ht0) herr_t)
    calc |Ki| * (I₀ + (t - T) * (eLim / 2))
        ≤ |Ki| * (∫ τ in (0 : ℝ)..t, err τ) :=
            mul_le_mul_of_nonneg_left hint_ge (abs_nonneg Ki)
      _ ≤ |Ki * ∫ τ in (0 : ℝ)..t, err τ| := habs_int
      _ = |piController Kp Ki err t - Kp * err t| := by rw [hpi_eq]
      _ ≤ M + |Kp| * ((3 / 2) * eLim) := hpi_t
  let B : ℝ := max 0 (M + |Kp| * ((3 / 2) * eLim) - |Ki| * I₀)
  have hB : 0 ≤ B := le_max_left 0 _
  let tStar : ℝ := T + 2 * (B + 1) / (|Ki| * eLim)
  have hdenom_pos : 0 < |Ki| * eLim := mul_pos hKi_pos he
  have htStar_ge : T ≤ tStar := by
    dsimp only [tStar]
    have hpos : 0 ≤ 2 * (B + 1) / (|Ki| * eLim) := by positivity
    linarith
  have hval : |Ki| * ((tStar - T) * (eLim / 2)) = B + 1 := by
    dsimp only [tStar]
    have hne : |Ki| * eLim ≠ 0 := hdenom_pos.ne'
    field_simp
    ring
  have hle := hlin_bound tStar htStar_ge
  have hB_ge : M + |Kp| * ((3 / 2) * eLim) - |Ki| * I₀ ≤ B := le_max_right 0 _
  linarith

/-- Internal-model zero steady-state error theorem for continuous-time PI control: if a continuous
tracking error `err` converges to `eLim` as $t \to +\infty$, the integral gain `Ki` is nonzero,
and the PI control output `piController Kp Ki err` remains bounded on $[0, \infty)$, then the
steady-state error `eLim` must equal $0$. -/
theorem eq_zero_of_tendsto_of_piController_bdd {Kp Ki eLim : ℝ} {err : ℝ → ℝ}
    (hc : Continuous err) (htend : Filter.Tendsto err Filter.atTop (nhds eLim))
    (hKi : Ki ≠ 0) (hbdd : ∃ M : ℝ, ∀ t ≥ 0, |piController Kp Ki err t| ≤ M) :
    eLim = 0 := by
  rcases lt_trichotomy eLim 0 with hlt | rfl | hgt
  · exfalso
    obtain ⟨M, hM⟩ := hbdd
    refine false_of_pos_tendsto_of_piController_bdd (eLim := -eLim) (err := fun t ↦ -err t)
      (Kp := Kp) (Ki := Ki) (neg_pos.mpr hlt) hc.neg htend.neg hKi ⟨M, fun t ht ↦ ?_⟩
    have hneg : piController Kp Ki (fun s ↦ -err s) t = -piController Kp Ki err t := by
      simp only [piController_def, intervalIntegral.integral_neg]
      ring
    rw [hneg, abs_neg]
    exact hM t ht
  · rfl
  · exact (false_of_pos_tendsto_of_piController_bdd hgt hc htend hKi hbdd).elim

/-- Zero steady-state DC-link voltage error: if `vdcRef` and `vdc` are continuous with limits
`vdcRefLim` and `vdcLim` as $t \to +\infty$, `Ki ≠ 0`, and `idRefPI Kp Ki vdcRef vdc` is bounded
on $[0, \infty)$, then `vdcLim = vdcRefLim`. -/
theorem vdc_lim_eq_of_idRefPI_bdd {Kp Ki vdcRefLim vdcLim : ℝ} {vdcRef vdc : ℝ → ℝ}
    (hcr : Continuous vdcRef) (hc : Continuous vdc)
    (htr : Filter.Tendsto vdcRef Filter.atTop (nhds vdcRefLim))
    (ht : Filter.Tendsto vdc Filter.atTop (nhds vdcLim))
    (hKi : Ki ≠ 0) (hbdd : ∃ M : ℝ, ∀ t ≥ 0, |idRefPI Kp Ki vdcRef vdc t| ≤ M) :
    vdcLim = vdcRefLim := by
  have herr := eq_zero_of_tendsto_of_piController_bdd (hcr.sub hc) (htr.sub ht) hKi hbdd
  linarith

/-- Zero steady-state PCC AC voltage error: if `vRef` and `vg` are continuous with limits
`vRefLim` and `vgLim` as $t \to +\infty$, `Ki ≠ 0`, and `iqRefPI Kp Ki vRef vg` is bounded on
$[0, \infty)$, then `vgLim = vRefLim`. -/
theorem vg_lim_eq_of_iqRefPI_bdd {Kp Ki vRefLim vgLim : ℝ} {vRef vg : ℝ → ℝ}
    (hcr : Continuous vRef) (hc : Continuous vg)
    (htr : Filter.Tendsto vRef Filter.atTop (nhds vRefLim))
    (ht : Filter.Tendsto vg Filter.atTop (nhds vgLim))
    (hKi : Ki ≠ 0) (hbdd : ∃ M : ℝ, ∀ t ≥ 0, |iqRefPI Kp Ki vRef vg t| ≤ M) :
    vgLim = vRefLim := by
  have herr := eq_zero_of_tendsto_of_piController_bdd (hcr.sub hc) (htr.sub ht) hKi hbdd
  linarith

/-! ### Closed-loop STATCOM inner-loop PI current stability -/

/-- Closed-loop STATCOM inner-loop vector PI current dynamics at grid frequency `ω`, grid bus
voltage `v`, and current reference `iref`: the filter current `it` satisfies the STATCOM $dq$ ODE
under inverter command $\mathbf{v}_t(t) = \mathbf{v} + K_{pi}(\mathbf{i}_{\mathrm{ref}}
- \mathbf{i}_t(t)) + K_{ii} \mathbf{z}_i(t)$ with integrator $\dot{\mathbf{z}}_i(t) =
\mathbf{i}_{\mathrm{ref}} - \mathbf{i}_t(t)$. -/
def IsClosedLoopStatcomPICurrent (lf rf ω Kpi Kii : ℝ) (v iref : Fin 2 → ℝ)
    (it zi : ℝ → Fin 2 → ℝ) : Prop :=
  IsStatcomDQTrajectory lf rf (fun _ ↦ ω) it
    (fun t ↦ v + Kpi • (iref - it t) + Kii • zi t) (fun _ ↦ v) ∧
  ∀ t : ℝ, ∀ k : Fin 2, HasDerivAt (fun s ↦ zi s k) (iref k - it t k) t

/-- Definitional characterization of `IsClosedLoopStatcomPICurrent`. -/
theorem isClosedLoopStatcomPICurrent_def (lf rf ω Kpi Kii : ℝ) (v iref : Fin 2 → ℝ)
    (it zi : ℝ → Fin 2 → ℝ) :
    IsClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi ↔
      IsStatcomDQTrajectory lf rf (fun _ ↦ ω) it
        (fun t ↦ v + Kpi • (iref - it t) + Kii • zi t) (fun _ ↦ v) ∧
      ∀ t : ℝ, ∀ k : Fin 2, HasDerivAt (fun s ↦ zi s k) (iref k - it t k) t := by
  rfl

@[simp, grind =]
theorem isClosedLoopStatcomPICurrent_iff (lf rf ω Kpi Kii : ℝ) (v iref : Fin 2 → ℝ)
    (it zi : ℝ → Fin 2 → ℝ) :
    IsClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi ↔
      IsStatcomDQTrajectory lf rf (fun _ ↦ ω) it
        (fun t ↦ v + Kpi • (iref - it t) + Kii • zi t) (fun _ ↦ v) ∧
      ∀ t : ℝ, ∀ k : Fin 2, HasDerivAt (fun s ↦ zi s k) (iref k - it t k) t := by
  rfl

/-- Feedforward-decoupled closed-loop STATCOM inner-loop PI current dynamics, in which the
inverter command $\mathbf{v}_t(t) = \mathbf{v} - \omega l_f J \mathbf{i}_t(t)
+ K_{pi}(\mathbf{i}_{\mathrm{ref}} - \mathbf{i}_t(t)) + K_{ii} \mathbf{z}_i(t)$ explicitly cancels
rotational cross-coupling between the $d$ and $q$ axes. -/
def IsDecoupledClosedLoopStatcomPICurrent (lf rf ω Kpi Kii : ℝ) (v iref : Fin 2 → ℝ)
    (it zi : ℝ → Fin 2 → ℝ) : Prop :=
  IsStatcomDQTrajectory lf rf (fun _ ↦ ω) it
    (fun t ↦ v - (ω * lf) • skewJ.mulVec (it t) + Kpi • (iref - it t) + Kii • zi t)
    (fun _ ↦ v) ∧
  ∀ t : ℝ, ∀ k : Fin 2, HasDerivAt (fun s ↦ zi s k) (iref k - it t k) t

/-- Definitional characterization of `IsDecoupledClosedLoopStatcomPICurrent`. -/
theorem isDecoupledClosedLoopStatcomPICurrent_def (lf rf ω Kpi Kii : ℝ) (v iref : Fin 2 → ℝ)
    (it zi : ℝ → Fin 2 → ℝ) :
    IsDecoupledClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi ↔
      IsStatcomDQTrajectory lf rf (fun _ ↦ ω) it
        (fun t ↦ v - (ω * lf) • skewJ.mulVec (it t) + Kpi • (iref - it t) + Kii • zi t)
        (fun _ ↦ v) ∧
      ∀ t : ℝ, ∀ k : Fin 2, HasDerivAt (fun s ↦ zi s k) (iref k - it t k) t := by
  rfl

/-- Feedforward cross-coupling cancellation reduces `IsDecoupledClosedLoopStatcomPICurrent` at
arbitrary frequency `ω` to `IsClosedLoopStatcomPICurrent` at zero rotational coupling (`ω = 0`). -/
theorem isClosedLoopStatcomPICurrent_zero_of_decoupled {lf rf ω Kpi Kii : ℝ} {v iref : Fin 2 → ℝ}
    {it zi : ℝ → Fin 2 → ℝ}
    (h : IsDecoupledClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi) :
    IsClosedLoopStatcomPICurrent lf rf 0 Kpi Kii v iref it zi := by
  refine ⟨fun t ↦ ?_, h.2⟩
  obtain ⟨dit, hderiv, heq⟩ := h.1 t
  refine ⟨dit, hderiv, ?_⟩
  rw [heq]
  ext k
  simp only [statcomImpedanceMatrix_def, zero_mul, zero_smul, sub_zero, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def piLyapunov (lf Kii ε : ℝ) (ei ez : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * lf * dotProduct ei ei + (1 / 2) * Kii * dotProduct ez ez -
    ε * lf * dotProduct ei ez

private lemma piLyapunov_bounds {lf Kii ε : ℝ} (hlf : 0 < lf)
    (hε2 : ε ^ 2 * lf ≤ (1 / 4) * Kii) (ei ez : Fin 2 → ℝ) :
    (1 / 4) * lf * dotProduct ei ei + (1 / 4) * Kii * dotProduct ez ez ≤
        piLyapunov lf Kii ε ei ez ∧
      piLyapunov lf Kii ε ei ez ≤
        (3 / 4) * lf * dotProduct ei ei + (3 / 4) * Kii * dotProduct ez ez := by
  have hsub : 0 ≤ (1 / 4) * Kii - ε ^ 2 * lf := sub_nonneg.mpr hε2
  constructor
  · have hdiff : piLyapunov lf Kii ε ei ez -
        ((1 / 4) * lf * dotProduct ei ei + (1 / 4) * Kii * dotProduct ez ez) =
        ((1 / 4) * Kii - ε ^ 2 * lf) * (ez 0 ^ 2 + ez 1 ^ 2) +
          (lf / 4) * ((ei 0 - 2 * ε * ez 0) ^ 2 + (ei 1 - 2 * ε * ez 1) ^ 2) := by
      simp only [piLyapunov, dotProduct, Fin.sum_univ_two]; ring
    have hnn : 0 ≤ ((1 / 4) * Kii - ε ^ 2 * lf) * (ez 0 ^ 2 + ez 1 ^ 2) +
        (lf / 4) * ((ei 0 - 2 * ε * ez 0) ^ 2 + (ei 1 - 2 * ε * ez 1) ^ 2) := by positivity
    linarith
  · have hdiff : ((3 / 4) * lf * dotProduct ei ei + (3 / 4) * Kii * dotProduct ez ez) -
        piLyapunov lf Kii ε ei ez =
        ((1 / 4) * Kii - ε ^ 2 * lf) * (ez 0 ^ 2 + ez 1 ^ 2) +
          (lf / 4) * ((ei 0 + 2 * ε * ez 0) ^ 2 + (ei 1 + 2 * ε * ez 1) ^ 2) := by
      simp only [piLyapunov, dotProduct, Fin.sum_univ_two]; ring
    have hnn : 0 ≤ ((1 / 4) * Kii - ε ^ 2 * lf) * (ez 0 ^ 2 + ez 1 ^ 2) +
        (lf / 4) * ((ei 0 + 2 * ε * ez 0) ^ 2 + (ei 1 + 2 * ε * ez 1) ^ 2) := by positivity
    linarith

/-- Unconditional global exponential convergence of the closed-loop STATCOM inner-loop PI current
controller for **every** filter inductance $l_f > 0$, net damping $r_f + K_{pi} > 0$, integral
gain $K_{ii} > 0$, and rotational frequency $\omega \in \mathbb{R}$ (without requiring
cross-coupling cancellation). -/
theorem closedLoopStatcomPICurrent_exp_decay {lf rf ω Kpi Kii : ℝ} {v iref : Fin 2 → ℝ}
    {it zi : ℝ → Fin 2 → ℝ} (hlf : 0 < lf) (hR : 0 < rf + Kpi) (hKii : 0 < Kii)
    (hsys : IsClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi) :
    ∃ C ≥ 0, ∃ γ > 0, ∀ t ≥ 0,
      dotProduct (it t - iref) (it t - iref) ≤ C * Real.exp (-γ * t) := by
  let R : ℝ := rf + Kpi
  let W : ℝ := ω * lf
  let M1 : ℝ := lf + (R ^ 2 + W ^ 2) / Kii
  have hM1 : 0 < M1 := by positivity
  let ε : ℝ := min 1 (min (Kii / (4 * lf)) (R / (2 * M1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_Kii : ε ≤ Kii / (4 * lf) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_R : ε ≤ R / (2 * M1) := (min_le_right _ _).trans (min_le_right _ _)
  have hε2 : ε ^ 2 * lf ≤ (1 / 4) * Kii := by
    have h1 : ε ^ 2 * lf ≤ ε * lf := mul_le_mul_of_nonneg_right (by nlinarith) hlf.le
    have h2 : ε * lf ≤ (Kii / (4 * lf)) * lf := mul_le_mul_of_nonneg_right hε_le_Kii hlf.le
    have h3 : (Kii / (4 * lf)) * lf = (1 / 4) * Kii := by
      have hne : lf ≠ 0 := hlf.ne'; field_simp
    linarith
  have hεM1 : ε * M1 ≤ R / 2 := by
    have h1 : ε * M1 ≤ (R / (2 * M1)) * M1 := mul_le_mul_of_nonneg_right hε_le_R hM1.le
    have h2 : (R / (2 * M1)) * M1 = R / 2 := by
      have hne : M1 ≠ 0 := hM1.ne'; field_simp
    linarith
  let γ : ℝ := min (2 * R / (3 * lf)) ε
  have hγ_pos : 0 < γ := lt_min (by positivity) hε_pos
  have hγ_le1 : γ ≤ 2 * R / (3 * lf) := min_le_left _ _
  have hγ_le2 : γ ≤ ε := min_le_right _ _
  let ei : ℝ → Fin 2 → ℝ := fun s ↦ it s - iref
  let zStar : Fin 2 → ℝ := Kii⁻¹ • (statcomImpedanceMatrix rf ω lf).mulVec iref
  let ez : ℝ → Fin 2 → ℝ := fun s ↦ zi s - zStar
  let V : ℝ → ℝ := fun s ↦ piLyapunov lf Kii ε (ei s) (ez s)
  have hV_step : ∀ s : ℝ, ∃ dV : ℝ, HasDerivAt V dV s ∧ dV + γ * V s ≤ 0 := by
    intro s
    obtain ⟨dit, hderiv_i, heq_i⟩ := hsys.1 s
    have hderiv_ei : ∀ k : Fin 2, HasDerivAt (fun u ↦ ei u k) (dit k) s :=
      fun k ↦ (hderiv_i k).sub_const (iref k)
    have hderiv_ez : ∀ k : Fin 2, HasDerivAt (fun u ↦ ez u k) ((-ei s) k) s :=
      fun k ↦ ((hsys.2 s k).sub_const (zStar k)).congr_deriv (by simp [ei])
    have hlf_dit : lf • dit = -(statcomImpedanceMatrix R ω lf).mulVec (ei s) + Kii • ez s := by
      rw [heq_i]; ext k
      have hKii_inv : Kii * Kii⁻¹ = 1 := mul_inv_cancel₀ hKii.ne'
      simp only [ei, ez, zStar, R, statcomImpedanceMatrix_def, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]
      calc -(rf * it s k - ω * lf * skewJ.mulVec (it s) k) +
            (v k + Kpi * (iref k - it s k) + Kii * zi s k) - v k
          = -((rf + Kpi) * (it s k - iref k) -
              ω * lf * (skewJ.mulVec (it s) k - skewJ.mulVec iref k)) +
            Kii * zi s k - (rf * iref k - ω * lf * skewJ.mulVec iref k) * 1 := by ring
        _ = -((rf + Kpi) * (it s k - iref k) - ω * lf * skewJ.mulVec (it s - iref) k) +
            Kii * (zi s k - Kii⁻¹ * (rf * iref k - ω * lf * skewJ.mulVec iref k)) := by
              rw [← hKii_inv, Matrix.mulVec_sub]; simp only [Pi.sub_apply]; ring
    let ZR_ei : Fin 2 → ℝ := (statcomImpedanceMatrix R ω lf).mulVec (ei s)
    let dV : ℝ := -(R - ε * lf) * dotProduct (ei s) (ei s) -
      ε * Kii * dotProduct (ez s) (ez s) + ε * dotProduct ZR_ei (ez s)
    refine ⟨dV, ?_, ?_⟩
    · have hd1 := (hasDerivAt_dotProduct_self_fin2 hderiv_ei).const_mul ((1 / 2) * lf)
      have hd2 := (hasDerivAt_dotProduct_self_fin2 hderiv_ez).const_mul ((1 / 2) * Kii)
      have hd3 := (hasDerivAt_dotProduct_fin2 hderiv_ei hderiv_ez).const_mul (ε * lf)
      refine ((hd1.add hd2).sub hd3).congr_deriv ?_
      have h1 : (1 / 2) * lf * (2 * dotProduct (ei s) dit) = dotProduct (ei s) (lf • dit) := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : ε * lf * (dotProduct dit (ez s) + dotProduct (ei s) (-ei s)) =
          ε * dotProduct (lf • dit) (ez s) - ε * lf * dotProduct (ei s) (ei s) := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [h1, h2, hlf_dit]
      have h3 : dotProduct (ei s) (-ZR_ei + Kii • ez s) =
          -dotProduct (ei s) ZR_ei + Kii * dotProduct (ei s) (ez s) := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      have h4 : dotProduct (-ZR_ei + Kii • ez s) (ez s) =
          -dotProduct ZR_ei (ez s) + Kii * dotProduct (ez s) (ez s) := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      have h5 : dotProduct (ez s) (-ei s) = -dotProduct (ei s) (ez s) := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply]; ring
      rw [h3, h4, h5, dotProduct_statcomImpedanceMatrix_mulVec R ω lf (ei s)]
      dsimp only [dV]; ring
    · have hcs : ε * dotProduct ZR_ei (ez s) ≤
          (ε / Kii) * dotProduct ZR_ei ZR_ei + (1 / 4) * ε * Kii * dotProduct (ez s) (ez s) := by
        have hsq_id : (ε / Kii) * dotProduct ZR_ei ZR_ei +
            (1 / 4) * ε * Kii * dotProduct (ez s) (ez s) - ε * dotProduct ZR_ei (ez s) =
            (ε / Kii) * ((ZR_ei 0 - (Kii / 2) * ez s 0) ^ 2 +
              (ZR_ei 1 - (Kii / 2) * ez s 1) ^ 2) := by
          have hKii_ne : Kii ≠ 0 := hKii.ne'
          simp only [dotProduct, Fin.sum_univ_two]; field_simp; ring
        have hnn : 0 ≤ (ε / Kii) * ((ZR_ei 0 - (Kii / 2) * ez s 0) ^ 2 +
            (ZR_ei 1 - (Kii / 2) * ez s 1) ^ 2) := by positivity
        linarith
      rw [dotProduct_statcomImpedanceMatrix_mulVec_self R ω lf (ei s)] at hcs
      have hei_nn : 0 ≤ dotProduct (ei s) (ei s) := by
        simp only [dotProduct, Fin.sum_univ_two]; nlinarith
      have hez_nn : 0 ≤ dotProduct (ez s) (ez s) := by
        simp only [dotProduct, Fin.sum_univ_two]; nlinarith
      have hdV_le : dV ≤ -(R / 2) * dotProduct (ei s) (ei s) -
          (3 / 4) * ε * Kii * dotProduct (ez s) (ez s) := by
        have hcoef : (R / 2) * dotProduct (ei s) (ei s) ≤
            (R - ε * M1) * dotProduct (ei s) (ei s) :=
          mul_le_mul_of_nonneg_right (by linarith) hei_nn
        have hM1_id : -(R - ε * lf) * dotProduct (ei s) (ei s) +
            (ε / Kii) * ((R ^ 2 + W ^ 2) * dotProduct (ei s) (ei s)) =
            -(R - ε * M1) * dotProduct (ei s) (ei s) := by dsimp only [M1]; ring
        dsimp only [dV]; linarith
      have hV_ub := (piLyapunov_bounds hlf hε2 (ei s) (ez s)).2
      have hγV : γ * V s ≤ (R / 2) * dotProduct (ei s) (ei s) +
          (3 / 4) * ε * Kii * dotProduct (ez s) (ez s) := by
        have hγ_step1 := mul_le_mul_of_nonneg_left hV_ub hγ_pos.le
        have hc1 : γ * ((3 / 4) * lf) ≤ R / 2 := by
          have hm := mul_le_mul_of_nonneg_right hγ_le1 (show 0 ≤ (3 / 4) * lf by positivity)
          have heq : (2 * R / (3 * lf)) * ((3 / 4) * lf) = R / 2 := by
            have hne : lf ≠ 0 := hlf.ne'; field_simp; ring
          linarith
        have term1 := mul_le_mul_of_nonneg_right hc1 hei_nn
        have term2 := mul_le_mul_of_nonneg_right (by nlinarith : γ * ((3 / 4) * Kii) ≤
          (3 / 4) * ε * Kii) hez_nn
        linarith
      linarith
  choose dV hdV_deriv hdV_le using hV_step
  let F : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * V s
  have hF_antitone : Antitone F := by
    refine antitone_of_hasDerivAt_nonpos (f' := fun s ↦ Real.exp (γ * s) * (dV s + γ * V s))
      (fun s ↦ ?_) (fun s ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hdV_le s))
    have hexp : HasDerivAt (fun u ↦ Real.exp (γ * u)) (Real.exp (γ * s) * γ) s :=
      ((hasDerivAt_id' s).const_mul γ).exp.congr_deriv (by ring)
    exact (hexp.mul (hdV_deriv s)).congr_deriv (by ring)
  have hV0_nn : 0 ≤ V 0 := by
    have hlb := (piLyapunov_bounds hlf hε2 (ei 0) (ez 0)).1
    have hei0 : 0 ≤ dotProduct (ei 0) (ei 0) := by
      simp only [dotProduct, Fin.sum_univ_two]; nlinarith
    have hez0 : 0 ≤ dotProduct (ez 0) (ez 0) := by
      simp only [dotProduct, Fin.sum_univ_two]; nlinarith
    have hpos : 0 ≤ (1 / 4) * lf * dotProduct (ei 0) (ei 0) +
        (1 / 4) * Kii * dotProduct (ez 0) (ez 0) := by positivity
    linarith
  refine ⟨(4 / lf) * V 0, by positivity, γ, hγ_pos, fun t ht ↦ ?_⟩
  have hFt : Real.exp (γ * t) * V t ≤ V 0 := by simpa [F] using hF_antitone ht
  have hVt : V t ≤ V 0 * Real.exp (-γ * t) := by
    have hm := mul_le_mul_of_nonneg_left hFt (Real.exp_pos (-γ * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show -γ * t + γ * t = 0 by ring,
      Real.exp_zero, one_mul, mul_comm] at hm
  have hlb := (piLyapunov_bounds hlf hε2 (ei t) (ez t)).1
  have hez_nn : 0 ≤ dotProduct (ez t) (ez t) := by
    simp only [dotProduct, Fin.sum_univ_two]; nlinarith
  have hquarter : (1 / 4) * lf * dotProduct (ei t) (ei t) ≤ V t := by
    have hkz : 0 ≤ (1 / 4) * Kii * dotProduct (ez t) (ez t) := by positivity
    linarith
  have hfin := mul_le_mul_of_nonneg_left (hquarter.trans hVt) (show 0 ≤ 4 / lf by positivity)
  have hcancel : (4 / lf) * ((1 / 4) * lf * dotProduct (ei t) (ei t)) =
      dotProduct (ei t) (ei t) := by
    have hne : lf ≠ 0 := hlf.ne'; field_simp
  rwa [hcancel, ← mul_assoc] at hfin

private lemma tendsto_of_sq_le_exp_decay {f : ℝ → ℝ} {a C γ : ℝ} (hγ : 0 < γ)
    (h : ∀ t ≥ 0, (f t - a) ^ 2 ≤ C * Real.exp (-γ * t)) :
    Filter.Tendsto f Filter.atTop (nhds a) := by
  have hexp0 : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-γ * t)) Filter.atTop (nhds 0) := by
    simpa [sub_zero] using (tendsto_exp_neg_mul_atTop hγ 0).const_mul C
  have hsq0 : Filter.Tendsto (fun t : ℝ ↦ (f t - a) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.eventually_atTop.mpr ⟨0, h⟩)
  have habs0 : Filter.Tendsto (fun t : ℝ ↦ |f t - a|) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs (f t - a)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp habs0) ε hε] with t ht
  simpa [Real.dist_eq] using ht

/-- Global asymptotic current tracking $\mathbf{i}_t(t) \to \mathbf{i}_{\mathrm{ref}}$ as
$t \to +\infty$ for the closed-loop STATCOM inner-loop PI current controller at arbitrary grid
frequency $\omega \in \mathbb{R}$. -/
theorem tendsto_closedLoopStatcomPICurrent {lf rf ω Kpi Kii : ℝ} {v iref : Fin 2 → ℝ}
    {it zi : ℝ → Fin 2 → ℝ} (hlf : 0 < lf) (hR : 0 < rf + Kpi) (hKii : 0 < Kii)
    (hsys : IsClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi) :
    Filter.Tendsto it Filter.atTop (nhds iref) := by
  obtain ⟨C, _, γ, hγ, hdec⟩ := closedLoopStatcomPICurrent_exp_decay hlf hR hKii hsys
  rw [tendsto_pi_nhds, Fin.forall_fin_two]
  refine ⟨tendsto_of_sq_le_exp_decay (C := C) hγ (fun t ht ↦ ?_),
    tendsto_of_sq_le_exp_decay (C := C) hγ (fun t ht ↦ ?_)⟩
  · refine (?_ : (it t 0 - iref 0) ^ 2 ≤ dotProduct (it t - iref) (it t - iref)).trans (hdec t ht)
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]; nlinarith
  · refine (?_ : (it t 1 - iref 1) ^ 2 ≤ dotProduct (it t - iref) (it t - iref)).trans (hdec t ht)
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]; nlinarith

/-- Global exponential current-error decay for the feedforward-decoupled STATCOM inner-loop PI
current controller. -/
theorem decoupledClosedLoopStatcomPICurrent_exp_decay {lf rf ω Kpi Kii : ℝ} {v iref : Fin 2 → ℝ}
    {it zi : ℝ → Fin 2 → ℝ} (hlf : 0 < lf) (hR : 0 < rf + Kpi) (hKii : 0 < Kii)
    (hsys : IsDecoupledClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi) :
    ∃ C ≥ 0, ∃ γ > 0, ∀ t ≥ 0,
      dotProduct (it t - iref) (it t - iref) ≤ C * Real.exp (-γ * t) :=
  closedLoopStatcomPICurrent_exp_decay hlf hR hKii
    (isClosedLoopStatcomPICurrent_zero_of_decoupled hsys)

/-- Global asymptotic current tracking $\mathbf{i}_t(t) \to \mathbf{i}_{\mathrm{ref}}$ for the
feedforward-decoupled STATCOM inner-loop PI current controller. -/
theorem tendsto_decoupledClosedLoopStatcomPICurrent {lf rf ω Kpi Kii : ℝ} {v iref : Fin 2 → ℝ}
    {it zi : ℝ → Fin 2 → ℝ} (hlf : 0 < lf) (hR : 0 < rf + Kpi) (hKii : 0 < Kii)
    (hsys : IsDecoupledClosedLoopStatcomPICurrent lf rf ω Kpi Kii v iref it zi) :
    Filter.Tendsto it Filter.atTop (nhds iref) :=
  tendsto_closedLoopStatcomPICurrent hlf hR hKii
    (isClosedLoopStatcomPICurrent_zero_of_decoupled hsys)

/-! ### Outer-loop DC-link PI regulation and PCC FRT voltage control -/

/-- Closed-loop outer DC-link capacitor voltage regulation driven by `idRefPI`:
$C_{dc} \dot{v}_{dc}(t) = K_p (v_{dc\mathrm{ref}} - v_{dc}(t))
+ K_i \int_0^t (v_{dc\mathrm{ref}} - v_{dc}(\tau))\,d\tau$. -/
def IsOuterDCLinkPILoop (Cdc Kp Ki vdcRef : ℝ) (vdc : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dvdc : ℝ, HasDerivAt vdc dvdc t ∧
    Cdc * dvdc = idRefPI Kp Ki (fun _ ↦ vdcRef) vdc t

/-- Definitional characterization of `IsOuterDCLinkPILoop`. -/
theorem isOuterDCLinkPILoop_def (Cdc Kp Ki vdcRef : ℝ) (vdc : ℝ → ℝ) :
    IsOuterDCLinkPILoop Cdc Kp Ki vdcRef vdc ↔
      ∀ t : ℝ, ∃ dvdc : ℝ, HasDerivAt vdc dvdc t ∧
        Cdc * dvdc = idRefPI Kp Ki (fun _ ↦ vdcRef) vdc t := by
  rfl

private lemma isClosedLoopStatcom_of_outerDCLinkPILoop {Cdc Kp Ki vdcRef : ℝ} {vdc : ℝ → ℝ}
    (h : IsOuterDCLinkPILoop Cdc Kp Ki vdcRef vdc) :
    IsClosedLoopStatcomPICurrent Cdc 0 0 Kp Ki 0 ![vdcRef, vdcRef]
      (fun t ↦ ![vdc t, vdcRef])
      (fun t ↦ ![∫ τ in (0 : ℝ)..t, (vdcRef - vdc τ), 0]) := by
  have hvdc_diff : Differentiable ℝ vdc := fun t ↦ (Classical.choose_spec (h t)).1.differentiableAt
  have herr_cont : Continuous (fun τ ↦ vdcRef - vdc τ) := continuous_const.sub hvdc_diff.continuous
  refine ⟨fun t ↦ ?_, fun t k ↦ ?_⟩
  · obtain ⟨dvdc, hderiv, heq⟩ := h t
    refine ⟨![dvdc, 0], ?_, ?_⟩
    · intro k
      rcases k with ⟨_ | _ | k, hk⟩
      · exact hderiv
      · exact hasDerivAt_const t vdcRef
      · omega
    · ext k
      rcases k with ⟨_ | _ | k, hk⟩
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, heq, idRefPI_def,
          statcomImpedanceMatrix_def, zero_mul, zero_smul, sub_self, Matrix.zero_mulVec,
          Pi.sub_apply, Pi.add_apply, Pi.zero_apply, neg_zero, zero_add, sub_zero]
      · simp [statcomImpedanceMatrix_def]
      · omega
  · rcases k with ⟨_ | _ | k, hk⟩
    · exact (herr_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    · simpa using hasDerivAt_const t (0 : ℝ)
    · omega

/-- Unconditional global exponential convergence of the outer DC-link capacitor voltage loop under
`idRefPI` whenever $C_{dc} > 0$, $K_p > 0$, and $K_i > 0$. -/
theorem outerDCLinkPILoop_exp_decay {Cdc Kp Ki vdcRef : ℝ} {vdc : ℝ → ℝ}
    (hCdc : 0 < Cdc) (hKp : 0 < Kp) (hKi : 0 < Ki)
    (h : IsOuterDCLinkPILoop Cdc Kp Ki vdcRef vdc) :
    ∃ C ≥ 0, ∃ γ > 0, ∀ t ≥ 0, (vdc t - vdcRef) ^ 2 ≤ C * Real.exp (-γ * t) := by
  obtain ⟨C, hC, γ, hγ, hdec⟩ := closedLoopStatcomPICurrent_exp_decay hCdc
    (by linarith : 0 < 0 + Kp) hKi (isClosedLoopStatcom_of_outerDCLinkPILoop h)
  refine ⟨C, hC, γ, hγ, fun t ht ↦ ?_⟩
  have hsq : (vdc t - vdcRef) ^ 2 =
      dotProduct ((fun s ↦ ![vdc s, vdcRef]) t - ![vdcRef, vdcRef])
        ((fun s ↦ ![vdc s, vdcRef]) t - ![vdcRef, vdcRef]) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self]
    ring
  rw [hsq]
  exact hdec t ht

/-- Global asymptotic regulation $v_{dc}(t) \to v_{dc\mathrm{ref}}$ as $t \to +\infty$ for the
outer DC-link capacitor PI loop. -/
theorem tendsto_outerDCLinkPILoop {Cdc Kp Ki vdcRef : ℝ} {vdc : ℝ → ℝ}
    (hCdc : 0 < Cdc) (hKp : 0 < Kp) (hKi : 0 < Ki)
    (h : IsOuterDCLinkPILoop Cdc Kp Ki vdcRef vdc) :
    Filter.Tendsto vdc Filter.atTop (nhds vdcRef) := by
  obtain ⟨C, _, γ, hγ, hdec⟩ := outerDCLinkPILoop_exp_decay hCdc hKp hKi h
  exact tendsto_of_sq_le_exp_decay hγ hdec

/-- Instantaneous PCC fault-sag attenuation factor $\frac{1}{1 + X_g K_p}$ achieved by proportional
reactive-current injection across Thevenin grid reactance $X_g$. -/
noncomputable def pccSagAttenuationFactor (Xg Kp : ℝ) : ℝ :=
  1 / (1 + Xg * Kp)

/-- Definitional equation for `pccSagAttenuationFactor`. -/
theorem pccSagAttenuationFactor_def (Xg Kp : ℝ) :
    pccSagAttenuationFactor Xg Kp = 1 / (1 + Xg * Kp) := by
  rfl

/-- For strictly positive grid reactance $X_g > 0$ and proportional gain $K_p > 0$, the PCC fault
sag attenuation factor lies strictly in $(0, 1)$. -/
theorem pccSagAttenuationFactor_bounds {Xg Kp : ℝ} (hXg : 0 < Xg) (hKp : 0 < Kp) :
    0 < pccSagAttenuationFactor Xg Kp ∧ pccSagAttenuationFactor Xg Kp < 1 := by
  rw [pccSagAttenuationFactor_def]
  have hprod : 0 < Xg * Kp := mul_pos hXg hKp
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Closed-loop PCC voltage error rearrangement under reactive current controller `iqRefPI`:
$v_{\mathrm{ref}} - v_g(t) = \frac{1}{1 + X_g K_p}\left(v_{\mathrm{ref}} - v_{\mathrm{nom}}
+ d_{\mathrm{fault}}(t) - X_g K_i \int_0^t (v_{\mathrm{ref}} - v_g(\tau))\,d\tau\right)$. -/
theorem pcc_pi_error_eq_attenuated {Xg Kp Ki vnom vRef t : ℝ} {vg dFault : ℝ → ℝ}
    (hden : 1 + Xg * Kp ≠ 0)
    (hbus : vg t = vnom + Xg * iqRefPI Kp Ki (fun _ ↦ vRef) vg t - dFault t) :
    vRef - vg t =
      pccSagAttenuationFactor Xg Kp *
        (vRef - vnom + dFault t - Xg * Ki * ∫ τ in (0 : ℝ)..t, (vRef - vg τ)) := by
  rw [pccSagAttenuationFactor_def]
  rw [iqRefPI_def] at hbus
  have hlin : (1 + Xg * Kp) * (vRef - vg t) =
      vRef - vnom + dFault t - Xg * Ki * ∫ τ in (0 : ℝ)..t, (vRef - vg τ) := by
    linarith
  field_simp
  linarith

/-- Exact closed-form exponential post-fault PCC voltage recovery under `iqRefPI`: once the fault
disturbance $d_{\mathrm{fault}}(t)$ settles to a constant value on $[t_1, \infty)$, every
post-fault-continuous solution of the PCC bus equation satisfies
$v_g(t) = v_{\mathrm{ref}} - (v_{\mathrm{ref}} - v_g(t_1))
\exp\!\left(-\frac{X_g K_i}{1 + X_g K_p}(t - t_1)\right)$ for all $t \ge t_1$. -/
theorem pcc_pi_postfault_voltage_eq {Xg Kp Ki vnom vRef t1 : ℝ} {vg dFault : ℝ → ℝ}
    (hXg : 0 < Xg) (hKp : 0 < Kp)
    (hint : IntervalIntegrable (fun τ ↦ vRef - vg τ) MeasureTheory.volume 0 t1)
    (hcont : ContinuousOn vg (Set.Ici t1))
    (hdf : ∀ t ≥ t1, dFault t = dFault t1)
    (hbus : ∀ t ≥ t1, vg t = vnom + Xg * iqRefPI Kp Ki (fun _ ↦ vRef) vg t - dFault t) :
    ∀ t ≥ t1,
      vg t = vRef - (vRef - vg t1) *
        Real.exp (-(Xg * Ki / (1 + Xg * Kp)) * (t - t1)) := by
  have hden_pos : 0 < 1 + Xg * Kp := by positivity
  have hden_ne : 1 + Xg * Kp ≠ 0 := hden_pos.ne'
  let α : ℝ := Xg * Ki / (1 + Xg * Kp)
  let ev : ℝ → ℝ := fun τ ↦ vRef - vg τ
  let evExt : ℝ → ℝ := fun τ ↦ ev (max τ t1)
  have hev_cont : ContinuousOn ev (Set.Ici t1) := continuousOn_const.sub hcont
  have hevExt_cont : Continuous evExt :=
    hev_cont.comp_continuous (continuous_id.max continuous_const) (fun τ ↦ le_max_right τ t1)
  have hev_eq : ∀ t ≥ t1, ev t = ev t1 - α * ∫ τ in t1..t, evExt τ := by
    intro t ht
    have hcongr_eq : Set.EqOn evExt ev (Set.uIoc t1 t) := by
      intro τ hτ
      rw [Set.uIoc_of_le ht] at hτ
      simp [evExt, max_eq_left hτ.1.le]
    have hint_t1_t : IntervalIntegrable ev MeasureTheory.volume t1 t :=
      (hevExt_cont.intervalIntegrable t1 t).congr hcongr_eq
    have hint_eq : ∫ τ in t1..t, ev τ = ∫ τ in t1..t, evExt τ :=
      intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun τ hτ ↦ (hcongr_eq hτ).symm)
    have hsplit : ∫ τ in (0 : ℝ)..t, ev τ =
        (∫ τ in (0 : ℝ)..t1, ev τ) + ∫ τ in t1..t, evExt τ := by
      rw [← hint_eq]
      exact (intervalIntegral.integral_add_adjacent_intervals hint hint_t1_t).symm
    have he_t := pcc_pi_error_eq_attenuated hden_ne (hbus t ht)
    have he_t1 := pcc_pi_error_eq_attenuated hden_ne (hbus t1 le_rfl)
    change ev t = _ at he_t
    change ev t1 = _ at he_t1
    rw [hsplit, hdf t ht, pccSagAttenuationFactor_def] at he_t
    rw [pccSagAttenuationFactor_def] at he_t1
    dsimp only [α]
    have hsub : ev t - ev t1 = -(Xg * Ki / (1 + Xg * Kp)) * ∫ τ in t1..t, evExt τ := by
      calc ev t - ev t1
          = 1 / (1 + Xg * Kp) *
              (vRef - vnom + dFault t1 -
                Xg * Ki * ((∫ τ in (0 : ℝ)..t1, ev τ) + ∫ τ in t1..t, evExt τ)) -
            1 / (1 + Xg * Kp) *
              (vRef - vnom + dFault t1 - Xg * Ki * ∫ τ in (0 : ℝ)..t1, ev τ) := by
              rw [he_t, he_t1]
        _ = -(Xg * Ki / (1 + Xg * Kp)) * ∫ τ in t1..t, evExt τ := by ring
    linarith
  let G : ℝ → ℝ := fun s ↦ Real.exp (α * (s - t1)) * (ev t1 - α * ∫ τ in t1..s, evExt τ)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G
      (Real.exp (α * (s - t1)) * α * ((ev t1 - α * ∫ τ in t1..s, evExt τ) - evExt s)) s := by
    intro s
    have hexp := hasDerivAt_exp_linear α t1 s
    have hftc := ((hevExt_cont.integral_hasStrictDerivAt t1 s).hasDerivAt).const_mul α
    have hint_d : HasDerivAt (fun u ↦ ev t1 - α * ∫ τ in t1..u, evExt τ) (-α * evExt s) s :=
      ((hasDerivAt_const s (ev t1)).fun_sub hftc).congr_deriv (by ring)
    exact (hexp.mul hint_d).congr_deriv (by ring)
  have hG_diff : Differentiable ℝ G := fun s ↦ (hG_deriv s).differentiableAt
  have hG_zero_on : ∀ s ∈ interior (Set.Ici t1), deriv G s = 0 := by
    intro s hs
    rw [interior_Ici] at hs
    rw [(hG_deriv s).deriv]
    have heq_s : ev t1 - α * ∫ τ in t1..s, evExt τ = evExt s := by
      rw [← hev_eq s hs.le]; simp [evExt, max_eq_left hs.le]
    rw [heq_s, sub_self, mul_zero]
  have hG_anti : AntitoneOn G (Set.Ici t1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t1) hG_diff.continuous.continuousOn
      hG_diff.differentiableOn (fun s hs ↦ (hG_zero_on s hs).le)
  have hG_neg_anti : AntitoneOn (fun s ↦ -G s) (Set.Ici t1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t1) hG_diff.fun_neg.continuous.continuousOn
      hG_diff.fun_neg.differentiableOn (fun s hs ↦ by
        rw [deriv.fun_neg, hG_zero_on s hs, neg_zero])
  intro t ht
  have hGt_eq : G t = ev t1 := by
    have heq := le_antisymm (hG_anti le_rfl ht ht) (neg_le_neg_iff.mp (hG_neg_anti le_rfl ht ht))
    simpa [G] using heq
  have hmul := congr_arg (fun z ↦ Real.exp (-α * (t - t1)) * z) hGt_eq
  dsimp only [G] at hmul
  rw [← mul_assoc, ← Real.exp_add, show -α * (t - t1) + α * (t - t1) = 0 by ring,
    Real.exp_zero, one_mul, ← hev_eq t ht] at hmul
  dsimp only [ev, α] at hmul
  linarith

/-- Post-fault asymptotic PCC voltage restoration $v_g(t) \to v_{\mathrm{ref}}$ as $t \to +\infty$
under `iqRefPI` once the fault disturbance settles to a constant value on $[t_1, \infty)$. -/
theorem tendsto_pcc_pi_postfault_voltage {Xg Kp Ki vnom vRef t1 : ℝ} {vg dFault : ℝ → ℝ}
    (hXg : 0 < Xg) (hKp : 0 < Kp) (hKi : 0 < Ki)
    (hint : IntervalIntegrable (fun τ ↦ vRef - vg τ) MeasureTheory.volume 0 t1)
    (hcont : ContinuousOn vg (Set.Ici t1))
    (hdf : ∀ t ≥ t1, dFault t = dFault t1)
    (hbus : ∀ t ≥ t1, vg t = vnom + Xg * iqRefPI Kp Ki (fun _ ↦ vRef) vg t - dFault t) :
    Filter.Tendsto vg Filter.atTop (nhds vRef) := by
  have hform := pcc_pi_postfault_voltage_eq hXg hKp hint hcont hdf hbus
  let α : ℝ := Xg * Ki / (1 + Xg * Kp)
  have hexp0 : Filter.Tendsto (fun t : ℝ ↦ (vRef - vg t1) * Real.exp (-α * (t - t1)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_atTop (by positivity : 0 < α) t1).const_mul (vRef - vg t1)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ vRef - (vRef - vg t1) * Real.exp (-α * (t - t1)))
      Filter.atTop (nhds vRef) := by simpa using tendsto_const_nhds.sub hexp0
  exact hlim.congr' (Filter.eventually_atTop.mpr ⟨t1, fun t ht ↦ (hform t ht).symm⟩)

/-! ### Section VI three-phase `[0.8, 0.82]` fault benchmark witness -/

/-- Three-phase $0.9\,\mathrm{pu}$ PCC voltage-sag disturbance active across the simulated fault
window `[simFaultStart, simFaultEnd]` (`[0.8, 0.82]`). -/
noncomputable def benchmarkFaultSag (t : ℝ) : ℝ :=
  if simFaultStart ≤ t ∧ t ≤ simFaultEnd then 9 / 10 else 0

/-- Definitional equation for `benchmarkFaultSag`. -/
theorem benchmarkFaultSag_def (t : ℝ) :
    benchmarkFaultSag t = if simFaultStart ≤ t ∧ t ≤ simFaultEnd then 9 / 10 else 0 := by
  rfl

/-- Uncompensated PCC per-unit voltage profile (`iq = 0`) under `benchmarkFaultSag`. -/
noncomputable def benchmarkVpccUncomp (t : ℝ) : ℝ :=
  nominalPuVoltage - benchmarkFaultSag t

/-- Definitional equation for `benchmarkVpccUncomp`. -/
theorem benchmarkVpccUncomp_def (t : ℝ) :
    benchmarkVpccUncomp t = nominalPuVoltage - benchmarkFaultSag t := by
  rfl

/-- Closed-loop per-unit PCC voltage tracking error $v_{\mathrm{nom}} - v_{\mathrm{pcc}}(t)$ under
`iqRefPI 9 10` (`Xg = 1`) across the three-phase fault window `[simFaultStart, simFaultEnd]`. -/
noncomputable def benchmarkCompError (t : ℝ) : ℝ :=
  if t < simFaultStart then 0
  else if t ≤ simFaultEnd then (9 / 100) * Real.exp (-(t - simFaultStart))
  else -(9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart))) *
    Real.exp (-(t - simFaultEnd))

/-- Definitional equation for `benchmarkCompError`. -/
theorem benchmarkCompError_def (t : ℝ) :
    benchmarkCompError t =
      if t < simFaultStart then 0
      else if t ≤ simFaultEnd then (9 / 100) * Real.exp (-(t - simFaultStart))
      else -(9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart))) *
        Real.exp (-(t - simFaultEnd)) := by
  rfl

/-- STATCOM-PI-compensated PCC per-unit voltage profile solving the closed-loop reactive bus
equation with `iqRefPI 9 10` and `Xg = 1` across `benchmarkFaultSag`. -/
noncomputable def benchmarkVpccComp (t : ℝ) : ℝ :=
  nominalPuVoltage - benchmarkCompError t

/-- Definitional equation for `benchmarkVpccComp`. -/
theorem benchmarkVpccComp_def (t : ℝ) :
    benchmarkVpccComp t = nominalPuVoltage - benchmarkCompError t := by
  rfl

private lemma integral_const_mul_exp_neg_sub (c a b : ℝ) :
    ∫ τ in a..b, c * Real.exp (-(τ - a)) = c * (1 - Real.exp (-(b - a))) := by
  have hcont : Continuous (fun τ : ℝ ↦ c * Real.exp (-(τ - a))) := by fun_prop
  have hderiv : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -c * Real.exp (-(u - a))) (c * Real.exp (-(τ - a))) τ := by
    intro τ _
    have hexp : HasDerivAt (fun u ↦ Real.exp (-(u - a))) (Real.exp (-(τ - a)) * (-1)) τ := by
      simpa [neg_one_mul] using hasDerivAt_exp_linear (-1) a τ
    exact (hexp.const_mul (-c)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  simp only [sub_self, neg_zero, Real.exp_zero]; ring

private lemma benchmarkCompError_int_pre {t : ℝ} (ht : t ≤ simFaultStart) :
    IntervalIntegrable benchmarkCompError MeasureTheory.volume 0 t ∧
      ∫ τ in (0 : ℝ)..t, benchmarkCompError τ = 0 := by
  have ht0_pos : 0 < simFaultStart := simFaultStart_lt_simFaultEnd.1
  have heq : Set.EqOn (fun _ : ℝ ↦ (0 : ℝ)) benchmarkCompError (Set.uIoo 0 t) := by
    intro τ hτ
    have hlt : τ < simFaultStart := by
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIoo_of_le h0t] at hτ; exact hτ.2.trans_le ht
      · rw [Set.uIoo_of_ge ht0] at hτ; exact hτ.2.trans ht0_pos
    simp [benchmarkCompError, hlt]
  exact ⟨intervalIntegrable_const.congr_uIoo heq,
    by rw [intervalIntegral.integral_congr_uIoo heq.symm, intervalIntegral.integral_zero]⟩

private lemma benchmarkCompError_int_fault {t : ℝ}
    (ht0 : simFaultStart ≤ t) (ht1 : t ≤ simFaultEnd) :
    IntervalIntegrable benchmarkCompError MeasureTheory.volume simFaultStart t ∧
      ∫ τ in simFaultStart..t, benchmarkCompError τ =
        (9 / 100) * (1 - Real.exp (-(t - simFaultStart))) := by
  let g : ℝ → ℝ := fun τ ↦ (9 / 100) * Real.exp (-(τ - simFaultStart))
  have hg_cont : Continuous g := by fun_prop
  have heq : Set.EqOn g benchmarkCompError (Set.Ioo simFaultStart t) := fun τ hτ ↦ by
    simp [benchmarkCompError, g, not_lt.mpr hτ.1.le, hτ.2.le.trans ht1]
  have heq_u : Set.EqOn g benchmarkCompError (Set.uIoo simFaultStart t) := by
    rwa [Set.uIoo_of_le ht0]
  refine ⟨(hg_cont.intervalIntegrable simFaultStart t).congr_uIoo heq_u, ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le ht0 heq.symm]
  exact integral_const_mul_exp_neg_sub (9 / 100) simFaultStart t

private lemma benchmarkCompError_int_post {t : ℝ} (ht1 : simFaultEnd < t) :
    IntervalIntegrable benchmarkCompError MeasureTheory.volume simFaultEnd t ∧
      ∫ τ in simFaultEnd..t, benchmarkCompError τ =
        -(9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart))) *
          (1 - Real.exp (-(t - simFaultEnd))) := by
  let c : ℝ := -(9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart)))
  let g : ℝ → ℝ := fun τ ↦ c * Real.exp (-(τ - simFaultEnd))
  have hg_cont : Continuous g := by fun_prop
  have ht01 : simFaultStart < simFaultEnd := simFaultStart_lt_simFaultEnd.2
  have heq : Set.EqOn g benchmarkCompError (Set.Ioo simFaultEnd t) := fun τ hτ ↦ by
    simp [benchmarkCompError, g, c, not_lt.mpr (ht01.trans hτ.1).le, not_le.mpr hτ.1]
  have heq_u : Set.EqOn g benchmarkCompError (Set.uIoo simFaultEnd t) := by
    rwa [Set.uIoo_of_le ht1.le]
  refine ⟨(hg_cont.intervalIntegrable simFaultEnd t).congr_uIoo heq_u, ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le ht1.le heq.symm]
  exact integral_const_mul_exp_neg_sub c simFaultEnd t

/-- **Joint FRT STATCOM Benchmark Theorem**: across the `[simFaultStart, simFaultEnd]`
(`[0.8, 0.82]`) three-phase fault window and rated $50\,\mathrm{Hz}$ grid angular frequency
`ratedGridAngularFreq`:
1. Without STATCOM reactive support (`iq = 0`), `benchmarkVpccUncomp` sags to $0.10\,\mathrm{pu}
   < 0.15\,\mathrm{pu}$ throughout `[simFaultStart, simFaultEnd]`, violating `MeetsFRTGridCodeOn`.
2. Under the STATCOM PI reactive controller `iqRefPI 9 10` (`Xg = 1`), `benchmarkVpccComp`
   satisfies the exact closed-loop PCC bus integral equation for all $t \in \mathbb{R}$, satisfies
   `MeetsFRTGridCodeOn simFaultStart simFaultEnd 1 benchmarkVpccComp` across all three grid-code
   regions, and converges asymptotically back to `nominalPuVoltage`.
3. At `ω = ratedGridAngularFreq`, every closed-loop inner-loop STATCOM PI current trajectory with
   $l_f > 0$, $r_f + K_{pi} > 0$, and $K_{ii} > 0$ converges exponentially to its reference
   $\mathbf{i}_{\mathrm{ref}}$. -/
theorem frt_statcom_joint_benchmark_witness :
    (∀ t, simFaultStart ≤ t → t ≤ simFaultEnd →
      benchmarkVpccUncomp t = 1 / 10 ∧ benchmarkVpccUncomp t < frtFaultFloorPu) ∧
    ¬ MeetsFRTGridCodeOn simFaultStart simFaultEnd 1 benchmarkVpccUncomp ∧
    (∀ t : ℝ, benchmarkVpccComp t =
      nominalPuVoltage +
        1 * iqRefPI 9 10 (fun _ ↦ nominalPuVoltage) benchmarkVpccComp t -
        benchmarkFaultSag t) ∧
    MeetsFRTGridCodeOn simFaultStart simFaultEnd 1 benchmarkVpccComp ∧
    Filter.Tendsto benchmarkVpccComp Filter.atTop (nhds nominalPuVoltage) ∧
    (∀ {lf rf Kpi Kii : ℝ} {v iref : Fin 2 → ℝ} {it zi : ℝ → Fin 2 → ℝ},
      0 < lf → 0 < rf + Kpi → 0 < Kii →
      IsClosedLoopStatcomPICurrent lf rf ratedGridAngularFreq Kpi Kii v iref it zi →
      Filter.Tendsto it Filter.atTop (nhds iref)) := by
  have ht_bounds := simFaultStart_lt_simFaultEnd
  have huncomp_sag : ∀ t, simFaultStart ≤ t → t ≤ simFaultEnd →
      benchmarkVpccUncomp t = 1 / 10 ∧ benchmarkVpccUncomp t < frtFaultFloorPu := by
    intro t ht0 ht1
    have hval : benchmarkVpccUncomp t = 1 / 10 := by
      rw [benchmarkVpccUncomp_def, nominalPuVoltage_eq, benchmarkFaultSag_def,
        ite_eq_left ⟨ht0, ht1⟩]
      norm_num
    refine ⟨hval, ?_⟩
    rw [hval, frtFaultFloorPu_eq]; norm_num
  have huncomp_fail : ¬ MeetsFRTGridCodeOn simFaultStart simFaultEnd 1 benchmarkVpccUncomp :=
    not_meetsFRTGridCodeOn_of_below_floor le_rfl ht_bounds.2.le
      (huncomp_sag simFaultStart le_rfl ht_bounds.2.le).2
  have herr_sub : (fun τ ↦ nominalPuVoltage - benchmarkVpccComp τ) = benchmarkCompError := by
    ext τ; rw [benchmarkVpccComp_def]; ring
  have hcomp_bus : ∀ t : ℝ, benchmarkVpccComp t =
      nominalPuVoltage +
        1 * iqRefPI 9 10 (fun _ ↦ nominalPuVoltage) benchmarkVpccComp t -
        benchmarkFaultSag t := by
    intro t
    rw [iqRefPI_def, herr_sub, benchmarkVpccComp_def, nominalPuVoltage_eq]
    rcases lt_or_ge t simFaultStart with hlt0 | hge0
    · have hint := (benchmarkCompError_int_pre hlt0.le).2
      have hnot : ¬ (simFaultStart ≤ t ∧ t ≤ simFaultEnd) := fun h ↦ not_lt_of_ge h.1 hlt0
      rw [hint, benchmarkFaultSag_def, ite_eq_right hnot, benchmarkCompError_def, ite_eq_left hlt0]
      ring
    · rcases le_or_gt t simFaultEnd with hle1 | hgt1
      · obtain ⟨hi_pre, hv_pre⟩ := benchmarkCompError_int_pre le_rfl
        obtain ⟨hi_flt, hv_flt⟩ := benchmarkCompError_int_fault hge0 hle1
        have htot : ∫ τ in (0 : ℝ)..t, benchmarkCompError τ =
            (9 / 100) * (1 - Real.exp (-(t - simFaultStart))) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hi_pre hi_flt, hv_pre, zero_add,
            hv_flt]
        have hnot_lt : ¬ t < simFaultStart := not_lt.mpr hge0
        rw [htot, benchmarkFaultSag_def, ite_eq_left ⟨hge0, hle1⟩, benchmarkCompError_def,
          ite_eq_right hnot_lt, ite_eq_left hle1]
        ring
      · obtain ⟨hi_pre, hv_pre⟩ := benchmarkCompError_int_pre le_rfl
        obtain ⟨hi_flt, hv_flt⟩ := benchmarkCompError_int_fault ht_bounds.2.le le_rfl
        obtain ⟨hi_pst, hv_pst⟩ := benchmarkCompError_int_post hgt1
        have hi_01 : IntervalIntegrable benchmarkCompError MeasureTheory.volume
            0 simFaultEnd := hi_pre.trans hi_flt
        have htot : ∫ τ in (0 : ℝ)..t, benchmarkCompError τ =
            (9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart))) +
              -(9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart))) *
                (1 - Real.exp (-(t - simFaultEnd))) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hi_01 hi_pst,
            ← intervalIntegral.integral_add_adjacent_intervals hi_pre hi_flt,
            hv_pre, zero_add, hv_flt, hv_pst]
        have hnot_lt : ¬ t < simFaultStart := not_lt.mpr hge0
        have hnot_le : ¬ t ≤ simFaultEnd := not_le.mpr hgt1
        have hnot_sag : ¬ (simFaultStart ≤ t ∧ t ≤ simFaultEnd) := fun h ↦ hnot_le h.2
        rw [htot, benchmarkFaultSag_def, ite_eq_right hnot_sag, benchmarkCompError_def,
          ite_eq_right hnot_lt, ite_eq_right hnot_le]
        ring
  have hcomp_frt : MeetsFRTGridCodeOn simFaultStart simFaultEnd 1 benchmarkVpccComp := by
    rw [meetsFRTGridCodeOn_iff]
    refine ⟨fun t ht ↦ ?_, fun t ht0 ht1 ↦ ?_, fun t htRec ↦ ?_⟩
    · rw [benchmarkVpccComp_def, benchmarkCompError_def, ite_eq_left ht, sub_zero]
    · have hnot_lt : ¬ t < simFaultStart := not_lt.mpr ht0
      rw [benchmarkVpccComp_def, nominalPuVoltage_eq, frtFaultFloorPu_eq, benchmarkCompError_def,
        ite_eq_right hnot_lt, ite_eq_left ht1]
      have hexp_le : Real.exp (-(t - simFaultStart)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · have ht1_lt_one : simFaultEnd < 1 := by rw [simFaultEnd_def]; norm_num
      have hgt1 : simFaultEnd < t := ht1_lt_one.trans_le htRec
      have hnot_lt : ¬ t < simFaultStart := not_lt.mpr (ht_bounds.2.trans hgt1).le
      have hnot_le : ¬ t ≤ simFaultEnd := not_le.mpr hgt1
      rw [benchmarkVpccComp_def, nominalPuVoltage_eq, frtRecoveryPu_eq, benchmarkCompError_def,
        ite_eq_right hnot_lt, ite_eq_right hnot_le]
      have hexp_flt_le : Real.exp (-(simFaultEnd - simFaultStart)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [ht_bounds.2])
      have hprod_nonneg : 0 ≤ (9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart))) *
          Real.exp (-(t - simFaultEnd)) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le
      linarith
  have hcomp_tendsto : Filter.Tendsto benchmarkVpccComp Filter.atTop (nhds nominalPuVoltage) := by
    let c : ℝ := -(9 / 100) * (1 - Real.exp (-(simFaultEnd - simFaultStart)))
    have hexp0 : Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (-1 * (t - simFaultEnd)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_exp_neg_mul_atTop zero_lt_one simFaultEnd).const_mul c
    have hlim : Filter.Tendsto
        (fun t : ℝ ↦ nominalPuVoltage - c * Real.exp (-1 * (t - simFaultEnd)))
        Filter.atTop (nhds nominalPuVoltage) := by simpa using tendsto_const_nhds.sub hexp0
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨simFaultEnd + 1, fun t ht ↦ ?_⟩)
    have hgt1 : simFaultEnd < t := by linarith
    have hnot_lt : ¬ t < simFaultStart := not_lt.mpr (ht_bounds.2.trans hgt1).le
    have hnot_le : ¬ t ≤ simFaultEnd := not_le.mpr hgt1
    rw [benchmarkVpccComp_def, benchmarkCompError_def, ite_eq_right hnot_lt, ite_eq_right hnot_le,
      neg_one_mul]
  exact ⟨huncomp_sag, huncomp_fail, hcomp_bus, hcomp_frt, hcomp_tendsto,
    fun hlf hR hKii hsys ↦ tendsto_closedLoopStatcomPICurrent hlf hR hKii hsys⟩

end Papers.arxiv_2407_03429
