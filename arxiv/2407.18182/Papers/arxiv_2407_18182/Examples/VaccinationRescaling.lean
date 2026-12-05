module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.CompositeProximal
public import Papers.arxiv_2407_18182.Assumptions

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# SEIR Parameter Space, Control Regularizers, and Time-Rescaling Isometry (Section 8.2, Part I)

Formalizes the parameter hyperrectangle $\Xi$, initial conditions, horizon and time-rescaled
$L^2$ control spaces, regularizers ($\alpha = 2$ on $[0, 20]$ and $\tilde\alpha = 40$ on $[0, 1]$),
exact measure-preserving time-rescaling isometries `rescaleVaccinationControl` and
`unscaleVaccinationControl`, and boundedness/properness/LSC/strong-convexity verification for
Section 8.2 of Melnikov and Milz
(`arXiv:2407.18182v2`), under standard Lean axioms.

## Main declarations

- Parameter space & constants: `vaccinationTf`, `vaccinationNominalVec`, `vaccinationSigma`,
  `vaccinationLo`, `vaccinationHi`, `vaccinationSupport`, `VaccinationXi`, `seirA`..`seirG`,
  `vaccinationNominalXi`, `seirInitialState`, `seir4InitialState`, `seirM0`.
- Horizon & rescaled regularizers: `VaccinationHorizonControl`, `vaccinationHorizonAdmissible`,
  `vaccinationHorizonPsi`, `vaccinationRescaledAdmissible`, `vaccinationPsi`,
  `rescaleVaccinationControl`, `unscaleVaccinationControl`,
  `norm_sq_eq_twenty_mul_norm_sq_rescale`, `vaccinationHorizonPsi_eq_vaccinationPsi_rescale`,
  `isBoundedControlRegularizer_vaccinationPsi`, `isProperPotential_vaccinationPsi`,
  `lowerSemicontinuous_vaccinationPsi`, `isStronglyConvexPotential_vaccinationPsi`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 8.2 (`\label{subsec:vaccination}`, lines 1387–1480).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. SEIR Parameter Hyperrectangle and Initial Data -/

section ParametersAndConstants

/-- Final time horizon $t_f := 20$ for the SEIR vaccination problem. -/
def vaccinationTf : ℝ := 20

theorem vaccinationTf_def : vaccinationTf = 20 := by rfl

/-- Nominal parameter vector $\bar\xi = (a, b, c, d, e, g) = (0.2, 0.525, 0.001, 0.5, 0.5, 0.1)$.
-/
def vaccinationNominalVec : Fin 6 → ℝ := ![0.2, 0.525, 0.001, 0.5, 0.5, 0.1]

/-- Relative perturbation level $\sigma := 0.15$. -/
def vaccinationSigma : ℝ := 0.15

theorem vaccinationSigma_def : vaccinationSigma = 0.15 := by rfl

/-- Lower endpoints $(1 - \sigma) \bar\xi_j$ of the SEIR parameter hyperrectangle. -/
def vaccinationLo (j : Fin 6) : ℝ := (1 - vaccinationSigma) * vaccinationNominalVec j

theorem vaccinationLo_def (j : Fin 6) :
    vaccinationLo j = (1 - vaccinationSigma) * vaccinationNominalVec j := by rfl

/-- Upper endpoints $(1 + \sigma) \bar\xi_j$ of the SEIR parameter hyperrectangle. -/
def vaccinationHi (j : Fin 6) : ℝ := (1 + vaccinationSigma) * vaccinationNominalVec j

theorem vaccinationHi_def (j : Fin 6) :
    vaccinationHi j = (1 + vaccinationSigma) * vaccinationNominalVec j := by rfl

/-- Closed parameter hyperrectangle $\Xi = \prod_{j=0}^5 [(1 - \sigma)\bar\xi_j,
(1 + \sigma)\bar\xi_j]$. -/
def vaccinationSupport : Set (Fin 6 → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc (vaccinationLo j) (vaccinationHi j)

theorem vaccinationSupport_def :
    vaccinationSupport = Set.univ.pi fun j ↦ Set.Icc (vaccinationLo j) (vaccinationHi j) := by
  rfl

@[simp, grind =]
theorem mem_vaccinationSupport_iff {x : Fin 6 → ℝ} :
    x ∈ vaccinationSupport ↔ ∀ j, vaccinationLo j ≤ x j ∧ x j ≤ vaccinationHi j := by
  simp only [vaccinationSupport_def, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

/-- Uncertainty parameter space $\Xi$ for the SEIR vaccination scheduling problem. -/
abbrev VaccinationXi : Type := ↥vaccinationSupport

/-- Disease-induced death rate $a = \xi_0$. -/
def seirA (ξ : VaccinationXi) : ℝ := ξ.1 0
/-- Birth rate $b = \xi_1$. -/
def seirB (ξ : VaccinationXi) : ℝ := ξ.1 1
/-- Infection incidence rate $c = \xi_2$. -/
def seirC (ξ : VaccinationXi) : ℝ := ξ.1 2
/-- Natural death rate $d = \xi_3$. -/
def seirD (ξ : VaccinationXi) : ℝ := ξ.1 3
/-- Latency-to-infection rate $e = \xi_4$. -/
def seirE (ξ : VaccinationXi) : ℝ := ξ.1 4
/-- Recovery rate $g = \xi_5$. -/
def seirG (ξ : VaccinationXi) : ℝ := ξ.1 5

@[simp, grind =] theorem seirA_apply (ξ : VaccinationXi) : seirA ξ = ξ.1 0 := by rfl
@[simp, grind =] theorem seirB_apply (ξ : VaccinationXi) : seirB ξ = ξ.1 1 := by rfl
@[simp, grind =] theorem seirC_apply (ξ : VaccinationXi) : seirC ξ = ξ.1 2 := by rfl
@[simp, grind =] theorem seirD_apply (ξ : VaccinationXi) : seirD ξ = ξ.1 3 := by rfl
@[simp, grind =] theorem seirE_apply (ξ : VaccinationXi) : seirE ξ = ξ.1 4 := by rfl
@[simp, grind =] theorem seirG_apply (ξ : VaccinationXi) : seirG ξ = ξ.1 5 := by rfl

theorem vaccinationLo_lt_vaccinationHi (j : Fin 6) : vaccinationLo j < vaccinationHi j := by
  fin_cases j <;>
    simp [vaccinationLo, vaccinationHi, vaccinationSigma, vaccinationNominalVec] <;> norm_num

theorem vaccinationLo_pos (j : Fin 6) : 0 < vaccinationLo j := by
  fin_cases j <;>
    simp [vaccinationLo, vaccinationSigma, vaccinationNominalVec] <;> norm_num

theorem seir_param_bounds (ξ : VaccinationXi) (j : Fin 6) :
    vaccinationLo j ≤ ξ.1 j ∧ ξ.1 j ≤ vaccinationHi j :=
  mem_vaccinationSupport_iff.mp ξ.2 j

theorem seirA_pos (ξ : VaccinationXi) : 0 < seirA ξ :=
  (vaccinationLo_pos 0).trans_le (seir_param_bounds ξ 0).1
theorem seirB_pos (ξ : VaccinationXi) : 0 < seirB ξ :=
  (vaccinationLo_pos 1).trans_le (seir_param_bounds ξ 1).1
theorem seirC_pos (ξ : VaccinationXi) : 0 < seirC ξ :=
  (vaccinationLo_pos 2).trans_le (seir_param_bounds ξ 2).1
theorem seirD_pos (ξ : VaccinationXi) : 0 < seirD ξ :=
  (vaccinationLo_pos 3).trans_le (seir_param_bounds ξ 3).1
theorem seirE_pos (ξ : VaccinationXi) : 0 < seirE ξ :=
  (vaccinationLo_pos 4).trans_le (seir_param_bounds ξ 4).1
theorem seirG_pos (ξ : VaccinationXi) : 0 < seirG ξ :=
  (vaccinationLo_pos 5).trans_le (seir_param_bounds ξ 5).1

theorem seirB_sub_seirD_le (ξ : VaccinationXi) :
    seirB ξ - seirD ξ ≤ 1.15 * 0.525 - 0.85 * 0.5 := by
  have hb := (seir_param_bounds ξ 1).2
  have hd := (seir_param_bounds ξ 3).1
  have h1 : vaccinationHi 1 = 1.15 * 0.525 := by
    simp [vaccinationHi, vaccinationSigma, vaccinationNominalVec]; norm_num
  have h3 : vaccinationLo 3 = 0.85 * 0.5 := by
    simp [vaccinationLo, vaccinationSigma, vaccinationNominalVec]; norm_num
  rw [h1] at hb; rw [h3] at hd; rw [seirB_apply, seirD_apply]; linarith

/-- Nominal parameter point inside `VaccinationXi`. -/
def vaccinationNominalXi : VaccinationXi :=
  ⟨vaccinationNominalVec, mem_vaccinationSupport_iff.mpr fun j ↦ by
    fin_cases j <;> simp [vaccinationLo, vaccinationHi, vaccinationSigma, vaccinationNominalVec] <;>
      norm_num⟩

instance : Nonempty VaccinationXi := ⟨vaccinationNominalXi⟩

/-- Initial population sizes `(S₀, E₀, I₀, R₀, M₀) = (1000, 100, 50, 15, 1165)`. -/
noncomputable def seirInitialState : StateSpace 5 :=
  WithLp.toLp 2 ![1000, 100, 50, 15, 1165]

theorem seirInitialState_def :
    seirInitialState = WithLp.toLp 2 ![1000, 100, 50, 15, 1165] := by rfl

/-- 4-state initial vector `(S₀, E₀, I₀, M₀) = (1000, 100, 50, 1165)`. -/
noncomputable def seir4InitialState : StateSpace 4 :=
  WithLp.toLp 2 ![1000, 100, 50, 1165]

theorem seir4InitialState_def :
    seir4InitialState = WithLp.toLp 2 ![1000, 100, 50, 1165] := by rfl

/-- Total initial population $M_0 = S_0 + E_0 + I_0 + R_0 = 1165$. -/
def seirM0 : ℝ := 1165

theorem seirM0_def : seirM0 = 1165 := by rfl

end ParametersAndConstants

/-! ### 2. Horizon & Rescaled Control Spaces, Regularizers, and Time Rescaling -/

section ControlSpacesAndTimeRescaling

/-- Original horizon control space $L^2(0, t_f; \mathbb{R})$ on `(0, 20)`. -/
noncomputable abbrev VaccinationHorizonControl : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) vaccinationTf))

/-- Admissible box control set $\{u \in L^2(0, 20; \mathbb{R}) \mid 0 \le u(t) \le 0.9 \text{ a.e.}
\}$. -/
def vaccinationHorizonAdmissible : Set VaccinationHorizonControl :=
  {u | ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) vaccinationTf),
    0 ≤ u t ∧ u t ≤ (0.9 : ℝ)}

theorem vaccinationHorizonAdmissible_def :
    vaccinationHorizonAdmissible =
      {u : VaccinationHorizonControl |
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) vaccinationTf),
          0 ≤ u t ∧ u t ≤ (0.9 : ℝ)} := by rfl

@[simp, grind =]
theorem mem_vaccinationHorizonAdmissible_iff {u : VaccinationHorizonControl} :
    u ∈ vaccinationHorizonAdmissible ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) vaccinationTf),
        0 ≤ u t ∧ u t ≤ (0.9 : ℝ) := Iff.rfl

/-- Original quadratic penalty parameter $\alpha = 2$. -/
def vaccinationAlpha : ℝ := 2

theorem vaccinationAlpha_def : vaccinationAlpha = 2 := by rfl

/-- Rescaled quadratic penalty parameter $\tilde\alpha = \alpha t_f = 40$. -/
def vaccinationRescaledAlpha : ℝ := 40

theorem vaccinationRescaledAlpha_def : vaccinationRescaledAlpha = 40 := by rfl

/-- $L^\infty$ control radius $r_\psi = 0.9$ on the rescaled unit interval `(0, 1)`. -/
def vaccinationBoxRadius : ℝ := 0.9

theorem vaccinationBoxRadius_def : vaccinationBoxRadius = 0.9 := by rfl

/-- Original horizon regularizer $\psi(u) = \frac{2}{2} \|u\|_{L^2(0, 20)}^2 +
\iota_{\{0 \le u \le 0.9\}}(u)$. -/
noncomputable def vaccinationHorizonPsi (u : VaccinationHorizonControl) : EReal :=
  ((vaccinationAlpha / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator vaccinationHorizonAdmissible u

theorem vaccinationHorizonPsi_def (u : VaccinationHorizonControl) :
    vaccinationHorizonPsi u =
      ((vaccinationAlpha / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator vaccinationHorizonAdmissible u := by rfl

/-- Rescaled admissible box control set $\{w \in L^2(0, 1; \mathbb{R}^1) \mid 0 \le w_0(\tau) \le
0.9 \text{ a.e.}\}$. -/
def vaccinationRescaledAdmissible : Set (ControlSpace 1) :=
  {w | ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
    0 ≤ w τ 0 ∧ w τ 0 ≤ (0.9 : ℝ)}

theorem vaccinationRescaledAdmissible_def :
    vaccinationRescaledAdmissible =
      {w : ControlSpace 1 | ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        0 ≤ w τ 0 ∧ w τ 0 ≤ (0.9 : ℝ)} := by rfl

@[simp, grind =]
theorem mem_vaccinationRescaledAdmissible_iff {w : ControlSpace 1} :
    w ∈ vaccinationRescaledAdmissible ↔
      ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        0 ≤ w τ 0 ∧ w τ 0 ≤ (0.9 : ℝ) := Iff.rfl

/-- Rescaled control regularizer $\tilde\psi(w) = \frac{40}{2} \|w\|_{L^2(0, 1)}^2 +
\iota_{\{0 \le w \le 0.9\}}(w)$. -/
noncomputable def vaccinationPsi (w : ControlSpace 1) : EReal :=
  ((vaccinationRescaledAlpha / 2 * ‖w‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator vaccinationRescaledAdmissible w

theorem vaccinationPsi_def (w : ControlSpace 1) :
    vaccinationPsi w =
      ((vaccinationRescaledAlpha / 2 * ‖w‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator vaccinationRescaledAdmissible w := by rfl

private lemma volume_restrict_Ioo_tf :
    MeasurePreserving (fun τ : ℝ ↦ vaccinationTf * τ)
      (volume.restrict (Ioo (0 : ℝ) 1))
      ((ENNReal.ofReal vaccinationTf⁻¹) • volume.restrict (Ioo (0 : ℝ) vaccinationTf)) := by
  refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
  have hpre : (fun τ : ℝ ↦ vaccinationTf * τ) ⁻¹' Ioo 0 vaccinationTf = Ioo 0 1 := by
    ext τ; simp only [mem_preimage, mem_Ioo, vaccinationTf_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre, ← Measure.restrict_map (f := fun τ : ℝ ↦ vaccinationTf * τ)
    (continuous_const.mul continuous_id).measurable measurableSet_Ioo]
  have hmap : Measure.map (fun τ : ℝ ↦ vaccinationTf * τ) (volume : Measure ℝ) =
      ENNReal.ofReal vaccinationTf⁻¹ • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, Module.finrank_self, pow_one, vaccinationTf_def,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      using Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) (r := vaccinationTf)
        (by rw [vaccinationTf_def]; norm_num)
  rw [hmap, Measure.restrict_smul]

private lemma volume_restrict_Ioo_inv_tf :
    MeasurePreserving (fun t : ℝ ↦ vaccinationTf⁻¹ * t)
      (volume.restrict (Ioo (0 : ℝ) vaccinationTf))
      ((ENNReal.ofReal vaccinationTf) • volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
  have hpre : (fun t : ℝ ↦ vaccinationTf⁻¹ * t) ⁻¹' Ioo 0 1 = Ioo 0 vaccinationTf := by
    ext t; simp only [mem_preimage, mem_Ioo, vaccinationTf_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre, ← Measure.restrict_map (f := fun t : ℝ ↦ vaccinationTf⁻¹ * t)
    (continuous_const.mul continuous_id).measurable measurableSet_Ioo]
  have hmap : Measure.map (fun t : ℝ ↦ vaccinationTf⁻¹ * t) (volume : Measure ℝ) =
      ENNReal.ofReal vaccinationTf • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, vaccinationTf_def,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      using Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) (r := vaccinationTf⁻¹)
        (by rw [vaccinationTf_def]; norm_num)
  rw [hmap, Measure.restrict_smul]

private lemma ae_ofReal_smul_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} (r : ℝ)
    (hr : 0 < r) {p : α → Prop} : (∀ᵐ x ∂(ENNReal.ofReal r • μ), p x) ↔ ∀ᵐ x ∂μ, p x := by
  have h : ENNReal.ofReal r • μ = (NNReal.mk r hr.le) • μ := by
    ext s _; simp [ENNReal.ofReal_eq_coe_nnreal hr.le]
  rw [h]
  exact Measure.ae_smul_measure_iff (NNReal.coe_ne_zero.mp hr.ne')

private noncomputable def euc1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  { toFun := fun r ↦ WithLp.toLp 2 fun _ ↦ r
    invFun := fun v ↦ v 0
    left_inv := fun _ ↦ rfl
    right_inv := fun v ↦ by ext i; rw [Fin.eq_zero i]
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun r ↦ by
      dsimp only
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]; rfl }

private lemma euc1Equiv_apply (r : ℝ) (i : Fin 1) : euc1Equiv r i = r := by
  rw [Fin.eq_zero i]; rfl

private lemma norm_state1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hv : v = euc1Equiv (v 0) := by ext i; rw [Fin.eq_zero i]; rfl
  conv_lhs => rw [hv]
  rw [euc1Equiv.norm_map, Real.norm_eq_abs]

private lemma memLp_rescale_aux (u : VaccinationHorizonControl) :
    MemLp (fun τ : ℝ ↦ euc1Equiv (u (vaccinationTf * τ))) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hu_mem : MemLp u 2 (volume.restrict (Ioo 0 vaccinationTf)) := Lp.memLp u
  have hsmul : MemLp u 2
      ((ENNReal.ofReal vaccinationTf⁻¹) • volume.restrict (Ioo 0 vaccinationTf)) :=
    hu_mem.smul_measure ENNReal.ofReal_ne_top
  have hcomp : MemLp (fun τ ↦ u (vaccinationTf * τ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hsmul.comp_measurePreserving volume_restrict_Ioo_tf
  exact euc1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hcomp

private lemma memLp_unscale_aux (w : ControlSpace 1) :
    MemLp (fun t : ℝ ↦ (w (vaccinationTf⁻¹ * t)) 0) 2
      (volume.restrict (Ioo (0 : ℝ) vaccinationTf)) := by
  have hw_mem : MemLp w 2 (volume.restrict (Ioo 0 1)) := Lp.memLp w
  have hsmul : MemLp w 2 ((ENNReal.ofReal vaccinationTf) • volume.restrict (Ioo 0 1)) :=
    hw_mem.smul_measure ENNReal.ofReal_ne_top
  have hcomp : MemLp (fun t ↦ w (vaccinationTf⁻¹ * t)) 2
      (volume.restrict (Ioo (0 : ℝ) vaccinationTf)) :=
    hsmul.comp_measurePreserving volume_restrict_Ioo_inv_tf
  have heq : (fun t : ℝ ↦ (w (vaccinationTf⁻¹ * t)) 0) =
      fun t ↦ euc1Equiv.symm (w (vaccinationTf⁻¹ * t)) := funext fun _ ↦ rfl
  rw [heq]
  exact euc1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hcomp

/-- Time-rescaling map sending `u : L²(0, 20; ℝ)` to `w : L²(0, 1; ℝ¹)` via
$w(\tau) = u(20 \tau)$. -/
noncomputable def rescaleVaccinationControl (u : VaccinationHorizonControl) : ControlSpace 1 :=
  (memLp_rescale_aux u).toLp _

private lemma rescaleVaccinationControl_def (u : VaccinationHorizonControl) :
    rescaleVaccinationControl u = (memLp_rescale_aux u).toLp _ := by rfl

/-- Inverse time-rescaling map sending `w : L²(0, 1; ℝ¹)` to `u : L²(0, 20; ℝ)` via
$u(t) = w_0(t / 20)$. -/
noncomputable def unscaleVaccinationControl (w : ControlSpace 1) : VaccinationHorizonControl :=
  (memLp_unscale_aux w).toLp _

private lemma unscaleVaccinationControl_def (w : ControlSpace 1) :
    unscaleVaccinationControl w = (memLp_unscale_aux w).toLp _ := by rfl

/-- Almost-everywhere evaluation on `(0, 1)` of `rescaleVaccinationControl u`. -/
theorem rescaleVaccinationControl_ae (u : VaccinationHorizonControl) :
    ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      (rescaleVaccinationControl u : ControlSpace 1) τ 0 = u (vaccinationTf * τ) := by
  have hcoe := (memLp_rescale_aux u).coeFn_toLp
  rw [← rescaleVaccinationControl_def u] at hcoe
  filter_upwards [hcoe] with τ hτ
  rw [hτ, euc1Equiv_apply]

/-- Almost-everywhere evaluation on `(0, 20)` of `unscaleVaccinationControl w`. -/
theorem unscaleVaccinationControl_ae (w : ControlSpace 1) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) vaccinationTf),
      (unscaleVaccinationControl w : VaccinationHorizonControl) t = w (vaccinationTf⁻¹ * t) 0 := by
  have hcoe := (memLp_unscale_aux w).coeFn_toLp
  rw [← unscaleVaccinationControl_def w] at hcoe
  exact hcoe

theorem rescale_unscaleVaccinationControl (w : ControlSpace 1) :
    rescaleVaccinationControl (unscaleVaccinationControl w) = w := by
  ext1
  have h1 := rescaleVaccinationControl_ae (unscaleVaccinationControl w)
  have h2 := volume_restrict_Ioo_tf.quasiMeasurePreserving.ae
    ((ae_ofReal_smul_iff vaccinationTf⁻¹ (by rw [vaccinationTf_def]; norm_num)).mpr
      (unscaleVaccinationControl_ae w))
  filter_upwards [h1, h2] with τ hτ1 hτ2
  ext i; rw [Fin.eq_zero i, hτ1, hτ2]
  simp [vaccinationTf_def]

theorem unscale_rescaleVaccinationControl (u : VaccinationHorizonControl) :
    unscaleVaccinationControl (rescaleVaccinationControl u) = u := by
  ext1
  have h1 := unscaleVaccinationControl_ae (rescaleVaccinationControl u)
  have h2 := volume_restrict_Ioo_inv_tf.quasiMeasurePreserving.ae
    ((ae_ofReal_smul_iff vaccinationTf (by rw [vaccinationTf_def]; norm_num)).mpr
      (rescaleVaccinationControl_ae u))
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, ht2]
  simp [vaccinationTf_def]

theorem rescaleVaccinationControl_mem_iff {u : VaccinationHorizonControl} :
    u ∈ vaccinationHorizonAdmissible ↔
      rescaleVaccinationControl u ∈ vaccinationRescaledAdmissible := by
  rw [mem_vaccinationHorizonAdmissible_iff, mem_vaccinationRescaledAdmissible_iff]
  constructor
  · intro hu
    have hu' := volume_restrict_Ioo_tf.quasiMeasurePreserving.ae
      ((ae_ofReal_smul_iff vaccinationTf⁻¹ (by rw [vaccinationTf_def]; norm_num)).mpr hu)
    filter_upwards [rescaleVaccinationControl_ae u, hu'] with τ hτ huτ
    simpa [hτ] using huτ
  · intro hw
    have hw' := volume_restrict_Ioo_inv_tf.quasiMeasurePreserving.ae
      ((ae_ofReal_smul_iff vaccinationTf (by rw [vaccinationTf_def]; norm_num)).mpr hw)
    have hu_eq : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) vaccinationTf),
        (rescaleVaccinationControl u : ControlSpace 1) (vaccinationTf⁻¹ * t) 0 = u t := by
      have hsub := unscaleVaccinationControl_ae (rescaleVaccinationControl u)
      have heq := Lp.ext_iff.mp (unscale_rescaleVaccinationControl u)
      filter_upwards [hsub, heq] with t ht1 ht2; rw [← ht1, ht2]
    filter_upwards [hw', hu_eq] with t hwt heqt
    simpa [heqt] using hwt

/-- $L^2$-norm scaling identity $\|u\|_{L^2(0, 20)}^2 = 20 \|\tilde u\|_{L^2(0, 1)}^2$. -/
theorem norm_sq_eq_twenty_mul_norm_sq_rescale (u : VaccinationHorizonControl) :
    ‖u‖ ^ 2 = vaccinationTf * ‖rescaleVaccinationControl u‖ ^ 2 := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let μtf := volume.restrict (Ioo (0 : ℝ) vaccinationTf)
  have hcomp_mem : MemLp (fun τ ↦ u (vaccinationTf * τ)) 2 μ₀ :=
    ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving volume_restrict_Ioo_tf
  have hcoe : eLpNorm (rescaleVaccinationControl u) 2 μ₀ =
      eLpNorm (fun τ ↦ u (vaccinationTf * τ)) 2 μ₀ := by
    have hae := (memLp_rescale_aux u).coeFn_toLp
    rw [← rescaleVaccinationControl_def u] at hae
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_congr_norm_ae (memLp_rescale_aux u).aestronglyMeasurable
      hcomp_mem.aestronglyMeasurable (Eventually.of_forall fun τ ↦ by rw [euc1Equiv.norm_map])
  have hcomp : eLpNorm (fun τ ↦ u (vaccinationTf * τ)) 2 μ₀ =
      (ENNReal.ofReal vaccinationTf⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm u 2 μtf := by
    change eLpNorm ((⇑u) ∘ (fun τ : ℝ ↦ vaccinationTf * τ)) 2 μ₀ = _
    rw [eLpNorm_comp_measurePreserving
        ((Lp.aestronglyMeasurable u).smul_measure (ENNReal.ofReal vaccinationTf⁻¹))
        volume_restrict_Ioo_tf,
      eLpNorm_smul_measure_of_ne_zero
        (ENNReal.ofReal_pos.mpr (by rw [vaccinationTf_def]; norm_num)).ne']
  have hr : ‖rescaleVaccinationControl u‖ = (20 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖u‖ := by
    have hto : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    have hinv : vaccinationTf⁻¹ = (20 : ℝ)⁻¹ := by rw [vaccinationTf_def]
    rw [Lp.norm_def, Lp.norm_def, hcoe, hcomp, smul_eq_mul, ENNReal.toReal_mul, hto,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by rw [vaccinationTf_def]; norm_num), hinv]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]; norm_num
  have h20 : (20 : ℝ) = vaccinationTf := vaccinationTf_def.symm
  calc ‖u‖ ^ 2
    _ = 20 * (((20 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖u‖) ^ 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((20 : ℝ) ^ (-(1 / 2 : ℝ))),
          ← Real.rpow_mul (by norm_num), show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
          Real.rpow_neg_one]
        ring
    _ = vaccinationTf * ‖rescaleVaccinationControl u‖ ^ 2 := by rw [← hr, ← h20]

theorem vaccinationHorizonPsi_eq_vaccinationPsi_rescale (u : VaccinationHorizonControl) :
    vaccinationHorizonPsi u = vaccinationPsi (rescaleVaccinationControl u) := by
  rw [vaccinationHorizonPsi_def, vaccinationPsi_def, norm_sq_eq_twenty_mul_norm_sq_rescale u]
  by_cases hu : u ∈ vaccinationHorizonAdmissible
  · have hw := rescaleVaccinationControl_mem_iff.mp hu
    rw [VariationalAnalysis.charIndicator_of_mem hu, VariationalAnalysis.charIndicator_of_mem hw,
      add_zero, add_zero, EReal.coe_eq_coe_iff, vaccinationAlpha_def, vaccinationRescaledAlpha_def,
      vaccinationTf_def]
    ring
  · have hw : rescaleVaccinationControl u ∉ vaccinationRescaledAdmissible :=
      fun h ↦ hu (rescaleVaccinationControl_mem_iff.mpr h)
    rw [VariationalAnalysis.charIndicator_of_notMem hu,
      VariationalAnalysis.charIndicator_of_notMem hw, EReal.coe_add_top, EReal.coe_add_top]

theorem isBoundedControlRegularizer_vaccinationPsi :
    IsBoundedControlRegularizer vaccinationPsi vaccinationBoxRadius := by
  refine ⟨by rw [vaccinationBoxRadius_def]; norm_num, fun w hw ↦ ?_⟩
  have hmem : w ∈ vaccinationRescaledAdmissible := by
    by_contra hnot
    apply hw
    rw [vaccinationPsi_def, VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top]
  rw [mem_lInftyClosedBall_iff]
  refine ⟨by rw [vaccinationBoxRadius_def]; norm_num, ?_⟩
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [mem_vaccinationRescaledAdmissible_iff.mp hmem] with τ hτ
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_state1, abs_of_nonneg hτ.1,
    vaccinationBoxRadius_def]
  exact ENNReal.ofReal_le_ofReal hτ.2

private lemma isClosed_vaccinationRescaledAdmissible : IsClosed vaccinationRescaledAdmissible := by
  rw [← isSeqClosed_iff_isClosed]; intro seq w hmem htend
  rw [mem_vaccinationRescaledAdmissible_iff]
  obtain ⟨sub, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr fun k ↦
    mem_vaccinationRescaledAdmissible_iff.mp (hmem (sub k))] with τ hτ hτk
  have h0 : Tendsto (fun k ↦ seq (sub k) τ 0) atTop (𝓝 (w τ 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto _).comp hτ
  exact ⟨ge_of_tendsto h0 (Eventually.of_forall fun k ↦ (hτk k).1),
    le_of_tendsto h0 (Eventually.of_forall fun k ↦ (hτk k).2)⟩

private lemma convex_vaccinationRescaledAdmissible : Convex ℝ vaccinationRescaledAdmissible := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_vaccinationRescaledAdmissible_iff] at hw₁ hw₂ ⊢
  have hae : (a • w₁ + b • w₂ : ControlSpace 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      a • ⇑w₁ + b • ⇑w₂ :=
    (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add (Lp.coeFn_smul _ _) (Lp.coeFn_smul _ _))
  filter_upwards [hae, hw₁, hw₂] with τ hτ h1 h2
  have hval : (a • w₁ + b • w₂ : ControlSpace 1) τ 0 = a * w₁ τ 0 + b * w₂ τ 0 := by
    rw [hτ]; rfl
  rw [hval]
  exact ⟨by linarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1], by nlinarith⟩

theorem isProperPotential_vaccinationPsi :
    VariationalAnalysis.IsProperPotential vaccinationPsi := by
  rw [show vaccinationPsi = fun w ↦
      ((vaccinationRescaledAlpha / 2 * ‖w‖ ^ 2 + (0 : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator vaccinationRescaledAdmissible w from
      funext fun w ↦ by rw [vaccinationPsi_def, add_zero]]
  rw [VariationalAnalysis.isProperPotential_quad_add_indicator_iff]
  refine ⟨0, mem_vaccinationRescaledAdmissible_iff.mpr ?_⟩
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (Ioo (0 : ℝ) 1))] with τ hτ
  rw [hτ]; norm_num

theorem lowerSemicontinuous_vaccinationPsi : LowerSemicontinuous vaccinationPsi := by
  rw [show vaccinationPsi = fun w ↦
      ((vaccinationRescaledAlpha / 2 * ‖w‖ ^ 2 + (0 : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator vaccinationRescaledAdmissible w from
      funext fun w ↦ by rw [vaccinationPsi_def, add_zero]]
  exact VariationalAnalysis.lowerSemicontinuous_quad_add_indicator vaccinationRescaledAlpha
    isClosed_vaccinationRescaledAdmissible continuous_zero.continuousOn

theorem isStronglyConvexPotential_vaccinationPsi :
    VariationalAnalysis.IsStronglyConvexPotential vaccinationPsi vaccinationRescaledAlpha := by
  rw [show vaccinationPsi = fun w ↦
      ((vaccinationRescaledAlpha / 2 * ‖w‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator vaccinationRescaledAdmissible w from
      funext vaccinationPsi_def]
  exact VariationalAnalysis.isStronglyConvexPotential_quad_add_charIndicator
    (by rw [vaccinationRescaledAlpha_def]; norm_num) convex_vaccinationRescaledAdmissible

end ControlSpacesAndTimeRescaling

end Papers.arxiv_2407_18182
