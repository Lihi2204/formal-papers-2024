module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Towards a representer theorem for identification of passive systems", arXiv:2404.08297 (v1),
   https://arxiv.org/abs/2404.08297. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2404_08297.SignalSpaces

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Nonlinear Rotational/Translational Proof-Mass Actuator Operator and Passivity

This module formalizes the nonlinear rotational/translational proof-mass actuator differential
system on finite time horizons `[0, T]`, its global Carathéodory well-posedness and mechanical
energy balance for integrable and square-integrable inputs, and the causality, passivity,
nonnegativity, and nontriviality of the resulting input-output operator on `ContFiniteSignal T ℝ`,
proved under standard Lean axioms (`arXiv:2404.08297v1`).

## Main declarations

* `Papers.arxiv_2404_08297.actuatorMassDet` and
  `Papers.arxiv_2404_08297.actuatorMassMatrix_eq_iff`: determinant `4 - cos² θ ≥ 3` and explicit
  `2 × 2` inversion of the configuration-dependent actuator mass matrix.
* `Papers.arxiv_2404_08297.actuatorEnergy`, `Papers.arxiv_2404_08297.actuatorEnergy_eq_sum_sq`,
  `Papers.arxiv_2404_08297.actuatorEnergy_lower_bound`, and
  `Papers.arxiv_2404_08297.actuatorEnergy_nonneg`: mechanical storage energy
  `(1 / 2) q² + v² + v ω cos θ + ω²` and its completion-of-squares coercivity lower bounds.
* `Papers.arxiv_2404_08297.IsActuatorCaratheodorySol` and
  `Papers.arxiv_2404_08297.IsActuatorClassicalSol`: Carathéodory and classical rest-initial-value
  solution predicates on `[0, T]` and their equivalence for continuous inputs on `0 < T`.
* `Papers.arxiv_2404_08297.IsActuatorCaratheodorySol.energy_eq_setIntegral`,
  `Papers.arxiv_2404_08297.IsActuatorCaratheodorySol.eqOn_of_ae_eq`, and
  `Papers.arxiv_2404_08297.exists_isActuatorCaratheodorySol`: exact work-energy identity, a
  priori state bounds, causal uniqueness, and global existence on `[0, T]` via truncated
  Hamiltonian coordinates.
* `Papers.arxiv_2404_08297.actuatorTrueOp`,
  `Papers.arxiv_2404_08297.inner_truncProj_actuatorTrueOp_eq_energy`,
  `Papers.arxiv_2404_08297.isCausalOp_actuatorTrueOp`,
  `Papers.arxiv_2404_08297.isPassiveOp_actuatorTrueOp`,
  `Papers.arxiv_2404_08297.isNonnegOp_actuatorTrueOp`, and
  `Papers.arxiv_2404_08297.exists_actuatorTrueOp_ne_zero`: the nonlinear input-output operator
  `G_true : ContFiniteSignal T ℝ → ContFiniteSignal T ℝ` mapping `u` to `θ'` and its causality,
  passivity, nonnegativity, and non-degeneracy.

## Source correspondence

* Section VII (`sec:example`, lines 569–588, equations (59)–(61) / `eq:ex_system`,
  `eq:ex_data_traj` of `arXiv:2404.08297v1`): `actuatorMassDet`, `actuatorMassMatrix_eq_iff`,
  `actuatorEnergy`, `IsActuatorCaratheodorySol`, `IsActuatorClassicalSol`,
  `exists_isActuatorCaratheodorySol`, `exists_isActuatorClassicalSol`, `actuatorTrueOp`,
  `inner_truncProj_actuatorTrueOp_eq_energy`, `isCausalOp_actuatorTrueOp`,
  `isPassiveOp_actuatorTrueOp`, `isNonnegOp_actuatorTrueOp`, `actuatorTrueOp_zero`,
  `exists_actuatorTrueOp_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2404_08297

/-! ### Algebraic mass matrix and mechanical storage energy -/

/-- Determinant `4 - cos² θ` of the `2 × 2` configuration-dependent mass matrix
`[[2, cos θ], [cos θ, 2]]` of the rotational/translational proof-mass actuator. -/
def actuatorMassDet (θ : ℝ) : ℝ := 4 - Real.cos θ ^ 2

theorem actuatorMassDet_def (θ : ℝ) : actuatorMassDet θ = 4 - Real.cos θ ^ 2 := by rfl

/-- Uniform positive lower bound `3 ≤ 4 - cos² θ` on the actuator mass-matrix determinant. -/
theorem three_le_actuatorMassDet (θ : ℝ) : 3 ≤ actuatorMassDet θ := by
  rw [actuatorMassDet_def]; linarith [Real.cos_sq_le_one θ]

/-- Uniform upper bound `4 - cos² θ ≤ 4` on the actuator mass-matrix determinant. -/
theorem actuatorMassDet_le_four (θ : ℝ) : actuatorMassDet θ ≤ 4 := by
  rw [actuatorMassDet_def]; nlinarith [sq_nonneg (Real.cos θ)]

/-- Strict positivity `0 < 4 - cos² θ` of the actuator mass-matrix determinant for every angle. -/
theorem actuatorMassDet_pos (θ : ℝ) : 0 < actuatorMassDet θ :=
  lt_of_lt_of_le (by norm_num) (three_le_actuatorMassDet θ)

theorem actuatorMassDet_ne_zero (θ : ℝ) : actuatorMassDet θ ≠ 0 := (actuatorMassDet_pos θ).ne'

/-- Equivalence between the coupled `2 × 2` linear acceleration-or-momentum system with mass matrix
`[[2, cos θ], [cos θ, 2]]` and its explicit Cramer-rule inverse. -/
theorem actuatorMassMatrix_eq_iff (θ a b r₁ r₂ : ℝ) :
    2 * a + b * Real.cos θ = r₁ ∧ 2 * b + a * Real.cos θ = r₂ ↔
      a = (2 * r₁ - r₂ * Real.cos θ) / actuatorMassDet θ ∧
        b = (2 * r₂ - r₁ * Real.cos θ) / actuatorMassDet θ := by
  have hne : actuatorMassDet θ ≠ 0 := actuatorMassDet_ne_zero θ
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(eq_div_iff hne).mpr ?_, (eq_div_iff hne).mpr ?_⟩ <;>
      · rw [actuatorMassDet_def, ← h₁, ← h₂]; ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> · field_simp [hne]; rw [actuatorMassDet_def]; ring

/-- Mechanical storage energy `(1 / 2) q² + v² + v ω cos θ + ω²` of the translational displacement
`q`, translational velocity `v`, rotor angle `θ`, and angular velocity `ω`. -/
def actuatorEnergy (q v θ ω : ℝ) : ℝ :=
  (1 / 2) * q ^ 2 + v ^ 2 + v * ω * Real.cos θ + ω ^ 2

theorem actuatorEnergy_def (q v θ ω : ℝ) :
    actuatorEnergy q v θ ω = (1 / 2) * q ^ 2 + v ^ 2 + v * ω * Real.cos θ + ω ^ 2 := by rfl

/-- Completion-of-squares decomposition of `actuatorEnergy` isolating `q²` and `ω²`. -/
theorem actuatorEnergy_eq_sum_sq (q v θ ω : ℝ) :
    actuatorEnergy q v θ ω =
      (1 / 2) * q ^ 2 + (v + (1 / 2) * ω * Real.cos θ) ^ 2 +
        (1 - (1 / 4) * Real.cos θ ^ 2) * ω ^ 2 := by
  rw [actuatorEnergy_def]; ring

/-- Coercivity lower bound `(1 / 2) q² + (3 / 4) ω² ≤ actuatorEnergy q v θ ω`. -/
theorem actuatorEnergy_lower_bound (q v θ ω : ℝ) :
    (1 / 2) * q ^ 2 + (3 / 4) * ω ^ 2 ≤ actuatorEnergy q v θ ω := by
  rw [actuatorEnergy_eq_sum_sq]
  nlinarith [Real.cos_sq_le_one θ, sq_nonneg (v + (1 / 2) * ω * Real.cos θ), sq_nonneg ω]

/-- Symmetric coercivity lower bound `(1 / 2) q² + (3 / 4) v² ≤ actuatorEnergy q v θ ω`. -/
theorem actuatorEnergy_lower_bound_vel (q v θ ω : ℝ) :
    (1 / 2) * q ^ 2 + (3 / 4) * v ^ 2 ≤ actuatorEnergy q v θ ω := by
  have hsymm : actuatorEnergy q v θ ω = actuatorEnergy q ω θ v := by
    rw [actuatorEnergy_def, actuatorEnergy_def]; ring
  rw [hsymm]
  exact actuatorEnergy_lower_bound q ω θ v

/-- Nonnegativity of the actuator mechanical storage energy for all state configurations. -/
theorem actuatorEnergy_nonneg (q v θ ω : ℝ) : 0 ≤ actuatorEnergy q v θ ω := by
  nlinarith [actuatorEnergy_lower_bound q v θ ω, sq_nonneg q, sq_nonneg ω]

@[simp, grind =]
theorem actuatorEnergy_zero : actuatorEnergy 0 0 0 0 = 0 := by norm_num [actuatorEnergy]

/-! ### Carathéodory and classical solution predicates -/

/-- Carathéodory solution predicate on `[0, T]` for the rotational/translational proof-mass
actuator starting from rest: `(q, v, θ, ω)` are absolutely continuous on `[0, T]`, vanish at `0`,
and satisfy `q' = v`, `θ' = ω`, `2 v' + ω' cos θ = ω² sin θ - q`, and `2 ω' + v' cos θ = u` almost
everywhere on `[0, T]`. -/
def IsActuatorCaratheodorySol (T : ℝ) (u q v θ ω : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval q 0 T ∧ AbsolutelyContinuousOnInterval v 0 T ∧
    AbsolutelyContinuousOnInterval θ 0 T ∧ AbsolutelyContinuousOnInterval ω 0 T ∧
    q 0 = 0 ∧ v 0 = 0 ∧ θ 0 = 0 ∧ ω 0 = 0 ∧
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      HasDerivAt q (v t) t ∧ HasDerivAt θ (ω t) t ∧
        ∃ qdd θdd : ℝ, HasDerivAt v qdd t ∧ HasDerivAt ω θdd t ∧
          2 * qdd + θdd * Real.cos (θ t) = ω t ^ 2 * Real.sin (θ t) - q t ∧
          2 * θdd + qdd * Real.cos (θ t) = u t

theorem isActuatorCaratheodorySol_def (T : ℝ) (u q v θ ω : ℝ → ℝ) :
    IsActuatorCaratheodorySol T u q v θ ω =
      (AbsolutelyContinuousOnInterval q 0 T ∧ AbsolutelyContinuousOnInterval v 0 T ∧
        AbsolutelyContinuousOnInterval θ 0 T ∧ AbsolutelyContinuousOnInterval ω 0 T ∧
        q 0 = 0 ∧ v 0 = 0 ∧ θ 0 = 0 ∧ ω 0 = 0 ∧
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          HasDerivAt q (v t) t ∧ HasDerivAt θ (ω t) t ∧
            ∃ qdd θdd : ℝ, HasDerivAt v qdd t ∧ HasDerivAt ω θdd t ∧
              2 * qdd + θdd * Real.cos (θ t) = ω t ^ 2 * Real.sin (θ t) - q t ∧
              2 * θdd + qdd * Real.cos (θ t) = u t) := by rfl

@[simp, grind =]
theorem isActuatorCaratheodorySol_iff {T : ℝ} {u q v θ ω : ℝ → ℝ} :
    IsActuatorCaratheodorySol T u q v θ ω ↔
      AbsolutelyContinuousOnInterval q 0 T ∧ AbsolutelyContinuousOnInterval v 0 T ∧
        AbsolutelyContinuousOnInterval θ 0 T ∧ AbsolutelyContinuousOnInterval ω 0 T ∧
        q 0 = 0 ∧ v 0 = 0 ∧ θ 0 = 0 ∧ ω 0 = 0 ∧
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          HasDerivAt q (v t) t ∧ HasDerivAt θ (ω t) t ∧
            ∃ qdd θdd : ℝ, HasDerivAt v qdd t ∧ HasDerivAt ω θdd t ∧
              2 * qdd + θdd * Real.cos (θ t) = ω t ^ 2 * Real.sin (θ t) - q t ∧
              2 * θdd + qdd * Real.cos (θ t) = u t := by rfl

/-- Classical `C²` solution predicate on `[0, T]` for continuous inputs `u`: `q` and `θ` and their
within-interval first derivatives `derivWithin q [0, T]` and `derivWithin θ [0, T]` vanish at `0`
and satisfy the coupled second-order actuator differential equations everywhere on `[0, T]` via
`HasDerivWithinAt`. -/
def IsActuatorClassicalSol (T : ℝ) (u q θ : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ q 0 = 0 ∧ derivWithin q (Set.Icc 0 T) 0 = 0 ∧
    θ 0 = 0 ∧ derivWithin θ (Set.Icc 0 T) 0 = 0 ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt q (derivWithin q (Set.Icc 0 T) t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt θ (derivWithin θ (Set.Icc 0 T) t) (Set.Icc 0 T) t ∧
        ∃ qdd θdd : ℝ,
          HasDerivWithinAt (derivWithin q (Set.Icc 0 T)) qdd (Set.Icc 0 T) t ∧
            HasDerivWithinAt (derivWithin θ (Set.Icc 0 T)) θdd (Set.Icc 0 T) t ∧
            2 * qdd + θdd * Real.cos (θ t) =
              derivWithin θ (Set.Icc 0 T) t ^ 2 * Real.sin (θ t) - q t ∧
            2 * θdd + qdd * Real.cos (θ t) = u t

theorem isActuatorClassicalSol_def (T : ℝ) (u q θ : ℝ → ℝ) :
    IsActuatorClassicalSol T u q θ =
      (ContinuousOn u (Set.Icc 0 T) ∧ q 0 = 0 ∧ derivWithin q (Set.Icc 0 T) 0 = 0 ∧
        θ 0 = 0 ∧ derivWithin θ (Set.Icc 0 T) 0 = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt q (derivWithin q (Set.Icc 0 T) t) (Set.Icc 0 T) t ∧
            HasDerivWithinAt θ (derivWithin θ (Set.Icc 0 T) t) (Set.Icc 0 T) t ∧
            ∃ qdd θdd : ℝ,
              HasDerivWithinAt (derivWithin q (Set.Icc 0 T)) qdd (Set.Icc 0 T) t ∧
                HasDerivWithinAt (derivWithin θ (Set.Icc 0 T)) θdd (Set.Icc 0 T) t ∧
                2 * qdd + θdd * Real.cos (θ t) =
                  derivWithin θ (Set.Icc 0 T) t ^ 2 * Real.sin (θ t) - q t ∧
                2 * θdd + qdd * Real.cos (θ t) = u t) := by rfl

@[simp, grind =]
theorem isActuatorClassicalSol_iff {T : ℝ} {u q θ : ℝ → ℝ} :
    IsActuatorClassicalSol T u q θ ↔
      ContinuousOn u (Set.Icc 0 T) ∧ q 0 = 0 ∧ derivWithin q (Set.Icc 0 T) 0 = 0 ∧
        θ 0 = 0 ∧ derivWithin θ (Set.Icc 0 T) 0 = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt q (derivWithin q (Set.Icc 0 T) t) (Set.Icc 0 T) t ∧
            HasDerivWithinAt θ (derivWithin θ (Set.Icc 0 T) t) (Set.Icc 0 T) t ∧
            ∃ qdd θdd : ℝ,
              HasDerivWithinAt (derivWithin q (Set.Icc 0 T)) qdd (Set.Icc 0 T) t ∧
                HasDerivWithinAt (derivWithin θ (Set.Icc 0 T)) θdd (Set.Icc 0 T) t ∧
                2 * qdd + θdd * Real.cos (θ t) =
                  derivWithin θ (Set.Icc 0 T) t ^ 2 * Real.sin (θ t) - q t ∧
                2 * θdd + qdd * Real.cos (θ t) = u t := by rfl

/-! ### Trigonometric Lipschitz helpers and classical/Carathéodory bridge -/

private lemma lipschitzWith_cos_one : LipschitzWith 1 Real.cos := by
  refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_cos fun x ↦ ?_
  rw [Real.deriv_cos, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs, abs_neg]
  exact Real.abs_sin_le_one x

private lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := lipschitzWith_cos_one.dist_le_mul x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h

private lemma abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hlip : LipschitzWith 1 Real.sin := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_sin fun z ↦ ?_
    rw [Real.deriv_sin, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs]
    exact Real.abs_cos_le_one z
  have h := hlip.dist_le_mul x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h

private def accelQ (u q θ ω : ℝ) : ℝ :=
  (2 * (ω ^ 2 * Real.sin θ - q) - u * Real.cos θ) / actuatorMassDet θ

private def accelTheta (u q θ ω : ℝ) : ℝ :=
  (2 * u - (ω ^ 2 * Real.sin θ - q) * Real.cos θ) / actuatorMassDet θ

private lemma continuousOn_accelQ {s : Set ℝ} {u q θ ω : ℝ → ℝ}
    (hu : ContinuousOn u s) (hq : ContinuousOn q s)
    (hθ : ContinuousOn θ s) (hω : ContinuousOn ω s) :
    ContinuousOn (fun t ↦ accelQ (u t) (q t) (θ t) (ω t)) s := by
  have hcos : ContinuousOn (fun t ↦ Real.cos (θ t)) s := Real.continuous_cos.comp_continuousOn hθ
  have hsin : ContinuousOn (fun t ↦ Real.sin (θ t)) s := Real.continuous_sin.comp_continuousOn hθ
  have hnum : ContinuousOn
      (fun t ↦ 2 * (ω t ^ 2 * Real.sin (θ t) - q t) - u t * Real.cos (θ t)) s :=
    (continuousOn_const.mul (((hω.pow 2).mul hsin).sub hq)).sub (hu.mul hcos)
  have hden : ContinuousOn (fun t ↦ actuatorMassDet (θ t)) s :=
    continuousOn_const.sub (hcos.pow 2)
  exact hnum.div hden fun t _ ↦ actuatorMassDet_ne_zero (θ t)

private lemma continuousOn_accelTheta {s : Set ℝ} {u q θ ω : ℝ → ℝ}
    (hu : ContinuousOn u s) (hq : ContinuousOn q s)
    (hθ : ContinuousOn θ s) (hω : ContinuousOn ω s) :
    ContinuousOn (fun t ↦ accelTheta (u t) (q t) (θ t) (ω t)) s := by
  have hcos : ContinuousOn (fun t ↦ Real.cos (θ t)) s := Real.continuous_cos.comp_continuousOn hθ
  have hsin : ContinuousOn (fun t ↦ Real.sin (θ t)) s := Real.continuous_sin.comp_continuousOn hθ
  have hnum : ContinuousOn
      (fun t ↦ 2 * u t - (ω t ^ 2 * Real.sin (θ t) - q t) * Real.cos (θ t)) s :=
    (continuousOn_const.mul hu).sub ((((hω.pow 2).mul hsin).sub hq).mul hcos)
  have hden : ContinuousOn (fun t ↦ actuatorMassDet (θ t)) s :=
    continuousOn_const.sub (hcos.pow 2)
  exact hnum.div hden fun t _ ↦ actuatorMassDet_ne_zero (θ t)

private lemma integrableOn_mul_continuousOn_Icc {a b : ℝ} {k f : ℝ → ℝ}
    (hk : IntegrableOn k (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn (fun t ↦ k t * f t) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hf.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

private lemma ac_and_ae_deriv_of_hasDerivWithinAt_Icc {T : ℝ} (hT : 0 ≤ T) {x g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (g t) (Icc 0 T) t) :
    AbsolutelyContinuousOnInterval x 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (g t) t := by
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hd t ht).continuousWithinAt
  have hg_int : IntegrableOn g (Icc 0 T) := hg.integrableOn_Icc
  rw [ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT hg_int]
  intro t ht
  have hint : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right ht.2))
  have hderiv_ioo : ∀ s ∈ Ioo 0 t, HasDerivAt x (g s) s := fun s hs ↦
    (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono (Icc_subset_Icc_right ht.2)) hderiv_ioo hint
  linarith

private lemma hasDerivWithinAt_Icc_of_eq_add_integral {T : ℝ} (hT : 0 ≤ T) {x g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in 0..t, g s) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (g t) (Icc 0 T) t := by
  let gMap : C(Icc 0 T, ℝ) := ⟨(Icc 0 T).domRestrict g, hg.domRestrict⟩
  let gExt : ℝ → ℝ := IccExtend hT gMap
  have hgExt_cont : Continuous gExt := Continuous.Icc_extend' gMap.continuous
  have hgExt_eq : EqOn gExt g (Icc 0 T) := fun s hs ↦ IccExtend_of_mem hT gMap hs
  have hx_eq : EqOn x (fun t ↦ x 0 + ∫ s in 0..t, gExt s) (Icc 0 T) := by
    intro t ht
    rw [heq t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact (hgExt_eq ⟨hs.1, hs.2.trans ht.2⟩).symm
  intro t ht
  have hd : HasDerivWithinAt (fun r ↦ x 0 + ∫ s in 0..r, gExt s) (g t) (Icc 0 T) t := by
    rw [← hgExt_eq ht]
    simpa only [zero_add] using
      ((hgExt_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x 0)).hasDerivWithinAt
  exact hd.congr hx_eq (hx_eq ht)

/-- Every classical solution on `[0, T]` (`0 < T`) yields a Carathéodory solution with velocity
components `v = derivWithin q (Set.Icc 0 T)` and `ω = derivWithin θ (Set.Icc 0 T)`. -/
theorem IsActuatorClassicalSol.isActuatorCaratheodorySol {T : ℝ} (hT : 0 < T) {u q θ : ℝ → ℝ}
    (h : IsActuatorClassicalSol T u q θ) :
    IsActuatorCaratheodorySol T u q (derivWithin q (Set.Icc 0 T))
      θ (derivWithin θ (Set.Icc 0 T)) := by
  rcases h with ⟨hu, hq0, hv0, hθ0, hω0, hall⟩
  let s := Set.Icc 0 T
  let v := derivWithin q s
  let ω := derivWithin θ s
  have hq_cont : ContinuousOn q s := fun t ht ↦ (hall t ht).1.continuousWithinAt
  have hθ_cont : ContinuousOn θ s := fun t ht ↦ (hall t ht).2.1.continuousWithinAt
  have hv_d_all : ∀ t ∈ s, HasDerivWithinAt v (accelQ (u t) (q t) (θ t) (ω t)) s t := by
    intro t ht
    rcases (hall t ht).2.2 with ⟨qdd, θdd, hv_d, _, heq₁, heq₂⟩
    obtain ⟨rfl, _⟩ := (actuatorMassMatrix_eq_iff (θ t) qdd θdd _ _).mp ⟨heq₁, heq₂⟩
    exact hv_d
  have hω_d_all : ∀ t ∈ s, HasDerivWithinAt ω (accelTheta (u t) (q t) (θ t) (ω t)) s t := by
    intro t ht
    rcases (hall t ht).2.2 with ⟨qdd, θdd, _, hω_d, heq₁, heq₂⟩
    obtain ⟨_, rfl⟩ := (actuatorMassMatrix_eq_iff (θ t) qdd θdd _ _).mp ⟨heq₁, heq₂⟩
    exact hω_d
  have hv_cont : ContinuousOn v s := fun t ht ↦ (hv_d_all t ht).continuousWithinAt
  have hω_cont : ContinuousOn ω s := fun t ht ↦ (hω_d_all t ht).continuousWithinAt
  obtain ⟨hq_ac, hq_ae⟩ := ac_and_ae_deriv_of_hasDerivWithinAt_Icc hT.le hv_cont
    fun t ht ↦ (hall t ht).1
  obtain ⟨hθ_ac, hθ_ae⟩ := ac_and_ae_deriv_of_hasDerivWithinAt_Icc hT.le hω_cont
    fun t ht ↦ (hall t ht).2.1
  obtain ⟨hv_ac, hv_ae⟩ := ac_and_ae_deriv_of_hasDerivWithinAt_Icc hT.le
    (continuousOn_accelQ hu hq_cont hθ_cont hω_cont) hv_d_all
  obtain ⟨hω_ac, hω_ae⟩ := ac_and_ae_deriv_of_hasDerivWithinAt_Icc hT.le
    (continuousOn_accelTheta hu hq_cont hθ_cont hω_cont) hω_d_all
  refine ⟨hq_ac, hv_ac, hθ_ac, hω_ac, hq0, hv0, hθ0, hω0, ?_⟩
  filter_upwards [hq_ae, hθ_ae, hv_ae, hω_ae] with t hqt hθt hvt hωt
  exact ⟨hqt, hθt, accelQ (u t) (q t) (θ t) (ω t), accelTheta (u t) (q t) (θ t) (ω t),
    hvt, hωt, (actuatorMassMatrix_eq_iff (θ t) _ _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- When the input `u` is continuous on `[0, T]` (`0 < T`), every Carathéodory solution
`(q, v, θ, ω)` defines a classical `C²` solution `(q, θ)` on `[0, T]`. -/
theorem IsActuatorCaratheodorySol.isActuatorClassicalSol {T : ℝ} (hT : 0 < T)
    {u q v θ ω : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 T))
    (hsol : IsActuatorCaratheodorySol T u q v θ ω) :
    IsActuatorClassicalSol T u q θ := by
  rcases hsol with ⟨hq_ac, hv_ac, hθ_ac, hω_ac, hq0, hv0, hθ0, hω0, hae⟩
  let s := Set.Icc 0 T
  have hus : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hT
  have hq_cont : ContinuousOn q s := by simpa only [uIcc_of_le hT.le] using hq_ac.continuousOn
  have hv_cont : ContinuousOn v s := by simpa only [uIcc_of_le hT.le] using hv_ac.continuousOn
  have hθ_cont : ContinuousOn θ s := by simpa only [uIcc_of_le hT.le] using hθ_ac.continuousOn
  have hω_cont : ContinuousOn ω s := by simpa only [uIcc_of_le hT.le] using hω_ac.continuousOn
  have haQ_cont := continuousOn_accelQ hu hq_cont hθ_cont hω_cont
  have haT_cont := continuousOn_accelTheta hu hq_cont hθ_cont hω_cont
  have hq_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT.le hv_cont.integrableOn_Icc).mp ⟨hq_ac, hae.mono fun _ h ↦ h.1⟩
  have hθ_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT.le hω_cont.integrableOn_Icc).mp ⟨hθ_ac, hae.mono fun _ h ↦ h.2.1⟩
  have hv_ae : ∀ᵐ t ∂volume.restrict s, HasDerivAt v (accelQ (u t) (q t) (θ t) (ω t)) t := by
    refine hae.mono fun t ⟨_, _, qdd, θdd, hvd, _, heq₁, heq₂⟩ ↦ ?_
    obtain ⟨rfl, _⟩ := (actuatorMassMatrix_eq_iff (θ t) qdd θdd _ _).mp ⟨heq₁, heq₂⟩
    exact hvd
  have hω_ae : ∀ᵐ t ∂volume.restrict s, HasDerivAt ω (accelTheta (u t) (q t) (θ t) (ω t)) t := by
    refine hae.mono fun t ⟨_, _, qdd, θdd, _, hωd, heq₁, heq₂⟩ ↦ ?_
    obtain ⟨_, rfl⟩ := (actuatorMassMatrix_eq_iff (θ t) qdd θdd _ _).mp ⟨heq₁, heq₂⟩
    exact hωd
  have hv_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT.le haQ_cont.integrableOn_Icc).mp ⟨hv_ac, hv_ae⟩
  have hω_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT.le haT_cont.integrableOn_Icc).mp ⟨hω_ac, hω_ae⟩
  have hq_dw := hasDerivWithinAt_Icc_of_eq_add_integral hT.le hv_cont hq_int
  have hθ_dw := hasDerivWithinAt_Icc_of_eq_add_integral hT.le hω_cont hθ_int
  have hv_dw := hasDerivWithinAt_Icc_of_eq_add_integral hT.le haQ_cont hv_int
  have hω_dw := hasDerivWithinAt_Icc_of_eq_add_integral hT.le haT_cont hω_int
  have hdq_eq : EqOn (derivWithin q s) v s := fun t ht ↦ (hq_dw t ht).derivWithin (hus t ht)
  have hdθ_eq : EqOn (derivWithin θ s) ω s := fun t ht ↦ (hθ_dw t ht).derivWithin (hus t ht)
  have h0s : (0 : ℝ) ∈ s := ⟨le_rfl, hT.le⟩
  refine ⟨hu, hq0, by rw [hdq_eq h0s, hv0], hθ0, by rw [hdθ_eq h0s, hω0], fun t ht ↦ ?_⟩
  refine ⟨by rw [hdq_eq ht]; exact hq_dw t ht, by rw [hdθ_eq ht]; exact hθ_dw t ht,
    accelQ (u t) (q t) (θ t) (ω t), accelTheta (u t) (q t) (θ t) (ω t),
    (hv_dw t ht).congr hdq_eq (hdq_eq ht), (hω_dw t ht).congr hdθ_eq (hdθ_eq ht), ?_⟩
  rw [hdθ_eq ht]
  exact (actuatorMassMatrix_eq_iff (θ t) _ _ _ _).mpr ⟨rfl, rfl⟩

/-! ### Energy balance and a priori state bounds -/

/-- Exact mechanical work-energy balance along any Carathéodory trajectory on `[0, T]`: for every
horizon `τ ∈ [0, T]`, `actuatorEnergy (q τ) (v τ) (θ τ) (ω τ) = ∫ t in [0, τ], u t * ω t`. -/
theorem IsActuatorCaratheodorySol.energy_eq_setIntegral {T : ℝ} (hT : 0 ≤ T)
    {u q v θ ω : ℝ → ℝ} (hu : IntegrableOn u (Set.Icc 0 T))
    (hsol : IsActuatorCaratheodorySol T u q v θ ω) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    actuatorEnergy (q τ) (v τ) (θ τ) (ω τ) = ∫ t in Set.Icc 0 τ, u t * ω t := by
  rcases hsol with ⟨hq_ac, hv_ac, hθ_ac, hω_ac, hq0, hv0, hθ0, hω0, hae⟩
  let E : ℝ → ℝ := fun t ↦ actuatorEnergy (q t) (v t) (θ t) (ω t)
  have hcos_ac : AbsolutelyContinuousOnInterval (Real.cos ∘ θ) 0 T :=
    lipschitzWith_cos_one.comp_absolutelyContinuousOnInterval hθ_ac
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T :=
    ((((hq_ac.mul hq_ac).const_mul (1 / 2)).add (hv_ac.mul hv_ac)
      |>.add ((hv_ac.mul hω_ac).mul hcos_ac)).add (hω_ac.mul hω_ac)).congr fun t _ ↦ by
      simp [E, actuatorEnergy_def, sq]
  have hω_cont : ContinuousOn ω (Icc 0 T) := by simpa only [uIcc_of_le hT] using hω_ac.continuousOn
  have huω_int : IntegrableOn (fun t ↦ u t * ω t) (Icc 0 T) :=
    integrableOn_mul_continuousOn_Icc hu hω_cont
  have hE_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt E (u t * ω t) t := by
    refine hae.mono fun t ⟨hqd, hθd, qdd, θdd, hvd, hωd, heq₁, heq₂⟩ ↦ ?_
    have hcos_d : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * ω t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t hθd
    have hd_raw := (((hqd.mul hqd).const_mul (1 / 2)).add (hvd.mul hvd)
      |>.add ((hvd.mul hωd).mul hcos_d)).add (hωd.mul hωd)
    have hd_E : HasDerivAt E
        ((1 / 2) * (v t * q t + q t * v t) + (qdd * v t + v t * qdd) +
          ((qdd * ω t + v t * θdd) * Real.cos (θ t) +
            v t * ω t * (-Real.sin (θ t) * ω t)) +
          (θdd * ω t + ω t * θdd)) t :=
      hd_raw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [E, actuatorEnergy_def, sq])
    refine hd_E.congr_deriv ?_
    have hlin₁ : 2 * qdd + θdd * Real.cos (θ t) - ω t ^ 2 * Real.sin (θ t) + q t = 0 := by
      linarith [heq₁]
    calc
      (1 / 2) * (v t * q t + q t * v t) + (qdd * v t + v t * qdd) +
          ((qdd * ω t + v t * θdd) * Real.cos (θ t) +
            v t * ω t * (-Real.sin (θ t) * ω t)) + (θdd * ω t + ω t * θdd)
        = v t * (2 * qdd + θdd * Real.cos (θ t) - ω t ^ 2 * Real.sin (θ t) + q t) +
            (2 * θdd + qdd * Real.cos (θ t)) * ω t := by ring
      _ = u t * ω t := by rw [hlin₁, heq₂]; ring
  have hE_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT huω_int).mp ⟨hE_ac, hE_deriv⟩ τ hτ
  have hE0 : E 0 = 0 := by simp [E, hq0, hv0, hθ0, hω0]
  rw [hE0, zero_add, intervalIntegral.integral_of_le hτ.1, ← integral_Icc_eq_integral_Ioc] at hE_int
  exact hE_int

/-- Uniform `L₁`-input bound `|ω t| ≤ (4 / 3) ∫_[0, T] |u|` along any Carathéodory trajectory. -/
theorem IsActuatorCaratheodorySol.abs_omega_le {T : ℝ} (hT : 0 ≤ T)
    {u q v θ ω : ℝ → ℝ} (hu : IntegrableOn u (Set.Icc 0 T))
    (hsol : IsActuatorCaratheodorySol T u q v θ ω) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |ω t| ≤ (4 / 3) * ∫ s in Set.Icc 0 T, |u s| := by
  have hω_cont : ContinuousOn (fun s ↦ |ω s|) (Icc 0 T) :=
    continuous_abs.comp_continuousOn
      (by simpa only [uIcc_of_le hT] using hsol.2.2.2.1.continuousOn)
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hω_cont
  let M := |ω tm|
  let I := ∫ s in Icc 0 T, |u s|
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hEn : (3 / 4) * M ^ 2 ≤ I * M := by
    have hlow := actuatorEnergy_lower_bound (q tm) (v tm) (θ tm) (ω tm)
    have hbal := hsol.energy_eq_setIntegral hT hu htm
    have hub : (∫ s in Icc 0 tm, u s * ω s) ≤ I * M := by
      have huω : IntegrableOn (fun s ↦ u s * ω s) (Icc 0 tm) :=
        (integrableOn_mul_continuousOn_Icc hu
          (by simpa only [uIcc_of_le hT] using hsol.2.2.2.1.continuousOn)).mono_set
          (Icc_subset_Icc_right htm.2)
      have hu_tm : IntegrableOn (fun s ↦ |u s|) (Icc 0 tm) :=
        (hu.mono_set (Icc_subset_Icc_right htm.2)).norm
      calc
        (∫ s in Icc 0 tm, u s * ω s)
          ≤ ∫ s in Icc 0 tm, |u s * ω s| :=
            integral_mono huω huω.norm fun _ ↦ le_abs_self _
        _ ≤ ∫ s in Icc 0 tm, |u s| * M := by
            refine setIntegral_mono_on huω.norm (hu_tm.mul_const M) measurableSet_Icc fun s hs ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hmax ⟨hs.1, hs.2.trans htm.2⟩) (abs_nonneg _)
        _ = (∫ s in Icc 0 tm, |u s|) * M := integral_mul_const M _
        _ ≤ I * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
            exact setIntegral_mono_set hu.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans htm.2⟩)
    have hsq : M ^ 2 = ω tm ^ 2 := sq_abs (ω tm)
    nlinarith [sq_nonneg (q tm)]
  have hM_le : M ≤ (4 / 3) * I := by
    by_contra! hgt
    nlinarith
  exact (hmax ht).trans hM_le

/-! ### Truncated Hamiltonian coordinates, global existence, and causal uniqueness -/

private abbrev HamState := ℝ × ℝ × ℝ × ℝ

private def hamVelQ (θ pq pθ : ℝ) : ℝ := (2 * pq - pθ * Real.cos θ) / actuatorMassDet θ

private def hamVelTheta (θ pq pθ : ℝ) : ℝ := (2 * pθ - pq * Real.cos θ) / actuatorMassDet θ

private lemma hamVel_of_momenta (θ v ω : ℝ) :
    hamVelQ θ (2 * v + ω * Real.cos θ) (2 * ω + v * Real.cos θ) = v ∧
      hamVelTheta θ (2 * v + ω * Real.cos θ) (2 * ω + v * Real.cos θ) = ω := by
  have h := (actuatorMassMatrix_eq_iff θ v ω _ _).mp ⟨rfl, rfl⟩
  exact ⟨h.1.symm, h.2.symm⟩

private def hamKin (θ pq pθ : ℝ) : ℝ :=
  (pq ^ 2 - pq * pθ * Real.cos θ + pθ ^ 2) / actuatorMassDet θ

private lemma hamKin_eq_vel_form (θ pq pθ : ℝ) :
    hamKin θ pq pθ =
      hamVelQ θ pq pθ ^ 2 + hamVelQ θ pq pθ * hamVelTheta θ pq pθ * Real.cos θ +
        hamVelTheta θ pq pθ ^ 2 := by
  simp only [hamKin, hamVelQ, hamVelTheta]
  field_simp [actuatorMassDet_ne_zero θ]
  rw [actuatorMassDet_def]; ring

private lemma hamKin_lower_bound_omega (θ pq pθ : ℝ) :
    (3 / 4) * hamVelTheta θ pq pθ ^ 2 ≤ hamKin θ pq pθ := by
  have heq : hamKin θ pq pθ = actuatorEnergy 0 (hamVelQ θ pq pθ) θ (hamVelTheta θ pq pθ) := by
    rw [hamKin_eq_vel_form, actuatorEnergy_def]; ring
  linarith [heq, actuatorEnergy_lower_bound 0 (hamVelQ θ pq pθ) θ (hamVelTheta θ pq pθ)]

private lemma hamKin_lower_bound_momenta (θ pq pθ : ℝ) :
    (1 / 8) * (pq ^ 2 + pθ ^ 2) ≤ hamKin θ pq pθ := by
  have hpos := actuatorMassDet_pos θ
  have hle4 := actuatorMassDet_le_four θ
  have hnum : (1 / 2) * (pq ^ 2 + pθ ^ 2) ≤ pq ^ 2 - pq * pθ * Real.cos θ + pθ ^ 2 := by
    have h1 : pq ^ 2 - pq * pθ * Real.cos θ + pθ ^ 2 - (1 / 2) * (pq ^ 2 + pθ ^ 2) =
        (1 / 2) * ((pq - pθ * Real.cos θ) ^ 2 + pθ ^ 2 * (1 - Real.cos θ ^ 2)) := by ring
    have hcos : 0 ≤ 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_le_one θ]
    nlinarith [sq_nonneg (pq - pθ * Real.cos θ), mul_nonneg (sq_nonneg pθ) hcos]
  rw [hamKin, le_div_iff₀ hpos]
  nlinarith [sq_nonneg pq, sq_nonneg pθ]

private lemma abs_inv_actuatorMassDet_sub_le (θ₁ θ₂ : ℝ) :
    |(actuatorMassDet θ₁)⁻¹ - (actuatorMassDet θ₂)⁻¹| ≤ |θ₁ - θ₂| := by
  have h₁ : 0 < actuatorMassDet θ₁ := actuatorMassDet_pos θ₁
  have h₂ : 0 < actuatorMassDet θ₂ := actuatorMassDet_pos θ₂
  have h₃₁ : 3 ≤ actuatorMassDet θ₁ := three_le_actuatorMassDet θ₁
  have h₃₂ : 3 ≤ actuatorMassDet θ₂ := three_le_actuatorMassDet θ₂
  rw [inv_sub_inv h₁.ne' h₂.ne', abs_div, abs_of_pos (mul_pos h₁ h₂)]
  have hdet : |actuatorMassDet θ₂ - actuatorMassDet θ₁| ≤ 2 * |θ₁ - θ₂| := by
    have hdiff : actuatorMassDet θ₂ - actuatorMassDet θ₁ =
        (Real.cos θ₁ + Real.cos θ₂) * (Real.cos θ₁ - Real.cos θ₂) := by
      rw [actuatorMassDet_def, actuatorMassDet_def]; ring
    rw [hdiff, abs_mul]
    have hsum : |Real.cos θ₁ + Real.cos θ₂| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one θ₁, Real.abs_cos_le_one θ₂])
    calc
      |Real.cos θ₁ + Real.cos θ₂| * |Real.cos θ₁ - Real.cos θ₂|
        ≤ 2 * |Real.cos θ₁ - Real.cos θ₂| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ ≤ 2 * |θ₁ - θ₂| := mul_le_mul_of_nonneg_left (abs_cos_sub_le θ₁ θ₂) (by norm_num)
  have hden : 9 ≤ actuatorMassDet θ₁ * actuatorMassDet θ₂ := by nlinarith
  rw [div_le_iff₀ (mul_pos h₁ h₂)]
  nlinarith [abs_nonneg (θ₁ - θ₂)]

private lemma abs_min_const_sub_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    exact ⟨by linarith [neg_le_abs (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · simp [min_eq_right hx, min_eq_right hy]

private lemma abs_max_const_sub_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    exact ⟨by linarith [neg_le_abs (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · simp [max_eq_left hx, max_eq_left hy]

private def cutoffAlpha (R s : ℝ) : ℝ := max 0 (min 1 (2 - s / R ^ 2))
private def cutoffPsi (R s : ℝ) : ℝ := ∫ τ in 0..s, cutoffAlpha R τ
private lemma cutoffAlpha_nonneg (R s : ℝ) : 0 ≤ cutoffAlpha R s := le_max_left _ _
private lemma cutoffAlpha_le_one (R s : ℝ) : cutoffAlpha R s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma cutoffAlpha_eq_one {R s : ℝ} (hR : 0 < R) (hs : s ≤ R ^ 2) :
    cutoffAlpha R s = 1 := by
  have h1 : 1 ≤ 2 - s / R ^ 2 := by linarith [(div_le_one (sq_pos_of_pos hR)).mpr hs]
  simp [cutoffAlpha, min_eq_left h1]

private lemma cutoffAlpha_eq_zero {R s : ℝ} (hR : 0 < R) (hs : 2 * R ^ 2 ≤ s) :
    cutoffAlpha R s = 0 := by
  have h0 : 2 - s / R ^ 2 ≤ 0 := by linarith [(le_div_iff₀ (sq_pos_of_pos hR)).mpr hs]
  simp [cutoffAlpha, min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private lemma continuous_cutoffAlpha (R : ℝ) : Continuous (cutoffAlpha R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_id.div_const _)))

private lemma lipschitz_cutoffAlpha {R : ℝ} (hR : 0 < R) (s₁ s₂ : ℝ) :
    |cutoffAlpha R s₁ - cutoffAlpha R s₂| ≤ (1 / R ^ 2) * |s₁ - s₂| := by
  have h1 := abs_max_const_sub_le 0 (min 1 (2 - s₁ / R ^ 2)) (min 1 (2 - s₂ / R ^ 2))
  have h2 := abs_min_const_sub_le 1 (2 - s₁ / R ^ 2) (2 - s₂ / R ^ 2)
  have h3 : |(2 - s₁ / R ^ 2) - (2 - s₂ / R ^ 2)| = (1 / R ^ 2) * |s₁ - s₂| := by
    rw [show (2 - s₁ / R ^ 2) - (2 - s₂ / R ^ 2) = -(1 / R ^ 2) * (s₁ - s₂) by ring,
      abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hR))]
  exact (h1.trans h2).trans_eq h3

private lemma hasDerivAt_cutoffPsi (R s : ℝ) : HasDerivAt (cutoffPsi R) (cutoffAlpha R s) s :=
  ((continuous_cutoffAlpha R).integral_hasStrictDerivAt 0 s).hasDerivAt

private lemma lipschitzWith_cutoffPsi (R : ℝ) : LipschitzWith 1 (cutoffPsi R) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_cutoffPsi R s).differentiableAt)
    fun s ↦ ?_
  rw [(hasDerivAt_cutoffPsi R s).deriv, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs, abs_of_nonneg (cutoffAlpha_nonneg R s)]
  exact cutoffAlpha_le_one R s

private lemma monotone_cutoffPsi (R : ℝ) : Monotone (cutoffPsi R) := fun a b hab ↦ by
  have hsub : cutoffPsi R b - cutoffPsi R a = ∫ τ in a..b, cutoffAlpha R τ := by
    simp only [cutoffPsi]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cutoffAlpha R).intervalIntegrable 0 a)
      ((continuous_cutoffAlpha R).intervalIntegrable a b)]; ring
  linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun τ _ ↦ cutoffAlpha_nonneg R τ]

private lemma cutoffPsi_zero (R : ℝ) : cutoffPsi R 0 = 0 := by simp [cutoffPsi]

private lemma cutoffPsi_sq {R : ℝ} (hR : 0 < R) : cutoffPsi R (R ^ 2) = R ^ 2 := by
  calc cutoffPsi R (R ^ 2) = ∫ τ in 0..(R ^ 2), (1 : ℝ) :=
        intervalIntegral.integral_congr fun τ hτ ↦
          cutoffAlpha_eq_one hR ((uIcc_of_le (sq_nonneg R) ▸ hτ).2)
    _ = R ^ 2 := by simp

private def clampSym (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma abs_clampSym_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampSym M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampSym_eq_self {M x : ℝ} (hx : |x| ≤ M) : clampSym M x = x := by
  rw [abs_le] at hx; simp [clampSym, min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clampSym_eq_of_lt {M x : ℝ} (hM : 0 ≤ M) (hx : M < |x|) :
    |clampSym M x| = M := by
  rcases lt_abs.mp hx with hpos | hneg
  · simp [clampSym, min_eq_left hpos.le, max_eq_right (by linarith : -M ≤ M), abs_of_nonneg hM]
  · simp [clampSym, min_eq_right (by linarith : x ≤ M), max_eq_left (by linarith : x ≤ -M),
      abs_of_nonneg hM]

private lemma lipschitz_clampSym (M x y : ℝ) : |clampSym M x - clampSym M y| ≤ |x - y| :=
  (abs_max_const_sub_le (-M) (min M x) (min M y)).trans (abs_min_const_sub_le M x y)

private def IsBoundedGlobalLip (f : HamState → ℝ) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B) ∧ (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * ‖x - y‖)

private lemma isBoundedGlobalLip_add {f g : HamState → ℝ}
    (hf : IsBoundedGlobalLip f) (hg : IsBoundedGlobalLip g) :
    IsBoundedGlobalLip (fun x ↦ f x + g x) := by
  rcases hf with ⟨⟨Bf, hBf0, hBf⟩, ⟨Lf, hLf0, hLf⟩⟩
  rcases hg with ⟨⟨Bg, hBg0, hBg⟩, ⟨Lg, hLg0, hLg⟩⟩
  refine ⟨⟨Bf + Bg, add_nonneg hBf0 hBg0, fun x ↦
      (abs_add_le _ _).trans (add_le_add (hBf x) (hBg x))⟩,
    ⟨Lf + Lg, add_nonneg hLf0 hLg0, fun x y ↦ ?_⟩⟩
  calc |(f x + g x) - (f y + g y)|
    _ = |(f x - f y) + (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ ≤ Lf * ‖x - y‖ + Lg * ‖x - y‖ := add_le_add (hLf x y) (hLg x y)
    _ = (Lf + Lg) * ‖x - y‖ := by ring

private lemma isBoundedGlobalLip_neg {f : HamState → ℝ} (hf : IsBoundedGlobalLip f) :
    IsBoundedGlobalLip (fun x ↦ -f x) := by
  rcases hf with ⟨⟨Bf, hBf0, hBf⟩, ⟨Lf, hLf0, hLf⟩⟩
  refine ⟨⟨Bf, hBf0, fun x ↦ by simpa using hBf x⟩, ⟨Lf, hLf0, fun x y ↦ ?_⟩⟩
  rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
  exact hLf x y

private lemma isBoundedGlobalLip_sub {f g : HamState → ℝ}
    (hf : IsBoundedGlobalLip f) (hg : IsBoundedGlobalLip g) :
    IsBoundedGlobalLip (fun x ↦ f x - g x) :=
  isBoundedGlobalLip_add hf (isBoundedGlobalLip_neg hg)

private lemma isBoundedGlobalLip_const_mul (c : ℝ) {f : HamState → ℝ}
    (hf : IsBoundedGlobalLip f) : IsBoundedGlobalLip (fun x ↦ c * f x) := by
  rcases hf with ⟨⟨Bf, hBf0, hBf⟩, ⟨Lf, hLf0, hLf⟩⟩
  refine ⟨⟨|c| * Bf, mul_nonneg (abs_nonneg c) hBf0, fun x ↦ ?_⟩,
    ⟨|c| * Lf, mul_nonneg (abs_nonneg c) hLf0, fun x y ↦ ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBf x) (abs_nonneg c)
  · rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hLf x y) (abs_nonneg c)

private lemma isBoundedGlobalLip_mul {f g : HamState → ℝ}
    (hf : IsBoundedGlobalLip f) (hg : IsBoundedGlobalLip g) :
    IsBoundedGlobalLip (fun x ↦ f x * g x) := by
  rcases hf with ⟨⟨Bf, hBf0, hBf⟩, ⟨Lf, hLf0, hLf⟩⟩
  rcases hg with ⟨⟨Bg, hBg0, hBg⟩, ⟨Lg, hLg0, hLg⟩⟩
  refine ⟨⟨Bf * Bg, mul_nonneg hBf0 hBg0, fun x ↦ ?_⟩,
    ⟨Bf * Lg + Bg * Lf, by positivity, fun x y ↦ ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul (hBf x) (hBg x) (abs_nonneg _) hBf0
  · rw [show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
    calc |f x * (g x - g y) + g y * (f x - f y)|
      _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [abs_mul, abs_mul]
      _ ≤ Bf * (Lg * ‖x - y‖) + Bg * (Lf * ‖x - y‖) :=
          add_le_add (mul_le_mul (hBf x) (hLg x y) (abs_nonneg _) hBf0)
            (mul_le_mul (hBg y) (hLf x y) (abs_nonneg _) hBg0)
      _ = (Bf * Lg + Bg * Lf) * ‖x - y‖ := by ring

private def hamDrift (R : ℝ) (x : HamState) : HamState :=
  let α := cutoffAlpha R (hamKin x.2.1 x.2.2.1 x.2.2.2)
  let v := hamVelQ x.2.1 x.2.2.1 x.2.2.2
  let ω := hamVelTheta x.2.1 x.2.2.1 x.2.2.2
  (α * v, α * ω, -x.1, -(α * (v * ω * Real.sin x.2.1)))

private lemma hamDrift_zero (R : ℝ) : hamDrift R 0 = 0 := by
  simp [hamDrift, hamVelQ, hamVelTheta, zero_div]

private lemma abs_hamDrift_omega_le {R : ℝ} (hR : 0 < R) (θ pq pθ : ℝ) :
    |cutoffAlpha R (hamKin θ pq pθ) * hamVelTheta θ pq pθ| ≤ 2 * R := by
  by_cases hhi : 2 * R ^ 2 ≤ hamKin θ pq pθ
  · rw [cutoffAlpha_eq_zero hR hhi, zero_mul, abs_zero]; linarith
  · push Not at hhi
    have hlow := hamKin_lower_bound_omega θ pq pθ
    have hω_le : |hamVelTheta θ pq pθ| ≤ 2 * R := by
      have hsq : |hamVelTheta θ pq pθ| ^ 2 = hamVelTheta θ pq pθ ^ 2 := sq_abs _
      by_contra! hgt
      have h4 : (2 * R) ^ 2 < |hamVelTheta θ pq pθ| ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      nlinarith
    rw [abs_mul, abs_of_nonneg (cutoffAlpha_nonneg R _)]
    calc cutoffAlpha R (hamKin θ pq pθ) * |hamVelTheta θ pq pθ|
      _ ≤ 1 * (2 * R) := mul_le_mul (cutoffAlpha_le_one R _) hω_le (abs_nonneg _) zero_le_one
      _ = 2 * R := one_mul _

private lemma exists_lipschitz_hamDrift {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : HamState, ‖hamDrift R x - hamDrift R y‖ ≤ L * ‖x - y‖ := by
  have hM0 : 0 ≤ 4 * R := by positivity
  let cPq : HamState → ℝ := fun x ↦ clampSym (4 * R) x.2.2.1
  let cPθ : HamState → ℝ := fun x ↦ clampSym (4 * R) x.2.2.2
  have hcPq : IsBoundedGlobalLip cPq :=
    ⟨⟨4 * R, hM0, fun _ ↦ abs_clampSym_le hM0 _⟩, ⟨1, zero_le_one, fun x y ↦ by
      rw [one_mul]; exact (lipschitz_clampSym (4 * R) x.2.2.1 y.2.2.1).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩⟩
  have hcPθ : IsBoundedGlobalLip cPθ :=
    ⟨⟨4 * R, hM0, fun _ ↦ abs_clampSym_le hM0 _⟩, ⟨1, zero_le_one, fun x y ↦ by
      rw [one_mul]; exact (lipschitz_clampSym (4 * R) x.2.2.2 y.2.2.2).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩⟩
  have hCos : IsBoundedGlobalLip (fun x : HamState ↦ Real.cos x.2.1) :=
    ⟨⟨1, zero_le_one, fun _ ↦ Real.abs_cos_le_one _⟩, ⟨1, zero_le_one, fun x y ↦ by
      rw [one_mul]; exact (abs_cos_sub_le x.2.1 y.2.1).trans
        ((le_max_left _ _).trans (le_max_right _ _))⟩⟩
  have hSin : IsBoundedGlobalLip (fun x : HamState ↦ Real.sin x.2.1) :=
    ⟨⟨1, zero_le_one, fun _ ↦ Real.abs_sin_le_one _⟩, ⟨1, zero_le_one, fun x y ↦ by
      rw [one_mul]; exact (abs_sin_sub_le x.2.1 y.2.1).trans
        ((le_max_left _ _).trans (le_max_right _ _))⟩⟩
  have hInv : IsBoundedGlobalLip (fun x : HamState ↦ (actuatorMassDet x.2.1)⁻¹) :=
    ⟨⟨1, zero_le_one, fun x ↦ by
      rw [abs_of_pos (inv_pos.mpr (actuatorMassDet_pos _))]
      exact inv_le_one_of_one_le₀ (by linarith [three_le_actuatorMassDet x.2.1])⟩,
      ⟨1, zero_le_one, fun x y ↦ by
        rw [one_mul]; exact (abs_inv_actuatorMassDet_sub_le x.2.1 y.2.1).trans
          ((le_max_left _ _).trans (le_max_right _ _))⟩⟩
  let vC : HamState → ℝ := fun x ↦ (2 * cPq x - cPθ x * Real.cos x.2.1) * (actuatorMassDet x.2.1)⁻¹
  let ωC : HamState → ℝ := fun x ↦ (2 * cPθ x - cPq x * Real.cos x.2.1) * (actuatorMassDet x.2.1)⁻¹
  let hC : HamState → ℝ := fun x ↦
    (cPq x * cPq x - cPq x * cPθ x * Real.cos x.2.1 + cPθ x * cPθ x) * (actuatorMassDet x.2.1)⁻¹
  have hvC := isBoundedGlobalLip_mul
    (isBoundedGlobalLip_sub (isBoundedGlobalLip_const_mul 2 hcPq)
      (isBoundedGlobalLip_mul hcPθ hCos)) hInv
  have hωC := isBoundedGlobalLip_mul
    (isBoundedGlobalLip_sub (isBoundedGlobalLip_const_mul 2 hcPθ)
      (isBoundedGlobalLip_mul hcPq hCos)) hInv
  have hhC := isBoundedGlobalLip_mul
    (isBoundedGlobalLip_add
      (isBoundedGlobalLip_sub (isBoundedGlobalLip_mul hcPq hcPq)
        (isBoundedGlobalLip_mul (isBoundedGlobalLip_mul hcPq hcPθ) hCos))
      (isBoundedGlobalLip_mul hcPθ hcPθ)) hInv
  let αC : HamState → ℝ := fun x ↦ cutoffAlpha R (hC x)
  have hαC : IsBoundedGlobalLip αC := by
    rcases hhC with ⟨_, ⟨Lh, hLh0, hLh⟩⟩
    refine ⟨⟨1, zero_le_one, fun x ↦ ?_⟩,
      ⟨(1 / R ^ 2) * Lh, mul_nonneg (one_div_nonneg.mpr (sq_nonneg R)) hLh0, fun x y ↦ ?_⟩⟩
    · rw [abs_of_nonneg (cutoffAlpha_nonneg R _)]; exact cutoffAlpha_le_one R _
    · exact (lipschitz_cutoffAlpha hR _ _).trans
        ((mul_le_mul_of_nonneg_left (hLh x y) (one_div_nonneg.mpr (sq_nonneg R))).trans_eq
          (by ring))
  have hα0_out : ∀ x : HamState, ¬ (|x.2.2.1| ≤ 4 * R ∧ |x.2.2.2| ≤ 4 * R) →
      cutoffAlpha R (hamKin x.2.1 x.2.2.1 x.2.2.2) = 0 ∧ αC x = 0 := by
    intro x hnot
    have hout : 4 * R < |x.2.2.1| ∨ 4 * R < |x.2.2.2| := by by_contra! hh; exact hnot hh
    have hraw : 2 * R ^ 2 ≤ hamKin x.2.1 x.2.2.1 x.2.2.2 := by
      have hlow := hamKin_lower_bound_momenta x.2.1 x.2.2.1 x.2.2.2
      rcases hout with h1 | h2
      · have hsq : (4 * R) ^ 2 < |x.2.2.1| ^ 2 := pow_lt_pow_left₀ h1 hM0 two_ne_zero
        rw [sq_abs] at hsq; nlinarith [sq_nonneg x.2.2.2]
      · have hsq : (4 * R) ^ 2 < |x.2.2.2| ^ 2 := pow_lt_pow_left₀ h2 hM0 two_ne_zero
        rw [sq_abs] at hsq; nlinarith [sq_nonneg x.2.2.1]
    have hcl : 2 * R ^ 2 ≤ hC x := by
      have hlow := hamKin_lower_bound_momenta x.2.1 (cPq x) (cPθ x)
      have hhC_eq : hC x = hamKin x.2.1 (cPq x) (cPθ x) := by
        simp only [hC, hamKin, div_eq_mul_inv, sq]
      rw [hhC_eq]
      rcases hout with h1 | h2
      · have hsq : cPq x ^ 2 = 16 * R ^ 2 := by
          rw [← sq_abs, abs_clampSym_eq_of_lt hM0 h1]; ring
        nlinarith [sq_nonneg (cPθ x)]
      · have hsq : cPθ x ^ 2 = 16 * R ^ 2 := by
          rw [← sq_abs, abs_clampSym_eq_of_lt hM0 h2]; ring
        nlinarith [sq_nonneg (cPq x)]
    exact ⟨cutoffAlpha_eq_zero hR hraw, cutoffAlpha_eq_zero hR hcl⟩
  have hα_eq : ∀ x : HamState, cutoffAlpha R (hamKin x.2.1 x.2.2.1 x.2.2.2) = αC x := fun x ↦ by
    by_cases hin : |x.2.2.1| ≤ 4 * R ∧ |x.2.2.2| ≤ 4 * R
    · simp only [αC, hC, cPq, cPθ, clampSym_eq_self hin.1, clampSym_eq_self hin.2,
        hamKin, div_eq_mul_inv, sq]
    · exact (hα0_out x hin).1.trans (hα0_out x hin).2.symm
  have hf1_eq : ∀ x : HamState, (hamDrift R x).1 = αC x * vC x := fun x ↦ by
    by_cases hin : |x.2.2.1| ≤ 4 * R ∧ |x.2.2.2| ≤ 4 * R
    · simp only [hamDrift, hα_eq x, vC, cPq, cPθ, clampSym_eq_self hin.1,
        clampSym_eq_self hin.2, hamVelQ, div_eq_mul_inv]
    · simp only [hamDrift, (hα0_out x hin).1, (hα0_out x hin).2, zero_mul]
  have hf2_eq : ∀ x : HamState, (hamDrift R x).2.1 = αC x * ωC x := fun x ↦ by
    by_cases hin : |x.2.2.1| ≤ 4 * R ∧ |x.2.2.2| ≤ 4 * R
    · simp only [hamDrift, hα_eq x, ωC, cPq, cPθ, clampSym_eq_self hin.1,
        clampSym_eq_self hin.2, hamVelTheta, div_eq_mul_inv]
    · simp only [hamDrift, (hα0_out x hin).1, (hα0_out x hin).2, zero_mul]
  have hf4_eq : ∀ x : HamState,
      (hamDrift R x).2.2.2 = -(αC x * (vC x * ωC x * Real.sin x.2.1)) := fun x ↦ by
    by_cases hin : |x.2.2.1| ≤ 4 * R ∧ |x.2.2.2| ≤ 4 * R
    · simp only [hamDrift, hα_eq x, vC, ωC, cPq, cPθ, clampSym_eq_self hin.1,
        clampSym_eq_self hin.2, hamVelQ, hamVelTheta, div_eq_mul_inv]
    · simp only [hamDrift, (hα0_out x hin).1, (hα0_out x hin).2, zero_mul, neg_zero]
  rcases isBoundedGlobalLip_mul hαC hvC with ⟨_, ⟨L₁, hL₁0, hL₁⟩⟩
  rcases isBoundedGlobalLip_mul hαC hωC with ⟨_, ⟨L₂, hL₂0, hL₂⟩⟩
  rcases isBoundedGlobalLip_neg
    (isBoundedGlobalLip_mul hαC (isBoundedGlobalLip_mul (isBoundedGlobalLip_mul hvC hωC) hSin))
    with ⟨_, ⟨L₄, hL₄0, hL₄⟩⟩
  let L := max 1 (max L₁ (max L₂ L₄))
  refine ⟨L, by positivity, fun x y ↦ ?_⟩
  have h1 : |(hamDrift R x).1 - (hamDrift R y).1| ≤ L * ‖x - y‖ := by
    rw [hf1_eq x, hf1_eq y]
    exact (hL₁ x y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have h2 : |(hamDrift R x).2.1 - (hamDrift R y).2.1| ≤ L * ‖x - y‖ := by
    rw [hf2_eq x, hf2_eq y]
    exact (hL₂ x y).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
  have h3 : |(hamDrift R x).2.2.1 - (hamDrift R y).2.2.1| ≤ L * ‖x - y‖ := by
    have heq : |(hamDrift R x).2.2.1 - (hamDrift R y).2.2.1| = |x.1 - y.1| := by
      simp only [hamDrift]; rw [show -x.1 - -y.1 = -(x.1 - y.1) by ring, abs_neg]
    rw [heq]
    calc |x.1 - y.1| ≤ ‖x - y‖ := le_max_left _ _
      _ = 1 * ‖x - y‖ := (one_mul _).symm
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h4 : |(hamDrift R x).2.2.2 - (hamDrift R y).2.2.2| ≤ L * ‖x - y‖ := by
    rw [hf4_eq x, hf4_eq y]
    exact (hL₄ x y).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
  exact max_le h1 (max_le h2 (max_le h3 h4))

private def embedHam1 : ℝ →L[ℝ] HamState := ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ × ℝ)

private def embedHam2 : ℝ →L[ℝ] HamState :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))

private def embedHam3 : ℝ →L[ℝ] HamState :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)).comp
    ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))

private def embedHamForcing : ℝ →L[ℝ] HamState :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)).comp
    ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))

private lemma isCaratheodoryLipschitzOn_hamField {a b R L : ℝ} (hab : a ≤ b) (hL0 : 0 ≤ L)
    (hLip : ∀ x y : HamState, ‖hamDrift R x - hamDrift R y‖ ≤ L * ‖x - y‖)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Icc a b)) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ hamDrift R x + embedHamForcing (u t)) a b
      (fun _ ↦ L) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL0, fun x ↦ ?_, ?_, Eventually.of_forall fun t x y ↦ ?_⟩
  · exact aestronglyMeasurable_const.add
      (embedHamForcing.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  · change Integrable (fun t ↦ hamDrift R 0 + embedHamForcing (u t)) (volume.restrict (Icc a b))
    simpa only [hamDrift_zero, zero_add] using embedHamForcing.integrable_comp hu
  · simpa only [add_sub_add_right_eq_sub] using hLip x y

private lemma hasDerivAt_hamKin {θ pq pθ : ℝ → ℝ} {t dθ dpq dpθ : ℝ}
    (hθ : HasDerivAt θ dθ t) (hpq : HasDerivAt pq dpq t) (hpθ : HasDerivAt pθ dpθ t) :
    HasDerivAt (fun s ↦ hamKin (θ s) (pq s) (pθ s))
      (hamVelQ (θ t) (pq t) (pθ t) * dpq +
        hamVelTheta (θ t) (pq t) (pθ t) * dpθ +
        hamVelQ (θ t) (pq t) (pθ t) * hamVelTheta (θ t) (pq t) (pθ t) *
          Real.sin (θ t) * dθ) t := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * dθ) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hnum_raw := ((hpq.mul hpq).sub ((hpq.mul hpθ).mul hcos)).add (hpθ.mul hpθ)
  have hnum : HasDerivAt (fun s ↦ pq s ^ 2 - pq s * pθ s * Real.cos (θ s) + pθ s ^ 2)
      ((dpq * pq t + pq t * dpq) -
        ((dpq * pθ t + pq t * dpθ) * Real.cos (θ t) +
          pq t * pθ t * (-Real.sin (θ t) * dθ)) +
        (dpθ * pθ t + pθ t * dpθ)) t :=
    hnum_raw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [sq])
  have hden_raw := (hasDerivAt_const t (4 : ℝ)).sub (hcos.mul hcos)
  have hden : HasDerivAt (fun s ↦ actuatorMassDet (θ s))
      (0 - ((-Real.sin (θ t) * dθ) * Real.cos (θ t) +
        Real.cos (θ t) * (-Real.sin (θ t) * dθ))) t :=
    hden_raw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [actuatorMassDet_def, sq])
  have hne := actuatorMassDet_ne_zero (θ t)
  refine (hnum.div hden hne).congr_deriv ?_
  simp only [hamVelQ, hamVelTheta]
  field_simp [hne]
  rw [actuatorMassDet_def]
  ring

/-- Global Carathéodory existence on `[0, T]` (`0 ≤ T`): for every integrable input signal `u` on
`[0, T]`, the nonlinear rotational/translational proof-mass actuator admits an absolutely continuous
Carathéodory trajectory `(q, v, θ, ω)` starting from rest. -/
theorem exists_isActuatorCaratheodorySol {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Set.Icc 0 T)) :
    ∃ q v θ ω : ℝ → ℝ, IsActuatorCaratheodorySol T u q v θ ω := by
  let I : ℝ := ∫ s in Icc 0 T, |u s|
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  let R : ℝ := 3 * I + 1
  have hR_pos : 0 < R := by linarith
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_hamDrift hR_pos
  let f : ℝ → HamState → HamState := fun t x ↦ hamDrift R x + embedHamForcing (u t)
  have hf_lip := isCaratheodoryLipschitzOn_hamField hT hL0 hLip hu
  let x : ℝ → HamState := hf_lip.forwardSol 0
  let q : ℝ → ℝ := fun t ↦ (x t).1
  let θ : ℝ → ℝ := fun t ↦ (x t).2.1
  let pq : ℝ → ℝ := fun t ↦ (x t).2.2.1
  let pθ : ℝ → ℝ := fun t ↦ (x t).2.2.2
  have hx0 : x 0 = 0 := hf_lip.forwardSol_initial 0
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    hf_lip.absolutelyContinuousOnInterval_forwardSol 0
  have hq_ac : AbsolutelyContinuousOnInterval q 0 T :=
    LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hx_ac
  have h2_ac : AbsolutelyContinuousOnInterval (fun t ↦ (x t).2) 0 T :=
    LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval hx_ac
  have hθ_ac : AbsolutelyContinuousOnInterval θ 0 T :=
    LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval h2_ac
  have h3_ac : AbsolutelyContinuousOnInterval (fun t ↦ (x t).2.2) 0 T :=
    LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval h2_ac
  have hpq_ac : AbsolutelyContinuousOnInterval pq 0 T :=
    LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval h3_ac
  have hpθ_ac : AbsolutelyContinuousOnInterval pθ 0 T :=
    LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval h3_ac
  have hcos_ac : AbsolutelyContinuousOnInterval (Real.cos ∘ θ) 0 T :=
    lipschitzWith_cos_one.comp_absolutelyContinuousOnInterval hθ_ac
  have hdet_ac : AbsolutelyContinuousOnInterval (fun t ↦ actuatorMassDet (θ t)) 0 T :=
    (((LipschitzWith.const (4 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).sub
      (hcos_ac.mul hcos_ac)).congr fun t _ ↦ by simp [actuatorMassDet_def, sq]
  have hkin_ac : AbsolutelyContinuousOnInterval (fun t ↦ hamKin (θ t) (pq t) (pθ t)) 0 T :=
    ((((hpq_ac.mul hpq_ac).sub ((hpq_ac.mul hpθ_ac).mul hcos_ac)).add (hpθ_ac.mul hpθ_ac)).div
      hdet_ac fun t _ ↦ actuatorMassDet_ne_zero (θ t)).congr fun t _ ↦ by simp [hamKin, sq]
  let HR : ℝ → ℝ := fun t ↦ (1 / 2) * q t ^ 2 + cutoffPsi R (hamKin (θ t) (pq t) (pθ t))
  have hHR_ac : AbsolutelyContinuousOnInterval HR 0 T :=
    (((hq_ac.mul hq_ac).const_mul (1 / 2)).add
      ((lipschitzWith_cutoffPsi R).comp_absolutelyContinuousOnInterval hkin_ac)).congr fun t _ ↦ by
      simp [HR, sq]
  let ωTrunc : ℝ → ℝ := fun t ↦
    cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) * hamVelTheta (θ t) (pq t) (pθ t)
  have hωTrunc_cont : ContinuousOn ωTrunc (Icc 0 T) := by
    have hkc : ContinuousOn (fun t ↦ hamKin (θ t) (pq t) (pθ t)) (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hkin_ac.continuousOn
    have hθc : ContinuousOn θ (Icc 0 T) := by simpa only [uIcc_of_le hT] using hθ_ac.continuousOn
    have hpqc : ContinuousOn pq (Icc 0 T) := by simpa only [uIcc_of_le hT] using hpq_ac.continuousOn
    have hpθc : ContinuousOn pθ (Icc 0 T) := by simpa only [uIcc_of_le hT] using hpθ_ac.continuousOn
    have hcosc := Real.continuous_cos.comp_continuousOn hθc
    have hωc : ContinuousOn (fun t ↦ hamVelTheta (θ t) (pq t) (pθ t)) (Icc 0 T) :=
      (((continuousOn_const (c := (2 : ℝ))).mul hpθc).sub (hpqc.mul hcosc)).div
        ((continuousOn_const (c := (4 : ℝ))).sub (hcosc.pow 2)) fun t _ ↦ actuatorMassDet_ne_zero _
    exact ((continuous_cutoffAlpha R).comp_continuousOn hkc).mul hωc
  have huω_int : IntegrableOn (fun t ↦ u t * ωTrunc t) (Icc 0 T) :=
    integrableOn_mul_continuousOn_Icc hu hωTrunc_cont
  have hx_ae := hf_lip.ae_hasDerivAt_forwardSol 0
  have hHR_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt HR (u t * ωTrunc t) t := by
    refine hx_ae.mono fun t hxt ↦ ?_
    have hqd : HasDerivAt q (f t (x t)).1 t := hxt.fst
    have hθd : HasDerivAt θ (f t (x t)).2.1 t := hxt.snd.fst
    have hpqd : HasDerivAt pq (f t (x t)).2.2.1 t := hxt.snd.snd.fst
    have hpθd : HasDerivAt pθ (f t (x t)).2.2.2 t := hxt.snd.snd.snd
    have hkind := hasDerivAt_hamKin hθd hpqd hpθd
    have hpsid := (hasDerivAt_cutoffPsi R (hamKin (θ t) (pq t) (pθ t))).comp t hkind
    have hraw := ((hqd.mul hqd).const_mul (1 / 2)).add hpsid
    have hHRd : HasDerivAt HR
        ((1 / 2) * ((f t (x t)).1 * q t + q t * (f t (x t)).1) +
          cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) *
            (hamVelQ (θ t) (pq t) (pθ t) * (f t (x t)).2.2.1 +
              hamVelTheta (θ t) (pq t) (pθ t) * (f t (x t)).2.2.2 +
              hamVelQ (θ t) (pq t) (pθ t) * hamVelTheta (θ t) (pq t) (pθ t) *
                Real.sin (θ t) * (f t (x t)).2.1)) t :=
      hraw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [HR, sq])
    refine hHRd.congr_deriv ?_
    simp only [f, hamDrift, embedHamForcing, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, Prod.fst_add, Prod.snd_add, add_zero,
      q, θ, pq, pθ, ωTrunc]
    ring
  have hHR_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT huω_int).mp ⟨hHR_ac, hHR_ae⟩
  have hHR0 : HR 0 = 0 := by simp [HR, q, θ, pq, pθ, hx0, hamKin, zero_div, cutoffPsi_zero]
  have hα_one : ∀ t ∈ Icc 0 T, cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) = 1 := by
    intro t ht
    have hHR_le : HR t ≤ 2 * R * I := by
      have heq := hHR_eq t ht
      rw [hHR0, zero_add, intervalIntegral.integral_of_le ht.1,
        ← integral_Icc_eq_integral_Ioc] at heq
      rw [heq]
      have huω_sub : IntegrableOn (fun s ↦ u s * ωTrunc s) (Icc 0 t) :=
        huω_int.mono_set (Icc_subset_Icc_right ht.2)
      have hu_t : IntegrableOn (fun s ↦ |u s|) (Icc 0 t) :=
        (hu.mono_set (Icc_subset_Icc_right ht.2)).norm
      calc
        (∫ s in Icc 0 t, u s * ωTrunc s)
          ≤ ∫ s in Icc 0 t, |u s * ωTrunc s| :=
            integral_mono huω_sub huω_sub.norm fun _ ↦ le_abs_self _
        _ ≤ ∫ s in Icc 0 t, |u s| * (2 * R) := by
            refine setIntegral_mono_on huω_sub.norm (hu_t.mul_const (2 * R))
              measurableSet_Icc fun s _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_hamDrift_omega_le hR_pos _ _ _) (abs_nonneg _)
        _ = (∫ s in Icc 0 t, |u s|) * (2 * R) := integral_mul_const _ _
        _ ≤ I * (2 * R) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact setIntegral_mono_set hu.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
        _ = 2 * R * I := by ring
    have hpsi_lt : cutoffPsi R (hamKin (θ t) (pq t) (pθ t)) < cutoffPsi R (R ^ 2) := by
      have h1 : cutoffPsi R (hamKin (θ t) (pq t) (pθ t)) ≤ HR t := by
        simp only [HR]; nlinarith [sq_nonneg (q t)]
      have h2 : 2 * R * I < R ^ 2 := by
        have hid : R ^ 2 - 2 * R * I = (3 * I + 1) * (I + 1) := by simp only [R]; ring
        nlinarith
      rw [cutoffPsi_sq hR_pos]; linarith
    have hkin_le : hamKin (θ t) (pq t) (pθ t) ≤ R ^ 2 := by
      by_contra! hgt
      exact not_le_of_gt hpsi_lt (monotone_cutoffPsi R hgt.le)
    exact cutoffAlpha_eq_one hR_pos hkin_le
  let v : ℝ → ℝ := fun t ↦ hamVelQ (θ t) (pq t) (pθ t)
  let ω : ℝ → ℝ := fun t ↦ hamVelTheta (θ t) (pq t) (pθ t)
  have hv_ac : AbsolutelyContinuousOnInterval v 0 T :=
    ((((hpq_ac.const_mul 2).sub (hpθ_ac.mul hcos_ac)).div hdet_ac)
      fun t _ ↦ actuatorMassDet_ne_zero _).congr fun t _ ↦ by simp [v, hamVelQ]
  have hω_ac : AbsolutelyContinuousOnInterval ω 0 T :=
    ((((hpθ_ac.const_mul 2).sub (hpq_ac.mul hcos_ac)).div hdet_ac)
      fun t _ ↦ actuatorMassDet_ne_zero _).congr fun t _ ↦ by simp [ω, hamVelTheta]
  refine ⟨q, v, θ, ω, hq_ac, hv_ac, hθ_ac, hω_ac, by simp [q, hx0],
    by simp [v, θ, pq, pθ, hx0, hamVelQ, zero_div], by simp [θ, hx0],
    by simp [ω, θ, pq, pθ, hx0, hamVelTheta, zero_div], ?_⟩
  have hv_diff : ∀ᵐ t ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ v t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hv_ac.ae_differentiableAt.mono fun t ht hmem ↦ ht (uIcc_of_le hT ▸ hmem)
  have hω_diff : ∀ᵐ t ∂volume.restrict (Icc 0 T), DifferentiableAt ℝ ω t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hω_ac.ae_differentiableAt.mono fun t ht hmem ↦ ht (uIcc_of_le hT ▸ hmem)
  filter_upwards [hx_ae, hv_diff, hω_diff, ae_restrict_mem measurableSet_Icc]
    with t hxt hvd_at hωd_at ht
  have hαt : cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) = 1 := hα_one t ht
  have hqd₀ : HasDerivAt q (f t (x t)).1 t := hxt.fst
  have hθd₀ : HasDerivAt θ (f t (x t)).2.1 t := hxt.snd.fst
  have hpqd₀ : HasDerivAt pq (f t (x t)).2.2.1 t := hxt.snd.snd.fst
  have hpθd₀ : HasDerivAt pθ (f t (x t)).2.2.2 t := hxt.snd.snd.snd
  have hqd : HasDerivAt q (v t) t := hqd₀.congr_deriv (by
    simp [f, hamDrift, embedHamForcing, hαt, v, θ, pq, pθ])
  have hθd : HasDerivAt θ (ω t) t := hθd₀.congr_deriv (by
    simp [f, hamDrift, embedHamForcing, hαt, ω, θ, pq, pθ])
  have hpqd : HasDerivAt pq (-q t) t := hpqd₀.congr_deriv (by
    simp [f, hamDrift, embedHamForcing, q])
  have hpθd : HasDerivAt pθ (-(v t * ω t * Real.sin (θ t)) + u t) t :=
    hpθd₀.congr_deriv (by simp [f, hamDrift, embedHamForcing, hαt, v, ω, θ, pq, pθ])
  let qdd := deriv v t
  let θdd := deriv ω t
  have hvd : HasDerivAt v qdd t := hvd_at.hasDerivAt
  have hωd : HasDerivAt ω θdd t := hωd_at.hasDerivAt
  have hcosd : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * ω t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθd
  have hpq_id : ∀ s, 2 * v s + ω s * Real.cos (θ s) = pq s := fun s ↦
    ((actuatorMassMatrix_eq_iff (θ s) (v s) (ω s) (pq s) (pθ s)).mpr ⟨rfl, rfl⟩).1
  have hpθ_id : ∀ s, 2 * ω s + v s * Real.cos (θ s) = pθ s := fun s ↦
    ((actuatorMassMatrix_eq_iff (θ s) (v s) (ω s) (pq s) (pθ s)).mpr ⟨rfl, rfl⟩).2
  have hpqd' : HasDerivAt pq
      (2 * qdd + (θdd * Real.cos (θ t) + ω t * (-Real.sin (θ t) * ω t))) t :=
    ((hvd.const_mul 2).add (hωd.mul hcosd)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hpq_id s).symm)
  have hpθd' : HasDerivAt pθ
      (2 * θdd + (qdd * Real.cos (θ t) + v t * (-Real.sin (θ t) * ω t))) t :=
    ((hωd.const_mul 2).add (hvd.mul hcosd)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hpθ_id s).symm)
  exact ⟨hqd, hθd, qdd, θdd, hvd, hωd,
    by linarith [hpqd'.unique hpqd], by linarith [hpθd'.unique hpθd]⟩

/-- Global classical `C²` existence on `[0, T]` (`0 < T`): for every continuous input `u` on
`[0, T]`, there exist `q, θ : ℝ → ℝ` satisfying `IsActuatorClassicalSol T u q θ`. -/
theorem exists_isActuatorClassicalSol {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) :
    ∃ q θ : ℝ → ℝ, IsActuatorClassicalSol T u q θ := by
  obtain ⟨q, v, θ, ω, hsol⟩ := exists_isActuatorCaratheodorySol hT.le hu.integrableOn_Icc
  exact ⟨q, θ, hsol.isActuatorClassicalSol hT hu⟩

private def toHamCurve (q v θ ω : ℝ → ℝ) (t : ℝ) : HamState :=
  (q t, θ t, 2 * v t + ω t * Real.cos (θ t), 2 * ω t + v t * Real.cos (θ t))

private lemma toHamCurve_isIntegralSol {T τ R L : ℝ} (h0τ : 0 ≤ τ) (hτT : τ ≤ T)
    (hR : 0 < R) (hL0 : 0 ≤ L)
    (hLip : ∀ x y : HamState, ‖hamDrift R x - hamDrift R y‖ ≤ L * ‖x - y‖)
    {u u_ref q v θ ω : ℝ → ℝ} (hu_ref : IntegrableOn u_ref (Icc 0 τ))
    (hueq : u =ᵐ[volume.restrict (Icc 0 τ)] u_ref)
    (hsol : IsActuatorCaratheodorySol T u q v θ ω)
    (hbound : ∀ t ∈ Icc 0 τ,
      hamKin (θ t) (2 * v t + ω t * Real.cos (θ t)) (2 * ω t + v t * Real.cos (θ t)) ≤ R ^ 2) :
    ContinuousOn (toHamCurve q v θ ω) (Icc 0 τ) ∧
      ∀ t ∈ Icc 0 τ, toHamCurve q v θ ω t =
        0 + ∫ s in 0..t,
          (hamDrift R (toHamCurve q v θ ω s) + embedHamForcing (u_ref s)) := by
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have huIcc : uIcc 0 τ ⊆ uIcc 0 T := by
    rw [uIcc_of_le h0τ, uIcc_of_le (h0τ.trans hτT)]; exact hsub
  rcases hsol with ⟨hq_ac, hv_ac, hθ_ac, hω_ac, hq0, hv0, hθ0, hω0, hae⟩
  have hq_τ := hq_ac.mono huIcc
  have hv_τ := hv_ac.mono huIcc
  have hθ_τ := hθ_ac.mono huIcc
  have hω_τ := hω_ac.mono huIcc
  have hcos_τ := lipschitzWith_cos_one.comp_absolutelyContinuousOnInterval hθ_τ
  let pq : ℝ → ℝ := fun t ↦ 2 * v t + ω t * Real.cos (θ t)
  let pθ : ℝ → ℝ := fun t ↦ 2 * ω t + v t * Real.cos (θ t)
  have hpq_τ : AbsolutelyContinuousOnInterval pq 0 τ :=
    ((hv_τ.const_mul 2).add (hω_τ.mul hcos_τ)).congr fun _ _ ↦ rfl
  have hpθ_τ : AbsolutelyContinuousOnInterval pθ 0 τ :=
    ((hω_τ.const_mul 2).add (hv_τ.mul hcos_τ)).congr fun _ _ ↦ rfl
  let x := toHamCurve q v θ ω
  have hx_ac : AbsolutelyContinuousOnInterval x 0 τ :=
    ((((embedHam1.lipschitzWith.comp_absolutelyContinuousOnInterval hq_τ).add
      (embedHam2.lipschitzWith.comp_absolutelyContinuousOnInterval hθ_τ)).add
      (embedHam3.lipschitzWith.comp_absolutelyContinuousOnInterval hpq_τ)).add
      (embedHamForcing.lipschitzWith.comp_absolutelyContinuousOnInterval hpθ_τ)).congr fun t _ ↦ by
      simp [x, toHamCurve, pq, pθ, embedHam1, embedHam2, embedHam3, embedHamForcing]
  have hx_cont : ContinuousOn x (Icc 0 τ) := by simpa only [uIcc_of_le h0τ] using hx_ac.continuousOn
  have hf_lip := isCaratheodoryLipschitzOn_hamField h0τ hL0 hLip hu_ref
  have hf_int := hf_lip.integrableOn_comp hx_cont
  have hx0 : x 0 = 0 := by simp [x, toHamCurve, hq0, hv0, hθ0, hω0]
  refine ⟨hx_cont, ?_⟩
  rw [← hx0]
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h0τ hf_int).mp ⟨hx_ac, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae, hueq,
    ae_restrict_mem measurableSet_Icc] with t ⟨hqd, hθd, qdd, θdd, hvd, hωd, heq₁, heq₂⟩ hut ht
  have hcosd : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * ω t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθd
  let dpq := 2 * qdd + (θdd * Real.cos (θ t) + ω t * (-Real.sin (θ t) * ω t))
  let dpθ := 2 * θdd + (qdd * Real.cos (θ t) + v t * (-Real.sin (θ t) * ω t))
  have hpqd : HasDerivAt pq dpq t :=
    ((hvd.const_mul 2).add (hωd.mul hcosd)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hpθd : HasDerivAt pθ dpθ t :=
    ((hωd.const_mul 2).add (hvd.mul hcosd)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hraw := (((embedHam1.hasFDerivAt.comp_hasDerivAt t hqd).add
    (embedHam2.hasFDerivAt.comp_hasDerivAt t hθd)).add
    (embedHam3.hasFDerivAt.comp_hasDerivAt t hpqd)).add
    (embedHamForcing.hasFDerivAt.comp_hasDerivAt t hpθd)
  have hxd : HasDerivAt x
      (embedHam1 (v t) + embedHam2 (ω t) + embedHam3 dpq + embedHamForcing dpθ) t :=
    hraw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [x, toHamCurve, pq, pθ, embedHam1, embedHam2, embedHam3, embedHamForcing])
  have hvel := hamVel_of_momenta (θ t) (v t) (ω t)
  have hαt : cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) = 1 :=
    cutoffAlpha_eq_one hR (hbound t ht)
  refine hxd.congr_deriv ?_
  have hd3 : dpq = -q t := by simp only [dpq]; linarith [heq₁]
  have hd4 : dpθ = -(v t * ω t * Real.sin (θ t)) + u_ref t := by
    simp only [dpθ]; linarith [heq₂, hut]
  simp only [embedHam1, embedHam2, embedHam3, embedHamForcing, hamDrift, x, toHamCurve,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add]
  change (v t, ω t, dpq, dpθ) = (cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) *
    hamVelQ (θ t) (pq t) (pθ t), cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) *
    hamVelTheta (θ t) (pq t) (pθ t), -q t,
    -(cutoffAlpha R (hamKin (θ t) (pq t) (pθ t)) *
      (hamVelQ (θ t) (pq t) (pθ t) * hamVelTheta (θ t) (pq t) (pθ t) * Real.sin (θ t))) + u_ref t)
  rw [hd3, hd4, hαt, one_mul, one_mul, one_mul]
  dsimp only [pq, pθ]
  rw [hvel.1, hvel.2]

/-- Causal uniqueness of Carathéodory trajectories: if two integrable inputs `u₁` and `u₂` agree
almost everywhere on `[0, τ]` (`0 ≤ τ ≤ T`), then their state trajectories `(q, v, θ, ω)` coincide
everywhere on `[0, τ]`. -/
theorem IsActuatorCaratheodorySol.eqOn_of_ae_eq {T τ : ℝ} (h0τ : 0 ≤ τ) (hτT : τ ≤ T)
    {u₁ u₂ q₁ v₁ θ₁ ω₁ q₂ v₂ θ₂ ω₂ : ℝ → ℝ}
    (hu₁ : IntegrableOn u₁ (Set.Icc 0 T)) (_hu₂ : IntegrableOn u₂ (Set.Icc 0 T))
    (hsol₁ : IsActuatorCaratheodorySol T u₁ q₁ v₁ θ₁ ω₁)
    (hsol₂ : IsActuatorCaratheodorySol T u₂ q₂ v₂ θ₂ ω₂)
    (hueq : u₁ =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 τ)] u₂) :
    Set.EqOn q₁ q₂ (Set.Icc 0 τ) ∧
      Set.EqOn v₁ v₂ (Set.Icc 0 τ) ∧
      Set.EqOn θ₁ θ₂ (Set.Icc 0 τ) ∧
      Set.EqOn ω₁ ω₂ (Set.Icc 0 τ) := by
  have hT : 0 ≤ T := h0τ.trans hτT
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have hv₁_c : ContinuousOn v₁ (Icc 0 τ) :=
    (by simpa only [uIcc_of_le hT] using hsol₁.2.1.continuousOn : ContinuousOn v₁ _).mono hsub
  have hω₁_c : ContinuousOn ω₁ (Icc 0 τ) :=
    (by simpa only [uIcc_of_le hT] using hsol₁.2.2.2.1.continuousOn : ContinuousOn ω₁ _).mono hsub
  have hv₂_c : ContinuousOn v₂ (Icc 0 τ) :=
    (by simpa only [uIcc_of_le hT] using hsol₂.2.1.continuousOn : ContinuousOn v₂ _).mono hsub
  have hω₂_c : ContinuousOn ω₂ (Icc 0 τ) :=
    (by simpa only [uIcc_of_le hT] using hsol₂.2.2.2.1.continuousOn : ContinuousOn ω₂ _).mono hsub
  obtain ⟨Bv₁, hBv₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hv₁_c
  obtain ⟨Bω₁, hBω₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hω₁_c
  obtain ⟨Bv₂, hBv₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv₂_c
  obtain ⟨Bω₂, hBω₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hω₂_c
  let B : ℝ := max 1 (max (max Bv₁ Bω₁) (max Bv₂ Bω₂))
  let R : ℝ := 2 * B + 1
  have hB1 : 1 ≤ B := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hkin_bound : ∀ (v θ ω : ℝ), |v| ≤ B → |ω| ≤ B →
      hamKin θ (2 * v + ω * Real.cos θ) (2 * ω + v * Real.cos θ) ≤ R ^ 2 := by
    intro v θ ω hvB hωB
    have hvel := hamVel_of_momenta θ v ω
    rw [hamKin_eq_vel_form, hvel.1, hvel.2]
    have hv2 : v ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
    have hω2 : ω ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ω]
    have hvw : v * ω * Real.cos θ ≤ B ^ 2 := by
      have habs : |v * ω * Real.cos θ| ≤ B ^ 2 := by
        rw [abs_mul, abs_mul]
        calc |v| * |ω| * |Real.cos θ|
          ≤ |v| * |ω| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by positivity)
          _ ≤ B * B := by nlinarith [abs_nonneg v, abs_nonneg ω]
          _ = B ^ 2 := (sq B).symm
      exact (le_abs_self _).trans habs
    simp only [R]; nlinarith
  have hb₁ : ∀ t ∈ Icc 0 τ,
      hamKin (θ₁ t) (2 * v₁ t + ω₁ t * Real.cos (θ₁ t))
        (2 * ω₁ t + v₁ t * Real.cos (θ₁ t)) ≤ R ^ 2 := fun t ht ↦
    hkin_bound _ _ _
      ((hBv₁ t ht).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      ((hBω₁ t ht).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hb₂ : ∀ t ∈ Icc 0 τ,
      hamKin (θ₂ t) (2 * v₂ t + ω₂ t * Real.cos (θ₂ t))
        (2 * ω₂ t + v₂ t * Real.cos (θ₂ t)) ≤ R ^ 2 := fun t ht ↦
    hkin_bound _ _ _
      ((hBv₂ t ht).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      ((hBω₂ t ht).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_hamDrift hR_pos
  have hu₁_τ : IntegrableOn u₁ (Icc 0 τ) := hu₁.mono_set hsub
  have hf_lip := isCaratheodoryLipschitzOn_hamField h0τ hL0 hLip hu₁_τ
  obtain ⟨hx₁_c, hx₁_sol⟩ := toHamCurve_isIntegralSol h0τ hτT hR_pos hL0 hLip hu₁_τ
    Filter.EventuallyEq.rfl hsol₁ hb₁
  obtain ⟨hx₂_c, hx₂_sol⟩ := toHamCurve_isIntegralSol h0τ hτT hR_pos hL0 hLip hu₁_τ
    hueq.symm hsol₂ hb₂
  have heq₁ := hf_lip.eqOn_forwardSol_of_eq_add_intervalIntegral hx₁_c hx₁_sol
  have heq₂ := hf_lip.eqOn_forwardSol_of_eq_add_intervalIntegral hx₂_c hx₂_sol
  have hx_eq : EqOn (toHamCurve q₁ v₁ θ₁ ω₁) (toHamCurve q₂ v₂ θ₂ ω₂) (Icc 0 τ) :=
    fun t ht ↦ (heq₁ ht).trans (heq₂ ht).symm
  have hq_eq : EqOn q₁ q₂ (Icc 0 τ) := fun t ht ↦ congrArg Prod.fst (hx_eq ht)
  have hθ_eq : EqOn θ₁ θ₂ (Icc 0 τ) := fun t ht ↦ congrArg (fun z ↦ z.2.1) (hx_eq ht)
  have hvω_eq : ∀ t ∈ Icc 0 τ, v₁ t = v₂ t ∧ ω₁ t = ω₂ t := by
    intro t ht
    have hpq_eq : 2 * v₁ t + ω₁ t * Real.cos (θ₁ t) = 2 * v₂ t + ω₂ t * Real.cos (θ₂ t) :=
      congrArg (fun z ↦ z.2.2.1) (hx_eq ht)
    have hpθ_eq : 2 * ω₁ t + v₁ t * Real.cos (θ₁ t) = 2 * ω₂ t + v₂ t * Real.cos (θ₂ t) :=
      congrArg (fun z ↦ z.2.2.2) (hx_eq ht)
    rw [hθ_eq ht] at hpq_eq hpθ_eq
    have hi₁ := (actuatorMassMatrix_eq_iff (θ₂ t) (v₁ t) (ω₁ t) _ _).mp ⟨hpq_eq, hpθ_eq⟩
    have hi₂ := (actuatorMassMatrix_eq_iff (θ₂ t) (v₂ t) (ω₂ t) _ _).mp ⟨rfl, rfl⟩
    exact ⟨hi₁.1.trans hi₂.1.symm, hi₁.2.trans hi₂.2.symm⟩
  exact ⟨hq_eq, fun t ht ↦ (hvω_eq t ht).1, hθ_eq, fun t ht ↦ (hvω_eq t ht).2⟩

/-! ### The true input-output operator `actuatorTrueOp` on `ContFiniteSignal T ℝ` -/

/-- Every square-integrable signal `u : ContFiniteSignal T ℝ` on the finite-measure interval
`[0, T]` is Lebesgue integrable on `[0, T]`. -/
theorem integrableOn_of_contFiniteSignal {T : ℝ} (u : ContFiniteSignal T ℝ) :
    IntegrableOn u (Set.Icc 0 T) := by
  have _ : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact (MeasureTheory.Lp.memLp u).integrable one_le_two

/-- Along any Carathéodory solution on `[0, T]`, the continuous angular velocity output `ω`
belongs to `L₂([0, T], ℝ)`. -/
theorem IsActuatorCaratheodorySol.memLp_omega {T : ℝ} (hT : 0 ≤ T) {u q v θ ω : ℝ → ℝ}
    (hsol : IsActuatorCaratheodorySol T u q v θ ω) :
    MeasureTheory.MemLp ω 2 (MeasureTheory.volume.restrict (Set.Icc 0 T)) := by
  have _ : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hω_c : ContinuousOn ω (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hsol.2.2.2.1.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hω_c
  refine MeasureTheory.MemLp.of_bound (hω_c.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC t ht

/-- The true nonlinear input-output operator `G_true : ContFiniteSignal T ℝ → ContFiniteSignal T ℝ`
of the rotational/translational proof-mass actuator on `[0, T]` (`0 < T`), mapping each input
signal `u ∈ L₂([0, T], ℝ)` to the unique angular-velocity output `y = θ' ∈ L₂([0, T], ℝ)` starting
from rest. -/
def actuatorTrueOp (T : ℝ) [hT : Fact (0 < T)] (u : ContFiniteSignal T ℝ) :
    ContFiniteSignal T ℝ :=
  let hEx := exists_isActuatorCaratheodorySol hT.out.le (integrableOn_of_contFiniteSignal u)
  let hSol := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hEx)))
  (hSol.memLp_omega hT.out.le).toLp _

/-- Representative-independent characterization of `actuatorTrueOp T u`: for any measurable
representative `u'` agreeing almost everywhere with `u` on `[0, T]` and any Carathéodory trajectory
`(q, v, θ, ω)` for `u'`, `actuatorTrueOp T u` agrees almost everywhere on `[0, T]` with `ω`. -/
theorem coeFn_actuatorTrueOp_of_isActuatorCaratheodorySol {T : ℝ} [hT : Fact (0 < T)]
    (u : ContFiniteSignal T ℝ) {u' q v θ ω : ℝ → ℝ}
    (hu' : u' =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 T)] u)
    (hsol : IsActuatorCaratheodorySol T u' q v θ ω) :
    actuatorTrueOp T u =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 T)] ω := by
  let hEx := exists_isActuatorCaratheodorySol hT.out.le (integrableOn_of_contFiniteSignal u)
  let q₀ := Classical.choose hEx
  let v₀ := Classical.choose (Classical.choose_spec hEx)
  let θ₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))
  let ω₀ := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx)))
  have hsol₀ : IsActuatorCaratheodorySol T u q₀ v₀ θ₀ ω₀ :=
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx)))
  have hu'_int : IntegrableOn u' (Icc 0 T) :=
    (integrableOn_of_contFiniteSignal u).congr hu'.symm
  have hω_eq : EqOn ω₀ ω (Icc 0 T) :=
    (hsol₀.eqOn_of_ae_eq hT.out.le le_rfl (integrableOn_of_contFiniteSignal u) hu'_int hsol
      hu'.symm).2.2.2
  have hcoe : actuatorTrueOp T u =ᵐ[volume.restrict (Icc 0 T)] ω₀ :=
    MeasureTheory.MemLp.coeFn_toLp (hsol₀.memLp_omega hT.out.le)
  filter_upwards [hcoe, ae_restrict_mem measurableSet_Icc] with t ht hmem
  exact ht.trans (hω_eq hmem)

/-- Truncated supply inner-product energy identity for `actuatorTrueOp T`: for every `u` and every
horizon `τ : Set.Icc 0 T`, `⟪P_τ u, P_τ (actuatorTrueOp T u)⟫_ℝ` equals the mechanical storage
energy `actuatorEnergy (q τ) (v τ) (θ τ) (ω τ)` along the Carathéodory trajectory of `u`. -/
theorem inner_truncProj_actuatorTrueOp_eq_energy {T : ℝ} [hT : Fact (0 < T)]
    (u : ContFiniteSignal T ℝ) {q v θ ω : ℝ → ℝ}
    (hsol : IsActuatorCaratheodorySol T u q v θ ω) (τ : Set.Icc (0 : ℝ) T) :
    ⟪SignalSpace.truncProj τ u, SignalSpace.truncProj τ (actuatorTrueOp T u)⟫_ℝ =
      actuatorEnergy (q τ) (v τ) (θ τ) (ω τ) := by
  rw [inner_truncProj_contFiniteSignal,
    hsol.energy_eq_setIntegral hT.out.le (integrableOn_of_contFiniteSignal u) τ.2]
  have hcoe := coeFn_actuatorTrueOp_of_isActuatorCaratheodorySol u Filter.EventuallyEq.rfl hsol
  have hsub : Icc (0 : ℝ) (τ : ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right τ.2.2
  refine integral_congr_ae
    ((ae_restrict_of_ae_restrict_of_subset hsub hcoe).mono fun t ht ↦ ?_)
  dsimp only
  rw [ht, Real.inner_apply, mul_comm]

/-- Causality of the true actuator input-output operator `actuatorTrueOp T` on
`ContFiniteSignal T ℝ`. -/
theorem isCausalOp_actuatorTrueOp (T : ℝ) [hT : Fact (0 < T)] :
    IsCausalOp (actuatorTrueOp T) := by
  rw [isCausalOp_iff]
  intro u τ
  let uτ : ContFiniteSignal T ℝ := SignalSpace.truncProj τ u
  obtain ⟨q₁, v₁, θ₁, ω₁, hsol₁⟩ :=
    exists_isActuatorCaratheodorySol hT.out.le (integrableOn_of_contFiniteSignal u)
  obtain ⟨q₂, v₂, θ₂, ω₂, hsol₂⟩ :=
    exists_isActuatorCaratheodorySol hT.out.le (integrableOn_of_contFiniteSignal uτ)
  have hueq : (u : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 (τ : ℝ))] (uτ : ℝ → ℝ) := by
    have hsub : Icc (0 : ℝ) (τ : ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right τ.2.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (coeFn_truncProj_contFiniteSignal τ u), ae_restrict_mem measurableSet_Icc] with t ht hmem
    rw [ht, ite_eq_left_iff.mpr fun hnot ↦ absurd hmem.2 hnot]
  have hω_eq : EqOn ω₁ ω₂ (Icc 0 (τ : ℝ)) :=
    (hsol₁.eqOn_of_ae_eq τ.2.1 τ.2.2 (integrableOn_of_contFiniteSignal u)
      (integrableOn_of_contFiniteSignal uτ) hsol₂ hueq).2.2.2
  ext1
  filter_upwards [coeFn_truncProj_contFiniteSignal τ (actuatorTrueOp T u),
    coeFn_truncProj_contFiniteSignal τ (actuatorTrueOp T uτ),
    coeFn_actuatorTrueOp_of_isActuatorCaratheodorySol u Filter.EventuallyEq.rfl hsol₁,
    coeFn_actuatorTrueOp_of_isActuatorCaratheodorySol uτ Filter.EventuallyEq.rfl hsol₂,
    ae_restrict_mem measurableSet_Icc] with t hp₁ hp₂ hc₁ hc₂ hmem
  rw [hp₁, hp₂]
  split_ifs with htτ
  · rw [hc₁, hc₂, hω_eq ⟨hmem.1, htτ⟩]
  · rfl

/-- Passivity of the true nonlinear actuator operator `actuatorTrueOp T` on
`ContFiniteSignal T ℝ`: for every input `u` and horizon `τ ∈ [0, T]`,
`0 ≤ ⟪P_τ u, P_τ (actuatorTrueOp T u)⟫_ℝ`. -/
theorem isPassiveOp_actuatorTrueOp (T : ℝ) [hT : Fact (0 < T)] :
    IsPassiveOp (actuatorTrueOp T) := by
  rw [isPassiveOp_iff]
  intro u τ
  obtain ⟨q, v, θ, ω, hsol⟩ :=
    exists_isActuatorCaratheodorySol hT.out.le (integrableOn_of_contFiniteSignal u)
  rw [inner_truncProj_actuatorTrueOp_eq_energy u hsol τ]
  exact actuatorEnergy_nonneg (q τ) (v τ) (θ τ) (ω τ)

/-- Nonnegativity of the true nonlinear actuator operator `actuatorTrueOp T` on
`ContFiniteSignal T ℝ`, deduced directly from passivity. -/
theorem isNonnegOp_actuatorTrueOp (T : ℝ) [Fact (0 < T)] :
    IsNonnegOp (actuatorTrueOp T) :=
  (isPassiveOp_actuatorTrueOp T).isNonnegOp

/-- Zero input produces zero output for the initially-at-rest actuator operator. -/
@[simp, grind =]
theorem actuatorTrueOp_zero (T : ℝ) [hT : Fact (0 < T)] :
    actuatorTrueOp T 0 = 0 := by
  have hsol0 : IsActuatorCaratheodorySol T (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) := by
    have hac0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (0 : ℝ)) 0 T :=
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨hac0, hac0, hac0, hac0, rfl, rfl, rfl, rfl, Eventually.of_forall fun t ↦ ?_⟩
    exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0, 0, 0, hasDerivAt_const t 0,
      hasDerivAt_const t 0, by norm_num, by norm_num⟩
  have hu0 : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] (0 : ContFiniteSignal T ℝ) :=
    (MeasureTheory.Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) T))).symm
  ext1
  exact (coeFn_actuatorTrueOp_of_isActuatorCaratheodorySol 0 hu0 hsol0).trans
    (MeasureTheory.Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) T))).symm

/-- Non-degeneracy of `actuatorTrueOp T`: on every positive horizon `0 < T`, there exists a square-
integrable input signal `u` producing a nonzero output `actuatorTrueOp T u ≠ 0`. -/
theorem exists_actuatorTrueOp_ne_zero (T : ℝ) [hT : Fact (0 < T)] :
    ∃ u : ContFiniteSignal T ℝ, actuatorTrueOp T u ≠ 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let u : ContFiniteSignal T ℝ := (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  refine ⟨u, fun hzero ↦ ?_⟩
  have hu_one : (u : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ (1 : ℝ) :=
    MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_const (1 : ℝ))
  obtain ⟨q, v, θ, ω, hsol⟩ :=
    exists_isActuatorCaratheodorySol hT.out.le (integrableOn_of_contFiniteSignal u)
  have hE_zero : ∀ t ∈ Icc 0 T, actuatorEnergy (q t) (v t) (θ t) (ω t) = 0 := by
    intro t ht
    rw [← inner_truncProj_actuatorTrueOp_eq_energy u hsol ⟨t, ht⟩, hzero, map_zero,
      inner_zero_right]
  have hv_zero : ∀ t ∈ Icc 0 T, v t = 0 := by
    intro t ht
    have hlow := actuatorEnergy_lower_bound_vel (q t) (v t) (θ t) (ω t)
    rw [hE_zero t ht] at hlow
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (q t)]) (sq_nonneg _))
  have hω_zero : ∀ t ∈ Icc 0 T, ω t = 0 := by
    intro t ht
    have hlow := actuatorEnergy_lower_bound (q t) (v t) (θ t) (ω t)
    rw [hE_zero t ht] at hlow
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (q t)]) (sq_nonneg _))
  have hsub_ioo : Ioo 0 T ⊆ Icc 0 T := Ioo_subset_Icc_self
  have hae_ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioo hsol.2.2.2.2.2.2.2.2,
      ae_restrict_of_ae_restrict_of_subset hsub_ioo hu_one,
      ae_restrict_mem measurableSet_Ioo] with t ⟨_, _, qdd, θdd, hvd, hωd, _, heq₂⟩ hut ht
    have hv0_nhds : v =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 T, Ioo_mem_nhds ht.1 ht.2, fun s hs ↦ hv_zero s (hsub_ioo hs)⟩
    have hω0_nhds : ω =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 T, Ioo_mem_nhds ht.1 ht.2, fun s hs ↦ hω_zero s (hsub_ioo hs)⟩
    have hqdd0 : qdd = 0 :=
      hvd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hv0_nhds)
    have hθdd0 : θdd = 0 :=
      hωd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hω0_nhds)
    rw [hqdd0, hθdd0, hut] at heq₂
    norm_num at heq₂
  have hmeas_zero : volume (Ioo 0 T) = 0 := by
    have h1 := ae_iff.mp hae_ioo
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using h1
  rw [Real.volume_Ioo] at hmeas_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hT.out)).ne' hmeas_zero

end Papers.arxiv_2404_08297
