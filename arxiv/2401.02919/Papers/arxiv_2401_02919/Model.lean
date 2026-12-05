module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak, Łukasz Płociniczak,
   "Optimal strategy for trail running with nutrition and fatigue factors", arXiv:2401.02919v1,
   https://arxiv.org/abs/2401.02919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicBernoulli

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Keller Trail-Running Dynamics, Nutrition Logistics, and Primal Control Processes

This module formalizes Sections 2.1–2.2 of Bogna Jaszczak and Łukasz Płociniczak, *Optimal strategy
for trail running with nutrition and fatigue factors* (`main.tex`),
together with the initial-time upper energy constraint infeasibility counterexample and its two
state-constrained optimal control repairs, inside `namespace Papers.arxiv_2401_02919`:

1. **Dimensional generalized Keller dynamics**: velocity (`Dynamics.dimVelocityRHS`), energy
   (`Dynamics.dimEnergyRHS`), and work-fatigue (`Dynamics.dimFatigueRHS`) right-hand sides,
   constrained trajectories on `[0, T]` (`Dynamics.IsDimTrailSolOn`), and integral work-fatigue
   cancellation (`Dynamics.dimTrailSol_energy_add_fatigue_div`).
2. **Metabolic power and environmental factors**: specific aerobic power (`Dynamics.vo2maxToPower`),
   race-duration fraction (`Dynamics.raceDurationFactor`), altitude-hypoxia fraction
   (`Dynamics.altitudeFactor`), and effective aerobic supply (`Dynamics.effectiveMetabolicSupply`).
3. **Logistic carbohydrate oxidation**: logistic ODE (`Dynamics.nutritionLogisticRHS`) and closed
   form (`Dynamics.nutritionRate`), bridged to `ODE.bernoulliLogisticIVP` and
   `ODE.IsBernoulliLogisticSolOn` (`PaperLib.Analysis.ODE.PeriodicBernoulli`) for uniqueness on
   `[0, ∞)`, monotonicity, saturation at `atTop`, and cumulative oxidized carbohydrate mass
   (`Dynamics.integral_nutritionRate`).
4. **Nondimensionalization**: the seven nondimensional parameters `(ι, β, γ, κ, χ, φ, ω)`, scaled
   right-hand sides (`Dynamics.nondimVelocityRHS`, `Dynamics.nondimEnergyRHS`), and bidirectional
   calculus equivalence (`Dynamics.isDimTrailSolOn_iff_nondim`).
5. **Primal processes, Erratum 1 infeasibility, and repairs**: `Dynamics.IsPiecewiseTrailProcess`,
   `Dynamics.IsCaratheodoryTrailProcess`, and `Dynamics.IsOverflowTrailProcess`, infeasibility from
   `(0, 0, 1, 0)` when `0 < κ + φ * N(0)`
   (`Dynamics.not_exists_caratheodoryTrailProcess_unit_init`), sub-capacity and tank-overflow
   existence theorems, and `[Nontrivial]` witnesses.

## Main declarations

- `Dynamics.dimVelocityRHS`, `Dynamics.dimEnergyRHS`, `Dynamics.dimFatigueRHS`,
  `Dynamics.IsDimTrailSolOn`, `Dynamics.dimEnergyRHS_add_div_dimFatigueRHS`,
  `Dynamics.dimTrailSol_energy_add_fatigue_div`.
- `Dynamics.vo2maxToPower`, `Dynamics.vo2maxToPower_unit_conversion`, `Dynamics.raceDurationFactor`,
  `Dynamics.raceDurationFactor_pos_iff`, `Dynamics.strictAnti_raceDurationFactor`,
  `Dynamics.altitudeFactor`, `Dynamics.strictAntiOn_altitudeFactor_Ici`,
  `Dynamics.altitudeFactor_pos_of_mem_Icc`, `Dynamics.effectiveMetabolicSupply`,
  `Dynamics.effectiveMetabolicSupply_pos`.
- `Dynamics.nutritionLogisticRHS`, `Dynamics.nutritionRate`,
  `Dynamics.nutritionRate_eq_bernoulliLogisticIVP`, `Dynamics.nutritionRate_zero`,
  `Dynamics.nutritionRate_pos`, `Dynamics.hasDerivAt_nutritionRate`,
  `Dynamics.hasDerivAt_nutritionRate_of_mem_Ici`,
  `Dynamics.isBernoulliLogisticSolOn_nutritionRate_Ici`, `Dynamics.eqOn_nutritionRate_of_sol_Ici`,
  `Dynamics.strictMonoOn_nutritionRate_Ici`, `Dynamics.nutritionRate_mem_Ico`,
  `Dynamics.nutritionRate_le_max`, `Dynamics.tendsto_nutritionRate_atTop`,
  `Dynamics.integral_nutritionRate`.
- `Dynamics.nondimIota`, `Dynamics.nondimBeta`, `Dynamics.nondimGamma`, `Dynamics.nondimKappa`,
  `Dynamics.nondimChi`, `Dynamics.nondimPhi`, `Dynamics.nondimOmega`, `Dynamics.nondimVelocityRHS`,
  `Dynamics.nondimEnergyRHS`, `Dynamics.isDimTrailSolOn_iff_nondim`.
- `Dynamics.IsPiecewiseTrailProcess`, `Dynamics.IsCaratheodoryTrailProcess`,
  `Dynamics.IsPiecewiseTrailProcess.isCaratheodoryTrailProcess`, `Dynamics.IsOverflowTrailProcess`,
  `Dynamics.IsCaratheodoryTrailProcess.isOverflowTrailProcess_zero`,
  `Dynamics.not_exists_caratheodoryTrailProcess_unit_init`,
  `Dynamics.not_exists_piecewiseTrailProcess_unit_init`,
  `Dynamics.not_exists_caratheodoryTrailProcess_table4`,
  `Dynamics.exists_piecewiseTrailProcess_of_subcap_init`,
  `Dynamics.exists_active_piecewiseTrailProcess`, `Dynamics.exists_overflowTrailProcess_unit_init`,
  `Dynamics.exists_active_overflowTrailProcess_unit_init`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{tab:Model}`, `\label{eqn:VelocityEq}`, `\label{eqn:DistanceEq}`, `\label{eqn:EnergyEq}`,
  `\label{eqn:FatigueEq}`, `\label{eqn:ConstraintForce}`, `\label{eqn:ConstraintEnergy}`:
  `Dynamics.dimVelocityRHS`, `Dynamics.dimEnergyRHS`, `Dynamics.dimFatigueRHS`,
  `Dynamics.IsDimTrailSolOn`, `Dynamics.dimEnergyRHS_add_div_dimFatigueRHS`,
  `Dynamics.dimTrailSol_energy_add_fatigue_div`.
- `\label{eq:fd}`, `\label{eq:fa}`, `\label{eqn:sigmaFract}`:
  `Dynamics.vo2maxToPower`, `Dynamics.vo2maxToPower_unit_conversion`, `Dynamics.raceDurationFactor`,
  `Dynamics.raceDurationFactor_pos_iff`, `Dynamics.strictAnti_raceDurationFactor`,
  `Dynamics.altitudeFactor`, `Dynamics.altitudeFactor_zero`,
  `Dynamics.strictAntiOn_altitudeFactor_Ici`, `Dynamics.altitudeFactor_pos_of_mem_Icc`,
  `Dynamics.effectiveMetabolicSupply`, `Dynamics.effectiveMetabolicSupply_pos`.
- `\label{eqn:NutritionEq}`, `\label{eqn:Nutrition}`, `\label{tab:carbs_oxidation_Nt}`:
  `Dynamics.nutritionLogisticRHS`, `Dynamics.nutritionRate`,
  `Dynamics.nutritionRate_eq_bernoulliLogisticIVP`, `Dynamics.nutritionRate_zero`,
  `Dynamics.nutritionRate_pos`, `Dynamics.hasDerivAt_nutritionRate`,
  `Dynamics.hasDerivAt_nutritionRate_of_mem_Ici`,
  `Dynamics.isBernoulliLogisticSolOn_nutritionRate_Ici`, `Dynamics.eqOn_nutritionRate_of_sol_Ici`,
  `Dynamics.strictMonoOn_nutritionRate_Ici`, `Dynamics.nutritionRate_mem_Ico`,
  `Dynamics.nutritionRate_le_max`, `Dynamics.tendsto_nutritionRate_atTop`,
  `Dynamics.integral_nutritionRate`.
- `\label{tab:scales}`, `\label{eqn:MainEqNondim}`, `\label{tab:NondimConstants}`:
  `Dynamics.nondimIota`, `Dynamics.nondimBeta`, `Dynamics.nondimGamma`, `Dynamics.nondimKappa`,
  `Dynamics.nondimChi`, `Dynamics.nondimPhi`, `Dynamics.nondimOmega`, `Dynamics.nondimVelocityRHS`,
  `Dynamics.nondimVelocityRHS_zero_drag`, `Dynamics.nondimEnergyRHS`,
  `Dynamics.isDimTrailSolOn_iff_nondim`.
- `\label{eqn:OptimalControl}`, `\label{eqn:MainEqNondim}`:
  `Dynamics.IsPiecewiseTrailProcess`, `Dynamics.IsCaratheodoryTrailProcess`,
  `Dynamics.IsOverflowTrailProcess`, `Dynamics.not_exists_caratheodoryTrailProcess_unit_init`,
  `Dynamics.not_exists_piecewiseTrailProcess_unit_init`,
  `Dynamics.not_exists_caratheodoryTrailProcess_table4`,
  `Dynamics.exists_piecewiseTrailProcess_of_subcap_init`,
  `Dynamics.exists_active_piecewiseTrailProcess`, `Dynamics.exists_overflowTrailProcess_unit_init`,
  `Dynamics.exists_active_overflowTrailProcess_unit_init`.

## Formalization Notes

1. **Initial-time upper energy constraint infeasibility (`\eqref{eqn:MainEqNondim}`)**:
   the nondimensional IVP imposes `v(0) = 0`, `Q(0) = 0`, `E(0) = 1`, and `E(t) ≤ 1` on `[0, 1]`,
   while `dE/dt = κ - χ * f * v + φ * N - ω * Q` evaluates at `t = 0` to `κ + φ * N(0) > 0` for all
   bounded controls `f(t) ∈ [0, 1]` (at `κ = 62.86`, `φ = 13.91`, `N(0) ≥ 0`, `E'(0) ≥ 62.86 > 0`),
   forcing `E(t) > 1` for small `t > 0` (`Dynamics.not_exists_caratheodoryTrailProcess_unit_init`).
   Repaired by parameterizing initial energy `E₀ ∈ [0, 1]` (`Dynamics.IsPiecewiseTrailProcess`,
   `Dynamics.IsCaratheodoryTrailProcess`) and by modeling hydraulic tank-overflow dissipation
   `w(t) ≥ 0` (`Dynamics.IsOverflowTrailProcess`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2401_02919

/-! ### 1. Dimensional generalized Keller trail-running dynamics -/

/-- Dimensional velocity right-hand side `f - g * sin α - v / τ - c * v ^ 2` per unit mass. -/
noncomputable def dimVelocityRHS (f g α τ c v : ℝ) : ℝ :=
  f - g * Real.sin α - v / τ - c * v ^ 2

lemma dimVelocityRHS_def (f g α τ c v : ℝ) :
    dimVelocityRHS f g α τ c v = f - g * Real.sin α - v / τ - c * v ^ 2 := rfl

@[simp, grind =] lemma dimVelocityRHS_apply (f g α τ c v : ℝ) :
    dimVelocityRHS f g α τ c v = f - g * Real.sin α - v / τ - c * v ^ 2 := rfl

/-- Dimensional specific-energy right-hand side `σ - f * v + (ζ / m) * N - Q`. -/
noncomputable def dimEnergyRHS (σ ζ m f v N Q : ℝ) : ℝ := σ - f * v + (ζ / m) * N - Q

lemma dimEnergyRHS_def (σ ζ m f v N Q : ℝ) :
    dimEnergyRHS σ ζ m f v N Q = σ - f * v + (ζ / m) * N - Q := rfl

@[simp, grind =] lemma dimEnergyRHS_apply (σ ζ m f v N Q : ℝ) :
    dimEnergyRHS σ ζ m f v N Q = σ - f * v + (ζ / m) * N - Q := rfl

/-- Dimensional fatigue right-hand side `K * f * v`, proportional to mechanical power `f * v`. -/
def dimFatigueRHS (K f v : ℝ) : ℝ := K * f * v

lemma dimFatigueRHS_def (K f v : ℝ) : dimFatigueRHS K f v = K * f * v := rfl

@[simp, grind =] lemma dimFatigueRHS_apply (K f v : ℝ) : dimFatigueRHS K f v = K * f * v := rfl

/-- Classical constrained solution predicate on `[0, T]` for the dimensional generalized Keller
initial-value problem (`x 0 = 0`, `v 0 = 0`, `E 0 = E₀`, `Q 0 = 0`, `f t ∈ [0, F]`,
`E t ∈ [0, E₀]`). -/
def IsDimTrailSolOn (T g τ c σ ζ m K F E₀ : ℝ) (α N f x v E Q : ℝ → ℝ) : Prop :=
  x 0 = 0 ∧ v 0 = 0 ∧ E 0 = E₀ ∧ Q 0 = 0 ∧
    (∀ t ∈ Icc 0 T, f t ∈ Icc 0 F ∧ E t ∈ Icc 0 E₀) ∧
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x (v t) (Icc 0 T) t ∧
      HasDerivWithinAt v (dimVelocityRHS (f t) g (α (x t)) τ c (v t)) (Icc 0 T) t ∧
      HasDerivWithinAt E (dimEnergyRHS σ ζ m (f t) (v t) (N t) (Q t)) (Icc 0 T) t ∧
      HasDerivWithinAt Q (dimFatigueRHS K (f t) (v t)) (Icc 0 T) t

lemma isDimTrailSolOn_def (T g τ c σ ζ m K F E₀ : ℝ) (α N f x v E Q : ℝ → ℝ) :
    IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q =
      (x 0 = 0 ∧ v 0 = 0 ∧ E 0 = E₀ ∧ Q 0 = 0 ∧
        (∀ t ∈ Icc 0 T, f t ∈ Icc 0 F ∧ E t ∈ Icc 0 E₀) ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt x (v t) (Icc 0 T) t ∧
          HasDerivWithinAt v (dimVelocityRHS (f t) g (α (x t)) τ c (v t)) (Icc 0 T) t ∧
          HasDerivWithinAt E (dimEnergyRHS σ ζ m (f t) (v t) (N t) (Q t)) (Icc 0 T) t ∧
          HasDerivWithinAt Q (dimFatigueRHS K (f t) (v t)) (Icc 0 T) t) := rfl

@[simp, grind =] lemma isDimTrailSolOn_iff {T g τ c σ ζ m K F E₀ : ℝ} {α N f x v E Q : ℝ → ℝ} :
    IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q ↔
      x 0 = 0 ∧ v 0 = 0 ∧ E 0 = E₀ ∧ Q 0 = 0 ∧
        (∀ t ∈ Icc 0 T, f t ∈ Icc 0 F ∧ E t ∈ Icc 0 E₀) ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt x (v t) (Icc 0 T) t ∧
          HasDerivWithinAt v (dimVelocityRHS (f t) g (α (x t)) τ c (v t)) (Icc 0 T) t ∧
          HasDerivWithinAt E (dimEnergyRHS σ ζ m (f t) (v t) (N t) (Q t)) (Icc 0 T) t ∧
          HasDerivWithinAt Q (dimFatigueRHS K (f t) (v t)) (Icc 0 T) t := Iff.rfl

section DimProjections

variable {T g τ c σ ζ m K F E₀ : ℝ} {α N f x v E Q : ℝ → ℝ}

theorem IsDimTrailSolOn.init_x (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q) :
    x 0 = 0 := h.1

theorem IsDimTrailSolOn.init_v (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q) :
    v 0 = 0 := h.2.1

theorem IsDimTrailSolOn.init_E (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q) :
    E 0 = E₀ := h.2.2.1

theorem IsDimTrailSolOn.init_Q (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q) :
    Q 0 = 0 := h.2.2.2.1

theorem IsDimTrailSolOn.force_mem_Icc (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t ∈ Icc 0 F := (h.2.2.2.2.1 t ht).1

theorem IsDimTrailSolOn.energy_mem_Icc (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q)
    {t : ℝ} (ht : t ∈ Icc 0 T) : E t ∈ Icc 0 E₀ := (h.2.2.2.2.1 t ht).2

theorem IsDimTrailSolOn.hasDerivWithinAt_x (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt x (v t) (Icc 0 T) t := (h.2.2.2.2.2 t ht).1

theorem IsDimTrailSolOn.hasDerivWithinAt_v (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt v (dimVelocityRHS (f t) g (α (x t)) τ c (v t)) (Icc 0 T) t :=
  (h.2.2.2.2.2 t ht).2.1

theorem IsDimTrailSolOn.hasDerivWithinAt_E (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt E (dimEnergyRHS σ ζ m (f t) (v t) (N t) (Q t)) (Icc 0 T) t :=
  (h.2.2.2.2.2 t ht).2.2.1

theorem IsDimTrailSolOn.hasDerivWithinAt_Q (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt Q (dimFatigueRHS K (f t) (v t)) (Icc 0 T) t := (h.2.2.2.2.2 t ht).2.2.2

theorem IsDimTrailSolOn.continuousOn_Q (h : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q) :
    ContinuousOn Q (Icc 0 T) := fun t ht ↦ ((h.2.2.2.2.2 t ht).2.2.2).continuousWithinAt

end DimProjections

/-- Pointwise cancellation of mechanical power `f * v` between `dimEnergyRHS` and
`dimFatigueRHS / K` whenever `K ≠ 0`. -/
theorem dimEnergyRHS_add_div_dimFatigueRHS {σ ζ m f v N Q K : ℝ} (hK : K ≠ 0) :
    dimEnergyRHS σ ζ m f v N Q + dimFatigueRHS K f v / K = σ + (ζ / m) * N - Q := by
  rw [dimEnergyRHS_apply, dimFatigueRHS_apply]; field_simp [hK]; ring

/-- **Integral work-fatigue-energy balance.** Along any solution of `IsDimTrailSolOn` on `[0, T]`
with `0 ≤ T`, `K ≠ 0`, and continuous nutrition rate `N` on `[0, T]`, mechanical power `f * v`
cancels identically from `E + Q / K`. -/
theorem dimTrailSol_energy_add_fatigue_div {T g τ c σ ζ m K F E₀ : ℝ} {α N f x v E Q : ℝ → ℝ}
    (hsol : IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q) (hT : 0 ≤ T) (hK : K ≠ 0)
    (hN : ContinuousOn N (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, E t + Q t / K = E₀ + ∫ s in (0 : ℝ)..t, (σ + (ζ / m) * N s - Q s) := by
  let G : ℝ → ℝ := fun s ↦ σ + (ζ / m) * N s - Q s
  let Φ : ℝ → ℝ := fun u ↦ E u + Q u / K
  have hG_int : IntegrableOn G (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact ((continuousOn_const.fun_add (continuousOn_const.fun_mul hN)).fun_sub
      hsol.continuousOn_Q).integrableOn_compact isCompact_Icc
  have hΦ_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt Φ (G s) (Icc 0 T) s := fun s hs ↦
    (((hsol.hasDerivWithinAt_E hs).add ((hsol.hasDerivWithinAt_Q hs).div_const K))).congr_deriv
      (dimEnergyRHS_add_div_dimFatigueRHS hK)
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := fun s hs ↦ (hΦ_deriv s hs).continuousWithinAt
  have hΦ0 : Φ 0 = E₀ := by simp [Φ, hsol.init_E, hsol.init_Q]
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa [intervalIntegral.integral_same] using hΦ0
  · have hu : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht_pos.le, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      (hΦ_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hΦ_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      ((hG_int.mono_set hu).intervalIntegrable)
    dsimp only [Φ, G] at hΦ0 hftc ⊢; linarith

/-! ### 2. Metabolic power and environmental factors -/

/-- Specific metabolic power `vo2max / 3` (in `m² / s³`) associated with maximal oxygen uptake
`vo2max` (in `ml / (kg · min)`), assuming `20 kJ` per liter of oxygen. -/
noncomputable def vo2maxToPower (vo2max : ℝ) : ℝ := vo2max / 3
lemma vo2maxToPower_def (vo2max : ℝ) : vo2maxToPower vo2max = vo2max / 3 := rfl
@[simp, grind =] lemma vo2maxToPower_apply (vo2max : ℝ) : vo2maxToPower vo2max = vo2max / 3 := rfl

/-- Unit-conversion identity `(vo2max / 60000) * 20000 = vo2maxToPower vo2max`. -/
theorem vo2maxToPower_unit_conversion (vo2max : ℝ) :
    (vo2max / 60000) * 20000 = vo2maxToPower vo2max := by rw [vo2maxToPower_apply]; ring

/-- Linear fraction `(940 - T / 60) / 1000` of maximal oxygen uptake sustainable over race duration
`T` (in seconds). -/
noncomputable def raceDurationFactor (T : ℝ) : ℝ := (940 - T / 60) / 1000
lemma raceDurationFactor_def (T : ℝ) : raceDurationFactor T = (940 - T / 60) / 1000 := rfl
@[simp, grind =] lemma raceDurationFactor_apply (T : ℝ) :
    raceDurationFactor T = (940 - T / 60) / 1000 := rfl

/-- `raceDurationFactor T` is strictly positive if and only if `T < 56400` seconds (`940` min). -/
theorem raceDurationFactor_pos_iff (T : ℝ) : 0 < raceDurationFactor T ↔ T < 56400 := by
  rw [raceDurationFactor_apply]; constructor <;> intro h <;> linarith

/-- `raceDurationFactor` is strictly decreasing with race duration `T`. -/
theorem strictAnti_raceDurationFactor : StrictAnti raceDurationFactor := by
  intro T₁ T₂ hlt; simp only [raceDurationFactor_apply]; linarith

/-- Quadratic fraction `1 - 11.7e-9 * a ^ 2 - 4.01e-6 * a` of sea-level aerobic power at altitude
`a` (in meters above sea level). -/
noncomputable def altitudeFactor (a : ℝ) : ℝ := 1 - 11.7e-9 * a ^ 2 - 4.01e-6 * a
lemma altitudeFactor_def (a : ℝ) : altitudeFactor a = 1 - 11.7e-9 * a ^ 2 - 4.01e-6 * a := rfl
@[simp, grind =] lemma altitudeFactor_apply (a : ℝ) :
    altitudeFactor a = 1 - 11.7e-9 * a ^ 2 - 4.01e-6 * a := rfl

/-- At sea level (`a = 0`), `altitudeFactor 0 = 1`. -/
lemma altitudeFactor_zero : altitudeFactor 0 = 1 := by norm_num [altitudeFactor_apply]

/-- `altitudeFactor` is strictly decreasing on nonnegative altitudes `[0, ∞)`. -/
theorem strictAntiOn_altitudeFactor_Ici : StrictAntiOn altitudeFactor (Ici 0) := by
  intro a₁ ha₁ a₂ _ hlt
  have ha₁_nn : 0 ≤ a₁ := ha₁
  have hdiff : altitudeFactor a₁ - altitudeFactor a₂ =
      (a₂ - a₁) * (11.7e-9 * (a₁ + a₂) + 4.01e-6) := by simp only [altitudeFactor_apply]; ring
  linarith [mul_pos (sub_pos.mpr hlt) (show 0 < 11.7e-9 * (a₁ + a₂) + 4.01e-6 by linarith)]

/-- For every terrestrial elevation `a ∈ [0, 8849]` meters, `0 < altitudeFactor a`. -/
theorem altitudeFactor_pos_of_mem_Icc {a : ℝ} (ha : a ∈ Icc 0 8849) : 0 < altitudeFactor a :=
  lt_of_lt_of_le (by norm_num [altitudeFactor_apply])
    (strictAntiOn_altitudeFactor_Ici.antitoneOn ha.1 (by norm_num : (0 : ℝ) ≤ 8849) ha.2)

/-- Effective specific metabolic power supply `σHat * raceDurationFactor T * altitudeFactor a`. -/
noncomputable def effectiveMetabolicSupply (σHat T a : ℝ) : ℝ :=
  σHat * raceDurationFactor T * altitudeFactor a
lemma effectiveMetabolicSupply_def (σHat T a : ℝ) :
    effectiveMetabolicSupply σHat T a = σHat * raceDurationFactor T * altitudeFactor a := rfl
@[simp, grind =] lemma effectiveMetabolicSupply_apply (σHat T a : ℝ) :
    effectiveMetabolicSupply σHat T a = σHat * raceDurationFactor T * altitudeFactor a := rfl

/-- Strict positivity of `effectiveMetabolicSupply σHat T a` when `0 < σHat`, `T < 56400`, and
`a ∈ [0, 8849]`. -/
theorem effectiveMetabolicSupply_pos {σHat T a : ℝ} (hσ : 0 < σHat) (hT : T < 56400)
    (ha : a ∈ Icc 0 8849) : 0 < effectiveMetabolicSupply σHat T a := by
  rw [effectiveMetabolicSupply_apply]
  exact mul_pos (mul_pos hσ ((raceDurationFactor_pos_iff T).mpr hT))
    (altitudeFactor_pos_of_mem_Icc ha)

/-! ### 3. Logistic exogenous carbohydrate oxidation via `PeriodicBernoulli` -/

/-- Logistic right-hand side `k * N * (1 - N / M)` for exogenous carbohydrate oxidation rate `N`. -/
noncomputable def nutritionLogisticRHS (k M N : ℝ) : ℝ := k * N * (1 - N / M)
lemma nutritionLogisticRHS_def (k M N : ℝ) :
    nutritionLogisticRHS k M N = k * N * (1 - N / M) := rfl
@[simp, grind =] lemma nutritionLogisticRHS_apply (k M N : ℝ) :
    nutritionLogisticRHS k M N = k * N * (1 - N / M) := rfl

lemma nutritionLogisticRHS_eq_bernoulli (k M N : ℝ) :
    nutritionLogisticRHS k M N = N * (k - (k / M) * N) := by rw [nutritionLogisticRHS_apply]; ring

/-- Closed-form logistic carbohydrate oxidation rate `(1 / M + (1 / N₀ - 1 / M) * exp (-k * t))⁻¹`.
-/
noncomputable def nutritionRate (k M N₀ t : ℝ) : ℝ :=
  (1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t))⁻¹
lemma nutritionRate_def (k M N₀ t : ℝ) :
    nutritionRate k M N₀ t = (1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t))⁻¹ := rfl
@[simp, grind =] lemma nutritionRate_apply (k M N₀ t : ℝ) :
    nutritionRate k M N₀ t = (1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t))⁻¹ := rfl

/-- Bridge from `Dynamics.nutritionRate` to `ODE.bernoulliLogisticIVP` on `[0, ∞)` when `0 ≤ k`,
`0 < M`, and `0 < N₀`. -/
theorem nutritionRate_eq_bernoulliLogisticIVP {k M N₀ t : ℝ} (hk : 0 ≤ k) (hM : 0 < M)
    (hN₀ : 0 < N₀) (ht : t ∈ Ici 0) :
    nutritionRate k M N₀ t = ODE.bernoulliLogisticIVP (fun _ ↦ k) (fun _ ↦ k / M) 0 N₀ t := by
  rw [nutritionRate_apply, ODE.bernoulliLogisticIVP_def]
  have hint_k : ∀ s : ℝ, ∫ _ in (0 : ℝ)..s, k = k * s := fun s ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hprim : ∀ s : ℝ,
      HasDerivAt (fun u ↦ (1 / M) * Real.exp (k * u)) ((k / M) * Real.exp (k * s)) s := fun s ↦
    (((hasDerivAt_id' s).const_mul k).exp.const_mul (1 / M)).congr_deriv (by ring)
  have hint_exp : ∫ s in (0 : ℝ)..t, (k / M) * Real.exp (∫ _ in (0 : ℝ)..s, k) =
      (1 / M) * (Real.exp (k * t) - 1) := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ by rw [hint_k s]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
        ((continuous_const.fun_mul (Real.continuous_exp.comp (continuous_const.fun_mul
          continuous_id))).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]; ring
  rw [hint_k t, hint_exp, neg_mul, Real.exp_neg, inv_eq_one_div]
  have hE : 0 < Real.exp (k * t) := Real.exp_pos _
  have hD₂ : 0 < N₀⁻¹ + (1 / M) * (Real.exp (k * t) - 1) :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hN₀)
      (mul_nonneg (one_div_nonneg.mpr hM.le) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hk ht))))
  field_simp [hM.ne', hN₀.ne', hE.ne', hD₂.ne']; ring

/-- At `t = 0`, `nutritionRate k M N₀ 0 = N₀` whenever `M ≠ 0` and `N₀ ≠ 0`. -/
lemma nutritionRate_zero (k : ℝ) {M N₀ : ℝ} (hM : M ≠ 0) (hN₀ : N₀ ≠ 0) :
    nutritionRate k M N₀ 0 = N₀ := by
  rw [nutritionRate_apply, mul_zero, Real.exp_zero, mul_one, inv_eq_one_div]
  field_simp [hM, hN₀]; ring

/-- Forward positivity of `nutritionRate k M N₀ t` on `[0, ∞)` for `0 ≤ k`, `0 < M`, `0 < N₀`. -/
theorem nutritionRate_pos {k M N₀ t : ℝ} (hk : 0 ≤ k) (hM : 0 < M) (hN₀ : 0 < N₀)
    (ht : t ∈ Ici 0) : 0 < nutritionRate k M N₀ t := by
  rw [nutritionRate_eq_bernoulliLogisticIVP hk hM hN₀ ht]
  exact ODE.bernoulliLogisticIVP_pos hN₀ (fun _ _ ↦ div_nonneg hk hM.le) ht

/-- Derivative of `nutritionRate k M N₀` at any `t : ℝ` where its denominator is nonzero. -/
theorem hasDerivAt_nutritionRate {k M N₀ t : ℝ}
    (hden : 1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t) ≠ 0) :
    HasDerivAt (nutritionRate k M N₀) (nutritionLogisticRHS k M (nutritionRate k M N₀ t)) t := by
  set g : ℝ → ℝ := fun s ↦ 1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * s)
  have hg_deriv : HasDerivAt g (-k * (g t - 1 / M)) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-k * s)) (Real.exp (-k * t) * (-k)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-k)).exp
    refine ((hasDerivAt_const t (1 / M)).add (hexp.const_mul (1 / N₀ - 1 / M))).congr_deriv ?_
    simp only [g]; ring
  change HasDerivAt (fun s ↦ (g s)⁻¹) (nutritionLogisticRHS k M (g t)⁻¹) t
  refine (hg_deriv.inv hden).congr_deriv ?_
  have hmul : g t * (g t)⁻¹ = 1 := mul_inv_cancel₀ hden
  calc -(-k * (g t - 1 / M)) / (g t) ^ 2
      = k * (g t * (g t)⁻¹) * (g t)⁻¹ - k * (1 / M) * (g t)⁻¹ ^ 2 := by
        simp only [div_eq_mul_inv, ← inv_pow]; ring
    _ = nutritionLogisticRHS k M (g t)⁻¹ := by
        rw [hmul, nutritionLogisticRHS_apply]; simp only [div_eq_mul_inv]; ring

/-- On `[0, ∞)`, `nutritionRate k M N₀` satisfies `HasDerivAt` unconditionally when `0 ≤ k`,
`0 < M`, and `0 < N₀`. -/
theorem hasDerivAt_nutritionRate_of_mem_Ici {k M N₀ t : ℝ} (hk : 0 ≤ k) (hM : 0 < M)
    (hN₀ : 0 < N₀) (ht : t ∈ Ici 0) :
    HasDerivAt (nutritionRate k M N₀) (nutritionLogisticRHS k M (nutritionRate k M N₀ t)) t := by
  have hpos := nutritionRate_pos hk hM hN₀ ht
  exact hasDerivAt_nutritionRate fun h0 ↦ by
    rw [nutritionRate_apply, h0, inv_zero] at hpos; exact lt_irrefl 0 hpos

/-- `nutritionRate k M N₀` solves `ODE.IsBernoulliLogisticSolOn` on `[0, ∞)` when `0 ≤ k`, `0 < M`,
and `0 < N₀`. -/
theorem isBernoulliLogisticSolOn_nutritionRate_Ici {k M N₀ : ℝ} (hk : 0 ≤ k) (hM : 0 < M)
    (hN₀ : 0 < N₀) :
    ODE.IsBernoulliLogisticSolOn (fun _ ↦ k) (fun _ ↦ k / M) (nutritionRate k M N₀) (Ici 0) := by
  rw [ODE.isBernoulliLogisticSolOn_iff]
  exact fun t ht ↦ by
    rw [← nutritionLogisticRHS_eq_bernoulli]
    exact (hasDerivAt_nutritionRate_of_mem_Ici hk hM hN₀ ht).hasDerivWithinAt

/-- **Uniqueness of positive solutions to the carbohydrate oxidation IVP on `[0, ∞)`.** Every
positive solution `N` of `N'(t) = nutritionLogisticRHS k M (N t)` within `[0, ∞)` (`0 ≤ k`, `0 < M`)
agrees on `[0, ∞)` with `nutritionRate k M (N 0)`. -/
theorem eqOn_nutritionRate_of_sol_Ici {k M : ℝ} {N : ℝ → ℝ} (hk : 0 ≤ k) (hM : 0 < M)
    (hsol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt N (nutritionLogisticRHS k M (N t)) (Ici 0) t)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < N t) :
    EqOn N (nutritionRate k M (N 0)) (Ici 0) := by
  have hbern : ODE.IsBernoulliLogisticSolOn (fun _ ↦ k) (fun _ ↦ k / M) N (Ici 0) := by
    rw [ODE.isBernoulliLogisticSolOn_iff]
    exact fun t ht ↦ by simpa only [nutritionLogisticRHS_eq_bernoulli] using hsol t ht
  have heq := ODE.eqOn_bernoulliLogisticIVP_of_isBernoulliLogisticSolOn
    continuousOn_const continuousOn_const hbern hpos
  exact fun t ht ↦ by
    rw [heq ht, ← nutritionRate_eq_bernoulliLogisticIVP hk hM (hpos 0 self_mem_Ici) ht]

/-- Strict monotonicity of `nutritionRate k M N₀` on `[0, ∞)` when `0 < k` and `0 < N₀ < M`. -/
theorem strictMonoOn_nutritionRate_Ici {k M N₀ : ℝ} (hk : 0 < k) (hN₀ : 0 < N₀) (hlt : N₀ < M) :
    StrictMonoOn (nutritionRate k M N₀) (Ici 0) := by
  have hM : 0 < M := hN₀.trans hlt
  have hsub_pos : 0 < 1 / N₀ - 1 / M := sub_pos.mpr (one_div_lt_one_div_of_lt hN₀ hlt)
  intro t₁ _ t₂ _ ht₁₂
  rw [nutritionRate_apply, nutritionRate_apply]
  have hexp_lt : Real.exp (-k * t₂) < Real.exp (-k * t₁) := Real.exp_lt_exp.mpr (by nlinarith)
  have hden_pos : 0 < 1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t₂) :=
    add_pos (one_div_pos.mpr hM) (mul_pos hsub_pos (Real.exp_pos _))
  have hden_lt : 1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t₂) <
      1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t₁) := by
    linarith [mul_lt_mul_of_pos_left hexp_lt hsub_pos]
  exact (inv_lt_inv₀ (hden_pos.trans hden_lt) hden_pos).mpr hden_lt

/-- When `0 < k` and `0 < N₀ < M`, `nutritionRate k M N₀ t ∈ [N₀, M)` for all `t ∈ [0, ∞)`. -/
theorem nutritionRate_mem_Ico {k M N₀ t : ℝ} (hk : 0 < k) (hN₀ : 0 < N₀) (hlt : N₀ < M)
    (ht : t ∈ Ici 0) : nutritionRate k M N₀ t ∈ Ico N₀ M := by
  have hM : 0 < M := hN₀.trans hlt
  refine ⟨?_, ?_⟩
  · calc N₀ = nutritionRate k M N₀ 0 := (nutritionRate_zero k hM.ne' hN₀.ne').symm
      _ ≤ nutritionRate k M N₀ t :=
        (strictMonoOn_nutritionRate_Ici hk hN₀ hlt).monotoneOn self_mem_Ici ht ht
  · rw [nutritionRate_apply]
    have hsub_pos : 0 < 1 / N₀ - 1 / M := sub_pos.mpr (one_div_lt_one_div_of_lt hN₀ hlt)
    have hden_gt : 1 / M < 1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t) :=
      lt_add_of_pos_right (1 / M) (mul_pos hsub_pos (Real.exp_pos _))
    simpa only [one_div, inv_inv] using
      (inv_lt_inv₀ ((one_div_pos.mpr hM).trans hden_gt) (one_div_pos.mpr hM)).mpr hden_gt

/-- Upper saturation bound `nutritionRate k M N₀ t ≤ M` on `[0, ∞)` when `0 ≤ k`, `0 < M`,
`0 < N₀`, and `N₀ ≤ M`. -/
theorem nutritionRate_le_max {k M N₀ t : ℝ} (hk : 0 ≤ k) (hM : 0 < M) (hN₀ : 0 < N₀)
    (hle : N₀ ≤ M) (ht : t ∈ Ici 0) : nutritionRate k M N₀ t ≤ M := by
  have hu_sol : ODE.IsBernoulliLogisticSolOn (fun _ ↦ k) (fun _ ↦ k / M) (fun _ ↦ M) (Ici 0) := by
    rw [ODE.isBernoulliLogisticSolOn_iff]; intro s _
    rw [show M * (k - k / M * M) = 0 by field_simp [hM.ne']; ring]
    exact hasDerivWithinAt_const s (Ici 0) M
  have hv_sol := isBernoulliLogisticSolOn_nutritionRate_Ici hk hM hN₀
  exact ODE.bernoulliLogistic_upper_comparison_Ici continuous_const hu_sol (fun _ _ ↦ hM)
    (fun s hs ↦ nutritionRate_pos hk hM hN₀ hs)
    (fun s hs ↦ (ODE.isBernoulliLogisticSolOn_iff _ _ _ _).mp hv_sol s hs)
    (fun _ _ ↦ le_rfl) (by rw [nutritionRate_zero k hM.ne' hN₀.ne']; exact hle) t ht

/-- Asymptotic saturation `nutritionRate k M N₀ t → M` as `t → +∞` when `0 < k`, `0 < M`, `0 < N₀`.
-/
theorem tendsto_nutritionRate_atTop {k M N₀ : ℝ} (hk : 0 < k) (hM : 0 < M) (hN₀ : 0 < N₀) :
    Tendsto (nutritionRate k M N₀) atTop (𝓝 M) := by
  have hper_sol := ODE.bernoulliPeriodicSol_const zero_lt_one hk (div_pos hk hM)
  rw [show k / (k / M) = M by field_simp [hk.ne', hM.ne']] at hper_sol
  have htend_abs := ODE.tendsto_abs_sub_bernoulliPeriodicSol_nhds_zero zero_lt_one
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    (fun _ ↦ div_nonneg hk.le hM.le)
    (by rw [ODE.periodicAverage_const one_ne_zero]; exact hk)
    (by rw [ODE.periodicAverage_const one_ne_zero]; exact div_pos hk hM)
    (isBernoulliLogisticSolOn_nutritionRate_Ici hk.le hM hN₀)
    (fun s hs ↦ nutritionRate_pos hk.le hM hN₀ hs)
  rw [hper_sol] at htend_abs; rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using htend_abs

/-- **Closed-form cumulative oxidized carbohydrates on `[0, T]`.** For `0 < k`, `0 < M`, `0 < N₀`,
and `0 ≤ T`, `0 < 1 + (N₀ / M) * (exp (k * T) - 1)` and
`∫ t in 0..T, nutritionRate k M N₀ t = (M / k) * log (1 + (N₀ / M) * (exp (k * T) - 1))`. -/
theorem integral_nutritionRate {k M N₀ T : ℝ} (hk : 0 < k) (hM : 0 < M) (hN₀ : 0 < N₀)
    (hT : 0 ≤ T) :
    0 < 1 + (N₀ / M) * (Real.exp (k * T) - 1) ∧
      (∫ t in (0 : ℝ)..T, nutritionRate k M N₀ t) =
        (M / k) * Real.log (1 + (N₀ / M) * (Real.exp (k * T) - 1)) := by
  let g : ℝ → ℝ := fun t ↦ 1 + (N₀ / M) * (Real.exp (k * t) - 1)
  have hg_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < g t := fun t ht ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg hN₀.le hM.le)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hk.le ht.1))))
  refine ⟨hg_pos T ⟨hT, le_rfl⟩, ?_⟩
  let Φ : ℝ → ℝ := fun t ↦ (M / k) * Real.log (g t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((N₀ / M) * (Real.exp (k * t) * k)) t := fun t ↦ by
    simpa only [g, mul_one, zero_add] using
      ((((hasDerivAt_id' t).const_mul k).exp.sub_const 1).const_mul (N₀ / M)).const_add 1
  have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt Φ (nutritionRate k M N₀ t) t := by
    intro t ht
    have hgt : g t ≠ 0 := (hg_pos t ht).ne'
    have hE : 0 < Real.exp (k * t) := Real.exp_pos _
    have hden_pos : 0 < 1 / M + (1 / N₀ - 1 / M) * Real.exp (-k * t) := by
      have hpos := nutritionRate_pos hk.le hM hN₀ ht.1
      rw [nutritionRate_apply] at hpos; exact inv_pos.mp hpos
    refine (((hg_deriv t).log hgt).const_mul (M / k)).congr_deriv ?_
    rw [nutritionRate_apply, inv_eq_one_div]
    rw [neg_mul, Real.exp_neg, inv_eq_one_div] at hden_pos ⊢
    dsimp only [g] at hgt ⊢
    field_simp [hk.ne', hM.ne', hN₀.ne', hE.ne', hgt, hden_pos.ne']; ring
  have hN_cont : ContinuousOn (nutritionRate k M N₀) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht ↦
      (hasDerivAt_nutritionRate_of_mem_Ici hk.le hM hN₀ ht.1).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hΦ_deriv t (Ioo_subset_Icc_self ht)) hN_cont.intervalIntegrable
  have hΦ0 : Φ 0 = 0 := by simp [Φ, g]
  rw [hftc, hΦ0, sub_zero]

/-! ### 4. Nondimensional scaling and exact equivalence -/

/-- Nondimensional internal-resistance parameter `ι = T / τ`. -/
noncomputable def nondimIota (T τ : ℝ) : ℝ := T / τ
lemma nondimIota_def (T τ : ℝ) : nondimIota T τ = T / τ := rfl
@[simp, grind =] lemma nondimIota_apply (T τ : ℝ) : nondimIota T τ = T / τ := rfl

/-- Nondimensional gravitational-slope parameter `β = g * T / (F * τ)`. -/
noncomputable def nondimBeta (g T F τ : ℝ) : ℝ := g * T / (F * τ)
lemma nondimBeta_def (g T F τ : ℝ) : nondimBeta g T F τ = g * T / (F * τ) := rfl
@[simp, grind =] lemma nondimBeta_apply (g T F τ : ℝ) : nondimBeta g T F τ = g * T / (F * τ) := rfl

/-- Nondimensional aerodynamic-drag parameter `γ = c * T * F * τ`. -/
def nondimGamma (c T F τ : ℝ) : ℝ := c * T * F * τ
lemma nondimGamma_def (c T F τ : ℝ) : nondimGamma c T F τ = c * T * F * τ := rfl
@[simp, grind =] lemma nondimGamma_apply (c T F τ : ℝ) : nondimGamma c T F τ = c * T * F * τ := rfl

/-- Nondimensional aerobic-supply parameter `κ = σ * T / E₀`. -/
noncomputable def nondimKappa (σ T E₀ : ℝ) : ℝ := σ * T / E₀
lemma nondimKappa_def (σ T E₀ : ℝ) : nondimKappa σ T E₀ = σ * T / E₀ := rfl
@[simp, grind =] lemma nondimKappa_apply (σ T E₀ : ℝ) : nondimKappa σ T E₀ = σ * T / E₀ := rfl

/-- Nondimensional mechanical-work parameter `χ = F ^ 2 * τ * T / E₀`. -/
noncomputable def nondimChi (F τ T E₀ : ℝ) : ℝ := F ^ 2 * τ * T / E₀
lemma nondimChi_def (F τ T E₀ : ℝ) : nondimChi F τ T E₀ = F ^ 2 * τ * T / E₀ := rfl
@[simp, grind =] lemma nondimChi_apply (F τ T E₀ : ℝ) :
    nondimChi F τ T E₀ = F ^ 2 * τ * T / E₀ := rfl

/-- Nondimensional carbohydrate-nutrition parameter `φ = ζ * M * T / (m * E₀)`. -/
noncomputable def nondimPhi (ζ M T m E₀ : ℝ) : ℝ := ζ * M * T / (m * E₀)
lemma nondimPhi_def (ζ M T m E₀ : ℝ) : nondimPhi ζ M T m E₀ = ζ * M * T / (m * E₀) := rfl
@[simp, grind =] lemma nondimPhi_apply (ζ M T m E₀ : ℝ) :
    nondimPhi ζ M T m E₀ = ζ * M * T / (m * E₀) := rfl

/-- Nondimensional fatigue-loss parameter `ω = K * F ^ 2 * τ * T ^ 2 / E₀`. -/
noncomputable def nondimOmega (K F τ T E₀ : ℝ) : ℝ := K * F ^ 2 * τ * T ^ 2 / E₀
lemma nondimOmega_def (K F τ T E₀ : ℝ) :
    nondimOmega K F τ T E₀ = K * F ^ 2 * τ * T ^ 2 / E₀ := rfl
@[simp, grind =] lemma nondimOmega_apply (K F τ T E₀ : ℝ) :
    nondimOmega K F τ T E₀ = K * F ^ 2 * τ * T ^ 2 / E₀ := rfl

/-- Nondimensional velocity right-hand side `ι * (f - v) - β * sin α - γ * v ^ 2`. -/
noncomputable def nondimVelocityRHS (ι β γ α f v : ℝ) : ℝ :=
  ι * (f - v) - β * Real.sin α - γ * v ^ 2
lemma nondimVelocityRHS_def (ι β γ α f v : ℝ) :
    nondimVelocityRHS ι β γ α f v = ι * (f - v) - β * Real.sin α - γ * v ^ 2 := rfl
@[simp, grind =] lemma nondimVelocityRHS_apply (ι β γ α f v : ℝ) :
    nondimVelocityRHS ι β γ α f v = ι * (f - v) - β * Real.sin α - γ * v ^ 2 := rfl

/-- Drag-free specialization (`γ = 0`) of `nondimVelocityRHS`. -/
lemma nondimVelocityRHS_zero_drag (ι β α f v : ℝ) :
    nondimVelocityRHS ι β 0 α f v = ι * (f - v) - β * Real.sin α := by
  simp [nondimVelocityRHS_apply]

/-- Nondimensional energy right-hand side `κ - χ * f * v + φ * N - ω * Q`. -/
def nondimEnergyRHS (κ χ φ ω f v N Q : ℝ) : ℝ := κ - χ * f * v + φ * N - ω * Q
lemma nondimEnergyRHS_def (κ χ φ ω f v N Q : ℝ) :
    nondimEnergyRHS κ χ φ ω f v N Q = κ - χ * f * v + φ * N - ω * Q := rfl
@[simp, grind =] lemma nondimEnergyRHS_apply (κ χ φ ω f v N Q : ℝ) :
    nondimEnergyRHS κ χ φ ω f v N Q = κ - χ * f * v + φ * N - ω * Q := rfl

private lemma hasDerivWithinAt_time_value_scale {T S : ℝ} {u : ℝ → ℝ} {d s : ℝ}
    (hT : 0 < T) (hu : HasDerivWithinAt u d (Icc 0 T) (T * s)) :
    HasDerivWithinAt (fun r ↦ u (T * r) / S) (d * T / S) (Icc 0 1) s := by
  have hmap : MapsTo (fun r ↦ T * r) (Icc 0 1) (Icc 0 T) :=
    fun r hr ↦ ⟨mul_nonneg hT.le hr.1, by nlinarith [hr.2]⟩
  have hlin : HasDerivWithinAt (fun r ↦ T * r) T (Icc 0 1) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul T).hasDerivWithinAt
  exact (hu.comp s hlin hmap).div_const S

private lemma hasDerivWithinAt_of_time_value_scale {T S : ℝ} {u : ℝ → ℝ} {dStar t : ℝ}
    (hT : 0 < T) (hS : S ≠ 0)
    (huStar : HasDerivWithinAt (fun r ↦ u (T * r) / S) dStar (Icc 0 1) (t / T)) :
    HasDerivWithinAt u (S * dStar / T) (Icc 0 T) t := by
  have hmap : MapsTo (fun z ↦ z / T) (Icc 0 T) (Icc 0 1) :=
    fun z hz ↦ ⟨div_nonneg hz.1 hT.le, (div_le_one hT).mpr hz.2⟩
  have hlin : HasDerivWithinAt (fun z ↦ z / T) (1 / T) (Icc 0 T) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).div_const T).hasDerivWithinAt
  refine (((huStar.comp t hlin hmap).const_mul S).congr (fun z _ ↦ ?_) ?_).congr_deriv (by ring)
  · dsimp only [Function.comp_def]; rw [mul_div_cancel₀ z hT.ne', mul_div_cancel₀ _ hS]
  · dsimp only [Function.comp_def]; rw [mul_div_cancel₀ t hT.ne', mul_div_cancel₀ _ hS]

/-- **Bidirectional nondimensional scaling equivalence.** For `0 < T`, `0 < F`, `0 < τ`, `0 < E₀`,
`0 < M`, `0 < K`, and `0 < m`, `(x, v, E, Q, f)` solves `IsDimTrailSolOn` on `[0, T]` if and only if
the scaled variables satisfy initial values `(0, 0, 1, 0)`, box bounds in `[0, 1]`, and the
nondimensional ODE system on `[0, 1]`. -/
theorem isDimTrailSolOn_iff_nondim {T g τ c σ ζ m K F E₀ M : ℝ} {α N f x v E Q : ℝ → ℝ}
    (hT : 0 < T) (hF : 0 < F) (hτ : 0 < τ) (hE₀ : 0 < E₀) (hM : 0 < M) (hK : 0 < K)
    (hm : 0 < m) :
    let xStar : ℝ → ℝ := fun s ↦ x (T * s) / (F * τ * T)
    let vStar : ℝ → ℝ := fun s ↦ v (T * s) / (F * τ)
    let EStar : ℝ → ℝ := fun s ↦ E (T * s) / E₀
    let QStar : ℝ → ℝ := fun s ↦ Q (T * s) / (K * F ^ 2 * τ * T)
    let fStar : ℝ → ℝ := fun s ↦ f (T * s) / F
    let NStar : ℝ → ℝ := fun s ↦ N (T * s) / M
    let αStar : ℝ → ℝ := fun y ↦ α (F * τ * T * y)
    let ι : ℝ := nondimIota T τ
    let β : ℝ := nondimBeta g T F τ
    let γ : ℝ := nondimGamma c T F τ
    let κ : ℝ := nondimKappa σ T E₀
    let χ : ℝ := nondimChi F τ T E₀
    let φ : ℝ := nondimPhi ζ M T m E₀
    let ω : ℝ := nondimOmega K F τ T E₀
    IsDimTrailSolOn T g τ c σ ζ m K F E₀ α N f x v E Q ↔
      xStar 0 = 0 ∧ vStar 0 = 0 ∧ EStar 0 = 1 ∧ QStar 0 = 0 ∧
        (∀ s ∈ Icc 0 1, fStar s ∈ Icc 0 1 ∧ EStar s ∈ Icc 0 1) ∧
        ∀ s ∈ Icc 0 1,
          HasDerivWithinAt xStar (vStar s) (Icc 0 1) s ∧
          HasDerivWithinAt vStar (nondimVelocityRHS ι β γ (αStar (xStar s)) (fStar s) (vStar s))
            (Icc 0 1) s ∧
          HasDerivWithinAt EStar
            (nondimEnergyRHS κ χ φ ω (fStar s) (vStar s) (NStar s) (QStar s)) (Icc 0 1) s ∧
          HasDerivWithinAt QStar (fStar s * vStar s) (Icc 0 1) s := by
  intro xStar vStar EStar QStar fStar NStar αStar ι β γ κ χ φ ω
  have hSx : 0 < F * τ * T := by positivity
  have hSv : 0 < F * τ := by positivity
  have hSQ : 0 < K * F ^ 2 * τ * T := by positivity
  have hα_eq : ∀ z : ℝ, αStar (x z / (F * τ * T)) = α (x z) := fun z ↦ by
    dsimp only [αStar]; rw [mul_div_cancel₀ _ hSx.ne']
  constructor
  · intro hdim
    refine ⟨by simp [xStar, hdim.init_x], by simp [vStar, hdim.init_v],
      by simp [EStar, hdim.init_E, div_self hE₀.ne'], by simp [QStar, hdim.init_Q], ?_, ?_⟩
    · intro s hs
      have hTs : T * s ∈ Icc 0 T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
      exact ⟨⟨div_nonneg (hdim.force_mem_Icc hTs).1 hF.le,
          (div_le_one hF).mpr (hdim.force_mem_Icc hTs).2⟩,
        ⟨div_nonneg (hdim.energy_mem_Icc hTs).1 hE₀.le,
          (div_le_one hE₀).mpr (hdim.energy_mem_Icc hTs).2⟩⟩
    · intro s hs
      have hTs : T * s ∈ Icc 0 T := ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (hasDerivWithinAt_time_value_scale hT (hdim.hasDerivWithinAt_x hTs)).congr_deriv ?_
        dsimp only [vStar]; field_simp [hT.ne', hF.ne', hτ.ne']
      · refine (hasDerivWithinAt_time_value_scale hT (hdim.hasDerivWithinAt_v hTs)).congr_deriv ?_
        dsimp only [xStar, vStar, fStar, ι, β, γ]
        rw [hα_eq (T * s), dimVelocityRHS_apply, nondimVelocityRHS_apply, nondimIota_apply,
          nondimBeta_apply, nondimGamma_apply]
        field_simp [hT.ne', hF.ne', hτ.ne']; ring
      · refine (hasDerivWithinAt_time_value_scale hT (hdim.hasDerivWithinAt_E hTs)).congr_deriv ?_
        dsimp only [vStar, QStar, fStar, NStar, κ, χ, φ, ω]
        rw [dimEnergyRHS_apply, nondimEnergyRHS_apply, nondimKappa_apply, nondimChi_apply,
          nondimPhi_apply, nondimOmega_apply]
        field_simp [hT.ne', hF.ne', hτ.ne', hE₀.ne', hM.ne', hK.ne', hm.ne']
      · refine (hasDerivWithinAt_time_value_scale hT (hdim.hasDerivWithinAt_Q hTs)).congr_deriv ?_
        dsimp only [vStar, fStar]; rw [dimFatigueRHS_apply]
        field_simp [hT.ne', hF.ne', hτ.ne', hK.ne']
  · rintro ⟨hx0, hv0, hE0, hQ0, hbox, hderiv⟩
    rw [isDimTrailSolOn_iff]
    refine ⟨by simpa [xStar, div_eq_zero_iff, hSx.ne'] using hx0,
      by simpa [vStar, div_eq_zero_iff, hSv.ne'] using hv0,
      by simpa [EStar, div_eq_iff hE₀.ne'] using hE0,
      by simpa [QStar, div_eq_zero_iff, hSQ.ne'] using hQ0, ?_, ?_⟩
    · intro t ht
      have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
      obtain ⟨hf_s, hE_s⟩ := hbox (t / T) hs
      have hTt : T * (t / T) = t := mul_div_cancel₀ t hT.ne'
      dsimp only [fStar, EStar] at hf_s hE_s; rw [hTt] at hf_s hE_s
      exact ⟨⟨by simpa using (le_div_iff₀ hF).mp hf_s.1, (div_le_one hF).mp hf_s.2⟩,
        ⟨by simpa using (le_div_iff₀ hE₀).mp hE_s.1, (div_le_one hE₀).mp hE_s.2⟩⟩
    · intro t ht
      have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
      have hTt : T * (t / T) = t := mul_div_cancel₀ t hT.ne'
      obtain ⟨hdx, hdv, hdE, hdQ⟩ := hderiv (t / T) hs
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (hasDerivWithinAt_of_time_value_scale hT hSx.ne' hdx).congr_deriv ?_
        dsimp only [vStar]; rw [hTt]; field_simp [hT.ne', hF.ne', hτ.ne']
      · refine (hasDerivWithinAt_of_time_value_scale hT hSv.ne' hdv).congr_deriv ?_
        dsimp only [xStar, vStar, fStar, ι, β, γ]
        rw [hTt, hα_eq t, dimVelocityRHS_apply, nondimVelocityRHS_apply, nondimIota_apply,
          nondimBeta_apply, nondimGamma_apply]
        field_simp [hT.ne', hF.ne', hτ.ne']; ring
      · refine (hasDerivWithinAt_of_time_value_scale hT hE₀.ne' hdE).congr_deriv ?_
        dsimp only [vStar, QStar, fStar, NStar, κ, χ, φ, ω]
        rw [hTt, dimEnergyRHS_apply, nondimEnergyRHS_apply, nondimKappa_apply, nondimChi_apply,
          nondimPhi_apply, nondimOmega_apply]
        field_simp [hT.ne', hF.ne', hτ.ne', hE₀.ne', hM.ne', hK.ne', hm.ne']
      · refine (hasDerivWithinAt_of_time_value_scale hT hSQ.ne' hdQ).congr_deriv ?_
        dsimp only [vStar, fStar]; rw [hTt, dimFatigueRHS_apply]
        field_simp [hT.ne', hF.ne', hτ.ne', hK.ne']

/-! ### 5. Primal processes, Erratum 1 infeasibility counterexample, repairs, and witnesses -/

/-- Piecewise-smooth primal trajectory-control process `(x, v, E, Q, f)` on `[0, 1]` for the
nondimensional generalized Keller system with initial state `(x₀, v₀, E₀, Q₀)`. -/
def IsPiecewiseTrailProcess (ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ)
    (α N x v E Q f : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ v 0 = v₀ ∧ E 0 = E₀ ∧ Q 0 = Q₀ ∧
    ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
    ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
    AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
    (∀ t ∈ Icc 0 1, f t ∈ Icc 0 1 ∧ E t ∈ Icc 0 1) ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 1 \ (F : Set ℝ),
      HasDerivAt x (v t) t ∧
      HasDerivAt v (nondimVelocityRHS ι β γ (α (x t)) (f t) (v t)) t ∧
      HasDerivAt E (nondimEnergyRHS κ χ φ ω (f t) (v t) (N t) (Q t)) t ∧
      HasDerivAt Q (f t * v t) t

lemma isPiecewiseTrailProcess_def (ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ) (α N x v E Q f : ℝ → ℝ) :
    IsPiecewiseTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f =
      (x 0 = x₀ ∧ v 0 = v₀ ∧ E 0 = E₀ ∧ Q 0 = Q₀ ∧
        ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
        ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
        AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
        (∀ t ∈ Icc 0 1, f t ∈ Icc 0 1 ∧ E t ∈ Icc 0 1) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 1 \ (F : Set ℝ),
          HasDerivAt x (v t) t ∧
          HasDerivAt v (nondimVelocityRHS ι β γ (α (x t)) (f t) (v t)) t ∧
          HasDerivAt E (nondimEnergyRHS κ χ φ ω (f t) (v t) (N t) (Q t)) t ∧
          HasDerivAt Q (f t * v t) t) := rfl

@[simp, grind =] lemma isPiecewiseTrailProcess_iff {ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ}
    {α N x v E Q f : ℝ → ℝ} :
    IsPiecewiseTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f ↔
      x 0 = x₀ ∧ v 0 = v₀ ∧ E 0 = E₀ ∧ Q 0 = Q₀ ∧
        ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
        ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
        AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
        (∀ t ∈ Icc 0 1, f t ∈ Icc 0 1 ∧ E t ∈ Icc 0 1) ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 1 \ (F : Set ℝ),
          HasDerivAt x (v t) t ∧
          HasDerivAt v (nondimVelocityRHS ι β γ (α (x t)) (f t) (v t)) t ∧
          HasDerivAt E (nondimEnergyRHS κ χ φ ω (f t) (v t) (N t) (Q t)) t ∧
          HasDerivAt Q (f t * v t) t := Iff.rfl

/-- Carathéodory integral trajectory-control process `(x, v, E, Q, f)` on `[0, 1]`. -/
def IsCaratheodoryTrailProcess (ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ)
    (α N x v E Q f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) ∧
    (∀ t ∈ Icc 0 1, E t ∈ Icc 0 1) ∧
    ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
    ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
    ∀ t ∈ Icc 0 1,
      x t = x₀ + ∫ s in 0..t, v s ∧
      v t = v₀ + ∫ s in 0..t, nondimVelocityRHS ι β γ (α (x s)) (f s) (v s) ∧
      E t = E₀ + ∫ s in 0..t, nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s) ∧
      Q t = Q₀ + ∫ s in 0..t, f s * v s

lemma isCaratheodoryTrailProcess_def (ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ) (α N x v E Q f : ℝ → ℝ) :
    IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f =
      (AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) ∧
        (∀ t ∈ Icc 0 1, E t ∈ Icc 0 1) ∧
        ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
        ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
        ∀ t ∈ Icc 0 1,
          x t = x₀ + ∫ s in 0..t, v s ∧
          v t = v₀ + ∫ s in 0..t, nondimVelocityRHS ι β γ (α (x s)) (f s) (v s) ∧
          E t = E₀ + ∫ s in 0..t, nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s) ∧
          Q t = Q₀ + ∫ s in 0..t, f s * v s) := rfl

@[simp, grind =] lemma isCaratheodoryTrailProcess_iff {ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ}
    {α N x v E Q f : ℝ → ℝ} :
    IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f ↔
      AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) ∧
        (∀ t ∈ Icc 0 1, E t ∈ Icc 0 1) ∧
        ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
        ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
        ∀ t ∈ Icc 0 1,
          x t = x₀ + ∫ s in 0..t, v s ∧
          v t = v₀ + ∫ s in 0..t, nondimVelocityRHS ι β γ (α (x s)) (f s) (v s) ∧
          E t = E₀ + ∫ s in 0..t, nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s) ∧
          Q t = Q₀ + ∫ s in 0..t, f s * v s := Iff.rfl

/-- Carathéodory trajectory-control process `(x, v, E, Q, f, w)` with nonnegative tank-overflow
dissipation `0 ≤ w(t)` a.e. on `[0, 1]`. -/
def IsOverflowTrailProcess (ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ)
    (α N x v E Q f w : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
    AEStronglyMeasurable w (volume.restrict (Icc 0 1)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 1), 0 ≤ w t) ∧
    (∀ t ∈ Icc 0 1, E t ∈ Icc 0 1) ∧
    ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
    ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
    ∀ t ∈ Icc 0 1,
      x t = x₀ + ∫ s in 0..t, v s ∧
      v t = v₀ + ∫ s in 0..t, nondimVelocityRHS ι β γ (α (x s)) (f s) (v s) ∧
      E t = E₀ + ∫ s in 0..t, (nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s) - w s) ∧
      Q t = Q₀ + ∫ s in 0..t, f s * v s

lemma isOverflowTrailProcess_def (ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ)
    (α N x v E Q f w : ℝ → ℝ) :
    IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w =
      (AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
        AEStronglyMeasurable w (volume.restrict (Icc 0 1)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 1), 0 ≤ w t) ∧
        (∀ t ∈ Icc 0 1, E t ∈ Icc 0 1) ∧
        ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
        ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
        ∀ t ∈ Icc 0 1,
          x t = x₀ + ∫ s in 0..t, v s ∧
          v t = v₀ + ∫ s in 0..t, nondimVelocityRHS ι β γ (α (x s)) (f s) (v s) ∧
          E t = E₀ + ∫ s in 0..t, (nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s) - w s) ∧
          Q t = Q₀ + ∫ s in 0..t, f s * v s) := rfl

@[simp, grind =] lemma isOverflowTrailProcess_iff {ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ}
    {α N x v E Q f w : ℝ → ℝ} :
    IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w ↔
      AEStronglyMeasurable f (volume.restrict (Icc 0 1)) ∧
        AEStronglyMeasurable w (volume.restrict (Icc 0 1)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 1), 0 ≤ w t) ∧
        (∀ t ∈ Icc 0 1, E t ∈ Icc 0 1) ∧
        ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
        ContinuousOn E (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) ∧
        ∀ t ∈ Icc 0 1,
          x t = x₀ + ∫ s in 0..t, v s ∧
          v t = v₀ + ∫ s in 0..t, nondimVelocityRHS ι β γ (α (x s)) (f s) (v s) ∧
          E t = E₀ + ∫ s in 0..t, (nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s) - w s) ∧
          Q t = Q₀ + ∫ s in 0..t, f s * v s := Iff.rfl

section ProcessGetters

variable {ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ} {α N x v E Q f w : ℝ → ℝ}

theorem IsCaratheodoryTrailProcess.init_x
    (h : IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) : x 0 = x₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1

theorem IsCaratheodoryTrailProcess.init_v
    (h : IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) : v 0 = v₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.1

theorem IsCaratheodoryTrailProcess.init_E
    (h : IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) : E 0 = E₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.2.1

theorem IsCaratheodoryTrailProcess.init_Q
    (h : IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) : Q 0 = Q₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.2.2

theorem IsCaratheodoryTrailProcess.final_x
    (h : IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    x 1 = x₀ + ∫ s in 0..1, v s := (h.2.2.2.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩).1

theorem IsOverflowTrailProcess.init_x
    (h : IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) : x 0 = x₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1

theorem IsOverflowTrailProcess.init_v
    (h : IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) : v 0 = v₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.1

theorem IsOverflowTrailProcess.init_E
    (h : IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) : E 0 = E₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.2.1

theorem IsOverflowTrailProcess.init_Q
    (h : IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) : Q 0 = Q₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    (h.2.2.2.2.2.2.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.2.2

theorem IsOverflowTrailProcess.final_x
    (h : IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) :
    x 1 = x₀ + ∫ s in 0..1, v s := (h.2.2.2.2.2.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩).1

/-- Embedding of `IsCaratheodoryTrailProcess` into `IsOverflowTrailProcess` at `w = fun _ ↦ 0`. -/
theorem IsCaratheodoryTrailProcess.isOverflowTrailProcess_zero
    (h : IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    IsOverflowTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f (fun _ ↦ 0) := by
  rcases h with ⟨hf_meas, hf_ae, hE_box, hx_c, hv_c, hE_c, hQ_c, hint⟩
  refine ⟨hf_meas, aestronglyMeasurable_const, hf_ae, Eventually.of_forall fun _ ↦ le_rfl,
    hE_box, hx_c, hv_c, hE_c, hQ_c, fun t ht ↦ ?_⟩
  obtain ⟨hx_t, hv_t, hE_t, hQ_t⟩ := hint t ht
  exact ⟨hx_t, hv_t, by simpa only [sub_zero] using hE_t, hQ_t⟩

end ProcessGetters

private lemma integrableOn_control_Icc {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) :
    IntegrableOn f (Icc 0 1) volume :=
  (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (1 : ℝ))).mono' hf_meas
    (hf_ae.mono fun _ hs ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)

private lemma integrableOn_control_mul_continuousOn {f v : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1)
    (hv_cont : ContinuousOn v (Icc 0 1)) :
    IntegrableOn (fun s ↦ f s * v s) (Icc 0 1) volume :=
  ((hv_cont.integrableOn_compact isCompact_Icc).norm).mono'
    (hf_meas.mul (hv_cont.aestronglyMeasurable measurableSet_Icc))
    (hf_ae.mono fun s hs ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg (v s)) hs.2)

private lemma integrableOn_nondimEnergyRHS (κ χ φ ω : ℝ) {f v N Q : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1)
    (hv_c : ContinuousOn v (Icc 0 1)) (hN : ContinuousOn N (Icc 0 1))
    (hQ_c : ContinuousOn Q (Icc 0 1)) :
    IntegrableOn (fun s ↦ nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s)) (Icc 0 1) volume := by
  have hκ : IntegrableOn (fun _ : ℝ ↦ κ) (Icc 0 1) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hfv := integrableOn_control_mul_continuousOn hf_meas hf_ae hv_c
  have hχfv : IntegrableOn (fun s ↦ χ * f s * v s) (Icc 0 1) volume :=
    (hfv.const_mul χ).congr (Eventually.of_forall fun s ↦ (mul_assoc χ (f s) (v s)).symm)
  have hφN : IntegrableOn (fun s ↦ φ * N s) (Icc 0 1) volume :=
    (continuousOn_const.fun_mul hN).integrableOn_compact isCompact_Icc
  have hωQ : IntegrableOn (fun s ↦ ω * Q s) (Icc 0 1) volume :=
    (continuousOn_const.fun_mul hQ_c).integrableOn_compact isCompact_Icc
  exact ((hκ.sub hχfv).add hφN).sub hωQ

private lemma eq_init_add_integral_of_hasDerivAt_off_finset {u g : ℝ → ℝ} {u₀ : ℝ}
    {F : Finset ℝ} (hu0 : u 0 = u₀) (hu_cont : ContinuousOn u (Icc 0 1))
    (hg_int : IntegrableOn g (Icc 0 1) volume)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt u (g s) s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u t = u₀ + ∫ s in 0..t, g s := by
  have hsub : uIcc 0 t ⊆ Icc 0 1 := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (hu_cont.mono hsub)
    (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩)
    ((hg_int.mono_set hsub).intervalIntegrable)
  rw [hftc, hu0]; ring

/-- Every `IsPiecewiseTrailProcess` is an `IsCaratheodoryTrailProcess` whenever `α` is continuous
on `ℝ` and `N` is continuous on `[0, 1]`. -/
theorem IsPiecewiseTrailProcess.isCaratheodoryTrailProcess
    {ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ} {α N x v E Q f : ℝ → ℝ}
    (hp : IsPiecewiseTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f)
    (hα : Continuous α) (hN : ContinuousOn N (Icc 0 1)) :
    IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f := by
  rcases hp with ⟨hx0, hv0, hE0, hQ0, hx_c, hv_c, hE_c, hQ_c, hf_meas, hbox, F, hderiv⟩
  have hf_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hbox t ht).1
  have hf_int := integrableOn_control_Icc hf_meas hf_ae
  have hv_int : IntegrableOn v (Icc 0 1) volume := hv_c.integrableOn_compact isCompact_Icc
  have hfv_int := integrableOn_control_mul_continuousOn hf_meas hf_ae hv_c
  have hsin_int : IntegrableOn (fun s ↦ β * Real.sin (α (x s))) (Icc 0 1) volume :=
    (continuousOn_const.fun_mul ((Real.continuous_sin.comp hα).comp_continuousOn hx_c))
      |>.integrableOn_compact isCompact_Icc
  have hv2_int : IntegrableOn (fun s ↦ γ * v s ^ 2) (Icc 0 1) volume :=
    (continuousOn_const.fun_mul (hv_c.pow 2)).integrableOn_compact isCompact_Icc
  have hvRHS_int :
      IntegrableOn (fun s ↦ nondimVelocityRHS ι β γ (α (x s)) (f s) (v s)) (Icc 0 1) volume :=
    (((hf_int.sub hv_int).const_mul ι).sub hsin_int).sub hv2_int
  have hERHS_int := integrableOn_nondimEnergyRHS κ χ φ ω hf_meas hf_ae hv_c hN hQ_c
  refine ⟨hf_meas, hf_ae, fun t ht ↦ (hbox t ht).2, hx_c, hv_c, hE_c, hQ_c, fun t ht ↦ ?_⟩
  exact ⟨eq_init_add_integral_of_hasDerivAt_off_finset hx0 hx_c hv_int
      (fun s hs ↦ (hderiv s hs).1) ht,
    eq_init_add_integral_of_hasDerivAt_off_finset hv0 hv_c hvRHS_int
      (fun s hs ↦ (hderiv s hs).2.1) ht,
    eq_init_add_integral_of_hasDerivAt_off_finset hE0 hE_c hERHS_int
      (fun s hs ↦ (hderiv s hs).2.2.1) ht,
    eq_init_add_integral_of_hasDerivAt_off_finset hQ0 hQ_c hfv_int
      (fun s hs ↦ (hderiv s hs).2.2.2) ht⟩

/-- **Unit-initial-energy Carathéodory infeasibility theorem.** Whenever `N` is continuous on
`[0, 1]` and `0 < κ + φ * N 0`, no `IsCaratheodoryTrailProcess` exists from `(0, 0, 1, 0)`. -/
theorem not_exists_caratheodoryTrailProcess_unit_init
    (ι β γ : ℝ) {κ χ φ ω : ℝ} (α : ℝ → ℝ) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc 0 1)) (hpos : 0 < κ + φ * N 0) :
    ¬ ∃ x v E Q f, IsCaratheodoryTrailProcess ι β γ κ χ φ ω 0 0 1 0 α N x v E Q f := by
  rintro ⟨x, v, E, Q, f, hproc⟩
  have hv0 : v 0 = 0 := hproc.init_v
  have hQ0 : Q 0 = 0 := hproc.init_Q
  rcases hproc with ⟨hf_meas, hf_ae, hE_box, _, hv_c, _, hQ_c, hint⟩
  let L : ℝ → ℝ := fun s ↦ κ - |χ| * |v s| + φ * N s - |ω| * |Q s|
  have hL_cont : ContinuousOn L (Icc 0 1) :=
    ((continuousOn_const.fun_sub (continuousOn_const.fun_mul hv_c.abs)).fun_add
      (continuousOn_const.fun_mul hN)).fun_sub (continuousOn_const.fun_mul hQ_c.abs)
  have hL0 : L 0 = κ + φ * N 0 := by simp [L, hv0, hQ0]
  let μ₀ : ℝ := (κ + φ * N 0) / 2
  have hμ₀ : 0 < μ₀ := half_pos hpos
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hL_cont 0 ⟨le_rfl, zero_le_one⟩) μ₀ hμ₀
  let t₁ : ℝ := min (δ / 2) 1
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ) zero_lt_one
  have ht₁_le_one : t₁ ≤ 1 := min_le_right _ _
  have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁_pos.le, ht₁_le_one⟩
  have hL_ge : ∀ s ∈ Icc 0 t₁, μ₀ ≤ L s := by
    intro s hs
    have hlt := hclose ⟨hs.1, hs.2.trans ht₁_le_one⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
    rw [Real.dist_eq, hL0, abs_lt] at hlt
    dsimp only [μ₀] at hlt ⊢; linarith [hlt.1]
  let g : ℝ → ℝ := fun s ↦ nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s)
  have hg_int : IntervalIntegrable g volume 0 t₁ :=
    ((integrableOn_nondimEnergyRHS κ χ φ ω hf_meas hf_ae hv_c hN hQ_c).mono_set
      (by rw [uIcc_of_le ht₁_pos.le]; exact Icc_subset_Icc_right ht₁_le_one)).intervalIntegrable
  have hf_ae_t₁ : ∀ᵐ s ∂volume.restrict (Icc 0 t₁), f s ∈ Icc 0 1 :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht₁_le_one) hf_ae
  have hae_le : (fun _ : ℝ ↦ μ₀) ≤ᵐ[volume.restrict (Icc 0 t₁)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae_t₁] with s hs hfs
    have hμ_L : μ₀ ≤ L s := hL_ge s hs
    have habs_f : |f s| ≤ 1 := by rw [abs_of_nonneg hfs.1]; exact hfs.2
    have hχ_le : χ * f s * v s ≤ |χ| * |v s| := by
      calc χ * f s * v s ≤ |χ * f s * v s| := le_abs_self _
        _ = |χ| * |f s| * |v s| := by rw [abs_mul, abs_mul]
        _ ≤ |χ| * 1 * |v s| := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left habs_f (abs_nonneg χ)) (abs_nonneg (v s))
        _ = |χ| * |v s| := by ring
    have hω_le : ω * Q s ≤ |ω| * |Q s| := (le_abs_self _).trans_eq (abs_mul ω (Q s))
    dsimp only [L, g] at hμ_L ⊢; rw [nondimEnergyRHS_apply]; linarith
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht₁_pos.le
    intervalIntegrable_const hg_int hae_le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  linarith [(hint t₁ ht₁_mem).2.2.1, (hE_box t₁ ht₁_mem).2, mul_pos ht₁_pos hμ₀]

/-- **Unit-initial-energy piecewise-smooth infeasibility corollary.** When `α` is continuous on
`ℝ`, `N` is continuous on `[0, 1]`, and `0 < κ + φ * N 0`, no `IsPiecewiseTrailProcess` exists from
`(0, 0, 1, 0)`. -/
theorem not_exists_piecewiseTrailProcess_unit_init
    (ι β γ : ℝ) {κ χ φ ω : ℝ} {α N : ℝ → ℝ}
    (hα : Continuous α) (hN : ContinuousOn N (Icc 0 1)) (hpos : 0 < κ + φ * N 0) :
    ¬ ∃ x v E Q f, IsPiecewiseTrailProcess ι β γ κ χ φ ω 0 0 1 0 α N x v E Q f := by
  rintro ⟨x, v, E, Q, f, hp⟩
  exact not_exists_caratheodoryTrailProcess_unit_init ι β γ α hN hpos
    ⟨x, v, E, Q, f, hp.isCaratheodoryTrailProcess hα hN⟩

/-- Concrete instantiation of `not_exists_caratheodoryTrailProcess_unit_init` at the 20 km
benchmark parameters `κ = 62.86` and `φ = 13.91` when `0 ≤ N 0`. -/
theorem not_exists_caratheodoryTrailProcess_table4
    (ι β γ χ ω : ℝ) (α : ℝ → ℝ) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc 0 1)) (hN0 : 0 ≤ N 0) :
    ¬ ∃ x v E Q f, IsCaratheodoryTrailProcess ι β γ 62.86 χ 13.91 ω 0 0 1 0 α N x v E Q f :=
  not_exists_caratheodoryTrailProcess_unit_init ι β γ α hN (by linarith)

/-- **Sub-capacity initial-energy feasibility.** On flat terrain (`α = 0`), whenever `0 ≤ E₀`,
`0 ≤ κ`, `0 ≤ φ`, `N` is continuous on `[0, 1]` with `0 ≤ N t ≤ 1`, and `E₀ + κ + φ ≤ 1`, the
resting trajectory `f = 0` satisfies `IsPiecewiseTrailProcess`. -/
theorem exists_piecewiseTrailProcess_of_subcap_init
    (ι β γ χ ω : ℝ) {E₀ κ φ : ℝ} {N : ℝ → ℝ}
    (hE₀ : 0 ≤ E₀) (hκ : 0 ≤ κ) (hφ : 0 ≤ φ)
    (hN_cont : ContinuousOn N (Icc 0 1))
    (hN_bounds : ∀ t ∈ Icc 0 1, 0 ≤ N t ∧ N t ≤ 1) (hcap : E₀ + κ + φ ≤ 1) :
    ∃ x v E Q f, IsPiecewiseTrailProcess ι β γ κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f := by
  let NExt : ℝ → ℝ := fun s ↦ N (projIcc 0 1 zero_le_one s)
  have hNExt_cont : Continuous NExt :=
    hN_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hNExt_eq : ∀ s ∈ Icc (0 : ℝ) 1, NExt s = N s := fun s hs ↦ by
    simp [NExt, projIcc_of_mem zero_le_one hs]
  have hRHS_cont : Continuous (fun s ↦ κ + φ * NExt s) :=
    continuous_const.fun_add (continuous_const.fun_mul hNExt_cont)
  let E : ℝ → ℝ := fun t ↦ E₀ + ∫ s in (0 : ℝ)..t, (κ + φ * NExt s)
  have hE_cont : Continuous E :=
    continuous_const.fun_add (intervalIntegral.continuous_primitive
      (fun a b ↦ hRHS_cont.intervalIntegrable a b) 0)
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, E, fun _ ↦ 0, fun _ ↦ 0,
    rfl, rfl, by simp [E], rfl,
    continuousOn_const, continuousOn_const, hE_cont.continuousOn, continuousOn_const,
    aestronglyMeasurable_const, ?_, ∅, ?_⟩
  · intro t ht
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (κ + φ * NExt s) :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦ by
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        rw [hNExt_eq s hs01]; exact add_nonneg hκ (mul_nonneg hφ (hN_bounds s hs01).1)
    have hle_int : (∫ s in (0 : ℝ)..t, (κ + φ * NExt s)) ≤ ∫ _ in (0 : ℝ)..t, (κ + φ) :=
      intervalIntegral.integral_mono_on ht.1 (hRHS_cont.intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs ↦ by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
          rw [hNExt_eq s hs01]; nlinarith [(hN_bounds s hs01).2]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    exact ⟨⟨le_rfl, zero_le_one⟩,
      by dsimp only [E]; linarith, by dsimp only [E]; nlinarith [ht.2]⟩
  · intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht.1
    refine ⟨hasDerivAt_const t 0, ?_, ?_, by simpa only [mul_zero] using hasDerivAt_const t (0 : ℝ)⟩
    · rw [show nondimVelocityRHS ι β γ 0 0 0 = 0 by simp [nondimVelocityRHS_apply]]
      exact hasDerivAt_const t 0
    · refine ((hasDerivAt_const t E₀).add
        (hRHS_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
      rw [zero_add, hNExt_eq t ht01, nondimEnergyRHS_apply]; ring

private noncomputable def activeVel (ι t : ℝ) : ℝ := 1 - Real.exp (-ι * t)
private noncomputable def activePos (ι t : ℝ) : ℝ := t + (Real.exp (-ι * t) - 1) / ι

private lemma active_kinematics {ι : ℝ} (hι : 0 < ι) (β : ℝ) :
    activePos ι 0 = 0 ∧ activeVel ι 0 = 0 ∧
      Continuous (activePos ι) ∧ Continuous (activeVel ι) ∧
      (∀ t : ℝ, HasDerivAt (activePos ι) (activeVel ι t) t) ∧
      (∀ t : ℝ, HasDerivAt (activeVel ι) (nondimVelocityRHS ι β 0 0 1 (activeVel ι t)) t) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, 0 < activeVel ι t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, activeVel ι t ∈ Icc 0 1 ∧ activePos ι t ∈ Icc 0 1) ∧
      0 < activePos ι 1 := by
  have hv_c : Continuous (activeVel ι) :=
    continuous_const.fun_sub (Real.continuous_exp.comp (continuous_const.fun_mul continuous_id))
  have hx_c : Continuous (activePos ι) :=
    continuous_id.fun_add
      (((Real.continuous_exp.comp (continuous_const.fun_mul continuous_id)).fun_sub
        continuous_const).div_const ι)
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-ι * s)) (Real.exp (-ι * t) * (-ι)) t :=
    fun t ↦ by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-ι)).exp
  have hx_d : ∀ t : ℝ, HasDerivAt (activePos ι) (activeVel ι t) t := fun t ↦ by
    have hd := (hasDerivAt_id' t).add (((hexp_d t).sub_const 1).div_const ι)
    refine hd.congr_deriv ?_
    simp only [activeVel]; field_simp [hι.ne']; ring
  have hv_d : ∀ t : ℝ, HasDerivAt (activeVel ι) (nondimVelocityRHS ι β 0 0 1 (activeVel ι t)) t :=
    fun t ↦ ((hasDerivAt_const t 1).sub (hexp_d t)).congr_deriv (by
      simp only [activeVel, nondimVelocityRHS_apply, Real.sin_zero]; ring)
  have hv_pos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < activeVel ι t := fun t ht ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.1]))
  have hv_box : ∀ t ∈ Icc (0 : ℝ) 1, activeVel ι t ∈ Icc 0 1 := fun t ht ↦
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])),
      by simp only [activeVel]; linarith [Real.exp_pos (-ι * t)]⟩
  have hx0 : activePos ι 0 = 0 := by simp [activePos]
  have hx_eq_int : ∀ t : ℝ, activePos ι t = ∫ s in (0 : ℝ)..t, activeVel ι s := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx_d s)
      (hv_c.intervalIntegrable 0 t)
    linarith [hx0]
  have hx_box : ∀ t ∈ Icc (0 : ℝ) 1, activePos ι t ∈ Icc 0 1 := fun t ht ↦ by
    rw [hx_eq_int t]
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        (hv_box s ⟨hs.1, hs.2.trans ht.2⟩).1, ?_⟩
    have hle := intervalIntegral.integral_mono_on ht.1
      (hv_c.intervalIntegrable (μ := volume) 0 t)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun s hs ↦ (hv_box s ⟨hs.1, hs.2.trans ht.2⟩).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    exact hle.trans ht.2
  have hx1_pos : 0 < activePos ι 1 := by
    have hexp_gt : -ι + 1 < Real.exp (-ι) := Real.add_one_lt_exp (neg_ne_zero.mpr hι.ne')
    have hdiv : 0 < (ι + (Real.exp (-ι) - 1)) / ι := div_pos (by linarith) hι
    have heq : activePos ι 1 = (ι + (Real.exp (-ι) - 1)) / ι := by
      simp only [activePos]; field_simp [hι.ne']
    rwa [heq]
  exact ⟨hx0, by simp [activeVel], hx_c, hv_c, hx_d, hv_d, hv_pos,
    fun t ht ↦ ⟨hv_box t ht, hx_box t ht⟩, hx1_pos⟩

/-- **Active moving positive primal trajectory theorem.** On drag-free flat terrain (`γ = 0`,
`α = 0`) starting at `E₀ = 1 / 2` with `0 < ι`, `0 ≤ κ, χ, φ, ω`, `κ + φ ≤ 1 / 2`, and
`χ + ω ≤ 1 / 2`, full propulsion `f = 1` produces a smooth trajectory with `v(t) > 0` on `(0, 1]`,
`0 < x 1`, and compliance with both `IsPiecewiseTrailProcess` and `IsCaratheodoryTrailProcess`. -/
theorem exists_active_piecewiseTrailProcess (β : ℝ) {ι κ χ φ ω : ℝ} {N : ℝ → ℝ}
    (hι : 0 < ι) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ) (hφ : 0 ≤ φ) (hω : 0 ≤ ω)
    (hN_cont : Continuous N) (hN_bounds : ∀ t ∈ Icc (0 : ℝ) 1, N t ∈ Icc 0 1)
    (hsup : κ + φ ≤ 1 / 2) (hloss : χ + ω ≤ 1 / 2) :
    let v : ℝ → ℝ := fun t ↦ 1 - Real.exp (-ι * t)
    let x : ℝ → ℝ := fun t ↦ t + (Real.exp (-ι * t) - 1) / ι
    let Q : ℝ → ℝ := x
    let E : ℝ → ℝ := fun t ↦
      1 / 2 + ∫ s in (0 : ℝ)..t, nondimEnergyRHS κ χ φ ω 1 (v s) (N s) (Q s)
    IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N x v E Q (fun _ ↦ 1) ∧
      IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N x v E Q (fun _ ↦ 1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, 0 < v t) ∧ 0 < x 1 := by
  change IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N (activePos ι)
      (activeVel ι) (fun t ↦ 1 / 2 + ∫ s in (0 : ℝ)..t,
        nondimEnergyRHS κ χ φ ω 1 (activeVel ι s) (N s) (activePos ι s))
      (activePos ι) (fun _ ↦ 1) ∧ _
  obtain ⟨hx0, hv0, hx_c, hv_c, hx_d, hv_d, hv_pos, hvx_box, hx1_pos⟩ := active_kinematics hι β
  let gE : ℝ → ℝ := fun s ↦ nondimEnergyRHS κ χ φ ω 1 (activeVel ι s) (N s) (activePos ι s)
  have hgE_cont : Continuous gE :=
    ((continuous_const.fun_sub (continuous_const.fun_mul hv_c)).fun_add
      (continuous_const.fun_mul hN_cont)).fun_sub (continuous_const.fun_mul hx_c)
  let E : ℝ → ℝ := fun t ↦ 1 / 2 + ∫ s in (0 : ℝ)..t, gE s
  have hE_cont : Continuous E :=
    continuous_const.fun_add
      (intervalIntegral.continuous_primitive (fun a b ↦ hgE_cont.intervalIntegrable a b) 0)
  have hgE_bounds : ∀ s ∈ Icc (0 : ℝ) 1, -(1 / 2 : ℝ) ≤ gE s ∧ gE s ≤ 1 / 2 := fun s hs ↦ by
    rcases hvx_box s hs with ⟨⟨hv0_s, hv1_s⟩, ⟨hx0_s, hx1_s⟩⟩
    rcases hN_bounds s hs with ⟨hN0_s, hN1_s⟩
    dsimp only [gE]; rw [nondimEnergyRHS_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  have hpiece : IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N
      (activePos ι) (activeVel ι) E (activePos ι) (fun _ ↦ 1) := by
    refine ⟨hx0, hv0, by simp [E], hx0, hx_c.continuousOn, hv_c.continuousOn, hE_cont.continuousOn,
      hx_c.continuousOn, aestronglyMeasurable_const, ?_, ∅, ?_⟩
    · intro t ht
      have hlow := intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_const (μ := volume) (c := -(1 / 2 : ℝ)))
        (hgE_cont.intervalIntegrable (μ := volume) 0 t)
        fun s hs ↦ (hgE_bounds s ⟨hs.1, hs.2.trans ht.2⟩).1
      have hhigh := intervalIntegral.integral_mono_on ht.1
        (hgE_cont.intervalIntegrable (μ := volume) 0 t)
        (intervalIntegrable_const (μ := volume) (c := (1 / 2 : ℝ)))
        fun s hs ↦ (hgE_bounds s ⟨hs.1, hs.2.trans ht.2⟩).2
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow hhigh
      exact ⟨⟨zero_le_one, le_rfl⟩,
        by dsimp only [E]; nlinarith [ht.1, ht.2], by dsimp only [E]; nlinarith [ht.1, ht.2]⟩
    · intro t _
      refine ⟨hx_d t, hv_d t, ?_, by simpa only [one_mul] using hx_d t⟩
      exact (hgE_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (1 / 2)
  exact ⟨hpiece, hpiece.isCaratheodoryTrailProcess continuous_const hN_cont.continuousOn,
    hv_pos, hx1_pos⟩

/-- **Tank-overflow unit-initial-energy feasibility.** Whenever `0 ≤ κ`, `0 ≤ φ`, `N` is continuous
and nonnegative on `[0, 1]`, and `sin(α 0) = 0`, `IsOverflowTrailProcess` holds at `E₀ = 1` with
`f = 0`, `E = 1`, and overflow rate `w t = κ + φ * N t`. -/
theorem exists_overflowTrailProcess_unit_init
    (ι β γ χ ω : ℝ) {κ φ : ℝ} {α N : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hφ : 0 ≤ φ) (hN_cont : ContinuousOn N (Icc 0 1))
    (hN_nonneg : ∀ t ∈ Icc 0 1, 0 ≤ N t) (hα0 : Real.sin (α 0) = 0) :
    IsOverflowTrailProcess ι β γ κ χ φ ω 0 0 1 0 α N (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ κ + φ * N t) := by
  have hw_meas : AEStronglyMeasurable (fun t ↦ κ + φ * N t) (volume.restrict (Icc 0 1)) :=
    (continuousOn_const.fun_add (continuousOn_const.fun_mul hN_cont)).aestronglyMeasurable
      measurableSet_Icc
  refine ⟨aestronglyMeasurable_const, hw_meas,
    Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht ↦ add_nonneg hκ (mul_nonneg hφ (hN_nonneg t ht))),
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
  refine ⟨by simp, by simp [nondimVelocityRHS_apply, hα0], ?_, by simp⟩
  have hzero : ∀ s : ℝ, nondimEnergyRHS κ χ φ ω 0 0 (N s) 0 - (κ + φ * N s) = 0 := fun s ↦ by
    rw [nondimEnergyRHS_apply]; ring
  simp only [hzero, intervalIntegral.integral_zero, add_zero]

/-- **Active moving tank-overflow witness at `E₀ = 1`.** For `0 < ι`, `0 ≤ χ, φ, ω`, continuous
nonnegative `N` on `[0, 1]`, and `χ + ω ≤ κ`, full propulsion `f = 1` at `E ≡ 1` satisfies
`IsOverflowTrailProcess` from `(0, 0, 1, 0)` with `v(t) > 0` on `(0, 1]` and `0 < x 1`. -/
theorem exists_active_overflowTrailProcess_unit_init
    (β : ℝ) {ι κ χ φ ω : ℝ} {N : ℝ → ℝ}
    (hι : 0 < ι) (hχ : 0 ≤ χ) (hφ : 0 ≤ φ) (hω : 0 ≤ ω)
    (hN_cont : ContinuousOn N (Icc 0 1)) (hN_nonneg : ∀ t ∈ Icc 0 1, 0 ≤ N t)
    (hdom : χ + ω ≤ κ) :
    let v : ℝ → ℝ := fun t ↦ 1 - Real.exp (-ι * t)
    let x : ℝ → ℝ := fun t ↦ t + (Real.exp (-ι * t) - 1) / ι
    let Q : ℝ → ℝ := x
    let w : ℝ → ℝ := fun t ↦ nondimEnergyRHS κ χ φ ω 1 (v t) (N t) (Q t)
    IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 (fun _ ↦ 0) N x v (fun _ ↦ 1) Q (fun _ ↦ 1) w ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, 0 < v t) ∧ 0 < x 1 := by
  change IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 (fun _ ↦ 0) N (activePos ι) (activeVel ι)
      (fun _ ↦ 1) (activePos ι) (fun _ ↦ 1)
      (fun t ↦ nondimEnergyRHS κ χ φ ω 1 (activeVel ι t) (N t) (activePos ι t)) ∧ _
  obtain ⟨hx0, hv0, hx_c, hv_c, hx_d, hv_d, hv_pos, hvx_box, hx1_pos⟩ := active_kinematics hι β
  let w : ℝ → ℝ := fun t ↦ nondimEnergyRHS κ χ φ ω 1 (activeVel ι t) (N t) (activePos ι t)
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    ((continuousOn_const.fun_sub (continuousOn_const.fun_mul hv_c.continuousOn)).fun_add
      (continuousOn_const.fun_mul hN_cont)).fun_sub (continuousOn_const.fun_mul hx_c.continuousOn)
  have hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t ht ↦ by
    rcases hvx_box t ht with ⟨⟨hv0_t, hv1_t⟩, ⟨hx0_t, hx1_t⟩⟩
    have hNt := hN_nonneg t ht
    dsimp only [w]; rw [nondimEnergyRHS_apply]; nlinarith
  have hvRHS_int :
      IntegrableOn (fun s ↦ nondimVelocityRHS ι β 0 0 1 (activeVel ι s)) (Icc 0 1) volume :=
    (((continuous_const.fun_mul (continuous_const.fun_sub hv_c)).fun_sub continuous_const).fun_sub
      (continuous_const.fun_mul (hv_c.pow 2))).continuousOn.integrableOn_compact isCompact_Icc
  have hv_int : IntegrableOn (activeVel ι) (Icc 0 1) volume :=
    hv_c.continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨⟨aestronglyMeasurable_const, hw_cont.aestronglyMeasurable measurableSet_Icc,
      Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      ae_restrict_of_forall_mem measurableSet_Icc hw_nn,
      fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
      hx_c.continuousOn, hv_c.continuousOn, continuousOn_const, hx_c.continuousOn, fun t ht ↦ ?_⟩,
    hv_pos, hx1_pos⟩
  exact ⟨eq_init_add_integral_of_hasDerivAt_off_finset (F := ∅) hx0 hx_c.continuousOn hv_int
      (fun s _ ↦ hx_d s) ht,
    eq_init_add_integral_of_hasDerivAt_off_finset (F := ∅) hv0 hv_c.continuousOn hvRHS_int
      (fun s _ ↦ hv_d s) ht,
    by simp,
    eq_init_add_integral_of_hasDerivAt_off_finset (F := ∅) hx0 hx_c.continuousOn
      (by simpa only [one_mul] using hv_int)
      (fun s _ ↦ by simpa only [one_mul] using hx_d s) ht⟩

private lemma continuous_nutritionRate_unit : Continuous (nutritionRate 1 1 (1 / 2)) := by
  have hden : Continuous (fun t : ℝ ↦
      1 / (1 : ℝ) + (1 / (1 / 2 : ℝ) - 1 / 1) * Real.exp (-1 * t)) :=
    continuous_const.fun_add (continuous_const.fun_mul
      (Real.continuous_exp.comp (continuous_const.fun_mul continuous_id)))
  exact hden.inv₀ fun t ↦ (by linarith [Real.exp_pos (-1 * t)] :
    0 < 1 / (1 : ℝ) + (1 / (1 / 2 : ℝ) - 1 / 1) * Real.exp (-1 * t)).ne'

/-- `[Nontrivial]` active moving positive witness for `IsPiecewiseTrailProcess` and
`IsCaratheodoryTrailProcess` with strictly positive physiological parameters and logistic nutrition
curve `nutritionRate 1 1 (1 / 2)`. -/
theorem witness_isPiecewise_and_caratheodory_pos :
    ∃ ι β κ χ φ ω : ℝ, 0 < ι ∧ 0 < β ∧ 0 < κ ∧ 0 < χ ∧ 0 < φ ∧ 0 < ω ∧
      ∃ x v E Q f : ℝ → ℝ,
        IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0)
          (nutritionRate 1 1 (1 / 2)) x v E Q f ∧
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0)
          (nutritionRate 1 1 (1 / 2)) x v E Q f ∧ 0 < x 1 := by
  refine ⟨1, 1, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have hN_box : ∀ t ∈ Icc (0 : ℝ) 1, nutritionRate 1 1 (1 / 2) t ∈ Icc 0 1 := fun t ht ↦ by
    have hmem := nutritionRate_mem_Ico zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ht.1
    exact ⟨by linarith [hmem.1], hmem.2.le⟩
  have hact := exists_active_piecewiseTrailProcess 1 zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    continuous_nutritionRate_unit hN_box (by norm_num) (by norm_num)
  exact ⟨_, _, _, _, _, hact.1, hact.2.1, hact.2.2.2⟩

/-- `[Nontrivial]` active moving positive witness for `IsOverflowTrailProcess` at `E₀ = 1` with
strictly positive physiological parameters and `0 < x 1`. -/
theorem witness_isOverflowTrailProcess_pos :
    ∃ ι β κ χ φ ω : ℝ, 0 < ι ∧ 0 < β ∧ 0 < κ ∧ 0 < χ ∧ 0 < φ ∧ 0 < ω ∧
      ∃ x v E Q f w : ℝ → ℝ,
        IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 (fun _ ↦ 0)
          (nutritionRate 1 1 (1 / 2)) x v E Q f w ∧ 0 < x 1 := by
  refine ⟨1, 1, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have hact := exists_active_overflowTrailProcess_unit_init (κ := 2) 1 zero_lt_one zero_le_one
    zero_le_one zero_le_one continuous_nutritionRate_unit.continuousOn
    (fun t ht ↦ (nutritionRate_pos zero_le_one zero_lt_one (by norm_num) ht.1).le) (by norm_num)
  exact ⟨_, _, _, _, _, _, hact.1, hact.2.2⟩

/-- `[Nontrivial]` active moving positive witness for `IsDimTrailSolOn` on `[0, 1]` with `0 < x 1`.
-/
theorem witness_isDimTrailSolOn_pos :
    ∃ x v E Q f : ℝ → ℝ,
      IsDimTrailSolOn 1 9.81 1 0 0 0 65 (1 / 4) 1 2 (fun _ ↦ 0) (fun _ ↦ 0) f x v E Q ∧
        0 < x 1 := by
  obtain ⟨hx0, hv0, hx_c, hv_c, hx_d, hv_d, _, hvx_box, hx1_pos⟩ :=
    active_kinematics zero_lt_one 9.81
  let Q : ℝ → ℝ := fun t ↦ (1 / 4) * activePos 1 t
  let gE : ℝ → ℝ := fun s ↦ -activeVel 1 s - Q s
  have hgE_cont : Continuous gE := hv_c.neg.fun_sub (continuous_const.fun_mul hx_c)
  let E : ℝ → ℝ := fun t ↦ 2 + ∫ s in (0 : ℝ)..t, gE s
  refine ⟨activePos 1, activeVel 1, E, Q, fun _ ↦ 1,
    ⟨hx0, hv0, by simp [E], by simp [Q, hx0], ?_, ?_⟩, hx1_pos⟩
  · intro t ht
    have hlow := intervalIntegral.integral_mono_on ht.1
      (intervalIntegrable_const (μ := volume) (c := -(5 / 4 : ℝ)))
      (hgE_cont.intervalIntegrable (μ := volume) 0 t) fun s hs ↦ by
        rcases hvx_box s ⟨hs.1, hs.2.trans ht.2⟩ with ⟨⟨_, hv1_s⟩, ⟨_, hx1_s⟩⟩
        dsimp only [gE, Q]; linarith
    have hhigh := intervalIntegral.integral_mono_on ht.1
      (hgE_cont.intervalIntegrable (μ := volume) 0 t)
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) fun s hs ↦ by
        rcases hvx_box s ⟨hs.1, hs.2.trans ht.2⟩ with ⟨⟨hv0_s, _⟩, ⟨hx0_s, _⟩⟩
        dsimp only [gE, Q]; linarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
    rw [intervalIntegral.integral_zero] at hhigh
    exact ⟨⟨zero_le_one, le_rfl⟩,
      by dsimp only [E]; nlinarith [ht.1, ht.2], by dsimp only [E]; linarith⟩
  · intro t _
    refine ⟨(hx_d t).hasDerivWithinAt, ?_, ?_, ?_⟩
    · refine (hv_d t).hasDerivWithinAt.congr_deriv ?_
      rw [nondimVelocityRHS_apply, dimVelocityRHS_apply, Real.sin_zero]; ring
    · refine (((hgE_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
        (2 : ℝ)).hasDerivWithinAt).congr_deriv ?_
      dsimp only [gE]; rw [dimEnergyRHS_apply]; ring
    · refine (((hx_d t).const_mul (1 / 4 : ℝ)).hasDerivWithinAt).congr_deriv ?_
      rw [dimFatigueRHS_apply]; ring

/-- `[Nontrivial]` negative witnesses refuting `IsDimTrailSolOn`, `IsPiecewiseTrailProcess`,
`IsCaratheodoryTrailProcess`, and `IsOverflowTrailProcess`. -/
theorem witness_trail_processes_neg :
    (∃ x : ℝ → ℝ, ¬ IsDimTrailSolOn 1 9.81 1 0 0 0 65 (1 / 4) 1 2
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0)) ∧
    (∃ x : ℝ → ℝ, ¬ IsPiecewiseTrailProcess 1 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 0 (1 / 2) 0
      (fun _ ↦ 0) (fun _ ↦ 0) x (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)) ∧
    (∃ x : ℝ → ℝ, ¬ IsCaratheodoryTrailProcess 1 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 0 (1 / 2) 0
      (fun _ ↦ 0) (fun _ ↦ 0) x (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)) ∧
    (∃ x : ℝ → ℝ, ¬ IsOverflowTrailProcess 1 1 0 2 1 1 1 0 0 1 0
      (fun _ ↦ 0) (fun _ ↦ 0) x (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2)) :=
  ⟨⟨fun _ ↦ 1, fun h ↦ zero_ne_one h.init_x.symm⟩,
    ⟨fun _ ↦ 1, fun h ↦ zero_ne_one h.1.symm⟩,
    ⟨fun _ ↦ 1, fun h ↦ zero_ne_one h.init_x.symm⟩,
    ⟨fun _ ↦ 1, fun h ↦ zero_ne_one h.init_x.symm⟩⟩

end Papers.arxiv_2401_02919
