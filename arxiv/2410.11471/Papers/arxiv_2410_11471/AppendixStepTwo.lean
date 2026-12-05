module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.AppendixFourWayCoupling

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Appendix Step 2: Jump-Time Sensitivity Equivalence and Non-Vacuity Witnesses

Formalization of Step 2 (`\label{sensitivity_first_expression}`, `main.tex:1110-1115`,
`1276-1312`) of the proof of
Theorem 2.1 from Badolle–Gupta–Khammash (`arXiv:2410.11471`,
`main.tex`) under standard Lean axioms:

1. **Appendix Step 2 (`\label{sensitivity_first_expression}`, `main.tex:1110-1115`, `1276-1312`)**:
   `ReactionNetwork.appendixFirstExpression`,
   `ReactionNetwork.integrable_secondOrderPathFunctional_step2`,
   `ReactionNetwork.integrable_appendixFirstExpression`, and
   `ReactionNetwork.integral_appendixFirstExpression_eq_integral_secondOrderPathFunctional`.
2. **Non-vacuity witnesses**: `appendixWitnessNet` and `appendixStep2_and_coupling_nonvacuity`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

namespace ReactionNetwork

variable {N M d : ℕ}

/-! ### 4. Appendix Step 2 (`sensitivity_first_expression` to `secondOrderPathFunctional`) -/

/-- Helper holding-time integral for the jump-time sensitivity expression in Appendix Step 2. -/
def appendixJumpIntegrand (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (T : ℝ≥0)
    (k : Fin M) (Φ : (Fin N → ℕ) → ℝ≥0 → ℝ) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (l : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
    stateDiff (net.stoich k)
      (fun y ↦ Φ y (Real.toNNReal ((T : ℝ) - (jumpTime ω l).toReal - s))) (ω l).1 *
    Real.exp (-net.totalPropensity (ω l).1 θ * s)

/-- Jump-time sensitivity expression (`\label{sensitivity_first_expression}`, `main.tex:1110-1115`)
prior to conditioning on exponential jump holding times in Step 2 of the Appendix proof. -/
def appendixFirstExpression (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) : ℝ :=
  ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
    ∑ k : Fin M, (
      partialDeriv2 i j (net.propensity k (ω l).1) θ *
        net.appendixJumpIntegrand θ T k (fun y t ↦ net.expectedOutput θ y f t) ω l +
      partialDeriv i (net.propensity k (ω l).1) θ *
        net.appendixJumpIntegrand θ T k (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω l +
      partialDeriv j (net.propensity k (ω l).1) θ *
        net.appendixJumpIntegrand θ T k (fun y t ↦ net.firstOrderSensitivity i θ y f t) ω l)
  else 0

theorem appendixFirstExpression_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) :
    net.appendixFirstExpression i j θ f T ω =
      ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
        ∑ k : Fin M, (
          partialDeriv2 i j (net.propensity k (ω l).1) θ *
            net.appendixJumpIntegrand θ T k (fun y t ↦ net.expectedOutput θ y f t) ω l +
          partialDeriv i (net.propensity k (ω l).1) θ *
            net.appendixJumpIntegrand θ T k (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω l +
          partialDeriv j (net.propensity k (ω l).1) θ *
            net.appendixJumpIntegrand θ T k (fun y t ↦ net.firstOrderSensitivity i θ y f t) ω l)
      else 0 := by rfl

end ReactionNetwork

private lemma intervalIntegral_add_left_eq_primitive_sub {φ : ℝ → ℝ} (hφ : Continuous φ)
    (a b : ℝ) :
    ∫ s in (0 : ℝ)..b, φ (a + s) =
      (∫ r in (0 : ℝ)..(a + b), φ r) - (∫ r in (0 : ℝ)..a, φ r) := by
  rw [intervalIntegral.integral_comp_add_left φ a, add_zero]
  exact (intervalIntegral.integral_interval_sub_left
    (hφ.intervalIntegrable 0 (a + b)) (hφ.intervalIntegrable 0 a)).symm

private lemma intervalIntegral_exp_mul_add_left {φ : ℝ → ℝ} (hφ : Continuous φ)
    (r₀ u v : ℝ) :
    ∫ s in (0 : ℝ)..v, φ (u + s) * Real.exp (-r₀ * s) =
      Real.exp (r₀ * u) *
        ((∫ r in (0 : ℝ)..(u + v), φ r * Real.exp (-r₀ * r)) -
          (∫ r in (0 : ℝ)..u, φ r * Real.exp (-r₀ * r))) := by
  have heq : (fun s : ℝ ↦ φ (u + s) * Real.exp (-r₀ * s)) =
      fun s : ℝ ↦ Real.exp (r₀ * u) * (φ (u + s) * Real.exp (-r₀ * (u + s))) := by
    ext s; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [heq, intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral_add_left_eq_primitive_sub
    (by fun_prop : Continuous fun r : ℝ ↦ φ r * Real.exp (-r₀ * r)) u v

private lemma prim_sub_norm_le {Pφ : ℝ → ℝ} {T C a b : ℝ}
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) (2 * T), ‖Pφ x‖ ≤ C)
    (ha : a ∈ Set.Icc (0 : ℝ) T) (hb : b ∈ Set.Icc (0 : ℝ) T) :
    ‖Pφ (a + b) - Pφ a‖ ≤ 2 * C := by
  simp_rw [Real.norm_eq_abs] at hC ⊢
  have h1 := hC (a + b) ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have h2 := hC a ⟨ha.1, by linarith [ha.1, ha.2]⟩
  exact (abs_sub _ _).trans (by linarith)

private lemma setIntegral_jumpInterval_continuous_cell {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (hrate : ∀ x, 0 ≤ net.totalPropensity x θ) (x₀ : Fin N → ℕ) (T : ℝ≥0) (l : ℕ)
    (y : Fin N → ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ ω in {ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞) ∧ (ω l).1 = y},
        (∫ s in (0 : ℝ)..((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) -
          (min (jumpTime ω l) (T : ℝ≥0∞))).toReal, φ ((jumpTime ω l).toReal + s))
      ∂net.srnLaw θ x₀ =
    ∫ ω in {ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞) ∧ (ω l).1 = y},
        (∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          φ ((jumpTime ω l).toReal + s) * Real.exp (-net.totalPropensity y θ * s))
      ∂net.srnLaw θ x₀ := by
  let P := net.srnLaw θ x₀
  let A : Set (ℕ → (Fin N → ℕ) × ℝ≥0∞) := {ω | jumpTime ω l < (T : ℝ≥0∞) ∧ (ω l).1 = y}
  let δ : (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun ω ↦
    ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal
  let u : (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun ω ↦ (jumpTime ω l).toReal
  rcases eq_or_ne T 0 with rfl | hT0
  · simp
  have hTpos : (0 : ℝ) < (T : ℝ) := T.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
  have hA_pi : MeasurableSet[MeasureTheory.Filtration.piLE
      (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞) l] A :=
    (measurableSet_piLE_jumpTime_lt l (T : ℝ≥0∞)).inter
      (measurableSet_eq_fun (measurable_fst.comp (MeasureTheory.Filtration.adapted_piLE l))
        measurable_const)
  have hA_m : MeasurableSet A :=
    MeasureTheory.Filtration.le
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞)) l A hA_pi
  have hu_pi : Measurable[MeasureTheory.Filtration.piLE
      (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞) l] u :=
    (measurable_piLE_jumpTime l).ennreal_toReal
  have hu_m : Measurable u :=
    hu_pi.mono (MeasureTheory.Filtration.le
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞)) l) le_rfl
  have hδ_m : Measurable δ :=
    (((measurable_jumpTime (l + 1)).min measurable_const).sub
      ((measurable_jumpTime l).min measurable_const)).ennreal_toReal
  let Pφ : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, φ r
  have hPφ : Continuous Pφ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) 0
  let Qφ : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, φ r * Real.exp (-net.totalPropensity y θ * r)
  have hQφ : Continuous Qφ := intervalIntegral.continuous_primitive
    (fun a b ↦ (by fun_prop : Continuous fun r : ℝ ↦
      φ r * Real.exp (-net.totalPropensity y θ * r)).intervalIntegrable a b) 0
  have hu_mem : ∀ ω ∈ A, 0 ≤ u ω ∧ u ω < (T : ℝ) := fun ω hω ↦ ⟨ENNReal.toReal_nonneg, by
    simpa [u] using ENNReal.toReal_strict_mono ENNReal.coe_ne_top hω.1⟩
  have hδ_mem : ∀ ω ∈ A, 0 ≤ δ ω ∧ δ ω ≤ (T : ℝ) := fun ω _ ↦ ⟨ENNReal.toReal_nonneg, by
    simpa [δ] using ENNReal.toReal_mono ENNReal.coe_ne_top
      (tsub_le_self.trans (min_le_right (jumpTime ω (l + 1)) (T : ℝ≥0∞)))⟩
  let uVal : ℕ → ℕ → ℝ := fun n m ↦ (m : ℝ) / ((n + 1 : ℕ) : ℝ) * (T : ℝ)
  let bin : ℕ → ℝ → ℕ := fun n x ↦ min ⌊x / (T : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ n
  let E : ℕ → ℕ → Set (ℕ → (Fin N → ℕ) × ℝ≥0∞) := fun n m ↦ A ∩ {ω | bin n (u ω) = m}
  have hbin_m : ∀ n, Measurable (bin n) := fun n ↦
    Monotone.measurable fun x y hxy ↦
      min_le_min_right n (Nat.floor_mono (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hxy T.coe_nonneg) (by positivity)))
  have hbin_pi : ∀ n, Measurable[MeasureTheory.Filtration.piLE
      (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞) l] (fun ω ↦ bin n (u ω)) :=
    fun n ↦ (hbin_m n).comp hu_pi
  have hE_pi : ∀ n m, MeasurableSet[MeasureTheory.Filtration.piLE
      (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞) l] (E n m) :=
    fun n m ↦ hA_pi.inter (measurableSet_eq_fun (hbin_pi n) measurable_const)
  have hE_m : ∀ n m, MeasurableSet (E n m) :=
    fun n m ↦ MeasureTheory.Filtration.le
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞)) l _ (hE_pi n m)
  obtain ⟨CP, hCP⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * (T : ℝ))).exists_bound_of_continuousOn
      hPφ.continuousOn
  obtain ⟨CQ, hCQ⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * (T : ℝ))).exists_bound_of_continuousOn
      hQφ.continuousOn
  let Cexp := Real.exp (net.totalPropensity y θ * (T : ℝ))
  let uK : ℕ → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun n ω ↦ uVal n (bin n (u ω))
  have huK_meas : ∀ n, Measurable (uK n) :=
    fun n ↦ (measurable_of_countable (uVal n)).comp ((hbin_m n).comp hu_m)
  have huK_mem : ∀ n, ∀ ω ∈ A, uK n ω ∈ Set.Icc (0 : ℝ) (T : ℝ) ∧
      |uK n ω - u ω| ≤ (T : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ω hω ↦ by
    obtain ⟨hu0, huT⟩ := hu_mem ω hω
    let K : ℕ := n + 1
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hfl_lt : ⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ < K := by
      rw [Nat.floor_lt (by positivity)]
      calc u ω / (T : ℝ) * (K : ℝ) < 1 * (K : ℝ) :=
            mul_lt_mul_of_pos_right ((div_lt_one hTpos).mpr huT) hKpos
        _ = (K : ℝ) := one_mul _
    have hbin_eq : bin n (u ω) = ⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ :=
      min_eq_left (Nat.lt_succ_iff.mp hfl_lt)
    dsimp only [uK]
    rw [hbin_eq]
    have h0 : 0 ≤ uVal n ⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ := by dsimp [uVal]; positivity
    have hT : uVal n ⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ ≤ (T : ℝ) := by
      dsimp only [uVal]
      rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
      have hcast : (⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hfl_lt.le
      exact (mul_le_mul_of_nonneg_right hcast T.coe_nonneg).trans_eq (mul_comm _ _)
    have hdiff : |uVal n ⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ - u ω| ≤ (T : ℝ) / (K : ℝ) := by
      have hfl1 : (⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ : ℝ) ≤ u ω / (T : ℝ) * (K : ℝ) :=
        Nat.floor_le (by positivity)
      have hfl2 : u ω / (T : ℝ) * (K : ℝ) < (⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle1 : uVal n ⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ ≤ u ω := by
        dsimp only [uVal]; rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
        calc (⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ : ℝ) * (T : ℝ)
            ≤ (u ω / (T : ℝ) * (K : ℝ)) * (T : ℝ) := mul_le_mul_of_nonneg_right hfl1 T.coe_nonneg
          _ = u ω * (K : ℝ) := by field_simp [hTpos.ne']
      have hle2 : u ω < uVal n ⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ + (T : ℝ) / (K : ℝ) := by
        dsimp only [uVal]
        change u ω < (⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ : ℝ) / (K : ℝ) * (T : ℝ) + (T : ℝ) / (K : ℝ)
        rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hKpos]
        calc u ω * (K : ℝ) = (u ω / (T : ℝ) * (K : ℝ)) * (T : ℝ) := by field_simp [hTpos.ne']
          _ < ((⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ : ℝ) + 1) * (T : ℝ) :=
              mul_lt_mul_of_pos_right hfl2 hTpos
          _ = (⌊u ω / (T : ℝ) * (K : ℝ)⌋₊ : ℝ) * (T : ℝ) + (T : ℝ) := by ring
      rw [abs_le]
      constructor <;> linarith
    exact ⟨⟨h0, hT⟩, hdiff⟩
  have hE_step : ∀ n m,
      ∫ ω in E n m, (∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s)) ∂P =
      ∫ ω in E n m, (∫ s in (0 : ℝ)..((T : ℝ) - u ω),
        φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s)) ∂P := fun n m ↦ by
    have hlem := ReactionNetwork.srn_setIntegral_intervalIntegral_jumpInterval net θ x₀ T l
      (g := fun s ↦ φ (uVal n m + s))
      ((hφ.comp (continuous_const.add continuous_id)).intervalIntegrable 0 (T : ℝ))
      (H := (E n m).indicator (fun _ ↦ (1 : ℝ)))
      (measurable_const.indicator (hE_pi n m))
      (C := (1 : ℝ))
      (fun ω ↦ by by_cases hω : ω ∈ E n m <;> simp [hω]) hrate
    have hsub : E n m ⊆ {ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)} :=
      fun ω hω ↦ hω.1.1
    have hlt_m : MeasurableSet {ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)} :=
      MeasureTheory.Filtration.le
        (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞)) l _
        (measurableSet_piLE_jumpTime_lt l (T : ℝ≥0∞))
    rw [← integral_indicator hlt_m, ← integral_indicator hlt_m] at hlem
    have hL_ind : ({ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)}).indicator
        (fun ω ↦ (E n m).indicator (fun _ ↦ (1 : ℝ)) ω *
          ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s)) =
        (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s)) := by
      ext ω; by_cases hω : ω ∈ E n m
      · simp [hω, hsub hω]
      · simp [hω]
    have hR_ind : ({ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ | jumpTime ω l < (T : ℝ≥0∞)}).indicator
        (fun ω ↦ (E n m).indicator (fun _ ↦ (1 : ℝ)) ω *
          ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
            φ (uVal n m + s) * Real.exp (-net.totalPropensity (ω l).1 θ * s)) =
        (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
          φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s)) := by
      ext ω; by_cases hω : ω ∈ E n m
      · simp [hω, hsub hω, hω.1.2]
      · simp [hω]
    rw [hL_ind, hR_ind, integral_indicator (hE_m n m), integral_indicator (hE_m n m)] at hlem
    exact hlem
  have hstep_eq : ∀ n : ℕ,
      ∫ ω in A, (∫ s in (0 : ℝ)..δ ω, φ (uK n ω + s)) ∂P =
      ∫ ω in A, (∫ s in (0 : ℝ)..((T : ℝ) - u ω),
        φ (uK n ω + s) * Real.exp (-net.totalPropensity y θ * s)) ∂P := fun n ↦ by
    have hbin_lt : ∀ ω, bin n (u ω) ∈ Finset.range (n + 1) :=
      fun ω ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
    have hpart : ∀ ω ∈ A,
        (∫ s in (0 : ℝ)..δ ω, φ (uK n ω + s)) =
          ∑ m ∈ Finset.range (n + 1),
            (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s)) ω :=
      fun ω hω ↦ by
        have hsum : (∑ m ∈ Finset.range (n + 1),
            (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s)) ω) =
            ∫ s in (0 : ℝ)..δ ω, φ (uVal n (bin n (u ω)) + s) := by
          rw [Finset.sum_eq_single (bin n (u ω))
            (fun m _ hne ↦ Set.indicator_of_notMem (fun (hm : ω ∈ E n m) ↦ hne hm.2.symm) _)
            (fun hm ↦ absurd (hbin_lt ω) hm),
            Set.indicator_of_mem (⟨hω, rfl⟩ : ω ∈ E n (bin n (u ω)))]
        exact hsum.symm
    have hpartR : ∀ ω ∈ A,
        (∫ s in (0 : ℝ)..((T : ℝ) - u ω),
          φ (uK n ω + s) * Real.exp (-net.totalPropensity y θ * s)) =
          ∑ m ∈ Finset.range (n + 1),
            (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
              φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s)) ω :=
      fun ω hω ↦ by
        have hsum : (∑ m ∈ Finset.range (n + 1),
            (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
              φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s)) ω) =
            ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
              φ (uVal n (bin n (u ω)) + s) * Real.exp (-net.totalPropensity y θ * s) := by
          rw [Finset.sum_eq_single (bin n (u ω))
            (fun m _ hne ↦ Set.indicator_of_notMem (fun (hm : ω ∈ E n m) ↦ hne hm.2.symm) _)
            (fun hm ↦ absurd (hbin_lt ω) hm),
            Set.indicator_of_mem (⟨hω, rfl⟩ : ω ∈ E n (bin n (u ω)))]
        exact hsum.symm
    have h0CP : 0 ≤ 2 * CP := by
      have := hCP 0 ⟨le_rfl, by positivity⟩; rw [Real.norm_eq_abs] at this
      linarith [abs_nonneg (Pφ 0)]
    have h0CQ : 0 ≤ 2 * CQ := by
      have := hCQ 0 ⟨le_rfl, by positivity⟩; rw [Real.norm_eq_abs] at this
      linarith [abs_nonneg (Qφ 0)]
    have hint_L : ∀ m ∈ Finset.range (n + 1),
        IntegrableOn ((E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s))) A P :=
      fun m _ ↦ by
        refine Integrable.integrableOn (Integrable.of_bound ?_ (2 * CP) (ae_of_all _ fun ω ↦ ?_))
        · have heq : (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s)) =
              fun ω ↦ Pφ (uVal n m + δ ω) - Pφ (uVal n m) :=
            funext fun ω ↦ intervalIntegral_add_left_eq_primitive_sub hφ (uVal n m) (δ ω)
          rw [heq]
          exact (((hPφ.comp (continuous_const.add continuous_id)).sub
            continuous_const).measurable.comp
            hδ_m).indicator (hE_m n m) |>.aestronglyMeasurable
        · by_cases hω : ω ∈ E n m
          · rw [Set.indicator_of_mem hω,
              intervalIntegral_add_left_eq_primitive_sub hφ (uVal n m) (δ ω)]
            have hu_bnd := (huK_mem n ω hω.1).1
            dsimp only [uK] at hu_bnd; rw [hω.2] at hu_bnd
            exact prim_sub_norm_le hCP hu_bnd (hδ_mem ω hω.1)
          · rw [Set.indicator_of_notMem hω, norm_zero]; exact h0CP
    have hint_R : ∀ m ∈ Finset.range (n + 1),
        IntegrableOn ((E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
          φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s))) A P :=
      fun m _ ↦ by
        refine Integrable.integrableOn (Integrable.of_bound ?_ (Cexp * (2 * CQ))
          (ae_of_all _ fun ω ↦ ?_))
        · have heq : (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
              φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s)) =
              fun ω ↦ Real.exp (net.totalPropensity y θ * uVal n m) *
                (Qφ (uVal n m + ((T : ℝ) - u ω)) - Qφ (uVal n m)) :=
            funext fun ω ↦ intervalIntegral_exp_mul_add_left hφ (net.totalPropensity y θ)
              (uVal n m) ((T : ℝ) - u ω)
          rw [heq]
          exact ((continuous_const.mul ((hQφ.comp (continuous_const.add
            (continuous_const.sub continuous_id))).sub continuous_const)).measurable.comp
            hu_m).indicator (hE_m n m) |>.aestronglyMeasurable
        · by_cases hω : ω ∈ E n m
          · rw [Set.indicator_of_mem hω, intervalIntegral_exp_mul_add_left hφ
              (net.totalPropensity y θ) (uVal n m) ((T : ℝ) - u ω), norm_mul,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hu_bnd := (huK_mem n ω hω.1).1
            dsimp only [uK] at hu_bnd; rw [hω.2] at hu_bnd
            have huω_bnd := hu_mem ω hω.1
            exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_bnd.2 (hrate y)))
              (prim_sub_norm_le hCQ hu_bnd ⟨sub_nonneg.mpr huω_bnd.2.le,
                sub_le_self _ huω_bnd.1⟩)
              (norm_nonneg _) (Real.exp_pos _).le
          · rw [Set.indicator_of_notMem hω, norm_zero]
            exact mul_nonneg (Real.exp_pos _).le h0CQ
    rw [setIntegral_congr_fun hA_m hpart, MeasureTheory.integral_finsetSum _ hint_L,
      setIntegral_congr_fun hA_m hpartR, MeasureTheory.integral_finsetSum _ hint_R]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsubA : E n m ⊆ A := fun _ h ↦ h.1
    have hAL : A.indicator ((E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s))) =
        (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uVal n m + s)) := by
      ext ω; by_cases hω : ω ∈ E n m
      · simp [hω, hsubA hω]
      · simp [hω]
    have hAR : A.indicator ((E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
          φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s))) =
        (E n m).indicator (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
          φ (uVal n m + s) * Real.exp (-net.totalPropensity y θ * s)) := by
      ext ω; by_cases hω : ω ∈ E n m
      · simp [hω, hsubA hω]
      · simp [hω]
    rw [← integral_indicator hA_m, ← integral_indicator hA_m, hAL, hAR,
      integral_indicator (hE_m n m), integral_indicator (hE_m n m)]
    exact hE_step n m
  have htend_u : ∀ ω ∈ A, Tendsto (fun n : ℕ ↦ uK n ω) atTop (𝓝 (u ω)) := fun ω hω ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun n : ℕ ↦ (T : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht0.eventually (gt_mem_nhds hε))
    exact ⟨N₀, fun n hn ↦ by rw [Real.dist_eq]; exact (huK_mem n ω hω).2.trans_lt (hN₀ n hn)⟩
  have htend_L : Tendsto (fun n : ℕ ↦
      ∫ ω in A, (∫ s in (0 : ℝ)..δ ω, φ (uK n ω + s)) ∂P) atTop
      (𝓝 (∫ ω in A, (∫ s in (0 : ℝ)..δ ω, φ (u ω + s)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * CP) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have heq : (fun ω ↦ ∫ s in (0 : ℝ)..δ ω, φ (uK n ω + s)) =
          fun ω ↦ Pφ (uK n ω + δ ω) - Pφ (uK n ω) :=
        funext fun ω ↦ intervalIntegral_add_left_eq_primitive_sub hφ (uK n ω) (δ ω)
      rw [heq]
      exact ((hPφ.comp (continuous_fst.add continuous_snd)).sub
        (hPφ.comp continuous_fst)).measurable.comp ((huK_meas n).prodMk hδ_m)
        |>.aestronglyMeasurable
    · intro n
      refine (ae_restrict_iff' hA_m).mpr (Filter.Eventually.of_forall fun ω hω ↦ ?_)
      rw [intervalIntegral_add_left_eq_primitive_sub hφ (uK n ω) (δ ω)]
      exact prim_sub_norm_le hCP (huK_mem n ω hω).1 (hδ_mem ω hω)
    · refine (ae_restrict_iff' hA_m).mpr (Filter.Eventually.of_forall fun ω hω ↦ ?_)
      have heq : (fun n : ℕ ↦ ∫ s in (0 : ℝ)..δ ω, φ (uK n ω + s)) =
          fun n : ℕ ↦ Pφ (uK n ω + δ ω) - Pφ (uK n ω) :=
        funext fun n ↦ intervalIntegral_add_left_eq_primitive_sub hφ (uK n ω) (δ ω)
      rw [heq, intervalIntegral_add_left_eq_primitive_sub hφ (u ω) (δ ω)]
      exact (hPφ.continuousAt.tendsto.comp ((htend_u ω hω).add tendsto_const_nhds)).sub
        (hPφ.continuousAt.tendsto.comp (htend_u ω hω))
  have htend_R : Tendsto (fun n : ℕ ↦
      ∫ ω in A, (∫ s in (0 : ℝ)..((T : ℝ) - u ω),
        φ (uK n ω + s) * Real.exp (-net.totalPropensity y θ * s)) ∂P) atTop
      (𝓝 (∫ ω in A, (∫ s in (0 : ℝ)..((T : ℝ) - u ω),
        φ (u ω + s) * Real.exp (-net.totalPropensity y θ * s)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cexp * (2 * CQ)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have heq : (fun ω ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
            φ (uK n ω + s) * Real.exp (-net.totalPropensity y θ * s)) =
          fun ω ↦ Real.exp (net.totalPropensity y θ * uK n ω) *
            (Qφ (uK n ω + ((T : ℝ) - u ω)) - Qφ (uK n ω)) :=
        funext fun ω ↦ intervalIntegral_exp_mul_add_left hφ (net.totalPropensity y θ)
          (uK n ω) ((T : ℝ) - u ω)
      rw [heq]
      have hcont_pair : Continuous (fun q : ℝ × ℝ ↦
          Real.exp (net.totalPropensity y θ * q.1) * (Qφ (q.1 + q.2) - Qφ q.1)) :=
        (Real.continuous_exp.comp (by fun_prop)).mul
          ((hQφ.comp (continuous_fst.add continuous_snd)).sub (hQφ.comp continuous_fst))
      exact (hcont_pair.measurable.comp ((huK_meas n).prodMk (measurable_const.sub hu_m)))
        |>.aestronglyMeasurable
    · intro n
      refine (ae_restrict_iff' hA_m).mpr (Filter.Eventually.of_forall fun ω hω ↦ ?_)
      rw [intervalIntegral_exp_mul_add_left hφ (net.totalPropensity y θ)
        (uK n ω) ((T : ℝ) - u ω), norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hu_bnd := (huK_mem n ω hω).1
      have huω_bnd := hu_mem ω hω
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_bnd.2 (hrate y)))
        (prim_sub_norm_le hCQ hu_bnd ⟨sub_nonneg.mpr huω_bnd.2.le, sub_le_self _ huω_bnd.1⟩)
        (norm_nonneg _) (Real.exp_pos _).le
    · refine (ae_restrict_iff' hA_m).mpr (Filter.Eventually.of_forall fun ω hω ↦ ?_)
      have heq : (fun n : ℕ ↦ ∫ s in (0 : ℝ)..((T : ℝ) - u ω),
            φ (uK n ω + s) * Real.exp (-net.totalPropensity y θ * s)) =
          fun n : ℕ ↦ Real.exp (net.totalPropensity y θ * uK n ω) *
            (Qφ (uK n ω + ((T : ℝ) - u ω)) - Qφ (uK n ω)) :=
        funext fun n ↦ intervalIntegral_exp_mul_add_left hφ (net.totalPropensity y θ)
          (uK n ω) ((T : ℝ) - u ω)
      rw [heq, intervalIntegral_exp_mul_add_left hφ (net.totalPropensity y θ)
        (u ω) ((T : ℝ) - u ω)]
      exact ((Real.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ ↦
          net.totalPropensity y θ * x)).continuousAt.tendsto.comp (htend_u ω hω)).mul
        ((hQφ.continuousAt.tendsto.comp ((htend_u ω hω).add tendsto_const_nhds)).sub
          (hQφ.continuousAt.tendsto.comp (htend_u ω hω)))
  exact tendsto_nhds_unique htend_L (htend_R.congr fun n ↦ (hstep_eq n).symm)

private lemma tsum_pair_indicator_eq {α S : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [DecidableEq S] {T : ℝ≥0} {ω : ℕ → S × ℝ≥0∞} (hω : jumpCountAt ω T < ⊤)
    (g : ℕ → S → α) :
    (∑' p : ℕ × S, if jumpTime ω p.1 < (T : ℝ≥0∞) ∧ (ω p.1).1 = p.2 then
        g p.1 p.2 else 0) =
      ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then g l (ω l).1 else 0 := by
  obtain ⟨K_cnt, hK_cnt⟩ := exists_jumpCountAt_eq_natCast hω.ne
  obtain ⟨_, hK_gt⟩ := jumpCountAt_eq_natCast_iff.mp hK_cnt
  let emb : ℕ ↪ ℕ × S := ⟨fun l ↦ (l, (ω l).1), fun l₁ l₂ h ↦ (Prod.ext_iff.mp h).1⟩
  let S' : Finset (ℕ × S) := (Finset.range (K_cnt + 1)).map emb
  have hp_out : ∀ p ∉ S',
      (if jumpTime ω p.1 < (T : ℝ≥0∞) ∧ (ω p.1).1 = p.2 then g p.1 p.2 else 0) = 0 :=
    fun p hp ↦ ite_eq_right_iff.mpr fun hAp ↦ False.elim (hp
      (Finset.mem_map.mpr ⟨p.1, Finset.mem_range.mpr (by
        by_contra hge
        exact (hK_gt.trans_le (monotone_jumpTime ω (not_lt.mp hge))).not_gt hAp.1),
        Prod.ext rfl hAp.2⟩))
  have hl_out : ∀ l ∉ Finset.range (K_cnt + 1),
      (if jumpTime ω l < (T : ℝ≥0∞) then g l (ω l).1 else 0) = 0 :=
    fun l hl ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt
      (not_lt.mpr (hK_gt.le.trans (monotone_jumpTime ω (not_lt.mp (Finset.mem_range.not.mp hl)))))
  rw [tsum_eq_sum hp_out, tsum_eq_sum hl_out, Finset.sum_map]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have he1 : (emb l).1 = l := rfl
  have he2 : (emb l).2 = (ω l).1 := rfl
  rw [he1, he2]
  by_cases hlt : jumpTime ω l < (T : ℝ≥0∞) <;> simp [hlt]

private lemma integrable_tsum_indicator {N : ℕ} {T : ℝ≥0}
    {P : Measure (ℕ → (Fin N → ℕ) × ℝ≥0∞)} (hfin : ∀ᵐ ω ∂P, jumpCountAt ω T < ⊤)
    {H : ℕ × (Fin N → ℕ) → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ}
    (hH_supp : ∀ p ω, ¬ (jumpTime ω p.1 < (T : ℝ≥0∞) ∧ (ω p.1).1 = p.2) → H p ω = 0)
    (hH_meas : ∀ p, AEStronglyMeasurable (H p) P)
    (hH_bnd : (∑' p : ℕ × (Fin N → ℕ), ∫⁻ ω, ‖H p ω‖ₑ ∂P) ≠ ⊤) :
    Integrable (fun ω ↦ ∑' p : ℕ × (Fin N → ℕ), H p ω) P := by
  refine ⟨AEStronglyMeasurable.tsum hH_meas, ?_⟩
  have hae : ∀ᵐ ω ∂P, ‖∑' p : ℕ × (Fin N → ℕ), H p ω‖ₑ ≤ ∑' p : ℕ × (Fin N → ℕ), ‖H p ω‖ₑ := by
    filter_upwards [hfin] with ω hω
    obtain ⟨K_cnt, hK_cnt⟩ := exists_jumpCountAt_eq_natCast hω.ne
    obtain ⟨_, hK_gt⟩ := jumpCountAt_eq_natCast_iff.mp hK_cnt
    let S' : Finset (ℕ × (Fin N → ℕ)) := (Finset.range (K_cnt + 1)).map
      ⟨fun l ↦ (l, (ω l).1), fun l₁ l₂ h ↦ (Prod.ext_iff.mp h).1⟩
    have hp_out : ∀ p ∉ S', H p ω = 0 := fun p hp ↦ hH_supp p ω fun hAp ↦ hp
      (Finset.mem_map.mpr ⟨p.1, Finset.mem_range.mpr (by
        by_contra hge
        exact (hK_gt.trans_le (monotone_jumpTime ω (not_lt.mp hge))).not_gt hAp.1),
        Prod.ext rfl hAp.2⟩)
    rw [tsum_eq_sum hp_out, tsum_eq_sum (fun p hp ↦ by simp [hp_out p hp])]
    exact eNorm_sum_le S' (fun p ↦ H p ω)
  calc ∫⁻ ω, ‖∑' p : ℕ × (Fin N → ℕ), H p ω‖ₑ ∂P
      ≤ ∫⁻ ω, (∑' p : ℕ × (Fin N → ℕ), ‖H p ω‖ₑ) ∂P := lintegral_mono_ae hae
    _ = ∑' p : ℕ × (Fin N → ℕ), ∫⁻ ω, ‖H p ω‖ₑ ∂P :=
        lintegral_tsum fun p ↦ (hH_meas p).eNorm
    _ < ⊤ := lt_top_iff_ne_top.mpr hH_bnd

private lemma srn_integral_jumpInterval_weighted_eq {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (hrate : ∀ x, 0 ≤ net.totalPropensity x θ) (x₀ : Fin N → ℕ) (T : ℝ≥0)
    (hfin : ∀ᵐ ω ∂net.srnLaw θ x₀, jumpCountAt ω T < ⊤)
    (w : (Fin N → ℕ) → ℝ) (ψ : (Fin N → ℕ) → ℝ → ℝ) (hψ : ∀ y, Continuous (ψ y))
    {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (hbnd : ∀ y, ∀ r ∈ Set.Icc (0 : ℝ) (2 * (T : ℝ)), |w y * ψ y r| ≤ K * popLyapunov m y)
    (hintM : Integrable (fun ω ↦
      ∫ s in (0 : ℝ)..(T : ℝ), K * popLyapunov m (jumpProcess ω s.toNNReal))
      (net.srnLaw θ x₀)) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ),
        w (jumpProcess ω s.toNNReal) * ψ (jumpProcess ω s.toNNReal) s) (net.srnLaw θ x₀) ∧
    Integrable (fun ω ↦ ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
        w (ω l).1 * ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          ψ (ω l).1 ((jumpTime ω l).toReal + s) * Real.exp (-net.totalPropensity (ω l).1 θ * s)
      else 0) (net.srnLaw θ x₀) ∧
    (∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
        w (jumpProcess ω s.toNNReal) * ψ (jumpProcess ω s.toNNReal) s) ∂net.srnLaw θ x₀) =
      ∫ ω, (∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
        w (ω l).1 * ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          ψ (ω l).1 ((jumpTime ω l).toReal + s) * Real.exp (-net.totalPropensity (ω l).1 θ * s)
      else 0) ∂net.srnLaw θ x₀ := by
  let P := net.srnLaw θ x₀
  let A : ℕ × (Fin N → ℕ) → Set (ℕ → (Fin N → ℕ) × ℝ≥0∞) := fun p ↦
    {ω | jumpTime ω p.1 < (T : ℝ≥0∞) ∧ (ω p.1).1 = p.2}
  have hA_m : ∀ p, MeasurableSet (A p) := fun p ↦
    (MeasureTheory.Filtration.le (MeasureTheory.Filtration.piLE
      (X := fun _ : ℕ ↦ (Fin N → ℕ) × ℝ≥0∞)) p.1 _
      (measurableSet_piLE_jumpTime_lt p.1 (T : ℝ≥0∞))).inter
      (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply p.1)) measurable_const)
  let δ_fn : ℕ → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun l ω ↦
    ((min (jumpTime ω (l + 1)) (T : ℝ≥0∞)) - (min (jumpTime ω l) (T : ℝ≥0∞))).toReal
  let u_fn : ℕ → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun l ω ↦ (jumpTime ω l).toReal
  have hδ_m : ∀ l, Measurable (δ_fn l) := fun l ↦
    (((measurable_jumpTime (l + 1)).min measurable_const).sub
      ((measurable_jumpTime l).min measurable_const)).ennreal_toReal
  have hu_m : ∀ l, Measurable (u_fn l) := fun l ↦ (measurable_jumpTime l).ennreal_toReal
  have hδ_nonneg : ∀ l ω, 0 ≤ δ_fn l ω := fun _ _ ↦ ENNReal.toReal_nonneg
  have hu_le_T : ∀ l ω, jumpTime ω l < (T : ℝ≥0∞) → 0 ≤ u_fn l ω ∧ u_fn l ω ≤ (T : ℝ) :=
    fun l ω hlt ↦ ⟨ENNReal.toReal_nonneg, by
      simpa [u_fn] using (ENNReal.toReal_strict_mono ENNReal.coe_ne_top hlt).le⟩
  have hδ_le_T : ∀ l ω, δ_fn l ω ≤ (T : ℝ) := fun l ω ↦ by
    simpa [δ_fn] using ENNReal.toReal_mono ENNReal.coe_ne_top
      (tsub_le_self.trans (min_le_right (jumpTime ω (l + 1)) (T : ℝ≥0∞)))
  let majL : ℕ × (Fin N → ℕ) → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun p ↦
    (A p).indicator (fun ω ↦ K * popLyapunov m p.2 * δ_fn p.1 ω)
  let majR : ℕ × (Fin N → ℕ) → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun p ↦
    (A p).indicator (fun ω ↦ K * popLyapunov m p.2 *
      ∫ s in (0 : ℝ)..((T : ℝ) - u_fn p.1 ω), Real.exp (-net.totalPropensity p.2 θ * s))
  have hmaj_enn_eq : ∀ p : ℕ × (Fin N → ℕ),
      ∫⁻ ω, ENNReal.ofReal (majL p ω) ∂P = ∫⁻ ω, ENNReal.ofReal (majR p ω) ∂P := fun p ↦ by
    have hL_nn : ∀ ω, 0 ≤ majL p ω := fun ω ↦ by
      by_cases hω : ω ∈ A p
      · simp only [majL, Set.indicator_of_mem hω]
        exact mul_nonneg (mul_nonneg hK (popLyapunov_nonneg m p.2)) (hδ_nonneg p.1 ω)
      · simp [majL, hω]
    have hR_nn : ∀ ω, 0 ≤ majR p ω := fun ω ↦ by
      by_cases hω : ω ∈ A p
      · simp only [majR, Set.indicator_of_mem hω]
        exact mul_nonneg (mul_nonneg hK (popLyapunov_nonneg m p.2))
          (intervalIntegral.integral_nonneg (sub_nonneg.mpr (hu_le_T p.1 ω hω.1).2)
            fun _ _ ↦ (Real.exp_pos _).le)
      · simp [majR, hω]
    have hL_int : Integrable (majL p) P := by
      refine Integrable.of_bound
        ((measurable_const.mul (hδ_m p.1)).indicator (hA_m p) |>.aestronglyMeasurable)
        (K * popLyapunov m p.2 * (T : ℝ)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hL_nn ω)]
      by_cases hω : ω ∈ A p
      · simp only [majL, Set.indicator_of_mem hω]
        exact mul_le_mul_of_nonneg_left (hδ_le_T p.1 ω) (mul_nonneg hK (popLyapunov_nonneg m p.2))
      · simp only [majL, Set.indicator_of_notMem hω]
        exact mul_nonneg (mul_nonneg hK (popLyapunov_nonneg m p.2)) T.coe_nonneg
    have hR_int : Integrable (majR p) P := by
      have hprim : Continuous (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x,
          Real.exp (-net.totalPropensity p.2 θ * r)) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (Real.continuous_exp.comp (by fun_prop)).intervalIntegrable a b) 0
      refine Integrable.of_bound
        ((measurable_const.mul ((hprim.comp (continuous_const.sub continuous_id)).measurable.comp
          (hu_m p.1))).indicator (hA_m p) |>.aestronglyMeasurable)
        (K * popLyapunov m p.2 * (T : ℝ)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_nn ω)]
      by_cases hω : ω ∈ A p
      · simp only [majR, Set.indicator_of_mem hω]
        have hu0 : 0 ≤ (T : ℝ) - u_fn p.1 ω := sub_nonneg.mpr (hu_le_T p.1 ω hω.1).2
        have hint_le : (∫ s in (0 : ℝ)..((T : ℝ) - u_fn p.1 ω),
            Real.exp (-net.totalPropensity p.2 θ * s)) ≤ (T : ℝ) := by
          have hmono := intervalIntegral.integral_mono_on hu0
            ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 _)
            (intervalIntegrable_const (μ := volume)) fun s hs ↦ Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hrate p.2)) hs.1)
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
          exact hmono.trans (sub_le_self (T : ℝ) (hu_le_T p.1 ω hω.1).1)
        exact mul_le_mul_of_nonneg_left hint_le (mul_nonneg hK (popLyapunov_nonneg m p.2))
      · simp only [majR, Set.indicator_of_notMem hω]
        exact mul_nonneg (mul_nonneg hK (popLyapunov_nonneg m p.2)) T.coe_nonneg
    have hmaj_eq : ∫ ω, majL p ω ∂P = ∫ ω, majR p ω ∂P := by
      dsimp only [majL, majR]
      rw [integral_indicator (hA_m p), integral_indicator (hA_m p)]
      have h1 := setIntegral_jumpInterval_continuous_cell net θ hrate x₀ T p.1 p.2
        (φ := fun _ ↦ (1 : ℝ)) continuous_const
      simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
      change ∫ ω in A p, K * popLyapunov m p.2 * δ_fn p.1 ω ∂P =
        ∫ ω in A p, K * popLyapunov m p.2 *
          (∫ s in (0 : ℝ)..((T : ℝ) - u_fn p.1 ω), Real.exp (-net.totalPropensity p.2 θ * s)) ∂P
      rw [integral_const_mul, integral_const_mul, h1]
    rw [← ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nn),
      ← ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all _ hR_nn), hmaj_eq]
  have hmajL_sum_ne_top : (∑' p : ℕ × (Fin N → ℕ), ∫⁻ ω, ENNReal.ofReal (majL p ω) ∂P) ≠ ⊤ := by
    have hm : ∀ p, AEMeasurable (fun ω ↦ ENNReal.ofReal (majL p ω)) P := fun p ↦
      ((measurable_const.mul (hδ_m p.1)).indicator (hA_m p)).ennreal_ofReal.aemeasurable
    rw [← lintegral_tsum hm]
    have hae : (fun ω ↦ ∑' p : ℕ × (Fin N → ℕ), ENNReal.ofReal (majL p ω)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..(T : ℝ),
          K * popLyapunov m (jumpProcess ω s.toNNReal)) := by
      filter_upwards [hfin] with ω hω
      have hpair := tsum_pair_indicator_eq hω
        (fun l y ↦ ENNReal.ofReal (K * popLyapunov m y * δ_fn l ω))
      have htsum_eq : (∑' p : ℕ × (Fin N → ℕ), ENNReal.ofReal (majL p ω)) =
          ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
            ENNReal.ofReal (K * popLyapunov m (ω l).1 * δ_fn l ω) else 0 := by
        refine (tsum_congr fun p ↦ ?_).trans hpair
        by_cases h : jumpTime ω p.1 < (T : ℝ≥0∞) ∧ (ω p.1).1 = p.2 <;> simp [majL, A, h]
      obtain ⟨K_cnt, hK_cnt⟩ := exists_jumpCountAt_eq_natCast hω.ne
      obtain ⟨_, hK_gt⟩ := jumpCountAt_eq_natCast_iff.mp hK_cnt
      have hl_out : ∀ l ∉ Finset.range (K_cnt + 1),
          (if jumpTime ω l < (T : ℝ≥0∞) then
            ENNReal.ofReal (K * popLyapunov m (ω l).1 * δ_fn l ω) else 0) = 0 :=
        fun l hl ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt
          (not_lt.mpr (hK_gt.le.trans (monotone_jumpTime ω
            (not_lt.mp (Finset.mem_range.not.mp hl)))))
      rw [htsum_eq, tsum_eq_sum hl_out]
      have hfin_ite : (∑ l ∈ Finset.range (K_cnt + 1),
          if jumpTime ω l < (T : ℝ≥0∞) then
            ENNReal.ofReal (K * popLyapunov m (ω l).1 * δ_fn l ω) else 0) =
          ∑ l ∈ Finset.range (K_cnt + 1),
            ENNReal.ofReal (if jumpTime ω l < (T : ℝ≥0∞) then
              K * popLyapunov m (ω l).1 * δ_fn l ω else 0) :=
        Finset.sum_congr rfl fun l _ ↦ by by_cases hlt : jumpTime ω l < (T : ℝ≥0∞) <;> simp [hlt]
      rw [hfin_ite, ← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg hK (popLyapunov_nonneg m _)) (hδ_nonneg l ω)
        · exact le_rfl]
      congr 1
      have hdecomp := integral_jumpProcess_interval_eq_tsum_shift hω
        (H := fun x _ ↦ K * popLyapunov m x) (fun _ ↦ intervalIntegrable_const)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hdecomp
      rw [hdecomp, tsum_eq_sum fun l hl ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt
        (not_lt.mpr (hK_gt.le.trans (monotone_jumpTime ω
          (not_lt.mp (Finset.mem_range.not.mp hl)))))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlt : jumpTime ω l < (T : ℝ≥0∞) <;> simp [hlt, δ_fn, mul_comm]
    rw [lintegral_congr_ae hae]
    exact hintM.lintegral_lt_top.ne
  have hmajR_sum_ne_top : (∑' p : ℕ × (Fin N → ℕ), ∫⁻ ω, ENNReal.ofReal (majR p ω) ∂P) ≠ ⊤ := by
    simpa only [hmaj_enn_eq] using hmajL_sum_ne_top
  let F : ℕ × (Fin N → ℕ) → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun p ↦
    (A p).indicator (fun ω ↦ w p.2 * ∫ s in (0 : ℝ)..δ_fn p.1 ω, ψ p.2 (u_fn p.1 ω + s))
  let G : ℕ × (Fin N → ℕ) → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun p ↦
    (A p).indicator (fun ω ↦ w p.2 * ∫ s in (0 : ℝ)..((T : ℝ) - u_fn p.1 ω),
      ψ p.2 (u_fn p.1 ω + s) * Real.exp (-net.totalPropensity p.2 θ * s))
  let Pψ : (Fin N → ℕ) → ℝ → ℝ := fun y x ↦ ∫ r in (0 : ℝ)..x, ψ y r
  have hPψ : ∀ y, Continuous (Pψ y) := fun y ↦
    intervalIntegral.continuous_primitive (fun a b ↦ (hψ y).intervalIntegrable a b) 0
  let Qψ : (Fin N → ℕ) → ℝ → ℝ := fun y x ↦
    ∫ r in (0 : ℝ)..x, ψ y r * Real.exp (-net.totalPropensity y θ * r)
  have hQψ : ∀ y, Continuous (Qψ y) := fun y ↦ intervalIntegral.continuous_primitive
    (fun a b ↦ (by fun_prop : Continuous fun r : ℝ ↦
      ψ y r * Real.exp (-net.totalPropensity y θ * r)).intervalIntegrable a b) 0
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) P := fun p ↦ by
    have heq : (fun ω ↦ w p.2 * ∫ s in (0 : ℝ)..δ_fn p.1 ω, ψ p.2 (u_fn p.1 ω + s)) =
        fun ω ↦ w p.2 * (Pψ p.2 (u_fn p.1 ω + δ_fn p.1 ω) - Pψ p.2 (u_fn p.1 ω)) :=
      funext fun ω ↦ by rw [intervalIntegral_add_left_eq_primitive_sub (hψ p.2)]
    dsimp only [F]; rw [heq]
    have hmeas_sub : Measurable
        (fun ω ↦ Pψ p.2 (u_fn p.1 ω + δ_fn p.1 ω) - Pψ p.2 (u_fn p.1 ω)) :=
      ((hPψ p.2).measurable.comp ((hu_m p.1).add (hδ_m p.1))).sub
        ((hPψ p.2).measurable.comp (hu_m p.1))
    exact (measurable_const.mul hmeas_sub).indicator (hA_m p) |>.aestronglyMeasurable
  have hG_meas : ∀ p, AEStronglyMeasurable (G p) P := fun p ↦ by
    have heq : (fun ω ↦ w p.2 * ∫ s in (0 : ℝ)..((T : ℝ) - u_fn p.1 ω),
          ψ p.2 (u_fn p.1 ω + s) * Real.exp (-net.totalPropensity p.2 θ * s)) =
        fun ω ↦ w p.2 * (Real.exp (net.totalPropensity p.2 θ * u_fn p.1 ω) *
          (Qψ p.2 (u_fn p.1 ω + ((T : ℝ) - u_fn p.1 ω)) - Qψ p.2 (u_fn p.1 ω))) :=
      funext fun ω ↦ by
        rw [intervalIntegral_exp_mul_add_left (hψ p.2) (net.totalPropensity p.2 θ)]
    dsimp only [G]; rw [heq]
    have hcont_u : Continuous (fun x : ℝ ↦
        Real.exp (net.totalPropensity p.2 θ * x) * (Qψ p.2 (x + ((T : ℝ) - x)) - Qψ p.2 x)) :=
      (Real.continuous_exp.comp (by fun_prop)).mul
        ((hQψ p.2).comp (continuous_id.add (continuous_const.sub continuous_id)) |>.sub (hQψ p.2))
    exact (measurable_const.mul (hcont_u.measurable.comp (hu_m p.1))).indicator (hA_m p)
      |>.aestronglyMeasurable
  have hF_bnd : (∑' p : ℕ × (Fin N → ℕ), ∫⁻ ω, ‖F p ω‖ₑ ∂P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hmajL_sum_ne_top (tsum_le_tsum fun p ↦ lintegral_mono fun ω ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hω : ω ∈ A p
    · simp only [F, majL, Set.indicator_of_mem hω, ← intervalIntegral.integral_const_mul]
      have hu_bnd := hu_le_T p.1 ω hω.1
      have hδ_nn := hδ_nonneg p.1 ω
      have hδ_le_sub : δ_fn p.1 ω ≤ (T : ℝ) - u_fn p.1 ω := by
        dsimp only [δ_fn, u_fn]
        rw [min_eq_left hω.1.le, ← ENNReal.coe_toReal T,
          ← ENNReal.toReal_sub_of_le hω.1.le ENNReal.coe_ne_top]
        exact ENNReal.toReal_mono (ENNReal.sub_ne_top ENNReal.coe_ne_top)
          (tsub_le_tsub_right (min_le_right _ _) _)
      refine (intervalIntegral.abs_integral_le_integral_abs hδ_nn).trans ?_
      refine (intervalIntegral.integral_mono_on hδ_nn
        ((by fun_prop : Continuous fun s : ℝ ↦
          |w p.2 * ψ p.2 (u_fn p.1 ω + s)|).intervalIntegrable 0 (δ_fn p.1 ω))
        (intervalIntegrable_const (μ := volume)) fun s hs ↦
          hbnd p.2 (u_fn p.1 ω + s)
            ⟨by linarith [hu_bnd.1, hs.1], by linarith [hu_bnd.2, hs.2, hδ_le_sub,
              T.coe_nonneg]⟩).trans ?_
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact le_of_eq (by ring)
    · simp [F, majL, hω]
  have hG_bnd : (∑' p : ℕ × (Fin N → ℕ), ∫⁻ ω, ‖G p ω‖ₑ ∂P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hmajR_sum_ne_top (tsum_le_tsum fun p ↦ lintegral_mono fun ω ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hω : ω ∈ A p
    · simp only [G, majR, Set.indicator_of_mem hω, ← intervalIntegral.integral_const_mul]
      have hu_bnd := hu_le_T p.1 ω hω.1
      have hu0 : 0 ≤ (T : ℝ) - u_fn p.1 ω := sub_nonneg.mpr hu_bnd.2
      refine (intervalIntegral.abs_integral_le_integral_abs hu0).trans ?_
      refine intervalIntegral.integral_mono_on hu0
        ((by fun_prop : Continuous fun s : ℝ ↦
          |w p.2 * (ψ p.2 (u_fn p.1 ω + s) *
            Real.exp (-net.totalPropensity p.2 θ * s))|).intervalIntegrable 0 _)
        ((by fun_prop : Continuous fun s : ℝ ↦
          K * popLyapunov m p.2 *
            Real.exp (-net.totalPropensity p.2 θ * s)).intervalIntegrable 0 _)
        fun s hs ↦ ?_
      rw [← mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (hbnd p.2 (u_fn p.1 ω + s)
          ⟨by linarith [hu_bnd.1, hs.1], by linarith [hu_bnd.2, hs.2, T.coe_nonneg]⟩)
        (Real.exp_pos _).le
    · simp [G, majR, hω]
  have haeF : (fun ω ↦ ∑' p : ℕ × (Fin N → ℕ), F p ω) =ᵐ[P]
      fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ),
        w (jumpProcess ω s.toNNReal) * ψ (jumpProcess ω s.toNNReal) s := by
    filter_upwards [hfin] with ω hω
    rw [integral_jumpProcess_interval_eq_tsum_shift hω (H := fun x s ↦ w x * ψ x s)
      (fun x ↦ (continuous_const.mul (hψ x)).intervalIntegrable 0 (T : ℝ))]
    have hpair := tsum_pair_indicator_eq hω
      (fun l y ↦ w y * ∫ s in (0 : ℝ)..δ_fn l ω, ψ y (u_fn l ω + s))
    refine (tsum_congr fun p ↦ ?_).trans (hpair.trans (tsum_congr fun l ↦ ?_))
    · dsimp only [F, A]
      by_cases h : jumpTime ω p.1 < (T : ℝ≥0∞) ∧ (ω p.1).1 = p.2
      · rw [Set.indicator_of_mem h, ← h.2]; simp [h]
      · rw [Set.indicator_of_notMem h]; simp [h]
    · by_cases hlt : jumpTime ω l < (T : ℝ≥0∞)
      · simp [hlt, δ_fn, u_fn, intervalIntegral.integral_const_mul]
      · simp [hlt]
  have haeG : (fun ω ↦ ∑' p : ℕ × (Fin N → ℕ), G p ω) =ᵐ[P]
      fun ω ↦ ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
        w (ω l).1 * ∫ s in (0 : ℝ)..((T : ℝ) - (jumpTime ω l).toReal),
          ψ (ω l).1 ((jumpTime ω l).toReal + s) * Real.exp (-net.totalPropensity (ω l).1 θ * s)
      else 0 := by
    filter_upwards [hfin] with ω hω
    have hpair := tsum_pair_indicator_eq hω
      (fun l y ↦ w y * ∫ s in (0 : ℝ)..((T : ℝ) - u_fn l ω),
        ψ y (u_fn l ω + s) * Real.exp (-net.totalPropensity y θ * s))
    refine (tsum_congr fun p ↦ ?_).trans (hpair.trans (tsum_congr fun l ↦ ?_))
    · dsimp only [G, A]
      by_cases h : jumpTime ω p.1 < (T : ℝ≥0∞) ∧ (ω p.1).1 = p.2
      · rw [Set.indicator_of_mem h, ← h.2]; simp [h]
      · rw [Set.indicator_of_notMem h]; simp [h]
    · by_cases hlt : jumpTime ω l < (T : ℝ≥0∞) <;> simp only [hlt, ↓reduceIte, u_fn]
  refine ⟨(integrable_tsum_indicator hfin (fun p ω h ↦ Set.indicator_of_notMem h _)
      hF_meas hF_bnd).congr haeF,
    (integrable_tsum_indicator hfin (fun p ω h ↦ Set.indicator_of_notMem h _)
      hG_meas hG_bnd).congr haeG, ?_⟩
  rw [← integral_congr_ae haeF, ← integral_congr_ae haeG,
    integral_tsum hF_meas hF_bnd, integral_tsum hG_meas hG_bnd]
  refine tsum_congr fun p ↦ ?_
  dsimp only [F, G]
  rw [integral_indicator (hA_m p), integral_indicator (hA_m p),
    integral_const_mul, integral_const_mul]
  congr 1
  exact setIntegral_jumpInterval_continuous_cell net θ hrate x₀ T p.1 p.2 (hψ p.2)

namespace ReactionNetwork

variable {N M d : ℕ}

private def step2PathTerm (net : ReactionNetwork N M d) (T : ℝ≥0) (k : Fin M)
    (w : (Fin N → ℕ) → ℝ) (Φ : (Fin N → ℕ) → ℝ≥0 → ℝ)
    (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) : ℝ :=
  ∫ s in (0 : ℝ)..(T : ℝ),
    w (jumpProcess ω s.toNNReal) *
      stateDiff (net.stoich k) (fun z ↦ Φ z (Real.toNNReal ((T : ℝ) - s)))
        (jumpProcess ω s.toNNReal)

private def step2JumpTerm (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (T : ℝ≥0) (k : Fin M)
    (w : (Fin N → ℕ) → ℝ) (Φ : (Fin N → ℕ) → ℝ≥0 → ℝ)
    (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) : ℝ :=
  ∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then
    w (ω l).1 * net.appendixJumpIntegrand θ T k Φ ω l
  else 0

private lemma step2_term_eq (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (hrate : ∀ x, 0 ≤ net.totalPropensity x θ) (x₀ : Fin N → ℕ) (T : ℝ≥0) (k : Fin M)
    (hfin : ∀ᵐ ω ∂net.srnLaw θ x₀, jumpCountAt ω T < ⊤)
    (w : (Fin N → ℕ) → ℝ) {Kw : ℝ} (hKw : 0 ≤ Kw) {mw : ℕ}
    (hw : ∀ y, |w y| ≤ Kw * popLyapunov mw y)
    (Φ : (Fin N → ℕ) → ℝ≥0 → ℝ) (hΦ_cont : ∀ z, Continuous (fun r : ℝ ↦ Φ z r.toNNReal))
    {KΦ : ℝ} (hKΦ : 0 ≤ KΦ) {mΦ : ℕ}
    (hΦ_bnd : ∀ z, ∀ t : ℝ≥0, t ≤ T → |Φ z t| ≤ KΦ * popLyapunov mΦ z) :
    Integrable (net.step2PathTerm T k w Φ) (net.srnLaw θ x₀) ∧
    Integrable (net.step2JumpTerm θ T k w Φ) (net.srnLaw θ x₀) ∧
    (∫ ω, net.step2JumpTerm θ T k w Φ ω ∂net.srnLaw θ x₀) =
      ∫ ω, net.step2PathTerm T k w Φ ω ∂net.srnLaw θ x₀ := by
  have hcont : ∀ y, Continuous (fun r : ℝ ↦ stateDiff (net.stoich k)
      (fun z ↦ Φ z (Real.toNNReal ((T : ℝ) - r))) y) := fun y ↦ by
    simp only [stateDiff_apply, ← srnJumpMap_apply]
    exact ((hΦ_cont (net.srnJumpMap k y)).comp (continuous_const.sub continuous_id)).sub
      ((hΦ_cont y).comp (continuous_const.sub continuous_id))
  let Kψ := KΦ * ((1 + (net.maxStoichNorm : ℝ)) ^ mΦ + 1)
  have hKψ : 0 ≤ Kψ := by positivity
  have hψ_bnd : ∀ r ∈ Set.Icc (0 : ℝ) (2 * (T : ℝ)), ∀ z,
      |stateDiff (net.stoich k) (fun z' ↦ Φ z' (Real.toNNReal ((T : ℝ) - r))) z| ≤
        Kψ * popLyapunov mΦ z := fun r hr z ↦ by
    refine net.abs_stateDiff_le_of_popLyapunov hKΦ (fun z' ↦ hΦ_bnd z' _ ?_) k z
    change max ((T : ℝ) - r) 0 ≤ (T : ℝ)
    exact max_le (sub_le_self _ hr.1) T.coe_nonneg
  obtain ⟨cM, hcM, hmomM⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn (mw + mΦ)
  have hintM : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ),
      (Kw * Kψ) * popLyapunov (mw + mΦ) (jumpProcess ω s.toNNReal)) (net.srnLaw θ x₀) :=
    (trajectory_integral_fubini_of_lyapunov (t := T)
      (G := fun _ y ↦ (Kw * Kψ) * popLyapunov (mw + mΦ) y)
      (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ (mw + mΦ) · x₀)
      (hmomM θ hθ · x₀) hcM (fun _ ↦ measurable_const) (mul_nonneg hKw hKψ)
      (fun _ _ y ↦ by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hKw hKψ) (popLyapunov_nonneg _ y))])).2.1
  have hres := srn_integral_jumpInterval_weighted_eq net θ hrate x₀ T hfin w
    (fun y r ↦ stateDiff (net.stoich k) (fun z ↦ Φ z (Real.toNNReal ((T : ℝ) - r))) y)
    hcont (mul_nonneg hKw hKψ) (m := mw + mΦ) (fun y r hr ↦ by
      rw [abs_mul, ← popLyapunov_mul]
      calc |w y| * |stateDiff (net.stoich k) (fun z ↦ Φ z (Real.toNNReal ((T : ℝ) - r))) y|
          ≤ (Kw * popLyapunov mw y) * (Kψ * popLyapunov mΦ y) :=
            mul_le_mul (hw y) (hψ_bnd r hr y) (abs_nonneg _)
              (mul_nonneg hKw (popLyapunov_nonneg _ _))
        _ = Kw * Kψ * (popLyapunov mw y * popLyapunov mΦ y) := by ring) hintM
  have hj_eq : net.step2JumpTerm θ T k w Φ = fun ω ↦ ∑' l : ℕ,
      if jumpTime ω l < (T : ℝ≥0∞) then w (ω l).1 * ∫ s in (0 : ℝ)..((T : ℝ) -
        (jumpTime ω l).toReal), stateDiff (net.stoich k) (fun z ↦ Φ z (Real.toNNReal
          ((T : ℝ) - ((jumpTime ω l).toReal + s)))) (ω l).1 *
        Real.exp (-net.totalPropensity (ω l).1 θ * s) else 0 := by
    ext ω
    dsimp only [step2JumpTerm]
    refine tsum_congr fun l ↦ ?_
    by_cases hlt : jumpTime ω l < (T : ℝ≥0∞)
    · simp only [hlt, ↓reduceIte, appendixJumpIntegrand]
      simp_rw [sub_add_eq_sub_sub]
    · simp [hlt]
  rw [hj_eq]
  exact ⟨hres.1, hres.2.1, hres.2.2.symm⟩

private lemma step2_all_terms (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) (k : Fin M) :
    let Φ₁ : (Fin N → ℕ) → ℝ≥0 → ℝ := fun y t ↦ net.expectedOutput θ y f t
    let Φ₂ : (Fin N → ℕ) → ℝ≥0 → ℝ := fun y t ↦ net.firstOrderSensitivity j θ y f t
    let Φ₃ : (Fin N → ℕ) → ℝ≥0 → ℝ := fun y t ↦ net.firstOrderSensitivity i θ y f t
    let w₁ := fun y ↦ partialDeriv2 i j (net.propensity k y) θ
    let w₂ := fun y ↦ partialDeriv i (net.propensity k y) θ
    let w₃ := fun y ↦ partialDeriv j (net.propensity k y) θ
    (Integrable (net.step2PathTerm T k w₁ Φ₁) (net.srnLaw θ x₀) ∧
     Integrable (net.step2JumpTerm θ T k w₁ Φ₁) (net.srnLaw θ x₀) ∧
     (∫ ω, net.step2JumpTerm θ T k w₁ Φ₁ ω ∂net.srnLaw θ x₀) =
       ∫ ω, net.step2PathTerm T k w₁ Φ₁ ω ∂net.srnLaw θ x₀) ∧
    (Integrable (net.step2PathTerm T k w₂ Φ₂) (net.srnLaw θ x₀) ∧
     Integrable (net.step2JumpTerm θ T k w₂ Φ₂) (net.srnLaw θ x₀) ∧
     (∫ ω, net.step2JumpTerm θ T k w₂ Φ₂ ω ∂net.srnLaw θ x₀) =
       ∫ ω, net.step2PathTerm T k w₂ Φ₂ ω ∂net.srnLaw θ x₀) ∧
    (Integrable (net.step2PathTerm T k w₃ Φ₃) (net.srnLaw θ x₀) ∧
     Integrable (net.step2JumpTerm θ T k w₃ Φ₃) (net.srnLaw θ x₀) ∧
     (∫ ω, net.step2JumpTerm θ T k w₃ Φ₃ ω ∂net.srnLaw θ x₀) =
       ∫ ω, net.step2PathTerm T k w₃ Φ₃ ω ∂net.srnLaw θ x₀) := by
  obtain ⟨hc3, hpi, hpj, hpij⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hc1 : ∀ m x, ContDiffOn ℝ 1 (net.propensity m x) U :=
    fun m x ↦ (hc3 m x).of_le (by norm_num)
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  have hrate : ∀ x, 0 ≤ net.totalPropensity x θ :=
    totalPropensity_nonneg fun m x ↦ hnn m x θ hθ
  have hfin := (net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀).mono fun _ h ↦ h T
  obtain ⟨K_out, hK_out, c_out, hc_out, m_out, hbd_out⟩ :=
    net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨K_sj, hK_sj, c_sj, hc_sj, m_sj, hbd_sj⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hc1 hpj hf
  obtain ⟨K_si, hK_si, c_si, hc_si, m_si, hbd_si⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hc1 hpi hf
  obtain ⟨K_pij, hK_pij, m_pij, hbd_pij⟩ := exists_uniform_nat_pow_bound hpij
  obtain ⟨K_pi, hK_pi, m_pi, hbd_pi⟩ := exists_uniform_nat_pow_bound hpi
  obtain ⟨K_pj, hK_pj, m_pj, hbd_pj⟩ := exists_uniform_nat_pow_bound hpj
  refine ⟨?_, ?_, ?_⟩
  · exact net.step2_term_eq hdyn hθ hrate x₀ T k hfin _ hK_pij (hbd_pij k · θ hθ) _
      (fun z ↦ (net.continuousOn_expectedOutput hdyn hc1 hf z).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hθ, trivial⟩)
      (by positivity) (fun z t ht ↦ (hbd_out θ hθ t z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht hc_out)) hK_out) (popLyapunov_nonneg _ _)))
  · exact net.step2_term_eq hdyn hθ hrate x₀ T k hfin _ hK_pi (hbd_pi k · θ hθ) _
      (fun z ↦ (net.continuous_firstOrderSensitivity_time hU hdyn hc1 hpj hf hθ z).comp
        continuous_real_toNNReal)
      (by positivity) (fun z t ht ↦ (hbd_sj θ hθ t z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht hc_sj)) hK_sj) (popLyapunov_nonneg _ _)))
  · exact net.step2_term_eq hdyn hθ hrate x₀ T k hfin _ hK_pj (hbd_pj k · θ hθ) _
      (fun z ↦ (net.continuous_firstOrderSensitivity_time hU hdyn hc1 hpi hf hθ z).comp
        continuous_real_toNNReal)
      (by positivity) (fun z t ht ↦ (hbd_si θ hθ t z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht hc_si)) hK_si) (popLyapunov_nonneg _ _)))

private lemma appendixFirstExpression_ae_eq (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ) (T : ℝ≥0)
    (hfin : ∀ᵐ ω ∂net.srnLaw θ x₀, jumpCountAt ω T < ⊤) :
    net.appendixFirstExpression i j θ f T =ᵐ[net.srnLaw θ x₀] fun ω ↦ ∑ k : Fin M, (
      net.step2JumpTerm θ T k (fun y ↦ partialDeriv2 i j (net.propensity k y) θ)
        (fun y t ↦ net.expectedOutput θ y f t) ω +
      net.step2JumpTerm θ T k (fun y ↦ partialDeriv i (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω +
      net.step2JumpTerm θ T k (fun y ↦ partialDeriv j (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity i θ y f t) ω) := by
  filter_upwards [hfin] with ω hω
  obtain ⟨K_cnt, hK_cnt⟩ := exists_jumpCountAt_eq_natCast hω.ne
  obtain ⟨_, hK_gt⟩ := jumpCountAt_eq_natCast_iff.mp hK_cnt
  have hfin_tsum : ∀ g : ℕ → ℝ,
      (∑' l : ℕ, if jumpTime ω l < (T : ℝ≥0∞) then g l else 0) =
        ∑ l ∈ Finset.range (K_cnt + 1), if jumpTime ω l < (T : ℝ≥0∞) then g l else 0 :=
    fun g ↦ tsum_eq_sum fun l hl ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt
      (not_lt.mpr (hK_gt.le.trans (monotone_jumpTime ω (not_lt.mp (Finset.mem_range.not.mp hl)))))
  rw [appendixFirstExpression_def, hfin_tsum]
  dsimp only [step2JumpTerm]
  simp_rw [hfin_tsum]
  have hite : ∀ l : ℕ, (if jumpTime ω l < (T : ℝ≥0∞) then
        ∑ k : Fin M, (
          partialDeriv2 i j (net.propensity k (ω l).1) θ *
            appendixJumpIntegrand net θ T k (fun y t ↦ net.expectedOutput θ y f t) ω l +
          partialDeriv i (net.propensity k (ω l).1) θ *
            appendixJumpIntegrand net θ T k (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω l +
          partialDeriv j (net.propensity k (ω l).1) θ *
            appendixJumpIntegrand net θ T k (fun y t ↦ net.firstOrderSensitivity i θ y f t) ω l)
      else 0) =
      ∑ k : Fin M, if jumpTime ω l < (T : ℝ≥0∞) then (
          partialDeriv2 i j (net.propensity k (ω l).1) θ *
            appendixJumpIntegrand net θ T k (fun y t ↦ net.expectedOutput θ y f t) ω l +
          partialDeriv i (net.propensity k (ω l).1) θ *
            appendixJumpIntegrand net θ T k (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω l +
          partialDeriv j (net.propensity k (ω l).1) θ *
            appendixJumpIntegrand net θ T k (fun y t ↦ net.firstOrderSensitivity i θ y f t) ω l)
      else 0 := fun l ↦ by by_cases hlt : jumpTime ω l < (T : ℝ≥0∞) <;> simp [hlt]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlt : jumpTime ω l < (T : ℝ≥0∞) <;> simp [hlt]

/-- Bochner integrability of `secondOrderPathFunctional` under `net.srnLaw θ x₀`. -/
theorem integrable_secondOrderPathFunctional_step2 (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    Integrable (net.secondOrderPathFunctional i j θ f T) (net.srnLaw θ x₀) := by
  have heq : net.secondOrderPathFunctional i j θ f T = fun ω ↦ ∑ k : Fin M, (
      net.step2PathTerm T k (fun y ↦ partialDeriv2 i j (net.propensity k y) θ)
        (fun y t ↦ net.expectedOutput θ y f t) ω +
      net.step2PathTerm T k (fun y ↦ partialDeriv i (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω +
      net.step2PathTerm T k (fun y ↦ partialDeriv j (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity i θ y f t) ω) := by
    ext ω; rw [secondOrderPathFunctional_def]; rfl
  rw [heq]
  refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := net.step2_all_terms hU hdyn hreg hf hθ x₀ T k
  exact (h1.1.add h2.1).add h3.1

/-- Bochner integrability of `appendixFirstExpression` under `net.srnLaw θ x₀`. -/
theorem integrable_appendixFirstExpression (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    Integrable (net.appendixFirstExpression i j θ f T) (net.srnLaw θ x₀) := by
  have hfin := (net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀).mono fun _ h ↦ h T
  refine Integrable.congr ?_ (net.appendixFirstExpression_ae_eq i j θ f x₀ T hfin).symm
  refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := net.step2_all_terms hU hdyn hreg hf hθ x₀ T k
  exact (h1.2.1.add h2.2.1).add h3.2.1

/-- Appendix Step 2 (`\label{sensitivity_first_expression}`, `main.tex:1276-1312`):
the jump-time expression `appendixFirstExpression` and the trajectory-integral functional
`secondOrderPathFunctional` have identical expectation under `net.srnLaw θ x₀`. -/
theorem integral_appendixFirstExpression_eq_integral_secondOrderPathFunctional
    (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    ∫ ω, net.appendixFirstExpression i j θ f T ω ∂net.srnLaw θ x₀ =
      ∫ ω, net.secondOrderPathFunctional i j θ f T ω ∂net.srnLaw θ x₀ := by
  have hfin := (net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀).mono fun _ h ↦ h T
  have hae_app := net.appendixFirstExpression_ae_eq i j θ f x₀ T hfin
  have heq_sec : net.secondOrderPathFunctional i j θ f T = fun ω ↦ ∑ k : Fin M, (
      net.step2PathTerm T k (fun y ↦ partialDeriv2 i j (net.propensity k y) θ)
        (fun y t ↦ net.expectedOutput θ y f t) ω +
      net.step2PathTerm T k (fun y ↦ partialDeriv i (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω +
      net.step2PathTerm T k (fun y ↦ partialDeriv j (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity i θ y f t) ω) := by
    ext ω; rw [secondOrderPathFunctional_def]; rfl
  rw [integral_congr_ae hae_app, heq_sec]
  rw [MeasureTheory.integral_finsetSum _ (fun k _ ↦ by
      obtain ⟨h1, h2, h3⟩ := net.step2_all_terms hU hdyn hreg hf hθ x₀ T k
      exact (h1.2.1.add h2.2.1).add h3.2.1),
    MeasureTheory.integral_finsetSum _ (fun k _ ↦ by
      obtain ⟨h1, h2, h3⟩ := net.step2_all_terms hU hdyn hreg hf hθ x₀ T k
      exact (h1.1.add h2.1).add h3.1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨⟨hI1, hJ1, heq1⟩, ⟨hI2, hJ2, heq2⟩, ⟨hI3, hJ3, heq3⟩⟩ :=
    net.step2_all_terms hU hdyn hreg hf hθ x₀ T k
  have hJ12 : Integrable (fun ω ↦
      net.step2JumpTerm θ T k (fun y ↦ partialDeriv2 i j (net.propensity k y) θ)
        (fun y t ↦ net.expectedOutput θ y f t) ω +
      net.step2JumpTerm θ T k (fun y ↦ partialDeriv i (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω) (net.srnLaw θ x₀) :=
    hJ1.add hJ2
  have hI12 : Integrable (fun ω ↦
      net.step2PathTerm T k (fun y ↦ partialDeriv2 i j (net.propensity k y) θ)
        (fun y t ↦ net.expectedOutput θ y f t) ω +
      net.step2PathTerm T k (fun y ↦ partialDeriv i (net.propensity k y) θ)
        (fun y t ↦ net.firstOrderSensitivity j θ y f t) ω) (net.srnLaw θ x₀) :=
    hI1.add hI2
  rw [integral_add hJ12 hJ3, integral_add hJ1 hJ2,
    integral_add hI12 hI3, integral_add hI1 hI2, heq1, heq2, heq3]

end ReactionNetwork

/-! ### 5. Non-Vacuity Witnesses -/

/-- Concrete one-species, two-reaction bilinear birth–death network for non-vacuity verification:
$\emptyset \xrightarrow{\theta_0 \theta_1} S_1$ and $S_1 \xrightarrow{\theta_1 x_0} \emptyset$. -/
def appendixWitnessNet : ReactionNetwork 1 2 2 where
  stoich := fun | 0 => ![1] | 1 => ![-1]
  propensity := fun
    | 0 => fun _ θ ↦ θ 0 * θ 1
    | 1 => fun x θ ↦ θ 1 * (x 0 : ℝ)

@[simp, grind =] theorem appendixWitnessNet_stoich_zero :
    appendixWitnessNet.stoich 0 = ![1] := by rfl
@[simp, grind =] theorem appendixWitnessNet_stoich_one :
    appendixWitnessNet.stoich 1 = ![-1] := by rfl
@[simp, grind =] theorem appendixWitnessNet_propensity_zero (x : Fin 1 → ℕ) (θ : Fin 2 → ℝ) :
    appendixWitnessNet.propensity 0 x θ = θ 0 * θ 1 := by rfl
@[simp, grind =] theorem appendixWitnessNet_propensity_one (x : Fin 1 → ℕ) (θ : Fin 2 → ℝ) :
    appendixWitnessNet.propensity 1 x θ = θ 1 * (x 0 : ℝ) := by rfl

private lemma hasDerivAt_affine_zero (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + b * s) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a

/-- Joint non-vacuity witness for
`integral_appendixFirstExpression_eq_integral_secondOrderPathFunctional`,
`ae_jumpCountAt_lt_top_fourWayCoupling`, and diagonal splitting regimes. -/
theorem appendixStep2_and_coupling_nonvacuity :
    (∫ ω, appendixWitnessNet.appendixFirstExpression 0 1 ![1, 1]
        (fun x : Fin 1 → ℕ ↦ (x 0 : ℝ)) 1 ω ∂appendixWitnessNet.srnLaw ![1, 1] ![0] =
      ∫ ω, appendixWitnessNet.secondOrderPathFunctional 0 1 ![1, 1]
        (fun x : Fin 1 → ℕ ↦ (x 0 : ℝ)) 1 ω ∂appendixWitnessNet.srnLaw ![1, 1] ![0]) ∧
    (∀ᵐ ω ∂appendixWitnessNet.fourWayCouplingLaw ![1, 1] 0 1 (1 / 2) (fun _ ↦ ![0]),
      ∀ t : ℝ≥0, jumpCountAt ω t < ⊤) ∧
    (0 < appendixWitnessNet.fourWayCouplingRate ![1, 1] 0 1 (1 / 2)
      (0, (true, false, false, false)) (fun _ ↦ ![0])) := by
  let U : Set (Fin 2 → ℝ) := {ξ | ∀ m : Fin 2, 0 < ξ m ∧ ξ m < 2}
  have hU : IsOpen U := by
    have heq : U = (⋂ m : Fin 2, {ξ : Fin 2 → ℝ | 0 < ξ m}) ∩
        (⋂ m : Fin 2, {ξ : Fin 2 → ℝ | ξ m < 2}) := by ext ξ; simp [U, forall_and]
    rw [heq]
    exact (isOpen_iInter_of_finite fun m ↦ isOpen_lt continuous_const (continuous_apply m)).inter
      (isOpen_iInter_of_finite fun m ↦ isOpen_lt (continuous_apply m) continuous_const)
  have hdyn : appendixWitnessNet.SatisfiesPropensityDynkinOn U := by
    rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
    refine ⟨fun k x ξ hξ ↦ ?_, fun k x ξ hξ hpos ↦ ?_, 4, by norm_num, fun x ξ hξ ↦ ?_⟩
    · fin_cases k
      · exact mul_nonneg (hξ 0).1.le (hξ 1).1.le
      · exact mul_nonneg (hξ 1).1.le (Nat.cast_nonneg _)
    · rw [isAdmissibleStep_iff, Fin.forall_fin_one]
      fin_cases k
      · simp; omega
      · have h0 : 0 < x 0 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos
        simp; omega
    · have hp : positiveDriftSet appendixWitnessNet.stoich = {0} := by
        ext k; rw [mem_positiveDriftSet_iff]; fin_cases k <;> simp
      rw [hp, Finset.sum_singleton, appendixWitnessNet_propensity_zero]
      have h0 : ξ 0 ≤ 2 := (hξ 0).2.le
      have h1 : ξ 1 ≤ 2 := (hξ 1).2.le
      have hnn0 : 0 ≤ ξ 0 := (hξ 0).1.le
      have hnn1 : 0 ≤ ξ 1 := (hξ 1).1.le
      have hst : (0 : ℝ) ≤ (stateNorm x : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hpd0_0 : ∀ (x : Fin 1 → ℕ) (ξ : Fin 2 → ℝ),
      partialDeriv 0 (appendixWitnessNet.propensity 0 x) ξ = ξ 1 := fun x ξ ↦ by
    rw [partialDeriv_apply, show (fun s : ℝ ↦
        appendixWitnessNet.propensity 0 x (ξ + s • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ))) =
        fun s : ℝ ↦ ξ 0 * ξ 1 + ξ 1 * s from funext fun s ↦ by simp; ring,
      (hasDerivAt_affine_zero _ _).deriv]
  have hpd0_1 : ∀ (x : Fin 1 → ℕ) (ξ : Fin 2 → ℝ),
      partialDeriv 0 (appendixWitnessNet.propensity 1 x) ξ = 0 := fun x ξ ↦ by
    rw [partialDeriv_apply, show (fun s : ℝ ↦
        appendixWitnessNet.propensity 1 x (ξ + s • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ))) =
        fun _ ↦ ξ 1 * (x 0 : ℝ) from funext fun s ↦ by simp, deriv_const]
  have hpd1_0 : ∀ (x : Fin 1 → ℕ) (ξ : Fin 2 → ℝ),
      partialDeriv 1 (appendixWitnessNet.propensity 0 x) ξ = ξ 0 := fun x ξ ↦ by
    rw [partialDeriv_apply, show (fun s : ℝ ↦
        appendixWitnessNet.propensity 0 x (ξ + s • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))) =
        fun s : ℝ ↦ ξ 0 * ξ 1 + ξ 0 * s from funext fun s ↦ by simp; ring,
      (hasDerivAt_affine_zero _ _).deriv]
  have hpd1_1 : ∀ (x : Fin 1 → ℕ) (ξ : Fin 2 → ℝ),
      partialDeriv 1 (appendixWitnessNet.propensity 1 x) ξ = (x 0 : ℝ) := fun x ξ ↦ by
    rw [partialDeriv_apply, show (fun s : ℝ ↦
        appendixWitnessNet.propensity 1 x (ξ + s • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))) =
        fun s : ℝ ↦ ξ 1 * (x 0 : ℝ) + (x 0 : ℝ) * s from funext fun s ↦ by simp; ring,
      (hasDerivAt_affine_zero _ _).deriv]
  have hreg : appendixWitnessNet.SatisfiesPropensityRegularityOn U 0 1 := by
    rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
    refine ⟨fun k x ↦ ?_,
      fun k ↦ ⟨2, by norm_num, 1, zero_le_one, fun x ξ hξ ↦ ?_⟩,
      fun k ↦ ⟨2, by norm_num, 1, zero_le_one, fun x ξ hξ ↦ ?_⟩,
      fun k ↦ ⟨1, zero_le_one, 0, le_rfl, fun x ξ _ ↦ ?_⟩⟩
    · fin_cases k <;> dsimp [appendixWitnessNet] <;> fun_prop
    · fin_cases k
      · change |partialDeriv 0 (appendixWitnessNet.propensity 0 x) ξ| ≤ _
        rw [hpd0_0, Real.rpow_one, abs_of_pos (hξ 1).1]
        linarith [(hξ 1).2, Nat.cast_nonneg (α := ℝ) (stateNorm x)]
      · change |partialDeriv 0 (appendixWitnessNet.propensity 1 x) ξ| ≤ _
        rw [hpd0_1, abs_zero]
        have : (0 : ℝ) ≤ (stateNorm x : ℝ) := Nat.cast_nonneg _
        positivity
    · fin_cases k
      · change |partialDeriv 1 (appendixWitnessNet.propensity 0 x) ξ| ≤ _
        rw [hpd1_0, Real.rpow_one, abs_of_pos (hξ 0).1]
        linarith [(hξ 0).2, Nat.cast_nonneg (α := ℝ) (stateNorm x)]
      · change |partialDeriv 1 (appendixWitnessNet.propensity 1 x) ξ| ≤ _
        rw [hpd1_1, Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg _)]
        have hsn : (x 0 : ℝ) ≤ (stateNorm x : ℝ) := by simp [stateNorm_apply]
        linarith
    · fin_cases k
      · change |partialDeriv2 0 1 (appendixWitnessNet.propensity 0 x) ξ| ≤ _
        have hd : partialDeriv2 0 1 (appendixWitnessNet.propensity 0 x) ξ = 1 := by
          rw [partialDeriv2_apply, partialDeriv_apply,
            show (fun s : ℝ ↦ partialDeriv 1 (appendixWitnessNet.propensity 0 x)
              (ξ + s • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ))) = fun s : ℝ ↦ ξ 0 + 1 * s from
              funext fun s ↦ by rw [hpd1_0]; simp,
            (hasDerivAt_affine_zero _ _).deriv]
        rw [hd, abs_one, Real.rpow_zero]; norm_num
      · change |partialDeriv2 0 1 (appendixWitnessNet.propensity 1 x) ξ| ≤ _
        have hd : partialDeriv2 0 1 (appendixWitnessNet.propensity 1 x) ξ = 0 := by
          rw [partialDeriv2_apply, partialDeriv_apply,
            show (fun s : ℝ ↦ partialDeriv 1 (appendixWitnessNet.propensity 1 x)
              (ξ + s • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ))) = fun _ ↦ (x 0 : ℝ) from
              funext fun s ↦ by rw [hpd1_1],
            deriv_const]
        rw [hd, abs_zero]; norm_num
  have hf : HasPolyGrowth (fun x : Fin 1 → ℕ ↦ (x 0 : ℝ)) := by
    rw [hasPolyGrowth_iff]
    refine ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_one, one_mul]
    simp [stateNorm_apply]
  have hθ : (![1, 1] : Fin 2 → ℝ) ∈ U := fun m ↦ by fin_cases m <;> norm_num
  have hstencil : ∀ q : Fin 4, fdParamStencil (![1, 1] : Fin 2 → ℝ) 0 1 (1 / 2) q ∈ U :=
    fun q m ↦ by
      fin_cases q <;> dsimp <;> fin_cases m <;>
        simp [fdParamStencil_zero, fdParamStencil_one, fdParamStencil_two, fdParamStencil_three] <;>
        norm_num
  have hreg1 : 0 < appendixWitnessNet.fourWayCouplingRate ![1, 1] 0 1 (1 / 2)
      (0, (true, false, false, false)) (fun _ ↦ ![0]) := by
    refine (appendixWitnessNet.fourWayCoupling_splitting_regime_one ![1, 1] 0 1 (1 / 2) 0 ![0]
      ?_ ?_ ?_).1 <;>
      · simp only [appendixWitnessNet_propensity_zero, fdParamStencil_zero, fdParamStencil_one,
          fdParamStencil_two, fdParamStencil_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Pi.single_eq_same, Pi.single_eq_of_ne]
        norm_num
  exact ⟨appendixWitnessNet.integral_appendixFirstExpression_eq_integral_secondOrderPathFunctional
      hU hdyn hreg hf hθ ![0] 1,
    appendixWitnessNet.ae_jumpCountAt_lt_top_fourWayCoupling hdyn hstencil (fun _ ↦ ![0]),
    hreg1⟩

end Papers.arxiv_2410_11471

end
