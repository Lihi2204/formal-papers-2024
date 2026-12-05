module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Huang, Zhihao Gavin Tang, David Wajc,
   "Online Matching: A Brief Survey", arXiv:2407.05381, https://arxiv.org/abs/2407.05381.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05381.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Short Primal-Dual Analysis of the `BALANCE` Algorithm

Formalizes Section A.1 ("Short analysis of BALANCE", `main.tex:537-602`) of Zhiyi Huang,
Zhihao Gavin Tang, and David Wajc, *Online Matching: A Brief Survey* (`arXiv:2407.05381`).

## Main definitions

* `Papers.arxiv_2407_05381.waterFillDelta`, `waterFillSum`, `balanceThreshold`, `balanceStep`:
  exact water-filling step of `BALANCE` (`main.tex:539-545`) lowering the marginal utility
  `w_i · (1 - g(x_i + x_{i, t}))` continuously to the unique equilibrium threshold `τ* ≥ 0`.
* `Papers.arxiv_2407_05381.balanceAlloc`, `balanceAlgorithm`: sequential causal execution of
  `BALANCE` packaged as an `OnlineAlgorithm`.
* `Papers.arxiv_2407_05381.balanceDualY`, `balanceDualZ`, `deltaPrimal`, `deltaDual`: the dual
  fitting assignment `(y, z)` and per-step primal/dual increments (`main.tex:550-554,572`).

## Main results

* `Papers.arxiv_2407_05381.balance_dual_feasible`, `balance_dual_ge_optMatching`,
  `balance_dual_ge_optFractional`: **Lemma A.1** (`\label{WF:dual-feasible}`, `main.tex:557-568`).
* `Papers.arxiv_2407_05381.balance_deltaPrimal_ge`, `balance_primal_dual_ratio`:
  **Lemma A.2** (`\label{WF:PD}`, `main.tex:571-586`).
* `Papers.arxiv_2407_05381.balance_competitive_matching`, `balance_competitive_fractional`,
  `balanceAlgorithm_isCompetitive`: **Theorem A.3** (`main.tex:589-602`).
-/

public section

namespace Papers.arxiv_2407_05381

open Finset

/-! ### Continuous water-filling step of `BALANCE` (`main.tex:539-545`) -/

/-- Amount of water poured into an offline vertex of weight `wi` and current fractional degree `xi`
when lowering the common marginal-utility water level to threshold `τ ≥ 0`. For `wi > 0` and
`0 ≤ xi ≤ 1`, this equals `0` if `wi · (1 - g(xi)) ≤ τ`, and otherwise equals the unique `δ > 0`
satisfying `wi · (1 - g(xi + δ)) = τ`. -/
noncomputable def waterFillDelta (wi xi τ : ℝ) : ℝ :=
  if wi ≤ 0 then 0
  else Real.log (Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1)) - xi

theorem waterFillDelta_of_nonpos {wi xi τ : ℝ} (hw : wi ≤ 0) :
    waterFillDelta wi xi τ = 0 := by
  unfold waterFillDelta
  simp [hw]

theorem waterFillDelta_of_pos {wi xi τ : ℝ} (hw : 0 < wi) :
    waterFillDelta wi xi τ =
      Real.log (Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1)) - xi := by
  unfold waterFillDelta
  simp [not_le.mpr hw]

private theorem min_ratio_le_one {wi xi τ : ℝ} (hx0 : 0 ≤ xi) :
    min (τ / wi) (1 - balancePotential xi) ≤ 1 := by
  refine (min_le_right _ _).trans ?_
  linarith [balancePotential_nonneg hx0]

private theorem exp_arg_pos {wi xi τ : ℝ} (hx0 : 0 ≤ xi) :
    0 < Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1) := by
  linarith [one_le_exp_one_sub_mul (min_ratio_le_one (wi := wi) (τ := τ) hx0)]

theorem waterFillDelta_nonneg (wi xi τ : ℝ) :
    0 ≤ waterFillDelta wi xi τ := by
  by_cases hw : wi ≤ 0
  · rw [waterFillDelta_of_nonpos hw]
  · rw [waterFillDelta_of_pos (lt_of_not_ge hw), sub_nonneg]
    have hle : Real.exp xi ≤
        Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1) := by
      rw [← exp_one_sub_one_sub_balancePotential xi]
      have hmul := mul_le_mul_of_nonneg_right
        (min_le_right (τ / wi) (1 - balancePotential xi)) exp_one_sub_one_pos.le
      linarith
    calc xi = Real.log (Real.exp xi) := (Real.log_exp xi).symm
      _ ≤ Real.log (Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1)) :=
          Real.log_le_log (Real.exp_pos xi) hle

theorem add_waterFillDelta_le_one {wi xi τ : ℝ} (hx0 : 0 ≤ xi) (hx1 : xi ≤ 1)
    (hτ : 0 ≤ τ) : xi + waterFillDelta wi xi τ ≤ 1 := by
  by_cases hwp : wi ≤ 0
  · rw [waterFillDelta_of_nonpos hwp, add_zero]
    exact hx1
  · have hpos : 0 < wi := lt_of_not_ge hwp
    rw [waterFillDelta_of_pos hpos, add_sub_cancel]
    have hq0 : 0 ≤ min (τ / wi) (1 - balancePotential xi) := by
      refine le_min (div_nonneg hτ hpos.le) ?_
      linarith [balancePotential_le_one hx1]
    have harg : Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1) ≤
        Real.exp 1 := by
      have hmul := mul_nonneg hq0 exp_one_sub_one_pos.le
      linarith
    calc Real.log (Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1))
        ≤ Real.log (Real.exp 1) := Real.log_le_log (exp_arg_pos hx0) harg
      _ = 1 := Real.log_exp 1

theorem waterFillDelta_zero_of_pos {wi xi : ℝ} (hw : 0 < wi) (hx1 : xi ≤ 1) :
    waterFillDelta wi xi 0 = 1 - xi := by
  rw [waterFillDelta_of_pos hw, zero_div]
  have h1 : 0 ≤ 1 - balancePotential xi := by linarith [balancePotential_le_one hx1]
  rw [min_eq_left h1, zero_mul, sub_zero, Real.log_exp]

theorem waterFillDelta_eq_zero_of_le {wi xi τ : ℝ}
    (hle : wi * (1 - balancePotential xi) ≤ τ) : waterFillDelta wi xi τ = 0 := by
  by_cases hwp : wi ≤ 0
  · exact waterFillDelta_of_nonpos hwp
  · have hpos : 0 < wi := lt_of_not_ge hwp
    rw [waterFillDelta_of_pos hpos]
    have hdiv : 1 - balancePotential xi ≤ τ / wi := by
      rwa [le_div_iff₀ hpos, mul_comm]
    rw [min_eq_right hdiv, log_exp_one_sub_one_sub_balancePotential, sub_self]

theorem waterFillDelta_pos_iff {wi xi τ : ℝ} (hw : 0 ≤ wi) (hτ : 0 ≤ τ) :
    0 < waterFillDelta wi xi τ ↔ τ < wi * (1 - balancePotential xi) := by
  constructor
  · intro hpos
    by_contra hle
    push Not at hle
    linarith [waterFillDelta_eq_zero_of_le hle]
  · intro hlt
    have hwp : 0 < wi := by
      by_contra hle
      push Not at hle
      have h0 : wi = 0 := le_antisymm hle hw
      rw [h0, zero_mul] at hlt
      linarith
    rw [waterFillDelta_of_pos hwp, sub_pos]
    have hdiv : τ / wi < 1 - balancePotential xi := by
      rwa [div_lt_iff₀ hwp, mul_comm]
    rw [min_eq_left hdiv.le]
    have hlt_exp : Real.exp xi < Real.exp 1 - (τ / wi) * (Real.exp 1 - 1) := by
      rw [← exp_one_sub_one_sub_balancePotential xi]
      have hmul := mul_lt_mul_of_pos_right hdiv exp_one_sub_one_pos
      linarith
    calc xi = Real.log (Real.exp xi) := (Real.log_exp xi).symm
      _ < Real.log (Real.exp 1 - (τ / wi) * (Real.exp 1 - 1)) :=
          Real.log_lt_log (Real.exp_pos xi) hlt_exp

theorem marginal_add_waterFillDelta_eq {wi xi τ : ℝ} (hw : 0 ≤ wi) (hx0 : 0 ≤ xi) (hτ : 0 ≤ τ)
    (hpos : 0 < waterFillDelta wi xi τ) :
    wi * (1 - balancePotential (xi + waterFillDelta wi xi τ)) = τ := by
  have hlt : τ < wi * (1 - balancePotential xi) := (waterFillDelta_pos_iff hw hτ).mp hpos
  have hwp : 0 < wi := by
    by_contra hle
    push Not at hle
    have h0 : wi = 0 := le_antisymm hle hw
    rw [h0, zero_mul] at hlt
    linarith
  have hdiv : τ / wi < 1 - balancePotential xi := by rwa [div_lt_iff₀ hwp, mul_comm]
  have hq1 : τ / wi ≤ 1 := by
    refine hdiv.le.trans ?_
    linarith [balancePotential_nonneg hx0]
  rw [waterFillDelta_of_pos hwp, min_eq_left hdiv.le, add_sub_cancel,
    one_sub_balancePotential_log hq1]
  exact mul_div_cancel₀ τ hwp.ne'

theorem marginal_add_waterFillDelta_le {wi xi τ : ℝ} (hw : 0 ≤ wi) (hx0 : 0 ≤ xi) (hτ : 0 ≤ τ) :
    wi * (1 - balancePotential (xi + waterFillDelta wi xi τ)) ≤ τ := by
  by_cases hpos : 0 < waterFillDelta wi xi τ
  · exact (marginal_add_waterFillDelta_eq hw hx0 hτ hpos).le
  · have hzero : waterFillDelta wi xi τ = 0 :=
      le_antisymm (le_of_not_gt hpos) (waterFillDelta_nonneg wi xi τ)
    have hle : wi * (1 - balancePotential xi) ≤ τ := by
      by_contra hlt
      push Not at hlt
      exact hpos ((waterFillDelta_pos_iff hw hτ).mpr hlt)
    simpa only [hzero, add_zero] using hle

theorem waterFillDelta_antitone {wi xi τ₁ τ₂ : ℝ} (hx0 : 0 ≤ xi)
    (hτ : τ₁ ≤ τ₂) : waterFillDelta wi xi τ₂ ≤ waterFillDelta wi xi τ₁ := by
  by_cases hwp : wi ≤ 0
  · simp [waterFillDelta_of_nonpos hwp]
  · have hpos : 0 < wi := lt_of_not_ge hwp
    rw [waterFillDelta_of_pos hpos, waterFillDelta_of_pos hpos]
    have hmin : min (τ₁ / wi) (1 - balancePotential xi) ≤
        min (τ₂ / wi) (1 - balancePotential xi) :=
      min_le_min_right _ (div_le_div_of_nonneg_right hτ hpos.le)
    have harg : Real.exp 1 - min (τ₂ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1) ≤
        Real.exp 1 - min (τ₁ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hmin exp_one_sub_one_pos.le
      linarith
    exact sub_le_sub_right (Real.log_le_log (exp_arg_pos hx0) harg) xi

theorem waterFillDelta_strictAnti_of_lt {wi xi τ₁ τ₂ : ℝ} (hw : 0 ≤ wi) (hx0 : 0 ≤ xi)
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) (hpos : 0 < waterFillDelta wi xi τ₁) :
    waterFillDelta wi xi τ₂ < waterFillDelta wi xi τ₁ := by
  have hlt1 : τ₁ < wi * (1 - balancePotential xi) := (waterFillDelta_pos_iff hw hτ₁).mp hpos
  have hwp : 0 < wi := by
    by_contra hle
    push Not at hle
    have h0 : wi = 0 := le_antisymm hle hw
    rw [h0, zero_mul] at hlt1
    linarith
  rw [waterFillDelta_of_pos hwp, waterFillDelta_of_pos hwp]
  have hdiv1 : τ₁ / wi < 1 - balancePotential xi := by rwa [div_lt_iff₀ hwp, mul_comm]
  have hdiv12 : τ₁ / wi < τ₂ / wi := div_lt_div_of_pos_right hτ hwp
  have hmin : min (τ₁ / wi) (1 - balancePotential xi) <
      min (τ₂ / wi) (1 - balancePotential xi) := by
    rw [min_eq_left hdiv1.le]
    exact lt_min hdiv12 hdiv1
  have harg : Real.exp 1 - min (τ₂ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1) <
      Real.exp 1 - min (τ₁ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1) := by
    have hmul := mul_lt_mul_of_pos_right hmin exp_one_sub_one_pos
    linarith
  exact sub_lt_sub_right (Real.log_lt_log (exp_arg_pos hx0) harg) xi

theorem continuous_waterFillDelta {wi xi : ℝ} (hx0 : 0 ≤ xi) :
    Continuous (waterFillDelta wi xi) := by
  by_cases hwp : wi ≤ 0
  · have heq : waterFillDelta wi xi = fun _ ↦ 0 := funext fun _ ↦ waterFillDelta_of_nonpos hwp
    rw [heq]
    exact continuous_const
  · have hpos : 0 < wi := lt_of_not_ge hwp
    have heq : waterFillDelta wi xi = fun τ ↦
        Real.log (Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1)) - xi :=
      funext fun _ ↦ waterFillDelta_of_pos hpos
    rw [heq]
    have harg_cont : Continuous (fun τ : ℝ ↦
        Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1)) :=
      continuous_const.sub
        (((continuous_id.div_const wi).min continuous_const).mul continuous_const)
    have hlog_cont : Continuous (fun τ : ℝ ↦
        Real.log (Real.exp 1 - min (τ / wi) (1 - balancePotential xi) * (Real.exp 1 - 1))) :=
      harg_cont.log fun τ ↦ (exp_arg_pos (wi := wi) (τ := τ) hx0).ne'
    exact hlog_cont.sub continuous_const

/-- Total water poured across neighborhood `N` at marginal-utility threshold `τ`. -/
noncomputable def waterFillSum {I : Type*} (w x : I → ℝ) (N : Finset I) (τ : ℝ) : ℝ :=
  ∑ i ∈ N, waterFillDelta (w i) (x i) τ

theorem waterFillSum_nonneg {I : Type*} (w x : I → ℝ) (N : Finset I) (τ : ℝ) :
    0 ≤ waterFillSum w x N τ :=
  Finset.sum_nonneg fun i _ ↦ waterFillDelta_nonneg (w i) (x i) τ

theorem waterFillSum_antitone {I : Type*} {w x : I → ℝ} {N : Finset I}
    (hx0 : ∀ i, 0 ≤ x i) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    waterFillSum w x N τ₂ ≤ waterFillSum w x N τ₁ :=
  Finset.sum_le_sum fun i _ ↦ waterFillDelta_antitone (hx0 i) hτ

theorem waterFillSum_strictAnti_of_pos {I : Type*} {w x : I → ℝ} {N : Finset I}
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂)
    (hpos : 0 < waterFillSum w x N τ₁) :
    waterFillSum w x N τ₂ < waterFillSum w x N τ₁ := by
  have hex : ∃ i ∈ N, 0 < waterFillDelta (w i) (x i) τ₁ := by
    by_contra hall
    push Not at hall
    have hzero : waterFillSum w x N τ₁ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact le_antisymm (hall i hi) (waterFillDelta_nonneg (w i) (x i) τ₁)
    linarith
  rcases hex with ⟨i₀, hi₀, hpos₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ waterFillDelta_antitone (hx0 i) hτ.le)
    ⟨i₀, hi₀, waterFillDelta_strictAnti_of_lt (hw i₀) (hx0 i₀) hτ₁ hτ hpos₀⟩

theorem continuous_waterFillSum {I : Type*} {w x : I → ℝ} {N : Finset I}
    (hx0 : ∀ i, 0 ≤ x i) : Continuous (waterFillSum w x N) := by
  classical
  unfold waterFillSum
  induction N using Finset.induction_on with
  | empty =>
      simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  | insert a s ha ih =>
      have hfn : (fun τ : ℝ ↦ ∑ i ∈ insert a s, waterFillDelta (w i) (x i) τ) =
          fun τ ↦ waterFillDelta (w a) (x a) τ + ∑ i ∈ s, waterFillDelta (w i) (x i) τ := by
        funext τ
        exact Finset.sum_insert ha
      rw [hfn]
      exact (continuous_waterFillDelta (hx0 a)).add ih

theorem waterFillSum_eq_zero_of_ge_sum {I : Type*} {w x : I → ℝ} {N : Finset I}
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) {τ : ℝ} (hτ : ∑ i ∈ N, w i ≤ τ) :
    waterFillSum w x N τ = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ waterFillDelta_eq_zero_of_le ?_
  have h1 : 1 - balancePotential (x i) ≤ 1 := by linarith [balancePotential_nonneg (hx0 i)]
  have h2 : w i * (1 - balancePotential (x i)) ≤ w i := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (hw i)
  have h3 : w i ≤ ∑ j ∈ N, w j := Finset.single_le_sum (fun j _ ↦ hw j) hi
  linarith

/-- Existence of a unique water-filling threshold `τ ≥ 0` achieving total allocation `1` whenever
the total available positive-weight capacity across `N` is at least `1`. -/
theorem exists_waterFillSum_eq_one {I : Type*} {w x : I → ℝ} {N : Finset I}
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) (h1 : 1 ≤ waterFillSum w x N 0) :
    ∃ τ : ℝ, 0 ≤ τ ∧ waterFillSum w x N τ = 1 := by
  set τMax := ∑ i ∈ N, w i
  have hτMax_nonneg : 0 ≤ τMax := Finset.sum_nonneg fun i _ ↦ hw i
  have hcont : ContinuousOn (waterFillSum w x N) (Set.Icc 0 τMax) :=
    (continuous_waterFillSum hx0).continuousOn
  have hzero : waterFillSum w x N τMax = 0 :=
    waterFillSum_eq_zero_of_ge_sum hw hx0 le_rfl
  have hmem : (1 : ℝ) ∈ Set.Icc (waterFillSum w x N τMax) (waterFillSum w x N 0) := by
    rw [hzero]
    exact ⟨zero_le_one, h1⟩
  rcases intermediate_value_Icc' hτMax_nonneg hcont hmem with ⟨τ, hτIcc, hτeq⟩
  exact ⟨τ, hτIcc.1, hτeq⟩

/-- Uniqueness of the water-filling threshold achieving total allocation `1`. -/
theorem waterFillSum_eq_one_unique {I : Type*} {w x : I → ℝ} {N : Finset I}
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (heq₁ : waterFillSum w x N τ₁ = 1) (heq₂ : waterFillSum w x N τ₂ = 1) :
    τ₁ = τ₂ := by
  rcases lt_trichotomy τ₁ τ₂ with hlt | heq | hgt
  · have := waterFillSum_strictAnti_of_pos hw hx0 hτ₁ hlt (by linarith)
    linarith
  · exact heq
  · have := waterFillSum_strictAnti_of_pos hw hx0 hτ₂ hgt (by linarith)
    linarith

/-- Equilibrium marginal-utility threshold `τ* ≥ 0` for one round of `BALANCE`: equals the unique
`τ ≥ 0` with `waterFillSum w x N τ = 1` when one exists, and `0` otherwise. -/
noncomputable def balanceThreshold {I : Type*} (w x : I → ℝ) (N : Finset I) : ℝ := by
  classical
  exact if h : ∃ τ : ℝ, 0 ≤ τ ∧ waterFillSum w x N τ = 1 then Classical.choose h else 0

theorem balanceThreshold_nonneg {I : Type*} (w x : I → ℝ) (N : Finset I) :
    0 ≤ balanceThreshold w x N := by
  classical
  unfold balanceThreshold
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact le_rfl

theorem waterFillSum_balanceThreshold_le_one {I : Type*} {w x : I → ℝ} {N : Finset I}
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) :
    waterFillSum w x N (balanceThreshold w x N) ≤ 1 := by
  classical
  unfold balanceThreshold
  split_ifs with h
  · exact (Classical.choose_spec h).2.le
  · by_contra hgt
    push Not at hgt
    exact h (exists_waterFillSum_eq_one hw hx0 hgt.le)

theorem balanceThreshold_eq_zero_or_sum_eq_one {I : Type*} {w x : I → ℝ} {N : Finset I} :
    waterFillSum w x N (balanceThreshold w x N) = 1 ∨ balanceThreshold w x N = 0 := by
  classical
  unfold balanceThreshold
  split_ifs with h
  · exact Or.inl (Classical.choose_spec h).2
  · exact Or.inr rfl

/-- Single-round fractional allocation produced by `BALANCE` (`main.tex:540-544`) for an arriving
online vertex with neighborhood `N`, offline weights `w`, and prior fractional degrees `x`. -/
noncomputable def balanceStep {I : Type*} [DecidableEq I] (w x : I → ℝ) (N : Finset I)
    (i : I) : ℝ :=
  if i ∈ N then waterFillDelta (w i) (x i) (balanceThreshold w x N) else 0

theorem balanceStep_nonneg {I : Type*} [DecidableEq I] (w x : I → ℝ) (N : Finset I) (i : I) :
    0 ≤ balanceStep w x N i := by
  unfold balanceStep
  split_ifs
  · exact waterFillDelta_nonneg (w i) (x i) (balanceThreshold w x N)
  · exact le_rfl

theorem balanceStep_eq_zero_of_notMem {I : Type*} [DecidableEq I] (w x : I → ℝ) (N : Finset I)
    {i : I} (hi : i ∉ N) : balanceStep w x N i = 0 := by
  unfold balanceStep
  simp [hi]

theorem add_balanceStep_le_one {I : Type*} [DecidableEq I] {w x : I → ℝ} {N : Finset I}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i : I) :
    x i + balanceStep w x N i ≤ 1 := by
  unfold balanceStep
  split_ifs
  · exact add_waterFillDelta_le_one (hx0 i) (hx1 i) (balanceThreshold_nonneg w x N)
  · simpa only [add_zero] using hx1 i

theorem sum_balanceStep_eq_waterFillSum {I : Type*} [Fintype I] [DecidableEq I]
    (w x : I → ℝ) (N : Finset I) :
    ∑ i : I, balanceStep w x N i = waterFillSum w x N (balanceThreshold w x N) := by
  unfold balanceStep waterFillSum
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem sum_balanceStep_le_one {I : Type*} [Fintype I] [DecidableEq I]
    {w x : I → ℝ} {N : Finset I} (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) :
    ∑ i : I, balanceStep w x N i ≤ 1 := by
  rw [sum_balanceStep_eq_waterFillSum]
  exact waterFillSum_balanceThreshold_le_one hw hx0

theorem balanceStep_marginal_le_threshold {I : Type*} [DecidableEq I] {w x : I → ℝ}
    {N : Finset I} (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) {i : I} (hi : i ∈ N) :
    w i * (1 - balancePotential (x i + balanceStep w x N i)) ≤ balanceThreshold w x N := by
  unfold balanceStep
  simp only [hi, ↓reduceIte]
  exact marginal_add_waterFillDelta_le (hw i) (hx0 i) (balanceThreshold_nonneg w x N)

theorem balanceStep_marginal_eq_threshold_of_pos {I : Type*} [DecidableEq I] {w x : I → ℝ}
    {N : Finset I} (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) {i : I}
    (hpos : 0 < balanceStep w x N i) :
    w i * (1 - balancePotential (x i + balanceStep w x N i)) = balanceThreshold w x N := by
  have hi : i ∈ N := by
    by_contra hnot
    linarith [balanceStep_eq_zero_of_notMem w x N hnot]
  unfold balanceStep at hpos ⊢
  simp only [hi, ↓reduceIte] at hpos ⊢
  exact marginal_add_waterFillDelta_eq (hw i) (hx0 i) (balanceThreshold_nonneg w x N) hpos

/-- Argmax optimality of `balanceStep` (`main.tex:542,585`): every offline vertex `i` receiving
positive allocation maximizes `w_j · (1 - g(x_j + x_{j, t}))` over all neighbors `j ∈ N`. -/
theorem balanceStep_argmax {I : Type*} [DecidableEq I] {w x : I → ℝ} {N : Finset I}
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) {i : I} (hpos : 0 < balanceStep w x N i)
    {j : I} (hj : j ∈ N) :
    w j * (1 - balancePotential (x j + balanceStep w x N j)) ≤
      w i * (1 - balancePotential (x i + balanceStep w x N i)) := by
  rw [balanceStep_marginal_eq_threshold_of_pos hw hx0 hpos]
  exact balanceStep_marginal_le_threshold hw hx0 hj

/-- Monotonicity of the active argmax set `A(τ) := {i ∈ N | τ ≤ w_i · (1 - g(x_i))}` as the
water-filling threshold `τ` decreases (`main.tex:542-543`). -/
theorem activeSet_antitone {I : Type*} (w x : I → ℝ) (N : Finset I) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) :
    N.filter (fun i ↦ τ₂ ≤ w i * (1 - balancePotential (x i))) ⊆
      N.filter (fun i ↦ τ₁ ≤ w i * (1 - balancePotential (x i))) := by
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hτ.trans hi.2⟩

/-- Stopping condition for `balanceStep` under strictly positive weights (`main.tex:544`): either
the online vertex is fully allocated (`∑_i x_{i, t} = 1`), or every neighbor reaches load `1`. -/
theorem balanceStep_stopping_of_pos_weights {I : Type*} [Fintype I] [DecidableEq I]
    {w x : I → ℝ} {N : Finset I} (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hwpos : ∀ i ∈ N, 0 < w i) :
    (∑ i : I, balanceStep w x N i = 1) ∨ ∀ i ∈ N, x i + balanceStep w x N i = 1 := by
  rw [sum_balanceStep_eq_waterFillSum]
  rcases balanceThreshold_eq_zero_or_sum_eq_one (w := w) (x := x) (N := N) with hsum | hzero
  · exact Or.inl hsum
  · right
    intro i hi
    have hle := balanceStep_marginal_le_threshold hw hx0 hi
    rw [hzero] at hle
    have hstep_le : x i + balanceStep w x N i ≤ 1 := add_balanceStep_le_one (N := N) hx0 hx1 i
    have hge : 0 ≤ 1 - balancePotential (x i + balanceStep w x N i) := by
      linarith [balancePotential_le_one hstep_le]
    have hle0 : 1 - balancePotential (x i + balanceStep w x N i) ≤ 0 :=
      nonpos_of_mul_nonpos_right hle (hwpos i hi)
    have hpot : balancePotential (x i + balanceStep w x N i) = balancePotential 1 := by
      rw [balancePotential_one]
      linarith
    exact balancePotential_strictMono.injective hpot

/-- Unweighted `BALANCE` coincides with the `WATER LEVEL` (`water-filling`) rule (`main.tex:546`):
when all offline weights equal `1`, there is a uniform water level `u* ∈ [0, 1]` such that every
neighbor `i ∈ N` ends the round at fractional degree `max (x i) u*`. -/
theorem balanceStep_unweighted_waterLevel {I : Type*} [DecidableEq I]
    {x : I → ℝ} {N : Finset I} (hx0 : ∀ i, 0 ≤ x i) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      ∀ i ∈ N, x i + balanceStep (fun _ ↦ 1) x N i = max (x i) u := by
  set τ := balanceThreshold (fun _ ↦ 1) x N
  have hτ0 : 0 ≤ τ := balanceThreshold_nonneg _ _ _
  have hτ1 : τ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsum0 : waterFillSum (fun _ ↦ 1) x N τ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ waterFillDelta_eq_zero_of_le ?_
      have h1 : 1 - balancePotential (x i) ≤ 1 := by linarith [balancePotential_nonneg (hx0 i)]
      linarith
    rcases balanceThreshold_eq_zero_or_sum_eq_one
      (w := fun _ : I ↦ (1 : ℝ)) (x := x) (N := N) with h1 | h0
    · change waterFillSum (fun _ ↦ 1) x N τ = 1 at h1
      linarith
    · change τ = 0 at h0
      linarith
  set u := Real.log (Real.exp 1 - τ * (Real.exp 1 - 1))
  have harg_ge_one : 1 ≤ Real.exp 1 - τ * (Real.exp 1 - 1) := one_le_exp_one_sub_mul hτ1
  have harg_le_e : Real.exp 1 - τ * (Real.exp 1 - 1) ≤ Real.exp 1 := by
    have := mul_nonneg hτ0 exp_one_sub_one_pos.le
    linarith
  have hu0 : 0 ≤ u := by
    simpa only [Real.log_one] using Real.log_le_log zero_lt_one harg_ge_one
  have hu1 : u ≤ 1 := by
    simpa only [Real.log_exp] using Real.log_le_log (by linarith) harg_le_e
  refine ⟨u, hu0, hu1, fun i hi ↦ ?_⟩
  unfold balanceStep
  simp only [hi, ↓reduceIte]
  rw [waterFillDelta_of_pos zero_lt_one, div_one, add_sub_cancel]
  have hgu : 1 - balancePotential u = τ := one_sub_balancePotential_log hτ1
  by_cases hle : x i ≤ u
  · have hmin : min τ (1 - balancePotential (x i)) = τ := by
      rw [min_eq_left]
      have := balancePotential_mono hle
      linarith
    rw [hmin, max_eq_right hle]
  · push Not at hle
    have hmin : min τ (1 - balancePotential (x i)) = 1 - balancePotential (x i) := by
      rw [min_eq_right]
      have := balancePotential_mono hle.le
      linarith
    rw [hmin, log_exp_one_sub_one_sub_balancePotential, max_eq_left hle.le]

/-! ### Sequential causal execution of `BALANCE` -/

/-- Cumulative offline fractional degrees after processing the first `k` online arrivals. -/
noncomputable def balanceState {I : Type*} [DecidableEq I] (w : I → ℝ) :
    (k : ℕ) → (Fin k → Finset I) → (I → ℝ)
  | 0, _ => fun _ ↦ 0
  | k + 1, hist =>
      let prev := balanceState w k (fun s ↦ hist s.castSucc)
      fun i ↦ prev i + balanceStep w prev (hist (Fin.last k)) i

/-- Fractional allocation chosen by `BALANCE` at arrival `t` given revealed prefix
`hist : Fin (t + 1) → Finset I`. -/
noncomputable def balanceStepAt {I : Type*} [DecidableEq I] (w : I → ℝ) (t : ℕ)
    (hist : Fin (t + 1) → Finset I) : I → ℝ :=
  balanceStep w (balanceState w t (fun s ↦ hist s.castSucc)) (hist (Fin.last t))

theorem balanceState_bounds {I : Type*} [DecidableEq I] (w : I → ℝ) :
    ∀ (k : ℕ) (hist : Fin k → Finset I) (i : I),
      0 ≤ balanceState w k hist i ∧ balanceState w k hist i ≤ 1
  | 0, _, _ => ⟨le_rfl, zero_le_one⟩
  | k + 1, hist, i => by
      have ih := balanceState_bounds w k (fun s ↦ hist s.castSucc)
      have hx0 : ∀ j, 0 ≤ balanceState w k (fun s ↦ hist s.castSucc) j := fun j ↦ (ih j).1
      have hx1 : ∀ j, balanceState w k (fun s ↦ hist s.castSucc) j ≤ 1 := fun j ↦ (ih j).2
      change 0 ≤ balanceState w k (fun s ↦ hist s.castSucc) i +
          balanceStep w (balanceState w k (fun s ↦ hist s.castSucc)) (hist (Fin.last k)) i ∧
        balanceState w k (fun s ↦ hist s.castSucc) i +
          balanceStep w (balanceState w k (fun s ↦ hist s.castSucc)) (hist (Fin.last k)) i ≤ 1
      exact ⟨add_nonneg (hx0 i) (balanceStep_nonneg _ _ _ i),
        add_balanceStep_le_one hx0 hx1 i⟩

/-- Full fractional allocation matrix `x_{i, t}` produced by `BALANCE` on an arrival sequence
`neighbors : Fin T → Finset I`. -/
noncomputable def balanceAlloc {I : Type*} [DecidableEq I] {T : ℕ} (w : I → ℝ)
    (neighbors : Fin T → Finset I) (i : I) (t : Fin T) : ℝ :=
  balanceStepAt w t.val (fun s ↦ neighbors ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩) i

private def prefixNeighbors {I : Type*} {T : ℕ} (neighbors : Fin T → Finset I)
    {k : ℕ} (hk : k ≤ T) : Fin k → Finset I :=
  fun s ↦ neighbors ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩

private theorem balanceState_eq_sum_filter_lt {I : Type*} [DecidableEq I] {T : ℕ}
    (w : I → ℝ) (neighbors : Fin T → Finset I) :
    ∀ (k : ℕ) (hk : k ≤ T) (i : I),
      balanceState w k (prefixNeighbors neighbors hk) i =
        ∑ t : Fin T with t.val < k, balanceAlloc w neighbors i t
  | 0, _, i => by
      simp [balanceState]
  | k + 1, hk, i => by
      have hk' : k ≤ T := Nat.le_of_succ_le hk
      have ih := balanceState_eq_sum_filter_lt w neighbors k hk' i
      have hpref : (fun s : Fin k ↦ prefixNeighbors neighbors hk s.castSucc) =
          prefixNeighbors neighbors hk' := by
        funext s
        rfl
      have hstep : balanceStep w (balanceState w k (prefixNeighbors neighbors hk'))
          (prefixNeighbors neighbors hk (Fin.last k)) i =
          balanceAlloc w neighbors i ⟨k, hk⟩ := by
        rfl
      have hfilter : (Finset.univ.filter fun t : Fin T ↦ t.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin T ↦ t.val < k) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T ↦ t.val < k) := by
        simp
      change balanceState w k (fun s ↦ prefixNeighbors neighbors hk s.castSucc) i +
          balanceStep w (balanceState w k (fun s ↦ prefixNeighbors neighbors hk s.castSucc))
            (prefixNeighbors neighbors hk (Fin.last k)) i = _
      rw [hpref, ih, hstep, hfilter, Finset.sum_insert hnotmem, add_comm]

theorem balanceState_total_eq_sum {I : Type*} [DecidableEq I] {T : ℕ}
    (w : I → ℝ) (neighbors : Fin T → Finset I) (i : I) :
    balanceState w T neighbors i = ∑ t : Fin T, balanceAlloc w neighbors i t := by
  have h := balanceState_eq_sum_filter_lt w neighbors T le_rfl i
  have heq : prefixNeighbors neighbors le_rfl = neighbors := by
    funext s
    rfl
  rw [heq] at h
  rw [h]
  congr 1
  ext t
  simp

/-- The `BALANCE` fractional allocation is primal feasible on every vertex-weighted instance
with nonnegative weights. -/
theorem balanceAlloc_isPrimalFeasible {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) :
    G.IsPrimalFeasible (balanceAlloc G.weight G.neighbors) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i t
    unfold balanceAlloc balanceStepAt
    exact balanceStep_nonneg _ _ _ i
  · intro i t hi
    unfold balanceAlloc balanceStepAt
    exact balanceStep_eq_zero_of_notMem _ _ _ hi
  · intro i
    rw [← balanceState_total_eq_sum G.weight G.neighbors i]
    exact (balanceState_bounds G.weight T G.neighbors i).2
  · intro t
    unfold balanceAlloc balanceStepAt
    exact sum_balanceStep_le_one hw (fun j ↦ (balanceState_bounds G.weight t.val _ j).1)

/-- The `BALANCE` algorithm packaged as a genuine causal `OnlineAlgorithm` (`main.tex:539-545`). -/
noncomputable def balanceAlgorithm (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) : OnlineAlgorithm I T w where
  step t hist := balanceStepAt w t.val hist
  feasible neighbors := balanceAlloc_isPrimalFeasible ⟨w, neighbors⟩ hw

theorem balanceAlgorithm_run {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (neighbors : Fin T → Finset I) :
    (balanceAlgorithm I T w hw).run neighbors = balanceAlloc w neighbors := by
  funext i t
  rw [OnlineAlgorithm.run_apply]
  rfl

/-! ### Dual fitting and Lemmas A.1–A.2, Theorem A.3 (`main.tex:549-602`) -/

/-- Offline fractional degree `x_i := ∑_{t' < t} x_{i, t'}` before arrival `t` (`main.tex:541`). -/
noncomputable def loadBefore {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T)
    (t : Fin T) (i : I) : ℝ :=
  ∑ s : Fin T with s < t, balanceAlloc G.weight G.neighbors i s

/-- Offline fractional degree `∑_{t' ≤ t} x_{i, t'}` immediately after arrival `t`
(`main.tex:553`). -/
noncomputable def loadAfter {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T)
    (t : Fin T) (i : I) : ℝ :=
  ∑ s : Fin T with s ≤ t, balanceAlloc G.weight G.neighbors i s

private theorem loadBefore_eq_balanceState {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) (i : I) :
    loadBefore G t i = balanceState G.weight t.val (prefixNeighbors G.neighbors t.isLt.le) i := by
  unfold loadBefore
  rw [balanceState_eq_sum_filter_lt G.weight G.neighbors t.val t.isLt.le i]
  congr 1

theorem loadAfter_eq_add {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) (i : I) :
    loadAfter G t i = loadBefore G t i + balanceAlloc G.weight G.neighbors i t := by
  unfold loadAfter loadBefore
  have hfilter : (Finset.univ.filter fun s : Fin T ↦ s ≤ t) =
      insert t (Finset.univ.filter fun s : Fin T ↦ s < t) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnotmem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s < t) := by simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

private theorem loadAfter_eq_balanceState {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) (i : I) :
    loadAfter G t i =
      balanceState G.weight (t.val + 1) (prefixNeighbors G.neighbors t.isLt) i := by
  unfold loadAfter
  rw [balanceState_eq_sum_filter_lt G.weight G.neighbors (t.val + 1) t.isLt i]
  congr 1

theorem loadBefore_bounds {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) (i : I) :
    0 ≤ loadBefore G t i ∧ loadBefore G t i ≤ 1 := by
  rw [loadBefore_eq_balanceState]
  exact balanceState_bounds G.weight t.val _ i

/-- Before the very first online arrival (`t = 0`), every offline vertex has zero load. -/
theorem loadBefore_zero {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I (T + 1)) (i : I) : loadBefore G 0 i = 0 := by
  rw [loadBefore_eq_balanceState]
  rfl

theorem loadAfter_bounds {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) (i : I) :
    0 ≤ loadAfter G t i ∧ loadAfter G t i ≤ 1 := by
  rw [loadAfter_eq_balanceState]
  exact balanceState_bounds G.weight (t.val + 1) _ i

theorem balanceAlloc_eq_balanceStep {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) (i : I) :
    balanceAlloc G.weight G.neighbors i t =
      balanceStep G.weight (loadBefore G t) (G.neighbors t) i := by
  have hstate : loadBefore G t =
      balanceState G.weight t.val (prefixNeighbors G.neighbors t.isLt.le) :=
    funext fun j ↦ loadBefore_eq_balanceState G t j
  rw [hstate]
  rfl

/-- Dual variable `y_i := w_i · g(∑_{t'} x_{i, t'})` (`main.tex:552`). -/
noncomputable def balanceDualY {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (i : I) : ℝ :=
  G.weight i * balancePotential (∑ t : Fin T, balanceAlloc G.weight G.neighbors i t)

/-- Dual variable `z_t := max_{i ∈ N(t)} w_i · (1 - g(∑_{t' ≤ t} x_{i, t'}))` (`main.tex:553`),
with empty maximum defaulting to `0`. -/
noncomputable def balanceDualZ {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) : ℝ :=
  if h : (G.neighbors t).Nonempty then
    (G.neighbors t).sup' h fun i ↦ G.weight i * (1 - balancePotential (loadAfter G t i))
  else 0

theorem balanceDualZ_nonneg {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T) :
    0 ≤ balanceDualZ G t := by
  unfold balanceDualZ
  split_ifs with h
  · rcases h with ⟨i₀, hi₀⟩
    refine le_trans ?_ (Finset.le_sup' (fun i ↦
      G.weight i * (1 - balancePotential (loadAfter G t i))) hi₀)
    refine mul_nonneg (hw i₀) ?_
    linarith [balancePotential_le_one (loadAfter_bounds G t i₀).2]
  · exact le_rfl

theorem le_balanceDualZ_of_mem {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) {t : Fin T} {i : I} (hi : i ∈ G.neighbors t) :
    G.weight i * (1 - balancePotential (loadAfter G t i)) ≤ balanceDualZ G t := by
  unfold balanceDualZ
  have hne : (G.neighbors t).Nonempty := ⟨i, hi⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ G.weight j * (1 - balancePotential (loadAfter G t j))) hi

/-- The fitted online dual `z_t` equals the exact water-filling threshold `τ*` at round `t`. -/
theorem balanceDualZ_eq_balanceThreshold {I : Type*} [Finite I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T) :
    balanceDualZ G t = balanceThreshold G.weight (loadBefore G t) (G.neighbors t) := by
  let _ : Fintype I := Fintype.ofFinite I
  have hx0 : ∀ i, 0 ≤ loadBefore G t i := fun i ↦ (loadBefore_bounds G t i).1
  have hle : balanceDualZ G t ≤ balanceThreshold G.weight (loadBefore G t) (G.neighbors t) := by
    unfold balanceDualZ
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun i hi ↦ ?_
      rw [loadAfter_eq_add, balanceAlloc_eq_balanceStep]
      exact balanceStep_marginal_le_threshold hw hx0 hi
    · exact balanceThreshold_nonneg _ _ _
  have hge : balanceThreshold G.weight (loadBefore G t) (G.neighbors t) ≤ balanceDualZ G t := by
    rcases balanceThreshold_eq_zero_or_sum_eq_one
      (w := G.weight) (x := loadBefore G t) (N := G.neighbors t) with hsum | hzero
    · have hex : ∃ i ∈ G.neighbors t,
          0 < balanceStep G.weight (loadBefore G t) (G.neighbors t) i := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : I, balanceStep G.weight (loadBefore G t) (G.neighbors t) i = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i ∈ G.neighbors t
          · exact le_antisymm (hall i hi) (balanceStep_nonneg _ _ _ i)
          · exact balanceStep_eq_zero_of_notMem _ _ _ hi
        rw [sum_balanceStep_eq_waterFillSum] at h0
        linarith
      rcases hex with ⟨i₀, hi₀, hpos₀⟩
      have heq := balanceStep_marginal_eq_threshold_of_pos hw hx0 hpos₀
      rw [← heq]
      have hmem := le_balanceDualZ_of_mem G hi₀
      rwa [loadAfter_eq_add, balanceAlloc_eq_balanceStep] at hmem
    · rw [hzero]
      exact balanceDualZ_nonneg G hw t
  exact le_antisymm hle hge

/-- **Lemma A.1** (`\label{WF:dual-feasible}`, `main.tex:557-568`): the dual-fitting vectors
`(y, z)` constructed for `BALANCE` are dual feasible for LP `(D)`. -/
theorem balance_dual_feasible {I : Type*} [Finite I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) :
    G.IsDualFeasible (balanceDualY G) (balanceDualZ G) := by
  let _ : Fintype I := Fintype.ofFinite I
  have hfeas := balanceAlloc_isPrimalFeasible G hw
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold balanceDualY
    refine mul_nonneg (hw i) (balancePotential_nonneg ?_)
    exact Finset.sum_nonneg fun t _ ↦ hfeas.nonneg i t
  · intro t
    exact balanceDualZ_nonneg G hw t
  · intro i t hi
    have hsum_le : loadAfter G t i ≤ ∑ s : Fin T, balanceAlloc G.weight G.neighbors i s := by
      unfold loadAfter
      exact Finset.sum_le_univ_sum_of_nonneg fun s ↦ hfeas.nonneg i s
    have hy : G.weight i * balancePotential (loadAfter G t i) ≤ balanceDualY G i := by
      unfold balanceDualY
      exact mul_le_mul_of_nonneg_left (balancePotential_mono hsum_le) (hw i)
    have hz : G.weight i * (1 - balancePotential (loadAfter G t i)) ≤ balanceDualZ G t :=
      le_balanceDualZ_of_mem G hi
    linarith

/-- Consequence of **Lemma A.1** (`\label{WF:dual-feasible}`, `main.tex:559`): the dual cost
upper bounds the fractional LP optimum `OPT_LP`. -/
theorem balance_dual_ge_optFractional {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) :
    G.optFractional ≤ BipartiteInstance.dualObj (balanceDualY G) (balanceDualZ G) :=
  G.optFractional_le_dualObj (balance_dual_feasible G hw)

/-- Consequence of **Lemma A.1** (`\label{WF:dual-feasible}`, `main.tex:559`):
`∑_i y_i + ∑_t z_t ≥ OPT`, where `OPT` is the maximum weight of an integral vertex-weighted
matching. -/
theorem balance_dual_ge_optMatching {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) :
    G.optMatching ≤ BipartiteInstance.dualObj (balanceDualY G) (balanceDualZ G) :=
  G.optMatching_le_dualObj (balance_dual_feasible G hw)

/-- Per-round primal gain `ΔP_t := ∑_i w_i · x_{i, t}` (`main.tex:572`). -/
noncomputable def deltaPrimal {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) : ℝ :=
  ∑ i : I, G.weight i * balanceAlloc G.weight G.neighbors i t

theorem deltaPrimal_eq_sum {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) :
    deltaPrimal G t = ∑ i : I, G.weight i * balanceAlloc G.weight G.neighbors i t := by
  rfl

/-- Per-round dual cost increase
`ΔD_t := z_t + ∑_i (w_i · g(x_i + x_{i, t}) - w_i · g(x_i))` (`main.tex:572`). -/
noncomputable def deltaDual {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (t : Fin T) : ℝ :=
  balanceDualZ G t +
    ∑ i : I, (G.weight i * balancePotential (loadAfter G t i) -
      G.weight i * balancePotential (loadBefore G t i))

theorem deltaDual_nonneg {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T) :
    0 ≤ deltaDual G t := by
  have hfeas := balanceAlloc_isPrimalFeasible G hw
  unfold deltaDual
  refine add_nonneg (balanceDualZ_nonneg G hw t) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [loadAfter_eq_add, sub_nonneg]
  exact mul_le_mul_of_nonneg_left
    (balancePotential_mono (le_add_of_nonneg_right (hfeas.nonneg i t))) (hw i)

/-- Whenever `BALANCE` collects strictly positive primal value at round `t`, its dual increment
`ΔD_t` is also strictly positive. -/
theorem deltaDual_pos_of_deltaPrimal_pos {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T)
    (hP : 0 < deltaPrimal G t) : 0 < deltaDual G t := by
  have hfeas := balanceAlloc_isPrimalFeasible G hw
  have hex : ∃ i : I, 0 < G.weight i * balanceAlloc G.weight G.neighbors i t := by
    by_contra hall
    push Not at hall
    have h0 : deltaPrimal G t = 0 := by
      unfold deltaPrimal
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact le_antisymm (hall i) (mul_nonneg (hw i) (hfeas.nonneg i t))
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  have hw₀ : 0 < G.weight i₀ := by
    by_contra hle
    push Not at hle
    have h0 : G.weight i₀ = 0 := le_antisymm hle (hw i₀)
    rw [h0, zero_mul] at hi₀
    exact lt_irrefl 0 hi₀
  have hx₀ : 0 < balanceAlloc G.weight G.neighbors i₀ t := by
    by_contra hle
    push Not at hle
    have h0 : balanceAlloc G.weight G.neighbors i₀ t = 0 := le_antisymm hle (hfeas.nonneg i₀ t)
    rw [h0, mul_zero] at hi₀
    exact lt_irrefl 0 hi₀
  have hterm_nonneg : ∀ i : I,
      0 ≤ G.weight i * balancePotential (loadAfter G t i) -
        G.weight i * balancePotential (loadBefore G t i) := by
    intro i
    rw [loadAfter_eq_add, sub_nonneg]
    exact mul_le_mul_of_nonneg_left
      (balancePotential_mono (le_add_of_nonneg_right (hfeas.nonneg i t))) (hw i)
  have hterm_pos :
      0 < G.weight i₀ * balancePotential (loadAfter G t i₀) -
        G.weight i₀ * balancePotential (loadBefore G t i₀) := by
    rw [loadAfter_eq_add, sub_pos]
    exact mul_lt_mul_of_pos_left
      (balancePotential_strictMono (lt_add_of_pos_right _ hx₀)) hw₀
  have hsum_pos : 0 < ∑ i : I,
      (G.weight i * balancePotential (loadAfter G t i) -
        G.weight i * balancePotential (loadBefore G t i)) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀))
  unfold deltaDual
  linarith [balanceDualZ_nonneg G hw t]

/-- Key identity in **Lemma A.2** (`main.tex:579-581`):
`z_t = ∑_i x_{i, t} · w_i · (1 - g(x_i + x_{i, t}))`. -/
private theorem balanceDualZ_eq_sum_marginal {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T) :
    balanceDualZ G t =
      ∑ i : I, balanceAlloc G.weight G.neighbors i t *
        (G.weight i * (1 - balancePotential (loadAfter G t i))) := by
  have hx0 : ∀ i, 0 ≤ loadBefore G t i := fun i ↦ (loadBefore_bounds G t i).1
  rw [balanceDualZ_eq_balanceThreshold G hw t]
  have hstep1 : balanceThreshold G.weight (loadBefore G t) (G.neighbors t) =
      ∑ i : I, balanceAlloc G.weight G.neighbors i t *
        balanceThreshold G.weight (loadBefore G t) (G.neighbors t) := by
    rw [← Finset.sum_mul]
    simp_rw [balanceAlloc_eq_balanceStep, sum_balanceStep_eq_waterFillSum]
    rcases balanceThreshold_eq_zero_or_sum_eq_one
      (w := G.weight) (x := loadBefore G t) (N := G.neighbors t) with hsum | hzero
    · rw [hsum, one_mul]
    · rw [hzero, mul_zero]
  rw [hstep1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpos : 0 < balanceAlloc G.weight G.neighbors i t
  · rw [balanceAlloc_eq_balanceStep] at hpos
    have hm := balanceStep_marginal_eq_threshold_of_pos hw hx0 hpos
    rw [loadAfter_eq_add, balanceAlloc_eq_balanceStep, hm]
  · have hfeas := balanceAlloc_isPrimalFeasible G hw
    have hzero : balanceAlloc G.weight G.neighbors i t = 0 :=
      le_antisymm (le_of_not_gt hpos) (hfeas.nonneg i t)
    rw [hzero, zero_mul, zero_mul]

/-- Core inequality of **Lemma A.2** (`\label{WF:PD}`, `main.tex:576-584`):
`ΔD_t ≤ ΔP_t · (e / (e - 1))`. -/
theorem balance_deltaDual_le {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T) :
    deltaDual G t ≤ deltaPrimal G t * (Real.exp 1 / (Real.exp 1 - 1)) := by
  have hden : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
  have h1 : ∑ i : I, (G.weight i * balancePotential (loadAfter G t i) -
      G.weight i * balancePotential (loadBefore G t i)) ≤
      ∑ i : I, G.weight i * balanceAlloc G.weight G.neighbors i t *
        (balancePotential (loadAfter G t i) + 1 / (Real.exp 1 - 1)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinc := balancePotential_sub_le (loadBefore G t i) (balanceAlloc G.weight G.neighbors i t)
    rw [← loadAfter_eq_add G t i] at hinc
    have hmul := mul_le_mul_of_nonneg_left hinc (hw i)
    linarith
  have h2 : balanceDualZ G t =
      ∑ i : I, G.weight i * balanceAlloc G.weight G.neighbors i t *
        (1 - balancePotential (loadAfter G t i)) := by
    rw [balanceDualZ_eq_sum_marginal G hw t]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfactor : (1 : ℝ) + 1 / (Real.exp 1 - 1) = Real.exp 1 / (Real.exp 1 - 1) := by
    field_simp
    ring
  calc deltaDual G t
      = (∑ i : I, (G.weight i * balancePotential (loadAfter G t i) -
            G.weight i * balancePotential (loadBefore G t i))) + balanceDualZ G t := by
          unfold deltaDual
          ring
    _ ≤ (∑ i : I, G.weight i * balanceAlloc G.weight G.neighbors i t *
            (balancePotential (loadAfter G t i) + 1 / (Real.exp 1 - 1))) +
          ∑ i : I, G.weight i * balanceAlloc G.weight G.neighbors i t *
            (1 - balancePotential (loadAfter G t i)) := by linarith
    _ = ∑ i : I, G.weight i * balanceAlloc G.weight G.neighbors i t *
          (1 + 1 / (Real.exp 1 - 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = deltaPrimal G t * (Real.exp 1 / (Real.exp 1 - 1)) := by
          unfold deltaPrimal
          rw [hfactor, Finset.sum_mul]

/-- **Lemma A.2** (`\label{WF:PD}`, `main.tex:571-586`, multiplicative form valid even when
`ΔD_t = 0`): `(1 - 1 / e) · ΔD_t ≤ ΔP_t`. -/
theorem balance_deltaPrimal_ge {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T) :
    (1 - 1 / Real.exp 1) * deltaDual G t ≤ deltaPrimal G t := by
  have hle := balance_deltaDual_le G hw t
  have hpos : 0 < 1 - 1 / Real.exp 1 := one_sub_inv_exp_one_pos
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  have hcancel : (1 - 1 / Real.exp 1) * (deltaPrimal G t * (Real.exp 1 / (Real.exp 1 - 1))) =
      deltaPrimal G t := by
    rw [one_sub_inv_exp_one_eq]
    have h1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have h2 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    field_simp
  linarith

/-- **Lemma A.2** (`\label{WF:PD}`, `main.tex:571-586`, ratio form with guarded denominator
`0 < ΔD_t`): `ΔP_t / ΔD_t ≥ 1 - 1 / e`. -/
theorem balance_primal_dual_ratio {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) (t : Fin T)
    (hD : 0 < deltaDual G t) :
    1 - 1 / Real.exp 1 ≤ deltaPrimal G t / deltaDual G t :=
  (le_div_iff₀ hD).mpr (balance_deltaPrimal_ge G hw t)

/-- Telescoping sum of `g(∑_{t' ≤ t} x_{i, t'}) - g(∑_{t' < t} x_{i, t'})` (`main.tex:599-601`). -/
private theorem sum_balancePotential_telescope {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (i : I) :
    ∑ t : Fin T, (balancePotential (loadAfter G t i) - balancePotential (loadBefore G t i)) =
      balancePotential (∑ t : Fin T, balanceAlloc G.weight G.neighbors i t) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ T),
      ∑ t : Fin T with t.val < k,
          (balancePotential (loadAfter G t i) - balancePotential (loadBefore G t i)) =
        balancePotential (balanceState G.weight k (prefixNeighbors G.neighbors hk) i) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [balanceState]
    | succ k ih =>
        intro hk
        have hk' : k ≤ T := Nat.le_of_succ_le hk
        have hfilter : (Finset.univ.filter fun t : Fin T ↦ t.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin T ↦ t.val < k) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T ↦ t.val < k) := by
          simp
        rw [hfilter, Finset.sum_insert hnotmem, ih hk',
          loadBefore_eq_balanceState G ⟨k, hk⟩ i, loadAfter_eq_balanceState G ⟨k, hk⟩ i]
        ring
  have hT := haux T le_rfl
  have heq_univ : (Finset.univ.filter fun t : Fin T ↦ t.val < T) = Finset.univ := by
    ext t
    simp
  have heq_pref : prefixNeighbors G.neighbors le_rfl = G.neighbors := by
    funext s
    rfl
  rw [heq_univ, heq_pref, balanceState_total_eq_sum] at hT
  exact hT

theorem sum_deltaPrimal_eq_primalObj {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) :
    ∑ t : Fin T, deltaPrimal G t = G.primalObj (balanceAlloc G.weight G.neighbors) := by
  unfold deltaPrimal
  rw [G.primalObj_eq_sum_offline, Finset.sum_comm]

theorem sum_deltaDual_eq_dualObj {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) :
    ∑ t : Fin T, deltaDual G t =
      BipartiteInstance.dualObj (balanceDualY G) (balanceDualZ G) := by
  unfold deltaDual
  rw [Finset.sum_add_distrib, Finset.sum_comm, BipartiteInstance.dualObj_eq, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfact : ∑ t : Fin T,
      (G.weight i * balancePotential (loadAfter G t i) -
        G.weight i * balancePotential (loadBefore G t i)) =
      G.weight i * ∑ t : Fin T,
        (balancePotential (loadAfter G t i) - balancePotential (loadBefore G t i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hfact, sum_balancePotential_telescope]
  rfl

/-- **Theorem A.3** (`main.tex:589-602`, fractional LP benchmark): `BALANCE` achieves at least
`(1 - 1 / e) · OPT_LP` on every vertex-weighted bipartite instance with nonnegative weights. -/
theorem balance_competitive_fractional {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) :
    (1 - 1 / Real.exp 1) * G.optFractional ≤ G.primalObj (balanceAlloc G.weight G.neighbors) := by
  calc (1 - 1 / Real.exp 1) * G.optFractional
      ≤ (1 - 1 / Real.exp 1) * BipartiteInstance.dualObj (balanceDualY G) (balanceDualZ G) :=
          mul_le_mul_of_nonneg_left (balance_dual_ge_optFractional G hw)
            one_sub_inv_exp_one_pos.le
    _ = (1 - 1 / Real.exp 1) * ∑ t : Fin T, deltaDual G t := by
          rw [sum_deltaDual_eq_dualObj]
    _ = ∑ t : Fin T, (1 - 1 / Real.exp 1) * deltaDual G t := Finset.mul_sum _ _ _
    _ ≤ ∑ t : Fin T, deltaPrimal G t := Finset.sum_le_sum fun t _ ↦ balance_deltaPrimal_ge G hw t
    _ = G.primalObj (balanceAlloc G.weight G.neighbors) := sum_deltaPrimal_eq_primalObj G

/-- **Theorem A.3** (`main.tex:589-602`, integral matching benchmark): `BALANCE` achieves at least
`(1 - 1 / e) · OPT` on every vertex-weighted bipartite instance with nonnegative weights. -/
theorem balance_competitive_matching {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) (hw : ∀ i, 0 ≤ G.weight i) :
    (1 - 1 / Real.exp 1) * G.optMatching ≤ G.primalObj (balanceAlloc G.weight G.neighbors) :=
  (mul_le_mul_of_nonneg_left G.optMatching_le_optFractional one_sub_inv_exp_one_pos.le).trans
    (balance_competitive_fractional G hw)

/-- **Theorem A.3** (`main.tex:589-602`, `OnlineAlgorithm` interface): `BALANCE` is
`(1 - 1 / e)`-competitive against the fractional LP optimum `OPT_LP`. -/
theorem balanceAlgorithm_isCompetitiveFractional (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (balanceAlgorithm I T w hw).IsCompetitiveFractional (1 - 1 / Real.exp 1) := by
  rw [OnlineAlgorithm.isCompetitiveFractional_iff]
  intro neighbors
  rw [OnlineAlgorithm.value_eq_primalObj, balanceAlgorithm_run]
  exact balance_competitive_fractional ⟨w, neighbors⟩ hw

/-- **Theorem A.3** (`main.tex:589-602`, `OnlineAlgorithm` interface): `BALANCE` is
`(1 - 1 / e)`-competitive for vertex-weighted online bipartite matching. -/
theorem balanceAlgorithm_isCompetitive (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (balanceAlgorithm I T w hw).IsCompetitive (1 - 1 / Real.exp 1) :=
  (balanceAlgorithm_isCompetitiveFractional I T w hw).toIsCompetitive one_sub_inv_exp_one_pos.le

end Papers.arxiv_2407_05381
