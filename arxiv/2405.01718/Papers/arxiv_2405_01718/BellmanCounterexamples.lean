module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.BellmanOptimality
public import Papers.arxiv_2405_01718.MultiStageDecomp
import Papers.arxiv_2405_01718.PredeterminedAmbiguity

/-!
# Strict Unit-Budget Separation Between Nested Bellman Fixed Point and Trajectory CVaR

Concrete $5$-state, $2$-action Markov decision process (`sep1Kernel`, `sep1Cost`) with unit
budget $\kappa \equiv 1$, discount factor $\gamma = 1/2$, and confidence level $y = 1/2$
demonstrating that the unit-budget inequality `fixedPoint_const_one_le_cvarOptVal`
($V^*(x_0, y) \le \mathrm{cvarOptVal}\,P\,C\,\gamma\,y\,x_0$) can be strict:
- Every bounded fixed point $V^*$ of `ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2)`
  satisfies $V^*(0, 1/2) = \mathrm{augDynamicNormNCVaROptVal} = 2 / 3$
  (`augDynamicNormNCVaROptVal_sep1_eq`, `fixedPoint_sep1_eval_half`).
- Every history-dependent trajectory policy $\pi : \mathrm{MDP.HistoryPolicy}\,(\mathrm{Fin}\,5)\,
  \mathrm{Bool}$ has nominal trajectory $\mathrm{CVaR}_{1/2}$ at least $3 / 4$
  (`three_quarters_le_cvarPolicyVal_sep1`, `three_quarters_le_cvarOptVal_sep1`).
- Consequently $V^*(0, 1/2) = 2/3 < 3/4 \le \mathrm{cvarOptVal}$ (`sep1_fixedPoint_lt_cvarOptVal`,
  `forall_fixedPoint_sep1_lt_cvarOptVal`), because the Bellman equation allows independent
  one-step policy responses across $\mathrm{CVaR}$ tail events rather than fixing a single
  history-dependent policy before taking the worst-case density.

## Source correspondence

* Section 4: Theorem 2 (`\label{thm:optcd}`, `\eqref{eq:vopti}`) versus
  trajectory-level $\mathrm{CVaR}$ (`\eqref{eq:cvar_prob}`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

section UnitBudgetSeparation

private noncomputable def sep1Weight (x : Fin 5) (a : Bool) (x' : Fin 5) : ℝ≥0∞ :=
  match x with
  | 0 => if x' = 1 ∨ x' = 2 then (2 : ℝ≥0∞)⁻¹ else 0
  | 1 => if a then (if x' = 3 ∨ x' = 4 then (2 : ℝ≥0∞)⁻¹ else 0) else (if x' = 3 then 1 else 0)
  | 2 => if x' = 2 then 1 else 0
  | 3 => if x' = 3 then 1 else 0
  | 4 => if x' = 4 then 1 else 0

/-- $5$-state, $2$-action Markov transition kernel witnessing a strict separation between the
nested $\mathrm{NCVaR}$ Bellman fixed point at unit budget $\kappa \equiv 1$ and the global
trajectory-level $\mathrm{CVaR}$ optimal value. -/
noncomputable def sep1Kernel (x : Fin 5) (a : Bool) : PMF (Fin 5) :=
  PMF.ofFintype (sep1Weight x a) (by
    fin_cases x <;> cases a <;> simp [sep1Weight, Fin.sum_univ_five, ENNReal.inv_two_add_inv_two])

@[simp, grind =]
lemma sep1Kernel_apply (x : Fin 5) (a : Bool) (x' : Fin 5) :
    sep1Kernel x a x' =
      match x with
      | 0 => if x' = 1 ∨ x' = 2 then (2 : ℝ≥0∞)⁻¹ else 0
      | 1 => if a then (if x' = 3 ∨ x' = 4 then (2 : ℝ≥0∞)⁻¹ else 0) else (if x' = 3 then 1 else 0)
      | 2 => if x' = 2 then 1 else 0
      | 3 => if x' = 3 then 1 else 0
      | 4 => if x' = 4 then 1 else 0 := by
  rfl

/-- Stage cost for the $5$-state unit-budget separation MDP. -/
noncomputable def sep1Cost (x : Fin 5) (a : Bool) : ℝ :=
  match x with
  | 0 => 0
  | 1 => if a then 0 else 3 / 2
  | 2 => 1 / 2
  | 3 => 0
  | 4 => 2

private lemma abs_sep1Cost_le (x : Fin 5) (a : Bool) : |sep1Cost x a| ≤ 2 := by
  fin_cases x <;> cases a <;> norm_num [sep1Cost]

private lemma sep1Cost_nonneg (x : Fin 5) (a : Bool) : 0 ≤ sep1Cost x a := by
  fin_cases x <;> cases a <;> norm_num [sep1Cost]

private lemma sep1Kernel_zero_toReal (a : Bool) :
    (sep1Kernel 0 a 0).toReal = 0 ∧ (sep1Kernel 0 a 1).toReal = 1 / 2 ∧
      (sep1Kernel 0 a 2).toReal = 1 / 2 ∧ (sep1Kernel 0 a 3).toReal = 0 ∧
      (sep1Kernel 0 a 4).toReal = 0 := by
  simp

private lemma sep1Kernel_one_true_toReal :
    (sep1Kernel 1 true 0).toReal = 0 ∧ (sep1Kernel 1 true 1).toReal = 0 ∧
      (sep1Kernel 1 true 2).toReal = 0 ∧ (sep1Kernel 1 true 3).toReal = 1 / 2 ∧
      (sep1Kernel 1 true 4).toReal = 1 / 2 := by
  simp

private lemma sep1_bool_pmf_sum_toReal (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toReal_one] at this

private noncomputable def sep1FixedPoint (x : Fin 5) (y : ℝ) : ℝ :=
  if y ∈ Set.Ioc (0 : ℝ) 1 then
    match x with
    | 0 => if y ≤ 1 / 3 then 3 / 4 else if y ≤ 5 / 6 then (6 * y + 1) / (12 * y) else 1 / (2 * y)
    | 1 => min (3 / 2) (1 / y)
    | 2 => 1
    | 3 => 0
    | 4 => 4
  else 0

private lemma sep1FixedPoint_bdd :
    ∃ M : ℝ, ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |sep1FixedPoint x y| ≤ M := by
  refine ⟨4, fun x y hy ↦ ?_⟩
  simp only [sep1FixedPoint, hy, ↓reduceIte]
  fin_cases x
  · dsimp only
    split_ifs with h1 h2
    · norm_num
    · rw [abs_of_nonneg (div_nonneg (by linarith [hy.1]) (by linarith [hy.1])),
        div_le_iff₀ (by linarith [hy.1])]
      linarith
    · rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith [hy.1])),
        div_le_iff₀ (by linarith [hy.1])]
      linarith
  · rw [abs_of_nonneg (le_min (by norm_num) (div_nonneg zero_le_one hy.1.le))]
    exact (min_le_left _ _).trans (by norm_num)
  · norm_num
  · norm_num
  · norm_num

private lemma inf'_bool (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f true) (f false) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (by simp)) (Finset.inf'_le f (by simp)))
    (Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ by cases b <;> simp)

private lemma ncvarBellmanActionVal_sep1_pure {x z : Fin 5} (a : Bool) {y : ℝ}
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hpz : sep1Kernel x a z = 1)
    (hp0 : ∀ x' : Fin 5, x' ≠ z → sep1Kernel x a x' = 0) :
    ncvarBellmanActionVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint x y a =
      sep1Cost x a + (1 / 2) * sep1FixedPoint z y := by
  rw [ncvarBellmanActionVal_apply]
  have himg : ((fun ξ : Fin 5 → ℝ ↦
      ∑ x' : Fin 5, ξ x' * sep1FixedPoint x' (y * ξ x') * (sep1Kernel x a x').toReal) ''
      ncvarXiSet y 1 (fun x' ↦ (sep1Kernel x a x').toReal)) = {sep1FixedPoint z y} := by
    ext v; simp only [Set.mem_image, Set.mem_singleton_iff, mem_ncvarXiSet_iff]
    constructor
    · rintro ⟨ξ, ⟨_, hsum⟩, rfl⟩
      have hsum_z : ξ z = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hsum
        have hrest : ∑ x' ∈ Finset.univ.erase z, ξ x' * (sep1Kernel x a x').toReal = 0 :=
          Finset.sum_eq_zero fun x' hx' ↦ by simp [hp0 x' (Finset.ne_of_mem_erase hx')]
        rwa [hrest, add_zero, hpz, ENNReal.toReal_one, mul_one] at hsum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have hrest2 : ∑ x' ∈ Finset.univ.erase z,
          ξ x' * sep1FixedPoint x' (y * ξ x') * (sep1Kernel x a x').toReal = 0 :=
        Finset.sum_eq_zero fun x' hx' ↦ by simp [hp0 x' (Finset.ne_of_mem_erase hx')]
      rw [hrest2, add_zero, hsum_z, hpz, ENNReal.toReal_one, one_mul, mul_one, mul_one]
    · rintro rfl
      refine ⟨fun _ ↦ 1, ⟨fun _ ↦ ⟨zero_le_one, (one_le_div hy.1).mpr hy.2⟩, ?_⟩, ?_⟩
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
        have hrest : ∑ x' ∈ Finset.univ.erase z, (1 : ℝ) * (sep1Kernel x a x').toReal = 0 :=
          Finset.sum_eq_zero fun x' hx' ↦ by simp [hp0 x' (Finset.ne_of_mem_erase hx')]
        rw [hrest, add_zero, hpz, ENNReal.toReal_one, mul_one]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
        have hrest : ∑ x' ∈ Finset.univ.erase z,
            (1 : ℝ) * sep1FixedPoint x' (y * 1) * (sep1Kernel x a x').toReal = 0 :=
          Finset.sum_eq_zero fun x' hx' ↦ by simp [hp0 x' (Finset.ne_of_mem_erase hx')]
        rw [hrest, add_zero, hpz, ENNReal.toReal_one, one_mul, mul_one, mul_one]
  rw [himg, csSup_singleton]

private lemma ncvarBellmanOp_sep1_fixedPoint (x : Fin 5) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint x y =
      sep1FixedPoint x y := by
  fin_cases x
  · change ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint 0 y =
      sep1FixedPoint 0 y
    rw [ncvarBellmanOp_apply]
    have hact : ∀ a : Bool,
        ncvarBellmanActionVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint 0 y a =
          sep1FixedPoint 0 y := fun a ↦ by
      rw [ncvarBellmanActionVal_apply]
      obtain ⟨h0, h1, h2, h3, h4⟩ := sep1Kernel_zero_toReal a
      have hne0 : (ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 0 a x').toReal)).Nonempty :=
        (nonempty_ncvarXiSet_iff hy.1 (sep1Kernel 0 a).isProbDist_toProbDist).mpr hy.2
      have hsum_obj : ∀ ξ ∈ ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 0 a x').toReal),
          sep1Cost 0 a + (1 / 2) * ∑ x' : Fin 5,
              ξ x' * sep1FixedPoint x' (y * ξ x') * (sep1Kernel 0 a x').toReal =
            (min ((3 / 2 : ℝ) * ξ 1) (1 / y) + ξ 2) / 4 := fun ξ hξ ↦ by
        have hξ' := mem_ncvarXiSet_iff.mp hξ
        have ht1 : ξ 1 * sep1FixedPoint 1 (y * ξ 1) = min ((3 / 2 : ℝ) * ξ 1) (1 / y) := by
          rcases (hξ'.1 1).1.eq_or_lt with hξ1_0 | hξ1_pos
          · rw [← hξ1_0, zero_mul, mul_zero, min_eq_left (div_nonneg zero_le_one hy.1.le)]
          · have hy1 : y * ξ 1 ∈ Set.Ioc (0 : ℝ) 1 :=
              ⟨mul_pos hy.1 hξ1_pos, (mul_le_mul_of_nonneg_left (hξ'.1 1).2 hy.1.le).trans_eq
                (mul_one_div_cancel hy.1.ne')⟩
            simp only [sep1FixedPoint, hy1, ↓reduceIte, mul_min_of_nonneg _ _ hξ1_pos.le]
            congr 1
            · ring
            · field_simp [hy.1.ne', hξ1_pos.ne']
        have ht2 : ξ 2 * sep1FixedPoint 2 (y * ξ 2) = ξ 2 := by
          rcases (hξ'.1 2).1.eq_or_lt with hξ2_0 | hξ2_pos
          · simp [← hξ2_0]
          · have hy2 : y * ξ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
              ⟨mul_pos hy.1 hξ2_pos, (mul_le_mul_of_nonneg_left (hξ'.1 2).2 hy.1.le).trans_eq
                (mul_one_div_cancel hy.1.ne')⟩
            simp [sep1FixedPoint, hy2]
        rw [Fin.sum_univ_five, h0, h1, h2, h3, h4, ht1, ht2]
        simp only [sep1Cost, mul_zero, add_zero, zero_add]; ring
      have hξ_eq2 : ∀ ξ ∈ ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 0 a x').toReal),
          ξ 1 + ξ 2 = 2 := fun ξ hξ ↦ by
        have hsum := (mem_ncvarXiSet_iff.mp hξ).2
        rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at hsum; linarith
      simp only [sep1Cost, zero_add]
      apply le_antisymm
      · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 1 / 2)]
        refine csSup_le (hne0.image _) ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        have hobj := hsum_obj ξ hξ
        simp only [sep1Cost, zero_add] at hobj
        have h12 := hξ_eq2 ξ hξ
        have hξ' := mem_ncvarXiSet_iff.mp hξ
        have hbound : (min ((3 / 2 : ℝ) * ξ 1) (1 / y) + ξ 2) / 4 ≤ sep1FixedPoint 0 y := by
          simp only [sep1FixedPoint, hy, ↓reduceIte]
          split_ifs with hy13 hy56
          · have hle : min ((3 / 2 : ℝ) * ξ 1) (1 / y) ≤ (3 / 2) * ξ 1 := min_le_left _ _
            have h2nn : 0 ≤ ξ 2 := (hξ'.1 2).1
            linarith
          · rcases le_or_gt ((3 / 2 : ℝ) * ξ 1) (1 / y) with hcase | hcase
            · rw [min_eq_left hcase]
              have hle1 : ξ 1 ≤ 2 / (3 * y) := by
                have := mul_le_mul_of_nonneg_left hcase (by norm_num : (0 : ℝ) ≤ 2 / 3)
                nlinarith [div_mul_cancel₀ (1 : ℝ) hy.1.ne',
                  div_mul_cancel₀ (2 : ℝ) (by linarith [hy.1] : 3 * y ≠ 0)]
              have hsum_le : (3 / 2 : ℝ) * ξ 1 + ξ 2 = 2 + (1 / 2) * ξ 1 := by linarith
              have h2y : 2 + (1 / 2 : ℝ) * (2 / (3 * y)) = (6 * y + 1) / (3 * y) := by
                field_simp [hy.1.ne']; ring
              nlinarith [show (6 * y + 1) / (12 * y) = ((6 * y + 1) / (3 * y)) / 4 by ring]
            · rw [min_eq_right hcase.le]
              have hgt1 : 2 / (3 * y) < ξ 1 := by
                rw [div_lt_iff₀ (by linarith [hy.1])]
                have hmul := mul_lt_mul_of_pos_left hcase hy.1
                rw [mul_div_cancel₀ _ hy.1.ne'] at hmul; linarith
              have hsum_le : 1 / y + ξ 2 = 1 / y + 2 - ξ 1 := by linarith
              have h2y : 1 / y + 2 - 2 / (3 * y) = (6 * y + 1) / (3 * y) := by
                field_simp [hy.1.ne']; ring
              nlinarith [show (6 * y + 1) / (12 * y) = ((6 * y + 1) / (3 * y)) / 4 by ring]
          · have hle1 : min ((3 / 2 : ℝ) * ξ 1) (1 / y) ≤ 1 / y := min_le_right _ _
            have hle2 : ξ 2 ≤ 1 / y := (hξ'.1 2).2
            linarith [show (1 / y + 1 / y) / 4 = 1 / (2 * y) by ring]
        linarith
      · obtain ⟨ξ, hξ_mem, hξ_val⟩ : ∃ ξ ∈ ncvarXiSet y 1 (fun x' : Fin 5 ↦
            (sep1Kernel 0 a x').toReal),
            (min ((3 / 2 : ℝ) * ξ 1) (1 / y) + ξ 2) / 4 = sep1FixedPoint 0 y := by
          simp only [sep1FixedPoint, hy, ↓reduceIte]
          split_ifs with hy13 hy56
          · let ξ : Fin 5 → ℝ := fun x' ↦ if x' = 1 then 2 else 0
            refine ⟨ξ, mem_ncvarXiSet_iff.mpr ⟨fun x' ↦ ?_, ?_⟩, ?_⟩
            · have h1y_nn : 0 ≤ 1 / y := div_nonneg zero_le_one hy.1.le
              have h2le : (2 : ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy.1]; linarith
              fin_cases x'
              · change 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 1 ∧ ξ 1 ≤ 1 / y; simp only [ξ, Fin.isValue, ↓reduceIte]
                exact ⟨by norm_num, h2le⟩
              · change 0 ≤ ξ 2 ∧ ξ 2 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 3 ∧ ξ 3 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 4 ∧ ξ 4 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
            · rw [Fin.sum_univ_five]
              simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, add_zero]
              rw [h1]; norm_num
            · have hmin : min ((3 / 2 : ℝ) * 2) (1 / y) = 3 := by
                rw [show (3 / 2 : ℝ) * 2 = 3 by norm_num, min_eq_left]
                rw [le_div_iff₀ hy.1]; linarith
              simp only [ξ, Fin.isValue, ↓reduceIte, Fin.reduceEq]
              rw [hmin]; norm_num
          · have hy13' : 1 / 3 < y := lt_of_not_ge hy13
            let ξ : Fin 5 → ℝ := fun x' ↦
              if x' = 1 then 2 / (3 * y) else if x' = 2 then 2 - 2 / (3 * y) else 0
            refine ⟨ξ, mem_ncvarXiSet_iff.mpr ⟨fun x' ↦ ?_, ?_⟩, ?_⟩
            · have h1y_nn : 0 ≤ 1 / y := div_nonneg zero_le_one hy.1.le
              have h3y_pos : 0 < 3 * y := by linarith [hy.1]
              fin_cases x'
              · change 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 1 ∧ ξ 1 ≤ 1 / y; simp only [ξ, Fin.isValue, ↓reduceIte]
                exact ⟨div_nonneg zero_le_two h3y_pos.le,
                  by rw [div_le_div_iff₀ h3y_pos hy.1]; linarith⟩
              · change 0 ≤ ξ 2 ∧ ξ 2 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                refine ⟨by rw [sub_nonneg, div_le_iff₀ h3y_pos]; linarith, ?_⟩
                rw [sub_le_iff_le_add]
                have hmul : 2 * (3 * y) ≤ (1 / y + 2 / (3 * y)) * (3 * y) := by
                  field_simp [hy.1.ne']; linarith [hy56]
                exact le_of_mul_le_mul_right hmul h3y_pos
              · change 0 ≤ ξ 3 ∧ ξ 3 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 4 ∧ ξ 4 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
            · rw [Fin.sum_univ_five]
              simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
              rw [h0, h1, h2, h3, h4]; ring
            · have hmul32 : (3 / 2 : ℝ) * (2 / (3 * y)) = 1 / y := by field_simp [hy.1.ne']
              simp only [ξ, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmul32, min_self]
              field_simp [hy.1.ne']; ring
          · have hy56' : 5 / 6 < y := lt_of_not_ge hy56
            let ξ : Fin 5 → ℝ := fun x' ↦
              if x' = 1 then 2 - 1 / y else if x' = 2 then 1 / y else 0
            refine ⟨ξ, mem_ncvarXiSet_iff.mpr ⟨fun x' ↦ ?_, ?_⟩, ?_⟩
            · have h1y_nn : 0 ≤ 1 / y := div_nonneg zero_le_one hy.1.le
              fin_cases x'
              · change 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 1 ∧ ξ 1 ≤ 1 / y; simp only [ξ, Fin.isValue, ↓reduceIte]
                refine ⟨by rw [sub_nonneg, div_le_iff₀ hy.1]; linarith, ?_⟩
                have h1y : 1 ≤ 1 / y := (one_le_div hy.1).mpr hy.2
                linarith
              · change 0 ≤ ξ 2 ∧ ξ 2 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨h1y_nn, le_rfl⟩
              · change 0 ≤ ξ 3 ∧ ξ 3 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 4 ∧ ξ 4 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
            · rw [Fin.sum_univ_five]
              simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
              rw [h0, h1, h2, h3, h4]; ring
            · have hmin : min ((3 / 2 : ℝ) * (2 - 1 / y)) (1 / y) = 1 / y := by
                rw [min_eq_right]
                rw [mul_sub, le_sub_iff_add_le]
                rw [show (1 / y) + (3 / 2 : ℝ) * (1 / y) = 5 / (2 * y) by ring,
                  div_le_iff₀ (by linarith [hy.1])]
                linarith
              simp only [ξ, Fin.isValue, ↓reduceIte, Fin.reduceEq, hmin]; ring
        have hobj := hsum_obj ξ hξ_mem
        simp only [sep1Cost, zero_add] at hobj
        have hbdd : BddAbove ((fun ξ' : Fin 5 → ℝ ↦ ∑ x' : Fin 5,
            ξ' x' * sep1FixedPoint x' (y * ξ' x') * (sep1Kernel 0 a x').toReal) ''
            ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 0 a x').toReal)) := by
          refine ⟨12, ?_⟩
          rintro _ ⟨ξ', hξ', rfl⟩
          have hobj' := hsum_obj ξ' hξ'
          simp only [sep1Cost, zero_add] at hobj'
          have h12' := hξ_eq2 ξ' hξ'
          have hle1 : min ((3 / 2 : ℝ) * ξ' 1) (1 / y) ≤ (3 / 2) * ξ' 1 := min_le_left _ _
          have hnn1 : 0 ≤ ξ' 1 := ((mem_ncvarXiSet_iff.mp hξ').1 1).1
          have hnn2 : 0 ≤ ξ' 2 := ((mem_ncvarXiSet_iff.mp hξ').1 2).1
          linarith
        linarith [le_csSup hbdd ⟨ξ, hξ_mem, rfl⟩]
    rw [inf'_bool, hact true, hact false, min_self]
  · change ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint 1 y =
      sep1FixedPoint 1 y
    rw [ncvarBellmanOp_apply, inf'_bool]
    have hfalse : ncvarBellmanActionVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint
        1 y false = 3 / 2 := by
      have hpz : sep1Kernel 1 false 3 = 1 := by simp
      have hp0 : ∀ x' : Fin 5, x' ≠ 3 → sep1Kernel 1 false x' = 0 := fun x' hne ↦ by
        fin_cases x' <;> simp_all
      rw [ncvarBellmanActionVal_sep1_pure false hy hpz hp0]
      simp [sep1Cost, sep1FixedPoint, hy]
    have htrue : ncvarBellmanActionVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint
        1 y true = min 2 (1 / y) := by
      rw [ncvarBellmanActionVal_apply]
      obtain ⟨h0, h1, h2, h3, h4⟩ := sep1Kernel_one_true_toReal
      have hne1 : (ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 1 true x').toReal)).Nonempty :=
        (nonempty_ncvarXiSet_iff hy.1 (sep1Kernel 1 true).isProbDist_toProbDist).mpr hy.2
      have hobj : ∀ ξ ∈ ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 1 true x').toReal),
          ∑ x' : Fin 5, ξ x' * sep1FixedPoint x' (y * ξ x') * (sep1Kernel 1 true x').toReal =
            2 * ξ 4 := fun ξ hξ ↦ by
        have hξ' := mem_ncvarXiSet_iff.mp hξ
        have ht3 : sep1FixedPoint 3 (y * ξ 3) = 0 := by
          by_cases hy3 : y * ξ 3 ∈ Set.Ioc (0 : ℝ) 1 <;> simp [sep1FixedPoint, hy3]
        have ht4 : ξ 4 * sep1FixedPoint 4 (y * ξ 4) = 4 * ξ 4 := by
          rcases (hξ'.1 4).1.eq_or_lt with hξ4_0 | hξ4_pos
          · simp [← hξ4_0]
          · have hy4 : y * ξ 4 ∈ Set.Ioc (0 : ℝ) 1 :=
              ⟨mul_pos hy.1 hξ4_pos, (mul_le_mul_of_nonneg_left (hξ'.1 4).2 hy.1.le).trans_eq
                (mul_one_div_cancel hy.1.ne')⟩
            simp [sep1FixedPoint, hy4]; ring
        rw [Fin.sum_univ_five, h0, h1, h2, h3, h4, ht3]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        rw [ht4]; ring
      have hsup_eq : sSup ((fun ξ : Fin 5 → ℝ ↦ ∑ x' : Fin 5,
            ξ x' * sep1FixedPoint x' (y * ξ x') * (sep1Kernel 1 true x').toReal) ''
            ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 1 true x').toReal)) =
          2 * min 2 (1 / y) := by
        apply le_antisymm
        · refine csSup_le (hne1.image _) ?_
          rintro _ ⟨ξ, hξ, rfl⟩
          dsimp only
          rw [hobj ξ hξ]
          have hξ' := mem_ncvarXiSet_iff.mp hξ
          have hsum := hξ'.2
          rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at hsum
          have hle2 : ξ 4 ≤ 2 := by linarith [(hξ'.1 3).1]
          linarith [le_min hle2 (hξ'.1 4).2]
        · let m : ℝ := min 2 (1 / y)
          let ξ : Fin 5 → ℝ := fun x' ↦ if x' = 4 then m else if x' = 3 then 2 - m else 0
          have hξ_mem : ξ ∈ ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 1 true x').toReal) := by
            rw [mem_ncvarXiSet_iff]
            refine ⟨fun x' ↦ ?_, ?_⟩
            · have h1y_nn : 0 ≤ 1 / y := div_nonneg zero_le_one hy.1.le
              fin_cases x'
              · change 0 ≤ ξ 0 ∧ ξ 0 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 1 ∧ ξ 1 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 2 ∧ ξ 2 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                exact ⟨le_rfl, h1y_nn⟩
              · change 0 ≤ ξ 3 ∧ ξ 3 ≤ 1 / y; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
                constructor
                · linarith [min_le_left (2 : ℝ) (1 / y)]
                · rcases le_or_gt (2 : ℝ) (1 / y) with h2y | hy2
                  · rw [show m = 2 from min_eq_left h2y]; linarith
                  · rw [show m = 1 / y from min_eq_right hy2.le]
                    have h1y : 1 ≤ 1 / y := (one_le_div hy.1).mpr hy.2
                    linarith
              · change 0 ≤ ξ 4 ∧ ξ 4 ≤ 1 / y; simp only [ξ, Fin.isValue, ↓reduceIte]
                exact ⟨le_min zero_le_two h1y_nn, min_le_right _ _⟩
            · rw [Fin.sum_univ_five]; simp only [ξ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
              rw [h0, h1, h2, h3, h4]; ring
          have hbdd : BddAbove ((fun ξ' : Fin 5 → ℝ ↦ ∑ x' : Fin 5,
              ξ' x' * sep1FixedPoint x' (y * ξ' x') * (sep1Kernel 1 true x').toReal) ''
              ncvarXiSet y 1 (fun x' : Fin 5 ↦ (sep1Kernel 1 true x').toReal)) := by
            refine ⟨4, ?_⟩
            rintro _ ⟨ξ', hξ', rfl⟩
            dsimp only
            rw [hobj ξ' hξ']
            have hξ'' := mem_ncvarXiSet_iff.mp hξ'
            have hsum := hξ''.2
            rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at hsum
            linarith [(hξ''.1 3).1]
          have hval := hobj ξ hξ_mem
          have hm_val : 2 * ξ 4 = 2 * m := by simp [ξ]
          rw [← hm_val, ← hval]
          exact le_csSup hbdd ⟨ξ, hξ_mem, rfl⟩
      rw [hsup_eq]; simp [sep1Cost]
    rw [htrue, hfalse]
    simp only [sep1FixedPoint, hy, ↓reduceIte]
    rw [min_comm (min 2 (1 / y)) (3 / 2), ← min_assoc, min_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 2)]
  · change ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint 2 y =
      sep1FixedPoint 2 y
    rw [ncvarBellmanOp_apply, inf'_bool]
    have hp2 : ∀ a : Bool, ncvarBellmanActionVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2)
        sep1FixedPoint 2 y a = 1 := fun a ↦ by
      have hpz : sep1Kernel 2 a 2 = 1 := by simp
      have hp0 : ∀ x' : Fin 5, x' ≠ 2 → sep1Kernel 2 a x' = 0 := fun x' hne ↦ by
        fin_cases x' <;> simp_all
      rw [ncvarBellmanActionVal_sep1_pure a hy hpz hp0]
      simp [sep1Cost, sep1FixedPoint, hy]; norm_num
    rw [hp2 true, hp2 false, min_self]
    simp [sep1FixedPoint, hy]
  · change ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint 3 y =
      sep1FixedPoint 3 y
    rw [ncvarBellmanOp_apply, inf'_bool]
    have hp3 : ∀ a : Bool, ncvarBellmanActionVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2)
        sep1FixedPoint 3 y a = 0 := fun a ↦ by
      have hpz : sep1Kernel 3 a 3 = 1 := by simp
      have hp0 : ∀ x' : Fin 5, x' ≠ 3 → sep1Kernel 3 a x' = 0 := fun x' hne ↦ by
        fin_cases x' <;> simp_all
      rw [ncvarBellmanActionVal_sep1_pure a hy hpz hp0]
      simp [sep1Cost, sep1FixedPoint, hy]
    rw [hp3 true, hp3 false, min_self]
    simp [sep1FixedPoint, hy]
  · change ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint 4 y =
      sep1FixedPoint 4 y
    rw [ncvarBellmanOp_apply, inf'_bool]
    have hp4 : ∀ a : Bool, ncvarBellmanActionVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2)
        sep1FixedPoint 4 y a = 4 := fun a ↦ by
      have hpz : sep1Kernel 4 a 4 = 1 := by simp
      have hp0 : ∀ x' : Fin 5, x' ≠ 4 → sep1Kernel 4 a x' = 0 := fun x' hne ↦ by
        fin_cases x' <;> simp_all
      rw [ncvarBellmanActionVal_sep1_pure a hy hpz hp0]
      simp [sep1Cost, sep1FixedPoint, hy]; norm_num
    rw [hp4 true, hp4 false, min_self]
    simp [sep1FixedPoint, hy]

/-- Every bounded fixed point `V'` of `ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2)`
on `Fin 5 × (0, 1]` evaluates to `2 / 3` at `(0, 1 / 2)`. -/
theorem fixedPoint_sep1_eval_half {V' : Fin 5 → ℝ → ℝ}
    (hfp : ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) V' x y = V' x y)
    (hbdd : ∃ M : ℝ, ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V' x y| ≤ M) :
    V' 0 (1 / 2) = 2 / 3 := by
  have hκ1 : IsDecisionDependentBudget (fun (_ : Fin 5) (_ : Bool) ↦ (1 : ℝ)) 1 :=
    isDecisionDependentBudget_iff.mpr ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  rcases hbdd with ⟨M', hM'⟩
  have hfp₁ : ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) V' x y = V' x y :=
    fun x y hy ↦ by rw [normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp]; exact hfp x y hy
  have hfp₂ : ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint x y =
        sep1FixedPoint x y := fun x y hy ↦ by
    rw [normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp]
    exact ncvarBellmanOp_sep1_fixedPoint x hy
  obtain ⟨M₂, hM₂⟩ := sep1FixedPoint_bdd
  have hdiff : ∃ M : ℝ, ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |V' x y - sep1FixedPoint x y| ≤ M := ⟨M' + M₂, fun x y hy ↦
    (abs_sub _ _).trans (add_le_add (hM' x y hy) (hM₂ x y hy))⟩
  rw [unique_fixedPoint_normNCVaRBellmanOp sep1Kernel sep1Cost (by norm_num) (by norm_num) hκ1
    hfp₁ hfp₂ hdiff ⟨by norm_num, by norm_num⟩]
  norm_num [sep1FixedPoint]

/-- On `sep1Kernel` and `sep1Cost` with $\gamma = 1/2$ and $\kappa \equiv 1$, Theorem 2's
optimal augmented-state dynamic value satisfies `augDynamicNormNCVaROptVal ... 0 (1/2) = 2/3`. -/
theorem augDynamicNormNCVaROptVal_sep1_eq :
    augDynamicNormNCVaROptVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) 0 (1 / 2) = 2 / 3 := by
  have hκ1 : IsDecisionDependentBudget (fun (_ : Fin 5) (_ : Bool) ↦ (1 : ℝ)) 1 :=
    isDecisionDependentBudget_iff.mpr ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hfp : ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) sep1FixedPoint x y =
        sep1FixedPoint x y := fun x y hy ↦ by
    rw [normNCVaRBellmanOp_const_one_eq_ncvarBellmanOp]
    exact ncvarBellmanOp_sep1_fixedPoint x hy
  rw [← fixedPoint_eq_augDynamicNormNCVaROptVal sep1Kernel sep1Cost (by norm_num) (by norm_num) hκ1
    hfp sep1FixedPoint_bdd 0 ⟨by norm_num, by norm_num⟩]
  norm_num [sep1FixedPoint]

private def sep1Hist0 : MDP.History (Fin 5) Bool 0 := (0 : Fin 5)

private def sep1Prev {t : ℕ} (h : MDP.History (Fin 5) Bool (t + 1)) :
    MDP.History (Fin 5) Bool t := h.1
private def sep1Act {t : ℕ} (h : MDP.History (Fin 5) Bool (t + 1)) : Bool := h.2.1
private def sep1Last {t : ℕ} (h : MDP.History (Fin 5) Bool (t + 1)) : Fin 5 := h.2.2

private lemma sep1_trajToHistory_lastState :
    ∀ (t : ℕ) (ω : ℕ → Fin 5 × Bool), (MDP.trajToHistory t ω).lastState = (ω t).1
  | 0, ω => by rw [MDP.trajToHistory_zero, MDP.History.lastState_zero]
  | t + 1, ω => by
      have h : MDP.trajToHistory (t + 1) ω =
          ((MDP.trajToHistory t ω, (ω t).2, (ω (t + 1)).1) : MDP.History (Fin 5) Bool (t + 1)) :=
        MDP.trajToHistory_succ t ω
      exact (congrArg MDP.History.lastState h).trans (MDP.History.lastState_succ _ _ _)

private lemma sep1_prefixPMF_zero_apply (π : MDP.HistoryPolicy (Fin 5) Bool)
    (h : MDP.History (Fin 5) Bool 0) :
    MDP.prefixPMF sep1Kernel π 0 0 h = if h.lastState = 0 then 1 else 0 := by
  classical
  change (PMF.pure (0 : Fin 5) : PMF (Fin 5)) h.lastState = _
  rw [PMF.pure_apply]; congr

private lemma sep1_prefixPMF_succ_apply (π : MDP.HistoryPolicy (Fin 5) Bool) (t : ℕ)
    (h : MDP.History (Fin 5) Bool (t + 1)) :
    MDP.prefixPMF sep1Kernel π 0 (t + 1) h =
      MDP.prefixPMF sep1Kernel π 0 t (sep1Prev h) *
        (π t (sep1Prev h) (sep1Act h) *
          sep1Kernel (sep1Prev h).lastState (sep1Act h) (sep1Last h)) := by
  classical
  let h₁ := sep1Prev h; let a₀ := sep1Act h; let x₁ := sep1Last h
  rw [MDP.prefixPMF_succ]
  change ((MDP.prefixPMF sep1Kernel π 0 t).bind fun h₁' ↦
    (π t h₁').bind fun a ↦ (sep1Kernel h₁'.lastState a).map fun x' ↦ (h₁', a, x'))
      (h₁, a₀, x₁) =
    MDP.prefixPMF sep1Kernel π 0 t h₁ * (π t h₁ a₀ * sep1Kernel h₁.lastState a₀ x₁)
  simp only [PMF.bind_apply, PMF.map_apply, Prod.mk.injEq]
  have h1 : ∀ h₁' : MDP.History (Fin 5) Bool t, ∀ a : Bool,
      (∑' x' : Fin 5, if h₁ = h₁' ∧ a₀ = a ∧ x₁ = x' then sep1Kernel h₁'.lastState a x' else 0) =
        if h₁ = h₁' ∧ a₀ = a then sep1Kernel h₁'.lastState a x₁ else 0 := fun h₁' a ↦ by
    by_cases h1' : h₁ = h₁'
    · by_cases ha' : a₀ = a
      · simp [h1', ha', eq_comm]
      · simp [h1', ha']
    · simp [h1']
  simp_rw [h1]
  have h2 : ∀ h₁' : MDP.History (Fin 5) Bool t,
      (∑' a : Bool, π t h₁' a *
          if h₁ = h₁' ∧ a₀ = a then sep1Kernel h₁'.lastState a x₁ else 0) =
        if h₁ = h₁' then π t h₁' a₀ * sep1Kernel h₁'.lastState a₀ x₁ else 0 := fun h₁' ↦ by
    by_cases h' : h₁ = h₁' <;> simp [h', mul_ite, mul_zero]
  simp_rw [h2, mul_ite, mul_zero, tsum_ite_eq']

private lemma sep1_absorbing_step_ae (π : MDP.HistoryPolicy (Fin 5) Bool) {z : Fin 5}
    (hz : ∀ a : Bool, ∀ x' : Fin 5, x' ≠ z → sep1Kernel z a x' = 0) (t : ℕ) :
    ∀ᵐ ω ∂(MDP.trajMeasure sep1Kernel π 0), (ω t).1 = z → (ω (t + 1)).1 = z := by
  classical
  rw [ae_iff]
  let Sbad : Set (MDP.History (Fin 5) Bool (t + 1)) :=
    {h | (sep1Prev h).lastState = z ∧ sep1Last h ≠ z}
  have hbad0 : (MDP.prefixPMF sep1Kernel π 0 (t + 1)).toMeasure Sbad = 0 := by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs with hb
    · rw [sep1_prefixPMF_succ_apply]
      obtain ⟨hl, hne⟩ := hb
      have hk0 : sep1Kernel (sep1Prev h).lastState (sep1Act h) (sep1Last h) = 0 := by
        rw [hl]; exact hz (sep1Act h) (sep1Last h) hne
      simp [hk0]
    · rfl
  have hpre : (Measure.map (MDP.trajToHistory (t + 1))
      (MDP.trajMeasure sep1Kernel π 0)) Sbad =
      (MDP.prefixPMF sep1Kernel π 0 (t + 1)).toMeasure Sbad := by
    rw [MDP.map_trajMeasure_eq_prefixPMF]
  rw [Measure.map_apply (MDP.measurable_trajToHistory (t + 1)) MeasurableSet.of_discrete,
    hbad0] at hpre
  have hpre_eq : ((MDP.trajToHistory (t + 1)) ⁻¹' Sbad : Set (ℕ → Fin 5 × Bool)) =
      {ω | ¬ ((ω t).1 = z → (ω (t + 1)).1 = z)} := by
    ext ω
    change (MDP.trajToHistory t ω).lastState = z ∧ (ω (t + 1)).1 ≠ z ↔ _
    rw [sep1_trajToHistory_lastState]
    simp
  rwa [← hpre_eq]

private lemma sep1_absorbing_ae (π : MDP.HistoryPolicy (Fin 5) Bool) {z : Fin 5}
    (hz : ∀ a : Bool, ∀ x' : Fin 5, x' ≠ z → sep1Kernel z a x' = 0) (t₀ : ℕ) :
    ∀ᵐ ω ∂(MDP.trajMeasure sep1Kernel π 0), (ω t₀).1 = z → ∀ t ≥ t₀, (ω t).1 = z := by
  have hall : ∀ᵐ ω ∂(MDP.trajMeasure sep1Kernel π 0),
      ∀ t : ℕ, (ω t).1 = z → (ω (t + 1)).1 = z :=
    ae_all_iff.mpr fun t ↦ sep1_absorbing_step_ae π hz t
  filter_upwards [hall] with ω hω hzt₀ t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact hzt₀
  | succ k ih => exact hω (t₀ + k) ih

private lemma sep1_sum_hist2 {M : Type*} [AddCommMonoid M] (f : MDP.History (Fin 5) Bool 2 → M) :
    (∑ h₂ : MDP.History (Fin 5) Bool 2, f h₂) =
      ∑ x₀ : Fin 5, ∑ a₀ : Bool, ∑ x₁ : Fin 5, ∑ a₁ : Bool, ∑ x₂ : Fin 5,
        f (((x₀ : MDP.History (Fin 5) Bool 0), a₀, x₁), a₁, x₂) := by
  rw [show (∑ h₂ : MDP.History (Fin 5) Bool 2, f h₂) =
      ∑ h₂ : (Fin 5 × Bool × Fin 5) × Bool × Fin 5,
        f (((h₂.1.1 : MDP.History (Fin 5) Bool 0), h₂.1.2.1, h₂.1.2.2), h₂.2.1, h₂.2.2) from
    Fintype.sum_equiv (Equiv.refl _) _ _ fun h₂ ↦ rfl]
  simp only [Fintype.sum_prod_type]

private lemma sep1_traj_cylinders (π : MDP.HistoryPolicy (Fin 5) Bool) :
    let μ := MDP.trajMeasure sep1Kernel π 0
    let E₁ : Set (ℕ → Fin 5 × Bool) := {ω | (ω 0).1 = 0 ∧ (ω 1).1 = 1 ∧ (ω 1).2 = false}
    let E₂ : Set (ℕ → Fin 5 × Bool) :=
      {ω | (ω 0).1 = 0 ∧ (ω 1).1 = 1 ∧ (ω 1).2 = true ∧ (ω 2).1 = 4}
    let E₃ : Set (ℕ → Fin 5 × Bool) := {ω | (ω 0).1 = 0 ∧ (ω 1).1 = 2}
    let p₁ : ℝ := ∑ a₀ : Bool, (π 0 sep1Hist0 a₀).toReal * (π 1 (sep1Hist0, a₀, 1) true).toReal
    0 ≤ p₁ ∧ p₁ ≤ 1 ∧ (μ E₁).toReal = (1 / 2) * (1 - p₁) ∧
      (μ E₂).toReal = (1 / 4) * p₁ ∧ (μ E₃).toReal = 1 / 2 := by
  classical
  intro μ E₁ E₂ E₃ p₁
  have hp₁_nn : 0 ≤ p₁ := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hp₁_le1 : p₁ ≤ 1 := by
    have hπ1_le1 : ∀ a₀ : Bool, (π 1 (sep1Hist0, a₀, 1) true).toReal ≤ 1 := fun a₀ ↦ by
      linarith [sep1_bool_pmf_sum_toReal (π 1 (sep1Hist0, a₀, 1)),
        ENNReal.toReal_nonneg (a := π 1 (sep1Hist0, a₀, 1) false)]
    calc p₁ ≤ ∑ a₀ : Bool, (π 0 sep1Hist0 a₀).toReal * 1 := Finset.sum_le_sum fun a₀ _ ↦
          mul_le_mul_of_nonneg_left (hπ1_le1 a₀) ENNReal.toReal_nonneg
      _ = 1 := by
          rw [Fintype.sum_bool]; simpa using sep1_bool_pmf_sum_toReal (π 0 sep1Hist0)
  have hpmf1 : ∀ h₁ : MDP.History (Fin 5) Bool 1,
      MDP.prefixPMF sep1Kernel π 0 1 h₁ =
        if h₁.1 = (0 : Fin 5) then π 0 sep1Hist0 h₁.2.1 * sep1Kernel 0 h₁.2.1 h₁.2.2
        else 0 := fun h₁ ↦ by
    rw [sep1_prefixPMF_succ_apply, sep1_prefixPMF_zero_apply]
    have hl : (sep1Prev h₁).lastState = h₁.1 := MDP.History.lastState_zero _
    rw [hl]
    by_cases h01 : h₁.1 = (0 : Fin 5)
    · have hp : sep1Prev h₁ = sep1Hist0 := h01
      simp [h01, hp]; rfl
    · simp [h01]
  have hpmf2 : ∀ h₂ : MDP.History (Fin 5) Bool 2,
      MDP.prefixPMF sep1Kernel π 0 2 h₂ =
        if h₂.1.1 = (0 : Fin 5) then
          π 0 sep1Hist0 h₂.1.2.1 * sep1Kernel 0 h₂.1.2.1 h₂.1.2.2 *
            (π 1 h₂.1 h₂.2.1 * sep1Kernel h₂.1.2.2 h₂.2.1 h₂.2.2)
        else 0 := fun h₂ ↦ by
    rw [sep1_prefixPMF_succ_apply, hpmf1 (sep1Prev h₂)]
    have hl : (sep1Prev h₂).1 = h₂.1.1 := rfl
    rw [hl]
    by_cases h01 : h₂.1.1 = (0 : Fin 5)
    · simp [h01]; rfl
    · simp [h01]
  have hmap := MDP.map_trajMeasure_eq_prefixPMF sep1Kernel π 0 2
  have hcyl : ∀ (S₂ : Set (MDP.History (Fin 5) Bool 2)) (E : Set (ℕ → Fin 5 × Bool)),
      E = (MDP.trajToHistory 2) ⁻¹' S₂ →
      (μ E).toReal = ((MDP.prefixPMF sep1Kernel π 0 2).toMeasure S₂).toReal := fun S₂ E hEq ↦ by
    rw [hEq, ← Measure.map_apply (MDP.measurable_trajToHistory 2) MeasurableSet.of_discrete, hmap]
  let S₁ : Set (MDP.History (Fin 5) Bool 2) :=
    {h₂ | h₂.1.1 = 0 ∧ h₂.1.2.2 = 1 ∧ h₂.2.1 = false}
  let S₂ : Set (MDP.History (Fin 5) Bool 2) :=
    {h₂ | h₂.1.1 = 0 ∧ h₂.1.2.2 = 1 ∧ h₂.2.1 = true ∧ h₂.2.2 = 4}
  let S₃ : Set (MDP.History (Fin 5) Bool 2) := {h₂ | h₂.1.1 = 0 ∧ h₂.1.2.2 = 2}
  have hE₁ : E₁ = (MDP.trajToHistory 2) ⁻¹' S₁ := by
    ext ω; simp [E₁, S₁, MDP.trajToHistory_succ, MDP.trajToHistory_zero]
  have hE₂ : E₂ = (MDP.trajToHistory 2) ⁻¹' S₂ := by
    ext ω; simp [E₂, S₂, MDP.trajToHistory_succ, MDP.trajToHistory_zero]
  have hE₃ : E₃ = (MDP.trajToHistory 2) ⁻¹' S₃ := by
    ext ω; simp [E₃, S₃, MDP.trajToHistory_succ, MDP.trajToHistory_zero]
  have hμE₁ : (μ E₁).toReal = (1 / 2) * (1 - p₁) := by
    rw [hcyl S₁ E₁ hE₁, PMF.toMeasure_apply_fintype]
    have hsum_enn : (∑ h₂ : MDP.History (Fin 5) Bool 2,
        S₁.indicator (MDP.prefixPMF sep1Kernel π 0 2) h₂) =
        ∑ a₀ : Bool, (2 : ℝ≥0∞)⁻¹ * (π 0 sep1Hist0 a₀ * π 1 (sep1Hist0, a₀, 1) false) := by
      simp_rw [Set.indicator_apply, S₁, Set.mem_ofPred_eq, hpmf2]
      rw [sep1_sum_hist2]
      trans ∑ x₀ : Fin 5, ∑ a₀ : Bool, ∑ x₁ : Fin 5, ∑ a₁ : Bool,
          if x₀ = 0 ∧ x₁ = 1 ∧ a₁ = false then
            (2 : ℝ≥0∞)⁻¹ * (π 0 sep1Hist0 a₀ * π 1 (sep1Hist0, a₀, 1) false)
          else 0
      · refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun a₀ _ ↦
          Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
        by_cases h0 : x₀ = 0
        · by_cases h1 : x₁ = 1
          · by_cases hf : a₁ = false
            · subst h0 h1 hf
              rw [Fin.sum_univ_five]
              dsimp only
              simp only [sep1Hist0, sep1Kernel_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
                or_false, and_self, Bool.false_eq_true, mul_zero, add_zero, zero_add, mul_one,
                ← mul_assoc]
              simp [mul_assoc, mul_left_comm]
            · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [hf])
              split_ifs with hc
              · exact absurd hc.2.2 hf
              · rfl
          · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [h1])
            split_ifs with hc
            · exact absurd hc.2.1 h1
            · rfl
        · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [h0])
          split_ifs with hc
          · exact absurd hc.1 h0
          · rfl
      · simp [Fin.sum_univ_five, add_comm]
    rw [hsum_enn, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))]
    have hcongr : ∑ a₀ : Bool, ((2 : ℝ≥0∞)⁻¹ * (π 0 sep1Hist0 a₀ *
          π 1 (sep1Hist0, a₀, 1) false)).toReal =
        (1 / 2) * ∑ a₀ : Bool,
          (π 0 sep1Hist0 a₀).toReal * (1 - (π 1 (sep1Hist0, a₀, 1) true).toReal) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      have h1 : (π 1 (sep1Hist0, a₀, 1) false).toReal =
          1 - (π 1 (sep1Hist0, a₀, 1) true).toReal := by
        linarith [sep1_bool_pmf_sum_toReal (π 1 (sep1Hist0, a₀, 1))]
      rw [h1]; ring
    rw [hcongr]
    dsimp only [p₁]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hsum0 : ∑ a₀ : Bool, (π 0 sep1Hist0 a₀).toReal = 1 := by
      rw [Fintype.sum_bool]; exact sep1_bool_pmf_sum_toReal (π 0 sep1Hist0)
    rw [hsum0]; ring
  have hμE₂ : (μ E₂).toReal = (1 / 4) * p₁ := by
    rw [hcyl S₂ E₂ hE₂, PMF.toMeasure_apply_fintype]
    have hsum_enn : (∑ h₂ : MDP.History (Fin 5) Bool 2,
        S₂.indicator (MDP.prefixPMF sep1Kernel π 0 2) h₂) =
        ∑ a₀ : Bool, ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) *
          (π 0 sep1Hist0 a₀ * π 1 (sep1Hist0, a₀, 1) true) := by
      simp_rw [Set.indicator_apply, S₂, Set.mem_ofPred_eq, hpmf2]
      rw [sep1_sum_hist2]
      trans ∑ x₀ : Fin 5, ∑ a₀ : Bool, ∑ x₁ : Fin 5, ∑ a₁ : Bool,
          if x₀ = 0 ∧ x₁ = 1 ∧ a₁ = true then
            ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) * (π 0 sep1Hist0 a₀ * π 1 (sep1Hist0, a₀, 1) true)
          else 0
      · refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun a₀ _ ↦
          Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
        by_cases h0 : x₀ = 0
        · by_cases h1 : x₁ = 1
          · by_cases ht : a₁ = true
            · subst h0 h1 ht
              rw [Fin.sum_univ_five]
              dsimp only
              simp [sep1Hist0, mul_assoc, mul_left_comm, mul_comm]
            · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [ht])
              split_ifs with hc
              · exact absurd hc.2.2.1 ht
              · rfl
          · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [h1])
            split_ifs with hc
            · exact absurd hc.2.1 h1
            · rfl
        · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [h0])
          split_ifs with hc
          · exact absurd hc.1 h0
          · rfl
      · simp [Fin.sum_univ_five, add_comm]
    rw [hsum_enn, ENNReal.toReal_sum (fun _ _ ↦
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))]
    have hcongr : ∑ a₀ : Bool, (((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) *
          (π 0 sep1Hist0 a₀ * π 1 (sep1Hist0, a₀, 1) true)).toReal = (1 / 4 : ℝ) * p₁ := by
      calc ∑ a₀ : Bool, (((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) *
              (π 0 sep1Hist0 a₀ * π 1 (sep1Hist0, a₀, 1) true)).toReal
          = ∑ a₀ : Bool, (1 / 4 : ℝ) *
              ((π 0 sep1Hist0 a₀).toReal * (π 1 (sep1Hist0, a₀, 1) true).toReal) := by
            refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
              ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
        _ = (1 / 4 : ℝ) * p₁ := by rw [← Finset.mul_sum]
    exact hcongr
  have hμE₃ : (μ E₃).toReal = 1 / 2 := by
    rw [hcyl S₃ E₃ hE₃, PMF.toMeasure_apply_fintype]
    have hsum_enn : (∑ h₂ : MDP.History (Fin 5) Bool 2,
        S₃.indicator (MDP.prefixPMF sep1Kernel π 0 2) h₂) = (2 : ℝ≥0∞)⁻¹ := by
      simp_rw [Set.indicator_apply, S₃, Set.mem_ofPred_eq, hpmf2]
      rw [sep1_sum_hist2]
      trans ∑ x₀ : Fin 5, ∑ a₀ : Bool, ∑ x₁ : Fin 5, ∑ a₁ : Bool,
          if x₀ = 0 ∧ x₁ = 2 then
            π 0 sep1Hist0 a₀ * (2 : ℝ≥0∞)⁻¹ * π 1 (sep1Hist0, a₀, 2) a₁ else 0
      · refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun a₀ _ ↦
          Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
        by_cases h0 : x₀ = 0
        · by_cases h2 : x₁ = 2
          · subst h0 h2; rw [Fin.sum_univ_five]; dsimp only; simp [sep1Hist0, mul_assoc]
          · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [h2])
            split_ifs with hc
            · exact absurd hc.2 h2
            · rfl
        · refine (Finset.sum_eq_zero fun x₂ _ ↦ ?_).trans (by simp [h0])
          split_ifs with hc
          · exact absurd hc.1 h0
          · rfl
      · have ha₁ : ∀ a₀ : Bool,
            (∑ a₁ : Bool, π 0 sep1Hist0 a₀ * (2 : ℝ≥0∞)⁻¹ * π 1 (sep1Hist0, a₀, 2) a₁) =
              π 0 sep1Hist0 a₀ * (2 : ℝ≥0∞)⁻¹ := fun a₀ ↦ by
          have h1 : π 1 (sep1Hist0, a₀, 2) true + π 1 (sep1Hist0, a₀, 2) false = 1 := by
            simpa [tsum_fintype, Fintype.sum_bool] using (π 1 (sep1Hist0, a₀, 2)).tsum_coe
          rw [Fintype.sum_bool, ← mul_add, h1, mul_one]
        have ha₀ : (∑ a₀ : Bool, π 0 sep1Hist0 a₀ * (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
          have h0 : π 0 sep1Hist0 true + π 0 sep1Hist0 false = 1 := by
            simpa [tsum_fintype, Fintype.sum_bool] using (π 0 sep1Hist0).tsum_coe
          rw [Fintype.sum_bool, ← add_mul, h0, one_mul]
        have hx1 : ∀ a₀ : Bool, (∑ x₁ : Fin 5, ∑ a₁ : Bool,
            if x₁ = 2 then
              π 0 sep1Hist0 a₀ * (2 : ℝ≥0∞)⁻¹ * π 1 (sep1Hist0, a₀, 2) a₁ else 0) =
            π 0 sep1Hist0 a₀ * (2 : ℝ≥0∞)⁻¹ := fun a₀ ↦ by
          rw [Fin.sum_univ_five]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero,
            add_zero, zero_add]
          exact ha₁ a₀
        rw [Fin.sum_univ_five]
        simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, ↓reduceIte,
          Finset.sum_const_zero, add_zero]
        simp_rw [hx1]
        exact ha₀
    rw [hsum_enn, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  exact ⟨hp₁_nn, hp₁_le1, hμE₁, hμE₂, hμE₃⟩

/-- For every history-dependent policy `π : MDP.HistoryPolicy (Fin 5) Bool`, the nominal
trajectory $\mathrm{CVaR}_{1/2}$ value on `sep1Kernel` / `sep1Cost` from state `0` is at least
`3 / 4`. -/
theorem three_quarters_le_cvarPolicyVal_sep1 (π : MDP.HistoryPolicy (Fin 5) Bool) :
    3 / 4 ≤ cvarPolicyVal sep1Kernel sep1Cost (1 / 2) (1 / 2) π 0 := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cvarPolicyVal_apply, rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ abs_sep1Cost_le)
    ⟨max 2 0 / (1 - 1 / 2), MDP.abs_discountedReturn_le hγ₀ hγ₁ abs_sep1Cost_le⟩]
  let μ := MDP.trajMeasure sep1Kernel π 0
  let E₁ : Set (ℕ → Fin 5 × Bool) := {ω | (ω 0).1 = 0 ∧ (ω 1).1 = 1 ∧ (ω 1).2 = false}
  let E₂ : Set (ℕ → Fin 5 × Bool) :=
    {ω | (ω 0).1 = 0 ∧ (ω 1).1 = 1 ∧ (ω 1).2 = true ∧ (ω 2).1 = 4}
  let E₃ : Set (ℕ → Fin 5 × Bool) := {ω | (ω 0).1 = 0 ∧ (ω 1).1 = 2}
  let p₁ : ℝ := ∑ a₀ : Bool, (π 0 sep1Hist0 a₀).toReal * (π 1 (sep1Hist0, a₀, 1) true).toReal
  have hE₁_meas : MeasurableSet E₁ :=
    ((measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton 0)).inter
      (((measurable_fst.comp (measurable_pi_apply 1)) (measurableSet_singleton 1)).inter
        ((measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton false)))
  have hE₂_meas : MeasurableSet E₂ :=
    ((measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton 0)).inter
      (((measurable_fst.comp (measurable_pi_apply 1)) (measurableSet_singleton 1)).inter
        (((measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton true)).inter
          ((measurable_fst.comp (measurable_pi_apply 2)) (measurableSet_singleton 4))))
  have hE₃_meas : MeasurableSet E₃ :=
    ((measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton 0)).inter
      ((measurable_fst.comp (measurable_pi_apply 1)) (measurableSet_singleton 2))
  obtain ⟨hp₁_nn, hp₁_le1, hμE₁, hμE₂, hμE₃⟩ := sep1_traj_cylinders π
  let w : (ℕ → Fin 5 × Bool) → ℝ≥0∞ := fun ω ↦
    E₁.indicator (fun _ ↦ 2) ω + E₂.indicator (fun _ ↦ 2) ω +
      E₃.indicator (fun _ ↦ ENNReal.ofReal p₁) ω
  have hw_meas : Measurable w :=
    ((measurable_const.indicator hE₁_meas).add (measurable_const.indicator hE₂_meas)).add
      (measurable_const.indicator hE₃_meas)
  have hw_le2 : ∀ ω, w ω ≤ 2 := fun ω ↦ by
    by_cases h1 : ω ∈ E₁ <;> by_cases h2 : ω ∈ E₂ <;> by_cases h3 : ω ∈ E₃
    · exfalso; exact absurd (h1.2.2 ▸ h2.2.2.1) (by decide)
    · exfalso; exact absurd (h1.2.2 ▸ h2.2.2.1) (by decide)
    · exfalso; exact absurd (h1.2.1.symm.trans h3.2) (by decide)
    · simp [w, h1, h2, h3]
    · exfalso; exact absurd (h2.2.1.symm.trans h3.2) (by decide)
    · simp [w, h1, h2, h3]
    · simp only [w, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_mem h3, zero_add]
      exact (ENNReal.ofReal_le_ofReal (hp₁_le1.trans (by norm_num))).trans_eq
        (ENNReal.ofReal_ofNat 2)
    · simp [w, h1, h2, h3]
  have hμE_enn₁ : μ E₁ = ENNReal.ofReal ((1 / 2) * (1 - p₁)) := by
    rw [← hμE₁, ENNReal.ofReal_toReal (measure_ne_top μ E₁)]
  have hμE_enn₂ : μ E₂ = ENNReal.ofReal ((1 / 4) * p₁) := by
    rw [← hμE₂, ENNReal.ofReal_toReal (measure_ne_top μ E₂)]
  have hμE_enn₃ : μ E₃ = ENNReal.ofReal (1 / 2) := by
    rw [← hμE₃, ENNReal.ofReal_toReal (measure_ne_top μ E₃)]
  let Q : Measure (ℕ → Fin 5 × Bool) := μ.withDensity w
  have hQ_univ : Q Set.univ = 1 := by
    dsimp only [Q]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    dsimp only [w]
    rw [lintegral_add_left
        (f := fun ω ↦ E₁.indicator (fun _ ↦ (2 : ℝ≥0∞)) ω +
          E₂.indicator (fun _ ↦ (2 : ℝ≥0∞)) ω)
        (g := E₃.indicator (fun _ ↦ ENNReal.ofReal p₁))
        ((measurable_const.indicator hE₁_meas).add (measurable_const.indicator hE₂_meas)),
      lintegral_add_left
        (f := E₁.indicator (fun _ ↦ (2 : ℝ≥0∞)))
        (g := E₂.indicator (fun _ ↦ (2 : ℝ≥0∞)))
        (measurable_const.indicator hE₁_meas),
      lintegral_indicator hE₁_meas, lintegral_indicator hE₂_meas, lintegral_indicator hE₃_meas,
      setLIntegral_const, setLIntegral_const, setLIntegral_const,
      hμE_enn₁, hμE_enn₂, hμE_enn₃, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hp₁_nn,
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith)))
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hp₁_nn)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (by linarith))) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hp₁_nn)))
        (mul_nonneg hp₁_nn (by norm_num))]
    rw [show (2 : ℝ) * (1 / 2 * (1 - p₁)) + 2 * (1 / 4 * p₁) + p₁ * (1 / 2) = 1 by ring,
      ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  have hQ_mem : Q ∈ rnRiskBudget μ (1 / 2 : ℝ)⁻¹ := by
    refine ⟨inferInstance, withDensity_absolutelyContinuous _ _, ?_⟩
    filter_upwards [Measure.rnDeriv_withDensity μ hw_meas] with ω hω
    rw [hω]
    exact (ENNReal.toReal_mono (by simp) (hw_le2 ω)).trans (by norm_num)
  have hbdd : BddAbove ((fun Q' : Measure (ℕ → Fin 5 × Bool) ↦
      ∫ ω, MDP.discountedReturn sep1Cost (1 / 2) ω ∂Q') '' rnRiskBudget μ (1 / 2 : ℝ)⁻¹) :=
    ⟨max 2 0 / (1 - 1 / 2), by
      rintro _ ⟨Q', hQ', rfl⟩
      let _ := hQ'.1
      exact (le_abs_self _).trans (abs_integral_discountedReturn_le hγ₀ hγ₁ abs_sep1Cost_le Q')⟩
  refine le_trans ?_ (le_csSup hbdd ⟨Q, hQ_mem, rfl⟩)
  dsimp only
  have hw_lt : ∀ᵐ ω ∂μ, w ω < ⊤ := Filter.Eventually.of_forall fun ω ↦
    (hw_le2 ω).trans_lt (by simp)
  rw [show ∫ ω, MDP.discountedReturn sep1Cost (1 / 2) ω ∂Q =
      ∫ ω, (w ω).toReal * MDP.discountedReturn sep1Cost (1 / 2) ω ∂μ from
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt _]
  have hae2 : ∀ᵐ ω ∂μ, (ω 1).1 = 2 → ∀ t ≥ 1, (ω t).1 = 2 :=
    sep1_absorbing_ae π (fun a x' hne ↦ by fin_cases x' <;> simp_all) 1
  have hae4 : ∀ᵐ ω ∂μ, (ω 2).1 = 4 → ∀ t ≥ 2, (ω t).1 = 4 :=
    sep1_absorbing_ae π (fun a x' hne ↦ by fin_cases x' <;> simp_all) 2
  let lb : (ℕ → Fin 5 × Bool) → ℝ := fun ω ↦
    E₁.indicator (fun _ ↦ 3 / 2) ω + E₂.indicator (fun _ ↦ 2) ω +
      E₃.indicator (fun _ ↦ p₁ * (1 / 2)) ω
  have hpt : ∀ᵐ ω ∂μ, lb ω ≤ (w ω).toReal * MDP.discountedReturn sep1Cost (1 / 2) ω := by
    filter_upwards [hae2, hae4] with ω h2 h4
    have hsum := MDP.summable_discountedReturn hγ₀ hγ₁ abs_sep1Cost_le ω
    have hret_nn : ∀ t : ℕ, 0 ≤ (1 / 2 : ℝ) ^ t * sep1Cost (ω t).1 (ω t).2 := fun t ↦
      mul_nonneg (pow_nonneg hγ₀ t) (sep1Cost_nonneg _ _)
    by_cases hE1 : ω ∈ E₁
    · have hE2 : ω ∉ E₂ := fun h ↦ absurd (hE1.2.2 ▸ h.2.2.1) (by decide)
      have hE3 : ω ∉ E₃ := fun h ↦ absurd (hE1.2.1.symm.trans h.2) (by decide)
      have hw_val : (w ω).toReal = 2 := by simp [w, hE1, hE2, hE3]
      have hret_ge : 3 / 4 ≤ MDP.discountedReturn sep1Cost (1 / 2) ω := by
        rw [MDP.discountedReturn_apply]
        have h2terms : (1 / 2 : ℝ) ^ 1 * sep1Cost (ω 1).1 (ω 1).2 ≤
            ∑' t : ℕ, (1 / 2 : ℝ) ^ t * sep1Cost (ω t).1 (ω t).2 :=
          hsum.le_tsum 1 fun t _ ↦ hret_nn t
        have hc1 : sep1Cost (ω 1).1 (ω 1).2 = 3 / 2 := by
          rw [hE1.2.1, hE1.2.2]; simp [sep1Cost]
        linarith
      simp only [lb, Set.indicator_of_mem hE1, Set.indicator_of_notMem hE2,
        Set.indicator_of_notMem hE3, add_zero, hw_val]; linarith
    · by_cases hE2 : ω ∈ E₂
      · have hE3 : ω ∉ E₃ := fun h ↦ absurd (hE2.2.1.symm.trans h.2) (by decide)
        have hw_val : (w ω).toReal = 2 := by simp [w, hE1, hE2, hE3]
        have hret_ge : 1 ≤ MDP.discountedReturn sep1Cost (1 / 2) ω := by
          rw [MDP.discountedReturn_apply, ← hsum.sum_add_tsum_nat_add 2]
          have hhead_nn : 0 ≤ ∑ t ∈ Finset.range 2, (1 / 2 : ℝ) ^ t * sep1Cost (ω t).1 (ω t).2 :=
            Finset.sum_nonneg fun t _ ↦ hret_nn t
          have htail : (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 2) *
              sep1Cost (ω (t + 2)).1 (ω (t + 2)).2) = 1 := by
            have hcongr : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2) *
                sep1Cost (ω (t + 2)).1 (ω (t + 2)).2) =
                fun t : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
              ext t; have hx4 : (ω (t + 2)).1 = 4 := h4 hE2.2.2.2 (t + 2) (by omega)
              rw [hx4]; simp only [sep1Cost]; ring
            rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁]; norm_num
          linarith
        simp only [lb, Set.indicator_of_notMem hE1, Set.indicator_of_mem hE2,
          Set.indicator_of_notMem hE3, zero_add, add_zero, hw_val]; linarith
      · by_cases hE3 : ω ∈ E₃
        · have hw_val : (w ω).toReal = p₁ := by
            dsimp only [w]
            rw [Set.indicator_of_notMem hE1, Set.indicator_of_notMem hE2,
              Set.indicator_of_mem hE3, zero_add, zero_add, ENNReal.toReal_ofReal hp₁_nn]
          have hret_ge : 1 / 2 ≤ MDP.discountedReturn sep1Cost (1 / 2) ω := by
            rw [MDP.discountedReturn_apply, ← hsum.sum_add_tsum_nat_add 1]
            have hhead_nn : 0 ≤ ∑ t ∈ Finset.range 1,
                (1 / 2 : ℝ) ^ t * sep1Cost (ω t).1 (ω t).2 :=
              Finset.sum_nonneg fun t _ ↦ hret_nn t
            have htail : (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 1) *
                sep1Cost (ω (t + 1)).1 (ω (t + 1)).2) = 1 / 2 := by
              have hcongr : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 1) *
                  sep1Cost (ω (t + 1)).1 (ω (t + 1)).2) =
                  fun t : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by
                ext t; have hx2 : (ω (t + 1)).1 = 2 := h2 hE3.2 (t + 1) (by omega)
                rw [hx2]; simp only [sep1Cost]; ring
              rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁]; norm_num
            linarith
          simp only [lb, Set.indicator_of_notMem hE1, Set.indicator_of_notMem hE2,
            Set.indicator_of_mem hE3, zero_add, hw_val]
          exact mul_le_mul_of_nonneg_left hret_ge hp₁_nn
        · simp [lb, w, hE1, hE2, hE3]
  have hlb_int : Integrable lb μ :=
    ((integrable_const (3 / 2 : ℝ)).indicator hE₁_meas).add
      ((integrable_const (2 : ℝ)).indicator hE₂_meas) |>.add
      ((integrable_const (p₁ * (1 / 2))).indicator hE₃_meas)
  have hrhs_meas : Measurable fun ω ↦
      (w ω).toReal * MDP.discountedReturn sep1Cost (1 / 2) ω :=
    hw_meas.ennreal_toReal.mul
      (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ abs_sep1Cost_le)
  have hrhs_bdd : ∃ B : ℝ, ∀ ω,
      |(w ω).toReal * MDP.discountedReturn sep1Cost (1 / 2) ω| ≤ B := by
    refine ⟨2 * (max 2 0 / (1 - 1 / 2)), fun ω ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul ((ENNReal.toReal_mono (by simp) (hw_le2 ω)).trans_eq (by norm_num))
      (MDP.abs_discountedReturn_le hγ₀ hγ₁ abs_sep1Cost_le ω) (abs_nonneg _) (by norm_num)
  have hrhs_int : Integrable
      (fun ω ↦ (w ω).toReal * MDP.discountedReturn sep1Cost (1 / 2) ω) μ :=
    (integrable_exp_mul_of_measurable_of_bdd μ 1 hrhs_meas hrhs_bdd).1
  have hint_lb : ∫ ω, lb ω ∂μ = 3 / 4 := by
    dsimp only [lb]
    rw [integral_add
        (f := fun ω ↦ E₁.indicator (fun _ ↦ (3 / 2 : ℝ)) ω +
          E₂.indicator (fun _ ↦ (2 : ℝ)) ω)
        (g := E₃.indicator (fun _ ↦ p₁ * (1 / 2)))
        (((integrable_const (3 / 2 : ℝ)).indicator hE₁_meas).add
          ((integrable_const (2 : ℝ)).indicator hE₂_meas))
        ((integrable_const (p₁ * (1 / 2))).indicator hE₃_meas),
      integral_add
        (f := E₁.indicator (fun _ ↦ (3 / 2 : ℝ)))
        (g := E₂.indicator (fun _ ↦ (2 : ℝ)))
        ((integrable_const (3 / 2 : ℝ)).indicator hE₁_meas)
        ((integrable_const (2 : ℝ)).indicator hE₂_meas),
      integral_indicator_const _ hE₁_meas, integral_indicator_const _ hE₂_meas,
      integral_indicator_const _ hE₃_meas, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Measure.real, Measure.real, Measure.real, hμE₁, hμE₂, hμE₃]
    ring
  calc 3 / 4 = ∫ ω, lb ω ∂μ := hint_lb.symm
    _ ≤ ∫ ω, (w ω).toReal * MDP.discountedReturn sep1Cost (1 / 2) ω ∂μ :=
        integral_mono_ae hlb_int hrhs_int hpt

/-- On `sep1Kernel` and `sep1Cost`, `cvarOptVal` from state `0` at confidence `1 / 2` is at
least `3 / 4`. -/
theorem three_quarters_le_cvarOptVal_sep1 :
    3 / 4 ≤ cvarOptVal sep1Kernel sep1Cost (1 / 2) (1 / 2) 0 := by
  rw [cvarOptVal_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  exact three_quarters_le_cvarPolicyVal_sep1 π

/-- **Strict unit-budget separation**: on `sep1Kernel` and `sep1Cost` with $\kappa \equiv 1$,
$\gamma = 1/2$, and $y = 1/2$, Theorem 2's augmented-state Bellman optimal value ($2 / 3$) is
strictly less than the global history-dependent trajectory $\mathrm{CVaR}$ optimal value
($\ge 3 / 4$). -/
theorem sep1_fixedPoint_lt_cvarOptVal :
    augDynamicNormNCVaROptVal sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) 0 (1 / 2) <
      cvarOptVal sep1Kernel sep1Cost (1 / 2) (1 / 2) 0 :=
  augDynamicNormNCVaROptVal_sep1_eq.trans_lt
    ((by norm_num : (2 / 3 : ℝ) < 3 / 4).trans_le three_quarters_le_cvarOptVal_sep1)

/-- Strict separation stated directly for every bounded fixed point `V'` of
`ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2)`. -/
theorem forall_fixedPoint_sep1_lt_cvarOptVal {V' : Fin 5 → ℝ → ℝ}
    (hfp : ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ncvarBellmanOp sep1Kernel sep1Cost (fun _ _ ↦ 1) (1 / 2) V' x y = V' x y)
    (hbdd : ∃ M : ℝ, ∀ x : Fin 5, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |V' x y| ≤ M) :
    V' 0 (1 / 2) < cvarOptVal sep1Kernel sep1Cost (1 / 2) (1 / 2) 0 :=
  (fixedPoint_sep1_eval_half hfp hbdd).trans_lt
    ((by norm_num : (2 / 3 : ℝ) < 3 / 4).trans_le three_quarters_le_cvarOptVal_sep1)

end UnitBudgetSeparation

end Papers.arxiv_2405_01718
