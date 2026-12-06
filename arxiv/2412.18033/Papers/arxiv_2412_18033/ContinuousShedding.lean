module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Aghajan, Miguel Jimenez-Aparicio,
   Michael E. Ropp, Jorge I. Poveda, "Distributed Priority-Based Load Shedding over Time-Varying
   Communication Networks", arXiv:2412.18033, https://arxiv.org/abs/2412.18033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18033.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Continuous Action Space Variation and Benchmark (`arxiv-2412.18033`)

Lean 4 formalization (under standard Lean axioms) of Section III-C (`Variation for Continuous
Action Spaces`, Equations (13)–(15)) and Section V-C (`Application to the Continuous Variation
Case`) of Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, and Jorge I. Poveda, *Distributed
Priority-Based Load Shedding over Time-Varying Communication Networks* (`arXiv:2412.18033`).

## Main declarations

- **Continuous Action Space Formulation (Section III-C, Equations (13)–(15))**:
  - `Papers.arxiv_2412_18033.IsContinuousPriorityShedding`: priority-based continuous load
    shedding problem across regions.
  - `Papers.arxiv_2412_18033.continuousCCFPart`,
    `Papers.arxiv_2412_18033.continuousCCF`,
    `Papers.arxiv_2412_18033.continuousCCF_eq_surrogateCCF`,
    `Papers.arxiv_2412_18033.lipschitzWith_continuousCCF`,
    `Papers.arxiv_2412_18033.exists_continuousCCF_eq`: regional and global continuous cumulative
    criticality functions and root existence.
  - `Papers.arxiv_2412_18033.continuousSheddingSol`,
    `Papers.arxiv_2412_18033.continuousSheddingSol_eq_continuousCCFPart`,
    `Papers.arxiv_2412_18033.isContinuousPriorityShedding_continuousSheddingSol`,
    `Papers.arxiv_2412_18033.counterexample_continuousSheddingSol_non_int`: closed-form
    continuous load-shedding rule, its optimality for integer
    criticalities, and a counterexample showing why integer criticality is essential.
- **Section V-C Four-Region Continuous Benchmark**:
  - `Papers.arxiv_2412_18033.sec5ContLoad`, `Papers.arxiv_2412_18033.sec5ContCritInt`,
    `Papers.arxiv_2412_18033.sec5Cont_benchmark`: four-region continuous benchmark (`1.2` GW
    capacities, criticalities `(1, 2, 2, 3)`, `P = 1.8` GW, threshold `zTilde = 1.25`, and
    optimal shed vector `(1.2, 0.3, 0.3, 0)` GW).

## Source correspondence

- Equation (13): `IsContinuousPriorityShedding`
- Equation (14): `continuousCCFPart`, `continuousCCF`,
  `continuousCCF_eq_surrogateCCF`, `lipschitzWith_continuousCCF`, `exists_continuousCCF_eq`
- Equation (15): `continuousSheddingSol`,
  `continuousSheddingSol_eq_continuousCCFPart`,
  `isContinuousPriorityShedding_continuousSheddingSol`,
  `counterexample_continuousSheddingSol_non_int`
- Section V-C (lines 1074–1086): `sec5ContLoad`, `sec5ContCritInt`, `sec5Cont_benchmark`
-/

public section

namespace Papers.arxiv_2412_18033

/-! ### Section III-C: Continuous Priority-Based Load Shedding Problem (Equation (13)) -/

section ContinuousProblem

variable {Reg : Type*} [Fintype Reg]

/-- Continuous priority-based load-shedding feasibility and priority condition (Equation (13)):
each region `j` sheds `0 ≤ l j ≤ L j`, total shed power equals `P`,
and any strictly under-shed region `l j < L j` forces every strictly higher-criticality region
`C j < C j'` to shed zero load. -/
def IsContinuousPriorityShedding (L C : Reg → ℝ) (P : ℝ) (l : Reg → ℝ) : Prop :=
  (∀ j : Reg, 0 ≤ l j ∧ l j ≤ L j) ∧
    (∑ j : Reg, l j = P) ∧
    ∀ j j' : Reg, l j < L j → C j < C j' → l j' = 0

/-- Definitional unfolding of `IsContinuousPriorityShedding`. -/
theorem isContinuousPriorityShedding_def (L C : Reg → ℝ) (P : ℝ) (l : Reg → ℝ) :
    IsContinuousPriorityShedding L C P l ↔
      (∀ j : Reg, 0 ≤ l j ∧ l j ≤ L j) ∧
        (∑ j : Reg, l j = P) ∧
        ∀ j j' : Reg, l j < L j → C j < C j' → l j' = 0 :=
  Iff.rfl

theorem isContinuousPriorityShedding_iff (L C : Reg → ℝ) (P : ℝ) (l : Reg → ℝ) :
    IsContinuousPriorityShedding L C P l ↔
      (∀ j : Reg, 0 ≤ l j ∧ l j ≤ L j) ∧
        (∑ j : Reg, l j = P) ∧
        ∀ j j' : Reg, l j < L j → C j < C j' → l j' = 0 :=
  Iff.rfl

/-- Any continuous priority-based shedding profile has nonnegative total power `P`. -/
theorem IsContinuousPriorityShedding.nonneg_power {L C : Reg → ℝ} {P : ℝ} {l : Reg → ℝ}
    (hl : IsContinuousPriorityShedding L C P l) : 0 ≤ P :=
  hl.2.1 ▸ Finset.sum_nonneg fun j _ ↦ (hl.1 j).1

/-- Any continuous priority-based shedding profile implies regional demand feasibility
`P ≤ ∑ j, L j`. -/
theorem IsContinuousPriorityShedding.isDemandFeasible {L C : Reg → ℝ} {P : ℝ} {l : Reg → ℝ}
    (hl : IsContinuousPriorityShedding L C P l) : IsDemandFeasible L P := by
  rw [isDemandFeasible_def]
  exact hl.2.1 ▸ Finset.sum_le_sum fun j _ ↦ (hl.1 j).2

end ContinuousProblem

/-! ### Section III-C: Continuous Cumulative Criticality Function (Equation (14)) -/

section ContinuousCCF

/-- Regional continuous cumulative criticality component `ϕ_j(z) = L_j w_1(z - C(j))` of region `j`
(Equation (14)). -/
@[expose] noncomputable def continuousCCFPart {Reg : Type*} (L C : Reg → ℝ) (j : Reg) (z : ℝ) :
    ℝ :=
  L j * ramp 1 (z - C j)

/-- Definitional unfolding of `continuousCCFPart`. -/
theorem continuousCCFPart_def {Reg : Type*} (L C : Reg → ℝ) (j : Reg) (z : ℝ) :
    continuousCCFPart L C j z = L j * ramp 1 (z - C j) := rfl

@[simp]
theorem continuousCCFPart_apply {Reg : Type*} (L C : Reg → ℝ) (j : Reg) (z : ℝ) :
    continuousCCFPart L C j z = L j * ramp 1 (z - C j) := rfl

/-- When `0 ≤ L j`, `continuousCCFPart L C j z` is nonnegative. -/
theorem continuousCCFPart_nonneg {Reg : Type*} {L : Reg → ℝ} {j : Reg} (hL : 0 ≤ L j)
    (C : Reg → ℝ) (z : ℝ) : 0 ≤ continuousCCFPart L C j z :=
  mul_nonneg hL (ramp_nonneg zero_lt_one (z - C j))

/-- When `0 ≤ L j`, `continuousCCFPart L C j z` is bounded above by `L j`. -/
theorem continuousCCFPart_le {Reg : Type*} {L : Reg → ℝ} {j : Reg} (hL : 0 ≤ L j) (C : Reg → ℝ)
    (z : ℝ) : continuousCCFPart L C j z ≤ L j := by
  simpa using mul_le_mul_of_nonneg_left (ramp_le_one zero_lt_one (z - C j)) hL

/-- When `0 ≤ L j`, `continuousCCFPart L C j` is monotone on `ℝ`. -/
theorem monotone_continuousCCFPart {Reg : Type*} {L : Reg → ℝ} {j : Reg} (hL : 0 ≤ L j)
    (C : Reg → ℝ) : Monotone (continuousCCFPart L C j) := fun _ _ hz ↦
  mul_le_mul_of_nonneg_left (monotone_ramp zero_lt_one (sub_le_sub_right hz (C j))) hL

/-- At or above criticality `C j`, `continuousCCFPart L C j z` saturates at `L j`. -/
theorem continuousCCFPart_of_le {Reg : Type*} (L C : Reg → ℝ) {j : Reg} {z : ℝ} (hz : C j ≤ z) :
    continuousCCFPart L C j z = L j := by
  rw [continuousCCFPart_def, ramp_of_nonneg (sub_nonneg.mpr hz), mul_one]

/-- Strictly below `C j - 1`, `continuousCCFPart L C j z` vanishes. -/
theorem continuousCCFPart_of_lt_sub_one {Reg : Type*} (L C : Reg → ℝ) {j : Reg} {z : ℝ}
    (hz : z < C j - 1) : continuousCCFPart L C j z = 0 := by
  rw [continuousCCFPart_def, ramp_of_lt_neg zero_le_one (by linarith), mul_zero]

/-- Global continuous cumulative criticality function `ϕ(z) = ∑ j, ϕ_j(z)` (Equation (14)). -/
@[expose] noncomputable def continuousCCF {Reg : Type*} [Fintype Reg] (L C : Reg → ℝ) (z : ℝ) :
    ℝ :=
  ∑ j : Reg, continuousCCFPart L C j z

/-- Definitional unfolding of `continuousCCF`. -/
theorem continuousCCF_def {Reg : Type*} [Fintype Reg] (L C : Reg → ℝ) (z : ℝ) :
    continuousCCF L C z = ∑ j : Reg, continuousCCFPart L C j z := rfl

/-- The continuous CCF `ϕ` coincides with the unit-width Lipschitz surrogate CCF
`surrogateCCF L C 1`. -/
theorem continuousCCF_eq_surrogateCCF {Reg : Type*} [Fintype Reg] (L C : Reg → ℝ) (z : ℝ) :
    continuousCCF L C z = surrogateCCF L C 1 z := rfl

section ContinuousCCFProps

variable {Reg : Type*} [Fintype Reg]

/-- For nonnegative regional capacities, `continuousCCF` is nonnegative. -/
theorem continuousCCF_nonneg {L : Reg → ℝ} (hL : ∀ j, 0 ≤ L j) (C : Reg → ℝ) (z : ℝ) :
    0 ≤ continuousCCF L C z :=
  surrogateCCF_nonneg hL C zero_lt_one z

/-- For nonnegative regional capacities, `continuousCCF` is bounded above by `∑ j, L j`. -/
theorem continuousCCF_le_sum {L : Reg → ℝ} (hL : ∀ j, 0 ≤ L j) (C : Reg → ℝ) (z : ℝ) :
    continuousCCF L C z ≤ ∑ j, L j :=
  surrogateCCF_le_sum hL C zero_lt_one z

/-- For nonnegative regional capacities, `continuousCCF L C` is monotone on `ℝ`. -/
theorem monotone_continuousCCF {L : Reg → ℝ} (hL : ∀ j, 0 ≤ L j) (C : Reg → ℝ) :
    Monotone (continuousCCF L C) :=
  monotone_surrogateCCF hL C zero_lt_one

/-- For nonnegative regional capacities, `continuousCCF L C` is globally Lipschitz with constant
`∑ j, L j`. -/
theorem lipschitzWith_continuousCCF {L : Reg → ℝ} (hL : ∀ j, 0 ≤ L j) (C : Reg → ℝ) :
    LipschitzWith (Real.toNNReal (∑ j, L j)) (continuousCCF L C) := by
  have h := lipschitzWith_surrogateCCF hL C zero_lt_one
  rwa [div_one] at h

/-- `continuousCCF L C` is continuous on `ℝ` for any regional capacities `L` and criticalities
`C`. -/
theorem continuous_continuousCCF (L C : Reg → ℝ) : Continuous (continuousCCF L C) :=
  continuous_surrogateCCF L C zero_lt_one

/-- One-sided dissipativity of `continuousCCF L C - P` around any root `zTilde`. -/
theorem mul_continuousCCF_sub_nonneg {L : Reg → ℝ} (C : Reg → ℝ) {P zTilde : ℝ}
    (hL : ∀ j, 0 ≤ L j) (hroot : continuousCCF L C zTilde = P) (z : ℝ) :
    0 ≤ (z - zTilde) * (continuousCCF L C z - P) :=
  mul_surrogateCCF_sub_nonneg C hL zero_lt_one hroot z

/-- Root existence for the continuous CCF: whenever `0 ≤ P ≤ ∑ j, L j`, there exists `zTilde : ℝ`
such that `continuousCCF L C zTilde = P`. -/
theorem exists_continuousCCF_eq {L : Reg → ℝ} (C : Reg → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (hfeas : IsDemandFeasible L P) :
    ∃ zTilde : ℝ, continuousCCF L C zTilde = P :=
  exists_surrogateCCF_eq C zero_lt_one hP hfeas

end ContinuousCCFProps

end ContinuousCCF

/-! ### Section III-C: Closed-Form Continuous Solution and Optimality (Equation (15)) -/

section ContinuousSolution

/-- Closed-form continuous load-shedding allocation rule from a threshold `zTilde` (Equation
(15)): region `j` sheds `L j` when `C j ≤ ⌊zTilde⌋`, sheds
`L j * (zTilde - ⌊zTilde⌋)` when `⌊zTilde⌋ < C j ≤ ⌈zTilde⌉`, and sheds `0` otherwise. -/
@[expose] noncomputable def continuousSheddingSol {Reg : Type*} (L C : Reg → ℝ) (zTilde : ℝ)
    (j : Reg) : ℝ :=
  if C j ≤ (⌊zTilde⌋ : ℝ) then L j
  else if (⌊zTilde⌋ : ℝ) < C j ∧ C j ≤ (⌈zTilde⌉ : ℝ) then L j * (zTilde - (⌊zTilde⌋ : ℝ))
  else 0

/-- Definitional unfolding of `continuousSheddingSol`. -/
theorem continuousSheddingSol_def {Reg : Type*} (L C : Reg → ℝ) (zTilde : ℝ) (j : Reg) :
    continuousSheddingSol L C zTilde j =
      if C j ≤ (⌊zTilde⌋ : ℝ) then L j
      else if (⌊zTilde⌋ : ℝ) < C j ∧ C j ≤ (⌈zTilde⌉ : ℝ) then L j * (zTilde - (⌊zTilde⌋ : ℝ))
      else 0 :=
  rfl

@[simp]
theorem continuousSheddingSol_apply {Reg : Type*} (L C : Reg → ℝ) (zTilde : ℝ) (j : Reg) :
    continuousSheddingSol L C zTilde j =
      if C j ≤ (⌊zTilde⌋ : ℝ) then L j
      else if (⌊zTilde⌋ : ℝ) < C j ∧ C j ≤ (⌈zTilde⌉ : ℝ) then L j * (zTilde - (⌊zTilde⌋ : ℝ))
      else 0 :=
  rfl

private lemma ramp_one_sub_int_eq {m : ℤ} {z : ℝ} (hm_le : (m : ℝ) ≤ z)
    (hz_lt : z < (m : ℝ) + 1) (k : ℤ) :
    ramp 1 (z - (k : ℝ)) =
      if k ≤ m then 1 else if m < k ∧ (k : ℝ) ≤ (⌈z⌉ : ℝ) then z - (m : ℝ) else 0 := by
  by_cases hkm : k ≤ m
  · have hkm_r : (k : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hkm
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkm), ramp_of_nonneg (by linarith)]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkm h)]
    have hmk : m < k := lt_of_not_ge hkm
    rcases eq_or_lt_of_le hm_le with rfl | hlt
    · have hceil : ⌈(m : ℝ)⌉ = m := Int.ceil_intCast m
      have hnot : ¬(m < k ∧ (k : ℝ) ≤ (⌈(m : ℝ)⌉ : ℝ)) := by
        rw [hceil]; intro ⟨h1, h2⟩; exact h1.not_ge (Int.cast_le.mp h2)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
      have hm1_r : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 ≤ k from hmk)
      rcases eq_or_lt_of_le hm1_r with heq | hstrict
      · rw [← heq, sub_add_cancel_left, ramp_of_neg_of_le (by norm_num) (by norm_num)]
        norm_num
      · exact ramp_of_lt_neg zero_le_one (by linarith)
    · have hceil : ⌈z⌉ = m + 1 :=
        Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; exact hz_lt.le⟩
      have hm1 : m + 1 ≤ k := hmk
      rcases eq_or_lt_of_le hm1 with rfl | hgt
      · have hcond : m < m + 1 ∧ ((m + 1 : ℤ) : ℝ) ≤ (⌈z⌉ : ℝ) := by
          rw [hceil]; exact ⟨lt_add_one m, le_rfl⟩
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond), Int.cast_add, Int.cast_one]
        rw [ramp_of_neg_of_le (by linarith) (by linarith)]
        ring
      · have hnot : ¬(m < k ∧ (k : ℝ) ≤ (⌈z⌉ : ℝ)) := by
          rw [hceil]; intro ⟨_, h2⟩; exact hgt.not_ge (Int.cast_le.mp h2)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
        have hm2_r : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show m + 2 ≤ k by omega)
        exact ramp_of_lt_neg zero_le_one (by linarith)

/-- For integer-valued regional criticalities `C j = (C_int j : ℝ)`, the closed-form allocation rule
`continuousSheddingSol` (Equation (15)) coincides pointwise with `continuousCCFPart`
(Equation (14)). -/
theorem continuousSheddingSol_eq_continuousCCFPart {Reg : Type*} (L : Reg → ℝ)
    (C_int : Reg → ℤ) (zTilde : ℝ) (j : Reg) :
    continuousSheddingSol L (fun i ↦ (C_int i : ℝ)) zTilde j =
      continuousCCFPart L (fun i ↦ (C_int i : ℝ)) j zTilde := by
  rw [continuousSheddingSol_def, continuousCCFPart_def,
    ramp_one_sub_int_eq (Int.floor_le zTilde) (Int.lt_floor_add_one zTilde) (C_int j)]
  by_cases hkm : C_int j ≤ ⌊zTilde⌋
  · have hkm_r : (C_int j : ℝ) ≤ (⌊zTilde⌋ : ℝ) := Int.cast_le.mpr hkm
    simp [hkm, hkm_r]
  · have hkm_r : ¬(C_int j : ℝ) ≤ (⌊zTilde⌋ : ℝ) := fun h ↦ hkm (Int.cast_le.mp h)
    have hlt_z : ⌊zTilde⌋ < C_int j := lt_of_not_ge hkm
    have hlt_r : (⌊zTilde⌋ : ℝ) < (C_int j : ℝ) := Int.cast_lt.mpr hlt_z
    by_cases hceil : (C_int j : ℝ) ≤ (⌈zTilde⌉ : ℝ)
    · simp [hkm, hkm_r, hlt_z, hlt_r, hceil]
    · simp [hkm, hkm_r, hceil]

/-- Optimality of the closed-form continuous shedding rule (Section III-C, Equations (13)–(15)):
for nonnegative regional capacities `L` and integer-valued criticalities `C j = (C_int j : ℝ)`, any
root `zTilde` of `continuousCCF L (fun j ↦ (C_int j : ℝ)) zTilde = P` produces a continuous
priority-based load-shedding solution `continuousSheddingSol L (fun j ↦ (C_int j : ℝ)) zTilde`. -/
theorem isContinuousPriorityShedding_continuousSheddingSol {Reg : Type*} [Fintype Reg]
    {L : Reg → ℝ} {C_int : Reg → ℤ} {P zTilde : ℝ} (hL : ∀ j, 0 ≤ L j)
    (hroot : continuousCCF L (fun j ↦ (C_int j : ℝ)) zTilde = P) :
    IsContinuousPriorityShedding L (fun j ↦ (C_int j : ℝ)) P
      (continuousSheddingSol L (fun j ↦ (C_int j : ℝ)) zTilde) := by
  let C : Reg → ℝ := fun j ↦ (C_int j : ℝ)
  have hpart : ∀ j : Reg, continuousSheddingSol L C zTilde j = continuousCCFPart L C j zTilde :=
    continuousSheddingSol_eq_continuousCCFPart L C_int zTilde
  refine ⟨fun j ↦ ?_, ?_, fun j j' hj_lt hC_lt ↦ ?_⟩
  · rw [hpart j]
    exact ⟨continuousCCFPart_nonneg (hL j) C zTilde, continuousCCFPart_le (hL j) C zTilde⟩
  · rw [continuousCCF_def] at hroot
    exact (Finset.sum_congr rfl fun j _ ↦ hpart j).trans hroot
  · rw [hpart j] at hj_lt
    rw [hpart j']
    have hnot_le : ¬C j ≤ zTilde := fun hle ↦
      hj_lt.not_ge (by rw [continuousCCFPart_of_le L C hle])
    have hfloor_lt_r : (⌊zTilde⌋ : ℝ) < (C_int j : ℝ) :=
      lt_of_le_of_lt (Int.floor_le zTilde) (lt_of_not_ge hnot_le)
    have hfloor_lt : ⌊zTilde⌋ < C_int j := Int.cast_lt.mp hfloor_lt_r
    have hC_int_lt : C_int j < C_int j' := Int.cast_lt.mp hC_lt
    have hstep2 : ⌊zTilde⌋ + 2 ≤ C_int j' := by omega
    have hstep2_r : (⌊zTilde⌋ : ℝ) + 2 ≤ (C_int j' : ℝ) := by exact_mod_cast hstep2
    have hz_lt1 : zTilde < (⌊zTilde⌋ : ℝ) + 1 := Int.lt_floor_add_one zTilde
    exact continuousCCFPart_of_lt_sub_one L C (by dsimp [C]; linarith)

/-- Necessity of integer-valued criticalities in Equation (15): on a single region (`Reg = Fin 1`)
with capacity `L = ![2]`, non-integer criticality `C = ![1 / 2]`, and target shedding `P = 1`,
the root `zTilde = 0` satisfies `continuousCCF L C 0 = 1`, whereas `continuousSheddingSol L C 0`
evaluates to `![0]`, failing both `continuousCCFPart` agreement and
`IsContinuousPriorityShedding`. -/
theorem counterexample_continuousSheddingSol_non_int :
    let L : Fin 1 → ℝ := ![2]
    let C : Fin 1 → ℝ := ![1 / 2]
    let P : ℝ := 1
    let zTilde : ℝ := 0
    (∀ j, 0 < L j) ∧ 0 ≤ P ∧ IsDemandFeasible L P ∧
      continuousCCF L C zTilde = P ∧
      continuousSheddingSol L C zTilde 0 ≠ continuousCCFPart L C 0 zTilde ∧
      ¬IsContinuousPriorityShedding L C P (continuousSheddingSol L C zTilde) := by
  dsimp only
  have hL : ∀ j : Fin 1, 0 < (![2] : Fin 1 → ℝ) j := fun j ↦ by fin_cases j; norm_num
  have hfeas : IsDemandFeasible (![2] : Fin 1 → ℝ) 1 := by
    rw [isDemandFeasible_iff, Fin.sum_univ_one]; norm_num
  have hccf : continuousCCF (![2] : Fin 1 → ℝ) (![1 / 2] : Fin 1 → ℝ) 0 = 1 := by
    rw [continuousCCF_def, Fin.sum_univ_one, continuousCCFPart_def]
    simp only [Matrix.cons_val_zero, zero_sub]
    rw [ramp_of_neg_of_le (by norm_num) (by norm_num)]
    norm_num
  have hpart0 : continuousCCFPart (![2] : Fin 1 → ℝ) (![1 / 2] : Fin 1 → ℝ) 0 0 = 1 := by
    simpa [continuousCCF_def, Fin.sum_univ_one] using hccf
  have hsol0 : continuousSheddingSol (![2] : Fin 1 → ℝ) (![1 / 2] : Fin 1 → ℝ) 0 0 = 0 := by
    rw [continuousSheddingSol_def, Int.floor_zero, Int.ceil_zero]
    simp only [Int.cast_zero, Matrix.cons_val_zero]
    norm_num
  refine ⟨hL, zero_le_one, hfeas, hccf, ?_, ?_⟩
  · linarith
  · intro hprio
    have hsum := hprio.2.1
    rw [Fin.sum_univ_one, hsol0] at hsum
    norm_num at hsum

end ContinuousSolution

/-! ### Section V-C: Four-Region Continuous Load-Shedding Benchmark -/

section Section5Benchmark

/-- Regional maximum sheddable load capacities (`1.2` GW each) in the Section V-C four-region
continuous benchmark. -/
@[expose] noncomputable def sec5ContLoad : Fin 4 → ℝ := fun _ ↦ 6 / 5

/-- Integer regional criticalities `(1, 2, 2, 3)` in the Section V-C four-region continuous
benchmark. -/
@[expose] def sec5ContCritInt : Fin 4 → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3

/-- Section V-C four-region continuous benchmark (`P = 1.8` GW `= 9 / 5`, `zTilde = 1.25 = 5 / 4`):
`continuousCCF` attains `9 / 5` at `5 / 4`, `continuousSheddingSol` produces the exact regional
shedding allocation `(1.2, 0.3, 0.3, 0)` GW (`![6 / 5, 3 / 10, 3 / 10, 0]`), and this allocation
solves the continuous priority-based load-shedding problem `IsContinuousPriorityShedding`. -/
theorem sec5Cont_benchmark :
    let C : Fin 4 → ℝ := fun j ↦ (sec5ContCritInt j : ℝ)
    continuousCCF sec5ContLoad C (5 / 4) = 9 / 5 ∧
      continuousSheddingSol sec5ContLoad C (5 / 4) = ![6 / 5, 3 / 10, 3 / 10, 0] ∧
      IsContinuousPriorityShedding sec5ContLoad C (9 / 5) ![6 / 5, 3 / 10, 3 / 10, 0] := by
  dsimp only
  have hccf : continuousCCF sec5ContLoad (fun j ↦ (sec5ContCritInt j : ℝ)) (5 / 4) = 9 / 5 := by
    rw [continuousCCF_def, Fin.sum_univ_four]
    simp only [continuousCCFPart_def, sec5ContLoad, sec5ContCritInt, Int.cast_one, Int.cast_ofNat]
    rw [ramp_of_nonneg (by norm_num), ramp_of_neg_of_le (by norm_num) (by norm_num),
      ramp_of_lt_neg zero_le_one (by norm_num)]
    norm_num
  have hsol :
      continuousSheddingSol sec5ContLoad (fun j ↦ (sec5ContCritInt j : ℝ)) (5 / 4) =
        ![6 / 5, 3 / 10, 3 / 10, 0] := by
    ext j
    rw [continuousSheddingSol_eq_continuousCCFPart]
    fin_cases j <;>
      simp only [continuousCCFPart_def, sec5ContLoad, sec5ContCritInt, Int.cast_one,
        Int.cast_ofNat]
    · rw [ramp_of_nonneg (by norm_num)]; norm_num
    · rw [ramp_of_neg_of_le (by norm_num) (by norm_num)]; norm_num
    · rw [ramp_of_neg_of_le (by norm_num) (by norm_num)]; norm_num
    · rw [ramp_of_lt_neg zero_le_one (by norm_num)]; norm_num
  have hL : ∀ j : Fin 4, 0 ≤ sec5ContLoad j := fun _ ↦ by
    simp only [sec5ContLoad]; norm_num
  refine ⟨hccf, hsol, ?_⟩
  rw [← hsol]
  exact isContinuousPriorityShedding_continuousSheddingSol hL hccf

end Section5Benchmark

end Papers.arxiv_2412_18033

end
