module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Tobias Seidel, Karl-Heinz Küfer, "Multicriteria Adjustable Regret Robust
   Optimization for Building Energy Supply Design", arXiv:2407.17833,
   https://arxiv.org/abs/2407.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17833.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Monotonicity and Carbon-Constrained Benchmark Properties

This module formalizes structural monotonicity and benchmark-comparison properties for the
two-stage adjustable regret robust optimization model from `arXiv:2407.17833` under standard Lean
axioms:

- **Monotonicity in the carbon limit and uncertainty radius**: antitonicity of second-stage regret,
  worst-case regret, and optimal worst-case regret `optRegretVal` with respect to the carbon limit
  `c` (`optRegretVal_antitone_carbon`), and monotonicity of worst-case and optimal regret with
  respect to uncertainty-set inclusion `uncertSet α₁ ⊆ uncertSet α₂` (`optRegretVal_mono_alpha`,
  `optCarbonRegretVal_mono_alpha`).
- **Carbon-constrained benchmark comparison**: dominance of carbon-constrained regret over
  unconstrained-benchmark regret (`secondStageCarbonRegret_le_secondStageRegret`,
  `worstCaseCarbonRegret_le_worstCaseRegret`, `optCarbonRegretVal_le_optRegretVal`), and alignment
  of minimal carbon emissions with minimal carbon-constrained regret when the carbon-feasible
  pair is unique (`isMinOn_co2_and_carbonRegret_of_unique_feasible`).
- **Concrete non-vacuity benchmarks**: concrete 2-stage problems `benchmarkEnergyProblem` and
  `benchmarkUniqueCarbonProblem` witnessing joint satisfiability of the monotonicity and
  unique-carbon-minimum hypotheses.

## Main declarations

- `secondStageRegret_antitone_carbon`, `worstCaseRegret_antitone_carbon`,
  `optRegretVal_antitone_carbon`.
- `worstCaseRegret_mono_alpha`, `optRegretVal_mono_alpha`, `worstCaseCarbonRegret_mono_alpha`,
  `optCarbonRegretVal_mono_alpha`.
- `secondStageCarbonRegret_le_secondStageRegret`, `worstCaseCarbonRegret_le_worstCaseRegret`,
  `optCarbonRegretVal_le_optRegretVal`, `isMinOn_co2_and_carbonRegret_of_unique_feasible`.

## Source correspondence

Formalizes Section 4.4 (`paper.tex`, lines 452–454 and 521–534) of `arXiv:2407.17833`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17833

open scoped Matrix

section OrderHelpers

private theorem csInf_le_csInf_of_forall_exists {S₁ S₂ : Set ℝ} (hne₁ : S₁.Nonempty)
    (hbdd₂ : BddBelow S₂) (hle : ∀ x ∈ S₁, ∃ y ∈ S₂, y ≤ x) : sInf S₂ ≤ sInf S₁ :=
  le_csInf hne₁ fun x hx ↦ let ⟨_y, hy, hyx⟩ := hle x hx; le_trans (csInf_le hbdd₂ hy) hyx

private theorem csSup_le_csSup_of_forall_exists {S₁ S₂ : Set ℝ} (hne₂ : S₂.Nonempty)
    (hbdd₁ : BddAbove S₁) (hle : ∀ y ∈ S₂, ∃ x ∈ S₁, y ≤ x) : sSup S₂ ≤ sSup S₁ :=
  csSup_le hne₂ fun y hy ↦ let ⟨_x, hx, hyx⟩ := hle y hy; le_trans hyx (le_csSup hbdd₁ hx)

end OrderHelpers

/-! ### Monotonicity and carbon-constrained benchmark properties -/

section MonotonicityAndBenchmarks

variable {m nd ns np : ℕ}

/-- Antitonicity of `secondStageRegret` in the carbon limit `c`: relaxing `c₁ ≤ c₂` enlarges the
second-stage carbon-feasible set and cannot increase second-stage minimum regret. -/
theorem secondStageRegret_antitone_carbon {prob : TwoStageEnergyProblem m nd ns np}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {p : Fin np → ℝ} {d : Fin nd → ℝ}
    (hne : {s | IsCarbonFeasible prob c₁ d s}.Nonempty)
    (hbdd : BddBelow ((costRegret prob p d ·) '' {s | IsCarbonFeasible prob c₂ d s})) :
    secondStageRegret prob c₂ p d ≤ secondStageRegret prob c₁ p d :=
  csInf_le_csInf hbdd (hne.image _) (Set.image_mono fun _ hs ↦ hs.mono_carbon hc)

/-- Antitonicity of `worstCaseRegret` in the carbon limit `c`. -/
theorem worstCaseRegret_antitone_carbon {prob : TwoStageEnergyProblem m nd ns np}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {α : ℝ} {d : Fin nd → ℝ}
    (hne_U : (prob.uncertSet α).Nonempty)
    (hne_s : {s | IsCarbonFeasible prob c₁ d s}.Nonempty)
    (hbdd_s : ∀ p ∈ prob.uncertSet α,
      BddBelow ((costRegret prob p d ·) '' {s | IsCarbonFeasible prob c₂ d s}))
    (hbdd_p : BddAbove ((fun p ↦ secondStageRegret prob c₁ p d) '' prob.uncertSet α)) :
    worstCaseRegret prob α c₂ d ≤ worstCaseRegret prob α c₁ d :=
  csSup_le_csSup_of_forall_exists (hne_U.image _) hbdd_p fun _ ⟨p, hp, h⟩ ↦
    ⟨_, ⟨p, hp, rfl⟩, h ▸ secondStageRegret_antitone_carbon hc hne_s (hbdd_s p hp)⟩

/-- Antitonicity of the optimal worst-case cost regret `optRegretVal` in the carbon limit `c`:
for `c₁ ≤ c₂`, `optRegretVal prob α c₂ ≤ optRegretVal prob α c₁`. -/
theorem optRegretVal_antitone_carbon {prob : TwoStageEnergyProblem m nd ns np}
    {α c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hne_U : (prob.uncertSet α).Nonempty)
    (hne_d : {d | IsFirstStageCarbonFeasible prob c₁ d}.Nonempty)
    (hne_s : ∀ d, IsFirstStageCarbonFeasible prob c₁ d →
      {s | IsCarbonFeasible prob c₁ d s}.Nonempty)
    (hbdd_s : ∀ d, IsFirstStageCarbonFeasible prob c₁ d → ∀ p ∈ prob.uncertSet α,
      BddBelow ((costRegret prob p d ·) '' {s | IsCarbonFeasible prob c₂ d s}))
    (hbdd_p : ∀ d, IsFirstStageCarbonFeasible prob c₁ d →
      BddAbove ((fun p ↦ secondStageRegret prob c₁ p d) '' prob.uncertSet α))
    (hbdd_d : BddBelow ((worstCaseRegret prob α c₂ ·) ''
      {d | IsFirstStageCarbonFeasible prob c₂ d})) :
    optRegretVal prob α c₂ ≤ optRegretVal prob α c₁ :=
  csInf_le_csInf_of_forall_exists (hne_d.image _) hbdd_d fun _ ⟨d, hd, h⟩ ↦
    ⟨_, ⟨d, hd.mono_carbon hc, rfl⟩,
      h ▸ worstCaseRegret_antitone_carbon hc hne_U (hne_s d hd) (hbdd_s d hd) (hbdd_p d hd)⟩

/-- Monotonicity of `worstCaseRegret` with respect to uncertainty set inclusion
`prob.uncertSet α₁ ⊆ prob.uncertSet α₂`. -/
theorem worstCaseRegret_mono_alpha {prob : TwoStageEnergyProblem m nd ns np}
    {α₁ α₂ c : ℝ} (hsub : prob.uncertSet α₁ ⊆ prob.uncertSet α₂) {d : Fin nd → ℝ}
    (hne_U : (prob.uncertSet α₁).Nonempty)
    (hbdd_p : BddAbove ((fun p ↦ secondStageRegret prob c p d) '' prob.uncertSet α₂)) :
    worstCaseRegret prob α₁ c d ≤ worstCaseRegret prob α₂ c d :=
  csSup_le_csSup hbdd_p (hne_U.image _) (Set.image_mono hsub)

/-- Monotonicity of the optimal worst-case cost regret `optRegretVal` with respect to uncertainty
set inclusion `prob.uncertSet α₁ ⊆ prob.uncertSet α₂`. -/
theorem optRegretVal_mono_alpha {prob : TwoStageEnergyProblem m nd ns np}
    {α₁ α₂ c : ℝ} (hsub : prob.uncertSet α₁ ⊆ prob.uncertSet α₂)
    (hne_U : (prob.uncertSet α₁).Nonempty)
    (hne_d : {d | IsFirstStageCarbonFeasible prob c d}.Nonempty)
    (hbdd_p : ∀ d, IsFirstStageCarbonFeasible prob c d →
      BddAbove ((fun p ↦ secondStageRegret prob c p d) '' prob.uncertSet α₂))
    (hbdd_d : BddBelow ((worstCaseRegret prob α₁ c ·) ''
      {d | IsFirstStageCarbonFeasible prob c d})) :
    optRegretVal prob α₁ c ≤ optRegretVal prob α₂ c :=
  csInf_le_csInf_of_forall_exists (hne_d.image _) hbdd_d fun _ ⟨d, hd, h⟩ ↦
    ⟨_, ⟨d, hd, rfl⟩, h ▸ worstCaseRegret_mono_alpha hsub hne_U (hbdd_p d hd)⟩

/-- Monotonicity of `worstCaseCarbonRegret` with respect to uncertainty set inclusion
`prob.uncertSet α₁ ⊆ prob.uncertSet α₂`. -/
theorem worstCaseCarbonRegret_mono_alpha {prob : TwoStageEnergyProblem m nd ns np}
    {α₁ α₂ c : ℝ} (hsub : prob.uncertSet α₁ ⊆ prob.uncertSet α₂) {d : Fin nd → ℝ}
    (hne_U : (prob.uncertSet α₁).Nonempty)
    (hbdd_p : BddAbove ((fun p ↦ secondStageCarbonRegret prob c p d) '' prob.uncertSet α₂)) :
    worstCaseCarbonRegret prob α₁ c d ≤ worstCaseCarbonRegret prob α₂ c d :=
  csSup_le_csSup hbdd_p (hne_U.image _) (Set.image_mono hsub)

/-- Monotonicity of `optCarbonRegretVal` with respect to uncertainty set inclusion
`prob.uncertSet α₁ ⊆ prob.uncertSet α₂`. -/
theorem optCarbonRegretVal_mono_alpha {prob : TwoStageEnergyProblem m nd ns np}
    {α₁ α₂ c : ℝ} (hsub : prob.uncertSet α₁ ⊆ prob.uncertSet α₂)
    (hne_U : (prob.uncertSet α₁).Nonempty)
    (hne_d : {d | IsFirstStageCarbonFeasible prob c d}.Nonempty)
    (hbdd_p : ∀ d, IsFirstStageCarbonFeasible prob c d →
      BddAbove ((fun p ↦ secondStageCarbonRegret prob c p d) '' prob.uncertSet α₂))
    (hbdd_d : BddBelow ((worstCaseCarbonRegret prob α₁ c ·) ''
      {d | IsFirstStageCarbonFeasible prob c d})) :
    optCarbonRegretVal prob α₁ c ≤ optCarbonRegretVal prob α₂ c :=
  csInf_le_csInf_of_forall_exists (hne_d.image _) hbdd_d fun _ ⟨d, hd, h⟩ ↦
    ⟨_, ⟨d, hd, rfl⟩, h ▸ worstCaseCarbonRegret_mono_alpha hsub hne_U (hbdd_p d hd)⟩

/-- Comparing against carbon-feasible benchmarks reduces second-stage minimum regret. -/
theorem secondStageCarbonRegret_le_secondStageRegret {prob : TwoStageEnergyProblem m nd ns np}
    {c : ℝ} {p : Fin np → ℝ} {d : Fin nd → ℝ}
    (hbdd_bench : BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
      {z | IsPairFeasible prob z.1 z.2}))
    (hne_bench : {z : (Fin nd → ℝ) × (Fin ns → ℝ) | IsCarbonFeasible prob c z.1 z.2}.Nonempty)
    (hne_s : {s | IsCarbonFeasible prob c d s}.Nonempty)
    (hbdd_s : BddBelow ((carbonConstrainedRegret prob c p d ·) ''
      {s | IsCarbonFeasible prob c d s})) :
    secondStageCarbonRegret prob c p d ≤ secondStageRegret prob c p d :=
  csInf_le_csInf_of_forall_exists (hne_s.image _) hbdd_s fun _ ⟨s, hs, h⟩ ↦
    ⟨_, ⟨s, hs, rfl⟩, h ▸ carbonConstrainedRegret_le_costRegret hbdd_bench hne_bench⟩

/-- Comparing against carbon-feasible benchmarks reduces worst-case regret. -/
theorem worstCaseCarbonRegret_le_worstCaseRegret {prob : TwoStageEnergyProblem m nd ns np}
    {α c : ℝ} {d : Fin nd → ℝ} (hne_U : (prob.uncertSet α).Nonempty)
    (hbdd_bench : ∀ p ∈ prob.uncertSet α,
      BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
        {z | IsPairFeasible prob z.1 z.2}))
    (hne_bench : {z : (Fin nd → ℝ) × (Fin ns → ℝ) | IsCarbonFeasible prob c z.1 z.2}.Nonempty)
    (hne_s : {s | IsCarbonFeasible prob c d s}.Nonempty)
    (hbdd_s : ∀ p ∈ prob.uncertSet α,
      BddBelow ((carbonConstrainedRegret prob c p d ·) '' {s | IsCarbonFeasible prob c d s}))
    (hbdd_p : BddAbove ((fun p ↦ secondStageRegret prob c p d) '' prob.uncertSet α)) :
    worstCaseCarbonRegret prob α c d ≤ worstCaseRegret prob α c d :=
  csSup_le_csSup_of_forall_exists (hne_U.image _) hbdd_p fun _ ⟨p, hp, h⟩ ↦
    ⟨_, ⟨p, hp, rfl⟩,
      h ▸ secondStageCarbonRegret_le_secondStageRegret (hbdd_bench p hp) hne_bench hne_s
        (hbdd_s p hp)⟩

/-- Comparing against carbon-feasible benchmarks reduces optimal worst-case regret. -/
theorem optCarbonRegretVal_le_optRegretVal {prob : TwoStageEnergyProblem m nd ns np} {α c : ℝ}
    (hne_U : (prob.uncertSet α).Nonempty)
    (hne_d : {d | IsFirstStageCarbonFeasible prob c d}.Nonempty)
    (hbdd_bench : ∀ p ∈ prob.uncertSet α,
      BddBelow ((fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.costs p z.1 z.2) ''
        {z | IsPairFeasible prob z.1 z.2}))
    (hne_bench : {z : (Fin nd → ℝ) × (Fin ns → ℝ) | IsCarbonFeasible prob c z.1 z.2}.Nonempty)
    (hne_s : ∀ d, IsFirstStageCarbonFeasible prob c d →
      {s | IsCarbonFeasible prob c d s}.Nonempty)
    (hbdd_s : ∀ d, IsFirstStageCarbonFeasible prob c d → ∀ p ∈ prob.uncertSet α,
      BddBelow ((carbonConstrainedRegret prob c p d ·) '' {s | IsCarbonFeasible prob c d s}))
    (hbdd_p : ∀ d, IsFirstStageCarbonFeasible prob c d →
      BddAbove ((fun p ↦ secondStageRegret prob c p d) '' prob.uncertSet α))
    (hbdd_d : BddBelow ((worstCaseCarbonRegret prob α c ·) ''
      {d | IsFirstStageCarbonFeasible prob c d})) :
    optCarbonRegretVal prob α c ≤ optRegretVal prob α c :=
  csInf_le_csInf_of_forall_exists (hne_d.image _) hbdd_d fun _ ⟨d, hd, h⟩ ↦
    ⟨_, ⟨d, hd, rfl⟩, h ▸ worstCaseCarbonRegret_le_worstCaseRegret hne_U hbdd_bench hne_bench
      (hne_s d hd) (hbdd_s d hd) (hbdd_p d hd)⟩

private lemma worstCaseCarbonRegret_eq_zero_of_sec {prob : TwoStageEnergyProblem m nd ns np}
    {α c : ℝ} {d : Fin nd → ℝ} (hsec : ∀ p, secondStageCarbonRegret prob c p d = 0) :
    worstCaseCarbonRegret prob α c d = 0 := by
  rw [worstCaseCarbonRegret_def]; simp only [hsec]
  by_cases hne : (prob.uncertSet α).Nonempty
  · rw [hne.image_const, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-- Sufficient condition under which minimal carbon emissions and minimal carbon-constrained regret
coincide: when `(dStar, sStar)` is the unique carbon-feasible pair at carbon limit `c`, `(dStar,
sStar)` minimizes total carbon emissions `prob.co2` over all pair-feasible `(d, s)` and `dStar`
minimizes `worstCaseCarbonRegret prob α c` (achieving zero regret) over all first-stage
carbon-feasible designs. -/
theorem isMinOn_co2_and_carbonRegret_of_unique_feasible
    {prob : TwoStageEnergyProblem m nd ns np} {α c : ℝ} {dStar : Fin nd → ℝ} {sStar : Fin ns → ℝ}
    (hfeas : IsCarbonFeasible prob c dStar sStar)
    (huniq : ∀ d' s', IsCarbonFeasible prob c d' s' → d' = dStar ∧ s' = sStar) :
    IsMinOn (fun z : (Fin nd → ℝ) × (Fin ns → ℝ) ↦ prob.co2 z.1 z.2)
      {z | IsPairFeasible prob z.1 z.2} (dStar, sStar) ∧
    IsMinOn (worstCaseCarbonRegret prob α c)
      {d' | IsFirstStageCarbonFeasible prob c d'} dStar := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d', s'⟩ hz
    rcases le_or_gt (prob.co2 d' s') c with hle | hgt
    · obtain ⟨rfl, rfl⟩ := huniq d' s' ⟨hz, hle⟩; exact le_rfl
    · exact le_trans hfeas.2 hgt.le
  · have hminCost : ∀ p, minCostCarbon prob c p = prob.costs p dStar sStar := fun p ↦ by
      have hset : {z : (Fin nd → ℝ) × (Fin ns → ℝ) | IsCarbonFeasible prob c z.1 z.2} =
          {(dStar, sStar)} := by
        ext ⟨d', s'⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨huniq d' s', by rintro ⟨rfl, rfl⟩; exact hfeas⟩
      rw [minCostCarbon_def, hset, Set.image_singleton, csInf_singleton]
    have hwc_star : worstCaseCarbonRegret prob α c dStar = 0 :=
      worstCaseCarbonRegret_eq_zero_of_sec fun p ↦ by
        have hset : {s' | IsCarbonFeasible prob c dStar s'} = {sStar} := by
          ext s'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun hs' ↦ (huniq dStar s' hs').2, by rintro rfl; exact hfeas⟩
        rw [secondStageCarbonRegret_def, hset, Set.image_singleton,
          carbonConstrainedRegret_def, hminCost p, sub_self, csInf_singleton]
    intro d' _hd'
    change worstCaseCarbonRegret prob α c dStar ≤ worstCaseCarbonRegret prob α c d'
    rw [hwc_star]
    by_cases heq : d' = dStar
    · subst heq; exact hwc_star.ge
    · have hempty : {s' | IsCarbonFeasible prob c d' s'} = ∅ := by
        ext s'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hs' ↦ heq (huniq d' s' hs').1
      exact (worstCaseCarbonRegret_eq_zero_of_sec fun p ↦ by
        rw [secondStageCarbonRegret_def, hempty, Set.image_empty, Real.sInf_empty]).ge

end MonotonicityAndBenchmarks

/-! ### Benchmark instantiation and non-vacuity checks -/

section BenchmarkChecks

private def benchmarkEnergyProblem : TwoStageEnergyProblem 2 2 2 2 where
  A := Matrix.of ![![-1, 0], ![-1, 0]]
  B := Matrix.of ![![-1, -1], ![1, 0]]
  rhs := ![-1, 0]
  costs p d s := p 0 * (2 * d 0 + d 1) + p 1 * (s 0 + 100 * s 1)
  co2Inv d := 3 * d 0 + 5 * d 1
  co2Op _d s := s 0
  uncertSet α := {p : Fin 2 → ℝ | ∀ i, 1 - α ≤ p i ∧ p i ≤ 1 + α}

private lemma benchmark_pairFeasible_iff (d s : Fin 2 → ℝ) :
    IsPairFeasible benchmarkEnergyProblem d s ↔
      1 ≤ d 0 + s 0 + s 1 ∧ s 0 ≤ d 0 ∧ 0 ≤ d 0 ∧ 0 ≤ d 1 ∧ 0 ≤ s 0 ∧ 0 ≤ s 1 := by
  simp only [isPairFeasible_iff, benchmarkEnergyProblem, Pi.le_def, Fin.forall_fin_two,
    Pi.add_apply, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hs⟩; exact ⟨by linarith, by linarith, hd.1, hd.2, hs.1, hs.2⟩
  · rintro ⟨h1, h2, hd0, hd1, hs0, hs1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨hd0, hd1⟩, ⟨hs0, hs1⟩⟩

private lemma benchmark_backup_feasible {c : ℝ} {d : Fin 2 → ℝ}
    (hd : IsFirstStageCarbonFeasible benchmarkEnergyProblem c d) :
    IsCarbonFeasible benchmarkEnergyProblem c d ![0, 1] := by
  have hd0 : 0 ≤ d 0 := hd.1 0
  refine ⟨(benchmark_pairFeasible_iff d ![0, 1]).mpr ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith, by linarith, hd0, hd.1 1, le_rfl, zero_le_one⟩
  · simpa [co2_apply, benchmarkEnergyProblem] using hd.2

private lemma benchmark_costs_nonneg {p d s : Fin 2 → ℝ} (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1)
    (hz : IsPairFeasible benchmarkEnergyProblem d s) :
    0 ≤ benchmarkEnergyProblem.costs p d s := by
  obtain ⟨_, _, hd0, hd1, hs0, hs1⟩ := (benchmark_pairFeasible_iff d s).mp hz
  change 0 ≤ p 0 * (2 * d 0 + d 1) + p 1 * (s 0 + 100 * s 1); positivity

private lemma benchmark_secRegret_bddBelow {c : ℝ} {p : Fin 2 → ℝ} (hp0 : 0 ≤ p 0) (hp1 : 0 ≤ p 1)
    (d : Fin 2 → ℝ) : BddBelow ((costRegret benchmarkEnergyProblem p d ·) ''
      {s | IsCarbonFeasible benchmarkEnergyProblem c d s}) :=
  ⟨0, fun _ ⟨_s, hs, h⟩ ↦ h ▸ costRegret_nonneg hs.1
    ⟨0, fun _ ⟨⟨_d', _s'⟩, hz, h'⟩ ↦ h' ▸ benchmark_costs_nonneg hp0 hp1 hz⟩⟩

private lemma benchmark_secRegret_bddAbove {α c : ℝ} (hα : α ≤ 1) {d : Fin 2 → ℝ}
    (hd : IsFirstStageCarbonFeasible benchmarkEnergyProblem c d) :
    BddAbove ((fun p ↦ secondStageRegret benchmarkEnergyProblem c p d) ''
      benchmarkEnergyProblem.uncertSet α) := by
  refine ⟨(1 + α) * (2 * d 0 + d 1) + (1 + α) * 100, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp' := Set.mem_ofPred_eq.mp hp
  have hp0 : 0 ≤ p 0 := by linarith [(hp' 0).1]
  have hp1 : 0 ≤ p 1 := by linarith [(hp' 1).1]
  have hs := benchmark_backup_feasible hd
  have hmin : 0 ≤ minCost benchmarkEnergyProblem p := le_csInf ⟨_, ⟨(d, ![0, 1]), hs.1, rfl⟩⟩
    fun _ ⟨⟨_d', _s'⟩, hz, h⟩ ↦ h ▸ benchmark_costs_nonneg hp0 hp1 hz
  have hinf : secondStageRegret benchmarkEnergyProblem c p d ≤
      costRegret benchmarkEnergyProblem p d ![0, 1] :=
    csInf_le (benchmark_secRegret_bddBelow hp0 hp1 d) ⟨![0, 1], hs, rfl⟩
  rw [costRegret_def] at hinf
  change secondStageRegret benchmarkEnergyProblem c p d ≤
    p 0 * (2 * d 0 + d 1) + p 1 * ((0 : ℝ) + 100 * 1) - minCost benchmarkEnergyProblem p at hinf
  have hd0 : 0 ≤ d 0 := hd.1 0; have hd1 : 0 ≤ d 1 := hd.1 1
  have hmul0 := mul_le_mul_of_nonneg_right (hp' 0).2 (by linarith : 0 ≤ 2 * d 0 + d 1)
  have hmul1 : p 1 * 100 ≤ (1 + α) * 100 := mul_le_mul_of_nonneg_right (hp' 1).2 (by norm_num)
  linarith

private lemma benchmark_optRegretVal_antitone_check :
    optRegretVal benchmarkEnergyProblem (1 / 2) 6 ≤
      optRegretVal benchmarkEnergyProblem (1 / 2) 3 := by
  refine optRegretVal_antitone_carbon (by norm_num)
    ⟨![1, 1], Set.mem_ofPred_eq.mpr fun i ↦ by fin_cases i <;> norm_num⟩
    ⟨![1, 0], (isFirstStageCarbonFeasible_iff).mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by dsimp only [benchmarkEnergyProblem]; norm_num⟩⟩
    (fun _d hd ↦ ⟨![0, 1], benchmark_backup_feasible hd⟩)
    (fun d _hd p hp ↦ let hp' := Set.mem_ofPred_eq.mp hp
      benchmark_secRegret_bddBelow (by linarith [(hp' 0).1]) (by linarith [(hp' 1).1]) d)
    (fun _d hd ↦ benchmark_secRegret_bddAbove (by norm_num) hd) ⟨0, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  dsimp only; rw [worstCaseRegret_def]
  refine le_csSup_of_le (benchmark_secRegret_bddAbove (by norm_num) hd)
    ⟨![1, 1], Set.mem_ofPred_eq.mpr fun i ↦ by fin_cases i <;> norm_num, rfl⟩
    (le_csInf ⟨_, ⟨![0, 1], benchmark_backup_feasible hd, rfl⟩⟩ fun _ ⟨s', hs', h⟩ ↦
      h ▸ costRegret_nonneg hs'.1 ⟨0, fun _ ⟨⟨_d', _s''⟩, hz, h'⟩ ↦
        h' ▸ benchmark_costs_nonneg (by norm_num) (by norm_num) hz⟩)

private def benchmarkUniqueCarbonProblem : TwoStageEnergyProblem 2 2 2 2 where
  A := Matrix.of ![![-1, 0], ![-1, 0]]
  B := Matrix.of ![![-1, -1], ![1, 0]]
  rhs := ![-1, 0]
  costs p d s := p 0 * (2 * d 0 + d 1) + p 1 * (s 0 + 4 * s 1)
  co2Inv d := 3 * d 0 + 5 * d 1
  co2Op _d s := s 0 + 4 * s 1
  uncertSet α := {p : Fin 2 → ℝ | ∀ i, 1 - α ≤ p i ∧ p i ≤ 1 + α}

private lemma benchmark_uniqueCarbon_check :
    IsMinOn (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ benchmarkUniqueCarbonProblem.co2 z.1 z.2)
      {z | IsPairFeasible benchmarkUniqueCarbonProblem z.1 z.2} (![1 / 2, 0], ![1 / 2, 0]) ∧
    IsMinOn (worstCaseCarbonRegret benchmarkUniqueCarbonProblem (1 / 2) 2)
      {d' | IsFirstStageCarbonFeasible benchmarkUniqueCarbonProblem 2 d'} ![1 / 2, 0] := by
  refine isMinOn_co2_and_carbonRegret_of_unique_feasible ?_ ?_
  · refine ⟨(isPairFeasible_iff).mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;>
        simp [benchmarkUniqueCarbonProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · simp only [co2_apply, benchmarkUniqueCarbonProblem, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  · intro d' s' hfeas
    have hpair := hfeas.1
    simp only [isPairFeasible_iff, benchmarkUniqueCarbonProblem, Pi.le_def, Fin.forall_fin_two,
      Pi.add_apply, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hpair
    obtain ⟨⟨h1, h2⟩, ⟨hd0, hd1⟩, ⟨hs0, hs1⟩⟩ := hpair
    have hco2 := hfeas.2; simp only [co2_apply, benchmarkUniqueCarbonProblem] at hco2
    constructor <;> ext i <;> fin_cases i <;> simp <;> linarith

end BenchmarkChecks

end Papers.arxiv_2407_17833
