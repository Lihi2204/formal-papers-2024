module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, "Connections between Bressan's
   Mixing Conjecture, the Branched Optimal Transport and Combinatorial Optimization",
   arXiv:2403.02433, https://arxiv.org/abs/2403.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02433.Bressan1D

/-!
# Source Counterexample Witnesses (`arxiv_2403_02433`)

Compiling counterexample witnesses documenting the large-`ε` boundary omission in Lemma 2.1
(`Bressan.tex`) and Problem 1 (`OT.tex`) of Bohan Zhou, *Connections between Bressan's Mixing
Conjecture, the Branched Optimal Transport and Combinatorial Optimization* (`arXiv:2403.02433v1`).

## Main declarations

* `Papers.arxiv_2403_02433.bressan_large_eps_counterexample`: exhibits
  `ρ₀ = terminalDensity (1 / 2)` satisfying `IsBinaryDensity ρ₀` and
  `IsKappaMixed ρ₀ (1 / 3) (3 / 4)` together with the empty sorting plan `plan : SortingPlan ρ₀`
  having `plan.totalCost = 0` and `plan.mongeCost = 0`, refuting any positive
  `C * |Real.log (3 / 4)|` lower bound when `ε` is not constrained to be small relative to `κ`.

## Source correspondence

* `Bressan.tex` (Lemma 2.1, lines 56–69) and `OT.tex` (Problem 1, lines 25–39); see
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2403_02433

/-- Counterexample showing that without a small-scale bound on `ε` relative to `κ`,
`IsBinaryDensity ρ₀` and `IsKappaMixed ρ₀ κ ε` allow the already-sorted terminal density
`terminalDensity (1 / 2)` at `κ = 1 / 3`, `ε = 3 / 4`, which admits an empty `SortingPlan` of
zero total and Monge cost while `C * |Real.log (3 / 4)| > 0` for every `C > 0`. -/
theorem bressan_large_eps_counterexample :
    IsBinaryDensity (terminalDensity (1 / 2)) ∧
      IsKappaMixed (terminalDensity (1 / 2)) (1 / 3) (3 / 4) ∧
      ∃ plan : SortingPlan (terminalDensity (1 / 2)),
        plan.totalCost = 0 ∧
        plan.mongeCost = 0 ∧
        ∀ C : ℝ, 0 < C → plan.totalCost < C * |Real.log (3 / 4)| := by
  let ρ₀ := terminalDensity (1 / 2)
  change IsBinaryDensity ρ₀ ∧
    IsKappaMixed ρ₀ (1 / 3) (3 / 4) ∧
    ∃ plan : SortingPlan ρ₀,
      plan.totalCost = 0 ∧
      plan.mongeCost = 0 ∧
      ∀ C : ℝ, 0 < C → plan.totalCost < C * |Real.log (3 / 4)|
  have hbin : IsBinaryDensity ρ₀ := terminalDensity_isBinaryDensity (1 / 2)
  have hmass : densityMass ρ₀ = 1 / 2 :=
    densityMass_terminalDensity (by norm_num) (by norm_num)
  have hmix : IsKappaMixed ρ₀ (1 / 3) (3 / 4) := by
    rw [isKappaMixed_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun y hy ↦ ?_⟩
    rcases hy with ⟨hy0, hy1⟩
    have hle : y ≤ y + 3 / 4 := by linarith
    have heq : ρ₀ = Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
      ext x; simp [ρ₀, terminalDensity_apply, Set.indicator_apply]; norm_num
    have hint : (∫ x in y..(y + 3 / 4), ρ₀ x) = y + 1 / 4 := by
      have hae : (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume.restrict
          (Set.Ioc y (y + 3 / 4))]
          (Set.Ioo (1 / 2 : ℝ) (y + 3 / 4)).indicator (fun _ ↦ (1 : ℝ)) := by
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (y + 3 / 4))
        by_contra hnot; simp only [Set.mem_singleton_iff] at hnot; apply hx.1
        have hlt_y : x < y + 3 / 4 := lt_of_le_of_ne hx.2.2 hnot
        have hlt1 : x < 1 := by linarith
        simp only [Set.indicator_apply, mem_Ioo, hlt_y, hlt1, and_true]
      rw [heq, intervalIntegral.integral_of_le hle, integral_congr_ae hae,
        integral_indicator measurableSet_Ioo, integral_const,
        Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Set.Ioo (1 / 2 : ℝ) (y + 3 / 4) ∩ Set.Ioc y (y + 3 / 4) =
          Set.Ioo (1 / 2 : ℝ) (y + 3 / 4) := by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
        exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨by linarith, h2.le⟩⟩⟩
      rw [hinter, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hint]
    constructor <;> linarith
  let plan : SortingPlan ρ₀ :=
    { steps := []
      valid := hbin
      terminal_ae := by
        rw [hmass]
        exact Filter.EventuallyEq.rfl }
  refine ⟨hbin, hmix, plan, rfl, by rw [plan.mongeCost_eq_totalCost]; rfl, fun C hC ↦ ?_⟩
  have hlog : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have habs : 0 < |Real.log (3 / 4 : ℝ)| := abs_pos.mpr hlog.ne
  change (0 : ℝ) < C * |Real.log (3 / 4 : ℝ)|
  exact mul_pos hC habs

end Papers.arxiv_2403_02433
