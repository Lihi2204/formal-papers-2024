module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16452.PriorElicitationAndFDR

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp

/-!
# Principal's Utility and Maximin Optimality

This module formalizes Section 3.4 (`\label{SecMain:maximin_optimality}`, `main.tex:1353-1496`)
of Shi, Bates, and Wainwright (`arXiv:2412.16452v1`), characterizing maximin-optimal approval
thresholds via the worst-case Bayes FDR bound `\widetilde{\Psi}(\tau)`:

1. Principal's expected utility `principalUtility` (`\mathcal{V}(\tau; \mathbb{Q})`),
   worst-case utility `worstCasePrincipalUtility` (`\underbar{\mathcal{V}}(\tau)`), and
   `IsMaximinOptimal` (`main.tex:1382-1401`).
2. Regime suprema `supNullApprovalProb` (`\widetilde{\beta}_0(\tau)`) and
   `supAltApprovalProb` (`\widetilde{\beta}_1(\tau)`), and the worst-case bound `tildePsi`
   (`\widetilde{\Psi}(\tau)`, `main.tex:1407-1422`).
3. `propMaximin` (`\label{PropMaximin}`, `main.tex:1428-1436`): when reward laws depend only on
   whether `θ ∈ Θ₀`, a threshold `τ` is maximin optimal if and only if
   `tildePsi ... ≤ ω₁ / (ω₁ + ω₀)`.

## Main declarations

* `Papers.arxiv_2412_16452.principalUtility`: principal's expected utility `V(τ; Q)`.
* `Papers.arxiv_2412_16452.worstCasePrincipalUtility`: worst-case utility `inf_Q V(τ; Q)`.
* `Papers.arxiv_2412_16452.IsMaximinOptimal`: maximin optimality predicate `V̄(τ) = 0`.
* `Papers.arxiv_2412_16452.supNullApprovalProb`, `Papers.arxiv_2412_16452.supAltApprovalProb`,
  `Papers.arxiv_2412_16452.tildePsi`: regime approval suprema and worst-case Bayes FDR bound.
* `Papers.arxiv_2412_16452.propMaximin`: characterization of maximin optimality via `tildePsi`.

## Source correspondence

* `main.tex:1382-1388`: `principalUtility`, `principalUtility_eq_mul_sub_bayesFDR`.
* `main.tex:1393-1401`: `worstCasePrincipalUtility`, `worstCasePrincipalUtility_nonpos`,
  `worstCasePrincipalUtility_zero_eq_zero`, `IsMaximinOptimal`, `isMaximinOptimal_iff_eq_sSup`.
* `main.tex:1407-1422`: `supNullApprovalProb`, `supAltApprovalProb`, `tildePsi`.
* `main.tex:1428-1471`: `propMaximin`.

## Formalization Notes

None; `propMaximin` includes the nonzero-denominator guard
`supNullApprovalProb H P X τ < supAltApprovalProb H P X τ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2412_16452

universe u v

/-! ### Principal's utility and worst-case utility -/

attribute [local instance] Classical.propDecidable in
/-- Principal's average utility `V(τ; Q)` when confronting a `Q`-agent at threshold `τ`:
`ω₁ * P(θ ∈ Θ₁ | X ≤ τ) - ω₀ * P(θ ∈ Θ₀ | X ≤ τ)` if the agent opts in, and `0` otherwise. -/
def principalUtility {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (ω₀ ω₁ τ : ℝ) : ℝ :=
  if OptsIn P Q U W₀ C X R τ then
    ω₁ * posteriorAltProb H P Q X τ - ω₀ * bayesFDR H P Q X τ
  else 0

attribute [local instance] Classical.propDecidable in
theorem principalUtility_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (ω₀ ω₁ τ : ℝ) :
    principalUtility H P Q U W₀ C X R ω₀ ω₁ τ =
      if OptsIn P Q U W₀ C X R τ then
        ω₁ * posteriorAltProb H P Q X τ - ω₀ * bayesFDR H P Q X τ
      else 0 := by rfl

theorem principalUtility_of_optsIn {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} {Q : Measure Θ}
    {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} {ω₀ ω₁ τ : ℝ} (hopt : OptsIn P Q U W₀ C X R τ) :
    principalUtility H P Q U W₀ C X R ω₀ ω₁ τ =
      ω₁ * posteriorAltProb H P Q X τ - ω₀ * bayesFDR H P Q X τ := by
  classical
  rw [principalUtility_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hopt)]

theorem principalUtility_of_not_optsIn {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} {Q : Measure Θ}
    {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} {ω₀ ω₁ τ : ℝ}
    (hopt : ¬ OptsIn P Q U W₀ C X R τ) :
    principalUtility H P Q U W₀ C X R ω₀ ω₁ τ = 0 := by
  classical
  rw [principalUtility_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hopt h)]

private lemma posteriorAltProb_mem_Icc {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ)
    (X : Ω → ℝ) (τ : ℝ) :
    posteriorAltProb H P Q X τ ∈ Icc 0 1 := by
  rw [posteriorAltProb_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem principalUtility_ge_neg_nullWeight {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ)
    (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) {ω₀ ω₁ : ℝ} (hω₀ : 0 ≤ ω₀) (hω₁ : 0 ≤ ω₁)
    (τ : ℝ) :
    -ω₀ ≤ principalUtility H P Q U W₀ C X R ω₀ ω₁ τ := by
  classical
  rw [principalUtility_def]
  split_ifs
  · have halt := (posteriorAltProb_mem_Icc H P Q X τ).1
    have hfdr := bayesFDR_le_one H P Q X τ
    nlinarith
  · linarith

/-- Representation `V(τ; Q) = (ω₀ + ω₁) * (ω₁ / (ω₀ + ω₁) - bayesFDR H P Q X τ)` for an
opt-in agent with strictly positive denial loss. -/
theorem principalUtility_eq_mul_sub_bayesFDR {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ}
    {ω₀ ω₁ τ : ℝ} (hΔdeny : 0 < denyUtilityLoss U W₀ C) (hω : ω₀ + ω₁ ≠ 0)
    (hopt : OptsIn P Q U W₀ C X R τ) :
    principalUtility H P Q U W₀ C X R ω₀ ω₁ τ =
      (ω₀ + ω₁) * (ω₁ / (ω₀ + ω₁) - bayesFDR H P Q X τ) := by
  have happ := compProd_jointApprovalSet_ne_zero_of_optsIn P Q hΔdeny hopt
  have hsum := bayesFDR_add_posteriorAltProb H P Q X τ happ
  rw [principalUtility_of_optsIn hopt, show posteriorAltProb H P Q X τ = 1 - bayesFDR H P Q X τ
    by linarith]
  field_simp [hω]
  ring

private lemma bddBelow_principalUtility {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (ω₀ ω₁ τ : ℝ) :
    BddBelow {v : ℝ | ∃ (Q : Measure Θ), IsProbabilityMeasure Q ∧
      v = principalUtility H P Q U W₀ C X R ω₀ ω₁ τ} := by
  refine ⟨-(|ω₀| + |ω₁|), fun _ ⟨Q, _, hQ⟩ ↦ ?_⟩
  subst hQ
  classical
  rw [principalUtility_def]
  split_ifs
  · have halt := posteriorAltProb_mem_Icc H P Q X τ
    have hfdr : bayesFDR H P Q X τ ∈ Icc 0 1 :=
      ⟨bayesFDR_nonneg H P Q X τ, bayesFDR_le_one H P Q X τ⟩
    have ha : |ω₁ * posteriorAltProb H P Q X τ| ≤ |ω₁| := by
      rw [abs_mul, abs_of_nonneg halt.1]
      exact mul_le_of_le_one_right (abs_nonneg _) halt.2
    have hb : |ω₀ * bayesFDR H P Q X τ| ≤ |ω₀| := by
      rw [abs_mul, abs_of_nonneg hfdr.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hfdr.2
    linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
  · linarith [abs_nonneg ω₀, abs_nonneg ω₁]

/-- Worst-case principal utility `inf_Q V(τ; Q)` over all probability priors `Q` on `Θ`. -/
def worstCasePrincipalUtility {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ)
    (ω₀ ω₁ τ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (Q : Measure Θ), IsProbabilityMeasure Q ∧
    v = principalUtility H P Q U W₀ C X R ω₀ ω₁ τ}

theorem worstCasePrincipalUtility_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (ω₀ ω₁ τ : ℝ) :
    worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ =
      sInf {v : ℝ | ∃ (Q : Measure Θ), IsProbabilityMeasure Q ∧
        v = principalUtility H P Q U W₀ C X R ω₀ ω₁ τ} := by rfl

theorem worstCasePrincipalUtility_le {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ)
    [IsProbabilityMeasure Q] (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (ω₀ ω₁ τ : ℝ) :
    worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ ≤
      principalUtility H P Q U W₀ C X R ω₀ ω₁ τ :=
  csInf_le (bddBelow_principalUtility H P U W₀ C X R ω₀ ω₁ τ) ⟨Q, ‹_›, rfl⟩

theorem le_worstCasePrincipalUtility_iff {Θ : Type u} [MeasurableSpace Θ] [Nonempty Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} {ω₀ ω₁ τ c : ℝ} :
    c ≤ worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ ↔
      ∀ (Q : Measure Θ) [IsProbabilityMeasure Q],
        c ≤ principalUtility H P Q U W₀ C X R ω₀ ω₁ τ := by
  have hne : {v : ℝ | ∃ (Q : Measure Θ), IsProbabilityMeasure Q ∧
      v = principalUtility H P Q U W₀ C X R ω₀ ω₁ τ}.Nonempty :=
    ⟨_, Measure.dirac (Classical.arbitrary Θ), inferInstance, rfl⟩
  rw [worstCasePrincipalUtility_def,
    le_csInf_iff (bddBelow_principalUtility H P U W₀ C X R ω₀ ω₁ τ) hne]
  exact ⟨fun h Q _ ↦ h _ ⟨Q, ‹_›, rfl⟩, fun h _ ⟨Q, _, hQ⟩ ↦ hQ ▸ h Q⟩

private lemma posteriorAltProb_dirac_null {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} (P : Kernel Θ Ω) [IsMarkovKernel P]
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ H.nullSet) (X : Ω → ℝ) (τ : ℝ) :
    posteriorAltProb H P (Measure.dirac θ₀) X τ = 0 := by
  have hdirac : (Measure.dirac θ₀) H.altSet = 0 := by
    rw [Measure.dirac_apply' θ₀ H.measurableSet_altSet,
      indicator_of_notMem fun h ↦ H.mem_altSet_iff.mp h hθ₀]
  have hcomp : (Measure.dirac θ₀ ⊗ₘ P) (jointAltSet Ω H) = 0 := by
    rw [jointAltSet_def, Measure.compProd_apply_prod H.measurableSet_altSet MeasurableSet.univ]
    exact setLIntegral_measure_zero _ _ hdirac
  rw [posteriorAltProb_def, Measure.real,
    cond_apply' (measurableSet_jointAltSet H) (Measure.dirac θ₀ ⊗ₘ P),
    measure_mono_null inter_subset_right hcomp, mul_zero, ENNReal.toReal_zero]

theorem worstCasePrincipalUtility_nonpos {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} (P : Kernel Θ Ω) [IsMarkovKernel P]
    (hne₀ : H.nullSet.Nonempty) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) {ω₀ : ℝ}
    (hω₀ : 0 ≤ ω₀) (ω₁ τ : ℝ) :
    worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ ≤ 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hne₀
  calc
    worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ ≤
        principalUtility H P (Measure.dirac θ₀) U W₀ C X R ω₀ ω₁ τ :=
      worstCasePrincipalUtility_le H P (Measure.dirac θ₀) U W₀ C X R ω₀ ω₁ τ
    _ ≤ 0 := by
      classical
      rw [principalUtility_def]
      split_ifs
      · rw [posteriorAltProb_dirac_null P hθ₀ X τ, mul_zero, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg hω₀ (bayesFDR_nonneg H P (Measure.dirac θ₀) X τ))
      · exact le_rfl

theorem worstCasePrincipalUtility_zero_eq_zero {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    (hne₀ : H.nullSet.Nonempty) {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} (hX : Measurable X)
    (hSU : IsSuperUniformNull H P X) (hΔdeny : 0 < denyUtilityLoss U W₀ C)
    {ω₀ ω₁ : ℝ} (hω₀ : 0 ≤ ω₀) (hω₁ : 0 ≤ ω₁) :
    worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ 0 = 0 := by
  have : Nonempty Θ := ⟨hne₀.some⟩
  refine le_antisymm (worstCasePrincipalUtility_nonpos P hne₀ U W₀ C X R hω₀ ω₁ 0) ?_
  rw [le_worstCasePrincipalUtility_iff]
  intro Q _
  classical
  rw [principalUtility_def]
  split_ifs with hopt
  · have hzero_fn : EqOn (fun θ ↦ P θ (approvalSet X 0)) (fun _ ↦ 0) H.nullSet := by
      intro θ hθ
      have hreal : (P θ).real (approvalSet X 0) = 0 :=
        approvalProb_def P X θ 0 ▸ hSU.approvalProb_zero hθ
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
      exact hreal.resolve_right (measure_ne_top (P θ) _)
    have hcomp : (Q ⊗ₘ P) (H.nullSet ×ˢ approvalSet X 0) = 0 := by
      rw [Measure.compProd_apply_prod H.measurableSet_nullSet (measurableSet_approvalSet hX 0),
        setLIntegral_congr_fun H.measurableSet_nullSet hzero_fn, lintegral_zero]
    have hfdr : bayesFDR H P Q X 0 = 0 := by
      rw [bayesFDR_eq_div H P Q hX 0, Measure.real, hcomp, ENNReal.toReal_zero, zero_div]
    have happ := compProd_jointApprovalSet_ne_zero_of_optsIn P Q hΔdeny hopt
    have hsum := bayesFDR_add_posteriorAltProb H P Q X 0 happ
    rw [hfdr, show posteriorAltProb H P Q X 0 = 1 by linarith, mul_one, mul_zero, sub_zero]
    exact hω₁
  · exact le_rfl

/-! ### Maximin optimality predicate -/

/-- A threshold `τ` is maximin optimal if `worstCasePrincipalUtility ... τ = 0`. -/
def IsMaximinOptimal {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ)
    (ω₀ ω₁ τ : ℝ) : Prop :=
  worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ = 0

@[simp]
theorem isMaximinOptimal_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ}
    {ω₀ ω₁ τ : ℝ} :
    IsMaximinOptimal H P U W₀ C X R ω₀ ω₁ τ ↔
      worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ = 0 := by rfl

theorem isMaximinOptimal_iff_forall_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    (hne₀ : H.nullSet.Nonempty) {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} {ω₀ : ℝ}
    (hω₀ : 0 ≤ ω₀) (ω₁ τ : ℝ) :
    IsMaximinOptimal H P U W₀ C X R ω₀ ω₁ τ ↔
      ∀ (Q : Measure Θ) [IsProbabilityMeasure Q],
        0 ≤ principalUtility H P Q U W₀ C X R ω₀ ω₁ τ := by
  have : Nonempty Θ := ⟨hne₀.some⟩
  rw [isMaximinOptimal_iff, ← le_worstCasePrincipalUtility_iff]
  exact ⟨fun h ↦ h.symm.le,
    fun h ↦ le_antisymm (worstCasePrincipalUtility_nonpos P hne₀ U W₀ C X R hω₀ ω₁ τ) h⟩

theorem isMaximinOptimal_iff_eq_sSup {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    (hne₀ : H.nullSet.Nonempty) {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} (hX : Measurable X)
    (hSU : IsSuperUniformNull H P X) (hΔdeny : 0 < denyUtilityLoss U W₀ C)
    {ω₀ ω₁ : ℝ} (hω₀ : 0 ≤ ω₀) (hω₁ : 0 ≤ ω₁) (τ : ℝ) :
    IsMaximinOptimal H P U W₀ C X R ω₀ ω₁ τ ↔
      worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ τ =
        sSup (worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ '' Icc 0 1) := by
  have hmem : (0 : ℝ) ∈ worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ '' Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩,
      worstCasePrincipalUtility_zero_eq_zero hne₀ hX hSU hΔdeny hω₀ hω₁⟩
  have hsup : sSup (worstCasePrincipalUtility H P U W₀ C X R ω₀ ω₁ '' Icc 0 1) = 0 := by
    refine le_antisymm ?_ (le_csSup ⟨0, ?_⟩ hmem)
    · exact csSup_le ⟨0, hmem⟩ fun _ ⟨τ', _, hτ'⟩ ↦
        hτ' ▸ worstCasePrincipalUtility_nonpos P hne₀ U W₀ C X R hω₀ ω₁ τ'
    · rintro _ ⟨τ', _, rfl⟩
      exact worstCasePrincipalUtility_nonpos P hne₀ U W₀ C X R hω₀ ω₁ τ'
  rw [isMaximinOptimal_iff, hsup]

/-! ### Regime approval suprema and worst-case Bayes FDR bound -/

/-- Worst-case null approval probability `sup_{θ ∈ Θ₀} P_θ(X ≤ τ)`. -/
def supNullApprovalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ : ℝ) : ℝ :=
  sSup ((fun θ ↦ approvalProb P X θ τ) '' H.nullSet)

theorem supNullApprovalProb_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ : ℝ) :
    supNullApprovalProb H P X τ = sSup ((fun θ ↦ approvalProb P X θ τ) '' H.nullSet) := by rfl

/-- Worst-case alternative approval probability `sup_{θ ∈ Θ₁} P_θ(X ≤ τ)`. -/
def supAltApprovalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ : ℝ) : ℝ :=
  sSup ((fun θ ↦ approvalProb P X θ τ) '' H.altSet)

theorem supAltApprovalProb_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ : ℝ) :
    supAltApprovalProb H P X τ = sSup ((fun θ ↦ approvalProb P X θ τ) '' H.altSet) := by rfl

private lemma bddAbove_approvalProb_image {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (X : Ω → ℝ) (τ : ℝ) (S : Set Θ) :
    BddAbove ((fun θ ↦ approvalProb P X θ τ) '' S) :=
  ⟨1, fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ approvalProb_le_one P X θ τ⟩

theorem approvalProb_le_supNullApprovalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} (P : Kernel Θ Ω) [IsMarkovKernel P]
    (X : Ω → ℝ) (τ : ℝ) {θ : Θ} (hθ : θ ∈ H.nullSet) :
    approvalProb P X θ τ ≤ supNullApprovalProb H P X τ :=
  le_csSup (bddAbove_approvalProb_image P X τ H.nullSet) ⟨θ, hθ, rfl⟩

theorem approvalProb_le_supAltApprovalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} (P : Kernel Θ Ω) [IsMarkovKernel P]
    (X : Ω → ℝ) (τ : ℝ) {θ : Θ} (hθ : θ ∈ H.altSet) :
    approvalProb P X θ τ ≤ supAltApprovalProb H P X τ :=
  le_csSup (bddAbove_approvalProb_image P X τ H.altSet) ⟨θ, hθ, rfl⟩

theorem supNullApprovalProb_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ : ℝ) :
    0 ≤ supNullApprovalProb H P X τ :=
  Real.sSup_nonneg fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ approvalProb_nonneg P X θ τ

theorem supNullApprovalProb_le_one {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) [IsMarkovKernel P]
    (X : Ω → ℝ) (τ : ℝ) :
    supNullApprovalProb H P X τ ≤ 1 :=
  Real.sSup_le (fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ approvalProb_le_one P X θ τ) zero_le_one

theorem supAltApprovalProb_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ : ℝ) :
    0 ≤ supAltApprovalProb H P X τ :=
  Real.sSup_nonneg fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ approvalProb_nonneg P X θ τ

theorem supAltApprovalProb_le_one {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) [IsMarkovKernel P]
    (X : Ω → ℝ) (τ : ℝ) :
    supAltApprovalProb H P X τ ≤ 1 :=
  Real.sSup_le (fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ approvalProb_le_one P X θ τ) zero_le_one

private lemma ae_mem_set_of_eq_one {Θ : Type u} [MeasurableSpace Θ] (Q : Measure Θ)
    [IsProbabilityMeasure Q] {S : Set Θ} (hmS : MeasurableSet S) (hQ : Q S = 1) :
    ∀ᵐ θ ∂Q, θ ∈ S := by
  rw [ae_iff]
  change Q Sᶜ = 0
  exact (prob_compl_eq_zero_iff hmS).mpr hQ

theorem compositeApprovalProb_le_supNullApprovalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} (P : Kernel Θ Ω) [IsMarkovKernel P]
    (Q₀ : Measure Θ) [IsProbabilityMeasure Q₀] (hQ₀ : Q₀ H.nullSet = 1) {X : Ω → ℝ}
    (hX : Measurable X) (τ : ℝ) :
    compositeApprovalProb P Q₀ X τ ≤ supNullApprovalProb H P X τ := by
  rw [compositeApprovalProb_def]
  calc
    (∫ θ, approvalProb P X θ τ ∂Q₀) ≤ ∫ _, supNullApprovalProb H P X τ ∂Q₀ := by
      refine integral_mono_ae (integrable_approvalProb P Q₀ hX τ) (integrable_const _) ?_
      filter_upwards [ae_mem_set_of_eq_one Q₀ H.measurableSet_nullSet hQ₀] with θ hθ
      exact approvalProb_le_supNullApprovalProb P X τ hθ
    _ = supNullApprovalProb H P X τ := by simp [probReal_univ]

theorem compositeApprovalProb_le_supAltApprovalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} (P : Kernel Θ Ω) [IsMarkovKernel P]
    (Q₁ : Measure Θ) [IsProbabilityMeasure Q₁] (hQ₁ : Q₁ H.altSet = 1) {X : Ω → ℝ}
    (hX : Measurable X) (τ : ℝ) :
    compositeApprovalProb P Q₁ X τ ≤ supAltApprovalProb H P X τ := by
  rw [compositeApprovalProb_def]
  calc
    (∫ θ, approvalProb P X θ τ ∂Q₁) ≤ ∫ _, supAltApprovalProb H P X τ ∂Q₁ := by
      refine integral_mono_ae (integrable_approvalProb P Q₁ hX τ) (integrable_const _) ?_
      filter_upwards [ae_mem_set_of_eq_one Q₁ H.measurableSet_altSet hQ₁] with θ hθ
      exact approvalProb_le_supAltApprovalProb P X τ hθ
    _ = supAltApprovalProb H P X τ := by simp [probReal_univ]

/-- Worst-case known-`β` Bayes FDR bound `knownBetaBound (β̃₀(τ)) (β̃₁(τ)) Δ₀ Δ₁ Δ^deny`. -/
def tildePsi {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ Δ₀ Δ₁ Δdeny : ℝ) : ℝ :=
  knownBetaBound (supNullApprovalProb H P X τ) (supAltApprovalProb H P X τ) Δ₀ Δ₁ Δdeny

theorem tildePsi_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) (τ Δ₀ Δ₁ Δdeny : ℝ) :
    tildePsi H P X τ Δ₀ Δ₁ Δdeny =
      knownBetaBound (supNullApprovalProb H P X τ) (supAltApprovalProb H P X τ)
        Δ₀ Δ₁ Δdeny := by rfl

/-! ### Helpers for regime-invariant reward laws and Proposition `PropMaximin` -/

private def monotoneFloorExtMaximin (U : ℝ → ℝ) (c w : ℝ) : ℝ :=
  if w < c then U c else U w

private lemma monotone_monotoneFloorExtMaximin {U : ℝ → ℝ} {c : ℝ}
    (hU : MonotoneOn U (Ici c)) : Monotone (monotoneFloorExtMaximin U c) := by
  intro a b hab
  dsimp [monotoneFloorExtMaximin]
  split_ifs with ha hb hb
  · exact le_rfl
  · exact hU (le_rfl : c ∈ Ici c) (not_lt.mp hb) (not_lt.mp hb)
  · linarith
  · exact hU (not_lt.mp ha) (not_lt.mp hb) hab

private lemma integrable_of_law_eq {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ} (hR : Measurable R) {ν : Measure ℝ} (hlaw : μ.map R = ν)
    {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun ω ↦ f (R ω)) μ ∧ (∫ ω, f (R ω) ∂μ) = ∫ r, f r ∂ν ∧
      (∫ ω, ‖f (R ω)‖ ∂μ) = ∫ r, ‖f r‖ ∂ν := by
  have haesm : AEStronglyMeasurable f (μ.map R) := hlaw ▸ hf.aestronglyMeasurable
  have haesm_n : AEStronglyMeasurable (fun r ↦ ‖f r‖) (μ.map R) :=
    hlaw ▸ hf.norm.aestronglyMeasurable
  refine ⟨(integrable_map_measure haesm hR.aemeasurable).mp (hlaw ▸ hf), ?_, ?_⟩
  · rw [← integral_map hR.aemeasurable haesm, hlaw]
  · rw [← integral_map hR.aemeasurable haesm_n, hlaw]

private lemma integrable_compProd_of_law {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    (Q : Measure Θ) [IsFiniteMeasure Q] {R : Ω → ℝ} (hR : Measurable R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω) {ν₀ ν₁ : Measure ℝ}
    (hint : ∀ θ : Θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hnorm₀ : ∀ θ ∈ H.nullSet, (∫ ω, ‖U (W₀ + R ω - C)‖ ∂(P θ)) = ∫ r, ‖U (W₀ + r - C)‖ ∂ν₀)
    (hnorm₁ : ∀ θ ∈ H.altSet, (∫ ω, ‖U (W₀ + R ω - C)‖ ∂(P θ)) = ∫ r, ‖U (W₀ + r - C)‖ ∂ν₁) :
    Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q ⊗ₘ P) := by
  classical
  let Uext := monotoneFloorExtMaximin U (W₀ - C)
  have hcomp_meas : Measurable (fun z : Θ × Ω ↦ Uext (W₀ + R z.2 - C)) :=
    (monotone_monotoneFloorExtMaximin hU).measurable.comp
      ((measurable_const.add (hR.comp measurable_snd)).sub measurable_const)
  have hR_nn_prod : ∀ᵐ z ∂(Q ⊗ₘ P), 0 ≤ R z.2 :=
    Measure.ae_compProd_of_ae_ae (measurableSet_le measurable_const (hR.comp measurable_snd))
      (Filter.Eventually.of_forall hR_nn)
  have hae_eq : (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) =ᵐ[Q ⊗ₘ P]
      fun z ↦ Uext (W₀ + R z.2 - C) := by
    filter_upwards [hR_nn_prod] with z hz
    dsimp [Uext, monotoneFloorExtMaximin]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr (by linarith : W₀ - C ≤ _) h)]
  rw [Measure.integrable_compProd_iff (hcomp_meas.aestronglyMeasurable.congr hae_eq.symm)]
  refine ⟨Filter.Eventually.of_forall hint, ?_⟩
  let M₀ : ℝ := ∫ r, ‖U (W₀ + r - C)‖ ∂ν₀
  let M₁ : ℝ := ∫ r, ‖U (W₀ + r - C)‖ ∂ν₁
  have hnorm_eq : (fun θ ↦ ∫ ω, ‖U (W₀ + R ω - C)‖ ∂(P θ)) =
      fun θ ↦ if θ ∈ H.nullSet then M₀ else M₁ := by
    ext θ
    by_cases hθ : θ ∈ H.nullSet
    · rw [hnorm₀ θ hθ, ite_eq_left_iff.mpr fun h ↦ False.elim (h hθ)]
    · rw [hnorm₁ θ (H.mem_altSet_iff.mpr hθ), ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h)]
  rw [hnorm_eq]
  have hm : Measurable (fun θ ↦ if θ ∈ H.nullSet then M₀ else M₁) :=
    Measurable.ite H.measurableSet_nullSet measurable_const measurable_const
  refine (integrable_const (max |M₀| |M₁|)).mono' hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ ↦ by dsimp; split_ifs <;> simp

private lemma dirac_mem_eq_one {Θ : Type u} [MeasurableSpace Θ] {S : Set Θ}
    (hmS : MeasurableSet S) {θ : Θ} (hθ : θ ∈ S) : (Measure.dirac θ) S = 1 := by
  rw [Measure.dirac_apply' θ hmS, indicator_of_mem hθ, Pi.one_apply]

private lemma compositeApprovalProb_dirac_eq {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) {X : Ω → ℝ} (hX : Measurable X) (θ : Θ) (τ : ℝ) :
    compositeApprovalProb P (Measure.dirac θ) X τ = approvalProb P X θ τ := by
  rw [compositeApprovalProb_def]
  exact integral_dirac' (fun θ' ↦ approvalProb P X θ' τ) θ
    (measurable_approvalProb P hX τ).stronglyMeasurable

private lemma bayesFDR_eq_zero_of_nullSet_eq_zero {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) [IsMarkovKernel P]
    (Q : Measure Θ) [SFinite Q] {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ)
    (hQ : Q H.nullSet = 0) :
    bayesFDR H P Q X τ = 0 := by
  have hcomp : (Q ⊗ₘ P) (H.nullSet ×ˢ approvalSet X τ) = 0 := by
    rw [Measure.compProd_apply_prod H.measurableSet_nullSet (measurableSet_approvalSet hX τ)]
    exact setLIntegral_measure_zero _ _ hQ
  rw [bayesFDR_eq_div H P Q hX τ, Measure.real, hcomp, ENNReal.toReal_zero, zero_div]

private lemma null_mul_lt_deny_of_knownBetaBound_lt_one {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβlt : β₀ < β₁) (hΔle : Δ₀ ≤ Δ₁) (hΔdeny : 0 < Δdeny)
    (hlt : knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny < 1) :
    β₀ * Δ₀ < Δdeny := by
  by_contra hle
  push Not at hle
  have hden := knownBetaBound_denom_pos hβ₀ hβlt hΔle hΔdeny
  have hnn : 0 ≤ β₁ * (β₀ * Δ₀ - Δdeny) :=
    mul_nonneg (lt_of_le_of_lt hβ₀ hβlt).le (sub_nonneg.mpr hle)
  have hge : 1 ≤ knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny := by
    rw [knownBetaBound_def, ← mul_div_assoc, one_le_div hden]
    linarith
  linarith

private lemma thmBound_upper_of_nondeg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hIndep : HasCondIndepEvidenceReward P X R) {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU : MonotoneOn U (Ici (W₀ - C))) (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ)
    (hΔdeny : 0 < denyUtilityLoss U W₀ C)
    (hnondeg : compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R <
      denyUtilityLoss U W₀ C)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hopt : OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ) :
    denyUtilityLoss U W₀ C ≤
        compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R ∧
      0 < compositeApprovalProb P Q₁ X τ ∧
      bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ ≤
        knownBetaBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
          (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
          (denyUtilityLoss U W₀ C) := by
  set β₀ := compositeApprovalProb P Q₀ X τ
  set β₁ := compositeApprovalProb P Q₁ X τ
  set Δ₀ := compositeUtilityGain P Q₀ U W₀ C R
  set Δ₁ := compositeUtilityGain P Q₁ U W₀ C R
  set Δdeny := denyUtilityLoss U W₀ C
  have hΔdeny_eq : Δdeny = U W₀ - U (W₀ - C) := denyUtilityLoss_def U W₀ C
  have hexp := expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ Q₀ Q₁ hX hR hIndep hU τ
    hR_nn hint₀ hint₁ hcov₀ hcov₁
  have hpart := optsIn_iff.mp hopt
  rw [hexp, optInLinearFun_def] at hpart
  have hslope : β₀ * Δ₀ ≤ β₁ * Δ₁ := by
    by_contra hlt
    push Not at hlt
    have : (1 - q₀) * (β₁ * Δ₁ - β₀ * Δ₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq₀.2) (sub_nonpos.mpr hlt.le)
    rw [hΔdeny_eq] at hnondeg
    linarith
  have hideal := idealOptIn_of_optsIn Q₀ Q₁ hX hR hIndep hU τ hR_nn hint₀ hint₁ hcov₀ hcov₁
    hq₀ hopt hslope
  have hβ₁_pos : 0 < β₁ := by
    by_contra hle
    push Not at hle
    have hzero : β₁ = 0 := le_antisymm hle (compositeApprovalProb_nonneg P Q₁ X τ)
    change Δdeny ≤ β₁ * Δ₁ at hideal
    rw [hzero, zero_mul] at hideal
    linarith
  have hsub_pos : 0 < β₁ * Δ₁ - β₀ * Δ₀ := by linarith
  have hq_le : q₀ ≤ priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny := by
    rw [priorNullBound_def, le_div_iff₀ hsub_pos, hΔdeny_eq]
    linarith
  refine ⟨hideal, hβ₁_pos, ?_⟩
  rw [bayesFDR_mixturePrior_eq_fdrCurve H P hq₀ Q₀ Q₁ hQ₀ hQ₁ hX τ,
    ← fdrCurve_priorNullBound (ne_of_gt hsub_pos)]
  exact monotoneOn_fdrCurve (compositeApprovalProb_nonneg P Q₀ X τ) hβ₁_pos hq₀
    (priorNullBound_mem_Icc hsub_pos hideal hnondeg.le) hq_le

private lemma continuousAt_knownBetaBound {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hden : (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀) ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ knownBetaBound p.1 p.2 Δ₀ Δ₁ Δdeny) (β₀, β₁) := by
  have heq : (fun p : ℝ × ℝ ↦ knownBetaBound p.1 p.2 Δ₀ Δ₁ Δdeny) =
      fun p ↦ p.1 * ((p.2 * Δ₁ - Δdeny) / ((p.2 - p.1) * Δdeny + p.1 * p.2 * (Δ₁ - Δ₀))) :=
    funext fun p ↦ knownBetaBound_def p.1 p.2 Δ₀ Δ₁ Δdeny
  rw [heq]
  have hnum : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 * Δ₁ - Δdeny) (β₀, β₁) :=
    (continuousAt_snd.mul continuousAt_const).sub continuousAt_const
  have hden_c : ContinuousAt
      (fun p : ℝ × ℝ ↦ (p.2 - p.1) * Δdeny + p.1 * p.2 * (Δ₁ - Δ₀)) (β₀, β₁) :=
    ((continuousAt_snd.sub continuousAt_fst).mul continuousAt_const).add
      ((continuousAt_fst.mul continuousAt_snd).mul continuousAt_const)
  exact continuousAt_fst.mul (hnum.div hden_c hden)

/-! ### Proposition `PropMaximin` (`main.tex:1428-1436`) -/

/-- Characterization of maximin-optimal approval thresholds: given nonempty `H.nullSet` and
`H.altSet`, measurable `X` and `R`, `IsStochasticallyMonotoneReward H P R`,
`HasCondIndepEvidenceReward P X R`, `MonotoneOn U (Ici (W₀ - C))`, `0 < denyUtilityLoss U W₀ C`,
`0 ≤ R` a.e., regime-invariant reward laws `ν₀` and `ν₁` with `U (W₀ + · - C)` integrable under
each, `0 < ω₀`, `0 < ω₁`, and `supNullApprovalProb H P X τ < supAltApprovalProb H P X τ`,
`IsMaximinOptimal H P U W₀ C X R ω₀ ω₁ τ` holds if and only if
`tildePsi H P X τ Δ₀ Δ₁ Δ^deny ≤ ω₁ / (ω₁ + ω₀)`. -/
theorem propMaximin {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    (hne₀ : H.nullSet.Nonempty) (hne₁ : H.altSet.Nonempty)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (hΔdeny_pos : 0 < denyUtilityLoss U W₀ C)
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    {ν₀ ν₁ : Measure ℝ}
    (hR_law₀ : ∀ θ ∈ H.nullSet, (P θ).map R = ν₀)
    (hR_law₁ : ∀ θ ∈ H.altSet, (P θ).map R = ν₁)
    (hint₀ : Integrable (fun r ↦ U (W₀ + r - C)) ν₀)
    (hint₁ : Integrable (fun r ↦ U (W₀ + r - C)) ν₁)
    {ω₀ ω₁ : ℝ} (hω₀ : 0 < ω₀) (hω₁ : 0 < ω₁)
    {τ : ℝ} (hsup_lt : supNullApprovalProb H P X τ < supAltApprovalProb H P X τ) :
    IsMaximinOptimal H P U W₀ C X R ω₀ ω₁ τ ↔
      tildePsi H P X τ ((∫ r, U (W₀ + r - C) ∂ν₀) - U (W₀ - C))
        ((∫ r, U (W₀ + r - C) ∂ν₁) - U (W₀ - C)) (denyUtilityLoss U W₀ C) ≤
        ω₁ / (ω₁ + ω₀) := by
  set Δ₀ : ℝ := (∫ r, U (W₀ + r - C) ∂ν₀) - U (W₀ - C)
  set Δ₁ : ℝ := (∫ r, U (W₀ + r - C) ∂ν₁) - U (W₀ - C)
  set Δdeny : ℝ := denyUtilityLoss U W₀ C
  set β₀_sup : ℝ := supNullApprovalProb H P X τ
  set β₁_sup : ℝ := supAltApprovalProb H P X τ
  have hΔdeny_eq : Δdeny = U W₀ - U (W₀ - C) := denyUtilityLoss_def U W₀ C
  have hlaw₀ : ∀ θ ∈ H.nullSet, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ) ∧
      pointwiseUtilityGain P U W₀ C R θ = Δ₀ ∧
      (∫ ω, ‖U (W₀ + R ω - C)‖ ∂(P θ)) = ∫ r, ‖U (W₀ + r - C)‖ ∂ν₀ := fun θ hθ ↦ by
    obtain ⟨hi, heq, hn⟩ := integrable_of_law_eq hR (hR_law₀ θ hθ) hint₀
    exact ⟨hi, by rw [pointwiseUtilityGain_def, heq], hn⟩
  have hlaw₁ : ∀ θ ∈ H.altSet, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ) ∧
      pointwiseUtilityGain P U W₀ C R θ = Δ₁ ∧
      (∫ ω, ‖U (W₀ + R ω - C)‖ ∂(P θ)) = ∫ r, ‖U (W₀ + r - C)‖ ∂ν₁ := fun θ hθ ↦ by
    obtain ⟨hi, heq, hn⟩ := integrable_of_law_eq hR (hR_law₁ θ hθ) hint₁
    exact ⟨hi, by rw [pointwiseUtilityGain_def, heq], hn⟩
  have hint : ∀ θ : Θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ) := fun θ ↦ by
    by_cases hθ : θ ∈ H.nullSet
    · exact (hlaw₀ θ hθ).1
    · exact (hlaw₁ θ (H.mem_altSet_iff.mpr hθ)).1
  have hg₀ : ∀ θ ∈ H.nullSet, pointwiseUtilityGain P U W₀ C R θ = Δ₀ :=
    fun θ hθ ↦ (hlaw₀ θ hθ).2.1
  have hg₁ : ∀ θ ∈ H.altSet, pointwiseUtilityGain P U W₀ C R θ = Δ₁ :=
    fun θ hθ ↦ (hlaw₁ θ hθ).2.1
  have hcomp_int : ∀ (Q : Measure Θ) [IsFiniteMeasure Q],
      Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q ⊗ₘ P) := fun Q _ ↦
    integrable_compProd_of_law Q hR hU hR_nn hint (fun θ hθ ↦ (hlaw₀ θ hθ).2.2)
      (fun θ hθ ↦ (hlaw₁ θ hθ).2.2)
  have hΔ_bounds : 0 ≤ Δ₀ ∧ Δ₀ ≤ Δ₁ := by
    obtain ⟨θ₀, hθ₀⟩ := hne₀
    obtain ⟨θ₁, hθ₁⟩ := hne₁
    exact ⟨hg₀ θ₀ hθ₀ ▸ pointwiseUtilityGain_nonneg P hU θ₀ (hR_nn θ₀) (hint θ₀),
      (hg₀ θ₀ hθ₀).symm ▸ (hg₁ θ₁ hθ₁).symm ▸
        hStoch.pointwiseUtilityGain_le hR hU hR_nn hint hθ₀ hθ₁⟩
  have hcov_null : ∀ (Q₀ : Measure Θ) [IsProbabilityMeasure Q₀], Q₀ H.nullSet = 1 →
      HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ ∧ compositeUtilityGain P Q₀ U W₀ C R = Δ₀ :=
    fun Q₀ _ hQ₀ ↦ hasUncorrelatedRegimeGain_of_ae_const_gain P Q₀ U W₀ C X R τ <| by
      filter_upwards [ae_mem_set_of_eq_one Q₀ H.measurableSet_nullSet hQ₀] with θ hθ
      exact hg₀ θ hθ
  have hcov_alt : ∀ (Q₁ : Measure Θ) [IsProbabilityMeasure Q₁], Q₁ H.altSet = 1 →
      HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ ∧ compositeUtilityGain P Q₁ U W₀ C R = Δ₁ :=
    fun Q₁ _ hQ₁ ↦ hasUncorrelatedRegimeGain_of_ae_const_gain P Q₁ U W₀ C X R τ <| by
      filter_upwards [ae_mem_set_of_eq_one Q₁ H.measurableSet_altSet hQ₁] with θ hθ
      exact hg₁ θ hθ
  have hβ₀_sup_nn : 0 ≤ β₀_sup := supNullApprovalProb_nonneg H P X τ
  have hβ₁_sup_pos : 0 < β₁_sup := lt_of_le_of_lt hβ₀_sup_nn hsup_lt
  have hω_pos : 0 < ω₀ + ω₁ := add_pos hω₀ hω₁
  have hω_lt_one : ω₁ / (ω₁ + ω₀) < 1 := (div_lt_one (add_pos hω₁ hω₀)).mpr (by linarith)
  constructor
  · intro hmax
    by_contra hnot
    push Not at hnot
    have hgt : ω₁ / (ω₁ + ω₀) < tildePsi H P X τ Δ₀ Δ₁ Δdeny := hnot
    have hpsi_pos : 0 < tildePsi H P X τ Δ₀ Δ₁ Δdeny :=
      lt_trans (div_pos hω₁ (add_pos hω₁ hω₀)) hgt
    have hden_pos := knownBetaBound_denom_pos hβ₀_sup_nn hsup_lt hΔ_bounds.2 hΔdeny_pos
    have hβ₁Δ₁_gt : Δdeny < β₁_sup * Δ₁ := by
      by_contra hle
      push Not at hle
      have hnonpos : tildePsi H P X τ Δ₀ Δ₁ Δdeny ≤ 0 := by
        rw [tildePsi_def, knownBetaBound_def]
        exact mul_nonpos_of_nonneg_of_nonpos hβ₀_sup_nn
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hden_pos.le)
      linarith
    have hΔ₁_pos : 0 < Δ₁ := by nlinarith [hΔdeny_pos, hβ₁_sup_pos]
    rw [isMaximinOptimal_iff_forall_nonneg hne₀ hω₀.le] at hmax
    by_cases hcase : Δdeny < β₀_sup * Δ₀
    · have hΔ₀_pos : 0 < Δ₀ := by nlinarith
      obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hβ₀_gt⟩ := (lt_csSup_iff (bddAbove_approvalProb_image P X τ
        H.nullSet) (hne₀.image _)).mp ((div_lt_iff₀ hΔ₀_pos).mpr hcase)
      have hQ₀ := dirac_mem_eq_one H.measurableSet_nullSet hθ₀
      obtain ⟨hcov₀, hgain₀⟩ := hcov_null (Measure.dirac θ₀) hQ₀
      have hexp := expectedOptInUtility_cond (Measure.dirac θ₀) hX hR hIndep hU τ hR_nn
        (hcomp_int (Measure.dirac θ₀))
      have hopt : OptsIn P (Measure.dirac θ₀) U W₀ C X R τ := by
        rw [optsIn_iff, hexp.2.2.2, hasUncorrelatedRegimeGain_iff.mp hcov₀, hgain₀,
          compositeApprovalProb_dirac_eq P hX θ₀ τ]
        have hmul : Δdeny < approvalProb P X θ₀ τ * Δ₀ := (div_lt_iff₀ hΔ₀_pos).mp hβ₀_gt
        rw [hΔdeny_eq] at hmul
        linarith
      have hutil := hmax (Measure.dirac θ₀)
      have happ := compProd_jointApprovalSet_ne_zero_of_optsIn P (Measure.dirac θ₀) hΔdeny_pos hopt
      have hsum := bayesFDR_add_posteriorAltProb H P (Measure.dirac θ₀) X τ happ
      rw [posteriorAltProb_dirac_null P hθ₀ X τ, add_zero] at hsum
      rw [principalUtility_of_optsIn hopt, posteriorAltProb_dirac_null P hθ₀ X τ, hsum, mul_zero,
        zero_sub, mul_one] at hutil
      linarith
    · push Not at hcase
      have hcont := continuousAt_knownBetaBound (Δ₀ := Δ₀) (Δ₁ := Δ₁) (Δdeny := Δdeny)
        (ne_of_gt hden_pos)
      have hnhds : ({p : ℝ × ℝ | p.1 < p.2} ∩ {p : ℝ × ℝ | Δdeny < p.2 * Δ₁} ∩
          ((fun p : ℝ × ℝ ↦ knownBetaBound p.1 p.2 Δ₀ Δ₁ Δdeny) ⁻¹'
            Ioi (ω₁ / (ω₁ + ω₀)))) ∈ nhds (β₀_sup, β₁_sup) :=
        Filter.inter_mem (Filter.inter_mem
          ((isOpen_lt continuous_fst continuous_snd).mem_nhds hsup_lt)
          ((isOpen_lt continuous_const (continuous_snd.mul continuous_const)).mem_nhds hβ₁Δ₁_gt))
          (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hnhds
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hu
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hv
      obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hθ₀_gt⟩ := (lt_csSup_iff (bddAbove_approvalProb_image P X τ
        H.nullSet) (hne₀.image _)).mp (sub_lt_self β₀_sup hδ₀_pos)
      obtain ⟨_, ⟨θ₁, hθ₁, rfl⟩, hθ₁_gt⟩ := (lt_csSup_iff (bddAbove_approvalProb_image P X τ
        H.altSet) (hne₁.image _)).mp (sub_lt_self β₁_sup hδ₁_pos)
      have hβ₀_le := approvalProb_le_supNullApprovalProb P X τ hθ₀
      have hβ₁_le := approvalProb_le_supAltApprovalProb P X τ hθ₁
      have hu_mem : approvalProb P X θ₀ τ ∈ u :=
        hδ₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hv_mem : approvalProb P X θ₁ τ ∈ v :=
        hδ₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      obtain ⟨⟨hpow, hideal_lt⟩, hbound_gt⟩ := huv (mk_mem_prod hu_mem hv_mem)
      have hQ₀ := dirac_mem_eq_one H.measurableSet_nullSet hθ₀
      have hQ₁ := dirac_mem_eq_one H.measurableSet_altSet hθ₁
      obtain ⟨hcov₀, hgain₀⟩ := hcov_null (Measure.dirac θ₀) hQ₀
      obtain ⟨hcov₁, hgain₁⟩ := hcov_alt (Measure.dirac θ₁) hQ₁
      have hβ₀_eq := compositeApprovalProb_dirac_eq P hX θ₀ τ
      have hβ₁_eq := compositeApprovalProb_dirac_eq P hX θ₁ τ
      have hnondeg : compositeApprovalProb P (Measure.dirac θ₀) X τ *
          compositeUtilityGain P (Measure.dirac θ₀) U W₀ C R ≤ Δdeny := by
        rw [hβ₀_eq, hgain₀]
        exact le_trans (mul_le_mul_of_nonneg_right hβ₀_le hΔ_bounds.1) hcase
      have hideal : Δdeny ≤ compositeApprovalProb P (Measure.dirac θ₁) X τ *
          compositeUtilityGain P (Measure.dirac θ₁) U W₀ C R := by
        rw [hβ₁_eq, hgain₁]; exact hideal_lt.le
      obtain ⟨q₀, hq₀, _, hopt_mix, hfdr_eq⟩ := thmBound_sharpness hQ₀ hQ₁ hX hR hStoch hIndep hU
        τ hR_nn hint (hcomp_int (Measure.dirac θ₀)) (hcomp_int (Measure.dirac θ₁)) hcov₀ hcov₁
        (by simpa [hβ₀_eq, hβ₁_eq] using hpow) (by simpa [hgain₁] using hΔ₁_pos) hideal hnondeg
      let Qmix := mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁)
      have : IsProbabilityMeasure Qmix :=
        isProbabilityMeasure_mixturePrior hq₀ (Measure.dirac θ₀) (Measure.dirac θ₁)
      have hfdr_gt : ω₁ / (ω₁ + ω₀) < bayesFDR H P Qmix X τ := by
        rw [hfdr_eq, hβ₀_eq, hβ₁_eq, hgain₀, hgain₁]; exact hbound_gt
      have hutil := hmax Qmix
      rw [principalUtility_eq_mul_sub_bayesFDR hΔdeny_pos (ne_of_gt hω_pos) hopt_mix] at hutil
      have hmul_neg := mul_neg_of_pos_of_neg hω_pos (show ω₁ / (ω₀ + ω₁) - bayesFDR H P Qmix X τ
        < 0 by rw [add_comm ω₀ ω₁]; linarith)
      linarith
  · intro hbound
    rw [isMaximinOptimal_iff_forall_nonneg hne₀ hω₀.le]
    intro Q _
    by_cases hopt : OptsIn P Q U W₀ C X R τ
    · have hideal_sup : Δdeny ≤ β₁_sup * Δ₁ := by
        have hexp := expectedOptInUtility_cond Q hX hR hIndep hU τ hR_nn (hcomp_int Q)
        have hpart := optsIn_iff.mp hopt
        rw [hexp.2.2.2, compositeApprovalUtilityGain_def] at hpart
        have hpt_le : ∀ θ : Θ,
            approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ ≤ β₁_sup * Δ₁ := by
          intro θ
          by_cases hθ : θ ∈ H.nullSet
          · rw [hg₀ θ hθ]
            exact mul_le_mul (le_trans (approvalProb_le_supNullApprovalProb P X τ hθ) hsup_lt.le)
              hΔ_bounds.2 hΔ_bounds.1 hβ₁_sup_pos.le
          · have hθ₁ := H.mem_altSet_iff.mpr hθ
            rw [hg₁ θ hθ₁]
            exact mul_le_mul_of_nonneg_right (approvalProb_le_supAltApprovalProb P X τ hθ₁)
              (le_trans hΔ_bounds.1 hΔ_bounds.2)
        have hint_le : (∫ θ, approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ ∂Q) ≤
            β₁_sup * Δ₁ := by
          calc
            (∫ θ, approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ ∂Q) ≤
                ∫ _, β₁_sup * Δ₁ ∂Q := integral_mono hexp.2.2.1 (integrable_const _) hpt_le
            _ = β₁_sup * Δ₁ := by simp [probReal_univ]
        rw [hΔdeny_eq]; linarith
      have hΔ₁_pos : 0 < Δ₁ := by nlinarith [hΔdeny_pos, hβ₁_sup_pos]
      have hpsi_nn := knownBetaBound_nonneg hβ₀_sup_nn hsup_lt hΔ_bounds.2 hΔdeny_pos hideal_sup
      have hnondeg_sup : β₀_sup * Δ₀ < Δdeny :=
        null_mul_lt_deny_of_knownBetaBound_lt_one hβ₀_sup_nn hsup_lt hΔ_bounds.2 hΔdeny_pos
          (lt_of_le_of_lt hbound hω_lt_one)
      have hfdr_le : bayesFDR H P Q X τ ≤ tildePsi H P X τ Δ₀ Δ₁ Δdeny := by
        by_cases hQ₀_zero : Q H.nullSet = 0
        · rw [bayesFDR_eq_zero_of_nullSet_eq_zero H P Q hX τ hQ₀_zero]; exact hpsi_nn
        · by_cases hQ₁_zero : Q H.altSet = 0
          · exfalso
            have hae : ∀ᵐ θ ∂Q, θ ∈ H.nullSet := by
              rw [ae_iff]; change Q H.nullSetᶜ = 0; rwa [← H.altSet_eq_compl]
            have hexp := expectedOptInUtility_cond Q hX hR hIndep hU τ hR_nn (hcomp_int Q)
            have hpart := optsIn_iff.mp hopt
            rw [hexp.2.2.2, compositeApprovalUtilityGain_def] at hpart
            have hint_lt : (∫ θ, approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ ∂Q) ≤
                β₀_sup * Δ₀ := by
              calc
                (∫ θ, approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ ∂Q) ≤
                    ∫ _, β₀_sup * Δ₀ ∂Q := by
                  refine integral_mono_ae hexp.2.2.1 (integrable_const _) ?_
                  filter_upwards [hae] with θ hθ
                  rw [hg₀ θ hθ]
                  exact mul_le_mul_of_nonneg_right
                    (approvalProb_le_supNullApprovalProb P X τ hθ) hΔ_bounds.1
                _ = β₀_sup * Δ₀ := by simp [probReal_univ]
            rw [hΔdeny_eq] at hnondeg_sup; linarith
          · have : IsProbabilityMeasure (Q[|H.nullSet]) := cond_isProbabilityMeasure hQ₀_zero
            have : IsProbabilityMeasure (Q[|H.altSet]) := cond_isProbabilityMeasure hQ₁_zero
            have hQ₀ := cond_apply_self hQ₀_zero (measure_ne_top Q H.nullSet)
            have hQ₁ := cond_apply_self hQ₁_zero (measure_ne_top Q H.altSet)
            obtain ⟨hcov₀, hgain₀⟩ := hcov_null (Q[|H.nullSet]) hQ₀
            obtain ⟨hcov₁, hgain₁⟩ := hcov_alt (Q[|H.altSet]) hQ₁
            have hβ₀_le := compositeApprovalProb_le_supNullApprovalProb P (Q[|H.nullSet]) hQ₀ hX τ
            have hβ₁_le := compositeApprovalProb_le_supAltApprovalProb P (Q[|H.altSet]) hQ₁ hX τ
            have hnondeg_cond : compositeApprovalProb P (Q[|H.nullSet]) X τ *
                compositeUtilityGain P (Q[|H.nullSet]) U W₀ C R < Δdeny := by
              rw [hgain₀]
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hβ₀_le hΔ_bounds.1) hnondeg_sup
            have hdecomp := eq_mixturePrior_cond H Q
            have hopt_mix : OptsIn P
                (mixturePrior (H.priorNullProb Q) (Q[|H.nullSet]) (Q[|H.altSet]))
                U W₀ C X R τ := by rwa [← hdecomp]
            obtain ⟨hideal_cond, hβ₁_cond_pos, hfdr_cond⟩ :=
              thmBound_upper_of_nondeg hQ₀ hQ₁ hX hR hIndep hU τ hR_nn
                (hcomp_int (Q[|H.nullSet])) (hcomp_int (Q[|H.altSet])) hcov₀ hcov₁ hΔdeny_pos
                hnondeg_cond (H.priorNullProb_mem_Icc Q) hopt_mix
            have hfdr_Q : bayesFDR H P Q X τ ≤
                knownBetaBound (compositeApprovalProb P (Q[|H.nullSet]) X τ)
                  (compositeApprovalProb P (Q[|H.altSet]) X τ) Δ₀ Δ₁ Δdeny := by
              rwa [← hdecomp, hgain₀, hgain₁] at hfdr_cond
            have hβ₀_cond_nn := compositeApprovalProb_nonneg P (Q[|H.nullSet]) X τ
            have hden_cond := knownBetaBound_denom_pos_of_nondeg hβ₀_cond_nn hβ₁_cond_pos
              (by simpa [hgain₀] using hnondeg_cond) (by simpa [hgain₁] using hideal_cond)
            have hden_mid := knownBetaBound_denom_pos_of_nondeg hβ₀_cond_nn hβ₁_sup_pos
              (by simpa [hgain₀] using hnondeg_cond) hideal_sup
            have hden_sup := knownBetaBound_denom_pos hβ₀_sup_nn hsup_lt hΔ_bounds.2 hΔdeny_pos
            exact le_trans hfdr_Q (knownBetaBound_mono_beta_of_den hβ₀_cond_nn hβ₀_le
              hβ₁_cond_pos hβ₁_le hΔdeny_pos (by simpa [hgain₁] using hideal_cond)
              (by simpa [hgain₀] using hnondeg_cond.le) hden_cond hden_mid hden_sup)
      rw [principalUtility_eq_mul_sub_bayesFDR hΔdeny_pos (ne_of_gt hω_pos) hopt]
      exact mul_nonneg hω_pos.le
        (sub_nonneg.mpr (by rw [add_comm ω₀ ω₁]; exact le_trans hfdr_le hbound))
    · rw [principalUtility_of_not_optsIn hopt]

end Papers.arxiv_2412_16452
