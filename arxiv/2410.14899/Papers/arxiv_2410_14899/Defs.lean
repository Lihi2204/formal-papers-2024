module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongze Cai, Hansheng Jiang, Xiaocheng Li,
   "Out-of-distribution Robust Optimization", arXiv:2410.14899v1,
   https://arxiv.org/abs/2410.14899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Statistics.Conformal.PinballLoss
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Kernel.Composition.CompProd

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Definitions and Reformulations for Out-of-Distribution Contextual Robust Optimization

Core optimization formulations, distribution-shift structures, and Algorithm 1 (`BUQ-OOD`)
constructions for out-of-distribution contextual robust linear programming.

## Main declarations

- `Papers.arxiv_2410_14899.stdLPVal`: standard-form linear program optimal value.
- `Papers.arxiv_2410_14899.condExpLPVal`: risk-neutral contextual LP optimal value.
- `Papers.arxiv_2410_14899.condVaRObj`, `Papers.arxiv_2410_14899.condVaRLPVal`:
  risk-sensitive conditional VaR objective and optimal value.
- `Papers.arxiv_2410_14899.erealWorstCaseObj`, `Papers.arxiv_2410_14899.tractableWorstCaseObj`,
  `Papers.arxiv_2410_14899.tractableLPVal`: worst-case uncertainty-set objectives and robust LP
  value.
- `Papers.arxiv_2410_14899.isLeast_erealWorstCaseObj_condVaR`,
  `Papers.arxiv_2410_14899.intractableLPVal_eq_condVaRLPVal`,
  `Papers.arxiv_2410_14899.condVaRObj_le_tractableWorstCaseObj`,
  `Papers.arxiv_2410_14899.boxWorstCase_eq_dotProduct`: equivalence between conditional VaR LP and
  minimum-coverage uncertainty-set LP, coverage upper bound, and closed-form box inner maximization.
- `Papers.arxiv_2410_14899.IsCovariateShift`, `Papers.arxiv_2410_14899.IsLabelShift`,
  `Papers.arxiv_2410_14899.densityRatio`: distribution-shift structures and density ratio.
- `Papers.arxiv_2410_14899.residualVec`, `Papers.arxiv_2410_14899.empiricalPinballObj`,
  `Papers.arxiv_2410_14899.lowerCostBound`, `Papers.arxiv_2410_14899.upperCostBound`,
  `Papers.arxiv_2410_14899.boxUncertaintySet`, `Papers.arxiv_2410_14899.tildeEta`,
  `Papers.arxiv_2410_14899.conformalScale`, `Papers.arxiv_2410_14899.oodBoxUncertaintySet`:
  Algorithm 1 constructions and exact membership/minimality equivalences.
- `Papers.arxiv_2410_14899.IsUniformlyBoundedRatio`,
  `Papers.arxiv_2410_14899.approxTestDensity`, `Papers.arxiv_2410_14899.approxTestMeasure`:
  uniform density-ratio boundedness assumption and induced estimated test distribution.

## Source correspondence

From `main.tex` (`arXiv:2410.14899v1`):
- `\label{lp:std}` (`main.tex:161-165`): `stdLPVal`.
- `\label{lp:condi_exp}` (`main.tex:174-178`): `condExpLPVal`.
- `\label{lp:condi_var}` (`main.tex:187-193`): `condVaRObj`, `condVaRLPVal`.
- `\label{opt:intractable}` (`main.tex:198-201`): `erealWorstCaseObj`,
  `isLeast_erealWorstCaseObj_condVaR`, `intractableLPVal_eq_condVaRLPVal`.
- `\label{opt:tractable}` (`main.tex:205-208`) and `\label{opt:dist_shift_OPT}`
  (`main.tex:260-263`): `tractableWorstCaseObj`, `tractableLPVal`,
  `condVaRObj_le_tractableWorstCaseObj`, `condVaRLPVal_le_tractableLPVal`.
- `\label{subsec:distshift_intro}` (`main.tex:231-234, 266-268`): `IsCovariateShift`,
  `IsLabelShift`, `densityRatio`, `densityRatio_eq_marginal_of_covariateShift`,
  `densityRatio_eq_marginal_of_labelShift`.
- `\label{alg:BUQ-OOD}` and `\label{scaleCaliber1}` (`main.tex:301-345, 980-993`): `residualVec`,
  `empiricalPinballObj`, `lowerCostBound`, `upperCostBound`, `boxUncertaintySet`, `tildeEta`,
  `conformalScale`, `oodBoxUncertaintySet`.
- `\label{assump:u_l_bound}` (`main.tex:354-360`): `IsUniformlyBoundedRatio`,
  `isUniformlyBoundedRatio_max_min`.
- `\label{eq:approx_density}` (`main.tex:378-380`): `approxTestDensity`, `approxTestMeasure`,
  `isProbabilityMeasure_approxTestMeasure`, `approxTestMeasure_withDensity_eq`.

## Formalization Notes

None in §§2–3.2.
-/

public section

namespace Papers.arxiv_2410_14899

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. Contextual Linear Programming and VaR Uncertainty-Set Reformulation -/

section ContextualLP

/-- Coordinatewise conditional expectation vector `k ↦ ∫ c, c k ∂(P_cz z)`. -/
noncomputable def condMeanCost {ι Z : Type*} [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (z : Z) : ι → ℝ :=
  fun k ↦ ∫ c, c k ∂(P_cz z)

lemma condMeanCost_def {ι Z : Type*} [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (z : Z) :
    condMeanCost P_cz z = fun k ↦ ∫ c, c k ∂(P_cz z) := by rfl

@[simp]
lemma condMeanCost_apply {ι Z : Type*} [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (z : Z) (k : ι) :
    condMeanCost P_cz z k = ∫ c, c k ∂(P_cz z) := by rfl

section FintypeLP

variable {m ι Z : Type*} [Fintype ι]

/-- Feasible set `{x | A *ᵥ x = b ∧ 0 ≤ x}` of a standard-form linear program. -/
def stdLPFeasibleSet (A : Matrix m ι ℝ) (b : m → ℝ) : Set (ι → ℝ) :=
  {x | A *ᵥ x = b ∧ 0 ≤ x}

lemma stdLPFeasibleSet_def (A : Matrix m ι ℝ) (b : m → ℝ) :
    stdLPFeasibleSet A b = {x | A *ᵥ x = b ∧ 0 ≤ x} := by rfl

@[simp]
lemma mem_stdLPFeasibleSet_iff {A : Matrix m ι ℝ} {b : m → ℝ} {x : ι → ℝ} :
    x ∈ stdLPFeasibleSet A b ↔ A *ᵥ x = b ∧ 0 ≤ x := by rfl

/-- Optimal objective value `min {c ⬝ᵥ x | A *ᵥ x = b, x ≥ 0}` of a standard-form LP. -/
noncomputable def stdLPVal (c : ι → ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ c ⬝ᵥ x) '' stdLPFeasibleSet A b)

lemma stdLPVal_def (c : ι → ℝ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    stdLPVal c A b = sInf ((fun x : ι → ℝ ↦ c ⬝ᵥ x) '' stdLPFeasibleSet A b) := by rfl

/-- Risk-neutral contextual LP optimal value `min {𝔼[c | z] ⬝ᵥ x | A *ᵥ x = b, x ≥ 0}`. -/
noncomputable def condExpLPVal [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (z : Z) (A : Matrix m ι ℝ) (b : m → ℝ) : ℝ :=
  stdLPVal (condMeanCost P_cz z) A b

lemma condExpLPVal_def [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (z : Z) (A : Matrix m ι ℝ) (b : m → ℝ) :
    condExpLPVal P_cz z A b = stdLPVal (condMeanCost P_cz z) A b := by rfl

/-- Risk-sensitive conditional Value-at-Risk objective `VaR_α(c ⬝ᵥ x | z)`. -/
noncomputable def condVaRObj [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (α : ℝ) (z : Z) (x : ι → ℝ) : ℝ :=
  rvValueAtRisk (P_cz z) α (fun c ↦ c ⬝ᵥ x)

lemma condVaRObj_def [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (α : ℝ) (z : Z) (x : ι → ℝ) :
    condVaRObj P_cz α z x = rvValueAtRisk (P_cz z) α (fun c ↦ c ⬝ᵥ x) := by rfl

@[simp]
lemma condVaRObj_apply [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (α : ℝ) (z : Z) (x : ι → ℝ) :
    condVaRObj P_cz α z x = ((P_cz z).map (fun c ↦ c ⬝ᵥ x)).quantile α := by
  simp [condVaRObj_def]

/-- Risk-sensitive contextual LP optimal value `min {VaR_α(c ⬝ᵥ x | z) | A *ᵥ x = b, x ≥ 0}`. -/
noncomputable def condVaRLPVal [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (α : ℝ) (z : Z) (A : Matrix m ι ℝ) (b : m → ℝ) : ℝ :=
  sInf (condVaRObj P_cz α z '' stdLPFeasibleSet A b)

lemma condVaRLPVal_def [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) (α : ℝ) (z : Z) (A : Matrix m ι ℝ) (b : m → ℝ) :
    condVaRLPVal P_cz α z A b = sInf (condVaRObj P_cz α z '' stdLPFeasibleSet A b) := by rfl

/-- Extended-real worst-case linear objective `sup_{c ∈ U} (c ⬝ᵥ x)` over an uncertainty set `U`. -/
noncomputable def erealWorstCaseObj (U : Set (ι → ℝ)) (x : ι → ℝ) : EReal :=
  sSup ((fun c : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' U)

lemma erealWorstCaseObj_def (U : Set (ι → ℝ)) (x : ι → ℝ) :
    erealWorstCaseObj U x = sSup ((fun c : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' U) := by rfl

/-- Real-valued worst-case linear objective `sup_{c ∈ U} (c ⬝ᵥ x)` on a fixed uncertainty set. -/
noncomputable def tractableWorstCaseObj (U : Set (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  sSup ((fun c : ι → ℝ ↦ c ⬝ᵥ x) '' U)

lemma tractableWorstCaseObj_def (U : Set (ι → ℝ)) (x : ι → ℝ) :
    tractableWorstCaseObj U x = sSup ((fun c : ι → ℝ ↦ c ⬝ᵥ x) '' U) := by rfl

/-- Optimal value `LP(U) = min_x max_{c ∈ U} {c ⬝ᵥ x | A *ᵥ x = b, x ≥ 0}` of the fixed-set
robust LP approximation. -/
noncomputable def tractableLPVal (U : Set (ι → ℝ)) (A : Matrix m ι ℝ) (b : m → ℝ) : ℝ :=
  sInf (tractableWorstCaseObj U '' stdLPFeasibleSet A b)

lemma tractableLPVal_def (U : Set (ι → ℝ)) (A : Matrix m ι ℝ) (b : m → ℝ) :
    tractableLPVal U A b = sInf (tractableWorstCaseObj U '' stdLPFeasibleSet A b) := by rfl

private lemma measurable_dotProduct_left (x : ι → ℝ) : Measurable (fun c : ι → ℝ ↦ c ⬝ᵥ x) :=
  (continuous_id.dotProduct continuous_const).measurable

/-- Any measurable uncertainty set `U` with probability coverage at least `α ∈ (0, 1)` under `μ`
has extended-real worst-case objective at least `VaR_α(c ⬝ᵥ x)`. -/
theorem condVaR_le_erealWorstCaseObj {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {U : Set (ι → ℝ)} (hU : MeasurableSet U)
    (hcov : α ≤ μ.real U) (x : ι → ℝ) :
    ((rvValueAtRisk μ α (fun c ↦ c ⬝ᵥ x) : ℝ) : EReal) ≤ erealWorstCaseObj U x := by
  have _ := hU
  have hne : U.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hcov
    linarith
  obtain ⟨c₀, hc₀⟩ := hne
  rw [erealWorstCaseObj_def]
  have hbot : sSup ((fun c : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' U) ≠ ⊥ := by
    intro hEq
    have hle : ((c₀ ⬝ᵥ x : ℝ) : EReal) ≤ ⊥ := hEq ▸ le_sSup ⟨c₀, hc₀, rfl⟩
    exact EReal.coe_ne_bot (c₀ ⬝ᵥ x) (le_bot_iff.mp hle)
  rcases eq_top_or_lt_top (sSup ((fun c : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' U)) with htop | hlt
  · simp [htop]
  · lift sSup ((fun c : ι → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' U) to ℝ using ⟨hlt.ne, hbot⟩ with t ht
    rw [EReal.coe_le_coe_iff, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.quantile_le_iff _ hα0 hα1]
    have hmeas := measurable_dotProduct_left x
    have hsub : U ⊆ (fun c : ι → ℝ ↦ c ⬝ᵥ x) ⁻¹' Iic t := by
      intro c hc
      have hle : ((c ⬝ᵥ x : ℝ) : EReal) ≤ (t : EReal) := ht ▸ le_sSup ⟨c, hc, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
    have hcdf : cdf (μ.map (fun c : ι → ℝ ↦ c ⬝ᵥ x)) t =
        μ.real ((fun c : ι → ℝ ↦ c ⬝ᵥ x) ⁻¹' Iic t) := by
      rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic, measureReal_def]
    rw [hcdf]
    exact hcov.trans (measureReal_mono hsub)

/-- Exact attainment of `VaR_α(c ⬝ᵥ x)` as the minimum of `sup_{c ∈ U} (c ⬝ᵥ x)` over all
measurable sets `U` satisfying `μ(U) ≥ α`. -/
theorem isLeast_erealWorstCaseObj_condVaR {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ι → ℝ) :
    IsLeast
      {v : EReal | ∃ U : Set (ι → ℝ), MeasurableSet U ∧ α ≤ μ.real U ∧ erealWorstCaseObj U x = v}
      ((rvValueAtRisk μ α (fun c ↦ c ⬝ᵥ x) : ℝ) : EReal) := by
  let q : ℝ := rvValueAtRisk μ α (fun c ↦ c ⬝ᵥ x)
  have hmeas := measurable_dotProduct_left x
  refine ⟨?_, ?_⟩
  · let Ustar : Set (ι → ℝ) := {c : ι → ℝ | c ⬝ᵥ x ≤ q}
    refine ⟨Ustar, hmeas measurableSet_Iic, ?_, ?_⟩
    · have hle : α ≤ cdf (μ.map (fun c : ι → ℝ ↦ c ⬝ᵥ x)) q := by
        simpa [q, rvValueAtRisk_apply, valueAtRisk_apply] using
          Measure.le_cdf_quantile (μ.map (fun c : ι → ℝ ↦ c ⬝ᵥ x)) hα1
      rwa [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic,
        ← measureReal_def] at hle
    · rw [erealWorstCaseObj_def]
      apply le_antisymm
      · exact sSup_le fun _ ⟨c, hc, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr hc
      · by_cases hx : ∃ j : ι, x j ≠ 0
        · obtain ⟨j, hxj⟩ := hx
          classical
          let cStar : ι → ℝ := Pi.single j (q / x j)
          have hcStar : cStar ⬝ᵥ x = q := by
            simp [cStar, div_mul_cancel₀ _ hxj]
          exact le_sSup ⟨cStar, hcStar.le, congrArg Real.toEReal hcStar⟩
        · push Not at hx
          have hx0 : x = 0 := funext hx
          have hq0 : q = 0 := by
            have hq_eq : q = ((μ.map (fun c : ι → ℝ ↦ c ⬝ᵥ x)).quantile α) := by
              simp [q]
            have hmap : μ.map (fun c : ι → ℝ ↦ c ⬝ᵥ (0 : ι → ℝ)) = Measure.dirac 0 := by simp
            rw [hq_eq, hx0, hmap]
            apply le_antisymm
            · rw [Measure.quantile_le_iff _ hα0 hα1]
              have hcdf0 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
                rw [cdf_eq_real]
                simp
              linarith
            · by_contra hlt
              push Not at hlt
              have hcdf_zero : cdf (Measure.dirac (0 : ℝ)) ((Measure.dirac 0).quantile α) = 0 := by
                rw [cdf_eq_real]
                have hnot : (0 : ℝ) ∉ Iic ((Measure.dirac (0 : ℝ)).quantile α) :=
                  fun hmem ↦ not_le_of_gt hlt hmem
                simp [hnot]
              have hle_cdf := Measure.le_cdf_quantile (Measure.dirac (0 : ℝ)) hα1
              linarith
          change (q : EReal) ≤ _
          rw [hq0]
          exact le_sSup ⟨0, by simp [Ustar, hx0, hq0], by simp [hx0]⟩
  · rintro _ ⟨U, hU, hcov, rfl⟩
    exact condVaR_le_erealWorstCaseObj hα0 hα1 hU hcov x

/-- Exact equivalence between the joint `(x, U)` coverage-constrained worst-case LP and the
conditional VaR LP in `EReal`. -/
theorem intractableLPVal_eq_condVaRLPVal [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) [IsMarkovKernel P_cz] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : Z) (A : Matrix m ι ℝ) (b : m → ℝ) :
    sInf {v : EReal | ∃ x ∈ stdLPFeasibleSet A b, ∃ U : Set (ι → ℝ),
      MeasurableSet U ∧ α ≤ (P_cz z).real U ∧ erealWorstCaseObj U x = v} =
    sInf ((fun x ↦ ((condVaRObj P_cz α z x : ℝ) : EReal)) '' stdLPFeasibleSet A b) := by
  apply le_antisymm
  · refine le_sInf fun v hv ↦ ?_
    rcases hv with ⟨x, hx, rfl⟩
    obtain ⟨⟨U, hU, hcov, hEq⟩, _⟩ := isLeast_erealWorstCaseObj_condVaR (μ := P_cz z) hα0 hα1 x
    exact sInf_le ⟨x, hx, U, hU, hcov, by simpa [condVaRObj_def] using hEq⟩
  · refine le_sInf fun v hv ↦ ?_
    rcases hv with ⟨x, hx, U, hU, hcov, rfl⟩
    have hle : ((condVaRObj P_cz α z x : ℝ) : EReal) ≤ erealWorstCaseObj U x := by
      simpa [condVaRObj_def] using
        condVaR_le_erealWorstCaseObj (μ := P_cz z) hα0 hα1 hU hcov x
    have hmem : ((condVaRObj P_cz α z x : ℝ) : EReal) ∈
        (fun x ↦ ((condVaRObj P_cz α z x : ℝ) : EReal)) '' stdLPFeasibleSet A b :=
      ⟨x, hx, rfl⟩
    exact (sInf_le hmem).trans hle

/-- Real-valued upper bound: whenever a fixed measurable uncertainty set `U` covers `c | z` with
probability at least `α` and `c ↦ c ⬝ᵥ x` is bounded above on `U`, `VaR_α(c ⬝ᵥ x | z)` does not
exceed `sup_{c ∈ U} (c ⬝ᵥ x)`. -/
theorem condVaRObj_le_tractableWorstCaseObj [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) [IsMarkovKernel P_cz] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : Z) {U : Set (ι → ℝ)} (hU : MeasurableSet U) (hcov : α ≤ (P_cz z).real U)
    {x : ι → ℝ} (hbdd : BddAbove ((fun c : ι → ℝ ↦ c ⬝ᵥ x) '' U)) :
    condVaRObj P_cz α z x ≤ tractableWorstCaseObj U x := by
  have hle : ((condVaRObj P_cz α z x : ℝ) : EReal) ≤ erealWorstCaseObj U x := by
    simpa [condVaRObj_def] using
      condVaR_le_erealWorstCaseObj (μ := P_cz z) hα0 hα1 hU hcov x
  have hsup : erealWorstCaseObj U x ≤ ((tractableWorstCaseObj U x : ℝ) : EReal) := by
    rw [erealWorstCaseObj_def, tractableWorstCaseObj_def]
    refine sSup_le fun v hv ↦ ?_
    rcases hv with ⟨c, hc, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨c, hc, rfl⟩)
  exact EReal.coe_le_coe_iff.mp (hle.trans hsup)

/-- Whenever `U` is measurable with coverage at least `α` and bounded above in every feasible
direction, the fixed-uncertainty-set LP value upper-bounds the conditional VaR LP value on nonempty
feasible sets whose VaR objective is bounded below. -/
theorem condVaRLPVal_le_tractableLPVal [MeasurableSpace Z]
    (P_cz : Kernel Z (ι → ℝ)) [IsMarkovKernel P_cz] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : Z) {U : Set (ι → ℝ)} (hU : MeasurableSet U) (hcov : α ≤ (P_cz z).real U)
    {A : Matrix m ι ℝ} {b : m → ℝ} (hfeas : (stdLPFeasibleSet A b).Nonempty)
    (hbddU : ∀ x ∈ stdLPFeasibleSet A b, BddAbove ((fun c : ι → ℝ ↦ c ⬝ᵥ x) '' U))
    (hbddVaR : BddBelow (condVaRObj P_cz α z '' stdLPFeasibleSet A b)) :
    condVaRLPVal P_cz α z A b ≤ tractableLPVal U A b := by
  rw [condVaRLPVal_def, tractableLPVal_def]
  refine le_csInf (hfeas.image _) fun v hv ↦ ?_
  rcases hv with ⟨x, hx, rfl⟩
  exact (csInf_le hbddVaR ⟨x, hx, rfl⟩).trans
    (condVaRObj_le_tractableWorstCaseObj P_cz hα0 hα1 z hU hcov (hbddU x hx))

/-- Closed-form inner maximization over a box `[lo, hi]` for any nonnegative vector `x ≥ 0`:
`sup_{c ∈ [lo, hi]} (c ⬝ᵥ x) = hi ⬝ᵥ x`. -/
theorem boxWorstCase_eq_dotProduct {lo hi x : ι → ℝ} (hlohi : lo ≤ hi) (hx : ∀ j, 0 ≤ x j) :
    tractableWorstCaseObj (Icc lo hi) x = hi ⬝ᵥ x := by
  rw [tractableWorstCaseObj_def]
  have hmem : hi ∈ Icc lo hi := ⟨hlohi, le_rfl⟩
  have hle : ∀ c ∈ Icc lo hi, c ⬝ᵥ x ≤ hi ⬝ᵥ x := fun c hc ↦ by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc.2 j) (hx j)
  apply le_antisymm
  · refine csSup_le ⟨hi ⬝ᵥ x, hi, hmem, rfl⟩ fun v hv ↦ ?_
    rcases hv with ⟨c, hc, rfl⟩
    exact hle c hc
  · refine le_csSup ⟨hi ⬝ᵥ x, fun v hv ↦ ?_⟩ ⟨hi, hmem, rfl⟩
    rcases hv with ⟨c, hc, rfl⟩
    exact hle c hc

end FintypeLP

end ContextualLP

/-! ### 2. Distribution Shift Structures and Density Ratio -/

section DistributionShift

/-- **Covariate shift** on joint `(c, z)` distributions `P` and `Q`: both distributions share a
common Markov conditional kernel `κ : Kernel Z C` for `c | z`, while `P_z` and `Q_z` may differ. -/
def IsCovariateShift {C Z : Type*} [MeasurableSpace C] [MeasurableSpace Z]
    (P Q : Measure (C × Z)) : Prop :=
  ∃ κ : Kernel Z C, IsMarkovKernel κ ∧
    P = ((P.map Prod.snd).compProd κ).map Prod.swap ∧
    Q = ((Q.map Prod.snd).compProd κ).map Prod.swap

lemma isCovariateShift_def {C Z : Type*} [MeasurableSpace C] [MeasurableSpace Z]
    (P Q : Measure (C × Z)) :
    IsCovariateShift P Q =
      (∃ κ : Kernel Z C, IsMarkovKernel κ ∧
        P = ((P.map Prod.snd).compProd κ).map Prod.swap ∧
        Q = ((Q.map Prod.snd).compProd κ).map Prod.swap) := by rfl

/-- **Label shift** on joint `(c, z)` distributions `P` and `Q`: both distributions share a common
Markov conditional kernel `κ : Kernel C Z` for `z | c`, while `P_c` and `Q_c` may differ. -/
def IsLabelShift {C Z : Type*} [MeasurableSpace C] [MeasurableSpace Z]
    (P Q : Measure (C × Z)) : Prop :=
  ∃ κ : Kernel C Z, IsMarkovKernel κ ∧
    P = (P.map Prod.fst).compProd κ ∧
    Q = (Q.map Prod.fst).compProd κ

lemma isLabelShift_def {C Z : Type*} [MeasurableSpace C] [MeasurableSpace Z]
    (P Q : Measure (C × Z)) :
    IsLabelShift P Q =
      (∃ κ : Kernel C Z, IsMarkovKernel κ ∧
        P = (P.map Prod.fst).compProd κ ∧
        Q = (Q.map Prod.fst).compProd κ) := by rfl

/-- Density ratio `w(x) = q(x) / p(x)` between test density `q` and training density `p`. -/
noncomputable def densityRatio {X : Type*} (q p : X → ℝ) (x : X) : ℝ :=
  q x / p x

lemma densityRatio_def {X : Type*} (q p : X → ℝ) (x : X) :
    densityRatio q p x = q x / p x := by rfl

@[simp]
lemma densityRatio_apply {X : Type*} (q p : X → ℝ) (x : X) :
    densityRatio q p x = q x / p x := by rfl

/-- Under covariate shift at the density level (`p(c, z) = p_z(z) p_{c|z}(c; z)` and
`q(c, z) = q_z(z) p_{c|z}(c; z)` with nonzero conditional density), the joint density ratio reduces
to the marginal covariate density ratio `q_z(z) / p_z(z)`. -/
theorem densityRatio_eq_marginal_of_covariateShift {C Z : Type*} {p q : C × Z → ℝ}
    {pz qz : Z → ℝ} {pCond : C → Z → ℝ} {c : C} {z : Z}
    (hp : p (c, z) = pz z * pCond c z) (hq : q (c, z) = qz z * pCond c z)
    (hCond : pCond c z ≠ 0) :
    densityRatio q p (c, z) = qz z / pz z := by
  rw [densityRatio_apply, hp, hq, mul_div_mul_right _ _ hCond]

/-- Under label shift at the density level (`p(c, z) = p_c(c) p_{z|c}(z; c)` and
`q(c, z) = q_c(c) p_{z|c}(z; c)` with nonzero conditional density), the joint density ratio reduces
to the marginal cost density ratio `q_c(c) / p_c(c)`. -/
theorem densityRatio_eq_marginal_of_labelShift {C Z : Type*} {p q : C × Z → ℝ}
    {pc qc : C → ℝ} {pCond : Z → C → ℝ} {c : C} {z : Z}
    (hp : p (c, z) = pc c * pCond z c) (hq : q (c, z) = qc c * pCond z c)
    (hCond : pCond z c ≠ 0) :
    densityRatio q p (c, z) = qc c / pc c := by
  rw [densityRatio_apply, hp, hq, mul_div_mul_right _ _ hCond]

end DistributionShift

/-! ### 3. Algorithm 1 (`BUQ-OOD`): Residual Quantile Regression and Weighted Box Calibration -/

section Algorithm1

/-- Residual vector `r = c - f̂(z)` between observed cost `c` and predicted cost `f̂(z)`. -/
def residualVec {ι Z : Type*} (fHat : Z → (ι → ℝ)) (c : ι → ℝ) (z : Z) : ι → ℝ :=
  c - fHat z

lemma residualVec_def {ι Z : Type*} (fHat : Z → (ι → ℝ)) (c : ι → ℝ) (z : Z) :
    residualVec fHat c z = c - fHat z := by rfl

@[simp]
lemma residualVec_apply {ι Z : Type*} (fHat : Z → (ι → ℝ)) (c : ι → ℝ) (z : Z) (k : ι) :
    residualVec fHat c z k = c k - fHat z k := by rfl

/-- Empirical coordinatewise pinball-loss quantile regression objective
`∑_{i} ∑_{k} ρ_α(ĥ(z_i)_k - |r_{i,k}|)`. -/
noncomputable def empiricalPinballObj {ι Z : Type*} [Fintype ι] (α : ℝ) {M : ℕ}
    (D1 : Fin M → (ι → ℝ) × Z) (fHat hHat : Z → (ι → ℝ)) : ℝ :=
  ∑ i : Fin M, ∑ k : ι,
    ProbabilityTheory.pinballLoss α (hHat (D1 i).2 k) |residualVec fHat (D1 i).1 (D1 i).2 k|

lemma empiricalPinballObj_def {ι Z : Type*} [Fintype ι] (α : ℝ) {M : ℕ}
    (D1 : Fin M → (ι → ℝ) × Z) (fHat hHat : Z → (ι → ℝ)) :
    empiricalPinballObj α D1 fHat hHat =
      ∑ i : Fin M, ∑ k : ι,
        ProbabilityTheory.pinballLoss α (hHat (D1 i).2 k)
          |residualVec fHat (D1 i).1 (D1 i).2 k| := by rfl

/-- Identity matching `ProbabilityTheory.pinballLoss α u v` to `α (u - v)⁺ + (1 - α) (u - v)⁻`. -/
theorem pinballLoss_eq_posPart_add_negPart (α u v : ℝ) :
    ProbabilityTheory.pinballLoss α u v =
      α * max (u - v) 0 + (1 - α) * max (-(u - v)) 0 := by
  rw [ProbabilityTheory.pinballLoss_eq_ite]
  split_ifs with h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- Scaled upper box endpoint `c̄(η) = f̂(z) + η ĥ(z)`. -/
def upperCostBound {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) : ι → ℝ :=
  fHat z + η • hHat z

lemma upperCostBound_def {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) :
    upperCostBound fHat hHat η z = fHat z + η • hHat z := by rfl

@[simp]
lemma upperCostBound_apply {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) (k : ι) :
    upperCostBound fHat hHat η z k = fHat z k + η * hHat z k := by rfl

/-- Scaled lower box endpoint `c̲(η) = f̂(z) - η ĥ(z)`. -/
def lowerCostBound {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) : ι → ℝ :=
  fHat z - η • hHat z

lemma lowerCostBound_def {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) :
    lowerCostBound fHat hHat η z = fHat z - η • hHat z := by rfl

@[simp]
lemma lowerCostBound_apply {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) (k : ι) :
    lowerCostBound fHat hHat η z k = fHat z k - η * hHat z k := by rfl

/-- Contextual box `[f̂(z) - η ĥ(z), f̂(z) + η ĥ(z)]` for a given scale `η`. -/
def boxUncertaintySet {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) : Set (ι → ℝ) :=
  Icc (lowerCostBound fHat hHat η z) (upperCostBound fHat hHat η z)

lemma boxUncertaintySet_def {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (η : ℝ) (z : Z) :
    boxUncertaintySet fHat hHat η z =
      Icc (lowerCostBound fHat hHat η z) (upperCostBound fHat hHat η z) := by rfl

@[simp]
lemma mem_boxUncertaintySet_iff {ι Z : Type*} {fHat hHat : Z → (ι → ℝ)} {η : ℝ} {z : Z}
    {c : ι → ℝ} :
    c ∈ boxUncertaintySet fHat hHat η z ↔ ∀ k : ι, |fHat z k - c k| ≤ η * hHat z k := by
  rw [boxUncertaintySet_def, mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun k ↦ ?_
  simp only [lowerCostBound_apply, upperCostBound_apply]
  rw [abs_sub_comm, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Minimum nonconformity scale `η̃(c, z) = inf {η ≥ 0 | ∀ k, |f̂(z)_k - c_k| ≤ η ĥ(z)_k}` at which
the box `boxUncertaintySet fHat hHat η z` covers `c`. -/
noncomputable def tildeEta {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (x : (ι → ℝ) × Z) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧ ∀ k : ι, |fHat x.2 k - x.1 k| ≤ η * hHat x.2 k}

lemma tildeEta_def {ι Z : Type*} (fHat hHat : Z → (ι → ℝ)) (x : (ι → ℝ) × Z) :
    tildeEta fHat hHat x =
      sInf {η : ℝ | 0 ≤ η ∧ ∀ k : ι, |fHat x.2 k - x.1 k| ≤ η * hHat x.2 k} := by rfl

/-- When `ι` is finite and nonempty and `hHat` has positive coordinates, `tildeEta` equals the
coordinatewise maximum `sup'_k |f̂(z)_k - c_k| / ĥ(z)_k`. -/
theorem tildeEta_eq_sup' {ι Z : Type*} [Fintype ι] [Nonempty ι] {fHat hHat : Z → (ι → ℝ)}
    (x : (ι → ℝ) × Z) (hh : ∀ k : ι, 0 < hHat x.2 k) :
    tildeEta fHat hHat x =
      Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ |fHat x.2 k - x.1 k| / hHat x.2 k) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun k : ι ↦ |fHat x.2 k - x.1 k| / hHat x.2 k)
  have hM0 : 0 ≤ M := by
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    exact (div_nonneg (abs_nonneg _) (hh k₀).le).trans
      (Finset.le_sup' (fun k : ι ↦ |fHat x.2 k - x.1 k| / hHat x.2 k) (Finset.mem_univ k₀))
  have hMmem : M ∈ {η : ℝ | 0 ≤ η ∧ ∀ k : ι, |fHat x.2 k - x.1 k| ≤ η * hHat x.2 k} := by
    refine ⟨hM0, fun k ↦ ?_⟩
    have hle := Finset.le_sup' (fun j : ι ↦ |fHat x.2 j - x.1 j| / hHat x.2 j) (Finset.mem_univ k)
    exact (div_le_iff₀ (hh k)).mp hle
  rw [tildeEta_def]
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ h ↦ h.1⟩ hMmem
  · refine le_csInf ⟨M, hMmem⟩ fun η hη ↦ ?_
    exact Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ (div_le_iff₀ (hh k)).mpr (hη.2 k)

/-- Nonnegativity of `tildeEta` for finite nonempty index types and positive coordinate scales. -/
theorem tildeEta_nonneg {ι Z : Type*} [Finite ι] [Nonempty ι] {fHat hHat : Z → (ι → ℝ)}
    (x : (ι → ℝ) × Z) (hh : ∀ k : ι, 0 < hHat x.2 k) :
    0 ≤ tildeEta fHat hHat x := by
  cases nonempty_fintype ι
  rw [tildeEta_eq_sup' x hh]
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact (div_nonneg (abs_nonneg _) (hh k₀).le).trans
    (Finset.le_sup' (fun k : ι ↦ |fHat x.2 k - x.1 k| / hHat x.2 k) (Finset.mem_univ k₀))

/-- Under positive coordinate scales `hHat`, `c` lies in `boxUncertaintySet fHat hHat η z` if and
only if `tildeEta fHat hHat (c, z) ≤ η`. -/
theorem mem_boxUncertaintySet_iff_tildeEta_le {ι Z : Type*} [Finite ι] [Nonempty ι]
    {fHat hHat : Z → (ι → ℝ)} {η : ℝ} {z : Z} (hh : ∀ k : ι, 0 < hHat z k) {c : ι → ℝ} :
    c ∈ boxUncertaintySet fHat hHat η z ↔ tildeEta fHat hHat (c, z) ≤ η := by
  cases nonempty_fintype ι
  rw [mem_boxUncertaintySet_iff, tildeEta_eq_sup' (c, z) hh, Finset.sup'_le_iff]
  refine ⟨fun h k _ ↦ (div_le_iff₀ (hh k)).mpr (h k), fun h k ↦ ?_⟩
  exact (div_le_iff₀ (hh k)).mp (h k (Finset.mem_univ k))

/-- General weighted empirical quantile `η̂` for arbitrary nonconformity scores `s` and weights `w`
on a calibration sample `cal : Fin N → X`. -/
noncomputable def weightedScoreQuantile {X : Type*} (α : ℝ) {N : ℕ} (w s : X → ℝ)
    (cal : Fin N → X) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧
    α * (∑ j : Fin N, w (cal j)) ≤
      ∑ i : Fin N, ({x : X | s x ≤ η}.indicator w) (cal i)}

lemma weightedScoreQuantile_def {X : Type*} (α : ℝ) {N : ℕ} (w s : X → ℝ) (cal : Fin N → X) :
    weightedScoreQuantile α w s cal =
      sInf {η : ℝ | 0 ≤ η ∧
        α * (∑ j : Fin N, w (cal j)) ≤
          ∑ i : Fin N, ({x : X | s x ≤ η}.indicator w) (cal i)} := by rfl

/-- Weighted conformal calibration scale `η̂` attaining target weighted empirical coverage `α` on
the box family `boxUncertaintySet fHat hHat η`. -/
noncomputable def conformalScale {ι Z : Type*} (α : ℝ) {N : ℕ} (wHat : ((ι → ℝ) × Z) → ℝ)
    (fHat hHat : Z → (ι → ℝ)) (cal : Fin N → (ι → ℝ) × Z) : ℝ :=
  sInf {η : ℝ | 0 ≤ η ∧
    α * (∑ j : Fin N, wHat (cal j)) ≤
      ∑ i : Fin N,
        ({x : (ι → ℝ) × Z | x.1 ∈ boxUncertaintySet fHat hHat η x.2}.indicator wHat) (cal i)}

lemma conformalScale_def {ι Z : Type*} (α : ℝ) {N : ℕ} (wHat : ((ι → ℝ) × Z) → ℝ)
    (fHat hHat : Z → (ι → ℝ)) (cal : Fin N → (ι → ℝ) × Z) :
    conformalScale α wHat fHat hHat cal =
      sInf {η : ℝ | 0 ≤ η ∧
        α * (∑ j : Fin N, wHat (cal j)) ≤
          ∑ i : Fin N,
            ({x : (ι → ℝ) × Z | x.1 ∈ boxUncertaintySet fHat hHat η x.2}.indicator wHat)
              (cal i)} := by rfl

/-- Under positive coordinate scales `hHat`, `conformalScale` coincides with
`weightedScoreQuantile` applied to `tildeEta fHat hHat`. -/
theorem conformalScale_eq_weightedScoreQuantile {ι Z : Type*} [Finite ι] [Nonempty ι]
    (α : ℝ) {N : ℕ} (wHat : ((ι → ℝ) × Z) → ℝ) {fHat hHat : Z → (ι → ℝ)}
    (hh : ∀ z k, 0 < hHat z k) (cal : Fin N → (ι → ℝ) × Z) :
    conformalScale α wHat fHat hHat cal =
      weightedScoreQuantile α wHat (tildeEta fHat hHat) cal := by
  rw [conformalScale_def, weightedScoreQuantile_def]
  congr 1
  ext η
  have hSet : {x : (ι → ℝ) × Z | x.1 ∈ boxUncertaintySet fHat hHat η x.2} =
      {x : (ι → ℝ) × Z | tildeEta fHat hHat x ≤ η} :=
    Set.ext fun x ↦ mem_boxUncertaintySet_iff_tildeEta_le (hh x.2)
  simp only [Set.mem_ofPred_eq, hSet]

/-- Normalized ratio form of the weighted empirical coverage inequality: when total weight
`∑ j, wHat (cal j)` is positive, `(∑ wHat_i 1{c_i ∈ U(η)}) / (∑ wHat_j) ≥ α` is equivalent to
`α * (∑ wHat_j) ≤ ∑ wHat_i 1{c_i ∈ U(η)}`. -/
theorem calibration_ratio_ge_iff {ι Z : Type*} {N : ℕ} {wHat : ((ι → ℝ) × Z) → ℝ}
    {fHat hHat : Z → (ι → ℝ)} {cal : Fin N → (ι → ℝ) × Z} {α η : ℝ}
    (hsum : 0 < ∑ j : Fin N, wHat (cal j)) :
    α ≤ (∑ i : Fin N,
          ({x : (ι → ℝ) × Z | x.1 ∈ boxUncertaintySet fHat hHat η x.2}.indicator wHat)
            (cal i)) /
        (∑ j : Fin N, wHat (cal j)) ↔
      α * (∑ j : Fin N, wHat (cal j)) ≤
        ∑ i : Fin N,
          ({x : (ι → ℝ) × Z | x.1 ∈ boxUncertaintySet fHat hHat η x.2}.indicator wHat)
            (cal i) :=
  le_div_iff₀ hsum

/-- Calibrated contextual box uncertainty set `U_α(z) = [f̂(z) - η̂ ĥ(z), f̂(z) + η̂ ĥ(z)]`. -/
noncomputable def oodBoxUncertaintySet {ι Z : Type*} (α : ℝ) {N : ℕ}
    (wHat : ((ι → ℝ) × Z) → ℝ) (fHat hHat : Z → (ι → ℝ)) (cal : Fin N → (ι → ℝ) × Z)
    (z : Z) : Set (ι → ℝ) :=
  boxUncertaintySet fHat hHat (conformalScale α wHat fHat hHat cal) z

lemma oodBoxUncertaintySet_def {ι Z : Type*} (α : ℝ) {N : ℕ} (wHat : ((ι → ℝ) × Z) → ℝ)
    (fHat hHat : Z → (ι → ℝ)) (cal : Fin N → (ι → ℝ) × Z) (z : Z) :
    oodBoxUncertaintySet α wHat fHat hHat cal z =
      boxUncertaintySet fHat hHat (conformalScale α wHat fHat hHat cal) z := by rfl

end Algorithm1

/-! ### 4. Assumption 1 and Estimated Test Distribution -/

section BoundedRatioAndApproxMeasure

/-- Uniform positive lower and upper bounds `0 < w̲ ≤ ŵ(x) ≤ w̄` on a weight or density-ratio
function. -/
def IsUniformlyBoundedRatio {X : Type*} (wLo wHi : ℝ) (wHat : X → ℝ) : Prop :=
  0 < wLo ∧ 0 < wHi ∧ ∀ x : X, wLo ≤ wHat x ∧ wHat x ≤ wHi

lemma isUniformlyBoundedRatio_def {X : Type*} (wLo wHi : ℝ) (wHat : X → ℝ) :
    IsUniformlyBoundedRatio wLo wHi wHat =
      (0 < wLo ∧ 0 < wHi ∧ ∀ x : X, wLo ≤ wHat x ∧ wHat x ≤ wHi) := by rfl

@[simp]
lemma isUniformlyBoundedRatio_iff {X : Type*} {wLo wHi : ℝ} {wHat : X → ℝ} :
    IsUniformlyBoundedRatio wLo wHi wHat ↔
      0 < wLo ∧ 0 < wHi ∧ ∀ x : X, wLo ≤ wHat x ∧ wHat x ≤ wHi := by rfl

/-- Any estimated ratio satisfies `IsUniformlyBoundedRatio wLo wHi` after clamping to `[wLo, wHi]`
with `0 < wLo ≤ wHi`. -/
theorem isUniformlyBoundedRatio_max_min {X : Type*} {wLo wHi : ℝ} (hLo : 0 < wLo)
    (hLoHi : wLo ≤ wHi) (w : X → ℝ) :
    IsUniformlyBoundedRatio wLo wHi (fun x ↦ max wLo (min wHi (w x))) :=
  ⟨hLo, hLo.trans_le hLoHi, fun x ↦ ⟨le_max_left _ _, max_le hLoHi (min_le_left (wHi) (w x))⟩⟩

/-- Normalized estimated test density `q̂(x) = ŵ(x) p(x) / ∫ ŵ(y) p(y) dμ(y)`. -/
noncomputable def approxTestDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (wHat p : X → ℝ) (x : X) : ℝ :=
  (wHat x * p x) / ∫ y, wHat y * p y ∂μ

lemma approxTestDensity_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (wHat p : X → ℝ) (x : X) :
    approxTestDensity μ wHat p x = (wHat x * p x) / ∫ y, wHat y * p y ∂μ := by rfl

/-- Estimated test probability measure `Q̂` obtained by reweighting a training probability measure
`P` with `ŵ(x) / ∫ ŵ dP`. -/
noncomputable def approxTestMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    (wHat : X → ℝ) : Measure X :=
  P.withDensity (fun x ↦ ENNReal.ofReal (wHat x / ∫ y, wHat y ∂P))

lemma approxTestMeasure_def {X : Type*} [MeasurableSpace X] (P : Measure X) (wHat : X → ℝ) :
    approxTestMeasure P wHat =
      P.withDensity (fun x ↦ ENNReal.ofReal (wHat x / ∫ y, wHat y ∂P)) := by rfl

/-- Under `IsUniformlyBoundedRatio` and measurability of `wHat`, the reweighted measure
`approxTestMeasure P wHat` of a probability measure `P` is a probability measure. -/
theorem isProbabilityMeasure_approxTestMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {wLo wHi : ℝ} {wHat : X → ℝ}
    (hw : IsUniformlyBoundedRatio wLo wHi wHat) (hwm : Measurable wHat) :
    IsProbabilityMeasure (approxTestMeasure P wHat) := by
  have hint : Integrable wHat P := by
    refine Integrable.mono' (integrable_const wHi) hwm.aestronglyMeasurable ?_
    refine ae_of_all P fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hw.1.trans_le (hw.2.2 x).1)]
    exact (hw.2.2 x).2
  have hZpos : 0 < ∫ y, wHat y ∂P := by
    have hle : (∫ _ : X, wLo ∂P) ≤ ∫ y, wHat y ∂P :=
      integral_mono (integrable_const wLo) hint fun y ↦ (hw.2.2 y).1
    have hconst : (∫ _ : X, wLo ∂P) = wLo := by simp
    linarith [hw.1]
  refine ⟨?_⟩
  rw [approxTestMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_div : Integrable (fun x ↦ wHat x / ∫ y, wHat y ∂P) P := hint.div_const _
  have hnn : 0 ≤ᵐ[P] fun x ↦ wHat x / ∫ y, wHat y ∂P :=
    ae_of_all P fun x ↦ div_nonneg (hw.1.le.trans (hw.2.2 x).1) hZpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div hnn, integral_div,
    div_self hZpos.ne', ENNReal.ofReal_one]

/-- When `P = μ.withDensity (ENNReal.ofReal ∘ p)` for a nonnegative measurable density `p`,
`approxTestMeasure P wHat` coincides with
`μ.withDensity (ENNReal.ofReal ∘ approxTestDensity μ wHat p)`. -/
theorem approxTestMeasure_withDensity_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {wHat p : X → ℝ} (hwm : Measurable wHat) (hp0 : ∀ x, 0 ≤ p x) (hpm : Measurable p) :
    approxTestMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) wHat =
      μ.withDensity (fun x ↦ ENNReal.ofReal (approxTestDensity μ wHat p x)) := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hZ : ∫ y, wHat y ∂P = ∫ y, wHat y * p y ∂μ := by
    have hae : ∀ᵐ y ∂μ, ENNReal.ofReal (p y) < ∞ :=
      ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal hae]
    refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp0 y), smul_eq_mul, mul_comm]
  ext s hs
  rw [approxTestMeasure_def, hZ, withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_lintegral_mul₀ hpm.ennreal_ofReal.aemeasurable
      (hwm.div_const _).ennreal_ofReal.aemeasurable hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hp0 x), approxTestDensity_def, mul_div_right_comm, mul_comm (p x)]

end BoundedRatioAndApproxMeasure

end Papers.arxiv_2410_14899
