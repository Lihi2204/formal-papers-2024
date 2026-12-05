module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
public import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2405_00606.EulerAllocation
import Mathlib.MeasureTheory.Measure.Prod
import PaperLib.Probability.Decision.DisutilityRisk

/-!
# Properties of Value-at-Risk and Example 1 (Discrete Non-Monotonicity)

This module formalizes Section 3 (properties of VaR and Example 1) of Lars Holden, *Some properties
of Euler capital allocation* (`arXiv:2405.00606v1`). Specifically, we establish:

1. **Properties of cash-flow Value-at-Risk**: first-order stochastic dominance monotonicity
   (`cashFlowVaR_mono_cdf`), almost-everywhere monotonicity (`cashFlowVaR_mono_ae`), positive
   homogeneity (`cashFlowVaR_posHom`), cash-flow translation invariance (`cashFlowVaR_transInv`),
   failure of subadditivity (`cashFlowVaR_not_subadditive`), law invariance
   (`cashFlowVaR_lawInvariant`), and the worst-loss Euler allocation bound
   (`cashFlowVaR_eulerAllocation_le_neg_of_le_ae`).
2. **Example 1 (Discrete independent non-monotonicity)**: two independent discrete assets
   `ex1X1` and `ex1X2` on `Fin 2 × Fin 2` with `ex1X2` stochastically dominating `ex1X1`, where
   `VaR_{0.99}(X₁) = VaR_{0.99}(X₂) = 0`, `VaR_{0.99}(X₁ + X₂) = 100`, exact bivariate
   weighted VaR formulas hold around `(1, 1)` (along with formal refutation of the source display
   typos), and the Euler allocations satisfy
   `VaR_{0.99}(X₁, X₁ + X₂) = 0 < 100 = VaR_{0.99}(X₂, X₁ + X₂)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00606

/-! ### Properties of cash-flow Value-at-Risk -/

section VaRProperties

private lemma cdf_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (z : ℝ) :
    cdf (P.map (-X)) z = P.real {ω | -X ω ≤ z} := by
  rw [Measure.cdf_map P (-X) hX.neg z]
  rfl

private lemma cashFlowVaR_eq_quantile_neg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cashFlowVaR P α X = (P.map (-X)).quantile α := by
  rw [cashFlowVaR_apply, rvValueAtRisk_apply, valueAtRisk_apply]

/-- First-order stochastic dominance monotonicity of cash-flow Value-at-Risk (Section 3):
if `P(Y ≤ z) ≤ P(X ≤ z)` for all `z : ℝ`, then `VaR_α(Y) ≤ VaR_α(X)` for `α ∈ (0, 1)`. -/
theorem cashFlowVaR_mono_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hcdf : ∀ z : ℝ, P.real {ω | Y ω ≤ z} ≤ P.real {ω | X ω ≤ z}) :
    cashFlowVaR P α Y ≤ cashFlowVaR P α X := by
  rw [cashFlowVaR_eq_quantile_neg, cashFlowVaR_eq_quantile_neg,
    Measure.quantile_le_iff (P.map (-Y)) hα.1 hα.2]
  set q := (P.map (-X)).quantile α
  have hq : α ≤ P.real {ω | -q ≤ X ω} := by
    have hle := Measure.le_cdf_quantile (P.map (-X)) hα.2
    rw [cdf_map_neg_eq hX q] at hle
    convert hle using 2
    ext ω
    simp [neg_le]
  have hIio : (P.map Y).real (Iio (-q)) ≤ (P.map X).real (Iio (-q)) := by
    rw [Measure.measureReal_Iio_le_iff_forall_cdf_le]
    intro y hy
    rw [Measure.cdf_map P Y hY y]
    calc P.real (Y ⁻¹' Iic y)
        = P.real {ω | Y ω ≤ y} := rfl
      _ ≤ P.real {ω | X ω ≤ y} := hcdf y
      _ = (P.map X).real (Iic y) := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
          rfl
      _ ≤ (P.map X).real (Iio (-q)) := measureReal_mono (Iic_subset_Iio.mpr hy)
  have hcomplY : P.real {ω | -q ≤ Y ω} = 1 - (P.map Y).real (Iio (-q)) := by
    have : IsProbabilityMeasure (P.map Y) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hpre : Y ⁻¹' (Iio (-q))ᶜ = {ω | -q ≤ Y ω} := by ext ω; simp
    calc P.real {ω | -q ≤ Y ω}
        = (P (Y ⁻¹' (Iio (-q))ᶜ)).toReal := by rw [hpre, measureReal_def]
      _ = (P.map Y).real (Iio (-q))ᶜ := by
          rw [measureReal_def, Measure.map_apply_of_aemeasurable hY measurableSet_Iio.compl]
      _ = 1 - (P.map Y).real (Iio (-q)) := probReal_compl_eq_one_sub measurableSet_Iio
  have hcomplX : P.real {ω | -q ≤ X ω} = 1 - (P.map X).real (Iio (-q)) := by
    have : IsProbabilityMeasure (P.map X) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hpre : X ⁻¹' (Iio (-q))ᶜ = {ω | -q ≤ X ω} := by ext ω; simp
    calc P.real {ω | -q ≤ X ω}
        = (P (X ⁻¹' (Iio (-q))ᶜ)).toReal := by rw [hpre, measureReal_def]
      _ = (P.map X).real (Iio (-q))ᶜ := by
          rw [measureReal_def, Measure.map_apply_of_aemeasurable hX measurableSet_Iio.compl]
      _ = 1 - (P.map X).real (Iio (-q)) := probReal_compl_eq_one_sub measurableSet_Iio
  rw [cdf_map_neg_eq hY q]
  have heqY : {ω | -Y ω ≤ q} = {ω | -q ≤ Y ω} := by ext ω; simp [neg_le]
  rw [heqY]
  linarith

/-- Almost-everywhere monotonicity of cash-flow Value-at-Risk: `X ≤ᵐ[P] Y` implies
`VaR_α(Y) ≤ VaR_α(X)` for `α ∈ (0, 1)`. -/
theorem cashFlowVaR_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ≤ᵐ[P] Y) :
    cashFlowVaR P α Y ≤ cashFlowVaR P α X := by
  refine cashFlowVaR_mono_cdf hα hX hY fun z ↦ ?_
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hXY] with ω hω hy
  exact hω.trans hy

/-- Positive homogeneity of cash-flow Value-at-Risk: for `h > 0` and `α ∈ (0, 1)`,
`VaR_α(h • X) = h * VaR_α(X)`. -/
theorem cashFlowVaR_posHom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (X : Ω → ℝ) (hX : AEMeasurable X P) {h : ℝ} (hh : 0 < h) :
    cashFlowVaR P α (h • X) = h * cashFlowVaR P α X := by
  rw [cashFlowVaR_eq_quantile_neg, cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | α ≤ cdf (P.map (-(h • X))) z} =
      Set.Ici (h * (P.map (-X)).quantile α) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq (hX.const_smul h) z]
    have hpre : {ω | -(h • X) ω ≤ z} = {ω | -X ω ≤ z / h} := by
      ext ω
      simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, le_div_iff₀ hh]
      constructor <;> intro hle <;> linarith
    rw [hpre, ← cdf_map_neg_eq hX (z / h),
      ← Measure.quantile_le_iff (P.map (-X)) hα.1 hα.2, le_div_iff₀' hh]
  rw [hset, csInf_Ici]

/-- Cash-flow translation invariance of Value-at-Risk: for `h : ℝ` and `α ∈ (0, 1)`,
`VaR_α(X + h) = VaR_α(X) - h`. -/
theorem cashFlowVaR_transInv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (X : Ω → ℝ) (hX : AEMeasurable X P) (h : ℝ) :
    cashFlowVaR P α (fun ω ↦ X ω + h) = cashFlowVaR P α X - h := by
  rw [cashFlowVaR_eq_quantile_neg, cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | α ≤ cdf (P.map (-(fun ω ↦ X ω + h))) z} =
      Set.Ici ((P.map (-X)).quantile α - h) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq (hX.add_const h) z]
    have hpre : {ω | -(fun ω ↦ X ω + h) ω ≤ z} = {ω | -X ω ≤ z + h} := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor <;> intro hle <;> linarith
    rw [hpre, ← cdf_map_neg_eq hX (z + h),
      ← Measure.quantile_le_iff (P.map (-X)) hα.1 hα.2, sub_le_iff_le_add]
  rw [hset, csInf_Ici]

/-- Failure of subadditivity for cash-flow Value-at-Risk: there exist a finite probability space,
a confidence level `α ∈ (0, 1)`, and measurable cash flows `X, Y` with
`VaR_α(X) + VaR_α(Y) < VaR_α(X + Y)`. -/
theorem cashFlowVaR_not_subadditive :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1) (X Y : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧
        cashFlowVaR P α X + cashFlowVaR P α Y < cashFlowVaR P α (X + Y) := by
  refine ⟨Fin 3, inferInstance, uniformOn (Set.univ : Set (Fin 3)), inferInstance,
    1 / 2, ⟨by norm_num, by norm_num⟩,
    -(Set.indicator {0} (1 : Fin 3 → ℝ)), -(Set.indicator {1} (1 : Fin 3 → ℝ)),
    Measurable.of_discrete, Measurable.of_discrete, ?_⟩
  have hneg : -( -(Set.indicator {0} (1 : Fin 3 → ℝ)) + -(Set.indicator {1} (1 : Fin 3 → ℝ))) =
      Set.indicator {0} (1 : Fin 3 → ℝ) + Set.indicator {1} (1 : Fin 3 → ℝ) := by
    ext i; simp [add_comm]
  simp only [cashFlowVaR_apply, neg_neg, hneg]
  exact ProbabilityTheory.rvValueAtRisk_add_gt_uniformOn_fin3

/-- Law invariance of cash-flow Value-at-Risk: equal CDFs imply equal `VaR_α` for `α ∈ (0, 1)`. -/
theorem cashFlowVaR_lawInvariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hcdf : ∀ z : ℝ, P.real {ω | X ω ≤ z} = P.real {ω | Y ω ≤ z}) :
    cashFlowVaR P α X = cashFlowVaR P α Y :=
  le_antisymm
    (cashFlowVaR_mono_cdf hα hY hX fun z ↦ le_of_eq (hcdf z))
    (cashFlowVaR_mono_cdf hα hX hY fun z ↦ le_of_eq (hcdf z).symm)

/-- Worst-loss bound for VaR Euler allocation (Section 3): if `m ≤ X i` almost everywhere and the
portfolio and asset cash flows are a.e.-measurable, then `VaR_α(Xᵢ, X) ≤ -m` whenever
`portfolioRisk (cashFlowVaR P α) X` is differentiable at unit weights. -/
theorem cashFlowVaR_eulerAllocation_le_neg_of_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} (i : ι)
    (hport : AEMeasurable (portfolio X) P) (hXi : AEMeasurable (X i) P)
    (hdiff : DifferentiableAt ℝ (portfolioRisk (cashFlowVaR P α) X) (fun _ ↦ 1))
    {m : ℝ} (hm : (fun _ ↦ m) ≤ᵐ[P] X i) :
    eulerAllocation (cashFlowVaR P α) X i ≤ -m := by
  set ρ := cashFlowVaR P α
  set φ : ℝ → ℝ := fun h ↦ ρ (portfolio X + h • X i)
  have hderiv : HasDerivAt φ (eulerAllocation ρ X i) 0 :=
    hasDerivAt_risk_add_smul_asset hdiff i
  have hslopes : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (eulerAllocation ρ X i)) := by
    have h1 : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
        (nhdsWithin 0 {0}ᶜ) (nhds (eulerAllocation ρ X i)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero
    exact h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), (φ h - φ 0) / h ≤ -m := by
    refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
    have hmem : 0 < h := hh
    have hle_ae : (fun ω ↦ portfolio X ω + h * m) ≤ᵐ[P] (portfolio X + h • X i) := by
      filter_upwards [hm] with ω hω
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        add_le_add_left (mul_le_mul_of_nonneg_left hω hmem.le) (portfolio X ω)
    have hmeas1 : AEMeasurable (fun ω ↦ portfolio X ω + h * m) P := hport.add_const (h * m)
    have hmeas2 : AEMeasurable (portfolio X + h • X i) P := hport.add (hXi.const_smul h)
    have h1 : φ h ≤ ρ (fun ω ↦ portfolio X ω + h * m) :=
      cashFlowVaR_mono_ae hα hmeas1 hmeas2 hle_ae
    have h2 : ρ (fun ω ↦ portfolio X ω + h * m) = φ 0 - h * m := by
      have h0 : φ 0 = cashFlowVaR P α (portfolio X) := by simp [φ, ρ]
      rw [h0]
      exact cashFlowVaR_transInv hα (portfolio X) hport (h * m)
    exact (div_le_iff₀ hmem).mpr (by linarith)
  exact le_of_tendsto hslopes hev

end VaRProperties

/-! ### Example 1: Discrete independent non-monotonicity -/

section Example1

/-- Sample space `Fin 2 × Fin 2` for the two independent discrete assets in Example 1. -/
abbrev Ex1Omega := Fin 2 × Fin 2

/-- Marginal probability measure on `Fin 2` for Example 1 (`0.9925` at `0`, `0.0075` at `1`). -/
noncomputable def ex1MargMeasure : Measure (Fin 2) :=
  (397 / 400 : ℝ≥0∞) • Measure.dirac 0 + (3 / 400 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional equality for `ex1MargMeasure`. -/
lemma ex1MargMeasure_def :
    ex1MargMeasure =
      (397 / 400 : ℝ≥0∞) • Measure.dirac 0 + (3 / 400 : ℝ≥0∞) • Measure.dirac 1 := by
  unfold ex1MargMeasure; rfl

/-- `ex1MargMeasure` is a probability measure on `Fin 2`. -/
local instance isProbabilityMeasure_ex1MargMeasure : IsProbabilityMeasure ex1MargMeasure where
  measure_univ := by
    rw [ex1MargMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Product probability measure on `Fin 2 × Fin 2` assigning probability `0.9925 = 397/400` to
state `0` and `0.0075 = 3/400` to state `1` independently in each coordinate. -/
noncomputable def ex1Measure : Measure Ex1Omega :=
  ex1MargMeasure.prod ex1MargMeasure

/-- Definitional equality for `ex1Measure`. -/
lemma ex1Measure_def : ex1Measure = ex1MargMeasure.prod ex1MargMeasure := by
  unfold ex1Measure; rfl

/-- `ex1Measure` is a probability measure on `Ex1Omega`. -/
local instance isProbabilityMeasure_ex1Measure : IsProbabilityMeasure ex1Measure := by
  rw [ex1Measure_def]
  infer_instance

private def ex1Payoff1 (a : Fin 2) : ℝ := if a = 0 then 0 else -200

private def ex1Payoff2 (b : Fin 2) : ℝ := if b = 0 then 0 else -100

/-- First cash flow `X₁` in Example 1: `0` with probability `0.9925` and `-200` with
probability `0.0075`. -/
def ex1X1 (ω : Ex1Omega) : ℝ := ex1Payoff1 ω.1

/-- Definitional equality for `ex1X1`. -/
lemma ex1X1_def : ex1X1 = fun ω : Ex1Omega ↦ if ω.1 = 0 then 0 else -200 := by
  unfold ex1X1 ex1Payoff1; rfl

/-- Pointwise evaluation of `ex1X1`. -/
@[simp] lemma ex1X1_apply (ω : Ex1Omega) : ex1X1 ω = if ω.1 = 0 then 0 else -200 := by
  unfold ex1X1 ex1Payoff1; rfl

/-- Second cash flow `X₂` in Example 1: `0` with probability `0.9925` and `-100` with
probability `0.0075`. -/
def ex1X2 (ω : Ex1Omega) : ℝ := ex1Payoff2 ω.2

/-- Definitional equality for `ex1X2`. -/
lemma ex1X2_def : ex1X2 = fun ω : Ex1Omega ↦ if ω.2 = 0 then 0 else -100 := by
  unfold ex1X2 ex1Payoff2; rfl

/-- Pointwise evaluation of `ex1X2`. -/
@[simp] lemma ex1X2_apply (ω : Ex1Omega) : ex1X2 ω = if ω.2 = 0 then 0 else -100 := by
  unfold ex1X2 ex1Payoff2; rfl

/-- `ex1X1` and `ex1X2` are independent under `ex1Measure`. -/
theorem ex1_indep : ProbabilityTheory.IndepFun ex1X1 ex1X2 ex1Measure := by
  rw [ex1Measure_def]
  exact ProbabilityTheory.indepFun_prod
    (Measurable.of_discrete : Measurable ex1Payoff1)
    (Measurable.of_discrete : Measurable ex1Payoff2)

private lemma ex1MargMeasure_singleton (a : Fin 2) :
    ex1MargMeasure {a} = if a = 0 then (397 / 400 : ℝ≥0∞) else (3 / 400 : ℝ≥0∞) := by
  rw [ex1MargMeasure_def]
  fin_cases a <;> simp

private lemma ex1Measure_real_singleton (a b : Fin 2) :
    ex1Measure.real {(a, b)} =
      (if a = 0 then (397 / 400 : ℝ) else 3 / 400) *
        (if b = 0 then (397 / 400 : ℝ) else 3 / 400) := by
  have hprod : ({(a, b)} : Set Ex1Omega) = ({a} : Set (Fin 2)) ×ˢ ({b} : Set (Fin 2)) := by
    ext ⟨x, y⟩; simp
  rw [measureReal_def, ex1Measure_def, hprod, Measure.prod_prod, ENNReal.toReal_mul,
    ex1MargMeasure_singleton, ex1MargMeasure_singleton]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma ex1Measure_real_set (s : Set Ex1Omega) [DecidablePred (· ∈ s)] :
    ex1Measure.real s =
      (if (0, 0) ∈ s then (397 / 400 : ℝ) * (397 / 400) else 0) +
      (if (0, 1) ∈ s then (397 / 400 : ℝ) * (3 / 400) else 0) +
      (if (1, 0) ∈ s then (3 / 400 : ℝ) * (397 / 400) else 0) +
      (if (1, 1) ∈ s then (3 / 400 : ℝ) * (3 / 400) else 0) := by
  have huniv : s = ⋃ ω ∈ Finset.univ.filter (· ∈ s), ({ω} : Set Ex1Omega) := by
    ext ω; simp
  have hdisj : (Finset.univ.filter (· ∈ s) : Set Ex1Omega).PairwiseDisjoint
      (fun ω : Ex1Omega ↦ ({ω} : Set Ex1Omega)) := by
    intro x _ y _ hxy; simp [hxy]
  rw [measureReal_def]
  conv_lhs => rw [huniv]
  rw [measure_biUnion_finset hdisj (fun ω _ ↦ measurableSet_singleton ω),
    ENNReal.toReal_sum (fun ω _ ↦ measure_ne_top ex1Measure {ω}),
    Finset.sum_filter, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, Fin.isValue, ← measureReal_def, ex1Measure_real_singleton]
  ring

private lemma ex1_sum_ge_iff {c₀₀ c₀₁ c₁₀ c₁₁ z : ℝ}
    (h01 : c₀₀ ≤ c₀₁) (h10 : c₀₁ ≤ c₁₀) (h11 : c₀₁ ≤ c₁₁) :
    (99 / 100 : ℝ) ≤
      (if c₀₀ ≤ z then (157609 / 160000 : ℝ) else 0) +
      (if c₀₁ ≤ z then (1191 / 160000 : ℝ) else 0) +
      (if c₁₀ ≤ z then (1191 / 160000 : ℝ) else 0) +
      (if c₁₁ ≤ z then (9 / 160000 : ℝ) else 0) ↔ c₀₁ ≤ z := by
  by_cases hz : c₀₁ ≤ z
  · have hz00 : c₀₀ ≤ z := h01.trans hz
    simp only [hz00, hz, ↓reduceIte]
    split_ifs <;> norm_num
  · push Not at hz
    have hz10 : ¬ (c₁₀ ≤ z) := not_le.mpr (lt_of_lt_of_le hz h10)
    have hz11 : ¬ (c₁₁ ≤ z) := not_le.mpr (lt_of_lt_of_le hz h11)
    simp only [hz.not_ge, hz10, hz11, ↓reduceIte]
    split_ifs <;> norm_num

/-- Charity modification remark in Example 1 (Section 3, lines 311--315, correcting the paper's
`X₁`/`X₂` index swap): if asset `X₂ ∈ {0, -100}` promises to give `100` to charity whenever
`X₂ = -100`, the modified cash flow `if ex1X2 ω = -100 then ex1X2 ω - 100 else ex1X2 ω` has the
exact same cumulative distribution function as `X₁`. -/
theorem ex1_charity_same_cdf (z : ℝ) :
    ex1Measure.real {ω | (if ex1X2 ω = -100 then ex1X2 ω - 100 else ex1X2 ω) ≤ z} =
      ex1Measure.real {ω | ex1X1 ω ≤ z} := by
  rw [ex1Measure_real_set, ex1Measure_real_set]
  norm_num [mem_ofPred_eq, ex1X1_apply, ex1X2_apply]
  by_cases hz0 : (0 : ℝ) ≤ z
  · have h200 : (-200 : ℝ) ≤ z := by linarith
    simp only [hz0, h200, ↓reduceIte]
  · push Not at hz0
    by_cases h200 : (-200 : ℝ) ≤ z
    · simp only [hz0.not_ge, h200, ↓reduceIte]
      ring
    · simp only [hz0.not_ge, h200, ↓reduceIte]

/-- First-order stochastic dominance in Example 1: `P(X₂ ≤ z) ≤ P(X₁ ≤ z)` for all `z : ℝ`. -/
theorem ex1_stoch_dom (z : ℝ) :
    ex1Measure.real {ω | ex1X2 ω ≤ z} ≤ ex1Measure.real {ω | ex1X1 ω ≤ z} := by
  rw [ex1Measure_real_set, ex1Measure_real_set]
  norm_num [mem_ofPred_eq, ex1X1_apply, ex1X2_apply]
  split_ifs <;> linarith

/-- Exact bivariate weighted VaR along `(u₁, 1)` for `u₁ ≥ 1 / 2` in Example 1. -/
theorem ex1_var_weighted_u1 {u₁ : ℝ} (hu₁ : 1 / 2 ≤ u₁) :
    cashFlowVaR ex1Measure (99 / 100) (u₁ • ex1X1 + ex1X2) = 100 := by
  rw [cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | 99 / 100 ≤ cdf (ex1Measure.map (-(u₁ • ex1X1 + ex1X2))) z} =
      Set.Ici 100 := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq Measurable.of_discrete.aemeasurable z, ex1Measure_real_set]
    norm_num [mem_ofPred_eq, ex1X1_apply, ex1X2_apply]
    exact ex1_sum_ge_iff (c₀₀ := 0) (c₀₁ := 100) (c₁₀ := u₁ * 200) (c₁₁ := 100 + u₁ * 200)
      (by norm_num) (by linarith) (by linarith)
  rw [hset, csInf_Ici]

/-- Exact bivariate weighted VaR along `(1, u₂)` for `u₂ ∈ [0, 2]` in Example 1. -/
theorem ex1_var_weighted_u2 {u₂ : ℝ} (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 2) :
    cashFlowVaR ex1Measure (99 / 100) (ex1X1 + u₂ • ex1X2) = 100 * u₂ := by
  rw [cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | 99 / 100 ≤ cdf (ex1Measure.map (-(ex1X1 + u₂ • ex1X2))) z} =
      Set.Ici (100 * u₂) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq Measurable.of_discrete.aemeasurable z, ex1Measure_real_set]
    norm_num [mem_ofPred_eq, ex1X1_apply, ex1X2_apply]
    rcases hu₂ with ⟨hu₂0, hu₂2⟩
    have h := ex1_sum_ge_iff (c₀₀ := 0) (c₀₁ := u₂ * 100) (c₁₀ := 200) (c₁₁ := u₂ * 100 + 200)
      (z := z) (by linarith) (by linarith) (by linarith)
    simpa [mul_comm] using h
  rw [hset, csInf_Ici]

/-- `VaR_{0.99}(X₁) = 0` in Example 1. -/
theorem ex1_var_X1 : cashFlowVaR ex1Measure (99 / 100) ex1X1 = 0 := by
  rw [cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | 99 / 100 ≤ cdf (ex1Measure.map (-ex1X1)) z} = Set.Ici 0 := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq Measurable.of_discrete.aemeasurable z, ex1Measure_real_set]
    norm_num [mem_ofPred_eq, ex1X1_apply]
    exact ex1_sum_ge_iff (c₀₀ := 0) (c₀₁ := 0) (c₁₀ := 200) (c₁₁ := 200)
      le_rfl (by norm_num) (by norm_num)
  rw [hset, csInf_Ici]

/-- `VaR_{0.99}(X₂) = 0` in Example 1. -/
theorem ex1_var_X2 : cashFlowVaR ex1Measure (99 / 100) ex1X2 = 0 := by
  rw [cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | 99 / 100 ≤ cdf (ex1Measure.map (-ex1X2)) z} = Set.Ici 0 := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq Measurable.of_discrete.aemeasurable z, ex1Measure_real_set]
    norm_num [mem_ofPred_eq, ex1X2_apply]
    by_cases hz : (0 : ℝ) ≤ z
    · simp only [hz, ↓reduceIte]
      split_ifs <;> norm_num
    · push Not at hz
      have h100 : ¬ ((100 : ℝ) ≤ z) := by linarith
      simp only [hz.not_ge, h100, ↓reduceIte]
      norm_num
  rw [hset, csInf_Ici]

/-- `VaR_{0.99}(X₁ + X₂) = 100` in Example 1. -/
theorem ex1_var_sum : cashFlowVaR ex1Measure (99 / 100) (ex1X1 + ex1X2) = 100 := by
  simpa using ex1_var_weighted_u1 (u₁ := 1) (by norm_num)

private lemma ex1_portfolioRisk_eq_on_nbhd {u : Fin 2 → ℝ}
    (hu0 : 0 < u 1) (hu1 : u 1 < 2 * u 0) :
    portfolioRisk (cashFlowVaR ex1Measure (99 / 100)) ![ex1X1, ex1X2] u = 100 * u 1 := by
  simp only [portfolioRisk_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [cashFlowVaR_eq_quantile_neg, Measure.quantile_def]
  have hset : {z : ℝ | 99 / 100 ≤
      cdf (ex1Measure.map (-(fun ω ↦ u 0 * ex1X1 ω + u 1 * ex1X2 ω))) z} =
      Set.Ici (100 * u 1) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici]
    rw [cdf_map_neg_eq Measurable.of_discrete.aemeasurable z, ex1Measure_real_set]
    norm_num [mem_ofPred_eq, ex1X1_apply, ex1X2_apply]
    have h := ex1_sum_ge_iff (c₀₀ := 0) (c₀₁ := u 1 * 100) (c₁₀ := u 0 * 200)
      (c₁₁ := u 1 * 100 + u 0 * 200) (z := z) (by linarith) (by linarith) (by linarith)
    simpa [mul_comm] using h
  rw [hset, csInf_Ici]

private noncomputable def ex1Deriv : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (100 : ℝ) • ContinuousLinearMap.proj (1 : Fin 2)

private lemma ex1_hasFDerivAt :
    HasFDerivAt (portfolioRisk (cashFlowVaR ex1Measure (99 / 100)) ![ex1X1, ex1X2])
      ex1Deriv (fun _ ↦ 1) := by
  refine ex1Deriv.hasFDerivAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen {u : Fin 2 → ℝ | 0 < u 1 ∧ u 1 < 2 * u 0} :=
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) (continuous_const.mul (continuous_apply 0)))
  have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ {u : Fin 2 → ℝ | 0 < u 1 ∧ u 1 < 2 * u 0} := by
    simp only [mem_ofPred_eq]
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with u hu
  simp only [ex1Deriv, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact ex1_portfolioRisk_eq_on_nbhd hu.1 hu.2

/-- Euler capital allocation to `X₁` at `(1, 1)` in Example 1: `VaR_{0.99}(X₁, X₁ + X₂) = 0`. -/
theorem ex1_euler_X1 :
    eulerAllocation (cashFlowVaR ex1Measure (99 / 100)) ![ex1X1, ex1X2] 0 = 0 := by
  rw [eulerAllocation_apply, ex1_hasFDerivAt.fderiv]
  simp [ex1Deriv]

/-- Euler capital allocation to `X₂` at `(1, 1)` in Example 1: `VaR_{0.99}(X₂, X₁ + X₂) = 100`. -/
theorem ex1_euler_X2 :
    eulerAllocation (cashFlowVaR ex1Measure (99 / 100)) ![ex1X1, ex1X2] 1 = 100 := by
  rw [eulerAllocation_apply, ex1_hasFDerivAt.fderiv]
  simp [ex1Deriv]

/-- Failure of monotonicity for VaR Euler allocation in Example 1: `X₂` stochastically dominates
`X₁`, yet `VaR_{0.99}(X₁, X₁ + X₂) = 0 < 100 = VaR_{0.99}(X₂, X₁ + X₂)`. -/
theorem ex1_euler_nonmonotone :
    eulerAllocation (cashFlowVaR ex1Measure (99 / 100)) ![ex1X1, ex1X2] 0 <
      eulerAllocation (cashFlowVaR ex1Measure (99 / 100)) ![ex1X1, ex1X2] 1 := by
  rw [ex1_euler_X1, ex1_euler_X2]
  norm_num

/-- Formal refutation of the swapped weights and reversed inequality chain in Example 1 (p. 6,
lines 303--305): `0 ≥ u₁ ∧ u₁ ≥ 2` is unsatisfiable, `VaR_{0.99}(2 • X₁ + X₂) = 100 ≠ 200`, and
`VaR_{0.99}(X₁ + 2 • X₂) = 200 ≠ 100`. -/
theorem ex1_var_weighted_errata_witness :
    (¬ ∃ u₁ : ℝ, 0 ≥ u₁ ∧ u₁ ≥ 2) ∧
      cashFlowVaR ex1Measure (99 / 100) ((2 : ℝ) • ex1X1 + ex1X2) ≠ 100 * 2 ∧
      cashFlowVaR ex1Measure (99 / 100) (ex1X1 + (2 : ℝ) • ex1X2) ≠ 100 := by
  refine ⟨fun ⟨u₁, h0, h2⟩ ↦ by linarith, ?_, ?_⟩
  · rw [ex1_var_weighted_u1 (u₁ := 2) (by norm_num)]
    norm_num
  · rw [ex1_var_weighted_u2 (u₂ := 2) ⟨by norm_num, by norm_num⟩]
    norm_num

end Example1

end Papers.arxiv_2405_00606
