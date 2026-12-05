module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00587.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Local Span Contraction of the Risk-Sensitive Bellman Operator

Formalizes the local span-norm contraction and small-`α` uniform invariant ball of the
risk-sensitive Bellman operator `Ψ^{u, α}` under `(UE)` (first half of Theorem 2 in Section 3 of
Lukasz Stettner, *Stability of long run functionals with respect to stationary Markov controls*,
`arXiv:2412.00587`), together with supporting total-variation, exponential-moment, and
measurability lemmas used across Section 3 and Section 5.

## Main declarations

* `Papers.arxiv_2412_00587.gammaSpanContract`: local span contraction factor `γ_α(M)`.
* `Papers.arxiv_2412_00587.spanNorm_riskBellmanOp_sub_le`: Theorem 2 (local span contraction).
* `Papers.arxiv_2412_00587.spanNorm_riskBellmanOp_smallAlpha_le`: uniform small-`α` invariant
  ball in the span seminorm under `(UE)`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 3:
* Theorem 2 (lines 275–295): `gammaSpanContract`, `spanNorm_riskBellmanOp_sub_le`,
  `spanNorm_riskBellmanOp_smallAlpha_le`.

## Formalization Notes

See `README.md#formalization-notes` for the `m`-step formulation of global contractivity
when `(ME)` holds with `m ≥ 2` (formalized in `RiskSensitiveSolution.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Shared Bounds for Total Variation, Exponential Integrals, and `riskBellmanOp` -/

section AuxHelpers

theorem bdd_of_abs_le {α : Type*} {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    BddBelow (Set.range f) ∧ BddAbove (Set.range f) :=
  ⟨⟨-C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hC x)).1⟩,
   ⟨C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hC x)).2⟩⟩

private lemma integrable_of_meas_abs_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

theorem abs_integral_sub_le_mul_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C * tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hmain : ∀ (g : α → ℝ), Measurable g → (∀ x, |g x| ≤ C) →
      ∫ x, g x ∂μ - ∫ x, g x ∂ν ≤ C * tvDist μ ν := by
    intro g hg hgb
    have hμg : Integrable g μ := integrable_of_meas_abs_le μ hg hgb
    have hνg : Integrable g ν := integrable_of_meas_abs_le ν hg hgb
    have hμc : Integrable (fun _ : α ↦ C) μ := integrable_const C
    have hνc : Integrable (fun _ : α ↦ C) ν := integrable_const C
    have h1 : ∫ x in s, (C + g x) ∂μ ≤ ∫ x in s, (C + g x) ∂ν :=
      integral_mono_measure hs.le_on
        (Eventually.of_forall fun x ↦ by dsimp; linarith [(abs_le.mp (hgb x)).1])
        (hνc.add hνg).integrableOn
    have h2 : ∫ x in sᶜ, (C - g x) ∂ν ≤ ∫ x in sᶜ, (C - g x) ∂μ :=
      integral_mono_measure hs.compl.le_on
        (Eventually.of_forall fun x ↦ by dsimp; linarith [(abs_le.mp (hgb x)).2])
        (hμc.sub hμg).integrableOn
    rw [integral_add hμc.integrableOn hμg.integrableOn,
      integral_add hνc.integrableOn hνg.integrableOn] at h1
    rw [integral_sub hνc.integrableOn hνg.integrableOn,
      integral_sub hμc.integrableOn hμg.integrableOn] at h2
    simp only [setIntegral_const, smul_eq_mul, mul_comm _ C] at h1 h2
    have hsplitμ := integral_add_compl hs.measurableSet hμg
    have hsplitν := integral_add_compl hs.measurableSet hνg
    rw [hs.tvDist_eq]
    nlinarith
  rw [abs_le]
  refine ⟨?_, hmain f hf hb⟩
  have hneg := hmain (fun x ↦ -f x) hf.neg (fun x ↦ by simpa using hb x)
  rw [integral_neg, integral_neg] at hneg
  linarith

private lemma abs_integral_sub_le_half_tvDist_mul_spanNorm {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (tvDist μ ν / 2) * spanNorm f := by
  by_cases hα : Nonempty α
  · have hbdd := bdd_of_abs_le hb
    set mid := (sSup (Set.range f) + sInf (Set.range f)) / 2
    have hshift : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
        ∫ x, (f x - mid) ∂μ - ∫ x, (f x - mid) ∂ν := by
      have hfμ := integrable_of_meas_abs_le μ hf hb
      have hfν := integrable_of_meas_abs_le ν hf hb
      rw [integral_sub hfμ (integrable_const mid), integral_sub hfν (integrable_const mid)]
      simp
    have hmid : ∀ x, |f x - mid| ≤ spanNorm f / 2 := by
      intro x
      have hx1 : f x ≤ sSup (Set.range f) := le_csSup hbdd.2 ⟨x, rfl⟩
      have hx2 : sInf (Set.range f) ≤ f x := csInf_le hbdd.1 ⟨x, rfl⟩
      dsimp [mid]
      rw [spanNorm_def, abs_le]
      constructor <;> linarith
    rw [hshift]
    have h := abs_integral_sub_le_mul_tvDist μ ν (hf.sub measurable_const) hmid
    dsimp only [Pi.sub_apply] at h
    linarith
  · have : IsEmpty α := not_nonempty_iff.mp hα
    have huniv : (Set.univ : Set α) = ∅ := Set.univ_eq_empty_iff.mpr ‹IsEmpty α›
    have h1 : μ Set.univ = 0 := by simp [huniv]
    have h2 : μ Set.univ = 1 := measure_univ
    rw [h1] at h2
    exact absurd h2 zero_ne_one

theorem ciSup_measurableSet_le {α : Type*} [MeasurableSpace α] {F : Set α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ B, MeasurableSet B → 0 ≤ F B ∧ F B ≤ C) :
    0 ≤ (⨆ (B : Set α) (_ : MeasurableSet B), F B) ∧
      (⨆ (B : Set α) (_ : MeasurableSet B), F B) ≤ C := by
  have hinner : ∀ B : Set α,
      0 ≤ (⨆ (_ : MeasurableSet B), F B) ∧ (⨆ (_ : MeasurableSet B), F B) ≤ C := by
    intro B
    by_cases hB : MeasurableSet B
    · simp only [ciSup_pos hB]; exact hF B hB
    · simp only [ciSup_neg hB, Real.sSup_empty]; exact ⟨le_rfl, hC⟩
  exact ⟨Real.iSup_nonneg fun B ↦ (hinner B).1, ciSup_le fun B ↦ (hinner B).2⟩

theorem abs_log_sub_le_of_lower_bound {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ (1 / c) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.log a), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun x ↦ x⁻¹) hlt
    (Real.continuousOn_log.mono fun x hx ↦
      ne_of_gt (lt_of_lt_of_le hc (le_trans ha hx.1)))
    (fun x hx ↦
      Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hc (le_trans ha (le_of_lt hx.1)))))
  have hξ_ge : c ≤ ξ := le_trans ha (le_of_lt hξ.1)
  have heq : Real.log b - Real.log a = ξ⁻¹ * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc ha) hab)),
    heq, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hξ_ge) (sub_nonneg.mpr hab)

theorem integrable_exp_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (c : ℝ) {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ Real.exp (c * g x)) μ :=
  integrable_of_meas_abs_le μ (Real.measurable_exp.comp (measurable_const.mul hg)) fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)))

theorem measurable_integral_kernel {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsSFiniteKernel κ] {g : α → ℝ} (hg : Measurable g) :
    Measurable (fun x ↦ ∫ y, g y ∂(κ x)) :=
  (hg.stronglyMeasurable.comp_snd.integral_kernel_prod_right).measurable

theorem log_integral_exp_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) {g : α → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    -|c| * C ≤ Real.log (∫ x, Real.exp (c * g x) ∂μ) ∧
      Real.log (∫ x, Real.exp (c * g x) ∂μ) ≤ |c| * C := by
  have hint := integrable_exp_mul μ c hg hb
  have hlo : Real.exp (-|c| * C) ≤ ∫ x, Real.exp (c * g x) ∂μ := by
    calc Real.exp (-|c| * C) = ∫ _ : α, Real.exp (-|c| * C) ∂μ := by simp
      _ ≤ ∫ x, Real.exp (c * g x) ∂μ := integral_mono (integrable_const _) hint fun x ↦ by
          refine Real.exp_le_exp.mpr ?_
          have h1 : -(|c| * C) ≤ c * g x := neg_le.mp (le_trans (neg_le_abs _)
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)))
          linarith
  have hhi : ∫ x, Real.exp (c * g x) ∂μ ≤ Real.exp (|c| * C) := by
    calc ∫ x, Real.exp (c * g x) ∂μ ≤ ∫ _ : α, Real.exp (|c| * C) ∂μ :=
          integral_mono hint (integrable_const _) fun x ↦
            Real.exp_le_exp.mpr (le_trans (le_abs_self _)
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)))
      _ = Real.exp (|c| * C) := by simp
  constructor
  · have := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at this
  · have := Real.log_le_log (integral_exp_pos hint) hhi; rwa [Real.log_exp] at this

theorem integral_dirac_of_meas {α : Type*} [MeasurableSpace α] (a : α) {f : α → ℝ}
    (hf : Measurable f) : ∫ x, f x ∂(Measure.dirac a) = f a :=
  integral_dirac' _ a hf.stronglyMeasurable

private lemma measurable_finset_sum_eval {E : Type*} [MeasurableSpace E] (k : ℕ)
    {g : ℕ → E → ℝ} (hg : ∀ i < k, Measurable (g i)) :
    Measurable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range k, g i (ω i)) :=
  Finset.measurable_sum (Finset.range k) fun i hi ↦
    (hg i (Finset.mem_range.mp hi)).comp (measurable_pi_apply i)

theorem abs_finset_sum_eval_le {E : Type*} (k : ℕ) {g : ℕ → E → ℝ} {r : ℝ}
    (hg : ∀ i < k, ∀ y, |g i y| ≤ r) (ω : ℕ → E) :
    |∑ i ∈ Finset.range k, g i (ω i)| ≤ (k : ℝ) * r := by
  calc |∑ i ∈ Finset.range k, g i (ω i)| ≤ ∑ i ∈ Finset.range k, |g i (ω i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range k, r := Finset.sum_le_sum fun i hi ↦ hg i (Finset.mem_range.mp hi) _
    _ = (k : ℝ) * r := by simp

theorem integral_exp_finset_sum_bounds {E : Type*} [MeasurableSpace E]
    (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ] (k : ℕ) {g : ℕ → E → ℝ} {r : ℝ}
    (hg_meas : ∀ i < k, Measurable (g i)) (hg_bdd : ∀ i < k, ∀ y, |g i y| ≤ r) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.range k, g i (ω i))) μ ∧
      Real.exp (-((k : ℝ) * r)) ≤ ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ ∧
      ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ ≤ Real.exp ((k : ℝ) * r) := by
  have hm := measurable_finset_sum_eval k hg_meas
  have hb := abs_finset_sum_eval_le k hg_bdd
  have hint : Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.range k, g i (ω i))) μ := by
    simpa using integrable_exp_mul μ 1 hm hb
  have hlog := log_integral_exp_bounds μ 1 hm hb
  simp only [one_mul, abs_one] at hlog
  have hpos := integral_exp_pos hint
  refine ⟨hint, ?_, ?_⟩
  · have h1 := Real.exp_le_exp.mpr hlog.1
    rw [Real.exp_log hpos, neg_one_mul] at h1
    exact h1
  · have h2 := Real.exp_le_exp.mpr hlog.2
    rw [Real.exp_log hpos] at h2
    exact h2

theorem measurable_riskBellmanOp {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (f : E → ℝ) (hf : Measurable f) (α : ℝ)
    (u : E → U) (hu : Measurable u) {g : E → ℝ} (hg : Measurable g) :
    Measurable (riskBellmanOp P f α u hu g) := by
  change Measurable (fun x ↦ riskBellmanOp P f α u hu g x)
  simp only [riskBellmanOp_def]
  exact hf.add (measurable_const.mul
    ((measurable_integral_kernel (controlledKernel P u hu)
      (Real.measurable_exp.comp (measurable_const.mul hg))).log))

theorem abs_riskBellmanOp_le {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ}
    {α : ℝ} (hα : α ≠ 0) (u : E → U) (hu : Measurable u) {g : E → ℝ} (hg : Measurable g)
    {C_f C_g : ℝ} (hbf : ∀ x, |f x| ≤ C_f) (hbg : ∀ x, |g x| ≤ C_g) (x : E) :
    |riskBellmanOp P f α u hu g x| ≤ C_f + C_g := by
  rw [riskBellmanOp_def]
  have ⟨hlo, hhi⟩ := log_integral_exp_bounds (controlledKernel P u hu x) α hg hbg
  have hlog_abs : |Real.log (∫ y, Real.exp (α * g y) ∂(controlledKernel P u hu x))| ≤ |α| * C_g :=
    abs_le.mpr ⟨by linarith, hhi⟩
  calc |f x + (1 / α) * Real.log (∫ y, Real.exp (α * g y) ∂(controlledKernel P u hu x))|
      ≤ |f x| + |(1 / α) * Real.log (∫ y, Real.exp (α * g y) ∂(controlledKernel P u hu x))| :=
        abs_add_le _ _
    _ ≤ C_f + |1 / α| * (|α| * C_g) := by
        rw [abs_mul]
        exact add_le_add (hbf x) (mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _))
    _ = C_f + C_g := by
        rw [one_div, abs_inv]; field_simp [abs_ne_zero.mpr hα]

theorem iterate_riskBellmanOp_meas_bdd {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ} (hf : Measurable f)
    {α : ℝ} (hα : α ≠ 0) (u : E → U) (hu : Measurable u) {g : E → ℝ} (hg : Measurable g)
    {C_f C_g : ℝ} (hbf : ∀ x, |f x| ≤ C_f) (hbg : ∀ x, |g x| ≤ C_g) (j : ℕ) :
    Measurable ((riskBellmanOp P f α u hu)^[j] g) ∧
      ∀ x, |((riskBellmanOp P f α u hu)^[j] g) x| ≤ (j : ℝ) * C_f + C_g := by
  induction j with
  | zero => exact ⟨hg, fun x ↦ by simpa using hbg x⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨measurable_riskBellmanOp P f hf α u hu ih.1, fun x ↦ ?_⟩
    have h1 := abs_riskBellmanOp_le P hα u hu ih.1 hbf ih.2 x
    push_cast
    linarith

theorem measurable_tvDist_kernels {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun x : α ↦ tvDist (κ x) (η x) := by
  have hetv : Measurable fun x : α ↦ etvDist (κ x) (η x) := by
    rw [show (fun x : α ↦ etvDist (κ x) (η x)) = fun x ↦
        (∫⁻ y, ‖1 - (Kernel.rnDeriv κ η x y).toReal‖ₑ ∂(η x)) +
          Kernel.singularPart κ η x Set.univ by
      ext x
      rw [etvDist_eq_lintegral_eNorm_rnDeriv_add_singularPart]
      congr 1
      · refine lintegral_congr_ae ?_
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
        rw [hy]
      · rw [Kernel.singularPart_eq_singularPart_measure]]
    exact (Measurable.lintegral_kernel_prod_right' (κ := η)
      ((measurable_const (a := (1 : ℝ))).sub
        (Kernel.measurable_rnDeriv κ η).ennreal_toReal).eNorm).add
      ((Kernel.singularPart κ η).measurable_coe MeasurableSet.univ)
  exact hetv.ennreal_toReal

end AuxHelpers

/-! ### Theorem 2 (Part 1): Local Span Contraction and Small-`α` Ball -/

section TheoremTwoLocal

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- Local span-norm contraction factor `γ_α(M) = 1 - (1 - Δ) e^{-|α| M}` under `(UE)`. -/
def gammaSpanContract (Δ α M : ℝ) : ℝ :=
  1 - (1 - Δ) * Real.exp (-|α| * M)

theorem gammaSpanContract_def (Δ α M : ℝ) :
    gammaSpanContract Δ α M = 1 - (1 - Δ) * Real.exp (-|α| * M) := by
  rfl

theorem gammaSpanContract_nonneg {Δ α M : ℝ} (hΔ₀ : 0 ≤ Δ) (hM : 0 ≤ M) :
    0 ≤ gammaSpanContract Δ α M := by
  rw [gammaSpanContract_def]
  have hexp : Real.exp (-|α| * M) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg α)) hM)
  have h1 : (1 - Δ) * Real.exp (-|α| * M) ≤ 1 := by
    nlinarith [Real.exp_pos (-|α| * M)]
  linarith

theorem gammaSpanContract_lt_one {Δ α M : ℝ} (hΔ₁ : Δ < 1) :
    gammaSpanContract Δ α M < 1 := by
  rw [gammaSpanContract_def]
  have hpos : 0 < (1 - Δ) * Real.exp (-|α| * M) :=
    mul_pos (sub_pos.mpr hΔ₁) (Real.exp_pos _)
  linarith

private noncomputable def expTiltMeasure (μ : Measure E) (α : ℝ) (g : E → ℝ) : Measure E :=
  let Z := ∫ y, Real.exp (α * g y) ∂μ
  μ.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (α * g y) / Z))

private lemma isProbabilityMeasure_expTiltMeasure (μ : Measure E) [IsProbabilityMeasure μ]
    (α : ℝ) {g : E → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ y, |g y| ≤ C) :
    IsProbabilityMeasure (expTiltMeasure μ α g) := by
  refine ⟨?_⟩
  rw [expTiltMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint := integrable_exp_mul μ α hg hb
  have hZ : 0 < ∫ y, Real.exp (α * g y) ∂μ := integral_exp_pos hint
  have hdiv : Integrable (fun y ↦ Real.exp (α * g y) / ∫ z, Real.exp (α * g z) ∂μ) μ :=
    hint.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv
    (Eventually.of_forall fun y ↦ div_nonneg (Real.exp_nonneg _) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

private lemma expTiltMeasure_real_ge (μ : Measure E) [IsProbabilityMeasure μ]
    (α : ℝ) {g : E → ℝ} (hg : Measurable g) {C M : ℝ} (hb : ∀ y, |g y| ≤ C)
    (hspan : ∀ y y', g y - g y' ≤ M) {B : Set E} (hB : MeasurableSet B) :
    Real.exp (-|α| * M) * μ.real B ≤ (expTiltMeasure μ α g).real B := by
  have hint := integrable_exp_mul μ α hg hb
  have hZ : 0 < ∫ y, Real.exp (α * g y) ∂μ := integral_exp_pos hint
  have hdens : ∀ y, Real.exp (-|α| * M) ≤ Real.exp (α * g y) / ∫ z, Real.exp (α * g z) ∂μ := by
    intro y
    rw [le_div_iff₀ hZ]
    have hpt : ∀ y', Real.exp (-|α| * M) * Real.exp (α * g y') ≤ Real.exp (α * g y) := by
      intro y'
      rw [← Real.exp_add, Real.exp_le_exp]
      have hdiff : α * (g y' - g y) ≤ |α| * M := by
        calc α * (g y' - g y) ≤ |α * (g y' - g y)| := le_abs_self _
          _ = |α| * |g y' - g y| := abs_mul _ _
          _ ≤ |α| * M := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [hspan y y'], hspan y' y⟩) (abs_nonneg α)
      linarith
    calc Real.exp (-|α| * M) * ∫ y', Real.exp (α * g y') ∂μ
        = ∫ y', Real.exp (-|α| * M) * Real.exp (α * g y') ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ _ : E, Real.exp (α * g y) ∂μ :=
          integral_mono (hint.const_mul _) (integrable_const _) hpt
      _ = Real.exp (α * g y) := by simp
  have hdiv_int : IntegrableOn (fun y ↦ Real.exp (α * g y) / ∫ z, Real.exp (α * g z) ∂μ) B μ :=
    (hint.div_const _).integrableOn
  have hreal : (expTiltMeasure μ α g).real B =
      ∫ y in B, Real.exp (α * g y) / ∫ z, Real.exp (α * g z) ∂μ ∂μ := by
    rw [Measure.real, expTiltMeasure, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal hdiv_int
        (Eventually.of_forall fun y ↦ div_nonneg (Real.exp_nonneg _) hZ.le),
      ENNReal.toReal_ofReal (setIntegral_nonneg hB fun y _ ↦ div_nonneg (Real.exp_nonneg _) hZ.le)]
  rw [hreal]
  calc Real.exp (-|α| * M) * μ.real B
      = ∫ _ in B, Real.exp (-|α| * M) ∂μ := by simp [Measure.real, mul_comm]
    _ ≤ ∫ y in B, Real.exp (α * g y) / ∫ z, Real.exp (α * g z) ∂μ ∂μ :=
        setIntegral_mono (integrableOn_const (hs := measure_ne_top μ B)) hdiv_int hdens

private lemma hasDerivAt_log_integral_exp (μ : Measure E) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ≠ 0) {g₁ g₂ : E → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {C : ℝ} (hb₁ : ∀ y, |g₁ y| ≤ C) (hb₂ : ∀ y, |g₂ y| ≤ C) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (1 / α) * Real.log (∫ y, Real.exp (α * (g₂ y + s * (g₁ y - g₂ y))) ∂μ))
      (∫ y, (g₁ y - g₂ y) ∂(expTiltMeasure μ α (fun y ↦ g₂ y + t * (g₁ y - g₂ y)))) t := by
  let gt : ℝ → E → ℝ := fun s y ↦ g₂ y + s * (g₁ y - g₂ y)
  let F : ℝ → E → ℝ := fun s y ↦ Real.exp (α * gt s y)
  let F' : ℝ → E → ℝ := fun s y ↦ α * (g₁ y - g₂ y) * Real.exp (α * gt s y)
  have hgt_meas : ∀ s, Measurable (gt s) := fun s ↦ hg₂.add (measurable_const.mul (hg₁.sub hg₂))
  let Rt : ℝ := |t| + 1
  have hgt_bdd : ∀ s y, |s| ≤ Rt → |gt s y| ≤ C + Rt * (2 * C) := by
    intro s y hs
    have hC₀ : 0 ≤ C := le_trans (abs_nonneg _) (hb₁ y)
    have h12 : |g₁ y - g₂ y| ≤ 2 * C := by
      calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := abs_sub _ _
        _ ≤ C + C := add_le_add (hb₁ y) (hb₂ y)
        _ = 2 * C := by ring
    calc |g₂ y + s * (g₁ y - g₂ y)| ≤ |g₂ y| + |s| * |g₁ y - g₂ y| := by
          simpa [abs_mul] using abs_add_le (g₂ y) (s * (g₁ y - g₂ y))
      _ ≤ C + Rt * (2 * C) := by nlinarith [hb₂ y, abs_nonneg s, abs_nonneg (g₁ y - g₂ y)]
  let Bnd : ℝ := |α| * (2 * C) * Real.exp (|α| * (C + Rt * (2 * C)))
  have hF_int : ∀ s, |s| ≤ Rt → Integrable (F s) μ := fun s hs ↦
    integrable_exp_mul μ α (hgt_meas s) (fun y ↦ hgt_bdd s y hs)
  have hF'_meas : AEStronglyMeasurable (F' t) μ :=
    ((measurable_const.mul (hg₁.sub hg₂)).mul
      (Real.measurable_exp.comp (measurable_const.mul (hgt_meas t)))).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t 1, ‖F' s y‖ ≤ Bnd := by
    refine Eventually.of_forall fun y s hs ↦ ?_
    have hs_le : |s| ≤ Rt := by
      rw [Metric.mem_ball, Real.dist_eq] at hs; dsimp [Rt]; linarith [abs_sub_abs_le_abs_sub s t]
    have hC₀ : 0 ≤ C := le_trans (abs_nonneg _) (hb₁ y)
    have h12 : |g₁ y - g₂ y| ≤ 2 * C := by
      calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := abs_sub _ _
        _ ≤ C + C := add_le_add (hb₁ y) (hb₂ y)
        _ = 2 * C := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (α * gt s y) ≤ Real.exp (|α| * (C + Rt * (2 * C))) :=
      Real.exp_le_exp.mpr (le_trans (le_abs_self _)
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgt_bdd s y hs_le) (abs_nonneg α)))
    dsimp [Bnd]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h12 (abs_nonneg α)) hexp
      (Real.exp_nonneg _) (mul_nonneg (abs_nonneg α) (by linarith))
  have h_diff : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t 1, HasDerivAt (F · y) (F' s y) s := by
    refine Eventually.of_forall fun y s _ ↦ ?_
    have hlin : HasDerivAt (fun r ↦ α * gt r y) (α * (g₁ y - g₂ y)) s := by
      simpa [gt, mul_add, mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id s).const_mul (g₁ y - g₂ y) |>.const_add (g₂ y)).const_mul α
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using hlin.exp
  have ht_le : |t| ≤ Rt := by dsimp [Rt]; linarith
  have hZ_deriv : HasDerivAt (fun s ↦ ∫ y, F s y ∂μ) (∫ y, F' t y ∂μ) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s ↦
        (Real.measurable_exp.comp (measurable_const.mul (hgt_meas s))).aestronglyMeasurable)
      (hF_int t ht_le) hF'_meas h_bound (integrable_const Bnd) h_diff).2
  have hZ_pos : 0 < ∫ y, F t y ∂μ := integral_exp_pos (hF_int t ht_le)
  have hlog := (hZ_deriv.log hZ_pos.ne').const_mul (1 / α)
  convert hlog using 1
  set Z := ∫ y, Real.exp (α * gt t y) ∂μ
  have hdens_meas : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (α * gt t y) / Z)) :=
    (Real.measurable_exp.comp (measurable_const.mul (hgt_meas t)) |>.div_const Z).ennreal_ofReal
  rw [expTiltMeasure, integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hF'_eq : ∫ y, F' t y ∂μ = α * ∫ y, (g₁ y - g₂ y) * Real.exp (α * gt t y) ∂μ := by
    rw [← integral_const_mul]; congr with y; dsimp [F']; ring
  have hdiv_rhs : (1 / α) * ((∫ y, F' t y ∂μ) / Z) =
      ∫ y, (g₁ y - g₂ y) * Real.exp (α * gt t y) / Z ∂μ := by
    rw [hF'_eq, mul_div_assoc, ← mul_assoc, one_div_mul_cancel hα, one_mul, ← integral_div]
  rw [hdiv_rhs]
  congr with y
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) hZ_pos.le), smul_eq_mul]
  ring

private lemma spanNorm_riskBellmanOp_sub_le_of_tvBound
    (P : Kernel (E × U) E) [IsMarkovKernel P] (f : E → ℝ) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {g₁ g₂ : E → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {C γ : ℝ} (hb₁ : ∀ y, |g₁ y| ≤ C) (hb₂ : ∀ y, |g₂ y| ≤ C)
    (htv : ∀ (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → ∀ x₁ x₂ : E,
      tvDist
        (expTiltMeasure (controlledKernel P u hu x₁) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y)))
        (expTiltMeasure (controlledKernel P u hu x₂) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y))) / 2
          ≤ γ) :
    spanNorm (fun x ↦ riskBellmanOp P f α u hu g₁ x - riskBellmanOp P f α u hu g₂ x) ≤
      γ * spanNorm (fun x ↦ g₁ x - g₂ x) := by
  by_cases hE : Nonempty E
  · have hC₀ : 0 ≤ C := by obtain ⟨y₀⟩ := hE; exact le_trans (abs_nonneg _) (hb₁ y₀)
    have h12 : ∀ y, |g₁ y - g₂ y| ≤ 2 * C := fun y ↦ by
      calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := abs_sub _ _
        _ ≤ C + C := add_le_add (hb₁ y) (hb₂ y)
        _ = 2 * C := by ring
    refine spanNorm_le_of_forall_sub_le fun x₁ x₂ ↦ ?_
    let φ : ℝ → ℝ := fun t ↦
      riskBellmanOp P f α u hu (fun y ↦ g₂ y + t * (g₁ y - g₂ y)) x₁ -
      riskBellmanOp P f α u hu (fun y ↦ g₂ y + t * (g₁ y - g₂ y)) x₂
    let φ' : ℝ → ℝ := fun t ↦
      (∫ y, (g₁ y - g₂ y) ∂
        (expTiltMeasure (controlledKernel P u hu x₁) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y)))) -
      (∫ y, (g₁ y - g₂ y) ∂
        (expTiltMeasure (controlledKernel P u hu x₂) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y))))
    have hderiv : ∀ t, HasDerivAt φ (φ' t) t := by
      intro t
      have h1 := (hasDerivAt_log_integral_exp (controlledKernel P u hu x₁)
        hα hg₁ hg₂ hb₁ hb₂ t).const_add (f x₁)
      have h2 := (hasDerivAt_log_integral_exp (controlledKernel P u hu x₂)
        hα hg₁ hg₂ hb₁ hb₂ t).const_add (f x₂)
      simp only [φ, φ', riskBellmanOp_def]
      convert h1.sub h2 using 1
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    have hφ1 : φ 1 = riskBellmanOp P f α u hu g₁ x₁ - riskBellmanOp P f α u hu g₁ x₂ := by
      simp [φ]
    have hφ0 : φ 0 = riskBellmanOp P f α u hu g₂ x₁ - riskBellmanOp P f α u hu g₂ x₂ := by
      simp [φ]
    have hdiff_eq : (riskBellmanOp P f α u hu g₁ x₁ - riskBellmanOp P f α u hu g₂ x₁) -
        (riskBellmanOp P f α u hu g₁ x₂ - riskBellmanOp P f α u hu g₂ x₂) = φ' ξ := by
      have h1 : φ 1 - φ 0 = φ' ξ := by rw [hslope]; ring
      linarith
    have hgt_meas : Measurable (fun y ↦ g₂ y + ξ * (g₁ y - g₂ y)) :=
      hg₂.add (measurable_const.mul (hg₁.sub hg₂))
    have hgt_bdd : ∀ y, |g₂ y + ξ * (g₁ y - g₂ y)| ≤ 3 * C := fun y ↦ by
      have hξ_abs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      calc |g₂ y + ξ * (g₁ y - g₂ y)| ≤ |g₂ y| + |ξ| * |g₁ y - g₂ y| := by
            simpa [abs_mul] using abs_add_le (g₂ y) (ξ * (g₁ y - g₂ y))
        _ ≤ C + 1 * (2 * C) := by nlinarith [hb₂ y, h12 y, abs_nonneg ξ, abs_nonneg (g₁ y - g₂ y)]
        _ = 3 * C := by ring
    have : IsProbabilityMeasure
        (expTiltMeasure (controlledKernel P u hu x₁) α (fun y ↦ g₂ y + ξ * (g₁ y - g₂ y))) :=
      isProbabilityMeasure_expTiltMeasure (controlledKernel P u hu x₁) α hgt_meas hgt_bdd
    have : IsProbabilityMeasure
        (expTiltMeasure (controlledKernel P u hu x₂) α (fun y ↦ g₂ y + ξ * (g₁ y - g₂ y))) :=
      isProbabilityMeasure_expTiltMeasure (controlledKernel P u hu x₂) α hgt_meas hgt_bdd
    have hφ'_le : |φ' ξ| ≤ γ * spanNorm (fun x ↦ g₁ x - g₂ x) := by
      calc |φ' ξ|
          ≤ (tvDist
              (expTiltMeasure (controlledKernel P u hu x₁) α (fun y ↦ g₂ y + ξ * (g₁ y - g₂ y)))
              (expTiltMeasure (controlledKernel P u hu x₂) α (fun y ↦ g₂ y + ξ * (g₁ y - g₂ y)))
              / 2) * spanNorm (fun x ↦ g₁ x - g₂ x) :=
            abs_integral_sub_le_half_tvDist_mul_spanNorm _ _ (hg₁.sub hg₂) h12
        _ ≤ γ * spanNorm (fun x ↦ g₁ x - g₂ x) :=
            mul_le_mul_of_nonneg_right (htv ξ hξ x₁ x₂) (spanNorm_nonneg (bdd_of_abs_le h12))
    rw [hdiff_eq]
    exact le_trans (le_abs_self _) hφ'_le
  · have : IsEmpty E := not_nonempty_iff.mp hE
    simp [spanNorm_def, Set.range_eq_empty]

theorem spanNorm_riskBellmanOp_sub_le_self
    (P : Kernel (E × U) E) [IsMarkovKernel P] (f : E → ℝ) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {g₁ g₂ : E → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {C : ℝ} (hb₁ : ∀ y, |g₁ y| ≤ C) (hb₂ : ∀ y, |g₂ y| ≤ C) :
    spanNorm (fun x ↦ riskBellmanOp P f α u hu g₁ x - riskBellmanOp P f α u hu g₂ x) ≤
      spanNorm (fun x ↦ g₁ x - g₂ x) := by
  have h := spanNorm_riskBellmanOp_sub_le_of_tvBound P f hα u hu hg₁ hg₂ (γ := 1) hb₁ hb₂
    fun t _ x₁ x₂ ↦ by
      have hgt_meas : Measurable (fun y ↦ g₂ y + t * (g₁ y - g₂ y)) :=
        hg₂.add (measurable_const.mul (hg₁.sub hg₂))
      have hgt_bdd : ∀ y, |g₂ y + t * (g₁ y - g₂ y)| ≤ C + |t| * (2 * C) := fun y ↦ by
        have h12 : |g₁ y - g₂ y| ≤ 2 * C := by
          calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := abs_sub _ _
            _ ≤ C + C := add_le_add (hb₁ y) (hb₂ y)
            _ = 2 * C := by ring
        calc |g₂ y + t * (g₁ y - g₂ y)| ≤ |g₂ y| + |t| * |g₁ y - g₂ y| := by
              simpa [abs_mul] using abs_add_le (g₂ y) (t * (g₁ y - g₂ y))
          _ ≤ C + |t| * (2 * C) := by nlinarith [hb₂ y, abs_nonneg t, abs_nonneg (g₁ y - g₂ y)]
      have : IsProbabilityMeasure
          (expTiltMeasure (controlledKernel P u hu x₁) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y))) :=
        isProbabilityMeasure_expTiltMeasure (controlledKernel P u hu x₁) α hgt_meas hgt_bdd
      have : IsProbabilityMeasure
          (expTiltMeasure (controlledKernel P u hu x₂) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y))) :=
        isProbabilityMeasure_expTiltMeasure (controlledKernel P u hu x₂) α hgt_meas hgt_bdd
      have htv := tvDist_le_add
        (μ := expTiltMeasure (controlledKernel P u hu x₁) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y)))
        (ν := expTiltMeasure (controlledKernel P u hu x₂) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y)))
      have hu1 :
          (expTiltMeasure (controlledKernel P u hu x₁) α
            (fun y ↦ g₂ y + t * (g₁ y - g₂ y))).real Set.univ = 1 := probReal_univ
      have hu2 :
          (expTiltMeasure (controlledKernel P u hu x₂) α
            (fun y ↦ g₂ y + t * (g₁ y - g₂ y))).real Set.univ = 1 := probReal_univ
      linarith
  simpa using h

/-- **Theorem 2 (Local Span Contraction under `(UE)`):**
Under `UniformErgodicKernel P Δ`, for any `α ≠ 0`, `0 ≤ M`, and bounded measurable `g₁, g₂` with
`spanNorm g₁ ≤ M` and `spanNorm g₂ ≤ M`, `riskBellmanOp P f α u hu` contracts the span seminorm
with factor `gammaSpanContract Δ α M < 1`. -/
theorem spanNorm_riskBellmanOp_sub_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    (f : E → ℝ) {α : ℝ} (hα : α ≠ 0) (u : E → U) (hu : Measurable u)
    {g₁ g₂ : E → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {C M : ℝ} (hM : 0 ≤ M) (hb₁ : ∀ y, |g₁ y| ≤ C) (hb₂ : ∀ y, |g₂ y| ≤ C)
    (hsp₁ : spanNorm g₁ ≤ M) (hsp₂ : spanNorm g₂ ≤ M) :
    spanNorm (fun x ↦ riskBellmanOp P f α u hu g₁ x - riskBellmanOp P f α u hu g₂ x) ≤
      gammaSpanContract Δ α M * spanNorm (fun x ↦ g₁ x - g₂ x) := by
  obtain ⟨hΔ₀, hΔ₁, hUE_bound⟩ := uniformErgodicKernel_iff.mp hUE
  have hγ₀ : 0 ≤ gammaSpanContract Δ α M := gammaSpanContract_nonneg hΔ₀ hM
  refine spanNorm_riskBellmanOp_sub_le_of_tvBound P f hα u hu hg₁ hg₂ hb₁ hb₂ ?_
  intro t ht x₁ x₂
  have hgt_meas : Measurable (fun y ↦ g₂ y + t * (g₁ y - g₂ y)) :=
    hg₂.add (measurable_const.mul (hg₁.sub hg₂))
  have hgt_bdd : ∀ y, |g₂ y + t * (g₁ y - g₂ y)| ≤ C + |t| * (2 * C) := fun y ↦ by
    have h12 : |g₁ y - g₂ y| ≤ 2 * C := by
      calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := abs_sub _ _
        _ ≤ C + C := add_le_add (hb₁ y) (hb₂ y)
        _ = 2 * C := by ring
    calc |g₂ y + t * (g₁ y - g₂ y)| ≤ |g₂ y| + |t| * |g₁ y - g₂ y| := by
          simpa [abs_mul] using abs_add_le (g₂ y) (t * (g₁ y - g₂ y))
      _ ≤ C + |t| * (2 * C) := by nlinarith [hb₂ y, abs_nonneg t, abs_nonneg (g₁ y - g₂ y)]
  have hgt_span : ∀ y y',
      (g₂ y + t * (g₁ y - g₂ y)) - (g₂ y' + t * (g₁ y' - g₂ y')) ≤ M := by
    intro y y'
    have h1 : g₁ y - g₁ y' ≤ M :=
      le_trans (le_trans (le_abs_self _) (abs_sub_le_spanNorm (bdd_of_abs_le hb₁) y y')) hsp₁
    have h2 : g₂ y - g₂ y' ≤ M :=
      le_trans (le_trans (le_abs_self _) (abs_sub_le_spanNorm (bdd_of_abs_le hb₂) y y')) hsp₂
    have heq : (g₂ y + t * (g₁ y - g₂ y)) - (g₂ y' + t * (g₁ y' - g₂ y')) =
        (1 - t) * (g₂ y - g₂ y') + t * (g₁ y - g₁ y') := by ring
    rw [heq]
    nlinarith [ht.1, ht.2]
  set ν₁ := expTiltMeasure (controlledKernel P u hu x₁) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y))
  set ν₂ := expTiltMeasure (controlledKernel P u hu x₂) α (fun y ↦ g₂ y + t * (g₁ y - g₂ y))
  have : IsProbabilityMeasure ν₁ :=
    isProbabilityMeasure_expTiltMeasure (controlledKernel P u hu x₁) α hgt_meas hgt_bdd
  have : IsProbabilityMeasure ν₂ :=
    isProbabilityMeasure_expTiltMeasure (controlledKernel P u hu x₂) α hgt_meas hgt_bdd
  set c := Real.exp (-|α| * M)
  have hsub_le : ∀ B : Set E, MeasurableSet B →
      ν₁.real B - ν₂.real B ≤ gammaSpanContract Δ α M := by
    intro B hB
    have hlow₂ : c * (controlledKernel P u hu x₂).real B ≤ ν₂.real B :=
      expTiltMeasure_real_ge (controlledKernel P u hu x₂) α hgt_meas hgt_bdd hgt_span hB
    have hlow₁ : c * (controlledKernel P u hu x₁).real Bᶜ ≤ ν₁.real Bᶜ :=
      expTiltMeasure_real_ge (controlledKernel P u hu x₁) α hgt_meas hgt_bdd hgt_span hB.compl
    have hcompl₁ : ν₁.real B + ν₁.real Bᶜ = 1 := probReal_add_probReal_compl (μ := ν₁) hB
    have hcomplP : (controlledKernel P u hu x₁).real B +
        (controlledKernel P u hu x₁).real Bᶜ = 1 :=
      probReal_add_probReal_compl (μ := controlledKernel P u hu x₁) hB
    have hker : (controlledKernel P u hu x₁).real B -
        (controlledKernel P u hu x₂).real B ≤ Δ := by
      have h := hUE_bound x₁ x₂ (u x₁) (u x₂) hB
      simpa [constControlKernel_apply, controlledKernel_apply] using h
    have hc_pos : 0 < c := Real.exp_pos _
    rw [gammaSpanContract_def]
    nlinarith
  have hetv : etvDist ν₁ ν₂ ≤ 2 * ENNReal.ofReal (gammaSpanContract Δ α M) := by
    rw [etvDist_le_two_mul_iff (by simp [measure_univ])]
    intro B hB
    have h1 := hsub_le B hB
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν₁ B),
      ← ENNReal.ofReal_toReal (measure_ne_top ν₂ B),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hγ₀]
    exact ENNReal.ofReal_le_ofReal (by dsimp [Measure.real] at h1; linarith)
  rw [tvDist, div_le_iff₀ two_pos]
  calc (etvDist ν₁ ν₂).toReal
      ≤ (2 * ENNReal.ofReal (gammaSpanContract Δ α M)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hetv
    _ = gammaSpanContract Δ α M * 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ₀]; norm_num; ring

/-- **Small-`α` Uniform Invariant Ball under `(UE)`:**
For `|α| ≤ (1 - Δ) * Real.log 2 / (2 * (M_f + 1))` and `spanNorm f ≤ M_f`,
`riskBellmanOp P f α u hu` maps `{g | spanNorm g ≤ 2 * (M_f + 1) / (1 - Δ)}` into itself with
contraction rate `gammaSpanContract Δ α (2 * (M_f + 1) / (1 - Δ)) ≤ (1 + Δ) / 2 < 1`
(uniform in `u` and `α`). -/
theorem spanNorm_riskBellmanOp_smallAlpha_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {f : E → ℝ} {C_f M_f : ℝ} (hMf : 0 ≤ M_f)
    (hbf : ∀ x, |f x| ≤ C_f) (hspf : spanNorm f ≤ M_f)
    {α : ℝ} (hα : α ≠ 0) (hα_small : |α| ≤ (1 - Δ) * Real.log 2 / (2 * (M_f + 1)))
    (u : E → U) (hu : Measurable u) {g : E → ℝ} (hg : Measurable g) {C_g : ℝ}
    (hbg : ∀ x, |g x| ≤ C_g) (hspg : spanNorm g ≤ 2 * (M_f + 1) / (1 - Δ)) :
    gammaSpanContract Δ α (2 * (M_f + 1) / (1 - Δ)) ≤ (1 + Δ) / 2 ∧
      spanNorm (riskBellmanOp P f α u hu g) ≤ 2 * (M_f + 1) / (1 - Δ) := by
  obtain ⟨hΔ₀, hΔ₁, _⟩ := uniformErgodicKernel_iff.mp hUE
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ₁
  have hMf1 : 0 < 2 * (M_f + 1) := by linarith
  set R := 2 * (M_f + 1) / (1 - Δ)
  have hR_pos : 0 < R := div_pos hMf1 h1Δ
  have hαR : |α| * R ≤ Real.log 2 := by
    calc |α| * R ≤ ((1 - Δ) * Real.log 2 / (2 * (M_f + 1))) * (2 * (M_f + 1) / (1 - Δ)) :=
          mul_le_mul_of_nonneg_right hα_small hR_pos.le
      _ = Real.log 2 := by field_simp [h1Δ.ne', hMf1.ne']
  have hexp : 1 / 2 ≤ Real.exp (-|α| * R) := by
    have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-|α| * R) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log two_pos] at h1
    simpa [one_div] using h1
  have hγ_le : gammaSpanContract Δ α R ≤ (1 + Δ) / 2 := by
    rw [gammaSpanContract_def]
    nlinarith
  refine ⟨hγ_le, ?_⟩
  have h0_bdd : ∀ x : E, |(fun _ : E ↦ (0 : ℝ)) x| ≤ C_g := fun x ↦ by
    simpa using le_trans (abs_nonneg _) (hbg x)
  have hsub := spanNorm_riskBellmanOp_sub_le P hUE f hα u hu hg measurable_const hR_pos.le
    hbg h0_bdd hspg (by simp [R, hR_pos.le])
  have h0_eval : riskBellmanOp P f α u hu (fun _ ↦ 0) = f := by
    ext x
    simp [riskBellmanOp_const P f hα u hu 0 x]
  rw [h0_eval] at hsub
  have hdiff_bdd : BddBelow (Set.range fun x ↦ riskBellmanOp P f α u hu g x - f x) ∧
      BddAbove (Set.range fun x ↦ riskBellmanOp P f α u hu g x - f x) := by
    refine bdd_of_abs_le (C := (1 / |α|) * (|α| * C_g)) fun x ↦ ?_
    rw [riskBellmanOp_def, add_sub_cancel_left, abs_mul, one_div, abs_inv]
    have ⟨hlo, hhi⟩ := log_integral_exp_bounds (controlledKernel P u hu x) α hg hbg
    have hlog_abs : |Real.log (∫ y, Real.exp (α * g y) ∂(controlledKernel P u hu x))| ≤ |α| * C_g :=
      abs_le.mpr ⟨by linarith, hhi⟩
    rw [one_div]
    exact mul_le_mul_of_nonneg_left hlog_abs (inv_nonneg.mpr (abs_nonneg α))
  have hsum_eq : riskBellmanOp P f α u hu g =
      fun x ↦ f x + (riskBellmanOp P f α u hu g x - f x) := by
    ext x; ring
  rw [hsum_eq]
  have hadd := spanNorm_add_le (bdd_of_abs_le hbf) hdiff_bdd
  have hsub_id : (fun x ↦ g x - (fun _ : E ↦ (0 : ℝ)) x) = g := by ext x; simp
  rw [hsub_id] at hsub
  have hstep1 : spanNorm (fun x ↦ riskBellmanOp P f α u hu g x - f x) ≤ ((1 + Δ) / 2) * R :=
    le_trans hsub (le_trans (mul_le_mul_of_nonneg_right hγ_le (spanNorm_nonneg (bdd_of_abs_le hbg)))
      (mul_le_mul_of_nonneg_left hspg (by linarith)))
  have hR_eq : (M_f + 1) + ((1 + Δ) / 2) * R = R := by
    dsimp [R]; field_simp [h1Δ.ne']; ring
  linarith

end TheoremTwoLocal

end Papers.arxiv_2412_00587
