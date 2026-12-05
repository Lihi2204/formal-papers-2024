module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassili N. Kolokoltsov, Egor M. Dranov,
   Denis E. Piskun, "A new approach to the theory of optimal income tax", arXiv:2408.14476 (v1),
   https://arxiv.org/abs/2408.14476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Utility Under Linear Taxation

Formalization of Section 5 ("Logarithmic utility function", lines 588–689,
and Figures 2–4) of Vassili N. Kolokoltsov, Egor M. Dranov, and Denis E. Piskun, *"A new approach
to the theory of optimal income tax"* (`arXiv:2408.14476v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Individual optimization (lines 590–606): `logUtility`, `kConst`, `logEffortMax`, `logUtilityMax`,
  `logTaxMax`, `logEffortMax_mem_Ico`, `logUtility_eq_logUtilityMax`, `isMaxOn_logUtility`,
  `eq_logEffortMax_of_isMaxOn`.
* General expectation and variance decomposition (lines 608–624): `logActiveInd`,
  `logExcessUtility`, `expectedUtility_logTax_eq`, `variance_logTax_eq`, `variance_logTax_eq_Icc`.
* Uniform skill distribution and balanced budget (`\eqref{common form}`, `\eqref{sig(be)}`,
  `\eqref{common form 2}`, lines 625–648): `logBudgetRatio`, `logBalancedAlpha`,
  `logUniformBalancedBudget_iff`, `logIntegrand`, `logF₁`, `logF₂`, `logF₁_eq`, `logG₁`, `logG₂`,
  `logUniformExpectedUtility_eq`, `logUniformStd_eq`.
* Analytic existence and uniqueness of the optimal tax rate (line 663): `logExpectedUtilityCurve`,
  `logBetaOfZ`, `logZOfBeta`, `logCurveZ`, `logScoreZ`,
  `exists_unique_isMaxOn_logExpectedUtilityCurve`.

## Formalization Notes

* Line 592 prints `u(c, l) = \ln(c) + A \ln(1 - l)`, whereas all derivations in lines 597–688
  (including `l_{\max}(n) = (A \beta n - \alpha) / ((A + 1) \beta n)`, `\eqref{sig(be)}`, and
  Figures 2–4) use `u(c, l) = A \ln(c) + \ln(1 - l)`, which we formalize.
* Line 685 writes "minimizing the function $V=U-c\si_u$" for maximizing $V = U - c \sigma_u$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ProbabilityTheory Topology ENNReal Interval

namespace Papers.arxiv_2408_14476

/-! ### Individual Optimization Under Logarithmic Utility -/

/-- Logarithmic utility `A * log c + log (1 - l)` of consumption `c` and labor effort `l`. -/
noncomputable def logUtility (A c l : ℝ) : ℝ := A * Real.log c + Real.log (1 - l)

/-- Auxiliary constant `k(A) = A * log A - (A + 1) * log (A + 1)` in indirect utility. -/
noncomputable def kConst (A : ℝ) : ℝ := A * Real.log A - (A + 1) * Real.log (A + 1)

/-- Optimal labor effort `(A * β * n - α) / ((A + 1) * β * n)` above threshold `α / (A * β)`,
and `0` below it. -/
noncomputable def logEffortMax (A α β n : ℝ) : ℝ :=
  if α / (A * β) ≤ n then (A * β * n - α) / ((A + 1) * β * n) else 0

/-- Maximum indirect utility attained by an agent of skill `n` under linear tax `(α, β)`. -/
noncomputable def logUtilityMax (A α β n : ℝ) : ℝ :=
  A * Real.log α + if α / (A * β) ≤ n then
    kConst A + A * Real.log (1 + n / (α / β)) + Real.log ((α / β + n) / n) else 0

/-- Tax `-α + (1 - β) * (n * logEffortMax A α β n)` paid at optimal effort. -/
noncomputable def logTaxMax (A α β n : ℝ) : ℝ := -α + (1 - β) * (n * logEffortMax A α β n)

theorem logUtility_def (A c l : ℝ) : logUtility A c l = A * Real.log c + Real.log (1 - l) := rfl
theorem kConst_def (A : ℝ) : kConst A = A * Real.log A - (A + 1) * Real.log (A + 1) := rfl
theorem logEffortMax_def (A α β n : ℝ) : logEffortMax A α β n =
    if α / (A * β) ≤ n then (A * β * n - α) / ((A + 1) * β * n) else 0 := rfl
theorem logUtilityMax_def (A α β n : ℝ) : logUtilityMax A α β n = A * Real.log α +
    if α / (A * β) ≤ n then
      kConst A + A * Real.log (1 + n / (α / β)) + Real.log ((α / β + n) / n) else 0 := rfl
theorem logTaxMax_def (A α β n : ℝ) :
    logTaxMax A α β n = -α + (1 - β) * (n * logEffortMax A α β n) := rfl

/-- For positive parameters `A, α, β, n`, optimal effort lies in `Set.Ico 0 1`. -/
theorem logEffortMax_mem_Ico {A α β n : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n) :
    logEffortMax A α β n ∈ Set.Ico 0 1 := by
  rw [logEffortMax]; split_ifs with h
  · have hle : α ≤ n * (A * β) := (div_le_iff₀ (mul_pos hA hβ)).mp h
    have hden : 0 < (A + 1) * β * n := by positivity
    exact ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by nlinarith [mul_pos hβ hn])⟩
  · exact ⟨le_rfl, zero_lt_one⟩

/-- Evaluating `logUtility` at `logEffortMax A α β n` yields `logUtilityMax A α β n`. -/
theorem logUtility_eq_logUtilityMax {A α β n : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hn : 0 < n) :
    logUtility A (α + β * n * logEffortMax A α β n) (logEffortMax A α β n) =
      logUtilityMax A α β n := by
  rw [logUtility, logEffortMax, logUtilityMax]; split_ifs with h
  · have hA1 : 0 < A + 1 := by linarith
    have hc : α + β * n * ((A * β * n - α) / ((A + 1) * β * n)) =
        α * (A / (A + 1)) * (1 + n / (α / β)) := by
      field_simp [hA.ne', hα.ne', hβ.ne', hn.ne', hA1.ne']; ring
    have hl : 1 - (A * β * n - α) / ((A + 1) * β * n) = (A + 1)⁻¹ * ((α / β + n) / n) := by
      field_simp [hA.ne', hα.ne', hβ.ne', hn.ne', hA1.ne']; ring
    rw [hc, hl, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hα.ne' (by positivity), Real.log_div hA.ne' hA1.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_inv, kConst]; ring
  · simp

private lemma log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne']; have := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have heq : x / y - 1 = (x - y) / y := by field_simp [hy.ne']
  linarith

private lemma log_sub_log_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    Real.log x - Real.log y < (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne']
  have := Real.log_lt_sub_one_of_pos (div_pos hx hy) (fun h ↦ hne ((div_eq_one_iff_eq hy.ne').mp h))
  have heq : x / y - 1 = (x - y) / y := by field_simp [hy.ne']
  linarith

private lemma logUtility_sub_le_and_lt {A α β n l : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hn : 0 < n) (hl : l ∈ Set.Ico 0 1) :
    logUtility A (α + β * n * l) l ≤
        logUtility A (α + β * n * logEffortMax A α β n) (logEffortMax A α β n) ∧
      (l ≠ logEffortMax A α β n → logUtility A (α + β * n * l) l <
        logUtility A (α + β * n * logEffortMax A α β n) (logEffortMax A α β n)) := by
  have hAB : 0 < A * β := mul_pos hA hβ
  have hcl : 0 < α + β * n * l := by nlinarith [hl.1, mul_pos hβ hn]
  have h1l : 0 < 1 - l := sub_pos.mpr hl.2; rw [logEffortMax]; split_ifs with h
  · set l₀ := (A * β * n - α) / ((A + 1) * β * n)
    have hl₀_mem : l₀ ∈ Set.Ico 0 1 := by
      have := logEffortMax_mem_Ico hA hα hβ hn
      rwa [logEffortMax, ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))] at this
    have hcl₀ : 0 < α + β * n * l₀ := by nlinarith [hl₀_mem.1, mul_pos hβ hn]
    have h1l₀ : 0 < 1 - l₀ := sub_pos.mpr hl₀_mem.2; have hA1 : 0 < A + 1 := by linarith
    have hlog1 : Real.log (α + β * n * l) - Real.log (α + β * n * l₀) ≤
        β * n * (l - l₀) / (α + β * n * l₀) := by convert log_sub_log_le hcl hcl₀ using 1; ring
    have hlog2 : Real.log (1 - l) - Real.log (1 - l₀) ≤ -(l - l₀) / (1 - l₀) := by
      convert log_sub_log_le h1l h1l₀ using 1; ring
    have hc₀ : α + β * n * l₀ = A * (α + β * n) / (A + 1) := by
      simp only [l₀]; field_simp [hA.ne', hβ.ne', hn.ne', hA1.ne']; ring
    have h1l₀_v : 1 - l₀ = (α + β * n) / ((A + 1) * β * n) := by
      simp only [l₀]; field_simp [hA.ne', hβ.ne', hn.ne', hA1.ne']; ring
    have hfoc : A * (β * n * (l - l₀) / (α + β * n * l₀)) + -(l - l₀) / (1 - l₀) = 0 := by
      have habn : α + β * n ≠ 0 := by positivity
      rw [hc₀, h1l₀_v]; field_simp [hA.ne', hβ.ne', hn.ne', hA1.ne', habn]; ring
    refine ⟨by simp only [logUtility]; nlinarith [mul_le_mul_of_nonneg_left hlog1 hA.le],
      fun hne ↦ ?_⟩
    have hlog2_lt : Real.log (1 - l) - Real.log (1 - l₀) < -(l - l₀) / (1 - l₀) := by
      convert log_sub_log_lt h1l h1l₀ (fun h ↦ hne (by linarith)) using 1; ring
    simp only [logUtility]; nlinarith [mul_le_mul_of_nonneg_left hlog1 hA.le]
  · push Not at h; have hABn : A * β * n < α := by have := (lt_div_iff₀ hAB).mp h; linarith
    have hlog1 : Real.log (α + β * n * l) - Real.log α ≤ β * n * l / α := by
      convert log_sub_log_le hcl hα using 1; ring
    have hlog2 : Real.log (1 - l) ≤ -l := by have := Real.log_le_sub_one_of_pos h1l; linarith
    have hlin : A * (β * n * l / α) + -l = l * (A * β * n - α) / α := by field_simp [hα.ne']; ring
    refine ⟨?_, fun hne ↦ ?_⟩
    · have : A * (β * n * l / α) + -l ≤ 0 := by
        rw [hlin]; exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hl.1 (sub_nonpos.mpr hABn.le)) hα.le
      simp only [logUtility, mul_zero, add_zero, sub_zero, Real.log_one]
      nlinarith [mul_le_mul_of_nonneg_left hlog1 hA.le]
    · have : A * (β * n * l / α) + -l < 0 := by
        rw [hlin]; exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (lt_of_le_of_ne hl.1 (Ne.symm hne)) (sub_neg.mpr hABn)) hα
      simp only [logUtility, mul_zero, add_zero, sub_zero, Real.log_one]
      nlinarith [mul_le_mul_of_nonneg_left hlog1 hA.le]

/-- `logEffortMax A α β n` maximizes `l ↦ logUtility A (α + β * n * l) l` on `Set.Ico 0 1`. -/
theorem isMaxOn_logUtility {A α β n : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n) :
    IsMaxOn (fun l ↦ logUtility A (α + β * n * l) l) (Set.Ico 0 1) (logEffortMax A α β n) :=
  isMaxOn_iff.mpr fun _ hl ↦ (logUtility_sub_le_and_lt hA hα hβ hn hl).1

/-- Uniqueness of the optimal effort `logEffortMax A α β n` on `Set.Ico 0 1`. -/
theorem eq_logEffortMax_of_isMaxOn {A α β n l : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hn : 0 < n) (hl : l ∈ Set.Ico 0 1)
    (hmax : IsMaxOn (fun x ↦ logUtility A (α + β * n * x) x) (Set.Ico 0 1) l) :
    l = logEffortMax A α β n := by
  by_contra hne; have hlt := (logUtility_sub_le_and_lt hA hα hβ hn hl).2 hne
  have := (isMaxOn_iff.mp hmax) _ (logEffortMax_mem_Ico hA hα hβ hn); linarith

/-! ### General Expectation and Variance Decomposition -/

/-- Indicator of the active-labor regime `n ≥ α / (A * β)`. -/
noncomputable def logActiveInd (A α β n : ℝ) : ℝ :=
  (Set.Ici (α / (A * β))).indicator (fun _ ↦ (1 : ℝ)) n

/-- Non-constant excess utility term above `A * log α` on the active-labor regime. -/
noncomputable def logExcessUtility (A α β n : ℝ) : ℝ :=
  (Set.Ici (α / (A * β))).indicator
    (fun m ↦ A * Real.log (1 + m / (α / β)) + Real.log ((α / β + m) / m)) n

private lemma logUtilityMax_eq_decomp (A α β n : ℝ) : logUtilityMax A α β n =
    A * Real.log α + kConst A * logActiveInd A α β n + logExcessUtility A α β n := by
  simp only [logUtilityMax, logActiveInd, logExcessUtility, Set.indicator, Set.mem_Ici]
  split_ifs <;> ring

private lemma memLp_logActiveInd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : AEMeasurable N μ) (A α β : ℝ) :
    MemLp (fun ω ↦ logActiveInd A α β (N ω)) 2 μ := by
  refine MemLp.of_bound ((measurable_const.indicator measurableSet_Ici).comp_aemeasurable
    hN).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [logActiveInd, Set.indicator, Set.mem_Ici]; split_ifs <;> norm_num

/-- General expectation formula (line 610) for optimal logarithmic utility. -/
theorem expectedUtility_logTax_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : AEMeasurable N μ)
    (A α β : ℝ) (hY : Integrable (fun ω ↦ logExcessUtility A α β (N ω)) μ) :
    ∫ ω, logUtilityMax A α β (N ω) ∂μ = A * Real.log α +
      ∫ ω, (kConst A + A * Real.log (1 + N ω / (α / β)) +
        Real.log ((α / β + N ω) / N ω)) * logActiveInd A α β (N ω) ∂μ := by
  have hI_int := (memLp_logActiveInd hN A α β).integrable one_le_two
  have hsum_int : Integrable
      (fun ω ↦ kConst A * logActiveInd A α β (N ω) + logExcessUtility A α β (N ω)) μ :=
    (hI_int.const_mul _).add hY
  have hfun1 : (fun ω ↦ logUtilityMax A α β (N ω)) = fun ω ↦
      A * Real.log α + (kConst A * logActiveInd A α β (N ω) + logExcessUtility A α β (N ω)) := by
    ext ω; rw [logUtilityMax_eq_decomp]; ring
  have hfun2 : (fun ω ↦ (kConst A + A * Real.log (1 + N ω / (α / β)) +
        Real.log ((α / β + N ω) / N ω)) * logActiveInd A α β (N ω)) =
      fun ω ↦ kConst A * logActiveInd A α β (N ω) + logExcessUtility A α β (N ω) := by
    ext ω
    simp only [logActiveInd, logExcessUtility, Set.indicator, Set.mem_Ici]; split_ifs <;> ring
  rw [hfun1, integral_add (integrable_const _) hsum_int, integral_const, hfun2]
  simp [Measure.real]

/-- General variance decomposition (lines 612–623) for optimal logarithmic utility. -/
theorem variance_logTax_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : AEMeasurable N μ)
    (A α β : ℝ) (hY : MemLp (fun ω ↦ logExcessUtility A α β (N ω)) 2 μ) :
    ProbabilityTheory.variance (fun ω ↦ logUtilityMax A α β (N ω)) μ =
      (kConst A) ^ 2 * ProbabilityTheory.variance (fun ω ↦ logActiveInd A α β (N ω)) μ +
        ProbabilityTheory.variance (fun ω ↦ logExcessUtility A α β (N ω)) μ +
        2 * kConst A * (1 - ∫ ω, logActiveInd A α β (N ω) ∂μ) *
          ∫ ω, logExcessUtility A α β (N ω) ∂μ := by
  set I : Ω → ℝ := fun ω ↦ logActiveInd A α β (N ω)
  set Y : Ω → ℝ := fun ω ↦ logExcessUtility A α β (N ω)
  have hI : MemLp I 2 μ := memLp_logActiveInd hN A α β
  have hkIY : MemLp (fun ω ↦ kConst A * I ω + Y ω) 2 μ := (hI.const_mul (kConst A)).add hY
  have hfun : (fun ω ↦ logUtilityMax A α β (N ω)) =
      fun ω ↦ A * Real.log α + (kConst A * I ω + Y ω) := by
    ext ω; dsimp only [I, Y]; rw [logUtilityMax_eq_decomp]; ring
  rw [hfun, ProbabilityTheory.variance_const_add hkIY.aestronglyMeasurable,
    ProbabilityTheory.variance_eq_sub hkIY, ProbabilityTheory.variance_eq_sub hI,
    ProbabilityTheory.variance_eq_sub hY]
  have hI_int := hI.integrable one_le_two; have hY_int := hY.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := by simpa [Pi.pow_apply] using hY.integrable_sq
  have hI_sq : (fun ω ↦ I ω ^ 2) = I := by
    ext ω; simp only [I, logActiveInd, Set.indicator, Set.mem_Ici]; split_ifs <;> norm_num
  have hIY : (fun ω ↦ I ω * Y ω) = Y := by
    ext ω; simp only [I, Y, logActiveInd, logExcessUtility, Set.indicator, Set.mem_Ici]
    split_ifs <;> ring
  have hsum_sq : (fun ω ↦ (kConst A * I ω + Y ω) ^ 2) =
      fun ω ↦ (kConst A) ^ 2 * I ω + (2 * kConst A * Y ω + Y ω ^ 2) := by
    ext ω; have h1 := congr_fun hI_sq ω; have h2 := congr_fun hIY ω
    calc (kConst A * I ω + Y ω) ^ 2 =
          (kConst A) ^ 2 * I ω ^ 2 + 2 * kConst A * (I ω * Y ω) + Y ω ^ 2 := by ring
      _ = (kConst A) ^ 2 * I ω + (2 * kConst A * Y ω + Y ω ^ 2) := by rw [h1, h2]; ring
  have hint_a : Integrable (fun ω ↦ 2 * kConst A * Y ω + Y ω ^ 2) μ :=
    (hY_int.const_mul _).add hY2_int
  have hint_b : Integrable (fun ω ↦ kConst A * I ω + Y ω) μ := (hI_int.const_mul _).add hY_int
  simp only [Pi.pow_apply, hI_sq]
  rw [hsum_sq, integral_add (hI_int.const_mul _) hint_a, integral_add (hY_int.const_mul _) hY2_int,
    integral_add (hI_int.const_mul _) hY_int, integral_const_mul, integral_const_mul,
    integral_const_mul]; ring

/-- Atomless nonnegative form of line 618 rewriting `1 - E[I_[α/(A*β), ∞)(N)]` as
`E[I_[0, α/(A*β)](N)]`. -/
theorem variance_logTax_eq_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : AEMeasurable N μ)
    (A α β : ℝ) (hY : MemLp (fun ω ↦ logExcessUtility A α β (N ω)) 2 μ)
    (hN_nonneg : ∀ᵐ ω ∂μ, 0 ≤ N ω) (hN_atom : μ {ω | N ω = α / (A * β)} = 0) :
    ProbabilityTheory.variance (fun ω ↦ logUtilityMax A α β (N ω)) μ =
      (kConst A) ^ 2 * ProbabilityTheory.variance (fun ω ↦ logActiveInd A α β (N ω)) μ +
        ProbabilityTheory.variance (fun ω ↦ logExcessUtility A α β (N ω)) μ +
        2 * kConst A *
          (∫ ω, (Set.Icc 0 (α / (A * β))).indicator (fun _ ↦ (1 : ℝ)) (N ω) ∂μ) *
          ∫ ω, logExcessUtility A α β (N ω) ∂μ := by
  rw [variance_logTax_eq hN A α β hY]; congr 2
  have hae : (fun ω ↦ (1 : ℝ) - logActiveInd A α β (N ω)) =ᵐ[μ]
      fun ω ↦ (Set.Icc 0 (α / (A * β))).indicator (fun _ ↦ (1 : ℝ)) (N ω) := by
    have hne : ∀ᵐ ω ∂μ, N ω ≠ α / (A * β) := by rw [ae_iff]; simpa [Classical.not_not] using hN_atom
    filter_upwards [hN_nonneg, hne] with ω h0 hne_ω
    simp only [logActiveInd, Set.indicator, Set.mem_Ici, Set.mem_Icc]; split_ifs with h1 h2 h3
    · exact False.elim (hne_ω (le_antisymm h2.2 h1))
    · ring
    · ring
    · exact False.elim (h3 ⟨h0, le_of_not_ge h1⟩)
  rw [← integral_congr_ae hae,
    integral_sub (integrable_const _) ((memLp_logActiveInd hN A α β).integrable one_le_two),
    integral_const]; simp [Measure.real]

/-! ### Uniform Skill Distribution Specialization and Balanced Budget -/

/-- Budget-balancing ratio `σ(A, β) = α / (β * s)` for `N ~ Uniform[0, s]`
(`\eqref{sig(be)}`, line 636). -/
noncomputable def logBudgetRatio (A β : ℝ) : ℝ :=
  (A / (1 - β)) * (1 + A * β - Real.sqrt ((A + 1) * β * (2 + (A - 1) * β)))

/-- Budget-balancing lump-sum subsidy `α(A, β, s) = β * s * logBudgetRatio A β`. -/
noncomputable def logBalancedAlpha (A β s : ℝ) : ℝ := β * s * logBudgetRatio A β

theorem logBudgetRatio_def (A β : ℝ) : logBudgetRatio A β =
    (A / (1 - β)) * (1 + A * β - Real.sqrt ((A + 1) * β * (2 + (A - 1) * β))) := rfl
theorem logBalancedAlpha_def (A β s : ℝ) :
    logBalancedAlpha A β s = β * s * logBudgetRatio A β := rfl

private lemma logBudgetRatio_rationalization (A β : ℝ) :
    (1 + A * β) ^ 2 - (A + 1) * β * (2 + (A - 1) * β) = (1 - β) ^ 2 := by ring

private lemma logBudgetRatio_radicand_pos {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < (A + 1) * β * (2 + (A - 1) * β) := by
  have : 0 < 2 + (A - 1) * β := by nlinarith
  positivity

/-- Rationalized quotient form `A * (1 - β) / (1 + A * β + √(...))` of `logBudgetRatio A β`. -/
theorem logBudgetRatio_eq_div {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    logBudgetRatio A β =
      A * (1 - β) / (1 + A * β + Real.sqrt ((A + 1) * β * (2 + (A - 1) * β))) := by
  rw [logBudgetRatio]; set r := Real.sqrt ((A + 1) * β * (2 + (A - 1) * β))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (A + 1) * β * (2 + (A - 1) * β) :=
    Real.sq_sqrt (logBudgetRatio_radicand_pos hA hβ0 hβ1).le
  field_simp [sub_ne_zero.mpr hβ1.ne', (by positivity : 1 + A * β + r ≠ 0)]
  calc (1 + A * β - r) * (1 + A * β + r) = (1 + A * β) ^ 2 - r ^ 2 := by ring
    _ = (1 - β) ^ 2 := by rw [hr_sq]; exact logBudgetRatio_rationalization A β

/-- For `A > 0` and `β ∈ (0, 1)`, `logBudgetRatio A β` lies strictly in `(0, A)`. -/
theorem logBudgetRatio_mem_Ioo {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    logBudgetRatio A β ∈ Set.Ioo 0 A := by
  rw [logBudgetRatio_eq_div hA hβ0 hβ1]; set r := Real.sqrt ((A + 1) * β * (2 + (A - 1) * β))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (logBudgetRatio_radicand_pos hA hβ0 hβ1)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; have hden : 0 < 1 + A * β + r := by positivity
  refine ⟨div_pos (mul_pos hA h1β) hden, (div_lt_iff₀ hden).mpr ?_⟩
  have : 0 < A * ((A + 1) * β + r) := mul_pos hA (by positivity); linarith

/-- Quadratic balance equation `(1 - β) * (A - σ)^2 = 2 * A * (A + 1) * β * σ` satisfied by
`σ = logBudgetRatio A β`. -/
theorem logBudgetRatio_quad {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 - β) * (A - logBudgetRatio A β) ^ 2 = 2 * A * (A + 1) * β * logBudgetRatio A β := by
  rw [logBudgetRatio]; set r := Real.sqrt ((A + 1) * β * (2 + (A - 1) * β))
  have hr_sq : r ^ 2 = (A + 1) * β * (2 + (A - 1) * β) :=
    Real.sq_sqrt (logBudgetRatio_radicand_pos hA hβ0 hβ1).le
  field_simp [sub_ne_zero.mpr hβ1.ne']
  calc (1 - β - (1 + β * A - r)) ^ 2 =
        (1 + A * β) ^ 2 - (A + 1) * β * (2 + (A - 1) * β) - (1 - β) ^ 2 +
          (r ^ 2 - (A + 1) * β * (2 + (A - 1) * β)) + β * (1 + β * A - r) * 2 * (A + 1) := by ring
    _ = β * (1 + β * A - r) * 2 * (A + 1) := by rw [hr_sq]; ring

private lemma logTaxMax_eq_neg_alpha {A α β n : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hn : n ≤ α / (A * β)) : logTaxMax A α β n = -α := by
  simp only [logTaxMax, logEffortMax]; split_ifs with h
  · have hnum : A * β * n - α = 0 := by rw [le_antisymm hn h]; field_simp [hA.ne', hβ.ne']; ring
    simp [hnum]
  · ring

/-- Balanced-budget equivalence `\eqref{sig(be)}` (line 636) for `N ~ Uniform[0, s]` via FTC. -/
theorem logUniformBalancedBudget_iff {A β s α : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) (hα : 0 < α) :
    (1 / s) * ∫ n in (0 : ℝ)..s, logTaxMax A α β n = 0 ↔ α = logBalancedAlpha A β s := by
  set n₀ := α / (A * β); have hAB : 0 < A * β := mul_pos hA hβ0
  have hn₀_pos : 0 < n₀ := div_pos hα hAB
  by_cases hs_le : s ≤ n₀
  · have hcongr : Set.EqOn (logTaxMax A α β) (fun _ ↦ -α) (Set.uIcc 0 s) := fun n hn ↦ by
      rw [Set.uIcc_of_le hs.le] at hn; exact logTaxMax_eq_neg_alpha hA hβ0 (hn.2.trans hs_le)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    constructor
    · intro h0; have : (1 / s) * (s * -α) = -α := by field_simp [hs.ne']
      linarith
    · intro hα_eq; exfalso; have hσ_lt := (logBudgetRatio_mem_Ioo hA hβ0 hβ1).2
      have := (le_div_iff₀ hAB).mp hs_le; rw [hα_eq, logBalancedAlpha] at this
      nlinarith [mul_pos hβ0 hs]
  · push Not at hs_le; have hA1 : 0 < A + 1 := by linarith
    have hcongr1 : Set.EqOn (logTaxMax A α β) (fun _ ↦ -α) (Set.uIcc 0 n₀) := fun n hn ↦ by
      rw [Set.uIcc_of_le hn₀_pos.le] at hn; exact logTaxMax_eq_neg_alpha hA hβ0 hn.2
    have hcongr2 : Set.EqOn (logTaxMax A α β)
        (fun n ↦ -α + ((1 - β) / ((A + 1) * β)) * (A * β * n - α)) (Set.uIcc n₀ s) := by
      intro n hn; rw [Set.uIcc_of_le hs_le.le] at hn; have hn_pos : 0 < n := hn₀_pos.trans_le hn.1
      simp only [logTaxMax, logEffortMax]
      rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hn.1))]
      field_simp [hA1.ne', hβ0.ne', hn_pos.ne']
    let F_tax : ℝ → ℝ :=
      fun n ↦ -α * n + ((1 - β) / (2 * A * (A + 1) * β ^ 2)) * (A * β * n - α) ^ 2
    have hi2 : IntervalIntegrable (fun n ↦ -α + ((1 - β) / ((A + 1) * β)) * (A * β * n - α))
        MeasureTheory.volume n₀ s :=
      (continuous_const.add (continuous_const.mul
        ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable _ _
    have hint2 : ∫ n in n₀..s, logTaxMax A α β n = F_tax s - F_tax n₀ := by
      rw [intervalIntegral.integral_congr hcongr2]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun n _ ↦ ?_) hi2
      have hd1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) n := by
        simpa using (hasDerivAt_id' n).const_mul (-α)
      have hd2 : HasDerivAt (fun x : ℝ ↦ A * β * x - α) (A * β) n := by
        simpa using ((hasDerivAt_id' n).const_mul (A * β)).sub_const α
      have hd3 : HasDerivAt (fun x : ℝ ↦ (A * β * x - α) ^ 2)
          (2 * (A * β * n - α) * (A * β)) n := by convert hd2.pow 2 using 1; ring
      have hval : -α + (1 - β) / (2 * A * (A + 1) * β ^ 2) * (2 * (A * β * n - α) * (A * β)) =
          -α + (1 - β) / ((A + 1) * β) * (A * β * n - α) := by
        congr 1; field_simp [hA.ne', hA1.ne', hβ0.ne']
      rw [← hval]; exact hd1.fun_add (hd3.const_mul _)
    have hint_tot : ∫ n in (0 : ℝ)..s, logTaxMax A α β n =
        -α * s + ((1 - β) / (2 * A * (A + 1) * β ^ 2)) * (A * β * s - α) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_const (c := -α)).congr
          (fun n hn ↦ (hcongr1 (Set.uIoc_subset_uIcc hn)).symm))
        (hi2.congr (fun n hn ↦ (hcongr2 (Set.uIoc_subset_uIcc hn)).symm)),
        intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_const,
        smul_eq_mul, hint2]
      have hFn₀ : F_tax n₀ = -α * n₀ := by
        simp only [F_tax, n₀]
        have hzero : A * β * (α / (A * β)) - α = 0 := by field_simp [hA.ne', hβ0.ne']; ring
        rw [hzero]; ring
      rw [hFn₀]; simp only [F_tax]; ring
    rw [hint_tot]; set σ := α / (β * s); have hβs : 0 < β * s := mul_pos hβ0 hs
    have hα_eq_σ : α = β * s * σ := by simp only [σ]; field_simp [hβs.ne']
    have hσ_lt : σ < A := by have := (div_lt_iff₀ hAB).mp hs_le; rw [div_lt_iff₀ hβs]; linarith
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    have hrew : (1 / s) * (-α * s + ((1 - β) / (2 * A * (A + 1) * β ^ 2)) *
        (A * β * s - α) ^ 2) =
        s / (2 * A * (A + 1)) * ((1 - β) * (A - σ) ^ 2 - 2 * A * (A + 1) * β * σ) := by
      rw [hα_eq_σ]; field_simp [hs.ne', hA.ne', hA1.ne', hβ0.ne']; ring
    rw [hrew, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]; constructor
    · intro hquad; have hquad0 := logBudgetRatio_quad hA hβ0 hβ1; set σ₀ := logBudgetRatio A β
      have hσ₀_lt : σ₀ < A := (logBudgetRatio_mem_Ioo hA hβ0 hβ1).2
      have hprod : (σ - σ₀) * ((1 - β) * (σ + σ₀ - 2 * A) - 2 * A * (A + 1) * β) = 0 := by
        linear_combination hquad - hquad0
      rcases mul_eq_zero.mp hprod with h1 | h2
      · rw [hα_eq_σ, logBalancedAlpha, sub_eq_zero.mp h1]
      · exfalso; have : (1 - β) * (σ + σ₀ - 2 * A) - 2 * A * (A + 1) * β < 0 := by nlinarith
        linarith
    · intro hα_bal; have hσ_eq : σ = logBudgetRatio A β := by
        rw [hα_bal, logBalancedAlpha] at hα_eq_σ; exact mul_left_cancel₀ hβs.ne' hα_eq_σ.symm
      rw [hσ_eq]; exact logBudgetRatio_quad hA hβ0 hβ1

/-- Reduced integrand `k(A) + (A + 1) * log (1 + t) - log t` on `[1 / A, 1 / σ]`. -/
noncomputable def logIntegrand (A t : ℝ) : ℝ :=
  kConst A + (A + 1) * Real.log (1 + t) - Real.log t

/-- Auxiliary integral function `F₁(A, σ)` in `\eqref{common form}` (line 628). -/
noncomputable def logF₁ (A σ : ℝ) : ℝ := σ * ∫ t in (1 / A)..(1 / σ), logIntegrand A t

/-- Auxiliary standard-deviation function `F₂(A, σ)` in `\eqref{common form}` (line 629). -/
noncomputable def logF₂ (A σ : ℝ) : ℝ :=
  Real.sqrt (σ * (∫ t in (1 / A)..(1 / σ), (logIntegrand A t) ^ 2) - (logF₁ A σ) ^ 2)

theorem logIntegrand_def (A t : ℝ) :
    logIntegrand A t = kConst A + (A + 1) * Real.log (1 + t) - Real.log t := rfl
theorem logF₁_def (A σ : ℝ) :
    logF₁ A σ = σ * ∫ t in (1 / A)..(1 / σ), logIntegrand A t := rfl
theorem logF₂_def (A σ : ℝ) : logF₂ A σ =
    Real.sqrt (σ * (∫ t in (1 / A)..(1 / σ), (logIntegrand A t) ^ 2) - (logF₁ A σ) ^ 2) := rfl

private lemma continuousOn_logIntegrand {A a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (logIntegrand A) (Set.uIcc a b) := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := fun t ht ↦
    (Set.mem_uIcc.mp ht).elim (fun h ↦ ha.trans_le h.1) (fun h ↦ hb.trans_le h.1)
  exact ContinuousOn.sub (ContinuousOn.add continuousOn_const
    (ContinuousOn.mul continuousOn_const (ContinuousOn.log (continuousOn_const.add
      continuousOn_id) (fun t ht ↦ by linarith [hpos t ht]))))
    (ContinuousOn.log continuousOn_id (fun t ht ↦ (hpos t ht).ne'))

/-- Closed-form evaluation of `logF₁ A σ` via the Fundamental Theorem of Calculus. -/
theorem logF₁_eq {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) : logF₁ A σ =
    (1 + σ) * kConst A + (A + 1) * (1 + σ) * Real.log (1 + 1 / σ) +
      Real.log σ - A + σ + σ * Real.log A := by
  let H₁ : ℝ → ℝ := fun t ↦
    kConst A * t + (A + 1) * ((1 + t) * Real.log (1 + t) - t) - (t * Real.log t - t)
  have hint : ∫ t in (1 / A)..(1 / σ), logIntegrand A t = H₁ (1 / σ) - H₁ (1 / A) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      (continuousOn_logIntegrand (one_div_pos.mpr hA) (one_div_pos.mpr hσ)).intervalIntegrable
    have ht_pos : 0 < t := (Set.mem_uIcc.mp ht).elim
      (fun h ↦ (one_div_pos.mpr hA).trans_le h.1) (fun h ↦ (one_div_pos.mpr hσ).trans_le h.1)
    have h1t_pos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ kConst A * x) (kConst A) t := by
      simpa using (hasDerivAt_id' t).const_mul (kConst A)
    have hd1t : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
    have hd_prod1 : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x)
        (Real.log (1 + t)) t := by
      convert (hd1t.fun_mul (hd1t.log h1t_pos.ne')).fun_sub (hasDerivAt_id' t) using 1
      field_simp [h1t_pos.ne']; ring
    have hd_prod2 : HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (Real.log t) t := by
      convert ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht_pos.ne')).fun_sub
        (hasDerivAt_id' t) using 1; field_simp [ht_pos.ne']; ring
    exact (hd1.fun_add (hd_prod1.const_mul (A + 1))).fun_sub hd_prod2
  have hA1 : 0 < A + 1 := by linarith
  have hH_A : H₁ (1 / A) = -kConst A - Real.log A - 1 := by
    have h1 : 1 + 1 / A = (A + 1) / A := by field_simp [hA.ne']
    simp only [H₁, h1, Real.log_div hA1.ne' hA.ne', kConst]; rw [one_div, Real.log_inv]
    field_simp [hA.ne']; ring
  have hH_σ : H₁ (1 / σ) =
      kConst A / σ + (A + 1) * ((1 + 1 / σ) * Real.log (1 + 1 / σ) - 1 / σ) +
      (Real.log σ / σ + 1 / σ) := by simp only [H₁]; rw [one_div, Real.log_inv]; ring
  rw [logF₁, hint, hH_σ, hH_A]
  have h1σ : 1 + 1 / σ = (σ + 1) / σ := by field_simp [hσ.ne']
  rw [h1σ, Real.log_div (by positivity) hσ.ne']; field_simp [hσ.ne']; ring

/-- Budget-balanced expected-utility shift `G₁(A, β) = F₁(A, σ(A, β))` (`\eqref{common form 2}`). -/
noncomputable def logG₁ (A β : ℝ) : ℝ := logF₁ A (logBudgetRatio A β)

/-- Budget-balanced utility standard deviation `G₂(A, β)` (`\eqref{common form 2}`). -/
noncomputable def logG₂ (A β : ℝ) : ℝ :=
  if β ≤ 0 then 0 else if 1 ≤ β then A else logF₂ A (logBudgetRatio A β)

theorem logG₁_def (A β : ℝ) : logG₁ A β = logF₁ A (logBudgetRatio A β) := rfl
theorem logG₂_def (A β : ℝ) : logG₂ A β =
    if β ≤ 0 then 0 else if 1 ≤ β then A else logF₂ A (logBudgetRatio A β) := rfl

private lemma logUtilityMax_eq_on_Icc_threshold {A α β : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hβ : 0 < β) :
    Set.EqOn (logUtilityMax A α β) (fun _ ↦ A * Real.log α) (Set.uIcc 0 (α / (A * β))) := by
  intro n hn; rw [Set.uIcc_of_le (div_pos hα (mul_pos hA hβ)).le] at hn; simp only [logUtilityMax]
  split_ifs with h
  · have heq : n = α / (A * β) := le_antisymm hn.2 h; have hA1 : 0 < A + 1 := by linarith
    have h1 : 1 + n / (α / β) = (A + 1) / A := by
      simp only [heq]; field_simp [hA.ne', hβ.ne', hα.ne']
    have h2 : (α / β + n) / n = A + 1 := by simp only [heq]; field_simp [hA.ne', hβ.ne', hα.ne']
    rw [h1, h2, Real.log_div hA1.ne' hA.ne', kConst]; ring
  · simp

private lemma logUtilityMax_eq_on_Icc_above {A β s : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) : Set.EqOn (logUtilityMax A (logBalancedAlpha A β s) β)
      (fun n ↦ A * Real.log (logBalancedAlpha A β s) +
        logIntegrand A ((logBudgetRatio A β * s)⁻¹ * n))
      (Set.uIcc (logBalancedAlpha A β s / (A * β)) s) := by
  set σ := logBudgetRatio A β; set α := logBalancedAlpha A β s
  have hσ_mem := logBudgetRatio_mem_Ioo hA hβ0 hβ1; have hσ_pos : 0 < σ := hσ_mem.1
  have hσ_ne : logBudgetRatio A β ≠ 0 := hσ_pos.ne'; have hσ_lt : σ < A := hσ_mem.2
  have hα_pos : 0 < α := mul_pos (mul_pos hβ0 hs) hσ_pos; have hAB : 0 < A * β := mul_pos hA hβ0
  have hn₀_lt_s : α / (A * β) < s := by
    rw [div_lt_iff₀ hAB]; simp only [α, logBalancedAlpha]; nlinarith [mul_pos hβ0 hs]
  intro n hn; rw [Set.uIcc_of_le hn₀_lt_s.le] at hn
  have hn_pos : 0 < n := (div_pos hα_pos hAB).trans_le hn.1
  have ht_pos : 0 < (σ * s)⁻¹ * n := mul_pos (inv_pos.mpr (mul_pos hσ_pos hs)) hn_pos
  simp only [logUtilityMax, ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hn.1)), logIntegrand]
  have h1 : 1 + n / (α / β) = 1 + (σ * s)⁻¹ * n := by
    dsimp only [α, σ, logBalancedAlpha]; field_simp [hβ0.ne', hσ_ne, hs.ne']
  have h2 : (α / β + n) / n = (1 + (σ * s)⁻¹ * n) / ((σ * s)⁻¹ * n) := by
    dsimp only [α, σ, logBalancedAlpha]; field_simp [hβ0.ne', hσ_ne, hs.ne', hn_pos.ne']
  rw [h1, h2, Real.log_div (by positivity) ht_pos.ne']; ring

private lemma integral_logIntegrand_scaled {A β s : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) (k : ℕ) :
    IntervalIntegrable (fun n ↦ (logIntegrand A ((logBudgetRatio A β * s)⁻¹ * n)) ^ k)
        MeasureTheory.volume (logBalancedAlpha A β s / (A * β)) s ∧
      (∫ n in (logBalancedAlpha A β s / (A * β))..s,
        (logIntegrand A ((logBudgetRatio A β * s)⁻¹ * n)) ^ k) =
      (logBudgetRatio A β * s) * ∫ t in (1 / A)..(1 / logBudgetRatio A β),
        (logIntegrand A t) ^ k := by
  set σ := logBudgetRatio A β; have hσ_pos : 0 < σ := (logBudgetRatio_mem_Ioo hA hβ0 hβ1).1
  have hσs_pos : 0 < σ * s := mul_pos hσ_pos hs
  have ha_eq : (σ * s)⁻¹ * (logBalancedAlpha A β s / (A * β)) = 1 / A := by
    dsimp only [σ, logBalancedAlpha]; simp only [div_eq_mul_inv, mul_inv]
    field_simp [hA.ne', hβ0.ne', hσ_pos.ne', hs.ne']; exact div_self hσ_pos.ne'
  have hb_eq : (σ * s)⁻¹ * s = 1 / σ := by dsimp only [σ]; field_simp [hσ_pos.ne', hs.ne']
  have hi0 : IntervalIntegrable (fun t ↦ (logIntegrand A t) ^ k) MeasureTheory.volume
      ((σ * s)⁻¹ * (logBalancedAlpha A β s / (A * β))) ((σ * s)⁻¹ * s) := by
    rw [ha_eq, hb_eq]; exact ((continuousOn_logIntegrand (A := A) (one_div_pos.mpr hA)
      (one_div_pos.mpr hσ_pos)).pow k).intervalIntegrable
  refine ⟨?_, ?_⟩
  · have htmp := hi0.comp_mul_left (c := (σ * s)⁻¹)
    rwa [mul_div_cancel_left₀ _ (inv_ne_zero hσs_pos.ne'),
      mul_div_cancel_left₀ _ (inv_ne_zero hσs_pos.ne')] at htmp
  · have hsub := intervalIntegral.integral_comp_mul_left (f := fun t ↦ (logIntegrand A t) ^ k)
      (a := logBalancedAlpha A β s / (A * β)) (b := s) (inv_ne_zero hσs_pos.ne')
    rwa [ha_eq, hb_eq, inv_inv] at hsub

private lemma integral_piecewise_threshold {a b c : ℝ} {f g : ℝ → ℝ}
    (h1 : Set.EqOn f (fun _ ↦ c) (Set.uIcc 0 a)) (h2 : Set.EqOn f g (Set.uIcc a b))
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    ∫ n in (0 : ℝ)..b, f n = a * c + ∫ n in a..b, g n := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const.congr (fun n hn ↦ (h1 (Set.uIoc_subset_uIcc hn)).symm))
    (hg.congr (fun n hn ↦ (h2 (Set.uIoc_subset_uIcc hn)).symm)),
    intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Expected optimal logarithmic utility under `N ~ Uniform[0, s]` and balanced budget
(`\eqref{common form 2}`, line 643). -/
theorem logUniformExpectedUtility_eq {A β s : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) : (1 / s) * ∫ n in (0 : ℝ)..s, logUtilityMax A (logBalancedAlpha A β s) β n =
      A * Real.log (logBalancedAlpha A β s) + logG₁ A β := by
  set σ := logBudgetRatio A β; set α := logBalancedAlpha A β s
  have hα_pos : 0 < α := mul_pos (mul_pos hβ0 hs) (logBudgetRatio_mem_Ioo hA hβ0 hβ1).1
  obtain ⟨hi_g1, hint_g1⟩ := integral_logIntegrand_scaled hA hβ0 hβ1 hs 1
  simp only [pow_one] at hi_g1 hint_g1
  rw [integral_piecewise_threshold (logUtilityMax_eq_on_Icc_threshold hA hα_pos hβ0)
    (logUtilityMax_eq_on_Icc_above hA hβ0 hβ1 hs) (intervalIntegrable_const.add hi_g1),
    intervalIntegral.integral_add intervalIntegrable_const hi_g1,
    intervalIntegral.integral_const, smul_eq_mul, hint_g1]
  dsimp only [α, σ, logG₁, logF₁]; field_simp [hs.ne', hA.ne', hβ0.ne']; ring

/-- Standard deviation of optimal logarithmic utility under `N ~ Uniform[0, s]` and balanced
budget (`\eqref{common form 2}`, line 644), showing independence of `s`. -/
theorem logUniformStd_eq {A β s : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) :
    Real.sqrt ((1 / s) * (∫ n in (0 : ℝ)..s, (logUtilityMax A (logBalancedAlpha A β s) β n) ^ 2) -
      ((1 / s) * ∫ n in (0 : ℝ)..s, logUtilityMax A (logBalancedAlpha A β s) β n) ^ 2) =
      logG₂ A β := by
  set σ := logBudgetRatio A β; set α := logBalancedAlpha A β s
  have hα_pos : 0 < α := mul_pos (mul_pos hβ0 hs) (logBudgetRatio_mem_Ioo hA hβ0 hβ1).1
  rw [logUniformExpectedUtility_eq hA hβ0 hβ1 hs]
  change Real.sqrt ((1 / s) * (∫ n in (0 : ℝ)..s, (logUtilityMax A α β n) ^ 2) -
    (A * Real.log α + logG₁ A β) ^ 2) = logG₂ A β
  obtain ⟨hi_g1, hint_g1⟩ := integral_logIntegrand_scaled hA hβ0 hβ1 hs 1
  simp only [pow_one] at hi_g1 hint_g1
  obtain ⟨hi_g2, hint_g2⟩ := integral_logIntegrand_scaled hA hβ0 hβ1 hs 2
  rw [integral_piecewise_threshold
      (fun n hn ↦ by rw [logUtilityMax_eq_on_Icc_threshold hA hα_pos hβ0 hn])
      (fun n hn ↦ by dsimp only [α]; rw [logUtilityMax_eq_on_Icc_above hA hβ0 hβ1 hs hn]; ring)
      (((intervalIntegrable_const (c := (A * Real.log α) ^ 2)).add
        (hi_g1.const_mul (2 * (A * Real.log α)))).add hi_g2),
    intervalIntegral.integral_add
      ((intervalIntegrable_const (c := (A * Real.log α) ^ 2)).add
        (hi_g1.const_mul (2 * (A * Real.log α)))) hi_g2,
    intervalIntegral.integral_add (intervalIntegrable_const (c := (A * Real.log α) ^ 2))
      (hi_g1.const_mul (2 * (A * Real.log α))),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    hint_g1, hint_g2, logG₂, ite_eq_right_iff.mpr (fun h' ↦ False.elim (not_le.mpr hβ0 h')),
    ite_eq_right_iff.mpr (fun h' ↦ False.elim (not_le.mpr hβ1 h')), logF₂]
  congr 1; simp only [α, logG₁, logF₁, logBalancedAlpha]; field_simp [hs.ne', hA.ne', hβ0.ne']; ring

/-! ### Analytic Existence and Uniqueness of the Optimal Tax Rate -/

/-- Budget-balanced expected optimal logarithmic utility `U(A, β, s)` as a function of the
marginal tax-retention rate `β ∈ (0, 1)`. -/
noncomputable def logExpectedUtilityCurve (A s β : ℝ) : ℝ :=
  A * Real.log (logBalancedAlpha A β s) + logG₁ A β

theorem logExpectedUtilityCurve_def (A s β : ℝ) :
    logExpectedUtilityCurve A s β = A * Real.log (logBalancedAlpha A β s) + logG₁ A β := rfl

private noncomputable def logSigmaOfZ (A z : ℝ) : ℝ := A / (1 + (A + 1) * z)
/-- Rational reparameterization `β(A, z)` of retention rate in `z = (A - σ) / ((A + 1) * σ)`. -/
noncomputable def logBetaOfZ (A z : ℝ) : ℝ :=
  (A + 1) * z ^ 2 / (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2)
theorem logBetaOfZ_def (A z : ℝ) : logBetaOfZ A z =
    (A + 1) * z ^ 2 / (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) := rfl

/-- Inverse reparameterization `z(A, β) = (A - σ(A, β)) / ((A + 1) * σ(A, β))`. -/
noncomputable def logZOfBeta (A β : ℝ) : ℝ :=
  (A - logBudgetRatio A β) / ((A + 1) * logBudgetRatio A β)

/-- For `A > 0` and `z > 0`, `logBetaOfZ A z` lies in `(0, 1)`. -/
theorem logBetaOfZ_mem_Ioo {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    logBetaOfZ A z ∈ Set.Ioo 0 1 := by
  have hden : 0 < 2 + 2 * (A + 1) * z + (A + 1) * z ^ 2 := by positivity
  rw [logBetaOfZ]; exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by nlinarith)⟩

private lemma logBudgetRatio_logBetaOfZ {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    logBudgetRatio A (logBetaOfZ A z) = logSigmaOfZ A z := by
  have hβ := logBetaOfZ_mem_Ioo hA hz; have hquad1 := logBudgetRatio_quad hA hβ.1 hβ.2
  set σ₁ := logBudgetRatio A (logBetaOfZ A z); set σ₂ := logSigmaOfZ A z
  have hσ₁_lt : σ₁ < A := (logBudgetRatio_mem_Ioo hA hβ.1 hβ.2).2
  have hσ₂_lt : σ₂ < A := by
    dsimp only [σ₂, logSigmaOfZ]; rw [div_lt_iff₀ (by positivity)]
    have : 0 < A * ((A + 1) * z) := by positivity
    linarith
  have hquad2 : (1 - logBetaOfZ A z) * (A - σ₂) ^ 2 = 2 * A * (A + 1) * logBetaOfZ A z * σ₂ := by
    dsimp only [σ₂, logBetaOfZ, logSigmaOfZ]
    field_simp [(by positivity : 2 + 2 * (A + 1) * z + (A + 1) * z ^ 2 ≠ 0),
      (by positivity : 1 + (A + 1) * z ≠ 0)]; ring
  have hprod : (σ₁ - σ₂) *
      ((1 - logBetaOfZ A z) * (σ₁ + σ₂ - 2 * A) - 2 * A * (A + 1) * logBetaOfZ A z) = 0 := by
    linear_combination hquad1 - hquad2
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso; have h1β : 0 < 1 - logBetaOfZ A z := sub_pos.mpr hβ.2
    have : 0 < 2 * A * (A + 1) * logBetaOfZ A z := mul_pos (by positivity) hβ.1; nlinarith

/-- `logBetaOfZ A` is a left inverse to `logZOfBeta A` on `(0, 1)`. -/
theorem logBetaOfZ_logZOfBeta {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    logBetaOfZ A (logZOfBeta A β) = β := by
  set σ := logBudgetRatio A β; have hσ := logBudgetRatio_mem_Ioo hA hβ0 hβ1
  have hz_pos : 0 < logZOfBeta A β := div_pos (sub_pos.mpr hσ.2) (mul_pos (by linarith) hσ.1)
  have hσ_eq : logBudgetRatio A (logBetaOfZ A (logZOfBeta A β)) = σ := by
    rw [logBudgetRatio_logBetaOfZ hA hz_pos, logSigmaOfZ, logZOfBeta]
    dsimp only [σ] at hσ ⊢; field_simp [hA.ne', hσ.1.ne']; ring
  have hq1 := logBudgetRatio_quad hA hβ0 hβ1
  set β' := logBetaOfZ A (logZOfBeta A β); have hβ' := logBetaOfZ_mem_Ioo hA hz_pos
  have hq2 := logBudgetRatio_quad hA hβ'.1 hβ'.2; rw [hσ_eq] at hq2
  have hlin : (β' - β) * ((A - σ) ^ 2 + 2 * A * (A + 1) * σ) = 0 := by linear_combination hq1 - hq2
  rcases mul_eq_zero.mp hlin with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hσ0 : 0 < σ := hσ.1
    have hA1 : 0 < A + 1 := by linarith
    have hterm : 0 < 2 * A * (A + 1) * σ := by positivity
    linarith [sq_nonneg (A - σ), hterm]

/-- Expected logarithmic utility curve `U(A, β(A, z), s)` expressed in `z > 0`. -/
noncomputable def logCurveZ (A s z : ℝ) : ℝ :=
  A * Real.log s + 2 * A * Real.log z - A * Real.log (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) -
    (A + 1) * Real.log (1 + (A + 1) * z) +
    (A + 1) * (1 + A / (1 + (A + 1) * z)) * Real.log (1 + z) +
    A / (1 + (A + 1) * z) + A * Real.log (A + 1) + A * Real.log A - A

/-- Reparameterization identity `logExpectedUtilityCurve A s (logBetaOfZ A z) = logCurveZ A s z`. -/
theorem logExpectedUtilityCurve_logBetaOfZ {A s z : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hz : 0 < z) : logExpectedUtilityCurve A s (logBetaOfZ A z) = logCurveZ A s z := by
  rw [logExpectedUtilityCurve, logBalancedAlpha, logG₁, logBudgetRatio_logBetaOfZ hA hz,
    logBetaOfZ, logSigmaOfZ, logF₁_eq hA (div_pos hA (by positivity)), logCurveZ]
  have hD : 0 < 2 + 2 * (A + 1) * z + (A + 1) * z ^ 2 := by positivity
  have h1z : 0 < 1 + (A + 1) * z := by positivity
  have hA1 : 0 < A + 1 := add_pos hA zero_lt_one
  have h1σ : 1 + 1 / (A / (1 + (A + 1) * z)) = (A + 1) * (1 + z) / A := by
    field_simp [hA.ne', h1z.ne']; ring
  have hlogβ : Real.log ((A + 1) * z ^ 2 / (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2)) =
      Real.log (A + 1) + 2 * Real.log z - Real.log (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) := by
    rw [Real.log_div (by positivity) hD.ne', Real.log_mul hA1.ne' (pow_ne_zero 2 hz.ne'),
      Real.log_pow]; ring
  rw [h1σ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hs.ne',
    hlogβ, Real.log_div hA.ne' h1z.ne',
    Real.log_div (mul_ne_zero hA1.ne' (by positivity)) hA.ne',
    Real.log_mul hA1.ne' (by positivity), kConst]; field_simp [h1z.ne']; ring

/-- Reduced logarithmic score function whose unique positive zero characterizes `β_max`. -/
noncomputable def logScoreZ (A z : ℝ) : ℝ :=
  1 + (A + 1) * Real.log (1 + z) - (2 + 2 / ((A + 1) * z) +
    2 * (1 + A * z) * (1 + (A + 1) * z) / (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2))

theorem logScoreZ_def (A z : ℝ) : logScoreZ A z =
    1 + (A + 1) * Real.log (1 + z) - (2 + 2 / ((A + 1) * z) +
      2 * (1 + A * z) * (1 + (A + 1) * z) / (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2)) := rfl

private lemma hasDerivAt_linear (a b z : ℝ) : HasDerivAt (fun x : ℝ ↦ a + b * x) b z := by
  simpa using ((hasDerivAt_id' z).const_mul b).const_add a

private lemma hasDerivAt_quad (a b c z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a + b * x + c * x ^ 2) (b + 2 * c * z) z := by
  have hsq : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (2 * c * z) z := by
    convert ((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).const_mul c using 1
    · ext x; simp [sq]
    · ring
  exact (hasDerivAt_linear a b z).fun_add hsq

/-- Derivative of `logCurveZ A s` at `z > 0` in terms of `logScoreZ A z`. -/
theorem hasDerivAt_logCurveZ {A s z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    HasDerivAt (logCurveZ A s) (-(A * (A + 1) / (1 + (A + 1) * z) ^ 2) * logScoreZ A z) z := by
  have hA1 : 0 < A + 1 := add_pos hA zero_lt_one; have h1z : 0 < 1 + (A + 1) * z := by positivity
  have hD : 0 < 2 + 2 * (A + 1) * z + (A + 1) * z ^ 2 := by positivity
  have h1zp : 0 < 1 + z := add_pos zero_lt_one hz
  have hd1z : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z := by simpa using (hasDerivAt_id' z).const_add 1
  have hd_inv1z : HasDerivAt (fun x : ℝ ↦ A / (1 + (A + 1) * x))
      (-A * (A + 1) / (1 + (A + 1) * z) ^ 2) z := by
    simp only [div_eq_mul_inv]
    convert ((hasDerivAt_linear 1 (A + 1) z).inv h1z.ne').const_mul A using 1; ring
  have hd_log1 : HasDerivAt (fun x : ℝ ↦ 2 * A * Real.log x) (2 * A / z) z := by
    convert (Real.hasDerivAt_log hz.ne').const_mul (2 * A) using 1; ring
  have hd_prod : HasDerivAt
      (fun x : ℝ ↦ (A + 1) * (1 + A / (1 + (A + 1) * x)) * Real.log (1 + x))
      ((A + 1) * (-A * (A + 1) / (1 + (A + 1) * z) ^ 2) * Real.log (1 + z) +
        (A + 1) * (1 + A / (1 + (A + 1) * z)) * (1 / (1 + z))) z :=
    ((hd_inv1z.const_add 1).const_mul (A + 1)).fun_mul (hd1z.log h1zp.ne')
  convert (((((((hasDerivAt_const z (A * Real.log s)).fun_add hd_log1).fun_sub
    (((hasDerivAt_quad 2 (2 * (A + 1)) (A + 1) z).log hD.ne').const_mul A)).fun_sub
    (((hasDerivAt_linear 1 (A + 1) z).log h1z.ne').const_mul (A + 1))).fun_add hd_prod).fun_add
    hd_inv1z).fun_add (hasDerivAt_const z (A * Real.log (A + 1) + A * Real.log A - A))) using 1
  · ext x; dsimp only [logCurveZ]; ring
  · simp only [logScoreZ]; field_simp [hz.ne', hA1.ne', h1z.ne', hD.ne', h1zp.ne']; ring

private noncomputable def logScoreZDeriv (A z : ℝ) : ℝ :=
  (A + 1) / (1 + z) - (-2 / ((A + 1) * z ^ 2) +
    (2 * (2 * A + 1 + 2 * A * (A + 1) * z) * (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) -
      2 * (1 + A * z) * (1 + (A + 1) * z) * (2 * (A + 1) * (1 + z))) /
      (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) ^ 2)

private lemma hasDerivAt_logScoreZ {A z : ℝ} (hA : 0 < A) (hz : 0 < z) :
    HasDerivAt (logScoreZ A) (logScoreZDeriv A z) z := by
  have hA1 : 0 < A + 1 := add_pos hA zero_lt_one; have h1zp : 0 < 1 + z := add_pos zero_lt_one hz
  have hD : 0 < 2 + 2 * (A + 1) * z + (A + 1) * z ^ 2 := by positivity
  have hd1z : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z := by simpa using (hasDerivAt_id' z).const_add 1
  have hd_log : HasDerivAt (fun x : ℝ ↦ 1 + (A + 1) * Real.log (1 + x)) ((A + 1) / (1 + z)) z := by
    convert ((hd1z.log h1zp.ne').const_mul (A + 1)).const_add 1 using 1; ring
  have hd_inv : HasDerivAt (fun x : ℝ ↦ 2 + 2 / ((A + 1) * x)) (-2 / ((A + 1) * z ^ 2)) z := by
    convert (((hasDerivAt_const z (2 : ℝ)).fun_div ((hasDerivAt_id' z).const_mul (A + 1))
      (mul_ne_zero hA1.ne' hz.ne')).const_add 2) using 1; field_simp [hA1.ne', hz.ne']; ring
  have hd_num : HasDerivAt (fun x : ℝ ↦ 2 * (1 + A * x) * (1 + (A + 1) * x))
      (2 * (2 * A + 1 + 2 * A * (A + 1) * z)) z := by
    convert ((hasDerivAt_linear 1 A z).const_mul 2).fun_mul (hasDerivAt_linear 1 (A + 1) z)
      using 1; ring
  have hd_den : HasDerivAt (fun x : ℝ ↦ 2 + 2 * (A + 1) * x + (A + 1) * x ^ 2)
      (2 * (A + 1) * (1 + z)) z := by
    convert hasDerivAt_quad 2 (2 * (A + 1)) (A + 1) z using 1; ring
  exact hd_log.fun_sub (hd_inv.fun_add (hd_num.fun_div hd_den hD.ne'))

/-- For `A > 0`, `logScoreZ A` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_logScoreZ {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (logScoreZ A) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun z hz ↦ (hasDerivAt_logScoreZ hA hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ by rw [interior_Ioi] at hz; exact (hasDerivAt_logScoreZ hA hz).hasDerivWithinAt) ?_
  intro z hz; rw [interior_Ioi] at hz; have hz' : 0 < z := hz
  have hA1 : 0 < A + 1 := add_pos hA zero_lt_one; have h1zp : 0 < 1 + z := add_pos zero_lt_one hz'
  have hD : 0 < 2 + 2 * (A + 1) * z + (A + 1) * z ^ 2 := by positivity
  have hquot : (2 * (2 * A + 1 + 2 * A * (A + 1) * z) * (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) -
      2 * (1 + A * z) * (1 + (A + 1) * z) * (2 * (A + 1) * (1 + z))) /
      (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) ^ 2 < (A + 1) / (1 + z) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hD) h1zp]
    have hid : (A + 1) * (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) ^ 2 -
        (2 * (2 * A + 1 + 2 * A * (A + 1) * z) * (2 + 2 * (A + 1) * z + (A + 1) * z ^ 2) -
          2 * (1 + A * z) * (1 + (A + 1) * z) * (2 * (A + 1) * (1 + z))) * (1 + z) =
        4 + (8 * A + 12) * z + 2 * (A + 1) * (2 * A + 7) * z ^ 2 +
          2 * (A + 1) * (4 * A + 3) * z ^ 3 + (A + 1) ^ 3 * z ^ 4 := by ring
    have : 0 < 4 + (8 * A + 12) * z + 2 * (A + 1) * (2 * A + 7) * z ^ 2 +
        2 * (A + 1) * (4 * A + 3) * z ^ 3 + (A + 1) ^ 3 * z ^ 4 := by positivity
    linarith
  have hinv_neg : -2 / ((A + 1) * z ^ 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  dsimp only [logScoreZDeriv]; linarith

private lemma exists_unique_zero_logScoreZ {A : ℝ} (hA : 0 < A) :
    ∃ z₀ ∈ Set.Ioi (0 : ℝ), logScoreZ A z₀ = 0 ∧
      (∀ z ∈ Set.Ioo 0 z₀, logScoreZ A z < 0) ∧ (∀ z ∈ Set.Ioi z₀, 0 < logScoreZ A z) := by
  have hA1 : 0 < A + 1 := add_pos hA zero_lt_one
  set z₁ := 1 / (2 * (A + 1)); have hz₁ : 0 < z₁ := by positivity
  have hneg₁ : logScoreZ A z₁ < 0 := by
    have hlog_le : Real.log (1 + z₁) ≤ z₁ := by
      have := Real.log_le_sub_one_of_pos (add_pos zero_lt_one hz₁); linarith
    have hq_nonneg : 0 ≤ 2 * (1 + A * z₁) * (1 + (A + 1) * z₁) /
        (2 + 2 * (A + 1) * z₁ + (A + 1) * z₁ ^ 2) := by positivity
    have h2z : 2 / ((A + 1) * z₁) = 4 := by dsimp only [z₁]; field_simp [hA1.ne']; norm_num
    have hlin : (A + 1) * z₁ = 1 / 2 := by dsimp only [z₁]; field_simp [hA1.ne']
    simp only [logScoreZ, h2z]; nlinarith
  set z₂ := Real.exp ((2 * A + 5) / (A + 1)); have hz₂ : 0 < z₂ := Real.exp_pos _
  have hz₁₂ : z₁ < z₂ := by
    have h1 : z₁ ≤ 1 / 2 := by
      dsimp only [z₁]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have h2 : (1 : ℝ) ≤ z₂ := Real.one_le_exp (by positivity); linarith
  have hpos₂ : 0 < logScoreZ A z₂ := by
    have hlog_ge : (2 * A + 5) / (A + 1) < Real.log (1 + z₂) := by
      rw [← Real.log_exp ((2 * A + 5) / (A + 1))]; exact Real.log_lt_log hz₂ (by linarith)
    have hq_le : 2 * (1 + A * z₂) * (1 + (A + 1) * z₂) /
        (2 + 2 * (A + 1) * z₂ + (A + 1) * z₂ ^ 2) ≤ 2 * A + 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 < (4 * A + 2) + (4 * A ^ 2 + 4 * A + 2) * z₂ + 2 * (A + 1) * z₂ ^ 2 := by positivity
      linarith
    have hinv_le : 2 / ((A + 1) * z₂) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; have : (1 : ℝ) ≤ z₂ := Real.one_le_exp (by positivity)
      nlinarith
    have hmul : 2 * A + 5 < (A + 1) * Real.log (1 + z₂) := by
      have := (div_lt_iff₀ hA1).mp hlog_ge; linarith
    simp only [logScoreZ]; linarith
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Ioo hz₁₂.le
    (fun x hx ↦ (hasDerivAt_logScoreZ hA (hz₁.trans_le hx.1)).continuousAt.continuousWithinAt)
    ⟨hneg₁, hpos₂⟩
  have hz₀_pos : 0 < z₀ := hz₁.trans hz₀_mem.1; have hmono := strictMonoOn_logScoreZ hA
  exact ⟨z₀, hz₀_pos, hz₀_eq, fun z hz ↦ hz₀_eq ▸ hmono hz.1 hz₀_pos hz.2,
    fun z hz ↦ hz₀_eq ▸ hmono hz₀_pos (hz₀_pos.trans hz) hz⟩

/-- Existence and uniqueness of the global maximizer of expected optimal logarithmic utility
`β ↦ A * log (logBalancedAlpha A β s) + logG₁ A β` on `Set.Ioo 0 1` (line 663). -/
theorem exists_unique_isMaxOn_logExpectedUtilityCurve {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    ∃! β, β ∈ Set.Ioo 0 1 ∧ IsMaxOn (logExpectedUtilityCurve A s) (Set.Ioo 0 1) β := by
  obtain ⟨z₀, hz₀_pos, _, hneg, hpos⟩ := exists_unique_zero_logScoreZ hA
  have hcontZ : ContinuousOn (logCurveZ A s) (Set.Ioi 0) :=
    fun z hz ↦ (hasDerivAt_logCurveZ hA hz).continuousAt.continuousWithinAt
  have hinc : StrictMonoOn (logCurveZ A s) (Set.Ioc 0 z₀) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 z₀) (hcontZ.mono Set.Ioc_subset_Ioi_self)
      (fun z hz ↦ by rw [interior_Ioc] at hz; exact (hasDerivAt_logCurveZ hA hz.1).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [interior_Ioc] at hz; have hz1 : 0 < z := hz.1; have hsc := hneg z hz
        have hfac : 0 < A * (A + 1) / (1 + (A + 1) * z) ^ 2 := by positivity
        nlinarith)
  have hdec : StrictAntiOn (logCurveZ A s) (Set.Ici z₀) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici z₀)
      (hcontZ.mono (Set.Ici_subset_Ioi.mpr hz₀_pos))
      (fun z hz ↦ by rw [interior_Ici] at hz
                     exact (hasDerivAt_logCurveZ hA (hz₀_pos.trans hz)).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [interior_Ici] at hz; have hz1 : 0 < z := hz₀_pos.trans hz; have hsc := hpos z hz
        have hfac : 0 < A * (A + 1) / (1 + (A + 1) * z) ^ 2 := by positivity
        nlinarith)
  set β₀ := logBetaOfZ A z₀; have hβ₀_mem : β₀ ∈ Set.Ioo 0 1 := logBetaOfZ_mem_Ioo hA hz₀_pos
  have hstrict : ∀ β ∈ Set.Ioo 0 1, β ≠ β₀ →
      logExpectedUtilityCurve A s β < logExpectedUtilityCurve A s β₀ := by
    intro β hβ hne; set z := logZOfBeta A β; have hσ := logBudgetRatio_mem_Ioo hA hβ.1 hβ.2
    have hz_pos : 0 < z := div_pos (sub_pos.mpr hσ.2) (mul_pos (by linarith) hσ.1)
    have hzne : z ≠ z₀ := fun hzeq ↦ hne (by
      dsimp only [z] at hzeq; rw [← logBetaOfZ_logZOfBeta hA hβ.1 hβ.2, hzeq])
    rw [← logBetaOfZ_logZOfBeta hA hβ.1 hβ.2, logExpectedUtilityCurve_logBetaOfZ hA hs hz_pos,
      logExpectedUtilityCurve_logBetaOfZ hA hs hz₀_pos]
    rcases lt_or_gt_of_ne hzne with h1 | h2
    · exact hinc ⟨hz_pos, h1.le⟩ ⟨hz₀_pos, le_rfl⟩ h1
    · exact hdec le_rfl h2.le h2
  refine ⟨β₀, ⟨hβ₀_mem, isMaxOn_iff.mpr fun β hβ ↦ ?_⟩, fun β ⟨hβ, hmax⟩ ↦ ?_⟩
  · rcases eq_or_ne β β₀ with rfl | hne
    · exact le_rfl
    · exact (hstrict β hβ hne).le
  · by_contra hne; have := (isMaxOn_iff.mp hmax) β₀ hβ₀_mem; linarith [hstrict β hβ hne]

end Papers.arxiv_2408_14476
