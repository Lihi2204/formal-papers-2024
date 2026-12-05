module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan, Madan Mohan Soren,
   "Weighted Approximation By Max-Product Generalized Exponential Sampling Series",
   arXiv:2409.14884, https://arxiv.org/abs/2409.14884. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Preliminaries for Max-Product Generalized Exponential Sampling Series

This module establishes the foundational definitions, continuity notions, max-product supremum
calculus, and discrete kernel moment estimates for max-product generalized exponential sampling
operators on the multiplicative half-line `(0, ∞)`:

1. **Log-uniform continuity**:
   `IsLogUniformContinuous`, `IsLogUniformContinuousAt`, and `IsLogUniformContinuousOn`, together
   with their characterizations via exponential pullback `s ↦ f (Real.exp s)` and ordinary
   continuity `ContinuousAt`, and algebraic closure properties under addition, scaling, absolute
   value, and bounded multiplication.
2. **Max-product supremum operator**:
   `bigVeeOn Λ T = sSup (T '' Λ)` and `bigVee T = sSup (Set.range T)` over integer index sets,
   finite maximum identification (`bigVeeOn_finite_eq_max'`), monotonicity, subadditivity,
   nonnegative homogeneity, triangle-type bounds (`abs_bigVee_le`), and positive-part restriction
   (`bigVee_eq_bigVee_filter_pos`).
3. **Kernel moment conditions and algebraic moments**:
   boundedness on `(0, ∞)` (`IsBoundedOnIoi`), measurability and boundedness
   (`IsKernelBoundedMeasurable`), discrete absolute moments (`discreteAbsMoment`,
   `KernelMomentFinite`), uniform lower bounds on `[1, e]` (`KernelLowerBound`), and algebraic
   moments (`algebraicMoment`, `KernelAlgMomentConst`).
4. **Kernel moment interpolation, tail decay, and sampling-lattice lower bounds**:
   monotonicity of finite discrete absolute moments over `0 ≤ ν ≤ μ`
   (`kernelMomentFinite_of_le`, `discreteAbsMoment_le_of_le`), uniform `O(w^(-ν))` tail decay of
   truncated max-product suprema (`bigVeeOn_tail_le_div_rpow`, `bigVeeOn_tail_isBigO`), and
   positive kernel lower bounds over both `repairedIndexSet` and all of `ℤ`.

## Main declarations

- `IsBoundedOnIoi`, `isBoundedOnIoi_def`, `isBoundedOnIoi_const`, `IsBoundedOnIoi.add`,
  `IsBoundedOnIoi.const_mul`, `IsBoundedOnIoi.mul`, `IsBoundedOnIoi.bddAbove_abs_image`,
  `IsBoundedOnIoi.bddAbove_abs_range`, `IsBoundedOnIoi.bddAbove_image`,
  `IsBoundedOnIoi.bddAbove_range`: boundedness API on `(0, ∞)`.
- `IsLogUniformContinuous`, `IsLogUniformContinuousAt`, `IsLogUniformContinuousOn`,
  `isLogUniformContinuous_iff_uniformContinuous_comp_exp`,
  `isLogUniformContinuousOn_iff_uniformContinuousOn_comp_exp`,
  `isLogUniformContinuousOn_Icc_iff_continuousOn`,
  `isLogUniformContinuousAt_iff_continuousAt`, `IsLogUniformContinuous.add`,
  `IsLogUniformContinuous.const_smul`, `IsLogUniformContinuous.mul`: log-uniform continuity
  predicates, characterizations, and closure properties.
- `bigVeeOn`, `bigVee`, `bigVeeOn_def`, `bigVee_def`, `bigVee_apply`,
  `bigVee_eq_bigVeeOn_univ`, `bigVeeOn_finite_eq_max'`, `bigVeeOn_finite_eq_sup'`,
  `le_bigVee`, `bigVee_le`, `le_bigVeeOn`, `bigVeeOn_le`, `bigVee_mono`, `bigVeeOn_mono`,
  `bigVee_add_le`, `bigVeeOn_add_le`, `bigVee_const_mul`, `bigVeeOn_const_mul`,
  `abs_bigVee_le`, `abs_bigVeeOn_le`, `abs_bigVee_sub_bigVee_le`,
  `bigVee_eq_bigVee_filter_pos`, `bigVeeOn_eq_bigVeeOn_filter_pos`: max-product supremum API.
- `IsKernelBoundedMeasurable`, `discreteAbsMoment`, `discreteAbsMoment_zero_eq`,
  `KernelMomentFinite`, `kernelMomentFinite_iff_exists_bound`, `KernelLowerBound`,
  `algebraicMoment`, `algebraicMoment_apply`, `abs_algebraicMoment_le_discreteAbsMoment`,
  `KernelAlgMomentConst`: kernel regularity and moment API.
- `kernelMomentFinite_of_le`, `discreteAbsMoment_le_of_le`: moment monotonicity over `0 ≤ ν ≤ μ`.
- `bigVeeOn_tail_le_div_rpow`, `bigVeeOn_tail_le_const_mul_rpow_neg`,
  `bigVeeOn_tail_isBigO`, `bigVeeOn_tail_isBigOWith`: uniform kernel tail decay estimates.
- `repairedIndexSet`, `floor_mul_log_mem_repairedIndexSet`,
  `le_bigVeeOn_repairedIndexSet`, `le_bigVeeOn_repairedIndexSet_abs`,
  `le_bigVee_of_kernelLowerBound`, `le_bigVee_abs_of_kernelLowerBound`: kernel lower bounds over
  sampling index sets.

## Source correspondence

Corresponds to the preliminaries section of Satyaranjan Pradhan and Madan Mohan Soren,
"Weighted Approximation By Max-Product Generalized Exponential Sampling Series"
(`arXiv:2409.14884`):
- Log-uniform continuity and spaces on `(0, ∞)` and compact subintervals:
  `IsLogUniformContinuous`, `IsLogUniformContinuousAt`, `IsLogUniformContinuousOn`, and their
  equivalences and closure properties.
- Max-product supremum notation `⋁`: `bigVeeOn` and `bigVee`, together with finite maximum
  reduction and algebraic inequalities.
- Kernel conditions and moments: `IsKernelBoundedMeasurable`, `discreteAbsMoment`,
  `KernelMomentFinite`, `KernelLowerBound`, `algebraicMoment`, and `KernelAlgMomentConst`.
- Auxiliary kernel estimates: `kernelMomentFinite_of_le` and `discreteAbsMoment_le_of_le` (moment
  monotonicity), `bigVeeOn_tail_le_div_rpow` and `bigVeeOn_tail_isBigO` (tail decay), and
  `le_bigVeeOn_repairedIndexSet` and `le_bigVee_of_kernelLowerBound` (kernel lower bounds).

## Formalization Notes

In the bounded-interval lower bound of `arXiv:2409.14884`, the index set is written with lower
endpoint `⌈w * log a⌉` and upper endpoint `⌊w * log b⌋`. When `w * log a` is non-integer, this
lower endpoint can exclude the witness `k = ⌊w * log x⌋` satisfying `e^(-k) * x^w ∈ [1, e]` (for
instance at `x = a`), and can even render the index set empty when `⌈w * log a⌉ > ⌊w * log b⌋`.
Here `repairedIndexSet a b w` uses `{k : ℤ | ⌊w * Real.log a⌋ ≤ k ∧ k ≤ ⌊w * Real.log b⌋}` so
that `⌊w * Real.log x⌋` always lies in the index set for `x ∈ [a, b]`.
-/

@[expose] public section

namespace Papers.arxiv_2409_14884

open Set Real Filter
open scoped Asymptotics Pointwise

/-! ### Boundedness on `(0, ∞)` -/

/-- A function `f : ℝ → ℝ` is bounded on `(0, ∞)` if there exists `M : ℝ` such that `|f x| ≤ M`
for every `x > 0`. -/
def IsBoundedOnIoi (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x > 0, |f x| ≤ M

/-- Definitional unfolding of `IsBoundedOnIoi`. -/
theorem isBoundedOnIoi_def (f : ℝ → ℝ) :
    IsBoundedOnIoi f ↔ ∃ M : ℝ, ∀ x > 0, |f x| ≤ M :=
  Iff.rfl

/-- Constant functions are bounded on `(0, ∞)`. -/
theorem isBoundedOnIoi_const (c : ℝ) : IsBoundedOnIoi (fun _ ↦ c) :=
  ⟨|c|, fun _ _ ↦ le_rfl⟩

/-- Addition preserves boundedness on `(0, ∞)`. -/
theorem IsBoundedOnIoi.add {f g : ℝ → ℝ} (hf : IsBoundedOnIoi f) (hg : IsBoundedOnIoi g) :
    IsBoundedOnIoi (fun x ↦ f x + g x) := by
  rcases hf with ⟨M₁, hM₁⟩
  rcases hg with ⟨M₂, hM₂⟩
  exact ⟨M₁ + M₂, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx))⟩

/-- Scalar multiplication preserves boundedness on `(0, ∞)`. -/
theorem IsBoundedOnIoi.const_mul {f : ℝ → ℝ} (hf : IsBoundedOnIoi f) (c : ℝ) :
    IsBoundedOnIoi (fun x ↦ c * f x) := by
  rcases hf with ⟨M, hM⟩
  refine ⟨|c| * M, fun x hx ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg c)

/-- Multiplication preserves boundedness on `(0, ∞)`. -/
theorem IsBoundedOnIoi.mul {f g : ℝ → ℝ} (hf : IsBoundedOnIoi f) (hg : IsBoundedOnIoi g) :
    IsBoundedOnIoi (fun x ↦ f x * g x) := by
  rcases hf with ⟨M₁, hM₁⟩
  rcases hg with ⟨M₂, hM₂⟩
  refine ⟨max M₁ 0 * max M₂ 0, fun x hx ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hM₁ x hx).trans (le_max_left _ _)) ((hM₂ x hx).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

/-- A bounded function on `(0, ∞)` has a bounded-above image of absolute values along any
positive-valued index map. -/
theorem IsBoundedOnIoi.bddAbove_abs_image {f : ℝ → ℝ} (hf : IsBoundedOnIoi f)
    {g : ℤ → ℝ} (hg : ∀ k : ℤ, 0 < g k) (Λ : Set ℤ) :
    BddAbove ((fun k ↦ |f (g k)|) '' Λ) := by
  rcases hf with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨k, _, rfl⟩
  exact hM (g k) (hg k)

/-- A bounded function on `(0, ∞)` has a bounded-above range of absolute values along any
positive-valued index map. -/
theorem IsBoundedOnIoi.bddAbove_abs_range {f : ℝ → ℝ} (hf : IsBoundedOnIoi f)
    {g : ℤ → ℝ} (hg : ∀ k : ℤ, 0 < g k) :
    BddAbove (Set.range fun k ↦ |f (g k)|) := by
  simpa using hf.bddAbove_abs_image hg Set.univ

/-- A bounded function on `(0, ∞)` has a bounded-above image along any positive-valued index
map. -/
theorem IsBoundedOnIoi.bddAbove_image {f : ℝ → ℝ} (hf : IsBoundedOnIoi f)
    {g : ℤ → ℝ} (hg : ∀ k : ℤ, 0 < g k) (Λ : Set ℤ) :
    BddAbove ((fun k ↦ f (g k)) '' Λ) := by
  rcases hf with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨k, _, rfl⟩
  exact (le_abs_self _).trans (hM (g k) (hg k))

/-- A bounded function on `(0, ∞)` has a bounded-above range along any positive-valued index
map. -/
theorem IsBoundedOnIoi.bddAbove_range {f : ℝ → ℝ} (hf : IsBoundedOnIoi f)
    {g : ℤ → ℝ} (hg : ∀ k : ℤ, 0 < g k) :
    BddAbove (Set.range fun k ↦ f (g k)) := by
  simpa using hf.bddAbove_image hg Set.univ

/-! ### Log-uniform continuity -/

/-- A function `f : ℝ → ℝ` is log-uniformly continuous on `(0, ∞)` if for every `ε > 0` there
exists `δ > 0` such that `|f x - f y| < ε` whenever `x, y > 0` satisfy `|log x - log y| ≤ δ`. -/
def IsLogUniformContinuous (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x > 0, ∀ y > 0, |Real.log x - Real.log y| ≤ δ → |f x - f y| < ε

/-- Definitional unfolding of `IsLogUniformContinuous`. -/
theorem isLogUniformContinuous_def (f : ℝ → ℝ) :
    IsLogUniformContinuous f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x > 0, ∀ y > 0, |Real.log x - Real.log y| ≤ δ → |f x - f y| < ε :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is log-continuous at `x : ℝ` if for every `ε > 0` there exists `δ > 0`
such that `|f y - f x| < ε` whenever `y > 0` satisfies `|log y - log x| ≤ δ`. -/
def IsLogUniformContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y > 0, |Real.log y - Real.log x| ≤ δ → |f y - f x| < ε

/-- Definitional unfolding of `IsLogUniformContinuousAt`. -/
theorem isLogUniformContinuousAt_def (f : ℝ → ℝ) (x : ℝ) :
    IsLogUniformContinuousAt f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y > 0, |Real.log y - Real.log x| ≤ δ → |f y - f x| < ε :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is log-uniformly continuous on `s : Set ℝ` if for every `ε > 0` there
exists `δ > 0` such that `|f x - f y| < ε` whenever `x, y ∈ s` with `x, y > 0` satisfy
`|log x - log y| ≤ δ`. -/
def IsLogUniformContinuousOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    ∀ x ∈ s, ∀ y ∈ s, 0 < x → 0 < y → |Real.log x - Real.log y| ≤ δ → |f x - f y| < ε

/-- Definitional unfolding of `IsLogUniformContinuousOn`. -/
theorem isLogUniformContinuousOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsLogUniformContinuousOn f s ↔
      ∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ s, ∀ y ∈ s, 0 < x → 0 < y → |Real.log x - Real.log y| ≤ δ → |f x - f y| < ε :=
  Iff.rfl

/-- Global log-uniform continuity is equivalent to log-uniform continuity on `(0, ∞)`. -/
theorem isLogUniformContinuous_iff_isLogUniformContinuousOn_Ioi (f : ℝ → ℝ) :
    IsLogUniformContinuous f ↔ IsLogUniformContinuousOn f (Ioi 0) := by
  constructor
  · intro hf ε hε
    rcases hf ε hε with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x _ y _ hx hy hxy ↦ h x hx y hy hxy⟩
  · intro hf ε hε
    rcases hf ε hε with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx y hy hxy ↦ h x hx y hy hx hy hxy⟩

/-- Global log-uniform continuity implies log-uniform continuity on every subset `s ⊆ ℝ`. -/
theorem IsLogUniformContinuous.isLogUniformContinuousOn {f : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) (s : Set ℝ) : IsLogUniformContinuousOn f s := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun x _ y _ hx hy hxy ↦ h x hx y hy hxy⟩

/-- Antitonicity of `IsLogUniformContinuousOn` in the set argument. -/
theorem IsLogUniformContinuousOn.mono {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : IsLogUniformContinuousOn f t) (hst : s ⊆ t) : IsLogUniformContinuousOn f s := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun x hx y hy ↦ h x (hst hx) y (hst hy)⟩

/-- A function `f : ℝ → ℝ` is log-uniformly continuous if and only if `s ↦ f (Real.exp s)` is
uniformly continuous on `ℝ`. -/
theorem isLogUniformContinuous_iff_uniformContinuous_comp_exp (f : ℝ → ℝ) :
    IsLogUniformContinuous f ↔ UniformContinuous (fun s : ℝ ↦ f (Real.exp s)) := by
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro hf ε hε
    rcases hf ε hε with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun s t hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have hlog : |Real.log (Real.exp s) - Real.log (Real.exp t)| ≤ δ := by
      simpa [Real.log_exp] using hst.le
    exact h (Real.exp s) (Real.exp_pos s) (Real.exp t) (Real.exp_pos t) hlog
  · intro hf ε hε
    rcases hf ε hε with ⟨δ', hδ', h⟩
    refine ⟨δ' / 2, half_pos hδ', fun x hx y hy hxy ↦ ?_⟩
    have hdist : dist (Real.log x) (Real.log y) < δ' := by
      rw [Real.dist_eq]
      exact hxy.trans_lt (half_lt_self hδ')
    simpa [Real.exp_log hx, Real.exp_log hy, Real.dist_eq] using h hdist

/-- `IsLogUniformContinuousOn f s` is equivalent to `UniformContinuousOn` of `u ↦ f (Real.exp u)`
on `Real.exp ⁻¹' s`. -/
theorem isLogUniformContinuousOn_iff_uniformContinuousOn_comp_exp (f : ℝ → ℝ) (s : Set ℝ) :
    IsLogUniformContinuousOn f s ↔
      UniformContinuousOn (fun u : ℝ ↦ f (Real.exp u)) (Real.exp ⁻¹' s) := by
  rw [Metric.uniformContinuousOn_iff]
  constructor
  · intro hf ε hε
    rcases hf ε hε with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun u hu v hv huv ↦ ?_⟩
    rw [Real.dist_eq] at huv ⊢
    have hlog : |Real.log (Real.exp u) - Real.log (Real.exp v)| ≤ δ := by
      simpa [Real.log_exp] using huv.le
    exact h (Real.exp u) hu (Real.exp v) hv (Real.exp_pos u) (Real.exp_pos v) hlog
  · intro hf ε hε
    rcases hf ε hε with ⟨δ', hδ', h⟩
    refine ⟨δ' / 2, half_pos hδ', fun x hx y hy hxp hyp hxy ↦ ?_⟩
    have hx' : Real.log x ∈ Real.exp ⁻¹' s := by simpa [Real.exp_log hxp] using hx
    have hy' : Real.log y ∈ Real.exp ⁻¹' s := by simpa [Real.exp_log hyp] using hy
    have hdist : dist (Real.log x) (Real.log y) < δ' := by
      rw [Real.dist_eq]
      exact hxy.trans_lt (half_lt_self hδ')
    simpa [Real.exp_log hxp, Real.exp_log hyp, Real.dist_eq] using h _ hx' _ hy' hdist

/-- On a compact positive interval `[a, b]` (`0 < a`), `IsLogUniformContinuousOn f [a, b]` is
equivalent to `ContinuousOn f [a, b]`. -/
theorem isLogUniformContinuousOn_Icc_iff_continuousOn {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) :
    IsLogUniformContinuousOn f (Icc a b) ↔ ContinuousOn f (Icc a b) := by
  by_cases hab : a ≤ b
  · have hb : 0 < b := ha.trans_le hab
    have hpre : Real.exp ⁻¹' Icc a b = Icc (Real.log a) (Real.log b) := by
      ext u
      simp only [mem_preimage, mem_Icc]
      constructor
      · rintro ⟨hau, hub⟩
        exact ⟨(Real.log_le_iff_le_exp ha).2 hau, (Real.le_log_iff_exp_le hb).2 hub⟩
      · rintro ⟨hau, hub⟩
        exact ⟨(Real.log_le_iff_le_exp ha).1 hau, (Real.le_log_iff_exp_le hb).1 hub⟩
    rw [isLogUniformContinuousOn_iff_uniformContinuousOn_comp_exp, hpre]
    constructor
    · intro huc
      have hcomp : ContinuousOn (fun u : ℝ ↦ f (Real.exp u)) (Icc (Real.log a) (Real.log b)) :=
        huc.continuousOn
      have hlog : ContinuousOn Real.log (Icc a b) :=
        Real.continuousOn_log.mono fun x hx ↦ (ha.trans_le hx.1).ne'
      have hmap : MapsTo Real.log (Icc a b) (Icc (Real.log a) (Real.log b)) := by
        intro x hx
        exact ⟨Real.log_le_log ha hx.1, Real.log_le_log (ha.trans_le hx.1) hx.2⟩
      exact (hcomp.comp hlog hmap).congr fun x hx ↦ by
        simp [Function.comp_apply, Real.exp_log (ha.trans_le hx.1)]
    · intro hf
      have hcomp : ContinuousOn (fun u : ℝ ↦ f (Real.exp u)) (Icc (Real.log a) (Real.log b)) :=
        hf.comp Real.continuous_exp.continuousOn fun u hu ↦ by
          rwa [← hpre] at hu
      exact isCompact_Icc.uniformContinuousOn_of_continuous hcomp
  · have hempty : Icc a b = ∅ := Set.Icc_eq_empty hab
    rw [hempty]
    simp only [continuousOn_empty, iff_true]
    exact fun ε hε ↦ ⟨1, one_pos, fun x hx ↦ False.elim hx⟩

/-- For `0 < x`, log-continuity at `x` is equivalent to ordinary continuity `ContinuousAt f x`. -/
theorem isLogUniformContinuousAt_iff_continuousAt {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    IsLogUniformContinuousAt f x ↔ ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  constructor
  · intro hf ε hε
    rcases hf ε hε with ⟨δ, hδ, h⟩
    have hlog_cont : ContinuousAt Real.log x := Real.continuousAt_log hx.ne'
    rcases (Metric.continuousAt_iff.1 hlog_cont) δ hδ with ⟨η, hη, hη_log⟩
    refine ⟨min η x, lt_min hη hx, fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := by
      have h1 : |y - x| < x := by
        simpa [Real.dist_eq] using hy.trans_le (min_le_right η x)
      linarith [abs_lt.1 h1]
    have hyη : dist y x < η := hy.trans_le (min_le_left η x)
    have hlog_le : |Real.log y - Real.log x| ≤ δ := by
      simpa [Real.dist_eq] using (hη_log hyη).le
    simpa [Real.dist_eq] using h y hy_pos hlog_le
  · intro hf ε hε
    rcases hf ε hε with ⟨η, hη, h⟩
    have hexp_cont : ContinuousAt Real.exp (Real.log x) := Real.continuous_exp.continuousAt
    rcases (Metric.continuousAt_iff.1 hexp_cont) η hη with ⟨δ', hδ', hδ'_exp⟩
    refine ⟨δ' / 2, half_pos hδ', fun y hy hlog ↦ ?_⟩
    have hdist_log : dist (Real.log y) (Real.log x) < δ' := by
      rw [Real.dist_eq]
      exact hlog.trans_lt (half_lt_self hδ')
    have hdist_y : dist y x < η := by
      simpa [Real.exp_log hy, Real.exp_log hx] using hδ'_exp hdist_log
    simpa [Real.dist_eq] using h hdist_y

/-- Global log-uniform continuity implies log-continuity at every `x > 0`. -/
theorem IsLogUniformContinuous.isLogUniformContinuousAt {f : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) {x : ℝ} (hx : 0 < x) : IsLogUniformContinuousAt f x := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun y hy hxy ↦ h y hy x hx hxy⟩

/-- Global log-uniform continuity implies continuity at every `x > 0`. -/
theorem IsLogUniformContinuous.continuousAt {f : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) {x : ℝ} (hx : 0 < x) : ContinuousAt f x :=
  (isLogUniformContinuousAt_iff_continuousAt hx).1 (hf.isLogUniformContinuousAt hx)

/-- Constant functions are log-uniformly continuous. -/
theorem isLogUniformContinuous_const (c : ℝ) : IsLogUniformContinuous (fun _ ↦ c) :=
  (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).2 uniformContinuous_const

/-- Negation preserves log-uniform continuity. -/
theorem IsLogUniformContinuous.neg {f : ℝ → ℝ} (hf : IsLogUniformContinuous f) :
    IsLogUniformContinuous (fun x ↦ -f x) :=
  (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).2
    ((isLogUniformContinuous_iff_uniformContinuous_comp_exp _).1 hf).neg

/-- Addition preserves log-uniform continuity. -/
theorem IsLogUniformContinuous.add {f g : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) (hg : IsLogUniformContinuous g) :
    IsLogUniformContinuous (fun x ↦ f x + g x) :=
  (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).2
    (((isLogUniformContinuous_iff_uniformContinuous_comp_exp _).1 hf).add
      ((isLogUniformContinuous_iff_uniformContinuous_comp_exp _).1 hg))

/-- Subtraction preserves log-uniform continuity. -/
theorem IsLogUniformContinuous.sub {f g : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) (hg : IsLogUniformContinuous g) :
    IsLogUniformContinuous (fun x ↦ f x - g x) :=
  (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).2
    (((isLogUniformContinuous_iff_uniformContinuous_comp_exp _).1 hf).sub
      ((isLogUniformContinuous_iff_uniformContinuous_comp_exp _).1 hg))

/-- Constant scalar multiplication preserves log-uniform continuity. -/
theorem IsLogUniformContinuous.const_smul {f : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) (c : ℝ) :
    IsLogUniformContinuous (fun x ↦ c • f x) :=
  (isLogUniformContinuous_iff_uniformContinuous_comp_exp _).2
    (((isLogUniformContinuous_iff_uniformContinuous_comp_exp _).1 hf).const_smul c)

/-- Constant multiplication preserves log-uniform continuity. -/
theorem IsLogUniformContinuous.const_mul {f : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) (c : ℝ) :
    IsLogUniformContinuous (fun x ↦ c * f x) := by
  simpa [smul_eq_mul] using hf.const_smul c

/-- Absolute value preserves log-uniform continuity. -/
theorem IsLogUniformContinuous.abs {f : ℝ → ℝ} (hf : IsLogUniformContinuous f) :
    IsLogUniformContinuous (fun x ↦ |f x|) := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans_lt (h x hx y hy hxy)⟩

/-- Multiplication preserves log-uniform continuity for bounded functions on `(0, ∞)`. -/
theorem IsLogUniformContinuous.mul {f g : ℝ → ℝ}
    (hf : IsLogUniformContinuous f) (hg : IsLogUniformContinuous g)
    (hf_bdd : IsBoundedOnIoi f) (hg_bdd : IsBoundedOnIoi g) :
    IsLogUniformContinuous (fun x ↦ f x * g x) := by
  rcases hf_bdd with ⟨M₁, hM₁⟩
  rcases hg_bdd with ⟨M₂, hM₂⟩
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 1 one_pos)
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 1 one_pos)
  let K₁ : ℝ := M₁ + 1
  let K₂ : ℝ := M₂ + 1
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  intro ε hε
  rcases hf (ε / (2 * K₂)) (by positivity) with ⟨δ₁, hδ₁, h₁⟩
  rcases hg (ε / (2 * K₁)) (by positivity) with ⟨δ₂, hδ₂, h₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy ↦ ?_⟩
  have hfx : |f x| ≤ K₁ := (hM₁ x hx).trans (le_add_of_nonneg_right zero_le_one)
  have hgy : |g y| ≤ K₂ := (hM₂ y hy).trans (le_add_of_nonneg_right zero_le_one)
  have h1' : |f x - f y| < ε / (2 * K₂) := h₁ x hx y hy (hxy.trans (min_le_left _ _))
  have h2' : |g x - g y| < ε / (2 * K₁) := h₂ x hx y hy (hxy.trans (min_le_right _ _))
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  calc
    |f x * g x - f y * g y|
      = |f x * (g x - g y) + (f x - f y) * g y| := by rw [hsplit]
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ K₁ * |g x - g y| + |f x - f y| * K₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hfx (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hgy (abs_nonneg _))
    _ < K₁ * (ε / (2 * K₁)) + (ε / (2 * K₂)) * K₂ :=
        add_lt_add (mul_lt_mul_of_pos_left h2' hK₁) (mul_lt_mul_of_pos_right h1' hK₂)
    _ = ε := by
        field_simp [hK₁.ne', hK₂.ne']
        ring

/-- Addition preserves log-continuity at `x > 0`. -/
theorem IsLogUniformContinuousAt.add {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : IsLogUniformContinuousAt f x) (hg : IsLogUniformContinuousAt g x) :
    IsLogUniformContinuousAt (fun t ↦ f t + g t) x :=
  (isLogUniformContinuousAt_iff_continuousAt hx).2
    (((isLogUniformContinuousAt_iff_continuousAt hx).1 hf).add
      ((isLogUniformContinuousAt_iff_continuousAt hx).1 hg))

/-- Constant scalar multiplication preserves log-continuity at `x > 0`. -/
theorem IsLogUniformContinuousAt.const_mul {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : IsLogUniformContinuousAt f x) (c : ℝ) :
    IsLogUniformContinuousAt (fun t ↦ c * f t) x :=
  (isLogUniformContinuousAt_iff_continuousAt hx).2
    (continuousAt_const.mul ((isLogUniformContinuousAt_iff_continuousAt hx).1 hf))

/-- Multiplication preserves log-continuity at `x > 0`. -/
theorem IsLogUniformContinuousAt.mul {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : IsLogUniformContinuousAt f x) (hg : IsLogUniformContinuousAt g x) :
    IsLogUniformContinuousAt (fun t ↦ f t * g t) x :=
  (isLogUniformContinuousAt_iff_continuousAt hx).2
    (((isLogUniformContinuousAt_iff_continuousAt hx).1 hf).mul
      ((isLogUniformContinuousAt_iff_continuousAt hx).1 hg))

/-! ### Max-product supremum operator -/

/-- Max-product supremum of `T : ℤ → ℝ` over a subset `Λ ⊆ ℤ`. -/
noncomputable def bigVeeOn (Λ : Set ℤ) (T : ℤ → ℝ) : ℝ :=
  sSup (T '' Λ)

/-- Definitional unfolding of `bigVeeOn`. -/
theorem bigVeeOn_def (Λ : Set ℤ) (T : ℤ → ℝ) :
    bigVeeOn Λ T = sSup (T '' Λ) :=
  rfl

/-- Max-product supremum of `T : ℤ → ℝ` over all `k : ℤ`. -/
noncomputable def bigVee (T : ℤ → ℝ) : ℝ :=
  sSup (Set.range T)

/-- Definitional unfolding of `bigVee`. -/
theorem bigVee_def (T : ℤ → ℝ) :
    bigVee T = sSup (Set.range T) :=
  rfl

/-- Unfolding `bigVee` as a `sSup` over `Set.range`. -/
@[simp, grind =]
theorem bigVee_apply (T : ℤ → ℝ) :
    bigVee T = sSup (Set.range T) :=
  rfl

/-- `bigVee` equals `bigVeeOn` over `Set.univ`. -/
theorem bigVee_eq_bigVeeOn_univ (T : ℤ → ℝ) :
    bigVee T = bigVeeOn Set.univ T := by
  simp [bigVeeOn_def]

/-- `bigVeeOn` over the empty set is `0`. -/
@[simp]
theorem bigVeeOn_empty (T : ℤ → ℝ) :
    bigVeeOn ∅ T = 0 := by
  simp [bigVeeOn_def]

/-- On a nonempty finite index set `s : Finset ℤ`, `bigVeeOn (s : Set ℤ) T` equals the finite
maximum `(s.image T).max'`. -/
theorem bigVeeOn_finite_eq_max' (s : Finset ℤ) (hs : s.Nonempty) (T : ℤ → ℝ) :
    bigVeeOn (s : Set ℤ) T = (s.image T).max' (hs.image T) := by
  rw [bigVeeOn_def, ← Finset.coe_image]
  exact ((s.image T).isGreatest_max' (hs.image T)).csSup_eq

/-- On a nonempty finite index set `s : Finset ℤ`, `bigVeeOn (s : Set ℤ) T` equals
`s.sup' hs T`. -/
theorem bigVeeOn_finite_eq_sup' (s : Finset ℤ) (hs : s.Nonempty) (T : ℤ → ℝ) :
    bigVeeOn (s : Set ℤ) T = s.sup' hs T := by
  rw [bigVeeOn_finite_eq_max' s hs T, Finset.max'_eq_sup', Finset.sup'_image]
  rfl

/-- Every term `T k` is at most `bigVee T` when `Set.range T` is bounded above. -/
theorem le_bigVee {T : ℤ → ℝ} (hT : BddAbove (Set.range T)) (k : ℤ) :
    T k ≤ bigVee T :=
  le_csSup hT ⟨k, rfl⟩

/-- `bigVee T ≤ C` if `T k ≤ C` for all `k : ℤ`. -/
theorem bigVee_le {T : ℤ → ℝ} {C : ℝ} (hC : ∀ k : ℤ, T k ≤ C) :
    bigVee T ≤ C := by
  refine csSup_le (Set.range_nonempty T) ?_
  rintro _ ⟨k, rfl⟩
  exact hC k

/-- Every term `T k` with `k ∈ Λ` is at most `bigVeeOn Λ T` when `T '' Λ` is bounded above. -/
theorem le_bigVeeOn {Λ : Set ℤ} {T : ℤ → ℝ} (hT : BddAbove (T '' Λ)) {k : ℤ} (hk : k ∈ Λ) :
    T k ≤ bigVeeOn Λ T :=
  le_csSup hT ⟨k, hk, rfl⟩

/-- `bigVeeOn Λ T ≤ C` on a nonempty index set `Λ` if `T k ≤ C` for all `k ∈ Λ`. -/
theorem bigVeeOn_le {Λ : Set ℤ} {T : ℤ → ℝ} (hΛ : Λ.Nonempty) {C : ℝ}
    (hC : ∀ k ∈ Λ, T k ≤ C) :
    bigVeeOn Λ T ≤ C := by
  refine csSup_le (hΛ.image T) ?_
  rintro _ ⟨k, hk, rfl⟩
  exact hC k hk

/-- `bigVeeOn Λ T ≤ C` for nonnegative `C` even without proving `Λ.Nonempty`. -/
theorem bigVeeOn_le_of_nonneg {Λ : Set ℤ} {T : ℤ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k ∈ Λ, T k ≤ C) :
    bigVeeOn Λ T ≤ C := by
  by_cases hΛ : Λ.Nonempty
  · exact bigVeeOn_le hΛ hC
  · rw [Set.not_nonempty_iff_eq_empty.1 hΛ, bigVeeOn_empty]
    exact hC0

/-- If `T k ≥ 0` for all `k`, then `0 ≤ bigVee T`. -/
theorem bigVee_nonneg {T : ℤ → ℝ} (hT : ∀ k : ℤ, 0 ≤ T k) :
    0 ≤ bigVee T := by
  by_cases hB : BddAbove (Set.range T)
  · exact (hT 0).trans (le_bigVee hB 0)
  · rw [bigVee_def, Real.sSup_of_not_bddAbove hB]

/-- If `T k ≥ 0` for all `k ∈ Λ`, then `0 ≤ bigVeeOn Λ T`. -/
theorem bigVeeOn_nonneg {Λ : Set ℤ} {T : ℤ → ℝ} (hT : ∀ k ∈ Λ, 0 ≤ T k) :
    0 ≤ bigVeeOn Λ T := by
  by_cases hΛ : Λ.Nonempty
  · by_cases hB : BddAbove (T '' Λ)
    · rcases hΛ with ⟨k, hk⟩
      exact (hT k hk).trans (le_bigVeeOn hB hk)
    · rw [bigVeeOn_def, Real.sSup_of_not_bddAbove hB]
  · rw [Set.not_nonempty_iff_eq_empty.1 hΛ, bigVeeOn_empty]

/-- Pointwise monotonicity of `bigVee` when the upper function has a bounded-above range. -/
theorem bigVee_mono {T₁ T₂ : ℤ → ℝ} (hT₂ : BddAbove (Set.range T₂))
    (h : ∀ k : ℤ, T₁ k ≤ T₂ k) :
    bigVee T₁ ≤ bigVee T₂ :=
  bigVee_le fun k ↦ (h k).trans (le_bigVee hT₂ k)

/-- Pointwise monotonicity of `bigVeeOn` when the upper function has a bounded-above image. -/
theorem bigVeeOn_mono {Λ : Set ℤ} {T₁ T₂ : ℤ → ℝ} (hT₂ : BddAbove (T₂ '' Λ))
    (h : ∀ k ∈ Λ, T₁ k ≤ T₂ k) :
    bigVeeOn Λ T₁ ≤ bigVeeOn Λ T₂ := by
  by_cases hΛ : Λ.Nonempty
  · exact bigVeeOn_le hΛ fun k hk ↦ (h k hk).trans (le_bigVeeOn hT₂ hk)
  · rw [Set.not_nonempty_iff_eq_empty.1 hΛ, bigVeeOn_empty, bigVeeOn_empty]

/-- Set monotonicity of `bigVeeOn`: shrinking a nonempty index set cannot increase `bigVeeOn`. -/
theorem bigVeeOn_subset {Λ₁ Λ₂ : Set ℤ} {T : ℤ → ℝ} (hΛ₁ : Λ₁.Nonempty) (hsub : Λ₁ ⊆ Λ₂)
    (hB : BddAbove (T '' Λ₂)) :
    bigVeeOn Λ₁ T ≤ bigVeeOn Λ₂ T :=
  bigVeeOn_le hΛ₁ fun _ hk ↦ le_bigVeeOn hB (hsub hk)

/-- `bigVeeOn` is bounded above by `bigVee` on any nonempty index set when `Set.range T` is
bounded above. -/
theorem bigVeeOn_le_bigVee {Λ : Set ℤ} {T : ℤ → ℝ} (hΛ : Λ.Nonempty)
    (hT : BddAbove (Set.range T)) :
    bigVeeOn Λ T ≤ bigVee T :=
  bigVeeOn_le hΛ fun k _ ↦ le_bigVee hT k

/-- Subadditivity of `bigVee`: `bigVee (T₁ + T₂) ≤ bigVee T₁ + bigVee T₂`. -/
theorem bigVee_add_le {T₁ T₂ : ℤ → ℝ}
    (hT₁ : BddAbove (Set.range T₁)) (hT₂ : BddAbove (Set.range T₂)) :
    bigVee (fun k ↦ T₁ k + T₂ k) ≤ bigVee T₁ + bigVee T₂ :=
  bigVee_le fun k ↦ add_le_add (le_bigVee hT₁ k) (le_bigVee hT₂ k)

/-- Subadditivity of `bigVeeOn` on a nonempty index set. -/
theorem bigVeeOn_add_le {Λ : Set ℤ} {T₁ T₂ : ℤ → ℝ} (hΛ : Λ.Nonempty)
    (hT₁ : BddAbove (T₁ '' Λ)) (hT₂ : BddAbove (T₂ '' Λ)) :
    bigVeeOn Λ (fun k ↦ T₁ k + T₂ k) ≤ bigVeeOn Λ T₁ + bigVeeOn Λ T₂ :=
  bigVeeOn_le hΛ fun _ hk ↦ add_le_add (le_bigVeeOn hT₁ hk) (le_bigVeeOn hT₂ hk)

/-- Nonnegative homogeneity of `bigVeeOn`: `bigVeeOn Λ (fun k ↦ c * T k) = c * bigVeeOn Λ T` for
all `0 ≤ c`. -/
theorem bigVeeOn_const_mul {Λ : Set ℤ} {T : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    bigVeeOn Λ (fun k ↦ c * T k) = c * bigVeeOn Λ T := by
  have himg : (fun k ↦ c * T k) '' Λ = c • (T '' Λ) := by
    ext z
    simp [Set.mem_smul_set, smul_eq_mul]
  rw [bigVeeOn_def, bigVeeOn_def, himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Nonnegative homogeneity of `bigVee`: `bigVee (fun k ↦ c * T k) = c * bigVee T` for all
`0 ≤ c`. -/
theorem bigVee_const_mul {T : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    bigVee (fun k ↦ c * T k) = c * bigVee T := by
  rw [bigVee_eq_bigVeeOn_univ, bigVee_eq_bigVeeOn_univ]
  exact bigVeeOn_const_mul hc

/-- Right nonnegative homogeneity of `bigVee`: `bigVee (fun k ↦ T k * c) = bigVee T * c` for all
`0 ≤ c`. -/
theorem bigVee_mul_const {T : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    bigVee (fun k ↦ T k * c) = bigVee T * c := by
  simp_rw [mul_comm _ c]
  rw [bigVee_const_mul hc]

/-- Triangle inequality for `bigVee`: `|bigVee T| ≤ bigVee (fun k ↦ |T k|)` when the absolute
values are bounded above. -/
theorem abs_bigVee_le {T : ℤ → ℝ} (hT : BddAbove (Set.range fun k ↦ |T k|)) :
    |bigVee T| ≤ bigVee (fun k ↦ |T k|) := by
  have hT_bdd : BddAbove (Set.range T) := by
    rcases hT with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (le_abs_self _).trans (hM ⟨k, rfl⟩)
  refine abs_le.2 ⟨?_, ?_⟩
  · have h0 : -T 0 ≤ |T 0| := neg_le_abs (T 0)
    have hneg : -bigVee (fun k ↦ |T k|) ≤ bigVee T := by
      calc
        -bigVee (fun k ↦ |T k|) ≤ -|T 0| := neg_le_neg (le_bigVee hT 0)
        _ ≤ T 0 := neg_abs_le (T 0)
        _ ≤ bigVee T := le_bigVee hT_bdd 0
    exact hneg
  · exact bigVee_mono hT fun k ↦ le_abs_self (T k)

/-- Triangle inequality for `bigVeeOn` on a nonempty index set. -/
theorem abs_bigVeeOn_le {Λ : Set ℤ} {T : ℤ → ℝ} (hΛ : Λ.Nonempty)
    (hT : BddAbove ((fun k ↦ |T k|) '' Λ)) :
    |bigVeeOn Λ T| ≤ bigVeeOn Λ (fun k ↦ |T k|) := by
  rcases hΛ with ⟨k₀, hk₀⟩
  have hT_bdd : BddAbove (T '' Λ) := by
    rcases hT with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (le_abs_self _).trans (hM ⟨k, hk, rfl⟩)
  refine abs_le.2 ⟨?_, ?_⟩
  · calc
      -bigVeeOn Λ (fun k ↦ |T k|) ≤ -|T k₀| := neg_le_neg (le_bigVeeOn hT hk₀)
      _ ≤ T k₀ := neg_abs_le (T k₀)
      _ ≤ bigVeeOn Λ T := le_bigVeeOn hT_bdd hk₀
  · exact bigVeeOn_mono hT fun k _ ↦ le_abs_self (T k)

/-- Difference bound for `bigVee`: if `|T₁ k|` and `|T₂ k|` are bounded above, then
`|bigVee T₁ - bigVee T₂| ≤ bigVee (fun k ↦ |T₁ k - T₂ k|)`. -/
theorem abs_bigVee_sub_bigVee_le {T₁ T₂ : ℤ → ℝ}
    (hT₁ : BddAbove (Set.range fun k ↦ |T₁ k|))
    (hT₂ : BddAbove (Set.range fun k ↦ |T₂ k|)) :
    |bigVee T₁ - bigVee T₂| ≤ bigVee (fun k ↦ |T₁ k - T₂ k|) := by
  have h1 : BddAbove (Set.range T₁) := by
    rcases hT₁ with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (hM ⟨k, rfl⟩)⟩
  have h2 : BddAbove (Set.range T₂) := by
    rcases hT₂ with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (hM ⟨k, rfl⟩)⟩
  have hd : BddAbove (Set.range fun k ↦ |T₁ k - T₂ k|) := by
    rcases hT₁ with ⟨M₁, hM₁⟩
    rcases hT₂ with ⟨M₂, hM₂⟩
    refine ⟨M₁ + M₂, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hM₁ ⟨k, rfl⟩) (hM₂ ⟨k, rfl⟩))
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add]
    exact bigVee_le fun k ↦ (by linarith [le_abs_self (T₁ k - T₂ k)] :
      T₁ k ≤ |T₁ k - T₂ k| + T₂ k).trans (add_le_add (le_bigVee hd k) (le_bigVee h2 k))
  · rw [sub_le_iff_le_add]
    exact bigVee_le fun k ↦ (by linarith [neg_le_abs (T₁ k - T₂ k)] :
      T₂ k ≤ |T₁ k - T₂ k| + T₁ k).trans (add_le_add (le_bigVee hd k) (le_bigVee h1 k))

/-- If `T k > 0` for some `k : ℤ` and `Set.range T` is bounded above, then `bigVee T` coincides
with `bigVeeOn {k : ℤ | 0 < T k} T`. -/
theorem bigVee_eq_bigVee_filter_pos {T : ℤ → ℝ} (hpos : ∃ k : ℤ, 0 < T k)
    (hT : BddAbove (Set.range T)) :
    bigVee T = bigVeeOn {k : ℤ | 0 < T k} T := by
  rcases hpos with ⟨k₀, hk₀⟩
  have hΛ : ({k : ℤ | 0 < T k} : Set ℤ).Nonempty := ⟨k₀, hk₀⟩
  refine le_antisymm ?_ (bigVeeOn_le_bigVee hΛ hT)
  have hpos_bdd : BddAbove (T '' {k : ℤ | 0 < T k}) := hT.mono (Set.image_subset_range T _)
  refine bigVee_le fun k ↦ ?_
  by_cases hk : 0 < T k
  · exact le_bigVeeOn hpos_bdd hk
  · exact (not_lt.1 hk).trans (hk₀.le.trans (le_bigVeeOn hpos_bdd hk₀))

/-- If `T k > 0` for some `k ∈ Λ` and `T '' Λ` is bounded above, then `bigVeeOn Λ T` coincides
with `bigVeeOn {k ∈ Λ | 0 < T k} T`. -/
theorem bigVeeOn_eq_bigVeeOn_filter_pos {Λ : Set ℤ} {T : ℤ → ℝ}
    (hpos : ∃ k ∈ Λ, 0 < T k) (hT : BddAbove (T '' Λ)) :
    bigVeeOn Λ T = bigVeeOn {k ∈ Λ | 0 < T k} T := by
  rcases hpos with ⟨k₀, hk₀Λ, hk₀⟩
  have hΛ : Λ.Nonempty := ⟨k₀, hk₀Λ⟩
  have hΛ' : ({k ∈ Λ | 0 < T k} : Set ℤ).Nonempty := ⟨k₀, hk₀Λ, hk₀⟩
  have hsub : {k ∈ Λ | 0 < T k} ⊆ Λ := fun _ hk ↦ hk.1
  have hT' : BddAbove (T '' {k ∈ Λ | 0 < T k}) := hT.mono (Set.image_mono hsub)
  refine le_antisymm ?_ (bigVeeOn_subset hΛ' hsub hT)
  refine bigVeeOn_le hΛ fun k hkΛ ↦ ?_
  by_cases hk : 0 < T k
  · exact le_bigVeeOn hT' ⟨hkΛ, hk⟩
  · exact (not_lt.1 hk).trans (hk₀.le.trans (le_bigVeeOn hT' ⟨hk₀Λ, hk₀⟩))

/-! ### Kernel definitions, moments, and lower bounds -/

/-- A function `χ : ℝ → ℝ` is a bounded measurable kernel on `(0, ∞)` if it is bounded on
`(0, ∞)` and measurable on `(0, ∞)` (`Measurable ((Ioi (0 : ℝ)).domRestrict χ)`). -/
def IsKernelBoundedMeasurable (χ : ℝ → ℝ) : Prop :=
  IsBoundedOnIoi χ ∧ Measurable ((Ioi (0 : ℝ)).domRestrict χ)

/-- Definitional unfolding of `IsKernelBoundedMeasurable`. -/
theorem isKernelBoundedMeasurable_def (χ : ℝ → ℝ) :
    IsKernelBoundedMeasurable χ ↔
      IsBoundedOnIoi χ ∧ Measurable ((Ioi (0 : ℝ)).domRestrict χ) :=
  Iff.rfl

/-- Discrete absolute moment of order `μ` of a kernel `χ : ℝ → ℝ`:
`m_μ(χ) = sup_{u > 0} ⋁_{k ∈ ℤ} |χ (exp (-k) * u)| * |k - log u| ^ μ`. -/
noncomputable def discreteAbsMoment (χ : ℝ → ℝ) (μ : ℝ) : ℝ :=
  sSup (Set.range fun u : Set.Ioi (0 : ℝ) ↦
    bigVee (fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ))

/-- Definitional unfolding of `discreteAbsMoment`. -/
theorem discreteAbsMoment_def (χ : ℝ → ℝ) (μ : ℝ) :
    discreteAbsMoment χ μ =
      sSup (Set.range fun u : Set.Ioi (0 : ℝ) ↦
        bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ)) :=
  rfl

/-- At `μ = 0`, `discreteAbsMoment χ 0` simplifies to
`sup_{u > 0} ⋁_{k ∈ ℤ} |χ (exp (-k) * u)|` (using `0 ^ (0 : ℝ) = 1` in `ℝ`). -/
theorem discreteAbsMoment_zero_eq (χ : ℝ → ℝ) :
    discreteAbsMoment χ 0 =
      sSup (Set.range fun u : Set.Ioi (0 : ℝ) ↦
        bigVee (fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * (u : ℝ))|)) := by
  simp [discreteAbsMoment_def]

/-- Finiteness of the discrete absolute moment of order `μ`: every inner `bigVee` at `u > 0` has
bounded-above range, and the outer `Set.range` over `u : Set.Ioi (0 : ℝ)` is bounded above. -/
def KernelMomentFinite (χ : ℝ → ℝ) (μ : ℝ) : Prop :=
  (∀ u : Set.Ioi (0 : ℝ), BddAbove (Set.range fun k : ℤ ↦
    |χ (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ)) ∧
  BddAbove (Set.range fun u : Set.Ioi (0 : ℝ) ↦
    bigVee (fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ))

/-- Definitional unfolding of `KernelMomentFinite`. -/
theorem kernelMomentFinite_def (χ : ℝ → ℝ) (μ : ℝ) :
    KernelMomentFinite χ μ ↔
      (∀ u : Set.Ioi (0 : ℝ), BddAbove (Set.range fun k : ℤ ↦
        |χ (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ)) ∧
      BddAbove (Set.range fun u : Set.Ioi (0 : ℝ) ↦
        bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ)) :=
  Iff.rfl

/-- Uniform upper-bound characterization of `KernelMomentFinite χ μ`. -/
theorem kernelMomentFinite_iff_exists_bound (χ : ℝ → ℝ) (μ : ℝ) :
    KernelMomentFinite χ μ ↔
      ∃ C : ℝ, ∀ (u : ℝ), 0 < u → ∀ (k : ℤ),
        |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ μ ≤ C := by
  constructor
  · rintro ⟨hinner, ⟨C, hC⟩⟩
    refine ⟨C, fun u hu k ↦ ?_⟩
    let u' : Set.Ioi (0 : ℝ) := ⟨u, hu⟩
    calc
      |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ μ
        ≤ bigVee (fun k : ℤ ↦
            |χ (Real.exp (-(k : ℝ)) * (u' : ℝ))| * |(k : ℝ) - Real.log (u' : ℝ)| ^ μ) :=
          le_bigVee (hinner u') k
      _ ≤ C := hC ⟨u', rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨fun u ↦ ⟨C, by rintro _ ⟨k, rfl⟩; exact hC u.1 u.2 k⟩, ⟨C, ?_⟩⟩
    rintro _ ⟨u, rfl⟩
    exact bigVee_le fun k ↦ hC u.1 u.2 k

/-- Every kernel moment term at `u > 0`, `k : ℤ` is at most `discreteAbsMoment χ μ` when
`KernelMomentFinite χ μ`. -/
theorem KernelMomentFinite.term_le_discreteAbsMoment {χ : ℝ → ℝ} {μ : ℝ}
    (hχ : KernelMomentFinite χ μ) {u : ℝ} (hu : 0 < u) (k : ℤ) :
    |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ μ ≤ discreteAbsMoment χ μ := by
  let u' : Set.Ioi (0 : ℝ) := ⟨u, hu⟩
  exact (le_bigVee (hχ.1 u') k).trans (le_csSup hχ.2 ⟨u', rfl⟩)

/-- Every inner `bigVee` at `u > 0` is at most `discreteAbsMoment χ μ` when
`KernelMomentFinite χ μ`. -/
theorem KernelMomentFinite.bigVee_le_discreteAbsMoment {χ : ℝ → ℝ} {μ : ℝ}
    (hχ : KernelMomentFinite χ μ) {u : ℝ} (hu : 0 < u) :
    bigVee (fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ μ) ≤
      discreteAbsMoment χ μ :=
  bigVee_le fun k ↦ hχ.term_le_discreteAbsMoment hu k

/-- `discreteAbsMoment χ μ` is nonnegative for every `χ` and `μ`. -/
theorem discreteAbsMoment_nonneg (χ : ℝ → ℝ) (μ : ℝ) :
    0 ≤ discreteAbsMoment χ μ := by
  by_cases hB : BddAbove (Set.range fun u : Set.Ioi (0 : ℝ) ↦
      bigVee (fun k : ℤ ↦
        |χ (Real.exp (-(k : ℝ)) * (u : ℝ))| * |(k : ℝ) - Real.log (u : ℝ)| ^ μ))
  · have h0 : 0 ≤ bigVee (fun k : ℤ ↦
        |χ (Real.exp (-(k : ℝ)) * (1 : ℝ))| * |(k : ℝ) - Real.log (1 : ℝ)| ^ μ) :=
      bigVee_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    exact h0.trans (le_csSup hB ⟨⟨1, one_pos⟩, rfl⟩)
  · rw [discreteAbsMoment_def, Real.sSup_of_not_bddAbove hB]

/-- Boundedness on `(0, ∞)` implies `KernelMomentFinite χ 0`. -/
theorem IsBoundedOnIoi.kernelMomentFinite_zero {χ : ℝ → ℝ} (hχ : IsBoundedOnIoi χ) :
    KernelMomentFinite χ 0 := by
  rcases hχ with ⟨M, hM⟩
  rw [kernelMomentFinite_iff_exists_bound]
  refine ⟨M, fun u hu k ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  exact hM _ (mul_pos (Real.exp_pos _) hu)

/-- `KernelMomentFinite χ 0` implies boundedness on `(0, ∞)`. -/
theorem KernelMomentFinite.isBoundedOnIoi_of_zero {χ : ℝ → ℝ} (hχ : KernelMomentFinite χ 0) :
    IsBoundedOnIoi χ := by
  rw [kernelMomentFinite_iff_exists_bound] at hχ
  rcases hχ with ⟨C, hC⟩
  refine ⟨C, fun x hx ↦ ?_⟩
  have h := hC x hx 0
  simpa using h

/-- Boundedness on `(0, ∞)` implies `discreteAbsMoment χ 0 ≤ M` whenever `|χ x| ≤ M` on `(0, ∞)`. -/
theorem discreteAbsMoment_zero_le_of_bound {χ : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x > 0, |χ x| ≤ M) :
    discreteAbsMoment χ 0 ≤ M := by
  rw [discreteAbsMoment_zero_eq]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact bigVee_le fun k ↦ hM _ (mul_pos (Real.exp_pos _) u.2)

/-- Positive uniform lower bound condition `(χ₂)`: `0 < η` and `η ≤ χ x` for all
`x ∈ [1, exp 1]`. -/
def KernelLowerBound (χ : ℝ → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp 1), η ≤ χ x

/-- Definitional unfolding of `KernelLowerBound`. -/
theorem kernelLowerBound_def (χ : ℝ → ℝ) (η : ℝ) :
    KernelLowerBound χ η ↔ 0 < η ∧ ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp 1), η ≤ χ x :=
  Iff.rfl

/-- Algebraic moment of order `j : ℕ` of a kernel `χ : ℝ → ℝ` at `u : ℝ`:
`M_j(χ, u) = ⋁_{k ∈ ℤ} χ (exp (-k) * u) * (k - log u) ^ j`. -/
noncomputable def algebraicMoment (χ : ℝ → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ j)

/-- Definitional unfolding of `algebraicMoment`. -/
theorem algebraicMoment_def (χ : ℝ → ℝ) (j : ℕ) (u : ℝ) :
    algebraicMoment χ j u =
      bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ j) :=
  rfl

/-- Pointwise evaluation of `algebraicMoment`. -/
@[simp, grind =]
theorem algebraicMoment_apply (χ : ℝ → ℝ) (j : ℕ) (u : ℝ) :
    algebraicMoment χ j u =
      bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ j) :=
  rfl

/-- Absolute value of `algebraicMoment χ j u` is bounded above by `discreteAbsMoment χ j` whenever
`KernelMomentFinite χ j`. -/
theorem abs_algebraicMoment_le_discreteAbsMoment {χ : ℝ → ℝ} {j : ℕ}
    (hχ : KernelMomentFinite χ (j : ℝ)) {u : ℝ} (hu : 0 < u) :
    |algebraicMoment χ j u| ≤ discreteAbsMoment χ (j : ℝ) := by
  let u' : Set.Ioi (0 : ℝ) := ⟨u, hu⟩
  have hB : BddAbove (Set.range fun k : ℤ ↦
      |χ (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ j|) := by
    simpa [abs_mul, Real.abs_rpow_of_nonneg (abs_nonneg _), Real.rpow_natCast] using hχ.1 u'
  calc
    |algebraicMoment χ j u|
      ≤ bigVee (fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ j|) :=
        abs_bigVee_le hB
    _ = bigVee (fun k : ℤ ↦
          |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ (j : ℝ)) := by
        congr 1
        ext k
        rw [abs_mul, abs_pow, Real.rpow_natCast]
    _ ≤ discreteAbsMoment χ (j : ℝ) := hχ.bigVee_le_discreteAbsMoment hu

/-- Condition `(χ₃)` up to order `r : ℕ`: `algebraicMoment χ j u = M j` for all `j ≤ r` and all
`u > 0`. -/
def KernelAlgMomentConst (χ : ℝ → ℝ) (r : ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ j ≤ r, ∀ u > 0, algebraicMoment χ j u = M j

/-- Definitional unfolding of `KernelAlgMomentConst`. -/
theorem kernelAlgMomentConst_def (χ : ℝ → ℝ) (r : ℕ) (M : ℕ → ℝ) :
    KernelAlgMomentConst χ r M ↔ ∀ j ≤ r, ∀ u > 0, algebraicMoment χ j u = M j :=
  Iff.rfl

/-! ### Moment monotonicity -/

private lemma abs_sub_log_rpow_le {ν μ d : ℝ} (hν : 0 ≤ ν) (hνμ : ν ≤ μ) (hd : 0 ≤ d) :
    d ^ ν ≤ max 1 (d ^ μ) := by
  by_cases hd1 : d ≤ 1
  · exact (Real.rpow_le_one hd hd1 hν).trans (le_max_left _ _)
  · have h1d : 1 ≤ d := le_of_not_ge hd1
    exact (Real.rpow_le_rpow_of_exponent_le h1d hνμ).trans (le_max_right _ _)

private lemma moment_term_le_zero_add_mu {χ : ℝ → ℝ} {ν μ u : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hμ_fin : KernelMomentFinite χ μ)
    (hν : 0 ≤ ν) (hνμ : ν ≤ μ) (hu : 0 < u) (k : ℤ) :
    |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ ν ≤
      discreteAbsMoment χ 0 + discreteAbsMoment χ μ := by
  have h0_fin : KernelMomentFinite χ 0 := hχ_bdd.kernelMomentFinite_zero
  have hpow := abs_sub_log_rpow_le hν hνμ (abs_nonneg ((k : ℝ) - Real.log u))
  have hterm :
      |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ ν ≤
        max (|χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ (0 : ℝ))
          (|χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ μ) := by
    rcases le_max_iff.1 hpow with h | h
    · exact le_max_of_le_left (by
        simpa [Real.rpow_zero] using mul_le_mul_of_nonneg_left h (abs_nonneg _))
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  exact hterm.trans ((max_le_max (h0_fin.term_le_discreteAbsMoment hu k)
    (hμ_fin.term_le_discreteAbsMoment hu k)).trans (max_le
      (le_add_of_nonneg_right (discreteAbsMoment_nonneg χ μ))
      (le_add_of_nonneg_left (discreteAbsMoment_nonneg χ 0))))

/-- **Moment monotonicity**: if `χ` is bounded on `(0, ∞)` and satisfies `KernelMomentFinite χ μ`,
then `KernelMomentFinite χ ν` holds for every `0 ≤ ν ≤ μ`. -/
theorem kernelMomentFinite_of_le {χ : ℝ → ℝ} {ν μ : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hμ_fin : KernelMomentFinite χ μ)
    (hν : 0 ≤ ν) (hνμ : ν ≤ μ) :
    KernelMomentFinite χ ν := by
  rw [kernelMomentFinite_iff_exists_bound]
  exact ⟨discreteAbsMoment χ 0 + discreteAbsMoment χ μ,
    fun u hu k ↦ moment_term_le_zero_add_mu hχ_bdd hμ_fin hν hνμ hu k⟩

/-- **Moment bound under monotonicity**: if `χ` is bounded on `(0, ∞)` and satisfies
`KernelMomentFinite χ μ`, then for every `0 ≤ ν ≤ μ`,
`discreteAbsMoment χ ν ≤ discreteAbsMoment χ 0 + discreteAbsMoment χ μ`. -/
theorem discreteAbsMoment_le_of_le {χ : ℝ → ℝ} {ν μ : ℝ}
    (hχ_bdd : IsBoundedOnIoi χ) (hμ_fin : KernelMomentFinite χ μ)
    (hν : 0 ≤ ν) (hνμ : ν ≤ μ) :
    discreteAbsMoment χ ν ≤ discreteAbsMoment χ 0 + discreteAbsMoment χ μ := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact bigVee_le fun k ↦ moment_term_le_zero_add_mu hχ_bdd hμ_fin hν hνμ u.2 k

/-! ### Tail decay of truncated max-product kernel suprema -/

/-- **Tail decay estimate**: if `KernelMomentFinite χ ν` holds with `ν > 0`, then for all
`δ > 0`, `w > 0`, and `u > 0`,
`bigVeeOn {k : ℤ | δ * w < |k - log u|} (fun k ↦ |χ (exp (-k) * u)|) ≤ m_ν(χ) / (δ * w) ^ ν`. -/
theorem bigVeeOn_tail_le_div_rpow {χ : ℝ → ℝ} {ν : ℝ}
    (hν_fin : KernelMomentFinite χ ν) (hν : 0 < ν) {δ w u : ℝ}
    (hδ : 0 < δ) (hw : 0 < w) (hu : 0 < u) :
    bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log u|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * u)|) ≤
      discreteAbsMoment χ ν / (δ * w) ^ ν := by
  have hdw_pos : 0 < δ * w := mul_pos hδ hw
  have hpow_pos : 0 < (δ * w) ^ ν := Real.rpow_pos_of_pos hdw_pos ν
  have hm_nn : 0 ≤ discreteAbsMoment χ ν := discreteAbsMoment_nonneg χ ν
  refine bigVeeOn_le_of_nonneg (div_nonneg hm_nn hpow_pos.le) fun k hk ↦ ?_
  have hk_lt : δ * w < |(k : ℝ) - Real.log u| := hk
  have hpow_le : (δ * w) ^ ν ≤ |(k : ℝ) - Real.log u| ^ ν :=
    Real.rpow_le_rpow hdw_pos.le hk_lt.le hν.le
  rw [le_div_iff₀ hpow_pos]
  calc
    |χ (Real.exp (-(k : ℝ)) * u)| * (δ * w) ^ ν
      ≤ |χ (Real.exp (-(k : ℝ)) * u)| * |(k : ℝ) - Real.log u| ^ ν :=
        mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    _ ≤ discreteAbsMoment χ ν := hν_fin.term_le_discreteAbsMoment hu k

/-- Pointwise tail decay bound in `(δ ^ (-ν) * m_ν(χ)) * w ^ (-ν)` form. -/
theorem bigVeeOn_tail_le_const_mul_rpow_neg {χ : ℝ → ℝ} {ν : ℝ}
    (hν_fin : KernelMomentFinite χ ν) (hν : 0 < ν) {δ w u : ℝ}
    (hδ : 0 < δ) (hw : 0 < w) (hu : 0 < u) :
    bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log u|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * u)|) ≤
      (discreteAbsMoment χ ν / δ ^ ν) * w ^ (-ν) := by
  have h := bigVeeOn_tail_le_div_rpow hν_fin hν hδ hw hu
  refine h.trans_eq ?_
  rw [Real.mul_rpow hδ.le hw.le, Real.rpow_neg hw.le]
  ring

/-- Uniform `O(w^(-ν))` tail decay as `w → ∞`: the supremum over all `u > 0` of the tail
`bigVeeOn {k : ℤ | δ * w < |k - log u|} (fun k ↦ |χ (exp (-k) * u)|)` is `O(w^(-ν))` along
`Filter.atTop`. -/
theorem bigVeeOn_tail_isBigO {χ : ℝ → ℝ} {ν δ : ℝ}
    (hν_fin : KernelMomentFinite χ ν) (hν : 0 < ν) (hδ : 0 < δ) :
    (fun w : ℝ ↦ sSup (Set.range fun u : Set.Ioi (0 : ℝ) ↦
      bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log (u : ℝ)|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * (u : ℝ))|))) =O[atTop]
      fun w : ℝ ↦ w ^ (-ν) := by
  refine Asymptotics.IsBigO.of_bound (discreteAbsMoment χ ν / δ ^ ν) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hbound : ∀ u : Set.Ioi (0 : ℝ),
      bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log (u : ℝ)|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * (u : ℝ))|) ≤
      (discreteAbsMoment χ ν / δ ^ ν) * w ^ (-ν) :=
    fun u ↦ bigVeeOn_tail_le_const_mul_rpow_neg hν_fin hν hδ hw u.2
  have hnn : 0 ≤ sSup (Set.range fun u : Set.Ioi (0 : ℝ) ↦
      bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log (u : ℝ)|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * (u : ℝ))|)) := by
    have hB : BddAbove (Set.range fun u : Set.Ioi (0 : ℝ) ↦
        bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log (u : ℝ)|}
          (fun k ↦ |χ (Real.exp (-(k : ℝ)) * (u : ℝ))|)) :=
      ⟨(discreteAbsMoment χ ν / δ ^ ν) * w ^ (-ν), by rintro _ ⟨u, rfl⟩; exact hbound u⟩
    have h0 : 0 ≤ bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log (1 : ℝ)|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * (1 : ℝ))|) :=
      bigVeeOn_nonneg fun _ _ ↦ abs_nonneg _
    exact h0.trans (le_csSup hB ⟨⟨1, one_pos⟩, rfl⟩)
  have hsSup : sSup (Set.range fun u : Set.Ioi (0 : ℝ) ↦
      bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log (u : ℝ)|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * (u : ℝ))|)) ≤
      (discreteAbsMoment χ ν / δ ^ ν) * w ^ (-ν) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact hbound u
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _)]
  exact hsSup

/-- `IsBigOWith` version of uniform tail decay with explicit constant `m_ν(χ) / δ ^ ν` for every
individual `u > 0` (uniformly in `u`). -/
theorem bigVeeOn_tail_isBigOWith {χ : ℝ → ℝ} {ν δ u : ℝ}
    (hν_fin : KernelMomentFinite χ ν) (hν : 0 < ν) (hδ : 0 < δ) (hu : 0 < u) :
    Asymptotics.IsBigOWith (discreteAbsMoment χ ν / δ ^ ν) atTop
      (fun w : ℝ ↦ bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log u|}
        (fun k ↦ |χ (Real.exp (-(k : ℝ)) * u)|))
      (fun w : ℝ ↦ w ^ (-ν)) := by
  refine Asymptotics.IsBigOWith.of_bound ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hnn : 0 ≤ bigVeeOn {k : ℤ | δ * w < |(k : ℝ) - Real.log u|}
      (fun k ↦ |χ (Real.exp (-(k : ℝ)) * u)|) :=
    bigVeeOn_nonneg fun _ _ ↦ abs_nonneg _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _)]
  exact bigVeeOn_tail_le_const_mul_rpow_neg hν_fin hν hδ hw hu

/-! ### Sampling-lattice kernel lower bounds -/

/-- Repaired discrete sampling index set `{k : ℤ | ⌊w * log a⌋ ≤ k ∧ k ≤ ⌊w * log b⌋}` on
`[a, b]`. Using `⌊w * log a⌋` instead of `⌈w * log a⌉` guarantees that `⌊w * log x⌋` belongs to
`repairedIndexSet a b w` for every `x ∈ [a, b]`. -/
def repairedIndexSet (a b w : ℝ) : Set ℤ :=
  {k : ℤ | ⌊w * Real.log a⌋ ≤ k ∧ k ≤ ⌊w * Real.log b⌋}

/-- Definitional unfolding of `repairedIndexSet`. -/
theorem repairedIndexSet_def (a b w : ℝ) :
    repairedIndexSet a b w = {k : ℤ | ⌊w * Real.log a⌋ ≤ k ∧ k ≤ ⌊w * Real.log b⌋} :=
  rfl

/-- Membership characterization for `repairedIndexSet`. -/
theorem mem_repairedIndexSet_iff {a b w : ℝ} {k : ℤ} :
    k ∈ repairedIndexSet a b w ↔ ⌊w * Real.log a⌋ ≤ k ∧ k ≤ ⌊w * Real.log b⌋ :=
  Iff.rfl

private lemma exp_neg_floor_mul_rpow_mem_Icc {w x : ℝ} (hx : 0 < x) :
    Real.exp (-(⌊w * Real.log x⌋ : ℝ)) * x ^ w ∈ Set.Icc (1 : ℝ) (Real.exp 1) := by
  have hlog_xw : Real.log (x ^ w) = w * Real.log x := Real.log_rpow hx w
  have hpos : 0 < Real.exp (-(⌊w * Real.log x⌋ : ℝ)) * x ^ w :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx w)
  have hfloor_le : (⌊w * Real.log x⌋ : ℝ) ≤ w * Real.log x := Int.floor_le (w * Real.log x)
  have hlt_floor_add : w * Real.log x < (⌊w * Real.log x⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one (w * Real.log x)
  constructor
  · rw [← Real.log_le_log_iff zero_lt_one hpos, Real.log_one,
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hx w).ne',
      Real.log_exp, hlog_xw]
    linarith
  · rw [← Real.log_le_log_iff hpos (Real.exp_pos 1),
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hx w).ne',
      Real.log_exp, Real.log_exp, hlog_xw]
    linarith

/-- For `0 < a ≤ b`, `0 < w`, and `x ∈ [a, b]`, the floor index `⌊w * log x⌋` belongs to
`repairedIndexSet a b w`. -/
theorem floor_mul_log_mem_repairedIndexSet {a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b) :
    ⌊w * Real.log x⌋ ∈ repairedIndexSet a b w := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have h1 : w * Real.log a ≤ w * Real.log x :=
    mul_le_mul_of_nonneg_left (Real.log_le_log ha hx.1) hw.le
  have h2 : w * Real.log x ≤ w * Real.log b :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos hx.2) hw.le
  exact ⟨Int.floor_mono h1, Int.floor_mono h2⟩

/-- **Bounded-interval kernel lower bound**: for `0 < a ≤ b`, `0 < w`, `x ∈ [a, b]`,
`KernelLowerBound χ η`, and bounded `χ` on `(0, ∞)`,
`η ≤ bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (exp (-k) * x ^ w))`. -/
theorem le_bigVeeOn_repairedIndexSet {χ : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    η ≤ bigVeeOn (repairedIndexSet a b w) (fun k ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  let k₀ : ℤ := ⌊w * Real.log x⌋
  have hk₀_mem : k₀ ∈ repairedIndexSet a b w := floor_mul_log_mem_repairedIndexSet ha hw hx
  have hval_mem : Real.exp (-(k₀ : ℝ)) * x ^ w ∈ Set.Icc (1 : ℝ) (Real.exp 1) :=
    exp_neg_floor_mul_rpow_mem_Icc hx_pos
  have hB : BddAbove ((fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) '' repairedIndexSet a b w) :=
    hχ_bdd.bddAbove_image
      (fun k : ℤ ↦ mul_pos (Real.exp_pos (-(k : ℝ))) (Real.rpow_pos_of_pos hx_pos w)) _
  exact (hχ_low.2 _ hval_mem).trans (le_bigVeeOn hB hk₀_mem)

/-- **Bounded-interval kernel absolute lower bound**: under the hypotheses of
`le_bigVeeOn_repairedIndexSet`,
`η ≤ bigVeeOn (repairedIndexSet a b w) (fun k ↦ |χ (exp (-k) * x ^ w)|)`. -/
theorem le_bigVeeOn_repairedIndexSet_abs {χ : ℝ → ℝ} {η a b w x : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hx : x ∈ Set.Icc a b)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    η ≤ bigVeeOn (repairedIndexSet a b w) (fun k ↦ |χ (Real.exp (-(k : ℝ)) * x ^ w)|) := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hB :
      BddAbove ((fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * x ^ w)|) '' repairedIndexSet a b w) :=
    hχ_bdd.bddAbove_abs_image
      (fun k : ℤ ↦ mul_pos (Real.exp_pos (-(k : ℝ))) (Real.rpow_pos_of_pos hx_pos w)) _
  exact (le_bigVeeOn_repairedIndexSet ha hw hx hχ_low hχ_bdd).trans
    (bigVeeOn_mono hB fun _ _ ↦ le_abs_self _)

/-- **Global kernel lower bound**: for any `w : ℝ`, `x > 0`, `KernelLowerBound χ η`, and bounded
`χ` on `(0, ∞)`, `η ≤ bigVee (fun k ↦ χ (exp (-k) * x ^ w))`. -/
theorem le_bigVee_of_kernelLowerBound {χ : ℝ → ℝ} {η : ℝ}
    (w : ℝ) {x : ℝ} (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    η ≤ bigVee (fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) := by
  let k₀ : ℤ := ⌊w * Real.log x⌋
  have hval_mem : Real.exp (-(k₀ : ℝ)) * x ^ w ∈ Set.Icc (1 : ℝ) (Real.exp 1) :=
    exp_neg_floor_mul_rpow_mem_Icc hx
  have hB : BddAbove (Set.range fun k : ℤ ↦ χ (Real.exp (-(k : ℝ)) * x ^ w)) :=
    hχ_bdd.bddAbove_range fun k ↦ mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx w)
  exact (hχ_low.2 _ hval_mem).trans (le_bigVee hB k₀)

/-- **Global kernel absolute lower bound**: for any `w : ℝ`, `x > 0`, `KernelLowerBound χ η`, and
bounded `χ` on `(0, ∞)`, `η ≤ bigVee (fun k ↦ |χ (exp (-k) * x ^ w)|)`. -/
theorem le_bigVee_abs_of_kernelLowerBound {χ : ℝ → ℝ} {η : ℝ}
    (w : ℝ) {x : ℝ} (hx : 0 < x)
    (hχ_low : KernelLowerBound χ η) (hχ_bdd : IsBoundedOnIoi χ) :
    η ≤ bigVee (fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * x ^ w)|) := by
  have hB : BddAbove (Set.range fun k : ℤ ↦ |χ (Real.exp (-(k : ℝ)) * x ^ w)|) :=
    hχ_bdd.bddAbove_abs_range fun k ↦ mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx w)
  exact (le_bigVee_of_kernelLowerBound w hx hχ_low hχ_bdd).trans
    (bigVee_mono hB fun k ↦ le_abs_self _)

end Papers.arxiv_2409_14884
