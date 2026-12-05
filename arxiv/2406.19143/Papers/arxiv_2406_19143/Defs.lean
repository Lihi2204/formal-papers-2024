module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Qi, Rundong Li, Pinghui Wang, Yufang
   Sun, Rui Xing, "QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams",
   arXiv:2406.19143, https://arxiv.org/abs/2406.19143. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Core Definitions for QSketch and Weighted Cardinality Estimation

Foundational definitions and shared probability lemmas for `arXiv:2406.19143`
(*QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams*).

## Main definitions

* `Papers.arxiv_2406_19143.distinctElements`,
  `Papers.arxiv_2406_19143.weightedCardinality`,
  `Papers.arxiv_2406_19143.firstTimestamps`: stream distinct set $N_\Pi^{(t)}$,
  weighted cardinality $C^{(t)}$ (§2, eq. (1)), and first-appearance timestamp set
  $T_s^{(t)}$ (§4.3).
* `Papers.arxiv_2406_19143.quantize`, `Papers.arxiv_2406_19143.clampInt`:
  the QSketch dyadic quantization $y = \lfloor -\log_2 r \rfloor$ (§4.2, eq. `eq:quantization`)
  and truncation $\min(\max(y, r_{\min}), r_{\max})$.
* `Papers.arxiv_2406_19143.expFromUniform`: the hash-to-exponential transform
  $u \mapsto -\ln(u) / w$ (§3.1, §4.2).
* `Papers.arxiv_2406_19143.rrmse`, `Papers.arxiv_2406_19143.aare`:
  Relative Root Mean Square Error and Average Absolute Relative Error (§5.3).

## Main results

* `quantize_eq_iff`, `quantize_antitoneOn`, `quantize_inf'`: exact interval characterization
  and order-reversing commutation of `quantize` with finite minima.
* `map_expFromUniform_uniformMeasure`: pushing forward `uniformMeasure 0 1` by
  `u ↦ -log u / w` yields `expMeasure w`.
* `hasLaw_inf'_expMeasure_of_iIndepFun`: the minimum of independent exponential random
  variables with heterogeneous positive rates $w_i$ follows `expMeasure (∑ w_i)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_19143

/-! ### Section 2: Data Streams and Weighted Cardinality -/

section Stream

variable {α : Type*}

/-- The set $N_\Pi^{(t)}$ of distinct elements observed in the first $t$ arrivals
`stream 0, ..., stream (t - 1)` (§2). -/
def distinctElements [DecidableEq α] (stream : ℕ → α) (t : ℕ) : Finset α :=
  (Finset.range t).image stream

/-- The weighted cardinality $C^{(t)} = \sum_{x \in N_\Pi^{(t)}} w(x)$ after $t$ arrivals
(§2, eq. (1)). -/
def weightedCardinality [DecidableEq α] (stream : ℕ → α) (w : α → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ distinctElements stream t, w x

/-- Predicate asserting that time `t` is the first appearance of `stream t` in `stream`. -/
def IsFirstOccurrence (stream : ℕ → α) (t : ℕ) : Prop :=
  ∀ s < t, stream s ≠ stream t

/-- The set $T_s^{(t)}$ of timestamps `i < t` at which each distinct element first appears
in the stream (§4.3, Theorem 4). -/
def firstTimestamps [DecidableEq α] (stream : ℕ → α) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun i ↦ stream i ∉ distinctElements stream i)

@[simp]
theorem distinctElements_zero [DecidableEq α] (stream : ℕ → α) :
    distinctElements stream 0 = ∅ := by
  simp [distinctElements]

theorem distinctElements_succ [DecidableEq α] (stream : ℕ → α) (t : ℕ) :
    distinctElements stream (t + 1) = insert (stream t) (distinctElements stream t) := by
  simp [distinctElements, Finset.range_add_one]

theorem mem_distinctElements [DecidableEq α] {stream : ℕ → α} {t : ℕ} {x : α} :
    x ∈ distinctElements stream t ↔ ∃ s < t, stream s = x := by
  simp [distinctElements]

theorem distinctElements_mono [DecidableEq α] (stream : ℕ → α) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    distinctElements stream t₁ ⊆ distinctElements stream t₂ :=
  Finset.image_subset_image (Finset.range_mono h)

theorem distinctElements_nonempty_of_pos [DecidableEq α] (stream : ℕ → α) {t : ℕ} (ht : 0 < t) :
    (distinctElements stream t).Nonempty :=
  ⟨stream 0, mem_distinctElements.mpr ⟨0, ht, rfl⟩⟩

theorem isFirstOccurrence_iff_notMem [DecidableEq α] {stream : ℕ → α} {t : ℕ} :
    IsFirstOccurrence stream t ↔ stream t ∉ distinctElements stream t := by
  simp [IsFirstOccurrence, mem_distinctElements]

@[simp]
theorem firstTimestamps_zero [DecidableEq α] (stream : ℕ → α) :
    firstTimestamps stream 0 = ∅ := by
  simp [firstTimestamps]

theorem firstTimestamps_succ_of_mem [DecidableEq α] {stream : ℕ → α} {t : ℕ}
    (h : stream t ∈ distinctElements stream t) :
    firstTimestamps stream (t + 1) = firstTimestamps stream t := by
  simp [firstTimestamps, Finset.range_add_one, Finset.filter_insert, h]

theorem firstTimestamps_succ_of_notMem [DecidableEq α] {stream : ℕ → α} {t : ℕ}
    (h : stream t ∉ distinctElements stream t) :
    firstTimestamps stream (t + 1) = insert t (firstTimestamps stream t) := by
  simp [firstTimestamps, Finset.range_add_one, Finset.filter_insert, h]

theorem mem_firstTimestamps [DecidableEq α] {stream : ℕ → α} {t i : ℕ} :
    i ∈ firstTimestamps stream t ↔ i < t ∧ stream i ∉ distinctElements stream i := by
  simp [firstTimestamps]

theorem notMem_firstTimestamps_self [DecidableEq α] (stream : ℕ → α) (t : ℕ) :
    t ∉ firstTimestamps stream t := by
  simp [firstTimestamps]

@[simp]
theorem weightedCardinality_zero [DecidableEq α] (stream : ℕ → α) (w : α → ℝ) :
    weightedCardinality stream w 0 = 0 := by
  simp [weightedCardinality]

theorem weightedCardinality_succ_of_mem [DecidableEq α] {stream : ℕ → α} (w : α → ℝ) {t : ℕ}
    (h : stream t ∈ distinctElements stream t) :
    weightedCardinality stream w (t + 1) = weightedCardinality stream w t := by
  simp [weightedCardinality, distinctElements_succ, Finset.insert_eq_of_mem h]

theorem weightedCardinality_succ_of_notMem [DecidableEq α] {stream : ℕ → α} (w : α → ℝ) {t : ℕ}
    (h : stream t ∉ distinctElements stream t) :
    weightedCardinality stream w (t + 1) = weightedCardinality stream w t + w (stream t) := by
  simp [weightedCardinality, distinctElements_succ, Finset.sum_insert h, add_comm]

/-- Sum representation of weighted cardinality over the distinct elements $N_\Pi^{(t)}$
(§2, eq. (1)). -/
theorem weightedCardinality_eq_sum [DecidableEq α] (stream : ℕ → α) (w : α → ℝ) (t : ℕ) :
    weightedCardinality stream w t = ∑ x ∈ distinctElements stream t, w x := by
  rfl

/-- The weighted cardinality equals the sum of weights over first-appearance timestamps
$T_s^{(t)}$. -/
theorem weightedCardinality_eq_sum_firstTimestamps [DecidableEq α] (stream : ℕ → α)
    (w : α → ℝ) (t : ℕ) :
    weightedCardinality stream w t = ∑ i ∈ firstTimestamps stream t, w (stream i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : stream t ∈ distinctElements stream t
    · rw [weightedCardinality_succ_of_mem w h, firstTimestamps_succ_of_mem h, ih]
    · rw [weightedCardinality_succ_of_notMem w h, firstTimestamps_succ_of_notMem h,
        Finset.sum_insert (notMem_firstTimestamps_self stream t), ih, add_comm]

theorem weightedCardinality_nonneg [DecidableEq α] (stream : ℕ → α) {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (t : ℕ) :
    0 ≤ weightedCardinality stream w t :=
  Finset.sum_nonneg fun x _ ↦ hw x

theorem weightedCardinality_pos [DecidableEq α] (stream : ℕ → α) {w : α → ℝ}
    (hw : ∀ x, 0 < w x) {t : ℕ} (ht : 0 < t) :
    0 < weightedCardinality stream w t :=
  Finset.sum_pos (fun x _ ↦ hw x) (distinctElements_nonempty_of_pos stream ht)

theorem weightedCardinality_mono [DecidableEq α] (stream : ℕ → α) {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    weightedCardinality stream w t₁ ≤ weightedCardinality stream w t₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (distinctElements_mono stream h) fun x _ _ ↦ hw x

end Stream

/-! ### Section 5.3: Accuracy Metrics (RRMSE and AARE) -/

section Metrics

/-- Relative Root Mean Square Error $\mathrm{RRMSE}(\hat{C}) = \sqrt{\mathbb{E}[(\hat{C}-C)^2]}/C$
(§5.3). -/
def rrmse {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (C_hat : Ω → ℝ) (C : ℝ) : ℝ :=
  Real.sqrt (∫ ω, (C_hat ω - C) ^ 2 ∂P) / C

/-- Average Absolute Relative Error $\mathrm{AARE} = \frac{1}{n} \sum_i |\hat{C}_i - C_i| / |C_i|$
(§5.3). -/
def aare {n : ℕ} (C_hat C : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |C_hat i - C i| / |C i|) / n

/-- For an unbiased square-integrable estimator,
$\mathrm{RRMSE}(\hat{C}) = \sqrt{\mathrm{Var}[\hat{C}]}/C$. -/
theorem rrmse_eq_sqrt_variance_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C_hat : Ω → ℝ} {C : ℝ}
    (hmem : MemLp C_hat 2 P) (hunb : ∫ ω, C_hat ω ∂P = C) :
    rrmse P C_hat C = Real.sqrt (variance C_hat P) / C := by
  rw [rrmse, variance_eq_integral hmem.aemeasurable, hunb]

/-- For an unbiased estimator with positive target $C$, $\mathrm{RRMSE}(\hat{C})$ equals the
standard deviation of the normalized estimator $\hat{C} / C$. -/
theorem rrmse_eq_sqrt_variance_div_target {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C_hat : Ω → ℝ} {C : ℝ}
    (hC : 0 < C) (hmem : MemLp C_hat 2 P) (hunb : ∫ ω, C_hat ω ∂P = C) :
    rrmse P C_hat C = Real.sqrt (variance (fun ω ↦ C_hat ω / C) P) := by
  rw [rrmse_eq_sqrt_variance_div hmem hunb]
  have hvar : variance (fun ω ↦ C_hat ω / C) P = variance C_hat P / C ^ 2 := by
    have hmul : (fun ω ↦ C_hat ω / C) = fun ω ↦ C⁻¹ * C_hat ω := by
      ext ω; ring
    rw [hmul, variance_const_mul, inv_pow, div_eq_inv_mul]
  rw [hvar, Real.sqrt_div (variance_nonneg C_hat P), Real.sqrt_sq hC.le]

end Metrics

/-! ### Section 4.2: Dyadic Quantization and Clamping -/

section Quantize

/-- QSketch dyadic quantization $y = \lfloor -\log_2 r \rfloor$ (§4.2, eq. `eq:quantization`). -/
def quantize (r : ℝ) : ℤ :=
  ⌊-Real.logb 2 r⌋

/-- Truncation of an integer register value to `[rMin, rMax]` (§4.2, Algorithm 2). -/
def clampInt (rMin rMax y : ℤ) : ℤ :=
  min (max y rMin) rMax

@[fun_prop]
theorem measurable_quantize : Measurable quantize := by
  unfold quantize
  have hlogb : Measurable (fun r : ℝ ↦ -Real.logb 2 r) := by
    have heq : (fun r : ℝ ↦ -Real.logb 2 r) = fun r : ℝ ↦ -(Real.log r / Real.log 2) := by
      ext r; rfl
    rw [heq]
    exact (Real.measurable_log.div_const _).neg
  exact Int.measurable_floor.comp hlogb

private lemma logb_two_le_iff {r : ℝ} (hr : 0 < r) (k : ℤ) :
    Real.logb 2 r ≤ (k : ℝ) ↔ r ≤ (2 : ℝ) ^ k := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [Real.logb_le_iff_le_rpow h2 hr, Real.rpow_intCast]

private lemma lt_logb_two_iff {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (k : ℝ) < Real.logb 2 r ↔ (2 : ℝ) ^ k < r := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [Real.lt_logb_iff_rpow_lt h2 hr, Real.rpow_intCast]

/-- `k ≤ quantize r ↔ r ≤ 2^(-k)` for positive `r`. -/
theorem le_quantize_iff {r : ℝ} (hr : 0 < r) (k : ℤ) :
    k ≤ quantize r ↔ r ≤ (2 : ℝ) ^ (-k) := by
  unfold quantize
  rw [Int.le_floor, le_neg]
  simpa only [Int.cast_neg] using logb_two_le_iff hr (-k)

/-- `quantize r ≤ k ↔ 2^(-(k + 1)) < r` for positive `r`. -/
theorem quantize_le_iff {r : ℝ} (hr : 0 < r) (k : ℤ) :
    quantize r ≤ k ↔ (2 : ℝ) ^ (-(k + 1)) < r := by
  unfold quantize
  rw [Int.floor_le_iff, neg_lt]
  have hcast : (-((k : ℝ) + 1)) = ((-(k + 1) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact lt_logb_two_iff hr (-(k + 1))

/-- `k < quantize r ↔ r ≤ 2^(-(k + 1))` for positive `r`. -/
theorem lt_quantize_iff {r : ℝ} (hr : 0 < r) (k : ℤ) :
    k < quantize r ↔ r ≤ (2 : ℝ) ^ (-(k + 1)) := by
  rw [Int.lt_iff_add_one_le, le_quantize_iff hr (k + 1)]

/-- `quantize r < k ↔ 2^(-k) < r` for positive `r`. -/
theorem quantize_lt_iff {r : ℝ} (hr : 0 < r) (k : ℤ) :
    quantize r < k ↔ (2 : ℝ) ^ (-k) < r := by
  rw [← not_le, le_quantize_iff hr k, not_le]

/-- Exact dyadic interval characterization of QSketch quantization (§4.2):
`quantize r = k` iff `2^(-(k + 1)) < r ≤ 2^(-k)`. -/
theorem quantize_eq_iff {r : ℝ} (hr : 0 < r) (k : ℤ) :
    quantize r = k ↔ (2 : ℝ) ^ (-(k + 1)) < r ∧ r ≤ (2 : ℝ) ^ (-k) := by
  rw [le_antisymm_iff, quantize_le_iff hr k, le_quantize_iff hr k]

/-- `quantize` is antitone on `(0, ∞)`. -/
theorem quantize_antitoneOn : AntitoneOn quantize (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold quantize
  apply Int.floor_mono
  rw [neg_le_neg_iff]
  exact Real.logb_le_logb_of_le (by norm_num) ha hab

/-- Quantization maps a finite minimum of positive reals to the finite maximum of their
quantized values. -/
theorem quantize_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    quantize (s.inf' hs f) = s.sup' hs (fun i ↦ quantize (f i)) := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hmin]
    exact Finset.le_sup' (fun i ↦ quantize (f i)) hi₀
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact quantize_antitoneOn (Finset.lt_inf'_iff hs |>.mpr hf) (hf i hi)
      (Finset.inf'_le f hi)

/-- Lower bound relating `2^(-(quantize r + 1))` to `r / 2` for `r > 0`. -/
theorem half_le_zpow_neg_quantize_add_one {r : ℝ} (hr : 0 < r) :
    r / 2 ≤ (2 : ℝ) ^ (-(quantize r + 1)) := by
  have hle : r ≤ (2 : ℝ) ^ (-quantize r) := (le_quantize_iff hr (quantize r)).mp le_rfl
  have hpow : (2 : ℝ) ^ (-(quantize r + 1)) = (2 : ℝ) ^ (-quantize r) / 2 := by
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
  rw [hpow]
  linarith

/-- Strict upper bound `2^(-(quantize r + 1)) < r` for `r > 0`. -/
theorem zpow_neg_quantize_add_one_lt {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (-(quantize r + 1)) < r :=
  (quantize_le_iff hr (quantize r)).mp le_rfl

theorem clampInt_le_max (rMin rMax y : ℤ) : clampInt rMin rMax y ≤ rMax :=
  min_le_right _ _

theorem clampInt_le_max_left (rMin rMax y : ℤ) : clampInt rMin rMax y ≤ max y rMin :=
  min_le_left _ _

theorem le_clampInt_of_le {rMin rMax : ℤ} (h : rMin ≤ rMax) (y : ℤ) :
    rMin ≤ clampInt rMin rMax y :=
  le_min (le_max_right y rMin) h

theorem le_clampInt_of_le_of_le {rMin rMax y z : ℤ} (hy : z ≤ y) (hmax : z ≤ rMax) :
    z ≤ clampInt rMin rMax y :=
  le_min (le_max_of_le_left hy) hmax

theorem clampInt_eq_min_iff {rMin rMax y : ℤ} (h : rMin < rMax) :
    clampInt rMin rMax y = rMin ↔ y ≤ rMin := by
  unfold clampInt
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    have : rMin < min (max y rMin) rMax := lt_min (lt_max_of_lt_left hlt) h
    omega
  · intro hy
    rw [max_eq_right hy, min_eq_left h.le]

theorem clampInt_eq_max_iff {rMin rMax y : ℤ} (h : rMin < rMax) :
    clampInt rMin rMax y = rMax ↔ rMax ≤ y := by
  unfold clampInt
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    have : min (max y rMin) rMax < rMax := lt_of_le_of_lt (min_le_left _ _) (max_lt hlt h)
    omega
  · intro hy
    rw [max_eq_left (h.le.trans hy), min_eq_right hy]

theorem clampInt_eq_of_mem_Ioo {rMin rMax y r : ℤ} (h1 : rMin < r) (h2 : r < rMax) :
    clampInt rMin rMax y = r ↔ y = r := by
  unfold clampInt
  constructor
  · intro heq
    by_cases hlo : y ≤ rMin
    · rw [max_eq_right hlo, min_eq_left (h1.trans h2).le] at heq; omega
    · by_cases hhi : rMax ≤ y
      · rw [max_eq_left ((h1.trans h2).le.trans hhi), min_eq_right hhi] at heq; omega
      · push Not at hlo hhi
        rw [max_eq_left hlo.le, min_eq_left hhi.le] at heq
        exact heq
  · intro hy
    rw [hy, max_eq_left h1.le, min_eq_left h2.le]

theorem clampInt_mono (rMin rMax : ℤ) : Monotone (clampInt rMin rMax) := by
  intro a b hab
  unfold clampInt
  exact min_le_min_right rMax (max_le_max_right rMin hab)

theorem clampInt_eq_min_of_le {rMin rMax y : ℤ} (h : rMin ≤ rMax) (hy : y ≤ rMin) :
    clampInt rMin rMax y = rMin := by
  simp [clampInt, max_eq_right hy, min_eq_left h]

theorem clampInt_eq_max_of_le {rMin rMax y : ℤ} (h : rMin ≤ rMax) (hy : rMax ≤ y) :
    clampInt rMin rMax y = rMax := by
  simp [clampInt, max_eq_left (h.trans hy), min_eq_right hy]

theorem clampInt_eq_self {rMin rMax y : ℤ} (h1 : rMin ≤ y) (h2 : y ≤ rMax) :
    clampInt rMin rMax y = y := by
  simp [clampInt, max_eq_left h1, min_eq_left h2]

theorem clampInt_max (rMin rMax a b : ℤ) :
    clampInt rMin rMax (max a b) = max (clampInt rMin rMax a) (clampInt rMin rMax b) :=
  (clampInt_mono rMin rMax).map_max

theorem clampInt_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (rMin rMax : ℤ) (f : ι → ℤ) :
    clampInt rMin rMax (s.sup' hs f) = s.sup' hs (fun i ↦ clampInt rMin rMax (f i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, clampInt_max, ih]

end Quantize

/-! ### Uniform-to-Exponential Transform and Heterogeneous Exponential Minima -/

section ExponentialTools

/-- Hash-to-exponential transform $r(u) = -\ln(u) / w$ (§3.1, §4.2). -/
def expFromUniform (w u : ℝ) : ℝ :=
  -Real.log u / w

@[fun_prop]
theorem measurable_expFromUniform (w : ℝ) : Measurable (expFromUniform w) :=
  (Real.measurable_log.neg).div_const w

/-- For any rate `r`, `expMeasure r = gammaMeasure 1 r`. -/
theorem expMeasure_eq_gammaMeasure_one (r : ℝ) : expMeasure r = gammaMeasure 1 r := by
  have hpdf : exponentialPDF r = gammaPDF 1 r := by
    funext x
    rw [exponentialPDF_eq, gammaPDF_eq]
    by_cases hx : 0 ≤ x
    · simp [hx, Real.Gamma_one]
    · simp [hx]
  rw [TauCeti.Probability.expMeasure_eq_withDensity, gammaMeasure, hpdf]

/-- Pushing forward the standard uniform distribution on `(0, 1]` by `u ↦ -log u / w`
yields the exponential distribution `expMeasure w` (§3.1). -/
theorem map_expFromUniform_uniformMeasure {w : ℝ} (hw : 0 < w) :
    (TauCeti.Probability.uniformMeasure 0 1).map (expFromUniform w) = expMeasure w := by
  have hprob_u : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob_map : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure 0 1).map (expFromUniform w)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_expFromUniform w).aemeasurable).mpr hprob_u
  have hprob_e : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_expFromUniform w) measurableSet_Iic]
  have hmeas_e : expMeasure w (Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - exp (-(w * x)) else 0) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hw x]
  rw [hmeas_e]
  have hsub : (TauCeti.Probability.uniformMeasure 0 1) (expFromUniform w ⁻¹' Iic x) =
      (TauCeti.Probability.uniformMeasure 0 1) (expFromUniform w ⁻¹' Iic x ∩ Ioc 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    simp [Measure.restrict_apply (measurableSet_Iic.preimage (measurable_expFromUniform w))]
  rw [hsub]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have hset : expFromUniform w ⁻¹' Iic x ∩ Ioc 0 1 = Icc (exp (-(w * x))) 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc, expFromUniform]
      constructor
      · rintro ⟨hle, hu0, hu1⟩
        refine ⟨?_, hu1⟩
        have h1 : -Real.log u ≤ x * w := (div_le_iff₀ hw).mp hle
        have h2 : -(w * x) ≤ Real.log u := by linarith
        exact (Real.le_log_iff_exp_le hu0).mp h2
      · rintro ⟨hle, hu1⟩
        have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hle
        refine ⟨?_, hu0, hu1⟩
        rw [div_le_iff₀ hw]
        have h2 : -(w * x) ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hle
        linarith
    rw [hset, TauCeti.Probability.uniformMeasure_eq_smul]
    have hexp_pos : 0 < exp (-(w * x)) := Real.exp_pos _
    have hinter : Icc (exp (-(w * x))) 1 ∩ Ioc 0 1 = Icc (exp (-(w * x))) 1 := by
      ext u
      simp only [mem_inter_iff, mem_Icc, mem_Ioc, and_iff_left_iff_imp]
      intro ⟨h1, h2⟩
      exact ⟨lt_of_lt_of_le hexp_pos h1, h2⟩
    simp [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
  · rw [ite_eq_right hx]
    have hset : expFromUniform w ⁻¹' Iic x ∩ Ioc 0 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false,
        not_and, expFromUniform]
      intro hle hu0 hu1
      have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
      have hnonneg : 0 ≤ -Real.log u / w := div_nonneg (neg_nonneg.mpr hlog) hw.le
      linarith
    simp [hset]

/-- If `h` is uniform on `(0, 1]` and `w > 0`, then `-log h / w` follows `expMeasure w`. -/
theorem hasLaw_expFromUniform_of_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℝ} {w : ℝ} (hw : 0 < w)
    (hh : HasLaw h (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ expFromUniform w (h ω)) (expMeasure w) P where
  aemeasurable := (measurable_expFromUniform w).comp_aemeasurable hh.aemeasurable
  map_eq := by
    change Measure.map (expFromUniform w ∘ h) P = expMeasure w
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_expFromUniform w).aemeasurable
      hh.aemeasurable, hh.map_eq, map_expFromUniform_uniformMeasure hw]

private lemma measurable_finset_inf' {κ : Type*} (u : Finset κ) (hu : u.Nonempty) :
    Measurable (fun f : κ → ℝ ↦ u.inf' hu f) := by
  classical
  induction hu using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using measurable_pi_apply b
  | cons b s hbs hs ih =>
    have heq : (fun f : κ → ℝ ↦ (Finset.cons b s hbs).inf' (Finset.cons_nonempty hbs) f) =
        fun f : κ → ℝ ↦ min (f b) (s.inf' hs f) := by
      ext f
      exact Finset.inf'_cons (f := f) hs
    rw [heq]
    exact (measurable_pi_apply b).min ih

/-- The minimum of independent exponential random variables with positive rates `w i`
follows the exponential distribution whose rate is the sum `∑ i ∈ s, w i` (§3.1). -/
theorem hasLaw_inf'_expMeasure_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {w : ι → ℝ}
    (hindep : iIndepFun X P) {s : Finset ι} (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) (hlaw : ∀ i ∈ s, HasLaw (X i) (expMeasure (w i)) P) :
    HasLaw (fun ω ↦ s.inf' hs (fun i ↦ X i ω)) (expMeasure (∑ i ∈ s, w i)) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hlaw a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hwa : 0 < w a := hw a (Finset.mem_cons_self a t)
    have hwt : ∀ i ∈ t, 0 < w i := fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)
    have hlaw_a : HasLaw (X a) (expMeasure (w a)) P := hlaw a (Finset.mem_cons_self a t)
    have hlaw_t : HasLaw (fun ω ↦ t.inf' ht (fun i ↦ X i ω)) (expMeasure (∑ i ∈ t, w i)) P :=
      ih hwt (fun i hi ↦ hlaw i (Finset.mem_cons_of_mem hi))
    have hsum_pos : 0 < ∑ i ∈ t, w i := Finset.sum_pos hwt ht
    have hindep_at : IndepFun (X a) (fun ω ↦ t.inf' ht (fun i ↦ X i ω)) P := by
      have hfin : iIndepFun (fun (i : Finset.cons a t ha) ↦ X i.1) P :=
        hindep.precomp Subtype.val_injective
      let S : Finset (Finset.cons a t ha) :=
        Finset.univ.filter (fun i ↦ i.1 = a)
      let T : Finset (Finset.cons a t ha) :=
        Finset.univ.filter (fun i ↦ i.1 ∈ t)
      have hST : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro i hiS hiT
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiT
        exact ha (hiS ▸ hiT)
      have hmeas_c : ∀ i : Finset.cons a t ha, AEMeasurable (X i.1) P :=
        fun i ↦ (hlaw i.1 i.2).aemeasurable
      have h1 := hfin.indepFun_finset₀ S T hST hmeas_c
      have hmemS : (⟨a, Finset.mem_cons_self a t⟩ : Finset.cons a t ha) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hmeas_l : Measurable (fun f : S → ℝ ↦ f ⟨⟨a, Finset.mem_cons_self a t⟩, hmemS⟩) :=
        measurable_pi_apply _
      have hmemT : ∀ i : t, (⟨i.1, Finset.mem_cons_of_mem i.2⟩ : Finset.cons a t ha) ∈ T :=
        fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
      have hmeas_r : Measurable (fun (f : T → ℝ) (i : t) ↦
          f ⟨⟨i.1, Finset.mem_cons_of_mem i.2⟩, hmemT i⟩) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply _
      have hcomp := h1.comp hmeas_l hmeas_r
      have hmeas_inf : Measurable (fun f : t → ℝ ↦
          (Finset.univ : Finset t).inf' (Finset.univ_nonempty_iff.mpr ht.to_subtype) f) :=
        measurable_finset_inf' Finset.univ (Finset.univ_nonempty_iff.mpr ht.to_subtype)
      have hres := hcomp.comp measurable_id hmeas_inf
      have hfun_eq : (fun ω ↦ (Finset.univ : Finset t).inf'
            (Finset.univ_nonempty_iff.mpr ht.to_subtype) (fun i : t ↦ X i.1 ω)) =
          fun ω ↦ t.inf' ht (fun i ↦ X i ω) := by
        ext ω
        apply le_antisymm
        · exact Finset.le_inf' ht _ fun i hi ↦
            Finset.inf'_le (fun j : t ↦ X j.1 ω) (Finset.mem_univ ⟨i, hi⟩)
        · exact Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le (fun i ↦ X i ω) j.2
      simpa only [Function.comp_def, id_eq, hfun_eq] using hres
    have hmin := TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun
      hwa hsum_pos hindep_at hlaw_a hlaw_t
    have hcons_inf : (fun ω ↦ (Finset.cons a t ha).inf' (Finset.cons_nonempty ha)
        (fun i ↦ X i ω)) = fun ω ↦ min (X a ω) (t.inf' ht (fun i ↦ X i ω)) := by
      ext ω
      exact Finset.inf'_cons (f := fun i ↦ X i ω) ht
    rw [hcons_inf, Finset.sum_cons]
    exact hmin

end ExponentialTools

end Papers.arxiv_2406_19143
