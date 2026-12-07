module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v2), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18252.RunLength
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Expected Tracking Length, Meta-Distribution, and Unconditional Tracking Probability
(`arXiv:2411.18252`)

Expected burst counts, expected tracking length, tracking meta-distribution, and unconditional
tracking probability from Section III and Appendix E of Gourab Ghatak, *Target Tracking:
Statistics of Successive Successful Target Detection in Automotive Radar Networks*
(`arXiv:2411.18252v2`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without external megatheorem axioms or unproven conjecture hypotheses.

1. **Expected number of overlapping tracking events and expected tracking length**:
   We prove that the expected number of overlapping length-$\nu$ bursts is $(T - \nu + 1) p^\nu$
   conditionally and $(T - \nu + 1) \zeta(\nu)$ unconditionally. We formalize
   `paperExpectedTrackingLength`, the Appendix E telescoping identity, the expectation of
   `initialRunLength` ($\sum_{l=1}^T \zeta(l)$) and its $T \to \infty$ limit
   $\sum_{l=1}^\infty \zeta(l)$, the exact tail-sum expectation $\mathbb{E}[L] =
   \sum_{\nu=1}^T F_L(\nu)$ and $\mathbb{E}[L] = \sum_{\nu=1}^T P_{\mathrm{t}}(\nu)$ for
   `maxRunLength`, and strict comparison theorems showing that $\mathbb{E}[L]$ strictly exceeds
   `paperExpectedTrackingLength` whenever $T \ge 1$ and $\zeta(T + 1) > 0$.
2. **Tracking meta-distribution and unconditional tracking probability**:
   We define `trackingMetaDist` ($\mathcal{M}_B(\nu, \beta)$) and `trackingProb` ($P_{\mathrm{t}}$),
   prove `deMoivreCCDF T ν p = trackingProb T ν (fun k ↦ p ^ k)`, and integrate over
   $P_{\mathrm{d}}$ to obtain $\mathbb{E}[F_L(\nu)] = P_{\mathrm{t}}$ and unit-interval bounds.

## Main declarations

- `Papers.arxiv_2411_18252.expected_overlappingBurstCount`,
  `Papers.arxiv_2411_18252.integral_expected_overlappingBurstCount`,
  `Papers.arxiv_2411_18252.paperExpectedTrackingLength`,
  `Papers.arxiv_2411_18252.sum_mul_pow_mul_one_sub_eq`,
  `Papers.arxiv_2411_18252.integral_sum_mul_pow_mul_one_sub_eq`,
  `Papers.arxiv_2411_18252.expected_initialRunLength`,
  `Papers.arxiv_2411_18252.integral_expected_initialRunLength`,
  `Papers.arxiv_2411_18252.tendsto_sum_moments_atTop`,
  `Papers.arxiv_2411_18252.expected_maxRunLength_eq_sum_deMoivreCCDF`,
  `Papers.arxiv_2411_18252.integral_expected_maxRunLength_eq_sum_trackingProb`,
  `Papers.arxiv_2411_18252.paperExpectedTrackingLength_lt_expected_maxRunLength`,
  `Papers.arxiv_2411_18252.integral_paperExpectedTrackingLength_lt_expected_maxRunLength`.
- `Papers.arxiv_2411_18252.trackingMetaDist`, `Papers.arxiv_2411_18252.trackingProb`,
  `Papers.arxiv_2411_18252.deMoivreCCDF_eq_trackingProb`,
  `Papers.arxiv_2411_18252.integral_deMoivreCCDF_eq_trackingProb`,
  `Papers.arxiv_2411_18252.trackingProb_term_counts_nineteen_nine`,
  `Papers.arxiv_2411_18252.trackingProb_bounds_of_unit_interval`.

## Source correspondence

- Section III, Theorem 2 (`\label{prop:burstproperty}`, `main.tex`,
  lines 349–355), Corollary 1 (lines 357–359), & Appendix E (`\label{app:burst}`, lines 694–711):
  `expected_overlappingBurstCount`, `integral_expected_overlappingBurstCount`,
  `paperExpectedTrackingLength`, `sum_mul_pow_mul_one_sub_eq`, `expected_initialRunLength`,
  `tendsto_sum_moments_atTop`, `expected_maxRunLength_eq_sum_deMoivreCCDF`,
  `integral_expected_maxRunLength_eq_sum_trackingProb`,
  `paperExpectedTrackingLength_lt_expected_maxRunLength`.
- Section III, Meta-Distribution & Theorem 3 (`\label{theo:cond_ccdf_burst}`,
  Eq. `\label{eq:blockprob}`, lines 361–385): `trackingMetaDist`, `trackingProb`,
  `deMoivreCCDF_eq_trackingProb`, `integral_deMoivreCCDF_eq_trackingProb`,
  `trackingProb_bounds_of_unit_interval`.

## Formalization Notes

- In Theorem 2 (`\label{prop:burstproperty}`, `main.tex:350`,
  `arXiv:2411.18252v2`) and Appendix E (`\label{app:burst}`, lines 706–711), the paper writes
  $\mathbb{E}[L] = \sum_{l=1}^T \zeta(l) - T \zeta(T + 1)$ by evaluating
  $\mathbb{E}[\sum_{l=0}^T l P_{\mathrm{d}}^l (1 - P_{\mathrm{d}})]$. For the initial run length
  starting at slot $0$ (`initialRunLength`), the boundary mass at $l = T$ is $P_{\mathrm{d}}^T$
  rather than $P_{\mathrm{d}}^T (1 - P_{\mathrm{d}})$, giving $\sum_{l=1}^T \zeta(l)$
  (`expected_initialRunLength`). For the maximum run length $L$ over the $T$-slot block
  (`maxRunLength`, line 270), the exact expectation is
  $\mathbb{E}[L] = \sum_{\nu=1}^T \mathbb{E}[F_L(\nu)] = \sum_{\nu=1}^T P_{\mathrm{t}}(\nu)$
  (`expected_maxRunLength_eq_sum_deMoivreCCDF`,
  `integral_expected_maxRunLength_eq_sum_trackingProb`),
  which strictly exceeds $\sum_{l=1}^T \zeta(l) - T \zeta(T + 1)$ whenever $T \ge 1$ and
  $\zeta(T + 1) > 0$ (`paperExpectedTrackingLength_lt_expected_maxRunLength`,
  `expected_maxRunLength_one`, `integral_paperExpectedTrackingLength_lt_expected_maxRunLength`).
-/

public section

namespace Papers.arxiv_2411_18252

open scoped BigOperators
open MeasureTheory

/-! ### Section 3: Expected Number of Overlapping Tracking Events and Expected Tracking Length -/

/-- The conditional expected number of overlapping length-$\nu$ tracking bursts in a $T$-slot block
($\nu \le T$) with per-slot detection probability $p$ equals $(T - \nu + 1) p^\nu$. -/
theorem expected_overlappingBurstCount {T ν : ℕ} (hT : ν ≤ T) (p : ℝ) :
    (∑ ω : Fin T → Bool, slotConfigProb p ω * (overlappingBurstCount ω ν : ℝ)) =
      ((T - ν + 1 : ℕ) : ℝ) * p ^ ν := by
  simp_rw [overlappingBurstCount_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm :
      ∀ t ∈ Finset.range (T + 1 - ν),
        (∑ ω : Fin T → Bool,
          slotConfigProb p ω * (if hasBurstAt T ω t ν then (1 : ℝ) else 0)) = p ^ ν := by
    intro t ht; rw [Finset.mem_range] at ht
    have hprob := slotEventProb_hasBurstAt p (T := T) (t := t) (ν := ν) (by omega)
    rw [slotEventProb_def] at hprob; rw [← hprob]
    refine Finset.sum_congr rfl (fun ω _ ↦ ?_)
    by_cases hb : hasBurstAt T ω t ν
    · simp only [Set.mem_ofPred_eq, hb, ↓reduceIte, mul_one]
    · simp only [Set.mem_ofPred_eq, hb, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.sub_add_comm hT]

/-- The unconditional expected number of overlapping length-$\nu$ tracking bursts across all
network realizations equals $\int (T - \nu + 1) P_{\mathrm{d}}^\nu \,\mathrm{d}\mu =
(T - \nu + 1) \zeta(\nu)$ where $\zeta(\nu) = \mathbb{E}[P_{\mathrm{d}}^\nu]$. -/
theorem integral_expected_overlappingBurstCount {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (ζ : ℕ → ℝ) {T ν : ℕ} (hT : ν ≤ T)
    (hζ : ζ ν = ∫ x, P_d x ^ ν ∂μ) :
    (∫ x, (∑ ω : Fin T → Bool,
        slotConfigProb (P_d x) ω * (overlappingBurstCount ω ν : ℝ)) ∂μ) =
      ((T - ν + 1 : ℕ) : ℝ) * ζ ν ∧
      (∫ x, ((T - ν + 1 : ℕ) : ℝ) * P_d x ^ ν ∂μ) = ((T - ν + 1 : ℕ) : ℝ) * ζ ν := by
  simp_rw [expected_overlappingBurstCount hT, integral_const_mul, hζ]
  exact ⟨trivial, trivial⟩

/-- The truncated geometric moment expression $\sum_{l=1}^T \zeta(l) - T \zeta(T + 1)$ arising
from the telescoping sum $\sum_{l=0}^T l P_{\mathrm{d}}^l (1 - P_{\mathrm{d}})$. -/
def paperExpectedTrackingLength (T : ℕ) (ζ : ℕ → ℝ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 T, ζ l) - (T : ℝ) * ζ (T + 1)

theorem paperExpectedTrackingLength_def (T : ℕ) (ζ : ℕ → ℝ) :
    paperExpectedTrackingLength T ζ = (∑ l ∈ Finset.Icc 1 T, ζ l) - (T : ℝ) * ζ (T + 1) := by
  unfold paperExpectedTrackingLength; rfl

@[simp, grind =]
theorem paperExpectedTrackingLength_apply (T : ℕ) (ζ : ℕ → ℝ) :
    paperExpectedTrackingLength T ζ = (∑ l ∈ Finset.Icc 1 T, ζ l) - (T : ℝ) * ζ (T + 1) := by
  unfold paperExpectedTrackingLength; rfl

/-- Telescoping polynomial identity $\sum_{l=0}^T l p^l (1 - p) = \sum_{l=1}^T p^l - T p^{T+1}$. -/
theorem sum_mul_pow_mul_one_sub_eq (T : ℕ) (p : ℝ) :
    (∑ l ∈ Finset.range (T + 1), (l : ℝ) * p ^ l * (1 - p)) =
      (∑ l ∈ Finset.Icc 1 T, p ^ l) - (T : ℝ) * p ^ (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), pow_succ p (T + 1)]
    push_cast; ring

/-- Integrating $\sum_{l=0}^T l P_{\mathrm{d}}^l (1 - P_{\mathrm{d}})$ against $\mu$ yields
`paperExpectedTrackingLength T ζ` when $\zeta(l) = \int P_{\mathrm{d}}^l \,\mathrm{d}\mu$. -/
theorem integral_sum_mul_pow_mul_one_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (ζ : ℕ → ℝ) (T : ℕ)
    (h_int : ∀ l ≤ T + 1, Integrable (fun x ↦ P_d x ^ l) μ)
    (hζ : ∀ l ≤ T + 1, ζ l = ∫ x, P_d x ^ l ∂μ) :
    (∫ x, (∑ l ∈ Finset.range (T + 1), (l : ℝ) * P_d x ^ l * (1 - P_d x)) ∂μ) =
      paperExpectedTrackingLength T ζ := by
  simp_rw [sum_mul_pow_mul_one_sub_eq T]
  have hint_sum : Integrable (fun x ↦ ∑ l ∈ Finset.Icc 1 T, P_d x ^ l) μ :=
    integrable_finsetSum _ (fun l hl ↦ h_int l (by rw [Finset.mem_Icc] at hl; omega))
  have hint_last : Integrable (fun x ↦ (T : ℝ) * P_d x ^ (T + 1)) μ :=
    (h_int (T + 1) (le_refl _)).const_mul (T : ℝ)
  rw [integral_sub hint_sum hint_last, integral_finsetSum _
    (fun l hl ↦ h_int l (by rw [Finset.mem_Icc] at hl; omega)),
    integral_const_mul, paperExpectedTrackingLength_def, ← hζ (T + 1) (le_refl _)]
  congr 1; refine Finset.sum_congr rfl (fun l hl ↦ ?_)
  rw [Finset.mem_Icc] at hl; exact (hζ l (by omega)).symm

/-- The conditional expectation of the initial consecutive success run length `initialRunLength`
starting at slot $0$ equals $\sum_{l=1}^T p^l$. -/
theorem expected_initialRunLength (T : ℕ) (p : ℝ) :
    (∑ ω : Fin T → Bool, slotConfigProb p ω * (initialRunLength ω : ℝ)) =
      ∑ l ∈ Finset.Icc 1 T, p ^ l := by
  rw [expected_nat_eq_sum_tail p initialRunLength initialRunLength_le]
  refine Finset.sum_congr rfl (fun l hl ↦ ?_)
  rw [Finset.mem_Icc] at hl
  have hset : {ω : Fin T → Bool | l ≤ initialRunLength ω} = {ω | hasBurstAt T ω 0 l} := by
    ext ω; exact le_initialRunLength_iff ω l
  rw [hset, slotEventProb_hasBurstAt p (by omega : 0 + l ≤ T)]

/-- The unconditional expectation of the initial consecutive success run length `initialRunLength`
averaged across network realizations equals $\sum_{l=1}^T \zeta(l)$. -/
theorem integral_expected_initialRunLength {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (ζ : ℕ → ℝ) (T : ℕ)
    (h_int : ∀ l ∈ Finset.Icc 1 T, Integrable (fun x ↦ P_d x ^ l) μ)
    (hζ : ∀ l ∈ Finset.Icc 1 T, ζ l = ∫ x, P_d x ^ l ∂μ) :
    (∫ x, (∑ ω : Fin T → Bool,
        slotConfigProb (P_d x) ω * (initialRunLength ω : ℝ)) ∂μ) =
      ∑ l ∈ Finset.Icc 1 T, ζ l := by
  simp_rw [expected_initialRunLength T]; rw [integral_finsetSum _ h_int]
  exact Finset.sum_congr rfl (fun l hl ↦ (hζ l hl).symm)

/-- As $T \to \infty$, the partial moment sum $\sum_{l=1}^T \zeta(l)$ converges to the infinite
series $\sum_{l=1}^\infty \zeta(l) = \sum_{k=0}^\infty \zeta(k + 1)$ for any summable moment
sequence. -/
theorem tendsto_sum_moments_atTop {ζ : ℕ → ℝ}
    (h_sum : Summable (fun l : ℕ ↦ ζ (l + 1))) :
    Filter.Tendsto (fun T : ℕ ↦ ∑ l ∈ Finset.Icc 1 T, ζ l)
      Filter.atTop (nhds (∑' l : ℕ, ζ (l + 1))) := by
  simp_rw [sum_Icc_one_eq_sum_range]; exact h_sum.hasSum.tendsto_sum_nat

/-- Exact tail-sum formula for the conditional expectation of the maximum consecutive run length $L$
(`maxRunLength`): $\mathbb{E}[L \mid P_{\mathrm{d}} = p] = \sum_{\nu=1}^T F_L(\nu)$. -/
theorem expected_maxRunLength_eq_sum_deMoivreCCDF (T : ℕ) (p : ℝ) :
    (∑ ω : Fin T → Bool, slotConfigProb p ω * (maxRunLength ω : ℝ)) =
      ∑ ν ∈ Finset.Icc 1 T, deMoivreCCDF T ν p := by
  rw [expected_nat_eq_sum_tail p maxRunLength maxRunLength_le]
  refine Finset.sum_congr rfl (fun ν hν ↦ ?_)
  rw [Finset.mem_Icc] at hν; exact slotEventProb_le_maxRunLength_eq_deMoivreCCDF hν.1 hν.2 p

/-- For $p \in [0, 1]$, the conditional expectation of the initial consecutive run length
$\sum_{l=1}^T p^l$ is bounded above by the conditional expectation of the maximum consecutive run
length $L$. -/
theorem expected_initialRunLength_le_expected_maxRunLength {T : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ l ∈ Finset.Icc 1 T, p ^ l) ≤
      ∑ ω : Fin T → Bool, slotConfigProb p ω * (maxRunLength ω : ℝ) := by
  rw [← expected_initialRunLength T p]
  exact Finset.sum_le_sum (fun ω _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (initialRunLength_le_maxRunLength ω))
      (slotConfigProb_nonneg hp₀ hp₁ ω))

/-- For every block length $T \ge 1$ and detection probability $p \in (0, 1]$, the true conditional
expected maximum run length $\mathbb{E}[L \mid P_{\mathrm{d}} = p]$ strictly exceeds
`paperExpectedTrackingLength T (fun l ↦ p ^ l)` by at least $T p^{T+1} > 0$. -/
theorem paperExpectedTrackingLength_lt_expected_maxRunLength {T : ℕ} (hT : 1 ≤ T)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    paperExpectedTrackingLength T (fun l ↦ p ^ l) <
      ∑ ω : Fin T → Bool, slotConfigProb p ω * (maxRunLength ω : ℝ) := by
  have hpos : 0 < (T : ℝ) * p ^ (T + 1) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hp₀ (T + 1))
  have hlt : paperExpectedTrackingLength T (fun l ↦ p ^ l) < ∑ l ∈ Finset.Icc 1 T, p ^ l := by
    rw [paperExpectedTrackingLength_def]; linarith
  exact lt_of_lt_of_le hlt (expected_initialRunLength_le_expected_maxRunLength hp₀.le hp₁)

/-- For $T = 1$, the true conditional expected tracking length is $p$, whereas
`paperExpectedTrackingLength 1 (fun l ↦ p ^ l)` equals $p - p^2$. -/
theorem expected_maxRunLength_one (p : ℝ) :
    (∑ ω : Fin 1 → Bool, slotConfigProb p ω * (maxRunLength ω : ℝ)) = p ∧
      paperExpectedTrackingLength 1 (fun l ↦ p ^ l) = p - p ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [expected_maxRunLength_eq_sum_deMoivreCCDF, Finset.Icc_self, Finset.sum_singleton,
      deMoivreCCDF_self (le_refl 1) p, pow_one]
  · rw [paperExpectedTrackingLength_def, Finset.Icc_self, Finset.sum_singleton]; ring

/-- Across network realizations on $(\Omega, \mu)$ with $P_{\mathrm{d}}(\omega) \in [0, 1]$ and
$\zeta(l) = \int P_{\mathrm{d}}^l \,\mathrm{d}\mu$, whenever $T \ge 1$ and $\zeta(T + 1) > 0$,
`paperExpectedTrackingLength T ζ` is strictly smaller than the unconditional expected maximum run
length $\mathbb{E}[L]$. -/
theorem integral_paperExpectedTrackingLength_lt_expected_maxRunLength {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (P_d : Ω → ℝ) (ζ : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T)
    (h_bdd : ∀ x, 0 ≤ P_d x ∧ P_d x ≤ 1)
    (h_int_pow : ∀ l ≤ T + 1, Integrable (fun x ↦ P_d x ^ l) μ)
    (h_int_max : Integrable (fun x ↦
      ∑ ω : Fin T → Bool, slotConfigProb (P_d x) ω * (maxRunLength ω : ℝ)) μ)
    (hζ : ∀ l ≤ T + 1, ζ l = ∫ x, P_d x ^ l ∂μ)
    (hζ_pos : 0 < ζ (T + 1)) :
    paperExpectedTrackingLength T ζ <
      ∫ x, (∑ ω : Fin T → Bool, slotConfigProb (P_d x) ω * (maxRunLength ω : ℝ)) ∂μ := by
  have hpos : 0 < (T : ℝ) * ζ (T + 1) := mul_pos (Nat.cast_pos.mpr (by omega)) hζ_pos
  have hlt : paperExpectedTrackingLength T ζ < ∑ l ∈ Finset.Icc 1 T, ζ l := by
    rw [paperExpectedTrackingLength_def]; linarith
  have hle :
      (∑ l ∈ Finset.Icc 1 T, ζ l) ≤
        ∫ x, (∑ ω : Fin T → Bool, slotConfigProb (P_d x) ω * (maxRunLength ω : ℝ)) ∂μ := by
    have hint_Icc : ∀ l ∈ Finset.Icc 1 T, Integrable (fun x ↦ P_d x ^ l) μ :=
      fun l hl ↦ h_int_pow l (by rw [Finset.mem_Icc] at hl; omega)
    have hζ_Icc : ∀ l ∈ Finset.Icc 1 T, ζ l = ∫ x, P_d x ^ l ∂μ :=
      fun l hl ↦ hζ l (by rw [Finset.mem_Icc] at hl; omega)
    rw [← integral_expected_initialRunLength μ P_d ζ T hint_Icc hζ_Icc]
    have hint_init : Integrable (fun x ↦
        ∑ ω : Fin T → Bool, slotConfigProb (P_d x) ω * (initialRunLength ω : ℝ)) μ := by
      simp_rw [expected_initialRunLength T]; exact integrable_finsetSum _ hint_Icc
    refine integral_mono hint_init h_int_max (fun x ↦ ?_)
    dsimp only; rw [expected_initialRunLength T (P_d x)]
    exact expected_initialRunLength_le_expected_maxRunLength (h_bdd x).1 (h_bdd x).2
  exact lt_of_lt_of_le hlt hle

/-! ### Section 4: Meta-Distribution and Unconditional Tracking Probability -/

/-- The meta-distribution $\mathcal{M}_B(\nu, \beta) = \mathbb{P}(F_L(\nu) \ge \beta)$ of the
tracking length, measuring the probability (under $\mu$) that the conditional tracking CCDF
$F_L(\nu)$ at least reaches the reliability threshold $\beta$. -/
noncomputable def trackingMetaDist {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (T ν : ℕ) (β : ℝ) : ℝ :=
  μ.real {ω | β ≤ deMoivreCCDF T ν (P_d ω)}

theorem trackingMetaDist_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (T ν : ℕ) (β : ℝ) :
    trackingMetaDist μ P_d T ν β = μ.real {ω | β ≤ deMoivreCCDF T ν (P_d ω)} := by
  unfold trackingMetaDist; rfl

@[simp, grind =]
theorem trackingMetaDist_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (T ν : ℕ) (β : ℝ) :
    trackingMetaDist μ P_d T ν β = μ.real {ω | β ≤ deMoivreCCDF T ν (P_d ω)} := by
  unfold trackingMetaDist; rfl

/-- The meta-distribution $\mathcal{M}_B(\nu, \beta)$ is always nonnegative. -/
theorem trackingMetaDist_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (T ν : ℕ) (β : ℝ) :
    0 ≤ trackingMetaDist μ P_d T ν β := measureReal_nonneg

/-- On a probability space, the meta-distribution $\mathcal{M}_B(\nu, \beta)$ is at most $1$. -/
theorem trackingMetaDist_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P_d : Ω → ℝ) (T ν : ℕ) (β : ℝ) :
    trackingMetaDist μ P_d T ν β ≤ 1 := measureReal_le_one

/-- On a probability space with $P_{\mathrm{d}}(\omega) \in [0, 1]$ and $1 \le \nu \le T$, the
meta-distribution at threshold $\beta = 0$ equals $1$. -/
theorem trackingMetaDist_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P_d : Ω → ℝ) {T ν : ℕ}
    (hν : 1 ≤ ν) (hT : ν ≤ T) (hP : ∀ ω, 0 ≤ P_d ω ∧ P_d ω ≤ 1) :
    trackingMetaDist μ P_d T ν 0 = 1 := by
  rw [trackingMetaDist_def]
  have huniv : {ω : Ω | 0 ≤ deMoivreCCDF T ν (P_d ω)} = Set.univ := by
    ext ω; simp only [Set.mem_univ, iff_true]; exact deMoivreCCDF_nonneg hν hT (hP ω).1 (hP ω).2
  rw [huniv]; simp [Measure.real]

/-- When $\beta > 1$, $1 \le \nu \le T$, and $P_{\mathrm{d}}(\omega) \in [0, 1]$, the
meta-distribution $\mathcal{M}_B(\nu, \beta)$ vanishes. -/
theorem trackingMetaDist_of_one_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T)
    (hP : ∀ ω, 0 ≤ P_d ω ∧ P_d ω ≤ 1) {β : ℝ} (hβ : 1 < β) :
    trackingMetaDist μ P_d T ν β = 0 := by
  rw [trackingMetaDist_def]
  have hempty : {ω : Ω | β ≤ deMoivreCCDF T ν (P_d ω)} = ∅ := by
    ext ω; change β ≤ deMoivreCCDF T ν (P_d ω) ↔ False; simp only [iff_false, not_le]
    exact lt_of_le_of_lt (deMoivreCCDF_le_one hν hT (hP ω).1 (hP ω).2) hβ
  rw [hempty, measureReal_empty]

/-- Antitonicity of the meta-distribution $\mathcal{M}_B(\nu, \beta)$ in the reliability threshold
$\beta$. -/
theorem trackingMetaDist_antitone_beta {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P_d : Ω → ℝ) (T ν : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    trackingMetaDist μ P_d T ν β₂ ≤ trackingMetaDist μ P_d T ν β₁ := by
  rw [trackingMetaDist_def, trackingMetaDist_def]
  exact measureReal_mono (fun _ hω ↦ le_trans hβ hω) (measure_ne_top μ _)

/-- Antitonicity of the meta-distribution $\mathcal{M}_B(\nu, \beta)$ in the required consecutive
run length $\nu$ for $1 \le \nu_1 \le \nu_2 \le T$ and $P_{\mathrm{d}}(\omega) \in [0, 1]$. -/
theorem trackingMetaDist_antitone_nu {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P_d : Ω → ℝ) {T ν₁ ν₂ : ℕ}
    (hν₁ : 1 ≤ ν₁) (hν : ν₁ ≤ ν₂) (hT : ν₂ ≤ T)
    (hP : ∀ ω, 0 ≤ P_d ω ∧ P_d ω ≤ 1) (β : ℝ) :
    trackingMetaDist μ P_d T ν₂ β ≤ trackingMetaDist μ P_d T ν₁ β := by
  rw [trackingMetaDist_def, trackingMetaDist_def]
  exact measureReal_mono
    (fun ω hω ↦ le_trans hω (deMoivreCCDF_antitone_right hν₁ hν hT (hP ω).1 (hP ω).2))
    (measure_ne_top μ _)

/-- The unconditional tracking probability $P_{\mathrm{t}} = \mathbb{E}[F_L(\nu)]$, expressed as a
finite alternating binomial linear combination of the detection-probability moments $\zeta(k)$. -/
noncomputable def trackingProb (T ν : ℕ) (ζ : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 ((T + 1) / (ν + 1)),
    (-1 : ℝ) ^ (l + 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) *
      ((∑ m ∈ Finset.range l,
          (Nat.choose (l - 1) m : ℝ) * (-1 : ℝ) ^ m * ζ (l * ν + 1 + m)) +
        ((T - l * ν + 1 : ℕ) : ℝ) / (l : ℝ) *
          (∑ m ∈ Finset.range (l + 1),
            (Nat.choose l m : ℝ) * (-1 : ℝ) ^ m * ζ (l * ν + m)))

theorem trackingProb_def (T ν : ℕ) (ζ : ℕ → ℝ) :
    trackingProb T ν ζ =
      ∑ l ∈ Finset.Icc 1 ((T + 1) / (ν + 1)),
        (-1 : ℝ) ^ (l + 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) *
          ((∑ m ∈ Finset.range l,
              (Nat.choose (l - 1) m : ℝ) * (-1 : ℝ) ^ m * ζ (l * ν + 1 + m)) +
            ((T - l * ν + 1 : ℕ) : ℝ) / (l : ℝ) *
              (∑ m ∈ Finset.range (l + 1),
                (Nat.choose l m : ℝ) * (-1 : ℝ) ^ m * ζ (l * ν + m))) := by
  unfold trackingProb; rfl

@[simp, grind =]
theorem trackingProb_apply (T ν : ℕ) (ζ : ℕ → ℝ) :
    trackingProb T ν ζ =
      ∑ l ∈ Finset.Icc 1 ((T + 1) / (ν + 1)),
        (-1 : ℝ) ^ (l + 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) *
          ((∑ m ∈ Finset.range l,
              (Nat.choose (l - 1) m : ℝ) * (-1 : ℝ) ^ m * ζ (l * ν + 1 + m)) +
            ((T - l * ν + 1 : ℕ) : ℝ) / (l : ℝ) *
              (∑ m ∈ Finset.range (l + 1),
                (Nat.choose l m : ℝ) * (-1 : ℝ) ^ m * ζ (l * ν + m))) := by
  unfold trackingProb; rfl

private lemma pow_mul_one_sub_pow_eq_sum (a n : ℕ) (p : ℝ) :
    p ^ a * (1 - p) ^ n =
      ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * (-1 : ℝ) ^ m * p ^ (a + m) := by
  have h1 : (1 - p) ^ n = (-p + 1) ^ n := by ring
  rw [h1, add_pow (-p) 1 n, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  rw [one_pow, mul_one, neg_eq_neg_one_mul p, mul_pow, pow_add]; ring

/-- Binomial expansion identity equating de Moivre's conditional CCDF $F_L(\nu)$ at detection
probability $p$ with the moment formula `trackingProb` evaluated on the geometric moment sequence
$k \mapsto p^k$. -/
theorem deMoivreCCDF_eq_trackingProb (T ν : ℕ) (p : ℝ) :
    deMoivreCCDF T ν p = trackingProb T ν (fun k ↦ p ^ k) := by
  rw [deMoivreCCDF_def, trackingProb_def]
  refine Finset.sum_congr rfl (fun l hl ↦ ?_)
  rw [Finset.mem_Icc] at hl
  have hl_eq : l - 1 + 1 = l := by omega
  have hsum1 :
      p ^ (l * ν + 1) * (1 - p) ^ (l - 1) =
        ∑ m ∈ Finset.range l,
          (Nat.choose (l - 1) m : ℝ) * (-1 : ℝ) ^ m * p ^ (l * ν + 1 + m) := by
    simpa [hl_eq] using pow_mul_one_sub_pow_eq_sum (l * ν + 1) (l - 1) p
  have hsum2 :
      p ^ (l * ν) * (1 - p) ^ l =
        ∑ m ∈ Finset.range (l + 1),
          (Nat.choose l m : ℝ) * (-1 : ℝ) ^ m * p ^ (l * ν + m) :=
    pow_mul_one_sub_pow_eq_sum (l * ν) l p
  have hpow1 : p ^ (l * ν + 1) = p ^ (l * ν) * p := pow_succ p (l * ν)
  have hpow2 : (1 - p) ^ l = (1 - p) ^ (l - 1) * (1 - p) := by
    conv_lhs => rw [← hl_eq, pow_succ]
  rw [← hsum1, ← hsum2, hpow1, hpow2]; ring

private lemma integrable_deMoivreCCDF {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (T ν : ℕ)
    (h_int : ∀ k, Integrable (fun ω ↦ P_d ω ^ k) μ) :
    Integrable (fun ω ↦ deMoivreCCDF T ν (P_d ω)) μ := by
  simp_rw [deMoivreCCDF_eq_trackingProb T ν, trackingProb_def]
  refine integrable_finsetSum _ (fun l _ ↦ ?_)
  exact ((integrable_finsetSum _ (fun _ _ ↦ (h_int _).const_mul _)).add
    ((integrable_finsetSum _ (fun _ _ ↦ (h_int _).const_mul _)).const_mul _)).const_mul _

/-- The first moment of de Moivre's conditional CCDF $F_L(\nu)$ across network realizations equals
the moment expansion $P_{\mathrm{t}} = \mathrm{trackingProb}(T, \nu, \zeta)$ whenever
$\zeta(k) = \int P_{\mathrm{d}}^k \,\mathrm{d}\mu$. -/
theorem integral_deMoivreCCDF_eq_trackingProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (ζ : ℕ → ℝ) (T ν : ℕ)
    (h_int : ∀ k, Integrable (fun ω ↦ P_d ω ^ k) μ)
    (hζ : ∀ k, ζ k = ∫ ω, P_d ω ^ k ∂μ) :
    (∫ ω, deMoivreCCDF T ν (P_d ω) ∂μ) = trackingProb T ν ζ := by
  simp_rw [deMoivreCCDF_eq_trackingProb T ν, trackingProb_def]
  have hint1 : ∀ l : ℕ, Integrable (fun ω ↦
      ∑ m ∈ Finset.range l,
        (Nat.choose (l - 1) m : ℝ) * (-1 : ℝ) ^ m * P_d ω ^ (l * ν + 1 + m)) μ :=
    fun _ ↦ integrable_finsetSum _ (fun _ _ ↦ (h_int _).const_mul _)
  have hint2 : ∀ l : ℕ, Integrable (fun ω ↦
      ∑ m ∈ Finset.range (l + 1),
        (Nat.choose l m : ℝ) * (-1 : ℝ) ^ m * P_d ω ^ (l * ν + m)) μ :=
    fun _ ↦ integrable_finsetSum _ (fun _ _ ↦ (h_int _).const_mul _)
  have hint_term :
      ∀ l ∈ Finset.Icc 1 ((T + 1) / (ν + 1)),
        Integrable (fun ω ↦
          (-1 : ℝ) ^ (l + 1) * (Nat.choose (T - l * ν) (l - 1) : ℝ) *
            ((∑ m ∈ Finset.range l,
                (Nat.choose (l - 1) m : ℝ) * (-1 : ℝ) ^ m * P_d ω ^ (l * ν + 1 + m)) +
              ((T - l * ν + 1 : ℕ) : ℝ) / (l : ℝ) *
                (∑ m ∈ Finset.range (l + 1),
                  (Nat.choose l m : ℝ) * (-1 : ℝ) ^ m * P_d ω ^ (l * ν + m)))) μ :=
    fun l _ ↦ ((hint1 l).add ((hint2 l).const_mul _)).const_mul _
  rw [integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  rw [integral_const_mul]; congr 1
  rw [integral_add (hint1 l) ((hint2 l).const_mul _), integral_const_mul,
    integral_finsetSum _ (fun _ _ ↦ (h_int _).const_mul _),
    integral_finsetSum _ (fun _ _ ↦ (h_int _).const_mul _)]
  congr 1
  · refine Finset.sum_congr rfl (fun _ _ ↦ ?_); rw [integral_const_mul, hζ]
  · congr 1; refine Finset.sum_congr rfl (fun _ _ ↦ ?_); rw [integral_const_mul, hζ]

/-- Integrating the conditional expected maximum run length over network realizations equals the
sum of the unconditional tracking probabilities $\sum_{\nu=1}^T P_{\mathrm{t}}(T, \nu, \zeta)$. -/
theorem integral_expected_maxRunLength_eq_sum_trackingProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P_d : Ω → ℝ) (ζ : ℕ → ℝ) (T : ℕ)
    (h_int : ∀ k, Integrable (fun ω ↦ P_d ω ^ k) μ)
    (hζ : ∀ k, ζ k = ∫ ω, P_d ω ^ k ∂μ) :
    (∫ ω, (∑ c : Fin T → Bool, slotConfigProb (P_d ω) c * (maxRunLength c : ℝ)) ∂μ) =
      ∑ ν ∈ Finset.Icc 1 T, trackingProb T ν ζ := by
  simp_rw [expected_maxRunLength_eq_sum_deMoivreCCDF]
  rw [integral_finsetSum _ (fun ν _ ↦ integrable_deMoivreCCDF μ P_d T ν h_int)]
  exact Finset.sum_congr rfl (fun ν _ ↦ integral_deMoivreCCDF_eq_trackingProb μ P_d ζ T ν h_int hζ)

/-- For block length $T = 19$ and reliability requirement $\nu = 9$, the outer summation upper bound
in `deMoivreCCDF` and `trackingProb` is $\lfloor (19 + 1) / (9 + 1) \rfloor = 2$, the total number
of inner binomial summands across $l \in \{1, 2\}$ is $8$, and `deMoivreCCDF 19 9 p` reduces to the
two-term sum over $l \in \{1, 2\}$. -/
theorem trackingProb_term_counts_nineteen_nine (p : ℝ) :
    (19 + 1) / (9 + 1) = 2 ∧
      (∑ l ∈ Finset.Icc 1 ((19 + 1) / (9 + 1)), (l + (l + 1))) = 8 ∧
      deMoivreCCDF 19 9 p =
        ∑ l ∈ Finset.Icc 1 2,
          (-1 : ℝ) ^ (l + 1) * (p + ((19 - l * 9 + 1 : ℕ) : ℝ) / (l : ℝ) * (1 - p)) *
            (Nat.choose (19 - l * 9) (l - 1) : ℝ) * p ^ (l * 9) * (1 - p) ^ (l - 1) :=
  ⟨by decide, by decide, deMoivreCCDF_def 19 9 p⟩

/-- On a probability space, if $P_{\mathrm{d}}(\omega) \in [0, 1]$ for all $\omega$, then every
moment $\zeta(k) = \int P_{\mathrm{d}}^k \,\mathrm{d}\mu$ satisfies $0 \le \zeta(k) \le 1$. -/
theorem moment_bounds_of_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P_d : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P_d ω ∧ P_d ω ≤ 1) {k : ℕ}
    (h_int : Integrable (fun ω ↦ P_d ω ^ k) μ) :
    0 ≤ (∫ ω, P_d ω ^ k ∂μ) ∧ (∫ ω, P_d ω ^ k ∂μ) ≤ 1 :=
  ⟨integral_nonneg (fun ω ↦ pow_nonneg (hP ω).1 k),
    (integral_mono h_int (integrable_const 1)
      (fun ω ↦ pow_le_one₀ (hP ω).1 (hP ω).2)).trans_eq (by simp)⟩

/-- On a probability space, if $P_{\mathrm{d}}(\omega) \in [0, 1]$ for all $\omega$ and
$1 \le \nu \le T$, the unconditional tracking probability $P_{\mathrm{t}}$ satisfies
$0 \le P_{\mathrm{t}} \le 1$. -/
theorem trackingProb_bounds_of_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P_d : Ω → ℝ) (ζ : ℕ → ℝ)
    {T ν : ℕ} (hν : 1 ≤ ν) (hT : ν ≤ T)
    (hP : ∀ ω, 0 ≤ P_d ω ∧ P_d ω ≤ 1)
    (h_int : ∀ k, Integrable (fun ω ↦ P_d ω ^ k) μ)
    (hζ : ∀ k, ζ k = ∫ ω, P_d ω ^ k ∂μ) :
    0 ≤ trackingProb T ν ζ ∧ trackingProb T ν ζ ≤ 1 := by
  rw [← integral_deMoivreCCDF_eq_trackingProb μ P_d ζ T ν h_int hζ]
  exact ⟨integral_nonneg (fun ω ↦ deMoivreCCDF_nonneg hν hT (hP ω).1 (hP ω).2),
    (integral_mono (integrable_deMoivreCCDF μ P_d T ν h_int) (integrable_const 1)
      (fun ω ↦ deMoivreCCDF_le_one hν hT (hP ω).1 (hP ω).2)).trans_eq (by simp)⟩

end Papers.arxiv_2411_18252

end
