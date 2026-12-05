module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import PaperLib.Probability.Independence.PositiveAssociation
import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Probabilistic Lemmas for Forest Fire Models with Delays

Reusable probabilistic infrastructure for the one-dimensional forest fire model on $\mathbb{Z}_+$
with burning durations and spreading delays:

1. Safe infinite products `seqProdProb` of sequences in $[0, 1]$ defined as the
   infimum of finite prefix products (avoiding the junk value `1` of `∏'` on products converging
   to `0`), together with two-sided Weierstrass and exponential series bounds, divergence-to-zero
   criteria, and strict positivity on geometric exponential tails.
2. Uniform positive linear drift lower bounds with strictly positive probability for nonnegative
   independent identically distributed increments
   (`exists_pos_linear_lower_bound_prob` and
   `exists_pos_linear_lower_bound_prob_of_integral_pos`).
3. Almost-sure unboundedness below of non-degenerate symmetric one-dimensional random walks via
   Spitzer–Sparre Andersen survival generating functions
   (`ae_forall_exists_walkSum_lt_of_symm` and
   `ae_forall_exists_diff_sum_lt_of_variance_pos`).
4. Unit-rate exponential distribution tail/CDF formulas, infinite-product threshold probabilities
   (`measureReal_forall_le_of_iIndepFun_expMeasure_one`), one-dimensional
   variance-summable series convergence
   (`ae_exists_tendsto_sum_sub_integral_of_summable_variance`), Hoeffding's
   lower-tail inequality (`measureReal_sum_lt_le_exp_of_ae_mem_Icc`), and the
   monotone-antitone product-measure event correlation inequality
   (`measureReal_inter_le_mul_of_monotone_antitone_pi`).

## Main declarations

* `seqProdProb`, `seqProdProb_def`,
  `seqProdProb_const_one`, `seqProdProb_nonneg`,
  `seqProdProb_le_prod_range`, `seqProdProb_le_one`,
  `seqProdProb_eq_zero_of_exists_zero`,
  `tendsto_prod_range_seqProdProb`, `seqProdProb_mono`,
  `seqProdProb_split`, `measurable_seqProdProb`,
  `one_sub_tsum_le_seqProdProb`, `seqProdProb_le_exp_neg_tsum`,
  `seqProdProb_eq_zero_of_not_summable`,
  `seqProdProb_one_sub_exp_neg_mul_pos`,
  `seqProdProb_one_sub_exp_neg_succ_mem_Ioo`,
  `seqProdProb_const_half_eq_zero`.
* `exists_pos_linear_lower_bound_prob`,
  `exists_pos_linear_lower_bound_prob_of_integral_pos`.
* `ae_forall_exists_walkSum_lt_of_symm`,
  `ae_forall_exists_diff_sum_lt_of_variance_pos`.
* `measureReal_gt_of_hasLaw_expMeasure_one`,
  `measureReal_ge_of_hasLaw_expMeasure_one`,
  `measureReal_le_of_hasLaw_expMeasure_one`,
  `measureReal_lt_of_hasLaw_expMeasure_one`,
  `integral_exp_neg_nonneg`,
  `measureReal_forall_le_of_iIndepFun_expMeasure_one`,
  `measureReal_inter_forall_le_eq_setIntegral_seqProdProb`,
  `measureReal_forall_le_eq_integral_seqProdProb`,
  `ae_exists_tendsto_sum_sub_integral_of_summable_variance`,
  `measureReal_sum_lt_le_exp_of_ae_mem_Icc`,
  `measureReal_sum_lt_le_exp_of_sum_sq_le`,
  `measureReal_inter_le_mul_of_monotone_antitone_pi`.

## Source correspondence

`revision1__1_.tex`:
* `\label{lem:lem}`: `exists_pos_linear_lower_bound_prob`,
  `exists_pos_linear_lower_bound_prob_of_integral_pos`.
* `\label{eqstar}`: `seqProdProb_mono`,
  `seqProdProb_one_sub_exp_neg_mul_pos`,
  `measureReal_forall_le_of_iIndepFun_expMeasure_one`,
  `measureReal_inter_forall_le_eq_setIntegral_seqProdProb`.
* `\label{t:no2infirexists}` (random-walk fluctuation step):
  `ae_forall_exists_walkSum_lt_of_symm`,
  `ae_forall_exists_diff_sum_lt_of_variance_pos`.
* `\label{eq:bound}`: `one_sub_tsum_le_seqProdProb`,
  `seqProdProb_le_exp_neg_tsum`,
  `seqProdProb_eq_zero_of_not_summable`,
  `measureReal_forall_le_eq_integral_seqProdProb`.
* `\label{eqFin}` (and Section 3.2 concentration/series steps):
  `ae_exists_tendsto_sum_sub_integral_of_summable_variance`,
  `measureReal_sum_lt_le_exp_of_ae_mem_Icc`,
  `measureReal_sum_lt_le_exp_of_sum_sq_le`,
  `measureReal_inter_le_mul_of_monotone_antitone_pi`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory PaperLib.Probability Set ProbabilityTheory
open scoped ENNReal NNReal Topology Function

/-! ### 1. Safe `[0, 1]` Infinite Products (`seqProdProb`) -/

section SeqProdProb

/-- Sequential infinite product `⨅ N : ℕ, ∏ k ∈ Finset.range N, p k` for `[0, 1]`-valued factors,
avoiding the junk value `1` taken by `∏'` when partial products converge to `0`. -/
noncomputable def seqProdProb (p : ℕ → ℝ) : ℝ :=
  ⨅ N : ℕ, ∏ k ∈ Finset.range N, p k

/-- Definitional expansion of `seqProdProb`. -/
theorem seqProdProb_def (p : ℕ → ℝ) :
    seqProdProb p = ⨅ N : ℕ, ∏ k ∈ Finset.range N, p k := by rfl

/-- The sequential infinite product of the constant `1` sequence equals `1`. -/
@[simp, grind =]
theorem seqProdProb_const_one : seqProdProb (fun _ ↦ 1) = 1 := by
  simp [seqProdProb]

private lemma bddBelow_range_prod_of_nonneg {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) :
    BddBelow (Set.range fun N : ℕ ↦ ∏ k ∈ Finset.range N, p k) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact Finset.prod_nonneg fun k _ ↦ hp0 k⟩

private lemma antitone_prod_range_of_mem_Icc {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Icc 0 1) :
    Antitone (fun N : ℕ ↦ ∏ k ∈ Finset.range N, p k) :=
  antitone_nat_of_succ_le fun N ↦ by
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun k _ ↦ (hp k).1) (hp N).2

/-- For nonnegative factors `0 ≤ p k`, `seqProdProb p` is nonnegative. -/
theorem seqProdProb_nonneg {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) : 0 ≤ seqProdProb p :=
  le_ciInf fun _ ↦ Finset.prod_nonneg fun k _ ↦ hp0 k

/-- For nonnegative factors `0 ≤ p k`, `seqProdProb p` is bounded above by every finite prefix
product `∏ k ∈ Finset.range N, p k`. -/
theorem seqProdProb_le_prod_range {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (N : ℕ) :
    seqProdProb p ≤ ∏ k ∈ Finset.range N, p k :=
  ciInf_le (bddBelow_range_prod_of_nonneg hp0) N

/-- For nonnegative factors `0 ≤ p k`, `seqProdProb p ≤ 1`. -/
theorem seqProdProb_le_one {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) : seqProdProb p ≤ 1 := by
  simpa using seqProdProb_le_prod_range hp0 0

/-- If `0 ≤ p k` for all `k` and some factor vanishes, then `seqProdProb p = 0`. -/
theorem seqProdProb_eq_zero_of_exists_zero {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hz : ∃ k, p k = 0) : seqProdProb p = 0 := by
  obtain ⟨k₀, hk₀⟩ := hz
  refine le_antisymm ?_ (seqProdProb_nonneg hp0)
  calc seqProdProb p
      ≤ ∏ k ∈ Finset.range (k₀ + 1), p k := seqProdProb_le_prod_range hp0 (k₀ + 1)
    _ = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k₀)) hk₀

/-- When every factor `p k` lies in `[0, 1]`, the finite prefix products converge to
`seqProdProb p`. -/
theorem tendsto_prod_range_seqProdProb {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Icc 0 1) :
    Tendsto (fun N ↦ ∏ k ∈ Finset.range N, p k) atTop (𝓝 (seqProdProb p)) :=
  tendsto_atTop_ciInf (antitone_prod_range_of_mem_Icc hp)
    (bddBelow_range_prod_of_nonneg fun k ↦ (hp k).1)

private lemma prod_range_le_prod_range {p q : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hpq : ∀ k, p k ≤ q k) (N : ℕ) :
    ∏ k ∈ Finset.range N, p k ≤ ∏ k ∈ Finset.range N, q k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hpq n) (hp0 n) ((Finset.prod_nonneg fun k _ ↦ hp0 k).trans ih)

/-- Pointwise monotonicity of `seqProdProb` for nonnegative sequences `0 ≤ p k ≤ q k`. -/
theorem seqProdProb_mono {p q : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hpq : ∀ k, p k ≤ q k) :
    seqProdProb p ≤ seqProdProb q :=
  le_ciInf fun N ↦ (seqProdProb_le_prod_range hp0 N).trans (prod_range_le_prod_range hp0 hpq N)

/-- Prefix-tail factorization of `seqProdProb` at any index `N₀ : ℕ` for `[0, 1]`-valued factors. -/
theorem seqProdProb_split {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Icc 0 1) (N₀ : ℕ) :
    seqProdProb p = (∏ k ∈ Finset.range N₀, p k) * seqProdProb (fun k ↦ p (N₀ + k)) := by
  have h1 : Tendsto (fun M ↦ ∏ k ∈ Finset.range (M + N₀), p k) atTop (𝓝 (seqProdProb p)) :=
    (tendsto_prod_range_seqProdProb hp).comp (tendsto_add_atTop_nat N₀)
  have h1' : Tendsto (fun M ↦ ∏ k ∈ Finset.range (N₀ + M), p k) atTop (𝓝 (seqProdProb p)) :=
    h1.congr fun M ↦ by rw [Nat.add_comm]
  have h2 : Tendsto (fun M ↦ (∏ k ∈ Finset.range N₀, p k) * ∏ k ∈ Finset.range M, p (N₀ + k))
      atTop (𝓝 ((∏ k ∈ Finset.range N₀, p k) * seqProdProb (fun k ↦ p (N₀ + k)))) :=
    (tendsto_prod_range_seqProdProb fun k ↦ hp (N₀ + k)).const_mul _
  simp_rw [Finset.prod_range_add] at h1'
  exact tendsto_nhds_unique h1' h2

/-- Measurability of `ω ↦ seqProdProb (fun k ↦ p k ω)` for `[0, 1]`-valued measurable factors. -/
theorem measurable_seqProdProb {Ω : Type*} [MeasurableSpace Ω] {p : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (p k)) (hp : ∀ k ω, p k ω ∈ Set.Icc 0 1) :
    Measurable (fun ω ↦ seqProdProb (fun k ↦ p k ω)) :=
  measurable_of_tendsto_metrizable (fun _ ↦ Finset.measurable_prod _ fun k _ ↦ hm k)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_prod_range_seqProdProb fun k ↦ hp k ω)

private lemma one_sub_sum_range_le_prod_one_sub {y : ℕ → ℝ} (hy : ∀ k, y k ∈ Set.Icc 0 1)
    (N : ℕ) : 1 - ∑ k ∈ Finset.range N, y k ≤ ∏ k ∈ Finset.range N, (1 - y k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hyn0 : 0 ≤ y n := (hy n).1
    have hyn1 : 0 ≤ 1 - y n := sub_nonneg.mpr (hy n).2
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, y k := Finset.sum_nonneg fun k _ ↦ (hy k).1
    calc 1 - (∑ k ∈ Finset.range n, y k + y n)
        ≤ (1 - ∑ k ∈ Finset.range n, y k) * (1 - y n) := by nlinarith
      _ ≤ (∏ k ∈ Finset.range n, (1 - y k)) * (1 - y n) :=
        mul_le_mul_of_nonneg_right ih hyn1

private lemma prod_one_sub_le_exp_neg_sum_range {y : ℕ → ℝ} (hy : ∀ k, y k ∈ Set.Icc 0 1)
    (N : ℕ) : ∏ k ∈ Finset.range N, (1 - y k) ≤ Real.exp (-∑ k ∈ Finset.range N, y k) := by
  calc ∏ k ∈ Finset.range N, (1 - y k)
      ≤ ∏ k ∈ Finset.range N, Real.exp (-y k) :=
        prod_range_le_prod_range (fun k ↦ sub_nonneg.mpr (hy k).2)
          (fun k ↦ by linarith [Real.add_one_le_exp (-y k)]) N
    _ = Real.exp (-∑ k ∈ Finset.range N, y k) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- **Weierstrass lower bound**: for a summable sequence `y : ℕ → ℝ` with values in `[0, 1]`,
`1 - ∑' k, y k ≤ seqProdProb (fun k ↦ 1 - y k)`. -/
theorem one_sub_tsum_le_seqProdProb {y : ℕ → ℝ} (hy : ∀ k, y k ∈ Set.Icc 0 1)
    (hsum : Summable y) : 1 - ∑' k, y k ≤ seqProdProb (fun k ↦ 1 - y k) := by
  refine le_ciInf fun N ↦ ?_
  have hle : ∑ k ∈ Finset.range N, y k ≤ ∑' k, y k :=
    hsum.sum_le_tsum (Finset.range N) fun k _ ↦ (hy k).1
  linarith [one_sub_sum_range_le_prod_one_sub hy N]

/-- **Exponential upper bound**: for a summable sequence `y : ℕ → ℝ` with values in `[0, 1]`,
`seqProdProb (fun k ↦ 1 - y k) ≤ Real.exp (-∑' k, y k)`. -/
theorem seqProdProb_le_exp_neg_tsum {y : ℕ → ℝ} (hy : ∀ k, y k ∈ Set.Icc 0 1)
    (hsum : Summable y) : seqProdProb (fun k ↦ 1 - y k) ≤ Real.exp (-∑' k, y k) := by
  have hy' : ∀ k, 1 - y k ∈ Set.Icc 0 1 :=
    fun k ↦ ⟨sub_nonneg.mpr (hy k).2, sub_le_self 1 (hy k).1⟩
  have h_rhs : Tendsto (fun N ↦ Real.exp (-∑ k ∈ Finset.range N, y k)) atTop
      (𝓝 (Real.exp (-∑' k, y k))) :=
    (Real.continuous_exp.tendsto _).comp hsum.hasSum.tendsto_sum_nat.neg
  exact le_of_tendsto_of_tendsto (tendsto_prod_range_seqProdProb hy') h_rhs
    (Eventually.of_forall (prod_one_sub_le_exp_neg_sum_range hy))

/-- **Divergence-to-zero criterion**: if `y : ℕ → ℝ` takes values in `[0, 1]` and is not summable,
then `seqProdProb (fun k ↦ 1 - y k) = 0`. -/
theorem seqProdProb_eq_zero_of_not_summable {y : ℕ → ℝ} (hy : ∀ k, y k ∈ Set.Icc 0 1)
    (hnsum : ¬ Summable y) : seqProdProb (fun k ↦ 1 - y k) = 0 := by
  have hy0 : ∀ k, 0 ≤ 1 - y k := fun k ↦ sub_nonneg.mpr (hy k).2
  refine le_antisymm ?_ (seqProdProb_nonneg hy0)
  have h_div : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, y k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hy k).1).mp hnsum
  have h_zero : Tendsto (fun N ↦ Real.exp (-∑ k ∈ Finset.range N, y k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_div)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h_zero
    (Eventually.of_forall fun N ↦
      (seqProdProb_le_prod_range hy0 N).trans (prod_one_sub_le_exp_neg_sum_range hy N))

/-- For every `δ₁ > 0`, the infinite product `∏_{n ≥ 0} (1 - exp (-(n + 1) * δ₁))` is strictly
positive. -/
theorem seqProdProb_one_sub_exp_neg_mul_pos {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    0 < seqProdProb (fun n ↦ 1 - Real.exp (-((n + 1 : ℕ) : ℝ) * δ₁)) := by
  let y : ℕ → ℝ := fun n ↦ Real.exp (-((n + 1 : ℕ) : ℝ) * δ₁)
  have hy_pos : ∀ n, 0 < y n := fun _ ↦ Real.exp_pos _
  have hy_lt : ∀ n, y n < 1 := fun n ↦ by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hy_Icc : ∀ n, y n ∈ Set.Icc 0 1 := fun n ↦ ⟨(hy_pos n).le, (hy_lt n).le⟩
  have hp_Icc : ∀ n, 1 - y n ∈ Set.Icc 0 1 :=
    fun n ↦ ⟨sub_nonneg.mpr (hy_lt n).le, sub_le_self 1 (hy_pos n).le⟩
  have hy_geom : y = fun n ↦ Real.exp (-δ₁) * (Real.exp (-δ₁)) ^ n := by
    ext n
    simp only [y, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hr_lt : Real.exp (-δ₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable y := by
    rw [hy_geom]
    exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _
  have htail_zero : Tendsto (fun N₀ ↦ ∑' k, y (k + N₀)) atTop (𝓝 0) :=
    _root_.tendsto_sum_nat_add y
  obtain ⟨N₀, hN₀⟩ := (htail_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [seqProdProb_split hp_Icc N₀]
  refine mul_pos (Finset.prod_pos fun k _ ↦ sub_pos.mpr (hy_lt k)) ?_
  have htail_sum : Summable (fun k ↦ y (N₀ + k)) := hsum.comp_injective (add_right_injective N₀)
  have htail_eq : (∑' k, y (N₀ + k)) = ∑' k, y (k + N₀) :=
    tsum_congr fun k ↦ congrArg y (Nat.add_comm N₀ k)
  have hlow := one_sub_tsum_le_seqProdProb (fun k ↦ hy_Icc (N₀ + k)) htail_sum
  linarith

/-- Non-trivial interior witness: `seqProdProb (fun n ↦ 1 - exp (-(n + 1))) ∈ (0, 1)`. -/
theorem seqProdProb_one_sub_exp_neg_succ_mem_Ioo :
    seqProdProb (fun n ↦ 1 - Real.exp (-((n + 1 : ℕ) : ℝ))) ∈ Set.Ioo 0 1 := by
  refine ⟨by simpa using seqProdProb_one_sub_exp_neg_mul_pos zero_lt_one, ?_⟩
  have hp0 : ∀ k : ℕ, 0 ≤ 1 - Real.exp (-((k + 1 : ℕ) : ℝ)) := fun k ↦ by
    have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk))
  calc seqProdProb (fun n ↦ 1 - Real.exp (-((n + 1 : ℕ) : ℝ)))
      ≤ ∏ k ∈ Finset.range 1, (1 - Real.exp (-((k + 1 : ℕ) : ℝ))) :=
        seqProdProb_le_prod_range hp0 1
    _ = 1 - Real.exp (-1) := by simp
    _ < 1 := sub_lt_self 1 (Real.exp_pos (-1))

/-- Vanishing witness with strictly positive factors: `seqProdProb (fun _ ↦ 1 / 2) = 0`. -/
theorem seqProdProb_const_half_eq_zero : seqProdProb (fun _ ↦ (1 / 2 : ℝ)) = 0 := by
  have h := seqProdProb_eq_zero_of_not_summable (y := fun _ ↦ (1 / 2 : ℝ))
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun hs ↦ absurd hs.tendsto_atTop_zero (by norm_num))
  have hfun : (fun _ : ℕ ↦ (1 : ℝ) - 1 / 2) = fun _ ↦ (1 / 2 : ℝ) := by
    ext _; norm_num
  rwa [hfun] at h

end SeqProdProb

/-! ### 2. Shared Head-Tail Independence Helpers & Positive Drift Lower Bound -/

section PositiveDriftLowerBound

private lemma exists_pos_measureReal_Ici_of_measure_Ioi_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hpos : 0 < P {ω | 0 < Y ω}) :
    ∃ a > 0, 0 < P.real {ω | a ≤ Y ω} := by
  have hunion : {ω | 0 < Y ω} = ⋃ k : ℕ, {ω | 1 / ((k : ℝ) + 1) ≤ Y ω} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq]; constructor
    · intro hω
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hω
      exact ⟨k, hk.le⟩
    · rintro ⟨k, hk⟩
      exact lt_of_lt_of_le (by positivity) hk
  have hex : ∃ k : ℕ, P {ω | 1 / ((k : ℝ) + 1) ≤ Y ω} ≠ 0 := by
    by_contra! hall
    exact hpos.ne' (hunion ▸ measure_iUnion_null hall)
  obtain ⟨k, hk⟩ := hex
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_pos hk (measure_ne_top P _)

private lemma measureReal_forall_lt_ge_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y P) (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P) (a : ℝ) (m : ℕ) :
    P.real {ω | ∀ j < m, a ≤ Y j ω} = (P.real {ω | a ≤ Y 0 ω}) ^ m := by
  have hset : {ω | ∀ j < m, a ≤ Y j ω} = ⋂ j ∈ Finset.range m, {ω | a ≤ Y j ω} := by
    ext ω; simp
  have hm_comap : ∀ j ∈ Finset.range m,
      MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (Y j)] {ω | a ≤ Y j ω} :=
    fun j _ ↦ ⟨Set.Ici a, measurableSet_Ici, rfl⟩
  have hmeas_eq : ∀ j, P {ω | a ≤ Y j ω} = P {ω | a ≤ Y 0 ω} := fun j ↦
    (hident j).measure_mem_eq measurableSet_Ici
  rw [hset, measureReal_def, hind.meas_biInter hm_comap, ENNReal.toReal_prod]
  simp_rw [hmeas_eq, Finset.prod_const, Finset.card_range, ← measureReal_def]

private lemma measureReal_inter_prefix_suffix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j))
    (hind : iIndepFun Y P) (m : ℕ) {A : Set (Set.Iio m → ℝ)} {B : Set (ℕ → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real ((fun ω (i : Set.Iio m) ↦ Y i ω) ⁻¹' A ∩ (fun ω k ↦ Y (m + k) ω) ⁻¹' B) =
      P.real ((fun ω (i : Set.Iio m) ↦ Y i ω) ⁻¹' A) *
        P.real ((fun ω k ↦ Y (m + k) ω) ⁻¹' B) := by
  have h_split := hind.indepFun_set (Set.Iio m) (Set.Ici m)
    (Set.disjoint_left.mpr fun _ (h1 : _ < m) (h2 : m ≤ _) ↦ not_le_of_gt h1 h2) hY_meas
  let ψ : (Set.Ici m → ℝ) → (ℕ → ℝ) := fun z k ↦ z ⟨m + k, Nat.le_add_right m k⟩
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
  have h_ind : IndepFun (fun ω (i : Set.Iio m) ↦ Y i ω) (fun ω k ↦ Y (m + k) ω) P :=
    h_split.comp measurable_id hψ
  have hm := indepFun_iff_measure_inter_preimage_eq_mul.mp h_ind A B hA hB
  rw [measureReal_def, hm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- **Uniform positive linear drift lower bound**: if `X : ℕ → Ω → ℝ` is a sequence of mutually
independent, identically distributed, almost-surely nonnegative random variables with
`0 < P {ω | 0 < X 0 ω}`, then there exist constants `δ₁ > 0` and `δ₂ > 0` such that
`δ₂ ≤ P.real {ω | ∀ n : ℕ, 1 ≤ n → (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, X j ω}`. -/
theorem exists_pos_linear_lower_bound_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hnonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω)
    (hpos : 0 < P {ω | 0 < X 0 ω}) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      δ₂ ≤ P.real {ω | ∀ n : ℕ, 1 ≤ n → (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, X j ω} := by
  let X' : ℕ → Ω → ℝ := fun j ↦ (hident j).aemeasurable_fst.mk (X j)
  have hX'_meas : ∀ j, Measurable (X' j) := fun j ↦ (hident j).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ j, X j =ᵐ[P] X' j := fun j ↦ (hident j).aemeasurable_fst.ae_eq_mk
  have hind' : iIndepFun X' P := hind.congr hX'_ae
  have hident' : ∀ j, IdentDistrib (X' j) (X' 0) P P := fun j ↦
    (IdentDistrib.of_ae_eq (hident j).aemeasurable_fst (hX'_ae j)).symm.trans
      ((hident j).trans (IdentDistrib.of_ae_eq (hident 0).aemeasurable_fst (hX'_ae 0)))
  have hpos' : 0 < P {ω | 0 < X' 0 ω} := by
    have hcongr : {ω | 0 < X 0 ω} =ᵐ[P] {ω | 0 < X' 0 ω} :=
      (hX'_ae 0).mono fun ω hω ↦ by simp [hω]
    rwa [← measure_congr hcongr]
  obtain ⟨a₁, ha₁_pos, hp₁_pos⟩ := exists_pos_measureReal_Ici_of_measure_Ioi_pos hpos'
  set p₁ : ℝ := P.real {ω | a₁ ≤ X' 0 ω}
  have hp₁_le_one : p₁ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let g : ℝ → ℝ := (Set.Ici a₁).indicator fun _ ↦ a₁
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ici
  let Z : ℕ → Ω → ℝ := fun j ω ↦ g (X' j ω)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hg_meas.comp (hX'_meas j)
  have hind_Z : iIndepFun Z P := hind'.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hident_Z : ∀ j, IdentDistrib (Z j) (Z 0) P P := fun j ↦ (hident' j).comp hg_meas
  have hZ_le : ∀ j ω, Z j ω ≤ a₁ := fun j ω ↦ by
    dsimp [Z, g]; by_cases h : a₁ ≤ X' j ω <;> simp [h, ha₁_pos.le]
  have hZ_nonneg : ∀ j ω, 0 ≤ Z j ω := fun j ω ↦ by
    dsimp [Z, g]; by_cases h : a₁ ≤ X' j ω <;> simp [h, ha₁_pos.le]
  have hint_Z0 : Integrable (Z 0) P :=
    Integrable.of_bound (hZ_meas 0).aestronglyMeasurable a₁
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg 0 ω)]; exact hZ_le 0 ω)
  have hmean_Z0 : ∫ ω, Z 0 ω ∂P = a₁ * p₁ := by
    have heq : Z 0 = ({ω | a₁ ≤ X' 0 ω}).indicator (fun _ ↦ a₁) := by
      ext ω; dsimp [Z, g]; by_cases h : a₁ ≤ X' 0 ω <;> simp [h]
    rw [heq, integral_indicator_const _ (measurableSet_le measurable_const (hX'_meas 0)),
      smul_eq_mul, mul_comm]
  set δ₁ : ℝ := a₁ * p₁ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le_a₁ : δ₁ ≤ a₁ := by dsimp [δ₁]; nlinarith
  have hslln := strong_law_ae_real Z hint_Z0 (fun i j hij ↦ hind_Z.indepFun hij) hident_Z
  rw [hmean_Z0] at hslln
  let F : ℕ → Set Ω := fun m ↦
    {ω | ∀ n : ℕ, m + 1 ≤ n → (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, Z j ω}
  have hF_meas : ∀ m, MeasurableSet (F m) := fun m ↦ by
    rw [show F m = ⋂ (n : ℕ) (_ : m + 1 ≤ n),
        {ω | (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, Z j ω} by ext; simp [F]]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ hZ_meas j)
  have hF_mono : Monotone F := fun m₁ m₂ hm ω hω n hn ↦ hω n (by omega)
  have hae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ m : ℕ, F m := by
    filter_upwards [hslln] with ω hω
    have hlt : δ₁ < a₁ * p₁ := by dsimp [δ₁]; nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (Ici_mem_nhds hlt))
    refine mem_iUnion.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : δ₁ ≤ (∑ j ∈ Finset.range n, Z j ω) / (n : ℝ) := hN n (by omega)
    linarith [(le_div_iff₀ hn_pos).mp hdiv]
  have h_tendsto : Tendsto (fun m ↦ P.real (F m)) atTop (𝓝 1) := by
    have h_m := tendsto_measure_iUnion_atTop (μ := P) hF_mono
    have h_one : P (⋃ m, F m) = 1 := by
      have h_add := measure_add_measure_compl (μ := P) (MeasurableSet.iUnion hF_meas)
      have h_compl : P (⋃ m, F m)ᶜ = 0 := ae_iff.mp hae_union
      rw [h_compl, add_zero, measure_univ] at h_add
      exact h_add
    rw [h_one] at h_m
    have h_toReal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_m
    simp only [ENNReal.toReal_one] at h_toReal
    exact h_toReal.congr fun _ ↦ rfl
  obtain ⟨m, hm⟩ := (h_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  set n₀ : ℕ := m + 1
  let A_set : Set (Set.Iio n₀ → ℝ) := {u | ∀ i : Set.Iio n₀, a₁ ≤ u i}
  let B_set : Set (ℕ → ℝ) :=
    {v | ∀ k : ℕ, 1 ≤ k → ((n₀ + k : ℕ) : ℝ) * δ₁ ≤
      (n₀ : ℝ) * a₁ + ∑ j ∈ Finset.range k, g (v j)}
  have hA_meas : MeasurableSet A_set := by
    have : Countable (Set.Iio n₀) := Subtype.countable
    rw [show A_set = ⋂ i : Set.Iio n₀, {u | a₁ ≤ u i} by ext; simp [A_set]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hB_meas : MeasurableSet B_set := by
    rw [show B_set = ⋂ (k : ℕ) (_ : 1 ≤ k),
        {v : ℕ → ℝ | ((n₀ + k : ℕ) : ℝ) * δ₁ ≤
          (n₀ : ℝ) * a₁ + ∑ j ∈ Finset.range k, g (v j)} by ext; simp [B_set]]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const
        (measurable_const.add (Finset.measurable_sum _ fun j _ ↦ hg_meas.comp
          (measurable_pi_apply j)))
  let E_head : Set Ω := (fun ω (i : Set.Iio n₀) ↦ X' i ω) ⁻¹' A_set
  let E_tail : Set Ω := (fun ω k ↦ X' (n₀ + k) ω) ⁻¹' B_set
  have hHead_eq : E_head = {ω | ∀ j < n₀, a₁ ≤ X' j ω} := by
    ext ω; simp [E_head, A_set]
  have hHead_prob : P.real E_head = p₁ ^ n₀ := by
    rw [hHead_eq, measureReal_forall_lt_ge_eq_pow hind' hident' a₁ n₀]
  have hFm_sub : F m ⊆ E_tail := fun ω hω k hk ↦ by
    have h1 : ((n₀ + k : ℕ) : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range (n₀ + k), Z j ω :=
      hω (n₀ + k) (by omega)
    rw [Finset.sum_range_add] at h1
    have hpre : ∑ j ∈ Finset.range n₀, Z j ω ≤ (n₀ : ℝ) * a₁ := by
      calc ∑ j ∈ Finset.range n₀, Z j ω
          ≤ ∑ _j ∈ Finset.range n₀, a₁ := Finset.sum_le_sum fun j _ ↦ hZ_le j ω
        _ = (n₀ : ℝ) * a₁ := by simp
    linarith
  have hTail_prob : 1 / 2 ≤ P.real E_tail := (le_of_lt hm).trans (measureReal_mono hFm_sub)
  have hInter_prob : P.real (E_head ∩ E_tail) = p₁ ^ n₀ * P.real E_tail := by
    rw [measureReal_inter_prefix_suffix hX'_meas hind' n₀ hA_meas hB_meas, hHead_prob]
  have hae_good : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω ∧ 0 ≤ X' j ω := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hX'_ae j, hnonneg j] with ω h1 h2
    exact ⟨h1, h1 ▸ h2⟩
  let G : Set Ω := {ω | ∀ j, X j ω = X' j ω ∧ 0 ≤ X' j ω}
  have hG_ae : (E_head ∩ E_tail ∩ G : Set Ω) =ᵐ[P] E_head ∩ E_tail := by
    filter_upwards [hae_good] with ω hω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  have hSub_target : E_head ∩ E_tail ∩ G ⊆
      {ω | ∀ n : ℕ, 1 ≤ n → (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, X j ω} := by
    rintro ω ⟨⟨hH, hT⟩, hG⟩ n hn
    have hsum_eq : ∑ j ∈ Finset.range n, X j ω = ∑ j ∈ Finset.range n, X' j ω :=
      Finset.sum_congr rfl fun j _ ↦ (hG j).1
    rw [hsum_eq]
    by_cases hle : n ≤ n₀
    · calc (n : ℝ) * δ₁
          ≤ (n : ℝ) * a₁ := mul_le_mul_of_nonneg_left hδ₁_le_a₁ (Nat.cast_nonneg n)
        _ = ∑ _j ∈ Finset.range n, a₁ := by simp
        _ ≤ ∑ j ∈ Finset.range n, X' j ω := Finset.sum_le_sum fun j hj ↦ by
            have hj_lt : j < n₀ := lt_of_lt_of_le (Finset.mem_range.mp hj) hle
            exact hH ⟨j, hj_lt⟩
    · have hgt : n₀ < n := Nat.lt_of_not_ge hle
      have hk_eq : n = n₀ + (n - n₀) := by omega
      rw [hk_eq, Finset.sum_range_add]
      have h1 : ((n₀ + (n - n₀) : ℕ) : ℝ) * δ₁ ≤
          (n₀ : ℝ) * a₁ + ∑ j ∈ Finset.range (n - n₀), Z (n₀ + j) ω :=
        hT (n - n₀) (by omega)
      have hpre : (n₀ : ℝ) * a₁ ≤ ∑ j ∈ Finset.range n₀, X' j ω := by
        calc (n₀ : ℝ) * a₁ = ∑ _j ∈ Finset.range n₀, a₁ := by simp
          _ ≤ ∑ j ∈ Finset.range n₀, X' j ω := Finset.sum_le_sum fun j hj ↦
              hH ⟨j, Finset.mem_range.mp hj⟩
      have hsuf : ∑ j ∈ Finset.range (n - n₀), Z (n₀ + j) ω ≤
          ∑ j ∈ Finset.range (n - n₀), X' (n₀ + j) ω :=
        Finset.sum_le_sum fun j _ ↦ by
          dsimp [Z, g]
          by_cases ha : a₁ ≤ X' (n₀ + j) ω
          · simp [ha]
          · simp [ha, (hG (n₀ + j)).2]
      linarith
  refine ⟨δ₁, hδ₁_pos, p₁ ^ n₀ / 2, by positivity, ?_⟩
  calc p₁ ^ n₀ / 2
      ≤ p₁ ^ n₀ * P.real E_tail := by nlinarith [pow_pos hp₁_pos n₀]
    _ = P.real (E_head ∩ E_tail) := hInter_prob.symm
    _ = P.real (E_head ∩ E_tail ∩ G) := (measureReal_congr hG_ae).symm
    _ ≤ P.real {ω | ∀ n : ℕ, 1 ≤ n → (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, X j ω} :=
      measureReal_mono hSub_target

/-- Convenience wrapper for `exists_pos_linear_lower_bound_prob` when `X 0` is integrable with
strictly positive expectation `0 < ∫ ω, X 0 ω ∂P`. -/
theorem exists_pos_linear_lower_bound_prob_of_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hnonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ X j ω)
    (hint : Integrable (X 0) P) (hmean : 0 < ∫ ω, X 0 ω ∂P) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      δ₂ ≤ P.real {ω | ∀ n : ℕ, 1 ≤ n → (n : ℝ) * δ₁ ≤ ∑ j ∈ Finset.range n, X j ω} := by
  refine exists_pos_linear_lower_bound_prob hind hident hnonneg ?_
  by_contra! hzero
  have hnull : P {ω | 0 < X 0 ω} = 0 := nonpos_iff_eq_zero.mp hzero
  have hae_le : ∀ᵐ ω ∂P, X 0 ω ≤ 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    exact le_of_not_gt hω
  have hint_le : ∫ ω, X 0 ω ∂P ≤ ∫ _ω, (0 : ℝ) ∂P :=
    integral_mono_ae hint (integrable_const 0) hae_le
  simp only [integral_zero] at hint_le
  linarith

end PositiveDriftLowerBound

/-! ### 3. Symmetric Non-Degenerate 1D Random Walk Unboundedness Below -/

section SymmetricRandomWalk

private lemma tendsto_strictSurvivalProb_zero_of_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable (Y j))
    (hind_Y : iIndepFun Y P) (hident_Y : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hsym_Y : ∀ j, IdentDistrib (fun ω ↦ -Y j ω) (Y j) P P) :
    Tendsto (strictSurvivalProb P Y) atTop (𝓝 0) := by
  have hind_negY : iIndepFun (fun j ω ↦ -Y j ω) P :=
    hind_Y.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have h_pi : IdentDistrib (fun ω j ↦ -Y j ω) (fun ω j ↦ Y j ω) P P :=
    IdentDistrib.pi hsym_Y hind_negY hind_Y
  have h_sym_walk : ∀ m : ℕ, IdentDistrib (fun ω ↦ -walkSum Y m ω) (walkSum Y m) P P := fun m ↦ by
    let sumMap : (ℕ → ℝ) → ℝ := fun z ↦ ∑ i ∈ Finset.range m, z i
    have hsum_meas : Measurable sumMap := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hcomp := h_pi.comp hsum_meas
    have hlhs : (sumMap ∘ fun ω j ↦ -Y j ω) = fun ω ↦ -walkSum Y m ω := by
      ext ω; simp [sumMap, walkSum_def, Finset.sum_neg_distrib]
    have hrhs : (sumMap ∘ fun ω j ↦ Y j ω) = walkSum Y m := by
      ext ω; simp [sumMap, walkSum_def]
    rwa [hlhs, hrhs] at hcomp
  have h_prob_sum : ∀ k : ℕ,
      P.real {ω | walkSum Y (k + 1) ω < 0} + P.real {ω | walkSum Y (k + 1) ω ≤ 0} = 1 := fun k ↦ by
    have hm_eq := (h_sym_walk (k + 1)).measure_mem_eq (measurableSet_Iic (a := (0 : ℝ)))
    have hpre : ((fun ω ↦ -walkSum Y (k + 1) ω) ⁻¹' Set.Iic 0) =
        {ω | walkSum Y (k + 1) ω < 0}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, mem_compl_iff, mem_ofPred_eq, not_lt, neg_nonpos]
    have hm_lt : MeasurableSet {ω | walkSum Y (k + 1) ω < 0} := by
      simp_rw [walkSum_def]
      exact measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ hY_meas i) measurable_const
    have hreal_eq : P.real {ω | walkSum Y (k + 1) ω ≤ 0} =
        P.real {ω | walkSum Y (k + 1) ω < 0}ᶜ := by
      rw [measureReal_def, measureReal_def, ← hpre]
      exact congrArg ENNReal.toReal hm_eq.symm
    rw [hreal_eq, measureReal_compl hm_lt, probReal_univ]
    ring
  have h_prod_id : ∀ {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 →
      (∑' n : ℕ, s ^ n * strictSurvivalProb P Y n) *
        (∑' n : ℕ, s ^ n * weakSurvivalProb P Y n) = (1 - s)⁻¹ := by
    intro s hs
    have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    let Z0 : ℕ → Ω → ℝ := fun _ _ ↦ 0
    have hind_Z0 : iIndepFun Z0 P := hind_Y.comp (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ measurable_const)
    have hident_Z0 : ∀ j, IdentDistrib (Z0 j) (Z0 0) P P :=
      fun _ ↦ IdentDistrib.refl aemeasurable_const
    have hZ0_id := tsum_pow_mul_weakSurvivalProb_eq_exp hind_Z0 hident_Z0 hs'
    have hZ0_w : ∀ n, weakSurvivalProb P Z0 n = 1 := fun n ↦ by
      rw [weakSurvivalProb_def]; simp [Z0, walkSum_def]
    have hZ0_p : ∀ k, P.real {ω | walkSum Z0 (k + 1) ω ≤ 0} = 1 := fun k ↦ by
      simp [Z0, walkSum_def]
    simp_rw [hZ0_w, mul_one, hZ0_p, mul_one] at hZ0_id
    rw [tsum_geometric_of_lt_one hs.1.le hs.2] at hZ0_id
    have h_dom : Summable (fun k : ℕ ↦ s ^ (k + 1)) := by
      simp_rw [pow_succ']
      exact (summable_geometric_of_lt_one hs.1.le hs.2).mul_left s
    have h_sum_lt : Summable (fun k : ℕ ↦
        s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum Y (k + 1) ω < 0}) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (div_nonneg (pow_nonneg hs.1.le _) (by positivity)) measureReal_nonneg)
        (fun k ↦ by
          have hp_le : P.real {ω | walkSum Y (k + 1) ω < 0} ≤ 1 :=
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          calc s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum Y (k + 1) ω < 0}
              ≤ s ^ (k + 1) / ((k : ℝ) + 1) * 1 :=
                mul_le_mul_of_nonneg_left hp_le (div_nonneg (pow_nonneg hs.1.le _) (by positivity))
            _ = s ^ (k + 1) / ((k : ℝ) + 1) := mul_one _
            _ ≤ s ^ (k + 1) :=
                div_le_self (pow_nonneg hs.1.le _) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        h_dom
    have h_sum_le : Summable (fun k : ℕ ↦
        s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum Y (k + 1) ω ≤ 0}) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (div_nonneg (pow_nonneg hs.1.le _) (by positivity)) measureReal_nonneg)
        (fun k ↦ by
          have hp_le : P.real {ω | walkSum Y (k + 1) ω ≤ 0} ≤ 1 :=
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          calc s ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum Y (k + 1) ω ≤ 0}
              ≤ s ^ (k + 1) / ((k : ℝ) + 1) * 1 :=
                mul_le_mul_of_nonneg_left hp_le (div_nonneg (pow_nonneg hs.1.le _) (by positivity))
            _ = s ^ (k + 1) / ((k : ℝ) + 1) := mul_one _
            _ ≤ s ^ (k + 1) :=
                div_le_self (pow_nonneg hs.1.le _) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        h_dom
    rw [tsum_pow_mul_strictSurvivalProb_eq_exp hind_Y hident_Y hs',
      tsum_pow_mul_weakSurvivalProb_eq_exp hind_Y hident_Y hs', ← Real.exp_add,
      ← h_sum_lt.tsum_add h_sum_le]
    have h_inner : (fun k : ℕ ↦
        s ^ (k + 1) / (k + 1 : ℝ) * P.real {ω | walkSum Y (k + 1) ω < 0} +
          s ^ (k + 1) / (k + 1 : ℝ) * P.real {ω | walkSum Y (k + 1) ω ≤ 0}) =
        fun k : ℕ ↦ s ^ (k + 1) / (k + 1 : ℝ) := by
      ext k
      rw [← mul_add, h_prob_sum k, mul_one]
    rw [h_inner, ← hZ0_id]
  have h_bdd : BddBelow (Set.range (strictSurvivalProb P Y)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact strictSurvivalProb_nonneg P Y n⟩
  set p : ℝ := ⨅ n : ℕ, strictSurvivalProb P Y n
  have hp_nonneg : 0 ≤ p := le_ciInf fun n ↦ strictSurvivalProb_nonneg P Y n
  have hp_le_one : p ≤ 1 :=
    (ciInf_le h_bdd 0).trans_eq (strictSurvivalProb_zero P Y)
  have h_tendsto : Tendsto (strictSurvivalProb P Y) atTop (𝓝 p) :=
    tendsto_atTop_ciInf (strictSurvivalProb_antitone P Y) h_bdd
  suffices hp_zero : p = 0 by rwa [hp_zero] at h_tendsto
  by_contra hp_ne
  have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp_ne)
  set s : ℝ := max (1 / 2) (1 - p ^ 2 / 2)
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have hs_lt : s < 1 := max_lt (by norm_num) (by nlinarith)
  have h_geom : Summable (fun n : ℕ ↦ s ^ n) := summable_geometric_of_lt_one hs_pos.le hs_lt
  have h_s_strict : Summable (fun n : ℕ ↦ s ^ n * strictSurvivalProb P Y n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg hs_pos.le n) (strictSurvivalProb_nonneg P Y n))
      (fun n ↦ mul_le_of_le_one_right (pow_nonneg hs_pos.le n) (strictSurvivalProb_le_one P Y n))
      h_geom
  have h_s_weak : Summable (fun n : ℕ ↦ s ^ n * weakSurvivalProb P Y n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg hs_pos.le n) (weakSurvivalProb_nonneg P Y n))
      (fun n ↦ mul_le_of_le_one_right (pow_nonneg hs_pos.le n) (weakSurvivalProb_le_one P Y n))
      h_geom
  have h_low_strict : p * (1 - s)⁻¹ ≤ ∑' n : ℕ, s ^ n * strictSurvivalProb P Y n := by
    rw [mul_comm, ← tsum_geometric_of_lt_one hs_pos.le hs_lt, ← h_geom.tsum_mul_right p]
    exact (h_geom.mul_right p).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (ciInf_le h_bdd n) (pow_nonneg hs_pos.le n)) h_s_strict
  have h_low_weak : p * (1 - s)⁻¹ ≤ ∑' n : ℕ, s ^ n * weakSurvivalProb P Y n := by
    rw [mul_comm, ← tsum_geometric_of_lt_one hs_pos.le hs_lt, ← h_geom.tsum_mul_right p]
    exact (h_geom.mul_right p).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left
        ((ciInf_le h_bdd n).trans (strictSurvivalProb_le_weakSurvivalProb P Y n))
        (pow_nonneg hs_pos.le n))
      h_s_weak
  have h_prod := h_prod_id ⟨hs_pos, hs_lt⟩
  have h_inv_pos : 0 < (1 - s)⁻¹ := inv_pos.mpr (sub_pos.mpr hs_lt)
  have h_sq_le : (p * (1 - s)⁻¹) * (p * (1 - s)⁻¹) ≤ (1 - s)⁻¹ := by
    calc (p * (1 - s)⁻¹) * (p * (1 - s)⁻¹)
        ≤ (∑' n : ℕ, s ^ n * strictSurvivalProb P Y n) *
            (∑' n : ℕ, s ^ n * weakSurvivalProb P Y n) :=
          mul_le_mul h_low_strict h_low_weak (by positivity)
            (le_trans (by positivity) h_low_strict)
      _ = (1 - s)⁻¹ := h_prod
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have h_p2 : p ^ 2 ≤ 1 - s := by
    have hmul := mul_le_mul_of_nonneg_right h_sq_le (sq_nonneg (1 - s))
    have hlhs : (p * (1 - s)⁻¹) * (p * (1 - s)⁻¹) * (1 - s) ^ 2 = p ^ 2 := by
      field_simp [h1s_pos.ne']
    have hrhs : (1 - s)⁻¹ * (1 - s) ^ 2 = 1 - s := by
      field_simp [h1s_pos.ne']
    linarith
  have hs_ge : 1 - p ^ 2 / 2 ≤ s := le_max_right _ _
  nlinarith

/-- **Spitzer fluctuation theorem for symmetric 1D random walks**: if `ξ : ℕ → Ω → ℝ` is a sequence
of mutually independent, identically distributed, symmetric (`-ξ 0` has the same law as `ξ 0`),
non-degenerate (`0 < P {ω | ξ 0 ω ≠ 0}`) random variables on a probability space `(Ω, P)`, then
almost surely the partial sums `∑ k ∈ Finset.range n, ξ k ω` (`n ≥ 1`) are unbounded below. -/
theorem ae_forall_exists_walkSum_lt_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hident : ∀ j, IdentDistrib (ξ j) (ξ 0) P P)
    (hsym : IdentDistrib (fun ω ↦ -ξ 0 ω) (ξ 0) P P)
    (hne : 0 < P {ω | ξ 0 ω ≠ 0}) :
    ∀ᵐ ω ∂P, ∀ B : ℝ, ∃ n ≥ 1, ∑ k ∈ Finset.range n, ξ k ω < -B := by
  let ξ' : ℕ → Ω → ℝ := fun j ↦ (hident j).aemeasurable_fst.mk (ξ j)
  have hξ'_meas : ∀ j, Measurable (ξ' j) := fun j ↦ (hident j).aemeasurable_fst.measurable_mk
  have hξ'_ae : ∀ j, ξ j =ᵐ[P] ξ' j := fun j ↦ (hident j).aemeasurable_fst.ae_eq_mk
  have hind' : iIndepFun ξ' P := hind.congr hξ'_ae
  have hident' : ∀ j, IdentDistrib (ξ' j) (ξ' 0) P P := fun j ↦
    (IdentDistrib.of_ae_eq (hident j).aemeasurable_fst (hξ'_ae j)).symm.trans
      ((hident j).trans (IdentDistrib.of_ae_eq (hident 0).aemeasurable_fst (hξ'_ae 0)))
  have hsym' : IdentDistrib (fun ω ↦ -ξ' 0 ω) (ξ' 0) P P := by
    have hneg_ae : (fun ω ↦ -ξ 0 ω) =ᵐ[P] (fun ω ↦ -ξ' 0 ω) :=
      (hξ'_ae 0).mono fun _ hω ↦ congrArg Neg.neg hω
    exact (IdentDistrib.of_ae_eq (hident 0).aemeasurable_fst.neg hneg_ae).symm.trans
      (hsym.trans (IdentDistrib.of_ae_eq (hident 0).aemeasurable_fst (hξ'_ae 0)))
  have hne' : 0 < P {ω | ξ' 0 ω ≠ 0} := by
    have hcongr : {ω | ξ 0 ω ≠ 0} =ᵐ[P] {ω | ξ' 0 ω ≠ 0} :=
      (hξ'_ae 0).mono fun _ hω ↦ by simp [hω]
    rwa [← measure_congr hcongr]
  have hpos' : 0 < P {ω | 0 < ξ' 0 ω} := by
    have hunion : {ω | ξ' 0 ω ≠ 0} = {ω | ξ' 0 ω < 0} ∪ {ω | 0 < ξ' 0 ω} := by
      ext ω; exact ne_iff_lt_or_gt
    have hsym_eq : P {ω | ξ' 0 ω < 0} = P {ω | 0 < ξ' 0 ω} := by
      have hm := hsym'.measure_mem_eq (measurableSet_Ioi (a := (0 : ℝ)))
      have hpre : ((fun ω ↦ -ξ' 0 ω) ⁻¹' Set.Ioi 0) = {ω | ξ' 0 ω < 0} := by
        ext ω; simp
      rwa [hpre] at hm
    by_contra! hzero
    have hnull : P {ω | 0 < ξ' 0 ω} = 0 := nonpos_iff_eq_zero.mp hzero
    have hle := measure_union_le {ω | ξ' 0 ω < 0} {ω | 0 < ξ' 0 ω} (μ := P)
    rw [← hunion, hsym_eq, hnull, add_zero] at hle
    exact (not_le_of_gt hne') hle
  obtain ⟨a, ha_pos, hr_pos⟩ := exists_pos_measureReal_Ici_of_measure_Ioi_pos hpos'
  set r : ℝ := P.real {ω | a ≤ ξ' 0 ω}
  let Y : ℕ → Ω → ℝ := fun j ω ↦ -ξ' j ω
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hξ'_meas j).neg
  have hind_Y : iIndepFun Y P := hind'.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hident_Y : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦ (hident' j).comp measurable_neg
  have hsym_Y : ∀ j, IdentDistrib (fun ω ↦ -Y j ω) (Y j) P P := fun j ↦ by
    have hnegY : (fun ω ↦ -Y j ω) = ξ' j := by ext ω; simp [Y]
    rw [hnegY]
    exact (hident' j).trans (hsym'.symm.trans (hident_Y j).symm)
  have h_surv_zero := tendsto_strictSurvivalProb_zero_of_symm hY_meas hind_Y hident_Y hsym_Y
  have h_null_nat : ∀ K : ℕ,
      P {ω | ∀ n : ℕ, 1 ≤ n → -(K : ℝ) ≤ walkSum ξ' n ω} = 0 := fun K ↦ by
    set B : ℝ := (K : ℝ)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (B / a)
    set m : ℕ := m₀ + 1
    have hm_pos : 1 ≤ m := Nat.le_add_left 1 m₀
    have hB_lt : B < (m : ℝ) * a := by
      have hm_gt : B / a < (m : ℝ) := lt_trans hm₀ (by exact_mod_cast Nat.lt_succ_self m₀)
      exact (div_lt_iff₀ ha_pos).mp hm_gt
    let A_set : Set (Set.Iio m → ℝ) := {u | ∀ i : Set.Iio m, a ≤ u i}
    have hA_meas : MeasurableSet A_set := by
      have : Countable (Set.Iio m) := Subtype.countable
      rw [show A_set = ⋂ i : Set.Iio m, {u | a ≤ u i} by ext; simp [A_set]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
    let E_head : Set Ω := (fun ω (i : Set.Iio m) ↦ ξ' i ω) ⁻¹' A_set
    have hHead_prob : P.real E_head = r ^ m := by
      have hHead_eq : E_head = {ω | ∀ j < m, a ≤ ξ' j ω} := by ext ω; simp [E_head, A_set]
      rw [hHead_eq, measureReal_forall_lt_ge_eq_pow hind' hident' a m]
    let E_all : Set Ω := {ω | ∀ n : ℕ, 1 ≤ n → -B ≤ walkSum ξ' n ω}
    have h_bound : ∀ N : ℕ, r ^ m * P.real E_all ≤ strictSurvivalProb P Y (m + N) := fun N ↦ by
      let B_N : Set (ℕ → ℝ) :=
        {v | ∀ k ∈ Finset.Icc 1 N, -B ≤ ∑ j ∈ Finset.range k, v j}
      have hBN_meas : MeasurableSet B_N := by
        rw [show B_N = ⋂ k ∈ Finset.Icc 1 N, {v : ℕ → ℝ | -B ≤ ∑ j ∈ Finset.range k, v j} by
          ext; simp [B_N]]
        exact Finset.measurableSet_biInter _ fun k _ ↦
          measurableSet_le measurable_const
            (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
      let E_tail : Set Ω := (fun ω k ↦ ξ' (m + k) ω) ⁻¹' B_N
      let G_N : Set Ω := (fun ω k ↦ ξ' k ω) ⁻¹' B_N
      have h_shift_pi : IdentDistrib (fun ω j ↦ ξ' (m + j) ω) (fun ω j ↦ ξ' j ω) P P :=
        IdentDistrib.pi (fun j ↦ (hident' (m + j)).trans (hident' j).symm)
          (hind'.precomp (add_right_injective m)) hind'
      have hTail_eq_G : P.real E_tail = P.real G_N := by
        rw [measureReal_def, measureReal_def]
        exact congrArg ENNReal.toReal (h_shift_pi.measure_mem_eq hBN_meas)
      have hAll_sub_G : E_all ⊆ G_N := fun ω hω k hk ↦ by
        simpa only [walkSum_def] using hω k (Finset.mem_Icc.mp hk).1
      have hInter_prob : P.real (E_head ∩ E_tail) = r ^ m * P.real G_N := by
        rw [measureReal_inter_prefix_suffix hξ'_meas hind' m hA_meas hBN_meas, hHead_prob,
          hTail_eq_G]
      have hSub_surv : E_head ∩ E_tail ⊆
          {ω | ∀ k ∈ Finset.Icc 1 (m + N), walkSum Y k ω < 0} := by
        rintro ω ⟨hH, hT⟩ k hk
        have hk_bounds := Finset.mem_Icc.mp hk
        have hY_neg : walkSum Y k ω = -walkSum ξ' k ω := by
          simp [Y, walkSum_def, Finset.sum_neg_distrib]
        rw [hY_neg, neg_lt_zero]
        by_cases hkm : k ≤ m
        · have hpre : (k : ℝ) * a ≤ walkSum ξ' k ω := by
            rw [walkSum_def]
            calc (k : ℝ) * a = ∑ _j ∈ Finset.range k, a := by simp
              _ ≤ ∑ j ∈ Finset.range k, ξ' j ω := Finset.sum_le_sum fun j hj ↦
                  hH ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hkm⟩
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_bounds.1
          nlinarith
        · have hmk : m < k := Nat.lt_of_not_ge hkm
          have hk_split : k = m + (k - m) := by omega
          rw [hk_split, walkSum_add]
          have hpre : (m : ℝ) * a ≤ walkSum ξ' m ω := by
            rw [walkSum_def]
            calc (m : ℝ) * a = ∑ _j ∈ Finset.range m, a := by simp
              _ ≤ ∑ j ∈ Finset.range m, ξ' j ω := Finset.sum_le_sum fun j hj ↦
                  hH ⟨j, Finset.mem_range.mp hj⟩
          have hsuf : -B ≤ walkSum (fun j ↦ ξ' (m + j)) (k - m) ω := by
            rw [walkSum_def]
            exact hT (k - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          linarith
      calc r ^ m * P.real E_all
          ≤ r ^ m * P.real G_N :=
            mul_le_mul_of_nonneg_left (measureReal_mono hAll_sub_G) (pow_nonneg hr_pos.le m)
        _ = P.real (E_head ∩ E_tail) := hInter_prob.symm
        _ ≤ strictSurvivalProb P Y (m + N) := by
            rw [strictSurvivalProb_def]
            exact measureReal_mono hSub_surv
    have h_shift_zero : Tendsto (fun N ↦ strictSurvivalProb P Y (m + N)) atTop (𝓝 0) :=
      (h_surv_zero.comp (tendsto_add_atTop_nat m)).congr fun N ↦ by
        dsimp only [Function.comp_apply]; rw [Nat.add_comm]
    have h_le_zero : r ^ m * P.real E_all ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h_shift_zero (Eventually.of_forall h_bound)
    have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
    have hE_zero : P.real E_all = 0 :=
      le_antisymm (by nlinarith) measureReal_nonneg
    exact (measureReal_eq_zero_iff (h := measure_ne_top P E_all)).mp hE_zero
  have hae_nat : ∀ᵐ ω ∂P, ∀ K : ℕ, ∃ n : ℕ, 1 ≤ n ∧ walkSum ξ' n ω < -(K : ℝ) := by
    rw [ae_all_iff]
    intro K
    filter_upwards [compl_mem_ae_iff.mpr (h_null_nat K)] with ω hω
    by_contra! hall
    exact hω hall
  filter_upwards [hae_nat, ae_all_iff.mpr hξ'_ae] with ω hω h_eq B
  obtain ⟨K, hBK⟩ := exists_nat_ge B
  obtain ⟨n, hn1, hlt⟩ := hω K
  refine ⟨n, hn1, ?_⟩
  have hsum_eq : ∑ k ∈ Finset.range n, ξ k ω = walkSum ξ' n ω := by
    rw [walkSum_def]
    exact Finset.sum_congr rfl fun k _ ↦ h_eq k
  linarith

private lemma iIndepFun_pair_of_sumElim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ₀ Δ₁ : ℕ → Ω → ℝ}
    (h0_meas : ∀ k, Measurable (Δ₀ k)) (h1_meas : ∀ k, Measurable (Δ₁ k))
    (hind : iIndepFun (Sum.elim Δ₀ Δ₁) P) :
    iIndepFun (fun k ω ↦ (Δ₀ k ω, Δ₁ k ω)) P := by
  let W : ℕ ⊕ ℕ → Ω → ℝ := Sum.elim Δ₀ Δ₁
  have hW_meas : ∀ u, Measurable (W u) := Sum.rec h0_meas h1_meas
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsets_s : ∀ i ∈ s, MeasurableSet (sets i) :=
      fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)
    have hset_a : MeasurableSet (sets a) := hsets a (Finset.mem_insert_self a s)
    let Sa : Set (ℕ ⊕ ℕ) := {Sum.inl a, Sum.inr a}
    let Ss : Set (ℕ ⊕ ℕ) := {u | ∃ i ∈ s, u = Sum.inl i ∨ u = Sum.inr i}
    have h_disj : Disjoint Sa Ss := by
      refine Set.disjoint_left.mpr ?_
      rintro u hu ⟨i, hi, hui⟩
      rcases hu with rfl | rfl <;> rcases hui with h | h <;> cases h <;> exact ha hi
    have h_split := hind.indepFun_set Sa Ss h_disj hW_meas
    let φ : (Sa → ℝ) → ℝ × ℝ :=
      fun z ↦ (z ⟨Sum.inl a, Or.inl rfl⟩, z ⟨Sum.inr a, Or.inr rfl⟩)
    have hφ : Measurable φ :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    let ψ : (Ss → ℝ) → (s → ℝ × ℝ) := fun z i ↦
      (z ⟨Sum.inl i.1, ⟨i.1, i.2, Or.inl rfl⟩⟩, z ⟨Sum.inr i.1, ⟨i.1, i.2, Or.inr rfl⟩⟩)
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have h_ind_pair : IndepFun (fun ω ↦ (Δ₀ a ω, Δ₁ a ω))
        (fun ω (i : s) ↦ (Δ₀ i.1 ω, Δ₁ i.1 ω)) P := h_split.comp hφ hψ
    let T_s : Set (s → ℝ × ℝ) := Set.univ.pi fun i : s ↦ sets i.1
    have hTs_meas : MeasurableSet T_s := MeasurableSet.univ_pi fun i ↦ hsets_s i.1 i.2
    have hpre_s : (fun ω (i : s) ↦ (Δ₀ i.1 ω, Δ₁ i.1 ω)) ⁻¹' T_s =
        ⋂ i ∈ s, (fun ω ↦ (Δ₀ i ω, Δ₁ i ω)) ⁻¹' sets i := by
      ext ω; simp [T_s]
    have hm := indepFun_iff_measure_inter_preimage_eq_mul.mp h_ind_pair
      (sets a) T_s hset_a hTs_meas
    rw [hpre_s] at hm
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hm, ih hsets_s]

/-- **Unboundedness below of i.i.d. spreading-delay differences with positive variance**: if
`Δ₀, Δ₁ : ℕ → Ω → ℝ` are jointly independent (`iIndepFun (Sum.elim Δ₀ Δ₁) P`) and identically
distributed with `0 < variance (Δ₀ 0) P`, then almost surely the partial sums
`∑ k ∈ Finset.range n, (Δ₁ k ω - Δ₀ k ω)` (`n ≥ 1`) are unbounded below. -/
theorem ae_forall_exists_diff_sum_lt_of_variance_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ₀ Δ₁ : ℕ → Ω → ℝ}
    (hind : iIndepFun (Sum.elim Δ₀ Δ₁) P)
    (hident₀ : ∀ k, IdentDistrib (Δ₀ k) (Δ₀ 0) P P)
    (hident₁ : ∀ k, IdentDistrib (Δ₁ k) (Δ₀ 0) P P)
    (hvar : 0 < variance (Δ₀ 0) P) :
    ∀ᵐ ω ∂P, ∀ B : ℝ, ∃ n ≥ 1, ∑ k ∈ Finset.range n, (Δ₁ k ω - Δ₀ k ω) < -B := by
  let Δ₀' : ℕ → Ω → ℝ := fun k ↦ (hident₀ k).aemeasurable_fst.mk (Δ₀ k)
  let Δ₁' : ℕ → Ω → ℝ := fun k ↦ (hident₁ k).aemeasurable_fst.mk (Δ₁ k)
  have h0_meas : ∀ k, Measurable (Δ₀' k) := fun k ↦ (hident₀ k).aemeasurable_fst.measurable_mk
  have h1_meas : ∀ k, Measurable (Δ₁' k) := fun k ↦ (hident₁ k).aemeasurable_fst.measurable_mk
  have h0_ae : ∀ k, Δ₀ k =ᵐ[P] Δ₀' k := fun k ↦ (hident₀ k).aemeasurable_fst.ae_eq_mk
  have h1_ae : ∀ k, Δ₁ k =ᵐ[P] Δ₁' k := fun k ↦ (hident₁ k).aemeasurable_fst.ae_eq_mk
  have hind' : iIndepFun (Sum.elim Δ₀' Δ₁') P :=
    hind.congr (Sum.rec h0_ae h1_ae)
  have hident₀' : ∀ k, IdentDistrib (Δ₀' k) (Δ₀' 0) P P := fun k ↦
    (IdentDistrib.of_ae_eq (hident₀ k).aemeasurable_fst (h0_ae k)).symm.trans
      ((hident₀ k).trans (IdentDistrib.of_ae_eq (hident₀ 0).aemeasurable_fst (h0_ae 0)))
  have hident₁' : ∀ k, IdentDistrib (Δ₁' k) (Δ₀' 0) P P := fun k ↦
    (IdentDistrib.of_ae_eq (hident₁ k).aemeasurable_fst (h1_ae k)).symm.trans
      ((hident₁ k).trans (IdentDistrib.of_ae_eq (hident₀ 0).aemeasurable_fst (h0_ae 0)))
  have hind_pair : iIndepFun (fun k ω ↦ (Δ₀' k ω, Δ₁' k ω)) P :=
    iIndepFun_pair_of_sumElim h0_meas h1_meas hind'
  let ξ' : ℕ → Ω → ℝ := fun k ω ↦ Δ₁' k ω - Δ₀' k ω
  have hind_ξ' : iIndepFun ξ' P :=
    hind_pair.comp (fun _ p ↦ p.2 - p.1) (fun _ ↦ measurable_snd.sub measurable_fst)
  have hind_01 : ∀ k, IndepFun (Δ₀' k) (Δ₁' k) P := fun k ↦
    hind'.indepFun (i := Sum.inl k) (j := Sum.inr k) (by simp)
  have hident_pair : ∀ k,
      IdentDistrib (fun ω ↦ (Δ₀' k ω, Δ₁' k ω)) (fun ω ↦ (Δ₀' 0 ω, Δ₁' 0 ω)) P P :=
    fun k ↦ IdentDistrib.prodMk (hident₀' k)
      ((hident₁' k).trans (hident₁' 0).symm) (hind_01 k) (hind_01 0)
  have hident_ξ' : ∀ k, IdentDistrib (ξ' k) (ξ' 0) P P := fun k ↦
    (hident_pair k).comp (measurable_snd.sub measurable_fst)
  have hsym_pair :
      IdentDistrib (fun ω ↦ (Δ₁' 0 ω, Δ₀' 0 ω)) (fun ω ↦ (Δ₀' 0 ω, Δ₁' 0 ω)) P P :=
    IdentDistrib.prodMk (hident₁' 0) (hident₁' 0).symm (hind_01 0).symm (hind_01 0)
  have hsym_ξ' : IdentDistrib (fun ω ↦ -ξ' 0 ω) (ξ' 0) P P := by
    have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) :=
      measurable_snd.sub measurable_fst
    have hcomp := hsym_pair.comp hsub_meas
    simpa only [Function.comp_def, ξ', neg_sub] using hcomp
  have hne_ξ' : 0 < P {ω | ξ' 0 ω ≠ 0} := by
    have hvar' : 0 < variance (Δ₀' 0) P := (variance_congr (h0_ae 0)) ▸ hvar
    have hLp0 : MemLp (Δ₀' 0) 2 P :=
      memLp_two_of_variance_ne_zero (h0_meas 0).aestronglyMeasurable hvar'.ne'
    have hLp1 : MemLp (Δ₁' 0) 2 P := (hident₁' 0).symm.memLp_snd hLp0
    have hvar1 : variance (Δ₁' 0) P = variance (Δ₀' 0) P := (hident₁' 0).variance_eq
    have hvar_ξ' : variance (ξ' 0) P = variance (Δ₁' 0) P + variance (Δ₀' 0) P := by
      have h_sub : ξ' 0 = Δ₁' 0 + (-Δ₀' 0) := by ext ω; simp [ξ', sub_eq_add_neg]
      rw [h_sub, ((hind_01 0).symm.neg_right).variance_add hLp1 hLp0.neg, variance_neg]
    by_contra! hzero
    have hnull : P {ω | ξ' 0 ω ≠ 0} = 0 := nonpos_iff_eq_zero.mp hzero
    have hae_zero : ξ' 0 =ᵐ[P] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
      simpa using hω
    have hv0 : variance (ξ' 0) P = 0 := (variance_congr hae_zero).trans (by simp)
    linarith
  filter_upwards [ae_forall_exists_walkSum_lt_of_symm hind_ξ' hident_ξ' hsym_ξ' hne_ξ',
    ae_all_iff.mpr h0_ae, ae_all_iff.mpr h1_ae] with ω hω h0 h1 B
  obtain ⟨n, hn1, hlt⟩ := hω B
  refine ⟨n, hn1, ?_⟩
  have hsum_eq : ∑ k ∈ Finset.range n, (Δ₁ k ω - Δ₀ k ω) = ∑ k ∈ Finset.range n, ξ' k ω :=
    Finset.sum_congr rfl fun k _ ↦ by simp [ξ', h0 k, h1 k]
  rwa [hsum_eq]

end SymmetricRandomWalk

/-! ### 4. Exponential Laws, Variance Series, Hoeffding Tail, and Product Association -/

section ExponentialAndConcentration

private lemma expMeasure_one_Ici_eq_Ioi (t : ℝ) :
    expMeasure 1 (Set.Ici t) = expMeasure 1 (Set.Ioi t) := by
  refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
  have hsub : Set.Ici t ⊆ Set.Ioi t ∪ {t} := fun x hx ↦
    (lt_or_eq_of_le hx).imp_right fun h ↦ by simp [h.symm]
  calc expMeasure 1 (Set.Ici t)
      ≤ expMeasure 1 (Set.Ioi t ∪ {t}) := measure_mono hsub
    _ ≤ expMeasure 1 (Set.Ioi t) + expMeasure 1 {t} := measure_union_le _ _
    _ = expMeasure 1 (Set.Ioi t) := by rw [measure_singleton, add_zero]

/-- Strict upper-tail probability `P.real {ω | t < X ω} = exp (-t)` (`t ≥ 0`) for a unit-rate
exponential random variable `HasLaw X (expMeasure 1) P`. -/
theorem measureReal_gt_of_hasLaw_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < X ω} = Real.exp (-t) := by
  have hpre : {ω | t < X ω} = X ⁻¹' Set.Ioi t := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi, hX.map_eq,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos t, ite_eq_left ht, one_mul]

/-- Weak upper-tail probability `P.real {ω | t ≤ X ω} = exp (-t)` (`t ≥ 0`) for a unit-rate
exponential random variable `HasLaw X (expMeasure 1) P`. -/
theorem measureReal_ge_of_hasLaw_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ X ω} = Real.exp (-t) := by
  have hpre : {ω | t ≤ X ω} = X ⁻¹' Set.Ici t := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici, hX.map_eq,
    measureReal_def, expMeasure_one_Ici_eq_Ioi t, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos t, ite_eq_left ht, one_mul]

/-- Cumulative distribution probability `P.real {ω | X ω ≤ t} = 1 - exp (-t)` (`t ≥ 0`) for a
unit-rate exponential random variable `HasLaw X (expMeasure 1) P`. -/
theorem measureReal_le_of_hasLaw_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X ω ≤ t} = 1 - Real.exp (-t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpre : {ω | X ω ≤ t} = X ⁻¹' Set.Iic t := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, hX.map_eq,
    ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos t, ite_eq_left ht, one_mul]

/-- Strict cumulative probability `P.real {ω | X ω < t} = 1 - exp (-t)` (`t ≥ 0`) for a
unit-rate exponential random variable `HasLaw X (expMeasure 1) P`. -/
theorem measureReal_lt_of_hasLaw_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X ω < t} = 1 - Real.exp (-t) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpre : {ω | X ω < t} = X ⁻¹' Set.Iio t := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Iio, hX.map_eq,
    ← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ,
    measureReal_def, expMeasure_one_Ici_eq_Ioi t, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos t, ite_eq_left ht, one_mul]

/-- The Laplace transform `∫ ω, exp (-Θ ω) ∂P` of an almost-everywhere measurable, almost-surely
nonnegative random variable `Θ` on a probability space `(Ω, P)` is strictly positive. -/
theorem integral_exp_neg_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ : Ω → ℝ} (hΘ_meas : AEMeasurable Θ P)
    (hΘ : ∀ᵐ ω ∂P, 0 ≤ Θ ω) :
    0 < ∫ ω, Real.exp (-Θ ω) ∂P := by
  have hm : AEMeasurable (fun ω ↦ Real.exp (-Θ ω)) P :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable hΘ_meas
  have hint : Integrable (fun ω ↦ Real.exp (-Θ ω)) P :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (hΘ.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω))
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ (Real.exp_pos (-Θ ω)).le) hint]
  have hsupp : Function.support (fun ω ↦ Real.exp (-Θ ω)) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (Real.exp_pos (-Θ ω)).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- For a mutually independent sequence `X : ℕ → Ω → ℝ` of unit-rate exponential random variables
and any nonnegative threshold sequence `s : ℕ → ℝ`,
`P.real {ω | ∀ k, X k ω ≤ s k} = seqProdProb (fun k ↦ 1 - exp (-s k))`. -/
theorem measureReal_forall_le_of_iIndepFun_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) :
    P.real {ω | ∀ k, X k ω ≤ s k} = seqProdProb (fun k ↦ 1 - Real.exp (-s k)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let X' : ℕ → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (X k)
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hlaw k).aemeasurable.measurable_mk
  have hX'_ae : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hind' : iIndepFun X' P := hind.congr hX'_ae
  have hlaw' : ∀ k, HasLaw (X' k) (expMeasure 1) P := fun k ↦ (hlaw k).congr (hX'_ae k).symm
  have hae_set : ({ω | ∀ k, X k ω ≤ s k} : Set Ω) =ᵐ[P] {ω | ∀ k, X' k ω ≤ s k} := by
    filter_upwards [ae_all_iff.mpr hX'_ae] with ω hω
    exact forall_congr' fun k ↦ (hω k) ▸ Iff.rfl
  rw [measureReal_congr hae_set]
  let E : ℕ → Set Ω := fun N ↦ ⋂ k ∈ Finset.range N, {ω | X' k ω ≤ s k}
  have hE_meas : ∀ N, MeasurableSet (E N) := fun N ↦
    Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le (hX'_meas k) measurable_const
  have hE_anti : Antitone E := fun m n hmn ↦
    Set.biInter_subset_biInter_left (Finset.range_mono hmn)
  have hInter_eq : {ω | ∀ k, X' k ω ≤ s k} = ⋂ N : ℕ, E N := by
    ext ω; simp only [E, mem_iInter, Finset.mem_range, mem_ofPred_eq]
    exact ⟨fun h _ k _ ↦ h k, fun h k ↦ h (k + 1) k (Nat.lt_succ_self k)⟩
  have hE_prob : ∀ N, P.real (E N) = ∏ k ∈ Finset.range N, (1 - Real.exp (-s k)) := fun N ↦ by
    have hm_comap : ∀ k ∈ Finset.range N,
        MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (X' k)] {ω | X' k ω ≤ s k} :=
      fun k _ ↦ ⟨Set.Iic (s k), measurableSet_Iic, rfl⟩
    rw [measureReal_def, hind'.meas_biInter hm_comap, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [← measureReal_def, measureReal_le_of_hasLaw_expMeasure_one (hlaw' k) (hs k)]
  have h_tendsto_P : Tendsto (fun N ↦ P.real (E N)) atTop (𝓝 (P.real (⋂ N, E N))) := by
    have hm := tendsto_measure_iInter_atTop (μ := P)
      (fun N ↦ (hE_meas N).nullMeasurableSet) hE_anti ⟨0, measure_ne_top P _⟩
    have h_toReal := (ENNReal.tendsto_toReal (measure_ne_top P (⋂ N, E N))).comp hm
    exact h_toReal.congr fun _ ↦ rfl
  have hp_Icc : ∀ k, 1 - Real.exp (-s k) ∈ Set.Icc 0 1 := fun k ↦
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hs k))),
      sub_le_self 1 (Real.exp_nonneg _)⟩
  have h_tendsto_prod := tendsto_prod_range_seqProdProb hp_Icc
  simp_rw [← hE_prob] at h_tendsto_prod
  rw [hInter_eq]
  exact tendsto_nhds_unique h_tendsto_P h_tendsto_prod

/-- **Fubini–Tonelli threshold identity for independent unit-rate exponentials**: if
`X : ℕ → Ω → ℝ` is a mutually independent sequence of unit-rate exponential random variables
independent of a measurable random element `Z : Ω → α`, `B : Set α` is measurable, and
`σ : α → ℕ → ℝ` is coordinatewise measurable and nonnegative, then
`P.real {ω | Z ω ∈ B ∧ ∀ k, X k ω ≤ σ (Z ω) k} =`
`∫ ω in Z ⁻¹' B, seqProdProb (fun k ↦ 1 - exp (-σ (Z ω) k)) ∂P`. -/
theorem measureReal_inter_forall_le_eq_setIntegral_seqProdProb {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → ℝ} {Z : Ω → α}
    (hind : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P)
    (hZ : Measurable Z) (hind_XZ : IndepFun (fun ω k ↦ X k ω) Z P)
    {B : Set α} (hB : MeasurableSet B) {σ : α → ℕ → ℝ}
    (hσ_meas : ∀ k, Measurable (fun z ↦ σ z k)) (hσ_nonneg : ∀ z k, 0 ≤ σ z k) :
    P.real {ω | Z ω ∈ B ∧ ∀ k, X k ω ≤ σ (Z ω) k} =
      ∫ ω in Z ⁻¹' B, seqProdProb (fun k ↦ 1 - Real.exp (-σ (Z ω) k)) ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let X' : ℕ → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (X k)
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hlaw k).aemeasurable.measurable_mk
  have hX'_ae : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hind' : iIndepFun X' P := hind.congr hX'_ae
  have hlaw' : ∀ k, HasLaw (X' k) (expMeasure 1) P := fun k ↦ (hlaw k).congr (hX'_ae k).symm
  have hvec_meas : Measurable (fun ω k ↦ X' k ω) := measurable_pi_iff.mpr hX'_meas
  have hvec_ae : (fun ω k ↦ X k ω) =ᵐ[P] (fun ω k ↦ X' k ω) :=
    (ae_all_iff.mpr hX'_ae).mono fun _ hω ↦ funext hω
  have hind_X'Z : IndepFun (fun ω k ↦ X' k ω) Z P := hind_XZ.congr hvec_ae .rfl
  have hae_lhs : ({ω | Z ω ∈ B ∧ ∀ k, X k ω ≤ σ (Z ω) k} : Set Ω) =ᵐ[P]
      {ω | Z ω ∈ B ∧ ∀ k, X' k ω ≤ σ (Z ω) k} := by
    filter_upwards [ae_all_iff.mpr hX'_ae] with ω hω
    exact and_congr_right' (forall_congr' fun k ↦ (hω k) ▸ Iff.rfl)
  rw [measureReal_congr hae_lhs]
  let μX : Measure (ℕ → ℝ) := P.map (fun ω k ↦ X' k ω)
  let μZ : Measure α := P.map Z
  have : IsProbabilityMeasure μX := ⟨by rw [Measure.map_apply hvec_meas MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure μZ := ⟨by rw [Measure.map_apply hZ MeasurableSet.univ]; simp⟩
  have h_prod_eq : P.map (fun ω ↦ (Z ω, fun k ↦ X' k ω)) = μZ.prod μX :=
    hind_X'Z.symm.map_prod_eq_prod_map_map hZ.aemeasurable hvec_meas.aemeasurable
  let M : Set (α × (ℕ → ℝ)) := {p | p.1 ∈ B ∧ ∀ k, p.2 k ≤ σ p.1 k}
  have hM_meas : MeasurableSet M := by
    have hM_eq : M = (Prod.fst ⁻¹' B) ∩
        ⋂ k : ℕ, {p : α × (ℕ → ℝ) | p.2 k ≤ σ p.1 k} := by
      ext p; simp [M]
    rw [hM_eq]
    exact (hB.preimage measurable_fst).inter (MeasurableSet.iInter fun k ↦
      measurableSet_le ((measurable_pi_apply k).comp measurable_snd)
        ((hσ_meas k).comp measurable_fst))
  have h_coord_ind : iIndepFun (fun k (u : ℕ → ℝ) ↦ u k) μX := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hm_S : ∀ k ∈ S, MeasurableSet (sets k) := hsets
    have hpre_inter : (⋂ k ∈ S, (fun u : ℕ → ℝ ↦ u k) ⁻¹' sets k) =
        {u : ℕ → ℝ | ∀ k ∈ S, u k ∈ sets k} := by ext u; simp
    have hmeas_inter : MeasurableSet {u : ℕ → ℝ | ∀ k ∈ S, u k ∈ sets k} := by
      rw [← hpre_inter]
      exact Finset.measurableSet_biInter S fun k hk ↦ (hm_S k hk).preimage (measurable_pi_apply k)
    rw [hpre_inter, Measure.map_apply hvec_meas hmeas_inter]
    have hpre_X' : ((fun ω k ↦ X' k ω) ⁻¹' {u : ℕ → ℝ | ∀ k ∈ S, u k ∈ sets k}) =
        ⋂ k ∈ S, X' k ⁻¹' sets k := by ext ω; simp
    rw [hpre_X', hind'.measure_inter_preimage_eq_mul S hm_S]
    exact Finset.prod_congr rfl fun k hk ↦
      (Measure.map_apply hvec_meas ((hm_S k hk).preimage (measurable_pi_apply k))).symm
  have h_coord_law : ∀ k, HasLaw (fun u : ℕ → ℝ ↦ u k) (expMeasure 1) μX := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, by
      rw [Measure.map_map (measurable_pi_apply k) hvec_meas]
      exact (hlaw' k).map_eq⟩
  have h_slice : ∀ z : α,
      μX.real {u : ℕ → ℝ | ∀ k, u k ≤ σ z k} =
        seqProdProb (fun k ↦ 1 - Real.exp (-σ z k)) := fun z ↦
    measureReal_forall_le_of_iIndepFun_expMeasure_one h_coord_ind h_coord_law (hσ_nonneg z)
  let φ : α → ℝ := fun z ↦ seqProdProb (fun k ↦ 1 - Real.exp (-σ z k))
  have hφ_Icc : ∀ k z, 1 - Real.exp (-σ z k) ∈ Set.Icc 0 1 := fun k z ↦
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hσ_nonneg z k))),
      sub_le_self 1 (Real.exp_nonneg _)⟩
  have hφ_meas : Measurable φ := measurable_seqProdProb
    (fun k ↦ measurable_const.sub (Real.continuous_exp.measurable.comp (hσ_meas k).neg)) hφ_Icc
  have h_lintegral : (μZ.prod μX) M =
      ∫⁻ z, (B.indicator (fun y ↦ ENNReal.ofReal (φ y)) z) ∂μZ := by
    rw [Measure.prod_apply hM_meas]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ B
    · have hpre_M : Prod.mk z ⁻¹' M = {u : ℕ → ℝ | ∀ k, u k ≤ σ z k} := by
        ext u; simp [M, hz]
      rw [Set.indicator_of_mem hz]
      dsimp only [φ]
      rw [← h_slice z, ofReal_measureReal (measure_ne_top μX _), hpre_M]
    · have hpre_M : Prod.mk z ⁻¹' M = ∅ := by ext u; simp [M, hz]
      simp [hz, hpre_M]
  have h_lhs_eq : P {ω | Z ω ∈ B ∧ ∀ k, X' k ω ≤ σ (Z ω) k} = (μZ.prod μX) M := by
    rw [← h_prod_eq, Measure.map_apply (hZ.prodMk hvec_meas) hM_meas]
    rfl
  have hint_ind : Integrable (B.indicator φ) μZ :=
    Integrable.of_bound (hφ_meas.indicator hB).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ B
        · rw [Set.indicator_of_mem hz, Real.norm_eq_abs,
            abs_of_nonneg (seqProdProb_nonneg fun k ↦ (hφ_Icc k z).1)]
          exact seqProdProb_le_one fun k ↦ (hφ_Icc k z).1
        · simp [hz])
  have h_nonneg_ind : 0 ≤ᵐ[μZ] B.indicator φ := Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      exact seqProdProb_nonneg fun k ↦ (hφ_Icc k z).1
    · simp [hz]
  have h_ind_ofReal : (fun z ↦ B.indicator (fun y ↦ ENNReal.ofReal (φ y)) z) =
      fun z ↦ ENNReal.ofReal (B.indicator φ z) := by
    ext z; by_cases hz : z ∈ B <;> simp [hz]
  rw [measureReal_def, h_lhs_eq, h_lintegral]
  simp_rw [h_ind_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ind h_nonneg_ind,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nonneg_ind), integral_indicator hB,
    setIntegral_map hB hφ_meas.aestronglyMeasurable hZ.aemeasurable]

/-- Unconditional Fubini–Tonelli threshold identity for a mutually independent sequence
`X : ℕ → Ω → ℝ` of unit-rate exponential random variables independent of a nonnegative sequence
`S : ℕ → Ω → ℝ`:
`P.real {ω | ∀ k, X k ω ≤ S k ω} = ∫ ω, seqProdProb (fun k ↦ 1 - exp (-S k ω)) ∂P`. -/
theorem measureReal_forall_le_eq_integral_seqProdProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X S : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P) (hS_meas : ∀ k, Measurable (S k))
    (hS_nonneg : ∀ k ω, 0 ≤ S k ω)
    (hind_XS : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ S k ω) P) :
    P.real {ω | ∀ k, X k ω ≤ S k ω} =
      ∫ ω, seqProdProb (fun k ↦ 1 - Real.exp (-S k ω)) ∂P := by
  have h := measureReal_inter_forall_le_eq_setIntegral_seqProdProb hind hlaw
    (measurable_pi_iff.mpr hS_meas) hind_XS MeasurableSet.univ
    (σ := fun z k ↦ max 0 (z k))
    (fun k ↦ measurable_const.max (measurable_pi_apply k))
    (fun z k ↦ le_max_left 0 (z k))
  have hmax : ∀ ω k, max 0 (S k ω) = S k ω := fun ω k ↦ max_eq_right (hS_nonneg k ω)
  simpa only [Set.mem_univ, true_and, Set.preimage_univ, Measure.restrict_univ, hmax] using h

/-- **1D Khinchin–Kolmogorov variance-series convergence**: for mutually independent
square-integrable real-valued random variables `X : ℕ → Ω → ℝ` with summable variances
`Summable (fun k ↦ variance (X k) P)`, the centered partial sums
`∑ k ∈ Finset.range N, (X k ω - ∫ u, X k u ∂P)` converge almost surely. -/
theorem ae_exists_tendsto_sum_sub_integral_of_summable_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hLp : ∀ k, MemLp (X k) 2 P) (hsum : Summable (fun k ↦ variance (X k) P)) :
    ∀ᵐ ω ∂P, ∃ S : ℝ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (X k ω - ∫ u, X k u ∂P)) atTop (𝓝 S) := by
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v₀]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v₀
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hπ_e : ∀ x : ℝ, π₀ (e x) = x := fun x ↦ by
    simp [π₀, e, v₀]
  have he_norm : ∀ x : ℝ, ‖e x‖ = |x| := fun x ↦ by
    change ‖x • v₀‖ = |x|
    rw [norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one]
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ e (X k ω - ∫ u, X k u ∂P)
  have hind_Y : iIndepFun Y P :=
    hind.comp (fun k x ↦ e (x - ∫ u, X k u ∂P)) (fun _ ↦ by fun_prop)
  have hLp_Y : ∀ k, MemLp (Y k) 2 P := fun k ↦ by
    have hdiff : MemLp (fun ω ↦ X k ω - ∫ u, X k u ∂P) 2 P :=
      (hLp k).sub (memLp_const _)
    exact hdiff.norm.mono' (e.continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by dsimp only [Y]; rw [he_norm, Real.norm_eq_abs])
  have hmean_Y : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k ↦ by
    have hint_k : Integrable (fun ω ↦ X k ω - ∫ u, X k u ∂P) P :=
      ((hLp k).integrable one_le_two).sub (integrable_const _)
    change ∫ ω, e (X k ω - ∫ u, X k u ∂P) ∂P = 0
    rw [e.integral_comp_comm hint_k, integral_sub ((hLp k).integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_self, map_zero]
  have hnorm_sq : ∀ k, (∫ ω, ‖Y k ω‖ ^ 2 ∂P) = variance (X k) P := fun k ↦ by
    rw [variance_eq_integral (hLp k).aemeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Y]
    rw [he_norm, sq_abs]
  have hsum_Y : Summable (fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂P) := by
    simp_rw [hnorm_sq]; exact hsum
  filter_upwards [ae_exists_tendsto_sum_range_of_summable_norm_sq hind_Y hLp_Y hmean_Y hsum_Y]
    with ω ⟨V, hV⟩
  refine ⟨π₀ V, ?_⟩
  have hcomp := (π₀.continuous.tendsto V).comp hV
  refine hcomp.congr fun N ↦ ?_
  simp only [Function.comp_apply, map_sum, Y, hπ_e]

/-- **Hoeffding lower-tail inequality** for bounded independent random variables: if
`X : ℕ → Ω → ℝ` is mutually independent under `P`, `X k` is `P`-almost everywhere measurable and
`P`-almost surely in `[0, C k]` for each `k < n`, and `0 ≤ ε`, then
`P.real {ω | ∑ k ∈ Finset.range n, X k ω ≤ (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ε} ≤`
`exp (-2 * ε ^ 2 / ∑ k ∈ Finset.range n, C k ^ 2)`. -/
theorem measureReal_sum_lt_le_exp_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) {n : ℕ}
    (hmeas : ∀ k < n, AEMeasurable (X k) P) {C : ℕ → ℝ}
    (hb : ∀ k < n, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc 0 (C k)) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∑ k ∈ Finset.range n, X k ω ≤ (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ε} ≤
      Real.exp (-2 * ε ^ 2 / ∑ k ∈ Finset.range n, C k ^ 2) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun k ω ↦ if k < n then (∫ u, X k u ∂P) - X k ω else 0
  have hind_Y : iIndepFun Y P :=
    hind.comp (fun k x ↦ if k < n then (∫ u, X k u ∂P) - x else 0)
      (fun k ↦ by
        split_ifs
        exacts [measurable_const.sub measurable_id, measurable_const])
  let c : ℕ → ℝ≥0 := fun k ↦ (‖C k - 0‖₊ / 2) ^ 2
  have hsubG : ∀ k ∈ Finset.range n, HasSubgaussianMGF (Y k) (c k) P := fun k hk ↦ by
    have hkn : k < n := Finset.mem_range.mp hk
    have hY_eq : Y k = -(fun ω ↦ X k ω - ∫ u, X k u ∂P) := by
      ext ω; simp [Y, hkn]
    rw [hY_eq]
    exact (hasSubgaussianMGF_of_mem_Icc (hmeas k hkn) (hb k hkn)).neg
  have h_hoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_Y hsubG hε
  have h_set_eq : {ω | ∑ k ∈ Finset.range n, X k ω ≤
      (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ε} =
      {ω | ε ≤ ∑ k ∈ Finset.range n, Y k ω} := by
    ext ω
    have hsum_Y : ∑ k ∈ Finset.range n, Y k ω =
        (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ∑ k ∈ Finset.range n, X k ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Y, Finset.mem_range.mp hk]
    simp only [mem_ofPred_eq, hsum_Y]
    constructor <;> intro h <;> linarith
  have hc_sum : (2 : ℝ) * ↑(∑ k ∈ Finset.range n, c k) =
      (∑ k ∈ Finset.range n, C k ^ 2) / 2 := by
    push_cast
    have hc_val : ∀ k, (c k : ℝ) = C k ^ 2 / 4 := fun k ↦ by
      simp only [c, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs, div_pow, sq_abs]
      norm_num
    simp_rw [hc_val, ← Finset.sum_div]
    ring
  rw [h_set_eq]
  refine h_hoeff.trans_eq ?_
  rw [hc_sum]
  congr 1
  rw [div_div_eq_mul_div]
  ring

/-- Variance-proxy upper-bound form of **Hoeffding's lower-tail inequality**: under the hypotheses
of `measureReal_sum_lt_le_exp_of_ae_mem_Icc`, if `∑ k ∈ Finset.range n, C k ^ 2 ≤ V`, then
`P.real {ω | ∑ k ∈ Finset.range n, X k ω ≤ (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ε} ≤`
`exp (-2 * ε ^ 2 / V)`. -/
theorem measureReal_sum_lt_le_exp_of_sum_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) {n : ℕ}
    (hmeas : ∀ k < n, AEMeasurable (X k) P) {C : ℕ → ℝ}
    (hb : ∀ k < n, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc 0 (C k)) {ε V : ℝ} (hε : 0 ≤ ε)
    (hCV : ∑ k ∈ Finset.range n, C k ^ 2 ≤ V) :
    P.real {ω | ∑ k ∈ Finset.range n, X k ω ≤ (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ε} ≤
      Real.exp (-2 * ε ^ 2 / V) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set S : ℝ := ∑ k ∈ Finset.range n, C k ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg (C k)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp only [sq, mul_zero, zero_div, Real.exp_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    · have hC_zero : ∀ k ∈ Finset.range n, C k = 0 := fun k hk ↦
        sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (C i)).mp hS0.symm k hk)
      have hX_zero : ∀ k ∈ Finset.range n, X k =ᵐ[P] 0 := fun k hk ↦ by
        filter_upwards [hb k (Finset.mem_range.mp hk)] with ω hω
        rw [hC_zero k hk] at hω
        exact le_antisymm hω.2 hω.1
      have hsum_zero : (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) =ᵐ[P] 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ k : Fin n, X k.1 ω = 0 :=
          ae_all_iff.mpr fun k ↦ hX_zero k.1 (Finset.mem_range.mpr k.2)
        filter_upwards [hall] with ω hω
        exact Finset.sum_eq_zero fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
      have hint_zero : ∑ k ∈ Finset.range n, ∫ u, X k u ∂P = 0 :=
        Finset.sum_eq_zero fun k hk ↦ (integral_congr_ae (hX_zero k hk)).trans (by simp)
      have hempty : ({ω | ∑ k ∈ Finset.range n, X k ω ≤
          (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ε} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hsum_zero] with ω hω
        change (∑ k ∈ Finset.range n, X k ω ≤
          (∑ k ∈ Finset.range n, ∫ u, X k u ∂P) - ε) ↔ False
        rw [hω, hint_zero]
        exact ⟨fun h ↦ by dsimp at h; linarith, False.elim⟩
      rw [measureReal_congr hempty, measureReal_empty]
      exact Real.exp_nonneg _
  · refine (measureReal_sum_lt_le_exp_of_ae_mem_Icc hind hmeas hb hε).trans ?_
    refine Real.exp_le_exp.mpr ?_
    change -2 * ε ^ 2 / S ≤ -2 * ε ^ 2 / V
    have hdiv : 2 * ε ^ 2 / V ≤ 2 * ε ^ 2 / S :=
      div_le_div_of_nonneg_left (by positivity) hS_pos hCV
    rw [neg_mul, neg_div, neg_div]
    exact neg_le_neg hdiv

/-- **Monotone-antitone event correlation inequality on finite product spaces**: on `Measure.pi μ`
for Borel probability measures `μ : ι → Measure ℝ` over a finite index type `ι`, if `A` is
measurable and upward-closed (`u ≤ v → u ∈ A → v ∈ A`) and `B` is measurable and downward-closed
(`u ≤ v → v ∈ B → u ∈ B`), then
`(Measure.pi μ).real (A ∩ B) ≤ (Measure.pi μ).real A * (Measure.pi μ).real B`. -/
theorem measureReal_inter_le_mul_of_monotone_antitone_pi {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {A B : Set (ι → ℝ)}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_up : ∀ u v : ι → ℝ, u ≤ v → u ∈ A → v ∈ A)
    (hB_down : ∀ u v : ι → ℝ, u ≤ v → v ∈ B → u ∈ B) :
    (Measure.pi μ).real (A ∩ B) ≤ (Measure.pi μ).real A * (Measure.pi μ).real B := by
  let f : (ι → ℝ) → ℝ := A.indicator fun _ ↦ 1
  let b : (ι → ℝ) → ℝ := B.indicator fun _ ↦ 1
  have hf_mono : Monotone f := fun u v huv ↦ by
    dsimp [f]
    by_cases hu : u ∈ A
    · simp [hu, hA_up u v huv hu]
    · by_cases hv : v ∈ A <;> simp [hu, hv]
  have hb_anti : Antitone b := fun u v huv ↦ by
    dsimp [b]
    by_cases hv : v ∈ B
    · simp [hv, hB_down u v huv hv]
    · by_cases hu : u ∈ B <;> simp [hu, hv]
  have hf_meas : Measurable f := measurable_const.indicator hA_meas
  have hb_meas : Measurable b := measurable_const.indicator hB_meas
  have hf2 : MemLp f 2 (Measure.pi μ) := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by dsimp [f]; by_cases hx : x ∈ A <;> simp [hx])
  have hb2 : MemLp b 2 (Measure.pi μ) := MemLp.of_bound hb_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by dsimp [b]; by_cases hx : x ∈ B <;> simp [hx])
  have hcov_nonneg := (isPosAssociated_pi μ).covariance_comp_fintype_nonneg
    hf_mono hb_anti.neg hf_meas hb_meas.neg hf2 hb2.neg
  change 0 ≤ cov[f, -b; Measure.pi μ] at hcov_nonneg
  rw [covariance_neg_right, covariance_eq_sub hf2 hb2] at hcov_nonneg
  have hint_f : ∫ x, f x ∂(Measure.pi μ) = (Measure.pi μ).real A := by
    rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one]
  have hint_b : ∫ x, b x ∂(Measure.pi μ) = (Measure.pi μ).real B := by
    rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_one]
  have hfb_eq : f * b = (A ∩ B).indicator fun _ ↦ (1 : ℝ) := by
    ext x; dsimp [f, b]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hint_fb : ∫ x, (f * b) x ∂(Measure.pi μ) = (Measure.pi μ).real (A ∩ B) := by
    rw [hfb_eq, integral_indicator_const _ (hA_meas.inter hB_meas), smul_eq_mul, mul_one]
  rw [hint_fb, hint_f, hint_b] at hcov_nonneg
  linarith

end ExponentialAndConcentration

end Papers.arxiv_2411_13419
