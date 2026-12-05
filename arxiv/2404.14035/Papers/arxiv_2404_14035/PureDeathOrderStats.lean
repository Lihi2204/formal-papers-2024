module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.InfiniteServer
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Pure-Death Order Statistics, Stationary Population, and Density Mixture

This module formalizes the stochastic individual-based state observables, the stationary Poisson
population-size distribution bridged to `ProbabilityTheory.mmInfKernel` and
`ProbabilityTheory.poissonMeasure`, the pure-death order-statistic model
$(\mathrm{Exp}(\mu))^{\otimes k}$, the order-statistic density $f_{Y_j^k}$ with
`MeasureTheory.HasPDF` and spacing convolution, and the Poisson-weighted density mixture
(`arXiv:2404.14035`).

## Main declarations

- `Papers.«arxiv-2404.14035».heavisideUnit`, `Papers.«arxiv-2404.14035».aliveCount`,
  `Papers.«arxiv-2404.14035».stochGrowthRate`: unit step function $\mathbf{1}_+$, living
  population count, and hierarchical individual growth rate.
- `Papers.«arxiv-2404.14035».stationaryPopPMF`: stationary Poisson population-size probability mass
  function $p_k = (\lambda / \mu)^k \frac{1}{k!} e^{-\lambda / \mu}$, bridged to
  `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.mmInfKernel`, and
  `ProbabilityTheory.mmInfGenerator`.
- `Papers.«arxiv-2404.14035».pureDeathMeasure`, `Papers.«arxiv-2404.14035».pureDeathOrderStat`,
  `Papers.«arxiv-2404.14035».deathTime`, `Papers.«arxiv-2404.14035».pureDeathOrderStatPDF`:
  product exponential probability space $(\mathrm{Exp}(\mu))^{\otimes k}$, order statistics
  $Y_j^k$, extended death times in `EReal`, and order-statistic probability density function
  $f_{Y_j^k}$ with `MeasureTheory.HasPDF`, `MeasureTheory.pdf`, exponential base case, and spacing
  convolution.
- `Papers.«arxiv-2404.14035».tsum_stationaryPopPMF_mul_pureDeathOrderStatPDF`: Poisson-weighted
  summation identity for pure-death order-statistic densities.

## Source correspondence

All labels below refer to `new-arxive-BCF-stochastic.tex`
(`arXiv:2404.14035`):

- `\label{sthocSection}`, `\label{growthRateSto}`: `Papers.«arxiv-2404.14035».heavisideUnit`,
  `Papers.«arxiv-2404.14035».aliveCount`, `Papers.«arxiv-2404.14035».stochGrowthRate`,
  `Papers.«arxiv-2404.14035».stochGrowthRate_eq_sum_Ico`.
- `\label{exUniqQSBR}`, `\label{pkDef}`: `Papers.«arxiv-2404.14035».stationaryPopPMF`,
  `Papers.«arxiv-2404.14035».stationaryPopPMF_eq_poissonMeasure_real`,
  `Papers.«arxiv-2404.14035».stationaryPopPMF_zero_pos`,
  `Papers.«arxiv-2404.14035».tendsto_stationaryPopPMF_zero_atTop`,
  `Papers.«arxiv-2404.14035».hasSum_stationaryPopPMF`,
  `Papers.«arxiv-2404.14035».tsum_mul_stationaryPopPMF`,
  `Papers.«arxiv-2404.14035».invariant_mmInfKernel_stationaryPop`,
  `Papers.«arxiv-2404.14035».tsum_stationaryPopPMF_mul_mmInfGenerator_of_bdd`.
- `\label{YjkDef}`: `Papers.«arxiv-2404.14035».pureDeathMeasure`,
  `Papers.«arxiv-2404.14035».isProbabilityMeasure_pureDeathMeasure`,
  `Papers.«arxiv-2404.14035».pureDeathOrderStat`, `Papers.«arxiv-2404.14035».deathTime`,
  `Papers.«arxiv-2404.14035».deathTime_mono`, `Papers.«arxiv-2404.14035».ae_deathTime_mono`.
- `\label{apendixSizeAtAge}` (density of $Y_j^k$):
  `Papers.«arxiv-2404.14035».pureDeathOrderStatPDF`,
  `Papers.«arxiv-2404.14035».map_pureDeathOrderStat_eq_withDensity`,
  `Papers.«arxiv-2404.14035».hasPDF_pureDeathOrderStat`,
  `Papers.«arxiv-2404.14035».pdf_pureDeathOrderStat_ae_eq`,
  `Papers.«arxiv-2404.14035».pureDeathOrderStatPDF_one`,
  `Papers.«arxiv-2404.14035».pureDeathOrderStatPDF_succ_eq_conv`.
- `\label{propApSumpkfYk}`:
  `Papers.«arxiv-2404.14035».summable_stationaryPopPMF_mul_pureDeathOrderStatPDF`,
  `Papers.«arxiv-2404.14035».tsum_stationaryPopPMF_mul_pureDeathOrderStatPDF`,
  `Papers.«arxiv-2404.14035».tsum_shift_stationaryPopPMF_mul_pureDeathOrderStatPDF`.

## Formalization notes

See `README.md#formalization-notes` for the boundary-index note on $Y_0^0 = 0$ versus
$Y_0^0 \equiv \infty$ in `\label{YjkDef}`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_14035

/-! ### Heaviside step function and individual-based state observables -/

section Observables

/-- The right-continuous Heaviside unit step function $\mathbf{1}_+(x)$, equal to $1$ for $x \ge 0$
and $0$ for $x < 0$. -/
def heavisideUnit (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Unfolding equation for `Papers.«arxiv-2404.14035».heavisideUnit`. -/
theorem heavisideUnit_def (x : ℝ) : heavisideUnit x = if 0 ≤ x then 1 else 0 := by
  rfl

@[simp, grind =]
theorem heavisideUnit_apply (x : ℝ) : heavisideUnit x = if 0 ≤ x then 1 else 0 := by
  rfl

/-- Nonnegativity of `Papers.«arxiv-2404.14035».heavisideUnit`. -/
theorem heavisideUnit_nonneg (x : ℝ) : 0 ≤ heavisideUnit x := by
  rw [heavisideUnit_def]
  split_ifs <;> norm_num

/-- Upper bound `heavisideUnit x ≤ 1` for all `x : ℝ`. -/
theorem heavisideUnit_le_one (x : ℝ) : heavisideUnit x ≤ 1 := by
  rw [heavisideUnit_def]
  split_ifs <;> norm_num

/-- The number of living individuals $N(t) = \sum_{k=0}^{M-1} \mathbf{1}_+(\bar{t}_k - t)$ at time
$t$ among $M$ accumulated births with death times `deathTimes`. -/
def aliveCount (M : ℕ) (deathTimes : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range M, heavisideUnit (deathTimes k - t)

/-- Unfolding equation for `Papers.«arxiv-2404.14035».aliveCount`. -/
theorem aliveCount_def (M : ℕ) (deathTimes : ℕ → ℝ) (t : ℝ) :
    aliveCount M deathTimes t = ∑ k ∈ range M, heavisideUnit (deathTimes k - t) := by
  rfl

@[simp, grind =]
theorem aliveCount_apply (M : ℕ) (deathTimes : ℕ → ℝ) (t : ℝ) :
    aliveCount M deathTimes t = ∑ k ∈ range M, heavisideUnit (deathTimes k - t) := by
  rfl

/-- `Papers.«arxiv-2404.14035».aliveCount` equals the cardinality of births in `Finset.range M`
whose death time is at least `t`. -/
theorem aliveCount_eq_card_filter (M : ℕ) (deathTimes : ℕ → ℝ) (t : ℝ) :
    aliveCount M deathTimes t = ((range M).filter fun k ↦ t ≤ deathTimes k).card := by
  rw [aliveCount_def, card_filter]
  push_cast
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [heavisideUnit_apply, sub_nonneg]

/-- Individual growth rate $g((N - i) / A)$ of the $i$-th smallest individual in a population of
$N$ living individuals occupying habitat area $A$. -/
def stochGrowthRate (g : ℝ → ℝ) (A : ℝ) (N i : ℕ) : ℝ :=
  g (((N - i : ℕ) : ℝ) / A)

/-- Unfolding equation for `Papers.«arxiv-2404.14035».stochGrowthRate`. -/
theorem stochGrowthRate_def (g : ℝ → ℝ) (A : ℝ) (N i : ℕ) :
    stochGrowthRate g A N i = g (((N - i : ℕ) : ℝ) / A) := by
  rfl

@[simp, grind =]
theorem stochGrowthRate_apply (g : ℝ → ℝ) (A : ℝ) (N i : ℕ) :
    stochGrowthRate g A N i = g (((N - i : ℕ) : ℝ) / A) := by
  rfl

/-- Competitor-sum representation $g\bigl(\frac{1}{A}\sum_{j=i+1}^N 1\bigr)$ of the hierarchical
growth rate `Papers.«arxiv-2404.14035».stochGrowthRate`. -/
theorem stochGrowthRate_eq_sum_Ico (g : ℝ → ℝ) (A : ℝ) (N i : ℕ) :
    stochGrowthRate g A N i = g ((1 / A) * ∑ _j ∈ Ico (i + 1) (N + 1), (1 : ℝ)) := by
  rw [stochGrowthRate_def, sum_const, Nat.card_Ico, Nat.succ_sub_succ_eq_sub, nsmul_eq_mul,
    mul_one, one_div_mul_eq_div]

/-- Real-subtraction form of `Papers.«arxiv-2404.14035».stochGrowthRate` when $i \le N$. -/
theorem stochGrowthRate_of_le (g : ℝ → ℝ) (A : ℝ) {N i : ℕ} (hiN : i ≤ N) :
    stochGrowthRate g A N i = g (((N : ℝ) - (i : ℝ)) / A) := by
  rw [stochGrowthRate_def, Nat.cast_sub hiN]

end Observables

/-! ### Stationary Poisson population-size distribution and $M/M/\infty$ invariance -/

section StationaryPopulation

/-- Stationary population-size probability mass function
$p_k = (\lambda / \mu)^k \frac{1}{k!} e^{-\lambda / \mu}$ of a constant-immigration, linear-death
population with birth rate $\lambda$ and per-capita mortality rate $\mu$. -/
def stationaryPopPMF (lam mu : ℝ) (k : ℕ) : ℝ :=
  (lam / mu) ^ k * (1 / (k.factorial : ℝ)) * Real.exp (-(lam / mu))

/-- Unfolding equation for `Papers.«arxiv-2404.14035».stationaryPopPMF`. -/
theorem stationaryPopPMF_def (lam mu : ℝ) (k : ℕ) :
    stationaryPopPMF lam mu k =
      (lam / mu) ^ k * (1 / (k.factorial : ℝ)) * Real.exp (-(lam / mu)) := by
  rfl

@[simp, grind =]
theorem stationaryPopPMF_apply (lam mu : ℝ) (k : ℕ) :
    stationaryPopPMF lam mu k =
      (lam / mu) ^ k * (1 / (k.factorial : ℝ)) * Real.exp (-(lam / mu)) := by
  rfl

/-- Identification of `Papers.«arxiv-2404.14035».stationaryPopPMF` with
`ProbabilityTheory.mmInfPoissonPMF` at traffic intensity $\lambda / \mu$ when $\lambda \ge 0$
and $\mu > 0$. -/
theorem stationaryPopPMF_eq_mmInfPoissonPMF {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (k : ℕ) :
    stationaryPopPMF lam mu k = mmInfPoissonPMF (lam / mu) k := by
  rw [stationaryPopPMF_def, mmInfPoissonPMF_of_nonneg (div_nonneg hlam hmu.le)]
  ring

/-- Bridge identifying `Papers.«arxiv-2404.14035».stationaryPopPMF` with the singleton real mass
of `ProbabilityTheory.poissonMeasure` at rate $\lambda / \mu$. -/
theorem stationaryPopPMF_eq_poissonMeasure_real {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (k : ℕ) :
    stationaryPopPMF lam mu k = (poissonMeasure ⟨lam / mu, div_nonneg hlam hmu.le⟩).real {k} := by
  rw [stationaryPopPMF_eq_mmInfPoissonPMF hlam hmu,
    mmInfPoissonPMF_eq_poissonMeasure_real (div_nonneg hlam hmu.le)]

/-- Nonnegativity of `Papers.«arxiv-2404.14035».stationaryPopPMF` for $\lambda \ge 0$ and
$\mu > 0$. -/
theorem stationaryPopPMF_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (k : ℕ) :
    0 ≤ stationaryPopPMF lam mu k := by
  rw [stationaryPopPMF_eq_mmInfPoissonPMF hlam hmu]
  exact mmInfPoissonPMF_nonneg (lam / mu) k

/-- Strict positivity of `Papers.«arxiv-2404.14035».stationaryPopPMF` for $\lambda > 0$ and
$\mu > 0$. -/
theorem stationaryPopPMF_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (k : ℕ) :
    0 < stationaryPopPMF lam mu k := by
  rw [stationaryPopPMF_eq_mmInfPoissonPMF hlam.le hmu]
  exact mmInfPoissonPMF_pos (div_pos hlam hmu) k

/-- The extinction-state probability $p_0 = e^{-\lambda / \mu}$ is strictly positive for all
$\lambda, \mu \in \mathbb{R}$. -/
theorem stationaryPopPMF_zero_pos (lam mu : ℝ) : 0 < stationaryPopPMF lam mu 0 := by
  rw [stationaryPopPMF_def, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_mul]
  exact Real.exp_pos _

/-- As the birth rate $\lambda \to \infty$ with $\mu > 0$, the empty-population probability
$p_0(\lambda, \mu) = e^{-\lambda / \mu}$ converges to $0$. -/
theorem tendsto_stationaryPopPMF_zero_atTop {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun lam ↦ stationaryPopPMF lam mu 0) atTop (𝓝 0) := by
  have hlin : Tendsto (fun lam : ℝ ↦ -(lam / mu)) atTop atBot := by
    refine (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hmu))).congr fun x ↦ ?_
    simp [div_eq_inv_mul]
  refine (Real.tendsto_exp_atBot.comp hlin).congr fun lam ↦ ?_
  simp

/-- Normalization $\sum_{k=0}^\infty p_k = 1$ of `Papers.«arxiv-2404.14035».stationaryPopPMF` for
$\lambda \ge 0$ and $\mu > 0$. -/
theorem hasSum_stationaryPopPMF {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    HasSum (stationaryPopPMF lam mu) 1 :=
  (hasSum_mmInfPoissonPMF (div_nonneg hlam hmu.le)).congr_fun fun k ↦
    stationaryPopPMF_eq_mmInfPoissonPMF hlam hmu k

/-- Summability of `Papers.«arxiv-2404.14035».stationaryPopPMF` over $k \in \mathbb{N}$. -/
theorem summable_stationaryPopPMF (lam mu : ℝ) : Summable (stationaryPopPMF lam mu) := by
  refine ((NormedSpace.expSeries_div_hasSum_exp (lam / mu)).mul_right
    (Real.exp (-(lam / mu)))).summable.congr fun k ↦ ?_
  rw [stationaryPopPMF_def, div_eq_mul_one_div]

/-- Total mass $\sum_{k=0}^\infty p_k = 1$ for $\lambda \ge 0$ and $\mu > 0$. -/
theorem tsum_stationaryPopPMF {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    (∑' k : ℕ, stationaryPopPMF lam mu k) = 1 :=
  (hasSum_stationaryPopPMF hlam hmu).tsum_eq

/-- Expected stationary population size $\sum_{k=0}^\infty k p_k = \lambda / \mu$ for
$\lambda \ge 0$ and $\mu > 0$. -/
theorem tsum_mul_stationaryPopPMF {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    (∑' k : ℕ, (k : ℝ) * stationaryPopPMF lam mu k) = lam / mu := by
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * stationaryPopPMF lam mu (k + 1))
      (lam / mu) := by
    have hmul := (hasSum_stationaryPopPMF hlam hmu).mul_left (lam / mu)
    rw [mul_one] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [stationaryPopPMF_def, stationaryPopPMF_def, pow_succ', Nat.factorial_succ]
    have hfac : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp [hfac]
  have hsum : HasSum (fun k : ℕ ↦ (k : ℝ) * stationaryPopPMF lam mu k) (lam / mu) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using hshift
  exact hsum.tsum_eq

/-- Stationarity (invariance) of the Poisson population law $\mathrm{Po}(\lambda / \mu)$ under the
$M/M/\infty$ birth-and-death Markov kernel `ProbabilityTheory.mmInfKernel` with rates
$(\lambda_k, \mu_k) = (\lambda, k\mu)$ when $\lambda \ge 0$, $\mu > 0$, and $t \ge 0$. -/
theorem invariant_mmInfKernel_stationaryPop {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (ht : 0 ≤ t) :
    (mmInfKernel ⟨lam, hlam⟩ ⟨mu, hmu.le⟩ ⟨t, ht⟩).Invariant
      (poissonMeasure ⟨lam / mu, div_nonneg hlam hmu.le⟩) := by
  have hdiv : (⟨lam, hlam⟩ / ⟨mu, hmu.le⟩ : ℝ≥0) = ⟨lam / mu, div_nonneg hlam hmu.le⟩ :=
    NNReal.eq (NNReal.coe_div ⟨lam, hlam⟩ ⟨mu, hmu.le⟩)
  rw [← hdiv]
  exact invariant_mmInfKernel ⟨lam, hlam⟩ ⟨mu, hmu.le⟩ ⟨t, ht⟩ hmu

/-- Pointwise stationarity $\sum_{k=0}^\infty p_k P_t(k, n) = p_n$ of
`Papers.«arxiv-2404.14035».stationaryPopPMF` under the $M/M/\infty$ transition probabilities. -/
theorem tsum_stationaryPopPMF_mul_mmInfTransitionProb {lam mu t : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (ht : 0 ≤ t) (n : ℕ) :
    (∑' k : ℕ, stationaryPopPMF lam mu k * mmInfTransitionProb lam mu t k n) =
      stationaryPopPMF lam mu n := by
  simp_rw [stationaryPopPMF_eq_mmInfPoissonPMF hlam hmu]
  exact tsum_mmInfPoissonPMF_mul_mmInfTransitionProb hlam hmu ht n

/-- Infinitesimal generator stationarity $\sum_{k=0}^\infty p_k (\mathcal{M}_{\lambda,\mu} f)(k) =
0$ for bounded observables $f : \mathbb{N} \to \mathbb{R}$ under birth rate $\lambda \ge 0$ and
linear death rates $k\mu$ ($\mu > 0$). -/
theorem tsum_stationaryPopPMF_mul_mmInfGenerator_of_bdd {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    (∑' k : ℕ, stationaryPopPMF lam mu k * mmInfGenerator lam mu f k) = 0 := by
  simp_rw [stationaryPopPMF_eq_mmInfPoissonPMF hlam hmu]
  exact tsum_mmInfPoissonPMF_mul_mmInfGenerator_of_bdd hlam hmu hf

end StationaryPopulation

/-! ### Pure-death probability space, order statistics $Y_j^k$, and extended death times -/

section PureDeathSpace

/-- Product probability measure $(\mathrm{Exp}(\mu))^{\otimes k}$ on `Fin k → ℝ` governing the
independent exponentially distributed remaining lifetimes of $k$ individuals. -/
def pureDeathMeasure (mu : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ expMeasure mu

/-- Unfolding equation for `Papers.«arxiv-2404.14035».pureDeathMeasure`. -/
theorem pureDeathMeasure_def (mu : ℝ) (k : ℕ) :
    pureDeathMeasure mu k = Measure.pi fun _ : Fin k ↦ expMeasure mu := by
  rfl

@[simp, grind =]
theorem pureDeathMeasure_apply (mu : ℝ) (k : ℕ) (s : Set (Fin k → ℝ)) :
    pureDeathMeasure mu k s = (Measure.pi fun _ : Fin k ↦ expMeasure mu) s := by
  rfl

/-- For $\mu > 0$ and every $k \in \mathbb{N}$ (including $k = 0$), `pureDeathMeasure mu k` is a
probability measure on `Fin k → ℝ`. -/
theorem isProbabilityMeasure_pureDeathMeasure {mu : ℝ} (hmu : 0 < mu) (k : ℕ) :
    IsProbabilityMeasure (pureDeathMeasure mu k) := by
  rw [pureDeathMeasure_def]
  exact @Measure.pi.instIsProbabilityMeasure (Fin k) (fun _ ↦ ℝ) _ _
    (fun _ ↦ expMeasure mu) (fun _ ↦ isProbabilityMeasure_expMeasure hmu)

/-- Real-valued $j$-th death time $Y_j^k$ of a pure-death cohort `ω : Fin k → ℝ`, equal to the
$(j - 1)$-th zero-indexed order statistic `TauCeti.orderStatistic ⟨j - 1, _⟩ ω` when $1 \le j \le k$
and $0$ outside $\{1, \dots, k\}$. -/
def pureDeathOrderStat (k j : ℕ) (ω : Fin k → ℝ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ k then TauCeti.orderStatistic ⟨j - 1, by omega⟩ ω else 0

/-- Unfolding equation for `Papers.«arxiv-2404.14035».pureDeathOrderStat`. -/
theorem pureDeathOrderStat_def (k j : ℕ) (ω : Fin k → ℝ) :
    pureDeathOrderStat k j ω =
      if h : 1 ≤ j ∧ j ≤ k then TauCeti.orderStatistic ⟨j - 1, by omega⟩ ω else 0 := by
  rfl

@[simp, grind =]
theorem pureDeathOrderStat_apply (k j : ℕ) (ω : Fin k → ℝ) :
    pureDeathOrderStat k j ω =
      if h : 1 ≤ j ∧ j ≤ k then TauCeti.orderStatistic ⟨j - 1, by omega⟩ ω else 0 := by
  rfl

/-- Measurability of `Papers.«arxiv-2404.14035».pureDeathOrderStat` for all
$k, j \in \mathbb{N}$. -/
@[fun_prop]
theorem measurable_pureDeathOrderStat (k j : ℕ) : Measurable (pureDeathOrderStat k j) := by
  by_cases h : 1 ≤ j ∧ j ≤ k
  · have h_eq : pureDeathOrderStat k j = TauCeti.orderStatistic ⟨j - 1, by omega⟩ := by
      ext ω; simp [h]
    rw [h_eq]
    exact TauCeti.measurable_orderStatistic ⟨j - 1, by omega⟩
  · have h_eq : pureDeathOrderStat k j = fun _ ↦ 0 := by
      ext ω; simp [h]
    rw [h_eq]
    exact measurable_const

/-- Pointwise nonnegativity of `Papers.«arxiv-2404.14035».pureDeathOrderStat` when all lifetimes
are nonnegative. -/
theorem pureDeathOrderStat_nonneg {k j : ℕ} {ω : Fin k → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    0 ≤ pureDeathOrderStat k j ω := by
  rw [pureDeathOrderStat_def]
  split_ifs with h
  · rw [TauCeti.orderStatistic_def]
    exact hω _
  · exact le_rfl

/-- Pointwise monotonicity of `Papers.«arxiv-2404.14035».pureDeathOrderStat` for
$j_1 \le j_2 \le k$ when all lifetimes are nonnegative. -/
theorem pureDeathOrderStat_mono {k j₁ j₂ : ℕ} (hj₂ : j₂ ≤ k) {ω : Fin k → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hj : j₁ ≤ j₂) :
    pureDeathOrderStat k j₁ ω ≤ pureDeathOrderStat k j₂ ω := by
  rcases eq_or_lt_of_le (Nat.zero_le j₁) with rfl | hj₁_pos
  · simpa using pureDeathOrderStat_nonneg (j := j₂) hω
  · have hm₁ : 1 ≤ j₁ ∧ j₁ ≤ k := ⟨hj₁_pos, hj.trans hj₂⟩
    have hm₂ : 1 ≤ j₂ ∧ j₂ ≤ k := ⟨hj₁_pos.trans_le hj, hj₂⟩
    rw [pureDeathOrderStat_def, pureDeathOrderStat_def, dite_eq_left hm₁, dite_eq_left hm₂,
      TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort ω (Fin.mk_le_mk.mpr (by omega))

/-- Extended-real $j$-th death time of a cohort of $k$ individuals: $0$ at $j = 0$, the order
statistic `pureDeathOrderStat k j ω` for $1 \le j \le k$, and $\infty$ (`⊤`) for $j > k$. -/
def deathTime (k j : ℕ) (ω : Fin k → ℝ) : EReal :=
  if j = 0 then 0 else if j ≤ k then (pureDeathOrderStat k j ω : EReal) else ⊤

/-- Unfolding equation for `Papers.«arxiv-2404.14035».deathTime`. -/
theorem deathTime_def (k j : ℕ) (ω : Fin k → ℝ) :
    deathTime k j ω =
      if j = 0 then 0 else if j ≤ k then (pureDeathOrderStat k j ω : EReal) else ⊤ := by
  rfl

@[simp, grind =]
theorem deathTime_apply (k j : ℕ) (ω : Fin k → ℝ) :
    deathTime k j ω =
      if j = 0 then 0 else if j ≤ k then (pureDeathOrderStat k j ω : EReal) else ⊤ := by
  rfl

/-- Measurability of `Papers.«arxiv-2404.14035».deathTime` for all $k, j \in \mathbb{N}$. -/
@[fun_prop]
theorem measurable_deathTime (k j : ℕ) : Measurable (deathTime k j) := by
  by_cases hj0 : j = 0
  · subst hj0
    have h_eq : deathTime k 0 = fun _ ↦ (0 : EReal) := by ext ω; simp
    rw [h_eq]; exact measurable_const
  · by_cases hjk : j ≤ k
    · have h_eq : deathTime k j = fun ω ↦ (pureDeathOrderStat k j ω : EReal) := by
        ext ω; simp [hj0, hjk]
      rw [h_eq]
      exact (measurable_pureDeathOrderStat k j).coe_real_ereal
    · have h_eq : deathTime k j = fun _ ↦ (⊤ : EReal) := by
        ext ω; simp [hj0, hjk]
      rw [h_eq]; exact measurable_const

/-- Pointwise monotonicity $Y_j^k \le Y_{j+1}^k$ of `Papers.«arxiv-2404.14035».deathTime` for
every $k, j \in \mathbb{N}$ whenever all individual lifetimes are nonnegative. -/
theorem deathTime_mono {k j : ℕ} {ω : Fin k → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    deathTime k j ω ≤ deathTime k (j + 1) ω := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [deathTime_def, ite_eq_left rfl, deathTime_def, ite_eq_right Nat.one_ne_zero]
    split_ifs with hk
    · exact EReal.coe_nonneg.mpr (pureDeathOrderStat_nonneg hω)
    · exact le_top
  · rw [deathTime_def, ite_eq_right hj0, deathTime_def, ite_eq_right (Nat.succ_ne_zero j)]
    by_cases hjk1 : j + 1 ≤ k
    · rw [ite_eq_left (Nat.le_of_succ_le hjk1), ite_eq_left hjk1]
      exact EReal.coe_le_coe_iff.mpr (pureDeathOrderStat_mono hjk1 hω (Nat.le_succ j))
    · rw [ite_eq_right hjk1]
      exact le_top

private lemma sigmaFinite_pureDeathExp {mu : ℝ} (hmu : 0 < mu) : SigmaFinite (expMeasure mu) := by
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  exact inferInstance

/-- Coordinate evaluation `Function.eval i` is quasi-measure-preserving from the product measure
`pureDeathMeasure mu k` to the marginal exponential law `expMeasure mu` when $\mu > 0$. -/
lemma qmp_eval_pureDeathMeasure {mu : ℝ} (hmu : 0 < mu) {k : ℕ} (i : Fin k) :
    QuasiMeasurePreserving (Function.eval i) (pureDeathMeasure mu k) (expMeasure mu) := by
  rw [pureDeathMeasure_def]
  exact @Measure.quasiMeasurePreserving_eval (Fin k) (fun _ ↦ ℝ) _ _
    (fun _ ↦ expMeasure mu) (fun _ ↦ sigmaFinite_pureDeathExp hmu) i

/-- Almost surely under `pureDeathMeasure mu k` ($\mu > 0$), every individual remaining lifetime
$\omega_i$ is strictly positive. -/
lemma ae_pos_pureDeathMeasure {mu : ℝ} (hmu : 0 < mu) (k : ℕ) :
    ∀ᵐ ω ∂(pureDeathMeasure mu k), ∀ i : Fin k, 0 < ω i := by
  rw [ae_all_iff]
  intro i
  have hae : ∀ᵐ x ∂(expMeasure mu), 0 < x := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext a; simp
    have hprob : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
    rw [hset, ← @ofReal_cdf (expMeasure mu) hprob 0, cdf_expMeasure_eq hmu 0]
    simp
  exact (qmp_eval_pureDeathMeasure hmu i).ae hae

/-- Almost-everywhere monotonicity $Y_j^k \le Y_{j+1}^k$ of `Papers.«arxiv-2404.14035».deathTime`
under `Papers.«arxiv-2404.14035».pureDeathMeasure` when $\mu > 0$. -/
theorem ae_deathTime_mono {mu : ℝ} (hmu : 0 < mu) (k j : ℕ) :
    ∀ᵐ ω ∂(pureDeathMeasure mu k), deathTime k j ω ≤ deathTime k (j + 1) ω := by
  filter_upwards [ae_pos_pureDeathMeasure hmu k] with ω hω
  exact deathTime_mono fun i ↦ (hω i).le

end PureDeathSpace

/-! ### Probability density function of $Y_j^k$ and spacing convolution -/

section PureDeathPDF

/-- Probability density function
$f_{Y_j^k}(y) = \frac{1}{(j-1)!}\frac{k!}{(k-j)!}\mu e^{-(k-(j-1))\mu y}(1 - e^{-\mu y})^{j-1}
\mathbf{1}_+(y)$ of the $j$-th death time $Y_j^k$ in a pure-death population of $k$ individuals
with per-capita mortality rate $\mu$. -/
def pureDeathOrderStatPDF (mu : ℝ) (k j : ℕ) (y : ℝ) : ℝ :=
  if 0 ≤ y then
    (1 / ((j - 1).factorial : ℝ)) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) *
      mu * Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ (j - 1)
  else 0

/-- Unfolding equation for `Papers.«arxiv-2404.14035».pureDeathOrderStatPDF`. -/
theorem pureDeathOrderStatPDF_def (mu : ℝ) (k j : ℕ) (y : ℝ) :
    pureDeathOrderStatPDF mu k j y =
      if 0 ≤ y then
        (1 / ((j - 1).factorial : ℝ)) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) * mu *
          Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ (j - 1)
      else 0 := by
  rfl

@[simp, grind =]
theorem pureDeathOrderStatPDF_apply (mu : ℝ) (k j : ℕ) (y : ℝ) :
    pureDeathOrderStatPDF mu k j y =
      if 0 ≤ y then
        (1 / ((j - 1).factorial : ℝ)) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) * mu *
          Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ (j - 1)
      else 0 := by
  rfl

private lemma choose_mul_eq_factorial_div {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (j : ℝ) * (k.choose j : ℝ) =
      (1 / ((j - 1).factorial : ℝ)) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) := by
  have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hjfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    rcases j with _ | j'
    · omega
    · simp [Nat.factorial_succ]
  have h1 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hjfac] at hchoose
  field_simp [h1, h2]
  linarith

/-- Binomial-coefficient form of `pureDeathOrderStatPDF mu k j y` for $1 \le j \le k$ and
$y \ge 0$, replacing the factorial ratio by $j \binom{k}{j}$. -/
lemma pureDeathOrderStatPDF_of_nonneg_choose {mu y : ℝ} {k j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k) (hy : 0 ≤ y) :
    pureDeathOrderStatPDF mu k j y =
      (j : ℝ) * (k.choose j : ℝ) * mu *
        Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ (j - 1) := by
  rw [pureDeathOrderStatPDF_def, ite_eq_left hy, ← choose_mul_eq_factorial_div hj1 hjk]

/-- Measurability of `Papers.«arxiv-2404.14035».pureDeathOrderStatPDF`. -/
@[fun_prop]
theorem measurable_pureDeathOrderStatPDF (mu : ℝ) (k j : ℕ) :
    Measurable (pureDeathOrderStatPDF mu k j) := by
  have h_eq : pureDeathOrderStatPDF mu k j =
      (Set.Ici (0 : ℝ)).indicator (fun y ↦
        (1 / ((j - 1).factorial : ℝ)) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) * mu *
          Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * y)) *
          (1 - Real.exp (-(mu * y))) ^ (j - 1)) := by
    ext y
    by_cases hy : 0 ≤ y <;> simp [Set.indicator, hy]
  rw [h_eq]
  exact Measurable.indicator (by fun_prop) measurableSet_Ici

/-- Nonnegativity of `Papers.«arxiv-2404.14035».pureDeathOrderStatPDF` for $\mu \ge 0$. -/
theorem pureDeathOrderStatPDF_nonneg {mu : ℝ} (hmu : 0 ≤ mu) (k j : ℕ) (y : ℝ) :
    0 ≤ pureDeathOrderStatPDF mu k j y := by
  rw [pureDeathOrderStatPDF_def]
  split_ifs with hy
  · have hexp : Real.exp (-(mu * y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu hy))
    positivity [sub_nonneg.mpr hexp]
  · exact le_rfl

private def deathCylinder (k : ℕ) (y : ℝ) (S : Finset (Fin k)) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i : Fin k ↦ if i ∈ S then Set.Iic y else Set.Ioi y

private lemma mem_deathCylinder_iff {k : ℕ} {y : ℝ} {S : Finset (Fin k)} {ω : Fin k → ℝ} :
    ω ∈ deathCylinder k y S ↔ (Finset.univ.filter fun i : Fin k ↦ ω i ≤ y) = S := by
  simp only [deathCylinder, Set.mem_univ_pi, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

private lemma measurableSet_deathCylinder (k : ℕ) (y : ℝ) (S : Finset (Fin k)) :
    MeasurableSet (deathCylinder k y S) :=
  MeasurableSet.univ_pi fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi, measurableSet_Iic, measurableSet_Ioi]

private lemma expMeasure_Iic_of_nonneg {mu y : ℝ} (hmu : 0 < mu) (hy : 0 ≤ y) :
    expMeasure mu (Set.Iic y) = ENNReal.ofReal (1 - Real.exp (-(mu * y))) := by
  have hprob : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  rw [← @ofReal_cdf (expMeasure mu) hprob y, cdf_expMeasure_eq hmu y, ite_eq_left hy]

private lemma expMeasure_Ioi_of_nonneg {mu y : ℝ} (hmu : 0 < mu) (hy : 0 ≤ y) :
    expMeasure mu (Set.Ioi y) = ENNReal.ofReal (Real.exp (-(mu * y))) := by
  have hprob : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_Iic_of_nonneg hmu hy]
  have hexp_le : Real.exp (-(mu * y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le hy))
  have hsub_nn : 0 ≤ 1 - Real.exp (-(mu * y)) := sub_nonneg.mpr hexp_le
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hsub_nn]
  ring_nf

private lemma pureDeathMeasure_deathCylinder {mu y : ℝ} (hmu : 0 < mu) (hy : 0 ≤ y) {k : ℕ}
    (S : Finset (Fin k)) :
    pureDeathMeasure mu k (deathCylinder k y S) =
      ENNReal.ofReal ((1 - Real.exp (-(mu * y))) ^ S.card *
        (Real.exp (-(mu * y))) ^ (k - S.card)) := by
  rw [pureDeathMeasure_def, deathCylinder,
    @Measure.pi_pi (Fin k) (fun _ ↦ ℝ) _ _ (fun _ ↦ expMeasure mu)
      (fun _ ↦ sigmaFinite_pureDeathExp hmu)]
  have hite : (∏ i : Fin k, expMeasure mu (if i ∈ S then Set.Iic y else Set.Ioi y)) =
      (∏ i : Fin k, if i ∈ S then expMeasure mu (Set.Iic y) else expMeasure mu (Set.Ioi y)) :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun x : Fin k ↦ x ∈ S) = S := by ext x; simp
  have hf2 : (Finset.univ.filter fun x : Fin k ↦ x ∉ S) = Sᶜ := by ext x; simp
  rw [hf1, hf2, Finset.card_compl, Fintype.card_fin, expMeasure_Iic_of_nonneg hmu hy,
    expMeasure_Ioi_of_nonneg hmu hy]
  have hexp_le : Real.exp (-(mu * y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le hy))
  have h1 : 0 ≤ 1 - Real.exp (-(mu * y)) := sub_nonneg.mpr hexp_le
  rw [← ENNReal.ofReal_pow h1, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg h1 _)]

/-- Binomial probability under `pureDeathMeasure mu k` ($\mu > 0$) that exactly $r$ of the $k$
individuals have died by time $y \ge 0$. -/
lemma pureDeathMeasure_card_le_eq {mu y : ℝ} (hmu : 0 < mu) (hy : 0 ≤ y) (k r : ℕ) :
    pureDeathMeasure mu k {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = r} =
      ENNReal.ofReal ((k.choose r : ℝ) * (1 - Real.exp (-(mu * y))) ^ r *
        (Real.exp (-(mu * y))) ^ (k - r)) := by
  let P : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard r
  have hpart : {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = r} =
      ⋃ S ∈ P, deathCylinder k y S := by
    ext ω
    simp only [P, mem_ofPred, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_deathCylinder_iff]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨S, hcard, hS⟩ ↦ hS ▸ hcard⟩
  have hdisj : (P : Set (Finset (Fin k))).PairwiseDisjoint (deathCylinder k y) := by
    intro S₁ _ S₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((mem_deathCylinder_iff.mp h1).symm.trans (mem_deathCylinder_iff.mp h2))
  rw [hpart, measure_biUnion_finset hdisj fun S _ ↦ measurableSet_deathCylinder k y S]
  have hsum : (∑ S ∈ P, pureDeathMeasure mu k (deathCylinder k y S)) =
      ∑ _S ∈ P, ENNReal.ofReal ((1 - Real.exp (-(mu * y))) ^ r *
        (Real.exp (-(mu * y))) ^ (k - r)) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [pureDeathMeasure_deathCylinder hmu hy S, (Finset.mem_powersetCard.mp hS).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

private lemma sum_Icc_sub_succ {j k : ℕ} (hjk : j ≤ k) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.Icc j k, (f r - f (r + 1))) = f j - f (k + 1) := by
  have hIco : Finset.Icc j k = Finset.Ico j (k + 1) := rfl
  rw [hIco]
  have hneg := Finset.sum_Ico_sub (fun r ↦ -f r) (Nat.le_succ_of_le hjk)
  simp only [sub_neg_eq_add] at hneg
  linarith [show (∑ x ∈ Finset.Ico j (k + 1), (-f (x + 1) + f x)) =
      ∑ x ∈ Finset.Ico j (k + 1), (f x - f (x + 1)) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]

private lemma hasDerivAt_exp_neg_mul (r x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(r * s))) (-(r * Real.exp (-(r * x)))) x := by
  have h := (@hasDerivAt_neg_exp_mul_exp r x).neg
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)

private lemma hasDerivAt_one_sub_exp_neg_mul (r x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(r * s))) (r * Real.exp (-(r * x))) x := by
  have h := (@hasDerivAt_neg_exp_mul_exp r x).const_add 1
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; ring)

private lemma hasDerivAt_orderStatCDF_sum {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (mu t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ r ∈ Finset.Icc j k,
        (k.choose r : ℝ) * (1 - Real.exp (-(mu * s))) ^ r * (Real.exp (-(mu * s))) ^ (k - r))
      ((j : ℝ) * (k.choose j : ℝ) * mu *
        Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * t)) * (1 - Real.exp (-(mu * t))) ^ (j - 1))
      t := by
  let u : ℝ → ℝ := fun s ↦ 1 - Real.exp (-(mu * s))
  let v : ℝ → ℝ := fun s ↦ Real.exp (-(mu * s))
  let tele : ℕ → ℝ := fun m ↦
    (m : ℝ) * (k.choose m : ℝ) * mu * u t ^ (m - 1) * v t ^ (k - (m - 1))
  have hv_deriv : HasDerivAt v (-(mu * v t)) t := hasDerivAt_exp_neg_mul mu t
  have hu_deriv : HasDerivAt u (mu * v t) t := hasDerivAt_one_sub_exp_neg_mul mu t
  have hterm : ∀ r ∈ Finset.Icc j k,
      HasDerivAt (fun s : ℝ ↦ (k.choose r : ℝ) * u s ^ r * v s ^ (k - r))
        (tele r - tele (r + 1)) t := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hjr, hrk⟩
    have hr1 : 1 ≤ r := hj1.trans hjr
    have hd1 : HasDerivAt (fun s ↦ (k.choose r : ℝ) * u s ^ r)
        ((k.choose r : ℝ) * ((r : ℝ) * u t ^ (r - 1) * (mu * v t))) t :=
      (hu_deriv.pow r).const_mul (k.choose r : ℝ)
    have hd2 : HasDerivAt (fun s ↦ v s ^ (k - r))
        (((k - r : ℕ) : ℝ) * v t ^ (k - r - 1) * (-(mu * v t))) t :=
      hv_deriv.pow (k - r)
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow1 : v t * v t ^ (k - r) = v t ^ (k - (r - 1)) := by
      rw [← pow_succ']
      congr 1; omega
    have hp1 : (k.choose r : ℝ) * ((r : ℝ) * u t ^ (r - 1) * (mu * v t)) * v t ^ (k - r) =
        tele r := by
      calc (k.choose r : ℝ) * ((r : ℝ) * u t ^ (r - 1) * (mu * v t)) * v t ^ (k - r)
        _ = (r : ℝ) * (k.choose r : ℝ) * mu * u t ^ (r - 1) * (v t * v t ^ (k - r)) := by ring
        _ = tele r := by rw [hpow1]
    have hp2 : (k.choose r : ℝ) * u t ^ r *
        (((k - r : ℕ) : ℝ) * v t ^ (k - r - 1) * (-(mu * v t))) = -tele (r + 1) := by
      rcases eq_or_lt_of_le hrk with rfl | hr_lt
      · simp [tele]
      · have hch : (k.choose r : ℝ) * ((k - r : ℕ) : ℝ) =
            ((r + 1 : ℕ) : ℝ) * (k.choose (r + 1) : ℝ) := by
          have hnat := (Nat.choose_succ_right_eq k r).symm
          rw [mul_comm (k.choose (r + 1)) (r + 1)] at hnat
          exact_mod_cast hnat
        have hpow2 : v t ^ (k - r - 1) * v t = v t ^ (k - r) := by
          rw [← pow_succ]
          congr 1; omega
        calc (k.choose r : ℝ) * u t ^ r *
              (((k - r : ℕ) : ℝ) * v t ^ (k - r - 1) * (-(mu * v t)))
          _ = -(((k.choose r : ℝ) * ((k - r : ℕ) : ℝ)) * mu * u t ^ r *
              (v t ^ (k - r - 1) * v t)) := by ring
          _ = -tele (r + 1) := by rw [hch, hpow2]; simp [tele]
    rw [hp1, hp2, sub_eq_add_neg]
  have hsum := HasDerivAt.fun_sum hterm
  rw [sum_Icc_sub_succ hjk tele] at hsum
  have hzero : tele (k + 1) = 0 := by simp [tele]
  have hj_eq : tele j =
      (j : ℝ) * (k.choose j : ℝ) * mu *
        Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * t)) * (1 - Real.exp (-(mu * t))) ^ (j - 1) := by
    have hv_pow : v t ^ (k - (j - 1)) = Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * t)) := by
      simp only [v, ← Real.exp_nat_mul]
      congr 1; ring
    simp only [tele, u, hv_pow]
    ring
  rw [hzero, sub_zero, hj_eq] at hsum
  exact hsum

/-- The pushforward law of the $j$-th death time `pureDeathOrderStat k j` under
`pureDeathMeasure mu k` ($\mu > 0$, $1 \le j \le k$) has Lebesgue density
`pureDeathOrderStatPDF mu k j`. -/
theorem map_pureDeathOrderStat_eq_withDensity {mu : ℝ} {k j : ℕ} (hmu : 0 < mu) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) :
    (pureDeathMeasure mu k).map (pureDeathOrderStat k j) =
      Measure.withDensity volume (fun y ↦ ENNReal.ofReal (pureDeathOrderStatPDF mu k j y)) := by
  have _ : IsProbabilityMeasure (pureDeathMeasure mu k) :=
    isProbabilityMeasure_pureDeathMeasure hmu k
  have hfin_map : IsFiniteMeasure ((pureDeathMeasure mu k).map (pureDeathOrderStat k j)) :=
    inferInstance
  refine @Measure.ext_of_Iic ℝ _ _ _ _ _ _ _ _ hfin_map fun y ↦ ?_
  rw [Measure.map_apply (measurable_pureDeathOrderStat k j) measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic]
  rcases lt_or_ge y 0 with hy | hy
  · have hnull : pureDeathMeasure mu k (pureDeathOrderStat k j ⁻¹' Set.Iic y) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) ((ae_iff).mp (ae_pos_pureDeathMeasure hmu k))
      intro hpos
      have hnn : 0 ≤ pureDeathOrderStat k j ω := pureDeathOrderStat_nonneg fun i ↦ (hpos i).le
      linarith [Set.mem_Iic.mp hω]
    have hrhs : ∫⁻ t in Set.Iic y, ENNReal.ofReal (pureDeathOrderStatPDF mu k j t) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0)]
      · simp
      · intro t ht
        have htn : ¬ 0 ≤ t := not_le.mpr ((Set.mem_Iic.mp ht).trans_lt hy)
        simp [htn]
    rw [hnull, hrhs]
  · have hj_mem : 1 ≤ j ∧ j ≤ k := ⟨hj1, hjk⟩
    have hpre : pureDeathOrderStat k j ⁻¹' Set.Iic y =
        ⋃ r ∈ Finset.Icc j k, {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = r} := by
      ext ω
      rw [Set.mem_preimage, Set.mem_Iic, pureDeathOrderStat_def, dite_eq_left hj_mem,
        TauCeti.orderStatistic_le_iff]
      simp only [Set.mem_iUnion, Finset.mem_Icc, mem_ofPred]
      constructor
      · intro hlt
        refine ⟨#{i : Fin k | ω i ≤ y}, ⟨by omega, ?_⟩, rfl⟩
        simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin k ↦ ω i ≤ y)
      · rintro ⟨r, ⟨hjr, _⟩, hcard⟩
        omega
    have hdisj : (Finset.Icc j k : Set ℕ).PairwiseDisjoint
        (fun r ↦ {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = r}) :=
      fun r₁ _ r₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas_card : ∀ r ∈ Finset.Icc j k,
        MeasurableSet {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = r} := by
      intro r _
      have heq : {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = r} =
          ⋃ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, deathCylinder k y S := by
        ext ω
        simp only [mem_ofPred, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, mem_deathCylinder_iff]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨S, hc, hS⟩ ↦ hS ▸ hc⟩
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_deathCylinder k y S
    rw [hpre, measure_biUnion_finset hdisj hmeas_card]
    have hlhs : (∑ r ∈ Finset.Icc j k,
          pureDeathMeasure mu k {ω : Fin k → ℝ | #{i : Fin k | ω i ≤ y} = r}) =
        ENNReal.ofReal (∑ r ∈ Finset.Icc j k, (k.choose r : ℝ) *
          (1 - Real.exp (-(mu * y))) ^ r * (Real.exp (-(mu * y))) ^ (k - r)) := by
      have hexp_le : Real.exp (-(mu * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le hy))
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hexp_le) _))
          (pow_nonneg (Real.exp_nonneg _) _)]
      exact Finset.sum_congr rfl fun r _ ↦ pureDeathMeasure_card_le_eq hmu hy k r
    rw [hlhs, lintegral_Iic_eq_lintegral_Iio_add_Icc _ hy]
    have hneg_zero : ∫⁻ t in Set.Iio 0, ENNReal.ofReal (pureDeathOrderStatPDF mu k j t) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ 0)]
      · simp
      · intro t ht
        simp [not_le.mpr (Set.mem_Iio.mp ht)]
    rw [hneg_zero, zero_add]
    let g : ℝ → ℝ := fun t ↦
      (j : ℝ) * (k.choose j : ℝ) * mu *
        Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * t)) * (1 - Real.exp (-(mu * t))) ^ (j - 1)
    have hcont_g : Continuous g := by fun_prop
    have hcongr_Icc : ∫⁻ t in Set.Icc 0 y, ENNReal.ofReal (pureDeathOrderStatPDF mu k j t) =
        ∫⁻ t in Set.Icc 0 y, ENNReal.ofReal (g t) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [pureDeathOrderStatPDF_of_nonneg_choose hj1 hjk ht.1]
    have hg_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 y)), 0 ≤ g t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      dsimp only [g]
      rw [← pureDeathOrderStatPDF_of_nonneg_choose hj1 hjk ht.1]
      exact pureDeathOrderStatPDF_nonneg hmu.le k j t
    rw [hcongr_Icc, ← ofReal_integral_eq_lintegral_ofReal hcont_g.integrableOn_Icc hg_nonneg,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy]
    let F : ℝ → ℝ := fun s ↦ ∑ r ∈ Finset.Icc j k,
      (k.choose r : ℝ) * (1 - Real.exp (-(mu * s))) ^ r * (Real.exp (-(mu * s))) ^ (k - r)
    have hftc : ∫ t in (0 : ℝ)..y, g t = F y - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_orderStatCDF_sum hj1 hjk mu t)
        (hcont_g.intervalIntegrable 0 y)
    have hF0 : F 0 = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
      simp [hr0]
    rw [hftc, hF0, sub_zero]

/-- `pureDeathOrderStat k j` admits a probability density function with respect to Lebesgue
measure under `pureDeathMeasure mu k` when $\mu > 0$ and $1 \le j \le k$. -/
theorem hasPDF_pureDeathOrderStat {mu : ℝ} {k j : ℕ} (hmu : 0 < mu) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    HasPDF (pureDeathOrderStat k j) (pureDeathMeasure mu k) volume :=
  hasPDF_of_map_eq_withDensity (measurable_pureDeathOrderStat k j).aemeasurable
    (fun y ↦ ENNReal.ofReal (pureDeathOrderStatPDF mu k j y))
    (measurable_pureDeathOrderStatPDF mu k j).ennreal_ofReal.aemeasurable
    (map_pureDeathOrderStat_eq_withDensity hmu hj1 hjk)

/-- Almost-everywhere identification of `MeasureTheory.pdf` of `pureDeathOrderStat k j` under
`pureDeathMeasure mu k` with `ENNReal.ofReal (pureDeathOrderStatPDF mu k j ·)` for $\mu > 0$ and
$1 \le j \le k$. -/
theorem pdf_pureDeathOrderStat_ae_eq {mu : ℝ} {k j : ℕ} (hmu : 0 < mu) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) :
    pdf (pureDeathOrderStat k j) (pureDeathMeasure mu k) volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (pureDeathOrderStatPDF mu k j y) := by
  let _ : HasPDF (pureDeathOrderStat k j) (pureDeathMeasure mu k) volume :=
    hasPDF_pureDeathOrderStat hmu hj1 hjk
  exact (MeasureTheory.pdf.eq_of_map_eq_withDensity'
    (fun y ↦ ENNReal.ofReal (pureDeathOrderStatPDF mu k j y))
    (measurable_pureDeathOrderStatPDF mu k j).ennreal_ofReal.aemeasurable).mp
    (map_pureDeathOrderStat_eq_withDensity hmu hj1 hjk)

private lemma exponentialPDFReal_eq_ite (r y : ℝ) :
    exponentialPDFReal r y = if 0 ≤ y then r * Real.exp (-(r * y)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]

/-- Base case $j = 1$: for $k \ge 1$, the density of the first death time $Y_1^k$ equals the
exponential density `ProbabilityTheory.exponentialPDFReal` with rate $k\mu$. -/
theorem pureDeathOrderStatPDF_one {k : ℕ} (hk : 1 ≤ k) (mu y : ℝ) :
    pureDeathOrderStatPDF mu k 1 y = exponentialPDFReal ((k : ℝ) * mu) y := by
  rw [exponentialPDFReal_eq_ite]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy, pureDeathOrderStatPDF_of_nonneg_choose le_rfl hk hy]
    simp only [Nat.cast_one, one_mul, Nat.choose_one_right, Nat.sub_self, Nat.sub_zero, pow_zero,
      mul_one]
  · simp [hy]

/-- Spacing convolution recurrence: for $1 \le j < k$, the density of $Y_{j+1}^k$ is the
convolution of the density of $Y_j^k$ with the exponential inter-death spacing density of rate
$(k - j)\mu$. -/
theorem pureDeathOrderStatPDF_succ_eq_conv {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (mu y : ℝ) :
    pureDeathOrderStatPDF mu k (j + 1) y =
      ∫ x : ℝ, pureDeathOrderStatPDF mu k j x *
        exponentialPDFReal (((k - j : ℕ) : ℝ) * mu) (y - x) := by
  rcases lt_or_ge y 0 with hy | hy
  · have hzero : (fun x : ℝ ↦ pureDeathOrderStatPDF mu k j x *
        exponentialPDFReal (((k - j : ℕ) : ℝ) * mu) (y - x)) = fun _ ↦ 0 := by
      ext x
      rw [pureDeathOrderStatPDF_def, exponentialPDFReal_eq_ite]
      by_cases hx : 0 ≤ x
      · have hyx : ¬ 0 ≤ y - x := by linarith
        simp [hx, hyx]
      · simp [hx]
    rw [hzero, integral_zero, pureDeathOrderStatPDF_def, ite_eq_right (not_le.mpr hy)]
  · let h : ℝ → ℝ := fun x ↦
      (j : ℝ) * (k.choose j : ℝ) * (((k - j : ℕ) : ℝ) * mu) *
        Real.exp (-(((k - j : ℕ) : ℝ) * mu * y)) *
        (mu * Real.exp (-(mu * x)) * (1 - Real.exp (-(mu * x))) ^ (j - 1))
    have hsupp : (fun x : ℝ ↦ pureDeathOrderStatPDF mu k j x *
          exponentialPDFReal (((k - j : ℕ) : ℝ) * mu) (y - x)) =
        (Set.Icc 0 y).indicator h := by
      ext x
      by_cases hx : x ∈ Set.Icc 0 y
      · have hx0 : 0 ≤ x := hx.1
        have hxy : x ≤ y := hx.2
        have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
        rw [Set.indicator_of_mem hx, pureDeathOrderStatPDF_of_nonneg_choose hj1 hjk.le hx0,
          exponentialPDFReal_eq_ite, ite_eq_left hyx]
        have hsub_nat : ((k - (j - 1) : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) + 1 := by
          have hksub : k - (j - 1) = (k - j) + 1 := by omega
          exact_mod_cast hksub
        have hexp : Real.exp (-(((k - (j - 1) : ℕ) : ℝ) * mu * x)) *
            Real.exp (-((((k - j : ℕ) : ℝ) * mu) * (y - x))) =
            Real.exp (-(((k - j : ℕ) : ℝ) * mu * y)) * Real.exp (-(mu * x)) := by
          rw [← Real.exp_add, ← Real.exp_add, hsub_nat]
          congr 1; ring
        dsimp only [h]
        linear_combination (j : ℝ) * (k.choose j : ℝ) * mu * (((k - j : ℕ) : ℝ) * mu) *
          (1 - Real.exp (-(mu * x))) ^ (j - 1) * hexp
      · rw [Set.indicator_of_notMem hx, pureDeathOrderStatPDF_def, exponentialPDFReal_eq_ite]
        by_cases hx0 : 0 ≤ x
        · have hyx : ¬ 0 ≤ y - x := fun hsub ↦ hx ⟨hx0, sub_nonneg.mp hsub⟩
          simp [hx0, hyx]
        · simp [hx0]
    rw [hsupp, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy]
    let C : ℝ := (j : ℝ) * (k.choose j : ℝ) * (((k - j : ℕ) : ℝ) * mu) *
      Real.exp (-(((k - j : ℕ) : ℝ) * mu * y))
    let G : ℝ → ℝ := fun x ↦ C * ((1 / (j : ℝ)) * (1 - Real.exp (-(mu * x))) ^ j)
    have hderiv_G : ∀ x ∈ Set.uIcc 0 y, HasDerivAt G (h x) x := by
      intro x _
      have hexp_d := hasDerivAt_one_sub_exp_neg_mul mu x
      have hpow_d := ((hexp_d.pow j).const_mul (1 / (j : ℝ))).const_mul C
      refine hpow_d.congr_deriv ?_
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [C, h]
      field_simp [hj_ne]
    have hftc : ∫ x in (0 : ℝ)..y, h x = G y - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G
        ((by fun_prop : Continuous h).intervalIntegrable 0 y)
    have hG0 : G 0 = 0 := by
      have hj_ne : j ≠ 0 := by omega
      simp [G, hj_ne]
    rw [hftc, hG0, sub_zero,
      pureDeathOrderStatPDF_of_nonneg_choose (Nat.succ_pos j) (Nat.succ_le_of_lt hjk) hy]
    have hch : (k.choose j : ℝ) * ((k - j : ℕ) : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (k.choose (j + 1) : ℝ) := by
      have hnat := (Nat.choose_succ_right_eq k j).symm
      rw [mul_comm (k.choose (j + 1)) (j + 1)] at hnat
      exact_mod_cast hnat
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [G, C]
    have hprod : (j : ℝ) * (1 / (j : ℝ)) = 1 := mul_one_div_cancel hj_ne
    calc ((j + 1 : ℕ) : ℝ) * (k.choose (j + 1) : ℝ) * mu *
          Real.exp (-(((k - j : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ j
      _ = ((k.choose j : ℝ) * ((k - j : ℕ) : ℝ)) * mu *
          Real.exp (-(((k - j : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ j := by rw [hch]
      _ = (j : ℝ) * (k.choose j : ℝ) * (((k - j : ℕ) : ℝ) * mu) *
          Real.exp (-(((k - j : ℕ) : ℝ) * mu * y)) *
          ((1 / (j : ℝ)) * (1 - Real.exp (-(mu * y))) ^ j) := by
        linear_combination -((k.choose j : ℝ) * (((k - j : ℕ) : ℝ) * mu) *
          Real.exp (-(((k - j : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ j) * hprod

end PureDeathPDF

/-! ### Poisson-weighted series of pure-death order-statistic densities -/

section PoissonPDFMixture

private lemma shift_stationaryPopPMF_mul_pdf_eq {mu : ℝ} (hmu : 0 < mu) (lam : ℝ) (m r : ℕ)
    {y : ℝ} (hy : 0 ≤ y) :
    stationaryPopPMF lam mu (m + 1 + r) * pureDeathOrderStatPDF mu (m + 1 + r) (r + 1) y =
      ((lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * lam * Real.exp (-(lam / mu))) *
        (((lam / mu) * (1 - Real.exp (-(mu * y)))) ^ r / (r.factorial : ℝ)) := by
  rw [stationaryPopPMF_def, pureDeathOrderStatPDF_def, ite_eq_left hy]
  have hsub1 : (r + 1) - 1 = r := Nat.add_sub_cancel r 1
  have hsub2 : m + 1 + r - (r + 1) = m := by omega
  have hsub3 : m + 1 + r - r = m + 1 := Nat.add_sub_cancel (m + 1) r
  rw [hsub1, hsub2, hsub3]
  have hfac1 : (((m + 1 + r).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel : (1 / ((m + 1 + r).factorial : ℝ)) *
      (((m + 1 + r).factorial : ℝ) / (m.factorial : ℝ)) = 1 / (m.factorial : ℝ) := by
    field_simp [hfac1]
  have hpow : (lam / mu) ^ (m + 1 + r) * mu = (lam / mu) ^ m * lam * (lam / mu) ^ r := by
    rw [pow_add, pow_succ]
    linear_combination (lam / mu) ^ m * (lam / mu) ^ r * div_mul_cancel₀ lam hmu.ne'
  rw [mul_pow, div_eq_mul_one_div _ (r.factorial : ℝ)]
  linear_combination (lam / mu) ^ (m + 1 + r) * Real.exp (-(lam / mu)) *
      (1 / (r.factorial : ℝ)) * mu * Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) *
      (1 - Real.exp (-(mu * y))) ^ r * hcancel +
    (1 / (m.factorial : ℝ)) * Real.exp (-(lam / mu)) * (1 / (r.factorial : ℝ)) *
      Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ r * hpow

private lemma hasSum_shift_stationaryPopPMF_mul_pureDeathOrderStatPDF {mu : ℝ} (hmu : 0 < mu)
    (lam : ℝ) (m : ℕ) (y : ℝ) :
    HasSum (fun r : ℕ ↦ stationaryPopPMF lam mu (m + 1 + r) *
        pureDeathOrderStatPDF mu (m + 1 + r) (r + 1) y)
      (if 0 ≤ y then
        (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * lam *
          Real.exp (-((lam / mu) * Real.exp (-(mu * y))))
      else 0) := by
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]
    let z : ℝ := (lam / mu) * (1 - Real.exp (-(mu * y)))
    let C : ℝ := (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
      Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * lam * Real.exp (-(lam / mu))
    have hexp := (NormedSpace.expSeries_div_hasSum_exp z).mul_left C
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hsum_val : C * Real.exp z =
        (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * lam *
          Real.exp (-((lam / mu) * Real.exp (-(mu * y)))) := by
      dsimp only [C, z]
      rw [mul_assoc _ (Real.exp (-(lam / mu))), ← Real.exp_add]
      congr 1; congr 1; ring
    rw [hsum_val] at hexp
    exact hexp.congr_fun fun r ↦ shift_stationaryPopPMF_mul_pdf_eq hmu lam m r hy
  · rw [ite_eq_right hy]
    refine hasSum_zero.congr_fun fun r ↦ ?_
    simp [hy]

/-- Shifted-index form of the Poisson-weighted order-statistic density series for $\mu > 0$,
$\lambda \in \mathbb{R}$, $m \in \mathbb{N}$, and $y \in \mathbb{R}$. -/
theorem tsum_shift_stationaryPopPMF_mul_pureDeathOrderStatPDF {mu : ℝ} (hmu : 0 < mu) (lam : ℝ)
    (m : ℕ) (y : ℝ) :
    (∑' r : ℕ, stationaryPopPMF lam mu (m + 1 + r) *
        pureDeathOrderStatPDF mu (m + 1 + r) (r + 1) y) =
      if 0 ≤ y then
        (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * lam *
          Real.exp (-((lam / mu) * Real.exp (-(mu * y))))
      else 0 :=
  (hasSum_shift_stationaryPopPMF_mul_pureDeathOrderStatPDF hmu lam m y).tsum_eq

/-- Summability of the Poisson-weighted pure-death order-statistic density series
$k \mapsto \mathbf{1}_{k \ge m + 1}\,p_k f_{Y_{k-m}^k}(y)$. -/
theorem summable_stationaryPopPMF_mul_pureDeathOrderStatPDF (lam mu : ℝ) (m : ℕ) (y : ℝ) :
    Summable fun k : ℕ ↦
      if m + 1 ≤ k then
        stationaryPopPMF lam mu k * pureDeathOrderStatPDF mu k (k - m) y
      else 0 := by
  rw [← summable_nat_add_iff (m + 1)]
  by_cases hy : 0 ≤ y
  · let z : ℝ := (lam / mu) * (1 - Real.exp (-(mu * y)))
    let C : ℝ := (lam / mu) ^ (m + 1) * (1 / (m.factorial : ℝ)) *
      Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * mu * Real.exp (-(lam / mu))
    refine ((NormedSpace.expSeries_div_hasSum_exp z).mul_left C).summable.congr fun r ↦ ?_
    have hk : m + 1 ≤ r + (m + 1) := Nat.le_add_left (m + 1) r
    have hsub : r + (m + 1) - m = r + 1 := by omega
    have hsub1 : (r + 1) - 1 = r := Nat.add_sub_cancel r 1
    have hsub2 : r + (m + 1) - (r + 1) = m := by omega
    have hsub3 : r + (m + 1) - r = m + 1 := Nat.add_sub_cancel_left r (m + 1)
    rw [ite_eq_left hk, hsub, stationaryPopPMF_def, pureDeathOrderStatPDF_def, ite_eq_left hy,
      hsub1, hsub2, hsub3]
    have hfac1 : (((r + (m + 1)).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac1' : ((m + 1 + r).factorial : ℝ) ≠ 0 := by
      simpa only [add_comm (m + 1) r] using hfac1
    have hcancel : (1 / ((m + 1 + r).factorial : ℝ)) *
        (((m + 1 + r).factorial : ℝ) / (m.factorial : ℝ)) = 1 / (m.factorial : ℝ) := by
      field_simp [hfac1']
    dsimp only [C, z]
    have hfac_eq : ((r + (m + 1)).factorial : ℝ) = ((m + 1 + r).factorial : ℝ) := by
      rw [add_comm r (m + 1)]
    have hpow_eq : (lam / mu) ^ (r + (m + 1)) = (lam / mu) ^ (m + 1) * (lam / mu) ^ r := by
      rw [add_comm r (m + 1), pow_add]
    rw [hpow_eq, hfac_eq, mul_pow, div_eq_mul_one_div _ (r.factorial : ℝ)]
    symm
    calc (lam / mu) ^ (m + 1) * (lam / mu) ^ r * (1 / ((m + 1 + r).factorial : ℝ)) *
            Real.exp (-(lam / mu)) *
          (1 / (r.factorial : ℝ) * (((m + 1 + r).factorial : ℝ) / (m.factorial : ℝ)) * mu *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * (1 - Real.exp (-(mu * y))) ^ r)
      _ = ((lam / mu) ^ (m + 1) * ((1 / ((m + 1 + r).factorial : ℝ)) *
              (((m + 1 + r).factorial : ℝ) / (m.factorial : ℝ))) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * mu * Real.exp (-(lam / mu))) *
            (((lam / mu) ^ r * (1 - Real.exp (-(mu * y))) ^ r) * (1 / (r.factorial : ℝ))) := by
          ring
      _ = ((lam / mu) ^ (m + 1) * (1 / (m.factorial : ℝ)) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * mu * Real.exp (-(lam / mu))) *
            (((lam / mu) ^ r * (1 - Real.exp (-(mu * y))) ^ r) * (1 / (r.factorial : ℝ))) := by
          rw [hcancel]
  · refine summable_zero.congr fun r ↦ ?_
    simp [hy]

/-- Closed-form Poisson mixture $\sum_{k=m+1}^\infty p_k f_{Y_{k-m}^k}(y) =
(\lambda / \mu)^m \frac{1}{m!} e^{-(m+1)\mu y} \lambda e^{-(\lambda/\mu)e^{-\mu y}} \mathbf{1}_+(y)$
for $\mu > 0$, $\lambda \in \mathbb{R}$, $m \in \mathbb{N}$, and every $y \in \mathbb{R}$. -/
theorem tsum_stationaryPopPMF_mul_pureDeathOrderStatPDF {mu : ℝ} (hmu : 0 < mu) (lam : ℝ)
    (m : ℕ) (y : ℝ) :
    (∑' k : ℕ,
        if m + 1 ≤ k then
          stationaryPopPMF lam mu k * pureDeathOrderStatPDF mu k (k - m) y
        else 0) =
      if 0 ≤ y then
        (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * lam *
          Real.exp (-((lam / mu) * Real.exp (-(mu * y))))
      else 0 := by
  have hshift : HasSum (fun k : ℕ ↦
        if m + 1 ≤ k then
          stationaryPopPMF lam mu k * pureDeathOrderStatPDF mu k (k - m) y
        else 0)
      (if 0 ≤ y then
        (lam / mu) ^ m * (1 / (m.factorial : ℝ)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * mu * y)) * lam *
          Real.exp (-((lam / mu) * Real.exp (-(mu * y))))
      else 0) := by
    rw [← hasSum_nat_add_iff' (m + 1)]
    have h0 : (∑ i ∈ Finset.range (m + 1),
        if m + 1 ≤ i then
          stationaryPopPMF lam mu i * pureDeathOrderStatPDF mu i (i - m) y
        else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))
    rw [h0, sub_zero]
    refine (hasSum_shift_stationaryPopPMF_mul_pureDeathOrderStatPDF hmu lam m y).congr_fun
      fun r ↦ ?_
    have hk : m + 1 ≤ r + (m + 1) := Nat.le_add_left (m + 1) r
    have hsub : r + (m + 1) - m = r + 1 := by omega
    rw [ite_eq_left hk, hsub, add_comm r (m + 1)]
  exact hshift.tsum_eq

end PoissonPDFMixture

end Papers.arxiv_2404_14035

end
