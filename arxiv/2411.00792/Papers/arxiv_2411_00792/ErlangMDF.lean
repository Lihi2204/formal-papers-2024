module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan
   Li, Jianghua Liu, Zhi-Ming Ma, "Erlang Model for Multi-type Data Flow", arXiv:2411.00792
   (v1), https://arxiv.org/abs/2411.00792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00792.Defs
public import PaperLib.Probability.Queueing.KaufmanRoberts
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Erlang Formula and Discrete-Skeleton Convergence for MDF (Section 3)

This module formalizes the continuous-time Erlang Multirate Loss Model (`EMLM`), the discrete-time
`MDF(λ, p, t_s)` discrete-skeleton decomposition, the small-step convergence `t_s → 0`, and the
marginal invariance under time-varying identically distributed user demands from Section 3
(`\label{section3}`) of `arXiv:2411.00792v1`.

## Main declarations

- `emlmTotalLaw_real_singleton`, `emlm_kaufmanRoberts_recursion`,
  `hasSum_emlmTotalLaw_real_singleton`, `tsum_emlmTotalLaw_real_singleton`,
  `emlmBlockingProb_eq_kaufmanRobertsBlockingProb`, `MDFSystem.emlmTruncCap`,
  `MDFSystem.emlmTruncBlockingProb`: Kaufman–Roberts occupancy recursion and blocking formulas
  for the continuous-time EMLM (`\eqref{EMLM}`, `\eqref{constrain_EMLM}`, `\eqref{gs}`).
- `stationaryTotalLaw_real_singleton`, `blockingProb_eq_kaufmanRobertsBlockingProb`,
  `hasSum_geometricCohortRate`, `weightedPoissonSumLaw`, `weightedPoissonSumLaw_conv`,
  `oneStepDiscretization_conv_law`, `oneStepSkeletonClassRate_add`: exact stationary law of
  `MDF(λ, p, t_s)` via geometric age-cohort thinning and convolution superposition of continuing
  and newly arriving discrete-skeleton demands (`\eqref{hat S}`, `\eqref{dis}`).
- `tendsto_stationaryClassLoad_of_tendsto_neg_log_div`,
  `discretization_error_mean_tendsto_zero`, `discretization_error_eq_zero_of_no_jumps`,
  `MDFSystem.stationaryTotalLawAt`, `tendsto_stationaryTotalLaw_real_singleton`,
  `tendsto_stationaryTotalLaw_event`: Theorem `\ref{tt1}` (`\eqref{dis}`, `\eqref{===}`),
  establishing convergence of offered loads, discretization error, point masses, and arbitrary
  event probabilities of `MDF(λ, p(t_s), t_s)` to `EMLM(λ, μ)` as `-ln p(t_s) / t_s → μ`.
- `MDFSystem.classJumpLaw`, `emlmTotalLaw_eq_compoundPoissonMeasure`,
  `timeVarying_marginal_invariance`: Corollary `\ref{co}` (`\eqref{assume of EMLM2}`), proving
  that for a Poisson active user count `A(t) ~ Poi(λ N / μ)` independent of mutually independent
  single-time user demands `X_i(t) ~ ∑_k a_k δ_{b_k}`, the aggregate demand has exact law
  `sys.emlmTotalLaw mu` regardless of cross-time correlation.
- `tendsto_blockingProb_emlmBlockingProb`, `blockingProb_sub_emlmTruncBlockingProb_le`:
  Theorem `\ref{t1}` (`\eqref{bp2}`), proving convergence of the `MDF(λ, p(t_s), t_s)` tolerance
  blocking probability to `sys.emlmBlockingProb mu C α` as `t_s → 0^+` and decomposing the
  discrepancy against the finite-capacity truncated EMLM formula.

## Source correspondence

All labels below refer to `black.tex` (`arXiv:2411.00792v1`):

- Section 3.1 (`black.tex:313-345`), `\label{EMLM}`, `\label{constrain_EMLM}`, `\label{gs}`,
  `\label{re1}`: `emlmTotalLaw_real_singleton`, `emlm_kaufmanRoberts_recursion`,
  `hasSum_emlmTotalLaw_real_singleton`, `tsum_emlmTotalLaw_real_singleton`,
  `emlmBlockingProb_eq_kaufmanRobertsBlockingProb`, `MDFSystem.emlmTruncCap`,
  `MDFSystem.emlmTruncBlockingProb`.
- Section 3.2 (`black.tex:414-498`), `\label{error}`, `\label{hat S}`, `\label{tt1}`,
  `\label{dis}`, `\label{===}`, `\label{co}`: `stationaryTotalLaw_real_singleton`,
  `blockingProb_eq_kaufmanRobertsBlockingProb`, `hasSum_geometricCohortRate`,
  `weightedPoissonSumLaw`, `weightedPoissonSumLaw_conv`, `oneStepDiscretization_conv_law`,
  `oneStepSkeletonClassRate_add`, `tendsto_stationaryClassLoad_of_tendsto_neg_log_div`,
  `discretization_error_mean_tendsto_zero`, `discretization_error_eq_zero_of_no_jumps`,
  `MDFSystem.stationaryTotalLawAt`, `tendsto_stationaryTotalLaw_real_singleton`,
  `tendsto_stationaryTotalLaw_event`, `MDFSystem.classJumpLaw`,
  `emlmTotalLaw_eq_compoundPoissonMeasure`, `timeVarying_marginal_invariance`.
- Section 3.3 (`black.tex:499-540`), `\label{t1}`, `\label{bp2}`:
  `tendsto_blockingProb_emlmBlockingProb`, `blockingProb_sub_emlmTruncBlockingProb_le`.

## Formalization notes

1. In Theorem `\ref{tt1}` (`\label{dis}`, `black.tex:477`), the stationary Poisson parameter is
   written as `λ t_s a_k N (1 - p t_s / ln p)` with an extraneous `t_s` factor in the second term;
   for geometric survival probability `p ∈ (0, 1)`, summing over all entry slots gives
   `λ N t_s a_k ∑_{r=0}^∞ p^r = λ N t_s a_k / (1 - p) → λ N a_k / μ` as `-ln p / t_s → μ`.
2. In `\label{constrain_EMLM}` and `\label{bp2}` (`black.tex:330, 510`), the infinite-population
   Poisson superposition `S_{EMLM} = ∑_k b_k M_k` has unbounded support on `ℕ` (normalized over all
   `j ∈ ℕ` in `tsum_emlmTotalLaw_real_singleton`), whereas truncating at `j ≤ N max_k b_k` defines
   the finite-capacity truncated EMLM distribution `MDFSystem.emlmTruncBlockingProb`; see
   `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset Topology
open scoped ENNReal NNReal Nat MeasureTheory

namespace Papers.arxiv_2411_00792

/-! ### 1. Helper lemmas for discrete measures and weighted Poisson sums -/

private lemma measureReal_set_eq_tsum_indicator (μ : Measure ℕ) [IsFiniteMeasure μ] (E : Set ℕ) :
    μ.real E = ∑' j : ℕ, E.indicator (fun n : ℕ ↦ μ.real {n}) j := by
  have htsum := μ.tsum_indicator_apply_singleton E MeasurableSet.of_discrete
  have hne : ∀ j : ℕ, E.indicator (fun n : ℕ ↦ μ {n}) j ≠ ⊤ := by
    intro j
    by_cases hj : j ∈ E <;> simp [Set.indicator, hj, measure_ne_top]
  rw [Measure.real_def, ← htsum, ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j ∈ E
  · simp [Set.indicator, hj, Measure.real_def]
  · simp [Set.indicator, hj]

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Law of a weighted sum `∑ k : Fin K, b k * N k` of independent `N k ~ Poi(r k)`. -/
def weightedPoissonSumLaw {K : ℕ} (r : Fin K → ℝ) (b : Fin K → ℕ) : Measure ℕ :=
  (Measure.pi fun k : Fin K ↦ poissonMeasure (Real.toNNReal (r k))).map
    (fun N : Fin K → ℕ ↦ ∑ k : Fin K, b k * N k)

/-- Definitional unfolding of `weightedPoissonSumLaw`. -/
theorem weightedPoissonSumLaw_def {K : ℕ} (r : Fin K → ℝ) (b : Fin K → ℕ) :
    weightedPoissonSumLaw r b =
      (Measure.pi fun k : Fin K ↦ poissonMeasure (Real.toNNReal (r k))).map
        (fun N : Fin K → ℕ ↦ ∑ k : Fin K, b k * N k) := by
  unfold weightedPoissonSumLaw
  rfl

/-- `weightedPoissonSumLaw r b` is always a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureWeightedPoissonSumLaw {K : ℕ} (r : Fin K → ℝ)
    (b : Fin K → ℕ) : IsProbabilityMeasure (weightedPoissonSumLaw r b) where
  measure_univ := by
    rw [weightedPoissonSumLaw_def, Measure.map_apply
      (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _) MeasurableSet.univ]
    simp

private lemma charFun_map_natCast_weightedPoissonSumLaw {K : ℕ} (r : Fin K → ℝ)
    (b : Fin K → ℕ) (t : ℝ) :
    charFun ((weightedPoissonSumLaw r b).map (Nat.cast : ℕ → ℝ)) t =
      Complex.exp (∑ k : Fin K,
        (Real.toNNReal (r k) : ℂ) *
          (Complex.exp ((t * (b k : ℝ) : ℝ) * Complex.I) - 1)) := by
  have hmN : Measurable (fun N : Fin K → ℕ ↦ ∑ k : Fin K, b k * N k) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _
  have hmComp : Measurable (fun N : Fin K → ℕ ↦ ((∑ k : Fin K, b k * N k : ℕ) : ℝ)) :=
    measurable_from_top.comp hmN
  rw [weightedPoissonSumLaw_def, Measure.map_map measurable_from_top hmN]
  simp_rw [Function.comp_def]
  rw [charFun_apply_real, integral_map hmComp.aemeasurable (by fun_prop)]
  have hfun :
      (fun N : Fin K → ℕ ↦
          Complex.exp ((t : ℂ) * ((∑ k : Fin K, b k * N k : ℕ) : ℝ) * Complex.I)) =
        fun N : Fin K → ℕ ↦
          ∏ k : Fin K, Complex.exp (((t * (b k : ℝ) : ℝ) : ℂ) * (N k : ℝ) * Complex.I) := by
    funext N
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, integral_fintype_prod_eq_prod
    (f := fun (k : Fin K) (n : ℕ) ↦
      Complex.exp (((t * (b k : ℝ) : ℝ) : ℂ) * (n : ℝ) * Complex.I))]
  have hfac (k : Fin K) :
      ∫ n : ℕ, Complex.exp (((t * (b k : ℝ) : ℝ) : ℂ) * (n : ℝ) * Complex.I)
          ∂poissonMeasure (Real.toNNReal (r k)) =
        Complex.exp ((Real.toNNReal (r k) : ℂ) *
          (Complex.exp ((t * (b k : ℝ) : ℝ) * Complex.I) - 1)) := by
    have hpo := charFun_map_cast_poissonMeasure (Real.toNNReal (r k)) (t * (b k : ℝ))
    rw [charFun_apply_real, integral_map measurable_from_top.aemeasurable (by fun_prop)] at hpo
    convert hpo using 2
  simp_rw [hfac, ← Complex.exp_sum]

private lemma map_natCast_conv_of_isProbabilityMeasure (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ ∗ ν).map (Nat.cast : ℕ → ℝ) =
      (μ.map (Nat.cast : ℕ → ℝ)) ∗ (ν.map (Nat.cast : ℕ → ℝ)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_apply_real, charFun_apply_real, charFun_apply_real,
    integral_map measurable_from_top.aemeasurable (by fun_prop),
    integral_map measurable_from_top.aemeasurable (by fun_prop),
    integral_map measurable_from_top.aemeasurable (by fun_prop),
    Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
  have hfun :
      (fun xy : ℕ × ℕ ↦ Complex.exp ((t : ℂ) * ((xy.1 + xy.2 : ℕ) : ℝ) * Complex.I)) =
        fun xy : ℕ × ℕ ↦
          Complex.exp ((t : ℂ) * (xy.1 : ℝ) * Complex.I) *
            Complex.exp ((t : ℂ) * (xy.2 : ℝ) * Complex.I) := by
    funext xy
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, integral_prod_mul (fun x : ℕ ↦ Complex.exp ((t : ℂ) * (x : ℝ) * Complex.I))
    (fun y : ℕ ↦ Complex.exp ((t : ℂ) * (y : ℝ) * Complex.I))]

/-! ### 2. EMLM Kaufman–Roberts characterization (`\eqref{EMLM}`, `\eqref{gs}`) -/

/-- Exact singleton point mass of `sys.emlmTotalLaw mu` expressed via normalized Kaufman–Roberts
occupancy probabilities (`\eqref{EMLM}`). -/
theorem emlmTotalLaw_real_singleton {K : ℕ} (sys : MDFSystem K) {mu : ℝ} (hmu : 0 < mu) (j : ℕ) :
    (sys.emlmTotalLaw mu).real {j} = kaufmanRobertsProb (sys.emlmClassLoad mu) sys.b j := by
  rw [MDFSystem.emlmTotalLaw_def,
    map_sum_pi_poissonMeasure_real_singleton_eq (sys.emlmClassLoad_nonneg hmu) sys.hb_pos j,
    kaufmanRobertsProb_apply]

/-- **Kaufman–Roberts recurrence (`\eqref{EMLM}`, `black.tex:322`)** for the continuous-time EMLM
stationary distribution `q(j) = ℙ(S_{EMLM} = j)`:
`∑_{k=1}^K (λ_k / μ) b_k 1_{b_k ≤ j} q(j - b_k) = j q(j)`. -/
theorem emlm_kaufmanRoberts_recursion {K : ℕ} (sys : MDFSystem K) {mu : ℝ} (hmu : 0 < mu) (j : ℕ) :
    ∑ k : Fin K, sys.emlmClassLoad mu k * (sys.b k : ℝ) *
      (if sys.b k ≤ j then (sys.emlmTotalLaw mu).real {j - sys.b k} else 0) =
      (j : ℝ) * (sys.emlmTotalLaw mu).real {j} := by
  simp_rw [emlmTotalLaw_real_singleton sys hmu]
  exact (mul_kaufmanRobertsProb_eq_sum (sys.emlmClassLoad mu) sys.b j).symm

/-- Unconditional normalization `HasSum (fun j ↦ ℙ(S_{EMLM} = j)) 1` over `ℕ`
(`\eqref{constrain_EMLM}`). -/
theorem hasSum_emlmTotalLaw_real_singleton {K : ℕ} (sys : MDFSystem K) {mu : ℝ} (hmu : 0 < mu) :
    HasSum (fun j : ℕ ↦ (sys.emlmTotalLaw mu).real {j}) 1 := by
  have heq : (fun j : ℕ ↦ (sys.emlmTotalLaw mu).real {j}) =
      kaufmanRobertsProb (sys.emlmClassLoad mu) sys.b :=
    funext fun j ↦ emlmTotalLaw_real_singleton sys hmu j
  rw [heq]
  exact hasSum_kaufmanRobertsProb (sys.emlmClassLoad_nonneg hmu) sys.hb_pos

/-- Normalization series `∑'_{j=0}^∞ ℙ(S_{EMLM} = j) = 1` (`\eqref{constrain_EMLM}`). -/
theorem tsum_emlmTotalLaw_real_singleton {K : ℕ} (sys : MDFSystem K) {mu : ℝ} (hmu : 0 < mu) :
    (∑' j : ℕ, (sys.emlmTotalLaw mu).real {j}) = 1 :=
  (hasSum_emlmTotalLaw_real_singleton sys hmu).tsum_eq

/-- Equivalence between `sys.emlmBlockingProb mu C α` and the infinite-capacity Kaufman–Roberts
tail blocking probability `kaufmanRobertsBlockingProb (sys.emlmClassLoad mu) sys.b (C / α)`. -/
theorem emlmBlockingProb_eq_kaufmanRobertsBlockingProb {K : ℕ} (sys : MDFSystem K) {mu : ℝ}
    (hmu : 0 < mu) (C α : ℝ) :
    sys.emlmBlockingProb mu C α =
      kaufmanRobertsBlockingProb (sys.emlmClassLoad mu) sys.b (C / α) := by
  rw [MDFSystem.emlmBlockingProb_def, measureReal_set_eq_tsum_indicator,
    kaufmanRobertsBlockingProb_apply]
  refine tsum_congr fun j ↦ ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, emlmTotalLaw_real_singleton sys hmu j]

/-- Upper capacity truncation `N * max_k b_k` used in `\eqref{constrain_EMLM}` and `\eqref{gs}`
when capping total occupancy by `N` users each taking at most `max_k b_k` units. -/
def MDFSystem.emlmTruncCap {K : ℕ} (sys : MDFSystem K) : ℕ :=
  sys.N * Finset.univ.sup sys.b

/-- Definitional unfolding of `MDFSystem.emlmTruncCap`. -/
theorem MDFSystem.emlmTruncCap_def {K : ℕ} (sys : MDFSystem K) :
    sys.emlmTruncCap = sys.N * Finset.univ.sup sys.b := by
  unfold MDFSystem.emlmTruncCap
  rfl

/-- Finite-capacity truncated EMLM blocking probability (`\eqref{gs}`, `black.tex:334`), obtained by
normalizing the Kaufman–Roberts weights on `{0, …, N * max_k b_k}`. -/
def MDFSystem.emlmTruncBlockingProb {K : ℕ} (sys : MDFSystem K) (mu C α : ℝ) : ℝ :=
  kaufmanRobertsTruncBlockingProb (sys.emlmClassLoad mu) sys.b sys.emlmTruncCap (C / α)

/-- Definitional unfolding of `MDFSystem.emlmTruncBlockingProb`. -/
theorem MDFSystem.emlmTruncBlockingProb_def {K : ℕ} (sys : MDFSystem K) (mu C α : ℝ) :
    sys.emlmTruncBlockingProb mu C α =
      kaufmanRobertsTruncBlockingProb (sys.emlmClassLoad mu) sys.b sys.emlmTruncCap (C / α) := by
  unfold MDFSystem.emlmTruncBlockingProb
  rfl

/-! ### 3. Stationary distribution of `MDF(λ, p, t_s)` and Theorem `\ref{tt1}` -/

/-- Exact singleton point mass of `sys.stationaryTotalLaw` expressed via normalized Kaufman–Roberts
occupancy probabilities with class loads `λ N t_s a_k / (1 - p)` (corrected `\eqref{dis}`). -/
theorem stationaryTotalLaw_real_singleton {K : ℕ} (sys : MDFSystem K) (j : ℕ) :
    sys.stationaryTotalLaw.real {j} = kaufmanRobertsProb sys.stationaryClassLoad sys.b j := by
  rw [MDFSystem.stationaryTotalLaw_def,
    map_sum_pi_poissonMeasure_real_singleton_eq sys.stationaryClassLoad_nonneg sys.hb_pos j,
    kaufmanRobertsProb_apply]

/-- Equivalence between `sys.blockingProb C α` and the Kaufman–Roberts tail blocking probability
at `sys.stationaryClassLoad`. -/
theorem blockingProb_eq_kaufmanRobertsBlockingProb {K : ℕ} (sys : MDFSystem K) (C α : ℝ) :
    sys.blockingProb C α = kaufmanRobertsBlockingProb sys.stationaryClassLoad sys.b (C / α) := by
  rw [MDFSystem.blockingProb_def, measureReal_set_eq_tsum_indicator,
    kaufmanRobertsBlockingProb_apply]
  refine tsum_congr fun j ↦ ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, stationaryTotalLaw_real_singleton sys j]

/-- **Geometric age-cohort thinning superposition**: summing the thinned class-`k` arrival rates
`(λ N t_s) a_k p^r` over all survival ages `r ∈ ℕ` yields the exact stationary class-`k` offered
load `λ N t_s a_k / (1 - p)`. -/
theorem hasSum_geometricCohortRate {K : ℕ} (sys : MDFSystem K) (k : Fin K) :
    HasSum (fun r : ℕ ↦ sys.stepArrivalRate * sys.a k * sys.p ^ r)
      (sys.stationaryClassLoad k) := by
  have hgeom :=
    (hasSum_geometric_of_lt_one sys.hp_pos.le sys.hp_lt_one).mul_left
      (sys.stepArrivalRate * sys.a k)
  have hval : (sys.stepArrivalRate * sys.a k) * (1 - sys.p)⁻¹ = sys.stationaryClassLoad k := by
    rw [MDFSystem.stepArrivalRate_def, MDFSystem.stationaryClassLoad_def, div_eq_mul_inv]
  rwa [hval] at hgeom

/-- Convolution of independent weighted Poisson sum laws adds their class rate vectors
(`\eqref{hat S}`, `black.tex:438-469`). -/
theorem weightedPoissonSumLaw_conv {K : ℕ} {r₁ r₂ : Fin K → ℝ}
    (hr₁ : ∀ k, 0 ≤ r₁ k) (hr₂ : ∀ k, 0 ≤ r₂ k) (b : Fin K → ℕ) :
    weightedPoissonSumLaw r₁ b ∗ weightedPoissonSumLaw r₂ b =
      weightedPoissonSumLaw (fun k ↦ r₁ k + r₂ k) b := by
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  apply Measure.ext_of_charFun
  funext t
  rw [map_natCast_conv_of_isProbabilityMeasure, charFun_conv,
    charFun_map_natCast_weightedPoissonSumLaw, charFun_map_natCast_weightedPoissonSumLaw,
    charFun_map_natCast_weightedPoissonSumLaw, ← Complex.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnn : Real.toNNReal (r₁ k + r₂ k) = Real.toNNReal (r₁ k) + Real.toNNReal (r₂ k) :=
    Real.toNNReal_add (hr₁ k) (hr₂ k)
  rw [hnn]
  push_cast
  ring

/-- **One-step discrete-skeleton superposition (`\eqref{hat S}`, `black.tex:466-469`)**: the sum of
independent continuing demand `Ŝ_c` and newly arriving demand `Ŝ_a` has the weighted Poisson sum
law with summed class rates `r₁ k + r₂ k`. -/
theorem oneStepDiscretization_conv_law {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r₁ r₂ : Fin K → ℝ} (hr₁ : ∀ k, 0 ≤ r₁ k) (hr₂ : ∀ k, 0 ≤ r₂ k)
    (b : Fin K → ℕ) {S₁ S₂ : Ω → ℕ} (hindep : IndepFun S₁ S₂ P)
    (hS₁ : HasLaw S₁ (weightedPoissonSumLaw r₁ b) P)
    (hS₂ : HasLaw S₂ (weightedPoissonSumLaw r₂ b) P) :
    HasLaw (S₁ + S₂) (weightedPoissonSumLaw (fun k ↦ r₁ k + r₂ k) b) P := by
  rw [← weightedPoissonSumLaw_conv hr₁ hr₂ b]
  exact hindep.hasLaw_add hS₁ hS₂

/-- Algebraic rate identity for `\eqref{hat S}` (`black.tex:469`): adding the continuing class-`k`
rate `λ t_s a_k N p_μ / μ` and the arrival class-`k` rate `λ t_s a_k N` gives
`λ t_s a_k N (1 + p_μ / μ)`. -/
theorem oneStepSkeletonClassRate_add (lam t_s a_k p_mu mu : ℝ) (N : ℕ) :
    lam * t_s * a_k * (N : ℝ) * p_mu / mu + lam * t_s * a_k * (N : ℝ) =
      lam * t_s * a_k * (N : ℝ) * (1 + p_mu / mu) := by
  ring

/-- **Offered-load convergence (`t_s → 0^+`)**: if `p(t_s) ∈ (0, 1)` eventually and
`-ln p(t_s) / t_s → μ > 0`, then the discrete-time stationary class-`k` offered load
`λ N t_s a_k / (1 - p(t_s))` converges to the EMLM class-`k` offered load `λ N a_k / μ`. -/
theorem tendsto_stationaryClassLoad_of_tendsto_neg_log_div {p : ℝ → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hp_mem : ∀ᶠ t_s in nhdsWithin 0 (Set.Ioi 0), 0 < p t_s ∧ p t_s < 1)
    (hp_lim : Tendsto (fun t_s ↦ -Real.log (p t_s) / t_s) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 mu))
    (lam : ℝ) (N : ℕ) (a_k : ℝ) :
    Tendsto (fun t_s ↦ lam * (N : ℝ) * t_s * a_k / (1 - p t_s))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (lam * (N : ℝ) * a_k / mu)) := by
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let u : ℝ → ℝ := fun t_s ↦ -Real.log (p t_s)
  have ht_zero : Tendsto (fun t_s : ℝ ↦ t_s) l (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu_zero : Tendsto u l (𝓝 0) := by
    have hmul : Tendsto (fun t_s ↦ (-Real.log (p t_s) / t_s) * t_s) l (𝓝 (mu * 0)) :=
      hp_lim.mul ht_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t_s (ht_s : 0 < t_s)
    simp only [u, div_mul_cancel₀ _ ht_s.ne']
  have hu_pos : ∀ᶠ t_s in l, 0 < u t_s := by
    have hdiv_pos : ∀ᶠ t_s in l, 0 < -Real.log (p t_s) / t_s :=
      hp_lim.eventually (Ioi_mem_nhds hmu)
    filter_upwards [self_mem_nhdsWithin, hdiv_pos] with t_s (ht_s : 0 < t_s) hd
    have hmul := mul_pos hd ht_s
    rwa [div_mul_cancel₀ _ ht_s.ne'] at hmul
  have hu_nhds : Tendsto u l (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_zero, hu_pos⟩
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
      have hc := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      convert hc using 1
      · funext x; rfl
      · norm_num
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp
    convert hsub using 1
    norm_num
  have hslope : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hratio : Tendsto (fun t_s ↦ (1 - p t_s) / t_s) l (𝓝 mu) := by
    have hcomp : Tendsto (fun t_s ↦ ((1 - Real.exp (-u t_s)) / u t_s) * (u t_s / t_s))
        l (𝓝 (1 * mu)) :=
      (hslope.comp hu_nhds).mul hp_lim
    rw [one_mul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hp_mem, hu_pos] with t_s hp hu
    have hexp_u : Real.exp (-u t_s) = p t_s := by
      simp only [u, neg_neg]
      exact Real.exp_log hp.1
    rw [hexp_u, div_mul_div_cancel₀ hu.ne']
  have hload : Tendsto (fun t_s ↦ (lam * (N : ℝ) * a_k) / ((1 - p t_s) / t_s))
      l (𝓝 ((lam * (N : ℝ) * a_k) / mu)) :=
    tendsto_const_nhds.div hratio hmu.ne'
  refine hload.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp_mem] with t_s (ht_s : 0 < t_s) hp
  have h1p : 1 - p t_s ≠ 0 := (sub_pos.mpr hp.2).ne'
  field_simp [ht_s.ne', h1p]

/-- **Mean discretization error convergence (`\eqref{error}`, `black.tex:429`)**:
`(max_k b_k) (λ N t_s + (λ N / μ) (1 - e^{-μ t_s})) → 0` as `t_s → 0`. -/
theorem discretization_error_mean_tendsto_zero (bMax N : ℕ) (lam mu : ℝ) :
    Tendsto
      (fun t_s : ℝ ↦
        (bMax : ℝ) * (lam * (N : ℝ) * t_s + (lam * (N : ℝ) / mu) * (1 - Real.exp (-mu * t_s))))
      (𝓝 0) (𝓝 0) := by
  have hcont : Continuous
      (fun t_s : ℝ ↦
        (bMax : ℝ) *
          (lam * (N : ℝ) * t_s + (lam * (N : ℝ) / mu) * (1 - Real.exp (-mu * t_s)))) := by
    fun_prop
  simpa using hcont.tendsto 0

/-- **Pathwise zero-discrepancy bound (`\eqref{===}`, `black.tex:424, 479`)**: whenever no arrivals
(`arrCount = 0`) and no departures (`depCount = 0`) occur in the discretization window, any
discretized demand `sDisc : ℕ` and continuous-time demand `sEmlm : ℕ` satisfying the coupling bound
`|(sDisc : ℝ) - (sEmlm : ℝ)| ≤ (bMax : ℝ) * ((arrCount : ℝ) + (depCount : ℝ))` coincide. -/
theorem discretization_error_eq_zero_of_no_jumps {bMax arrCount depCount sDisc sEmlm : ℕ}
    (herr_le : |(sDisc : ℝ) - (sEmlm : ℝ)| ≤ (bMax : ℝ) * ((arrCount : ℝ) + (depCount : ℝ)))
    (harr : arrCount = 0) (hdep : depCount = 0) :
    sDisc = sEmlm := by
  subst harr hdep
  simp only [Nat.cast_zero, add_zero, mul_zero, abs_nonpos_iff, sub_eq_zero,
    Nat.cast_inj] at herr_le
  exact herr_le

/-- Stationary total demand law of `MDF(λ, p_t, t_s)` parameterized directly by `(p_t, t_s)`
for fixed `(N, lam, b, a)` of `sys`. -/
def MDFSystem.stationaryTotalLawAt {K : ℕ} (sys : MDFSystem K) (p_t t_s : ℝ) : Measure ℕ :=
  weightedPoissonSumLaw
    (fun k : Fin K ↦ sys.lam * (sys.N : ℝ) * t_s * sys.a k / (1 - p_t)) sys.b

/-- Definitional unfolding of `MDFSystem.stationaryTotalLawAt`. -/
theorem MDFSystem.stationaryTotalLawAt_def {K : ℕ} (sys : MDFSystem K) (p_t t_s : ℝ) :
    sys.stationaryTotalLawAt p_t t_s =
      weightedPoissonSumLaw
        (fun k : Fin K ↦ sys.lam * (sys.N : ℝ) * t_s * sys.a k / (1 - p_t)) sys.b := by
  unfold MDFSystem.stationaryTotalLawAt
  rfl

/-- At `(sys.p, sys.t_s)`, `sys.stationaryTotalLawAt` equals `sys.stationaryTotalLaw`. -/
theorem MDFSystem.stationaryTotalLawAt_self {K : ℕ} (sys : MDFSystem K) :
    sys.stationaryTotalLawAt sys.p sys.t_s = sys.stationaryTotalLaw := by
  rw [MDFSystem.stationaryTotalLawAt_def, weightedPoissonSumLaw_def,
    MDFSystem.stationaryTotalLaw_def]
  simp_rw [← MDFSystem.stationaryClassLoad_def]

/-- `sys.stationaryTotalLawAt p_t t_s` is always a probability measure on `ℕ`. -/
instance MDFSystem.instIsProbabilityMeasureStationaryTotalLawAt {K : ℕ} (sys : MDFSystem K)
    (p_t t_s : ℝ) : IsProbabilityMeasure (sys.stationaryTotalLawAt p_t t_s) := by
  rw [MDFSystem.stationaryTotalLawAt_def]
  infer_instance

private lemma tendsto_kaufmanRobertsWeight {ι : Type*} [Fintype ι] {α : Type*}
    {l : Filter α} {ρ : α → ι → ℝ} {ρ₀ : ι → ℝ}
    (hρ : ∀ i : ι, Tendsto (fun x ↦ ρ x i) l (𝓝 (ρ₀ i))) (b : ι → ℕ) (j : ℕ) :
    Tendsto (fun x ↦ kaufmanRobertsWeight (ρ x) b j) l (𝓝 (kaufmanRobertsWeight ρ₀ b j)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      simp only [kaufmanRobertsWeight_zero]
      exact tendsto_const_nhds
    | succ m =>
      simp_rw [kaufmanRobertsWeight_succ]
      refine tendsto_const_nhds.mul (tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_)
      refine ((hρ i).mul tendsto_const_nhds).mul ?_
      by_cases hcond : 0 < b i ∧ b i ≤ m + 1
      · simp only [hcond, and_self, ↓reduceIte]
        exact ih (m + 1 - b i) (by omega)
      · simp only [hcond, ↓reduceIte]
        exact tendsto_const_nhds

private lemma tendsto_kaufmanRobertsProb {ι : Type*} [Fintype ι] {α : Type*}
    {l : Filter α} {ρ : α → ι → ℝ} {ρ₀ : ι → ℝ}
    (hρ : ∀ i : ι, Tendsto (fun x ↦ ρ x i) l (𝓝 (ρ₀ i))) (b : ι → ℕ) (j : ℕ) :
    Tendsto (fun x ↦ kaufmanRobertsProb (ρ x) b j) l (𝓝 (kaufmanRobertsProb ρ₀ b j)) := by
  simp_rw [kaufmanRobertsProb_apply]
  have hexp : Tendsto (fun x ↦ Real.exp (-∑ i : ι, ρ x i)) l (𝓝 (Real.exp (-∑ i : ι, ρ₀ i))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_finset_sum_real Finset.univ fun i _ ↦ hρ i).neg)
  exact hexp.mul (tendsto_kaufmanRobertsWeight hρ b j)

/-- **Theorem `\ref{tt1}` (pointwise PMF convergence, `black.tex:472-480`)**: under
`lim_{t_s → 0^+} -ln p(t_s) / t_s = μ > 0`, for every `j : ℕ`, the stationary occupancy PMF
`ℙ(S_{λ, p(t_s), t_s} = j)` converges to `ℙ(S_{EMLM} = j)`. -/
theorem tendsto_stationaryTotalLaw_real_singleton {K : ℕ} (sys : MDFSystem K) {p : ℝ → ℝ}
    {mu : ℝ} (hmu : 0 < mu)
    (hp_mem : ∀ᶠ t_s in nhdsWithin 0 (Set.Ioi 0), 0 < p t_s ∧ p t_s < 1)
    (hp_lim : Tendsto (fun t_s ↦ -Real.log (p t_s) / t_s) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 mu))
    (j : ℕ) :
    Tendsto (fun t_s ↦ (sys.stationaryTotalLawAt (p t_s) t_s).real {j})
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((sys.emlmTotalLaw mu).real {j})) := by
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let ρ : ℝ → Fin K → ℝ :=
    fun t_s k ↦ sys.lam * (sys.N : ℝ) * t_s * sys.a k / (1 - p t_s)
  have hρ_lim : ∀ k : Fin K, Tendsto (fun t_s ↦ ρ t_s k) l (𝓝 (sys.emlmClassLoad mu k)) := by
    intro k
    rw [MDFSystem.emlmClassLoad_def]
    exact tendsto_stationaryClassLoad_of_tendsto_neg_log_div hmu hp_mem hp_lim sys.lam sys.N
      (sys.a k)
  rw [emlmTotalLaw_real_singleton sys hmu j]
  refine (tendsto_kaufmanRobertsProb hρ_lim sys.b j).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp_mem] with t_s (ht_s : 0 < t_s) hp
  have hρ_nonneg : ∀ k : Fin K, 0 ≤ ρ t_s k := by
    intro k
    have h1p : 0 < 1 - p t_s := sub_pos.mpr hp.2
    have := sys.hlam
    have := sys.ha_nonneg k
    dsimp only [ρ]
    positivity
  rw [MDFSystem.stationaryTotalLawAt_def, weightedPoissonSumLaw_def,
    map_sum_pi_poissonMeasure_real_singleton_eq hρ_nonneg sys.hb_pos j, kaufmanRobertsProb_apply]

private lemma tendsto_tsum_indicator_of_hasSum_one {α : Type*} {l : Filter α}
    (P : α → ℕ → ℝ) (P₀ : ℕ → ℝ)
    (hP_nonneg : ∀ x j, 0 ≤ P x j) (hP_sum : ∀ x, HasSum (P x) 1)
    (hP₀_nonneg : ∀ j, 0 ≤ P₀ j) (hP₀_sum : HasSum P₀ 1)
    (hP_lim : ∀ j : ℕ, Tendsto (fun x ↦ P x j) l (𝓝 (P₀ j)))
    (E : Set ℕ) :
    Tendsto (fun x ↦ ∑' j : ℕ, E.indicator (P x) j) l
      (𝓝 (∑' j : ℕ, E.indicator P₀ j)) := by
  let Q : α → ℕ → ℝ := fun x j ↦ E.indicator (P x) j
  let Q₀ : ℕ → ℝ := fun j ↦ E.indicator P₀ j
  have hQ_summable (x : α) : Summable (Q x) :=
    Summable.of_nonneg_of_le
      (fun j ↦ Set.indicator_nonneg (fun i _ ↦ hP_nonneg x i) j)
      (fun j ↦ by by_cases hj : j ∈ E <;> simp [Q, Set.indicator, hj, hP_nonneg x j])
      (hP_sum x).summable
  have hQ₀_summable : Summable Q₀ :=
    Summable.of_nonneg_of_le
      (fun j ↦ Set.indicator_nonneg (fun i _ ↦ hP₀_nonneg i) j)
      (fun j ↦ by by_cases hj : j ∈ E <;> simp [Q₀, Set.indicator, hj, hP₀_nonneg j])
      hP₀_sum.summable
  have htail_bound (x : α) (M : ℕ) :
      |(∑' j : ℕ, Q x j) - ∑ j ∈ Finset.range M, Q x j| ≤
        1 - ∑ j ∈ Finset.range M, P x j := by
    have hsplit := (hQ_summable x).sum_add_tsum_nat_add M
    have hpsplit := (hP_sum x).summable.sum_add_tsum_nat_add M
    rw [(hP_sum x).tsum_eq] at hpsplit
    have hQ_shift_nonneg : 0 ≤ ∑' j : ℕ, Q x (j + M) :=
      tsum_nonneg fun j ↦ Set.indicator_nonneg (fun i _ ↦ hP_nonneg x i) (j + M)
    have hdiff_nonneg : 0 ≤ (∑' j : ℕ, Q x j) - ∑ j ∈ Finset.range M, Q x j := by
      linarith
    rw [abs_of_nonneg hdiff_nonneg]
    have htail_le : (∑' j : ℕ, Q x (j + M)) ≤ ∑' j : ℕ, P x (j + M) :=
      ((hQ_summable x).comp_injective (add_left_injective M)).tsum_le_tsum
        (fun j ↦ by
          by_cases hj : j + M ∈ E <;> simp [Q, Set.indicator, hj, hP_nonneg x (j + M)])
        ((hP_sum x).summable.comp_injective (add_left_injective M))
    linarith
  have htail₀_bound (M : ℕ) :
      |(∑' j : ℕ, Q₀ j) - ∑ j ∈ Finset.range M, Q₀ j| ≤
        1 - ∑ j ∈ Finset.range M, P₀ j := by
    have hsplit := hQ₀_summable.sum_add_tsum_nat_add M
    have hpsplit := hP₀_sum.summable.sum_add_tsum_nat_add M
    rw [hP₀_sum.tsum_eq] at hpsplit
    have hQ₀_shift_nonneg : 0 ≤ ∑' j : ℕ, Q₀ (j + M) :=
      tsum_nonneg fun j ↦ Set.indicator_nonneg (fun i _ ↦ hP₀_nonneg i) (j + M)
    have hdiff_nonneg : 0 ≤ (∑' j : ℕ, Q₀ j) - ∑ j ∈ Finset.range M, Q₀ j := by
      linarith
    rw [abs_of_nonneg hdiff_nonneg]
    have htail_le : (∑' j : ℕ, Q₀ (j + M)) ≤ ∑' j : ℕ, P₀ (j + M) :=
      (hQ₀_summable.comp_injective (add_left_injective M)).tsum_le_tsum
        (fun j ↦ by
          by_cases hj : j + M ∈ E <;> simp [Q₀, Set.indicator, hj, hP₀_nonneg (j + M)])
        (hP₀_sum.summable.comp_injective (add_left_injective M))
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpartial : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, P₀ j) atTop (𝓝 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg hP₀_nonneg 1).mp hP₀_sum
  have htail_lim : Tendsto (fun M : ℕ ↦ 1 - ∑ j ∈ Finset.range M, P₀ j) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hpartial
    rwa [sub_self] at hsub
  obtain ⟨M, hM⟩ :=
    (Metric.tendsto_nhds.mp htail_lim (ε / 4) (by positivity)).exists
  rw [Real.dist_eq, sub_zero] at hM
  have hM_nonneg : 0 ≤ 1 - ∑ j ∈ Finset.range M, P₀ j := by
    have hpsplit := hP₀_sum.summable.sum_add_tsum_nat_add M
    rw [hP₀_sum.tsum_eq] at hpsplit
    have htail_nn : 0 ≤ ∑' j : ℕ, P₀ (j + M) := tsum_nonneg fun j ↦ hP₀_nonneg (j + M)
    linarith
  rw [abs_of_nonneg hM_nonneg] at hM
  have hfin_Q : Tendsto (fun x ↦ ∑ j ∈ Finset.range M, Q x j) l
      (𝓝 (∑ j ∈ Finset.range M, Q₀ j)) := by
    refine tendsto_finset_sum_real (Finset.range M) fun j _ ↦ ?_
    by_cases hj : j ∈ E
    · simp only [Q, Q₀, Set.indicator_of_mem hj]
      exact hP_lim j
    · simp only [Q, Q₀, Set.indicator_of_notMem hj]
      exact tendsto_const_nhds
  have hfin_tail : Tendsto (fun x ↦ 1 - ∑ j ∈ Finset.range M, P x j) l
      (𝓝 (1 - ∑ j ∈ Finset.range M, P₀ j)) :=
    tendsto_const_nhds.sub (tendsto_finset_sum_real (Finset.range M) fun j _ ↦ hP_lim j)
  have hev_Q :
      ∀ᶠ x in l, |(∑ j ∈ Finset.range M, Q x j) - ∑ j ∈ Finset.range M, Q₀ j| < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hfin_Q (ε / 4) (by positivity)] with x hx
    simpa [Real.dist_eq] using hx
  have hev_tail : ∀ᶠ x in l, 1 - ∑ j ∈ Finset.range M, P x j < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hfin_tail (ε / 4) (by positivity)] with x hx
    rw [Real.dist_eq] at hx
    linarith [(abs_lt.mp hx).2]
  filter_upwards [hev_Q, hev_tail] with x hxQ hxtail
  rw [Real.dist_eq]
  have htri :
      |(∑' j : ℕ, Q x j) - ∑' j : ℕ, Q₀ j| ≤
        |(∑' j : ℕ, Q x j) - ∑ j ∈ Finset.range M, Q x j| +
          |(∑ j ∈ Finset.range M, Q x j) - ∑ j ∈ Finset.range M, Q₀ j| +
          |(∑' j : ℕ, Q₀ j) - ∑ j ∈ Finset.range M, Q₀ j| := by
    have h1 := abs_sub_le (∑' j : ℕ, Q x j) (∑ j ∈ Finset.range M, Q x j) (∑' j : ℕ, Q₀ j)
    have h2 := abs_sub_le (∑ j ∈ Finset.range M, Q x j) (∑ j ∈ Finset.range M, Q₀ j)
      (∑' j : ℕ, Q₀ j)
    rw [abs_sub_comm (∑ j ∈ Finset.range M, Q₀ j) (∑' j : ℕ, Q₀ j)] at h2
    linarith
  have h1 := htail_bound x M
  have h2 := htail₀_bound M
  linarith

private lemma hasSum_prob_measure_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun j : ℕ ↦ μ.real {j}) 1 := by
  have h1 : μ.real Set.univ = 1 := by simp [Measure.real_def]
  have heq : (Set.univ.indicator fun j : ℕ ↦ μ.real {j}) = fun j : ℕ ↦ μ.real {j} := by
    ext j; simp
  have hsum_eq : (∑' j : ℕ, μ.real {j}) = 1 := by
    rw [← heq, ← measureReal_set_eq_tsum_indicator μ Set.univ, h1]
  have hsummable : Summable fun j : ℕ ↦ μ.real {j} := by
    have htsum := μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
    have huniv : (Set.univ.indicator fun j : ℕ ↦ μ {j}) = fun j : ℕ ↦ μ {j} := by
      ext j; simp
    rw [huniv, measure_univ] at htsum
    exact ENNReal.summable_toReal (by rw [htsum]; exact ENNReal.one_ne_top)
  exact hsum_eq ▸ hsummable.hasSum

/-- **Theorem `\ref{tt1}` (distributional convergence on arbitrary events, `black.tex:472-480`)**:
under `lim_{t_s → 0^+} -ln p(t_s) / t_s = μ > 0`, for every event `E : Set ℕ`, the stationary
probability `(sys.stationaryTotalLawAt (p t_s) t_s).real E` converges to
`(sys.emlmTotalLaw mu).real E`. -/
theorem tendsto_stationaryTotalLaw_event {K : ℕ} (sys : MDFSystem K) {p : ℝ → ℝ} {mu : ℝ}
    (hmu : 0 < mu) (hp_mem : ∀ᶠ t_s in nhdsWithin 0 (Set.Ioi 0), 0 < p t_s ∧ p t_s < 1)
    (hp_lim : Tendsto (fun t_s ↦ -Real.log (p t_s) / t_s) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 mu))
    (E : Set ℕ) :
    Tendsto (fun t_s ↦ (sys.stationaryTotalLawAt (p t_s) t_s).real E)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((sys.emlmTotalLaw mu).real E)) := by
  have heq1 : (fun t_s ↦ (sys.stationaryTotalLawAt (p t_s) t_s).real E) =
      fun t_s ↦ ∑' j : ℕ, E.indicator (fun n ↦ (sys.stationaryTotalLawAt (p t_s) t_s).real {n}) j :=
    funext fun t_s ↦ measureReal_set_eq_tsum_indicator _ E
  have heq2 : (sys.emlmTotalLaw mu).real E =
      ∑' j : ℕ, E.indicator (fun n ↦ (sys.emlmTotalLaw mu).real {n}) j :=
    measureReal_set_eq_tsum_indicator _ E
  rw [heq1, heq2]
  exact tendsto_tsum_indicator_of_hasSum_one
    (fun t_s j ↦ (sys.stationaryTotalLawAt (p t_s) t_s).real {j})
    (fun j ↦ (sys.emlmTotalLaw mu).real {j})
    (fun _ _ ↦ measureReal_nonneg)
    (fun t_s ↦ hasSum_prob_measure_real_singleton _)
    (fun _ ↦ measureReal_nonneg)
    (hasSum_prob_measure_real_singleton _)
    (tendsto_stationaryTotalLaw_real_singleton sys hmu hp_mem hp_lim)
    E

/-! ### 4. Marginal invariance under time-varying demands (Corollary `\ref{co}`) -/

/-- Single-user discrete demand jump distribution `ν = ∑_{k=1}^K a_k δ_{b_k}` on `ℕ` for an
`MDFSystem K`. -/
def MDFSystem.classJumpLaw {K : ℕ} (sys : MDFSystem K) : Measure ℕ :=
  ∑ k : Fin K, ENNReal.ofReal (sys.a k) • Measure.dirac (sys.b k)

/-- Definitional unfolding of `MDFSystem.classJumpLaw`. -/
theorem MDFSystem.classJumpLaw_def {K : ℕ} (sys : MDFSystem K) :
    sys.classJumpLaw = ∑ k : Fin K, ENNReal.ofReal (sys.a k) • Measure.dirac (sys.b k) := by
  unfold MDFSystem.classJumpLaw
  rfl

/-- `MDFSystem.classJumpLaw` is always a probability measure on `ℕ`. -/
instance MDFSystem.instIsProbabilityMeasureClassJumpLaw {K : ℕ} (sys : MDFSystem K) :
    IsProbabilityMeasure sys.classJumpLaw where
  measure_univ := by
    rw [MDFSystem.classJumpLaw_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
      tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sys.ha_nonneg k), sys.ha_sum, ENNReal.ofReal_one]

/-- **Compound Poisson representation of `sys.emlmTotalLaw mu`**: for `0 < mu`, the weighted
product-Poisson total demand law `sys.emlmTotalLaw mu` coincides with
`TauCeti.Probability.compoundPoissonMeasure (Real.toNNReal (sys.lam * (sys.N : ℝ) / mu))
sys.classJumpLaw`. -/
theorem emlmTotalLaw_eq_compoundPoissonMeasure {K : ℕ} (sys : MDFSystem K) {mu : ℝ}
    (hmu : 0 < mu) :
    sys.emlmTotalLaw mu =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.toNNReal (sys.lam * (sys.N : ℝ) / mu)) sys.classJumpLaw := by
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  apply Measure.ext_of_charFun
  funext t
  rw [MDFSystem.emlmTotalLaw_def, ← weightedPoissonSumLaw_def,
    charFun_map_natCast_weightedPoissonSumLaw, ← Nat.coe_castAddMonoidHom,
    TauCeti.Probability.map_compoundPoissonMeasure _ sys.classJumpLaw
      (Nat.castAddMonoidHom ℝ) measurable_from_top,
    TauCeti.Probability.charFun_compoundPoissonMeasure]
  congr 1
  have hjump_int :
      Integrable (fun n : ℕ ↦ Complex.exp ((t : ℂ) * ((Nat.castAddMonoidHom ℝ) n) * Complex.I))
        (Measure.sum fun k : Fin K ↦ ENNReal.ofReal (sys.a k) • Measure.dirac (sys.b k)) := by
    rw [Measure.sum_fintype, ← MDFSystem.classJumpLaw_def]
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun n ↦ ?_)
    have hmul : (t : ℂ) * ((Nat.castAddMonoidHom ℝ) n) * Complex.I =
        ((t * ((Nat.castAddMonoidHom ℝ) n) : ℝ) : ℂ) * Complex.I := by
      push_cast; rfl
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hjump :
      charFun (sys.classJumpLaw.map (Nat.castAddMonoidHom ℝ)) t =
        ∑ k : Fin K, (sys.a k : ℂ) * Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I) := by
    rw [charFun_apply_real, integral_map measurable_from_top.aemeasurable (by fun_prop),
      MDFSystem.classJumpLaw_def, ← Measure.sum_fintype, integral_sum_measure hjump_int,
      tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, integral_dirac' (hfm := Measurable.of_discrete.stronglyMeasurable),
      ENNReal.toReal_ofReal (sys.ha_nonneg k), Complex.real_smul, Nat.coe_castAddMonoidHom]
    congr 2
    push_cast
    ring
  have hsum_a : ∑ k : Fin K, (sys.a k : ℂ) = 1 := by exact_mod_cast sys.ha_sum
  rw [hjump]
  let r : ℝ≥0 := Real.toNNReal (sys.lam * (sys.N : ℝ) / mu)
  have hr_coe : (r : ℝ) = sys.lam * (sys.N : ℝ) / mu :=
    Real.coe_toNNReal _ (by have := sys.hlam; positivity)
  change ∑ k : Fin K,
      (Real.toNNReal (sys.emlmClassLoad mu k) : ℂ) *
        (Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I) - 1) =
    (r : ℂ) * ((∑ k : Fin K,
      (sys.a k : ℂ) * Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I)) - 1)
  calc ∑ k : Fin K,
        (Real.toNNReal (sys.emlmClassLoad mu k) : ℂ) *
          (Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I) - 1)
    _ = ∑ k : Fin K,
          (r : ℂ) * ((sys.a k : ℂ) * (Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I) - 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_coe : (Real.toNNReal (sys.emlmClassLoad mu k) : ℝ) =
            (r : ℝ) * sys.a k := by
          rw [Real.coe_toNNReal _ (sys.emlmClassLoad_nonneg hmu k), hr_coe,
            MDFSystem.emlmClassLoad_def]
          ring
        have hk_c : (Real.toNNReal (sys.emlmClassLoad mu k) : ℂ) = (r : ℂ) * (sys.a k : ℂ) := by
          exact_mod_cast hk_coe
        rw [hk_c, mul_assoc]
    _ = (r : ℂ) * ∑ k : Fin K,
          (sys.a k : ℂ) * (Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I) - 1) := by
        rw [← Finset.mul_sum]
    _ = (r : ℂ) * ((∑ k : Fin K,
          (sys.a k : ℂ) * Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I)) -
          ∑ k : Fin K, (sys.a k : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (r : ℂ) * ((∑ k : Fin K,
          (sys.a k : ℂ) * Complex.exp ((t * (sys.b k : ℝ) : ℝ) * Complex.I)) - 1) := by
        rw [hsum_a]

private lemma hasLaw_finset_range_sum_convolutionPower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℕ} (hX_meas : ∀ i : ℕ, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) ν P) (m : ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) (ν.convolutionPower m) P := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Measure.convolutionPower_zero]
    refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  | succ m ih =>
    have hstep :
        (fun ω ↦ ∑ i ∈ Finset.range (m + 1), X i ω) =
          (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) + X m := by
      ext ω
      simp [Finset.sum_range_succ]
    rw [hstep, Measure.convolutionPower_succ]
    have htuple := hX_indep.indepFun_finset (Finset.range m) {m}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
      hX_meas
    have hleft_meas : Measurable (fun x : Finset.range m → ℕ ↦ ∑ i : Finset.range m, x i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hright_meas : Measurable (fun y : ({m} : Finset ℕ) → ℕ ↦
        y ⟨m, Finset.mem_singleton_self m⟩) :=
      measurable_pi_apply _
    have hind : IndepFun (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) (X m) P := by
      have hcomp := htuple.comp hleft_meas hright_meas
      convert hcomp using 1
      · ext ω
        exact (Finset.sum_coe_sort (Finset.range m) (fun i ↦ X i ω)).symm
      · ext ω
        rfl
    exact hind.hasLaw_add ih (hX_law m)

/-- **Corollary `\ref{co}` (`black.tex:495-497`)**: when the active user count at time `t` obeys
`A_count ~ Poi(λ N / μ)` independently of the mutually independent single-time user demands
`X_i(t) ~ ∑_{k=1}^K a_k δ_{b_k}`, the aggregate demand `S(t) = ∑_{i < A(t)} X_i(t)` has exact
distribution `sys.emlmTotalLaw mu` and exact tolerance blocking probability
`sys.emlmBlockingProb mu C α`, regardless of how `X_i` is correlated across other times `s ≠ t`. -/
theorem timeVarying_marginal_invariance {K : ℕ} (sys : MDFSystem K) {mu : ℝ} (hmu : 0 < mu)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A_count : Ω → ℕ} (hA_meas : Measurable A_count)
    (hA : HasLaw A_count (poissonMeasure (Real.toNNReal (sys.lam * (sys.N : ℝ) / mu))) P)
    {X : ℕ → Ω → ℕ} (hX_meas : ∀ i : ℕ, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hA_indep : IndepFun A_count (fun ω i ↦ X i ω) P)
    (hX_law : ∀ i : ℕ, HasLaw (X i) sys.classJumpLaw P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range (A_count ω), X i ω) (sys.emlmTotalLaw mu) P ∧
      ∀ C α : ℝ,
        P.real {ω : Ω | C / α < ((∑ i ∈ Finset.range (A_count ω), X i ω : ℕ) : ℝ)} =
          sys.emlmBlockingProb mu C α := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure_iff.mpr inferInstance
  let r : ℝ≥0 := Real.toNNReal (sys.lam * (sys.N : ℝ) / mu)
  let Xseq : Ω → (ℕ → ℕ) := fun ω i ↦ X i ω
  have hXseq_meas : Measurable Xseq := Measurable.of_eval hX_meas
  let μX : Measure (ℕ → ℕ) := P.map Xseq
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hXseq_meas.aemeasurable).mpr inferInstance
  let Φ : ℕ × (ℕ → ℕ) → ℕ := fun p ↦ ∑ i ∈ Finset.range p.1, p.2 i
  have hΦ_meas : Measurable Φ := by
    have heq : Φ = fun p : ℕ × (ℕ → ℕ) ↦ ∑' i : ℕ, if i < p.1 then p.2 i else 0 := by
      ext p
      dsimp only [Φ]
      have hsum : (∑ i ∈ Finset.range p.1, p.2 i) =
          ∑ i ∈ Finset.range p.1, if i < p.1 then p.2 i else 0 :=
        Finset.sum_congr rfl fun i hi ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h).symm
      rw [hsum]
      symm
      refine tsum_eq_sum fun i hi ↦ ?_
      simp [Finset.mem_range.not.mp hi]
    rw [heq]
    refine Measurable.tsum fun i : ℕ ↦ ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd) measurable_const
  have hjoint : P.map (fun ω ↦ (A_count ω, Xseq ω)) = (poissonMeasure r).prod μX := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply (hA_meas.prodMk hXseq_meas) (hs.prod ht)]
    have hpre : (fun ω ↦ (A_count ω, Xseq ω)) ⁻¹' (s ×ˢ t) = A_count ⁻¹' s ∩ Xseq ⁻¹' t := rfl
    rw [hpre, hA_indep.measure_inter_preimage_eq_mul s t hs ht,
      ← Measure.map_apply hA_meas hs, hA.map_eq,
      ← Measure.map_apply hXseq_meas ht]
  have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range (A_count ω), X i ω) :=
    hΦ_meas.comp (hA_meas.prodMk hXseq_meas)
  have hlaw : HasLaw (fun ω ↦ ∑ i ∈ Finset.range (A_count ω), X i ω) (sys.emlmTotalLaw mu) P := by
    refine ⟨hsum_meas.aemeasurable, ?_⟩
    rw [emlmTotalLaw_eq_compoundPoissonMeasure sys hmu]
    ext s hs
    have hcomp : (fun ω ↦ ∑ i ∈ Finset.range (A_count ω), X i ω) =
        Φ ∘ fun ω ↦ (A_count ω, Xseq ω) := rfl
    rw [hcomp, ← Measure.map_map hΦ_meas (hA_meas.prodMk hXseq_meas), hjoint,
      Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs),
      TauCeti.Probability.compoundPoissonMeasure_apply]
    refine lintegral_congr fun m ↦ ?_
    have hpre : Prod.mk m ⁻¹' (Φ ⁻¹' s) =
        (fun x : ℕ → ℕ ↦ ∑ i ∈ Finset.range m, x i) ⁻¹' s := rfl
    have hslice_meas : Measurable (fun x : ℕ → ℕ ↦ ∑ i ∈ Finset.range m, x i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    rw [hpre, ← Measure.map_apply hslice_meas hs, Measure.map_map hslice_meas hXseq_meas]
    exact (hasLaw_finset_range_sum_convolutionPower hX_meas hX_indep hX_law m).map_eq ▸ rfl
  refine ⟨hlaw, fun C α ↦ ?_⟩
  have hpre : {ω : Ω | C / α < ((∑ i ∈ Finset.range (A_count ω), X i ω : ℕ) : ℝ)} =
      (fun ω ↦ ∑ i ∈ Finset.range (A_count ω), X i ω) ⁻¹' {j : ℕ | C / α < (j : ℝ)} := rfl
  rw [hpre, Measure.real_def, ← Measure.map_apply hsum_meas MeasurableSet.of_discrete, hlaw.map_eq,
    ← Measure.real_def, MDFSystem.emlmBlockingProb_def]

/-! ### 5. Blocking probability convergence for `MDF(λ, p, t_s)` (Theorem `\ref{t1}`) -/

/-- **Theorem `\ref{t1}` (`\eqref{bp2}`, `black.tex:501-515`)** (infinite-population Erlang limit):
if `lim_{t_s → 0^+} -ln p(t_s) / t_s = μ > 0`, then the discrepancy between the
`MDF(λ, p(t_s), t_s)` tolerance blocking probability and `sys.emlmBlockingProb mu C α` converges
to `0`. -/
theorem tendsto_blockingProb_emlmBlockingProb {K : ℕ} (sys : MDFSystem K) {p : ℝ → ℝ} {mu : ℝ}
    (hmu : 0 < mu) (hp_mem : ∀ᶠ t_s in nhdsWithin 0 (Set.Ioi 0), 0 < p t_s ∧ p t_s < 1)
    (hp_lim : Tendsto (fun t_s ↦ -Real.log (p t_s) / t_s) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 mu))
    (C α : ℝ) :
    Tendsto
      (fun t_s ↦
        |(sys.stationaryTotalLawAt (p t_s) t_s).real {j : ℕ | C / α < (j : ℝ)} -
          sys.emlmBlockingProb mu C α|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hev := tendsto_stationaryTotalLaw_event sys hmu hp_mem hp_lim {j : ℕ | C / α < (j : ℝ)}
  rw [← MDFSystem.emlmBlockingProb_def] at hev
  exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hev)

/-- Explicit triangle-inequality decomposition of the discrepancy `\eqref{bp2}` against the
finite-capacity truncated EMLM formula `\eqref{gs}` into the discrete-time discretization error
and the finite-population truncation tail. -/
theorem blockingProb_sub_emlmTruncBlockingProb_le {K : ℕ} (sys : MDFSystem K) (p_mdf mu C α : ℝ) :
    |p_mdf - sys.emlmTruncBlockingProb mu C α| ≤
      |p_mdf - sys.emlmBlockingProb mu C α| +
        |sys.emlmBlockingProb mu C α - sys.emlmTruncBlockingProb mu C α| :=
  abs_sub_le p_mdf (sys.emlmBlockingProb mu C α) (sys.emlmTruncBlockingProb mu C α)

end Papers.arxiv_2411_00792
