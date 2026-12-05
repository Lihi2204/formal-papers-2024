module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v1),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.StrongLaw

/-!
# Disorder Law, Empirical Weights, and Strong Laws for Random Resampling Rates

This module formalizes the random resampling environment of *The Moran model with random
resampling rates* (`arXiv:2402.01333v1`) under standard Lean axioms, constructing:

1. The countable-support resampling distribution `rateLaw` (`rateLawFiniteMeasure`) and the
   canonical i.i.d. disorder law `disorderLaw`.
2. Empirical counts `empCount`, empirical weights `empWeight` (`empWeightLp`, `rateWeightLp`),
   active support `activeSupport`, and the empirical rate distribution `empRateMeasure`.
3. The disorder functionals `minRate`, `maxRate`, `sumRate`, `sumInvSqRate`, `assumptionRatio`,
   the main rate hypothesis `AssumptionOne` and its finite-support verification, together with
   its almost-sure consequences `(N : ℝ) * minRate r N R → ∞`, `sumRate r N R / (N : ℝ) → 0`,
   and `sumRate r N R / ((N : ℝ) * minRate r N R) → 0`.
4. Limiting and empirical diffusion constants (`invDiffusionConst`, `diffusionConst`,
   `empInvDiffusionConst`, `empDiffusionConst`), almost-sure strong laws in `ℝ`, `ℓ¹(ℕ)`,
   `ℓ²(ℕ)`, and `r⁻¹`-weighted `ℓ¹(ℕ)`, and the discrete finite-measure constructor
   `subprobFromWeights` with its bounded-continuous Lipschitz integral bound.

## Main declarations

* `Papers.arxiv_2402_01333.rateLaw`, `Papers.arxiv_2402_01333.rateLawFiniteMeasure`,
  `Papers.arxiv_2402_01333.disorderLaw`: countable-support rate law and i.i.d. disorder law.
* `Papers.arxiv_2402_01333.empCount`, `Papers.arxiv_2402_01333.empWeight`,
  `Papers.arxiv_2402_01333.activeSupport`, `Papers.arxiv_2402_01333.empRateMeasure`:
  empirical counts, weights, active support, and empirical rate distribution.
* `Papers.arxiv_2402_01333.minRate`, `Papers.arxiv_2402_01333.maxRate`,
  `Papers.arxiv_2402_01333.sumRate`, `Papers.arxiv_2402_01333.sumInvSqRate`,
  `Papers.arxiv_2402_01333.assumptionRatio`, `Papers.arxiv_2402_01333.AssumptionOne`,
  `Papers.arxiv_2402_01333.assumptionOne_of_finite_support`,
  `Papers.arxiv_2402_01333.ae_tendsto_atTop_mul_minRate`,
  `Papers.arxiv_2402_01333.ae_tendsto_sumRate_div_nat`: disorder functionals and asymptotics.
* `Papers.arxiv_2402_01333.invDiffusionConst`, `Papers.arxiv_2402_01333.diffusionConst`,
  `Papers.arxiv_2402_01333.empInvDiffusionConst`, `Papers.arxiv_2402_01333.empDiffusionConst`,
  `Papers.arxiv_2402_01333.ae_tendsto_empDiffusionConst`,
  `Papers.arxiv_2402_01333.ae_tendsto_l1_empWeight`,
  `Papers.arxiv_2402_01333.ae_tendsto_l2_empWeight`,
  `Papers.arxiv_2402_01333.ae_tendsto_l1_empWeight_div_rate`,
  `Papers.arxiv_2402_01333.lp2_norm_sq`,
  `Papers.arxiv_2402_01333.lp2_norm_eq_sqrt`: diffusion constants, `ℓ²` norms, and SLLNs.
* `Papers.arxiv_2402_01333.subprobFromWeights`,
  `Papers.arxiv_2402_01333.subprobFromWeights_smul_rateLaw`,
  `Papers.arxiv_2402_01333.abs_integral_subprobFromWeights_sub_le`: discrete finite measures.

## Source correspondence

`main.tex`, Sections 1.3, 2.3, 3.1, and 3.5:
* `\label{ass}` (with distinct-atoms representation `Function.Injective r`): `AssumptionOne`,
  `assumptionOne_def`, `assumptionOne_iff`, `assumptionOne_of_finite_support`.
* `\label{NRdef}`: `empCount`, `activeSupport`, `mem_activeSupport_iff`, `card_activeSupport_le`.
* `\label{eq:key}` (eq. `(1.7)`), `\label{MNSigNdef}` (eq. `(3.19)`), Eq. `(3.44)`: `minRate`,
  `maxRate`, `sumRate`, `sumInvSqRate`, `assumptionRatio`, `ae_tendsto_atTop_mul_minRate`,
  `ae_tendsto_sumRate_div_nat`.
* `\label{nNkdef}`: `empWeight`, `empRateMeasure`, `empRateMeasure_eq_sum_activeSupport`.
* `\label{100}`: `invDiffusionConst`, `diffusionConst`, `empInvDiffusionConst`,
  `empDiffusionConst`, `ae_tendsto_empDiffusionConst`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Countable-support resampling distribution and i.i.d. disorder space -/

section DisorderLaw

/-- Discrete probability distribution `P = ∑_k μ_k δ_{r_k}` pushing `μ : PMF ℕ` along `r`. -/
def rateLaw (μ : PMF ℕ) (r : ℕ → ℝ) : Measure ℝ := μ.toMeasure.map r

/-- Definitional expansion of `rateLaw`. -/
theorem rateLaw_def (μ : PMF ℕ) (r : ℕ → ℝ) : rateLaw μ r = μ.toMeasure.map r := by rfl

instance isProbabilityMeasure_rateLaw (μ : PMF ℕ) (r : ℕ → ℝ) :
    IsProbabilityMeasure (rateLaw μ r) := by
  rw [rateLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := r)).aemeasurable).mpr inferInstance

/-- The resampling distribution `rateLaw μ r` packaged as a `FiniteMeasure ℝ`. -/
def rateLawFiniteMeasure (μ : PMF ℕ) (r : ℕ → ℝ) : FiniteMeasure ℝ := ⟨rateLaw μ r, inferInstance⟩

/-- Definitional expansion of `rateLawFiniteMeasure` on `Measure ℝ`. -/
theorem rateLawFiniteMeasure_def (μ : PMF ℕ) (r : ℕ → ℝ) :
    (rateLawFiniteMeasure μ r : Measure ℝ) = rateLaw μ r := by rfl

/-- Coercion of `rateLawFiniteMeasure μ r` to `Measure ℝ` is `rateLaw μ r`. -/
@[simp, grind =]
theorem toMeasure_rateLawFiniteMeasure (μ : PMF ℕ) (r : ℕ → ℝ) :
    (rateLawFiniteMeasure μ r : Measure ℝ) = rateLaw μ r := by rfl

/-- When every `r k` is strictly positive, `rateLaw μ r` gives full mass to `(0, ∞)`. -/
theorem rateLaw_apply_Ioi_zero (μ : PMF ℕ) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    rateLaw μ r (Ioi 0) = 1 := by
  rw [rateLaw_def, Measure.map_apply (Measurable.of_discrete (f := r)) measurableSet_Ioi]
  have hpre : r ⁻¹' Ioi 0 = univ := by ext k; simp [hr k]
  rw [hpre, measure_univ]

/-- `rateLaw μ r`-almost every `x` lies in `Set.range r`. -/
theorem ae_mem_range_rateLaw (μ : PMF ℕ) (r : ℕ → ℝ) :
    ∀ᵐ x ∂rateLaw μ r, x ∈ Set.range r := by
  rw [rateLaw_def]
  exact (ae_map_iff (Measurable.of_discrete (f := r)).aemeasurable
    (Set.countable_range r).measurableSet).mpr (Filter.Eventually.of_forall fun k ↦ ⟨k, rfl⟩)

/-- Integration against `rateLaw μ r` reduces to a countable sum weighted by `(μ k).toReal`. -/
theorem integral_rateLaw (μ : PMF ℕ) (r : ℕ → ℝ) {f : ℝ → ℝ} (hf : Integrable f (rateLaw μ r)) :
    ∫ x, f x ∂rateLaw μ r = ∑' k, (μ k).toReal * f (r k) := by
  rw [rateLaw_def] at hf ⊢
  rw [integral_map (Measurable.of_discrete (f := r)).aemeasurable hf.aestronglyMeasurable]
  have hcomp : Integrable (f ∘ r) μ.toMeasure :=
    (integrable_map_measure hf.aestronglyMeasurable
      (Measurable.of_discrete (f := r)).aemeasurable).mp hf
  simpa only [Function.comp_apply, smul_eq_mul] using PMF.integral_eq_tsum μ (f ∘ r) hcomp

/-- `f` is integrable against `rateLaw μ r` if `k ↦ (μ k).toReal * |f (r k)|` is summable. -/
theorem integrable_rateLaw_of_summable (μ : PMF ℕ) (r : ℕ → ℝ) {f : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable f (rateLaw μ r))
    (hsum : Summable fun k ↦ (μ k).toReal * |f (r k)|) :
    Integrable f (rateLaw μ r) := by
  rw [rateLaw_def] at hmeas ⊢
  refine (integrable_map_measure hmeas (Measurable.of_discrete (f := r)).aemeasurable).mpr
    ⟨(Measurable.of_discrete (f := f ∘ r)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Function.comp_apply]
  have hterm (k : ℕ) : ‖f (r k)‖ₑ * μ k = ENNReal.ofReal ((μ k).toReal * |f (r k)|) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top k),
      mul_comm, Real.eNorm_eq_ofReal_abs]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    hsum]
  exact ENNReal.ofReal_lt_top

/-- Canonical i.i.d. disorder law `P^{⊗ℕ}` on `ℕ → ℝ`. -/
def disorderLaw (μ : PMF ℕ) (r : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ rateLaw μ r

/-- Definitional expansion of `disorderLaw`. -/
theorem disorderLaw_def (μ : PMF ℕ) (r : ℕ → ℝ) :
    disorderLaw μ r = Measure.infinitePi fun _ : ℕ ↦ rateLaw μ r := by rfl

instance isProbabilityMeasure_disorderLaw (μ : PMF ℕ) (r : ℕ → ℝ) :
    IsProbabilityMeasure (disorderLaw μ r) := by rw [disorderLaw_def]; infer_instance

/-- Under `disorderLaw μ r`, almost every `R : ℕ → ℝ` takes all values in `Set.range r`. -/
theorem ae_mem_range_disorderLaw (μ : PMF ℕ) (r : ℕ → ℝ) :
    ∀ᵐ R ∂disorderLaw μ r, ∀ i : ℕ, R i ∈ Set.range r := by
  rw [ae_all_iff]; intro i
  have hmp : MeasurePreserving (fun R : ℕ → ℝ ↦ R i) (disorderLaw μ r) (rateLaw μ r) := by
    rw [disorderLaw_def]; exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rateLaw μ r) i
  exact hmp.quasiMeasurePreserving.ae (ae_mem_range_rateLaw μ r)

/-- Under `disorderLaw μ r` with `∀ k, 0 < r k`, almost every rate sequence is coordinatewise
strictly positive. -/
theorem ae_pos_disorderLaw (μ : PMF ℕ) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    ∀ᵐ R ∂disorderLaw μ r, ∀ i : ℕ, 0 < R i := by
  filter_upwards [ae_mem_range_disorderLaw μ r] with R hR i
  obtain ⟨k, hk⟩ := hR i; exact hk ▸ hr k

end DisorderLaw

/-! ### 2. Empirical counts, weights, active support, and empirical rate measure -/

section EmpiricalDisorder

/-- Empirical count `n̂^N_k = ∑_{i < N} 1_{R_i = r_k}` of individuals with resampling rate `r k`. -/
def empCount (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) : ℕ := by
  classical exact ((Finset.range N).filter fun i ↦ R i = r k).card

/-- Definitional expansion of `empCount`. -/
theorem empCount_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) :
    empCount r N R k = (by classical exact ((Finset.range N).filter fun i ↦ R i = r k).card) := by
  rfl

/-- Empirical weight `n^N_k = n̂^N_k / N` of individuals with resampling rate `r k`. -/
def empWeight (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) : ℝ := (empCount r N R k : ℝ) / (N : ℝ)

/-- Definitional expansion of `empWeight`. -/
theorem empWeight_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) :
    empWeight r N R k = (empCount r N R k : ℝ) / (N : ℝ) := by rfl

/-- At `N = 0`, every empirical weight vanishes. -/
@[simp]
theorem empWeight_zero (r : ℕ → ℝ) (R : ℕ → ℝ) (k : ℕ) : empWeight r 0 R k = 0 := by
  simp [empWeight_def]

/-- Empirical weights are nonnegative. -/
theorem empWeight_nonneg (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) : 0 ≤ empWeight r N R k := by
  rw [empWeight_def]; positivity

/-- Active index set `N_R = {k ∈ ℕ | ∃ i < N, R i = r k}` realized among the first `N` rates. -/
def activeSupport (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : Finset ℕ := by
  classical
  exact ((Finset.range N).filter fun i ↦ R i ∈ Set.range r).image fun i ↦
    if h : R i ∈ Set.range r then h.choose else 0

/-- Definitional expansion of `activeSupport`. -/
theorem activeSupport_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    activeSupport r N R =
      (by classical
        exact ((Finset.range N).filter fun i ↦ R i ∈ Set.range r).image fun i ↦
          if h : R i ∈ Set.range r then h.choose else 0) := by rfl

/-- At `N = 0`, the active support is empty. -/
@[simp]
theorem activeSupport_zero (r : ℕ → ℝ) (R : ℕ → ℝ) : activeSupport r 0 R = ∅ := by
  simp [activeSupport_def]

/-- Monotonicity of `activeSupport` in `N`. -/
theorem activeSupport_mono (r : ℕ → ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (R : ℕ → ℝ) :
    activeSupport r N₁ R ⊆ activeSupport r N₂ R := by
  classical
  rw [activeSupport_def, activeSupport_def]
  exact Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono hN))

/-- When `r` is injective, `k ∈ activeSupport r N R` iff `0 < empCount r N R k`. -/
@[simp, grind =]
theorem mem_activeSupport_iff {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (k : ℕ) :
    k ∈ activeSupport r N R ↔ 0 < empCount r N R k := by
  classical
  rw [activeSupport_def, empCount_def, Finset.card_pos, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, Finset.mem_filter.mpr ⟨hi.1, by rw [dite_eq_left hi.2]; exact hi.2.choose_spec.symm⟩⟩
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter] at hi
    have hmem : R i ∈ Set.range r := ⟨k, hi.2.symm⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi.1, hmem⟩,
      by rw [dite_eq_left hmem]; exact hr_inj (hmem.choose_spec.trans hi.2)⟩

/-- If `i < N` and `R i = r k` with `r` injective, then `k ∈ activeSupport r N R`. -/
theorem mem_activeSupport_of_eq {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N i k : ℕ} (hi : i < N) {R : ℕ → ℝ} (hRi : R i = r k) :
    k ∈ activeSupport r N R := by
  classical
  rw [mem_activeSupport_iff hr_inj, empCount_def, Finset.card_pos]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hRi⟩⟩

/-- On `activeSupport r N R` (with `r` injective), `0 < empWeight r N R k`. -/
theorem empWeight_pos_of_mem_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} {k : ℕ} (hk : k ∈ activeSupport r N R) :
    0 < empWeight r N R k := by
  have hcnt : 0 < empCount r N R k := (mem_activeSupport_iff hr_inj N R k).mp hk
  have hN : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp at hk
  rw [empWeight_def]
  exact div_pos (Nat.cast_pos.mpr hcnt) (Nat.cast_pos.mpr hN)

/-- For `k ∉ activeSupport r N R`, `empCount r N R k = 0` when `r` is injective. -/
theorem empCount_eq_zero_of_not_mem_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} {k : ℕ} (hk : k ∉ activeSupport r N R) :
    empCount r N R k = 0 := by rw [mem_activeSupport_iff hr_inj] at hk; omega

/-- For `k ∉ activeSupport r N R`, `empWeight r N R k = 0` when `r` is injective. -/
theorem empWeight_eq_zero_of_not_mem_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} {k : ℕ} (hk : k ∉ activeSupport r N R) :
    empWeight r N R k = 0 := by
  rw [empWeight_def, empCount_eq_zero_of_not_mem_activeSupport hr_inj hk, Nat.cast_zero, zero_div]

/-- The active support has cardinality at most `N`. -/
theorem card_activeSupport_le (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    (activeSupport r N R).card ≤ N := by
  classical
  rw [activeSupport_def]
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp)

/-- For `N ≥ 1` and `∀ i < N, R i ∈ Set.range r`, the active support is nonempty. -/
theorem activeSupport_nonempty {r : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) : (activeSupport r N R).Nonempty := by
  classical
  rw [activeSupport_def]
  exact Finset.Nonempty.image ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, hR 0 hN⟩⟩ _

private lemma range_eq_biUnion_filter_rate {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    Finset.range N = (activeSupport r N R).biUnion fun k ↦
      (Finset.range N).filter fun i ↦ R i = r k := by
  classical
  ext i
  simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨fun hi ↦ ?_, fun ⟨_, _, hi, _⟩ ↦ hi⟩
  obtain ⟨k, hk⟩ := hR i hi
  exact ⟨k, mem_activeSupport_of_eq hr_inj hi hk.symm, hi, hk.symm⟩

private lemma pairwiseDisjoint_filter_rate {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) :
    Set.PairwiseDisjoint (activeSupport r N R : Set ℕ)
      (fun k ↦ (Finset.range N).filter fun i ↦ R i = r k) := by
  classical
  intro k₁ _ k₂ _ hne; change Disjoint _ _
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rw [Finset.mem_filter] at hi₁ hi₂
  exact hne (hr_inj (hi₁.2.symm.trans hi₂.2))

/-- When `∀ i < N, R i ∈ Set.range r` and `r` is injective, active `empCount`s sum to `N`. -/
theorem sum_empCount_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    ∑ k ∈ activeSupport r N R, empCount r N R k = N := by
  classical
  simp_rw [empCount_def]
  rw [← Finset.card_biUnion (pairwiseDisjoint_filter_rate hr_inj N R),
    ← range_eq_biUnion_filter_rate hr_inj hR, Finset.card_range]

/-- For `N ≥ 1`, `∀ i < N, R i ∈ Set.range r`, and injective `r`, active `empWeight`s sum to `1`.
-/
theorem sum_empWeight_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    ∑ k ∈ activeSupport r N R, empWeight r N R k = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [empWeight_def, ← Finset.sum_div]
  rw [← Nat.cast_sum, sum_empCount_activeSupport hr_inj hR, div_self hN0]

/-- Summing `empWeight r N R k * g (r k)` over `activeSupport` equals the `[N]` sample average. -/
theorem sum_empWeight_mul_eq_avg {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (g : ℝ → ℝ) :
    ∑ k ∈ activeSupport r N R, empWeight r N R k * g (r k) =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (R i) := by
  classical
  have hsum_count : ∑ k ∈ activeSupport r N R, (empCount r N R k : ℝ) * g (r k) =
      ∑ i ∈ Finset.range N, g (R i) := by
    have hfiber (k : ℕ) : (empCount r N R k : ℝ) * g (r k) =
        ∑ i ∈ (Finset.range N).filter (fun i ↦ R i = r k), g (R i) := by
      rw [empCount_def]
      calc (((Finset.range N).filter fun i ↦ R i = r k).card : ℝ) * g (r k)
          = ∑ _i ∈ (Finset.range N).filter (fun i ↦ R i = r k), g (r k) := by simp
        _ = ∑ i ∈ (Finset.range N).filter (fun i ↦ R i = r k), g (R i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    simp_rw [hfiber]
    rw [← Finset.sum_biUnion (pairwiseDisjoint_filter_rate hr_inj N R),
      ← range_eq_biUnion_filter_rate hr_inj hR]
  simp_rw [empWeight_def, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum, hsum_count]

/-- Every empirical weight is at most `1`. -/
theorem empWeight_le_one (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) : empWeight r N R k ≤ 1 := by
  classical
  rw [empWeight_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN), empCount_def]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- Empirical distribution of the first `N` resampling rates, `ℰ^N = N⁻¹ ∑_{i < N} δ_{R_i}`. -/
def empRateMeasure (N : ℕ) (R : ℕ → ℝ) : Measure ℝ :=
  (N : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range N, Measure.dirac (R i)

/-- Definitional expansion of `empRateMeasure`. -/
theorem empRateMeasure_def (N : ℕ) (R : ℕ → ℝ) :
    empRateMeasure N R = (N : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range N, Measure.dirac (R i) := by rfl

/-- For `N ≥ 1`, `empRateMeasure N R` is a probability measure. -/
theorem isProbabilityMeasure_empRateMeasure {N : ℕ} (hN : 1 ≤ N) (R : ℕ → ℝ) :
    IsProbabilityMeasure (empRateMeasure N R) := by
  refine ⟨?_⟩
  simp only [empRateMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum,
    Finset.sum_apply, Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)

/-- Representation of `empRateMeasure N R` over `activeSupport r N R`. -/
theorem empRateMeasure_eq_sum_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    empRateMeasure N R =
      ∑ k ∈ activeSupport r N R, ENNReal.ofReal (empWeight r N R k) • Measure.dirac (r k) := by
  classical
  ext s hs
  simp only [empRateMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum,
    Finset.sum_apply, Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply]
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hfiber (k : ℕ) : ENNReal.ofReal (empWeight r N R k) * (if r k ∈ s then 1 else 0) =
        (N : ℝ≥0∞)⁻¹ * ∑ i ∈ (Finset.range N).filter (fun i ↦ R i = r k),
          if R i ∈ s then (1 : ℝ≥0∞) else 0 := by
      rw [empWeight_def, ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm _ (N : ℝ≥0∞)⁻¹, mul_assoc]
      congr 1; rw [empCount_def]
      calc (((Finset.range N).filter fun i ↦ R i = r k).card : ℝ≥0∞) * (if r k ∈ s then 1 else 0)
          = ∑ _i ∈ (Finset.range N).filter (fun i ↦ R i = r k), if r k ∈ s then 1 else 0 := by simp
        _ = ∑ i ∈ (Finset.range N).filter (fun i ↦ R i = r k), if R i ∈ s then 1 else 0 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    simp_rw [hfiber, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_biUnion (pairwiseDisjoint_filter_rate hr_inj N R),
      ← range_eq_biUnion_filter_rate hr_inj hR]

end EmpiricalDisorder

/-! ### 3. Key disorder functionals and the main rate assumption -/

section DisorderFunctionals

/-- Minimum active resampling rate `M^-_N = min_{k ∈ N_R} r_k` (or `0` if `N_R` is empty). -/
def minRate (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : ℝ :=
  if h : (activeSupport r N R).Nonempty then (activeSupport r N R).inf' h r else 0

/-- Definitional expansion of `minRate`. -/
theorem minRate_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    minRate r N R =
      if h : (activeSupport r N R).Nonempty then (activeSupport r N R).inf' h r else 0 := by rfl

/-- Every active rate is bounded below by `minRate r N R`. -/
theorem minRate_le {r : ℕ → ℝ} {N : ℕ} {R : ℕ → ℝ} {k : ℕ} (hk : k ∈ activeSupport r N R) :
    minRate r N R ≤ r k := by
  have hne : (activeSupport r N R).Nonempty := ⟨k, hk⟩
  rw [minRate_def, dite_eq_left hne]; exact Finset.inf'_le r hk

/-- When `i < N` and `R i ∈ Set.range r`, `minRate r N R ≤ R i`. -/
theorem minRate_le_apply {r : ℕ → ℝ} {N i : ℕ} (hi : i < N) {R : ℕ → ℝ}
    (hRi : R i ∈ Set.range r) : minRate r N R ≤ R i := by
  classical
  have hk : hRi.choose ∈ activeSupport r N R := by
    rw [activeSupport_def, Finset.mem_image]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hRi⟩, by rw [dite_eq_left hRi]⟩
  exact (minRate_le hk).trans_eq hRi.choose_spec

/-- On `[N]` (`N ≥ 1`) with `∀ i < N, R i ∈ Set.range r`, `minRate` equals `min_{i < N} R_i`. -/
theorem minRate_eq_inf_range {r : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) :
    minRate r N R = (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega)) R := by
  classical
  have hne := activeSupport_nonempty hN hR
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    exact fun i hi ↦ minRate_le_apply (Finset.mem_range.mp hi) (hR i (Finset.mem_range.mp hi))
  · rw [minRate_def, dite_eq_left hne, Finset.le_inf'_iff]
    intro k hk; rw [activeSupport_def, Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk; rw [Finset.mem_filter] at hi
    rw [dite_eq_left hi.2, hi.2.choose_spec]; exact Finset.inf'_le R hi.1

/-- Antitonicity of `minRate` in `N` for `1 ≤ N₁ ≤ N₂`. -/
theorem minRate_anti {r : ℕ → ℝ} {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) {R : ℕ → ℝ}
    (hR : ∀ i < N₁, R i ∈ Set.range r) : minRate r N₂ R ≤ minRate r N₁ R := by
  have hne₁ := activeSupport_nonempty hN₁ hR
  have hsub := activeSupport_mono r hN R
  rw [minRate_def, minRate_def, dite_eq_left hne₁, dite_eq_left (hne₁.mono hsub),
    Finset.le_inf'_iff]
  exact fun _ hk ↦ Finset.inf'_le r (hsub hk)

/-- For `N ≥ 1`, positive `r`, and `∀ i < N, R i ∈ Set.range r`, `0 < minRate r N R`. -/
theorem minRate_pos {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) {N : ℕ} (hN : 1 ≤ N)
    {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) : 0 < minRate r N R := by
  have hne := activeSupport_nonempty hN hR
  rw [minRate_def, dite_eq_left hne, Finset.lt_inf'_iff]; exact fun k _ ↦ hr_pos k

/-- Maximum active resampling rate `max_{k ∈ N_R} r_k` (or `0` if `N_R` is empty). -/
def maxRate (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : ℝ :=
  if h : (activeSupport r N R).Nonempty then (activeSupport r N R).sup' h r else 0

/-- Definitional expansion of `maxRate`. -/
theorem maxRate_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    maxRate r N R =
      if h : (activeSupport r N R).Nonempty then (activeSupport r N R).sup' h r else 0 := by rfl

/-- Every active rate is bounded above by `maxRate r N R`. -/
theorem le_maxRate {r : ℕ → ℝ} {N : ℕ} {R : ℕ → ℝ} {k : ℕ} (hk : k ∈ activeSupport r N R) :
    r k ≤ maxRate r N R := by
  have hne : (activeSupport r N R).Nonempty := ⟨k, hk⟩
  rw [maxRate_def, dite_eq_left hne]; exact Finset.le_sup' r hk

/-- When `i < N` and `R i ∈ Set.range r`, `R i ≤ maxRate r N R`. -/
theorem apply_le_maxRate {r : ℕ → ℝ} {N i : ℕ} (hi : i < N) {R : ℕ → ℝ}
    (hRi : R i ∈ Set.range r) : R i ≤ maxRate r N R := by
  classical
  have hk : hRi.choose ∈ activeSupport r N R := by
    rw [activeSupport_def, Finset.mem_image]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hRi⟩, by rw [dite_eq_left hRi]⟩
  exact hRi.choose_spec.symm.trans_le (le_maxRate hk)

/-- On `[N]` (`N ≥ 1`) with `∀ i < N, R i ∈ Set.range r`, `maxRate` equals `max_{i < N} R_i`. -/
theorem maxRate_eq_sup_range {r : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) :
    maxRate r N R = (Finset.range N).sup' (Finset.nonempty_range_iff.mpr (by omega)) R := by
  classical
  have hne := activeSupport_nonempty hN hR
  apply le_antisymm
  · rw [maxRate_def, dite_eq_left hne, Finset.sup'_le_iff]
    intro k hk; rw [activeSupport_def, Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk; rw [Finset.mem_filter] at hi
    rw [dite_eq_left hi.2, hi.2.choose_spec]; exact Finset.le_sup' R hi.1
  · rw [Finset.sup'_le_iff]
    exact fun i hi ↦ apply_le_maxRate (Finset.mem_range.mp hi) (hR i (Finset.mem_range.mp hi))

/-- Sum of active resampling rates `Σ_N = ∑_{k ∈ N_R} r_k`. -/
def sumRate (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : ℝ := ∑ k ∈ activeSupport r N R, r k

/-- Definitional expansion of `sumRate`. -/
theorem sumRate_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    sumRate r N R = ∑ k ∈ activeSupport r N R, r k := by rfl

/-- Nonnegativity of `sumRate` when `∀ k, 0 ≤ r k`. -/
theorem sumRate_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (N : ℕ) (R : ℕ → ℝ) :
    0 ≤ sumRate r N R := Finset.sum_nonneg fun k _ ↦ hr k

/-- Monotonicity of `sumRate` in `N` when `∀ k, 0 ≤ r k`. -/
theorem sumRate_mono {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (R : ℕ → ℝ) :
    sumRate r N₁ R ≤ sumRate r N₂ R :=
  Finset.sum_le_sum_of_subset_of_nonneg (activeSupport_mono r hN R) fun k _ _ ↦ hr k

/-- For nonnegative rates, `minRate r N R ≤ sumRate r N R`. -/
theorem minRate_le_sumRate {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (N : ℕ) (R : ℕ → ℝ) :
    minRate r N R ≤ sumRate r N R := by
  by_cases hne : (activeSupport r N R).Nonempty
  · obtain ⟨k, hk⟩ := hne
    exact (minRate_le hk).trans (Finset.single_le_sum (fun j _ ↦ hr j) hk)
  · rw [minRate_def, dite_eq_right hne]; exact sumRate_nonneg hr N R

/-- Sum of inverse squared active rates `M_N^{(-2)} = ∑_{k ∈ N_R} r_k^{-2}`. -/
def sumInvSqRate (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : ℝ := ∑ k ∈ activeSupport r N R, (r k)⁻¹ ^ 2

/-- Definitional expansion of `sumInvSqRate`. -/
theorem sumInvSqRate_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    sumInvSqRate r N R = ∑ k ∈ activeSupport r N R, (r k)⁻¹ ^ 2 := by rfl

/-- Nonnegativity of `sumInvSqRate`. -/
theorem sumInvSqRate_nonneg (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : 0 ≤ sumInvSqRate r N R :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg (r k)⁻¹

/-- Monotonicity of `sumInvSqRate` in `N`. -/
theorem sumInvSqRate_mono (r : ℕ → ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (R : ℕ → ℝ) :
    sumInvSqRate r N₁ R ≤ sumInvSqRate r N₂ R :=
  Finset.sum_le_sum_of_subset_of_nonneg (activeSupport_mono r hN R) fun k _ _ ↦ sq_nonneg (r k)⁻¹

/-- The disorder ratio `(Σ_N * M_N^{(-2)}) / (N * M^-_N)` controlling contraction and alignment. -/
def assumptionRatio (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : ℝ :=
  (sumRate r N R * sumInvSqRate r N R) / ((N : ℝ) * minRate r N R)

/-- Definitional expansion of `assumptionRatio`. -/
theorem assumptionRatio_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    assumptionRatio r N R =
      (sumRate r N R * sumInvSqRate r N R) / ((N : ℝ) * minRate r N R) := by rfl

/-- The main disorder hypothesis for `(μ, r)`: strictly positive distinct rates, finite inverse
first moment `∑_k μ_k r_k^{-1} < ∞`, and almost-sure vanishing of `assumptionRatio r N R`. -/
def AssumptionOne (μ : PMF ℕ) (r : ℕ → ℝ) : Prop :=
  (∀ k, 0 < r k) ∧ Function.Injective r ∧ Summable (fun k ↦ (μ k).toReal * (r k)⁻¹) ∧
  ∀ᵐ R ∂disorderLaw μ r, Tendsto (fun N ↦ assumptionRatio r N R) atTop (𝓝 0)

/-- Definitional expansion of `AssumptionOne`. -/
theorem assumptionOne_def (μ : PMF ℕ) (r : ℕ → ℝ) :
    AssumptionOne μ r ↔
      (∀ k, 0 < r k) ∧ Function.Injective r ∧ Summable (fun k ↦ (μ k).toReal * (r k)⁻¹) ∧
      ∀ᵐ R ∂disorderLaw μ r, Tendsto (fun N ↦ assumptionRatio r N R) atTop (𝓝 0) := by rfl

/-- Unfolding characterization of `AssumptionOne`. -/
@[simp, grind =]
theorem assumptionOne_iff {μ : PMF ℕ} {r : ℕ → ℝ} :
    AssumptionOne μ r ↔
      (∀ k, 0 < r k) ∧ Function.Injective r ∧ Summable (fun k ↦ (μ k).toReal * (r k)⁻¹) ∧
      ∀ᵐ R ∂disorderLaw μ r, Tendsto (fun N ↦ assumptionRatio r N R) atTop (𝓝 0) := by rfl

/-- Any finitely supported probability distribution on `(0, ∞)` with distinct atoms satisfies
`AssumptionOne`. -/
theorem assumptionOne_of_finite_support {μ : PMF ℕ} {r : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    (hfin : {k : ℕ | μ k ≠ 0}.Finite) : AssumptionOne μ r := by
  classical
  refine ⟨hr_pos, hr_inj, summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ ?_, ?_⟩
  · have hμ0 : μ k = 0 := by by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
    simp [hμ0]
  · set S : Finset ℕ := hfin.toFinset
    have hS_ne : S.Nonempty :=
      let ⟨k, hk⟩ := μ.support_nonempty; ⟨k, hfin.mem_toFinset.mpr hk⟩
    have hae_supp : ∀ᵐ R ∂disorderLaw μ r, ∀ i : ℕ, R i ∈ r '' (S : Set ℕ) := by
      rw [ae_all_iff]; intro i
      have hmp : MeasurePreserving (fun R : ℕ → ℝ ↦ R i) (disorderLaw μ r) (rateLaw μ r) := by
        rw [disorderLaw_def]; exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rateLaw μ r) i
      have hmeas : MeasurableSet (r '' (S : Set ℕ)) := (S.finite_toSet.image r).measurableSet
      refine hmp.quasiMeasurePreserving.ae ?_
      rw [rateLaw_def]
      refine (ae_map_iff (Measurable.of_discrete (f := r)).aemeasurable hmeas).mpr ?_
      rw [ae_iff]
      refine measure_mono_null (s := {k : ℕ | ¬ r k ∈ r '' (S : Set ℕ)}) (t := {k : ℕ | μ k = 0})
        (fun k hk ↦ by by_contra hne; exact hk ⟨k, hfin.mem_toFinset.mpr hne, rfl⟩) ?_
      rw [PMF.toMeasure_apply_eq_zero_iff μ MeasurableSet.of_discrete, Set.disjoint_left]
      exact fun _ hk1 hk2 ↦ hk1 hk2
    filter_upwards [hae_supp] with R hR
    set m : ℝ := S.inf' hS_ne r
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ hr_pos k
    set C : ℝ := ((∑ k ∈ S, r k) * (∑ k ∈ S, (r k)⁻¹ ^ 2)) / m
    have hbound : ∀ N : ℕ, 1 ≤ N →
        0 ≤ assumptionRatio r N R ∧ assumptionRatio r N R ≤ C / (N : ℝ) := by
      intro N hN
      have hR_range : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ let ⟨k, _, hk⟩ := hR i; ⟨k, hk⟩
      have hsub : activeSupport r N R ⊆ S := fun k hk ↦ by
        rw [mem_activeSupport_iff hr_inj, empCount_def, Finset.card_pos] at hk
        obtain ⟨i, hi⟩ := hk; rw [Finset.mem_filter] at hi
        obtain ⟨k', hk', heq⟩ := hR i
        exact (hr_inj (heq.trans hi.2)) ▸ hk'
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hmin_ge : m ≤ minRate r N R := by
        rw [minRate_def, dite_eq_left (activeSupport_nonempty hN hR_range), Finset.le_inf'_iff]
        exact fun _ hk ↦ Finset.inf'_le r (hsub hk)
      have hsum_le : sumRate r N R ≤ ∑ k ∈ S, r k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hr_pos k).le
      have hinv_le : sumInvSqRate r N R ≤ ∑ k ∈ S, (r k)⁻¹ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ sq_nonneg (r k)⁻¹
      have hsum_nn := sumRate_nonneg (fun k ↦ (hr_pos k).le) N R
      have hinv_nn := sumInvSqRate_nonneg r N R
      refine ⟨div_nonneg (mul_nonneg hsum_nn hinv_nn)
        (mul_nonneg hNpos.le (lt_of_lt_of_le hm_pos hmin_ge).le), ?_⟩
      rw [assumptionRatio_def]
      calc (sumRate r N R * sumInvSqRate r N R) / ((N : ℝ) * minRate r N R)
          ≤ ((∑ k ∈ S, r k) * (∑ k ∈ S, (r k)⁻¹ ^ 2)) / ((N : ℝ) * m) :=
            div_le_div₀ (mul_nonneg (Finset.sum_nonneg fun k _ ↦ (hr_pos k).le)
                (Finset.sum_nonneg fun k _ ↦ sq_nonneg (r k)⁻¹))
              (mul_le_mul hsum_le hinv_le hinv_nn (Finset.sum_nonneg fun k _ ↦ (hr_pos k).le))
              (mul_pos hNpos hm_pos) (mul_le_mul_of_nonneg_left hmin_ge hNpos.le)
        _ = C / (N : ℝ) := by simp only [C]; ring
    have htend_rhs : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbound N hN).1)
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbound N hN).2)

private lemma ae_event_of_assumptionOne {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    (∀ k, 0 < r k) ∧ Function.Injective r ∧
    ∀ᵐ R ∂disorderLaw μ r, (∀ i : ℕ, R i ∈ Set.range r) ∧ 0 < R 0 ∧
      (∀ N : ℕ, 1 ≤ N → (R 0)⁻¹ ^ 2 ≤ sumInvSqRate r N R) ∧
      Tendsto (fun N ↦ assumptionRatio r N R) atTop (𝓝 0) := by
  rw [assumptionOne_iff] at h
  obtain ⟨hr_pos, hr_inj, _, hratio⟩ := h
  refine ⟨hr_pos, hr_inj, ?_⟩
  filter_upwards [ae_mem_range_disorderLaw μ r, hratio] with R hR hR_ratio
  obtain ⟨k₀, hk₀⟩ := hR 0
  refine ⟨hR, hk₀ ▸ hr_pos k₀, fun N hN ↦ ?_, hR_ratio⟩
  rw [← hk₀, sumInvSqRate_def]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (r j)⁻¹)
    (mem_activeSupport_of_eq hr_inj hN hk₀.symm)

/-- Under `AssumptionOne μ r`, `(N : ℝ) * minRate r N R → ∞` almost surely. -/
theorem ae_tendsto_atTop_mul_minRate {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r, Tendsto (fun N : ℕ ↦ (N : ℝ) * minRate r N R) atTop atTop := by
  obtain ⟨hr_pos, hr_inj, hae⟩ := ae_event_of_assumptionOne h
  filter_upwards [hae] with R ⟨hR, hR0_pos, _, hR_ratio⟩
  obtain ⟨k₀, hk₀⟩ := hR 0
  have hlow : ∀ N : ℕ, 1 ≤ N → 0 < (N : ℝ) * (minRate r N R) ^ 3 ∧
      R 0 / ((N : ℝ) * (minRate r N R) ^ 3) ≤ assumptionRatio r N R := by
    intro N hN
    have hne := activeSupport_nonempty hN (fun i _ ↦ hR i)
    have hm_pos := minRate_pos hr_pos hN (fun i _ ↦ hR i)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hk0_mem : k₀ ∈ activeSupport r N R := mem_activeSupport_of_eq hr_inj hN hk₀.symm
    have hsum_ge : R 0 ≤ sumRate r N R := by
      rw [← hk₀, sumRate_def]; exact Finset.single_le_sum (fun k _ ↦ (hr_pos k).le) hk0_mem
    obtain ⟨k_min, hk_min_mem, hk_min_eq⟩ := Finset.exists_mem_eq_inf' hne r
    have hmin_eq : minRate r N R = r k_min := by rw [minRate_def, dite_eq_left hne, hk_min_eq]
    have hinv_ge : (minRate r N R)⁻¹ ^ 2 ≤ sumInvSqRate r N R := by
      rw [hmin_eq, sumInvSqRate_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (r j)⁻¹) hk_min_mem
    refine ⟨mul_pos hN_pos (pow_pos hm_pos 3), ?_⟩
    have hm_ne : minRate r N R ≠ 0 := hm_pos.ne'
    have hident : R 0 / ((N : ℝ) * (minRate r N R) ^ 3) =
        (R 0 * (minRate r N R)⁻¹ ^ 2) / ((N : ℝ) * minRate r N R) := by field_simp [hm_ne]
    rw [hident, assumptionRatio_def]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hsum_ge hinv_ge (sq_nonneg _) (sumRate_nonneg (fun k ↦ (hr_pos k).le) N R))
      (mul_pos hN_pos hm_pos).le
  have hfrac_zero : Tendsto (fun N : ℕ ↦ R 0 / ((N : ℝ) * (minRate r N R) ^ 3)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_ratio
      (by filter_upwards [eventually_ge_atTop 1] with N hN
          exact div_nonneg hR0_pos.le (hlow N hN).1.le)
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hlow N hN).2)
  have hcube_atTop : Tendsto (fun N : ℕ ↦ ((N : ℝ) * minRate r N R) ^ 3) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro B
    have hpos_B : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [eventually_ge_atTop 1,
      hfrac_zero.eventually (gt_mem_nhds (div_pos hR0_pos hpos_B))] with N hN hlt
    have hle1 : max B 1 ≤ (N : ℝ) * (minRate r N R) ^ 3 := by
      rw [div_lt_div_iff₀ (hlow N hN).1 hpos_B] at hlt
      exact le_of_lt (lt_of_mul_lt_mul_left hlt hR0_pos.le)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hm_nn : 0 ≤ minRate r N R := (minRate_pos hr_pos hN (fun i _ ↦ hR i)).le
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
    have hpow_ge : (N : ℝ) * (minRate r N R) ^ 3 ≤ ((N : ℝ) * minRate r N R) ^ 3 := by
      calc (N : ℝ) * (minRate r N R) ^ 3
          ≤ (N : ℝ) ^ 3 * (minRate r N R) ^ 3 :=
            mul_le_mul_of_nonneg_right hN3 (pow_nonneg hm_nn 3)
        _ = ((N : ℝ) * minRate r N R) ^ 3 := (mul_pow _ _ 3).symm
    exact (le_max_left B 1).trans (hle1.trans hpow_ge)
  rw [Filter.tendsto_atTop] at hcube_atTop ⊢; intro B
  set M : ℝ := max B 0
  filter_upwards [eventually_ge_atTop 1, hcube_atTop (M ^ 3 + 1)] with N hN hgt
  have hprod_nn : 0 ≤ (N : ℝ) * minRate r N R :=
    mul_nonneg (Nat.cast_nonneg N) (minRate_pos hr_pos hN (fun i _ ↦ hR i)).le
  have hM_lt : M < (N : ℝ) * minRate r N R := by
    by_contra hle; push Not at hle
    linarith [pow_le_pow_left₀ hprod_nn hle 3]
  exact (le_max_left B 0).trans hM_lt.le

/-- Under `AssumptionOne μ r`, `sumRate r N R / (N : ℝ) → 0` almost surely. -/
theorem ae_tendsto_sumRate_div_nat {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r, Tendsto (fun N : ℕ ↦ sumRate r N R / (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hr_pos, _, hae⟩ := ae_event_of_assumptionOne h
  filter_upwards [hae] with R ⟨hR, hR0_pos, hinv_ge, hR_ratio⟩
  obtain ⟨k₀, hk₀⟩ := hR 0
  have hbound : ∀ N : ℕ, 1 ≤ N → 0 ≤ sumRate r N R / (N : ℝ) ∧
      sumRate r N R / (N : ℝ) ≤ (R 0) ^ 3 * assumptionRatio r N R := by
    intro N hN
    have hsum_nn := sumRate_nonneg (fun k ↦ (hr_pos k).le) N R
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_pos := minRate_pos hr_pos hN (fun i _ ↦ hR i)
    have h1 : 1 ≤ (R 0) ^ 3 * sumInvSqRate r N R / minRate r N R := by
      rw [le_div_iff₀ hm_pos, one_mul]
      calc minRate r N R ≤ R 0 := apply_le_maxRate (Nat.zero_lt_of_lt hN) (hR 0) |> fun _ ↦
            minRate_le_apply (Nat.zero_lt_of_lt hN) ⟨k₀, hk₀⟩
        _ = (R 0) ^ 3 * (R 0)⁻¹ ^ 2 := by field_simp [hR0_pos.ne']
        _ ≤ (R 0) ^ 3 * sumInvSqRate r N R :=
          mul_le_mul_of_nonneg_left (hinv_ge N hN) (pow_nonneg hR0_pos.le 3)
    refine ⟨div_nonneg hsum_nn hN_pos.le, ?_⟩
    calc sumRate r N R / (N : ℝ)
        ≤ (sumRate r N R / (N : ℝ)) * ((R 0) ^ 3 * sumInvSqRate r N R / minRate r N R) :=
          le_mul_of_one_le_right (div_nonneg hsum_nn hN_pos.le) h1
      _ = (R 0) ^ 3 * assumptionRatio r N R := by rw [assumptionRatio_def]; ring
  have hrhs : Tendsto (fun N : ℕ ↦ (R 0) ^ 3 * assumptionRatio r N R) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hR_ratio
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbound N hN).1)
    (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbound N hN).2)

/-- Under `AssumptionOne μ r`, `sumRate r N R / ((N : ℝ) * minRate r N R) → 0` almost surely. -/
theorem ae_tendsto_sumRate_div_mul_minRate {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N : ℕ ↦ sumRate r N R / ((N : ℝ) * minRate r N R)) atTop (𝓝 0) := by
  obtain ⟨hr_pos, _, hae⟩ := ae_event_of_assumptionOne h
  filter_upwards [hae] with R ⟨hR, hR0_pos, hinv_ge, hR_ratio⟩
  have hbound : ∀ N : ℕ, 1 ≤ N → 0 ≤ sumRate r N R / ((N : ℝ) * minRate r N R) ∧
      sumRate r N R / ((N : ℝ) * minRate r N R) ≤ (R 0) ^ 2 * assumptionRatio r N R := by
    intro N hN
    have hsum_nn := sumRate_nonneg (fun k ↦ (hr_pos k).le) N R
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_pos := minRate_pos hr_pos hN (fun i _ ↦ hR i)
    have h1 : 1 ≤ (R 0) ^ 2 * sumInvSqRate r N R := by
      calc (1 : ℝ) = (R 0) ^ 2 * (R 0)⁻¹ ^ 2 := by field_simp [hR0_pos.ne']
        _ ≤ (R 0) ^ 2 * sumInvSqRate r N R :=
          mul_le_mul_of_nonneg_left (hinv_ge N hN) (sq_nonneg _)
    have hquot_nn := div_nonneg hsum_nn (mul_pos hN_pos hm_pos).le
    refine ⟨hquot_nn, ?_⟩
    calc sumRate r N R / ((N : ℝ) * minRate r N R)
        ≤ (sumRate r N R / ((N : ℝ) * minRate r N R)) * ((R 0) ^ 2 * sumInvSqRate r N R) :=
          le_mul_of_one_le_right hquot_nn h1
      _ = (R 0) ^ 2 * assumptionRatio r N R := by rw [assumptionRatio_def]; ring
  have hrhs : Tendsto (fun N : ℕ ↦ (R 0) ^ 2 * assumptionRatio r N R) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hR_ratio
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbound N hN).1)
    (by filter_upwards [eventually_ge_atTop 1] with N hN using (hbound N hN).2)

end DisorderFunctionals

/-! ### 4. Diffusion constants, almost-sure strong laws, `ℓ²` weights, and sub-probabilities -/

section DiffusionConstantsAndSLLN

/-- Inverse diffusion constant `D^{-1} = ∑_{k ∈ ℕ} μ_k r_k^{-1}`. -/
def invDiffusionConst (μ : PMF ℕ) (r : ℕ → ℝ) : ℝ := ∑' k, (μ k).toReal * (r k)⁻¹

/-- Definitional expansion of `invDiffusionConst`. -/
theorem invDiffusionConst_def (μ : PMF ℕ) (r : ℕ → ℝ) :
    invDiffusionConst μ r = ∑' k, (μ k).toReal * (r k)⁻¹ := by rfl

/-- Limiting diffusion constant `D = (∑_{k ∈ ℕ} μ_k r_k^{-1})^{-1}`. -/
def diffusionConst (μ : PMF ℕ) (r : ℕ → ℝ) : ℝ := (invDiffusionConst μ r)⁻¹

/-- Definitional expansion of `diffusionConst`. -/
theorem diffusionConst_def (μ : PMF ℕ) (r : ℕ → ℝ) :
    diffusionConst μ r = (invDiffusionConst μ r)⁻¹ := by rfl

/-- Under `AssumptionOne μ r`, `0 < invDiffusionConst μ r`. -/
theorem invDiffusionConst_pos {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    0 < invDiffusionConst μ r := by
  rw [assumptionOne_iff] at h; obtain ⟨hr_pos, _, hsum, _⟩ := h
  obtain ⟨k₀, hk₀⟩ := μ.support_nonempty
  have hterm_pos : 0 < (μ k₀).toReal * (r k₀)⁻¹ :=
    mul_pos (ENNReal.toReal_pos hk₀ (μ.apply_ne_top k₀)) (inv_pos.mpr (hr_pos k₀))
  rw [invDiffusionConst_def]
  exact lt_of_lt_of_le hterm_pos
    (hsum.le_tsum k₀ fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le))

/-- Under `AssumptionOne μ r`, `0 < diffusionConst μ r`. -/
theorem diffusionConst_pos {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    0 < diffusionConst μ r := by
  rw [diffusionConst_def]; exact inv_pos.mpr (invDiffusionConst_pos h)

/-- Empirical inverse diffusion constant `(D^N)^{-1} = ∑_{k ∈ N_R} n^N_k r_k^{-1}`. -/
def empInvDiffusionConst (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : ℝ :=
  ∑ k ∈ activeSupport r N R, empWeight r N R k * (r k)⁻¹

/-- Definitional expansion of `empInvDiffusionConst`. -/
theorem empInvDiffusionConst_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    empInvDiffusionConst r N R = ∑ k ∈ activeSupport r N R, empWeight r N R k * (r k)⁻¹ := by rfl

/-- Empirical diffusion constant `D^N = (∑_{k ∈ N_R} n^N_k r_k^{-1})^{-1}`. -/
def empDiffusionConst (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) : ℝ := (empInvDiffusionConst r N R)⁻¹

/-- Definitional expansion of `empDiffusionConst`. -/
theorem empDiffusionConst_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    empDiffusionConst r N R = (empInvDiffusionConst r N R)⁻¹ := by rfl

/-- Nonnegativity of `empInvDiffusionConst` when `∀ k, 0 ≤ r k`. -/
theorem empInvDiffusionConst_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (N : ℕ) (R : ℕ → ℝ) :
    0 ≤ empInvDiffusionConst r N R :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (empWeight_nonneg r N R k) (inv_nonneg.mpr (hr k))

/-- Nonnegativity of `empDiffusionConst` when `∀ k, 0 ≤ r k`. -/
theorem empDiffusionConst_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (N : ℕ) (R : ℕ → ℝ) :
    0 ≤ empDiffusionConst r N R := by
  rw [empDiffusionConst_def]; exact inv_nonneg.mpr (empInvDiffusionConst_nonneg hr N R)

/-- For `N ≥ 1`, positive injective `r`, and `∀ i < N, R i ∈ Set.range r`,
`0 < empInvDiffusionConst r N R`. -/
theorem empInvDiffusionConst_pos {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) : 0 < empInvDiffusionConst r N R := by
  rw [empInvDiffusionConst_def, sum_empWeight_mul_eq_avg hr_inj hR (fun x ↦ x⁻¹)]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (Finset.sum_pos (fun i hi ↦ ?_) (Finset.nonempty_range_iff.mpr (by omega)))
  obtain ⟨k, hk⟩ := hR i (Finset.mem_range.mp hi); exact inv_pos.mpr (hk ▸ hr_pos k)

/-- For `N ≥ 1`, positive injective `r`, and `∀ i < N, R i ∈ Set.range r`,
`0 < empDiffusionConst r N R`. -/
theorem empDiffusionConst_pos {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) : 0 < empDiffusionConst r N R := by
  rw [empDiffusionConst_def]; exact inv_pos.mpr (empInvDiffusionConst_pos hr_pos hr_inj hN hR)

/-- Strong law for the empirical diffusion constant: `D^N → D` almost surely. -/
theorem ae_tendsto_empDiffusionConst {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ empDiffusionConst r N R) atTop (𝓝 (diffusionConst μ r)) := by
  have hpos : 0 < invDiffusionConst μ r := invDiffusionConst_pos h
  rw [assumptionOne_iff] at h; obtain ⟨hr_pos, hr_inj, hsum, _⟩ := h
  have hint : Integrable (fun x : ℝ ↦ x⁻¹) (rateLaw μ r) :=
    integrable_rateLaw_of_summable μ r (measurable_id.inv).aestronglyMeasurable
      (hsum.congr fun k ↦ by rw [abs_of_pos (inv_pos.mpr (hr_pos k))])
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi (rateLaw μ r) hint
  rw [← disorderLaw_def, integral_rateLaw μ r hint, ← invDiffusionConst_def] at hsl
  filter_upwards [hsl, ae_mem_range_disorderLaw μ r] with R hR_sl hR_range
  have heq : (fun N : ℕ ↦ empInvDiffusionConst r N R) =
      fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, (R i)⁻¹ := by
    funext N
    rw [empInvDiffusionConst_def, sum_empWeight_mul_eq_avg hr_inj (fun i _ ↦ hR_range i)
      (fun x ↦ x⁻¹), smul_eq_mul]
  have hinv : Tendsto (fun N ↦ empInvDiffusionConst r N R) atTop (𝓝 (invDiffusionConst μ r)) := by
    rw [heq]; exact hR_sl
  simpa only [← empDiffusionConst_def, ← diffusionConst_def] using hinv.inv₀ hpos.ne'

/-- Coordinatewise strong law: `empWeight r N R k → (μ k).toReal` almost surely. -/
theorem ae_tendsto_empWeight_coord (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (k : ℕ) : ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ empWeight r N R k) atTop (𝓝 (μ k).toReal) := by
  classical
  let ind : ℝ → ℝ := Set.indicator {r k} (fun _ ↦ (1 : ℝ))
  have hm : Measurable ind := measurable_const.indicator (measurableSet_singleton (r k))
  have hint : Integrable ind (rateLaw μ r) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x = r k <;> simp [ind, hx])
  have hmean : ∫ x, ind x ∂rateLaw μ r = (μ k).toReal := by
    rw [integral_rateLaw μ r hint, tsum_eq_single k]
    · simp [ind]
    · intro j hj; have hne : r j ≠ r k := fun heq ↦ hj (hr_inj heq); simp [ind, hne]
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi (rateLaw μ r) hint
  rw [← disorderLaw_def, hmean] at hsl
  filter_upwards [hsl] with R hR
  refine hR.congr fun N ↦ ?_
  rw [empWeight_def, empCount_def, div_eq_inv_mul, smul_eq_mul]; congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hri : R i = r k <;> simp [ind, hri]

private lemma tsum_eq_sum_range_add_tail {f : ℕ → ℝ} (hf : Summable f) (M : ℕ) :
    ∑' k, f k = (∑ k ∈ Finset.range M, f k) + ∑' k, if k < M then (0 : ℝ) else f k := by
  have h1 : HasSum (fun k ↦ if k < M then f k else 0) (∑ k ∈ Finset.range M, f k) := by
    have hsum : ∑ k ∈ Finset.range M, (if k < M then f k else 0) = ∑ k ∈ Finset.range M, f k :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd (Finset.mem_range.mp hk) hnot
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun hlt ↦
      absurd (Finset.mem_range.mpr hlt) hk
  have h2 : Summable (fun k ↦ if k < M then (0 : ℝ) else f k) :=
    hf.norm.of_norm_bounded fun k ↦ by split_ifs <;> simp
  have h3 := h1.add h2.hasSum
  have heq : (fun k ↦ (if k < M then f k else 0) + (if k < M then 0 else f k)) = f := by
    funext k; split_ifs <;> simp
  rw [heq] at h3; exact h3.tsum_eq

private lemma scheffe_l1_nat {u : ℕ → ℕ → ℝ} {p : ℕ → ℝ}
    (hu_nn : ∀ N k, 0 ≤ u N k) (hp_nn : ∀ k, 0 ≤ p k)
    (hu_sum : ∀ N ≥ 1, HasSum (u N) 1) (hp_sum : HasSum p 1)
    (hcoord : ∀ k, Tendsto (fun N ↦ u N k) atTop (𝓝 (p k))) :
    Tendsto (fun N ↦ ∑' k, |u N k - p k|) atTop (𝓝 0) := by
  have hpos_part_le (N k : ℕ) : max (p k - u N k) 0 ≤ p k :=
    max_le (sub_le_self (p k) (hu_nn N k)) (hp_nn k)
  have hpos_summable (N : ℕ) : Summable (fun k ↦ max (p k - u N k) 0) :=
    hp_sum.summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _) (hpos_part_le N)
  have habs_eq (N : ℕ) (hN : 1 ≤ N) :
      ∑' k, |u N k - p k| = 2 * ∑' k, max (p k - u N k) 0 := by
    have hdiff_hasSum : HasSum (fun k ↦ u N k - p k) 0 := by
      simpa only [sub_self] using (hu_sum N hN).sub hp_sum
    have hpt (k : ℕ) : |u N k - p k| = (u N k - p k) + 2 * max (p k - u N k) 0 := by
      rcases le_total (u N k) (p k) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    simp_rw [hpt]
    rw [Summable.tsum_add hdiff_hasSum.summable ((hpos_summable N).mul_left 2),
      hdiff_hasSum.tsum_eq, zero_add, tsum_mul_left]
  have hpos_tendsto : Tendsto (fun N ↦ ∑' k, max (p k - u N k) 0) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have htail : Tendsto (fun M ↦ ∑ k ∈ Finset.range M, p k) atTop (𝓝 1) := hp_sum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨M, hM⟩ := htail (ε / 2) (half_pos hε)
    have htail_le : ∑' k, (if k < M then (0 : ℝ) else p k) < ε / 2 := by
      have hsplit := tsum_eq_sum_range_add_tail hp_sum.summable M
      rw [hp_sum.tsum_eq] at hsplit
      have hdist := hM M le_rfl; rw [Real.dist_eq, abs_lt] at hdist; linarith
    have hfin_tendsto :
        Tendsto (fun N ↦ ∑ k ∈ Finset.range M, max (p k - u N k) 0) atTop (𝓝 0) := by
      have hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range M, max (p k - u N k) 0) atTop
          (𝓝 (∑ _k ∈ Finset.range M, (0 : ℝ))) :=
        tendsto_finsetSum _ fun k _ ↦ by
          have hsub : Tendsto (fun N ↦ p k - u N k) atTop (𝓝 0) := by
            simpa only [sub_self] using (tendsto_const_nhds (x := p k)).sub (hcoord k)
          simpa only [max_self] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa only [Finset.sum_const_zero] using hsum
    rw [Metric.tendsto_atTop] at hfin_tendsto
    obtain ⟨N₀, hN₀⟩ := hfin_tendsto (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ le_max_right _ _),
      tsum_eq_sum_range_add_tail (hpos_summable N) M]
    have htail_bound :
        ∑' k, (if k < M then (0 : ℝ) else max (p k - u N k) 0) ≤
          ∑' k, (if k < M then (0 : ℝ) else p k) :=
      Summable.tsum_le_tsum (fun k ↦ by split_ifs; exacts [le_rfl, hpos_part_le N k])
        ((hpos_summable N).of_nonneg_of_le (fun _ ↦ by split_ifs <;> simp)
          (fun _ ↦ by split_ifs <;> simp))
        (hp_sum.summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [hp_nn k])
          (fun k ↦ by split_ifs <;> simp [hp_nn k]))
    have hfin_lt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)]
      at hfin_lt
    linarith
  have h2 : Tendsto (fun N ↦ 2 * ∑' k, max (p k - u N k) 0) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpos_tendsto
  exact h2.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN using (habs_eq N hN).symm)

/-- `ℓ¹` strong law of large numbers for empirical weights under `disorderLaw μ r`. -/
theorem ae_tendsto_l1_empWeight (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ ∑' k, |empWeight r N R k - (μ k).toReal|) atTop (𝓝 0) := by
  have hall := ae_all_iff.mpr fun k ↦ ae_tendsto_empWeight_coord μ hr_inj k
  have hp_sum : HasSum (fun k ↦ (μ k).toReal) 1 := by
    have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
    rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one] at h
  filter_upwards [hall, ae_mem_range_disorderLaw μ r] with R hcoord hR_range
  refine scheffe_l1_nat (fun N k ↦ empWeight_nonneg r N R k) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun N hN ↦ ?_) hp_sum hcoord
  have hhas : HasSum (fun k ↦ empWeight r N R k) (∑ k ∈ activeSupport r N R, empWeight r N R k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk
  rwa [sum_empWeight_activeSupport hr_inj hN (fun i _ ↦ hR_range i)] at hhas

/-- `ℓ²` strong law of large numbers for empirical weights under `disorderLaw μ r`. -/
theorem ae_tendsto_l2_empWeight (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ ∑' k, (empWeight r N R k - (μ k).toReal) ^ 2) atTop (𝓝 0) := by
  have hp_sum := (ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable
  filter_upwards [ae_tendsto_l1_empWeight μ hr_inj] with R hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  have hu_sum : Summable (fun k ↦ empWeight r N R k) :=
    summable_of_ne_finset_zero (s := activeSupport r N R) fun k hk ↦
      empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk
  have hl1_sum : Summable (fun k ↦ |empWeight r N R k - (μ k).toReal|) := (hu_sum.sub hp_sum).abs
  have hle_pt (k : ℕ) :
      (empWeight r N R k - (μ k).toReal) ^ 2 ≤ |empWeight r N R k - (μ k).toReal| := by
    have habs_le : |empWeight r N R k - (μ k).toReal| ≤ 1 := by
      have hp1 : (μ k).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one k)
      rw [abs_le]; constructor <;>
        linarith [empWeight_nonneg r N R k, empWeight_le_one r N R k,
          (ENNReal.toReal_nonneg : 0 ≤ (μ k).toReal)]
    calc (empWeight r N R k - (μ k).toReal) ^ 2
        = |empWeight r N R k - (μ k).toReal| * |empWeight r N R k - (μ k).toReal| := by
          rw [← sq_abs, sq]
      _ ≤ |empWeight r N R k - (μ k).toReal| * 1 :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
      _ = |empWeight r N R k - (μ k).toReal| := mul_one _
  exact (hl1_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_pt).tsum_le_tsum hle_pt hl1_sum

/-- Inverse-rate weighted `ℓ¹` strong law under `AssumptionOne μ r`. -/
theorem ae_tendsto_l1_empWeight_div_rate {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ ∑' k, |empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹|)
        atTop (𝓝 0) := by
  have hD_pos : 0 < diffusionConst μ r := diffusionConst_pos h
  have hinvD_pos : 0 < invDiffusionConst μ r := invDiffusionConst_pos h
  have hD_tend := ae_tendsto_empDiffusionConst h
  rw [assumptionOne_iff] at h; obtain ⟨hr_pos, hr_inj, hsum_inv, _⟩ := h
  have hall := ae_all_iff.mpr fun k ↦ ae_tendsto_empWeight_coord μ hr_inj k
  have hp_sum : HasSum (fun k ↦ diffusionConst μ r * ((μ k).toReal * (r k)⁻¹)) 1 := by
    have h1 := hsum_inv.hasSum.mul_left (diffusionConst μ r)
    rwa [← invDiffusionConst_def, diffusionConst_def, inv_mul_cancel₀ hinvD_pos.ne'] at h1
  filter_upwards [hall, hD_tend, ae_mem_range_disorderLaw μ r] with R hcoord hDN hR_range
  let u : ℕ → ℕ → ℝ := fun N k ↦ empDiffusionConst r N R * (empWeight r N R k * (r k)⁻¹)
  let p : ℕ → ℝ := fun k ↦ diffusionConst μ r * ((μ k).toReal * (r k)⁻¹)
  have hu_nn (N k : ℕ) : 0 ≤ u N k :=
    mul_nonneg (empDiffusionConst_nonneg (fun j ↦ (hr_pos j).le) N R)
      (mul_nonneg (empWeight_nonneg r N R k) (inv_nonneg.mpr (hr_pos k).le))
  have hp_nn (k : ℕ) : 0 ≤ p k :=
    mul_nonneg hD_pos.le (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le))
  have hu_sum : ∀ N ≥ 1, HasSum (u N) 1 := fun N hN ↦ by
    have hhas : HasSum (u N) (∑ k ∈ activeSupport r N R, u N k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp [u, empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk]
    have htot : ∑ k ∈ activeSupport r N R, u N k = 1 := by
      simp only [u, ← Finset.mul_sum, ← empInvDiffusionConst_def, empDiffusionConst_def]
      exact inv_mul_cancel₀ (empInvDiffusionConst_pos hr_pos hr_inj hN (fun i _ ↦ hR_range i)).ne'
    rwa [htot] at hhas
  have hnorm_l1 := scheffe_l1_nat hu_nn hp_nn hu_sum hp_sum fun k ↦
    hDN.mul ((hcoord k).mul_const (r k)⁻¹)
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ∑' k, |empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹| ≤
        (empDiffusionConst r N R)⁻¹ * (∑' k, |u N k - p k|) +
          |(empDiffusionConst r N R)⁻¹ * diffusionConst μ r - 1| * invDiffusionConst μ r := by
    intro N hN
    have hDN_pos := empDiffusionConst_pos hr_pos hr_inj hN (fun i _ ↦ hR_range i)
    have hsu : Summable (fun k ↦ |u N k - p k|) := ((hu_sum N hN).summable.sub hp_sum.summable).abs
    have hpt (k : ℕ) : |empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹| ≤
        (empDiffusionConst r N R)⁻¹ * |u N k - p k| +
          |(empDiffusionConst r N R)⁻¹ * diffusionConst μ r - 1| * ((μ k).toReal * (r k)⁻¹) := by
      have hid : empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹ =
          (empDiffusionConst r N R)⁻¹ * (u N k - p k) +
            ((empDiffusionConst r N R)⁻¹ * diffusionConst μ r - 1) *
              ((μ k).toReal * (r k)⁻¹) := by
        simp only [u, p]; have hne := hDN_pos.ne'; field_simp [hne]; ring
      rw [hid]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr hDN_pos), abs_mul,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le))]
    have hrhs_sum := (hsu.mul_left (empDiffusionConst r N R)⁻¹).add
      (hsum_inv.mul_left |(empDiffusionConst r N R)⁻¹ * diffusionConst μ r - 1|)
    calc ∑' k, |empWeight r N R k * (r k)⁻¹ - (μ k).toReal * (r k)⁻¹|
        ≤ ∑' k, ((empDiffusionConst r N R)⁻¹ * |u N k - p k| +
            |(empDiffusionConst r N R)⁻¹ * diffusionConst μ r - 1| * ((μ k).toReal * (r k)⁻¹)) :=
          (hrhs_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt).tsum_le_tsum hpt hrhs_sum
      _ = (empDiffusionConst r N R)⁻¹ * (∑' k, |u N k - p k|) +
            |(empDiffusionConst r N R)⁻¹ * diffusionConst μ r - 1| * invDiffusionConst μ r := by
          rw [Summable.tsum_add (hsu.mul_left _) (hsum_inv.mul_left _), tsum_mul_left,
            tsum_mul_left, invDiffusionConst_def]
  have hDN_inv := hDN.inv₀ hD_pos.ne'
  have hrhs_tend : Tendsto (fun N ↦ (empDiffusionConst r N R)⁻¹ * (∑' k, |u N k - p k|) +
      |(empDiffusionConst r N R)⁻¹ * diffusionConst μ r - 1| * invDiffusionConst μ r)
      atTop (𝓝 0) := by
    have ht := (hDN_inv.mul hnorm_l1).add
      ((((hDN_inv.mul_const (diffusionConst μ r)).sub_const 1).abs).mul_const
        (invDiffusionConst μ r))
    simpa only [inv_mul_cancel₀ hD_pos.ne', sub_self, abs_zero, zero_mul, mul_zero, add_zero]
      using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
    (by filter_upwards [eventually_ge_atTop 1] with N hN using hbound N hN)

/-- Squared norm identity in `ℓ²(ℕ, ℝ)`: `‖f‖ ^ 2 = ∑' k, (f k) ^ 2`. -/
theorem lp2_norm_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) : ‖f‖ ^ 2 = ∑' k, (f k) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h; exact h

/-- Norm formula in `ℓ²(ℕ, ℝ)`: `‖f‖ = √(∑' k, (f k) ^ 2)`. -/
theorem lp2_norm_eq_sqrt (f : lp (fun _ : ℕ ↦ ℝ) 2) : ‖f‖ = Real.sqrt (∑' k, (f k) ^ 2) := by
  rw [← lp2_norm_sq f, Real.sqrt_sq (norm_nonneg f)]

/-- `empWeight r N R` is finitely supported when `r` is injective, hence belongs to `ℓ²(ℕ)`. -/
theorem memℓp_empWeight {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) :
    Memℓp (empWeight r N R) 2 := by
  have h0 : Memℓp (empWeight r N R) 0 := by
    rw [memℓp_zero_iff]
    refine (activeSupport r N R).finite_toSet.subset fun k hk ↦ ?_
    by_contra hnot; exact hk (empWeight_eq_zero_of_not_mem_activeSupport hr_inj hnot)
  exact h0.of_exponent_ge (by norm_num)

/-- Empirical weight vector `n^N` as an element of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def empWeightLp {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 := ⟨empWeight r N R, memℓp_empWeight hr_inj N R⟩

/-- Definitional expansion of `empWeightLp`. -/
theorem empWeightLp_def {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) :
    (empWeightLp hr_inj N R : ℕ → ℝ) = empWeight r N R := by rfl

/-- Coordinate evaluation of `empWeightLp`. -/
@[simp, grind =]
theorem empWeightLp_apply {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ)
    (k : ℕ) : empWeightLp hr_inj N R k = empWeight r N R k := by rfl

/-- When `∀ i < N, R i ∈ Set.range r`, `‖empWeightLp hr_inj N R‖ ≤ 1`. -/
theorem norm_empWeightLp_le_one {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    ‖empWeightLp hr_inj N R‖ ≤ 1 := by
  rw [lp2_norm_eq_sqrt, Real.sqrt_le_one, tsum_eq_sum fun k hk ↦ by
    rw [empWeightLp_apply, empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk,
      zero_pow two_ne_zero]]
  simp_rw [empWeightLp_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (sum_empWeight_activeSupport hr_inj hN hR)
    nlinarith [empWeight_nonneg r N R k, empWeight_le_one r N R k]

/-- The PMF weight sequence `k ↦ (μ k).toReal` belongs to `ℓ²(ℕ)`. -/
theorem memℓp_rateWeight (μ : PMF ℕ) : Memℓp (fun k : ℕ ↦ (μ k).toReal) 2 := by
  have h1 : Memℓp (fun k : ℕ ↦ (μ k).toReal) 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      using (ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable
  exact h1.of_exponent_ge (by norm_num)

/-- Limiting rate weight vector `(μ_k)_{k ∈ ℕ}` as an element of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def rateWeightLp (μ : PMF ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ (μ k).toReal, memℓp_rateWeight μ⟩

/-- Definitional expansion of `rateWeightLp`. -/
theorem rateWeightLp_def (μ : PMF ℕ) :
    (rateWeightLp μ : ℕ → ℝ) = fun k ↦ (μ k).toReal := by rfl

/-- Coordinate evaluation of `rateWeightLp`. -/
@[simp, grind =]
theorem rateWeightLp_apply (μ : PMF ℕ) (k : ℕ) : rateWeightLp μ k = (μ k).toReal := by rfl

/-- The `ℓ²` norm of `rateWeightLp μ` is at most `1`. -/
theorem norm_rateWeightLp_le_one (μ : PMF ℕ) : ‖rateWeightLp μ‖ ≤ 1 := by
  have hp_sum : HasSum (fun k ↦ (μ k).toReal) 1 := by
    have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
    rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one] at h
  rw [lp2_norm_eq_sqrt, Real.sqrt_le_one]
  have hle (k : ℕ) : (rateWeightLp μ k) ^ 2 ≤ (μ k).toReal := by
    have hp1 : (μ k).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one k)
    rw [rateWeightLp_apply]; nlinarith [ENNReal.toReal_nonneg (a := μ k)]
  have hsq : Summable (fun k ↦ (rateWeightLp μ k) ^ 2) :=
    hp_sum.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
  exact (hsq.tsum_le_tsum hle hp_sum.summable).trans_eq hp_sum.tsum_eq

/-- Almost-sure convergence of `empWeightLp` to `rateWeightLp` in `ℓ²(ℕ)`. -/
theorem ae_tendsto_empWeightLp (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ empWeightLp hr_inj N R) atTop (𝓝 (rateWeightLp μ)) := by
  filter_upwards [ae_tendsto_l2_empWeight μ hr_inj] with R hR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun N ↦ Real.sqrt (∑' k, (empWeight r N R k - (μ k).toReal) ^ 2))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hR
  refine hsqrt.congr fun N ↦ ?_
  rw [lp2_norm_eq_sqrt]; rfl

private lemma isFiniteMeasure_subprobFromWeights_raw (r : ℕ → ℝ) {w : ℕ → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : Summable w) :
    IsFiniteMeasure (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (r k)) := by
  refine ⟨?_⟩; rw [Measure.sum_apply_of_countable]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one,
    ← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
  exact ENNReal.ofReal_lt_top

/-- Finite measure `∑' k, w_k δ_{r_k}` on `ℝ` built from nonnegative summable weights. -/
def subprobFromWeights (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) : FiniteMeasure ℝ :=
  ⟨Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (r k),
    isFiniteMeasure_subprobFromWeights_raw r hw_nn hw_sum⟩

/-- Definitional expansion of `subprobFromWeights` on `Measure ℝ`. -/
theorem subprobFromWeights_def (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) :
    (subprobFromWeights r w hw_nn hw_sum : Measure ℝ) =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (r k) := by rfl

/-- Coercion of `subprobFromWeights` to `Measure ℝ`. -/
@[simp, grind =]
theorem toMeasure_subprobFromWeights (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) :
    (subprobFromWeights r w hw_nn hw_sum : Measure ℝ) =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (r k) := by rfl

/-- Evaluation of `subprobFromWeights` on a measurable set `s ⊆ ℝ`. -/
theorem subprobFromWeights_apply (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) {s : Set ℝ} (hs : MeasurableSet s) :
    (subprobFromWeights r w hw_nn hw_sum : Measure ℝ) s =
      ∑' k, ENNReal.ofReal (w k) * s.indicator 1 (r k) := by
  rw [toMeasure_subprobFromWeights, Measure.sum_apply _ hs]
  simp [Measure.dirac_apply' _ hs]

/-- Integral of a bounded continuous function `f : ℝ →ᵇ ℝ` against `subprobFromWeights`. -/
theorem integral_subprobFromWeights (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(subprobFromWeights r w hw_nn hw_sum : Measure ℝ) = ∑' k, w k * f (r k) := by
  have hint : Integrable f (subprobFromWeights r w hw_nn hw_sum : Measure ℝ) := f.integrable _
  rw [toMeasure_subprobFromWeights] at hint ⊢
  rw [integral_sum_measure hint]; refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nn k), smul_eq_mul]

/-- Lipschitz integral bound between two discrete finite measures built via `subprobFromWeights`.
-/
theorem abs_integral_subprobFromWeights_sub_le (r : ℕ → ℝ)
    {w₁ w₂ : ℕ → ℝ} (hw₁_nn : ∀ k, 0 ≤ w₁ k) (hw₁_sum : Summable w₁)
    (hw₂_nn : ∀ k, 0 ≤ w₂ k) (hw₂_sum : Summable w₂) (f : ℝ →ᵇ ℝ) :
    |∫ x, f x ∂(subprobFromWeights r w₁ hw₁_nn hw₁_sum : Measure ℝ) -
        ∫ x, f x ∂(subprobFromWeights r w₂ hw₂_nn hw₂_sum : Measure ℝ)| ≤
      ‖f‖ * ∑' k, |w₁ k - w₂ k| := by
  rw [integral_subprobFromWeights, integral_subprobFromWeights]
  have hs1 : Summable (fun k ↦ w₁ k * f (r k)) :=
    (hw₁_sum.mul_right ‖f‖).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₁_nn k)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (r k)) (hw₁_nn k)
  have hs2 : Summable (fun k ↦ w₂ k * f (r k)) :=
    (hw₂_sum.mul_right ‖f‖).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₂_nn k)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (r k)) (hw₂_nn k)
  have hs_sub : Summable (fun k ↦ (w₁ k - w₂ k) * f (r k)) :=
    (hs1.sub hs2).congr fun _ ↦ (sub_mul _ _ _).symm
  have hs_diff : Summable (fun k ↦ |w₁ k - w₂ k|) := (hw₁_sum.sub hw₂_sum).abs
  rw [← Summable.tsum_sub hs1 hs2]; simp_rw [← sub_mul]
  calc |∑' k, (w₁ k - w₂ k) * f (r k)|
      ≤ ∑' k, |(w₁ k - w₂ k) * f (r k)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_sub.norm
    _ ≤ ∑' k, ‖f‖ * |w₁ k - w₂ k| := by
        refine hs_sub.abs.tsum_le_tsum (fun k ↦ ?_) (hs_diff.mul_left ‖f‖)
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (r k)) (abs_nonneg _)
    _ = ‖f‖ * ∑' k, |w₁ k - w₂ k| := tsum_mul_left

/-- For any `s ≥ 0`, `ENNReal.ofReal s • rateLaw μ r` agrees with `subprobFromWeights` at weights
`k ↦ s * (μ k).toReal`. -/
theorem toMeasure_subprobFromWeights_smul_rateLaw (μ : PMF ℕ) (r : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (subprobFromWeights r (fun k ↦ s * (μ k).toReal)
      (fun _ ↦ mul_nonneg hs ENNReal.toReal_nonneg)
      (((ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable).mul_left s) : Measure ℝ) =
      ENNReal.ofReal s • rateLaw μ r := by
  ext A hA
  rw [subprobFromWeights_apply _ _ _ _ hA, smul_apply, smul_eq_mul, rateLaw_def,
    Measure.map_apply (Measurable.of_discrete (f := r)) hA,
    PMF.toMeasure_apply μ MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_mul hs, ENNReal.ofReal_toReal (μ.apply_ne_top k), mul_assoc]
  congr 1; by_cases hk : r k ∈ A <;> simp [hk]

/-- For `s ≥ 0`, `subprobFromWeights` with weights `k ↦ s * (μ k).toReal` equals
`Real.toNNReal s • rateLawFiniteMeasure μ r`. -/
theorem subprobFromWeights_smul_rateLaw (μ : PMF ℕ) (r : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    subprobFromWeights r (fun k ↦ s * (μ k).toReal)
      (fun _ ↦ mul_nonneg hs ENNReal.toReal_nonneg)
      (((ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable).mul_left s) =
      Real.toNNReal s • rateLawFiniteMeasure μ r := by
  apply FiniteMeasure.toMeasure_injective
  rw [toMeasure_subprobFromWeights_smul_rateLaw μ r hs, FiniteMeasure.toMeasure_smul,
    toMeasure_rateLawFiniteMeasure]
  ext A _; simp [ENNReal.ofReal]

/-- At `s = 1`, `subprobFromWeights` with weights `k ↦ (μ k).toReal` equals
`rateLawFiniteMeasure μ r`. -/
theorem subprobFromWeights_rateLaw (μ : PMF ℕ) (r : ℕ → ℝ) :
    subprobFromWeights r (fun k ↦ (μ k).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (ENNReal.hasSum_toReal μ.tsum_coe_ne_top).summable = rateLawFiniteMeasure μ r := by
  simpa using subprobFromWeights_smul_rateLaw μ r zero_le_one

end DiffusionConstantsAndSLLN

end Papers.arxiv_2402_01333
