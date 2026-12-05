module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_08714.ConcreteCoupling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Main Theorems for the Discrete σ-MultiQueue (`thm:main` and `cor:expected-rank-error`)

This module proves the two headline theorems of Section 2 of Walzer and Williams
(`arXiv:2410.08714`, `main.tex`, lines 196–217):

* `thm_main` (`thm:main`): for any deletion distribution `σ` satisfying `(☆)`, the vector of
  top-element ranks `(r₁^{(s)}, …, rₙ^{(s)})` after `s` deletions converges in total variation
  (and pointwise on every event) to `stationaryRanksMeasure σ hσ`, where
  `r_i = 1 + ∑_{j < i} δ_j` with mutually independent
  `δ_j ~ Geom₁(1 - (j + 1) / (n · σ_{≤ j+1}))`.
* `cor_expected_rank_error` (`cor:expected-rank-error`): the step-`s` rank error `E^{(s)}`
  converges in total variation (and pointwise on every event) to `stationaryRankErrorMeasure σ hσ`,
  whose exact expectation is
  `𝔼[E] = ∑_{i=1}^{n-1} σ_{≤ i}(1 - σ_{≤ i}) / (σ_{≤ i} - i/n)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2410_08714

/-! ### Total-variation data-processing inequalities -/

/-- Data-processing inequality for total variation distance under a measurable map. -/
theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hetv : etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp), etvDist_eq_two_mul_iSup_sub (by simp)]
    gcongr
    refine iSup₂_le fun B hB => ?_
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
    exact le_iSup₂_of_le (f ⁻¹' B) (hf hB) le_rfl
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, ofReal_tvDist]
  exact hetv

/-- Product monotonicity of total variation distance with a common right probability factor. -/
theorem tvDist_prod_right_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {ρ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    tvDist (μ.prod ρ) (ν.prod ρ) ≤ tvDist μ ν := by
  have hetv : etvDist (μ.prod ρ) (ν.prod ρ) ≤ etvDist μ ν := by
    let c : ℝ≥0∞ := ⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B
    have hc : etvDist μ ν = 2 * c := etvDist_eq_two_mul_iSup_sub (by simp)
    rw [hc, etvDist_le_two_mul_iff (by simp)]
    intro A hA
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    have hpt : ∀ y : β, μ ((fun x => (x, y)) ⁻¹' A) ≤ ν ((fun x => (x, y)) ⁻¹' A) + c := fun y =>
      measure_le_add_of_iSup_sub_le le_rfl ((fun x => (x, y)) ⁻¹' A)
    calc
      ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' A) ∂ρ
          ≤ ∫⁻ y, (ν ((fun x => (x, y)) ⁻¹' A) + c) ∂ρ := lintegral_mono hpt
      _ = (∫⁻ y, ν ((fun x => (x, y)) ⁻¹' A) ∂ρ) + c := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, ofReal_tvDist]
  exact hetv

/-! ### Exact law identification for `topRank` and `rankError` -/

/-- Almost surely under `multiQueueMeasure σ`,
`topRank ω.1 ω.2 s = ranksOfState (gapState ω.1 ω.2 s)`. -/
private theorem ae_topRank_eq_ranksOfState_gapState {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (s : ℕ) :
    ∀ᵐ ω ∂(multiQueueMeasure σ), topRank ω.1 ω.2 s = ranksOfState (gapState ω.1 ω.2 s) := by
  have hfst : ∀ᵐ ω : (ℕ → Fin n) × (ℕ → Fin n) ∂(multiQueueMeasure σ), HasInfiniteQueues ω.1 := by
    rw [multiQueueMeasure_eq_prod]
    exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_hasInfiniteQueues n)
  filter_upwards [hfst] with ω hω
  exact (hω.ranksOfState_gapState s).symm

/-- Exact step-`s` law of `topRank` equals
`(((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n).map ranksOfState`. -/
theorem map_topRank_eq {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (s : ℕ) :
    (multiQueueMeasure σ).map (fun ω => topRank ω.1 ω.2 s) =
      (((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n).map ranksOfState := by
  rw [Measure.map_congr (ae_topRank_eq_ranksOfState_gapState σ s)]
  change (multiQueueMeasure σ).map (ranksOfState ∘ fun ω => gapState ω.1 ω.2 s) = _
  rw [← Measure.map_map (measurable_of_countable ranksOfState) (measurable_gapState s),
    map_gapState_eq_pow_comp]

/-- Exact step-`s` law of `rankError` equals the pushforward of
`(((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n).prod σ.toMeasure` by `ranksOfState · · - 1`. -/
theorem map_rankError_eq {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (s : ℕ) :
    (multiQueueMeasure σ).map (fun ω => rankError ω.1 ω.2 s) =
      ((((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n).prod σ.toMeasure).map
        (fun p => ranksOfState p.1 p.2 - 1) := by
  have hae : (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => rankError ω.1 ω.2 s) =ᵐ[multiQueueMeasure σ]
      fun ω => ranksOfState (gapState ω.1 ω.2 s) (ω.2 s) - 1 := by
    filter_upwards [ae_topRank_eq_ranksOfState_gapState σ s] with ω hω
    rw [rankError_eq, hω]
  rw [Measure.map_congr hae]
  have hm_pair : Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) =>
      (gapState ω.1 ω.2 s, ω.2 s)) :=
    (measurable_gapState s).prodMk ((measurable_pi_apply s).comp measurable_snd)
  have hcomp : (fun ω : (ℕ → Fin n) × (ℕ → Fin n) =>
      ranksOfState (gapState ω.1 ω.2 s) (ω.2 s) - 1) =
      (fun p : State n × Fin n => ranksOfState p.1 p.2 - 1) ∘
        fun ω => (gapState ω.1 ω.2 s, ω.2 s) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) hm_pair,
    map_gapState_choice_eq_prod, map_gapState_eq_pow_comp]

/-! ### Theorem `thm:main` -/

/-- **Theorem `thm:main`** (`main.tex`, lines 196–204):
Let `(r₁^{(s)}, …, rₙ^{(s)})` be the ranks of the top-elements of a `σ`-MultiQueue with `σ`
satisfying `(☆)` after `s` deletions. Then `(r₁^{(s)}, …, rₙ^{(s)})` converges in total variation
(hence in distribution / pointwise on every event) to `stationaryRanksMeasure σ hσ`, which is the
law of `r_i = 1 + ∑_{j < i} δ_j` where the increments `δ_j = d_j + 1` are mutually independent with
`δ_j ~ Geom₁(1 - (j + 1) / (n · σ_{≤ j+1}))`. -/
theorem thm_main {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    Tendsto (fun s => tvDist ((multiQueueMeasure σ).map (fun ω => topRank ω.1 ω.2 s))
        (stationaryRanksMeasure σ hσ)) atTop (𝓝 0) ∧
      (∀ A : Set (Fin n → ℕ),
        Tendsto (fun s => ((multiQueueMeasure σ).map (fun ω => topRank ω.1 ω.2 s)).real A)
          atTop (𝓝 ((stationaryRanksMeasure σ hσ).real A))) ∧
      iIndepFun (fun (j : Fin (n - 1)) (d : State n) => d j + 1) (stationaryMeasure σ hσ) ∧
      (∀ j : Fin (n - 1),
        HasLaw (fun d : State n => d j + 1)
          ((geometricMeasure (stationaryParam σ hσ j)).map (· + 1)) (stationaryMeasure σ hσ)) ∧
      (∀ (d : State n) (i : Fin n),
        ranksOfState d i =
          1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1), (d j + 1)) := by
  have htv : Tendsto (fun s => tvDist ((multiQueueMeasure σ).map (fun ω => topRank ω.1 ω.2 s))
      (stationaryRanksMeasure σ hσ)) atTop (𝓝 0) := by
    have hker := tendsto_tvDist_pow_comp_multiQueueKernel σ hσ (initGapMeasure n)
    refine squeeze_zero (fun _ => tvDist_nonneg) (fun s => ?_) hker
    rw [map_topRank_eq, stationaryRanksMeasure_eq_map]
    exact tvDist_map_le (measurable_of_countable ranksOfState)
  refine ⟨htv, ?_, ?_, ?_, fun d i => ranksOfState_eq d i⟩
  · intro A
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htv) ε hε] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hs
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist MeasurableSet.of_discrete) hs
  · rw [stationaryMeasure_eq_pi]
    exact iIndepFun_pi fun j => (measurable_of_countable (· + 1)).aemeasurable
  · intro j
    have heval : MeasurePreserving (Function.eval j) (stationaryMeasure σ hσ)
        (geometricMeasure (stationaryParam σ hσ j)) := by
      rw [stationaryMeasure_eq_pi]
      exact measurePreserving_eval _ j
    refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
    change (stationaryMeasure σ hσ).map ((· + 1) ∘ Function.eval j) = _
    rw [← Measure.map_map (measurable_of_countable _) heval.measurable, heval.map_eq]

/-! ### Corollary `cor:expected-rank-error` -/

/-- Exact expectation of the `j`-th stationary rank increment `δ_j = d_j + 1`:
`𝔼[δ_j] = σ_{≤ j+1} / (σ_{≤ j+1} - (j+1)/n)`. -/
theorem integral_stationary_increment {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (j : Fin (n - 1)) :
    Integrable (fun d : State n => ((d j + 1 : ℕ) : ℝ)) (stationaryMeasure σ hσ) ∧
      ∫ d : State n, ((d j + 1 : ℕ) : ℝ) ∂(stationaryMeasure σ hσ) =
        cdf σ ⟨j.1, by omega⟩ / (cdf σ ⟨j.1, by omega⟩ - ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have heval : MeasurePreserving (Function.eval j) (stationaryMeasure σ hσ)
      (geometricMeasure (stationaryParam σ hσ j)) := by
    rw [stationaryMeasure_eq_pi]
    exact measurePreserving_eval _ j
  have hint_cast : Integrable (fun k : ℕ => (k : ℝ))
      (geometricMeasure (stationaryParam σ hσ j)) :=
    integrable_cast_geometricMeasure
  have hint_inc : Integrable (fun k : ℕ => ((k + 1 : ℕ) : ℝ))
      (geometricMeasure (stationaryParam σ hσ j)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hint_cast.add (integrable_const (1 : ℝ))
  have hint_d : Integrable (fun d : State n => ((d j + 1 : ℕ) : ℝ)) (stationaryMeasure σ hσ) :=
    heval.integrable_comp_of_integrable hint_inc
  refine ⟨hint_d, ?_⟩
  have hcomp : ∫ d : State n, ((d j + 1 : ℕ) : ℝ) ∂(stationaryMeasure σ hσ) =
      ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂(geometricMeasure (stationaryParam σ hσ j)) := by
    rw [← heval.map_eq,
      integral_map heval.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  rw [hcomp]
  have hsum : ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂(geometricMeasure (stationaryParam σ hσ j)) =
      (∫ k : ℕ, (k : ℝ) ∂(geometricMeasure (stationaryParam σ hσ j))) + 1 := by
    have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) = fun k : ℕ => (k : ℝ) + 1 := by
      funext k; push_cast; rfl
    rw [hrew, integral_add hint_cast (integrable_const (1 : ℝ)), integral_const]
    simp
  have hgeom : ∫ k : ℕ, (k : ℝ) ∂(geometricMeasure (stationaryParam σ hσ j)) =
      (1 - (stationaryParam σ hσ j : ℝ)) / (stationaryParam σ hσ j : ℝ) := by
    have hmap := integral_id_map_cast_geometricMeasure (p := stationaryParam σ hσ j)
    have hrew := integral_map (μ := geometricMeasure (stationaryParam σ hσ j))
      (φ := (Nat.cast : ℕ → ℝ)) (f := fun x : ℝ => x)
      (measurable_of_countable _).aemeasurable continuous_id.aestronglyMeasurable
    exact hrew.symm.trans hmap
  rw [hsum, hgeom, stationaryParam_coe]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := j.2; omega)
  have hcdf_pos : 0 < cdf σ ⟨j.1, by omega⟩ := hσ.cdf_pos ⟨j.1, by omega⟩
  have hrat : ((j.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨j.1, by omega⟩) < 1 := hσ.ratio_lt_one j
  have hncdf_pos : 0 < (n : ℝ) * cdf σ ⟨j.1, by omega⟩ := mul_pos hn_pos hcdf_pos
  have hlt_mul : ((j.1 + 1 : ℕ) : ℝ) < (n : ℝ) * cdf σ ⟨j.1, by omega⟩ :=
    (div_lt_one hncdf_pos).mp hrat
  have hgt : ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) < cdf σ ⟨j.1, by omega⟩ :=
    (div_lt_iff₀ hn_pos).mpr (by linarith)
  have hsub_pos : 0 < cdf σ ⟨j.1, by omega⟩ - ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) := sub_pos.mpr hgt
  have hparam_pos : 0 < 1 - ((j.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨j.1, by omega⟩) :=
    sub_pos.mpr hrat
  have hden_pos : 0 < (n : ℝ) * cdf σ ⟨j.1, by omega⟩ - ((j.1 + 1 : ℕ) : ℝ) :=
    sub_pos.mpr hlt_mul
  push_cast at hden_pos ⊢
  field_simp [hn_pos.ne', hcdf_pos.ne', hsub_pos.ne', hparam_pos.ne', hden_pos.ne']
  ring

/-- Exact expected rank error under `stationaryRankErrorMeasure σ hσ` (`main.tex`, line 215). -/
theorem expected_rank_error_formula {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    Integrable (fun e : ℕ => (e : ℝ)) (stationaryRankErrorMeasure σ hσ) ∧
      ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure σ hσ) =
        ∑ i : Fin (n - 1),
          (cdf σ ⟨i.1, by omega⟩ * (1 - cdf σ ⟨i.1, by omega⟩)) /
            (cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  let f : State n × Fin n → ℝ := fun p => ((ranksOfState p.1 p.2 - 1 : ℕ) : ℝ)
  have hf_eq : ∀ d : State n, ∀ k : Fin n,
      f (d, k) = ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k.1),
        ((d i + 1 : ℕ) : ℝ) := by
    intro d k
    dsimp only [f]
    rw [ranksOfState_eq, Nat.add_sub_cancel_left, Nat.cast_sum]
  have hf_int_slice : ∀ k : Fin n, Integrable (fun d : State n => f (d, k))
      (stationaryMeasure σ hσ) := by
    intro k
    have : (fun d : State n => f (d, k)) = fun d =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k.1), ((d i + 1 : ℕ) : ℝ) :=
      funext fun d => hf_eq d k
    rw [this]
    exact integrable_finsetSum _ fun i _ => (integral_stationary_increment σ hσ i).1
  have hf_int : Integrable f ((stationaryMeasure σ hσ).prod σ.toMeasure) := by
    rw [integrable_prod_iff' (measurable_of_countable f).aestronglyMeasurable]
    refine ⟨Eventually.of_forall hf_int_slice, ?_⟩
    exact Integrable.of_finite
  have hint_err : Integrable (fun e : ℕ => (e : ℝ)) (stationaryRankErrorMeasure σ hσ) := by
    rw [stationaryRankErrorMeasure_eq_map,
      integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aemeasurable]
    exact hf_int
  refine ⟨hint_err, ?_⟩
  rw [stationaryRankErrorMeasure_eq_map,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  change ∫ p, f p ∂((stationaryMeasure σ hσ).prod σ.toMeasure) = _
  rw [integral_prod_symm f hf_int]
  have hsum_k : ∫ k : Fin n, (∫ d : State n, f (d, k) ∂(stationaryMeasure σ hσ)) ∂σ.toMeasure =
      ∑ k : Fin n, (σ k).toReal * ∫ d : State n, f (d, k) ∂(stationaryMeasure σ hσ) := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k), smul_eq_mul]
  rw [hsum_k]
  have hinner : ∀ k : Fin n,
      ∫ d : State n, f (d, k) ∂(stationaryMeasure σ hσ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k.1),
          cdf σ ⟨i.1, by omega⟩ / (cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    intro k
    have : (fun d : State n => f (d, k)) = fun d =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k.1), ((d i + 1 : ℕ) : ℝ) :=
      funext fun d => hf_eq d k
    rw [this, integral_finsetSum _ fun i _ => (integral_stationary_increment σ hσ i).1]
    exact Finset.sum_congr rfl fun i _ => (integral_stationary_increment σ hσ i).2
  simp_rw [hinner, Finset.mul_sum]
  -- Swap the two finite sums over `k : Fin n` and `i : Fin (n - 1)`
  have hswap :
      ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k.1),
          (σ k).toReal * (cdf σ ⟨i.1, by omega⟩ /
            (cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) =
        ∑ i : Fin (n - 1),
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.1 < k.1), (σ k).toReal) *
            (cdf σ ⟨i.1, by omega⟩ /
              (cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) := by
    simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htail :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.1 < k.1), (σ k).toReal =
        1 - cdf σ ⟨i.1, by omega⟩ := by
    have htot : ∑ k : Fin n, (σ k).toReal = 1 := by
      have h1 : ∑ k : Fin n, σ k = 1 := by simpa [tsum_fintype] using σ.tsum_coe
      have hne : ∀ k ∈ (Finset.univ : Finset (Fin n)), σ k ≠ ⊤ := fun k _ => PMF.apply_ne_top σ k
      rw [← ENNReal.toReal_sum hne, h1, ENNReal.toReal_one]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun k : Fin n => k.1 ≤ i.1) (fun k => (σ k).toReal)
    have hcdf : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1), (σ k).toReal =
        cdf σ ⟨i.1, by omega⟩ := (cdf_eq_sum σ ⟨i.1, by omega⟩).symm
    have hcompl : Finset.univ.filter (fun k : Fin n => ¬ k.1 ≤ i.1) =
        Finset.univ.filter (fun k : Fin n => i.1 < k.1) := by
      ext k; simp [not_le]
    rw [hcdf, hcompl, htot] at hsplit
    linarith
  rw [htail]
  ring

/-- **Corollary `cor:expected-rank-error`** (`main.tex`, lines 206–217):
The step-`s` rank error `E^{(s)}` of a `σ`-MultiQueue with `σ` satisfying `(☆)` converges in total
variation (hence in distribution / pointwise on every event) to `stationaryRankErrorMeasure σ hσ`,
which has finite expectation
`𝔼[E] = ∑_{i=1}^{n-1} σ_{≤ i}(1 - σ_{≤ i}) / (σ_{≤ i} - i/n)`. -/
theorem cor_expected_rank_error {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    Tendsto (fun s => tvDist ((multiQueueMeasure σ).map (fun ω => rankError ω.1 ω.2 s))
        (stationaryRankErrorMeasure σ hσ)) atTop (𝓝 0) ∧
      (∀ A : Set ℕ,
        Tendsto (fun s => ((multiQueueMeasure σ).map (fun ω => rankError ω.1 ω.2 s)).real A)
          atTop (𝓝 ((stationaryRankErrorMeasure σ hσ).real A))) ∧
      Integrable (fun e : ℕ => (e : ℝ)) (stationaryRankErrorMeasure σ hσ) ∧
      ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure σ hσ) =
        ∑ i : Fin (n - 1),
          (cdf σ ⟨i.1, by omega⟩ * (1 - cdf σ ⟨i.1, by omega⟩)) /
            (cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have htv : Tendsto (fun s => tvDist ((multiQueueMeasure σ).map (fun ω => rankError ω.1 ω.2 s))
      (stationaryRankErrorMeasure σ hσ)) atTop (𝓝 0) := by
    have hker := tendsto_tvDist_pow_comp_multiQueueKernel σ hσ (initGapMeasure n)
    refine squeeze_zero (fun _ => tvDist_nonneg) (fun s => ?_) hker
    rw [map_rankError_eq, stationaryRankErrorMeasure_eq_map]
    exact (tvDist_map_le (measurable_of_countable _)).trans tvDist_prod_right_le
  have hpt : ∀ A : Set ℕ,
      Tendsto (fun s => ((multiQueueMeasure σ).map (fun ω => rankError ω.1 ω.2 s)).real A)
        atTop (𝓝 ((stationaryRankErrorMeasure σ hσ).real A)) := by
    intro A
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htv) ε hε] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hs
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist MeasurableSet.of_discrete) hs
  exact ⟨htv, hpt, expected_rank_error_formula σ hσ⟩

end Papers.arxiv_2410_08714
