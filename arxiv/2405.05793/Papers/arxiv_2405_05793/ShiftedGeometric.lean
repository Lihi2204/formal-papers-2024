module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.Probability.Concentration.GeometricSum
public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Shifted Geometric Moments, MGF/CGF, Stochastic Monotonicity, and Chernoff Bounds

This module extends the canonical 1-based shifted geometric distribution
`ProbabilityTheory.shiftedGeometricMeasure` (`PaperLib.Probability.Concentration.GeometricSum`)
with additional results needed for `arXiv:2405.05793v1`:

* second moments / variance (`variance_id_map_cast_shiftedGeometricMeasure`,
  `variance_cast_shiftedGeometricMeasure`),
* full exact-domain exponential integrability, moment-generating function, and cumulant-generating
  function on `(1 - p) * exp t < 1` (`integrableExpSet_id_map_cast_shiftedGeometricMeasure`,
  `mgf_id_map_cast_shiftedGeometricMeasure`, `cgf_id_map_cast_shiftedGeometricMeasure`),
* parameter-antitone first-order stochastic dominance on `ℝ`
  (`isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le`), and
* non-asymptotic and asymptotic two-sided Chernoff bounds, Borel–Cantelli strong-law concentration,
  and prefactor counterexamples.

## Main declarations

* `variance_id_map_cast_shiftedGeometricMeasure`, `variance_cast_shiftedGeometricMeasure`
* `integrable_exp_mul_id_map_cast_shiftedGeometricMeasure_iff`,
  `integrable_exp_mul_cast_shiftedGeometricMeasure_iff`,
  `integrableExpSet_id_map_cast_shiftedGeometricMeasure`,
  `mgf_id_map_cast_shiftedGeometricMeasure`, `cgf_id_map_cast_shiftedGeometricMeasure`
* `isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le`,
  `not_isStochasticallyDominated_shiftedGeometricMeasure_zero`
* `exists_iIndepFun_hasLaw_shiftedGeometricMeasure`,
  `shiftedGeo_chernoff_literal_counterexample`,
  `not_exists_shiftedGeo_sum_chernoff_without_prefactor`, `shiftedGeo_sum_chernoff_two_sided`,
  `shiftedGeo_sum_range_chernoff_two_sided`, `shiftedGeo_sum_chernoff_eventually`,
  `shiftedGeo_sum_range_chernoff_eventually`, `shiftedGeo_sum_eventually_abs_sub_le_ae`,
  `shiftedGeo_sum_range_eventually_abs_sub_le_ae`

## Source correspondence

* `arXiv:2405.05793v1`, `\label{sec:Intro}` (`main.tex`, line 86): variance and full-strip
  MGF/CGF of $\mathrm{Geo}(p)$ (`variance_cast_shiftedGeometricMeasure`,
  `mgf_id_map_cast_shiftedGeometricMeasure`, `cgf_id_map_cast_shiftedGeometricMeasure`).
* `arXiv:2405.05793v1`, `\label{sec:Domination}` (`main.tex`, line 178): stochastic monotonicity
  $\mathrm{Geo}(q) \succeq_{\mathrm{est}} \mathrm{Geo}(p)$ for $0 < q \le p \le 1$, formalized by
  `isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le` (with $q = 0$ boundary
  sharpness in `not_isStochasticallyDominated_shiftedGeometricMeasure_zero`).
* `arXiv:2405.05793v1`, `\label{Prop:LargeDeviationGeoindpendent}` (`main.tex`, lines 228–232) and
  its Borel–Cantelli application (`main.tex`, lines 259, 283): formalized by
  `shiftedGeo_chernoff_literal_counterexample`,
  `not_exists_shiftedGeo_sum_chernoff_without_prefactor`,
  `shiftedGeo_sum_chernoff_two_sided`, `shiftedGeo_sum_range_chernoff_two_sided`,
  `shiftedGeo_sum_chernoff_eventually`, `shiftedGeo_sum_range_chernoff_eventually`,
  `shiftedGeo_sum_eventually_abs_sub_le_ae`, and `shiftedGeo_sum_range_eventually_abs_sub_le_ae`.

## Formalization Notes

* In `arXiv:2405.05793v1`, `\label{Prop:LargeDeviationGeoindpendent}` (`main.tex`, lines 228–232)
  states the two-sided bound $\mathbb{P}(|\sum_{k=1}^n G_k - n/p| > \varepsilon n) \le
  \exp(-n \mathcal{I}(\varepsilon))$ without a factor of $2$ or a large-$n$ threshold $n \ge n_0$.
  The unprefactored all-$n$ inequality fails at $n = 1$ for genuine interior parameters
  $p \in (0, 1)$: for $p = 2/3$ and $\varepsilon = 1/4$, every integer $k \in \mathbb{N}$
  satisfies $|k - 3/2| \ge 1/2 > 1/4$, so the left-hand probability equals $1$ while $\exp(-I) < 1$
  for every $I > 0$ (`shiftedGeo_chernoff_literal_counterexample` and
  `not_exists_shiftedGeo_sum_chernoff_without_prefactor`). The sharp non-asymptotic two-sided bound
  has prefactor $2$ for all $n \in \mathbb{N}$ (`shiftedGeo_sum_chernoff_two_sided`), and holds
  without prefactor for all $n \ge n_0$ (`shiftedGeo_sum_chernoff_eventually`), which suffices for
  every Borel–Cantelli application in the paper (`shiftedGeo_sum_eventually_abs_sub_le_ae`).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

open ProbabilityTheory

/-! ### Variance and Exact-Domain Moment-Generating Function -/

section MomentsAndMGF

private lemma map_cast_shiftedGeometricMeasure_eq_map_add_one (p : unitInterval) :
    (shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ) =
      ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)).map (· + 1) := by
  rw [shiftedGeometricMeasure_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map (measurable_add_const 1) Measurable.of_discrete]
  congr 1
  ext k
  simp [Nat.succ_eq_add_one]

/-- For `p ≠ 0`, the variance of `id` under `(shiftedGeometricMeasure p).map Nat.cast` equals
`(1 - p) / p ^ 2`. -/
theorem variance_id_map_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    variance id ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) =
      (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  rw [map_cast_shiftedGeometricMeasure_eq_map_add_one,
    variance_map aemeasurable_id (measurable_add_const 1).aemeasurable]
  change variance (fun x : ℝ ↦ id x + 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) = _
  rw [variance_add_const aestronglyMeasurable_id 1,
    TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp,
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure zero_le_one
      (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.2.2, one_mul]

/-- For `p ≠ 0`, the variance of `Nat.cast : ℕ → ℝ` under `shiftedGeometricMeasure p` equals
`(1 - p) / p ^ 2`. -/
theorem variance_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    variance (Nat.cast : ℕ → ℝ) (shiftedGeometricMeasure p) = (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  rw [← variance_id_map_cast_shiftedGeometricMeasure hp,
    variance_map aemeasurable_id Measurable.of_discrete.aemeasurable]
  rfl

/-- For `p ≠ 0`, `x ↦ exp (t * x)` is integrable under
`(shiftedGeometricMeasure p).map Nat.cast` if and only if `(1 - p) * exp t < 1`. -/
theorem integrable_exp_mul_id_map_cast_shiftedGeometricMeasure_iff {p : unitInterval} (hp : p ≠ 0)
    (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x))
        ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) ↔
      (1 - (p : ℝ)) * Real.exp t < 1 := by
  rw [map_cast_shiftedGeometricMeasure_eq_map_add_one,
    integrable_map_measure ((measurable_const_mul t).exp.aestronglyMeasurable)
      (measurable_add_const 1).aemeasurable]
  have hfun : ((fun x : ℝ ↦ Real.exp (t * x)) ∘ (· + 1)) =
      fun x : ℝ ↦ Real.exp t * Real.exp (t * x) := by
    ext x
    dsimp only [Function.comp_apply]
    rw [mul_add, mul_one, add_comm, Real.exp_add]
  rw [hfun, integrable_const_mul_iff (Real.exp_pos t).ne'.isUnit,
    TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff hp t]

/-- For `p ≠ 0`, `k ↦ exp (t * (k : ℝ))` is integrable under `shiftedGeometricMeasure p` if and
only if `(1 - p) * exp t < 1`. -/
theorem integrable_exp_mul_cast_shiftedGeometricMeasure_iff {p : unitInterval} (hp : p ≠ 0)
    (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (shiftedGeometricMeasure p) ↔
      (1 - (p : ℝ)) * Real.exp t < 1 := by
  rw [← integrable_exp_mul_id_map_cast_shiftedGeometricMeasure_iff hp t,
    integrable_map_measure ((measurable_const_mul t).exp.aestronglyMeasurable)
      Measurable.of_discrete.aemeasurable]
  rfl

/-- Exact exponential-integrability domain of `(shiftedGeometricMeasure p).map Nat.cast` for
`p ≠ 0`. -/
theorem integrableExpSet_id_map_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    integrableExpSet id ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) =
      {t : ℝ | (1 - (p : ℝ)) * Real.exp t < 1} := by
  ext t
  exact integrable_exp_mul_id_map_cast_shiftedGeometricMeasure_iff hp t

/-- Moment-generating function of `(shiftedGeometricMeasure p).map Nat.cast` for `p ≠ 0` on its
exact domain `(1 - p) * exp t < 1`. -/
theorem mgf_id_map_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) {t : ℝ}
    (ht : (1 - (p : ℝ)) * Real.exp t < 1) :
    mgf id ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      (p : ℝ) * Real.exp t / (1 - (1 - (p : ℝ)) * Real.exp t) := by
  rw [map_cast_shiftedGeometricMeasure_eq_map_add_one,
    congrFun (mgf_id_map (measurable_add_const (1 : ℝ)).aemeasurable) t]
  change mgf (fun x : ℝ ↦ id x + 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) t = _
  rw [mgf_add_const 1, mul_one, TauCeti.Probability.mgf_id_map_cast_geometricMeasure hp ht,
    div_mul_eq_mul_div]

/-- Cumulant-generating function of `(shiftedGeometricMeasure p).map Nat.cast` for `p ≠ 0` on its
exact domain `(1 - p) * exp t < 1`. -/
theorem cgf_id_map_cast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) {t : ℝ}
    (ht : (1 - (p : ℝ)) * Real.exp t < 1) :
    cgf id ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      Real.log ((p : ℝ) * Real.exp t / (1 - (1 - (p : ℝ)) * Real.exp t)) := by
  rw [cgf, mgf_id_map_cast_shiftedGeometricMeasure hp ht]

end MomentsAndMGF

/-! ### Stochastic Monotonicity in the Parameter -/

section StochasticMonotonicity

private lemma map_cast_shiftedGeometricMeasure_Ici_of_le_one (p : unitInterval) {x : ℝ}
    (hx : x ≤ 1) :
    ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) (Ici x) = 1 := by
  rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici,
    ← prob_compl_eq_zero_iff MeasurableSet.of_discrete]
  refine measure_mono_null (fun k hk ↦ ?_) (shiftedGeometricMeasure_singleton_zero p)
  simp only [mem_compl_iff, mem_preimage, mem_Ici, not_le, mem_singleton_iff] at hk ⊢
  have hk1 : (k : ℝ) < ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    exact hk.trans_le hx
  exact Nat.lt_one_iff.mp (Nat.cast_lt.mp hk1)

/-- **Parameter antitonicity of the shifted geometric law in first-order stochastic dominance.**
For `0 < (q : ℝ)` and `q ≤ p` in `unitInterval`, the real pushforward of
`shiftedGeometricMeasure p` is stochastically dominated by the real pushforward of
`shiftedGeometricMeasure q` ($\mathrm{Geo}(q) \succeq_{\mathrm{est}} \mathrm{Geo}(p)$). -/
theorem isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le {p q : unitInterval}
    (hq : 0 < (q : ℝ)) (hqp : q ≤ p) :
    IsStochasticallyDominated ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ))
      ((shiftedGeometricMeasure q).map (Nat.cast : ℕ → ℝ)) := by
  have hq_ne : q ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq)
  have hp_ne : p ≠ 0 :=
    unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp (hq.trans_le hqp))
  rw [isStochasticallyDominated_iff_Ici_le]
  intro x
  by_cases hx : x ≤ 1
  · rw [map_cast_shiftedGeometricMeasure_Ici_of_le_one p hx,
      map_cast_shiftedGeometricMeasure_Ici_of_le_one q hx]
  · push Not at hx
    let m : ℕ := Nat.ceil x
    have hm1 : 1 ≤ m := by
      have hm_pos : 0 < m := Nat.ceil_pos.mpr (zero_lt_one.trans hx)
      omega
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Ici x = {k : ℕ | (m - 1) + 1 ≤ k} := by
      ext k
      simp only [mem_preimage, mem_Ici, mem_ofPred_eq, m]
      rw [Nat.sub_add_cancel hm1, Nat.ceil_le]
    rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici,
      Measure.map_apply Measurable.of_discrete measurableSet_Ici, hpre,
      ← ENNReal.ofReal_toReal (measure_ne_top (shiftedGeometricMeasure p) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (shiftedGeometricMeasure q) _),
      ← measureReal_def, ← measureReal_def,
      shiftedGeometricMeasure_real_Ici hp_ne (m - 1),
      shiftedGeometricMeasure_real_Ici hq_ne (m - 1)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ (m - 1))
    · exact sub_nonneg.mpr p.2.2
    · exact sub_le_sub_left (Subtype.coe_le_coe.mpr hqp) 1

/-- Boundary sharpness for `isStochasticallyDominated_map_cast_shiftedGeometricMeasure_of_le`:
under the totalized convention `shiftedGeometricMeasure 0 = Measure.dirac 1`, `0 < q` cannot be
dropped (`(shiftedGeometricMeasure (1/2)).map Nat.cast` gives `Ici 2` measure `1/2`, whereas
`(shiftedGeometricMeasure 0).map Nat.cast` gives `Ici 2` measure `0`). -/
theorem not_isStochasticallyDominated_shiftedGeometricMeasure_zero :
    ¬ IsStochasticallyDominated
      ((shiftedGeometricMeasure ⟨1 / 2, by norm_num⟩).map (Nat.cast : ℕ → ℝ))
      ((shiftedGeometricMeasure 0).map (Nat.cast : ℕ → ℝ)) := by
  rw [isStochasticallyDominated_iff_Ici_le]
  intro hdom
  have h2 := hdom (2 : ℝ)
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp_ne : p ≠ 0 := by
    intro h
    have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
    norm_num at this
  have hlhs :
      ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) (Ici (2 : ℝ)) =
        ENNReal.ofReal (1 / 2 : ℝ) := by
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Ici (2 : ℝ) = {k : ℕ | 1 + 1 ≤ k} := by
      ext k
      simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
      exact_mod_cast (by omega : 2 ≤ k ↔ 1 + 1 ≤ k)
    rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici, hpre,
      ← ENNReal.ofReal_toReal (measure_ne_top (shiftedGeometricMeasure p) _),
      ← measureReal_def, shiftedGeometricMeasure_real_Ici hp_ne 1]
    norm_num [p]
  have hrhs :
      ((shiftedGeometricMeasure 0).map (Nat.cast : ℕ → ℝ)) (Ici (2 : ℝ)) = 0 := by
    rw [shiftedGeometricMeasure_zero, Measure.map_apply Measurable.of_discrete measurableSet_Ici,
      Measure.dirac_apply' (1 : ℕ) (measurableSet_Ici.preimage Measurable.of_discrete)]
    simp
  change ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) (Ici (2 : ℝ)) ≤ _ at h2
  rw [hlhs, hrhs] at h2
  norm_num at h2

end StochasticMonotonicity

/-! ### Chernoff Large Deviations and Borel–Cantelli Concentration -/

section LargeDeviations

/-- Concrete inhabitation of independent identically distributed `shiftedGeometricMeasure p`
sequences on `ℕ → ℕ` equipped with `Measure.infinitePi`. -/
theorem exists_iIndepFun_hasLaw_shiftedGeometricMeasure (p : unitInterval) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ G : ℕ → Ω → ℕ,
        iIndepFun G P ∧ ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ shiftedGeometricMeasure p
  refine ⟨ℕ → ℕ, inferInstance, P, inferInstance, fun k ω ↦ ω k, ?_, fun k ↦ ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ shiftedGeometricMeasure p) (X := fun _ n ↦ n)
      fun _ ↦ measurable_id
  · exact ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ shiftedGeometricMeasure p) k⟩

/-- **Counterexample to the unprefactored all-`n` two-sided Chernoff bound at `n = 1`.**
For `p = 2/3` and `ε = 1/4`, every `k : ℕ` satisfies `|(k : ℝ) - 1 / p| ≥ 1 / 2 > 1 / 4`, so
`(shiftedGeometricMeasure p).real {k | (1 / 4) * 1 < |k - 1 / p|} = 1 > exp (-1 * I)` for all
`I > 0`. -/
theorem shiftedGeo_chernoff_literal_counterexample :
    let p : unitInterval := ⟨2 / 3, by norm_num⟩
    ∀ I > 0,
      Real.exp (-(1 : ℝ) * I) <
        (shiftedGeometricMeasure p).real {k : ℕ | (1 / 4 : ℝ) * 1 < |(k : ℝ) - 1 / (p : ℝ)|} := by
  dsimp only
  let p : unitInterval := ⟨2 / 3, by norm_num⟩
  have hp_val : (p : ℝ) = 2 / 3 := rfl
  have hset : {k : ℕ | (1 / 4 : ℝ) * 1 < |(k : ℝ) - 1 / (p : ℝ)|} = univ := by
    ext k
    simp only [hp_val, mem_ofPred_eq, mem_univ, iff_true]
    rcases le_or_gt k 1 with hk | hk
    · have hk_real : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      have hneg : (k : ℝ) - 1 / (2 / 3 : ℝ) < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
    · have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpos : 0 ≤ (k : ℝ) - 1 / (2 / 3 : ℝ) := by linarith
      rw [abs_of_nonneg hpos]
      linarith
  intro I hI
  rw [hset, probReal_univ]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Full i.i.d.-sequence refutation of the unprefactored all-`n` (`n ≥ 1`) two-sided Chernoff
inequality on a genuine probability space with `p = 2/3 ∈ (0, 1)` and `ε = 1/4 > 0`. -/
theorem not_exists_shiftedGeo_sum_chernoff_without_prefactor :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (p : unitInterval) (G : ℕ → Ω → ℕ) (ε : ℝ),
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < ε ∧
      iIndepFun G P ∧ (∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P) ∧
      ¬ ∃ I > 0, ∀ n : ℕ, 1 ≤ n →
        P.real {ω | ε * (n : ℝ) <
          |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - (n : ℝ) / (p : ℝ)|} ≤
          Real.exp (-(n : ℝ) * I) := by
  let p : unitInterval := ⟨2 / 3, by norm_num⟩
  obtain ⟨Ω, mΩ, P, hP, G, hindep, hlaw⟩ := exists_iIndepFun_hasLaw_shiftedGeometricMeasure p
  refine ⟨Ω, mΩ, P, hP, p, G, 1 / 4, by norm_num [p], by norm_num [p], by norm_num,
    hindep, hlaw, ?_⟩
  rintro ⟨I, hI, hbound⟩
  have h1 := hbound 1 le_rfl
  have heq : {ω : Ω | (1 / 4 : ℝ) * ((1 : ℕ) : ℝ) <
      |∑ k ∈ Finset.Icc (1 : ℕ) 1, (G k ω : ℝ) - ((1 : ℕ) : ℝ) / (p : ℝ)|} =
      {ω : Ω | (1 / 4 : ℝ) * 1 < |(G 1 ω : ℝ) - 1 / (p : ℝ)|} := by
    ext ω
    simp
  rw [heq, (hlaw 1).measureReal_eq
    (p := fun k : ℕ ↦ (1 / 4 : ℝ) * 1 < |(k : ℝ) - 1 / (p : ℝ)|) MeasurableSet.of_discrete] at h1
  exact (not_lt_of_ge h1) (by simpa [p] using shiftedGeo_chernoff_literal_counterexample I hI)

private lemma zero_mem_interior_integrableExpSet_shiftedGeometricMeasure {p : unitInterval}
    (hp : p ≠ 0) :
    (0 : ℝ) ∈
      interior (integrableExpSet id ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ))) := by
  rw [integrableExpSet_id_map_cast_shiftedGeometricMeasure hp]
  have hopen : IsOpen {t : ℝ | (1 - (p : ℝ)) * Real.exp t < 1} :=
    isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  rw [hopen.interior_eq]
  simp only [mem_ofPred_eq, Real.exp_zero, mul_one, sub_lt_self_iff]
  exact unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)

private lemma exists_shiftedGeo_cgf_tilt_rate {p : unitInterval} (hp : p ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    let μ := (shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)
    ∃ s > 0, ∃ I > 0,
      s ∈ integrableExpSet id μ ∧ (-s) ∈ integrableExpSet id μ ∧
      -s * (1 / (p : ℝ) + ε) + cgf id μ s ≤ -I ∧
      s * (1 / (p : ℝ) - ε) + cgf id μ (-s) ≤ -I := by
  dsimp only
  set μ : Measure ℝ := (shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) :=
    zero_mem_interior_integrableExpSet_shiftedGeometricMeasure hp
  have hderiv : HasDerivAt (cgf id μ) (1 / (p : ℝ)) 0 := by
    have hd := (analyticAt_cgf h0).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0, probReal_univ, div_one,
      show μ[id] = 1 / (p : ℝ) from integral_id_map_cast_shiftedGeometricMeasure hp] at hd
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t ∈ integrableExpSet id μ ∧ |t⁻¹ * cgf id μ t - 1 / (p : ℝ)| < ε / 2 := by
    filter_upwards [nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp h0),
      Metric.tendsto_nhds.mp (by simpa using hderiv.tendsto_slope_zero) (ε / 2) (half_pos hε)]
      with t ht1 ht2
    exact ⟨ht1, by simpa [Real.dist_eq] using ht2⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_spec⟩ := hev
  let s : ℝ := δ / 2
  have hs_pos : 0 < s := half_pos hδ
  obtain ⟨hs_mem, hs_sl⟩ := hδ_spec (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact half_lt_self hδ) hs_pos.ne'
  obtain ⟨hns_mem, hns_sl⟩ := hδ_spec (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]
    exact half_lt_self hδ) (neg_ne_zero.mpr hs_pos.ne')
  have hs_upper : cgf id μ s - s / (p : ℝ) < ε / 2 * s := by
    have hmul := mul_lt_mul_of_pos_right (abs_lt.mp hs_sl).2 hs_pos
    have hid : (s⁻¹ * cgf id μ s - 1 / (p : ℝ)) * s = cgf id μ s - s / (p : ℝ) := by
      field_simp [hs_pos.ne']
    linarith
  have hns_upper : cgf id μ (-s) + s / (p : ℝ) < ε / 2 * s := by
    have hmul := mul_lt_mul_of_pos_right (abs_lt.mp hns_sl).1 hs_pos
    have hid : ((-s)⁻¹ * cgf id μ (-s) - 1 / (p : ℝ)) * s = -cgf id μ (-s) - s / (p : ℝ) := by
      field_simp [hs_pos.ne']
    linarith
  refine ⟨s, hs_pos, ε * s / 2, by positivity, hs_mem, hns_mem, ?_, ?_⟩
  · have hlin : -s * (1 / (p : ℝ) + ε) = -(s / (p : ℝ)) - ε * s := by ring
    linarith
  · have hlin : s * (1 / (p : ℝ) - ε) = s / (p : ℝ) - ε * s := by ring
    linarith

private lemma shiftedGeo_finset_sum_chernoff_two_sided {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0)
    {G : ℕ → Ω → ℕ} (hindep : iIndepFun G P)
    (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P) {ε : ℝ} (hε : 0 < ε) :
    ∃ I > 0, ∀ F : Finset ℕ,
      P.real {ω | ε * (F.card : ℝ) < |∑ k ∈ F, (G k ω : ℝ) - (F.card : ℝ) / (p : ℝ)|} ≤
        2 * Real.exp (-(F.card : ℝ) * I) := by
  let μ : Measure ℝ := (shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)
  let X : ℕ → Ω → ℝ := fun k ω ↦ (G k ω : ℝ)
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  have hlawX : ∀ k, HasLaw (X k) μ P := fun k ↦
    (hasLaw_map Measurable.of_discrete.aemeasurable).fun_comp (hlaw k)
  have hmeasX : ∀ k, AEMeasurable (X k) P := fun k ↦ (hlawX k).aemeasurable
  obtain ⟨s, hs_pos, I, hI_pos, hs_mem, hns_mem, hrate_pos, hrate_neg⟩ :=
    exists_shiftedGeo_cgf_tilt_rate hp hε
  refine ⟨I, hI_pos, fun F ↦ ?_⟩
  have hcgf_sum : ∀ t ∈ integrableExpSet id μ,
      Integrable (fun ω ↦ Real.exp (t * (∑ k ∈ F, X k) ω)) P ∧
      cgf (∑ k ∈ F, X k) P t = (F.card : ℝ) * cgf id μ t := by
    intro t ht
    have hint_k : ∀ k ∈ F, Integrable (fun ω ↦ Real.exp (t * X k ω)) P := fun k _ ↦
      (hlawX k).integrable_fun_comp ht
    have hsum_int : Integrable (fun ω ↦ Real.exp (t * (∑ k ∈ F, X k) ω)) P := by
      rw [← mgf_pos_iff, hindepX.mgf_sum₀ hmeasX F]
      exact Finset.prod_pos fun k hk ↦ mgf_pos (hint_k k hk)
    have hcgf_k : ∀ k, cgf (X k) P t = cgf id μ t := fun k ↦ by
      rw [cgf, cgf, ← mgf_id_map (hlawX k).aemeasurable, (hlawX k).map_eq]
    refine ⟨hsum_int, ?_⟩
    rw [hindepX.cgf_sum₀ hmeasX hint_k, Finset.sum_congr rfl fun k _ ↦ hcgf_k k,
      Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hint_pos, hcgf_pos⟩ := hcgf_sum s hs_mem
  obtain ⟨hint_neg, hcgf_neg⟩ := hcgf_sum (-s) hns_mem
  let A : Set Ω := {ω | ε * (F.card : ℝ) < |∑ k ∈ F, X k ω - (F.card : ℝ) / (p : ℝ)|}
  let Apos : Set Ω := {ω | (F.card : ℝ) * (1 / (p : ℝ) + ε) ≤ (∑ k ∈ F, X k) ω}
  let Aneg : Set Ω := {ω | (∑ k ∈ F, X k) ω ≤ (F.card : ℝ) * (1 / (p : ℝ) - ε)}
  have hsub : A ⊆ Apos ∪ Aneg := by
    intro ω hω
    simp only [A, Apos, Aneg, mem_ofPred_eq, mem_union, Finset.sum_apply, lt_abs, neg_sub] at hω ⊢
    rcases hω with h1 | h2
    · left
      linarith [show (F.card : ℝ) * (1 / (p : ℝ) + ε) = (F.card : ℝ) / (p : ℝ) + ε * (F.card : ℝ)
        by ring]
    · right
      linarith [show (F.card : ℝ) * (1 / (p : ℝ) - ε) = (F.card : ℝ) / (p : ℝ) - ε * (F.card : ℝ)
        by ring]
  have hpos_bound : P.real Apos ≤ Real.exp (-(F.card : ℝ) * I) := by
    refine (measure_ge_le_exp_cgf ((F.card : ℝ) * (1 / (p : ℝ) + ε)) hs_pos.le hint_pos).trans ?_
    rw [hcgf_pos, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hrate_pos (Nat.cast_nonneg F.card)
    linarith
  have hneg_bound : P.real Aneg ≤ Real.exp (-(F.card : ℝ) * I) := by
    refine (measure_le_le_exp_cgf ((F.card : ℝ) * (1 / (p : ℝ) - ε))
      (neg_nonpos.mpr hs_pos.le) hint_neg).trans ?_
    rw [hcgf_neg, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hrate_neg (Nat.cast_nonneg F.card)
    linarith
  calc P.real A ≤ P.real (Apos ∪ Aneg) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real Apos + P.real Aneg := measureReal_union_le Apos Aneg
    _ ≤ Real.exp (-(F.card : ℝ) * I) + Real.exp (-(F.card : ℝ) * I) :=
        add_le_add hpos_bound hneg_bound
    _ = 2 * Real.exp (-(F.card : ℝ) * I) := (two_mul _).symm

/-- **Non-asymptotic two-sided Chernoff bound (`Finset.Icc 1 n`).**
For an independent sequence `G` of `shiftedGeometricMeasure p` random variables (`p ≠ 0`) and
`ε > 0`, there exists `I > 0` such that for all `n : ℕ`,
`P.real {ω | ε * n < |∑ k ∈ Finset.Icc 1 n, G k ω - n / p|} ≤ 2 * exp (-n * I)`. -/
theorem shiftedGeo_sum_chernoff_two_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G P) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I > 0, ∀ n : ℕ,
      P.real {ω | ε * (n : ℝ) < |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - (n : ℝ) / (p : ℝ)|} ≤
        2 * Real.exp (-(n : ℝ) * I) := by
  obtain ⟨I, hI, hF⟩ := shiftedGeo_finset_sum_chernoff_two_sided hp hindep hlaw hε
  refine ⟨I, hI, fun n ↦ ?_⟩
  have hcard : (Finset.Icc 1 n).card = n := by simp
  simpa only [hcard] using hF (Finset.Icc 1 n)

/-- **Non-asymptotic two-sided Chernoff bound (`Finset.range n`).**
For an independent sequence `G` of `shiftedGeometricMeasure p` random variables (`p ≠ 0`) and
`ε > 0`, there exists `I > 0` such that for all `n : ℕ`,
`P.real {ω | ε * n < |∑ k ∈ Finset.range n, G k ω - n / p|} ≤ 2 * exp (-n * I)`. -/
theorem shiftedGeo_sum_range_chernoff_two_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G P) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I > 0, ∀ n : ℕ,
      P.real {ω | ε * (n : ℝ) < |∑ k ∈ Finset.range n, (G k ω : ℝ) - (n : ℝ) / (p : ℝ)|} ≤
        2 * Real.exp (-(n : ℝ) * I) := by
  obtain ⟨I, hI, hF⟩ := shiftedGeo_finset_sum_chernoff_two_sided hp hindep hlaw hε
  refine ⟨I, hI, fun n ↦ ?_⟩
  simpa only [Finset.card_range] using hF (Finset.range n)

private lemma absorb_two_prefactor_eventually {a : ℕ → ℝ} {I₀ : ℝ} (hI₀ : 0 < I₀)
    (ha : ∀ n : ℕ, a n ≤ 2 * Real.exp (-(n : ℝ) * I₀)) :
    ∃ I > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, a n ≤ Real.exp (-(n : ℝ) * I) := by
  let I : ℝ := I₀ / 2
  have hI : 0 < I := half_pos hI₀
  let n₀ : ℕ := Nat.ceil (Real.log 2 / I)
  refine ⟨I, hI, n₀, fun n hn ↦ (ha n).trans ?_⟩
  have hlog : Real.log 2 ≤ (n : ℝ) * I := by
    rw [← div_le_iff₀ hI]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : (2 : ℝ) ≤ Real.exp ((n : ℝ) * I) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hlog
  calc 2 * Real.exp (-(n : ℝ) * I₀)
      ≤ Real.exp ((n : ℝ) * I) * Real.exp (-(n : ℝ) * I₀) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * I + -(n : ℝ) * I₀) := (Real.exp_add _ _).symm
    _ = Real.exp (-(n : ℝ) * I) := by
        congr 1
        dsimp only [I]
        ring

/-- **Eventual prefactor-free two-sided Chernoff bound (`Finset.Icc 1 n`).**
For an independent sequence `G` of `shiftedGeometricMeasure p` random variables (`p ≠ 0`) and
`ε > 0`, there exist `I > 0` and `n₀ : ℕ` such that for all `n ≥ n₀`,
`P.real {ω | ε * n < |∑ k ∈ Finset.Icc 1 n, G k ω - n / p|} ≤ exp (-n * I)`. -/
theorem shiftedGeo_sum_chernoff_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G P) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      P.real {ω | ε * (n : ℝ) < |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - (n : ℝ) / (p : ℝ)|} ≤
        Real.exp (-(n : ℝ) * I) := by
  obtain ⟨I₀, hI₀, hbound⟩ := shiftedGeo_sum_chernoff_two_sided hp hindep hlaw hε
  exact absorb_two_prefactor_eventually hI₀ hbound

/-- **Eventual prefactor-free two-sided Chernoff bound (`Finset.range n`).**
For an independent sequence `G` of `shiftedGeometricMeasure p` random variables (`p ≠ 0`) and
`ε > 0`, there exist `I > 0` and `n₀ : ℕ` such that for all `n ≥ n₀`,
`P.real {ω | ε * n < |∑ k ∈ Finset.range n, G k ω - n / p|} ≤ exp (-n * I)`. -/
theorem shiftedGeo_sum_range_chernoff_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G P) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      P.real {ω | ε * (n : ℝ) < |∑ k ∈ Finset.range n, (G k ω : ℝ) - (n : ℝ) / (p : ℝ)|} ≤
        Real.exp (-(n : ℝ) * I) := by
  obtain ⟨I₀, hI₀, hbound⟩ := shiftedGeo_sum_range_chernoff_two_sided hp hindep hlaw hε
  exact absorb_two_prefactor_eventually hI₀ hbound

private lemma ae_eventually_not_of_measureReal_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} {I : ℝ} (hI : 0 < I)
    (hE : ∀ n : ℕ, P.real (E n) ≤ 2 * Real.exp (-(n : ℝ) * I)) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n > n₀, ω ∉ E n := by
  have hsum_real : Summable fun n : ℕ ↦ 2 * Real.exp (-I) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos (-I)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hI))).mul_left 2
  have hle : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (2 * Real.exp (-I) ^ n) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (E n)), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ((hE n).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  have hne_top : (∑' n : ℕ, P (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hne_top] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨n₀, hn₀⟩ := hω
  exact ⟨n₀, fun n hn ↦ hn₀ n hn.le⟩

/-- **Borel–Cantelli strong-law concentration (`Finset.Icc 1 n`).**
For an independent sequence `G` of `shiftedGeometricMeasure p` random variables (`p ≠ 0`) and
`ε > 0`, almost surely there exists `n₀ : ℕ` such that for all `n > n₀`,
`|∑ k ∈ Finset.Icc 1 n, G k ω - n / p| ≤ ε * n`. -/
theorem shiftedGeo_sum_eventually_abs_sub_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G P) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n > n₀,
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - (n : ℝ) / (p : ℝ)| ≤ ε * (n : ℝ) := by
  obtain ⟨I, hI, hbound⟩ := shiftedGeo_sum_chernoff_two_sided hp hindep hlaw hε
  filter_upwards [ae_eventually_not_of_measureReal_exp_bound hI hbound] with ω ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn ↦ not_lt.mp (hn₀ n hn)⟩

/-- **Borel–Cantelli strong-law concentration (`Finset.range n`).**
For an independent sequence `G` of `shiftedGeometricMeasure p` random variables (`p ≠ 0`) and
`ε > 0`, almost surely there exists `n₀ : ℕ` such that for all `n > n₀`,
`|∑ k ∈ Finset.range n, G k ω - n / p| ≤ ε * n`. -/
theorem shiftedGeo_sum_range_eventually_abs_sub_le_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G P) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure p) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n > n₀,
      |∑ k ∈ Finset.range n, (G k ω : ℝ) - (n : ℝ) / (p : ℝ)| ≤ ε * (n : ℝ) := by
  obtain ⟨I, hI, hbound⟩ := shiftedGeo_sum_range_chernoff_two_sided hp hindep hlaw hε
  filter_upwards [ae_eventually_not_of_measureReal_exp_bound hI hbound] with ω ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn ↦ not_lt.mp (hn₀ n hn)⟩

end LargeDeviations

end Papers.arxiv_2405_05793
