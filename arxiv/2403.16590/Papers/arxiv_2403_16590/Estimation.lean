module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Frechet
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2403_16590.ExtremalDependence
public import Papers.arxiv_2403_16590.ExtremalIndex
public import Papers.arxiv_2403_16590.Parameterization
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Pareto.Quantile
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Quantile

/-!
# Generalized Moments Inference, Marginal Pareto Tail, and Probability Integral Transform

Formalization of Sections 5.2, 5.3, and 6 (`arXiv:2403.16590`,
`arXiv:2403.16590v1`): empirical extremal estimators `empiricalExtremalIndex` and
`empiricalChi`, lag schedule `momentLagSchedule`, generalized moments objective
`genMomentsObjective` (Eqs. (5.4)–(5.5)), Thames weight balance and `(2, 0)` lags, Pareto upper
tail survival and MLE optimality (`paretoExceedanceProp`, `paretoTailShapeEst`) connected to
`ProbabilityTheory.hillEstimator` and `ProbabilityTheory.paretoMeasure`, combined marginal CDF
`combinedMarginalCdf`, Fréchet/Gumbel probability integral transform `frechetPit`, Pareto quantile
back-transform `paretoTailQuantile`, and counterexamples for both Section 5.3 errata.

All results are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata
* `Sections/inference.tex` (§5.2, Eqs. (5.4)–(5.5), L68–89): `empiricalExtremalIndex`,
  `empiricalChi`, `momentLagSchedule`, `genMomentsObjective`, nonnegativity, zero-attainment,
  and non-uniqueness in `Θ̃_{p,q}`.
* `Sections/inference.tex` (§5.3, Eq. (5.6), L95–116): `paretoExceedanceProp`,
  `paretoTailShapeEst`, `inv_paretoTailShapeEst_eq_hillEstimator`,
  `bernoulliExceedanceLogLik_le_mle`, `paretoExceedanceLogLik_le_mle`, `combinedMarginalCdf`,
  `frechetPit`, `paretoTailQuantile`.
* `Sections/illustration.tex` (§6, L1, L3, L13): `thamesMomentWeight_mem_Ioo_and_balance`,
  `momentLagSchedule_thames_two_zero`, `thames_marginal_estimates_and_quantile_erratum`.
* Erratum (`Sections/inference.tex` L98, L109–112): choosing `u_M` within the sample with strict
  exceedances creates a jump discontinuity (`not_continuousAt_combinedMarginalCdf_of_mem_range`,
  `counterexample_combinedMarginalCdf_discontinuous`); continuity holds iff `u_M ∉ Set.range y`.
* Erratum (`Sections/inference.tex` L115): Pareto back-transform domain is `1 - d ≤ v < 1`, not
  `d ≤ v < 1` (`paretoTailQuantile_at_exceedProp_lt`,
  `thames_marginal_estimates_and_quantile_erratum`). See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Empirical Extremal Estimators, Lag Schedule, and Generalized Moments -/

section GeneralizedMoments

/-- Empirical O'Brien / runs extremal index estimator `θ̂(u)` for sample `x : Fin n → ℝ`,
run length `r : ℕ`, and threshold `u : ℝ`. Returns `0` when no exceedances with index
`t + r < n` occur. -/
noncomputable def empiricalExtremalIndex {n : ℕ} (x : Fin n → ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  let exc := Finset.univ.filter fun t : Fin n ↦ t.1 + r < n ∧ u < x t
  let iso := exc.filter fun t : Fin n ↦
    ∀ k : Fin r, if h : t.1 + k.1 + 1 < n then x ⟨t.1 + k.1 + 1, h⟩ ≤ u else False
  (iso.card : ℝ) / (exc.card : ℝ)

/-- Definitional unfolding of `empiricalExtremalIndex`. -/
theorem empiricalExtremalIndex_def {n : ℕ} (x : Fin n → ℝ) (r : ℕ) (u : ℝ) :
    empiricalExtremalIndex x r u =
      ((Finset.univ.filter fun t : Fin n ↦ t.1 + r < n ∧ u < x t).filter fun t : Fin n ↦
        ∀ k : Fin r,
          if h : t.1 + k.1 + 1 < n then x ⟨t.1 + k.1 + 1, h⟩ ≤ u else False).card /
        ((Finset.univ.filter fun t : Fin n ↦ t.1 + r < n ∧ u < x t).card : ℝ) := by rfl

/-- Nonnegativity `0 ≤ empiricalExtremalIndex x r u`. -/
theorem empiricalExtremalIndex_nonneg {n : ℕ} (x : Fin n → ℝ) (r : ℕ) (u : ℝ) :
    0 ≤ empiricalExtremalIndex x r u := by
  rw [empiricalExtremalIndex_def]; positivity

/-- Upper bound `empiricalExtremalIndex x r u ≤ 1`. -/
theorem empiricalExtremalIndex_le_one {n : ℕ} (x : Fin n → ℝ) (r : ℕ) (u : ℝ) :
    empiricalExtremalIndex x r u ≤ 1 := by
  rw [empiricalExtremalIndex_def]
  have hle : ((Finset.univ.filter fun t : Fin n ↦ t.1 + r < n ∧ u < x t).filter
        fun t : Fin n ↦ ∀ k : Fin r,
          if h : t.1 + k.1 + 1 < n then x ⟨t.1 + k.1 + 1, h⟩ ≤ u else False).card ≤
      (Finset.univ.filter fun t : Fin n ↦ t.1 + r < n ∧ u < x t).card :=
    Finset.card_filter_le _ _
  rcases Nat.eq_zero_or_pos
      (Finset.univ.filter fun t : Fin n ↦ t.1 + r < n ∧ u < x t).card with hc | hc
  · rw [hc, Nat.cast_zero, div_zero]; exact zero_le_one
  · exact (div_le_one (Nat.cast_pos.mpr hc)).mpr (Nat.cast_le.mpr hle)

/-- For run length `r = 0` (`p_n = 1` in `Sections/sim.tex` L43), `empiricalExtremalIndex` equals
`1` whenever at least one sample exceedance `u < x t` occurs. -/
theorem empiricalExtremalIndex_zero_eq_one {n : ℕ} {x : Fin n → ℝ} {u : ℝ}
    (hex : ∃ t : Fin n, u < x t) :
    empiricalExtremalIndex x 0 u = 1 := by
  rw [empiricalExtremalIndex_def]
  have hsub : (Finset.univ.filter fun t : Fin n ↦ t.1 + 0 < n ∧ u < x t).filter
        (fun t : Fin n ↦ ∀ k : Fin 0,
          if h : t.1 + k.1 + 1 < n then x ⟨t.1 + k.1 + 1, h⟩ ≤ u else False) =
      Finset.univ.filter fun t : Fin n ↦ t.1 + 0 < n ∧ u < x t :=
    Finset.filter_true_of_mem fun _ _ k ↦ Fin.elim0 k
  obtain ⟨t, ht⟩ := hex
  have hpos : (0 : ℝ) < (Finset.univ.filter fun t : Fin n ↦ t.1 + 0 < n ∧ u < x t).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ t, by simp, ht⟩⟩)
  rw [hsub, div_self hpos.ne']

/-- Empirical conditional exceedance estimator `χ̂_κ(u)` for lag `κ : ℕ` and threshold `u : ℝ`.
Returns `0` when no exceedances with `t + κ < n` occur. -/
noncomputable def empiricalChi {n : ℕ} (x : Fin n → ℝ) (κ : ℕ) (u : ℝ) : ℝ :=
  let exc := Finset.univ.filter fun t : Fin n ↦ t.1 + κ < n ∧ u < x t
  let both := exc.filter fun t : Fin n ↦
    if h : t.1 + κ < n then u < x ⟨t.1 + κ, h⟩ else False
  (both.card : ℝ) / (exc.card : ℝ)

/-- Definitional unfolding of `empiricalChi`. -/
theorem empiricalChi_def {n : ℕ} (x : Fin n → ℝ) (κ : ℕ) (u : ℝ) :
    empiricalChi x κ u =
      ((Finset.univ.filter fun t : Fin n ↦ t.1 + κ < n ∧ u < x t).filter fun t : Fin n ↦
        if h : t.1 + κ < n then u < x ⟨t.1 + κ, h⟩ else False).card /
        ((Finset.univ.filter fun t : Fin n ↦ t.1 + κ < n ∧ u < x t).card : ℝ) := by rfl

/-- Nonnegativity `0 ≤ empiricalChi x κ u`. -/
theorem empiricalChi_nonneg {n : ℕ} (x : Fin n → ℝ) (κ : ℕ) (u : ℝ) :
    0 ≤ empiricalChi x κ u := by
  rw [empiricalChi_def]; positivity

/-- Upper bound `empiricalChi x κ u ≤ 1`. -/
theorem empiricalChi_le_one {n : ℕ} (x : Fin n → ℝ) (κ : ℕ) (u : ℝ) :
    empiricalChi x κ u ≤ 1 := by
  rw [empiricalChi_def]
  have hle : ((Finset.univ.filter fun t : Fin n ↦ t.1 + κ < n ∧ u < x t).filter
        fun t : Fin n ↦ if h : t.1 + κ < n then u < x ⟨t.1 + κ, h⟩ else False).card ≤
      (Finset.univ.filter fun t : Fin n ↦ t.1 + κ < n ∧ u < x t).card :=
    Finset.card_filter_le _ _
  rcases Nat.eq_zero_or_pos
      (Finset.univ.filter fun t : Fin n ↦ t.1 + κ < n ∧ u < x t).card with hc | hc
  · rw [hc, Nat.cast_zero, div_zero]; exact zero_le_one
  · exact (div_le_one (Nat.cast_pos.mpr hc)).mpr (Nat.cast_le.mpr hle)

/-- Lag-`0` empirical dependence `empiricalChi x 0 u = 1` when an exceedance occurs. -/
theorem empiricalChi_zero_eq_one {n : ℕ} {x : Fin n → ℝ} {u : ℝ} (hex : ∃ t : Fin n, u < x t) :
    empiricalChi x 0 u = 1 := by
  rw [empiricalChi_def]
  have hsub : (Finset.univ.filter fun t : Fin n ↦ t.1 + 0 < n ∧ u < x t).filter
        (fun t : Fin n ↦ if h : t.1 + 0 < n then u < x ⟨t.1 + 0, h⟩ else False) =
      Finset.univ.filter fun t : Fin n ↦ t.1 + 0 < n ∧ u < x t := by
    refine Finset.filter_true_of_mem fun t ht ↦ ?_
    obtain ⟨_, htn, hxu⟩ := Finset.mem_filter.mp ht
    rw [dite_eq_left htn]; simpa using hxu
  obtain ⟨t, ht⟩ := hex
  have hpos : (0 : ℝ) < (Finset.univ.filter fun t : Fin n ↦ t.1 + 0 < n ∧ u < x t).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ t, by simp, ht⟩⟩)
  rw [hsub, div_self hpos.ne']

/-- Equispaced lag schedule `T_m` in Eq. (5.4) (`Sections/inference.tex` L72–79), using `0`-based
index `m : Fin (p + q + 2)` (`0` for `θ`, `1` for `χ_1`, `2 .. p+q` for `⌊T(m-1)/(p+q)⌋`,
`p+q+1` for `χ_T`). -/
def momentLagSchedule (p q T : ℕ) (m : Fin (p + q + 2)) : ℕ :=
  if m.1 ≤ 1 then m.1
  else if m.1 + 1 < p + q + 2 then (T * (m.1 - 1)) / (p + q)
  else T

/-- Definitional unfolding of `momentLagSchedule`. -/
theorem momentLagSchedule_def (p q T : ℕ) (m : Fin (p + q + 2)) :
    momentLagSchedule p q T m =
      if m.1 ≤ 1 then m.1
      else if m.1 + 1 < p + q + 2 then (T * (m.1 - 1)) / (p + q)
      else T := by rfl

/-- At `m = 1`, `momentLagSchedule` selects lag `1`. -/
@[simp] theorem momentLagSchedule_one (p q T : ℕ) :
    momentLagSchedule p q T 1 = 1 := by
  rw [momentLagSchedule_def]; simp

/-- At the last index `m = p + q + 1`, `momentLagSchedule` selects `T`. -/
@[simp] theorem momentLagSchedule_last {p : ℕ} (hp : 1 ≤ p) (q T : ℕ) :
    momentLagSchedule p q T ⟨p + q + 1, by omega⟩ = T := by
  rw [momentLagSchedule_def]
  have h1 : ¬ (p + q + 1 ≤ 1) := by omega
  simp [h1]

/-- Every lag for `1 ≤ m` lies in `[1, T]` whenever `1 ≤ p` and `p + q ≤ T`. -/
theorem one_le_momentLagSchedule_and_le {p q T : ℕ} (hp : 1 ≤ p) (hT : p + q ≤ T)
    {m : Fin (p + q + 2)} (hm : 1 ≤ m.1) :
    1 ≤ momentLagSchedule p q T m ∧ momentLagSchedule p q T m ≤ T := by
  rw [momentLagSchedule_def]
  split_ifs with h1 h2
  · have hm1 : m.1 = 1 := by omega
    rw [hm1]; exact ⟨le_rfl, by omega⟩
  · have hpos : 0 < p + q := by omega
    have hm_ge : 1 ≤ m.1 - 1 := by omega
    have hmul : p + q ≤ T * (m.1 - 1) := (Nat.le_mul_of_pos_right T hm_ge).trans' hT
    have hlo : 1 ≤ (T * (m.1 - 1)) / (p + q) := (Nat.le_div_iff_mul_le hpos).mpr (by simpa)
    have hm_le : m.1 - 1 ≤ p + q := by omega
    have hhi : (T * (m.1 - 1)) / (p + q) ≤ T :=
      Nat.div_le_of_le_mul ((Nat.mul_le_mul_left T hm_le).trans_eq (Nat.mul_comm T (p + q)))
    exact ⟨hlo, hhi⟩
  · exact ⟨by omega, le_rfl⟩

/-- `momentLagSchedule` is nondecreasing on `{m : Fin (p + q + 2) | 1 ≤ m.1}` when `p + q ≤ T`. -/
theorem monotoneOn_momentLagSchedule {p q T : ℕ} (hT : p + q ≤ T) :
    MonotoneOn (momentLagSchedule p q T) {m : Fin (p + q + 2) | 1 ≤ m.1} := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Fin.le_def.mp hab) with heq | hlt
  · exact (Fin.ext heq ▸ le_rfl)
  · rw [momentLagSchedule_def, momentLagSchedule_def]
    have ha1 : 1 ≤ a.1 := ha
    have hb1 : ¬ b.1 ≤ 1 := by omega
    have hb_ge1 : (1 : ℕ) ≤ (T * (b.1 - 1)) / (p + q) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p + q)).mpr
        (by simpa using hT.trans (Nat.le_mul_of_pos_right T (by omega : 0 < b.1 - 1)))
    split_ifs with ha_le1 ha_lt hb_lt
    · have ha_eq : a.1 = 1 := by omega
      rw [ha_eq]; exact hb_ge1
    · exact (by omega : a.1 ≤ T)
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left T (by omega))
    · exact Nat.div_le_of_le_mul
        ((Nat.mul_le_mul_left T (by omega : a.1 - 1 ≤ p + q)).trans_eq (Nat.mul_comm T (p + q)))
    · omega
    · exact le_rfl

/-- Thames `(p, q) = (2, 0), T = 14` illustration (`Sections/illustration.tex` L13): the
dependence moments evaluate `χ_κ` at lags `1, 7, 14`. -/
theorem momentLagSchedule_thames_two_zero :
    momentLagSchedule 2 0 14 ⟨1, by omega⟩ = 1 ∧
      momentLagSchedule 2 0 14 ⟨2, by omega⟩ = 7 ∧
      momentLagSchedule 2 0 14 ⟨3, by omega⟩ = 14 := by
  refine ⟨?_, ?_, momentLagSchedule_last (by omega : 1 ≤ 2) 0 14⟩
  · rw [Fin.mk_one]; exact momentLagSchedule_one 2 0 14
  · rw [momentLagSchedule_def]; decide

/-- Empirical extremal moments `M̂_m` of Eq. (5.4) (`Sections/inference.tex` L72–78). -/
noncomputable def empiricalExtremalMoments {n : ℕ} (x : Fin n → ℝ) (r : ℕ) (u : ℝ)
    (p q T : ℕ) (m : Fin (p + q + 2)) : ℝ :=
  if m.1 = 0 then empiricalExtremalIndex x r u else empiricalChi x (momentLagSchedule p q T m) u

/-- Theoretical `Max-ARMA(p, q)` extremal moments `M_m` (`Sections/inference.tex` L79). -/
noncomputable def maxArmaExtremalMoments {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (T : ℕ) (m : Fin (p + q + 2)) : ℝ :=
  if m.1 = 0 then extremalIndexParam hp α β else chiParam hp α β (momentLagSchedule p q T m : ℤ)

/-- Every theoretical moment `maxArmaExtremalMoments` lies in `[0, 1]` under stationarity. -/
theorem maxArmaExtremalMoments_mem_Icc {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (T : ℕ)
    (m : Fin (p + q + 2)) :
    maxArmaExtremalMoments hp α β T m ∈ Set.Icc 0 1 := by
  rw [maxArmaExtremalMoments]
  split_ifs
  · exact ⟨(extremalIndexParam_pos h).le, extremalIndexParam_le_one h⟩
  · exact ⟨chiParam_nonneg h _, chiParam_le_one h _⟩

/-- Lagged sample value `x_{t - lag}` returning `0` if `t < lag`. -/
def laggedSample {n : ℕ} (x : Fin n → ℝ) (t : Fin n) (lag : ℕ) : ℝ :=
  if h : lag ≤ t.1 then x ⟨t.1 - lag, by omega⟩ else 0

/-- Exceedance pair index set `T(u, i) = {t : i + 1 ≤ t < n, min(x_t, x_{t-(i+1)}) > u}` of
Eq. (5.5) (`Sections/inference.tex` L87). -/
noncomputable def exceedancePairs {n p : ℕ} (x : Fin n → ℝ) (u : ℝ) (i : Fin p) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n ↦ i.1 + 1 ≤ t.1 ∧ u < x t ∧ u < laggedSample x t (i.1 + 1)

/-- Minimum squared ratio residual `min_{t ∈ T(u, i)} (x_t / x_{t-(i+1)} - a)^2`, returning `0`
when `T(u, i)` is empty. -/
noncomputable def minPairRatioSqDiff {n p : ℕ} (x : Fin n → ℝ) (u a : ℝ) (i : Fin p) : ℝ :=
  if h : (exceedancePairs x u i).Nonempty then
    (exceedancePairs x u i).inf' h fun t ↦ (x t / laggedSample x t (i.1 + 1) - a) ^ 2
  else 0

/-- Nonnegativity `0 ≤ minPairRatioSqDiff x u a i`. -/
theorem minPairRatioSqDiff_nonneg {n p : ℕ} (x : Fin n → ℝ) (u a : ℝ) (i : Fin p) :
    0 ≤ minPairRatioSqDiff x u a i := by
  rw [minPairRatioSqDiff]
  split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ sq_nonneg _
  · exact le_rfl

/-- Generalized moments objective function `M(δ, ε; p, q)` of Eq. (5.5) (`Sections/inference.tex`
L85). -/
noncomputable def genMomentsObjective {n p q : ℕ} (hp : 1 ≤ p) (x : Fin n → ℝ) (r : ℕ) (u : ℝ)
    (T : ℕ) (ω : ℝ) (δ : Fin p → ℝ) (ε : Fin q → ℝ) : ℝ :=
  let α := alphaOfDelta δ
  let β := betaOfDeltaEpsilon δ ε
  (ω / (p + q + 2 : ℝ)) *
      ∑ m : Fin (p + q + 2),
        (empiricalExtremalMoments x r u p q T m - maxArmaExtremalMoments hp α β T m) ^ 2 +
    ((1 - ω) / (p : ℝ)) * ∑ i : Fin p, minPairRatioSqDiff x u (α i) i

/-- Definitional unfolding of `genMomentsObjective`. -/
theorem genMomentsObjective_def {n p q : ℕ} (hp : 1 ≤ p) (x : Fin n → ℝ) (r : ℕ) (u : ℝ) (T : ℕ)
    (ω : ℝ) (δ : Fin p → ℝ) (ε : Fin q → ℝ) :
    genMomentsObjective hp x r u T ω δ ε =
      (ω / (p + q + 2 : ℝ)) *
          ∑ m : Fin (p + q + 2),
            (empiricalExtremalMoments x r u p q T m -
              maxArmaExtremalMoments hp (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) T m) ^ 2 +
        ((1 - ω) / (p : ℝ)) *
          ∑ i : Fin p, minPairRatioSqDiff x u (alphaOfDelta δ i) i := by rfl

/-- Nonnegativity `0 ≤ genMomentsObjective` for weights `ω ∈ [0, 1]`. -/
theorem genMomentsObjective_nonneg {n p q : ℕ} (hp : 1 ≤ p) (x : Fin n → ℝ) (r : ℕ) (u : ℝ)
    (T : ℕ) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (δ : Fin p → ℝ) (ε : Fin q → ℝ) :
    0 ≤ genMomentsObjective hp x r u T ω δ ε := by
  rw [genMomentsObjective_def]
  have h1 : 0 ≤ (ω / (p + q + 2 : ℝ)) * ∑ m : Fin (p + q + 2),
      (empiricalExtremalMoments x r u p q T m -
        maxArmaExtremalMoments hp (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) T m) ^ 2 :=
    mul_nonneg (div_nonneg hω.1 (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ((1 - ω) / (p : ℝ)) * ∑ i : Fin p, minPairRatioSqDiff x u (alphaOfDelta δ i) i :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hω.2) (by positivity))
      (Finset.sum_nonneg fun i _ ↦ minPairRatioSqDiff_nonneg x u (alphaOfDelta δ i) i)
  exact add_nonneg h1 h2

/-- Exact zero attainment of `genMomentsObjective` when empirical moments match and every
autoregressive ratio `α_i` is attained on `T(u, i)`. -/
theorem genMomentsObjective_eq_zero_of_exact {n p q : ℕ} (hp : 1 ≤ p) {x : Fin n → ℝ} {r : ℕ}
    {u : ℝ} (hu : 0 < u) {T : ℕ} (ω : ℝ) {δ : Fin p → ℝ} {ε : Fin q → ℝ}
    (hmom : ∀ m : Fin (p + q + 2), empiricalExtremalMoments x r u p q T m =
      maxArmaExtremalMoments hp (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) T m)
    (hrat : ∀ i : Fin p, ∃ t ∈ exceedancePairs x u i,
      x t = alphaOfDelta δ i * laggedSample x t (i.1 + 1)) :
    genMomentsObjective hp x r u T ω δ ε = 0 := by
  rw [genMomentsObjective_def]
  have hsum1 : ∑ m : Fin (p + q + 2),
      (empiricalExtremalMoments x r u p q T m -
        maxArmaExtremalMoments hp (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) T m) ^ 2 = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [hmom m, sub_self, sq, mul_zero]
  have hsum2 : ∑ i : Fin p, minPairRatioSqDiff x u (alphaOfDelta δ i) i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨t, ht, heq⟩ := hrat i
    have hne : (exceedancePairs x u i).Nonempty := ⟨t, ht⟩
    have hpos : 0 < laggedSample x t (i.1 + 1) :=
      hu.trans (Finset.mem_filter.mp ht).2.2.2
    refine le_antisymm ?_ (minPairRatioSqDiff_nonneg x u (alphaOfDelta δ i) i)
    rw [minPairRatioSqDiff, dite_eq_left hne]
    refine (Finset.inf'_le (f := fun s ↦
      (x s / laggedSample x s (i.1 + 1) - alphaOfDelta δ i) ^ 2) ht).trans_eq ?_
    rw [heq, mul_div_cancel_right₀ _ hpos.ne', sub_self, sq, mul_zero]
  rw [hsum1, hsum2, mul_zero, mul_zero, add_zero]

/-- Two distinct parameter points in `Θ̃_{p,q}` can yield the exact same `genMomentsObjective`
value for every sample `x` and tuning `(r, u, T, ω)`. Witnessed via the `(2, 2)` moving-average
non-uniqueness counterexample `counterexample_paramSpace_nonunique_ma`. -/
theorem genMomentsObjective_nonunique_in_tildeParamSpace :
    ∃ (δ : Fin 2 → ℝ) (ε₁ ε₂ : Fin 2 → ℝ),
      InTildeParamSpace (by omega : 1 ≤ 2) δ ε₁ ∧
      InTildeParamSpace (by omega : 1 ≤ 2) δ ε₂ ∧
      ε₁ ≠ ε₂ ∧
      ∀ {n : ℕ} (x : Fin n → ℝ) (r : ℕ) (u : ℝ) (T : ℕ) (ω : ℝ),
        genMomentsObjective (by omega : 1 ≤ 2) x r u T ω δ ε₁ =
          genMomentsObjective (by omega : 1 ≤ 2) x r u T ω δ ε₂ := by
  obtain ⟨hp1, hp2, hne, _, _, _, hext, hchi⟩ := counterexample_paramSpace_nonunique_ma
  let α : Fin 2 → ℝ := ![0.8, 0.7]
  let β₁ : Fin 3 → ℝ := ![1, 0.9, 0.71]
  let β₂ : Fin 3 → ℝ := ![1, 0.9, 0.72]
  refine ⟨deltaOfAlpha α, epsilonOfBeta α β₁, epsilonOfBeta α β₂,
    hp1.inTildeParamSpace, hp2.inTildeParamSpace, ?_, ?_⟩
  · intro heq
    apply hne
    have h1 := betaOfDeltaEpsilon_epsilonOfBeta α hp1.beta_zero
    have h2 := betaOfDeltaEpsilon_epsilonOfBeta α hp2.beta_zero
    rw [← h1, ← h2, heq]
  · intro n x r u T ω
    rw [genMomentsObjective_def, genMomentsObjective_def]
    have ha : alphaOfDelta (deltaOfAlpha α) = α := alphaOfDelta_deltaOfAlpha α
    have hb1 : betaOfDeltaEpsilon (deltaOfAlpha α) (epsilonOfBeta α β₁) = β₁ :=
      betaOfDeltaEpsilon_epsilonOfBeta α hp1.beta_zero
    have hb2 : betaOfDeltaEpsilon (deltaOfAlpha α) (epsilonOfBeta α β₂) = β₂ :=
      betaOfDeltaEpsilon_epsilonOfBeta α hp2.beta_zero
    rw [ha, hb1, hb2]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [maxArmaExtremalMoments, maxArmaExtremalMoments]
    split_ifs
    · rw [hext]
    · rw [hchi]

/-- River Thames balanced weight `ω = (p + q + 2) / (2p + q + 2)` (`Sections/illustration.tex`
L1). -/
noncomputable def thamesMomentWeight (p q : ℕ) : ℝ :=
  (p + q + 2 : ℝ) / (2 * p + q + 2 : ℝ)

/-- For `1 ≤ p`, `thamesMomentWeight p q ∈ (0, 1)` and equalizes per-moment and per-AR weights. -/
theorem thamesMomentWeight_mem_Ioo_and_balance {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    thamesMomentWeight p q ∈ Set.Ioo 0 1 ∧
      thamesMomentWeight p q / (p + q + 2 : ℝ) = (1 - thamesMomentWeight p q) / (p : ℝ) ∧
      thamesMomentWeight p q / (p + q + 2 : ℝ) = (2 * p + q + 2 : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hden : (0 : ℝ) < 2 * p + q + 2 := by positivity
  have hpq_pos : (0 : ℝ) < p + q + 2 := by positivity
  rw [thamesMomentWeight]
  refine ⟨⟨div_pos hpq_pos hden, (div_lt_one hden).mpr (by linarith)⟩, ?_, ?_⟩
  · have hsub : 1 - ((p + q + 2 : ℝ) / (2 * p + q + 2 : ℝ)) =
        (p : ℝ) / (2 * p + q + 2 : ℝ) := by
      field_simp [hden.ne']; ring
    rw [hsub]
    field_simp [hpq_pos.ne', hp_pos.ne', hden.ne']
  · field_simp [hpq_pos.ne', hden.ne']

end GeneralizedMoments

/-! ### 2. Marginal Pareto Tail, Hill Estimator, and MLE Optimality -/

section MarginalPareto

/-- Finset of indices where sample observations strictly exceed `uM`. -/
noncomputable def exceedIdx {κ : Type*} [Fintype κ] (y : κ → ℝ) (uM : ℝ) : Finset κ :=
  Finset.univ.filter fun j ↦ uM < y j

/-- Empirical exceedance proportion `d̂ = n_u / n` (`Sections/inference.tex` L107). -/
noncomputable def paretoExceedanceProp {κ : Type*} [Fintype κ] (y : κ → ℝ) (uM : ℝ) : ℝ :=
  ((exceedIdx y uM).card : ℝ) / (Fintype.card κ : ℝ)

/-- Conditional Pareto tail shape estimator `ĉ = (n_u⁻¹ * ∑_{y_j > u_M} log (y_j / u_M))⁻¹`
(`Sections/inference.tex` L107). Returns `0` if no exceedances occur or log-excess sum is `0`. -/
noncomputable def paretoTailShapeEst {κ : Type*} [Fintype κ] (y : κ → ℝ) (uM : ℝ) : ℝ :=
  ((((exceedIdx y uM).card : ℝ)⁻¹) * ∑ j ∈ exceedIdx y uM, Real.log (y j / uM))⁻¹

/-- Bounds `0 ≤ paretoExceedanceProp y uM ≤ 1`. -/
theorem paretoExceedanceProp_mem_Icc {κ : Type*} [Fintype κ] (y : κ → ℝ) (uM : ℝ) :
    paretoExceedanceProp y uM ∈ Set.Icc 0 1 := by
  rw [paretoExceedanceProp]
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hc | hc
  · rw [hc, Nat.cast_zero, div_zero]; exact zero_le_one
  · exact (div_le_one (Nat.cast_pos.mpr hc)).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))

/-- `paretoExceedanceProp` complements `empiricalCdfOfFintype y uM`: `F_emp(u_M) = 1 - d̂`. -/
theorem empiricalCdfOfFintype_at_eq_one_sub_paretoExceedanceProp {κ : Type*} [Fintype κ]
    [Nonempty κ] (y : κ → ℝ) (uM : ℝ) :
    empiricalCdfOfFintype y uM = 1 - paretoExceedanceProp y uM := by
  rw [empiricalCdfOfFintype_apply, paretoExceedanceProp, exceedIdx]
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : κ, (Set.Iic uM).indicator (1 : ℝ → ℝ) (y i) =
      ((Finset.univ.filter fun j : κ ↦ y j ≤ uM).card : ℝ) := by
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, Finset.sum_boole]
  have hsplit : (Finset.univ.filter fun j : κ ↦ y j ≤ uM).card +
      (Finset.univ.filter fun j : κ ↦ uM < y j).card = Fintype.card κ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
      (p := fun j ↦ y j ≤ uM)
    simpa only [Finset.card_univ, not_le] using this
  have hcast : ((Finset.univ.filter fun j : κ ↦ y j ≤ uM).card : ℝ) =
      (Fintype.card κ : ℝ) - ((Finset.univ.filter fun j : κ ↦ uM < y j).card : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hsplit
    rw [Nat.cast_add] at h
    linarith
  rw [hsum, hcast, inv_mul_eq_div, sub_div, div_self hn_pos.ne']

/-- Positivity of `paretoTailShapeEst` when `0 < uM` and at least one exceedance exists. -/
theorem paretoTailShapeEst_pos {κ : Type*} [Fintype κ] {y : κ → ℝ} {uM : ℝ} (hu : 0 < uM)
    (hex : (exceedIdx y uM).Nonempty) :
    0 < paretoTailShapeEst y uM := by
  rw [paretoTailShapeEst, inv_pos]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hex)))
    (Finset.sum_pos (fun j hj ↦ Real.log_pos ?_) hex)
  exact (one_lt_div hu).mpr (Finset.mem_filter.mp hj).2

/-- When `uM = thresholdOrderStat X n k ω` (`0 < k < n`) has no ties with the top `k` order
statistics (`uM < upperOrderStats X n k ω 0`), `(paretoTailShapeEst)⁻¹` coincides with
`ProbabilityTheory.hillEstimator X n k ω` and `paretoExceedanceProp = k / n`. -/
theorem inv_paretoTailShapeEst_eq_hillEstimator {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) (ω : Ω)
    (hu_pos : 0 < thresholdOrderStat X n k ω)
    (hstrict : thresholdOrderStat X n k ω < upperOrderStats X n k ω ⟨0, hk0⟩) :
    let y : Fin n → ℝ := fun j ↦ X j.1 ω
    let uM : ℝ := thresholdOrderStat X n k ω
    (paretoTailShapeEst y uM)⁻¹ = hillEstimator X n k ω ∧
      paretoExceedanceProp y uM = (k : ℝ) / (n : ℝ) := by
  intro y uM
  let σ : Equiv.Perm (Fin n) := Tuple.sort y
  have hmono : Monotone (fun r : Fin n ↦ y (σ r)) := Tuple.monotone_sort y
  have hsort_eq : ∀ r : Fin n, y (σ r) = TauCeti.orderStatistic r y := fun r ↦
    (TauCeti.orderStatistic_def r y).symm
  have hge_iff : ∀ r : Fin n, uM < y (σ r) ↔ n - k ≤ r.1 := fun r ↦ by
    constructor
    · intro hlt
      by_contra hlt'
      have hr_le : r ≤ ⟨n - k - 1, by omega⟩ :=
        Fin.le_def.mpr (Nat.le_sub_one_of_lt (lt_of_not_ge hlt'))
      have hle := (hmono hr_le).trans_eq (hsort_eq ⟨n - k - 1, by omega⟩)
      have hu_eq : uM = TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ y :=
        thresholdOrderStat_eq_orderStatistic X hkn ω
      exact not_lt.mpr (hle.trans_eq hu_eq.symm) hlt
    · intro hge
      let i : Fin k := ⟨r.1 - (n - k), by omega⟩
      have hi_eq : (⟨n - k + i.1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [i]; omega)
      have hup0 : upperOrderStats X n k ω ⟨0, hk0⟩ =
          TauCeti.orderStatistic ⟨n - k, by omega⟩ y := by
        simpa using upperOrderStats_eq_orderStatistic X hkn.le ω ⟨0, hk0⟩
      have hu_lt : uM < y (σ ⟨n - k, by omega⟩) := by
        rw [hsort_eq, ← hup0]; exact hstrict
      exact hu_lt.trans_le (hmono (Fin.le_def.mpr hge))
  have hmap : (Finset.univ.filter fun j : Fin n ↦ uM < y j) =
      Finset.map σ.toEmbedding (Finset.univ.filter fun r : Fin n ↦ n - k ≤ r.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨fun hj ↦ ⟨σ.symm j, (hge_iff (σ.symm j)).mp (by simpa using hj), by simp⟩,
      fun ⟨r, hr, hre⟩ ↦ hre ▸ (hge_iff r).mpr hr⟩
  let e : Fin k ≃ {r : Fin n // n - k ≤ r.1} :=
    { toFun := fun i ↦ ⟨⟨n - k + i.1, by omega⟩, by dsimp; omega⟩
      invFun := fun r ↦ ⟨r.1.1 - (n - k), by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun r ↦ Subtype.ext (Fin.ext (by dsimp; omega)) }
  have hcard_tail : (Finset.univ.filter fun r : Fin n ↦ n - k ≤ r.1).card = k := by
    rw [← Fintype.card_subtype fun r : Fin n ↦ n - k ≤ r.1]
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin k)
  have hcard_exc : (exceedIdx y uM).card = k := by
    rw [exceedIdx, hmap, Finset.card_map, hcard_tail]
  have hsum : ∑ j ∈ exceedIdx y uM, Real.log (y j / uM) =
      ∑ i : Fin k, (Real.log (upperOrderStats X n k ω i) - Real.log uM) := by
    rw [exceedIdx, hmap, Finset.sum_map]
    symm
    refine Finset.sum_bij (fun (i : Fin k) _ ↦ (⟨n - k + i.1, by have := i.2; omega⟩ : Fin n))
      (fun (i : Fin k) _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simp only [Fin.ext_iff] at heq; omega))
      (fun r hr ↦ ⟨⟨r.1 - (n - k), by have := r.2; have := (Finset.mem_filter.mp hr).2; omega⟩,
        Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
      fun i _ ↦ ?_
    dsimp only [Equiv.coe_toEmbedding]
    have hup_i : upperOrderStats X n k ω i = y (σ ⟨n - k + i.1, by have := i.2; omega⟩) := by
      rw [hsort_eq]; exact upperOrderStats_eq_orderStatistic X hkn.le ω i
    have hup_pos : 0 < upperOrderStats X n k ω i :=
      hu_pos.trans_le (thresholdOrderStat_le_upperOrderStats X hkn ω i)
    rw [← hup_i, Real.log_div hup_pos.ne' hu_pos.ne']
  rw [paretoTailShapeEst, paretoExceedanceProp, inv_inv, hcard_exc, hsum, Fintype.card_fin]
  refine ⟨?_, rfl⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hk0).ne', one_mul,
    hillEstimator_apply]

/-- Relation between the Eq. (5.6) Pareto upper-tail survival formula (`Sections/inference.tex`
L101) and `ProbabilityTheory.paretoMeasure uM c`: `1 - d (uM / y)^c = (1 - d) + d * cdf`. -/
theorem one_sub_tail_eq_mixture_cdf_pareto {uM c d y : ℝ} (hu : 0 < uM) (hc : 0 < c)
    (hy : uM ≤ y) :
    1 - d * (uM / y) ^ c = (1 - d) + d * cdf (paretoMeasure uM c) y := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hu hc y]
  split_ifs with hlt
  · exact absurd hy hlt.not_ge
  · ring

/-- Bernoulli exceedance log-likelihood `n_u log d + (n - n_u) log (1 - d)`
(`Sections/inference.tex` L105–107). -/
noncomputable def bernoulliExceedanceLogLik (n_u n : ℕ) (d : ℝ) : ℝ :=
  (n_u : ℝ) * Real.log d + ((n - n_u : ℕ) : ℝ) * Real.log (1 - d)

/-- Global MLE optimality of `d̂ = n_u / n` for `bernoulliExceedanceLogLik` over `d ∈ (0, 1)`,
with strict inequality whenever `d ≠ n_u / n`. -/
theorem bernoulliExceedanceLogLik_le_mle {n_u n : ℕ} (h1 : 0 < n_u) (h2 : n_u < n) {d : ℝ}
    (hd : d ∈ Set.Ioo 0 1) :
    bernoulliExceedanceLogLik n_u n d ≤
        bernoulliExceedanceLogLik n_u n ((n_u : ℝ) / n) ∧
      (d ≠ (n_u : ℝ) / n →
        bernoulliExceedanceLogLik n_u n d <
          bernoulliExceedanceLogLik n_u n ((n_u : ℝ) / n)) := by
  let dHat : ℝ := (n_u : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (h1.trans h2)
  have hnu_pos : (0 : ℝ) < n_u := Nat.cast_pos.mpr h1
  have hrem_pos : (0 : ℝ) < (n - n_u : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h2)
  have hdHat_pos : 0 < dHat := div_pos hnu_pos hn_pos
  have hdHat_lt1 : dHat < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr h2)
  have h1dHat_eq : 1 - dHat = ((n - n_u : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub h2.le]; dsimp [dHat]; field_simp [hn_pos.ne']
  have h1dHat_pos : 0 < 1 - dHat := sub_pos.mpr hdHat_lt1
  have hdiff : bernoulliExceedanceLogLik n_u n d - bernoulliExceedanceLogLik n_u n dHat =
      (n_u : ℝ) * Real.log (d / dHat) +
        ((n - n_u : ℕ) : ℝ) * Real.log ((1 - d) / (1 - dHat)) := by
    rw [bernoulliExceedanceLogLik, bernoulliExceedanceLogLik,
      Real.log_div hd.1.ne' hdHat_pos.ne', Real.log_div (sub_pos.mpr hd.2).ne' h1dHat_pos.ne']
    ring
  have hsum_zero : (n_u : ℝ) * (d / dHat - 1) +
      ((n - n_u : ℕ) : ℝ) * ((1 - d) / (1 - dHat) - 1) = 0 := by
    have hsub_ne : (n : ℝ) - (n_u : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr h2).ne'
    rw [h1dHat_eq, Nat.cast_sub h2.le]
    dsimp [dHat]
    field_simp [hnu_pos.ne', hsub_ne, hn_pos.ne']
    ring
  have hle1 : Real.log (d / dHat) ≤ d / dHat - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hd.1 hdHat_pos)
  have hle2 : Real.log ((1 - d) / (1 - dHat)) ≤ (1 - d) / (1 - dHat) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hd.2) h1dHat_pos)
  refine ⟨sub_nonpos.mp ?_, fun hne ↦ sub_lt_zero.mp ?_⟩
  · rw [hdiff]
    linarith [mul_le_mul_of_nonneg_left hle1 hnu_pos.le,
      mul_le_mul_of_nonneg_left hle2 hrem_pos.le]
  · rw [hdiff]
    have hdiv_ne : d / dHat ≠ 1 := fun heq ↦ hne ((div_eq_one_iff_eq hdHat_pos.ne').mp heq)
    have hlt1 : Real.log (d / dHat) < d / dHat - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hd.1 hdHat_pos) hdiv_ne
    linarith [mul_lt_mul_of_pos_left hlt1 hnu_pos, mul_le_mul_of_nonneg_left hle2 hrem_pos.le]

/-- Conditional Pareto exceedance log-likelihood `∑_{j : y_j > u_M} log (paretoPDFReal u_M c y_j)`
using `Mathlib`'s canonical `paretoPDFReal`. -/
noncomputable def paretoExceedanceLogLik {κ : Type*} [Fintype κ] (y : κ → ℝ) (uM c : ℝ) : ℝ :=
  ∑ j ∈ exceedIdx y uM, Real.log (paretoPDFReal uM c (y j))

/-- Global MLE optimality of `ĉ = paretoTailShapeEst y uM` for `paretoExceedanceLogLik` over
`c > 0`, with strict inequality whenever `c ≠ paretoTailShapeEst y uM`. -/
theorem paretoExceedanceLogLik_le_mle {κ : Type*} [Fintype κ] {y : κ → ℝ} {uM c : ℝ}
    (hu : 0 < uM) (hex : (exceedIdx y uM).Nonempty) (hc : 0 < c) :
    paretoExceedanceLogLik y uM c ≤ paretoExceedanceLogLik y uM (paretoTailShapeEst y uM) ∧
      (c ≠ paretoTailShapeEst y uM →
        paretoExceedanceLogLik y uM c < paretoExceedanceLogLik y uM (paretoTailShapeEst y uM)) := by
  let cHat : ℝ := paretoTailShapeEst y uM
  have hcHat_pos : 0 < cHat := paretoTailShapeEst_pos hu hex
  have hnu_pos : (0 : ℝ) < (exceedIdx y uM).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hex)
  have hS_eq : ∑ j ∈ exceedIdx y uM, Real.log (y j / uM) =
      ((exceedIdx y uM).card : ℝ) * cHat⁻¹ := by
    change _ = ((exceedIdx y uM).card : ℝ) * (paretoTailShapeEst y uM)⁻¹
    rw [paretoTailShapeEst, inv_inv, ← mul_assoc, mul_inv_cancel₀ hnu_pos.ne', one_mul]
  have heval : ∀ r : ℝ, 0 < r → paretoExceedanceLogLik y uM r =
      ((exceedIdx y uM).card : ℝ) * Real.log r - r * ((exceedIdx y uM).card : ℝ) * cHat⁻¹ -
        ∑ j ∈ exceedIdx y uM, Real.log (y j) := fun r hr ↦ by
    rw [paretoExceedanceLogLik]
    have hterm : ∀ j ∈ exceedIdx y uM,
        Real.log (paretoPDFReal uM r (y j)) =
          Real.log r - r * Real.log (y j / uM) - Real.log (y j) := fun j hj ↦ by
      have hyu : uM < y j := (Finset.mem_filter.mp hj).2
      have hy_pos : 0 < y j := hu.trans hyu
      rw [paretoPDFReal]
      split_ifs with hle
      swap; · exact absurd hyu.le hle
      rw [Real.log_mul (mul_pos hr (Real.rpow_pos_of_pos hu r)).ne'
          (Real.rpow_pos_of_pos hy_pos _).ne',
        Real.log_mul hr.ne' (Real.rpow_pos_of_pos hu r).ne',
        Real.log_rpow hu r, Real.log_rpow hy_pos (-(r + 1)),
        Real.log_div hy_pos.ne' hu.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hS_eq]
    ring
  have hdiff : paretoExceedanceLogLik y uM c - paretoExceedanceLogLik y uM cHat =
      ((exceedIdx y uM).card : ℝ) * (Real.log (c / cHat) - (c / cHat - 1)) := by
    rw [heval c hc, heval cHat hcHat_pos, Real.log_div hc.ne' hcHat_pos.ne']
    field_simp [hcHat_pos.ne']; ring
  have hle := Real.log_le_sub_one_of_pos (div_pos hc hcHat_pos)
  refine ⟨sub_nonpos.mp ?_, fun hne ↦ sub_lt_zero.mp ?_⟩
  · rw [hdiff]; exact mul_nonpos_of_nonneg_of_nonpos hnu_pos.le (sub_nonpos.mpr hle)
  · rw [hdiff]
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hc hcHat_pos)
      (fun heq ↦ hne ((div_eq_one_iff_eq hcHat_pos.ne').mp heq))
    exact mul_neg_of_pos_of_neg hnu_pos (sub_neg.mpr hlt)

end MarginalPareto

/-! ### 3. Combined CDF, Continuity Erratum, Fréchet PIT, and Pareto Quantile Erratum -/

section CombinedCdfAndPit

/-- Combined marginal CDF estimate `F̂_Y` (`Sections/inference.tex` L101, L111):
uses `empiricalCdfOfFintype` below `u_M` and `1 - d̂ (u_M / t)^c` for `t ≥ u_M`. -/
noncomputable def combinedMarginalCdf {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ)
    (uM c t : ℝ) : ℝ :=
  if t < uM then empiricalCdfOfFintype y t else 1 - paretoExceedanceProp y uM * (uM / t) ^ c

/-- Evaluation of `combinedMarginalCdf` below `u_M`. -/
theorem combinedMarginalCdf_of_lt {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) {uM c t : ℝ}
    (ht : t < uM) : combinedMarginalCdf y uM c t = empiricalCdfOfFintype y t := by
  rw [combinedMarginalCdf]; split_ifs; rfl

/-- Evaluation of `combinedMarginalCdf` at or above `u_M`. -/
theorem combinedMarginalCdf_of_le {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) {uM c t : ℝ}
    (ht : uM ≤ t) :
    combinedMarginalCdf y uM c t = 1 - paretoExceedanceProp y uM * (uM / t) ^ c := by
  rw [combinedMarginalCdf]
  split_ifs with hlt
  · exact absurd ht hlt.not_ge
  · rfl

/-- At `t = u_M` (with `0 < u_M`), `combinedMarginalCdf y u_M c u_M = 1 - d̂ = F_emp(u_M)`. -/
theorem combinedMarginalCdf_at_threshold {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ)
    {uM : ℝ} (hu : 0 < uM) (c : ℝ) :
    combinedMarginalCdf y uM c uM = 1 - paretoExceedanceProp y uM := by
  rw [combinedMarginalCdf_of_le y le_rfl, div_self hu.ne', Real.one_rpow, mul_one]

/-- Monotonicity of `combinedMarginalCdf y u_M c` on `ℝ` when `0 < u_M` and `0 ≤ c`. -/
theorem monotone_combinedMarginalCdf {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ)
    {uM c : ℝ} (hu : 0 < uM) (hc : 0 ≤ c) : Monotone (combinedMarginalCdf y uM c) := by
  intro a b hab
  rcases lt_or_ge a uM with ha | ha <;> rcases lt_or_ge b uM with hb | hb
  · rw [combinedMarginalCdf_of_lt y ha, combinedMarginalCdf_of_lt y hb]
    exact monotone_empiricalCdfOfFintype y hab
  · rw [combinedMarginalCdf_of_lt y ha, combinedMarginalCdf_of_le y hb]
    have h1 : empiricalCdfOfFintype y a ≤ 1 - paretoExceedanceProp y uM :=
      (monotone_empiricalCdfOfFintype y ha.le).trans_eq
        (empiricalCdfOfFintype_at_eq_one_sub_paretoExceedanceProp y uM)
    have hb_pos : 0 < b := hu.trans_le hb
    have hrpow : (uM / b) ^ c ≤ 1 := Real.rpow_le_one (div_nonneg hu.le hb_pos.le)
      ((div_le_one hb_pos).mpr hb) hc
    have hd_nn : 0 ≤ paretoExceedanceProp y uM := (paretoExceedanceProp_mem_Icc y uM).1
    exact h1.trans (sub_le_sub_left (mul_le_of_le_one_right hd_nn hrpow) 1)
  · exfalso; exact not_lt.mpr ha (hb.trans_le' hab)
  · rw [combinedMarginalCdf_of_le y ha, combinedMarginalCdf_of_le y hb]
    have hd_nn : 0 ≤ paretoExceedanceProp y uM := (paretoExceedanceProp_mem_Icc y uM).1
    have hb_pos : 0 < b := hu.trans_le hb
    have hdiv : uM / b ≤ uM / a := div_le_div_of_nonneg_left hu.le (hu.trans_le ha) hab
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hu.le hb_pos.le) hdiv hc) hd_nn) 1

/-- Range `[0, 1]` of `combinedMarginalCdf` for `0 < u_M` and `0 ≤ c`. -/
theorem combinedMarginalCdf_mem_Icc {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) {uM c : ℝ}
    (hu : 0 < uM) (hc : 0 ≤ c) (t : ℝ) : combinedMarginalCdf y uM c t ∈ Set.Icc 0 1 := by
  rcases lt_or_ge t uM with ht | ht
  · rw [combinedMarginalCdf_of_lt y ht]
    exact ⟨empiricalCdfOfFintype_nonneg y t, empiricalCdfOfFintype_le_one y t⟩
  · rw [combinedMarginalCdf_of_le y ht]
    have ht_pos : 0 < t := hu.trans_le ht
    have hr_nn : 0 ≤ (uM / t) ^ c := Real.rpow_nonneg (div_nonneg hu.le ht_pos.le) c
    have hr_le : (uM / t) ^ c ≤ 1 := Real.rpow_le_one (div_nonneg hu.le ht_pos.le)
      ((div_le_one ht_pos).mpr ht) hc
    have hd := paretoExceedanceProp_mem_Icc y uM
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hd.1 hr_le).trans hd.2),
      sub_le_self 1 (mul_nonneg hd.1 hr_nn)⟩

/-- Right-continuity of `combinedMarginalCdf` at `u_M` holds unconditionally when `0 < u_M`. -/
theorem continuousWithinAt_combinedMarginalCdf_Ici {κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → ℝ) {uM : ℝ} (hu : 0 < uM) (c : ℝ) :
    ContinuousWithinAt (combinedMarginalCdf y uM c) (Set.Ici uM) uM := by
  let g : ℝ → ℝ := fun t ↦ 1 - paretoExceedanceProp y uM * (uM / t) ^ c
  have hg : ContinuousAt g uM := by
    have hbase : ContinuousAt (fun t : ℝ ↦ uM / t) uM :=
      continuousAt_const.div continuousAt_id hu.ne'
    have hpow : ContinuousAt (fun t : ℝ ↦ (uM / t) ^ c) uM :=
      ContinuousAt.rpow hbase continuousAt_const (Or.inl (div_self hu.ne' ▸ one_ne_zero))
    exact continuousAt_const.sub (continuousAt_const.mul hpow)
  exact hg.continuousWithinAt.congr (fun t ht ↦ combinedMarginalCdf_of_le y ht)
    (combinedMarginalCdf_of_le y le_rfl)

/-- **Continuity Theorem (`Sections/inference.tex` L112)**: when the threshold `u_M` is NOT in the
sample (`u_M ∉ Set.range y`), `combinedMarginalCdf y u_M c` is continuous at `u_M`. -/
theorem continuousAt_combinedMarginalCdf_of_notMem_range {κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → ℝ) {uM : ℝ} (hu : 0 < uM) (c : ℝ) (hnot : uM ∉ Set.range y) :
    ContinuousAt (combinedMarginalCdf y uM c) uM := by
  let s_lt : Finset κ := Finset.univ.filter fun j ↦ y j < uM
  let m : ℝ := if h : s_lt.Nonempty then s_lt.sup' h y else uM - 1
  have hm_lt : m < uM := by
    dsimp [m]; split_ifs with hs
    · exact (Finset.sup'_lt_iff hs).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
    · linarith
  have hleft : ContinuousWithinAt (combinedMarginalCdf y uM c) (Set.Iic uM) uM := by
    have hconst : ∀ t ∈ Set.Ioc m uM,
        combinedMarginalCdf y uM c t = 1 - paretoExceedanceProp y uM := fun t ht ↦ by
      rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
      · rw [combinedMarginalCdf_of_lt y ht_lt,
          ← empiricalCdfOfFintype_at_eq_one_sub_paretoExceedanceProp y uM,
          empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hle_iff : y j ≤ t ↔ y j ≤ uM := ⟨fun h ↦ h.trans ht.2, fun h ↦ by
          have hj_lt : y j < uM := lt_of_le_of_ne h fun heq ↦ hnot ⟨j, heq⟩
          have hj_mem : j ∈ s_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩
          have hj_le_m : y j ≤ m := by
            dsimp [m]; split_ifs with hs
            · exact Finset.le_sup' y hj_mem
            · exact absurd ⟨j, hj_mem⟩ hs
          exact hj_le_m.trans ht.1.le⟩
        by_cases hjt : y j ≤ t <;> simp [hjt, hle_iff.mp, mt hle_iff.mpr]
      · exact combinedMarginalCdf_at_threshold y hu c
    have hnhd : Set.Ioc m uM ∈ 𝓝[Set.Iic uM] uM :=
      mem_nhdsWithin.mpr ⟨Set.Ioi m, isOpen_Ioi, hm_lt, fun _ ht ↦ ⟨ht.1, ht.2⟩⟩
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (Eventually.mono hnhd hconst) (combinedMarginalCdf_at_threshold y hu c)
  exact continuousAt_iff_continuous_left_right.mpr ⟨hleft,
    continuousWithinAt_combinedMarginalCdf_Ici y hu c⟩

/-- **Erratum Counterexample Theorem (`Sections/inference.tex` L98, L109–112)**: whenever `u_M` lies
within the sample (`u_M ∈ Set.range y`) and `d̂` counts strict exceedances `y_j > u_M`,
`combinedMarginalCdf` has a jump of at least `1 / |κ|` at `u_M` and is NOT continuous at `u_M`. -/
theorem not_continuousAt_combinedMarginalCdf_of_mem_range {κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → ℝ) {uM : ℝ} (hu : 0 < uM) (c : ℝ) (hmem : uM ∈ Set.range y) :
    (∀ t < uM, combinedMarginalCdf y uM c t ≤
        combinedMarginalCdf y uM c uM - (Fintype.card κ : ℝ)⁻¹) ∧
      ¬ ContinuousAt (combinedMarginalCdf y uM c) uM := by
  obtain ⟨j₀, hj₀⟩ := hmem
  classical
  have hbound : ∀ t < uM, combinedMarginalCdf y uM c t ≤
      combinedMarginalCdf y uM c uM - (Fintype.card κ : ℝ)⁻¹ := fun t ht ↦ by
    rw [combinedMarginalCdf_of_lt y ht, combinedMarginalCdf_at_threshold y hu c,
      ← empiricalCdfOfFintype_at_eq_one_sub_paretoExceedanceProp y uM,
      empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
    have hind : ∑ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (y j) ≤
        (∑ j : κ, (Set.Iic uM).indicator (1 : ℝ → ℝ) (y j)) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ (Set.Iic uM).indicator (1 : ℝ → ℝ) (y j))
          (Finset.mem_univ j₀)]
      have h0t : (Set.Iic t).indicator (1 : ℝ → ℝ) (y j₀) = 0 := by
        simp [hj₀, not_le.mpr ht]
      have h0u : (Set.Iic uM).indicator (1 : ℝ → ℝ) (y j₀) = 1 := by
        simp [hj₀]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (Set.Iic t).indicator (1 : ℝ → ℝ) (y j) ≤
          ∑ j ∈ Finset.univ.erase j₀, (Set.Iic uM).indicator (1 : ℝ → ℝ) (y j) :=
        Finset.sum_le_sum fun j _ ↦ Set.indicator_le_indicator_of_subset
          (Set.Iic_subset_Iic.mpr ht.le) (fun _ ↦ zero_le_one) _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hind (by positivity : (0 : ℝ) ≤ (Fintype.card κ : ℝ)⁻¹)
    linarith
  refine ⟨hbound, fun hcont ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont (2 * (Fintype.card κ : ℝ))⁻¹ (by positivity)
  let t : ℝ := uM - min (1 : ℝ) (δ / 2)
  have ht_lt : t < uM := by dsimp [t]; linarith [lt_min zero_lt_one (half_pos hδ_pos)]
  have hdist : dist t uM < δ := by
    rw [Real.dist_eq, show t - uM = -min (1 : ℝ) (δ / 2) by dsimp [t]; ring, abs_neg,
      abs_of_pos (lt_min zero_lt_one (half_pos hδ_pos))]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hball := hδ hdist
  rw [Real.dist_eq, abs_lt] at hball
  have ht_gap := hbound t ht_lt
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (2 * (Fintype.card κ : ℝ))⁻¹ < (Fintype.card κ : ℝ)⁻¹ :=
    (inv_lt_inv₀ (by positivity) hcard_pos).mpr (by linarith)
  linarith

/-- Concrete 2-point counterexample for `Sections/inference.tex` L98 & L111–112:
with `y = ![1, 2]` and in-sample threshold `u_M = 1`, `ĉ = (log 2)⁻¹ > 0`, `d̂ = 1/2`, yet
`combinedMarginalCdf y 1 ĉ` jumps from `0` to `1/2` at `u_M = 1` and is discontinuous there. -/
theorem counterexample_combinedMarginalCdf_discontinuous :
    let y : Fin 2 → ℝ := ![1, 2]
    let uM : ℝ := 1
    let cHat : ℝ := paretoTailShapeEst y uM
    uM ∈ Set.range y ∧ 0 < cHat ∧ paretoExceedanceProp y uM = 1 / 2 ∧
      (∀ t < uM, combinedMarginalCdf y uM cHat t = 0) ∧
      combinedMarginalCdf y uM cHat uM = 1 / 2 ∧
      ¬ ContinuousAt (combinedMarginalCdf y uM cHat) uM := by
  let y : Fin 2 → ℝ := ![1, 2]
  let uM : ℝ := 1
  let cHat : ℝ := paretoTailShapeEst y uM
  have hex : (exceedIdx y uM).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by
    norm_num [y, uM]⟩⟩
  have hidx : exceedIdx y uM = {1} := by
    ext j; fin_cases j <;> simp [exceedIdx, y, uM]
  have hd : paretoExceedanceProp y uM = 1 / 2 := by
    rw [paretoExceedanceProp, hidx, Finset.card_singleton, Fintype.card_fin]; norm_num
  have hzero : ∀ t < uM, combinedMarginalCdf y uM cHat t = 0 := fun t ht ↦ by
    rw [combinedMarginalCdf_of_lt y ht, empiricalCdfOfFintype_apply, Fintype.card_fin,
      Fin.sum_univ_two]
    have h0 : ¬ y 0 ≤ t := by norm_num [y]; linarith
    have h1 : ¬ y 1 ≤ t := by norm_num [y]; linarith
    simp [h0, h1]
  exact ⟨⟨0, rfl⟩, paretoTailShapeEst_pos one_pos hex, hd, hzero,
    by rw [combinedMarginalCdf_at_threshold y one_pos cHat, hd]; norm_num,
    (not_continuousAt_combinedMarginalCdf_of_mem_range y one_pos cHat ⟨0, rfl⟩).2⟩

/-- Probability integral transform `T(u) = -1 / log u` mapping `(0, 1)` to unit Fréchet
(`Sections/inference.tex` L115). -/
noncomputable def frechetPit (u : ℝ) : ℝ := -1 / Real.log u

/-- Positivity of `frechetPit u` on `u ∈ (0, 1)`. -/
theorem frechetPit_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < frechetPit u := by
  rw [frechetPit, neg_div, neg_pos]
  exact div_neg_of_pos_of_neg one_pos (Real.log_neg hu.1 hu.2)

/-- Right inverse `exp (-1 / frechetPit u) = u` on `u ∈ (0, 1)`. -/
theorem exp_neg_inv_frechetPit {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Real.exp (-1 / frechetPit u) = u := by
  have hlog : Real.log u ≠ 0 := (Real.log_neg hu.1 hu.2).ne
  rw [frechetPit, show (-1 : ℝ) / (-1 / Real.log u) = Real.log u by field_simp,
    Real.exp_log hu.1]

/-- Left inverse `frechetPit (exp (-1 / x)) = x` for `x ≠ 0`. -/
theorem frechetPit_exp_neg_inv {x : ℝ} (hx : x ≠ 0) :
    frechetPit (Real.exp (-1 / x)) = x := by
  rw [frechetPit, Real.log_exp]; field_simp [hx]

/-- Distributional PIT theorem: pushing `uniformMeasure 0 1` forward by `frechetPit` yields
`frechetScaleMeasure 1 1`. -/
theorem map_frechetPit_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map frechetPit = frechetScaleMeasure 1 1 := by
  have hm : Measurable frechetPit := measurable_const.div Real.measurable_log
  let _ : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map frechetPit) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 1) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos one_pos
  have hnull_c : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioo 0 1)ᶜ = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hinter : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Ioc (0 : ℝ) 1 = {1} := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Ioc,
        Set.mem_singleton_iff, not_and, not_lt]
      exact ⟨fun ⟨h1, h0, hle⟩ ↦ le_antisymm hle (h1 h0), fun h ↦ by subst h; norm_num⟩
    rw [hinter, Real.volume_singleton, mul_zero]
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic]
  rcases le_or_gt x 0 with hx | hx
  · have hzero : (TauCeti.Probability.uniformMeasure 0 1) (frechetPit ⁻¹' Set.Iic x) = 0 :=
      measure_mono_null
        (show frechetPit ⁻¹' Set.Iic x ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ from fun u hu hmem ↦
          not_lt.mpr (hu.trans hx) (frechetPit_pos_of_mem_Ioo hmem)) hnull_c
    have hs_zero : frechetScaleMeasure 1 1 (Set.Iic x) = 0 :=
      measure_mono_null (Set.Iic_subset_Iic.mpr hx) (frechetScaleMeasure_Iic_zero 1 1)
    rw [hzero, hs_zero]
  · let u₀ : ℝ := Real.exp (-1 / x)
    have hu₀_pos : 0 < u₀ := Real.exp_pos _
    have hu₀_lt1 : u₀ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
    have hpre : (frechetPit ⁻¹' Set.Iic x) ∩ Set.Ioo 0 1 = Set.Ioc 0 u₀ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      refine ⟨fun ⟨hpit, hu0, _⟩ ↦ ⟨hu0, ?_⟩, fun ⟨hu0, hu_le⟩ ↦ ?_⟩
      · have hlog : Real.log u < 0 := Real.log_neg hu0 (by assumption)
        rw [frechetPit, div_le_iff_of_neg hlog] at hpit
        have hlog_le : Real.log u ≤ -1 / x := (le_div_iff₀' hx).mpr hpit
        exact (Real.log_le_iff_le_exp hu0).mp hlog_le
      · have hu1 : u < 1 := hu_le.trans_lt hu₀_lt1
        refine ⟨?_, hu0, hu1⟩
        have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
        rw [frechetPit, div_le_iff_of_neg hlog]
        exact (le_div_iff₀' hx).mp ((Real.log_le_iff_le_exp hu0).mpr hu_le)
    have hmeas_u : TauCeti.Probability.uniformMeasure 0 1 (frechetPit ⁻¹' Set.Iic x) =
        TauCeti.Probability.uniformMeasure 0 1 (Set.Ioc 0 u₀) := by
      rw [← hpre]
      exact (measure_inter_add_sdiff (frechetPit ⁻¹' Set.Iic x)
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))).symm.trans
        (by rw [measure_mono_null (Set.sdiff_subset_compl _ _) hnull_c, add_zero])
    have hu_val : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioc 0 u₀) = ENNReal.ofReal u₀ := by
      rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hu₀_lt1.le), Real.volume_Ioc, sub_zero]
    have hs_val : frechetScaleMeasure 1 1 (Set.Iic x) = ENNReal.ofReal u₀ := by
      have hcdf := cdf_frechetScaleMeasure_of_pos one_pos one_pos hx
      rw [div_one, Real.rpow_neg_one, show Real.exp (-x⁻¹) = u₀ by
        dsimp [u₀]; rw [neg_div, one_div]] at hcdf
      rw [← ENNReal.ofReal_toReal (measure_ne_top (frechetScaleMeasure 1 1) (Set.Iic x)),
        ← measureReal_def, ← cdf_eq_real, hcdf]
    rw [hmeas_u, hu_val, hs_val]

/-- Applying `frechetPit ∘ cdf μ` to any random variable `Y` with an atomless probability law
`μ` (`[NullSingletonClass μ]`) yields a unit Fréchet random variable (`Sections/inference.tex`
L115). -/
theorem hasLaw_frechetPit_of_nullSingleton {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hY : HasLaw Y μ P) :
    HasLaw (fun ω ↦ frechetPit (cdf μ (Y ω))) (frechetScaleMeasure 1 1) P := by
  have hm_pit : Measurable frechetPit := measurable_const.div Real.measurable_log
  have hm_cdf : Measurable (cdf μ) := (cdf μ).mono.measurable
  have hcomp : AEMeasurable (fun ω ↦ frechetPit (cdf μ (Y ω))) P :=
    (hm_pit.comp hm_cdf).comp_aemeasurable hY.aemeasurable
  refine ⟨hcomp, ?_⟩
  have hmap1 : P.map (fun ω ↦ frechetPit (cdf μ (Y ω))) =
      (P.map Y).map (frechetPit ∘ cdf μ) :=
    (AEMeasurable.map_map_of_aemeasurable (hm_pit.comp hm_cdf).aemeasurable
      hY.aemeasurable).symm
  have hmap2 : μ.map (frechetPit ∘ cdf μ) = (μ.map (cdf μ)).map frechetPit :=
    (Measure.map_map hm_pit hm_cdf).symm
  have hunif : volume.restrict (Set.Icc (0 : ℝ) 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hmap1, hY.map_eq, hmap2, Measure.cdf_map_eq_volume_restrict μ, hunif,
    map_frechetPit_uniformMeasure]

/-- Transforming unit Fréchet observations by `log` yields standard Gumbel margins
(`gumbelMeasure 0 1`, `Sections/illustration.tex` L3). -/
theorem map_log_frechetScaleMeasure :
    (frechetScaleMeasure 1 1).map Real.log = TauCeti.Probability.gumbelMeasure 0 1 := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 1) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos one_pos
  let _ : IsProbabilityMeasure ((frechetScaleMeasure 1 1).map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply Real.measurable_log measurableSet_Iic,
    TauCeti.Probability.gumbelMeasure_Iic one_pos 0 x, sub_zero, div_one]
  have hpre : (Real.log ⁻¹' Set.Iic x) ∩ Set.Ioi 0 = Set.Ioc 0 (Real.exp x) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨hle, hpos⟩ ↦ ⟨hpos, (Real.log_le_iff_le_exp hpos).mp hle⟩,
      fun ⟨hpos, hle⟩ ↦ ⟨(Real.log_le_iff_le_exp hpos).mpr hle, hpos⟩⟩
  have hnull : frechetScaleMeasure 1 1 (Set.Ioi 0)ᶜ = 0 := by
    rw [show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 by ext y; simp]
    exact frechetScaleMeasure_Iic_zero 1 1
  have hmeas_eq : frechetScaleMeasure 1 1 (Real.log ⁻¹' Set.Iic x) =
      frechetScaleMeasure 1 1 (Set.Iic (Real.exp x)) := by
    have h1 : frechetScaleMeasure 1 1 (Real.log ⁻¹' Set.Iic x) =
        frechetScaleMeasure 1 1 (Set.Ioc 0 (Real.exp x)) := by
      rw [← hpre]
      exact (measure_inter_add_sdiff _
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))).symm.trans
        (by rw [measure_mono_null (Set.sdiff_subset_compl _ _) hnull, add_zero])
    have h2 : frechetScaleMeasure 1 1 (Set.Iic (Real.exp x)) =
        frechetScaleMeasure 1 1 (Set.Ioc 0 (Real.exp x)) := by
      have hi : Set.Iic (Real.exp x) ∩ Set.Ioi 0 = Set.Ioc 0 (Real.exp x) := by
        ext y; simp [and_comm]
      rw [← hi]
      exact (measure_inter_add_sdiff _
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))).symm.trans
        (by rw [measure_mono_null (Set.sdiff_subset_compl _ _) hnull, add_zero])
    exact h1.trans h2.symm
  have hcdf := cdf_frechetScaleMeasure_of_pos one_pos one_pos (Real.exp_pos x)
  rw [div_one, Real.rpow_neg_one, ← Real.exp_neg] at hcdf
  rw [hmeas_eq, ← ENNReal.ofReal_toReal (measure_ne_top (frechetScaleMeasure 1 1)
      (Set.Iic (Real.exp x))), ← measureReal_def, ← cdf_eq_real, hcdf]

/-- Upper-tail Pareto quantile back-transform `F̂_Y⁻¹(v) = u_M * (d / (1 - v)) ^ (1 / c)` on
`v ∈ [1 - d, 1)` (`Sections/inference.tex` L115). -/
noncomputable def paretoTailQuantile (uM c d v : ℝ) : ℝ :=
  uM * (d / (1 - v)) ^ (1 / c)

/-- On `v ∈ (1 - d, 1)`, `paretoTailQuantile uM c d v` equals the canonical quantile of
`ProbabilityTheory.paretoMeasure uM c` evaluated at `1 - (1 - v) / d`. -/
theorem paretoTailQuantile_eq_quantile_paretoMeasure {uM c d v : ℝ} (hu : 0 < uM) (hc : 0 < c)
    (hd : 0 < d) (hv : v ∈ Set.Ioo (1 - d) 1) :
    paretoTailQuantile uM c d v = (paretoMeasure uM c).quantile (1 - (1 - v) / d) := by
  have hu_mem : 1 - (1 - v) / d ∈ Set.Ioo 0 1 :=
    ⟨sub_pos.mpr ((div_lt_one hd).mpr (by linarith [hv.1])),
      sub_lt_self 1 (div_pos (sub_pos.mpr hv.2) hd)⟩
  rw [TauCeti.Probability.quantile_paretoMeasure hu hc hu_mem, paretoTailQuantile,
    sub_sub_cancel, show (-1 / c) = -(1 / c) by ring,
    Real.rpow_neg (div_nonneg (sub_pos.mpr hv.2).le hd.le),
    ← Real.inv_rpow (div_nonneg (sub_pos.mpr hv.2).le hd.le), inv_div]

/-- On `v ∈ [1 - d, 1)`, `paretoTailQuantile uM c d v ≥ u_M`. -/
theorem paretoTailQuantile_ge_threshold {uM c d v : ℝ} (hu : 0 ≤ uM) (hc : 0 < c)
    (hv : v ∈ Set.Ico (1 - d) 1) :
    uM ≤ paretoTailQuantile uM c d v := by
  rw [paretoTailQuantile]
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have hge1 : 1 ≤ d / (1 - v) := (one_le_div h1v).mpr (by linarith [hv.1])
  exact le_mul_of_one_le_right hu (Real.one_le_rpow hge1 (by positivity))

/-- Right inverse of Eq. (5.6) on the corrected Pareto domain `v ∈ [1 - d, 1)`. -/
theorem one_sub_tail_paretoTailQuantile {uM c d v : ℝ} (hu : 0 < uM) (hc : 0 < c) (hd : 0 < d)
    (hv : v ∈ Set.Ico (1 - d) 1) :
    1 - d * (uM / paretoTailQuantile uM c d v) ^ c = v := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  rw [paretoTailQuantile, div_mul_eq_div_div, div_self hu.ne', one_div,
    ← Real.rpow_neg (div_pos hd h1v).le, ← Real.rpow_mul (div_pos hd h1v).le,
    show -(1 / c) * c = -1 by field_simp [hc.ne'],
    Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hd.ne', sub_sub_cancel]

/-- Left inverse of `paretoTailQuantile` on `y ∈ [u_M, ∞)`. -/
theorem paretoTailQuantile_one_sub_tail {uM c d y : ℝ} (hu : 0 < uM) (hc : 0 < c) (hd : 0 < d)
    (hy : uM ≤ y) :
    paretoTailQuantile uM c d (1 - d * (uM / y) ^ c) = y := by
  have hy_pos : 0 < y := hu.trans_le hy
  rw [paretoTailQuantile, sub_sub_cancel, div_mul_eq_div_div, div_self hd.ne', one_div,
    ← Real.rpow_neg (div_pos hu hy_pos).le, ← Real.rpow_mul (div_pos hu hy_pos).le,
    show -c * (1 / c) = -1 by field_simp [hc.ne'], Real.rpow_neg_one, inv_div,
    mul_div_cancel₀ _ hu.ne']

/-- **Erratum Counterexample Theorem (`Sections/inference.tex` L115)**: when `0 < d < 1 / 2`,
the interval `[d, 1)` stated in `Sections/inference.tex` L115 extends below `1 - d`, and at
`v = d`, `paretoTailQuantile uM c d d < u_M` (falling outside `[u_M, ∞)`). -/
theorem paretoTailQuantile_at_exceedProp_lt {uM c d : ℝ} (hu : 0 < uM) (hc : 0 < c) (hd0 : 0 < d)
    (hd2 : d < 1 / 2) :
    d < 1 - d ∧ paretoTailQuantile uM c d d < uM := by
  have hd_lt : d < 1 - d := by linarith
  refine ⟨hd_lt, ?_⟩
  rw [paretoTailQuantile]
  have hlt1 : d / (1 - d) < 1 := (div_lt_one (by linarith)).mpr hd_lt
  have hpow : (d / (1 - d)) ^ (1 / c) < 1 :=
    Real.rpow_lt_one (div_nonneg hd0.le (by linarith)) hlt1 (one_div_pos.mpr hc)
  exact mul_lt_of_lt_one_right hu hpow

/-- Thames River marginal parameter and back-transform verification (`Sections/illustration.tex` L3,
`Sections/inference.tex` L115): `u_M = 270.4` (`0.98`-quantile ↦ `d = 0.02`), `ĉ = 5.1 > 1`
(lighter tail than unit Fréchet), `paretoTailQuantile` drops below `u_M` at `v = d = 0.02`, and
recovers `[u_M, ∞)` cleanly on the corrected domain `v ∈ [1 - d, 1)`. -/
theorem thames_marginal_estimates_and_quantile_erratum :
    let uM : ℝ := 270.4
    let cHat : ℝ := 5.1
    let dHat : ℝ := 0.02
    1 < cHat ∧ dHat ∈ Set.Ioo 0 1 ∧ dHat < 1 - dHat ∧
      paretoTailQuantile uM cHat dHat dHat < uM ∧
      ∀ v ∈ Set.Ico (1 - dHat) 1,
        uM ≤ paretoTailQuantile uM cHat dHat v ∧
          1 - dHat * (uM / paretoTailQuantile uM cHat dHat v) ^ cHat = v := by
  let uM : ℝ := 270.4
  let cHat : ℝ := 5.1
  let dHat : ℝ := 0.02
  have ⟨h1, h2⟩ := paretoTailQuantile_at_exceedProp_lt
    (by norm_num : (0 : ℝ) < uM) (by norm_num : (0 : ℝ) < cHat)
    (by norm_num : (0 : ℝ) < dHat) (by norm_num : dHat < 1 / 2)
  refine ⟨by norm_num [cHat], ⟨by norm_num [dHat], by norm_num [dHat]⟩, h1, h2, fun v hv ↦
    ⟨paretoTailQuantile_ge_threshold (by norm_num) (by norm_num) hv,
      one_sub_tail_paretoTailQuantile (by norm_num) (by norm_num) (by norm_num) hv⟩⟩

end CombinedCdfAndPit

end Papers.arxiv_2403_16590

