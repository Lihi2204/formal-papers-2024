module

/- Source paper attribution (adapted work):
Authors: Fernanda Gutiérrez and Bernardo Subercaseaux
Title: Assortment Optimization for Conference Goodies with Indifferent Attendees
Source: arXiv:2403.03330v1 (https://arxiv.org/abs/2403.03330v1)
Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2403_03330.Model

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Infinite-Supply Uniform Coupling and Wald's Equation for First Emptying

This module formalizes the infinite-supply i.i.d. uniform draw coupling and the application of
Wald's first identity to the first emptying time $\tau$ from Gutiérrez and Subercaseaux,
*Assortment Optimization for Conference Goodies with Indifferent Attendees*.

On the canonical infinite-supply draw space `ℕ → Fin K` equipped with the product measure
`uniformDraws hK := Measure.infinitePi (fun _ ↦ uniformFinKMeasure hK)`, each coordinate draw is
uniform on `Fin K`, the coordinate indicators `indepDraw c k` are i.i.d. Bernoulli($1/K$) random
variables with cumulative counts `drawCount c t`, and the coupled first-emptying stopping time
`tauDraw n₀` hits its target threshold by round `1 + ∑ c, (n₀ c - 1) ≤ ∑ c, n₀ c` deterministically.
For `1 < K` and positive initial stocks, a bijection between pre-absorption draw prefixes and valid
prefixes of Model $\mathcal{M}$ establishes exact equality of the joint laws of
`(firstEmptyTime, firstEmptyType)` under `assortmentLaw n₀` and `(tauDraw n₀, firstEmptyTypeDraw)`
under `uniformDraws`, yielding both the binomial upper bound for `firstEmptyTime ≤ n` with
`firstEmptyType = m` and Wald's upper bound `expectedFirstEmptyTime n₀ ≤ K * min_c n₀ c`.

## Main declarations

- `Papers.arxiv_2403_03330.uniformFinKPMF`,
  `Papers.arxiv_2403_03330.uniformFinKMeasure`,
  `Papers.arxiv_2403_03330.uniformDraws`,
  `Papers.arxiv_2403_03330.iIndepFun_eval_uniformDraws`: uniform distribution on `Fin K`
  (`0 < K`), infinite-supply i.i.d. product draw law `ℕ → Fin K`, and mutual independence of
  coordinate draws.
- `Papers.arxiv_2403_03330.indepDraw`,
  `Papers.arxiv_2403_03330.drawCount`,
  `Papers.arxiv_2403_03330.identDistrib_indepDraw`,
  `Papers.arxiv_2403_03330.integrable_indepDraw`,
  `Papers.arxiv_2403_03330.integral_indepDraw`,
  `Papers.arxiv_2403_03330.hasLaw_drawCount_binomial`: indicator sequence $X^{(c)}_k$,
  cumulative draw counts `drawCount c t`, i.i.d. Bernoulli($1/K$) law, and exact binomial law
  `Bin(n, 1 / K)`.
- `Papers.arxiv_2403_03330.tauDraw`,
  `Papers.arxiv_2403_03330.tauDrawStoppingTime`,
  `Papers.arxiv_2403_03330.firstEmptyTypeDraw`,
  `Papers.arxiv_2403_03330.isStoppingTime_tauDrawStoppingTime`: coupled first-emptying time
  and type on `ℕ → Fin K`, deterministic pigeonhole bounds, uniqueness of the emptied type, and
  stopping-time property with respect to `prefixFiltration`.
- `Papers.arxiv_2403_03330.assortmentLaw_firstEmptyTime_and_firstEmptyType_eq`,
  `Papers.arxiv_2403_03330.assortmentLaw_firstEmptyTime_eq`,
  `Papers.arxiv_2403_03330.identDistrib_firstEmpty_pair_tauDraw`,
  `Papers.arxiv_2403_03330.identDistrib_firstEmptyTime_tauDraw`,
  `Papers.arxiv_2403_03330.expectedFirstEmptyTime_eq_integral_tauDraw`,
  `Papers.arxiv_2403_03330.prob_firstEmptyType_and_firstEmptyTime_le_le_bin`: exact joint law
  equality between Model $\mathcal{M}$ and the uniform draw coupling, expectation identity, and
  binomial tail coupling inequality.
- `Papers.arxiv_2403_03330.minStock`,
  `Papers.arxiv_2403_03330.integral_drawCount_tauDraw_eq`,
  `Papers.arxiv_2403_03330.expectedFirstEmptyTime_le_mul_min`,
  `Papers.arxiv_2403_03330.expectedHappy_fin_two_le_two_mul_min`: minimum stock
  $\min_c n_c$, Wald's first identity applied to `drawCount c (tauDraw n₀ ·)`, the upper bound
  $\mathbb{E}[\tau] \le K \cdot \min_c n_c$, and the $K = 2$ corollary
  $h(n_1, n_2) \le 2 \min(n_1, n_2)$.

## Source correspondence

Compiled TeX references in `arXiv:2403.03330`:
- `k-3.tex` (lines 8–17): `\label{lemma:wald}` (`expectedFirstEmptyTime_le_mul_min`) and the
  $K = 2$ specialization (`expectedHappy_fin_two_le_two_mul_min`).
- `appendix.tex` (lines 4–58): infinite-supply i.i.d. indicator coupling (`uniformDraws`,
  `indepDraw`, `drawCount`, `tauDraw`), joint distribution match with Model $\mathcal{M}$
  (`assortmentLaw_firstEmptyTime_and_firstEmptyType_eq`,
  `expectedFirstEmptyTime_eq_integral_tauDraw`), and proof of `\label{lemma:wald}` via Wald's
  equation (`integral_drawCount_tauDraw_eq`, `expectedFirstEmptyTime_le_mul_min`).
- `chernof-stuff.tex` (lines 83–111): binomial draw law (`hasLaw_drawCount_binomial`) and
  coupling inequality $\Pr[p = m \land \tau \le n] \le \Pr[\mathrm{Bin}(n, 1/K) \ge n_m]$
  (`prob_firstEmptyType_and_firstEmptyTime_le_le_bin`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal unitInterval

namespace Papers.arxiv_2403_03330

/-! ### Infinite-supply i.i.d. uniform draw space -/

/-- Uniform probability mass function on `Fin K` for `0 < K`. -/
def uniformFinKPMF {K : ℕ} (hK : 0 < K) : PMF (Fin K) :=
  PMF.ofFinset (fun _ : Fin K ↦ (K : ℝ≥0∞)⁻¹) Finset.univ
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top K))
    (fun _ h ↦ absurd (Finset.mem_univ _) h)

/-- Definitional unfolding of `uniformFinKPMF`. -/
theorem uniformFinKPMF_def {K : ℕ} (hK : 0 < K) :
    uniformFinKPMF hK =
      PMF.ofFinset (fun _ : Fin K ↦ (K : ℝ≥0∞)⁻¹) Finset.univ
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top K))
        (fun _ h ↦ absurd (Finset.mem_univ _) h) := rfl

/-- Pointwise evaluation of `uniformFinKPMF`. -/
@[simp, grind =]
theorem uniformFinKPMF_apply {K : ℕ} (hK : 0 < K) (c : Fin K) :
    uniformFinKPMF hK c = (K : ℝ≥0∞)⁻¹ := rfl

/-- Uniform probability measure on `Fin K` (`0 < K`). -/
def uniformFinKMeasure {K : ℕ} (hK : 0 < K) : Measure (Fin K) :=
  (uniformFinKPMF hK).toMeasure

/-- Definitional unfolding of `uniformFinKMeasure`. -/
theorem uniformFinKMeasure_def {K : ℕ} (hK : 0 < K) :
    uniformFinKMeasure hK = (uniformFinKPMF hK).toMeasure := rfl

/-- `uniformFinKMeasure hK` is a probability measure. -/
instance instIsProbabilityMeasureUniformFinKMeasure {K : ℕ} (hK : 0 < K) :
    IsProbabilityMeasure (uniformFinKMeasure hK) := by
  rw [uniformFinKMeasure_def]
  infer_instance

/-- `uniformFinKMeasure hK` coincides with `Measure.uniformOfFinset Finset.univ`. -/
theorem uniformFinKMeasure_eq_uniformOfFinset {K : ℕ} (hK : 0 < K) :
    uniformFinKMeasure hK = Measure.uniformOfFinset (Finset.univ : Finset (Fin K)) := by
  refine Measure.ext_of_singleton fun c ↦ ?_
  rw [uniformFinKMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformFinKPMF_apply, Measure.uniformOfFinset_apply_singleton, ite_eq_left (Finset.mem_univ c),
    Finset.card_univ, Fintype.card_fin]

/-- Singleton probability mass of `uniformFinKMeasure hK`. -/
@[simp, grind =]
theorem uniformFinKMeasure_apply_singleton {K : ℕ} (hK : 0 < K) (c : Fin K) :
    uniformFinKMeasure hK {c} = (K : ℝ≥0∞)⁻¹ := by
  rw [uniformFinKMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformFinKPMF_apply]

/-- Infinite-supply i.i.d. uniform draw measure on `ℕ → Fin K` (`0 < K`). -/
def uniformDraws {K : ℕ} (hK : 0 < K) : Measure (ℕ → Fin K) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformFinKMeasure hK)

/-- Definitional unfolding of `uniformDraws`. -/
theorem uniformDraws_def {K : ℕ} (hK : 0 < K) :
    uniformDraws hK = Measure.infinitePi (fun _ : ℕ ↦ uniformFinKMeasure hK) := rfl

/-- `uniformDraws hK` is a probability measure. -/
instance instIsProbabilityMeasureUniformDraws {K : ℕ} (hK : 0 < K) :
    IsProbabilityMeasure (uniformDraws hK) := by
  rw [uniformDraws_def]
  infer_instance

/-- Coordinate draws `(k, ω) ↦ ω k` are mutually independent under `uniformDraws hK`. -/
theorem iIndepFun_eval_uniformDraws {K : ℕ} (hK : 0 < K) :
    iIndepFun (fun k (ω : ℕ → Fin K) ↦ ω k) (uniformDraws hK) := by
  rw [uniformDraws_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : Fin K) ↦ x) (fun _ ↦ measurable_id)

/-- Under `uniformDraws hK`, any fixed length-`t` draw prefix has probability `(K : ℝ≥0∞)⁻¹ ^ t`. -/
theorem uniformDraws_prefix_eq {K : ℕ} (hK : 0 < K) {t : ℕ} (v : Fin t → Fin K) :
    uniformDraws hK {ω | ∀ i : Fin t, ω i.1 = v i} = ((K : ℝ≥0∞)⁻¹) ^ t := by
  let S : ℕ → Set (Fin K) := fun k ↦ if hk : k < t then {v ⟨k, hk⟩} else Set.univ
  have hset : {ω : ℕ → Fin K | ∀ i : Fin t, ω i.1 = v i} =
      Set.pi (Finset.range t : Set ℕ) S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, S]
    constructor
    · intro h k hk
      rw [dite_eq_left hk]
      exact h ⟨k, hk⟩
    · intro h i
      have hi := h i.1 i.2
      rwa [dite_eq_left i.2] at hi
  rw [hset, uniformDraws_def, Measure.infinitePi_pi]
  · calc
      ∏ k ∈ Finset.range t, uniformFinKMeasure hK (S k)
        = ∏ _k ∈ Finset.range t, (K : ℝ≥0∞)⁻¹ := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hk' : k < t := Finset.mem_range.mp hk
          simp [S, hk', uniformFinKMeasure_apply_singleton]
      _ = ((K : ℝ≥0∞)⁻¹) ^ t := by simp
  · intro k _
    by_cases hk : k < t <;> simp [S, hk]

/-- Bernoulli indicator `X^{(c)}_k(ω)` recording whether the `k`-th draw picks type `c`. -/
def indepDraw {K : ℕ} (c : Fin K) (k : ℕ) (ω : ℕ → Fin K) : ℝ :=
  if ω k = c then 1 else 0

/-- Definitional unfolding of `indepDraw`. -/
theorem indepDraw_def {K : ℕ} (c : Fin K) (k : ℕ) (ω : ℕ → Fin K) :
    indepDraw c k ω = if ω k = c then 1 else 0 := rfl

/-- `indepDraw c k` is measurable on `ℕ → Fin K`. -/
theorem measurable_indepDraw {K : ℕ} (c : Fin K) (k : ℕ) :
    Measurable (indepDraw c k) := by
  have heq : indepDraw c k = (fun x : Fin K ↦ if x = c then (1 : ℝ) else 0) ∘ (fun ω ↦ ω k) := by
    ext ω
    simp [indepDraw_def]
  rw [heq]
  exact (measurable_of_countable _).comp (measurable_pi_apply k)

/-- For a fixed type `c`, the indicators `(indepDraw c k)_k` are mutually independent under
`uniformDraws hK`. -/
theorem iIndepFun_indepDraw {K : ℕ} (hK : 0 < K) (c : Fin K) :
    iIndepFun (indepDraw c) (uniformDraws hK) := by
  have hcomp : indepDraw c = fun k ω ↦ (fun x : Fin K ↦ if x = c then (1 : ℝ) else 0) (ω k) := by
    ext k ω
    simp [indepDraw_def]
  rw [hcomp]
  exact (iIndepFun_eval_uniformDraws hK).comp (fun _ (x : Fin K) ↦ if x = c then (1 : ℝ) else 0)
    (fun _ ↦ measurable_of_countable _)

/-- For a fixed type `c` and any round `k`, `indepDraw c k` and `indepDraw c 0` are identically
distributed under `uniformDraws hK`. -/
theorem identDistrib_indepDraw {K : ℕ} (hK : 0 < K) (c : Fin K) (k : ℕ) :
    IdentDistrib (indepDraw c k) (indepDraw c 0) (uniformDraws hK) (uniformDraws hK) := by
  refine ⟨(measurable_indepDraw c k).aemeasurable, (measurable_indepDraw c 0).aemeasurable, ?_⟩
  have hmap : ∀ j : ℕ, (uniformDraws hK).map (indepDraw c j) =
      (uniformFinKMeasure hK).map (fun x : Fin K ↦ if x = c then (1 : ℝ) else 0) := by
    intro j
    let f : Fin K → ℝ := fun x ↦ if x = c then 1 else 0
    have heq : indepDraw c j = f ∘ (fun ω : ℕ → Fin K ↦ ω j) := by
      ext ω
      simp [f, indepDraw_def]
    rw [heq, ← Measure.map_map (measurable_of_countable f) (measurable_pi_apply j),
      uniformDraws_def, Measure.infinitePi_map_eval]
  rw [hmap k, hmap 0]

/-- `indepDraw c k` is integrable under `uniformDraws hK`. -/
theorem integrable_indepDraw {K : ℕ} (hK : 0 < K) (c : Fin K) (k : ℕ) :
    Integrable (indepDraw c k) (uniformDraws hK) := by
  refine Integrable.of_bound (measurable_indepDraw c k).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [indepDraw_def, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- Expectation of `indepDraw c k` under `uniformDraws hK` equals `(K : ℝ)⁻¹`. -/
theorem integral_indepDraw {K : ℕ} (hK : 0 < K) (c : Fin K) (k : ℕ) :
    ∫ ω, indepDraw c k ω ∂(uniformDraws hK) = (K : ℝ)⁻¹ := by
  let f : Fin K → ℝ := fun x ↦ if x = c then 1 else 0
  have heq : (fun ω : ℕ → Fin K ↦ indepDraw c k ω) = fun ω ↦ f (ω k) := by
    ext ω
    simp [f, indepDraw_def]
  rw [heq, ← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, uniformDraws_def,
    Measure.infinitePi_map_eval]
  have hind : f = Set.indicator {c} 1 := by
    ext x
    simp [f, Set.indicator]
  rw [hind, integral_indicator_one (measurableSet_singleton c), measureReal_def,
    uniformFinKMeasure_apply_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Cumulative number of draws of goodie type `c` during the first `t` rounds (`0, …, t - 1`). -/
def drawCount {K : ℕ} (c : Fin K) (t : ℕ) (ω : ℕ → Fin K) : ℕ :=
  ∑ k ∈ Finset.range t, if ω k = c then 1 else 0

/-- Definitional unfolding of `drawCount`. -/
theorem drawCount_def {K : ℕ} (c : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    drawCount c t ω = ∑ k ∈ Finset.range t, if ω k = c then 1 else 0 := rfl

/-- At time `0`, `drawCount c 0 ω = 0`. -/
@[simp, grind =]
theorem drawCount_zero {K : ℕ} (c : Fin K) (ω : ℕ → Fin K) :
    drawCount c 0 ω = 0 := by
  simp [drawCount_def]

/-- Step-one recurrence for `drawCount`. -/
@[simp, grind =]
theorem drawCount_succ {K : ℕ} (c : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    drawCount c (t + 1) ω = drawCount c t ω + if ω t = c then 1 else 0 := by
  rw [drawCount_def, Finset.sum_range_succ, drawCount_def]

/-- `drawCount c · ω` is nondecreasing in time `t`. -/
theorem drawCount_mono {K : ℕ} (c : Fin K) (ω : ℕ → Fin K) :
    Monotone (fun t ↦ drawCount c t ω) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [drawCount_succ]
    exact Nat.le_add_right _ _

/-- In `t` rounds, `drawCount c t ω ≤ t`. -/
theorem drawCount_le {K : ℕ} (c : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    drawCount c t ω ≤ t := by
  rw [drawCount_def]
  calc
    (∑ k ∈ Finset.range t, if ω k = c then 1 else 0) ≤ ∑ _k ∈ Finset.range t, 1 :=
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = t := by simp

/-- At every time `t`, the draw counts across all types `c : Fin K` sum to `t`. -/
theorem sum_drawCount_eq {K : ℕ} (t : ℕ) (ω : ℕ → Fin K) :
    ∑ c : Fin K, drawCount c t ω = t := by
  simp only [drawCount_def]
  rw [Finset.sum_comm]
  calc
    ∑ k ∈ Finset.range t, ∑ c : Fin K, (if ω k = c then 1 else 0)
      = ∑ _k ∈ Finset.range t, 1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
    _ = t := by simp

/-- `drawCount c t` is measurable on `ℕ → Fin K`. -/
theorem measurable_drawCount {K : ℕ} (c : Fin K) (t : ℕ) :
    Measurable (drawCount c t) := by
  have heq : drawCount c t = fun ω ↦ ∑ k ∈ Finset.range t, if ω k = c then 1 else 0 := rfl
  rw [heq]
  exact Finset.measurable_sum (Finset.range t) fun k _ ↦
    (measurable_of_countable (fun x : Fin K ↦ if x = c then (1 : ℕ) else 0)).comp
      (measurable_pi_apply k)

/-- `(drawCount c t ω : ℝ)` coincides with `partialSumProcess (indepDraw c) t ω`. -/
theorem natCast_drawCount_eq_partialSumProcess {K : ℕ} (c : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    (drawCount c t ω : ℝ) = partialSumProcess (indepDraw c) t ω := by
  rw [drawCount_def, partialSumProcess_def]
  simp [indepDraw_def]

/-- Under `uniformDraws hK`, `drawCount c n` has binomial law `Bin(n, 1 / K)`. -/
theorem hasLaw_drawCount_binomial {K : ℕ} (hK : 0 < K) (c : Fin K) (n : ℕ) :
    HasLaw (drawCount c n)
      (Bin(n, (⟨(K : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg K),
        inv_le_one_of_one_le₀ (by exact_mod_cast hK)⟩ : unitInterval)))
      (uniformDraws hK) := by
  let p : unitInterval :=
    ⟨(K : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg K),
      inv_le_one_of_one_le₀ (by exact_mod_cast hK)⟩
  let f : Fin K → ℕ := fun x ↦ if x = c then 1 else 0
  let B : Fin n → (ℕ → Fin K) → ℕ := fun i ω ↦ f (ω i.1)
  have hindep : iIndepFun B (uniformDraws hK) := by
    have hpre : iIndepFun (fun (i : Fin n) (ω : ℕ → Fin K) ↦ ω i.1) (uniformDraws hK) :=
      (iIndepFun_eval_uniformDraws hK).precomp Fin.val_injective
    exact hpre.comp (fun _ ↦ f) (fun _ ↦ measurable_of_countable f)
  have hB_law : ∀ i : Fin n, HasLaw (B i) Ber((1 : ℕ), 0, p) (uniformDraws hK) := by
    intro i
    have hmeas : Measurable (B i) :=
      (measurable_of_countable f).comp (measurable_pi_apply i.1)
    refine ⟨hmeas.aemeasurable, ?_⟩
    refine Measure.ext_of_singleton fun m ↦ ?_
    have heq : B i = f ∘ (fun ω : ℕ → Fin K ↦ ω i.1) := rfl
    rw [heq, ← Measure.map_map (measurable_of_countable f) (measurable_pi_apply i.1),
      uniformDraws_def, Measure.infinitePi_map_eval,
      Measure.map_apply (measurable_of_countable f) (measurableSet_singleton m)]
    have hp_val : (unitInterval.toNNReal p : ℝ≥0∞) = (K : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      change ENNReal.ofReal (K : ℝ)⁻¹ = (K : ℝ≥0∞)⁻¹
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hK), ENNReal.ofReal_natCast]
    have hσp_val : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = 1 - (K : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      have hsymm : ((unitInterval.symm p : unitInterval) : ℝ) = 1 - (K : ℝ)⁻¹ := rfl
      rw [hsymm, ENNReal.ofReal_sub _ (inv_nonneg.mpr (Nat.cast_nonneg K)), ENNReal.ofReal_one,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hK), ENNReal.ofReal_natCast]
    rcases m with _ | _ | m
    · have hpre : f ⁻¹' {0} = ({c} : Set (Fin K))ᶜ := by
        ext x
        simp [f]
      rw [hpre, measure_compl (measurableSet_singleton c) (measure_ne_top _ _),
        uniformFinKMeasure_apply_singleton, measure_univ,
        bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl,
        hσp_val]
    · have hpre : f ⁻¹' {1} = ({c} : Set (Fin K)) := by
        ext x
        simp [f]
      rw [hpre, uniformFinKMeasure_apply_singleton,
        bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp),
        hp_val]
    · have hpre : f ⁻¹' {m + 2} = ∅ := by
        ext x
        simp only [f, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> simp
      rw [hpre, measure_empty,
        bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton (m + 2))
          (by simp) (by simp)]
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hB_law
  have hsum_eq : (fun ω : ℕ → Fin K ↦ ∑ i : Fin n, B i ω) = drawCount c n := by
    ext ω
    simp only [B, drawCount_def]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ if ω k = c then 1 else 0) n
  rw [hsum_eq, Fintype.card_fin] at hsum_law
  exact hsum_law

/-! ### Coupled first-emptying stopping time and deterministic bounds -/

/-- First emptying time in the infinite-supply uniform draw coupling: the smallest round `t`
at which some goodie type `c` has been drawn at least `n₀ c` times. -/
def tauDraw {K : ℕ} (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) : ℕ :=
  sInf {t : ℕ | ∃ c : Fin K, n₀ c ≤ drawCount c t ω}

/-- Definitional unfolding of `tauDraw`. -/
theorem tauDraw_def {K : ℕ} (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) :
    tauDraw n₀ ω = sInf {t : ℕ | ∃ c : Fin K, n₀ c ≤ drawCount c t ω} := rfl

/-- Extended-valued stopping time corresponding to `tauDraw`. -/
def tauDrawStoppingTime {K : ℕ} (n₀ : Fin K → ℕ) : (ℕ → Fin K) → WithTop ℕ :=
  fun ω ↦ (tauDraw n₀ ω : WithTop ℕ)

/-- Definitional unfolding of `tauDrawStoppingTime`. -/
theorem tauDrawStoppingTime_def {K : ℕ} (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) :
    tauDrawStoppingTime n₀ ω = (tauDraw n₀ ω : WithTop ℕ) := rfl

/-- First emptying type in the uniform draw coupling: the smallest `c : Fin K` satisfying
`n₀ c ≤ drawCount c (tauDraw n₀ ω) ω`, defaulting to `⟨0, hK⟩` if none exists. -/
def firstEmptyTypeDraw {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) : Fin K :=
  if h : (Finset.univ.filter (fun c : Fin K ↦ n₀ c ≤ drawCount c (tauDraw n₀ ω) ω)).Nonempty then
    (Finset.univ.filter (fun c : Fin K ↦ n₀ c ≤ drawCount c (tauDraw n₀ ω) ω)).min' h
  else
    ⟨0, hK⟩

/-- Definitional unfolding of `firstEmptyTypeDraw`. -/
theorem firstEmptyTypeDraw_def {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) :
    firstEmptyTypeDraw hK n₀ ω =
      if h : (Finset.univ.filter
          (fun c : Fin K ↦ n₀ c ≤ drawCount c (tauDraw n₀ ω) ω)).Nonempty then
        (Finset.univ.filter
          (fun c : Fin K ↦ n₀ c ≤ drawCount c (tauDraw n₀ ω) ω)).min' h
      else
        ⟨0, hK⟩ := rfl

/-- By pigeonhole, for `0 < K`, some goodie type reaches its threshold by time `∑ c, n₀ c`. -/
theorem exists_le_drawCount {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) :
    ∃ c : Fin K, n₀ c ≤ drawCount c (∑ d : Fin K, n₀ d) ω := by
  by_contra hnone
  push Not at hnone
  have hlt : ∑ c : Fin K, drawCount c (∑ d : Fin K, n₀ d) ω < ∑ c : Fin K, n₀ c :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun c _ ↦ hnone c
  rw [sum_drawCount_eq] at hlt
  exact lt_irrefl _ hlt

/-- For `0 < K`, `tauDraw n₀ ω ≤ ∑ c, n₀ c` everywhere. -/
theorem tauDraw_le_sum {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) :
    tauDraw n₀ ω ≤ ∑ c : Fin K, n₀ c :=
  Nat.sInf_le (exists_le_drawCount hK n₀ ω)

/-- For any `n₀ : Fin K → ℕ`, `tauDraw n₀ ω ≤ 1 + ∑ c, (n₀ c - 1)` everywhere. -/
theorem tauDraw_le_one_add_sum_sub_one {K : ℕ} (n₀ : Fin K → ℕ) (ω : ℕ → Fin K) :
    tauDraw n₀ ω ≤ 1 + ∑ c : Fin K, (n₀ c - 1) := by
  refine Nat.sInf_le ?_
  dsimp only [Set.mem_ofPred_eq]
  by_contra hnone
  push Not at hnone
  have hle : ∑ c : Fin K, drawCount c (1 + ∑ d : Fin K, (n₀ d - 1)) ω ≤
      ∑ c : Fin K, (n₀ c - 1) :=
    Finset.sum_le_sum fun c _ ↦ Nat.le_sub_one_of_lt (hnone c)
  rw [sum_drawCount_eq] at hle
  omega

/-- For `0 < K` and positive initial stocks, `1 ≤ tauDraw n₀ ω` everywhere. -/
theorem one_le_tauDraw {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c : Fin K, 0 < n₀ c) (ω : ℕ → Fin K) :
    1 ≤ tauDraw n₀ ω := by
  have hmem : ∃ c : Fin K, n₀ c ≤ drawCount c (tauDraw n₀ ω) ω :=
    Nat.sInf_mem (⟨∑ d : Fin K, n₀ d, exists_le_drawCount hK n₀ ω⟩ :
      {t : ℕ | ∃ c : Fin K, n₀ c ≤ drawCount c t ω}.Nonempty)
  rcases hmem with ⟨c, hc⟩
  exact Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, drawCount_zero] at hc
    exact (Nat.not_le_of_gt (hpos c)) hc

/-- Strictly before `tauDraw n₀ ω`, every type has strictly fewer than `n₀ c` draws. -/
theorem drawCount_lt_of_lt_tauDraw {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K} {t : ℕ}
    (ht : t < tauDraw n₀ ω) (c : Fin K) :
    drawCount c t ω < n₀ c := by
  by_contra hle
  rw [tauDraw_def] at ht
  exact (Nat.sInf_le (s := {s : ℕ | ∃ d : Fin K, n₀ d ≤ drawCount d s ω})
    ⟨c, Nat.not_lt.mp hle⟩).not_gt ht

/-- At time `tauDraw n₀ ω`, every type has at most `n₀ c` draws. -/
theorem drawCount_tauDraw_le {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c : Fin K, 0 < n₀ c) (c : Fin K) (ω : ℕ → Fin K) :
    drawCount c (tauDraw n₀ ω) ω ≤ n₀ c := by
  have hge1 := one_le_tauDraw hK hpos ω
  have hlt : tauDraw n₀ ω - 1 < tauDraw n₀ ω := by omega
  have hprev := drawCount_lt_of_lt_tauDraw hlt c
  have hsucc : tauDraw n₀ ω = (tauDraw n₀ ω - 1) + 1 := (Nat.sub_add_cancel hge1).symm
  rw [hsucc, drawCount_succ]
  split_ifs <;> omega

/-- At time `tauDraw n₀ ω`, the type drawn at round `tauDraw n₀ ω - 1` reaches exactly `n₀`. -/
theorem drawCount_tauDraw_eq_self {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c : Fin K, 0 < n₀ c) (ω : ℕ → Fin K) :
    drawCount (ω (tauDraw n₀ ω - 1)) (tauDraw n₀ ω) ω = n₀ (ω (tauDraw n₀ ω - 1)) := by
  have hge1 := one_le_tauDraw hK hpos ω
  have hmem : ∃ c : Fin K, n₀ c ≤ drawCount c (tauDraw n₀ ω) ω :=
    Nat.sInf_mem (⟨∑ d : Fin K, n₀ d, exists_le_drawCount hK n₀ ω⟩ :
      {t : ℕ | ∃ c : Fin K, n₀ c ≤ drawCount c t ω}.Nonempty)
  rcases hmem with ⟨c, hc⟩
  have hlt : tauDraw n₀ ω - 1 < tauDraw n₀ ω := by omega
  have hsucc : tauDraw n₀ ω = (tauDraw n₀ ω - 1) + 1 := (Nat.sub_add_cancel hge1).symm
  have hce : c = ω (tauDraw n₀ ω - 1) := by
    by_contra hne
    have hcnt : drawCount c (tauDraw n₀ ω) ω = drawCount c (tauDraw n₀ ω - 1) ω := by
      conv_lhs => rw [hsucc, drawCount_succ]
      rw [ite_eq_right (Ne.symm hne), add_zero]
    rw [hcnt] at hc
    exact (drawCount_lt_of_lt_tauDraw hlt c).not_ge hc
  subst hce
  exact le_antisymm (drawCount_tauDraw_le hK hpos _ ω) hc

/-- For `0 < K` and positive initial stocks, at `tauDraw n₀ ω` there is a unique type reaching
`n₀ c`, namely `ω (tauDraw n₀ ω - 1)`, which coincides with `firstEmptyTypeDraw hK n₀ ω`. -/
theorem unique_empty_at_tauDraw {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c : Fin K, 0 < n₀ c) (ω : ℕ → Fin K) :
    (∃! c : Fin K, drawCount c (tauDraw n₀ ω) ω = n₀ c) ∧
      firstEmptyTypeDraw hK n₀ ω = ω (tauDraw n₀ ω - 1) := by
  have hge1 := one_le_tauDraw hK hpos ω
  have hlt : tauDraw n₀ ω - 1 < tauDraw n₀ ω := by omega
  have hsucc : tauDraw n₀ ω = (tauDraw n₀ ω - 1) + 1 := (Nat.sub_add_cancel hge1).symm
  have hself := drawCount_tauDraw_eq_self hK hpos ω
  have hne_lt : ∀ d : Fin K, d ≠ ω (tauDraw n₀ ω - 1) →
      drawCount d (tauDraw n₀ ω) ω < n₀ d := by
    intro d hd
    have hcnt : drawCount d (tauDraw n₀ ω) ω = drawCount d (tauDraw n₀ ω - 1) ω := by
      conv_lhs => rw [hsucc, drawCount_succ]
      rw [ite_eq_right (Ne.symm hd), add_zero]
    rw [hcnt]
    exact drawCount_lt_of_lt_tauDraw hlt d
  have huniq : ∃! c : Fin K, drawCount c (tauDraw n₀ ω) ω = n₀ c := by
    refine ⟨ω (tauDraw n₀ ω - 1), hself, fun d hd ↦ ?_⟩
    by_contra hne
    exact (hne_lt d hne).ne hd
  have hfilter : Finset.univ.filter (fun c : Fin K ↦ n₀ c ≤ drawCount c (tauDraw n₀ ω) ω) =
      {ω (tauDraw n₀ ω - 1)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hd
      by_contra hne
      exact (hne_lt d hne).not_ge hd
    · intro hd
      rw [hd, hself]
  have htype : firstEmptyTypeDraw hK n₀ ω = ω (tauDraw n₀ ω - 1) := by
    rw [firstEmptyTypeDraw_def]
    split_ifs with hne
    · simp [hfilter]
    · rw [hfilter] at hne
      exact absurd ⟨_, Finset.mem_singleton_self _⟩ hne
  exact ⟨huniq, htype⟩

/-- For `0 < K` and positive initial stocks, `firstEmptyTypeDraw hK n₀ ω = ω (tauDraw n₀ ω - 1)`. -/
theorem firstEmptyTypeDraw_eq {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c : Fin K, 0 < n₀ c) (ω : ℕ → Fin K) :
    firstEmptyTypeDraw hK n₀ ω = ω (tauDraw n₀ ω - 1) :=
  (unique_empty_at_tauDraw hK hpos ω).2

/-- At time `tauDraw n₀ ω`, the first emptying type has been drawn exactly `n₀` times. -/
theorem drawCount_tauDraw_firstEmptyTypeDraw {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c : Fin K, 0 < n₀ c) (ω : ℕ → Fin K) :
    drawCount (firstEmptyTypeDraw hK n₀ ω) (tauDraw n₀ ω) ω =
      n₀ (firstEmptyTypeDraw hK n₀ ω) := by
  rw [firstEmptyTypeDraw_eq hK hpos ω]
  exact drawCount_tauDraw_eq_self hK hpos ω

/-- For `0 < K`, `tauDrawStoppingTime n₀` is a stopping time with respect to the prefix filtration
of `(ℕ → Fin K)`. -/
theorem isStoppingTime_tauDrawStoppingTime {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) :
    IsStoppingTime
      (prefixFiltration (fun n (ω : ℕ → Fin K) ↦ ω n) (fun n ↦ measurable_pi_apply n))
      (tauDrawStoppingTime n₀) := by
  let ℱ := prefixFiltration (fun n (ω : ℕ → Fin K) ↦ ω n) (fun n ↦ measurable_pi_apply n)
  intro n
  have hset : {ω : ℕ → Fin K | tauDrawStoppingTime n₀ ω ≤ (n : WithTop ℕ)} =
      ⋃ c : Fin K, {ω : ℕ → Fin K | n₀ c ≤ drawCount c n ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, tauDrawStoppingTime_def, Nat.cast_le, Set.mem_iUnion]
    constructor
    · intro hle
      have hne : {t : ℕ | ∃ c : Fin K, n₀ c ≤ drawCount c t ω}.Nonempty :=
        ⟨∑ d : Fin K, n₀ d, exists_le_drawCount hK n₀ ω⟩
      rcases Nat.sInf_mem hne with ⟨c, hc⟩
      exact ⟨c, hc.trans (drawCount_mono c ω hle)⟩
    · rintro ⟨c, hc⟩
      exact Nat.sInf_le ⟨c, hc⟩
  change MeasurableSet[ℱ n] {ω : ℕ → Fin K | tauDrawStoppingTime n₀ ω ≤ (n : WithTop ℕ)}
  rw [hset]
  refine MeasurableSet.iUnion fun c ↦ ?_
  have hmeas_dc : Measurable[ℱ n] (drawCount c n) := by
    have heq : drawCount c n = fun ω ↦ ∑ k ∈ Finset.range n, if ω k = c then 1 else 0 := rfl
    rw [heq]
    refine Finset.measurable_sum (m := ℱ n) (Finset.range n) fun k hk ↦ ?_
    have hmk : Measurable[ℱ n] (fun ω : ℕ → Fin K ↦ ω k) :=
      measurable_prefixFiltration_of_lt _ (fun m ↦ measurable_pi_apply m) (Finset.mem_range.mp hk)
    exact (measurable_of_countable (fun x : Fin K ↦ if x = c then (1 : ℕ) else 0)).comp hmk
  exact hmeas_dc (measurableSet_Ici)

/-- `tauDraw n₀` is measurable on `ℕ → Fin K` (`0 < K`). -/
theorem measurable_tauDraw {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) :
    Measurable (tauDraw n₀) := by
  have heq : tauDraw n₀ = fun ω ↦ (tauDrawStoppingTime n₀ ω).untopD 0 := by
    ext ω
    rw [tauDrawStoppingTime_def]
    rfl
  rw [heq]
  exact (measurable_of_countable (fun x : WithTop ℕ ↦ x.untopD 0)).comp
    (isStoppingTime_tauDrawStoppingTime hK n₀).measurable'

/-- `firstEmptyTypeDraw hK n₀` is measurable on `ℕ → Fin K`. -/
theorem measurable_firstEmptyTypeDraw {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) :
    Measurable (firstEmptyTypeDraw hK n₀) := by
  let S : ℕ → (ℕ → Fin K) → (Fin K → ℕ) := fun t ω c ↦ drawCount c t ω
  have hS_meas : ∀ t : ℕ, Measurable (S t) := fun t ↦
    measurable_pi_iff.mpr fun c ↦ measurable_drawCount c t
  have hstop : Measurable (fun ω : ℕ → Fin K ↦ S (tauDraw n₀ ω) ω) := by
    have heq : (fun ω : ℕ → Fin K ↦ S (tauDraw n₀ ω) ω) =
        stoppedValue S (tauDrawStoppingTime n₀) := rfl
    rw [heq]
    exact measurable_stoppedValue_of_countable hS_meas
      (isStoppingTime_tauDrawStoppingTime hK n₀).measurable'
  let F : (Fin K → ℕ) → Fin K := fun cnt ↦
    if h : (Finset.univ.filter (fun c : Fin K ↦ n₀ c ≤ cnt c)).Nonempty then
      (Finset.univ.filter (fun c : Fin K ↦ n₀ c ≤ cnt c)).min' h
    else
      ⟨0, hK⟩
  have hcomp : firstEmptyTypeDraw hK n₀ = F ∘ (fun ω : ℕ → Fin K ↦ S (tauDraw n₀ ω) ω) := rfl
  rw [hcomp]
  exact (measurable_of_countable F).comp hstop

/-! ### Exact joint distribution equality and binomial coupling bound -/

private def drawPrefixCount {K m : ℕ} (u : Fin (m + 1) → Fin K) (j : ℕ) (d : Fin K) : ℕ :=
  ∑ i : Fin (m + 1), if i.1 < j ∧ u i = d then 1 else 0

private lemma drawPrefixCount_zero {K m : ℕ} (u : Fin (m + 1) → Fin K) (d : Fin K) :
    drawPrefixCount u 0 d = 0 := by
  simp [drawPrefixCount]

private lemma drawPrefixCount_succ {K m : ℕ} (u : Fin (m + 1) → Fin K) {j : ℕ}
    (hj : j < m + 1) (d : Fin K) :
    drawPrefixCount u (j + 1) d = drawPrefixCount u j d + if u ⟨j, hj⟩ = d then 1 else 0 := by
  simp only [drawPrefixCount]
  let g : Fin (m + 1) → ℕ := fun i ↦ if i.1 = j ∧ u i = d then 1 else 0
  have hsplit : ∀ i : Fin (m + 1),
      (if i.1 < j + 1 ∧ u i = d then 1 else 0) =
        (if i.1 < j ∧ u i = d then 1 else 0) + g i := by
    intro i
    simp only [g]
    by_cases hi1 : i.1 < j
    · have hi2 : i.1 < j + 1 := Nat.lt_succ_of_lt hi1
      have hne : i.1 ≠ j := Nat.ne_of_lt hi1
      simp [hi1, hi2, hne]
    · by_cases hi2 : i.1 = j
      · simp [hi2]
      · have hi3 : ¬ i.1 < j + 1 := by omega
        simp [hi1, hi2, hi3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp [g]
  · intro i _ hne
    have hval : i.1 ≠ j := fun heq ↦ hne (Fin.ext heq)
    simp [g, hval]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma drawPrefixCount_mono {K m : ℕ} (u : Fin (m + 1) → Fin K) (d : Fin K) :
    Monotone (fun j ↦ drawPrefixCount u j d) := by
  intro j₁ j₂ hj
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 ⟨Nat.lt_of_lt_of_le h1.1 hj, h1.2⟩)
  · exact Nat.zero_le _
  · exact le_rfl

private lemma drawPrefixCount_eval_eq_drawCount {K m : ℕ} (ω : ℕ → Fin K) {j : ℕ}
    (hj : j ≤ m + 1) (d : Fin K) :
    drawPrefixCount (fun i : Fin (m + 1) ↦ ω i.1) j d = drawCount d j ω := by
  induction j with
  | zero => simp [drawPrefixCount_zero]
  | succ j ih =>
    have hj_le : j ≤ m + 1 := Nat.le_of_succ_le hj
    rw [drawPrefixCount_succ _ hj d, drawCount_succ, ih hj_le]

private def goodDrawPrefixes {K : ℕ} (n₀ : Fin K → ℕ) (m : ℕ) (c : Fin K) :
    Finset (Fin (m + 1) → Fin K) :=
  Finset.univ.filter fun u ↦
    (∀ d : Fin K, drawPrefixCount u m d < n₀ d) ∧
      u (Fin.last m) = c ∧
      drawPrefixCount u m c + 1 = n₀ c

private def stockPrefixOfDraws {K : ℕ} (n₀ : Fin K → ℕ) (m : ℕ)
    (u : Fin (m + 1) → Fin K) : Fin (m + 2) → (Fin K → ℕ) :=
  fun j d ↦ n₀ d - drawPrefixCount u j.1 d

private lemma stockPrefixOfDraws_zero {K : ℕ} (n₀ : Fin K → ℕ) (m : ℕ)
    (u : Fin (m + 1) → Fin K) :
    stockPrefixOfDraws n₀ m u 0 = n₀ := by
  ext d
  simp [stockPrefixOfDraws, drawPrefixCount_zero]

private lemma stockPrefixOfDraws_succ {K : ℕ} {n₀ : Fin K → ℕ} {m : ℕ} {c : Fin K}
    {u : Fin (m + 1) → Fin K} (hu : u ∈ goodDrawPrefixes n₀ m c) (j : Fin (m + 1)) :
    0 < (assortmentSupport (stockPrefixOfDraws n₀ m u j.castSucc)).card ∧
      assortmentSupport (stockPrefixOfDraws n₀ m u j.castSucc) = Finset.univ ∧
      stockPrefixOfDraws n₀ m u j.succ =
        Function.update (stockPrefixOfDraws n₀ m u j.castSucc) (u j)
          (stockPrefixOfDraws n₀ m u j.castSucc (u j) - 1) := by
  rw [goodDrawPrefixes, Finset.mem_filter] at hu
  rcases hu.2 with ⟨hlt, _, _⟩
  have hj_lt : j.1 < m + 1 := j.2
  have hj_le : j.1 ≤ m := Nat.lt_succ_iff.mp hj_lt
  have hpos_j : ∀ d : Fin K, 0 < stockPrefixOfDraws n₀ m u j.castSucc d := by
    intro d
    have hcnt : drawPrefixCount u j.1 d < n₀ d :=
      lt_of_le_of_lt (drawPrefixCount_mono u d hj_le) (hlt d)
    simp only [stockPrefixOfDraws, Fin.val_castSucc]
    omega
  have hsup : assortmentSupport (stockPrefixOfDraws n₀ m u j.castSucc) = Finset.univ := by
    ext d
    simp [(hpos_j d).ne']
  have hupd : stockPrefixOfDraws n₀ m u j.succ =
      Function.update (stockPrefixOfDraws n₀ m u j.castSucc) (u j)
        (stockPrefixOfDraws n₀ m u j.castSucc (u j) - 1) := by
    ext d
    simp only [stockPrefixOfDraws, Fin.val_succ, Fin.val_castSucc]
    rw [drawPrefixCount_succ u hj_lt d]
    by_cases hd : d = u j
    · subst hd
      have hcnt : drawPrefixCount u j.1 (u j) < n₀ (u j) :=
        lt_of_le_of_lt (drawPrefixCount_mono u (u j) hj_le) (hlt (u j))
      simp only [Function.update_self, ↓reduceIte]
      omega
    · have hne : u j ≠ d := fun heq ↦ hd heq.symm
      rw [Function.update_of_ne hd, ite_eq_right hne, add_zero]
      rfl
  have hK0 : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hcard_pos : 0 < (assortmentSupport (stockPrefixOfDraws n₀ m u j.castSucc)).card := by
    rw [hsup, Finset.card_fin]
    exact hK0
  exact ⟨hcard_pos, hsup, hupd⟩

private lemma stockPrefixOfDraws_injOn {K : ℕ} (n₀ : Fin K → ℕ) (m : ℕ) (c : Fin K) :
    Set.InjOn (stockPrefixOfDraws n₀ m) (goodDrawPrefixes n₀ m c) := by
  intro u₁ hu₁ u₂ hu₂ heq
  funext j
  by_contra hne
  have h1 := stockPrefixOfDraws_succ hu₁ j
  have h2 := stockPrefixOfDraws_succ hu₂ j
  have hv1 := congrFun (congrFun heq j.succ) (u₁ j)
  have hpos1 : 0 < stockPrefixOfDraws n₀ m u₁ j.castSucc (u₁ j) := by
    have hm : u₁ j ∈ assortmentSupport (stockPrefixOfDraws n₀ m u₁ j.castSucc) := by
      rw [h1.2.1]; exact Finset.mem_univ _
    exact Nat.pos_of_ne_zero (mem_assortmentSupport.mp hm)
  rw [h1.2.2, h2.2.2, Function.update_self, Function.update_of_ne hne] at hv1
  have hv0 := congrFun (congrFun heq j.castSucc) (u₁ j)
  omega

private lemma assortmentLaw_prefix_of_goodDrawPrefixes {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    {m : ℕ} {c : Fin K} {u : Fin (m + 1) → Fin K} (hu : u ∈ goodDrawPrefixes n₀ m c) :
    ((assortmentLaw n₀).map fun π (j : Fin (m + 2)) ↦ π j.1) {stockPrefixOfDraws n₀ m u} =
      ((K : ℝ≥0∞)⁻¹) ^ (m + 1) := by
  rw [assortmentLaw_def, markovChainLaw_map_prefix_apply_singleton, stockPrefixOfDraws_zero,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (Set.mem_singleton _),
    Pi.one_apply, one_mul]
  calc
    ∏ j : Fin (m + 1), assortmentKernel K (stockPrefixOfDraws n₀ m u j.castSucc)
        {stockPrefixOfDraws n₀ m u j.succ}
      = ∏ _j : Fin (m + 1), (K : ℝ≥0∞)⁻¹ := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj := stockPrefixOfDraws_succ hu j
        have hcard : 1 < (assortmentSupport (stockPrefixOfDraws n₀ m u j.castSucc)).card := by
          rw [hj.2.1, Finset.card_fin]
          exact hK
        have hmem : u j ∈ assortmentSupport (stockPrefixOfDraws n₀ m u j.castSucc) := by
          rw [hj.2.1]
          exact Finset.mem_univ _
        rw [assortmentKernel_apply_singleton, hj.2.2,
          assortmentStepPMF_apply_update_sub_one hcard hmem, hj.2.1, Finset.card_fin]
    _ = ((K : ℝ≥0∞)⁻¹) ^ (m + 1) := by simp

private lemma firstEmpty_of_eq_stockPrefixOfDraws {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) {m : ℕ} {c : Fin K} {u : Fin (m + 1) → Fin K}
    (hu : u ∈ goodDrawPrefixes n₀ m c) {π : ℕ → Fin K → ℕ}
    (hπ : (fun j : Fin (m + 2) ↦ π j.1) = stockPrefixOfDraws n₀ m u) :
    firstEmptyTime π = m + 1 ∧ firstEmptyType (Nat.zero_lt_of_lt hK) π = c := by
  have hK0 := Nat.zero_lt_of_lt hK
  have hmem := hu
  rw [goodDrawPrefixes, Finset.mem_filter] at hmem
  rcases hmem.2 with ⟨hlt, hlast, hcnt_c⟩
  have hπ_j : ∀ j : Fin (m + 2), π j.1 = stockPrefixOfDraws n₀ m u j := fun j ↦
    congrFun hπ j
  have h0 : π 0 = n₀ := by
    simpa [stockPrefixOfDraws_zero] using hπ_j 0
  have hpos_le : ∀ j ≤ m, ∀ d : Fin K, 0 < π j d := by
    intro j hj d
    have hj2 : j < m + 2 := by omega
    rw [hπ_j ⟨j, hj2⟩]
    simp only [stockPrefixOfDraws]
    have hcnt : drawPrefixCount u j d < n₀ d :=
      lt_of_le_of_lt (drawPrefixCount_mono u d hj) (hlt d)
    omega
  have hm1_eq : π (m + 1) = stockPrefixOfDraws n₀ m u (Fin.last (m + 1)) := by
    simpa using hπ_j (Fin.last (m + 1))
  have hlast' : u ⟨m, Nat.lt_succ_self m⟩ = c := hlast
  have hm1_c : π (m + 1) c = 0 := by
    rw [hm1_eq]
    simp only [stockPrefixOfDraws, Fin.val_last]
    rw [drawPrefixCount_succ u (Nat.lt_succ_self m) c, hlast', ite_eq_left rfl, hcnt_c]
    simp
  have hm1_ne : ∀ d : Fin K, d ≠ c → 0 < π (m + 1) d := by
    intro d hd
    rw [hm1_eq]
    simp only [stockPrefixOfDraws, Fin.val_last]
    rw [drawPrefixCount_succ u (Nat.lt_succ_self m) d, hlast', ite_eq_right (Ne.symm hd),
      add_zero]
    have hlt_d := hlt d
    omega
  have htime : firstEmptyTime π = m + 1 := by
    rw [firstEmptyTime_def]
    refine le_antisymm ?_ ?_
    · exact Nat.sInf_le ⟨c, h0 ▸ hpos c, hm1_c⟩
    · refine le_csInf ⟨m + 1, c, h0 ▸ hpos c, hm1_c⟩ fun t ht ↦ ?_
      rcases ht with ⟨d, _, htd⟩
      by_contra hlt_t
      exact (hpos_le t (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt_t)) d).ne' htd
  have hfilter : Finset.univ.filter
      (fun d : Fin K ↦ 0 < π 0 d ∧ π (firstEmptyTime π) d = 0) = {c} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, htime]
    constructor
    · intro hd
      by_contra hne
      exact (hm1_ne d hne).ne' hd.2
    · intro hd
      rw [hd]
      exact ⟨h0 ▸ hpos c, hm1_c⟩
  have htype : firstEmptyType hK0 π = c := by
    rw [firstEmptyType_def]
    split_ifs with hne
    · simp [hfilter]
    · rw [hfilter] at hne
      exact absurd ⟨c, Finset.mem_singleton_self c⟩ hne
  exact ⟨htime, htype⟩

private lemma exists_goodDrawPrefix_of_validPath {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) {m : ℕ} {c : Fin K} {π : ℕ → Fin K → ℕ}
    (hvp : ValidPath n₀ π) (ht : firstEmptyTime π = m + 1)
    (hc : firstEmptyType (Nat.zero_lt_of_lt hK) π = c) :
    ∃ u ∈ goodDrawPrefixes n₀ m c,
      (fun j : Fin (m + 2) ↦ π j.1) = stockPrefixOfDraws n₀ m u := by
  have hK0 := Nat.zero_lt_of_lt hK
  have h0 : π 0 = n₀ := (validPath_def n₀ π).mp hvp |>.1
  have hstep : ∀ s : ℕ, ValidStep (π s) (π (s + 1)) := (validPath_def n₀ π).mp hvp |>.2
  have hpos_le : ∀ j ≤ m, ∀ d : Fin K, π j d ≠ 0 := by
    intro j hj d hzd
    have hle : firstEmptyTime π ≤ j := by
      rw [firstEmptyTime_def]
      exact Nat.sInf_le ⟨d, h0 ▸ hpos d, hzd⟩
    omega
  have hstep_exists : ∀ j : Fin (m + 1),
      ∃ i : Fin K, π (j.1 + 1) = Function.update (π j.1) i (π j.1 i - 1) := by
    intro j
    have hj_le : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    have hsup : assortmentSupport (π j.1) = Finset.univ := by
      ext d
      simp [hpos_le j.1 hj_le d]
    have hcard : 1 < (assortmentSupport (π j.1)).card := by
      rw [hsup, Finset.card_fin]
      exact hK
    have hs := hstep j.1
    rw [validStep_def, ite_eq_left hcard] at hs
    rcases hs with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let u : Fin (m + 1) → Fin K := fun j ↦ Classical.choose (hstep_exists j)
  have hu_spec : ∀ j : Fin (m + 1),
      π (j.1 + 1) = Function.update (π j.1) (u j) (π j.1 (u j) - 1) := fun j ↦
    Classical.choose_spec (hstep_exists j)
  have hπ_eq : ∀ j : ℕ, (hj : j ≤ m + 1) →
      π j = fun d ↦ n₀ d - drawPrefixCount u j d := by
    intro j hj
    induction j with
    | zero =>
      ext d
      simp [h0, drawPrefixCount_zero]
    | succ j ih =>
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
      have hj_lt : j < m + 1 := Nat.lt_succ_of_le hj_le
      have ih' := ih (Nat.le_of_succ_le hj)
      have hupd := hu_spec ⟨j, hj_lt⟩
      ext d
      rw [hupd, drawPrefixCount_succ u hj_lt d]
      by_cases hd : d = u ⟨j, hj_lt⟩
      · subst hd
        rw [Function.update_self, ih', ite_eq_left rfl]
        dsimp only
        have hnz : n₀ (u ⟨j, hj_lt⟩) - drawPrefixCount u j (u ⟨j, hj_lt⟩) ≠ 0 := by
          have hne := hpos_le j hj_le (u ⟨j, hj_lt⟩)
          rw [ih'] at hne
          dsimp only at hne
          exact hne
        omega
      · have hne : u ⟨j, hj_lt⟩ ≠ d := fun heq ↦ hd heq.symm
        rw [Function.update_of_ne hd, ih', ite_eq_right hne, add_zero]
  have hlt_m : ∀ d : Fin K, drawPrefixCount u m d < n₀ d := by
    intro d
    have hne := hpos_le m le_rfl d
    rw [hπ_eq m (Nat.le_succ m)] at hne
    dsimp only at hne
    omega
  have hm1_c : π (m + 1) c = 0 := by
    have huniq := (unique_empty_at_firstEmptyTime_of_validPath hK hpos hvp).2
    rwa [ht, hc] at huniq
  rw [hπ_eq (m + 1) le_rfl] at hm1_c
  dsimp only at hm1_c
  rw [drawPrefixCount_succ u (Nat.lt_succ_self m) c] at hm1_c
  have hlast : u (Fin.last m) = c := by
    by_contra hne
    have hne' : u ⟨m, Nat.lt_succ_self m⟩ ≠ c := hne
    have hlt_c := hlt_m c
    rw [ite_eq_right hne', add_zero] at hm1_c
    omega
  have hcnt_c : drawPrefixCount u m c + 1 = n₀ c := by
    have hlast' : u ⟨m, Nat.lt_succ_self m⟩ = c := hlast
    have hlt_c := hlt_m c
    rw [hlast', ite_eq_left rfl] at hm1_c
    omega
  refine ⟨u, ?_, ?_⟩
  · rw [goodDrawPrefixes, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hlt_m, hlast, hcnt_c⟩
  · ext j d
    exact congrFun (hπ_eq j.1 (Nat.lt_succ_iff.mp j.2)) d

private lemma tauDraw_eq_iff_mem_goodDrawPrefixes {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) (m : ℕ) (c : Fin K) (ω : ℕ → Fin K) :
    (tauDraw n₀ ω = m + 1 ∧ firstEmptyTypeDraw hK n₀ ω = c) ↔
      (fun i : Fin (m + 1) ↦ ω i.1) ∈ goodDrawPrefixes n₀ m c := by
  let u : Fin (m + 1) → Fin K := fun i ↦ ω i.1
  constructor
  · rintro ⟨ht, hc⟩
    rw [goodDrawPrefixes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro d
      rw [drawPrefixCount_eval_eq_drawCount ω (Nat.le_succ m) d]
      exact drawCount_lt_of_lt_tauDraw (ht ▸ Nat.lt_succ_self m) d
    · have htype := firstEmptyTypeDraw_eq hK hpos ω
      rw [ht, Nat.add_sub_cancel] at htype
      simpa [u, Fin.last, htype] using hc
    · have hself := drawCount_tauDraw_eq_self hK hpos ω
      have htype := firstEmptyTypeDraw_eq hK hpos ω
      rw [ht, Nat.add_sub_cancel] at hself htype
      rw [← htype, hc] at hself
      rw [drawPrefixCount_eval_eq_drawCount ω (Nat.le_succ m) c]
      have hsucc := drawCount_succ c m ω
      have hωm : ω m = c := htype.symm.trans hc
      rw [ite_eq_left hωm] at hsucc
      omega
  · intro hu
    rw [goodDrawPrefixes, Finset.mem_filter] at hu
    rcases hu.2 with ⟨hlt, hlast, hcnt_c⟩
    have hlt' : ∀ d : Fin K, drawCount d m ω < n₀ d := fun d ↦ by
      simpa [drawPrefixCount_eval_eq_drawCount ω (Nat.le_succ m) d] using hlt d
    have hωm : ω m = c := by simpa [u, Fin.last] using hlast
    have hcnt_c' : drawCount c m ω + 1 = n₀ c := by
      simpa [drawPrefixCount_eval_eq_drawCount ω (Nat.le_succ m) c] using hcnt_c
    have hm1_mem : n₀ c ≤ drawCount c (m + 1) ω := by
      rw [drawCount_succ, ite_eq_left hωm, hcnt_c']
    have ht : tauDraw n₀ ω = m + 1 := by
      rw [tauDraw_def]
      refine le_antisymm (Nat.sInf_le ⟨c, hm1_mem⟩) ?_
      refine le_csInf ⟨m + 1, c, hm1_mem⟩ fun t ht_mem ↦ ?_
      rcases ht_mem with ⟨d, hd⟩
      by_contra hlt_t
      have hle_m : t ≤ m := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt_t)
      have hle_d := (hd.trans (drawCount_mono d ω hle_m)).trans_lt (hlt' d)
      exact lt_irrefl _ hle_d
    have htype := firstEmptyTypeDraw_eq hK hpos ω
    rw [ht, Nat.add_sub_cancel, hωm] at htype
    exact ⟨ht, htype⟩

/-- Exact joint distribution equality between `(firstEmptyTime, firstEmptyType)` under
`assortmentLaw n₀` and `(tauDraw n₀, firstEmptyTypeDraw)` under `uniformDraws` for `1 < K`
and positive initial stocks. -/
theorem assortmentLaw_firstEmptyTime_and_firstEmptyType_eq {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ d : Fin K, 0 < n₀ d) (t : ℕ) (c : Fin K) :
    assortmentLaw n₀
        {π | firstEmptyTime π = t ∧ firstEmptyType (Nat.zero_lt_of_lt hK) π = c} =
      uniformDraws (Nat.zero_lt_of_lt hK)
        {ω | tauDraw n₀ ω = t ∧ firstEmptyTypeDraw (Nat.zero_lt_of_lt hK) n₀ ω = c} := by
  have hK0 := Nat.zero_lt_of_lt hK
  rcases t with _ | m
  · have hae_M : ∀ᵐ π ∂(assortmentLaw n₀), 1 ≤ firstEmptyTime π := by
      filter_upwards [ae_validPath_assortmentLaw n₀] with π hvp
      have hsup : assortmentSupport n₀ = Finset.univ := by ext d; simp [(hpos d).ne']
      have hcard : 1 < (assortmentSupport n₀).card := by rw [hsup, Finset.card_fin]; exact hK
      exact one_le_firstEmptyTime_of_validPath hvp hcard
    have hnull_M : assortmentLaw n₀
        {π | firstEmptyTime π = 0 ∧ firstEmptyType hK0 π = c} = 0 := by
      refine measure_mono_null (fun π hπ ↦ ?_) (ae_iff.mp hae_M)
      simp only [Set.mem_ofPred_eq] at hπ ⊢
      omega
    have hempty_D : {ω : ℕ → Fin K | tauDraw n₀ ω = 0 ∧
        firstEmptyTypeDraw hK0 n₀ ω = c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω
      have hge1 := one_le_tauDraw hK0 hpos ω
      omega
    rw [hnull_M, hempty_D, measure_empty]
  · let E_M : Set (ℕ → Fin K → ℕ) :=
      ⋃ u ∈ goodDrawPrefixes n₀ m c,
        {π | (fun j : Fin (m + 2) ↦ π j.1) = stockPrefixOfDraws n₀ m u}
    have hM_ae : ({π | firstEmptyTime π = m + 1 ∧ firstEmptyType hK0 π = c} :
        Set (ℕ → Fin K → ℕ)) =ᵐ[assortmentLaw n₀] E_M := by
      filter_upwards [ae_validPath_assortmentLaw n₀] with π hvp
      simp only [E_M, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨ht, hc⟩
        exact exists_goodDrawPrefix_of_validPath hK hpos hvp ht hc
      · rintro ⟨u, hu, hπ⟩
        exact firstEmpty_of_eq_stockPrefixOfDraws hK hpos hu hπ
    have hM_meas : ∀ u ∈ goodDrawPrefixes n₀ m c,
        MeasurableSet {π : ℕ → Fin K → ℕ |
          (fun j : Fin (m + 2) ↦ π j.1) = stockPrefixOfDraws n₀ m u} := fun u _ ↦
      measurableSet_eq_fun (Measurable.of_eval fun j : Fin (m + 2) ↦ measurable_pi_apply j.1)
        measurable_const
    have hM_disj : (↑(goodDrawPrefixes n₀ m c) : Set (Fin (m + 1) → Fin K)).PairwiseDisjoint
        fun u ↦ {π : ℕ → Fin K → ℕ |
          (fun j : Fin (m + 2) ↦ π j.1) = stockPrefixOfDraws n₀ m u} := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro π hπ₁ hπ₂
      exact hne (stockPrefixOfDraws_injOn n₀ m c hu₁ hu₂ (hπ₁.symm.trans hπ₂))
    have hM_eval : assortmentLaw n₀
        {π | firstEmptyTime π = m + 1 ∧ firstEmptyType hK0 π = c} =
        (goodDrawPrefixes n₀ m c).card * ((K : ℝ≥0∞)⁻¹) ^ (m + 1) := by
      rw [measure_congr hM_ae]
      change assortmentLaw n₀ (⋃ u ∈ goodDrawPrefixes n₀ m c,
        {π : ℕ → Fin K → ℕ | (fun j : Fin (m + 2) ↦ π j.1) = stockPrefixOfDraws n₀ m u}) = _
      rw [measure_biUnion_finset hM_disj hM_meas]
      calc
        ∑ u ∈ goodDrawPrefixes n₀ m c, assortmentLaw n₀
            {π : ℕ → Fin K → ℕ | (fun j : Fin (m + 2) ↦ π j.1) = stockPrefixOfDraws n₀ m u}
          = ∑ u ∈ goodDrawPrefixes n₀ m c,
              ((assortmentLaw n₀).map fun π (j : Fin (m + 2)) ↦ π j.1)
                {stockPrefixOfDraws n₀ m u} := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Measure.map_apply (Measurable.of_eval fun j : Fin (m + 2) ↦ measurable_pi_apply j.1)
              (measurableSet_singleton _)]
            rfl
        _ = ∑ _u ∈ goodDrawPrefixes n₀ m c, ((K : ℝ≥0∞)⁻¹) ^ (m + 1) :=
            Finset.sum_congr rfl fun u hu ↦ assortmentLaw_prefix_of_goodDrawPrefixes hK hu
        _ = (goodDrawPrefixes n₀ m c).card * ((K : ℝ≥0∞)⁻¹) ^ (m + 1) := by simp
    have hD_eq : {ω : ℕ → Fin K | tauDraw n₀ ω = m + 1 ∧ firstEmptyTypeDraw hK0 n₀ ω = c} =
        ⋃ u ∈ goodDrawPrefixes n₀ m c,
          {ω : ℕ → Fin K | ∀ i : Fin (m + 1), ω i.1 = u i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [tauDraw_eq_iff_mem_goodDrawPrefixes hK0 hpos m c ω]
      constructor
      · intro hu
        exact ⟨fun i ↦ ω i.1, hu, fun _ ↦ rfl⟩
      · rintro ⟨u, hu, hω⟩
        have heq : (fun i : Fin (m + 1) ↦ ω i.1) = u := funext hω
        rwa [heq]
    have hD_meas : ∀ u ∈ goodDrawPrefixes n₀ m c,
        MeasurableSet {ω : ℕ → Fin K | ∀ i : Fin (m + 1), ω i.1 = u i} := fun u _ ↦ by
      have heq : {ω : ℕ → Fin K | ∀ i : Fin (m + 1), ω i.1 = u i} =
          (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' {u} := by
        ext ω
        simp [funext_iff]
      rw [heq]
      exact (Measurable.of_eval fun i : Fin (m + 1) ↦ measurable_pi_apply i.1)
        (measurableSet_singleton u)
    have hD_disj : (↑(goodDrawPrefixes n₀ m c) : Set (Fin (m + 1) → Fin K)).PairwiseDisjoint
        fun u ↦ {ω : ℕ → Fin K | ∀ i : Fin (m + 1), ω i.1 = u i} := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω hω₁ hω₂
      exact hne (funext fun i ↦ (hω₁ i).symm.trans (hω₂ i))
    have hD_eval : uniformDraws hK0
        {ω | tauDraw n₀ ω = m + 1 ∧ firstEmptyTypeDraw hK0 n₀ ω = c} =
        (goodDrawPrefixes n₀ m c).card * ((K : ℝ≥0∞)⁻¹) ^ (m + 1) := by
      rw [hD_eq, measure_biUnion_finset hD_disj hD_meas]
      calc
        ∑ u ∈ goodDrawPrefixes n₀ m c,
            uniformDraws hK0 {ω : ℕ → Fin K | ∀ i : Fin (m + 1), ω i.1 = u i}
          = ∑ _u ∈ goodDrawPrefixes n₀ m c, ((K : ℝ≥0∞)⁻¹) ^ (m + 1) :=
            Finset.sum_congr rfl fun u _ ↦ uniformDraws_prefix_eq hK0 u
        _ = (goodDrawPrefixes n₀ m c).card * ((K : ℝ≥0∞)⁻¹) ^ (m + 1) := by simp
    exact hM_eval.trans hD_eval.symm

/-- Exact equality of first-emptying time distributions between `assortmentLaw n₀` and
`uniformDraws` for `1 < K` and positive initial stocks. -/
theorem assortmentLaw_firstEmptyTime_eq {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) (t : ℕ) :
    assortmentLaw n₀ {π | firstEmptyTime π = t} =
      uniformDraws (Nat.zero_lt_of_lt hK) {ω | tauDraw n₀ ω = t} := by
  have hK0 := Nat.zero_lt_of_lt hK
  have hM_union : {π : ℕ → Fin K → ℕ | firstEmptyTime π = t} =
      ⋃ c ∈ (Finset.univ : Finset (Fin K)),
        {π | firstEmptyTime π = t ∧ firstEmptyType hK0 π = c} := by
    ext π
    simp
  have hD_union : {ω : ℕ → Fin K | tauDraw n₀ ω = t} =
      ⋃ c ∈ (Finset.univ : Finset (Fin K)),
        {ω | tauDraw n₀ ω = t ∧ firstEmptyTypeDraw hK0 n₀ ω = c} := by
    ext ω
    simp
  have hM_disj : (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint fun c ↦
      {π : ℕ → Fin K → ℕ | firstEmptyTime π = t ∧ firstEmptyType hK0 π = c} := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro π h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hD_disj : (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint fun c ↦
      {ω : ℕ → Fin K | tauDraw n₀ ω = t ∧ firstEmptyTypeDraw hK0 n₀ ω = c} := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hM_meas : ∀ c ∈ (Finset.univ : Finset (Fin K)), MeasurableSet
      {π : ℕ → Fin K → ℕ | firstEmptyTime π = t ∧ firstEmptyType hK0 π = c} := fun c _ ↦
    (measurable_firstEmptyTime (measurableSet_singleton t)).inter
      (measurable_firstEmptyType hK0 (measurableSet_singleton c))
  have hD_meas : ∀ c ∈ (Finset.univ : Finset (Fin K)), MeasurableSet
      {ω : ℕ → Fin K | tauDraw n₀ ω = t ∧ firstEmptyTypeDraw hK0 n₀ ω = c} := fun c _ ↦
    (measurable_tauDraw hK0 n₀ (measurableSet_singleton t)).inter
      (measurable_firstEmptyTypeDraw hK0 n₀ (measurableSet_singleton c))
  rw [hM_union, hD_union, measure_biUnion_finset hM_disj hM_meas,
    measure_biUnion_finset hD_disj hD_meas]
  exact Finset.sum_congr rfl fun c _ ↦
    assortmentLaw_firstEmptyTime_and_firstEmptyType_eq hK hpos t c

/-- Joint `(firstEmptyTime, firstEmptyType)` under `assortmentLaw n₀` has the exact same law as
`(tauDraw n₀, firstEmptyTypeDraw)` under `uniformDraws`. -/
theorem identDistrib_firstEmpty_pair_tauDraw {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) :
    IdentDistrib
      (fun π ↦ (firstEmptyTime π, firstEmptyType (Nat.zero_lt_of_lt hK) π))
      (fun ω ↦ (tauDraw n₀ ω, firstEmptyTypeDraw (Nat.zero_lt_of_lt hK) n₀ ω))
      (assortmentLaw n₀) (uniformDraws (Nat.zero_lt_of_lt hK)) := by
  have hK0 := Nat.zero_lt_of_lt hK
  have hm1 : Measurable (fun π : ℕ → Fin K → ℕ ↦ (firstEmptyTime π, firstEmptyType hK0 π)) :=
    measurable_firstEmptyTime.prodMk (measurable_firstEmptyType hK0)
  have hm2 : Measurable (fun ω : ℕ → Fin K ↦ (tauDraw n₀ ω, firstEmptyTypeDraw hK0 n₀ ω)) :=
    (measurable_tauDraw hK0 n₀).prodMk (measurable_firstEmptyTypeDraw hK0 n₀)
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun p ↦ ?_
  rw [Measure.map_apply hm1 (measurableSet_singleton p),
    Measure.map_apply hm2 (measurableSet_singleton p)]
  convert assortmentLaw_firstEmptyTime_and_firstEmptyType_eq hK hpos p.1 p.2 using 2 <;>
    ext <;> simp [Prod.ext_iff]

/-- `firstEmptyTime` under `assortmentLaw n₀` and `tauDraw n₀` under `uniformDraws` are
identically distributed. -/
theorem identDistrib_firstEmptyTime_tauDraw {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) :
    IdentDistrib firstEmptyTime (tauDraw n₀)
      (assortmentLaw n₀) (uniformDraws (Nat.zero_lt_of_lt hK)) :=
  (identDistrib_firstEmpty_pair_tauDraw hK hpos).comp measurable_fst

/-- Exact expectation equality `expectedFirstEmptyTime n₀ =
∫ ω, (tauDraw n₀ ω : ℝ) ∂(uniformDraws hK0)`. -/
theorem expectedFirstEmptyTime_eq_integral_tauDraw {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) :
    expectedFirstEmptyTime n₀ =
      ∫ ω, (tauDraw n₀ ω : ℝ) ∂(uniformDraws (Nat.zero_lt_of_lt hK)) := by
  rw [expectedFirstEmptyTime_def]
  exact ((identDistrib_firstEmptyTime_tauDraw hK hpos).comp
    (measurable_of_countable (Nat.cast : ℕ → ℝ))).integral_eq

/-- Coupling inequality (`chernof-stuff.tex` line 110): for `1 < K` and positive initial stocks,
`(assortmentLaw n₀).real {π | firstEmptyType hK0 π = m ∧ firstEmptyTime π ≤ n} ≤
  (uniformDraws hK0).real {ω | n₀ m ≤ drawCount m n ω}`. -/
theorem prob_firstEmptyType_and_firstEmptyTime_le_le_bin {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ c, 0 < n₀ c) (m : Fin K) (n : ℕ) :
    (assortmentLaw n₀).real
        {π | firstEmptyType (Nat.zero_lt_of_lt hK) π = m ∧ firstEmptyTime π ≤ n} ≤
      (uniformDraws (Nat.zero_lt_of_lt hK)).real {ω | n₀ m ≤ drawCount m n ω} := by
  have hK0 := Nat.zero_lt_of_lt hK
  have hM_union : {π : ℕ → Fin K → ℕ | firstEmptyType hK0 π = m ∧ firstEmptyTime π ≤ n} =
      ⋃ t ∈ Finset.range (n + 1),
        {π | firstEmptyTime π = t ∧ firstEmptyType hK0 π = m} := by
    ext π
    simp [and_comm]
  have hD_union : {ω : ℕ → Fin K | firstEmptyTypeDraw hK0 n₀ ω = m ∧ tauDraw n₀ ω ≤ n} =
      ⋃ t ∈ Finset.range (n + 1),
        {ω | tauDraw n₀ ω = t ∧ firstEmptyTypeDraw hK0 n₀ ω = m} := by
    ext ω
    simp [and_comm]
  have hM_disj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint fun t ↦
      {π : ℕ → Fin K → ℕ | firstEmptyTime π = t ∧ firstEmptyType hK0 π = m} := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro π h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hD_disj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint fun t ↦
      {ω : ℕ → Fin K | tauDraw n₀ ω = t ∧ firstEmptyTypeDraw hK0 n₀ ω = m} := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hM_meas : ∀ t ∈ Finset.range (n + 1), MeasurableSet
      {π : ℕ → Fin K → ℕ | firstEmptyTime π = t ∧ firstEmptyType hK0 π = m} := fun t _ ↦
    (measurable_firstEmptyTime (measurableSet_singleton t)).inter
      (measurable_firstEmptyType hK0 (measurableSet_singleton m))
  have hD_meas : ∀ t ∈ Finset.range (n + 1), MeasurableSet
      {ω : ℕ → Fin K | tauDraw n₀ ω = t ∧ firstEmptyTypeDraw hK0 n₀ ω = m} := fun t _ ↦
    (measurable_tauDraw hK0 n₀ (measurableSet_singleton t)).inter
      (measurable_firstEmptyTypeDraw hK0 n₀ (measurableSet_singleton m))
  have heq_meas :
      assortmentLaw n₀ {π | firstEmptyType hK0 π = m ∧ firstEmptyTime π ≤ n} =
        uniformDraws hK0 {ω | firstEmptyTypeDraw hK0 n₀ ω = m ∧ tauDraw n₀ ω ≤ n} := by
    rw [hM_union, hD_union, measure_biUnion_finset hM_disj hM_meas,
      measure_biUnion_finset hD_disj hD_meas]
    exact Finset.sum_congr rfl fun t _ ↦
      assortmentLaw_firstEmptyTime_and_firstEmptyType_eq hK hpos t m
  have hsub : {ω : ℕ → Fin K | firstEmptyTypeDraw hK0 n₀ ω = m ∧ tauDraw n₀ ω ≤ n} ⊆
      {ω : ℕ → Fin K | n₀ m ≤ drawCount m n ω} := by
    intro ω hω
    rcases hω with ⟨hm, hle⟩
    have hcnt := drawCount_tauDraw_firstEmptyTypeDraw hK0 hpos ω
    rw [hm] at hcnt
    exact hcnt.symm.trans_le (drawCount_mono m ω hle)
  rw [measureReal_def, heq_meas, ← measureReal_def]
  exact measureReal_mono hsub

/-! ### Minimum stock and Wald's equation (`lemma:wald`) -/

/-- Minimum stock $\min_c n_0(c)$ across all goodie types (`0 < K`). -/
def minStock {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) : ℕ :=
  (Finset.univ.image n₀).min' ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩

/-- Definitional unfolding of `minStock`. -/
theorem minStock_def {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) :
    minStock hK n₀ =
      (Finset.univ.image n₀).min' ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩ :=
  rfl

/-- `minStock hK n₀` is at most every coordinate `n₀ c`. -/
theorem minStock_le {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) (c : Fin K) :
    minStock hK n₀ ≤ n₀ c := by
  rw [minStock_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem n₀ (Finset.mem_univ c))

/-- Lower bound characterization of `minStock`: `m ≤ minStock hK n₀ ↔ ∀ c, m ≤ n₀ c`. -/
@[simp, grind =]
theorem le_minStock_iff {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) (m : ℕ) :
    m ≤ minStock hK n₀ ↔ ∀ c : Fin K, m ≤ n₀ c := by
  rw [minStock_def]
  exact (Finset.le_min'_iff _ _).trans (by simp)

/-- Some goodie type attains `minStock hK n₀`. -/
theorem exists_eq_minStock {K : ℕ} (hK : 0 < K) (n₀ : Fin K → ℕ) :
    ∃ c : Fin K, n₀ c = minStock hK n₀ := by
  rw [minStock_def]
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image n₀)
    ⟨n₀ ⟨0, hK⟩, Finset.mem_image_of_mem n₀ (Finset.mem_univ _)⟩)
  exact ⟨c, hc⟩

/-- For `K = 2`, `minStock` equals `min (n₀ 0) (n₀ 1)`. -/
theorem minStock_fin_two (n₀ : Fin 2 → ℕ) :
    minStock (by omega : 0 < 2) n₀ = min (n₀ 0) (n₀ 1) := by
  refine le_antisymm ?_ ?_
  · exact le_min (minStock_le _ n₀ 0) (minStock_le _ n₀ 1)
  · rw [le_minStock_iff]
    intro c
    fin_cases c
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Wald's first identity for the coupled draw count `drawCount c (tauDraw n₀ ·)` (`0 < K`):
`∫ ω, (drawCount c (tauDraw n₀ ω) ω : ℝ) ∂(uniformDraws hK) =
  (K : ℝ)⁻¹ * ∫ ω, (tauDraw n₀ ω : ℝ) ∂(uniformDraws hK)`. -/
theorem integral_drawCount_tauDraw_eq_mul_integral_tauDraw {K : ℕ} (hK : 0 < K)
    (n₀ : Fin K → ℕ) (c : Fin K) :
    ∫ ω, (drawCount c (tauDraw n₀ ω) ω : ℝ) ∂(uniformDraws hK) =
      (K : ℝ)⁻¹ * ∫ ω, (tauDraw n₀ ω : ℝ) ∂(uniformDraws hK) := by
  let Y : ℕ → (ℕ → Fin K) → Fin K := fun n ω ↦ ω n
  have hY : ∀ n, Measurable (Y n) := fun n ↦ measurable_pi_apply n
  let ℱ := prefixFiltration Y hY
  let X : ℕ → (ℕ → Fin K) → ℝ := indepDraw c
  let τ : (ℕ → Fin K) → WithTop ℕ := tauDrawStoppingTime n₀
  have hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k) := by
    intro k
    have heq : X k = (fun x : Fin K ↦ if x = c then (1 : ℝ) else 0) ∘ Y k := by
      ext ω
      simp [X, Y, indepDraw_def]
    rw [heq]
    exact ((measurable_of_countable _).comp
      (measurable_prefixFiltration_succ Y hY k)).stronglyMeasurable
  have hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) (uniformDraws hK) := by
    intro k
    have h1 := (iIndepFun_eval_uniformDraws hK).indep_prefixFiltration hY k
    have hle : MeasurableSpace.comap (X k) inferInstance ≤
        MeasurableSpace.comap (Y k) inferInstance := by
      have heq : X k = (fun x : Fin K ↦ if x = c then (1 : ℝ) else 0) ∘ Y k := by
        ext ω
        simp [X, Y, indepDraw_def]
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
    exact indep_of_indep_of_le_right h1 hle
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_tauDrawStoppingTime hK n₀
  have hbdd : ∀ ω, τ ω ≤ (∑ d : Fin K, n₀ d : ℕ) := fun ω ↦ by
    dsimp only [τ]
    rw [tauDrawStoppingTime_def]
    exact WithTop.coe_le_coe.mpr (tauDraw_le_sum hK n₀ ω)
  have hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(uniformDraws hK) ≠ ⊤ := by
    have hle : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(uniformDraws hK) ≤ (∑ d : Fin K, n₀ d : ℕ) := by
      calc
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂(uniformDraws hK)
          ≤ ∫⁻ _, ((∑ d : Fin K, n₀ d : ℕ) : ℝ≥0∞) ∂(uniformDraws hK) := by
            refine lintegral_mono fun ω ↦ ?_
            change ENat.toENNReal (tauDraw n₀ ω : ENat) ≤ _
            rw [ENat.toENNReal_coe]
            exact_mod_cast tauDraw_le_sum hK n₀ ω
        _ = (∑ d : Fin K, n₀ d : ℕ) := by simp
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
  have hwald := integral_stoppedValue_partialSumProcess_of_indep hX_meas hindep
    (identDistrib_indepDraw hK c) (integrable_indepDraw hK c 0) hτ hτ_int
  have hstop_eq : stoppedValue (partialSumProcess X) τ =
      fun ω ↦ (drawCount c (tauDraw n₀ ω) ω : ℝ) := by
    ext ω
    change partialSumProcess X (tauDrawStoppingTime n₀ ω).untopA ω = _
    have huntop : (tauDrawStoppingTime n₀ ω).untopA = tauDraw n₀ ω := rfl
    rw [huntop, ← natCast_drawCount_eq_partialSumProcess]
  have hτ_eq := (hτ.integral_untopA_eq_toReal_lintegral_of_le (P := uniformDraws hK) hbdd).2
  have huntop_fn : (fun ω ↦ ((τ ω).untopA : ℝ)) = fun ω ↦ (tauDraw n₀ ω : ℝ) := by
    ext ω
    rfl
  rw [hstop_eq, integral_indepDraw hK c 0, ← hτ_eq, huntop_fn] at hwald
  exact hwald

/-- Wald's first identity on the coupled draw space (`1 < K`, positive stocks):
`∫ ω, (drawCount c (tauDraw n₀ ω) ω : ℝ) ∂(uniformDraws hK0) =`
`(K : ℝ)⁻¹ * expectedFirstEmptyTime n₀`. -/
theorem integral_drawCount_tauDraw_eq {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) (c : Fin K) :
    ∫ ω, (drawCount c (tauDraw n₀ ω) ω : ℝ) ∂(uniformDraws (Nat.zero_lt_of_lt hK)) =
      (K : ℝ)⁻¹ * expectedFirstEmptyTime n₀ := by
  rw [integral_drawCount_tauDraw_eq_mul_integral_tauDraw (Nat.zero_lt_of_lt hK) n₀ c,
    expectedFirstEmptyTime_eq_integral_tauDraw hK hpos]

/-- Coordinatewise Wald bound (`lemma:wald`): for `1 < K` and positive stocks,
`expectedFirstEmptyTime n₀ ≤ (K : ℝ) * (n₀ c : ℝ)` for every type `c : Fin K`. -/
theorem expectedFirstEmptyTime_le_mul_apply {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ d : Fin K, 0 < n₀ d) (c : Fin K) :
    expectedFirstEmptyTime n₀ ≤ (K : ℝ) * (n₀ c : ℝ) := by
  have hK0 := Nat.zero_lt_of_lt hK
  have hwald := integral_drawCount_tauDraw_eq hK hpos c
  have hint_dc : Integrable (fun ω ↦ (drawCount c (tauDraw n₀ ω) ω : ℝ)) (uniformDraws hK0) := by
    have hmeas : Measurable (fun ω : ℕ → Fin K ↦ (drawCount c (tauDraw n₀ ω) ω : ℝ)) := by
      let S : ℕ → (ℕ → Fin K) → ℕ := fun t ω ↦ drawCount c t ω
      have heq : (fun ω : ℕ → Fin K ↦ drawCount c (tauDraw n₀ ω) ω) =
          stoppedValue S (tauDrawStoppingTime n₀) := rfl
      refine (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ?_
      rw [heq]
      exact measurable_stoppedValue_of_countable (fun t ↦ measurable_drawCount c t)
        (isStoppingTime_tauDrawStoppingTime hK0 n₀).measurable'
    refine Integrable.of_bound hmeas.aestronglyMeasurable (n₀ c : ℝ) ?_
    filter_upwards with ω
    rw [Real.norm_natCast]
    exact_mod_cast drawCount_tauDraw_le hK0 hpos c ω
  have hle : (K : ℝ)⁻¹ * expectedFirstEmptyTime n₀ ≤ (n₀ c : ℝ) := by
    rw [← hwald]
    calc
      ∫ ω, (drawCount c (tauDraw n₀ ω) ω : ℝ) ∂(uniformDraws hK0)
        ≤ ∫ _, (n₀ c : ℝ) ∂(uniformDraws hK0) := by
          refine integral_mono_ae hint_dc (integrable_const _) ?_
          filter_upwards with ω
          exact_mod_cast drawCount_tauDraw_le hK0 hpos c ω
      _ = (n₀ c : ℝ) := by simp
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK0
  calc
    expectedFirstEmptyTime n₀ = (K : ℝ) * ((K : ℝ)⁻¹ * expectedFirstEmptyTime n₀) := by
      rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
    _ ≤ (K : ℝ) * (n₀ c : ℝ) := mul_le_mul_of_nonneg_left hle hK_pos.le

/-- **Consequence of Wald's equation (`\label{lemma:wald}`):** for any `1 < K` and positive
initial stocks `n₀ : Fin K → ℕ`, `expectedFirstEmptyTime n₀ ≤ K * min_c n₀ c`. -/
theorem expectedFirstEmptyTime_le_mul_min {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c : Fin K, 0 < n₀ c) :
    expectedFirstEmptyTime n₀ ≤ (K : ℝ) * (minStock (Nat.zero_lt_of_lt hK) n₀ : ℝ) := by
  obtain ⟨c, hc⟩ := exists_eq_minStock (Nat.zero_lt_of_lt hK) n₀
  rw [← hc]
  exact expectedFirstEmptyTime_le_mul_apply hK hpos c

/-- Special case `K = 2` (`k-3.tex` line 16): `expectedHappy n₀ ≤ 2 * min (n₀ 0) (n₀ 1)` for
every `n₀ : Fin 2 → ℕ`. -/
theorem expectedHappy_fin_two_le_two_mul_min (n₀ : Fin 2 → ℕ) :
    expectedHappy n₀ ≤ 2 * (min (n₀ 0) (n₀ 1) : ℝ) := by
  by_cases hpos : ∀ c : Fin 2, 0 < n₀ c
  · rw [expectedHappy_fin_two_eq_expectedFirstEmptyTime n₀, ← Nat.cast_min, ← minStock_fin_two n₀]
    simpa using expectedFirstEmptyTime_le_mul_min (by omega : 1 < 2) hpos
  · push Not at hpos
    rcases hpos with ⟨c₀, hc₀⟩
    have hle1 : (assortmentSupport n₀).card ≤ 1 := by
      have hsub : assortmentSupport n₀ ⊆ {1 - c₀} := by
        intro j hj
        fin_cases c₀ <;> fin_cases j <;> simp_all [mem_assortmentSupport]
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [expectedHappy_of_card_support_le_one hle1]
    positivity

end Papers.arxiv_2403_03330

end
