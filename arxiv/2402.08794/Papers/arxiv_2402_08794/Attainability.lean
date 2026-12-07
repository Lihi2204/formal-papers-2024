module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v2),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2402_08794.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Moments.SubGaussian

/-!
# Attaining the Lower Bound via Doubling

This module formalizes Section 4 of Duchi and Haque, proving that
any fixed-sample estimator sequence with a high-probability deviation bound `F` upgrades via the
dyadic doubling construction to a time-uniform estimator sequence incurring an iterated-logarithm
penalty (Proposition 5), and instantiating this result for the
sample mean of $\sigma^2$-sub-Gaussian observations.

## Main declarations

- `Papers.arxiv_2402_08794.doublingExponent`, `doublingSampleSize`, `doublingEstimator`:
  dyadic sample size $2^{\lfloor \log_2 n \rfloor}$ and doubling estimator
  $\hat{\theta}^{\mathrm{tu}}_n$.
- `Papers.arxiv_2402_08794.HasDeviationBound`: monotone/antitone fixed-sample deviation bound
  $F$ for an estimator sequence $\hat{\theta}_n$.
- `Papers.arxiv_2402_08794.doubling_time_uniform_bound_ge_two`: literal time-uniform bound of
  Proposition 5 for all $n \ge 2$ via the Basel union bound over $2^k$
  ($k \ge 1$).
- `Papers.arxiv_2402_08794.doubling_time_uniform_bound`: full `IsTimeUniformEstimator` for all
  $n \ge 1$ using the shifted schedule $2 \log(\log_2 n + 1) + \log(1/\alpha) + 1/2$.
- `Papers.arxiv_2402_08794.sampleMean`, `subgaussianDeviationBound`,
  `sampleMean_hasDeviationBound`, `subgaussian_doubling_time_uniform_ge_two`,
  `subgaussian_doubling_time_uniform`: sub-Gaussian sample-mean concentration and its doubling
  time-uniform corollary.

## Source correspondence

- `arXiv:2402.08794v2`:
  - Section 4 (dyadic doubling estimator): `doublingExponent`,
    `doublingSampleSize`, `doublingEstimator`.
  - Proposition 5: `HasDeviationBound`,
    `doubling_time_uniform_bound_ge_two`, `doubling_time_uniform_bound`.
  - Section 4 Example (Sub-Gaussian mean estimation): `sampleMean`,
    `subgaussianDeviationBound`, `sampleMean_hasDeviationBound`,
    `subgaussian_doubling_time_uniform_ge_two`, `subgaussian_doubling_time_uniform`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_08794

section DoublingDef

/-- Floor base-2 logarithm $\lfloor \log_2 n \rfloor$. -/
def doublingExponent (n : ℕ) : ℕ :=
  Nat.log 2 n

lemma doublingExponent_def (n : ℕ) : doublingExponent n = Nat.log 2 n := by rfl

/-- Most recent power-of-two sample size $2^{\lfloor \log_2 n \rfloor}$. -/
def doublingSampleSize (n : ℕ) : ℕ :=
  2 ^ doublingExponent n

lemma doublingSampleSize_def (n : ℕ) : doublingSampleSize n = 2 ^ doublingExponent n := by rfl

theorem one_le_doublingSampleSize (n : ℕ) : 1 ≤ doublingSampleSize n := by
  rw [doublingSampleSize_def]
  exact Nat.one_le_two_pow

theorem doublingSampleSize_le {n : ℕ} (hn : 1 ≤ n) : doublingSampleSize n ≤ n := by
  rw [doublingSampleSize_def, doublingExponent_def]
  exact Nat.pow_log_le_self 2 (by omega)

theorem lt_two_mul_doublingSampleSize (n : ℕ) : n < 2 * doublingSampleSize n := by
  rw [doublingSampleSize_def, doublingExponent_def]
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ'] at hlt
  exact hlt

theorem half_lt_doublingSampleSize (n : ℕ) :
    (n : ℝ) / 2 < (doublingSampleSize n : ℝ) := by
  have hlt : (n : ℝ) < (2 * doublingSampleSize n : ℕ) :=
    Nat.cast_lt.mpr (lt_two_mul_doublingSampleSize n)
  push_cast at hlt
  linarith

theorem one_le_doublingExponent {n : ℕ} (hn : 2 ≤ n) : 1 ≤ doublingExponent n := by
  rw [doublingExponent_def]
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn)

theorem doublingExponent_le_logb {n : ℕ} (hn : 1 ≤ n) :
    (doublingExponent n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : ((2 : ℝ) ^ (doublingExponent n : ℝ)) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast doublingSampleSize_le hn
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h2_ne : (2 : ℝ) ≠ 1 := by norm_num
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  rw [← Real.logb_rpow h2_pos h2_ne (x := (doublingExponent n : ℝ)),
    Real.logb_le_logb h2_gt (Real.rpow_pos_of_pos h2_pos _) hpos]
  exact hpow

theorem doublingSampleSize_two_pow (k : ℕ) : doublingSampleSize (2 ^ k) = 2 ^ k := by
  rw [doublingSampleSize_def, doublingExponent_def, Nat.log_pow (by decide : 1 < 2) k]

/-- Dyadic doubling estimator sequence $\hat{\theta}^{\mathrm{tu}}_n(x) =
\hat{\theta}_{2^{\lfloor \log_2 n \rfloor}}(x_{1:2^{\lfloor \log_2 n \rfloor}})$ for $n \ge 1$
(and `0` at $n = 0$). -/
def doublingEstimator {𝒳 : Type*} (θHat : (m : ℕ) → (Fin m → 𝒳) → ℝ)
    (n : ℕ) (x : Fin n → 𝒳) : ℝ :=
  if hn : 1 ≤ n then
    θHat (doublingSampleSize n)
      (fun i : Fin (doublingSampleSize n) ↦
        x ⟨i.1, lt_of_lt_of_le i.2 (doublingSampleSize_le hn)⟩)
  else 0

lemma doublingEstimator_def {𝒳 : Type*} (θHat : (m : ℕ) → (Fin m → 𝒳) → ℝ)
    (n : ℕ) (x : Fin n → 𝒳) :
    doublingEstimator θHat n x =
      if hn : 1 ≤ n then
        θHat (doublingSampleSize n)
          (fun i : Fin (doublingSampleSize n) ↦
            x ⟨i.1, lt_of_lt_of_le i.2 (doublingSampleSize_le hn)⟩)
      else 0 := by rfl

theorem doublingEstimator_of_one_le {𝒳 : Type*} (θHat : (m : ℕ) → (Fin m → 𝒳) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → 𝒳) :
    doublingEstimator θHat n x =
      θHat (doublingSampleSize n)
        (fun i : Fin (doublingSampleSize n) ↦
          x ⟨i.1, lt_of_lt_of_le i.2 (doublingSampleSize_le hn)⟩) := by
  simp [doublingEstimator_def, hn]

theorem measurable_doublingEstimator {𝒳 : Type*} [MeasurableSpace 𝒳]
    {θHat : (m : ℕ) → (Fin m → 𝒳) → ℝ} (hmeas : ∀ m : ℕ, Measurable (θHat m)) (n : ℕ) :
    Measurable (doublingEstimator θHat n) := by
  by_cases hn : 1 ≤ n
  · have heq : doublingEstimator θHat n =
        (θHat (doublingSampleSize n)) ∘
          (fun (x : Fin n → 𝒳) (i : Fin (doublingSampleSize n)) ↦
            x ⟨i.1, lt_of_lt_of_le i.2 (doublingSampleSize_le hn)⟩) := by
      ext x
      exact doublingEstimator_of_one_le θHat hn x
    rw [heq]
    refine (hmeas (doublingSampleSize n)).comp ?_
    exact Measurable.of_eval fun i ↦ measurable_pi_apply _
  · have heq : doublingEstimator θHat n = fun _ ↦ (0 : ℝ) := by
      ext x
      simp [doublingEstimator_def, hn]
    rw [heq]
    exact measurable_const

private lemma doublingEstimator_eq_of_sampleSize_eq {𝒳 : Type*}
    (θHat : (m : ℕ) → (Fin m → 𝒳) → ℝ) {n d : ℕ} (hn : 1 ≤ n)
    (hd : doublingSampleSize n = d) (ω : ℕ → 𝒳) :
    doublingEstimator θHat n (fun i : Fin n ↦ ω i) =
      θHat d (fun i : Fin d ↦ ω i) := by
  subst hd
  rw [doublingEstimator_of_one_le θHat hn]

end DoublingDef

section DeviationBound

/-- High-probability deviation bound $F : \mathbb{R}_+ \times (0, \infty) \to \mathbb{R}$ for an
estimator sequence $\hat{\theta}_n$ over `model`: $F$ is monotone in its first argument on
$[0, \infty)$, antitone in its second argument on $(0, \infty)$, and for all $\alpha \in (0, 1]$
and $n \ge 1$, $|\hat{\theta}_n(X_{1:n}) - \theta(P)| \le F(\log(1/\alpha), n)$ holds with
probability at least $1 - \alpha$. -/
def HasDeviationBound {𝒳 : Type*} [MeasurableSpace 𝒳] (model : Set (Measure 𝒳))
    (θ : Measure 𝒳 → ℝ) (θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ)
    (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ n : ℕ, Measurable (θHat n)) ∧
    (∀ r : ℝ, 0 < r → MonotoneOn (fun u ↦ F u r) (Set.Ici 0)) ∧
    (∀ u : ℝ, 0 ≤ u → AntitoneOn (fun r ↦ F u r) (Set.Ioi 0)) ∧
    ∀ P ∈ model, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
      1 - α ≤ (iidLaw P).real
        {ω : ℕ → 𝒳 | |θHat n (fun i : Fin n ↦ ω i) - θ P| ≤ F (Real.log (1 / α)) n}

lemma hasDeviationBound_def {𝒳 : Type*} [MeasurableSpace 𝒳] (model : Set (Measure 𝒳))
    (θ : Measure 𝒳 → ℝ) (θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ)
    (F : ℝ → ℝ → ℝ) :
    HasDeviationBound model θ θHat F =
      ((∀ n : ℕ, Measurable (θHat n)) ∧
        (∀ r : ℝ, 0 < r → MonotoneOn (fun u ↦ F u r) (Set.Ici 0)) ∧
        (∀ u : ℝ, 0 ≤ u → AntitoneOn (fun r ↦ F u r) (Set.Ioi 0)) ∧
        ∀ P ∈ model, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
          1 - α ≤ (iidLaw P).real
            {ω : ℕ → 𝒳 | |θHat n (fun i : Fin n ↦ ω i) - θ P| ≤ F (Real.log (1 / α)) n}) := by
  rfl

@[simp]
theorem hasDeviationBound_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {θ : Measure 𝒳 → ℝ} {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ}
    {F : ℝ → ℝ → ℝ} :
    HasDeviationBound model θ θHat F ↔
      (∀ n : ℕ, Measurable (θHat n)) ∧
        (∀ r : ℝ, 0 < r → MonotoneOn (fun u ↦ F u r) (Set.Ici 0)) ∧
        (∀ u : ℝ, 0 ≤ u → AntitoneOn (fun r ↦ F u r) (Set.Ioi 0)) ∧
        ∀ P ∈ model, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
          1 - α ≤ (iidLaw P).real
            {ω : ℕ → 𝒳 | |θHat n (fun i : Fin n ↦ ω i) - θ P| ≤ F (Real.log (1 / α)) n} := by
  rfl

private lemma log_pi_sq_div_six_lt_half : Real.log (Real.pi ^ 2 / 6) < 1 / 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq : Real.pi ^ 2 / 6 < 1.645 := by nlinarith
  have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_half : (1.645 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    by_contra hle
    push Not at hle
    have hsq_exp : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (1.645 : ℝ) ^ 2 := by
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := Real.exp_nonneg _
      nlinarith
    have hadd : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    linarith
  have hlt_exp : Real.pi ^ 2 / 6 < Real.exp (1 / 2 : ℝ) := lt_trans hsq hexp_half
  have hpos_div : 0 < Real.pi ^ 2 / 6 := by positivity
  exact (Real.log_lt_iff_lt_exp hpos_div).mpr hlt_exp

private lemma hasSum_basel_shifted :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have h1 := (hasSum_nat_add_iff' 1).mpr h0
  simpa using h1

private lemma tsum_basel_weight_eq_one :
    (∑' k : ℕ, 6 / (Real.pi ^ 2 * ((k + 1 : ℝ) ^ 2))) = 1 := by
  have hsum : HasSum (fun k : ℕ ↦ (6 / Real.pi ^ 2) * ((1 : ℝ) / ((k + 1 : ℝ) ^ 2)))
      ((6 / Real.pi ^ 2) * (Real.pi ^ 2 / 6)) :=
    hasSum_basel_shifted.mul_left (6 / Real.pi ^ 2)
  have hfn : (fun k : ℕ ↦ (6 / Real.pi ^ 2) * ((1 : ℝ) / ((k + 1 : ℝ) ^ 2))) =
      (fun k : ℕ ↦ 6 / (Real.pi ^ 2 * ((k + 1 : ℝ) ^ 2))) := by
    ext k
    rw [div_mul_div_comm, mul_one]
  rw [hfn] at hsum
  rw [hsum.tsum_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma basel_alpha_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    α * (6 / (Real.pi ^ 2 * ((k + 1 : ℝ) ^ 2))) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hden_pos : 0 < Real.pi ^ 2 * ((k + 1 : ℝ) ^ 2) := by positivity
  rw [← mul_div_assoc]
  refine ⟨div_pos (by linarith [hα.1]) hden_pos, ?_⟩
  rw [div_le_one hden_pos]
  nlinarith [hα.1, hα.2]

private lemma union_bound_grid {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 ≤ α) (f : ℕ → ℕ)
    {θHat : (m : ℕ) → (Fin m → 𝒳) → ℝ} (hmeas : ∀ m : ℕ, Measurable (θHat m))
    (θ₀ : ℝ) (r : ℕ → ℝ) (w : ℕ → ℝ) (hw_nonneg : ∀ k : ℕ, 0 ≤ w k)
    (hw_sum : (∑' k : ℕ, w k) = 1)
    (hcov : ∀ k : ℕ, 1 - α * w k ≤ (iidLaw P).real
      {ω : ℕ → 𝒳 | |θHat (f k) (fun i : Fin (f k) ↦ ω i) - θ₀| ≤ r k}) :
    1 - α ≤ (iidLaw P).real
      {ω : ℕ → 𝒳 | ∀ k : ℕ, |θHat (f k) (fun i : Fin (f k) ↦ ω i) - θ₀| ≤ r k} := by
  let G : ℕ → Set (ℕ → 𝒳) := fun k ↦
    {ω : ℕ → 𝒳 | |θHat (f k) (fun i : Fin (f k) ↦ ω i) - θ₀| ≤ r k}
  have hG_meas : ∀ k : ℕ, MeasurableSet (G k) := fun k ↦ by
    have hm : Measurable (fun ω : ℕ → 𝒳 ↦ |θHat (f k) (fun i : Fin (f k) ↦ ω i) - θ₀|) := by
      refine continuous_abs.measurable.comp (((hmeas (f k)).comp ?_).sub measurable_const)
      exact Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    exact measurableSet_le hm measurable_const
  have hcompl_le : ∀ k : ℕ, iidLaw P (G k)ᶜ ≤ ENNReal.ofReal (α * w k) := fun k ↦ by
    have hk := hcov k
    have hprob : (iidLaw P).real (G k) + (iidLaw P).real (G k)ᶜ = 1 :=
      probReal_add_probReal_compl (hG_meas k)
    have hreal : (iidLaw P).real (G k)ᶜ ≤ α * w k := by linarith
    calc iidLaw P (G k)ᶜ = ENNReal.ofReal ((iidLaw P).real (G k)ᶜ) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (α * w k) := ENNReal.ofReal_le_ofReal hreal
  have hsummable_w : Summable w := by
    by_contra hns
    have h0 := tsum_eq_zero_of_not_summable hns
    linarith [hw_sum]
  have hsummable_aw : Summable (fun k ↦ α * w k) := hsummable_w.mul_left α
  have hunion : iidLaw P (⋃ k : ℕ, (G k)ᶜ) ≤ ENNReal.ofReal α := by
    calc iidLaw P (⋃ k : ℕ, (G k)ᶜ)
        ≤ ∑' k : ℕ, iidLaw P (G k)ᶜ := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (α * w k) :=
          tsum_le_tsum fun k ↦ hcompl_le k
      _ = ENNReal.ofReal (∑' k : ℕ, α * w k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hα0 (hw_nonneg k)) hsummable_aw).symm
      _ = ENNReal.ofReal (α * ∑' k : ℕ, w k) := by rw [tsum_mul_left]
      _ = ENNReal.ofReal α := by rw [hw_sum, mul_one]
  have hinter_eq :
      {ω : ℕ → 𝒳 | ∀ k : ℕ, |θHat (f k) (fun i : Fin (f k) ↦ ω i) - θ₀| ≤ r k} =
        (⋃ k : ℕ, (G k)ᶜ)ᶜ := by
    ext ω
    simp [G]
  have hunion_meas : MeasurableSet (⋃ k : ℕ, (G k)ᶜ) :=
    MeasurableSet.iUnion fun k ↦ (hG_meas k).compl
  have hprob_u : (iidLaw P).real (⋃ k : ℕ, (G k)ᶜ) +
      (iidLaw P).real (⋃ k : ℕ, (G k)ᶜ)ᶜ = 1 :=
    probReal_add_probReal_compl hunion_meas
  have hunion_real : (iidLaw P).real (⋃ k : ℕ, (G k)ᶜ) ≤ α :=
    ENNReal.toReal_le_of_le_ofReal hα0 hunion
  rw [hinter_eq]
  linarith

/-- **Proposition 5 ($n \ge 2$)**: If $\hat{\theta}_n$ has
high-probability deviation bound $F$, then the dyadic doubling estimator
$\hat{\theta}^{\mathrm{tu}}_n$ satisfies the simultaneous error bound
$F(2\log \log_2 n + \log(1/\alpha) + 1/2, n/2)$ for all $n \ge 2$ with probability at least
$1 - \alpha$. -/
theorem doubling_time_uniform_bound_ge_two {𝒳 : Type*} [MeasurableSpace 𝒳]
    {model : Set (Measure 𝒳)} {θ : Measure 𝒳 → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ} {F : ℝ → ℝ → ℝ}
    (hprob : ∀ P ∈ model, IsProbabilityMeasure P)
    (hF : HasDeviationBound model θ θHat F) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ P ∈ model, 1 - α ≤ (iidLaw P).real
      {ω : ℕ → 𝒳 | ∀ n : ℕ, 2 ≤ n →
        |doublingEstimator θHat n (fun i : Fin n ↦ ω i) - θ P| ≤
          F (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2) ((n : ℝ) / 2)} := by
  obtain ⟨hmeas, hmono, nanti, hbound⟩ := hasDeviationBound_iff.mp hF
  intro P hP
  have : IsProbabilityMeasure P := hprob P hP
  let w : ℕ → ℝ := fun k ↦ 6 / (Real.pi ^ 2 * ((k + 1 : ℝ) ^ 2))
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have hgrid := union_bound_grid (P := P) hα.1.le (fun k ↦ 2 ^ (k + 1)) hmeas (θ P)
    (fun k ↦ F (Real.log (1 / (α * w k))) ((2 ^ (k + 1) : ℕ) : ℝ)) w hw_nonneg
    tsum_basel_weight_eq_one fun k ↦
      hbound P hP (α * w k) (basel_alpha_mem_Ioc hα k) (2 ^ (k + 1)) Nat.one_le_two_pow
  refine hgrid.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω n hn2
  have hn1 : 1 ≤ n := by omega
  let m : ℕ := doublingExponent n
  have hm1 : 1 ≤ m := one_le_doublingExponent hn2
  let k : ℕ := m - 1
  have hmk : k + 1 = m := Nat.sub_add_cancel hm1
  have hd_eq : doublingSampleSize n = 2 ^ (k + 1) := by
    rw [hmk]; rfl
  rw [doublingEstimator_eq_of_sampleSize_eq θHat hn1 hd_eq ω]
  refine (hω k).trans ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_le_logb : (m : ℝ) ≤ Real.logb 2 (n : ℝ) := doublingExponent_le_logb hn1
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le zero_lt_one (hm_ge1.trans hm_le_logb)
  have h1α_pos : 0 < 1 / α := div_pos zero_lt_one hα.1
  have h1α_ge1 : 1 ≤ 1 / α := (one_le_div hα.1).mpr hα.2
  have hlog_1α_nonneg : 0 ≤ Real.log (1 / α) := Real.log_nonneg h1α_ge1
  have hwk_pos : 0 < w k := by dsimp [w]; positivity
  have harg1_eq : 1 / (α * w k) = (Real.pi ^ 2 / 6) * ((m : ℝ) ^ 2) * (1 / α) := by
    have hcast : ((k + 1 : ℝ)) = (m : ℝ) := by exact_mod_cast hmk
    dsimp [w]
    rw [hcast]
    field_simp [hα.1.ne', hm_pos.ne', Real.pi_ne_zero]
  have hlog_eq : Real.log (1 / (α * w k)) =
      Real.log (Real.pi ^ 2 / 6) + 2 * Real.log (m : ℝ) + Real.log (1 / α) := by
    rw [harg1_eq, Real.log_mul (by positivity) h1α_pos.ne',
      Real.log_mul (by positivity) (sq_pos_of_pos hm_pos).ne', Real.log_pow]
    push_cast
    ring
  have hlog_m_le : Real.log (m : ℝ) ≤ Real.log (Real.logb 2 (n : ℝ)) :=
    Real.log_le_log hm_pos hm_le_logb
  have hu1_nonneg : 0 ≤ Real.log (1 / (α * w k)) := by
    rw [hlog_eq]
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hpi_ge1 : 1 ≤ Real.pi ^ 2 / 6 := by nlinarith
    have := Real.log_nonneg hpi_ge1
    have := Real.log_nonneg hm_ge1
    linarith
  have hu_le : Real.log (1 / (α * w k)) ≤
      2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2 := by
    linarith [hlog_eq, log_pi_sq_div_six_lt_half, hlog_m_le]
  have hu2_nonneg : 0 ≤ 2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2 :=
    hu1_nonneg.trans hu_le
  have hr2_pos : 0 < ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos (k + 1))
  have hr1_pos : 0 < (n : ℝ) / 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hr_le : (n : ℝ) / 2 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [← hd_eq]
    exact (half_lt_doublingSampleSize n).le
  have hstep1 : F (Real.log (1 / (α * w k))) ((2 ^ (k + 1) : ℕ) : ℝ) ≤
      F (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2)
        ((2 ^ (k + 1) : ℕ) : ℝ) :=
    hmono ((2 ^ (k + 1) : ℕ) : ℝ) hr2_pos hu1_nonneg hu2_nonneg hu_le
  have hstep2 : F (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2)
      ((2 ^ (k + 1) : ℕ) : ℝ) ≤
      F (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2) ((n : ℝ) / 2) :=
    nanti (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2)
      hu2_nonneg hr1_pos hr2_pos hr_le
  exact hstep1.trans hstep2

/-- Full `IsTimeUniformEstimator` guarantee for `doublingEstimator` across all $n \ge 1$ using
the shifted schedule $t(n) = F(2 \log(\log_2 n + 1) + \log(1/\alpha) + 1/2, n/2)$. -/
theorem doubling_time_uniform_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {model : Set (Measure 𝒳)} {θ : Measure 𝒳 → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ} {F : ℝ → ℝ → ℝ}
    (hprob : ∀ P ∈ model, IsProbabilityMeasure P)
    (hF : HasDeviationBound model θ θHat F) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsTimeUniformEstimator model θ α
      (fun n : ℕ ↦ F (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2)
        ((n : ℝ) / 2))
      (doublingEstimator θHat) := by
  obtain ⟨hmeas, hmono, nanti, hbound⟩ := hasDeviationBound_iff.mp hF
  rw [isTimeUniformEstimator_iff]
  refine ⟨measurable_doublingEstimator hmeas, fun P hP ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob P hP
  let w : ℕ → ℝ := fun k ↦ 6 / (Real.pi ^ 2 * ((k + 1 : ℝ) ^ 2))
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have hgrid := union_bound_grid (P := P) hα.1.le (fun k ↦ 2 ^ k) hmeas (θ P)
    (fun k ↦ F (Real.log (1 / (α * w k))) ((2 ^ k : ℕ) : ℝ)) w hw_nonneg
    tsum_basel_weight_eq_one fun k ↦
      hbound P hP (α * w k) (basel_alpha_mem_Ioc hα k) (2 ^ k) Nat.one_le_two_pow
  refine hgrid.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω n hn1
  let k : ℕ := doublingExponent n
  rw [doublingEstimator_eq_of_sampleSize_eq θHat hn1 rfl ω]
  refine (hω k).trans ?_
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hk1_ge1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk1_le : (k + 1 : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have hle := doublingExponent_le_logb hn1
    change (k : ℝ) ≤ Real.logb 2 (n : ℝ) at hle
    linarith
  have hlogb1_pos : 0 < Real.logb 2 (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one (hk1_ge1.trans hk1_le)
  have h1α_pos : 0 < 1 / α := div_pos zero_lt_one hα.1
  have h1α_ge1 : 1 ≤ 1 / α := (one_le_div hα.1).mpr hα.2
  have hlog_1α_nonneg : 0 ≤ Real.log (1 / α) := Real.log_nonneg h1α_ge1
  have hwk_pos : 0 < w k := by dsimp [w]; positivity
  have harg1_eq : 1 / (α * w k) = (Real.pi ^ 2 / 6) * ((k + 1 : ℝ) ^ 2) * (1 / α) := by
    dsimp [w]
    field_simp [hα.1.ne', hk1_pos.ne', Real.pi_ne_zero]
  have hlog_eq : Real.log (1 / (α * w k)) =
      Real.log (Real.pi ^ 2 / 6) + 2 * Real.log (k + 1 : ℝ) + Real.log (1 / α) := by
    rw [harg1_eq, Real.log_mul (by positivity) h1α_pos.ne',
      Real.log_mul (by positivity) (sq_pos_of_pos hk1_pos).ne', Real.log_pow]
    push_cast
    ring
  have hlog_k_le : Real.log (k + 1 : ℝ) ≤ Real.log (Real.logb 2 (n : ℝ) + 1) :=
    Real.log_le_log hk1_pos hk1_le
  have hu1_nonneg : 0 ≤ Real.log (1 / (α * w k)) := by
    rw [hlog_eq]
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hpi_ge1 : 1 ≤ Real.pi ^ 2 / 6 := by nlinarith
    have := Real.log_nonneg hpi_ge1
    have := Real.log_nonneg hk1_ge1
    linarith
  have hu_le : Real.log (1 / (α * w k)) ≤
      2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2 := by
    linarith [hlog_eq, log_pi_sq_div_six_lt_half, hlog_k_le]
  have hu2_nonneg : 0 ≤ 2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2 :=
    hu1_nonneg.trans hu_le
  have hr2_pos : 0 < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos k)
  have hr1_pos : 0 < (n : ℝ) / 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hr_le : (n : ℝ) / 2 ≤ ((2 ^ k : ℕ) : ℝ) :=
    (half_lt_doublingSampleSize n).le
  have hstep1 : F (Real.log (1 / (α * w k))) ((2 ^ k : ℕ) : ℝ) ≤
      F (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2)
        ((2 ^ k : ℕ) : ℝ) :=
    hmono ((2 ^ k : ℕ) : ℝ) hr2_pos hu1_nonneg hu2_nonneg hu_le
  have hstep2 : F (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2)
      ((2 ^ k : ℕ) : ℝ) ≤
      F (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2) ((n : ℝ) / 2) :=
    nanti (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2)
      hu2_nonneg hr1_pos hr2_pos hr_le
  exact hstep1.trans hstep2

end DeviationBound

section SubGaussianExample

/-- Empirical sample mean $\hat{\theta}_n(x) = \frac{1}{n} \sum_{i=1}^n x_i$. -/
noncomputable def sampleMean (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

lemma sampleMean_def (n : ℕ) (x : Fin n → ℝ) :
    sampleMean n x = (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by rfl

theorem measurable_sampleMean (n : ℕ) : Measurable (sampleMean n) := by
  unfold sampleMean
  fun_prop

/-- Sub-Gaussian deviation bound $F(u, r) = \sqrt{2 \sigma^2 (u + \log 2) / r}$. -/
noncomputable def subgaussianDeviationBound (σ : ℝ≥0) (u r : ℝ) : ℝ :=
  Real.sqrt (2 * (σ : ℝ) ^ 2 * (u + Real.log 2) / r)

lemma subgaussianDeviationBound_def (σ : ℝ≥0) (u r : ℝ) :
    subgaussianDeviationBound σ u r = Real.sqrt (2 * (σ : ℝ) ^ 2 * (u + Real.log 2) / r) := by rfl

/-- **Example (Sub-Gaussian mean estimation, fixed-sample bound)**: For i.i.d. observations with
$\sigma^2$-sub-Gaussian centered law $X - \theta(P)$, the sample mean $\hat{\theta}_n$ satisfies
the high-probability deviation bound $F(u, r) = \sqrt{2 \sigma^2 (u + \log 2) / r}$. -/
theorem sampleMean_hasDeviationBound {model : Set (Measure ℝ)} {θ : Measure ℝ → ℝ}
    {σ : ℝ≥0} (hprob : ∀ P ∈ model, IsProbabilityMeasure P)
    (hsubg : ∀ P ∈ model, HasSubgaussianMGF (fun x : ℝ ↦ x - θ P) (σ ^ 2) P) :
    HasDeviationBound model θ sampleMean (subgaussianDeviationBound σ) := by
  rw [hasDeviationBound_iff]
  refine ⟨measurable_sampleMean, ?_, ?_, ?_⟩
  · intro r hr u₁ hu₁ u₂ hu₂ hle
    dsimp [subgaussianDeviationBound]
    refine Real.sqrt_le_sqrt ?_
    refine div_le_div_of_nonneg_right ?_ hr.le
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [sq_nonneg (σ : ℝ)]
  · intro u hu r₁ hr₁ r₂ hr₂ hle
    dsimp [subgaussianDeviationBound]
    refine Real.sqrt_le_sqrt ?_
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnum : 0 ≤ 2 * (σ : ℝ) ^ 2 * (u + Real.log 2) := by positivity
    exact div_le_div_of_nonneg_left hnum hr₁ hle
  · intro P hP α hα n hn1
    have : IsProbabilityMeasure P := hprob P hP
    let Y : Fin n → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i - θ P
    have hindep : iIndepFun Y (iidLaw P) := by
      have hcoord : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k - θ P) (iidLaw P) := by
        rw [iidLaw_def]
        exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x - θ P) (fun _ ↦ by fun_prop)
      exact hcoord.precomp Fin.val_injective
    have hY_subg : ∀ i : Fin n, HasSubgaussianMGF (Y i) (σ ^ 2) (iidLaw P) := fun i ↦ by
      have hmap : (iidLaw P).map (fun ω : ℕ → ℝ ↦ ω (i : ℕ)) = P := by
        rw [iidLaw_def]
        exact Measure.infinitePi_map_eval _ _
      have hident : IdentDistrib (fun x : ℝ ↦ x - θ P) (Y i) P (iidLaw P) :=
        { aemeasurable_fst := by fun_prop
          aemeasurable_snd := by fun_prop
          map_eq := by
            change P.map (fun x : ℝ ↦ x - θ P) =
              (iidLaw P).map ((fun x : ℝ ↦ x - θ P) ∘ (fun ω : ℕ → ℝ ↦ ω (i : ℕ)))
            rw [← Measure.map_map (by fun_prop) (by fun_prop), hmap] }
      exact (hsubg P hP).congr_identDistrib hident
    let t : ℝ := subgaussianDeviationBound σ (Real.log (1 / α)) (n : ℝ)
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmean_eq : ∀ ω : ℕ → ℝ,
        sampleMean n (fun i : Fin n ↦ ω i) - θ P = ∑ i : Fin n, (n : ℝ)⁻¹ * Y i ω := fun ω ↦ by
      dsimp [sampleMean, Y]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hmeas_good : MeasurableSet
        {ω : ℕ → ℝ | |sampleMean n (fun i : Fin n ↦ ω i) - θ P| ≤ t} := by
      have hm : Measurable (fun ω : ℕ → ℝ ↦ |sampleMean n (fun i : Fin n ↦ ω i) - θ P|) := by
        refine continuous_abs.measurable.comp (((measurable_sampleMean n).comp ?_).sub
          measurable_const)
        exact Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
      exact measurableSet_le hm measurable_const
    by_cases hσ : (σ : ℝ) = 0
    · have ht0 : t = 0 := by simp [t, subgaussianDeviationBound, hσ]
      have hσ_nn : σ ^ 2 = 0 := by
        ext
        simp [hσ]
      have hae_zero : ∀ i : Fin n, Y i =ᵐ[iidLaw P] 0 := fun i ↦ by
        have h0 := hY_subg i
        rw [hσ_nn] at h0
        exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hae_good : ∀ᵐ ω ∂(iidLaw P),
          |sampleMean n (fun i : Fin n ↦ ω i) - θ P| ≤ t := by
        have hall : ∀ᵐ ω ∂(iidLaw P), ∀ i : Fin n, Y i ω = 0 := ae_all_iff.mpr hae_zero
        filter_upwards [hall] with ω hω
        rw [hmean_eq ω, ht0]
        simp [hω]
      have hnull : (iidLaw P)
          {ω : ℕ → ℝ | |sampleMean n (fun i : Fin n ↦ ω i) - θ P| ≤ t}ᶜ = 0 :=
        ae_iff.mp hae_good
      have hnull_real : (iidLaw P).real
          {ω : ℕ → ℝ | |sampleMean n (fun i : Fin n ↦ ω i) - θ P| ≤ t}ᶜ = 0 := by
        simp [Measure.real, hnull]
      have htot := probReal_add_probReal_compl (μ := iidLaw P) hmeas_good
      linarith [hα.1]
    · have htail := hindep.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const hY_subg
        (fun _ : Fin n ↦ (n : ℝ)⁻¹) ht_nonneg
      have hsum_a2 : ((σ ^ 2 : ℝ≥0) : ℝ) * ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ 2 =
          (σ : ℝ) ^ 2 / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_pow]
        field_simp [hn_pos.ne']
      rw [hsum_a2] at htail
      have hσ_pos : 0 < (σ : ℝ) := lt_of_le_of_ne σ.2 (Ne.symm hσ)
      have h1α_pos : 0 < 1 / α := div_pos zero_lt_one hα.1
      have hlog_add : Real.log (1 / α) + Real.log 2 = Real.log (2 / α) := by
        rw [← Real.log_mul h1α_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf
      have harg_nonneg : 0 ≤ 2 * (σ : ℝ) ^ 2 * (Real.log (1 / α) + Real.log 2) / (n : ℝ) := by
        rw [hlog_add]
        have : 1 ≤ 2 / α := (one_le_div hα.1).mpr (by linarith [hα.2])
        have := Real.log_nonneg this
        positivity
      have ht_sq : t ^ 2 = 2 * (σ : ℝ) ^ 2 * Real.log (2 / α) / (n : ℝ) := by
        dsimp [t, subgaussianDeviationBound]
        rw [Real.sq_sqrt harg_nonneg, hlog_add]
      have hexp_arg : -t ^ 2 / (2 * ((σ : ℝ) ^ 2 / (n : ℝ))) = -Real.log (2 / α) := by
        rw [ht_sq]
        field_simp [hσ_pos.ne', hn_pos.ne']
      have hexp_le : 2 * Real.exp (-t ^ 2 / (2 * ((σ : ℝ) ^ 2 / (n : ℝ)))) ≤ α := by
        rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hα.1)]
        have : 2 * (2 / α)⁻¹ = α := by field_simp [hα.1.ne']
        linarith
      have hbad_le : (iidLaw P).real
          {ω : ℕ → ℝ | t < |sampleMean n (fun i : Fin n ↦ ω i) - θ P|} ≤ α := by
        have hsub : {ω : ℕ → ℝ | t < |sampleMean n (fun i : Fin n ↦ ω i) - θ P|} ⊆
            {ω : ℕ → ℝ | t ≤ |∑ i : Fin n, (n : ℝ)⁻¹ * Y i ω|} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [← hmean_eq ω]
          exact hω.le
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans hexp_le)
      have hcompl : {ω : ℕ → ℝ | |sampleMean n (fun i : Fin n ↦ ω i) - θ P| ≤ t}ᶜ =
          {ω : ℕ → ℝ | t < |sampleMean n (fun i : Fin n ↦ ω i) - θ P|} := by
        ext ω; simp
      have htot := probReal_add_probReal_compl (μ := iidLaw P) hmeas_good
      rw [hcompl] at htot
      linarith

/-- **Example (Sub-Gaussian mean estimation, $n \ge 2$)**: Time-uniform deviation bound for the
doubling sample mean of $\sigma^2$-sub-Gaussian observations across all $n \ge 2$. -/
theorem subgaussian_doubling_time_uniform_ge_two {model : Set (Measure ℝ)}
    {θ : Measure ℝ → ℝ} {σ : ℝ≥0} (hprob : ∀ P ∈ model, IsProbabilityMeasure P)
    (hsubg : ∀ P ∈ model, HasSubgaussianMGF (fun x : ℝ ↦ x - θ P) (σ ^ 2) P)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ P ∈ model, 1 - α ≤ (iidLaw P).real
      {ω : ℕ → ℝ | ∀ n : ℕ, 2 ≤ n →
        |doublingEstimator sampleMean n (fun i : Fin n ↦ ω i) - θ P| ≤
          Real.sqrt (4 * (σ : ℝ) ^ 2 *
            (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (2 / α) + 1 / 2) / (n : ℝ))} := by
  intro P hP
  have : IsProbabilityMeasure P := hprob P hP
  have hcov := doubling_time_uniform_bound_ge_two hprob (sampleMean_hasDeviationBound hprob hsubg)
    hα P hP
  refine hcov.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω n hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 / α := div_pos zero_lt_one hα.1
  have hlog_add : Real.log (1 / α) + Real.log 2 = Real.log (2 / α) := by
    rw [← Real.log_mul h1α_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  have heq : subgaussianDeviationBound σ
      (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (1 / α) + 1 / 2) ((n : ℝ) / 2) =
      Real.sqrt (4 * (σ : ℝ) ^ 2 *
        (2 * Real.log (Real.logb 2 (n : ℝ)) + Real.log (2 / α) + 1 / 2) / (n : ℝ)) := by
    dsimp [subgaussianDeviationBound]
    congr 1
    rw [← hlog_add]
    field_simp [hn_pos.ne']
    ring
  rw [← heq]
  exact hω n hn2

/-- **Example (Sub-Gaussian mean estimation, all $n \ge 1$)**: Full `IsTimeUniformEstimator`
guarantee for the doubling sample mean across all $n \ge 1$. -/
theorem subgaussian_doubling_time_uniform {model : Set (Measure ℝ)}
    {θ : Measure ℝ → ℝ} {σ : ℝ≥0} (hprob : ∀ P ∈ model, IsProbabilityMeasure P)
    (hsubg : ∀ P ∈ model, HasSubgaussianMGF (fun x : ℝ ↦ x - θ P) (σ ^ 2) P)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsTimeUniformEstimator model θ α
      (fun n : ℕ ↦ Real.sqrt (4 * (σ : ℝ) ^ 2 *
        (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (2 / α) + 1 / 2) / (n : ℝ)))
      (doublingEstimator sampleMean) := by
  have htu := doubling_time_uniform_bound hprob (sampleMean_hasDeviationBound hprob hsubg) hα
  rw [isTimeUniformEstimator_iff] at htu ⊢
  refine ⟨htu.1, fun P hP ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob P hP
  refine (htu.2 P hP).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 / α := div_pos zero_lt_one hα.1
  have hlog_add : Real.log (1 / α) + Real.log 2 = Real.log (2 / α) := by
    rw [← Real.log_mul h1α_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  have heq : subgaussianDeviationBound σ
      (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (1 / α) + 1 / 2) ((n : ℝ) / 2) =
      Real.sqrt (4 * (σ : ℝ) ^ 2 *
        (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (2 / α) + 1 / 2) / (n : ℝ)) := by
    dsimp [subgaussianDeviationBound]
    congr 1
    rw [← hlog_add]
    field_simp [hn_pos.ne']
    ring
  rw [← heq]
  exact hω n hn1

end SubGaussianExample

end Papers.arxiv_2402_08794
