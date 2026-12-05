module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Estimation of bid
   and ask pricing for European option under mixed fractional Brownian motion environment with
   superimposed jumps", arXiv:2406.16373v1, https://arxiv.org/abs/2406.16373. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2406_16373.GaussianModels

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Finance.BlackScholes.Basic
import TauCeti.Probability.Independence.RandomPrefix

/-!
# Poisson Counting Processes, Jump Multipliers, and Jump-Mixed-fBM Stock Models

This module extends `Papers.«arxiv-2406.16373».GaussianModels` with the jump-diffusion
infrastructure from Sections 3a, 3b, and 4 of B. L. S. Prakasa Rao's paper *Estimation of bid and
ask pricing for European option under mixed fractional Brownian motion environment with superimposed
jumps* (`arXiv:2406.16373v1`):

1. **Poisson counting process and jump multiplier**: `IsPoissonCountingProcess` (canonical
   realization by `poissonCountingProcess` under `unitExpSeqLaw`) with small-time jump
   asymptotics, the random compound jump multiplier `jumpMultiplier` with exact first moment,
   second moment, $L^2$ membership, and variance.
2. **Jump-mixed-fBM stock price and European call pricing**: `jumpMixedFBMStock`, its exact
   expectation, `riskNeutralDrift` and no-arbitrage characterization, and the European call option
   expectation formula `jumpEuropeanCallPrice` with both product-Gaussian and Yu–Yan conditioning
   representations.
3. **SDE stock and log-return models**: `sdeGeomMixedFBM`, `logReturnMixedFBM`, and
   `sdeJumpStock`, with their Gaussian/log-normal laws, $L^2$ integrability, expectations, second
   moments, and atomlessness (`NullSingletonClass`) of the terminal stock law.

## Main declarations

* `Papers.«arxiv-2406.16373».IsPoissonCountingProcess`,
  `Papers.«arxiv-2406.16373».isPoissonCountingProcess_poissonCountingProcess`,
  `Papers.«arxiv-2406.16373».jumpMultiplier`,
  `Papers.«arxiv-2406.16373».integral_jumpMultiplier`,
  `Papers.«arxiv-2406.16373».integral_sq_jumpMultiplier`,
  `Papers.«arxiv-2406.16373».variance_jumpMultiplier`.
* `Papers.«arxiv-2406.16373».jumpMixedFBMStock`,
  `Papers.«arxiv-2406.16373».integral_jumpMixedFBMStock`,
  `Papers.«arxiv-2406.16373».riskNeutralDrift`,
  `Papers.«arxiv-2406.16373».riskNeutralDrift_iff_noArbitrage`,
  `Papers.«arxiv-2406.16373».jumpEuropeanCallPrice`,
  `Papers.«arxiv-2406.16373».jumpEuropeanCallPrice_eq_prod_gaussian`,
  `Papers.«arxiv-2406.16373».jumpEuropeanCallPrice_eq_integral_yuYanCallPrice`.
* `Papers.«arxiv-2406.16373».sdeGeomMixedFBM`,
  `Papers.«arxiv-2406.16373».logReturnMixedFBM`,
  `Papers.«arxiv-2406.16373».sdeJumpStock`,
  `Papers.«arxiv-2406.16373».hasLaw_logReturnMixedFBM`,
  `Papers.«arxiv-2406.16373».memLp_two_sdeJumpStock`,
  `Papers.«arxiv-2406.16373».nullSingletonClass_map_sdeGeomMixedFBM`,
  `Papers.«arxiv-2406.16373».nullSingletonClass_map_sdeJumpStock`.

## Source correspondence

* Section 3a (`arXiv:2406.16373v1`, lines 281–318): `IsPoissonCountingProcess`,
  `IsPoissonCountingProcess.tendsto_prob_jump_eq_one_div`,
  `IsPoissonCountingProcess.tendsto_prob_jump_ge_two_div`, `jumpMultiplier`,
  `integral_jumpMultiplier`, `integral_sq_jumpMultiplier`, `variance_jumpMultiplier`,
  `jumpMixedFBMStock`, `integral_jumpMixedFBMStock`, `riskNeutralDrift`,
  `riskNeutralDrift_iff_noArbitrage`, `jumpEuropeanCallPrice`,
  `jumpEuropeanCallPrice_eq_prod_gaussian`, `jumpEuropeanCallPrice_eq_integral_yuYanCallPrice`.
* Section 3b and Section 4 (`arXiv:2406.16373v1`, lines 319–333, 381–383): `sdeGeomMixedFBM`,
  `logReturnMixedFBM`, `sdeJumpStock`, `hasLaw_logReturnMixedFBM`, `hasLaw_sdeGeomMixedFBM`,
  `memLp_two_sdeJumpStock`, `nullSingletonClass_map_sdeGeomMixedFBM`,
  `nullSingletonClass_map_sdeJumpStock`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2406_16373

/-! ### Poisson counting process, jump multiplier, and jump-mixed-fBM moments -/

section PoissonAndJumpMultiplier

/-- A natural-valued stochastic process `N : ℝ≥0 → Ω → ℕ` on `(Ω, P)` is a **homogeneous Poisson
counting process** with rate `lam : ℝ≥0` if every sample path starts at `0`, is monotone
nondecreasing and càdlàg, each increment `N t - N s` (`s ≤ t`) has law `Po(lam * (t - s))`, and
each increment `N t - N s` is independent of the past trajectory `(N u : u ≤ s)`. -/
structure IsPoissonCountingProcess {Ω : Type*} [MeasurableSpace Ω]
    (lam : ℝ≥0) (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) : Prop where
  /-- Every path starts at zero at time `0`. -/
  zero_time : ∀ ω, N 0 ω = 0
  /-- Every path is monotone nondecreasing in time. -/
  monotone : ∀ ω, Monotone (N · ω)
  /-- Every path is càdlàg (right-continuous with left limits). -/
  isCadlag : ∀ ω, IsCadlag (N · ω)
  /-- Increments `N t - N s` (`s ≤ t`) have the Poisson law `Po(lam * (t - s))`. -/
  hasLaw_sub : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P
  /-- Increments `N t - N s` (`s ≤ t`) are independent of the history up to time `s`. -/
  indepFun_sub_history : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    IndepFun (fun ω ↦ N t ω - N s ω) (fun ω (u : Set.Iic s) ↦ N u.1 ω) P

/-- Unfolding characterization of `IsPoissonCountingProcess`. -/
theorem isPoissonCountingProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (lam : ℝ≥0) (N : ℝ≥0 → Ω → ℕ) (P : Measure Ω) :
    IsPoissonCountingProcess lam N P ↔
      (∀ ω, N 0 ω = 0) ∧
      (∀ ω, Monotone (N · ω)) ∧
      (∀ ω, IsCadlag (N · ω)) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        IndepFun (fun ω ↦ N t ω - N s ω) (fun ω (u : Set.Iic s) ↦ N u.1 ω) P) :=
  ⟨fun h ↦ ⟨h.zero_time, h.monotone, h.isCadlag, h.hasLaw_sub, h.indepFun_sub_history⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsPoissonCountingProcess

variable {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {P : Measure Ω}

/-- The underlying measure `P` of a Poisson counting process is a probability measure. -/
theorem isProbabilityMeasure (hN : IsPoissonCountingProcess lam N P) :
    IsProbabilityMeasure P :=
  (hN.hasLaw_sub (le_refl 0)).isProbabilityMeasure

/-- At any time `t : ℝ≥0`, `N t` has the Poisson law `Po(lam * t)` under `P`. -/
theorem hasLaw_eval (hN : IsPoissonCountingProcess lam N P) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (lam * t)) P := by
  have hsub := hN.hasLaw_sub (by positivity : (0 : ℝ≥0) ≤ t)
  rw [tsub_zero] at hsub
  refine hsub.congr (ae_of_all _ fun ω ↦ ?_)
  simp [hN.zero_time ω]

/-- **Small-time single-jump asymptotic**: `P(N(t + h) - N(t) = 1) / h → lam` as `h → 0⁺`. -/
theorem tendsto_prob_jump_eq_one_div (hN : IsPoissonCountingProcess lam N P) (t : ℝ≥0) :
    Tendsto (fun h : ℝ≥0 ↦ P.real {ω | N (t + h) ω - N t ω = 1} / (h : ℝ))
      (𝓝[>] 0) (𝓝 (lam : ℝ)) := by
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0),
      ‖P.real {ω | N (t + h) ω - N t ω = 1} / (h : ℝ) - (lam : ℝ)‖ ≤
        (lam : ℝ) ^ 2 * (h : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    have hlaw := hN.hasLaw_sub (le_self_add : t ≤ t + h)
    rw [add_tsub_cancel_left] at hlaw
    have hprob : P.real {ω | N (t + h) ω - N t ω = 1} = (poissonMeasure (lam * h)).real {1} := by
      have h1 : {n : ℕ | n = 1} = {1} := by ext n; simp
      simpa only [h1] using hlaw.measureReal_eq (p := fun n : ℕ ↦ n = 1) .of_discrete
    have hsub_le := abs_poissonMeasure_real_singleton_one_sub_le (lam * h)
    rw [hprob, Real.norm_eq_abs, show (poissonMeasure (lam * h)).real {1} / (h : ℝ) - (lam : ℝ) =
        ((poissonMeasure (lam * h)).real {1} - ((lam * h : ℝ≥0) : ℝ)) / (h : ℝ) by
      rw [NNReal.coe_mul]; field_simp [hh_pos.ne']]
    rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    calc |(poissonMeasure (lam * h)).real {1} - ((lam * h : ℝ≥0) : ℝ)|
        ≤ ((lam * h : ℝ≥0) : ℝ) ^ 2 := hsub_le
      _ = (lam : ℝ) ^ 2 * (h : ℝ) * (h : ℝ) := by rw [NNReal.coe_mul]; ring
  have hlim : Tendsto (fun h : ℝ≥0 ↦ (lam : ℝ) ^ 2 * (h : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [NNReal.coe_zero, mul_zero] using
      tendsto_const_nhds.mul
        ((NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim)

/-- **Small-time multiple-jump asymptotic**: `P(N(t + h) - N(t) ≥ 2) / h → 0` as `h → 0⁺`. -/
theorem tendsto_prob_jump_ge_two_div (hN : IsPoissonCountingProcess lam N P) (t : ℝ≥0) :
    Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ N (t + h) ω - N t ω} / (h : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0),
      P.real {ω | 2 ≤ N (t + h) ω - N t ω} / (h : ℝ) ≤ ((lam : ℝ) ^ 2 / 2) * (h : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    have hlaw := hN.hasLaw_sub (le_self_add : t ≤ t + h)
    rw [add_tsub_cancel_left] at hlaw
    have hprob : P.real {ω | 2 ≤ N (t + h) ω - N t ω} =
        (poissonMeasure (lam * h)).real (Set.Ici 2) :=
      hlaw.measureReal_eq (p := fun n : ℕ ↦ 2 ≤ n) .of_discrete
    rw [hprob, div_le_iff₀ hh_pos]
    calc (poissonMeasure (lam * h)).real (Set.Ici 2)
        ≤ ((lam * h : ℝ≥0) : ℝ) ^ 2 / 2 := poissonMeasure_real_Ici_two_le (lam * h)
      _ = ((lam : ℝ) ^ 2 / 2) * (h : ℝ) * (h : ℝ) := by rw [NNReal.coe_mul]; ring
  have hlim : Tendsto (fun h : ℝ≥0 ↦ ((lam : ℝ) ^ 2 / 2) * (h : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [NNReal.coe_zero, mul_zero] using
      tendsto_const_nhds.mul
        ((NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
  exact squeeze_zero'
    (Eventually.of_forall fun h : ℝ≥0 ↦ div_nonneg measureReal_nonneg h.coe_nonneg) hbound hlim

end IsPoissonCountingProcess

/-- The canonical rate-`lam` càdlàg Poisson counting process `poissonCountingProcess lam` on
`(ℕ → ℝ≥0, unitExpSeqLaw)` satisfies `IsPoissonCountingProcess`. -/
theorem isPoissonCountingProcess_poissonCountingProcess (lam : ℝ≥0) :
    IsPoissonCountingProcess lam (poissonCountingProcess lam) unitExpSeqLaw where
  zero_time := poissonCountingProcess_zero_time lam
  monotone := monotone_poissonCountingProcess lam
  isCadlag := isCadlag_poissonCountingProcess lam
  hasLaw_sub := fun _ _ hst ↦ hasLaw_poissonCountingProcess_sub lam hst
  indepFun_sub_history := fun _ _ hst ↦ indepFun_poissonCountingProcess_sub_history lam hst

/-- The **compound jump multiplier** `J(t) = ∏_{i < N(t)} J_i` (empty product equals `1`). -/
def jumpMultiplier {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range (N t ω), J i ω

/-- Defining equation for `jumpMultiplier`. -/
theorem jumpMultiplier_def {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    jumpMultiplier N J t ω = ∏ i ∈ Finset.range (N t ω), J i ω :=
  jumpMultiplier.eq_def N J t ω

/-- Pointwise evaluation formula for `jumpMultiplier`. -/
@[simp, grind =]
theorem jumpMultiplier_apply {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    jumpMultiplier N J t ω = ∏ i ∈ Finset.range (N t ω), J i ω :=
  jumpMultiplier.eq_def N J t ω

/-- When no jumps occur (`N t ω = 0`), the jump multiplier equals `1`. -/
theorem jumpMultiplier_of_eq_zero {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hN : N t ω = 0) :
    jumpMultiplier N J t ω = 1 := by
  simp [jumpMultiplier_apply, hN]

/-- At `t = 0`, if `N 0 ω = 0` then `jumpMultiplier N J 0 ω = 1`. -/
theorem jumpMultiplier_zero_time {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} (J : ℕ → Ω → ℝ)
    {ω : Ω} (hN : N 0 ω = 0) :
    jumpMultiplier N J 0 ω = 1 :=
  jumpMultiplier_of_eq_zero hN

/-- Pointwise positivity of `jumpMultiplier` when all jump sizes are positive. -/
theorem jumpMultiplier_pos {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) {J : ℕ → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hJ : ∀ i, 0 < J i ω) :
    0 < jumpMultiplier N J t ω := by
  rw [jumpMultiplier_apply]
  exact Finset.prod_pos fun i _ ↦ hJ i

/-- Almost-sure positivity of `jumpMultiplier` when each jump `J i` is almost surely positive. -/
theorem ae_jumpMultiplier_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : ℝ≥0 → Ω → ℕ) {J : ℕ → Ω → ℝ} (hJ : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 < jumpMultiplier N J t ω := by
  filter_upwards [ae_all_iff.mpr hJ] with ω hω
  exact jumpMultiplier_pos N hω

private lemma measurable_prefixProd :
    Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∏ i ∈ Finset.range p.1, p.2 i :=
  measurable_from_prod_countable_right fun n ↦
    Finset.measurable_prod (Finset.range n) fun i _ ↦ measurable_pi_apply i

private lemma enorm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.eNorm_eq_ofReal_abs, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs,
      ← Real.eNorm_eq_ofReal_abs, ih]

/-- Almost-everywhere measurability of `jumpMultiplier` at time `t`. -/
theorem aemeasurable_jumpMultiplier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : AEMeasurable (N t) P) (hJ : ∀ i, AEMeasurable (J i) P) :
    AEMeasurable (jumpMultiplier N J t) P := by
  have heq : jumpMultiplier N J t =
      (fun p : ℕ × (ℕ → ℝ) ↦ ∏ i ∈ Finset.range p.1, p.2 i) ∘
        fun ω ↦ (N t ω, fun i ↦ J i ω) :=
    funext fun ω ↦ jumpMultiplier_apply N J t ω
  rw [heq]
  exact measurable_prefixProd.comp_aemeasurable (hN.prodMk (aemeasurable_pi_iff.mpr hJ))

/-- Integrability of `jumpMultiplier N J t` when `N t ∼ Po(lam * t)` is independent of an
i.i.d. integrable jump sequence `J`. -/
theorem integrable_jumpMultiplier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam t : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : HasLaw (N t) (poissonMeasure (lam * t)) P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hNJ : IndepFun (N t) (fun ω i ↦ J i ω) P) :
    Integrable (jumpMultiplier N J t) P := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let ν : Measure ℝ := P.map (J 0)
  have hJ_law : ∀ i, HasLaw (J i) ν P := fun i ↦
    ⟨(hJ_id i).aemeasurable_fst, (hJ_id i).map_eq⟩
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hae : AEMeasurable (jumpMultiplier N J t) P :=
    aemeasurable_jumpMultiplier hN.aemeasurable fun i ↦ (hJ_id i).aemeasurable_fst
  refine ⟨hae.aestronglyMeasurable, ?_⟩
  have heq : (fun ω ↦ ‖jumpMultiplier N J t ω‖ₑ) =
      fun ω ↦ ∏ i : Fin (N t ω), ‖J i.1 ω‖ₑ := by
    ext ω
    rw [jumpMultiplier_apply, enorm_finset_prod,
      ← Fin.prod_univ_eq_prod_range (fun i ↦ ‖J i ω‖ₑ) (N t ω)]
  change ∫⁻ ω, ‖jumpMultiplier N J t ω‖ₑ ∂P < ⊤
  rw [heq]
  let h : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞ := fun n x ↦ ∏ i : Fin n, ‖x i‖ₑ
  have hh : ∀ n, Measurable (h n) := fun n ↦
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_eNorm.comp (measurable_pi_apply i)
  have hpref := hNJ.lintegral_random_prefix hJ_ind hJ_law hN hh
  change (∫⁻ ω, h (N t ω) (fun i ↦ J i ω) ∂P) = _ at hpref
  rw [hpref]
  have hν_int : Integrable (fun z : ℝ ↦ z) ν :=
    (integrable_map_measure aestronglyMeasurable_id (hJ_id 0).aemeasurable_fst).mpr hJ_int
  set c : ℝ := ∫ z, ‖z‖ ∂ν
  have hc0 : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hc_lt : ∫⁻ z, ‖z‖ₑ ∂ν = ENNReal.ofReal c := by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal hν_int.norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  have hpi : ∀ n : ℕ, ∫⁻ x : Fin n → ℝ, h n x ∂Measure.pi (fun _ : Fin n ↦ ν) =
      ENNReal.ofReal (c ^ n) := by
    intro n
    have hind_pi : iIndepFun (fun i (x : Fin n → ℝ) ↦ ‖x i‖ₑ) (Measure.pi fun _ : Fin n ↦ ν) :=
      (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun _ z ↦ ‖z‖ₑ)
        (fun _ ↦ measurable_eNorm)
    rw [show (∫⁻ x : Fin n → ℝ, h n x ∂Measure.pi (fun _ : Fin n ↦ ν)) =
        ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, ‖x i‖ₑ ∂Measure.pi (fun _ : Fin n ↦ ν) from rfl,
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_pi
        (fun i ↦ measurable_eNorm.comp (measurable_pi_apply i))]
    have hfac : ∀ i : Fin n,
        ∫⁻ x : Fin n → ℝ, ‖x i‖ₑ ∂Measure.pi (fun _ : Fin n ↦ ν) = ENNReal.ofReal c := by
      intro i
      change (∫⁻ x : Fin n → ℝ, (fun z : ℝ ↦ ‖z‖ₑ) (Function.eval i x)
        ∂Measure.pi fun _ : Fin n ↦ ν) = ENNReal.ofReal c
      rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i).lintegral_comp measurable_eNorm]
      exact hc_lt
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hc0]
  simp_rw [hpi]
  rw [lintegral_ofReal_poissonMeasure (fun n ↦ pow_nonneg hc0 n) (lam * t)
    (a := Real.exp ((c - 1) * ((lam * t : ℝ≥0) : ℝ)))]
  · exact ENNReal.ofReal_lt_top
  · exact hasSum_pow_poissonMeasure (lam * t) c

/-- **First moment of the jump multiplier**:
`E[J(t)] = exp ((E[J_0] - 1) * lam * t)`. -/
theorem integral_jumpMultiplier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam t : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : HasLaw (N t) (poissonMeasure (lam * t)) P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hNJ : IndepFun (N t) (fun ω i ↦ J i ω) P) :
    ∫ ω, jumpMultiplier N J t ω ∂P =
      Real.exp (((∫ ω, J 0 ω ∂P) - 1) * (lam : ℝ) * (t : ℝ)) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let ν : Measure ℝ := P.map (J 0)
  have hJ_law : ∀ i, HasLaw (J i) ν P := fun i ↦
    ⟨(hJ_id i).aemeasurable_fst, (hJ_id i).map_eq⟩
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hseq : AEMeasurable (fun ω i ↦ J i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hJ_id i).aemeasurable_fst
  have hpair := hNJ.hasLaw_prod hN (hJ_ind.hasLaw_infinitePi hJ_law hseq)
  let Φ : ℕ × (ℕ → ℝ) → ℝ := fun p ↦ ∏ i ∈ Finset.range p.1, p.2 i
  have hΦ_meas : Measurable Φ := measurable_prefixProd
  have hint_J : Integrable (jumpMultiplier N J t) P :=
    integrable_jumpMultiplier hN hJ_ind hJ_id hJ_int hNJ
  have hcomp_eq : jumpMultiplier N J t = Φ ∘ (fun ω ↦ (N t ω, fun i ↦ J i ω)) :=
    funext fun ω ↦ jumpMultiplier_apply N J t ω
  have hΦ_int : Integrable Φ ((poissonMeasure (lam * t)).prod (Measure.infinitePi fun _ ↦ ν)) := by
    rw [← hpair.map_eq]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable hpair.aemeasurable).mpr
      (hcomp_eq ▸ hint_J)
  rw [hcomp_eq, hpair.integral_comp hΦ_meas.aestronglyMeasurable, integral_prod _ hΦ_int]
  have hinner : ∀ n : ℕ,
      ∫ x : ℕ → ℝ, Φ (n, x) ∂Measure.infinitePi (fun _ ↦ ν) = (∫ ω, J 0 ω ∂P) ^ n := by
    intro n
    have hproj :
        (fun x : ℕ → ℝ ↦ Φ (n, x)) =
          (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) ∘ fun x (i : Fin n) ↦ x i.1 := by
      ext x
      dsimp only [Φ, Function.comp_apply]
      exact (Fin.prod_univ_eq_prod_range (fun i ↦ x i) n).symm
    have hmp := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨ν, hν_prob⟩ n
    simp only [ProbabilityMeasure.coe_mk] at hmp
    have hproj_meas : Measurable (fun x : ℕ → ℝ ↦ fun i : Fin n ↦ x i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hprod_meas : Measurable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
    rw [hproj]
    change ∫ x : ℕ → ℝ, (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) (fun i : Fin n ↦ x i.1)
        ∂Measure.infinitePi (fun _ ↦ ν) = _
    rw [← integral_map hproj_meas.aemeasurable hprod_meas.aestronglyMeasurable, hmp,
      integral_fintype_prod_eq_prod (E := fun _ : Fin n ↦ ℝ) (fun _ z ↦ z),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact ((hJ_law 0).integral_eq).symm
  simp_rw [hinner]
  have hpgf := pgf_poissonMeasure (lam * t) (∫ ω, J 0 ω ∂P)
  rw [pgf_def] at hpgf
  simp only [id_eq, integral_poissonMeasure, smul_eq_mul, NNReal.coe_mul] at hpgf ⊢
  rw [hpgf]
  congr 1
  ring

/-- `jumpMultiplier N J t` belongs to `L^2(P)` when `J 0 ∈ L^2(P)`. -/
theorem memLp_two_jumpMultiplier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam t : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : HasLaw (N t) (poissonMeasure (lam * t)) P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_mem : MemLp (J 0) 2 P)
    (hNJ : IndepFun (N t) (fun ω i ↦ J i ω) P) :
    MemLp (jumpMultiplier N J t) 2 P := by
  have hae := aemeasurable_jumpMultiplier hN.aemeasurable fun i ↦ (hJ_id i).aemeasurable_fst
  rw [memLp_two_iff_integrable_sq hae.aestronglyMeasurable]
  have hsq :
      (fun ω ↦ (jumpMultiplier N J t ω) ^ 2) = jumpMultiplier N (fun i ω ↦ (J i ω) ^ 2) t := by
    ext ω
    simp [jumpMultiplier_apply, Finset.prod_pow]
  rw [hsq]
  have hJ2_ind : iIndepFun (fun i ω ↦ (J i ω) ^ 2) P :=
    hJ_ind.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hJ2_id : ∀ i, IdentDistrib (fun ω ↦ (J i ω) ^ 2) (fun ω ↦ (J 0 ω) ^ 2) P P :=
    fun i ↦ (hJ_id i).pow
  have hNJ2 : IndepFun (N t) (fun ω i ↦ (J i ω) ^ 2) P :=
    hNJ.comp measurable_id (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).pow_const 2)
  exact integrable_jumpMultiplier hN hJ2_ind hJ2_id hJ_mem.integrable_sq hNJ2

/-- **Second raw moment of the jump multiplier**:
`E[J(t)^2] = exp ((E[J_0^2] - 1) * lam * t)`. -/
theorem integral_sq_jumpMultiplier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam t : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : HasLaw (N t) (poissonMeasure (lam * t)) P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_mem : MemLp (J 0) 2 P)
    (hNJ : IndepFun (N t) (fun ω i ↦ J i ω) P) :
    ∫ ω, (jumpMultiplier N J t ω) ^ 2 ∂P =
      Real.exp (((∫ ω, (J 0 ω) ^ 2 ∂P) - 1) * (lam : ℝ) * (t : ℝ)) := by
  have hsq :
      (fun ω ↦ (jumpMultiplier N J t ω) ^ 2) = jumpMultiplier N (fun i ω ↦ (J i ω) ^ 2) t := by
    ext ω
    simp [jumpMultiplier_apply, Finset.prod_pow]
  rw [hsq]
  have hJ2_ind : iIndepFun (fun i ω ↦ (J i ω) ^ 2) P :=
    hJ_ind.comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hJ2_id : ∀ i, IdentDistrib (fun ω ↦ (J i ω) ^ 2) (fun ω ↦ (J 0 ω) ^ 2) P P :=
    fun i ↦ (hJ_id i).pow
  have hNJ2 : IndepFun (N t) (fun ω i ↦ (J i ω) ^ 2) P :=
    hNJ.comp measurable_id (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).pow_const 2)
  exact integral_jumpMultiplier hN hJ2_ind hJ2_id hJ_mem.integrable_sq hNJ2

/-- **Variance of the jump multiplier**:
`Var[J(t); P] = exp ((E[J_0^2] - 1) * lam * t) - exp (2 * (E[J_0] - 1) * lam * t)`. -/
theorem variance_jumpMultiplier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam t : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : HasLaw (N t) (poissonMeasure (lam * t)) P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_mem : MemLp (J 0) 2 P)
    (hNJ : IndepFun (N t) (fun ω i ↦ J i ω) P) :
    Var[jumpMultiplier N J t; P] =
      Real.exp (((∫ ω, (J 0 ω) ^ 2 ∂P) - 1) * (lam : ℝ) * (t : ℝ)) -
        Real.exp (2 * ((∫ ω, J 0 ω ∂P) - 1) * (lam : ℝ) * (t : ℝ)) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmem := memLp_two_jumpMultiplier hN hJ_ind hJ_id hJ_mem hNJ
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_sq_jumpMultiplier hN hJ_ind hJ_id hJ_mem hNJ,
    integral_jumpMultiplier hN hJ_ind hJ_id (hJ_mem.integrable one_le_two) hNJ,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The **jump-mixed-fBM stock price process** (Section 3a parametrization):
`S t ω = geomMixedFBM s₀ g σ ε W_H W t ω * jumpMultiplier N J t ω`. -/
def jumpMixedFBMStock {Ω : Type*} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  geomMixedFBM s₀ g σ ε W_H W t ω * jumpMultiplier N J t ω

/-- Defining equation for `jumpMixedFBMStock`. -/
theorem jumpMixedFBMStock_def {Ω : Type*} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    jumpMixedFBMStock s₀ g σ ε W_H W N J t ω =
      geomMixedFBM s₀ g σ ε W_H W t ω * jumpMultiplier N J t ω :=
  jumpMixedFBMStock.eq_def s₀ g σ ε W_H W N J t ω

/-- Pointwise evaluation formula for `jumpMixedFBMStock`. -/
@[simp, grind =]
theorem jumpMixedFBMStock_apply {Ω : Type*} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    jumpMixedFBMStock s₀ g σ ε W_H W N J t ω =
      geomMixedFBM s₀ g σ ε W_H W t ω * jumpMultiplier N J t ω :=
  jumpMixedFBMStock.eq_def s₀ g σ ε W_H W N J t ω

/-- Almost-sure positivity of `jumpMixedFBMStock` when `0 < s₀` and jumps are almost surely
positive. -/
theorem ae_jumpMixedFBMStock_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s₀ : ℝ} (hs₀ : 0 < s₀) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) {J : ℕ → Ω → ℝ}
    (hJ : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 < jumpMixedFBMStock s₀ g σ ε W_H W N J t ω := by
  filter_upwards [ae_jumpMultiplier_pos N hJ t] with ω hω
  rw [jumpMixedFBMStock_apply]
  exact mul_pos (geomMixedFBM_pos hs₀ g σ ε W_H W t ω) hω

/-- Almost-everywhere measurability of `jumpMixedFBMStock` at time `t`. -/
theorem aemeasurable_jumpMixedFBMStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : AEMeasurable (N t) P) (hJ : ∀ i, AEMeasurable (J i) P) :
    AEMeasurable (jumpMixedFBMStock s₀ g σ ε W_H W N J t) P := by
  have heq : jumpMixedFBMStock s₀ g σ ε W_H W N J t =
      fun ω ↦ geomMixedFBM s₀ g σ ε W_H W t ω * jumpMultiplier N J t ω :=
    funext fun ω ↦ jumpMixedFBMStock_apply s₀ g σ ε W_H W N J t ω
  rw [heq]
  exact (aemeasurable_geomMixedFBM s₀ g σ ε hWH hW t).mul (aemeasurable_jumpMultiplier hN hJ)

private lemma indepFun_geomMixedFBM_jumpMultiplier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    IndepFun (geomMixedFBM s₀ g σ ε W_H W t) (jumpMultiplier N J t) P := by
  have hφ : Measurable fun p : ℝ × ℝ ↦ s₀ * Real.exp (g t + σ * p.1 + ε * p.2) := by fun_prop
  have hψ : Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∏ i ∈ Finset.range p.1, p.2 i :=
    measurable_prefixProd
  have hcomp := hind_split.comp hφ hψ
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp [geomMixedFBM_apply]
  · simp [jumpMultiplier_apply]

/-- Integrability of `jumpMixedFBMStock s₀ g σ ε W_H W N J t`. -/
theorem integrable_jumpMixedFBMStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W_H t) (W t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    Integrable (jumpMixedFBMStock s₀ g σ ε W_H W N J t) P := by
  have hind_SJ := indepFun_geomMixedFBM_jumpMultiplier s₀ g σ ε hind_split
  have h1 := integrable_geomMixedFBM hH s₀ g σ ε hWH hW hind_BM
  have h2 := integrable_jumpMultiplier (hN.hasLaw_eval t) hJ_ind hJ_id hJ_int hind_NJ
  have heq : jumpMixedFBMStock s₀ g σ ε W_H W N J t =
      geomMixedFBM s₀ g σ ε W_H W t * jumpMultiplier N J t :=
    funext fun ω ↦ jumpMixedFBMStock_apply s₀ g σ ε W_H W N J t ω
  rw [heq]
  exact hind_SJ.integrable_mul h1 h2

/-- `jumpMixedFBMStock s₀ g σ ε W_H W N J t` belongs to `L^2(P)` when `J 0 ∈ L^2(P)`. -/
theorem memLp_two_jumpMixedFBMStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_mem : MemLp (J 0) 2 P)
    (hind_BM : IndepFun (W_H t) (W t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    MemLp (jumpMixedFBMStock s₀ g σ ε W_H W N J t) 2 P := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hae := aemeasurable_jumpMixedFBMStock s₀ g σ ε hWH hW (hN.hasLaw_eval t).aemeasurable
    fun i ↦ (hJ_id i).aemeasurable_fst
  rw [memLp_two_iff_integrable_sq hae.aestronglyMeasurable]
  have hind_SJ := indepFun_geomMixedFBM_jumpMultiplier s₀ g σ ε hind_split
  have hind_sq : IndepFun (fun ω ↦ (geomMixedFBM s₀ g σ ε W_H W t ω) ^ 2)
      (fun ω ↦ (jumpMultiplier N J t ω) ^ 2) P :=
    hind_SJ.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have h1 : Integrable (fun ω ↦ (geomMixedFBM s₀ g σ ε W_H W t ω) ^ 2) P :=
    (memLp_two_geomMixedFBM hH s₀ g σ ε hWH hW hind_BM).integrable_sq
  have h2 : Integrable (fun ω ↦ (jumpMultiplier N J t ω) ^ 2) P :=
    (memLp_two_jumpMultiplier (hN.hasLaw_eval t) hJ_ind hJ_id hJ_mem hind_NJ).integrable_sq
  have heq : (fun ω ↦ (jumpMixedFBMStock s₀ g σ ε W_H W N J t ω) ^ 2) =
      (fun ω ↦ (geomMixedFBM s₀ g σ ε W_H W t ω) ^ 2) *
        (fun ω ↦ (jumpMultiplier N J t ω) ^ 2) := by
    ext ω
    simp [jumpMixedFBMStock_apply, mul_pow]
  rw [heq]
  exact hind_sq.integrable_mul h1 h2

/-- **Expectation of the jump-mixed-fBM stock price**:
`E[S(t)] = s₀ * exp (g t + (1 / 2) σ² t^{2 H} + (1 / 2) ε² t + (E[J_0] - 1) lam t)`. -/
theorem integral_jumpMixedFBMStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W_H t) (W t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    ∫ ω, jumpMixedFBMStock s₀ g σ ε W_H W N J t ω ∂P =
      s₀ * Real.exp (g t + (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) + (1 / 2) * ε ^ 2 * (t : ℝ) +
        ((∫ ω, J 0 ω ∂P) - 1) * (lam : ℝ) * (t : ℝ)) := by
  have hind_SJ := indepFun_geomMixedFBM_jumpMultiplier s₀ g σ ε hind_split
  have hm1 : AEStronglyMeasurable (geomMixedFBM s₀ g σ ε W_H W t) P :=
    (aemeasurable_geomMixedFBM s₀ g σ ε hWH hW t).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (jumpMultiplier N J t) P :=
    (aemeasurable_jumpMultiplier (hN.hasLaw_eval t).aemeasurable
      fun i ↦ (hJ_id i).aemeasurable_fst).aestronglyMeasurable
  simp_rw [jumpMixedFBMStock_apply]
  rw [hind_SJ.integral_fun_mul_eq_mul_integral hm1 hm2,
    integral_geomMixedFBM hH s₀ g σ ε hWH hW hind_BM,
    integral_jumpMultiplier (hN.hasLaw_eval t) hJ_ind hJ_id hJ_int hind_NJ,
    mul_assoc, ← Real.exp_add]

/-- Process-level independence corollary of `integral_jumpMixedFBMStock`. -/
theorem integral_jumpMixedFBMStock_of_indepFun_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (fun ω u ↦ W_H u ω) (fun ω u ↦ W u ω) P)
    (hind_NJ : IndepFun (fun ω u ↦ N u ω) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (fun u ↦ W_H u ω, fun u ↦ W u ω))
      (fun ω ↦ (fun u ↦ N u ω, fun i ↦ J i ω)) P) :
    ∫ ω, jumpMixedFBMStock s₀ g σ ε W_H W N J t ω ∂P =
      s₀ * Real.exp (g t + (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) + (1 / 2) * ε ^ 2 * (t : ℝ) +
        ((∫ ω, J 0 ω ∂P) - 1) * (lam : ℝ) * (t : ℝ)) :=
  integral_jumpMixedFBMStock hH s₀ g σ ε hWH hW hN hJ_ind hJ_id hJ_int
    (hind_BM.comp (measurable_pi_apply t) (measurable_pi_apply t))
    (hind_NJ.comp (measurable_pi_apply t) measurable_id)
    (hind_split.comp
      ((measurable_pi_apply t).prodMap (measurable_pi_apply t))
      ((measurable_pi_apply t).prodMap measurable_id))

/-- The **risk-neutral drift** `g t` under jump-mixed-fBM:
`r t - (1 / 2) σ² t^{2 H} - (1 / 2) ε² t - lam t (E_J - 1)`. -/
def riskNeutralDrift (r σ ε H lam E_J : ℝ) (t : ℝ≥0) : ℝ :=
  r * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) - (1 / 2) * ε ^ 2 * (t : ℝ) -
    lam * (t : ℝ) * (E_J - 1)

/-- Defining equation for `riskNeutralDrift`. -/
theorem riskNeutralDrift_def (r σ ε H lam E_J : ℝ) (t : ℝ≥0) :
    riskNeutralDrift r σ ε H lam E_J t =
      r * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) - (1 / 2) * ε ^ 2 * (t : ℝ) -
        lam * (t : ℝ) * (E_J - 1) :=
  riskNeutralDrift.eq_def r σ ε H lam E_J t

/-- Evaluation formula for `riskNeutralDrift`. -/
@[simp, grind =]
theorem riskNeutralDrift_apply (r σ ε H lam E_J : ℝ) (t : ℝ≥0) :
    riskNeutralDrift r σ ε H lam E_J t =
      r * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) - (1 / 2) * ε ^ 2 * (t : ℝ) -
        lam * (t : ℝ) * (E_J - 1) :=
  riskNeutralDrift.eq_def r σ ε H lam E_J t

/-- **No-arbitrage / risk-neutrality characterization**:
`e^{-r t} E[S(t)] = s₀` holds if and only if
`g t = riskNeutralDrift r σ ε H lam (E[J_0]) t`. -/
theorem riskNeutralDrift_iff_noArbitrage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H r : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W_H t) (W t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    Real.exp (-r * (t : ℝ)) * ∫ ω, jumpMixedFBMStock s₀ g σ ε W_H W N J t ω ∂P = s₀ ↔
      g t = riskNeutralDrift r σ ε H (lam : ℝ) (∫ ω, J 0 ω ∂P) t := by
  rw [integral_jumpMixedFBMStock hH s₀ g σ ε hWH hW hN hJ_ind hJ_id hJ_int
      hind_BM hind_NJ hind_split,
    mul_left_comm, ← Real.exp_add, mul_right_eq_self₀, or_iff_left hs₀.ne', Real.exp_eq_one_iff,
    riskNeutralDrift_apply]
  constructor <;> intro h <;> linarith

/-- Under `riskNeutralDrift`, the discounted expected stock price equals the initial price `s₀`. -/
theorem integral_jumpMixedFBMStock_riskNeutralDrift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H r : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W_H t) (W t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    let g : ℝ≥0 → ℝ := riskNeutralDrift r σ ε H (lam : ℝ) (∫ ω, J 0 ω ∂P)
    Real.exp (-r * (t : ℝ)) * ∫ ω, jumpMixedFBMStock s₀ g σ ε W_H W N J t ω ∂P = s₀ :=
  (riskNeutralDrift_iff_noArbitrage hH hs₀ _ σ ε hWH hW hN hJ_ind hJ_id hJ_int
    hind_BM hind_NJ hind_split).mpr rfl

/-- The **European call option price** as the discounted risk-neutral expectation
`e^{-r t} E[(S(t) - K)_+]`. -/
def jumpEuropeanCallPrice {Ω : Type*} [MeasurableSpace Ω] (r K : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (t : ℝ≥0) : ℝ :=
  Real.exp (-r * (t : ℝ)) * ∫ ω, max (S t ω - K) 0 ∂P

/-- Defining equation for `jumpEuropeanCallPrice`. -/
theorem jumpEuropeanCallPrice_def {Ω : Type*} [MeasurableSpace Ω] (r K : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) :
    jumpEuropeanCallPrice r K S P t =
      Real.exp (-r * (t : ℝ)) * ∫ ω, max (S t ω - K) 0 ∂P :=
  jumpEuropeanCallPrice.eq_def r K S P t

/-- Evaluation formula for `jumpEuropeanCallPrice`. -/
@[simp, grind =]
theorem jumpEuropeanCallPrice_apply {Ω : Type*} [MeasurableSpace Ω] (r K : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) :
    jumpEuropeanCallPrice r K S P t =
      Real.exp (-r * (t : ℝ)) * ∫ ω, max (S t ω - K) 0 ∂P :=
  jumpEuropeanCallPrice.eq_def r K S P t

/-- `jumpEuropeanCallPrice` is always nonnegative. -/
theorem jumpEuropeanCallPrice_nonneg {Ω : Type*} [MeasurableSpace Ω] (r K : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) :
    0 ≤ jumpEuropeanCallPrice r K S P t := by
  rw [jumpEuropeanCallPrice_apply]
  exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ le_max_right _ _)

/-- **Product-Gaussian representation of the jump-mixed-fBM European call price**: integrating over
the independent Gaussian mixed-fBM log-exponent and the jump multiplier law yields the exact
double integral over `(gaussianReal (g t) (σ² t^{2 H} + ε² t)).prod (P.map (jumpMultiplier N J t))`.
-/
theorem jumpEuropeanCallPrice_eq_prod_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H r K : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : AEMeasurable (N t) P) (hJ : ∀ i, AEMeasurable (J i) P)
    (hind_BM : IndepFun (W_H t) (W t) P)
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    jumpEuropeanCallPrice r K (jumpMixedFBMStock s₀ g σ ε W_H W N J) P t =
      Real.exp (-r * (t : ℝ)) *
        ∫ p : ℝ × ℝ, max (s₀ * Real.exp p.1 * p.2 - K) 0
          ∂((gaussianReal (g t) ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)).prod
            (P.map (jumpMultiplier N J t))) := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ g t + σ * W_H t ω + ε * W t ω
  let Y : Ω → ℝ := jumpMultiplier N J t
  have hX_law : HasLaw X
      (gaussianReal (g t) ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)) P :=
    hasLaw_mixedFBM_linear hH g σ ε hWH hW hind_BM
  have hY_meas : AEMeasurable Y P := aemeasurable_jumpMultiplier hN hJ
  have hY_law : HasLaw Y (P.map Y) P := ⟨hY_meas, rfl⟩
  have hXY_ind : IndepFun X Y P := by
    have hφ : Measurable fun p : ℝ × ℝ ↦ g t + σ * p.1 + ε * p.2 := by fun_prop
    have hψ : Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∏ i ∈ Finset.range p.1, p.2 i :=
      measurable_prefixProd
    exact (hind_split.comp hφ hψ).congr (ae_of_all _ fun _ ↦ rfl)
      (ae_of_all _ fun ω ↦ (jumpMultiplier_apply N J t ω).symm)
  have hprod_law := hXY_ind.hasLaw_prod hX_law hY_law
  have hF_eq : (fun ω ↦ max (jumpMixedFBMStock s₀ g σ ε W_H W N J t ω - K) 0) =
      (fun p : ℝ × ℝ ↦ max (s₀ * Real.exp p.1 * p.2 - K) 0) ∘ fun ω ↦ (X ω, Y ω) := by
    ext ω
    simp [jumpMixedFBMStock_apply, geomMixedFBM_apply, X, Y]
  rw [jumpEuropeanCallPrice_apply, hF_eq, hprod_law.integral_comp (by fun_prop)]

/-- **Conditioning representation of the jump-mixed-fBM call price**: under `riskNeutralDrift`,
the European call option price equals `exp (-lam (E[J_0] - 1) t)` times the average of the
Yu–Yan call price at spot `s₀ * J(t)` and shifted rate `r - lam (E[J_0] - 1)` against the law
of `J(t)`. -/
theorem jumpEuropeanCallPrice_eq_integral_yuYanCallPrice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H r s₀ K σ ε : ℝ} (hH : 0 < H) (hs₀ : 0 < s₀) (hK : 0 < K)
    {t : ℝ≥0} (ht : 0 < t) (hσε : (σ, ε) ≠ (0, 0))
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (hind_BM : IndepFun (W_H t) (W t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W_H t ω, W t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    let E_J : ℝ := ∫ ω, J 0 ω ∂P
    let r' : ℝ := r - (lam : ℝ) * (E_J - 1)
    let g : ℝ≥0 → ℝ := riskNeutralDrift r σ ε H (lam : ℝ) E_J
    jumpEuropeanCallPrice r K (jumpMixedFBMStock s₀ g σ ε W_H W N J) P t =
      Real.exp (-(lam : ℝ) * (E_J - 1) * (t : ℝ)) *
        ∫ j, yuYanCallPrice (s₀ * j) K r' σ ε H t ∂P.map (jumpMultiplier N J t) := by
  intro E_J r' g
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hJ_meas : AEMeasurable (jumpMultiplier N J t) P :=
    aemeasurable_jumpMultiplier (hN.hasLaw_eval t).aemeasurable fun i ↦ (hJ_id i).aemeasurable_fst
  have hmap_prob : IsProbabilityMeasure (P.map (jumpMultiplier N J t)) := inferInstance
  set v : ℝ := σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)
  have hv_pos : 0 < v := mixed_eff_var_pos ht hσε
  set σeff : ℝ := √v
  have hσeff_pos : 0 < σeff := Real.sqrt_pos.mpr hv_pos
  have hσeff_sq : σeff ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hint_S : Integrable (jumpMixedFBMStock s₀ g σ ε W_H W N J t) P :=
    integrable_jumpMixedFBMStock hH s₀ g σ ε hWH hW hN hJ_ind hJ_id hJ_int
      hind_BM hind_NJ hind_split
  have hint_pay : Integrable (fun ω ↦ max (jumpMixedFBMStock s₀ g σ ε W_H W N J t ω - K) 0) P :=
    (hint_S.sub (integrable_const K)).pos_part
  rw [jumpEuropeanCallPrice_eq_prod_gaussian hH s₀ g σ ε hWH hW
    (hN.hasLaw_eval t).aemeasurable (fun i ↦ (hJ_id i).aemeasurable_fst) hind_BM hind_split]
  let X : Ω → ℝ := fun ω ↦ g t + σ * W_H t ω + ε * W t ω
  let Y : Ω → ℝ := jumpMultiplier N J t
  have hX_law : HasLaw X (gaussianReal (g t) v.toNNReal) P :=
    hasLaw_mixedFBM_linear hH g σ ε hWH hW hind_BM
  have hXY_ind : IndepFun X Y P := by
    have hφ : Measurable fun p : ℝ × ℝ ↦ g t + σ * p.1 + ε * p.2 := by fun_prop
    have hψ : Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∏ i ∈ Finset.range p.1, p.2 i :=
      measurable_prefixProd
    exact (hind_split.comp hφ hψ).congr (ae_of_all _ fun _ ↦ rfl)
      (ae_of_all _ fun ω ↦ (jumpMultiplier_apply N J t ω).symm)
  have hprod_law := hXY_ind.hasLaw_prod hX_law ⟨hJ_meas, rfl⟩
  have hF_int :
      Integrable (fun p : ℝ × ℝ ↦ max (s₀ * Real.exp p.1 * p.2 - K) 0)
        ((gaussianReal (g t) v.toNNReal).prod (P.map Y)) := by
    rw [← hprod_law.map_eq, integrable_map_measure (by fun_prop) hprod_law.aemeasurable]
    refine hint_pay.congr (ae_of_all _ fun ω ↦ ?_)
    simp [jumpMixedFBMStock_apply, geomMixedFBM_apply, X]
  rw [integral_prod_symm _ hF_int, ← integral_const_mul]
  conv_rhs => rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hae_j : ∀ᵐ j ∂P.map Y, 0 < j :=
    (ae_map_iff hJ_meas measurableSet_Ioi).mpr (ae_jumpMultiplier_pos N hJ_pos t)
  filter_upwards [hae_j] with j hj
  have hmap_gauss :
      (gaussianReal 0 1).map (fun z : ℝ ↦ g t + σeff * z) = gaussianReal (g t) v.toNNReal := by
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1
    apply NNReal.coe_injective
    simp [hσeff_sq, Real.coe_toNNReal _ hv_pos.le]
  have hinner :
      ∫ x, max (s₀ * Real.exp x * j - K) 0 ∂gaussianReal (g t) v.toNNReal =
        ∫ z, (TauCeti.BlackScholes.terminalSpot (s₀ * j) (r' * (t : ℝ)) σeff 1 z - K)⁺
          ∂gaussianReal 0 1 := by
    rw [← hmap_gauss, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [TauCeti.BlackScholes.terminalSpot_def, Real.sqrt_one, mul_one, mul_one, posPart_def]
    congr 2
    have hg_eq : g t = r' * (t : ℝ) - σeff ^ 2 / 2 := by
      dsimp only [g, r', E_J]
      rw [riskNeutralDrift_apply, hσeff_sq]
      dsimp only [v]
      ring
    rw [hg_eq]
    ring
  have hRN := TauCeti.BlackScholes.riskNeutralPrice_call (mul_pos hs₀ hj) hσeff_pos hK zero_lt_one
    (r := r' * (t : ℝ))
  rw [TauCeti.BlackScholes.riskNeutralPrice_def, neg_mul, mul_one, ← neg_mul] at hRN
  have hYY :
      TauCeti.BlackScholes.callPrice (s₀ * j) (r' * (t : ℝ)) σeff K 1 =
        yuYanCallPrice (s₀ * j) K r' σ ε H t := by
    rw [TauCeti.BlackScholes.callPrice_def, yuYanCallPrice_def, neg_mul, mul_one, ← neg_mul]
    have hd1 : TauCeti.BlackScholes.dPlus (s₀ * j) (r' * (t : ℝ)) σeff K 1 =
        yuYanD1 (s₀ * j) K r' σ ε H t := by
      rw [TauCeti.BlackScholes.dPlus_def, yuYanD1_def, Real.sqrt_one, mul_one, mul_one, hσeff_sq]
      dsimp only [v, σeff]
      ring
    have hd2 : TauCeti.BlackScholes.dMinus (s₀ * j) (r' * (t : ℝ)) σeff K 1 =
        yuYanD2 (s₀ * j) K r' σ ε H t := by
      rw [TauCeti.BlackScholes.dMinus_eq, yuYanD2_def, Real.sqrt_one, mul_one, mul_one, hσeff_sq]
      dsimp only [v, σeff]
      ring
    rw [hd1, hd2]
  have hI :
      ∫ x, max (s₀ * Real.exp x * j - K) 0 ∂gaussianReal (g t) v.toNNReal =
        Real.exp (r' * (t : ℝ)) * yuYanCallPrice (s₀ * j) K r' σ ε H t := by
    rw [hinner, ← hYY, ← hRN, ← mul_assoc, ← Real.exp_add,
      show r' * (t : ℝ) + -r' * (t : ℝ) = 0 by ring, Real.exp_zero, one_mul]
  rw [hI, ← mul_assoc, ← Real.exp_add]
  congr 1
  dsimp only [r']
  congr 1
  ring

end PoissonAndJumpMultiplier

/-! ### SDE stock and log-return models (Section 3b / Section 4 parametrization) -/

section SDEModels

/-- The **SDE geometric mixed fractional Brownian motion** (Section 3b/4 parametrization, where
`σ` scales standard Brownian motion `W` and `ε` scales fractional Brownian motion `W_H`):
`s₀ * exp (μ t - (1 / 2) σ² t - (1 / 2) ε² t^{2 H} + σ W t + ε W_H t)`. -/
def sdeGeomMixedFBM {Ω : Type*} (s₀ μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  s₀ * Real.exp (μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) -
    (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) + σ * W t ω + ε * W_H t ω)

/-- Defining equation for `sdeGeomMixedFBM`. -/
theorem sdeGeomMixedFBM_def {Ω : Type*} (s₀ μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω =
      s₀ * Real.exp (μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) -
        (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) + σ * W t ω + ε * W_H t ω) :=
  sdeGeomMixedFBM.eq_def s₀ μ σ ε H W W_H t ω

/-- Pointwise evaluation formula for `sdeGeomMixedFBM`. -/
@[simp, grind =]
theorem sdeGeomMixedFBM_apply {Ω : Type*} (s₀ μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω =
      s₀ * Real.exp (μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) -
        (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) + σ * W t ω + ε * W_H t ω) :=
  sdeGeomMixedFBM.eq_def s₀ μ σ ε H W W_H t ω

/-- The **log-return of the mixed-fBM SDE** (without jumps):
`μ t - (1 / 2) σ² t - (1 / 2) ε² t^{2 H} + σ W t + ε W_H t`. -/
def logReturnMixedFBM {Ω : Type*} (μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) +
    σ * W t ω + ε * W_H t ω

/-- Defining equation for `logReturnMixedFBM`. -/
theorem logReturnMixedFBM_def {Ω : Type*} (μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    logReturnMixedFBM μ σ ε H W W_H t ω =
      μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) +
        σ * W t ω + ε * W_H t ω :=
  logReturnMixedFBM.eq_def μ σ ε H W W_H t ω

/-- Pointwise evaluation formula for `logReturnMixedFBM`. -/
@[simp, grind =]
theorem logReturnMixedFBM_apply {Ω : Type*} (μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    logReturnMixedFBM μ σ ε H W W_H t ω =
      μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) +
        σ * W t ω + ε * W_H t ω :=
  logReturnMixedFBM.eq_def μ σ ε H W W_H t ω

/-- The **jump-mixed-fBM SDE stock price** (Section 3b/4 parametrization):
`sdeJumpStock s₀ μ σ ε H W W_H N J t ω =`
`sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω * jumpMultiplier N J t ω`. -/
def sdeJumpStock {Ω : Type*} (s₀ μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω * jumpMultiplier N J t ω

/-- Defining equation for `sdeJumpStock`. -/
theorem sdeJumpStock_def {Ω : Type*} (s₀ μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sdeJumpStock s₀ μ σ ε H W W_H N J t ω =
      sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω * jumpMultiplier N J t ω :=
  sdeJumpStock.eq_def s₀ μ σ ε H W W_H N J t ω

/-- Pointwise evaluation formula for `sdeJumpStock`. -/
@[simp, grind =]
theorem sdeJumpStock_apply {Ω : Type*} (s₀ μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sdeJumpStock s₀ μ σ ε H W W_H N J t ω =
      sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω * jumpMultiplier N J t ω :=
  sdeJumpStock.eq_def s₀ μ σ ε H W W_H N J t ω

/-- Equivalence between `sdeGeomMixedFBM` and `geomMixedFBM`. -/
theorem sdeGeomMixedFBM_eq_geomMixedFBM {Ω : Type*} (s₀ μ σ ε H : ℝ)
    (W W_H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω =
      geomMixedFBM s₀
        (fun u ↦ μ * (u : ℝ) - (1 / 2) * σ ^ 2 * (u : ℝ) - (1 / 2) * ε ^ 2 * (u : ℝ) ^ (2 * H))
        ε σ W_H W t ω := by
  simp only [sdeGeomMixedFBM_apply, geomMixedFBM_apply]
  ring_nf

/-- Exponential representation `sdeGeomMixedFBM = s₀ * exp (logReturnMixedFBM)`. -/
theorem sdeGeomMixedFBM_eq_mul_exp {Ω : Type*} (s₀ μ σ ε H : ℝ)
    (W W_H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω =
      s₀ * Real.exp (logReturnMixedFBM μ σ ε H W W_H t ω) := by
  simp [sdeGeomMixedFBM_apply, logReturnMixedFBM_apply]

/-- `sdeGeomMixedFBM` is strictly positive everywhere when `0 < s₀`. -/
theorem sdeGeomMixedFBM_pos {Ω : Type*} {s₀ : ℝ} (hs₀ : 0 < s₀) (μ σ ε H : ℝ)
    (W W_H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω := by
  rw [sdeGeomMixedFBM_apply]
  exact mul_pos hs₀ (Real.exp_pos _)

/-- `sdeJumpStock` is almost surely positive when `0 < s₀` and each jump `J i` is almost surely
positive. -/
theorem ae_sdeJumpStock_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s₀ : ℝ} (hs₀ : 0 < s₀) (μ σ ε H : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) {J : ℕ → Ω → ℝ} (hJ : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 < sdeJumpStock s₀ μ σ ε H W W_H N J t ω := by
  filter_upwards [ae_jumpMultiplier_pos N hJ t] with ω hω
  rw [sdeJumpStock_apply]
  exact mul_pos (sdeGeomMixedFBM_pos hs₀ μ σ ε H W W_H t ω) hω

/-- Almost-everywhere measurability of `logReturnMixedFBM`. -/
theorem aemeasurable_logReturnMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P) (t : ℝ≥0) :
    AEMeasurable (logReturnMixedFBM μ σ ε H W W_H t) P := by
  have heq : logReturnMixedFBM μ σ ε H W W_H t =
      fun ω ↦ μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) -
        (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) + σ * W t ω + ε * W_H t ω :=
    funext fun ω ↦ logReturnMixedFBM_apply μ σ ε H W W_H t ω
  rw [heq]
  exact (((hW.aemeasurable t).const_mul σ).const_add _).add ((hWH.aemeasurable t).const_mul ε)

/-- Almost-everywhere measurability of `sdeGeomMixedFBM`. -/
theorem aemeasurable_sdeGeomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (s₀ μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P) (t : ℝ≥0) :
    AEMeasurable (sdeGeomMixedFBM s₀ μ σ ε H W W_H t) P := by
  have heq : sdeGeomMixedFBM s₀ μ σ ε H W W_H t =
      fun ω ↦ s₀ * Real.exp (logReturnMixedFBM μ σ ε H W W_H t ω) :=
    funext fun ω ↦ sdeGeomMixedFBM_eq_mul_exp s₀ μ σ ε H W W_H t ω
  rw [heq]
  exact (aemeasurable_logReturnMixedFBM μ σ ε hW hWH t).exp.const_mul s₀

/-- Almost-everywhere measurability of `sdeJumpStock`. -/
theorem aemeasurable_sdeJumpStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (s₀ μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : AEMeasurable (N t) P) (hJ : ∀ i, AEMeasurable (J i) P) :
    AEMeasurable (sdeJumpStock s₀ μ σ ε H W W_H N J t) P := by
  have heq : sdeJumpStock s₀ μ σ ε H W W_H N J t =
      fun ω ↦ sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω * jumpMultiplier N J t ω :=
    funext fun ω ↦ sdeJumpStock_apply s₀ μ σ ε H W W_H N J t ω
  rw [heq]
  exact (aemeasurable_sdeGeomMixedFBM s₀ μ σ ε hW hWH t).mul (aemeasurable_jumpMultiplier hN hJ)

/-- **Gaussian law of `logReturnMixedFBM`**:
`logReturnMixedFBM μ σ ε H W W_H t ∼`
`N(μ t - (1 / 2) σ² t - (1 / 2) ε² t^{2 H}, σ² t + ε² t^{2 H})`. -/
theorem hasLaw_logReturnMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {t : ℝ≥0} (hindep : IndepFun (W t) (W_H t) P) :
    HasLaw (logReturnMixedFBM μ σ ε H W W_H t)
      (gaussianReal
        (μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H))
        ((σ ^ 2 * (t : ℝ) + ε ^ 2 * (t : ℝ) ^ (2 * H)).toNNReal)) P := by
  let g : ℝ≥0 → ℝ := fun u ↦
    μ * (u : ℝ) - (1 / 2) * σ ^ 2 * (u : ℝ) - (1 / 2) * ε ^ 2 * (u : ℝ) ^ (2 * H)
  have hlin := hasLaw_mixedFBM_linear hH g ε σ hWH hW hindep.symm
  have hvar :
      (ε ^ 2 * (t : ℝ) ^ (2 * H) + σ ^ 2 * (t : ℝ)).toNNReal =
        (σ ^ 2 * (t : ℝ) + ε ^ 2 * (t : ℝ) ^ (2 * H)).toNNReal := by
    rw [add_comm]
  rw [hvar] at hlin
  refine hlin.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [g, logReturnMixedFBM_apply]
  ring

/-- **Log-normal law of `sdeGeomMixedFBM`** when `0 < s₀`. -/
theorem hasLaw_sdeGeomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {t : ℝ≥0} (hindep : IndepFun (W t) (W_H t) P) :
    HasLaw (sdeGeomMixedFBM s₀ μ σ ε H W W_H t)
      (logNormalMeasure
        (Real.log s₀ +
          (μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H)))
        ((σ ^ 2 * (t : ℝ) + ε ^ 2 * (t : ℝ) ^ (2 * H)).toNNReal)) P := by
  have hlin := gaussianReal_const_add (hasLaw_logReturnMixedFBM hH μ σ ε hW hWH hindep)
    (Real.log s₀)
  have hexp :
      HasLaw (fun ω ↦ Real.exp (Real.log s₀ + logReturnMixedFBM μ σ ε H W W_H t ω))
        (logNormalMeasure
          (Real.log s₀ +
            (μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) - (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H)))
          ((σ ^ 2 * (t : ℝ) + ε ^ 2 * (t : ℝ) ^ (2 * H)).toNNReal)) P := by
    rw [logNormalMeasure_map_exp, add_comm (Real.log s₀) _]
    exact (hasLaw_map measurable_exp.aemeasurable).fun_comp hlin
  refine hexp.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [sdeGeomMixedFBM_eq_mul_exp]
  conv_rhs => rw [Real.exp_add, Real.exp_log hs₀]

private lemma sdeGeomMixedFBM_eq_geomMixedFBM_fun {Ω : Type*} (s₀ μ σ ε H : ℝ)
    (W W_H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    sdeGeomMixedFBM s₀ μ σ ε H W W_H t =
      geomMixedFBM s₀
        (fun u ↦ μ * (u : ℝ) - (1 / 2) * σ ^ 2 * (u : ℝ) - (1 / 2) * ε ^ 2 * (u : ℝ) ^ (2 * H))
        ε σ W_H W t :=
  funext fun ω ↦ sdeGeomMixedFBM_eq_geomMixedFBM s₀ μ σ ε H W W_H t ω

/-- `sdeGeomMixedFBM` belongs to `L^p(P)` for every finite `p ≠ ∞`. -/
theorem memLp_sdeGeomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {t : ℝ≥0} (hindep : IndepFun (W t) (W_H t) P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (sdeGeomMixedFBM s₀ μ σ ε H W W_H t) p P := by
  rw [sdeGeomMixedFBM_eq_geomMixedFBM_fun]
  exact memLp_geomMixedFBM hH s₀ _ ε σ hWH hW hindep.symm hp

/-- `sdeGeomMixedFBM` is integrable under `P`. -/
theorem integrable_sdeGeomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {t : ℝ≥0} (hindep : IndepFun (W t) (W_H t) P) :
    Integrable (sdeGeomMixedFBM s₀ μ σ ε H W W_H t) P := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  exact (memLp_sdeGeomMixedFBM hH s₀ μ σ ε hW hWH hindep ENNReal.one_ne_top).integrable le_rfl

/-- **Expectation of `sdeGeomMixedFBM`**: `E[S̃(t)] = s₀ * exp (μ t)`. -/
theorem integral_sdeGeomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {t : ℝ≥0} (hindep : IndepFun (W t) (W_H t) P) :
    ∫ ω, sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω ∂P = s₀ * Real.exp (μ * (t : ℝ)) := by
  rw [sdeGeomMixedFBM_eq_geomMixedFBM_fun, integral_geomMixedFBM hH s₀ _ ε σ hWH hW hindep.symm]
  congr 2
  ring

/-- **Second raw moment of `sdeGeomMixedFBM`**:
`E[S̃(t)^2] = s₀² * exp (2 μ t + σ² t + ε² t^{2 H})`. -/
theorem integral_sq_sdeGeomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ μ σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {t : ℝ≥0} (hindep : IndepFun (W t) (W_H t) P) :
    ∫ ω, (sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω) ^ 2 ∂P =
      s₀ ^ 2 * Real.exp (2 * μ * (t : ℝ) + σ ^ 2 * (t : ℝ) + ε ^ 2 * (t : ℝ) ^ (2 * H)) := by
  rw [sdeGeomMixedFBM_eq_geomMixedFBM_fun,
    integral_sq_geomMixedFBM hH s₀ _ ε σ hWH hW hindep.symm]
  congr 2
  ring

private lemma sdeJumpStock_eq_jumpMixedFBMStock {Ω : Type*} (s₀ μ σ ε H : ℝ)
    (W W_H : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (t : ℝ≥0) :
    sdeJumpStock s₀ μ σ ε H W W_H N J t =
      jumpMixedFBMStock s₀
        (fun u ↦ μ * (u : ℝ) - (1 / 2) * σ ^ 2 * (u : ℝ) - (1 / 2) * ε ^ 2 * (u : ℝ) ^ (2 * H))
        ε σ W_H W N J t := by
  ext ω
  simp only [sdeJumpStock_apply, jumpMixedFBMStock_apply, sdeGeomMixedFBM_eq_geomMixedFBM]

/-- Integrability of `sdeJumpStock`. -/
theorem integrable_sdeJumpStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ μ σ ε : ℝ)
    {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W t) (W_H t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W t ω, W_H t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    Integrable (sdeJumpStock s₀ μ σ ε H W W_H N J t) P := by
  rw [sdeJumpStock_eq_jumpMixedFBMStock]
  exact integrable_jumpMixedFBMStock hH s₀ _ ε σ hWH hW hN hJ_ind hJ_id hJ_int
    hind_BM.symm hind_NJ (hind_split.comp measurable_swap measurable_id)

/-- `sdeJumpStock` belongs to `L^2(P)` when `J 0 ∈ L^2(P)`. -/
theorem memLp_two_sdeJumpStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ μ σ ε : ℝ)
    {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_mem : MemLp (J 0) 2 P)
    (hind_BM : IndepFun (W t) (W_H t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W t ω, W_H t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    MemLp (sdeJumpStock s₀ μ σ ε H W W_H N J t) 2 P := by
  rw [sdeJumpStock_eq_jumpMixedFBMStock]
  exact memLp_two_jumpMixedFBMStock hH s₀ _ ε σ hWH hW hN hJ_ind hJ_id hJ_mem
    hind_BM.symm hind_NJ (hind_split.comp measurable_swap measurable_id)

/-- **Expectation of `sdeJumpStock`**:
`E[S(t)] = s₀ * exp (μ t + (E[J_0] - 1) * lam * t)`. -/
theorem integral_sdeJumpStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ μ σ ε : ℝ)
    {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {t : ℝ≥0}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P) (hJ_id : ∀ i, IdentDistrib (J i) (J 0) P P)
    (hJ_int : Integrable (J 0) P)
    (hind_BM : IndepFun (W t) (W_H t) P)
    (hind_NJ : IndepFun (N t) (fun ω i ↦ J i ω) P)
    (hind_split : IndepFun (fun ω ↦ (W t ω, W_H t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    ∫ ω, sdeJumpStock s₀ μ σ ε H W W_H N J t ω ∂P =
      s₀ * Real.exp (μ * (t : ℝ) + ((∫ ω, J 0 ω ∂P) - 1) * (lam : ℝ) * (t : ℝ)) := by
  rw [sdeJumpStock_eq_jumpMixedFBMStock,
    integral_jumpMixedFBMStock hH s₀ _ ε σ hWH hW hN hJ_ind hJ_id hJ_int
      hind_BM.symm hind_NJ (hind_split.comp measurable_swap measurable_id)]
  congr 2
  ring

/-- **Atomlessness of `sdeGeomMixedFBM`**: when `0 < s₀`, `0 < t`, `(σ, ε) ≠ (0, 0)`, and `0 < H`,
the marginal law of `sdeGeomMixedFBM s₀ μ σ ε H W W_H t` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_map_sdeGeomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (μ σ ε : ℝ)
    {t : ℝ≥0} (ht : 0 < t) (hσε : (σ, ε) ≠ (0, 0))
    {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    (hindep : IndepFun (W t) (W_H t) P) :
    NullSingletonClass (P.map (sdeGeomMixedFBM s₀ μ σ ε H W W_H t)) := by
  have hlaw := hasLaw_sdeGeomMixedFBM hH hs₀ μ σ ε hW hWH hindep
  rw [hlaw.map_eq]
  have hv_pos : 0 < σ ^ 2 * (t : ℝ) + ε ^ 2 * (t : ℝ) ^ (2 * H) := by
    have h1 := mixed_eff_var_pos (H := H) ht
      fun h ↦ hσε (Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    linarith
  have hv_ne : (σ ^ 2 * (t : ℝ) + ε ^ 2 * (t : ℝ) ^ (2 * H)).toNNReal ≠ 0 := by
    simpa only [ne_eq, Real.toNNReal_eq_zero, not_le] using hv_pos
  rw [logNormalMeasure_eq_withDensity _ hv_ne]
  refine ⟨fun x ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

private lemma nullSingletonClass_map_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hX_null : NullSingletonClass (P.map X)) (hY_ne : ∀ᵐ ω ∂P, Y ω ≠ 0)
    (hindep : IndepFun X Y P) :
    NullSingletonClass (P.map fun ω ↦ X ω * Y ω) := by
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hindep.map_prod_eq_prod_map_map hX_meas hY_meas
  refine ⟨fun z ↦ ?_⟩
  have hcomp : (fun ω ↦ X ω * Y ω) = (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable
      (hX_meas.prodMk hY_meas),
    hprod, Measure.map_apply measurable_mul (measurableSet_singleton z)]
  have hset : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' {z}) :=
    measurable_mul (measurableSet_singleton z)
  rw [Measure.prod_apply_symm hset]
  have hae_y : ∀ᵐ y ∂P.map Y, y ≠ 0 :=
    (ae_map_iff hY_meas (measurableSet_singleton (0 : ℝ)).compl).mpr hY_ne
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hset).aemeasurable).mpr ?_
  filter_upwards [hae_y] with y hy
  have hsec : (Prod.mk · y) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' {z}) = {z / y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (eq_div_iff hy).symm
  rw [hsec]
  exact @measure_singleton ℝ _ (P.map X) hX_null (z / y)

/-- **Atomlessness of `sdeJumpStock`**: when `0 < s₀`, `0 < t`, `(σ, ε) ≠ (0, 0)`, `0 < H`, and
each jump `J i` is almost surely positive, the marginal law of `sdeJumpStock` has no atoms
(`NullSingletonClass`). -/
theorem nullSingletonClass_map_sdeJumpStock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (μ σ ε : ℝ)
    {t : ℝ≥0} (ht : 0 < t) (hσε : (σ, ε) ≠ (0, 0))
    {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : AEMeasurable (N t) P) (hJ_meas : ∀ i, AEMeasurable (J i) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (hind_BM : IndepFun (W t) (W_H t) P)
    (hind_split : IndepFun (fun ω ↦ (W t ω, W_H t ω)) (fun ω ↦ (N t ω, fun i ↦ J i ω)) P) :
    NullSingletonClass (P.map (sdeJumpStock s₀ μ σ ε H W W_H N J t)) := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hX_meas : AEMeasurable (sdeGeomMixedFBM s₀ μ σ ε H W W_H t) P :=
    aemeasurable_sdeGeomMixedFBM s₀ μ σ ε hW hWH t
  have hY_meas : AEMeasurable (jumpMultiplier N J t) P :=
    aemeasurable_jumpMultiplier hN hJ_meas
  have hX_null : NullSingletonClass (P.map (sdeGeomMixedFBM s₀ μ σ ε H W W_H t)) :=
    nullSingletonClass_map_sdeGeomMixedFBM hH hs₀ μ σ ε ht hσε hW hWH hind_BM
  have hY_ne : ∀ᵐ ω ∂P, jumpMultiplier N J t ω ≠ 0 :=
    (ae_jumpMultiplier_pos N hJ_pos t).mono fun _ h ↦ h.ne'
  have hXY_ind : IndepFun (sdeGeomMixedFBM s₀ μ σ ε H W W_H t) (jumpMultiplier N J t) P := by
    have hφ : Measurable fun p : ℝ × ℝ ↦
        s₀ * Real.exp (μ * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) -
          (1 / 2) * ε ^ 2 * (t : ℝ) ^ (2 * H) + σ * p.1 + ε * p.2) := by fun_prop
    have hψ : Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∏ i ∈ Finset.range p.1, p.2 i :=
      measurable_prefixProd
    exact (hind_split.comp hφ hψ).congr
      (ae_of_all _ fun ω ↦ (sdeGeomMixedFBM_apply s₀ μ σ ε H W W_H t ω).symm)
      (ae_of_all _ fun ω ↦ (jumpMultiplier_apply N J t ω).symm)
  have heq : sdeJumpStock s₀ μ σ ε H W W_H N J t =
      fun ω ↦ sdeGeomMixedFBM s₀ μ σ ε H W W_H t ω * jumpMultiplier N J t ω :=
    funext fun ω ↦ sdeJumpStock_apply s₀ μ σ ε H W W_H N J t ω
  rw [heq]
  exact nullSingletonClass_map_mul_of_indepFun hX_meas hY_meas hX_null hY_ne hXY_ind

end SDEModels

end Papers.arxiv_2406_16373
