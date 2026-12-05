module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Edward D. Weinberger,
"Towards a Theory of Pragmatic Information", arXiv:2403.12324 (v8),
https://arxiv.org/abs/2403.12324. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_12324/README.md.
-/

public import Papers.arxiv_2403_12324.OneArmedBandit
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.StrongLaw

/-!
# Asymptotics and Monotonicity of the One-Armed Bandit Problem

Formalization of Section 3.1 (lines 316–326 and `Figure1.png`) of Edward D. Weinberger,
*Towards a Theory of Pragmatic Information* (`arXiv:2403.12324v8`): SLLN convergence of bandit
win counts and pragmatic information (`banditWinCount`, `ae_tendsto_banditWinCount_div_of_iid`,
`tendsto_ensemblePragmaticInfo_bandit`, `ae_tendsto_ensemblePragmaticInfo_bandit_of_iid`,
`ae_tendsto_ensemblePragmaticInfo_bandit_infinitePi`), logarithm-argument asymptotics and
monotonicity counterexamples near `T = 0`, global $T$-decrease along $w = \pi T$, and Figure 1
$\pi$-monotonicity (`ensemblePragmaticInfo_bandit_figure1_ordering`).

## Main declarations

- `banditWinCount`, `ae_tendsto_banditWinCount_div_of_iid`,
  `tendsto_ensemblePragmaticInfo_bandit_of_tendsto_div`, `tendsto_ensemblePragmaticInfo_bandit`,
  `ae_tendsto_ensemblePragmaticInfo_bandit_of_iid`,
  `ae_tendsto_ensemblePragmaticInfo_bandit_infinitePi`.
- `banditWinLogArg`, `banditLossLogArg`, `banditSharedLogArg`,
  `strictMonoOn_banditSharedLogArg`, `tendsto_banditSharedLogArg`,
  `tendsto_banditWinLogArg`, `tendsto_banditLossLogArg`,
  `tendsto_banditWinLogArg_zero`, `tendsto_banditLossLogArg_one`,
  `strictAntiOn_banditWinLogArg_of_one_div_three_le`,
  `strictAntiOn_banditLossLogArg_of_le_two_div_three`,
  `strictAntiOn_banditWinLogArg_Ici`, `strictAntiOn_banditLossLogArg_Ici`,
  `banditWinLogArg_one_fourth_zero_lt_one`, `banditLossLogArg_three_fourths_zero_lt_one`.
- `banditPsi`, `strictAntiOn_ensemblePragmaticInfo_bandit_mul`,
  `strictMonoOn_ensemblePragmaticInfo_bandit_pi_Icc_half`,
  `strictAntiOn_ensemblePragmaticInfo_bandit_pi_Icc_half_one`,
  `ensemblePragmaticInfo_bandit_figure1_ordering`.

## Source correspondence

In `082526_first_prag_info_paper.tex`:
- Section 3.1 (lines 316–320): Kolmogorov SLLN asymptotics, logarithm-argument behavior, and
  global decrease of $\Phi_\Delta(\mathcal{M}_{T+1}; \Omega)$ to $0$.
- Section 3.1 (`\label{fig:sample}`, `Figure1.png`, lines 319–326): decrease across $T$ and
  ordering across $\pi = 0.3 < 0.4 < 0.5$ (`ensemblePragmaticInfo_bandit_figure1_ordering`,
  `strictMonoOn_ensemblePragmaticInfo_bandit_pi_Icc_half`).

## Formalization notes

- **Section 3.1 (lines 317–318, monotonicity of logarithm arguments)**: The text claims all
  logarithm arguments approach $1$ monotonically as $T$ grows. This holds globally on
  $[0, \infty)$ for $(T+2)/(T+3)$ and for win/loss ratios when $\pi \in [1/3, 2/3]$, and
  eventually for $\pi \in (0, 1)$ (as well as globally for `banditWinLogArg 1` and
  `banditLossLogArg 0`), but fails near $T = 0$ outside $[1/3, 2/3]$
  (`banditWinLogArg_one_fourth_zero_lt_one`, `banditWinLogArg_three_tenths_zero_lt_one_fifth`,
  `banditLossLogArg_three_fourths_zero_lt_one`). Moreover, at the endpoints $\pi = 0$ and $\pi = 1$,
  `banditWinLogArg 0` and `banditLossLogArg 1` strictly increase on $[0, \infty)$ and converge to
  $2$ rather than $1$ as $T \to \infty$ (`banditWinLogArg_zero_strictMonoOn`,
  `tendsto_banditWinLogArg_zero`, `banditLossLogArg_one_strictMonoOn`,
  `tendsto_banditLossLogArg_one`). Still, for every $\pi \in [0, 1]$,
  $\Phi_\Delta(\mathcal{M}_{T+1}; \Omega)$ strictly decreases to $0$ on $[0, \infty)$
  (`strictAntiOn_ensemblePragmaticInfo_bandit_mul`, `tendsto_ensemblePragmaticInfo_bandit`).
-/

public section

noncomputable section

open scoped BigOperators unitInterval
open InformationTheory MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2403_12324

/-! ### Kolmogorov SLLN and asymptotic vanishing of pragmatic information -/

/-- Cumulative payout count in the first `T` trials of `X : ℕ → S → Bool` at `ω : S`. -/
def banditWinCount {S : Type*} (X : ℕ → S → Bool) (T : ℕ) (ω : S) : ℝ :=
  ∑ t ∈ Finset.range T, if X t ω then (1 : ℝ) else 0

/-- Definitional unfolding of `banditWinCount`. -/
lemma banditWinCount_def {S : Type*} (X : ℕ → S → Bool) (T : ℕ) (ω : S) :
    banditWinCount X T ω = ∑ t ∈ Finset.range T, if X t ω then (1 : ℝ) else 0 := by rfl

/-- `banditWinCount X T ω` is nonnegative. -/
lemma banditWinCount_nonneg {S : Type*} (X : ℕ → S → Bool) (T : ℕ) (ω : S) :
    0 ≤ banditWinCount X T ω := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- `banditWinCount X T ω` is at most `(T : ℝ)`. -/
lemma banditWinCount_le {S : Type*} (X : ℕ → S → Bool) (T : ℕ) (ω : S) :
    banditWinCount X T ω ≤ (T : ℝ) := by
  rw [banditWinCount_def]
  simpa using Finset.sum_le_sum (s := Finset.range T)
    (f := fun t ↦ if X t ω then (1 : ℝ) else 0) (g := fun _ ↦ (1 : ℝ))
    fun _ _ ↦ by split_ifs <;> norm_num

private lemma integral_boolIndicator_bernoulliTrialMeasure (π : I) :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(bernoulliTrialMeasure π) = (π : ℝ) := by
  have hfun : (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
      Set.indicator ({true} : Set Bool) (fun _ ↦ (1 : ℝ)) := by ext b; cases b <;> simp
  rw [hfun, integral_indicator_const (1 : ℝ) (measurableSet_singleton true), smul_eq_mul,
    mul_one, bernoulliTrialMeasure_def]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem π
    (measurableSet_singleton true) rfl (by simp)

/-- **Kolmogorov Strong Law of Large Numbers for bandit win counts**: for any pairwise-independent
sequence of `bernoulliTrialMeasure π` random variables `X`, `banditWinCount X T ω / T → π` a.s. -/
theorem ae_tendsto_banditWinCount_div_of_iid {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {X : ℕ → S → Bool} {π : I}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX : ∀ t : ℕ, HasLaw (X t) (bernoulliTrialMeasure π) P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ banditWinCount X T ω / (T : ℝ)) atTop (nhds (π : ℝ)) := by
  let f : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
  have hf : Measurable f := Measurable.of_discrete
  let Y : ℕ → S → ℝ := fun t ω ↦ f (X t ω)
  have hY_int : Integrable (Y 0) P :=
    Integrable.of_bound (hf.comp_aemeasurable (hX 0).aemeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [Y, f]; split_ifs <;> norm_num)
  have hY_mean : P[Y 0] = (π : ℝ) := by
    change ∫ ω, f (X 0 ω) ∂P = (π : ℝ)
    rw [← integral_map (hX 0).aemeasurable hf.aestronglyMeasurable, (hX 0).map_eq]
    exact integral_boolIndicator_bernoulliTrialMeasure π
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY_int
    (fun i j hij ↦ (hindep hij).comp hf hf)
    (fun t ↦ IdentDistrib.comp
      ⟨(hX t).aemeasurable, (hX 0).aemeasurable, (hX t).map_eq.trans (hX 0).map_eq.symm⟩ hf)
  rw [hY_mean] at hslln
  filter_upwards [hslln] with ω hω
  simpa only [banditWinCount_def, Y, f] using hω

private lemma tendsto_add_const_mul_inv {u : ℕ → ℝ} {l : ℝ}
    (hu : Tendsto u atTop (nhds l)) (c : ℝ) :
    Tendsto (fun T : ℕ ↦ u T + c * (T : ℝ)⁻¹) atTop (nhds l) := by
  have hinv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero, add_zero] using hu.add (hinv.const_mul c)

private lemma tendsto_sub_div_of_tendsto_div {w : ℕ → ℝ} {π : ℝ}
    (hlim : Tendsto (fun T : ℕ ↦ w T / (T : ℝ)) atTop (nhds π)) :
    Tendsto (fun T : ℕ ↦ ((T : ℝ) - w T) / (T : ℝ)) atTop (nhds (1 - π)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [sub_div, div_self (Nat.cast_pos.mpr hT).ne']

private lemma tendsto_natCast_self_div :
    Tendsto (fun T : ℕ ↦ (T : ℝ) / (T : ℝ)) atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (div_self (Nat.cast_pos.mpr hT).ne').symm

private lemma tendsto_natCast_linear_ratio {u v : ℕ → ℝ} {l m : ℝ} (c d : ℝ) (hm : m ≠ 0)
    (hu : Tendsto (fun T : ℕ ↦ u T / (T : ℝ)) atTop (nhds l))
    (hv : Tendsto (fun T : ℕ ↦ v T / (T : ℝ)) atTop (nhds m)) :
    Tendsto (fun T : ℕ ↦ (u T + c) / (v T + d)) atTop (nhds (l / m)) := by
  refine ((tendsto_add_const_mul_inv hu c).div (tendsto_add_const_mul_inv hv d) hm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Pi.div_apply]; field_simp [(Nat.cast_pos.mpr hT).ne']

private lemma tendsto_natCast_div_add {u : ℕ → ℝ} {l : ℝ} (c d : ℝ)
    (hu : Tendsto (fun T : ℕ ↦ u T / (T : ℝ)) atTop (nhds l)) :
    Tendsto (fun T : ℕ ↦ (u T + c) / ((T : ℝ) + d)) atTop (nhds l) := by
  simpa only [div_one] using
    tendsto_natCast_linear_ratio c d one_ne_zero hu tendsto_natCast_self_div

private lemma tendsto_natCast_same_div_add {u : ℕ → ℝ} {l : ℝ} (c d : ℝ) (hl : l ≠ 0)
    (hu : Tendsto (fun T : ℕ ↦ u T / (T : ℝ)) atTop (nhds l)) :
    Tendsto (fun T : ℕ ↦ (u T + c) / (u T + d)) atTop (nhds 1) := by
  simpa only [div_self hl] using tendsto_natCast_linear_ratio c d hl hu hu

private lemma tendsto_natCast_add_div_add (c d : ℝ) :
    Tendsto (fun T : ℕ ↦ ((T : ℝ) + c) / ((T : ℝ) + d)) atTop (nhds 1) :=
  tendsto_natCast_div_add c d tendsto_natCast_self_div

private lemma tendsto_logb_two_of_tendsto_one {α : Type*} {L : Filter α} {g : α → ℝ}
    (hg : Tendsto g L (nhds 1)) : Tendsto (fun x ↦ Real.logb 2 (g x)) L (nhds 0) := by
  have hcont : ContinuousAt (Real.logb 2) 1 :=
    (Real.continuousAt_log one_ne_zero).div_const (Real.log 2)
  simpa only [Function.comp_def, Real.logb_one] using hcont.tendsto.comp hg

/-- For `0 ≤ w T ≤ T` with `w T / T → π`, the trial-`(T+1)` win pragmatic information converges to
`0` as `T → ∞`. -/
theorem tendsto_pragmaticInfo_banditWinPosterior_of_tendsto_div {w : ℕ → ℝ} {π : ℝ}
    (hw : ∀ T : ℕ, 0 ≤ w T) (hwT : ∀ T : ℕ, w T ≤ (T : ℝ))
    (hlim : Tendsto (fun T : ℕ ↦ w T / (T : ℝ)) atTop (nhds π)) :
    Tendsto (fun T : ℕ ↦ pragmaticInfo (banditWinPosterior (w T) T) (banditPrior (w T) T))
      atTop (nhds 0) := by
  have hπ₀ : 0 ≤ π :=
    ge_of_tendsto hlim (Eventually.of_forall fun T ↦ div_nonneg (hw T) (Nat.cast_nonneg T))
  have hc₁ := tendsto_natCast_div_add 2 3 hlim
  have hc₂ := tendsto_natCast_div_add 1 3 (tendsto_sub_div_of_tendsto_div hlim)
  have harg₂ := tendsto_natCast_add_div_add 2 3
  rcases hπ₀.eq_or_lt with rfl | hπ_pos
  · have hlog_bounds (T : ℕ) :
        0 ≤ Real.logb 2 (((w T + 2) * ((T : ℝ) + 2)) / (((T : ℝ) + 3) * (w T + 1))) ∧
          Real.logb 2 (((w T + 2) * ((T : ℝ) + 2)) / (((T : ℝ) + 3) * (w T + 1))) ≤ 1 := by
      have hw0 := hw T
      have hwle := hwT T
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      have harg_gt : 1 < ((w T + 2) * ((T : ℝ) + 2)) / (((T : ℝ) + 3) * (w T + 1)) := by
        rw [one_lt_div (mul_pos (by linarith) (by linarith))]; nlinarith
      have harg_le : ((w T + 2) * ((T : ℝ) + 2)) / (((T : ℝ) + 3) * (w T + 1)) ≤ 2 := by
        rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
      have hlog_le :=
        (Real.logb_le_logb one_lt_two (zero_lt_one.trans harg_gt) two_pos).mpr harg_le
      exact ⟨Real.logb_nonneg one_lt_two harg_gt.le,
        hlog_le.trans_eq (Real.logb_self_eq_one one_lt_two)⟩
    have ht₁ : Tendsto (fun T : ℕ ↦
        ((w T + 2) / ((T : ℝ) + 3)) *
          Real.logb 2 (((w T + 2) * ((T : ℝ) + 2)) / (((T : ℝ) + 3) * (w T + 1))))
        atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc₁
        (fun T ↦ mul_nonneg (div_nonneg (by linarith [hw T]) (by positivity)) (hlog_bounds T).1)
        (fun T ↦ mul_le_of_le_one_right
          (div_nonneg (by linarith [hw T]) (by positivity)) (hlog_bounds T).2)
    have hsum := ht₁.add (hc₂.mul (tendsto_logb_two_of_tendsto_one harg₂))
    rw [mul_zero, add_zero] at hsum
    exact hsum.congr fun T ↦ (pragmaticInfo_banditWinPosterior (hw T) (hwT T)).symm
  · have harg₁ : Tendsto (fun T : ℕ ↦
        ((w T + 2) * ((T : ℝ) + 2)) / (((T : ℝ) + 3) * (w T + 1))) atTop (nhds 1) := by
      have hm := (tendsto_natCast_same_div_add 2 1 hπ_pos.ne' hlim).mul harg₂
      rw [mul_one] at hm
      exact hm.congr fun T ↦ by rw [div_mul_div_comm, mul_comm ((T : ℝ) + 3)]
    have hsum := (hc₁.mul (tendsto_logb_two_of_tendsto_one harg₁)).add
      (hc₂.mul (tendsto_logb_two_of_tendsto_one harg₂))
    rw [mul_zero, mul_zero, add_zero] at hsum
    exact hsum.congr fun T ↦ (pragmaticInfo_banditWinPosterior (hw T) (hwT T)).symm

/-- For `0 ≤ w T ≤ T` with `w T / T → π`, the trial-`(T+1)` loss pragmatic information converges
to `0` as `T → ∞`. -/
theorem tendsto_pragmaticInfo_banditLossPosterior_of_tendsto_div {w : ℕ → ℝ} {π : ℝ}
    (hw : ∀ T : ℕ, 0 ≤ w T) (hwT : ∀ T : ℕ, w T ≤ (T : ℝ))
    (hlim : Tendsto (fun T : ℕ ↦ w T / (T : ℝ)) atTop (nhds π)) :
    Tendsto (fun T : ℕ ↦ pragmaticInfo (banditLossPosterior (w T) T) (banditPrior (w T) T))
      atTop (nhds 0) :=
  (tendsto_pragmaticInfo_banditWinPosterior_of_tendsto_div
    (fun T ↦ sub_nonneg.mpr (hwT T)) (fun T ↦ sub_le_self _ (hw T))
    (tendsto_sub_div_of_tendsto_div hlim)).congr fun T ↦
    pragmaticInfo_banditWinPosterior_sub (hw T) (hwT T)

/-- For `0 ≤ w T ≤ T` with `w T / T → π`, the ensemble pragmatic information on trial `T + 1`
converges to `0` as `T → ∞`. -/
theorem tendsto_ensemblePragmaticInfo_bandit_of_tendsto_div {w : ℕ → ℝ} {π : ℝ}
    (hw : ∀ T : ℕ, 0 ≤ w T) (hwT : ∀ T : ℕ, w T ≤ (T : ℝ))
    (hlim : Tendsto (fun T : ℕ ↦ w T / (T : ℝ)) atTop (nhds π)) :
    Tendsto (fun T : ℕ ↦
      ensemblePragmaticInfo (banditMessageDist π) (banditPosterior (w T) T) (banditPrior (w T) T))
      atTop (nhds 0) := by
  have hw_lim := tendsto_pragmaticInfo_banditWinPosterior_of_tendsto_div hw hwT hlim
  have hl_lim := tendsto_pragmaticInfo_banditLossPosterior_of_tendsto_div hw hwT hlim
  have hsum := (hw_lim.const_mul π).add (hl_lim.const_mul (1 - π))
  rw [mul_zero, mul_zero, add_zero] at hsum
  exact hsum.congr fun T ↦ (ensemblePragmaticInfo_bandit π (w T) T).symm

/-- Along `w = π * T`, the trial-`(T+1)` ensemble pragmatic information converges to `0` as
`T → ∞` for every `π ∈ [0, 1]`. -/
theorem tendsto_ensemblePragmaticInfo_bandit {π : ℝ} (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) :
    Tendsto (fun T : ℕ ↦
      ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * T) T) (banditPrior (π * T) T)) atTop (nhds 0) := by
  refine tendsto_ensemblePragmaticInfo_bandit_of_tendsto_div
    (fun T ↦ mul_nonneg hπ₀ (Nat.cast_nonneg T))
    (fun T ↦ mul_le_of_le_one_left (Nat.cast_nonneg T) hπ₁) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  field_simp [(Nat.cast_pos.mpr hT).ne']

/-- Almost-sure convergence to `0` of trial-`(T+1)` ensemble pragmatic information for i.i.d.
`bernoulliTrialMeasure π` trials for every `π : I`. -/
theorem ae_tendsto_ensemblePragmaticInfo_bandit_of_iid {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {X : ℕ → S → Bool} {π : I}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX : ∀ t : ℕ, HasLaw (X t) (bernoulliTrialMeasure π) P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦
      ensemblePragmaticInfo (banditMessageDist (π : ℝ))
        (banditPosterior (banditWinCount X T ω) T)
        (banditPrior (banditWinCount X T ω) T)) atTop (nhds 0) := by
  filter_upwards [ae_tendsto_banditWinCount_div_of_iid hindep hX] with ω hω
  exact tendsto_ensemblePragmaticInfo_bandit_of_tendsto_div
    (fun T ↦ banditWinCount_nonneg X T ω) (fun T ↦ banditWinCount_le X T ω) hω

/-- Almost-sure convergence to `0` of trial-`(T+1)` ensemble pragmatic information on the
canonical infinite product measure `Measure.infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure π)`
for every `π : I`. -/
theorem ae_tendsto_ensemblePragmaticInfo_bandit_infinitePi (π : I) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliTrialMeasure π),
      Tendsto (fun T : ℕ ↦
        ensemblePragmaticInfo (banditMessageDist (π : ℝ))
          (banditPosterior (banditWinCount (fun t (ξ : ℕ → Bool) ↦ ξ t) T ω) T)
          (banditPrior (banditWinCount (fun t (ξ : ℕ → Bool) ↦ ξ t) T ω) T))
        atTop (nhds 0) := by
  let f : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
  have hint : Integrable f (bernoulliTrialMeasure π) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [f])
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi (bernoulliTrialMeasure π) hint
  rw [integral_boolIndicator_bernoulliTrialMeasure π] at hslln
  filter_upwards [hslln] with ω hω
  exact tendsto_ensemblePragmaticInfo_bandit_of_tendsto_div
    (fun T ↦ banditWinCount_nonneg _ T ω) (fun T ↦ banditWinCount_le _ T ω)
    (hω.congr fun T ↦ by rw [smul_eq_mul, inv_mul_eq_div, banditWinCount_def])

/-! ### Logarithm-argument asymptotics and monotonicity regions -/

/-- Win-update logarithm argument `((π * T + 2) * (T + 2)) / ((T + 3) * (π * T + 1))`. -/
def banditWinLogArg (π T : ℝ) : ℝ := ((π * T + 2) * (T + 2)) / ((T + 3) * (π * T + 1))

/-- Definitional unfolding of `banditWinLogArg`. -/
lemma banditWinLogArg_def (π T : ℝ) :
    banditWinLogArg π T = ((π * T + 2) * (T + 2)) / ((T + 3) * (π * T + 1)) := by rfl

/-- Loss-update logarithm argument
`(((1 - π) * T + 2) * (T + 2)) / ((T + 3) * ((1 - π) * T + 1))`. -/
def banditLossLogArg (π T : ℝ) : ℝ :=
  (((1 - π) * T + 2) * (T + 2)) / ((T + 3) * ((1 - π) * T + 1))

/-- Definitional unfolding of `banditLossLogArg`. -/
lemma banditLossLogArg_def (π T : ℝ) : banditLossLogArg π T =
    (((1 - π) * T + 2) * (T + 2)) / ((T + 3) * ((1 - π) * T + 1)) := by rfl

/-- Win–loss reflection duality `banditLossLogArg π T = banditWinLogArg (1 - π) T`. -/
lemma banditLossLogArg_eq_banditWinLogArg (π T : ℝ) :
    banditLossLogArg π T = banditWinLogArg (1 - π) T := by rfl

/-- Shared prior–posterior ratio `(T + 2) / (T + 3)`. -/
def banditSharedLogArg (T : ℝ) : ℝ := (T + 2) / (T + 3)

/-- Definitional unfolding of `banditSharedLogArg`. -/
lemma banditSharedLogArg_def (T : ℝ) : banditSharedLogArg T = (T + 2) / (T + 3) := by rfl

/-- For `T ≥ 0`, `banditSharedLogArg T < 1`. -/
theorem banditSharedLogArg_lt_one {T : ℝ} (hT : 0 ≤ T) : banditSharedLogArg T < 1 := by
  rw [banditSharedLogArg_def, div_lt_one (by linarith)]; linarith

/-- The shared logarithm argument `(T + 2) / (T + 3)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_banditSharedLogArg : StrictMonoOn banditSharedLogArg (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [Set.mem_Ici] at hT₁ hT₂
  rw [banditSharedLogArg_def, banditSharedLogArg_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- As `T → ∞`, `banditSharedLogArg T → 1`. -/
theorem tendsto_banditSharedLogArg : Tendsto banditSharedLogArg atTop (nhds 1) := by
  have hinv : Tendsto (fun T : ℝ ↦ (T + 3)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [banditSharedLogArg_def]; field_simp [show T + 3 ≠ 0 by linarith]; ring

/-- For `π ∈ [0, 1]` and `T ≥ 0`, `1 < banditWinLogArg π T`. -/
theorem one_lt_banditWinLogArg {π T : ℝ} (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (hT : 0 ≤ T) :
    1 < banditWinLogArg π T := by
  rw [banditWinLogArg_def, one_lt_div (mul_pos (by linarith) (by nlinarith))]; nlinarith

/-- For `π ∈ [0, 1]` and `T ≥ 0`, `1 < banditLossLogArg π T`. -/
theorem one_lt_banditLossLogArg {π T : ℝ} (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (hT : 0 ≤ T) :
    1 < banditLossLogArg π T := by
  rw [banditLossLogArg_eq_banditWinLogArg]
  exact one_lt_banditWinLogArg (sub_nonneg.mpr hπ₁) (sub_le_self 1 hπ₀) hT

/-- For `0 < π`, `banditWinLogArg π T → 1` as `T → ∞`. -/
theorem tendsto_banditWinLogArg {π : ℝ} (hπ₀ : 0 < π) :
    Tendsto (banditWinLogArg π) atTop (nhds 1) := by
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum := ((tendsto_const_nhds (x := π)).add (hinv.const_mul 2)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2))
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 3)).mul
    ((tendsto_const_nhds (x := π)).add hinv)
  have hdiv := hnum.div hden (by simp [hπ₀.ne'])
  simp only [mul_zero, add_zero, mul_one, one_mul, div_self hπ₀.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [Pi.div_apply, banditWinLogArg_def]; field_simp [show T ≠ 0 by linarith]

/-- For `π < 1`, `banditLossLogArg π T → 1` as `T → ∞`. -/
theorem tendsto_banditLossLogArg {π : ℝ} (hπ₁ : π < 1) :
    Tendsto (banditLossLogArg π) atTop (nhds 1) := tendsto_banditWinLogArg (sub_pos.mpr hπ₁)

private lemma banditWinLogArg_zero_eq (T : ℝ) :
    banditWinLogArg 0 T = 2 * banditSharedLogArg T := by
  rw [banditWinLogArg_def, banditSharedLogArg_def]; ring

/-- At `π = 0`, `banditWinLogArg 0 T → 2` as `T → ∞`. -/
theorem tendsto_banditWinLogArg_zero : Tendsto (banditWinLogArg 0) atTop (nhds 2) := by
  have hlim : Tendsto (fun T : ℝ ↦ 2 * banditSharedLogArg T) atTop (nhds 2) := by
    simpa only [mul_one] using tendsto_banditSharedLogArg.const_mul 2
  exact hlim.congr fun T ↦ (banditWinLogArg_zero_eq T).symm

/-- At `π = 1`, `banditLossLogArg 1 T → 2` as `T → ∞`. -/
theorem tendsto_banditLossLogArg_one : Tendsto (banditLossLogArg 1) atTop (nhds 2) :=
  tendsto_banditWinLogArg_zero.congr fun T ↦ by
    rw [banditLossLogArg_eq_banditWinLogArg, sub_self]

/-- Exact difference identity for `banditWinLogArg π T₁ - banditWinLogArg π T₂`. -/
theorem banditWinLogArg_sub_banditWinLogArg {π T₁ T₂ : ℝ}
    (hπ₀ : 0 ≤ π) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    banditWinLogArg π T₁ - banditWinLogArg π T₂ =
      ((T₂ - T₁) * (π * (1 - π) * T₁ * T₂ + π * (T₁ + T₂) + (6 * π - 2))) /
        ((T₁ + 3) * (π * T₁ + 1) * (T₂ + 3) * (π * T₂ + 1)) := by
  rw [banditWinLogArg_def, banditWinLogArg_def]
  field_simp [show T₁ + 3 ≠ 0 by linarith, show π * T₁ + 1 ≠ 0 by nlinarith,
    show T₂ + 3 ≠ 0 by linarith, show π * T₂ + 1 ≠ 0 by nlinarith]
  ring

private lemma strictAntiOn_banditWinLogArg_of_poly {π : ℝ} (hπ₀ : 0 ≤ π) (S : Set ℝ)
    (hS0 : ∀ T ∈ S, 0 ≤ T) (hpoly : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ < T₂ →
      0 < π * (1 - π) * T₁ * T₂ + π * (T₁ + T₂) + (6 * π - 2)) :
    StrictAntiOn (banditWinLogArg π) S := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have h1 := hS0 T₁ hT₁; have h2 := hS0 T₂ hT₂
  rw [← sub_pos, banditWinLogArg_sub_banditWinLogArg hπ₀ h1 h2]
  have hden : 0 < (T₁ + 3) * (π * T₁ + 1) * (T₂ + 3) * (π * T₂ + 1) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by nlinarith)) (by linarith)) (by nlinarith)
  exact div_pos (mul_pos (sub_pos.mpr hlt) (hpoly T₁ hT₁ T₂ hT₂ hlt)) hden

/-- Global strict decrease of `banditWinLogArg π` on `[0, ∞)` when `1 / 3 ≤ π ≤ 1`. -/
theorem strictAntiOn_banditWinLogArg_of_one_div_three_le {π : ℝ}
    (hπ₃ : 1 / 3 ≤ π) (hπ₁ : π ≤ 1) : StrictAntiOn (banditWinLogArg π) (Set.Ici 0) := by
  refine strictAntiOn_banditWinLogArg_of_poly (by linarith) (Set.Ici 0) (fun _ h ↦ h) ?_
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [Set.mem_Ici] at hT₁ hT₂
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ π)
    (sub_nonneg.mpr hπ₁)) hT₁) hT₂
  have h2 : 0 < π * (T₁ + T₂) := mul_pos (by linarith) (by linarith); linarith

/-- Global strict decrease of `banditLossLogArg π` on `[0, ∞)` when `0 ≤ π ≤ 2 / 3`. -/
theorem strictAntiOn_banditLossLogArg_of_le_two_div_three {π : ℝ}
    (hπ₀ : 0 ≤ π) (hπ₃ : π ≤ 2 / 3) : StrictAntiOn (banditLossLogArg π) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [banditLossLogArg_eq_banditWinLogArg, banditLossLogArg_eq_banditWinLogArg]
  exact strictAntiOn_banditWinLogArg_of_one_div_three_le (by linarith) (by linarith) hT₁ hT₂ hlt

/-- Eventual strict decrease of `banditWinLogArg π` on `[max 0 (2 / π - 6), ∞)` for `0 < π ≤ 1`.
-/
theorem strictAntiOn_banditWinLogArg_Ici {π : ℝ} (hπ₀ : 0 < π) (hπ₁ : π ≤ 1) :
    StrictAntiOn (banditWinLogArg π) (Set.Ici (max 0 (2 / π - 6))) := by
  refine strictAntiOn_banditWinLogArg_of_poly hπ₀.le _ (fun _ h ↦ (le_max_left _ _).trans h) ?_
  intro T₁ hT₁ T₂ hT₂ hlt
  have hπT₁ : 2 - 6 * π ≤ π * T₁ := by
    have h := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hT₁) hπ₀.le
    rw [mul_sub, mul_div_cancel₀ _ hπ₀.ne'] at h; linarith
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg hπ₀.le (sub_nonneg.mpr hπ₁))
    ((le_max_left _ _).trans hT₁)) ((le_max_left _ _).trans hT₂)
  have h2 : 0 < π * T₂ := mul_pos hπ₀ (lt_of_le_of_lt ((le_max_left _ _).trans hT₁) hlt); linarith

/-- Eventual strict decrease of `banditLossLogArg π` on `[max 0 (2 / (1 - π) - 6), ∞)` for
`0 ≤ π < 1`. -/
theorem strictAntiOn_banditLossLogArg_Ici {π : ℝ} (hπ₀ : 0 ≤ π) (hπ₁ : π < 1) :
    StrictAntiOn (banditLossLogArg π) (Set.Ici (max 0 (2 / (1 - π) - 6))) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [banditLossLogArg_eq_banditWinLogArg, banditLossLogArg_eq_banditWinLogArg]
  exact strictAntiOn_banditWinLogArg_Ici (sub_pos.mpr hπ₁) (sub_le_self 1 hπ₀) hT₁ hT₂ hlt

/-- At `π = 0`, `banditWinLogArg 0` is strictly increasing on `[0, ∞)`. -/
theorem banditWinLogArg_zero_strictMonoOn : StrictMonoOn (banditWinLogArg 0) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [banditWinLogArg_zero_eq, banditWinLogArg_zero_eq]
  exact mul_lt_mul_of_pos_left (strictMonoOn_banditSharedLogArg hT₁ hT₂ hlt) two_pos

/-- At `π = 1`, `banditLossLogArg 1` is strictly increasing on `[0, ∞)`. -/
theorem banditLossLogArg_one_strictMonoOn : StrictMonoOn (banditLossLogArg 1) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [banditLossLogArg_eq_banditWinLogArg, banditLossLogArg_eq_banditWinLogArg, sub_self]
  exact banditWinLogArg_zero_strictMonoOn hT₁ hT₂ hlt

/-- Counterexample refuting global monotonicity of `banditWinLogArg` at `π = 1 / 4`. -/
theorem banditWinLogArg_one_fourth_zero_lt_one :
    banditWinLogArg (1 / 4) 0 < banditWinLogArg (1 / 4) 1 := by norm_num [banditWinLogArg_def]

/-- Counterexample refuting global monotonicity of `banditWinLogArg` at `π = 3 / 10`. -/
theorem banditWinLogArg_three_tenths_zero_lt_one_fifth : banditWinLogArg (3 / 10) 0 <
    banditWinLogArg (3 / 10) (1 / 5) := by norm_num [banditWinLogArg_def]

/-- Counterexample refuting global monotonicity of `banditLossLogArg` at `π = 3 / 4`. -/
theorem banditLossLogArg_three_fourths_zero_lt_one :
    banditLossLogArg (3 / 4) 0 < banditLossLogArg (3 / 4) 1 := by norm_num [banditLossLogArg_def]

/-! ### Exact `ψ` identity, global $T$-decrease, and $\pi$-monotonicity -/

/-- Auxiliary function `ψ(s) = (s + 2) * log ((s + 2) / (s + 1))`. -/
def banditPsi (s : ℝ) : ℝ := (s + 2) * Real.log ((s + 2) / (s + 1))

/-- Definitional unfolding of `banditPsi`. -/
lemma banditPsi_def (s : ℝ) : banditPsi s = (s + 2) * Real.log ((s + 2) / (s + 1)) := by rfl

/-- Exact `banditPsi` identity for trial-`(T+1)` ensemble pragmatic information along `w = π * T`.
-/
theorem mul_ensemblePragmaticInfo_bandit_eq_banditPsi {π T : ℝ}
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (hT : 0 ≤ T) :
    (T + 3) * (Real.log 2 * ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * T) T) (banditPrior (π * T) T)) =
      π * banditPsi (π * T) + (1 - π) * banditPsi ((1 - π) * T) - banditPsi (T + 1) := by
  have hw : 0 ≤ π * T := mul_nonneg hπ₀ hT; have hwT : π * T ≤ T := mul_le_of_le_one_left hT hπ₁
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog_inv : Real.log ((T + 2) / (T + 3)) = -Real.log ((T + 3) / (T + 2)) := by
    rw [← Real.log_inv, inv_div]
  have hlog_prod (a : ℝ) (ha : 0 ≤ a) :
      Real.log (((a + 2) * (T + 2)) / ((T + 3) * (a + 1))) =
        Real.log ((a + 2) / (a + 1)) - Real.log ((T + 3) / (T + 2)) := by
    rw [show ((a + 2) * (T + 2)) / ((T + 3) * (a + 1)) =
        ((a + 2) / (a + 1)) * ((T + 2) / (T + 3)) by rw [div_mul_div_comm, mul_comm (T + 3)],
      Real.log_mul (div_pos (by linarith) (by linarith)).ne'
        (div_pos (by linarith) (by linarith)).ne', hlog_inv, sub_eq_add_neg]
  rw [ensemblePragmaticInfo_bandit_eq_closed_form hw hwT, show T - π * T = (1 - π) * T by ring]
  simp only [Real.logb]
  rw [hlog_prod (π * T) hw, hlog_prod ((1 - π) * T) (mul_nonneg (sub_nonneg.mpr hπ₁) hT),
    hlog_inv, banditPsi_def, banditPsi_def, banditPsi_def]
  rw [show T + 1 + 2 = T + 3 by ring, show T + 1 + 1 = T + 2 by ring]
  field_simp [hlog2, show T + 3 ≠ 0 by linarith]; ring

private def banditPsiPot (π T : ℝ) : ℝ :=
  π * banditPsi (π * T) + (1 - π) * banditPsi ((1 - π) * T) - banditPsi (T + 1)

private lemma ensemblePragmaticInfo_bandit_eq_banditPsiPot_div {π T : ℝ}
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (hT : 0 ≤ T) :
    ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * T) T) (banditPrior (π * T) T) =
      banditPsiPot π T / ((T + 3) * Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [banditPsiPot, ← mul_ensemblePragmaticInfo_bandit_eq_banditPsi hπ₀ hπ₁ hT]
  field_simp [mul_ne_zero (by linarith : T + 3 ≠ 0) hlog2]

private def banditPsiDeriv (s : ℝ) : ℝ := Real.log ((s + 2) / (s + 1)) - 1 / (s + 1)

private lemma hasDerivAt_banditPsi {s : ℝ} (hs : -1 < s) :
    HasDerivAt banditPsi (banditPsiDeriv s) s := by
  have ⟨hs1, hs2⟩ : 0 < s + 1 ∧ 0 < s + 2 := ⟨by linarith, by linarith⟩
  have h1 : HasDerivAt (fun x ↦ x + 2) 1 s := (hasDerivAt_id' s).add_const 2
  have hprod := h1.mul ((h1.log hs2.ne').sub (((hasDerivAt_id' s).add_const 1).log hs1.ne'))
  have hev : (fun x ↦ (x + 2) * (Real.log (x + 2) - Real.log (x + 1))) =ᶠ[nhds s] banditPsi := by
    filter_upwards [(isOpen_Ioi (a := (-1 : ℝ))).eventually_mem hs] with x hx
    rw [banditPsi_def, Real.log_div (by linarith [Set.mem_Ioi.mp hx])
      (by linarith [Set.mem_Ioi.mp hx])]
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  dsimp only [Pi.sub_apply]; rw [banditPsiDeriv, Real.log_div hs2.ne' hs1.ne']
  field_simp [hs1.ne', hs2.ne']; ring

/-- Derivative formula for `banditPsi` on `(-1, ∞)`. -/
lemma deriv_banditPsi {s : ℝ} (hs : -1 < s) :
    deriv banditPsi s = Real.log ((s + 2) / (s + 1)) - 1 / (s + 1) :=
  (hasDerivAt_banditPsi hs).deriv

private lemma pos_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ∀ x : ℝ, 0 < x → 0 < f' x) {u : ℝ} (hu : 0 < u) : 0 < f u := by
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; exact hf' x hx)
  simpa [hf0] using hmono Set.self_mem_Ici (Set.mem_Ici.mpr hu.le) hu

private lemma three_mul_sq_div_lt_sub_log_one_add {u : ℝ} (hu : 0 < u) :
    3 * u ^ 2 / (6 + 4 * u) < u - Real.log (1 + u) := by
  refine sub_pos.mp (pos_of_hasDerivAt_nonneg (f := fun t ↦ t - Real.log (1 + t) -
      3 * t ^ 2 / (6 + 4 * t)) (f' := fun x ↦ x ^ 3 / ((1 + x) * (3 + 2 * x) ^ 2))
    (by simp) (fun x hx ↦ ?_) (fun x hx ↦ div_pos (pow_pos hx 3)
      (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))) hu)
  have ⟨hx1, hx2⟩ : 0 < 1 + x ∧ 0 < 6 + 4 * x := ⟨by linarith, by linarith⟩
  have hd₁ := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log hx1.ne')
  have hd₂ := ((hasDerivAt_pow 2 x).const_mul 3).div
    (((hasDerivAt_id' x).const_mul 4).const_add 6) hx2.ne'
  refine (hd₁.sub hd₂).congr_deriv ?_
  field_simp [hx1.ne', hx2.ne', show 3 + 2 * x ≠ 0 by linarith]; ring

private lemma sub_log_one_add_lt_sq_div {u : ℝ} (hu : 0 < u) :
    u - Real.log (1 + u) < u ^ 2 / (2 + u) := by
  refine sub_pos.mp (pos_of_hasDerivAt_nonneg
    (f := fun t ↦ t ^ 2 / (2 + t) - (t - Real.log (1 + t)))
    (f' := fun x ↦ x ^ 2 / ((2 + x) ^ 2 * (1 + x))) (by simp) (fun x hx ↦ ?_)
    (fun x hx ↦ div_pos (sq_pos_of_pos hx) (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)))
    hu)
  have ⟨hx1, hx2⟩ : 0 < 1 + x ∧ 0 < 2 + x := ⟨by linarith, by linarith⟩
  have hd₁ := (hasDerivAt_pow 2 x).div ((hasDerivAt_id' x).const_add 2) hx2.ne'
  have hd₂ := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log hx1.ne')
  refine (hd₁.sub hd₂).congr_deriv ?_; field_simp [hx1.ne', hx2.ne']; ring

private lemma three_div_lt_neg_banditPsiDeriv {s : ℝ} (hs : -1 < s) :
    3 / (2 * (s + 1) * (3 * s + 5)) < -(banditPsiDeriv s) := by
  have hs1 : 0 < s + 1 := by linarith
  have hbound := three_mul_sq_div_lt_sub_log_one_add (div_pos one_pos hs1)
  rw [show 3 * (1 / (s + 1)) ^ 2 / (6 + 4 * (1 / (s + 1))) = 3 / (2 * (s + 1) * (3 * s + 5)) by
    rw [div_pow, one_pow, mul_one_div, div_div]; congr 1; field_simp [hs1.ne']; ring,
    show 1 + 1 / (s + 1) = (s + 2) / (s + 1) by field_simp [hs1.ne']; ring] at hbound
  simpa [banditPsiDeriv] using hbound

private lemma neg_banditPsiDeriv_lt_one_div {s : ℝ} (hs : -1 < s) :
    -(banditPsiDeriv s) < 1 / ((s + 1) * (2 * s + 3)) := by
  have hs1 : 0 < s + 1 := by linarith
  have hbound := sub_log_one_add_lt_sq_div (div_pos one_pos hs1)
  rw [show (1 / (s + 1)) ^ 2 / (2 + 1 / (s + 1)) = 1 / ((s + 1) * (2 * s + 3)) by
    rw [div_pow, one_pow, div_div]; congr 1; field_simp [hs1.ne']; ring,
    show 1 + 1 / (s + 1) = (s + 2) / (s + 1) by field_simp [hs1.ne']; ring] at hbound
  simpa [banditPsiDeriv] using hbound

private lemma poly_pos_banditPsi_deriv {π T : ℝ} (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (hT : 0 ≤ T) :
    1 / ((T + 2) * (2 * T + 5)) <
      3 * π ^ 2 / (2 * (π * T + 1) * (3 * π * T + 5)) +
        3 * (1 - π) ^ 2 / (2 * ((1 - π) * T + 1) * (3 * (1 - π) * T + 5)) := by
  have h1 : 0 < π * T + 1 := by nlinarith
  have h2 : 0 < (1 - π) * T + 1 := by nlinarith
  have hden : 0 < 2 * (π * T + 1) * (3 * π * T + 5) * ((1 - π) * T + 1) *
      (3 * (1 - π) * T + 5) * (T + 2) * (2 * T + 5) := by positivity
  rw [← sub_pos, show 3 * π ^ 2 / (2 * (π * T + 1) * (3 * π * T + 5)) +
      3 * (1 - π) ^ 2 / (2 * ((1 - π) * T + 1) * (3 * (1 - π) * T + 5)) -
      1 / ((T + 2) * (2 * T + 5)) =
    (18 * (π * (1 - π)) ^ 2 * T ^ 4 + 162 * (π * (1 - π)) ^ 2 * T ^ 3 +
      (180 * (π * (1 - π)) ^ 2 + 88 * (π * (1 - π))) * T ^ 2 +
      (55 - 30 * (π * (1 - π))) * T + (100 - 300 * (π * (1 - π)))) /
      (2 * (π * T + 1) * (3 * π * T + 5) * ((1 - π) * T + 1) *
        (3 * (1 - π) * T + 5) * (T + 2) * (2 * T + 5)) by
    field_simp [show T + 2 ≠ 0 by linarith, show 2 * T + 5 ≠ 0 by linarith, h1.ne',
      show 3 * π * T + 5 ≠ 0 by nlinarith, h2.ne', show 3 * (1 - π) * T + 5 ≠ 0 by nlinarith]
    ring]
  set u : ℝ := π * (1 - π)
  have hu₀ : 0 ≤ u := mul_nonneg hπ₀ (sub_nonneg.mpr hπ₁)
  have hu₄ : u ≤ 1 / 4 := by have := sq_nonneg (π - 1 / 2); dsimp [u]; linarith
  have : 0 ≤ (55 - 30 * u) * T := mul_nonneg (by linarith) hT
  have : 0 ≤ 18 * u ^ 2 * T ^ 4 + 162 * u ^ 2 * T ^ 3 + (180 * u ^ 2 + 88 * u) * T ^ 2 := by
    positivity
  exact div_pos (by linarith) hden

/-- **Global strict decrease in trial count `T`** for every `π ∈ [0, 1]` on `[0, ∞)` along
`w = π * T`. -/
theorem strictAntiOn_ensemblePragmaticInfo_bandit_mul {π : ℝ} (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) :
    StrictAntiOn (fun T : ℝ ↦
      ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * T) T) (banditPrior (π * T) T)) (Set.Ici 0) := by
  have hderiv : ∀ T ∈ Set.Ici (0 : ℝ), HasDerivAt (banditPsiPot π)
      (π ^ 2 * banditPsiDeriv (π * T) + (1 - π) ^ 2 * banditPsiDeriv ((1 - π) * T) -
        banditPsiDeriv (T + 1)) T := fun T hT ↦ by
    rw [Set.mem_Ici] at hT
    refine (((((hasDerivAt_banditPsi (by nlinarith)).scomp T
      ((hasDerivAt_id' T).const_mul π)).const_mul π).add
      (((hasDerivAt_banditPsi (by nlinarith)).scomp T
      ((hasDerivAt_id' T).const_mul (1 - π))).const_mul (1 - π))).sub
      ((hasDerivAt_banditPsi (by linarith)).scomp T
      ((hasDerivAt_id' T).add_const 1))).congr_deriv ?_; ring
  have hH_anti : StrictAntiOn (banditPsiPot π) (Set.Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun T hT ↦ (hderiv T hT).continuousAt.continuousWithinAt)
      (fun T hT ↦ (hderiv T (interior_subset hT)).hasDerivWithinAt) (fun T hT ↦ ?_)
    rw [interior_Ici, Set.mem_Ioi] at hT
    have ha := neg_banditPsiDeriv_lt_one_div (s := T + 1) (by linarith)
    rw [show T + 1 + 1 = T + 2 by ring, show 2 * (T + 1) + 3 = 2 * T + 5 by ring] at ha
    have hc (p : ℝ) (hp₀ : 0 ≤ p) : 3 * p ^ 2 / (2 * (p * T + 1) * (3 * p * T + 5)) ≤
        p ^ 2 * (-(banditPsiDeriv (p * T))) := by
      have hm := mul_le_mul_of_nonneg_left
        (three_div_lt_neg_banditPsiDeriv (s := p * T) (by nlinarith)).le (sq_nonneg p)
      rwa [show p ^ 2 * (3 / (2 * (p * T + 1) * (3 * (p * T) + 5))) =
          3 * p ^ 2 / (2 * (p * T + 1) * (3 * p * T + 5)) by ring] at hm
    have hlt := lt_of_lt_of_le (ha.trans (poly_pos_banditPsi_deriv hπ₀ hπ₁ hT.le))
      (add_le_add (hc π hπ₀) (hc (1 - π) (sub_nonneg.mpr hπ₁)))
    linarith
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [Set.mem_Ici] at hT₁ hT₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH₂_pos : 0 < banditPsiPot π T₂ := by
    rw [banditPsiPot, ← mul_ensemblePragmaticInfo_bandit_eq_banditPsi hπ₀ hπ₁ hT₂]
    exact mul_pos (by linarith) (mul_pos hlog2 (ensemblePragmaticInfo_bandit_pos hπ₀ hπ₁
      (mul_nonneg hπ₀ hT₂) (mul_le_of_le_one_left hT₂ hπ₁)))
  dsimp only
  rw [ensemblePragmaticInfo_bandit_eq_banditPsiPot_div hπ₀ hπ₁ hT₁,
    ensemblePragmaticInfo_bandit_eq_banditPsiPot_div hπ₀ hπ₁ hT₂]
  exact (div_lt_div_of_pos_right (hH_anti hT₁ hT₂ hlt) (mul_pos (by linarith) hlog2)).trans
    (div_lt_div_of_pos_left (hH₂_pos.trans (hH_anti hT₁ hT₂ hlt))
      (mul_pos (by linarith) hlog2) (mul_lt_mul_of_pos_right (by linarith) hlog2))

/-- At `T = 0`, the ensemble pragmatic information along `w = π * T` is independent of `π`. -/
theorem ensemblePragmaticInfo_bandit_zero_const (π : ℝ) :
    ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * 0) 0) (banditPrior (π * 0) 0) =
      pragmaticInfo (banditWinPosterior 0 0) (banditPrior 0 0) := by
  rw [mul_zero, ensemblePragmaticInfo_bandit,
    ← pragmaticInfo_banditWinPosterior_sub (le_refl 0) (le_refl 0), sub_zero]; ring

private lemma log_one_add_lt_mul_div {u : ℝ} (hu : 0 < u) :
    Real.log (1 + u) < u * (2 + u + u ^ 2) / (2 * (1 + u)) := by
  refine sub_pos.mp (pos_of_hasDerivAt_nonneg
    (f := fun t ↦ t * (2 + t + t ^ 2) / (2 * (1 + t)) - Real.log (1 + t))
    (f' := fun x ↦ x ^ 2 * (2 + x) / (1 + x) ^ 2) (by simp) (fun x hx ↦ ?_)
    (fun x hx ↦ div_pos (mul_pos (sq_pos_of_pos hx) (by linarith)) (sq_pos_of_pos (by linarith)))
    hu)
  have hx1 : 0 < 1 + x := by linarith
  have hnum := (hasDerivAt_id' x).mul
    (((hasDerivAt_const x 2).add (hasDerivAt_id' x)).add (hasDerivAt_pow 2 x))
  have hden := ((hasDerivAt_id' x).const_add 1).const_mul 2
  have hd₂ := ((hasDerivAt_id' x).const_add 1).log hx1.ne'
  refine ((hnum.div hden (mul_pos two_pos hx1).ne').sub hd₂).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.mul_apply]; norm_num; field_simp [hx1.ne']; ring

private lemma hasDerivAt_banditPsiDeriv {s : ℝ} (hs : -1 < s) :
    HasDerivAt banditPsiDeriv (1 / ((s + 2) * (s + 1) ^ 2)) s := by
  have hs1 : 0 < s + 1 := by linarith
  have hs2 : 0 < s + 2 := by linarith
  have hev : banditPsiDeriv =ᶠ[nhds s]
      (fun x ↦ Real.log (x + 2) - Real.log (x + 1) - (x + 1)⁻¹) := by
    filter_upwards [(isOpen_Ioi (a := (-1 : ℝ))).eventually_mem hs] with x hx
    rw [banditPsiDeriv, Real.log_div (by linarith [Set.mem_Ioi.mp hx])
      (by linarith [Set.mem_Ioi.mp hx]), one_div]
  refine ((((((hasDerivAt_id' s).add_const 2).log hs2.ne').sub
    (((hasDerivAt_id' s).add_const 1).log hs1.ne')).sub
    ((hasDerivAt_inv hs1.ne').scomp s ((hasDerivAt_id' s).add_const 1))).congr_of_eventuallyEq
    hev).congr_deriv ?_
  simp only [smul_eq_mul, one_mul]; field_simp [hs1.ne', hs2.ne']; ring

private def banditMulPsiDeriv (T p : ℝ) : ℝ := banditPsi (p * T) + p * T * banditPsiDeriv (p * T)

private lemma hasDerivAt_mul_banditPsi {T p : ℝ} (hpT : -1 < p * T) :
    HasDerivAt (fun x ↦ x * banditPsi (x * T)) (banditMulPsiDeriv T p) p := by
  have hp := (hasDerivAt_id' p).mul
    ((hasDerivAt_banditPsi hpT).scomp p ((hasDerivAt_id' p).mul_const T))
  refine hp.congr_deriv ?_; dsimp only [Function.comp_apply]; rw [banditMulPsiDeriv]; ring

private lemma strictAntiOn_banditMulPsiDeriv {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (banditMulPsiDeriv T) (Set.Icc 0 1) := by
  let g'' : ℝ → ℝ := fun p ↦
    T * (2 * banditPsiDeriv (p * T) + (p * T) * (1 / ((p * T + 2) * (p * T + 1) ^ 2)))
  have hderiv : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (banditMulPsiDeriv T) (g'' p) p := fun p hp ↦ by
    have hpT : -1 < p * T := by nlinarith [hp.1]
    have hd₁ := (hasDerivAt_banditPsi hpT).scomp p ((hasDerivAt_id' p).mul_const T)
    have hd₂ := ((hasDerivAt_id' p).mul_const T).mul
      ((hasDerivAt_banditPsiDeriv hpT).scomp p ((hasDerivAt_id' p).mul_const T))
    refine (hd₁.add hd₂).congr_deriv ?_; dsimp [g'']; ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
    (fun p hp ↦ (hderiv p hp).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hderiv p (interior_subset hp)).hasDerivWithinAt) (fun p hp ↦ ?_)
  rw [interior_Icc, Set.mem_Ioo] at hp
  have hs1 : 0 < p * T + 1 := by nlinarith [hp.1]
  have hs2 : 0 < p * T + 2 := by linarith
  let u : ℝ := 1 / (p * T + 1)
  have h1u : 1 + u = (p * T + 2) / (p * T + 1) := by dsimp [u]; field_simp [hs1.ne']; ring
  dsimp [g'']
  rw [show 2 * banditPsiDeriv (p * T) + (p * T) * (1 / ((p * T + 2) * (p * T + 1) ^ 2)) =
      2 * (Real.log (1 + u) - u * (2 + u + u ^ 2) / (2 * (1 + u))) by
    rw [banditPsiDeriv, h1u]; dsimp [u]; field_simp [hs1.ne', hs2.ne']; ring]
  exact mul_neg_of_pos_of_neg hT (mul_neg_of_pos_of_neg two_pos
    (sub_neg.mpr (log_one_add_lt_mul_div (div_pos one_pos hs1))))

/-- For every fixed `T > 0`, the ensemble pragmatic information along `w = π * T` is strictly
increasing in `π` on `[0, 1 / 2]`. -/
theorem strictMonoOn_ensemblePragmaticInfo_bandit_pi_Icc_half {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (fun π : ℝ ↦
      ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * T) T) (banditPrior (π * T) T)) (Set.Icc 0 (1 / 2)) := by
  have hderiv : ∀ π ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt (fun p ↦ banditPsiPot p T)
      (banditMulPsiDeriv T π - banditMulPsiDeriv T (1 - π)) π := fun π hπ ↦ by
    have hd₁ := hasDerivAt_mul_banditPsi (T := T) (p := π) (by nlinarith [hπ.1])
    have hd₂ := (hasDerivAt_mul_banditPsi (T := T) (p := 1 - π) (by nlinarith [hπ.2])).scomp π
      ((hasDerivAt_id' π).const_sub 1)
    refine ((hd₁.add hd₂).sub (hasDerivAt_const π (banditPsi (T + 1)))).congr_deriv ?_; ring
  have hK_mono : StrictMonoOn (fun p ↦ banditPsiPot p T) (Set.Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / 2))
      (fun π hπ ↦ (hderiv π hπ).continuousAt.continuousWithinAt)
      (fun π hπ ↦ (hderiv π (interior_subset hπ)).hasDerivWithinAt) (fun π hπ ↦ ?_)
    rw [interior_Icc, Set.mem_Ioo] at hπ
    exact sub_pos.mpr ((strictAntiOn_banditMulPsiDeriv hT)
      ⟨hπ.1.le, by linarith [hπ.2]⟩ ⟨by linarith [hπ.2], by linarith [hπ.1]⟩ (by linarith [hπ.2]))
  intro π₁ hπ₁ π₂ hπ₂ hlt
  dsimp only
  rw [ensemblePragmaticInfo_bandit_eq_banditPsiPot_div hπ₁.1 (by linarith [hπ₁.2]) hT.le,
    ensemblePragmaticInfo_bandit_eq_banditPsiPot_div hπ₂.1 (by linarith [hπ₂.2]) hT.le]
  exact div_lt_div_of_pos_right (hK_mono hπ₁ hπ₂ hlt)
    (mul_pos (by linarith) (Real.log_pos one_lt_two))

/-- For every fixed `T > 0`, the ensemble pragmatic information along `w = π * T` is strictly
decreasing in `π` on `[1 / 2, 1]`. -/
theorem strictAntiOn_ensemblePragmaticInfo_bandit_pi_Icc_half_one {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun π : ℝ ↦
      ensemblePragmaticInfo (banditMessageDist π)
        (banditPosterior (π * T) T) (banditPrior (π * T) T)) (Set.Icc (1 / 2) 1) := by
  intro π₁ hπ₁ π₂ hπ₂ hlt
  have hsym₁ := ensemblePragmaticInfo_bandit_one_sub_mul (by linarith [hπ₁.1]) hπ₁.2 hT.le
  have hsym₂ := ensemblePragmaticInfo_bandit_one_sub_mul (by linarith [hπ₂.1]) hπ₂.2 hT.le
  dsimp only; rw [← hsym₁, ← hsym₂]
  exact strictMonoOn_ensemblePragmaticInfo_bandit_pi_Icc_half hT
    ⟨sub_nonneg.mpr hπ₂.2, by linarith [hπ₂.1]⟩
    ⟨sub_nonneg.mpr hπ₁.2, by linarith [hπ₁.1]⟩ (by linarith)

/-- For every `T > 0`, the ensemble pragmatic information along `w = π * T` strictly increases
across `π = 0.3 < 0.4 < 0.5`. -/
theorem ensemblePragmaticInfo_bandit_figure1_ordering {T : ℝ} (hT : 0 < T) :
    ensemblePragmaticInfo (banditMessageDist (3 / 10))
        (banditPosterior (3 / 10 * T) T) (banditPrior (3 / 10 * T) T) <
      ensemblePragmaticInfo (banditMessageDist (2 / 5))
        (banditPosterior (2 / 5 * T) T) (banditPrior (2 / 5 * T) T) ∧
    ensemblePragmaticInfo (banditMessageDist (2 / 5))
        (banditPosterior (2 / 5 * T) T) (banditPrior (2 / 5 * T) T) <
      ensemblePragmaticInfo (banditMessageDist (1 / 2))
        (banditPosterior (1 / 2 * T) T) (banditPrior (1 / 2 * T) T) := by
  have hmono := strictMonoOn_ensemblePragmaticInfo_bandit_pi_Icc_half hT
  exact ⟨hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
    hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

end Papers.arxiv_2403_12324

end
