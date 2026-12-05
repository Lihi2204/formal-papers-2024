/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SubexponentialWeight
public import Papers.arxiv_2410_16421.Decomposition
public import Papers.arxiv_2410_16421.ScalarBigO

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted $L_\infty$ Little-$o$ and Exact Limsup Characterisations

Scalar weighted $L_\infty$ little-$o$, asymptotic stability, and exact $\limsup \in (0, \infty)$
characterisations for $y'(t) = -y(t) + f(t)$, $y(0) = 0$ on $[0, \infty)$ under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».fthetay_subexponential_littleO`,
  `Papers.«arxiv-2410.16421».fthetay_monotone_littleO`,
  `Papers.«arxiv-2410.16421».det_asymptotic_stab`.
- `Papers.«arxiv-2410.16421».fthetay_subexponential_exact`,
  `Papers.«arxiv-2410.16421».fthetay_monotone_exact`,
  `Papers.«arxiv-2410.16421».fthetay_monotone_exact_bdd_not_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{thm.detasymptoticstab}`: `det_asymptotic_stab`.
- `\label{lemma.fthetaysubexponentiallittleo}`: `fthetay_subexponential_littleO`,
  `fthetay_subexponential_littleO_iff`, `fthetay_subexponential_littleO_forall_iff`.
- `\label{lemma.fthetaymonotonelittleo}`: `fthetay_monotone_littleO`,
  `fthetay_monotone_littleO_iff`, `fthetay_monotone_littleO_forall_iff` (generalized by omitting
  continuity of $\gamma$).
- `\label{lemma.fthetaysubexponentialexact}`: `fthetay_subexponential_exact`,
  `fthetay_subexponential_exact_iff`, `fthetay_subexponential_exact_forall_Icc_iff`.
- `\label{lemma.fthetaymonotoneexact}`: `fthetay_monotone_exact`, `fthetay_monotone_exact_iff`,
  `fthetay_monotone_exact_forall_Icc_iff` (generalized by omitting continuity of $\gamma$).
- `\label{lemma.fthetaymonotoneexactbddnotzero}`: `fthetay_monotone_exact_bdd_not_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics Pointwise

namespace Papers.arxiv_2410_16421

/-! ### 1. Bridge Helpers and Asymptotic Conversion Lemmas -/

/-- Eventual equivalence between delayed integrals and `movingAvg` for weighted limits to $0$. -/
lemma tendsto_integral_sub_div_iff_movingAvg {f γ : ℝ → ℝ} {θ : ℝ} :
    Tendsto (fun t ↦ (∫ s in (t - θ)..t, f s) / γ t) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0) := by
  refine Filter.tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop θ] with t ht
  rw [movingAvg_eq_sub f ht]

/-- Equality of $\limsup$ between weighted delayed integrals and `movingAvg`. -/
lemma limsup_abs_integral_sub_div_eq_movingAvg {f γ : ℝ → ℝ} {θ : ℝ} :
    Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop =
      Filter.limsup (fun t ↦ |movingAvg f θ t| / γ t) atTop := by
  refine Filter.limsup_congr ?_
  filter_upwards [eventually_ge_atTop θ] with t ht
  rw [movingAvg_eq_sub f ht]

/-- Equality of $\limsup$ between unweighted delayed integrals and `movingAvg`. -/
lemma limsup_abs_integral_sub_eq_movingAvg {f : ℝ → ℝ} {θ : ℝ} :
    Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s|) atTop =
      Filter.limsup (fun t ↦ |movingAvg f θ t|) atTop := by
  simpa only [div_one] using
    limsup_abs_integral_sub_div_eq_movingAvg (f := f) (γ := fun _ ↦ (1 : ℝ)) (θ := θ)

/-- Equivalence between forward-shift integrals tending to $0$ and `movingAvg` tending to $0$. -/
lemma tendsto_integral_add_iff_movingAvg {f : ℝ → ℝ} {θ : ℝ} :
    Tendsto (fun t ↦ ∫ s in t..(t + θ), f s) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ movingAvg f θ t) atTop (𝓝 0) := by
  have heq : (fun t ↦ ∫ s in t..(t + θ), f s) =ᶠ[atTop] (fun t ↦ movingAvg f θ (t + θ)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [movingAvg_eq_sub f (le_add_of_nonneg_left ht), add_sub_cancel_right]
  rw [Filter.tendsto_congr' heq]
  constructor
  · intro h
    refine (h.comp (tendsto_atTop_add_const_right atTop (-θ) tendsto_id)).congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [neg_add_cancel_right]
  · intro h
    exact h.comp (tendsto_atTop_add_const_right atTop θ tendsto_id)

/-- If $0 \le \theta$ and $\limsup_{t \to \infty} |f_\theta(t)| / \gamma(t) > 0$, then
$0 < \theta$. -/
lemma pos_of_pos_limsup_abs_movingAvg_div {f γ : ℝ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hpos : 0 < Filter.limsup (fun t ↦ |movingAvg f θ t| / γ t) atTop) :
    0 < θ := by
  rcases hθ.eq_or_lt with rfl | hlt
  · exfalso
    have heq : (fun t ↦ |movingAvg f 0 t| / γ t) =ᶠ[atTop] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [movingAvg_zero f ht]
    rw [Filter.limsup_congr heq, Filter.limsup_const] at hpos
    exact lt_irrefl 0 hpos
  · exact hlt

private lemma isLittleO_iff_tendsto_div_nhds_zero {g γ : ℝ → ℝ}
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) :
    (g =o[atTop] γ) ↔ Tendsto (fun t ↦ g t / γ t) atTop (𝓝 0) := by
  have hne : ∀ᶠ t in atTop, γ t ≠ 0 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hγ_pos _ ht).ne'
  exact Asymptotics.isLittleO_iff_tendsto' (hne.mono fun _ h h0 ↦ absurd h0 h)

private lemma isLittleO_iff_tendsto_abs_div_nhds_zero {g γ : ℝ → ℝ}
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) :
    (g =o[atTop] γ) ↔ Tendsto (fun t ↦ |g t| / γ t) atTop (𝓝 0) := by
  rw [isLittleO_iff_tendsto_div_nhds_zero hγ_pos, tendsto_zero_iff_abs_tendsto_zero]
  refine Filter.tendsto_congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [abs_div, abs_of_pos (hγ_pos t ht)]

private lemma isBigO_of_isBoundedUnder_div {g γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |g t| / γ t)) :
    g =O[atTop] γ := by
  have hne : ∀ᶠ t in atTop, γ t ≠ 0 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hγ_pos _ ht).ne'
  refine (Asymptotics.isBigO_iff_isBoundedUnder_le_div hne).mpr ?_
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ((eventually_ge_atTop (0 : ℝ)).and hM).mono fun t ⟨ht, hm⟩ ↦ ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_pos (hγ_pos t ht)] using hm

private lemma isBoundedUnder_div_of_isBigO {g γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hgO : g =O[atTop] γ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |g t| / γ t) := by
  have hne : ∀ᶠ t in atTop, γ t ≠ 0 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hγ_pos _ ht).ne'
  obtain ⟨M, hM⟩ := (Asymptotics.isBigO_iff_isBoundedUnder_le_div hne).mp hgO
  refine ⟨M, ((eventually_ge_atTop (0 : ℝ)).and hM).mono fun t ⟨ht, hm⟩ ↦ ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_pos (hγ_pos t ht)] using hm

private lemma tendsto_div_zero_of_limsup_le_zero {g γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |g t| / γ t))
    (hle : Filter.limsup (fun t ↦ |g t| / γ t) atTop ≤ 0) :
    Tendsto (fun t ↦ g t / γ t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt := eventually_lt_of_limsup_lt (hle.trans_lt hε) hbdd
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and hlt)
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hγ_pos t (hT t ht).1)]
  exact (hT t ht).2

/-! ### 2. Steinhaus, Telescoping, and Dominated Convergence Infrastructure -/

private lemma steinhaus_small_lag_bound {f γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) {Δ : ℝ} (hΔ : 0 < Δ)
    (havg : ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) :
    ∃ δ > 0, δ ≤ Δ ∧ ∃ T ≥ 2 * Δ,
      ∀ ϑ ∈ Icc 0 δ, ∀ t ≥ T, |movingAvg f ϑ t| ≤ γ t + γ (t - ϑ) := by
  let P : ℕ → Set ℝ := fun m ↦ {θ ∈ Icc 0 Δ | ∀ t ≥ (m : ℝ) + Δ, |movingAvg f θ t| ≤ γ t}
  have hP_closed : ∀ m : ℕ, IsClosed (P m) := by
    intro m
    have hEq : P m = ⋂ t ∈ Ici ((m : ℝ) + Δ),
        (Icc 0 Δ ∩ (fun θ ↦ |movingAvg f θ t|) ⁻¹' Iic (γ t)) := by
      ext θ
      simp only [P, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage, mem_Iic, mem_Ici]
      exact ⟨fun ⟨hθ, ht⟩ t htm ↦ ⟨hθ, ht t htm⟩,
        fun h ↦ ⟨(h ((m : ℝ) + Δ) le_rfl).1, fun t htm ↦ (h t htm).2⟩⟩
    rw [hEq]
    refine isClosed_biInter fun t (ht : (m : ℝ) + Δ ≤ t) ↦ ?_
    have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcont : ContinuousOn (fun θ ↦ |movingAvg f θ t|) (Icc 0 Δ) :=
      (continuousOn_movingAvg_left hf ht0).abs.mono Icc_subset_Ici_self
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hP_cover : Icc 0 Δ ⊆ ⋃ m : ℕ, P m := by
    intro θ hθ
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (havg θ hθ) 1 one_pos
    let m : ℕ := Nat.ceil (max T₀ 0)
    refine mem_iUnion.mpr ⟨m, hθ, fun t ht ↦ ?_⟩
    have hmT : T₀ ≤ (m : ℝ) := (le_max_left T₀ 0).trans (Nat.le_ceil _)
    have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpos : 0 < γ t := hγ_pos t ht0
    have hlt := hT₀ t (by linarith)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_one hpos] at hlt
    exact hlt.le
  have hPm_ex : ∃ m : ℕ, 0 < volume (P m) := by
    by_contra! hzero
    have hnull : ∀ m : ℕ, volume (P m) = 0 := fun m ↦ le_antisymm (hzero m) bot_le
    have hvol0 : volume (Icc (0 : ℝ) Δ) = 0 :=
      measure_mono_null hP_cover (measure_iUnion_null hnull)
    rw [Real.volume_Icc, sub_zero] at hvol0
    exact (ENNReal.ofReal_pos.mpr hΔ).ne' hvol0
  obtain ⟨m, hPm_pos⟩ := hPm_ex
  have hPm_ne_top : volume (P m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono fun _ h ↦ h.1)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hnhds : P m - P m ∈ 𝓝 (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume (P m)
      (hP_closed m).measurableSet hPm_pos hPm_ne_top
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min (r / 2) (Δ / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hΔ)
  have hδΔ : δ ≤ Δ := (min_le_right _ _).trans (half_le_self hΔ.le)
  refine ⟨δ, hδ, hδΔ, (m : ℝ) + 2 * Δ, by linarith [Nat.cast_nonneg (α := ℝ) m],
    fun ϑ hϑ t ht ↦ ?_⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht0 : 0 ≤ t := by linarith
  rcases hϑ.1.eq_or_lt with rfl | hϑ_pos
  · rw [movingAvg_zero f ht0, abs_zero, sub_zero]
    linarith [hγ_pos t ht0]
  · have hball : ϑ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hϑ_pos]
      exact hϑ.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
    obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hsub⟩ := Set.mem_sub.mp (hr_ball hball)
    have hθ₁_eq : ϑ + θ₂ = θ₁ := by linarith
    have hsum_le : ϑ + θ₂ ≤ t := by linarith [hθ₁.1.2]
    have hadd := movingAvg_add hf hϑ.1 hθ₂.1.1 hsum_le
    rw [hθ₁_eq] at hadd
    have h1 : |movingAvg f θ₁ t| ≤ γ t := hθ₁.2 t (by linarith)
    have h2 : |movingAvg f θ₂ (t - ϑ)| ≤ γ (t - ϑ) := by
      have hϑΔ : ϑ ≤ Δ := hϑ.2.trans hδΔ
      exact hθ₂.2 (t - ϑ) (by linarith)
    have hdiff : movingAvg f ϑ t = movingAvg f θ₁ t - movingAvg f θ₂ (t - ϑ) := by linarith
    rw [hdiff]
    exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma abs_movingAvg_nat_mul_add_le {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    ∀ (n : ℕ) {t M : ℝ},
      (n : ℝ) * δ + r ≤ t →
      (∀ k < n, |movingAvg f δ (t - ((k : ℝ) * δ + r))| ≤ M) →
      |movingAvg f r t| ≤ M →
      |movingAvg f ((n : ℝ) * δ + r) t| ≤ ((n : ℝ) + 1) * M
  | 0, _, _, _, _, hbase => by simpa only [Nat.cast_zero, zero_mul, zero_add, one_mul] using hbase
  | n + 1, t, M, ht, hstep, hbase => by
    have heq : ((n + 1 : ℕ) : ℝ) * δ + r = ((n : ℝ) * δ + r) + δ := by push_cast; ring
    have hnr : 0 ≤ (n : ℝ) * δ + r := by positivity
    have hadd := movingAvg_add hf hnr hδ (heq ▸ ht)
    have hih := abs_movingAvg_nat_mul_add_le hf hδ hr n (by linarith)
      (fun k hk ↦ hstep k (hk.trans (Nat.lt_succ_self n))) hbase
    have hlast := hstep n (Nat.lt_succ_self n)
    rw [heq]
    calc |movingAvg f (((n : ℝ) * δ + r) + δ) t|
      _ = |movingAvg f ((n : ℝ) * δ + r) t + movingAvg f δ (t - ((n : ℝ) * δ + r))| := by
          rw [hadd]
      _ ≤ |movingAvg f ((n : ℝ) * δ + r) t| + |movingAvg f δ (t - ((n : ℝ) * δ + r))| :=
          abs_add_le _ _
      _ ≤ ((n : ℝ) + 1) * M + M := add_le_add hih hlast
      _ = (((n + 1 : ℕ) : ℝ) + 1) * M := by push_cast; ring

private lemma exists_eventually_abs_movingAvg_le {f γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) {Δ δ T₀ B M_γ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hB : 0 < B) (hM : 1 ≤ M_γ) (hT₀ : Δ ≤ T₀)
    (hsmall : ∀ ϑ ∈ Icc 0 δ, ∀ s ≥ T₀, |movingAvg f ϑ s| ≤ B * γ s)
    (hscale : ∃ T₁ : ℝ, ∀ t ≥ T₁, ∀ u ∈ Icc 0 Δ, γ (t - u) ≤ M_γ * γ t) :
    ∃ K > 0, ∃ T ≥ Δ, ∀ t ≥ T, ∀ θ ∈ Icc 0 Δ, |movingAvg f θ t| ≤ K * γ t := by
  obtain ⟨T₁, hT₁⟩ := hscale
  let N_max : ℕ := Nat.floor (Δ / δ)
  let K : ℝ := ((N_max : ℝ) + 1) * (B * M_γ)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, max (T₀ + Δ) T₁, le_max_of_le_left (by linarith), fun t ht θ hθ ↦ ?_⟩
  have htT₀ : T₀ + Δ ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  let n : ℕ := Nat.floor (θ / δ)
  let r : ℝ := θ - (n : ℝ) * δ
  have hθδ_nn : 0 ≤ θ / δ := div_nonneg hθ.1 hδ.le
  have hr0 : 0 ≤ r := by
    have hle : (n : ℝ) ≤ θ / δ := Nat.floor_le hθδ_nn
    have hmul := (le_div_iff₀ hδ).mp hle
    linarith
  have hrδ : r ≤ δ := by
    have hlt : θ / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one (θ / δ)
    have hmul := (div_lt_iff₀ hδ).mp hlt
    linarith
  have hn_le : n ≤ N_max := Nat.floor_mono (div_le_div_of_nonneg_right hθ.2 hδ.le)
  have hθ_eq : (n : ℝ) * δ + r = θ := by ring
  have hstep : ∀ k < n, |movingAvg f δ (t - ((k : ℝ) * δ + r))| ≤ B * M_γ * γ t := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk.le
    have hkr0 : 0 ≤ (k : ℝ) * δ + r := by positivity
    have hkrΔ : (k : ℝ) * δ + r ≤ Δ := by
      have h1 : (k : ℝ) * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hk_le hδ.le
      linarith [hθ.2]
    have hts : T₀ ≤ t - ((k : ℝ) * δ + r) := by linarith
    have hs0 : 0 ≤ t - ((k : ℝ) * δ + r) := hΔ.le.trans (hT₀.trans hts)
    calc |movingAvg f δ (t - ((k : ℝ) * δ + r))|
      _ ≤ B * γ (t - ((k : ℝ) * δ + r)) := hsmall δ ⟨hδ.le, le_rfl⟩ _ hts
      _ ≤ B * (M_γ * γ t) := mul_le_mul_of_nonneg_left (hT₁ t htT₁ _ ⟨hkr0, hkrΔ⟩) hB.le
      _ = B * M_γ * γ t := by ring
  have hbase : |movingAvg f r t| ≤ B * M_γ * γ t := by
    have h1 := hsmall r ⟨hr0, hrδ⟩ t (by linarith)
    have h2 : B * γ t ≤ B * M_γ * γ t := by
      have hpos : 0 ≤ B * γ t := mul_nonneg hB.le (hγ_pos t ht0).le
      calc B * γ t = 1 * (B * γ t) := (one_mul _).symm
        _ ≤ M_γ * (B * γ t) := mul_le_mul_of_nonneg_right hM hpos
        _ = B * M_γ * γ t := by ring
    exact h1.trans h2
  have hmain := abs_movingAvg_nat_mul_add_le hf hδ.le hr0 n (by linarith [hθ.2]) hstep hbase
  rw [hθ_eq] at hmain
  have hN_le : (n : ℝ) + 1 ≤ (N_max : ℝ) + 1 := by
    have : (n : ℝ) ≤ N_max := Nat.cast_le.mpr hn_le
    linarith
  have hBMγ_nn : 0 ≤ B * M_γ * γ t := mul_nonneg (mul_nonneg hB.le (by linarith)) (hγ_pos t ht0).le
  calc |movingAvg f θ t| ≤ ((n : ℝ) + 1) * (B * M_γ * γ t) := hmain
    _ ≤ ((N_max : ℝ) + 1) * (B * M_γ * γ t) := mul_le_mul_of_nonneg_right hN_le hBMγ_nn
    _ = K * γ t := by dsimp only [K]; ring

private lemma tendsto_I_div_of_eventually_bound {f γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) {Δ : ℝ} (hΔ : 0 < Δ)
    (havg : ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0))
    (hbdd : ∃ K > 0, ∃ T ≥ Δ, ∀ t ≥ T, ∀ θ ∈ Icc 0 Δ, |movingAvg f θ t| ≤ K * γ t) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, (f s - movingAvg f Δ s / Δ)) / γ t) atTop (𝓝 0) := by
  obtain ⟨K, _, T, _, hK_bd⟩ := hbdd
  have hdct : Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..Δ, movingAvg f θ t / γ t) atTop
      (𝓝 (∫ _ in (0 : ℝ)..Δ, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
      intervalIntegrable_const ?_
    · refine (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      have hcont : ContinuousOn (fun θ ↦ movingAvg f θ t / γ t) (uIoc 0 Δ) :=
        ((continuousOn_movingAvg_left hf ht).div_const (γ t)).mono fun _ hθ ↦ by
          rw [uIoc_of_le hΔ.le] at hθ
          exact hθ.1.le
      exact hcont.aestronglyMeasurable measurableSet_uIoc
    · refine (eventually_ge_atTop (max T 0)).mono fun t ht ↦ ae_of_all volume fun θ hθ ↦ ?_
      have htT : T ≤ t := (le_max_left _ _).trans ht
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have hθ_mem : θ ∈ Icc 0 Δ := by
        rw [uIoc_of_le hΔ.le] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hγ_pos t ht0)]
      exact (div_le_iff₀ (hγ_pos t ht0)).mpr (hK_bd t htT θ hθ_mem)
    · refine ae_of_all volume fun θ hθ ↦ havg θ ?_
      rw [uIoc_of_le hΔ.le] at hθ
      exact ⟨hθ.1.le, hθ.2⟩
  rw [intervalIntegral.integral_zero] at hdct
  have hmul := hdct.const_mul Δ⁻¹
  rw [mul_zero] at hmul
  refine hmul.congr' ((eventually_ge_atTop Δ).mono fun t ht ↦ ?_)
  have hdec := decomposition_I_ge hf hΔ ht
  dsimp only at hdec ⊢
  rw [hdec, intervalIntegral.integral_div]
  ring

private lemma integral_exp_neg_sub_le_one_on (a b : ℝ) :
    ∫ s in a..b, Real.exp (-(b - s)) ≤ 1 := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ Real.exp (-(b - r))) (Real.exp (-(b - s))) s := fun s _ ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ -(b - r)) 1 s :=
      (((hasDerivAt_const s b).fun_sub (hasDerivAt_id s)).fun_neg).congr_deriv (by ring)
    exact hd.exp.congr_deriv (mul_one _)
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-(b - s)) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  simp only [sub_self, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(b - a))]

private lemma tendsto_integral_exp_sub_div_of_nondec {g γ : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hγ : IsNondecWeight γ)
    (hg : Tendsto (fun t ↦ g t / γ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s) / γ t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  let T : ℝ := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hTT₀ : T₀ ≤ T := le_max_left _ _
  let C₀ : ℝ := ∫ s in (0 : ℝ)..T, Real.exp s * g s
  have hhead : Tendsto (fun t ↦ Real.exp (-t) * (|C₀| / γ 0)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (|C₀| / γ 0)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := hT0.trans htT
  have hγt : 0 < γ t := hγ.pos ht0
  have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg)
  have hint_all : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * g s) volume 0 t :=
    ((hcont_exp.continuousOn.mul hg_cont).mono fun _ (h : _ ∈ uIcc 0 t) ↦
      (uIcc_of_le ht0 ▸ h).1).intervalIntegrable
  have h1 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * g s) volume 0 T :=
    hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT0 htT))
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * g s) volume T t :=
    hint_all.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT0 htT) right_mem_uIcc)
  have heq_head : ∫ s in (0 : ℝ)..T, Real.exp (-(t - s)) * g s = Real.exp (-t) * C₀ := by
    have hrw : ∀ s, Real.exp (-(t - s)) * g s = Real.exp (-t) * (Real.exp s * g s) := fun s ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hrw, intervalIntegral.integral_const_mul]
    rfl
  have hsplit : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s =
      Real.exp (-t) * C₀ + ∫ s in T..t, Real.exp (-(t - s)) * g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, heq_head]
  have hhead_lt : |Real.exp (-t) * C₀| / γ t < ε / 2 := by
    have h0 := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (abs_nonneg _) hγ.pos_zero.le))] at h0
    have hle : |Real.exp (-t) * C₀| / γ t ≤ Real.exp (-t) * (|C₀| / γ 0) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) hγ.pos_zero (hγ.zero_le ht0))
        (Real.exp_pos _).le
    exact hle.trans_lt h0
  have htail_le : |∫ s in T..t, Real.exp (-(t - s)) * g s| / γ t ≤ ε / 2 := by
    have hbound : |∫ s in T..t, Real.exp (-(t - s)) * g s| ≤
        ∫ s in T..t, ((ε / 2) * γ t) * Real.exp (-(t - s)) := by
      calc |∫ s in T..t, Real.exp (-(t - s)) * g s|
        _ ≤ ∫ s in T..t, |Real.exp (-(t - s)) * g s| :=
            intervalIntegral.abs_integral_le_integral_abs htT
        _ ≤ ∫ s in T..t, ((ε / 2) * γ t) * Real.exp (-(t - s)) :=
            intervalIntegral.integral_mono_on htT h2.abs
              ((hcont_exp.intervalIntegrable T t).const_mul _) fun s hs ↦ by
                have hs0 : 0 ≤ s := hT0.trans hs.1
                have hγs : 0 < γ s := hγ.pos hs0
                have hgs := hT₀ s (hTT₀.trans hs.1)
                rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hγs, div_lt_iff₀ hγs] at hgs
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                calc Real.exp (-(t - s)) * |g s|
                  _ ≤ Real.exp (-(t - s)) * ((ε / 2) * γ s) :=
                      mul_le_mul_of_nonneg_left hgs.le (Real.exp_pos _).le
                  _ ≤ Real.exp (-(t - s)) * ((ε / 2) * γ t) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (hγ.mono hs0 ht0 hs.2) (by positivity))
                        (Real.exp_pos _).le
                  _ = ((ε / 2) * γ t) * Real.exp (-(t - s)) := by ring
    rw [intervalIntegral.integral_const_mul] at hbound
    have hint_le : ((ε / 2) * γ t) * ∫ s in T..t, Real.exp (-(t - s)) ≤ (ε / 2) * γ t :=
      mul_le_of_le_one_right (by positivity) (integral_exp_neg_sub_le_one_on T t)
    exact (div_le_iff₀ hγt).mpr (hbound.trans hint_le)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hγt, hsplit]
  calc |Real.exp (-t) * C₀ + ∫ s in T..t, Real.exp (-(t - s)) * g s| / γ t
    _ ≤ (|Real.exp (-t) * C₀| + |∫ s in T..t, Real.exp (-(t - s)) * g s|) / γ t :=
        div_le_div_of_nonneg_right (abs_add_le _ _) hγt.le
    _ = |Real.exp (-t) * C₀| / γ t + |∫ s in T..t, Real.exp (-(t - s)) * g s| / γ t :=
        add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt htail_le
    _ = ε := add_halves ε

/-! ### 3. Little-$o$ Characterisation for Finite-Lag Subexponential Weights -/

/-- Characterisation of weighted $o(\gamma)$ decay for the unit-damping scalar equation
$y'(t) = -y(t) + f(t)$, $y(0) = 0$ with a finite-lag subexponential weight $\gamma$. -/
theorem fthetay_subexponential_littleO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    List.TFAE
      [∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0),
       ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0),
       y =o[atTop] γ] := by
  have hCB : y =o[atTop] γ →
      ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0) := by
    intro hyo Δ hΔ θ hθ
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c : ℝ := ε / (2 * (3 + 2 * Δ))
    have hc : 0 < c := by positivity
    have hy_ev : ∀ᶠ t in atTop, |y t| ≤ c * γ t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), Asymptotics.isLittleO_iff.mp hyo hc]
        with t ht hle
      simpa only [Real.norm_eq_abs, abs_of_pos (hγ.pos ht)] using hle
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hy_ev
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hγ.eventually_bounds_sub Δ)
    refine ⟨max (max T₁ 0 + Δ) (max T₂ Δ), fun t ht ↦ ?_⟩
    have htT₁ : max T₁ 0 + Δ ≤ t := (le_max_left _ _).trans ht
    have htT₂ : T₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have htΔ : Δ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have ht0 : 0 ≤ t := hΔ.le.trans htΔ
    have htθ : 0 ≤ t - θ := by linarith [hθ.2]
    have havg_eq : movingAvg f θ t = y t - y (t - θ) + ∫ s in (t - θ)..t, y s := by
      simpa only [max_eq_left htθ] using hy.movingAvg_eq hθ.1 ht0
    have hyt : |y t| ≤ c * γ t := hT₁ t (by linarith [le_max_left T₁ 0])
    have hy_sub : |y (t - θ)| ≤ 2 * c * γ t :=
      (hT₁ (t - θ) (by linarith [le_max_left T₁ 0, hθ.2])).trans (by
        calc c * γ (t - θ) ≤ c * (2 * γ t) :=
              mul_le_mul_of_nonneg_left (hT₂ t htT₂ θ hθ).2 hc.le
          _ = 2 * c * γ t := by ring)
    have hint_y : IntervalIntegrable y volume (t - θ) t :=
      intervalIntegrable_of_continuousOn_Ici hy.2.continuousOn htθ ht0
    have hint_le : |∫ s in (t - θ)..t, y s| ≤ 2 * c * Δ * γ t := by
      calc |∫ s in (t - θ)..t, y s|
        _ ≤ ∫ s in (t - θ)..t, |y s| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith [hθ.1])
        _ ≤ ∫ _ in (t - θ)..t, (2 * c * γ t) :=
            intervalIntegral.integral_mono_on (by linarith [hθ.1]) hint_y.abs
              intervalIntegrable_const fun s hs ↦ by
                have hts : t - s ∈ Icc 0 Δ := ⟨by linarith [hs.2], by linarith [hs.1, hθ.2]⟩
                have hsT₁ : T₁ ≤ s := by linarith [le_max_left T₁ 0, hθ.2, hs.1]
                calc |y s| ≤ c * γ s := hT₁ s hsT₁
                  _ = c * γ (t - (t - s)) := by rw [sub_sub_cancel]
                  _ ≤ c * (2 * γ t) :=
                      mul_le_mul_of_nonneg_left (hT₂ t htT₂ (t - s) hts).2 hc.le
                  _ = 2 * c * γ t := by ring
        _ = θ * (2 * c * γ t) := by
            simp [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]; ring
        _ ≤ Δ * (2 * c * γ t) :=
            mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg (by positivity) (hγ.pos ht0).le)
        _ = 2 * c * Δ * γ t := by ring
    have hbd : |movingAvg f θ t| ≤ (ε / 2) * γ t := by
      rw [havg_eq]
      calc |y t - y (t - θ) + ∫ s in (t - θ)..t, y s|
        _ ≤ |y t - y (t - θ)| + |∫ s in (t - θ)..t, y s| := abs_add_le _ _
        _ ≤ (|y t| + |y (t - θ)|) + |∫ s in (t - θ)..t, y s| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ (c * γ t + 2 * c * γ t) + 2 * c * Δ * γ t :=
            add_le_add (add_le_add hyt hy_sub) hint_le
        _ = (3 + 2 * Δ) * c * γ t := by ring
        _ = (ε / 2) * γ t := by
            dsimp only [c]
            field_simp [(by positivity : (0 : ℝ) < 3 + 2 * Δ).ne']
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hγ.pos ht0)]
    exact ((div_le_iff₀ (hγ.pos ht0)).mpr hbd).trans_lt (half_lt_self hε)
  have hBA : (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) →
      ∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0) :=
    fun hB ↦ ⟨1, one_pos, hB 1 one_pos⟩
  have hAC : (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) →
      y =o[atTop] γ := by
    rintro ⟨Δ, hΔ, havg⟩
    obtain ⟨δ, hδ, hδΔ, T, hT, hsmall_sum⟩ :=
      steinhaus_small_lag_bound hf (fun _ ht ↦ hγ.pos ht) hΔ havg
    obtain ⟨T_sub, hT_sub⟩ := eventually_atTop.mp (hγ.eventually_bounds_sub Δ)
    have hsmall : ∀ ϑ ∈ Icc 0 δ, ∀ s ≥ max T T_sub, |movingAvg f ϑ s| ≤ 3 * γ s :=
      fun ϑ hϑ s hs ↦ (hsmall_sum ϑ hϑ s ((le_max_left _ _).trans hs)).trans (by
        linarith [(hT_sub s ((le_max_right _ _).trans hs) ϑ ⟨hϑ.1, hϑ.2.trans hδΔ⟩).2])
    have hbdd := exists_eventually_abs_movingAvg_le hf (fun _ ht ↦ hγ.pos ht) hΔ hδ
      (by norm_num) (by norm_num) (by linarith [le_max_left T T_sub]) hsmall
      ⟨T_sub, fun t ht u hu ↦ (hT_sub t ht u hu).2⟩
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (f s - movingAvg f Δ s / Δ)
    have hI_cont : ContinuousOn I (Ici 0) :=
      continuousOn_primitive_Ici (hf.sub ((continuousOn_movingAvg_right hf hΔ.le).div_const Δ))
    have hI_lim : Tendsto (fun t ↦ I t / γ t) atTop (𝓝 0) :=
      tendsto_I_div_of_eventually_bound hf (fun _ ht ↦ hγ.pos ht) hΔ havg hbdd
    have hfΔ_lim : Tendsto (fun t ↦ |movingAvg f Δ t| / γ t) atTop (𝓝 0) := by
      have h1 := (havg Δ ⟨hΔ.le, le_rfl⟩).abs
      rw [abs_zero] at h1
      refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [abs_div, abs_of_pos (hγ.pos ht)]
    have hI_abs_lim : Tendsto (fun t ↦ |I t| / γ t) atTop (𝓝 0) := by
      have h1 := hI_lim.abs
      rw [abs_zero] at h1
      refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [abs_div, abs_of_pos (hγ.pos ht)]
    have hconv_fΔ := hγ.isLittleO_integral_exp_sub one_pos
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici
        (continuousOn_movingAvg_right hf hΔ.le) le_rfl ht)
      (by simpa only [Real.norm_eq_abs] using hfΔ_lim)
    have hconv_I := hγ.isLittleO_integral_exp_sub one_pos
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici hI_cont le_rfl ht)
      (by simpa only [Real.norm_eq_abs] using hI_abs_lim)
    refine (isLittleO_iff_tendsto_abs_div_nhds_zero fun _ ht ↦ hγ.pos ht).mpr ?_
    have hsum_lim : Tendsto (fun t ↦
        Δ⁻¹ * (‖∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) • movingAvg f Δ s‖ / γ t) +
          |I t| / γ t + ‖∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) • I s‖ / γ t) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((hconv_fΔ.const_mul Δ⁻¹).add hI_abs_lim).add hconv_I
    refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      div_nonneg (abs_nonneg _) (hγ.pos ht).le) ?_ hsum_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hγt : 0 < γ t := hγ.pos ht
    have hrep := decomposition_y_rep_ave hf hy hΔ ht
    dsimp only at hrep
    change y t = Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
      I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s at hrep
    have htri : |y t| ≤ Δ⁻¹ * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| +
        |I t| + |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| := by
      rw [hrep]
      calc |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
              I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s|
        _ ≤ |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) + I t| +
              |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| := abs_sub _ _
        _ ≤ |Δ⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| + |I t| +
              |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = Δ⁻¹ * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| + |I t| +
              |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
    calc |y t| / γ t
      _ ≤ (Δ⁻¹ * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| + |I t| +
            |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s|) / γ t :=
          div_le_div_of_nonneg_right htri hγt.le
      _ = Δ⁻¹ * (‖∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) • movingAvg f Δ s‖ / γ t) +
            |I t| / γ t + ‖∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) • I s‖ / γ t := by
          simp only [neg_one_mul, smul_eq_mul, Real.norm_eq_abs]; ring
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hCB (hAC h),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAC (hBA h), .singleton _⟩⟩)
    (fun h ↦ hBA (hCB h))

/-- Existential little-$o$ equivalence from `fthetay_subexponential_littleO`. -/
lemma fthetay_subexponential_littleO_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) ↔
      y =o[atTop] γ :=
  (fthetay_subexponential_littleO hf hy hγ).out 1 3

/-- Universal little-$o$ equivalence from `fthetay_subexponential_littleO`. -/
lemma fthetay_subexponential_littleO_forall_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) ↔
      y =o[atTop] γ :=
  (fthetay_subexponential_littleO hf hy hγ).out 2 3

/-- Positive-lag integral little-$o$ equivalence from `fthetay_subexponential_littleO`. -/
lemma fthetay_subexponential_littleO_forall_pos_iff {f y γ : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hy : IsScalarUnitSol f y)
    (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∀ θ > 0, Tendsto (fun t ↦ (∫ s in (t - θ)..t, f s) / γ t) atTop (𝓝 0)) ↔
      y =o[atTop] γ := by
  constructor
  · intro h
    refine (fthetay_subexponential_littleO_iff hf hy hγ).mp ⟨1, one_pos, fun θ hθ ↦ ?_⟩
    rcases hθ.1.eq_or_lt with rfl | hpos
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      simp [movingAvg_zero f ht]
    · exact tendsto_integral_sub_div_iff_movingAvg.mp (h θ hpos)
  · intro hyo θ hθ
    exact tendsto_integral_sub_div_iff_movingAvg.mpr
      ((fthetay_subexponential_littleO_forall_iff hf hy hγ).mpr hyo θ hθ θ ⟨hθ.le, le_rfl⟩)

/-! ### 4. Little-$o$ Characterisation for Non-Decreasing Weights and `thm.detasymptoticstab` -/

/-- Characterisation of weighted $o(\gamma)$ decay for the unit-damping scalar equation
$y'(t) = -y(t) + f(t)$, $y(0) = 0$ with a positive non-decreasing weight $\gamma$. -/
theorem fthetay_monotone_littleO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0),
       ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0),
       y =o[atTop] γ] := by
  have hCB : y =o[atTop] γ →
      ∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0) := by
    intro hyo Δ hΔ θ hθ
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c : ℝ := ε / (2 * (2 + Δ))
    have hc : 0 < c := by positivity
    have hy_ev : ∀ᶠ t in atTop, |y t| ≤ c * γ t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), Asymptotics.isLittleO_iff.mp hyo hc]
        with t ht hle
      simpa only [Real.norm_eq_abs, abs_of_pos (hγ.pos ht)] using hle
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hy_ev
    refine ⟨max (max T₁ 0 + Δ) Δ, fun t ht ↦ ?_⟩
    have htT₁ : max T₁ 0 + Δ ≤ t := (le_max_left _ _).trans ht
    have htΔ : Δ ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 ≤ t := hΔ.le.trans htΔ
    have htθ : 0 ≤ t - θ := by linarith [hθ.2]
    have havg_eq : movingAvg f θ t = y t - y (t - θ) + ∫ s in (t - θ)..t, y s := by
      simpa only [max_eq_left htθ] using hy.movingAvg_eq hθ.1 ht0
    have hyt : |y t| ≤ c * γ t := hT₁ t (by linarith [le_max_left T₁ 0])
    have hy_sub : |y (t - θ)| ≤ c * γ t :=
      (hT₁ (t - θ) (by linarith [le_max_left T₁ 0, hθ.2])).trans
        (mul_le_mul_of_nonneg_left (hγ.mono htθ ht0 (sub_le_self t hθ.1)) hc.le)
    have hint_y : IntervalIntegrable y volume (t - θ) t :=
      intervalIntegrable_of_continuousOn_Ici hy.2.continuousOn htθ ht0
    have hint_le : |∫ s in (t - θ)..t, y s| ≤ c * Δ * γ t := by
      calc |∫ s in (t - θ)..t, y s|
        _ ≤ ∫ s in (t - θ)..t, |y s| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith [hθ.1])
        _ ≤ ∫ _ in (t - θ)..t, (c * γ t) :=
            intervalIntegral.integral_mono_on (by linarith [hθ.1]) hint_y.abs
              intervalIntegrable_const fun s hs ↦ by
                have hs0 : 0 ≤ s := htθ.trans hs.1
                have hsT₁ : T₁ ≤ s := by linarith [le_max_left T₁ 0, hθ.2, hs.1]
                exact (hT₁ s hsT₁).trans
                  (mul_le_mul_of_nonneg_left (hγ.mono hs0 ht0 hs.2) hc.le)
        _ = θ * (c * γ t) := by
            simp [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]; ring
        _ ≤ Δ * (c * γ t) :=
            mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg hc.le (hγ.pos ht0).le)
        _ = c * Δ * γ t := by ring
    have hbd : |movingAvg f θ t| ≤ (ε / 2) * γ t := by
      rw [havg_eq]
      calc |y t - y (t - θ) + ∫ s in (t - θ)..t, y s|
        _ ≤ |y t - y (t - θ)| + |∫ s in (t - θ)..t, y s| := abs_add_le _ _
        _ ≤ (|y t| + |y (t - θ)|) + |∫ s in (t - θ)..t, y s| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ (c * γ t + c * γ t) + c * Δ * γ t := add_le_add (add_le_add hyt hy_sub) hint_le
        _ = (2 + Δ) * c * γ t := by ring
        _ = (ε / 2) * γ t := by dsimp only [c]; field_simp [(by positivity : (0 : ℝ) < 2 + Δ).ne']
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hγ.pos ht0)]
    exact ((div_le_iff₀ (hγ.pos ht0)).mpr hbd).trans_lt (half_lt_self hε)
  have hBA : (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) →
      ∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0) :=
    fun hB ↦ ⟨1, one_pos, hB 1 one_pos⟩
  have hAC : (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) →
      y =o[atTop] γ := by
    rintro ⟨Δ, hΔ, havg⟩
    obtain ⟨δ, hδ, hδΔ, T, hT, hsmall_sum⟩ :=
      steinhaus_small_lag_bound hf (fun _ ht ↦ hγ.pos ht) hΔ havg
    have hsmall : ∀ ϑ ∈ Icc 0 δ, ∀ s ≥ T, |movingAvg f ϑ s| ≤ 2 * γ s := fun ϑ hϑ s hs ↦ by
      have hs0 : 0 ≤ s := by linarith
      have hsϑ : 0 ≤ s - ϑ := by linarith [hϑ.2.trans hδΔ]
      exact (hsmall_sum ϑ hϑ s hs).trans (by
        linarith [hγ.mono hsϑ hs0 (sub_le_self s hϑ.1)])
    have hbdd := exists_eventually_abs_movingAvg_le hf (fun _ ht ↦ hγ.pos ht) hΔ hδ
      (by norm_num) le_rfl (by linarith) hsmall ⟨Δ, fun t ht u hu ↦ by
        simpa only [one_mul] using hγ.mono (sub_nonneg.mpr (hu.2.trans ht)) (hΔ.le.trans ht)
          (sub_le_self t hu.1)⟩
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (f s - movingAvg f Δ s / Δ)
    have hI_cont : ContinuousOn I (Ici 0) :=
      continuousOn_primitive_Ici (hf.sub ((continuousOn_movingAvg_right hf hΔ.le).div_const Δ))
    have hI_lim : Tendsto (fun t ↦ I t / γ t) atTop (𝓝 0) :=
      tendsto_I_div_of_eventually_bound hf (fun _ ht ↦ hγ.pos ht) hΔ havg hbdd
    have hconv_fΔ := tendsto_integral_exp_sub_div_of_nondec
      (continuousOn_movingAvg_right hf hΔ.le) hγ (havg Δ ⟨hΔ.le, le_rfl⟩)
    have hconv_I := tendsto_integral_exp_sub_div_of_nondec hI_cont hγ hI_lim
    refine (isLittleO_iff_tendsto_div_nhds_zero fun _ ht ↦ hγ.pos ht).mpr ?_
    have hrep_lim : Tendsto (fun t ↦
        Δ⁻¹ * ((∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) / γ t) +
          I t / γ t - (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s) / γ t) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, sub_zero] using
        ((hconv_fΔ.const_mul Δ⁻¹).add hI_lim).sub hconv_I
    refine hrep_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hrep := decomposition_y_rep_ave hf hy hΔ ht
    dsimp only at hrep ⊢
    change y t = Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
      I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s at hrep
    rw [hrep]
    ring
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hCB (hAC h),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAC (hBA h), .singleton _⟩⟩)
    (fun h ↦ hBA (hCB h))

/-- Existential little-$o$ equivalence from `fthetay_monotone_littleO`. -/
lemma fthetay_monotone_littleO_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) ↔
      y =o[atTop] γ :=
  (fthetay_monotone_littleO hf hy hγ).out 1 3

/-- Universal little-$o$ equivalence from `fthetay_monotone_littleO`. -/
lemma fthetay_monotone_littleO_forall_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) ↔
      y =o[atTop] γ :=
  (fthetay_monotone_littleO hf hy hγ).out 2 3

/-- Positive-lag integral little-$o$ equivalence from `fthetay_monotone_littleO`. -/
lemma fthetay_monotone_littleO_forall_pos_iff {f y γ : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∀ θ > 0, Tendsto (fun t ↦ (∫ s in (t - θ)..t, f s) / γ t) atTop (𝓝 0)) ↔
      y =o[atTop] γ := by
  constructor
  · intro h
    refine (fthetay_monotone_littleO_iff hf hy hγ).mp ⟨1, one_pos, fun θ hθ ↦ ?_⟩
    rcases hθ.1.eq_or_lt with rfl | hpos
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      simp [movingAvg_zero f ht]
    · exact tendsto_integral_sub_div_iff_movingAvg.mp (h θ hpos)
  · intro hyo θ hθ
    exact tendsto_integral_sub_div_iff_movingAvg.mpr
      ((fthetay_monotone_littleO_forall_iff hf hy hγ).mpr hyo θ hθ θ ⟨hθ.le, le_rfl⟩)

/-- For $f \in C([0, \infty); \mathbb{R})$ and the solution $y$ of $y'(t) = -y(t) + f(t)$,
$y(0) = 0$, we have $y(t) \to 0$ as $t \to \infty$ if and only if
$\int_t^{t+\theta} f(s)\,ds \to 0$ as $t \to \infty$ for every $\theta > 0$. -/
theorem det_asymptotic_stab {f y : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) :
    Tendsto y atTop (𝓝 0) ↔ ∀ θ > 0, Tendsto (fun t ↦ ∫ s in t..(t + θ), f s) atTop (𝓝 0) := by
  have h1 : IsNondecWeight (fun _ ↦ (1 : ℝ)) := isNondecWeight_const one_pos
  have h_eq := fthetay_monotone_littleO_forall_pos_iff hf hy h1
  have hy0 : (y =o[atTop] fun _ : ℝ ↦ (1 : ℝ)) ↔ Tendsto y atTop (𝓝 0) := by
    simpa only [div_one] using isLittleO_iff_tendsto_div_nhds_zero fun _ ht ↦ h1.pos ht
  rw [hy0] at h_eq
  simp only [div_one] at h_eq
  refine h_eq.symm.trans (forall₂_congr fun θ _ ↦ ?_)
  have hsub := tendsto_integral_sub_div_iff_movingAvg (f := f) (γ := fun _ ↦ (1 : ℝ)) (θ := θ)
  simp only [div_one] at hsub
  exact hsub.trans tendsto_integral_add_iff_movingAvg.symm

/-! ### 5. Exact Limsup Characterisations -/

private lemma exact_tfae_of_char {f y γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hbigO : ∀ Δ > 0, (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      y =O[atTop] γ)
    (hlittleO_ex :
      (∃ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) ↔
        y =o[atTop] γ)
    (hlittleO_all :
      (∀ Δ > 0, ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) ↔
        y =o[atTop] γ) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       HasExactLimsup (fun t ↦ |y t| / γ t)] := by
  have hCB : HasExactLimsup (fun t ↦ |y t| / γ t) →
      ∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t := by
    intro hy_ex Δ hΔ
    have hyO : y =O[atTop] γ := isBigO_of_isBoundedUnder_div hγ_pos hy_ex.1
    obtain ⟨K, hK, hbd⟩ := (hbigO Δ hΔ).mpr hyO
    have hex_pos : ∃ θ' ∈ Ioc 0 Δ,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop := by
      by_contra! hle
      have hzero : ∀ θ ∈ Icc 0 Δ, Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0) := by
        intro θ hθ
        rcases hθ.1.eq_or_lt with rfl | hθ_pos
        · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
          simp [movingAvg_zero f ht]
        · have hls_le : Filter.limsup (fun t ↦ |movingAvg f θ t| / γ t) atTop ≤ 0 := by
            rw [← limsup_abs_integral_sub_div_eq_movingAvg]
            exact hle θ ⟨hθ_pos, hθ.2⟩
          have hbdd_θ : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |movingAvg f θ t| / γ t) :=
            ⟨K, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
              (div_le_iff₀ (hγ_pos t ht)).mpr (hbd θ hθ t ht)⟩
          exact tendsto_div_zero_of_limsup_le_zero hγ_pos hbdd_θ hls_le
      have hyo : y =o[atTop] γ := hlittleO_ex.mp ⟨Δ, hΔ, hzero⟩
      exact not_tendsto_zero_of_pos_limsup hy_ex.2
        ((isLittleO_iff_tendsto_abs_div_nhds_zero hγ_pos).mp hyo)
    obtain ⟨θ', hθ', hpos⟩ := hex_pos
    exact ⟨θ', hθ', K, hK, hpos, hbd⟩
  have hBA : (∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) →
      ∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t :=
    fun hB ↦ ⟨1, one_pos, hB 1 one_pos⟩
  have hAC : (∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) →
      HasExactLimsup (fun t ↦ |y t| / γ t) := by
    rintro ⟨Δ, hΔ, θ', hθ', K, hK, hlim, hbd⟩
    have hyO : y =O[atTop] γ := (hbigO Δ hΔ).mp ⟨K, hK, hbd⟩
    have hbdd_y : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |y t| / γ t) :=
      isBoundedUnder_div_of_isBigO hγ_pos hyO
    have hnt : ¬ Tendsto (fun t ↦ |y t| / γ t) atTop (𝓝 0) := by
      intro htend
      have hyo : y =o[atTop] γ := (isLittleO_iff_tendsto_abs_div_nhds_zero hγ_pos).mpr htend
      have havg_lim : Tendsto (fun t ↦ movingAvg f θ' t / γ t) atTop (𝓝 0) :=
        hlittleO_all.mpr hyo Δ hΔ θ' ⟨hθ'.1.le, hθ'.2⟩
      have hint_lim : Tendsto (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop (𝓝 0) := by
        have h1 := (tendsto_integral_sub_div_iff_movingAvg.mpr havg_lim).abs
        rw [abs_zero] at h1
        refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [abs_div, abs_of_pos (hγ_pos t ht)]
      rw [hint_lim.limsup_eq] at hlim
      exact lt_irrefl 0 hlim
    exact hasExactLimsup_of_bdd_not_tendsto_zero
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (abs_nonneg _) (hγ_pos t ht).le)
      hbdd_y hnt
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hCB (hAC h),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAC (hBA h), .singleton _⟩⟩)
    (fun h ↦ hBA (hCB h))

private lemma exact_forall_Icc_iff_of_forall_Ioc {f γ : ℝ → ℝ} {P : Prop}
    (hIoc : (∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔ P) :
    (∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔ P := by
  refine ⟨fun h ↦ hIoc.mp fun Δ hΔ ↦ ?_, fun h Δ hΔ ↦ ?_⟩
  · obtain ⟨θ', hθ', K, hK, hlim, hbd⟩ := h Δ hΔ
    rw [limsup_abs_integral_sub_div_eq_movingAvg] at hlim
    have hθ'_pos := pos_of_pos_limsup_abs_movingAvg_div hθ'.1 hlim
    rw [← limsup_abs_integral_sub_div_eq_movingAvg] at hlim
    exact ⟨θ', ⟨hθ'_pos, hθ'.2⟩, K, hK, hlim, hbd⟩
  · obtain ⟨θ', hθ', K, hK, hlim, hbd⟩ := hIoc.mpr h Δ hΔ
    exact ⟨θ', ⟨hθ'.1.le, hθ'.2⟩, K, hK, hlim, hbd⟩

/-- Exact weighted $\limsup \in (0, \infty)$ characterisation for finite-lag subexponential
weights $\gamma$. -/
theorem fthetay_subexponential_exact {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       HasExactLimsup (fun t ↦ |y t| / γ t)] :=
  exact_tfae_of_char (fun _ ht ↦ hγ.pos ht)
    (fun _ hΔ ↦ fthetay_subexponential_of_pos_iff_isBigO hf hy hγ hΔ)
    (fthetay_subexponential_littleO_iff hf hy hγ)
    (fthetay_subexponential_littleO_forall_iff hf hy hγ)

/-- Existential exact $\limsup$ equivalence from `fthetay_subexponential_exact`. -/
lemma fthetay_subexponential_exact_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (fthetay_subexponential_exact hf hy hγ).out 1 3

/-- Universal exact $\limsup$ equivalence from `fthetay_subexponential_exact`. -/
lemma fthetay_subexponential_exact_forall_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (fthetay_subexponential_exact hf hy hγ).out 2 3

/-- Universal exact $\limsup$ equivalence with $\theta' \in [0, \Delta]$ for finite-lag
subexponential weights $\gamma$. -/
lemma fthetay_subexponential_exact_forall_Icc_iff {f y γ : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hy : IsScalarUnitSol f y)
    (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  exact_forall_Icc_iff_of_forall_Ioc (fthetay_subexponential_exact_forall_iff hf hy hγ)

/-- Exact weighted $\limsup \in (0, \infty)$ characterisation for positive non-decreasing
weights $\gamma$. -/
theorem fthetay_monotone_exact {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       HasExactLimsup (fun t ↦ |y t| / γ t)] :=
  exact_tfae_of_char (fun _ ht ↦ hγ.pos ht)
    (fun _ hΔ ↦ fthetay_monotone_of_pos_iff_isBigO hf hy hγ hΔ)
    (fthetay_monotone_littleO_iff hf hy hγ)
    (fthetay_monotone_littleO_forall_iff hf hy hγ)

/-- Existential exact $\limsup$ equivalence from `fthetay_monotone_exact`. -/
lemma fthetay_monotone_exact_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (fthetay_monotone_exact hf hy hγ).out 1 3

/-- Universal exact $\limsup$ equivalence from `fthetay_monotone_exact`. -/
lemma fthetay_monotone_exact_forall_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (fthetay_monotone_exact hf hy hγ).out 2 3

/-- Universal exact $\limsup$ equivalence with $\theta' \in [0, \Delta]$ for positive non-decreasing
weights $\gamma$. -/
lemma fthetay_monotone_exact_forall_Icc_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
        ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  exact_forall_Icc_iff_of_forall_Ioc (fthetay_monotone_exact_forall_iff hf hy hγ)

/-- Characterisation of bounded solutions of $y'(t) = -y(t) + f(t)$, $y(0) = 0$ that do not tend
to $0$: $\limsup_{t \to \infty} |y(t)| \in (0, \infty)$. -/
theorem fthetay_monotone_exact_bdd_not_zero {f y : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) :
    (∃ θ' > 0, ∃ K > 0,
       0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s|) atTop ∧
       ∀ θ ∈ Icc 0 1, ∀ t ≥ 0, |movingAvg f θ t| ≤ K) ↔
      HasExactLimsup (fun t ↦ |y t|) := by
  have h1 : IsNondecWeight (fun _ ↦ (1 : ℝ)) := isNondecWeight_const one_pos
  constructor
  · rintro ⟨θ', hθ', K, hK, hlim, hbd⟩
    have hyO : y =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (fthetay_monotone_iff_isBigO hf hy h1).mp
        ⟨1, one_pos, K, hK, by simpa only [mul_one] using hbd⟩
    have hbdd_y : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |y t|) := by
      simpa only [div_one] using isBoundedUnder_div_of_isBigO (fun _ ht ↦ h1.pos ht) hyO
    have hnt : ¬ Tendsto (fun t ↦ |y t|) atTop (𝓝 0) := by
      intro htend
      have hyo : y =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (isLittleO_iff_tendsto_abs_div_nhds_zero fun _ ht ↦ h1.pos ht).mpr
          (by simpa only [div_one] using htend)
      have hint_lim : Tendsto (fun t ↦ ∫ s in (t - θ')..t, f s) atTop (𝓝 0) := by
        simpa only [div_one] using (fthetay_monotone_littleO_forall_pos_iff hf hy h1).mpr hyo θ' hθ'
      have habs_lim : Tendsto (fun t ↦ |∫ s in (t - θ')..t, f s|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hint_lim.abs
      rw [habs_lim.limsup_eq] at hlim
      exact lt_irrefl 0 hlim
    exact hasExactLimsup_of_bdd_not_tendsto_zero (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hbdd_y hnt
  · intro hy_ex
    have hy_ex' : HasExactLimsup (fun t ↦ |y t| / 1) := by simpa only [div_one] using hy_ex
    obtain ⟨θ', hθ', K, hK, hlim, hbd⟩ :=
      (fthetay_monotone_exact_forall_iff hf hy h1).mpr hy_ex' 1 one_pos
    simp only [div_one, mul_one] at hlim hbd
    exact ⟨θ', hθ'.1, K, hK, hlim, hbd⟩

end Papers.arxiv_2410_16421
