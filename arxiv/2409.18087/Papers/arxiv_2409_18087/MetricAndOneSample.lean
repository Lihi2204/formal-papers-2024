module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas G. Underwood, Fabien Paillusson,
   "One and two sample Dvoretzky-Kiefer-Wolfowitz-Massart type inequalities for differing
   underlying distributions", arXiv:2409.18087, https://arxiv.org/abs/2409.18087. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18087.Defs
public import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Metric Inequalities, One-Sample Bounds, and Recast DKW–Massart Inequalities

This module formalizes the one-sample Dvoretzky–Kiefer–Wolfowitz–Massart (DKWM) inequality for
differing underlying distributions, the two-sample metric triangle inequality and its probabilistic
consequence, the repaired one-sided metric inequality together with a counterexample refuting the
literal printed pairing of terms, the one-sided DKWM bounds in both signs (the lower-tail sign
proved by reflection), and the integral recastings of the two-sided and one-sided DKWM bounds in
terms of the bounding densities `mu1` and `mu2`.

All deterministic metric inequalities, the literal counterexample `lemma3_literal_false`, the
probabilistic comparison corollaries, and the integral evaluations `integral_mu1_eq`,
`setIntegral_Iic_mu1_eq`, and `integral_mu2_eq` depend only on standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2409_18087

/-! ### One-Sample Inequality for Differing Distributions -/

/-- One-sample DKW–Massart inequality for differing underlying distributions: for i.i.d. real
random variables `X : Fin n → Ω → ℝ` with common law `F` and any target measure `G`,
`P(√n |d(F_n, G) - d(F, G)| > z) ≤ 2 exp(-2 z^2)` for all `z ≥ 0`. -/
theorem prop1_one_sample_inequality
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = F)
    (hindep : iIndepFun X μ) {z : ℝ} (hz : 0 ≤ z) :
    μ.real {ω | z < Real.sqrt (n : ℝ) *
        |kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) G -
          kolmogorovSmirnovDist F G|} ≤
      2 * Real.exp (-2 * z ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hη : 0 ≤ z / Real.sqrt (n : ℝ) := div_nonneg hz hsqrt_pos.le
  have hsub :
      {ω | z < Real.sqrt (n : ℝ) *
        |kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) G -
          kolmogorovSmirnovDist F G|} ⊆
      {ω | z / Real.sqrt (n : ℝ) < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F} := by
    intro ω hω
    have h1 : z / Real.sqrt (n : ℝ) <
        |kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) G -
          kolmogorovSmirnovDist F G| :=
      (div_lt_iff₀' hsqrt_pos).mpr hω
    exact lt_of_lt_of_le h1 (abs_kolmogorovSmirnovDist_sub_le _ F G)
  have hdkw := measureReal_kolmogorovSmirnovDist_gt_le hX hmap hindep hη
  rw [Fintype.card_fin] at hdkw
  have hexp :
      -2 * (n : ℝ) * (z / Real.sqrt (n : ℝ)) ^ 2 = -2 * z ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  rw [hexp] at hdkw
  exact (measureReal_mono hsub).trans hdkw

/-- Almost-sure convergence part of Proposition 1: for i.i.d. real random variables `X : ℕ → Ω → ℝ`
with common law `F` and any target measure `G`, the empirical KS-distance `d(F_n, G)` converges
almost surely to `d(F, G)`. -/
theorem prop1_convergence_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = F)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ) G)
      atTop (𝓝 (kolmogorovSmirnovDist F G)) := by
  filter_upwards [tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap hindep] with ω hω
  rw [Metric.tendsto_atTop] at hω ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hω ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hle := abs_kolmogorovSmirnovDist_sub_le
    (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ) F G
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)] at hlt
  exact hle.trans_lt hlt

/-! ### Two-Sample Metric Triangle Inequality and Probabilistic Corollary -/

/-- Two-sample metric triangle inequality for the Kolmogorov–Smirnov distance:
`|d(Fn, Gm) - d(F, G)| ≤ d(Fn, F) + d(Gm, G)`. -/
theorem lemma1_ks_triangle (Fn Gm F G : Measure ℝ) :
    |kolmogorovSmirnovDist Fn Gm - kolmogorovSmirnovDist F G| ≤
      kolmogorovSmirnovDist Fn F + kolmogorovSmirnovDist Gm G := by
  have hupper : kolmogorovSmirnovDist Fn Gm ≤
      kolmogorovSmirnovDist Fn F + kolmogorovSmirnovDist Gm G + kolmogorovSmirnovDist F G := by
    have h1 := kolmogorovSmirnovDist_triangle Fn F Gm
    have h2 := kolmogorovSmirnovDist_triangle F G Gm
    rw [kolmogorovSmirnovDist_comm G Gm] at h2
    linarith
  have hlower : kolmogorovSmirnovDist F G ≤
      kolmogorovSmirnovDist Fn F + kolmogorovSmirnovDist Gm G + kolmogorovSmirnovDist Fn Gm := by
    have h1 := kolmogorovSmirnovDist_triangle F Fn G
    have h2 := kolmogorovSmirnovDist_triangle Fn Gm G
    rw [kolmogorovSmirnovDist_comm F Fn] at h1
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Probabilistic comparison deduced from the two-sample Kolmogorov–Smirnov triangle inequality:
`P(|d(F_n, G_m) - d(F, G)| > z) ≤ P(d(F_n, F) + d(G_m, G) > z)`. -/
theorem corollary1_two_sample_prob_inequality
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} {n m : ℕ} [NeZero n] [NeZero m]
    (X : Fin n → Ω → ℝ) (Y : Fin m → Ω → ℝ) (z : ℝ) :
    μ.real {ω | z < |kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
        kolmogorovSmirnovDist F G|} ≤
      μ.real {ω | z < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F +
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G} := by
  refine measureReal_mono fun ω hω ↦ ?_
  exact lt_of_lt_of_le hω (lemma1_ks_triangle _ _ F G)

/-! ### Repaired One-Sided Metric Inequality, Counterexample to Literal Statement, and Corollary -/

private lemma ksPos_sub_kolmogorovSmirnovDist_le (Fn Gm F G : Measure ℝ) :
    ksPos Fn Gm - kolmogorovSmirnovDist F G ≤ ksPos Fn F + ksPos G Gm := by
  rw [sub_le_iff_le_add, ksPos_le_iff]
  intro t
  have h1 : (cdf Fn t - cdf Gm t) - (cdf F t - cdf G t) =
      (cdf Fn t - cdf F t) + (cdf G t - cdf Gm t) := by ring
  have h2 : cdf F t - cdf G t ≤ kolmogorovSmirnovDist F G :=
    (le_abs_self _).trans (abs_cdf_sub_le_kolmogorovSmirnovDist F G t)
  have h3 : cdf Fn t - cdf F t ≤ ksPos Fn F := cdf_sub_le_ksPos Fn F t
  have h4 : cdf G t - cdf Gm t ≤ ksPos G Gm := cdf_sub_le_ksPos G Gm t
  linarith

private lemma kolmogorovSmirnovDist_sub_le_max_ksPos (Fn Gm F G : Measure ℝ) :
    kolmogorovSmirnovDist Fn Gm - kolmogorovSmirnovDist F G ≤
      max (ksPos Fn F + ksPos G Gm) (ksPos F Fn + ksPos Gm G) := by
  have h1 : ksPos Fn Gm - kolmogorovSmirnovDist F G ≤ ksPos Fn F + ksPos G Gm :=
    ksPos_sub_kolmogorovSmirnovDist_le Fn Gm F G
  have h2 : ksPos Gm Fn - kolmogorovSmirnovDist F G ≤ ksPos F Fn + ksPos Gm G := by
    have h := ksPos_sub_kolmogorovSmirnovDist_le Gm Fn G F
    rw [kolmogorovSmirnovDist_comm G F] at h
    linarith
  rw [kolmogorovSmirnovDist_eq_max_ksPos Fn Gm, sub_le_iff_le_add]
  refine max_le ?_ ?_
  · linarith [le_max_left (ksPos Fn F + ksPos G Gm) (ksPos F Fn + ksPos Gm G)]
  · linarith [le_max_right (ksPos Fn F + ksPos G Gm) (ksPos F Fn + ksPos Gm G)]

/-- Repaired one-sided metric inequality for the Kolmogorov–Smirnov distance:
`|d(Fn, Gm) - d(F, G)| ≤ max (ksPos Fn F + ksPos G Gm) (ksPos F Fn + ksPos Gm G)`. -/
theorem lemma3_ks_one_sided_bound (Fn Gm F G : Measure ℝ) :
    |kolmogorovSmirnovDist Fn Gm - kolmogorovSmirnovDist F G| ≤
      max (ksPos Fn F + ksPos G Gm) (ksPos F Fn + ksPos Gm G) := by
  have h1 := kolmogorovSmirnovDist_sub_le_max_ksPos Fn Gm F G
  have h2 := kolmogorovSmirnovDist_sub_le_max_ksPos F G Fn Gm
  rw [max_comm] at h2
  rw [abs_le]
  constructor <;> linarith

private lemma cdf_uniformMeasure_eq_clamp {a b : ℝ} (hab : a < b) (t : ℝ) :
    cdf (TauCeti.Probability.uniformMeasure a b) t = max 0 (min 1 ((t - a) / (b - a))) := by
  rw [TauCeti.Probability.cdf_uniformMeasure hab t]
  have hba : 0 < b - a := sub_pos.mpr hab
  split_ifs with h1 h2
  · have hle : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hba.le
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  · have hge : 1 ≤ (t - a) / (b - a) := (one_le_div hba).mpr (by linarith)
    rw [min_eq_left hge, max_eq_right zero_le_one]
  · push Not at h1 h2
    have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr h1.le) hba.le
    have h1' : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
    rw [min_eq_right h1', max_eq_right h0]

private lemma continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (cdf (TauCeti.Probability.uniformMeasure a b)) := by
  have hfun : (cdf (TauCeti.Probability.uniformMeasure a b) : ℝ → ℝ) =
      fun t ↦ max 0 (min 1 ((t - a) / (b - a))) :=
    funext (cdf_uniformMeasure_eq_clamp hab)
  rw [hfun]
  fun_prop

private lemma cdf_empirical_fin2 (u : Fin 2 → ℝ) (t : ℝ) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) t =
      (1 / 2 : ℝ) *
        ((if u 0 ≤ t then (1 : ℝ) else 0) + (if u 1 ≤ t then (1 : ℝ) else 0)) := by
  rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin,
    Fin.sum_univ_two]
  simp only [Set.indicator, Set.mem_Iic, Pi.one_apply, Nat.cast_ofNat, one_div]

/-- Disproof of the literal printed pairing in the one-sided metric lemma: there exist distinct
continuous probability distributions `F ≠ G` on `ℝ` and two-point empirical samples
`x, y : Fin 2 → ℝ` such that
`max (ksPos Fn F + ksPos Gm G) (ksPos F Fn + ksPos G Gm) < |d(Fn, Gm) - d(F, G)|`. -/
theorem lemma3_literal_false :
    ∃ (F G : Measure ℝ), IsProbabilityMeasure F ∧ IsProbabilityMeasure G ∧
      Continuous (cdf F) ∧ Continuous (cdf G) ∧ F ≠ G ∧
      ∃ (x y : Fin 2 → ℝ),
        let Fn : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype x
        let Gm : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype y
        max (ksPos Fn F + ksPos Gm G) (ksPos F Fn + ksPos G Gm) <
          |kolmogorovSmirnovDist Fn Gm - kolmogorovSmirnovDist F G| := by
  let F : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let G : Measure ℝ := TauCeti.Probability.uniformMeasure (1 / 32) (33 / 32)
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hGlt : (1 / 32 : ℝ) < 33 / 32 := by norm_num
  have hFprob : IsProbabilityMeasure F :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h01
  have hGprob : IsProbabilityMeasure G :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hGlt
  have hFcont : Continuous (cdf F) := continuous_cdf_uniformMeasure h01
  have hGcont : Continuous (cdf G) := continuous_cdf_uniformMeasure hGlt
  have hcdfF : ∀ t : ℝ, cdf F t = max 0 (min 1 t) := fun t ↦ by
    simpa [F] using cdf_uniformMeasure_eq_clamp h01 t
  have hcdfG : ∀ t : ℝ, cdf G t = max 0 (min 1 (t - 1 / 32)) := fun t ↦ by
    have h := cdf_uniformMeasure_eq_clamp hGlt t
    have hdenom : (33 / 32 : ℝ) - 1 / 32 = 1 := by norm_num
    rw [hdenom, div_one] at h
    exact h
  have hFG_ne : F ≠ G := by
    intro heq
    have hval : cdf F (1 / 2) = cdf G (1 / 2) := by rw [heq]
    rw [hcdfF, hcdfG] at hval
    norm_num at hval
  let x : Fin 2 → ℝ := ![1 / 8, 1 / 4]
  let y : Fin 2 → ℝ := ![3 / 4, 7 / 8]
  refine ⟨F, G, hFprob, hGprob, hFcont, hGcont, hFG_ne, x, y, ?_⟩
  dsimp only
  let Fn : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype x
  let Gm : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype y
  have hcdfFn : ∀ t : ℝ, cdf Fn t =
      (1 / 2 : ℝ) * ((if (1 / 8 : ℝ) ≤ t then (1 : ℝ) else 0) +
        (if (1 / 4 : ℝ) ≤ t then (1 : ℝ) else 0)) := fun t ↦ by
    have h := cdf_empirical_fin2 x t
    have hx0 : x 0 = 1 / 8 := rfl
    have hx1 : x 1 = 1 / 4 := rfl
    rw [hx0, hx1] at h
    exact h
  have hcdfGm : ∀ t : ℝ, cdf Gm t =
      (1 / 2 : ℝ) * ((if (3 / 4 : ℝ) ≤ t then (1 : ℝ) else 0) +
        (if (7 / 8 : ℝ) ≤ t then (1 : ℝ) else 0)) := fun t ↦ by
    have h := cdf_empirical_fin2 y t
    have hy0 : y 0 = 3 / 4 := rfl
    have hy1 : y 1 = 7 / 8 := rfl
    rw [hy0, hy1] at h
    exact h
  have hdFnGm : (1 : ℝ) ≤ kolmogorovSmirnovDist Fn Gm := by
    have h := abs_cdf_sub_le_kolmogorovSmirnovDist Fn Gm (1 / 2)
    rw [hcdfFn, hcdfGm] at h
    norm_num at h
    exact h
  have hdFG : kolmogorovSmirnovDist F G ≤ 1 / 32 := by
    rw [kolmogorovSmirnovDist_le_iff]
    intro t
    rw [hcdfF, hcdfG, abs_le]
    constructor <;>
      · simp only [max_def, min_def]
        split_ifs <;> linarith
  have hFnF : ksPos Fn F ≤ 3 / 4 := by
    rw [ksPos_le_iff]
    intro t
    rw [hcdfFn, hcdfF]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hGmG : ksPos Gm G ≤ 5 / 32 := by
    rw [ksPos_le_iff]
    intro t
    rw [hcdfGm, hcdfG]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hFFn : ksPos F Fn ≤ 1 / 8 := by
    rw [ksPos_le_iff]
    intro t
    rw [hcdfF, hcdfFn]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hGGm : ksPos G Gm ≤ 23 / 32 := by
    rw [ksPos_le_iff]
    intro t
    rw [hcdfG, hcdfGm]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hlhs : max (ksPos Fn F + ksPos Gm G) (ksPos F Fn + ksPos G Gm) ≤ 29 / 32 :=
    max_le (by linarith) (by linarith)
  have hrhs : (31 / 32 : ℝ) ≤ |kolmogorovSmirnovDist Fn Gm - kolmogorovSmirnovDist F G| := by
    have hsub : (31 / 32 : ℝ) ≤ kolmogorovSmirnovDist Fn Gm - kolmogorovSmirnovDist F G := by
      linarith
    exact hsub.trans (le_abs_self _)
  linarith

/-- Probabilistic comparison deduced from the repaired one-sided metric inequality:
`P(|d(F_n, G_m) - d(F, G)| > z) ≤`
`P(max (ksPos F_n F + ksPos G G_m) (ksPos F F_n + ksPos G_m G) > z)`. -/
theorem corollary2_two_sample_one_sided_prob_inequality
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} {n m : ℕ} [NeZero n] [NeZero m]
    (X : Fin n → Ω → ℝ) (Y : Fin m → Ω → ℝ) (z : ℝ) :
    μ.real {ω | z < |kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
        kolmogorovSmirnovDist F G|} ≤
      μ.real {ω | z < max
        (ksPos
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F +
          ksPos G
            (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ))
        (ksPos F
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) +
          ksPos
            (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G)} := by
  refine measureReal_mono fun ω hω ↦ ?_
  exact lt_of_lt_of_le hω (lemma3_ks_one_sided_bound _ _ F G)

/-! ### One-Sided DKW–Massart Inequalities (Both Signs) -/

/-- One-sided DKW–Massart upper-tail inequality for
`ksPos (empiricalMeasureOfFintype (X · ω)) Q`. -/
theorem measureReal_ksPos_empirical_sub_cdf_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 ≤ η)
    (hlog : Real.log 2 ≤ 2 * (Fintype.card κ : ℝ) * η ^ 2) :
    μ.real {ω | η < ksPos
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
  simpa only [ksPos_empirical_eq_sSup_empiricalCdf_sub_cdf] using
    measureReal_sSup_empiricalCdf_sub_cdf_gt_le hX hmap hindep hη hlog

private lemma ksPos_le_ksPos_neg {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ksPos Q (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ≤
      ksPos (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -x i) : Measure ℝ)
        (Q.map Neg.neg) := by
  have : IsProbabilityMeasure (Q.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  rw [ksPos_le_iff]
  intro t
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let s : ℕ → ℝ := fun k ↦ -t - ε k
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
  have hemp_neg : ∀ k : ℕ,
      cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -x i) : Measure ℝ) (s k) =
        1 - ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i) := fun k ↦ by
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply]
    have hsum :
        (∑ i : κ, (Set.Iic (s k)).indicator (1 : ℝ → ℝ) (-x i)) +
          (∑ i : κ, (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i)) =
        (Fintype.card κ : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : κ,
          (Set.Iic (s k)).indicator (1 : ℝ → ℝ) (-x i) +
            (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i) = 1 := fun i ↦ by
        by_cases h : x i < t + ε k
        · have hnot : ¬ (-x i ≤ s k) := by dsimp [s]; linarith
          simp [Set.indicator, h, hnot]
        · have hle : -x i ≤ s k := by dsimp [s]; linarith
          simp [Set.indicator, h, hle]
      simp [hterm]
    have h1 :
        ∑ i : κ, (Set.Iic (s k)).indicator (1 : ℝ → ℝ) (-x i) =
          (Fintype.card κ : ℝ) - ∑ i : κ, (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i) := by
      linarith
    rw [h1, mul_sub, inv_mul_cancel₀ hcard_ne]
  have hcdf_neg : ∀ k : ℕ,
      cdf (Q.map Neg.neg) (s k) = 1 - Q.real (Set.Iio (t + ε k)) := fun k ↦ by
    rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic]
    have hpre : Neg.neg ⁻¹' Set.Iic (s k) = (Set.Iio (t + ε k))ᶜ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_Iio, s]
      constructor <;> intro h <;> linarith
    rw [hpre, probReal_compl_eq_one_sub measurableSet_Iio]
  have hdiff : ∀ k : ℕ,
      Q.real (Set.Iio (t + ε k)) -
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i) ≤
      ksPos (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -x i) : Measure ℝ)
        (Q.map Neg.neg) := fun k ↦ by
    have h := cdf_sub_le_ksPos
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ -x i) : Measure ℝ)
      (Q.map Neg.neg) (s k)
    rw [hemp_neg k, hcdf_neg k] at h
    linarith
  have hiInter : (⋂ k : ℕ, Set.Iio (t + ε k)) = Set.Iic t := by
    ext u
    simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
    constructor
    · intro hu
      have hlim : Tendsto (fun k : ℕ ↦ t + ε k) atTop (𝓝 t) := by
        simpa only [add_zero] using tendsto_const_nhds.add hε_lim
      exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ (hu k).le)
    · intro hu k
      linarith [hε_pos k]
  have hQ_lim : Tendsto (fun k : ℕ ↦ Q.real (Set.Iio (t + ε k))) atTop (𝓝 (cdf Q t)) := by
    rw [cdf_eq_real, ← hiInter]
    have hanti : Antitone (fun k : ℕ ↦ Set.Iio (t + ε k)) := fun i j hij u hu ↦ by
      have hle : ε j ≤ ε i := by
        dsimp [ε]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact lt_of_lt_of_le hu (by linarith)
    have htend := tendsto_measure_iInter_atTop (fun k ↦ measurableSet_Iio.nullMeasurableSet)
      hanti ⟨0, measure_ne_top Q _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp htend
  have hind_ev : ∀ i : κ, ∀ᶠ k in atTop,
      (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i) =
        (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := fun i ↦ by
    by_cases hxi : x i ≤ t
    · refine Eventually.of_forall fun k ↦ ?_
      have hlt : x i < t + ε k := by linarith [hε_pos k]
      simp [Set.indicator, hxi, hlt]
    · push Not at hxi
      have hpos : 0 < x i - t := sub_pos.mpr hxi
      have hev : ∀ᶠ k in atTop, ε k < x i - t :=
        hε_lim.eventually (gt_mem_nhds hpos)
      filter_upwards [hev] with k hk
      have hnot1 : ¬ (x i < t + ε k) := by linarith
      have hnot2 : ¬ (x i ≤ t) := not_le.mpr hxi
      simp [Set.indicator, hnot1, hnot2]
  have hemp_ev : ∀ᶠ k in atTop,
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i) =
        cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t := by
    have hall : ∀ᶠ k in atTop, ∀ i : κ,
        (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i) =
          (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) :=
      Filter.eventually_all.mpr hind_ev
    filter_upwards [hall] with k hk
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hk i
  have hemp_lim : Tendsto
      (fun k : ℕ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ i : κ, (Set.Iio (t + ε k)).indicator (1 : ℝ → ℝ) (x i))
      atTop (𝓝 (cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t)) :=
    tendsto_const_nhds.congr' (hemp_ev.mono fun _ h ↦ h.symm)
  exact le_of_tendsto (hQ_lim.sub hemp_lim) (Eventually.of_forall hdiff)

/-- One-sided DKW–Massart lower-tail inequality for `ksPos Q (empiricalMeasureOfFintype (X · ω))`,
obtained from the upper-tail inequality by reflecting `X ↦ -X` and `Q ↦ Q.map Neg.neg`. -/
theorem measureReal_ksPos_cdf_sub_empirical_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 ≤ η)
    (hlog : Real.log 2 ≤ 2 * (Fintype.card κ : ℝ) * η ^ 2) :
    μ.real {ω | η < ksPos Q
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
  let Y : κ → Ω → ℝ := fun i ω ↦ -(X i ω)
  let Q' : Measure ℝ := Q.map Neg.neg
  have : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (hX i).neg
  have hmapY : ∀ i, μ.map (Y i) = Q' := fun i ↦ by
    change μ.map (Neg.neg ∘ X i) = Q.map Neg.neg
    rw [← Measure.map_map measurable_neg (hX i), hmap i]
  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hsub :
      {ω | η < ksPos Q
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)} ⊆
      {ω | η < ksPos
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω) : Measure ℝ) Q'} := by
    intro ω hω
    exact lt_of_lt_of_le hω (ksPos_le_ksPos_neg (fun i ↦ X i ω) Q)
  exact (measureReal_mono hsub).trans
    (measureReal_ksPos_empirical_sub_cdf_gt_le hY hmapY hindepY hη hlog)

/-! ### Recast DKW–Massart Integral Identities and Inequalities -/

private lemma hasDerivAt_neg_two_mul_exp (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-2 * (n : ℝ) * t ^ 2))
      (8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (n : ℝ) * t ^ 2) (-4 * (n : ℝ) * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_mul (-2 * (n : ℝ))
    convert hp using 1
    ring
  have h2 := (h1.exp).const_mul (-2 : ℝ)
  convert h2 using 1
  ring

private lemma hasDerivAt_neg_exp (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-2 * (n : ℝ) * t ^ 2)) (mu2 n x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (n : ℝ) * t ^ 2) (-4 * (n : ℝ) * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_mul (-2 * (n : ℝ))
    convert hp using 1
    ring
  have h2 := (h1.exp).neg
  rw [mu2_def]
  convert h2 using 1
  ring

private lemma two_mul_exp_dkwmThreshold {n : ℕ} (hn : 0 < n) :
    2 * Real.exp (-2 * (n : ℝ) * (dkwmThreshold n) ^ 2) = 1 := by
  have hsq : -2 * (n : ℝ) * (dkwmThreshold n) ^ 2 = -Real.log 2 := by
    linarith [two_mul_nat_mul_dkwmThreshold_sq hn]
  rw [hsq, Real.exp_neg, Real.exp_log zero_lt_two]
  norm_num

/-- Closed-form interval integral of the piecewise DKWM bounding density `mu1`:
`∫ x in 0..z, mu1 n x = max 0 (1 - 2 exp(-2 n z^2))` for `n > 0` and `z ≥ 0`. -/
theorem integral_mu1_eq {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    ∫ x in (0 : ℝ)..z, mu1 n x = max 0 (1 - 2 * Real.exp (-2 * (n : ℝ) * z ^ 2)) := by
  let c : ℝ := dkwmThreshold n
  have hc_pos : 0 < c := dkwmThreshold_pos hn
  have hc_exp : 2 * Real.exp (-2 * (n : ℝ) * c ^ 2) = 1 := two_mul_exp_dkwmThreshold hn
  have hzero_on : ∀ b : ℝ, 0 ≤ b → b ≤ c → ∫ x in (0 : ℝ)..b, mu1 n x = 0 := fun b hb0 hbc ↦ by
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 b → mu1 n x = 0 := by
      have hne : ∀ᵐ x ∂volume, x ≠ c := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with x hxc hx
      rw [Set.uIoc_of_le hb0] at hx
      exact mu1_eq_zero_of_lt (lt_of_le_of_ne (hx.2.trans hbc) hxc)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  by_cases hzc : z ≤ c
  · rw [hzero_on z hz hzc]
    have hsq : z ^ 2 ≤ c ^ 2 := by nlinarith
    have hexp_ge : Real.exp (-2 * (n : ℝ) * c ^ 2) ≤ Real.exp (-2 * (n : ℝ) * z ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    symm
    exact max_eq_left (by linarith)
  · push Not at hzc
    have hint1 : IntervalIntegrable (mu1 n) volume 0 c := by
      have hae' : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Set.uIoc 0 c)] mu1 n := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        have hne : ∀ᵐ x ∂volume, x ≠ c := by rw [ae_iff]; simp
        filter_upwards [hne] with x hxc hx
        rw [Set.uIoc_of_le hc_pos.le] at hx
        exact (mu1_eq_zero_of_lt (lt_of_le_of_ne hx.2 hxc)).symm
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae'
    have hcont_rhs : Continuous (fun x : ℝ ↦ 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2)) :=
      by fun_prop
    have heq_on : Set.EqOn (mu1 n)
        (fun x : ℝ ↦ 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2)) (Set.uIcc c z) := by
      intro x hx
      rw [Set.uIcc_of_le hzc.le] at hx
      rw [mu1_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.1 h]
    have hint2 : IntervalIntegrable (mu1 n) volume c z :=
      (hcont_rhs.intervalIntegrable c z).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr
          (Eventually.of_forall fun x hx ↦ (heq_on (Set.uIoc_subset_uIcc hx)).symm))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    rw [← hsplit, hzero_on c hc_pos.le le_rfl, zero_add]
    rw [intervalIntegral.integral_congr heq_on]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_neg_two_mul_exp n x) (hcont_rhs.intervalIntegrable c z)]
    have hsq : c ^ 2 ≤ z ^ 2 := by nlinarith
    have hexp_le : Real.exp (-2 * (n : ℝ) * z ^ 2) ≤ Real.exp (-2 * (n : ℝ) * c ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmax : max 0 (1 - 2 * Real.exp (-2 * (n : ℝ) * z ^ 2)) =
        1 - 2 * Real.exp (-2 * (n : ℝ) * z ^ 2) :=
      max_eq_right (by linarith)
    rw [hmax]
    linarith

/-- Set-integral form of `integral_mu1_eq` over `Set.Iic z`:
`∫ x in Set.Iic z, mu1 n x = if 0 ≤ z then max 0 (1 - 2 exp(-2 n z^2)) else 0`. -/
theorem setIntegral_Iic_mu1_eq {n : ℕ} (hn : 0 < n) (z : ℝ) :
    ∫ x in Set.Iic z, mu1 n x =
      if 0 ≤ z then max 0 (1 - 2 * Real.exp (-2 * (n : ℝ) * z ^ 2)) else 0 := by
  have hc_pos : 0 < dkwmThreshold n := dkwmThreshold_pos hn
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h), ← integral_mu1_eq hn hz,
      intervalIntegral.integral_of_le hz,
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx0 : x ≤ 0
    · have hmu0 : mu1 n x = 0 := mu1_eq_zero_of_lt (hx0.trans_lt hc_pos)
      have hnot : x ∉ Set.Ioc 0 z := fun h ↦ not_lt.mpr hx0 h.1
      by_cases hxz : x ≤ z
      · simp [Set.indicator, hxz, hnot, hmu0]
      · simp [Set.indicator, hxz, hnot]
    · push Not at hx0
      by_cases hxz : x ≤ z
      · simp [Set.indicator, hx0, hxz]
      · simp [Set.indicator, hxz]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    push Not at hz
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    exact mu1_eq_zero_of_lt ((hx.trans_lt hz).trans hc_pos)

/-- Recast two-sided DKW–Massart inequality in integral form:
`∫ x in 0..z, mu1 n x ≤ P(d(F_n, F) ≤ z)` for `z ≥ 0`. -/
theorem recast_dkwm_two_sided
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Measure ℝ} [IsProbabilityMeasure F] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = F)
    (hindep : iIndepFun X μ) {z : ℝ} (hz : 0 ≤ z) :
    ∫ x in (0 : ℝ)..z, mu1 n x ≤
      μ.real {ω | kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F ≤ z} := by
  rw [integral_mu1_eq (NeZero.pos n) hz]
  refine max_le measureReal_nonneg ?_
  have h := measureReal_kolmogorovSmirnovDist_le_ge hX hmap hindep hz
  simpa only [Fintype.card_fin] using h

/-- Closed-form interval integral of the smooth DKWM bounding density `mu2`:
`∫ x in 0..z, mu2 n x = 1 - exp(-2 n z^2)`. -/
theorem integral_mu2_eq (n : ℕ) (z : ℝ) :
    ∫ x in (0 : ℝ)..z, mu2 n x = 1 - Real.exp (-2 * (n : ℝ) * z ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_neg_exp n x) ((continuous_mu2 n).intervalIntegrable 0 z)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
  ring

/-- Recast one-sided DKW–Massart inequality for the upper discrepancy `ksPos F_n F`:
`∫ x in 0..z, mu2 n x ≤ P(ksPos F_n F ≤ z)` for `z ≥ dkwmThreshold n`. -/
theorem recast_dkwm_one_sided_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Measure ℝ} [IsProbabilityMeasure F] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = F)
    (hindep : iIndepFun X μ) {z : ℝ} (hz : dkwmThreshold n ≤ z) :
    ∫ x in (0 : ℝ)..z, mu2 n x ≤
      μ.real {ω | ksPos
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F ≤ z} := by
  have hz0 : 0 ≤ z := (dkwmThreshold_nonneg n).trans hz
  have hlog : Real.log 2 ≤ 2 * (Fintype.card (Fin n) : ℝ) * z ^ 2 := by
    rw [Fintype.card_fin, ← two_mul_nat_mul_dkwmThreshold_sq (NeZero.pos n)]
    have hsq : (dkwmThreshold n) ^ 2 ≤ z ^ 2 := by nlinarith [dkwmThreshold_nonneg n]
    have hn0 : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hsq hn0
  have hgt := measureReal_ksPos_empirical_sub_cdf_gt_le hX hmap hindep hz0 hlog
  rw [Fintype.card_fin] at hgt
  let S : Set Ω := {ω | z < ksPos
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_ksPos_empirical_right F).comp (measurable_pi_iff.mpr hX))
  have hcompl :
      {ω | ksPos
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F ≤ z} =
      Sᶜ := by
    ext ω
    simp [S]
  rw [integral_mu2_eq n z, hcompl, probReal_compl_eq_one_sub hSm]
  linarith

/-- Recast one-sided DKW–Massart inequality for the lower discrepancy `ksPos F F_n`:
`∫ x in 0..z, mu2 n x ≤ P(ksPos F F_n ≤ z)` for `z ≥ dkwmThreshold n`. -/
theorem recast_dkwm_one_sided_neg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Measure ℝ} [IsProbabilityMeasure F] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = F)
    (hindep : iIndepFun X μ) {z : ℝ} (hz : dkwmThreshold n ≤ z) :
    ∫ x in (0 : ℝ)..z, mu2 n x ≤
      μ.real {ω | ksPos F
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ≤ z} := by
  have hz0 : 0 ≤ z := (dkwmThreshold_nonneg n).trans hz
  have hlog : Real.log 2 ≤ 2 * (Fintype.card (Fin n) : ℝ) * z ^ 2 := by
    rw [Fintype.card_fin, ← two_mul_nat_mul_dkwmThreshold_sq (NeZero.pos n)]
    have hsq : (dkwmThreshold n) ^ 2 ≤ z ^ 2 := by nlinarith [dkwmThreshold_nonneg n]
    have hn0 : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hsq hn0
  have hgt := measureReal_ksPos_cdf_sub_empirical_gt_le hX hmap hindep hz0 hlog
  rw [Fintype.card_fin] at hgt
  let S : Set Ω := {ω | z < ksPos F
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_ksPos_empirical_left F).comp (measurable_pi_iff.mpr hX))
  have hcompl :
      {ω | ksPos F
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ≤ z} =
      Sᶜ := by
    ext ω
    simp [S]
  rw [integral_mu2_eq n z, hcompl, probReal_compl_eq_one_sub hSm]
  linarith

end Papers.arxiv_2409_18087
