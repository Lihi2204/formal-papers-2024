module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.DefectDisintegration

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.UrysohnsLemma

/-!
# Vanishing-Viscosity Limit Passage, Support Inheritance, and Compatibility

This module completes the limit passage in the continuity equation, hyperviscous momentum equation,
energy inequality, density support, and fractional Poincaré compatibility condition in Section 3
(`main.tex:523-803`) of `arXiv:2412.09590 (v1)`:
- constructs compactly supported time-tail multipliers $G(t) = \int_t^T g(\tau)\,d\tau$ and uses
  Fubini's theorem together with Du Bois-Reymond's lemma (`AEEqOfIntegralContDiff`) to pass to the
  distributional a.e.-in-$\tau$ limit in `\eqref{dmvB1}` (with $r^C = 0$) and `\eqref{dmvB2}`
  (upgrading from spatially smooth test fields `HasSmoothSpatialLift` to general `IsC1SpaceTime`
  test fields via spatial mollification);
- passes to the limit in the dissipative energy inequality `\eqref{dmvEI}` via Fatou's lemma and
  compactly supported test-function domination (`exists_weakDissipativeMeasureValuedSol_of_tight`,
  formalizing the repaired tight form of Remark 3.1);
- proves uniform lower density support inheritance (`support_lower_of_viscous_lower`,
  `\eqref{supp22}`) and derives the normalized-mean compatibility inequality
  (`compatibility_of_support_lower`, `\eqref{compatibility second}`), all under standard Lean
  axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».continuity_equation_passage`: distributional limit passage in the
  continuity equation `\eqref{dmvB1}` with vanishing concentration defect ($r^C = 0$).
- `Papers.«arxiv-2412.09590».momentum_weighted_eq_of_smoothSpace`: time-weighted hyperviscous
  momentum limit identity for spatially smooth test fields `HasSmoothSpatialLift`.

## Source correspondence

- `arXiv:2412.09590 (v1)` (`main.tex`), Section 3
  (weak-formulation limit passage in `\eqref{viscouse continuity equation}`–
  `\eqref{viscous momentum equation}`, lines 523–801).

## Formalization notes

- Source discrepancies: None in this module (the vacuum-escape counterexample to Remark 3.1 and the
  repaired tight weak-DMV existence theorem are formalized in `VanishingViscosityLimit.lean`).
-/

public section

namespace Papers.arxiv_2412_09590

open CompactlySupportedContinuousMap Filter Function MeasureTheory Metric ProbabilityTheory Set
  Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff ENNReal NNReal
  RealInnerProductSpace ZeroAtInfty

/-! ### 1. Time-tail multipliers, Fubini identity, and Du Bois-Reymond lemma on `(0, T)` -/

private lemma setIntegral_Ioo_sub_of_le' {T : ℝ} {F : ℝ → ℝ}
    (hF_int : IntegrableOn F (Ioo 0 T) volume) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ t in Ioo 0 b, F t) - (∫ t in Ioo 0 a, F t) = ∫ t in Ioo a b, F t := by
  have hii_0a : IntervalIntegrable F volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha0).mpr
      (hF_int.mono_set (Ioo_subset_Ioo_right (hab.trans hbT)))
  have hii_ab : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hF_int.mono_set (Ioo_subset_Ioo ha0 hbT))
  have hadj := intervalIntegral.integral_add_adjacent_intervals hii_0a hii_ab
  rw [intervalIntegral.integral_of_le ha0, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (ha0.trans hab),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hadj
  linarith

private lemma abs_setIntegral_Ioo_sub_le' {T M : ℝ} {F : ℝ → ℝ}
    (hF_int : IntegrableOn F (Ioo 0 T) volume)
    (hF_le : ∀ᵐ t ∂volume.restrict (Ioo 0 T), |F t| ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |(∫ t in Ioo 0 t₁, F t) - (∫ t in Ioo 0 t₂, F t)| ≤ M * |t₁ - t₂| := by
  have hord : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      |(∫ t in Ioo 0 b, F t) - (∫ t in Ioo 0 a, F t)| ≤ M * (b - a) := by
    intro a b ha hb hab
    rw [setIntegral_Ioo_sub_of_le' hF_int ha.1 hab hb.2]
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hab_int : Integrable F (volume.restrict (Ioo a b)) :=
      hF_int.mono_set (Ioo_subset_Ioo ha.1 hb.2)
    have hae_ab : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖F t‖ ≤ M := by
      simpa only [Real.norm_eq_abs] using
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.1 hb.2) hF_le
    calc |∫ t in Ioo a b, F t|
        ≤ ∫ t in Ioo a b, ‖F t‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Ioo a b, M := integral_mono_ae hab_int.norm (integrable_const M) hae_ab
      _ = M * (b - a) := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul, mul_comm]
  rcases le_total t₂ t₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord ht₂ ht₁ hle
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord ht₁ ht₂ hle

private lemma abs_clampT_sub_le {T : ℝ} (_hT : 0 ≤ T) (t₁ t₂ : ℝ) :
    |clampT T t₁ - clampT T t₂| ≤ |t₁ - t₂| := by
  have hmin : |min T t₁ - min T t₂| ≤ |t₁ - t₂| := by
    rcases le_total T t₁ with h1 | h1 <;> rcases le_total T t₂ with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2, sub_self, abs_zero, abs_nonneg, le_rfl]
    · rw [abs_le]; constructor <;> linarith [le_abs_self (t₁ - t₂), neg_abs_le (t₁ - t₂)]
    · rw [abs_le]; constructor <;> linarith [le_abs_self (t₁ - t₂), neg_abs_le (t₁ - t₂)]
  refine (?_ : |max 0 (min T t₁) - max 0 (min T t₂)| ≤ |min T t₁ - min T t₂|).trans hmin
  set a := min T t₁; set b := min T t₂
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb, sub_self, abs_zero, abs_nonneg, le_rfl]
  · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

/-- Compactly supported continuous extension of the tail integral
$t \mapsto \int_t^T g(\tau)\,d\tau$ from $[0, T]$ to $\mathbb{R}$. -/
lemma exists_timeTailCc {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ G : C_c(ℝ, ℝ), ∀ t ∈ Icc 0 T, G t = ∫ τ in Ioo t T, g τ := by
  have hg_int : IntegrableOn g (Ioo 0 T) volume :=
    hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.continuousOn.norm).bddAbove
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  have hg_le : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), |g τ| ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
      Real.norm_eq_abs _ ▸ hM ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩
  let tail : ℝ → ℝ := fun t ↦ (∫ τ in Ioo 0 T, g τ) - ∫ τ in Ioo 0 (clampT T t), g τ
  have htail_cont : Continuous tail := by
    rw [Metric.continuous_iff]
    intro t₁ ε hε
    refine ⟨ε / (M + 1), div_pos hε (by positivity), fun t₂ ht₂ ↦ ?_⟩
    rw [Real.dist_eq] at ht₂ ⊢
    have hdiff : |tail t₂ - tail t₁| =
        |(∫ τ in Ioo 0 (clampT T t₁), g τ) - ∫ τ in Ioo 0 (clampT T t₂), g τ| := by
      dsimp only [tail]; rw [show (∫ τ in Ioo 0 T, g τ) - (∫ τ in Ioo 0 (clampT T t₂), g τ) -
        ((∫ τ in Ioo 0 T, g τ) - ∫ τ in Ioo 0 (clampT T t₁), g τ) =
        (∫ τ in Ioo 0 (clampT T t₁), g τ) - ∫ τ in Ioo 0 (clampT T t₂), g τ by ring]
    rw [hdiff]
    calc |(∫ τ in Ioo 0 (clampT T t₁), g τ) - ∫ τ in Ioo 0 (clampT T t₂), g τ|
        ≤ M * |clampT T t₁ - clampT T t₂| :=
          abs_setIntegral_Ioo_sub_le' hg_int hg_le (clampT_mem_Icc hT.le t₁)
            (clampT_mem_Icc hT.le t₂)
      _ ≤ M * |t₁ - t₂| :=
          mul_le_mul_of_nonneg_left (abs_clampT_sub_le hT.le t₁ t₂) hM0
      _ ≤ (M + 1) * |t₂ - t₁| := by
          rw [abs_sub_comm t₁]; nlinarith [abs_nonneg (t₂ - t₁)]
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left ht₂ (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨θ0, hθ1, hθ2, _, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_Icc isOpen_Ioo
      (show Icc (0 : ℝ) T ⊆ Ioo (-1) (T + 1) from
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let G_c : C(ℝ, ℝ) := ⟨fun t ↦ θ0 t * tail t, θ0.continuous.mul htail_cont⟩
  have hG_supp : HasCompactSupport G_c :=
    HasCompactSupport.of_support_subset_isCompact hθ2 fun t ht ↦
      subset_tsupport θ0 fun h0 ↦ ht (by simp [G_c, h0])
  refine ⟨⟨G_c, hG_supp⟩, fun t ht ↦ ?_⟩
  change θ0 t * tail t = _
  rw [hθ1 ht, Pi.one_apply, one_mul]
  dsimp only [tail]
  rw [clampT_of_mem_Icc ht]
  exact setIntegral_Ioo_sub_of_le' hg_int ht.1 ht.2 le_rfl

private lemma isFiniteMeasure_restrict_Ioo (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Cumulative integral integrability and Fubini time-tail identity on `(0, T)`. -/
lemma integrableOn_cumul_and_fubini {T : ℝ} (_hT : 0 < T) {H : ℝ → ℝ}
    (hH : IntegrableOn H (Ioo 0 T) volume) :
    IntegrableOn (fun τ ↦ ∫ t in Ioo 0 τ, H t) (Ioo 0 T) volume ∧
    ∀ {g : ℝ → ℝ} (_hg : Continuous g) {G : C_c(ℝ, ℝ)}
      (_hG : ∀ t ∈ Icc 0 T, G t = ∫ τ in Ioo t T, g τ),
      ∫ τ in Ioo 0 T, g τ * (∫ t in Ioo 0 τ, H t) = ∫ t in Ioo 0 T, G t * H t := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ_T := isFiniteMeasure_restrict_Ioo T
  have hH_T : Integrable H μ_T := hH
  have hS_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  let K₁ : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ H p.2)
  have hK₁_int : Integrable K₁ (μ_T.prod μ_T) := (hH_T.comp_snd μ_T).indicator hS_lt
  have hslice₁ : ∀ τ ∈ Ioo 0 T, ∫ t, K₁ (τ, t) ∂μ_T = ∫ t in Ioo 0 τ, H t := fun τ hτ ↦ by
    have heq_fn : (fun t ↦ K₁ (τ, t)) = (Iio τ).indicator H :=
      funext fun t ↦ by by_cases h : t < τ <;> simp [K₁, h]
    have hset : Iio τ ∩ Ioo 0 T = Ioo 0 τ := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hτ.2⟩⟩
    rw [heq_fn, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset]
  have hcumul_int : IntegrableOn (fun τ ↦ ∫ t in Ioo 0 τ, H t) (Ioo 0 T) volume :=
    hK₁_int.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ hslice₁ τ hτ)
  refine ⟨hcumul_int, fun {g} hg {G} hG ↦ ?_⟩
  have hg_T : Integrable g μ_T := hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ g p.1 * H p.2)
  have hK_int : Integrable K (μ_T.prod μ_T) := (hg_T.mul_prod hH_T).indicator hS_lt
  have hfub1 := integral_prod K hK_int
  have hfub2 := integral_prod_symm K hK_int
  have h1 : ∫ τ, (∫ t, K (τ, t) ∂μ_T) ∂μ_T =
      ∫ τ in Ioo 0 T, g τ * (∫ t in Ioo 0 τ, H t) := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_)
    have heq_fn : (fun t ↦ K (τ, t)) = (Iio τ).indicator (fun t ↦ g τ * H t) :=
      funext fun t ↦ by by_cases h : t < τ <;> simp [K, h]
    have hset : Iio τ ∩ Ioo 0 T = Ioo 0 τ := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hτ.2⟩⟩
    dsimp only
    rw [heq_fn, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset, integral_const_mul]
  have h2 : ∫ t, (∫ τ, K (τ, t) ∂μ_T) ∂μ_T = ∫ t in Ioo 0 T, G t * H t := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    have heq_fn : (fun τ ↦ K (τ, t)) = (Ioi t).indicator (fun τ ↦ g τ * H t) :=
      funext fun τ ↦ by by_cases h : t < τ <;> simp [K, h]
    have hset : Ioi t ∩ Ioo 0 T = Ioo t T := by
      ext τ; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.1.trans h1, h2⟩⟩
    dsimp only
    rw [heq_fn, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hset, integral_mul_const, hG t (Ioo_subset_Icc_self ht)]
  rw [← h1, ← hfub1, hfub2, h2]

/-- Du Bois-Reymond lemma on `(0, T)` for integrable real functions tested against
`C_c^\infty(Ioo 0 T)`. -/
lemma ae_eq_of_forall_smooth_compactSupport_integral_eq {T : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Ioo 0 T) volume) (hf₂ : IntegrableOn f₂ (Ioo 0 T) volume)
    (heq : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 T →
      ∫ τ in Ioo 0 T, g τ * f₁ τ = ∫ τ in Ioo 0 T, g τ * f₂ τ) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T), f₁ τ = f₂ τ := by
  have hae0 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo 0 T → (f₁ τ - f₂ τ) = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf₁.sub hf₂).locallyIntegrableOn fun g hg_smooth hg_supp hg_sub ↦ ?_
    have hcompl : ∀ τ ∉ Ioo 0 T, g τ • (f₁ τ - f₂ τ) = 0 := fun τ hτ ↦ by
      have hg0 : g τ = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hτ (hg_sub hmem)
      simp [hg0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_smooth.continuous
    have hg1 : Integrable (fun τ ↦ g τ * f₁ τ) (volume.restrict (Ioo 0 T)) :=
      hf₁.bdd_mul hg_smooth.continuous.aestronglyMeasurable (Eventually.of_forall hCg)
    have hg2 : Integrable (fun τ ↦ g τ * f₂ τ) (volume.restrict (Ioo 0 T)) :=
      hf₂.bdd_mul hg_smooth.continuous.aestronglyMeasurable (Eventually.of_forall hCg)
    have hcongr : (fun τ ↦ g τ • (f₁ τ - f₂ τ)) = fun τ ↦ g τ * f₁ τ - g τ * f₂ τ :=
      funext fun _ ↦ by simp [smul_eq_mul, mul_sub]
    rw [integral_congr_ae (Eventually.of_forall (congrFun hcongr)), integral_sub_fn' hg1 hg2,
      heq g hg_smooth hg_supp hg_sub, sub_self]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (hae0.mono fun τ hτ hmem ↦ sub_eq_zero.mp (hτ hmem))

/-! ### 2. Space-time moment integrability and continuity equation passage -/

/-- Space-time $L^1((0, T) \times \mathbb{T}^d)$ integrability of viscous and Young-limit densities
and momenta. -/
lemma viscous_limit_density_momentum_integrable {d : ℕ} {T γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (_hT : 0 < T) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν) :
    (∀ k, Integrable (fun p : ℝ × PeriodicTorus d ↦ ρ k p.1 p.2)
      ((volume.restrict (Ioo 0 T)).prod volume)) ∧
    (∀ k, Integrable (fun p : ℝ × PeriodicTorus d ↦ ρ k p.1 p.2 • u k p.1 p.2)
      ((volume.restrict (Ioo 0 T)).prod volume)) ∧
    Integrable (fun p : ℝ × PeriodicTorus d ↦ youngDensity (ν p))
      ((volume.restrict (Ioo 0 T)).prod volume) ∧
    Integrable (fun p : ℝ × PeriodicTorus d ↦ youngMomentum (ν p))
      ((volume.restrict (Ioo 0 T)).prod volume) ∧
    (∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), Integrable (energyIntegrand γ) (ν p)) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T := isFiniteMeasure_restrict_Ioo T
  have : IsFiniteMeasure μ_Q := inferInstance
  have hγ1 : 0 ≤ γ - 1 := by linarith
  set M_ρ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  set M_m : ℝ := (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀
  have hMρ0 : 0 ≤ M_ρ := by positivity
  have hMm0 : 0 ≤ M_m := by positivity
  have hρ_k : ∀ k, Integrable (fun p : ℝ × PeriodicTorus d ↦ ρ k p.1 p.2) μ_Q := fun k ↦ by
    have hlint : ∫⁻ p, ‖ρ k p.1 p.2‖ₑ ∂μ_Q ≤ ENNReal.ofReal (T * M_ρ) := by
      rw [lintegral_prod (fun p ↦ ‖ρ k p.1 p.2‖ₑ) (hlim.ρ_meas k).eNorm]
      calc ∫⁻ t, (∫⁻ x, ‖ρ k t x‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal M_ρ ∂μ_T :=
            lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
              obtain ⟨_, _, _, _, hρi, hρb, _⟩ := hlim.slice_bounds k t htG
              have hnn := hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG))
              have h1 : ∫⁻ x, ‖ρ k t x‖ₑ = ENNReal.ofReal (∫ x, ρ k t x) := by
                simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn _)] using
                  (ofReal_integral_eq_lintegral_ofReal hρi (Eventually.of_forall hnn)).symm
              rw [h1]; exact ENNReal.ofReal_le_ofReal hρb)
        _ = ENNReal.ofReal (T * M_ρ) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul hMρ0, mul_comm]
    exact ⟨hlim.ρ_meas k, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  have hm_k : ∀ k, Integrable (fun p : ℝ × PeriodicTorus d ↦ ρ k p.1 p.2 • u k p.1 p.2) μ_Q :=
    fun k ↦ by
      have hm_m := continuous_smul.comp_aestronglyMeasurable
        ((hlim.ρ_meas k).prodMk (hlim.u_meas k))
      have hlint : ∫⁻ p, ‖ρ k p.1 p.2 • u k p.1 p.2‖ₑ ∂μ_Q ≤ ENNReal.ofReal (T * M_m) := by
        rw [lintegral_prod (fun p ↦ ‖ρ k p.1 p.2 • u k p.1 p.2‖ₑ) hm_m.eNorm]
        calc ∫⁻ t, (∫⁻ x, ‖ρ k t x • u k t x‖ₑ) ∂μ_T
            ≤ ∫⁻ _t, ENNReal.ofReal M_m ∂μ_T :=
              lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmi, hmb⟩ := hlim.slice_bounds k t htG
                have h1 : ∫⁻ x, ‖ρ k t x • u k t x‖ₑ =
                    ENNReal.ofReal (∫ x, ‖ρ k t x • u k t x‖) :=
                  (lintegral_congr fun _ ↦ (ofReal_norm _).symm).trans
                    (ofReal_integral_eq_lintegral_ofReal hmi.norm
                      (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
                rw [h1]; exact ENNReal.ofReal_le_ofReal hmb)
          _ = ENNReal.ofReal (T * M_m) := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                ← ENNReal.ofReal_mul hMm0, mul_comm]
      exact ⟨hm_m, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  have hae_E : ∀ᵐ p ∂μ_Q, Integrable (energyIntegrand γ) (ν p) := by
    have hm_E : Measurable (fun r : ℝ × PeriodicTorus d ↦
        ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r)) := by
      have hp : Measurable (fun q : (ℝ × PeriodicTorus d) × StateSpace d ↦
          ‖energyIntegrand γ q.2‖ₑ) :=
        ((continuous_energyIntegrand (by linarith : 0 ≤ γ)).comp continuous_snd).measurable.eNorm
      simpa only [IsYoungMeasure.toKernel_apply] using
        hp.lintegral_kernel_prod_right' (κ := hlim.young_ν.toKernel)
    have hm_s := measurableSet_lt hm_E (measurable_const (a := (⊤ : ℝ≥0∞)))
    have hae_lt : ∀ᵐ r ∂μ_Q, ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤ := by
      rw [ae_iff, show {r | ¬∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤} =
          {r | ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤}ᶜ from rfl,
        Measure.prod_apply hm_s.compl]
      exact (lintegral_congr_ae (hlim.energy_bdd_slice.mono fun t ht ↦
        (ae_iff.mp (ht.1.mono fun _ hx ↦ hx.2) :
          volume {x | ¬∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν (t, x)) < ⊤} = 0))).trans (by simp)
    exact hae_lt.mono fun _ hr ↦
      ⟨(continuous_energyIntegrand (by linarith : 0 ≤ γ)).aestronglyMeasurable, hr⟩
  have hρ_lim : Integrable (fun p : ℝ × PeriodicTorus d ↦ youngDensity (ν p)) μ_Q := by
    have hsm : StronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦ youngDensity (ν p)) := by
      rw [funext fun p ↦ youngDensity_def (ν p)]
      exact hlim.young_ν.stronglyMeasurable_youngPairing
        (continuous_stateDensity d).stronglyMeasurable
    refine ((integrable_const (1 : ℝ)).add
      (hlim.energy_integrable_prod.const_mul (γ - 1))).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hae_E] with p hpE
    have := hlim.young_ν.isProbabilityMeasure p
    have hs_nn : 0 ≤ youngDensity (ν p) := by
      rw [youngDensity_def, youngPairing_apply]; exact integral_nonneg stateDensity_nonneg
    rw [Real.norm_of_nonneg hs_nn, Pi.add_apply, youngDensity_def]
    have hpt : ∀ z : StateSpace d, stateDensity z ≤ 1 + (γ - 1) * energyIntegrand γ z := fun z ↦ by
      have hs := stateDensity_nonneg z
      have h1 : stateDensity z ≤ 1 + stateDensity z ^ γ :=
        self_le_one_add_rpow (by linarith) hs
      have h2 : stateDensity z ^ γ ≤ (γ - 1) * energyIntegrand γ z := by
        rw [energyIntegrand_def, pressurePotential_of_nonneg hs, mul_add,
          mul_div_cancel₀ _ (by linarith : γ - 1 ≠ 0)]
        have hkv0 : 0 ≤ (γ - 1) * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) :=
          mul_nonneg hγ1 (mul_nonneg (mul_nonneg (by positivity) hs) (sq_nonneg _))
        linarith
      linarith
    have hs_i : Integrable (@stateDensity d) (ν p) :=
      ((integrable_const (1 : ℝ)).add (hpE.const_mul (γ - 1))).mono'
        (continuous_stateDensity d).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (stateDensity_nonneg z)]; exact hpt z)
    calc youngPairing (ν p) stateDensity
        ≤ youngPairing (ν p) (fun z ↦ 1 + (γ - 1) * energyIntegrand γ z) :=
          youngPairing_mono_ae hs_i ((integrable_const 1).add (hpE.const_mul _))
            (Eventually.of_forall hpt)
      _ = 1 + (γ - 1) * youngPairing (ν p) (energyIntegrand γ) := by
          rw [youngPairing_add (integrable_const 1) (hpE.const_mul _), youngPairing_const,
            youngPairing_const_mul]
  have hm_lim : Integrable (fun p : ℝ × PeriodicTorus d ↦ youngMomentum (ν p)) μ_Q := by
    have hsm : StronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦ youngMomentum (ν p)) := by
      have hm : StronglyMeasurable (fun q : (ℝ × PeriodicTorus d) × StateSpace d ↦
          stateDensity q.2 • stateVel q.2) :=
        ((continuous_stateDensity d).smul
          (continuous_stateVel d)).stronglyMeasurable.comp_measurable measurable_snd
      simpa only [youngMomentum_def, youngVecPairing_def, IsYoungMeasure.toKernel_apply] using
        hm.integral_kernel_prod_right' (κ := hlim.young_ν.toKernel)
    refine ((integrable_const (1 : ℝ)).add
      (hlim.energy_integrable_prod.const_mul (max (γ - 1) 2))).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hae_E] with p hpE
    have := hlim.young_ν.isProbabilityMeasure p
    have hpt : ∀ z : StateSpace d,
        ‖stateDensity z • stateVel z‖ ≤ 1 + max (γ - 1) 2 * energyIntegrand γ z := fun z ↦ by
      rw [norm_smul, Real.norm_of_nonneg (stateDensity_nonneg z)]
      exact (self_le_one_add_rpow (one_lt_momentumExp hγ).le
        (mul_nonneg (stateDensity_nonneg z) (norm_nonneg _))).trans
        (add_le_add le_rfl (rpow_momentum_le_energyIntegrand hγ z))
    have hm_i : Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) (ν p) :=
      ((integrable_const (1 : ℝ)).add (hpE.const_mul _)).mono'
        ((continuous_stateDensity d).smul (continuous_stateVel d)).aestronglyMeasurable
        (Eventually.of_forall hpt)
    rw [Pi.add_apply, youngMomentum_def, youngVecPairing_def]
    calc ‖∫ z, stateDensity z • stateVel z ∂(ν p)‖
        ≤ ∫ z, ‖stateDensity z • stateVel z‖ ∂(ν p) := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (1 + max (γ - 1) 2 * energyIntegrand γ z) ∂(ν p) :=
          integral_mono hm_i.norm ((integrable_const 1).add (hpE.const_mul _)) hpt
      _ = 1 + max (γ - 1) 2 * youngPairing (ν p) (energyIntegrand γ) := by
          rw [integral_add (integrable_const 1) (hpE.const_mul _), integral_const, probReal_univ,
            one_smul, integral_const_mul, ← youngPairing_apply]
  exact ⟨hρ_k, hm_k, hρ_lim, hm_lim, hae_E⟩

private lemma bdd_mul_scalar_on_Q {d : ℕ} {T : ℝ}
    {w : ℝ × PeriodicTorus d → ℝ}
    (hw_m : AEStronglyMeasurable w ((volume.restrict (Ioo 0 T)).prod volume))
    {B : ℝ} (hw_bd : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), |w p| ≤ B)
    {f : ℝ × PeriodicTorus d → ℝ}
    (hf : Integrable f ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun p ↦ w p * f p) ((volume.restrict (Ioo 0 T)).prod volume) :=
  hf.bdd_mul hw_m (hw_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])

/-- Integrability of an inner product against a bounded measurable vector field on
`(0, T) × 𝕋^d`. -/
lemma bdd_inner_vec_on_Q {d : ℕ} {T : ℝ}
    {W : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hW_m : AEStronglyMeasurable W ((volume.restrict (Ioo 0 T)).prod volume))
    {B : ℝ} (hW_bd : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), ‖W p‖ ≤ B)
    {F : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod volume)) :
    Integrable (fun p ↦ ⟪W p, F p⟫) ((volume.restrict (Ioo 0 T)).prod volume) :=
  (hF.norm.const_mul (max B 0)).mono'
    ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hW_m.prodMk hF.aestronglyMeasurable))
    (hW_bd.mono fun p hp ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hp.trans (le_max_left _ _)) (norm_nonneg _)))

/-- Distributional a.e.-in-time limit passage in the continuity equation (`\eqref{dmvB1}` with
vanishing concentration defect $r^C = 0$). -/
theorem continuity_equation_passage {d : ℕ} {T lam γ E₀ : ℝ} {m : ℕ}
    {ε : ℕ → ℝ} {ρ₀ε : ℕ → PeriodicTorus d → ℝ}
    {u₀ε : ℕ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hinit_ρ : ∀ ψ : C(PeriodicTorus d, ℝ),
      Tendsto (fun k ↦ ∫ x, ρ₀ε k x * ψ x) atTop (𝓝 (∫ x, youngDensity (ν₀ x) * ψ x)))
    (hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m (ρ₀ε k) (u₀ε k) (ρ k) (u k))
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    {ψ : ℝ → PeriodicTorus d → ℝ} (hψ : IsC1SpaceTime T ψ) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      (∫ x : PeriodicTorus d, youngDensity (ν (τ, x)) * ψ τ x) -
        (∫ x : PeriodicTorus d, youngDensity (ν₀ x) * ψ 0 x) =
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (youngDensity (ν (t, x)) * spaceTimeDt T ψ t x +
          ⟪youngMomentum (ν (t, x)), torusGrad (ψ t) x⟫) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T := isFiniteMeasure_restrict_Ioo T
  have : IsFiniteMeasure μ_Q := inferInstance
  obtain ⟨hρ_k_Q, hm_k_Q, hρ_lim_Q, hm_lim_Q, _⟩ :=
    viscous_limit_density_momentum_integrable hT hγ hE₀ hlim
  have hK_comp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  have hψ_contOn : ContinuousOn (uncurry ψ) (Icc 0 T ×ˢ univ) := hψ.continuousOn
  have hdt_contOn : ContinuousOn (uncurry (spaceTimeDt T ψ)) (Icc 0 T ×ˢ univ) :=
    hψ.continuousOn_spaceTimeDt
  have hgrad_contOn : ContinuousOn (fun p : ℝ × PeriodicTorus d ↦ torusGrad (ψ p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
    have heq : (fun p : ℝ × PeriodicTorus d ↦ torusGrad (ψ p.1) p.2) =
        fun p ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ torusPartDeriv j (ψ p.1) p.2) :=
      funext fun p ↦ torusGrad_def (ψ p.1) p.2
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ hψ.continuousOn_torusPartDeriv j)
  obtain ⟨B_ψ, hB_ψ⟩ := (hK_comp.image_of_continuousOn hψ_contOn.norm).bddAbove
  obtain ⟨B_dt, hB_dt⟩ := (hK_comp.image_of_continuousOn hdt_contOn.norm).bddAbove
  obtain ⟨B_gr, hB_gr⟩ := (hK_comp.image_of_continuousOn hgrad_contOn.norm).bddAbove
  have hψ_mQ : AEStronglyMeasurable (uncurry ψ) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hψ_contOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hdt_mQ : AEStronglyMeasurable (uncurry (spaceTimeDt T ψ)) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hdt_contOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hgr_mQ : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦ torusGrad (ψ p.1) p.2) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hgrad_contOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hae_Ioo : ∀ᵐ p ∂μ_Q, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hψ_bd : ∀ᵐ p ∂μ_Q, |ψ p.1 p.2| ≤ max B_ψ 0 :=
    hae_Ioo.mono fun p hp ↦ ((Real.norm_eq_abs _).symm.trans_le
      (hB_ψ ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩)).trans (le_max_left _ _)
  have hdt_bd : ∀ᵐ p ∂μ_Q, |spaceTimeDt T ψ p.1 p.2| ≤ max B_dt 0 :=
    hae_Ioo.mono fun p hp ↦ ((Real.norm_eq_abs _).symm.trans_le
      (hB_dt ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩)).trans (le_max_left _ _)
  have hgr_bd : ∀ᵐ p ∂μ_Q, ‖torusGrad (ψ p.1) p.2‖ ≤ max B_gr 0 :=
    hae_Ioo.mono fun p hp ↦
      (hB_gr ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have hF_end_l : Integrable (fun p : ℝ × PeriodicTorus d ↦ ψ p.1 p.2 * youngDensity (ν p)) μ_Q :=
    bdd_mul_scalar_on_Q hψ_mQ hψ_bd hρ_lim_Q
  have hF_dt_l : Integrable
      (fun p : ℝ × PeriodicTorus d ↦ spaceTimeDt T ψ p.1 p.2 * youngDensity (ν p)) μ_Q :=
    bdd_mul_scalar_on_Q hdt_mQ hdt_bd hρ_lim_Q
  have hF_gr_l : Integrable
      (fun p : ℝ × PeriodicTorus d ↦ ⟪torusGrad (ψ p.1) p.2, youngMomentum (ν p)⟫) μ_Q :=
    bdd_inner_vec_on_Q hgr_mQ hgr_bd hm_lim_Q
  let H_lim : ℝ → ℝ := fun t ↦ ∫ x : PeriodicTorus d,
    (youngDensity (ν (t, x)) * spaceTimeDt T ψ t x +
      ⟪youngMomentum (ν (t, x)), torusGrad (ψ t) x⟫)
  have hH_lim_int : IntegrableOn H_lim (Ioo 0 T) volume :=
    ((int_add_fn hF_dt_l hF_gr_l).integral_prod_left).congr
      (Eventually.of_forall fun t ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [mul_comm, real_inner_comm (torusGrad _ _)]))
  obtain ⟨hRHS_int, hFub_lim⟩ := integrableOn_cumul_and_fubini hT hH_lim_int
  let LHS : ℝ → ℝ := fun τ ↦ (∫ x : PeriodicTorus d, youngDensity (ν (τ, x)) * ψ τ x) -
    ∫ x : PeriodicTorus d, youngDensity (ν₀ x) * ψ 0 x
  have hLHS_int : IntegrableOn LHS (Ioo 0 T) volume :=
    int_sub_fn ((hF_end_l.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)).integral_prod_left)
      (integrable_const _)
  refine ae_eq_of_forall_smooth_compactSupport_integral_eq hLHS_int hRHS_int
    fun g hg_sm hg_supp _ ↦ ?_
  have hg_cont : Continuous g := hg_sm.continuous
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  have hCg' : ∀ t, |g t| ≤ max Cg 0 := fun t ↦
    (Real.norm_eq_abs _ ▸ hCg t).trans (le_max_left _ _)
  obtain ⟨G_cc, hG_cc⟩ := exists_timeTailCc hT hg_cont
  let BG : ℝ := ‖G_cc.toBoundedContinuousFunction‖
  have hG_bd : ∀ t, |G_cc t| ≤ BG := fun t ↦ Real.norm_eq_abs _ ▸
    BoundedContinuousFunction.norm_coe_le_norm G_cc.toBoundedContinuousFunction t
  -- Convergence of endpoint pairing
  let w_end : ℝ × PeriodicTorus d → ℝ := fun p ↦ g p.1 * ψ p.1 p.2
  have hw_end_m : AEStronglyMeasurable w_end μ_Q :=
    (hg_cont.comp continuous_fst).aestronglyMeasurable.mul hψ_mQ
  have hw_end_bd : ∀ᵐ p ∂μ_Q, |w_end p| ≤ max Cg 0 * max B_ψ 0 :=
    hψ_bd.mono fun p hp ↦ by
      dsimp only [w_end]; rw [abs_mul]
      exact mul_le_mul (hCg' p.1) hp (abs_nonneg _) (le_max_right _ _)
  have htend_end : Tendsto (fun k ↦ ∫ τ in Ioo 0 T, g τ * ∫ x, ρ k τ x * ψ τ x) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, youngDensity (ν (τ, x)) * ψ τ x)) := by
    have h1 := hlim.density_weak w_end hw_end_m ⟨_, hw_end_bd⟩
    have hlhs : ∀ k, ∫ p, w_end p * ρ k p.1 p.2 ∂μ_Q =
        ∫ τ in Ioo 0 T, g τ * ∫ x, ρ k τ x * ψ τ x := fun k ↦ by
      rw [integral_prod _ (bdd_mul_scalar_on_Q hw_end_m hw_end_bd (hρ_k_Q k))]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
        dsimp only [w_end]
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
    have hrhs : ∫ p, w_end p * youngDensity (ν p) ∂μ_Q =
        ∫ τ in Ioo 0 T, g τ * ∫ x, youngDensity (ν (τ, x)) * ψ τ x := by
      rw [integral_prod _ (bdd_mul_scalar_on_Q hw_end_m hw_end_bd hρ_lim_Q)]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
        dsimp only [w_end]
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
    rw [← hrhs]; exact h1.congr hlhs
  -- Convergence of initial pairing
  let ψ0_c : C(PeriodicTorus d, ℝ) := ⟨ψ 0, (hψ.isC1Torus ⟨le_rfl, hT.le⟩).continuous⟩
  have htend_init : Tendsto (fun k ↦ ∫ τ in Ioo 0 T, g τ * ∫ x, ρ₀ε k x * ψ 0 x) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, youngDensity (ν₀ x) * ψ 0 x)) := by
    have h0 := (hinit_ρ ψ0_c).const_mul (∫ τ in Ioo 0 T, g τ)
    have h1 : ∫ τ in Ioo 0 T, g τ * (∫ x, youngDensity (ν₀ x) * ψ 0 x) =
        (∫ τ in Ioo 0 T, g τ) * (∫ x, youngDensity (ν₀ x) * ψ0_c x) := by
      rw [integral_mul_const]; rfl
    rw [h1]
    exact h0.congr fun k ↦ by symm; rw [integral_mul_const]; rfl
  -- Convergence of RHS time-tail integral
  let w_dt : ℝ × PeriodicTorus d → ℝ := fun p ↦ G_cc p.1 * spaceTimeDt T ψ p.1 p.2
  have hw_dt_m : AEStronglyMeasurable w_dt μ_Q :=
    (G_cc.continuous.comp continuous_fst).aestronglyMeasurable.mul hdt_mQ
  have hw_dt_bd : ∀ᵐ p ∂μ_Q, |w_dt p| ≤ BG * max B_dt 0 :=
    hdt_bd.mono fun p hp ↦ by
      dsimp only [w_dt]; rw [abs_mul]
      exact mul_le_mul (hG_bd p.1) hp (abs_nonneg _) (norm_nonneg _)
  let W_gr : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ G_cc p.1 • torusGrad (ψ p.1) p.2
  have hW_gr_m : AEStronglyMeasurable W_gr μ_Q :=
    (G_cc.continuous.comp continuous_fst).aestronglyMeasurable.smul hgr_mQ
  have hW_gr_bd : ∀ᵐ p ∂μ_Q, ‖W_gr p‖ ≤ BG * max B_gr 0 :=
    hgr_bd.mono fun p hp ↦ by
      dsimp only [W_gr]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hG_bd p.1) hp (norm_nonneg _) (norm_nonneg _)
  have htend_rhs : Tendsto (fun k ↦ ∫ τ in Ioo 0 T, g τ *
        ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          (ρ k t x * spaceTimeDt T ψ t x + ρ k t x * ⟪u k t x, torusGrad (ψ t) x⟫))
      atTop (𝓝 (∫ t in Ioo 0 T, G_cc t * H_lim t)) := by
    have h1 := (hlim.density_weak w_dt hw_dt_m ⟨_, hw_dt_bd⟩).add
      (hlim.momentum_weak W_gr hW_gr_m ⟨_, hW_gr_bd⟩)
    have hlhs : ∀ k, (∫ p, w_dt p * ρ k p.1 p.2 ∂μ_Q) +
        (∫ p, ⟪W_gr p, ρ k p.1 p.2 • u k p.1 p.2⟫ ∂μ_Q) =
        ∫ τ in Ioo 0 T, g τ * ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          (ρ k t x * spaceTimeDt T ψ t x + ρ k t x * ⟪u k t x, torusGrad (ψ t) x⟫) := fun k ↦ by
      have hi1_k := bdd_mul_scalar_on_Q hdt_mQ hdt_bd (hρ_k_Q k)
      have hi2_k := bdd_inner_vec_on_Q hgr_mQ hgr_bd (hm_k_Q k)
      let H_k : ℝ → ℝ := fun t ↦ ∫ x : PeriodicTorus d,
        (ρ k t x * spaceTimeDt T ψ t x + ρ k t x * ⟪u k t x, torusGrad (ψ t) x⟫)
      have hH_k_int : IntegrableOn H_k (Ioo 0 T) volume :=
        ((int_add_fn hi1_k hi2_k).integral_prod_left).congr
          (Eventually.of_forall fun t ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only [uncurry, H_k]
            rw [mul_comm (spaceTimeDt T ψ t x), real_inner_smul_right,
              real_inner_comm (torusGrad _ _)]))
      rw [(integrableOn_cumul_and_fubini hT hH_k_int).2 hg_cont hG_cc]
      have hg1 := bdd_mul_scalar_on_Q hw_dt_m hw_dt_bd (hρ_k_Q k)
      have hg2 := bdd_inner_vec_on_Q hW_gr_m hW_gr_bd (hm_k_Q k)
      rw [← integral_add_fn' hg1 hg2, integral_prod _ (int_add_fn hg1 hg2)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [w_dt, W_gr, H_k]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]; ring)
    have hrhs : (∫ p, w_dt p * youngDensity (ν p) ∂μ_Q) +
        (∫ p, ⟪W_gr p, youngMomentum (ν p)⟫ ∂μ_Q) =
        ∫ t in Ioo 0 T, G_cc t * H_lim t := by
      have hg1 := bdd_mul_scalar_on_Q hw_dt_m hw_dt_bd hρ_lim_Q
      have hg2 := bdd_inner_vec_on_Q hW_gr_m hW_gr_bd hm_lim_Q
      rw [← integral_add_fn' hg1 hg2, integral_prod _ (int_add_fn hg1 hg2)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [w_dt, W_gr, H_lim]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [real_inner_smul_left, real_inner_comm (torusGrad _ _)]; ring)
    rw [← hrhs]; exact h1.congr hlhs
  have hvisc_eq : ∀ k,
      (∫ τ in Ioo 0 T, g τ * ∫ x, ρ k τ x * ψ τ x) -
        (∫ τ in Ioo 0 T, g τ * ∫ x, ρ₀ε k x * ψ 0 x) =
      ∫ τ in Ioo 0 T, g τ * ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (ρ k t x * spaceTimeDt T ψ t x + ρ k t x * ⟪u k t x, torusGrad (ψ t) x⟫) := fun k ↦ by
    have hk_end : Integrable (fun τ ↦ g τ * ∫ x, ρ k τ x * ψ τ x) μ_T :=
      ((bdd_mul_scalar_on_Q hw_end_m hw_end_bd (hρ_k_Q k)).integral_prod_left).congr
        (Eventually.of_forall fun τ ↦ by
          dsimp only [w_end]
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
    have hk_init : Integrable (fun τ ↦ g τ * ∫ x, ρ₀ε k x * ψ 0 x) μ_T :=
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _
    rw [← integral_sub_fn' hk_end hk_init]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_)
    dsimp only
    rw [← mul_sub, (hsol k).continuity_eq ψ hψ τ (Ioo_subset_Icc_self hτ)]
  have hlim_eq : (∫ τ in Ioo 0 T, g τ * ∫ x, youngDensity (ν (τ, x)) * ψ τ x) -
      (∫ τ in Ioo 0 T, g τ * ∫ x, youngDensity (ν₀ x) * ψ 0 x) =
      ∫ t in Ioo 0 T, G_cc t * H_lim t :=
    tendsto_nhds_unique (htend_end.sub htend_init) (htend_rhs.congr fun k ↦ (hvisc_eq k).symm)
  have hlhs_split : ∫ τ in Ioo 0 T, g τ * LHS τ =
      (∫ τ in Ioo 0 T, g τ * ∫ x, youngDensity (ν (τ, x)) * ψ τ x) -
        (∫ τ in Ioo 0 T, g τ * ∫ x, youngDensity (ν₀ x) * ψ 0 x) := by
    have h1 : Integrable (fun τ ↦ g τ * ∫ x, youngDensity (ν (τ, x)) * ψ τ x) μ_T :=
      ((hF_end_l.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)).integral_prod_left).bdd_mul
        hg_cont.aestronglyMeasurable (Eventually.of_forall hCg)
    have h2 : Integrable (fun τ ↦ g τ * ∫ x, youngDensity (ν₀ x) * ψ 0 x) μ_T :=
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _
    rw [← integral_sub_fn' h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun τ ↦ by dsimp only [LHS]; ring)
  rw [hlhs_split, hlim_eq, ← hFub_lim hg_cont hG_cc]

/-! ### 3. Momentum equation limit passage (`rM`, `ξ = d^2 * (γ + 3)`) -/

private lemma torusPartDeriv_sub' {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f g : PeriodicTorus d → E} (hf : IsC1Torus f) (hg : IsC1Torus g)
    (x : PeriodicTorus d) :
    torusPartDeriv j (fun z ↦ f z - g z) x = torusPartDeriv j f x - torusPartDeriv j g x := by
  have hd := ((hf.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt.sub
    (hg.differentiable_torusLift (torusCenteredRep x)).hasFDerivAt).fderiv
  have hl : torusLift (fun z ↦ f z - g z) = torusLift f - torusLift g := by
    ext y; simp [torusLift_apply]
  rw [torusPartDeriv_def, hl, hd]; simp [torusPartDeriv_def]

/-- Linearity of `momentumDefectPairing` under subtraction of `IsC1Torus` vector fields. -/
lemma momentumDefectPairing_sub' {d : ℕ}
    (rM : Fin d → Fin d → SignedMeasure (PeriodicTorus d))
    {φ₁ φ₂ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsC1Torus φ₁) (h₂ : IsC1Torus φ₂) :
    momentumDefectPairing rM (fun x ↦ φ₁ x - φ₂ x) =
      momentumDefectPairing rM φ₁ - momentumDefectPairing rM φ₂ := by
  simp only [momentumDefectPairing_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (fun x ↦ torusPartDeriv j (fun z ↦ φ₁ z - φ₂ z) x i) =
      fun x ↦ torusPartDeriv j φ₁ x i - torusPartDeriv j φ₂ x i :=
    funext fun x ↦ by rw [torusPartDeriv_sub' j h₁ h₂ x, PiLp.sub_apply]
  rw [hsub]
  exact signedIntegral_sub_fun (rM i j)
    ((EuclideanSpace.proj i).continuous.comp (h₁.continuous_torusPartDeriv j))
    ((EuclideanSpace.proj i).continuous.comp (h₂.continuous_torusPartDeriv j))

/-- Upper bound on `torusC1Norm` from uniform bounds on values and first partial derivatives. -/
lemma torusC1Norm_le_of_bounds {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicTorus d → E} {δ : ℝ} (_hδ : 0 ≤ δ)
    (h0 : ∀ x, ‖f x‖ ≤ δ) (h1 : ∀ (j : Fin d) (x : PeriodicTorus d), ‖torusPartDeriv j f x‖ ≤ δ) :
    torusC1Norm f ≤ (1 + (d : ℝ)) * δ := by
  rw [torusC1Norm_def]
  have hs0 : sSup (range fun x ↦ ‖f x‖) ≤ δ := by
    refine csSup_le ⟨‖f 0‖, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩; exact h0 x
  have hs1 : ∑ j : Fin d, sSup (range fun x ↦ ‖torusPartDeriv j f x‖) ≤ (d : ℝ) * δ := by
    calc ∑ j : Fin d, sSup (range fun x ↦ ‖torusPartDeriv j f x‖)
        ≤ ∑ _j : Fin d, δ := Finset.sum_le_sum fun j _ ↦ by
          refine csSup_le ⟨‖torusPartDeriv j f 0‖, 0, rfl⟩ ?_
          rintro _ ⟨x, rfl⟩; exact h1 j x
      _ = (d : ℝ) * δ := by simp
  linarith

/-- Space-time integrability of the Young convective and pressure pairings for `IsC1SpaceTime`
test fields. -/
lemma convective_pressure_integrable_Q {d : ℕ} {T γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1SpaceTime T φ) :
    Integrable (fun p : ℝ × PeriodicTorus d ↦
      youngPairing (ν p)
        (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫))
      ((volume.restrict (Ioo 0 T)).prod volume) ∧
    Integrable (fun p : ℝ × PeriodicTorus d ↦
      youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) * torusDiv (φ p.1) p.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  obtain ⟨_, _, _, _, hae_E⟩ := viscous_limit_density_momentum_integrable hT hγ hE₀ hlim
  obtain ⟨M_φ, hMφ0, hMφ⟩ := hφ.torusC1Norm_bdd hT.le
  have hae_Ioo : ∀ᵐ p ∂μ_Q, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have h1 : Integrable (fun p : ℝ × PeriodicTorus d ↦
      youngPairing (ν p)
        (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫)) μ_Q := by
    let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
    have hsm_sum : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦
        ∑ j : Fin d, ∑ i : Fin d, torusPartDeriv j (φ p.1) p.2 i *
          youngPairing (ν p) (fun z ↦ stateDensity z * (stateVel z j * stateVel z i))) μ_Q := by
      have haux : ∀ s : Finset (Fin d × Fin d), AEStronglyMeasurable
          (fun p : ℝ × PeriodicTorus d ↦ ∑ q ∈ s, torusPartDeriv q.1 (φ p.1) p.2 q.2 *
            youngPairing (ν p) (fun z ↦ stateDensity z * (stateVel z q.1 * stateVel z q.2))) μ_Q :=
        fun s ↦ by
          refine Finset.induction_on s (by simpa using aestronglyMeasurable_const)
            fun q s hq ih ↦ ?_
          simp_rw [Finset.sum_insert hq]
          have hpd_m : AEStronglyMeasurable
              (fun p : ℝ × PeriodicTorus d ↦ torusPartDeriv q.1 (φ p.1) p.2 q.2) μ_Q := by
            dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
            exact (((projL q.2).continuous.comp_continuousOn
              (hφ.continuousOn_torusPartDeriv q.1)).aestronglyMeasurable
                (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
                (prod_mono Ioo_subset_Icc_self Subset.rfl)
          have hyp_sm := hlim.young_ν.stronglyMeasurable_youngPairing
            ((continuous_stateDensity d).mul
              (((projL q.1).continuous.comp (continuous_stateVel d)).mul
                ((projL q.2).continuous.comp (continuous_stateVel d)))).stronglyMeasurable
          exact (hpd_m.mul hyp_sm.aestronglyMeasurable).add ih
      exact (haux Finset.univ).congr (Eventually.of_forall fun p ↦ by
        dsimp only; rw [Fintype.sum_prod_type])
    have hm_c : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦
        youngPairing (ν p) (fun z ↦
          stateDensity z * ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫)) μ_Q := by
      refine hsm_sum.congr (hae_E.mono fun p hpE ↦ ?_)
      have := hlim.young_ν.isProbabilityMeasure p
      have hji : ∀ j i : Fin d, Integrable
          (fun z : StateSpace d ↦ torusPartDeriv j (φ p.1) p.2 i *
            (stateDensity z * (stateVel z j * stateVel z i))) (ν p) := fun j i ↦ by
        have hkv : Integrable (fun z : StateSpace d ↦ stateDensity z * ‖stateVel z‖ ^ 2) (ν p) :=
          (hpE.const_mul 2).mono'
            ((continuous_stateDensity d).mul
              ((continuous_stateVel d).norm.pow 2)).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)),
                energyIntegrand_def]
              linarith [pressurePotential_nonneg (by linarith : 1 < γ) (stateDensity z)])
        exact (hkv.const_mul |torusPartDeriv j (φ p.1) p.2 i|).mono'
          (continuous_const.mul ((continuous_stateDensity d).mul
            (((projL j).continuous.comp (continuous_stateVel d)).mul
              ((projL i).continuous.comp (continuous_stateVel d))))).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (stateDensity_nonneg z), abs_mul]
            have hj := PiLp.norm_apply_le (stateVel z) j
            have hi := PiLp.norm_apply_le (stateVel z) i
            simp only [Real.norm_eq_abs] at hj hi
            have hij : |stateVel z j| * |stateVel z i| ≤ ‖stateVel z‖ ^ 2 := by
              nlinarith [abs_nonneg (stateVel z j), abs_nonneg (stateVel z i)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hij (stateDensity_nonneg z)) (abs_nonneg _))
      have hsum_j_int : ∀ (j : Fin d) (s : Finset (Fin d)), Integrable
          (fun z : StateSpace d ↦ ∑ i ∈ s, torusPartDeriv j (φ p.1) p.2 i *
            (stateDensity z * (stateVel z j * stateVel z i))) (ν p) := fun j s ↦
        Finset.induction_on s (integrable_zero _ _ _) fun i s hi ih ↦ by
          simp_rw [Finset.sum_insert hi]; exact int_add_fn (hji j i) ih
      have heq_s : ∀ j : Fin d,
          (∑ i : Fin d, torusPartDeriv j (φ p.1) p.2 i *
            youngPairing (ν p) (fun z ↦ stateDensity z * (stateVel z j * stateVel z i))) =
          ∫ z, (∑ i : Fin d, torusPartDeriv j (φ p.1) p.2 i *
            (stateDensity z * (stateVel z j * stateVel z i))) ∂(ν p) := fun j ↦ by
        simp_rw [youngPairing_apply, ← integral_const_mul]
        exact (integral_finsetSum Finset.univ fun i _ ↦ hji j i).symm
      dsimp only
      simp_rw [heq_s]
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hsum_j_int j Finset.univ, youngPairing_apply]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [torusConvDeriv_def, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine (hlim.energy_integrable_prod.const_mul (2 * M_φ)).mono' hm_c ?_
    filter_upwards [hae_E, hae_Ioo] with p hpE hpIoo
    have := hlim.young_ν.isProbabilityMeasure p
    have ht_cc := Ioo_subset_Icc_self hpIoo
    have hc1 := hφ.isC1Torus ht_cc
    have hpt : ∀ z : StateSpace d,
        |stateDensity z * ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫| ≤
          (2 * M_φ) * energyIntegrand γ z := fun z ↦ by
      rw [abs_mul, abs_of_nonneg (stateDensity_nonneg z)]
      have hcs := (abs_real_inner_le_norm (torusConvDeriv (φ p.1) p.2 (stateVel z))
        (stateVel z)).trans
          (mul_le_mul_of_nonneg_right (norm_torusConvDeriv_le hc1 p.2 (stateVel z))
            (norm_nonneg (stateVel z)))
      have hle1 : torusC1Norm (φ p.1) * ‖stateVel z‖ * ‖stateVel z‖ ≤
          M_φ * ‖stateVel z‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hMφ p.1 ht_cc) (sq_nonneg ‖stateVel z‖)
        linarith [show torusC1Norm (φ p.1) * ‖stateVel z‖ * ‖stateVel z‖ =
          torusC1Norm (φ p.1) * ‖stateVel z‖ ^ 2 by ring]
      have hle2 := mul_le_mul_of_nonneg_left (hcs.trans hle1) (stateDensity_nonneg z)
      rw [energyIntegrand_def]
      have hp0 := pressurePotential_nonneg (by linarith : 1 < γ) (stateDensity z)
      have h1 : stateDensity z * (M_φ * ‖stateVel z‖ ^ 2) =
          (2 * M_φ) * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) := by ring
      linarith [hle2, mul_nonneg (mul_nonneg zero_le_two hMφ0) hp0]
    have hconv_cont : Continuous
        (fun z : StateSpace d ↦ torusConvDeriv (φ p.1) p.2 (stateVel z)) := by
      have haux : ∀ s : Finset (Fin d), Continuous
          (fun z : StateSpace d ↦ ∑ j ∈ s, stateVel z j • torusPartDeriv j (φ p.1) p.2) :=
        fun s ↦ Finset.induction_on s continuous_const fun j s hj ih ↦ by
          simp_rw [Finset.sum_insert hj]
          exact (((EuclideanSpace.proj j).continuous.comp (continuous_stateVel d)).smul
            continuous_const).add ih
      simpa only [torusConvDeriv_def] using haux Finset.univ
    have hi_z : Integrable
        (fun z : StateSpace d ↦
          stateDensity z * ⟪torusConvDeriv (φ p.1) p.2 (stateVel z), stateVel z⟫) (ν p) :=
      (hpE.const_mul (2 * M_φ)).mono'
        ((continuous_stateDensity d).mul
          ((continuous_inner (𝕜 := ℝ)).comp
            (hconv_cont.prodMk (continuous_stateVel d)))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hpt z)
    rw [Real.norm_eq_abs, youngPairing_apply]
    exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((integral_mono hi_z.norm (hpE.const_mul (2 * M_φ)) fun z ↦ by
        rw [Real.norm_eq_abs]; exact hpt z).trans_eq
        (by rw [integral_const_mul, ← youngPairing_apply]))
  have h2 : Integrable (fun p : ℝ × PeriodicTorus d ↦
      youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) * torusDiv (φ p.1) p.2) μ_Q := by
    have hdiv_m : AEStronglyMeasurable
        (fun p : ℝ × PeriodicTorus d ↦ torusDiv (φ p.1) p.2) μ_Q := by
      have haux : ∀ s : Finset (Fin d), AEStronglyMeasurable
          (fun p : ℝ × PeriodicTorus d ↦ ∑ i ∈ s, torusPartDeriv i (φ p.1) p.2 i) μ_Q := fun s ↦ by
        refine Finset.induction_on s (by simpa using aestronglyMeasurable_const)
          fun i s hi ih ↦ ?_
        simp_rw [Finset.sum_insert hi]
        have hi_m : AEStronglyMeasurable
            (fun p : ℝ × PeriodicTorus d ↦ torusPartDeriv i (φ p.1) p.2 i) μ_Q := by
          dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
          exact (((EuclideanSpace.proj i).continuous.comp_continuousOn
            (hφ.continuousOn_torusPartDeriv i)).aestronglyMeasurable
              (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
              (prod_mono Ioo_subset_Icc_self Subset.rfl)
        exact hi_m.add ih
      exact (haux Finset.univ).congr (Eventually.of_forall fun _ ↦ (torusDiv_def _ _).symm)
    have hp_sm := hlim.young_ν.stronglyMeasurable_youngPairing
      (((continuous_pressure (by linarith : 0 ≤ γ)).comp
        (continuous_stateDensity d)).stronglyMeasurable)
    refine (hlim.energy_integrable_prod.const_mul ((γ - 1) * ((d : ℝ) * M_φ))).mono'
      (hp_sm.aestronglyMeasurable.mul hdiv_m) ?_
    filter_upwards [hae_E, hae_Ioo] with p hpE hpIoo
    have := hlim.young_ν.isProbabilityMeasure p
    have ht_cc := Ioo_subset_Icc_self hpIoo
    have hc1 := hφ.isC1Torus ht_cc
    have hp_nn : 0 ≤ youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) := by
      rw [youngPairing_apply]
      exact integral_nonneg fun z ↦ pressure_nonneg γ (stateDensity z)
    have hp_le : youngPairing (ν p) (fun z ↦ pressure γ (stateDensity z)) ≤
        (γ - 1) * youngPairing (ν p) (energyIntegrand γ) := by
      have hpt : ∀ z : StateSpace d,
          pressure γ (stateDensity z) ≤ (γ - 1) * energyIntegrand γ z := fun z ↦ by
        have hs := stateDensity_nonneg z
        rw [pressure_of_nonneg hs, energyIntegrand_def, pressurePotential_of_nonneg hs, mul_add,
          mul_div_cancel₀ _ (by linarith : γ - 1 ≠ 0)]
        have hkv0 : 0 ≤ (γ - 1) * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) :=
          mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by positivity) hs) (sq_nonneg _))
        linarith
      have hp_i : Integrable (fun z : StateSpace d ↦ pressure γ (stateDensity z)) (ν p) :=
        (hpE.const_mul (γ - 1)).mono'
          ((continuous_pressure (by linarith : 0 ≤ γ)).comp
            (continuous_stateDensity d)).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (pressure_nonneg γ (stateDensity z))]; exact hpt z)
      exact (youngPairing_mono_ae hp_i (hpE.const_mul (γ - 1)) (Eventually.of_forall hpt)).trans_eq
        (youngPairing_const_mul _ _ _)
    have hdiv_le : |torusDiv (φ p.1) p.2| ≤ (d : ℝ) * M_φ := by
      rw [torusDiv_def]
      calc |∑ i : Fin d, torusPartDeriv i (φ p.1) p.2 i|
          ≤ ∑ i : Fin d, |torusPartDeriv i (φ p.1) p.2 i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, M_φ := Finset.sum_le_sum fun i _ ↦
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusPartDeriv i (φ p.1) p.2) i).trans
              ((norm_torusPartDeriv_le_torusC1Norm hc1 i p.2).trans (hMφ p.1 ht_cc))
        _ = (d : ℝ) * M_φ := by simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
    exact (mul_le_mul hp_le hdiv_le (abs_nonneg _)
      (mul_nonneg (by linarith) (integral_nonneg (energyIntegrand_nonneg (by linarith))))).trans_eq
      (by ring)
  exact ⟨h1, h2⟩

/-- Time-weighted momentum limit identity for smooth-spatial test fields `HasSmoothSpatialLift`. -/
theorem momentum_weighted_eq_of_smoothSpace {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ} {m : ℕ}
    {ε : ℕ → ℝ} {ρ₀ε : ℕ → PeriodicTorus d → ℝ}
    {u₀ε : ℕ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    {φ_sub : ℕ → ℕ} {d_E D_nl D : ℝ → ℝ}
    {rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hε_pos : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hinit_le : ∀ k, ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ε k x * ‖u₀ε k x‖ ^ 2 + pressurePotential γ (ρ₀ε k x)) ≤ E₀)
    (hinit_m : ∀ φ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)),
      Tendsto (fun k ↦ ∫ x, ρ₀ε k x * ⟪u₀ε k x, φ x⟫) atTop
        (𝓝 (∫ x, ⟪youngMomentum (ν₀ x), φ x⟫)))
    (hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m (ρ₀ε k) (u₀ε k) (ρ k) (u k))
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hnl_int : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume)
    (hnl_bd : ∀ k, (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀)
    (hφ_sub : StrictMono φ_sub)
    (hdef : ExtractedDefectPackage T lam γ E₀ ρ u ν φ_sub d_E D_nl D rM)
    {φ_s : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ_s : HasSmoothSpatialLift T φ_s)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {G_cc : C_c(ℝ, ℝ)} (hG_cc : ∀ t ∈ Icc 0 T, G_cc t = ∫ τ in Ioo t T, g τ) :
    (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ_s τ x⟫) -
      (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ_s 0 x⟫) =
    (∫ t in Ioo 0 T, G_cc t * ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ_s t x⟫) +
      ((∫ t in Ioo 0 T, G_cc t * ∫ x,
          (youngPairing (ν (t, x))
            (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ_s t) x (stateVel z), stateVel z⟫) +
            youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
              torusDiv (φ_s t) x)) +
        ∫ t in Ioo 0 T, G_cc t * momentumDefectPairing (rM t) (φ_s t)) -
      (1 / 2 : ℝ) * (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, φ_s t p.1 - φ_s t p.2⟫) *
          periodicFracKernel lam (p.1 - p.2)) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T := isFiniteMeasure_restrict_Ioo T
  have : IsFiniteMeasure μ_Q := inferInstance
  have hφ_c1 : IsC1SpaceTime T φ_s := hφ_s.isC1SpaceTime
  have hφ_h2m : IsC1TimeH2mSpace T m φ_s := hφ_s.isC1TimeH2mSpace hT.le m
  obtain ⟨_, hm_k_Q, _, hm_lim_Q, _⟩ :=
    viscous_limit_density_momentum_integrable hT hγ hE₀ hlim
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  have hCg' : ∀ t, |g t| ≤ max Cg 0 := fun t ↦
    (Real.norm_eq_abs _ ▸ hCg t).trans (le_max_left _ _)
  let BG : ℝ := ‖G_cc.toBoundedContinuousFunction‖
  have hG_bd : ∀ t, |G_cc t| ≤ BG := fun t ↦ Real.norm_eq_abs _ ▸
    BoundedContinuousFunction.norm_coe_le_norm G_cc.toBoundedContinuousFunction t
  have hK_comp : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set (PeriodicTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B_φ, hB_φ⟩ := (hK_comp.image_of_continuousOn hφ_c1.continuousOn.norm).bddAbove
  obtain ⟨B_dt, hB_dt⟩ :=
    (hK_comp.image_of_continuousOn hφ_c1.continuousOn_spaceTimeDt.norm).bddAbove
  have hφ_mQ : AEStronglyMeasurable (uncurry φ_s) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hφ_c1.continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hdt_mQ : AEStronglyMeasurable (uncurry (spaceTimeDt T φ_s)) μ_Q := by
    dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
    exact (hφ_c1.continuousOn_spaceTimeDt.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hae_Ioo : ∀ᵐ p ∂μ_Q, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hφ_bd : ∀ᵐ p ∂μ_Q, ‖φ_s p.1 p.2‖ ≤ max B_φ 0 :=
    hae_Ioo.mono fun p hp ↦
      (hB_φ ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have hdt_bd : ∀ᵐ p ∂μ_Q, ‖spaceTimeDt T φ_s p.1 p.2‖ ≤ max B_dt 0 :=
    hae_Ioo.mono fun p hp ↦
      (hB_dt ⟨p, ⟨Ioo_subset_Icc_self hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  -- 1. Endpoint term along `φ_sub`
  let W_end : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun p ↦ g p.1 • φ_s p.1 p.2
  have hW_end_m : AEStronglyMeasurable W_end μ_Q :=
    (hg_cont.comp continuous_fst).aestronglyMeasurable.smul hφ_mQ
  have hW_end_bd : ∀ᵐ p ∂μ_Q, ‖W_end p‖ ≤ max Cg 0 * max B_φ 0 :=
    hφ_bd.mono fun p hp ↦ by
      dsimp only [W_end]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hCg' p.1) hp (norm_nonneg _) (le_max_right _ _)
  have htend_end : Tendsto (fun k ↦ ∫ τ in Ioo 0 T, g τ *
        ∫ x, ρ (φ_sub k) τ x * ⟪u (φ_sub k) τ x, φ_s τ x⟫) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ_s τ x⟫)) := by
    have h1 := (hlim.momentum_weak W_end hW_end_m ⟨_, hW_end_bd⟩).comp hφ_sub.tendsto_atTop
    have hlhs : ∀ k, ∫ p, ⟪W_end p, ρ (φ_sub k) p.1 p.2 • u (φ_sub k) p.1 p.2⟫ ∂μ_Q =
        ∫ τ in Ioo 0 T, g τ * ∫ x, ρ (φ_sub k) τ x * ⟪u (φ_sub k) τ x, φ_s τ x⟫ := fun k ↦ by
      rw [integral_prod _ (bdd_inner_vec_on_Q hW_end_m hW_end_bd (hm_k_Q (φ_sub k)))]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
        dsimp only [W_end]; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]))
    have hrhs : ∫ p, ⟪W_end p, youngMomentum (ν p)⟫ ∂μ_Q =
        ∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν (τ, x)), φ_s τ x⟫ := by
      rw [integral_prod _ (bdd_inner_vec_on_Q hW_end_m hW_end_bd hm_lim_Q)]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
        dsimp only [W_end]; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [real_inner_smul_left, real_inner_comm]))
    rw [← hrhs]; exact h1.congr hlhs
  -- 2. Initial term along `φ_sub`
  let φ0_c : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)) :=
    ⟨φ_s 0, (hφ_c1.isC1Torus ⟨le_rfl, hT.le⟩).continuous⟩
  have htend_init : Tendsto (fun k ↦ ∫ τ in Ioo 0 T, g τ *
        ∫ x, ρ₀ε (φ_sub k) x * ⟪u₀ε (φ_sub k) x, φ_s 0 x⟫) atTop
      (𝓝 (∫ τ in Ioo 0 T, g τ * ∫ x, ⟪youngMomentum (ν₀ x), φ_s 0 x⟫)) := by
    have h0 := ((hinit_m φ0_c).comp hφ_sub.tendsto_atTop).const_mul (∫ τ in Ioo 0 T, g τ)
    have h1 : ∫ τ in Ioo 0 T, g τ * (∫ x, ⟪youngMomentum (ν₀ x), φ_s 0 x⟫) =
        (∫ τ in Ioo 0 T, g τ) * (∫ x, ⟪youngMomentum (ν₀ x), φ0_c x⟫) := by
      rw [integral_mul_const]; rfl
    rw [h1]
    exact h0.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      symm; rw [integral_mul_const]; rfl
  -- 3. Hyperviscous term `ε_k * ∫_Q G_cc * ⟪Δ^m u_k, Δ^m φ_s⟫ → 0`
  obtain ⟨_, hφ_memH, hlap_φ_m, M_lap, hM_lap0, hM_lap⟩ := isC1TimeH2mSpace_iff.mp hφ_h2m
  have hlap_φ_Q : Integrable (fun p : ℝ × PeriodicTorus d ↦
      ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2) μ_Q ∧
      ∫ p, ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2 ∂μ_Q ≤ T * M_lap := by
    have hm_q : AEStronglyMeasurable
        (fun p : ℝ × PeriodicTorus d ↦ ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2) μ_Q := by
      dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]; exact hlap_φ_m.norm.pow 2
    have hslice_i : ∀ t ∈ Ioo 0 T,
        Integrable (fun x ↦ ‖weakIteratedLaplacian m (φ_s t) x‖ ^ 2) volume := fun t ht ↦ by
      simpa using (hφ_memH t (Ioo_subset_Icc_self ht)).memLp_weakIteratedLaplacian
        |>.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hlint : ∫⁻ p, ‖‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2‖ₑ ∂μ_Q ≤
        ENNReal.ofReal (T * M_lap) := by
      rw [lintegral_prod (fun p ↦ ‖‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2‖ₑ) hm_q.eNorm]
      calc ∫⁻ t, (∫⁻ x, ‖‖weakIteratedLaplacian m (φ_s t) x‖ ^ 2‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal M_lap ∂μ_T :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
              have h1 : ∫⁻ x, ‖‖weakIteratedLaplacian m (φ_s t) x‖ ^ 2‖ₑ =
                  ENNReal.ofReal (∫ x, ‖weakIteratedLaplacian m (φ_s t) x‖ ^ 2) :=
                (lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)).trans
                  (ofReal_integral_eq_lintegral_ofReal (hslice_i t ht)
                    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
              rw [h1]; exact ENNReal.ofReal_le_ofReal (hM_lap t (Ioo_subset_Icc_self ht)))
        _ = ENNReal.ofReal (T * M_lap) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul hM_lap0, mul_comm]
    have hqi : Integrable (fun p : ℝ × PeriodicTorus d ↦
        ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2) μ_Q :=
      ⟨hm_q, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hqi, ?_⟩
    rw [integral_prod _ hqi]
    calc ∫ t in Ioo 0 T, ∫ x, ‖weakIteratedLaplacian m (φ_s t) x‖ ^ 2
        ≤ ∫ _t in Ioo 0 T, M_lap :=
          setIntegral_mono_ae_restrict hqi.integral_prod_left
            (integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne)
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
              hM_lap t (Ioo_subset_Icc_self ht))
      _ = T * M_lap := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
  have hlap_u_Q : ∀ n, Integrable (fun p : ℝ × PeriodicTorus d ↦
      ‖weakIteratedLaplacian m (u n p.1) p.2‖ ^ 2) μ_Q ∧
      ε n * ∫ p, ‖weakIteratedLaplacian m (u n p.1) p.2‖ ^ 2 ∂μ_Q ≤ E₀ := fun n ↦ by
    have hi := (hsol n).lap_L2; rw [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
    obtain ⟨_, _, _, _, _, hbd, _, _, _⟩ :=
      viscous_apriori_bounds hT hγ (hε_pos n) hE₀ (hinit_le n) (hsol n)
    rw [volume_restrict_Ioo_prod_univ] at hbd
    exact ⟨hi, hbd⟩
  have hlap_inn_Q : ∀ n, Integrable (fun p : ℝ × PeriodicTorus d ↦
      ⟪weakIteratedLaplacian m (u n p.1) p.2, weakIteratedLaplacian m (φ_s p.1) p.2⟫) μ_Q :=
    fun n ↦ by
      have hum : AEStronglyMeasurable
          (fun p : ℝ × PeriodicTorus d ↦ weakIteratedLaplacian m (u n p.1) p.2) μ_Q := by
        dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]; exact (hsol n).lap_meas
      have hφm : AEStronglyMeasurable
          (fun p : ℝ × PeriodicTorus d ↦ weakIteratedLaplacian m (φ_s p.1) p.2) μ_Q := by
        dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]; exact hlap_φ_m
      refine ((int_add_fn (hlap_u_Q n).1 hlap_φ_Q.1).const_mul (1 / 2 : ℝ)).mono'
        ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hum.prodMk hφm))
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm
        (weakIteratedLaplacian m (u n p.1) p.2) (weakIteratedLaplacian m (φ_s p.1) p.2)
      nlinarith [sq_nonneg (‖weakIteratedLaplacian m (u n p.1) p.2‖ -
        ‖weakIteratedLaplacian m (φ_s p.1) p.2‖)]
  have htend_visc : Tendsto (fun k ↦ ε (φ_sub k) * ∫ τ in Ioo 0 T, g τ *
        ∫ t in Ioo 0 τ, ∫ x,
          ⟪weakIteratedLaplacian m (u (φ_sub k) t) x, weakIteratedLaplacian m (φ_s t) x⟫)
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun k ↦ BG * (Real.sqrt (ε (φ_sub k)) / 2) * (E₀ + T * M_lap))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ Real.sqrt (ε (φ_sub k))) atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]
        exact ((Real.continuous_sqrt.continuousAt.tendsto).comp
          (hε_zero.comp hφ_sub.tendsto_atTop)).congr fun _ ↦ rfl
      simpa using (h0.div_const 2).const_mul BG |>.mul_const (E₀ + T * M_lap)
    refine squeeze_zero_norm (fun k ↦ ?_) hmaj
    set n := φ_sub k
    rw [Real.norm_eq_abs,
      (integrableOn_cumul_and_fubini hT (hlap_inn_Q n).integral_prod_left).2 hg_cont hG_cc]
    have hprod_g : Integrable (fun p : ℝ × PeriodicTorus d ↦ G_cc p.1 *
        ⟪weakIteratedLaplacian m (u n p.1) p.2, weakIteratedLaplacian m (φ_s p.1) p.2⟫) μ_Q :=
      bdd_mul_scalar_on_Q (G_cc.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hG_bd p.1) (hlap_inn_Q n)
    have hfub_g : ∫ t in Ioo 0 T, G_cc t *
          (∫ x, ⟪weakIteratedLaplacian m (u n t) x, weakIteratedLaplacian m (φ_s t) x⟫) =
        ∫ p, G_cc p.1 *
          ⟪weakIteratedLaplacian m (u n p.1) p.2, weakIteratedLaplacian m (φ_s p.1) p.2⟫ ∂μ_Q := by
      rw [integral_prod _ hprod_g]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [hfub_g, abs_mul, abs_of_pos (hε_pos n)]
    set s := Real.sqrt (ε n)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (hε_pos n)
    have hs_sq : s ^ 2 = ε n := Real.sq_sqrt (hε_pos n).le
    have hpt : ∀ p : ℝ × PeriodicTorus d,
        ε n * ‖G_cc p.1 *
          ⟪weakIteratedLaplacian m (u n p.1) p.2, weakIteratedLaplacian m (φ_s p.1) p.2⟫‖ ≤
        BG * (s / 2) * (ε n * ‖weakIteratedLaplacian m (u n p.1) p.2‖ ^ 2 +
          ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2) := fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      set a := ‖weakIteratedLaplacian m (u n p.1) p.2‖
      set b := ‖weakIteratedLaplacian m (φ_s p.1) p.2‖
      have hcs : |⟪weakIteratedLaplacian m (u n p.1) p.2,
          weakIteratedLaplacian m (φ_s p.1) p.2⟫| ≤ a * b := abs_real_inner_le_norm _ _
      have ham : ε n * (a * b) ≤ (s / 2) * (ε n * a ^ 2 + b ^ 2) := by
        rw [← hs_sq]; nlinarith [sq_nonneg (s * a - b), hs_pos]
      have h1 : ε n * |⟪weakIteratedLaplacian m (u n p.1) p.2,
          weakIteratedLaplacian m (φ_s p.1) p.2⟫| ≤ (s / 2) * (ε n * a ^ 2 + b ^ 2) :=
        (mul_le_mul_of_nonneg_left hcs (hε_pos n).le).trans ham
      calc ε n * (|G_cc p.1| * |⟪weakIteratedLaplacian m (u n p.1) p.2,
              weakIteratedLaplacian m (φ_s p.1) p.2⟫|)
          = |G_cc p.1| * (ε n * |⟪weakIteratedLaplacian m (u n p.1) p.2,
              weakIteratedLaplacian m (φ_s p.1) p.2⟫|) := by ring
        _ ≤ BG * ((s / 2) * (ε n * a ^ 2 + b ^ 2)) :=
            mul_le_mul (hG_bd p.1) h1 (mul_nonneg (hε_pos n).le (abs_nonneg _)) (norm_nonneg _)
        _ = BG * (s / 2) * (ε n * a ^ 2 + b ^ 2) := by ring
    have hdom_i : Integrable (fun p : ℝ × PeriodicTorus d ↦
        BG * (s / 2) * (ε n * ‖weakIteratedLaplacian m (u n p.1) p.2‖ ^ 2 +
          ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2)) μ_Q :=
      (int_add_fn ((hlap_u_Q n).1.const_mul (ε n)) hlap_φ_Q.1).const_mul (BG * (s / 2))
    calc ε n * |∫ p, G_cc p.1 *
            ⟪weakIteratedLaplacian m (u n p.1) p.2, weakIteratedLaplacian m (φ_s p.1) p.2⟫ ∂μ_Q|
        ≤ ε n * ∫ p, ‖G_cc p.1 * ⟪weakIteratedLaplacian m (u n p.1) p.2,
            weakIteratedLaplacian m (φ_s p.1) p.2⟫‖ ∂μ_Q :=
          mul_le_mul_of_nonneg_left
            (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _) (hε_pos n).le
      _ = ∫ p, ε n * ‖G_cc p.1 * ⟪weakIteratedLaplacian m (u n p.1) p.2,
            weakIteratedLaplacian m (φ_s p.1) p.2⟫‖ ∂μ_Q := (integral_const_mul _ _).symm
      _ ≤ ∫ p, BG * (s / 2) * (ε n * ‖weakIteratedLaplacian m (u n p.1) p.2‖ ^ 2 +
            ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2) ∂μ_Q :=
          integral_mono (hprod_g.norm.const_mul (ε n)) hdom_i hpt
      _ = BG * (s / 2) * ((ε n * ∫ p, ‖weakIteratedLaplacian m (u n p.1) p.2‖ ^ 2 ∂μ_Q) +
            ∫ p, ‖weakIteratedLaplacian m (φ_s p.1) p.2‖ ^ 2 ∂μ_Q) := by
          rw [integral_const_mul, integral_add_fn' ((hlap_u_Q n).1.const_mul _) hlap_φ_Q.1,
            integral_const_mul]
      _ ≤ BG * (s / 2) * (E₀ + T * M_lap) :=
          mul_le_mul_of_nonneg_left (add_le_add (hlap_u_Q n).2 hlap_φ_Q.2)
            (mul_nonneg (norm_nonneg _) (by positivity))
  -- 4. Time-derivative term along `φ_sub`
  let W_dt : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ G_cc p.1 • spaceTimeDt T φ_s p.1 p.2
  have hW_dt_m : AEStronglyMeasurable W_dt μ_Q :=
    (G_cc.continuous.comp continuous_fst).aestronglyMeasurable.smul hdt_mQ
  have hW_dt_bd : ∀ᵐ p ∂μ_Q, ‖W_dt p‖ ≤ BG * max B_dt 0 :=
    hdt_bd.mono fun p hp ↦ by
      dsimp only [W_dt]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hG_bd p.1) hp (norm_nonneg _) (norm_nonneg _)
  have htend_dt : Tendsto (fun k ↦ ∫ t in Ioo 0 T, G_cc t *
        ∫ x, ρ (φ_sub k) t x * ⟪u (φ_sub k) t x, spaceTimeDt T φ_s t x⟫) atTop
      (𝓝 (∫ t in Ioo 0 T, G_cc t * ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ_s t x⟫)) := by
    have h1 := (hlim.momentum_weak W_dt hW_dt_m ⟨_, hW_dt_bd⟩).comp hφ_sub.tendsto_atTop
    have hlhs : ∀ k, ∫ p, ⟪W_dt p, ρ (φ_sub k) p.1 p.2 • u (φ_sub k) p.1 p.2⟫ ∂μ_Q =
        ∫ t in Ioo 0 T, G_cc t *
          ∫ x, ρ (φ_sub k) t x * ⟪u (φ_sub k) t x, spaceTimeDt T φ_s t x⟫ := fun k ↦ by
      rw [integral_prod _ (bdd_inner_vec_on_Q hW_dt_m hW_dt_bd (hm_k_Q (φ_sub k)))]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only [W_dt]; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]))
    have hrhs : ∫ p, ⟪W_dt p, youngMomentum (ν p)⟫ ∂μ_Q =
        ∫ t in Ioo 0 T, G_cc t * ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T φ_s t x⟫ := by
      rw [integral_prod _ (bdd_inner_vec_on_Q hW_dt_m hW_dt_bd hm_lim_Q)]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only [W_dt]; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [real_inner_smul_left, real_inner_comm]))
    rw [← hrhs]; exact h1.congr hlhs
  -- 5. Convective + pressure + Reynolds defect term & viscous `μ_Q` integrability
  have htend_rey := (hdef.reynolds_limit φ_s hφ_c1).2.2 G_cc
  obtain ⟨M_c1, hMc1_0, hMc1⟩ := hφ_c1.torusC1Norm_bdd hT.le
  have hcp_k_Q : ∀ n, Integrable (fun p : ℝ × PeriodicTorus d ↦
      ρ n p.1 p.2 * ⟪torusConvDeriv (φ_s p.1) p.2 (u n p.1 p.2), u n p.1 p.2⟫ +
        pressure γ (ρ n p.1 p.2) * torusDiv (φ_s p.1) p.2) μ_Q := fun n ↦ by
    have hpd_m : ∀ j : Fin d, AEStronglyMeasurable
        (fun p : ℝ × PeriodicTorus d ↦ torusPartDeriv j (φ_s p.1) p.2) μ_Q := fun j ↦ by
      dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
      exact ((hφ_c1.continuousOn_torusPartDeriv j).aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hconv_m : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦
        torusConvDeriv (φ_s p.1) p.2 (u n p.1 p.2)) μ_Q := by
      have haux : ∀ s : Finset (Fin d), AEStronglyMeasurable
          (fun p : ℝ × PeriodicTorus d ↦ ∑ j ∈ s, u n p.1 p.2 j • torusPartDeriv j (φ_s p.1) p.2)
          μ_Q := fun s ↦ by
        refine Finset.induction_on s (by simpa using aestronglyMeasurable_const)
          fun j s hj ih ↦ ?_
        simp_rw [Finset.sum_insert hj]
        exact (((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
          (hlim.u_meas n)).smul (hpd_m j)).add ih
      exact (haux Finset.univ).congr (Eventually.of_forall fun _ ↦ (torusConvDeriv_def _ _ _).symm)
    have hdiv_m : AEStronglyMeasurable
        (fun p : ℝ × PeriodicTorus d ↦ torusDiv (φ_s p.1) p.2) μ_Q := by
      have haux : ∀ s : Finset (Fin d), AEStronglyMeasurable
          (fun p : ℝ × PeriodicTorus d ↦ ∑ j ∈ s, torusPartDeriv j (φ_s p.1) p.2 j) μ_Q :=
        fun s ↦ by
          refine Finset.induction_on s (by simpa using aestronglyMeasurable_const)
            fun j s hj ih ↦ ?_
          simp_rw [Finset.sum_insert hj]
          exact (((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
            (hpd_m j)).add ih)
      exact (haux Finset.univ).congr (Eventually.of_forall fun _ ↦ (torusDiv_def _ _).symm)
    have hm_tot : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦
        ρ n p.1 p.2 * ⟪torusConvDeriv (φ_s p.1) p.2 (u n p.1 p.2), u n p.1 p.2⟫ +
          pressure γ (ρ n p.1 p.2) * torusDiv (φ_s p.1) p.2) μ_Q :=
      ((hlim.ρ_meas n).mul
        ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (hconv_m.prodMk (hlim.u_meas n)))).add
        (((continuous_pressure (by linarith : 0 ≤ γ)).comp_aestronglyMeasurable
          (hlim.ρ_meas n)).mul hdiv_m)
    have hγ1 : 0 ≤ γ - 1 := by linarith
    set C_cp : ℝ := M_c1 * (2 * E₀) + (d : ℝ) * M_c1 * ((γ - 1) * E₀)
    have hC_cp0 : 0 ≤ C_cp := by positivity
    have hlint : ∫⁻ p, ‖ρ n p.1 p.2 * ⟪torusConvDeriv (φ_s p.1) p.2 (u n p.1 p.2), u n p.1 p.2⟫ +
        pressure γ (ρ n p.1 p.2) * torusDiv (φ_s p.1) p.2‖ₑ ∂μ_Q ≤
        ENNReal.ofReal (T * C_cp) := by
      rw [lintegral_prod (fun p ↦
        ‖ρ n p.1 p.2 * ⟪torusConvDeriv (φ_s p.1) p.2 (u n p.1 p.2), u n p.1 p.2⟫ +
          pressure γ (ρ n p.1 p.2) * torusDiv (φ_s p.1) p.2‖ₑ) hm_tot.eNorm]
      calc ∫⁻ t, (∫⁻ x, ‖ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
              pressure γ (ρ n t x) * torusDiv (φ_s t) x‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal C_cp ∂μ_T :=
            lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null n)).mono fun t htG ↦ by
              have ht_cc := Ioo_subset_Icc_self (hlim.G_sub n htG)
              have hc1 := hφ_c1.isC1Torus ht_cc
              have hnn := hlim.ρ_nonneg n t ht_cc
              obtain ⟨_, _, hργ_i, hργ_b, _, _, _, _, hkv_i, hkv_b, _⟩ := hlim.slice_bounds n t htG
              let dom_t : PeriodicTorus d → ℝ :=
                fun x ↦ M_c1 * (ρ n t x * ‖u n t x‖ ^ 2) + (d : ℝ) * M_c1 * ρ n t x ^ γ
              have hdom_i : Integrable dom_t volume :=
                int_add_fn (hkv_i.const_mul M_c1) (hργ_i.const_mul ((d : ℝ) * M_c1))
              have hpt : ∀ x : PeriodicTorus d,
                  ‖ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
                    pressure γ (ρ n t x) * torusDiv (φ_s t) x‖ ≤ dom_t x := fun x ↦ by
                rw [Real.norm_eq_abs]
                have h1 : |ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫| ≤
                    M_c1 * (ρ n t x * ‖u n t x‖ ^ 2) := by
                  rw [abs_mul, abs_of_nonneg (hnn x)]
                  have hcs := (abs_real_inner_le_norm
                    (torusConvDeriv (φ_s t) x (u n t x)) (u n t x)).trans
                    (mul_le_mul_of_nonneg_right (norm_torusConvDeriv_le hc1 x (u n t x))
                      (norm_nonneg (u n t x)))
                  have hle := (hcs.trans_eq (by ring)).trans
                    (mul_le_mul_of_nonneg_right (hMc1 t ht_cc) (sq_nonneg ‖u n t x‖))
                  exact (mul_le_mul_of_nonneg_left hle (hnn x)).trans_eq (by ring)
                have h2 : |pressure γ (ρ n t x) * torusDiv (φ_s t) x| ≤
                    (d : ℝ) * M_c1 * ρ n t x ^ γ := by
                  rw [abs_mul, abs_of_nonneg (pressure_nonneg γ _), pressure_of_nonneg (hnn x)]
                  have hd_le := (abs_torusDiv_le hc1 x).trans
                    (mul_le_mul_of_nonneg_left (hMc1 t ht_cc) (Nat.cast_nonneg d))
                  exact (mul_le_mul_of_nonneg_left hd_le (Real.rpow_nonneg (hnn x) γ)).trans_eq
                    (mul_comm _ _)
                exact (abs_add_le _ _).trans (add_le_add h1 h2)
              calc ∫⁻ x, ‖ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
                      pressure γ (ρ n t x) * torusDiv (φ_s t) x‖ₑ
                  ≤ ∫⁻ x, ENNReal.ofReal (dom_t x) :=
                    lintegral_mono fun x ↦ by
                      rw [← ofReal_norm]
                      exact ENNReal.ofReal_le_ofReal (hpt x)
                _ = ENNReal.ofReal (∫ x, dom_t x) :=
                    (ofReal_integral_eq_lintegral_ofReal hdom_i
                      (Eventually.of_forall fun x ↦ (norm_nonneg _).trans (hpt x))).symm
                _ ≤ ENNReal.ofReal C_cp := by
                    refine ENNReal.ofReal_le_ofReal ?_
                    dsimp only [dom_t, C_cp]
                    rw [integral_add_fn' (hkv_i.const_mul _) (hργ_i.const_mul _),
                      integral_const_mul, integral_const_mul]
                    exact add_le_add (mul_le_mul_of_nonneg_left hkv_b hMc1_0)
                      (mul_le_mul_of_nonneg_left hργ_b (by positivity)))
        _ = ENNReal.ofReal (T * C_cp) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul hC_cp0, mul_comm]
    exact ⟨hm_tot, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  -- 6. Nonlocal alignment term along `φ_sub`
  obtain ⟨hnl_visc_int, _, htend_nl⟩ := tendsto_nonlocal_momentum_limit hT hlam0 hlam1 hγ hE₀
    (hlim.subseq hφ_sub) (fun k ↦ hnl_int (φ_sub k)) (fun k ↦ hnl_bd (φ_sub k))
    G_cc.continuous.measurable hG_bd hφ_c1
  -- 7. Combine viscous momentum equation along `φ_sub`
  have hvisc_eq : ∀ k,
      ((∫ τ in Ioo 0 T, g τ * ∫ x, ρ (φ_sub k) τ x * ⟪u (φ_sub k) τ x, φ_s τ x⟫) -
        (∫ τ in Ioo 0 T, g τ * ∫ x, ρ₀ε (φ_sub k) x * ⟪u₀ε (φ_sub k) x, φ_s 0 x⟫)) +
        ε (φ_sub k) * (∫ τ in Ioo 0 T, g τ * ∫ t in Ioo 0 τ, ∫ x,
          ⟪weakIteratedLaplacian m (u (φ_sub k) t) x, weakIteratedLaplacian m (φ_s t) x⟫) =
      ((∫ t in Ioo 0 T, G_cc t *
          ∫ x, ρ (φ_sub k) t x * ⟪u (φ_sub k) t x, spaceTimeDt T φ_s t x⟫) +
        (∫ t in Ioo 0 T, G_cc t * ∫ x,
          (ρ (φ_sub k) t x * ⟪torusConvDeriv (φ_s t) x (u (φ_sub k) t x), u (φ_sub k) t x⟫ +
            pressure γ (ρ (φ_sub k) t x) * torusDiv (φ_s t) x))) -
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, G_cc t * ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ (φ_sub k) t p.1 * ρ (φ_sub k) t p.2 *
            ⟪u (φ_sub k) t p.1 - u (φ_sub k) t p.2, φ_s t p.1 - φ_s t p.2⟫ *
            periodicFracKernel lam (p.1 - p.2)) := fun k ↦ by
    set n := φ_sub k
    have hg_T : Integrable g μ_T :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hk_end : Integrable (fun τ ↦ g τ * ∫ x, ρ n τ x * ⟪u n τ x, φ_s τ x⟫) μ_T :=
      ((bdd_inner_vec_on_Q hW_end_m hW_end_bd (hm_k_Q n)).integral_prod_left).congr
        (Eventually.of_forall fun τ ↦ by
          dsimp only [W_end]; rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]))
    have hk_init : Integrable (fun τ ↦ g τ * ∫ x, ρ₀ε n x * ⟪u₀ε n x, φ_s 0 x⟫) μ_T :=
      hg_T.mul_const _
    have hH_lap_i : IntegrableOn
        (fun t ↦ ∫ x, ⟪weakIteratedLaplacian m (u n t) x, weakIteratedLaplacian m (φ_s t) x⟫)
        (Ioo 0 T) volume := (hlap_inn_Q n).integral_prod_left
    have hk_lap : Integrable (fun τ ↦ g τ * ∫ t in Ioo 0 τ,
        ∫ x, ⟪weakIteratedLaplacian m (u n t) x, weakIteratedLaplacian m (φ_s t) x⟫) μ_T :=
      (integrableOn_cumul_and_fubini hT hH_lap_i).1.bdd_mul hg_cont.aestronglyMeasurable
        (Eventually.of_forall hCg)
    have hH_dt_i : IntegrableOn
        (fun t ↦ ∫ x, ρ n t x * ⟪u n t x, spaceTimeDt T φ_s t x⟫) (Ioo 0 T) volume :=
      ((bdd_inner_vec_on_Q hdt_mQ hdt_bd (hm_k_Q n)).integral_prod_left).congr
        (Eventually.of_forall fun t ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only [uncurry]; rw [real_inner_smul_right, real_inner_comm]))
    have hH_cp_i : IntegrableOn
        (fun t ↦ ∫ x, (ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
          pressure γ (ρ n t x) * torusDiv (φ_s t) x)) (Ioo 0 T) volume :=
      (hcp_k_Q n).integral_prod_left
    have hnl_k_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ n q.1 q.2.1 * ρ n q.1 q.2.2 *
          ⟪u n q.1 q.2.1 - u n q.1 q.2.2, φ_s q.1 q.2.1 - φ_s q.1 q.2.2⟫ *
          periodicFracKernel lam (q.2.1 - q.2.2)) (μ_T.prod volume) := by
      have hi := hnl_visc_int k; rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
    have hH_nl_i : IntegrableOn (fun t ↦ ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ n t p.1 * ρ n t p.2 * ⟪u n t p.1 - u n t p.2, φ_s t p.1 - φ_s t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T) volume :=
      hnl_k_P.integral_prod_left
    have hk_dt : Integrable (fun τ ↦ g τ * ∫ t in Ioo 0 τ,
        ∫ x, ρ n t x * ⟪u n t x, spaceTimeDt T φ_s t x⟫) μ_T :=
      (integrableOn_cumul_and_fubini hT hH_dt_i).1.bdd_mul hg_cont.aestronglyMeasurable
        (Eventually.of_forall hCg)
    have hk_cp : Integrable (fun τ ↦ g τ * ∫ t in Ioo 0 τ,
        ∫ x, (ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
          pressure γ (ρ n t x) * torusDiv (φ_s t) x)) μ_T :=
      (integrableOn_cumul_and_fubini hT hH_cp_i).1.bdd_mul hg_cont.aestronglyMeasurable
        (Eventually.of_forall hCg)
    have hk_nl : Integrable (fun τ ↦ g τ * ∫ t in Ioo 0 τ,
        ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ n t p.1 * ρ n t p.2 * ⟪u n t p.1 - u n t p.2, φ_s t p.1 - φ_s t p.2⟫ *
            periodicFracKernel lam (p.1 - p.2)) μ_T :=
      (integrableOn_cumul_and_fubini hT hH_nl_i).1.bdd_mul hg_cont.aestronglyMeasurable
        (Eventually.of_forall hCg)
    rw [← integral_sub_fn' hk_end hk_init, ← integral_const_mul,
      ← integral_add_fn' (int_sub_fn hk_end hk_init) (hk_lap.const_mul (ε n)),
      ← (integrableOn_cumul_and_fubini hT hH_dt_i).2 hg_cont hG_cc,
      ← (integrableOn_cumul_and_fubini hT hH_cp_i).2 hg_cont hG_cc,
      ← (integrableOn_cumul_and_fubini hT hH_nl_i).2 hg_cont hG_cc,
      ← integral_add_fn' hk_dt hk_cp, ← integral_const_mul,
      ← integral_sub_fn' (int_add_fn hk_dt hk_cp) (hk_nl.const_mul (1 / 2 : ℝ))]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_)
    have hmom := (hsol n).momentum_eq φ_s hφ_h2m τ (Ioo_subset_Icc_self hτ)
    have hF_dt_Q : Integrable
        (fun p : ℝ × PeriodicTorus d ↦ ρ n p.1 p.2 * ⟪u n p.1 p.2, spaceTimeDt T φ_s p.1 p.2⟫)
        μ_Q :=
      (bdd_inner_vec_on_Q hdt_mQ hdt_bd (hm_k_Q n)).congr (Eventually.of_forall fun p ↦ by
        dsimp only [uncurry]; rw [real_inner_smul_right, real_inner_comm])
    have hae_split : ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
        (∫ x, (ρ n t x * ⟪u n t x, spaceTimeDt T φ_s t x⟫ +
          ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
          pressure γ (ρ n t x) * torusDiv (φ_s t) x)) =
        (∫ x, ρ n t x * ⟪u n t x, spaceTimeDt T φ_s t x⟫) +
          ∫ x, (ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
            pressure γ (ρ n t x) * torusDiv (φ_s t) x) := by
      have hae_T : ∀ᵐ t ∂μ_T,
          Integrable (fun x ↦ ρ n t x * ⟪u n t x, spaceTimeDt T φ_s t x⟫) volume ∧
          Integrable (fun x ↦ ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
            pressure γ (ρ n t x) * torusDiv (φ_s t) x) volume :=
        hF_dt_Q.prod_right_ae.and (hcp_k_Q n).prod_right_ae
      refine (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le) hae_T).mono
        fun t ⟨hi1, hi2⟩ ↦ ?_
      simpa only [add_assoc] using integral_add_fn' hi1 hi2
    have hsplit_τ : (∫ t in Ioo 0 τ, ∫ x, (ρ n t x * ⟪u n t x, spaceTimeDt T φ_s t x⟫ +
          ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
          pressure γ (ρ n t x) * torusDiv (φ_s t) x)) =
        (∫ t in Ioo 0 τ, ∫ x, ρ n t x * ⟪u n t x, spaceTimeDt T φ_s t x⟫) +
          ∫ t in Ioo 0 τ, ∫ x, (ρ n t x * ⟪torusConvDeriv (φ_s t) x (u n t x), u n t x⟫ +
            pressure γ (ρ n t x) * torusDiv (φ_s t) x) :=
      (integral_congr_ae hae_split).trans
        (integral_add_fn' (hH_dt_i.mono_set (Ioo_subset_Ioo_right hτ.2.le))
          (hH_cp_i.mono_set (Ioo_subset_Ioo_right hτ.2.le)))
    rw [hsplit_τ] at hmom
    dsimp only
    linear_combination g τ * hmom
  have hlhs_tend := ((htend_end.sub htend_init).add htend_visc)
  rw [add_zero] at hlhs_tend
  have hrhs_tend := (htend_dt.add htend_rey).sub (htend_nl.const_mul (1 / 2 : ℝ))
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun k ↦ (hvisc_eq k).symm)

end Papers.arxiv_2412_09590
