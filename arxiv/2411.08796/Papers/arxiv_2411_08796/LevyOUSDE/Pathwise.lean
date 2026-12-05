module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Probability.LevyProcess.Basic

import PaperLib.Probability.StochasticProcess.Optional.Cadlag
import Mathlib.MeasureTheory.Function.Floor

/-!
# Pathwise Lévy-Driven Ornstein–Uhlenbeck Flow

Pathwise Langevin / Ornstein–Uhlenbeck trajectory driven by an arbitrary càdlàg path
`ℓ : ℝ → ℝ` (`ornsteinUhlenbeckDrivenPath`), together with càdlàg regularity, preservation of
jump sizes and spectral positivity, the pathwise integral Langevin equations (with both `X_s`
and `X_{s^-}` integrands), pathwise uniqueness among càdlàg solutions, and the deterministic
semigroup flow property (`\eqref{eq:orn-uhl-sde}`–`\eqref{eq:orn-uhl-sde-sol}` in Section 4 of
`arXiv:2411.08796v1`).

## Main declarations

* `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».isCadlag_ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».pathLeftLim_ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».pathJump_ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».isSpectrallyPositivePath_ornsteinUhlenbeckDrivenPath`,
  `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath_eq_integral`,
  `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath_eq_integral_pathLeftLim`,
  `Papers.«arxiv-2411.08796».eq_ornsteinUhlenbeckDrivenPath_of_integral_pathLeftLim`,
  `Papers.«arxiv-2411.08796».ornsteinUhlenbeckDrivenPath_add_time`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`,
  `\label{section:application}`, `\label{eq:orn-uhl-sde}`, `\label{eq:orn-uhl-sde-sol}`,
  `lines 744–753`).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2411_08796

private lemma measurable_of_isRightContinuous_nnreal {g : ℝ≥0 → ℝ} (hg : IsRightContinuous g) :
    Measurable g := by
  let step (k m : ℕ) : ℝ≥0 := Real.toNNReal (((m : ℝ) + 1) / (2 : ℝ) ^ k)
  refine measurable_of_tendsto_metrizable
    (f := fun k (s : ℝ≥0) ↦ g (step k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊))
    (fun k ↦ (measurable_of_countable (fun m : ℕ ↦ g (step k m))).comp
      (Measurable.nat_floor
        ((measurable_const (a := (2 : ℝ) ^ k)).mul NNReal.continuous_coe.measurable)))
    (tendsto_pi_nhds.mpr fun s ↦ ?_)
  have hgt (k : ℕ) : s < step k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ := by
    rw [← NNReal.coe_lt_coe]; dsimp only [step]
    rw [Real.coe_toNNReal _ (by positivity), lt_div_iff₀ (by positivity), mul_comm]
    exact Nat.lt_floor_add_one _
  have hle (k : ℕ) : (step k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ : ℝ) ≤ (s : ℝ) + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    dsimp only [step]; rw [Real.coe_toNNReal _ (by positivity)]
    calc ((⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
        = (⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          rw [add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * (s : ℝ)) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = (s : ℝ) + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  have htend_real : Tendsto (fun k : ℕ ↦ (step k ⌊(2 : ℝ) ^ k * (s : ℝ)⌋₊ : ℝ)) atTop
      (𝓝 (s : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (s : ℝ))
      (fun k ↦ NNReal.coe_le_coe.mpr (hgt k).le) hle
  exact (hg s).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (NNReal.tendsto_coe.mp htend_real) (.of_forall hgt))

private lemma continuousWithinAt_Ioi_of_isCadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f s)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ioi t) t := by
  let t' : ℝ≥0 := ⟨t, ht⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto t).mono_left
            (nhdsWithin_le_nhds (s := Ioi t))
          rwa [Real.toNNReal_of_nonneg ht] at hc)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          change t' < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hs.le)]; exact hs)
  exact ((hf.isRightContinuous t').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [Real.coe_toNNReal s (ht.trans hs.le)])

private lemma measurable_clamp_of_isCadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f s)) :
    Measurable (fun s : ℝ ↦ f (max s 0)) := by
  have heq : (fun s : ℝ ↦ f (max s 0)) = (fun u : ℝ≥0 ↦ f u) ∘ Real.toNNReal := by
    ext s; simp [Real.coe_toNNReal']
  rw [heq]
  exact (measurable_of_isRightContinuous_nnreal hf.isRightContinuous).comp
    continuous_real_toNNReal.measurable

private lemma bdd_Icc_of_isCadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f s)) {T : ℝ}
    (hT : 0 ≤ T) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, |f s| ≤ M := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨T, hT⟩))).subset_closedBall 0
  refine ⟨max C 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have hmem : f s ∈ (fun u : ℝ≥0 ↦ f u) '' Icc 0 ⟨T, hT⟩ := ⟨⟨s, hs.1⟩, ⟨bot_le, hs.2⟩, rfl⟩
  have hd := hC hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hd
  exact hd.trans (le_max_left _ _)

private lemma intervalIntegrable_mul_clamp_of_isCadlag {f φ : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f s)) (hφ : Continuous φ) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ φ s * f (max s 0)) volume a b := by
  let T : ℝ := max (max a b) 0
  obtain ⟨M, _, hM⟩ := bdd_Icc_of_isCadlag hf (le_max_right (max a b) 0 : 0 ≤ T)
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).bddAbove_image hφ.norm.continuousOn
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    (hφ.measurable.mul (measurable_clamp_of_isCadlag hf)).aestronglyMeasurable
    (max K 0 * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs_uIcc : s ∈ uIcc a b := Ioc_subset_Icc_self hs
  have hmax_mem : max s 0 ∈ Icc 0 T :=
    ⟨le_max_right _ _, max_le (hs_uIcc.2.trans (le_max_left _ _)) (le_max_right _ _)⟩
  rw [norm_mul, Real.norm_eq_abs (f (max s 0))]
  exact mul_le_mul ((hK (mem_image_of_mem _ hs_uIcc)).trans (le_max_left _ _))
    (hM _ hmax_mem) (abs_nonneg _) hK0

private lemma intervalIntegrable_mul_of_isCadlag {f φ : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f s)) (hφ : Continuous φ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ φ s * f s) volume a b := by
  refine (intervalIntegrable_mul_clamp_of_isCadlag hf hφ a b).congr fun s hs ↦ ?_
  have hs0 : 0 ≤ s := (le_min ha hb).trans (uIoc_subset_uIcc hs).1
  simp [max_eq_left hs0]

private lemma ae_pathLeftLim_eq_of_isCadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f s)) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), pathLeftLim f s = f s := by
  let g : ℝ≥0 → ℝ := fun u ↦ f u
  have hcnt : {u : ℝ≥0 | g u ≠ Function.leftLim g u}.Countable :=
    MeasureTheory.countable_jump_ne_of_isCadlag hf
  have himg_cnt : (((↑) : ℝ≥0 → ℝ) '' {u : ℝ≥0 | g u ≠ Function.leftLim g u}).Countable :=
    hcnt.image _
  have hsub : {s : ℝ | 0 < s ∧ pathLeftLim f s ≠ f s} ⊆
      ((↑) : ℝ≥0 → ℝ) '' {u : ℝ≥0 | g u ≠ Function.leftLim g u} := by
    rintro s ⟨hs, hne⟩
    let u : ℝ≥0 := ⟨s, hs.le⟩
    have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    have hmap : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[<] u) (𝓝[<] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with v (hv : v < u); exact hv)
    have hlim_eq : pathLeftLim f s = Function.leftLim g u :=
      tendsto_nhds_unique ((tendsto_pathLeftLim hf hs).comp hmap) (hf.tendsto_nhdsLT_leftLim u)
    exact ⟨u, fun hge ↦ hne (hlim_eq.trans hge.symm), rfl⟩
  rw [ae_restrict_iff' measurableSet_Ioi, eventually_iff_exists_mem]
  refine ⟨({s : ℝ | 0 < s ∧ pathLeftLim f s ≠ f s})ᶜ, ?_, fun s hs hpos ↦ by
    by_contra hne; exact hs ⟨hpos, hne⟩⟩
  rw [mem_ae_iff, compl_compl]
  exact measure_mono_null hsub (himg_cnt.measure_zero volume)

/-- Pathwise Ornstein–Uhlenbeck trajectory driven by an arbitrary real path `ℓ : ℝ → ℝ` with
mean-reversion rate `γ` and initial state `x` at time `0`: equals `x` for `t ≤ 0`, and
`e^{-γ t} x + (ℓ t - e^{-γ t} ℓ 0) - γ ∫_0^t e^{-γ (t - s)} (ℓ s - ℓ 0) ds` for `t > 0`. -/
noncomputable def ornsteinUhlenbeckDrivenPath (γ x : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then x
  else Real.exp (-γ * t) * x + (ℓ t - Real.exp (-γ * t) * ℓ 0) -
    γ * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ s - ℓ 0)

/-- Definitional unfolding of `ProbabilityTheory.ornsteinUhlenbeckDrivenPath`. -/
theorem ornsteinUhlenbeckDrivenPath_def (γ x : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    ornsteinUhlenbeckDrivenPath γ x ℓ t =
      if t ≤ 0 then x
      else Real.exp (-γ * t) * x + (ℓ t - Real.exp (-γ * t) * ℓ 0) -
        γ * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ s - ℓ 0) := rfl

@[simp, grind =]
theorem ornsteinUhlenbeckDrivenPath_of_nonpos (γ x : ℝ) (ℓ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    ornsteinUhlenbeckDrivenPath γ x ℓ t = x := by
  rw [ornsteinUhlenbeckDrivenPath_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

@[grind =]
theorem ornsteinUhlenbeckDrivenPath_zero (γ x : ℝ) (ℓ : ℝ → ℝ) :
    ornsteinUhlenbeckDrivenPath γ x ℓ 0 = x :=
  ornsteinUhlenbeckDrivenPath_of_nonpos γ x ℓ le_rfl

/-- Evaluation of `ornsteinUhlenbeckDrivenPath` on `[0, ∞)`. -/
theorem ornsteinUhlenbeckDrivenPath_of_nonneg (γ x : ℝ) (ℓ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ornsteinUhlenbeckDrivenPath γ x ℓ t =
      Real.exp (-γ * t) * x + (ℓ t - Real.exp (-γ * t) * ℓ 0) -
        γ * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ s - ℓ 0) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [ornsteinUhlenbeckDrivenPath_def, ite_eq_right_iff.mpr fun h ↦ absurd hpos (not_lt.mpr h)]

/-- Evaluation of `ornsteinUhlenbeckDrivenPath` on `[0, ∞)` when `ℓ 0 = 0`. -/
theorem ornsteinUhlenbeckDrivenPath_of_nonneg_of_zero (γ x : ℝ) {ℓ : ℝ → ℝ} (hℓ0 : ℓ 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ornsteinUhlenbeckDrivenPath γ x ℓ t =
      Real.exp (-γ * t) * x + ℓ t -
        γ * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * ℓ s := by
  rw [ornsteinUhlenbeckDrivenPath_of_nonneg γ x ℓ ht, hℓ0]; simp

@[simp, grind =]
theorem ornsteinUhlenbeckDrivenPath_zero_rate (x : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    ornsteinUhlenbeckDrivenPath 0 x ℓ t = if t ≤ 0 then x else x + (ℓ t - ℓ 0) := by
  rw [ornsteinUhlenbeckDrivenPath_def]; split_ifs <;> simp

/-- Linearity of `ornsteinUhlenbeckDrivenPath` in the initial state and càdlàg driving path. -/
theorem ornsteinUhlenbeckDrivenPath_add (γ x₁ x₂ : ℝ) {ℓ₁ ℓ₂ : ℝ → ℝ}
    (hℓ₁ : IsCadlag (fun t : ℝ≥0 ↦ ℓ₁ t)) (hℓ₂ : IsCadlag (fun t : ℝ≥0 ↦ ℓ₂ t)) (t : ℝ) :
    ornsteinUhlenbeckDrivenPath γ (x₁ + x₂) (fun s ↦ ℓ₁ s + ℓ₂ s) t =
      ornsteinUhlenbeckDrivenPath γ x₁ ℓ₁ t + ornsteinUhlenbeckDrivenPath γ x₂ ℓ₂ t := by
  by_cases ht : t ≤ 0
  · simp [ht]
  · have ht_pos : 0 < t := not_le.mp ht
    rw [ornsteinUhlenbeckDrivenPath_of_nonneg _ _ _ ht_pos.le,
      ornsteinUhlenbeckDrivenPath_of_nonneg _ _ _ ht_pos.le,
      ornsteinUhlenbeckDrivenPath_of_nonneg _ _ _ ht_pos.le]
    have h1 : IntervalIntegrable (fun s ↦ Real.exp (-γ * (t - s)) * (ℓ₁ s - ℓ₁ 0)) volume 0 t :=
      intervalIntegrable_mul_of_isCadlag (hℓ₁.sub IsCadlag.const) (by fun_prop) le_rfl ht_pos.le
    have h2 : IntervalIntegrable (fun s ↦ Real.exp (-γ * (t - s)) * (ℓ₂ s - ℓ₂ 0)) volume 0 t :=
      intervalIntegrable_mul_of_isCadlag (hℓ₂.sub IsCadlag.const) (by fun_prop) le_rfl ht_pos.le
    have hsum : (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ₁ s + ℓ₂ s - (ℓ₁ 0 + ℓ₂ 0))) =
        (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ₁ s - ℓ₁ 0)) +
          ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ₂ s - ℓ₂ 0) := by
      rw [← intervalIntegral.integral_add h1 h2]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hsum]; ring

private def ouDriftPart (γ x : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-γ * t) * (x - ℓ 0) -
    γ * (Real.exp (-γ * t) * ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * (ℓ (max s 0) - ℓ 0))

private lemma ornsteinUhlenbeckDrivenPath_eq_add_ouDriftPart (γ x : ℝ) (ℓ : ℝ → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ornsteinUhlenbeckDrivenPath γ x ℓ t = ℓ t + ouDriftPart γ x ℓ t := by
  rw [ornsteinUhlenbeckDrivenPath_of_nonneg γ x ℓ ht]
  have hconv : (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ s - ℓ 0)) =
      Real.exp (-γ * t) * ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * (ℓ (max s 0) - ℓ 0) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [max_eq_left hs.1, show Real.exp (-γ * (t - s)) = Real.exp (-γ * t) * Real.exp (γ * s) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]
  rw [hconv, ouDriftPart]; ring

private lemma continuous_ouDriftPart (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) : Continuous (ouDriftPart γ x ℓ) := by
  have hprim : Continuous (fun t : ℝ ↦
      ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * (ℓ (max s 0) - ℓ 0)) :=
    intervalIntegral.continuous_primitive (fun a b ↦
      intervalIntegrable_mul_clamp_of_isCadlag (f := fun u ↦ ℓ u - ℓ 0)
        (hℓ.sub IsCadlag.const) (by fun_prop) a b) 0
  unfold ouDriftPart; fun_prop

/-- If `ℓ` is càdlàg on `[0, ∞)`, then `ornsteinUhlenbeckDrivenPath γ x ℓ` is càdlàg on `[0, ∞)`.
-/
theorem isCadlag_ornsteinUhlenbeckDrivenPath (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) :
    IsCadlag (fun t : ℝ≥0 ↦ ornsteinUhlenbeckDrivenPath γ x ℓ t) := by
  have heq : (fun t : ℝ≥0 ↦ ornsteinUhlenbeckDrivenPath γ x ℓ t) =
      (fun t : ℝ≥0 ↦ ℓ t) + fun t : ℝ≥0 ↦ ouDriftPart γ x ℓ t := by
    ext t; exact ornsteinUhlenbeckDrivenPath_eq_add_ouDriftPart γ x ℓ t.2
  rw [heq]
  exact hℓ.add ((continuous_ouDriftPart γ x hℓ).comp NNReal.continuous_coe).isCadlag

/-- Left limit of `ornsteinUhlenbeckDrivenPath γ x ℓ` at `t > 0` for a càdlàg path `ℓ`. -/
theorem pathLeftLim_ornsteinUhlenbeckDrivenPath (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) {t : ℝ} (ht : 0 < t) :
    pathLeftLim (ornsteinUhlenbeckDrivenPath γ x ℓ) t =
      Real.exp (-γ * t) * x + (pathLeftLim ℓ t - Real.exp (-γ * t) * ℓ 0) -
        γ * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ℓ s - ℓ 0) := by
  have htend : Tendsto (ornsteinUhlenbeckDrivenPath γ x ℓ) (𝓝[<] t)
      (𝓝 (pathLeftLim ℓ t + ouDriftPart γ x ℓ t)) := by
    refine ((tendsto_pathLeftLim hℓ ht).add
      (((continuous_ouDriftPart γ x hℓ).tendsto t).mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact (ornsteinUhlenbeckDrivenPath_eq_add_ouDriftPart γ x ℓ hs.1.le).symm
  rw [pathLeftLim_eq_of_tendsto ht htend]
  have h1 := ornsteinUhlenbeckDrivenPath_eq_add_ouDriftPart γ x ℓ ht.le
  rw [ornsteinUhlenbeckDrivenPath_of_nonneg γ x ℓ ht.le] at h1; linarith

/-- At every positive time `t > 0`, `ornsteinUhlenbeckDrivenPath γ x ℓ` has the exact same jump
as the driving càdlàg path `ℓ`. -/
theorem pathJump_ornsteinUhlenbeckDrivenPath (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) {t : ℝ} (ht : 0 < t) :
    pathJump (ornsteinUhlenbeckDrivenPath γ x ℓ) t = pathJump ℓ t := by
  rw [pathJump_def, pathJump_def, ornsteinUhlenbeckDrivenPath_of_nonneg γ x ℓ ht.le,
    pathLeftLim_ornsteinUhlenbeckDrivenPath γ x hℓ ht]
  ring

/-- `ornsteinUhlenbeckDrivenPath` preserves spectral positivity of paths. -/
theorem isSpectrallyPositivePath_ornsteinUhlenbeckDrivenPath (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsSpectrallyPositivePath ℓ) :
    IsSpectrallyPositivePath (ornsteinUhlenbeckDrivenPath γ x ℓ) := by
  refine ⟨isCadlag_ornsteinUhlenbeckDrivenPath γ x hℓ.1, fun t ht ↦ ?_⟩
  have hj := pathJump_ornsteinUhlenbeckDrivenPath γ x hℓ.1 ht
  rw [pathJump_def, pathJump_def] at hj; linarith [hℓ.2 ht]

/-- **Pathwise integral Langevin equation**: for any càdlàg driving path `ℓ` with `ℓ 0 = 0` and
any `t ≥ 0`, `X := ornsteinUhlenbeckDrivenPath γ x ℓ` satisfies
`X t = x - γ * ∫ s in 0..t, X s + ℓ t`. -/
theorem ornsteinUhlenbeckDrivenPath_eq_integral (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) (hℓ0 : ℓ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ornsteinUhlenbeckDrivenPath γ x ℓ t =
      x - γ * (∫ s in (0 : ℝ)..t, ornsteinUhlenbeckDrivenPath γ x ℓ s) + ℓ t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * ℓ (max s 0)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ intervalIntegrable_mul_clamp_of_isCadlag hℓ (by fun_prop) a b
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  let C : ℝ → ℝ := fun r ↦ Real.exp (-γ * r) * x - γ * (Real.exp (-γ * r) * F r)
  have hC_eq : C = ouDriftPart γ x ℓ := by
    ext r; simp [C, ouDriftPart, F, g, hℓ0]
  have hC_cont : Continuous C := hC_eq ▸ continuous_ouDriftPart γ x hℓ
  have hF_rderiv : ∀ r > 0, HasDerivWithinAt F (g r) (Ioi r) r := fun r hr ↦ by
    have hsm : StronglyMeasurableAtFilter g (𝓝[>] r) volume :=
      ((Continuous.measurable (by fun_prop)).mul
        (measurable_clamp_of_isCadlag hℓ)).stronglyMeasurable.stronglyMeasurableAtFilter
    have hrc : ContinuousWithinAt g (Ioi r) r := by
      refine (((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (γ * s)).continuousWithinAt).mul
        (continuousWithinAt_Ioi_of_isCadlag hℓ hr.le)).congr
        (fun s (hs : r < s) ↦ by simp [g, max_eq_left (hr.trans hs).le])
        (by simp [g, max_eq_left hr.le])
    exact (intervalIntegral.integral_hasDerivWithinAt_right (hg_int 0 r)
      (s := Ici r) (t := Ioi r) hsm hrc).mono Ioi_subset_Ici_self
  have hC_rderiv : ∀ r ∈ Ioo 0 t,
      HasDerivWithinAt C (-γ * ornsteinUhlenbeckDrivenPath γ x ℓ r) (Ioi r) r := by
    intro r hr
    have hexp_d : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-γ * u))
        (-γ * Real.exp (-γ * r)) (Ioi r) r := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -γ * u) (-γ) r := by
        simpa using (hasDerivAt_id r).const_mul (-γ)
      exact (hlin.exp.congr_deriv (by ring)).hasDerivWithinAt
    have hd : HasDerivWithinAt C
        ((-γ * Real.exp (-γ * r)) * x -
          γ * ((-γ * Real.exp (-γ * r)) * F r + Real.exp (-γ * r) * g r)) (Ioi r) r :=
      (hexp_d.mul_const x).sub ((hexp_d.mul (hF_rderiv r hr.1)).const_mul γ)
    refine hd.congr_deriv ?_
    rw [ornsteinUhlenbeckDrivenPath_eq_add_ouDriftPart γ x ℓ hr.1.le, ← hC_eq]
    dsimp only [C, g]; rw [max_eq_left hr.1.le]
    have h1 : Real.exp (-γ * r) * Real.exp (γ * r) = 1 := by rw [← Real.exp_add]; simp
    linear_combination -γ * (ℓ r) * h1
  have hX_int : IntervalIntegrable (fun s ↦ -γ * ornsteinUhlenbeckDrivenPath γ x ℓ s)
      volume 0 t :=
    intervalIntegrable_mul_of_isCadlag (isCadlag_ornsteinUhlenbeckDrivenPath γ x hℓ)
      (φ := fun _ ↦ -γ) continuous_const le_rfl ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hC_cont.continuousOn
    hC_rderiv hX_int
  rw [intervalIntegral.integral_const_mul] at hftc
  have hC0 : C 0 = x := by simp [C, F]
  have hCt := ornsteinUhlenbeckDrivenPath_eq_add_ouDriftPart γ x ℓ ht
  rw [← hC_eq] at hCt; linarith

/-- **Pathwise integral Langevin equation with predictable left limits (`\eqref{eq:orn-uhl-sde}`)**:
for any càdlàg driving path `ℓ` with `ℓ 0 = 0` and `t ≥ 0`, `X := ornsteinUhlenbeckDrivenPath γ x ℓ`
satisfies `X t = x - γ * ∫ s in 0..t, pathLeftLim X s + ℓ t`. -/
theorem ornsteinUhlenbeckDrivenPath_eq_integral_pathLeftLim (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) (hℓ0 : ℓ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ornsteinUhlenbeckDrivenPath γ x ℓ t =
      x - γ * (∫ s in (0 : ℝ)..t, pathLeftLim (ornsteinUhlenbeckDrivenPath γ x ℓ) s) + ℓ t := by
  rw [ornsteinUhlenbeckDrivenPath_eq_integral γ x hℓ hℓ0 ht]
  have hae : (fun s ↦ pathLeftLim (ornsteinUhlenbeckDrivenPath γ x ℓ) s) =ᵐ[volume.restrict
      (uIoc 0 t)] ornsteinUhlenbeckDrivenPath γ x ℓ := by
    rw [uIoc_of_le ht]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
      (ae_pathLeftLim_eq_of_isCadlag (isCadlag_ornsteinUhlenbeckDrivenPath γ x hℓ))
  rw [intervalIntegral.integral_congr_ae_restrict hae]

/-- **Uniqueness of càdlàg solutions to the pathwise integral Langevin equation
(`\eqref{eq:orn-uhl-sde-sol}`)**: if `Y` is càdlàg on `[0, ∞)` and satisfies
`Y t = x - γ * ∫ s in 0..t, pathLeftLim Y s + ℓ t` for all `t ≥ 0` with càdlàg `ℓ` and `ℓ 0 = 0`,
then `Y t = ornsteinUhlenbeckDrivenPath γ x ℓ t` for all `t ≥ 0`. -/
theorem eq_ornsteinUhlenbeckDrivenPath_of_integral_pathLeftLim (γ x : ℝ) {ℓ Y : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) (hℓ0 : ℓ 0 = 0)
    (hY : IsCadlag (fun t : ℝ≥0 ↦ Y t))
    (hY_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → Y t = x - γ * (∫ s in (0 : ℝ)..t, pathLeftLim Y s) + ℓ t) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → Y t = ornsteinUhlenbeckDrivenPath γ x ℓ t := by
  let X := ornsteinUhlenbeckDrivenPath γ x ℓ
  have hXc : IsCadlag (fun t : ℝ≥0 ↦ X t) := isCadlag_ornsteinUhlenbeckDrivenPath γ x hℓ
  let d : ℝ → ℝ := fun s ↦ Y (max s 0) - X (max s 0)
  have hd_cad : IsCadlag (fun t : ℝ≥0 ↦ d t) := by
    have heq : (fun t : ℝ≥0 ↦ d t) = (fun t : ℝ≥0 ↦ Y t) - fun t : ℝ≥0 ↦ X t := by
      ext t; simp [d]
    rw [heq]; exact hY.sub hXc
  have hd_int : ∀ a b : ℝ, IntervalIntegrable d volume a b := fun a b ↦
    (intervalIntegrable_mul_clamp_of_isCadlag hd_cad (φ := fun _ ↦ (1 : ℝ))
      continuous_const a b).congr fun s _ ↦ by simp [d]
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, d s
  have hd_eq_I : ∀ r ≥ 0, d r = -γ * I r := fun r hr ↦ by
    have hY_r : Y r = x - γ * (∫ s in (0 : ℝ)..r, Y s) + ℓ r := by
      rw [hY_eq hr]
      have hae : pathLeftLim Y =ᵐ[volume.restrict (uIoc 0 r)] Y := by
        rw [uIoc_of_le hr]
        exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
          (ae_pathLeftLim_eq_of_isCadlag hY)
      rw [intervalIntegral.integral_congr_ae_restrict hae]
    have hX_r : X r = x - γ * (∫ s in (0 : ℝ)..r, X s) + ℓ r :=
      ornsteinUhlenbeckDrivenPath_eq_integral γ x hℓ hℓ0 hr
    have h1 : IntervalIntegrable Y volume 0 r := by
      simpa using intervalIntegrable_mul_of_isCadlag hY (φ := fun _ ↦ (1 : ℝ))
        continuous_const le_rfl hr
    have h2 : IntervalIntegrable X volume 0 r := by
      simpa using intervalIntegrable_mul_of_isCadlag hXc (φ := fun _ ↦ (1 : ℝ))
        continuous_const le_rfl hr
    have hsub : (∫ s in (0 : ℝ)..r, Y s) - (∫ s in (0 : ℝ)..r, X s) = I r := by
      rw [← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr] at hs; simp [d, max_eq_left hs.1]
    have hd_r : d r = Y r - X r := by simp [d, max_eq_left hr]
    linear_combination hd_r + hY_r - hX_r - γ * hsub
  have hd_cont : Continuous d := by
    have heq : d = fun s ↦ -γ * I (max s 0) := by
      ext s; rw [show d s = d (max s 0) by simp [d], hd_eq_I (max s 0) (le_max_right _ _)]
    have hI_cont : Continuous I := intervalIntegral.continuous_primitive hd_int 0
    rw [heq]; fun_prop
  have hI_deriv : ∀ r : ℝ, HasDerivAt I (d r) r :=
    fun r ↦ (hd_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  let G : ℝ → ℝ := fun r ↦ Real.exp (γ * r) * I r
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (Real.exp (γ * r) * (γ * I r + d r)) r := fun r ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (γ * u)) (γ * Real.exp (γ * r)) r := by
      have hlin : HasDerivAt (fun u : ℝ ↦ γ * u) γ r := by
        simpa using (hasDerivAt_id r).const_mul γ
      exact hlin.exp.congr_deriv (by ring)
    exact (hexp.mul (hI_deriv r)).congr_deriv (by ring)
  intro t ht
  have hG_zero : G t = 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [G, I]
    · have hconst : ∀ r ∈ interior (Icc (0 : ℝ) t), deriv G r = 0 := by
        rw [interior_Icc]; intro r hr
        rw [(hG_deriv r).deriv, hd_eq_I r hr.1.le]; ring
      have hG_cont : ContinuousOn G (Icc 0 t) :=
        fun r _ ↦ (hG_deriv r).continuousAt.continuousWithinAt
      have hG_diff : DifferentiableOn ℝ G (interior (Icc 0 t)) :=
        fun r _ ↦ (hG_deriv r).differentiableAt.differentiableWithinAt
      have hle1 := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le
        hG_cont hG_diff (fun r hr ↦ (hconst r hr).le) 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
      have hle2 := (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv
        hG_cont hG_diff (fun r hr ↦ (hconst r hr).ge) 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
      have hG0 : G 0 = 0 := by simp [G, I]
      linarith
  have hIt : I t = 0 := (mul_eq_zero.mp hG_zero).resolve_left (Real.exp_pos _).ne'
  have hdt : d t = 0 := by rw [hd_eq_I t ht, hIt, mul_zero]
  have hdt' : Y t - X t = 0 := by simpa [d, max_eq_left ht] using hdt
  exact sub_eq_zero.mp hdt'

/-- **Semigroup shift / flow property** of `ornsteinUhlenbeckDrivenPath`: advancing for time `t + h`
equals advancing for time `h` from `ornsteinUhlenbeckDrivenPath γ x ℓ t` driven by the shifted
increment path `u ↦ ℓ (t + max u 0) - ℓ t`. -/
theorem ornsteinUhlenbeckDrivenPath_add_time (γ x : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : IsCadlag (fun t : ℝ≥0 ↦ ℓ t)) (hℓ0 : ℓ 0 = 0) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    ornsteinUhlenbeckDrivenPath γ x ℓ (t + h) =
      ornsteinUhlenbeckDrivenPath γ (ornsteinUhlenbeckDrivenPath γ x ℓ t)
        (fun u ↦ ℓ (t + max u 0) - ℓ t) h := by
  let ℓ' : ℝ → ℝ := fun u ↦ ℓ (t + max u 0) - ℓ t
  have hℓ'0 : ℓ' 0 = 0 := by simp [ℓ']
  rw [ornsteinUhlenbeckDrivenPath_of_nonneg_of_zero γ x hℓ0 (add_nonneg ht hh),
    ornsteinUhlenbeckDrivenPath_of_nonneg_of_zero γ _ hℓ'0 hh,
    ornsteinUhlenbeckDrivenPath_of_nonneg_of_zero γ x hℓ0 ht]
  have hint_all : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun s ↦ Real.exp (-γ * (t + h - s)) * ℓ s) volume a b :=
    fun a b ha hb ↦ intervalIntegrable_mul_of_isCadlag hℓ (by fun_prop) ha hb
  have hsplit : (∫ s in (0 : ℝ)..(t + h), Real.exp (-γ * (t + h - s)) * ℓ s) =
      (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t + h - s)) * ℓ s) +
        ∫ s in t..(t + h), Real.exp (-γ * (t + h - s)) * ℓ s :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_all 0 t le_rfl ht)
      (hint_all t (t + h) ht (add_nonneg ht hh))).symm
  have hfirst : (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t + h - s)) * ℓ s) =
      Real.exp (-γ * h) * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * ℓ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show Real.exp (-γ * (t + h - s)) = Real.exp (-γ * h) * Real.exp (-γ * (t - s)) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]
  have hshift : (∫ s in t..(t + h), Real.exp (-γ * (t + h - s)) * ℓ s) =
      ∫ u in (0 : ℝ)..h, Real.exp (-γ * (h - u)) * ℓ (t + max u 0) := by
    have hcomp := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h)
      (fun s ↦ Real.exp (-γ * (t + h - s)) * ℓ s) t
    rw [add_zero] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hh] at hu
    rw [max_eq_left hu.1, show t + h - (t + u) = h - u by ring]
  have hconst_int : γ * (∫ u in (0 : ℝ)..h, Real.exp (-γ * (h - u)) * ℓ t) =
      (1 - Real.exp (-γ * h)) * ℓ t := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · simp
    · have hd : ∀ u ∈ uIcc (0 : ℝ) h,
          HasDerivAt (fun s : ℝ ↦ (Real.exp (-γ * (h - s)) / γ) * ℓ t)
            (Real.exp (-γ * (h - u)) * ℓ t) u := fun u _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -γ * (h - s)) γ u := by
          simpa using (((hasDerivAt_id u).const_sub h).const_mul (-γ)).congr_deriv (by ring)
        exact ((hlin.exp.div_const γ).mul_const (ℓ t)).congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 h)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; field_simp
  have hsub_ℓ' : γ * (∫ u in (0 : ℝ)..h, Real.exp (-γ * (h - u)) * ℓ' u) =
      γ * (∫ u in (0 : ℝ)..h, Real.exp (-γ * (h - u)) * ℓ (t + max u 0)) -
        (1 - Real.exp (-γ * h)) * ℓ t := by
    have h1 : IntervalIntegrable (fun u ↦ Real.exp (-γ * (h - u)) * ℓ (t + max u 0))
        volume 0 h := by
      let t' : ℝ≥0 := ⟨t, ht⟩
      have hcad_shift : IsCadlag (fun v : ℝ≥0 ↦ ℓ (t + max (v : ℝ) 0)) := by
        have hfun : (fun v : ℝ≥0 ↦ ℓ (t + max (v : ℝ) 0)) =
            fun v : ℝ≥0 ↦ ℓ ((t' + v : ℝ≥0) : ℝ) := by
          ext v; change ℓ (t + max (v : ℝ) 0) = ℓ (t + (v : ℝ))
          rw [max_eq_left v.coe_nonneg]
        rw [hfun]
        exact ⟨fun v ↦ (hℓ.isRightContinuous (t' + v)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_const.add continuous_id).tendsto v).mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with w (hw : v < w)
                change t' + v < t' + w; exact add_lt_add_right hw t')),
        fun v ↦ let ⟨l, hl⟩ := hℓ.tendsto_nhdsLT (t' + v)
          ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_const.add continuous_id).tendsto v).mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with w (hw : w < v)
                change t' + w < t' + v; exact add_lt_add_right hw t'))⟩⟩
      exact intervalIntegrable_mul_of_isCadlag hcad_shift (by fun_prop) le_rfl hh
    have h2 : IntervalIntegrable (fun u ↦ Real.exp (-γ * (h - u)) * ℓ t) volume 0 h :=
      Continuous.intervalIntegrable (by fun_prop) 0 h
    rw [show (fun u ↦ Real.exp (-γ * (h - u)) * ℓ' u) =
        fun u ↦ Real.exp (-γ * (h - u)) * ℓ (t + max u 0) - Real.exp (-γ * (h - u)) * ℓ t by
      ext u; dsimp [ℓ']; ring, intervalIntegral.integral_sub h1 h2, mul_sub, hconst_int]
  have hexp_add : Real.exp (-γ * (t + h)) = Real.exp (-γ * h) * Real.exp (-γ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hℓ'_h : ℓ' h = ℓ (t + h) - ℓ t := by simp [ℓ', max_eq_left hh]
  rw [hsplit, hfirst, hshift, hsub_ℓ', hexp_add, hℓ'_h]; ring

end Papers.arxiv_2411_08796
