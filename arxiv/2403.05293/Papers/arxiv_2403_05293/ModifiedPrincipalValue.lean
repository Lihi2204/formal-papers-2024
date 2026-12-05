module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy Principal Value and Modified Cauchy Principal Value Foundations

This module formalizes the single-pole and multi-pole Cauchy principal value and $\lambda$-weighted
modified Cauchy principal value definitions from Appendix A (`\label{app:sec:notations}`, equation
`\label{mpv}`) of Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`), together with isolation
radii and basic single-pole invariance properties.

All results in this module rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2403_05293.HasCauchyPVAtPole`, `Papers.arxiv_2403_05293.cauchyPVAtPole`,
  `Papers.arxiv_2403_05293.HasModifiedPVAtPole`, `Papers.arxiv_2403_05293.modifiedPVAtPole`:
  single-pole Cauchy principal value and $\lambda$-weighted modified Cauchy principal value on
  $[T - \varepsilon, T + \varepsilon]$, with radius-change invariance and asymmetric-weight
  equivalence.
* `Papers.arxiv_2403_05293.IsIsolationRadiiOn`,
  `Papers.arxiv_2403_05293.HasModifiedPVChain`, `Papers.arxiv_2403_05293.HasCauchyPVChain`,
  `Papers.arxiv_2403_05293.HasModifiedPVOn`, `Papers.arxiv_2403_05293.modifiedPVOn`,
  `Papers.arxiv_2403_05293.HasCauchyPVOn`, `Papers.arxiv_2403_05293.cauchyPVOn`,
  `Papers.arxiv_2403_05293.mem_sorted_poles_iff`:
  multi-pole principal value predicates and values on $[0, \tau]$ and existence of uniform
  isolation radii (`Papers.arxiv_2403_05293.exists_isIsolationRadiiOn`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped Interval Topology

/-- Restrict interval integrability from `[a, d]` to any subinterval `[b, c]`. -/
theorem intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a d : ℝ} (h : IntervalIntegrable f volume a d)
    (b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IntervalIntegrable f volume b c :=
  h.mono_set (by
    rw [uIcc_of_le hbc, uIcc_of_le (hab.trans (hbc.trans hcd))]
    exact Icc_subset_Icc hab hcd)

/-- A function continuous on a set containing `[a, b]` (`a ≤ b`) is interval integrable on
`[a, b]`. -/
theorem intervalIntegrable_of_continuousOn_Icc {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ s) : IntervalIntegrable f volume a b :=
  (hf.mono (by rwa [uIcc_of_le hab])).intervalIntegrable

/-! ### Local Single-Pole Cauchy Principal Value and Modified Principal Value -/

/-- `HasCauchyPVAtPole f T ε v` holds when `ε > 0`, `f` is integrable on `[T - ε, T - δ]` and
`[T + δ, T + ε]` for small `δ > 0`, and the symmetric excised integrals tend to `v` as `δ → 0⁺`. -/
def HasCauchyPVAtPole (f : ℝ → ℝ) (T ε v : ℝ) : Prop :=
  0 < ε ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ),
    IntervalIntegrable f volume (T - ε) (T - δ) ∧ IntervalIntegrable f volume (T + δ) (T + ε)) ∧
    Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) + ∫ t in (T + δ)..(T + ε), f t)
      (𝓝[>] 0) (𝓝 v)

theorem hasCauchyPVAtPole_def (f : ℝ → ℝ) (T ε v : ℝ) :
    HasCauchyPVAtPole f T ε v ↔ 0 < ε ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntervalIntegrable f volume (T - ε) (T - δ) ∧ IntervalIntegrable f volume (T + δ) (T + ε)) ∧
      Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) + ∫ t in (T + δ)..(T + ε), f t)
        (𝓝[>] 0) (𝓝 v) := by rfl

@[simp]
theorem hasCauchyPVAtPole_iff {f : ℝ → ℝ} {T ε v : ℝ} :
    HasCauchyPVAtPole f T ε v ↔ 0 < ε ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntervalIntegrable f volume (T - ε) (T - δ) ∧ IntervalIntegrable f volume (T + δ) (T + ε)) ∧
      Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) + ∫ t in (T + δ)..(T + ε), f t)
        (𝓝[>] 0) (𝓝 v) := by rfl

/-- Cauchy principal value $\mathrm{p.v.} \int_{T - \varepsilon}^{T + \varepsilon} f(t)\,dt$ at an
isolated pole `T` with radius `ε`. -/
noncomputable def cauchyPVAtPole (f : ℝ → ℝ) (T ε : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ))
    (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) + ∫ t in (T + δ)..(T + ε), f t)

theorem cauchyPVAtPole_def (f : ℝ → ℝ) (T ε : ℝ) :
    cauchyPVAtPole f T ε = limUnder (𝓝[>] (0 : ℝ))
      (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) + ∫ t in (T + δ)..(T + ε), f t) := by rfl

/-- `HasModifiedPVAtPole lam f T ε v` holds when `ε > 0`, `f` is integrable on `[T - ε, T - δ]`
and `[T + δ, T + ε]` for small `δ > 0`, and the $\lambda$-exponentially weighted excised integrals
tend to `v` as `δ → 0⁺`. -/
def HasModifiedPVAtPole (lam : ℝ) (f : ℝ → ℝ) (T ε v : ℝ) : Prop :=
  0 < ε ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ),
    IntervalIntegrable f volume (T - ε) (T - δ) ∧ IntervalIntegrable f volume (T + δ) (T + ε)) ∧
    Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) * Real.exp (δ / lam) +
      (∫ t in (T + δ)..(T + ε), f t) * Real.exp (-δ / lam)) (𝓝[>] 0) (𝓝 v)

theorem hasModifiedPVAtPole_def (lam : ℝ) (f : ℝ → ℝ) (T ε v : ℝ) :
    HasModifiedPVAtPole lam f T ε v ↔ 0 < ε ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntervalIntegrable f volume (T - ε) (T - δ) ∧ IntervalIntegrable f volume (T + δ) (T + ε)) ∧
      Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) * Real.exp (δ / lam) +
        (∫ t in (T + δ)..(T + ε), f t) * Real.exp (-δ / lam)) (𝓝[>] 0) (𝓝 v) := by rfl

@[simp]
theorem hasModifiedPVAtPole_iff {lam : ℝ} {f : ℝ → ℝ} {T ε v : ℝ} :
    HasModifiedPVAtPole lam f T ε v ↔ 0 < ε ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntervalIntegrable f volume (T - ε) (T - δ) ∧ IntervalIntegrable f volume (T + δ) (T + ε)) ∧
      Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) * Real.exp (δ / lam) +
        (∫ t in (T + δ)..(T + ε), f t) * Real.exp (-δ / lam)) (𝓝[>] 0) (𝓝 v) := by rfl

/-- Modified Cauchy principal value
$\mathrm{m.p.v.} \int_{T - \varepsilon}^{T + \varepsilon} f(t)\,dt$ with parameter `lam` at an
isolated pole `T` with radius `ε`. -/
noncomputable def modifiedPVAtPole (lam : ℝ) (f : ℝ → ℝ) (T ε : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) * Real.exp (δ / lam) +
    (∫ t in (T + δ)..(T + ε), f t) * Real.exp (-δ / lam))

theorem modifiedPVAtPole_def (lam : ℝ) (f : ℝ → ℝ) (T ε : ℝ) :
    modifiedPVAtPole lam f T ε = limUnder (𝓝[>] (0 : ℝ))
      (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) * Real.exp (δ / lam) +
        (∫ t in (T + δ)..(T + ε), f t) * Real.exp (-δ / lam)) := by rfl

/-- `HasCauchyPVAtPole` is the `lam = 0` specialization of `HasModifiedPVAtPole`. -/
theorem hasCauchyPVAtPole_iff_zero {f : ℝ → ℝ} {T ε v : ℝ} :
    HasCauchyPVAtPole f T ε v ↔ HasModifiedPVAtPole 0 f T ε v := by
  simp [hasCauchyPVAtPole_iff, hasModifiedPVAtPole_iff]

theorem HasCauchyPVAtPole.unique {f : ℝ → ℝ} {T ε v₁ v₂ : ℝ}
    (h₁ : HasCauchyPVAtPole f T ε v₁) (h₂ : HasCauchyPVAtPole f T ε v₂) : v₁ = v₂ :=
  tendsto_nhds_unique h₁.2.2 h₂.2.2

theorem HasCauchyPVAtPole.cauchyPVAtPole_eq {f : ℝ → ℝ} {T ε v : ℝ}
    (h : HasCauchyPVAtPole f T ε v) : cauchyPVAtPole f T ε = v := h.2.2.limUnder_eq

theorem HasModifiedPVAtPole.unique {lam : ℝ} {f : ℝ → ℝ} {T ε v₁ v₂ : ℝ}
    (h₁ : HasModifiedPVAtPole lam f T ε v₁) (h₂ : HasModifiedPVAtPole lam f T ε v₂) : v₁ = v₂ :=
  tendsto_nhds_unique h₁.2.2 h₂.2.2

theorem HasModifiedPVAtPole.modifiedPVAtPole_eq {lam : ℝ} {f : ℝ → ℝ} {T ε v : ℝ}
    (h : HasModifiedPVAtPole lam f T ε v) : modifiedPVAtPole lam f T ε = v := h.2.2.limUnder_eq

/-- `Real.exp (c * δ)` tends to `1` as `δ → 0⁺`. -/
theorem tendsto_exp_mul_nhdsGT_zero (c : ℝ) :
    Tendsto (fun δ : ℝ ↦ Real.exp (c * δ)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun δ : ℝ ↦ Real.exp (c * δ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h := hcont.tendsto 0
  rw [mul_zero, Real.exp_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `Real.exp (δ / lam)` tends to `1` as `δ → 0⁺`. -/
private lemma tendsto_exp_div_lam (lam : ℝ) :
    Tendsto (fun δ : ℝ ↦ Real.exp (δ / lam)) (𝓝[>] 0) (𝓝 1) := by
  simpa [div_eq_inv_mul] using tendsto_exp_mul_nhdsGT_zero lam⁻¹

/-- `Real.exp (-δ / lam)` tends to `1` as `δ → 0⁺`. -/
private lemma tendsto_exp_neg_div_lam (lam : ℝ) :
    Tendsto (fun δ : ℝ ↦ Real.exp (-δ / lam)) (𝓝[>] 0) (𝓝 1) := by
  simpa [neg_div, div_eq_inv_mul] using tendsto_exp_mul_nhdsGT_zero (-lam⁻¹)

/-- Equivalence between symmetric exponential weights $e^{\pm \delta / \lambda}$ and the
asymmetric weight $e^{2\delta / \lambda}$ on the left excised integral. -/
theorem tendsto_modifiedPV_weights_iff_asymmetric (lam : ℝ) (I_left I_right : ℝ → ℝ) (v : ℝ) :
    Tendsto (fun δ : ℝ ↦ I_left δ * Real.exp (δ / lam) + I_right δ * Real.exp (-δ / lam))
      (𝓝[>] 0) (𝓝 v) ↔
    Tendsto (fun δ : ℝ ↦ I_left δ * Real.exp (2 * δ / lam) + I_right δ) (𝓝[>] 0) (𝓝 v) := by
  constructor
  · intro h
    have hmul := (tendsto_exp_div_lam lam).mul h; rw [one_mul] at hmul
    refine hmul.congr fun δ ↦ ?_
    have h1 : Real.exp (δ / lam) * Real.exp (δ / lam) = Real.exp (2 * δ / lam) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (δ / lam) * Real.exp (-δ / lam) = 1 := by
      rw [← Real.exp_add, show δ / lam + -δ / lam = 0 by ring, Real.exp_zero]
    calc Real.exp (δ / lam) * (I_left δ * Real.exp (δ / lam) + I_right δ * Real.exp (-δ / lam))
        = I_left δ * (Real.exp (δ / lam) * Real.exp (δ / lam)) +
            I_right δ * (Real.exp (δ / lam) * Real.exp (-δ / lam)) := by ring
      _ = I_left δ * Real.exp (2 * δ / lam) + I_right δ := by rw [h1, h2, mul_one]
  · intro h
    have hmul := (tendsto_exp_neg_div_lam lam).mul h; rw [one_mul] at hmul
    refine hmul.congr fun δ ↦ ?_
    have h1 : Real.exp (-δ / lam) * Real.exp (2 * δ / lam) = Real.exp (δ / lam) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-δ / lam) * (I_left δ * Real.exp (2 * δ / lam) + I_right δ)
        = I_left δ * (Real.exp (-δ / lam) * Real.exp (2 * δ / lam)) +
            I_right δ * Real.exp (-δ / lam) := by ring
      _ = I_left δ * Real.exp (δ / lam) + I_right δ * Real.exp (-δ / lam) := by rw [h1]

private lemma eventually_ii_of_continuousOn_punctured {f : ℝ → ℝ} {T ε : ℝ}
    (hε : 0 < ε) (hf : ContinuousOn f (Icc (T - ε) (T + ε) \ {T})) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntervalIntegrable f volume (T - ε) (T - δ) ∧
        IntervalIntegrable f volume (T + δ) (T + ε) := by
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  refine ⟨intervalIntegrable_of_continuousOn_Icc hf (T - ε) (T - δ) (by linarith [hδ.2])
      fun x hx ↦ ⟨⟨hx.1, by linarith [hx.2, hδ.1]⟩, fun h ↦ by
        rw [mem_singleton_iff] at h; linarith [hx.2, hδ.1]⟩,
    intervalIntegrable_of_continuousOn_Icc hf (T + δ) (T + ε) (by linarith [hδ.2])
      fun x hx ↦ ⟨⟨by linarith [hx.1, hδ.1], hx.2⟩, fun h ↦ by
        rw [mem_singleton_iff] at h; linarith [hx.1, hδ.1]⟩⟩

theorem hasModifiedPVAtPole_iff_tendsto_of_continuousOn {lam : ℝ} {f : ℝ → ℝ} {T ε v : ℝ}
    (hε : 0 < ε) (hf : ContinuousOn f (Icc (T - ε) (T + ε) \ {T})) :
    HasModifiedPVAtPole lam f T ε v ↔
      Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) * Real.exp (δ / lam) +
        (∫ t in (T + δ)..(T + ε), f t) * Real.exp (-δ / lam)) (𝓝[>] 0) (𝓝 v) :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hε, eventually_ii_of_continuousOn_punctured hε hf, h⟩⟩

theorem hasCauchyPVAtPole_iff_tendsto_of_continuousOn {f : ℝ → ℝ} {T ε v : ℝ}
    (hε : 0 < ε) (hf : ContinuousOn f (Icc (T - ε) (T + ε) \ {T})) :
    HasCauchyPVAtPole f T ε v ↔
      Tendsto (fun δ : ℝ ↦ (∫ t in (T - ε)..(T - δ), f t) + ∫ t in (T + δ)..(T + ε), f t)
        (𝓝[>] 0) (𝓝 v) :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hε, eventually_ii_of_continuousOn_punctured hε hf, h⟩⟩

theorem HasModifiedPVAtPole.congr {lam : ℝ} {f g : ℝ → ℝ} {T ε v : ℝ}
    (hf : HasModifiedPVAtPole lam f T ε v)
    (heq : ∀ t ∈ Icc (T - ε) (T + ε) \ {T}, f t = g t) :
    HasModifiedPVAtPole lam g T ε v := by
  refine ⟨hf.1, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hf.1, hf.2.1] with δ hδ hfg
    have hL : EqOn f g (uIcc (T - ε) (T - δ)) := by
      rw [uIcc_of_le (by linarith [hδ.2])]
      exact fun x hx ↦ heq x ⟨⟨hx.1, by linarith [hx.2, hδ.1, hf.1]⟩, fun h ↦ by
        rw [mem_singleton_iff] at h; linarith [hx.2, hδ.1]⟩
    have hR : EqOn f g (uIcc (T + δ) (T + ε)) := by
      rw [uIcc_of_le (by linarith [hδ.2])]
      exact fun x hx ↦ heq x ⟨⟨by linarith [hx.1, hδ.1, hf.1], hx.2⟩, fun h ↦ by
        rw [mem_singleton_iff] at h; linarith [hx.1, hδ.1]⟩
    exact ⟨hfg.1.congr (hL.mono uIoc_subset_uIcc), hfg.2.congr (hR.mono uIoc_subset_uIcc)⟩
  · refine hf.2.2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hf.1] with δ hδ
    have hL : EqOn f g (uIcc (T - ε) (T - δ)) := by
      rw [uIcc_of_le (by linarith [hδ.2])]
      exact fun x hx ↦ heq x ⟨⟨hx.1, by linarith [hx.2, hδ.1, hf.1]⟩, fun h ↦ by
        rw [mem_singleton_iff] at h; linarith [hx.2, hδ.1]⟩
    have hR : EqOn f g (uIcc (T + δ) (T + ε)) := by
      rw [uIcc_of_le (by linarith [hδ.2])]
      exact fun x hx ↦ heq x ⟨⟨by linarith [hx.1, hδ.1, hf.1], hx.2⟩, fun h ↦ by
        rw [mem_singleton_iff] at h; linarith [hx.1, hδ.1]⟩
    rw [intervalIntegral.integral_congr hL, intervalIntegral.integral_congr hR]

theorem HasModifiedPVAtPole.add {lam : ℝ} {f g : ℝ → ℝ} {T ε vf vg : ℝ}
    (hf : HasModifiedPVAtPole lam f T ε vf) (hg : HasModifiedPVAtPole lam g T ε vg) :
    HasModifiedPVAtPole lam (fun t ↦ f t + g t) T ε (vf + vg) := by
  refine ⟨hf.1, ?_, ?_⟩
  · filter_upwards [hf.2.1, hg.2.1] with δ hδf hδg using ⟨hδf.1.add hδg.1, hδf.2.add hδg.2⟩
  · refine (hf.2.2.add hg.2.2).congr' ?_
    filter_upwards [hf.2.1, hg.2.1] with δ hδf hδg
    rw [intervalIntegral.integral_add hδf.1 hδg.1, intervalIntegral.integral_add hδf.2 hδg.2]; ring

theorem HasModifiedPVAtPole.const_mul {lam : ℝ} {f : ℝ → ℝ} {T ε v : ℝ}
    (hf : HasModifiedPVAtPole lam f T ε v) (c : ℝ) :
    HasModifiedPVAtPole lam (fun t ↦ c * f t) T ε (c * v) := by
  refine ⟨hf.1, ?_, ?_⟩
  · filter_upwards [hf.2.1] with δ hδ using ⟨hδ.1.const_mul c, hδ.2.const_mul c⟩
  · refine (tendsto_const_nhds.mul hf.2.2).congr' ?_
    filter_upwards [hf.2.1] with δ _
    simp only [intervalIntegral.integral_const_mul]; ring

theorem HasModifiedPVAtPole.of_intervalIntegrable (lam : ℝ) {f : ℝ → ℝ} {T ε : ℝ}
    (hε : 0 < ε) (hf : IntervalIntegrable f volume (T - ε) (T + ε)) :
    HasModifiedPVAtPole lam f T ε (∫ t in (T - ε)..(T + ε), f t) := by
  refine ⟨hε, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    exact ⟨intervalIntegrable_mono_Icc hf (T - ε) (T - δ) le_rfl
        (by linarith [hδ.2]) (by linarith [hδ.1]),
      intervalIntegrable_mono_Icc hf (T + δ) (T + ε)
        (by linarith [hδ.1]) (by linarith [hδ.2]) le_rfl⟩
  · have hprimL := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
    have hprimR : ContinuousOn (fun a ↦ ∫ t in a..(T + ε), f t) [[T - ε, T + ε]] := by
      have hsymm := (intervalIntegral.continuousOn_primitive_interval' hf.symm left_mem_uIcc).neg
      rw [uIcc_comm] at hsymm
      exact hsymm.congr fun a _ ↦ intervalIntegral.integral_symm (T + ε) a
    have hT_mem : T ∈ [[T - ε, T + ε]] := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    have h_sub : Tendsto (fun δ : ℝ ↦ T - δ) (𝓝[>] 0) (𝓝[([[T - ε, T + ε]])] T) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun δ : ℝ ↦ T - δ) := continuous_const.sub continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
        rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have h_add : Tendsto (fun δ : ℝ ↦ T + δ) (𝓝[>] 0) (𝓝[([[T - ε, T + ε]])] T) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun δ : ℝ ↦ T + δ) := continuous_const.add continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
        rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hcomb := (((hprimL T hT_mem).tendsto.comp h_sub).mul (tendsto_exp_div_lam lam)).add
      (((hprimR T hT_mem).tendsto.comp h_add).mul (tendsto_exp_neg_div_lam lam))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hf (T - ε) T le_rfl (by linarith) (by linarith))
      (intervalIntegrable_mono_Icc hf T (T + ε) (by linarith) (by linarith) le_rfl)
    simpa [mul_one, hadj] using hcomb

/-- Shrinking the isolation radius from `ε₂` to `ε₁` (`0 < ε₁ ≤ ε₂`) preserves existence of the
modified Cauchy principal value without extra continuity hypotheses. -/
theorem HasModifiedPVAtPole.shrink_radius {lam : ℝ} {f : ℝ → ℝ} {T ε₁ ε₂ v₂ : ℝ}
    (h₂ : HasModifiedPVAtPole lam f T ε₂ v₂) (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    IntervalIntegrable f volume (T - ε₂) (T - ε₁) ∧
      IntervalIntegrable f volume (T + ε₁) (T + ε₂) ∧
      HasModifiedPVAtPole lam f T ε₁
        (v₂ - (∫ t in (T - ε₂)..(T - ε₁), f t) - ∫ t in (T + ε₁)..(T + ε₂), f t) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 ε₁ ∧
      IntervalIntegrable f volume (T - ε₂) (T - δ) ∧ IntervalIntegrable f volume (T + δ) (T + ε₂) :=
    by filter_upwards [Ioo_mem_nhdsGT hε₁, h₂.2.1] with δ hδ hint using ⟨hδ, hint⟩
  rcases hev.exists with ⟨δ₀, hδ₀, hint₀L, hint₀R⟩
  have hintL_out := intervalIntegrable_mono_Icc hint₀L (T - ε₂) (T - ε₁) le_rfl (by linarith)
    (by linarith [hδ₀.2])
  have hintR_out := intervalIntegrable_mono_Icc hint₀R (T + ε₁) (T + ε₂) (by linarith [hδ₀.2])
    (by linarith) le_rfl
  refine ⟨hintL_out, hintR_out, hε₁, ?_, ?_⟩
  · filter_upwards [hev] with δ ⟨hδ, hL, hR⟩
    exact ⟨intervalIntegrable_mono_Icc hL (T - ε₁) (T - δ) (by linarith)
        (by linarith [hδ.2]) le_rfl,
      intervalIntegrable_mono_Icc hR (T + δ) (T + ε₁) le_rfl (by linarith [hδ.2]) (by linarith)⟩
  · have h1L := (tendsto_const_nhds (x := ∫ t in (T - ε₂)..(T - ε₁), f t)).mul
      (tendsto_exp_div_lam lam)
    have h1R := (tendsto_const_nhds (x := ∫ t in (T + ε₁)..(T + ε₂), f t)).mul
      (tendsto_exp_neg_div_lam lam)
    have hsub1 := (h₂.2.2.sub h1L).sub h1R; simp only [mul_one] at hsub1
    refine hsub1.congr' ?_
    filter_upwards [hev] with δ ⟨hδ, hL, hR⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL_out
        (intervalIntegrable_mono_Icc hL (T - ε₁) (T - δ) (by linarith) (by linarith [hδ.2])
          le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mono_Icc hR (T + δ) (T + ε₁) le_rfl (by linarith [hδ.2])
          (by linarith)) hintR_out]
    ring

/-- Radius-change invariance of `HasModifiedPVAtPole` for `0 < ε₁ ≤ ε₂` when `f` is continuous
away from `T`. -/
theorem hasModifiedPVAtPole_radius_change_iff {lam : ℝ} {f : ℝ → ℝ} {T ε₁ ε₂ v₁ : ℝ}
    (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂) (hf : ContinuousOn f (Icc (T - ε₂) (T + ε₂) \ {T})) :
    HasModifiedPVAtPole lam f T ε₁ v₁ ↔
      HasModifiedPVAtPole lam f T ε₂
        (v₁ + (∫ t in (T - ε₂)..(T - ε₁), f t) + ∫ t in (T + ε₁)..(T + ε₂), f t) := by
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ by convert (h₂.shrink_radius hε₁ h₁₂).2.2 using 1; ring⟩
  have hintL := intervalIntegrable_of_continuousOn_Icc hf (T - ε₂) (T - ε₁) (by linarith)
    fun x hx ↦ ⟨⟨hx.1, by linarith [hx.2]⟩,
      fun h ↦ by rw [mem_singleton_iff] at h; linarith [hx.2]⟩
  have hintR := intervalIntegrable_of_continuousOn_Icc hf (T + ε₁) (T + ε₂) (by linarith)
    fun x hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩,
      fun h ↦ by rw [mem_singleton_iff] at h; linarith [hx.1]⟩
  refine ⟨by linarith, eventually_ii_of_continuousOn_punctured (by linarith) hf, ?_⟩
  have h1L := (tendsto_const_nhds (x := ∫ t in (T - ε₂)..(T - ε₁), f t)).mul
    (tendsto_exp_div_lam lam)
  have h1R := (tendsto_const_nhds (x := ∫ t in (T + ε₁)..(T + ε₂), f t)).mul
    (tendsto_exp_neg_div_lam lam)
  have hadd := (h₁.2.2.add h1L).add h1R; simp only [mul_one] at hadd
  refine hadd.congr' ?_
  filter_upwards [h₁.2.1] with δ ⟨hL1, hR1⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hL1,
    ← intervalIntegral.integral_add_adjacent_intervals hR1 hintR]; ring

/-- Radius-change invariance of `HasCauchyPVAtPole` for `0 < ε₁ ≤ ε₂` when `f` is continuous away
from `T`. -/
theorem hasCauchyPVAtPole_radius_change_iff {f : ℝ → ℝ} {T ε₁ ε₂ v₁ : ℝ}
    (hε₁ : 0 < ε₁) (h₁₂ : ε₁ ≤ ε₂) (hf : ContinuousOn f (Icc (T - ε₂) (T + ε₂) \ {T})) :
    HasCauchyPVAtPole f T ε₁ v₁ ↔
      HasCauchyPVAtPole f T ε₂
        (v₁ + (∫ t in (T - ε₂)..(T - ε₁), f t) + ∫ t in (T + ε₁)..(T + ε₂), f t) := by
  rw [hasCauchyPVAtPole_iff_zero, hasCauchyPVAtPole_iff_zero]
  exact hasModifiedPVAtPole_radius_change_iff hε₁ h₁₂ hf

/-! ### Multi-Pole Isolation Radii, Chains, and Principal Value Predicates on `[0, τ]` -/

/-- `IsIsolationRadiiOn poles τ ε` asserts that `0 ≤ τ` and the symmetric intervals
`[T - ε T, T + ε T]` around poles `T ∈ poles ∩ (0, τ)` have positive radii, lie strictly in
`(0, τ)`, and are pairwise strictly separated. -/
def IsIsolationRadiiOn (poles : Finset ℝ) (τ : ℝ) (ε : ℝ → ℝ) : Prop :=
  0 ≤ τ ∧ (∀ T ∈ poles, 0 < T ∧ T < τ → 0 < ε T ∧ 0 < T - ε T ∧ T + ε T < τ) ∧
    (∀ T₁ ∈ poles, ∀ T₂ ∈ poles, 0 < T₁ ∧ T₁ < T₂ ∧ T₂ < τ → T₁ + ε T₁ < T₂ - ε T₂)

theorem isIsolationRadiiOn_def (poles : Finset ℝ) (τ : ℝ) (ε : ℝ → ℝ) :
    IsIsolationRadiiOn poles τ ε ↔ 0 ≤ τ ∧
      (∀ T ∈ poles, 0 < T ∧ T < τ → 0 < ε T ∧ 0 < T - ε T ∧ T + ε T < τ) ∧
      (∀ T₁ ∈ poles, ∀ T₂ ∈ poles, 0 < T₁ ∧ T₁ < T₂ ∧ T₂ < τ → T₁ + ε T₁ < T₂ - ε T₂) := by rfl

@[simp]
theorem isIsolationRadiiOn_iff {poles : Finset ℝ} {τ : ℝ} {ε : ℝ → ℝ} :
    IsIsolationRadiiOn poles τ ε ↔ 0 ≤ τ ∧
      (∀ T ∈ poles, 0 < T ∧ T < τ → 0 < ε T ∧ 0 < T - ε T ∧ T + ε T < τ) ∧
      (∀ T₁ ∈ poles, ∀ T₂ ∈ poles, 0 < T₁ ∧ T₁ < T₂ ∧ T₂ < τ → T₁ + ε T₁ < T₂ - ε T₂) := by rfl

/-- Chain decomposition of the modified Cauchy principal value across an ordered list of poles. -/
def HasModifiedPVChain (lam : ℝ) (f : ℝ → ℝ) (a : ℝ) : List ℝ → ℝ → (ℝ → ℝ) → ℝ → Prop
  | [], b, _, v => IntervalIntegrable f volume a b ∧ v = ∫ t in a..b, f t
  | T :: rest, b, ε, v => ∃ vPole vRest,
      IntervalIntegrable f volume a (T - ε T) ∧ HasModifiedPVAtPole lam f T (ε T) vPole ∧
      HasModifiedPVChain lam f (T + ε T) rest b ε vRest ∧
      v = (∫ t in a..(T - ε T), f t) + vPole + vRest

@[simp]
theorem hasModifiedPVChain_nil {lam : ℝ} {f : ℝ → ℝ} {a b : ℝ} {ε : ℝ → ℝ} {v : ℝ} :
    HasModifiedPVChain lam f a [] b ε v ↔
      IntervalIntegrable f volume a b ∧ v = ∫ t in a..b, f t := by rfl

@[simp]
theorem hasModifiedPVChain_cons {lam : ℝ} {f : ℝ → ℝ} {a T b : ℝ} {rest : List ℝ} {ε : ℝ → ℝ}
    {v : ℝ} :
    HasModifiedPVChain lam f a (T :: rest) b ε v ↔ ∃ vPole vRest,
      IntervalIntegrable f volume a (T - ε T) ∧ HasModifiedPVAtPole lam f T (ε T) vPole ∧
      HasModifiedPVChain lam f (T + ε T) rest b ε vRest ∧
      v = (∫ t in a..(T - ε T), f t) + vPole + vRest := by rfl

/-- Chain decomposition of the Cauchy principal value across an ordered list of poles. -/
def HasCauchyPVChain (f : ℝ → ℝ) (a : ℝ) : List ℝ → ℝ → (ℝ → ℝ) → ℝ → Prop
  | [], b, _, v => IntervalIntegrable f volume a b ∧ v = ∫ t in a..b, f t
  | T :: rest, b, ε, v => ∃ vPole vRest,
      IntervalIntegrable f volume a (T - ε T) ∧ HasCauchyPVAtPole f T (ε T) vPole ∧
      HasCauchyPVChain f (T + ε T) rest b ε vRest ∧
      v = (∫ t in a..(T - ε T), f t) + vPole + vRest

@[simp]
theorem hasCauchyPVChain_nil {f : ℝ → ℝ} {a b : ℝ} {ε : ℝ → ℝ} {v : ℝ} :
    HasCauchyPVChain f a [] b ε v ↔ IntervalIntegrable f volume a b ∧ v = ∫ t in a..b, f t := by rfl

@[simp]
theorem hasCauchyPVChain_cons {f : ℝ → ℝ} {a T b : ℝ} {rest : List ℝ} {ε : ℝ → ℝ} {v : ℝ} :
    HasCauchyPVChain f a (T :: rest) b ε v ↔ ∃ vPole vRest,
      IntervalIntegrable f volume a (T - ε T) ∧ HasCauchyPVAtPole f T (ε T) vPole ∧
      HasCauchyPVChain f (T + ε T) rest b ε vRest ∧
      v = (∫ t in a..(T - ε T), f t) + vPole + vRest := by rfl

/-- `HasCauchyPVChain` is the `lam = 0` specialization of `HasModifiedPVChain`. -/
theorem hasCauchyPVChain_iff_zero {f : ℝ → ℝ} {a b : ℝ} {L : List ℝ} {ε : ℝ → ℝ} {v : ℝ} :
    HasCauchyPVChain f a L b ε v ↔ HasModifiedPVChain 0 f a L b ε v := by
  induction L generalizing a v with
  | nil => rfl
  | cons T rest ih =>
    simp only [hasCauchyPVChain_cons, hasModifiedPVChain_cons, hasCauchyPVAtPole_iff_zero, ih]

/-- Multi-pole modified Cauchy principal value predicate on `[0, τ]`. -/
def HasModifiedPVOn (lam : ℝ) (poles : Finset ℝ) (f : ℝ → ℝ) (τ v : ℝ) : Prop :=
  ∃ ε : ℝ → ℝ, IsIsolationRadiiOn poles τ ε ∧
    HasModifiedPVChain lam f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v

theorem hasModifiedPVOn_def (lam : ℝ) (poles : Finset ℝ) (f : ℝ → ℝ) (τ v : ℝ) :
    HasModifiedPVOn lam poles f τ v ↔ ∃ ε : ℝ → ℝ, IsIsolationRadiiOn poles τ ε ∧
      HasModifiedPVChain lam f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v := by
  rfl

@[simp]
theorem hasModifiedPVOn_iff {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ} :
    HasModifiedPVOn lam poles f τ v ↔ ∃ ε : ℝ → ℝ, IsIsolationRadiiOn poles τ ε ∧
      HasModifiedPVChain lam f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v := by
  rfl

/-- Multi-pole modified Cauchy principal value $\mathrm{m.p.v.} \int_0^\tau f(t)\,dt$ on
`[0, τ]`. -/
noncomputable def modifiedPVOn (lam : ℝ) (poles : Finset ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ := by
  classical exact if h : ∃ v, HasModifiedPVOn lam poles f τ v then Classical.choose h else 0

/-- Whenever `HasModifiedPVOn lam poles f τ v` holds for some `v`, `modifiedPVOn lam poles f τ`
itself satisfies `HasModifiedPVOn`. -/
theorem hasModifiedPVOn_modifiedPVOn {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (h : HasModifiedPVOn lam poles f τ v) :
    HasModifiedPVOn lam poles f τ (modifiedPVOn lam poles f τ) := by
  classical
  unfold modifiedPVOn
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact False.elim (hex ⟨v, h⟩)

/-- When no modified Cauchy principal value exists on `[0, τ]`, `modifiedPVOn` defaults to `0`. -/
theorem modifiedPVOn_eq_zero_of_not_exists {lam : ℝ} {poles : Finset ℝ} {f : ℝ → ℝ} {τ : ℝ}
    (h : ¬ ∃ v, HasModifiedPVOn lam poles f τ v) : modifiedPVOn lam poles f τ = 0 := by
  classical
  unfold modifiedPVOn
  split_ifs
  rfl

/-- Multi-pole Cauchy principal value predicate on `[0, τ]`. -/
def HasCauchyPVOn (poles : Finset ℝ) (f : ℝ → ℝ) (τ v : ℝ) : Prop :=
  ∃ ε : ℝ → ℝ, IsIsolationRadiiOn poles τ ε ∧
    HasCauchyPVChain f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v

theorem hasCauchyPVOn_def (poles : Finset ℝ) (f : ℝ → ℝ) (τ v : ℝ) :
    HasCauchyPVOn poles f τ v ↔ ∃ ε : ℝ → ℝ, IsIsolationRadiiOn poles τ ε ∧
      HasCauchyPVChain f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v := by rfl

@[simp]
theorem hasCauchyPVOn_iff {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ} :
    HasCauchyPVOn poles f τ v ↔ ∃ ε : ℝ → ℝ, IsIsolationRadiiOn poles τ ε ∧
      HasCauchyPVChain f 0 ((poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·)) τ ε v := by rfl

/-- Multi-pole Cauchy principal value $\mathrm{p.v.} \int_0^\tau f(t)\,dt$ on `[0, τ]`. -/
noncomputable def cauchyPVOn (poles : Finset ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ := by
  classical exact if h : ∃ v, HasCauchyPVOn poles f τ v then Classical.choose h else 0

/-- Whenever `HasCauchyPVOn poles f τ v` holds for some `v`, `cauchyPVOn poles f τ` itself
satisfies `HasCauchyPVOn`. -/
theorem hasCauchyPVOn_cauchyPVOn {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ}
    (h : HasCauchyPVOn poles f τ v) :
    HasCauchyPVOn poles f τ (cauchyPVOn poles f τ) := by
  classical
  unfold cauchyPVOn
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact False.elim (hex ⟨v, h⟩)

/-- When no Cauchy principal value exists on `[0, τ]`, `cauchyPVOn` defaults to `0`. -/
theorem cauchyPVOn_eq_zero_of_not_exists {poles : Finset ℝ} {f : ℝ → ℝ} {τ : ℝ}
    (h : ¬ ∃ v, HasCauchyPVOn poles f τ v) : cauchyPVOn poles f τ = 0 := by
  classical
  unfold cauchyPVOn
  split_ifs
  rfl

/-- `HasCauchyPVOn` is the `lam = 0` specialization of `HasModifiedPVOn`. -/
theorem hasCauchyPVOn_iff_zero {poles : Finset ℝ} {f : ℝ → ℝ} {τ v : ℝ} :
    HasCauchyPVOn poles f τ v ↔ HasModifiedPVOn 0 poles f τ v := by
  simp only [hasCauchyPVOn_iff, hasModifiedPVOn_iff, hasCauchyPVChain_iff_zero]

/-- Existence of a uniform positive isolation radius for any finite pole set on `[0, τ]`. -/
theorem exists_isIsolationRadiiOn (poles : Finset ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ r > 0, IsIsolationRadiiOn poles τ (fun _ ↦ r) := by
  let P := poles.filter (fun T ↦ 0 < T ∧ T < τ)
  by_cases hP : P.Nonempty
  · let sepSet : Finset ℝ := P.image (fun T ↦ min (T / 3) ((τ - T) / 3)) ∪
      ((P ×ˢ P).filter (fun p ↦ p.1 < p.2)).image (fun p ↦ (p.2 - p.1) / 3)
    have hne : sepSet.Nonempty := by
      rcases hP with ⟨T₀, hT₀⟩
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT₀)⟩
    let r := sepSet.min' hne
    have hr_pos : 0 < r := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨T, hT, rfl⟩
        have hm := (Finset.mem_filter.mp hT).2; exact lt_min (by linarith) (by linarith)
      · rcases Finset.mem_image.mp hx2 with ⟨p, hp, rfl⟩
        have hp' := (Finset.mem_filter.mp hp).2; linarith
    refine ⟨r, hr_pos, hτ, fun T hT h0τ ↦ ?_, fun T₁ hT₁ T₂ hT₂ ⟨h0, h12, h2τ⟩ ↦ ?_⟩
    · have hr_le := Finset.min'_le sepSet _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hT, h0τ⟩)))
      exact ⟨hr_pos, by linarith [hr_le.trans (min_le_left _ _)],
        by linarith [hr_le.trans (min_le_right _ _)]⟩
    · have hpair : (T₁, T₂) ∈ (P ×ˢ P).filter (fun p ↦ p.1 < p.2) := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hT₁, h0, h12.trans h2τ⟩,
          Finset.mem_filter.mpr ⟨hT₂, h0.trans h12, h2τ⟩⟩, h12⟩
      have hr_le := Finset.min'_le sepSet _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpair))
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    exact ⟨1, zero_lt_one, hτ,
      fun T hT h0τ ↦ False.elim (Finset.notMem_empty T (hP ▸ Finset.mem_filter.mpr ⟨hT, h0τ⟩)),
      fun T₁ hT₁ _ _ ⟨h0, h12, h2τ⟩ ↦ False.elim
        (Finset.notMem_empty T₁ (hP ▸ Finset.mem_filter.mpr ⟨hT₁, h0, h12.trans h2τ⟩))⟩

/-- Pointwise minimum of two valid isolation radius functions is a valid isolation radius
function. -/
theorem IsIsolationRadiiOn.inf {poles : Finset ℝ} {τ : ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (h₁ : IsIsolationRadiiOn poles τ ε₁) (h₂ : IsIsolationRadiiOn poles τ ε₂) :
    IsIsolationRadiiOn poles τ (fun T ↦ min (ε₁ T) (ε₂ T)) := by
  refine ⟨h₁.1, fun T hT h0τ ↦ ?_, fun T₁ hT₁ T₂ hT₂ h12 ↦ ?_⟩
  · have a1 := h₁.2.1 T hT h0τ; have a2 := h₂.2.1 T hT h0τ
    exact ⟨lt_min a1.1 a2.1, by linarith [min_le_left (ε₁ T) (ε₂ T)],
      by linarith [min_le_left (ε₁ T) (ε₂ T)]⟩
  · linarith [h₁.2.2 T₁ hT₁ T₂ hT₂ h12, min_le_left (ε₁ T₁) (ε₂ T₁), min_le_left (ε₁ T₂) (ε₂ T₂)]

/-- Shrinking a uniform isolation radius preserves `IsIsolationRadiiOn`. -/
theorem IsIsolationRadiiOn.mono_const {poles : Finset ℝ} {τ δ r : ℝ}
    (hr : IsIsolationRadiiOn poles τ (fun _ ↦ r)) (hδ : 0 < δ) (hle : δ ≤ r) :
    IsIsolationRadiiOn poles τ (fun _ ↦ δ) :=
  ⟨hr.1, fun T hT h0τ ↦ ⟨hδ, by linarith [(hr.2.1 T hT h0τ).2.1],
    by linarith [(hr.2.1 T hT h0τ).2.2]⟩,
    fun T₁ hT₁ T₂ hT₂ h12 ↦ by linarith [hr.2.2 T₁ hT₁ T₂ hT₂ h12]⟩

/-- Sorting a finite set of reals produces a strictly increasing list. -/
theorem sorted_poles_pairwise_lt (s : Finset ℝ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := s.pairwise_sort (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := s.sort_nodup _
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  exact fun i j hi hj hij ↦ lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

/-- Membership characterization for the sorted list of interior poles in `(0, τ)`. -/
theorem mem_sorted_poles_iff {poles : Finset ℝ} {τ T : ℝ} :
    T ∈ (poles.filter (fun T ↦ 0 < T ∧ T < τ)).sort (· ≤ ·) ↔ T ∈ poles ∧ 0 < T ∧ T < τ := by
  rw [Finset.mem_sort, Finset.mem_filter]

/-- Inserting an element strictly above all elements of `P` appends it at the end of `P.sort`. -/
theorem sort_insert_max {P : Finset ℝ} {T : ℝ} (hmax : ∀ S ∈ P, S < T) :
    (insert T P).sort (· ≤ ·) = P.sort (· ≤ ·) ++ [T] := by
  have hp1 := sorted_poles_pairwise_lt (insert T P)
  have hp2 : (P.sort (· ≤ ·) ++ [T]).Pairwise (· < ·) := by
    rw [List.pairwise_append]; refine ⟨sorted_poles_pairwise_lt P, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb; rw [Finset.mem_sort] at ha; rw [List.mem_singleton] at hb; exact hb ▸ hmax a ha
  have hperm : ((insert T P).sort (· ≤ ·)).Perm (P.sort (· ≤ ·) ++ [T]) := by
    rw [List.perm_ext_iff_of_nodup ((insert T P).sort_nodup _) (List.Pairwise.imp ne_of_lt hp2)]
    intro x; simp [Finset.mem_sort, Or.comm]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1 hp2

/-- Punctured isolation neighborhoods `[T - ε T, T + ε T] \ {T}` stay inside
`[0, τ] \ poles`. -/
theorem punctured_subset_off_poles {poles : Finset ℝ} {τ T : ℝ} {ε : ℝ → ℝ}
    (hrad : IsIsolationRadiiOn poles τ ε) (hT : T ∈ poles) (h0τ : 0 < T ∧ T < τ) :
    Icc (T - ε T) (T + ε T) \ {T} ⊆ Icc 0 τ \ (poles : Set ℝ) := by
  have he := hrad.2.1 T hT h0τ
  refine fun x hx ↦ ⟨⟨by linarith [hx.1.1, he.2.1], by linarith [hx.1.2, he.2.2]⟩, fun hxp ↦ ?_⟩
  have hx0τ : 0 < x ∧ x < τ := ⟨by linarith [hx.1.1, he.2.1], by linarith [hx.1.2, he.2.2]⟩
  rcases lt_trichotomy x T with hlt | rfl | hgt
  · linarith [hrad.2.2 x hxp T hT ⟨hx0τ.1, hlt, h0τ.2⟩, (hrad.2.1 x hxp hx0τ).1, hx.1.1]
  · exact hx.2 rfl
  · linarith [hrad.2.2 T hT x hxp ⟨h0τ.1, hgt, hx0τ.2⟩, (hrad.2.1 x hxp hx0τ).1, hx.1.2]

end Papers.arxiv_2403_05293
