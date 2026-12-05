module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19018.Spectral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Infinite-Series Calculus and Weierstrass M-Test Bounds

Term-by-term spatial `C²` and temporal `C¹` differentiation, dominated-convergence interchange for
`bilayerInner`, and Weierstrass M-test decay bounds for infinite modal series in Section 3 of
Guillermo Federico Umbricht, Diana Rubio, and Domingo Alberto Tarzia, *Bilayer one-dimensional
Convection-Diffusion-Reaction-Source problem. Analytical and numerical solution*,
`arXiv:2410.19018v1` (DOI: `10.1016/j.ijthermalsci.2024.109471`), under standard Lean axioms.

## Main declarations

- `HasSummableSpatialModes`, `HasSummableTimeModes`: uniform spatial `C²` and temporal `C¹`
  Weierstrass M-test convergence predicates.
- `PhysicalParams.isDimensionlessSolution_of_advRemoved`,
  `PhysicalParams.isDimensionalSolution_of_advRemoved`,
  `PhysicalParams.isAdvRemovedSolution_series`: infinite-series PDE verification (`\eqref{Sol}`,
  `\eqref{SolNoHomegeneo2}`).
- `PhysicalParams.bilayerInner_tsum_left`: dominated-convergence linearity of `bilayerInner`
  (`\eqref{CI}`).
- `PhysicalParams.hasSummableSpatialModes_spatialMode1`,
  `PhysicalParams.hasSummableSpatialModes_regSpatialMode2`,
  `PhysicalParams.hasSummableSpatialModes_spatialMode2`: trigonometric spatial M-test criteria.
- `PhysicalParams.hasSummableSpatialModes_exp_decay`,
  `PhysicalParams.hasSummableTimeModes_exp_decay`,
  `PhysicalParams.hasSummableTimeModes_of_mode_bound`,
  `PhysicalParams.modalCoeffA_abs_le_of_bound`,
  `PhysicalParams.modalCoeffB_abs_le_of_bound`: exponential damping and Duhamel M-test bounds.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex` Section 3 (`\eqref{Sol}`,
  `\eqref{SolNoHomegeneo2}`, `\eqref{solEDO}`, `\eqref{CI}`, lines 410--559).
-/

namespace Papers.arxiv_2410_19018

open scoped Topology

public section

/-- Uniform spatial `C²` Weierstrass M-test convergence predicate for a modal series
`∑' i, c i * f i y` on the spatial layer `[a, b]` (with second derivatives on `(a, b)`). -/
@[expose] def HasSummableSpatialModes {ι : Type*} (a b : ℝ) (f : ι → ℝ → ℝ)
    (c : ι → ℝ) : Prop :=
  (∃ u₀ : ι → ℝ, Summable u₀ ∧ ∀ i, ∀ y ∈ Set.Icc a b, |c i * f i y| ≤ u₀ i) ∧
  (∃ u₁ : ι → ℝ, Summable u₁ ∧ ∀ i, ∀ y ∈ Set.Icc a b, |c i * deriv (f i) y| ≤ u₁ i) ∧
  (∃ u₂ : ι → ℝ, Summable u₂ ∧ ∀ i, ∀ y ∈ Set.Ioo a b, |c i * deriv (deriv (f i)) y| ≤ u₂ i)

/-- Unapplied definition lemma for `HasSummableSpatialModes`. -/
theorem hasSummableSpatialModes_def {ι : Type*} (a b : ℝ) (f : ι → ℝ → ℝ) (c : ι → ℝ) :
    HasSummableSpatialModes a b f c ↔
      (∃ u₀ : ι → ℝ, Summable u₀ ∧ ∀ i, ∀ y ∈ Set.Icc a b, |c i * f i y| ≤ u₀ i) ∧
      (∃ u₁ : ι → ℝ, Summable u₁ ∧ ∀ i, ∀ y ∈ Set.Icc a b, |c i * deriv (f i) y| ≤ u₁ i) ∧
      (∃ u₂ : ι → ℝ, Summable u₂ ∧
        ∀ i, ∀ y ∈ Set.Ioo a b, |c i * deriv (deriv (f i)) y| ≤ u₂ i) := Iff.rfl

/-- Uniform temporal `C¹` Weierstrass M-test convergence predicate for a modal series
`∑' i, A i τ * f i y` on every bounded-away time tail `[τ₀, ∞)` (`τ₀ > 0`) and spatial interior
`(a, b)`. -/
@[expose] def HasSummableTimeModes {ι : Type*} (a b : ℝ) (A A' : ι → ℝ → ℝ)
    (f : ι → ℝ → ℝ) : Prop :=
  ∀ τ₀ : ℝ, 0 < τ₀ →
    (∃ w₀ : ι → ℝ, Summable w₀ ∧
      ∀ i, ∀ τ ∈ Set.Ici τ₀, ∀ y ∈ Set.Ioo a b, |A i τ * f i y| ≤ w₀ i) ∧
    (∃ w₁ : ι → ℝ, Summable w₁ ∧
      ∀ i, ∀ τ ∈ Set.Ici τ₀, ∀ y ∈ Set.Ioo a b, |A' i τ * f i y| ≤ w₁ i)

/-- Unapplied definition lemma for `HasSummableTimeModes`. -/
theorem hasSummableTimeModes_def {ι : Type*} (a b : ℝ) (A A' : ι → ℝ → ℝ)
    (f : ι → ℝ → ℝ) :
    HasSummableTimeModes a b A A' f ↔
      ∀ τ₀ : ℝ, 0 < τ₀ →
        (∃ w₀ : ι → ℝ, Summable w₀ ∧
          ∀ i, ∀ τ ∈ Set.Ici τ₀, ∀ y ∈ Set.Ioo a b, |A i τ * f i y| ≤ w₀ i) ∧
        (∃ w₁ : ι → ℝ, Summable w₁ ∧
          ∀ i, ∀ τ ∈ Set.Ici τ₀, ∀ y ∈ Set.Ioo a b, |A' i τ * f i y| ≤ w₁ i) := Iff.rfl

namespace PhysicalParams

/-! ### Private `tsum` Differentiation and PDE Helpers -/

private lemma contDiff2_differentiable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f := by
  simpa using hf.differentiable_iteratedDeriv 0 (by norm_num)

private lemma contDiff2_differentiable_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  simpa using hf.differentiable_iteratedDeriv 1 (by norm_num)

private lemma contDiff2_continuous_deriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h := hf.continuous_iteratedDeriv 2 (by norm_num)
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

private lemma hasDerivWithinAt_tsum_Icc {ι : Type*} {a b : ℝ} {g : ι → ℝ → ℝ} {u₁ : ι → ℝ}
    (hu₁ : Summable u₁) (hg : ∀ i, Differentiable ℝ (g i))
    (hbound : ∀ i, ∀ y ∈ Set.Icc a b, |deriv (g i) y| ≤ u₁ i)
    (hsum : ∀ y ∈ Set.Icc a b, Summable (fun i ↦ g i y))
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    HasDerivWithinAt (fun y' ↦ ∑' i, g i y') (∑' i, deriv (g i) y) (Set.Icc a b) y := by
  classical
  have hdsum : Summable (fun i ↦ deriv (g i) y) :=
    .of_norm_bounded hu₁ fun i ↦ by simpa [Real.norm_eq_abs] using hbound i y hy
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hu₁.hasSum (ε / 4) (by positivity))
  have hU_tail : (∑' i, u₁ i) - ∑ i ∈ F, u₁ i < ε / 4 := by
    have h := hF F le_rfl; rw [Real.dist_eq, abs_lt] at h; linarith
  have hfin_deriv :
      HasDerivWithinAt (fun z ↦ ∑ i ∈ F, g i z) (∑ i ∈ F, deriv (g i) y) (Set.Icc a b) y :=
    (HasDerivAt.fun_sum fun i _ ↦ (hg i y).hasDerivAt).hasDerivWithinAt
  have hfin_tend : ∀ᶠ y' in nhdsWithin y (Set.Icc a b),
      ‖y' - y‖⁻¹ *
        ‖(∑ i ∈ F, g i y') - (∑ i ∈ F, g i y) - (y' - y) * ∑ i ∈ F, deriv (g i) y‖ < ε / 2 := by
    have ht := Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto.mp hfin_deriv) (ε / 2)
      (by positivity)
    filter_upwards [ht] with y' hy'
    simpa [Real.dist_eq, smul_eq_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (norm_nonneg _))] using hy'
  filter_upwards [self_mem_nhdsWithin, hfin_tend] with y' hy' hFy'
  let R : Finset ι → ℝ := fun s ↦
    (∑ i ∈ s, g i y') - (∑ i ∈ s, g i y) - (y' - y) * ∑ i ∈ s, deriv (g i) y
  let Rinf : ℝ := (∑' i, g i y') - (∑' i, g i y) - (y' - y) * ∑' i, deriv (g i) y
  have htail : ‖Rinf - R F‖ ≤ 2 * ((∑' i, u₁ i) - ∑ i ∈ F, u₁ i) * ‖y' - y‖ := by
    have hR : Filter.Tendsto (fun t : Finset ι ↦ ‖R t - R F‖) Filter.atTop (𝓝 ‖Rinf - R F‖) :=
      ((Filter.Tendsto.sub (Filter.Tendsto.sub (hsum y' hy').hasSum (hsum y hy).hasSum)
        (tendsto_const_nhds.mul hdsum.hasSum)).sub tendsto_const_nhds).norm
    have hU : Filter.Tendsto
        (fun t : Finset ι ↦ 2 * ((∑ i ∈ t, u₁ i) - ∑ i ∈ F, u₁ i) * ‖y' - y‖)
        Filter.atTop (𝓝 (2 * ((∑' i, u₁ i) - ∑ i ∈ F, u₁ i) * ‖y' - y‖)) :=
      ((Filter.Tendsto.sub hu₁.hasSum tendsto_const_nhds).const_mul 2).mul_const _
    refine le_of_tendsto_of_tendsto hR hU ?_
    filter_upwards [Filter.eventually_ge_atTop F] with t hFt
    have htb : ∀ z ∈ Set.Icc a b, ‖∑ i ∈ t \ F, deriv (g i) z‖ ≤ ∑ i ∈ t \ F, u₁ i :=
      fun z hz ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using hbound i z hz)
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (HasDerivAt.fun_sum fun i _ ↦ (hg i z).hasDerivAt).hasDerivWithinAt) htb hy hy'
    have hdiff : R t - R F =
        ((∑ i ∈ t \ F, g i y') - (∑ i ∈ t \ F, g i y)) - (y' - y) * ∑ i ∈ t \ F, deriv (g i) y := by
      simp only [R]; rw [← Finset.sum_sdiff hFt, ← Finset.sum_sdiff hFt, ← Finset.sum_sdiff hFt]
      ring
    have hdt : ‖(y' - y) * ∑ i ∈ t \ F, deriv (g i) y‖ ≤ (∑ i ∈ t \ F, u₁ i) * ‖y' - y‖ := by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (htb y hy) (norm_nonneg _)
    have hu_sdiff : ∑ i ∈ t \ F, u₁ i = ∑ i ∈ t, u₁ i - ∑ i ∈ F, u₁ i :=
      eq_sub_of_add_eq (Finset.sum_sdiff hFt)
    rw [hdiff, ← hu_sdiff]
    exact (norm_sub_le _ _).trans ((add_le_add hmvt hdt).trans_eq (by ring))
  rw [Real.dist_eq, sub_zero, smul_eq_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
  by_cases hyy : y' = y
  · simp [hyy, hε]
  · have hyn : 0 < ‖y' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyy)
    have hne : ‖y' - y‖ ≠ 0 := ne_of_gt hyn
    have htri : ‖Rinf‖ ≤ 2 * ((∑' i, u₁ i) - ∑ i ∈ F, u₁ i) * ‖y' - y‖ + ‖R F‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (Rinf - R F) (R F)).trans
        (add_le_add_left htail _)
    calc ‖y' - y‖⁻¹ * ‖Rinf‖
      _ ≤ ‖y' - y‖⁻¹ * (2 * ((∑' i, u₁ i) - ∑ i ∈ F, u₁ i) * ‖y' - y‖ + ‖R F‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hyn))
      _ = 2 * ((∑' i, u₁ i) - ∑ i ∈ F, u₁ i) + ‖y' - y‖⁻¹ * ‖R F‖ := by field_simp
      _ < 2 * (ε / 4) + ε / 2 := add_lt_add (by linarith) hFy'
      _ = ε := by ring

private lemma hasDerivWithinAt_tsum_mul_Icc {ι : Type*} {a b : ℝ} {f : ι → ℝ → ℝ} {c : ι → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hsm : HasSummableSpatialModes a b f c)
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    HasDerivWithinAt (fun y' ↦ ∑' i, c i * f i y') (∑' i, c i * deriv (f i) y)
      (Set.Icc a b) y := by
  rcases hsm with ⟨⟨u₀, hu₀, h0⟩, ⟨u₁, hu₁, h1⟩, _⟩
  have hdm : ∀ i z, deriv (fun y' ↦ c i * f i y') z = c i * deriv (f i) z := fun i z ↦
    ((contDiff2_differentiable (hf i) z).hasDerivAt.const_mul (c i)).deriv
  simpa only [hdm] using hasDerivWithinAt_tsum_Icc hu₁
    (fun i ↦ (contDiff2_differentiable (hf i)).const_mul (c i))
    (fun i z hz ↦ by rw [hdm]; exact h1 i z hz)
    (fun z hz ↦ .of_norm_bounded hu₀ fun i ↦ by simpa [Real.norm_eq_abs] using h0 i z hz) hy

private lemma contDiffOn_Ioo_tsum {ι : Type*} {a b : ℝ} (hab : a < b)
    {f : ι → ℝ → ℝ} {c : ι → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hsm : HasSummableSpatialModes a b f c) :
    ContDiffOn ℝ 2 (fun y ↦ ∑' i, c i * f i y) (Set.Ioo a b) ∧
    ∀ y ∈ Set.Ioo a b, deriv (fun y' ↦ deriv (fun y'' ↦ ∑' i, c i * f i y'') y') y =
      ∑' i, c i * deriv (deriv (f i)) y := by
  rcases hsm with ⟨⟨u₀, hu₀, h0⟩, ⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
  have hy₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hs0 : Summable (fun i ↦ c i * f i ((a + b) / 2)) := .of_norm_bounded hu₀ fun i ↦ by
    simpa [Real.norm_eq_abs] using h0 i ((a + b) / 2) (Set.Ioo_subset_Icc_self hy₀)
  have hs1 : Summable (fun i ↦ c i * deriv (f i) ((a + b) / 2)) := .of_norm_bounded hu₁ fun i ↦ by
    simpa [Real.norm_eq_abs] using h1 i ((a + b) / 2) (Set.Ioo_subset_Icc_self hy₀)
  have hd1 : ∀ y ∈ Set.Ioo a b,
      HasDerivAt (fun y' ↦ ∑' i, c i * f i y') (∑' i, c i * deriv (f i) y) y :=
    fun y hy ↦ hasDerivAt_tsum_of_isPreconnected hu₁ isOpen_Ioo isPreconnected_Ioo
      (fun i y' _ ↦ (contDiff2_differentiable (hf i) y').hasDerivAt.const_mul (c i))
      (fun i y' hy' ↦ by simpa [Real.norm_eq_abs] using h1 i y' (Set.Ioo_subset_Icc_self hy'))
      hy₀ hs0 hy
  have hd2 : ∀ y ∈ Set.Ioo a b,
      HasDerivAt (fun y' ↦ ∑' i, c i * deriv (f i) y') (∑' i, c i * deriv (deriv (f i)) y) y :=
    fun y hy ↦ hasDerivAt_tsum_of_isPreconnected hu₂ isOpen_Ioo isPreconnected_Ioo
      (fun i y' _ ↦ (contDiff2_differentiable_deriv (hf i) y').hasDerivAt.const_mul (c i))
      (fun i y' hy' ↦ by simpa [Real.norm_eq_abs] using h2 i y' hy') hy₀ hs1 hy
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun y hy ↦ (hd1 y hy).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ContDiffOn.congr ?_ fun y hy ↦ (hd1 y hy).deriv⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun y hy ↦ (hd2 y hy).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    simp only [contDiffOn_zero]
    exact (continuousOn_tsum (fun i ↦ (continuous_const.mul
      (contDiff2_continuous_deriv2 (hf i))).continuousOn) hu₂ fun i y hy ↦ by
        simpa [Real.norm_eq_abs] using h2 i y hy).congr fun y hy ↦ (hd2 y hy).deriv
  · have heq : deriv (fun y'' ↦ ∑' i, c i * f i y'') =ᶠ[nhds y]
        fun y' ↦ ∑' i, c i * deriv (f i) y' :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun y' hy' ↦ (hd1 y' hy').deriv
    rw [heq.deriv_eq, (hd2 y hy).deriv]

private lemma contDiffOn_Ioi_tsum {ι : Type*} {a b : ℝ} {A A' : ι → ℝ → ℝ} {f : ι → ℝ → ℝ}
    (hAd : ∀ i, ∀ τ > 0, HasDerivAt (A i) (A' i τ) τ)
    (hA'c : ∀ i, ContinuousOn (A' i) (Set.Ioi 0))
    (htm : HasSummableTimeModes a b A A' f) {y : ℝ} (hy : y ∈ Set.Ioo a b) :
    ContDiffOn ℝ 1 (fun τ' ↦ ∑' i, A i τ' * f i y) (Set.Ioi 0) ∧
    ∀ τ > 0, deriv (fun τ' ↦ ∑' i, A i τ' * f i y) τ = ∑' i, A' i τ * f i y := by
  have hderiv : ∀ τ > 0,
      HasDerivAt (fun τ' ↦ ∑' i, A i τ' * f i y) (∑' i, A' i τ * f i y) τ := by
    intro τ hτ
    rcases htm (τ / 2) (half_pos hτ) with ⟨⟨w₀, hw₀, hb0⟩, ⟨w₁, hw₁, hb1⟩⟩
    exact hasDerivAt_tsum_of_isPreconnected hw₁ isOpen_Ioi isPreconnected_Ioi
      (fun i τ' hτ' ↦ (hAd i τ' (lt_trans (half_pos hτ) hτ')).mul_const (f i y))
      (fun i τ' hτ' ↦ by simpa [Real.norm_eq_abs] using hb1 i τ' (le_of_lt hτ') y hy)
      (half_lt_self hτ) (.of_norm_bounded hw₀ fun i ↦ by
        simpa [Real.norm_eq_abs] using hb0 i τ (le_of_lt (half_lt_self hτ)) y hy)
      (half_lt_self hτ)
  refine ⟨?_, fun τ hτ ↦ (hderiv τ hτ).deriv⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun τ hτ ↦ (hderiv τ hτ).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  simp only [contDiffOn_zero]
  intro τ hτ
  rcases htm (τ / 2) (half_pos hτ) with ⟨_, ⟨w₁, hw₁, hb1⟩⟩
  have hcont_tail : ContinuousOn (fun τ' ↦ ∑' i, A' i τ' * f i y) (Set.Ioi (τ / 2)) :=
    continuousOn_tsum (fun i ↦ ((hA'c i).mono (Set.Ioi_subset_Ioi
      (le_of_lt (half_pos hτ)))).mul continuousOn_const) hw₁
      fun i τ' hτ' ↦ by simpa [Real.norm_eq_abs] using hb1 i τ' (le_of_lt hτ') y hy
  have heq : deriv (fun t ↦ ∑' i, A i t * f i y) =ᶠ[nhds τ] fun τ' ↦ ∑' i, A' i τ' * f i y :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ) fun τ' hτ' ↦ (hderiv τ' hτ').deriv
  exact ((continuousAt_congr heq).mpr
    (hcont_tail.continuousAt (isOpen_Ioi.mem_nhds (half_lt_self hτ)))).continuousWithinAt

private lemma series_pde_eq {ι : Type*} {a b : ℝ} (c : ℝ) {lam : ι → ℝ} {A S : ι → ℝ → ℝ}
    {f : ι → ℝ → ℝ} {y τ : ℝ} (hτ : 0 < τ) (hy : y ∈ Set.Ioo a b) (ψ : ℝ)
    (hode : ∀ i, c * deriv (deriv (f i)) y + ψ * f i y = -lam i ^ 2 * f i y)
    (hs : HasSummableSpatialModes a b f (fun i ↦ A i τ))
    (ht : HasSummableTimeModes a b A (fun i t ↦ -lam i ^ 2 * A i t + S i t) f) :
    ∑' i, (-lam i ^ 2 * A i τ + S i τ) * f i y =
      c * (∑' i, A i τ * deriv (deriv (f i)) y) + ψ * (∑' i, A i τ * f i y) +
        ∑' i, S i τ * f i y := by
  rcases ht τ hτ with ⟨_, ⟨w₁, hw₁, hb1⟩⟩
  rcases hs with ⟨⟨u₀, hu₀, h0⟩, _, ⟨u₂, hu₂, h2⟩⟩
  have ha' : Summable (fun i ↦ (-lam i ^ 2 * A i τ + S i τ) * f i y) :=
    .of_norm_bounded hw₁ fun i ↦ by simpa [Real.norm_eq_abs] using hb1 i τ le_rfl y hy
  have hb1s : Summable (fun i ↦ c * (A i τ * deriv (deriv (f i)) y)) :=
    (Summable.of_norm_bounded hu₂ fun i ↦ by
      simpa [Real.norm_eq_abs] using h2 i y hy).mul_left c
  have hb2s : Summable (fun i ↦ ψ * (A i τ * f i y)) :=
    (Summable.of_norm_bounded hu₀ fun i ↦ by
      simpa [Real.norm_eq_abs] using h0 i y (Set.Ioo_subset_Icc_self hy)).mul_left ψ
  have hs_sum : Summable (fun i ↦ S i τ * f i y) := by
    have heq : (fun i ↦ S i τ * f i y) = fun i ↦ (-lam i ^ 2 * A i τ + S i τ) * f i y -
        c * (A i τ * deriv (deriv (f i)) y) - ψ * (A i τ * f i y) := by
      ext i; linear_combination A i τ * hode i
    rw [heq]; exact (ha'.sub hb1s).sub hb2s
  have hterm : (fun i ↦ (-lam i ^ 2 * A i τ + S i τ) * f i y) =
      fun i ↦ c * (A i τ * deriv (deriv (f i)) y) + ψ * (A i τ * f i y) + S i τ * f i y := by
    ext i; linear_combination -A i τ * hode i
  rw [hterm, (hb1s.add hb2s).tsum_add hs_sum, hb1s.tsum_add hb2s, tsum_mul_left, tsum_mul_left]

private lemma hasSum_intervalIntegral_tsum_mul {ι : Type*} [Countable ι] {a b : ℝ} (hab : a ≤ b)
    (c : ι → ℝ) (u : ι → ℝ → ℝ) (v : ℝ → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (w : ι → ℝ) (hw : Summable w) (hb : ∀ i, ∀ y ∈ Set.Icc a b, |c i * u i y| ≤ w i) :
    HasSum (fun i ↦ c i * ∫ y in a..b, u i y * v y) (∫ y in a..b, (∑' i, c i * u i y) * v y) := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hv with ⟨M, hM⟩
  have hsub : Set.uIoc a b ⊆ Set.Icc a b := by
    rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := a) (b := b)
    (F := fun i y ↦ c i * u i y * v y) (f := fun y ↦ (∑' i, c i * u i y) * v y)
    (fun i _ ↦ w i * M)
    (fun i ↦ (((continuousOn_const.mul (hu i)).mul hv).mono hsub).aestronglyMeasurable
      measurableSet_uIoc)
    (fun i ↦ Filter.Eventually.of_forall fun y hy ↦ by
      have hy' : y ∈ Set.Icc a b := hsub hy; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb i y hy') (by simpa [Real.norm_eq_abs] using hM y hy')
        (abs_nonneg _) (le_trans (abs_nonneg _) (hb i a ⟨le_rfl, hab⟩)))
    (Filter.Eventually.of_forall fun _ _ ↦ hw.mul_right M) intervalIntegrable_const
    (Filter.Eventually.of_forall fun y hy ↦ by
      have hs : Summable (fun i ↦ c i * u i y) :=
        .of_norm_bounded hw fun i ↦ by simpa [Real.norm_eq_abs] using hb i y (hsub hy)
      exact hs.hasSum.mul_right (v y))
  have heq : (fun i ↦ c i * ∫ y in a..b, u i y * v y) =
      fun i ↦ ∫ y in a..b, c i * u i y * v y :=
    funext fun i ↦ by simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rwa [heq]

/-! ### Public Infinite-Series PDE and Inner-Product Interchange Theorems -/

/-- Pullback of an advection-removed classical solution `(Θ₁, Θ₂)` to `IsDimensionlessSolution`.
-/
theorem isDimensionlessSolution_of_advRemoved (p : PhysicalParams)
    (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (Θ₁₀ Θ₂₀ : ℝ → ℝ) (Θ₁ Θ₂ : ℝ → ℝ → ℝ)
    (h : p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀ Θ₁ Θ₂) :
    p.IsDimensionlessSolution
      (thetaOfAdvRemoved p.chi1 sHat₁)
      (thetaOfAdvRemoved p.chi2 sHat₂)
      (fun y ↦ Real.exp (p.chi1 * y) * Θ₁₀ y)
      (fun y ↦ Real.exp (p.chi2 * y) * Θ₂₀ y)
      (thetaOfAdvRemoved p.chi1 Θ₁)
      (thetaOfAdvRemoved p.chi2 Θ₂) := by
  rw [p.dimensionless_iff_advRemoved]
  have hs : ∀ c (u : ℝ → ℝ → ℝ), advRemovedSource c (thetaOfAdvRemoved c u) = u := fun c u ↦ by
    ext y τ; simp only [advRemovedSource_def, thetaOfAdvRemoved_def, mul_comm (Real.exp (c * y)),
      mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hi : ∀ c (u₀ : ℝ → ℝ), advRemovedInit c (fun y ↦ Real.exp (c * y) * u₀ y) = u₀ :=
    fun c u₀ ↦ by
      ext y; simp only [advRemovedInit_def, mul_comm (Real.exp (c * y)), mul_assoc, ← Real.exp_add]
      ring_nf; simp
  rw [hs, hs, hi, hi,
    show advRemovedOfTheta p.chi1 (thetaOfAdvRemoved p.chi1 Θ₁) = Θ₁ from
      funext₂ fun y τ ↦ advRemovedOfTheta_thetaOfAdvRemoved p.chi1 _ y τ,
    show advRemovedOfTheta p.chi2 (thetaOfAdvRemoved p.chi2 Θ₂) = Θ₂ from
      funext₂ fun y τ ↦ advRemovedOfTheta_thetaOfAdvRemoved p.chi2 _ y τ]
  exact h

/-- Pullback of an advection-removed classical solution `(Θ₁, Θ₂)` to `IsDimensionalSolution`. -/
theorem isDimensionalSolution_of_advRemoved (p : PhysicalParams)
    (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (Θ₁₀ Θ₂₀ : ℝ → ℝ) (Θ₁ Θ₂ : ℝ → ℝ → ℝ)
    (h : p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀ Θ₁ Θ₂) :
    let sBar₁ := thetaOfAdvRemoved p.chi1 sHat₁
    let sBar₂ := thetaOfAdvRemoved p.chi2 sHat₂
    p.IsDimensionalSolution
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₁ (p.yOfX x) (p.tauOfT t))
      (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * sBar₂ (p.yOfX x) (p.tauOfT t))
      (fun x ↦ p.T_r * (Real.exp (p.chi1 * p.yOfX x) * Θ₁₀ (p.yOfX x)))
      (fun x ↦ p.T_r * (Real.exp (p.chi2 * p.yOfX x) * Θ₂₀ (p.yOfX x)))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi1 Θ₁))
      (p.tempOfTheta (thetaOfAdvRemoved p.chi2 Θ₂)) := by
  dsimp only
  rw [p.dimensional_iff_dimensionless]
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  have hs : ∀ u : ℝ → ℝ → ℝ,
      p.dimlessSource (fun x t ↦ (p.T_r * p.α₂ / p.L ^ 2) * u (p.yOfX x) (p.tauOfT t)) = u :=
    fun u ↦ by ext y τ; simp only [dimlessSource_def, yOfX_xOfY, tauOfT_tOfTau]; field_simp
  have hi : ∀ c (u₀ : ℝ → ℝ),
      p.dimlessInit (fun x ↦ p.T_r * (Real.exp (c * p.yOfX x) * u₀ (p.yOfX x))) =
        fun y ↦ Real.exp (c * y) * u₀ y :=
    fun c u₀ ↦ by ext y; simp [dimlessInit_def, mul_div_cancel_left₀ _ hTr]
  rw [hs, hs, hi, hi,
    show p.thetaOfTemp (p.tempOfTheta (thetaOfAdvRemoved p.chi1 Θ₁)) =
      thetaOfAdvRemoved p.chi1 Θ₁ from funext₂ fun y τ ↦ p.thetaOfTemp_tempOfTheta _ y τ,
    show p.thetaOfTemp (p.tempOfTheta (thetaOfAdvRemoved p.chi2 Θ₂)) =
      thetaOfAdvRemoved p.chi2 Θ₂ from funext₂ fun y τ ↦ p.thetaOfTemp_tempOfTheta _ y τ]
  exact isDimensionlessSolution_of_advRemoved p sHat₁ sHat₂ Θ₁₀ Θ₂₀ Θ₁ Θ₂ h

/-- General infinite-series verification of `IsAdvRemovedSolution` under uniform spatial `C²`
(`HasSummableSpatialModes`), temporal `C¹` (`HasSummableTimeModes`) M-test convergence, and
pointwise initial-series summability. -/
theorem isAdvRemovedSolution_series {ι : Type*} (p : PhysicalParams)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (A B S : ι → ℝ → ℝ) (K : ι → ℝ)
    (hS : ∀ i, ContinuousOn (S i) (Set.Ioi 0))
    (heig : ∀ i, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hAB : ∀ i τ, A i τ = B i τ)
    (hAd : ∀ i, ∀ τ > 0, HasDerivAt (A i) (-lam i ^ 2 * A i τ + S i τ) τ)
    (hBd : ∀ i, ∀ τ > 0, HasDerivAt (B i) (-lam i ^ 2 * B i τ + S i τ) τ)
    (hA0 : ∀ i, A i 0 = K i) (hB0 : ∀ i, B i 0 = K i)
    (hk₁ : ∀ y ∈ Set.Icc 0 p.lBar, Summable (fun i ↦ K i * f₁ i y))
    (hk₂ : ∀ y ∈ Set.Icc p.lBar 1, Summable (fun i ↦ K i * f₂ i y))
    (hs₁ : ∀ τ > 0, HasSummableSpatialModes 0 p.lBar f₁ (fun i ↦ A i τ))
    (hs₂ : ∀ τ > 0, HasSummableSpatialModes p.lBar 1 f₂ (fun i ↦ B i τ))
    (ht₁ : HasSummableTimeModes 0 p.lBar A (fun i τ ↦ -lam i ^ 2 * A i τ + S i τ) f₁)
    (ht₂ : HasSummableTimeModes p.lBar 1 B (fun i τ ↦ -lam i ^ 2 * B i τ + S i τ) f₂) :
    p.IsAdvRemovedSolution (fun y τ ↦ ∑' i, S i τ * f₁ i y) (fun y τ ↦ ∑' i, S i τ * f₂ i y)
      (fun y ↦ ∑' i, K i * f₁ i y) (fun y ↦ ∑' i, K i * f₂ i y)
      (fun y τ ↦ ∑' i, A i τ * f₁ i y) (fun y τ ↦ ∑' i, B i τ * f₂ i y) := by
  have h1_Icc : ∀ τ > 0, ∀ y ∈ Set.Icc 0 p.lBar, HasDerivWithinAt (fun y' ↦ ∑' i, A i τ * f₁ i y')
      (∑' i, A i τ * deriv (f₁ i) y) (Set.Icc 0 p.lBar) y := fun τ hτ _ hy ↦
    hasDerivWithinAt_tsum_mul_Icc (fun i ↦ (heig i).1) (hs₁ τ hτ) hy
  have h2_Icc : ∀ τ > 0, ∀ y ∈ Set.Icc p.lBar 1, HasDerivWithinAt (fun y' ↦ ∑' i, B i τ * f₂ i y')
      (∑' i, B i τ * deriv (f₂ i) y) (Set.Icc p.lBar 1) y := fun τ hτ _ hy ↦
    hasDerivWithinAt_tsum_mul_Icc (fun i ↦ (heig i).2.1) (hs₂ τ hτ) hy
  have hA'c : ∀ i, ContinuousOn (fun τ ↦ -lam i ^ 2 * A i τ + S i τ) (Set.Ioi 0) := fun i ↦
    (continuousOn_const.mul (DifferentiableOn.continuousOn fun τ' hτ' ↦
      (hAd i τ' hτ').differentiableAt.differentiableWithinAt)).add (hS i)
  have hB'c : ∀ i, ContinuousOn (fun τ ↦ -lam i ^ 2 * B i τ + S i τ) (Set.Ioi 0) := fun i ↦
    (continuousOn_const.mul (DifferentiableOn.continuousOn fun τ' hτ' ↦
      (hBd i τ' hτ').differentiableAt.differentiableWithinAt)).add (hS i)
  have h1_Ioo := fun τ hτ ↦ contDiffOn_Ioo_tsum p.lBar_pos (fun i ↦ (heig i).1) (hs₁ τ hτ)
  have h2_Ioo := fun τ hτ ↦ contDiffOn_Ioo_tsum p.lBar_lt_one (fun i ↦ (heig i).2.1) (hs₂ τ hτ)
  have h1_Ioi : ∀ y ∈ Set.Ioo 0 p.lBar, _ := fun _ hy ↦ contDiffOn_Ioi_tsum hAd hA'c ht₁ hy
  have h2_Ioi : ∀ y ∈ Set.Ioo p.lBar 1, _ := fun _ hy ↦ contDiffOn_Ioi_tsum hBd hB'c ht₂ hy
  have hl1 : p.lBar ∈ Set.Icc 0 p.lBar := ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩
  have hl_sum : ∀ τ > 0, ∀ a b : ℝ,
      Summable (fun i ↦ a * (A i τ * f₁ i p.lBar)) ∧
        Summable (fun i ↦ b * (A i τ * deriv (f₁ i) p.lBar)) := fun τ hτ a b ↦ by
    rcases hs₁ τ hτ with ⟨⟨u₀, hu₀, h0⟩, ⟨u₁, hu₁, h1⟩, _⟩
    exact ⟨(Summable.of_norm_bounded hu₀ fun i ↦ by
        simpa [Real.norm_eq_abs] using h0 i p.lBar hl1).mul_left a,
      (Summable.of_norm_bounded hu₁ fun i ↦ by
        simpa [Real.norm_eq_abs] using h1 i p.lBar hl1).mul_left b⟩
  rw [isAdvRemovedSolution_def, isLayerSmooth_def, isLayerSmooth_def]
  refine ⟨⟨fun τ hτ y hy ↦ (h1_Icc τ hτ y hy).differentiableWithinAt,
      fun τ hτ ↦ (h1_Ioo τ hτ).1, fun y hy ↦ (h1_Ioi y hy).1⟩,
    ⟨fun τ hτ y hy ↦ (h2_Icc τ hτ y hy).differentiableWithinAt,
      fun τ hτ ↦ (h2_Ioo τ hτ).1, fun y hy ↦ (h2_Ioi y hy).1⟩,
    ?_, ?_, ?_, ?_, ?_, ?_,
    fun y hy ↦ by
      have hsum : HasSum (fun i ↦ A i 0 * f₁ i y) (∑' i, K i * f₁ i y) := by
        simpa only [hA0] using (hk₁ y hy).hasSum
      exact hsum.tsum_eq,
    fun y hy ↦ by
      have hsum : HasSum (fun i ↦ B i 0 * f₂ i y) (∑' i, K i * f₂ i y) := by
        simpa only [hB0] using (hk₂ y hy).hasSum
      exact hsum.tsum_eq⟩
  · intro y hy τ hτ; rw [(h1_Ioi y hy).2 τ hτ, (h1_Ioo τ hτ).2 y hy]
    exact series_pde_eq p.alphaBar hτ hy p.psi1 (fun i ↦ (heig i).2.2.1 y hy) (hs₁ τ hτ) ht₁
  · intro y hy τ hτ; rw [(h2_Ioi y hy).2 τ hτ, (h2_Ioo τ hτ).2 y hy]
    simpa only [one_mul] using series_pde_eq 1 hτ hy p.psi2
      (fun i ↦ by simpa only [one_mul] using (heig i).2.2.2.1 y hy) (hs₂ τ hτ) ht₂
  · intro τ hτ
    have h0 : (0 : ℝ) ∈ Set.Icc 0 p.lBar := ⟨le_refl 0, le_of_lt p.lBar_pos⟩
    rw [(h1_Icc τ hτ 0 h0).derivWithin (uniqueDiffOn_Icc p.lBar_pos 0 h0), ← tsum_mul_left]
    exact tsum_congr fun i ↦ by rw [(heig i).2.2.2.2.1]; ring
  · intro τ hτ
    have h1 : (1 : ℝ) ∈ Set.Icc p.lBar 1 := ⟨le_of_lt p.lBar_lt_one, le_refl 1⟩
    rw [(h2_Icc τ hτ 1 h1).derivWithin (uniqueDiffOn_Icc p.lBar_lt_one 1 h1), ← tsum_mul_left]
    exact tsum_congr fun i ↦ by rw [(heig i).2.2.2.2.2.1]; ring
  · intro τ hτ
    rcases hl_sum τ hτ p.phi p.mu with ⟨hs0, hs1⟩
    rw [(h1_Icc τ hτ p.lBar hl1).derivWithin (uniqueDiffOn_Icc p.lBar_pos p.lBar hl1),
      ← tsum_mul_left, ← tsum_mul_left, ← hs0.tsum_add hs1]
    exact tsum_congr fun i ↦ by rw [← hAB i τ, (heig i).2.2.2.2.2.2.1]; ring
  · intro τ hτ
    have hl2 : p.lBar ∈ Set.Icc p.lBar 1 := ⟨le_refl p.lBar, le_of_lt p.lBar_lt_one⟩
    rcases hl_sum τ hτ p.eta p.varphi with ⟨hs0, hs1⟩
    rw [(h2_Icc τ hτ p.lBar hl2).derivWithin (uniqueDiffOn_Icc p.lBar_lt_one p.lBar hl2),
      (h1_Icc τ hτ p.lBar hl1).derivWithin (uniqueDiffOn_Icc p.lBar_pos p.lBar hl1),
      ← tsum_mul_left, ← tsum_mul_left, ← hs0.tsum_add hs1]
    exact tsum_congr fun i ↦ by rw [← hAB i τ, (heig i).2.2.2.2.2.2.2]; ring

/-- Dominated-convergence linearity of `bilayerInner` in an infinite modal series on the left. -/
theorem bilayerInner_tsum_left {ι : Type*} [Countable ι] (p : PhysicalParams)
    (c : ι → ℝ) (u₁ u₂ : ι → ℝ → ℝ) {v₁ v₂ : ℝ → ℝ}
    (hu1 : ∀ i, ContinuousOn (u₁ i) (Set.Icc 0 p.lBar))
    (hu2 : ∀ i, ContinuousOn (u₂ i) (Set.Icc p.lBar 1))
    (hv1 : ContinuousOn v₁ (Set.Icc 0 p.lBar)) (hv2 : ContinuousOn v₂ (Set.Icc p.lBar 1))
    (hb1 : ∃ w₁ : ι → ℝ, Summable w₁ ∧ ∀ i, ∀ y ∈ Set.Icc 0 p.lBar, |c i * u₁ i y| ≤ w₁ i)
    (hb2 : ∃ w₂ : ι → ℝ, Summable w₂ ∧ ∀ i, ∀ y ∈ Set.Icc p.lBar 1, |c i * u₂ i y| ≤ w₂ i) :
    p.bilayerInner (fun y ↦ ∑' i, c i * u₁ i y) (fun y ↦ ∑' i, c i * u₂ i y) v₁ v₂ =
      ∑' i, c i * p.bilayerInner (u₁ i) (u₂ i) v₁ v₂ := by
  rcases hb1 with ⟨w₁, hw₁, hb1'⟩; rcases hb2 with ⟨w₂, hw₂, hb2'⟩
  have h1 := (hasSum_intervalIntegral_tsum_mul (le_of_lt p.lBar_pos) c u₁ v₁ hu1 hv1 w₁ hw₁
    hb1').mul_left ((p.varphi * p.phi - p.eta * p.mu) / p.alphaBar)
  have h2 := hasSum_intervalIntegral_tsum_mul (le_of_lt p.lBar_lt_one) c u₂ v₂ hu2 hv2 w₂ hw₂ hb2'
  have heq : (fun i ↦ c i * p.bilayerInner (u₁ i) (u₂ i) v₁ v₂) =
      fun i ↦ ((p.varphi * p.phi - p.eta * p.mu) / p.alphaBar) *
        (c i * ∫ y in (0 : ℝ)..p.lBar, u₁ i y * v₁ y) +
        c i * ∫ y in p.lBar..1, u₂ i y * v₂ y :=
    funext fun i ↦ by rw [bilayerInner_def]; ring
  exact ((heq ▸ h1.add h2).tsum_eq).symm

/-! ### Spatial-Mode Weierstrass M-Test Bounds -/

/-- General Weierstrass M-test sufficiency for trigonometric combinations `A_i cos(ω_i y) +
B_i sin(ω_i y)`. -/
theorem hasSummableSpatialModes_trig_combo {ι : Type*} (a b : ℝ) (A B ω c : ι → ℝ)
    (hc0 : Summable (fun i ↦ |c i| * (|A i| + |B i|)))
    (hc2 : Summable (fun i ↦ |c i| * ω i ^ 2 * (|A i| + |B i|))) :
    HasSummableSpatialModes a b (fun i y ↦ A i * Real.cos (ω i * y) + B i * Real.sin (ω i * y))
      c := by
  have hval : ∀ i y, |A i * Real.cos (ω i * y) + B i * Real.sin (ω i * y)| ≤ |A i| + |B i| :=
    fun i y ↦ (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))
  have hd1 : ∀ i y, deriv (fun y' ↦ A i * Real.cos (ω i * y') + B i * Real.sin (ω i * y')) y =
      -A i * ω i * Real.sin (ω i * y) + B i * ω i * Real.cos (ω i * y) := fun i y ↦ by
    have hlin : HasDerivAt (fun y' : ℝ ↦ ω i * y') (ω i) y := by
      simpa [mul_comm] using (hasDerivAt_id y).const_mul (ω i)
    have h1 := ((Real.hasDerivAt_cos (ω i * y)).comp y hlin).const_mul (A i)
    have h2 := ((Real.hasDerivAt_sin (ω i * y)).comp y hlin).const_mul (B i)
    have hsum : HasDerivAt (fun y' ↦ A i * Real.cos (ω i * y') + B i * Real.sin (ω i * y'))
        (-A i * ω i * Real.sin (ω i * y) + B i * ω i * Real.cos (ω i * y)) y := by
      dsimp [Function.comp] at h1 h2
      convert h1.add h2 using 1; ring
    exact hsum.deriv
  have hd2 : ∀ i y,
      deriv (deriv (fun y' ↦ A i * Real.cos (ω i * y') + B i * Real.sin (ω i * y'))) y =
        -ω i ^ 2 * (A i * Real.cos (ω i * y) + B i * Real.sin (ω i * y)) := fun i y ↦ by
    rw [show deriv (fun y' ↦ A i * Real.cos (ω i * y') + B i * Real.sin (ω i * y')) =
      fun y' ↦ (-A i * ω i) * Real.sin (ω i * y') + (B i * ω i) * Real.cos (ω i * y') from
      funext (hd1 i)]
    have hlin : HasDerivAt (fun y' : ℝ ↦ ω i * y') (ω i) y := by
      simpa [mul_comm] using (hasDerivAt_id y).const_mul (ω i)
    have h1 := ((Real.hasDerivAt_sin (ω i * y)).comp y hlin).const_mul (-A i * ω i)
    have h2 := ((Real.hasDerivAt_cos (ω i * y)).comp y hlin).const_mul (B i * ω i)
    have hsum : HasDerivAt
        (fun y' ↦ (-A i * ω i) * Real.sin (ω i * y') + (B i * ω i) * Real.cos (ω i * y'))
        (-ω i ^ 2 * (A i * Real.cos (ω i * y) + B i * Real.sin (ω i * y))) y := by
      dsimp [Function.comp] at h1 h2
      convert h1.add h2 using 1; ring
    exact hsum.deriv
  refine ⟨⟨(fun i ↦ |c i| * (|A i| + |B i|)), hc0, fun i y _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hval i y) (abs_nonneg _)⟩,
    ⟨_, hc0.add hc2, fun i y _ ↦ ?_⟩, ⟨_, hc2, fun i y _ ↦ ?_⟩⟩
  · have hlin : |-A i * ω i * Real.sin (ω i * y) + B i * ω i * Real.cos (ω i * y)| ≤
        |ω i| * (|A i| + |B i|) := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul]
      have h1 : |A i| * |ω i| * |Real.sin (ω i * y)| ≤ |A i| * |ω i| :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.abs_sin_le_one _)
      have h2 : |B i| * |ω i| * |Real.cos (ω i * y)| ≤ |B i| * |ω i| :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.abs_cos_le_one _)
      linarith)
    have hquad : |ω i| ≤ 1 + ω i ^ 2 := by
      nlinarith [abs_nonneg (ω i), sq_abs (ω i), sq_nonneg (|ω i| - 1 / 2)]
    rw [abs_mul, hd1 i y]
    exact (mul_le_mul_of_nonneg_left (hlin.trans (mul_le_mul_of_nonneg_right hquad (by positivity)))
      (abs_nonneg _)).trans_eq (by ring)
  · rw [abs_mul, hd2 i y, abs_mul, abs_neg, abs_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hval i y) (sq_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)

/-- Weierstrass M-test sufficiency for `HasSummableSpatialModes` on `spatialMode1`. -/
theorem hasSummableSpatialModes_spatialMode1 (p : PhysicalParams) {ι : Type*} (lam c : ι → ℝ)
    (hc0 : Summable (fun i ↦ |c i| * (1 + |p.biBar1| / p.omega1 (lam i))))
    (hc2 : Summable (fun i ↦ |c i| * p.omega1 (lam i) ^ 2 *
      (1 + |p.biBar1| / p.omega1 (lam i)))) :
    HasSummableSpatialModes 0 p.lBar (fun i ↦ p.spatialMode1 (lam i)) c := by
  have hω1_nn : ∀ i, 0 ≤ p.omega1 (lam i) := fun i ↦ by
    rw [omega1_def]; exact Real.sqrt_nonneg _
  have habs : ∀ i, |p.biBar1 / p.omega1 (lam i)| = |p.biBar1| / p.omega1 (lam i) :=
    fun i ↦ by rw [abs_div, abs_of_nonneg (hω1_nn i)]
  have hf : (fun i ↦ p.spatialMode1 (lam i)) =
      fun i y ↦ 1 * Real.cos (p.omega1 (lam i) * y) +
        (p.biBar1 / p.omega1 (lam i)) * Real.sin (p.omega1 (lam i) * y) := by
    ext i y; rw [spatialMode1_def, one_mul]
  rw [hf]
  exact hasSummableSpatialModes_trig_combo 0 p.lBar (fun _ ↦ 1)
    (fun i ↦ p.biBar1 / p.omega1 (lam i)) (fun i ↦ p.omega1 (lam i)) c
    (by simpa [habs] using hc0) (by simpa [habs] using hc2)

/-- Weierstrass M-test sufficiency for `HasSummableSpatialModes` on `regSpatialMode2`. -/
theorem hasSummableSpatialModes_regSpatialMode2 (p : PhysicalParams) {ι : Type*} (lam c : ι → ℝ)
    (hc0 : Summable (fun i ↦ |c i| * (|p.regModalA (lam i)| + |p.modalB (lam i)|)))
    (hc2 : Summable (fun i ↦ |c i| * p.omega2 (lam i) ^ 2 *
      (|p.regModalA (lam i)| + |p.modalB (lam i)|))) :
    HasSummableSpatialModes p.lBar 1 (fun i ↦ p.regSpatialMode2 (lam i)) c :=
  hasSummableSpatialModes_trig_combo p.lBar 1 (fun i ↦ p.regModalA (lam i))
    (fun i ↦ p.modalB (lam i)) (fun i ↦ p.omega2 (lam i)) c hc0 hc2

/-- Weierstrass M-test sufficiency for `HasSummableSpatialModes` on `spatialMode2`. -/
theorem hasSummableSpatialModes_spatialMode2 (p : PhysicalParams) {ι : Type*} (lam c : ι → ℝ)
    (hc0 : Summable (fun i ↦ |c i| * (|p.modalA (lam i)| + |p.modalB (lam i)|)))
    (hc2 : Summable (fun i ↦ |c i| * p.omega2 (lam i) ^ 2 *
      (|p.modalA (lam i)| + |p.modalB (lam i)|))) :
    HasSummableSpatialModes p.lBar 1 (fun i ↦ p.spatialMode2 (lam i)) c :=
  hasSummableSpatialModes_trig_combo p.lBar 1 (fun i ↦ p.modalA (lam i))
    (fun i ↦ p.modalB (lam i)) (fun i ↦ p.omega2 (lam i)) c hc0 hc2

/-! ### Exponential Decay and Duhamel Modal-Amplitude Bounds -/

/-- Preservation of `HasSummableSpatialModes` under dissipative exponential damping
`\exp(-λ_i^2 τ)` for any `τ ≥ 0`. -/
theorem hasSummableSpatialModes_exp_decay {ι : Type*} (a b : ℝ) (f : ι → ℝ → ℝ)
    (lam K : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hsm : HasSummableSpatialModes a b f K) :
    HasSummableSpatialModes a b f (fun i ↦ K i * Real.exp (-lam i ^ 2 * τ)) := by
  rcases hsm with ⟨⟨u₀, hu₀, h0⟩, ⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
  have hle : ∀ i z, |K i * Real.exp (-lam i ^ 2 * τ) * z| ≤ |K i * z| := fun i z ↦ by
    have hexp : Real.exp (-lam i ^ 2 * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hτ)
    rw [show K i * Real.exp (-lam i ^ 2 * τ) * z = Real.exp (-lam i ^ 2 * τ) * (K i * z) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hexp
  exact ⟨⟨u₀, hu₀, fun i y hy ↦ (hle i _).trans (h0 i y hy)⟩,
    ⟨u₁, hu₁, fun i y hy ↦ (hle i _).trans (h1 i y hy)⟩,
    ⟨u₂, hu₂, fun i y hy ↦ (hle i _).trans (h2 i y hy)⟩⟩

/-- Automatic `HasSummableTimeModes` from `HasSummableSpatialModes` for homogeneously damped
modes `K_i \exp(-λ_i^2 τ)` via the uniform tail bound `λ_i^2 \exp(-λ_i^2 τ) ≤ 1 / τ₀`. -/
theorem hasSummableTimeModes_exp_decay {ι : Type*} (a b : ℝ) (f : ι → ℝ → ℝ)
    (lam K : ι → ℝ) (hsm : HasSummableSpatialModes a b f K) :
    HasSummableTimeModes a b (fun i τ ↦ K i * Real.exp (-lam i ^ 2 * τ))
      (fun i τ ↦ -lam i ^ 2 * (K i * Real.exp (-lam i ^ 2 * τ))) f := by
  rcases hsm.1 with ⟨u₀, hu₀, h0⟩
  intro τ₀ hτ₀
  refine ⟨⟨u₀, hu₀, fun i τ hτ y hy ↦ ?_⟩,
    ⟨fun i ↦ (1 / τ₀) * u₀ i, hu₀.mul_left (1 / τ₀), fun i τ hτ y hy ↦ ?_⟩⟩
  · have hexp : Real.exp (-lam i ^ 2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_trans (le_of_lt hτ₀) hτ))
    rw [show K i * Real.exp (-lam i ^ 2 * τ) * f i y =
        Real.exp (-lam i ^ 2 * τ) * (K i * f i y) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hexp).trans (h0 i y (Set.Ioo_subset_Icc_self hy))
  · have hle : Real.exp (-lam i ^ 2 * τ) ≤ Real.exp (-lam i ^ 2 * τ₀) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (lam i), Set.mem_Ici.mp hτ])
    have hexp_inv : lam i ^ 2 * Real.exp (-lam i ^ 2 * τ₀) ≤ 1 / τ₀ := by
      have hadd := Real.add_one_le_exp (lam i ^ 2 * τ₀)
      have hmul : lam i ^ 2 * τ₀ * Real.exp (-lam i ^ 2 * τ₀) ≤
          Real.exp (lam i ^ 2 * τ₀) * Real.exp (-lam i ^ 2 * τ₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add, show lam i ^ 2 * τ₀ + -lam i ^ 2 * τ₀ = 0 by ring, Real.exp_zero] at hmul
      exact (le_div_iff₀ hτ₀).mpr (by linarith)
    rw [show -lam i ^ 2 * (K i * Real.exp (-lam i ^ 2 * τ)) * f i y =
        (-1) * (lam i ^ 2 * Real.exp (-lam i ^ 2 * τ)) * (K i * f i y) by ring,
      abs_mul, abs_mul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _)))]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hle (sq_nonneg (lam i))).trans hexp_inv)
      (h0 i y (Set.Ioo_subset_Icc_self hy)) (abs_nonneg _) (div_nonneg zero_le_one (le_of_lt hτ₀))

/-- Factorization of `HasSummableTimeModes` into spatial mode bounds `|f_i(y)| ≤ M_i` and
time-dependent coefficient bounds on `[τ₀, ∞)`. -/
theorem hasSummableTimeModes_of_mode_bound {ι : Type*} (a b : ℝ) (A A' : ι → ℝ → ℝ)
    (f : ι → ℝ → ℝ) (M : ι → ℝ) (hfb : ∀ i, ∀ y ∈ Set.Ioo a b, |f i y| ≤ M i)
    (hm : ∀ τ₀ : ℝ, 0 < τ₀ →
      (∃ w₀ : ι → ℝ, Summable w₀ ∧ ∀ i, ∀ τ ∈ Set.Ici τ₀, |A i τ| * M i ≤ w₀ i) ∧
      (∃ w₁ : ι → ℝ, Summable w₁ ∧ ∀ i, ∀ τ ∈ Set.Ici τ₀, |A' i τ| * M i ≤ w₁ i)) :
    HasSummableTimeModes a b A A' f := by
  intro τ₀ hτ₀
  rcases hm τ₀ hτ₀ with ⟨⟨w₀, hw₀, h0⟩, ⟨w₁, hw₁, h1⟩⟩
  exact ⟨⟨w₀, hw₀, fun i τ hτ y hy ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hfb i y hy) (abs_nonneg _)).trans (h0 i τ hτ)⟩,
    ⟨w₁, hw₁, fun i τ hτ y hy ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hfb i y hy) (abs_nonneg _)).trans (h1 i τ hτ)⟩⟩

private lemma abs_exp_mul_add_integral_le (c K M_S : ℝ) {S : ℝ → ℝ}
    (hc : 0 < c) (hS : Continuous S) (hM : ∀ s, |S s| ≤ M_S) {τ : ℝ} (hτ : 0 ≤ τ) :
    |Real.exp (-c * τ) * (K + ∫ s in (0 : ℝ)..τ, S s * Real.exp (c * s))| ≤ |K| + M_S / c := by
  have hM0 : 0 ≤ M_S := (abs_nonneg (S 0)).trans (hM 0)
  have hce : Continuous (fun s ↦ Real.exp (c * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint_norm : |∫ s in (0 : ℝ)..τ, S s * Real.exp (c * s)| ≤
      ∫ s in (0 : ℝ)..τ, |S s * Real.exp (c * s)| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ S s * Real.exp (c * s)) hτ
  have hint_abs : |∫ s in (0 : ℝ)..τ, S s * Real.exp (c * s)| ≤
      ∫ s in (0 : ℝ)..τ, M_S * Real.exp (c * s) :=
    hint_norm.trans
      (intervalIntegral.integral_mono_on hτ ((hS.mul hce).abs.intervalIntegrable 0 τ)
        ((continuous_const.mul hce).intervalIntegrable 0 τ) fun s _ ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hM s) (le_of_lt (Real.exp_pos _)))
  have hint_eval : ∫ s in (0 : ℝ)..τ, M_S * Real.exp (c * s) =
      (M_S / c) * (Real.exp (c * τ) - 1) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun t ↦ (M_S / c) * Real.exp (c * t)) (M_S * Real.exp (c * s)) s := by
      intro s _
      have hexp : HasDerivAt (fun t ↦ Real.exp (c * t)) (Real.exp (c * s) * c) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      convert hexp.const_mul (M_S / c) using 1
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul hce).intervalIntegrable 0 τ)]
    simp [mul_zero, Real.exp_zero]; ring
  have hexp_le : Real.exp (-c * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hc)) hτ)
  have hexp_cancel : Real.exp (-c * τ) * Real.exp (c * τ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-c * τ) * |K + ∫ s in (0 : ℝ)..τ, S s * Real.exp (c * s)|
    _ ≤ Real.exp (-c * τ) * (|K| + (M_S / c) * (Real.exp (c * τ) - 1)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right
          (hint_abs.trans_eq hint_eval) _)) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-c * τ) * |K| + (M_S / c) * (1 - Real.exp (-c * τ)) := by
        calc Real.exp (-c * τ) * (|K| + (M_S / c) * (Real.exp (c * τ) - 1))
          _ = Real.exp (-c * τ) * |K| +
              (M_S / c) * (Real.exp (-c * τ) * Real.exp (c * τ) - Real.exp (-c * τ)) := by ring
          _ = Real.exp (-c * τ) * |K| + (M_S / c) * (1 - Real.exp (-c * τ)) := by rw [hexp_cancel]
    _ ≤ 1 * |K| + (M_S / c) * 1 := add_le_add (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-c * τ)])
          (div_nonneg hM0 (le_of_lt hc)))
    _ = |K| + M_S / c := by ring

/-- Uniform-in-time Duhamel amplitude bound `|\bar{A}_n(τ)| ≤ |K_n| + M_S / λ_n^2` for `τ ≥ 0`
when `|S_n(s)| ≤ M_S` (`\eqref{solEDO}`). -/
theorem modalCoeffA_abs_le_of_bound (ψ₁ αBar ω₁ K : ℝ) {S : ℝ → ℝ} {lam M_S : ℝ}
    (hlam : 0 < lam ^ 2) (hω₁ : lam ^ 2 + ψ₁ = αBar * ω₁ ^ 2)
    (hS : Continuous S) (hM : ∀ s, |S s| ≤ M_S) {τ : ℝ} (hτ : 0 ≤ τ) :
    |modalCoeffA ψ₁ αBar ω₁ K S τ| ≤ |K| + M_S / lam ^ 2 := by
  have he1 : ψ₁ - αBar * ω₁ ^ 2 = -lam ^ 2 := by linarith
  have he2 : αBar * ω₁ ^ 2 - ψ₁ = lam ^ 2 := by linarith
  rw [modalCoeffA_def, he1, he2]
  exact abs_exp_mul_add_integral_le (lam ^ 2) K M_S hlam hS hM hτ

/-- Uniform-in-time Duhamel amplitude bound `|\bar{B}_n(τ)| ≤ |K_n| + M_S / λ_n^2` for `τ ≥ 0`
when `|S_n(s)| ≤ M_S` (`\eqref{solEDO}`). -/
theorem modalCoeffB_abs_le_of_bound (ψ₂ ω₂ K : ℝ) {S : ℝ → ℝ} {lam M_S : ℝ}
    (hlam : 0 < lam ^ 2) (hω₂ : lam ^ 2 + ψ₂ = ω₂ ^ 2)
    (hS : Continuous S) (hM : ∀ s, |S s| ≤ M_S) {τ : ℝ} (hτ : 0 ≤ τ) :
    |modalCoeffB ψ₂ ω₂ K S τ| ≤ |K| + M_S / lam ^ 2 := by
  have he1 : ψ₂ - ω₂ ^ 2 = -lam ^ 2 := by linarith
  have he2 : ω₂ ^ 2 - ψ₂ = lam ^ 2 := by linarith
  rw [modalCoeffB_def, he1, he2]
  exact abs_exp_mul_add_integral_le (lam ^ 2) K M_S hlam hS hM hτ

end PhysicalParams

end

end Papers.arxiv_2410_19018
