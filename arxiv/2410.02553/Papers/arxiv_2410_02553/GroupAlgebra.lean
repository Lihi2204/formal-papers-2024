module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Eisaei, M. J. Mehdipour, Gh. R. Moghimi,
   "Jordan left $\alpha$-centralizer on certain algebras", arXiv:2410.02553,
   https://arxiv.org/abs/2410.02553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Group.Convolution.Kernel

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Group Algebra `L¹(G)` and Measure Algebra `M(G)`

This module sets up the harmonic analysis infrastructure on a locally compact topological group
`G` with a regular left Haar measure `μ` needed for the group-algebra results in
`arXiv:2410.02553` (Section 1 introduction and Section 3). All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib and TauCeti
carriers `Lp ℂ 1 μ`, `MeasureTheory.Lp.convolutionL`, `MeasureTheory.Measure.approximateIdentity`,
`ZeroAtInftyContinuousMap G ℂ` (`C₀(G, ℂ)`), `StrongDual ℂ C₀(G, ℂ)`, and `WeakDual ℂ C₀(G, ℂ)`.

## Main definitions and results

* `approxIdLp`, `coeFn_approxIdLp`, `norm_approxIdLp`, `tendsto_convolutionL_approxIdLp_left`,
  `tendsto_convolutionL_approxIdLp_right`: complexified approximate identity on `Lp ℂ 1 μ` with
  unit `L¹` norm and two-sided convergence.
* `rightUniformContinuous_zeroAtInfty`, `leftShiftZeroAtInfty`, `leftShiftConvFn`, `measureConv`:
  right-uniform continuity of `C₀(G, ℂ)` and Banach algebra convolution on
  `StrongDual ℂ C₀(G, ℂ)`.
* `toMeasureDual`, `toMeasureDual_apply`, `toMeasureDual_injective`, `toMeasureDual_convolutionL`:
  isometric algebra embedding `Lp ℂ 1 μ →ₗᵢ[ℂ] StrongDual ℂ C₀(G, ℂ)`.
* `continuous_measureConv_left_weakDual`, `tendsto_measureConv_approxIdLp_weakDual`: weak*
  continuity of right convolution by `L¹(G)` and weak* convergence `ν * e_U → ν`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_02553

open Filter Function MeasureTheory MeasureTheory.Measure Topology TopologicalSpace TauCeti
open scoped ENNReal ZeroAtInfty CompactlySupported Pointwise

/-! ### 1. Complex Approximate Identity on `Lp ℂ 1 μ` -/

section ApproximateIdentity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Complexified approximate identity in `Lp ℂ 1 μ` built from `μ.approximateIdentityLp U`. -/
def approxIdLp (U : OpenNhdsOf (1 : G)) : Lp ℂ 1 μ :=
  Complex.ofRealCLM.compLp (μ.approximateIdentityLp U)

variable {μ}

/-- Almost everywhere, `approxIdLp μ U` agrees with the complexified continuous kernel
`μ.approximateIdentity U`. -/
theorem coeFn_approxIdLp (U : OpenNhdsOf (1 : G)) :
    approxIdLp μ U =ᵐ[μ] fun x ↦ (μ.approximateIdentity U x : ℂ) := by
  dsimp only [approxIdLp]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (μ.approximateIdentityLp U),
    μ.coeFn_approximateIdentityLp U] with x hx₁ hx₂
  rw [hx₁, Complex.ofRealCLM_apply, hx₂]

/-- Each complex approximate identity kernel has unit `L¹` norm. -/
@[simp]
theorem norm_approxIdLp (U : OpenNhdsOf (1 : G)) : ‖approxIdLp μ U‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  have hnorm : ∫ x, ‖approxIdLp μ U x‖ ∂μ = ∫ x, ‖μ.approximateIdentityLp U x‖ ∂μ := by
    dsimp only [approxIdLp]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (μ.approximateIdentityLp U)] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  rw [hnorm, ← L1.norm_eq_integral_norm, μ.norm_approximateIdentityLp U]

/-- Each complex approximate identity kernel has integral `1`. -/
@[simp]
theorem integral_approxIdLp (U : OpenNhdsOf (1 : G)) : ∫ x, approxIdLp μ U x ∂μ = 1 := by
  have hint : ∫ x, approxIdLp μ U x ∂μ =
      ∫ x, Complex.ofRealCLM (μ.approximateIdentityLp U x) ∂μ := by
    dsimp only [approxIdLp]
    exact integral_congr_ae (Complex.ofRealCLM.coeFn_compLp (μ.approximateIdentityLp U))
  have hcomm :=
    Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn (μ.approximateIdentityLp U))
  rw [hint, hcomm, μ.integral_approximateIdentityLp U, Complex.ofRealCLM_apply,
    Complex.ofReal_one]

/-- Convolution on the left by `Complex.ofRealCLM.compLp h` agrees with real-scalar
convolution by `h` on `Lp ℂ 1 μ`. -/
private theorem convolutionL_ofRealCLM_compLp [μ.InnerRegularCompactLTTop]
    (h : Lp ℝ 1 μ) (φ : Lp ℂ 1 μ) :
    Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top (Complex.ofRealCLM.compLp h) φ =
      Lp.convolutionL (𝕜 := ℝ) (E := ℂ) μ 1 ENNReal.one_ne_top h φ := by
  rw [Lp.convolutionL_apply, Lp.convolutionL_apply]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp h] with y hy
  have htr : Lp.leftTranslation μ 1 ℂ y φ = Lp.leftTranslation μ 1 ℝ y φ := by
    rw [Lp.leftTranslation_apply, Lp.leftTranslation_apply]
  rw [hy, Complex.ofRealCLM_apply, htr]; rfl

/-- Left approximate identity convergence in `Lp ℂ 1 μ`. -/
theorem tendsto_convolutionL_approxIdLp_left [μ.InnerRegularCompactLTTop] (φ : Lp ℂ 1 μ) :
    Tendsto (fun U ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top (approxIdLp μ U) φ)
      atBot (𝓝 φ) := by
  have heq : (fun U ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top (approxIdLp μ U) φ) =
      (fun U ↦ Lp.convolutionL (𝕜 := ℝ) (E := ℂ) μ 1 ENNReal.one_ne_top
        (μ.approximateIdentityLp U) φ) :=
    funext fun U ↦ convolutionL_ofRealCLM_compLp (μ.approximateIdentityLp U) φ
  rw [heq]
  exact μ.tendsto_approximateIdentityLp_convolutionL ENNReal.one_ne_top φ

/-- Right approximate identity convergence in `Lp ℂ 1 μ`, deduced via modular inversion. -/
theorem tendsto_convolutionL_approxIdLp_right [μ.Regular] (φ : Lp ℂ 1 μ) :
    Tendsto (fun U ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top φ (approxIdLp μ U))
      atBot (𝓝 φ) := by
  rw [(Lp.modularInversion (E := ℂ) μ 1 ℂ).toHomeomorph.isInducing.tendsto_nhds_iff]
  simp only [comp_def, LinearIsometryEquiv.coe_toHomeomorph, Lp.modularInversion_convolutionL]
  have hmod (U : OpenNhdsOf (1 : G)) : Lp.modularInversion μ 1 ℂ (approxIdLp μ U) =
      Complex.ofRealCLM.compLp (Lp.modularInversion μ 1 ℝ (μ.approximateIdentityLp U)) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_modularInversion (𝕜 := ℂ) (approxIdLp μ U),
      (quasiMeasurePreserving_inv_of_regular μ).ae (coeFn_approxIdLp U),
      Complex.ofRealCLM.coeFn_compLp (Lp.modularInversion μ 1 ℝ (μ.approximateIdentityLp U)),
      Lp.coeFn_modularInversion (𝕜 := ℝ) (μ.approximateIdentityLp U),
      (quasiMeasurePreserving_inv_of_regular μ).ae
        (μ.coeFn_approximateIdentityLp U)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₄, h₅]
    simp only [Complex.ofRealCLM_apply, ENNReal.toReal_one, inv_one, Real.rpow_one,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  have heq : (fun U ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top
        (Lp.modularInversion μ 1 ℂ (approxIdLp μ U)) (Lp.modularInversion μ 1 ℂ φ)) =
      (fun U ↦ Lp.convolutionL (𝕜 := ℝ) (E := ℂ) μ 1 ENNReal.one_ne_top
        (Lp.modularInversion μ 1 ℝ (μ.approximateIdentityLp U))
        (Lp.modularInversion μ 1 ℂ φ)) :=
    funext fun U ↦ (hmod U) ▸ convolutionL_ofRealCLM_compLp _ _
  rw [heq]
  refine Lp.tendsto_convolutionL_left
    (fun U ↦ by simpa using Lp.modularInversion_mono (μ.approximateIdentityLp_nonneg U))
    (fun U ↦ by rw [Lp.integral_modularInversion, μ.integral_approximateIdentityLp])
    (fun S hS ↦ ?_) (Lp.modularInversion μ 1 ℂ φ)
  filter_upwards [μ.eventually_approximateIdentityLp_ae_eq_zero (inv_mem_nhds_one G hS)] with U hU
  filter_upwards [Lp.coeFn_modularInversion (𝕜 := ℝ) (μ.approximateIdentityLp U),
    (quasiMeasurePreserving_inv_of_regular μ).ae hU] with x hx hx' hxS
  rw [hx, hx' (by simpa using hxS), smul_zero]

end ApproximateIdentity

/-! ### 2. Right-Uniform Continuity of `C₀(G, ℂ)` and Convolution on `StrongDual ℂ C₀(G, ℂ)` -/

section MeasureConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every function in `C₀(G, ℂ)` is right-uniformly continuous: `f (x * y)` is uniformly close
to `f x` for `y` near `1`. -/
theorem rightUniformContinuous_zeroAtInfty (f : C₀(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ x y : G, y ∈ U → ‖f (x * y) - f x‖ ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨L, hLcomp, hL⟩ := mem_cocompact.mp (zero_at_infty f (Metric.ball_mem_nhds 0 hε3))
  let K : Set G := {z : G | ε / 3 ≤ ‖f z‖}
  have hKL : K ⊆ L := fun z hz ↦ by_contra fun hzL ↦ not_lt_of_ge hz (by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hL hzL)
  have hKcomp : IsCompact K := hLcomp.of_isClosed_subset (isClosed_le continuous_const
    f.continuous.norm) hKL
  let O : Set (G × G) := {p : G × G | ‖f (p.1 * p.2) - f p.1‖ < ε / 3}
  have hOopen : IsOpen O := isOpen_lt
    ((f.continuous.comp continuous_mul).sub (f.continuous.comp continuous_fst)).norm
    continuous_const
  have hKO : K ×ˢ {(1 : G)} ⊆ O := fun ⟨x, y⟩ ⟨_, hy⟩ ↦ by
    change y ∈ {(1 : G)} at hy
    simpa [O, Set.mem_singleton_iff.mp hy] using hε3
  obtain ⟨_, W, _, hWopen, hKV, h1W, hVWO⟩ :=
    generalized_tube_lemma hKcomp isCompact_singleton hOopen hKO
  have hWnhds : W ∈ 𝓝 (1 : G) := hWopen.mem_nhds (h1W (Set.mem_singleton 1))
  refine ⟨W ∩ W⁻¹, Filter.inter_mem hWnhds (inv_mem_nhds_one G hWnhds), fun x y hy ↦ ?_⟩
  by_cases hxK : x ∈ K
  · have hlt : ‖f (x * y) - f x‖ < ε / 3 := by
      simpa only [O, Set.mem_ofPred_eq] using hVWO (Set.mk_mem_prod (hKV hxK) hy.1)
    linarith
  · by_cases hxyK : x * y ∈ K
    · have hlt : ‖f ((x * y) * y⁻¹) - f (x * y)‖ < ε / 3 := by
        simpa only [O, Set.mem_ofPred_eq] using
          hVWO (Set.mk_mem_prod (hKV hxyK) (by simpa only [Set.mem_inv] using hy.2))
      rw [mul_inv_cancel_right, norm_sub_rev] at hlt
      linarith
    · calc ‖f (x * y) - f x‖ ≤ ‖f (x * y)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ ε / 3 + ε / 3 := add_le_add (not_le.mp hxyK).le (not_le.mp hxK).le
        _ ≤ ε := by linarith

/-- Every function in `C₀(G, ℂ)` is also left-uniformly continuous: `f (u * x)` is uniformly
close to `f x` for `u` near `1`. -/
theorem leftUniformContinuous_zeroAtInfty (f : C₀(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ u x : G, u ∈ U → ‖f (u * x) - f x‖ ≤ ε := by
  obtain ⟨W, hW, hWg⟩ :=
    rightUniformContinuous_zeroAtInfty (f.comp (Homeomorph.inv G).toCocompactMap) hε
  refine ⟨W⁻¹, inv_mem_nhds_one G hW, fun u x hu ↦ ?_⟩
  simpa using hWg x⁻¹ u⁻¹ (by simpa only [Set.mem_inv] using hu)

/-- Left shift of `f ∈ C₀(G, ℂ)` by `x ∈ G`: `(leftShiftZeroAtInfty x f) y = f (x * y)`. -/
def leftShiftZeroAtInfty (x : G) (f : C₀(G, ℂ)) : C₀(G, ℂ) :=
  f.comp (Homeomorph.mulLeft x).toCocompactMap

/-- Evaluation of `leftShiftZeroAtInfty x f` at `y` is `f (x * y)`. -/
@[simp]
theorem leftShiftZeroAtInfty_apply (x : G) (f : C₀(G, ℂ)) (y : G) :
    leftShiftZeroAtInfty x f y = f (x * y) :=
  rfl

/-- Left shifting preserves the uniform norm on `C₀(G, ℂ)`. -/
@[simp]
theorem norm_leftShiftZeroAtInfty (x : G) (f : C₀(G, ℂ)) :
    ‖leftShiftZeroAtInfty x f‖ = ‖f‖ :=
  ZeroAtInftyContinuousMap.norm_comp_toCocompactMap f (Homeomorph.mulLeft x)

/-- Left shift distributes over addition. -/
@[simp]
theorem leftShiftZeroAtInfty_add (x : G) (f g : C₀(G, ℂ)) :
    leftShiftZeroAtInfty x (f + g) = leftShiftZeroAtInfty x f + leftShiftZeroAtInfty x g := by
  ext y; rfl

/-- Left shift commutes with scalar multiplication. -/
@[simp]
theorem leftShiftZeroAtInfty_smul (x : G) (c : ℂ) (f : C₀(G, ℂ)) :
    leftShiftZeroAtInfty x (c • f) = c • leftShiftZeroAtInfty x f := by
  ext y; rfl

/-- Left shift turns group multiplication into composition in reverse order. -/
theorem leftShiftZeroAtInfty_mul (x y : G) (f : C₀(G, ℂ)) :
    leftShiftZeroAtInfty (x * y) f = leftShiftZeroAtInfty y (leftShiftZeroAtInfty x f) := by
  ext z; simp [mul_assoc]

/-- The map `x ↦ leftShiftZeroAtInfty x f` is continuous into `C₀(G, ℂ)`. -/
theorem continuous_leftShiftZeroAtInfty (f : C₀(G, ℂ)) :
    Continuous (fun x : G ↦ leftShiftZeroAtInfty x f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨U, hU, hUf⟩ := leftUniformContinuous_zeroAtInfty f (half_pos hε)
  have hcont : ContinuousAt (fun x : G ↦ x * x₀⁻¹) x₀ :=
    (continuous_id.mul continuous_const).continuousAt
  have hmem : ∀ᶠ x in 𝓝 x₀, x * x₀⁻¹ ∈ U :=
    hcont.preimage_mem_nhds (by simpa only [mul_inv_cancel] using hU)
  filter_upwards [hmem] with x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun y ↦ ?_)
    (half_lt_self hε)
  change ‖f (x * y) - f (x₀ * y)‖ ≤ ε / 2
  rw [show x * y = (x * x₀⁻¹) * (x₀ * y) by simp [mul_assoc]]
  exact hUf (x * x₀⁻¹) (x₀ * y) hx

section VanishAtInfty

variable [LocallyCompactSpace G]

/-- For a compactly supported continuous function `h : C_c(G, ℂ)`,
`x ↦ ν (leftShiftZeroAtInfty x h)` vanishes at infinity. -/
private theorem tendsto_leftShiftZeroAtInfty_cocompact_of_compactSupport
    (ν : StrongDual ℂ C₀(G, ℂ)) (h : C_c(G, ℂ)) :
    Tendsto (fun x : G ↦ ν (leftShiftZeroAtInfty x h.toZeroAtInfty)) (cocompact G) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hν0 : ‖ν‖ = 0
  · filter_upwards with x
    have h0 : ‖ν (leftShiftZeroAtInfty x h.toZeroAtInfty)‖ ≤ 0 := by
      simpa [hν0] using ν.le_opNorm (leftShiftZeroAtInfty x h.toZeroAtInfty)
    simpa [dist_zero_right, le_antisymm h0 (norm_nonneg _)] using hε
  by_cases hh0 : ‖h.toZeroAtInfty‖ = 0
  · filter_upwards with x
    have h0 : ‖ν (leftShiftZeroAtInfty x h.toZeroAtInfty)‖ ≤ 0 := by
      simpa [hh0] using ν.le_opNorm (leftShiftZeroAtInfty x h.toZeroAtInfty)
    simpa [dist_zero_right, le_antisymm h0 (norm_nonneg _)] using hε
  have hν_pos : 0 < ‖ν‖ := lt_of_le_of_ne (norm_nonneg ν) (Ne.symm hν0)
  have hh_pos : 0 < ‖h.toZeroAtInfty‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
  let δ : ℝ := ε / (2 * ‖h.toZeroAtInfty‖)
  have hδ : 0 < δ := by positivity
  let M : ℝ := max 0 (‖ν‖ - δ / 2)
  have hM_nonneg : 0 ≤ M := le_max_left 0 _
  have hM_lt : M < ‖ν‖ := max_lt hν_pos (sub_lt_self ‖ν‖ (half_pos hδ))
  have hM_gt : ‖ν‖ - δ < M := lt_of_lt_of_le (by linarith) (le_max_right 0 (‖ν‖ - δ / 2))
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : C₀(G, ℂ), M * ‖g₁‖ < ‖ν g₁‖ := by
    by_contra! hle
    exact absurd ((ContinuousLinearMap.opNorm_le_iff hM_nonneg).mpr hle) hM_lt.not_ge
  have hg₁_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hg₁
  let g₂ : C₀(G, ℂ) := ((‖g₁‖⁻¹ : ℝ) : ℂ) • g₁
  have hg₂_norm : ‖g₂‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg₁_pos.le),
      inv_mul_cancel₀ hg₁_pos.ne']
  have hνg₂_gt : M < ‖ν g₂‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hg₁_pos.le)]
    exact (lt_inv_mul_iff₀' hg₁_pos).mpr hg₁
  let ε₁ : ℝ := min (1 / 4) ((‖ν g₂‖ - M) / (2 * (‖ν‖ + M) + 1))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (div_pos (sub_pos.mpr hνg₂_gt) (by positivity))
  have hε₁_le : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_mul : (‖ν‖ + M) * ε₁ < ‖ν g₂‖ - M := by
    have hden : 0 < 2 * (‖ν‖ + M) + 1 := by positivity
    calc
      (‖ν‖ + M) * ε₁ ≤ (‖ν‖ + M) * ((‖ν g₂‖ - M) / (2 * (‖ν‖ + M) + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ((‖ν‖ + M) / (2 * (‖ν‖ + M) + 1)) * (‖ν g₂‖ - M) := by ring
      _ < 1 * (‖ν g₂‖ - M) := mul_lt_mul_of_pos_right
          ((div_lt_one hden).mpr (by linarith [norm_nonneg ν])) (sub_pos.mpr hνg₂_gt)
      _ = ‖ν g₂‖ - M := one_mul _
  obtain ⟨g₃, hg₃⟩ :=
    Metric.denseRange_iff.mp (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := G)
      (E := ℂ)) g₂ ε₁ hε₁_pos
  rw [dist_comm, dist_eq_norm] at hg₃
  have hg₃_norm_gt : 1 / 2 < ‖g₃.toZeroAtInfty‖ := by
    have := norm_sub_norm_le g₂ g₃.toZeroAtInfty; rw [norm_sub_rev] at this
    linarith [hg₂_norm, hg₃, hε₁_le]
  have hg₃_norm_lt : ‖g₃.toZeroAtInfty‖ < 1 + ε₁ := by
    have := norm_le_norm_sub_add g₃.toZeroAtInfty g₂; linarith [hg₂_norm, hg₃]
  have hνg₃_gt : M * ‖g₃.toZeroAtInfty‖ < ‖ν g₃.toZeroAtInfty‖ := by
    have h1 := norm_sub_norm_le (ν g₂) (ν g₃.toZeroAtInfty); rw [← map_sub] at h1
    have h2 : ‖ν (g₂ - g₃.toZeroAtInfty)‖ < ‖ν‖ * ε₁ := by
      refine (ν.le_opNorm _).trans_lt ?_
      rw [norm_sub_rev]; exact mul_lt_mul_of_pos_left hg₃ hν_pos
    have hMbd : M * ‖g₃.toZeroAtInfty‖ ≤ M * (1 + ε₁) :=
      mul_le_mul_of_nonneg_left hg₃_norm_lt.le hM_nonneg
    linarith
  have hg₃_pos : 0 < ‖g₃.toZeroAtInfty‖ := by linarith
  have hνg₃_ne : ν g₃.toZeroAtInfty ≠ 0 := fun h0 ↦ by
    have hle : M * ‖g₃.toZeroAtInfty‖ < 0 := by simpa [h0] using hνg₃_gt
    exact absurd hle (not_lt.mpr (mul_nonneg hM_nonneg hg₃_pos.le))
  let c₀ : ℂ := ((‖ν g₃.toZeroAtInfty‖ : ℝ) : ℂ) /
    (((‖g₃.toZeroAtInfty‖ : ℝ) : ℂ) * ν g₃.toZeroAtInfty)
  let g₀ : C_c(G, ℂ) := c₀ • g₃
  have hc₀_norm : ‖c₀‖ = ‖g₃.toZeroAtInfty‖⁻¹ := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hg₃_pos.le,
      div_mul_cancel_right₀ (norm_ne_zero_iff.mpr hνg₃_ne)]
  have hg₀_norm : ‖g₀.toZeroAtInfty‖ = 1 := by
    rw [CompactlySupportedContinuousMap.toZeroAtInfty_smul, norm_smul, hc₀_norm,
      inv_mul_cancel₀ hg₃_pos.ne']
  have hνg₀_re : M < (ν g₀.toZeroAtInfty).re := by
    have hval : ν g₀.toZeroAtInfty = ((‖ν g₃.toZeroAtInfty‖ / ‖g₃.toZeroAtInfty‖ : ℝ) : ℂ) := by
      rw [CompactlySupportedContinuousMap.toZeroAtInfty_smul, map_smul, smul_eq_mul,
        Complex.ofReal_div]
      dsimp [c₀]
      have hg₃c : ((‖g₃.toZeroAtInfty‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg₃_pos.ne'
      field_simp [hg₃c, hνg₃_ne]
    rw [hval, Complex.ofReal_re]
    exact (lt_div_iff₀ hg₃_pos).mpr hνg₃_gt
  let K : Set G := tsupport (h : G → ℂ)
  let L : Set G := tsupport (g₀ : G → ℂ)
  refine mem_cocompact.mpr
    ⟨K * L⁻¹, h.hasCompactSupport.mul g₀.hasCompactSupport.inv, fun x hx ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq, dist_zero_right]
  let k : C₀(G, ℂ) := leftShiftZeroAtInfty x h.toZeroAtInfty
  let a : ℂ := ν k
  by_cases ha0 : a = 0
  · simpa [k, a, ha0] using hε
  · let c₁ : ℂ := ((‖a‖ : ℝ) : ℂ) / (((‖h.toZeroAtInfty‖ : ℝ) : ℂ) * a)
    have hc₁_norm : ‖c₁‖ = ‖h.toZeroAtInfty‖⁻¹ := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hh_pos.le,
        div_mul_cancel_right₀ (norm_ne_zero_iff.mpr ha0)]
    let u : C₀(G, ℂ) := g₀.toZeroAtInfty + c₁ • k
    have hu_norm : ‖u‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun y ↦ ?_
      by_cases hyL : y ∈ L
      · have hxyK : x * y ∉ K := fun hmem ↦
          hx ⟨x * y, hmem, y⁻¹, Set.mem_inv.mpr (by simpa using hyL), mul_inv_cancel_right x y⟩
        have hky : k y = 0 := show h (x * y) = 0 from image_eq_zero_of_notMem_tsupport hxyK
        rw [show u y = g₀.toZeroAtInfty y by simp [u, hky], ← hg₀_norm]
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm g₀.toZeroAtInfty y
      · have hg₀y : g₀.toZeroAtInfty y = 0 := by
          rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply]
          exact image_eq_zero_of_notMem_tsupport hyL
        rw [show u y = c₁ * k y by simp [u, hg₀y], norm_mul, hc₁_norm]
        calc ‖h.toZeroAtInfty‖⁻¹ * ‖k y‖
            ≤ ‖h.toZeroAtInfty‖⁻¹ * ‖k‖ := by
              gcongr; exact ZeroAtInftyContinuousMap.norm_coe_le_norm k y
          _ = 1 := by simp [k, inv_mul_cancel₀ hh_pos.ne']
    have hνu_le : (ν u).re ≤ ‖ν‖ :=
      (Complex.re_le_norm _).trans ((ν.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg ν)
        hu_norm))
    have hνu_re : (ν g₀.toZeroAtInfty).re + ‖a‖ / ‖h.toZeroAtInfty‖ = (ν u).re := by
      have hterm : ν (c₁ • k) = ((‖a‖ / ‖h.toZeroAtInfty‖ : ℝ) : ℂ) := by
        rw [map_smul, smul_eq_mul, Complex.ofReal_div]
        have hhc : ((‖h.toZeroAtInfty‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
        dsimp [c₁, a]; field_simp [hhc, show ν k ≠ 0 from ha0]
      rw [show u = g₀.toZeroAtInfty + c₁ • k from rfl, map_add, Complex.add_re, hterm,
        Complex.ofReal_re]
    have ha_lt : ‖a‖ / ‖h.toZeroAtInfty‖ < δ := by linarith
    have ha_eps : ‖a‖ < ε := calc
      ‖a‖ = (‖a‖ / ‖h.toZeroAtInfty‖) * ‖h.toZeroAtInfty‖ := (div_mul_cancel₀ _ hh_pos.ne').symm
      _ < δ * ‖h.toZeroAtInfty‖ := mul_lt_mul_of_pos_right ha_lt hh_pos
      _ = ε / 2 := by dsimp [δ]; field_simp [hh_pos.ne']
      _ < ε := half_lt_self hε
    simpa [k, a, dist_zero_right] using ha_eps

/-- For any `f ∈ C₀(G, ℂ)` and `ν ∈ StrongDual ℂ C₀(G, ℂ)`, `x ↦ ν (leftShiftZeroAtInfty x f)`
vanishes at infinity. -/
private theorem tendsto_leftShiftZeroAtInfty_cocompact (ν : StrongDual ℂ C₀(G, ℂ))
    (f : C₀(G, ℂ)) :
    Tendsto (fun x : G ↦ ν (leftShiftZeroAtInfty x f)) (cocompact G) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := ε / (2 * (‖ν‖ + 1))
  have hr : 0 < r := by positivity
  obtain ⟨h, hh⟩ := Metric.denseRange_iff.mp
    (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := G) (E := ℂ)) f r hr
  rw [dist_eq_norm] at hh
  have hvan := (Metric.tendsto_nhds.mp
    (tendsto_leftShiftZeroAtInfty_cocompact_of_compactSupport ν h)) (ε / 2) (half_pos hε)
  filter_upwards [hvan] with x hx
  rw [dist_zero_right] at hx ⊢
  have hsub : leftShiftZeroAtInfty x f - leftShiftZeroAtInfty x h.toZeroAtInfty =
      leftShiftZeroAtInfty x (f - h.toZeroAtInfty) := by ext y; rfl
  have hdiff : ‖ν (leftShiftZeroAtInfty x f) - ν (leftShiftZeroAtInfty x h.toZeroAtInfty)‖ <
      ε / 2 := by
    rw [← map_sub, hsub]
    calc ‖ν (leftShiftZeroAtInfty x (f - h.toZeroAtInfty))‖
        ≤ ‖ν‖ * ‖f - h.toZeroAtInfty‖ :=
          (ν.le_opNorm _).trans_eq (by rw [norm_leftShiftZeroAtInfty])
      _ ≤ ‖ν‖ * r := mul_le_mul_of_nonneg_left hh.le (norm_nonneg ν)
      _ < (‖ν‖ + 1) * r := mul_lt_mul_of_pos_right (lt_add_one ‖ν‖) hr
      _ = ε / 2 := by dsimp [r]; field_simp
  calc ‖ν (leftShiftZeroAtInfty x f)‖
      ≤ ‖ν (leftShiftZeroAtInfty x f) - ν (leftShiftZeroAtInfty x h.toZeroAtInfty)‖ +
          ‖ν (leftShiftZeroAtInfty x h.toZeroAtInfty)‖ := norm_le_norm_sub_add _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hx
    _ = ε := add_halves ε

/-- The `C₀(G, ℂ)` function `x ↦ ν (leftShiftZeroAtInfty x f)` induced by a bounded linear
functional `ν : StrongDual ℂ C₀(G, ℂ)` and `f : C₀(G, ℂ)`. -/
def leftShiftConvFn (ν : StrongDual ℂ C₀(G, ℂ)) (f : C₀(G, ℂ)) : C₀(G, ℂ) where
  toFun x := ν (leftShiftZeroAtInfty x f)
  continuous_toFun := ν.continuous.comp (continuous_leftShiftZeroAtInfty f)
  zero_at_infty' := by exact tendsto_leftShiftZeroAtInfty_cocompact ν f

/-- Pointwise evaluation of `leftShiftConvFn ν f`. -/
@[simp]
theorem leftShiftConvFn_apply (ν : StrongDual ℂ C₀(G, ℂ)) (f : C₀(G, ℂ)) (x : G) :
    leftShiftConvFn ν f x = ν (leftShiftZeroAtInfty x f) :=
  rfl

/-- Uniform norm bound for `leftShiftConvFn ν f`. -/
theorem norm_leftShiftConvFn_le (ν : StrongDual ℂ C₀(G, ℂ)) (f : C₀(G, ℂ)) :
    ‖leftShiftConvFn ν f‖ ≤ ‖ν‖ * ‖f‖ :=
  (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦
    (ν.le_opNorm _).trans_eq (by rw [norm_leftShiftZeroAtInfty])

/-- `leftShiftConvFn` is additive in its measure argument. -/
theorem leftShiftConvFn_add_left (ν₁ ν₂ : StrongDual ℂ C₀(G, ℂ)) (f : C₀(G, ℂ)) :
    leftShiftConvFn (ν₁ + ν₂) f = leftShiftConvFn ν₁ f + leftShiftConvFn ν₂ f := by
  ext x; simp

/-- `leftShiftConvFn` is `ℂ`-homogeneous in its measure argument. -/
theorem leftShiftConvFn_smul_left (c : ℂ) (ν : StrongDual ℂ C₀(G, ℂ)) (f : C₀(G, ℂ)) :
    leftShiftConvFn (c • ν) f = c • leftShiftConvFn ν f := by
  ext x; simp

/-- `leftShiftConvFn` is additive in its function argument. -/
theorem leftShiftConvFn_add_right (ν : StrongDual ℂ C₀(G, ℂ)) (f g : C₀(G, ℂ)) :
    leftShiftConvFn ν (f + g) = leftShiftConvFn ν f + leftShiftConvFn ν g := by
  ext x; simp

/-- `leftShiftConvFn` is `ℂ`-homogeneous in its function argument. -/
theorem leftShiftConvFn_smul_right (ν : StrongDual ℂ C₀(G, ℂ)) (c : ℂ) (f : C₀(G, ℂ)) :
    leftShiftConvFn ν (c • f) = c • leftShiftConvFn ν f := by
  ext x; simp

private lemma measureConv_bound_aux (ν₁ ν₂ : StrongDual ℂ C₀(G, ℂ)) (f : C₀(G, ℂ)) :
    ‖ν₁ (leftShiftConvFn ν₂ f)‖ ≤ ‖ν₁‖ * ‖ν₂‖ * ‖f‖ :=
  (ν₁.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (norm_leftShiftConvFn_le ν₂ f)
      (norm_nonneg ν₁)).trans_eq (mul_assoc _ _ _).symm)

/-- Convolution product on `M(G) = StrongDual ℂ C₀(G, ℂ)` defined by
`(measureConv ν₁ ν₂) f = ν₁ (x ↦ ν₂ (y ↦ f (x * y)))`. -/
def measureConv :
    StrongDual ℂ C₀(G, ℂ) →L[ℂ] StrongDual ℂ C₀(G, ℂ) →L[ℂ] StrongDual ℂ C₀(G, ℂ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun ν₁ ν₂ ↦ LinearMap.mkContinuous
        { toFun := fun f ↦ ν₁ (leftShiftConvFn ν₂ f)
          map_add' := fun f g ↦ by rw [leftShiftConvFn_add_right, map_add]
          map_smul' := fun c f ↦ by
            rw [leftShiftConvFn_smul_right, map_smul, RingHom.id_apply] }
        (‖ν₁‖ * ‖ν₂‖) fun f ↦ by exact measureConv_bound_aux ν₁ ν₂ f)
      (fun ν₁ ν₂ ν₃ ↦ by ext f; simp [LinearMap.mkContinuous_apply])
      (fun c ν₁ ν₂ ↦ by ext f; simp [LinearMap.mkContinuous_apply])
      (fun ν₁ ν₂ ν₃ ↦ by
        ext f; simp [LinearMap.mkContinuous_apply, leftShiftConvFn_add_left, map_add])
      (fun c ν₁ ν₂ ↦ by
        ext f; simp [LinearMap.mkContinuous_apply, leftShiftConvFn_smul_left, map_smul]))
    1 fun ν₁ ν₂ ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _
        (mul_nonneg (norm_nonneg ν₁) (norm_nonneg ν₂)) (measureConv_bound_aux ν₁ ν₂)

/-- Pointwise formula for `measureConv ν₁ ν₂` on `C₀(G, ℂ)`. -/
@[simp]
theorem measureConv_apply (ν₁ ν₂ : StrongDual ℂ C₀(G, ℂ)) (f : C₀(G, ℂ)) :
    measureConv ν₁ ν₂ f = ν₁ (leftShiftConvFn ν₂ f) :=
  rfl

/-- Submultiplicativity of `measureConv` in the dual operator norm. -/
theorem norm_measureConv_apply_le (ν₁ ν₂ : StrongDual ℂ C₀(G, ℂ)) :
    ‖measureConv ν₁ ν₂‖ ≤ ‖ν₁‖ * ‖ν₂‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (norm_nonneg ν₁) (norm_nonneg ν₂)) (measureConv_bound_aux ν₁ ν₂)

/-- Convolution on `StrongDual ℂ C₀(G, ℂ)` is associative. -/
theorem measureConv_assoc (ν₁ ν₂ ν₃ : StrongDual ℂ C₀(G, ℂ)) :
    measureConv (measureConv ν₁ ν₂) ν₃ = measureConv ν₁ (measureConv ν₂ ν₃) := by
  ext f; simp only [measureConv_apply]; congr 1
  ext x; simp only [leftShiftConvFn_apply, measureConv_apply]; congr 1
  ext y; simp only [leftShiftZeroAtInfty_apply, leftShiftConvFn_apply, leftShiftZeroAtInfty_mul]

end VanishAtInfty

end MeasureConvolution

/-! ### 3. Isometric Algebra Embedding `Lp ℂ 1 μ →ₗᵢ[ℂ] StrongDual ℂ C₀(G, ℂ)` -/

section MeasureEmbedding

section Helper

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

private lemma integrable_zeroAtInfty_mul_lp {μ : Measure G} (f : C₀(G, ℂ)) (φ : Lp ℂ 1 μ) :
    Integrable (fun x ↦ f x * φ x) μ :=
  (L1.integrable_coeFn φ).bdd_mul f.continuous.aestronglyMeasurable
    (.of_forall (ZeroAtInftyContinuousMap.norm_coe_le_norm f))

private lemma toMeasureDual_bound_aux {μ : Measure G} (φ : Lp ℂ 1 μ) (f : C₀(G, ℂ)) :
    ‖∫ x, f x * φ x ∂μ‖ ≤ ‖φ‖ * ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ x, ‖f x * φ x‖ ∂μ ≤ ∫ x, ‖f‖ * ‖φ x‖ ∂μ :=
    integral_mono (integrable_zeroAtInfty_mul_lp f φ).norm
      ((L1.integrable_coeFn φ).norm.const_mul ‖f‖) fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm f x)
          (norm_nonneg _)
  exact hle.trans_eq (by rw [integral_const_mul, ← L1.norm_eq_integral_norm, mul_comm])

end Helper

section IsometryHelper

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- Smooth phase regularization shows `‖u‖ ≤ ‖f ↦ ∫ x, f x * u x ∂μ‖` on compactly supported
continuous `L¹` functions. -/
private lemma norm_toL1_le_norm_toMeasureDualFun {h : G → ℂ} (hhc : Continuous h)
    (hhs : HasCompactSupport h) (Φ : StrongDual ℂ C₀(G, ℂ))
    (hΦ : ∀ f : C₀(G, ℂ),
      Φ f = ∫ x, f x * (hhc.integrable_of_hasCompactSupport (μ := μ) hhs).toL1 h x ∂μ) :
    ‖(hhc.integrable_of_hasCompactSupport (μ := μ) hhs).toL1 h‖ ≤ ‖Φ‖ := by
  let hhi := hhc.integrable_of_hasCompactSupport (μ := μ) hhs
  let u : Lp ℂ 1 μ := hhi.toL1 h
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K : Set G := tsupport h
  have hKmeas : MeasurableSet K := isClosed_closure.measurableSet
  have hKfin : μ K ≠ ⊤ := hhs.measure_lt_top.ne
  let δ : ℝ := ε / (μ.real K + 1)
  have hδ : 0 < δ := by positivity
  let g : G → ℂ := fun x ↦ star (h x) / (((‖h x‖ + δ : ℝ) : ℂ))
  have hg_cont : Continuous g :=
    (continuous_star.comp hhc).div
      (Complex.continuous_ofReal.comp (hhc.norm.add continuous_const)) fun x ↦
        Complex.ofReal_ne_zero.mpr (by positivity)
  have hg_supp : HasCompactSupport g := hhs.mono fun x hx h0 ↦ by
    simp only [Function.mem_support, g, div_ne_zero_iff] at hx; exact hx.1 (by simp [h0])
  let g₀ : C₀(G, ℂ) := CompactlySupportedContinuousMap.toZeroAtInfty ⟨⟨g, hg_cont⟩, hg_supp⟩
  have hg₀_norm : ‖g₀‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ by
    change ‖g x‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_star]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hδ.le) (by positivity)
  have hr_cont : Continuous fun x ↦ ‖h x‖ ^ 2 / (‖h x‖ + δ) :=
    (hhc.norm.pow 2).div (hhc.norm.add continuous_const) fun x ↦ by positivity
  have hi_real : Integrable (fun x ↦ ‖h x‖ ^ 2 / (‖h x‖ + δ)) μ := by
    refine hhi.norm.mono' hr_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖h x‖ ^ 2 / (‖h x‖ + δ) = ‖h x‖ * (‖h x‖ / (‖h x‖ + δ)) := by ring
      _ ≤ ‖h x‖ := mul_le_of_le_one_right (norm_nonneg _)
          (div_le_one_of_le₀ (le_add_of_nonneg_right hδ.le) (by positivity))
  have hpair : Φ g₀ = ((∫ x, ‖h x‖ ^ 2 / (‖h x‖ + δ) ∂μ : ℝ) : ℂ) := by
    rw [hΦ g₀]
    have hcongr : ∫ x, g₀ x * u x ∂μ = ∫ x, Complex.ofRealCLM (‖h x‖ ^ 2 / (‖h x‖ + δ)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hhi.coeFn_toL1] with x hx
      rw [hx]; change g x * h x = Complex.ofRealCLM (‖h x‖ ^ 2 / (‖h x‖ + δ))
      dsimp [g]; rw [div_mul_eq_mul_div, Complex.conj_mul']; push_cast; rfl
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm hi_real, Complex.ofRealCLM_apply]
  have hnorm_pair : ∫ x, ‖h x‖ ^ 2 / (‖h x‖ + δ) ∂μ ≤ ‖Φ‖ := by
    have hnonneg : 0 ≤ ∫ x, ‖h x‖ ^ 2 / (‖h x‖ + δ) ∂μ := integral_nonneg fun _ ↦ by positivity
    calc ∫ x, ‖h x‖ ^ 2 / (‖h x‖ + δ) ∂μ
        = ‖((∫ x, ‖h x‖ ^ 2 / (‖h x‖ + δ) ∂μ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ = ‖Φ g₀‖ := by rw [hpair]
      _ ≤ ‖Φ‖ * ‖g₀‖ := Φ.le_opNorm g₀
      _ ≤ ‖Φ‖ := mul_le_of_le_one_right (norm_nonneg _) hg₀_norm
  have hint_diff : ∫ x, ‖h x‖ ∂μ - ∫ x, ‖h x‖ ^ 2 / (‖h x‖ + δ) ∂μ ≤
      ∫ x, K.indicator (fun _ ↦ δ) x ∂μ := by
    rw [← integral_sub hhi.norm hi_real]
    refine integral_mono (hhi.norm.sub hi_real)
      ((integrable_indicator_iff hKmeas).mpr (integrableOn_const hKfin)) fun x ↦ ?_
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      have hid : ‖h x‖ - ‖h x‖ ^ 2 / (‖h x‖ + δ) = δ * (‖h x‖ / (‖h x‖ + δ)) := by
        have hpos : 0 < ‖h x‖ + δ := by positivity
        field_simp [hpos.ne']; ring
      rw [hid]
      exact mul_le_of_le_one_right hδ.le
        (div_le_one_of_le₀ (le_add_of_nonneg_right hδ.le) (by positivity))
    · simp [Set.indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK]
  have hind_val : ∫ x, K.indicator (fun _ ↦ δ) x ∂μ ≤ ε := by
    rw [integral_indicator hKmeas, setIntegral_const, smul_eq_mul]
    calc μ.real K * δ = ε * (μ.real K / (μ.real K + 1)) := by dsimp [δ]; ring
      _ ≤ ε := mul_le_of_le_one_right hε.le
          (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity))
  have hu_norm : ‖u‖ = ∫ x, ‖h x‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_; filter_upwards [hhi.coeFn_toL1] with x hx; rw [hx]
  linarith

end IsometryHelper

section MeasureDual

section DualHelper

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

private lemma toMeasureDual_map_smul {μ : Measure G} (c : ℂ) (φ : Lp ℂ 1 μ) (f : C₀(G, ℂ)) :
    ∫ x, f x * (c • φ) x ∂μ = c * ∫ x, f x * φ x ∂μ := by
  have hcongr : ∫ x, f x * (c • φ) x ∂μ = ∫ x, c * (f x * φ x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c φ] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [hcongr, integral_const_mul]

private lemma toMeasureDual_map_add [OpensMeasurableSpace G] {μ : Measure G}
    (φ ψ : Lp ℂ 1 μ) (f : C₀(G, ℂ)) :
    ∫ x, f x * (φ + ψ) x ∂μ = ∫ x, f x * φ x ∂μ + ∫ x, f x * ψ x ∂μ := by
  have hcongr : ∫ x, f x * (φ + ψ) x ∂μ = ∫ x, (f x * φ x + f x * ψ x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add φ ψ] with x hx
    rw [hx, Pi.add_apply, mul_add]
  rw [hcongr]
  exact integral_add (integrable_zeroAtInfty_mul_lp f φ) (integrable_zeroAtInfty_mul_lp f ψ)

end DualHelper

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- Canonical isometric linear embedding of `L¹(G)` into `M(G) = StrongDual ℂ C₀(G, ℂ)`,
sending `φ` to `f ↦ ∫ x, f x * φ x ∂μ`. -/
def toMeasureDual : Lp ℂ 1 μ →ₗᵢ[ℂ] StrongDual ℂ C₀(G, ℂ) where
  toLinearMap :=
    { toFun := fun φ ↦ LinearMap.mkContinuous
        { toFun := fun f ↦ ∫ x, f x * φ x ∂μ
          map_add' := fun f g ↦ by
            simp_rw [add_apply, add_mul]
            exact integral_add (integrable_zeroAtInfty_mul_lp f φ)
              (integrable_zeroAtInfty_mul_lp g φ)
          map_smul' := fun c f ↦ by
            simp_rw [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply] }
        ‖φ‖ fun f ↦ by exact toMeasureDual_bound_aux φ f
      map_add' := fun φ ψ ↦ by ext f; exact toMeasureDual_map_add φ ψ f
      map_smul' := fun c φ ↦ by ext f; exact toMeasureDual_map_smul c φ f }
  norm_map' φ := by
    refine le_antisymm
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) (toMeasureDual_bound_aux φ)) ?_
    let L : Lp ℂ 1 μ →L[ℂ] StrongDual ℂ C₀(G, ℂ) := LinearMap.mkContinuous
      { toFun := fun u ↦ LinearMap.mkContinuous
          { toFun := fun f ↦ ∫ x, f x * u x ∂μ
            map_add' := fun f g ↦ by
              simp_rw [add_apply, add_mul]
              exact integral_add (integrable_zeroAtInfty_mul_lp f u)
                (integrable_zeroAtInfty_mul_lp g u)
            map_smul' := fun c f ↦ by
              simp_rw [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply] }
          ‖u‖ (toMeasureDual_bound_aux u)
        map_add' := fun u v ↦ by ext f; exact toMeasureDual_map_add u v f
        map_smul' := fun c u ↦ by ext f; exact toMeasureDual_map_smul c u f }
      1 fun u ↦ by
        rw [one_mul]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg u) (toMeasureDual_bound_aux u)
    let S : Set (Lp ℂ 1 μ) := {u : Lp ℂ 1 μ | ‖u‖ ≤ ‖L u‖}
    have hS_closed : IsClosed S := isClosed_le continuous_norm L.continuous.norm
    have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) ENNReal.one_ne_top
    have hsub :
        {u : Lp ℂ 1 μ | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ u =ᵐ[μ] f} ⊆ S := by
      rintro u ⟨f, hfc, hfs, hu⟩
      obtain rfl : u = (hfc.integrable_of_hasCompactSupport (μ := μ) hfs).toL1 f :=
        Lp.ext (hu.trans (hfc.integrable_of_hasCompactSupport (μ := μ) hfs).coeFn_toL1.symm)
      exact norm_toL1_le_norm_toMeasureDualFun μ hfc hfs (L _) fun g ↦ rfl
    exact hS_closed.closure_subset ((hD.mono hsub) φ)

variable {μ}

/-- Evaluation of `toMeasureDual μ φ` on `f ∈ C₀(G, ℂ)` is `∫ x, f x * φ x ∂μ`. -/
@[simp]
theorem toMeasureDual_apply (φ : Lp ℂ 1 μ) (f : C₀(G, ℂ)) :
    toMeasureDual μ φ f = ∫ x, f x * φ x ∂μ :=
  rfl

/-- `toMeasureDual μ` is injective. -/
theorem toMeasureDual_injective : Function.Injective (toMeasureDual μ) :=
  (toMeasureDual μ).injective

/-- Compactly supported case of `toMeasureDual_convolutionL`. -/
private theorem toMeasureDual_convolutionL_toL1 {h g : G → ℂ} (hhc : Continuous h)
    (hhs : HasCompactSupport h) (hgc : Continuous g) (hgs : HasCompactSupport g) :
    toMeasureDual μ (Lp.convolutionL μ 1 ENNReal.one_ne_top
        ((hhc.integrable_of_hasCompactSupport hhs).toL1 h)
        ((hgc.integrable_of_hasCompactSupport hgs).toL1 g)) =
      measureConv (toMeasureDual μ ((hhc.integrable_of_hasCompactSupport hhs).toL1 h))
        (toMeasureDual μ ((hgc.integrable_of_hasCompactSupport hgs).toL1 g)) := by
  ext f
  have hhi := hhc.integrable_of_hasCompactSupport (μ := μ) hhs
  have hgi := hgc.integrable_of_hasCompactSupport (μ := μ) hgs
  let F : G → G → ℂ := fun z x ↦ f z * (h x * g (x⁻¹ * z))
  have hFc : Continuous (uncurry F) := (f.continuous.comp continuous_fst).mul
    ((hhc.comp continuous_snd).mul (hgc.comp (continuous_snd.inv.mul continuous_fst)))
  have hFs : HasCompactSupport (uncurry F) :=
    hasCompactSupport_uncurry_of_inv_mul_mem hhs hgs fun z x hzx ↦
      ⟨subset_tsupport _ fun h0 ↦ hzx (by simp [F, h0]),
       subset_tsupport _ fun h0 ↦ hzx (by simp [F, h0])⟩
  have hLHS :
      toMeasureDual μ (Lp.convolutionL μ 1 ENNReal.one_ne_top (hhi.toL1 h) (hgi.toL1 g)) f =
        ∫ z, ∫ x, F z x ∂μ ∂μ := by
    rw [toMeasureDual_apply]
    have hcongr :
        ∫ z, f z * (Lp.convolutionL μ 1 ENNReal.one_ne_top (hhi.toL1 h) (hgi.toL1 g)) z ∂μ =
          ∫ z, f z * (∫ x, h x * g (x⁻¹ * z) ∂μ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.convolutionL_toL1_ae_eq (μ := μ) hhc hhs hgc hgs] with z hz
      rw [hz]; simp_rw [smul_eq_mul]
    rw [hcongr]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [F]; rw [integral_const_mul]
  have hswap : ∫ z, ∫ x, F z x ∂μ ∂μ = ∫ x, ∫ z, F z x ∂μ ∂μ :=
    integral_integral_swap_of_hasCompactSupport hFc hFs
  have hinner (x : G) : ∫ z, F z x ∂μ = h x * ∫ y, f (x * y) * g y ∂μ := by
    rw [← integral_mul_left_eq_self (fun z ↦ F z x) x]
    have heq : (fun y ↦ F (x * y) x) = fun y ↦ h x * (f (x * y) * g y) := by
      ext y; simp only [F, inv_mul_cancel_left]; ring
    rw [heq, integral_const_mul]
  have hRHS : measureConv (toMeasureDual μ (hhi.toL1 h)) (toMeasureDual μ (hgi.toL1 g)) f =
      ∫ x, h x * ∫ y, f (x * y) * g y ∂μ ∂μ := by
    rw [measureConv_apply, toMeasureDual_apply]
    have h1 : ∫ x, leftShiftConvFn (toMeasureDual μ (hgi.toL1 g)) f x * (hhi.toL1 h) x ∂μ =
        ∫ x, (∫ y, f (x * y) * g y ∂μ) * h x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hhi.coeFn_toL1] with x hx
      rw [hx, leftShiftConvFn_apply, toMeasureDual_apply]
      have h2 :
          ∫ y, leftShiftZeroAtInfty x f y * (hgi.toL1 g) y ∂μ = ∫ y, f (x * y) * g y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hgi.coeFn_toL1] with y hy; rw [hy, leftShiftZeroAtInfty_apply]
      rw [h2]
    rw [h1]; exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  rw [hLHS, hswap, hRHS]; exact integral_congr_ae (.of_forall hinner)

/-- `toMeasureDual` preserves convolution:
`toMeasureDual μ (φ ⋆ ψ) = measureConv (toMeasureDual μ φ) (toMeasureDual μ ψ)`. -/
theorem toMeasureDual_convolutionL (φ ψ : Lp ℂ 1 μ) :
    toMeasureDual μ (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
      measureConv (toMeasureDual μ φ) (toMeasureDual μ ψ) := by
  have hL : Continuous (toMeasureDual μ) := (toMeasureDual μ).continuous
  have hconv : Continuous fun p : Lp ℂ 1 μ × Lp ℂ 1 μ ↦
      Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top p.1 p.2 :=
    (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).continuous₂
  have hc₁ : Continuous fun p : Lp ℂ 1 μ × Lp ℂ 1 μ ↦
      toMeasureDual μ (Lp.convolutionL μ 1 ENNReal.one_ne_top p.1 p.2) := hL.comp hconv
  have hc₂ : Continuous fun p : Lp ℂ 1 μ × Lp ℂ 1 μ ↦
      measureConv (toMeasureDual μ p.1) (toMeasureDual μ p.2) :=
    measureConv.continuous₂.comp ((hL.comp continuous_fst).prodMk (hL.comp continuous_snd))
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) ENNReal.one_ne_top
  refine congrFun (Continuous.ext_on (hD.prod hD) hc₁ hc₂ ?_) (φ, ψ)
  rintro ⟨u, v⟩ ⟨⟨h, hhc, hhs, hu⟩, ⟨g, hgc, hgs, hv⟩⟩
  obtain rfl : u = (hhc.integrable_of_hasCompactSupport hhs).toL1 h :=
    Lp.ext (hu.trans (hhc.integrable_of_hasCompactSupport (μ := μ) hhs).coeFn_toL1.symm)
  obtain rfl : v = (hgc.integrable_of_hasCompactSupport hgs).toL1 g :=
    Lp.ext (hv.trans (hgc.integrable_of_hasCompactSupport (μ := μ) hgs).coeFn_toL1.symm)
  exact toMeasureDual_convolutionL_toL1 hhc hhs hgc hgs

end MeasureDual

end MeasureEmbedding

/-! ### 4. Weak* Continuity and Approximate Identity Limit in `WeakDual ℂ C₀(G, ℂ)` -/

section WeakStar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- Right convolution by a fixed `L¹` function is weak*-to-weak* continuous on `M(G)`. -/
theorem continuous_measureConv_left_weakDual (ψ : Lp ℂ 1 μ) :
    Continuous (fun ν : WeakDual ℂ C₀(G, ℂ) ↦
      StrongDual.toWeakDual (measureConv ν.toStrongDual (toMeasureDual μ ψ))) := by
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  simpa only [StrongDual.toWeakDual_apply, measureConv_apply, WeakDual.toStrongDual_apply] using
    WeakDual.eval_continuous (𝕜 := ℂ) (E := C₀(G, ℂ)) (leftShiftConvFn (toMeasureDual μ ψ) f)

/-- Along the approximate identity `(approxIdLp μ U)`, `leftShiftConvFn` converges in the
uniform norm on `C₀(G, ℂ)`. -/
private theorem tendsto_leftShiftConvFn_approxIdLp (f : C₀(G, ℂ)) :
    Tendsto (fun U ↦ leftShiftConvFn (toMeasureDual μ (approxIdLp μ U)) f) atBot (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, hWf⟩ := rightUniformContinuous_zeroAtInfty f (half_pos hε)
  obtain ⟨V, -, hV⟩ := OpenNhdsOf.basis_nhds.mem_iff.mp hW
  filter_upwards [eventually_le_atBot V] with U hUV
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun x ↦ ?_)
    (half_lt_self hε)
  have hk0 : Integrable (fun y ↦ μ.approximateIdentity U y) μ :=
    (μ.approximateIdentity U).continuous.integrable_of_hasCompactSupport
      (μ.approximateIdentity U).hasCompactSupport
  have h1 : (leftShiftConvFn (toMeasureDual μ (approxIdLp μ U)) f) x =
      ∫ y, f (x * y) * (μ.approximateIdentity U y : ℂ) ∂μ := by
    rw [leftShiftConvFn_apply, toMeasureDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_approxIdLp U] with y hy; rw [hy, leftShiftZeroAtInfty_apply]
  have h2 : f x = ∫ y, f x * (μ.approximateIdentity U y : ℂ) ∂μ := by
    have hint : ∫ y, (μ.approximateIdentity U y : ℂ) ∂μ = 1 := by
      simp_rw [← Complex.ofRealCLM_apply]
      rw [Complex.ofRealCLM.integral_comp_comm hk0, μ.integral_approximateIdentity U,
        Complex.ofRealCLM_apply, Complex.ofReal_one]
    rw [integral_const_mul, hint, mul_one]
  have hksupp : HasCompactSupport (fun y ↦ (μ.approximateIdentity U y : ℂ)) :=
    (μ.approximateIdentity U).hasCompactSupport.comp_left Complex.ofReal_zero
  have hkcont : Continuous (fun y ↦ (μ.approximateIdentity U y : ℂ)) :=
    Complex.continuous_ofReal.comp (μ.approximateIdentity U).continuous
  have hi1 : Integrable (fun y ↦ f (x * y) * (μ.approximateIdentity U y : ℂ)) μ :=
    ((f.continuous.comp (continuous_const.mul continuous_id)).mul
      hkcont).integrable_of_hasCompactSupport hksupp.mul_left
  have hi2 : Integrable (fun y ↦ f x * (μ.approximateIdentity U y : ℂ)) μ :=
    (hkcont.const_mul (f x)).integrable_of_hasCompactSupport hksupp.mul_left
  change ‖(leftShiftConvFn (toMeasureDual μ (approxIdLp μ U)) f) x - f x‖ ≤ ε / 2
  rw [h1, h2, ← integral_sub hi1 hi2]
  have hsub :
      (fun y ↦ f (x * y) * (μ.approximateIdentity U y : ℂ) -
          f x * (μ.approximateIdentity U y : ℂ)) =
        fun y ↦ (f (x * y) - f x) * (μ.approximateIdentity U y : ℂ) := by ext y; ring
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ y, ‖(f (x * y) - f x) * (μ.approximateIdentity U y : ℂ)‖ ≤
      (ε / 2) * μ.approximateIdentity U y := fun y ↦ by
    have hnonneg : 0 ≤ μ.approximateIdentity U y :=
      CompactlySupportedContinuousMap.le_def.mp (μ.approximateIdentity_nonneg U) y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    by_cases hyW : y ∈ W
    · exact mul_le_mul_of_nonneg_right (hWf x y hyW) hnonneg
    · have hy0 : μ.approximateIdentity U y = 0 := image_eq_zero_of_notMem_tsupport fun hyU ↦
        hyW (hV (hUV (μ.tsupport_approximateIdentity_subset U hyU)))
      simp [hy0]
  calc ∫ y, ‖(f (x * y) - f x) * (μ.approximateIdentity U y : ℂ)‖ ∂μ
      ≤ ∫ y, (ε / 2) * μ.approximateIdentity U y ∂μ :=
        integral_mono ((hi1.sub hi2).congr (.of_forall fun y ↦ by
          simp only [Pi.sub_apply]; ring)).norm (hk0.const_mul (ε / 2)) hpt
    _ = ε / 2 := by rw [integral_const_mul, μ.integral_approximateIdentity U, mul_one]

/-- In `WeakDual ℂ C₀(G, ℂ)`, `ν * approxIdLp μ U → ν` along `atBot`. -/
theorem tendsto_measureConv_approxIdLp_weakDual (ν : StrongDual ℂ C₀(G, ℂ)) :
    Tendsto (fun U ↦ StrongDual.toWeakDual (measureConv ν (toMeasureDual μ (approxIdLp μ U))))
      atBot (𝓝 (StrongDual.toWeakDual ν)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro f
  change Tendsto (fun U ↦ ν (leftShiftConvFn (toMeasureDual μ (approxIdLp μ U)) f))
    atBot (𝓝 (ν f))
  exact (ν.continuous.tendsto f).comp (tendsto_leftShiftConvFn_approxIdLp (μ := μ) f)

end WeakStar

end Papers.arxiv_2410_02553
