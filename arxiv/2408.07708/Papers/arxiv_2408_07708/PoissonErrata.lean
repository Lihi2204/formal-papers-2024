module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A Zalik, "On the Hartree-Fock
   Eigenvalue Problem", arXiv:2408.07708, https://arxiv.org/abs/2408.07708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07708.Defs
public import Papers.arxiv_2408_07708.Errata
public import Papers.arxiv_2408_07708.LaplacianConvolution
public import PaperLib.Analysis.HarmonicAnalysis.PoissonApproximateIdentity
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.HarmonicAnalysis.ConvolutionVanishing
import Papers.arxiv_2408_07708.OrbitalRegularity
import TauCeti.Analysis.Convolution.Young

/-!
# Poisson-Kernel and Spectral Ratio Discrepancies

This module completes the Section 4–5 source discrepancy formalizations for
`f.tex` (`arXiv:2408.07708`), complementing
`Papers.«arxiv-2408.07708».Errata`:

1. Non-vacuity witness `gaussianOrbitals2_thm5_nonvacuous` for Theorem 5.
2. `Theorem 4(a)` (`f.tex:443-446`): the nonnegative `L²`-norm ratio `\eqref{eq11}` equals
   `|2 ε_a| ≠ ε_a` for `ε_a ≠ 0` and has zero denominator for `w = 0`.
3. `Theorem 5(a)` (`f.tex:515`): the Poisson extension is generally not harmonic on the closed
   upper half-space `ℝ³ × [0, ∞)` (failing even for compactly supported continuous `C₀` data).
4. `Theorem 5(f)` (`f.tex:522`): boundary-to-interior `C₀` decay fails in dimension `d = 0`.
5. `Theorem 6(a)` (`f.tex:542`): missing factor `2` on `ε_a (ψ_a ⋆ P_t)`.

## Source correspondence

* `f.tex` (`arXiv:2408.07708`): lines `443-446`, `515`, `522`,
  `542`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Convolution ENNReal SchwartzMap

namespace Papers.arxiv_2408_07708

section GeneralHelpers

private lemma finrank_euclid3' : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin

private lemma opNorm_mul_le_one :
    ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ₑ ≤ 1 := by
  rw [← eNorm_one (G := ℝ)]
  refine eNorm_le_iff_norm_le.mpr
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_)
  rw [norm_one, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ by
    rw [ContinuousLinearMap.mul_apply', norm_mul]

end GeneralHelpers

section PoissonNonVacuity

/-- Non-degenerate Poisson-extension witness: the real part of `gaussianOrbital0` is nonzero,
continuous, in `L¹ ∩ L² ∩ L^∞`, vanishes at infinity, and its Poisson extension is continuous and
vanishes at infinity on the closed upper half-space and harmonic on the open upper half-space. -/
theorem gaussianOrbitals2_thm5_nonvacuous :
    let g₀ : Euclid3 → ℝ := fun x ↦ (gaussianOrbital0 x).re
    Continuous g₀ ∧
      MemLp g₀ 1 volume ∧ MemLp g₀ 2 volume ∧ MemLp g₀ ∞ volume ∧
      Tendsto g₀ (cocompact Euclid3) (𝓝 0) ∧
      g₀ 0 ≠ 0 ∧
      ContinuousOn (poissonExtensionClosed g₀) (closedUpperHalfSpaceSet Euclid3) ∧
      Tendsto (poissonExtensionClosed g₀)
        (cocompact (WithLp 2 (Euclid3 × ℝ)) ⊓ 𝓟 (closedUpperHalfSpaceSet Euclid3)) (𝓝 0) ∧
      IsHarmonicOnUpperHalfSpace (poissonExtension g₀) := by
  intro g₀
  have hg_cont : Continuous g₀ := by
    have h : Continuous gaussianOrbital0 := by
      rw [gaussianOrbital0_def]
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_neg.comp (continuous_norm.pow 2))))
    exact Complex.continuous_re.comp h
  have hg_mem : ∀ p : ℝ≥0∞, MemLp g₀ p volume := fun p ↦
    Complex.reCLM.comp_memLp' (gaussianOrbital0_memLp p)
  have hg_c0 : Tendsto g₀ (cocompact Euclid3) (𝓝 0) := by
    have hnorm : Tendsto (fun x : Euclid3 ↦ -‖x‖ ^ 2) (cocompact Euclid3) atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).comp
        tendsto_norm_cocompact_atTop
    have hlim : Tendsto (fun x : Euclid3 ↦ (2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-‖x‖ ^ 2))
        (cocompact Euclid3) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hnorm)
    exact hlim.congr fun x ↦ by dsimp only [g₀]; rw [gaussianOrbital0_apply, Complex.ofReal_re]
  have hg_zero : g₀ 0 ≠ 0 := by
    simp only [g₀, gaussianOrbital0_apply, norm_zero, ne_eq, zero_pow two_ne_zero, neg_zero,
      Real.exp_zero, mul_one, Complex.ofReal_re]
    exact (Real.rpow_pos_of_pos (div_pos two_pos Real.pi_pos) _).ne'
  refine ⟨hg_cont, hg_mem 1, hg_mem 2, hg_mem ∞, hg_c0, hg_zero,
    continuousOn_poissonExtensionClosed hg_cont (hg_mem ∞),
    tendsto_cocompact_poissonExtensionClosed hg_cont hg_c0,
    isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hg_cont.aestronglyMeasurable
      (integrable_tail_of_memLp le_top (hg_mem ∞))⟩

end PoissonNonVacuity

section Erratum6_Theorem4aRatio

/-- Literal `L²`-norm ratio of convolved residual to `ψ a ⋆ℂ w`. -/
def paperThm4aRatio {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (w : Euclid3 → ℂ) (a : Fin n) : ℝ :=
  (eLpNorm (fun x : Euclid3 ↦
    ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
      2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
      (ψ a ⋆ℂ coordLaplacian w) x) 2 volume).toReal /
    (eLpNorm (ψ a ⋆ℂ w) 2 volume).toReal

theorem paperThm4aRatio_def {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (w : Euclid3 → ℂ) :
    paperThm4aRatio Z ξ ψ w = fun a : Fin n ↦
      (eLpNorm (fun x : Euclid3 ↦
        ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
          2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
          (ψ a ⋆ℂ coordLaplacian w) x) 2 volume).toReal /
        (eLpNorm (ψ a ⋆ℂ w) 2 volume).toReal := (rfl)

@[simp]
theorem paperThm4aRatio_apply {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (w : Euclid3 → ℂ) (a : Fin n) :
    paperThm4aRatio Z ξ ψ w a =
      (eLpNorm (fun x : Euclid3 ↦
        ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
          2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
          (ψ a ⋆ℂ coordLaplacian w) x) 2 volume).toReal /
        (eLpNorm (ψ a ⋆ℂ w) 2 volume).toReal := (rfl)

/-- The ratio `paperThm4aRatio` is always nonnegative and hence cannot equal any negative
eigenvalue. -/
theorem paperThm4aRatio_nonneg {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (w : Euclid3 → ℂ) (a : Fin n) :
    0 ≤ paperThm4aRatio Z ξ ψ w a := by
  rw [paperThm4aRatio_apply]; exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- If `ε < 0`, `paperThm4aRatio` cannot equal `ε`. -/
theorem paperThm4aRatio_ne_of_neg {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (w : Euclid3 → ℂ) (a : Fin n) {ε : ℝ} (hε : ε < 0) :
    paperThm4aRatio Z ξ ψ w a ≠ ε :=
  (lt_of_lt_of_le hε (paperThm4aRatio_nonneg Z ξ ψ w a)).ne'

/-- When `w = 0`, the denominator of `paperThm4aRatio` vanishes; conversely, for
`w = gaussianOrbital0` with `gaussianOrbital0`, the denominator is strictly positive (`> 0`). -/
theorem paperThm4aRatio_denom_zero_and_pos :
    (∀ ψ : Euclid3 → ℂ, (eLpNorm (ψ ⋆ℂ (0 : Euclid3 → ℂ)) 2 volume).toReal = 0) ∧
      0 < (eLpNorm (gaussianOrbital0 ⋆ℂ gaussianOrbital0) 2 volume).toReal := by
  refine ⟨fun ψ ↦ by simp [MeasureTheory.convolution_zero], ?_⟩
  have hmem0_1 : MemLp gaussianOrbital0 1 volume := gaussianOrbital0_memLp 1
  have hmem0_2 : MemLp gaussianOrbital0 2 volume := gaussianOrbital0_memLp 2
  have hcont : Continuous (gaussianOrbital0 ⋆ℂ gaussianOrbital0) :=
    (MeasureTheory.uniformContinuous_convolution_of_memLp (ContinuousLinearMap.mul ℝ ℂ)
      hmem0_2 hmem0_2).continuous
  have hlt : eLpNorm (gaussianOrbital0 ⋆ℂ gaussianOrbital0) 2 volume < ⊤ := by
    have hle := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℂ)
      hmem0_1.aestronglyMeasurable hmem0_2.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    calc eLpNorm (gaussianOrbital0 ⋆ℂ gaussianOrbital0) 2 volume
        ≤ ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ₑ *
            eLpNorm gaussianOrbital0 1 volume * eLpNorm gaussianOrbital0 2 volume := hle
      _ ≤ 1 * eLpNorm gaussianOrbital0 1 volume * eLpNorm gaussianOrbital0 2 volume := by
          have := opNorm_mul_le_one; gcongr
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.one_lt_top
          hmem0_1.eLpNorm_lt_top) hmem0_2.eLpNorm_lt_top
  have hval0 : (gaussianOrbital0 ⋆ℂ gaussianOrbital0) 0 = 1 := by
    have heq : (gaussianOrbital0 ⋆ℂ gaussianOrbital0) 0 =
        ∫ y : Euclid3, star (gaussianOrbital0 y) * gaussianOrbital0 y := by
      simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', zero_sub]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [gaussianOrbital0_apply, Complex.star_def, Complex.conj_ofReal, norm_neg]
    rw [heq, integral_star_self_sq hmem0_2, integral_gaussianOrbital0_sq, Complex.ofReal_one]
  have hne0 : eLpNorm (gaussianOrbital0 ⋆ℂ gaussianOrbital0) 2 volume ≠ 0 := by
    intro hzero
    have hae : (gaussianOrbital0 ⋆ℂ gaussianOrbital0) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff two_ne_zero).1 hzero
    have hpos_m :
        0 < volume {x : Euclid3 | 0 < ‖(gaussianOrbital0 ⋆ℂ gaussianOrbital0) x‖} :=
      (isOpen_lt continuous_const hcont.norm).measure_pos volume ⟨0, by simp [hval0]⟩
    rw [Filter.EventuallyEq, ae_iff] at hae
    exact hpos_m.ne' (measure_mono_null (fun x hx ↦ by simpa using hx) hae)
  exact ENNReal.toReal_pos hne0 hlt.ne

/-- Under all regularity and Hartree–Fock assumptions with
`(eLpNorm (ψ a ⋆ℂ w) 2 volume).toReal ≠ 0`, `paperThm4aRatio` evaluates to `|2 * ε a|`, which
differs from `ε a` whenever `ε a ≠ 0`. -/
theorem paperThm4aRatio_eq_abs_two_mul_of_thm3 {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (hψ_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a) x)
    (hψ2_top : ∀ a : Fin n, ∀ j : Fin 3, MemLp (partialDeriv2 j (ψ a)) ∞ volume)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hconv_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a ⋆ℂ w) x)
    (heq7 : ∀ a : Fin n, ∀ x ∉ G, coordLaplacian (ψ a ⋆ℂ w) x = (ψ a ⋆ℂ coordLaplacian w) x)
    (a : Fin n) (hden : (eLpNorm (ψ a ⋆ℂ w) 2 volume).toReal ≠ 0) :
    paperThm4aRatio Z ξ ψ w a = |2 * ε a| ∧ (ε a ≠ 0 → paperThm4aRatio Z ξ ψ w a ≠ ε a) := by
  have h3 := thm3 hψ hhf hG hψ_diff hψ2_top hw1 hw2 hw2_2 hconv_diff heq7
  have heq_fun : (fun x : Euclid3 ↦
      ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
        2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
        (ψ a ⋆ℂ coordLaplacian w) x) = (2 * (ε a : ℂ)) • (ψ a ⋆ℂ w) := by
    ext x; exact (h3.1 a x).symm
  have hratio : paperThm4aRatio Z ξ ψ w a = |2 * ε a| := by
    rw [paperThm4aRatio_apply, heq_fun, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), mul_div_cancel_right₀ _ hden,
      show (2 : ℂ) * (ε a : ℂ) = ((2 * ε a : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
  refine ⟨hratio, fun hε0 ↦ ?_⟩
  rw [hratio]
  rcases lt_or_gt_of_ne hε0 with hlt | hgt
  · linarith [abs_nonneg (2 * ε a)]
  · rw [abs_of_pos (by positivity)]; linarith

end Erratum6_Theorem4aRatio

section Erratum7_ClosedHalfSpaceNotHarmonic

/-- Counterexample to harmonicity on the closed upper half-space: the indicator `f₁ = 1_{B(0, 1)}`
lies in `L¹ ∩ L² ∩ L^∞` yet `poissonExtensionClosed f₁` is discontinuous at `(dirVec 0, 0)`, and
even the continuous compactly supported function `f₂(x) = max (1 - ‖x‖) 0` is not differentiable
(hence not harmonic) at `(0, 0)`. -/
theorem closedUpperHalfSpace_not_harmonic :
    let f₁ : Euclid3 → ℝ := (ball (0 : Euclid3) 1).indicator (fun _ ↦ 1)
    let f₂ : Euclid3 → ℝ := fun x ↦ max (1 - ‖x‖) 0
    (MemLp f₁ 1 volume ∧ MemLp f₁ 2 volume ∧ MemLp f₁ ∞ volume ∧
      ¬ HarmonicOnNhd (poissonExtensionClosed f₁) (closedUpperHalfSpaceSet Euclid3)) ∧
    (Continuous f₂ ∧ MemLp f₂ 1 volume ∧ MemLp f₂ 2 volume ∧ MemLp f₂ ∞ volume ∧
      Tendsto f₂ (cocompact Euclid3) (𝓝 0) ∧
      ¬ HarmonicAt (poissonExtensionClosed f₂) (WithLp.toLp 2 ((0 : Euclid3), (0 : ℝ))) ∧
      ¬ HarmonicOnNhd (poissonExtensionClosed f₂) (closedUpperHalfSpaceSet Euclid3)) := by
  intro f₁ f₂
  have hf₁_meas : AEStronglyMeasurable f₁ volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  have hf₁_1 : MemLp f₁ 1 volume := memLp_one_iff_integrable.mpr
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball)
  have hf₁_2 : MemLp f₁ 2 volume := (memLp_two_iff_integrable_sq hf₁_meas).2 <| by
    have heq : (fun x : Euclid3 ↦ f₁ x ^ 2) = f₁ := by
      ext x; by_cases hx : x ∈ ball (0 : Euclid3) 1 <;> simp [f₁, hx]
    rw [heq]; exact memLp_one_iff_integrable.mp hf₁_1
  have hf₁_top : MemLp f₁ ∞ volume := memLp_top_of_bound hf₁_meas 1 (.of_forall fun x ↦ by
    by_cases hx : x ∈ ball (0 : Euclid3) 1 <;> simp [f₁, hx])
  have hf₁_nharm :
      ¬ HarmonicOnNhd (poissonExtensionClosed f₁) (closedUpperHalfSpaceSet Euclid3) := by
    intro hharm
    let z₀ : WithLp 2 (Euclid3 × ℝ) := WithLp.toLp 2 (dirVec 0, (0 : ℝ))
    have hz₀_mem : z₀ ∈ closedUpperHalfSpaceSet Euclid3 := by
      change (0 : ℝ) ≤ z₀.snd; dsimp only [z₀]; rw [WithLp.toLp_snd]
    have hcont : ContinuousAt (poissonExtensionClosed f₁) z₀ := (hharm z₀ hz₀_mem).1.continuousAt
    have hval0 : poissonExtensionClosed f₁ z₀ = 0 := by
      have hnot : dirVec (0 : Fin 3) ∉ ball (0 : Euclid3) 1 := by
        simp [mem_ball, dist_zero_right, norm_dirVec]
      simp [z₀, poissonExtensionClosed_zero, f₁, hnot]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
    let r : ℝ := min (1 / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
    have hr_le : r ≤ 1 / 2 := min_le_left _ _
    let zr : WithLp 2 (Euclid3 × ℝ) := WithLp.toLp 2 ((1 - r) • dirVec 0, (0 : ℝ))
    have hdist : dist zr z₀ < δ := by
      have heq_sub : zr - z₀ = WithLp.toLp 2 ((-r) • dirVec 0, (0 : ℝ)) := by
        apply (WithLp.equiv 2 (Euclid3 × ℝ)).injective; ext j <;> simp [zr, z₀, sub_smul]
      rw [dist_eq_norm, heq_sub, WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        norm_zero, zero_pow two_ne_zero, add_zero, norm_smul, norm_neg,
        Real.norm_of_nonneg hr_pos.le, norm_dirVec, mul_one, Real.sqrt_sq hr_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hvalr : poissonExtensionClosed f₁ zr = 1 := by
      have hmem : (1 - r) • dirVec (0 : Fin 3) ∈ ball (0 : Euclid3) 1 := by
        rw [mem_ball, dist_zero_right, norm_smul, norm_dirVec, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      simp [zr, poissonExtensionClosed_zero, f₁, hmem]
    have hbad := hδ hdist
    rw [hvalr, hval0, Real.dist_eq, sub_zero, abs_one] at hbad; norm_num at hbad
  have hf₂_cont : Continuous f₂ := (continuous_const.sub continuous_norm).max continuous_const
  have hf₂_top : MemLp f₂ ∞ volume := memLp_top_of_bound hf₂_cont.aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [norm_nonneg x]) zero_le_one)
  have hf₂_1 : MemLp f₂ 1 volume := memLp_one_iff_integrable.mpr <|
    (memLp_one_iff_integrable.mp hf₁_1).mono' hf₂_cont.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; dsimp only [f₁]
      by_cases hx : x ∈ ball (0 : Euclid3) 1
      · rw [indicator_of_mem hx]; exact max_le (by linarith [norm_nonneg x]) zero_le_one
      · rw [indicator_of_notMem hx]
        rw [mem_ball, dist_zero_right, not_lt] at hx; rw [max_eq_right (by linarith)])
  have hf₂_2 : MemLp f₂ 2 volume := (memLp_two_iff_integrable_sq hf₂_cont.aestronglyMeasurable).2 <|
    (memLp_one_iff_integrable.mp hf₂_1).mono' (hf₂_cont.pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        have hle1 : f₂ x ≤ 1 := max_le (by linarith [norm_nonneg x]) zero_le_one
        have hf2_nn : 0 ≤ f₂ x := le_max_right _ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
  have hf₂_c0 : Tendsto f₂ (cocompact Euclid3) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
    intro ε hε
    rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : Euclid3)).eventually_iff]
    refine ⟨1, trivial, fun x hx ↦ ?_⟩
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    simpa [max_eq_right (by linarith : 1 - ‖x‖ ≤ 0), f₂] using hε
  have hf₂_nharm0 :
      ¬ HarmonicAt (poissonExtensionClosed f₂) (WithLp.toLp 2 ((0 : Euclid3), (0 : ℝ))) := by
    intro hharm
    let γ : ℝ → WithLp 2 (Euclid3 × ℝ) := fun s ↦ WithLp.toLp 2 (s • dirVec 0, (0 : ℝ))
    let g : ℝ → ℝ := poissonExtensionClosed f₂ ∘ γ
    have hγ_diff : DifferentiableAt ℝ γ 0 := by
      let L : ℝ →L[ℝ] WithLp 2 (Euclid3 × ℝ) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ Euclid3 ℝ).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.inl ℝ Euclid3 ℝ).comp
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dirVec 0)))
      have hγ_eq : γ = L := by ext s; simp [γ, L]
      exact hγ_eq ▸ L.differentiableAt
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have hharm_diff : DifferentiableAt ℝ (poissonExtensionClosed f₂) (γ 0) := by
        simpa [γ] using hharm.1.differentiableAt (by decide)
      exact hharm_diff.comp (0 : ℝ) hγ_diff
    have htend := (hasDerivAt_iff_tendsto_slope).1 hg_diff.hasDerivAt
    have hg_eq : ∀ s : ℝ, g s = max (1 - |s|) 0 := fun s ↦ by
      simp [g, γ, poissonExtensionClosed_zero, f₂, norm_smul, norm_dirVec, Real.norm_eq_abs]
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    let s : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 2)⁻¹)
    have h_inv_lim : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have ht_nhds : Tendsto t atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        h_inv_lim (.of_forall fun n ↦ (by positivity : (0 : ℝ) < t n).ne')
    have hs_nhds : Tendsto s atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [s] using h_inv_lim.neg)
        (.of_forall fun n ↦ neg_ne_zero.mpr (by positivity : (0 : ℝ) < t n).ne')
    have ht_slope : ∀ n : ℕ, slope g 0 (t n) = -1 := fun n ↦ by
      have ht_pos : 0 < t n := by positivity
      have ht_le : t n ≤ 1 / 2 := by
        dsimp only [t]; rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two (by linarith)
      rw [slope_def_field, sub_zero, hg_eq, hg_eq, abs_zero, abs_of_pos ht_pos,
        max_eq_left (by linarith), max_eq_left (by norm_num)]
      field_simp [ht_pos.ne']; ring
    have hs_slope : ∀ n : ℕ, slope g 0 (s n) = 1 := fun n ↦ by
      have hs_neg : s n < 0 := neg_lt_zero.mpr (by positivity)
      have hs_ge : -(1 / 2 : ℝ) ≤ s n := by
        have hinv : t n ≤ 1 / 2 := by
          dsimp only [t]; rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two (by linarith)
        linarith [show s n = -t n from rfl]
      rw [slope_def_field, sub_zero, hg_eq, hg_eq, abs_zero, abs_of_neg hs_neg,
        max_eq_left (by linarith), max_eq_left (by norm_num)]
      field_simp [hs_neg.ne]; ring
    have hm1 : deriv g 0 = -1 := tendsto_nhds_unique (htend.comp ht_nhds)
      (tendsto_const_nhds.congr fun n ↦ (ht_slope n).symm)
    have hp1 : deriv g 0 = 1 := tendsto_nhds_unique (htend.comp hs_nhds)
      (tendsto_const_nhds.congr fun n ↦ (hs_slope n).symm)
    linarith
  have h0_mem : WithLp.toLp 2 ((0 : Euclid3), (0 : ℝ)) ∈ closedUpperHalfSpaceSet Euclid3 := by
    change (0 : ℝ) ≤ (WithLp.toLp 2 ((0 : Euclid3), (0 : ℝ))).snd; rw [WithLp.toLp_snd]
  exact ⟨⟨hf₁_1, hf₁_2, hf₁_top, hf₁_nharm⟩, ⟨hf₂_cont, hf₂_1, hf₂_2, hf₂_top, hf₂_c0,
    hf₂_nharm0, fun h ↦ hf₂_nharm0 (h _ h0_mem)⟩⟩

end Erratum7_ClosedHalfSpaceNotHarmonic

section Erratum8_DimZeroCocompact

/-- Counterexample to boundary-to-interior `C₀` decay when `d = 0`: on `EuclideanSpace ℝ (Fin 0)`,
the constant `1` is continuous and trivially vanishes along `cocompact` (since the space is
compact, `cocompact = ⊥`), yet `poissonExtensionClosed f` equals `1` on the entire closed upper
half-space and does not tend to `0` at infinity. -/
theorem poissonExtensionClosed_dim_zero_counterexample :
    let E0 := EuclideanSpace ℝ (Fin 0)
    let f : E0 → ℝ := fun _ ↦ 1
    Continuous f ∧
      Tendsto f (cocompact E0) (𝓝 0) ∧
      (∀ z ∈ closedUpperHalfSpaceSet E0, poissonExtensionClosed f z = 1) ∧
      ¬ Tendsto (poissonExtensionClosed f)
        (cocompact (WithLp 2 (E0 × ℝ)) ⊓ 𝓟 (closedUpperHalfSpaceSet E0)) (𝓝 0) := by
  intro E0 f
  have hcocomp : cocompact E0 = ⊥ := by
    rw [← Metric.cobounded_eq_cocompact, ← Filter.empty_mem_iff_bot]
    have hcomp_eq : (closedBall (0 : E0) 1)ᶜ = ∅ := by
      ext x
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, mem_empty_iff_false, iff_false,
        not_not]
      rw [Subsingleton.elim x 0, norm_zero]; exact zero_le_one
    rw [← hcomp_eq]
    exact (Metric.hasBasis_cobounded_compl_closedBall (0 : E0)).mem_of_mem (i := 1) trivial
  refine ⟨continuous_const, by rw [hcocomp]; simp, fun z hz ↦ ?_, ?_⟩
  · by_cases hzt : 0 < z.snd
    · have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) :=
        (WithLp.equiv 2 (E0 × ℝ)).injective (by ext <;> simp)
      rw [hz_eq, poissonExtensionClosed_pos hzt]; exact poissonExtension_const hzt 1 z.fst
    · have hz_eq : z = WithLp.toLp 2 (z.fst, (0 : ℝ)) :=
        (WithLp.equiv 2 (E0 × ℝ)).injective (by ext <;> simp [le_antisymm (not_lt.mp hzt) hz])
      rw [hz_eq, poissonExtensionClosed_zero]
  · intro htend
    rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds] at htend
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall
      (0 : WithLp 2 (E0 × ℝ))).eventually_iff.1
      (Filter.eventually_inf_principal.1 (htend (1 / 2) (by norm_num)))
    let t : ℝ := max R 0 + 1
    let z : WithLp 2 (E0 × ℝ) := WithLp.toLp 2 ((0 : E0), t)
    have ht_pos : 0 < t := by positivity
    have hz_out : z ∈ (closedBall (0 : WithLp 2 (E0 × ℝ)) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, WithLp.prod_norm_eq_of_L2]
      dsimp only [z]
      rw [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.norm_of_nonneg ht_pos.le, Real.sqrt_sq ht_pos.le]
      linarith [le_max_left R 0]
    have hz_mem : z ∈ closedUpperHalfSpaceSet E0 := by
      change (0 : ℝ) ≤ z.snd; dsimp only [z]; rw [WithLp.toLp_snd]; positivity
    have hbad := hR hz_out hz_mem
    have hval : poissonExtensionClosed f z = 1 := by
      simpa [z, poissonExtensionClosed_pos ht_pos] using poissonExtension_const ht_pos 1 (0 : E0)
    rw [hval, Real.dist_eq, sub_zero, abs_one] at hbad; norm_num at hbad

end Erratum8_DimZeroCocompact

section Erratum9_Theorem6aFactorTwo

/-- General factor-2 discrepancy on Poisson-kernel convolutions: whenever `ε a ≠ 0` and
`(ψ a ⋆ℂ P_t) x ≠ 0`, `2 * (ε a : ℂ) * (ψ a ⋆ℂ P_t) x ≠ (ε a : ℂ) * (ψ a ⋆ℂ P_t) x`. -/
theorem thm6a_factor_two_discrepancy {n : ℕ} (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ)
    (a : Fin n) {t : ℝ} (x : Euclid3) (hε : ε a ≠ 0)
    (hconv : (ψ a ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel t y : ℂ))) x ≠ 0) :
    2 * (ε a : ℂ) * (ψ a ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel t y : ℂ))) x ≠
      (ε a : ℂ) * (ψ a ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel t y : ℂ))) x := by
  intro heq
  have hzero : (ε a : ℂ) * (ψ a ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel t y : ℂ))) x = 0 := by
    linear_combination heq
  exact hconv ((mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hε))

/-- Concrete exhibition of the factor-2 discrepancy on `gaussianOrbital0` at `t = 1`, `x = 0`:
`(gaussianOrbital0 ⋆ℂ P₁) 0` is strictly positive, so `2 * ε * (ψ₀ ⋆ℂ P₁) 0 ≠ ε * (ψ₀ ⋆ℂ P₁) 0`
for every `ε ≠ 0`. -/
theorem thm6a_gaussianOrbital0_discrepancy {ε : ℝ} (hε : ε ≠ 0) :
    0 < ((gaussianOrbital0 ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel 1 y : ℂ))) 0).re ∧
      2 * (ε : ℂ) * (gaussianOrbital0 ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel 1 y : ℂ))) 0 ≠
        (ε : ℂ) * (gaussianOrbital0 ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel 1 y : ℂ))) 0 := by
  let g : Euclid3 → ℝ := fun y ↦
    (2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-‖y‖ ^ 2) * poissonKernel 1 y
  have hint_g : Integrable g volume := by
    have hcont : Continuous g :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp
        (continuous_norm.pow 2)))).mul (continuous_poissonKernel one_pos)
    refine (integrable_poissonKernel (E := Euclid3) one_pos).mono'
      hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (poissonKernel_pos one_pos y).le)]
    have h0_le : (2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-‖y‖ ^ 2) ≤ 1 := by
      have h1 := ((isClosedShellOrbitals_iff gaussianOrbitals2).1
        isClosedShellOrbitals_gaussianOrbitals2).2.1 0 y
      rw [gaussianOrbitals2_zero, gaussianOrbital0_apply, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h1
      exact h1
    exact mul_le_of_le_one_left (poissonKernel_pos one_pos y).le h0_le
  have hconv_eq : (gaussianOrbital0 ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel 1 y : ℂ))) 0 =
      ((∫ y : Euclid3, g y : ℝ) : ℂ) := by
    have heq : (fun y : Euclid3 ↦ gaussianOrbital0 y * (poissonKernel 1 (0 - y) : ℂ)) =
        fun y ↦ Complex.ofRealCLM (g y) := by
      ext y
      simp only [gaussianOrbital0_apply, zero_sub, poissonKernel_neg, Complex.ofRealCLM_apply, g]
      rw [← Complex.ofReal_mul]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    rw [heq, Complex.ofRealCLM.integral_comp_comm hint_g, Complex.ofRealCLM_apply]
  let c₀ : ℝ := (2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-1) *
    (Real.Gamma (2 : ℝ) * Real.pi ^ (-2 : ℝ) * (2 : ℝ) ^ (-2 : ℝ))
  have hball_lower : ∀ y ∈ ball (0 : Euclid3) 1, c₀ ≤ g y := fun y hy ↦ by
    rw [mem_ball, dist_zero_right] at hy
    have hexp : Real.exp (-1) ≤ Real.exp (-‖y‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hy, norm_nonneg y])
    have hP : Real.Gamma (2 : ℝ) * Real.pi ^ (-2 : ℝ) * (2 : ℝ) ^ (-2 : ℝ) ≤
        poissonKernel 1 y := by
      rw [poissonKernel_def, finrank_euclid3',
        show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, mul_one, one_pow]
      have hle : (2 : ℝ) ^ (-2 : ℝ) ≤ (‖y‖ ^ 2 + 1 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hy, norm_nonneg y]) (by norm_num)
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    dsimp only [g, c₀]; gcongr
  have hpos_int : 0 < ∫ y : Euclid3, g y := by
    have hvol : 0 < volume.real (ball (0 : Euclid3) 1) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
        measure_ball_lt_top.ne
    have h1 : 0 < volume.real (ball (0 : Euclid3) 1) * c₀ := mul_pos hvol (by positivity)
    have h2 : volume.real (ball (0 : Euclid3) 1) * c₀ ≤ ∫ y in ball (0 : Euclid3) 1, g y := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hint_g.integrableOn measurableSet_ball hball_lower
    have h3 : ∫ y in ball (0 : Euclid3) 1, g y ≤ ∫ y : Euclid3, g y :=
      setIntegral_le_integral hint_g (.of_forall fun y ↦
        mul_nonneg (by positivity) (poissonKernel_pos one_pos y).le)
    linarith
  have hre_pos : 0 < ((gaussianOrbital0 ⋆ℂ (fun y : Euclid3 ↦ (poissonKernel 1 y : ℂ))) 0).re := by
    simpa [hconv_eq] using hpos_int
  refine ⟨hre_pos, thm6a_factor_two_discrepancy (fun _ : Fin 1 ↦ gaussianOrbital0)
    (fun _ : Fin 1 ↦ ε) 0 0 hε fun h0 ↦ ?_⟩
  rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos

end Erratum9_Theorem6aFactorTwo

end Papers.arxiv_2408_07708
