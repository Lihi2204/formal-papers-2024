module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04287.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Intended-Domain Non-Vacuity and $t = 1$ Lower-Bound Counterexamples

This module establishes two complementary foundational results for the higher-order $L^2$
asymptotic expansions on Bessel potential spaces `H^{s}(EuclideanSpace ℝ (Fin n))` under
standard Lean axioms:

1. **Intended-domain joint non-vacuity (`exists_nondegenerate_initialData`,
   `exists_nondegenerate_sigma1_pos_regimes`, `exists_nondegenerate_sigma1_zero`)**:
   For arbitrary spatial dimension $n \in \mathbb{N}$, regularity $s \ge 0$, and damping
   exponent $\sigma_2 \in \mathbb{R}$, smooth Schwartz functions obtained as inverse Fourier
   transforms of compactly supported radial bump profiles lift via
   `SchwartzMap.toBesselPotentialSpaceCLM` to non-zero initial data
   $(u_0, u_1) \in (H^s(\mathbb{R}^n) \cap L^1(\mathbb{R}^n)) \times
   (H^{[s - 2\sigma_2]^+}(\mathbb{R}^n) \cap L^1(\mathbb{R}^n))$ satisfying
   $P_1 = \int_{\mathbb{R}^n} u_1(x)\,dx = 1 \ne 0$ and $\|(u_0, u_1)\|_{\mathcal{D}_s} > 0$,
   jointly inhabiting all parameter regimes ($\sigma_2 + \sigma_1 < \sigma$,
   $\sigma_2 + \sigma_1 = \sigma$, $\sigma_2 + \sigma_1 > \sigma$, and $\sigma_1 = 0$).
2. **Genuine-carrier $t = 1$ counterexamples to uniform $[1, \infty)$ lower bounds
   (`lowerEs2_2_t1_zero_residual`, `lowerEs2_2_t1_counterexample_concrete`,
   `lowerEs2_2_t1_counterexample`, `lowerEs2_1_t1_zero_residual`,
   `lowerEs2_1_t1_counterexample_concrete`, `lowerEs2_1_t1_counterexample`)**:
   Constructs explicit Schwartz initial data $(u_0, u_1) \in \mathcal{D}_0$ with unit initial
   momentum $P_1 = 1 \ne 0$ for which the zeroth-order asymptotic expansion residual vanishes
   almost everywhere in Fourier space at $t = 1$, both in the frictional case $\sigma_1 = 0$
   on $\mathbb{R}^1$ ($\sigma = 1, \sigma_1 = 0, \sigma_2 = 1, k = 0, s = 0$) and in the
   parabolic-like case $\sigma_1 > 0$ on $\mathbb{R}^5$
   ($\sigma = 4, \sigma_1 = 1, \sigma_2 = 3, k = 0, s = 0$). Consequently, the positive lower
   bounds hold for sufficiently large time $t \ge T_0$ rather than uniformly for all $t \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 2.2:
intended-domain hypothesis verification and `t = 1` counterexamples for `LowerEs2.1`
(Theorem 2.1) and `LowerEs2.2` (Theorem 2.2), formalized under standard Lean axioms.

## Formalization Notes

Documents and verifies the `t = 1` counterexamples recorded in
`README.md#formalization-notes` for `LowerEs2.1` and `LowerEs2.2`.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open BesselPotentialSpace Complex FourierTransform MeasureTheory Metric SchwartzMap Set
open scoped BesselPotentialSpace ContDiff ENNReal Topology

/-! ### Schwartz Inverse-Fourier Lifting to Bessel Potential Spaces -/

/-- Lift a frequency-space Schwartz profile $\psi \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$ to
$H^r(\mathbb{R}^n)$ by applying `SchwartzMap.toBesselPotentialSpaceCLM r 2` to
$\mathcal{F}^{-1}\psi$. -/
private def liftInvFourier {n : ℕ} (r : ℝ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : H^{r}(EuclideanSpace ℝ (Fin n)) :=
  SchwartzMap.toBesselPotentialSpaceCLM r 2 (𝓕⁻ ψ)

private lemma inclusion_toLp_liftInvFourier {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp = (𝓕⁻ ψ).toLp 2 := by
  dsimp [liftInvFourier]
  rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr (𝓕⁻ ψ),
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

private lemma integrable_liftInvFourier {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable ((BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume := by
  rw [inclusion_toLp_liftInvFourier hr ψ]
  exact (𝓕⁻ ψ).integrable.congr ((𝓕⁻ ψ).coeFn_toLp 2 volume).symm

private lemma fourier_toLp_liftInvFourier {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (𝓕 (BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) = ψ.toLp 2 := by
  rw [inclusion_toLp_liftInvFourier hr ψ, SchwartzMap.toLp_fourier_eq,
    FourierInvPair.fourier_fourierInv_eq]

private lemma fourier_toLp_liftInvFourier_ae {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ((𝓕 (BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] ψ := by
  rw [fourier_toLp_liftInvFourier hr ψ]
  exact ψ.coeFn_toLp 2 volume

private lemma integral_liftInvFourier {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, ((BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x) = ψ 0 := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ ψ
  have htoLp : (BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp = φ.toLp 2 :=
    inclusion_toLp_liftInvFourier hr ψ
  rw [htoLp]
  have hint : (∫ x, ((φ.toLp 2 : Lp ℂ 2 _) : EuclideanSpace ℝ (Fin n) → ℂ) x) =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℂ) x :=
    integral_congr_ae (φ.coeFn_toLp 2 volume)
  have hf0 : 𝓕 (φ : EuclideanSpace ℝ (Fin n) → ℂ) 0 =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℂ) x := by
    rw [Real.fourier_eq']
    simp
  have hinv : (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) 0 = ψ 0 := by
    dsimp [φ]
    rw [FourierInvPair.fourier_fourierInv_eq]
  rw [hint, ← hf0, ← SchwartzMap.fourier_coe φ, hinv]

private lemma initialMomentum1_liftInvFourier {n : ℕ} {s σ₂ : ℝ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    initialMomentum1 (s := s) (σ₂ := σ₂) (liftInvFourier (max (s - 2 * σ₂) 0) ψ) = ψ 0 := by
  rw [initialMomentum1_def]
  exact integral_liftInvFourier (le_max_right (s - 2 * σ₂) 0) ψ

private lemma liftInvFourier_ne_zero_of_ne_zero {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} {ξ₀ : EuclideanSpace ℝ (Fin n)} (hψ : ψ ξ₀ ≠ 0) :
    liftInvFourier r ψ ≠ 0 := by
  intro hu
  have hlp : (BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp = 0 := by
    simp [hu]
  have hf : (𝓕 (BesselPotentialSpace.inclusion hr (liftInvFourier r ψ)).toLp :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) = 0 := by
    have h0 : (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        (0 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero]
    rw [hlp, h0, SchwartzMap.toLp_fourier_eq, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
      map_zero, ← h0]
  rw [fourier_toLp_liftInvFourier hr ψ] at hf
  have hzero : ψ.toLp 2 volume = (0 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).toLp 2 volume := by
    rw [hf, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero]
  have hψ0 : ψ = 0 := SchwartzMap.injective_toLp 2 volume hzero
  exact hψ (by simp [hψ0])

/-! ### Smooth Radial Cutoff Helper and Compactly Supported Schwartz Promotion -/

/-- Smooth radial bump on `EuclideanSpace ℝ (Fin n)` equal to `1` on `closedBall 0 (1 / 4)` and
supported in `ball 0 (1 / 2)`. -/
private def halfBallBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma halfBallBump_zero (n : ℕ) : halfBallBump n 0 = 1 :=
  (halfBallBump n).one_of_mem_closedBall (mem_closedBall_self (halfBallBump n).rIn_pos.le)

private lemma halfBallBump_eq_zero_of_le_norm {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : (1 / 2 : ℝ) ≤ ‖ξ‖) : halfBallBump n ξ = 0 := by
  refine (halfBallBump n).zero_of_le_dist ?_
  simpa [halfBallBump, dist_zero_right] using hξ

/-- If $g : \mathbb{R}^n \to \mathbb{R}$ is $C^\infty$ on `ball 0 (3 / 4)`, then
$\xi \mapsto (g(\xi) \chi(\xi) : \mathbb{C})$ is $C^\infty$ on all of $\mathbb{R}^n$ with
compact support, hence defines a Schwartz function. -/
private def mulHalfBallBumpSchwartz {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ContDiffOn ℝ ∞ g (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4))) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) := by
  refine HasCompactSupport.toSchwartzMap (f := fun ξ ↦ ((g ξ * halfBallBump n ξ : ℝ) : ℂ)) ?_ ?_
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    rw [halfBallBump_eq_zero_of_le_norm hlt.le, mul_zero, ofReal_zero] at hξ
    exact hξ rfl
  · have hreal : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ξ * halfBallBump n ξ) := by
      refine contDiff_of_contDiffOn_union_of_isOpen
        (s := ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4))
        (t := (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))ᶜ) ?_ ?_ ?_
        isOpen_ball isClosed_closedBall.isOpen_compl
      · exact hg.mul (halfBallBump n).contDiff.contDiffOn
      · refine (contDiffOn_const (c := (0 : ℝ))).congr fun ξ hξ ↦ ?_
        rw [mem_compl_iff, mem_closedBall, dist_zero_right] at hξ
        push Not at hξ
        rw [halfBallBump_eq_zero_of_le_norm hξ.le, mul_zero]
      · ext ξ
        simp only [mem_union, mem_ball, mem_compl_iff, mem_closedBall, dist_zero_right, mem_univ,
          iff_true]
        by_cases h : ‖ξ‖ ≤ 1 / 2
        · exact Or.inl (by linarith)
        · exact Or.inr h
    exact Complex.ofRealCLM.contDiff.comp hreal

@[simp]
private lemma mulHalfBallBumpSchwartz_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ContDiffOn ℝ ∞ g (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    mulHalfBallBumpSchwartz g hg ξ = ((g ξ * halfBallBump n ξ : ℝ) : ℂ) := rfl

/-! ### Goal 1: Intended-Domain Joint Non-Vacuity Witnesses -/

/-- For every dimension $n \in \mathbb{N}$, regularity $s \ge 0$, and damping parameter
$\sigma_2 \in \mathbb{R}$, there exist non-zero initial data
$u_0 \in H^s(\mathbb{R}^n) \cap L^1(\mathbb{R}^n)$ and
$u_1 \in H^{[s - 2\sigma_2]^+}(\mathbb{R}^n) \cap L^1(\mathbb{R}^n)$ with unit initial momentum
$P_1 = 1 \ne 0$ and strictly positive $\mathcal{D}_s$ norm. -/
theorem exists_nondegenerate_initialData {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (σ₂ : ℝ) :
    ∃ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ = 1 ∧
      initialMomentum1 u₁ ≠ 0 ∧
      0 < dataNorm σ₂ hs u₀ u₁ := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    mulHalfBallBumpSchwartz (fun _ ↦ (1 : ℝ)) contDiffOn_const
  have hψ0 : ψ 0 = 1 := by
    simp [ψ, halfBallBump_zero]
  have hψ_ne : ψ 0 ≠ 0 := by
    rw [hψ0]
    exact one_ne_zero
  let u₀ := liftInvFourier s ψ
  let u₁ := liftInvFourier (max (s - 2 * σ₂) 0) ψ
  have hu₀_ne : u₀ ≠ 0 := liftInvFourier_ne_zero_of_ne_zero hs hψ_ne
  have hu₁_ne : u₁ ≠ 0 :=
    liftInvFourier_ne_zero_of_ne_zero (le_max_right (s - 2 * σ₂) 0) hψ_ne
  refine ⟨u₀, u₁, hu₀_ne, hu₁_ne, integrable_liftInvFourier hs ψ,
    integrable_liftInvFourier (le_max_right (s - 2 * σ₂) 0) ψ,
    (initialMomentum1_liftInvFourier ψ).trans hψ0, ?_, ?_⟩
  · rw [initialMomentum1_liftInvFourier ψ, hψ0]
    exact one_ne_zero
  · rw [dataNorm_def]
    have hnorm₀ : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    have hnorm₁ : 0 ≤ ‖u₁‖ := norm_nonneg u₁
    have hint₀ : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hint₁ : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith

/-- Joint non-vacuity of all standing and local hypotheses in the parabolic-like case
$\sigma_1 > 0$ across all three decay-gain regimes ($\sigma_2 + \sigma_1 < \sigma$,
$\sigma_2 + \sigma_1 = \sigma$, and $\sigma_2 + \sigma_1 > \sigma$). -/
theorem exists_nondegenerate_sigma1_pos_regimes {s : ℝ} (hs : 0 ≤ s) :
    (∃ (n : ℕ) (σ σ₁ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ σ ∧ 0 < σ₁ ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      4 * σ₁ < (n : ℝ) ∧ σ₂ + σ₁ < σ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ 0 < dataNorm σ₂ hs u₀ u₁) ∧
    (∃ (n : ℕ) (σ σ₁ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ σ ∧ 0 < σ₁ ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      4 * σ₁ < (n : ℝ) ∧ σ₂ + σ₁ = σ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ 0 < dataNorm σ₂ hs u₀ u₁) ∧
    (∃ (n : ℕ) (σ σ₁ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ σ ∧ 0 < σ₁ ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      4 * σ₁ < (n : ℝ) ∧ σ < σ₂ + σ₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ 0 < dataNorm σ₂ hs u₀ u₁) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u₀, u₁, hu₀, hu₁, hi₀, hi₁, _, hm, hd⟩ :=
      exists_nondegenerate_initialData (n := 5) hs 4
    exact ⟨5, 6, 1, 4, u₀, u₁, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hu₀, hu₁, hi₀, hi₁, hm, hd⟩
  · obtain ⟨u₀, u₁, hu₀, hu₁, hi₀, hi₁, _, hm, hd⟩ :=
      exists_nondegenerate_initialData (n := 5) hs 3
    exact ⟨5, 4, 1, 3, u₀, u₁, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hu₀, hu₁, hi₀, hi₁, hm, hd⟩
  · obtain ⟨u₀, u₁, hu₀, hu₁, hi₀, hi₁, _, hm, hd⟩ :=
      exists_nondegenerate_initialData (n := 5) hs 4
    exact ⟨5, 4, 1, 4, u₀, u₁, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hu₀, hu₁, hi₀, hi₁, hm, hd⟩

/-- Joint non-vacuity of all standing and local hypotheses in the frictional case
$\sigma_1 = 0$. -/
theorem exists_nondegenerate_sigma1_zero {s : ℝ} (hs : 0 ≤ s) :
    ∃ (n : ℕ) (σ σ₁ σ₂ : ℝ)
      (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ n ∧ 1 ≤ σ ∧ σ₁ = 0 ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ 0 < dataNorm σ₂ hs u₀ u₁ := by
  obtain ⟨u₀, u₁, hu₀, hu₁, hi₀, hi₁, _, hm, hd⟩ :=
    exists_nondegenerate_initialData (n := 1) hs 1
  exact ⟨1, 1, 0, 1, u₀, u₁, le_rfl, le_rfl, rfl, by norm_num, by norm_num, le_rfl,
    hu₀, hu₁, hi₀, hi₁, hm, hd⟩

/-! ### Goal 2: Genuine-Carrier `t = 1` Counterexample for `σ₁ = 0` (`LowerEs2.2`) -/

private def kernelFactorB0 (ξ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Real.exp (-‖ξ‖ ^ 2) - ‖ξ‖ ^ 2 * Real.exp (-1)) / (1 - ‖ξ‖ ^ 2)

private def kernelFactorB1 (ξ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Real.exp (-‖ξ‖ ^ 2) - Real.exp (-1)) / (1 - ‖ξ‖ ^ 2)

private lemma one_sub_norm_sq_ne_zero_of_mem_ball {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)) :
    1 - ‖ξ‖ ^ 2 ≠ 0 := by
  rw [mem_ball, dist_zero_right] at hξ
  have hsq : ‖ξ‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg ξ]) hξ
  linarith

private lemma contDiffOn_kernelFactorB0 :
    ContDiffOn ℝ ∞ kernelFactorB0 (ball (0 : EuclideanSpace ℝ (Fin 1)) (3 / 4)) := by
  have hnsq : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ 2) := contDiff_norm_sq ℝ
  have hnum : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖ξ‖ ^ 2) - ‖ξ‖ ^ 2 * Real.exp (-1)) :=
    (Real.contDiff_exp.comp hnsq.neg).sub (hnsq.mul contDiff_const)
  have hden : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖ξ‖ ^ 2) :=
    contDiff_const.sub hnsq
  exact hnum.contDiffOn.div hden.contDiffOn fun ξ hξ ↦ one_sub_norm_sq_ne_zero_of_mem_ball hξ

private lemma contDiffOn_kernelFactorB1 :
    ContDiffOn ℝ ∞ kernelFactorB1 (ball (0 : EuclideanSpace ℝ (Fin 1)) (3 / 4)) := by
  have hnsq : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ 2) := contDiff_norm_sq ℝ
  have hnum : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖ξ‖ ^ 2) - Real.exp (-1)) :=
    (Real.contDiff_exp.comp hnsq.neg).sub contDiff_const
  have hden : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖ξ‖ ^ 2) :=
    contDiff_const.sub hnsq
  exact hnum.contDiffOn.div hden.contDiffOn fun ξ hξ ↦ one_sub_norm_sq_ne_zero_of_mem_ball hξ

private lemma targetKernelHat_sigma1_zero_t1 {ξ : EuclideanSpace ℝ (Fin 1)}
    (hξ : ‖ξ‖ < 1) :
    targetKernelHat0 1 0 1 1 ‖ξ‖ = kernelFactorB0 ξ ∧
      targetKernelHat1 1 0 1 1 ‖ξ‖ = kernelFactorB1 ξ := by
  have hr0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hsq_lt : ‖ξ‖ ^ 2 < 1 := by
    nlinarith
  have hdamp : dampSum 0 1 ‖ξ‖ = 1 + ‖ξ‖ ^ 2 := by
    rw [dampSum_def, mul_zero, Real.rpow_zero, mul_one, Real.rpow_two]
  have hdisc_eq : charDisc 1 0 1 ‖ξ‖ = (1 - ‖ξ‖ ^ 2) ^ 2 := by
    rw [charDisc_def, hdamp, mul_one, Real.rpow_two]
    ring
  have hdisc_pos : 0 < charDisc 1 0 1 ‖ξ‖ := by
    rw [hdisc_eq]
    exact sq_pos_of_pos (by linarith)
  have hsqrt : Real.sqrt (charDisc 1 0 1 ‖ξ‖) = 1 - ‖ξ‖ ^ 2 := by
    rw [hdisc_eq, Real.sqrt_sq (by linarith)]
  have hl1 : (-dampSum 0 1 ‖ξ‖ + Real.sqrt (charDisc 1 0 1 ‖ξ‖)) / 2 = -‖ξ‖ ^ 2 := by
    rw [hdamp, hsqrt]
    ring
  have hl2 : (-dampSum 0 1 ‖ξ‖ - Real.sqrt (charDisc 1 0 1 ‖ξ‖)) / 2 = -1 := by
    rw [hdamp, hsqrt]
    ring
  constructor
  · rw [targetKernelHat0_def]
    split_ifs
    dsimp only
    rw [hl1, hl2, hsqrt]
    simp only [mul_one, kernelFactorB0]
    ring
  · rw [targetKernelHat1_def]
    split_ifs
    dsimp only
    rw [hl1, hl2, hsqrt]
    simp only [mul_one, kernelFactorB1]

/-- At $(\sigma, \sigma_1, \sigma_2) = (1, 0, 1)$, $n = 1$, $k = 0$, $s = 0$, and $t = 1$,
explicit Schwartz initial data $(u_0, u_1) \in \mathcal{D}_0$ exist with $P_1 = 1 \ne 0$ and
vanishing asymptotic residual in $L^2(\mathbb{R})$. -/
theorem lowerEs2_2_t1_zero_residual :
    ∃ (u₀ : H^{(0 : ℝ)}(EuclideanSpace ℝ (Fin 1)))
      (u₁ : H^{max ((0 : ℝ) - 2 * 1) 0}(EuclideanSpace ℝ (Fin 1))),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion (le_rfl : (0 : ℝ) ≤ 0) u₀).toLp :
        EuclideanSpace ℝ (Fin 1) → ℂ) volume ∧
      Integrable
        ((BesselPotentialSpace.inclusion (le_max_right ((0 : ℝ) - 2 * 1) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin 1) → ℂ) volume ∧
      initialMomentum1 u₁ = 1 ∧
      initialMomentum1 u₁ ≠ 0 ∧
      0 < dataNorm 1 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ ∧
      errorFourierB 1 0 1 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ 1 =ᵐ[volume] 0 ∧
      eLpNorm (errorFourierB 1 0 1 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ 1) 2 volume = 0 := by
  let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    mulHalfBallBumpSchwartz (fun ξ ↦ -kernelFactorB1 ξ) contDiffOn_kernelFactorB1.neg
  let ψ₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    mulHalfBallBumpSchwartz kernelFactorB0 contDiffOn_kernelFactorB0
  have hψ₀_zero : ψ₀ 0 ≠ 0 := by
    have hB1 : 0 < kernelFactorB1 0 := by simp [kernelFactorB1]
    have hreal : -kernelFactorB1 0 * halfBallBump 1 0 ≠ 0 := by
      rw [halfBallBump_zero, mul_one]
      linarith
    simpa [ψ₀] using hreal
  have hψ₁_zero : ψ₁ 0 = 1 := by
    simp [ψ₁, kernelFactorB0, halfBallBump_zero]
  have hψ₁_ne : ψ₁ 0 ≠ 0 := by
    rw [hψ₁_zero]
    exact one_ne_zero
  let u₀ := liftInvFourier (0 : ℝ) ψ₀
  let u₁ := liftInvFourier (max ((0 : ℝ) - 2 * 1) 0) ψ₁
  have hu₀_ne : u₀ ≠ 0 := liftInvFourier_ne_zero_of_ne_zero le_rfl hψ₀_zero
  have hu₁_ne : u₁ ≠ 0 :=
    liftInvFourier_ne_zero_of_ne_zero (le_max_right ((0 : ℝ) - 2 * 1) 0) hψ₁_ne
  have hae : errorFourierB 1 0 1 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ 1 =ᵐ[volume] 0 := by
    filter_upwards [fourier_toLp_liftInvFourier_ae (le_rfl : (0 : ℝ) ≤ 0) ψ₀,
      fourier_toLp_liftInvFourier_ae (le_max_right ((0 : ℝ) - 2 * 1) 0) ψ₁] with ξ hξ₀ hξ₁
    rw [errorFourierB_def, solFourier_def, asympProfileB0_zero, asympProfileB1_zero,
      hξ₀, hξ₁]
    simp only [Pi.zero_apply, Real.rpow_zero, ofReal_one, ofReal_zero, zero_mul, sub_zero,
      one_mul, ψ₀, ψ₁, mulHalfBallBumpSchwartz_apply]
    by_cases hlt : ‖ξ‖ < 1 / 2
    · obtain ⟨hK0, hK1⟩ := targetKernelHat_sigma1_zero_t1 (by linarith : ‖ξ‖ < 1)
      rw [hK0, hK1]
      push_cast
      ring
    · push Not at hlt
      rw [halfBallBump_eq_zero_of_le_norm hlt]
      simp
  refine ⟨u₀, u₁, hu₀_ne, hu₁_ne, integrable_liftInvFourier le_rfl ψ₀,
    integrable_liftInvFourier (le_max_right ((0 : ℝ) - 2 * 1) 0) ψ₁,
    (initialMomentum1_liftInvFourier ψ₁).trans hψ₁_zero, ?_, ?_, hae, ?_⟩
  · rw [initialMomentum1_liftInvFourier ψ₁, hψ₁_zero]
    exact one_ne_zero
  · rw [dataNorm_def]
    have hnorm₀ : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    have hnorm₁ : 0 ≤ ‖u₁‖ := norm_nonneg u₁
    have hint₀ : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion (le_rfl : (0 : ℝ) ≤ 0) u₀).toLp :
        EuclideanSpace ℝ (Fin 1) → ℂ) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hint₁ : 0 ≤ ∫ x,
        ‖((BesselPotentialSpace.inclusion (le_max_right ((0 : ℝ) - 2 * 1) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin 1) → ℂ) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  · rw [eLpNorm_congr_ae hae, eLpNorm_zero]

/-- Concrete $t = 1$ disproof of a uniform $[1, \infty)$ lower bound for `errorFourierB` at
$(n, \sigma, \sigma_1, \sigma_2, k, s) = (1, 1, 0, 1, 0, 0)$. -/
theorem lowerEs2_2_t1_counterexample_concrete :
    ∃ (u₀ : H^{(0 : ℝ)}(EuclideanSpace ℝ (Fin 1)))
      (u₁ : H^{max ((0 : ℝ) - 2 * 1) 0}(EuclideanSpace ℝ (Fin 1))),
      Integrable ((BesselPotentialSpace.inclusion (le_rfl : (0 : ℝ) ≤ 0) u₀).toLp :
        EuclideanSpace ℝ (Fin 1) → ℂ) volume ∧
      Integrable
        ((BesselPotentialSpace.inclusion (le_max_right ((0 : ℝ) - 2 * 1) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin 1) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧
      ¬ ∃ C₂ > (0 : ℝ), ∀ t ≥ (1 : ℝ),
        (eLpNorm (errorFourierB 1 0 1 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ t) 2 volume).toReal ≥
          C₂ * (1 + t) ^ (-(1 : ℝ) / (4 * 1) - 0 / (2 * 1) - 0 * (1 / 1)) := by
  obtain ⟨u₀, u₁, _, _, hi₀, hi₁, _, hm, _, _, hnorm⟩ := lowerEs2_2_t1_zero_residual
  refine ⟨u₀, u₁, hi₀, hi₁, hm, ?_⟩
  rintro ⟨C₂, hC₂, hbound⟩
  have h1 := hbound 1 le_rfl
  rw [hnorm, ENNReal.toReal_zero] at h1
  have hpos : 0 < C₂ * (1 + (1 : ℝ)) ^ (-(1 : ℝ) / (4 * 1) - 0 / (2 * 1) - 0 * (1 / 1)) :=
    mul_pos hC₂ (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

/-- Disproof of the literal `∀ t ≥ 1` quantification of the $\sigma_1 = 0$ lower bound under all
standing and local hypotheses. -/
theorem lowerEs2_2_t1_counterexample :
    ∃ (n : ℕ) (σ σ₁ σ₂ s : ℝ) (hs : 0 ≤ s) (k : ℕ)
      (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ n ∧ 1 ≤ σ ∧ σ₁ = 0 ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧
      ¬ ∃ C₂ > (0 : ℝ), ∀ t ≥ (1 : ℝ),
        (eLpNorm (errorFourierB σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≥
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) := by
  obtain ⟨u₀, u₁, hi₀, hi₁, hm, hnot⟩ := lowerEs2_2_t1_counterexample_concrete
  refine ⟨1, 1, 0, 1, 0, le_rfl, 0, u₀, u₁, le_rfl, le_rfl, rfl, by norm_num, by norm_num,
    le_rfl, hi₀, hi₁, hm, ?_⟩
  simpa using hnot

/-! ### Goal 3: Genuine-Carrier `t = 1` Counterexample for `σ₁ > 0` (`LowerEs2.1`) -/

private def kernelFactorA0 (ξ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (Real.exp (-‖ξ‖ ^ 6) - ‖ξ‖ ^ 4 * Real.exp (-‖ξ‖ ^ 2)) / (1 - ‖ξ‖ ^ 4)

private def kernelFactorA1 (ξ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∫ θ in Ioc (0 : ℝ) 1, Real.exp (-(‖ξ‖ ^ 6 + θ * (‖ξ‖ ^ 2 - ‖ξ‖ ^ 6)))

private lemma one_sub_norm_pow_four_ne_zero_of_mem_ball
    {ξ : EuclideanSpace ℝ (Fin 5)} (hξ : ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 5)) (3 / 4)) :
    1 - ‖ξ‖ ^ 4 ≠ 0 := by
  rw [mem_ball, dist_zero_right] at hξ
  have hsq : ‖ξ‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg ξ]) hξ
  have hpow : ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (‖ξ‖ ^ 2)]

private lemma contDiffOn_kernelFactorA0 :
    ContDiffOn ℝ ∞ kernelFactorA0 (ball (0 : EuclideanSpace ℝ (Fin 5)) (3 / 4)) := by
  have hnsq : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ ‖ξ‖ ^ 2) := contDiff_norm_sq ℝ
  have hn4 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ ‖ξ‖ ^ 4) := by
    have hEq : (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ ‖ξ‖ ^ 4) = fun ξ ↦ (‖ξ‖ ^ 2) ^ 2 := by
      ext ξ; ring
    rw [hEq]
    exact hnsq.pow 2
  have hn6 : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ ‖ξ‖ ^ 6) := by
    have hEq : (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ ‖ξ‖ ^ 6) = fun ξ ↦ (‖ξ‖ ^ 2) ^ 3 := by
      ext ξ; ring
    rw [hEq]
    exact hnsq.pow 3
  have hnum : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ Real.exp (-‖ξ‖ ^ 6) - ‖ξ‖ ^ 4 * Real.exp (-‖ξ‖ ^ 2)) :=
    (Real.contDiff_exp.comp hn6.neg).sub (hn4.mul (Real.contDiff_exp.comp hnsq.neg))
  have hden : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ 1 - ‖ξ‖ ^ 4) :=
    contDiff_const.sub hn4
  exact hnum.contDiffOn.div hden.contDiffOn fun ξ hξ ↦
    one_sub_norm_pow_four_ne_zero_of_mem_ball hξ

private lemma contDiff_kernelFactorA1 : ContDiff ℝ ∞ kernelFactorA1 := by
  have hnsq : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ ‖p.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have hn6 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ ‖p.1‖ ^ 6) := by
    have hEq : (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ ‖p.1‖ ^ 6) =
        fun p ↦ (‖p.1‖ ^ 2) ^ 3 := by
      ext p; ring
    rw [hEq]
    exact hnsq.pow 3
  have harg : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ -(‖p.1‖ ^ 6 + p.2 * (‖p.1‖ ^ 2 - ‖p.1‖ ^ 6))) :=
    (hn6.add (contDiff_snd.mul (hnsq.sub hn6))).neg
  have hintegrand : ContDiff ℝ ∞
      (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) ↦
        Real.exp (-(‖ξ‖ ^ 6 + θ * (‖ξ‖ ^ 2 - ‖ξ‖ ^ 6)))) :=
    Real.contDiff_exp.comp harg
  have hmeas : (volume : Measure ℝ) (Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self hmeas hintegrand

private lemma kernelFactorA1_eq_div {ξ : EuclideanSpace ℝ (Fin 5)}
    (hξ0 : ξ ≠ 0) (hξ1 : ‖ξ‖ < 1) :
    kernelFactorA1 ξ = (Real.exp (-‖ξ‖ ^ 6) - Real.exp (-‖ξ‖ ^ 2)) / (‖ξ‖ ^ 2 - ‖ξ‖ ^ 6) := by
  set z := ‖ξ‖ ^ 2
  have hz_pos : 0 < z := sq_pos_of_pos (norm_pos_iff.mpr hξ0)
  have hz_lt : z < 1 := by
    dsimp [z]
    nlinarith [norm_nonneg ξ]
  have hdiff_pos : 0 < z - z ^ 3 := by
    have hfac : z - z ^ 3 = z * (1 - z ^ 2) := by ring
    rw [hfac]
    exact mul_pos hz_pos (by nlinarith)
  have hdiff_ne : z - z ^ 3 ≠ 0 := ne_of_gt hdiff_pos
  have hz6 : ‖ξ‖ ^ 6 = z ^ 3 := by
    dsimp [z]
    ring
  have hcont : ContinuousOn (fun θ : ℝ ↦ Real.exp (-z ^ 3 + θ • -(z - z ^ 3))) (Icc 0 1) :=
    (Real.continuous_exp.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub (𝕜 := ℝ) (E := ℝ)
    (f := Real.exp) (f' := Real.exp) (z₀ := -z ^ 3) (z₁ := -(z - z ^ 3)) hcont
    (fun θ _ ↦ Real.hasDerivAt_exp (-z ^ 3 + θ • -(z - z ^ 3)))
  simp only [smul_eq_mul] at hftc
  have hrew : kernelFactorA1 ξ = ∫ θ in (0 : ℝ)..1, Real.exp (-z ^ 3 + θ * -(z - z ^ 3)) := by
    rw [kernelFactorA1, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hz6]
    congr 1
    ring
  rw [hrew, hz6]
  have hsub : -z ^ 3 + -(z - z ^ 3) = -z := by ring
  rw [hsub] at hftc
  exact (eq_div_iff hdiff_ne).mpr (by linarith)

private lemma kernelFactorA1_zero : kernelFactorA1 0 = 1 := by
  rw [kernelFactorA1, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : (∫ θ in (0 : ℝ)..1,
      Real.exp (-(‖(0 : EuclideanSpace ℝ (Fin 5))‖ ^ 6 +
        θ * (‖(0 : EuclideanSpace ℝ (Fin 5))‖ ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin 5))‖ ^ 6)))) =
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp
  rw [hcongr]
  simp

private lemma targetKernelHat_sigma1_pos_t1 {ξ : EuclideanSpace ℝ (Fin 5)}
    (hξ : ‖ξ‖ < 1) :
    targetKernelHat0 4 1 3 1 ‖ξ‖ = kernelFactorA0 ξ ∧
      targetKernelHat1 4 1 3 1 ‖ξ‖ = kernelFactorA1 ξ := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    rw [norm_zero]
    have hdamp0 : dampSum 1 3 0 = 0 := by
      rw [dampSum_def]
      norm_num
    have hdisc0 : charDisc 4 1 3 0 = 0 := by
      rw [charDisc_def, hdamp0]
      norm_num
    constructor
    · rw [targetKernelHat0_def]
      split_ifs with h1 h2
      · linarith
      · linarith
      · dsimp only
        rw [hdamp0]
        simp [kernelFactorA0]
    · rw [targetKernelHat1_def]
      split_ifs with h1 h2
      · linarith
      · linarith
      · dsimp only
        rw [hdamp0, kernelFactorA1_zero]
        norm_num
  · set r := ‖ξ‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hξ0
    set z := r ^ 2
    have hz_pos : 0 < z := sq_pos_of_pos hr_pos
    have hz_lt : z < 1 := by
      dsimp [z, r]
      nlinarith
    have hr2 : r ^ (2 * (1 : ℝ)) = z := by
      rw [mul_one, Real.rpow_two]
    have hr6 : r ^ (2 * (3 : ℝ)) = z ^ 3 := by
      have h6 : (2 : ℝ) * 3 = ((6 : ℕ) : ℝ) := by norm_num
      rw [h6, Real.rpow_natCast]
      dsimp [z]
      ring
    have hr8 : r ^ (2 * (4 : ℝ)) = z ^ 4 := by
      have h8 : (2 : ℝ) * 4 = ((8 : ℕ) : ℝ) := by norm_num
      rw [h8, Real.rpow_natCast]
      dsimp [z]
      ring
    have hdamp : dampSum 1 3 r = z + z ^ 3 := by
      rw [dampSum_def, hr2, hr6]
    have hdiff_pos : 0 < z - z ^ 3 := by
      have hfac : z - z ^ 3 = z * (1 - z ^ 2) := by ring
      rw [hfac]
      exact mul_pos hz_pos (by nlinarith)
    have hdisc_eq : charDisc 4 1 3 r = (z - z ^ 3) ^ 2 := by
      rw [charDisc_def, hdamp, hr8]
      ring
    have hdisc_pos : 0 < charDisc 4 1 3 r := by
      rw [hdisc_eq]
      exact sq_pos_of_pos hdiff_pos
    have hsqrt : Real.sqrt (charDisc 4 1 3 r) = z - z ^ 3 := by
      rw [hdisc_eq, Real.sqrt_sq hdiff_pos.le]
    have hl1 : (-dampSum 1 3 r + Real.sqrt (charDisc 4 1 3 r)) / 2 = -z ^ 3 := by
      rw [hdamp, hsqrt]
      ring
    have hl2 : (-dampSum 1 3 r - Real.sqrt (charDisc 4 1 3 r)) / 2 = -z := by
      rw [hdamp, hsqrt]
      ring
    constructor
    · rw [targetKernelHat0_def]
      split_ifs
      dsimp only
      rw [hl1, hl2, hsqrt]
      simp only [mul_one, kernelFactorA0]
      have hz4 : r ^ 4 = z ^ 2 := by dsimp [z]; ring
      have hz6 : r ^ 6 = z ^ 3 := by dsimp [z]; ring
      change (-z ^ 3 * Real.exp (-z) - -z * Real.exp (-z ^ 3)) / (z - z ^ 3) =
        (Real.exp (-r ^ 6) - r ^ 4 * Real.exp (-z)) / (1 - r ^ 4)
      rw [hz4, hz6]
      have h1z2 : 1 - z ^ 2 ≠ 0 := by nlinarith
      field_simp [ne_of_gt hdiff_pos, h1z2]
      ring
    · rw [targetKernelHat1_def]
      split_ifs
      dsimp only
      rw [hl1, hl2, hsqrt, mul_one, mul_one, kernelFactorA1_eq_div hξ0 hξ]
      have hz6 : r ^ 6 = z ^ 3 := by dsimp [z]; ring
      change (Real.exp (-z ^ 3) - Real.exp (-z)) / (z - z ^ 3) =
        (Real.exp (-r ^ 6) - Real.exp (-z)) / (z - r ^ 6)
      rw [hz6]

/-- At $(\sigma, \sigma_1, \sigma_2) = (4, 1, 3)$, $n = 5$, $k = 0$, $s = 0$, and $t = 1$,
explicit Schwartz initial data $(u_0, u_1) \in \mathcal{D}_0$ exist with $P_1 = 1 \ne 0$ and
vanishing asymptotic residual in $L^2(\mathbb{R}^5)$. -/
theorem lowerEs2_1_t1_zero_residual :
    ∃ (u₀ : H^{(0 : ℝ)}(EuclideanSpace ℝ (Fin 5)))
      (u₁ : H^{max ((0 : ℝ) - 2 * 3) 0}(EuclideanSpace ℝ (Fin 5))),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion (le_rfl : (0 : ℝ) ≤ 0) u₀).toLp :
        EuclideanSpace ℝ (Fin 5) → ℂ) volume ∧
      Integrable
        ((BesselPotentialSpace.inclusion (le_max_right ((0 : ℝ) - 2 * 3) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin 5) → ℂ) volume ∧
      initialMomentum1 u₁ = 1 ∧
      initialMomentum1 u₁ ≠ 0 ∧
      0 < dataNorm 3 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ ∧
      errorFourierA 4 1 3 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ 1 =ᵐ[volume] 0 ∧
      eLpNorm (errorFourierA 4 1 3 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ 1) 2 volume = 0 := by
  let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin 5), ℂ) :=
    mulHalfBallBumpSchwartz (fun ξ ↦ -kernelFactorA1 ξ) contDiff_kernelFactorA1.neg.contDiffOn
  let ψ₁ : 𝓢(EuclideanSpace ℝ (Fin 5), ℂ) :=
    mulHalfBallBumpSchwartz kernelFactorA0 contDiffOn_kernelFactorA0
  have hψ₀_zero : ψ₀ 0 ≠ 0 := by
    simp [ψ₀, kernelFactorA1_zero, halfBallBump_zero]
  have hψ₁_zero : ψ₁ 0 = 1 := by
    simp [ψ₁, kernelFactorA0, halfBallBump_zero]
  have hψ₁_ne : ψ₁ 0 ≠ 0 := by
    rw [hψ₁_zero]
    exact one_ne_zero
  let u₀ := liftInvFourier (0 : ℝ) ψ₀
  let u₁ := liftInvFourier (max ((0 : ℝ) - 2 * 3) 0) ψ₁
  have hu₀_ne : u₀ ≠ 0 := liftInvFourier_ne_zero_of_ne_zero le_rfl hψ₀_zero
  have hu₁_ne : u₁ ≠ 0 :=
    liftInvFourier_ne_zero_of_ne_zero (le_max_right ((0 : ℝ) - 2 * 3) 0) hψ₁_ne
  have hae : errorFourierA 4 1 3 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ 1 =ᵐ[volume] 0 := by
    filter_upwards [fourier_toLp_liftInvFourier_ae (le_rfl : (0 : ℝ) ≤ 0) ψ₀,
      fourier_toLp_liftInvFourier_ae (le_max_right ((0 : ℝ) - 2 * 3) 0) ψ₁] with ξ hξ₀ hξ₁
    rw [errorFourierA_def, solFourier_def, asympProfileA0_zero, asympProfileA1_zero,
      hξ₀, hξ₁]
    simp only [Pi.zero_apply, Real.rpow_zero, ofReal_one, ofReal_zero, zero_mul, sub_zero,
      one_mul, ψ₀, ψ₁, mulHalfBallBumpSchwartz_apply]
    by_cases hlt : ‖ξ‖ < 1 / 2
    · obtain ⟨hK0, hK1⟩ := targetKernelHat_sigma1_pos_t1 (by linarith : ‖ξ‖ < 1)
      rw [hK0, hK1]
      push_cast
      ring
    · push Not at hlt
      rw [halfBallBump_eq_zero_of_le_norm hlt]
      simp
  refine ⟨u₀, u₁, hu₀_ne, hu₁_ne, integrable_liftInvFourier le_rfl ψ₀,
    integrable_liftInvFourier (le_max_right ((0 : ℝ) - 2 * 3) 0) ψ₁,
    (initialMomentum1_liftInvFourier ψ₁).trans hψ₁_zero, ?_, ?_, hae, ?_⟩
  · rw [initialMomentum1_liftInvFourier ψ₁, hψ₁_zero]
    exact one_ne_zero
  · rw [dataNorm_def]
    have hnorm₀ : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    have hnorm₁ : 0 ≤ ‖u₁‖ := norm_nonneg u₁
    have hint₀ : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion (le_rfl : (0 : ℝ) ≤ 0) u₀).toLp :
        EuclideanSpace ℝ (Fin 5) → ℂ) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hint₁ : 0 ≤ ∫ x,
        ‖((BesselPotentialSpace.inclusion (le_max_right ((0 : ℝ) - 2 * 3) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin 5) → ℂ) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  · rw [eLpNorm_congr_ae hae, eLpNorm_zero]

/-- Concrete $t = 1$ disproof of a uniform $[1, \infty)$ lower bound for `errorFourierA` at
$(n, \sigma, \sigma_1, \sigma_2, k, s) = (5, 4, 1, 3, 0, 0)$. -/
theorem lowerEs2_1_t1_counterexample_concrete :
    ∃ (u₀ : H^{(0 : ℝ)}(EuclideanSpace ℝ (Fin 5)))
      (u₁ : H^{max ((0 : ℝ) - 2 * 3) 0}(EuclideanSpace ℝ (Fin 5))),
      Integrable ((BesselPotentialSpace.inclusion (le_rfl : (0 : ℝ) ≤ 0) u₀).toLp :
        EuclideanSpace ℝ (Fin 5) → ℂ) volume ∧
      Integrable
        ((BesselPotentialSpace.inclusion (le_max_right ((0 : ℝ) - 2 * 3) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin 5) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧
      ¬ ∃ C₁ > (0 : ℝ), ∀ t ≥ (1 : ℝ),
        (eLpNorm (errorFourierA 4 1 3 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ t) 2 volume).toReal ≥
          C₁ * (1 + t) ^ (-(5 : ℝ) / (4 * (4 - 1)) - 0 / (2 * (4 - 1)) +
            1 / (4 - 1) - 0 * (deltaExp 4 1 3 / (4 - 1))) := by
  obtain ⟨u₀, u₁, _, _, hi₀, hi₁, _, hm, _, _, hnorm⟩ := lowerEs2_1_t1_zero_residual
  refine ⟨u₀, u₁, hi₀, hi₁, hm, ?_⟩
  rintro ⟨C₁, hC₁, hbound⟩
  have h1 := hbound 1 le_rfl
  rw [hnorm, ENNReal.toReal_zero] at h1
  have hpos : 0 < C₁ * (1 + (1 : ℝ)) ^ (-(5 : ℝ) / (4 * (4 - 1)) - 0 / (2 * (4 - 1)) +
      1 / (4 - 1) - 0 * (deltaExp 4 1 3 / (4 - 1))) :=
    mul_pos hC₁ (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

/-- Disproof of the literal `∀ t ≥ 1` quantification of the $\sigma_1 > 0$ lower bound under all
standing and local hypotheses. -/
theorem lowerEs2_1_t1_counterexample :
    ∃ (n : ℕ) (σ σ₁ σ₂ s : ℝ) (hs : 0 ≤ s) (k : ℕ)
      (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ σ ∧ 0 < σ₁ ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      4 * σ₁ < (n : ℝ) ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧
      ¬ ∃ C₁ > (0 : ℝ), ∀ t ≥ (1 : ℝ),
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≥
          C₁ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) +
            σ₁ / (σ - σ₁) - (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) := by
  obtain ⟨u₀, u₁, hi₀, hi₁, hm, hnot⟩ := lowerEs2_1_t1_counterexample_concrete
  refine ⟨5, 4, 1, 3, 0, le_rfl, 0, u₀, u₁, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hi₀, hi₁, hm, ?_⟩
  simpa using hnot

end

end

end Papers.arxiv_2409_04287
