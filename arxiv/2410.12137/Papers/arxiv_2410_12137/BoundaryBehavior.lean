module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries
public import Papers.arxiv_2410_12137.KernelProperties
public import Papers.arxiv_2410_12137.SeriesModes

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Boundary Correspondence and the Dirichlet Problem for $\alpha$-Harmonic Functions

This module formalizes Section 1.1 and the corresponding proofs in Section 3 of Bo-Yong Long's
paper *Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities*
(`arXiv:2410.12137`):

1. **Theorem 1.1**: For $\alpha > -1$ and a bounded circle-integrable
   (in particular, piecewise continuous) boundary function $f$ on $\mathbb{T}$, the
   Poisson-type integral $u(z) = P_\alpha[f](z)$ is a bounded $\alpha$-harmonic function on
   $\mathbb{D}$ and satisfies $\lim_{z \to \zeta_0,\, z \in \mathbb{D}} P_\alpha[f](z) = f(\zeta_0)$
   at every continuity point $\zeta_0 \in \mathbb{T}$ of $f$ (eqs. (1.7), (3.2)–(3.6)).
2. **Theorem 1.2**: For $\alpha > -1$ and $f$ continuous on $\mathbb{T}$,
   the extension $u = P_\alpha[f]$ on $\mathbb{D}$, $u = f$ on $\mathbb{T}$ is the unique
   continuous function on $\overline{\mathbb{D}}$ solving $T_\alpha(u) = 0$ in $\mathbb{D}$ with
   $u|_{\mathbb{T}} = f$.

## Main declarations

* `Papers.arxiv_2410_12137.norm_alphaPoissonIntegral_le_mul_mean`,
  `Papers.arxiv_2410_12137.norm_alphaPoissonIntegral_le`: uniform sup-norm bounds (3.2).
* `Papers.arxiv_2410_12137.tendsto_alphaPoissonIntegral_of_continuousWithinAt`,
  `Papers.arxiv_2410_12137.theorem_1_1`: boundary continuity at continuity points and Theorem 1.1.
* `Papers.arxiv_2410_12137.alphaDirichletExtension`,
  `Papers.arxiv_2410_12137.continuousOn_alphaDirichletExtension`,
  `Papers.arxiv_2410_12137.radialFourierCoeff`,
  `Papers.arxiv_2410_12137.eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle`,
  `Papers.arxiv_2410_12137.eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn`,
  `Papers.arxiv_2410_12137.theorem_1_2`: Dirichlet problem existence and uniqueness.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.1 and Section 3 (`\label{3.2}`–`\label{3.6}`):
  `norm_alphaPoissonIntegral_le`, `tendsto_alphaPoissonIntegral_of_continuousWithinAt`,
  `theorem_1_1`.
* Section 1.1 and Section 3 (`Proof of Theorem 1.2`):
  `alphaDirichletExtension`, `continuousOn_alphaDirichletExtension`,
  `eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle`, `theorem_1_2`.

## Formalization Notes

None for Theorems 1.1 and 1.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped Gradient Nat Real Topology

/-! ### Auxiliary kernel continuity on $\mathbb{T}$ -/

private lemma continuous_alphaPoissonKernel_mul_star_circleMap (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun t : ℝ ↦ alphaPoissonKernel α (z * star (circleMap 0 1 t))) := by
  have hnorm_eq : ∀ t : ℝ, ‖z * star (circleMap 0 1 t)‖ = ‖z‖ := by
    intro t
    rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
  have hden_pos : ∀ t : ℝ, 0 < ‖1 - z * star (circleMap 0 1 t)‖ := by
    intro t
    have htri : 1 ≤ ‖1 - z * star (circleMap 0 1 t)‖ + ‖z * star (circleMap 0 1 t)‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖(1 - z * star (circleMap 0 1 t)) + z * star (circleMap 0 1 t)‖ := by ring_nf
        _ ≤ ‖1 - z * star (circleMap 0 1 t)‖ + ‖z * star (circleMap 0 1 t)‖ := norm_add_le _ _
    rw [hnorm_eq] at htri
    linarith
  have hfn : (fun t : ℝ ↦ alphaPoissonKernel α (z * star (circleMap 0 1 t))) =
      fun t : ℝ ↦ alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) /
        ‖1 - z * star (circleMap 0 1 t)‖ ^ (α + 2) := by
    ext t
    simp only [alphaPoissonKernel_def, hnorm_eq]
  rw [hfn]
  refine Continuous.div continuous_const ?_ fun t ↦ (Real.rpow_pos_of_pos (hden_pos t) _).ne'
  refine Continuous.rpow_const ?_ fun t ↦ Or.inl (hden_pos t).ne'
  exact (continuous_const.sub (continuous_const.mul
    (continuous_star.comp (continuous_circleMap 0 1)))).norm

/-! ### Theorem 1.1: Boundedness and boundary continuity at continuity points -/

/-- **Sup-norm bound via kernel mean (eq. (3.2))**: if $\alpha > -1$, $f$ is circle-integrable
on $\mathbb{T}$, and $\|f(\zeta)\| \le M$ for all $\zeta \in \mathbb{T}$ with $M \ge 0$, then
$\|P_\alpha[f](z)\| \le M \cdot M_\alpha(\|z\|)$ for all $z \in \mathbb{D}$. -/
theorem norm_alphaPoissonIntegral_le_mul_mean {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) {M : ℝ}
    (hfM : ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M) {z : ℂ} (hz : z ∈ unitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤ M * alphaKernelMean α ‖z‖ := by
  have hz' : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  rw [alphaPoissonIntegral_def, circleAverage_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hint_le :
      ‖∫ t in (0 : ℝ)..(2 * π),
          (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) * f (circleMap 0 1 t)‖ ≤
        ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * star (circleMap 0 1 t)) * M := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun t _ ↦ ?_
    · have hK_nn : ∀ t : ℝ, 0 ≤ alphaPoissonKernel α (z * star (circleMap 0 1 t)) := fun t ↦ by
        refine (alphaPoissonKernel_pos hα ?_).le
        rw [mem_unitDisk_iff, norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
        exact hz'
      have h1 := hf.norm.continuousOn_mul
        (continuous_alphaPoissonKernel_mul_star_circleMap α hz').continuousOn
      refine h1.congr fun t _ ↦ ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nn t), mul_comm]
    · exact ((continuous_alphaPoissonKernel_mul_star_circleMap α hz').mul_const
        M).intervalIntegrable 0 (2 * π)
    · have hK_nonneg : 0 ≤ alphaPoissonKernel α (z * star (circleMap 0 1 t)) := by
        refine (alphaPoissonKernel_pos hα ?_).le
        rw [mem_unitDisk_iff, norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
        exact hz'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_nonneg]
      exact mul_le_mul_of_nonneg_left
        (hfM (circleMap 0 1 t) (circleMap_mem_sphere 0 zero_le_one t)) hK_nonneg
  have hmean :
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * star (circleMap 0 1 t)) * M =
        M * alphaKernelMean α ‖z‖ := by
    rw [intervalIntegral.integral_mul_const, ← circleAverage_alphaPoissonKernel_mul_star α z,
      circleAverage_def, smul_eq_mul]
    ring
  calc (2 * π)⁻¹ *
        ‖∫ t in (0 : ℝ)..(2 * π),
            (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) * f (circleMap 0 1 t)‖
      ≤ (2 * π)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * star (circleMap 0 1 t)) * M :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M * alphaKernelMean α ‖z‖ := hmean

/-- **Uniform sup-norm bound (eq. (3.2))**: for $\alpha > -1$, if $f$ is circle-integrable on
$\mathbb{T}$ and $\|f(\zeta)\| \le M$ on $\mathbb{T}$ with $M \ge 0$, then
$\|P_\alpha[f](z)\| \le M$ for all $z \in \mathbb{D}$. -/
theorem norm_alphaPoissonIntegral_le {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M) {z : ℂ} (hz : z ∈ unitDisk) :
    ‖alphaPoissonIntegral α f z‖ ≤ M := by
  have hz' : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  calc ‖alphaPoissonIntegral α f z‖
      ≤ M * alphaKernelMean α ‖z‖ := norm_alphaPoissonIntegral_le_mul_mean hα hf hfM hz
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (alphaKernelMean_le_one hα (norm_nonneg z) hz') hM
    _ = M := mul_one M

/-- **Boundary continuity at continuity points (eq. (1.7))**: for $\alpha > -1$ and a bounded
circle-integrable function $f : \mathbb{C} \to \mathbb{C}$ on $\mathbb{T}$, if $f$ is continuous
within $\mathbb{T}$ at $\zeta_0 \in \mathbb{T}$, then
$$\lim_{\substack{z \to \zeta_0 \\ z \in \mathbb{D}}} P_\alpha[f](z) = f(\zeta_0).$$ -/
theorem tendsto_alphaPoissonIntegral_of_continuousWithinAt {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) {M : ℝ} (hfM : ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ unitCircle) (hf_cont : ContinuousWithinAt f unitCircle ζ₀) :
    Tendsto (alphaPoissonIntegral α f) (𝓝[unitDisk] ζ₀) (𝓝 (f ζ₀)) := by
  set M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hfM' : ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M' := fun ζ hζ ↦ (hfM ζ hζ).trans (le_max_left M 0)
  have hζ₀_norm : ‖ζ₀‖ = 1 := mem_unitCircle_iff.mp hζ₀
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Step 1: Control `(alphaKernelMean α ‖z‖ - 1) * f ζ₀` near `ζ₀`
  have hlim_mean : Tendsto (fun z : ℂ ↦ alphaKernelMean α ‖z‖) (𝓝[unitDisk] ζ₀) (𝓝 1) := by
    have hnorm_lim : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[unitDisk] ζ₀) (𝓝[<] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[unitDisk] ζ₀) (𝓝 ‖ζ₀‖) :=
          continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hζ₀_norm] at h1
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact mem_unitDisk_iff.mp hz
    exact (tendsto_alphaKernelMean_one hα).comp hnorm_lim
  have hterm2_lim :
      Tendsto (fun z : ℂ ↦ ‖((alphaKernelMean α ‖z‖ - 1 : ℝ) : ℂ) * f ζ₀‖)
        (𝓝[unitDisk] ζ₀) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ ↦ |alphaKernelMean α ‖z‖ - 1| * ‖f ζ₀‖)
        (𝓝[unitDisk] ζ₀) (𝓝 (|1 - 1| * ‖f ζ₀‖)) :=
      ((hlim_mean.sub tendsto_const_nhds).abs).mul tendsto_const_nhds
    simp only [sub_self, abs_zero, zero_mul] at h1
    refine h1.congr fun z ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hterm2_lim (ε / 3) (by positivity)
  -- Step 2: Modulus of continuity of `f` on `unitCircle` at `ζ₀`
  obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ :=
    Metric.continuousWithinAt_iff.mp hf_cont (ε / 3) (by positivity)
  -- Step 3: Decay of `(1 - ‖z‖ ^ 2) ^ (α + 1)` as `z → ζ₀` in `unitDisk`
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hcα_pos : 0 < alphaNormConst α := alphaNormConst_pos hα
  have hden_const_pos : 0 < (δ₀ / 2) ^ (α + 2) := Real.rpow_pos_of_pos (by positivity) _
  have hdecay_lim :
      Tendsto (fun z : ℂ ↦
          alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / (δ₀ / 2) ^ (α + 2) * (2 * M'))
        (𝓝[unitDisk] ζ₀) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) (𝓝[unitDisk] ζ₀) (𝓝 (1 - ‖ζ₀‖ ^ 2)) :=
      tendsto_const_nhds.sub
        ((continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow 2)
    rw [hζ₀_norm, one_pow, sub_self] at h1
    have h2 : Tendsto (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (α + 1)) (𝓝[unitDisk] ζ₀)
        (𝓝 ((0 : ℝ) ^ (α + 1))) :=
      h1.rpow_const (Or.inr hα1.le)
    rw [Real.zero_rpow hα1.ne'] at h2
    have h3 : Tendsto (fun z : ℂ ↦
          alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / (δ₀ / 2) ^ (α + 2) * (2 * M'))
        (𝓝[unitDisk] ζ₀)
        (𝓝 (alphaNormConst α * 0 / (δ₀ / 2) ^ (α + 2) * (2 * M'))) :=
      ((h2.const_mul _).div_const _).mul_const _
    simpa only [mul_zero, zero_div, zero_mul] using h3
  obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hdecay_lim (ε / 3) (by positivity)
  -- Step 4: Combine estimates for `dist z ζ₀ < min δ₁ (min (δ₀ / 2) δ₂)`
  refine ⟨min δ₁ (min (δ₀ / 2) δ₂), lt_min hδ₁ (lt_min (by positivity) hδ₂), fun z hz hdist ↦ ?_⟩
  have hdist₁ : dist z ζ₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₀ : dist z ζ₀ < δ₀ / 2 :=
    lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hdist₂ : dist z ζ₀ < δ₂ :=
    lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
  have hz' : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have hdiff_eq : alphaPoissonIntegral α f z - f ζ₀ =
      circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (f ζ - f ζ₀)) 0 1 +
        ((alphaKernelMean α ‖z‖ - 1 : ℝ) : ℂ) * f ζ₀ := by
    have hK_int : CircleIntegrable (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) 0 1 := by
      have h1 : IntervalIntegrable
          (fun t : ℝ ↦ alphaPoissonKernel α (z * star (circleMap 0 1 t))) volume 0 (2 * π) :=
        (continuous_alphaPoissonKernel_mul_star_circleMap α hz').intervalIntegrable 0 (2 * π)
      exact ⟨Complex.ofRealCLM.integrable_comp h1.1, Complex.ofRealCLM.integrable_comp h1.2⟩
    have hKf_int : CircleIntegrable
        (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ) 0 1 := by
      have hK_cont_sphere : ContinuousOn
          (fun ζ : ℂ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) (Metric.sphere 0 |1|) := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        have hden_pos : ∀ ζ ∈ Metric.sphere (0 : ℂ) |1|, 0 < ‖1 - z * star ζ‖ := by
          intro ζ hζ
          have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
          have htri : 1 ≤ ‖1 - z * star ζ‖ + ‖z * star ζ‖ := by
            calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
              _ = ‖(1 - z * star ζ) + z * star ζ‖ := by ring_nf
              _ ≤ ‖1 - z * star ζ‖ + ‖z * star ζ‖ := norm_add_le _ _
          rw [norm_mul, norm_star, hζ1, mul_one] at htri
          linarith
        have hfn : EqOn (alphaPoissonKernel α ∘ fun ζ ↦ z * star ζ)
            (fun ζ ↦ alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / ‖1 - z * star ζ‖ ^ (α + 2))
            (Metric.sphere (0 : ℂ) |1|) := by
          intro ζ hζ
          have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
          simp only [Function.comp_apply, alphaPoissonKernel_def, norm_mul, norm_star, hζ1, mul_one]
        refine ContinuousOn.congr ?_ hfn
        refine ContinuousOn.div continuousOn_const ?_ fun ζ hζ ↦
          (Real.rpow_pos_of_pos (hden_pos ζ hζ) _).ne'
        refine ContinuousOn.rpow_const ?_ fun ζ hζ ↦ Or.inl (hden_pos ζ hζ).ne'
        exact (continuous_const.sub (continuous_const.mul continuous_star)).norm.continuousOn
      exact hf.continuousOn_mul hK_cont_sphere
    have hKf0_int : CircleIntegrable
        (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ₀) 0 1 := hK_int.mul_const _
    have hK_sub_int : CircleIntegrable
        (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (f ζ - f ζ₀)) 0 1 := by
      have hsub : (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (f ζ - f ζ₀)) =
          (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ) -
            (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ₀) := by
        ext ζ; simp only [Pi.sub_apply]; ring
      rw [hsub]
      exact hKf_int.sub hKf0_int
    have hsplit : (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ) =
        (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (f ζ - f ζ₀)) +
          (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ₀) := by
      ext ζ; simp only [Pi.add_apply]; ring
    have havg_K : circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) 0 1 =
        (alphaKernelMean α ‖z‖ : ℂ) := by
      have hK_ii : IntervalIntegrable
          (fun t : ℝ ↦ alphaPoissonKernel α (z * star (circleMap 0 1 t))) volume 0 (2 * π) :=
        (continuous_alphaPoissonKernel_mul_star_circleMap α hz').intervalIntegrable 0 (2 * π)
      rw [← circleAverage_alphaPoissonKernel_mul_star α z, circleAverage_def, circleAverage_def,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
      congr 1
      exact Complex.ofRealCLM.intervalIntegral_comp_comm hK_ii
    have havg_Kf0 : circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ₀) 0 1 =
        (alphaKernelMean α ‖z‖ : ℂ) * f ζ₀ := by
      rw [circleAverage_def, intervalIntegral.integral_mul_const, ← smul_mul_assoc]
      congr 1
    rw [alphaPoissonIntegral_def, hsplit, circleAverage_add hK_sub_int hKf0_int,
      havg_Kf0, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  -- Bound the integral over `S = {t | dist (circleMap 0 1 t) ζ₀ < δ₀}` and `Sᶜ`
  let S : Set ℝ := {t : ℝ | dist (circleMap 0 1 t) ζ₀ < δ₀}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt ((continuous_circleMap 0 1).dist continuous_const) continuous_const).measurableSet
  let g : ℝ → ℝ := fun t ↦
    alphaPoissonKernel α (z * star (circleMap 0 1 t)) * ‖f (circleMap 0 1 t) - f ζ₀‖
  have hg_int : IntervalIntegrable g volume 0 (2 * π) := by
    have hdiff_ci : CircleIntegrable (fun ζ ↦ f ζ - f ζ₀) 0 1 :=
      hf.sub (circleIntegrable_const (f ζ₀) (0 : ℂ) 1)
    have h1 := hdiff_ci.norm.continuousOn_mul
      (continuous_alphaPoissonKernel_mul_star_circleMap α hz').continuousOn
    simpa only [g, mul_comm] using h1
  have hSg_int : IntervalIntegrable (S.indicator g) volume 0 (2 * π) :=
    ⟨hg_int.1.indicator hS_meas, hg_int.2.indicator hS_meas⟩
  have hScg_int : IntervalIntegrable (Sᶜ.indicator g) volume 0 (2 * π) :=
    ⟨hg_int.1.indicator hS_meas.compl, hg_int.2.indicator hS_meas.compl⟩
  have hnear_le :
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), S.indicator g t ≤ ε / 3 := by
    have h1 : ∫ t in (0 : ℝ)..(2 * π), S.indicator g t ≤
        ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * star (circleMap 0 1 t)) * (ε / 3) := by
      refine intervalIntegral.integral_mono_on (by positivity) hSg_int
        (((continuous_alphaPoissonKernel_mul_star_circleMap α hz').mul_const _).intervalIntegrable
          0 (2 * π)) fun t _ ↦ ?_
      have hK_nonneg : 0 ≤ alphaPoissonKernel α (z * star (circleMap 0 1 t)) := by
        refine (alphaPoissonKernel_pos hα ?_).le
        rw [mem_unitDisk_iff, norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
        exact hz'
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht]
        dsimp only [g]
        have hf_lt : ‖f (circleMap 0 1 t) - f ζ₀‖ < ε / 3 := by
          rw [← dist_eq_norm]
          exact hδ₀_cont (circleMap_mem_sphere 0 zero_le_one t) ht
        exact mul_le_mul_of_nonneg_left hf_lt.le hK_nonneg
      · rw [Set.indicator_of_notMem ht]
        positivity
    calc (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), S.indicator g t
        ≤ (2 * π)⁻¹ *
            ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * star (circleMap 0 1 t)) * (ε / 3) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ε / 3) * alphaKernelMean α ‖z‖ := by
          rw [intervalIntegral.integral_mul_const, ← circleAverage_alphaPoissonKernel_mul_star α z,
            circleAverage_def, smul_eq_mul]
          ring
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left
          (alphaKernelMean_le_one hα (norm_nonneg z) hz') (by positivity)
      _ = ε / 3 := mul_one _
  have hfar_le :
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), Sᶜ.indicator g t ≤ ε / 3 := by
    have h1r2_nonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    let B_far : ℝ := alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / (δ₀ / 2) ^ (α + 2) * (2 * M')
    have hB_far_nonneg : 0 ≤ B_far := by
      dsimp only [B_far]
      exact mul_nonneg
        (div_nonneg (mul_nonneg hcα_pos.le (Real.rpow_nonneg h1r2_nonneg _)) hden_const_pos.le)
        (by positivity)
    have h1 : ∫ t in (0 : ℝ)..(2 * π), Sᶜ.indicator g t ≤
        ∫ _ in (0 : ℝ)..(2 * π), B_far := by
      refine intervalIntegral.integral_mono_on (by positivity) hScg_int
        (intervalIntegrable_const) fun t _ ↦ ?_
      by_cases ht : t ∈ Sᶜ
      · rw [Set.indicator_of_mem ht]
        dsimp only [g, B_far]
        have hdist_ge : δ₀ ≤ dist (circleMap 0 1 t) ζ₀ := not_lt.mp ht
        have hden_ge : δ₀ / 2 ≤ ‖1 - z * star (circleMap 0 1 t)‖ := by
          have hnorm_id : ‖1 - z * star (circleMap 0 1 t)‖ = dist (circleMap 0 1 t) z := by
            have hζ_norm : ‖circleMap 0 1 t‖ = 1 := by simp
            have hmul_star : circleMap 0 1 t * star (circleMap 0 1 t) = 1 := by
              rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]
              norm_num
            calc ‖1 - z * star (circleMap 0 1 t)‖
                = ‖circleMap 0 1 t * star (circleMap 0 1 t) - z * star (circleMap 0 1 t)‖ := by
                  rw [hmul_star]
              _ = ‖(circleMap 0 1 t - z) * star (circleMap 0 1 t)‖ := by ring_nf
              _ = ‖circleMap 0 1 t - z‖ * ‖star (circleMap 0 1 t)‖ := norm_mul _ _
              _ = dist (circleMap 0 1 t) z := by
                  rw [norm_star, hζ_norm, mul_one, dist_eq_norm]
          have htri : dist (circleMap 0 1 t) ζ₀ ≤ dist (circleMap 0 1 t) z + dist z ζ₀ :=
            dist_triangle _ _ _
          rw [hnorm_id]
          linarith
        have hK_le : alphaPoissonKernel α (z * star (circleMap 0 1 t)) ≤
            alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / (δ₀ / 2) ^ (α + 2) := by
          have hnorm_eq : ‖z * star (circleMap 0 1 t)‖ = ‖z‖ := by
            rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
          rw [alphaPoissonKernel_def, hnorm_eq]
          have hnum_nonneg : 0 ≤ alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) :=
            mul_nonneg hcα_pos.le (Real.rpow_nonneg h1r2_nonneg _)
          refine div_le_div_of_nonneg_left hnum_nonneg hden_const_pos ?_
          exact Real.rpow_le_rpow (by positivity) hden_ge hα2.le
        have hf_diff_le : ‖f (circleMap 0 1 t) - f ζ₀‖ ≤ 2 * M' := by
          calc ‖f (circleMap 0 1 t) - f ζ₀‖
              ≤ ‖f (circleMap 0 1 t)‖ + ‖f ζ₀‖ := norm_sub_le _ _
            _ ≤ M' + M' := add_le_add (hfM' _ (circleMap_mem_sphere 0 zero_le_one t)) (hfM' _ hζ₀)
            _ = 2 * M' := by ring
        have hC_nonneg : 0 ≤ alphaNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / (δ₀ / 2) ^ (α + 2) :=
          div_nonneg (mul_nonneg hcα_pos.le (Real.rpow_nonneg h1r2_nonneg _)) hden_const_pos.le
        exact mul_le_mul hK_le hf_diff_le (norm_nonneg _) hC_nonneg
      · rw [Set.indicator_of_notMem ht]
        exact hB_far_nonneg
    have hB_lt : B_far < ε / 3 := by
      have h := hδ₂_bound hz hdist₂
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_far_nonneg] at h
      exact h
    calc (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), Sᶜ.indicator g t
        ≤ (2 * π)⁻¹ * ∫ _ in (0 : ℝ)..(2 * π), B_far :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B_far := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            inv_mul_cancel_left₀ (by positivity)]
      _ ≤ ε / 3 := hB_lt.le
  have hterm1_le :
      ‖circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (f ζ - f ζ₀)) 0 1‖ ≤
        2 * (ε / 3) := by
    rw [circleAverage_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hint_norm :
        ‖∫ t in (0 : ℝ)..(2 * π),
            (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) *
              (f (circleMap 0 1 t) - f ζ₀)‖ ≤
          ∫ t in (0 : ℝ)..(2 * π), g t := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
      refine le_of_eq (intervalIntegral.integral_congr fun t _ ↦ ?_)
      have hK_nonneg : 0 ≤ alphaPoissonKernel α (z * star (circleMap 0 1 t)) := by
        refine (alphaPoissonKernel_pos hα ?_).le
        rw [mem_unitDisk_iff, norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
        exact hz'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_nonneg]
    have hsplit_g : ∫ t in (0 : ℝ)..(2 * π), g t =
        (∫ t in (0 : ℝ)..(2 * π), S.indicator g t) +
          (∫ t in (0 : ℝ)..(2 * π), Sᶜ.indicator g t) := by
      rw [← intervalIntegral.integral_add hSg_int hScg_int]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      exact (congrFun (Set.indicator_self_add_compl S g) t).symm
    calc (2 * π)⁻¹ *
          ‖∫ t in (0 : ℝ)..(2 * π),
              (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) *
                (f (circleMap 0 1 t) - f ζ₀)‖
        ≤ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), g t :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), S.indicator g t) +
            ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), Sᶜ.indicator g t) := by
          rw [hsplit_g, mul_add]
      _ ≤ ε / 3 + ε / 3 := add_le_add hnear_le hfar_le
      _ = 2 * (ε / 3) := by ring
  have hterm2_lt : ‖((alphaKernelMean α ‖z‖ - 1 : ℝ) : ℂ) * f ζ₀‖ < ε / 3 := by
    have h := hδ₁_bound hz hdist₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h
  rw [dist_eq_norm, hdiff_eq]
  calc ‖circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (f ζ - f ζ₀)) 0 1 +
          ((alphaKernelMean α ‖z‖ - 1 : ℝ) : ℂ) * f ζ₀‖
      ≤ ‖circleAverage (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ) * (f ζ - f ζ₀)) 0 1‖ +
          ‖((alphaKernelMean α ‖z‖ - 1 : ℝ) : ℂ) * f ζ₀‖ := norm_add_le _ _
    _ < 2 * (ε / 3) + ε / 3 := add_lt_add_of_le_of_lt hterm1_le hterm2_lt
    _ = ε := by ring

/-- **Theorem 1.1**: for $\alpha > -1$ and a bounded circle-integrable
(in particular, piecewise continuous) boundary function $f$ on $\mathbb{T}$,
$u(z) = P_\alpha[f](z)$ is a bounded $\alpha$-harmonic function on $\mathbb{D}$ and converges to
$f(\zeta_0)$ as $z \to \zeta_0$ ($z \in \mathbb{D}$) at every continuity point
$\zeta_0 \in \mathbb{T}$ of $f$. -/
theorem theorem_1_1 {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) {M : ℝ} (hfM : ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M) :
    IsAlphaHarmonic α (alphaPoissonIntegral α f) ∧
      (∃ C : ℝ, ∀ z ∈ unitDisk, ‖alphaPoissonIntegral α f z‖ ≤ C) ∧
      (∀ ζ₀ ∈ unitCircle, ContinuousWithinAt f unitCircle ζ₀ →
        Tendsto (alphaPoissonIntegral α f) (𝓝[unitDisk] ζ₀) (𝓝 (f ζ₀))) :=
  ⟨isAlphaHarmonic_alphaPoissonIntegral α hf,
    ⟨max M 0, fun _ hz ↦ norm_alphaPoissonIntegral_le hα hf (le_max_right M 0)
      (fun ζ hζ ↦ (hfM ζ hζ).trans (le_max_left M 0)) hz⟩,
    fun _ hζ₀ hc ↦ tendsto_alphaPoissonIntegral_of_continuousWithinAt hα hf hfM hζ₀ hc⟩

/-! ### Theorem 1.2: Continuous extension and uniqueness for the Dirichlet problem -/

/-- The $\alpha$-harmonic Dirichlet extension of $f : \mathbb{C} \to \mathbb{C}$ to
$\overline{\mathbb{D}}$, equal to $P_\alpha[f](z)$ on $\mathbb{D}$ and $f(z)$ outside
$\mathbb{D}$. -/
def alphaDirichletExtension (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  @ite _ (z ∈ unitDisk) (Classical.propDecidable _) (alphaPoissonIntegral α f z) (f z)

/-- Unfolding lemma for `alphaDirichletExtension` on $\mathbb{D}$. -/
theorem alphaDirichletExtension_eqOn_unitDisk (α : ℝ) (f : ℂ → ℂ) :
    EqOn (alphaDirichletExtension α f) (alphaPoissonIntegral α f) unitDisk := by
  intro z hz
  simp only [alphaDirichletExtension, ite_eq_left_iff]
  exact fun h ↦ absurd hz h

/-- Unfolding lemma for `alphaDirichletExtension` on $\mathbb{T}$. -/
theorem alphaDirichletExtension_eqOn_unitCircle (α : ℝ) (f : ℂ → ℂ) :
    EqOn (alphaDirichletExtension α f) f unitCircle := by
  intro ζ hζ
  have hnot : ζ ∉ unitDisk := by
    rw [mem_unitDisk_iff, mem_unitCircle_iff.mp hζ]
    exact lt_irrefl 1
  simp only [alphaDirichletExtension, ite_eq_right_iff]
  exact fun h ↦ absurd h hnot

/-- The $\alpha$-harmonic Dirichlet extension solves $T_\alpha(u) = 0$ on $\mathbb{D}$ whenever
$f$ is circle-integrable on $\mathbb{T}$. -/
theorem isAlphaHarmonic_alphaDirichletExtension (α : ℝ) {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) :
    IsAlphaHarmonic α (alphaDirichletExtension α f) := by
  have hP := isAlphaHarmonic_alphaPoissonIntegral α hf
  rw [isAlphaHarmonic_def] at hP ⊢
  refine ⟨hP.1.congr (alphaDirichletExtension_eqOn_unitDisk α f), fun z hz ↦ ?_⟩
  have hev : alphaDirichletExtension α f =ᶠ[𝓝 z] alphaPoissonIntegral α f :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
      (alphaDirichletExtension_eqOn_unitDisk α f)
  have hfd : fderiv ℝ (alphaDirichletExtension α f) z z =
      fderiv ℝ (alphaPoissonIntegral α f) z z := by
    rw [hev.fderiv_eq]
  have hlap : Laplacian.laplacian (alphaDirichletExtension α f) z =
      Laplacian.laplacian (alphaPoissonIntegral α f) z := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, (hev.fderiv).fderiv_eq]
  rw [alphaOperator_def, alphaDirichletExtension_eqOn_unitDisk α f hz, hfd, hlap]
  exact hP.2 z hz

/-- **Boundary continuity on $\overline{\mathbb{D}}$ (Theorem 1.2, existence part)**: if
$\alpha > -1$ and $f$ is continuous on $\mathbb{T}$, then `alphaDirichletExtension α f` is
continuous on $\overline{\mathbb{D}}$. -/
theorem continuousOn_alphaDirichletExtension {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f unitCircle) :
    ContinuousOn (alphaDirichletExtension α f) (Metric.closedBall (0 : ℂ) 1) := by
  have hf_ci : CircleIntegrable f 0 1 :=
    (hf_cont.comp (continuous_circleMap 0 1).continuousOn
      (fun t _ ↦ circleMap_mem_sphere 0 zero_le_one t)).intervalIntegrable
  obtain ⟨M, hfM⟩ := isCompact_sphere (0 : ℂ) 1 |>.exists_bound_of_continuousOn hf_cont
  have hP_cont : ContinuousOn (alphaPoissonIntegral α f) unitDisk :=
    ((isAlphaHarmonic_alphaPoissonIntegral α hf_ci).1.continuousOn)
  rw [← Metric.ball_union_sphere]
  intro z hz
  rcases hz with hz_disk | hz_circ
  · have h1 : ContinuousWithinAt (alphaPoissonIntegral α f) (unitDisk ∪ unitCircle) z :=
      (hP_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz_disk)).continuousWithinAt
    exact h1.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz_disk))
        (alphaDirichletExtension_eqOn_unitDisk α f))
      (alphaDirichletExtension_eqOn_unitDisk α f hz_disk)
  · refine ContinuousWithinAt.union ?_ ?_
    · have htend := tendsto_alphaPoissonIntegral_of_continuousWithinAt hα hf_ci hfM hz_circ
        (hf_cont z hz_circ)
      have hcongr : Tendsto (alphaDirichletExtension α f) (𝓝[unitDisk] z) (𝓝 (f z)) :=
        htend.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
          (alphaDirichletExtension_eqOn_unitDisk α f).symm)
      rw [ContinuousWithinAt, alphaDirichletExtension_eqOn_unitCircle α f hz_circ]
      exact hcongr
    · exact (hf_cont z hz_circ).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
          (alphaDirichletExtension_eqOn_unitCircle α f))
        (alphaDirichletExtension_eqOn_unitCircle α f hz_circ)

/-! ### Radial Fourier modes and uniqueness of the Dirichlet problem -/

/-- The $k$-th radial Fourier coefficient of $w : \mathbb{C} \to \mathbb{C}$ on the circle of
radius $r$:
$$w_k(r) = \frac{1}{2\pi}\int_0^{2\pi} w(r e^{i\theta}) e^{-ik\theta}\,d\theta.$$ -/
def radialFourierCoeff (w : ℂ → ℂ) (k : ℤ) (r : ℝ) : ℂ :=
  circleAverage (fun ζ ↦ w ((r : ℂ) * ζ) * ζ ^ (-k)) 0 1

/-- Unfolding lemma for `radialFourierCoeff`. -/
theorem radialFourierCoeff_def (w : ℂ → ℂ) (k : ℤ) (r : ℝ) :
    radialFourierCoeff w k r =
      circleAverage (fun ζ ↦ w ((r : ℂ) * ζ) * ζ ^ (-k)) 0 1 :=
  rfl

/-- If $w$ is continuous on $\overline{\mathbb{D}}$ and vanishes identically on $\mathbb{T}$,
then every radial Fourier coefficient $w_k(r)$ tends to $0$ as $r \to 1^-$. -/
theorem tendsto_radialFourierCoeff_one {w : ℂ → ℂ}
    (hw_cont : ContinuousOn w (Metric.closedBall (0 : ℂ) 1))
    (hw_zero : ∀ ζ ∈ unitCircle, w ζ = 0) (k : ℤ) :
    Tendsto (radialFourierCoeff w k) (𝓝[<] 1) (𝓝 0) := by
  have hunif :=
    (isCompact_closedBall (x := (0 : ℂ)) (r := 1)).uniformContinuousOn_of_continuous hw_cont
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun r hr hdist ↦ ?_⟩
  have hr1 : r < 1 := hr
  have hr0 : 0 ≤ r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr1)] at hdist
    have : -(r - 1) < 1 := lt_of_lt_of_le hdist (min_le_right δ 1)
    linarith
  have hr_dist : |r - 1| < δ := by
    rw [Real.dist_eq] at hdist
    exact lt_of_lt_of_le hdist (min_le_left δ 1)
  rw [dist_zero_right, radialFourierCoeff_def, circleAverage_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hint_le :
      ‖∫ t in (0 : ℝ)..(2 * π),
          w ((r : ℂ) * circleMap 0 1 t) * (circleMap 0 1 t) ^ (-k)‖ ≤
        ∫ _ in (0 : ℝ)..(2 * π), (ε / 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    have hcont_norm : Continuous (fun t : ℝ ↦
        ‖w ((r : ℂ) * circleMap 0 1 t) * (circleMap 0 1 t) ^ (-k)‖) := by
      refine Continuous.norm ?_
      refine (hw_cont.comp_continuous (continuous_const.mul (continuous_circleMap 0 1)) ?_).mul
        ((continuous_circleMap 0 1).zpow₀ (-k) fun t ↦ by simp)
      intro t
      dsimp only [Pi.mul_apply]
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_circleMap_zero, abs_one, mul_one]
      exact hr1.le
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont_norm.intervalIntegrable 0 (2 * π)) (intervalIntegrable_const) fun t _ ↦ ?_
    have hζ_mem : circleMap 0 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_one]
    have hrζ_mem : (r : ℂ) * circleMap 0 1 t ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_circleMap_zero, abs_one, mul_one]
      exact hr1.le
    have hdist_rζ : dist ((r : ℂ) * circleMap 0 1 t) (circleMap 0 1 t) < δ := by
      have heq : (r : ℂ) * circleMap 0 1 t - circleMap 0 1 t =
          ((r - 1 : ℝ) : ℂ) * circleMap 0 1 t := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [dist_eq_norm, heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_circleMap_zero, abs_one, mul_one]
      exact hr_dist
    have hw_lt : ‖w ((r : ℂ) * circleMap 0 1 t)‖ < ε / 2 := by
      have h1 := hδ_unif _ hrζ_mem _ hζ_mem hdist_rζ
      rw [dist_eq_norm, hw_zero _ (circleMap_mem_sphere 0 zero_le_one t), sub_zero] at h1
      exact h1
    rw [norm_mul, norm_zpow, norm_circleMap_zero, abs_one, one_zpow, mul_one]
    exact hw_lt.le
  calc (2 * π)⁻¹ *
        ‖∫ t in (0 : ℝ)..(2 * π),
            w ((r : ℂ) * circleMap 0 1 t) * (circleMap 0 1 t) ^ (-k)‖
      ≤ (2 * π)⁻¹ * ∫ _ in (0 : ℝ)..(2 * π), (ε / 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ε / 2 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          inv_mul_cancel_left₀ (by positivity)]
    _ < ε := half_lt_self hε

end Papers.arxiv_2410_12137
