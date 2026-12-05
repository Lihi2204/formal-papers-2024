module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mercer RKHS Hilbert Basis, Truncated Trace, and Sampling Density `ω_n`

This module formalizes the reproducing kernel Hilbert space preliminaries and importance-sampling
density of Section 7 ("Guaranteed and verifiable recovery in $L_2(\mu)$", lines 1366--1386) of
Bartel, Kämmerer, Pozharska, Schäfer, and Ullrich (`arXiv:2412.02489v1`):

1. **Continuous RKHS and $L_2(\mu)$ inclusions**:
   `Papers.arxiv_2412_02489.rkhsToContinuousMap`
   ($I_{HC} : H(k) \toL[\mathbb{C}] C(\Omega, \mathbb{C})$) and
   `Papers.arxiv_2412_02489.continuousToLpMap`
   ($C(\Omega, \mathbb{C}) \toL[\mathbb{C}] L_2(\mu)$).
2. **Mercer Hilbert basis and $L_2(\mu)$ Parseval / trace identities**:
   For a continuous Mercer kernel
   $k(x, y) = \sum_{j=0}^\infty \sigma_j^2 \psi_j(x)\overline{\psi_j(y)}$ on a compact space
   $\Omega$ with Borel probability measure $\mu$ and $L_2(\mu)$-orthonormal continuous
   eigenfunctions $(\psi_j)_{j \in \mathbb{N}}$, the functions $\sigma_j \psi_j$ ($\sigma_j > 0$)
   form a Hilbert basis of $H(k)$ (`Papers.arxiv_2412_02489.mercerHilbertBasis`), yielding
   the $L_2(\mu)$ Parseval identity (`Papers.arxiv_2412_02489.integral_norm_sq_rkhs`), the
   kernel trace identity
   $\int_\Omega \mathrm{Re}\, k(x, x)\,\mathrm{d}\mu(x) = \sum_{j=0}^\infty \sigma_j^2$
   (`Papers.arxiv_2412_02489.integral_kernel_diag`), and strict positivity $\sigma_n > 0$ when
   $n < \mathrm{rank}(H)$ (`Papers.arxiv_2412_02489.pos_sigma_of_lt_rank`).
3. **Truncated trace $k_n$, importance-sampling density $\omega_n$, and weighted measure $\nu$**:
   `Papers.arxiv_2412_02489.truncatedMercerDiag` ($k_n(x, x)$) and
   `Papers.arxiv_2412_02489.recoveryDensity` ($\omega_n(x)$), proving both the integral form and
   the tail-series form of `\eqref{eq333}`
   (`Papers.arxiv_2412_02489.recoveryDensity_eq_tail_series`), the uniform lower bound
   `1 / 2 ≤ recoveryDensity ... x`, continuity, unit integral
   $\int_\Omega \omega_n(x)\,\mathrm{d}\mu(x) = 1$, and orthonormality of the rescaled
   eigenfunctions $\varphi_j = \psi_j / \sqrt{\omega_n}$ under $\nu = \omega_n\,\mathrm{d}\mu$
   (`Papers.arxiv_2412_02489.orthonormal_rescaledEigenfunction`).

## Main declarations

* `Papers.arxiv_2412_02489.rkhsToContinuousMap`,
  `Papers.arxiv_2412_02489.continuousToLpMap`,
  `Papers.arxiv_2412_02489.integral_mul_star_eq_inner_continuousToLpMap`,
  `Papers.arxiv_2412_02489.integral_norm_sq_eq_norm_sq_continuousToLpMap`.
* `Papers.arxiv_2412_02489.mercerHilbertBasis`,
  `Papers.arxiv_2412_02489.mercerHilbertBasis_apply`,
  `Papers.arxiv_2412_02489.inner_mercerHilbertBasis_eq`,
  `Papers.arxiv_2412_02489.integral_mul_star_rkhs`,
  `Papers.arxiv_2412_02489.integral_norm_sq_rkhs`,
  `Papers.arxiv_2412_02489.integral_kernel_diag`,
  `Papers.arxiv_2412_02489.pos_sigma_of_lt_rank`.
* `Papers.arxiv_2412_02489.truncatedMercerDiag`,
  `Papers.arxiv_2412_02489.truncatedMercerDiag_def`,
  `Papers.arxiv_2412_02489.recoveryDensity`,
  `Papers.arxiv_2412_02489.recoveryDensity_def`,
  `Papers.arxiv_2412_02489.recoveryDensity_eq_tail_series`,
  `Papers.arxiv_2412_02489.one_half_le_recoveryDensity`,
  `Papers.arxiv_2412_02489.recoveryDensity_pos`,
  `Papers.arxiv_2412_02489.continuous_recoveryDensity`,
  `Papers.arxiv_2412_02489.integral_recoveryDensity`.
* `Papers.arxiv_2412_02489.recoveryMeasure`,
  `Papers.arxiv_2412_02489.isProbabilityMeasure_recoveryMeasure`,
  `Papers.arxiv_2412_02489.rescaledEigenfunction`,
  `Papers.arxiv_2412_02489.rescaledEigenfunction_apply`,
  `Papers.arxiv_2412_02489.orthonormal_rescaledEigenfunction`.

## Source correspondence

`arXiv:2412.02489v1`, Section 7 (lines 1366--1386):
* Mercer decomposition `\eqref{SVD}` and trace identity (lines 1367--1374):
  `Papers.arxiv_2412_02489.mercerHilbertBasis`,
  `Papers.arxiv_2412_02489.integral_norm_sq_rkhs`,
  `Papers.arxiv_2412_02489.integral_kernel_diag`.
* Truncated trace $k_n(x, x)$ and sampling density `\eqref{eq333}` (lines 1375--1382):
  `Papers.arxiv_2412_02489.truncatedMercerDiag`,
  `Papers.arxiv_2412_02489.recoveryDensity`,
  `Papers.arxiv_2412_02489.recoveryDensity_eq_tail_series`,
  `Papers.arxiv_2412_02489.integral_recoveryDensity`.
* Rescaled eigenfunctions $\varphi_j = \psi_j / \sqrt{\omega_n}$ and weighted measure $\nu$
  (lines 1383--1386):
  `Papers.arxiv_2412_02489.recoveryMeasure`,
  `Papers.arxiv_2412_02489.rescaledEigenfunction`,
  `Papers.arxiv_2412_02489.orthonormal_rescaledEigenfunction`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace NNReal

namespace Papers.arxiv_2412_02489

/-! ### Continuous RKHS and `L_2(μ)` Inclusions -/

section ContinuousInclusions

private lemma norm_kernel_diag_bddAbove (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Ω, ‖RKHS.kernel H x x‖ ≤ C := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨0, le_rfl, fun x ↦ False.elim (hΩ.false x)⟩
  · have hcont : Continuous (fun x : Ω ↦ ‖RKHS.kernel H x x‖) :=
      (hk_cont.comp (Continuous.prodMk continuous_id continuous_id)).norm
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
    exact (hM ⟨x, Set.mem_univ x, rfl⟩).trans (le_max_left M 0)

/-- The canonical continuous inclusion `I_{HC} : H(k) →L[ℂ] C(Ω, ℂ)` of an RKHS with continuous
kernel on a compact topological space `Ω`. -/
noncomputable def rkhsToContinuousMap (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2)) : H →L[ℂ] C(Ω, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f, RKHS.continuous_of_continuous_kernel hk_cont f⟩
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    (Real.sqrt (Classical.choose (norm_kernel_diag_bddAbove H hk_cont)))
    fun f ↦ by
      have hC := Classical.choose_spec (norm_kernel_diag_bddAbove H hk_cont)
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      intro x
      calc
        ‖f x‖ ≤ ‖f‖ * Real.sqrt ‖RKHS.kernel H x x‖ := RKHS.norm_apply_le f x
        _ ≤ ‖f‖ * Real.sqrt (Classical.choose (norm_kernel_diag_bddAbove H hk_cont)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC.2 x)) (norm_nonneg _)
        _ = Real.sqrt (Classical.choose (norm_kernel_diag_bddAbove H hk_cont)) * ‖f‖ :=
          mul_comm _ _

@[simp, grind =]
theorem rkhsToContinuousMap_apply (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2)) (f : H) (x : Ω) :
    rkhsToContinuousMap H hk_cont f x = f x := by
  rfl

/-- The canonical continuous linear map `C(Ω, ℂ) →L[ℂ] Lp ℂ 2 μ` on a compact space `Ω` with a
finite Borel measure `μ`. -/
noncomputable def continuousToLpMap {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    C(Ω, ℂ) →L[ℂ] Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ

/-- Definitional characterization of `continuousToLpMap`. -/
theorem continuousToLpMap_def {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    continuousToLpMap μ = ContinuousMap.toLp 2 μ ℂ := by
  rfl

/-- Almost-everywhere equality between `continuousToLpMap μ f` and `f`. -/
theorem coeFn_continuousToLpMap {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω, ℂ)) :
    (continuousToLpMap μ f : Ω → ℂ) =ᵐ[μ] f :=
  ContinuousMap.coeFn_toLp μ f

/-- Compatibility of the `L_2(μ)` integral pairing on `C(Ω, ℂ)` with the inner product on
`Lp ℂ 2 μ`. -/
theorem integral_mul_star_eq_inner_continuousToLpMap {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : C(Ω, ℂ)) :
    ∫ x, f x * star (g x) ∂μ =
      @inner ℂ (Lp ℂ 2 μ) _ (continuousToLpMap μ g) (continuousToLpMap μ f) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuousToLpMap μ f, coeFn_continuousToLpMap μ g] with x hfx hgx
  rw [hfx, hgx]
  simp only [RCLike.inner_apply, Complex.star_def]

/-- Equality between the `L_2(μ)` integral of `‖f x‖ ^ 2` and `‖continuousToLpMap μ f‖ ^ 2`. -/
theorem integral_norm_sq_eq_norm_sq_continuousToLpMap {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω, ℂ)) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖continuousToLpMap μ f‖ ^ 2 := by
  have h1 : ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ =
      @inner ℂ (Lp ℂ 2 μ) _ (continuousToLpMap μ f) (continuousToLpMap μ f) := by
    rw [← integral_mul_star_eq_inner_continuousToLpMap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h1
  simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    using congrArg Complex.re h1

end ContinuousInclusions

/-! ### Mercer Hilbert Basis, `L_2(μ)` Parseval Identity, and Trace Formula -/

section MercerEigenSystem

private lemma integrable_continuous {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma summable_sigma_sq_norm_sq {Ω H : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ))
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (x : Ω) :
    Summable (fun j : ℕ ↦ σ j ^ 2 * ‖ψ j x‖ ^ 2) := by
  have hsumC : Summable (fun j : ℕ ↦ ((σ j ^ 2 * ‖ψ j x‖ ^ 2 : ℝ) : ℂ)) := by
    refine (hk_mercer x x).summable.congr fun j ↦ ?_
    rw [mul_assoc, Complex.star_def, Complex.mul_conj']
    norm_cast
  exact Complex.summable_ofReal.mp hsumC

private lemma kernel_diag_re_eq_tsum {Ω H : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ))
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (x : Ω) :
    (RKHS.kernel H x x 1).re = ∑' j : ℕ, σ j ^ 2 * ‖ψ j x‖ ^ 2 := by
  have hhas : HasSum (fun j : ℕ ↦ ((σ j ^ 2 * ‖ψ j x‖ ^ 2 : ℝ) : ℂ)) (RKHS.kernel H x x 1) := by
    refine (hk_mercer x x).congr_fun fun j ↦ ?_
    rw [mul_assoc, Complex.star_def, Complex.mul_conj']
    norm_cast
  have hre : HasSum (fun j : ℕ ↦ σ j ^ 2 * ‖ψ j x‖ ^ 2) (RKHS.kernel H x x 1).re := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hhas
  exact hre.tsum_eq.symm

private lemma integral_norm_sq_eigen {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0) (j : ℕ) :
    ∫ y, ‖ψ j y‖ ^ 2 ∂μ = 1 := by
  have h0 := congrArg Complex.re (hψ_orth j j)
  simp only [↓reduceIte, Complex.one_re] at h0
  have hcast : ∫ y, ((‖ψ j y‖ ^ 2 : ℝ) : ℂ) ∂μ = ∫ y, ψ j y * star (ψ j y) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow])
  rw [← hcast, integral_complex_ofReal, Complex.ofReal_re] at h0
  exact h0

private lemma integral_kernel_mul_eigen {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (j : ℕ) (x : Ω) :
    ∫ y, RKHS.kernel H x y 1 * ψ j y ∂μ = (σ j ^ 2 : ℂ) * ψ j x := by
  let F : ℕ → Ω → ℂ := fun l y ↦ (σ l ^ 2 : ℂ) * ψ l x * star (ψ l y) * ψ j y
  have hF_point : ∀ y : Ω, HasSum (fun l ↦ F l y) (RKHS.kernel H x y 1 * ψ j y) := fun y ↦
    (hk_mercer x y).mul_right (ψ j y)
  have hF_int : ∀ l : ℕ, Integrable (F l) μ := fun l ↦
    integrable_continuous μ
      ((continuous_const.mul (ψ l).continuous.star).mul (ψ j).continuous)
  have h_prod_le : ∀ l : ℕ, ∫ y, ‖ψ l y‖ * ‖ψ j y‖ ∂μ ≤ 1 := fun l ↦ by
    have hpt : ∀ y : Ω, ‖ψ l y‖ * ‖ψ j y‖ ≤ (1 / 2 : ℝ) * (‖ψ l y‖ ^ 2 + ‖ψ j y‖ ^ 2) :=
      fun y ↦ by nlinarith [sq_nonneg (‖ψ l y‖ - ‖ψ j y‖)]
    have hi1 : Integrable (fun y : Ω ↦ ‖ψ l y‖ * ‖ψ j y‖) μ :=
      integrable_continuous μ ((ψ l).continuous.norm.mul (ψ j).continuous.norm)
    have hi2 : Integrable (fun y : Ω ↦ (1 / 2 : ℝ) * (‖ψ l y‖ ^ 2 + ‖ψ j y‖ ^ 2)) μ :=
      integrable_continuous μ
        (continuous_const.mul (((ψ l).continuous.norm.pow 2).add ((ψ j).continuous.norm.pow 2)))
    have hi_l : Integrable (fun y : Ω ↦ ‖ψ l y‖ ^ 2) μ :=
      integrable_continuous μ ((ψ l).continuous.norm.pow 2)
    have hi_j : Integrable (fun y : Ω ↦ ‖ψ j y‖ ^ 2) μ :=
      integrable_continuous μ ((ψ j).continuous.norm.pow 2)
    calc
      ∫ y, ‖ψ l y‖ * ‖ψ j y‖ ∂μ
          ≤ ∫ y, (1 / 2 : ℝ) * (‖ψ l y‖ ^ 2 + ‖ψ j y‖ ^ 2) ∂μ := integral_mono hi1 hi2 hpt
      _ = (1 / 2 : ℝ) * (∫ y, ‖ψ l y‖ ^ 2 ∂μ + ∫ y, ‖ψ j y‖ ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add hi_l hi_j]
      _ = 1 := by
          rw [integral_norm_sq_eigen μ ψ hψ_orth l, integral_norm_sq_eigen μ ψ hψ_orth j]
          norm_num
  have hF_sum : Summable (fun l : ℕ ↦ ∫ y, ‖F l y‖ ∂μ) := by
    have hdom : Summable (fun l : ℕ ↦
        (1 / 2 : ℝ) * σ l ^ 2 + (1 / 2 : ℝ) * (σ l ^ 2 * ‖ψ l x‖ ^ 2)) :=
      (hσ_sum.mul_left (1 / 2 : ℝ)).add
        ((summable_sigma_sq_norm_sq σ ψ hk_mercer x).mul_left (1 / 2 : ℝ))
    refine Summable.of_nonneg_of_le (fun l ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ ?_) hdom
    have hnorm_eq : (fun y : Ω ↦ ‖F l y‖) =
        fun y : Ω ↦ (σ l ^ 2 * ‖ψ l x‖) * (‖ψ l y‖ * ‖ψ j y‖) := by
      funext y
      simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hσ_nonneg l),
        norm_star]
      ring
    rw [hnorm_eq, integral_const_mul]
    have h1 : (σ l ^ 2 * ‖ψ l x‖) * ∫ y, ‖ψ l y‖ * ‖ψ j y‖ ∂μ ≤ σ l ^ 2 * ‖ψ l x‖ :=
      mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (h_prod_le l)
    have h2 : σ l ^ 2 * ‖ψ l x‖ ≤
        (1 / 2 : ℝ) * σ l ^ 2 + (1 / 2 : ℝ) * (σ l ^ 2 * ‖ψ l x‖ ^ 2) := by
      nlinarith [sq_nonneg (σ l - σ l * ‖ψ l x‖), hσ_nonneg l]
    exact h1.trans h2
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hint_eq : (∫ y, ∑' l : ℕ, F l y ∂μ) = ∫ y, RKHS.kernel H x y 1 * ψ j y ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hF_point y).tsum_eq)
  rw [hint_eq] at htsum
  have hterm : ∀ l : ℕ, ∫ y, F l y ∂μ = if l = j then (σ j ^ 2 : ℂ) * ψ j x else 0 := fun l ↦ by
    have hpull : F l = fun y ↦ ((σ l ^ 2 : ℂ) * ψ l x) * (ψ j y * star (ψ l y)) := by
      funext y; simp only [F]; ring
    rw [hpull, integral_const_mul, hψ_orth j l]
    by_cases hlj : l = j
    · subst hlj; simp
    · have hjl : j ≠ l := Ne.symm hlj
      simp [hlj, hjl]
  simp_rw [hterm] at htsum
  simpa using htsum.tsum_eq.symm

private noncomputable def mercerBasisVec (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H Ω ℂ] (μ : Measure Ω) (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ)) (j : ℕ) : H :=
  ((σ j)⁻¹ : ℂ) • ∫ y, RKHS.kerFun H y (ψ j y) ∂μ

private lemma integrable_kerFun_eigen (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsFiniteMeasure μ] (ψ : ℕ → C(Ω, ℂ)) (j : ℕ) :
    Integrable (fun y : Ω ↦ RKHS.kerFun H y (ψ j y)) μ :=
  integrable_continuous μ
    (((RKHS.continuous_kernel_iff_continuous_kerFun H).mp hk_cont).clm_apply (ψ j).continuous)

private lemma mercerBasisVec_apply {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {j : ℕ} (hj : 0 < σ j) (x : Ω) :
    (mercerBasisVec H μ σ ψ j : H) x = (σ j : ℂ) * ψ j x := by
  have hint := integrable_kerFun_eigen H hk_cont μ ψ j
  rw [mercerBasisVec, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  have heval : (∫ y, RKHS.kerFun H y (ψ j y) ∂μ) x =
      ∫ y, RKHS.kernel H x y 1 * ψ j y ∂μ := by
    rw [← RKHS.eval_apply (H := H) x, ← (RKHS.eval H x).integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [RKHS.eval_apply (H := H) x, RKHS.kerFun_apply]
    have hsmul : RKHS.kernel H x y (ψ j y) = RKHS.kernel H x y (ψ j y • 1) := by simp
    rw [hsmul, ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  rw [heval, integral_kernel_mul_eigen μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j x]
  have hσ_ne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
  rw [← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ hσ_ne, one_mul]

private lemma inner_mercerBasisVec_left {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ)) (j : ℕ) (f : H) :
    ⟪mercerBasisVec H μ σ ψ j, f⟫_ℂ = ((σ j)⁻¹ : ℂ) * ∫ y, star (ψ j y) * f y ∂μ := by
  have hint := integrable_kerFun_eigen H hk_cont μ ψ j
  rw [mercerBasisVec, inner_smul_left, map_inv₀, Complex.conj_ofReal]
  congr 1
  have hinner : ⟪f, ∫ y, RKHS.kerFun H y (ψ j y) ∂μ⟫_ℂ =
      ∫ y, star (f y) * ψ j y ∂μ := by
    rw [← innerSL_apply_apply (𝕜 := ℂ) f, ← (innerSL ℂ f).integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, RKHS.inner_kerFun, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [← inner_conj_symm, hinner, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  simp [mul_comm]

private lemma orthonormal_mercerBasisVec {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1)) :
    Orthonormal ℂ (fun j : {j : ℕ // 0 < σ j} ↦ mercerBasisVec H μ σ ψ j.1) := by
  rw [orthonormal_iff_ite]
  intro j l
  rw [inner_mercerBasisVec_left hk_cont μ σ ψ j.1 (mercerBasisVec H μ σ ψ l.1)]
  have happly : ∫ y, star (ψ j.1 y) * (mercerBasisVec H μ σ ψ l.1 : H) y ∂μ =
      (σ l.1 : ℂ) * ∫ y, ψ l.1 y * star (ψ j.1 y) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hv := mercerBasisVec_apply hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer l.2 y
    rw [hv]
    ring
  rw [happly, hψ_orth l.1 j.1]
  by_cases hjl : j = l
  · subst hjl
    have hσ_ne : (σ j.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr j.2.ne'
    simp [inv_mul_cancel₀ hσ_ne]
  · have hval : l.1 ≠ j.1 := fun h ↦ hjl (Subtype.ext h.symm)
    simp [hjl, hval]

private lemma kerFun_hasSum_mercerBasisVec {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (x : Ω) :
    HasSum (fun j : {j : ℕ // 0 < σ j} ↦
      ((σ j.1 : ℂ) * star (ψ j.1 x)) • mercerBasisVec H μ σ ψ j.1) (RKHS.kerFun H x 1) := by
  have horth : Orthonormal ℂ (fun j : {j : ℕ // 0 < σ j} ↦ mercerBasisVec H μ σ ψ j.1) :=
    orthonormal_mercerBasisVec hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hsum_sq : Summable (fun j : {j : ℕ // 0 < σ j} ↦
      ‖(σ j.1 : ℂ) * star (ψ j.1 x)‖ ^ 2) := by
    have hsub : Summable (fun j : {j : ℕ // 0 < σ j} ↦ σ j.1 ^ 2 * ‖ψ j.1 x‖ ^ 2) :=
      (summable_sigma_sq_norm_sq σ ψ hk_mercer x).subtype _
    refine hsub.congr fun j ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg j.2.le, norm_star, mul_pow]
  have hfam := horth.orthogonalFamily
  have hsum_smul : Summable (fun j : {j : ℕ // 0 < σ j} ↦
      ((σ j.1 : ℂ) * star (ψ j.1 x)) • mercerBasisVec H μ σ ψ j.1) := by
    have hiff := (hfam.summable_iff_norm_sq_summable fun j ↦ (σ j.1 : ℂ) * star (ψ j.1 x)).mpr
      hsum_sq
    simpa only [LinearIsometry.toSpanSingleton_apply] using hiff
  set g : H := ∑' j : {j : ℕ // 0 < σ j},
    ((σ j.1 : ℂ) * star (ψ j.1 x)) • mercerBasisVec H μ σ ψ j.1
  have hg : HasSum (fun j : {j : ℕ // 0 < σ j} ↦
      ((σ j.1 : ℂ) * star (ψ j.1 x)) • mercerBasisVec H μ σ ψ j.1) g :=
    hsum_smul.hasSum
  have hg_eq : g = RKHS.kerFun H x 1 := by
    refine RKHS.ext fun y ↦ ?_
    have hev := hg.mapL (RKHS.eval H y)
    have hterm : (fun j : {j : ℕ // 0 < σ j} ↦
        RKHS.eval H y (((σ j.1 : ℂ) * star (ψ j.1 x)) • mercerBasisVec H μ σ ψ j.1)) =
        (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j y * star (ψ j x)) ∘ Subtype.val := by
      funext j
      rw [Function.comp_apply, RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
        mercerBasisVec_apply hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j.2 y]
      ring
    rw [hterm] at hev
    have hfull : HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j y * star (ψ j x))
        (RKHS.eval H y g) := by
      refine (hasSum_subtype_iff_of_support_subset (s := {j : ℕ | 0 < σ j}) ?_).mp hev
      intro j hj
      by_contra hpos
      have hj0 : σ j = 0 := le_antisymm (not_lt.mp hpos) (hσ_nonneg j)
      exact hj (by simp [hj0])
    have hk_yx := hk_mercer y x
    rw [← RKHS.eval_apply (H := H) y g, hfull.unique hk_yx, RKHS.kerFun_apply]
  rwa [hg_eq] at hg

/-- The canonical Hilbert basis `mercerHilbertBasis` of a Mercer RKHS `H` indexed by
`{j : ℕ // 0 < σ j}`, where `(mercerHilbertBasis ... j : H) x = (σ j.1 : ℂ) * ψ j.1 x`. -/
noncomputable def mercerHilbertBasis (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1)) :
    HilbertBasis {j : ℕ // 0 < σ j} ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_mercerBasisVec hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer)
    (by
      rw [Submodule.eq_bot_iff]
      intro f hf
      refine RKHS.ext fun x ↦ ?_
      have hker := kerFun_hasSum_mercerBasisVec hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer x
      have hzero : HasSum (fun j : {j : ℕ // 0 < σ j} ↦
          ⟪((σ j.1 : ℂ) * star (ψ j.1 x)) • mercerBasisVec H μ σ ψ j.1, f⟫_ℂ) 0 := by
        refine hasSum_zero.congr_fun fun j ↦ Eq.symm ?_
        rw [inner_smul_left]
        have horth_jf : ⟪mercerBasisVec H μ σ ψ j.1, f⟫_ℂ = 0 := by
          rw [← inner_conj_symm]
          have h0 : ⟪f, mercerBasisVec H μ σ ψ j.1⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal' _ f).mp hf _ (Submodule.subset_span ⟨j, rfl⟩)
          rw [h0, map_zero]
        rw [horth_jf, mul_zero]
      have hfx : HasSum (fun j : {j : ℕ // 0 < σ j} ↦
          ⟪((σ j.1 : ℂ) * star (ψ j.1 x)) • mercerBasisVec H μ σ ψ j.1, f⟫_ℂ) (f x) := by
        simpa only [innerSL_apply_apply, Complex.star_def, inner_conj_symm,
          RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one] using
          (hker.mapL (innerSL ℂ f)).star
      have heq0 : f x = 0 := hfx.unique hzero
      simpa using heq0)

/-- Evaluation formula for the Mercer Hilbert basis vectors `(σ j.1 : ℂ) * ψ j.1 x`. -/
@[simp, grind =]
theorem mercerHilbertBasis_apply (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (j : {j : ℕ // 0 < σ j}) (x : Ω) :
    (mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j : H) x =
      (σ j.1 : ℂ) * ψ j.1 x := by
  rw [mercerHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mercerBasisVec_apply hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j.2 x

/-- Representation of the RKHS inner product against `mercerHilbertBasis ... j` as an
`L_2(μ)` inner product scaled by `(σ j.1)⁻¹`. -/
theorem inner_mercerHilbertBasis_eq (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (j : {j : ℕ // 0 < σ j}) (f : H) :
    ⟪(mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j : H), f⟫_ℂ =
      ((σ j.1)⁻¹ : ℂ) * ∫ y, f y * star (ψ j.1 y) ∂μ := by
  rw [mercerHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot,
    inner_mercerBasisVec_left hk_cont μ σ ψ j.1 f]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)

/-- Polarized `L_2(μ)` Mercer expansion of `∫ x, f x * star (g x) ∂μ` for `f, g : H`. -/
theorem integral_mul_star_rkhs (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (f g : H) :
    ∫ x, f x * star (g x) ∂μ =
      ∑' j : {j : ℕ // 0 < σ j}, (σ j.1 ^ 2 : ℂ) *
        ⟪(mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j : H), f⟫_ℂ *
        star ⟪(mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth
          hk_mercer j : H), g⟫_ℂ := by
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hf_exp : ∀ x : Ω,
      HasSum (fun j : {j : ℕ // 0 < σ j} ↦ (σ j.1 : ℂ) * ⟪(b j : H), f⟫_ℂ * ψ j.1 x) (f x) := by
    intro x
    have h1 := (b.hasSum_repr f).mapL (RKHS.eval H x)
    have h1' : HasSum (fun j : {j : ℕ // 0 < σ j} ↦
        (RKHS.eval H x) (b.repr f j • (b j : H))) (f x) := by
      simpa only [RKHS.eval_apply] using h1
    refine h1'.congr_fun fun j ↦ ?_
    rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_apply_apply,
      mercerHilbertBasis_apply]
    ring
  let G : {j : ℕ // 0 < σ j} → Ω → ℂ :=
    fun j x ↦ (σ j.1 : ℂ) * ⟪(b j : H), f⟫_ℂ * ψ j.1 x * star (g x)
  have hG_point : ∀ x : Ω, HasSum (fun j ↦ G j x) (f x * star (g x)) := fun x ↦
    (hf_exp x).mul_right (star (g x))
  have hg_cont : Continuous (fun x : Ω ↦ g x) :=
    RKHS.continuous_of_continuous_kernel hk_cont g
  have hG_int : ∀ j, Integrable (G j) μ := fun j ↦
    integrable_continuous μ ((continuous_const.mul (ψ j.1).continuous).mul hg_cont.star)
  have hG_sum : Summable (fun j : {j : ℕ // 0 < σ j} ↦ ∫ x, ‖G j x‖ ∂μ) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : Ω, ‖g x‖ ≤ M := by
      obtain ⟨C, _, hC⟩ := norm_kernel_diag_bddAbove H hk_cont
      exact ⟨‖g‖ * Real.sqrt C, fun x ↦
        (RKHS.norm_apply_le g x).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC x))
          (norm_nonneg _))⟩
    have hcoeff_sum : Summable (fun j : {j : ℕ // 0 < σ j} ↦ ‖⟪(b j : H), f⟫_ℂ‖ ^ 2) := by
      have hs := lp.memℓp (b.repr f)
      have hs' := hs.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      refine hs'.congr fun j ↦ ?_
      rw [b.repr_apply_apply]
      norm_cast
    have hdom : Summable (fun j : {j : ℕ // 0 < σ j} ↦
        (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 + (1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) :=
      (hcoeff_sum.mul_left (1 / 2 : ℝ)).add
        (((hσ_sum.subtype _).mul_left (M ^ 2)).mul_left (1 / 2 : ℝ))
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) hdom
    have hnorm_sq_int : ∫ x, ‖ψ j.1 x‖ ^ 2 ∂μ = 1 :=
      integral_norm_sq_eigen μ ψ hψ_orth j.1
    have hpt : ∀ x : Ω, ‖G j x‖ ≤
        (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 +
          ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ‖ψ j.1 x‖ ^ 2 := fun x ↦ by
      have hgn : ‖G j x‖ = ‖⟪(b j : H), f⟫_ℂ‖ * (σ j.1 * ‖ψ j.1 x‖ * ‖g x‖) := by
        simp only [G, norm_mul, Complex.norm_real, Real.norm_of_nonneg j.2.le, norm_star]
        ring
      have hgx : σ j.1 * ‖ψ j.1 x‖ * ‖g x‖ ≤ M * σ j.1 * ‖ψ j.1 x‖ := by
        have h1 := mul_le_mul_of_nonneg_left (hM x)
          (mul_nonneg j.2.le (norm_nonneg (ψ j.1 x)))
        linarith
      rw [hgn]
      nlinarith [sq_nonneg (‖⟪(b j : H), f⟫_ℂ‖ - M * σ j.1 * ‖ψ j.1 x‖),
        norm_nonneg ⟪(b j : H), f⟫_ℂ]
    have hi2 : Integrable (fun x : Ω ↦ (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 +
        ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ‖ψ j.1 x‖ ^ 2) μ :=
      integrable_continuous μ
        (continuous_const.add (continuous_const.mul ((ψ j.1).continuous.norm.pow 2)))
    have hc_int : Integrable (fun _ : Ω ↦ (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2) μ :=
      integrable_continuous μ continuous_const
    have hv_int : Integrable (fun x : Ω ↦ ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ‖ψ j.1 x‖ ^ 2)
        μ :=
      integrable_continuous μ (continuous_const.mul ((ψ j.1).continuous.norm.pow 2))
    have hadd_eq : ∫ x, ((1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 +
        ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ‖ψ j.1 x‖ ^ 2) ∂μ =
        (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 +
          ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ∫ x, ‖ψ j.1 x‖ ^ 2 ∂μ := by
      have hi_add := integral_add hc_int hv_int
      have h1 : ∫ _ : Ω, (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 ∂μ =
          (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 := by simp
      have h2 : ∫ x : Ω, ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ‖ψ j.1 x‖ ^ 2 ∂μ =
          ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ∫ x, ‖ψ j.1 x‖ ^ 2 ∂μ :=
        integral_const_mul _ _
      exact hi_add.trans (congrArg₂ (· + ·) h1 h2)
    calc
      ∫ x, ‖G j x‖ ∂μ
          ≤ ∫ x, (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 +
              ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ‖ψ j.1 x‖ ^ 2 ∂μ :=
            integral_mono (hG_int j).norm hi2 hpt
      _ = (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 +
            ((1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2)) * ∫ x, ‖ψ j.1 x‖ ^ 2 ∂μ := hadd_eq
      _ = (1 / 2 : ℝ) * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 + (1 / 2 : ℝ) * (M ^ 2 * σ j.1 ^ 2) := by
          rw [hnorm_sq_int, mul_one]
  have htsum := hasSum_integral_of_summable_integral_norm hG_int hG_sum
  have hint_eq : (∫ x, ∑' j, G j x ∂μ) = ∫ x, f x * star (g x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hG_point x).tsum_eq)
  rw [hint_eq] at htsum
  have hterm : ∀ j : {j : ℕ // 0 < σ j}, ∫ x, G j x ∂μ =
      (σ j.1 ^ 2 : ℂ) * ⟪(b j : H), f⟫_ℂ * star ⟪(b j : H), g⟫_ℂ := fun j ↦ by
    have h1 : ∫ x, G j x ∂μ =
        ((σ j.1 : ℂ) * ⟪(b j : H), f⟫_ℂ) * ∫ x, ψ j.1 x * star (g x) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only [G]; ring)
    have h2 : ∫ x, ψ j.1 x * star (g x) ∂μ = (σ j.1 : ℂ) * star ⟪(b j : H), g⟫_ℂ := by
      have hin := inner_mercerHilbertBasis_eq H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j g
      have hconj := congrArg (starRingEnd ℂ) hin
      rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj] at hconj
      have hint_conj : ∫ x, (starRingEnd ℂ) (g x * star (ψ j.1 x)) ∂μ =
          ∫ x, ψ j.1 x * star (g x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          change star (g x * star (ψ j.1 x)) = ψ j.1 x * star (g x)
          rw [star_mul', star_star, mul_comm])
      have hconj' : (starRingEnd ℂ)
          ⟪(mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j : H), g⟫_ℂ =
          ((σ j.1)⁻¹ : ℂ) * ∫ x, ψ j.1 x * star (g x) ∂μ := by
        simpa only [← hint_conj] using hconj
      have hσ_ne : (σ j.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr j.2.ne'
      calc
        ∫ x, ψ j.1 x * star (g x) ∂μ
            = (σ j.1 : ℂ) * (((σ j.1 : ℂ)⁻¹) * ∫ x, ψ j.1 x * star (g x) ∂μ) := by
              rw [← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul]
        _ = (σ j.1 : ℂ) * star ⟪(b j : H), g⟫_ℂ := by
              rw [← hconj', Complex.star_def]
    rw [h1, h2]
    ring
  simp_rw [hterm] at htsum
  exact htsum.tsum_eq.symm

/-- The `L_2(μ)` Parseval identity for functions `f : H`:
`∫ x, ‖f x‖ ^ 2 ∂μ = ∑' j : {j : ℕ // 0 < σ j}, σ j.1 ^ 2 * ‖⟪b j, f⟫_ℂ‖ ^ 2`. -/
theorem integral_norm_sq_rkhs (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (f : H) :
    ∫ x, ‖f x‖ ^ 2 ∂μ =
      ∑' j : {j : ℕ // 0 < σ j}, σ j.1 ^ 2 * ‖⟪(mercerHilbertBasis H hk_cont μ σ
        hσ_nonneg hσ_sum ψ hψ_orth hk_mercer j : H), f⟫_ℂ‖ ^ 2 := by
  have h1 := integral_mul_star_rkhs H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer f f
  have hre := congrArg Complex.re h1
  have hlhs : (∫ x, f x * star (f x) ∂μ).re = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have hcast : ∫ x, f x * star (f x) ∂μ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow])
    rw [hcast, integral_complex_ofReal, Complex.ofReal_re]
  rw [hlhs] at hre
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have heq : (fun j : {j : ℕ // 0 < σ j} ↦
      (σ j.1 ^ 2 : ℂ) * ⟪(b j : H), f⟫_ℂ * star ⟪(b j : H), f⟫_ℂ) =
      fun j ↦ ((σ j.1 ^ 2 * ‖⟪(b j : H), f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext j
    rw [mul_assoc, Complex.star_def, Complex.mul_conj']
    norm_cast
  rw [heq, ← Complex.ofReal_tsum, Complex.ofReal_re] at hre
  exact hre

/-- Mercer trace identity: `∫ x, (RKHS.kernel H x x 1).re ∂μ = ∑' j : ℕ, σ j ^ 2`. -/
theorem integral_kernel_diag (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1)) :
    ∫ x, (RKHS.kernel H x x 1).re ∂μ = ∑' j : ℕ, σ j ^ 2 := by
  let F : ℕ → Ω → ℝ := fun j x ↦ σ j ^ 2 * ‖ψ j x‖ ^ 2
  have hF_point : ∀ x : Ω, HasSum (fun j ↦ F j x) (RKHS.kernel H x x 1).re := fun x ↦ by
    have hhas : HasSum (fun j : ℕ ↦ ((F j x : ℝ) : ℂ)) (RKHS.kernel H x x 1) := by
      refine (hk_mercer x x).congr_fun fun j ↦ ?_
      simp only [F]
      rw [mul_assoc, Complex.star_def, Complex.mul_conj']
      norm_cast
    have hre : HasSum (fun j : ℕ ↦ F j x) (RKHS.kernel H x x 1).re := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hhas
    exact hre
  have hF_int : ∀ j : ℕ, Integrable (F j) μ := fun j ↦
    integrable_continuous μ (continuous_const.mul ((ψ j).continuous.norm.pow 2))
  have hF_int_eq : ∀ j : ℕ, ∫ x, F j x ∂μ = σ j ^ 2 := fun j ↦ by
    simp only [F, integral_const_mul, integral_norm_sq_eigen μ ψ hψ_orth j, mul_one]
  have hF_sum : Summable (fun j : ℕ ↦ ∫ x, ‖F j x‖ ∂μ) := by
    have heq : (fun j : ℕ ↦ ∫ x, ‖F j x‖ ∂μ) = fun j ↦ σ j ^ 2 := by
      funext j
      rw [show (fun x ↦ ‖F j x‖) = F j by
        funext x; exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hF_int_eq j
    rw [heq]
    exact hσ_sum
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hint_eq : (∫ x, ∑' j, F j x ∂μ) = ∫ x, (RKHS.kernel H x x 1).re ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hF_point x).tsum_eq)
  rw [hint_eq] at htsum
  simp_rw [hF_int_eq] at htsum
  exact htsum.tsum_eq.symm

/-- If `n < Module.rank ℂ H` and `σ` is nonincreasing and nonnegative, then `0 < σ n`. -/
theorem pos_sigma_of_lt_rank (H : Type*) {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    0 < σ n := by
  by_contra hle
  push Not at hle
  have hσn0 : σ n = 0 := le_antisymm hle (hσ_nonneg n)
  let ι := {j : ℕ // 0 < σ j}
  have hlt_n : ∀ j : ι, j.1 < n := fun j ↦ by
    by_contra hge
    push Not at hge
    exact j.2.not_ge ((hσ_anti hge).trans_eq hσn0)
  let emb : ι → Fin n := fun j ↦ ⟨j.1, hlt_n j⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (Fin.mk.inj hab)
  have hfin : Finite ι := Finite.of_injective emb hemb_inj
  let instFin : Fintype ι := Fintype.ofInjective emb hemb_inj
  have hcard_le : @Fintype.card ι instFin ≤ n := by
    simpa [Fintype.card_fin] using
      @Fintype.card_le_of_injective ι (Fin n) instFin _ emb hemb_inj
  let b := mercerHilbertBasis H hk_cont μ σ hσ_nonneg hσ_sum ψ hψ_orth hk_mercer
  have hlin : LinearIndependent ℂ (b : ι → H) := b.orthonormal.linearIndependent
  have hsp : Submodule.span ℂ (Set.range (b : ι → H)) = ⊤ := by
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (b : ι → H))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hclosed : IsClosed (Submodule.span ℂ (Set.range (b : ι → H)) : Set H) :=
      Submodule.isClosed_of_finiteDimensional _
    rw [← hclosed.submodule_topologicalClosure_eq, b.dense_span]
  let bas : Module.Basis ι ℂ H := Module.Basis.mk hlin (le_of_eq hsp.symm)
  have hrank_eq : Module.rank ℂ H = (Fintype.card ι : Cardinal) :=
    rank_eq_card_basis bas
  have hrank_le : Module.rank ℂ H ≤ n := by
    rw [hrank_eq]
    exact Nat.cast_le.mpr hcard_le
  exact hn.not_ge hrank_le

end MercerEigenSystem

/-! ### Truncated Trace, Importance-Sampling Density `ω_n`, and Weighted Measure `ν` -/

section DensityAndMeasure

/-- Truncated diagonal Mercer trace `k_n(x, x) = ∑ j ∈ Finset.range n, σ j ^ 2 * ‖ψ j x‖ ^ 2`. -/
noncomputable def truncatedMercerDiag {Ω : Type*} [TopologicalSpace Ω] (σ : ℕ → ℝ)
    (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) (x : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, σ j ^ 2 * ‖ψ j x‖ ^ 2

/-- Definitional expansion of `truncatedMercerDiag`. -/
theorem truncatedMercerDiag_def {Ω : Type*} [TopologicalSpace Ω] (σ : ℕ → ℝ)
    (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) (x : Ω) :
    truncatedMercerDiag σ ψ n x = ∑ j ∈ Finset.range n, σ j ^ 2 * ‖ψ j x‖ ^ 2 := by
  rfl

/-- Continuity of the truncated diagonal Mercer trace `x ↦ k_n(x, x)`. -/
theorem continuous_truncatedMercerDiag {Ω : Type*} [TopologicalSpace Ω] (σ : ℕ → ℝ)
    (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) :
    Continuous (truncatedMercerDiag σ ψ n) :=
  continuous_finsetSum (Finset.range n) fun j _ ↦
    continuous_const.mul ((ψ j).continuous.norm.pow 2)

/-- Importance-sampling density `ω_n(x)` from `\eqref{eq333}`:
`1 / 2 + ((k(x, x) - k_n(x, x)) / (2 * ∫ y, (k(y, y) - k_n(y, y)) ∂μ))`. -/
noncomputable def recoveryDensity (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H Ω ℂ]
    (μ : Measure Ω) (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) (x : Ω) : ℝ :=
  1 / 2 + ((RKHS.kernel H x x 1).re - truncatedMercerDiag σ ψ n x) /
    (2 * ∫ y, ((RKHS.kernel H y y 1).re - truncatedMercerDiag σ ψ n y) ∂μ)

/-- Definitional formula for `recoveryDensity`. -/
theorem recoveryDensity_def (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H Ω ℂ]
    (μ : Measure Ω) (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) (x : Ω) :
    recoveryDensity H μ σ ψ n x =
      1 / 2 + ((RKHS.kernel H x x 1).re - truncatedMercerDiag σ ψ n x) /
        (2 * ∫ y, ((RKHS.kernel H y y 1).re - truncatedMercerDiag σ ψ n y) ∂μ) := by
  rfl

private lemma kernel_diag_re_sub_truncatedMercerDiag {Ω H : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ))
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (x : Ω) :
    (RKHS.kernel H x x 1).re - truncatedMercerDiag σ ψ n x =
      ∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2 := by
  rw [kernel_diag_re_eq_tsum σ ψ hk_mercer x, truncatedMercerDiag_def]
  have hsum := summable_sigma_sq_norm_sq σ ψ hk_mercer x
  rw [← hsum.sum_add_tsum_nat_add n]
  simp_rw [Nat.add_comm n]
  ring

private lemma continuous_kernel_diag_re (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2)) :
    Continuous (fun x : Ω ↦ (RKHS.kernel H x x 1).re) :=
  Complex.continuous_re.comp
    ((hk_cont.comp (Continuous.prodMk continuous_id continuous_id)).clm_apply continuous_const)

private lemma integral_kernel_diag_sub_truncatedMercerDiag {Ω H : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) :
    ∫ y, ((RKHS.kernel H y y 1).re - truncatedMercerDiag σ ψ n y) ∂μ =
      ∑' m : ℕ, σ (n + m) ^ 2 := by
  have hi1 : Integrable (fun y : Ω ↦ (RKHS.kernel H y y 1).re) μ :=
    integrable_continuous μ (continuous_kernel_diag_re H hk_cont)
  have hi2 : Integrable (truncatedMercerDiag σ ψ n) μ :=
    integrable_continuous μ (continuous_truncatedMercerDiag σ ψ n)
  rw [integral_sub hi1 hi2, integral_kernel_diag H μ σ hσ_sum ψ hψ_orth hk_mercer]
  have hint2 : ∫ y, truncatedMercerDiag σ ψ n y ∂μ = ∑ j ∈ Finset.range n, σ j ^ 2 := by
    change ∫ y, ∑ j ∈ Finset.range n, σ j ^ 2 * ‖ψ j y‖ ^ 2 ∂μ = ∑ j ∈ Finset.range n, σ j ^ 2
    have hint_sum : ∀ j ∈ Finset.range n, Integrable (fun y : Ω ↦ σ j ^ 2 * ‖ψ j y‖ ^ 2) μ :=
      fun j _ ↦ integrable_continuous μ (continuous_const.mul ((ψ j).continuous.norm.pow 2))
    rw [integral_finsetSum (Finset.range n) hint_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_norm_sq_eigen μ ψ hψ_orth j, mul_one]
  rw [hint2, ← hσ_sum.sum_add_tsum_nat_add n]
  simp_rw [Nat.add_comm n]
  ring

/-- Tail-series identity `\eqref{eq333}` for `recoveryDensity`. -/
theorem recoveryDensity_eq_tail_series {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (x : Ω) :
    recoveryDensity H μ σ ψ n x =
      1 / 2 + (∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2) /
        (2 * ∑' m : ℕ, σ (n + m) ^ 2) := by
  rw [recoveryDensity_def, kernel_diag_re_sub_truncatedMercerDiag σ ψ hk_mercer n x,
    integral_kernel_diag_sub_truncatedMercerDiag hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n]

/-- Uniform lower bound `1 / 2 ≤ ω_n(x)` for the importance-sampling density. -/
theorem one_half_le_recoveryDensity {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (x : Ω) :
    1 / 2 ≤ recoveryDensity H μ σ ψ n x := by
  rw [recoveryDensity_eq_tail_series hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n x]
  have hnum : 0 ≤ ∑' m : ℕ, σ (n + m) ^ 2 * ‖ψ (n + m) x‖ ^ 2 :=
    tsum_nonneg fun m ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hden : 0 ≤ 2 * ∑' m : ℕ, σ (n + m) ^ 2 :=
    mul_nonneg (by norm_num) (tsum_nonneg fun m ↦ sq_nonneg _)
  exact le_add_of_nonneg_right (div_nonneg hnum hden)

/-- Strict positivity `0 < ω_n(x)` of the importance-sampling density. -/
theorem recoveryDensity_pos {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (x : Ω) :
    0 < recoveryDensity H μ σ ψ n x :=
  lt_of_lt_of_le (by norm_num)
    (one_half_le_recoveryDensity hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n x)

/-- Continuity of `recoveryDensity H μ σ ψ n` when the kernel is continuous. -/
theorem continuous_recoveryDensity {Ω H : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) :
    Continuous (recoveryDensity H μ σ ψ n) := by
  rw [show recoveryDensity H μ σ ψ n = fun x ↦
      1 / 2 + ((RKHS.kernel H x x 1).re - truncatedMercerDiag σ ψ n x) /
        (2 * ∫ y, ((RKHS.kernel H y y 1).re - truncatedMercerDiag σ ψ n y) ∂μ) from
    funext (recoveryDensity_def H μ σ ψ n)]
  exact continuous_const.add
    (((continuous_kernel_diag_re H hk_cont).sub (continuous_truncatedMercerDiag σ ψ n)).div_const _)

/-- Normalization `∫ x, ω_n(x) ∂μ = 1` whenever `n < Module.rank ℂ H`. -/
theorem integral_recoveryDensity {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    ∫ x, recoveryDensity H μ σ ψ n x ∂μ = 1 := by
  have hi_diff :
      Integrable (fun x : Ω ↦ (RKHS.kernel H x x 1).re - truncatedMercerDiag σ ψ n x) μ :=
    integrable_continuous μ
      ((continuous_kernel_diag_re H hk_cont).sub (continuous_truncatedMercerDiag σ ψ n))
  have htail_pos : 0 < ∫ y, ((RKHS.kernel H y y 1).re - truncatedMercerDiag σ ψ n y) ∂μ := by
    rw [integral_kernel_diag_sub_truncatedMercerDiag hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n]
    have hσn := pos_sigma_of_lt_rank H hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn
    have h0_le : σ (0 + n) ^ 2 ≤ ∑' m : ℕ, σ (m + n) ^ 2 :=
      ((summable_nat_add_iff n).mpr hσ_sum).le_tsum 0 fun m _ ↦ sq_nonneg _
    simp_rw [Nat.add_comm n]
    exact lt_of_lt_of_le (sq_pos_of_pos hσn) (by simpa using h0_le)
  simp_rw [recoveryDensity_def]
  rw [integral_add (integrable_continuous μ continuous_const) (hi_diff.div_const _),
    integral_const, integral_div]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [htail_pos.ne']
  norm_num

/-- The importance-sampling Borel probability measure `ν = ω_n dμ`. -/
noncomputable def recoveryMeasure (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H Ω ℂ]
    (μ : Measure Ω) (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) : Measure Ω :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (recoveryDensity H μ σ ψ n x))

/-- Definitional formula for `recoveryMeasure`. -/
theorem recoveryMeasure_def (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H Ω ℂ]
    (μ : Measure Ω) (σ : ℕ → ℝ) (ψ : ℕ → C(Ω, ℂ)) (n : ℕ) :
    recoveryMeasure H μ σ ψ n =
      μ.withDensity (fun x ↦ ENNReal.ofReal (recoveryDensity H μ σ ψ n x)) := by
  rfl

/-- `recoveryMeasure H μ σ ψ n` is a probability measure whenever `n < Module.rank ℂ H`. -/
theorem isProbabilityMeasure_recoveryMeasure {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ H) :
    IsProbabilityMeasure (recoveryMeasure H μ σ ψ n) := by
  constructor
  rw [recoveryMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (recoveryDensity H μ σ ψ n) μ :=
    integrable_continuous μ (continuous_recoveryDensity hk_cont μ σ ψ n)
  have hnn : 0 ≤ᵐ[μ] recoveryDensity H μ σ ψ n := Filter.Eventually.of_forall fun x ↦
    (recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n x).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_recoveryDensity hk_cont μ σ hσ_nonneg hσ_anti hσ_sum ψ hψ_orth hk_mercer hn,
    ENNReal.ofReal_one]

/-- The rescaled continuous eigenfunctions `φ_j(x) = ψ_j(x) / √(ω_n(x))` (`j : Fin n`). -/
noncomputable def rescaledEigenfunction (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (j : Fin n) : C(Ω, ℂ) where
  toFun x := ψ j.1 x / (Real.sqrt (recoveryDensity H μ σ ψ n x) : ℂ)
  continuous_toFun :=
    (ψ j.1).continuous.div
      (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_recoveryDensity hk_cont μ σ ψ n)))
      fun x ↦ Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr
          (recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n x)).ne'

@[simp, grind =]
theorem rescaledEigenfunction_apply (H : Type*) {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (j : Fin n) (x : Ω) :
    rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n j x =
      ψ j.1 x / (Real.sqrt (recoveryDensity H μ σ ψ n x) : ℂ) := by
  rfl

/-- Orthonormality of the rescaled eigenfunctions `(φ_j)` under `ν = ω_n dμ`. -/
theorem orthonormal_rescaledEigenfunction {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hk_cont : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → ℝ) (hσ_sum : Summable fun j ↦ σ j ^ 2)
    (ψ : ℕ → C(Ω, ℂ))
    (hψ_orth : ∀ j l, ∫ y, ψ j y * star (ψ l y) ∂μ = if j = l then 1 else 0)
    (hk_mercer : ∀ x y : Ω,
      HasSum (fun j : ℕ ↦ (σ j ^ 2 : ℂ) * ψ j x * star (ψ j y)) (RKHS.kernel H x y 1))
    (n : ℕ) (j l : Fin n) :
    ∫ x, rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n j x *
        star (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n l x)
      ∂(recoveryMeasure H μ σ ψ n) =
      if j = l then 1 else 0 := by
  let ωNN : Ω → ℝ≥0 := fun x ↦ ⟨recoveryDensity H μ σ ψ n x,
    (recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n x).le⟩
  have hω_meas : Measurable ωNN :=
    (continuous_recoveryDensity hk_cont μ σ ψ n).subtype_mk _ |>.measurable
  have hmeas_eq : recoveryMeasure H μ σ ψ n = μ.withDensity (fun x ↦ (ωNN x : ℝ≥0∞)) := by
    rw [recoveryMeasure_def]
    congr 1
    funext x
    exact ENNReal.ofReal_coe_nnreal (p := ωNN x)
  rw [hmeas_eq, integral_withDensity_eq_integral_smul hω_meas]
  have hint_eq :
      ∫ x, ωNN x • (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n j x *
        star (rescaledEigenfunction H hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n l x)) ∂μ =
        ∫ x, ψ j.1 x * star (ψ l.1 x) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hω_pos : 0 < recoveryDensity H μ σ ψ n x :=
      recoveryDensity_pos hk_cont μ σ hσ_sum ψ hψ_orth hk_mercer n x
    have hsq_eq : (Real.sqrt (recoveryDensity H μ σ ψ n x) : ℂ) *
        (Real.sqrt (recoveryDensity H μ σ ψ n x) : ℂ) =
        (recoveryDensity H μ σ ψ n x : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hω_pos.le
    have hω_ne : (recoveryDensity H μ σ ψ n x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
    change (recoveryDensity H μ σ ψ n x : ℂ) *
      ((ψ j.1 x / (Real.sqrt (recoveryDensity H μ σ ψ n x) : ℂ)) *
        star (ψ l.1 x / (Real.sqrt (recoveryDensity H μ σ ψ n x) : ℂ))) = _
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hsq_eq,
      mul_div_cancel₀ _ hω_ne]
  rw [hint_eq, hψ_orth j.1 l.1]
  by_cases hjl : j = l
  · subst hjl; simp
  · have hval : j.1 ≠ l.1 := Fin.val_ne_of_ne hjl
    simp [hjl, hval]

end DensityAndMeasure

end Papers.arxiv_2412_02489
