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
public import Papers.arxiv_2408_07708.LaplacianConvolution
public import PaperLib.Analysis.HarmonicAnalysis.PoissonApproximateIdentity

import Papers.arxiv_2408_07708.OrbitalRegularity
import PaperLib.Analysis.HarmonicAnalysis.ConvolutionVanishing
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# The Poisson Kernel and the Hartree–Fock Equations (Theorems 5 and 6)

This module formalizes Section 5 (`f.tex:491-564`) of `arXiv:2408.07708`:

1. Complex-valued upper half-space Poisson extensions (`poissonExtensionComplex`,
   `poissonExtensionClosedComplex`, `IsHarmonicOnUpperHalfSpaceComplex`).
2. Theorem 5: parts (a)–(g) for both `ℝ`-valued and `ℂ`-valued `L^p` data (`1 ≤ p ≤ ∞`),
   restricting part (a) to the open upper half-space `upperHalfSpaceSet E` and requiring
   `[Nontrivial E]` (`dim E ≥ 1`) in part (f).
3. Explicit `d = 3` formula (Eq. (14)) and verification that `poissonKernelComplex t`
   satisfies all hypotheses of Theorem 2(b) (`thm3_of_thm2b`) with `G = ∅`.
4. Theorem 6: the convolved Hartree–Fock equation (`thm6a`, repairing the missing factors of `2`
   in the unnumbered display of Theorem 6(a)), sharp and stated `L^∞` upper bounds (`thm6b_sharp`
   and `thm6b`), `L²` approximate identity (`thm6c`), upper half-space harmonicity and boundary
   limit (`thm6d`), `C₀` uniqueness and uniform convergence (`thm6e`), and Laplacian commutation
   (`thm6f`, repairing the stray `f` typo in `f.tex:555`).

## Main declarations

* `Papers.arxiv_2408_07708.toUpperHalfSpaceComplex`,
  `Papers.arxiv_2408_07708.IsHarmonicOnUpperHalfSpaceComplex`,
  `Papers.arxiv_2408_07708.poissonKernelComplex`,
  `Papers.arxiv_2408_07708.poissonExtensionComplex`,
  `Papers.arxiv_2408_07708.poissonExtensionClosedComplex`.
* `Papers.arxiv_2408_07708.thm5a` .. `Papers.arxiv_2408_07708.thm5g` and
  `Papers.arxiv_2408_07708.thm5a_complex` .. `Papers.arxiv_2408_07708.thm5g_complex`.
* `Papers.arxiv_2408_07708.poissonKernel_euclid3_eq`,
  `Papers.arxiv_2408_07708.poissonKernel_admissible_thm2b`.
* `Papers.arxiv_2408_07708.thm6a`, `Papers.arxiv_2408_07708.thm6b_sharp`,
  `Papers.arxiv_2408_07708.thm6b`, `Papers.arxiv_2408_07708.thm6c`,
  `Papers.arxiv_2408_07708.thm6d`, `Papers.arxiv_2408_07708.thm6e`,
  `Papers.arxiv_2408_07708.thm6f`, `Papers.arxiv_2408_07708.thm6f_laplacian`.

## Source correspondence

* `f.tex` (`arXiv:2408.07708`): Section 5 (Eq. (14), Theorem 5, Theorem 6).

## Formalization notes

* Theorem 5(a) (`f.tex:515`) states harmonicity on the closed upper half-space, whereas `t = 0`
  is outside the interior domain; `thm5a` and `thm5a_complex` state it on `upperHalfSpaceSet E`.
* Theorem 5(f) (`f.tex:522`) requires `d ≥ 1` (`[Nontrivial E]`), as `f ≡ 1` vanishes along
  `cocompact` when `d = 0`.
* Theorem 6(a) (`f.tex:540–542`, unnumbered display) inherits the missing factor of `2` on `ε_a`
  from Eq. (2) and omits the factor of `2` on `∑ s_{a, c} ψ_c`; `thm6a` formalizes the repaired
  identity and includes the standing orbital regularity hypotheses (`IsIsolatedPointSet G`,
  `SecondPartialDifferentiableAt` off `G`, `∂_j² ψ_a ∈ L^∞`) from `f.tex:135–136`.
* Theorem 6(b) (`f.tex:544`) states `‖u_{a,t}‖_∞ ≤ (√2 π t^{3/2})⁻¹`, missing a factor of `1/2`
  relative to the sharp Cauchy–Schwarz bound `(2 √2 π t^{3/2})⁻¹` (`thm6b_sharp`); `thm6b`
  proves the stated weaker bound from `thm6b_sharp`.
* Theorem 6 (`f.tex:538`) prints `x ∈ ℤ³` instead of `x ∈ ℝ³`, and Theorem 6(f) (`f.tex:555`)
  contains a stray `f` before `ψ_a`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal

namespace Papers.arxiv_2408_07708

section ComplexUpperHalfSpace

/-- Uncurrying a complex-valued function `u : E → ℝ → ℂ` onto `WithLp 2 (E × ℝ)`. -/
def toUpperHalfSpaceComplex {E : Type*} (u : E → ℝ → ℂ) (z : WithLp 2 (E × ℝ)) : ℂ :=
  u z.fst z.snd

theorem toUpperHalfSpaceComplex_def {E : Type*} (u : E → ℝ → ℂ) :
    toUpperHalfSpaceComplex u = fun z ↦ u z.fst z.snd := (rfl)

@[simp]
theorem toUpperHalfSpaceComplex_apply {E : Type*} (u : E → ℝ → ℂ) (z : WithLp 2 (E × ℝ)) :
    toUpperHalfSpaceComplex u z = u z.fst z.snd := (rfl)

theorem toUpperHalfSpaceComplex_re {E : Type*} (u : E → ℝ → ℂ) (z : WithLp 2 (E × ℝ)) :
    (toUpperHalfSpaceComplex u z).re = toUpperHalfSpace (fun x t ↦ (u x t).re) z := by
  simp [toUpperHalfSpace_apply]

theorem toUpperHalfSpaceComplex_im {E : Type*} (u : E → ℝ → ℂ) (z : WithLp 2 (E × ℝ)) :
    (toUpperHalfSpaceComplex u z).im = toUpperHalfSpace (fun x t ↦ (u x t).im) z := by
  simp [toUpperHalfSpace_apply]

/-- Complex-valued harmonicity on the open upper half-space `upperHalfSpaceSet E`. -/
def IsHarmonicOnUpperHalfSpaceComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u : E → ℝ → ℂ) : Prop :=
  HarmonicOnNhd (toUpperHalfSpaceComplex u) (upperHalfSpaceSet E)

theorem isHarmonicOnUpperHalfSpaceComplex_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u : E → ℝ → ℂ) :
    IsHarmonicOnUpperHalfSpaceComplex u =
      HarmonicOnNhd (toUpperHalfSpaceComplex u) (upperHalfSpaceSet E) := (rfl)

@[simp]
theorem isHarmonicOnUpperHalfSpaceComplex_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u : E → ℝ → ℂ) :
    IsHarmonicOnUpperHalfSpaceComplex u ↔
      HarmonicOnNhd (toUpperHalfSpaceComplex u) (upperHalfSpaceSet E) := Iff.rfl

private def mulICLM : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
private lemma mulICLM_apply (r : ℝ) : mulICLM r = Complex.I * (r : ℂ) := by simp [mulICLM]

theorem isHarmonicOnUpperHalfSpaceComplex_iff_re_im {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u : E → ℝ → ℂ) :
    IsHarmonicOnUpperHalfSpaceComplex u ↔
      IsHarmonicOnUpperHalfSpace (fun x t ↦ (u x t).re) ∧
        IsHarmonicOnUpperHalfSpace (fun x t ↦ (u x t).im) := by
  rw [isHarmonicOnUpperHalfSpaceComplex_iff, isHarmonicOnUpperHalfSpace_iff,
    isHarmonicOnUpperHalfSpace_iff]
  have hre_fn : (fun z : WithLp 2 (E × ℝ) ↦ (u z.fst z.snd).re) =
      toUpperHalfSpace (fun x t ↦ (u x t).re) := by
    ext z; simp [toUpperHalfSpace_apply]
  have him_fn : (fun z : WithLp 2 (E × ℝ) ↦ (u z.fst z.snd).im) =
      toUpperHalfSpace (fun x t ↦ (u x t).im) := by
    ext z; simp [toUpperHalfSpace_apply]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← hre_fn]; exact h.comp_CLM Complex.reCLM
    · rw [← him_fn]; exact h.comp_CLM Complex.imCLM
  · rintro ⟨hre, him⟩
    have heq : toUpperHalfSpaceComplex u =
        (Complex.ofRealCLM ∘ toUpperHalfSpace (fun x t ↦ (u x t).re)) +
          (mulICLM ∘ toUpperHalfSpace (fun x t ↦ (u x t).im)) := by
      ext z; apply Complex.ext <;> simp [mulICLM_apply, toUpperHalfSpace_apply]
    rw [heq]
    exact (hre.comp_CLM Complex.ofRealCLM).add (him.comp_CLM mulICLM)

/-- Complexified upper half-space Poisson kernel `(poissonKernel t x : ℂ)`. -/
def poissonKernelComplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (x : E) : ℂ :=
  (poissonKernel t x : ℂ)

theorem poissonKernelComplex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) :
    poissonKernelComplex t = fun x : E ↦ (poissonKernel t x : ℂ) := (rfl)

@[simp]
theorem poissonKernelComplex_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (x : E) :
    poissonKernelComplex t x = (poissonKernel t x : ℂ) := (rfl)

section ComplexExtensions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Complex-valued Poisson extension `(P_t ⋆ f)(x)` for `f : E → ℂ`. -/
def poissonExtensionComplex (f : E → ℂ) (x : E) (t : ℝ) : ℂ :=
  ((poissonKernel t : E → ℝ) ⋆ f) x

theorem poissonExtensionComplex_def (f : E → ℂ) (x : E) (t : ℝ) :
    poissonExtensionComplex f x t = ((poissonKernel t : E → ℝ) ⋆ f) x := (rfl)

theorem poissonExtensionComplex_eq_integral (f : E → ℂ) (x : E) (t : ℝ) :
    poissonExtensionComplex f x t = ∫ y : E, (poissonKernel t (x - y) : ℂ) * f y := by
  rw [poissonExtensionComplex_def, convolution_lsmul_swap]
  simp only [Complex.real_smul]

theorem convolution_poissonKernelComplex_eq_lsmul (f : E → ℂ) (t : ℝ) (x : E) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℂ] (poissonKernelComplex t : E → ℂ)) x =
      ((poissonKernel t : E → ℝ) ⋆ f) x := by
  rw [convolution_def, convolution_lsmul_swap]
  simp only [ContinuousLinearMap.mul_apply', poissonKernelComplex_apply, Complex.real_smul]
  exact integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)

theorem poissonExtensionComplex_eq_convolution_comm (f : E → ℂ) (x : E) (t : ℝ) :
    poissonExtensionComplex f x t =
      (f ⋆[ContinuousLinearMap.mul ℝ ℂ] (poissonKernelComplex t : E → ℂ)) x :=
  (convolution_poissonKernelComplex_eq_lsmul f t x).symm

/-- Extension of `poissonExtensionComplex f` to the closed upper half-space `E × [0, ∞)` by
`f x` at `t = 0`. -/
def poissonExtensionClosedComplex (f : E → ℂ) (z : WithLp 2 (E × ℝ)) : ℂ :=
  if 0 < z.snd then poissonExtensionComplex f z.fst z.snd else f z.fst

theorem poissonExtensionClosedComplex_def (f : E → ℂ) :
    poissonExtensionClosedComplex f =
      fun z : WithLp 2 (E × ℝ) ↦
        if 0 < z.snd then poissonExtensionComplex f z.fst z.snd else f z.fst := (rfl)

@[simp]
theorem poissonExtensionClosedComplex_pos (f : E → ℂ) {x : E} {t : ℝ} (ht : 0 < t) :
    poissonExtensionClosedComplex f (WithLp.toLp 2 (x, t)) =
      poissonExtensionComplex f x t := by
  simp [poissonExtensionClosedComplex_def, ht]

@[simp]
theorem poissonExtensionClosedComplex_zero (f : E → ℂ) (x : E) :
    poissonExtensionClosedComplex f (WithLp.toLp 2 (x, (0 : ℝ))) = f x := by
  simp [poissonExtensionClosedComplex_def]

private lemma integrable_poissonKernel_mul_norm_of_tail {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * ‖f y‖) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ (poissonKernel t (x - y) : ℂ) * f y) volume := by
  have hint : Integrable (fun y : E ↦ poissonKernel t (x - y) * ‖f y‖) volume :=
    integrable_poissonKernel_mul_of_tail hf_meas.norm
      (hf_tail.congr (.of_forall fun y ↦ by simp [abs_of_nonneg (norm_nonneg (f y))])) x ht
  have hker_meas : AEStronglyMeasurable (fun y : E ↦ (poissonKernel t (x - y) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp
      ((continuous_poissonKernel ht).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  refine hint.mono' (hker_meas.mul hf_meas) (.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_pos ht _).le]

private lemma integrable_tail_re_im {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * ‖f y‖) volume) :
    AEStronglyMeasurable (fun y : E ↦ (f y).re) volume ∧
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |(f y).re|) volume ∧
      AEStronglyMeasurable (fun y : E ↦ (f y).im) volume ∧
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |(f y).im|) volume := by
  have hre_meas : AEStronglyMeasurable (fun y : E ↦ (f y).re) volume :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable hf_meas
  have him_meas : AEStronglyMeasurable (fun y : E ↦ (f y).im) volume :=
    Complex.imCLM.continuous.comp_aestronglyMeasurable hf_meas
  have hrpow : Continuous (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) :=
    (continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (by change (1 : ℝ) + ‖y‖ ≠ 0; positivity)
  have hre_tail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |(f y).re|) volume :=
    hf_tail.mono'
      (hrpow.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hre_meas))
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (f y))
          (Real.rpow_nonneg (by positivity) _))
  have him_tail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |(f y).im|) volume :=
    hf_tail.mono'
      (hrpow.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable him_meas))
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (f y))
          (Real.rpow_nonneg (by positivity) _))
  exact ⟨hre_meas, hre_tail, him_meas, him_tail⟩

theorem poissonExtensionComplex_eq_re_add_I_mul_im {f : E → ℂ} {x : E} {t : ℝ}
    (hint : Integrable (fun y : E ↦ (poissonKernel t (x - y) : ℂ) * f y) volume) :
    poissonExtensionComplex f x t =
      (poissonExtension (fun y ↦ (f y).re) x t : ℂ) +
        Complex.I * (poissonExtension (fun y ↦ (f y).im) x t : ℂ) := by
  rw [poissonExtensionComplex_eq_integral, poissonExtension_def, poissonExtension_def]
  have hre : (∫ y : E, (poissonKernel t (x - y) : ℂ) * f y).re =
      ∫ y : E, poissonKernel t (x - y) * (f y).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [Complex.reCLM_apply])
  have him : (∫ y : E, (poissonKernel t (x - y) : ℂ) * f y).im =
      ∫ y : E, poissonKernel t (x - y) * (f y).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [Complex.imCLM_apply])
  apply Complex.ext <;> simp [hre, him]

theorem poissonExtensionComplex_re {f : E → ℂ} {x : E} {t : ℝ}
    (hint : Integrable (fun y : E ↦ (poissonKernel t (x - y) : ℂ) * f y) volume) :
    (poissonExtensionComplex f x t).re = poissonExtension (fun y ↦ (f y).re) x t := by
  rw [poissonExtensionComplex_eq_re_add_I_mul_im hint]; simp

theorem poissonExtensionComplex_im {f : E → ℂ} {x : E} {t : ℝ}
    (hint : Integrable (fun y : E ↦ (poissonKernel t (x - y) : ℂ) * f y) volume) :
    (poissonExtensionComplex f x t).im = poissonExtension (fun y ↦ (f y).im) x t := by
  rw [poissonExtensionComplex_eq_re_add_I_mul_im hint]; simp

private lemma poissonExtensionComplex_of_tail_eq {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * ‖f y‖) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    poissonExtensionComplex f x t =
      (poissonExtension (fun y ↦ (f y).re) x t : ℂ) +
        Complex.I * (poissonExtension (fun y ↦ (f y).im) x t : ℂ) :=
  poissonExtensionComplex_eq_re_add_I_mul_im
    (integrable_poissonKernel_mul_norm_of_tail hf_meas hf_tail x ht)

end ComplexExtensions

end ComplexUpperHalfSpace

section Theorem5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_re_im {p : ℝ≥0∞} {f : E → ℂ} (hf : MemLp f p volume) :
    MemLp (fun y : E ↦ (f y).re) p volume ∧ MemLp (fun y : E ↦ (f y).im) p volume :=
  ⟨hf.continuousLinearMap_comp Complex.reCLM, hf.continuousLinearMap_comp Complex.imCLM⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tendsto_vertical_slice_of_upperHalfSpace {F : Type*} [TopologicalSpace F]
    {u : E → ℝ → F} {toU : (E → ℝ → F) → WithLp 2 (E × ℝ) → F}
    (htou : ∀ x t, toU u (WithLp.toLp 2 (x, t)) = u x t) {x₀ : E} {a : F}
    (h : Tendsto (toU u) (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 a)) :
    Tendsto (fun t : ℝ ↦ u x₀ t) (𝓝[>] 0) (𝓝 a) := by
  let γ : ℝ → WithLp 2 (E × ℝ) := fun t ↦ WithLp.toLp 2 (x₀, t)
  have hγ_cont : Continuous γ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ (mem_upperHalfSpaceSet_iff).2 ht⟩
  exact (h.comp hγ_lim).congr (fun t ↦ htou x₀ t)

/-- **Theorem 5(a) (`ℝ`-valued)**: for `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`), `v(x, t) = (P_t ⋆ f)(x)` is
harmonic on the open upper half-space `upperHalfSpaceSet E` and satisfies `(Δ_x + ∂_t²) v = 0` for
all `t > 0`. -/
theorem thm5a {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : MemLp f p volume) :
    IsHarmonicOnUpperHalfSpace (poissonExtension f) ∧
      ∀ (x : E) {t : ℝ}, 0 < t →
        Δ (fun w : E ↦ poissonExtension f w t) x +
          deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonExtension f x τ) s) t = 0 := by
  have htail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume := by
    simpa [Real.norm_eq_abs] using integrable_tail_of_memLp hp hf
  exact ⟨isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf.aestronglyMeasurable htail,
    fun x {t} ht ↦
      laplacian_poissonExtension_add_timeDeriv2_of_tail hf.aestronglyMeasurable htail x ht⟩

/-- **Theorem 5(b) (`ℝ`-valued)**: for `f ∈ L^p(E)` (`1 ≤ p < ∞`),
`‖poissonExtension f · t - f‖_p → 0` as `t → 0⁺`. -/
theorem thm5b {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {f : E → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x : E ↦ poissonExtension f x t - f x) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun t : ℝ ↦ eLpNorm (fun x : E ↦ poissonExtension f x t - f x) p volume) =
      fun t : ℝ ↦ eLpNorm (poissonKernel t ⋆ f - f) p volume := by
    ext t; congr 1; ext x; simp [poissonExtension_eq_convolution]
  rw [heq]
  exact tendsto_eLpNorm_poissonKernel_convolution_sub hp1 hp_top hf

/-- **Theorem 5(c), a.e. limit (`ℝ`-valued)**: for `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`),
`poissonExtension f x t → f x` as `t → 0⁺` for almost every `x ∈ E`. -/
theorem thm5c_ae {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : MemLp f p volume) :
    ∀ᵐ x : E ∂volume, Tendsto (fun t : ℝ ↦ poissonExtension f x t) (𝓝[>] 0) (𝓝 (f x)) := by
  have htail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume := by
    simpa [Real.norm_eq_abs] using integrable_tail_of_memLp hp hf
  exact ae_tendsto_poissonExtension_of_tail (hf.locallyIntegrable hp) htail

/-- **Theorem 5(c), continuity points (`ℝ`-valued)**: for `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`),
`toUpperHalfSpace (poissonExtension f)` converges to `f x₀` at every continuity point `x₀`. -/
theorem thm5c_continuousAt {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : MemLp f p volume)
    {x₀ : E} (hc : ContinuousAt f x₀) :
    Tendsto (toUpperHalfSpace (poissonExtension f))
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (f x₀)) := by
  have htail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume := by
    simpa [Real.norm_eq_abs] using integrable_tail_of_memLp hp hf
  exact tendsto_poissonExtension_of_continuousAt_of_tail hf.aestronglyMeasurable htail hc

/-- Vertical boundary limit at every continuity point `x₀` for `f ∈ L^p(E)` (`ℝ`-valued). -/
theorem thm5c_continuousAt_vertical {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : MemLp f p volume)
    {x₀ : E} (hc : ContinuousAt f x₀) :
    Tendsto (fun t : ℝ ↦ poissonExtension f x₀ t) (𝓝[>] 0) (𝓝 (f x₀)) :=
  tendsto_vertical_slice_of_upperHalfSpace (toU := toUpperHalfSpace)
    (fun _ _ ↦ rfl) (thm5c_continuousAt hp hf hc)

/-- **Theorem 5(d) (`ℝ`-valued)**: for bounded continuous `f : E → ℝ`, `poissonExtensionClosed f`
is continuous on `closedUpperHalfSpaceSet E` and agrees with `f` at `t = 0`. -/
theorem thm5d {f : E → ℝ} (hf_cont : Continuous f) (hf_top : MemLp f ∞ volume) :
    ContinuousOn (poissonExtensionClosed f) (closedUpperHalfSpaceSet E) ∧
      ∀ x : E, poissonExtensionClosed f (WithLp.toLp 2 (x, (0 : ℝ))) = f x :=
  ⟨continuousOn_poissonExtensionClosed hf_cont hf_top, poissonExtensionClosed_zero⟩

/-- **Theorem 5(e) (`ℝ`-valued)**: for bounded uniformly continuous `f : E → ℝ`,
`poissonExtension f · t → f` uniformly on `E` as `t → 0⁺`. -/
theorem thm5e {f : E → ℝ} (hf_top : MemLp f ∞ volume) (hf_u : UniformContinuous f) :
    TendstoUniformly (fun t : ℝ ↦ fun x : E ↦ poissonExtension f x t) f (𝓝[>] 0) := by
  have heq : (fun t : ℝ ↦ fun x : E ↦ poissonExtension f x t) =
      fun t : ℝ ↦ poissonKernel t ⋆ f := by
    ext t x; exact poissonExtension_eq_convolution f x t
  rw [heq]
  exact tendstoUniformly_poissonKernel_convolution hf_top hf_u

/-- **Theorem 5(f), vanishing at infinity (`ℝ`-valued, `dim E ≥ 1`)**: if `f ∈ C_0(E)`, then
`poissonExtensionClosed f` vanishes at infinity on `closedUpperHalfSpaceSet E`. -/
theorem thm5f_cocompact [Nontrivial E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_c0 : Tendsto f (cocompact E) (𝓝 0)) :
    Tendsto (poissonExtensionClosed f)
      (cocompact (WithLp 2 (E × ℝ)) ⊓ 𝓟 (closedUpperHalfSpaceSet E)) (𝓝 0) :=
  tendsto_cocompact_poissonExtensionClosed hf_cont hf_c0

/-- **Theorem 5(f), uniqueness in `C_0` (`ℝ`-valued)**: `poissonExtension f` is
the unique harmonic function on `upperHalfSpaceSet E` tending to `f` on `t = 0` and vanishing at
infinity. -/
theorem thm5f_unique {f : E → ℝ} (hf_cont : Continuous f)
    (hf_c0 : Tendsto f (cocompact E) (𝓝 0))
    {w : E → ℝ → ℝ} (hw_harm : IsHarmonicOnUpperHalfSpace w)
    (hw_bdry : ∀ x₀ : E, Tendsto (toUpperHalfSpace w)
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (f x₀)))
    (hw_c0 : Tendsto (toUpperHalfSpace w)
      (cocompact (WithLp 2 (E × ℝ)) ⊓ 𝓟 (upperHalfSpaceSet E)) (𝓝 0))
    (x : E) {t : ℝ} (ht : 0 < t) :
    w x t = poissonExtension f x t :=
  eq_poissonExtension_of_isHarmonicOnUpperHalfSpace_cocompact hf_cont hf_c0 hw_harm hw_bdry hw_c0
    x ht

/-- **Theorem 5(g) (`ℝ`-valued)**: for `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`) and `t > 0`,
`Δ_x (P_t ⋆ f)(x) = (f ⋆ Δ_x P_t)(x)`. -/
theorem thm5g {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : MemLp f p volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Δ (fun w : E ↦ poissonExtension f w t) x =
      (f ⋆ Δ (fun w : E ↦ poissonKernel t w)) x := by
  have htail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume := by
    simpa [Real.norm_eq_abs] using integrable_tail_of_memLp hp hf
  have heq : (fun w : E ↦ poissonExtension f w t) = poissonKernel t ⋆ f := by
    ext w; exact poissonExtension_eq_convolution f w t
  rw [heq]
  exact laplacian_poissonKernel_convolution_apply hf.aestronglyMeasurable htail x ht

private lemma poissonExtensionComplex_split_cd2 {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ}
    (hf : MemLp f p volume) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun w : E ↦ poissonExtension (fun y ↦ (f y).re) w t) ∧
      ContDiff ℝ 2 (fun w : E ↦ poissonExtension (fun y ↦ (f y).im) w t) ∧
      (fun w : E ↦ poissonExtensionComplex f w t) =
        (Complex.ofRealCLM ∘ fun w : E ↦ poissonExtension (fun y ↦ (f y).re) w t) +
          (mulICLM ∘ fun w : E ↦ poissonExtension (fun y ↦ (f y).im) w t) := by
  obtain ⟨hre, him⟩ := memLp_re_im hf
  have htail := integrable_tail_of_memLp hp hf
  obtain ⟨_, htail_re, _, htail_im⟩ := integrable_tail_re_im hf.aestronglyMeasurable htail
  have hcd_re : ContDiff ℝ 2 (fun w : E ↦ poissonExtension (fun y ↦ (f y).re) w t) := by
    have heq : (fun w : E ↦ poissonExtension (fun y ↦ (f y).re) w t) =
        poissonKernel t ⋆ (fun y ↦ (f y).re) := by
      ext w; exact poissonExtension_eq_convolution _ w t
    rw [heq]; exact contDiff_two_poissonKernel_convolution hre.aestronglyMeasurable htail_re ht
  have hcd_im : ContDiff ℝ 2 (fun w : E ↦ poissonExtension (fun y ↦ (f y).im) w t) := by
    have heq : (fun w : E ↦ poissonExtension (fun y ↦ (f y).im) w t) =
        poissonKernel t ⋆ (fun y ↦ (f y).im) := by
      ext w; exact poissonExtension_eq_convolution _ w t
    rw [heq]; exact contDiff_two_poissonKernel_convolution him.aestronglyMeasurable htail_im ht
  refine ⟨hcd_re, hcd_im, ?_⟩
  ext w
  simp [mulICLM_apply, poissonExtensionComplex_of_tail_eq hf.aestronglyMeasurable htail w ht]

private lemma contDiff_two_poissonExtensionComplex {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ}
    (hf : MemLp f p volume) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun w : E ↦ poissonExtensionComplex f w t) := by
  obtain ⟨hre, him, heq⟩ := poissonExtensionComplex_split_cd2 hp hf ht
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hre).add (mulICLM.contDiff.comp him)

private lemma laplacian_poissonExtensionComplex_decomp {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ}
    (hf : MemLp f p volume) (x : E) {t : ℝ} (ht : 0 < t) :
    Δ (fun w : E ↦ poissonExtensionComplex f w t) x =
      Complex.ofRealCLM (Δ (fun w : E ↦ poissonExtension (fun y ↦ (f y).re) w t) x) +
        mulICLM (Δ (fun w : E ↦ poissonExtension (fun y ↦ (f y).im) w t) x) := by
  obtain ⟨hcd_re, hcd_im, hfx⟩ := poissonExtensionComplex_split_cd2 hp hf ht
  rw [hfx,
    ((hcd_re.contDiffAt (x := x)).continuousLinearMap_comp Complex.ofRealCLM).laplacian_add
      ((hcd_im.contDiffAt (x := x)).continuousLinearMap_comp mulICLM),
    (hcd_re.contDiffAt (x := x)).laplacian_CLM_comp_left,
    (hcd_im.contDiffAt (x := x)).laplacian_CLM_comp_left]
  rfl

/-- **Theorem 5(a) (`ℂ`-valued)**: for `f ∈ L^p(E; ℂ)` (`1 ≤ p ≤ ∞`),
`poissonExtensionComplex f` is harmonic on the open upper half-space `upperHalfSpaceSet E` and
satisfies `(Δ_x + ∂_t²) v = 0` for all `t > 0`. -/
theorem thm5a_complex {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ} (hf : MemLp f p volume) :
    IsHarmonicOnUpperHalfSpaceComplex (poissonExtensionComplex f) ∧
      ∀ (x : E) {t : ℝ}, 0 < t →
        Δ (fun w : E ↦ poissonExtensionComplex f w t) x +
          deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonExtensionComplex f x τ) s) t = 0 := by
  obtain ⟨hre, him⟩ := memLp_re_im hf
  have h5re := thm5a hp hre
  have h5im := thm5a hp him
  have htail := integrable_tail_of_memLp hp hf
  obtain ⟨_, htail_re, _, htail_im⟩ := integrable_tail_re_im hf.aestronglyMeasurable htail
  have hsp : IsHarmonicOnUpperHalfSpaceComplex (poissonExtensionComplex f) := by
    intro z hz
    have hopen : upperHalfSpaceSet E ∈ 𝓝 z := (isOpen_upperHalfSpaceSet E).mem_nhds hz
    have hsplit : toUpperHalfSpaceComplex (poissonExtensionComplex f) =ᶠ[𝓝 z]
        (Complex.ofRealCLM ∘ toUpperHalfSpace (poissonExtension (fun y ↦ (f y).re))) +
          (mulICLM ∘ toUpperHalfSpace (poissonExtension (fun y ↦ (f y).im))) := by
      refine eventually_of_mem hopen fun w (hw : 0 < w.snd) ↦ ?_
      simp [toUpperHalfSpaceComplex_apply, toUpperHalfSpace_apply, mulICLM_apply,
        poissonExtensionComplex_of_tail_eq hf.aestronglyMeasurable htail w.fst hw]
    exact (harmonicAt_congr_nhds hsplit).2
      (((h5re.1 z hz).comp_CLM Complex.ofRealCLM).add ((h5im.1 z hz).comp_CLM mulICLM))
  refine ⟨hsp, fun x {t} ht ↦ ?_⟩
  have hlap := laplacian_poissonExtensionComplex_decomp hp hf x ht
  have htime_ev : (fun τ : ℝ ↦ poissonExtensionComplex f x τ) =ᶠ[𝓝 t]
      fun τ ↦ Complex.ofRealCLM (poissonExtension (fun y ↦ (f y).re) x τ) +
        mulICLM (poissonExtension (fun y ↦ (f y).im) x τ) :=
    eventually_of_mem (Ioi_mem_nhds ht) fun τ (hτ : 0 < τ) ↦ by
      simp [mulICLM_apply, poissonExtensionComplex_of_tail_eq hf.aestronglyMeasurable htail x hτ]
  have hd1_re : ∀ᶠ s : ℝ in 𝓝 t, HasDerivAt
      (fun τ : ℝ ↦ poissonExtension (fun y ↦ (f y).re) x τ)
      (deriv (fun τ : ℝ ↦ poissonExtension (fun y ↦ (f y).re) x τ) s) s :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
      (hasDerivAt_poissonExtension_time_of_tail hre.aestronglyMeasurable
        htail_re x hs).differentiableAt.hasDerivAt
  have hd1_im : ∀ᶠ s : ℝ in 𝓝 t, HasDerivAt
      (fun τ : ℝ ↦ poissonExtension (fun y ↦ (f y).im) x τ)
      (deriv (fun τ : ℝ ↦ poissonExtension (fun y ↦ (f y).im) x τ) s) s :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
      (hasDerivAt_poissonExtension_time_of_tail him.aestronglyMeasurable
        htail_im x hs).differentiableAt.hasDerivAt
  have hderiv1_ev : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonExtensionComplex f x τ) s) =ᶠ[𝓝 t]
      fun s ↦ Complex.ofRealCLM (deriv (fun τ ↦ poissonExtension (fun y ↦ (f y).re) x τ) s) +
        mulICLM (deriv (fun τ ↦ poissonExtension (fun y ↦ (f y).im) x τ) s) := by
    filter_upwards [eventually_eventually_nhds.2 htime_ev, hd1_re, hd1_im] with s hs hsr hsi
    rw [Filter.EventuallyEq.deriv_eq hs]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hsr).add
      (mulICLM.hasFDerivAt.comp_hasDerivAt s hsi)).deriv
  have hd2_re := (hasDerivAt_timeDeriv_poissonExtension_of_tail
    hre.aestronglyMeasurable htail_re x ht).differentiableAt.hasDerivAt
  have hd2_im := (hasDerivAt_timeDeriv_poissonExtension_of_tail
    him.aestronglyMeasurable htail_im x ht).differentiableAt.hasDerivAt
  have htime : deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonExtensionComplex f x τ) s) t =
      Complex.ofRealCLM
        (deriv (fun s ↦ deriv (fun τ ↦ poissonExtension (fun y ↦ (f y).re) x τ) s) t) +
      mulICLM
        (deriv (fun s ↦ deriv (fun τ ↦ poissonExtension (fun y ↦ (f y).im) x τ) s) t) := by
    rw [hderiv1_ev.deriv_eq]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2_re).add
      (mulICLM.hasFDerivAt.comp_hasDerivAt t hd2_im)).deriv
  rw [hlap, htime]
  have hzero : Complex.ofRealCLM
        (Δ (fun w : E ↦ poissonExtension (fun y ↦ (f y).re) w t) x +
          deriv (fun s ↦ deriv (fun τ ↦ poissonExtension (fun y ↦ (f y).re) x τ) s) t) +
      mulICLM
        (Δ (fun w : E ↦ poissonExtension (fun y ↦ (f y).im) w t) x +
          deriv (fun s ↦ deriv (fun τ ↦ poissonExtension (fun y ↦ (f y).im) x τ) s) t) = 0 := by
    rw [h5re.2 x ht, h5im.2 x ht, map_zero, map_zero, add_zero]
  rw [map_add, map_add] at hzero
  linear_combination hzero

/-- **Theorem 5(b) (`ℂ`-valued)**: for `f ∈ L^p(E; ℂ)` (`1 ≤ p < ∞`),
`‖poissonExtensionComplex f · t - f‖_p → 0` as `t → 0⁺`. -/
theorem thm5b_complex {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {f : E → ℂ}
    (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x : E ↦ poissonExtensionComplex f x t - f x) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun t : ℝ ↦ eLpNorm (fun x : E ↦ poissonExtensionComplex f x t - f x) p volume) =
      fun t : ℝ ↦ eLpNorm (poissonKernel t ⋆ f - f) p volume := rfl
  rw [heq]
  exact tendsto_eLpNorm_poissonKernel_convolution_sub hp1 hp_top hf

/-- **Theorem 5(c), a.e. limit (`ℂ`-valued)**: for `f ∈ L^p(E; ℂ)` (`1 ≤ p ≤ ∞`),
`poissonExtensionComplex f x t → f x` as `t → 0⁺` for almost every `x ∈ E`. -/
theorem thm5c_ae_complex {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ} (hf : MemLp f p volume) :
    ∀ᵐ x : E ∂volume, Tendsto (fun t : ℝ ↦ poissonExtensionComplex f x t) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨hre, him⟩ := memLp_re_im hf
  have htail := integrable_tail_of_memLp hp hf
  filter_upwards [thm5c_ae hp hre, thm5c_ae hp him] with x hx_re hx_im
  have hlim : Tendsto (fun t : ℝ ↦
      (poissonExtension (fun y ↦ (f y).re) x t : ℂ) +
        Complex.I * (poissonExtension (fun y ↦ (f y).im) x t : ℂ))
      (𝓝[>] 0) (𝓝 (f x)) := by
    have hsum := (Complex.continuous_ofReal.continuousAt.tendsto.comp hx_re).add
      ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hx_im))
    simpa [mul_comm Complex.I, Complex.re_add_im] using hsum
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  exact (poissonExtensionComplex_of_tail_eq hf.aestronglyMeasurable htail x ht).symm

/-- **Theorem 5(c), continuity points (`ℂ`-valued)**: for `f ∈ L^p(E; ℂ)` (`1 ≤ p ≤ ∞`),
`toUpperHalfSpaceComplex (poissonExtensionComplex f)` converges to `f x₀` at every continuity
point `x₀`. -/
theorem thm5c_continuousAt_complex {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ} (hf : MemLp f p volume)
    {x₀ : E} (hc : ContinuousAt f x₀) :
    Tendsto (toUpperHalfSpaceComplex (poissonExtensionComplex f))
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (f x₀)) := by
  obtain ⟨hre, him⟩ := memLp_re_im hf
  have htail := integrable_tail_of_memLp hp hf
  have hc_re : ContinuousAt (fun y : E ↦ (f y).re) x₀ :=
    Complex.continuous_re.continuousAt.comp hc
  have hc_im : ContinuousAt (fun y : E ↦ (f y).im) x₀ :=
    Complex.continuous_im.continuousAt.comp hc
  have hlim : Tendsto (fun z : WithLp 2 (E × ℝ) ↦
      (toUpperHalfSpace (poissonExtension (fun y ↦ (f y).re)) z : ℂ) +
        Complex.I * (toUpperHalfSpace (poissonExtension (fun y ↦ (f y).im)) z : ℂ))
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (f x₀)) := by
    have hsum := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (thm5c_continuousAt hp hre hc_re)).add
      ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (thm5c_continuousAt hp him hc_im)))
    simpa [mul_comm Complex.I, Complex.re_add_im] using hsum
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun z (hz : 0 < z.snd) ↦ ?_)
  simp [toUpperHalfSpaceComplex_apply, toUpperHalfSpace_apply,
    poissonExtensionComplex_of_tail_eq hf.aestronglyMeasurable htail z.fst hz]

/-- Vertical boundary limit at every continuity point `x₀` for `f ∈ L^p(E; ℂ)` (`ℂ`-valued). -/
theorem thm5c_continuousAt_vertical_complex {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ}
    (hf : MemLp f p volume) {x₀ : E} (hc : ContinuousAt f x₀) :
    Tendsto (fun t : ℝ ↦ poissonExtensionComplex f x₀ t) (𝓝[>] 0) (𝓝 (f x₀)) :=
  tendsto_vertical_slice_of_upperHalfSpace (toU := toUpperHalfSpaceComplex)
    (fun _ _ ↦ rfl) (thm5c_continuousAt_complex hp hf hc)

/-- **Theorem 5(d) (`ℂ`-valued)**: for bounded continuous `f : E → ℂ`,
`poissonExtensionClosedComplex f` is continuous on `closedUpperHalfSpaceSet E` and agrees with `f`
at `t = 0`. -/
theorem thm5d_complex {f : E → ℂ} (hf_cont : Continuous f) (hf_top : MemLp f ∞ volume) :
    ContinuousOn (poissonExtensionClosedComplex f) (closedUpperHalfSpaceSet E) ∧
      ∀ x : E, poissonExtensionClosedComplex f (WithLp.toLp 2 (x, (0 : ℝ))) = f x := by
  obtain ⟨hre, him⟩ := memLp_re_im hf_top
  have hre_cont : Continuous (fun y : E ↦ (f y).re) := Complex.continuous_re.comp hf_cont
  have him_cont : Continuous (fun y : E ↦ (f y).im) := Complex.continuous_im.comp hf_cont
  have h5re := thm5d hre_cont hre
  have h5im := thm5d him_cont him
  have htail := integrable_tail_of_memLp le_top hf_top
  have heq : poissonExtensionClosedComplex f = fun z : WithLp 2 (E × ℝ) ↦
      (poissonExtensionClosed (fun y ↦ (f y).re) z : ℂ) +
        Complex.I * (poissonExtensionClosed (fun y ↦ (f y).im) z : ℂ) := by
    ext z
    by_cases hz : 0 < z.snd
    · simp [poissonExtensionClosedComplex_def, poissonExtensionClosed_of_pos hz, hz,
        poissonExtensionComplex_of_tail_eq hf_cont.aestronglyMeasurable htail z.fst hz]
    · apply Complex.ext <;>
        simp [poissonExtensionClosedComplex_def, poissonExtensionClosed_of_nonpos hz, hz]
  refine ⟨?_, poissonExtensionClosedComplex_zero f⟩
  rw [heq]
  exact (Complex.continuous_ofReal.comp_continuousOn h5re.1).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h5im.1))

/-- **Theorem 5(e) (`ℂ`-valued)**: for bounded uniformly continuous `f : E → ℂ`,
`poissonExtensionComplex f · t → f` uniformly on `E` as `t → 0⁺`. -/
theorem thm5e_complex {f : E → ℂ} (hf_top : MemLp f ∞ volume) (hf_u : UniformContinuous f) :
    TendstoUniformly (fun t : ℝ ↦ fun x : E ↦ poissonExtensionComplex f x t) f (𝓝[>] 0) := by
  have heq : (fun t : ℝ ↦ fun x : E ↦ poissonExtensionComplex f x t) =
      fun t : ℝ ↦ poissonKernel t ⋆ f := by
    ext t x; exact poissonExtensionComplex_def f x t
  rw [heq]
  exact tendstoUniformly_poissonKernel_convolution hf_top hf_u

private lemma memLp_infty_of_continuous_cocompact {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf_cont : Continuous f) (hf_c0 : Tendsto f (cocompact E) (𝓝 0)) :
    MemLp f ∞ volume := by
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds] at hf_c0
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.1
    (hf_c0 1 one_pos)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (max R 0)).bddAbove_image
    hf_cont.norm.continuousOn
  refine memLp_top_of_bound hf_cont.aestronglyMeasurable (max M₀ 1) (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ closedBall (0 : E) (max R 0)
  · exact (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  · have hy' : y ∈ (closedBall (0 : E) R)ᶜ := fun h ↦ hy <| by
      rw [mem_closedBall, dist_zero_right] at h ⊢; exact h.trans (le_max_left _ _)
    have h1 := hR hy'
    rw [dist_zero_right] at h1
    exact h1.le.trans (le_max_right _ _)

/-- **Theorem 5(f), vanishing at infinity (`ℂ`-valued, `dim E ≥ 1`)**: if `f ∈ C_0(E; ℂ)`, then
`poissonExtensionClosedComplex f` vanishes at infinity on `closedUpperHalfSpaceSet E`. -/
theorem thm5f_cocompact_complex [Nontrivial E] {f : E → ℂ} (hf_cont : Continuous f)
    (hf_c0 : Tendsto f (cocompact E) (𝓝 0)) :
    Tendsto (poissonExtensionClosedComplex f)
      (cocompact (WithLp 2 (E × ℝ)) ⊓ 𝓟 (closedUpperHalfSpaceSet E)) (𝓝 0) := by
  have hf_top := memLp_infty_of_continuous_cocompact hf_cont hf_c0
  have htail := integrable_tail_of_memLp le_top hf_top
  have hre_cont : Continuous (fun y : E ↦ (f y).re) := Complex.continuous_re.comp hf_cont
  have him_cont : Continuous (fun y : E ↦ (f y).im) := Complex.continuous_im.comp hf_cont
  have hre_c0 : Tendsto (fun y : E ↦ (f y).re) (cocompact E) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hf_c0
  have him_c0 : Tendsto (fun y : E ↦ (f y).im) (cocompact E) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hf_c0
  have h5re := thm5f_cocompact hre_cont hre_c0
  have h5im := thm5f_cocompact him_cont him_c0
  have heq : poissonExtensionClosedComplex f = fun z : WithLp 2 (E × ℝ) ↦
      (poissonExtensionClosed (fun y ↦ (f y).re) z : ℂ) +
        Complex.I * (poissonExtensionClosed (fun y ↦ (f y).im) z : ℂ) := by
    ext z
    by_cases hz : 0 < z.snd
    · simp [poissonExtensionClosedComplex_def, poissonExtensionClosed_of_pos hz, hz,
        poissonExtensionComplex_of_tail_eq hf_cont.aestronglyMeasurable htail z.fst hz]
    · apply Complex.ext <;>
        simp [poissonExtensionClosedComplex_def, poissonExtensionClosed_of_nonpos hz, hz]
  rw [heq]
  simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h5re).add
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h5im))

/-- **Theorem 5(f), uniqueness in `C_0` (`ℂ`-valued)**: `poissonExtensionComplex f`
is the unique `ℂ`-valued harmonic function on `upperHalfSpaceSet E` tending to `f` on `t = 0` and
vanishing at infinity. -/
theorem thm5f_unique_complex {f : E → ℂ} (hf_cont : Continuous f)
    (hf_c0 : Tendsto f (cocompact E) (𝓝 0))
    {w : E → ℝ → ℂ} (hw_harm : IsHarmonicOnUpperHalfSpaceComplex w)
    (hw_bdry : ∀ x₀ : E, Tendsto (toUpperHalfSpaceComplex w)
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (f x₀)))
    (hw_c0 : Tendsto (toUpperHalfSpaceComplex w)
      (cocompact (WithLp 2 (E × ℝ)) ⊓ 𝓟 (upperHalfSpaceSet E)) (𝓝 0))
    (x : E) {t : ℝ} (ht : 0 < t) :
    w x t = poissonExtensionComplex f x t := by
  have hf_top := memLp_infty_of_continuous_cocompact hf_cont hf_c0
  have htail := integrable_tail_of_memLp le_top hf_top
  obtain ⟨hw_re_harm, hw_im_harm⟩ := (isHarmonicOnUpperHalfSpaceComplex_iff_re_im w).1 hw_harm
  have hre_cont : Continuous (fun y : E ↦ (f y).re) := Complex.continuous_re.comp hf_cont
  have him_cont : Continuous (fun y : E ↦ (f y).im) := Complex.continuous_im.comp hf_cont
  have hre_c0 : Tendsto (fun y : E ↦ (f y).re) (cocompact E) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hf_c0
  have him_c0 : Tendsto (fun y : E ↦ (f y).im) (cocompact E) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hf_c0
  have hproj : ∀ (g : ℂ → ℝ) (hg : Continuous g),
      (∀ x₀ : E, Tendsto (toUpperHalfSpace (fun y s ↦ g (w y s)))
        (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (g (f x₀)))) ∧
      Tendsto (toUpperHalfSpace (fun y s ↦ g (w y s)))
        (cocompact (WithLp 2 (E × ℝ)) ⊓ 𝓟 (upperHalfSpaceSet E)) (𝓝 (g 0)) := by
    intro g hg
    have hfn : g ∘ toUpperHalfSpaceComplex w = toUpperHalfSpace (fun y s ↦ g (w y s)) := by
      ext z; simp [toUpperHalfSpace_apply, toUpperHalfSpaceComplex_apply]
    refine ⟨fun x₀ ↦ ?_, ?_⟩
    · have hc := hg.continuousAt.tendsto.comp (hw_bdry x₀); rwa [hfn] at hc
    · have hc := hg.continuousAt.tendsto.comp hw_c0; rwa [hfn] at hc
  obtain ⟨hw_re_bdry, hw_re_c0⟩ := hproj Complex.re Complex.continuous_re
  obtain ⟨hw_im_bdry, hw_im_c0⟩ := hproj Complex.im Complex.continuous_im
  have hure := thm5f_unique hre_cont hre_c0 hw_re_harm hw_re_bdry (by simpa using hw_re_c0) x ht
  have huim := thm5f_unique him_cont him_c0 hw_im_harm hw_im_bdry (by simpa using hw_im_c0) x ht
  rw [poissonExtensionComplex_of_tail_eq hf_cont.aestronglyMeasurable htail x ht]
  apply Complex.ext <;> simp [hure, huim]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_poissonKernel_spatial {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ⊤ (fun y : E ↦ poissonKernel t y) := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hmap : ContDiff ℝ ⊤ (fun y : E ↦ WithLp.toLp 2 (y, t)) := by
    have h : (fun y : E ↦ WithLp.toLp 2 (y, t)) =
        fun y ↦ jx y + WithLp.toLp 2 ((0 : E), t) := by
      ext y; apply (WithLp.equiv 2 (E × ℝ)).injective; ext <;> simp [jx]
    rw [h]; exact jx.contDiff.add contDiff_const
  have heq : (fun y : E ↦ poissonKernel t y) =
      toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y) ∘
        fun y : E ↦ WithLp.toLp 2 (y, t) := by
    ext y; simp [toUpperHalfSpace_apply]
  rw [heq]
  exact contDiff_iff_contDiffAt.2 fun w ↦
    (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (w, t) ∈ upperHalfSpaceSet E from ht))).comp w hmap.contDiffAt

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_poissonKernelComplex_eq (w : E) {t : ℝ} (ht : 0 < t) :
    Δ (poissonKernelComplex t : E → ℂ) w = (Δ (fun y : E ↦ poissonKernel t y) w : ℂ) := by
  have heq : (poissonKernelComplex t : E → ℂ) =
      Complex.ofRealCLM ∘ (fun y : E ↦ poissonKernel t y) := by
    ext y; simp [poissonKernelComplex_apply]
  rw [heq]
  exact ((contDiff_poissonKernel_spatial ht).contDiffAt.of_le (by simp)).laplacian_CLM_comp_left

omit [MeasurableSpace E] [BorelSpace E] in
private lemma poissonKernelComplex_laplacian_eq_neg_timeDeriv2 (w : E) {t : ℝ} (ht : 0 < t) :
    Δ (poissonKernelComplex t : E → ℂ) w =
      (-(deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ w) s) t) : ℂ) := by
  rw [laplacian_poissonKernelComplex_eq w ht, ← Complex.ofReal_neg]
  congr 1
  linarith [laplacian_poissonKernel_add_timeDeriv2 w ht]

private lemma integrable_mul_laplacian_poissonKernel_of_tail {f : E → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * ‖f y‖) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ f y * Δ (poissonKernelComplex t : E → ℂ) (x - y)) volume := by
  let P_u : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)
  let v_t : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  have hP_cd : ContDiffOn ℝ ⊤ P_u (upperHalfSpaceSet E) := contDiffOn_poissonKernel
  have hP_f1_cd : ContDiffOn ℝ 1 (fderiv ℝ P_u) (upperHalfSpaceSet E) :=
    hP_cd.fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by simp)
  have hcont_lap_c : Continuous (fun y : E ↦ Δ (poissonKernelComplex t : E → ℂ) (x - y)) := by
    have heq : (fun y : E ↦ Δ (poissonKernelComplex t : E → ℂ) (x - y)) =
        fun y ↦ (Δ (fun w : E ↦ poissonKernel t w) (x - y) : ℂ) := by
      ext y; exact laplacian_poissonKernelComplex_eq (x - y) ht
    have hcd2 : ContDiff ℝ 2 (fun w : E ↦ poissonKernel t w) :=
      (contDiff_poissonKernel_spatial ht).of_le (by simp)
    have hlap_cont : Continuous (fun y : E ↦ Δ (fun w : E ↦ poissonKernel t w) y) := by
      have heq2 : (fun y : E ↦ Δ (fun w : E ↦ poissonKernel t w) y) =
          fun y ↦ ∑ i, iteratedFDeriv ℝ 2 (fun w : E ↦ poissonKernel t w) y
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] := by
        ext y; exact congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) y
      rw [heq2]; have _ := hcd2.continuous_iteratedFDeriv le_rfl; fun_prop
    rw [heq]
    exact Complex.continuous_ofReal.comp (hlap_cont.comp (continuous_const.sub continuous_id))
  have hf_tail' : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |‖f y‖|) volume :=
    hf_tail.congr (.of_forall fun y ↦ by simp [abs_of_nonneg (norm_nonneg (f y))])
  have hsmul :=
    (integrable_smul_fderiv_fderiv_poissonKernel_of_tail hf_meas.norm hf_tail' x ht).norm
  refine hsmul.mono' (hf_meas.mul hcont_lap_c.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  have hjt (z : E) (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (z, τ)) v_t s := by
    have h1 := (((hasDerivAt_id' s).smul_const v_t).const_add (WithLp.toLp 2 (z, (0 : ℝ))))
    have heq : (fun τ : ℝ ↦ WithLp.toLp 2 (z, (0 : ℝ)) + τ • v_t) =
        fun τ ↦ WithLp.toLp 2 (z, τ) := by
      ext τ; apply (WithLp.equiv 2 (E × ℝ)).injective; ext <;> simp [v_t]
    rw [heq] at h1; simpa using h1
  have hP_ev : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ (x - y)) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ fderiv ℝ P_u (WithLp.toLp 2 (x - y, s)) v_t := by
    refine eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ ?_
    have hd := (hP_cd.contDiffAt (x := WithLp.toLp 2 (x - y, s))
      ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show WithLp.toLp 2 (x - y, s) ∈ upperHalfSpaceSet E from hs))).differentiableAt
      (by simp)
    have hfn : (fun τ : ℝ ↦ poissonKernel τ (x - y)) =
        P_u ∘ fun τ : ℝ ↦ WithLp.toLp 2 (x - y, τ) := by
      ext τ; simp [P_u, toUpperHalfSpace_apply]
    rw [hfn]
    exact (hd.hasFDerivAt.comp_hasDerivAt s (hjt (x - y) s)).deriv
  have hP_f1 : DifferentiableAt ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x - y, t)) :=
    (hP_f1_cd.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show 0 < t from ht))).differentiableAt one_ne_zero
  have hd2 : deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ (x - y)) s) t =
      fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x - y, t)) v_t v_t := by
    rw [hP_ev.deriv_eq]
    have happ := ((ContinuousLinearMap.apply ℝ ℝ v_t).hasFDerivAt.comp_hasDerivAt t
      (hP_f1.hasFDerivAt.comp_hasDerivAt t (hjt (x - y) t))).deriv
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using happ
  have hvt_norm : ‖v_t‖ = 1 := by
    rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by norm_num, ← Real.sqrt_sq (norm_nonneg v_t)]
    congr 1; simp [v_t]
  rw [norm_mul, poissonKernelComplex_laplacian_eq_neg_timeDeriv2 (x - y) ht, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, hd2, ← Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x - y, t)) v_t v_t‖
      ≤ ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x - y, t)) v_t‖ * ‖v_t‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x - y, t))‖ * ‖v_t‖ * ‖v_t‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x - y, t))‖ := by rw [hvt_norm]; ring

/-- **Theorem 5(g) (`ℂ`-valued)**: for `f ∈ L^p(E; ℂ)` (`1 ≤ p ≤ ∞`) and `t > 0`,
`Δ_x (P_t ⋆ f)(x) = (f ⋆ℂ Δ_x P_t)(x)`. -/
theorem thm5g_complex {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ} (hf : MemLp f p volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Δ (fun w : E ↦ poissonExtensionComplex f w t) x =
      (f ⋆[ContinuousLinearMap.mul ℝ ℂ] Δ (poissonKernelComplex t : E → ℂ)) x := by
  obtain ⟨hre, him⟩ := memLp_re_im hf
  have h5re := thm5g hp hre x ht
  have h5im := thm5g hp him x ht
  have htail := integrable_tail_of_memLp hp hf
  have hlap := laplacian_poissonExtensionComplex_decomp hp hf x ht
  have hint_c :=
    integrable_mul_laplacian_poissonKernel_of_tail hf.aestronglyMeasurable htail x ht
  have hrhs_re : ((f ⋆[ContinuousLinearMap.mul ℝ ℂ] Δ (poissonKernelComplex t : E → ℂ)) x).re =
      ((fun y ↦ (f y).re) ⋆ Δ (fun w : E ↦ poissonKernel t w)) x := by
    rw [convolution_def, ← Complex.reCLM_apply]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← Complex.reCLM.integral_comp_comm hint_c, convolution_def]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp [laplacian_poissonKernelComplex_eq (x - y) ht])
  have hrhs_im : ((f ⋆[ContinuousLinearMap.mul ℝ ℂ] Δ (poissonKernelComplex t : E → ℂ)) x).im =
      ((fun y ↦ (f y).im) ⋆ Δ (fun w : E ↦ poissonKernel t w)) x := by
    rw [convolution_def, ← Complex.imCLM_apply]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← Complex.imCLM.integral_comp_comm hint_c, convolution_def]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp [laplacian_poissonKernelComplex_eq (x - y) ht])
  rw [hlap, h5re, h5im]
  apply Complex.ext <;> simp [mulICLM_apply, hrhs_re, hrhs_im]

end Theorem5

section PoissonKernelEuclid3

/-- **Explicit `d = 3` Poisson kernel** (`\eqref{eq14}`, `f.tex:508`):
`P_t(x) = π⁻² t (t² + ‖x‖²)⁻²`. -/
theorem poissonKernel_euclid3_eq (t : ℝ) (x : Euclid3) :
    poissonKernel t x = Real.pi ^ (-2 : ℝ) * t * (t ^ 2 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  rw [poissonKernel_def, finrank_euclideanSpace_fin]
  have harg : (((3 : ℕ) : ℝ) + 1) / 2 = (2 : ℝ) := by norm_num
  have hgam : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
    norm_num
  rw [harg, hgam, one_mul, add_comm (‖x‖ ^ 2) (t ^ 2)]

/-- On `Euclid3`, `ψ ⋆ℂ poissonKernelComplex t` agrees everywhere with
`poissonExtensionComplex`. -/
theorem convolution_poissonKernelComplex_eq_poissonExtensionComplex
    (ψ : Euclid3 → ℂ) (t : ℝ) (x : Euclid3) :
    (ψ ⋆ℂ poissonKernelComplex t) x = poissonExtensionComplex ψ x t :=
  convolution_poissonKernelComplex_eq_lsmul ψ t x

private lemma contDiff_poissonKernelComplex {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ⊤ (poissonKernelComplex t : Euclid3 → ℂ) := by
  have heq : (poissonKernelComplex t : Euclid3 → ℂ) =
      Complex.ofRealCLM ∘ (fun y : Euclid3 ↦ poissonKernel t y) := by
    ext y; simp [poissonKernelComplex_apply]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_poissonKernel_spatial ht)

private lemma hasDerivAt_dirVec_upperHalfSpace (j : Fin 3) (x : Euclid3) (t u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (x + s • dirVec j, t))
      (WithLp.toLp 2 (dirVec j, (0 : ℝ))) u := by
  let v_j : WithLp 2 (Euclid3 × ℝ) := WithLp.toLp 2 (dirVec j, (0 : ℝ))
  have h1 := ((hasDerivAt_id' u).smul_const v_j).const_add (WithLp.toLp 2 (x, t))
  have heq : (fun s : ℝ ↦ WithLp.toLp 2 (x, t) + s • v_j) =
      fun s ↦ WithLp.toLp 2 (x + s • dirVec j, t) := by
    ext s; apply (WithLp.equiv 2 (Euclid3 × ℝ)).injective; ext <;> simp [v_j]
  rw [heq] at h1
  simpa [v_j] using h1

private lemma norm_dirVec_upperHalfSpace (j : Fin 3) :
    ‖(WithLp.toLp 2 (dirVec j, (0 : ℝ)) : WithLp 2 (Euclid3 × ℝ))‖ = 1 := by
  rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by norm_num, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1; simp [norm_dirVec j]

private lemma partialDeriv_poissonKernelComplex_norm_le {t : ℝ} (ht : 0 < t) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (j : Fin 3) (x : Euclid3),
      ‖partialDeriv j (poissonKernelComplex t : Euclid3 → ℂ) x‖ ≤
        C₁ * (‖x‖ + t) ^ (-4 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_norm_fderiv_poissonKernel_le (E := Euclid3)
  rw [finrank_euclideanSpace_fin] at hbd
  refine ⟨C₁, hC₁, fun j x ↦ ?_⟩
  let P_u : WithLp 2 (Euclid3 × ℝ) → ℝ :=
    toUpperHalfSpace (fun (y : Euclid3) (s : ℝ) ↦ poissonKernel s y)
  let v_j : WithLp 2 (Euclid3 × ℝ) := WithLp.toLp 2 (dirVec j, (0 : ℝ))
  have hP_diff : DifferentiableAt ℝ P_u (WithLp.toLp 2 (x, t)) :=
    (contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet Euclid3).mem_nhds
      (show WithLp.toLp 2 (x, t) ∈ upperHalfSpaceSet Euclid3 from ht))).differentiableAt (by simp)
  have hP_diff0 : DifferentiableAt ℝ P_u (WithLp.toLp 2 (x + (0 : ℝ) • dirVec j, t)) := by
    simpa using hP_diff
  have hd_real : HasDerivAt (fun u : ℝ ↦ poissonKernel t (x + u • dirVec j))
      (fderiv ℝ P_u (WithLp.toLp 2 (x, t)) v_j) 0 := by
    have h0 := hP_diff0.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_dirVec_upperHalfSpace j x t 0)
    have hfn : (P_u ∘ fun s : ℝ ↦ WithLp.toLp 2 (x + s • dirVec j, t)) =
        fun s : ℝ ↦ poissonKernel t (x + s • dirVec j) := by
      ext s; simp [P_u, toUpperHalfSpace_apply]
    rw [hfn] at h0
    simpa using h0
  have hpd_eq : partialDeriv j (poissonKernelComplex t : Euclid3 → ℂ) x =
      Complex.ofRealCLM (fderiv ℝ P_u (WithLp.toLp 2 (x, t)) v_j) := by
    rw [partialDeriv_eq_deriv]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_real).deriv
  rw [hpd_eq, Complex.ofRealCLM_apply, Complex.norm_real]
  calc ‖fderiv ℝ P_u (WithLp.toLp 2 (x, t)) v_j‖
      ≤ ‖fderiv ℝ P_u (WithLp.toLp 2 (x, t))‖ * ‖v_j‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ P_u (WithLp.toLp 2 (x, t))‖ := by rw [norm_dirVec_upperHalfSpace j, mul_one]
    _ ≤ C₁ * (‖x‖ + t) ^ (-4 : ℝ) := (hbd x ht).trans_eq (by congr 2; norm_num)

private lemma partialDeriv2_poissonKernelComplex_norm_le {t : ℝ} (ht : 0 < t) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (j : Fin 3) (x : Euclid3),
      ‖partialDeriv2 j (poissonKernelComplex t : Euclid3 → ℂ) x‖ ≤
        C₂ * (‖x‖ + t) ^ (-5 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_norm_fderiv_fderiv_poissonKernel_le (E := Euclid3)
  rw [finrank_euclideanSpace_fin] at hbd
  refine ⟨C₂, hC₂, fun j x ↦ ?_⟩
  let P_u : WithLp 2 (Euclid3 × ℝ) → ℝ :=
    toUpperHalfSpace (fun (y : Euclid3) (s : ℝ) ↦ poissonKernel s y)
  let v_j : WithLp 2 (Euclid3 × ℝ) := WithLp.toLp 2 (dirVec j, (0 : ℝ))
  have hP_cd : ContDiffOn ℝ ⊤ P_u (upperHalfSpaceSet Euclid3) := contDiffOn_poissonKernel
  have hP_f1_cd : ContDiffOn ℝ 1 (fderiv ℝ P_u) (upperHalfSpaceSet Euclid3) :=
    hP_cd.fderiv_of_isOpen (isOpen_upperHalfSpaceSet Euclid3) (by simp)
  have hd_all : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ poissonKernel t (x + u • dirVec j))
      (fderiv ℝ P_u (WithLp.toLp 2 (x + s • dirVec j, t)) v_j) s := fun s ↦ by
    have hP_diff : DifferentiableAt ℝ P_u (WithLp.toLp 2 (x + s • dirVec j, t)) :=
      (hP_cd.contDiffAt ((isOpen_upperHalfSpaceSet Euclid3).mem_nhds
        (show WithLp.toLp 2 (x + s • dirVec j, t) ∈ upperHalfSpaceSet Euclid3 from
          ht))).differentiableAt (by simp)
    have h0 := hP_diff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dirVec_upperHalfSpace j x t s)
    have hfn : (P_u ∘ fun u : ℝ ↦ WithLp.toLp 2 (x + u • dirVec j, t)) =
        fun u : ℝ ↦ poissonKernel t (x + u • dirVec j) := by
      ext u; simp [P_u, toUpperHalfSpace_apply]
    rwa [hfn] at h0
  have hd_cplx : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ (poissonKernel t (x + u • dirVec j) : ℂ)) s) =
      fun s ↦ Complex.ofRealCLM (fderiv ℝ P_u (WithLp.toLp 2 (x + s • dirVec j, t)) v_j) := by
    ext s
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hd_all s)).deriv
  have hP_f1 : DifferentiableAt ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x, t)) := by
    simpa using (hP_f1_cd.contDiffAt ((isOpen_upperHalfSpaceSet Euclid3).mem_nhds
      (show WithLp.toLp 2 (x, t) ∈ upperHalfSpaceSet Euclid3 from ht))).differentiableAt
      one_ne_zero
  have hP_f1' : DifferentiableAt ℝ (fderiv ℝ P_u)
      (WithLp.toLp 2 (x + (0 : ℝ) • dirVec j, t)) := by
    simpa using hP_f1
  have hd2 : partialDeriv2 j (poissonKernelComplex t : Euclid3 → ℂ) x =
      Complex.ofRealCLM (fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x, t)) v_j v_j) := by
    rw [partialDeriv2_eq_deriv]
    simp_rw [poissonKernelComplex_apply]
    rw [hd_cplx]
    have hline_f1 := hP_f1'.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_dirVec_upperHalfSpace j x t 0)
    have hline : HasDerivAt
        (fun s : ℝ ↦ fderiv ℝ P_u (WithLp.toLp 2 (x + s • dirVec j, t)) v_j)
        (fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x, t)) v_j v_j) 0 := by
      have h0 := (ContinuousLinearMap.apply ℝ ℝ v_j).hasFDerivAt.comp_hasDerivAt 0 hline_f1
      simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using h0
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
  rw [hd2, Complex.ofRealCLM_apply, Complex.norm_real]
  calc ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x, t)) v_j v_j‖
      ≤ ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x, t)) v_j‖ * ‖v_j‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x, t))‖ * ‖v_j‖ * ‖v_j‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ P_u) (WithLp.toLp 2 (x, t))‖ := by
        rw [norm_dirVec_upperHalfSpace j]; ring
    _ ≤ C₂ * (‖x‖ + t) ^ (-5 : ℝ) := (hbd x ht).trans_eq (by congr 2; norm_num)

private lemma continuous_partialDeriv_of_contDiff {f : Euclid3 → ℂ} (hf : ContDiff ℝ ⊤ f)
    (j : Fin 3) : Continuous (partialDeriv j f) := by
  have heq : partialDeriv j f = fun x : Euclid3 ↦ fderiv ℝ f x (dirVec j) := by
    ext x
    rw [partialDeriv_def, ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
      (dirVec j)).lineDeriv]
  rw [heq]
  have hfd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := ⊤) (by simp)
  exact (hfd.clm_apply (contDiff_const (n := (⊤ : WithTop ℕ∞)))).continuous

private lemma continuous_partialDeriv2_of_contDiff {f : Euclid3 → ℂ} (hf : ContDiff ℝ ⊤ f)
    (j : Fin 3) : Continuous (partialDeriv2 j f) := by
  have heq : partialDeriv2 j f =
      fun x : Euclid3 ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (dirVec j)) x (dirVec j) := by
    ext x; exact partialDeriv2_eq_fderiv_fderiv (hf.contDiffAt.of_le (m := 2) (by simp))
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y : Euclid3 ↦ fderiv ℝ f y (dirVec j)) :=
    (hf.fderiv_right (m := ⊤) (by simp)).clm_apply (contDiff_const (n := (⊤ : WithTop ℕ∞)))
  exact ((h1.fderiv_right (m := ⊤) (by simp)).clm_apply
    (contDiff_const (n := (⊤ : WithTop ℕ∞)))).continuous

private lemma one_add_norm_mul_norm_add_rpow_le {t k : ℝ} (ht : 0 < t) (hk : 1 ≤ k)
    (x : Euclid3) :
    (1 + ‖x‖) * (‖x‖ + t) ^ (-k) ≤ (1 + t⁻¹) * t ^ (-(k - 1)) := by
  have hpos : 0 < ‖x‖ + t := by linarith [norm_nonneg x]
  have h1 : 1 + ‖x‖ ≤ (1 + t⁻¹) * (‖x‖ + t) := by
    have ht1 : 1 = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
    nlinarith [norm_nonneg x, inv_nonneg.mpr ht.le]
  have hsplit : (‖x‖ + t) ^ (-k) = (‖x‖ + t)⁻¹ * (‖x‖ + t) ^ (-(k - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
  have hpow : (‖x‖ + t) ^ (-(k - 1)) ≤ t ^ (-(k - 1)) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith [norm_nonneg x]) (by linarith)
  rw [hsplit]
  calc (1 + ‖x‖) * ((‖x‖ + t)⁻¹ * (‖x‖ + t) ^ (-(k - 1)))
      ≤ ((1 + t⁻¹) * (‖x‖ + t)) * ((‖x‖ + t)⁻¹ * (‖x‖ + t) ^ (-(k - 1))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 + t⁻¹) * (‖x‖ + t) ^ (-(k - 1)) := by
        rw [mul_assoc, ← mul_assoc (‖x‖ + t), mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 + t⁻¹) * t ^ (-(k - 1)) := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- For every `t > 0`, `poissonKernelComplex t : Euclid3 → ℂ` satisfies all hypotheses of
Theorem 2(b) (`thm3_of_thm2b`) with `G = ∅`. -/
theorem poissonKernel_admissible_thm2b {t : ℝ} (ht : 0 < t) :
    (∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j (poissonKernelComplex t) x) ∧
      MemLp (poissonKernelComplex t : Euclid3 → ℂ) 1 volume ∧
      MemLp (poissonKernelComplex t : Euclid3 → ℂ) 2 volume ∧
      (∀ j : Fin 3, MemLp (partialDeriv2 j (poissonKernelComplex t : Euclid3 → ℂ)) 2 volume) ∧
      (∀ j : Fin 3,
        MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv j (poissonKernelComplex t) x‖)
          ∞ volume) ∧
      (∀ j : Fin 3,
        MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv2 j (poissonKernelComplex t) x‖)
          ∞ volume) := by
  have hcd := contDiff_poissonKernelComplex ht
  have hw1 : MemLp (poissonKernelComplex t : Euclid3 → ℂ) 1 volume := by
    rw [memLp_one_iff_integrable]
    have heq : (poissonKernelComplex t : Euclid3 → ℂ) =
        Complex.ofRealCLM ∘ (poissonKernel t : Euclid3 → ℝ) := by
      ext y; simp [poissonKernelComplex_apply]
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp (integrable_poissonKernel ht)
  have hw2 : MemLp (poissonKernelComplex t : Euclid3 → ℂ) 2 volume := by
    have heq : (poissonKernelComplex t : Euclid3 → ℂ) =
        Complex.ofRealCLM ∘ (poissonKernel t : Euclid3 → ℝ) := by
      ext y; simp [poissonKernelComplex_apply]
    rw [heq]
    exact Complex.ofRealCLM.comp_memLp'
      (memLp_two_poissonKernel_fin_three finrank_euclideanSpace_fin ht)
  obtain ⟨C₁, hC₁, hbd1⟩ := partialDeriv_poissonKernelComplex_norm_le ht
  obtain ⟨C₂, hC₂, hbd2⟩ := partialDeriv2_poissonKernelComplex_norm_le ht
  refine ⟨fun j x ↦ ContDiffAt.secondPartialDifferentiableAt
      ((hcd.contDiffAt (x := x)).of_le (m := 2) (by simp)),
    hw1, hw2, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hcont : Continuous (partialDeriv2 j (poissonKernelComplex t : Euclid3 → ℂ)) :=
      continuous_partialDeriv2_of_contDiff hcd j
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    have hint : Integrable (fun x : Euclid3 ↦ C₂ ^ 2 * (t ^ 2 + ‖x‖ ^ 2) ^ (-(10 : ℝ) / 2))
        volume :=
      (TauCeti.integrable_rpow_neg_sq_add_norm_sq volume ht.ne' (r := 10)
        (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul (C₂ ^ 2)
    refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq_le : t ^ 2 + ‖x‖ ^ 2 ≤ (‖x‖ + t) ^ 2 := by
      nlinarith [norm_nonneg x, ht]
    have hpow_le : (‖x‖ + t) ^ (-10 : ℝ) ≤ (t ^ 2 + ‖x‖ ^ 2) ^ (-(10 : ℝ) / 2) := by
      have h1 : (‖x‖ + t) ^ (-10 : ℝ) = ((‖x‖ + t) ^ 2) ^ (-(10 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (‖x‖ + t) 2, ← Real.rpow_mul (by linarith [norm_nonneg x])]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by norm_num)
    calc ‖partialDeriv2 j (poissonKernelComplex t) x‖ ^ 2
        ≤ (C₂ * (‖x‖ + t) ^ (-5 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbd2 j x) 2
      _ = C₂ ^ 2 * (‖x‖ + t) ^ (-10 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((‖x‖ + t) ^ (-5 : ℝ)) 2,
            ← Real.rpow_mul (by linarith [norm_nonneg x])]
          norm_num
      _ ≤ C₂ ^ 2 * (t ^ 2 + ‖x‖ ^ 2) ^ (-(10 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (sq_nonneg C₂)
  · have hcont : Continuous
        (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv j (poissonKernelComplex t) x‖) :=
      (continuous_const.add continuous_norm).mul (continuous_partialDeriv_of_contDiff hcd j).norm
    refine memLp_top_of_bound hcont.aestronglyMeasurable
      (C₁ * ((1 + t⁻¹) * t ^ (-(3 : ℝ)))) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    calc (1 + ‖x‖) * ‖partialDeriv j (poissonKernelComplex t) x‖
        ≤ (1 + ‖x‖) * (C₁ * (‖x‖ + t) ^ (-4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbd1 j x) (by positivity)
      _ = C₁ * ((1 + ‖x‖) * (‖x‖ + t) ^ (-4 : ℝ)) := by ring
      _ ≤ C₁ * ((1 + t⁻¹) * t ^ (-((4 : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (one_add_norm_mul_norm_add_rpow_le ht (by norm_num) x) hC₁.le
      _ = C₁ * ((1 + t⁻¹) * t ^ (-(3 : ℝ))) := by norm_num
  · have hcont : Continuous
        (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv2 j (poissonKernelComplex t) x‖) :=
      (continuous_const.add continuous_norm).mul
        (continuous_partialDeriv2_of_contDiff hcd j).norm
    refine memLp_top_of_bound hcont.aestronglyMeasurable
      (C₂ * ((1 + t⁻¹) * t ^ (-(4 : ℝ)))) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    calc (1 + ‖x‖) * ‖partialDeriv2 j (poissonKernelComplex t) x‖
        ≤ (1 + ‖x‖) * (C₂ * (‖x‖ + t) ^ (-5 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbd2 j x) (by positivity)
      _ = C₂ * ((1 + ‖x‖) * (‖x‖ + t) ^ (-5 : ℝ)) := by ring
      _ ≤ C₂ * ((1 + t⁻¹) * t ^ (-((5 : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (one_add_norm_mul_norm_add_rpow_le ht (by norm_num) x) hC₂.le
      _ = C₂ * ((1 + t⁻¹) * t ^ (-(4 : ℝ))) := by norm_num

end PoissonKernelEuclid3

section Theorem6
private lemma coordLaplacian_poissonKernelComplex_eq_neg_timeDeriv2 (y : Euclid3) {t : ℝ}
    (ht : 0 < t) :
    coordLaplacian (poissonKernelComplex t : Euclid3 → ℂ) y =
      -((deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) t : ℝ) : ℂ) := by
  rw [coordLaplacian_eq_laplacian
    ((contDiff_poissonKernelComplex ht).contDiffAt.of_le (m := 2) (by simp)),
    poissonKernelComplex_laplacian_eq_neg_timeDeriv2 y ht]

private lemma deriv_deriv_ofReal_poissonKernel (y : Euclid3) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ (poissonKernel τ y : ℂ)) s) t =
      ((deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) t : ℝ) : ℂ) := by
  let P_u : WithLp 2 (Euclid3 × ℝ) → ℝ :=
    toUpperHalfSpace (fun (w : Euclid3) (s : ℝ) ↦ poissonKernel s w)
  have hP_cd : ContDiffOn ℝ ⊤ P_u (upperHalfSpaceSet Euclid3) := contDiffOn_poissonKernel
  have hline_cd : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ poissonKernel s y) (Ioi (0 : ℝ)) := by
    have hmap : MapsTo (fun s : ℝ ↦ WithLp.toLp 2 (y, s)) (Ioi 0) (upperHalfSpaceSet Euclid3) :=
      fun s hs ↦ hs
    have haff : ContDiff ℝ ⊤ (fun s : ℝ ↦ WithLp.toLp 2 (y, s)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Euclid3 ℝ).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id))
    have hcomp : (fun s : ℝ ↦ poissonKernel s y) = P_u ∘ fun s ↦ WithLp.toLp 2 (y, s) := by
      ext s; simp [P_u, toUpperHalfSpace_apply]
    rw [hcomp]; exact hP_cd.comp haff.contDiffOn hmap
  have hd1 : ∀ᶠ s : ℝ in 𝓝 t, HasDerivAt (fun τ : ℝ ↦ poissonKernel τ y)
      (deriv (fun τ : ℝ ↦ poissonKernel τ y) s) s :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      ((hline_cd.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hd1_ev : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ (poissonKernel τ y : ℂ)) s) =ᶠ[𝓝 t]
      fun s ↦ Complex.ofReal (deriv (fun τ : ℝ ↦ poissonKernel τ y) s) :=
    hd1.mono fun s hs ↦ by
      have h0 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hs).deriv
      have hcomp : (⇑Complex.ofRealCLM ∘ fun τ : ℝ ↦ poissonKernel τ y) =
          fun τ : ℝ ↦ (poissonKernel τ y : ℂ) := by ext τ; rfl
      rw [hcomp] at h0
      exact h0
  have hd2_real : HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s)
      (deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) t) t := by
    have hderiv_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s)
        (Ioi (0 : ℝ)) := hline_cd.deriv_of_isOpen isOpen_Ioi (by simp)
    exact ((hderiv_cd.contDiffAt (Ioi_mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2_real).deriv
  have hcomp : (⇑Complex.ofRealCLM ∘ fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) =
      fun s : ℝ ↦ Complex.ofReal (deriv (fun τ : ℝ ↦ poissonKernel τ y) s) := funext fun _ ↦ rfl
  rw [hcomp] at h1
  exact (Filter.EventuallyEq.deriv_eq hd1_ev).trans h1

private lemma memLp_two_coulombSubNuclear {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (a : Fin n) :
    MemLp (fun y : Euclid3 ↦
      (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y) 2 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hqψ : MemLp (fun y : Euclid3 ↦ coulombPotential ψ y * ψ a y) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun y : Euclid3 ↦ coulombPotential ψ y * ψ a y) volume :=
      (memLp_infty_coulombPotential hψ).aestronglyMeasurable.mul (hcs.2.2.1 a).aestronglyMeasurable
    refine (hcs.2.2.1 a).of_le_mul (c := 4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1))
      hmeas (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coulombPotential_norm_le hψ y) (norm_nonneg _)
  have hpψ : MemLp (fun y : Euclid3 ↦ (nuclearPotential Z ξ y : ℂ) * ψ a y) 2 volume :=
    memLp_two_nuclearPotential_mul Z ξ hψ a
  have heq : (fun y : Euclid3 ↦
      (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y) =
      fun y ↦ coulombPotential ψ y * ψ a y - (nuclearPotential Z ξ y : ℂ) * ψ a y := by
    ext y; ring
  rw [heq]; exact hqψ.sub hpψ

private lemma memLp_two_exchangeMul {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) :
    MemLp (fun y : Euclid3 ↦ exchangeKernel ψ a c y * ψ c y) 2 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hmeas : AEStronglyMeasurable (fun y : Euclid3 ↦ exchangeKernel ψ a c y * ψ c y) volume :=
    (memLp_infty_exchangeKernel hψ a c).aestronglyMeasurable.mul
      (hcs.2.2.1 c).aestronglyMeasurable
  refine (hcs.2.2.1 c).of_le_mul (c := 2 * Real.sqrt Real.pi + 1)
    hmeas (.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (exchangeKernel_norm_le hψ a c y) (norm_nonneg _)

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {g : ι → Euclid3 → ℂ}
    (hg : ∀ c ∈ s, Integrable (g c) volume) :
    Integrable (fun y : Euclid3 ↦ ∑ c ∈ s, g c y) volume ∧
      ∫ y : Euclid3, (∑ c ∈ s, g c y) = ∑ c ∈ s, ∫ y : Euclid3, g c y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)
    have ha_int := hg a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert ha]; exact ha_int.add hs_int
    · simp only [Finset.sum_insert ha, integral_add ha_int hs_int, hs_eq]

private lemma eLpNorm_two_eq_one_of_isClosedShellOrbitals {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a : Fin n) :
    (eLpNorm (ψ a) 2 volume).toReal = 1 := by
  have ha := ((isClosedShellOrbitals_iff ψ).1 hψ).2.2.1 a
  have hsq_int : Integrable (fun x : Euclid3 ↦ ‖ψ a x‖ ^ 2) volume := by
    have h0 := ha.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  have heq : eLpNorm (ψ a) 2 volume =
      ENNReal.ofReal (Real.sqrt (∫ x : Euclid3, ‖ψ a x‖ ^ 2)) := by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top ha.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat]
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ofReal_norm]
  rw [heq, integral_norm_sq_eq_one_of_isClosedShellOrbitals hψ a, Real.sqrt_one,
    ENNReal.ofReal_one, ENNReal.toReal_one]

private lemma eLpNorm_two_poissonKernelComplex {t : ℝ} (ht : 0 < t) :
    (eLpNorm (poissonKernelComplex t : Euclid3 → ℂ) 2 volume).toReal =
      (2 * Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ))⁻¹ := by
  have hm_c : AEStronglyMeasurable (poissonKernelComplex t : Euclid3 → ℂ) volume :=
    (contDiff_poissonKernelComplex ht).continuous.aestronglyMeasurable
  have hm_r : AEStronglyMeasurable (poissonKernel t : Euclid3 → ℝ) volume :=
    (continuous_poissonKernel ht).aestronglyMeasurable
  have heq : eLpNorm (poissonKernelComplex t : Euclid3 → ℂ) 2 volume =
      eLpNorm (poissonKernel t : Euclid3 → ℝ) 2 volume := by
    rw [← eLpNorm_norm _ hm_c, ← eLpNorm_norm _ hm_r]
    congr 1; ext x; simp [poissonKernelComplex_apply, Complex.norm_real]
  rw [heq]
  exact eLpNorm_two_poissonKernel_fin_three finrank_euclideanSpace_fin ht

/-- **Theorem 6(a)** (repaired unnumbered display in `f.tex:540–542`): for `t > 0`,
`2 ε_a (ψ_a ⋆ℂ P_t)(x) = (ψ_a ⋆ℂ ∂_t² P_t)(x) + (((q - p) ψ_a) ⋆ℂ P_t)(x)
  - 2 ∑_c ((s_{a, c} ψ_c) ⋆ℂ P_t)(x)`. -/
theorem thm6a {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (hψ_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a) x)
    (hψ2_top : ∀ a : Fin n, ∀ j : Fin 3, MemLp (partialDeriv2 j (ψ a)) ∞ volume)
    (a : Fin n) {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    2 * (ε a : ℂ) * (ψ a ⋆ℂ poissonKernelComplex t) x =
      (ψ a ⋆ℂ fun y : Euclid3 ↦
        (deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) t : ℂ)) x +
        ((fun y : Euclid3 ↦
          (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y) ⋆ℂ
            poissonKernelComplex t) x -
        2 * ∑ c : Fin n,
          ((fun y : Euclid3 ↦ exchangeKernel ψ a c y * ψ c y) ⋆ℂ poissonKernelComplex t) x := by
  have hadm := poissonKernel_admissible_thm2b ht
  have h3 := thm3_of_thm2b hψ hhf hG hψ_diff hψ2_top (fun j x _ ↦ hadm.1 j x)
    hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2
  have h3ax := h3.2.2.1 a x
  have hlap_neg : -(ψ a ⋆ℂ coordLaplacian (poissonKernelComplex t : Euclid3 → ℂ)) x =
      (ψ a ⋆ℂ fun y : Euclid3 ↦
        (deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) t : ℂ)) x := by
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [coordLaplacian_poissonKernelComplex_eq_neg_timeDeriv2 (x - y) ht, mul_neg, neg_neg,
      deriv_deriv_ofReal_poissonKernel (x - y) ht]
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  let f1 : Euclid3 → ℂ := fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y
  let g : Fin n → Euclid3 → ℂ := fun c y ↦ exchangeKernel ψ a c y * ψ c y
  have hf1_int : Integrable (fun y : Euclid3 ↦ f1 y * poissonKernelComplex t (x - y)) volume :=
    (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
      (memLp_two_coulombSubNuclear Z ξ hψ a) hadm.2.2.1 x).integrable
  have hg_int : ∀ c : Fin n,
      Integrable (fun y : Euclid3 ↦ g c y * poissonKernelComplex t (x - y)) volume := fun c ↦
    (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
      (memLp_two_exchangeMul hψ a c) hadm.2.2.1 x).integrable
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integral_finset_sum_fun Finset.univ (g := fun c y ↦ g c y * poissonKernelComplex t (x - y))
      fun c _ ↦ hg_int c
  have hsplit : ((fun y ↦ f1 y - 2 * ∑ c : Fin n, g c y) ⋆ℂ poissonKernelComplex t) x =
      (f1 ⋆ℂ poissonKernelComplex t) x -
        2 * ∑ c : Fin n, (g c ⋆ℂ poissonKernelComplex t) x := by
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    have heq :
        (fun y : Euclid3 ↦ (f1 y - 2 * ∑ c : Fin n, g c y) * poissonKernelComplex t (x - y)) =
        fun y ↦ f1 y * poissonKernelComplex t (x - y) -
          2 * ∑ c : Fin n, (g c y * poissonKernelComplex t (x - y)) := by
      ext y; simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [heq, integral_sub hf1_int (hsum_int.const_mul 2), integral_const_mul, hsum_eq]
  rw [h3ax, hsplit]
  linear_combination hlap_neg

/-- **Theorem 6(b), sharp Cauchy–Schwarz bound**: for `t > 0`,
`‖(ψ_a ⋆ℂ P_t)(x)‖ ≤ (2 √2 π t^{3/2})⁻¹`. -/
theorem thm6b_sharp {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    (a : Fin n) {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    ‖(ψ a ⋆ℂ poissonKernelComplex t) x‖ ≤
      (2 * Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ))⁻¹ := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hbd := MeasureTheory.norm_convolution_le_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℂ)
    (hcs.2.2.1 a) (poissonKernel_admissible_thm2b ht).2.2.1 x
  have hop : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
  have hnorm_le : ‖ContinuousLinearMap.mul ℝ ℂ‖ * (eLpNorm (ψ a) 2 volume).toReal ≤ 1 := by
    rw [eLpNorm_two_eq_one_of_isClosedShellOrbitals hψ a, mul_one]; exact hop
  calc ‖(ψ a ⋆ℂ poissonKernelComplex t) x‖
      ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * (eLpNorm (ψ a) 2 volume).toReal *
          (eLpNorm (poissonKernelComplex t : Euclid3 → ℂ) 2 volume).toReal := hbd
    _ ≤ 1 * (eLpNorm (poissonKernelComplex t : Euclid3 → ℂ) 2 volume).toReal :=
        mul_le_mul_of_nonneg_right hnorm_le ENNReal.toReal_nonneg
    _ = (2 * Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ))⁻¹ := by
        rw [one_mul, eLpNorm_two_poissonKernelComplex ht]

/-- **Theorem 6(b)** (`f.tex:544`): for `t > 0`, `‖(ψ_a ⋆ℂ P_t)(x)‖ ≤ (√2 π t^{3/2})⁻¹`. -/
theorem thm6b {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    (a : Fin n) {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    ‖(ψ a ⋆ℂ poissonKernelComplex t) x‖ ≤
      (Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ))⁻¹ := by
  have hpos : 0 < Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ) := by positivity
  refine (thm6b_sharp hψ a ht x).trans ?_
  rw [show 2 * Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ) =
    2 * (Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ)) by ring]
  exact inv_anti₀ hpos (by linarith)

/-- `L^∞` seminorm form of `thm6b_sharp`. -/
theorem thm6b_sharp_eLpNorm {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    (a : Fin n) {t : ℝ} (ht : 0 < t) :
    eLpNorm (ψ a ⋆ℂ poissonKernelComplex t) ∞ volume ≤
      ENNReal.ofReal (2 * Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ))⁻¹ := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hcont : Continuous (ψ a ⋆ℂ poissonKernelComplex t) :=
    (MeasureTheory.uniformContinuous_convolution_of_memLp (ContinuousLinearMap.mul ℝ ℂ)
      (hcs.2.2.1 a) (poissonKernel_admissible_thm2b ht).2.2.1).continuous
  rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ thm6b_sharp hψ a ht x)

/-- `L^∞` seminorm form of `thm6b`. -/
theorem thm6b_eLpNorm {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    (a : Fin n) {t : ℝ} (ht : 0 < t) :
    eLpNorm (ψ a ⋆ℂ poissonKernelComplex t) ∞ volume ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ))⁻¹ := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hcont : Continuous (ψ a ⋆ℂ poissonKernelComplex t) :=
    (MeasureTheory.uniformContinuous_convolution_of_memLp (ContinuousLinearMap.mul ℝ ℂ)
      (hcs.2.2.1 a) (poissonKernel_admissible_thm2b ht).2.2.1).continuous
  rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ thm6b hψ a ht x)

/-- **Theorem 6(c)** (`f.tex:545`): `‖ψ_a ⋆ℂ P_t - ψ_a‖₂ → 0` as `t → 0⁺`. -/
theorem thm6c {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (a : Fin n) :
    Tendsto (fun t : ℝ ↦ eLpNorm ((ψ a ⋆ℂ poissonKernelComplex t) - ψ a) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  refine (thm5b_complex (p := 2) (by norm_num) (by norm_num) (hcs.2.2.1 a)).congr fun t ↦ ?_
  refine eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
  rw [Pi.sub_apply]
  exact congrArg (· - ψ a x)
    (convolution_poissonKernelComplex_eq_poissonExtensionComplex (ψ a) t x).symm

/-- **Theorem 6(d)** (`f.tex:546`): for `t > 0`, `∇² (ψ_a ⋆ℂ P_t) + (ψ_a ⋆ℂ ∂_t² P_t) = 0`, and
`(ψ_a ⋆ℂ P_t)(x) → ψ_a(x)` as `t → 0⁺` for every `x ∈ ℝ³` (matching `u_{a,0} = ψ_a`). -/
theorem thm6d {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (a : Fin n) :
    (∀ (x : Euclid3) {t : ℝ}, 0 < t →
      coordLaplacian (ψ a ⋆ℂ poissonKernelComplex t) x +
        (ψ a ⋆ℂ fun y : Euclid3 ↦
          (deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) t : ℂ)) x = 0) ∧
      (∀ x : Euclid3,
        Tendsto (fun t : ℝ ↦ (ψ a ⋆ℂ poissonKernelComplex t) x) (𝓝[>] 0) (𝓝 (ψ a x))) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  refine ⟨fun x {t} ht ↦ ?_, fun x ↦ ?_⟩
  · have hfn : (ψ a ⋆ℂ poissonKernelComplex t) = fun w ↦ poissonExtensionComplex (ψ a) w t := by
      ext w; exact convolution_poissonKernelComplex_eq_poissonExtensionComplex (ψ a) t w
    have hcd : ContDiff ℝ 2 (ψ a ⋆ℂ poissonKernelComplex t) := by
      rw [hfn]; exact contDiff_two_poissonExtensionComplex (p := 2) (by norm_num) (hcs.2.2.1 a) ht
    have h5g := thm5g_complex (p := 2) (by norm_num) (hcs.2.2.1 a) x ht
    rw [coordLaplacian_eq_laplacian hcd.contDiffAt, hfn, h5g]
    have heq : (ψ a ⋆ℂ fun y : Euclid3 ↦
        (deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ y) s) t : ℂ)) x =
        -((ψ a ⋆ℂ Δ (poissonKernelComplex t : Euclid3 → ℂ)) x) := by
      simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [poissonKernelComplex_laplacian_eq_neg_timeDeriv2 (x - y) ht,
        deriv_deriv_ofReal_poissonKernel (x - y) ht, mul_neg, neg_neg]
    rw [heq, add_neg_cancel]
  · exact (thm5c_continuousAt_vertical_complex (p := 2) (by norm_num) (hcs.2.2.1 a)
      (hcs.1 a).continuousAt).congr fun t ↦
        (convolution_poissonKernelComplex_eq_poissonExtensionComplex (ψ a) t x).symm

/-- **Theorem 6(e)** (`f.tex:547-552`): if `ψ_a` vanishes at infinity, then its closed upper
half-space Poisson extension vanishes at infinity on `closedUpperHalfSpaceSet Euclid3`, is the
unique `C₀` harmonic function on `upperHalfSpaceSet Euclid3` with boundary trace `ψ_a`, and
`ψ_a ⋆ℂ P_t → ψ_a` uniformly on `ℝ³` as `t → 0⁺`. -/
theorem thm6e {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (a : Fin n)
    (ha_c0 : Tendsto (ψ a) (cocompact Euclid3) (𝓝 0)) :
    Tendsto (poissonExtensionClosedComplex (ψ a))
        (cocompact (WithLp 2 (Euclid3 × ℝ)) ⊓ 𝓟 (closedUpperHalfSpaceSet Euclid3)) (𝓝 0) ∧
      (∀ {w : Euclid3 → ℝ → ℂ}, IsHarmonicOnUpperHalfSpaceComplex w →
        (∀ x₀ : Euclid3, Tendsto (toUpperHalfSpaceComplex w)
          (𝓝[upperHalfSpaceSet Euclid3] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (ψ a x₀))) →
        Tendsto (toUpperHalfSpaceComplex w)
          (cocompact (WithLp 2 (Euclid3 × ℝ)) ⊓ 𝓟 (upperHalfSpaceSet Euclid3)) (𝓝 0) →
        ∀ (x : Euclid3) {t : ℝ}, 0 < t → w x t = (ψ a ⋆ℂ poissonKernelComplex t) x) ∧
      TendstoUniformly (fun t : ℝ ↦ ψ a ⋆ℂ poissonKernelComplex t) (ψ a) (𝓝[>] 0) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have htop : MemLp (ψ a) ∞ volume :=
    memLp_top_of_bound (hcs.1 a).aestronglyMeasurable 1 (.of_forall (hcs.2.1 a))
  have huc : UniformContinuous (ψ a) := (hcs.1 a).uniformContinuous_of_tendsto_cocompact ha_c0
  refine ⟨thm5f_cocompact_complex (hcs.1 a) ha_c0,
    fun {w} hw_harm hw_bdry hw_c0 x {t} ht ↦ ?_, ?_⟩
  · rw [convolution_poissonKernelComplex_eq_poissonExtensionComplex]
    exact thm5f_unique_complex (hcs.1 a) ha_c0 hw_harm hw_bdry hw_c0 x ht
  · have hfn : (fun t : ℝ ↦ ψ a ⋆ℂ poissonKernelComplex t) =
        fun t : ℝ ↦ fun x : Euclid3 ↦ poissonExtensionComplex (ψ a) x t := by
      ext t x; exact convolution_poissonKernelComplex_eq_poissonExtensionComplex (ψ a) t x
    rw [hfn]
    exact thm5e_complex htop huc

/-- **Theorem 6(f)** (`InnerProductSpace.laplacian` `Δ` form, `f.tex:555`, stray `f` removed):
for `t > 0`, `Δ (ψ_a ⋆ℂ P_t)(x) = (ψ_a ⋆ℂ Δ P_t)(x)`. -/
theorem thm6f_laplacian {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    (a : Fin n) {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    Δ (ψ a ⋆ℂ poissonKernelComplex t) x =
      (ψ a ⋆ℂ Δ (poissonKernelComplex t : Euclid3 → ℂ)) x := by
  have hfn : (ψ a ⋆ℂ poissonKernelComplex t) = fun w ↦ poissonExtensionComplex (ψ a) w t :=
    funext (convolution_poissonKernelComplex_eq_poissonExtensionComplex (ψ a) t)
  rw [hfn]
  exact thm5g_complex (p := 2) (by norm_num) (((isClosedShellOrbitals_iff ψ).1 hψ).2.2.1 a) x ht

/-- **Theorem 6(f)** (`coordLaplacian` form, `f.tex:555`, stray `f` removed): for `t > 0`,
`∇² (ψ_a ⋆ℂ P_t)(x) = (ψ_a ⋆ℂ ∇² P_t)(x)`. -/
theorem thm6f {n : ℕ} {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ)
    (a : Fin n) {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    coordLaplacian (ψ a ⋆ℂ poissonKernelComplex t) x =
      (ψ a ⋆ℂ coordLaplacian (poissonKernelComplex t)) x := by
  have hfn : (ψ a ⋆ℂ poissonKernelComplex t) = fun w ↦ poissonExtensionComplex (ψ a) w t :=
    funext (convolution_poissonKernelComplex_eq_poissonExtensionComplex (ψ a) t)
  have hcd : ContDiff ℝ 2 (ψ a ⋆ℂ poissonKernelComplex t) := by
    rw [hfn]; exact contDiff_two_poissonExtensionComplex (p := 2) (by norm_num)
      (((isClosedShellOrbitals_iff ψ).1 hψ).2.2.1 a) ht
  have hlapP : Δ (poissonKernelComplex t : Euclid3 → ℂ) =
      coordLaplacian (poissonKernelComplex t : Euclid3 → ℂ) := funext fun y ↦
    (coordLaplacian_eq_laplacian
      ((contDiff_poissonKernelComplex ht).contDiffAt.of_le (m := 2) (by simp))).symm
  rw [coordLaplacian_eq_laplacian hcd.contDiffAt, thm6f_laplacian hψ a ht x, hlapP]

end Theorem6

end Papers.arxiv_2408_07708
