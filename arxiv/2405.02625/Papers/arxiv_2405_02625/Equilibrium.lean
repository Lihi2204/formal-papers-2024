module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Equilibrium Measure for Weakly Interacting Particle Systems

Formalizes Section 3, Lemma 3.1 (`\label{lem:equilibrium}`) of Padilla-Garza, Peilen, and Thoma
(`arXiv:2405.02625`):
- Fourier representation and nonnegativity of the pairwise interaction energy
  `interactionEnergy g μ` for finite measures `μ` (`interactionEnergy_eq_integral_fourier`,
  `interactionEnergy_nonneg`);
- strict positivity of the quadratic energy form on nonzero signed differences of distinct
  probability measures (`interactionEnergy_sub_pos_of_ne`), yielding strict convexity of the
  mean-field functional `meanFieldEnergy g V` (`strictConvex_meanFieldEnergy`);
- existence and uniqueness of the equilibrium measure `equilibriumMeasure` minimizing
  `meanFieldEnergy g V` over probability measures (`existsUnique_equilibriumMeasure`), via
  coercive tightness, Prokhorov compactness, weak lower semicontinuity, and strict convexity;
- the Euler–Lagrange variational inequality and almost-everywhere equality on the support
  (`equilibrium_euler_lagrange_ge`, `equilibrium_euler_lagrange_ae_eq`), together with compactness
  of the topological support (`isCompact_tsupport_equilibriumMeasure`).

## Main declarations

- `Papers.«arxiv-2405.02625».interactionEnergy_eq_integral_fourier`: Fourier representation of
  `interactionEnergy g μ`.
- `Papers.«arxiv-2405.02625».interactionEnergy_nonneg`: nonnegativity of `interactionEnergy g μ`.
- `Papers.«arxiv-2405.02625».interactionEnergy_sub_pos_of_ne`: strict positivity of the quadratic
  form on distinct probability measures.
- `Papers.«arxiv-2405.02625».strictConvex_meanFieldEnergy`: strict convexity of
  `meanFieldEnergy g V` on probability measures with `V`-finite first moment.
- `Papers.«arxiv-2405.02625».existsUnique_equilibriumMeasure`,
  `Papers.«arxiv-2405.02625».equilibriumMeasure`,
  `Papers.«arxiv-2405.02625».equilibriumConstant`: existence, uniqueness, and Lagrange multiplier
  of the equilibrium measure.
- `Papers.«arxiv-2405.02625».equilibrium_euler_lagrange_ge`,
  `Papers.«arxiv-2405.02625».equilibrium_euler_lagrange_ae_eq`: Euler–Lagrange characterization.
- `Papers.«arxiv-2405.02625».isCompact_tsupport_equilibriumMeasure`: compactness of the
  topological support `(equilibriumMeasure hg hV : Measure (Space d)).support`.

## Source correspondence

- `main.tex` (`arXiv:2405.02625`), Section 3:
  - `\label{lem:equilibrium}`, `\label{ELeq}`, `\label{eq:equilibriumconstant}`:
    `existsUnique_equilibriumMeasure`, `equilibriumMeasure`, `equilibriumConstant`,
    `equilibrium_euler_lagrange_ge`, `equilibrium_euler_lagrange_ae_eq`,
    `isCompact_tsupport_equilibriumMeasure`.
-/

@[expose] public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset FourierTransform NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

/-! ### Helper properties of weakly interacting kernels and Fourier transforms -/

section FourierHelpers

variable {d : ℕ} {g : Space d → ℝ}

private lemma integrable_kernel_sub (hg : IsWeaklyInteracting g) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : Space d × Space d ↦ g (p.1 - p.2)) (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : Space d × Space d ↦ g (p.1 - p.2)) (μ.prod ν) :=
    (hg.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  refine Integrable.of_bound hmeas (g 0) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
  exact hg.le_zero _

private lemma fourier_kernel_eq_ofReal_re (hg : IsWeaklyInteracting g) (ξ : Space d) :
    𝓕 (fun x ↦ (g x : ℂ)) ξ = ((𝓕 (fun x ↦ (g x : ℂ)) ξ).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [hg.fourier_im_eq_zero ξ]

private lemma integrable_fourier_re (hg : IsWeaklyInteracting g) :
    Integrable (fun ξ : Space d ↦ (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume :=
  Complex.reCLM.integrable_comp hg.fourier_integrable

private def fourierDual (μ : Measure (Space d)) (ξ : Space d) : ℂ :=
  ∫ x : Space d, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ

private lemma norm_fourierDual_le (μ : Measure (Space d)) [IsFiniteMeasure μ] (ξ : Space d) :
    ‖fourierDual μ ξ‖ ≤ μ.real Set.univ := by
  have h : ‖∫ x : Space d, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ‖ ≤ (1 : ℝ) * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const
      (ae_of_all _ fun x : Space d ↦ by simp [Circle.norm_coe])
  simpa [fourierDual] using h

private lemma continuous_fourierDual (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Continuous (fourierDual μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro ξ
    have hcont : Continuous fun x : Space d ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) := by fun_prop
    exact hcont.aestronglyMeasurable
  · intro ξ
    exact ae_of_all _ fun x ↦ by simp [Circle.norm_coe]
  · refine ae_of_all _ fun x ↦ ?_
    fun_prop

private lemma fourierDual_eq_charFun (μ : Measure (Space d)) (ξ : Space d) :
    fourierDual μ ξ = charFun μ ((-2 * Real.pi) • ξ) := by
  simp only [fourierDual, charFun_apply]
  congr 1 with x
  rw [Real.fourierChar_apply]
  congr 1
  simp only [inner_smul_right]
  push_cast
  ring

private lemma cross_interaction_eq_integral_fourier (hg : IsWeaklyInteracting g)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod ν)) =
      ∫ ξ : Space d,
        (starRingEnd ℂ (fourierDual μ ξ) * fourierDual ν ξ).re *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re := by
  have hprod_fin : IsFiniteMeasure (μ.prod ν) := inferInstance
  have hF_meas : AEStronglyMeasurable
      (fun q : (Space d × Space d) × Space d ↦
        (𝐞 ⟪q.2, q.1.1 - q.1.2⟫) • 𝓕 (fun y ↦ (g y : ℂ)) q.2) ((μ.prod ν).prod volume) := by
    have h1 : Continuous fun q : (Space d × Space d) × Space d ↦
        (𝐞 ⟪q.2, q.1.1 - q.1.2⟫ : ℂ) := by fun_prop
    have h2 : AEStronglyMeasurable
        (fun q : (Space d × Space d) × Space d ↦ 𝓕 (fun y ↦ (g y : ℂ)) q.2)
        ((μ.prod ν).prod volume) :=
      hg.fourier_integrable.aestronglyMeasurable.comp_snd
    have hmul : AEStronglyMeasurable
        (fun q : (Space d × Space d) × Space d ↦
          (𝐞 ⟪q.2, q.1.1 - q.1.2⟫ : ℂ) * 𝓕 (fun y ↦ (g y : ℂ)) q.2) ((μ.prod ν).prod volume) :=
      h1.aestronglyMeasurable.mul h2
    simpa only [Circle.smul_def, smul_eq_mul] using hmul
  have hF_dom : Integrable
      (fun q : (Space d × Space d) × Space d ↦ ‖𝓕 (fun y ↦ (g y : ℂ)) q.2‖)
      ((μ.prod ν).prod volume) := by
    simpa using (integrable_const (μ := μ.prod ν) (1 : ℝ)).mul_prod hg.fourier_integrable.norm
  have hF_int : Integrable
      (fun q : (Space d × Space d) × Space d ↦
        (𝐞 ⟪q.2, q.1.1 - q.1.2⟫) • 𝓕 (fun y ↦ (g y : ℂ)) q.2) ((μ.prod ν).prod volume) := by
    refine hF_dom.mono' hF_meas (ae_of_all _ fun q ↦ ?_)
    simp [Circle.norm_smul]
  have hc : ((∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod ν) : ℝ) : ℂ) =
      ∫ ξ : Space d,
        (starRingEnd ℂ (fourierDual μ ξ) * fourierDual ν ξ) * 𝓕 (fun y ↦ (g y : ℂ)) ξ := by
    have hcoe : ((∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod ν) : ℝ) : ℂ) =
        ∫ p : Space d × Space d, (g (p.1 - p.2) : ℂ) ∂(μ.prod ν) :=
      (integral_ofReal (f := fun p : Space d × Space d ↦ g (p.1 - p.2))).symm
    rw [hcoe]
    conv_lhs =>
      arg 2
      ext p
      rw [hg.eq_integral_fourier (p.1 - p.2)]
    rw [integral_integral_swap hF_int]
    congr 1 with ξ
    have hsplit : ∀ p : Space d × Space d,
        (𝐞 ⟪ξ, p.1 - p.2⟫) • 𝓕 (fun y ↦ (g y : ℂ)) ξ =
          ((𝐞 ⟪p.1, ξ⟫ : ℂ) * (𝐞 (-⟪p.2, ξ⟫) : ℂ)) * 𝓕 (fun y ↦ (g y : ℂ)) ξ := by
      intro p
      have harg : ⟪ξ, p.1 - p.2⟫ = ⟪p.1, ξ⟫ + -⟪p.2, ξ⟫ := by
        rw [real_inner_comm, inner_sub_left, sub_eq_add_neg]
      rw [Circle.smul_def, smul_eq_mul, harg, AddChar.map_add_eq_mul, Circle.coe_mul]
    simp_rw [hsplit]
    rw [integral_mul_const,
      integral_prod_mul (fun x : Space d ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) (fun y : Space d ↦ (𝐞 (-⟪y, ξ⟫) : ℂ))]
    congr 2
    have hconj : ∀ x : Space d, (𝐞 ⟪x, ξ⟫ : ℂ) = starRingEnd ℂ (𝐞 (-⟪x, ξ⟫) : ℂ) := by
      intro x
      simp [AddChar.map_neg_eq_inv]
    simp_rw [hconj, integral_conj]
    rfl
  have hre := congrArg Complex.re hc
  rw [ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm] at hre
  · rw [hre]
    congr 1 with ξ
    dsimp only [Complex.reCLM_apply]
    nth_rw 1 [fourier_kernel_eq_ofReal_re hg ξ]
    rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
  · refine (hg.fourier_integrable.norm.const_mul (μ.real Set.univ * ν.real Set.univ)).mono' ?_ ?_
    · have hcont := (continuous_fourierDual μ).star.mul (continuous_fourierDual ν)
      exact hcont.aestronglyMeasurable.mul hg.fourier_integrable.aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      gcongr
      · exact norm_fourierDual_le μ ξ
      · exact norm_fourierDual_le ν ξ

private lemma cross_interaction_comm (hg : IsWeaklyInteracting g)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ p : Space d × Space d, g (p.1 - p.2) ∂(μ.prod ν)) =
      ∫ p : Space d × Space d, g (p.1 - p.2) ∂(ν.prod μ) := by
  rw [← (Measure.measurePreserving_swap (μ := μ) (ν := ν)).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding]
  congr 1 with p
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub p.1 p.2, hg.even]

end FourierHelpers

/-! ### Fourier representation and strict convexity of the interaction energy -/

section EnergyConvexity

variable {d : ℕ} {g V : Space d → ℝ}

/-- Fourier representation of the pairwise interaction energy `ℰ(μ)` for any finite measure `μ`. -/
theorem interactionEnergy_eq_integral_fourier (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    interactionEnergy g μ =
      ∫ ξ : Space d,
        ‖∫ x : Space d, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ‖ ^ 2 *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re := by
  rw [interactionEnergy_def, cross_interaction_eq_integral_fourier hg μ μ]
  congr 1 with ξ
  change (starRingEnd ℂ (fourierDual μ ξ) * fourierDual μ ξ).re *
    (𝓕 (fun x ↦ (g x : ℂ)) ξ).re =
    ‖fourierDual μ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  simp only [Complex.conj_mul']
  norm_cast

/-- Nonnegativity of `interactionEnergy g μ` for every finite measure `μ` when `g` is weakly
interacting. -/
theorem interactionEnergy_nonneg (hg : IsWeaklyInteracting g)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    0 ≤ interactionEnergy g μ := by
  rw [interactionEnergy_eq_integral_fourier hg μ]
  refine integral_nonneg_of_ae (hg.fourier_pos_ae.mono fun ξ hξ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) hξ.le

/-- Strict positivity of the quadratic interaction energy on the nonzero signed difference of two
distinct probability measures. -/
theorem interactionEnergy_sub_pos_of_ne (hg : IsWeaklyInteracting g)
    {μ₁ μ₂ : ProbabilityMeasure (Space d)} (hne : μ₁ ≠ μ₂) :
    0 < interactionEnergy g μ₁ + interactionEnergy g μ₂ -
      2 * ∫ p : Space d × Space d, g (p.1 - p.2)
        ∂((μ₁ : Measure (Space d)).prod (μ₂ : Measure (Space d))) := by
  set m₁ : Measure (Space d) := (μ₁ : Measure (Space d))
  set m₂ : Measure (Space d) := (μ₂ : Measure (Space d))
  have h1 : interactionEnergy g m₁ =
      ∫ ξ : Space d, ‖fourierDual m₁ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re :=
    interactionEnergy_eq_integral_fourier hg m₁
  have h2 : interactionEnergy g m₂ =
      ∫ ξ : Space d, ‖fourierDual m₂ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re :=
    interactionEnergy_eq_integral_fourier hg m₂
  have h12 := cross_interaction_eq_integral_fourier hg m₁ m₂
  have hint1 : Integrable
      (fun ξ : Space d ↦ ‖fourierDual m₁ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume := by
    refine ((integrable_fourier_re hg).norm.const_mul (1 ^ 2)).mono' ?_ ?_
    · exact ((continuous_fourierDual m₁).norm.pow 2).aestronglyMeasurable.mul
        (integrable_fourier_re hg).aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      gcongr
      simpa using norm_fourierDual_le m₁ ξ
  have hint2 : Integrable
      (fun ξ : Space d ↦ ‖fourierDual m₂ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) volume := by
    refine ((integrable_fourier_re hg).norm.const_mul (1 ^ 2)).mono' ?_ ?_
    · exact ((continuous_fourierDual m₂).norm.pow 2).aestronglyMeasurable.mul
        (integrable_fourier_re hg).aestronglyMeasurable
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      gcongr
      simpa using norm_fourierDual_le m₂ ξ
  have hint12 : Integrable
      (fun ξ : Space d ↦
        2 * ((starRingEnd ℂ (fourierDual m₁ ξ) * fourierDual m₂ ξ).re *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re)) volume := by
    refine ((integrable_fourier_re hg).norm.const_mul 2).mono' ?_ ?_
    · have hcont_re : Continuous fun ξ : Space d ↦
          (starRingEnd ℂ (fourierDual m₁ ξ) * fourierDual m₂ ξ).re :=
        Complex.continuous_re.comp
          ((continuous_fourierDual m₁).star.mul (continuous_fourierDual m₂))
      exact (hcont_re.aestronglyMeasurable.mul
        (integrable_fourier_re hg).aestronglyMeasurable).const_mul 2
    · refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      nth_rw 2 [← one_mul |(𝓕 (fun x ↦ (g x : ℂ)) ξ).re|]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (𝓕 (fun x ↦ (g x : ℂ)) ξ).re)
      calc |(starRingEnd ℂ (fourierDual m₁ ξ) * fourierDual m₂ ξ).re|
          ≤ ‖starRingEnd ℂ (fourierDual m₁ ξ) * fourierDual m₂ ξ‖ :=
            Complex.abs_re_le_norm (starRingEnd ℂ (fourierDual m₁ ξ) * fourierDual m₂ ξ)
        _ = ‖fourierDual m₁ ξ‖ * ‖fourierDual m₂ ξ‖ := by
            rw [norm_mul (starRingEnd ℂ (fourierDual m₁ ξ)) (fourierDual m₂ ξ),
              Complex.norm_conj (fourierDual m₁ ξ)]
        _ ≤ (1 : ℝ) * 1 := by
            have hb1 : ‖fourierDual m₁ ξ‖ ≤ 1 := by simpa using norm_fourierDual_le m₁ ξ
            have hb2 : ‖fourierDual m₂ ξ‖ ≤ 1 := by simpa using norm_fourierDual_le m₂ ξ
            exact mul_le_mul hb1 hb2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  set H : Space d → ℝ := fun ξ ↦
    ‖fourierDual m₁ ξ - fourierDual m₂ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re
  have hH_eq : (fun ξ : Space d ↦
      ‖fourierDual m₁ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re +
        ‖fourierDual m₂ ξ‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) ξ).re -
        2 * ((starRingEnd ℂ (fourierDual m₁ ξ) * fourierDual m₂ ξ).re *
          (𝓕 (fun x ↦ (g x : ℂ)) ξ).re)) = H := by
    ext ξ
    dsimp only [H]
    set z₁ : ℂ := fourierDual m₁ ξ
    set z₂ : ℂ := fourierDual m₂ ξ
    have hnorm : ‖z₁ - z₂‖ ^ 2 =
        ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * (starRingEnd ℂ z₁ * z₂).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hnorm]
    ring
  have hH_int : Integrable H volume := ((hint1.add hint2).sub hint12).congr (ae_of_all _ fun ξ ↦
    congrFun hH_eq ξ)
  have hsub_int : (∫ a : Space d,
      ‖fourierDual m₁ a‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) a).re +
        ‖fourierDual m₂ a‖ ^ 2 * (𝓕 (fun x ↦ (g x : ℂ)) a).re) -
      ∫ a : Space d,
        2 * ((starRingEnd ℂ (fourierDual m₁ a) * fourierDual m₂ a).re *
          (𝓕 (fun x ↦ (g x : ℂ)) a).re) =
      ∫ ξ : Space d, H ξ := by
    have hs := integral_sub (hint1.add hint2) hint12
    dsimp only [Pi.add_apply, Pi.sub_apply] at hs
    rw [← hs]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ congrFun hH_eq ξ)
  have hrew : interactionEnergy g μ₁ + interactionEnergy g μ₂ -
      2 * ∫ p : Space d × Space d, g (p.1 - p.2) ∂(m₁.prod m₂) = ∫ ξ : Space d, H ξ := by
    change interactionEnergy g m₁ + interactionEnergy g m₂ -
      2 * ∫ p : Space d × Space d, g (p.1 - p.2) ∂(m₁.prod m₂) = _
    rw [h1, h2, h12, ← integral_const_mul, ← integral_add hint1 hint2]
    exact hsub_int
  rw [hrew]
  have hH_nn : 0 ≤ᵐ[volume] H :=
    hg.fourier_pos_ae.mono fun ξ hξ ↦ mul_nonneg (sq_nonneg _) hξ.le
  rw [integral_pos_iff_support_of_nonneg_ae hH_nn hH_int]
  by_contra hsupp
  push Not at hsupp
  have hzero : volume (Function.support H) = 0 := nonpos_iff_eq_zero.mp hsupp
  have hae0 : H =ᵐ[volume] 0 := ae_iff.mpr hzero
  have hae_eq : ∀ᵐ ξ ∂volume, fourierDual m₁ ξ = fourierDual m₂ ξ := by
    filter_upwards [hae0, hg.fourier_pos_ae] with ξ hH0 hξ
    have hsq : ‖fourierDual m₁ ξ - fourierDual m₂ ξ‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hH0).resolve_right hξ.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hall_eq : fourierDual m₁ = fourierDual m₂ :=
    ((continuous_fourierDual m₁).ae_eq_iff_eq volume (continuous_fourierDual m₂)).mp hae_eq
  have hchar : charFun m₁ = charFun m₂ := by
    ext t
    have h2pi : (-2 * Real.pi) ≠ 0 := by positivity
    have ht : (-2 * Real.pi) • ((-2 * Real.pi)⁻¹ • t) = t := by
      rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    rw [← ht, ← fourierDual_eq_charFun, ← fourierDual_eq_charFun, hall_eq]
  exact hne (ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun hchar))

private lemma interactionEnergy_convexComb (hg : IsWeaklyInteracting g)
    (μ₁ μ₂ : ProbabilityMeasure (Space d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ENNReal.ofReal a + ENNReal.ofReal b = 1) :
    interactionEnergy g (ProbabilityMeasure.convexComb hab μ₁ μ₂) =
      a ^ 2 * interactionEnergy g μ₁ + b ^ 2 * interactionEnergy g μ₂ +
        2 * a * b * ∫ p : Space d × Space d, g (p.1 - p.2)
          ∂((μ₁ : Measure (Space d)).prod (μ₂ : Measure (Space d))) := by
  set m₁ : Measure (Space d) := (μ₁ : Measure (Space d))
  set m₂ : Measure (Space d) := (μ₂ : Measure (Space d))
  have hca_top : ENNReal.ofReal a ≠ ∞ := ENNReal.ofReal_ne_top
  have hcb_top : ENNReal.ofReal b ≠ ∞ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal a • m₁) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal b • m₂) := ⟨by simp⟩
  rw [interactionEnergy_def, ProbabilityMeasure.toMeasure_convexComb]
  change ∫ p : Space d × Space d, g (p.1 - p.2)
    ∂((ENNReal.ofReal a • m₁ + ENNReal.ofReal b • m₂).prod
      (ENNReal.ofReal a • m₁ + ENNReal.ofReal b • m₂)) = _
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
    Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_right,
    Measure.prod_smul_right, Measure.prod_smul_right]
  have hint11 := integrable_kernel_sub hg m₁ m₁
  have hint12 := integrable_kernel_sub hg m₁ m₂
  have hint21 := integrable_kernel_sub hg m₂ m₁
  have hint22 := integrable_kernel_sub hg m₂ m₂
  rw [integral_add_measure
        ((hint11.smul_measure hca_top).smul_measure hca_top |>.add_measure
          ((hint12.smul_measure hcb_top).smul_measure hca_top))
        ((hint21.smul_measure hca_top).smul_measure hcb_top |>.add_measure
          ((hint22.smul_measure hcb_top).smul_measure hcb_top)),
    integral_add_measure
      ((hint11.smul_measure hca_top).smul_measure hca_top)
      ((hint12.smul_measure hcb_top).smul_measure hca_top),
    integral_add_measure
      ((hint21.smul_measure hca_top).smul_measure hcb_top)
      ((hint22.smul_measure hcb_top).smul_measure hcb_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul]
  rw [cross_interaction_comm hg m₂ m₁]
  change a * (a * interactionEnergy g m₁) + a * (b * ∫ p, g (p.1 - p.2) ∂(m₁.prod m₂)) +
    (b * (a * ∫ p, g (p.1 - p.2) ∂(m₁.prod m₂)) + b * (b * interactionEnergy g m₂)) = _
  ring

private lemma integrable_potential_convexComb {μ₁ μ₂ : ProbabilityMeasure (Space d)}
    (h₁ : Integrable V μ₁) (h₂ : Integrable V μ₂) {a b : ℝ}
    (hab : ENNReal.ofReal a + ENNReal.ofReal b = 1) :
    Integrable V (ProbabilityMeasure.convexComb hab μ₁ μ₂) := by
  rw [ProbabilityMeasure.toMeasure_convexComb]
  exact (h₁.smul_measure ENNReal.ofReal_ne_top).add_measure (h₂.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_potential_convexComb {μ₁ μ₂ : ProbabilityMeasure (Space d)}
    (h₁ : Integrable V μ₁) (h₂ : Integrable V μ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ENNReal.ofReal a + ENNReal.ofReal b = 1) :
    ∫ x : Space d, V x ∂(ProbabilityMeasure.convexComb hab μ₁ μ₂) =
      a * ∫ x : Space d, V x ∂μ₁ + b * ∫ x : Space d, V x ∂μ₂ := by
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- Strict convexity of the mean-field energy `ℰ_V(μ)` on the convex set of probability
measures with `V`-integrable first moment. -/
theorem strictConvex_meanFieldEnergy (hg : IsWeaklyInteracting g)
    {μ₁ μ₂ : ProbabilityMeasure (Space d)} (h₁ : Integrable V μ₁) (h₂ : Integrable V μ₂)
    (hne : μ₁ ≠ μ₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    meanFieldEnergy g V
        (ProbabilityMeasure.convexComb
          (show ENNReal.ofReal a + ENNReal.ofReal b = 1 by
            rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]) μ₁ μ₂) <
      a * meanFieldEnergy g V μ₁ + b * meanFieldEnergy g V μ₂ := by
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]
  have hquad := interactionEnergy_sub_pos_of_ne hg hne
  have hexp := interactionEnergy_convexComb hg μ₁ μ₂ ha.le hb.le hab'
  have hlin := integral_potential_convexComb h₁ h₂ ha.le hb.le hab'
  rw [meanFieldEnergy_def, meanFieldEnergy_def, meanFieldEnergy_def, hexp, hlin]
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hdiff :
      (a * (interactionEnergy g μ₁ + ∫ x, V x ∂μ₁) +
        b * (interactionEnergy g μ₂ + ∫ x, V x ∂μ₂)) -
      (a ^ 2 * interactionEnergy g μ₁ + b ^ 2 * interactionEnergy g μ₂ +
        2 * a * b * ∫ p, g (p.1 - p.2)
          ∂((μ₁ : Measure (Space d)).prod (μ₂ : Measure (Space d))) +
        (a * ∫ x, V x ∂μ₁ + b * ∫ x, V x ∂μ₂)) =
      (a * b) * (interactionEnergy g μ₁ + interactionEnergy g μ₂ -
        2 * ∫ p, g (p.1 - p.2)
          ∂((μ₁ : Measure (Space d)).prod (μ₂ : Measure (Space d)))) := by
    calc _ = (a - a ^ 2) * interactionEnergy g μ₁ + (b - b ^ 2) * interactionEnergy g μ₂ -
            2 * a * b * ∫ p, g (p.1 - p.2)
              ∂((μ₁ : Measure (Space d)).prod (μ₂ : Measure (Space d))) := by ring
      _ = (a * (a + b) - a ^ 2) * interactionEnergy g μ₁ +
            (b * (a + b) - b ^ 2) * interactionEnergy g μ₂ -
            2 * a * b * ∫ p, g (p.1 - p.2)
              ∂((μ₁ : Measure (Space d)).prod (μ₂ : Measure (Space d))) := by rw [hab]; ring
      _ = _ := by ring
  linarith [mul_pos hab_pos hquad]

end EnergyConvexity

/-! ### Existence, uniqueness, compact support, and Euler–Lagrange equations (Lemma 3.1) -/

section EquilibriumMeasure

variable {d : ℕ} {g V : Space d → ℝ} {α₀ : ℝ}

private def diracProb (x : Space d) : ProbabilityMeasure (Space d) :=
  (Measure.dirac x).toProbabilityMeasure

private lemma integrable_diracProb (f : Space d → ℝ) (x : Space d) :
    Integrable f (diracProb x) := by
  change Integrable f (Measure.dirac x)
  exact integrable_dirac (by simp)

private lemma meanFieldEnergy_nonneg (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    0 ≤ meanFieldEnergy g V μ := by
  rw [meanFieldEnergy_def]
  exact add_nonneg (interactionEnergy_nonneg hg μ) (integral_nonneg hV.nonneg)

private lemma isTightMeasureSet_sublevel (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) (M : ℝ) :
    IsTightMeasureSet
      {m : Measure (Space d) | ∃ μ : ProbabilityMeasure (Space d),
        Integrable V μ ∧ meanFieldEnergy g V μ ≤ M ∧ (μ : Measure (Space d)) = m} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  set C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by positivity
  set R : ℝ := C / ε.toReal
  have hR_pos : 0 < R := div_pos hC_pos hε_pos
  have hcoerc : {x : Space d | R ≤ V x} ∈ cobounded (Space d) :=
    hV.coercive (Filter.Ici_mem_atTop R)
  have hbdd_compl : IsBounded {x : Space d | R ≤ V x}ᶜ :=
    Bornology.isBounded_compl_iff.mpr hcoerc
  have hbdd : IsBounded {x : Space d | V x < R} := by
    refine hbdd_compl.subset fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    exact hx
  set K : Set (Space d) := closure {x : Space d | V x < R}
  have hK_compact : IsCompact K := hbdd.isCompact_closure
  refine ⟨K, hK_compact, ?_⟩
  intro S hS
  rcases hS with ⟨μ, hV_int, hE_le, hEq⟩
  rw [← hEq]
  have hV_le_M : ∫ x : Space d, V x ∂(μ : Measure (Space d)) ≤ M := by
    linarith [interactionEnergy_nonneg hg (μ : Measure (Space d)),
      show interactionEnergy g (μ : Measure (Space d)) +
        ∫ x : Space d, V x ∂(μ : Measure (Space d)) ≤ M from hE_le]
  have hsub : Kᶜ ⊆ {x : Space d | R ≤ V x} := by
    intro x hx
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    exact hx (subset_closure hlt)
  have hmeas_set : MeasurableSet {x : Space d | R ≤ V x} :=
    measurableSet_le measurable_const hV.lsc.measurable
  have hmarkov : R * (μ : Measure (Space d)).real {x : Space d | R ≤ V x} ≤
      ∫ x : Space d, V x ∂(μ : Measure (Space d)) := by
    calc R * (μ : Measure (Space d)).real {x : Space d | R ≤ V x}
        = ∫ _ in {x : Space d | R ≤ V x}, R ∂(μ : Measure (Space d)) := by
            simp [Measure.real, mul_comm]
      _ ≤ ∫ x in {x : Space d | R ≤ V x}, V x ∂(μ : Measure (Space d)) :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hV_int.integrableOn hmeas_set fun _ hx ↦ hx
      _ ≤ ∫ x : Space d, V x ∂(μ : Measure (Space d)) :=
            setIntegral_le_integral hV_int (ae_of_all _ hV.nonneg)
  have hreal_le : (μ : Measure (Space d)).real {x : Space d | R ≤ V x} ≤ ε.toReal := by
    rw [mul_comm, ← le_div_iff₀ hR_pos] at hmarkov
    calc (μ : Measure (Space d)).real {x : Space d | R ≤ V x}
        ≤ (∫ x, V x ∂(μ : Measure (Space d))) / R := hmarkov
      _ ≤ C / R := by
            gcongr
            linarith [le_max_left M 0]
      _ = ε.toReal := by
            simp only [R]
            field_simp [hC_pos.ne', hε_pos.ne']
  calc (μ : Measure (Space d)) Kᶜ
      ≤ (μ : Measure (Space d)) {x : Space d | R ≤ V x} := measure_mono hsub
    _ = ENNReal.ofReal ((μ : Measure (Space d)).real {x : Space d | R ≤ V x}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal_le
    _ = ε := ENNReal.ofReal_toReal hε_top

private def prodProb (μ : ProbabilityMeasure (Space d)) :
    ProbabilityMeasure (Space d × Space d) :=
  ⟨(μ : Measure (Space d)).prod (μ : Measure (Space d)), inferInstance⟩

private lemma tendsto_prodProb_of_tendsto {μs : ℕ → ProbabilityMeasure (Space d)}
    {μ : ProbabilityMeasure (Space d)} (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ prodProb (μs n)) atTop (𝓝 (prodProb μ)) := by
  have hchar1 : ∀ u : Space d,
      Tendsto (fun n ↦ charFun (μs n : Measure (Space d)) u) atTop
        (𝓝 (charFun (μ : Measure (Space d)) u)) := by
    intro u
    let phi : Space d →ᵇ ℂ :=
      ⟨⟨fun x ↦ Complex.exp (⟪x, u⟫ * Complex.I), by fun_prop⟩,
        ⟨2, fun x y ↦ by
          have hx : ‖Complex.exp (⟪x, u⟫ * Complex.I)‖ = 1 := by
            simp [mul_comm]
          have hy : ‖Complex.exp (⟪y, u⟫ * Complex.I)‖ = 1 := by
            simp [mul_comm]
          calc dist (Complex.exp (⟪x, u⟫ * Complex.I)) (Complex.exp (⟪y, u⟫ * Complex.I))
              ≤ ‖Complex.exp (⟪x, u⟫ * Complex.I)‖ + ‖Complex.exp (⟪y, u⟫ * Complex.I)‖ :=
                dist_le_norm_add_norm _ _
            _ = 2 := by linarith⟩⟩
    simpa [charFun_apply, phi] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h phi
  have hlp : Tendsto (fun n ↦ (prodProb (μs n)).map (WithLp.toLp 2)) atTop
      (𝓝 ((prodProb μ).map (WithLp.toLp 2))) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    change Tendsto
      (fun n ↦ charFun (((μs n : Measure (Space d)).prod (μs n)).map (WithLp.toLp 2)) t)
      atTop (𝓝 (charFun (((μ : Measure (Space d)).prod μ).map (WithLp.toLp 2)) t))
    simp only [charFun_prod]
    exact (hchar1 (WithLp.ofLp t).1).mul (hchar1 (WithLp.ofLp t).2)
  have hcont_ofLp : Continuous (WithLp.ofLp : WithLp 2 (Space d × Space d) → Space d × Space d) :=
    by fun_prop
  have hcont_toLp : Continuous (WithLp.toLp 2 : Space d × Space d → WithLp 2 (Space d × Space d)) :=
    by fun_prop
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlp hcont_ofLp
  have hid : ∀ ν : ProbabilityMeasure (Space d),
      ((prodProb ν).map (WithLp.toLp 2)).map WithLp.ofLp = prodProb ν := by
    intro ν
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hcont_ofLp.measurable hcont_toLp.measurable]
    have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : Space d × Space d → Space d × Space d) = id :=
      rfl
    rw [hcomp, Measure.map_id]
  simpa only [hid] using hmap

private lemma tendsto_interactionEnergy_of_tendsto (hg : IsWeaklyInteracting g)
    {μs : ℕ → ProbabilityMeasure (Space d)} {μ : ProbabilityMeasure (Space d)}
    (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ interactionEnergy g (μs n)) atTop (𝓝 (interactionEnergy g μ)) := by
  let G : Space d × Space d →ᵇ ℝ :=
    ⟨⟨fun p ↦ g (p.1 - p.2), hg.continuous.comp (continuous_fst.sub continuous_snd)⟩,
      ⟨2 * g 0, fun p q ↦ by
        have hp0 : 0 ≤ g (p.1 - p.2) := hg.nonneg _
        have hq0 : 0 ≤ g (q.1 - q.2) := hg.nonneg _
        have hp1 : g (p.1 - p.2) ≤ g 0 := hg.le_zero _
        have hq1 : g (q.1 - q.2) ≤ g 0 := hg.le_zero _
        rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith⟩⟩
  simpa [interactionEnergy_def, prodProb, G] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_prodProb_of_tendsto h)) G

private lemma lsc_meanFieldEnergy_along_seq (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) {μs : ℕ → ProbabilityMeasure (Space d)}
    {μ : ProbabilityMeasure (Space d)} (h : Tendsto μs atTop (𝓝 μ)) {M : ℝ}
    (hM : ∀ n, Integrable V (μs n) ∧ meanFieldEnergy g V (μs n) ≤ M) :
    Integrable V μ ∧
      meanFieldEnergy g V μ ≤ liminf (fun n ↦ meanFieldEnergy g V (μs n)) atTop := by
  have hV_enn_lsc : LowerSemicontinuous fun x : Space d ↦ ENNReal.ofReal (V x) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    rcases eq_top_or_lt_top c with rfl | hc
    · simp
    · have heq : (fun x : Space d ↦ ENNReal.ofReal (V x)) ⁻¹' Set.Ioi c =
          V ⁻¹' Set.Ioi c.toReal := by
        ext x
        simp [ENNReal.lt_ofReal_iff_toReal_lt hc.ne]
      rw [heq]
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hV.lsc) c.toReal
  have hliminf_enn := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hV_enn_lsc h
  have hV_le_M : ∀ n, ∫ x : Space d, V x ∂(μs n : Measure (Space d)) ≤ M := fun n ↦ by
    linarith [interactionEnergy_nonneg hg (μs n : Measure (Space d)),
      show interactionEnergy g (μs n : Measure (Space d)) +
        ∫ x : Space d, V x ∂(μs n : Measure (Space d)) ≤ M from (hM n).2]
  have h_enn_eq : ∀ n, ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μs n : Measure (Space d)) =
      ENNReal.ofReal (∫ x : Space d, V x ∂(μs n : Measure (Space d))) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hM n).1 (ae_of_all _ hV.nonneg)).symm
  have hfreq_M : ∀ n : ℕ,
      ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μs n : Measure (Space d)) ≤ ENNReal.ofReal M :=
    fun n ↦ by
      rw [h_enn_eq n]
      exact ENNReal.ofReal_le_ofReal (hV_le_M n)
  have hliminf_le_M :
      liminf (fun n ↦ ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μs n : Measure (Space d))) atTop ≤
        ENNReal.ofReal M :=
    liminf_le_of_frequently_le' (Frequently.of_forall hfreq_M)
  have hlint_lt_top : ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μ : Measure (Space d)) < ∞ :=
    (hliminf_enn.trans hliminf_le_M).trans_lt ENNReal.ofReal_lt_top
  have hV_int : Integrable V μ := by
    refine ⟨hV.lsc.measurable.aestronglyMeasurable, ?_⟩
    have hnorm : (fun x : Space d ↦ (‖V x‖ₑ : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (V x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV.nonneg x)]
    simpa [HasFiniteIntegral, hnorm] using hlint_lt_top
  have hV_ev_lt : ∀ r < ∫ x : Space d, V x ∂(μ : Measure (Space d)),
      ∀ᶠ n in atTop, r < ∫ x : Space d, V x ∂(μs n : Measure (Space d)) := by
    intro r hr
    rcases lt_or_ge r 0 with hr_neg | hr_nonneg
    · exact Eventually.of_forall fun n ↦
        hr_neg.trans_le (integral_nonneg (μ := (μs n : Measure (Space d))) hV.nonneg)
    · have hr_enn : ENNReal.ofReal r <
          ∫⁻ x : Space d, ENNReal.ofReal (V x) ∂(μ : Measure (Space d)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hV_int (ae_of_all _ hV.nonneg)]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (p := r) (q := ∫ x : Space d, V x ∂(μ : Measure (Space d))) hr_nonneg).mpr hr
      have hev := eventually_lt_of_lt_liminf (hr_enn.trans_le hliminf_enn)
        ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ zero_le)⟩
      filter_upwards [hev] with n hn
      rw [h_enn_eq n] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (p := r) (q := ∫ x : Space d, V x ∂(μs n : Measure (Space d))) hr_nonneg).mp hn
  refine ⟨hV_int, ?_⟩
  have hE_lim := tendsto_interactionEnergy_of_tendsto hg h
  have hall_M : ∀ᶠ n in atTop, meanFieldEnergy g V (μs n) ≤ M :=
    Eventually.of_forall fun n ↦ (hM n).2
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ meanFieldEnergy g V (μs n)) :=
    ⟨M, fun b hb ↦ by
      obtain ⟨n, hn⟩ := ((eventually_map.mp hb).and hall_M).exists
      exact hn.1.trans hn.2⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle_sub : meanFieldEnergy g V μ - ε ≤
      liminf (fun n ↦ meanFieldEnergy g V (μs n)) atTop := by
    refine le_liminf_of_le hcobdd ?_
    set δ : ℝ := ε / 2
    have hδ : 0 < δ := by positivity
    have hev1 : ∀ᶠ n in atTop, interactionEnergy g μ - δ < interactionEnergy g (μs n) :=
      (tendsto_order.mp hE_lim).1 _ (by linarith)
    have hev2 : ∀ᶠ n in atTop, ∫ x, V x ∂(μ : Measure (Space d)) - δ <
        ∫ x, V x ∂(μs n : Measure (Space d)) :=
      hV_ev_lt _ (by linarith)
    filter_upwards [hev1, hev2] with n hn1 hn2
    rw [meanFieldEnergy_def, meanFieldEnergy_def]
    dsimp only [δ] at hn1 hn2
    linarith
  linarith

/-- **Existence and uniqueness of the equilibrium measure** (Lemma 3.1 of `arXiv:2405.02625`):
for every weakly interacting kernel `g` and admissible confining potential `V`, there exists a
unique probability measure `μ_V` minimizing `ℰ_V(μ) = ℰ(μ) + ∫ V dμ` among all probability
measures with finite `V`-moment. -/
theorem existsUnique_equilibriumMeasure (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) :
    ∃! μV : ProbabilityMeasure (Space d),
      Integrable V μV ∧ ∀ μ : ProbabilityMeasure (Space d), Integrable V μ →
        meanFieldEnergy g V μV ≤ meanFieldEnergy g V μ := by
  let S : Set ℝ :=
    {y : ℝ | ∃ μ : ProbabilityMeasure (Space d), Integrable V μ ∧ meanFieldEnergy g V μ = y}
  have hS_ne : S.Nonempty :=
    ⟨meanFieldEnergy g V (diracProb (0 : Space d)), diracProb 0, integrable_diracProb V 0, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact meanFieldEnergy_nonneg hg hV (μ : Measure (Space d))
  set E_inf : ℝ := sInf S
  have hseq : ∀ n : ℕ, ∃ μ : ProbabilityMeasure (Space d),
      Integrable V μ ∧ meanFieldEnergy g V μ < E_inf + 1 / ((n : ℝ) + 1) := by
    intro n
    have hstep : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨μ, hμ_int, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hS_ne
      (show E_inf < E_inf + 1 / ((n : ℝ) + 1) by linarith)
    exact ⟨μ, hμ_int, hy⟩
  choose μs hμs_int hμs_lt using hseq
  set M₀ : ℝ := E_inf + 1
  have hμs_sub : ∀ n : ℕ, Integrable V (μs n) ∧ meanFieldEnergy g V (μs n) ≤ M₀ := by
    intro n
    refine ⟨hμs_int n, ?_⟩
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hμs_lt n]
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure (Space d)) : Measure (Space d)) |
      μ ∈ range μs} := by
    refine (isTightMeasureSet_sublevel hg hV M₀).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨μs n, (hμs_sub n).1, (hμs_sub n).2, rfl⟩
  have hcomp : IsCompact (closure (range μs)) := isCompact_closure_of_isTightMeasureSet htight
  let e := MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph (Ω := Space d)
  have hcomp_lp : IsCompact (e '' closure (range μs)) := hcomp.image e.continuous
  obtain ⟨y_lim, -, φ, hφ_mono, hφ_lp⟩ :=
    hcomp_lp.isSeqCompact fun n ↦ mem_image_of_mem e (subset_closure (mem_range_self n))
  set μV : ProbabilityMeasure (Space d) := e.symm y_lim
  have hφ_tend : Tendsto (μs ∘ φ) atTop (𝓝 μV) := by
    have h1 := (e.symm.continuous.tendsto y_lim).comp hφ_lp
    simpa [Function.comp_def, μV] using h1
  obtain ⟨hμV_int, hμV_liminf⟩ := lsc_meanFieldEnergy_along_seq hg hV hφ_tend fun k ↦ hμs_sub (φ k)
  have hbdd_φ : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ meanFieldEnergy g V (μs (φ k))) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
      meanFieldEnergy_nonneg hg hV (μs (φ k) : Measure (Space d)))⟩
  have hliminf_le_inf : liminf (fun k ↦ meanFieldEnergy g V (μs (φ k))) atTop ≤ E_inf := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hN_pos : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hev_le : ∀ᶠ k in atTop, meanFieldEnergy g V (μs (φ k)) ≤ E_inf + ε := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hk' : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have h1 : 1 / ((φ k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hN
        nlinarith
      linarith [hμs_lt (φ k)]
    exact liminf_le_of_le hbdd_φ fun b hb ↦ by
      obtain ⟨k, hk⟩ := (hb.and hev_le).exists
      exact hk.1.trans hk.2
  have hμV_min : ∀ μ : ProbabilityMeasure (Space d), Integrable V μ →
      meanFieldEnergy g V μV ≤ meanFieldEnergy g V μ := by
    intro μ hμ_int
    have h_inf_le : E_inf ≤ meanFieldEnergy g V μ := csInf_le hS_bdd ⟨μ, hμ_int, rfl⟩
    have h_lim_eq : liminf (fun n ↦ meanFieldEnergy g V ((μs ∘ φ) n)) atTop =
        liminf (fun k ↦ meanFieldEnergy g V (μs (φ k))) atTop := rfl
    linarith
  refine ⟨μV, ⟨hμV_int, hμV_min⟩, ?_⟩
  intro μ' ⟨hμ'_int, hμ'_min⟩
  by_contra hne
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  set μ_mid := ProbabilityMeasure.convexComb hhalf μ' μV
  have hmid_int : Integrable V μ_mid := integrable_potential_convexComb hμ'_int hμV_int hhalf
  have hstrict := strictConvex_meanFieldEnergy hg hμ'_int hμV_int hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hle1 : meanFieldEnergy g V μV ≤ meanFieldEnergy g V μ_mid := hμV_min μ_mid hmid_int
  have hle2 : meanFieldEnergy g V μ' ≤ meanFieldEnergy g V μV := hμ'_min μV hμV_int
  linarith

/-- The unique equilibrium measure `μ_V` minimizing `ℰ_V` over probability measures. -/
def equilibriumMeasure (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) :
    ProbabilityMeasure (Space d) :=
  Classical.choose (existsUnique_equilibriumMeasure hg hV)

/-- The confining potential `V` is integrable with respect to `equilibriumMeasure hg hV`. -/
theorem integrable_potential_equilibriumMeasure (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) :
    Integrable V (equilibriumMeasure hg hV) :=
  (Classical.choose_spec (existsUnique_equilibriumMeasure hg hV)).1.1

/-- Minimality of `equilibriumMeasure hg hV` among all probability measures with finite
`V`-moment. -/
theorem isMin_meanFieldEnergy_equilibriumMeasure (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) {μ : ProbabilityMeasure (Space d)} (hμ : Integrable V μ) :
    meanFieldEnergy g V (equilibriumMeasure hg hV) ≤ meanFieldEnergy g V μ :=
  (Classical.choose_spec (existsUnique_equilibriumMeasure hg hV)).1.2 μ hμ

/-- Uniqueness characterization of `equilibriumMeasure hg hV`. -/
theorem equilibriumMeasure_unique (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) {μ : ProbabilityMeasure (Space d)} (hμ : Integrable V μ)
    (hmin : ∀ ν : ProbabilityMeasure (Space d), Integrable V ν →
      meanFieldEnergy g V μ ≤ meanFieldEnergy g V ν) :
    μ = equilibriumMeasure hg hV :=
  (Classical.choose_spec (existsUnique_equilibriumMeasure hg hV)).2 μ ⟨hμ, hmin⟩

/-- The equilibrium Lagrange multiplier constant `c_∞ = ℰ(μ_V) + (1/2) ∫ V dμ_V`. -/
def equilibriumConstant (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) : ℝ :=
  interactionEnergy g (equilibriumMeasure hg hV) +
    (1 / 2 : ℝ) * ∫ x : Space d, V x ∂(equilibriumMeasure hg hV)

/-- Definitional formula for `equilibriumConstant`. -/
theorem equilibriumConstant_def (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀) :
    equilibriumConstant hg hV =
      interactionEnergy g (equilibriumMeasure hg hV) +
        (1 / 2 : ℝ) * ∫ x : Space d, V x ∂(equilibriumMeasure hg hV) :=
  rfl

/-- **Euler–Lagrange variational inequality** (Lemma 3.1, first line of `\label{ELeq}`):
`h^{μ_V}(x) + V(x)/2 - c_∞ ≥ 0` everywhere on `ℝ^d`. -/
theorem equilibrium_euler_lagrange_ge (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) (x : Space d) :
    0 ≤ potentialField g (equilibriumMeasure hg hV) x + V x / 2 -
      equilibriumConstant hg hV := by
  set μV := equilibriumMeasure hg hV
  set ν := diracProb x
  have hμV_int := integrable_potential_equilibriumMeasure hg hV
  have hν_int := integrable_diracProb V x
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
  have ht_lt_one : ∀ n : ℕ, t n < 1 := fun n ↦ by
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum : ∀ n : ℕ, ENNReal.ofReal (1 - t n) + ENNReal.ofReal (t n) = 1 := fun n ↦ by
    rw [← ENNReal.ofReal_add (by linarith [ht_lt_one n]) (ht_pos n).le, sub_add_cancel,
      ENNReal.ofReal_one]
  set B : ℝ := ∫ p : Space d × Space d, g (p.1 - p.2)
    ∂((μV : Measure (Space d)).prod (ν : Measure (Space d)))
  have hB_eq : B = potentialField g μV x := by
    have hint : Integrable (fun p : Space d × Space d ↦ g (p.1 - p.2))
        ((μV : Measure (Space d)).prod (Measure.dirac x)) :=
      integrable_kernel_sub hg _ _
    change ∫ p : Space d × Space d, g (p.1 - p.2)
      ∂((μV : Measure (Space d)).prod (Measure.dirac x)) = potentialField g μV x
    rw [integral_prod (fun p : Space d × Space d ↦ g (p.1 - p.2)) hint, potentialField_def]
    congr 1 with y
    dsimp only
    rw [integral_dirac (fun y_1 : Space d ↦ g (y - y_1)) x, ← neg_sub x y, hg.even]
  have hV_ν : ∫ y : Space d, V y ∂(ν : Measure (Space d)) = V x := by
    change ∫ y : Space d, V y ∂Measure.dirac x = V x
    exact integral_dirac V x
  have hbound : ∀ n : ℕ,
      0 ≤ (potentialField g μV x + V x / 2 - equilibriumConstant hg hV) +
        (t n / 2) * (interactionEnergy g μV + interactionEnergy g ν - 2 * B) := by
    intro n
    set μn := ProbabilityMeasure.convexComb (hsum n) μV ν
    have hμn_int : Integrable V μn := integrable_potential_convexComb hμV_int hν_int (hsum n)
    have hmin : 0 ≤ meanFieldEnergy g V μn - meanFieldEnergy g V μV :=
      sub_nonneg.mpr (isMin_meanFieldEnergy_equilibriumMeasure hg hV hμn_int)
    have hquad := interactionEnergy_convexComb hg μV ν
      (by linarith [ht_lt_one n]) (ht_pos n).le (hsum n)
    have hlin := integral_potential_convexComb hμV_int hν_int
      (by linarith [ht_lt_one n]) (ht_pos n).le (hsum n)
    have hexpand : meanFieldEnergy g V μn - meanFieldEnergy g V μV =
        (2 * t n) * ((potentialField g μV x + V x / 2 - equilibriumConstant hg hV) +
          (t n / 2) * (interactionEnergy g μV + interactionEnergy g ν - 2 * B)) := by
      rw [meanFieldEnergy_def, meanFieldEnergy_def, equilibriumConstant_def, hquad, hlin,
        ← hB_eq, hV_ν]
      ring
    rw [hexpand] at hmin
    exact nonneg_of_mul_nonneg_right hmin (by positivity)
  have ht_tend : Tendsto t atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp [t]; ring
  have hlim : Tendsto (fun n : ℕ ↦
      (potentialField g μV x + V x / 2 - equilibriumConstant hg hV) +
        (t n / 2) * (interactionEnergy g μV + interactionEnergy g ν - 2 * B))
      atTop (𝓝 (potentialField g μV x + V x / 2 - equilibriumConstant hg hV)) := by
    simpa using tendsto_const_nhds.add
      ((ht_tend.div_const 2).mul_const (interactionEnergy g μV + interactionEnergy g ν - 2 * B))
  exact ge_of_tendsto' hlim hbound

/-- **Euler–Lagrange almost-everywhere equality** (Lemma 3.1, second line of `\label{ELeq}`):
`h^{μ_V}(x) + V(x)/2 - c_∞ = 0` for `μ_V`-almost every `x`. -/
theorem equilibrium_euler_lagrange_ae_eq (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) :
    ∀ᵐ x ∂(equilibriumMeasure hg hV : Measure (Space d)),
      potentialField g (equilibriumMeasure hg hV) x + V x / 2 -
        equilibriumConstant hg hV = 0 := by
  set μV := equilibriumMeasure hg hV
  set m : Measure (Space d) := (μV : Measure (Space d))
  have hh_int : Integrable (potentialField g μV) m := by
    have hcont : Continuous (potentialField g μV) := by
      refine continuous_of_dominated (bound := fun _ ↦ g 0) ?_ ?_ (integrable_const (g 0)) ?_
      · intro x
        exact (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · intro x
        refine ae_of_all _ fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
        exact hg.le_zero _
      · exact ae_of_all _ fun y ↦ hg.continuous.comp (continuous_id.sub continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable (g 0) (ae_of_all _ fun x ↦ ?_)
    have hnonneg : 0 ≤ potentialField g μV x :=
      integral_nonneg fun y : Space d ↦ hg.nonneg (x - y)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc potentialField g μV x = ∫ y : Space d, g (x - y) ∂m := rfl
      _ ≤ ∫ _ : Space d, g 0 ∂m :=
          integral_mono_of_nonneg (ae_of_all _ fun y : Space d ↦ hg.nonneg (x - y))
            (integrable_const (g 0)) (ae_of_all _ fun y : Space d ↦ hg.le_zero (x - y))
      _ = g 0 := by simp [m]
  have hV_int : Integrable V m := integrable_potential_equilibriumMeasure hg hV
  set f : Space d → ℝ := fun x ↦ potentialField g μV x + V x / 2 - equilibriumConstant hg hV
  have hsum_int : Integrable (fun x : Space d ↦ potentialField g μV x + V x / 2) m :=
    hh_int.add (hV_int.div_const 2)
  have hf_int : Integrable f m := hsum_int.sub (integrable_const _)
  have hf_nonneg : 0 ≤ f := equilibrium_euler_lagrange_ge hg hV
  have hint_h : ∫ x : Space d, potentialField g μV x ∂m = interactionEnergy g μV := by
    rw [interactionEnergy_def, integral_prod _ (integrable_kernel_sub hg m m)]
    rfl
  have hint_zero : ∫ x : Space d, f x ∂m = 0 := by
    dsimp only [f]
    rw [integral_sub hsum_int (integrable_const _),
      integral_add hh_int (hV_int.div_const 2), integral_div, hint_h, equilibriumConstant_def]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, m]
    ring
  exact (integral_eq_zero_iff_of_nonneg hf_nonneg hf_int).mp hint_zero

/-- **Compactness of the support of the equilibrium measure** (Lemma 3.1 of `arXiv:2405.02625`):
the topological support `(equilibriumMeasure hg hV : Measure (Space d)).support` is compact. -/
theorem isCompact_tsupport_equilibriumMeasure (hg : IsWeaklyInteracting g)
    (hV : IsAdmissiblePotential V α₀) :
    IsCompact (equilibriumMeasure hg hV : Measure (Space d)).support := by
  set μV := equilibriumMeasure hg hV
  set m : Measure (Space d) := (μV : Measure (Space d))
  set c : ℝ := equilibriumConstant hg hV
  set F : Set (Space d) := {x : Space d | V x ≤ 2 * c}
  have hF_closed : IsClosed F := hV.lsc.isClosed_preimage (2 * c)
  have hcoerc : {x : Space d | 2 * c + 1 ≤ V x} ∈ cobounded (Space d) :=
    hV.coercive (Filter.Ici_mem_atTop (2 * c + 1))
  have hbdd_compl : IsBounded {x : Space d | 2 * c + 1 ≤ V x}ᶜ :=
    Bornology.isBounded_compl_iff.mpr hcoerc
  have hF_bdd : IsBounded F := by
    refine hbdd_compl.subset fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, F] at hx ⊢
    linarith
  have hF_compact : IsCompact F :=
    hF_bdd.isCompact_closure.of_isClosed_subset hF_closed subset_closure
  have hae_F : ∀ᵐ x ∂m, x ∈ F := by
    filter_upwards [equilibrium_euler_lagrange_ae_eq hg hV] with x hx
    have hh_nonneg : 0 ≤ potentialField g μV x :=
      integral_nonneg fun y : Space d ↦ hg.nonneg (x - y)
    simp only [Set.mem_ofPred_eq, F]
    linarith
  have hsupp_sub : m.support ⊆ F := m.support_subset_of_isClosed hF_closed hae_F
  exact hF_compact.of_isClosed_subset m.isClosed_support hsupp_sub

end EquilibriumMeasure

end Papers.arxiv_2405_02625
