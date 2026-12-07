module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Dashdondog Tsedenbayar,
   "On the real and imaginary parts of powers of the Volterra operator", arXiv:2402.09287,
   https://arxiv.org/abs/2402.09287. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.ClassicalVolterra
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2402_09287.Defs

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Volterra Powers, Real/Imaginary Kernels, and Structural Properties

This module establishes the explicit $L^2$ kernels and interval-integral formulas for powers $V^n$,
adjoint powers $V^{*n}$, real parts $\mathrm{Re}(V^n)$, and imaginary parts $\mathrm{Im}(V^n)$
of the classical Volterra operator on $L^2([0, 1]; \mathbb{C})$ (`arXiv:2402.09287v1`, Sections 1
and 2), including a counterexample to the printed sign power in `\eqref{E:Impowers}` and the
introductory compactness, Hilbert-Schmidt, injectivity, and non-vanishing properties.

## Main declarations

- `Papers.«arxiv-2402.09287».separableSpace_lp_two_unitIcc`:
  separability of $L^2([0, 1]; \mathbb{C})$.
- `Papers.«arxiv-2402.09287».volterraAdjointIteratedKernelL2`,
  `Papers.«arxiv-2402.09287».volterraAdjointIteratedKernelL2_def`,
  `Papers.«arxiv-2402.09287».coeFn_volterraAdjointIteratedKernelL2`,
  `Papers.«arxiv-2402.09287».coeFn_volterraL2CLM_pow`,
  `Papers.«arxiv-2402.09287».coeFn_adjoint_volterraL2CLM_pow`:
  explicit kernel and interval-integral formulas for $V^n$ and $V^{*n}$ (`\eqref{E:powers}`).
- `Papers.«arxiv-2402.09287».volterraRealPartKernelL2`,
  `Papers.«arxiv-2402.09287».volterraImaginaryPartKernelL2`,
  `Papers.«arxiv-2402.09287».coeFn_realPart_volterraL2CLM_pow`,
  `Papers.«arxiv-2402.09287».coeFn_imaginaryPart_volterraL2CLM_pow`,
  `Papers.«arxiv-2402.09287».errata_imPowers_odd_counterexample`:
  kernels and a.e. integral formulas for $\mathrm{Re}(V^n)$ and $\mathrm{Im}(V^n)$
  (`\eqref{E:Repowers}` and `\eqref{E:Impowers}`), repairing $\mathrm{sign}(x - t)^{n - 1}$ to
  $\mathrm{sign}(x - t)$ and exhibiting an explicit counterexample at $n = 1$.
- `Papers.«arxiv-2402.09287».injective_volterraL2CLM`,
  `Papers.«arxiv-2402.09287».not_hasEigenvalue_volterraL2CLM_pow`,
  `Papers.«arxiv-2402.09287».isCompactOperator_realPart_volterraL2CLM_pow`,
  `Papers.«arxiv-2402.09287».isCompactOperator_imaginaryPart_volterraL2CLM_pow`,
  `Papers.«arxiv-2402.09287».realPart_volterraL2CLM_pow_ne_zero`,
  `Papers.«arxiv-2402.09287».imaginaryPart_volterraL2CLM_pow_ne_zero`: Section 2 structural
  properties of $V^n$, $\mathrm{Re}(V^n)$, and $\mathrm{Im}(V^n)$.

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v1`):
  - `\label{S:intro}` (`\eqref{E:powers}`, `\eqref{E:Repowers}`, `\eqref{E:Impowers}`)
  - `\label{S:eigenvalues}` (introductory remarks on injectivity, absence of eigenvalues for $V^n$,
    compactness, Hilbert-Schmidt property, and non-vanishing of $\mathrm{Re}(V^n)$ and
    $\mathrm{Im}(V^n)$)

## Formalization notes

- In `paper_v4.tex`, Section 1 (`\eqref{E:Impowers}`, line 115), the kernel of $\mathrm{Im}(V^n)$
  is printed with $\mathrm{sign}(x - t)^{n - 1}$ in place of $\mathrm{sign}(x - t)$. For odd
  $n \ge 1$ (e.g. $n = 1$), $\mathrm{sign}(x - t)^{n - 1} = 1$, which gives the wrong sign for
  $t > x$ (witnessed by `errata_imPowers_odd_counterexample` and repaired in
  `coeFn_imaginaryPart_volterraL2CLM_pow`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

section UnitIntervalHelpers

private lemma unitIccMeasure_eq : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma unitIccMeasure_real_univ : unitIccMeasure.real univ = 1 := by
  rw [unitIccMeasure_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma ae_mem_unitIcc : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma ae_mem_unitIcc_prod :
    ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure),
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  ((Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
    (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc).and
    ((Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc)

private lemma ae_ne_unitIcc_prod :
    ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    Set.compl_ofPred (fun p : ℝ × ℝ ↦ p.1 = p.2) ▸
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  refine .of_forall fun x ↦ ?_
  rw [eventually_iff, mem_ae_iff, show {y : ℝ | x ≠ y}ᶜ = {x} by ext y; simp [eq_comm]]
  exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton)

private lemma integral_unitIccMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x, g x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, g x := by
  rw [unitIccMeasure_eq, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma integral_indicator_Iic_unitIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t, (if t ≤ x then g t else 0) ∂unitIccMeasure = ∫ t in (0 : ℝ)..x, g t := by
  have hfun : (fun t ↦ if t ≤ x then g t else 0) = (Iic x).indicator g := by
    ext t; simp [Set.indicator, mem_Iic]
  have hset : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨htx, h0t, _⟩ ↦ ⟨h0t, htx⟩, fun ⟨h0t, htx⟩ ↦ ⟨htx, h0t, htx.trans hx.2⟩⟩
  rw [hfun, unitIccMeasure_eq, setIntegral_indicator measurableSet_Iic, inter_comm, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]

private lemma integral_indicator_Ici_unitIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t, (if x ≤ t then g t else 0) ∂unitIccMeasure = ∫ t in x..(1 : ℝ), g t := by
  have hfun : (fun t ↦ if x ≤ t then g t else 0) = (Ici x).indicator g := by
    ext t; simp [Set.indicator, mem_Ici]
  have hset : Icc (0 : ℝ) 1 ∩ Ici x = Icc x 1 := by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun ⟨⟨_, ht1⟩, hxt⟩ ↦ ⟨hxt, ht1⟩, fun ⟨hxt, ht1⟩ ↦ ⟨⟨hx.1.trans hxt, ht1⟩, hxt⟩⟩
  rw [hfun, unitIccMeasure_eq, setIntegral_indicator measurableSet_Ici, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]

end UnitIntervalHelpers

section Separability

/-- The Hilbert space `Lp ℂ 2 unitIccMeasure` is separable. -/
theorem separableSpace_lp_two_unitIcc :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 unitIccMeasure) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

end Separability

attribute [local instance] separableSpace_lp_two_unitIcc

section AdjointIteratedAndPowers

/-- The adjoint iterated Volterra kernel $(K^{\diamond (m + 1)})^\dagger$ in
$L^2([0, 1]^2; \mathbb{K})$. -/
def volterraAdjointIteratedKernelL2 (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    Lp 𝕜 2 (unitIccMeasure.prod unitIccMeasure) :=
  adjointKernelL2 (iteratedKernelL2 (volterraKernelL2 𝕜) m)

/-- Definitional unfolding of `volterraAdjointIteratedKernelL2`. -/
theorem volterraAdjointIteratedKernelL2_def (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    volterraAdjointIteratedKernelL2 𝕜 m =
      adjointKernelL2 (iteratedKernelL2 (volterraKernelL2 𝕜) m) := by
  rw [volterraAdjointIteratedKernelL2]

/-- Almost-everywhere formula for `volterraAdjointIteratedKernelL2 𝕜 m` on $[0, 1]^2$. -/
theorem coeFn_volterraAdjointIteratedKernelL2 (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    (volterraAdjointIteratedKernelL2 𝕜 m : ℝ × ℝ → 𝕜) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p ↦ if p.1 ≤ p.2 then (((p.2 - p.1) ^ m / (m.factorial : ℝ) : ℝ) : 𝕜) else 0 := by
  rw [volterraAdjointIteratedKernelL2_def]
  have hswap := (Measure.measurePreserving_swap (μ := unitIccMeasure)
    (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_iteratedKernelL2_volterraKernelL2 (𝕜 := 𝕜) m)
  filter_upwards [coeFn_adjointKernelL2 (iteratedKernelL2 (volterraKernelL2 𝕜) m),
    hswap] with p hadj hsw
  have hsw' : iteratedKernelL2 (volterraKernelL2 𝕜) m p.swap =
      if p.1 ≤ p.2 then (((p.2 - p.1) ^ m / (m.factorial : ℝ) : ℝ) : 𝕜) else 0 := hsw
  rw [hadj, hsw']
  split_ifs <;> simp

/-- The Hilbert-Schmidt integral operator of `volterraAdjointIteratedKernelL2 𝕜 m` equals
`(volterraL2CLM 𝕜).adjoint ^ (m + 1)`. -/
theorem hilbertSchmidtIntegralCLM_volterraAdjointIteratedKernelL2 (𝕜 : Type*) [RCLike 𝕜]
    (m : ℕ) :
    hilbertSchmidtIntegralCLM (volterraAdjointIteratedKernelL2 𝕜 m) =
      (volterraL2CLM 𝕜).adjoint ^ (m + 1) := by
  rw [volterraAdjointIteratedKernelL2_def, ← adjoint_hilbertSchmidtIntegralCLM,
    hilbertSchmidtIntegralCLM_iteratedKernelL2, ← volterraL2CLM_def,
    ← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]

/-- The Hilbert-Schmidt integral operator of `volterraAdjointIteratedKernelL2 𝕜 m` equals
`((volterraL2CLM 𝕜) ^ (m + 1)).adjoint`. -/
theorem hilbertSchmidtIntegralCLM_volterraAdjointIteratedKernelL2_eq_adjoint_pow
    (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    hilbertSchmidtIntegralCLM (volterraAdjointIteratedKernelL2 𝕜 m) =
      ((volterraL2CLM 𝕜) ^ (m + 1)).adjoint := by
  rw [hilbertSchmidtIntegralCLM_volterraAdjointIteratedKernelL2,
    ← ContinuousLinearMap.star_eq_adjoint, ← star_pow, ContinuousLinearMap.star_eq_adjoint]

/-- Almost-everywhere forward integral representation for powers $V^n$ ($n \ge 1$) on
$L^2([0, 1]; \mathbb{K})$. -/
theorem coeFn_volterraL2CLM_pow {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (f : Lp 𝕜 2 unitIccMeasure) :
    ((volterraL2CLM 𝕜 ^ n) f : ℝ → 𝕜) =ᵐ[unitIccMeasure] fun x ↦
      ∫ t in (0 : ℝ)..x, (((x - t) ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : 𝕜) * f t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, volterraL2CLM_def,
    ← hilbertSchmidtIntegralCLM_iteratedKernelL2]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (iteratedKernelL2 (volterraKernelL2 𝕜) m) f,
    Measure.ae_ae_of_ae_prod (coeFn_iteratedKernelL2_volterraKernelL2 (𝕜 := 𝕜) m),
    ae_mem_unitIcc] with x hVx hKx hx
  rw [hVx]
  have hint : ∫ t, iteratedKernelL2 (volterraKernelL2 𝕜) m (x, t) * f t ∂unitIccMeasure =
      ∫ t, (if t ≤ x then
        (((x - t) ^ m / (m.factorial : ℝ) : ℝ) : 𝕜) * f t else 0) ∂unitIccMeasure :=
    integral_congr_ae (hKx.mono fun t ht ↦ by
      dsimp only at ht ⊢
      rw [ht]
      split_ifs <;> simp)
  rw [hint, integral_indicator_Iic_unitIcc _ hx]

/-- Almost-everywhere backward integral representation for adjoint powers $V^{*n}$ ($n \ge 1$) on
$L^2([0, 1]; \mathbb{K})$. -/
theorem coeFn_adjoint_volterraL2CLM_pow {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (f : Lp 𝕜 2 unitIccMeasure) :
    (((volterraL2CLM 𝕜).adjoint ^ n) f : ℝ → 𝕜) =ᵐ[unitIccMeasure] fun x ↦
      ∫ t in x..(1 : ℝ), (((t - x) ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : 𝕜) * f t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel,
    ← hilbertSchmidtIntegralCLM_volterraAdjointIteratedKernelL2]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (volterraAdjointIteratedKernelL2 𝕜 m) f,
    Measure.ae_ae_of_ae_prod (coeFn_volterraAdjointIteratedKernelL2 𝕜 m),
    ae_mem_unitIcc] with x hVx hKx hx
  rw [hVx]
  have hint : ∫ t, volterraAdjointIteratedKernelL2 𝕜 m (x, t) * f t ∂unitIccMeasure =
      ∫ t, (if x ≤ t then
        (((t - x) ^ m / (m.factorial : ℝ) : ℝ) : 𝕜) * f t else 0) ∂unitIccMeasure :=
    integral_congr_ae (hKx.mono fun t ht ↦ by
      dsimp only at ht ⊢
      rw [ht]
      split_ifs <;> simp)
  rw [hint, integral_indicator_Ici_unitIcc _ hx]

end AdjointIteratedAndPowers

section RealImaginaryKernels

/-- The real-part Volterra kernel $(x, t) \mapsto |x - t|^{n - 1} / (2 (n - 1)!)$ belongs to
$L^2([0, 1]^2; \mathbb{C})$. -/
theorem memLp_volterraRealPartKernel (n : ℕ) :
    MemLp (fun p : ℝ × ℝ ↦ ((|p.1 - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ))
      2 (unitIccMeasure.prod unitIccMeasure) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ((|p.1 - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ)) := by fun_prop
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (1 / (2 * ((n - 1).factorial : ℝ))) ?_
  filter_upwards [ae_mem_unitIcc_prod] with p ⟨hp1, hp2⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdiff : |p.1 - p.2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
  exact pow_le_one₀ (abs_nonneg _) hdiff

/-- The $L^2([0, 1]^2; \mathbb{C})$ kernel of $\mathrm{Re}(V^n)$ for $n \ge 1$. -/
def volterraRealPartKernelL2 (n : ℕ) : Lp ℂ 2 (unitIccMeasure.prod unitIccMeasure) :=
  (memLp_volterraRealPartKernel n).toLp
    (fun p : ℝ × ℝ ↦ ((|p.1 - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ))

/-- Definitional unfolding of `volterraRealPartKernelL2`. -/
theorem volterraRealPartKernelL2_def (n : ℕ) :
    volterraRealPartKernelL2 n = (memLp_volterraRealPartKernel n).toLp
      (fun p : ℝ × ℝ ↦
        ((|p.1 - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ)) := by
  rw [volterraRealPartKernelL2]

/-- Almost-everywhere formula for `volterraRealPartKernelL2 n` on $[0, 1]^2$. -/
theorem coeFn_volterraRealPartKernelL2 (n : ℕ) :
    (volterraRealPartKernelL2 n : ℝ × ℝ → ℂ) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p ↦ ((|p.1 - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) := by
  rw [volterraRealPartKernelL2_def]
  exact (memLp_volterraRealPartKernel n).coeFn_toLp

/-- The imaginary-part Volterra kernel
$(x, t) \mapsto \frac{1}{i} \frac{|x - t|^{n - 1} \mathrm{sign}(x - t)}{2 (n - 1)!}$ belongs to
$L^2([0, 1]^2; \mathbb{C})$. -/
theorem memLp_volterraImaginaryPartKernel (n : ℕ) :
    MemLp (fun p : ℝ × ℝ ↦
        ((|p.1 - p.2| ^ (n - 1) * Real.sign (p.1 - p.2) /
          (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) / Complex.I)
      2 (unitIccMeasure.prod unitIccMeasure) := by
  have hsign : Measurable fun p : ℝ × ℝ ↦ Real.sign (p.1 - p.2) := by
    change Measurable fun p : ℝ × ℝ ↦
      if p.1 - p.2 < 0 then (-1 : ℝ) else if 0 < p.1 - p.2 then 1 else 0
    refine Measurable.ite (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const)
      measurable_const
      (Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd))
        measurable_const measurable_const)
  have hpow_meas : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (n - 1) := by fun_prop
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ((|p.1 - p.2| ^ (n - 1) * Real.sign (p.1 - p.2) /
        (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) / Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp ((hpow_meas.mul hsign).div_const _)).div_const _
  refine MemLp.of_bound hmeas.aestronglyMeasurable (1 / (2 * ((n - 1).factorial : ℝ))) ?_
  filter_upwards [ae_mem_unitIcc_prod] with p ⟨hp1, hp2⟩
  rw [norm_div, Complex.norm_I, div_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n - 1).factorial : ℝ)), abs_mul,
    abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdiff : |p.1 - p.2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
  have hpow : |p.1 - p.2| ^ (n - 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hdiff
  have hsgn : |Real.sign (p.1 - p.2)| ≤ 1 := by
    rcases Real.sign_apply_eq (p.1 - p.2) with h | h | h <;> rw [h] <;> norm_num
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hsgn).trans hpow

/-- The $L^2([0, 1]^2; \mathbb{C})$ kernel of $\mathrm{Im}(V^n)$ for $n \ge 1$. -/
def volterraImaginaryPartKernelL2 (n : ℕ) : Lp ℂ 2 (unitIccMeasure.prod unitIccMeasure) :=
  (memLp_volterraImaginaryPartKernel n).toLp (fun p : ℝ × ℝ ↦
    ((|p.1 - p.2| ^ (n - 1) * Real.sign (p.1 - p.2) /
      (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) / Complex.I)

/-- Definitional unfolding of `volterraImaginaryPartKernelL2`. -/
theorem volterraImaginaryPartKernelL2_def (n : ℕ) :
    volterraImaginaryPartKernelL2 n = (memLp_volterraImaginaryPartKernel n).toLp (fun p : ℝ × ℝ ↦
      ((|p.1 - p.2| ^ (n - 1) * Real.sign (p.1 - p.2) /
        (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) / Complex.I) := by
  rw [volterraImaginaryPartKernelL2]

/-- Almost-everywhere formula for `volterraImaginaryPartKernelL2 n` on $[0, 1]^2$. -/
theorem coeFn_volterraImaginaryPartKernelL2 (n : ℕ) :
    (volterraImaginaryPartKernelL2 n : ℝ × ℝ → ℂ) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p ↦ ((|p.1 - p.2| ^ (n - 1) * Real.sign (p.1 - p.2) /
        (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) / Complex.I := by
  rw [volterraImaginaryPartKernelL2_def]
  exact (memLp_volterraImaginaryPartKernel n).coeFn_toLp

/-- For $n \ge 1$, the real part $\mathrm{Re}(V^n)$ equals the Hilbert-Schmidt integral operator
with kernel `volterraRealPartKernelL2 n`. -/
theorem realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM {n : ℕ} (hn : 1 ≤ n) :
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
      hilbertSchmidtIntegralCLM (volterraRealPartKernelL2 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one, realPart_coe_eq,
    ← hilbertSchmidtIntegralCLM_volterraAdjointIteratedKernelL2_eq_adjoint_pow,
    volterraL2CLM_def, ← hilbertSchmidtIntegralCLM_iteratedKernelL2, ← map_add, ← map_smul]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ)
      (iteratedKernelL2 (volterraKernelL2 ℂ) m + volterraAdjointIteratedKernelL2 ℂ m),
    Lp.coeFn_add (iteratedKernelL2 (volterraKernelL2 ℂ) m) (volterraAdjointIteratedKernelL2 ℂ m),
    coeFn_iteratedKernelL2_volterraKernelL2 (𝕜 := ℂ) m,
    coeFn_volterraAdjointIteratedKernelL2 ℂ m,
    coeFn_volterraRealPartKernelL2 (m + 1), ae_ne_unitIcc_prod]
    with p hsmul hadd hK1 hK2 hre hne
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, hK1, hK2, hre, Nat.add_sub_cancel]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ p.2 ≤ p.1 := not_le.mpr hlt
    rw [ite_eq_right hnot, ite_eq_left hlt.le, zero_add, abs_of_neg (sub_neg.mpr hlt), neg_sub,
      RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  · have hnot : ¬ p.1 ≤ p.2 := not_le.mpr hgt
    rw [ite_eq_left hgt.le, ite_eq_right hnot, add_zero, abs_of_pos (sub_pos.mpr hgt),
      RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring

/-- Almost-everywhere integral formula for $\mathrm{Re}(V^n) f$ ($n \ge 1$). -/
theorem coeFn_realPart_volterraL2CLM_pow {n : ℕ} (hn : 1 ≤ n) (f : Lp ℂ 2 unitIccMeasure) :
    ((ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ)
      =ᵐ[unitIccMeasure] fun x ↦
        (2⁻¹ : ℂ) * ∫ t in (0 : ℝ)..1,
          (((|x - t| ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ)) * f t := by
  rw [realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (volterraRealPartKernelL2 n) f,
    Measure.ae_ae_of_ae_prod (coeFn_volterraRealPartKernelL2 n)] with x hx hKx
  rw [hx, integral_unitIccMeasure, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hIcc : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 →
      volterraRealPartKernelL2 n (x, t) =
        ((|x - t| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) :=
    (ae_restrict_iff' measurableSet_Icc).mp hKx
  refine hIcc.mono fun t ht hmem ↦ ?_
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (by simp)) hmem
  rw [ht ht_Icc]
  push_cast
  ring

/-- For $n \ge 1$, the imaginary part $\mathrm{Im}(V^n)$ equals the Hilbert-Schmidt integral
operator with kernel `volterraImaginaryPartKernelL2 n`. -/
theorem imaginaryPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM {n : ℕ} (hn : 1 ≤ n) :
    (ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
      hilbertSchmidtIntegralCLM (volterraImaginaryPartKernelL2 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one, imaginaryPart_coe_eq,
    ← hilbertSchmidtIntegralCLM_volterraAdjointIteratedKernelL2_eq_adjoint_pow,
    volterraL2CLM_def, ← hilbertSchmidtIntegralCLM_iteratedKernelL2, ← map_sub, ← map_smul]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul ((2 * Complex.I)⁻¹ : ℂ)
      (iteratedKernelL2 (volterraKernelL2 ℂ) m - volterraAdjointIteratedKernelL2 ℂ m),
    Lp.coeFn_sub (iteratedKernelL2 (volterraKernelL2 ℂ) m) (volterraAdjointIteratedKernelL2 ℂ m),
    coeFn_iteratedKernelL2_volterraKernelL2 (𝕜 := ℂ) m,
    coeFn_volterraAdjointIteratedKernelL2 ℂ m,
    coeFn_volterraImaginaryPartKernelL2 (m + 1), ae_ne_unitIcc_prod]
    with p hsmul hsub hK1 hK2 him hne
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hK1, hK2, him, Nat.add_sub_cancel]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ p.2 ≤ p.1 := not_le.mpr hlt
    rw [ite_eq_right hnot, ite_eq_left hlt.le, zero_sub, abs_of_neg (sub_neg.mpr hlt), neg_sub,
      Real.sign_of_neg (sub_neg.mpr hlt), RCLike.ofReal_eq_complex_ofReal]
    push_cast
    field_simp [Complex.I_ne_zero]
  · have hnot : ¬ p.1 ≤ p.2 := not_le.mpr hgt
    rw [ite_eq_left hgt.le, ite_eq_right hnot, sub_zero, abs_of_pos (sub_pos.mpr hgt),
      Real.sign_of_pos (sub_pos.mpr hgt), RCLike.ofReal_eq_complex_ofReal]
    push_cast
    field_simp [Complex.I_ne_zero]

/-- Almost-everywhere repaired integral formula for $\mathrm{Im}(V^n) f$ ($n \ge 1$) with linear
sign factor $\mathrm{sign}(x - t)$. -/
theorem coeFn_imaginaryPart_volterraL2CLM_pow {n : ℕ} (hn : 1 ≤ n) (f : Lp ℂ 2 unitIccMeasure) :
    ((ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ)
      =ᵐ[unitIccMeasure] fun x ↦
        ((2 * Complex.I)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..1,
          (((|x - t| ^ (n - 1) * Real.sign (x - t) /
            ((n - 1).factorial : ℝ) : ℝ) : ℂ)) * f t := by
  rw [imaginaryPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (volterraImaginaryPartKernelL2 n) f,
    Measure.ae_ae_of_ae_prod (coeFn_volterraImaginaryPartKernelL2 n)] with x hx hKx
  rw [hx, integral_unitIccMeasure, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hIcc : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 →
      volterraImaginaryPartKernelL2 n (x, t) =
        ((|x - t| ^ (n - 1) * Real.sign (x - t) /
          (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) / Complex.I :=
    (ae_restrict_iff' measurableSet_Icc).mp hKx
  refine hIcc.mono fun t ht hmem ↦ ?_
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (by simp)) hmem
  rw [ht ht_Icc]
  push_cast
  field_simp [Complex.I_ne_zero]

/-- Counterexample at $n = 1$ and $f \equiv 1$ showing that the un-repaired imaginary-part formula
with $\mathrm{sign}(x - t)^{n - 1}$ is not a.e. equal to $\mathrm{Im}(V^1) f$. -/
theorem errata_imPowers_odd_counterexample :
    let f : Lp ℂ 2 unitIccMeasure := Lp.const 2 unitIccMeasure (1 : ℂ)
    ¬ (((ℑ (volterraL2CLM ℂ ^ 1) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ ((2 * Complex.I)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(1 : ℝ),
        (((|x - t| ^ (1 - 1) * Real.sign (x - t) ^ (1 - 1) /
          ((1 - 1).factorial : ℝ) : ℝ) : ℂ)) * f t) := by
  intro f heq
  have hf1 : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → f t = 1 :=
    (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_const 2 unitIccMeasure (1 : ℂ))
  have hlhs : ((ℑ (volterraL2CLM ℂ ^ 1) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ ((2 * Complex.I)⁻¹ : ℂ) * ((2 * x - 1 : ℝ) : ℂ) := by
    have hV : ((volterraL2CLM ℂ ^ 1) f : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ (x : ℂ) := by
      filter_upwards [coeFn_volterraL2CLM_pow (𝕜 := ℂ) (n := 1) le_rfl f, ae_mem_unitIcc]
        with x hx hmem
      rw [hx]
      have hcongr : ∫ t in (0 : ℝ)..x,
          (((((x - t) ^ (1 - 1) / ((1 - 1).factorial : ℝ) : ℝ) : ℂ))) * f t =
          ∫ _ in (0 : ℝ)..x, (1 : ℂ) := by
        refine intervalIntegral.integral_congr_ae (hf1.mono fun t ht htmem ↦ ?_)
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hmem)) htmem
        simp [ht ht_Icc]
      calc
        ∫ t in (0 : ℝ)..x,
            (((((x - t) ^ (1 - 1) / ((1 - 1).factorial : ℝ) : ℝ) : ℂ))) * f t
            = ∫ _ in (0 : ℝ)..x, (1 : ℂ) := hcongr
        _ = (x : ℂ) := by simp
    have hVadj : (((volterraL2CLM ℂ).adjoint ^ 1) f : ℝ → ℂ) =ᵐ[unitIccMeasure]
        fun x ↦ ((1 - x : ℝ) : ℂ) := by
      filter_upwards [coeFn_adjoint_volterraL2CLM_pow (𝕜 := ℂ) (n := 1) le_rfl f, ae_mem_unitIcc]
        with x hx hmem
      rw [hx]
      have hcongr : ∫ t in x..(1 : ℝ),
          (((((t - x) ^ (1 - 1) / ((1 - 1).factorial : ℝ) : ℝ) : ℂ))) * f t =
          ∫ _ in x..(1 : ℝ), (1 : ℂ) := by
        refine intervalIntegral.integral_congr_ae (hf1.mono fun t ht htmem ↦ ?_)
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc hmem ⟨zero_le_one, le_rfl⟩)) htmem
        simp [ht ht_Icc]
      calc
        ∫ t in x..(1 : ℝ),
            (((((t - x) ^ (1 - 1) / ((1 - 1).factorial : ℝ) : ℝ) : ℂ))) * f t
            = ∫ _ in x..(1 : ℝ), (1 : ℂ) := hcongr
        _ = ((1 - x : ℝ) : ℂ) := by simp
    have him_eq : (ℑ (volterraL2CLM ℂ ^ 1) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f =
        ((2 * Complex.I)⁻¹ : ℂ) •
          ((volterraL2CLM ℂ ^ 1) f - ((volterraL2CLM ℂ).adjoint ^ 1) f) := by
      rw [imaginaryPart_coe_eq, pow_one]
      rfl
    rw [him_eq]
    filter_upwards [Lp.coeFn_smul ((2 * Complex.I)⁻¹ : ℂ)
        ((volterraL2CLM ℂ ^ 1) f - ((volterraL2CLM ℂ).adjoint ^ 1) f),
      Lp.coeFn_sub ((volterraL2CLM ℂ ^ 1) f) (((volterraL2CLM ℂ).adjoint ^ 1) f),
      hV, hVadj] with x hsmul hsub hx1 hx2
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hx1, hx2]
    push_cast
    ring
  have hrhs : (fun x : ℝ ↦ ((2 * Complex.I)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(1 : ℝ),
      (((|x - t| ^ (1 - 1) * Real.sign (x - t) ^ (1 - 1) /
        ((1 - 1).factorial : ℝ) : ℝ) : ℂ)) * f t) =
      fun _ ↦ ((2 * Complex.I)⁻¹ : ℂ) := by
    ext x
    have hcongr : ∫ t in (0 : ℝ)..(1 : ℝ),
        (((|x - t| ^ (1 - 1) * Real.sign (x - t) ^ (1 - 1) /
          ((1 - 1).factorial : ℝ) : ℝ) : ℂ)) * f t =
        ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℂ) := by
      refine intervalIntegral.integral_congr_ae (hf1.mono fun t ht htmem ↦ ?_)
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (by simp)) htmem
      simp [ht ht_Icc]
    rw [hcongr]
    simp
  rw [hrhs] at heq
  have hae : ∀ᵐ x ∂unitIccMeasure, x = 1 := by
    filter_upwards [hlhs, heq] with x h1 h2
    have hmul : ((2 * Complex.I)⁻¹ : ℂ) * ((2 * x - 1 : ℝ) : ℂ) =
        ((2 * Complex.I)⁻¹ : ℂ) * 1 := by
      rw [mul_one, ← h1, h2]
    have hc := mul_left_cancel₀ (inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)) hmul
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    linarith
  have hne1 : ∀ᵐ x ∂unitIccMeasure, x ≠ (1 : ℝ) := by
    rw [eventually_iff, mem_ae_iff, show {x : ℝ | x ≠ 1}ᶜ = {1} by ext x; simp]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {1}).trans_eq Real.volume_singleton)
  have hfalse : ∀ᵐ _ ∂unitIccMeasure, False :=
    (hae.and hne1).mono fun _ ⟨h1, hne⟩ ↦ hne h1
  have huniv0 : unitIccMeasure.real univ = 0 := by
    rw [Measure.real, measure_mono_null (fun _ _ ↦ not_false) (ae_iff.mp hfalse)]
    simp
  linarith [unitIccMeasure_real_univ]

end RealImaginaryKernels

section Section2Properties

/-- The classical Volterra operator `volterraL2CLM 𝕜` is injective on `Lp 𝕜 2 unitIccMeasure`. -/
theorem injective_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (volterraL2CLM 𝕜) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hf_int : Integrable f unitIccMeasure := (Lp.memLp f).integrable one_le_two
  have hf_int_Icc : IntegrableOn f (Icc (0 : ℝ) 1) volume := by
    rwa [IntegrableOn, ← unitIccMeasure_eq]
  let F : ℝ → 𝕜 := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    have hu : IntegrableOn f (uIcc (0 : ℝ) 1) volume := by
      simpa only [uIcc_of_le zero_le_one] using hf_int_Icc
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hu
  have hF_ae : ∀ᵐ x ∂unitIccMeasure, F x = 0 := by
    have h0 : (volterraL2CLM 𝕜 f : ℝ → 𝕜) =ᵐ[unitIccMeasure] 0 := by
      rw [hf]; exact Lp.coeFn_zero 𝕜 2 unitIccMeasure
    filter_upwards [coeFn_volterraL2CLM f, h0] with x hVx hx0
    exact hVx.symm.trans hx0
  have hF_all : ∀ x ∈ Icc (0 : ℝ) 1, F x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨U, hUo, hxU, hUne⟩ :=
      continuousOn_iff.mp hF_cont x hx (Metric.ball (F x) ‖F x‖) Metric.isOpen_ball
        (Metric.mem_ball_self (norm_pos_iff.mpr hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hIoo_sub : Ioo (max 0 (x - δ / 2)) (min 1 (x + δ / 2)) ⊆ U ∩ Icc 0 1 := by
      intro y hy
      refine ⟨hball (Metric.mem_ball.mpr ?_), ⟨(le_max_left _ _).trans hy.1.le,
        hy.2.le.trans (min_le_left _ _)⟩⟩
      rw [Real.dist_eq, abs_lt]
      constructor
      · have h1 : x - δ / 2 ≤ max 0 (x - δ / 2) := le_max_right _ _
        linarith [hy.1]
      · have h2 : min 1 (x + δ / 2) ≤ x + δ / 2 := min_le_right _ _
        linarith [hy.2]
    have hlt : max 0 (x - δ / 2) < min 1 (x + δ / 2) := by
      simp only [lt_min_iff, max_lt_iff]
      refine ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    have hpos : 0 < unitIccMeasure (Ioo (max 0 (x - δ / 2)) (min 1 (x + δ / 2))) := by
      rw [unitIccMeasure_eq, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))),
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    have hnull : unitIccMeasure (U ∩ Icc (0 : ℝ) 1) = 0 := by
      have hsub : U ∩ Icc (0 : ℝ) 1 ⊆ {y : ℝ | F y ≠ 0} := fun y hy ↦ by
        have hball0 : F y ∈ Metric.ball (F x) ‖F x‖ := hUne hy
        rw [Metric.mem_ball, dist_eq_norm] at hball0
        intro hFy0
        rw [hFy0, zero_sub, norm_neg] at hball0
        exact hball0.false
      exact measure_mono_null hsub (ae_iff.mp hF_ae)
    exact hpos.ne' (measure_mono_null hIoo_sub hnull)
  have hIic : ∀ a : ℝ, ∫ t in Iic a, f t ∂unitIccMeasure = 0 := by
    intro a
    rw [show ∫ t in Iic a, f t ∂unitIccMeasure =
        ∫ t in Iic a, f t ∂(volume.restrict (Icc (0 : ℝ) 1)) from rfl,
      Measure.restrict_restrict measurableSet_Iic]
    rcases lt_or_ge a 0 with ha0 | ha0
    · have hempty : Iic a ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro hta h0t _; linarith
      rw [hempty, setIntegral_empty]
    · rcases le_or_gt a 1 with ha1 | ha1
      · have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
          ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨hta, h0t, _⟩ ↦ ⟨h0t, hta⟩, fun ⟨h0t, hta⟩ ↦ ⟨hta, h0t, hta.trans ha1⟩⟩
        rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha0]
        exact hF_all a ⟨ha0, ha1⟩
      · have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
          ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨ht.2.trans ha1.le, ht⟩⟩
        rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        exact hF_all 1 ⟨zero_le_one, le_rfl⟩
  have huniv : ∫ t, f t ∂unitIccMeasure = 0 := by
    have hset : Iic (1 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨ht.2, ht⟩⟩
    have h1 := hIic 1
    rw [show ∫ t in Iic (1 : ℝ), f t ∂unitIccMeasure =
        ∫ t in Iic (1 : ℝ), f t ∂(volume.restrict (Icc (0 : ℝ) 1)) from rfl,
      Measure.restrict_restrict measurableSet_Iic, hset] at h1
    simpa only [← unitIccMeasure_eq, setIntegral_univ] using h1
  have hall_set : ∀ s : Set ℝ, MeasurableSet s → ∫ t in s, f t ∂unitIccMeasure = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic with
    | empty => exact setIntegral_empty
    | basic t ht =>
      obtain ⟨a, rfl⟩ := ht
      exact hIic a
    | compl t ht ih =>
      have hadd := integral_add_compl ht hf_int
      rw [ih, zero_add, huniv] at hadd
      exact hadd
    | iUnion g hdisj hmeas ih =>
      rw [integral_iUnion hmeas hdisj hf_int.integrableOn]
      simp [ih]
  exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero f two_ne_zero ENNReal.ofNat_ne_top
    (fun _ _ _ ↦ hf_int.integrableOn) (fun s hs _ ↦ hall_set s hs)).trans
    (Lp.coeFn_zero 𝕜 2 unitIccMeasure).symm)

/-- For $n \ge 1$, the power $V^n$ on $L^2([0, 1]; \mathbb{C})$ has no eigenvalues (neither $0$ nor
nonzero). -/
theorem not_hasEigenvalue_volterraL2CLM_pow {n : ℕ} (hn : 1 ≤ n) (μ : ℂ) :
    ¬ Module.End.HasEigenvalue
      ((volterraL2CLM ℂ ^ n : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ := by
  intro hμ
  by_cases hμ0 : μ = 0
  · subst hμ0
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv0 : (volterraL2CLM ℂ ^ n) v = 0 := by
      have h := Module.End.mem_eigenspace_iff.mp hv_mem
      simpa only [ContinuousLinearMap.coe_coe, zero_smul] using h
    have hinj : ∀ m : ℕ, Function.Injective (volterraL2CLM ℂ ^ m) := fun m ↦ by
      induction m with
      | zero => exact Function.injective_id
      | succ k ih =>
        rw [pow_succ, ContinuousLinearMap.mul_def]
        exact ih.comp (injective_volterraL2CLM ℂ)
    exact hv_ne ((hinj n) (hv0.trans (map_zero _).symm))
  · have hspec : μ ∈ spectrum ℂ (volterraL2CLM ℂ ^ n) := by
      rw [ContinuousLinearMap.spectrum_eq]
      exact hμ.mem_spectrum
    have hqn : IsQuasinilpotent (volterraL2CLM ℂ ^ n) :=
      (isQuasinilpotent_volterraL2CLM ℂ).pow (Nat.pos_iff_ne_zero.mp hn)
    have hsub := (isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp hqn) hspec
    exact hμ0 (Set.mem_singleton_iff.mp hsub)

/-- For $n \ge 1$, $\mathrm{Re}(V^n)$ is a compact operator on $L^2([0, 1]; \mathbb{C})$. -/
theorem isCompactOperator_realPart_volterraL2CLM_pow {n : ℕ} (hn : 1 ≤ n) :
    IsCompactOperator
      (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
  rw [realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn]
  exact isCompactOperator_hilbertSchmidtIntegralCLM _

/-- For $n \ge 1$, $\mathrm{Im}(V^n)$ is a compact operator on $L^2([0, 1]; \mathbb{C})$. -/
theorem isCompactOperator_imaginaryPart_volterraL2CLM_pow {n : ℕ} (hn : 1 ≤ n) :
    IsCompactOperator
      (ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
  rw [imaginaryPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn]
  exact isCompactOperator_hilbertSchmidtIntegralCLM _

/-- For $n \ge 1$, $\mathrm{Re}(V^n)$ has finite Hilbert-Schmidt energy in every Hilbert basis of
$L^2([0, 1]; \mathbb{C})$. -/
theorem hilbertSchmidtEnergy_realPart_volterraL2CLM_pow_ne_top {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 unitIccMeasure)) :
    ((ℜ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn]
  exact hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b _

/-- For $n \ge 1$, $\mathrm{Im}(V^n)$ has finite Hilbert-Schmidt energy in every Hilbert basis of
$L^2([0, 1]; \mathbb{C})$. -/
theorem hilbertSchmidtEnergy_imaginaryPart_volterraL2CLM_pow_ne_top {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 unitIccMeasure)) :
    ((ℑ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).hilbertSchmidtEnergy b ≠ ⊤ := by
  rw [imaginaryPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn]
  exact hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b _

private lemma prod_unitIccMeasure_Ioo_half_pos :
    0 < (unitIccMeasure.prod unitIccMeasure) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (1 / 2 : ℝ) 1) := by
  rw [Measure.prod_prod]
  have h1 : 0 < unitIccMeasure (Ioo (0 : ℝ) (1 / 2)) := by
    rw [unitIccMeasure_eq, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))),
      Real.volume_Ioo]
    norm_num
  have h2 : 0 < unitIccMeasure (Ioo (1 / 2 : ℝ) 1) := by
    rw [unitIccMeasure_eq, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)),
      Real.volume_Ioo]
    norm_num
  exact ENNReal.mul_pos h1.ne' h2.ne'

/-- For $n \ge 1$, $\mathrm{Re}(V^n)$ is a nonzero operator on $L^2([0, 1]; \mathbb{C})$. -/
theorem realPart_volterraL2CLM_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (ℜ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) ≠ 0 := by
  intro h0
  have hnorm0 :
      (hilbertSchmidtIntegralCLM (volterraRealPartKernelL2 n)).hilbertSchmidtNorm = 0 := by
    rw [← realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn, h0,
      ContinuousLinearMap.hilbertSchmidtNorm_zero]
  have hker0 : volterraRealPartKernelL2 n = 0 := by
    rw [hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq] at hnorm0
    exact norm_eq_zero.mp hnorm0
  have hae : (volterraRealPartKernelL2 n : ℝ × ℝ → ℂ) =ᵐ[unitIccMeasure.prod unitIccMeasure] 0 := by
    rw [hker0]; exact Lp.coeFn_zero _ _ _
  set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (1 / 2 : ℝ) 1
  have hex : ∃ p ∈ S,
      (volterraRealPartKernelL2 n : ℝ × ℝ → ℂ) p = 0 ∧
      (volterraRealPartKernelL2 n : ℝ × ℝ → ℂ) p =
        ((|p.1 - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) := by
    by_contra hno
    push Not at hno
    have hnull : (unitIccMeasure.prod unitIccMeasure) S = 0 := by
      refine measure_mono_null (fun p hp ↦ ?_)
        (ae_iff.mp (hae.and (coeFn_volterraRealPartKernelL2 n)))
      exact fun ⟨h1, h2⟩ ↦ hno p hp h1 h2
    exact prod_unitIccMeasure_Ioo_half_pos.ne' hnull
  obtain ⟨p, hpS, hp0, hpk⟩ := hex
  rw [hp0] at hpk
  have hlt : p.1 < p.2 := hpS.1.2.trans hpS.2.1
  have hpos_val : 0 < |p.1 - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) :=
    div_pos (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hlt.ne)) _) (by positivity)
  have hre := congrArg Complex.re hpk
  simp only [Complex.zero_re, Complex.ofReal_re] at hre
  exact hpos_val.ne hre

/-- For $n \ge 1$, $\mathrm{Im}(V^n)$ is a nonzero operator on $L^2([0, 1]; \mathbb{C})$. -/
theorem imaginaryPart_volterraL2CLM_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (ℑ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) ≠ 0 := by
  intro h0
  have hnorm0 :
      (hilbertSchmidtIntegralCLM (volterraImaginaryPartKernelL2 n)).hilbertSchmidtNorm = 0 := by
    rw [← imaginaryPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn, h0,
      ContinuousLinearMap.hilbertSchmidtNorm_zero]
  have hker0 : volterraImaginaryPartKernelL2 n = 0 := by
    rw [hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq] at hnorm0
    exact norm_eq_zero.mp hnorm0
  have hae :
      (volterraImaginaryPartKernelL2 n : ℝ × ℝ → ℂ) =ᵐ[unitIccMeasure.prod unitIccMeasure] 0 := by
    rw [hker0]; exact Lp.coeFn_zero _ _ _
  set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (1 / 2 : ℝ) 1
  have hex : ∃ p ∈ S,
      (volterraImaginaryPartKernelL2 n : ℝ × ℝ → ℂ) p = 0 ∧
      (volterraImaginaryPartKernelL2 n : ℝ × ℝ → ℂ) p =
        ((|p.1 - p.2| ^ (n - 1) * Real.sign (p.1 - p.2) /
          (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) / Complex.I := by
    by_contra hno
    push Not at hno
    have hnull : (unitIccMeasure.prod unitIccMeasure) S = 0 := by
      refine measure_mono_null (fun p hp ↦ ?_)
        (ae_iff.mp (hae.and (coeFn_volterraImaginaryPartKernelL2 n)))
      exact fun ⟨h1, h2⟩ ↦ hno p hp h1 h2
    exact prod_unitIccMeasure_Ioo_half_pos.ne' hnull
  obtain ⟨p, hpS, hp0, hpk⟩ := hex
  rw [hp0, Real.sign_of_neg (sub_neg.mpr (hpS.1.2.trans hpS.2.1))] at hpk
  have hmul : (0 : ℂ) * Complex.I =
      ((|p.1 - p.2| ^ (n - 1) * (-1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) := by
    have h := congrArg (· * Complex.I) hpk
    rwa [div_mul_cancel₀ _ Complex.I_ne_zero] at h
  rw [zero_mul] at hmul
  have him_val := congrArg Complex.re hmul
  simp only [Complex.zero_re, Complex.ofReal_re] at him_val
  have hneg_val : |p.1 - p.2| ^ (n - 1) * (-1) / (2 * ((n - 1).factorial : ℝ)) < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos (abs_pos.mpr (sub_ne_zero.mpr
        (hpS.1.2.trans hpS.2.1).ne)) _) (by norm_num))
      (by positivity)
  exact hneg_val.ne him_val.symm

end Section2Properties

end Papers.arxiv_2402_09287
