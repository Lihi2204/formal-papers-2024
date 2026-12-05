module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Generating Functional Approach for Free Energy Fluctuations (Appendix A)

Lean 4 formalization of Appendix A ("Generating functional approach") of Takashi Takahashi,
*Replica Analysis for Ensemble Techniques in Variable Selection* (`arXiv:2408.16799v1`,
https://arxiv.org/abs/2408.16799; J. Phys. Soc. Jpn. 94, 031011 (2025)).

Appendix A derives the hierarchically replicated system of Eq. (13) from the large-deviation
generating function of the algorithmic fluctuations of the free energy density
$f^{(\beta)}(D, D^\ast)$ at inverse temperature $\beta$ and system dimension $N$.

## Main declarations

- **Free energy density and generating function**:
  - `freeEnergyDensity`, `freeEnergyDensity_def`,
    `freeEnergyGenFunc`, `freeEnergyGenFunc_def`,
    `Papers.arxiv_2408_16799.freeEnergyGenFunc_zero_measure`,
    `Papers.arxiv_2408_16799.freeEnergyGenFunc_zero`.
  - `Papers.arxiv_2408_16799.freeEnergyGenFunc_eq_rpow`: representation of the generating function
    in terms of $\mathbb{E}_{D^\ast}[Z^\gamma]$.
  - `Papers.arxiv_2408_16799.hasDerivAt_freeEnergyGenFunc_zero`,
    `Papers.arxiv_2408_16799.deriv_freeEnergyGenFunc_zero`,
    `Papers.arxiv_2408_16799.tendsto_freeEnergyGenFunc_zero`,
    `Papers.arxiv_2408_16799.tendsto_deriv_freeEnergyGenFunc_zero`,
    `Papers.arxiv_2408_16799.hasDerivAt_freeEnergyGenFunc_zero_of_pos`: value and derivative at
    $\gamma = 0$.
  - `Papers.arxiv_2408_16799.convexOn_freeEnergyGenFunc`: convexity on any convex integrability
    domain via Hölder's inequality.
- **Legendre transform, rate function, and Eq. (A.6) discrepancy**:
  - `Papers.arxiv_2408_16799.rateLegendreDual`, `Papers.arxiv_2408_16799.rateLegendreDual_def`,
    `Papers.arxiv_2408_16799.rateLegendreDual_le`,
    `Papers.arxiv_2408_16799.rateLegendreDual_eq_of_saddle`,
    `Papers.arxiv_2408_16799.hasDerivAt_of_saddle_envelope`,
    `Papers.arxiv_2408_16799.saddlePoint_rate_eq`,
    `Papers.arxiv_2408_16799.saddlePoint_rate_eq_neg_sq_mul_deriv_div`,
    `Papers.arxiv_2408_16799.saddlePoint_legendre_of_envelope`.
  - `Papers.arxiv_2408_16799.erratum_rateFunction_legendre_ne`: explicit compiling counterexample
    to the derivative formula stated in Eq. (A.6) of Appendix A (see `README.md`,
    `## Formalization Notes`).
- **Exact replica trick identity and two-state quenched-disorder witness**:
  - `Papers.arxiv_2408_16799.tildePartition`, `Papers.arxiv_2408_16799.tildePartition_def`,
    `Papers.arxiv_2408_16799.tildePartition_zero`,
    `Papers.arxiv_2408_16799.tildePartition_natCast`,
    `Papers.arxiv_2408_16799.hasDerivAt_log_tildePartition_zero`,
    `Papers.arxiv_2408_16799.deriv_log_tildePartition_zero`,
    `Papers.arxiv_2408_16799.tendsto_deriv_log_tildePartition_zero`,
    `Papers.arxiv_2408_16799.integral_freeEnergyGenFunc_eq_div_mul_deriv_log_tildePartition`.
  - `Papers.arxiv_2408_16799.twoStateDisorderMeasure`,
    `Papers.arxiv_2408_16799.twoStateAlgoKernel`, `Papers.arxiv_2408_16799.twoStatePartition`,
    `Papers.arxiv_2408_16799.instIsProbabilityMeasureTwoStateDisorder`,
    `Papers.arxiv_2408_16799.instIsProbabilityMeasureTwoStateAlgoKernel`,
    `Papers.arxiv_2408_16799.twoStateAlgoKernel_ne`,
    `Papers.arxiv_2408_16799.twoStatePartition_pos`,
    `Papers.arxiv_2408_16799.twoState_convexOn_freeEnergyGenFunc`,
    `Papers.arxiv_2408_16799.twoState_hasDerivAt_freeEnergyGenFunc_zero`,
    `Papers.arxiv_2408_16799.twoState_hasDerivAt_log_tildePartition_zero`,
    `Papers.arxiv_2408_16799.twoState_deriv_log_tildePartition_one`.

## Source correspondence

Corresponds to Appendix A ("Generating functional approach", Eqs. (A.1)–(A.10)) and Eq. (13) of
Section 3.2 in `arXiv:2408.16799v1`:
- Eq. (A.1) (free energy density): `freeEnergyDensity`, `freeEnergyDensity_def`.
- Eq. (A.4) (generating function): `freeEnergyGenFunc`, `freeEnergyGenFunc_def`,
  `freeEnergyGenFunc_zero_measure`.
- Appendix A (convexity of $g^{(\beta)}$): `convexOn_freeEnergyGenFunc`.
- Eqs. (A.5)–(A.6) (saddle-point / Legendre duality): `rateLegendreDual`, `rateLegendreDual_def`,
  `rateLegendreDual_le`, `rateLegendreDual_eq_of_saddle`, `hasDerivAt_of_saddle_envelope`,
  `saddlePoint_rate_eq`, `saddlePoint_rate_eq_neg_sq_mul_deriv_div`,
  `saddlePoint_legendre_of_envelope`, `erratum_rateFunction_legendre_ne`.
- Appendix A ($\gamma \to 0$ value and derivative): `freeEnergyGenFunc_zero`,
  `hasDerivAt_freeEnergyGenFunc_zero`, `deriv_freeEnergyGenFunc_zero`,
  `tendsto_freeEnergyGenFunc_zero`, `tendsto_deriv_freeEnergyGenFunc_zero`,
  `hasDerivAt_freeEnergyGenFunc_zero_of_pos`.
- Eq. (A.7) (equality `(a)`): `freeEnergyGenFunc_eq_rpow`.
- Eq. (A.8) (equality `(b)`): `integral_freeEnergyGenFunc_eq_div_mul_deriv_log_tildePartition`.
- Eqs. (A.9)–(A.10) (replica formula for the generating function): `tildePartition`,
  `tildePartition_def`, `tildePartition_zero`, `tildePartition_natCast`,
  `hasDerivAt_log_tildePartition_zero`, `deriv_log_tildePartition_zero`,
  `tendsto_deriv_log_tildePartition_zero`.
- Two-state quenched-disorder witness: `twoStateDisorderMeasure`, `twoStateAlgoKernel`,
  `twoStatePartition`, `instIsProbabilityMeasureTwoStateDisorder`,
  `instIsProbabilityMeasureTwoStateAlgoKernel`, `twoStateAlgoKernel_ne`, `twoStatePartition_pos`,
  `twoState_convexOn_freeEnergyGenFunc`, `twoState_hasDerivAt_freeEnergyGenFunc_zero`,
  `twoState_hasDerivAt_log_tildePartition_zero`, `twoState_deriv_log_tildePartition_one`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2408_16799

section FreeEnergyGeneratingFunction

/-- Free energy density $f^{(\beta)} = -(N \beta)^{-1} \log Z$ of a system of dimension $N$
at inverse temperature $\beta$ and partition function $Z$. -/
noncomputable def freeEnergyDensity (N : ℕ) (β : ℝ) (Z : ℝ) : ℝ :=
  -(1 / ((N : ℝ) * β)) * Real.log Z

/-- Unfolding formula for `Papers.arxiv_2408_16799.freeEnergyDensity`. -/
theorem freeEnergyDensity_def (N : ℕ) (β : ℝ) (Z : ℝ) :
    freeEnergyDensity N β Z = -(1 / ((N : ℝ) * β)) * Real.log Z := rfl

/-- Generating function
$g^{(\beta)}(\gamma; D) = N^{-1} \log \int \exp(-N \beta \gamma f^{(\beta)}(Z(a)))\,d\mu_A(a)$
describing fluctuations of the free energy density with respect to algorithmic randomness
$\mu_A$. -/
noncomputable def freeEnergyGenFunc {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) (Z : ΩA → ℝ) (γ : ℝ) : ℝ :=
  (1 / (N : ℝ)) * Real.log (∫ a, Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a)) ∂μA)

/-- Unfolding formula for `Papers.arxiv_2408_16799.freeEnergyGenFunc`. -/
theorem freeEnergyGenFunc_def {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) (Z : ΩA → ℝ) (γ : ℝ) :
    freeEnergyGenFunc N β μA Z γ =
      (1 / (N : ℝ)) *
        Real.log (∫ a, Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a)) ∂μA) := rfl

/-- Under the zero measure, the free-energy generating function vanishes identically. -/
@[simp, grind =]
theorem freeEnergyGenFunc_zero_measure {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (Z : ΩA → ℝ) (γ : ℝ) :
    freeEnergyGenFunc N β (0 : Measure ΩA) Z γ = 0 := by
  simp [freeEnergyGenFunc_def]

/-- For a probability measure $\mu_A$, the generating function vanishes at $\gamma = 0$. -/
@[simp]
theorem freeEnergyGenFunc_zero {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) [IsProbabilityMeasure μA] (Z : ΩA → ℝ) :
    freeEnergyGenFunc N β μA Z 0 = 0 := by
  simp [freeEnergyGenFunc_def]

private lemma exp_neg_mul_freeEnergyDensity {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0)
    {z : ℝ} (hz : 0 < z) (γ : ℝ) :
    Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β z) = z ^ γ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [freeEnergyDensity_def, Real.rpow_def_of_pos hz]
  congr 1
  field_simp [hN', hβ]

/-- For $N \neq 0$, $\beta \neq 0$, and strictly positive partition function values $Z > 0$,
the free-energy generating function equals $N^{-1} \log \int Z(a)^\gamma\,d\mu_A(a)$. -/
theorem freeEnergyGenFunc_eq_rpow {ΩA : Type*} [MeasurableSpace ΩA]
    {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0) (μA : Measure ΩA)
    {Z : ΩA → ℝ} (hZ : ∀ a, 0 < Z a) (γ : ℝ) :
    freeEnergyGenFunc N β μA Z γ = (1 / (N : ℝ)) * Real.log (∫ a, (Z a) ^ γ ∂μA) := by
  rw [freeEnergyGenFunc_def]
  congr 2
  refine integral_congr_ae (ae_of_all μA fun a ↦ ?_)
  exact exp_neg_mul_freeEnergyDensity hN hβ (hZ a) γ

private lemma freeEnergyGenFunc_cgf_bridge {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) (Z : ΩA → ℝ)
    (hint : ∀ᶠ γ in 𝓝 (0 : ℝ),
      Integrable (fun a ↦ Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a))) μA) :
    let X : ΩA → ℝ := fun a ↦ -(N : ℝ) * β * freeEnergyDensity N β (Z a)
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X μA) ∧
      freeEnergyGenFunc N β μA Z = fun γ ↦ (1 / (N : ℝ)) * ProbabilityTheory.cgf X μA γ := by
  intro X
  refine ⟨?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine hint.mono fun γ hγ ↦ ?_
    simpa [ProbabilityTheory.integrableExpSet, X, mul_assoc, mul_left_comm, mul_comm] using hγ
  · ext γ
    simp [freeEnergyGenFunc_def, ProbabilityTheory.cgf, ProbabilityTheory.mgf, X,
      mul_assoc, mul_left_comm, mul_comm]

/-- For a probability measure $\mu_A$, under local exponential integrability around
$\gamma = 0$, the free-energy generating function is differentiable at $\gamma = 0$ with
derivative $-\beta \int f^{(\beta)}(Z(a))\,d\mu_A(a)$. -/
theorem hasDerivAt_freeEnergyGenFunc_zero {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) [IsProbabilityMeasure μA] (Z : ΩA → ℝ)
    (hint : ∀ᶠ γ in 𝓝 (0 : ℝ),
      Integrable (fun a ↦ Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a))) μA) :
    HasDerivAt (freeEnergyGenFunc N β μA Z)
      (-β * ∫ a, freeEnergyDensity N β (Z a) ∂μA) 0 := by
  obtain ⟨h0, hcgf_fun⟩ := freeEnergyGenFunc_cgf_bridge N β μA Z hint
  have hderiv_cgf : HasDerivAt
      (ProbabilityTheory.cgf (fun a ↦ -(N : ℝ) * β * freeEnergyDensity N β (Z a)) μA)
      (∫ a, -(N : ℝ) * β * freeEnergyDensity N β (Z a) ∂μA) 0 := by
    have hd := (ProbabilityTheory.analyticAt_cgf h0).differentiableAt.hasDerivAt
    rwa [ProbabilityTheory.deriv_cgf_zero h0, probReal_univ, div_one] at hd
  rw [hcgf_fun]
  refine (hderiv_cgf.const_mul (1 / (N : ℝ))).congr_deriv ?_
  rw [integral_const_mul (-(N : ℝ) * β) (fun a ↦ freeEnergyDensity N β (Z a))]
  by_cases hN : N = 0
  · subst hN
    simp [freeEnergyDensity_def]
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp [hN']

/-- Derivative of the free-energy generating function at $\gamma = 0$. -/
theorem deriv_freeEnergyGenFunc_zero {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) [IsProbabilityMeasure μA] (Z : ΩA → ℝ)
    (hint : ∀ᶠ γ in 𝓝 (0 : ℝ),
      Integrable (fun a ↦ Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a))) μA) :
    deriv (freeEnergyGenFunc N β μA Z) 0 = -β * ∫ a, freeEnergyDensity N β (Z a) ∂μA :=
  (hasDerivAt_freeEnergyGenFunc_zero N β μA Z hint).deriv

/-- Continuity limit $\lim_{\gamma \to 0} g^{(\beta)}(\gamma; D) = 0$ under local exponential
integrability around $\gamma = 0$. -/
theorem tendsto_freeEnergyGenFunc_zero {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) [IsProbabilityMeasure μA] (Z : ΩA → ℝ)
    (hint : ∀ᶠ γ in 𝓝 (0 : ℝ),
      Integrable (fun a ↦ Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a))) μA) :
    Tendsto (freeEnergyGenFunc N β μA Z) (𝓝 0) (𝓝 0) := by
  have hc := (hasDerivAt_freeEnergyGenFunc_zero N β μA Z hint).continuousAt
  simpa only [freeEnergyGenFunc_zero] using hc.tendsto

/-- Continuity of the derivative $\lim_{\gamma \to 0} \partial_\gamma g^{(\beta)}(\gamma; D)
= -\beta \int f^{(\beta)}(Z(a))\,d\mu_A(a)$ under local exponential integrability around $0$. -/
theorem tendsto_deriv_freeEnergyGenFunc_zero {ΩA : Type*} [MeasurableSpace ΩA]
    (N : ℕ) (β : ℝ) (μA : Measure ΩA) [IsProbabilityMeasure μA] (Z : ΩA → ℝ)
    (hint : ∀ᶠ γ in 𝓝 (0 : ℝ),
      Integrable (fun a ↦ Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a))) μA) :
    Tendsto (deriv (freeEnergyGenFunc N β μA Z)) (𝓝 0)
      (𝓝 (-β * ∫ a, freeEnergyDensity N β (Z a) ∂μA)) := by
  obtain ⟨h0, hcgf_fun⟩ := freeEnergyGenFunc_cgf_bridge N β μA Z hint
  have han : AnalyticAt ℝ (fun γ ↦ (1 / (N : ℝ)) *
      ProbabilityTheory.cgf (fun a ↦ -(N : ℝ) * β * freeEnergyDensity N β (Z a)) μA γ) 0 :=
    analyticAt_const.mul (ProbabilityTheory.analyticAt_cgf h0)
  have ht := han.deriv.continuousAt.tendsto
  rw [← hcgf_fun, deriv_freeEnergyGenFunc_zero N β μA Z hint] at ht
  exact ht

/-- For $N \neq 0$, $\beta \neq 0$, $Z > 0$, and local integrability of $Z^\gamma$ around
$\gamma = 0$, the derivative of the free-energy generating function at $\gamma = 0$ equals
$N^{-1} \int \log Z(a)\,d\mu_A(a)$. -/
theorem hasDerivAt_freeEnergyGenFunc_zero_of_pos {ΩA : Type*} [MeasurableSpace ΩA]
    {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0) (μA : Measure ΩA) [IsProbabilityMeasure μA]
    {Z : ΩA → ℝ} (hZ : ∀ a, 0 < Z a)
    (hint : ∀ᶠ γ in 𝓝 (0 : ℝ), Integrable (fun a ↦ (Z a) ^ γ) μA) :
    HasDerivAt (freeEnergyGenFunc N β μA Z) ((1 / (N : ℝ)) * ∫ a, Real.log (Z a) ∂μA) 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hint' : ∀ᶠ γ in 𝓝 (0 : ℝ),
      Integrable (fun a ↦ Real.exp (-(N : ℝ) * β * γ * freeEnergyDensity N β (Z a))) μA := by
    refine hint.mono fun γ hγ ↦ ?_
    simpa only [exp_neg_mul_freeEnergyDensity hN hβ (hZ _) γ] using hγ
  have hd := hasDerivAt_freeEnergyGenFunc_zero N β μA Z hint'
  have hval : -β * ∫ a, freeEnergyDensity N β (Z a) ∂μA =
      (1 / (N : ℝ)) * ∫ a, Real.log (Z a) ∂μA := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    ext a
    rw [freeEnergyDensity_def]
    field_simp [hN', hβ]
  rwa [hval] at hd

/-- Convexity of the free-energy generating function `freeEnergyGenFunc N β μA Z` on any convex
set `I : Set ℝ` on which `a ↦ (Z a) ^ γ` is $\mu_A$-integrable, proved via Hölder's
inequality. -/
theorem convexOn_freeEnergyGenFunc {ΩA : Type*} [MeasurableSpace ΩA]
    {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0)
    (μA : Measure ΩA) {Z : ΩA → ℝ} (hZ : ∀ a, 0 < Z a)
    {I : Set ℝ} (hI : Convex ℝ I)
    (h_int : ∀ γ ∈ I, Integrable (fun a ↦ (Z a) ^ γ) μA) :
    ConvexOn ℝ I (freeEnergyGenFunc N β μA Z) := by
  refine ⟨hI, fun γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [freeEnergyGenFunc_eq_rpow hN hβ μA hZ, freeEnergyGenFunc_eq_rpow hN hβ μA hZ,
    freeEnergyGenFunc_eq_rpow hN hβ μA hZ]
  by_cases hμ : μA = 0
  · simp [hμ]
  have hN_nonneg : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hI_comb : a * γ₁ + b * γ₂ ∈ I := hI hγ₁ hγ₂ ha hb hab
  have hint1 : Integrable (fun c ↦ (Z c) ^ γ₁) μA := h_int γ₁ hγ₁
  have hint2 : Integrable (fun c ↦ (Z c) ^ γ₂) μA := h_int γ₂ hγ₂
  have hint12 : Integrable (fun c ↦ (Z c) ^ (a * γ₁ + b * γ₂)) μA := h_int _ hI_comb
  have h_int_pos : ∀ {γ : ℝ}, Integrable (fun c ↦ (Z c) ^ γ) μA →
      0 < ∫ c, (Z c) ^ γ ∂μA := fun {γ} hγ_int ↦ by
    rw [integral_pos_iff_support_of_nonneg (fun c ↦ (Real.rpow_pos_of_pos (hZ c) γ).le) hγ_int]
    have hsupp : Function.support (fun c ↦ (Z c) ^ γ) = Set.univ := by
      ext c
      simp [(Real.rpow_pos_of_pos (hZ c) γ).ne']
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr hμ
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have h_log_le : Real.log (∫ c, (Z c) ^ (a * γ₁ + b * γ₂) ∂μA) ≤
      a * Real.log (∫ c, (Z c) ^ γ₁ ∂μA) + b * Real.log (∫ c, (Z c) ^ γ₂ ∂μA) := by
    let p : ℝ := 1 / a
    let q : ℝ := 1 / b
    have hpq : p.HolderConjugate q := Real.holderConjugate_one_div ha_pos hb_pos hab
    have hp_pos : 0 < p := hpq.pos
    have hq_pos : 0 < q := hpq.symm.pos
    let f : ΩA → ℝ := fun c ↦ (Z c) ^ (a * γ₁)
    let g : ΩA → ℝ := fun c ↦ (Z c) ^ (b * γ₂)
    have hf_meas : AEStronglyMeasurable f μA := by
      have h_eq : f = fun c ↦ ((Z c) ^ γ₁) ^ a := by
        ext c
        rw [← Real.rpow_mul (hZ c).le, mul_comm γ₁ a]
      rw [h_eq]
      exact (Real.continuous_rpow_const ha_pos.le).comp_aestronglyMeasurable
        hint1.aestronglyMeasurable
    have hg_meas : AEStronglyMeasurable g μA := by
      have h_eq : g = fun c ↦ ((Z c) ^ γ₂) ^ b := by
        ext c
        rw [← Real.rpow_mul (hZ c).le, mul_comm γ₂ b]
      rw [h_eq]
      exact (Real.continuous_rpow_const hb_pos.le).comp_aestronglyMeasurable
        hint2.aestronglyMeasurable
    have ha_inv : a * γ₁ * (1 / a) = γ₁ := by field_simp [ha_pos.ne']
    have hb_inv : b * γ₂ * (1 / b) = γ₂ := by field_simp [hb_pos.ne']
    have hf_pow : (fun c ↦ f c ^ p) = fun c ↦ (Z c) ^ γ₁ := by
      ext c
      rw [← Real.rpow_mul (hZ c).le]
      dsimp only [p]
      rw [ha_inv]
    have hg_pow : (fun c ↦ g c ^ q) = fun c ↦ (Z c) ^ γ₂ := by
      ext c
      rw [← Real.rpow_mul (hZ c).le]
      dsimp only [q]
      rw [hb_inv]
    have hf_lp : MemLp f (ENNReal.ofReal p) μA := by
      rw [← integrable_norm_rpow_iff hf_meas (by simp [hp_pos]) (by simp)]
      have h_eq : (fun c ↦ ‖f c‖ ^ (ENNReal.ofReal p).toReal) = fun c ↦ f c ^ p := by
        ext c
        rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg (hZ c).le _)]
      rwa [h_eq, hf_pow]
    have hg_lp : MemLp g (ENNReal.ofReal q) μA := by
      rw [← integrable_norm_rpow_iff hg_meas (by simp [hq_pos]) (by simp)]
      have h_eq : (fun c ↦ ‖g c‖ ^ (ENNReal.ofReal q).toReal) = fun c ↦ g c ^ q := by
        ext c
        rw [ENNReal.toReal_ofReal hq_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg (hZ c).le _)]
      rwa [h_eq, hg_pow]
    have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all μA fun c ↦ Real.rpow_nonneg (hZ c).le _)
      (ae_of_all μA fun c ↦ Real.rpow_nonneg (hZ c).le _) hf_lp hg_lp
    have h_lhs : (∫ c, f c * g c ∂μA) = ∫ c, (Z c) ^ (a * γ₁ + b * γ₂) ∂μA := by
      refine integral_congr_ae (ae_of_all μA fun c ↦ ?_)
      exact (Real.rpow_add (hZ c) (a * γ₁) (b * γ₂)).symm
    have h_rf : (∫ c, f c ^ p ∂μA) ^ (1 / p) = (∫ c, (Z c) ^ γ₁ ∂μA) ^ a := by
      rw [hf_pow]
      simp [p]
    have h_rg : (∫ c, g c ^ q ∂μA) ^ (1 / q) = (∫ c, (Z c) ^ γ₂ ∂μA) ^ b := by
      rw [hg_pow]
      simp [q]
    rw [h_lhs, h_rf, h_rg] at h_holder
    have hpos1 : 0 < ∫ c, (Z c) ^ γ₁ ∂μA := h_int_pos hint1
    have hpos2 : 0 < ∫ c, (Z c) ^ γ₂ ∂μA := h_int_pos hint2
    have hpos12 : 0 < ∫ c, (Z c) ^ (a * γ₁ + b * γ₂) ∂μA := h_int_pos hint12
    calc
      Real.log (∫ c, (Z c) ^ (a * γ₁ + b * γ₂) ∂μA)
          ≤ Real.log ((∫ c, (Z c) ^ γ₁ ∂μA) ^ a * (∫ c, (Z c) ^ γ₂ ∂μA) ^ b) :=
            Real.log_le_log hpos12 h_holder
      _ = Real.log ((∫ c, (Z c) ^ γ₁ ∂μA) ^ a) + Real.log ((∫ c, (Z c) ^ γ₂ ∂μA) ^ b) :=
            Real.log_mul (Real.rpow_pos_of_pos hpos1 a).ne' (Real.rpow_pos_of_pos hpos2 b).ne'
      _ = a * Real.log (∫ c, (Z c) ^ γ₁ ∂μA) + b * Real.log (∫ c, (Z c) ^ γ₂ ∂μA) := by
            rw [Real.log_rpow hpos1, Real.log_rpow hpos2]
  calc
    (1 / (N : ℝ)) * Real.log (∫ c, (Z c) ^ (a * γ₁ + b * γ₂) ∂μA)
        ≤ (1 / (N : ℝ)) *
            (a * Real.log (∫ c, (Z c) ^ γ₁ ∂μA) + b * Real.log (∫ c, (Z c) ^ γ₂ ∂μA)) :=
          mul_le_mul_of_nonneg_left h_log_le hN_nonneg
    _ = a * ((1 / (N : ℝ)) * Real.log (∫ c, (Z c) ^ γ₁ ∂μA)) +
          b * ((1 / (N : ℝ)) * Real.log (∫ c, (Z c) ^ γ₂ ∂μA)) := by ring

end FreeEnergyGeneratingFunction

section LegendreAndRateFunction

/-- Legendre dual recovering the large-deviation rate function
$s^{(\beta)}(f; D) = \inf_{\gamma \in \mathbb{R}} (g(\gamma) + \beta \gamma f)$
from a generating function $g$. -/
noncomputable def rateLegendreDual (β : ℝ) (g : ℝ → ℝ) (f : ℝ) : ℝ :=
  sInf { y | ∃ γ : ℝ, y = g γ + β * γ * f }

/-- Unfolding formula for `Papers.arxiv_2408_16799.rateLegendreDual`. -/
theorem rateLegendreDual_def (β : ℝ) (g : ℝ → ℝ) (f : ℝ) :
    rateLegendreDual β g f = sInf { y | ∃ γ : ℝ, y = g γ + β * γ * f } := rfl

/-- Upper bound on `rateLegendreDual β g f` by evaluating at any tilt $\gamma \in \mathbb{R}$
when the Legendre-dual set is bounded below. -/
theorem rateLegendreDual_le {β : ℝ} {g : ℝ → ℝ} {f : ℝ}
    (hbdd : BddBelow { y | ∃ γ : ℝ, y = g γ + β * γ * f }) (γ : ℝ) :
    rateLegendreDual β g f ≤ g γ + β * γ * f :=
  csInf_le hbdd ⟨γ, rfl⟩

/-- Exact Legendre-transform attainment at a saddle point $(f, \gamma)$: if
$s(f) - \beta \gamma' f \le g(\gamma')$ for all $\gamma'$ with equality at $\gamma$, then
`rateLegendreDual β g f = s f`. -/
theorem rateLegendreDual_eq_of_saddle {β : ℝ} {g s : ℝ → ℝ} {γ f : ℝ}
    (h_le : ∀ γ' : ℝ, s f - β * γ' * f ≤ g γ')
    (h_eq : g γ = s f - β * γ * f) :
    rateLegendreDual β g f = s f := by
  rw [rateLegendreDual_def]
  refine IsLeast.csInf_eq ⟨⟨γ, by rw [h_eq]; ring⟩, ?_⟩
  rintro _ ⟨γ', rfl⟩
  linarith [h_le γ']

/-- Envelope derivative identity at a saddle point: if $s(f) - \beta \gamma' f \le g(\gamma')$ for
all $\gamma'$ with equality at $\gamma$, and $g$ is differentiable at $\gamma$, then
`HasDerivAt g (-β * f) γ`. -/
theorem hasDerivAt_of_saddle_envelope {β : ℝ} {g s : ℝ → ℝ} {γ f : ℝ}
    (h_le : ∀ γ' : ℝ, s f - β * γ' * f ≤ g γ')
    (h_eq : g γ = s f - β * γ * f)
    (hg_diff : DifferentiableAt ℝ g γ) :
    HasDerivAt g (-β * f) γ := by
  let φ : ℝ → ℝ := fun γ' ↦ g γ' - (s f - β * γ' * f)
  have hmin : IsLocalMin φ γ := Filter.Eventually.of_forall fun γ' ↦ by
    dsimp only [φ]
    rw [h_eq, sub_self]
    exact sub_nonneg.mpr (h_le γ')
  have hφ_deriv : HasDerivAt φ (deriv g γ + β * f) γ := by
    have hmul : HasDerivAt (fun γ' ↦ β * γ' * f) (β * 1 * f) γ :=
      ((hasDerivAt_id γ).const_mul β).mul_const f
    have hlin : HasDerivAt (fun γ' ↦ s f - β * γ' * f) (-(β * 1 * f)) γ :=
      hmul.const_sub (s f)
    simpa only [sub_neg_eq_add, mul_one] using hg_diff.hasDerivAt.fun_sub hlin
  have hzero : deriv g γ + β * f = 0 := hmin.hasDerivAt_eq_zero hφ_deriv
  have hd : deriv g γ = -β * f := by linarith
  exact hd ▸ hg_diff.hasDerivAt

/-- Exact saddle-point rate identity: if $g(\gamma) = s(f) - \beta \gamma f$ and
`HasDerivAt g (-β * f) γ`, then $s(f) = g(\gamma) - \gamma g'(\gamma)$. -/
theorem saddlePoint_rate_eq {β : ℝ} {g s : ℝ → ℝ} {γ f : ℝ}
    (h_eq : g γ = s f - β * γ * f)
    (h_deriv : HasDerivAt g (-β * f) γ) :
    s f = g γ - γ * deriv g γ := by
  rw [h_deriv.deriv, h_eq]
  ring

/-- Quotient-derivative form of the exact saddle-point rate identity: for $\gamma \neq 0$,
$s(f) = -\gamma^2 \frac{d}{dt}\bigl(g(t) / t\bigr)\big|_{t = \gamma}$. -/
theorem saddlePoint_rate_eq_neg_sq_mul_deriv_div {β : ℝ} {g s : ℝ → ℝ} {γ f : ℝ}
    (hγ : γ ≠ 0) (h_eq : g γ = s f - β * γ * f) (h_deriv : HasDerivAt g (-β * f) γ) :
    s f = -γ ^ 2 * deriv (fun t ↦ g t / t) γ := by
  have hq : HasDerivAt (fun t ↦ g t / t) (((-β * f) * γ - g γ * 1) / γ ^ 2) γ :=
    h_deriv.div (hasDerivAt_id γ) hγ
  rw [hq.deriv, h_eq]
  field_simp [hγ]
  ring

/-- Complete saddle-point Legendre-duality synthesis from the global supremum envelope
$s(u) - \beta \gamma' u \le g(\gamma')$ attained at $(f, \gamma)$: deduces global maximality of
$f$, Legendre-dual attainment, `HasDerivAt g (-β * f) γ`, and both derivative identities. -/
theorem saddlePoint_legendre_of_envelope {β : ℝ} {g s : ℝ → ℝ} {γ f : ℝ}
    (h_upper : ∀ γ' u : ℝ, s u - β * γ' * u ≤ g γ')
    (h_eq : g γ = s f - β * γ * f)
    (hg_diff : DifferentiableAt ℝ g γ) :
    IsMaxOn (fun u ↦ s u - β * γ * u) Set.univ f ∧
      rateLegendreDual β g f = s f ∧
      HasDerivAt g (-β * f) γ ∧
      s f = g γ - γ * deriv g γ ∧
      (γ ≠ 0 → s f = -γ ^ 2 * deriv (fun t ↦ g t / t) γ) := by
  have hmax : IsMaxOn (fun u ↦ s u - β * γ * u) Set.univ f := fun u _ ↦
    (h_upper γ u).trans_eq h_eq
  have h_le : ∀ γ' : ℝ, s f - β * γ' * f ≤ g γ' := fun γ' ↦ h_upper γ' f
  have hderiv := hasDerivAt_of_saddle_envelope h_le h_eq hg_diff
  refine ⟨hmax, rateLegendreDual_eq_of_saddle h_le h_eq, hderiv,
    saddlePoint_rate_eq h_eq hderiv,
    fun hγ ↦ saddlePoint_rate_eq_neg_sq_mul_deriv_div hγ h_eq hderiv⟩

/-- Compiling counterexample refuting the derivative formula
$s(f) = -(\gamma^2 / \beta)\,\partial_\gamma g(\gamma)$ stated in Eq. (A.6) of Appendix A:
for $s(f) = -f^2 / 2$, $\beta = 1$, and $g(\gamma) = \max_u (s(u) - \gamma u) = \gamma^2 / 2$
(globally convex and differentiable), at $\gamma = 1, f = -1$ the exact rate value is
$s(-1) = -1/2$ (matching both $g(\gamma) - \gamma g'(\gamma)$ and
$-\gamma^2 (g(\gamma)/\gamma)'$), whereas $-(\gamma^2 / \beta)\,g'(\gamma) = -1 \neq -1/2$. -/
theorem erratum_rateFunction_legendre_ne :
    let s : ℝ → ℝ := fun f ↦ -(1 / 2) * f ^ 2
    let g : ℝ → ℝ := fun γ ↦ (1 / 2) * γ ^ 2
    let β : ℝ := 1
    let γ : ℝ := 1
    let f : ℝ := -1
    0 < β ∧
    ConvexOn ℝ Set.univ g ∧
    (∀ γ' : ℝ, IsMaxOn (fun u ↦ s u - β * γ' * u) Set.univ (-γ')) ∧
    (∀ γ' : ℝ, g γ' = s (-γ') - β * γ' * (-γ')) ∧
    HasDerivAt g (-β * f) γ ∧
    rateLegendreDual β g f = s f ∧
    s f = g γ - γ * deriv g γ ∧
    s f = -γ ^ 2 * deriv (fun t ↦ g t / t) γ ∧
    s f = -(1 / 2 : ℝ) ∧
    -(γ ^ 2 / β) * deriv g γ = -1 ∧
    s f ≠ -(γ ^ 2 / β) * deriv g γ := by
  intro s g β γ f
  have hconv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, g]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have h_upper : ∀ γ' u : ℝ, s u - β * γ' * u ≤ g γ' := fun γ' u ↦ by
    dsimp only [s, g, β]
    nlinarith [sq_nonneg (u + γ')]
  have h_max_eq : ∀ γ' : ℝ, g γ' = s (-γ') - β * γ' * (-γ') := fun γ' ↦ by
    dsimp only [s, g, β]
    ring
  have hmax : ∀ γ' : ℝ, IsMaxOn (fun u ↦ s u - β * γ' * u) Set.univ (-γ') := fun γ' u _ ↦
    (h_upper γ' u).trans_eq (h_max_eq γ')
  have hg_deriv : ∀ t : ℝ, HasDerivAt g t t := fun t ↦ by
    have h := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    convert h using 1
    ring
  have hg_at : HasDerivAt g (-β * f) γ := by
    simpa [β, γ, f] using hg_deriv 1
  have h_eq_at : g γ = s f - β * γ * f := by
    dsimp only [g, s, β, γ, f]
    ring
  have h_synth := saddlePoint_legendre_of_envelope h_upper h_eq_at hg_at.differentiableAt
  have h_wrong : -(γ ^ 2 / β) * deriv g γ = -1 := by
    rw [hg_at.deriv]
    norm_num [β, γ, f]
  have h_sf : s f = -(1 / 2 : ℝ) := by
    dsimp only [s, f]
    norm_num
  refine ⟨by norm_num [β], hconv, hmax, h_max_eq, hg_at, h_synth.2.1, h_synth.2.2.2.1,
    h_synth.2.2.2.2 (by norm_num [γ]), h_sf, h_wrong, ?_⟩
  linarith

end LegendreAndRateFunction

section ReplicaGeneratingFunction

/-- Replicated partition function
$\tilde{\mathfrak{Z}}_{(n_1 \gamma)}^{(\beta)}
= \mathbb{E}_D[(\mathbb{E}_{D^\ast}[Z(D, D^\ast)^\gamma])^{n_1}]$
for real outer replica parameter $n_1$ and inner exponent $\gamma$, over dataset measure $\mu_D$
and algorithmic randomness kernel $\kappa(d)$. -/
noncomputable def tildePartition {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (n₁ γ : ℝ) : ℝ :=
  ∫ d, (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁ ∂μD

/-- Unfolding formula for `Papers.arxiv_2408_16799.tildePartition`. -/
theorem tildePartition_def {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (n₁ γ : ℝ) :
    tildePartition μD κ Z n₁ γ = ∫ d, (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁ ∂μD := rfl

/-- For a probability measure $\mu_D$, evaluating `tildePartition` at $n_1 = 0$ yields $1$. -/
@[simp]
theorem tildePartition_zero {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) [IsProbabilityMeasure μD]
    (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (γ : ℝ) :
    tildePartition μD κ Z 0 γ = 1 := by
  simp [tildePartition_def]

/-- At natural-number parameters $n_1, n_2 : \mathbb{N}$, `tildePartition` reduces to the
nested-moment replicated partition function
$\int (\int Z(d, a)^{n_2}\,d\kappa(d)(a))^{n_1}\,d\mu_D(d)$. -/
theorem tildePartition_natCast {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (n₁ n₂ : ℕ) :
    tildePartition μD κ Z n₁ n₂ = ∫ d, (∫ a, (Z d a) ^ n₂ ∂(κ d)) ^ n₁ ∂μD := by
  simp [tildePartition_def, Real.rpow_natCast]

private lemma log_tildePartition_cgf_bridge
    {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (γ : ℝ)
    (hpos : ∀ d, 0 < ∫ a, (Z d a) ^ γ ∂(κ d))
    (hint : ∀ᶠ n₁ in 𝓝 (0 : ℝ),
      Integrable (fun d ↦ (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁) μD) :
    let Y : ΩD → ℝ := fun d ↦ Real.log (∫ a, (Z d a) ^ γ ∂(κ d))
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μD) ∧
      (fun n₁ ↦ Real.log (tildePartition μD κ Z n₁ γ)) = ProbabilityTheory.cgf Y μD := by
  intro Y
  have hrpow : ∀ n₁ d, (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁ = Real.exp (n₁ * Y d) := fun n₁ d ↦ by
    rw [Real.rpow_def_of_pos (hpos d), mul_comm]
  refine ⟨?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine hint.mono fun n₁ hn₁ ↦ ?_
    simpa only [ProbabilityTheory.integrableExpSet, ← hrpow n₁] using hn₁
  · ext n₁
    simp_rw [tildePartition_def, ProbabilityTheory.cgf, ProbabilityTheory.mgf, hrpow n₁]

/-- Exact replica-trick derivative identity at $n_1 = 0$: for a probability measure $\mu_D$, under
strict positivity $0 < \int Z(d, a)^\gamma\,d\kappa(d)(a)$ and local integrability of
$d \mapsto (\int Z(d, a)^\gamma\,d\kappa(d)(a))^{n_1}$ in a neighborhood of $n_1 = 0$, the
function $n_1 \mapsto \log \tilde{\mathfrak{Z}}_{(n_1 \gamma)}^{(\beta)}$ is differentiable at
$n_1 = 0$ with derivative $\int \log \int Z(d, a)^\gamma\,d\kappa(d)(a)\,d\mu_D(d)$. -/
theorem hasDerivAt_log_tildePartition_zero
    {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) [IsProbabilityMeasure μD]
    (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (γ : ℝ)
    (hpos : ∀ d, 0 < ∫ a, (Z d a) ^ γ ∂(κ d))
    (hint : ∀ᶠ n₁ in 𝓝 (0 : ℝ),
      Integrable (fun d ↦ (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁) μD) :
    HasDerivAt (fun n₁ ↦ Real.log (tildePartition μD κ Z n₁ γ))
      (∫ d, Real.log (∫ a, (Z d a) ^ γ ∂(κ d)) ∂μD) 0 := by
  obtain ⟨h0, h_eq⟩ := log_tildePartition_cgf_bridge μD κ Z γ hpos hint
  have hd := (ProbabilityTheory.analyticAt_cgf h0).differentiableAt.hasDerivAt
  rw [ProbabilityTheory.deriv_cgf_zero h0, probReal_univ, div_one] at hd
  rwa [← h_eq] at hd

/-- Derivative evaluation at $n_1 = 0$ for the replica-trick formula. -/
theorem deriv_log_tildePartition_zero
    {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) [IsProbabilityMeasure μD]
    (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (γ : ℝ)
    (hpos : ∀ d, 0 < ∫ a, (Z d a) ^ γ ∂(κ d))
    (hint : ∀ᶠ n₁ in 𝓝 (0 : ℝ),
      Integrable (fun d ↦ (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁) μD) :
    deriv (fun n₁ ↦ Real.log (tildePartition μD κ Z n₁ γ)) 0 =
      ∫ d, Real.log (∫ a, (Z d a) ^ γ ∂(κ d)) ∂μD :=
  (hasDerivAt_log_tildePartition_zero μD κ Z γ hpos hint).deriv

/-- Replica limit
$\lim_{n_1 \to 0} \partial_{n_1} \log \tilde{\mathfrak{Z}}_{(n_1 \gamma)}^{(\beta)}
= \mathbb{E}_D[\log \mathbb{E}_{D^\ast}[Z(D, D^\ast)^\gamma]]$ via analyticity of the log
partition function around $n_1 = 0$. -/
theorem tendsto_deriv_log_tildePartition_zero
    {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    (μD : Measure ΩD) [IsProbabilityMeasure μD]
    (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (γ : ℝ)
    (hpos : ∀ d, 0 < ∫ a, (Z d a) ^ γ ∂(κ d))
    (hint : ∀ᶠ n₁ in 𝓝 (0 : ℝ),
      Integrable (fun d ↦ (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁) μD) :
    Tendsto (deriv (fun n₁ ↦ Real.log (tildePartition μD κ Z n₁ γ))) (𝓝 0)
      (𝓝 (∫ d, Real.log (∫ a, (Z d a) ^ γ ∂(κ d)) ∂μD)) := by
  obtain ⟨h0, h_eq⟩ := log_tildePartition_cgf_bridge μD κ Z γ hpos hint
  have ht := (ProbabilityTheory.analyticAt_cgf h0).deriv.continuousAt.tendsto
  rw [← h_eq, deriv_log_tildePartition_zero μD κ Z γ hpos hint] at ht
  exact ht

/-- Self-averaged generating function expressed via the $n_1 = 0$ replica derivative:
$\int g^{(\beta)}(\gamma; d)\,d\mu_D(d) =
N^{-1} \partial_{n_1} \log \tilde{\mathfrak{Z}}_{(n_1 \gamma)}^{(\beta)}|_{n_1 = 0}$. -/
theorem integral_freeEnergyGenFunc_eq_div_mul_deriv_log_tildePartition
    {ΩD ΩA : Type*} [MeasurableSpace ΩD] [MeasurableSpace ΩA]
    {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : β ≠ 0)
    (μD : Measure ΩD) [IsProbabilityMeasure μD]
    (κ : ΩD → Measure ΩA) (Z : ΩD → ΩA → ℝ) (γ : ℝ)
    (hZ : ∀ d a, 0 < Z d a)
    (hpos : ∀ d, 0 < ∫ a, (Z d a) ^ γ ∂(κ d))
    (hint : ∀ᶠ n₁ in 𝓝 (0 : ℝ),
      Integrable (fun d ↦ (∫ a, (Z d a) ^ γ ∂(κ d)) ^ n₁) μD) :
    ∫ d, freeEnergyGenFunc N β (κ d) (Z d) γ ∂μD =
      (1 / (N : ℝ)) * deriv (fun n₁ ↦ Real.log (tildePartition μD κ Z n₁ γ)) 0 := by
  have h_eq : (fun d ↦ freeEnergyGenFunc N β (κ d) (Z d) γ) =
      fun d ↦ (1 / (N : ℝ)) * Real.log (∫ a, (Z d a) ^ γ ∂(κ d)) := by
    ext d
    exact freeEnergyGenFunc_eq_rpow hN hβ (κ d) (hZ d) γ
  rw [h_eq, integral_const_mul, deriv_log_tildePartition_zero μD κ Z γ hpos hint]

end ReplicaGeneratingFunction

section TwoStateWitness

/-- Uniform two-state quenched data measure on `Bool`. -/
noncomputable def twoStateDisorderMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- Quenched algorithmic randomness kernel on `Bool` depending nontrivially on
$d \in \mathrm{Bool}$. -/
noncomputable def twoStateAlgoKernel (d : Bool) : Measure Bool :=
  if d then (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true
  else (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- Strictly positive partition function $Z(d, a)$ on the two-state quenched-disorder space. -/
def twoStatePartition (d a : Bool) : ℝ :=
  match d, a with
  | false, false => 1
  | false, true => 2
  | true, false => 2
  | true, true => 4

/-- `twoStateDisorderMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureTwoStateDisorder :
    IsProbabilityMeasure twoStateDisorderMeasure := by
  refine ⟨?_⟩
  simp only [twoStateDisorderMeasure, smul_apply, smul_eq_mul, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
  rw [show (1 + 1 : ℝ≥0∞) = 2 by norm_num, one_div]
  exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)

/-- For each quenched dataset state $d$, `twoStateAlgoKernel d` is a probability measure on
`Bool`. -/
instance instIsProbabilityMeasureTwoStateAlgoKernel (d : Bool) :
    IsProbabilityMeasure (twoStateAlgoKernel d) := by
  refine ⟨?_⟩
  cases d <;>
    simp only [twoStateAlgoKernel, Bool.false_eq_true, ↓reduceIte, smul_apply,
      smul_eq_mul, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply]
  · rw [show (1 + 1 : ℝ≥0∞) = 2 by norm_num, one_div]
    exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)
  · simp only [mul_one, ← ENNReal.add_div]
    rw [show (1 + 3 : ℝ≥0∞) = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]

/-- The two-state algorithmic randomness kernel depends genuinely on the quenched state $d$. -/
theorem twoStateAlgoKernel_ne : twoStateAlgoKernel false ≠ twoStateAlgoKernel true := by
  intro h
  have h0 : (twoStateAlgoKernel false) {false} = (twoStateAlgoKernel true) {false} := by rw [h]
  simp only [twoStateAlgoKernel, Bool.false_eq_true, ↓reduceIte, smul_apply, smul_eq_mul,
    add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_singleton, Pi.one_apply] at h0
  norm_num at h0

/-- Positivity of `twoStatePartition` for all states $(d, a)$. -/
theorem twoStatePartition_pos (d a : Bool) : 0 < twoStatePartition d a := by
  cases d <;> cases a <;> norm_num [twoStatePartition]

private lemma integral_twoStateDisorder (f : Bool → ℝ) :
    ∫ d, f d ∂twoStateDisorderMeasure = (f false + f true) / 2 := by
  have hf_f : Integrable f (Measure.dirac false) := Integrable.of_finite
  have hf_t : Integrable f (Measure.dirac true) := Integrable.of_finite
  rw [twoStateDisorderMeasure, integral_smul_measure, integral_add_measure hf_f hf_t,
    integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

private lemma integral_twoStateAlgoKernel (d : Bool) (f : Bool → ℝ) :
    ∫ a, f a ∂(twoStateAlgoKernel d) =
      if d then (f false + 3 * f true) / 4 else (f false + f true) / 2 := by
  cases d
  · have hf_f : Integrable f (Measure.dirac false) := Integrable.of_finite
    have hf_t : Integrable f (Measure.dirac true) := Integrable.of_finite
    simp only [twoStateAlgoKernel, Bool.false_eq_true, ↓reduceIte]
    rw [integral_smul_measure, integral_add_measure hf_f hf_t, integral_dirac, integral_dirac,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  · have : IsFiniteMeasure ((1 / 4 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have : IsFiniteMeasure ((3 / 4 : ℝ≥0∞) • Measure.dirac true) :=
      ⟨by simp [ENNReal.div_lt_top]⟩
    have hf_f : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    have hf_t : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    simp only [twoStateAlgoKernel, ↓reduceIte]
    rw [integral_add_measure hf_f hf_t, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    norm_num [ENNReal.toReal_div]
    ring

private lemma twoState_inner_integral_pos (d : Bool) (γ : ℝ) :
    0 < ∫ a, (twoStatePartition d a) ^ γ ∂(twoStateAlgoKernel d) := by
  rw [integral_twoStateAlgoKernel]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := Real.rpow_pos_of_pos (twoStatePartition_pos false false) γ
    have h2 := Real.rpow_pos_of_pos (twoStatePartition_pos false true) γ
    linarith
  · simp only [↓reduceIte]
    have h1 := Real.rpow_pos_of_pos (twoStatePartition_pos true false) γ
    have h2 := Real.rpow_pos_of_pos (twoStatePartition_pos true true) γ
    linarith

/-- Non-vacuity verification of `convexOn_freeEnergyGenFunc` on the two-state quenched-disorder
model (at $N = 2, \beta = 1$) for every disorder state $d \in \mathrm{Bool}$. -/
theorem twoState_convexOn_freeEnergyGenFunc (d : Bool) :
    ConvexOn ℝ Set.univ (freeEnergyGenFunc 2 1 (twoStateAlgoKernel d) (twoStatePartition d)) :=
  convexOn_freeEnergyGenFunc (by decide) one_ne_zero (twoStateAlgoKernel d)
    (twoStatePartition_pos d) convex_univ fun _ _ ↦ Integrable.of_finite

/-- Non-vacuity verification of `hasDerivAt_freeEnergyGenFunc_zero` on the two-state
quenched-disorder model (at $N = 2, \beta = 1$) for every disorder state $d \in \mathrm{Bool}$. -/
theorem twoState_hasDerivAt_freeEnergyGenFunc_zero (d : Bool) :
    HasDerivAt (freeEnergyGenFunc 2 1 (twoStateAlgoKernel d) (twoStatePartition d))
      (-1 * ∫ a, freeEnergyDensity 2 1 (twoStatePartition d a) ∂(twoStateAlgoKernel d)) 0 :=
  hasDerivAt_freeEnergyGenFunc_zero 2 1 (twoStateAlgoKernel d) (twoStatePartition d)
    (Eventually.of_forall fun _ ↦ Integrable.of_finite)

/-- Non-vacuity verification of `hasDerivAt_log_tildePartition_zero` on the two-state
quenched-disorder model for every $\gamma \in \mathbb{R}$. -/
theorem twoState_hasDerivAt_log_tildePartition_zero (γ : ℝ) :
    HasDerivAt
      (fun n₁ ↦ Real.log (tildePartition twoStateDisorderMeasure twoStateAlgoKernel
        twoStatePartition n₁ γ))
      (∫ d, Real.log (∫ a, (twoStatePartition d a) ^ γ ∂(twoStateAlgoKernel d))
        ∂twoStateDisorderMeasure) 0 :=
  hasDerivAt_log_tildePartition_zero twoStateDisorderMeasure twoStateAlgoKernel twoStatePartition γ
    (fun d ↦ twoState_inner_integral_pos d γ)
    (Eventually.of_forall fun _ ↦ Integrable.of_finite)

/-- Exact closed-form evaluation of the two-state replica derivative at $\gamma = 1$:
$\partial_{n_1} \log \tilde{\mathfrak{Z}}_{(n_1 \cdot 1)}^{(\beta)}|_{n_1 = 0}
= \frac{1}{2}(\log(3/2) + \log(7/2))$. -/
theorem twoState_deriv_log_tildePartition_one :
    deriv (fun n₁ ↦ Real.log (tildePartition twoStateDisorderMeasure twoStateAlgoKernel
      twoStatePartition n₁ 1)) 0 = (Real.log (3 / 2) + Real.log (7 / 2)) / 2 := by
  rw [(twoState_hasDerivAt_log_tildePartition_zero 1).deriv, integral_twoStateDisorder]
  simp only [integral_twoStateAlgoKernel, Bool.false_eq_true, ↓reduceIte, Real.rpow_one,
    twoStatePartition]
  norm_num

end TwoStateWitness

end Papers.arxiv_2408_16799
