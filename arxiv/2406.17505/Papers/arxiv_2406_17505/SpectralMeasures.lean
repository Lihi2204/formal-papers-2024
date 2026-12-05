module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Combinatorics.Graph.Serre.Aut

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UrysohnsLemma
import Papers.arxiv_2406_17505.StieltjesTransforms
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Probability.Distributions.Semicircle.PDF
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Spectral Measures of Regular Graphs and Regular Trees

This module formalizes Section 2.2 and Section 2.3 (Lemma 2.8) of Gong, Li, and Liu
(*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
regular graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:

- `spectralMeasureAt`: general Hilbert-space spectral measures $\mu_A^\phi$ via the continuous
  functional calculus and Riesz–Markov–Kakutani, with support, mass, moments, and uniqueness.
- `vertexSpectralMeasure`: normalized vertex spectral measure $\mu_G^v$
  (`Definition \ref{def:spectralmeasureatvertex}`), Serre–Chebyshev moments, and automorphism
  invariance (`vertexSpectralMeasure_map_aut`).
- `graphSpectralMeasure_eq_average_vertexSpectralMeasure` (`Definition \ref{spectralmeasure}`) and
  `vertexSpectralMeasure_of_isTree_eq_kestenMcKay` (`Definition \ref{kestenmckay}`).
- `tendsto_kestenMcKayProbMeasure_atTop`: weak convergence $\mu_q \to \mu_\infty$
  (`main.tex:268-271`).
- `integral_serreChebyshev_mul_kestenMcKayMeasureENat` and
  `dense_span_serreChebyshev_kestenMcKayENatLp`: orthogonality and $L^2(\mathbb{R}, \mu_q)$
  completeness across all $q \in \mathbb{N}^+ \cup \{\infty\}$, including $\mu_\infty$
  (`Lemma \ref{lemma:orthogonal}`).
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Polynomial Set TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal
open scoped InnerProductSpace Real

/-! ### 1. General Hilbert-Space Spectral Measure (Section 2.2) -/

/-- Positive linear functional $f \mapsto \mathrm{Re}\langle \phi, f(A)\phi \rangle$ on
$C_c(\mathbb{R}, \mathbb{R})$ for a self-adjoint operator $A$ and vector $\phi$. -/
noncomputable def spectralMeasureFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (_hA : IsSelfAdjoint A) (φ : H) :
    C_c(ℝ, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (⟪φ, cfc (f : ℝ → ℝ) A φ⟫_ℂ).re
  map_add' f g := by
    have hadd : cfc ((f + g : C_c(ℝ, ℝ)) : ℝ → ℝ) A =
        cfc (f : ℝ → ℝ) A + cfc (g : ℝ → ℝ) A := by
      simpa using cfc_add (a := A) (f : ℝ → ℝ) (g : ℝ → ℝ)
        f.continuous.continuousOn g.continuous.continuousOn
    rw [hadd, add_apply, inner_add_right, Complex.add_re]
  map_smul' c f := by
    have hsmul : cfc ((c • f : C_c(ℝ, ℝ)) : ℝ → ℝ) A = c • cfc (f : ℝ → ℝ) A := by
      simpa using cfc_const_mul c (f : ℝ → ℝ) A f.continuous.continuousOn
    rw [hsmul, smul_apply, RingHom.id_apply, smul_eq_mul]
    change (⟪φ, (c : ℂ) • cfc (f : ℝ → ℝ) A φ⟫_ℂ).re = c * (⟪φ, cfc (f : ℝ → ℝ) A φ⟫_ℂ).re
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  monotone' f g hfg := by
    have hsub : cfc (g : ℝ → ℝ) A - cfc (f : ℝ → ℝ) A =
        cfc (fun x : ℝ ↦ (g : ℝ → ℝ) x - (f : ℝ → ℝ) x) A :=
      (cfc_sub (f := (g : ℝ → ℝ)) (g := (f : ℝ → ℝ)) (a := A)
        g.continuous.continuousOn f.continuous.continuousOn).symm
    rw [← sub_nonneg, ← Complex.sub_re, ← inner_sub_right, ← sub_apply, hsub]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (cfc_nonneg (a := A) fun x _ ↦ sub_nonneg.mpr (hfg x))).re_inner_nonneg_right φ

/-- Evaluation of `spectralMeasureFunctional A hA φ` at `f : C_c(ℝ, ℝ)`. -/
@[simp]
theorem spectralMeasureFunctional_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H)
    (f : C_c(ℝ, ℝ)) :
    spectralMeasureFunctional A hA φ f = (⟪φ, cfc (f : ℝ → ℝ) A φ⟫_ℂ).re := by
  unfold spectralMeasureFunctional; rfl

/-- The spectral measure $\mu_A^\phi$ of a bounded self-adjoint operator $A$ at $\phi$. -/
noncomputable def spectralMeasureAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H) : Measure ℝ :=
  RealRMK.rieszMeasure (spectralMeasureFunctional A hA φ)

/-- Unfolding lemma for `spectralMeasureAt`. -/
theorem spectralMeasureAt_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H) :
    spectralMeasureAt A hA φ = RealRMK.rieszMeasure (spectralMeasureFunctional A hA φ) := by
  unfold spectralMeasureAt; rfl

private lemma spectrum_subset_Icc_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) : spectrum ℝ A ⊆ Set.Icc (-‖A‖) ‖A‖ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact fun x hx ↦ False.elim (hx (isUnit_of_subsingleton _))
  · exact fun x hx ↦ abs_le.mp (by simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx)

/-- The spectral measure $\mu_A^\phi$ is supported in $[-\|A\|, \|A\|]$. -/
theorem spectralMeasureAt_Icc_compl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H) :
    spectralMeasureAt A hA φ (Set.Icc (-‖A‖) ‖A‖)ᶜ = 0 := by
  have hK_zero : ∀ K : Set ℝ, K ⊆ (Set.Icc (-‖A‖) ‖A‖)ᶜ → IsCompact K →
      spectralMeasureAt A hA φ K = 0 := by
    intro K hK_sub hK
    obtain ⟨f₀, hf₀_one, hf₀_cpt, hf₀_sub, hf₀_mem⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isClosed_Icc.isOpen_compl hK_sub
    let f : C_c(ℝ, ℝ) := ⟨f₀, hasCompactSupport_def.mpr hf₀_cpt⟩
    have hcfc0 : cfc (f : ℝ → ℝ) A = 0 :=
      (cfc_congr fun x hx ↦ image_eq_zero_of_notMem_tsupport
        fun hsupp ↦ (hf₀_sub hsupp) (spectrum_subset_Icc_norm A hx)).trans (cfc_zero ℝ A)
    have hle : spectralMeasureAt A hA φ K ≤
        ENNReal.ofReal (spectralMeasureFunctional A hA φ f) :=
      RealRMK.rieszMeasure_le_of_eq_one (spectralMeasureFunctional A hA φ)
        (fun x ↦ (hf₀_mem x).1) hK fun x hx ↦ hf₀_one hx
    have hval0 : spectralMeasureFunctional A hA φ f = 0 := by simp [hcfc0]
    rw [hval0, ENNReal.ofReal_zero] at hle; exact le_antisymm hle bot_le
  by_contra hne
  have hpos : 0 < spectralMeasureAt A hA φ (Set.Icc (-‖A‖) ‖A‖)ᶜ := pos_iff_ne_zero.mpr hne
  have : (spectralMeasureAt A hA φ).Regular := by rw [spectralMeasureAt_def]; infer_instance
  obtain ⟨K, hK_sub, hK_cpt, hK_pos⟩ := isClosed_Icc.isOpen_compl.exists_lt_isCompact hpos
  exact hK_pos.ne' (hK_zero K hK_sub hK_cpt)

private lemma exists_cutoff_cc_one_on_Icc (r : ℝ) :
    ∃ χ : C_c(ℝ, ℝ), (∀ x ∈ Set.Icc (-r) r, χ x = 1) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hsub : Set.Icc (-r) r ⊆ Set.Ioo (-r - 1) (r + 1) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨χ₀, hχ_one, hχ_cpt, _, hχ_mem⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_Icc isOpen_Ioo hsub
  exact ⟨⟨χ₀, hasCompactSupport_def.mpr hχ_cpt⟩, fun x hx ↦ hχ_one hx, hχ_mem⟩

/-- `spectralMeasureAt A hA φ` is a finite Borel measure on `ℝ`. -/
theorem isFiniteMeasure_spectralMeasureAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H) :
    IsFiniteMeasure (spectralMeasureAt A hA φ) := by
  obtain ⟨χ, hχ_one, hχ_mem⟩ := exists_cutoff_cc_one_on_Icc ‖A‖
  have hK_le : spectralMeasureAt A hA φ (Set.Icc (-‖A‖) ‖A‖) ≤
      ENNReal.ofReal (spectralMeasureFunctional A hA φ χ) :=
    RealRMK.rieszMeasure_le_of_eq_one (spectralMeasureFunctional A hA φ)
      (fun x ↦ (hχ_mem x).1) isCompact_Icc hχ_one
  have huniv : spectralMeasureAt A hA φ Set.univ =
      spectralMeasureAt A hA φ (Set.Icc (-‖A‖) ‖A‖) := by
    rw [← measure_add_measure_compl isClosed_Icc.measurableSet (μ := spectralMeasureAt A hA φ),
      spectralMeasureAt_Icc_compl A hA φ, add_zero]
  exact ⟨huniv ▸ hK_le.trans_lt ENNReal.ofReal_lt_top⟩

/-- Total mass of $\mu_A^\phi$ equals $\|\phi\|^2$. -/
theorem spectralMeasureAt_univ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H) :
    spectralMeasureAt A hA φ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  have : IsFiniteMeasure (spectralMeasureAt A hA φ) := isFiniteMeasure_spectralMeasureAt A hA φ
  obtain ⟨χ, hχ_one, _⟩ := exists_cutoff_cc_one_on_Icc ‖A‖
  have hχ_cfc : cfc (χ : ℝ → ℝ) A = 1 :=
    (cfc_congr fun x hx ↦ hχ_one x (spectrum_subset_Icc_norm A hx)).trans (cfc_one ℝ A)
  have hχ_val : spectralMeasureFunctional A hA φ χ = ‖φ‖ ^ 2 := by
    rw [spectralMeasureFunctional_apply, hχ_cfc, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hae : (fun x : ℝ ↦ (χ : ℝ → ℝ) x) =ᵐ[spectralMeasureAt A hA φ] fun _ ↦ (1 : ℝ) :=
    (ae_iff.mpr (spectralMeasureAt_Icc_compl A hA φ)).mono fun x hx ↦ hχ_one x hx
  have hint : ∫ _ : ℝ, (1 : ℝ) ∂(spectralMeasureAt A hA φ) = ‖φ‖ ^ 2 := by
    rw [← integral_congr_ae hae, spectralMeasureAt_def, RealRMK.integral_rieszMeasure, hχ_val]
  rw [integral_const, smul_eq_mul, mul_one] at hint
  rw [← MeasureTheory.ofReal_measureReal (measure_ne_top _ Set.univ), hint]

/-- When $\|\phi\| = 1$, $\mu_A^\phi$ is a probability measure. -/
theorem isProbabilityMeasure_spectralMeasureAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {φ : H}
    (hφ : ‖φ‖ = 1) : IsProbabilityMeasure (spectralMeasureAt A hA φ) :=
  ⟨by rw [spectralMeasureAt_univ, hφ, one_pow, ENNReal.ofReal_one]⟩

/-- Polynomial moment formula $\int_{\mathbb{R}} P(x)\,d\mu_A^\phi(x) = \mathrm{Re}\langle \phi,
P(A)\phi \rangle$. -/
theorem integral_spectralMeasureAt_polynomial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H)
    (P : ℝ[X]) :
    ∫ x : ℝ, P.eval x ∂(spectralMeasureAt A hA φ) = (⟪φ, Polynomial.aeval A P φ⟫_ℂ).re := by
  have : IsFiniteMeasure (spectralMeasureAt A hA φ) := isFiniteMeasure_spectralMeasureAt A hA φ
  obtain ⟨χ, hχ_one, _⟩ := exists_cutoff_cc_one_on_Icc ‖A‖
  let fP : C_c(ℝ, ℝ) := (⟨fun x ↦ P.eval x, P.continuous⟩ : C(ℝ, ℝ)) • χ
  have hae : (fun x : ℝ ↦ P.eval x) =ᵐ[spectralMeasureAt A hA φ] (fP : ℝ → ℝ) :=
    (ae_iff.mpr (spectralMeasureAt_Icc_compl A hA φ)).mono fun x hx ↦ by
      change P.eval x = P.eval x * χ x; rw [hχ_one x hx, mul_one]
  have hcfc : cfc (fP : ℝ → ℝ) A = Polynomial.aeval A P :=
    (cfc_congr fun x hx ↦ by
      change P.eval x * χ x = P.eval x
      rw [hχ_one x (spectrum_subset_Icc_norm A hx), mul_one]).trans (cfc_polynomial P A hA)
  rw [integral_congr_ae hae, spectralMeasureAt_def, RealRMK.integral_rieszMeasure,
    spectralMeasureFunctional_apply, hcfc]

/-- Power moment formula $\int_{\mathbb{R}} x^k\,d\mu_A^\phi(x) = \mathrm{Re}\langle \phi,
A^k\phi \rangle$. -/
theorem integral_spectralMeasureAt_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(spectralMeasureAt A hA φ) = (⟪φ, (A ^ k) φ⟫_ℂ).re := by
  simpa using integral_spectralMeasureAt_polynomial A hA φ (X ^ k)

private lemma isSelfAdjoint_aeval_real_poly {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (P : ℝ[X]) : IsSelfAdjoint (Polynomial.aeval A P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [map_add]; exact ihP.add ihQ
  | monomial n r =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    change IsSelfAdjoint ((r : ℂ) • A ^ n)
    exact IsSelfAdjoint.smul (Complex.conj_ofReal r) (hA.pow n)

private lemma inner_selfAdjoint_im_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H) : (⟪φ, T φ⟫_ℂ).im = 0 := by
  have heq : star ⟪φ, T φ⟫_ℂ = ⟪φ, T φ⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hT]
  have him : (star ⟪φ, T φ⟫_ℂ).im = -(⟪φ, T φ⟫_ℂ).im := Complex.conj_im _
  linarith [congrArg Complex.im heq, him]

/-- Complex-valued polynomial moment formula $\int_{\mathbb{R}} P(x)\,d\mu_A^\phi(x) =
\langle \phi, P(A)\phi \rangle$. -/
theorem integral_spectralMeasureAt_polynomial_ℂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H)
    (P : ℝ[X]) :
    ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) ∂(spectralMeasureAt A hA φ) =
      ⟪φ, Polynomial.aeval A P φ⟫_ℂ := by
  have : IsFiniteMeasure (spectralMeasureAt A hA φ) := isFiniteMeasure_spectralMeasureAt A hA φ
  have hint : (∫ x : ℝ, ((P.eval x : ℝ) : ℂ) ∂(spectralMeasureAt A hA φ)) =
      (((∫ x : ℝ, P.eval x ∂(spectralMeasureAt A hA φ) : ℝ) : ℂ)) := integral_ofReal
  rw [hint, integral_spectralMeasureAt_polynomial A hA φ P]
  exact Complex.ext rfl (inner_selfAdjoint_im_zero (isSelfAdjoint_aeval_real_poly hA P) φ).symm

/-- Complex-valued power moment formula $\int_{\mathbb{R}} x^k\,d\mu_A^\phi(x) =
\langle \phi, A^k\phi \rangle$. -/
theorem integral_spectralMeasureAt_pow_ℂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H)
    (k : ℕ) : ∫ x : ℝ, (x : ℂ) ^ k ∂(spectralMeasureAt A hA φ) = ⟪φ, (A ^ k) φ⟫_ℂ := by
  simpa using integral_spectralMeasureAt_polynomial_ℂ A hA φ (X ^ k)

private lemma ae_mem_Icc_of_forall_integral_pow_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {R : ℝ} (hR : 0 ≤ R) (hμ : μ (Set.Icc (-R) R)ᶜ = 0)
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν ∧ ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) :
    ν (Set.Icc (-R) R)ᶜ = 0 := by
  have hS_zero : ∀ k : ℕ, ν {x : ℝ | R + 1 / ((k : ℝ) + 1) < |x|} = 0 := fun k ↦ by
    set c : ℝ := R + 1 / ((k : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    have hR_lt_c : R < c := lt_add_of_pos_right R (by positivity)
    let S : Set ℝ := {x : ℝ | c < |x|}
    have hle_c : ∀ n : ℕ, c ^ (2 * n) * (ν S).toReal ≤ R ^ (2 * n) * (μ Set.univ).toReal := by
      intro n
      have h1 : c ^ (2 * n) * (ν S).toReal ≤ ∫ x in S, x ^ (2 * n) ∂ν := by
        rw [← (by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl :
          ∫ _ in S, c ^ (2 * n) ∂ν = c ^ (2 * n) * (ν S).toReal)]
        refine setIntegral_mono_on (integrable_const _).integrableOn (hν (2 * n)).1.integrableOn
          (measurableSet_lt measurable_const continuous_abs.measurable) fun x hx ↦ ?_
        calc c ^ (2 * n) ≤ |x| ^ (2 * n) := pow_le_pow_left₀ hc_pos.le (le_of_lt hx) (2 * n)
          _ = x ^ (2 * n) := by rw [pow_mul, pow_mul, sq_abs]
      have h2 : ∫ x in S, x ^ (2 * n) ∂ν ≤ ∫ x, x ^ (2 * n) ∂ν :=
        setIntegral_le_integral (hν (2 * n)).1
          (.of_forall fun x : ℝ ↦ by change (0 : ℝ) ≤ x ^ (2 * n); rw [pow_mul]; positivity)
      have hbd : ∀ᵐ x ∂μ, ‖x ^ (2 * n)‖ ≤ R ^ (2 * n) := (ae_iff.mpr hμ).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) _
      have h3 : ∫ x, x ^ (2 * n) ∂μ ≤ R ^ (2 * n) * (μ Set.univ).toReal :=
        (integral_mono_ae (.of_bound (continuous_pow (2 * n)).aestronglyMeasurable _ hbd)
          (integrable_const _) (hbd.mono fun x hx ↦ (le_abs_self (x ^ (2 * n))).trans
            (Real.norm_eq_abs (x ^ (2 * n)) ▸ hx))).trans_eq
          (by rw [integral_const, smul_eq_mul, mul_comm, Measure.real])
      exact h1.trans (h2.trans ((hν (2 * n)).2 ▸ h3))
    have hpow_le : ∀ n : ℕ, (ν S).toReal ≤ (R / c) ^ (2 * n) * (μ Set.univ).toReal := fun n ↦ by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc_pos (2 * n))]; linarith [hle_c n]
    have hlim : Tendsto (fun n : ℕ ↦ (R / c) ^ (2 * n) * (μ Set.univ).toReal) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ ((R / c) ^ 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
          (by have := (div_lt_one hc_pos).mpr hR_lt_c; nlinarith [div_nonneg hR hc_pos.le])
      simpa [pow_mul] using hsq.mul tendsto_const_nhds
    exact ((ENNReal.toReal_eq_zero_iff (ν S)).mp (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hpow_le)
      ENNReal.toReal_nonneg)).resolve_right (measure_ne_top ν S)
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hS_zero)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp fun h ↦ hx (abs_le.mp h)))
  exact Set.mem_iUnion.mpr ⟨k, by change R + 1 / ((k : ℝ) + 1) < |x|; linarith⟩

/-- Uniqueness of `spectralMeasureAt` from power moments
(`Section 2.2`, `main.tex:227-232`). -/
theorem spectralMeasureAt_eq_of_forall_integral_pow_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν ∧
      ∫ x : ℝ, x ^ k ∂ν = (⟪φ, (A ^ k) φ⟫_ℂ).re) : ν = spectralMeasureAt A hA φ := by
  have : IsFiniteMeasure (spectralMeasureAt A hA φ) := isFiniteMeasure_spectralMeasureAt A hA φ
  have hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν ∧
      ∫ x : ℝ, x ^ k ∂ν = ∫ x : ℝ, x ^ k ∂(spectralMeasureAt A hA φ) :=
    fun k ↦ ⟨(hν k).1, (hν k).2.trans (integral_spectralMeasureAt_pow A hA φ k).symm⟩
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    (ae_mem_Icc_of_forall_integral_pow_eq
      (norm_nonneg A) (spectralMeasureAt_Icc_compl A hA φ) hmom)
    (spectralMeasureAt_Icc_compl A hA φ) fun k ↦ (hmom k).2

/-- Uniqueness of `spectralMeasureAt` from polynomial moments (`Section 2.2`). -/
theorem spectralMeasureAt_eq_of_forall_integral_polynomial_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (φ : H)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ P : ℝ[X], Integrable (fun x : ℝ ↦ P.eval x) ν ∧
      ∫ x : ℝ, P.eval x ∂ν = (⟪φ, Polynomial.aeval A P φ⟫_ℂ).re) :
    ν = spectralMeasureAt A hA φ :=
  spectralMeasureAt_eq_of_forall_integral_pow_eq A hA φ ν fun k ↦ by simpa using hν (X ^ k)

/-! ### 2. Vertex Spectral Measure and Automorphism Invariance (Definition 2.4) -/

/-- Self-adjointness of the normalized adjacency operator $q^{-1/2} A$ on $\ell^2(V)$. -/
theorem isSelfAdjoint_scaledAdjOp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    IsSelfAdjoint (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg) := by
  change IsSelfAdjoint ((((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • adjOp Γ hReg)
  exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_adjOp hReg)

private noncomputable def vertexUnitVec (Γ : SerreGraph) (v : Γ.V) :
    lp (fun _ : Γ.V ↦ ℂ) 2 := by
  classical exact lp.single 2 v 1

private lemma vertexUnitVec_eq_lp_single (Γ : SerreGraph) [DecidableEq Γ.V] (v : Γ.V) :
    vertexUnitVec Γ v = lp.single 2 v 1 := by
  unfold vertexUnitVec; congr 1; funext a b; exact Subsingleton.elim _ _

private lemma norm_vertexUnitVec (Γ : SerreGraph) (v : Γ.V) : ‖vertexUnitVec Γ v‖ = 1 := by
  let _ := Classical.decEq Γ.V
  rw [vertexUnitVec_eq_lp_single]; simp [lp.norm_single]

/-- The normalized spectral measure $\mu_G^v$ of a $(q + 1)$-regular Serre graph $\Gamma$ at
vertex $v \in V(\Gamma)$ (`Definition \ref{def:spectralmeasureatvertex}`). -/
noncomputable def vertexSpectralMeasure (Γ : SerreGraph) {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (_hq : 1 ≤ q) (v : Γ.V) : ProbabilityMeasure ℝ :=
  ⟨spectralMeasureAt (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg)
      (isSelfAdjoint_scaledAdjOp hReg) (vertexUnitVec Γ v),
    isProbabilityMeasure_spectralMeasureAt _ _ (norm_vertexUnitVec Γ v)⟩

/-- Unfolding lemma for `vertexSpectralMeasure` on an arbitrary `DecidableEq` instance. -/
theorem vertexSpectralMeasure_def (Γ : SerreGraph) [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (v : Γ.V) :
    (vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      spectralMeasureAt (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg)
        (isSelfAdjoint_scaledAdjOp hReg) (lp.single 2 v 1) := by
  unfold vertexSpectralMeasure; dsimp; rw [vertexUnitVec_eq_lp_single]

/-- Support bound: `vertexSpectralMeasure Γ hReg hq v` is supported in
$[-q^{1/2} - q^{-1/2}, q^{1/2} + q^{-1/2}]$. -/
theorem vertexSpectralMeasure_Icc_compl (Γ : SerreGraph) {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (v : Γ.V) :
    (vertexSpectralMeasure Γ hReg hq v : Measure ℝ)
      (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0 := by
  classical
  have hnorm := norm_scaled_adjOp_le hReg hq
  rw [vertexSpectralMeasure_def]
  exact measure_mono_null
    (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_le_neg hnorm) hnorm))
    (spectralMeasureAt_Icc_compl _ _ _)

/-- Polynomial moment formula for `vertexSpectralMeasure`. -/
theorem integral_vertexSpectralMeasure_polynomial {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (v : Γ.V) (P : ℝ[X]) :
    ∫ x : ℝ, P.eval x ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      (⟪lp.single 2 v 1,
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg) P
          (lp.single 2 v 1)⟫_ℂ).re := by
  rw [vertexSpectralMeasure_def]; exact integral_spectralMeasureAt_polynomial _ _ _ P

/-- Complex polynomial moment formula for `vertexSpectralMeasure`. -/
theorem integral_vertexSpectralMeasure_polynomial_ℂ {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (v : Γ.V) (P : ℝ[X]) :
    ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      ⟪lp.single 2 v 1,
        Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg) P
          (lp.single 2 v 1)⟫_ℂ := by
  rw [vertexSpectralMeasure_def]; exact integral_spectralMeasureAt_polynomial_ℂ _ _ _ P

private lemma aeval_scaledAdjOp_serreChebyshev_eq {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (r : ℕ) :
    Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg)
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) r) =
      ((q : ℂ) ^ (-(r : ℂ) / 2)) • nbwOp Γ hReg r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsc : (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg) =
      ((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg := by
    have hc : (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (q : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
    ext f u; change (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * _ = ((q : ℂ) ^ (-(1 / 2 : ℂ))) * _
    rw [hc]
  have hmap : Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg)
      (Polynomial.serreChebyshev ℝ (q : ℕ∞) r) =
      Polynomial.aeval (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg)
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r) := by
    rw [← Polynomial.map_algebraMap_serreChebyshev_real, Polynomial.aeval_map_algebraMap]
  rw [hmap, hsc, nbwOp_eq_serreChebyshev hReg hq r, smul_smul, ← Complex.cpow_add _ _ hq_ne,
    show -(r : ℂ) / 2 + (r : ℂ) / 2 = 0 by ring, Complex.cpow_zero, one_smul]

private lemma inner_single_nbwOp_single {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) (v : Γ.V) :
    ⟪lp.single 2 v 1, nbwOp Γ hReg r (lp.single 2 v 1)⟫_ℂ = (nbwCount Γ r v v : ℂ) := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, nbwOp_apply,
    tsum_eq_single v (fun w hw ↦ by simp [hw])]
  simp [nbwMatrix_def]

/-- Local geometric Serre–Chebyshev moment formula for `vertexSpectralMeasure`:
$$\int_{\mathbb{R}} X_{r,q}(x)\,d\mu_G^v(x) = q^{-r/2} f_r(v; G).$$ -/
theorem integral_vertexSpectralMeasure_serreChebyshev {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (v : Γ.V) (r : ℕ) :
    ∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
        ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      (q : ℝ) ^ (-((r : ℝ) / 2)) * (nbwCount Γ r v v : ℝ) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_vertexSpectralMeasure_polynomial, aeval_scaledAdjOp_serreChebyshev_eq hReg hq r,
    smul_apply, inner_smul_right, inner_single_nbwOp_single hReg r v]
  have hcpow : (q : ℂ) ^ (-(r : ℂ) / 2) = (((q : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
  rw [hcpow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Complex-valued local Serre–Chebyshev moment formula for `vertexSpectralMeasure`. -/
theorem integral_vertexSpectralMeasure_serreChebyshev_ℂ {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (v : Γ.V) (r : ℕ) :
    ∫ x : ℝ, (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)
        ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      (q : ℂ) ^ (-(r : ℂ) / 2) * (nbwCount Γ r v v : ℂ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcpow : (q : ℂ) ^ (-(r : ℂ) / 2) = (((q : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hq_pos.le]; push_cast; ring_nf
  simp_rw [← Polynomial.ofReal_eval_serreChebyshev]
  have hint : (∫ x : ℝ, (((Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
        ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) =
      (((∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
        ∂(vertexSpectralMeasure Γ hReg hq v : Measure ℝ) : ℝ) : ℂ)) := integral_ofReal
  rw [hint, integral_vertexSpectralMeasure_serreChebyshev hReg hq v r, hcpow,
    Complex.ofReal_mul, Complex.ofReal_natCast]

private noncomputable def autLp {Γ : SerreGraph} (φ : Γ.Aut) (f : lp (fun _ : Γ.V ↦ ℂ) 2) :
    lp (fun _ : Γ.V ↦ ℂ) 2 :=
  ⟨fun w ↦ f (φ⁻¹ • w), memℓp_gen' (p := 2) (C := ‖f‖ ^ (2 : ℝ)) fun s ↦ by
    classical
    have hinj : ∀ a ∈ s, ∀ b ∈ s, φ⁻¹ • a = φ⁻¹ • b → a = b :=
      fun a _ b _ h ↦ by simpa using congrArg (fun x ↦ φ • x) h
    exact (Finset.sum_image (f := fun u ↦ ‖f u‖ ^ (2 : ℝ)) hinj).symm ▸
      lp.sum_rpow_le_norm_rpow (by norm_num) f _⟩

private lemma inner_autLp {Γ : SerreGraph} (φ : Γ.Aut) (f g : lp (fun _ : Γ.V ↦ ℂ) 2) :
    ⟪autLp φ f, autLp φ g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; dsimp only [autLp]
  exact Equiv.tsum_eq φ⁻¹.equivV fun u ↦ ⟪f u, g u⟫_ℂ

private lemma autLp_single {Γ : SerreGraph} [DecidableEq Γ.V] (φ : Γ.Aut) (v : Γ.V) :
    autLp φ (lp.single 2 v (1 : ℂ)) = lp.single 2 (φ • v) (1 : ℂ) := by
  ext w; dsimp only [autLp]
  have heq : (φ⁻¹ • w = v) ↔ (w = φ • v) :=
    ⟨fun h ↦ by rw [← h, smul_inv_smul], fun h ↦ by rw [h, inv_smul_smul]⟩
  simp only [lp.coeFn_single, Pi.single_apply, heq]

private lemma nbwCount_one_smul {Γ : SerreGraph} (φ : Γ.Aut) (a b : Γ.V) :
    nbwCount Γ 1 (φ • a) (φ • b) = nbwCount Γ 1 a b := by
  rw [nbwCount_one, nbwCount_one, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun e ↦ ⟨φ⁻¹ • e.1, by simp [Aut.src_smul, Aut.tgt_smul, e.2.1, e.2.2]⟩
      invFun := fun e ↦ ⟨φ • e.1, by simp [Aut.src_smul, Aut.tgt_smul, e.2.1, e.2.2]⟩
      left_inv := fun e ↦ Subtype.ext (smul_inv_smul φ e.1)
      right_inv := fun e ↦ Subtype.ext (inv_smul_smul φ e.1) }

private lemma adjOp_autLp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1)) (φ : Γ.Aut)
    (f : lp (fun _ : Γ.V ↦ ℂ) 2) : adjOp Γ hReg (autLp φ f) = autLp φ (adjOp Γ hReg f) := by
  ext w; change adjOp Γ hReg (autLp φ f) w = adjOp Γ hReg f (φ⁻¹ • w)
  rw [adjOp_apply, adjOp_apply, ← Equiv.tsum_eq φ.equivV fun u ↦ adjMatrix Γ w u * autLp φ f u]
  refine tsum_congr fun u ↦ ?_
  change adjMatrix Γ w (φ • u) * f (φ⁻¹ • φ • u) = adjMatrix Γ (φ⁻¹ • w) u * f u
  rw [inv_smul_smul]; congr 1
  simp only [adjMatrix_def, nbwMatrix_def, ← nbwCount_one_smul φ (φ⁻¹ • w) u, smul_inv_smul]

private lemma scaledAdjOp_pow_autLp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (φ : Γ.Aut) (k : ℕ) (f : lp (fun _ : Γ.V ↦ ℂ) 2) :
    ((((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg) ^ k) (autLp φ f) =
      autLp φ (((((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg) ^ k) f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, smul_apply, smul_apply, adjOp_autLp]
    ext w; rfl

/-- Automorphism invariance of the vertex spectral measure:
$\mu_G^{\varphi \cdot v} = \mu_G^v$ for every $\varphi \in \mathrm{Aut}(G)$. -/
theorem vertexSpectralMeasure_map_aut {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) (φ : Γ.Aut) (v : Γ.V) :
    vertexSpectralMeasure Γ hReg hq (φ • v) = vertexSpectralMeasure Γ hReg hq v := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  rw [vertexSpectralMeasure_def, vertexSpectralMeasure_def]
  let ν := spectralMeasureAt (((q : ℝ) ^ (-(1 / 2 : ℝ))) • adjOp Γ hReg)
    (isSelfAdjoint_scaledAdjOp hReg) (lp.single 2 (φ • v) 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_spectralMeasureAt _ _ _
  refine spectralMeasureAt_eq_of_forall_integral_pow_eq _ (isSelfAdjoint_scaledAdjOp hReg)
    (lp.single 2 v 1) ν fun k ↦ ?_
  have hcont : Continuous (fun x : ℝ ↦ x ^ k) := continuous_pow k
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨.of_bound hcont.aestronglyMeasurable M
    ((ae_iff.mpr (spectralMeasureAt_Icc_compl _ _ _)).mono fun x hx ↦ hM x hx), ?_⟩
  rw [integral_spectralMeasureAt_pow, ← autLp_single φ v, scaledAdjOp_pow_autLp hReg φ k,
    inner_autLp]

/-- On a vertex-transitive graph, `vertexSpectralMeasure` is independent of the vertex. -/
theorem vertexSpectralMeasure_eq_of_isVertexTransitive {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (hTrans : ∀ u v : Γ.V, ∃ φ : Γ.Aut, φ • u = v) (u v : Γ.V) :
    vertexSpectralMeasure Γ hReg hq u = vertexSpectralMeasure Γ hReg hq v := by
  obtain ⟨φ, hφ⟩ := hTrans u v; rw [← hφ, vertexSpectralMeasure_map_aut]

/-! ### 3. Finite Graph Average and Tree Kesten–McKay Theorem (Definitions 2.5–2.6) -/

private lemma integrable_eval_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}
    (hsupp : μ (Set.Icc (-M) M)ᶜ = 0) (P : ℝ[X]) : Integrable (fun x : ℝ ↦ P.eval x) μ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  exact Integrable.of_bound P.continuous.aestronglyMeasurable B
    ((ae_iff.mpr hsupp).mono fun x hx ↦ hB x hx)

private lemma integrable_sum_measure_fintype {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) {f : ℝ → ℝ} (hf : ∀ i, Integrable f (μ i)) :
    Integrable f (∑ i, μ i) := by
  classical
  change Integrable f (Finset.univ.sum μ)
  refine Finset.induction_on Finset.univ (by simp [integrable_zero_measure]) fun i s hni ih ↦ ?_
  rw [Finset.sum_insert hni, integrable_add_measure]; exact ⟨hf i, ih⟩

private lemma graphSpectralMeasure_Icc_compl {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) :
    (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)
      (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
        ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0 := by
  rw [graphSpectralMeasure_def, Matrix.spectralMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Icc.compl]
  have hsum : ∑ i : Γ.V, (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
      ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ.indicator (1 : ℝ → ℝ≥0∞)
      ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
      (fun h ↦ absurd (abs_le.mp (abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq i)) h) _
  rw [hsum, mul_zero]

private lemma eq_of_forall_serreChebyshev_eq {q : ℕ} (μ ν : ProbabilityMeasure ℝ) {M : ℝ}
    (hμ_supp : (μ : Measure ℝ) (Set.Icc (-M) M)ᶜ = 0)
    (hν_supp : (ν : Measure ℝ) (Set.Icc (-M) M)ᶜ = 0)
    (hmom : ∀ r : ℕ,
      ∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x ∂(μ : Measure ℝ) =
        ∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x ∂(ν : Measure ℝ)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hμ_supp hν_supp
    fun k ↦ ?_
  have heq := Polynomial.eq_sum_serreChebyshev ℝ (q : ℕ∞) (X ^ k)
  have hpow : (fun x : ℝ ↦ x ^ k) =
      fun x : ℝ ↦ ∑ r ∈ Finset.range ((X ^ k : ℝ[X]).natDegree + 1),
        ((Polynomial.serreChebyshevBasis ℝ (q : ℕ∞)).repr (X ^ k) r) *
          (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x := by
    ext x; conv_lhs => rw [← Polynomial.eval_X_pow (R := ℝ) (n := k) (x := x), heq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hpow,
    MeasureTheory.integral_finsetSum _
      (fun r _ ↦ (integrable_eval_of_ae_mem_Icc hμ_supp _).const_mul _),
    MeasureTheory.integral_finsetSum _
      (fun r _ ↦ (integrable_eval_of_ae_mem_Icc hν_supp _).const_mul _)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul, integral_const_mul, hmom r]

/-- Finite regular graph spectral measure average identity (`Definition \ref{spectralmeasure}`):
$$\mu_G = \frac{1}{|V|} \sum_{v \in V} \mu_G^v.$$ -/
theorem graphSpectralMeasure_eq_average_vertexSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) :
    (graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) =
      ((Fintype.card Γ.V : ℝ≥0∞)⁻¹) •
        ∑ v : Γ.V, (vertexSpectralMeasure Γ hReg hq v : Measure ℝ) := by
  let μsum : Measure ℝ := ∑ v : Γ.V, (vertexSpectralMeasure Γ hReg hq v : Measure ℝ)
  let μavg : Measure ℝ := ((Fintype.card Γ.V : ℝ≥0∞)⁻¹) • μsum
  have hc0 : (Fintype.card Γ.V : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hsum_apply : ∀ {s : Set ℝ}, MeasurableSet s →
      μsum s = ∑ v : Γ.V, (vertexSpectralMeasure Γ hReg hq v : Measure ℝ) s := fun {s} hs ↦ by
    change (∑ v : Γ.V, (vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) s = _
    rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  have hprob : IsProbabilityMeasure μavg := ⟨by
    change ((Fintype.card Γ.V : ℝ≥0∞)⁻¹ • μsum) Set.univ = 1
    rw [smul_apply, hsum_apply MeasurableSet.univ, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _)⟩
  have havg_supp : μavg (Set.Icc (-((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))
      ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))))ᶜ = 0 := by
    change ((Fintype.card Γ.V : ℝ≥0∞)⁻¹ • μsum) _ = 0
    rw [smul_apply, hsum_apply measurableSet_Icc.compl, smul_eq_mul,
      Finset.sum_eq_zero fun v _ ↦ vertexSpectralMeasure_Icc_compl Γ hReg hq v, mul_zero]
  have hEq : (⟨μavg, hprob⟩ : ProbabilityMeasure ℝ) = graphSpectralMeasure Γ (q : ℝ) := by
    refine eq_of_forall_serreChebyshev_eq (q := q) ⟨μavg, hprob⟩ (graphSpectralMeasure Γ (q : ℝ))
      havg_supp (graphSpectralMeasure_Icc_compl hReg hq) fun r ↦ ?_
    have hint_all : Integrable (fun x : ℝ ↦ (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x)
        (Measure.sum fun v : Γ.V ↦ (vertexSpectralMeasure Γ hReg hq v : Measure ℝ)) := by
      rw [Measure.sum_fintype]
      exact integrable_sum_measure_fintype _ fun v ↦
        integrable_eval_of_ae_mem_Icc (vertexSpectralMeasure_Icc_compl Γ hReg hq v) _
    change ∫ x : ℝ, _ ∂(((Fintype.card Γ.V : ℝ≥0∞)⁻¹) • μsum) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      show μsum = Measure.sum fun v : Γ.V ↦ (vertexSpectralMeasure Γ hReg hq v : Measure ℝ) from
        (Measure.sum_fintype _).symm, integral_sum_measure hint_all, tsum_fintype]
    simp_rw [integral_vertexSpectralMeasure_serreChebyshev hReg hq]
    rw [← Finset.mul_sum, integral_serreChebyshev_graphSpectralMeasure hReg hq r]
    have hfsum : (∑ v : Γ.V, (nbwCount Γ r v v : ℝ)) = (closedNbwCount Γ r : ℝ) := by
      exact_mod_cast (rfl : (∑ v : Γ.V, nbwCount Γ r v v) = closedNbwCount Γ r)
    rw [hfsum]; ring
  exact congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ)) hEq.symm

/-- For finite vertex-transitive regular graphs, the graph spectral measure equals the vertex
spectral measure at any vertex (`Section 2.2`, `main.tex:280`). -/
theorem graphSpectralMeasure_eq_vertexSpectralMeasure_of_isVertexTransitive {Γ : SerreGraph}
    [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) (hTrans : ∀ u v : Γ.V, ∃ φ : Γ.Aut, φ • u = v) (v₀ : Γ.V) :
    graphSpectralMeasure Γ (q : ℝ) = vertexSpectralMeasure Γ hReg hq v₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [graphSpectralMeasure_eq_average_vertexSpectralMeasure hReg hq]
  have hconst : ∀ v : Γ.V, (vertexSpectralMeasure Γ hReg hq v : Measure ℝ) =
      (vertexSpectralMeasure Γ hReg hq v₀ : Measure ℝ) :=
    fun v ↦ vertexSpectralMeasure_eq_of_isVertexTransitive hReg hq hTrans v v₀ ▸ rfl
  have hc0 : (Fintype.card Γ.V : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), one_smul]

/-- For every $(q + 1)$-regular Serre tree $\Gamma$ ($q \ge 1$) and vertex $o$,
`vertexSpectralMeasure Γ hReg hq o = kestenMcKayMeasure q` (`Definition \ref{kestenmckay}`). -/
theorem vertexSpectralMeasure_of_isTree_eq_kestenMcKay {Γ : SerreGraph}
    (hTree : Γ.IsTree) {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (o : Γ.V) :
    (vertexSpectralMeasure Γ hReg hq o : Measure ℝ) = kestenMcKayMeasure (q : ℝ) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
  let M : ℝ := max ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))) 2
  have hv_supp : (vertexSpectralMeasure Γ hReg hq o : Measure ℝ) (Set.Icc (-M) M)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_left _ _)) (le_max_left _ _)))
      (vertexSpectralMeasure_Icc_compl Γ hReg hq o)
  have hkm_supp : kestenMcKayMeasure (q : ℝ) (Set.Icc (-M) M)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (le_max_right _ _)) (le_max_right _ _)))
      (ae_iff.mp (ae_mem_Icc_kestenMcKay_stieltjes hq))
  let μkm : ProbabilityMeasure ℝ := ⟨kestenMcKayMeasure (q : ℝ), inferInstance⟩
  have hEq : vertexSpectralMeasure Γ hReg hq o = μkm := by
    refine eq_of_forall_serreChebyshev_eq (q := q) _ μkm hv_supp hkm_supp fun r ↦ ?_
    change _ = ∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
      ∂kestenMcKayMeasure (q : ℝ)
    rw [integral_vertexSpectralMeasure_serreChebyshev hReg hq o r,
      nbwCount_eq_ite_dist_of_isTree hTree r o o, SerreGraph.dist_self]
    have horth := integral_serreChebyshev_mul_kestenMcKayMeasure hq r 0
    simp only [Polynomial.serreChebyshev_zero, Polynomial.eval_one, mul_one] at horth
    rw [horth]
    by_cases hr0 : r = 0 <;> simp [hr0, Ne.symm]
  exact congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ)) hEq

/-! ### 4. Weak Convergence of Kesten–McKay Measures to Wigner Semicircle (`main.tex:268-271`) -/

/-- The Kesten–McKay distribution $\mu_q$ (`q ≥ 1`) packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def kestenMcKayProbMeasure (q : ℕ) (hq : 1 ≤ q) : ProbabilityMeasure ℝ :=
  ⟨kestenMcKayMeasure (q : ℝ), isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)⟩

/-- Definitional unfolding of `kestenMcKayProbMeasure`. -/
theorem kestenMcKayProbMeasure_def (q : ℕ) (hq : 1 ≤ q) :
    (kestenMcKayProbMeasure q hq : Measure ℝ) = kestenMcKayMeasure (q : ℝ) := by
  unfold kestenMcKayProbMeasure; rfl

/-- The radius-$2$ Wigner semicircle law $\mu_\infty$ packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def kestenMcKaySemicircleProbMeasure : ProbabilityMeasure ℝ :=
  ⟨kestenMcKaySemicircleMeasure, isProbabilityMeasure_kestenMcKaySemicircleMeasure⟩

/-- Definitional unfolding of `kestenMcKaySemicircleProbMeasure`. -/
theorem kestenMcKaySemicircleProbMeasure_def :
    (kestenMcKaySemicircleProbMeasure : Measure ℝ) = kestenMcKaySemicircleMeasure := by
  unfold kestenMcKaySemicircleProbMeasure; rfl

private lemma measurable_kestenMcKayPDFReal (q : ℝ) : Measurable (kestenMcKayPDFReal q) := by
  have hpdf : kestenMcKayPDFReal q = (Set.Icc (-2 : ℝ) 2).indicator (fun x : ℝ ↦
      (1 / (2 * Real.pi)) * ((q + 1) * Real.sqrt (4 - x ^ 2) /
        ((q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2))) := by
    ext x; by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
    · rw [kestenMcKayPDFReal_of_mem_Icc hx, Set.indicator_of_mem hx]
    · rw [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx, Set.indicator_of_notMem hx]
  exact hpdf ▸ (by fun_prop : Measurable fun x : ℝ ↦ _).indicator measurableSet_Icc

private lemma integral_bcf_kestenMcKaySemicircleMeasure (f : ℝ →ᵇ ℝ) :
    ∫ x : ℝ, f x ∂kestenMcKaySemicircleMeasure =
      ∫ x in Set.Ioo (-2 : ℝ) 2, f x * ((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2)) := by
  rw [kestenMcKaySemicircleMeasure_def,
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ 2 * x).aemeasurable
      f.continuous.aestronglyMeasurable,
    TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral, smul_eq_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2 / 4) * f u) (a := (-1 : ℝ)) (b := 1) (c := 2) (by norm_num)
  have hcongr : (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) • f (2 * x)) =
      (1 / 2 : ℝ) * ∫ u in (-2 : ℝ)..2, Real.sqrt (1 - u ^ 2 / 4) * f u := by
    rw [intervalIntegral.integral_congr fun x _ ↦
      show Real.sqrt (1 - x ^ 2) • f (2 * x) = Real.sqrt (1 - (2 * x) ^ 2 / 4) * f (2 * x) by
        rw [smul_eq_mul]; congr 2; ring, hcomp, smul_eq_mul]; norm_num
  rw [hcongr, ← mul_assoc, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  have hsqrt : Real.sqrt (1 - x ^ 2 / 4) = (1 / 2 : ℝ) * Real.sqrt (4 - x ^ 2) := by
    rw [show 1 - x ^ 2 / 4 = (1 / 4 : ℝ) * (4 - x ^ 2) by ring, Real.sqrt_mul (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; ring

private lemma integral_bcf_kestenMcKayMeasure_Ioo {q : ℕ} (hq : 1 ≤ q) (f : ℝ →ᵇ ℝ) :
    ∫ x : ℝ, f x ∂kestenMcKayMeasure (q : ℝ) =
      ∫ x in Set.Ioo (-2 : ℝ) 2, f x * kestenMcKayPDFReal (q : ℝ) x := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  rw [kestenMcKayMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_kestenMcKayPDFReal (q : ℝ)).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo (-2 : ℝ) 2) fun x hx ↦ by
      by_cases hx_icc : x ∈ Set.Icc (-2 : ℝ) 2
      · simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
        have h4 : 4 - x ^ 2 ≤ 0 := by rcases hx with h | h <;> nlinarith [hx_icc.1, hx_icc.2]
        simp [kestenMcKayPDFReal_of_mem_Icc hx_icc, Real.sqrt_eq_zero_of_nonpos h4]
      · simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx_icc]]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal (kestenMcKayPDFReal_nonneg hq_real x), smul_eq_mul, mul_comm]

private lemma kestenMcKayPDFReal_le_six_div_pi {q : ℕ} (hq : 2 ≤ q) {x : ℝ}
    (hx : x ∈ Set.Ioo (-2 : ℝ) 2) : kestenMcKayPDFReal (q : ℝ) x ≤ 6 / Real.pi := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  rw [kestenMcKayPDFReal_of_mem_Icc (Set.Ioo_subset_Icc_self hx)]
  have hsqrt_le : Real.sqrt (4 - x ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg x]⟩
  have hprod : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hq_half : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
  have hq_nhalf : ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hexp : ((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 =
      (q : ℝ) + (q : ℝ)⁻¹ + 2 := by linear_combination hq_nhalf + 2 * hprod + hq_half
  have hq_eq : ((q : ℝ) - 1) ^ 2 / (q : ℝ) = (q : ℝ) + (q : ℝ)⁻¹ - 2 := by
    field_simp [hq_pos.ne']; ring
  have hden_ge : ((q : ℝ) - 1) ^ 2 / (q : ℝ) ≤
      ((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hden_pos : 0 < ((q : ℝ) - 1) ^ 2 / (q : ℝ) := div_pos (by nlinarith) hq_pos
  have hrat_le : ((q : ℝ) + 1) / (((q : ℝ) - 1) ^ 2 / (q : ℝ)) ≤ 6 := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by nlinarith : 0 < ((q : ℝ) - 1) ^ 2)]; nlinarith
  calc (1 / (2 * Real.pi)) * (((q : ℝ) + 1) * Real.sqrt (4 - x ^ 2) /
        (((q : ℝ) ^ (-(1 / 2 : ℝ)) + (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2))
      ≤ (1 / (2 * Real.pi)) * (((q : ℝ) + 1) * 2 / (((q : ℝ) - 1) ^ 2 / (q : ℝ))) := by gcongr
    _ ≤ (1 / Real.pi) * 6 := by
        rw [show (1 / (2 * Real.pi)) * (((q : ℝ) + 1) * 2 / (((q : ℝ) - 1) ^ 2 / (q : ℝ))) =
          (1 / Real.pi) * (((q : ℝ) + 1) / (((q : ℝ) - 1) ^ 2 / (q : ℝ))) by ring]; gcongr
    _ = 6 / Real.pi := by ring

/-- Weak convergence $\mu_q \to \mu_\infty$ of the Kesten–McKay laws to the radius-$2$ Wigner
semicircle distribution as $q \to \infty$ (`Section 2.2`, `main.tex:268-271`). -/
theorem tendsto_kestenMcKayProbMeasure_atTop :
    Tendsto (fun q : ℕ ↦ kestenMcKayProbMeasure (max q 1) (le_max_right q 1))
      atTop (𝓝 kestenMcKaySemicircleProbMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let μ : Measure ℝ := volume.restrict (Set.Ioo (-2 : ℝ) 2)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hfn_eq : (fun q : ℕ ↦
      ∫ x : ℝ, f x ∂(kestenMcKayProbMeasure (max q 1) (le_max_right q 1) : Measure ℝ)) =
      fun q : ℕ ↦ ∫ x : ℝ, f x * kestenMcKayPDFReal ((max q 1 : ℕ) : ℝ) x ∂μ := funext fun q ↦ by
    rw [kestenMcKayProbMeasure_def, integral_bcf_kestenMcKayMeasure_Ioo (le_max_right q 1) f]
  rw [hfn_eq, kestenMcKaySemicircleProbMeasure_def, integral_bcf_kestenMcKaySemicircleMeasure]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ ↦ ‖f‖ * (6 / Real.pi))
    (Filter.Eventually.of_forall fun q ↦
      (f.continuous.measurable.mul (measurable_kestenMcKayPDFReal _)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · refine eventually_atTop.mpr
        ⟨2, fun q hq2 ↦ (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_⟩
    have hq1 : (1 : ℝ) ≤ ((max q 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right q 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kestenMcKayPDFReal_nonneg hq1 x),
      max_eq_left (by omega : 1 ≤ q)]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      (kestenMcKayPDFReal_le_six_div_pi hq2 hx)
      (kestenMcKayPDFReal_nonneg (Nat.one_le_cast.mpr (le_trans (by decide) hq2)) x)
      (norm_nonneg f)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      tendsto_const_nhds.mul ((tendsto_kestenMcKayPDFReal_atTop hx).comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun q ↦ le_max_left q 1) tendsto_id)))

/-! ### 5. Semicircle Orthogonality and Unified Lemma 2.8 ($q \in \mathbb{N}^+ \cup \{\infty\}$) -/

private lemma intervalIntegral_Icc_two_eq_integral_cos {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (-2 : ℝ)..2, g x =
      ∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * (2 * Real.sin θ) := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ 2 * Real.cos t) (-2 * Real.sin θ) θ := fun θ _ ↦ by
    simpa [neg_mul] using ((Real.hasDerivAt_cos θ).const_mul (2 : ℝ))
  have hcont_deriv : ContinuousOn (fun θ : ℝ ↦ -2 * Real.sin θ) (Set.uIcc (0 : ℝ) Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ -2 * Real.sin θ).continuousOn
  have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv hcont_deriv hg
  dsimp only [Function.comp] at hcomp
  simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg] at hcomp
  norm_num at hcomp
  conv_rhs at hcomp => rw [intervalIntegral.integral_symm]
  have hneg : (∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * (-2 * Real.sin θ)) =
      -(∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * (2 * Real.sin θ)) := by
    have hfn : (fun θ : ℝ ↦ g (2 * Real.cos θ) * (-2 * Real.sin θ)) =
        fun θ : ℝ ↦ -(g (2 * Real.cos θ) * (2 * Real.sin θ)) := by ext θ; ring
    rw [hfn, intervalIntegral.integral_neg]
  linarith

private lemma integral_kestenMcKaySemicircleMeasure_eq_integral_cos {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ x : ℝ, f x ∂kestenMcKaySemicircleMeasure =
      (2 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * Real.sin θ ^ 2 := by
  rw [kestenMcKaySemicircleMeasure_def,
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ 2 * x).aemeasurable
      hf.aestronglyMeasurable,
    TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral, smul_eq_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2 / 4) * f u) (a := (-1 : ℝ)) (b := 1) (c := 2) (by norm_num)
  have hcongr : (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) • f (2 * x)) =
      (1 / 2 : ℝ) * ∫ u in (-2 : ℝ)..2, Real.sqrt (1 - u ^ 2 / 4) * f u := by
    rw [intervalIntegral.integral_congr fun x _ ↦
      show Real.sqrt (1 - x ^ 2) • f (2 * x) = Real.sqrt (1 - (2 * x) ^ 2 / 4) * f (2 * x) by
        rw [smul_eq_mul]; congr 2; ring, hcomp, smul_eq_mul]; norm_num
  have hcos := intervalIntegral_Icc_two_eq_integral_cos
    (show Continuous fun u : ℝ ↦ Real.sqrt (1 - u ^ 2 / 4) * f u by fun_prop)
  rw [hcongr, hcos, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  have hcoeff : (2 / Real.pi) * (1 / 2 : ℝ) = 1 / Real.pi := by ring
  rw [hcoeff, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_nonneg] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsqrt : Real.sqrt (1 - (2 * Real.cos θ) ^ 2 / 4) = Real.sin θ := by
    have h1 : 1 - (2 * Real.cos θ) ^ 2 / 4 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq hsin_nn]
  rw [hsqrt]
  ring

/-- Orthogonality of Vieta–Fibonacci polynomials $\{X_r\}_{r \in \mathbb{N}}$ with respect to the
radius-$2$ Wigner semicircle distribution $\mu_\infty$ (`Lemma \ref{lemma:orthogonal}`). -/
theorem integral_vietaFibonacci_mul_kestenMcKaySemicircleMeasure (m n : ℕ) :
    ∫ x, (Polynomial.vietaFibonacci ℝ m).eval x *
        (Polynomial.vietaFibonacci ℝ n).eval x ∂kestenMcKaySemicircleMeasure =
      if m = n then 1 else 0 := by
  have hcont : Continuous fun x : ℝ ↦
      (Polynomial.vietaFibonacci ℝ m).eval x * (Polynomial.vietaFibonacci ℝ n).eval x :=
    (Polynomial.vietaFibonacci ℝ m).continuous.mul (Polynomial.vietaFibonacci ℝ n).continuous
  rw [integral_kestenMcKaySemicircleMeasure_eq_integral_cos hcont]
  have hrew : (fun θ : ℝ ↦
      (Polynomial.vietaFibonacci ℝ m).eval (2 * Real.cos θ) *
        (Polynomial.vietaFibonacci ℝ n).eval (2 * Real.cos θ) * Real.sin θ ^ 2) =
      fun θ : ℝ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by
    ext θ
    calc
      (Polynomial.vietaFibonacci ℝ m).eval (2 * Real.cos θ) *
          (Polynomial.vietaFibonacci ℝ n).eval (2 * Real.cos θ) * Real.sin θ ^ 2
        = ((Polynomial.vietaFibonacci ℝ m).eval (2 * Real.cos θ) * Real.sin θ) *
            ((Polynomial.vietaFibonacci ℝ n).eval (2 * Real.cos θ) * Real.sin θ) := by ring
      _ = Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by
          rw [Polynomial.eval_vietaFibonacci_two_mul_cos_mul_sin,
            Polynomial.eval_vietaFibonacci_two_mul_cos_mul_sin]
  rw [hrew]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

/-- Orthogonality of the $q = \infty$ Serre–Chebyshev polynomials
$\{X_{r,\infty}\}_{r \in \mathbb{N}}$ with respect to the radius-$2$ Wigner semicircle
distribution $\mu_\infty$ (`Lemma \ref{lemma:orthogonal}`). -/
theorem integral_serreChebyshev_top_mul_kestenMcKaySemicircleMeasure (m n : ℕ) :
    ∫ x, (Polynomial.serreChebyshev ℝ (⊤ : ℕ∞) m).eval x *
        (Polynomial.serreChebyshev ℝ (⊤ : ℕ∞) n).eval x ∂kestenMcKaySemicircleMeasure =
      if m = n then 1 else 0 := by
  simp only [Polynomial.serreChebyshev_top_left]
  exact integral_vietaFibonacci_mul_kestenMcKaySemicircleMeasure m n

/-- The radius-$2$ Wigner semicircle distribution $\mu_\infty$ is almost everywhere supported in
$[-2, 2]$. -/
theorem ae_mem_Icc_kestenMcKaySemicircleMeasure :
    ∀ᵐ x ∂kestenMcKaySemicircleMeasure, x ∈ Set.Icc (-2 : ℝ) 2 := by
  rw [kestenMcKaySemicircleMeasure_def,
    MeasureTheory.ae_map_iff (p := fun x : ℝ ↦ x ∈ Set.Icc (-2 : ℝ) 2)
      (by fun_prop : Measurable fun x : ℝ ↦ 2 * x).aemeasurable measurableSet_Icc]
  exact TauCeti.Probability.ae_mem_Ioo_semicircleMeasure.mono fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma ae_mem_Icc_kestenMcKayMeasure_of_one_le {q : ℝ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂kestenMcKayMeasure q, x ∈ Set.Icc (-2 : ℝ) 2 := by
  have : IsProbabilityMeasure (kestenMcKayMeasure q) := isProbabilityMeasure_kestenMcKayMeasure hq
  rw [ae_iff, ← Set.compl_def, kestenMcKayMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ ?_
  simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx]

private lemma memLp_eval_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2) (P : ℝ[X]) :
    MemLp (fun x : ℝ ↦ P.eval x) 2 μ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  refine MemLp.of_bound P.continuous.aestronglyMeasurable M ?_
  filter_upwards [hsupp] with x hx
  exact hM x hx

private noncomputable def polyToLpOfAeMemIcc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2) :
    ℝ[X] →ₗ[ℝ] Lp ℝ 2 μ where
  toFun P := (memLp_eval_of_ae_mem_Icc hsupp P).toLp (fun x ↦ P.eval x)
  map_add' P Q := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_of_ae_mem_Icc hsupp (P + Q)),
      MemLp.coeFn_toLp (memLp_eval_of_ae_mem_Icc hsupp P),
      MemLp.coeFn_toLp (memLp_eval_of_ae_mem_Icc hsupp Q),
      Lp.coeFn_add ((memLp_eval_of_ae_mem_Icc hsupp P).toLp _)
        ((memLp_eval_of_ae_mem_Icc hsupp Q).toLp _)] with x h1 h2 h3 h4
    simp only [eval_add] at h1 ⊢
    rw [h1, h4, Pi.add_apply, h2, h3]
  map_smul' c P := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_of_ae_mem_Icc hsupp (c • P)),
      MemLp.coeFn_toLp (memLp_eval_of_ae_mem_Icc hsupp P),
      Lp.coeFn_smul c ((memLp_eval_of_ae_mem_Icc hsupp P).toLp _)] with x h1 h2 h3
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply] at h1 ⊢
    rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]

private lemma denseRange_polyToLpOfAeMemIcc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2 : ℝ) 2) :
    DenseRange (polyToLpOfAeMemIcc hsupp) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hd_bcf : DenseRange (BoundedContinuousFunction.toLp 2 μ ℝ) :=
    BoundedContinuousFunction.toLp_denseRange ℝ μ (p := 2) ℝ (by norm_num)
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hd_bcf f (ε / 2) (half_pos hε)
  let gIcc : C(Set.Icc (-2 : ℝ) 2, ℝ) :=
    ⟨fun x ↦ g x.1, g.continuous.comp continuous_subtype_val⟩
  have hmem := continuousMap_mem_polynomialFunctions_closure (-2) 2 gIcc
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨h, hh_range, hh_dist⟩ := hmem (ε / 2) (half_pos hε)
  rw [polynomialFunctions_coe] at hh_range
  obtain ⟨P, rfl⟩ := hh_range
  refine ⟨P, ?_⟩
  have hP_diff : dist (polyToLpOfAeMemIcc hsupp P)
      (BoundedContinuousFunction.toLp 2 μ ℝ g) ≤ ε / 2 := by
    rw [dist_eq_norm]
    have hae_sub : ∀ᵐ x ∂μ,
        ‖(polyToLpOfAeMemIcc hsupp P - BoundedContinuousFunction.toLp 2 μ ℝ g) x‖ ≤ ε / 2 := by
      filter_upwards [hsupp,
        MemLp.coeFn_toLp (memLp_eval_of_ae_mem_Icc hsupp P),
        BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) g,
        Lp.coeFn_sub (polyToLpOfAeMemIcc hsupp P)
          (BoundedContinuousFunction.toLp 2 μ ℝ g)] with x hx hP hg_lp hsub
      rw [hsub, Pi.sub_apply]
      dsimp only [polyToLpOfAeMemIcc, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hP, hg_lp]
      have hpt :
          dist (gIcc ⟨x, hx⟩) (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-2 : ℝ) 2) P ⟨x, hx⟩) ≤
            dist gIcc (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-2 : ℝ) 2) P) :=
        ContinuousMap.dist_apply_le_dist _
      rw [Real.dist_eq, abs_sub_comm] at hpt
      exact le_of_lt (lt_of_le_of_lt hpt hh_dist)
    have hnorm := MeasureTheory.Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ε / 2) hae_sub
    simpa [MeasureTheory.measureUnivNNReal] using hnorm
  calc dist f (polyToLpOfAeMemIcc hsupp P)
      ≤ dist f (BoundedContinuousFunction.toLp 2 μ ℝ g) +
          dist (BoundedContinuousFunction.toLp 2 μ ℝ g) (polyToLpOfAeMemIcc hsupp P) :=
        dist_triangle _ _ _
    _ = dist f (BoundedContinuousFunction.toLp 2 μ ℝ g) +
          dist (polyToLpOfAeMemIcc hsupp P) (BoundedContinuousFunction.toLp 2 μ ℝ g) := by
        rw [_root_.dist_comm (BoundedContinuousFunction.toLp _ _ _ g)]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hg hP_diff
    _ = ε := add_halves ε

/-- Polynomials evaluate into $L^2(\mathbb{R}, \mu_\infty)$. -/
theorem memLp_eval_kestenMcKaySemicircleMeasure (P : ℝ[X]) :
    MemLp (fun x : ℝ ↦ P.eval x) 2 kestenMcKaySemicircleMeasure :=
  @memLp_eval_of_ae_mem_Icc kestenMcKaySemicircleMeasure
    isProbabilityMeasure_kestenMcKaySemicircleMeasure ae_mem_Icc_kestenMcKaySemicircleMeasure P

/-- Linear embedding of real polynomials `ℝ[X]` into $L^2(\mathbb{R}, \mu_\infty)$. -/
noncomputable def polyToKestenMcKaySemicircleLp :
    ℝ[X] →ₗ[ℝ] Lp ℝ 2 kestenMcKaySemicircleMeasure :=
  @polyToLpOfAeMemIcc kestenMcKaySemicircleMeasure
    isProbabilityMeasure_kestenMcKaySemicircleMeasure ae_mem_Icc_kestenMcKaySemicircleMeasure

/-- Almost-everywhere evaluation formula for `polyToKestenMcKaySemicircleLp`. -/
theorem polyToKestenMcKaySemicircleLp_coeFn (P : ℝ[X]) :
    (polyToKestenMcKaySemicircleLp P : ℝ → ℝ) =ᵐ[kestenMcKaySemicircleMeasure] fun x ↦ P.eval x :=
  MemLp.coeFn_toLp (memLp_eval_kestenMcKaySemicircleMeasure P)

/-- Density of polynomial functions in $L^2(\mathbb{R}, \mu_\infty)$ via Stone–Weierstrass on
$[-2, 2]$ (`Lemma \ref{lemma:orthogonal}`). -/
theorem denseRange_polyToKestenMcKaySemicircleLp :
    DenseRange polyToKestenMcKaySemicircleLp :=
  @denseRange_polyToLpOfAeMemIcc kestenMcKaySemicircleMeasure
    isProbabilityMeasure_kestenMcKaySemicircleMeasure ae_mem_Icc_kestenMcKaySemicircleMeasure

/-- Completeness of $\{X_{r,\infty}\}_{r \in \mathbb{N}}$ in $L^2(\mathbb{R}, \mu_\infty)$
(`Lemma \ref{lemma:orthogonal}`). -/
theorem dense_span_serreChebyshev_top_kestenMcKaySemicircleLp :
    Dense (Submodule.span ℝ (Set.range fun r : ℕ ↦
      polyToKestenMcKaySemicircleLp (Polynomial.serreChebyshev ℝ (⊤ : ℕ∞) r)) :
      Set (Lp ℝ 2 kestenMcKaySemicircleMeasure)) := by
  have hsub : Set.range polyToKestenMcKaySemicircleLp ⊆
      (Submodule.span ℝ (Set.range fun r : ℕ ↦
        polyToKestenMcKaySemicircleLp (Polynomial.serreChebyshev ℝ (⊤ : ℕ∞) r)) :
        Set (Lp ℝ 2 kestenMcKaySemicircleMeasure)) := by
    rintro _ ⟨P, rfl⟩
    rw [Polynomial.eq_sum_serreChebyshev ℝ (⊤ : ℕ∞) P, map_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  exact denseRange_polyToKestenMcKaySemicircleLp.mono hsub

/-- Completeness of $\{X_r\}_{r \in \mathbb{N}}$ in $L^2(\mathbb{R}, \mu_\infty)$. -/
theorem dense_span_vietaFibonacci_kestenMcKaySemicircleLp :
    Dense (Submodule.span ℝ (Set.range fun r : ℕ ↦
      polyToKestenMcKaySemicircleLp (Polynomial.vietaFibonacci ℝ r)) :
      Set (Lp ℝ 2 kestenMcKaySemicircleMeasure)) := by
  simpa only [Polynomial.serreChebyshev_top_left] using
    dense_span_serreChebyshev_top_kestenMcKaySemicircleLp

/-- The Kesten–McKay distribution $\mu_q$ indexed by $q \in \mathbb{N}^\infty$, matching
`kestenMcKayMeasure (n : ℝ)` for finite $q = n$ and `kestenMcKaySemicircleMeasure` ($\mu_\infty$)
for $q = \top$ (`Definition \ref{kestenmckay}`, `Lemma \ref{lemma:orthogonal}`). -/
noncomputable def kestenMcKayMeasureENat (q : ℕ∞) : Measure ℝ :=
  ENat.recTopCoe kestenMcKaySemicircleMeasure (fun n : ℕ ↦ kestenMcKayMeasure (n : ℝ)) q

/-- Explicit `ENat.recTopCoe` unfolding of `kestenMcKayMeasureENat`. -/
theorem kestenMcKayMeasureENat_def (q : ℕ∞) :
    kestenMcKayMeasureENat q =
      ENat.recTopCoe kestenMcKaySemicircleMeasure (fun n : ℕ ↦ kestenMcKayMeasure (n : ℝ)) q := by
  unfold kestenMcKayMeasureENat; rfl

/-- At $q = \top$, `kestenMcKayMeasureENat` equals `kestenMcKaySemicircleMeasure`. -/
@[simp] theorem kestenMcKayMeasureENat_top :
    kestenMcKayMeasureENat ⊤ = kestenMcKaySemicircleMeasure := by
  unfold kestenMcKayMeasureENat; rfl

/-- At finite $n : \mathbb{N}$, `kestenMcKayMeasureENat` equals `kestenMcKayMeasure (n : ℝ)`. -/
@[simp] theorem kestenMcKayMeasureENat_natCast (n : ℕ) :
    kestenMcKayMeasureENat (n : ℕ∞) = kestenMcKayMeasure (n : ℝ) := by
  unfold kestenMcKayMeasureENat; rfl

/-- At $q = 1$, `kestenMcKayMeasureENat` equals `kestenMcKayMeasure 1`. -/
@[simp] theorem kestenMcKayMeasureENat_one :
    kestenMcKayMeasureENat 1 = kestenMcKayMeasure 1 := by
  rw [← Nat.cast_one, kestenMcKayMeasureENat_natCast, Nat.cast_one]

/-- Numeral evaluation of `kestenMcKayMeasureENat` for $n \ge 2$. -/
@[simp] theorem kestenMcKayMeasureENat_ofNat (n : ℕ) [n.AtLeastTwo] :
    kestenMcKayMeasureENat ofNat(n) = kestenMcKayMeasure (OfNat.ofNat n : ℝ) := by
  rw [ENat.ofNat_eq_natCast_ofNat, kestenMcKayMeasureENat_natCast, Nat.cast_ofNat]

/-- For every $q \in \mathbb{N}^\infty$ with $q \neq 0$, `kestenMcKayMeasureENat q` is a
probability measure. -/
theorem isProbabilityMeasure_kestenMcKayMeasureENat {q : ℕ∞} (hq : q ≠ 0) :
    IsProbabilityMeasure (kestenMcKayMeasureENat q) := by
  induction q using ENat.recTopCoe with
  | top =>
    rw [kestenMcKayMeasureENat_top]
    exact isProbabilityMeasure_kestenMcKaySemicircleMeasure
  | coe n =>
    rw [kestenMcKayMeasureENat_natCast]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hq (by simp [h0])
    exact isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hn)

/-- For every $q \in \mathbb{N}^\infty$ with $q \neq 0$, `kestenMcKayMeasureENat q` is almost
everywhere supported in $[-2, 2]$. -/
theorem ae_mem_Icc_kestenMcKayMeasureENat {q : ℕ∞} (hq : q ≠ 0) :
    ∀ᵐ x ∂kestenMcKayMeasureENat q, x ∈ Set.Icc (-2 : ℝ) 2 := by
  induction q using ENat.recTopCoe with
  | top =>
    rw [kestenMcKayMeasureENat_top]
    exact ae_mem_Icc_kestenMcKaySemicircleMeasure
  | coe n =>
    rw [kestenMcKayMeasureENat_natCast]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hq (by simp [h0])
    exact ae_mem_Icc_kestenMcKayMeasure_of_one_le (Nat.one_le_cast.mpr hn)

/-- Polynomials evaluate into $L^2(\mathbb{R}, \mu_q)$ for every $q \in \mathbb{N}^\infty$ with
$q \neq 0$. -/
theorem memLp_eval_kestenMcKayMeasureENat {q : ℕ∞} (hq : q ≠ 0) (P : ℝ[X]) :
    MemLp (fun x : ℝ ↦ P.eval x) 2 (kestenMcKayMeasureENat q) :=
  @memLp_eval_of_ae_mem_Icc (kestenMcKayMeasureENat q)
    (isProbabilityMeasure_kestenMcKayMeasureENat hq) (ae_mem_Icc_kestenMcKayMeasureENat hq) P

/-- Linear embedding of real polynomials `ℝ[X]` into $L^2(\mathbb{R}, \mu_q)$ for every
$q \in \mathbb{N}^\infty$ with $q \neq 0$. -/
noncomputable def polyToKestenMcKayENatLp (q : ℕ∞) (hq : q ≠ 0) :
    ℝ[X] →ₗ[ℝ] Lp ℝ 2 (kestenMcKayMeasureENat q) :=
  @polyToLpOfAeMemIcc (kestenMcKayMeasureENat q)
    (isProbabilityMeasure_kestenMcKayMeasureENat hq) (ae_mem_Icc_kestenMcKayMeasureENat hq)

/-- Almost-everywhere evaluation formula for `polyToKestenMcKayENatLp`. -/
theorem polyToKestenMcKayENatLp_coeFn {q : ℕ∞} (hq : q ≠ 0) (P : ℝ[X]) :
    (polyToKestenMcKayENatLp q hq P : ℝ → ℝ) =ᵐ[kestenMcKayMeasureENat q] fun x ↦ P.eval x :=
  MemLp.coeFn_toLp (memLp_eval_kestenMcKayMeasureENat hq P)

/-- Density of polynomial functions in $L^2(\mathbb{R}, \mu_q)$ for all $q \in \mathbb{N}^\infty$
with $q \neq 0$. -/
theorem denseRange_polyToKestenMcKayENatLp {q : ℕ∞} (hq : q ≠ 0) :
    DenseRange (polyToKestenMcKayENatLp q hq) :=
  @denseRange_polyToLpOfAeMemIcc (kestenMcKayMeasureENat q)
    (isProbabilityMeasure_kestenMcKayMeasureENat hq) (ae_mem_Icc_kestenMcKayMeasureENat hq)

/-- Unified orthogonality of Serre–Chebyshev polynomials $\{X_{r,q}\}_{r \in \mathbb{N}}$ with
respect to $\mu_q$ for all $q \in \mathbb{N}^+ \cup \{\infty\}$ (`Lemma \ref{lemma:orthogonal}`,
eq. `\eqref{orthogonalrelation}`). -/
theorem integral_serreChebyshev_mul_kestenMcKayMeasureENat {q : ℕ∞} (hq : q ≠ 0) (m n : ℕ) :
    ∫ x, (Polynomial.serreChebyshev ℝ q m).eval x *
        (Polynomial.serreChebyshev ℝ q n).eval x ∂kestenMcKayMeasureENat q =
      if m = n then (if m = 0 then 1 else 1 + Polynomial.serreParamInv ℝ q) else 0 := by
  induction q using ENat.recTopCoe with
  | top =>
    rw [kestenMcKayMeasureENat_top, integral_serreChebyshev_top_mul_kestenMcKaySemicircleMeasure,
      Polynomial.serreParamInv_top, add_zero]
    by_cases hmn : m = n <;> simp [hmn]
  | coe k =>
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hq (by simp [h0])
    rw [kestenMcKayMeasureENat_natCast, integral_serreChebyshev_mul_kestenMcKayMeasure hk m n,
      Polynomial.serreParamInv_natCast]
    by_cases hmn : m = n <;> simp [hmn, Ne.symm]

/-- $L^2(\mathbb{R}, \mu_q)$-inner-product orthogonality of `{X_{r,q}}` for all
$q \in \mathbb{N}^+ \cup \{\infty\}$ (`Lemma \ref{lemma:orthogonal}`). -/
theorem inner_polyToKestenMcKayENatLp_serreChebyshev {q : ℕ∞} (hq : q ≠ 0) (m n : ℕ) :
    ⟪polyToKestenMcKayENatLp q hq (Polynomial.serreChebyshev ℝ q m),
        polyToKestenMcKayENatLp q hq (Polynomial.serreChebyshev ℝ q n)⟫_ℝ =
      if m = n then (if m = 0 then 1 else 1 + Polynomial.serreParamInv ℝ q) else 0 := by
  have : IsProbabilityMeasure (kestenMcKayMeasureENat q) :=
    isProbabilityMeasure_kestenMcKayMeasureENat hq
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x : ℝ ↦
      ⟪(polyToKestenMcKayENatLp q hq (Polynomial.serreChebyshev ℝ q m) : ℝ → ℝ) x,
        (polyToKestenMcKayENatLp q hq (Polynomial.serreChebyshev ℝ q n) : ℝ → ℝ) x⟫_ℝ) =ᵐ[
      kestenMcKayMeasureENat q] fun x : ℝ ↦
        (Polynomial.serreChebyshev ℝ q m).eval x * (Polynomial.serreChebyshev ℝ q n).eval x := by
    filter_upwards [polyToKestenMcKayENatLp_coeFn hq (Polynomial.serreChebyshev ℝ q m),
      polyToKestenMcKayENatLp_coeFn hq (Polynomial.serreChebyshev ℝ q n)] with x hm hn
    rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  exact integral_serreChebyshev_mul_kestenMcKayMeasureENat hq m n

/-- Unified completeness of $\{X_{r,q}\}_{r \in \mathbb{N}}$ in $L^2(\mathbb{R}, \mu_q)$ for all
$q \in \mathbb{N}^+ \cup \{\infty\}$ (`Lemma \ref{lemma:orthogonal}`). -/
theorem dense_span_serreChebyshev_kestenMcKayENatLp {q : ℕ∞} (hq : q ≠ 0) :
    Dense (Submodule.span ℝ (Set.range fun r : ℕ ↦
      polyToKestenMcKayENatLp q hq (Polynomial.serreChebyshev ℝ q r)) :
      Set (Lp ℝ 2 (kestenMcKayMeasureENat q))) := by
  have hsub : Set.range (polyToKestenMcKayENatLp q hq) ⊆
      (Submodule.span ℝ (Set.range fun r : ℕ ↦
        polyToKestenMcKayENatLp q hq (Polynomial.serreChebyshev ℝ q r)) :
        Set (Lp ℝ 2 (kestenMcKayMeasureENat q))) := by
    rintro _ ⟨P, rfl⟩
    rw [Polynomial.eq_sum_serreChebyshev ℝ q P, map_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  exact (denseRange_polyToKestenMcKayENatLp hq).mono hsub

/-- **Lemma 2.8**: for every $q \in \mathbb{N}^+ \cup \{\infty\}$
(with $1/\infty = 0$ and $\mu_\infty$ the semicircle law), the Serre–Chebyshev polynomials
$\{X_{r,q}\}_{r \in \mathbb{N}}$ satisfy the orthogonality relation `\eqref{orthogonalrelation}`
and span a dense subspace of $L^2(\mathbb{R}, \mu_q)$. -/
theorem serreChebyshev_orthogonal_and_dense_kestenMcKayLp {q : ℕ∞} (hq : q ≠ 0) :
    (∀ m n : ℕ,
      ∫ x, (Polynomial.serreChebyshev ℝ q m).eval x *
          (Polynomial.serreChebyshev ℝ q n).eval x ∂kestenMcKayMeasureENat q =
        if m = n then (if m = 0 then 1 else 1 + Polynomial.serreParamInv ℝ q) else 0) ∧
      Dense (Submodule.span ℝ (Set.range fun r : ℕ ↦
        polyToKestenMcKayENatLp q hq (Polynomial.serreChebyshev ℝ q r)) :
        Set (Lp ℝ 2 (kestenMcKayMeasureENat q))) :=
  ⟨integral_serreChebyshev_mul_kestenMcKayMeasureENat hq,
    dense_span_serreChebyshev_kestenMcKayENatLp hq⟩

end Papers.arxiv_2406_17505

