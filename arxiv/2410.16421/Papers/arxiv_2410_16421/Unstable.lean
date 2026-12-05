/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2410_16421.Decomposition
public import Papers.arxiv_2410_16421.Perron
public import Papers.arxiv_2410_16421.ScalarBigO
public import Papers.arxiv_2410_16421.ScalarExact
public import Papers.arxiv_2410_16421.VectorReps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unstable Linear Equations with Large Perturbations

Maximal dominant algebraic multiplicity and exact $\limsup \in (0, \infty)$ characterisations for
unstable linear ODEs $x'(t) = A x(t) + F(t)$ ($\alpha(A) \ge 0$) forced by dominant smooth weights
with $\lim_{t \to \infty} \gamma'(t) / \gamma(t) = \beta > \alpha(A)$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».dominantEigenvalueMultiplicities`,
  `Papers.«arxiv-2410.16421».maximalDominantMultiplicity`,
  `Papers.«arxiv-2410.16421».one_le_maximalDominantMultiplicity`.
- `Papers.«arxiv-2410.16421».unstable_large_pert`,
  `Papers.«arxiv-2410.16421».unstable_large_pert_forall`,
  `Papers.«arxiv-2410.16421».exists_unstable_large_pert_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{eq.nA}`: `dominantEigenvalueMultiplicities`, `maximalDominantMultiplicity`,
  `one_le_maximalDominantMultiplicity`.
- `\label{thm.unstablelargepert}` (`\label{eq.gammalebeta}`): `unstable_large_pert`,
  `unstable_large_pert_forall`, `exists_unstable_large_pert_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_16421

/-! ### 1. Maximal Algebraic Multiplicity of Dominant Eigenvalues -/

/-- Set of algebraic multiplicities of dominant eigenvalues $\lambda \in \sigma(A)$ with
$\Re(\lambda) = \alpha(A)$. -/
noncomputable def dominantEigenvalueMultiplicities {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : Finset ℕ := by
  classical
  let p : Polynomial ℂ := A.charpoly.map (algebraMap ℝ ℂ)
  exact (p.roots.toFinset.filter (fun z : ℂ ↦ z.re = A.spectralAbscissa)).image
    (fun z ↦ p.roots.count z)

/-- Membership characterisation of `dominantEigenvalueMultiplicities`. -/
lemma mem_dominantEigenvalueMultiplicities_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) :
    m ∈ dominantEigenvalueMultiplicities A ↔
      ∃ z : ℂ, Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) z ∧
        z.re = A.spectralAbscissa ∧
        (A.charpoly.map (algebraMap ℝ ℂ)).roots.count z = m := by
  classical
  have hp_ne : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero
  simp only [dominantEigenvalueMultiplicities, Finset.mem_image, Finset.mem_filter,
    Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
  exact ⟨fun ⟨z, ⟨h1, h2⟩, h3⟩ ↦ ⟨z, h1, h2, h3⟩, fun ⟨z, h1, h2, h3⟩ ↦ ⟨z, ⟨h1, h2⟩, h3⟩⟩

/-- Maximal algebraic multiplicity $n(A) = \max\{\mu_A(\lambda) : \lambda \in \sigma(A),\,
\Re(\lambda) = \alpha(A)\}$. -/
noncomputable def maximalDominantMultiplicity {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℕ :=
  (dominantEigenvalueMultiplicities A).sup id

/-- Definitional unfolding of `maximalDominantMultiplicity`. -/
lemma maximalDominantMultiplicity_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    maximalDominantMultiplicity A = (dominantEigenvalueMultiplicities A).sup id := rfl

/-- For $d \ge 1$, every real $d \times d$ matrix has $n(A) \ge 1$. -/
theorem one_le_maximalDominantMultiplicity {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ maximalDominantMultiplicity A := by
  obtain ⟨z, hz_spec, hz_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
  have hz_root : Polynomial.IsRoot (A.charpoly.map (algebraMap ℝ ℂ)) z := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A z).mp hz_spec
  have hp_ne : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero
  have hcount : 1 ≤ (A.charpoly.map (algebraMap ℝ ℂ)).roots.count z :=
    Multiset.count_pos.mpr ((Polynomial.mem_roots hp_ne).mpr hz_root)
  rw [maximalDominantMultiplicity_def]
  exact hcount.trans (Finset.le_sup (f := id)
    ((mem_dominantEigenvalueMultiplicities_iff A _).mpr ⟨z, hz_root, hz_re, rfl⟩))

/-! ### 2. Elementary Log-Derivative Integral Bounds -/

section LogDerivBounds

private lemma exists_pos_coe_add_lt_of_coe_lt {r : ℝ} {β : EReal} (h : (r : EReal) < β) :
    ∃ η > 0, ((r + η : ℝ) : EReal) < β := by
  cases β with
  | bot => exact absurd h not_lt_bot
  | coe b =>
    have hrb := EReal.coe_lt_coe_iff.mp h
    exact ⟨(b - r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩

private lemma integral_exp_neg_mul_sub_le {η a t : ℝ} (hη : 0 < η) :
    ∫ s in a..t, Real.exp (-η * (t - s)) ≤ η⁻¹ := by
  have hcont : Continuous fun s ↦ Real.exp (-η * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hderiv : ∀ s ∈ uIcc a t,
      HasDerivAt (fun r ↦ η⁻¹ * Real.exp (-η * (t - r))) (Real.exp (-η * (t - s))) s :=
    fun s _ ↦ by
      have hd : HasDerivAt (fun r ↦ -η * (t - r)) η s :=
        (((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).const_mul (-η)).congr_deriv (by ring)
      exact (hd.exp.const_mul η⁻¹).congr_deriv (by field_simp [hη.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a t)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith [show 0 ≤ η⁻¹ * Real.exp (-η * (t - a)) by positivity]

private lemma log_deriv_lower_core {ψ : ℝ → ℝ} {T₁ η : ℝ} (hT₁ : 0 ≤ T₁) (hη : 0 < η)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ t ≥ 0, 0 < ψ t)
    (hψ_diff : ∀ t > T₁, DifferentiableAt ℝ ψ t)
    (hψ_deriv : ∀ t > T₁, η * ψ t ≤ deriv ψ t) :
    (∀ s t : ℝ, T₁ ≤ s → s ≤ t → ψ s ≤ ψ t * Real.exp (-η * (t - s))) ∧
      Tendsto ψ atTop atTop ∧
      (∃ B > 0, ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, ψ s ≤ B * ψ t) := by
  let g : ℝ → ℝ := fun s ↦ Real.log (ψ s) - η * s
  have hg_mono : MonotoneOn g (Ici T₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T₁)
      (((hψ_cont.mono (Ici_subset_Ici.mpr hT₁)).log fun s hs ↦
        (hψ_pos s (hT₁.trans hs)).ne').sub (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (((Real.hasDerivAt_log (hψ_pos s (hT₁.trans hs.le)).ne').comp s
          (hψ_diff s hs).hasDerivAt).differentiableAt.sub
          ((hasDerivAt_id s).const_mul η).differentiableAt).differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs; have hψs := hψ_pos s (hT₁.trans hs.le)
        have hd_log : HasDerivAt (fun r ↦ Real.log (ψ r)) (deriv ψ s / ψ s) s := by
          have hd := (Real.hasDerivAt_log hψs.ne').comp s (hψ_diff s hs).hasDerivAt
          rwa [inv_mul_eq_div] at hd
        have hd_g : HasDerivAt g (deriv ψ s / ψ s - η) s :=
          hd_log.sub (((hasDerivAt_id s).const_mul η).congr_deriv (mul_one η))
        rw [hd_g.deriv, sub_nonneg, le_div_iff₀ hψs]; exact hψ_deriv s hs)
  have hle_exp : ∀ s t : ℝ, T₁ ≤ s → s ≤ t → ψ s ≤ ψ t * Real.exp (-η * (t - s)) := by
    intro s t hs hst; have hgm := hg_mono hs (hs.trans hst) hst
    have hexp := Real.exp_le_exp.mpr (show Real.log (ψ s) ≤ Real.log (ψ t) - η * (t - s) by
      dsimp only [g] at hgm; linarith)
    rw [Real.exp_log (hψ_pos s (hT₁.trans hs)), Real.exp_sub,
      Real.exp_log (hψ_pos t (hT₁.trans (hs.trans hst))), div_eq_mul_inv, ← Real.exp_neg] at hexp
    rwa [show -η * (t - s) = -(η * (t - s)) by ring]
  have htend : Tendsto ψ atTop atTop := by
    have hsub : Tendsto (fun t : ℝ ↦ t - T₁) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + T₁, fun _ ht ↦ by linarith⟩
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop T₁).mono fun t ht ↦ ?_)
      ((Real.tendsto_exp_atTop.comp (hsub.const_mul_atTop hη)).const_mul_atTop (hψ_pos T₁ hT₁))
    have h := mul_le_mul_of_nonneg_right (hle_exp T₁ t le_rfl ht) (Real.exp_pos (η * (t - T₁))).le
    rwa [mul_assoc, ← Real.exp_add, show -η * (t - T₁) + η * (t - T₁) = 0 by ring,
      Real.exp_zero, mul_one] at h
  refine ⟨hle_exp, htend, ?_⟩
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₁⟩
    (((continuousOn_primitive_Ici hψ_cont).mono Icc_subset_Ici_self).div
      (hψ_cont.mono Icc_subset_Ici_self) fun t ht ↦ (hψ_pos t ht.1).ne')
  let B₀ := max ((∫ s in (0 : ℝ)..t₀, ψ s) / ψ t₀) 0
  let C₀ := ∫ s in (0 : ℝ)..T₁, ψ s
  have hC₀_nn : 0 ≤ C₀ := intervalIntegral.integral_nonneg hT₁ fun s hs ↦ (hψ_pos s hs.1).le
  let B₁ := C₀ / ψ T₁ + η⁻¹
  refine ⟨max B₀ B₁ + 1, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t T₁ with htT₁ | hT₁t
  · exact ((div_le_iff₀ (hψ_pos t ht)).mp ((ht₀_max ⟨ht, htT₁⟩).trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right ((le_max_left B₀ B₁).trans (by linarith)) (hψ_pos t ht).le)
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Ici hψ_cont le_rfl hT₁)
      (intervalIntegrable_of_continuousOn_Ici hψ_cont hT₁ ht)
    have hce : Continuous fun s ↦ Real.exp (-η * (t - s)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hm : ∫ s in T₁..t, ψ s ≤ ψ t * ∫ s in T₁..t, Real.exp (-η * (t - s)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hT₁t.le
        (intervalIntegrable_of_continuousOn_Ici hψ_cont hT₁ ht)
        ((hce.intervalIntegrable T₁ t).const_mul (ψ t)) fun s hs ↦ hle_exp s t hs.1 hs.2
    have htail := hm.trans ((mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_le hη)
      (hψ_pos t ht).le).trans_eq (mul_comm _ _))
    have hψT₁_le : ψ T₁ ≤ ψ t := (hle_exp T₁ t le_rfl hT₁t.le).trans
      (mul_le_of_le_one_right (hψ_pos t ht).le (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hC₀_le : C₀ ≤ (C₀ / ψ T₁) * ψ t := by
      calc C₀ = (C₀ / ψ T₁) * ψ T₁ := by field_simp [(hψ_pos T₁ hT₁).ne']
        _ ≤ (C₀ / ψ T₁) * ψ t :=
            mul_le_mul_of_nonneg_left hψT₁_le (div_nonneg hC₀_nn (hψ_pos T₁ hT₁).le)
    have hsum : ∫ s in (0 : ℝ)..t, ψ s ≤ B₁ * ψ t := by rw [← hsplit]; dsimp only [B₁]; linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right ((le_max_right B₀ B₁).trans (by linarith))
      (hψ_pos t ht).le)

private lemma log_deriv_lower_littleO_integral {ψ u : ℝ → ℝ} {T₁ η : ℝ} (hT₁ : 0 ≤ T₁)
    (hη : 0 < η) (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ t ≥ 0, 0 < ψ t)
    (hψ_diff : ∀ t > T₁, DifferentiableAt ℝ ψ t)
    (hψ_deriv : ∀ t > T₁, η * ψ t ≤ deriv ψ t)
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nn : ∀ t ≥ 0, 0 ≤ u t)
    (hu_o : Tendsto (fun t ↦ u t / ψ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, u s) / ψ t) atTop (𝓝 0) := by
  obtain ⟨hle_exp, htend, _⟩ := log_deriv_lower_core hT₁ hη hψ_cont hψ_pos hψ_diff hψ_deriv
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := ε * η / 2; have hδ : 0 < δ := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hu_o δ hδ
  let T₂ := max T₀ T₁; have hT₂0 : 0 ≤ T₂ := hT₁.trans (le_max_right _ _)
  let I₀ := ∫ s in (0 : ℝ)..T₂, u s
  have hI₀_nn : 0 ≤ I₀ := intervalIntegral.integral_nonneg hT₂0 fun s hs ↦ hu_nn s hs.1
  obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp (by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp htend).const_mul I₀ :
      Tendsto (fun t ↦ I₀ / ψ t) atTop (𝓝 0)) (ε / 2) (half_pos hε)
  refine ⟨max T₂ T₃, fun t ht ↦ ?_⟩
  have htT₂ : T₂ ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := hT₂0.trans htT₂; have hψt := hψ_pos t ht0
  have hint_u2 := intervalIntegrable_of_continuousOn_Ici hu_cont hT₂0 ht0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hu_cont le_rfl hT₂0) hint_u2
  have hce : Continuous fun s ↦ Real.exp (-η * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have h1 : ∫ s in T₂..t, u s ≤ (δ * ψ t) * ∫ s in T₂..t, Real.exp (-η * (t - s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on htT₂ hint_u2
      ((hce.intervalIntegrable T₂ t).const_mul _) fun s hs ↦ ?_
    have hψs := hψ_pos s (hT₂0.trans hs.1); have hdist := hT₀ s ((le_max_left T₀ T₁).trans hs.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hu_nn s (hT₂0.trans hs.1)) hψs.le)]
      at hdist
    exact ((div_le_iff₀ hψs).mp hdist.le).trans ((mul_le_mul_of_nonneg_left
      (hle_exp s t ((le_max_right T₀ T₁).trans hs.1) hs.2) hδ.le).trans_eq (by ring))
  have htail_le : ∫ s in T₂..t, u s ≤ (ε / 2) * ψ t :=
    (h1.trans (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_le hη)
      (by positivity))).trans_eq (by dsimp only [δ]; field_simp [hη.ne'])
  have hhead_lt := hT₃ t ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hI₀_nn hψt.le)] at hhead_lt
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, u s :=
    intervalIntegral.integral_nonneg ht0 fun s hs ↦ hu_nn s hs.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hint_nn hψt.le), ← hsplit, add_div]
  linarith [(div_le_iff₀ hψt).mpr htail_le]

private lemma isLittleO_iff_tendsto_norm_div_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) :
    (g =o[atTop] γ) ↔ Tendsto (fun t ↦ ‖g t‖ / γ t) atTop (𝓝 0) := by
  rw [Asymptotics.isLittleO_iff, Metric.tendsto_atTop]
  refine ⟨fun ho ε hε ↦ ?_, fun hlim c hc ↦ ?_⟩
  · obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and (ho (half_pos hε)))
    refine ⟨T, fun t ht ↦ ?_⟩
    have hγt := hγ_pos t (hT t ht).1; have hle := (hT t ht).2
    rw [Real.norm_of_nonneg hγt.le] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hγt.le)]
    exact ((div_le_iff₀ hγt).mpr hle).trans_lt (half_lt_self hε)
  · obtain ⟨T, hT⟩ := hlim c hc
    refine (eventually_ge_atTop (max T 0)).mono fun t ht ↦ ?_
    have hγt := hγ_pos t ((le_max_right _ _).trans ht); have h0 := hT t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hγt.le)] at h0
    rw [Real.norm_of_nonneg hγt.le]; exact (div_le_iff₀ hγt).mp h0.le

private lemma exp_neg_mul_weight_props {γ : ℝ → ℝ} {r : ℝ} {β : EReal}
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hrβ : (r : EReal) < β) :
    ∃ η > 0, ∃ T₁ ≥ 0,
      let ψ : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * γ t
      ContinuousOn ψ (Ici 0) ∧ (∀ t ≥ 0, 0 < ψ t) ∧
        (∀ t > T₁, DifferentiableAt ℝ ψ t) ∧ (∀ t > T₁, η * ψ t ≤ deriv ψ t) := by
  obtain ⟨η, hη, hrη⟩ := exists_pos_coe_add_lt_of_coe_lt hrβ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hβ_lim.eventually (Ioi_mem_nhds hrη))
  refine ⟨η, hη, max T₀ 1, by linarith [le_max_right T₀ 1],
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hγ_c1.continuousOn,
    fun t ht ↦ mul_pos (Real.exp_pos _) (hγ_pos t ht), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht0 : 0 < t := by linarith [le_max_right T₀ 1]
    exact ((hasDerivAt_id t).const_mul (-r)).exp.differentiableAt.mul
      ((hγ_c1.differentiableOn one_ne_zero t ht0.le).differentiableAt (Ici_mem_nhds ht0))
  · have ht0 : 0 < t := by linarith [le_max_right T₀ 1]
    have hdγ := ((hγ_c1.differentiableOn one_ne_zero t ht0.le).differentiableAt
      (Ici_mem_nhds ht0)).hasDerivAt
    have hde : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t :=
      (((hasDerivAt_id t).const_mul (-r)).exp).congr_deriv (by simp only [id_eq]; ring)
    have hdp : HasDerivAt (fun s ↦ Real.exp (-r * s) * γ s)
        (-r * Real.exp (-r * t) * γ t + Real.exp (-r * t) * deriv γ t) t := hde.mul hdγ
    have hlt := EReal.coe_lt_coe_iff.mp (hT₀ t ((le_max_left _ _).trans ht.le))
    have hle_mul := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (hγ_pos t ht0.le)).mp hlt.le) (Real.exp_pos (-r * t)).le
    rw [hdp.deriv]; linarith

private lemma log_deriv_exp_neg_bounds {γ : ℝ → ℝ} {r : ℝ} {β : EReal}
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hrβ : (r : EReal) < β) :
    Tendsto (fun t ↦ Real.exp (r * t) / γ t) atTop (𝓝 0) ∧
      ∃ B > 0, ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * γ s ≤ B * γ t := by
  obtain ⟨η, hη, T₁, hT₁, hc, hp, hd, hdv⟩ :=
    exp_neg_mul_weight_props hγ_pos hγ_c1 hβ_lim hrβ
  obtain ⟨_, htend, B, hB, hB_le⟩ := log_deriv_lower_core hT₁ hη hc hp hd hdv
  refine ⟨(tendsto_inv_atTop_zero.comp htend).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦
      by dsimp only [Function.comp_apply]; rw [mul_inv, neg_mul, Real.exp_neg, inv_inv,
        div_eq_mul_inv]),
    B, hB, fun t ht ↦ ?_⟩
  have hrw : (fun s ↦ Real.exp (r * (t - s)) * γ s) =
      fun s ↦ Real.exp (r * t) * (Real.exp (-r * s) * γ s) := by
    ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrw, intervalIntegral.integral_const_mul]
  calc Real.exp (r * t) * ∫ s in (0 : ℝ)..t, Real.exp (-r * s) * γ s
    _ ≤ Real.exp (r * t) * (B * (Real.exp (-r * t) * γ t)) :=
        mul_le_mul_of_nonneg_left (hB_le t ht) (Real.exp_pos _).le
    _ = B * ((Real.exp (r * t) * Real.exp (-r * t)) * γ t) := by ring
    _ = B * γ t := by
        rw [← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, one_mul]

private lemma log_deriv_exp_neg_integral_littleO {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ → ℝ} {r : ℝ} {β : EReal} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hrβ : (r : EReal) < β) {u : ℝ → E} (hu_cont : ContinuousOn u (Ici 0))
    (hu_o : u =o[atTop] γ) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖u s‖) / γ t)
      atTop (𝓝 0) := by
  obtain ⟨η, hη, T₁, hT₁, hc, hp, hd, hdv⟩ :=
    exp_neg_mul_weight_props hγ_pos hγ_c1 hβ_lim hrβ
  let v := fun s ↦ Real.exp (-r * s) * ‖u s‖
  have hv_o : Tendsto (fun t ↦ v t / (Real.exp (-r * t) * γ t)) atTop (𝓝 0) :=
    ((isLittleO_iff_tendsto_norm_div_zero hγ_pos).mp hu_o).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by
        dsimp only [v]; rw [mul_div_mul_left _ _ (Real.exp_pos _).ne'])
  refine (log_deriv_lower_littleO_integral (u := v) hT₁ hη hc hp hd hdv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hu_cont.norm)
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hv_o).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
  have hrw : (fun s ↦ Real.exp (r * (t - s)) * ‖u s‖) = fun s ↦ Real.exp (r * t) * v s := by
    ext s; dsimp only [v]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  dsimp only; rw [hrw, intervalIntegral.integral_const_mul, neg_mul, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']

end LogDerivBounds

/-! ### 3. Eventually-Monotone Weight Reduction and Vector Equivalences -/

section VectorReduction

private lemma eventually_monotoneOn_of_pos_lim_log_deriv {γ : ℝ → ℝ} {β : EReal}
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hβ_pos : (0 : EReal) < β) :
    ∃ T₀ > 0, MonotoneOn γ (Ici T₀) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hβ_lim.eventually (Ioi_mem_nhds hβ_pos))
  let T₀ := max T 1; have hT₀ : 0 < T₀ := by linarith [le_max_right T 1]
  refine ⟨T₀, hT₀, monotoneOn_of_deriv_nonneg (convex_Ici T₀)
    (hγ_c1.continuousOn.mono (Ici_subset_Ici.mpr hT₀.le))
    (by rw [interior_Ici]
        exact (hγ_c1.differentiableOn one_ne_zero).mono fun _ (ht : T₀ < _) ↦ hT₀.le.trans ht.le)
    (fun t ht ↦ ?_)⟩
  rw [interior_Ici] at ht
  exact (div_pos_iff_of_pos_right (hγ_pos t (hT₀.le.trans ht.le))).mp
    (EReal.coe_lt_coe_iff.mp (hT t ((le_max_left T 1).trans ht.le))) |>.le

private lemma nondec_tail_weight {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0)) {β : EReal}
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hβ_pos : (0 : EReal) < β) :
    ∃ γ_mon : ℝ → ℝ,
      IsNondecWeight γ_mon ∧ ContinuousOn γ_mon (Ici 0) ∧ γ_mon =ᶠ[atTop] γ := by
  obtain ⟨T₀, hT₀_pos, hγ_mono⟩ :=
    eventually_monotoneOn_of_pos_lim_log_deriv hγ_pos hγ_c1 hβ_lim hβ_pos
  refine ⟨fun t ↦ γ (max t T₀),
    ⟨fun t _ ↦ hγ_pos _ (hT₀_pos.le.trans (le_max_right t T₀)),
      fun a _ b _ hab ↦ hγ_mono (le_max_right a T₀) (le_max_right b T₀) (max_le_max hab le_rfl)⟩,
    hγ_c1.continuousOn.comp (continuous_id.max continuous_const).continuousOn
      (fun _ _ ↦ hT₀_pos.le.trans (le_max_right _ _)),
    (eventually_ge_atTop T₀).mono fun t ht ↦ by simp only [max_eq_left ht]⟩

private lemma norm_isBigO_iff_forall_nonneg_of_pos_cont {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hγ_cont : ContinuousOn γ (Ici 0)) (hγ_pos : ∀ t ≥ 0, 0 < γ t) :
    (g =O[atTop] γ) ↔ ∃ C > 0, ∀ t ≥ 0, ‖g t‖ ≤ C * γ t := by
  refine ⟨fun hgO ↦ ?_, fun ⟨C, hC, hbd⟩ ↦
    Asymptotics.isBigO_iff'.mpr ⟨C, hC, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_⟩⟩
  · obtain ⟨c, hc, hev⟩ := Asymptotics.isBigO_iff'.mp hgO
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr (le_max_right T₀ 0)⟩ (hg.norm.mono Icc_subset_Ici_self)
    obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr (le_max_right T₀ 0)⟩ (hγ_cont.mono Icc_subset_Ici_self)
    have hm₀_pos := hγ_pos m₀ hm₀_mem.1
    refine ⟨max c (‖g t₀‖ / γ m₀), lt_max_of_lt_left hc, fun t ht ↦ ?_⟩
    rcases le_total t (max T₀ 0) with htT | hTt
    · calc ‖g t‖ ≤ ‖g t₀‖ := ht₀_max ⟨ht, htT⟩
        _ = (‖g t₀‖ / γ m₀) * γ m₀ := by field_simp [hm₀_pos.ne']
        _ ≤ max c (‖g t₀‖ / γ m₀) * γ t :=
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hm₀_pos.le).trans
              (mul_le_mul_of_nonneg_left (hm₀_min ⟨ht, htT⟩) (lt_max_of_lt_left hc).le)
    · have hbd := hT₀ t ((le_max_left T₀ 0).trans hTt)
      rw [Real.norm_of_nonneg (hγ_pos t ht).le] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγ_pos t ht).le)
  · rw [Real.norm_of_nonneg (hγ_pos t ht).le]; exact hbd t ht

private lemma isBigO_euclidean_iff_coord {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → ℝ} :
    (g =O[atTop] γ) ↔ ∀ i : Fin d, (fun t ↦ (g t).ofLp i) =O[atTop] γ := by
  refine ⟨fun hgO i ↦ ?_, fun hcoord ↦ ?_⟩
  · obtain ⟨c, hev⟩ := Asymptotics.isBigO_iff.mp hgO
    exact Asymptotics.isBigO_iff.mpr ⟨c, hev.mono fun t ht ↦
      (by rw [Real.norm_eq_abs]; exact (coord_abs_le_norm_euclidean (g t) i).trans ht)⟩
  · choose c hc using fun i ↦ Asymptotics.isBigO_iff.mp (hcoord i)
    refine Asymptotics.isBigO_iff.mpr ⟨∑ i : Fin d, c i, (eventually_all.mpr fun i ↦
      (hc i).mono fun t ht ↦ by simpa only [Real.norm_eq_abs] using ht).mono fun t ht ↦ ?_⟩
    exact (norm_euclidean_le_sum_abs (g t)).trans
      ((Finset.sum_le_sum fun i _ ↦ ht i).trans_eq (Finset.sum_mul _ _ _).symm)

private lemma isLittleO_euclidean_iff_coord {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → ℝ} :
    (g =o[atTop] γ) ↔ ∀ i : Fin d, (fun t ↦ (g t).ofLp i) =o[atTop] γ := by
  refine ⟨fun hgo i ↦ Asymptotics.isLittleO_iff.mpr fun c hc ↦
      (Asymptotics.isLittleO_iff.mp hgo hc).mono fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact (coord_abs_le_norm_euclidean (g t) i).trans ht,
    fun hcoord ↦ Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
  have hc' : 0 < c / ((d : ℝ) + 1) := by positivity
  refine (eventually_all.mpr fun i ↦ (Asymptotics.isLittleO_iff.mp (hcoord i) hc').mono
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using ht).mono fun t ht ↦ ?_
  have hdiv : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc ‖g t‖ ≤ ∑ i : Fin d, |(g t).ofLp i| := norm_euclidean_le_sum_abs (g t)
    _ ≤ ∑ _i : Fin d, (c / ((d : ℝ) + 1)) * ‖γ t‖ := Finset.sum_le_sum fun i _ ↦ ht i
    _ = ((d : ℝ) / ((d : ℝ) + 1)) * (c * ‖γ t‖) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (c * ‖γ t‖) := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hc.le (norm_nonneg _))
    _ = c * ‖γ t‖ := one_mul _

private lemma exists_max_norm_movingAvg_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} (hF : ContinuousOn F (Ici 0)) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici 0)) (hw_pos : ∀ t ≥ 0, 0 < w t)
    {Δ T : ℝ} (hΔ : 0 ≤ Δ) (hT : 0 ≤ T) :
    ∃ M : ℝ, ∀ θ ∈ Icc 0 Δ, ∀ t ∈ Icc 0 T, ‖movingAvg F θ t‖ / w t ≤ M := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖movingAvg F p.1 p.2‖ / w p.2)
      (Icc 0 Δ ×ˢ Icc 0 T) :=
    ((continuousOn_movingAvg hF).mono
      (prod_mono Icc_subset_Ici_self Icc_subset_Ici_self)).norm.div
      (hw_cont.comp continuousOn_snd fun _ (hp : _ ∈ Icc (0 : ℝ) Δ ×ˢ Icc (0 : ℝ) T) ↦ hp.2.1)
      fun _ (hp : _ ∈ Icc (0 : ℝ) Δ ×ˢ Icc (0 : ℝ) T) ↦ (hw_pos _ hp.2.1).ne'
  obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨left_mem_Icc.mpr hΔ, left_mem_Icc.mpr hT⟩⟩ hcont
  exact ⟨‖movingAvg F p₀.1 p₀.2‖ / w p₀.2, fun θ hθ t ht ↦ hp₀_max (Set.mk_mem_prod hθ ht)⟩

/-- If `0 ≤ θ` and `0 < limsup (‖movingAvg f θ t‖ / γ t)`, then `0 < θ`. -/
lemma pos_of_pos_limsup_norm_movingAvg_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {γ : ℝ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hpos : 0 < Filter.limsup (fun t ↦ ‖movingAvg f θ t‖ / γ t) atTop) : 0 < θ := by
  rcases hθ.eq_or_lt with rfl | hlt
  · exfalso
    have heq : (fun t ↦ ‖movingAvg f 0 t‖ / γ t) =ᶠ[atTop] (fun _ ↦ (0 : ℝ)) :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [movingAvg_zero f ht]
    rw [Filter.limsup_congr heq, Filter.limsup_const] at hpos; exact lt_irrefl 0 hpos
  · exact hlt

private lemma vector_unitSol_isBigO_iff {d : ℕ} {F y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F (Ici 0)) (hy : IsVectorUnitSol F y) {γ : ℝ → ℝ}
    (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
      y =O[atTop] γ := by
  constructor
  · rintro ⟨Δ, hΔ, K, hK, hbd⟩
    refine isBigO_euclidean_iff_coord.mpr fun i ↦
      (fthetay_monotone_iff_isBigO (continuousOn_coord_euclidean hF i)
        ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ).mp
        ⟨Δ, hΔ, K, hK, fun θ hθ t ht ↦ ?_⟩
    rw [← movingAvg_coord_euclidean hF ht i]
    exact (coord_abs_le_norm_euclidean (movingAvg F θ t) i).trans (hbd θ hθ t ht)
  · intro hyO
    choose K hK_pos hK_bd using fun i ↦
      (fthetay_monotone_forall_iff_isBigO (continuousOn_coord_euclidean hF i)
        ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ).mpr
        (isBigO_euclidean_iff_coord.mp hyO i) 1 one_pos
    refine ⟨1, one_pos, (∑ i : Fin d, K i) + 1,
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hK_pos i).le) one_pos,
      fun θ hθ t ht ↦ ?_⟩
    calc ‖movingAvg F θ t‖ ≤ ∑ i : Fin d, |(movingAvg F θ t).ofLp i| :=
          norm_euclidean_le_sum_abs _
      _ = ∑ i : Fin d, |movingAvg (fun s ↦ (F s).ofLp i) θ t| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [movingAvg_coord_euclidean hF ht i]
      _ ≤ ∑ i : Fin d, K i * γ t := Finset.sum_le_sum fun i _ ↦ hK_bd i θ hθ t ht
      _ ≤ ((∑ i : Fin d, K i) + 1) * γ t := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hγ.pos ht).le

private lemma vector_unitSol_isLittleO_iff {d : ℕ} {F y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F (Ici 0)) (hy : IsVectorUnitSol F y) {γ : ℝ → ℝ}
    (hγ : IsNondecWeight γ) :
    (∀ θ > 0, (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ) ↔ y =o[atTop] γ := by
  rw [isLittleO_euclidean_iff_coord]
  have hiff : ∀ i : Fin d,
      (∀ θ > 0, Tendsto (fun t ↦ (∫ s in (t - θ)..t, (F s).ofLp i) / γ t) atTop (𝓝 0)) ↔
        (fun t ↦ (y t).ofLp i) =o[atTop] γ := fun i ↦
    fthetay_monotone_littleO_forall_pos_iff (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ
  simp_rw [← hiff]
  have heq_coord : ∀ i θ, 0 < θ →
      (fun t ↦ ‖(∫ s in (t - θ)..t, F s).ofLp i‖ / γ t) =ᶠ[atTop]
        (fun t ↦ ‖(∫ s in (t - θ)..t, (F s).ofLp i) / γ t‖) :=
    fun i θ hθ ↦ (eventually_ge_atTop θ).mono fun t ht ↦ by
      have hint := intervalIntegrable_of_continuousOn_Ici hF (sub_nonneg.mpr ht) (hθ.le.trans ht)
      have heq := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint
      change ∫ s in (t - θ)..t, (F s).ofLp i = (∫ s in (t - θ)..t, F s).ofLp i at heq
      simp only [Real.norm_eq_abs, abs_div, abs_of_pos (hγ.pos (hθ.le.trans ht)), heq]
  refine ⟨fun h i θ hθ ↦ tendsto_zero_iff_norm_tendsto_zero.mpr
      (((isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mp
        (isLittleO_euclidean_iff_coord.mp (h θ hθ) i)).congr' (heq_coord i θ hθ)),
    fun h θ hθ ↦ isLittleO_euclidean_iff_coord.mpr fun i ↦
      (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr
        ((tendsto_zero_iff_norm_tendsto_zero.mp (h i θ hθ)).congr'
          (heq_coord i θ hθ).symm)⟩

private lemma isBigO_of_isBoundedUnder_norm_div {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖g t‖ / γ t)) :
    g =O[atTop] γ := by
  obtain ⟨M, hM⟩ := hbdd
  refine (Asymptotics.isBigO_iff_isBoundedUnder_le_div
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hγ_pos _ ht).ne')).mpr
    ⟨M, ((eventually_ge_atTop (0 : ℝ)).and hM).mono fun t ⟨ht, hm⟩ ↦ ?_⟩
  simpa only [Real.norm_of_nonneg (hγ_pos t ht).le] using hm

private lemma hasExactLimsup_div_of_isBigO {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (hγ_cont : ContinuousOn γ (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hgO : g =O[atTop] γ) (hnt : ¬ g =o[atTop] γ) :
    HasExactLimsup (fun t ↦ ‖g t‖ / γ t) := by
  obtain ⟨M, _, hbd⟩ := (norm_isBigO_iff_forall_nonneg_of_pos_cont hg hγ_cont hγ_pos).mp hgO
  exact hasExactLimsup_of_bdd_not_tendsto_zero
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ_pos t ht).le)
    ⟨M, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (div_le_iff₀ (hγ_pos t ht)).mpr (hbd t ht)⟩
    fun htend ↦ hnt ((isLittleO_iff_tendsto_norm_div_zero hγ_pos).mpr htend)

end VectorReduction

/-! ### 4. Unstable Equations with Large Perturbations (`thm.unstablelargepert`) -/

section MainTheorem

private lemma norm_integral_clm_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E →L[ℝ] E} (hΦ : Continuous Φ) (L : E →L[ℝ] E) {u : ℝ → E}
    (hu : ContinuousOn u (Ici 0)) {K r t : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hbd : ∀ τ ≥ 0, ‖Φ τ‖ ≤ K * Real.exp (r * τ)) :
    ‖∫ s in (0 : ℝ)..t, Φ (t - s) (L (u s))‖ ≤
      (K * ‖L‖) * ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖u s‖ := by
  have hΦc : ContinuousOn (fun s ↦ Φ (t - s)) (Ici 0) :=
    (hΦ.comp (continuous_const.sub continuous_id)).continuousOn
  have hexp_c : ContinuousOn (fun s ↦ Real.exp (r * (t - s))) (Ici 0) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  calc ‖∫ s in (0 : ℝ)..t, Φ (t - s) (L (u s))‖
    _ ≤ ∫ s in (0 : ℝ)..t, ‖Φ (t - s) (L (u s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, (K * ‖L‖) * (Real.exp (r * (t - s)) * ‖u s‖) :=
        intervalIntegral.integral_mono_on ht
          (intervalIntegrable_of_continuousOn_Ici
            (hΦc.clm_apply (L.continuous.comp_continuousOn hu)) le_rfl ht).norm
          ((intervalIntegrable_of_continuousOn_Ici
            (hexp_c.mul hu.norm) le_rfl ht).const_mul (K * ‖L‖))
          fun s hs ↦ ((ContinuousLinearMap.le_opNorm (Φ (t - s)) (L (u s))).trans (mul_le_mul
            (hbd (t - s) (sub_nonneg.mpr hs.2)) (ContinuousLinearMap.le_opNorm L (u s))
            (norm_nonneg _) (by positivity))).trans_eq (by ring)
    _ = (K * ‖L‖) * ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖u s‖ :=
        intervalIntegral.integral_const_mul _ _

private lemma norm_x_le_of_rep_y {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {K₂ r t : ℝ} (ht : 0 ≤ t) (hK₂ : 0 ≤ K₂)
    (hexp : ∀ s ≥ 0, ‖NormedSpace.exp (s • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤
      K₂ * Real.exp (r * s)) :
    let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    ‖x t‖ ≤ ‖y t‖ + (K₂ * ‖x 0‖) * Real.exp (r * t) +
      (K₂ * ‖opI + opB‖) * ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖y s‖ := by
  intro opB opI
  have hterm3 := norm_integral_clm_exp_le
    ((differentiable_exp_smul_const ℝ opB).continuous) (opI + opB) hy.2.continuousOn ht hK₂ hexp
  have hterm2 : ‖NormedSpace.exp (t • opB) (x 0)‖ ≤ (K₂ * ‖x 0‖) * Real.exp (r * t) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hexp t ht) (norm_nonneg _)).trans_eq (by ring))
  rw [decomposition_x_rep_y hx hy ht]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add le_rfl hterm2) hterm3)

private lemma isBigO_of_unitSol_isBigO {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    {β : EReal} (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hαβ : (A.spectralAbscissa : EReal) < β) (hyO : y =O[atTop] γ) :
    x =O[atTop] γ := by
  obtain ⟨ε, hε, hrβ⟩ := exists_pos_coe_add_lt_of_coe_lt hαβ
  set r : ℝ := A.spectralAbscissa + ε
  obtain ⟨K₂, hK₂, hexp_bd⟩ := exists_exp_spectralAbscissa_bound A hε
  obtain ⟨ha_lim, B, hB, hb_int⟩ := log_deriv_exp_neg_bounds hγ_pos hγ_c1 hβ_lim hrβ
  obtain ⟨L, hL, hy_bd⟩ :=
    (norm_isBigO_iff_forall_nonneg_of_pos_cont hy.2.continuousOn hγ_c1.continuousOn hγ_pos).mp hyO
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp ha_lim 1 one_pos
  refine Asymptotics.isBigO_iff.mpr ⟨L + K₂ * ‖x 0‖ + K₂ * ‖opI + opB‖ * L * B,
    ((eventually_ge_atTop (0 : ℝ)).and (eventually_ge_atTop (max T₁ 0))).mono fun t ⟨ht, h1⟩ ↦ ?_⟩
  have h0 := hT₁ t ((le_max_left _ _).trans h1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (hγ_pos t ht).le)]
    at h0
  have hexp_le : Real.exp (r * t) ≤ γ t := by
    simpa only [one_mul] using (div_le_iff₀ (hγ_pos t ht)).mp h0.le
  have hexp_c : ContinuousOn (fun s ↦ Real.exp (r * (t - s))) (Ici 0) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hint_mono : ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖y s‖ ≤ L * (B * γ t) :=
    calc ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * ‖y s‖
      _ ≤ ∫ s in (0 : ℝ)..t, L * (Real.exp (r * (t - s)) * γ s) :=
          intervalIntegral.integral_mono_on ht
            (intervalIntegrable_of_continuousOn_Ici (hexp_c.mul hy.2.continuousOn.norm) le_rfl ht)
            ((intervalIntegrable_of_continuousOn_Ici
              (hexp_c.mul hγ_c1.continuousOn) le_rfl ht).const_mul L)
            fun s hs ↦ (mul_le_mul_of_nonneg_left (hy_bd s hs.1) (Real.exp_pos _).le).trans_eq
              (by ring)
      _ = L * ∫ s in (0 : ℝ)..t, Real.exp (r * (t - s)) * γ s :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ L * (B * γ t) := mul_le_mul_of_nonneg_left (hb_int t ht) hL.le
  have hbase := norm_x_le_of_rep_y hx hy ht hK₂.le hexp_bd; dsimp only at hbase
  rw [Real.norm_of_nonneg (hγ_pos t ht).le]
  exact (hbase.trans (add_le_add (add_le_add (hy_bd t ht)
    (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
    (mul_le_mul_of_nonneg_left hint_mono (by positivity)))).trans_eq (by ring)

private lemma isLittleO_of_unitSol_isLittleO {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y)
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    {β : EReal} (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hαβ : (A.spectralAbscissa : EReal) < β) (hyo : y =o[atTop] γ) :
    x =o[atTop] γ := by
  obtain ⟨ε, hε, hrβ⟩ := exists_pos_coe_add_lt_of_coe_lt hαβ
  set r : ℝ := A.spectralAbscissa + ε
  obtain ⟨K₂, hK₂, hexp_bd⟩ := exists_exp_spectralAbscissa_bound A hε
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  refine (isLittleO_iff_tendsto_norm_div_zero hγ_pos).mpr (squeeze_zero'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ_pos t ht).le)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) (by
      simpa only [mul_zero, add_zero] using
        (((isLittleO_iff_tendsto_norm_div_zero hγ_pos).mp hyo).add
          ((log_deriv_exp_neg_bounds hγ_pos hγ_c1 hβ_lim hrβ).1.const_mul (K₂ * ‖x 0‖))).add
          ((log_deriv_exp_neg_integral_littleO hγ_pos hγ_c1 hβ_lim hrβ hy.2.continuousOn
            hyo).const_mul (K₂ * ‖opI + opB‖))))
  have hbase := norm_x_le_of_rep_y hx hy ht hK₂.le hexp_bd; dsimp only at hbase
  exact (div_le_div_of_nonneg_right hbase (hγ_pos t ht).le).trans_eq (by ring)

private lemma unitSol_isLittleO_of_isLittleO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x y : ℝ → EuclideanSpace ℝ (Fin d)} (hα : 0 ≤ A.spectralAbscissa)
    (hx : IsVectorSol A F x) (hy : IsVectorUnitSol F y) {γ : ℝ → ℝ}
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    {β : EReal} (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hαβ : (A.spectralAbscissa : EReal) < β) (hxo : x =o[atTop] γ) :
    y =o[atTop] γ := by
  have hβ_pos : (0 : EReal) < β := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hα) hαβ
  obtain ⟨ε, hε, hrβ⟩ := exists_pos_coe_add_lt_of_coe_lt hαβ
  set r : ℝ := A.spectralAbscissa + ε
  have hneg_lim : Tendsto (fun t ↦ Real.exp (-t) / γ t) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      div_nonneg (Real.exp_pos _).le (hγ_pos t ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hγ_pos t ht).le)
      (log_deriv_exp_neg_bounds hγ_pos hγ_c1 hβ_lim hrβ).1
  have hint_lim : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖) / γ t)
      atTop (𝓝 0) :=
    (log_deriv_exp_neg_integral_littleO hγ_pos hγ_c1 hβ_lim
      (lt_trans (EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 : ℝ) < 0)) hβ_pos)
      hx.continuousOn hxo).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by simp only [neg_one_mul])
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let opI := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  refine (isLittleO_iff_tendsto_norm_div_zero hγ_pos).mpr (squeeze_zero'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (norm_nonneg _) (hγ_pos t ht).le)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) (by
      simpa only [mul_zero, add_zero] using
        (((isLittleO_iff_tendsto_norm_div_zero hγ_pos).mp hxo).add
          (hneg_lim.const_mul ‖x 0‖)).add (hint_lim.const_mul ‖opI + opB‖)))
  have hterm3 := norm_integral_clm_exp_le (Φ := fun τ ↦ Real.exp (-τ) • opI)
    ((Real.continuous_exp.comp continuous_neg).smul continuous_const) (opI + opB) hx.continuousOn
    ht zero_le_one fun τ _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      dsimp only [opI]; rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, one_mul]
  dsimp only [opI] at hterm3
  simp only [smul_apply, ContinuousLinearMap.id_apply, neg_one_mul, one_mul] at hterm3
  have htri : ‖y t‖ ≤ ‖x t‖ + ‖x 0‖ * Real.exp (-t) +
      ‖opI + opB‖ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * ‖x s‖ := by
    rw [decomposition_y_rep_x hx hy ht]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp (-t))]
    exact add_le_add le_rfl hterm3
  exact (div_le_div_of_nonneg_right htri (hγ_pos t ht).le).trans_eq (by ring)

private lemma movingAvg_bound_of_isBigO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    {β : EReal} (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hβ_pos : (0 : EReal) < β) (hxO : x =O[atTop] γ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t := by
  obtain ⟨M, hM, hx_bd⟩ :=
    (norm_isBigO_iff_forall_nonneg_of_pos_cont hx.continuousOn hγ_c1.continuousOn hγ_pos).mp hxO
  obtain ⟨T₀, hT₀_pos, hγ_mono⟩ :=
    eventually_monotoneOn_of_pos_lim_log_deriv hγ_pos hγ_c1 hβ_lim hβ_pos
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let T := T₀ + Δ
  obtain ⟨C₀, hC₀⟩ :=
    exists_max_norm_movingAvg_div hF hγ_c1.continuousOn hγ_pos hΔ.le (by linarith : 0 ≤ T)
  let K₁ := M * (2 + ‖opB‖ * Δ)
  refine ⟨max K₁ C₀, lt_max_of_lt_left (by positivity : 0 < K₁), fun θ hθ t ht ↦ ?_⟩
  rcases le_total t T with htT | hTt
  · exact ((div_le_iff₀ (hγ_pos t ht)).mp (hC₀ θ hθ t ⟨ht, htT⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hγ_pos t ht).le)
  · let a := max (t - θ) 0
    have ha_T₀ : T₀ ≤ a := (show T₀ ≤ t - θ by linarith [hθ.2]).trans (le_max_left _ _)
    have ha0 : 0 ≤ a := hT₀_pos.le.trans ha_T₀; have hat : a ≤ t := max_le (sub_le_self t hθ.1) ht
    have hint_le : ‖∫ s in a..t, x s‖ ≤ Δ * (M * γ t) :=
      calc ‖∫ s in a..t, x s‖
        _ ≤ ∫ s in a..t, ‖x s‖ := intervalIntegral.norm_integral_le_integral_norm hat
        _ ≤ ∫ _ in a..t, (M * γ t) := intervalIntegral.integral_mono_on hat
            (intervalIntegrable_of_continuousOn_Ici hx.continuousOn ha0 ht).norm
            intervalIntegrable_const fun s hs ↦ (hx_bd s (ha0.trans hs.1)).trans
              (mul_le_mul_of_nonneg_left (hγ_mono (ha_T₀.trans hs.1) (ha_T₀.trans hat) hs.2) hM.le)
        _ = (t - a) * (M * γ t) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ Δ * (M * γ t) := mul_le_mul_of_nonneg_right
            (by linarith [le_max_left (t - θ) 0, hθ.2]) (mul_nonneg hM.le (hγ_pos t ht).le)
    rw [hx.movingAvg_eq hθ.1 ht]
    exact ((((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _)
      (ContinuousLinearMap.le_opNorm _ _))).trans (add_le_add (add_le_add (hx_bd t ht)
      ((hx_bd a ha0).trans (mul_le_mul_of_nonneg_left
        (hγ_mono ha_T₀ (ha_T₀.trans hat) hat) hM.le)))
      (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)))).trans_eq
      (by dsimp only [K₁]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγ_pos t ht).le)

private lemma unstable_large_pert_backward {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hα : 0 ≤ A.spectralAbscissa) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    {β : EReal} (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hαβ : (A.spectralAbscissa : EReal) < β) (hx_ex : HasExactLimsup (fun t ↦ ‖x t‖ / γ t)) :
    ∀ Δ > 0, ∃ K > 0, ∃ θ' ∈ Ioc 0 Δ,
      (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
      0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop := by
  have hβ_pos : (0 : EReal) < β := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hα) hαβ
  obtain ⟨γ_mon, hγ_mon_wt, _, heq⟩ := nondec_tail_weight hγ_pos hγ_c1 hβ_lim hβ_pos
  obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
  intro Δ hΔ
  obtain ⟨K, hK, hbd⟩ := movingAvg_bound_of_isBigO hF hx hγ_pos hγ_c1 hβ_lim hβ_pos
    (isBigO_of_isBoundedUnder_norm_div hγ_pos hx_ex.1) hΔ
  suffices hex : ∃ θ' ∈ Ioc 0 Δ,
      0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop from
    let ⟨θ', hθ', hlim⟩ := hex; ⟨K, hK, θ', hθ', hbd, hlim⟩
  by_contra! hle
  have hzero : ∀ i : Fin d, ∀ θ ∈ Icc 0 Δ,
      Tendsto (fun t ↦ movingAvg (fun s ↦ (F s).ofLp i) θ t / γ_mon t) atTop (𝓝 0) := by
    intro i θ hθ
    rcases hθ.1.eq_or_lt with rfl | hθ_pos
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        simp [movingAvg_zero _ ht])
    · have hls_le : Filter.limsup (fun t ↦ ‖movingAvg F θ t‖ / γ t) atTop ≤ 0 := by
        have heq_int : (fun t ↦ ‖∫ s in (t - θ)..t, F s‖ / γ t) =ᶠ[atTop]
            (fun t ↦ ‖movingAvg F θ t‖ / γ t) :=
          (eventually_ge_atTop θ).mono fun t ht ↦ by dsimp only; rw [movingAvg_eq_sub F ht]
        rw [← Filter.limsup_congr heq_int]; exact hle θ ⟨hθ_pos, hθ.2⟩
      have hbdd_θ : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖movingAvg F θ t‖ / γ t) :=
        ⟨K, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (div_le_iff₀ (hγ_pos t ht)).mpr (hbd θ hθ t ht)⟩
      have hnorm_γ : Tendsto (fun t ↦ ‖movingAvg F θ t‖ / γ t) atTop (𝓝 0) :=
        Metric.tendsto_atTop.mpr fun ε hε ↦ by
          obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
            (eventually_lt_of_limsup_lt (hls_le.trans_lt hε) hbdd_θ))
          exact ⟨T, fun t ht ↦ by
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (div_nonneg (norm_nonneg _) (hγ_pos t (hT t ht).1).le)]
            exact (hT t ht).2⟩
      have hnorm_mon : Tendsto (fun t ↦ ‖movingAvg F θ t‖ / γ_mon t) atTop (𝓝 0) :=
        hnorm_γ.congr' (heq.symm.mono fun t ht ↦ by dsimp only; rw [ht])
      refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) hnorm_mon
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hγ_mon_wt.pos ht),
        ← movingAvg_coord_euclidean hF ht i]
      exact div_le_div_of_nonneg_right (coord_abs_le_norm_euclidean _ i) (hγ_mon_wt.pos ht).le
  have hyo_mon : y =o[atTop] γ_mon := isLittleO_euclidean_iff_coord.mpr fun i ↦
    (fthetay_monotone_littleO_iff (continuousOn_coord_euclidean hF i)
      ((isVectorUnitSol_iff_forall_coord.mp hy) i) hγ_mon_wt).mp ⟨Δ, hΔ, hzero i⟩
  exact not_tendsto_zero_of_pos_limsup hx_ex.2 ((isLittleO_iff_tendsto_norm_div_zero hγ_pos).mp
    (isLittleO_of_unitSol_isLittleO hx hy hγ_pos hγ_c1 hβ_lim hαβ
      (hyo_mon.congr' EventuallyEq.rfl heq)))

/-- For continuous forcing $F$ on $[0, \infty)$, matrix $A \in \mathbb{R}^{d \times d}$ ($d \ge 1$)
with $\alpha(A) \ge 0$, solution $x$ of $x'(t) = A x(t) + F(t)$, and positive $C^1$ weight $\gamma$
satisfying $\lim_{t \to \infty} \gamma'(t) / \gamma(t) = \beta > \alpha(A)$ in $[-\infty, \infty]$,
moving-average boundedness plus positive moving-average $\limsup$ holds if and only if
$\limsup_{t \to \infty} \|x(t)\| / \gamma(t) \in (0, \infty)$. -/
theorem unstable_large_pert {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hα : 0 ≤ A.spectralAbscissa) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    {β : EReal} (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hαβ : (A.spectralAbscissa : EReal) < β) :
    (∃ Δ > 0, ∃ K > 0, ∃ θ' > 0,
      (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
      0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
  constructor
  · rintro ⟨Δ, hΔ, K, hK, θ', hθ', hbd, hlim⟩
    have hβ_pos : (0 : EReal) < β := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hα) hαβ
    obtain ⟨γ_mon, hγ_mon_wt, hγ_mon_cont, heq⟩ := nondec_tail_weight hγ_pos hγ_c1 hβ_lim hβ_pos
    obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp heq.symm
    obtain ⟨C₀, hC₀⟩ := exists_max_norm_movingAvg_div hF hγ_mon_cont
      (fun _ ht ↦ hγ_mon_wt.pos ht) hΔ.le (le_max_right T₀ 0)
    have hbd_mon : ∃ K₁ > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K₁ * γ_mon t := by
      refine ⟨max K C₀, lt_max_of_lt_left hK, fun θ hθ t ht ↦ ?_⟩
      rcases le_total t (max T₀ 0) with htT | hTt
      · exact ((div_le_iff₀ (hγ_mon_wt.pos ht)).mp (hC₀ θ hθ t ⟨ht, htT⟩)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hγ_mon_wt.pos ht).le)
      · have hle := hbd θ hθ t ht; rw [hT₀ t ((le_max_left _ _).trans hTt)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγ_mon_wt.pos ht).le)
    have hyO := ((vector_unitSol_isBigO_iff hF hy hγ_mon_wt).mp ⟨Δ, hΔ, hbd_mon⟩).congr'
      EventuallyEq.rfl heq
    have hy_nt : ¬ y =o[atTop] γ := fun hyo ↦ by
      have hfo : (fun t ↦ ∫ s in (t - θ')..t, F s) =o[atTop] γ :=
        ((vector_unitSol_isLittleO_iff hF hy hγ_mon_wt).mpr
          (hyo.congr' EventuallyEq.rfl heq.symm) θ' hθ').congr' EventuallyEq.rfl heq
      rw [(isLittleO_iff_tendsto_norm_div_zero hγ_pos).mp hfo |>.limsup_eq] at hlim
      exact lt_irrefl 0 hlim
    have hy_ex := hasExactLimsup_div_of_isBigO hy.2.continuousOn hγ_c1.continuousOn hγ_pos hyO hy_nt
    exact hasExactLimsup_div_of_isBigO hx.continuousOn hγ_c1.continuousOn hγ_pos
      (isBigO_of_unitSol_isBigO hx hy hγ_pos hγ_c1 hβ_lim hαβ hyO)
      fun hxo ↦ hy_nt (unitSol_isLittleO_of_isLittleO hα hx hy hγ_pos hγ_c1 hβ_lim hαβ hxo)
  · intro hx_ex
    obtain ⟨K, hK, θ', hθ', hbd, hlim⟩ :=
      unstable_large_pert_backward hF hα hx hγ_pos hγ_c1 hβ_lim hαβ hx_ex 1 one_pos
    exact ⟨1, one_pos, K, hK, θ', hθ'.1, hbd, hlim⟩

/-- Universal-lag corollary of `unstable_large_pert`: moving-average boundedness plus positive
moving-average $\limsup$ holds at every $\Delta > 0$ (with $\theta' \in (0, \Delta]$) if and only
if $\limsup_{t \to \infty} \|x(t)\| / \gamma(t) \in (0, \infty)$. -/
theorem unstable_large_pert_forall {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hα : 0 ≤ A.spectralAbscissa) (hx : IsVectorSol A F x)
    {γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t) (hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0))
    {β : EReal} (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hαβ : (A.spectralAbscissa : EReal) < β) :
    (∀ Δ > 0, ∃ K > 0, ∃ θ' ∈ Ioc 0 Δ,
      (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
      0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) :=
  ⟨fun hA ↦ let ⟨K, hK, θ', hθ', hbd, hlim⟩ := hA 1 one_pos
    (unstable_large_pert hF hα hx hγ_pos hγ_c1 hβ_lim hαβ).mp
      ⟨1, one_pos, K, hK, θ', hθ'.1, hbd, hlim⟩,
    unstable_large_pert_backward hF hα hx hγ_pos hγ_c1 hβ_lim hαβ⟩

end MainTheorem

/-! ### 5. Concrete 2D Non-Diagonal Non-Vacuity Witness -/

/-- Non-vacuity witness for `unstable_large_pert` on the 2D non-diagonal unstable matrix
$A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ with $\alpha(A) = 1$, $n(A) = 1$,
$\gamma(t) = e^{2 t}$ ($\beta = 2 > 1$), forcing $F(t) = e^{2 t} e_0$, and $x(t) = e^{2 t} e_0$
($x(0) = e_0 \ne 0$). -/
theorem exists_unstable_large_pert_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (F x : ℝ → EuclideanSpace ℝ (Fin 2)) (γ : ℝ → ℝ) (β : EReal),
      A 0 1 ≠ 0 ∧
      A.spectralAbscissa = 1 ∧
      0 ≤ A.spectralAbscissa ∧
      maximalDominantMultiplicity A = 1 ∧
      ContinuousOn F (Ici 0) ∧
      IsVectorSol A F x ∧
      x 0 ≠ 0 ∧
      (∀ t ≥ 0, 0 < γ t) ∧
      ContDiffOn ℝ 1 γ (Ici 0) ∧
      Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β) ∧
      (A.spectralAbscissa : EReal) < β ∧
      (∃ Δ > 0, ∃ K > 0, ∃ θ' > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop) ∧
      HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let γ : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t • e₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t • e₀
  let β : EReal := (2 : ℝ)
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C 1) * Polynomial.X := by
    simp [A, Matrix.charpoly, Matrix.det_fin_two]
  have hchar_c : A.charpoly.map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * Polynomial.X := by
    simp [hchar]
  have hspec_iff : ∀ z : ℂ, z ∈ spectrum ℂ A.toComplex ↔ z = 1 ∨ z = 0 := fun z ↦ by
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, hchar]; simp [sub_eq_zero]
  have hα_eq : A.spectralAbscissa = 1 := le_antisymm
    ((Matrix.spectralAbscissa_le_iff_forall_re_le A 1).mpr fun z hz ↦ by
      rcases (hspec_iff z).mp hz with rfl | rfl <;> simp)
    (by simpa using Matrix.re_le_spectralAbscissa ((hspec_iff 1).mpr (Or.inl rfl)))
  have hα_nn : 0 ≤ A.spectralAbscissa := by linarith [hα_eq]
  have hn_eq : maximalDominantMultiplicity A = 1 := by
    have hroots : (A.charpoly.map (algebraMap ℝ ℂ)).roots = {(1 : ℂ), (0 : ℂ)} := by
      rw [hchar_c, Polynomial.roots_mul
        (hchar_c ▸ ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero),
        Polynomial.roots_X_sub_C, Polynomial.roots_X]; rfl
    have hmem : ∀ m, m ∈ dominantEigenvalueMultiplicities A ↔ m = 1 := fun m ↦ by
      rw [mem_dominantEigenvalueMultiplicities_iff]
      refine ⟨?_, fun h ↦ h ▸ ⟨1, by rw [Polynomial.IsRoot.def, hchar_c]; simp,
        by simp [hα_eq], by rw [hroots]; simp⟩⟩
      rintro ⟨z, hz_root, hz_re, rfl⟩
      have h1 := (Polynomial.mem_roots
        ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero).mpr hz_root
      rw [hroots] at h1
      rcases (by simpa using h1 : z = 1 ∨ z = 0) with rfl | rfl
      · rw [hroots]; simp
      · simp [hα_eq] at hz_re
    rw [maximalDominantMultiplicity_def]
    exact le_antisymm (Finset.sup_le fun m hm ↦ (hmem m).mp hm |>.le)
      (Finset.le_sup (f := id) ((hmem 1).mpr rfl))
  have hγ_c1 : ContDiffOn ℝ 1 γ (Ici 0) := ((contDiff_const.mul contDiff_id).exp).contDiffOn
  have hF_cont : ContinuousOn F (Ici 0) := hγ_c1.continuousOn.smul continuousOn_const
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (2 * γ t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (2 : ℝ)).exp).congr_deriv (by simp only [id_eq, γ]; ring)
  have hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β) := by
    have heq : (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) = fun _ ↦ β := by
      ext t; rw [(hγ_deriv t).deriv]; simp only [γ]
      rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    rw [heq]; exact tendsto_const_nhds
  have hAe₀ : Matrix.toEuclideanCLM (𝕜 := ℝ) A e₀ = e₀ := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [e₀, A, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hx_sol : IsVectorSol A F x := by
    refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t _ ↦ ?_) fun T hT ↦
      intervalIntegrable_of_continuousOn_Ici hF_cont le_rfl hT.le
    refine ((hγ_deriv t).smul_const e₀).congr_deriv ?_
    dsimp only [x, F]; rw [map_smul, hAe₀, ← add_smul, two_mul]
  have hx_ex : HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
    have heq_one : (fun t ↦ ‖x t‖ / γ t) = fun _ ↦ (1 : ℝ) := by
      ext t; rw [show x t = γ t • e₀ from rfl, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        show ‖e₀‖ = 1 by simp [e₀], mul_one, div_self (Real.exp_pos _).ne']
    rw [heq_one]; exact ⟨isBoundedUnder_const, by rw [Filter.limsup_const]; exact one_pos⟩
  have hαβ : (A.spectralAbscissa : EReal) < β := by
    rw [hα_eq]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  exact ⟨A, F, x, γ, β, by simp [A], hα_eq, hα_nn, hn_eq, hF_cont, hx_sol,
    fun h0 ↦ by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
      simp [x, γ, e₀] at h,
    fun _ _ ↦ Real.exp_pos _, hγ_c1, hβ_lim, hαβ,
    (unstable_large_pert hF_cont hα_nn hx_sol (fun _ _ ↦ Real.exp_pos _) hγ_c1
      hβ_lim hαβ).mpr hx_ex, hx_ex⟩

end Papers.arxiv_2410_16421
