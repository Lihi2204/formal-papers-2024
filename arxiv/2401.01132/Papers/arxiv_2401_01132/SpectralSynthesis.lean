/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, Gajath Gunatillake,
   "Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their
   closed span in $L^2 (a, b)$ and Spectral Synthesis", arXiv:2401.01132,
   https://arxiv.org/abs/2401.01132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SpectralSynthesis
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2401_01132.SynthesisOperator

import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compactness, Spectral Synthesis, and the Shift Operator on $\mathcal{H}_\Lambda(a, b)$

This module formalizes Subsection 4.1 (Theorem 4.1, Corollary 4.1) and Subsection 4.2
(Lemmas 4.1--4.3) of Elias Zikkos and Gajath Gunatillake, *"Hereditary completeness of Exponential
systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral
Synthesis"* (`arXiv:2401.01132`):
1. Compactness of `synthesisOp a b Λ u` as an operator-norm limit of finite-rank partial sums
   (`synthesisOp_isCompactOperator`, Lemma 4.1).
2. Spectral analysis of `synthesisOp a b Λ u` and its adjoint (`synthesisOp_expClosedSpanVec`,
   `adjoint_synthesisOp_expClosedSpanDualVec`, `ker_synthesisOp`,
   `eigenvalue_mem_range_synthesisOp`, `spectrum_synthesisOp`,
   `eigenspace_le_span_expClosedSpanVec`, `eigenspace_synthesisOp_eq_span`, Lemma 4.2 (1)--(5)).
3. Non-normality via non-orthogonality of distinct eigenvectors (`not_isStarNormal_synthesisOp`,
   Lemma 4.3).
4. Spectral synthesis via Markus's theorem and hereditary completeness
   (`synthesisOp_admitsSpectralSynthesis`, Theorem 4.1), the shift operator $T_\delta$
   (`shiftOp`, `shiftOp_properties`, `shiftOp_eq_shift`, Corollary 4.1), and a concrete
   quadratic-exponent witness (`witness_quadratic_shiftOp`).

## Main declarations

* `Papers.arxiv_2401_01132.synthesisOp_isCompactOperator`,
  `Papers.arxiv_2401_01132.synthesisOp_expClosedSpanVec`,
  `Papers.arxiv_2401_01132.adjoint_synthesisOp_expClosedSpanDualVec`,
  `Papers.arxiv_2401_01132.ker_synthesisOp`,
  `Papers.arxiv_2401_01132.eigenvalue_mem_range_synthesisOp`,
  `Papers.arxiv_2401_01132.spectrum_synthesisOp`,
  `Papers.arxiv_2401_01132.eigenspace_le_span_expClosedSpanVec`,
  `Papers.arxiv_2401_01132.eigenspace_synthesisOp_eq_span`,
  `Papers.arxiv_2401_01132.not_isStarNormal_synthesisOp`
* `Papers.arxiv_2401_01132.synthesisOp_admitsSpectralSynthesis`,
  `Papers.arxiv_2401_01132.shiftOp`,
  `Papers.arxiv_2401_01132.shiftOp_properties`,
  `Papers.arxiv_2401_01132.shiftOp_eq_shift`,
  `Papers.arxiv_2401_01132.witness_quadratic_shiftOp`

## Source correspondence (`main.tex`, `arXiv:2401.01132`)

* Subsections 4.1--4.2, `\label{compactoperator}` (Lemma 4.1):
  `synthesisOp_isCompactOperator`
* Subsections 4.1--4.2, `\label{Eigenvalues}` (Lemma 4.2 (1)--(5)):
  `synthesisOp_expClosedSpanVec`, `adjoint_synthesisOp_expClosedSpanDualVec`, `ker_synthesisOp`,
  `eigenvalue_mem_range_synthesisOp`, `spectrum_synthesisOp`, `eigenspace_le_span_expClosedSpanVec`,
  `eigenspace_synthesisOp_eq_span`
* Subsections 4.1--4.2, `\label{notnormal}` (Lemma 4.3):
  `not_isStarNormal_synthesisOp`
* Subsection 4.1, `\label{spectralsynthesis}` (Theorem 4.1) and Corollary 4.1:
  `synthesisOp_admitsSpectralSynthesis`, `shiftOp`, `shiftOp_properties`, `shiftOp_eq_shift`

## Formalization Notes

In `main.tex` line 514, the proof of Lemma 4.1 uses `‖e_n‖_{L²(a,b)} < e^{λ_n b}`, which requires
`1/2 ≤ λ_n` and fails for small positive `λ_n` on wide intervals (see
`not_expVec_norm_lt_exp_small_lambda` in `Defs` and `README.md#formalization-notes`). Using
`expVec_norm_le` (`‖e_n‖ ≤ √(b - a) * e^{λ_n b}`, inside `norm_synthesisOpTerm_le`) proves
Lemma 4.1 unconditionally.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2401_01132

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Compactness, Spectrum, Non-Normality, and Spectral Synthesis -/

section SpectralProperties

/-- **Lemma 4.1**: the operator `synthesisOp a b Λ u` is compact. -/
theorem synthesisOp_isCompactOperator {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    IsCompactOperator (synthesisOp a b Λ u) := by
  have hterm : ∀ n : ℕ, IsCompactOperator (synthesisOpTerm a b Λ u n) := fun n ↦ by
    have hcomp_eq : (synthesisOpTerm a b Λ u n :
        expClosedSpan a b Λ → expClosedSpan a b Λ) =
        (ContinuousLinearMap.toSpanSingleton ℂ (expClosedSpanVec a b Λ n) ∘L
          (u n • innerSL ℂ (expClosedSpanDualVec a b Λ n))) := by
      funext f
      simp only [synthesisOpTerm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      congr 1
      rw [paperInner_apply, mul_comm]
      rfl
    have hrng : IsCompactOperator
        (u n • innerSL ℂ (expClosedSpanDualVec a b Λ n) : expClosedSpan a b Λ →L[ℂ] ℂ) :=
      isCompactOperator_of_locallyCompactSpace_dom _
    rw [hcomp_eq]
    exact hrng.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (expClosedSpanVec a b Λ n))
  have hpart : ∀ m : ℕ, IsCompactOperator (synthesisOpPartial a b Λ u m) := fun m ↦ by
    induction m with
    | zero =>
        simp only [synthesisOpPartial_def, Finset.range_zero, Finset.sum_empty]
        exact isCompactOperator_zero
    | succ m ih =>
        rw [synthesisOpPartial_def, Finset.sum_range_succ, ← synthesisOpPartial_def]
        exact ih.add (hterm m)
  exact isCompactOperator_of_tendsto (tendsto_synthesisOpPartial hab hΛ hδ hu_bd)
    (Eventually.of_forall hpart)

/-- **Lemma 4.2 (1)**: `expClosedSpanVec a b Λ k` is an eigenvector of `synthesisOp a b Λ u` with
eigenvalue `u k`. -/
theorem synthesisOp_expClosedSpanVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (k : ℕ) :
    synthesisOp a b Λ u (expClosedSpanVec a b Λ k) = u k • expClosedSpanVec a b Λ k := by
  have hsum := hasSum_synthesisOp_apply hab hΛ hδ hu_bd (expClosedSpanVec a b Λ k)
  have hid : (paperInner (expVec a b Λ k) (expDualVec a b Λ k) * u k) •
      expClosedSpanVec a b Λ k = u k • expClosedSpanVec a b Λ k := by
    rw [paperInner_expVec_expDualVec hab hΛ k k]
    split_ifs
    · rw [one_mul]
    · contradiction
  have hsingle : HasSum
      (fun n : ℕ ↦
        (paperInner (expVec a b Λ k) (expDualVec a b Λ n) * u n) • expClosedSpanVec a b Λ n)
      (u k • expClosedSpanVec a b Λ k) := by
    rw [← hid]
    refine hasSum_single (f := fun n : ℕ ↦
      (paperInner (expVec a b Λ k) (expDualVec a b Λ n) * u n) • expClosedSpanVec a b Λ n)
      k fun n hnk ↦ ?_
    rw [paperInner_expVec_expDualVec hab hΛ n k]
    split_ifs with hkn
    · exact (hnk hkn.symm).elim
    · rw [zero_mul, zero_smul]
  exact hsum.unique hsingle

/-- **Lemma 4.2 (2)**: `expClosedSpanDualVec a b Λ k` is an eigenvector of
`(synthesisOp a b Λ u).adjoint` with eigenvalue `star (u k)`. -/
theorem adjoint_synthesisOp_expClosedSpanDualVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ}
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) (k : ℕ) :
    (synthesisOp a b Λ u).adjoint (expClosedSpanDualVec a b Λ k) =
      star (u k) • expClosedSpanDualVec a b Λ k := by
  refine sub_eq_zero.mp (InnerProductSpace.isCompleteFamily_iff_forall_inner_right_eq_zero.mp
    (isCompleteFamily_expClosedSpanVec a b Λ) _ fun n ↦ ?_)
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    synthesisOp_expClosedSpanVec hab hΛ hδ hu_bd n, inner_smul_left, inner_smul_right]
  have hbio := (isBiorthogonal_expClosedSpanVec_expClosedSpanDualVec hab hΛ).symm
  by_cases hnk : n = k
  · subst hnk
    rw [hbio.inner_self, mul_one, mul_one, starRingEnd_apply, star_star, sub_self]
  · rw [hbio.inner_ne (Ne.symm hnk), mul_zero, mul_zero, sub_self]

private lemma isCompleteFamily_expClosedSpanDualVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) :
    InnerProductSpace.IsCompleteFamily ℂ (expClosedSpanDualVec a b Λ) := by
  have hmb := (isHereditarilyComplete_expClosedSpanVec hab hΛ).isMarkushevichBasis
  rw [InnerProductSpace.isMarkushevichBasis_iff] at hmb
  obtain ⟨_, g, hbio, hg_exact⟩ := hmb
  have hg_eq : g = expClosedSpanDualVec a b Λ :=
    eq_expClosedSpanDualVec_of_isBiorthogonal hab hΛ hbio
  exact hg_eq ▸ hg_exact.isCompleteFamily

/-- **Lemma 4.2 (3)**: when `∀ n, u n ≠ 0`, `synthesisOp a b Λ u` has trivial kernel. -/
theorem ker_synthesisOp {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (hu_ne : ∀ n : ℕ, u n ≠ 0) :
    LinearMap.ker ((synthesisOp a b Λ u : expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ) :
      expClosedSpan a b Λ →ₗ[ℂ] expClosedSpan a b Λ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, coe_coe] at hf
  refine InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
    (isCompleteFamily_expClosedSpanDualVec hab hΛ) f fun n ↦ ?_
  have h0 : ⟪(synthesisOp a b Λ u).adjoint (expClosedSpanDualVec a b Λ n), f⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hf, inner_zero_right]
  rw [adjoint_synthesisOp_expClosedSpanDualVec hab hΛ hδ hu_bd n, inner_smul_left,
    starRingEnd_apply, star_star] at h0
  exact (mul_eq_zero.mp h0).resolve_left (hu_ne n)

/-- **Lemma 4.2 (4a)**: every eigenvalue of `synthesisOp a b Λ u` lies in `Set.range u`. -/
theorem eigenvalue_mem_range_synthesisOp {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ}
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    {ν : ℂ} {f : expClosedSpan a b Λ} (hf_ne : f ≠ 0)
    (hf_eig : synthesisOp a b Λ u f = ν • f) :
    ν ∈ Set.range u := by
  by_contra hν
  have hf0 : f = 0 := by
    refine InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp
      (isCompleteFamily_expClosedSpanDualVec hab hΛ) f fun n ↦ ?_
    have hlhs : ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ =
        ν * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ := by
      rw [hf_eig, inner_smul_right]
    have hrhs : ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ =
        u n * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        adjoint_synthesisOp_expClosedSpanDualVec hab hΛ hδ hu_bd n, inner_smul_left,
        starRingEnd_apply, star_star]
    have hmul : (ν - u n) * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ = 0 := by
      calc (ν - u n) * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ
          = ν * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ -
              u n * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ := by ring
        _ = ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ -
              ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ := by rw [← hlhs, ← hrhs]
        _ = 0 := sub_self _
    have hne : ν - u n ≠ 0 := sub_ne_zero.mpr fun h ↦ hν ⟨n, h.symm⟩
    exact (mul_eq_zero.mp hmul).resolve_left hne
  exact hf_ne hf0

/-- **Lemma 4.2 (4b)**: the spectrum of `synthesisOp a b Λ u` equals `{0} ∪ Set.range u`. -/
theorem spectrum_synthesisOp {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    spectrum ℂ (synthesisOp a b Λ u) = insert 0 (Set.range u) :=
  ContinuousLinearMap.spectrum_eq_insert_zero_range_of_isCompactOperator
    (synthesisOp_isCompactOperator hab hΛ hδ hu_bd)
    (isExactFamily_expClosedSpanVec hab hΛ).isMinimalFamily.ne_zero
    (synthesisOp_expClosedSpanVec hab hΛ hδ hu_bd)
    (tendsto_zero_of_norm_le_exp hΛ hδ hu_bd)
    (fun _ _ _ hf_ne hf_eig ↦ eigenvalue_mem_range_synthesisOp hab hΛ hδ hu_bd hf_ne hf_eig)

/-- **Lemma 4.2 (5)**: when `u` is injective, every eigenvalue `u k` of `synthesisOp a b Λ u` is
simple (`eigenspace ⊆ span {e_k}`). -/
theorem eigenspace_le_span_expClosedSpanVec {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ}
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) (hu_inj : Function.Injective u)
    (k : ℕ) {f : expClosedSpan a b Λ} (hf_eig : synthesisOp a b Λ u f = u k • f) :
    f ∈ Submodule.span ℂ {expClosedSpanVec a b Λ k} := by
  have hvanish : ∀ n : ℕ, n ≠ k → ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ = 0 := fun n hnk ↦ by
    have hlhs : ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ =
        u k * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ := by
      rw [hf_eig, inner_smul_right]
    have hrhs : ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ =
        u n * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        adjoint_synthesisOp_expClosedSpanDualVec hab hΛ hδ hu_bd n, inner_smul_left,
        starRingEnd_apply, star_star]
    have hmul : (u k - u n) * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ = 0 := by
      calc (u k - u n) * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ
          = u k * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ -
              u n * ⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ := by ring
        _ = ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ -
              ⟪expClosedSpanDualVec a b Λ n, synthesisOp a b Λ u f⟫_ℂ := by rw [← hlhs, ← hrhs]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hu_inj.ne hnk.symm))
  have hrep := fourierTypeDirichletRep hab hΛ f.2
  obtain ⟨g, hg_series, hfg⟩ := hrep
  have hck : ∀ t : ℝ, (t : ℂ).re < b →
      g (t : ℂ) = ⟪expClosedSpanDualVec a b Λ k, f⟫_ℂ * Complex.exp ((Λ k : ℂ) * (t : ℂ)) :=
    fun t ht ↦ by
    have hconv : Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) *
            Complex.exp ((Λ n : ℂ) * (t : ℂ)))
        atTop (𝓝 (g (t : ℂ))) := by
      have hu := Metric.tendstoUniformlyOn_iff.mp
        (hg_series.2 {(t : ℂ)} isCompact_singleton (by simpa [Set.singleton_subset_iff] using ht))
      rw [Metric.tendsto_nhds]
      intro ε hε
      exact (hu ε hε).mono fun N hN ↦ by
        rw [dist_comm]
        exact hN (t : ℂ) (Set.mem_singleton _)
    have hconst : ∀ᶠ N in atTop,
        ⟪expClosedSpanDualVec a b Λ k, f⟫_ℂ * Complex.exp ((Λ k : ℂ) * (t : ℂ)) =
          ∑ n ∈ Finset.range N,
            paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) *
              Complex.exp ((Λ n : ℂ) * (t : ℂ)) := by
      refine eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
      symm
      rw [Finset.sum_eq_single k (fun n _ hnk ↦ by
        change (⟪expClosedSpanDualVec a b Λ n, f⟫_ℂ) * _ = 0
        rw [hvanish n hnk, zero_mul]) (fun hk_mem ↦ (hk_mem (Finset.mem_range.mpr hN)).elim)]
      rfl
    exact tendsto_nhds_unique hconv (tendsto_const_nhds.congr' hconst)
  have hf_eq_lp : (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) =
      ⟪expClosedSpanDualVec a b Λ k, f⟫_ℂ • expVec a b Λ k := by
    apply Lp.ext
    filter_upwards [hfg, Lp.coeFn_smul ⟪expClosedSpanDualVec a b Λ k, f⟫_ℂ (expVec a b Λ k),
      coeFn_expIntervalLp_ae a b (Λ k), ae_restrict_mem measurableSet_Ioo]
      with t hft hsmul hexp ht_mem
    rw [hft, hck t ht_mem.2, hsmul, Pi.smul_apply, smul_eq_mul, expVec_apply, hexp,
      expIntervalFun_eq_cexp]
  have hf_eq : f = ⟪expClosedSpanDualVec a b Λ k, f⟫_ℂ • expClosedSpanVec a b Λ k :=
    Subtype.ext hf_eq_lp
  rw [hf_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Exact one-dimensional eigenspace characterization for each eigenvalue `u k` when `u` is
injective: `Module.End.eigenspace (synthesisOp a b Λ u : Module.End ℂ _) (u k) =
Submodule.span ℂ {expClosedSpanVec a b Λ k}`. -/
theorem eigenspace_synthesisOp_eq_span {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (hu_inj : Function.Injective u) (k : ℕ) :
    Module.End.eigenspace (synthesisOp a b Λ u : Module.End ℂ (expClosedSpan a b Λ)) (u k) =
      Submodule.span ℂ {expClosedSpanVec a b Λ k} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro f hf
    exact eigenspace_le_span_expClosedSpanVec hab hΛ hδ hu_bd hu_inj k
      (Module.End.mem_eigenspace_iff.mp hf)
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    exact synthesisOp_expClosedSpanVec hab hΛ hδ hu_bd k

private lemma inner_expClosedSpanVec_zero_one_ne_zero {a b : ℝ} (hab : a < b)
    {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) :
    ⟪expClosedSpanVec a b Λ 0, expClosedSpanVec a b Λ 1⟫_ℂ ≠ 0 := by
  change ⟪expVec a b Λ 0, expVec a b Λ 1⟫_ℂ ≠ 0
  rw [L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪expVec a b Λ 0 t, expVec a b Λ 1 t⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun t : ℝ ↦ ((Real.exp ((Λ 0 + Λ 1) * t) : ℝ) : ℂ) := by
    filter_upwards [coeFn_expIntervalLp_ae a b (Λ 0), coeFn_expIntervalLp_ae a b (Λ 1)]
      with t ht0 ht1
    rw [expVec_apply, expVec_apply, ht0, ht1, RCLike.inner_apply, expIntervalFun_apply,
      expIntervalFun_apply, Complex.conj_ofReal]
    norm_cast
    rw [← Real.exp_add]
    congr 1; ring
  have hre : (∫ t : ℝ in Set.Ioo a b, ⟪expVec a b Λ 0 t, expVec a b Λ 1 t⟫_ℂ).re =
      ∫ t : ℝ in Set.Ioo a b, Real.exp ((Λ 0 + Λ 1) * t) := by
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re]
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp ((Λ 0 + Λ 1) * t)) (Set.Icc a b) := by
    fun_prop
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp ((Λ 0 + Λ 1) * t)) (Set.Ioo a b) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp ((Λ 0 + Λ 1) * a)) (Set.Ioo a b) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hae_le : (fun _ : ℝ ↦ Real.exp ((Λ 0 + Λ 1) * a)) ≤ᵐ[volume.restrict (Set.Ioo a b)]
      fun t : ℝ ↦ Real.exp ((Λ 0 + Λ 1) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.1.le (add_pos (hΛ.pos 0) (hΛ.pos 1)).le)
  have hmono := integral_mono_ae hconst_int hint hae_le
  have hconst_eval : ∫ _t : ℝ in Set.Ioo a b, Real.exp ((Λ 0 + Λ 1) * a) =
      (b - a) * Real.exp ((Λ 0 + Λ 1) * a) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
  have hpos_low : 0 < (b - a) * Real.exp ((Λ 0 + Λ 1) * a) :=
    mul_pos (sub_pos.mpr hab) (Real.exp_pos _)
  intro hzero
  have hre0 : (∫ t : ℝ in Set.Ioo a b, ⟪expVec a b Λ 0 t, expVec a b Λ 1 t⟫_ℂ).re = 0 := by
    rw [hzero, Complex.zero_re]
  linarith [hre ▸ hre0, hconst_eval ▸ hmono]

/-- **Lemma 4.3**: when `u` is injective, `synthesisOp a b Λ u` is not a
normal operator. -/
theorem not_isStarNormal_synthesisOp {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (hu_inj : Function.Injective u) :
    ¬ IsStarNormal (synthesisOp a b Λ u) := by
  intro hnorm
  have : IsStarNormal (synthesisOp a b Λ u) := hnorm
  let e0 := expClosedSpanVec a b Λ 0
  let e1 := expClosedSpanVec a b Λ 1
  let S : expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ :=
    synthesisOp a b Λ u - u 0 • (1 : expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ)
  have hcomm : Commute (synthesisOp a b Λ u)
      (star (u 0 • (1 : expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ))) := by
    rw [star_smul, star_one]
    exact (Commute.one_right _).smul_right (star (u 0))
  have hS_norm : IsStarNormal S := hcomm.isStarNormal_sub
  have hSe0 : S e0 = 0 := by
    change synthesisOp a b Λ u e0 -
      (u 0 • (1 : expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ)) e0 = 0
    rw [smul_apply, one_apply_eq_self, synthesisOp_expClosedSpanVec hab hΛ hδ hu_bd 0, sub_self]
  have hSadj_norm : ‖S.adjoint e0‖ = 0 := by
    rw [← ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hS_norm e0, hSe0, norm_zero]
  have hTadj_e0 : (synthesisOp a b Λ u).adjoint e0 = star (u 0) • e0 := by
    have hSadj0 : S.adjoint e0 = 0 := norm_eq_zero.mp hSadj_norm
    have hSadj_eq : S.adjoint =
        (synthesisOp a b Λ u).adjoint -
          star (u 0) • (1 : expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ) := by
      simp only [S, ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_smul, star_one]
    rw [hSadj_eq, sub_apply, smul_apply, one_apply_eq_self] at hSadj0
    exact sub_eq_zero.mp hSadj0
  have h1 : ⟪e0, synthesisOp a b Λ u e1⟫_ℂ = u 1 * ⟪e0, e1⟫_ℂ := by
    rw [synthesisOp_expClosedSpanVec hab hΛ hδ hu_bd 1, inner_smul_right]
  have h2 : ⟪e0, synthesisOp a b Λ u e1⟫_ℂ = u 0 * ⟪e0, e1⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hTadj_e0, inner_smul_left,
      starRingEnd_apply, star_star]
  have hdiff : (u 1 - u 0) * ⟪e0, e1⟫_ℂ = 0 := by
    calc (u 1 - u 0) * ⟪e0, e1⟫_ℂ
        = u 1 * ⟪e0, e1⟫_ℂ - u 0 * ⟪e0, e1⟫_ℂ := by ring
      _ = ⟪e0, synthesisOp a b Λ u e1⟫_ℂ - ⟪e0, synthesisOp a b Λ u e1⟫_ℂ := by rw [← h1, ← h2]
      _ = 0 := sub_self _
  have hu_eq : u 1 = u 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
      (inner_expClosedSpanVec_zero_one_ne_zero hab hΛ))
  exact (hu_inj.ne one_ne_zero) hu_eq

/-- **Theorem 4.1**: `synthesisOp a b Λ u` is compact, not normal,
and admits spectral synthesis on `expClosedSpan a b Λ`. -/
theorem synthesisOp_admitsSpectralSynthesis {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ}
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) (hu_inj : Function.Injective u)
    (hu_ne : ∀ n : ℕ, u n ≠ 0) :
    IsCompactOperator (synthesisOp a b Λ u) ∧
      ¬ IsStarNormal (synthesisOp a b Λ u) ∧
      (synthesisOp a b Λ u).AdmitsSpectralSynthesis ℂ := by
  have hcpt := synthesisOp_isCompactOperator hab hΛ hδ hu_bd
  have hnotn := not_isStarNormal_synthesisOp hab hΛ hδ hu_bd hu_inj
  have hker := ker_synthesisOp hab hΛ hδ hu_bd hu_ne
  have hsyn : (synthesisOp a b Λ u).AdmitsSpectralSynthesis ℂ := by
    rw [ContinuousLinearMap.admitsSpectralSynthesis_iff_isHereditarilyComplete hcpt hker
      (isExactFamily_expClosedSpanVec hab hΛ).isMinimalFamily.ne_zero
      (synthesisOp_expClosedSpanVec hab hΛ hδ hu_bd) hu_inj
      (fun ν f hf_ne hf_eig ↦ by
        obtain ⟨k, rfl⟩ := eigenvalue_mem_range_synthesisOp hab hΛ hδ hu_bd hf_ne hf_eig
        exact ⟨k, rfl, eigenspace_le_span_expClosedSpanVec hab hΛ hδ hu_bd hu_inj k hf_eig⟩)]
    exact isHereditarilyComplete_expClosedSpanVec hab hΛ
  exact ⟨hcpt, hnotn, hsyn⟩

end SpectralProperties

/-! ### 2. Corollary 4.1: The Shift Operator $T_\delta$ and Non-Vacuity Witness -/

section ShiftOperator

/-- The shift operator `T_δ` on `expClosedSpan a b Λ`, obtained by taking
`u n = exp (-δ * Λ n)` (Example 4.1 and Corollary 4.1). -/
def shiftOp (a b : ℝ) (Λ : ℕ → ℝ) (δ : ℝ) :
    expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ :=
  synthesisOp a b Λ (exampleShiftSeq Λ δ)

/-- Definitional unfolding of `shiftOp`. -/
theorem shiftOp_def (a b : ℝ) (Λ : ℕ → ℝ) (δ : ℝ) :
    shiftOp a b Λ δ = synthesisOp a b Λ (exampleShiftSeq Λ δ) := rfl

/-- **Corollary 4.1**: for any `δ > 0`, `shiftOp a b Λ δ` is compact, not normal, and admits
spectral synthesis on `expClosedSpan a b Λ`. -/
theorem shiftOp_properties {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) :
    IsCompactOperator (shiftOp a b Λ δ) ∧
      ¬ IsStarNormal (shiftOp a b Λ δ) ∧
      (shiftOp a b Λ δ).AdmitsSpectralSynthesis ℂ :=
  synthesisOp_admitsSpectralSynthesis hab hΛ hδ (exampleShiftSeq_norm_le Λ δ)
    (exampleShiftSeq_injective hΛ hδ.ne') (exampleShiftSeq_ne_zero Λ δ)

/-- Translation identity for `shiftOp a b Λ δ`: if `g` is the Fourier-type half-plane Dirichlet
series representing `f ∈ expClosedSpan a b Λ` on `{z | z.re < b}`, then
`synthesisOpFun a b Λ (exampleShiftSeq Λ δ) f z = g (z - δ)` for all `z.re < b + δ`, and
`shiftOp a b Λ δ f` agrees a.e. on `(a, b)` with `t ↦ g ((t - δ : ℝ) : ℂ)`. -/
theorem shiftOp_eq_shift {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) (f : expClosedSpan a b Λ) {g : ℂ → ℂ}
    (hg_series : IsHalfPlaneDirichletSeries b Λ
      (fun n : ℕ ↦
        paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n)) g) :
    (∀ z : ℂ, z.re < b + δ →
      synthesisOpFun a b Λ (exampleShiftSeq Λ δ) f z = g (z - (δ : ℂ))) ∧
    ((shiftOp a b Λ δ f : expClosedSpan a b Λ) : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
      =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ g ((t - δ : ℝ) : ℂ) := by
  have hfun : ∀ z : ℂ, z.re < b + δ →
      synthesisOpFun a b Λ (exampleShiftSeq Λ δ) f z = g (z - (δ : ℂ)) := fun z hz ↦ by
    have hre : (z - (δ : ℂ)).re < b := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    have hε : 0 < (b - (z - (δ : ℂ)).re) / 2 := by linarith
    obtain ⟨m, _, hbd⟩ := expDualVec_norm_le hab hΛ hε
    have hsum_terms : Summable (fun n : ℕ ↦
        paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) *
          Complex.exp ((Λ n : ℂ) * (z - (δ : ℂ)))) := by
      have hu : Summable (fun n : ℕ ↦
          (‖f‖ * m) * Real.exp (-((b - (z - (δ : ℂ)).re) / 2) * Λ n)) :=
        (hΛ.summable_exp_neg_mul hε).mul_left (‖f‖ * m)
      have hterm_bd : ∀ n : ℕ,
          ‖paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) *
            Complex.exp ((Λ n : ℂ) * (z - (δ : ℂ)))‖ ≤
            (‖f‖ * m) * Real.exp (-((b - (z - (δ : ℂ)).re) / 2) * Λ n) := fun n ↦ by
        rw [norm_mul, paperInner_apply]
        have h1 : ‖⟪expDualVec a b Λ n, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ‖ ≤
            m * Real.exp ((-b + (b - (z - (δ : ℂ)).re) / 2) * Λ n) * ‖f‖ :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _))
        have h2 : ‖Complex.exp ((Λ n : ℂ) * (z - (δ : ℂ)))‖ =
            Real.exp (Λ n * (z - (δ : ℂ)).re) := by
          rw [Complex.norm_exp]
          congr 1; simp [Complex.mul_re]
        rw [h2]
        calc ‖⟪expDualVec a b Λ n, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ‖ *
              Real.exp (Λ n * (z - (δ : ℂ)).re)
            ≤ (m * Real.exp ((-b + (b - (z - (δ : ℂ)).re) / 2) * Λ n) * ‖f‖) *
                Real.exp (Λ n * (z - (δ : ℂ)).re) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (‖f‖ * m) * Real.exp (-((b - (z - (δ : ℂ)).re) / 2) * Λ n) := by
              rw [mul_comm (‖f‖) m]
              calc m * Real.exp ((-b + (b - (z - (δ : ℂ)).re) / 2) * Λ n) * ‖f‖ *
                    Real.exp (Λ n * (z - (δ : ℂ)).re)
                  = (m * ‖f‖) * (Real.exp ((-b + (b - (z - (δ : ℂ)).re) / 2) * Λ n) *
                      Real.exp (Λ n * (z - (δ : ℂ)).re)) := by ring
                _ = (m * ‖f‖) * Real.exp (-((b - (z - (δ : ℂ)).re) / 2) * Λ n) := by
                    rw [← Real.exp_add]; congr 2; ring
      exact Summable.of_norm_bounded hu hterm_bd
    have hg_pt : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) *
          Complex.exp ((Λ n : ℂ) * (z - (δ : ℂ))))
        atTop (𝓝 (g (z - (δ : ℂ)))) := by
      have hu := Metric.tendstoUniformlyOn_iff.mp
        (hg_series.2 {z - (δ : ℂ)} isCompact_singleton
          (by simpa [Set.singleton_subset_iff] using hre))
      rw [Metric.tendsto_nhds]
      intro ε' hε'
      exact (hu ε' hε').mono fun N hN ↦ by
        rw [dist_comm]
        exact hN (z - (δ : ℂ)) (Set.mem_singleton _)
    have hg_tsum : (∑' n : ℕ,
        paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) *
          Complex.exp ((Λ n : ℂ) * (z - (δ : ℂ)))) = g (z - (δ : ℂ)) :=
      tendsto_nhds_unique hsum_terms.hasSum.tendsto_sum_nat hg_pt
    rw [synthesisOpFun_def, ← hg_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [exampleShiftSeq_apply, mul_assoc]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1; ring
  have hae := synthesisOp_ae_eq_synthesisOpFun hab hΛ hδ (exampleShiftSeq_norm_le Λ δ) f
  refine ⟨hfun, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [shiftOp_def, ht, hfun (t : ℂ) (by simp only [Complex.ofReal_re]; linarith [ht_mem.2])]
  simp

/-- Concrete non-vacuity witness on `(0, 1)` with `Λ k = (k + 1)^2` and `δ = 1`: `Λ` satisfies
`lkCondition`, `{expClosedSpanVec 0 1 Λ k}` is hereditarily complete in `expClosedSpan 0 1 Λ`,
and the shift operator `shiftOp 0 1 Λ 1` is compact, non-normal, and admits spectral synthesis. -/
theorem witness_quadratic_shiftOp :
    let Λ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
    lkCondition Λ ∧
      InnerProductSpace.IsHereditarilyComplete ℂ (expClosedSpanVec 0 1 Λ) ∧
      IsCompactOperator (shiftOp 0 1 Λ 1) ∧
      ¬ IsStarNormal (shiftOp 0 1 Λ 1) ∧
      (shiftOp 0 1 Λ 1).AdmitsSpectralSynthesis ℂ := by
  intro Λ
  have hΛ : lkCondition Λ := luxemburgKorevaar_dirichlet_witness.1
  have hhc := isHereditarilyComplete_expClosedSpanVec zero_lt_one hΛ
  have hsh := shiftOp_properties zero_lt_one hΛ one_pos
  exact ⟨hΛ, hhc, hsh⟩

end ShiftOperator

end Papers.arxiv_2401_01132
