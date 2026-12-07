/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Garetto, Bolys Sabitbek,
   "$C^\infty$ well-posedness of higher order hyperbolic pseudo-differential equations with
   multiplicities", arXiv:2405.04927 (v1), https://arxiv.org/abs/2405.04927. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04927.CompanionReduction

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Smooth (`H^∞`) Companion Reduction (`u ↔ U`)

Glues the per-scale Sobolev companion reduction `isHigherOrderSobolevSol_iff_exists_companionSol`
across all Sobolev orders `s ∈ ℝ` (`H^∞(ℝⁿ, ℂ) = ⋂_{s ∈ ℝ} H^s(ℝⁿ, ℂ)`), establishing the exact
equivalence `isHigherOrderSmoothSol_iff_exists_smoothCompanionSol` between smooth solutions `u` of
the `m`-th order Cauchy problem (`IsHigherOrderSmoothSol`) and smooth solutions `U` of the
first-order companion system (`IsSmoothUpperTriangularSol` for
`(companionMatrixSym Aprin, lowerOrderMatrixSym Bdiff)`).

## Main declarations

- `Papers.arxiv_2405_04927.shiftSmooth`: action of `⟨D_x⟩^r` on `H^∞` distributions.
- `Papers.arxiv_2405_04927.companionInitSmooth`,
  `Papers.arxiv_2405_04927.companionForceSmooth`: smooth companion initial data and forcing.
- `Papers.arxiv_2405_04927.isHigherOrderSmoothSol_iff_exists_smoothCompanionSol`: smooth
  (`H^∞`) companion reduction `u ↔ U`.

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Section 2, eq. (4) (lines 384–390), and Section 3, eq. (10) (lines 680–685):
    `u_k = D_t^{k-1} ⟨D_x⟩^{m - k} u` glued across all Sobolev orders `s ∈ ℝ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

section SmoothCompanion

variable {n m : ℕ}

/-- Differentiate `L : X →L[ℂ] Y` composed with `g : ℝ → X` within `S ⊆ ℝ` via `restrictScalars ℝ`.
-/
private theorem clm_comp_hasDerivWithinAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L : X →L[ℂ] Y) {g : ℝ → X} {g' : X}
    {S : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' S t) :
    HasDerivWithinAt (fun τ ↦ L (g τ)) (L g') S t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hg

/-- Congruence of `sobolevMap` in the symbol and `IsUniform` proof (in `𝓢'`). -/
private theorem toDistr_sobolevMap_congr_sym (s : ℝ) {ord : ℝ} {a₁ a₂ : Symbol n ℂ ℂ ord}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (h : a₁ = a₂)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s a₁ ha₁ u).toDistr = (sobolevMap s a₂ ha₂ u).toDistr := by
  subst h; rw [sobolevMap_congr_proof s a₁ ha₁ ha₂]

/-- Congruence of `japaneseBracketCLM` in the input order `s₁ = s₂` (in `𝓢'`). -/
private theorem toDistr_japaneseBracketCLM_congr_input {s₁ s₂ : ℝ} (hs : s₁ = s₂) (r : ℝ)
    (u₁ : H^{s₁}(CoordinateSpace n, ℂ)) (u₂ : H^{s₂}(CoordinateSpace n, ℂ))
    (hu : u₁.toDistr = u₂.toDistr) :
    (japaneseBracketCLM s₁ r u₁).toDistr = (japaneseBracketCLM s₂ r u₂).toDistr := by
  subst hs
  have h : u₁ = u₂ := BesselPotentialSpace.ext hu
  rw [h]

/-- Action of `japaneseBracketCLM` on an `H^∞` distribution `v` at order `r ∈ ℝ`. -/
def shiftSmooth (r : ℝ) (v : 𝓢'(CoordinateSpace n, ℂ)) (hv : MemSmoothSobolev v) :
    𝓢'(CoordinateSpace n, ℂ) :=
  (japaneseBracketCLM r r (hv.toBessel r)).toDistr

theorem shiftSmooth_def (r : ℝ) (v : 𝓢'(CoordinateSpace n, ℂ)) (hv : MemSmoothSobolev v) :
    shiftSmooth r v hv = (japaneseBracketCLM r r (hv.toBessel r)).toDistr := by
  rfl

theorem memSmoothSobolev_shiftSmooth (r : ℝ) (v : 𝓢'(CoordinateSpace n, ℂ))
    (hv : MemSmoothSobolev v) : MemSmoothSobolev (shiftSmooth r v hv) := by
  refine hv.sobolevMap (japaneseBracket n ℂ r) (isUniform_japaneseBracket r) fun s ↦ ?_
  unfold shiftSmooth
  rw [japaneseBracketCLM_eq_sobolevMap]
  by_cases hs : r ≤ s + r
  · have hc := congrArg (fun L ↦ (L (hv.toBessel (s + r))).toDistr)
      (inclusion_comp_sobolevMap hs (japaneseBracket n ℂ r) (isUniform_japaneseBracket r))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      hv.inclusion_toBessel hs] using hc
  · have hs' : s + r ≤ r := le_of_not_ge hs
    have hc := congrArg (fun L ↦ (L (hv.toBessel r)).toDistr)
      (inclusion_comp_sobolevMap hs' (japaneseBracket n ℂ r) (isUniform_japaneseBracket r))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      hv.inclusion_toBessel hs'] using hc.symm

theorem toBessel_shiftSmooth (q r : ℝ) (v : 𝓢'(CoordinateSpace n, ℂ)) (hv : MemSmoothSobolev v) :
    (memSmoothSobolev_shiftSmooth r v hv).toBessel q =
      BesselPotentialSpace.inclusion (by linarith : q ≤ q + r - r)
        (japaneseBracketCLM (q + r) r (hv.toBessel (q + r))) := by
  apply BesselPotentialSpace.ext
  rw [MemSmoothSobolev.toDistr_toBessel, BesselPotentialSpace.toDistr_inclusion]
  unfold shiftSmooth
  rw [japaneseBracketCLM_eq_sobolevMap, japaneseBracketCLM_eq_sobolevMap]
  by_cases hq : r ≤ q + r
  · have hc := congrArg (fun L ↦ (L (hv.toBessel (q + r))).toDistr)
      (inclusion_comp_sobolevMap hq (japaneseBracket n ℂ r) (isUniform_japaneseBracket r))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      hv.inclusion_toBessel hq] using hc.symm
  · have hq' : q + r ≤ r := le_of_not_ge hq
    have hc := congrArg (fun L ↦ (L (hv.toBessel r)).toDistr)
      (inclusion_comp_sobolevMap hq' (japaneseBracket n ℂ r) (isUniform_japaneseBracket r))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      hv.inclusion_toBessel hq'] using hc

/-- Smooth initial data vector `U₀ k = ⟨D_x⟩^{m - 1 - k} g_k ∈ H^∞(ℝⁿ, ℂ)` of the companion
system. -/
def companionInitSmooth (g : Fin m → 𝓢'(CoordinateSpace n, ℂ))
    (hg : ∀ k, MemSmoothSobolev (g k)) (k : Fin m) : 𝓢'(CoordinateSpace n, ℂ) :=
  shiftSmooth ((m : ℝ) - 1 - (k.1 : ℝ)) (g k) (hg k)

theorem companionInitSmooth_def (g : Fin m → 𝓢'(CoordinateSpace n, ℂ))
    (hg : ∀ k, MemSmoothSobolev (g k)) (k : Fin m) :
    companionInitSmooth g hg k = shiftSmooth ((m : ℝ) - 1 - (k.1 : ℝ)) (g k) (hg k) := by
  rfl

theorem memSmoothSobolev_companionInitSmooth (g : Fin m → 𝓢'(CoordinateSpace n, ℂ))
    (hg : ∀ k, MemSmoothSobolev (g k)) (k : Fin m) :
    MemSmoothSobolev (companionInitSmooth g hg k) :=
  memSmoothSobolev_shiftSmooth _ (g k) (hg k)

/-- Smooth forcing vector `F(t) = (0, ..., 0, f(t)) ∈ (H^∞(ℝⁿ, ℂ))^m` of the companion and
transformed upper-triangular systems. -/
def companionForceSmooth (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (k : Fin m) (t : ℝ) :
    𝓢'(CoordinateSpace n, ℂ) :=
  if k.1 + 1 < m then 0 else f t

theorem companionForceSmooth_def (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (k : Fin m) (t : ℝ) :
    companionForceSmooth f k t = if k.1 + 1 < m then 0 else f t := by
  rfl

theorem memSmoothSobolev_companionForceSmooth (f : ℝ → 𝓢'(CoordinateSpace n, ℂ))
    (hf : ∀ t, MemSmoothSobolev (f t)) (k : Fin m) (t : ℝ) :
    MemSmoothSobolev (companionForceSmooth f k t) := by
  rw [companionForceSmooth_def]; split_ifs; exacts [memSmoothSobolev_zero, hf t]

theorem continuousOn_companionForceSmooth {T : ℝ} {f : ℝ → 𝓢'(CoordinateSpace n, ℂ)}
    {hf : ∀ t, MemSmoothSobolev (f t)}
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T))
    (s : ℝ) (k : Fin m) :
    ContinuousOn
      (fun t ↦ (memSmoothSobolev_companionForceSmooth f hf k t).toBessel (s + (k.1 : ℝ)))
      (Icc 0 T) := by
  by_cases hk : k.1 + 1 < m
  · have hzero : (fun t ↦
        (memSmoothSobolev_companionForceSmooth f hf k t).toBessel (s + (k.1 : ℝ))) =
        fun _ ↦ 0 := by
      funext t; apply BesselPotentialSpace.ext; simp [companionForceSmooth_def, hk]
    rw [hzero]; exact continuousOn_const
  · have hlast : (fun t ↦
        (memSmoothSobolev_companionForceSmooth f hf k t).toBessel (s + (k.1 : ℝ))) =
        fun t ↦ (hf t).toBessel (s + (k.1 : ℝ)) := by
      funext t; apply BesselPotentialSpace.ext; simp [companionForceSmooth_def, hk]
    rw [hlast]; exact hf_cont (s + (k.1 : ℝ))

/-- Congruence of `IsAnisotropicUpperTriangularSol` for trajectories agreeing on `[0, T]`. -/
theorem isAnisotropicUpperTriangularSol_congr {T s : ℝ} (hT : 0 < T)
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1} {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    {V₀ : ∀ k : Fin m, H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ)}
    {F V₁ V₂ : ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ)}
    (hSol : IsAnisotropicUpperTriangularSol T s P L V₀ F V₁)
    (heq : ∀ k : Fin m, ∀ t ∈ Icc 0 T, V₁ k t = V₂ k t) :
    IsAnisotropicUpperTriangularSol T s P L V₀ F V₂ := by
  rcases hSol with ⟨hcont, h0, dtV, hdt_cont, hdt_deriv, hpde⟩
  refine ⟨fun k ↦ (hcont k).congr fun t ht ↦ (heq k t ht).symm,
    fun k ↦ (heq k 0 ⟨le_rfl, hT.le⟩).symm.trans (h0 k),
    dtV, hdt_cont, fun k t ht ↦ ?_, fun t ht hP hL i ↦ ?_⟩
  · have hmem : ∀ᶠ τ in 𝓝[Icc 0 T] t, τ ∈ Icc 0 T := eventually_mem_nhdsWithin
    exact (hdt_deriv k t ht).congr_of_eventuallyEq
      (hmem.mono fun τ hτ ↦ congrArg _ (heq k τ hτ).symm)
      (congrArg _ (heq k t ht).symm)
  · simp_rw [← heq _ t ht]; exact hpde t ht hP hL i

/-- Two companion system solutions (possibly at different scales `s₁ ≤ s₂`) whose `0`-th components
agree in `𝓢'(ℝⁿ, ℂ)` on `[0, T]` agree in `𝓢'(ℝⁿ, ℂ)` in all components on `[0, T]`. -/
private theorem companionSol_unique_of_zero {T s₁ s₂ : ℝ} (hT : 0 < T) (hs : s₁ ≤ s₂)
    {Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hAprin : ∀ j : Fin m, ∀ t ∈ Icc 0 T, (Aprin j t).IsUniform)
    (hBdiff : ∀ j : Fin m, ∀ t ∈ Icc 0 T, (Bdiff j t).IsUniform)
    {U₀₁ : ∀ k : Fin m, H^{s₁ + (k.1 : ℝ)}(CoordinateSpace n, ℂ)}
    {F₁ U₁ : ∀ k : Fin m, ℝ → H^{s₁ + (k.1 : ℝ)}(CoordinateSpace n, ℂ)}
    {U₀₂ : ∀ k : Fin m, H^{s₂ + (k.1 : ℝ)}(CoordinateSpace n, ℂ)}
    {F₂ U₂ : ∀ k : Fin m, ℝ → H^{s₂ + (k.1 : ℝ)}(CoordinateSpace n, ℂ)}
    (hF₁ : ∀ k : Fin m, k.1 + 1 < m → ∀ t ∈ Icc 0 T, F₁ k t = 0)
    (hF₂ : ∀ k : Fin m, k.1 + 1 < m → ∀ t ∈ Icc 0 T, F₂ k t = 0)
    (hSol₁ : IsCompanionSystemSol T s₁ Aprin Bdiff U₀₁ F₁ U₁)
    (hSol₂ : IsCompanionSystemSol T s₂ Aprin Bdiff U₀₂ F₂ U₂)
    (h0 : ∀ k : Fin m, k.1 = 0 → ∀ t ∈ Icc 0 T, (U₁ k t).toDistr = (U₂ k t).toDistr) :
    ∀ k : Fin m, ∀ t ∈ Icc 0 T, (U₁ k t).toDistr = (U₂ k t).toDistr := by
  rw [isCompanionSystemSol_iff] at hSol₁ hSol₂
  rcases hSol₁ with ⟨_, _, dtU₁, _, hd₁, hpde₁⟩
  rcases hSol₂ with ⟨_, _, dtU₂, _, hd₂, hpde₂⟩
  have hP_unif : ∀ t ∈ Icc 0 T, ∀ i j : Fin m, (companionMatrixSym Aprin i j t).IsUniform := by
    intro t ht i j; rw [companionMatrixSym_def]; split_ifs
    · exact isUniform_japaneseBracket 1
    · exact Symbol.isUniform_zero
    · rw [bPrincipalSym_def, bFullSym_def]
      exact ((hAprin j t ht).comp (isUniform_japaneseBracket _)).inclusion _
  have hL_unif : ∀ t ∈ Icc 0 T, ∀ i j : Fin m, (lowerOrderMatrixSym Bdiff i j t).IsUniform := by
    intro t ht i j; rw [lowerOrderMatrixSym_def]; split_ifs
    exacts [Symbol.isUniform_zero, hBdiff j t ht]
  intro ⟨kv, hkv⟩
  induction kv with
  | zero => intro t ht; exact h0 ⟨0, hkv⟩ rfl t ht
  | succ kv ih =>
    intro t ht
    have hk₁ : kv < m := Nat.lt_of_succ_lt hkv
    let k₁ : Fin m := ⟨kv, hk₁⟩
    let k₂ : Fin m := ⟨kv + 1, hkv⟩
    have hlt : k₁.1 + 1 < m := hkv
    have hprev : ∀ τ ∈ Icc 0 T, (U₁ k₁ τ).toDistr = (U₂ k₁ τ).toDistr := ih hk₁
    let incLow : H^{s₂ + (k₁.1 : ℝ) - 1}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s₁ + (k₁.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
      BesselPotentialSpace.inclusion (by linarith)
    have hd₂' := clm_comp_hasDerivWithinAt incLow (hd₂ k₁ t ht)
    have heq_on : ∀ τ ∈ Icc 0 T,
        BesselPotentialSpace.inclusion (by linarith : s₁ + (k₁.1 : ℝ) - 1 ≤ s₁ + (k₁.1 : ℝ))
          (U₁ k₁ τ) =
        incLow (BesselPotentialSpace.inclusion
          (by linarith : s₂ + (k₁.1 : ℝ) - 1 ≤ s₂ + (k₁.1 : ℝ)) (U₂ k₁ τ)) := fun τ hτ ↦ by
      apply BesselPotentialSpace.ext
      simp only [incLow, BesselPotentialSpace.toDistr_inclusion, hprev τ hτ]
    have hmem : ∀ᶠ τ in 𝓝[Icc 0 T] t, τ ∈ Icc 0 T := eventually_mem_nhdsWithin
    have hd₁_eq : HasDerivWithinAt
        (fun τ ↦ BesselPotentialSpace.inclusion
          (by linarith : s₁ + (k₁.1 : ℝ) - 1 ≤ s₁ + (k₁.1 : ℝ)) (U₁ k₁ τ))
        (incLow (dtU₂ k₁ t)) (Icc 0 T) t :=
      hd₂'.congr_of_eventuallyEq
        (hmem.mono fun τ hτ ↦ heq_on τ hτ)
        (heq_on t ht)
    have hdt_eq : dtU₁ k₁ t = incLow (dtU₂ k₁ t) :=
      UniqueDiffWithinAt.eq_deriv (Icc 0 T) ((uniqueDiffOn_Icc hT) t ht) (hd₁ k₁ t ht) hd₁_eq
    have heq₁ := hpde₁ t ht (hP_unif t ht) (hL_unif t ht) k₁
    have heq₂ := hpde₂ t ht (hP_unif t ht) (hL_unif t ht) k₁
    have hrow_L₁ : ∑ j : Fin m, (sobolevMap (s₁ + (j.1 : ℝ))
        (lowerOrderMatrixSym Bdiff k₁ j t) (hL_unif t ht k₁ j) (U₁ j t)).toDistr = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [toDistr_sobolevMap_congr_sym _ (hL_unif t ht k₁ j) Symbol.isUniform_zero
        (by simp [lowerOrderMatrixSym_def, hlt]), sobolevMap_zero]; simp
    have hrow_L₂ : ∑ j : Fin m, (sobolevMap (s₂ + (j.1 : ℝ))
        (lowerOrderMatrixSym Bdiff k₁ j t) (hL_unif t ht k₁ j) (U₂ j t)).toDistr = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [toDistr_sobolevMap_congr_sym _ (hL_unif t ht k₁ j) Symbol.isUniform_zero
        (by simp [lowerOrderMatrixSym_def, hlt]), sobolevMap_zero]; simp
    have hrow_P₁ : ∑ j : Fin m, (sobolevMap (s₁ + (j.1 : ℝ))
        (companionMatrixSym Aprin k₁ j t) (hP_unif t ht k₁ j) (U₁ j t)).toDistr =
        (japaneseBracketCLM (s₁ + (k₂.1 : ℝ)) 1 (U₁ k₂ t)).toDistr := by
      rw [Finset.sum_eq_single k₂, japaneseBracketCLM_eq_sobolevMap]
      · exact toDistr_sobolevMap_congr_sym _ (hP_unif t ht k₁ k₂) (isUniform_japaneseBracket 1)
          (by simp [companionMatrixSym_def, hlt, k₁, k₂]) _
      · intro j _ hjk₂
        have hne : j.1 ≠ k₁.1 + 1 := fun h ↦ hjk₂ (Fin.ext h)
        rw [toDistr_sobolevMap_congr_sym _ (hP_unif t ht k₁ j) Symbol.isUniform_zero
          (by simp [companionMatrixSym_def, hlt, hne]), sobolevMap_zero]; simp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hrow_P₂ : ∑ j : Fin m, (sobolevMap (s₂ + (j.1 : ℝ))
        (companionMatrixSym Aprin k₁ j t) (hP_unif t ht k₁ j) (U₂ j t)).toDistr =
        (japaneseBracketCLM (s₂ + (k₂.1 : ℝ)) 1 (U₂ k₂ t)).toDistr := by
      rw [Finset.sum_eq_single k₂, japaneseBracketCLM_eq_sobolevMap]
      · exact toDistr_sobolevMap_congr_sym _ (hP_unif t ht k₁ k₂) (isUniform_japaneseBracket 1)
          (by simp [companionMatrixSym_def, hlt, k₁, k₂]) _
      · intro j _ hjk₂
        have hne : j.1 ≠ k₁.1 + 1 := fun h ↦ hjk₂ (Fin.ext h)
        rw [toDistr_sobolevMap_congr_sym _ (hP_unif t ht k₁ j) Symbol.isUniform_zero
          (by simp [companionMatrixSym_def, hlt, hne]), sobolevMap_zero]; simp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hrow_P₁, hrow_L₁, hF₁ k₁ hlt t ht, add_zero, BesselPotentialSpace.toDistr_zero, add_zero]
      at heq₁
    rw [hrow_P₂, hrow_L₂, hF₂ k₁ hlt t ht, add_zero, BesselPotentialSpace.toDistr_zero, add_zero]
      at heq₂
    have hjb_eq : (japaneseBracketCLM (s₁ + (k₂.1 : ℝ)) 1 (U₁ k₂ t)).toDistr =
        (japaneseBracketCLM (s₂ + (k₂.1 : ℝ)) 1 (U₂ k₂ t)).toDistr := by
      rw [← heq₁, ← heq₂, hdt_eq]; simp [incLow]
    let incK₂ : H^{s₂ + (k₂.1 : ℝ)}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s₁ + (k₂.1 : ℝ)}(CoordinateSpace n, ℂ) :=
      BesselPotentialSpace.inclusion (by linarith)
    have hcomm : japaneseBracketCLM (s₁ + (k₂.1 : ℝ)) 1 (incK₂ (U₂ k₂ t)) =
        BesselPotentialSpace.inclusion (by linarith)
          (japaneseBracketCLM (s₂ + (k₂.1 : ℝ)) 1 (U₂ k₂ t)) := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_inclusion, japaneseBracketCLM_eq_sobolevMap,
        japaneseBracketCLM_eq_sobolevMap]
      have hc := congrArg (fun M ↦ (M (U₂ k₂ t)).toDistr)
        (inclusion_comp_sobolevMap (by linarith : s₁ + (k₂.1 : ℝ) ≤ s₂ + (k₂.1 : ℝ))
          (japaneseBracket n ℂ 1) (isUniform_japaneseBracket 1))
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        incK₂] using hc.symm
    have heq_bessel : japaneseBracketCLM (s₁ + (k₂.1 : ℝ)) 1 (U₁ k₂ t) =
        japaneseBracketCLM (s₁ + (k₂.1 : ℝ)) 1 (incK₂ (U₂ k₂ t)) := by
      apply BesselPotentialSpace.ext
      rw [hcomm, BesselPotentialSpace.toDistr_inclusion, hjb_eq]
    have hinv := congrArg (fun v ↦ (japaneseBracketCLM (s₁ + (k₂.1 : ℝ) - 1) (-1) v).copy
        (s₁ + (k₂.1 : ℝ)) (by ring)) heq_bessel
    simp only [japaneseBracketCLM_neg_cancel] at hinv
    simpa only [incK₂, BesselPotentialSpace.toDistr_inclusion] using
      congrArg BesselPotentialSpace.toDistr hinv

/-- **Smooth (`H^∞`) Companion Reduction (`u ↔ U`)**:
under `IsHigherOrderHyperbolicOp`, a distribution trajectory `u` solves `IsHigherOrderSmoothSol`
if and only if `u(t) ∈ H^∞(ℝⁿ, ℂ)` for all `t` and there exists a smooth first-order companion
solution `U` (`IsSmoothUpperTriangularSol` for `(companionMatrixSym Aprin,
lowerOrderMatrixSym Bdiff)`) with initial data `companionInitSmooth g hg`, forcing
`companionForceSmooth f`, and bottom-component recovery `u(t) = ⟨D_x⟩^{-(m - 1)} U_0(t)` on
`[0, T]`. -/
theorem isHigherOrderSmoothSol_iff_exists_smoothCompanionSol {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (g : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) :
    IsHigherOrderSmoothSol T A g hg f hf u ↔
      (∀ t, MemSmoothSobolev (u t)) ∧
      ∃ U : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ),
        ∃ hU : ∀ k t, MemSmoothSobolev (U k t),
          IsSmoothUpperTriangularSol T (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff)
            (companionInitSmooth g hg) (memSmoothSobolev_companionInitSmooth g hg)
            (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf) U ∧
          ∀ k : Fin m, k.1 = 0 → ∀ t ∈ Icc 0 T,
            u t = shiftSmooth (-((m : ℝ) - 1 - (k.1 : ℝ))) (U k t) (hU k t) := by
  rw [isHigherOrderSmoothSol_iff]
  have hAprinU : ∀ j : Fin m, ∀ t ∈ Icc 0 T, (Aprin j t).IsUniform :=
    fun j _ ht ↦ (hHyp.2.2.2.2.1 j).isUniform ht
  have hBdiffU : ∀ j : Fin m, ∀ t ∈ Icc 0 T, (Bdiff j t).IsUniform :=
    fun j _ ht ↦ (hHyp.2.2.2.2.2.2.1 j).isUniform ht
  have hU₀_eq : ∀ (s : ℝ) (k : Fin m),
      (memSmoothSobolev_companionInitSmooth g hg k).toBessel (s + (k.1 : ℝ)) =
        companionInitSobolev s (fun j ↦ (hg j).toBessel (s + (m : ℝ) - 1)) k := fun s k ↦ by
    apply BesselPotentialSpace.ext
    rw [MemSmoothSobolev.toDistr_toBessel]
    change companionInitSmooth g hg k =
      (BesselPotentialSpace.inclusion
        (by linarith : s + (k.1 : ℝ) ≤ s + (m : ℝ) - 1 - ((m : ℝ) - 1 - (k.1 : ℝ)))
        (japaneseBracketCLM (s + (m : ℝ) - 1) ((m : ℝ) - 1 - (k.1 : ℝ))
          ((hg k).toBessel (s + (m : ℝ) - 1)))).toDistr
    rw [BesselPotentialSpace.toDistr_inclusion]
    have htb := congrArg BesselPotentialSpace.toDistr
      (toBessel_shiftSmooth (s + (k.1 : ℝ)) ((m : ℝ) - 1 - (k.1 : ℝ)) (g k) (hg k))
    simp only [MemSmoothSobolev.toDistr_toBessel, BesselPotentialSpace.toDistr_inclusion] at htb
    rw [companionInitSmooth_def, htb]
    exact toDistr_japaneseBracketCLM_congr_input (by ring) _ _ _ (by simp)
  have hF_eq : ∀ (s : ℝ) (k : Fin m) (t : ℝ),
      (memSmoothSobolev_companionForceSmooth f hf k t).toBessel (s + (k.1 : ℝ)) =
        companionForceSobolev s (fun τ ↦ (hf τ).toBessel (s + (m : ℝ) - 1)) k t := fun s k t ↦ by
    apply BesselPotentialSpace.ext
    change ((memSmoothSobolev_companionForceSmooth f hf k t).toBessel (s + (k.1 : ℝ))).toDistr =
      (if hk : k.1 + 1 < m then 0
        else BesselPotentialSpace.inclusion (by
            have hlast : k.1 + 1 = m := by have := k.isLt; omega
            have hcast : (k.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hlast
            linarith) ((hf t).toBessel (s + (m : ℝ) - 1))).toDistr
    by_cases hk : k.1 + 1 < m <;> simp [companionForceSmooth_def, hk]
  constructor
  · rintro ⟨hu, hSol⟩
    refine ⟨hu, ?_⟩
    have hex : ∀ s : ℝ, ∃ Us : ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ),
        IsCompanionSystemSol T s Aprin Bdiff
          (fun k ↦ (memSmoothSobolev_companionInitSmooth g hg k).toBessel (s + (k.1 : ℝ)))
          (fun k t ↦ (memSmoothSobolev_companionForceSmooth f hf k t).toBessel (s + (k.1 : ℝ)))
          Us ∧
        ∀ k : Fin m, k.1 = 0 → ∀ t ∈ Icc 0 T,
          (hu t).toBessel (s + (m : ℝ) - 1) = BesselPotentialSpace.inclusion
            (by linarith : s + (m : ℝ) - 1 ≤ s + (k.1 : ℝ) - (-((m : ℝ) - 1 - (k.1 : ℝ))))
            (japaneseBracketCLM (s + (k.1 : ℝ)) (-((m : ℝ) - 1 - (k.1 : ℝ))) (Us k t)) := by
      intro s
      have hiff := (isHigherOrderSobolevSol_iff_exists_companionSol hHyp s
        (fun k ↦ (hg k).toBessel (s + (m : ℝ) - 1))
        (fun t ↦ (hf t).toBessel (s + (m : ℝ) - 1))
        (fun t ↦ (hu t).toBessel (s + (m : ℝ) - 1))).mp (hSol s)
      obtain ⟨Us, hUs, hrec⟩ := hiff
      refine ⟨Us, ?_, hrec⟩
      simpa only [funext (hU₀_eq s), funext fun k ↦ funext (hF_eq s k)] using hUs
    choose Ufam hUfam hrec using hex
    have hU0_compat : ∀ {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (k : Fin m), k.1 = 0 → ∀ t ∈ Icc 0 T,
        (Ufam s₁ k t).toDistr = (Ufam s₂ k t).toDistr := by
      intro s₁ s₂ hs k hk0 t ht
      have hr₁ := congrArg BesselPotentialSpace.toDistr (hrec s₁ k hk0 t ht)
      have hr₂ := congrArg BesselPotentialSpace.toDistr (hrec s₂ k hk0 t ht)
      simp only [MemSmoothSobolev.toDistr_toBessel, BesselPotentialSpace.toDistr_inclusion]
        at hr₁ hr₂
      let incK : H^{s₂ + (k.1 : ℝ)}(CoordinateSpace n, ℂ) →L[ℂ]
          H^{s₁ + (k.1 : ℝ)}(CoordinateSpace n, ℂ) :=
        BesselPotentialSpace.inclusion (by linarith)
      have hcomm : (japaneseBracketCLM (s₁ + (k.1 : ℝ)) (-((m : ℝ) - 1 - (k.1 : ℝ)))
          (incK (Ufam s₂ k t))).toDistr =
          (japaneseBracketCLM (s₂ + (k.1 : ℝ)) (-((m : ℝ) - 1 - (k.1 : ℝ)))
            (Ufam s₂ k t)).toDistr := by
        rw [japaneseBracketCLM_eq_sobolevMap, japaneseBracketCLM_eq_sobolevMap]
        have hc := congrArg (fun M ↦ (M (Ufam s₂ k t)).toDistr)
          (inclusion_comp_sobolevMap (by linarith : s₁ + (k.1 : ℝ) ≤ s₂ + (k.1 : ℝ))
            (japaneseBracket n ℂ (-((m : ℝ) - 1 - (k.1 : ℝ)))) (isUniform_japaneseBracket _))
        simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
          incK] using hc.symm
      have heq_bessel : japaneseBracketCLM (s₁ + (k.1 : ℝ)) (-((m : ℝ) - 1 - (k.1 : ℝ)))
          (Ufam s₁ k t) =
          japaneseBracketCLM (s₁ + (k.1 : ℝ)) (-((m : ℝ) - 1 - (k.1 : ℝ)))
            (incK (Ufam s₂ k t)) := by
        apply BesselPotentialSpace.ext
        rw [hcomm, ← hr₁, ← hr₂]
      have hinv := congrArg (fun v ↦ (japaneseBracketCLM
          (s₁ + (k.1 : ℝ) - (-((m : ℝ) - 1 - (k.1 : ℝ))))
          (-(-((m : ℝ) - 1 - (k.1 : ℝ)))) v).copy (s₁ + (k.1 : ℝ)) (by ring)) heq_bessel
      simp only [japaneseBracketCLM_neg_cancel] at hinv
      simpa only [incK, BesselPotentialSpace.toDistr_inclusion] using
        congrArg BesselPotentialSpace.toDistr hinv
    have hF_top : ∀ (s : ℝ) (k : Fin m), k.1 + 1 < m → ∀ t ∈ Icc 0 T,
        (memSmoothSobolev_companionForceSmooth f hf k t).toBessel (s + (k.1 : ℝ)) = 0 := by
      intro s k hk t _; rw [hF_eq s k t]; simp [hk]
    have hU_compat : ∀ {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (k : Fin m), ∀ t ∈ Icc 0 T,
        (Ufam s₁ k t).toDistr = (Ufam s₂ k t).toDistr := fun hs ↦
      companionSol_unique_of_zero hHyp.1 hs hAprinU hBdiffU (hF_top _) (hF_top _)
        (hUfam _) (hUfam _) (hU0_compat hs)
    let U : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun k t ↦
      if t ∈ Icc 0 T then (Ufam 0 k t).toDistr else 0
    have hU : ∀ k t, MemSmoothSobolev (U k t) := fun k t ↦ by
      rw [memSmoothSobolev_iff]; intro r
      by_cases ht : t ∈ Icc 0 T
      · simp only [U, ht, ↓reduceIte]
        let s := max 0 r
        have hrs : r ≤ s + (k.1 : ℝ) :=
          (le_max_right 0 r).trans (le_add_of_nonneg_right (Nat.cast_nonneg k.1))
        rw [hU_compat (le_max_left 0 r) k t ht]
        exact (Ufam s k t).memSobolev_toDistr.mono hrs
      · simp only [U, ht, ↓reduceIte]
        exact memSmoothSobolev_iff.mp memSmoothSobolev_zero r
    have hU_on : ∀ (s : ℝ) (k : Fin m), ∀ t ∈ Icc 0 T,
        Ufam s k t = (hU k t).toBessel (s + (k.1 : ℝ)) := fun s k t ht ↦ by
      apply BesselPotentialSpace.ext
      rw [(hU k t).toDistr_toBessel]
      simp only [U, ht, ↓reduceIte]
      rw [hU_compat (le_max_left 0 s) k t ht, ← hU_compat (le_max_right 0 s) k t ht]
    refine ⟨U, hU, ⟨hU, fun s ↦ ?_⟩, fun k hk0 t ht ↦ ?_⟩
    · have hs := hUfam s
      rw [isCompanionSystemSol_iff] at hs
      exact isAnisotropicUpperTriangularSol_congr hHyp.1 hs (hU_on s)
    · have hr := congrArg BesselPotentialSpace.toDistr (hrec 0 k hk0 t ht)
      simp only [MemSmoothSobolev.toDistr_toBessel, BesselPotentialSpace.toDistr_inclusion,
        hU_on 0 k t ht] at hr
      rw [hr]
      have htb := congrArg BesselPotentialSpace.toDistr
        (toBessel_shiftSmooth ((m : ℝ) - 1) (-((m : ℝ) - 1 - (k.1 : ℝ))) (U k t) (hU k t))
      simp only [MemSmoothSobolev.toDistr_toBessel, BesselPotentialSpace.toDistr_inclusion] at htb
      rw [htb]
      exact toDistr_japaneseBracketCLM_congr_input (by ring) _ _ _ (by simp)
  · rintro ⟨hu, U, hU, ⟨hU', hU_sol⟩, hu_rec⟩
    refine ⟨hu, fun s ↦ ?_⟩
    refine (isHigherOrderSobolevSol_iff_exists_companionSol hHyp s
      (fun k ↦ (hg k).toBessel (s + (m : ℝ) - 1))
      (fun t ↦ (hf t).toBessel (s + (m : ℝ) - 1))
      (fun t ↦ (hu t).toBessel (s + (m : ℝ) - 1))).mpr
      ⟨fun k t ↦ (hU' k t).toBessel (s + (k.1 : ℝ)), ?_, fun k hk0 t ht ↦ ?_⟩
    · rw [isCompanionSystemSol_iff]
      simpa only [← funext (hU₀_eq s), ← funext fun k ↦ funext (hF_eq s k)] using hU_sol s
    · apply BesselPotentialSpace.ext
      rw [(hu t).toDistr_toBessel, hu_rec k hk0 t ht, BesselPotentialSpace.toDistr_inclusion]
      have htb := congrArg BesselPotentialSpace.toDistr
        (toBessel_shiftSmooth (s + (m : ℝ) - 1) (-((m : ℝ) - 1 - (k.1 : ℝ))) (U k t) (hU k t))
      simp only [MemSmoothSobolev.toDistr_toBessel, BesselPotentialSpace.toDistr_inclusion] at htb
      rw [htb]
      exact toDistr_japaneseBracketCLM_congr_input (by ring) _ _ _ (by simp)

end SmoothCompanion

end Papers.arxiv_2405_04927
