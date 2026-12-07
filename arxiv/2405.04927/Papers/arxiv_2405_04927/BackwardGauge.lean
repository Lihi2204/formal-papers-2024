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

public import Papers.arxiv_2405_04927.SchurTimeDeriv

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Backward Smooth (`H^∞`) Schur Gauge Transformation (`U ↦ V = Op(T⁻¹) U`)

Formalizes the backward operator-level Schur transformation `V(t) = Op(T⁻¹(t)) U(t)` of Garetto
and Sabitbek (`arXiv:2405.04927v1`) at smooth Sobolev (`H^∞(ℝⁿ, ℂ) = ⋂_{s ∈ ℝ} H^s(ℝⁿ, ℂ)`)
regularity, together with the bidirectional equivalence between `H^∞` companion system solutions
and `H^∞` upper-triangular system solutions and smooth uniqueness on `[0, T]`.

## Main declarations

- `Papers.arxiv_2405_04927.isSmoothUpperTriangularSol_congr`
- `Papers.arxiv_2405_04927.isSmoothUpperTriangularSol_of_isSmoothCompanionSol`
- `Papers.arxiv_2405_04927.isSmoothCompanionSol_iff_isSmoothUpperTriangularSol`
- `Papers.arxiv_2405_04927.companion_smooth_unique_on_Icc`

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Section 3.1, eq. (11) (lines 715–769): backward gauge substitution `V = T⁻¹ U`
    giving `D_t V = T⁻¹ A T V + T⁻¹ B T V - T⁻¹ (D_t T) V + T⁻¹ F` with `T⁻¹ F = F`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

section BackwardGauge

variable {n m : ℕ}

/-- Smooth (`H^∞`) congruence on `[0, T]` for `IsSmoothUpperTriangularSol`. -/
theorem isSmoothUpperTriangularSol_congr {T : ℝ} (hT : 0 < T)
    {P : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 1} {L : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0}
    {V₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ)} (hV₀ : ∀ k, MemSmoothSobolev (V₀ k))
    {F : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)} (hF : ∀ k t, MemSmoothSobolev (F k t))
    {V₁ V₂ : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)} (hV₂ : ∀ k t, MemSmoothSobolev (V₂ k t))
    (hSol : IsSmoothUpperTriangularSol T P L V₀ hV₀ F hF V₁)
    (heq : ∀ k : Fin m, ∀ t ∈ Icc 0 T, V₁ k t = V₂ k t) :
    IsSmoothUpperTriangularSol T P L V₀ hV₀ F hF V₂ := by
  rcases hSol with ⟨hV₁, hV₁_sol⟩
  refine ⟨hV₂, fun s ↦ isAnisotropicUpperTriangularSol_congr hT (hV₁_sol s) fun k t ht ↦ ?_⟩
  apply BesselPotentialSpace.ext
  rw [(hV₁ k t).toDistr_toBessel, (hV₂ k t).toDistr_toBessel, heq k t ht]

/-- Spatial constancy of `schurInvSym lam` on `[0, T]` from `IsHigherOrderHyperbolicOp`. -/
theorem isSpatialConst_schurInvSym_of_hyp {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (a b : Fin m) (t : ℝ) (ht : t ∈ Icc 0 T) : IsSpatialConst (schurInvSym lam a b t) :=
  isSpatialConst_schurInvSym (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b

/-- Uniformity of `schurInvSym lam` at `t = 0` from `IsHigherOrderHyperbolicOp`. -/
theorem isUniform_schurInvSym_zero_of_hyp {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (a b : Fin m) : (schurInvSym lam a b 0).IsUniform :=
  (isSpatialConst_schurInvSym_of_hyp hHyp a b 0 ⟨le_rfl, hHyp.1.le⟩).isUniform

/-- Backward smooth gauge transformation (`U ↦ V = Op(T⁻¹) U`): under
`IsHigherOrderHyperbolicOp`, if `U` is an `H^∞` solution of the companion system
`(companionMatrixSym Aprin, lowerOrderMatrixSym Bdiff)` with initial data `U₀` and forcing
`companionForceSmooth f`, then `V(t) = Op(T⁻¹(t)) U(t)` is an `H^∞` solution of
`(upperTriPrincipalSym lam, transformedLowerSym lam dlam Bdiff)` with initial data `Op(T⁻¹(0)) U₀`
and the same forcing `companionForceSmooth f` (since `(T⁻¹)_{m-1, m-1} = 1` gives
`Op(T⁻¹) F = F`). -/
theorem isSmoothUpperTriangularSol_of_isSmoothCompanionSol {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (U₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hU₀ : ∀ k, MemSmoothSobolev (U₀ k))
    (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (U : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hU : ∀ k t, MemSmoothSobolev (U k t))
    (hSol : IsSmoothUpperTriangularSol T (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff)
      U₀ hU₀ (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf) U) :
    IsSmoothUpperTriangularSol T (upperTriPrincipalSym lam) (transformedLowerSym lam dlam Bdiff)
      (applySym0Vec (fun a b ↦ schurInvSym lam a b 0)
        (isUniform_schurInvSym_zero_of_hyp hHyp) U₀ hU₀)
      (memSmoothSobolev_applySym0Vec _ (isUniform_schurInvSym_zero_of_hyp hHyp) U₀ hU₀)
      (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf)
      (cutApplySym0Vec T (schurInvSym lam) (isSpatialConst_schurInvSym_of_hyp hHyp) U hU) := by
  let hTinv0 := isUniform_schurInvSym_zero_of_hyp hHyp
  let V := cutApplySym0Vec T (schurInvSym lam) (isSpatialConst_schurInvSym_of_hyp hHyp) U hU
  rcases hSol with ⟨hU', hU_sol⟩
  have hT_pos : 0 < T := hHyp.1
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hTi_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (schurInvSym lam a b t) :=
    fun a b t ht ↦ isSpatialConst_schurInvSym (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b
  have hdTi_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T,
      IsSpatialConst (schurInvDerivSym lam dlam a b t) :=
    fun a b t ht ↦ isSpatialConst_schurInvDerivSym
      (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht)
      (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.2.1 r t ht) a b
  have hM_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (schurMatrixSym lam a b t) :=
    fun a b t ht ↦ isSpatialConst_schurMatrixSym (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b
  have hdM_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T,
      IsSpatialConst (schurMatrixDerivSym lam dlam a b t) :=
    fun a b t ht ↦ isSpatialConst_schurMatrixDerivSym
      (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht)
      (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.2.1 r t ht) a b
  have hA_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (companionMatrixSym Aprin a b t) := by
    intro a b t ht; rw [companionMatrixSym_def]; split_ifs
    · exact isSpatialConst_japaneseBracket 1
    · exact isSpatialConst_zero 1
    · rw [bPrincipalSym_def, bFullSym_def]
      exact ((hHyp.2.2.2.2.2.1 b t ht).comp (isSpatialConst_japaneseBracket _)).inclusion _
  have hB_unif : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, (lowerOrderMatrixSym Bdiff a b t).IsUniform := by
    intro a b t ht; rw [lowerOrderMatrixSym_def]; split_ifs
    exacts [Symbol.isUniform_zero, (hHyp.2.2.2.2.2.2.1 b).isUniform ht]
  have hE_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (eMatrixSym lam dlam a b t) := by
    intro a b t ht; rw [eMatrixSym_def]
    refine IsSpatialConst.smul (-I) ?_
    have hsum : ∀ S : Finset (Fin m), IsSpatialConst
        (∑ k ∈ S, mulSym0 (schurInvSym lam a k t) (schurMatrixDerivSym lam dlam k b t)) := by
      intro S; induction S using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact isSpatialConst_zero 0
      | insert c S hc ih =>
        rw [Finset.sum_insert hc]
        exact (isSpatialConst_mulSym0 (hTi_sc a c t ht) (hdM_sc c b t ht)).add ih
    exact hsum Finset.univ
  let Ncut (a b : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
    if t ∈ Icc 0 T then schurInvSym lam a b t else 0
  let dNcut (a b : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
    if t ∈ Icc 0 T then schurInvDerivSym lam dlam a b t else 0
  have hNcut_eq : ∀ (a b : Fin m), ∀ t ∈ Icc 0 T, Ncut a b t = schurInvSym lam a b t :=
    fun a b t ht ↦ by dsimp only [Ncut]; simp only [ht, ↓reduceIte]
  have hdNcut_eq : ∀ (a b : Fin m) {t : ℝ}, t ∈ Icc 0 T →
      dNcut a b t = schurInvDerivSym lam dlam a b t :=
    fun a b {_} ht ↦ by dsimp only [dNcut]; simp only [ht, ↓reduceIte]
  have hcut_all := fun a b : Fin m ↦ hasTimeDerivWithinUniform_cutIcc
    (hasTimeDerivWithinUniform_schurInvSym (S := Icc 0 T) (m := m) hHyp.2.2.2.2.2.2.2.2.1 a b)
    (hTi_sc a b) (hdTi_sc a b)
  have hNcut_sc : ∀ a b : Fin m, ∀ t : ℝ, IsSpatialConst (Ncut a b t) :=
    fun a b ↦ (hcut_all a b).1
  have hdNcut_sc : ∀ a b : Fin m, ∀ t : ℝ, IsSpatialConst (dNcut a b t) :=
    fun a b ↦ (hcut_all a b).2.1
  have hNcut_cont : ∀ a b : Fin m, ContinuousOnUniform (Icc 0 T) (Ncut a b) :=
    fun a b ↦ (hcut_all a b).2.2.1
  have hdNcut_cont : ∀ a b : Fin m, ContinuousOnUniform (Icc 0 T) (dNcut a b) :=
    fun a b ↦ (hcut_all a b).2.2.2.1
  have hNcut_deriv : ∀ a b : Fin m,
      HasTimeDerivWithinUniform (Icc 0 T) (Ncut a b) (dNcut a b) :=
    fun a b ↦ (hcut_all a b).2.2.2.2
  have hNcutU : ∀ a b : Fin m, ∀ t : ℝ, (Ncut a b t).IsUniform :=
    fun a b t ↦ (hNcut_sc a b t).isUniform
  have hdNcutU : ∀ a b : Fin m, ∀ t : ℝ, (dNcut a b t).IsUniform :=
    fun a b t ↦ (hdNcut_sc a b t).isUniform
  have hcutV := memSmoothSobolev_cutApplySym0 (T := T) (schurInvSym lam) hTi_sc U hU
  have hV : ∀ k t, MemSmoothSobolev (V k t) := hcutV.1
  refine ⟨hV, fun s ↦ ?_⟩
  let R : ℝ := s + (m : ℝ) + 1
  obtain ⟨hUR_cont, hUR_0, dtUR, hdtUR_cont, hdtUR_deriv, hpdeR⟩ := hU_sol R
  have hSR : ∀ i j : Fin m, s + (i.1 : ℝ) ≤ R + (j.1 : ℝ) - 0 := fun i j ↦ by
    have := Nat.cast_lt (α := ℝ).mpr i.isLt; have := Nat.cast_nonneg (α := ℝ) j.1; linarith
  have hU_eq_U' : ∀ j t, (hU j t).toBessel (R + (j.1 : ℝ)) =
      (hU' j t).toBessel (R + (j.1 : ℝ)) := fun j t ↦ by
    apply BesselPotentialSpace.ext; simp
  have hV_bessel : ∀ (i : Fin m) (t : ℝ), t ∈ Icc 0 T →
      (hV i t).toBessel (s + (i.1 : ℝ)) =
        ∑ j : Fin m, BesselPotentialSpace.inclusion (hSR i j)
          (sobolevMap (R + (j.1 : ℝ)) (Ncut i j t) (hNcutU i j t)
            ((hU' j t).toBessel (R + (j.1 : ℝ)))) := fun i t ht ↦ by
    simpa only [hU_eq_U'] using hcutV.2 hV s R hSR Ncut hNcut_eq hNcutU i t ht
  let incHi (i j : Fin m) :
      H^{R + (j.1 : ℝ) - 0}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (i.1 : ℝ)}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (hSR i j)
  let incLo (i j : Fin m) :
      H^{R + (j.1 : ℝ) - 1 - 0}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (i.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion
      (by have := Nat.cast_lt (α := ℝ).mpr i.isLt; have := Nat.cast_nonneg (α := ℝ) j.1; linarith)
  let incLo0 (i j : Fin m) :
      H^{R + (j.1 : ℝ) - 0}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (i.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion
      (by have := Nat.cast_lt (α := ℝ).mpr i.isLt; have := Nat.cast_nonneg (α := ℝ) j.1; linarith)
  let dtV (i : Fin m) (t : ℝ) : H^{s + (i.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    ∑ j : Fin m,
      (incLo0 i j (sobolevMap (R + (j.1 : ℝ)) (dNcut i j t) (hdNcutU i j t)
        ((hU' j t).toBessel (R + (j.1 : ℝ)))) +
      incLo i j (sobolevMap (R + (j.1 : ℝ) - 1) (Ncut i j t) (hNcutU i j t) (dtUR j t)))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, dtV, fun i ↦ ?_, fun i t ht ↦ ?_, fun t ht hP hL i ↦ ?_⟩
  · refine (contOn_finSum _ fun j ↦ ?_).congr fun t ht ↦ hV_bessel i t ht
    exact (incHi i j).continuous.comp_continuousOn (ContinuousOn.clm_apply
      ((hNcut_cont i j).continuousOn_sobolevMap (R + (j.1 : ℝ))
        (fun τ _ ↦ hNcut_sc i j τ) (hNcutU i j))
      (hUR_cont j))
  · dsimp only
    rw [hV_bessel i 0 h0_mem]
    apply BesselPotentialSpace.ext
    rw [toDistr_sum_fin, MemSmoothSobolev.toDistr_toBessel, applySym0Vec_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : (hU' j 0).toBessel (R + (j.1 : ℝ)) = (hU₀ j).toBessel (R + (j.1 : ℝ)) := hUR_0 j
    rw [BesselPotentialSpace.toDistr_inclusion, hj0,
      toDistr_sobolevMap_congr_sym _ (hNcutU i j 0) (hTinv0 i j) (hNcut_eq i j 0 h0_mem)]
    by_cases hr : 0 ≤ R + (j.1 : ℝ)
    · exact (toDistr_sobolevMap_bessel_mono hr (schurInvSym lam i j 0) (hTinv0 i j) (hU₀ j)).symm
    · exact toDistr_sobolevMap_bessel_mono (le_of_not_ge hr)
        (schurInvSym lam i j 0) (hTinv0 i j) (hU₀ j)
  · refine contOn_finSum _ fun j ↦ ContinuousOn.add ?_ ?_
    · exact (incLo0 i j).continuous.comp_continuousOn (ContinuousOn.clm_apply
        ((hdNcut_cont i j).continuousOn_sobolevMap (R + (j.1 : ℝ))
          (fun τ _ ↦ hdNcut_sc i j τ) (hdNcutU i j))
        (hUR_cont j))
    · exact (incLo i j).continuous.comp_continuousOn (ContinuousOn.clm_apply
        ((hNcut_cont i j).continuousOn_sobolevMap (R + (j.1 : ℝ) - 1)
          (fun τ _ ↦ hNcut_sc i j τ) (hNcutU i j))
        (hdtUR_cont j))
  · have hmem : ∀ᶠ τ in 𝓝[Icc 0 T] t, τ ∈ Icc 0 T := eventually_mem_nhdsWithin
    have hsum_deriv : HasDerivWithinAt
        (fun τ ↦ ∑ j : Fin m, incLo i j
          (sobolevMap (R + (j.1 : ℝ) - 1) (Ncut i j τ) (hNcutU i j τ)
            (BesselPotentialSpace.inclusion
              (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              ((hU' j τ).toBessel (R + (j.1 : ℝ))))))
        (dtV i t) (Icc 0 T) t :=
      hasDerivWithinAt_finSum _ _ fun j ↦ by
        have hN_op := (hNcut_deriv i j).hasDerivWithinAt_sobolevMap (R + (j.1 : ℝ) - 1)
          (fun τ _ ↦ hNcut_sc i j τ) (fun τ _ ↦ hdNcut_sc i j τ) (hNcutU i j) ht (hdNcutU i j t)
        have hprod := clm_comp_hasDerivWithinAt (incLo i j)
          (clm_apply_hasDerivWithinAt hN_op (hdtUR_deriv j t ht))
        have hd_eq : incLo i j (sobolevMap (R + (j.1 : ℝ) - 1) (dNcut i j t) (hdNcutU i j t)
            (BesselPotentialSpace.inclusion (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              ((hU' j t).toBessel (R + (j.1 : ℝ))))) =
            incLo0 i j (sobolevMap (R + (j.1 : ℝ)) (dNcut i j t) (hdNcutU i j t)
              ((hU' j t).toBessel (R + (j.1 : ℝ)))) := by
          apply BesselPotentialSpace.ext
          have hc := congrArg (fun L ↦ (L ((hU' j t).toBessel (R + (j.1 : ℝ)))).toDistr)
            (inclusion_comp_sobolevMap (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              (dNcut i j t) (hdNcutU i j t))
          simpa only [incLo, incLo0, ContinuousLinearMap.comp_apply,
            BesselPotentialSpace.toDistr_inclusion] using hc.symm
        rw [map_add, hd_eq] at hprod
        exact hprod
    have heq_on : ∀ τ ∈ Icc 0 T,
        BesselPotentialSpace.inclusion (by linarith : s + (i.1 : ℝ) - 1 ≤ s + (i.1 : ℝ))
          ((hV i τ).toBessel (s + (i.1 : ℝ))) =
        ∑ j : Fin m, incLo i j
          (sobolevMap (R + (j.1 : ℝ) - 1) (Ncut i j τ) (hNcutU i j τ)
            (BesselPotentialSpace.inclusion
              (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              ((hU' j τ).toBessel (R + (j.1 : ℝ))))) := fun τ hτ ↦ by
      rw [hV_bessel i τ hτ, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      apply BesselPotentialSpace.ext
      have hc := congrArg (fun L ↦ (L ((hU' j τ).toBessel (R + (j.1 : ℝ)))).toDistr)
        (inclusion_comp_sobolevMap (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
          (Ncut i j τ) (hNcutU i j τ))
      simpa only [incLo, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
        using hc
    exact hsum_deriv.congr_of_eventuallyEq
      (hmem.mono fun τ hτ ↦ by dsimp only; exact heq_on τ hτ)
      (by dsimp only; exact heq_on t ht)
  · let Q : ℝ := R + (m : ℝ)
    have hRQ_k : ∀ k : Fin m, R + (k.1 : ℝ) ≤ Q + (k.1 : ℝ) := fun _ ↦ by
      have := Nat.cast_nonneg (α := ℝ) m; linarith
    have hUQ_eq : ∀ k : Fin m, ∀ {ord : ℝ} (sym : Symbol n ℂ ℂ ord) (hsym : sym.IsUniform),
        (sobolevMap (R + (k.1 : ℝ)) sym hsym ((hU' k t).toBessel (R + (k.1 : ℝ)))).toDistr =
        (sobolevMap (Q + (k.1 : ℝ)) sym hsym ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr :=
      fun k _ sym hsym ↦ toDistr_sobolevMap_bessel_mono (hRQ_k k) sym hsym (hU' k t)
    have hTiU : ∀ a b : Fin m, (schurInvSym lam a b t).IsUniform :=
      fun a b ↦ (hTi_sc a b t ht).isUniform
    have hdTiU : ∀ a b : Fin m, (schurInvDerivSym lam dlam a b t).IsUniform :=
      fun a b ↦ (hdTi_sc a b t ht).isUniform
    have hAU : ∀ a b : Fin m, (companionMatrixSym Aprin a b t).IsUniform :=
      fun a b ↦ (hA_sc a b t ht).isUniform
    have hBU : ∀ a b : Fin m, (lowerOrderMatrixSym Bdiff a b t).IsUniform :=
      fun a b ↦ hB_unif a b t ht
    have hEU : ∀ a b : Fin m, (eMatrixSym lam dlam a b t).IsUniform :=
      fun a b ↦ (hE_sc a b t ht).isUniform
    have hT_last_col : ∀ a b : Fin m, ¬ b.1 + 1 < m →
        schurInvSym lam a b t = if a = b then oneSym0 n else 0 := by
      intro a b hb
      by_cases hab : a = b
      · subst hab; simp [schurInvSym_diag]
      · have hlt : a.1 < b.1 := by
          have := a.isLt; have := b.isLt
          have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
          omega
        simp [hab, schurInvSym_of_lt lam hlt t]
    have hRHS_P : ∑ j : Fin m,
        (sobolevMap (s + (j.1 : ℝ)) (upperTriPrincipalSym lam i j t) (hP i j)
          ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
        ∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ))
            (∑ j : Fin m, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
              ((upperTriPrincipalSym lam i j t).comp (schurInvSym lam j k t)))
            (by
              have hs_u : ∀ S : Finset (Fin m),
                  (∑ j ∈ S, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
                    ((upperTriPrincipalSym lam i j t).comp
                      (schurInvSym lam j k t))).IsUniform := by
                intro S; induction S using Finset.induction_on with
                | empty => simpa using Symbol.isUniform_zero
                | insert a S ha ih =>
                  rw [Finset.sum_insert ha]
                  exact (((hP i a).comp (hTiU a k)).inclusion _).add ih
              exact hs_u Finset.univ)
            ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
      have hj_exp : ∀ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (upperTriPrincipalSym lam i j t) (hP i j)
            ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
          ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ))
              (Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
                ((upperTriPrincipalSym lam i j t).comp (schurInvSym lam j k t)))
              (((hP i j).comp (hTiU j k)).inclusion _)
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
        intro j
        rw [hV_bessel j t ht, map_sum, toDistr_sum_fin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hNc : sobolevMap (R + (k.1 : ℝ)) (Ncut j k t) (hNcutU j k t) =
            sobolevMap (R + (k.1 : ℝ)) (schurInvSym lam j k t) (hTiU j k) := by
          dsimp only [Ncut]; simp only [ht, ↓reduceIte]
        rw [hNc, toDistr_sobolevMap_comp_lift (hRQ_k k) (hSR j k)
          (upperTriPrincipalSym lam i j t) (hP i j)
          (schurInvSym lam j k t) (hTi_sc j k t ht) (hU' k t),
          toDistr_sobolevMap_inclusion]
        exact (toDistr_sobolevMap_inclusion (Q + (k.1 : ℝ)) (by norm_num : (1 : ℝ) + 0 ≤ 1) _
          ((hP i j).comp (hTiU j k)) _).symm
      rw [Finset.sum_congr rfl fun j _ ↦ hj_exp j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
        (fun j ↦ ((hP i j).comp (hTiU j k)).inclusion _) _ _).symm
    have hPTi_eq : ∀ k : Fin m,
        (∑ j : Fin m, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
          ((upperTriPrincipalSym lam i j t).comp (schurInvSym lam j k t))) =
        ∑ j : Fin m, Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          ((schurInvSym lam i j t).comp (companionMatrixSym Aprin j k t)) := by
      intro k
      apply symbol_scalar_ext; intro x ξ
      have hTP := (prop_schur_decomposition hHyp ht).2.1 x ξ
      have hri := schurCompanionTransform_mul_inv m (jbInvScalar ξ)
        (fun r ↦ ((lam r t).coefficient (x, ξ)) 1)
      rw [← evalSymMatrix_schurMatrixSym, ← evalSymMatrix_schurInvSym] at hri
      have hM_eq : evalSymMatrix (m := m) (schurInvSym lam) t x ξ *
          evalSymMatrix (companionMatrixSym Aprin) t x ξ =
          evalSymMatrix (m := m) (upperTriPrincipalSym lam) t x ξ *
          evalSymMatrix (m := m) (schurInvSym lam) t x ξ := by
        calc evalSymMatrix (m := m) (schurInvSym lam) t x ξ *
              evalSymMatrix (companionMatrixSym Aprin) t x ξ
            = evalSymMatrix (m := m) (schurInvSym lam) t x ξ *
                evalSymMatrix (companionMatrixSym Aprin) t x ξ *
                (evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ *
                  evalSymMatrix (m := m) (schurInvSym lam) t x ξ) := by
              rw [hri, Matrix.mul_one]
          _ = (evalSymMatrix (m := m) (schurInvSym lam) t x ξ *
                evalSymMatrix (companionMatrixSym Aprin) t x ξ *
                evalSymMatrix (m := m) (schurMatrixSym lam) t x ξ) *
                evalSymMatrix (m := m) (schurInvSym lam) t x ξ := by
              simp only [Matrix.mul_assoc]
          _ = evalSymMatrix (m := m) (upperTriPrincipalSym lam) t x ξ *
                evalSymMatrix (m := m) (schurInvSym lam) t x ξ := by rw [hTP]
      have hpt := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i k) hM_eq
      simp only [Matrix.mul_apply, evalSymMatrix_apply] at hpt
      simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
        Symbol.coefficient_inclusion, Symbol.coefficient_comp, ContinuousLinearMap.comp_apply]
      have hL_pt : ∀ j : Fin m,
          ((upperTriPrincipalSym lam i j t).coefficient (x, ξ))
            (((schurInvSym lam j k t).coefficient (x, ξ)) 1) =
          (((upperTriPrincipalSym lam i j t).coefficient (x, ξ)) 1) *
            (((schurInvSym lam j k t).coefficient (x, ξ)) 1) := fun j ↦ by
        have h := ((upperTriPrincipalSym lam i j t).coefficient (x, ξ)).map_smul
          (((schurInvSym lam j k t).coefficient (x, ξ)) 1) (1 : ℂ)
        rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h; exact h
      have hR_pt : ∀ j : Fin m,
          ((schurInvSym lam i j t).coefficient (x, ξ))
            (((companionMatrixSym Aprin j k t).coefficient (x, ξ)) 1) =
          (((schurInvSym lam i j t).coefficient (x, ξ)) 1) *
            (((companionMatrixSym Aprin j k t).coefficient (x, ξ)) 1) := fun j ↦ by
        have h := ((schurInvSym lam i j t).coefficient (x, ξ)).map_smul
          (((companionMatrixSym Aprin j k t).coefficient (x, ξ)) 1) (1 : ℂ)
        rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h; exact h
      simp_rw [hL_pt, hR_pt]
      exact hpt.symm
    have hDT_eq_B : ∀ k : Fin m,
        ∑ j : Fin m, mulSym0 (dMatrixSym lam Bdiff i j t) (schurInvSym lam j k t) =
        lowerOrderMatrixSym Bdiff i k t := by
      intro k
      apply symbol_scalar_ext; intro x ξ
      have hinv := sum_schurMatrixSym_mul_schurInvSym (m := m) lam
      by_cases hi : i.1 + 1 < m
      · simp [dMatrixSym_def, lowerOrderMatrixSym_def, hi]
      · simp only [dMatrixSym_def, dLastRowSym_def, lowerOrderMatrixSym_def, hi, ↓reduceIte,
          Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum, coefficient_mulSym0_one]
        calc ∑ j : Fin m, (∑ r : Fin m, (((Bdiff r t).coefficient (x, ξ)) 1) *
                (((schurMatrixSym lam r j t).coefficient (x, ξ)) 1)) *
              (((schurInvSym lam j k t).coefficient (x, ξ)) 1)
            = ∑ r : Fin m, (((Bdiff r t).coefficient (x, ξ)) 1) *
                (∑ j : Fin m, (((schurMatrixSym lam r j t).coefficient (x, ξ)) 1) *
                  (((schurInvSym lam j k t).coefficient (x, ξ)) 1)) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp_rw [mul_assoc, ← Finset.mul_sum]
          _ = ((Bdiff k t).coefficient (x, ξ)) 1 := by
              have hdelta : ∀ r : Fin m,
                  (∑ j : Fin m, (((schurMatrixSym lam r j t).coefficient (x, ξ)) 1) *
                    (((schurInvSym lam j k t).coefficient (x, ξ)) 1)) =
                  if r = k then 1 else 0 := fun r ↦ by
                have hs := congrArg (fun S ↦ (S.coefficient (x, ξ)) 1) (hinv r k t)
                simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
                  coefficient_mulSym0_one] at hs
                rw [hs]; split_ifs <;> simp
              simp_rw [hdelta, mul_ite, mul_one, mul_zero]
              simp
    have hETi_eq : ∀ k : Fin m,
        ∑ j : Fin m, mulSym0 (eMatrixSym lam dlam i j t) (schurInvSym lam j k t) =
        I • schurInvDerivSym lam dlam i k t := by
      intro k
      apply symbol_scalar_ext; intro x ξ
      have hinv := sum_schurMatrixSym_mul_schurInvSym (m := m) lam
      simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
        coefficient_mulSym0_one, eMatrixSym_def, Symbol.coefficient_smul, Pi.smul_apply,
        FunLike.coe_smul, smul_eq_mul]
      calc ∑ j : Fin m, ((-I) * ∑ r : Fin m, (((schurInvSym lam i r t).coefficient (x, ξ)) 1) *
              (((schurMatrixDerivSym lam dlam r j t).coefficient (x, ξ)) 1)) *
            (((schurInvSym lam j k t).coefficient (x, ξ)) 1)
          = (-I) * ∑ j : Fin m,
              (∑ r : Fin m, (((schurInvSym lam i r t).coefficient (x, ξ)) 1) *
                (((schurMatrixDerivSym lam dlam r j t).coefficient (x, ξ)) 1)) *
              (((schurInvSym lam j k t).coefficient (x, ξ)) 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (-I) * (-∑ r : Fin m,
              (((schurInvDerivSym lam dlam i r t).coefficient (x, ξ)) 1) *
              (∑ j : Fin m, (((schurMatrixSym lam r j t).coefficient (x, ξ)) 1) *
                (((schurInvSym lam j k t).coefficient (x, ξ)) 1))) := by
            congr 1
            have hinner : ∀ j : Fin m,
                (∑ r : Fin m, (((schurInvSym lam i r t).coefficient (x, ξ)) 1) *
                  (((schurMatrixDerivSym lam dlam r j t).coefficient (x, ξ)) 1)) =
                -(∑ r : Fin m, (((schurInvDerivSym lam dlam i r t).coefficient (x, ξ)) 1) *
                  (((schurMatrixSym lam r j t).coefficient (x, ξ)) 1)) := fun j ↦ by
              have hdt_j := congrArg (fun S ↦ (S.coefficient (x, ξ)) 1)
                (sum_schurInvDerivSym_mul_schurMatrixSym_add hT_pos
                  hHyp.2.2.2.2.2.2.2.2.1 i j ht)
              simp only [Symbol.coefficient_add, Symbol.coefficient_sum, Pi.add_apply,
                Finset.sum_apply, FunLike.coe_sum, add_apply, coefficient_mulSym0_one,
                Symbol.coefficient_zero, Pi.zero_apply, zero_apply] at hdt_j
              exact eq_neg_of_add_eq_zero_right hdt_j
            simp_rw [hinner, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
            rw [Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = (-I) * (-(((schurInvDerivSym lam dlam i k t).coefficient (x, ξ)) 1)) := by
            congr 2
            have hdelta : ∀ r : Fin m,
                (∑ j : Fin m, (((schurMatrixSym lam r j t).coefficient (x, ξ)) 1) *
                  (((schurInvSym lam j k t).coefficient (x, ξ)) 1)) =
                if r = k then 1 else 0 := fun r ↦ by
              have hs := congrArg (fun S ↦ (S.coefficient (x, ξ)) 1) (hinv r k t)
              simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
                coefficient_mulSym0_one] at hs
              rw [hs]; split_ifs <;> simp
            simp_rw [hdelta, mul_ite, mul_one, mul_zero]
            simp
        _ = I * (((schurInvDerivSym lam dlam i k t).coefficient (x, ξ)) 1) := by ring
    dsimp only [dtV]
    rw [toDistr_sum_fin, Finset.smul_sum]
    have hj_term : ∀ j : Fin m,
        (-I : ℂ) • ((incLo0 i j (sobolevMap (R + (j.1 : ℝ)) (dNcut i j t) (hdNcutU i j t)
            ((hU' j t).toBessel (R + (j.1 : ℝ))))) +
          incLo i j (sobolevMap (R + (j.1 : ℝ) - 1) (Ncut i j t) (hNcutU i j t)
            (dtUR j t))).toDistr =
        (sobolevMap (Q + (j.1 : ℝ)) ((-I : ℂ) • schurInvDerivSym lam dlam i j t)
          (hdTiU i j |>.smul _) ((hU' j t).toBessel (Q + (j.1 : ℝ)))).toDistr +
        (∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ))
            (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
              ((schurInvSym lam i j t).comp (companionMatrixSym Aprin j k t)))
            (((hTiU i j).comp (hAU j k)).inclusion _)
            ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) +
        (if ¬ j.1 + 1 < m ∧ i = j then
          ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr
        else 0) +
        (if ¬ j.1 + 1 < m ∧ i = j then
          ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr
        else 0) := by
      intro j
      rw [BesselPotentialSpace.toDistr_add, smul_add]
      simp only [incLo0, incLo, BesselPotentialSpace.toDistr_inclusion]
      have hdN_eq : (-I : ℂ) • (sobolevMap (R + (j.1 : ℝ)) (dNcut i j t) (hdNcutU i j t)
          ((hU' j t).toBessel (R + (j.1 : ℝ)))).toDistr =
          (sobolevMap (Q + (j.1 : ℝ)) ((-I : ℂ) • schurInvDerivSym lam dlam i j t)
            (hdTiU i j |>.smul _) ((hU' j t).toBessel (Q + (j.1 : ℝ)))).toDistr := by
        rw [toDistr_sobolevMap_congr_sym _ (hdNcutU i j t) (hdTiU i j) (hdNcut_eq i j ht),
          ← BesselPotentialSpace.toDistr_smul, ← smul_apply,
          ← sobolevMap_smul (R + (j.1 : ℝ)) (-I) (hdTiU i j)]
        exact hUQ_eq j _ _
      rw [hdN_eq]
      have hN_smul : (-I : ℂ) • (sobolevMap (R + (j.1 : ℝ) - 1) (Ncut i j t) (hNcutU i j t)
          (dtUR j t)).toDistr =
          (sobolevMap (R + (j.1 : ℝ) - 1) (schurInvSym lam i j t) (hTiU i j)
            ((-I : ℂ) • dtUR j t)).toDistr := by
        rw [toDistr_sobolevMap_congr_sym _ (hNcutU i j t) (hTiU i j) (hNcut_eq i j t ht),
          map_smul, BesselPotentialSpace.toDistr_smul]
      rw [hN_smul]
      let rhsJ : H^{R + (j.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
        (∑ k : Fin m, BesselPotentialSpace.inclusion
          (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
              linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 1)
          (sobolevMap (Q + (k.1 : ℝ)) (companionMatrixSym Aprin j k t) (hAU j k)
            ((hU' k t).toBessel (Q + (k.1 : ℝ))))) +
        (∑ k : Fin m, BesselPotentialSpace.inclusion
          (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
              linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 0)
          (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff j k t) (hBU j k)
            ((hU' k t).toBessel (Q + (k.1 : ℝ))))) +
        BesselPotentialSpace.inclusion (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
          ((memSmoothSobolev_companionForceSmooth f hf j t).toBessel (R + (j.1 : ℝ)))
      have hrhs_eq : (-I : ℂ) • dtUR j t = rhsJ := by
        apply BesselPotentialSpace.ext
        rw [BesselPotentialSpace.toDistr_smul, hpdeR t ht hAU hBU j]
        dsimp only [rhsJ]
        simp only [BesselPotentialSpace.toDistr_add, toDistr_sum_fin,
          BesselPotentialSpace.toDistr_inclusion, MemSmoothSobolev.toDistr_toBessel]
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ hUQ_eq k _ _
        · exact Finset.sum_congr rfl fun k _ ↦ hUQ_eq k _ _
      rw [hrhs_eq]
      dsimp only [rhsJ]
      simp only [map_add, map_sum, BesselPotentialSpace.toDistr_add, toDistr_sum_fin]
      have hA_part : ∀ k : Fin m,
          (sobolevMap (R + (j.1 : ℝ) - 1) (schurInvSym lam i j t) (hTiU i j)
            (BesselPotentialSpace.inclusion
              (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                  linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 1)
              (sobolevMap (Q + (k.1 : ℝ)) (companionMatrixSym Aprin j k t) (hAU j k)
                ((hU' k t).toBessel (Q + (k.1 : ℝ)))))).toDistr =
          (sobolevMap (Q + (k.1 : ℝ))
            (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
              ((schurInvSym lam i j t).comp (companionMatrixSym Aprin j k t)))
            (((hTiU i j).comp (hAU j k)).inclusion _)
            ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := fun k ↦ by
        rw [toDistr_sobolevMap_comp_lift (le_rfl : Q + (k.1 : ℝ) ≤ Q + (k.1 : ℝ))
          (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
              linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 1)
          (schurInvSym lam i j t) (hTiU i j)
          (companionMatrixSym Aprin j k t) (hA_sc j k t ht) (hU' k t),
          toDistr_sobolevMap_inclusion]
        exact (toDistr_sobolevMap_inclusion (Q + (k.1 : ℝ)) (by norm_num : (0 : ℝ) + 1 ≤ 1) _
          ((hTiU i j).comp (hAU j k)) _).symm
      have hB_sum_distr : ∑ k : Fin m,
          (sobolevMap (R + (j.1 : ℝ) - 1) (schurInvSym lam i j t) (hTiU i j)
            (BesselPotentialSpace.inclusion
              (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                  linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 0)
              (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff j k t) (hBU j k)
                ((hU' k t).toBessel (Q + (k.1 : ℝ)))))).toDistr =
          if ¬ j.1 + 1 < m ∧ i = j then
            ∑ k : Fin m,
              (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
                ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr
          else 0 := by
        by_cases hj : j.1 + 1 < m
        · simp only [hj, not_true_eq_false, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hB0 : sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff j k t) (hBU j k)
              ((hU' k t).toBessel (Q + (k.1 : ℝ))) = 0 := by
            apply BesselPotentialSpace.ext
            rw [toDistr_sobolevMap_congr_sym _ (hBU j k) Symbol.isUniform_zero
              (by simp [lowerOrderMatrixSym_def, hj]), sobolevMap_zero]; simp
          simp [hB0]
        · have hTij := hT_last_col i j hj
          by_cases hij : i = j
          · subst hij
            simp only [hj, not_false_eq_true, true_and, ↓reduceIte]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hc := congrArg (fun L ↦ (L (sobolevMap (Q + (k.1 : ℝ))
                (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
                ((hU' k t).toBessel (Q + (k.1 : ℝ))))).toDistr)
              (inclusion_comp_sobolevMap
                (by have := Nat.cast_lt (α := ℝ).mpr i.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                    linarith : R + (i.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 0)
                (schurInvSym lam i i t) (hTiU i i))
            simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
            rw [← hc, toDistr_sobolevMap_congr_sym _ (hTiU i i) isUniform_oneSym0
              (schurInvSym_diag lam i t), toDistr_sobolevMap_oneSym0]
          · simp only [hj, hij, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hT0_ij : schurInvSym lam i j t = 0 := by simp [hTij, hij]
            rw [toDistr_sobolevMap_congr_sym _ (hTiU i j) Symbol.isUniform_zero hT0_ij,
              sobolevMap_zero]; simp
      have hF_part :
          (sobolevMap (R + (j.1 : ℝ) - 1) (schurInvSym lam i j t) (hTiU i j)
            (BesselPotentialSpace.inclusion (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              ((memSmoothSobolev_companionForceSmooth f hf j t).toBessel
                (R + (j.1 : ℝ))))).toDistr =
          if ¬ j.1 + 1 < m ∧ i = j then
            ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr
          else 0 := by
        by_cases hj : j.1 + 1 < m
        · have hF0 : (memSmoothSobolev_companionForceSmooth f hf j t).toBessel (R + (j.1 : ℝ)) =
              0 := by apply BesselPotentialSpace.ext; simp [companionForceSmooth_def, hj]
          simp [hj, hF0]
        · have hTij := hT_last_col i j hj
          by_cases hij : i = j
          · subst hij
            simp only [hj, not_false_eq_true, true_and, ↓reduceIte]
            have hc := congrArg (fun L ↦
                (L ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel
                  (R + (i.1 : ℝ)))).toDistr)
              (inclusion_comp_sobolevMap (by linarith : R + (i.1 : ℝ) - 1 ≤ R + (i.1 : ℝ))
                (schurInvSym lam i i t) (hTiU i i))
            simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
            rw [← hc, toDistr_sobolevMap_congr_sym _ (hTiU i i) isUniform_oneSym0
                (schurInvSym_diag lam i t), toDistr_sobolevMap_oneSym0,
              MemSmoothSobolev.toDistr_toBessel, MemSmoothSobolev.toDistr_toBessel]
          · simp only [hj, hij, and_false, ↓reduceIte]
            have hT0_ij : schurInvSym lam i j t = 0 := by simp [hTij, hij]
            rw [toDistr_sobolevMap_congr_sym _ (hTiU i j) Symbol.isUniform_zero hT0_ij,
              sobolevMap_zero]; simp
      rw [Finset.sum_congr rfl fun k _ ↦ hA_part k, hB_sum_distr, hF_part]
      abel
    have hRHS_D : ∑ j : Fin m,
        (sobolevMap (s + (j.1 : ℝ)) (dMatrixSym lam Bdiff i j t)
          ((continuousOnUniform_dMatrixSym
            (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
            hHyp.2.2.2.2.2.2.1 i j).isUniform ht)
          ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
        ∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
            ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
      have hj_exp : ∀ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (dMatrixSym lam Bdiff i j t)
            ((continuousOnUniform_dMatrixSym
              (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
              hHyp.2.2.2.2.2.2.1 i j).isUniform ht)
            ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
          if hi : i.1 + 1 < m then 0
          else ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ))
              (mulSym0 (dMatrixSym lam Bdiff i j t) (schurInvSym lam j k t))
              (isUniform_mulSym0 ((continuousOnUniform_dMatrixSym
                (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                hHyp.2.2.2.2.2.2.1 i j).isUniform ht) (hTiU j k))
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
        intro j
        by_cases hi : i.1 + 1 < m
        · simp only [hi, ↓reduceDIte]
          rw [toDistr_sobolevMap_congr_sym _ _ Symbol.isUniform_zero
            (by simp [dMatrixSym_def, hi]), sobolevMap_zero]; simp
        · simp only [hi, ↓reduceDIte]
          rw [hV_bessel j t ht, map_sum, toDistr_sum_fin]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hNc : sobolevMap (R + (k.1 : ℝ)) (Ncut j k t) (hNcutU j k t) =
              sobolevMap (R + (k.1 : ℝ)) (schurInvSym lam j k t) (hTiU j k) := by
            dsimp only [Ncut]; simp only [ht, ↓reduceIte]
          rw [hNc, toDistr_sobolevMap_comp_lift (hRQ_k k) (hSR j k)
            (dMatrixSym lam Bdiff i j t)
            ((continuousOnUniform_dMatrixSym
              (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
              hHyp.2.2.2.2.2.2.1 i j).isUniform ht)
            (schurInvSym lam j k t) (hTi_sc j k t ht) (hU' k t),
            toDistr_sobolevMap_inclusion]
          exact (toDistr_sobolevMap_inclusion (Q + (k.1 : ℝ)) (by norm_num : (0 : ℝ) + 0 ≤ 0) _
            (((continuousOnUniform_dMatrixSym
              (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
              hHyp.2.2.2.2.2.2.1 i j).isUniform ht).comp (hTiU j k)) _).symm
      by_cases hi : i.1 + 1 < m
      · have hL0 : ∑ j : Fin m,
            (sobolevMap (s + (j.1 : ℝ)) (dMatrixSym lam Bdiff i j t)
              ((continuousOnUniform_dMatrixSym
                (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                hHyp.2.2.2.2.2.2.1 i j).isUniform ht)
              ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simpa [hi] using hj_exp j
        have hR0 : ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [toDistr_sobolevMap_congr_sym _ (hBU i k) Symbol.isUniform_zero
              (by simp [lowerOrderMatrixSym_def, hi]), sobolevMap_zero]; simp
        rw [hL0, hR0]
      · have hL_rw : ∑ j : Fin m,
            (sobolevMap (s + (j.1 : ℝ)) (dMatrixSym lam Bdiff i j t)
              ((continuousOnUniform_dMatrixSym
                (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                hHyp.2.2.2.2.2.2.1 i j).isUniform ht)
              ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
            ∑ j : Fin m, ∑ k : Fin m,
              (sobolevMap (Q + (k.1 : ℝ))
                (mulSym0 (dMatrixSym lam Bdiff i j t) (schurInvSym lam j k t))
                (isUniform_mulSym0 ((continuousOnUniform_dMatrixSym
                  (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                  hHyp.2.2.2.2.2.2.1 i j).isUniform ht) (hTiU j k))
                ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr :=
          Finset.sum_congr rfl fun j _ ↦ by simpa [hi] using hj_exp j
        rw [hL_rw, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
          (fun j ↦ isUniform_mulSym0 ((continuousOnUniform_dMatrixSym
            (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
            hHyp.2.2.2.2.2.2.1 i j).isUniform ht) (hTiU j k)) ((hDT_eq_B k).symm ▸ hBU i k)]
        exact toDistr_sobolevMap_congr_sym _ _ (hBU i k) (hDT_eq_B k) _
    have hRHS_E : ∑ j : Fin m,
        (sobolevMap (s + (j.1 : ℝ)) (eMatrixSym lam dlam i j t) (hEU i j)
          ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
        -∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ)) ((-I : ℂ) • schurInvDerivSym lam dlam i k t)
            (hdTiU i k |>.smul _) ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
      rw [← Finset.sum_neg_distrib]
      have hj_exp : ∀ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (eMatrixSym lam dlam i j t) (hEU i j)
            ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
          ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ))
              (mulSym0 (eMatrixSym lam dlam i j t) (schurInvSym lam j k t))
              (isUniform_mulSym0 (hEU i j) (hTiU j k))
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
        intro j
        rw [hV_bessel j t ht, map_sum, toDistr_sum_fin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hNc : sobolevMap (R + (k.1 : ℝ)) (Ncut j k t) (hNcutU j k t) =
            sobolevMap (R + (k.1 : ℝ)) (schurInvSym lam j k t) (hTiU j k) := by
          dsimp only [Ncut]; simp only [ht, ↓reduceIte]
        rw [hNc, toDistr_sobolevMap_comp_lift (hRQ_k k) (hSR j k)
          (eMatrixSym lam dlam i j t) (hEU i j)
          (schurInvSym lam j k t) (hTi_sc j k t ht) (hU' k t),
          toDistr_sobolevMap_inclusion]
        exact (toDistr_sobolevMap_inclusion (Q + (k.1 : ℝ)) (by norm_num : (0 : ℝ) + 0 ≤ 0) _
          ((hEU i j).comp (hTiU j k)) _).symm
      rw [Finset.sum_congr rfl fun j _ ↦ hj_exp j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg_I : I • schurInvDerivSym lam dlam i k t =
          -((-I : ℂ) • schurInvDerivSym lam dlam i k t) := by
        rw [← neg_smul, neg_neg]
      have hU_et :
          (∑ j : Fin m, mulSym0 (eMatrixSym lam dlam i j t) (schurInvSym lam j k t)).IsUniform :=
        (hETi_eq k).symm ▸ (hdTiU i k |>.smul I)
      rw [← toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
        (fun j ↦ isUniform_mulSym0 (hEU i j) (hTiU j k)) hU_et,
        toDistr_sobolevMap_congr_sym _ hU_et
          (isUniform_neg_sym (hdTiU i k |>.smul (-I))) ((hETi_eq k).trans hneg_I),
        sobolevMap_neg _ (hdTiU i k |>.smul (-I)) (isUniform_neg_sym (hdTiU i k |>.smul (-I))),
        neg_apply, BesselPotentialSpace.toDistr_neg]
    have hRHS_L_split : ∑ j : Fin m,
        (sobolevMap (s + (j.1 : ℝ)) (transformedLowerSym lam dlam Bdiff i j t) (hL i j)
          ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr =
        (∑ k : Fin m, (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
          ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) +
        (∑ k : Fin m, (sobolevMap (Q + (k.1 : ℝ)) ((-I : ℂ) • schurInvDerivSym lam dlam i k t)
          (hdTiU i k |>.smul _) ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) := by
      rw [← sub_neg_eq_add, ← hRHS_D, ← hRHS_E, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdU := (continuousOnUniform_dMatrixSym
        (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
        hHyp.2.2.2.2.2.2.1 i j).isUniform ht
      rw [toDistr_sobolevMap_congr_sym _ (hL i j) (isUniform_sub_sym hdU (hEU i j))
        (transformedLowerSym_def lam dlam Bdiff i j t),
        sobolevMap_sub (s + (j.1 : ℝ)) hdU (hEU i j) (isUniform_sub_sym hdU (hEU i j)),
        sub_apply, BesselPotentialSpace.toDistr_sub]
    have hB_piece : (∑ j : Fin m,
        if ¬ j.1 + 1 < m ∧ i = j then
          ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr
        else 0) =
        ∑ k : Fin m, (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
          ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
      by_cases hi : i.1 + 1 < m
      · have h0_L : (∑ j : Fin m, if ¬ j.1 + 1 < m ∧ i = j then
            ∑ k : Fin m, (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hcond
            · rcases hcond with ⟨hj, rfl⟩; exact (hj hi).elim
            · rfl
        have h0_R : ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) (lowerOrderMatrixSym Bdiff i k t) (hBU i k)
              ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [toDistr_sobolevMap_congr_sym _ (hBU i k) Symbol.isUniform_zero
              (by simp [lowerOrderMatrixSym_def, hi]), sobolevMap_zero]; simp
        rw [h0_L, h0_R]
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji; simp [show i ≠ j from hji.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hF_piece : (∑ j : Fin m,
        if ¬ j.1 + 1 < m ∧ i = j then
          ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr
        else 0) =
        ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr := by
      by_cases hi : i.1 + 1 < m
      · have h0_L : (∑ j : Fin m, if ¬ j.1 + 1 < m ∧ i = j then
            ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr
            else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hcond
            · rcases hcond with ⟨hj, rfl⟩; exact (hj hi).elim
            · rfl
        have h0_F : ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel
            (s + (i.1 : ℝ))).toDistr = 0 := by
          simp [companionForceSmooth_def, hi]
        rw [h0_L, h0_F]
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji; simp [show i ≠ j from hji.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun j _ ↦ hj_term j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hP_sum : ∑ j : Fin m, ∑ k : Fin m,
        (sobolevMap (Q + (k.1 : ℝ))
          (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
            ((schurInvSym lam i j t).comp (companionMatrixSym Aprin j k t)))
          (((hTiU i j).comp (hAU j k)).inclusion _)
          ((hU' k t).toBessel (Q + (k.1 : ℝ)))).toDistr =
        ∑ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (upperTriPrincipalSym lam i j t) (hP i j)
            ((hV j t).toBessel (s + (j.1 : ℝ)))).toDistr := by
      rw [hRHS_P, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hU_sum : (∑ j : Fin m, Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          ((schurInvSym lam i j t).comp (companionMatrixSym Aprin j k t))).IsUniform := by
        rw [← hPTi_eq k]
        have hs_u : ∀ S : Finset (Fin m),
            (∑ j ∈ S, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
              ((upperTriPrincipalSym lam i j t).comp (schurInvSym lam j k t))).IsUniform := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using Symbol.isUniform_zero
          | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            exact (((hP i a).comp (hTiU a k)).inclusion _).add ih
        exact hs_u Finset.univ
      rw [← toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
        (fun j ↦ ((hTiU i j).comp (hAU j k)).inclusion _) hU_sum]
      exact toDistr_sobolevMap_congr_sym _ hU_sum _ (hPTi_eq k).symm _
    rw [hP_sum, hB_piece, hF_piece, hRHS_L_split]
    abel

/-- **Bidirectional `H^∞` Schur Gauge Equivalence (`U ↔ V = Op(T⁻¹) U`)**:
under `IsHigherOrderHyperbolicOp`, given smooth companion initial data `U₀` and forcing `f`,
a smooth family `U` solves `(companionMatrixSym Aprin, lowerOrderMatrixSym Bdiff)` with initial data
`U₀` and forcing `companionForceSmooth f` if and only if `V(t) = Op(T⁻¹(t)) U(t)` solves
`(upperTriPrincipalSym lam, transformedLowerSym lam dlam Bdiff)` with initial data
`Op(T⁻¹(0)) U₀` and forcing `companionForceSmooth f`. -/
theorem isSmoothCompanionSol_iff_isSmoothUpperTriangularSol {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (U₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hU₀ : ∀ k, MemSmoothSobolev (U₀ k))
    (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (U : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hU : ∀ k t, MemSmoothSobolev (U k t)) :
    IsSmoothUpperTriangularSol T (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff)
      U₀ hU₀ (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf) U ↔
      IsSmoothUpperTriangularSol T (upperTriPrincipalSym lam) (transformedLowerSym lam dlam Bdiff)
        (applySym0Vec (fun a b ↦ schurInvSym lam a b 0)
          (isUniform_schurInvSym_zero_of_hyp hHyp) U₀ hU₀)
        (memSmoothSobolev_applySym0Vec _ (isUniform_schurInvSym_zero_of_hyp hHyp) U₀ hU₀)
        (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf)
        (cutApplySym0Vec T (schurInvSym lam) (isSpatialConst_schurInvSym_of_hyp hHyp) U hU) := by
  let hTinv0 := isUniform_schurInvSym_zero_of_hyp hHyp
  let V := cutApplySym0Vec T (schurInvSym lam) (isSpatialConst_schurInvSym_of_hyp hHyp) U hU
  constructor
  · exact isSmoothUpperTriangularSol_of_isSmoothCompanionSol hHyp U₀ hU₀ f hf U hU
  · intro hVSol
    have hV : ∀ k t, MemSmoothSobolev (V k t) := fun k t ↦ by
      dsimp only [V]; rw [cutApplySym0Vec_apply]; split_ifs
      · exact memSmoothSobolev_applySym0Vec _ _ _ _ k
      · exact memSmoothSobolev_zero
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hHyp.1.le⟩
    have hlam0 : ∀ r, IsSpatialConst (lam r 0) :=
      fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r 0 h0_mem
    have hUfwd := isSmoothCompanionSol_of_isSmoothUpperTriangularSol hHyp
      (applySym0Vec (fun a b ↦ schurInvSym lam a b 0) hTinv0 U₀ hU₀)
      (memSmoothSobolev_applySym0Vec _ hTinv0 U₀ hU₀) f hf V hV hVSol
    have hinit_eq : applySym0Vec (fun a b ↦ schurMatrixSym lam a b 0)
        (fun a b ↦ (isSpatialConst_schurMatrixSym hlam0 a b).isUniform)
        (applySym0Vec (fun a b ↦ schurInvSym lam a b 0) hTinv0 U₀ hU₀)
        (memSmoothSobolev_applySym0Vec _ hTinv0 U₀ hU₀) = U₀ :=
      funext fun i ↦ applySym0Vec_schurMatrix_schurInv lam hlam0 U₀ hU₀ i
    rcases hUfwd with ⟨hUtilde, hUtilde_sol⟩
    have hU_congr : IsSmoothUpperTriangularSol T (companionMatrixSym Aprin)
        (lowerOrderMatrixSym Bdiff) U₀ hU₀
        (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf)
        (fun i t ↦ if ht : t ∈ Icc 0 T then
          applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
            (fun a b ↦ (isSpatialConst_schurMatrixSym
              (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b).isUniform)
            (fun j ↦ V j t) (fun j ↦ hV j t) i
        else 0) := by
      refine ⟨hUtilde, fun s ↦ ?_⟩
      have hs := hUtilde_sol s
      have h0_bessel : (fun k : Fin m ↦
          (memSmoothSobolev_applySym0Vec (fun a b ↦ schurMatrixSym lam a b 0)
            (fun a b ↦ (isSpatialConst_schurMatrixSym hlam0 a b).isUniform)
            (applySym0Vec (fun a b ↦ schurInvSym lam a b 0) hTinv0 U₀ hU₀)
            (memSmoothSobolev_applySym0Vec _ hTinv0 U₀ hU₀) k).toBessel (s + (k.1 : ℝ))) =
          fun k ↦ (hU₀ k).toBessel (s + (k.1 : ℝ)) := funext fun k ↦ by
        apply BesselPotentialSpace.ext
        rw [MemSmoothSobolev.toDistr_toBessel, MemSmoothSobolev.toDistr_toBessel,
          congrFun hinit_eq k]
      rwa [h0_bessel] at hs
    refine isSmoothUpperTriangularSol_congr hHyp.1 hU₀
      (memSmoothSobolev_companionForceSmooth f hf) hU hU_congr fun i t ht ↦ ?_
    simp only [ht, ↓reduceDIte]
    have hVt : (fun j ↦ V j t) =
        applySym0Vec (fun a b ↦ schurInvSym lam a b t)
          (fun a b ↦ (isSpatialConst_schurInvSym
            (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b).isUniform)
          (fun j ↦ U j t) (fun j ↦ hU j t) := by
      funext j; simp only [V, cutApplySym0Vec_apply, ht, ↓reduceDIte]
    have hcongr_vec : ∀ (W₁ W₂ : Fin m → 𝓢'(CoordinateSpace n, ℂ))
        (hW₁ : ∀ j, MemSmoothSobolev (W₁ j)) (hW₂ : ∀ j, MemSmoothSobolev (W₂ j)),
        W₁ = W₂ →
        applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
          (fun a b ↦ (isSpatialConst_schurMatrixSym
            (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b).isUniform) W₁ hW₁ i =
        applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
          (fun a b ↦ (isSpatialConst_schurMatrixSym
            (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b).isUniform) W₂ hW₂ i := by
      rintro W₁ W₂ hW₁ hW₂ rfl
      have hp : hW₁ = hW₂ := Subsingleton.elim _ _
      rw [hp]
    rw [hcongr_vec _ _ (fun j ↦ hV j t)
      (memSmoothSobolev_applySym0Vec _ _ (fun j ↦ U j t) (fun j ↦ hU j t)) hVt]
    exact applySym0Vec_schurMatrix_schurInv lam
      (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) (fun j ↦ U j t) (fun j ↦ hU j t) i

/-- **Uniqueness on `[0, T]` of smooth (`H^∞`) companion system solutions** under
`IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi`, deduced by conjugating both solutions via
`Op(T⁻¹(t))` to the upper-triangular system and applying Garetto–Jäh–Ruzhansky uniqueness. -/
theorem companion_smooth_unique_on_Icc {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hLevi : MeetsHyperbolicLevi T Bdiff lam dlam)
    {U₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ)} (hU₀ : ∀ k, MemSmoothSobolev (U₀ k))
    {f : ℝ → 𝓢'(CoordinateSpace n, ℂ)} (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T))
    {U₁ U₂ : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)}
    (hSol₁ : IsSmoothUpperTriangularSol T (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff)
      U₀ hU₀ (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf) U₁)
    (hSol₂ : IsSmoothUpperTriangularSol T (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff)
      U₀ hU₀ (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf) U₂) :
    ∀ k : Fin m, ∀ t ∈ Icc 0 T, U₁ k t = U₂ k t := by
  have hU₁ : ∀ k t, MemSmoothSobolev (U₁ k t) := hSol₁.1
  have hU₂ : ∀ k t, MemSmoothSobolev (U₂ k t) := hSol₂.1
  have hSys := isAnisotropicUpperTriangularSys_of_isHigherOrderHyperbolicOp hHyp hLevi
  have hV₁ := isSmoothUpperTriangularSol_of_isSmoothCompanionSol hHyp U₀ hU₀ f hf U₁ hU₁ hSol₁
  have hV₂ := isSmoothUpperTriangularSol_of_isSmoothCompanionSol hHyp U₀ hU₀ f hf U₂ hU₂ hSol₂
  have hV_eq := (garettoJahRuzhansky_smooth_wellPosed hSys _ _ _ _
    (continuousOn_companionForceSmooth hf_cont)).2 _ _ hV₁ hV₂
  intro i t ht
  have hlam_t : ∀ r, IsSpatialConst (lam r t) :=
    fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht
  have hinv_eq : applySym0Vec (fun a b ↦ schurInvSym lam a b t)
      (fun a b ↦ (isSpatialConst_schurInvSym hlam_t a b).isUniform)
      (fun j ↦ U₁ j t) (fun j ↦ hU₁ j t) =
      applySym0Vec (fun a b ↦ schurInvSym lam a b t)
        (fun a b ↦ (isSpatialConst_schurInvSym hlam_t a b).isUniform)
        (fun j ↦ U₂ j t) (fun j ↦ hU₂ j t) := funext fun j ↦ by
    have hj := hV_eq j t ht
    simpa only [cutApplySym0Vec_apply, ht, ↓reduceDIte] using hj
  have hcongr : ∀ (W₁ W₂ : Fin m → 𝓢'(CoordinateSpace n, ℂ))
      (hW₁ : ∀ j, MemSmoothSobolev (W₁ j)) (hW₂ : ∀ j, MemSmoothSobolev (W₂ j)),
      W₁ = W₂ →
      applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
        (fun a b ↦ (isSpatialConst_schurMatrixSym hlam_t a b).isUniform) W₁ hW₁ i =
      applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
        (fun a b ↦ (isSpatialConst_schurMatrixSym hlam_t a b).isUniform) W₂ hW₂ i := by
    rintro W₁ W₂ hW₁ hW₂ rfl
    rw [Subsingleton.elim hW₁ hW₂]
  have hrec := hcongr _ _
    (memSmoothSobolev_applySym0Vec _ _ (fun j ↦ U₁ j t) (fun j ↦ hU₁ j t))
    (memSmoothSobolev_applySym0Vec _ _ (fun j ↦ U₂ j t) (fun j ↦ hU₂ j t)) hinv_eq
  rwa [applySym0Vec_schurMatrix_schurInv lam hlam_t (fun j ↦ U₁ j t) (fun j ↦ hU₁ j t) i,
    applySym0Vec_schurMatrix_schurInv lam hlam_t (fun j ↦ U₂ j t) (fun j ↦ hU₂ j t) i] at hrec

end BackwardGauge

end Papers.arxiv_2405_04927
