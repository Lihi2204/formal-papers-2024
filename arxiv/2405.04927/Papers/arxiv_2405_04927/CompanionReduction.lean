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

public import Papers.arxiv_2405_04927.SchurDecomposition

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Operator-Level Companion Reduction and Smooth Schur Gauge Equivalence

Formalizes the operator-level reductions of Sections 2 and 3.1 of Garetto and Sabitbek
(`arXiv:2405.04927v1`):
- **Sobolev Companion Reduction (`isHigherOrderSobolevSol_iff_exists_companionSol`)**: at every
  base Sobolev scale `s ∈ ℝ`, `u` solves the scalar `m`-th order Cauchy problem
  `IsHigherOrderSobolevSol` if and only if `U_k = ⟨D_x⟩^{m - 1 - k} D_t^k u` solves the first-order
  companion system `IsCompanionSystemSol`;
- **Smooth (`H^∞`) Transform (`applySym0Vec`)**: proves that `Op(T(t))` and `Op(T⁻¹(t))` are
  mutually inverse on `H^∞` vectors with zero asymptotic remainder because `T(t, ξ)` and
  `T⁻¹(t, ξ)` are spatially constant (`IsSpatialConst`);
- **Upper-Triangular Admissibility**:
  `isAnisotropicUpperTriangularSys_of_isHigherOrderHyperbolicOp` verifies that
  `IsHigherOrderHyperbolicOp ∧ MeetsHyperbolicLevi` implies `IsAnisotropicUpperTriangularSys`
  for `(upperTriPrincipalSym lam, transformedLowerSym lam dlam Bdiff)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

section OperatorReduction

variable {n m : ℕ}

/-- Differentiate a continuous linear map `L : X →L[ℂ] Y` composed with `g : ℝ → X` within `S ⊆ ℝ`
via `restrictScalars ℝ` (avoiding `ℝ`/`ℂ` scalar unification timeouts). -/
private theorem clm_comp_hasDerivWithinAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L : X →L[ℂ] Y) {g : ℝ → X} {g' : X}
    {S : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' S t) :
    HasDerivWithinAt (fun τ ↦ L (g τ)) (L g') S t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hg

/-- Operator Leibniz rule for `(A τ) (v τ)` where `A : ℝ → (X →L[ℂ] Y)` and `v : ℝ → X` are
differentiable within `S ⊆ ℝ`. -/
private theorem clm_apply_hasDerivWithinAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {A : ℝ → X →L[ℂ] Y} {A' : X →L[ℂ] Y}
    {v : ℝ → X} {v' : X} {S : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' S t) (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun τ ↦ A τ (v τ)) (A' (v t) + A t v') S t := by
  let Rlin : (X →L[ℂ] Y) →ₗ[ℝ] (X →L[ℝ] Y) :=
    { toFun := fun L ↦ L.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let R : (X →L[ℂ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    Rlin.mkContinuous 1 fun L ↦ by
      rw [one_mul]
      exact (ContinuousLinearMap.norm_restrictScalars L).le
  have hAR : HasDerivWithinAt (fun τ ↦ (A τ).restrictScalars ℝ) (A'.restrictScalars ℝ) S t :=
    R.hasFDerivAt.comp_hasDerivWithinAt t hA
  simpa using hAR.clm_apply hv

/-- Exact identity `bFullSym A j t = bPrincipalSym Aprin j t + incl(Bdiff j t)` in `S^1`. -/
private theorem bFullSym_eq_add {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    (hB : ∀ j : Fin m, ∀ t ∈ Icc 0 T,
      bFullSym A j t - bPrincipalSym Aprin j t =
        Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (Bdiff j t))
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    bFullSym A j t =
      bPrincipalSym Aprin j t + Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (Bdiff j t) := by
  rw [← hB j t ht]
  abel

/-- Congruence of `sobolevMap` in the symbol and `IsUniform` proof (in `𝓢'`). -/
private theorem toDistr_sobolevMap_congr_sym (s : ℝ) {ord : ℝ} {a₁ a₂ : Symbol n ℂ ℂ ord}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (h : a₁ = a₂)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s a₁ ha₁ u).toDistr = (sobolevMap s a₂ ha₂ u).toDistr := by
  subst h
  rw [sobolevMap_congr_proof s a₁ ha₁ ha₂]

/-- Action of `oneSym0 n` on `H^s` is the identity in `𝓢'(ℝⁿ, ℂ)`. -/
private theorem toDistr_sobolevMap_oneSym0 (s : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s (oneSym0 n) isUniform_oneSym0 u).toDistr = u.toDistr := by
  rw [toDistr_sobolevMap_congr_sym s isUniform_oneSym0 (isUniform_japaneseBracket 0)
    japaneseBracket_zero.symm, ← japaneseBracketCLM_eq_sobolevMap, toDistr_japaneseBracketCLM_zero]

/-- Congruence of `japaneseBracketCLM` in the order `r₁ = r₂` (in `𝓢'`). -/
private theorem toDistr_japaneseBracketCLM_congr_order (s : ℝ) {r₁ r₂ : ℝ} (hr : r₁ = r₂)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (japaneseBracketCLM s r₁ u).toDistr = (japaneseBracketCLM s r₂ u).toDistr := by
  subst hr
  rfl

/-- Linearity of `BesselPotentialSpace.toDistr` over finite sums. -/
private theorem toDistr_sum_fin {ι : Type*} (S : Finset ι) {r : ℝ}
    (f : ι → H^{r}(CoordinateSpace n, ℂ)) :
    (∑ i ∈ S, f i).toDistr = ∑ i ∈ S, (f i).toDistr := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, BesselPotentialSpace.toDistr_add, ih]

/-- Linearity of `sobolevMap` over finite symbol sums (in `𝓢'`). -/
private theorem toDistr_sobolevMap_sum {ι : Type*} [Fintype ι] (s : ℝ) {ord : ℝ}
    (f : ι → Symbol n ℂ ℂ ord) (hf : ∀ i, (f i).IsUniform)
    (hSum : (∑ i : ι, f i).IsUniform)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s (∑ i : ι, f i) hSum u).toDistr =
      ∑ i : ι, (sobolevMap s (f i) (hf i) u).toDistr := by
  classical
  suffices ∀ (S : Finset ι) (hS : (∑ i ∈ S, f i).IsUniform),
      (sobolevMap s (∑ i ∈ S, f i) hS u).toDistr =
        ∑ i ∈ S, (sobolevMap s (f i) (hf i) u).toDistr from this Finset.univ hSum
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hS
    rw [toDistr_sobolevMap_congr_sym s hS Symbol.isUniform_zero Finset.sum_empty, sobolevMap_zero]
    simp
  | insert a S ha ih =>
    intro hS
    have hSumS : (∑ i ∈ S, f i).IsUniform := by
      clear ih hS ha
      induction S using Finset.induction_on with
      | empty => simpa using Symbol.isUniform_zero
      | insert b T hb ihT =>
        rw [Finset.sum_insert hb]
        exact (hf b).add ihT
    rw [toDistr_sobolevMap_congr_sym s hS ((hf a).add hSumS) (Finset.sum_insert ha),
      sobolevMap_add s (hf a) hSumS, add_apply, BesselPotentialSpace.toDistr_add,
      ih hSumS, Finset.sum_insert ha]

/-- Sobolev companion initial datum `U₀ k = ⟨D_x⟩^{m - 1 - k} g_k ∈ H^{s + k}(ℝⁿ, ℂ)`. -/
abbrev companionInitSobolev {n m : ℕ} (s : ℝ)
    (g : Fin m → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)) :
    ∀ k : Fin m, H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ) := fun k ↦
  BesselPotentialSpace.inclusion
    (by linarith : s + (k.1 : ℝ) ≤ s + (m : ℝ) - 1 - ((m : ℝ) - 1 - (k.1 : ℝ)))
    (japaneseBracketCLM (s + (m : ℝ) - 1) ((m : ℝ) - 1 - (k.1 : ℝ)) (g k))

/-- Sobolev companion forcing vector `(0, ..., 0, f(t))` in `∏_k H^{s + k}(ℝⁿ, ℂ)`. -/
abbrev companionForceSobolev {n m : ℕ} (s : ℝ)
    (f : ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)) :
    ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ) := fun k t ↦
  if hk : k.1 + 1 < m then 0
  else BesselPotentialSpace.inclusion (by
      have hlast : k.1 + 1 = m := by have := k.isLt; omega
      have hcast : (k.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hlast
      linarith) (f t)

/-- **Sobolev Companion Reduction (`u ↔ U`)**:
under `IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam`, for every base Sobolev index `s ∈ ℝ`,
initial data `g : Fin m → H^{s + m - 1}`, and forcing `f : ℝ → H^{s + m - 1}`, a scalar trajectory
`u : ℝ → H^{s + m - 1}` solves the `m`-th order Cauchy problem (`IsHigherOrderSobolevSol`) if and
only if there exists a first-order companion system solution `U` (`IsCompanionSystemSol`) with
initial data `U₀ k = ⟨D_x⟩^{m - 1 - k} g_k`, forcing `(0, ..., 0, f(t))`, and bottom-component
recovery `u(t) = ⟨D_x⟩^{-(m - 1)} U_0(t)`. -/
theorem isHigherOrderSobolevSol_iff_exists_companionSol {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (s : ℝ)
    (g : Fin m → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ))
    (f : ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ))
    (u : ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)) :
    IsHigherOrderSobolevSol T s A g f u ↔
      ∃ U : ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ),
        IsCompanionSystemSol T s Aprin Bdiff (companionInitSobolev s g)
          (companionForceSobolev s f) U ∧
        ∀ k : Fin m, k.1 = 0 → ∀ t ∈ Icc 0 T,
          u t = BesselPotentialSpace.inclusion
            (by linarith : s + (m : ℝ) - 1 ≤ s + (k.1 : ℝ) - (-((m : ℝ) - 1 - (k.1 : ℝ))))
            (japaneseBracketCLM (s + (k.1 : ℝ)) (-((m : ℝ) - 1 - (k.1 : ℝ))) (U k t)) := by
  let U₀ := companionInitSobolev s g
  let F := companionForceSobolev s f
  let shiftPos (k : Fin m) :
      H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ) →L[ℂ] H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ) :=
    (BesselPotentialSpace.inclusion
      (by linarith : s + (k.1 : ℝ) ≤ s + (m : ℝ) - 1 - ((m : ℝ) - 1 - (k.1 : ℝ)))).comp
      (japaneseBracketCLM (s + (m : ℝ) - 1) ((m : ℝ) - 1 - (k.1 : ℝ)))
  let shiftPosLow (k : Fin m) :
      H^{s + (m : ℝ) - 2}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (k.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    (BesselPotentialSpace.inclusion
      (by linarith : s + (k.1 : ℝ) - 1 ≤ s + (m : ℝ) - 2 - ((m : ℝ) - 1 - (k.1 : ℝ)))).comp
      (japaneseBracketCLM (s + (m : ℝ) - 2) ((m : ℝ) - 1 - (k.1 : ℝ)))
  let shiftNeg (k : Fin m) :
      H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ) →L[ℂ] H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    (BesselPotentialSpace.inclusion
      (by linarith : s + (m : ℝ) - 1 ≤ s + (k.1 : ℝ) - (-((m : ℝ) - 1 - (k.1 : ℝ))))).comp
      (japaneseBracketCLM (s + (k.1 : ℝ)) (-((m : ℝ) - 1 - (k.1 : ℝ))))
  let shiftNegLow (k : Fin m) :
      H^{s + (k.1 : ℝ) - 1}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (m : ℝ) - 2}(CoordinateSpace n, ℂ) :=
    (BesselPotentialSpace.inclusion
      (by linarith : s + (m : ℝ) - 2 ≤ s + (k.1 : ℝ) - 1 - (-((m : ℝ) - 1 - (k.1 : ℝ))))).comp
      (japaneseBracketCLM (s + (k.1 : ℝ) - 1) (-((m : ℝ) - 1 - (k.1 : ℝ))))
  have hPos_comm_incl : ∀ (k : Fin m) (v : H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)),
      BesselPotentialSpace.inclusion (by linarith : s + (k.1 : ℝ) - 1 ≤ s + (k.1 : ℝ))
        (shiftPos k v) =
      shiftPosLow k (BesselPotentialSpace.inclusion
        (by linarith : s + (m : ℝ) - 2 ≤ s + (m : ℝ) - 1) v) := by
    intro k v
    apply BesselPotentialSpace.ext
    dsimp only [shiftPos, shiftPosLow]
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      japaneseBracketCLM_eq_sobolevMap]
    have hc := congrArg (fun L ↦ (L v).toDistr)
      (inclusion_comp_sobolevMap (by linarith : s + (m : ℝ) - 2 ≤ s + (m : ℝ) - 1)
        (japaneseBracket n ℂ ((m : ℝ) - 1 - (k.1 : ℝ)))
        (isUniform_japaneseBracket _))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] using hc
  have hNeg_comm_incl : ∀ (k : Fin m) (v : H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ)),
      BesselPotentialSpace.inclusion (by linarith : s + (m : ℝ) - 2 ≤ s + (m : ℝ) - 1)
        (shiftNeg k v) =
      shiftNegLow k (BesselPotentialSpace.inclusion
        (by linarith : s + (k.1 : ℝ) - 1 ≤ s + (k.1 : ℝ)) v) := by
    intro k v
    apply BesselPotentialSpace.ext
    dsimp only [shiftNeg, shiftNegLow]
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      japaneseBracketCLM_eq_sobolevMap]
    have hc := congrArg (fun L ↦ (L v).toDistr)
      (inclusion_comp_sobolevMap (by linarith : s + (k.1 : ℝ) - 1 ≤ s + (k.1 : ℝ))
        (japaneseBracket n ℂ (-((m : ℝ) - 1 - (k.1 : ℝ))))
        (isUniform_japaneseBracket _))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] using hc
  have hNeg_Pos : ∀ (k : Fin m) (v : H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)),
      shiftNeg k (shiftPos k v) = v := by
    intro k v
    apply BesselPotentialSpace.ext
    dsimp only [shiftNeg, shiftPos]
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
    have hc := congrArg (fun L ↦ (L (japaneseBracketCLM (s + (m : ℝ) - 1)
        ((m : ℝ) - 1 - (k.1 : ℝ)) v)).toDistr)
      (inclusion_comp_sobolevMap
        (by linarith : s + (k.1 : ℝ) ≤ s + (m : ℝ) - 1 - ((m : ℝ) - 1 - (k.1 : ℝ)))
        (japaneseBracket n ℂ (-((m : ℝ) - 1 - (k.1 : ℝ))))
        (isUniform_japaneseBracket _))
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      ← japaneseBracketCLM_eq_sobolevMap] at hc
    rw [← hc, toDistr_japaneseBracketCLM_comp,
      toDistr_japaneseBracketCLM_congr_order _ (by ring : ((m : ℝ) - 1 - (k.1 : ℝ)) +
        -((m : ℝ) - 1 - (k.1 : ℝ)) = 0),
      toDistr_japaneseBracketCLM_zero]
  have hAj_eq_bj : ∀ (j : Fin m) {t : ℝ} (ht : t ∈ Icc 0 T)
      (hAj : (A j t).IsUniform) (hbP : (bPrincipalSym Aprin j t).IsUniform)
      (hBd : (Bdiff j t).IsUniform)
      (v : H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ)),
      (sobolevMap (s + (m : ℝ) - 1) (A j t) hAj v).toDistr =
        (sobolevMap (s + (j.1 : ℝ)) (bPrincipalSym Aprin j t) hbP (shiftPos j v)).toDistr +
        (sobolevMap (s + (j.1 : ℝ)) (Bdiff j t) hBd (shiftPos j v)).toDistr := by
    intro j t ht hAj hbP hBd v
    have hbfU : (bFullSym A j t).IsUniform := by
      rw [bFullSym_def]
      exact (hAj.comp (isUniform_japaneseBracket _)).inclusion _
    have hbf_eq := bFullSym_eq_add hHyp.2.2.2.2.2.2.2.1 j ht
    have hsum_op : (sobolevMap (s + (j.1 : ℝ)) (bFullSym A j t) hbfU (shiftPos j v)).toDistr =
        (sobolevMap (s + (j.1 : ℝ)) (bPrincipalSym Aprin j t) hbP (shiftPos j v)).toDistr +
        (sobolevMap (s + (j.1 : ℝ)) (Bdiff j t) hBd (shiftPos j v)).toDistr := by
      have hincU : (Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 1) (Bdiff j t)).IsUniform :=
        hBd.inclusion _
      rw [toDistr_sobolevMap_congr_sym _ hbfU (hbP.add hincU) hbf_eq,
        sobolevMap_add _ hbP hincU, add_apply, BesselPotentialSpace.toDistr_add,
        toDistr_sobolevMap_inclusion (s + (j.1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1) (Bdiff j t) hBd]
    rw [← hsum_op]
    dsimp only [shiftPos, ContinuousLinearMap.comp_apply]
    have hc := congrArg (fun L ↦ (L (japaneseBracketCLM (s + (m : ℝ) - 1)
        ((m : ℝ) - 1 - (j.1 : ℝ)) v)).toDistr)
      (inclusion_comp_sobolevMap
        (by linarith : s + (j.1 : ℝ) ≤ s + (m : ℝ) - 1 - ((m : ℝ) - 1 - (j.1 : ℝ)))
        (bFullSym A j t) hbfU)
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
    rw [← hc]
    have hbf_def := bFullSym_def A j t
    rw [toDistr_sobolevMap_congr_sym _ hbfU
      ((hAj.comp (isUniform_japaneseBracket _)).inclusion _) hbf_def,
      toDistr_sobolevMap_inclusion _ _ _ (hAj.comp (isUniform_japaneseBracket _)),
      japaneseBracketCLM_eq_sobolevMap,
      toDistr_sobolevMap_comp_of_isSpatialConst _
        ((A j t).comp (japaneseBracket n ℂ ((j.1 : ℝ) + 1 - (m : ℝ))))
        (hAj.comp (isUniform_japaneseBracket _))
        (japaneseBracket n ℂ ((m : ℝ) - 1 - (j.1 : ℝ)))
        (isSpatialConst_japaneseBracket _)]
    have hsym_eq : ((A j t).comp (japaneseBracket n ℂ ((j.1 : ℝ) + 1 - (m : ℝ)))).comp
        (japaneseBracket n ℂ ((m : ℝ) - 1 - (j.1 : ℝ))) =
        Symbol.inclusion (by
          have hj : j.1 < m := j.isLt
          rw [Nat.cast_sub hj.le]; linarith) (A j t) := by
      apply symbol_scalar_ext
      intro x ξ
      simp only [Symbol.coefficient_comp, Symbol.coefficient_inclusion,
        ContinuousLinearMap.comp_apply, coefficient_japaneseBracket]
      have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      have hr : (((1 + ‖ξ‖ ^ 2) ^ ((((j.1 : ℝ) + 1 - (m : ℝ)) / 2)) : ℝ) : ℂ) *
          (((1 + ‖ξ‖ ^ 2) ^ ((((m : ℝ) - 1 - (j.1 : ℝ)) / 2)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
        have hexp : ((j.1 : ℝ) + 1 - (m : ℝ)) / 2 + ((m : ℝ) - 1 - (j.1 : ℝ)) / 2 = 0 := by ring
        rw [hexp, Real.rpow_zero, Complex.ofReal_one]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        mul_one]
      rw [hr]
    rw [toDistr_sobolevMap_congr_sym _ _ (hAj.inclusion _) hsym_eq,
      toDistr_sobolevMap_inclusion (s + (m : ℝ) - 1) _ (A j t) hAj]
  constructor
  · rintro ⟨w, hw0, hw_cont, hw_init, dtw, hdtw_cont, hdtw_deriv, hdtw_chain, hdtw_last⟩
    let U : ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ) :=
      fun k t ↦ shiftPos k (w k t)
    let dtU : ∀ k : Fin m, ℝ → H^{s + (k.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
      fun k t ↦ shiftPosLow k (dtw k t)
    refine ⟨U, ⟨fun k ↦ (shiftPos k).continuous.comp_continuousOn (hw_cont k),
      fun k ↦ by dsimp [U, U₀, shiftPos]; rw [hw_init k],
      dtU, fun k ↦ (shiftPosLow k).continuous.comp_continuousOn (hdtw_cont k),
      fun k t ht ↦ ?_, fun t ht hP hL i ↦ ?_⟩, fun k hk0 t ht ↦ ?_⟩
    · have hd := clm_comp_hasDerivWithinAt (shiftPosLow k) (hdtw_deriv k t ht)
      exact hd.congr (fun τ _ ↦ hPos_comm_incl k (w k τ)) (hPos_comm_incl k (w k t))
    · have hdtU_distr : ((-I : ℂ) • (dtU i t).toDistr) =
          (japaneseBracketCLM (s + (m : ℝ) - 2) ((m : ℝ) - 1 - (i.1 : ℝ))
            ((-I : ℂ) • dtw i t)).toDistr := by
        dsimp only [dtU, shiftPosLow]
        simp [map_smul]
      by_cases hi : i.1 + 1 < m
      · let ip1 : Fin m := ⟨i.1 + 1, hi⟩
        have hip1 : ip1.1 = i.1 + 1 := rfl
        have hchain := hdtw_chain i ip1 hip1 t ht
        have h_eq_w : (-I : ℂ) • dtw i t = BesselPotentialSpace.inclusion
            (by linarith : s + (m : ℝ) - 2 ≤ s + (m : ℝ) - 1) (w ip1 t) := by
          apply BesselPotentialSpace.ext
          simpa using hchain
        rw [hdtU_distr, h_eq_w]
        have hF0 : (F i t).toDistr = 0 := by simp [F, companionForceSobolev, hi]
        have hL0 : ∑ j : Fin m,
            (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hL i j)
              (U j t)).toDistr = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hsym0 : lowerOrderMatrixSym Bdiff i j t = 0 := by
            simp [lowerOrderMatrixSym_def, hi]
          rw [toDistr_sobolevMap_congr_sym _ (hL i j) Symbol.isUniform_zero hsym0, sobolevMap_zero]
          simp
        have hP_sum : ∑ j : Fin m,
            (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hP i j)
              (U j t)).toDistr =
            (japaneseBracketCLM (s + (ip1.1 : ℝ)) 1 (U ip1 t)).toDistr := by
          rw [Finset.sum_eq_single ip1]
          · have hsym1 : companionMatrixSym Aprin i ip1 t = japaneseBracket n ℂ 1 := by
              simp [companionMatrixSym_def, hi, hip1]
            rw [japaneseBracketCLM_eq_sobolevMap,
              toDistr_sobolevMap_congr_sym _ (hP i ip1) (isUniform_japaneseBracket 1) hsym1]
          · intro j _ hj
            have hj' : j.1 ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h)
            have hsym0 : companionMatrixSym Aprin i j t = 0 := by
              simp [companionMatrixSym_def, hi, hj']
            rw [toDistr_sobolevMap_congr_sym _ (hP i j) Symbol.isUniform_zero hsym0,
              sobolevMap_zero]
            simp
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hRHS_eq : (∑ j : Fin m,
              (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hP i j)
                (U j t)).toDistr) +
            (∑ j : Fin m,
              (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hL i j)
                (U j t)).toDistr) +
            (F i t).toDistr =
            (japaneseBracketCLM (s + (ip1.1 : ℝ)) 1 (U ip1 t)).toDistr := by
          rw [hP_sum, hL0, hF0, add_zero, add_zero]
        rw [hRHS_eq]
        have hc1 := congrArg (fun L ↦ (L (w ip1 t)).toDistr)
          (inclusion_comp_sobolevMap (by linarith : s + (m : ℝ) - 2 ≤ s + (m : ℝ) - 1)
            (japaneseBracket n ℂ ((m : ℝ) - 1 - (i.1 : ℝ)))
            (isUniform_japaneseBracket _))
        simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
          ← japaneseBracketCLM_eq_sobolevMap] at hc1
        rw [← hc1]
        dsimp only [U, shiftPos, ContinuousLinearMap.comp_apply]
        have hc2 := congrArg (fun L ↦ (L (japaneseBracketCLM (s + (m : ℝ) - 1)
            ((m : ℝ) - 1 - (ip1.1 : ℝ)) (w ip1 t))).toDistr)
          (inclusion_comp_sobolevMap
            (by linarith : s + (ip1.1 : ℝ) ≤ s + (m : ℝ) - 1 - ((m : ℝ) - 1 - (ip1.1 : ℝ)))
            (japaneseBracket n ℂ 1) (isUniform_japaneseBracket 1))
        simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
          ← japaneseBracketCLM_eq_sobolevMap] at hc2
        rw [← hc2, toDistr_japaneseBracketCLM_comp]
        exact (toDistr_japaneseBracketCLM_congr_order _ (by rw [hip1]; push_cast; ring) _).symm
      · have hilast : i.1 + 1 = m := by have := i.isLt; omega
        have hicast : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hilast
        have hexp0 : (m : ℝ) - 1 - (i.1 : ℝ) = 0 := by linarith
        rw [hdtU_distr, toDistr_japaneseBracketCLM_congr_order _ hexp0,
          toDistr_japaneseBracketCLM_zero, BesselPotentialSpace.toDistr_smul,
          hdtw_last i hilast t ht (fun j ↦ (hHyp.2.2.2.1 j).isUniform ht)]
        have hF_last : (F i t).toDistr = (f t).toDistr := by simp [F, companionForceSobolev, hi]
        rw [hF_last, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hPij : companionMatrixSym Aprin i j t = bPrincipalSym Aprin j t := by
          simp [companionMatrixSym_def, hi]
        have hLij : lowerOrderMatrixSym Bdiff i j t = Bdiff j t := by
          simp [lowerOrderMatrixSym_def, hi]
        have hbP : (bPrincipalSym Aprin j t).IsUniform := hPij ▸ hP i j
        have hBd : (Bdiff j t).IsUniform := hLij ▸ hL i j
        rw [hAj_eq_bj j ht ((hHyp.2.2.2.1 j).isUniform ht) hbP hBd (w j t)]
        congr 1
        · exact (toDistr_sobolevMap_congr_sym _ (hP i j) hbP hPij _).symm
        · exact (toDistr_sobolevMap_congr_sym _ (hL i j) hBd hLij _).symm
    · have hneg := hNeg_Pos k (w k t)
      dsimp only [U, shiftNeg, ContinuousLinearMap.comp_apply] at hneg ⊢
      rw [← hw0 k hk0 t ht]
      exact hneg.symm
  · rintro ⟨U, ⟨hU_cont, hU_init, dtU, hdtU_cont, hdtU_deriv, hdtU_eq⟩, hu_rec⟩
    let w : Fin m → ℝ → H^{s + (m : ℝ) - 1}(CoordinateSpace n, ℂ) :=
      fun k t ↦ shiftNeg k (U k t)
    let dtw : Fin m → ℝ → H^{s + (m : ℝ) - 2}(CoordinateSpace n, ℂ) :=
      fun k t ↦ shiftNegLow k (dtU k t)
    have hP_unif : ∀ t ∈ Icc 0 T, ∀ i j : Fin m, (companionMatrixSym Aprin i j t).IsUniform := by
      intro t ht i j
      rw [companionMatrixSym_def]
      split_ifs
      · exact isUniform_japaneseBracket 1
      · exact Symbol.isUniform_zero
      · rw [bPrincipalSym_def, bFullSym_def]
        exact (((hHyp.2.2.2.2.1 j).isUniform ht).comp (isUniform_japaneseBracket _)).inclusion _
    have hL_unif : ∀ t ∈ Icc 0 T, ∀ i j : Fin m, (lowerOrderMatrixSym Bdiff i j t).IsUniform := by
      intro t ht i j
      rw [lowerOrderMatrixSym_def]
      split_ifs
      · exact Symbol.isUniform_zero
      · exact (hHyp.2.2.2.2.2.2.1 j).isUniform ht
    have hPos_Neg : ∀ (k : Fin m) (v : H^{s + (k.1 : ℝ)}(CoordinateSpace n, ℂ)),
        shiftPos k (shiftNeg k v) = v := by
      intro k v
      apply BesselPotentialSpace.ext
      dsimp only [shiftPos, shiftNeg]
      simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
      have hc := congrArg (fun L ↦ (L (japaneseBracketCLM (s + (k.1 : ℝ))
          (-((m : ℝ) - 1 - (k.1 : ℝ))) v)).toDistr)
        (inclusion_comp_sobolevMap
          (by linarith : s + (m : ℝ) - 1 ≤ s + (k.1 : ℝ) - (-((m : ℝ) - 1 - (k.1 : ℝ))))
          (japaneseBracket n ℂ ((m : ℝ) - 1 - (k.1 : ℝ)))
          (isUniform_japaneseBracket _))
      simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        ← japaneseBracketCLM_eq_sobolevMap] at hc
      rw [← hc, toDistr_japaneseBracketCLM_comp,
        toDistr_japaneseBracketCLM_congr_order _ (by ring : -((m : ℝ) - 1 - (k.1 : ℝ)) +
          ((m : ℝ) - 1 - (k.1 : ℝ)) = 0),
        toDistr_japaneseBracketCLM_zero]
    refine ⟨w, fun k hk0 t ht ↦ (hu_rec k hk0 t ht).symm,
      fun k ↦ (shiftNeg k).continuous.comp_continuousOn (hU_cont k),
      fun k ↦ ?_, dtw,
      fun k ↦ (shiftNegLow k).continuous.comp_continuousOn (hdtU_cont k),
      fun k t ht ↦ ?_, fun k₁ k₂ hk12 t ht ↦ ?_, fun k hklast t ht hA ↦ ?_⟩
    · dsimp only [w]
      rw [hU_init k]
      exact hNeg_Pos k (g k)
    · have hd := clm_comp_hasDerivWithinAt (shiftNegLow k) (hdtU_deriv k t ht)
      exact hd.congr (fun τ _ ↦ hNeg_comm_incl k (U k τ)) (hNeg_comm_incl k (U k t))
    · have hk1_lt : k₁.1 + 1 < m := by rw [← hk12]; exact k₂.isLt
      have hpde := hdtU_eq t ht (hP_unif t ht) (hL_unif t ht) k₁
      have hF0 : (F k₁ t).toDistr = 0 := by simp [F, companionForceSobolev, hk1_lt]
      have hL0 : ∑ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff k₁ j t)
            (hL_unif t ht k₁ j) (U j t)).toDistr = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hsym0 : lowerOrderMatrixSym Bdiff k₁ j t = 0 := by
          simp [lowerOrderMatrixSym_def, hk1_lt]
        rw [toDistr_sobolevMap_congr_sym _ (hL_unif t ht k₁ j) Symbol.isUniform_zero hsym0,
          sobolevMap_zero]
        simp
      have hP_sum : ∑ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin k₁ j t)
            (hP_unif t ht k₁ j) (U j t)).toDistr =
          (japaneseBracketCLM (s + (k₂.1 : ℝ)) 1 (U k₂ t)).toDistr := by
        rw [Finset.sum_eq_single k₂]
        · have hsym1 : companionMatrixSym Aprin k₁ k₂ t = japaneseBracket n ℂ 1 := by
            simp [companionMatrixSym_def, hk1_lt, hk12]
          rw [japaneseBracketCLM_eq_sobolevMap,
            toDistr_sobolevMap_congr_sym _ (hP_unif t ht k₁ k₂) (isUniform_japaneseBracket 1) hsym1]
        · intro j _ hj
          have hj' : j.1 ≠ k₁.1 + 1 := fun h ↦ hj (Fin.ext (h.trans hk12.symm))
          have hsym0 : companionMatrixSym Aprin k₁ j t = 0 := by
            simp [companionMatrixSym_def, hk1_lt, hj']
          rw [toDistr_sobolevMap_congr_sym _ (hP_unif t ht k₁ j) Symbol.isUniform_zero hsym0,
            sobolevMap_zero]
          simp
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hP_sum, hL0, hF0, add_zero, add_zero] at hpde
      have hdt_eq : (-I : ℂ) • dtU k₁ t =
          BesselPotentialSpace.inclusion (by rw [hk12]; push_cast; linarith)
            (japaneseBracketCLM (s + (k₂.1 : ℝ)) 1 (U k₂ t)) := by
        apply BesselPotentialSpace.ext
        simpa using hpde
      have hdtw_distr : ((-I : ℂ) • (dtw k₁ t).toDistr) =
          (japaneseBracketCLM (s + (k₁.1 : ℝ) - 1) (-((m : ℝ) - 1 - (k₁.1 : ℝ)))
            ((-I : ℂ) • dtU k₁ t)).toDistr := by
        dsimp only [dtw, shiftNegLow]
        simp [map_smul]
      rw [hdtw_distr, hdt_eq]
      have hc := congrArg (fun L ↦ (L (japaneseBracketCLM (s + (k₂.1 : ℝ)) 1 (U k₂ t))).toDistr)
        (inclusion_comp_sobolevMap
          (by rw [hk12]; push_cast; linarith : s + (k₁.1 : ℝ) - 1 ≤ s + (k₂.1 : ℝ) - 1)
          (japaneseBracket n ℂ (-((m : ℝ) - 1 - (k₁.1 : ℝ))))
          (isUniform_japaneseBracket _))
      simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        ← japaneseBracketCLM_eq_sobolevMap] at hc
      rw [← hc, toDistr_japaneseBracketCLM_comp,
        toDistr_japaneseBracketCLM_congr_order _ (by rw [hk12]; push_cast; ring :
          1 + -((m : ℝ) - 1 - (k₁.1 : ℝ)) = -((m : ℝ) - 1 - (k₂.1 : ℝ)))]
      dsimp only [w, shiftNeg]
      simp
    · have hnotlt : ¬(k.1 + 1 < m) := by omega
      have hexp0 : -((m : ℝ) - 1 - (k.1 : ℝ)) = 0 := by
        have hcast : (k.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hklast
        linarith
      have hdtw_distr : ((-I : ℂ) • (dtw k t).toDistr) = ((-I : ℂ) • (dtU k t).toDistr) := by
        dsimp only [dtw, shiftNegLow]
        simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
        rw [toDistr_japaneseBracketCLM_congr_order _ hexp0, toDistr_japaneseBracketCLM_zero]
      rw [hdtw_distr, hdtU_eq t ht (hP_unif t ht) (hL_unif t ht) k]
      have hF_last : (F k t).toDistr = (f t).toDistr := by simp [F, companionForceSobolev, hnotlt]
      rw [hF_last, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hPkj : companionMatrixSym Aprin k j t = bPrincipalSym Aprin j t := by
        simp [companionMatrixSym_def, hnotlt]
      have hLkj : lowerOrderMatrixSym Bdiff k j t = Bdiff j t := by
        simp [lowerOrderMatrixSym_def, hnotlt]
      have hbP : (bPrincipalSym Aprin j t).IsUniform := hPkj ▸ hP_unif t ht k j
      have hBd : (Bdiff j t).IsUniform := hLkj ▸ hL_unif t ht k j
      have hwj : shiftPos j (w j t) = U j t := hPos_Neg j (U j t)
      have hAj := hAj_eq_bj j ht (hA j) hbP hBd (w j t)
      rw [hwj] at hAj
      rw [hAj]
      congr 1
      · exact toDistr_sobolevMap_congr_sym _ (hP_unif t ht k j) hbP hPkj _
      · exact toDistr_sobolevMap_congr_sym _ (hL_unif t ht k j) hBd hLkj _

/-! ### Smooth (`H^∞`) companion reduction, Schur gauge transformation, and admissibility -/

/-- Smooth (`H^∞`) transform `Op(M) W` of a smooth vector `W : Fin m → 𝓢'` by an order-`0`
uniform matrix symbol `M : Fin m → Fin m → Symbol n ℂ ℂ 0`. -/
def applySym0Vec (M : Fin m → Fin m → Symbol n ℂ ℂ 0) (hM : ∀ i j, (M i j).IsUniform)
    (W : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ j, MemSmoothSobolev (W j)) (i : Fin m) :
    𝓢'(CoordinateSpace n, ℂ) :=
  ∑ j : Fin m, (sobolevMap 0 (M i j) (hM i j) ((hW j).toBessel 0)).toDistr

theorem memSmoothSobolev_applySym0Vec (M : Fin m → Fin m → Symbol n ℂ ℂ 0)
    (hM : ∀ i j, (M i j).IsUniform)
    (W : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ j, MemSmoothSobolev (W j)) (i : Fin m) :
    MemSmoothSobolev (applySym0Vec M hM W hW i) := by
  unfold applySym0Vec
  have hterm : ∀ j : Fin m,
      MemSmoothSobolev ((sobolevMap 0 (M i j) (hM i j) ((hW j).toBessel 0)).toDistr) := by
    intro j
    refine (hW j).sobolevMap (M i j) (hM i j) fun s ↦ ?_
    by_cases hs : 0 ≤ s + 0
    · have hc := congrArg (fun L ↦ (L ((hW j).toBessel (s + 0))).toDistr)
        (inclusion_comp_sobolevMap hs (M i j) (hM i j))
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        (hW j).inclusion_toBessel hs] using hc
    · have hs' : s + 0 ≤ 0 := le_of_not_ge hs
      have hc := congrArg (fun L ↦ (L ((hW j).toBessel 0)).toDistr)
        (inclusion_comp_sobolevMap hs' (M i j) (hM i j))
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        (hW j).inclusion_toBessel hs'] using hc.symm
  have hsum : ∀ S : Finset (Fin m),
      MemSmoothSobolev (∑ j ∈ S, (sobolevMap 0 (M i j) (hM i j) ((hW j).toBessel 0)).toDistr) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact memSmoothSobolev_zero
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- Projection of `applySym0Vec M hM W hW i` to `H^r(ℝⁿ, ℂ)` equals the sum of `sobolevMap r`
applied to `(hW j).toBessel r`. -/
theorem toBessel_applySym0Vec (r : ℝ) (M : Fin m → Fin m → Symbol n ℂ ℂ 0)
    (hM : ∀ i j, (M i j).IsUniform)
    (W : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ j, MemSmoothSobolev (W j)) (i : Fin m) :
    (memSmoothSobolev_applySym0Vec M hM W hW i).toBessel r =
      ∑ j : Fin m, BesselPotentialSpace.inclusion (by linarith : r ≤ r - 0)
        (sobolevMap r (M i j) (hM i j) ((hW j).toBessel r)) := by
  apply BesselPotentialSpace.ext
  rw [MemSmoothSobolev.toDistr_toBessel, toDistr_sum_fin]
  dsimp only [applySym0Vec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BesselPotentialSpace.toDistr_inclusion]
  by_cases hr : 0 ≤ r
  · have hc := congrArg (fun L ↦ (L ((hW j).toBessel r)).toDistr)
      (inclusion_comp_sobolevMap hr (M i j) (hM i j))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      (hW j).inclusion_toBessel hr] using hc.symm
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hc := congrArg (fun L ↦ (L ((hW j).toBessel 0)).toDistr)
      (inclusion_comp_sobolevMap hr' (M i j) (hM i j))
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      (hW j).inclusion_toBessel hr'] using hc

theorem applySym0Vec_def (M : Fin m → Fin m → Symbol n ℂ ℂ 0) (hM : ∀ i j, (M i j).IsUniform)
    (W : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ j, MemSmoothSobolev (W j)) (i : Fin m) :
    applySym0Vec M hM W hW i =
      ∑ j : Fin m, (sobolevMap 0 (M i j) (hM i j) ((hW j).toBessel 0)).toDistr := by
  rfl

/-- Inversion of `applySym0Vec` on `H^∞` vectors under `schurMatrixSym` and `schurInvSym`. -/
theorem applySym0Vec_schurInv_schurMatrix (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) {t : ℝ}
    (hlam : ∀ r, IsSpatialConst (lam r t))
    (W : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ j, MemSmoothSobolev (W j)) (i : Fin m) :
    applySym0Vec (fun a b ↦ schurInvSym lam a b t)
      (fun a b ↦ (isSpatialConst_schurInvSym hlam a b).isUniform)
      (applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
        (fun a b ↦ (isSpatialConst_schurMatrixSym hlam a b).isUniform) W hW)
      (memSmoothSobolev_applySym0Vec _ _ W hW) i = W i := by
  rw [applySym0Vec_def]
  have h1 : ∀ j : Fin m,
      (sobolevMap 0 (schurInvSym lam i j t)
        (isSpatialConst_schurInvSym hlam i j).isUniform
        ((memSmoothSobolev_applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
          (fun a b ↦ (isSpatialConst_schurMatrixSym hlam a b).isUniform) W hW j).toBessel
          0)).toDistr =
      ∑ k : Fin m,
        (sobolevMap 0 (mulSym0 (schurInvSym lam i j t) (schurMatrixSym lam j k t))
          (isUniform_mulSym0 (isSpatialConst_schurInvSym hlam i j).isUniform
            (isSpatialConst_schurMatrixSym hlam j k).isUniform) ((hW k).toBessel 0)).toDistr := by
    intro j
    rw [toBessel_applySym0Vec 0, map_sum, toDistr_sum_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc := congrArg (fun L ↦ (L (sobolevMap 0 (schurMatrixSym lam j k t)
        (isSpatialConst_schurMatrixSym hlam j k).isUniform ((hW k).toBessel 0))).toDistr)
      (inclusion_comp_sobolevMap (by linarith : (0 : ℝ) ≤ 0 - 0)
        (schurInvSym lam i j t) (isSpatialConst_schurInvSym hlam i j).isUniform)
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
    rw [← hc, toDistr_sobolevMap_comp_of_isSpatialConst 0
      (schurInvSym lam i j t) (isSpatialConst_schurInvSym hlam i j).isUniform
      (schurMatrixSym lam j k t) (isSpatialConst_schurMatrixSym hlam j k)]
    exact (toDistr_sobolevMap_inclusion 0 (by norm_num : (0 : ℝ) + 0 ≤ 0) _
      ((isSpatialConst_schurInvSym hlam i j).isUniform.comp
        (isSpatialConst_schurMatrixSym hlam j k).isUniform) _).symm
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_comm]
  have h2 : ∀ k : Fin m,
      ∑ j : Fin m,
        (sobolevMap 0 (mulSym0 (schurInvSym lam i j t) (schurMatrixSym lam j k t))
          (isUniform_mulSym0 (isSpatialConst_schurInvSym hlam i j).isUniform
            (isSpatialConst_schurMatrixSym hlam j k).isUniform) ((hW k).toBessel 0)).toDistr =
      if i = k then W k else 0 := by
    intro k
    have hsum_eq := sum_schurInvSym_mul_schurMatrixSym lam i k t
    have hsumU : (∑ j : Fin m, mulSym0 (schurInvSym lam i j t)
        (schurMatrixSym lam j k t)).IsUniform := by
      rw [hsum_eq]; split_ifs
      · exact isUniform_oneSym0
      · exact Symbol.isUniform_zero
    rw [← toDistr_sobolevMap_sum 0 _
      (fun j ↦ isUniform_mulSym0 (isSpatialConst_schurInvSym hlam i j).isUniform
        (isSpatialConst_schurMatrixSym hlam j k).isUniform) hsumU]
    split_ifs with hik
    · rw [toDistr_sobolevMap_congr_sym 0 hsumU isUniform_oneSym0
        (by simpa [hik] using hsum_eq), toDistr_sobolevMap_oneSym0, (hW k).toDistr_toBessel]
    · rw [toDistr_sobolevMap_congr_sym 0 hsumU Symbol.isUniform_zero
        (by simpa [hik] using hsum_eq), sobolevMap_zero]
      simp
  rw [Finset.sum_congr rfl fun k _ ↦ h2 k]
  simp

/-- Dual inversion `Op(T) (Op(T⁻¹) W) = W` on `H^∞` vectors. -/
theorem applySym0Vec_schurMatrix_schurInv (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) {t : ℝ}
    (hlam : ∀ r, IsSpatialConst (lam r t))
    (W : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ j, MemSmoothSobolev (W j)) (i : Fin m) :
    applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
      (fun a b ↦ (isSpatialConst_schurMatrixSym hlam a b).isUniform)
      (applySym0Vec (fun a b ↦ schurInvSym lam a b t)
        (fun a b ↦ (isSpatialConst_schurInvSym hlam a b).isUniform) W hW)
      (memSmoothSobolev_applySym0Vec _ _ W hW) i = W i := by
  rw [applySym0Vec_def]
  have h1 : ∀ j : Fin m,
      (sobolevMap 0 (schurMatrixSym lam i j t)
        (isSpatialConst_schurMatrixSym hlam i j).isUniform
        ((memSmoothSobolev_applySym0Vec (fun a b ↦ schurInvSym lam a b t)
          (fun a b ↦ (isSpatialConst_schurInvSym hlam a b).isUniform) W hW j).toBessel
          0)).toDistr =
      ∑ k : Fin m,
        (sobolevMap 0 (mulSym0 (schurMatrixSym lam i j t) (schurInvSym lam j k t))
          (isUniform_mulSym0 (isSpatialConst_schurMatrixSym hlam i j).isUniform
            (isSpatialConst_schurInvSym hlam j k).isUniform) ((hW k).toBessel 0)).toDistr := by
    intro j
    rw [toBessel_applySym0Vec 0, map_sum, toDistr_sum_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc := congrArg (fun L ↦ (L (sobolevMap 0 (schurInvSym lam j k t)
        (isSpatialConst_schurInvSym hlam j k).isUniform ((hW k).toBessel 0))).toDistr)
      (inclusion_comp_sobolevMap (by linarith : (0 : ℝ) ≤ 0 - 0)
        (schurMatrixSym lam i j t) (isSpatialConst_schurMatrixSym hlam i j).isUniform)
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
    rw [← hc, toDistr_sobolevMap_comp_of_isSpatialConst 0
      (schurMatrixSym lam i j t) (isSpatialConst_schurMatrixSym hlam i j).isUniform
      (schurInvSym lam j k t) (isSpatialConst_schurInvSym hlam j k)]
    exact (toDistr_sobolevMap_inclusion 0 (by norm_num : (0 : ℝ) + 0 ≤ 0) _
      ((isSpatialConst_schurMatrixSym hlam i j).isUniform.comp
        (isSpatialConst_schurInvSym hlam j k).isUniform) _).symm
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_comm]
  have h2 : ∀ k : Fin m,
      ∑ j : Fin m,
        (sobolevMap 0 (mulSym0 (schurMatrixSym lam i j t) (schurInvSym lam j k t))
          (isUniform_mulSym0 (isSpatialConst_schurMatrixSym hlam i j).isUniform
            (isSpatialConst_schurInvSym hlam j k).isUniform) ((hW k).toBessel 0)).toDistr =
      if i = k then W k else 0 := by
    intro k
    have hsum_eq := sum_schurMatrixSym_mul_schurInvSym lam i k t
    have hsumU : (∑ j : Fin m, mulSym0 (schurMatrixSym lam i j t)
        (schurInvSym lam j k t)).IsUniform := by
      rw [hsum_eq]; split_ifs
      · exact isUniform_oneSym0
      · exact Symbol.isUniform_zero
    rw [← toDistr_sobolevMap_sum 0 _
      (fun j ↦ isUniform_mulSym0 (isSpatialConst_schurMatrixSym hlam i j).isUniform
        (isSpatialConst_schurInvSym hlam j k).isUniform) hsumU]
    split_ifs with hik
    · rw [toDistr_sobolevMap_congr_sym 0 hsumU isUniform_oneSym0
        (by simpa [hik] using hsum_eq), toDistr_sobolevMap_oneSym0, (hW k).toDistr_toBessel]
    · rw [toDistr_sobolevMap_congr_sym 0 hsumU Symbol.isUniform_zero
        (by simpa [hik] using hsum_eq), sobolevMap_zero]
      simp
  rw [Finset.sum_congr rfl fun k _ ↦ h2 k]
  simp

/-- **Bridge Theorem: `IsHigherOrderHyperbolicOp ∧ MeetsHyperbolicLevi` implies
`IsAnisotropicUpperTriangularSys`** for
`(upperTriPrincipalSym lam, transformedLowerSym lam dlam Bdiff)`. -/
theorem isAnisotropicUpperTriangularSys_of_isHigherOrderHyperbolicOp {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hLevi : MeetsHyperbolicLevi T Bdiff lam dlam) :
    IsAnisotropicUpperTriangularSys T (upperTriPrincipalSym lam)
      (transformedLowerSym lam dlam Bdiff) := by
  refine ⟨hHyp.1, hHyp.2.1, hHyp.2.2.1, fun i j hji t _ ↦ ?_, fun k t ht x ξ ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j hji ↦ ?_⟩
  · have hne1 : i ≠ j := fun h ↦ by subst h; omega
    have hne2 : j.1 ≠ i.1 + 1 := by omega
    simp [upperTriPrincipalSym_def, hne1, hne2]
  · simp only [upperTriPrincipalSym_def, ↓reduceIte]
    exact hHyp.2.2.2.2.2.2.2.2.2.2.2.1 k t ht x ξ
  · have hfun : upperTriPrincipalSym lam i j =
        if i = j then lam i.1
        else if j.1 = i.1 + 1 then fun _ ↦ japaneseBracket n ℂ 1
        else fun _ ↦ 0 := by
      funext t
      rw [upperTriPrincipalSym_def]
      split_ifs <;> rfl
    rw [hfun]
    split_ifs
    · exact (hHyp.2.2.2.2.2.2.2.2.1 i.1).continuousOnUniform
    · exact continuousOnUniform_const (Icc 0 T) (isUniform_japaneseBracket 1)
    · exact continuousOnUniform_zero (Icc 0 T)
  · have hfun : transformedLowerSym lam dlam Bdiff i j =
        fun t ↦ dMatrixSym lam Bdiff i j t - eMatrixSym lam dlam i j t :=
      funext fun t ↦ transformedLowerSym_def lam dlam Bdiff i j t
    rw [hfun]
    exact (continuousOnUniform_dMatrixSym
      (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
      hHyp.2.2.2.2.2.2.1 i j).sub
      (continuousOnUniform_eMatrixSym hHyp.2.2.2.2.2.2.2.2.1 i j)
  · by_cases hi : i.1 + 1 < m
    · obtain ⟨eLow, heLow_cont, heLow_eq⟩ := hLevi.1 i j hji hi
      refine ⟨fun t ↦ -eLow t, heLow_cont.neg, fun t ht ↦ ?_⟩
      simp only [transformedLowerSym_def, dMatrixSym_def, hi, ↓reduceIte, zero_sub, map_neg]
      rw [heLow_eq t ht]
    · have hilast : i.1 + 1 = m := by have := i.isLt; omega
      obtain ⟨lLow, hlLow_cont, hlLow_eq⟩ := hLevi.2 i j hji hilast
      refine ⟨lLow, hlLow_cont, fun t ht ↦ ?_⟩
      simp only [transformedLowerSym_def, dMatrixSym_def, hi, ↓reduceIte]
      exact hlLow_eq t ht

end OperatorReduction

end Papers.arxiv_2405_04927
