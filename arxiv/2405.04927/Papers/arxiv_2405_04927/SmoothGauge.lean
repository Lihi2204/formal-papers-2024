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

public import Papers.arxiv_2405_04927.SmoothCompanion

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Forward Smooth (`H^∞`) Schur Gauge Transformation (`V ↦ U = Op(T) V`)

Formalizes the forward operator-level Schur transformation `U(t) = Op(T(t)) V(t)` of Garetto and
Sabitbek (`arXiv:2405.04927v1`) at smooth Sobolev (`H^∞(ℝⁿ, ℂ) = ⋂_{s ∈ ℝ} H^s(ℝⁿ, ℂ)`)
regularity: every smooth solution `V` of the upper-triangular system `(P, D - E)` with initial
data `V₀` and forcing `F = (0, ..., 0, f)` transforms via `schurMatrixSym` (`T`) into a smooth
solution `U` of the first-order companion system `(A, B)` with initial data `Op(T(0)) V₀` and
forcing `F`, with zero lower-order remainder because `T(t, ξ)` is spatially constant.

## Main declarations

- `Papers.arxiv_2405_04927.isSmoothCompanionSol_of_isSmoothUpperTriangularSol`: forward smooth
  gauge transformation sending any `H^∞` solution `V` of `(upperTriPrincipalSym lam,
  transformedLowerSym lam dlam Bdiff)` to an `H^∞` solution `U = Op(T) V` of
  `(companionMatrixSym Aprin, lowerOrderMatrixSym Bdiff)`.

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Section 3.1, eq. (11) (lines 715–769): operator-level gauge substitution `U = T V`
    relating `D_t V = P V + (D - E) V + T⁻¹ F` and `D_t U = A U + B U + F`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

section SmoothGauge

variable {n m : ℕ}

private theorem isUniform_neg_sym {ord : ℝ} {a : Symbol n ℂ ℂ ord} (ha : a.IsUniform) :
    (-a).IsUniform := by
  simpa using ha.smul (-1 : ℂ)

private theorem isUniform_sub_sym {ord : ℝ} {a b : Symbol n ℂ ℂ ord}
    (ha : a.IsUniform) (hb : b.IsUniform) : (a - b).IsUniform := by
  simpa [sub_eq_add_neg] using ha.add (isUniform_neg_sym hb)

/-- Differentiate `L : X →L[ℂ] Y` composed with `g : ℝ → X` within `S ⊆ ℝ` via `restrictScalars ℝ`.
-/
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
    { toFun := fun L ↦ L.restrictScalars ℝ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let R : (X →L[ℂ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    Rlin.mkContinuous 1 fun L ↦ by
      rw [one_mul]; exact (ContinuousLinearMap.norm_restrictScalars L).le
  have hAR : HasDerivWithinAt (fun τ ↦ (A τ).restrictScalars ℝ) (A'.restrictScalars ℝ) S t :=
    R.hasFDerivAt.comp_hasDerivWithinAt t hA
  simpa using hAR.clm_apply hv

/-- Congruence of `sobolevMap` in the symbol and `IsUniform` proof (in `𝓢'`). -/
private theorem toDistr_sobolevMap_congr_sym (s : ℝ) {ord : ℝ} {a₁ a₂ : Symbol n ℂ ℂ ord}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (h : a₁ = a₂)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s a₁ ha₁ u).toDistr = (sobolevMap s a₂ ha₂ u).toDistr := by
  subst h; rw [sobolevMap_congr_proof s a₁ ha₁ ha₂]

/-- Action of `oneSym0 n` on `H^s` is the identity in `𝓢'(ℝⁿ, ℂ)`. -/
private theorem toDistr_sobolevMap_oneSym0 (s : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s (oneSym0 n) isUniform_oneSym0 u).toDistr = u.toDistr := by
  rw [toDistr_sobolevMap_congr_sym s isUniform_oneSym0 (isUniform_japaneseBracket 0)
    japaneseBracket_zero.symm, ← japaneseBracketCLM_eq_sobolevMap, toDistr_japaneseBracketCLM_zero]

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
    (hSum : (∑ i : ι, f i).IsUniform) (u : H^{s}(CoordinateSpace n, ℂ)) :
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
      | insert b T hb ihT => rw [Finset.sum_insert hb]; exact (hf b).add ihT
    rw [toDistr_sobolevMap_congr_sym s hS ((hf a).add hSumS) (Finset.sum_insert ha),
      sobolevMap_add s (hf a) hSumS, add_apply, BesselPotentialSpace.toDistr_add,
      ih hSumS, Finset.sum_insert ha]

private theorem contOn_finSum {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [ContinuousAdd X]
    (f : Fin m → ℝ → X) {S : Set ℝ} (hf : ∀ j, ContinuousOn (f j) S) :
    ContinuousOn (fun t ↦ ∑ j : Fin m, f j t) S := by
  classical
  suffices ∀ A : Finset (Fin m), ContinuousOn (fun t ↦ ∑ j ∈ A, f j t) S from this Finset.univ
  intro A; induction A using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a A ha ih =>
    have hfn : (fun t ↦ ∑ j ∈ insert a A, f j t) = fun t ↦ f a t + ∑ j ∈ A, f j t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfn]; exact (hf a).add ih

private theorem hasDerivWithinAt_finSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : Fin m → ℝ → X) (dg : Fin m → X) {S : Set ℝ} {t : ℝ}
    (hdg : ∀ j, HasDerivWithinAt (g j) (dg j) S t) :
    HasDerivWithinAt (fun τ ↦ ∑ j : Fin m, g j τ) (∑ j : Fin m, dg j) S t := by
  classical
  suffices ∀ A : Finset (Fin m),
      HasDerivWithinAt (fun τ ↦ ∑ j ∈ A, g j τ) (∑ j ∈ A, dg j) S t from this Finset.univ
  intro A; induction A using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t S (0 : X)
  | insert a A ha ih =>
    have hfn : (fun τ ↦ ∑ j ∈ insert a A, g j τ) = fun τ ↦ g a τ + ∑ j ∈ A, g j τ :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact (hdg a).add ih

/-- Truncated smooth matrix operator `t ↦ if t ∈ [0, T] then Op(M t) W(t) else 0`. -/
abbrev cutApplySym0Vec {n m : ℕ} (T : ℝ) (M : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0)
    (hM_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (M a b t))
    (W : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ k t, MemSmoothSobolev (W k t)) :
    Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun i t ↦
  if ht : t ∈ Icc 0 T then
    applySym0Vec (fun a b ↦ M a b t) (fun a b ↦ (hM_sc a b t ht).isUniform)
      (fun j ↦ W j t) (fun j ↦ hW j t) i
  else 0

/-- Evaluation formula for `cutApplySym0Vec` avoiding cross-file `dsimp` unfolding. -/
theorem cutApplySym0Vec_apply {n m : ℕ} (T : ℝ) (M : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0)
    (hM_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (M a b t))
    (W : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ k t, MemSmoothSobolev (W k t))
    (i : Fin m) (t : ℝ) :
    cutApplySym0Vec T M hM_sc W hW i t =
      if ht : t ∈ Icc 0 T then
        applySym0Vec (fun a b ↦ M a b t) (fun a b ↦ (hM_sc a b t ht).isUniform)
          (fun j ↦ W j t) (fun j ↦ hW j t) i
      else 0 := rfl

/-- Spatial constancy of `schurMatrixSym lam` on `[0, T]` from `IsHigherOrderHyperbolicOp`. -/
theorem isSpatialConst_schurMatrixSym_of_hyp {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (a b : Fin m) (t : ℝ) (ht : t ∈ Icc 0 T) : IsSpatialConst (schurMatrixSym lam a b t) :=
  isSpatialConst_schurMatrixSym (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b

/-- Uniformity of `schurMatrixSym lam` at `t = 0` from `IsHigherOrderHyperbolicOp`. -/
theorem isUniform_schurMatrixSym_zero_of_hyp {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (a b : Fin m) : (schurMatrixSym lam a b 0).IsUniform :=
  (isSpatialConst_schurMatrixSym_of_hyp hHyp a b 0 ⟨le_rfl, hHyp.1.le⟩).isUniform

/-- Forward smooth gauge transformation (`V ↦ U = Op(T) V`): under `IsHigherOrderHyperbolicOp`,
if `V` is an `H^∞` solution of `(upperTriPrincipalSym lam, transformedLowerSym lam dlam Bdiff)`
with initial data `V₀` and forcing `companionForceSmooth f`, then `U(t) = Op(T(t)) V(t)`
(`schurMatrixSym`, extended by `0` outside `[0, T]`) is an `H^∞` solution of
`(companionMatrixSym Aprin, lowerOrderMatrixSym Bdiff)` with initial data `Op(T(0)) V₀` and
forcing `companionForceSmooth f`. -/
theorem isSmoothCompanionSol_of_isSmoothUpperTriangularSol {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0} {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (V₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hV₀ : ∀ k, MemSmoothSobolev (V₀ k))
    (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (V : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hV : ∀ k t, MemSmoothSobolev (V k t))
    (hSol : IsSmoothUpperTriangularSol T (upperTriPrincipalSym lam)
      (transformedLowerSym lam dlam Bdiff) V₀ hV₀
      (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf) V) :
    IsSmoothUpperTriangularSol T (companionMatrixSym Aprin) (lowerOrderMatrixSym Bdiff)
      (applySym0Vec (fun a b ↦ schurMatrixSym lam a b 0)
        (isUniform_schurMatrixSym_zero_of_hyp hHyp) V₀ hV₀)
      (memSmoothSobolev_applySym0Vec _ (isUniform_schurMatrixSym_zero_of_hyp hHyp) V₀ hV₀)
      (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf)
      (cutApplySym0Vec T (schurMatrixSym lam)
        (isSpatialConst_schurMatrixSym_of_hyp hHyp) V hV) := by
  let hT0 := isUniform_schurMatrixSym_zero_of_hyp hHyp
  let U := cutApplySym0Vec T (schurMatrixSym lam)
    (isSpatialConst_schurMatrixSym_of_hyp hHyp) V hV
  rcases hSol with ⟨hV', hV_sol⟩
  have hT_pos : 0 < T := hHyp.1
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hM_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (schurMatrixSym lam a b t) :=
    fun a b t ht ↦ isSpatialConst_schurMatrixSym (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b
  have hdM_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T,
      IsSpatialConst (schurMatrixDerivSym lam dlam a b t) :=
    fun a b t ht ↦ isSpatialConst_schurMatrixDerivSym
      (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht)
      (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.2.1 r t ht) a b
  have hP_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (upperTriPrincipalSym lam a b t) := by
    intro a b t ht; rw [upperTriPrincipalSym_def]; split_ifs
    · exact hHyp.2.2.2.2.2.2.2.2.2.1 a.1 t ht
    · exact isSpatialConst_japaneseBracket 1
    · exact isSpatialConst_zero 1
  have hE_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (eMatrixSym lam dlam a b t) := by
    intro a b t ht; rw [eMatrixSym_def]
    refine IsSpatialConst.smul (-I) ?_
    have hsum : ∀ S : Finset (Fin m), IsSpatialConst
        (∑ k ∈ S, mulSym0 (schurInvSym lam a k t) (schurMatrixDerivSym lam dlam k b t)) := by
      intro S; induction S using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact isSpatialConst_zero 0
      | insert c S hc ih =>
        rw [Finset.sum_insert hc]
        exact (isSpatialConst_mulSym0
          (isSpatialConst_schurInvSym (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a c)
          (hdM_sc c b t ht)).add ih
    exact hsum Finset.univ
  have hL₁_unif : ∀ a b : Fin m, ∀ t ∈ Icc 0 T,
      (transformedLowerSym lam dlam Bdiff a b t).IsUniform := fun a b t ht ↦ by
    rw [transformedLowerSym_def]
    exact isUniform_sub_sym ((continuousOnUniform_dMatrixSym
      (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
      hHyp.2.2.2.2.2.2.1 a b).isUniform ht) ((hE_sc a b t ht).isUniform)
  let Mcut (a b : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
    if t ∈ Icc 0 T then schurMatrixSym lam a b t else 0
  let dMcut (a b : Fin m) (t : ℝ) : Symbol n ℂ ℂ 0 :=
    if t ∈ Icc 0 T then schurMatrixDerivSym lam dlam a b t else 0
  have hMcut_eq : ∀ (a b : Fin m) {t : ℝ}, t ∈ Icc 0 T → Mcut a b t = schurMatrixSym lam a b t :=
    fun a b {_} ht ↦ by dsimp only [Mcut]; simp only [ht, ↓reduceIte]
  have hdMcut_eq : ∀ (a b : Fin m) {t : ℝ}, t ∈ Icc 0 T →
      dMcut a b t = schurMatrixDerivSym lam dlam a b t :=
    fun a b {_} ht ↦ by dsimp only [dMcut]; simp only [ht, ↓reduceIte]
  have hMcut_sc : ∀ a b : Fin m, ∀ t : ℝ, IsSpatialConst (Mcut a b t) := by
    intro a b t; dsimp only [Mcut]; split_ifs with ht
    exacts [hM_sc a b t ht, isSpatialConst_zero 0]
  have hdMcut_sc : ∀ a b : Fin m, ∀ t : ℝ, IsSpatialConst (dMcut a b t) := by
    intro a b t; dsimp only [dMcut]; split_ifs with ht
    exacts [hdM_sc a b t ht, isSpatialConst_zero 0]
  have hMcutU : ∀ a b : Fin m, ∀ t : ℝ, (Mcut a b t).IsUniform :=
    fun a b t ↦ (hMcut_sc a b t).isUniform
  have hdMcutU : ∀ a b : Fin m, ∀ t : ℝ, (dMcut a b t).IsUniform :=
    fun a b t ↦ (hdMcut_sc a b t).isUniform
  have hM_deriv := hasTimeDerivWithinUniform_schurMatrixSym (S := Icc 0 T) (m := m)
    hHyp.2.2.2.2.2.2.2.2.1
  have hMcut_cont : ∀ a b : Fin m, ContinuousOnUniform (Icc 0 T) (Mcut a b) := fun a b ↦ by
    have hc := (hM_deriv a b).continuousOnUniform
    rw [continuousOnUniform_iff] at hc ⊢
    refine ⟨fun t _ ↦ hMcutU a b t, fun α β t₀ ht₀ ↦ ?_⟩
    have hmem : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t ∈ Icc 0 T := eventually_mem_nhdsWithin
    exact (hc.2 α β t₀ ht₀).congr' (hmem.mono fun t ht ↦ by
      dsimp only
      rw [hMcut_eq a b ht, hMcut_eq a b ht₀])
  have hdMcut_cont : ∀ a b : Fin m, ContinuousOnUniform (Icc 0 T) (dMcut a b) := fun a b ↦ by
    have hc := (hM_deriv a b).continuousOnUniform_deriv
    rw [continuousOnUniform_iff] at hc ⊢
    refine ⟨fun t _ ↦ hdMcutU a b t, fun α β t₀ ht₀ ↦ ?_⟩
    have hmem : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t ∈ Icc 0 T := eventually_mem_nhdsWithin
    exact (hc.2 α β t₀ ht₀).congr' (hmem.mono fun t ht ↦ by
      dsimp only
      rw [hdMcut_eq a b ht, hdMcut_eq a b ht₀])
  have hMcut_deriv : ∀ a b : Fin m,
      HasTimeDerivWithinUniform (Icc 0 T) (Mcut a b) (dMcut a b) := fun a b ↦ by
    have hd := hM_deriv a b
    rw [hasTimeDerivWithinUniform_iff] at hd ⊢
    refine ⟨hMcut_cont a b, hdMcut_cont a b, fun t ht x ξ ↦ ?_, fun α β t₀ ht₀ ↦ ?_⟩
    · have hmem : ∀ᶠ τ in 𝓝[Icc 0 T] t, τ ∈ Icc 0 T := eventually_mem_nhdsWithin
      have hfeq : (fun τ ↦ (Mcut a b τ).coefficient (x, ξ)) =ᶠ[𝓝[Icc 0 T] t]
          fun τ ↦ (schurMatrixSym lam a b τ).coefficient (x, ξ) :=
        hmem.mono fun τ hτ ↦ by dsimp only; rw [hMcut_eq a b hτ]
      have h1 := (hd.2.2.1 t ht x ξ).congr_of_eventuallyEq hfeq (by rw [hMcut_eq a b ht])
      rwa [← hdMcut_eq a b ht] at h1
    · have hmem : ∀ᶠ t in 𝓝[Icc 0 T \ {t₀}] t₀, t ∈ Icc 0 T \ {t₀} := eventually_mem_nhdsWithin
      exact (hd.2.2.2 α β t₀ ht₀).congr' (hmem.mono fun t ht ↦ by
        dsimp only
        rw [hMcut_eq a b ht.1, hMcut_eq a b ht₀, hdMcut_eq a b ht₀])
  have hU : ∀ k t, MemSmoothSobolev (U k t) := fun k t ↦ by
    dsimp only [U, cutApplySym0Vec]; split_ifs with ht
    · exact memSmoothSobolev_applySym0Vec _ _ _ _ k
    · exact memSmoothSobolev_zero
  refine ⟨hU, fun s ↦ ?_⟩
  let R : ℝ := s + (m : ℝ) + 1
  have hR_def : R = s + (m : ℝ) + 1 := rfl
  obtain ⟨hVR_cont, hVR_0, dtVR, hdtVR_cont, hdtVR_deriv, hpdeR⟩ := hV_sol R
  have hU_bessel : ∀ (i : Fin m) (t : ℝ), t ∈ Icc 0 T →
      (hU i t).toBessel (s + (i.1 : ℝ)) =
        ∑ j : Fin m, BesselPotentialSpace.inclusion
          (by have := Nat.cast_lt (α := ℝ).mpr i.isLt; have := Nat.cast_nonneg (α := ℝ) j.1
              linarith : s + (i.1 : ℝ) ≤ R + (j.1 : ℝ) - 0)
          (sobolevMap (R + (j.1 : ℝ)) (Mcut i j t) (hMcutU i j t)
            ((hV' j t).toBessel (R + (j.1 : ℝ)))) := fun i t ht ↦ by
    apply BesselPotentialSpace.ext
    rw [(hU i t).toDistr_toBessel, toDistr_sum_fin]
    dsimp only [U, cutApplySym0Vec]; simp only [ht, ↓reduceDIte, applySym0Vec_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [BesselPotentialSpace.toDistr_inclusion]
    have hMU : (schurMatrixSym lam i j t).IsUniform := (hM_sc i j t ht).isUniform
    rw [toDistr_sobolevMap_congr_sym _ (hMcutU i j t) hMU (hMcut_eq i j ht)]
    by_cases hr : 0 ≤ R + (j.1 : ℝ)
    · have hc := congrArg (fun L ↦ (L ((hV' j t).toBessel (R + (j.1 : ℝ)))).toDistr)
        (inclusion_comp_sobolevMap hr (schurMatrixSym lam i j t) hMU)
      have hb : BesselPotentialSpace.inclusion hr ((hV' j t).toBessel (R + (j.1 : ℝ))) =
          (hV j t).toBessel 0 := by apply BesselPotentialSpace.ext; simp
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion, hb]
        using hc.symm
    · have hr' : R + (j.1 : ℝ) ≤ 0 := le_of_not_ge hr
      have hc := congrArg (fun L ↦ (L ((hV j t).toBessel 0)).toDistr)
        (inclusion_comp_sobolevMap hr' (schurMatrixSym lam i j t) hMU)
      have hb : BesselPotentialSpace.inclusion hr' ((hV j t).toBessel 0) =
          (hV' j t).toBessel (R + (j.1 : ℝ)) := by apply BesselPotentialSpace.ext; simp
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion, hb]
        using hc
  let incHi (i j : Fin m) :
      H^{R + (j.1 : ℝ) - 0}(CoordinateSpace n, ℂ) →L[ℂ]
        H^{s + (i.1 : ℝ)}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion
      (by have := Nat.cast_lt (α := ℝ).mpr i.isLt; have := Nat.cast_nonneg (α := ℝ) j.1; linarith)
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
  let dtU (i : Fin m) (t : ℝ) : H^{s + (i.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
    ∑ j : Fin m,
      (incLo0 i j (sobolevMap (R + (j.1 : ℝ)) (dMcut i j t) (hdMcutU i j t)
        ((hV' j t).toBessel (R + (j.1 : ℝ)))) +
      incLo i j (sobolevMap (R + (j.1 : ℝ) - 1) (Mcut i j t) (hMcutU i j t) (dtVR j t)))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, dtU, fun i ↦ ?_, fun i t ht ↦ ?_, fun t ht hA_U hB_U i ↦ ?_⟩
  · refine (contOn_finSum _ fun j ↦ ?_).congr fun t ht ↦ hU_bessel i t ht
    exact (incHi i j).continuous.comp_continuousOn (ContinuousOn.clm_apply
      ((hMcut_cont i j).continuousOn_sobolevMap (R + (j.1 : ℝ))
        (fun τ _ ↦ hMcut_sc i j τ) (hMcutU i j))
      (hVR_cont j))
  · dsimp only
    rw [hU_bessel i 0 h0_mem]
    apply BesselPotentialSpace.ext
    rw [toDistr_sum_fin, MemSmoothSobolev.toDistr_toBessel, applySym0Vec_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [BesselPotentialSpace.toDistr_inclusion]
    have hj0 : (hV' j 0).toBessel (R + (j.1 : ℝ)) = (hV₀ j).toBessel (R + (j.1 : ℝ)) := hVR_0 j
    rw [hj0, toDistr_sobolevMap_congr_sym _ (hMcutU i j 0) (hT0 i j) (hMcut_eq i j h0_mem)]
    by_cases hr : 0 ≤ R + (j.1 : ℝ)
    · have hc := congrArg (fun L ↦ (L ((hV₀ j).toBessel (R + (j.1 : ℝ)))).toDistr)
        (inclusion_comp_sobolevMap hr (schurMatrixSym lam i j 0) (hT0 i j))
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        (hV₀ j).inclusion_toBessel hr] using hc
    · have hr' : R + (j.1 : ℝ) ≤ 0 := le_of_not_ge hr
      have hc := congrArg (fun L ↦ (L ((hV₀ j).toBessel 0)).toDistr)
        (inclusion_comp_sobolevMap hr' (schurMatrixSym lam i j 0) (hT0 i j))
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
        (hV₀ j).inclusion_toBessel hr'] using hc.symm
  · refine contOn_finSum _ fun j ↦ ContinuousOn.add ?_ ?_
    · exact (incLo0 i j).continuous.comp_continuousOn (ContinuousOn.clm_apply
        ((hdMcut_cont i j).continuousOn_sobolevMap (R + (j.1 : ℝ))
          (fun τ _ ↦ hdMcut_sc i j τ) (hdMcutU i j))
        (hVR_cont j))
    · exact (incLo i j).continuous.comp_continuousOn (ContinuousOn.clm_apply
        ((hMcut_cont i j).continuousOn_sobolevMap (R + (j.1 : ℝ) - 1)
          (fun τ _ ↦ hMcut_sc i j τ) (hMcutU i j))
        (hdtVR_cont j))
  · have hmem : ∀ᶠ τ in 𝓝[Icc 0 T] t, τ ∈ Icc 0 T := eventually_mem_nhdsWithin
    have hsum_deriv : HasDerivWithinAt
        (fun τ ↦ ∑ j : Fin m, incLo i j
          (sobolevMap (R + (j.1 : ℝ) - 1) (Mcut i j τ) (hMcutU i j τ)
            (BesselPotentialSpace.inclusion
              (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              ((hV' j τ).toBessel (R + (j.1 : ℝ))))))
        (dtU i t) (Icc 0 T) t :=
      hasDerivWithinAt_finSum _ _ fun j ↦ by
        have hM_op := (hMcut_deriv i j).hasDerivWithinAt_sobolevMap (R + (j.1 : ℝ) - 1)
          (fun τ _ ↦ hMcut_sc i j τ) (fun τ _ ↦ hdMcut_sc i j τ) (hMcutU i j) ht (hdMcutU i j t)
        have hprod := clm_comp_hasDerivWithinAt (incLo i j)
          (clm_apply_hasDerivWithinAt hM_op (hdtVR_deriv j t ht))
        have hd_eq : incLo i j (sobolevMap (R + (j.1 : ℝ) - 1) (dMcut i j t) (hdMcutU i j t)
            (BesselPotentialSpace.inclusion (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              ((hV' j t).toBessel (R + (j.1 : ℝ))))) =
            incLo0 i j (sobolevMap (R + (j.1 : ℝ)) (dMcut i j t) (hdMcutU i j t)
              ((hV' j t).toBessel (R + (j.1 : ℝ)))) := by
          apply BesselPotentialSpace.ext
          have hc := congrArg (fun L ↦ (L ((hV' j t).toBessel (R + (j.1 : ℝ)))).toDistr)
            (inclusion_comp_sobolevMap (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              (dMcut i j t) (hdMcutU i j t))
          simpa only [incLo, incLo0, ContinuousLinearMap.comp_apply,
            BesselPotentialSpace.toDistr_inclusion] using hc.symm
        rw [map_add, hd_eq] at hprod
        exact hprod
    have heq_on : ∀ τ ∈ Icc 0 T,
        BesselPotentialSpace.inclusion (by linarith : s + (i.1 : ℝ) - 1 ≤ s + (i.1 : ℝ))
          ((hU i τ).toBessel (s + (i.1 : ℝ))) =
        ∑ j : Fin m, incLo i j
          (sobolevMap (R + (j.1 : ℝ) - 1) (Mcut i j τ) (hMcutU i j τ)
            (BesselPotentialSpace.inclusion
              (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
              ((hV' j τ).toBessel (R + (j.1 : ℝ))))) := fun τ hτ ↦ by
      rw [hU_bessel i τ hτ, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      apply BesselPotentialSpace.ext
      have hc := congrArg (fun L ↦ (L ((hV' j τ).toBessel (R + (j.1 : ℝ)))).toDistr)
        (inclusion_comp_sobolevMap (by linarith : R + (j.1 : ℝ) - 1 ≤ R + (j.1 : ℝ))
          (Mcut i j τ) (hMcutU i j τ))
      simpa only [incLo, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
        using hc
    exact hsum_deriv.congr_of_eventuallyEq
      (hmem.mono fun τ hτ ↦ by dsimp only; exact heq_on τ hτ)
      (by dsimp only; exact heq_on t ht)
  · let Q : ℝ := R + (m : ℝ)
    have hQ_def : Q = R + (m : ℝ) := rfl
    have hVQ_eq_P : ∀ j k : Fin m, ∀ {ord : ℝ} (sym : Symbol n ℂ ℂ ord) (hsym : sym.IsUniform),
        (sobolevMap (R + (k.1 : ℝ)) sym hsym ((hV' k t).toBessel (R + (k.1 : ℝ)))).toDistr =
        (sobolevMap (Q + (k.1 : ℝ)) sym hsym ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
      intro _ k ord sym hsym
      have hle : R + (k.1 : ℝ) ≤ Q + (k.1 : ℝ) := by
        have := Nat.cast_nonneg (α := ℝ) m; linarith
      have hc := congrArg (fun L ↦ (L ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr)
        (inclusion_comp_sobolevMap hle sym hsym)
      have hb : BesselPotentialSpace.inclusion hle ((hV' k t).toBessel (Q + (k.1 : ℝ))) =
          (hV' k t).toBessel (R + (k.1 : ℝ)) := by apply BesselPotentialSpace.ext; simp
      simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion, hb]
        using hc.symm
    have hMU : ∀ a b : Fin m, (schurMatrixSym lam a b t).IsUniform :=
      fun a b ↦ (hM_sc a b t ht).isUniform
    have hdMU : ∀ a b : Fin m, (schurMatrixDerivSym lam dlam a b t).IsUniform :=
      fun a b ↦ (hdM_sc a b t ht).isUniform
    have hPU : ∀ a b : Fin m, (upperTriPrincipalSym lam a b t).IsUniform :=
      fun a b ↦ (hP_sc a b t ht).isUniform
    have hLU : ∀ a b : Fin m, (transformedLowerSym lam dlam Bdiff a b t).IsUniform :=
      fun a b ↦ hL₁_unif a b t ht
    have hEU : ∀ a b : Fin m, (eMatrixSym lam dlam a b t).IsUniform :=
      fun a b ↦ (hE_sc a b t ht).isUniform
    have hRHS_A : ∑ j : Fin m,
        (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hA_U i j)
          ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr =
        ∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ))
            (∑ j : Fin m, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
              ((companionMatrixSym Aprin i j t).comp (schurMatrixSym lam j k t)))
            (by
              have hs_u : ∀ S : Finset (Fin m),
                  (∑ j ∈ S, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
                    ((companionMatrixSym Aprin i j t).comp
                      (schurMatrixSym lam j k t))).IsUniform := by
                intro S; induction S using Finset.induction_on with
                | empty => simpa using Symbol.isUniform_zero
                | insert a S ha ih =>
                  rw [Finset.sum_insert ha]
                  exact (((hA_U i a).comp (hMU a k)).inclusion _).add ih
              exact hs_u Finset.univ)
            ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
      have hj_exp : ∀ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hA_U i j)
            ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr =
          ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ))
              (Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
                ((companionMatrixSym Aprin i j t).comp (schurMatrixSym lam j k t)))
              (((hA_U i j).comp (hMU j k)).inclusion _)
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
        intro j
        rw [hU_bessel j t ht, map_sum, toDistr_sum_fin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hMc : sobolevMap (R + (k.1 : ℝ)) (Mcut j k t) (hMcutU j k t) =
            sobolevMap (R + (k.1 : ℝ)) (schurMatrixSym lam j k t) (hMU j k) := by
          dsimp only [Mcut]; simp only [ht, ↓reduceIte]
        rw [hMc]
        have hc := congrArg (fun L ↦ (L (sobolevMap (R + (k.1 : ℝ))
            (schurMatrixSym lam j k t) (hMU j k)
            ((hV' k t).toBessel (R + (k.1 : ℝ))))).toDistr)
          (inclusion_comp_sobolevMap
            (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                linarith : s + (j.1 : ℝ) ≤ R + (k.1 : ℝ) - 0)
            (companionMatrixSym Aprin i j t) (hA_U i j))
        simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
        rw [← hc, toDistr_sobolevMap_comp_of_isSpatialConst (R + (k.1 : ℝ))
          (companionMatrixSym Aprin i j t) (hA_U i j)
          (schurMatrixSym lam j k t) (hM_sc j k t ht),
          ← toDistr_sobolevMap_inclusion (R + (k.1 : ℝ)) (by norm_num : (1 : ℝ) + 0 ≤ 1) _
            ((hA_U i j).comp (hMU j k)) _]
        exact hVQ_eq_P j k _ _
      rw [Finset.sum_congr rfl fun j _ ↦ hj_exp j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
        (fun j ↦ ((hA_U i j).comp (hMU j k)).inclusion _) _ _).symm
    have hRHS_B : ∑ j : Fin m,
        (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hB_U i j)
          ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr =
        ∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ)) (dMatrixSym lam Bdiff i k t)
            ((continuousOnUniform_dMatrixSym
              (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
              hHyp.2.2.2.2.2.2.1 i k).isUniform ht)
            ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
      have hj_exp : ∀ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hB_U i j)
            ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr =
          ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ))
              (mulSym0 (lowerOrderMatrixSym Bdiff i j t) (schurMatrixSym lam j k t))
              (isUniform_mulSym0 (hB_U i j) (hMU j k))
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
        intro j
        rw [hU_bessel j t ht, map_sum, toDistr_sum_fin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hMc : sobolevMap (R + (k.1 : ℝ)) (Mcut j k t) (hMcutU j k t) =
            sobolevMap (R + (k.1 : ℝ)) (schurMatrixSym lam j k t) (hMU j k) := by
          dsimp only [Mcut]; simp only [ht, ↓reduceIte]
        rw [hMc]
        have hc := congrArg (fun L ↦ (L (sobolevMap (R + (k.1 : ℝ))
            (schurMatrixSym lam j k t) (hMU j k)
            ((hV' k t).toBessel (R + (k.1 : ℝ))))).toDistr)
          (inclusion_comp_sobolevMap
            (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                linarith : s + (j.1 : ℝ) ≤ R + (k.1 : ℝ) - 0)
            (lowerOrderMatrixSym Bdiff i j t) (hB_U i j))
        simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
        rw [← hc, toDistr_sobolevMap_comp_of_isSpatialConst (R + (k.1 : ℝ))
          (lowerOrderMatrixSym Bdiff i j t) (hB_U i j)
          (schurMatrixSym lam j k t) (hM_sc j k t ht),
          ← toDistr_sobolevMap_inclusion (R + (k.1 : ℝ)) (by norm_num : (0 : ℝ) + 0 ≤ 0) _
            ((hB_U i j).comp (hMU j k)) _]
        exact hVQ_eq_P j k _ _
      rw [Finset.sum_congr rfl fun j _ ↦ hj_exp j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hBT_eq : (∑ j : Fin m,
          mulSym0 (lowerOrderMatrixSym Bdiff i j t) (schurMatrixSym lam j k t)) =
          dMatrixSym lam Bdiff i k t := by
        rw [dMatrixSym_def, dLastRowSym_def]
        by_cases hi : i.1 + 1 < m
        · simp only [hi, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [lowerOrderMatrixSym_def, hi]
        · simp [lowerOrderMatrixSym_def, hi]
      have hdU := (continuousOnUniform_dMatrixSym
        (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
        hHyp.2.2.2.2.2.2.1 i k).isUniform ht
      rw [← toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
        (fun j ↦ isUniform_mulSym0 (hB_U i j) (hMU j k)) (hBT_eq.symm ▸ hdU)]
      exact toDistr_sobolevMap_congr_sym _ _ hdU hBT_eq _
    have hT_last_col : ∀ a b : Fin m, ¬ b.1 + 1 < m →
        schurMatrixSym lam a b t = if a = b then oneSym0 n else 0 := by
      intro a b hb
      by_cases hab : a = b
      · subst hab; simp [schurMatrixSym_diag]
      · have hlt : a.1 < b.1 := by
          have := a.isLt; have := b.isLt
          have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
          omega
        simp [hab, schurMatrixSym_of_lt lam hlt t]
    have hTE_eq : ∀ k : Fin m,
        ∑ j : Fin m, mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t) =
        (-I : ℂ) • schurMatrixDerivSym lam dlam i k t := by
      intro k
      apply symbol_scalar_ext
      intro x ξ
      have hinv := sum_schurMatrixSym_mul_schurInvSym (m := m) lam
      simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
        coefficient_mulSym0_one, eMatrixSym_def, Symbol.coefficient_smul, Pi.smul_apply,
        FunLike.coe_smul, smul_eq_mul, Finset.mul_sum]
      calc ∑ j : Fin m, ∑ r : Fin m, (((schurMatrixSym lam i j t).coefficient (x, ξ)) 1) *
            ((-I) * ((((schurInvSym lam j r t).coefficient (x, ξ)) 1) *
              (((schurMatrixDerivSym lam dlam r k t).coefficient (x, ξ)) 1)))
          = (-I) * ∑ j : Fin m, ∑ r : Fin m,
              ((((schurMatrixSym lam i j t).coefficient (x, ξ)) 1) *
                (((schurInvSym lam j r t).coefficient (x, ξ)) 1)) *
              (((schurMatrixDerivSym lam dlam r k t).coefficient (x, ξ)) 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
        _ = (-I) * ∑ r : Fin m,
              (∑ j : Fin m, (((schurMatrixSym lam i j t).coefficient (x, ξ)) 1) *
                (((schurInvSym lam j r t).coefficient (x, ξ)) 1)) *
              (((schurMatrixDerivSym lam dlam r k t).coefficient (x, ξ)) 1) := by
            rw [Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
        _ = (-I) * (((schurMatrixDerivSym lam dlam i k t).coefficient (x, ξ)) 1) := by
            congr 1
            have hdelta : ∀ r : Fin m,
                (∑ j : Fin m, (((schurMatrixSym lam i j t).coefficient (x, ξ)) 1) *
                  (((schurInvSym lam j r t).coefficient (x, ξ)) 1)) =
                if i = r then 1 else 0 := fun r ↦ by
              have hs := congrArg (fun S ↦ (S.coefficient (x, ξ)) 1) (hinv i r t)
              simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
                coefficient_mulSym0_one] at hs
              rw [hs]; split_ifs <;> simp
            simp_rw [hdelta, ite_mul, one_mul, zero_mul]
            simp
    have hTP_eq : ∀ k : Fin m,
        (∑ j : Fin m, Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          ((schurMatrixSym lam i j t).comp (upperTriPrincipalSym lam j k t))) =
        (∑ j : Fin m, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
          ((companionMatrixSym Aprin i j t).comp (schurMatrixSym lam j k t))) :=
      fun k ↦ ((prop_schur_decomposition hHyp ht).2.2.1 i k).symm
    dsimp only [dtU]
    rw [toDistr_sum_fin, Finset.smul_sum]
    have hj_term : ∀ j : Fin m,
        (-I : ℂ) • ((incLo0 i j (sobolevMap (R + (j.1 : ℝ)) (dMcut i j t) (hdMcutU i j t)
            ((hV' j t).toBessel (R + (j.1 : ℝ))))) +
          incLo i j (sobolevMap (R + (j.1 : ℝ) - 1) (Mcut i j t) (hMcutU i j t)
            (dtVR j t))).toDistr =
        (sobolevMap (Q + (j.1 : ℝ)) ((-I : ℂ) • schurMatrixDerivSym lam dlam i j t)
          (hdMU i j |>.smul _) ((hV' j t).toBessel (Q + (j.1 : ℝ)))).toDistr +
        (∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ))
            (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
              ((schurMatrixSym lam i j t).comp (upperTriPrincipalSym lam j k t)))
            (((hMU i j).comp (hPU j k)).inclusion _)
            ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) -
        (∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ))
            (mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t))
            (isUniform_mulSym0 (hMU i j) (hEU j k))
            ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) +
        (if ¬ j.1 + 1 < m ∧ i = j then
          (∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) (dMatrixSym lam Bdiff i k t)
              ((continuousOnUniform_dMatrixSym
                (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                hHyp.2.2.2.2.2.2.1 i k).isUniform ht)
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) +
          ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr
        else 0) := by
      intro j
      rw [BesselPotentialSpace.toDistr_add, smul_add]
      simp only [incLo0, incLo, BesselPotentialSpace.toDistr_inclusion]
      have hdM_eq : (-I : ℂ) • (sobolevMap (R + (j.1 : ℝ)) (dMcut i j t) (hdMcutU i j t)
          ((hV' j t).toBessel (R + (j.1 : ℝ)))).toDistr =
          (sobolevMap (Q + (j.1 : ℝ)) ((-I : ℂ) • schurMatrixDerivSym lam dlam i j t)
            (hdMU i j |>.smul _) ((hV' j t).toBessel (Q + (j.1 : ℝ)))).toDistr := by
        rw [toDistr_sobolevMap_congr_sym _ (hdMcutU i j t) (hdMU i j) (hdMcut_eq i j ht),
          ← BesselPotentialSpace.toDistr_smul, ← smul_apply,
          ← sobolevMap_smul (R + (j.1 : ℝ)) (-I) (hdMU i j)]
        exact hVQ_eq_P j j _ _
      rw [hdM_eq]
      have hM_smul : (-I : ℂ) • (sobolevMap (R + (j.1 : ℝ) - 1) (Mcut i j t) (hMcutU i j t)
          (dtVR j t)).toDistr =
          (sobolevMap (R + (j.1 : ℝ) - 1) (schurMatrixSym lam i j t) (hMU i j)
            ((-I : ℂ) • dtVR j t)).toDistr := by
        rw [toDistr_sobolevMap_congr_sym _ (hMcutU i j t) (hMU i j) (hMcut_eq i j ht),
          map_smul, BesselPotentialSpace.toDistr_smul]
      rw [hM_smul]
      by_cases hj : j.1 + 1 < m
      · simp only [hj, not_true_eq_false, false_and, ↓reduceIte, add_zero]
        let rhsJ : H^{R + (j.1 : ℝ) - 1}(CoordinateSpace n, ℂ) :=
          (∑ k : Fin m, BesselPotentialSpace.inclusion
            (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 1)
            (sobolevMap (Q + (k.1 : ℝ)) (upperTriPrincipalSym lam j k t) (hPU j k)
              ((hV' k t).toBessel (Q + (k.1 : ℝ))))) -
          (∑ k : Fin m, BesselPotentialSpace.inclusion
            (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 0)
            (sobolevMap (Q + (k.1 : ℝ)) (eMatrixSym lam dlam j k t) (hEU j k)
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))))
        have hrhs_eq : (-I : ℂ) • dtVR j t = rhsJ := by
          apply BesselPotentialSpace.ext
          rw [BesselPotentialSpace.toDistr_smul, hpdeR t ht hPU hLU j]
          dsimp only [rhsJ]
          simp only [BesselPotentialSpace.toDistr_sub, toDistr_sum_fin,
            BesselPotentialSpace.toDistr_inclusion, MemSmoothSobolev.toDistr_toBessel,
            companionForceSmooth_def, hj, ↓reduceIte, add_zero]
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ hVQ_eq_P j k _ _
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hL_eq : transformedLowerSym lam dlam Bdiff j k t = -eMatrixSym lam dlam j k t := by
              simp [transformedLowerSym_def, dMatrixSym_def, hj]
            rw [toDistr_sobolevMap_congr_sym _ (hLU j k) (isUniform_neg_sym (hEU j k)) hL_eq,
              sobolevMap_neg _ (hEU j k) (isUniform_neg_sym (hEU j k)),
              neg_apply, BesselPotentialSpace.toDistr_neg,
              hVQ_eq_P j k _ _]
        rw [hrhs_eq]
        dsimp only [rhsJ]
        simp only [map_sub, map_sum, BesselPotentialSpace.toDistr_sub, toDistr_sum_fin]
        have hP_part : ∀ k : Fin m,
            (sobolevMap (R + (j.1 : ℝ) - 1) (schurMatrixSym lam i j t) (hMU i j)
              (BesselPotentialSpace.inclusion
                (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                    linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 1)
                (sobolevMap (Q + (k.1 : ℝ)) (upperTriPrincipalSym lam j k t) (hPU j k)
                  ((hV' k t).toBessel (Q + (k.1 : ℝ)))))).toDistr =
            (sobolevMap (Q + (k.1 : ℝ))
              (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
                ((schurMatrixSym lam i j t).comp (upperTriPrincipalSym lam j k t)))
              (((hMU i j).comp (hPU j k)).inclusion _)
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := fun k ↦ by
          have hc := congrArg (fun L ↦ (L (sobolevMap (Q + (k.1 : ℝ))
              (upperTriPrincipalSym lam j k t) (hPU j k)
              ((hV' k t).toBessel (Q + (k.1 : ℝ))))).toDistr)
            (inclusion_comp_sobolevMap
              (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                  linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 1)
              (schurMatrixSym lam i j t) (hMU i j))
          simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
          rw [← hc, toDistr_sobolevMap_comp_of_isSpatialConst (Q + (k.1 : ℝ))
            (schurMatrixSym lam i j t) (hMU i j)
            (upperTriPrincipalSym lam j k t) (hP_sc j k t ht)]
          exact (toDistr_sobolevMap_inclusion (Q + (k.1 : ℝ)) (by norm_num : (0 : ℝ) + 1 ≤ 1) _
            ((hMU i j).comp (hPU j k)) _).symm
        have hE_part : ∀ k : Fin m,
            (sobolevMap (R + (j.1 : ℝ) - 1) (schurMatrixSym lam i j t) (hMU i j)
              (BesselPotentialSpace.inclusion
                (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                    linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 0)
                (sobolevMap (Q + (k.1 : ℝ)) (eMatrixSym lam dlam j k t) (hEU j k)
                  ((hV' k t).toBessel (Q + (k.1 : ℝ)))))).toDistr =
            (sobolevMap (Q + (k.1 : ℝ))
              (mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t))
              (isUniform_mulSym0 (hMU i j) (hEU j k))
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := fun k ↦ by
          have hc := congrArg (fun L ↦ (L (sobolevMap (Q + (k.1 : ℝ))
              (eMatrixSym lam dlam j k t) (hEU j k)
              ((hV' k t).toBessel (Q + (k.1 : ℝ))))).toDistr)
            (inclusion_comp_sobolevMap
              (by have := Nat.cast_lt (α := ℝ).mpr j.isLt; have := Nat.cast_nonneg (α := ℝ) k.1
                  linarith : R + (j.1 : ℝ) - 1 ≤ Q + (k.1 : ℝ) - 0)
              (schurMatrixSym lam i j t) (hMU i j))
          simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
          rw [← hc, toDistr_sobolevMap_comp_of_isSpatialConst (Q + (k.1 : ℝ))
            (schurMatrixSym lam i j t) (hMU i j)
            (eMatrixSym lam dlam j k t) (hE_sc j k t ht)]
          exact (toDistr_sobolevMap_inclusion (Q + (k.1 : ℝ)) (by norm_num : (0 : ℝ) + 0 ≤ 0) _
            ((hMU i j).comp (hEU j k)) _).symm
        rw [Finset.sum_congr rfl fun k _ ↦ hP_part k, Finset.sum_congr rfl fun k _ ↦ hE_part k]
        abel
      · have hTij := hT_last_col i j hj
        by_cases hij : i = j
        · subst hij
          simp only [hj, not_false_eq_true, true_and, ↓reduceIte]
          rw [toDistr_sobolevMap_congr_sym _ (hMU i i) isUniform_oneSym0
              (schurMatrixSym_diag lam i t),
            toDistr_sobolevMap_oneSym0, BesselPotentialSpace.toDistr_smul,
            hpdeR t ht hPU hLU i]
          have h1P : ∀ k : Fin m,
              (sobolevMap (Q + (k.1 : ℝ))
                (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
                  ((schurMatrixSym lam i i t).comp (upperTriPrincipalSym lam i k t)))
                (((hMU i i).comp (hPU i k)).inclusion _)
                ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr =
              (sobolevMap (R + (k.1 : ℝ)) (upperTriPrincipalSym lam i k t) (hPU i k)
                ((hV' k t).toBessel (R + (k.1 : ℝ)))).toDistr := fun k ↦ by
            have hsym : Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
                ((schurMatrixSym lam i i t).comp (upperTriPrincipalSym lam i k t)) =
                upperTriPrincipalSym lam i k t := by
              rw [schurMatrixSym_diag]
              apply symbol_scalar_ext; intro x ξ; simp [Symbol.coefficient_inclusion]
            rw [toDistr_sobolevMap_congr_sym _ _ (hPU i k) hsym _]
            exact (hVQ_eq_P i k _ _).symm
          have h1E : ∀ k : Fin m,
              (sobolevMap (Q + (k.1 : ℝ))
                (mulSym0 (schurMatrixSym lam i i t) (eMatrixSym lam dlam i k t))
                (isUniform_mulSym0 (hMU i i) (hEU i k))
                ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr =
              (sobolevMap (Q + (k.1 : ℝ)) (eMatrixSym lam dlam i k t) (hEU i k)
                ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := fun k ↦ by
            have hsym : mulSym0 (schurMatrixSym lam i i t) (eMatrixSym lam dlam i k t) =
                eMatrixSym lam dlam i k t := by
              rw [schurMatrixSym_diag]; apply symbol_scalar_ext; intro x ξ; simp
            exact toDistr_sobolevMap_congr_sym _ _ _ hsym _
          have hL_split : ∀ k : Fin m,
              (sobolevMap (R + (k.1 : ℝ)) (transformedLowerSym lam dlam Bdiff i k t) (hLU i k)
                ((hV' k t).toBessel (R + (k.1 : ℝ)))).toDistr =
              (sobolevMap (Q + (k.1 : ℝ)) (dMatrixSym lam Bdiff i k t)
                ((continuousOnUniform_dMatrixSym
                  (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                  hHyp.2.2.2.2.2.2.1 i k).isUniform ht)
                ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr -
              (sobolevMap (Q + (k.1 : ℝ)) (eMatrixSym lam dlam i k t) (hEU i k)
                ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := fun k ↦ by
            have hdU := (continuousOnUniform_dMatrixSym
              (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
              hHyp.2.2.2.2.2.2.1 i k).isUniform ht
            rw [hVQ_eq_P i k _ _, toDistr_sobolevMap_congr_sym _ (hLU i k)
              (isUniform_sub_sym hdU (hEU i k)) (transformedLowerSym_def lam dlam Bdiff i k t),
              sobolevMap_sub (Q + (k.1 : ℝ)) hdU (hEU i k) (isUniform_sub_sym hdU (hEU i k)),
              sub_apply, BesselPotentialSpace.toDistr_sub]
          rw [Finset.sum_congr rfl fun k _ ↦ h1P k, Finset.sum_congr rfl fun k _ ↦ h1E k,
            Finset.sum_congr rfl fun k _ ↦ hL_split k, Finset.sum_sub_distrib,
            MemSmoothSobolev.toDistr_toBessel, MemSmoothSobolev.toDistr_toBessel]
          abel
        · simp only [hj, hij, and_false, ↓reduceIte, add_zero]
          have hT0_ij : schurMatrixSym lam i j t = 0 := by simp [hTij, hij]
          rw [toDistr_sobolevMap_congr_sym _ (hMU i j) Symbol.isUniform_zero hT0_ij,
            sobolevMap_zero]
          have h0P : ∑ k : Fin m,
              (sobolevMap (Q + (k.1 : ℝ))
                (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
                  ((schurMatrixSym lam i j t).comp (upperTriPrincipalSym lam j k t)))
                (((hMU i j).comp (hPU j k)).inclusion _)
                ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hsym : Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
                ((schurMatrixSym lam i j t).comp (upperTriPrincipalSym lam j k t)) = 0 := by
              rw [hT0_ij]; ext1; ext p; simp
            rw [toDistr_sobolevMap_congr_sym _ _ Symbol.isUniform_zero hsym, sobolevMap_zero]; simp
          have h0E : ∑ k : Fin m,
              (sobolevMap (Q + (k.1 : ℝ))
                (mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t))
                (isUniform_mulSym0 (hMU i j) (hEU j k))
                ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hsym : mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t) = 0 := by
              rw [hT0_ij, zero_mulSym0]
            rw [toDistr_sobolevMap_congr_sym _ _ Symbol.isUniform_zero hsym, sobolevMap_zero]; simp
          rw [h0P, h0E]
          simp
    rw [Finset.sum_congr rfl fun j _ ↦ hj_term j]
    simp only [sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hP_sum : ∑ j : Fin m, ∑ k : Fin m,
        (sobolevMap (Q + (k.1 : ℝ))
          (Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
            ((schurMatrixSym lam i j t).comp (upperTriPrincipalSym lam j k t)))
          (((hMU i j).comp (hPU j k)).inclusion _)
          ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr =
        ∑ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hA_U i j)
            ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr := by
      rw [hRHS_A, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hU_sum : (∑ j : Fin m, Symbol.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          ((schurMatrixSym lam i j t).comp (upperTriPrincipalSym lam j k t))).IsUniform := by
        rw [hTP_eq k]
        have hs_u : ∀ S : Finset (Fin m),
            (∑ j ∈ S, Symbol.inclusion (by norm_num : (1 : ℝ) + 0 ≤ 1)
              ((companionMatrixSym Aprin i j t).comp (schurMatrixSym lam j k t))).IsUniform := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using Symbol.isUniform_zero
          | insert a S ha ih =>
            rw [Finset.sum_insert ha]
            exact (((hA_U i a).comp (hMU a k)).inclusion _).add ih
        exact hs_u Finset.univ
      rw [← toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
        (fun j ↦ ((hMU i j).comp (hPU j k)).inclusion _) hU_sum]
      exact toDistr_sobolevMap_congr_sym _ hU_sum _ (hTP_eq k) _
    have hE_cancel : (∑ k : Fin m,
        (sobolevMap (Q + (k.1 : ℝ)) ((-I : ℂ) • schurMatrixDerivSym lam dlam i k t)
          (hdMU i k |>.smul _) ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) +
        (∑ j : Fin m, -∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ))
            (mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t))
            (isUniform_mulSym0 (hMU i j) (hEU j k))
            ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) = 0 := by
      rw [Finset.sum_neg_distrib]
      have hTE_sum : ∑ j : Fin m, ∑ k : Fin m,
          (sobolevMap (Q + (k.1 : ℝ))
            (mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t))
            (isUniform_mulSym0 (hMU i j) (hEU j k))
            ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr =
          ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) ((-I : ℂ) • schurMatrixDerivSym lam dlam i k t)
              (hdMU i k |>.smul _) ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hU_te : (∑ j : Fin m,
            mulSym0 (schurMatrixSym lam i j t) (eMatrixSym lam dlam j k t)).IsUniform :=
          (hTE_eq k).symm ▸ (hdMU i k |>.smul _)
        rw [← toDistr_sobolevMap_sum (Q + (k.1 : ℝ)) _
          (fun j ↦ isUniform_mulSym0 (hMU i j) (hEU j k)) hU_te]
        exact toDistr_sobolevMap_congr_sym _ hU_te _ (hTE_eq k) _
      rw [hTE_sum, add_neg_cancel]
    have hDF_piece : (∑ j : Fin m,
        if ¬ j.1 + 1 < m ∧ i = j then
          (∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) (dMatrixSym lam Bdiff i k t)
              ((continuousOnUniform_dMatrixSym
                (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                hHyp.2.2.2.2.2.2.1 i k).isUniform ht)
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) +
          ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr
        else 0) =
        (∑ j : Fin m,
          (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hB_U i j)
            ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr) +
        ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr := by
      rw [hRHS_B]
      by_cases hi : i.1 + 1 < m
      · have h0_sum : (∑ j : Fin m,
            if ¬ j.1 + 1 < m ∧ i = j then
              (∑ k : Fin m,
                (sobolevMap (Q + (k.1 : ℝ)) (dMatrixSym lam Bdiff i k t)
                  ((continuousOnUniform_dMatrixSym
                    (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                    hHyp.2.2.2.2.2.2.1 i k).isUniform ht)
                  ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr) +
              ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hcond
          · rcases hcond with ⟨hj, rfl⟩; exact (hj hi).elim
          · rfl
        have h0_D : ∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ)) (dMatrixSym lam Bdiff i k t)
              ((continuousOnUniform_dMatrixSym
                (fun r ↦ (hHyp.2.2.2.2.2.2.2.2.1 r).continuousOnUniform)
                hHyp.2.2.2.2.2.2.1 i k).isUniform ht)
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [toDistr_sobolevMap_congr_sym _ _ Symbol.isUniform_zero
            (by simp [dMatrixSym_def, hi]), sobolevMap_zero]; simp
        have h0_F : ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel
            (s + (i.1 : ℝ))).toDistr = 0 := by
          simp [companionForceSmooth_def, hi]
        rw [h0_sum, h0_D, h0_F, add_zero]
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hne : i ≠ j := hji.symm
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hP_sum, hDF_piece]
    calc ((∑ x : Fin m, (sobolevMap (Q + (x.1 : ℝ)) ((-I : ℂ) • schurMatrixDerivSym lam dlam i x t)
              (hdMU i x |>.smul _) ((hV' x t).toBessel (Q + (x.1 : ℝ)))).toDistr) +
          (∑ j : Fin m, (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hA_U i j)
              ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr) +
          (∑ x : Fin m, -∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ))
              (mulSym0 (schurMatrixSym lam i x t) (eMatrixSym lam dlam x k t))
              (isUniform_mulSym0 (hMU i x) (hEU x k))
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr)) +
          ((∑ j : Fin m, (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hB_U i j)
              ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr) +
          ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr)
        = ((∑ x : Fin m, (sobolevMap (Q + (x.1 : ℝ)) ((-I : ℂ) • schurMatrixDerivSym lam dlam i x t)
              (hdMU i x |>.smul _) ((hV' x t).toBessel (Q + (x.1 : ℝ)))).toDistr) +
          (∑ x : Fin m, -∑ k : Fin m,
            (sobolevMap (Q + (k.1 : ℝ))
              (mulSym0 (schurMatrixSym lam i x t) (eMatrixSym lam dlam x k t))
              (isUniform_mulSym0 (hMU i x) (hEU x k))
              ((hV' k t).toBessel (Q + (k.1 : ℝ)))).toDistr)) +
          ((∑ j : Fin m, (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hA_U i j)
              ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr) +
          (∑ j : Fin m, (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hB_U i j)
              ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr) +
          ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr) := by
          abel
      _ = (∑ j : Fin m, (sobolevMap (s + (j.1 : ℝ)) (companionMatrixSym Aprin i j t) (hA_U i j)
            ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr) +
          (∑ j : Fin m, (sobolevMap (s + (j.1 : ℝ)) (lowerOrderMatrixSym Bdiff i j t) (hB_U i j)
            ((hU j t).toBessel (s + (j.1 : ℝ)))).toDistr) +
          ((memSmoothSobolev_companionForceSmooth f hf i t).toBessel (s + (i.1 : ℝ))).toDistr := by
          rw [hE_cancel, zero_add]

end SmoothGauge

end Papers.arxiv_2405_04927
