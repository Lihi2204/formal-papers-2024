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

public import Papers.arxiv_2405_04927.SmoothGauge

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Time Differentiation of `T⁻¹` and Smooth Sobolev Gauge Utilities

Formalizes time differentiation of the elementary symmetric symbols `elemSymmSym` and the inverse
Schur transformation `schurInvSym` (`T⁻¹`), proving the symbol-level differentiation identity
`∂_t(T⁻¹) · T + T⁻¹ · ∂_t(T) = 0`, together with shared smooth Sobolev (`H^∞`) symbol-calculus
utilities for the backward Schur gauge transformation.

## Main declarations

- `Papers.arxiv_2405_04927.elemSymmDerivSym`, `Papers.arxiv_2405_04927.schurInvDerivSym`
- `Papers.arxiv_2405_04927.hasTimeDerivWithinUniform_elemSymmSym`,
  `Papers.arxiv_2405_04927.hasTimeDerivWithinUniform_schurInvSym`
- `Papers.arxiv_2405_04927.sum_schurInvDerivSym_mul_schurMatrixSym_add`
- `Papers.arxiv_2405_04927.hasTimeDerivWithinUniform_cutIcc`
- `Papers.arxiv_2405_04927.memSmoothSobolev_cutApplySym0`
- `isUniform_neg_sym`, `isUniform_sub_sym`

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Proposition 2.1 (lines 423–582): `T⁻¹ T = I`, differentiated in `t`.
  - Section 3.1, eq. (11) (lines 715–769): `∂_t(T⁻¹)` and gauge algebra.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

section SchurTimeDeriv

variable {n m : ℕ}

/-- Uniformity is preserved under negation of a symbol. -/
theorem isUniform_neg_sym {ord : ℝ} {a : Symbol n ℂ ℂ ord} (ha : a.IsUniform) :
    (-a).IsUniform := by
  simpa using ha.smul (-1 : ℂ)

/-- Uniformity is preserved under subtraction of symbols. -/
theorem isUniform_sub_sym {ord : ℝ} {a b : Symbol n ℂ ℂ ord}
    (ha : a.IsUniform) (hb : b.IsUniform) : (a - b).IsUniform := by
  simpa [sub_eq_add_neg] using ha.add (isUniform_neg_sym hb)

/-- Differentiate `L : X →L[ℂ] Y` composed with `g : ℝ → X` within `S ⊆ ℝ` via `restrictScalars ℝ`.
-/
theorem clm_comp_hasDerivWithinAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L : X →L[ℂ] Y) {g : ℝ → X} {g' : X}
    {S : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' S t) :
    HasDerivWithinAt (fun τ ↦ L (g τ)) (L g') S t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hg

/-- Operator Leibniz rule for `(A τ) (v τ)` where `A : ℝ → (X →L[ℂ] Y)` and `v : ℝ → X` are
differentiable within `S ⊆ ℝ`. -/
theorem clm_apply_hasDerivWithinAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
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
theorem toDistr_sobolevMap_congr_sym (s : ℝ) {ord : ℝ} {a₁ a₂ : Symbol n ℂ ℂ ord}
    (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform) (h : a₁ = a₂)
    (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s a₁ ha₁ u).toDistr = (sobolevMap s a₂ ha₂ u).toDistr := by
  subst h; rw [sobolevMap_congr_proof s a₁ ha₁ ha₂]

/-- Action of `oneSym0 n` on `H^s` equals the identity in `𝓢'(ℝⁿ, ℂ)`. -/
theorem toDistr_sobolevMap_oneSym0 (s : ℝ) (u : H^{s}(CoordinateSpace n, ℂ)) :
    (sobolevMap s (oneSym0 n) isUniform_oneSym0 u).toDistr = u.toDistr := by
  rw [toDistr_sobolevMap_congr_sym s isUniform_oneSym0 (isUniform_japaneseBracket 0)
    japaneseBracket_zero.symm, ← japaneseBracketCLM_eq_sobolevMap, toDistr_japaneseBracketCLM_zero]

/-- Linearity of `BesselPotentialSpace.toDistr` over finite sums. -/
theorem toDistr_sum_fin {ι : Type*} (S : Finset ι) {r : ℝ}
    (f : ι → H^{r}(CoordinateSpace n, ℂ)) :
    (∑ i ∈ S, f i).toDistr = ∑ i ∈ S, (f i).toDistr := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, BesselPotentialSpace.toDistr_add, ih]

/-- Linearity of `sobolevMap` over finite symbol sums (in `𝓢'`). -/
theorem toDistr_sobolevMap_sum {ι : Type*} [Fintype ι] (s : ℝ) {ord : ℝ}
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

/-- Continuity on `S` of a finite sum `∑ j : Fin m, f j t`. -/
theorem contOn_finSum {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [ContinuousAdd X]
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

/-- Time-derivative linearity on finite sums `∑ j : Fin m, g j τ`. -/
theorem hasDerivWithinAt_finSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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

/-- Equal distributions of a `MemSmoothSobolev` element give equal `sobolevMap` evaluations across
Sobolev scales `R ≤ Q`. -/
theorem toDistr_sobolevMap_bessel_mono {R Q : ℝ} (hRQ : R ≤ Q) {ord : ℝ}
    (sym : Symbol n ℂ ℂ ord) (hsym : sym.IsUniform) {w : 𝓢'(CoordinateSpace n, ℂ)}
    (hw : MemSmoothSobolev w) :
    (sobolevMap R sym hsym (hw.toBessel R)).toDistr =
      (sobolevMap Q sym hsym (hw.toBessel Q)).toDistr := by
  have hc := congrArg (fun L ↦ (L (hw.toBessel Q)).toDistr) (inclusion_comp_sobolevMap hRQ sym hsym)
  simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    hw.inclusion_toBessel hRQ] using hc.symm

/-- Exact operator composition in `𝓢'` for `sobolevMap s₁ a (inclusion _ (sobolevMap R b uR))`
when `b` is spatially constant, lifting the input to scale `Q ≥ R`. -/
theorem toDistr_sobolevMap_comp_lift {s₁ R Q : ℝ} (hRQ : R ≤ Q) {ord₁ ord₂ : ℝ}
    (hle : s₁ ≤ R - ord₂) (a : Symbol n ℂ ℂ ord₁) (ha : a.IsUniform)
    (b : Symbol n ℂ ℂ ord₂) (hb : IsSpatialConst b)
    {w : 𝓢'(CoordinateSpace n, ℂ)} (hw : MemSmoothSobolev w) :
    (sobolevMap s₁ a ha
      (BesselPotentialSpace.inclusion hle (sobolevMap R b hb.isUniform (hw.toBessel R)))).toDistr =
    (sobolevMap Q (Symbol.inclusion le_rfl (a.comp b)) ((ha.comp hb.isUniform).inclusion le_rfl)
      (hw.toBessel Q)).toDistr := by
  have hc := congrArg (fun L ↦ (L (sobolevMap R b hb.isUniform (hw.toBessel R))).toDistr)
    (inclusion_comp_sobolevMap hle a ha)
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc
  rw [← hc, toDistr_sobolevMap_comp_of_isSpatialConst R a ha b hb,
    ← toDistr_sobolevMap_inclusion R le_rfl (a.comp b) (ha.comp hb.isUniform)]
  exact toDistr_sobolevMap_bessel_mono hRQ _ _ hw

/-- Membership of `t ↦ if t ∈ [0, T] then Op(M t) W(t) else 0` in `H^∞` and its Bessel formula at
order `s + i.1`. -/
theorem memSmoothSobolev_cutApplySym0 {T : ℝ} (M : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0)
    (hM_sc : ∀ a b : Fin m, ∀ t ∈ Icc 0 T, IsSpatialConst (M a b t))
    (W : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hW : ∀ k t, MemSmoothSobolev (W k t)) :
    (∀ k t, MemSmoothSobolev (cutApplySym0Vec T M hM_sc W hW k t)) ∧
      ∀ (hV : ∀ k t, MemSmoothSobolev (cutApplySym0Vec T M hM_sc W hW k t)) (s R : ℝ)
        (hSR : ∀ i j : Fin m, s + (i.1 : ℝ) ≤ R + (j.1 : ℝ) - 0)
        (Mcut : Fin m → Fin m → ℝ → Symbol n ℂ ℂ 0),
        (∀ i j : Fin m, ∀ t ∈ Icc 0 T, Mcut i j t = M i j t) →
        ∀ (hMcutU : ∀ i j : Fin m, ∀ t : ℝ, (Mcut i j t).IsUniform)
        (i : Fin m) (t : ℝ), t ∈ Icc 0 T →
        (hV i t).toBessel (s + (i.1 : ℝ)) =
          ∑ j : Fin m, BesselPotentialSpace.inclusion (hSR i j)
            (sobolevMap (R + (j.1 : ℝ)) (Mcut i j t) (hMcutU i j t)
              ((hW j t).toBessel (R + (j.1 : ℝ)))) := by
  let V := cutApplySym0Vec T M hM_sc W hW
  have hV : ∀ k t, MemSmoothSobolev (V k t) := fun k t ↦ by
    dsimp only [V]; rw [cutApplySym0Vec_apply]; split_ifs
    · exact memSmoothSobolev_applySym0Vec _ _ _ _ k
    · exact memSmoothSobolev_zero
  refine ⟨hV, fun hV' s R hSR Mcut hMcut_eq hMcutU i t ht ↦ ?_⟩
  apply BesselPotentialSpace.ext
  rw [(hV' i t).toDistr_toBessel, toDistr_sum_fin]
  rw [cutApplySym0Vec_apply]; simp only [ht, ↓reduceDIte, applySym0Vec_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [BesselPotentialSpace.toDistr_inclusion]
  have hMU : (M i j t).IsUniform := (hM_sc i j t ht).isUniform
  rw [toDistr_sobolevMap_congr_sym _ (hMcutU i j t) hMU (hMcut_eq i j t ht)]
  by_cases hr : 0 ≤ R + (j.1 : ℝ)
  · have hc := congrArg (fun L ↦ (L ((hW j t).toBessel (R + (j.1 : ℝ)))).toDistr)
      (inclusion_comp_sobolevMap hr (M i j t) hMU)
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      (hW j t).inclusion_toBessel hr] using hc.symm
  · have hr' : R + (j.1 : ℝ) ≤ 0 := le_of_not_ge hr
    have hc := congrArg (fun L ↦ (L ((hW j t).toBessel 0)).toDistr)
      (inclusion_comp_sobolevMap hr' (M i j t) hMU)
    simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      (hW j t).inclusion_toBessel hr'] using hc

/-- Extend a symbol family `M : ℝ → Symbol n ℂ ℂ ord` by zero outside `[0, T]`. -/
abbrev cutSymOnIcc {n : ℕ} {ord : ℝ} (T : ℝ) (M : ℝ → Symbol n ℂ ℂ ord) :
    ℝ → Symbol n ℂ ℂ ord := fun t ↦ if t ∈ Icc 0 T then M t else 0

/-- Extend a uniform differentiable family `M : ℝ → Symbol n ℂ ℂ 0` on `Icc 0 T` by zero outside
`Icc 0 T` while preserving `IsSpatialConst`, `ContinuousOnUniform`, and `HasTimeDerivWithinUniform`.
-/
theorem hasTimeDerivWithinUniform_cutIcc {T : ℝ}
    {M dM : ℝ → Symbol n ℂ ℂ 0} (hMdM : HasTimeDerivWithinUniform (Icc 0 T) M dM)
    (hM_sc : ∀ t ∈ Icc 0 T, IsSpatialConst (M t))
    (hdM_sc : ∀ t ∈ Icc 0 T, IsSpatialConst (dM t)) :
    (∀ t : ℝ, IsSpatialConst (cutSymOnIcc T M t)) ∧
    (∀ t : ℝ, IsSpatialConst (cutSymOnIcc T dM t)) ∧
    ContinuousOnUniform (Icc 0 T) (cutSymOnIcc T M) ∧
    ContinuousOnUniform (Icc 0 T) (cutSymOnIcc T dM) ∧
    HasTimeDerivWithinUniform (Icc 0 T) (cutSymOnIcc T M) (cutSymOnIcc T dM) := by
  let Mcut := cutSymOnIcc T M
  let dMcut := cutSymOnIcc T dM
  have hM_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → Mcut t = M t := fun {_} ht ↦ by
    dsimp only [Mcut, cutSymOnIcc]; simp only [ht, ↓reduceIte]
  have hdM_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → dMcut t = dM t := fun {_} ht ↦ by
    dsimp only [dMcut, cutSymOnIcc]; simp only [ht, ↓reduceIte]
  have hMsc : ∀ t : ℝ, IsSpatialConst (Mcut t) := fun t ↦ by
    dsimp only [Mcut, cutSymOnIcc]; split_ifs with ht
    exacts [hM_sc t ht, isSpatialConst_zero 0]
  have hdMsc : ∀ t : ℝ, IsSpatialConst (dMcut t) := fun t ↦ by
    dsimp only [dMcut, cutSymOnIcc]; split_ifs with ht
    exacts [hdM_sc t ht, isSpatialConst_zero 0]
  have hMc : ContinuousOnUniform (Icc 0 T) Mcut := by
    have hc := hMdM.continuousOnUniform
    rw [continuousOnUniform_iff] at hc ⊢
    refine ⟨fun t _ ↦ (hMsc t).isUniform, fun α β t₀ ht₀ ↦ ?_⟩
    have hmem : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t ∈ Icc 0 T := eventually_mem_nhdsWithin
    exact (hc.2 α β t₀ ht₀).congr' (hmem.mono fun t ht ↦ by
      dsimp only; rw [hM_eq ht, hM_eq ht₀])
  have hdMc : ContinuousOnUniform (Icc 0 T) dMcut := by
    have hc := hMdM.continuousOnUniform_deriv
    rw [continuousOnUniform_iff] at hc ⊢
    refine ⟨fun t _ ↦ (hdMsc t).isUniform, fun α β t₀ ht₀ ↦ ?_⟩
    have hmem : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t ∈ Icc 0 T := eventually_mem_nhdsWithin
    exact (hc.2 α β t₀ ht₀).congr' (hmem.mono fun t ht ↦ by
      dsimp only; rw [hdM_eq ht, hdM_eq ht₀])
  refine ⟨hMsc, hdMsc, hMc, hdMc, ?_⟩
  change HasTimeDerivWithinUniform (Icc 0 T) Mcut dMcut
  rw [hasTimeDerivWithinUniform_iff] at hMdM ⊢
  refine ⟨hMc, hdMc, fun t ht x ξ ↦ ?_, fun α β t₀ ht₀ ↦ ?_⟩
  · have hmem : ∀ᶠ τ in 𝓝[Icc 0 T] t, τ ∈ Icc 0 T := eventually_mem_nhdsWithin
    have hfeq : (fun τ ↦ (Mcut τ).coefficient (x, ξ)) =ᶠ[𝓝[Icc 0 T] t]
        fun τ ↦ (M τ).coefficient (x, ξ) :=
      hmem.mono fun τ hτ ↦ by dsimp only; rw [hM_eq hτ]
    have h1 := (hMdM.2.2.1 t ht x ξ).congr_of_eventuallyEq hfeq (by rw [hM_eq ht])
    rwa [← hdM_eq ht] at h1
  · have hmem : ∀ᶠ t in 𝓝[Icc 0 T \ {t₀}] t₀, t ∈ Icc 0 T \ {t₀} := eventually_mem_nhdsWithin
    exact (hMdM.2.2.2 α β t₀ ht₀).congr' (hmem.mono fun t ht ↦ by
      dsimp only; rw [hM_eq ht.1, hM_eq ht₀, hdM_eq ht₀])

/-! ### Exact time derivative of `elemSymmSym` and `schurInvSym` -/

/-- Exact time derivative `∂_t e_d(μ_0(t), ..., μ_{k - 1}(t))` obtained by differentiating the
recursion of `elemSymmSym`. -/
def elemSymmDerivSym (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) : ℕ → ℕ → ℝ → Symbol n ℂ ℂ 0
  | _, 0, _ => 0
  | 0, _ + 1, _ => 0
  | k + 1, d + 1, t =>
      elemSymmDerivSym mu dmu k (d + 1) t +
        (mulSym0 (dmu k t) (elemSymmSym mu k d t) +
          mulSym0 (mu k t) (elemSymmDerivSym mu dmu k d t))

@[simp]
theorem elemSymmDerivSym_zero_deg (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k : ℕ) (t : ℝ) :
    elemSymmDerivSym mu dmu k 0 t = 0 := by
  cases k <;> rw [elemSymmDerivSym]

@[simp]
theorem elemSymmDerivSym_zero_vars_succ (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) (d : ℕ) (t : ℝ) :
    elemSymmDerivSym mu dmu 0 (d + 1) t = 0 := by
  rw [elemSymmDerivSym]

@[simp]
theorem elemSymmDerivSym_succ_succ (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k d : ℕ) (t : ℝ) :
    elemSymmDerivSym mu dmu (k + 1) (d + 1) t =
      elemSymmDerivSym mu dmu k (d + 1) t +
        (mulSym0 (dmu k t) (elemSymmSym mu k d t) +
          mulSym0 (mu k t) (elemSymmDerivSym mu dmu k d t)) := by
  rw [elemSymmDerivSym]

/-- Spatial constancy is preserved by `elemSymmDerivSym`. -/
theorem isSpatialConst_elemSymmDerivSym {mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0} {t : ℝ}
    (hmu : ∀ r, IsSpatialConst (mu r t)) (hdmu : ∀ r, IsSpatialConst (dmu r t)) (k d : ℕ) :
    IsSpatialConst (elemSymmDerivSym mu dmu k d t) := by
  induction k generalizing d with
  | zero =>
    cases d <;> rw [elemSymmDerivSym] <;> exact isSpatialConst_zero 0
  | succ k ihk =>
    cases d with
    | zero => rw [elemSymmDerivSym]; exact isSpatialConst_zero 0
    | succ d =>
      rw [elemSymmDerivSym]
      exact (ihk (d + 1)).add
        ((isSpatialConst_mulSym0 (hdmu k) (isSpatialConst_elemSymmSym hmu k d)).add
          (isSpatialConst_mulSym0 (hmu k) (ihk d)))

/-- Uniform time differentiability of `elemSymmSym` with derivative `elemSymmDerivSym`. -/
theorem hasTimeDerivWithinUniform_elemSymmSym {S : Set ℝ} {mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0}
    (hmu : ∀ r, HasTimeDerivWithinUniform S (mu r) (dmu r)) (k d : ℕ) :
    HasTimeDerivWithinUniform S (elemSymmSym mu k d) (elemSymmDerivSym mu dmu k d) := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero =>
      simpa only [show elemSymmSym mu 0 0 = fun _ ↦ oneSym0 n from
        funext fun t ↦ elemSymmSym_zero_deg mu 0 t,
        show elemSymmDerivSym mu dmu 0 0 = fun _ ↦ 0 from
        funext fun t ↦ elemSymmDerivSym_zero_deg mu dmu 0 t] using
        hasTimeDerivWithinUniform_const S isUniform_oneSym0
    | succ d =>
      simpa only [show elemSymmSym mu 0 (d + 1) = fun _ ↦ 0 from
        funext fun t ↦ elemSymmSym_zero_vars_succ mu d t,
        show elemSymmDerivSym mu dmu 0 (d + 1) = fun _ ↦ 0 from
        funext fun t ↦ elemSymmDerivSym_zero_vars_succ mu dmu d t] using
        hasTimeDerivWithinUniform_const S Symbol.isUniform_zero
  | succ k ihk =>
    cases d with
    | zero =>
      simpa only [show elemSymmSym mu (k + 1) 0 = fun _ ↦ oneSym0 n from
        funext fun t ↦ elemSymmSym_zero_deg mu (k + 1) t,
        show elemSymmDerivSym mu dmu (k + 1) 0 = fun _ ↦ 0 from
        funext fun t ↦ elemSymmDerivSym_zero_deg mu dmu (k + 1) t] using
        hasTimeDerivWithinUniform_const S isUniform_oneSym0
    | succ d =>
      have h1 : elemSymmSym mu (k + 1) (d + 1) = fun t ↦
          elemSymmSym mu k (d + 1) t + mulSym0 (mu k t) (elemSymmSym mu k d t) :=
        funext fun t ↦ elemSymmSym_succ_succ mu k d t
      have h2 : elemSymmDerivSym mu dmu (k + 1) (d + 1) = fun t ↦
          elemSymmDerivSym mu dmu k (d + 1) t +
            (mulSym0 (dmu k t) (elemSymmSym mu k d t) +
              mulSym0 (mu k t) (elemSymmDerivSym mu dmu k d t)) :=
        funext fun t ↦ elemSymmDerivSym_succ_succ mu dmu k d t
      rw [h1, h2]
      exact (ihk (d + 1)).add (hasTimeDerivWithinUniform_mulSym0 (hmu k) (ihk d))

/-- Time derivative `∂_t (T⁻¹)_{i, j}(t, ξ) ∈ S^0` of the inverse Schur matrix entries. -/
def schurInvDerivSym (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    Symbol n ℂ ℂ 0 :=
  if j.1 ≤ i.1 then
    ((-1 : ℂ) ^ (i.1 - j.1)) •
      elemSymmDerivSym (normRootSym lam) (normRootDerivSym dlam) i.1 (i.1 - j.1) t
  else 0

theorem schurInvDerivSym_def (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (i j : Fin m) (t : ℝ) :
    schurInvDerivSym lam dlam i j t =
      if j.1 ≤ i.1 then
        ((-1 : ℂ) ^ (i.1 - j.1)) •
          elemSymmDerivSym (normRootSym lam) (normRootDerivSym dlam) i.1 (i.1 - j.1) t
      else 0 := by
  rfl

/-- Spatial constancy is preserved by `schurInvDerivSym`. -/
theorem isSpatialConst_schurInvDerivSym {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1} {t : ℝ}
    (hlam : ∀ r, IsSpatialConst (lam r t)) (hdlam : ∀ r, IsSpatialConst (dlam r t))
    (i j : Fin m) : IsSpatialConst (schurInvDerivSym lam dlam i j t) := by
  rw [schurInvDerivSym_def]; split_ifs
  exacts [(isSpatialConst_elemSymmDerivSym (fun r ↦ isSpatialConst_normRootSym (hlam r))
    (fun r ↦ isSpatialConst_normRootDerivSym (hdlam r)) _ _).smul _, isSpatialConst_zero 0]

private theorem hasTimeDerivWithinUniform_const_smul {S : Set ℝ} (c : ℂ)
    {a da : ℝ → Symbol n ℂ ℂ 0} (ha : HasTimeDerivWithinUniform S a da) :
    HasTimeDerivWithinUniform S (fun t ↦ c • a t) (fun t ↦ c • da t) := by
  have hc : HasTimeDerivWithinUniform S (fun _ ↦ c • oneSym0 n) (fun _ ↦ (0 : Symbol n ℂ ℂ 0)) :=
    hasTimeDerivWithinUniform_const S (isUniform_oneSym0.smul c)
  have hmul := hasTimeDerivWithinUniform_mulSym0 hc ha
  have h1 : (fun t ↦ mulSym0 (c • oneSym0 n) (a t)) = fun t ↦ c • a t := funext fun t ↦ by
    apply symbol_scalar_ext; intro x ξ
    simp [coefficient_mulSym0_one]
  have h2 : (fun t ↦ mulSym0 (0 : Symbol n ℂ ℂ 0) (a t) + mulSym0 (c • oneSym0 n) (da t)) =
      fun t ↦ c • da t := funext fun t ↦ by
    apply symbol_scalar_ext; intro x ξ
    simp [coefficient_mulSym0_one]
  rwa [h1, h2] at hmul

/-- Uniform time differentiability of `schurInvSym` with derivative `schurInvDerivSym`. -/
theorem hasTimeDerivWithinUniform_schurInvSym {S : Set ℝ}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hlam : ∀ r, HasTimeDerivWithinUniform S (lam r) (dlam r)) (i j : Fin m) :
    HasTimeDerivWithinUniform S (schurInvSym lam i j) (schurInvDerivSym lam dlam i j) := by
  have hfn1 : schurInvSym lam i j = fun t ↦
      if j.1 ≤ i.1 then ((-1 : ℂ) ^ (i.1 - j.1)) •
        elemSymmSym (normRootSym lam) i.1 (i.1 - j.1) t
      else 0 := funext fun t ↦ schurInvSym_def lam i j t
  have hfn2 : schurInvDerivSym lam dlam i j = fun t ↦
      if j.1 ≤ i.1 then ((-1 : ℂ) ^ (i.1 - j.1)) •
        elemSymmDerivSym (normRootSym lam) (normRootDerivSym dlam) i.1 (i.1 - j.1) t
      else 0 := funext fun t ↦ schurInvDerivSym_def lam dlam i j t
  rw [hfn1, hfn2]
  split_ifs
  · exact hasTimeDerivWithinUniform_const_smul _
      (hasTimeDerivWithinUniform_elemSymmSym
        (fun r ↦ hasTimeDerivWithinUniform_normRootSym (hlam r)) i.1 (i.1 - j.1))
  · exact hasTimeDerivWithinUniform_const S Symbol.isUniform_zero

/-- Exact symbol-level differentiation of `T⁻¹ T = I`:
`(∂_t T⁻¹) T + T⁻¹ (∂_t T) = 0` at every `t ∈ [0, T]`. -/
theorem sum_schurInvDerivSym_mul_schurMatrixSym_add {T : ℝ} (hT : 0 < T)
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hlam : ∀ r, HasTimeDerivWithinUniform (Icc 0 T) (lam r) (dlam r))
    (i k : Fin m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j : Fin m, mulSym0 (schurInvDerivSym lam dlam i j t) (schurMatrixSym lam j k t) +
      ∑ j : Fin m, mulSym0 (schurInvSym lam i j t) (schurMatrixDerivSym lam dlam j k t) = 0 := by
  apply symbol_scalar_ext
  intro x ξ
  let ev1 : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  have hprod_deriv : HasDerivWithinAt
      (fun τ ↦ ∑ j : Fin m,
        (((schurInvSym lam i j τ).coefficient (x, ξ)) 1) *
          (((schurMatrixSym lam j k τ).coefficient (x, ξ)) 1))
      (∑ j : Fin m,
        ((((schurInvDerivSym lam dlam i j t).coefficient (x, ξ)) 1) *
            (((schurMatrixSym lam j k t).coefficient (x, ξ)) 1) +
          (((schurInvSym lam i j t).coefficient (x, ξ)) 1) *
            (((schurMatrixDerivSym lam dlam j k t).coefficient (x, ξ)) 1)))
      (Icc 0 T) t := by
    refine hasDerivWithinAt_finSum
      (fun j τ ↦ (((schurInvSym lam i j τ).coefficient (x, ξ)) 1) *
        (((schurMatrixSym lam j k τ).coefficient (x, ξ)) 1))
      (fun j ↦ ((((schurInvDerivSym lam dlam i j t).coefficient (x, ξ)) 1) *
          (((schurMatrixSym lam j k t).coefficient (x, ξ)) 1) +
        (((schurInvSym lam i j t).coefficient (x, ξ)) 1) *
          (((schurMatrixDerivSym lam dlam j k t).coefficient (x, ξ)) 1)))
      fun j ↦ ?_
    have hd1 : HasDerivWithinAt (fun τ ↦ ((schurInvSym lam i j τ).coefficient (x, ξ)) 1)
        (((schurInvDerivSym lam dlam i j t).coefficient (x, ξ)) 1) (Icc 0 T) t :=
      clm_comp_hasDerivWithinAt ev1
        (((hasTimeDerivWithinUniform_iff _ _ _).mp
          (hasTimeDerivWithinUniform_schurInvSym (m := m) hlam i j)).2.2.1 t ht x ξ)
    have hd2 : HasDerivWithinAt (fun τ ↦ ((schurMatrixSym lam j k τ).coefficient (x, ξ)) 1)
        (((schurMatrixDerivSym lam dlam j k t).coefficient (x, ξ)) 1) (Icc 0 T) t :=
      clm_comp_hasDerivWithinAt ev1
        (((hasTimeDerivWithinUniform_iff _ _ _).mp
          (hasTimeDerivWithinUniform_schurMatrixSym (m := m) hlam j k)).2.2.1 t ht x ξ)
    exact hd1.mul hd2
  have hconst : (fun τ ↦ ∑ j : Fin m,
      (((schurInvSym lam i j τ).coefficient (x, ξ)) 1) *
        (((schurMatrixSym lam j k τ).coefficient (x, ξ)) 1)) =
      fun _ ↦ if i = k then (1 : ℂ) else 0 := funext fun τ ↦ by
    have hs := congrArg (fun S ↦ (S.coefficient (x, ξ)) 1)
      (sum_schurInvSym_mul_schurMatrixSym lam i k τ)
    simp only [Symbol.coefficient_sum, Finset.sum_apply, FunLike.coe_sum,
      coefficient_mulSym0_one] at hs
    rw [hs]; split_ifs <;> simp
  rw [hconst] at hprod_deriv
  have hzero_deriv : HasDerivWithinAt (fun _ : ℝ ↦ if i = k then (1 : ℂ) else 0) 0 (Icc 0 T) t :=
    hasDerivWithinAt_const t (Icc 0 T) _
  have hval := UniqueDiffWithinAt.eq_deriv (Icc 0 T) ((uniqueDiffOn_Icc hT) t ht)
    hprod_deriv hzero_deriv
  simp only [Finset.sum_add_distrib] at hval
  simpa only [Symbol.coefficient_add, Symbol.coefficient_sum, Pi.add_apply, Finset.sum_apply,
    FunLike.coe_sum, add_apply, coefficient_mulSym0_one, Symbol.coefficient_zero, Pi.zero_apply,
    zero_apply] using hval

end SchurTimeDeriv

end Papers.arxiv_2405_04927
