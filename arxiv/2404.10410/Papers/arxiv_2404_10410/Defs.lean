module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, "On the Stability of
   Generalized Hyperbolic Operators", arXiv:2404.10410, https://arxiv.org/abs/2404.10410.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Topology.Homeomorph.Conjugacy
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.Equiv

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Preliminaries and Definitions for Generalized Hyperbolic Operator Stability

This module formalizes the foundational definitions and basic API from Section 2 of Nilson C.
Bernardes Jr., *"On the Stability of Generalized Hyperbolic
Operators"* (`arXiv:2404.10410`): supremum norms and boundedness of maps between normed spaces,
complex spectra over `ℝ` or `ℂ` (`[RCLike 𝕜]`), hyperbolic and generalized hyperbolic
invertible operators on Banach spaces, structural stability, time-dependent stability,
compositions of perturbed operators.

## Main declarations

* `Papers.arxiv_2404_10410.IsBoundedMap`, `Papers.arxiv_2404_10410.supNorm`: boundedness and
  supremum norm `‖F‖_∞ = ⨆ x, ‖F x‖` for maps between normed spaces, with `_def`, `_iff`, and
  boundedness/order API.
* `Papers.arxiv_2404_10410.complexSpectrum`: canonical complex spectrum `σ(T) ⊆ ℂ` of a
  continuous linear operator `T : X →L[𝕜] X` over `[RCLike 𝕜]`, unifying complexification when
  `𝕜 = ℝ` and scalar transport when `𝕜 = ℂ`.
* `Papers.arxiv_2404_10410.IsHyperbolic`, `Papers.arxiv_2404_10410.IsGeneralizedHyperbolic`:
  hyperbolicity (`σ(T) ∩ 𝕊¹ = ∅`) and generalized hyperbolicity (`X = M ⊕ N` with `T(M) ⊆ M`,
  `σ(T|_M) ⊆ 𝔻`, `T⁻¹(N) ⊆ N`, `σ(T⁻¹|_N) ⊆ 𝔻`) for invertible operators `T : X ≃L[𝕜] X`.
* `Papers.arxiv_2404_10410.IsStructurallyStable`,
  `Papers.arxiv_2404_10410.IsTimeDependentStable`: structural stability and Franks-type
  time-dependent stability under small bounded Lipschitz perturbations (`Manuscript.tex:277-294`).
* `Papers.arxiv_2404_10410.IsUniformConjugacy`, `Papers.arxiv_2404_10410.IsUniformlyConjugate`,
  `Papers.arxiv_2404_10410.IsUniformTimeDependentStable`: uniform-homeomorphism (`UniformEquiv`)
  counterparts (`Manuscript.tex:910-923`).
* `Papers.arxiv_2404_10410.compPerturbed`, `Papers.arxiv_2404_10410.compPerturbedRev`:
  finite compositions `(T + L₀) ∘ ⋯ ∘ (T + L_{p-1})` and reverse-indexed `S_{p-1} ∘ ⋯ ∘ S₀`.

## Source correspondence

* `Manuscript.tex` (`\label{Section2}`, lines 221–294):
  - Lines 234–238: `IsBoundedMap`, `supNorm`, and `Metric.IsLipschitz` / `Metric.lipschitzSeminorm`.
  - Lines 244–245: `complexSpectrum`, `IsHyperbolic`.
  - Lines 255–265: `IsGeneralizedHyperbolic`.
  - Lines 277–283: `IsStructurallyStable`.
  - Lines 287–294: `IsTimeDependentStable`.
  - Lines 313, 368–374: `compPerturbed`, `compPerturbedRev`.
  - Lines 910–923: `IsUniformConjugacy`, `IsUniformlyConjugate`, `IsUniformTimeDependentStable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2404_10410

/-! ### Bounded maps and supremum norms -/

section SupNorm

variable {X Y : Type*} [SeminormedAddCommGroup Y]

/-- A map `F : X → Y` is *bounded* if `Set.range (fun x ↦ ‖F x‖)` is bounded above in `ℝ`. -/
@[expose] def IsBoundedMap (F : X → Y) : Prop :=
  BddAbove (Set.range fun x : X ↦ ‖F x‖)

/-- Unfolding lemma for `IsBoundedMap`. -/
theorem isBoundedMap_def (F : X → Y) :
    IsBoundedMap F = BddAbove (Set.range fun x : X ↦ ‖F x‖) :=
  rfl

/-- Characterization of `IsBoundedMap F` by existence of a uniform norm bound. -/
@[simp, grind =]
theorem isBoundedMap_iff {F : X → Y} :
    IsBoundedMap F ↔ ∃ C : ℝ, ∀ x : X, ‖F x‖ ≤ C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

/-- The supremum norm `‖F‖_∞ = ⨆ x : X, ‖F x‖` of a map `F : X → Y`. Always paired with
`IsBoundedMap F` so totalized `iSup` defaults on unbounded maps are never invoked. -/
@[expose] def supNorm (F : X → Y) : ℝ :=
  ⨆ x : X, ‖F x‖

/-- Unfolding lemma for `supNorm`. -/
theorem supNorm_def (F : X → Y) :
    supNorm F = ⨆ x : X, ‖F x‖ :=
  rfl

/-- Every constant map is bounded. -/
theorem isBoundedMap_const (y : Y) : IsBoundedMap (fun _ : X ↦ y) :=
  isBoundedMap_iff.mpr ⟨‖y‖, fun _ ↦ le_rfl⟩

/-- The zero map is bounded. -/
theorem isBoundedMap_zero : IsBoundedMap (0 : X → Y) :=
  isBoundedMap_const 0

/-- The supremum norm is nonnegative whenever `X` is nonempty (e.g. any normed space via `0`). -/
theorem supNorm_nonneg [Nonempty X] (F : X → Y) : 0 ≤ supNorm F := by
  rcases Classical.em (IsBoundedMap F) with hF | hF
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (norm_nonneg (F x₀)).trans (le_ciSup hF x₀)
  · rw [supNorm_def, Real.iSup_of_not_bddAbove hF]

/-- Pointwise norm is bounded by `supNorm F` for every bounded map `F`. -/
theorem norm_apply_le_supNorm {F : X → Y} (hF : IsBoundedMap F) (x : X) :
    ‖F x‖ ≤ supNorm F :=
  le_ciSup hF x

/-- For a nonempty domain `X` and `0 ≤ C`, `supNorm F ≤ C` holds when `‖F x‖ ≤ C` for all `x`. -/
theorem supNorm_le_of_forall [Nonempty X] {F : X → Y} {C : ℝ} (hC : ∀ x : X, ‖F x‖ ≤ C) :
    supNorm F ≤ C :=
  ciSup_le hC

/-- Characterization of `supNorm F ≤ C` for a bounded map `F` on a nonempty domain `X`. -/
theorem supNorm_le_iff [Nonempty X] {F : X → Y} (hF : IsBoundedMap F) {C : ℝ} :
    supNorm F ≤ C ↔ ∀ x : X, ‖F x‖ ≤ C :=
  ⟨fun hle x ↦ (norm_apply_le_supNorm hF x).trans hle, supNorm_le_of_forall⟩

/-- The zero map has supremum norm `0`. -/
@[simp]
theorem supNorm_zero : supNorm (0 : X → Y) = 0 := by
  simp [supNorm_def]

/-- Supremum norm of a negation equals the supremum norm of the original map. -/
@[simp]
theorem supNorm_neg (F : X → Y) : supNorm (-F) = supNorm F := by
  simp [supNorm_def]

/-- Congruence of `IsBoundedMap` under pointwise equality. -/
theorem isBoundedMap_congr {F G : X → Y} (h : ∀ x, F x = G x) :
    IsBoundedMap F ↔ IsBoundedMap G := by
  rw [funext h]

/-- Congruence of `supNorm` under pointwise equality. -/
theorem supNorm_congr {F G : X → Y} (h : ∀ x, F x = G x) :
    supNorm F = supNorm G := by
  rw [funext h]

/-- Triangle inequality for `IsBoundedMap`. -/
theorem IsBoundedMap.add {F G : X → Y} (hF : IsBoundedMap F) (hG : IsBoundedMap G) :
    IsBoundedMap (F + G) := by
  obtain ⟨C₁, hC₁⟩ := isBoundedMap_iff.mp hF
  obtain ⟨C₂, hC₂⟩ := isBoundedMap_iff.mp hG
  exact isBoundedMap_iff.mpr ⟨C₁ + C₂, fun x ↦
    (norm_add_le (F x) (G x)).trans (add_le_add (hC₁ x) (hC₂ x))⟩

/-- Subtraction preserves `IsBoundedMap`. -/
theorem IsBoundedMap.sub {F G : X → Y} (hF : IsBoundedMap F) (hG : IsBoundedMap G) :
    IsBoundedMap (F - G) := by
  obtain ⟨C₁, hC₁⟩ := isBoundedMap_iff.mp hF
  obtain ⟨C₂, hC₂⟩ := isBoundedMap_iff.mp hG
  exact isBoundedMap_iff.mpr ⟨C₁ + C₂, fun x ↦
    (norm_sub_le (F x) (G x)).trans (add_le_add (hC₁ x) (hC₂ x))⟩

/-- Triangle inequality for `supNorm` on a nonempty domain. -/
theorem supNorm_add_le [Nonempty X] {F G : X → Y} (hF : IsBoundedMap F) (hG : IsBoundedMap G) :
    supNorm (F + G) ≤ supNorm F + supNorm G :=
  supNorm_le_of_forall fun x ↦
    (norm_add_le (F x) (G x)).trans
      (add_le_add (norm_apply_le_supNorm hF x) (norm_apply_le_supNorm hG x))

end SupNorm

section BCFNorm

variable {X Y : Type*} [TopologicalSpace X] [SeminormedAddCommGroup Y]

/-- Every `f : X →ᵇ Y` has bounded underlying function and `supNorm f = ‖f‖`. -/
theorem BoundedContinuousFunction.isBoundedMap (f : X →ᵇ Y) :
    IsBoundedMap (⇑f) :=
  f.bddAbove_range_norm_comp

/-- For `f : X →ᵇ Y`, `supNorm (⇑f)` coincides with the `BoundedContinuousFunction` norm `‖f‖`. -/
@[simp]
theorem BoundedContinuousFunction.supNorm_coe (f : X →ᵇ Y) :
    supNorm (⇑f) = ‖f‖ :=
  f.norm_eq_iSup_norm.symm

end BCFNorm

/-! ### Complex spectrum over `[RCLike 𝕜]` -/

section ComplexSpectrum

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Transport a `𝕜`-continuous linear endomorphism to a `ℂ`-continuous linear endomorphism when
`RCLike.im (RCLike.I : 𝕜) = 1`. -/
@[expose] def toComplexCLM (hI : RCLike.im (RCLike.I : 𝕜) = 1) (T : X →L[𝕜] X) :
    let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hI).symm.toRingHom
    let : NormedSpace ℂ X :=
      { norm_smul_le := fun c x ↦ by
          have hnorm : ‖(RCLike.complexRingEquiv hI).symm c‖ = ‖c‖ :=
            (RCLike.complexLinearIsometryEquiv hI).symm.norm_map c
          change ‖(RCLike.complexRingEquiv hI).symm c • x‖ ≤ ‖c‖ * ‖x‖
          rw [norm_smul, hnorm] }
    X →L[ℂ] X :=
  let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hI).symm.toRingHom
  let : NormedSpace ℂ X :=
    { norm_smul_le := fun c x ↦ by
        have hnorm : ‖(RCLike.complexRingEquiv hI).symm c‖ = ‖c‖ :=
          (RCLike.complexLinearIsometryEquiv hI).symm.norm_map c
        change ‖(RCLike.complexRingEquiv hI).symm c • x‖ ≤ ‖c‖ * ‖x‖
        rw [norm_smul, hnorm] }
  { toLinearMap :=
      { toFun := T
        map_add' := T.map_add
        map_smul' := fun c x ↦ T.map_smul ((RCLike.complexRingEquiv hI).symm c) x }
    cont := T.continuous }

/-- Inverse scalar transport from a `ℂ`-continuous linear endomorphism (under `complexRingEquiv`)
back to a `𝕜`-continuous linear endomorphism when `RCLike.im (RCLike.I : 𝕜) = 1`. -/
@[expose] def fromComplexCLM (hI : RCLike.im (RCLike.I : 𝕜) = 1)
    (S : let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hI).symm.toRingHom
         let : NormedSpace ℂ X :=
           { norm_smul_le := fun c x ↦ by
               have hnorm : ‖(RCLike.complexRingEquiv hI).symm c‖ = ‖c‖ :=
                 (RCLike.complexLinearIsometryEquiv hI).symm.norm_map c
               change ‖(RCLike.complexRingEquiv hI).symm c • x‖ ≤ ‖c‖ * ‖x‖
               rw [norm_smul, hnorm] }
         X →L[ℂ] X) : X →L[𝕜] X :=
  let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hI).symm.toRingHom
  let : NormedSpace ℂ X :=
    { norm_smul_le := fun c x ↦ by
        have hnorm : ‖(RCLike.complexRingEquiv hI).symm c‖ = ‖c‖ :=
          (RCLike.complexLinearIsometryEquiv hI).symm.norm_map c
        change ‖(RCLike.complexRingEquiv hI).symm c • x‖ ≤ ‖c‖ * ‖x‖
        rw [norm_smul, hnorm] }
  { toLinearMap :=
      { toFun := S
        map_add' := S.map_add
        map_smul' := fun r x ↦ by
          have h := S.map_smul' (RCLike.complexRingEquiv hI r) x
          change S ((RCLike.complexRingEquiv hI).symm (RCLike.complexRingEquiv hI r) • x) =
            (RCLike.complexRingEquiv hI).symm (RCLike.complexRingEquiv hI r) • S x at h
          simpa only [RingEquiv.symm_apply_apply, RingHom.id_apply] using h }
    cont := S.continuous }

/-- Canonical complex spectrum `σ(T) ⊆ ℂ` of a bounded linear operator `T : X →L[𝕜] X` over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`): when `𝕜` is real (`RCLike.I = 0`), this is
`spectrum ℂ (T_ℝ.complexify)` on `TauCeti.Complexification X`; when `𝕜` is complex
(`RCLike.im I = 1`), this is the complex spectrum of `T` as a `ℂ`-linear operator. -/
@[expose] def complexSpectrum (T : X →L[𝕜] X) : Set ℂ :=
  if hI : (RCLike.I : 𝕜) = 0 then
    let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    spectrum ℂ (T.restrictScalars ℝ).complexify
  else
    have hIm : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
    let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hIm).symm.toRingHom
    let : NormedSpace ℂ X :=
      { norm_smul_le := fun c x ↦ by
          have hnorm : ‖(RCLike.complexRingEquiv hIm).symm c‖ = ‖c‖ :=
            (RCLike.complexLinearIsometryEquiv hIm).symm.norm_map c
          change ‖(RCLike.complexRingEquiv hIm).symm c • x‖ ≤ ‖c‖ * ‖x‖
          rw [norm_smul, hnorm] }
    spectrum ℂ (toComplexCLM hIm T)

/-- `complexSpectrum` agrees with `spectrum ℂ` of `toComplexCLM` whenever `RCLike.im I = 1`. -/
theorem complexSpectrum_eq_of_im_I_eq_one (hI : RCLike.im (RCLike.I : 𝕜) = 1) (T : X →L[𝕜] X) :
    complexSpectrum T =
      let : Module ℂ X := Module.compHom X (RCLike.complexRingEquiv hI).symm.toRingHom
      let : NormedSpace ℂ X :=
        { norm_smul_le := fun c x ↦ by
            have hnorm : ‖(RCLike.complexRingEquiv hI).symm c‖ = ‖c‖ :=
              (RCLike.complexLinearIsometryEquiv hI).symm.norm_map c
            change ‖(RCLike.complexRingEquiv hI).symm c • x‖ ≤ ‖c‖ * ‖x‖
            rw [norm_smul, hnorm] }
      spectrum ℂ (toComplexCLM hI T) := by
  have hne : (RCLike.I : 𝕜) ≠ 0 := fun h0 ↦ by simp [h0] at hI
  rw [complexSpectrum]
  split_ifs with h0
  · exact absurd h0 hne
  · rfl

/-- `complexSpectrum` agrees with `spectrum ℂ (T.restrictScalars ℝ).complexify` when
`RCLike.I = 0`. -/
theorem complexSpectrum_eq_of_I_eq_zero (hI : (RCLike.I : 𝕜) = 0) (T : X →L[𝕜] X) :
    complexSpectrum T =
      let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      spectrum ℂ (T.restrictScalars ℝ).complexify := by
  rw [complexSpectrum]
  split_ifs
  rfl

end ComplexSpectrum

section ComplexSpectrumConcrete

variable {X : Type*} [NormedAddCommGroup X]

/-- When `𝕜 = ℝ`, `complexSpectrum T` equals `spectrum ℂ T.complexify`. -/
@[simp]
theorem complexSpectrum_real [NormedSpace ℝ X] (T : X →L[ℝ] X) :
    complexSpectrum T = spectrum ℂ T.complexify := by
  have hI : (RCLike.I : ℝ) = 0 := rfl
  rw [complexSpectrum]
  split_ifs with h0
  · congr 1
  · exact absurd hI h0

/-- When `𝕜 = ℂ`, `complexSpectrum T` equals `spectrum ℂ T`. -/
@[simp]
theorem complexSpectrum_complex [NormedSpace ℂ X] (T : X →L[ℂ] X) :
    complexSpectrum T = spectrum ℂ T := by
  rw [complexSpectrum]
  split_ifs with h0
  · exact absurd h0 Complex.I_ne_zero
  · have hsymm : ∀ c : ℂ,
        (RCLike.complexRingEquiv (RCLike.I_eq_zero_or_im_I_eq_one.resolve_left h0)).symm c = c :=
      fun c ↦ Complex.ext (by simp) (by simp)
    ext μ
    simp only [spectrum.mem_iff, IsUnit, Algebra.algebraMap_eq_smul_one]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      let hIm := RCLike.I_eq_zero_or_im_I_eq_one.resolve_left h0
      refine ⟨⟨fromComplexCLM hIm u.val, fromComplexCLM hIm u.inv,
        congr_arg (fromComplexCLM hIm) u.val_inv,
        congr_arg (fromComplexCLM hIm) u.inv_val⟩, ?_⟩
      have hhu := congr_arg (fromComplexCLM hIm) hu
      refine hhu.trans (DFunLike.ext _ _ fun x ↦ ?_)
      change (RCLike.complexRingEquiv hIm).symm μ • x - T x = μ • x - T x
      rw [hsymm]
    · rintro ⟨u, hu⟩
      let hIm := RCLike.I_eq_zero_or_im_I_eq_one.resolve_left h0
      refine ⟨⟨toComplexCLM hIm u.val, toComplexCLM hIm u.inv,
        congr_arg (toComplexCLM hIm) u.val_inv,
        congr_arg (toComplexCLM hIm) u.inv_val⟩, ?_⟩
      have hhu := congr_arg (toComplexCLM hIm) hu
      refine hhu.trans (DFunLike.ext _ _ fun x ↦ ?_)
      change μ • x - T x = (RCLike.complexRingEquiv hIm).symm μ • x - T x
      rw [hsymm]

end ComplexSpectrumConcrete

/-! ### Hyperbolic and generalized hyperbolic invertible operators -/

section Hyperbolicity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Restriction of a `𝕜`-continuous linear map `T : X →L[𝕜] X` to an invariant submodule `W`,
bundled as a continuous linear endomorphism `W →L[𝕜] W`. -/
@[expose] def restrictInvariant (T : X →L[𝕜] X) (W : Submodule 𝕜 X) (hW : ∀ x ∈ W, T x ∈ W) :
    W →L[𝕜] W :=
  (T.comp W.subtypeL).codRestrict W fun x ↦ hW (x : X) x.2

/-- Unfolding lemma for `restrictInvariant`. -/
theorem restrictInvariant_def (T : X →L[𝕜] X) (W : Submodule 𝕜 X) (hW : ∀ x ∈ W, T x ∈ W) :
    restrictInvariant T W hW = (T.comp W.subtypeL).codRestrict W fun x ↦ hW (x : X) x.2 :=
  rfl

@[simp, grind =]
theorem coe_restrictInvariant_apply (T : X →L[𝕜] X) (W : Submodule 𝕜 X) (hW : ∀ x ∈ W, T x ∈ W)
    (x : W) :
    (restrictInvariant T W hW x : X) = T (x : X) :=
  rfl

/-- An invertible operator `T : X ≃L[𝕜] X` on a Banach space `X` is *hyperbolic* if its complex
spectrum does not intersect the unit circle `Metric.sphere 0 1` (`Manuscript.tex:244-245`). -/
@[expose] def IsHyperbolic (T : X ≃L[𝕜] X) : Prop :=
  Disjoint (complexSpectrum (T : X →L[𝕜] X)) (Metric.sphere (0 : ℂ) 1)

/-- Unfolding lemma for `IsHyperbolic`. -/
theorem isHyperbolic_def (T : X ≃L[𝕜] X) :
    IsHyperbolic T = Disjoint (complexSpectrum (T : X →L[𝕜] X)) (Metric.sphere (0 : ℂ) 1) :=
  rfl

/-- Characterization of `IsHyperbolic`. -/
@[simp, grind =]
theorem isHyperbolic_iff {T : X ≃L[𝕜] X} :
    IsHyperbolic T ↔ Disjoint (complexSpectrum (T : X →L[𝕜] X)) (Metric.sphere (0 : ℂ) 1) :=
  Iff.rfl

/-- An invertible operator `T : X ≃L[𝕜] X` on a Banach space `X` is *generalized hyperbolic* if
there exists a topological direct sum decomposition `X = M ⊕ N` (`Submodule.IsTopCompl M N`,
equivalently closed algebraic complements in a Banach space) such that:
* `(GH1)`: `T(M) ⊆ M` and `σ(T|_M) ⊆ 𝔻` (`Metric.ball 0 1`), and
* `(GH2)`: `T⁻¹(N) ⊆ N` and `σ(T⁻¹|_N) ⊆ 𝔻` (`Metric.ball 0 1`)
(`Manuscript.tex:255-265`). -/
@[expose] def IsGeneralizedHyperbolic (T : X ≃L[𝕜] X) : Prop :=
  ∃ (M N : Submodule 𝕜 X), Submodule.IsTopCompl M N ∧
    ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N),
      complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1 ∧
      complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆ Metric.ball (0 : ℂ) 1

/-- Unfolding lemma for `IsGeneralizedHyperbolic`. -/
theorem isGeneralizedHyperbolic_def (T : X ≃L[𝕜] X) :
    IsGeneralizedHyperbolic T =
      (∃ (M N : Submodule 𝕜 X), Submodule.IsTopCompl M N ∧
        ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N),
          complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1 ∧
          complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆ Metric.ball (0 : ℂ) 1) :=
  rfl

/-- Characterization of `IsGeneralizedHyperbolic`. -/
@[simp, grind =]
theorem isGeneralizedHyperbolic_iff {T : X ≃L[𝕜] X} :
    IsGeneralizedHyperbolic T ↔
      ∃ (M N : Submodule 𝕜 X), Submodule.IsTopCompl M N ∧
        ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T.symm x ∈ N),
          complexSpectrum (restrictInvariant (T : X →L[𝕜] X) M hM) ⊆ Metric.ball (0 : ℂ) 1 ∧
          complexSpectrum (restrictInvariant (T.symm : X →L[𝕜] X) N hN) ⊆
            Metric.ball (0 : ℂ) 1 :=
  Iff.rfl

end Hyperbolicity

/-! ### Finite compositions, structural stability, and time-dependent stability -/

section Stability

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Composition `(T + L 0) ∘ (T + L 1) ∘ ⋯ ∘ (T + L (p - 1))` of `p` perturbed maps
`x ↦ T x + L j x` matching `(T + L₁) ∘ ⋯ ∘ (T + L_p)` in `Manuscript.tex:290, 313, 322`. -/
@[expose] def compPerturbed {p : ℕ} (T : X ≃L[𝕜] X) (L : Fin p → X → X) : X → X :=
  Fin.foldr p (fun j acc x ↦ T (acc x) + L j (acc x)) id

/-- Unfolding lemma for `compPerturbed`. -/
theorem compPerturbed_def {p : ℕ} (T : X ≃L[𝕜] X) (L : Fin p → X → X) :
    compPerturbed T L = Fin.foldr p (fun j acc x ↦ T (acc x) + L j (acc x)) id :=
  rfl

@[simp]
theorem compPerturbed_zero (T : X ≃L[𝕜] X) (L : Fin 0 → X → X) :
    compPerturbed T L = id :=
  rfl

@[simp]
theorem compPerturbed_succ {p : ℕ} (T : X ≃L[𝕜] X) (L : Fin (p + 1) → X → X) (x : X) :
    compPerturbed T L x =
      T (compPerturbed T (fun j ↦ L j.succ) x) +
        L 0 (compPerturbed T (fun j ↦ L j.succ) x) := by
  simp [compPerturbed_def, Fin.foldr_succ]

/-- Reverse-indexed composition `S_{p-1} ∘ ⋯ ∘ S₀` where `S_j(x) = T(x) + L_j(x)`, matching the
0-based notation in the proof of Theorem 3 (`Manuscript.tex:368, 374, 745`). -/
@[expose] def compPerturbedRev {p : ℕ} (T : X ≃L[𝕜] X) (L : Fin p → X → X) : X → X :=
  Fin.foldl p (fun acc j x ↦ T (acc x) + L j (acc x)) id

/-- Unfolding lemma for `compPerturbedRev`. -/
theorem compPerturbedRev_def {p : ℕ} (T : X ≃L[𝕜] X) (L : Fin p → X → X) :
    compPerturbedRev T L = Fin.foldl p (fun acc j x ↦ T (acc x) + L j (acc x)) id :=
  rfl

@[simp]
theorem compPerturbedRev_zero (T : X ≃L[𝕜] X) (L : Fin 0 → X → X) :
    compPerturbedRev T L = id :=
  rfl

@[simp]
theorem compPerturbedRev_succ {p : ℕ} (T : X ≃L[𝕜] X) (L : Fin (p + 1) → X → X) (x : X) :
    compPerturbedRev T L x =
      T (compPerturbedRev T (fun j ↦ L j.castSucc) x) +
        L (Fin.last p) (compPerturbedRev T (fun j ↦ L j.castSucc) x) := by
  simp [compPerturbedRev_def, Fin.foldl_succ_last]

/-- Reversing the tuple indices equates `compPerturbedRev` with `compPerturbed`:
`(T + L_{p-1}) ∘ ⋯ ∘ (T + L₀) = (T + L'_{0}) ∘ ⋯ ∘ (T + L'_{p-1})` for `L' j = L j.rev`. -/
theorem compPerturbedRev_eq_compPerturbed {p : ℕ} (T : X ≃L[𝕜] X) (L : Fin p → X → X) :
    compPerturbedRev T L = compPerturbed T (fun j ↦ L j.rev) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    ext x
    rw [compPerturbedRev_succ, compPerturbed_succ]
    have hrev0 : (Fin.rev (0 : Fin (p + 1))) = Fin.last p := Fin.rev_zero p
    have hrev_succ : (fun j : Fin p ↦ L j.succ.rev) = fun j : Fin p ↦ L j.rev.castSucc := by
      ext j
      rw [Fin.rev_succ]
    rw [hrev0, hrev_succ, ih (fun j ↦ L j.castSucc)]

/-- An invertible operator `T : X ≃L[𝕜] X` on a Banach space `X` is *structurally stable* if
there exists `ε > 0` such that `T + L` is topologically conjugate to `T` whenever `L : X → X` is
a bounded Lipschitz map with `supNorm L < ε` and `Metric.lipschitzSeminorm L < ε`
(`Manuscript.tex:277-283`). -/
@[expose] def IsStructurallyStable (T : X ≃L[𝕜] X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ L : X → X,
    IsBoundedMap L → supNorm L < ε → Metric.IsLipschitz L → Metric.lipschitzSeminorm L < ε →
      Dynamics.IsTopologicallyConjugate (fun x ↦ T x + L x) (⇑T)

/-- Unfolding lemma for `IsStructurallyStable`. -/
theorem isStructurallyStable_def (T : X ≃L[𝕜] X) :
    IsStructurallyStable T =
      (∃ ε : ℝ, 0 < ε ∧ ∀ L : X → X,
        IsBoundedMap L → supNorm L < ε → Metric.IsLipschitz L → Metric.lipschitzSeminorm L < ε →
          Dynamics.IsTopologicallyConjugate (fun x ↦ T x + L x) (⇑T)) :=
  rfl

/-- Characterization of `IsStructurallyStable`. -/
@[simp, grind =]
theorem isStructurallyStable_iff {T : X ≃L[𝕜] X} :
    IsStructurallyStable T ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ L : X → X,
        IsBoundedMap L → supNorm L < ε → Metric.IsLipschitz L → Metric.lipschitzSeminorm L < ε →
          Dynamics.IsTopologicallyConjugate (fun x ↦ T x + L x) (⇑T) :=
  Iff.rfl

/-- An invertible operator `T : X ≃L[𝕜] X` on a Banach space `X` is *time-dependent stable* if
there exists `ε > 0` (independent of `p`) such that for every `p ≥ 1` and every `p`-tuple
`L₀, ..., L_{p-1}` of bounded Lipschitz maps `X → X` with `supNorm (L j) < ε` and
`Metric.lipschitzSeminorm (L j) < ε`, `(T + L₀) ∘ ⋯ ∘ (T + L_{p-1})` is topologically conjugate
to `T ^ p` (`Manuscript.tex:287-294`). -/
@[expose] def IsTimeDependentStable (T : X ≃L[𝕜] X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ), 1 ≤ p → ∀ (L : Fin p → X → X),
    (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
      Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) →
    Dynamics.IsTopologicallyConjugate (compPerturbed T L) (⇑(T ^ p))

/-- Unfolding lemma for `IsTimeDependentStable`. -/
theorem isTimeDependentStable_def (T : X ≃L[𝕜] X) :
    IsTimeDependentStable T =
      (∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ), 1 ≤ p → ∀ (L : Fin p → X → X),
        (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
          Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) →
        Dynamics.IsTopologicallyConjugate (compPerturbed T L) (⇑(T ^ p))) :=
  rfl

/-- Characterization of `IsTimeDependentStable`. -/
@[simp, grind =]
theorem isTimeDependentStable_iff {T : X ≃L[𝕜] X} :
    IsTimeDependentStable T ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ), 1 ≤ p → ∀ (L : Fin p → X → X),
        (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
          Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) →
        Dynamics.IsTopologicallyConjugate (compPerturbed T L) (⇑(T ^ p)) :=
  Iff.rfl

/-- Time-dependent stability implies structural stability (specializing to `p = 1`). -/
theorem IsTimeDependentStable.isStructurallyStable {T : X ≃L[𝕜] X}
    (hT : IsTimeDependentStable T) : IsStructurallyStable T := by
  obtain ⟨ε, hε, hstab⟩ := hT
  refine ⟨ε, hε, fun L hLb hLsup hLLip hLLipC ↦ ?_⟩
  have h1 := hstab 1 le_rfl (fun _ ↦ L) fun _ ↦ ⟨hLb, hLsup, hLLip, hLLipC⟩
  have hcomp : compPerturbed T (fun _ : Fin 1 ↦ L) = fun x ↦ T x + L x := by
    ext x
    simp [compPerturbed_succ]
  have hpow : (⇑(T ^ 1) : X → X) = ⇑T := by
    rw [pow_one]
  rwa [hcomp, hpow] at h1

end Stability

/-! ### Uniform conjugacy and uniform time-dependent stability -/

section UniformConjugacy

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y]

/-- A uniform homeomorphism `h : X ≃ᵤ Y` is a *uniform conjugacy* from `f : X → X` to
`g : Y → Y` if `Semiconj h f g`, i.e., `h (f x) = g (h x)` for all `x : X`. -/
@[expose] def IsUniformConjugacy (h : X ≃ᵤ Y) (f : X → X) (g : Y → Y) : Prop :=
  Semiconj h f g

/-- Unfolding lemma for `IsUniformConjugacy`. -/
theorem isUniformConjugacy_def (h : X ≃ᵤ Y) (f : X → X) (g : Y → Y) :
    IsUniformConjugacy h f g = Semiconj h f g :=
  rfl

/-- Characterization of `IsUniformConjugacy`. -/
@[simp, grind =]
theorem isUniformConjugacy_iff {h : X ≃ᵤ Y} {f : X → X} {g : Y → Y} :
    IsUniformConjugacy h f g ↔ Semiconj h f g :=
  Iff.rfl

/-- Equivalent `g = ⇑h ∘ f ∘ ⇑h.symm` form of `IsUniformConjugacy`. -/
theorem isUniformConjugacy_iff_comp_symm {h : X ≃ᵤ Y} {f : X → X} {g : Y → Y} :
    IsUniformConjugacy h f g ↔ g = ⇑h ∘ f ∘ ⇑h.symm :=
  h.toHomeomorph.isTopologicalConjugacy_iff_comp_symm

/-- Every uniform conjugacy `h : X ≃ᵤ Y` induces a topological conjugacy `h.toHomeomorph`. -/
theorem IsUniformConjugacy.isTopologicalConjugacy {h : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hh : IsUniformConjugacy h f g) :
    h.toHomeomorph.IsTopologicalConjugacy f g :=
  hh

/-- Two dynamical systems `(X, f)` and `(Y, g)` are *uniformly conjugate* if there exists a
uniform homeomorphism `h : X ≃ᵤ Y` with `Semiconj h f g`. -/
@[expose] def IsUniformlyConjugate (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ᵤ Y, IsUniformConjugacy h f g

/-- Uniform conjugacy implies topological conjugacy. -/
theorem IsUniformlyConjugate.isTopologicallyConjugate {f : X → X} {g : Y → Y}
    (h : IsUniformlyConjugate f g) :
    Dynamics.IsTopologicallyConjugate f g :=
  let ⟨e, he⟩ := h
  ⟨e.toHomeomorph, he⟩

end UniformConjugacy

section UniformStability

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Uniform-homeomorphism (`UniformEquiv`) variant of `IsTimeDependentStable`
(`Manuscript.tex:910-923`). -/
@[expose] def IsUniformTimeDependentStable (T : X ≃L[𝕜] X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℕ), 1 ≤ p → ∀ (L : Fin p → X → X),
    (∀ j : Fin p, IsBoundedMap (L j) ∧ supNorm (L j) < ε ∧
      Metric.IsLipschitz (L j) ∧ Metric.lipschitzSeminorm (L j) < ε) →
    IsUniformlyConjugate (compPerturbed T L) (⇑(T ^ p))

/-- Uniform time-dependent stability implies topological time-dependent stability. -/
theorem IsUniformTimeDependentStable.isTimeDependentStable {T : X ≃L[𝕜] X}
    (hT : IsUniformTimeDependentStable T) : IsTimeDependentStable T := by
  obtain ⟨ε, hε, hstab⟩ := hT
  exact ⟨ε, hε, fun p hp L hL ↦ (hstab p hp L hL).isTopologicallyConjugate⟩

end UniformStability

end Papers.arxiv_2404_10410
