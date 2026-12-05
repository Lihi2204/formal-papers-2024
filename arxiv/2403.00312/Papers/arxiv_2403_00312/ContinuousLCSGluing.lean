module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğul Esen, Ayten Gezici, Hasan Gümral,
   "Discrete Dynamics on Locally Conformal Framework", arXiv:2403.00312 (v1),
   https://arxiv.org/abs/2403.00312. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_00312/README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Symplectic.LocallyConformal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2403_00312.ContinuousLCS
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Open-Cover Gluing for Locally Conformal Symplectic Hamiltonian Dynamics

Open-cover Hamiltonian and vector-field gluing (Section 2.1 of Esen, Gezici, Gümral,
`arXiv:2403.00312v1`) on canonical `TauCeti`/`PaperLib` APIs under standard Lean axioms:
`conformalHamiltonianGluing`, `restrictOpenVectorField`,
`conformalVectorFieldGluing`, `isLCSHamiltonianVectorField_of_openCover`, and
`witness_multiChartLCSGluing_properties` on `T*ℝ`.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_00312

open Bundle TauCeti TopologicalSpace
open scoped ContDiff Manifold

/-! ### Section 1: Open-Cover Conformal Hamiltonian Gluing -/
section HamiltonianGluing
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  (U : ι → Opens M) (hcover : ∀ x : M, ∃ α, x ∈ U α) (σ Hloc : (α : ι) → C^∞⟮I, U α; ℝ⟯)

/-- Pointwise glued global Hamiltonian `H|_α = e^{σ_α} H_α` from an open cover `U`. -/
def conformalHamiltonianGluingVal (x : M) : ℝ :=
  Real.exp (σ (hcover x).choose ⟨x, (hcover x).choose_spec⟩) *
    Hloc (hcover x).choose ⟨x, (hcover x).choose_spec⟩

/-- Defining formula for `conformalHamiltonianGluingVal`. -/
theorem conformalHamiltonianGluingVal_def : conformalHamiltonianGluingVal U hcover σ Hloc =
    fun x ↦ Real.exp (σ (hcover x).choose ⟨x, (hcover x).choose_spec⟩) *
      Hloc (hcover x).choose ⟨x, (hcover x).choose_spec⟩ := by rfl

section WithOverlapAgree
variable (hagree : ∀ α β (x : ↥(U α ⊓ U β)),
  Real.exp (σ α (Opens.inclusion inf_le_left x)) * Hloc α (Opens.inclusion inf_le_left x) =
    Real.exp (σ β (Opens.inclusion inf_le_right x)) * Hloc β (Opens.inclusion inf_le_right x))
include hagree

/-- Restriction of `conformalHamiltonianGluingVal` to `U α`: `H(x) = e^{σ_α(x)} H_α(x)`. -/
theorem conformalHamiltonianGluingVal_coe_mem (α : ι) (x : U α) :
    conformalHamiltonianGluingVal U hcover σ Hloc (x : M) = Real.exp (σ α x) * Hloc α x :=
  (hagree α (hcover (x : M)).choose ⟨(x : M), ⟨x.2, (hcover (x : M)).choose_spec⟩⟩).symm

/-- Smoothness of `conformalHamiltonianGluingVal` when local rescalings agree on overlaps. -/
theorem contMDiff_conformalHamiltonianGluingVal :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (conformalHamiltonianGluingVal U hcover σ Hloc) := by
  intro x; obtain ⟨α, hx⟩ := hcover x
  have heq : (fun y : U α ↦ conformalHamiltonianGluingVal U hcover σ Hloc y.1) =
      ⇑(expContMDiffMap (σ α) * Hloc α) := funext fun y ↦
    (conformalHamiltonianGluingVal_coe_mem U hcover σ Hloc hagree α y).trans (by simp)
  exact (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U α))).mp
    (heq ▸ (expContMDiffMap (σ α) * Hloc α).contMDiff ⟨x, hx⟩)

/-- **Glued global Hamiltonian**: glues `H_α` under `σ_α`. -/
def conformalHamiltonianGluing : C^∞⟮I, M; ℝ⟯ := ⟨conformalHamiltonianGluingVal U hcover σ Hloc,
  contMDiff_conformalHamiltonianGluingVal U hcover σ Hloc hagree⟩

/-- Defining formula for `conformalHamiltonianGluing`. -/
theorem conformalHamiltonianGluing_def : (conformalHamiltonianGluing U hcover σ Hloc hagree :
    M → ℝ) = conformalHamiltonianGluingVal U hcover σ Hloc := by rfl

/-- Pointwise restriction formula: `H(x) = e^{σ_α(x)} H_α(x)`. -/
@[simp] theorem conformalHamiltonianGluing_coe_mem (α : ι) (x : U α) :
    conformalHamiltonianGluing U hcover σ Hloc hagree (x : M) = Real.exp (σ α x) * Hloc α x :=
  conformalHamiltonianGluingVal_coe_mem U hcover σ Hloc hagree α x

/-- Local restriction identity: `H|_α = e^{σ_α} H_α`. -/
theorem conformalHamiltonianGluing_comp_subtype_val (α : ι) :
    (conformalHamiltonianGluing U hcover σ Hloc hagree : M → ℝ) ∘ (Subtype.val : U α → M) =
      expContMDiffMap (σ α) * Hloc α := funext fun x ↦ by simp
end WithOverlapAgree

/-- **Overlap compatibility**: `e^{σ_α} H_α = e^{σ_β} H_β` on `U_α ⊓ U_β`. -/
theorem conformalHamiltonianGluing_overlap_eq (Hfun : C^∞⟮I, M; ℝ⟯)
    (hH : ∀ α, (Hfun : M → ℝ) ∘ (Subtype.val : U α → M) = expContMDiffMap (σ α) * Hloc α)
    (α β : ι) (x : ↥(U α ⊓ U β)) :
    Real.exp (σ α (Opens.inclusion inf_le_left x)) * Hloc α (Opens.inclusion inf_le_left x) =
      Real.exp (σ β (Opens.inclusion inf_le_right x)) *
        Hloc β (Opens.inclusion inf_le_right x) := by
  simpa only [Function.comp_apply, Pi.mul_apply, expContMDiffMap_apply] using
    (congrFun (hH α) (Opens.inclusion inf_le_left x)).symm.trans
      (congrFun (hH β) (Opens.inclusion inf_le_right x))
end HamiltonianGluing

/-! ### Section 2: Open-Cover Vector Field Gluing & LCS Hamiltonian Equivalence -/
section VectorFieldGluing
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private theorem contMDiffAt_section_open_iff {V : Opens M} (s : (x : M) → TangentSpace I x)
    (Y : (z : V) → TangentSpace I z)
    (hsY : ∀ z : V, Manifold.tangentSpaceOpenEquiv (I := I) z (Y z) = s (z : M)) (x₀ : V) :
    ContMDiffAt I I.tangent ∞ (fun x : M ↦ (⟨x, s x⟩ : TangentBundle I M)) (x₀ : M) ↔
      ContMDiffAt I I.tangent ∞ (fun z : V ↦ (⟨z, Y z⟩ : TangentBundle I V)) x₀ := by
  let eV := trivializationAt E (TangentSpace I : V → Type _) x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  rw [Bundle.contMDiffAt_section_iff (x₀ : M), ← contMDiffAt_subtype_iff (x := x₀),
    Bundle.contMDiffAt_section_iff x₀]
  have hev : (fun z : V ↦ (eM ⟨(z : M), s (z : M)⟩).2) =ᶠ[nhds x₀]
      (fun z : V ↦ (eV ⟨z, Y z⟩).2) := by
    filter_upwards [eV.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ x₀),
      (continuousAt_subtype_val : ContinuousAt (Subtype.val : V → M) x₀).eventually
        (eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ (x₀ : M))),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀]
      with z hzV hzM hsymm
    let w : E := (eV ⟨z, Y z⟩).2
    have hw : eV.symmL ℝ z w = Y z := by
      dsimp only [w]; rw [← eV.continuousLinearMapAt_apply_of_mem (R := ℝ) hzV,
        eV.symmL_continuousLinearMapAt hzV]
    rw [← eM.continuousLinearMapAt_apply_of_mem (R := ℝ) hzM,
      show s (z : M) = eM.symmL ℝ (z : M) w from by rw [← hsY z, ← hw, hsymm w],
      eM.continuousLinearMapAt_symmL hzM]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩

/-- Restriction of a smooth vector field `ξ` on `M` to an open subset `U : Opens M`. -/
def restrictOpenVectorField (U : Opens M) (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : U → Type _)⟯ :=
  ⟨fun x ↦ (Manifold.tangentSpaceOpenEquiv (I := I) x).symm (ξ (x : M)), fun x₀ ↦
    (contMDiffAt_section_open_iff (fun x ↦ ξ x) _ (fun z ↦
      (Manifold.tangentSpaceOpenEquiv (I := I) z).apply_symm_apply _) x₀).mp (ξ.contMDiff _)⟩

/-- Pointwise evaluation of `restrictOpenVectorField`. -/
@[simp] theorem restrictOpenVectorField_apply (U : Opens M)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) : restrictOpenVectorField U ξ x =
      (Manifold.tangentSpaceOpenEquiv (I := I) x).symm (ξ (x : M)) := by rfl

/-- Compatibility of `restrictOpenVectorField` with `Manifold.tangentSpaceOpenEquiv`. -/
theorem tangentSpaceOpenEquiv_restrictOpenVectorField (U : Opens M)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : U) :
    Manifold.tangentSpaceOpenEquiv (I := I) x (restrictOpenVectorField U ξ x) = ξ (x : M) :=
  (Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply _

section OpenCoverVectorField
variable {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ α, x ∈ U α)
  (Xloc : (α : ι) → Cₛ^∞⟮I; E, (TangentSpace I : U α → Type _)⟯)

/-- Pointwise glued vector field on `M` defined from local vector fields `Xloc α`. -/
def conformalVectorFieldGluingVal (x : M) : TangentSpace I x :=
  Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, (hcover x).choose_spec⟩
    (Xloc (hcover x).choose ⟨x, (hcover x).choose_spec⟩)

/-- Defining formula for `conformalVectorFieldGluingVal`. -/
theorem conformalVectorFieldGluingVal_def : conformalVectorFieldGluingVal U hcover Xloc =
    fun x ↦ Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, (hcover x).choose_spec⟩
      (Xloc (hcover x).choose ⟨x, (hcover x).choose_spec⟩) := by rfl

section WithOverlapXAgree
variable (hXagree : ∀ α β (x : ↥(U α ⊓ U β)),
  Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion inf_le_left x)
      (Xloc α (Opens.inclusion inf_le_left x)) =
    Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion inf_le_right x)
      (Xloc β (Opens.inclusion inf_le_right x)))
include hXagree

/-- Restriction of `conformalVectorFieldGluingVal` to a chart `U α`. -/
theorem conformalVectorFieldGluingVal_coe_mem (α : ι) (x : U α) :
    conformalVectorFieldGluingVal U hcover Xloc (x : M) =
      Manifold.tangentSpaceOpenEquiv (I := I) x (Xloc α x) :=
  (hXagree α (hcover (x : M)).choose ⟨(x : M), ⟨x.2, (hcover (x : M)).choose_spec⟩⟩).symm

/-- Smoothness of `conformalVectorFieldGluingVal` when local vector fields agree on overlaps. -/
theorem contMDiff_conformalVectorFieldGluingVal : ContMDiff I I.tangent ∞
    (fun x ↦ (⟨x, conformalVectorFieldGluingVal U hcover Xloc x⟩ : TangentBundle I M)) := by
  intro x; obtain ⟨α, hx⟩ := hcover x
  exact (contMDiffAt_section_open_iff _ (Xloc α) (fun z ↦
    (conformalVectorFieldGluingVal_coe_mem U hcover Xloc hXagree α z).symm) ⟨x, hx⟩).mpr
    ((Xloc α).contMDiff ⟨x, hx⟩)

/-- **Glued global vector field**: glues local vector fields `X_α`. -/
def conformalVectorFieldGluing : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨conformalVectorFieldGluingVal U hcover Xloc,
    contMDiff_conformalVectorFieldGluingVal U hcover Xloc hXagree⟩

/-- Defining formula for `conformalVectorFieldGluing`. -/
theorem conformalVectorFieldGluing_def : (conformalVectorFieldGluing U hcover Xloc hXagree :
    (x : M) → TangentSpace I x) = conformalVectorFieldGluingVal U hcover Xloc := by rfl

/-- Pointwise restriction identity for `conformalVectorFieldGluing`: `ξ_H|_α = X_α`. -/
@[simp] theorem conformalVectorFieldGluing_coe_mem (α : ι) (x : U α) :
    conformalVectorFieldGluing U hcover Xloc hXagree (x : M) =
      Manifold.tangentSpaceOpenEquiv (I := I) x (Xloc α x) :=
  conformalVectorFieldGluingVal_coe_mem U hcover Xloc hXagree α x
end WithOverlapXAgree

/-- **Overlap compatibility for vector fields**: whenever `ξ|_α = X_α`, local fields agree. -/
theorem conformalVectorFieldGluing_overlap_eq (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hξ : ∀ α (x : U α), Manifold.tangentSpaceOpenEquiv (I := I) x (Xloc α x) = ξ (x : M))
    (α β : ι) (x : ↥(U α ⊓ U β)) : Manifold.tangentSpaceOpenEquiv (I := I)
      (Opens.inclusion inf_le_left x) (Xloc α (Opens.inclusion inf_le_left x)) =
    Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion inf_le_right x)
      (Xloc β (Opens.inclusion inf_le_right x)) :=
  (hξ α (Opens.inclusion inf_le_left x)).trans (hξ β (Opens.inclusion inf_le_right x)).symm
end OpenCoverVectorField

section OpenCoverEquivalence
variable {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ α, x ∈ U α)
  (σ : (α : ι) → C^∞⟮I, U α; ℝ⟯) (Ωloc : (α : ι) → SmoothTwoForm I (U α))
  (Hloc : (α : ι) → C^∞⟮I, U α; ℝ⟯)
  (Xloc : (α : ι) → Cₛ^∞⟮I; E, (TangentSpace I : U α → Type _)⟯)
  (Ω : SmoothTwoForm I M) (φ : SmoothForm I M ℝ 1)
  (hΩ : ∀ α, SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val Ω =
    expSMulEquiv 2 (σ α) 1 (Ωloc α))
  (hφ : ∀ α, SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val φ =
    mextDerivₗ I 0 (SmoothForm.ofFunction (σ α)))
include hcover hΩ hφ

/-- **Open-cover equivalence (`\label{geohamalpha}` ↔ `\label{semiglobal}`)**: `ι_ξ Ω = d_φ H`
holds globally iff `ι_{X_α} Ω_α = dH_α` holds on every `U_α`. -/
theorem isLCSHamiltonianVectorField_of_openCover (Hfun : C^∞⟮I, M; ℝ⟯)
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hH : ∀ α, (Hfun : M → ℝ) ∘ (Subtype.val : U α → M) = expContMDiffMap (σ α) * Hloc α)
    (hξ : ∀ α (x : U α), Manifold.tangentSpaceOpenEquiv (I := I) x (Xloc α x) = ξ (x : M)) :
    IsLCSHamiltonianVectorField φ Ω Hfun ξ ↔
      ∀ α, (Ωloc α).IsHamiltonianVectorField (Hloc α) (Xloc α) := by
  have hloc (α : ι) : IsLCSHamiltonianVectorField
      (SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val φ)
      (SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val Ω)
      (Hfun.comp ⟨Subtype.val, contMDiff_subtype_val⟩) (Xloc α) ↔
        (Ωloc α).IsHamiltonianVectorField (Hloc α) (Xloc α) := by
    rw [hφ α, hΩ α, show Hfun.comp ⟨Subtype.val, contMDiff_subtype_val⟩ =
      expContMDiffMap (σ α) * Hloc α from ContMDiffMap.ext fun y ↦ congrFun (hH α) y]
    exact isLCSHamiltonianVectorField_expSMul_iff (σ α) (Hloc α) (Ωloc α) (Xloc α)
  have hdH (α : ι) (y : U α) (w : TangentSpace I y) :
      mvfderiv I (Hfun.comp ⟨Subtype.val, contMDiff_subtype_val⟩) y w =
        mvfderiv I Hfun (y : M) (Manifold.tangentSpaceOpenEquiv (I := I) y w) := by
    change mvfderiv I (Hfun ∘ (Subtype.val : U α → M)) y w = _
    rw [mvfderiv_comp_apply y ((Hfun.contMDiff _).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero), Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
  have hφy (α : ι) (y : U α) (w : TangentSpace I y) :
      (SmoothForm.mpullback (Subtype.val : U α → M) contMDiff_subtype_val φ).1 y ![w] =
        φ.1 (y : M) ![Manifold.tangentSpaceOpenEquiv (I := I) y w] := by
    rw [SmoothForm.mpullback_apply]; congr 1; funext i
    rw [Fin.fin_one_eq_zero i, Manifold.mfderiv_subtype_val]; rfl
  have hHy (α : ι) (y : U α) : (Hfun.comp ⟨Subtype.val, contMDiff_subtype_val⟩) y =
      Hfun (y : M) := rfl
  simp_rw [← hloc, isLCSHamiltonianVectorField_iff_eval₂]
  refine ⟨fun h α y w ↦ ?_, fun h x v ↦ ?_⟩
  · simpa only [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val, hξ α y, hdH α y w,
      ContinuousLinearEquiv.coe_coe, hφy α y w, hHy α y] using
      h (y : M) (Manifold.tangentSpaceOpenEquiv (I := I) y w)
  · obtain ⟨α, hx⟩ := hcover x; let y : U α := ⟨x, hx⟩
    let e := Manifold.tangentSpaceOpenEquiv (I := I) y
    simpa only [y, e, SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val, hξ α y,
      ContinuousLinearEquiv.coe_coe, hdH α y (e.symm v), hφy α y (e.symm v), hHy α y,
      e.apply_symm_apply v] using h α y (e.symm v)

section GluedCorollaries
variable (hagree : ∀ α β (x : ↥(U α ⊓ U β)),
  Real.exp (σ α (Opens.inclusion inf_le_left x)) * Hloc α (Opens.inclusion inf_le_left x) =
    Real.exp (σ β (Opens.inclusion inf_le_right x)) * Hloc β (Opens.inclusion inf_le_right x))
include hagree

/-- Corollary of `isLCSHamiltonianVectorField_of_openCover` for `conformalHamiltonianGluing`. -/
theorem isLCSHamiltonianVectorField_conformalHamiltonianGluing
    (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hξ : ∀ α (x : U α), Manifold.tangentSpaceOpenEquiv (I := I) x (Xloc α x) = ξ (x : M)) :
    IsLCSHamiltonianVectorField φ Ω (conformalHamiltonianGluing U hcover σ Hloc hagree) ξ ↔
      ∀ α, (Ωloc α).IsHamiltonianVectorField (Hloc α) (Xloc α) :=
  isLCSHamiltonianVectorField_of_openCover U hcover σ Ωloc Hloc Xloc Ω φ hΩ hφ _ ξ
    (conformalHamiltonianGluing_comp_subtype_val U hcover σ Hloc hagree) hξ

/-- Full glued corollary using `conformalHamiltonianGluing` and `conformalVectorFieldGluing`. -/
theorem isLCSHamiltonianVectorField_conformalGluing
    (hXagree : ∀ α β (x : ↥(U α ⊓ U β)), Manifold.tangentSpaceOpenEquiv (I := I)
        (Opens.inclusion inf_le_left x) (Xloc α (Opens.inclusion inf_le_left x)) =
      Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion inf_le_right x)
        (Xloc β (Opens.inclusion inf_le_right x))) :
    IsLCSHamiltonianVectorField φ Ω (conformalHamiltonianGluing U hcover σ Hloc hagree)
        (conformalVectorFieldGluing U hcover Xloc hXagree) ↔
      ∀ α, (Ωloc α).IsHamiltonianVectorField (Hloc α) (Xloc α) :=
  isLCSHamiltonianVectorField_conformalHamiltonianGluing U hcover σ Ωloc Hloc Xloc Ω φ hΩ hφ
    hagree _ (fun α x ↦ (conformalVectorFieldGluing_coe_mem _ _ _ _ α x).symm)
end GluedCorollaries
end OpenCoverEquivalence
end VectorFieldGluing

/-! ### Section 3: Multi-Chart Non-Vacuity Witness on `T*ℝ` (`(Fin 1 → ℝ) × (Fin 1 → ℝ)`) -/
section MultiChartWitness
private def coordQ0L : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))

/-- Explicit two-chart open cover of `T*ℝ`: `U₀ = {z | z.1 0 < 1}`, `U₁ = {z | -1 < z.1 0}`. -/
def witnessOpens : Fin 2 → Opens ((Fin 1 → ℝ) × (Fin 1 → ℝ))
  | 0 => ⟨{z | z.1 0 < 1}, isOpen_lt ((continuous_apply 0).comp continuous_fst) continuous_const⟩
  | 1 => ⟨{z | -1 < z.1 0}, isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)⟩

/-- `witnessOpens` covers `T*ℝ`. -/
theorem witnessCover (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ∃ α : Fin 2, z ∈ witnessOpens α :=
  if h : z.1 0 < 1 then ⟨0, h⟩ else ⟨1, show (-1 : ℝ) < z.1 0 by linarith⟩

/-- Local conformal factors `σ₀(q, p) = q₀` on `U₀` and `σ₁(q, p) = q₀ + 1` on `U₁`. -/
def witnessSigma : (α : Fin 2) → C^∞⟮𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)), witnessOpens α; ℝ⟯
  | 0 => ⟨fun z ↦ z.1.1 0, coordQ0L.contDiff.contMDiff.comp contMDiff_subtype_val⟩
  | 1 => ⟨fun z ↦ z.1.1 0 + 1,
      (coordQ0L.contDiff.contMDiff.comp contMDiff_subtype_val).add contMDiff_const⟩

/-- Local Hamiltonians `H₀(q, p) = e^{-q₀} p₀` on `U₀` and `H₁(q, p) = e^{-(q₀ + 1)} p₀`. -/
def witnessHloc (α : Fin 2) : C^∞⟮𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)), witnessOpens α; ℝ⟯ :=
  ⟨fun z ↦ Real.exp (-witnessSigma α z) * counterexampleH z.1,
    (Real.contDiff_exp.contMDiff.comp (witnessSigma α).contMDiff.neg).mul
      (counterexampleH.contMDiff.comp contMDiff_subtype_val)⟩

/-- Overlap compatibility for `witnessSigma` and `witnessHloc`. -/
theorem witnessHAgree (α β : Fin 2) (x : ↥(witnessOpens α ⊓ witnessOpens β)) :
    Real.exp (witnessSigma α (Opens.inclusion inf_le_left x)) * witnessHloc α
        (Opens.inclusion inf_le_left x) = Real.exp (witnessSigma β
      (Opens.inclusion inf_le_right x)) * witnessHloc β (Opens.inclusion inf_le_right x) := by
  simp [witnessHloc, counterexampleH_apply, ← mul_assoc, ← Real.exp_add]

/-- Local symplectic two-form `Ω_α = e^{-σ_α} Ω|_α` on each chart `witnessOpens α`. -/
def witnessOmegaLoc (α : Fin 2) : SmoothTwoForm 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (witnessOpens α) := expSMulEquiv 2 (witnessSigma α) (-1)
  (SmoothForm.mpullback (Subtype.val : witnessOpens α → (Fin 1 → ℝ) × (Fin 1 → ℝ))
    contMDiff_subtype_val (darbouxTwistedForm counterexampleSigma))

/-- Local Hamiltonian vector field `X_α = ξ|_{U_α}` on each chart `witnessOpens α`. -/
def witnessXloc (α : Fin 2) :
    Cₛ^∞⟮𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)); (Fin 1 → ℝ) × (Fin 1 → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) : witnessOpens α → Type _)⟯ :=
  restrictOpenVectorField (witnessOpens α) counterexampleField

/-- Overlap compatibility of `witnessXloc` on chart intersections. -/
theorem witnessXAgree (α β : Fin 2) (x : ↥(witnessOpens α ⊓ witnessOpens β)) :
    Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)))
        (Opens.inclusion inf_le_left x) (witnessXloc α (Opens.inclusion inf_le_left x)) =
      Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)))
        (Opens.inclusion inf_le_right x) (witnessXloc β (Opens.inclusion inf_le_right x)) :=
  conformalVectorFieldGluing_overlap_eq witnessOpens witnessXloc counterexampleField
    (fun _ ↦ tangentSpaceOpenEquiv_restrictOpenVectorField _ counterexampleField) α β x

/-- **Joint multi-chart non-vacuity witness on `T*ℝ`**: all open-cover LCS gluing hypotheses hold
on `{U₀, U₁}` with `σ₀ = q₀`, `σ₁ = q₀ + 1`, `φ = dq₀ ≠ 0`, `H = p₀`, and `ξ = (1, p)`. -/
theorem witness_multiChartLCSGluing_properties :
    (∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ), ∃ α : Fin 2, z ∈ witnessOpens α) ∧
    ((0, 0) ∈ witnessOpens 0 ⊓ witnessOpens 1) ∧
    ((fun _ ↦ (-2 : ℝ), 0) ∈ witnessOpens 0 ∧ (fun _ ↦ (-2 : ℝ), 0) ∉ witnessOpens 1) ∧
    ((fun _ ↦ (2 : ℝ), 0) ∈ witnessOpens 1 ∧ (fun _ ↦ (2 : ℝ), 0) ∉ witnessOpens 0) ∧
    (darbouxLeeForm counterexampleSigma ≠ 0) ∧ SmoothTwoForm.IsLocallyConformalSymplectic
      (darbouxLeeForm counterexampleSigma) (darbouxTwistedForm counterexampleSigma) ∧
    (∀ α, (witnessOmegaLoc α).IsSymplectic) ∧ (∀ α, SmoothForm.mpullback
      (Subtype.val : witnessOpens α → (Fin 1 → ℝ) × (Fin 1 → ℝ)) contMDiff_subtype_val
      (darbouxTwistedForm counterexampleSigma) = expSMulEquiv 2 (witnessSigma α) 1
        (witnessOmegaLoc α)) ∧ (∀ α, SmoothForm.mpullback (Subtype.val : witnessOpens α →
      (Fin 1 → ℝ) × (Fin 1 → ℝ)) contMDiff_subtype_val (darbouxLeeForm counterexampleSigma) =
        mextDerivₗ 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) 0 (SmoothForm.ofFunction (witnessSigma α))) ∧
    conformalHamiltonianGluing witnessOpens witnessCover witnessSigma witnessHloc witnessHAgree =
      counterexampleH ∧ conformalVectorFieldGluing witnessOpens witnessCover witnessXloc
      witnessXAgree = counterexampleField ∧ IsLCSHamiltonianVectorField
      (darbouxLeeForm counterexampleSigma) (darbouxTwistedForm counterexampleSigma)
      (conformalHamiltonianGluing witnessOpens witnessCover witnessSigma witnessHloc
        witnessHAgree)
      (conformalVectorFieldGluing witnessOpens witnessCover witnessXloc witnessXAgree) ∧
    (∀ α, (witnessOmegaLoc α).IsHamiltonianVectorField (witnessHloc α) (witnessXloc α)) := by
  have hLCS := isLocallyConformalSymplectic_darbouxTwistedForm counterexampleSigma
  have hf : ∀ q, fderiv ℝ counterexampleSigma q (Pi.single 0 1) = 1 := fun q ↦ by
    have hσ : (counterexampleSigma : (Fin 1 → ℝ) → ℝ) = ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 ↦ ℝ) 0 := funext counterexampleSigma_apply
    rw [hσ, ContinuousLinearMap.fderiv]; simp
  have hPhiNe : darbouxLeeForm counterexampleSigma ≠ 0 := fun h0 ↦ by
    have h := congrArg (·.1 (0, 0) ![(NormedSpace.fromTangentSpace (0, 0)).symm
      (fun _ ↦ (1 : ℝ), 0)]) h0; rw [darbouxLeeForm_apply] at h; simp [hf] at h
  have hΩloc (α : Fin 2) : SmoothForm.mpullback (Subtype.val : witnessOpens α →
      (Fin 1 → ℝ) × (Fin 1 → ℝ)) contMDiff_subtype_val (darbouxTwistedForm counterexampleSigma) =
      expSMulEquiv 2 (witnessSigma α) 1 (witnessOmegaLoc α) := by
    rw [witnessOmegaLoc, ← expSMulEquiv_symm (t := 1), LinearEquiv.apply_symm_apply]
  have hφloc (α : Fin 2) : SmoothForm.mpullback (Subtype.val : witnessOpens α →
      (Fin 1 → ℝ) × (Fin 1 → ℝ)) contMDiff_subtype_val (darbouxLeeForm counterexampleSigma) =
      mextDerivₗ 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) 0 (SmoothForm.ofFunction (witnessSigma α)) := by
    apply Subtype.ext; funext z; ext v
    have hv : v = ![v 0] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
    have h0 : mvfderiv 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (fun y : witnessOpens α ↦ coordQ0L y.1)
        z (v 0) = (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1 (v 0)).1 0 := by
      change mvfderiv _ (coordQ0L ∘ (Subtype.val : witnessOpens α → _)) z (v 0) = _
      rw [mvfderiv_comp_apply z coordQ0L.differentiableAt.mdifferentiableAt
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]; simp [coordQ0L]
    rw [hv, SmoothForm.mpullback_apply, darbouxLeeForm_apply,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Manifold.mfderiv_subtype_val,
      Matrix.cons_val_fin_one, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply, Finset.sum_singleton, hf, one_mul]
    fin_cases α
    · exact h0.symm
    · have hd : MDifferentiableAt _ 𝓘(ℝ, ℝ) (fun y : witnessOpens 1 ↦ coordQ0L y.1) z :=
        coordQ0L.differentiableAt.mdifferentiableAt.comp z
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      change _ = mvfderiv _ (fun y : witnessOpens 1 ↦ coordQ0L y.1 + 1) z (v 0)
      rw [mvfderiv_fun_add hd mdifferentiableAt_const, mvfderiv_const]; simpa using h0.symm
  have hSympLoc : ∀ α, (witnessOmegaLoc α).IsSymplectic := fun α ↦ by
    rw [← isLocallyConformalSymplectic_expSMulEquiv_iff (witnessSigma α), ← hΩloc α, ← hφloc α]
    refine ⟨hLCS.isClosed_leeForm.mpullback _ _, hLCS.isNondegenerate.mpullback_subtype_val _, ?_⟩
    have h0 := congrArg (SmoothForm.mpullback (Subtype.val : witnessOpens α →
      (Fin 1 → ℝ) × (Fin 1 → ℝ)) contMDiff_subtype_val) hLCS.lichnerowiczDeriv_eq_zero
    rwa [SmoothForm.lichnerowiczDerivₗ_def, map_sub, ← SmoothForm.mextDerivₗ_mpullback,
      SmoothForm.mpullback_cast, SmoothForm.mpullback_wedge,
      ← SmoothForm.lichnerowiczDerivₗ_def, map_zero] at h0
  have hHglue : conformalHamiltonianGluing witnessOpens witnessCover witnessSigma witnessHloc
      witnessHAgree = counterexampleH := by
    ext z; obtain ⟨α, hz⟩ := witnessCover z
    rw [conformalHamiltonianGluing_coe_mem _ _ _ _ _ α ⟨z, hz⟩]
    simp [witnessHloc, counterexampleH_apply, ← mul_assoc, ← Real.exp_add]
  have hXglue : conformalVectorFieldGluing witnessOpens witnessCover witnessXloc witnessXAgree =
      counterexampleField := by
    ext z; obtain ⟨α, hz⟩ := witnessCover z
    rw [conformalVectorFieldGluing_coe_mem _ _ _ _ α ⟨z, hz⟩]
    exact tangentSpaceOpenEquiv_restrictOpenVectorField (witnessOpens α) counterexampleField _
  have hLocal : ∀ α, (witnessOmegaLoc α).IsHamiltonianVectorField (witnessHloc α)
      (witnessXloc α) := by
    rw [← isLCSHamiltonianVectorField_conformalGluing witnessOpens witnessCover witnessSigma
      witnessOmegaLoc witnessHloc witnessXloc _ _ hΩloc hφloc witnessHAgree witnessXAgree,
      hHglue, hXglue]; exact counterexample_isLCSHamiltonian
  refine ⟨witnessCover, by dsimp [witnessOpens]; constructor <;> norm_num,
    by dsimp [witnessOpens]; constructor <;> norm_num,
    by dsimp [witnessOpens]; constructor <;> norm_num, hPhiNe, hLCS, hSympLoc, hΩloc, hφloc,
    hHglue, hXglue, by rw [hHglue, hXglue]; exact counterexample_isLCSHamiltonian, hLocal⟩
end MultiChartWitness
end Papers.arxiv_2403_00312
end
