module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Grabowska, Paweł Korzeb, Kuba
   Krawczyk, "Tulczyjew triple on the Atiyah algebroid with connection", arXiv:2401.01700 (v1),
   https://arxiv.org/abs/2401.01700. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01700.CanonicalFlip
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Classical Tulczyjew Triple, Dynamics, and Lie Group Reduction

Formalizes Section 2 (`main.tex` lines 139–250) and the core sign conventions of Sections 4.8–4.11
(`main.tex` lines 545–655) of Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on the Atiyah algebroid
with connection* (`arXiv:2401.01700v1`), under standard Lean axioms.

## Main declarations

* Double vector bundle projections and core operations (`\dot{+}`, `\dot{-}`) on `T(T^*M)`,
  `T^*(TM)`, and `T^*(T^*M)`.
* Tangent pairing `tangentCotangentPairing` (`⟨⟨·, ·⟩⟩`), its curve and chart-invariance laws,
  the Tulczyjew isomorphism `tulczyjewAlpha` (`α_M`), the symplectic isomorphism `tulczyjewBeta`
  (`β_M`), and the Dufour isomorphism `dufourGamma` (`γ_{TM}`) with `β_M = γ_{TM}⁻¹ ∘ α_M`,
  core-sign laws, and Lagrangian generating-function characterization.
* Companion dynamics and Lie-group Tulczyjew triple constructions are in `TulczyjewDynamics.lean`.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

/-! ### Section 1: Double-dual identification, DVB projections, and core operations -/

section DoubleDual

/-- Canonical continuous linear equivalence `V ≃L[ℝ] StrongDual ℝ (StrongDual ℝ V)` for a
finite-dimensional real normed space `V`. -/
@[expose] def strongDualDoubleDualEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃L[ℝ] StrongDual ℝ (StrongDual ℝ V) :=
  (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := V))
    (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := V)))
    |>.toContinuousLinearEquiv

@[simp] theorem strongDualDoubleDualEquiv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (v : V) (α : StrongDual ℝ V) :
    strongDualDoubleDualEquiv V v α = α v := by rfl

@[simp] theorem apply_strongDualDoubleDualEquiv_symm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Λ : StrongDual ℝ (StrongDual ℝ V)) (α : StrongDual ℝ V) :
    α ((strongDualDoubleDualEquiv V).symm Λ) = Λ α := by
  have h := DFunLike.congr_fun ((strongDualDoubleDualEquiv V).apply_symm_apply Λ) α
  simpa only [strongDualDoubleDualEquiv_apply] using h

end DoubleDual

section ClassicalManifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma cotangent_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ F HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {a b : CotangentBundle IB B} (h1 : a.1 = b.1)
    (h2 : ∀ v : F, a.2 ((tangentSpaceCastModel IB a.1).symm v) =
      b.2 ((tangentSpaceCastModel IB b.1).symm v)) : a = b := by
  rcases a with ⟨xa, fa⟩; rcases b with ⟨xb, fb⟩; cases h1
  exact TotalSpace.ext rfl (heq_of_eq <| ContinuousLinearMap.ext fun w ↦ by
    simpa using h2 (tangentSpaceCastModel IB xa w))

private lemma tangent_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ F HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {a b : TangentBundle IB B} (h1 : a.1 = b.1)
    (h2 : tangentSpaceCastModel IB a.1 a.2 = tangentSpaceCastModel IB b.1 b.2) : a = b := by
  rcases a with ⟨xa, va⟩; rcases b with ⟨xb, vb⟩; cases h1
  exact TotalSpace.ext rfl (heq_of_eq <| (tangentSpaceCastModel IB xa).injective h2)

private lemma tangentSpace_prod_split {A B HA HB : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace HA] [TopologicalSpace HB] {IA : ModelWithCorners ℝ A HA}
    {IB : ModelWithCorners ℝ B HB} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ModelProd HA HB) X] (z : X) (w : TangentSpace (IA.prod IB) z) :
    w = (tangentSpaceCastModel (IA.prod IB) z).symm
          ((tangentSpaceCastModel (IA.prod IB) z w).1, (0 : B)) +
        (tangentSpaceCastModel (IA.prod IB) z).symm
          ((0 : A), (tangentSpaceCastModel (IA.prod IB) z w).2) := by
  apply (tangentSpaceCastModel (IA.prod IB) z).injective
  rw [map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (by simp) (by simp)

private def extChartCurve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ F HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (x : B) (v : TangentSpace IB x) (t : ℝ) : B :=
  (extChartAt IB x).symm (extChartAt IB x x + t • tangentSpaceCastModel IB x v)

private lemma hasMFDerivAt_extChartAt_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ F HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B] [IB.Boundaryless]
    (x : B) (v : TangentSpace IB x) :
    extChartCurve IB x v 0 = x ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) IB (extChartCurve IB x v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  refine ⟨by simp [extChartCurve], ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
      (fun t : ℝ ↦ extChartAt IB x x + t • tangentSpaceCastModel IB x v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCastModel IB x v)) :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (tangentSpaceCastModel IB x v)
      |>.const_add (extChartAt IB x x)).congr_deriv (one_smul ℝ _)).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, F) IB (extChartAt IB x).symm (extChartAt IB x x)
      (tangentSpaceCastModel IB x).symm.toContinuousLinearMap := by
    have hm := mdifferentiableWithinAt_extChartAt_symm (I := IB) (mem_extChartAt_target x)
    rw [ModelWithCorners.range_eq_univ IB, mdifferentiableWithinAt_univ] at hm
    have hinv := TangentBundle.symmL_trivializationAt (I := IB) (mem_chart_source HB x)
    rw [ModelWithCorners.range_eq_univ IB, mfderivWithin_univ] at hinv
    have hEq : mfderiv 𝓘(ℝ, F) IB (extChartAt IB x).symm (extChartAt IB x x) =
        (tangentSpaceCastModel IB x).symm.toContinuousLinearMap := by
      rw [← hinv]; ext u; exact TauCeti.Manifold.symmL_trivializationAt_self x u
    exact hEq ▸ hm.hasMFDerivAt
  have h2' : HasMFDerivAt 𝓘(ℝ, F) IB (extChartAt IB x).symm
      (extChartAt IB x x + (0 : ℝ) • tangentSpaceCastModel IB x v)
      (tangentSpaceCastModel IB x).symm.toContinuousLinearMap := by rwa [zero_smul, add_zero]
  have hEq : (tangentSpaceCastModel IB x).symm.toContinuousLinearMap ∘SL
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCastModel IB x v)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight v := by ext; simp
  exact hEq ▸ (h2'.comp (0 : ℝ) h1)

private lemma hasDerivAt_extChartAt_snd {F₁ F₂ H₁ H₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ F₁ H₁}
    {I₂ : ModelWithCorners ℝ F₂ H₂} {B : Type*} [TopologicalSpace B]
    [ChartedSpace (ModelProd H₁ H₂) B] [IsManifold (I₁.prod I₂) 1 B]
    {z₀ : TangentBundle (I₁.prod I₂) B} {z : B} {v : TangentSpace (I₁.prod I₂) z}
    {γ : ℝ → B} (hγ0 : γ 0 = z)
    (hγd : HasMFDerivAt 𝓘(ℝ, ℝ) (I₁.prod I₂) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hsrc : γ 0 ∈ (extChartAt (I₁.prod I₂) z₀.1).source) :
    HasDerivAt (fun t ↦ (extChartAt (I₁.prod I₂) z₀.1 (γ t)).2)
      (extChartAt (I₁.prod I₂).tangent z₀ ⟨z, v⟩).2.2 0 := by
  subst hγ0
  have hsrc' : γ 0 ∈ (chartAt (ModelProd H₁ H₂) z₀.1).source := by
    rwa [← extChartAt_source (I₁.prod I₂)]
  have h2 := ((ContinuousLinearMap.snd ℝ F₁ F₂).hasFDerivAt.comp (0 : ℝ)
    ((mdifferentiableAt_extChartAt (I := I₁.prod I₂) (x := z₀.1)
      hsrc').hasMFDerivAt.comp (0 : ℝ) hγd).hasFDerivAt).hasDerivAt
  have htc : (extChartAt (I₁.prod I₂).tangent z₀ ⟨γ 0, v⟩).2.2 =
      (mfderiv (I₁.prod I₂) 𝓘(ℝ, F₁ × F₂) (extChartAt (I₁.prod I₂) z₀.1) (γ 0) v).2 := by
    rw [TauCeti.Manifold.extChartAt_totalSpace_apply_snd,
      ← (trivializationAt (F₁ × F₂) (TangentSpace (I₁.prod I₂))
          z₀.proj).continuousLinearMapAt_apply_of_mem (R := ℝ) hsrc',
      TangentBundle.continuousLinearMapAt_trivializationAt (I := I₁.prod I₂) hsrc']; rfl
  rw [htc]; refine h2.congr_deriv ?_
  change (mfderiv (I₁.prod I₂) 𝓘(ℝ, F₁ × F₂) (extChartAt (I₁.prod I₂) z₀.1) (γ 0) ((1 : ℝ) • v)).2 =
    _
  rw [one_smul]

section LevelOne

variable [IsManifold I 1 M]
variable
  (φ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))
  (ψ : CotangentBundle I.tangent (TangentBundle I M))
  (θ : CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))

/-- Primary bundle projection `τ_{T^*M} : T(T^*M) → T^*M`. -/
@[expose] def tauTStarM : CotangentBundle I M := φ.1
@[simp] theorem tauTStarM_apply : tauTStarM I φ = φ.1 := by rfl
/-- Primary bundle projection `π_{TM} : T^*(TM) → TM`. -/
@[expose] def piTM : TangentBundle I M := ψ.1
@[simp] theorem piTM_apply : piTM I ψ = ψ.1 := by rfl
/-- Primary bundle projection `π_{T^*M} : T^*(T^*M) → T^*M`. -/
@[expose] def piTStarM : CotangentBundle I M := θ.1
@[simp] theorem piTStarM_apply : piTStarM I θ = θ.1 := by rfl

private theorem mfderiv_cotangentBundle_proj (z : CotangentBundle I M) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (Bundle.TotalSpace.proj : CotangentBundle I M → M) z =
      ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ) := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 0)
  exact Bundle.mfderiv_proj (IB := I) (F := E →L[ℝ] ℝ) (V := fun x ↦ TangentSpace I x →L[ℝ] ℝ) z

private theorem mfderiv_tangentBundle_proj_local (z : TangentBundle I M) :
    mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) z =
      ContinuousLinearMap.fst ℝ E E := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := 0)
  exact Bundle.mfderiv_proj (IB := I) (F := E) (V := TangentSpace I) z

/-- Secondary bundle projection `Tπ_M : T(T^*M) → TM`. -/
@[expose] def tangentPiM : TangentBundle I M :=
  tangentMap (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I Bundle.TotalSpace.proj φ
@[simp] theorem tangentPiM_proj : (tangentPiM I φ).1 = φ.1.1 := by rfl
@[simp] theorem tangentPiM_snd :
    tangentSpaceCastModel I (tangentPiM I φ).1 (tangentPiM I φ).2 =
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1 := by
  change (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (Bundle.TotalSpace.proj : CotangentBundle I M → M) φ.1 φ.2 : E) = φ.2.1
  rw [mfderiv_cotangentBundle_proj]; rfl
theorem tangentPiM_apply :
    tangentPiM I φ = ⟨φ.1.1, (tangentSpaceCastModel I φ.1.1).symm
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1⟩ :=
  tangent_ext rfl (by rw [tangentPiM_snd, ContinuousLinearEquiv.apply_symm_apply])

/-- Secondary bundle projection `ξ_{T^*M} : T^*(TM) → T^*M`, defined intrinsically by pairing
with vertical lifts. -/
@[expose] def xiTStarM : CotangentBundle I M :=
  ⟨ψ.1.1, ψ.2.comp ((tangentSpaceCastModel I.tangent ψ.1).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ E E).comp (tangentSpaceCastModel I ψ.1.1).toContinuousLinearMap))⟩
@[simp] theorem xiTStarM_proj : (xiTStarM I ψ).1 = ψ.1.1 := by rfl
@[simp] theorem xiTStarM_snd_apply (v : TangentSpace I (xiTStarM I ψ).1) :
    (xiTStarM I ψ).2 v = ψ.2 (verticalLiftVec I ψ.1.2 v) := by
  change ψ.2 ((tangentSpaceCastModel I.tangent ψ.1).symm ((0 : E), tangentSpaceCastModel I ψ.1.1 v))
    = _
  congr 1
theorem xiTStarM_snd_apply_symm (v : E) :
    (xiTStarM I ψ).2 ((tangentSpaceCastModel I (xiTStarM I ψ).1).symm v) =
      ψ.2 ((tangentSpaceCastModel I.tangent ψ.1).symm (0, v)) := by
  change ψ.2 ((tangentSpaceCastModel I.tangent ψ.1).symm
    (0, tangentSpaceCastModel I ψ.1.1 ((tangentSpaceCastModel I ψ.1.1).symm v))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Secondary bundle projection `ξ_{TM} : T^*(T^*M) → TM` over a finite-dimensional model space,
defined via evaluation on vertical lifts of covectors. -/
@[expose] def xiTM [FiniteDimensional ℝ E] : TangentBundle I M :=
  ⟨θ.1.1, (tangentSpaceCastModel I θ.1.1).symm ((strongDualDoubleDualEquiv E).symm
    (θ.2.comp ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)))))⟩
@[simp] theorem xiTM_proj [FiniteDimensional ℝ E] : (xiTM I θ).1 = θ.1.1 := by rfl
@[simp] theorem apply_xiTM_snd [FiniteDimensional ℝ E] (η : E →L[ℝ] ℝ) :
    η (tangentSpaceCastModel I (xiTM I θ).1 (xiTM I θ).2) =
      θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm ((0 : E), η)) := by
  change η (tangentSpaceCastModel I θ.1.1 ((tangentSpaceCastModel I θ.1.1).symm
    ((strongDualDoubleDualEquiv E).symm _))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, apply_strongDualDoubleDualEquiv_symm]; rfl

/-! #### Core operations on `T^*(TM)`, `T^*(T^*M)`, and `T(T^*M)` -/

/-- Core addition `ψ ˙+ η` on `T^*(TM)`, adding `η ∘ dτ_M` in the fiber. -/
@[expose] def cotangentTangentCoreAdd (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    CotangentBundle I.tangent (TangentBundle I M) :=
  ⟨ψ.1, ψ.2 + η.comp (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) ψ.1)⟩
/-- Core subtraction `ψ ˙- η` on `T^*(TM)`. -/
@[expose] def cotangentTangentCoreSub (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    CotangentBundle I.tangent (TangentBundle I M) := cotangentTangentCoreAdd I ψ (-η)
theorem cotangentTangentCoreSub_def (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    cotangentTangentCoreSub I ψ η = cotangentTangentCoreAdd I ψ (-η) := by rfl
@[simp] theorem cotangentTangentCoreAdd_proj (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    (cotangentTangentCoreAdd I ψ η).1 = ψ.1 := by rfl
@[simp] theorem cotangentTangentCoreSub_proj (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    (cotangentTangentCoreSub I ψ η).1 = ψ.1 := by rfl
@[simp] theorem cotangentTangentCoreAdd_snd_apply (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ)
    (w : TangentSpace I.tangent (cotangentTangentCoreAdd I ψ η).1) :
    (cotangentTangentCoreAdd I ψ η).2 w =
      ψ.2 w + η (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) ψ.1 w) :=
  by rfl
@[simp] theorem cotangentTangentCoreSub_snd_apply (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ)
    (w : TangentSpace I.tangent (cotangentTangentCoreSub I ψ η).1) :
    (cotangentTangentCoreSub I ψ η).2 w =
      ψ.2 w - η (mfderiv I.tangent I (Bundle.TotalSpace.proj : TangentBundle I M → M) ψ.1 w) := by
  change ψ.2 _ + (-η) _ = _; rw [neg_apply, sub_eq_add_neg]; rfl
@[simp] theorem cotangentTangentCoreAdd_zero : cotangentTangentCoreAdd I ψ 0 = ψ :=
  cotangent_ext rfl fun _ ↦ by dsimp only [cotangentTangentCoreAdd]; simp; rfl
@[simp] theorem cotangentTangentCoreSub_zero : cotangentTangentCoreSub I ψ 0 = ψ := by
  simp [cotangentTangentCoreSub]
theorem cotangentTangentCoreAdd_add (η₁ η₂ : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    cotangentTangentCoreAdd I (cotangentTangentCoreAdd I ψ η₁) η₂ =
      cotangentTangentCoreAdd I ψ (η₁ + η₂) :=
  cotangent_ext rfl fun _ ↦ by dsimp only [cotangentTangentCoreAdd]; simp [add_assoc]; rfl
@[simp] theorem cotangentTangentCoreSub_add_cancel (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    cotangentTangentCoreSub I (cotangentTangentCoreAdd I ψ η) η = ψ :=
  cotangent_ext rfl fun _ ↦ by
    dsimp only [cotangentTangentCoreSub, cotangentTangentCoreAdd]; simp; rfl
@[simp] theorem cotangentTangentCoreAdd_sub_cancel (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    cotangentTangentCoreAdd I (cotangentTangentCoreSub I ψ η) η = ψ :=
  cotangent_ext rfl fun _ ↦ by
    dsimp only [cotangentTangentCoreSub, cotangentTangentCoreAdd]; simp; rfl
theorem piTM_cotangentTangentCoreAdd (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    piTM I (cotangentTangentCoreAdd I ψ η) = piTM I ψ := by rfl
theorem piTM_cotangentTangentCoreSub (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    piTM I (cotangentTangentCoreSub I ψ η) = piTM I ψ := by rfl
@[simp] theorem xiTStarM_cotangentTangentCoreAdd (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    xiTStarM I (cotangentTangentCoreAdd I ψ η) = xiTStarM I ψ :=
  cotangent_ext rfl fun v ↦ by
    rw [xiTStarM_snd_apply_symm, xiTStarM_snd_apply_symm]; dsimp only [cotangentTangentCoreAdd]
    change ψ.2 _ + η (mfderiv I.tangent I Bundle.TotalSpace.proj ψ.1
      ((tangentSpaceCastModel I.tangent ψ.1).symm (0, v))) = _
    rw [mfderiv_tangentBundle_proj_local]; change ψ.2 _ + η (0 : TangentSpace I ψ.1.1) = _
    rw [map_zero, add_zero]; rfl
@[simp] theorem xiTStarM_cotangentTangentCoreSub (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    xiTStarM I (cotangentTangentCoreSub I ψ η) = xiTStarM I ψ :=
  xiTStarM_cotangentTangentCoreAdd I ψ (-η)

/-- Core addition `θ ˙+ η` on `T^*(T^*M)`, adding `η ∘ dπ_M` in the fiber. -/
@[expose] def cotangentCotangentCoreAdd (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  ⟨θ.1, θ.2 + η.comp (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
    (Bundle.TotalSpace.proj : CotangentBundle I M → M) θ.1)⟩
/-- Core subtraction `θ ˙- η` on `T^*(T^*M)`. -/
@[expose] def cotangentCotangentCoreSub (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  cotangentCotangentCoreAdd I θ (-η)
theorem cotangentCotangentCoreSub_def (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    cotangentCotangentCoreSub I θ η = cotangentCotangentCoreAdd I θ (-η) := by rfl
@[simp] theorem cotangentCotangentCoreAdd_proj (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    (cotangentCotangentCoreAdd I θ η).1 = θ.1 := by rfl
@[simp] theorem cotangentCotangentCoreSub_proj (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    (cotangentCotangentCoreSub I θ η).1 = θ.1 := by rfl
@[simp] theorem cotangentCotangentCoreAdd_snd_apply (η : TangentSpace I θ.1.1 →L[ℝ] ℝ)
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentCotangentCoreAdd I θ η).1) :
    (cotangentCotangentCoreAdd I θ η).2 w =
      θ.2 w + η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (Bundle.TotalSpace.proj : CotangentBundle I M → M) θ.1 w) := by rfl
@[simp] theorem cotangentCotangentCoreSub_snd_apply (η : TangentSpace I θ.1.1 →L[ℝ] ℝ)
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (cotangentCotangentCoreSub I θ η).1) :
    (cotangentCotangentCoreSub I θ η).2 w =
      θ.2 w - η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (Bundle.TotalSpace.proj : CotangentBundle I M → M) θ.1 w) := by
  change θ.2 _ + (-η) _ = _; rw [neg_apply, sub_eq_add_neg]; rfl
@[simp] theorem cotangentCotangentCoreAdd_zero : cotangentCotangentCoreAdd I θ 0 = θ :=
  cotangent_ext rfl fun _ ↦ by dsimp only [cotangentCotangentCoreAdd]; simp; rfl
@[simp] theorem cotangentCotangentCoreSub_zero : cotangentCotangentCoreSub I θ 0 = θ := by
  simp [cotangentCotangentCoreSub]
theorem cotangentCotangentCoreAdd_add (η₁ η₂ : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    cotangentCotangentCoreAdd I (cotangentCotangentCoreAdd I θ η₁) η₂ =
      cotangentCotangentCoreAdd I θ (η₁ + η₂) :=
  cotangent_ext rfl fun _ ↦ by dsimp only [cotangentCotangentCoreAdd]; simp [add_assoc]; rfl
@[simp] theorem cotangentCotangentCoreSub_add_cancel (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    cotangentCotangentCoreSub I (cotangentCotangentCoreAdd I θ η) η = θ :=
  cotangent_ext rfl fun _ ↦ by
    dsimp only [cotangentCotangentCoreSub, cotangentCotangentCoreAdd]; simp; rfl
@[simp] theorem cotangentCotangentCoreAdd_sub_cancel (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    cotangentCotangentCoreAdd I (cotangentCotangentCoreSub I θ η) η = θ :=
  cotangent_ext rfl fun _ ↦ by
    dsimp only [cotangentCotangentCoreSub, cotangentCotangentCoreAdd]; simp; rfl
theorem piTStarM_cotangentCotangentCoreAdd (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    piTStarM I (cotangentCotangentCoreAdd I θ η) = piTStarM I θ := by rfl
theorem piTStarM_cotangentCotangentCoreSub (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    piTStarM I (cotangentCotangentCoreSub I θ η) = piTStarM I θ := by rfl
@[simp] theorem xiTM_cotangentCotangentCoreAdd [FiniteDimensional ℝ E]
    (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    xiTM I (cotangentCotangentCoreAdd I θ η) = xiTM I θ :=
  tangent_ext rfl <| (strongDualDoubleDualEquiv E).injective <| by
    ext ξ; rw [strongDualDoubleDualEquiv_apply, strongDualDoubleDualEquiv_apply,
      apply_xiTM_snd, apply_xiTM_snd]; dsimp only [cotangentCotangentCoreAdd]
    change θ.2 _ + η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I Bundle.TotalSpace.proj θ.1
      ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm (0, ξ))) = _
    rw [mfderiv_cotangentBundle_proj]; change θ.2 _ + η (0 : TangentSpace I θ.1.1) = _; simp; rfl
@[simp] theorem xiTM_cotangentCotangentCoreSub [FiniteDimensional ℝ E]
    (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    xiTM I (cotangentCotangentCoreSub I θ η) = xiTM I θ :=
  xiTM_cotangentCotangentCoreAdd I θ (-η)

/-- Core addition `φ ˙+ η` on `T(T^*M)`, shifting by the vertical lift `(0, η)`. -/
@[expose] def tangentCotangentCoreAdd (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  ⟨φ.1, (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm
    (φ.2.1, φ.2.2 + η.comp (tangentSpaceCastModel I φ.1.1).symm.toContinuousLinearMap)⟩
/-- Core subtraction `φ ˙- η` on `T(T^*M)`. -/
@[expose] def tangentCotangentCoreSub (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  tangentCotangentCoreAdd I φ (-η)
theorem tangentCotangentCoreSub_def (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tangentCotangentCoreSub I φ η = tangentCotangentCoreAdd I φ (-η) := by rfl
@[simp] theorem tangentCotangentCoreAdd_proj (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    (tangentCotangentCoreAdd I φ η).1 = φ.1 := by rfl
@[simp] theorem tangentCotangentCoreSub_proj (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    (tangentCotangentCoreSub I φ η).1 = φ.1 := by rfl
@[simp] theorem tangentCotangentCoreAdd_snd_fst (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tangentCotangentCoreAdd I φ η).1
      (tangentCotangentCoreAdd I φ η).2).1 =
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1 := by rfl
@[simp] theorem tangentCotangentCoreAdd_snd_snd (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tangentCotangentCoreAdd I φ η).1
      (tangentCotangentCoreAdd I φ η).2).2 =
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 +
      η.comp (tangentSpaceCastModel I φ.1.1).symm.toContinuousLinearMap := by rfl
@[simp] theorem tangentCotangentCoreSub_snd_fst (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tangentCotangentCoreSub I φ η).1
      (tangentCotangentCoreSub I φ η).2).1 =
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1 := by rfl
@[simp] theorem tangentCotangentCoreSub_snd_snd (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tangentCotangentCoreSub I φ η).1
      (tangentCotangentCoreSub I φ η).2).2 =
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 -
      η.comp (tangentSpaceCastModel I φ.1.1).symm.toContinuousLinearMap := by
  change φ.2.2 + (-η).comp _ = _; ext v; simp [sub_eq_add_neg]; rfl
@[simp] theorem tangentCotangentCoreAdd_zero : tangentCotangentCoreAdd I φ 0 = φ :=
  tangent_ext rfl <| Prod.ext rfl (by ext v; simp [tangentCotangentCoreAdd_snd_snd])
@[simp] theorem tangentCotangentCoreSub_zero : tangentCotangentCoreSub I φ 0 = φ := by
  simp [tangentCotangentCoreSub]
theorem tangentCotangentCoreAdd_add (η₁ η₂ : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tangentCotangentCoreAdd I (tangentCotangentCoreAdd I φ η₁) η₂ =
      tangentCotangentCoreAdd I φ (η₁ + η₂) :=
  tangent_ext rfl <| Prod.ext rfl (by
    ext v; change (φ.2.2 v + η₁ v) + η₂ v = φ.2.2 v + (η₁ v + η₂ v); ring)
@[simp] theorem tangentCotangentCoreSub_add_cancel (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tangentCotangentCoreSub I (tangentCotangentCoreAdd I φ η) η = φ :=
  tangent_ext rfl <| Prod.ext rfl (by
    ext v; change (φ.2.2 v + η v) + -(η v) = φ.2.2 v; ring)
@[simp] theorem tangentCotangentCoreAdd_sub_cancel (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tangentCotangentCoreAdd I (tangentCotangentCoreSub I φ η) η = φ :=
  tangent_ext rfl <| Prod.ext rfl (by
    ext v; change (φ.2.2 v + -(η v)) + η v = φ.2.2 v; ring)
theorem tauTStarM_tangentCotangentCoreAdd (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tauTStarM I (tangentCotangentCoreAdd I φ η) = tauTStarM I φ := by rfl
theorem tauTStarM_tangentCotangentCoreSub (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tauTStarM I (tangentCotangentCoreSub I φ η) = tauTStarM I φ := by rfl
@[simp] theorem tangentPiM_tangentCotangentCoreAdd (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tangentPiM I (tangentCotangentCoreAdd I φ η) = tangentPiM I φ := by
  rw [tangentPiM_apply, tangentPiM_apply]; rfl
@[simp] theorem tangentPiM_tangentCotangentCoreSub (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tangentPiM I (tangentCotangentCoreSub I φ η) = tangentPiM I φ :=
  tangentPiM_tangentCotangentCoreAdd I φ (-η)

/-- Core addition on `T(T^*M)` coincides with adding `bundleVerticalLift` in the fiber. -/
theorem tangentCotangentCoreAdd_eq_add_bundleVerticalLift (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) _ (tangentCotangentCoreAdd I φ η).2 =
      tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2 +
        tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) _
          (bundleVerticalLift (E →L[ℝ] ℝ)
            (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) I φ.1.2 η).2 := by
  change (φ.2.1, φ.2.2 + _) = (φ.2.1, φ.2.2) +
    ((0 : E), (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      φ.1.1).continuousLinearMapAt ℝ φ.1.1 η)
  refine Prod.ext (add_zero _).symm ?_; ext v
  change φ.2.2 v + η ((tangentSpaceCastModel I φ.1.1).symm v) =
    φ.2.2 v + ((trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      φ.1.1).continuousLinearMapAt ℝ φ.1.1 η) v
  congr 1
  rw [(trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      φ.1.1).continuousLinearMapAt_apply_of_mem (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _) η,
    ← TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := I) (F := E →L[ℝ] ℝ)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) φ.1 ⟨φ.1.1, η⟩,
    TauCeti.CotangentBundle.extChartAt_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Manifold.symmL_trivializationAt_self]; rfl

/-! ### Section 2: Tangent pairing `⟨⟨·, ·⟩⟩`, `α_M`, `β_M`, and `γ_{TM}` -/

/-- Tangent pairing `⟨⟨φ, w⟩⟩` of `φ ∈ T(T^*M)` and `w ∈ T(TM)` over a common tangent vector
`Tπ_M(φ) = Tτ_M(w)`, given in preferred charts by `ṗ(u) + p(u̇)`. -/
@[expose] def tangentCotangentPairing (w : TangentBundle I.tangent (TangentBundle I M)) : ℝ :=
  φ.2.2 (tangentSpaceCastModel I w.1.1 w.1.2) +
    φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm w.2.2)

@[simp] theorem tangentCotangentPairing_apply (w : TangentBundle I.tangent (TangentBundle I M)) :
    tangentCotangentPairing I φ w =
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2
          (tangentSpaceCastModel I w.1.1 w.1.2) +
        φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm
          (tangentSpaceCastModel I.tangent w.1 w.2).2) := by rfl

private lemma cotangent_pair_eq_triv {x₀ x₁ x₂ : M} (hx : x₁ = x₂)
    (α : TangentSpace I x₁ →L[ℝ] ℝ) (u : TangentSpace I x₂)
    (hmem : x₂ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    α (hx.symm ▸ u) = α ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x₁
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₂ u)) := by
  subst hx; rw [(trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hmem]

/-- Curve characterization of `tangentCotangentPairing`: `⟨⟨φ, w⟩⟩ = d/dt|_{t=0} ⟨γ_φ(t), γ_w(t)⟩`
for any curves `γ_φ, γ_w` with the same base curve in `M` representing `φ, w`. -/
theorem hasDerivAt_tangentCotangentPairing (w : TangentBundle I.tangent (TangentBundle I M))
    (γ_φ : ℝ → CotangentBundle I M) (γ_w : ℝ → TangentBundle I M)
    (hbase : ∀ t, (γ_φ t).1 = (γ_w t).1) (hφ0 : γ_φ 0 = φ.1) (hw0 : γ_w 0 = w.1)
    (hdφ : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) γ_φ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight φ.2))
    (hdw : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ_w 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w.2)) :
    HasDerivAt (fun t ↦ (γ_φ t).2 ((hbase t).symm ▸ (γ_w t).2))
      (tangentCotangentPairing I φ w) 0 := by
  have hdφ' := (TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff
    (IB := I) (F := E →L[ℝ] ℝ) (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).1 hdφ
  have hdw' := (TauCeti.Manifold.hasMFDerivAt_totalSpace_curve_iff
    (IB := I) (F := E) (V := TangentSpace I)).1 hdw
  let A : ℝ → E →L[ℝ] ℝ := fun t ↦
    (trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) (γ_φ 0).1 (γ_φ t)).2
  let U : ℝ → E := fun t ↦ (trivializationAt E (TangentSpace I) (γ_w 0).1 (γ_w t)).2
  have hAU : HasDerivAt (fun t ↦ A t (U t)) (tangentCotangentPairing I φ w) 0 := by
    refine (hdφ'.2.2.clm_apply hdw'.2.2).congr_deriv ?_
    have hU0 : U 0 = tangentSpaceCastModel I w.1.1 w.1.2 := by
      dsimp only [U]
      rw [hw0, ← (trivializationAt E (TangentSpace I) w.1.1).continuousLinearMapAt_apply_of_mem
        (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt _ _ _),
        TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
    have hA0 : A 0 (tangentSpaceCastModel I.tangent w.1 w.2).2 =
        φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm
          (tangentSpaceCastModel I.tangent w.1 w.2).2) := by
      dsimp only [A]; rw [hφ0, ← TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := I)
        (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) φ.1 φ.1,
        TauCeti.CotangentBundle.extChartAt_apply, ContinuousLinearMap.comp_apply,
        TauCeti.Manifold.symmL_trivializationAt_self]; rfl
    change (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 (U 0) +
      A 0 (tangentSpaceCastModel I.tangent w.1 w.2).2 = _
    rw [hU0, hA0, tangentCotangentPairing_apply]
  refine hAU.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ),
      (γ_w t).1 ∈ (trivializationAt E (TangentSpace I) (γ_w 0).1).baseSet :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hdw'.1).preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ_w 0).1).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hmem] with t ht
  dsimp only [A, U]
  rw [← TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) (γ_φ 0) (γ_φ t),
    TauCeti.CotangentBundle.extChartAt_apply,
    ← (trivializationAt E (TangentSpace I) (γ_w 0).1).continuousLinearMapAt_apply_of_mem
      (R := ℝ) ht (γ_w t).2, ContinuousLinearMap.comp_apply, hbase 0]
  exact cotangent_pair_eq_triv I (hbase t) (γ_φ t).2 (γ_w t).2 ht

/-- **Tulczyjew isomorphism** `α_M : T(T^*M) → T^*(TM)`, uniquely characterized by
`⟨α_M(φ), v⟩ = ⟨⟨φ, κ_M(v)⟩⟩`. -/
@[expose] def tulczyjewAlpha : CotangentBundle I.tangent (TangentBundle I M) :=
  ⟨tangentPiM I φ,
    (φ.2.2.comp (ContinuousLinearMap.fst ℝ E E) +
      (φ.1.2.comp (tangentSpaceCastModel I φ.1.1).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ E E)).comp
      (tangentSpaceCastModel I.tangent (tangentPiM I φ)).toContinuousLinearMap⟩
@[simp] theorem tulczyjewAlpha_proj : (tulczyjewAlpha I φ).1 = tangentPiM I φ := by rfl
@[simp] theorem tulczyjewAlpha_snd_apply (w : TangentSpace I.tangent (tulczyjewAlpha I φ).1) :
    (tulczyjewAlpha I φ).2 w =
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2
          (tangentSpaceCastModel I.tangent (tulczyjewAlpha I φ).1 w).1 +
        φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm
          (tangentSpaceCastModel I.tangent (tulczyjewAlpha I φ).1 w).2) := by rfl
theorem piTM_tulczyjewAlpha : piTM I (tulczyjewAlpha I φ) = tangentPiM I φ := by rfl
@[simp] theorem xiTStarM_tulczyjewAlpha : xiTStarM I (tulczyjewAlpha I φ) = tauTStarM I φ :=
  cotangent_ext rfl fun v ↦ by
    rw [xiTStarM_snd_apply_symm, tulczyjewAlpha_snd_apply, ContinuousLinearEquiv.apply_symm_apply]
    change (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2 (0 : E) +
      φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm v) = _
    rw [map_zero, zero_add]; rfl

/-- Defining pairing identity of `α_M`: `⟨α_M(φ), v⟩ = ⟨⟨φ, κ_M(v)⟩⟩`. -/
theorem tulczyjewAlpha_pairing (w : TangentSpace I.tangent (tulczyjewAlpha I φ).1) :
    (tulczyjewAlpha I φ).2 w =
      tangentCotangentPairing I φ (canonicalFlip I ⟨(tulczyjewAlpha I φ).1, w⟩) := by
  rw [tulczyjewAlpha_snd_apply, tangentCotangentPairing_apply]
  have h1 : tangentSpaceCastModel I (canonicalFlip I ⟨(tulczyjewAlpha I φ).1, w⟩).1.1
      (canonicalFlip I ⟨(tulczyjewAlpha I φ).1, w⟩).1.2 =
      (tangentSpaceCastModel I.tangent (tulczyjewAlpha I φ).1 w).1 := by
    rw [canonicalFlip_proj_proj, canonicalFlip_proj_snd, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [h1]; congr 2; exact (canonicalFlip_snd_snd I ⟨(tulczyjewAlpha I φ).1, w⟩).symm

/-- Uniqueness characterization of `α_M`. -/
theorem eq_tulczyjewAlpha_iff :
    ψ = tulczyjewAlpha I φ ↔
      piTM I ψ = tangentPiM I φ ∧
        ∀ w : TangentSpace I.tangent ψ.1,
          ψ.2 w = tangentCotangentPairing I φ (canonicalFlip I ⟨ψ.1, w⟩) := by
  constructor
  · rintro rfl; exact ⟨rfl, fun w ↦ tulczyjewAlpha_pairing I φ w⟩
  · rintro ⟨h, hw⟩; rcases ψ with ⟨z, Ψ⟩; have hz : z = tangentPiM I φ := h; subst hz
    exact cotangent_ext rfl fun v ↦ (hw _).trans (tulczyjewAlpha_pairing I φ _).symm

/-- Explicit inverse `α_M⁻¹ : T^*(TM) → T(T^*M)` of the Tulczyjew isomorphism. -/
@[expose] def tulczyjewAlphaInv : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  ⟨xiTStarM I ψ, (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (xiTStarM I ψ)).symm
    (tangentSpaceCastModel I ψ.1.1 ψ.1.2,
      ψ.2.comp ((tangentSpaceCastModel I.tangent ψ.1).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E E)))⟩
@[simp] theorem tulczyjewAlphaInv_proj : (tulczyjewAlphaInv I ψ).1 = xiTStarM I ψ := by rfl
@[simp] theorem tulczyjewAlphaInv_snd_fst :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewAlphaInv I ψ).1
      (tulczyjewAlphaInv I ψ).2).1 = tangentSpaceCastModel I ψ.1.1 ψ.1.2 := by rfl
@[simp] theorem tulczyjewAlphaInv_snd_snd (v : E) :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewAlphaInv I ψ).1
      (tulczyjewAlphaInv I ψ).2).2 v =
      ψ.2 ((tangentSpaceCastModel I.tangent ψ.1).symm (v, (0 : E))) := by rfl
theorem tauTStarM_tulczyjewAlphaInv : tauTStarM I (tulczyjewAlphaInv I ψ) = xiTStarM I ψ :=
  by rfl
@[simp] theorem tangentPiM_tulczyjewAlphaInv : tangentPiM I (tulczyjewAlphaInv I ψ) = piTM I ψ :=
  tangent_ext rfl (by rw [tangentPiM_snd, tulczyjewAlphaInv_snd_fst, piTM_apply])
@[simp] theorem tulczyjewAlpha_left_inv : tulczyjewAlphaInv I (tulczyjewAlpha I φ) = φ :=
  tangent_ext (xiTStarM_tulczyjewAlpha I φ) <| Prod.ext
    (by rw [tulczyjewAlphaInv_snd_fst, tulczyjewAlpha_proj, tangentPiM_snd])
    (by ext v; rw [tulczyjewAlphaInv_snd_snd, tulczyjewAlpha_snd_apply,
          ContinuousLinearEquiv.apply_symm_apply]; simp)
@[simp] theorem tulczyjewAlpha_right_inv : tulczyjewAlpha I (tulczyjewAlphaInv I ψ) = ψ :=
  cotangent_ext (tangentPiM_tulczyjewAlphaInv I ψ) fun v ↦ by
    rw [tulczyjewAlpha_snd_apply, ContinuousLinearEquiv.apply_symm_apply, tulczyjewAlphaInv_snd_snd]
    change ψ.2 _ + (xiTStarM I ψ).2 ((tangentSpaceCastModel I (xiTStarM I ψ).1).symm v.2) = _
    rw [xiTStarM_snd_apply_symm, ← map_add, ← map_add]; congr 2; exact Prod.ext (by simp) (by simp)

/-- The Tulczyjew isomorphism `α_M : T(T^*M) ≃ T^*(TM)` as an equivalence. -/
@[expose] def tulczyjewAlphaEquiv :
    TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ≃
      CotangentBundle I.tangent (TangentBundle I M) where
  toFun := tulczyjewAlpha I; invFun := tulczyjewAlphaInv I
  left_inv := tulczyjewAlpha_left_inv I; right_inv := tulczyjewAlpha_right_inv I
@[simp] theorem tulczyjewAlphaEquiv_apply : tulczyjewAlphaEquiv I φ = tulczyjewAlpha I φ := by rfl
@[simp] theorem tulczyjewAlphaEquiv_symm_apply :
    (tulczyjewAlphaEquiv I).symm ψ = tulczyjewAlphaInv I ψ := by rfl

/-- Core sign preservation of `α_M`: `α_M(φ ˙+ η) = α_M(φ) ˙+ η`. -/
@[simp] theorem tulczyjewAlpha_coreAdd (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tulczyjewAlpha I (tangentCotangentCoreAdd I φ η) =
      cotangentTangentCoreAdd I (tulczyjewAlpha I φ) η :=
  cotangent_ext (tangentPiM_tangentCotangentCoreAdd I φ η) fun v ↦ by
    dsimp only [tulczyjewAlpha, tangentCotangentCoreAdd, cotangentTangentCoreAdd]
    change (φ.2.2 v.1 + η ((tangentSpaceCastModel I φ.1.1).symm v.1)) +
        φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm v.2) =
      (φ.2.2 v.1 + φ.1.2 ((tangentSpaceCastModel I φ.1.1).symm v.2)) +
        η (mfderiv I.tangent I Bundle.TotalSpace.proj (tangentPiM I φ)
          ((tangentSpaceCastModel I.tangent (tangentPiM I φ)).symm v))
    rw [mfderiv_tangentBundle_proj_local]; change (φ.2.2 v.1 + η v.1) + _ = (_ + _) + η v.1; ring
@[simp] theorem tulczyjewAlpha_coreSub (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tulczyjewAlpha I (tangentCotangentCoreSub I φ η) =
      cotangentTangentCoreSub I (tulczyjewAlpha I φ) η := tulczyjewAlpha_coreAdd I φ (-η)
@[simp] theorem tulczyjewAlphaInv_coreAdd (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    tulczyjewAlphaInv I (cotangentTangentCoreAdd I ψ η) =
      tangentCotangentCoreAdd I (tulczyjewAlphaInv I ψ) η :=
  tangent_ext (xiTStarM_cotangentTangentCoreAdd I ψ η) <| Prod.ext rfl (by
    ext v; change ψ.2 _ + η (mfderiv I.tangent I Bundle.TotalSpace.proj ψ.1
      ((tangentSpaceCastModel I.tangent ψ.1).symm (v, (0 : E)))) =
      ψ.2 _ + η ((tangentSpaceCastModel I ψ.1.1).symm v)
    rw [mfderiv_tangentBundle_proj_local]; rfl)
@[simp] theorem tulczyjewAlphaInv_coreSub (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    tulczyjewAlphaInv I (cotangentTangentCoreSub I ψ η) =
      tangentCotangentCoreSub I (tulczyjewAlphaInv I ψ) η := tulczyjewAlphaInv_coreAdd I ψ (-η)

end LevelOne

section ChartInvariance

variable [IsManifold I 2 M] [I.Boundaryless]

/-- Chart-invariance of `tangentCotangentPairing`: in any preferred charts of `T(T^*M)` and
`T(TM)` centred over the same point `x₀ ∈ M` with `φ.1.1 ∈ (extChartAt I x₀).source`, whenever
`Tπ_M(φ) = Tτ_M(w)`, the coordinate formula `ṗ₀(u₀) + p₀(u̇₀)` equals `⟨⟨φ, w⟩⟩`. -/
theorem tangentCotangentPairing_in_chart
    (φ φ₀ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))
    (w w₀ : TangentBundle I.tangent (TangentBundle I M))
    (h : tangentPiM I φ = tangentTauM I w)
    (hbase₀ : φ₀.1.1 = w₀.1.1) (hx₀ : φ.1.1 ∈ (extChartAt I φ₀.1.1).source) :
    let φc := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent φ₀ φ
    let wc := extChartAt I.tangent.tangent w₀ w
    φc.2.2 wc.1.2 + φc.1.2 wc.2.2 = tangentCotangentPairing I φ w := by
  rcases φ with ⟨⟨x, α⟩, vφ⟩; rcases w with ⟨⟨x', u⟩, vw⟩
  have hx : x = x' := by simpa [tangentPiM_proj, tangentTauM_proj] using congrArg TotalSpace.proj h
  subst hx
  let zφ : CotangentBundle I M := ⟨x, α⟩; let zw : TangentBundle I M := ⟨x, u⟩
  let v : E := (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ vφ).1
  let da : E →L[ℝ] ℝ := (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ vφ).2
  let du : E := (tangentSpaceCastModel I.tangent zw vw).2
  have hv : (tangentSpaceCastModel I.tangent zw vw).1 = v :=
    (tangentTauM_snd I ⟨zw, vw⟩).symm.trans
      ((congrArg (fun z : TangentBundle I M ↦ tangentSpaceCastModel I z.1 z.2) h).symm.trans
        (tangentPiM_snd I ⟨zφ, vφ⟩))
  let q₀ : E := extChartAt I x x
  let α₀ : E →L[ℝ] ℝ := α.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
  let u₀ : E := tangentSpaceCastModel I x u
  let γφ := extChartCurve (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ vφ
  let γw := extChartCurve I.tangent zw vw
  have hφ_c0 : extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ zφ = (q₀, α₀) := by
    rw [TauCeti.CotangentBundle.extChartAt_apply]
    exact Prod.ext rfl (ContinuousLinearMap.ext fun y ↦ by
      rw [ContinuousLinearMap.comp_apply, TauCeti.Manifold.symmL_trivializationAt_self]; rfl)
  have hw_c0 : extChartAt I.tangent zw zw = (q₀, u₀) := by
    change (extChartAt I x x, (trivializationAt E (TangentSpace I) x ⟨x, u⟩).2) = (q₀, u₀)
    rw [← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem
      (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt _ _ _),
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
  obtain ⟨hγφ0, hγφ_d⟩ := hasMFDerivAt_extChartAt_curve (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ vφ
  obtain ⟨hγw0, hγw_d⟩ := hasMFDerivAt_extChartAt_curve I.tangent zw vw
  have hx₀' : x ∈ (extChartAt I φ₀.1.1).source := hx₀
  have hcomp_φ := hasDerivAt_extChartAt_snd (z₀ := φ₀) hγφ0 hγφ_d (by
    rw [hγφ0, extChartAt_source]
    simpa [FiberBundle.chartedSpace_chartAt, hom_trivializationAt_apply] using hx₀')
  have hcomp_w := hasDerivAt_extChartAt_snd (z₀ := w₀) hγw0 hγw_d (by
    rw [hγw0, extChartAt_source, TangentBundle.mem_chart_source_iff, ← hbase₀]
    simpa [extChartAt_source] using hx₀')
  have hlin_d : HasDerivAt (fun t : ℝ ↦ (α₀ + t • da) (u₀ + t • du))
      (tangentCotangentPairing I ⟨zφ, vφ⟩ ⟨zw, vw⟩) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const da |>.const_add α₀).congr_deriv (one_smul ℝ da)).clm_apply
      (((hasDerivAt_id (0 : ℝ)).smul_const du |>.const_add u₀).congr_deriv
        (one_smul ℝ du))).congr_deriv (by
      change da (u₀ + (0 : ℝ) • du) + (α₀ + (0 : ℝ) • da) du =
        da (tangentSpaceCastModel I zw.1 zw.2) + α ((tangentSpaceCastModel I zφ.1).symm du)
      rw [zero_smul, add_zero, zero_smul, add_zero]; rfl)
  have hqt : ∀ᶠ t in 𝓝 (0 : ℝ), q₀ + t • v ∈ (extChartAt I x).target :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa [q₀] using extChartAt_target_mem_nhds (I := I) x)
  have hmem0 : ∀ᶠ t in 𝓝 (0 : ℝ),
      (γφ t).1 ∈ (trivializationAt E (TangentSpace I) φ₀.1.1).baseSet :=
    ((FiberBundle.continuous_proj _ _).continuousAt.comp hγφ_d.continuousAt).preimage_mem_nhds
      (by change (trivializationAt E (TangentSpace I) φ₀.1.1).baseSet ∈
            𝓝 (extChartCurve (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ vφ 0).1
          rw [hγφ0]
          exact (trivializationAt E (TangentSpace I) φ₀.1.1).open_baseSet.mem_nhds
            (by simpa [extChartAt_source] using hx₀'))
  have hev_eq : (fun t ↦ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ₀.1 (γφ t)).2
      (extChartAt I.tangent w₀.1 (γw t)).2) =ᶠ[𝓝 0] fun t ↦ (α₀ + t • da) (u₀ + t • du) := by
    filter_upwards [hqt, hmem0] with t ht ht0
    have hγφ_eq : γφ t = (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ).symm (q₀ + t • v, α₀ + t • da) :=
      congrArg (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) zφ).symm (by rw [hφ_c0]; rfl)
    have hγw_eq : γw t = (extChartAt I.tangent zw).symm (q₀ + t • v, u₀ + t • du) :=
      congrArg (extChartAt I.tangent zw).symm (by
        rw [hw_c0]; exact Prod.ext (by change q₀ + t • _ = _; rw [hv]) rfl)
    have hb_x : (extChartAt I x).symm (q₀ + t • v) ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]; exact (extChartAt I x).map_target ht
    have hγw_t : γw t = ⟨(extChartAt I x).symm (q₀ + t • v),
        (trivializationAt E (TangentSpace I) x).symmL ℝ ((extChartAt I x).symm (q₀ + t • v))
          (u₀ + t • du)⟩ := by
      let wt : TangentBundle I M := ⟨(extChartAt I x).symm (q₀ + t • v),
        (trivializationAt E (TangentSpace I) x).symmL ℝ ((extChartAt I x).symm (q₀ + t • v))
          (u₀ + t • du)⟩
      have he : extChartAt I.tangent zw wt = (q₀ + t • v, u₀ + t • du) :=
        Prod.ext ((extChartAt I x).right_inv ht) (by
          rw [TauCeti.Manifold.extChartAt_totalSpace_apply_snd (IB := I) (F := E)
              (V := TangentSpace I) zw wt,
            ← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem
              (R := ℝ) hb_x,
            (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_symmL hb_x])
      rw [hγw_eq]
      exact (congrArg (extChartAt I.tangent zw).symm he.symm).trans
        ((extChartAt I.tangent zw).left_inv
          (by rw [extChartAt_source I.tangent, TangentBundle.mem_chart_source_iff]; exact hb_x))
    have ht0' : (extChartAt I x).symm (q₀ + t • v) ∈
        (trivializationAt E (TangentSpace I) φ₀.1.1).baseSet := by
      rwa [hγφ_eq, TauCeti.CotangentBundle.extChartAt_symm_apply zφ _ ht] at ht0
    have ht0'' : (extChartAt I x).symm (q₀ + t • v) ∈
        (trivializationAt E (TangentSpace I) w₀.1.1).baseSet := by rwa [← hbase₀]
    rw [TauCeti.CotangentBundle.extChartAt_apply, TauCeti.Manifold.extChartAt_totalSpace_apply_snd,
      hγφ_eq, TauCeti.CotangentBundle.extChartAt_symm_apply zφ _ ht, hγw_t,
      ← (trivializationAt E (TangentSpace I) w₀.1.1).continuousLinearMapAt_apply_of_mem
        (R := ℝ) ht0'', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hbase₀,
      (trivializationAt E (TangentSpace I) φ₀.1.1).symmL_continuousLinearMapAt ht0',
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_symmL hb_x]
  have huniq := ((hcomp_φ.clm_apply hcomp_w).congr_of_eventuallyEq hev_eq.symm).unique hlin_d
  have hc1' : (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent φ₀ ⟨zφ, vφ⟩).1.2 =
      (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ₀.1 (γφ 0)).2 := by dsimp only [γφ]; rw [hγφ0]; rfl
  have hc2' : (extChartAt I.tangent.tangent w₀ ⟨zw, vw⟩).1.2 =
      (extChartAt I.tangent w₀.1 (γw 0)).2 := by dsimp only [γw]; rw [hγw0]; rfl
  change (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent φ₀ ⟨zφ, vφ⟩).2.2
      (extChartAt I.tangent.tangent w₀ ⟨zw, vw⟩).1.2 +
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent φ₀ ⟨zφ, vφ⟩).1.2
      (extChartAt I.tangent.tangent w₀ ⟨zw, vw⟩).2.2 = _
  rw [hc1', hc2']; exact huniq

end ChartInvariance

section LevelSmooth

variable [IsManifold I ∞ M]
variable (φ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))
variable (ψ : CotangentBundle I.tangent (TangentBundle I M))
variable (θ : CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))

/-- **Symplectic isomorphism** `β_M : T(T^*M) → T^*(T^*M)`, defined by contraction with the
canonical symplectic form `β_M(φ) = ω_M(φ, ·)`. -/
@[expose] def tulczyjewBeta : CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  ⟨φ.1,
    ((NormedSpace.inclusionInDoubleDual ℝ E
        (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1).comp
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)) -
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2.comp
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))).comp
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).toContinuousLinearMap⟩
@[simp] theorem tulczyjewBeta_proj : (tulczyjewBeta I φ).1 = φ.1 := by rfl
theorem tulczyjewBeta_snd_apply_eq
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewBeta I φ).1) :
    (tulczyjewBeta I φ).2 w =
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewBeta I φ).1 w).2
        (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).1 -
      (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2).2
        (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewBeta I φ).1 w).1 := by rfl
@[simp] theorem tulczyjewBeta_snd_apply
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewBeta I φ).1) :
    (tulczyjewBeta I φ).2 w =
      SmoothBundleForm.eval₂ (TauCeti.CotangentBundle.symplecticForm I M) φ.1 φ.2 w := by
  have h := TauCeti.CotangentBundle.eval₂_symplecticForm (I := I) (M := M) φ.1 φ.2 w
  exact (TauCeti.strongDualCotangentSymplecticForm_apply (V := E)
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 φ.2)
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1 w)).symm.trans h.symm
theorem piTStarM_tulczyjewBeta : piTStarM I (tulczyjewBeta I φ) = tauTStarM I φ := by rfl
@[simp] theorem xiTM_tulczyjewBeta [FiniteDimensional ℝ E] :
    xiTM I (tulczyjewBeta I φ) = tangentPiM I φ :=
  tangent_ext rfl <| (strongDualDoubleDualEquiv E).injective <| by
    ext η; rw [strongDualDoubleDualEquiv_apply, strongDualDoubleDualEquiv_apply,
      apply_xiTM_snd, tangentPiM_snd, tulczyjewBeta_snd_apply_eq,
      ContinuousLinearEquiv.apply_symm_apply]; simp

/-- Core sign inversion of `β_M`: `β_M(φ ˙+ η) = β_M(φ) ˙- η`. -/
@[simp] theorem tulczyjewBeta_coreAdd (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tulczyjewBeta I (tangentCotangentCoreAdd I φ η) =
      cotangentCotangentCoreSub I (tulczyjewBeta I φ) η :=
  cotangent_ext rfl fun v ↦ by
    dsimp only [tulczyjewBeta, tangentCotangentCoreAdd, cotangentCotangentCoreSub,
      cotangentCotangentCoreAdd]
    change v.2 φ.2.1 - (φ.2.2 v.1 + η ((tangentSpaceCastModel I φ.1.1).symm v.1)) =
      (v.2 φ.2.1 - φ.2.2 v.1) + (-η) (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        Bundle.TotalSpace.proj φ.1 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm v))
    rw [mfderiv_cotangentBundle_proj]
    change v.2 φ.2.1 - (φ.2.2 v.1 + η v.1) = (v.2 φ.2.1 - φ.2.2 v.1) - η v.1; ring
@[simp] theorem tulczyjewBeta_coreSub (η : TangentSpace I φ.1.1 →L[ℝ] ℝ) :
    tulczyjewBeta I (tangentCotangentCoreSub I φ η) =
      cotangentCotangentCoreAdd I (tulczyjewBeta I φ) η :=
  (tulczyjewBeta_coreAdd I φ (-η)).trans <| cotangent_ext rfl fun v ↦ by
    change (tulczyjewBeta I φ).2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm v) +
        (-(-η)) (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I Bundle.TotalSpace.proj φ.1
          ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm v)) =
      (tulczyjewBeta I φ).2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm v) +
        η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I Bundle.TotalSpace.proj φ.1
          ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ.1).symm v))
    rw [neg_neg]

/-- Inverse Dufour canonical isomorphism `γ_{TM}⁻¹ : T^*(TM) → T^*(T^*M)` (`β_M ∘ α_M⁻¹`). -/
@[expose] def dufourGammaInv : CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  tulczyjewBeta I (tulczyjewAlphaInv I ψ)
theorem dufourGammaInv_def : dufourGammaInv I ψ = tulczyjewBeta I (tulczyjewAlphaInv I ψ) := by rfl
theorem piTStarM_dufourGammaInv : piTStarM I (dufourGammaInv I ψ) = xiTStarM I ψ := by
  rw [dufourGammaInv_def, piTStarM_tulczyjewBeta, tauTStarM_tulczyjewAlphaInv]
@[simp] theorem xiTM_dufourGammaInv [FiniteDimensional ℝ E] :
    xiTM I (dufourGammaInv I ψ) = piTM I ψ := by
  rw [dufourGammaInv_def, xiTM_tulczyjewBeta, tangentPiM_tulczyjewAlphaInv]
/-- Relation `β_M = γ_{TM}⁻¹ ∘ α_M`. -/
theorem tulczyjewBeta_eq_dufourGammaInv_comp_alpha :
    tulczyjewBeta I φ = dufourGammaInv I (tulczyjewAlpha I φ) := by
  rw [dufourGammaInv_def, tulczyjewAlpha_left_inv]
@[simp] theorem dufourGammaInv_coreAdd (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    dufourGammaInv I (cotangentTangentCoreAdd I ψ η) =
      cotangentCotangentCoreSub I (dufourGammaInv I ψ) η := by
  rw [dufourGammaInv_def, dufourGammaInv_def, tulczyjewAlphaInv_coreAdd]
  exact tulczyjewBeta_coreAdd I (tulczyjewAlphaInv I ψ) η
@[simp] theorem dufourGammaInv_coreSub (η : TangentSpace I ψ.1.1 →L[ℝ] ℝ) :
    dufourGammaInv I (cotangentTangentCoreSub I ψ η) =
      cotangentCotangentCoreAdd I (dufourGammaInv I ψ) η := by
  rw [dufourGammaInv_def, dufourGammaInv_def, tulczyjewAlphaInv_coreSub]
  exact tulczyjewBeta_coreSub I (tulczyjewAlphaInv I ψ) η

theorem contMDiff_tauTStarM :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (tauTStarM I (M := M)) :=
  contMDiff_proj (F := E × (E →L[ℝ] ℝ)) (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)))
theorem contMDiff_tangentPiM :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).tangent I.tangent ∞ (tangentPiM I (M := M)) :=
  (contMDiff_proj (F := E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).contMDiff_tangentMap
    le_rfl
theorem contMDiff_piTM :
    ContMDiff (I.tangent.prod 𝓘(ℝ, (E × E) →L[ℝ] ℝ)) I.tangent ∞ (piTM I (M := M)) :=
  contMDiff_proj (F := (E × E) →L[ℝ] ℝ)
    (fun z : TangentBundle I M ↦ TangentSpace I.tangent z →L[ℝ] ℝ)
theorem contMDiff_piTStarM :
    ContMDiff ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (piTStarM I (M := M)) :=
  contMDiff_proj (F := (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ)
    (fun z : CotangentBundle I M ↦ TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z →L[ℝ] ℝ)

end LevelSmooth

section FiniteDimSmooth

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
variable (φ : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))
variable (ψ : CotangentBundle I.tangent (TangentBundle I M))
variable (θ : CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M))

/-- Explicit inverse `β_M⁻¹ : T^*(T^*M) → T(T^*M)` of the symplectic isomorphism over a
finite-dimensional model space. -/
@[expose] def tulczyjewBetaInv : TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  ⟨θ.1, (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm
    (tangentSpaceCastModel I (xiTM I θ).1 (xiTM I θ).2,
      -(θ.2.comp ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm.toContinuousLinearMap
        |>.comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)))))⟩
@[simp] theorem tulczyjewBetaInv_proj : (tulczyjewBetaInv I θ).1 = θ.1 := by rfl
@[simp] theorem tulczyjewBetaInv_snd_fst :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewBetaInv I θ).1
      (tulczyjewBetaInv I θ).2).1 = tangentSpaceCastModel I (xiTM I θ).1 (xiTM I θ).2 := by rfl
@[simp] theorem tulczyjewBetaInv_snd_snd (v : E) :
    (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (tulczyjewBetaInv I θ).1
      (tulczyjewBetaInv I θ).2).2 v =
      -θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm (v, (0 : E →L[ℝ] ℝ))) := by
  rfl
theorem tauTStarM_tulczyjewBetaInv : tauTStarM I (tulczyjewBetaInv I θ) = piTStarM I θ :=
  by rfl
@[simp] theorem tangentPiM_tulczyjewBetaInv : tangentPiM I (tulczyjewBetaInv I θ) = xiTM I θ :=
  tangent_ext rfl (by rw [tangentPiM_snd, tulczyjewBetaInv_snd_fst])
@[simp] theorem tulczyjewBeta_left_inv : tulczyjewBetaInv I (tulczyjewBeta I φ) = φ :=
  tangent_ext rfl <| Prod.ext
    (by rw [tulczyjewBetaInv_snd_fst, xiTM_tulczyjewBeta, tangentPiM_snd])
    (by ext v; rw [tulczyjewBetaInv_snd_snd, tulczyjewBeta_snd_apply_eq,
          ContinuousLinearEquiv.apply_symm_apply]; simp)
@[simp] theorem tulczyjewBeta_right_inv : tulczyjewBeta I (tulczyjewBetaInv I θ) = θ :=
  cotangent_ext rfl fun v ↦ by
    rw [tulczyjewBeta_snd_apply_eq, ContinuousLinearEquiv.apply_symm_apply,
      tulczyjewBetaInv_snd_fst, tulczyjewBetaInv_snd_snd, apply_xiTM_snd, sub_neg_eq_add,
      add_comm, ← map_add, ← map_add]; congr 2; exact Prod.ext (by simp) (by simp)

/-- The symplectic isomorphism `β_M : T(T^*M) ≃ T^*(T^*M)` as an equivalence. -/
@[expose] def tulczyjewBetaEquiv :
    TangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ≃
      CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) where
  toFun := tulczyjewBeta I; invFun := tulczyjewBetaInv I
  left_inv := tulczyjewBeta_left_inv I; right_inv := tulczyjewBeta_right_inv I
@[simp] theorem tulczyjewBetaEquiv_apply : tulczyjewBetaEquiv I φ = tulczyjewBeta I φ := by rfl
@[simp] theorem tulczyjewBetaEquiv_symm_apply :
    (tulczyjewBetaEquiv I).symm θ = tulczyjewBetaInv I θ := by rfl

/-- Core sign inversion of `β_M⁻¹`: `β_M⁻¹(θ ˙+ η) = β_M⁻¹(θ) ˙- η`. -/
@[simp] theorem tulczyjewBetaInv_coreAdd (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    tulczyjewBetaInv I (cotangentCotangentCoreAdd I θ η) =
      tangentCotangentCoreSub I (tulczyjewBetaInv I θ) η :=
  tangent_ext rfl <| Prod.ext
    (by rw [tulczyjewBetaInv_snd_fst, xiTM_cotangentCotangentCoreAdd]; rfl) (by
    ext v
    change -(θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm
        (v, (0 : E →L[ℝ] ℝ))) + η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I Bundle.TotalSpace.proj θ.1
        ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm (v, (0 : E →L[ℝ] ℝ))))) =
      -θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm (v, (0 : E →L[ℝ] ℝ))) +
        (-η) ((tangentSpaceCastModel I θ.1.1).symm v)
    rw [mfderiv_cotangentBundle_proj]
    change -(θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm
        (v, (0 : E →L[ℝ] ℝ))) + η v) =
      -(θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm
        (v, (0 : E →L[ℝ] ℝ)))) + -(η v)
    ring)
@[simp] theorem tulczyjewBetaInv_coreSub (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    tulczyjewBetaInv I (cotangentCotangentCoreSub I θ η) =
      tangentCotangentCoreAdd I (tulczyjewBetaInv I θ) η :=
  (tulczyjewBetaInv_coreAdd I θ (-η)).trans <| tangent_ext rfl <| Prod.ext rfl (by
    ext v; change _ + (-(-η)) ((tangentSpaceCastModel I θ.1.1).symm v) =
      _ + η ((tangentSpaceCastModel I θ.1.1).symm v)
    congr 1; exact DFunLike.congr_fun (neg_neg η) _)

/-- **Dufour canonical isomorphism** `γ_{TM} : T^*(T^*M) → T^*(TM)`, defined as `α_M ∘ β_M⁻¹`. -/
@[expose] def dufourGamma : CotangentBundle I.tangent (TangentBundle I M) :=
  tulczyjewAlpha I (tulczyjewBetaInv I θ)
theorem dufourGamma_def : dufourGamma I θ = tulczyjewAlpha I (tulczyjewBetaInv I θ) := by rfl
theorem piTM_dufourGamma : piTM I (dufourGamma I θ) = xiTM I θ := by
  rw [dufourGamma_def, piTM_tulczyjewAlpha, tangentPiM_tulczyjewBetaInv]
@[simp] theorem xiTStarM_dufourGamma : xiTStarM I (dufourGamma I θ) = piTStarM I θ := by
  rw [dufourGamma_def, xiTStarM_tulczyjewAlpha, tauTStarM_tulczyjewBetaInv]
@[simp] theorem dufourGamma_left_inv : dufourGammaInv I (dufourGamma I θ) = θ := by
  rw [dufourGammaInv_def, dufourGamma_def, tulczyjewAlpha_left_inv, tulczyjewBeta_right_inv]
@[simp] theorem dufourGamma_right_inv : dufourGamma I (dufourGammaInv I ψ) = ψ := by
  rw [dufourGamma_def, dufourGammaInv_def, tulczyjewBeta_left_inv, tulczyjewAlpha_right_inv]

/-- Dufour canonical isomorphism `γ_{TM} : T^*(T^*M) ≃ T^*(TM)` as an equivalence. -/
@[expose] def dufourGammaEquiv :
    CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ≃
      CotangentBundle I.tangent (TangentBundle I M) where
  toFun := dufourGamma I; invFun := dufourGammaInv I
  left_inv := dufourGamma_left_inv I; right_inv := dufourGamma_right_inv I
@[simp] theorem dufourGammaEquiv_apply : dufourGammaEquiv I θ = dufourGamma I θ := by rfl
@[simp] theorem dufourGammaEquiv_symm_apply :
    (dufourGammaEquiv I).symm ψ = dufourGammaInv I ψ := by rfl

/-- Core sign inversion of `γ_{TM}`: `γ_{TM}(θ ˙+ η) = γ_{TM}(θ) ˙- η`. -/
@[simp] theorem dufourGamma_coreAdd (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    dufourGamma I (cotangentCotangentCoreAdd I θ η) =
      cotangentTangentCoreSub I (dufourGamma I θ) η := by
  rw [dufourGamma_def, dufourGamma_def, tulczyjewBetaInv_coreAdd]
  exact tulczyjewAlpha_coreSub I (tulczyjewBetaInv I θ) η
@[simp] theorem dufourGamma_coreSub (η : TangentSpace I θ.1.1 →L[ℝ] ℝ) :
    dufourGamma I (cotangentCotangentCoreSub I θ η) =
      cotangentTangentCoreAdd I (dufourGamma I θ) η := by
  rw [dufourGamma_def, dufourGamma_def, tulczyjewBetaInv_coreSub]
  exact tulczyjewAlpha_coreAdd I (tulczyjewBetaInv I θ) η

/-- Preferred-chart formula for `γ_{TM}(θ)` evaluated on `w ∈ T_{(γ_{TM} θ).1}(TM)`. -/
theorem dufourGamma_snd_apply (w : TangentSpace I.tangent (dufourGamma I θ).1) :
    (dufourGamma I θ).2 w =
      -θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm
          ((tangentSpaceCastModel I.tangent (dufourGamma I θ).1 w).1, (0 : E →L[ℝ] ℝ))) +
        θ.1.2 ((tangentSpaceCastModel I θ.1.1).symm
          (tangentSpaceCastModel I.tangent (dufourGamma I θ).1 w).2) := by
  dsimp only [dufourGamma, tulczyjewAlpha, tulczyjewBetaInv]; rfl

/-- **Generating-function characterization of `γ_{TM}`**: `ψ = γ_{TM}(θ)` iff `π_{T^*M}(θ)` and
`π_{TM}(ψ)` lie over the same point of `M` and for all compatible `(f, u) ∈ T(T^*M) ×_{TM} T(TM)`
over `(π_{T^*M}(θ), π_{TM}(ψ))`, `⟨θ, f⟩ + ⟨ψ, u⟩ = ⟨⟨f, u⟩⟩`. -/
theorem eq_dufourGamma_iff :
    ψ = dufourGamma I θ ↔
      θ.1.1 = ψ.1.1 ∧
      ∀ (fv : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1) (uv : TangentSpace I.tangent ψ.1),
        tangentPiM I ⟨θ.1, fv⟩ = tangentTauM I ⟨ψ.1, uv⟩ →
          θ.2 fv + ψ.2 uv = tangentCotangentPairing I ⟨θ.1, fv⟩ ⟨ψ.1, uv⟩ := by
  constructor
  · rintro rfl; refine ⟨rfl, fun fv uv hbase ↦ ?_⟩
    have hv : (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1 fv).1 =
        (tangentSpaceCastModel I.tangent (dufourGamma I θ).1 uv).1 := by
      have h := congrArg (fun z : TangentBundle I M ↦ tangentSpaceCastModel I z.1 z.2) hbase
      rw [tangentPiM_snd] at h; exact h.trans (tangentTauM_snd I ⟨(dufourGamma I θ).1, uv⟩)
    have hθ : θ.2 fv =
        θ.2 ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1).symm
          ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1 fv).1, (0 : E →L[ℝ] ℝ))) +
        (tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) θ.1 fv).2
          (tangentSpaceCastModel I (xiTM I θ).1 (xiTM I θ).2) := by
      conv_lhs => rw [tangentSpace_prod_split θ.1 fv]
      rw [map_add, apply_xiTM_snd]
    have hxi : tangentSpaceCastModel I (dufourGamma I θ).1.1 (dufourGamma I θ).1.2 =
        tangentSpaceCastModel I (xiTM I θ).1 (xiTM I θ).2 :=
      congrArg (fun z : TangentBundle I M ↦ tangentSpaceCastModel I z.1 z.2) (piTM_dufourGamma I θ)
    rw [hθ, dufourGamma_snd_apply, hv, tangentCotangentPairing_apply, hxi]; ring
  · rcases θ with ⟨⟨x₁, p₁⟩, Θ⟩; rcases ψ with ⟨⟨x₂, u₂⟩, Ψ⟩; rintro ⟨hx, hpair⟩
    have hx' : x₁ = x₂ := hx; subst hx'
    let z₁ : CotangentBundle I M := ⟨x₁, p₁⟩; let w₁ : TangentBundle I M := ⟨x₁, u₂⟩
    have hpi : w₁ = xiTM I ⟨z₁, Θ⟩ :=
      tangent_ext rfl <| (strongDualDoubleDualEquiv E).injective <| by
        ext pf; rw [strongDualDoubleDualEquiv_apply, strongDualDoubleDualEquiv_apply,
          apply_xiTM_snd]
        have h0 := hpair ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₁).symm ((0 : E), pf))
          ((tangentSpaceCastModel I.tangent w₁).symm ((0 : E), (0 : E)))
          (by rw [tangentPiM_apply, tangentTauM_apply]; rfl)
        rw [tangentCotangentPairing_apply] at h0
        change Θ _ + Ψ 0 =
          pf (tangentSpaceCastModel I w₁.1 w₁.2) + p₁ ((tangentSpaceCastModel I x₁).symm 0) at h0
        simp only [map_zero, add_zero] at h0; exact h0.symm
    refine cotangent_ext (hpi.trans (piTM_dufourGamma I ⟨z₁, Θ⟩).symm) fun v ↦ ?_
    have h0 := hpair ((tangentSpaceCastModel (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₁).symm
      (v.1, (0 : E →L[ℝ] ℝ))) ((tangentSpaceCastModel I.tangent w₁).symm v)
      (by rw [tangentPiM_apply, tangentTauM_apply]; rfl)
    rw [tangentCotangentPairing_apply] at h0
    have hdg := dufourGamma_snd_apply I ⟨z₁, Θ⟩
      ((tangentSpaceCastModel I.tangent (dufourGamma I ⟨z₁, Θ⟩).1).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hdg
    change Θ _ + Ψ _ = (0 : E →L[ℝ] ℝ) _ + p₁ ((tangentSpaceCastModel I x₁).symm v.2) at h0
    simp only [zero_apply, zero_add] at h0
    change Ψ ((tangentSpaceCastModel I.tangent w₁).symm v) =
      (dufourGamma I ⟨z₁, Θ⟩).2 ((tangentSpaceCastModel I.tangent (dufourGamma I ⟨z₁, Θ⟩).1).symm v)
    rw [hdg]; linarith

/-- **Commutativity of the classical Tulczyjew triple diagram**. -/
theorem tulczyjewTriple_comm :
    piTStarM I (tulczyjewBeta I φ) = tauTStarM I φ ∧
    piTM I (tulczyjewAlpha I φ) = tangentPiM I φ ∧
    (tauTStarM I φ).1 = (tangentPiM I φ).1 ∧
    xiTM I (tulczyjewBeta I φ) = tangentPiM I φ ∧
    xiTStarM I (tulczyjewAlpha I φ) = tauTStarM I φ ∧
    tulczyjewBeta I φ = dufourGammaInv I (tulczyjewAlpha I φ) :=
  ⟨rfl, rfl, rfl, xiTM_tulczyjewBeta I φ, xiTStarM_tulczyjewAlpha I φ,
    tulczyjewBeta_eq_dufourGammaInv_comp_alpha I φ⟩

end FiniteDimSmooth

end ClassicalManifold

end Papers.arxiv_2401_01700

end
