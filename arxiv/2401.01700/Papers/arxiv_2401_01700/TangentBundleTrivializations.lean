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
public import Papers.arxiv_2401_01700.BundleTrivializations

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Tangent-Level Iterated Bundle Trivializations (`T(TP)` and `T(T^*P)`)

Formalizes Sections 4.2 and 4.4–4.5 (`main.tex` lines 365–391 and 465–496) of
Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on the Atiyah algebroid with connection*
(`arXiv:2401.01700v1`):

* `i_{TTP} : T(TP) ≃ P ×_B T(TB) × 𝔤 × 𝔤 × 𝔤` (`TrivDoubleTangent`, `\eqref{eq:triv_TTP}`),
  compatibility with `tangentMap i_{TP}`, double vector bundle projections and core (`main.tex`
  L380–390), and special vector field tangent map (`main.tex` L421–428).
* `i_{TT^*P} : T(T^*P) ≃ P ×_B T(T^*B) × 𝔤^* × 𝔤 × 𝔤^*` (`TrivTangentCotangent`, `main.tex`
  L465–475) and curve-derivative pairing (`\eqref{eq:triv_ev_TT*P}`, `main.tex` L476–496).
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

section BaseVars

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG]

/-- Trivialized double tangent bundle `P ×_B T(TB) × 𝔤 × 𝔤 × 𝔤` (`\eqref{eq:triv_TTP}`). -/
@[ext]
structure TrivDoubleTangent
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] where
  /-- Base point `p ∈ P`. -/
  point : ManifoldTotalSpace G P
  /-- Base double tangent vector `V ∈ T(TB)` over `π(p)`. -/
  ttang : TangentBundle IB.tangent (TangentBundle IB B)
  /-- Compatibility of base points in `B`: `τ_B(τ_{TB}(V)) = π(p)`. -/
  base_eq : ttang.1.1 = principalProj G P point
  /-- First Lie algebra factor `X ∈ 𝔤` (`τ_{TP}`-fiber). -/
  alg₁ : GroupLieAlgebra IG G
  /-- Second Lie algebra factor `Y ∈ 𝔤` (`Tτ_P`-fiber). -/
  alg₂ : GroupLieAlgebra IG G
  /-- Third Lie algebra factor `Z ∈ 𝔤` (vertical velocity / core). -/
  alg₃ : GroupLieAlgebra IG G

/-- Trivialized tangent-cotangent bundle `P ×_B T(T^*B) × 𝔤^* × 𝔤 × 𝔤^*` (`main.tex` L472). -/
@[ext]
structure TrivTangentCotangent
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] where
  /-- Base point `p ∈ P`. -/
  point : ManifoldTotalSpace G P
  /-- Base tangent-cotangent vector `φ ∈ T(T^*B)` over `π(p)`. -/
  ttcot : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B)
  /-- Compatibility of base points in `B`: `π_B(τ_{T^*B}(φ)) = π(p)`. -/
  base_eq : ttcot.1.1 = principalProj G P point
  /-- First coadjoint algebra factor `A ∈ 𝔤^*` (`τ_{T^*P}`-fiber). -/
  coad : StrongDual ℝ (GroupLieAlgebra IG G)
  /-- Lie algebra factor `Y ∈ 𝔤` (`Tπ_P`-fiber). -/
  alg : GroupLieAlgebra IG G
  /-- Second coadjoint algebra factor `B ∈ 𝔤^*` (vertical covector velocity / core). -/
  coadDot : StrongDual ℝ (GroupLieAlgebra IG G)

section Common

variable
  {IB : ModelWithCorners ℝ EB HB}
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Helper: tangent space of a pullback vector bundle -/

private theorem mfderiv_pullback_proj
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ b, Nonempty (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (conn : PrincipalConnection IB IG G P)
    (q : TotalSpace F (Bundle.Pullback (conn.principalProjContMDiffMap :
      ManifoldTotalSpace G P → B) E)) :
    mfderiv ((IB.prod IG).prod 𝓘(ℝ, F)) (IB.prod IG) Bundle.TotalSpace.proj q =
      ContinuousLinearMap.fst ℝ (EB × EG) F :=
  Bundle.mfderiv_proj (IB := IB.prod IG) (F := F) (V := Bundle.Pullback
    (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) E) q

private theorem mfderiv_pullback_lift_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ b, Nonempty (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (conn : PrincipalConnection IB IG G P)
    (q : TotalSpace F (Bundle.Pullback (conn.principalProjContMDiffMap :
      ManifoldTotalSpace G P → B) E))
    (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, F)) q) :
    mfderiv ((IB.prod IG).prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F))
        (Bundle.Pullback.lift (conn.principalProjContMDiffMap :
          ManifoldTotalSpace G P → B)) q u =
      (mfderiv (IB.prod IG) IB (principalProj G P) q.proj u.1, u.2) := by
  let f : C^∞⟮IB.prod IG, ManifoldTotalSpace G P; IB, B⟯ := conn.principalProjContMDiffMap
  let e := trivializationAt F E (f q.proj)
  have hcoord : ∀ᶠ x in 𝓝[range ((IB.prod IG).prod 𝓘(ℝ, F))]
      (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q),
      writtenInExtChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) q
        (Bundle.Pullback.lift (f : ManifoldTotalSpace G P → B)) x =
      (writtenInExtChartAt (IB.prod IG) IB q.proj (principalProj G P) x.1, x.2) := by
    have htgt : (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q).target ∈
        𝓝[range ((IB.prod IG).prod 𝓘(ℝ, F))]
          (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q) :=
      extChartAt_target_mem_nhdsWithin q
    filter_upwards [htgt] with x hx
    have hy_proj : ((extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q).symm x).proj =
        (extChartAt (IB.prod IG) q.proj).symm x.1 :=
      Bundle.proj_extChartAt_symm q hx
    have hbase : f ((extChartAt (IB.prod IG) q.proj).symm x.1) ∈ e.baseSet := by
      have hx' := hx
      rw [FiberBundle.extChartAt_target] at hx'
      have hmem : (extChartAt (IB.prod IG) q.proj).symm x.1 ∈
          (trivializationAt F (⇑f *ᵖ E) q.proj).baseSet := hx'.1.2
      rw [trivializationAt, FiberBundle.pullback_trivializationAt' f q.proj,
        Trivialization.pullback_baseSet] at hmem
      exact hmem
    have hfst : (writtenInExtChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) q
        (Bundle.Pullback.lift (f : ManifoldTotalSpace G P → B)) x).1 =
        writtenInExtChartAt (IB.prod IG) IB q.proj (principalProj G P) x.1 := by
      set y := (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q).symm x
      have hsrc : Bundle.Pullback.lift (f : ManifoldTotalSpace G P → B) y ∈ e.source := by
        rw [e.mem_source, Bundle.Pullback.lift_proj, hy_proj]; exact hbase
      simp only [writtenInExtChartAt, Function.comp_apply, FiberBundle.extChartAt,
        PartialEquiv.trans_apply, PartialEquiv.prod_coe, OpenPartialHomeomorph.coe_toPartialEquiv,
        Trivialization.coe_coe, Bundle.Pullback.lift_proj]
      change extChartAt IB (f q.proj)
          (e (Bundle.Pullback.lift (f : ManifoldTotalSpace G P → B) y)).1 =
        extChartAt IB (principalProj G P q.proj)
          (principalProj G P ((extChartAt (IB.prod IG) q.proj).symm x.1))
      rw [e.coe_fst hsrc, Bundle.Pullback.lift_proj, hy_proj]; rfl
    have hsnd : (writtenInExtChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) q
        (Bundle.Pullback.lift (f : ManifoldTotalSpace G P → B)) x).2 = x.2 := by
      have hright := (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q).right_inv hx
      have h2 := congrArg Prod.snd hright
      rw [TauCeti.Manifold.extChartAt_totalSpace_apply_snd] at h2
      rw [writtenInExtChartAt, Function.comp_apply,
        TauCeti.Manifold.extChartAt_totalSpace_apply_snd]
      change (trivializationAt F E (conn.principalProjContMDiffMap q.proj)
        (Bundle.Pullback.lift (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
          ((extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q).symm x))).2 = x.2
      simpa only [trivializationAt, FiberBundle.pullback_trivializationAt',
        Trivialization.pullback_apply] using h2
    exact Prod.ext hfst hsnd
  have hself : writtenInExtChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) q
      (Bundle.Pullback.lift (f : ManifoldTotalSpace G P → B))
      (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q) =
      (writtenInExtChartAt (IB.prod IG) IB q.proj (principalProj G P)
        (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q).1,
      (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q).2) := by
    have hq_mem : extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q ∈
        (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q).target :=
      (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q).map_source (mem_extChartAt_source q)
    exact hcoord.self_of_nhdsWithin (extChartAt_target_subset_range q hq_mem)
  have hpt : extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q =
      (extChartAt (IB.prod IG) q.proj q.proj,
        (trivializationAt F (f *ᵖ E) q.proj q).2) := by
    refine Prod.ext ?_ (TauCeti.Manifold.extChartAt_totalSpace_apply_snd q q)
    simp only [FiberBundle.extChartAt, PartialEquiv.trans_apply, PartialEquiv.prod_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe]
    rw [Trivialization.coe_fst _ ((trivializationAt F (f *ᵖ E) q.proj).mem_source.2
      (FiberBundle.mem_baseSet_trivializationAt F (f *ᵖ E) q.proj))]
  have hmd : HasMFDerivAt ((IB.prod IG).prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F))
      (Bundle.Pullback.lift (f : ManifoldTotalSpace G P → B)) q
      (((mfderiv (IB.prod IG) IB (principalProj G P) q.proj).comp
          (ContinuousLinearMap.fst ℝ (EB × EG) F)).prod
        (ContinuousLinearMap.snd ℝ (EB × EG) F)) := by
    refine ⟨(Bundle.Pullback.contMDiffAt_lift f
      (contMDiff_principalProj IB IG G P ∞ q.proj)).continuousAt, ?_⟩
    let L : (EB × EG) →L[ℝ] EB := mfderiv (IB.prod IG) IB (principalProj G P) q.proj
    have hf_d : HasFDerivWithinAt
        (writtenInExtChartAt (IB.prod IG) IB q.proj (principalProj G P))
        L (range (IB.prod IG)) (extChartAt (IB.prod IG) q.proj q.proj) :=
      ((contMDiff_principalProj IB IG G P 1 q.proj).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    have h1 : HasFDerivWithinAt
        (fun x : (EB × EG) × F ↦
          writtenInExtChartAt (IB.prod IG) IB q.proj (principalProj G P) x.1)
        (L.comp (ContinuousLinearMap.fst ℝ (EB × EG) F))
        (range ((IB.prod IG).prod 𝓘(ℝ, F)))
        (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q) := by
      have hfst : HasFDerivWithinAt (Prod.fst : (EB × EG) × F → EB × EG)
          (ContinuousLinearMap.fst ℝ (EB × EG) F)
          (range ((IB.prod IG).prod 𝓘(ℝ, F)))
          (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q) :=
        hasFDerivWithinAt_fst
      have hmaps : Set.MapsTo Prod.fst (range ((IB.prod IG).prod 𝓘(ℝ, F)))
          (range (IB.prod IG)) := by
        rintro x hx
        rw [ModelWithCorners.range_prod] at hx
        exact hx.1
      have h1' : (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q).1 =
          extChartAt (IB.prod IG) q.proj q.proj := congrArg Prod.fst hpt
      rw [← h1'] at hf_d
      exact HasFDerivWithinAt.comp (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q) hf_d hfst hmaps
    have h2 : HasFDerivWithinAt (fun x : (EB × EG) × F ↦ x.2)
        (ContinuousLinearMap.snd ℝ (EB × EG) F)
        (range ((IB.prod IG).prod 𝓘(ℝ, F)))
        (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q) :=
      hasFDerivWithinAt_snd
    have hprod : HasFDerivWithinAt
        (fun x : (EB × EG) × F ↦
          (writtenInExtChartAt (IB.prod IG) IB q.proj (principalProj G P) x.1, x.2))
        ((L.comp (ContinuousLinearMap.fst ℝ (EB × EG) F)).prod
          (ContinuousLinearMap.snd ℝ (EB × EG) F))
        (range ((IB.prod IG).prod 𝓘(ℝ, F)))
        (extChartAt ((IB.prod IG).prod 𝓘(ℝ, F)) q q) :=
      h1.prodMk h2
    exact hprod.congr_of_eventuallyEq hcoord hself
  rw [hmd.mfderiv]; rfl

/-! ### Shared helpers for tangent-level bundle trivializations -/

private theorem mfderiv_pullbackProd_fst_fst
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {E₀ : ManifoldTotalSpace G P → Type*}
    [∀ p, TopologicalSpace (E₀ p)] [TopologicalSpace (TotalSpace F₀ E₀)] [FiberBundle F₀ E₀]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ b, Nonempty (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (conn : PrincipalConnection IB IG G P)
    (Φ : TotalSpace F₀ E₀ ≃ₘ^∞⟮(IB.prod IG).prod 𝓘(ℝ, F₀),
      ((IB.prod IG).prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F₂)⟯
      (TotalSpace F (Bundle.Pullback
        (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) E) × F₂))
    (hproj : ∀ z, (Φ z).1.proj = z.proj)
    (z : TotalSpace F₀ E₀) (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, F₀)) z) :
    (mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀))
      (((IB.prod IG).prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F₂)) Φ z u).1.1 =
      mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) (IB.prod IG) Bundle.TotalSpace.proj z u := by
  have h1 := (Φ.contMDiff z).mdifferentiableAt (by simp)
  have h2 := (contMDiff_fst (n := 1) (I := (IB.prod IG).prod 𝓘(ℝ, F)) (J := 𝓘(ℝ, F₂))
    (Φ z)).mdifferentiableAt one_ne_zero
  have h3 := Bundle.mdifferentiableAt_proj (IB := IB.prod IG) (F := F)
    (E := Bundle.Pullback (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) E)
    (p := (Φ z).1)
  have hcomp := mfderiv_comp_apply z h3 (h2.comp z h1) u
  have hfst := mfderiv_comp_apply z h2 h1 u
  rw [mfderiv_fst] at hfst
  have heq : Bundle.TotalSpace.proj ∘ Prod.fst ∘ ⇑Φ =
      (Bundle.TotalSpace.proj : TotalSpace F₀ E₀ → ManifoldTotalSpace G P) := funext hproj
  change mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) (IB.prod IG)
    (Bundle.TotalSpace.proj ∘ Prod.fst ∘ ⇑Φ) z u = _ at hcomp
  rw [heq, hfst, mfderiv_pullback_proj] at hcomp; exact hcomp.symm

private theorem mfderiv_pullbackProd_fst_snd
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {E₀ : ManifoldTotalSpace G P → Type*}
    [∀ p, TopologicalSpace (E₀ p)] [TopologicalSpace (TotalSpace F₀ E₀)] [FiberBundle F₀ E₀]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ b, Nonempty (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (conn : PrincipalConnection IB IG G P)
    (Φ : TotalSpace F₀ E₀ ≃ₘ^∞⟮(IB.prod IG).prod 𝓘(ℝ, F₀),
      ((IB.prod IG).prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F₂)⟯
      (TotalSpace F (Bundle.Pullback
        (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) E) × F₂))
    {ψ : TotalSpace F₀ E₀ → TotalSpace F E}
    (hψ : ∀ z, Bundle.Pullback.lift (conn.principalProjContMDiffMap :
      ManifoldTotalSpace G P → B) (Φ z).1 = ψ z)
    (z : TotalSpace F₀ E₀) (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, F₀)) z) :
    (mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀))
      (((IB.prod IG).prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F₂)) Φ z u).1.2 =
      (mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) (IB.prod 𝓘(ℝ, F)) ψ z u).2 := by
  have h1 := (Φ.contMDiff z).mdifferentiableAt (by simp)
  have h2 := (contMDiff_fst (n := 1) (I := (IB.prod IG).prod 𝓘(ℝ, F)) (J := 𝓘(ℝ, F₂))
    (Φ z)).mdifferentiableAt one_ne_zero
  have h3 := (Bundle.Pullback.contMDiff_lift conn.principalProjContMDiffMap
    (contMDiff_principalProj IB IG G P ∞) (Φ z).1).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply z h3 (h2.comp z h1) u
  have hfst := mfderiv_comp_apply z h2 h1 u
  rw [mfderiv_fst] at hfst
  have heq : (Bundle.Pullback.lift (conn.principalProjContMDiffMap :
      ManifoldTotalSpace G P → B) ∘ Prod.fst ∘ ⇑Φ) = ψ := funext hψ
  change (mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) (IB.prod 𝓘(ℝ, F))
    (Bundle.Pullback.lift (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) ∘
      Prod.fst ∘ ⇑Φ) z u : EB × F) = _ at hcomp
  rw [heq, hfst, mfderiv_pullback_lift_apply conn] at hcomp
  exact (congrArg Prod.snd hcomp).symm

private theorem mfderiv_pullbackProd_snd
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {E₀ : ManifoldTotalSpace G P → Type*}
    [∀ p, TopologicalSpace (E₀ p)] [TopologicalSpace (TotalSpace F₀ E₀)] [FiberBundle F₀ E₀]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ b, Nonempty (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (conn : PrincipalConnection IB IG G P)
    (Φ : TotalSpace F₀ E₀ ≃ₘ^∞⟮(IB.prod IG).prod 𝓘(ℝ, F₀),
      ((IB.prod IG).prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F₂)⟯
      (TotalSpace F (Bundle.Pullback
        (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) E) × F₂))
    (z : TotalSpace F₀ E₀) (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, F₀)) z) :
    (mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀))
      (((IB.prod IG).prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F₂)) Φ z u).2 =
      mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) 𝓘(ℝ, F₂) (fun x ↦ (Φ x).2) z u := by
  have h1 := (Φ.contMDiff z).mdifferentiableAt (by simp)
  have h2 := (contMDiff_snd (n := 1) (I := (IB.prod IG).prod 𝓘(ℝ, F)) (J := 𝓘(ℝ, F₂))
    (Φ z)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp_apply z h2 h1 u
  rw [mfderiv_snd] at hcomp; exact hcomp.symm

omit [Group G] [LieGroup IG ∞ G] [IsManifold IB ∞ B] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem mfderiv_principalProj_comp_bundleProj
    {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {E₀ : ManifoldTotalSpace G P → Type*}
    [∀ p, TopologicalSpace (E₀ p)] [TopologicalSpace (TotalSpace F₀ E₀)] [FiberBundle F₀ E₀]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {ψ : TotalSpace F₀ E₀ → TotalSpace F E}
    (hψ_md : ∀ z, MDifferentiableAt ((IB.prod IG).prod 𝓘(ℝ, F₀)) (IB.prod 𝓘(ℝ, F)) ψ z)
    (hψ_proj : ∀ z, (ψ z).proj = principalProj G P z.proj)
    (z : TotalSpace F₀ E₀) (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, F₀)) z) :
    mfderiv (IB.prod IG) IB (principalProj G P) z.1
        (mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) (IB.prod IG) Bundle.TotalSpace.proj z u) =
      (mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) (IB.prod 𝓘(ℝ, F)) ψ z u).1 := by
  have hmd2 := Bundle.mdifferentiableAt_proj (IB := IB) (F := F) (E := E) (p := ψ z)
  have hmd3 := Bundle.mdifferentiableAt_proj (IB := IB.prod IG) (F := F₀) (E := E₀) (p := z)
  have hmd4 := (contMDiff_principalProj IB IG G P ∞ z.1).mdifferentiableAt (by simp)
  have heq : (Bundle.TotalSpace.proj : TotalSpace F E → B) ∘ ψ =
      principalProj G P ∘ (Bundle.TotalSpace.proj : TotalSpace F₀ E₀ → ManifoldTotalSpace G P) :=
    funext hψ_proj
  have hL := mfderiv_comp_apply z hmd2 (hψ_md z) u
  have hR := mfderiv_comp_apply z hmd4 hmd3 u
  rw [Bundle.mfderiv_proj (IB := IB)] at hL
  have hLR := (congrArg (fun f ↦ mfderiv ((IB.prod IG).prod 𝓘(ℝ, F₀)) IB f z u) heq).symm.trans hL
  rw [hR] at hLR; exact hLR

private def connSplitCLE (conn : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (F₁ F₂ : Type*) [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] :
    (((EB × EG) × F₁) × F₂) ≃L[ℝ] ((EB × F₁) × (EG × F₂)) :=
  let dπ : (EB × EG) →L[ℝ] EB := mfderiv (IB.prod IG) IB (principalProj G P) p
  let ev : (EB × EG) →L[ℝ] EG := conn.evalLinear p
  let hL : EB →L[ℝ] (EB × EG) := conn.horizontalLift p
  let rF : EG →L[ℝ] (EB × EG) := rightFundamentalCLM IB IG G P p
  let p1 := (ContinuousLinearMap.fst ℝ (EB × EG) F₁).comp
    (ContinuousLinearMap.fst ℝ ((EB × EG) × F₁) F₂)
  let p2 := (ContinuousLinearMap.snd ℝ (EB × EG) F₁).comp
    (ContinuousLinearMap.fst ℝ ((EB × EG) × F₁) F₂)
  let p3 := ContinuousLinearMap.snd ℝ ((EB × EG) × F₁) F₂
  let f : (((EB × EG) × F₁) × F₂) →L[ℝ] ((EB × F₁) × (EG × F₂)) :=
    ((dπ.comp p1).prod p2).prod ((ev.comp p1).prod p3)
  let q1 := (ContinuousLinearMap.fst ℝ EB F₁).comp (ContinuousLinearMap.fst ℝ (EB × F₁) (EG × F₂))
  let q2 := (ContinuousLinearMap.snd ℝ EB F₁).comp (ContinuousLinearMap.fst ℝ (EB × F₁) (EG × F₂))
  let q3 := (ContinuousLinearMap.fst ℝ EG F₂).comp (ContinuousLinearMap.snd ℝ (EB × F₁) (EG × F₂))
  let q4 := (ContinuousLinearMap.snd ℝ EG F₂).comp (ContinuousLinearMap.snd ℝ (EB × F₁) (EG × F₂))
  let g : ((EB × F₁) × (EG × F₂)) →L[ℝ] (((EB × EG) × F₁) × F₂) :=
    ((hL.comp q1 + rF.comp q3).prod q2).prod q4
  { toLinearMap := f.toLinearMap
    invFun := g
    left_inv := fun ⟨⟨wP, _⟩, _⟩ ↦ Prod.ext (Prod.ext (by
      let w : TangentSpace (IB.prod IG) p := wP
      change conn.horizontalLift p (mfderiv (IB.prod IG) IB (principalProj G P) p w) +
          rightFundamentalCLM IB IG G P p (conn.evalLinear p w) = w
      rw [rightFundamentalCLM_apply]
      exact (conn.eq_horizontalLift_add_fundamental p w).symm) rfl) rfl
    right_inv := fun ⟨⟨v1, _⟩, ⟨Y, _⟩⟩ ↦ Prod.ext (Prod.ext (by
      let v' : TangentSpace IB (principalProj G P p) := v1
      let Y' : GroupLieAlgebra IG G := Y
      change mfderiv (IB.prod IG) IB (principalProj G P) p
          (conn.horizontalLift p v' + rightFundamentalCLM IB IG G P p Y') = v'
      rw [map_add, rightFundamentalCLM_apply, conn.mfderiv_principalProj_horizontalLift,
        mfderiv_principalProj_rightFundamentalVectorField, add_zero]) rfl) (Prod.ext (by
      let v' : TangentSpace IB (principalProj G P p) := v1
      let Y' : GroupLieAlgebra IG G := Y
      change conn.evalLinear p
          (conn.horizontalLift p v' + rightFundamentalCLM IB IG G P p Y') = Y'
      rw [map_add, rightFundamentalCLM_apply, conn.evalLinear_horizontalLift,
        conn.evalLinear_fundamental, zero_add]) rfl)
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }

/-! ### Section 4.2: Trivialization `i_{TTP} : T(TP) ≃ P ×_B T(TB) × 𝔤 × 𝔤 × 𝔤` -/

private theorem mdifferentiableAt_trivTPDiffeomorph_snd
    (conn : PrincipalConnection IB IG G P)
    (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    MDifferentiableAt (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
      (fun u : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (conn.evalLinear u.1 u.2 : EG)) z :=
  ((contMDiff_snd (I := ((IB.prod IG).prod 𝓘(ℝ, EB))) (J := 𝓘(ℝ, EG))).comp
    conn.trivTPDiffeomorph.contMDiff z).mdifferentiableAt (by simp)

/-- Fiberwise continuous linear equivalence
`T_z(TP) ≃L[ℝ] T_{Tπ(z)}(TB) × 𝔤 × 𝔤` induced by `d(i_{TP})_z` (`\eqref{eq:triv_TTP}`). -/
def PrincipalConnection.trivTTPFiberCLE (conn : PrincipalConnection IB IG G P)
    (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    TangentSpace (IB.prod IG).tangent z ≃L[ℝ]
      TangentSpace IB.tangent (tangentMap (IB.prod IG) IB (principalProj G P) z) ×
        (GroupLieAlgebra IG G × GroupLieAlgebra IG G) :=
  ((conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z).trans
    (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
      (conn.trivTPDiffeomorph z))).trans
    ((connSplitCLE conn z.1 EB EG).trans
      ((tangentSpaceCastModel IB.tangent
          (tangentMap (IB.prod IG) IB (principalProj G P) z)).symm.prodCongr
        ((tangentSpaceCastModel IG (1 : G)).symm.prodCongr
          (tangentSpaceCastModel IG (1 : G)).symm)))

@[simp]
theorem PrincipalConnection.trivTTPFiberCLE_apply_fst (conn : PrincipalConnection IB IG G P)
    (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (u : TangentSpace (IB.prod IG).tangent z) :
    (conn.trivTTPFiberCLE z u).1 =
      mfderiv (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) z u := by
  have h1 := mfderiv_pullbackProd_fst_fst conn conn.trivTPDiffeomorph (fun _ ↦ rfl) z u
  have h2 := mfderiv_pullbackProd_fst_snd conn conn.trivTPDiffeomorph
    (ψ := tangentMap (IB.prod IG) IB (principalProj G P))
    (fun _ ↦ TotalSpace.ext rfl (heq_of_eq rfl)) z u
  have h3 := mfderiv_principalProj_comp_bundleProj
    (ψ := tangentMap (IB.prod IG) IB (principalProj G P))
    (fun x ↦ (((contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap
      (n := ∞) (m := ∞) le_rfl) x).mdifferentiableAt (by simp))
    (fun _ ↦ rfl) z u
  have hstep : (conn.trivTTPFiberCLE z u).1 =
      (mfderiv (IB.prod IG) IB (principalProj G P) z.1
        (mfderiv (IB.prod IG).tangent (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
          conn.trivTPDiffeomorph z u).1.1,
      (mfderiv (IB.prod IG).tangent (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
        conn.trivTPDiffeomorph z u).1.2) := by
    rw [trivTTPFiberCLE]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    have hm := DFunLike.congr_fun
      (conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := z)) u
    exact congrArg (fun x ↦ (tangentSpaceCastModel IB.tangent
      (tangentMap (IB.prod IG) IB (principalProj G P) z)).symm
      ((connSplitCLE conn z.1 EB EG)
        (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
          (conn.trivTPDiffeomorph z) x)).1) hm
  exact hstep.trans (Prod.ext (by rw [h1, h3]) h2)

@[simp]
theorem PrincipalConnection.trivTTPFiberCLE_apply_snd_fst (conn : PrincipalConnection IB IG G P)
    (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (u : TangentSpace (IB.prod IG).tangent z) :
    (conn.trivTTPFiberCLE z u).2.1 =
      conn.evalLinear z.1
        (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj z u) := by
  have h1 := mfderiv_pullbackProd_fst_fst conn conn.trivTPDiffeomorph (fun _ ↦ rfl) z u
  have hstep : (conn.trivTTPFiberCLE z u).2.1 =
      conn.evalLinear z.1
        (mfderiv (IB.prod IG).tangent (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
          conn.trivTPDiffeomorph z u).1.1 := by
    rw [trivTTPFiberCLE]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    have hm := DFunLike.congr_fun
      (conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := z)) u
    exact congrArg (fun x ↦ (tangentSpaceCastModel IG (1 : G)).symm
      ((connSplitCLE conn z.1 EB EG)
        (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
          (conn.trivTPDiffeomorph z) x)).2.1) hm
  rw [hstep, h1]

@[simp]
theorem PrincipalConnection.trivTTPFiberCLE_apply_snd_snd (conn : PrincipalConnection IB IG G P)
    (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (u : TangentSpace (IB.prod IG).tangent z) :
    (conn.trivTTPFiberCLE z u).2.2 =
      mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
        (fun x : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (conn.evalLinear x.1 x.2 : EG)) z u := by
  have hstep : ((conn.trivTTPFiberCLE z u).2.2 : EG) =
      (mfderiv (IB.prod IG).tangent (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
        conn.trivTPDiffeomorph z u).2 := by
    rw [trivTTPFiberCLE]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    have hm := DFunLike.congr_fun
      (conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := z)) u
    exact congrArg (fun x ↦ ((connSplitCLE conn z.1 EB EG)
      (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
        (conn.trivTPDiffeomorph z) x)).2.2) hm
  exact hstep.trans (mfderiv_pullbackProd_snd conn conn.trivTPDiffeomorph z u)

theorem PrincipalConnection.trivTTPFiberCLE_symm_apply (conn : PrincipalConnection IB IG G P)
    (z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (V : TangentSpace IB.tangent (tangentMap (IB.prod IG) IB (principalProj G P) z))
    (Y Z : GroupLieAlgebra IG G) :
    (conn.trivTTPFiberCLE z).symm (V, (Y, Z)) =
      mfderiv (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) (IB.prod IG).tangent
        conn.trivTPDiffeomorph.symm (conn.trivTPDiffeomorph z)
        ((conn.horizontalLift z.1 V.1 + rightFundamentalCLM IB IG G P z.1 Y, V.2), (Z : EG)) := by
  let w : TangentSpace (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) (conn.trivTPDiffeomorph z) :=
    (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
      (conn.trivTPDiffeomorph z)).symm
      (((conn.horizontalLift z.1 (tangentSpaceCastModel IB.tangent _ V).1 +
          rightFundamentalCLM IB IG G P z.1 Y : EB × EG),
        (tangentSpaceCastModel IB.tangent _ V).2), (Z : EG))
  apply (conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z).injective
  have hL : (conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z)
      ((conn.trivTTPFiberCLE z).symm (V, (Y, Z))) = w := by
    rw [trivTTPFiberCLE, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hR : (conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z)
      (mfderiv (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) (IB.prod IG).tangent
        conn.trivTPDiffeomorph.symm (conn.trivTPDiffeomorph z) w) = w := by
    have hm := DFunLike.congr_fun
      (conn.trivTPDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := z))
      (mfderiv (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) (IB.prod IG).tangent
        conn.trivTPDiffeomorph.symm (conn.trivTPDiffeomorph z) w)
    exact hm.trans (conn.trivTPDiffeomorph.mfderiv_apply_mfderiv_symm_apply (by simp) z w)
  exact hL.trans hR.symm

/-- Inverse map of `i_{TTP}`: lifts `(p, V, X, Y, Z)` back into `T(TP)` via `T(i_{TP}⁻¹)`. -/
def PrincipalConnection.trivTTPInv (conn : PrincipalConnection IB IG G P)
    (q : TrivDoubleTangent IB IG G P) :
    TangentBundle (IB.prod IG).tangent (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :=
  let z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
    conn.trivTP.symm ⟨q.point, q.base_eq ▸ q.ttang.1.2, q.alg₁⟩
  ⟨z, (conn.trivTTPFiberCLE z).symm (q.ttang.2, (q.alg₂, q.alg₃))⟩

private theorem trivTTP_left_inv (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    conn.trivTTPInv
      { point := w.1.1
        ttang := tangentMap (IB.prod IG).tangent IB.tangent
          (tangentMap (IB.prod IG) IB (principalProj G P)) w
        base_eq := rfl
        alg₁ := conn.evalLinear w.1.1 w.1.2
        alg₂ := conn.evalLinear w.1.1
          (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj w.1 w.2)
        alg₃ := mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
          (fun z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
            (conn.evalLinear z.1 z.2 : EG)) w.1 w.2 } = w := by
  have hz : conn.trivTP.symm ⟨w.1.1, mfderiv (IB.prod IG) IB (principalProj G P) w.1.1 w.1.2,
      conn.evalLinear w.1.1 w.1.2⟩ = w.1 := conn.trivTP.symm_apply_apply w.1
  have hgen : ∀ (z₁ z₂ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (h : z₁ = z₂)
      (u : TangentSpace (IB.prod IG).tangent z₂)
      (a : TangentSpace IB.tangent (tangentMap (IB.prod IG) IB (principalProj G P) z₁) ×
        (GroupLieAlgebra IG G × GroupLieAlgebra IG G)),
      (a : (EB × EB) × (EG × EG)) = conn.trivTTPFiberCLE z₂ u →
      (⟨z₁, (conn.trivTTPFiberCLE z₁).symm a⟩ :
        TangentBundle (IB.prod IG).tangent
          (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) = ⟨z₂, u⟩ := by
    rintro z₁ _ rfl u a ha
    have ha' : a = conn.trivTTPFiberCLE z₁ u := ha
    rw [ha', (conn.trivTTPFiberCLE z₁).symm_apply_apply]
  refine hgen _ w.1 hz w.2 _ ?_
  exact (Prod.ext (conn.trivTTPFiberCLE_apply_fst w.1 w.2)
    (Prod.ext (conn.trivTTPFiberCLE_apply_snd_fst w.1 w.2)
      (conn.trivTTPFiberCLE_apply_snd_snd w.1 w.2))).symm

/-- Double tangent bundle trivialization `i_{TTP} : T(TP) ≃ P ×_B T(TB) × 𝔤 × 𝔤 × 𝔤`
(`\eqref{eq:triv_TTP}`), induced functorially from `T(i_{TP})`. -/
def PrincipalConnection.trivTTP (conn : PrincipalConnection IB IG G P) :
    TangentBundle (IB.prod IG).tangent (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) ≃
      TrivDoubleTangent IB IG G P where
  toFun w :=
    { point := w.1.1
      ttang := tangentMap (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) w
      base_eq := rfl
      alg₁ := conn.evalLinear w.1.1 w.1.2
      alg₂ := conn.evalLinear w.1.1
        (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj w.1 w.2)
      alg₃ := mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
        (fun z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (conn.evalLinear z.1 z.2 : EG)) w.1 w.2 }
  invFun := conn.trivTTPInv
  left_inv := trivTTP_left_inv conn
  right_inv q := by
    rcases q with ⟨p, ⟨⟨b, vB⟩, V⟩, hbase, X, Y, Z⟩
    dsimp only at hbase; subst hbase
    set z := conn.trivTP.symm ⟨p, vB, X⟩
    have hz_v : mfderiv (IB.prod IG) IB (principalProj G P) z.1 z.2 = vB :=
      congrArg TrivTangent.vec (conn.trivTP.apply_symm_apply ⟨p, vB, X⟩)
    have hz_X : conn.evalLinear z.1 z.2 = X :=
      congrArg TrivTangent.alg (conn.trivTP.apply_symm_apply ⟨p, vB, X⟩)
    set u := (conn.trivTTPFiberCLE z).symm (V, (Y, Z))
    have hu := (conn.trivTTPFiberCLE z).apply_symm_apply (V, (Y, Z))
    have hV2 : mfderiv (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) z u = V := by
      have h := congrArg Prod.fst hu; rwa [trivTTPFiberCLE_apply_fst] at h
    have hY : conn.evalLinear z.1
        (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj z u) = Y := by
      have h := congrArg (fun x ↦ x.2.1) hu; rwa [trivTTPFiberCLE_apply_snd_fst] at h
    have hZ : mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
        (fun x : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (conn.evalLinear x.1 x.2 : EG)) z u = Z := by
      have h := congrArg (fun x ↦ x.2.2) hu; rwa [trivTTPFiberCLE_apply_snd_snd] at h
    exact TrivDoubleTangent.ext rfl
      (TotalSpace.ext (TotalSpace.ext rfl (heq_of_eq hz_v)) (heq_of_eq hV2)) hz_X hY hZ

@[simp]
theorem PrincipalConnection.trivTTP_point (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTP w).point = w.1.1 := by rfl

@[simp]
theorem PrincipalConnection.trivTTP_ttang (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTP w).ttang =
      tangentMap (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) w := by rfl

@[simp]
theorem PrincipalConnection.trivTTP_alg₁ (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTP w).alg₁ = conn.evalLinear w.1.1 w.1.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTTP_alg₂ (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTP w).alg₂ =
      conn.evalLinear w.1.1
        (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj w.1 w.2) := by rfl

@[simp]
theorem PrincipalConnection.trivTTP_alg₃ (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTP w).alg₃ =
      mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
        (fun z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (conn.evalLinear z.1 z.2 : EG)) w.1 w.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTTP_symm_proj (conn : PrincipalConnection IB IG G P)
    (q : TrivDoubleTangent IB IG G P) :
    (conn.trivTTP.symm q).1 = conn.trivTP.symm ⟨q.point, q.base_eq ▸ q.ttang.1.2, q.alg₁⟩ := by
  rfl

@[simp]
theorem PrincipalConnection.trivTTP_symm_snd (conn : PrincipalConnection IB IG G P)
    (q : TrivDoubleTangent IB IG G P) :
    (conn.trivTTP.symm q).2 =
      (conn.trivTTPFiberCLE (conn.trivTP.symm ⟨q.point, q.base_eq ▸ q.ttang.1.2, q.alg₁⟩)).symm
        (q.ttang.2, (q.alg₂, q.alg₃)) := by rfl

/-- Compatibility of `i_{TTP}` with `tangentMap i_{TP}` (`main.tex` L367–378). -/
theorem PrincipalConnection.tangentMap_trivTPDiffeomorph_eq
    (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    tangentMap (IB.prod IG).tangent (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
      conn.trivTPDiffeomorph w =
      ⟨(TotalSpace.mk' EB (E := Bundle.Pullback
          (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) (TangentSpace IB))
          (conn.trivTTP w).point
          (((conn.trivTTP w).base_eq ▸ (conn.trivTTP w).ttang.1.2 :
            TangentSpace IB (principalProj G P (conn.trivTTP w).point)) :
            Bundle.Pullback (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
              (TangentSpace IB) (conn.trivTTP w).point),
        ((conn.trivTTP w).alg₁ : EG)),
      ((conn.horizontalLift (conn.trivTTP w).point
          ((conn.trivTTP w).base_eq ▸ (conn.trivTTP w).ttang.2.1) +
        rightFundamentalCLM IB IG G P (conn.trivTTP w).point (conn.trivTTP w).alg₂,
        (conn.trivTTP w).ttang.2.2),
       ((conn.trivTTP w).alg₃ : EG))⟩ := by
  have h1 := mfderiv_pullbackProd_fst_fst conn conn.trivTPDiffeomorph (fun _ ↦ rfl) w.1 w.2
  have h2 := mfderiv_pullbackProd_fst_snd conn conn.trivTPDiffeomorph
    (ψ := tangentMap (IB.prod IG) IB (principalProj G P))
    (fun _ ↦ TotalSpace.ext rfl (heq_of_eq rfl)) w.1 w.2
  have h3 := mfderiv_pullbackProd_snd conn conn.trivTPDiffeomorph w.1 w.2
  have hproj := mfderiv_principalProj_comp_bundleProj
    (ψ := tangentMap (IB.prod IG) IB (principalProj G P))
    (fun x ↦ (((contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap
      (n := ∞) (m := ∞) le_rfl) x).mdifferentiableAt (by simp))
    (fun _ ↦ rfl) w.1 w.2
  refine TotalSpace.ext rfl (heq_of_eq (Prod.ext (Prod.ext ?_ ?_) ?_))
  · change (mfderiv (IB.prod IG).tangent (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG))
        conn.trivTPDiffeomorph w.1 w.2).1.1 =
      conn.horizontalLift w.1.1 (mfderiv (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) w.1 w.2).1 +
      rightFundamentalCLM IB IG G P w.1.1 (conn.evalLinear w.1.1
        (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj w.1 w.2))
    rw [h1, ← hproj, rightFundamentalCLM_apply]
    exact conn.eq_horizontalLift_add_fundamental w.1.1 _
  · exact h2
  · exact h3

/-- Primary double vector bundle projection of `T(TP)` under `i_{TTP}` (`main.tex` L384):
`i_{TP}(τ_{TP}(w)) = (p, τ_{TB}(V), X)`. -/
theorem PrincipalConnection.trivTP_tauTM_eq
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    conn.trivTP (tauTM (IB.prod IG) (conn.trivTTP.symm q)) =
      ⟨q.point, q.base_eq ▸ (tauTM IB q.ttang).2, q.alg₁⟩ := by
  rcases q with ⟨p, ⟨⟨b, vB⟩, V⟩, hbase, X, Y, Z⟩
  dsimp only at hbase; subst hbase
  rw [tauTM_apply, trivTTP_symm_proj, tauTM_apply]
  exact conn.trivTP.apply_symm_apply ⟨p, vB, X⟩

/-- Secondary double vector bundle projection of `T(TP)` under `i_{TTP}` (`main.tex` L384):
`i_{TP}(Tτ_P(w)) = (p, Tτ_B(V), Y)`. -/
theorem PrincipalConnection.trivTP_tangentTauM_eq
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleTangent IB IG G P) :
    conn.trivTP (tangentTauM (IB.prod IG) (conn.trivTTP.symm q)) =
      ⟨q.point, q.base_eq ▸ (tangentTauM IB q.ttang).2, q.alg₂⟩ := by
  have h1 := conn.trivTTP.apply_symm_apply q
  rcases q with ⟨p, ⟨⟨b, vB⟩, V⟩, hbase, X, Y, Z⟩
  dsimp only at hbase; subst hbase
  set w := conn.trivTTP.symm ⟨p, ⟨⟨principalProj G P p, vB⟩, V⟩, rfl, X, Y, Z⟩
  have hp : w.1.1 = p := congrArg TrivDoubleTangent.point h1
  have hV : tangentMap (IB.prod IG).tangent IB.tangent
      (tangentMap (IB.prod IG) IB (principalProj G P)) w = ⟨⟨principalProj G P p, vB⟩, V⟩ :=
    congrArg TrivDoubleTangent.ttang h1
  have hY : conn.evalLinear w.1.1 (mfderiv (IB.prod IG).tangent (IB.prod IG)
      Bundle.TotalSpace.proj w.1 w.2) = Y := congrArg TrivDoubleTangent.alg₂ h1
  have htau_snd : (tangentTauM (IB.prod IG) w).2 =
      mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj w.1 w.2 := by
    apply (tangentSpaceCastModel (IB.prod IG) w.1.1).injective
    rw [tangentTauM_snd, Bundle.mfderiv_proj (IB := IB.prod IG)]; rfl
  refine TrivTangent.ext (by rw [trivTP_point, tangentTauM_proj, hp]) ?_
    (by rw [trivTP_alg, tangentTauM_proj, htau_snd]; exact hY)
  rw [trivTP_vec, tangentTauM_proj, htau_snd]
  have hproj := mfderiv_principalProj_comp_bundleProj
    (ψ := tangentMap (IB.prod IG) IB (principalProj G P))
    (fun x ↦ (((contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap
      (n := ∞) (m := ∞) le_rfl) x).mdifferentiableAt (by simp))
    (fun _ ↦ rfl) w.1 w.2
  have h2 := congrArg (fun x : TangentBundle IB.tangent (TangentBundle IB B) ↦ x.2.1) hV
  have hR : tangentSpaceCastModel IB (principalProj G P p)
      (tangentTauM IB ⟨⟨principalProj G P p, vB⟩, V⟩).2 = V.1 := tangentTauM_snd IB _
  apply (tangentSpaceCastModel IB (principalProj G P p)).injective
  rw [hR, ← h2]
  exact hproj

/-- Core addition in `T(TP)` under `i_{TTP}` (`main.tex` L385, L457): adding a core element
`c = (p, u_B, 0, 0, Z')` adds `u_B` in the core of `T(TB)` and `Z'` in the third `𝔤` factor. -/
theorem PrincipalConnection.trivTTP_coreAdd (conn : PrincipalConnection IB IG G P)
    (w : TangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)))
    (uB : TangentSpace IB (principalProj G P w.1.1)) (Z' : GroupLieAlgebra IG G) :
    let c : TangentSpace (IB.prod IG) w.1.1 :=
      conn.horizontalLift w.1.1 uB + rightFundamentalVectorField (IB.prod IG) Z' w.1.1
    (conn.trivTTP (coreAdd (IB.prod IG) w c)).point = (conn.trivTTP w).point ∧
    (conn.trivTTP (coreAdd (IB.prod IG) w c)).ttang =
      coreAdd IB (conn.trivTTP w).ttang uB ∧
    (conn.trivTTP (coreAdd (IB.prod IG) w c)).alg₁ = (conn.trivTTP w).alg₁ ∧
    (conn.trivTTP (coreAdd (IB.prod IG) w c)).alg₂ = (conn.trivTTP w).alg₂ ∧
    (conn.trivTTP (coreAdd (IB.prod IG) w c)).alg₃ = (conn.trivTTP w).alg₃ + Z' := by
  intro c
  have hcore_eq := coreAdd_eq_add_verticalLift (IB.prod IG) w c
  have hcurve0 : (TotalSpace.mk' (EB × EG) w.1.1 (w.1.2 + (0 : ℝ) • c) :
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) = w.1 :=
    TotalSpace.ext rfl (heq_of_eq (by rw [zero_smul, add_zero]))
  have hTT : tangentMap (IB.prod IG).tangent IB.tangent
      (tangentMap (IB.prod IG) IB (principalProj G P)) (coreAdd (IB.prod IG) w c) =
      coreAdd IB (conn.trivTTP w).ttang uB := by
    have hmd := ((contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap
      (n := ∞) (m := ∞) (by simp) w.1).mdifferentiableAt (by simp)
    have hproj_c : mfderiv (IB.prod IG) IB (principalProj G P) w.1.1 c = uB := by
      dsimp only [c]; rw [map_add, conn.mfderiv_principalProj_horizontalLift,
        mfderiv_principalProj_rightFundamentalVectorField, add_zero]
    rw [hcore_eq, trivTTP_ttang]
    refine TotalSpace.ext (by rfl) (heq_of_eq ?_)
    have hvert : (mfderiv (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) w.1
        (verticalLiftVec (IB.prod IG) w.1.2 c) : EB × EB) =
        ((0 : EB), tangentSpaceCastModel IB (principalProj G P w.1.1) uB) := by
      have hmd0 : HasMFDerivAt (IB.prod IG).tangent IB.tangent
          (tangentMap (IB.prod IG) IB (principalProj G P))
          (TotalSpace.mk' (EB × EG) w.1.1 (w.1.2 + (0 : ℝ) • c))
          (mfderiv (IB.prod IG).tangent IB.tangent
            (tangentMap (IB.prod IG) IB (principalProj G P)) w.1) := hcurve0.symm ▸ hmd.hasMFDerivAt
      have hcomp := hmd0.comp (0 : ℝ) (hasMFDerivAt_verticalLift (IB.prod IG) w.1.2 c)
      have hmap : (tangentMap (IB.prod IG) IB (principalProj G P) ∘
          fun t : ℝ ↦ TotalSpace.mk' (EB × EG) w.1.1 (w.1.2 + t • c)) =
          fun t : ℝ ↦ TotalSpace.mk' EB (principalProj G P w.1.1)
            (mfderiv (IB.prod IG) IB (principalProj G P) w.1.1 w.1.2 + t • uB) := by
        funext t; refine TotalSpace.ext rfl (heq_of_eq ?_)
        change mfderiv (IB.prod IG) IB (principalProj G P) w.1.1 (w.1.2 + t • c) = _
        rw [map_add, map_smul, hproj_c]
      rw [hmap] at hcomp
      have h1 := DFunLike.congr_fun
        (hcomp.mfderiv.symm.trans (hasMFDerivAt_verticalLift IB
          (mfderiv (IB.prod IG) IB (principalProj G P) w.1.1 w.1.2) uB).mfderiv)
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
      change (mfderiv (IB.prod IG).tangent IB.tangent
          (tangentMap (IB.prod IG) IB (principalProj G P)) w.1
          (((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLiftVec (IB.prod IG) w.1.2 c)) (1 : ℝ)) : EB × EB) =
        (((1 : ℝ →L[ℝ] ℝ).smulRight
          ((0 : EB), tangentSpaceCastModel IB (principalProj G P w.1.1) uB)) (1 : ℝ)) at h1
      simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using h1
    have hadd := (mfderiv (IB.prod IG).tangent IB.tangent
      (tangentMap (IB.prod IG) IB (principalProj G P)) w.1).map_add
      w.2 (verticalLiftVec (IB.prod IG) w.1.2 c)
    let lhs_v : EB × EB := mfderiv (IB.prod IG).tangent IB.tangent
      (tangentMap (IB.prod IG) IB (principalProj G P)) w.1 w.2
    have hadd_eb : (mfderiv (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) w.1
        (w.2 + verticalLiftVec (IB.prod IG) w.1.2 c) : EB × EB) =
      lhs_v + ((0 : EB), tangentSpaceCastModel IB (principalProj G P w.1.1) uB) :=
      (congrArg (fun x : TangentSpace IB.tangent _ ↦ (show EB × EB from x)) hadd).trans
        (congrArg (lhs_v + ·) hvert)
    change (mfderiv (IB.prod IG).tangent IB.tangent
        (tangentMap (IB.prod IG) IB (principalProj G P)) w.1
        (w.2 + verticalLiftVec (IB.prod IG) w.1.2 c) : EB × EB) =
      (lhs_v.1, lhs_v.2 + tangentSpaceCastModel IB (principalProj G P w.1.1) uB)
    rw [hadd_eb]
    exact Prod.ext (add_zero _) rfl
  have halg₃ : (conn.trivTTP (coreAdd (IB.prod IG) w c)).alg₃ = (conn.trivTTP w).alg₃ + Z' := by
    rw [trivTTP_alg₃, trivTTP_alg₃, hcore_eq]
    let c₀ : EG := conn.evalLinear w.1.1 w.1.2
    let z₀ : EG := Z'
    let fω : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → EG :=
      fun z ↦ conn.evalLinear z.1 z.2
    have hZ : (mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) fω w.1
        (verticalLiftVec (IB.prod IG) w.1.2 c) : EG) = z₀ := by
      have hmd0 : HasMFDerivAt (IB.prod IG).tangent 𝓘(ℝ, EG) fω
          (TotalSpace.mk' (EB × EG) w.1.1 (w.1.2 + (0 : ℝ) • c))
          (mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) fω w.1) :=
        hcurve0.symm ▸ (mdifferentiableAt_trivTPDiffeomorph_snd conn w.1).hasMFDerivAt
      have hcomp := hmd0.comp (0 : ℝ) (hasMFDerivAt_verticalLift (IB.prod IG) w.1.2 c)
      have hmap : (fω ∘ fun t : ℝ ↦ TotalSpace.mk' (EB × EG) w.1.1 (w.1.2 + t • c)) =
          fun t : ℝ ↦ c₀ + t • z₀ := by
        funext t
        change (conn.evalLinear w.1.1
          (w.1.2 + t • (conn.horizontalLift w.1.1 uB +
            rightFundamentalVectorField (IB.prod IG) Z' w.1.1)) : EG) = c₀ + t • z₀
        rw [map_add, map_smul, map_add, conn.evalLinear_horizontalLift,
          conn.evalLinear_fundamental, zero_add]; rfl
      have hlin' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EG) (fun t : ℝ ↦ c₀ + t • z₀) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight z₀) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const z₀ |>.const_add c₀).congr_deriv
          (one_smul ℝ z₀)).hasFDerivAt.hasMFDerivAt
      rw [hmap] at hcomp
      have h1 := DFunLike.congr_fun (hcomp.mfderiv.symm.trans hlin'.mfderiv)
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
      change (mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) fω w.1
          (((1 : ℝ →L[ℝ] ℝ).smulRight (verticalLiftVec (IB.prod IG) w.1.2 c)) (1 : ℝ)) : EG) =
        ((1 : ℝ →L[ℝ] ℝ).smulRight z₀) (1 : ℝ) at h1
      simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using h1
    have hadd_fω := (mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) fω w.1).map_add
      w.2 (verticalLiftVec (IB.prod IG) w.1.2 c)
    exact (congrArg (fun x : TangentSpace 𝓘(ℝ, EG) (fω w.1) ↦ (show EG from x)) hadd_fω).trans
      (congrArg ((show EG from mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) fω w.1 w.2) + ·) hZ)
  have halg₂ : (conn.trivTTP (coreAdd (IB.prod IG) w c)).alg₂ = (conn.trivTTP w).alg₂ := by
    rw [trivTTP_alg₂, trivTTP_alg₂, hcore_eq]
    change conn.evalLinear w.1.1 (mfderiv (IB.prod IG).tangent (IB.prod IG)
        Bundle.TotalSpace.proj w.1 (w.2 + verticalLiftVec (IB.prod IG) w.1.2 c)) =
      conn.evalLinear w.1.1 (mfderiv (IB.prod IG).tangent (IB.prod IG)
        Bundle.TotalSpace.proj w.1 w.2)
    rw [map_add, Bundle.mfderiv_proj (IB := IB.prod IG)]
    change conn.evalLinear w.1.1 (w.2.1 + (verticalLiftVec (IB.prod IG) w.1.2 c).1) =
      conn.evalLinear w.1.1 w.2.1
    rw [verticalLiftVec_fst, add_zero]
  refine ⟨by rw [trivTTP_point, trivTTP_point, coreAdd_proj], hTT,
    by rw [trivTTP_alg₁, trivTTP_alg₁, coreAdd_proj], halg₂, halg₃⟩

/-- Special vector field formula (`main.tex` L421–428): for `X⃗ = χ^H + σ(A)`,
`i_{TP}(X⃗(p)) = (p, χ(π(p)), A)` and `i_{TTP}(T X⃗ (i_{TP}⁻¹(p, v, Y))) = (p, Tχ(v), A, Y, 0)`. -/
theorem PrincipalConnection.trivTP_and_trivTTP_horizontalPlusFundamental
    (conn : PrincipalConnection IB IG G P)
    (χ : ∀ b : B, TangentSpace IB b)
    (hχ : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (χ b) : TangentBundle IB B)))
    (A : GroupLieAlgebra IG G)
    (p : ManifoldTotalSpace G P) (v : TangentSpace IB (principalProj G P p))
    (Y : GroupLieAlgebra IG G) :
    let Xvec : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q :=
      fun q ↦ conn.horizontalLiftField χ q + rightFundamentalVectorField (IB.prod IG) A q
    let Xsec : ManifoldTotalSpace G P → TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
      fun q ↦ TotalSpace.mk' (EB × EG) q (Xvec q)
    conn.trivTP (Xsec p) = ⟨p, χ (principalProj G P p), A⟩ ∧
    conn.trivTTP (tangentMap (IB.prod IG) (IB.prod IG).tangent Xsec
      (conn.trivTP.symm ⟨p, v, Y⟩)) =
      { point := p
        ttang := tangentMap IB IB.tangent
          (fun b ↦ (TotalSpace.mk' EB b (χ b) : TangentBundle IB B))
          ⟨principalProj G P p, v⟩
        base_eq := rfl
        alg₁ := A
        alg₂ := Y
        alg₃ := 0 } := by
  intro Xvec Xsec
  have hXvec_eq : conn.trivTP (Xsec p) = ⟨p, χ (principalProj G P p), A⟩ := by
    refine TrivTangent.ext rfl ?_ ?_
    · change mfderiv (IB.prod IG) IB (principalProj G P) p
          (conn.horizontalLiftField χ p + rightFundamentalVectorField (IB.prod IG) A p) = _
      rw [map_add, horizontalLiftField_apply, conn.mfderiv_principalProj_horizontalLift,
        mfderiv_principalProj_rightFundamentalVectorField, add_zero]
    · change conn.evalLinear p
          (conn.horizontalLiftField χ p + rightFundamentalVectorField (IB.prod IG) A p) = _
      rw [map_add, horizontalLiftField_apply, conn.evalLinear_horizontalLift,
        conn.evalLinear_fundamental, zero_add]
  refine ⟨hXvec_eq, ?_⟩
  have hmdXsec : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent Xsec p :=
    ((conn.contMDiffAt_horizontalLiftField (hχ _)).add_sectionAlong
      (contMDiffAt_totalSpaceMk_rightFundamentalVectorField contMDiffAt_id
        contMDiffAt_const)).mdifferentiableAt (by simp)
  have hTproj : tangentMap (IB.prod IG) IB (principalProj G P) ∘ Xsec =
      (fun b ↦ (TotalSpace.mk' EB b (χ b) : TangentBundle IB B)) ∘ principalProj G P := by
    funext q; refine TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv (IB.prod IG) IB (principalProj G P) q
        (conn.horizontalLiftField χ q + rightFundamentalVectorField (IB.prod IG) A q) =
      χ (principalProj G P q)
    rw [map_add, horizontalLiftField_apply, conn.mfderiv_principalProj_horizontalLift,
      mfderiv_principalProj_rightFundamentalVectorField, add_zero]
  have httang : tangentMap (IB.prod IG).tangent IB.tangent
      (tangentMap (IB.prod IG) IB (principalProj G P))
      (tangentMap (IB.prod IG) (IB.prod IG).tangent Xsec (conn.trivTP.symm ⟨p, v, Y⟩)) =
      tangentMap IB IB.tangent (fun b ↦ (TotalSpace.mk' EB b (χ b) : TangentBundle IB B))
        ⟨principalProj G P p, v⟩ := by
    have hcomp1 := tangentMap_comp_at (I := IB.prod IG) (I' := (IB.prod IG).tangent)
      (I'' := IB.tangent) (conn.trivTP.symm ⟨p, v, Y⟩)
      ((((contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap
        (n := ∞) (m := ∞) (by simp)) (Xsec p)).mdifferentiableAt (by simp)) hmdXsec
    have hcomp2 := tangentMap_comp_at (I := IB.prod IG) (I' := IB) (I'' := IB.tangent)
      (conn.trivTP.symm ⟨p, v, Y⟩) ((hχ _).mdifferentiableAt (by simp))
      ((contMDiff_principalProj IB IG G P ∞ p).mdifferentiableAt (by simp))
    rw [← hcomp1, hTproj, hcomp2]; congr 1
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv (IB.prod IG) IB (principalProj G P) p (conn.trivTP.symm ⟨p, v, Y⟩).2 = v
    rw [trivTP_symm_snd, map_add, conn.mfderiv_principalProj_horizontalLift,
      mfderiv_principalProj_rightFundamentalVectorField, add_zero]
  have halg₂ : conn.evalLinear p
      (mfderiv (IB.prod IG).tangent (IB.prod IG) Bundle.TotalSpace.proj (Xsec p)
        (mfderiv (IB.prod IG) (IB.prod IG).tangent Xsec p (conn.trivTP.symm ⟨p, v, Y⟩).2)) = Y := by
    have hcomp := mfderiv_comp_apply p
      (Bundle.mdifferentiableAt_proj (IB := IB.prod IG) (F := EB × EG)
        (E := TangentSpace (IB.prod IG)) (p := Xsec p)) hmdXsec (conn.trivTP.symm ⟨p, v, Y⟩).2
    have hproj_id : Bundle.TotalSpace.proj ∘ Xsec = id := rfl
    change mfderiv (IB.prod IG) (IB.prod IG) (Bundle.TotalSpace.proj ∘ Xsec) p _ = _ at hcomp
    rw [hproj_id, mfderiv_id] at hcomp; rw [← hcomp]
    change conn.evalLinear p (conn.trivTP.symm ⟨p, v, Y⟩).2 = Y
    rw [trivTP_symm_snd, map_add, conn.evalLinear_horizontalLift, conn.evalLinear_fundamental,
      zero_add]
  have halg₃ : (mfderiv (IB.prod IG).tangent 𝓘(ℝ, EG) (M' := EG)
      (fun z : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        (conn.evalLinear z.1 z.2 : EG)) (Xsec p)
      (mfderiv (IB.prod IG) (IB.prod IG).tangent Xsec p (conn.trivTP.symm ⟨p, v, Y⟩).2) : EG) =
      (0 : EG) := by
    have hcomp := mfderiv_comp_apply p (mdifferentiableAt_trivTPDiffeomorph_snd conn (Xsec p))
      hmdXsec (conn.trivTP.symm ⟨p, v, Y⟩).2
    have hconst : (fun q : ManifoldTotalSpace G P ↦
        (conn.evalLinear (Xsec q).1 (Xsec q).2 : EG)) = fun _ ↦ (A : EG) := by
      funext q; change (conn.evalLinear q (conn.horizontalLiftField χ q +
        rightFundamentalVectorField (IB.prod IG) A q) : EG) = A
      rw [map_add, horizontalLiftField_apply, conn.evalLinear_horizontalLift,
        conn.evalLinear_fundamental, zero_add]
    have hmf := congrArg (fun f : ManifoldTotalSpace G P → EG ↦
      (mfderiv (IB.prod IG) 𝓘(ℝ, EG) (M' := EG) f p (conn.trivTP.symm ⟨p, v, Y⟩).2 : EG)) hconst
    rw [← hcomp]
    exact hmf.trans (by
      rw [mfderiv_const (I := IB.prod IG) (I' := 𝓘(ℝ, EG)) (M' := EG) (c := (A : EG))]; rfl)
  exact TrivDoubleTangent.ext rfl httang (congrArg TrivTangent.alg hXvec_eq) halg₂ halg₃

/-! ### Section 4.4–4.5: Trivialization `i_{TT^*P}` and curve-derivative pairing -/

/-- Base projection `T^*P → T^*B` sending `α ↦ α ∘ horizontalLift` (`main.tex` L468). -/
def PrincipalConnection.cotangentHorProj (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) : CotangentBundle IB B :=
  TotalSpace.mk' (EB →L[ℝ] ℝ) (E := fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ)
    (principalProj G P α.proj) (α.2.comp (conn.horizontalLift α.proj))

@[simp]
theorem PrincipalConnection.cotangentHorProj_apply (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    conn.cotangentHorProj α =
      TotalSpace.mk' (EB →L[ℝ] ℝ) (E := fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ)
        (principalProj G P α.proj) (α.2.comp (conn.horizontalLift α.proj)) := by rfl

private theorem contMDiff_cotangentHorProj (conn : PrincipalConnection IB IG G P) :
    ContMDiff ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) ∞ conn.cotangentHorProj :=
  ((Bundle.Pullback.contMDiff_lift conn.principalProjContMDiffMap
    (contMDiff_principalProj IB IG G P ∞)).comp contMDiff_fst).comp
    conn.trivTStarPDiffeomorph.contMDiff

/-- Fiberwise continuous linear equivalence
`T_α(T^*P) ≃L[ℝ] T_{α_B}(T^*B) × 𝔤 × 𝔤^*` induced by `d(i_{T^*P})_α` (`main.tex` L472). -/
def PrincipalConnection.trivTTStarPFiberCLE (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    TangentSpace ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) α ≃L[ℝ]
      TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (conn.cotangentHorProj α) ×
        (GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G)) :=
  ((conn.trivTStarPDiffeomorph.mfderivToContinuousLinearEquiv (by simp) α).trans
    (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
      (conn.trivTStarPDiffeomorph α))).trans
    ((connSplitCLE conn α.1 (EB →L[ℝ] ℝ) (EG →L[ℝ] ℝ)).trans
      ((tangentSpaceCastModel (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (conn.cotangentHorProj α)).symm.prodCongr
        ((tangentSpaceCastModel IG (1 : G)).symm.prodCongr
          (ContinuousLinearEquiv.refl ℝ (EG →L[ℝ] ℝ)))))

@[simp]
theorem PrincipalConnection.trivTTStarPFiberCLE_apply_fst (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) α) :
    (conn.trivTTStarPFiberCLE α u).1 =
      mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
        conn.cotangentHorProj α u := by
  have h1 := mfderiv_pullbackProd_fst_fst conn conn.trivTStarPDiffeomorph (fun _ ↦ rfl) α u
  have h2 := mfderiv_pullbackProd_fst_snd conn conn.trivTStarPDiffeomorph
    (ψ := conn.cotangentHorProj) (fun _ ↦ rfl) α u
  have h3 := mfderiv_principalProj_comp_bundleProj (ψ := conn.cotangentHorProj)
    (fun x ↦ (contMDiff_cotangentHorProj conn x).mdifferentiableAt (by simp))
    (fun _ ↦ rfl) α u
  have hstep : (conn.trivTTStarPFiberCLE α u).1 =
      (mfderiv (IB.prod IG) IB (principalProj G P) α.1
        (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
          (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
          conn.trivTStarPDiffeomorph α u).1.1,
      (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
        conn.trivTStarPDiffeomorph α u).1.2) := by
    rw [trivTTStarPFiberCLE]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    have hm := DFunLike.congr_fun
      (conn.trivTStarPDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := α)) u
    exact congrArg (fun x ↦ (tangentSpaceCastModel (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
      (conn.cotangentHorProj α)).symm
      ((connSplitCLE conn α.1 (EB →L[ℝ] ℝ) (EG →L[ℝ] ℝ))
        (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
          (conn.trivTStarPDiffeomorph α) x)).1) hm
  exact hstep.trans (Prod.ext (by rw [h1, h3]) h2)

@[simp]
theorem PrincipalConnection.trivTTStarPFiberCLE_apply_snd_fst (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) α) :
    (conn.trivTTStarPFiberCLE α u).2.1 =
      conn.evalLinear α.1
        (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG)
          Bundle.TotalSpace.proj α u) := by
  have h1 := mfderiv_pullbackProd_fst_fst conn conn.trivTStarPDiffeomorph (fun _ ↦ rfl) α u
  have hstep : (conn.trivTTStarPFiberCLE α u).2.1 =
      conn.evalLinear α.1
        (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
          (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
          conn.trivTStarPDiffeomorph α u).1.1 := by
    rw [trivTTStarPFiberCLE]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    have hm := DFunLike.congr_fun
      (conn.trivTStarPDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := α)) u
    exact congrArg (fun x ↦ (tangentSpaceCastModel IG (1 : G)).symm
      ((connSplitCLE conn α.1 (EB →L[ℝ] ℝ) (EG →L[ℝ] ℝ))
        (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
          (conn.trivTStarPDiffeomorph α) x)).2.1) hm
  rw [hstep, h1]

@[simp]
theorem PrincipalConnection.trivTTStarPFiberCLE_apply_snd_snd (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))
    (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) α) :
    (conn.trivTTStarPFiberCLE α u).2.2 =
      mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) 𝓘(ℝ, EG →L[ℝ] ℝ)
        (M' := EG →L[ℝ] ℝ)
        (fun β : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (β.2.comp (rightFundamentalCLM IB IG G P β.proj) : EG →L[ℝ] ℝ)) α u := by
  have hstep : ((conn.trivTTStarPFiberCLE α u).2.2 : EG →L[ℝ] ℝ) =
      (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
        conn.trivTStarPDiffeomorph α u).2 := by
    rw [trivTTStarPFiberCLE]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    have hm := DFunLike.congr_fun
      (conn.trivTStarPDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := α)) u
    exact congrArg (fun x ↦ ((connSplitCLE conn α.1 (EB →L[ℝ] ℝ) (EG →L[ℝ] ℝ))
      (tangentSpaceCastModel (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
        (conn.trivTStarPDiffeomorph α) x)).2.2) hm
  exact hstep.trans (mfderiv_pullbackProd_snd conn conn.trivTStarPDiffeomorph α u)

/-- Inverse map of `i_{TT^*P}` (`main.tex` L472). -/
def PrincipalConnection.trivTTStarPInv (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) :
    TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :=
  let α := conn.trivTStarP.symm ⟨q.point, q.base_eq ▸ q.ttcot.1.2, q.coad⟩
  ⟨α, (conn.trivTTStarPFiberCLE α).symm (q.ttcot.2, (q.alg, q.coadDot))⟩

private theorem trivTTStarP_left_inv (conn : PrincipalConnection IB IG G P)
    (φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    conn.trivTTStarPInv
      { point := φ.1.1
        ttcot := tangentMap ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
          (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) conn.cotangentHorProj φ
        base_eq := rfl
        coad := φ.1.2.comp (rightFundamentalCLM IB IG G P φ.1.1)
        alg := conn.evalLinear φ.1.1
          (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG)
            Bundle.TotalSpace.proj φ.1 φ.2)
        coadDot := mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) 𝓘(ℝ, EG →L[ℝ] ℝ)
          (M' := EG →L[ℝ] ℝ)
          (fun α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
            (α.2.comp (rightFundamentalCLM IB IG G P α.proj) : EG →L[ℝ] ℝ)) φ.1 φ.2 } = φ := by
  have hα : conn.trivTStarP.symm ⟨φ.1.1, φ.1.2.comp (conn.horizontalLift φ.1.1),
      φ.1.2.comp (rightFundamentalCLM IB IG G P φ.1.1)⟩ = φ.1 :=
    conn.trivTStarP.symm_apply_apply φ.1
  have hgen : ∀ (α₁ α₂ : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) (h : α₁ = α₂)
      (u : TangentSpace ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) α₂)
      (a : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (conn.cotangentHorProj α₁) ×
        (GroupLieAlgebra IG G × StrongDual ℝ (GroupLieAlgebra IG G))),
      (a : (EB × (EB →L[ℝ] ℝ)) × (EG × (EG →L[ℝ] ℝ))) = conn.trivTTStarPFiberCLE α₂ u →
      (⟨α₁, (conn.trivTTStarPFiberCLE α₁).symm a⟩ :
        TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
          (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) = ⟨α₂, u⟩ := by
    rintro α₁ _ rfl u a ha
    have ha' : a = conn.trivTTStarPFiberCLE α₁ u := ha
    rw [ha', (conn.trivTTStarPFiberCLE α₁).symm_apply_apply]
  refine hgen _ φ.1 hα φ.2 _ ?_
  exact (Prod.ext (conn.trivTTStarPFiberCLE_apply_fst φ.1 φ.2)
    (Prod.ext (conn.trivTTStarPFiberCLE_apply_snd_fst φ.1 φ.2)
      (conn.trivTTStarPFiberCLE_apply_snd_snd φ.1 φ.2))).symm

/-- Tangent-cotangent trivialization `i_{TT^*P} : T(T^*P) ≃ P ×_B T(T^*B) × 𝔤^* × 𝔤 × 𝔤^*`
(`main.tex` L472), induced functorially from `T(i_{T^*P})`. -/
def PrincipalConnection.trivTTStarP (conn : PrincipalConnection IB IG G P) :
    TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) ≃
      TrivTangentCotangent IB IG G P where
  toFun φ :=
    { point := φ.1.1
      ttcot := tangentMap ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) conn.cotangentHorProj φ
      base_eq := rfl
      coad := φ.1.2.comp (rightFundamentalCLM IB IG G P φ.1.1)
      alg := conn.evalLinear φ.1.1
        (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG)
          Bundle.TotalSpace.proj φ.1 φ.2)
      coadDot := mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) 𝓘(ℝ, EG →L[ℝ] ℝ)
        (M' := EG →L[ℝ] ℝ)
        (fun α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (α.2.comp (rightFundamentalCLM IB IG G P α.proj) : EG →L[ℝ] ℝ)) φ.1 φ.2 }
  invFun := conn.trivTTStarPInv
  left_inv := trivTTStarP_left_inv conn
  right_inv q := by
    rcases q with ⟨p, ⟨⟨b, φ0⟩, Φ⟩, hbase, A, Y, Bdot⟩
    dsimp only at hbase; subst hbase
    set α := conn.trivTStarP.symm ⟨p, φ0, A⟩
    have hα_φ : α.2.comp (conn.horizontalLift p) = φ0 :=
      conn.trivTStarP_symm_comp_horizontalLift ⟨p, φ0, A⟩
    have hα_A : α.2.comp (rightFundamentalCLM IB IG G P p) = A :=
      conn.trivTStarP_symm_comp_rightFundamentalCLM ⟨p, φ0, A⟩
    set u := (conn.trivTTStarPFiberCLE α).symm (Φ, (Y, Bdot))
    have hu := (conn.trivTTStarPFiberCLE α).apply_symm_apply (Φ, (Y, Bdot))
    have hΦ2 : mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
        conn.cotangentHorProj α u = Φ := by
      have h := congrArg Prod.fst hu; rwa [trivTTStarPFiberCLE_apply_fst] at h
    have hY : conn.evalLinear α.1 (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (IB.prod IG) Bundle.TotalSpace.proj α u) = Y := by
      have h := congrArg (fun x ↦ x.2.1) hu; rwa [trivTTStarPFiberCLE_apply_snd_fst] at h
    have hB : mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) 𝓘(ℝ, EG →L[ℝ] ℝ)
        (M' := EG →L[ℝ] ℝ)
        (fun β : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (β.2.comp (rightFundamentalCLM IB IG G P β.proj) : EG →L[ℝ] ℝ)) α u = Bdot := by
      have h := congrArg (fun x ↦ x.2.2) hu; rwa [trivTTStarPFiberCLE_apply_snd_snd] at h
    exact TrivTangentCotangent.ext rfl
      (TotalSpace.ext (CotangentBundle.ext rfl (fun v ↦ DFunLike.congr_fun hα_φ v))
        (heq_of_eq hΦ2)) hα_A hY hB

@[simp]
theorem PrincipalConnection.trivTTStarP_point (conn : PrincipalConnection IB IG G P)
    (φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTStarP φ).point = φ.1.1 := by rfl

@[simp]
theorem PrincipalConnection.trivTTStarP_ttcot (conn : PrincipalConnection IB IG G P)
    (φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTStarP φ).ttcot =
      tangentMap ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
        (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) conn.cotangentHorProj φ := by rfl

@[simp]
theorem PrincipalConnection.trivTTStarP_coad (conn : PrincipalConnection IB IG G P)
    (φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTStarP φ).coad = φ.1.2.comp (rightFundamentalCLM IB IG G P φ.1.1) := by rfl

@[simp]
theorem PrincipalConnection.trivTTStarP_alg (conn : PrincipalConnection IB IG G P)
    (φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTStarP φ).alg = conn.evalLinear φ.1.1
      (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG)
        Bundle.TotalSpace.proj φ.1 φ.2) := by rfl

@[simp]
theorem PrincipalConnection.trivTTStarP_coadDot (conn : PrincipalConnection IB IG G P)
    (φ : TangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTTStarP φ).coadDot =
      mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) 𝓘(ℝ, EG →L[ℝ] ℝ) (M' := EG →L[ℝ] ℝ)
        (fun α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
          (α.2.comp (rightFundamentalCLM IB IG G P α.proj) : EG →L[ℝ] ℝ)) φ.1 φ.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTTStarP_symm_proj (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) :
    (conn.trivTTStarP.symm q).1 =
      conn.trivTStarP.symm ⟨q.point, q.base_eq ▸ q.ttcot.1.2, q.coad⟩ := by rfl

@[simp]
theorem PrincipalConnection.trivTTStarP_symm_snd (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) :
    (conn.trivTTStarP.symm q).2 =
      (conn.trivTTStarPFiberCLE
        (conn.trivTStarP.symm ⟨q.point, q.base_eq ▸ q.ttcot.1.2, q.coad⟩)).symm
        (q.ttcot.2, (q.alg, q.coadDot)) := by rfl

/-- Primary double vector bundle projection of `T(T^*P)` under `i_{TT^*P}` (`main.tex` L472, L663):
`i_{T^*P}(τ_{T^*P}(φ)) = (p, τ_{T^*B}(φ_B), A)`. -/
theorem PrincipalConnection.trivTStarP_tauTStarM_eq (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) :
    conn.trivTStarP (conn.trivTTStarP.symm q).1 =
      ⟨q.point, q.base_eq ▸ q.ttcot.1.2, q.coad⟩ := by
  rcases q with ⟨p, ⟨⟨b, φ0⟩, Φ⟩, hbase, A, Y, Bdot⟩
  dsimp only at hbase; subst hbase
  simpa only [trivTTStarP_symm_proj] using conn.trivTStarP.apply_symm_apply ⟨p, φ0, A⟩

/-- Secondary double vector bundle projection of `T(T^*P)` under `i_{TT^*P}` (`main.tex` L472,
L663): `i_{TP}(Tπ_P(φ)) = (p, Tπ_B(φ_B), Y)`. -/
theorem PrincipalConnection.trivTP_tangentPiM_eq (conn : PrincipalConnection IB IG G P)
    (q : TrivTangentCotangent IB IG G P) :
    conn.trivTP (tangentMap ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG)
        Bundle.TotalSpace.proj (conn.trivTTStarP.symm q)) =
      ⟨q.point, q.base_eq ▸ (tangentMap (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) IB
        Bundle.TotalSpace.proj q.ttcot).2, q.alg⟩ := by
  rcases q with ⟨p, ⟨⟨b, φ0⟩, Φ⟩, hbase, A, Y, Bdot⟩
  dsimp only at hbase ⊢; subst hbase
  let cB : CotangentBundle IB B := ⟨principalProj G P p, φ0⟩
  let w := conn.trivTTStarP.symm ⟨p, ⟨cB, Φ⟩, rfl, A, Y, Bdot⟩
  have h1 : conn.trivTTStarP w = ⟨p, ⟨cB, Φ⟩, rfl, A, Y, Bdot⟩ :=
    conn.trivTTStarP.apply_symm_apply _
  have hp : w.1.1 = p := congrArg TrivTangentCotangent.point h1
  have hΦ : tangentMap ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) conn.cotangentHorProj w = ⟨cB, Φ⟩ :=
    congrArg TrivTangentCotangent.ttcot h1
  have hY : conn.evalLinear w.1.1 (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG)
      Bundle.TotalSpace.proj w.1 w.2) = Y := congrArg TrivTangentCotangent.alg h1
  refine TrivTangent.ext hp ?_ hY
  change mfderiv (IB.prod IG) IB (principalProj G P) w.1.1
      (mfderiv ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG)
        Bundle.TotalSpace.proj w.1 w.2) =
    mfderiv (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) IB Bundle.TotalSpace.proj cB Φ
  rw [mfderiv_principalProj_comp_bundleProj (ψ := conn.cotangentHorProj)
      (fun x ↦ (contMDiff_cotangentHorProj conn x).mdifferentiableAt (by simp))
      (fun _ ↦ rfl), Bundle.mfderiv_proj (IB := IB)]
  exact congrArg
    (fun u : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) ↦ u.2.1) hΦ

/-- Curve-derivative pairing between `T(T^*P)` and `T(TP)` (`\eqref{eq:triv_ev_TT*P}`,
`main.tex` L490–495):
`d/dt|_{t=0} ⟨i_{T^*P}⁻¹(γ_p(t), γ_φ(t), A + t B), i_{TP}⁻¹(γ_p(t), γ_V(t), X + t Z)⟩ =`
`d/dt|_{t=0} ⟨γ_φ(t), γ_V(t)⟩ + A(Z) + B(X)`. -/
theorem PrincipalConnection.hasDerivAt_trivTTStarP_pairing
    (conn : PrincipalConnection IB IG G P)
    (γ_p : ℝ → ManifoldTotalSpace G P)
    (γ_φ : ℝ → CotangentBundle IB B) (γ_V : ℝ → TangentBundle IB B)
    (hbase : ∀ t, (γ_φ t).1 = (γ_V t).1) {dB : ℝ}
    (h_pair_deriv : HasDerivAt (fun t ↦ (γ_φ t).2 ((hbase t).symm ▸ (γ_V t).2)) dB 0)
    (h_proj : ∀ t, (γ_φ t).1 = principalProj G P (γ_p t))
    (A B' : StrongDual ℝ (GroupLieAlgebra IG G))
    (X Z : GroupLieAlgebra IG G) :
    HasDerivAt (fun t ↦
        (conn.trivTStarP.symm ⟨γ_p t, (h_proj t) ▸ (γ_φ t).2, A + t • B'⟩).2
          (conn.trivTP.symm ⟨γ_p t, (h_proj t) ▸ (hbase t).symm ▸ (γ_V t).2, X + t • Z⟩).2)
      (dB + A Z + B' X) 0 := by
  have h_eq : (fun t ↦
        (conn.trivTStarP.symm ⟨γ_p t, (h_proj t) ▸ (γ_φ t).2, A + t • B'⟩).2
          (conn.trivTP.symm ⟨γ_p t, (h_proj t) ▸ (hbase t).symm ▸ (γ_V t).2, X + t • Z⟩).2) =
      fun t ↦ (γ_φ t).2 ((hbase t).symm ▸ (γ_V t).2) +
        (A X + (B' X + A Z) * t + B' Z * (t * t)) := by
    funext t; rw [conn.trivTP_pairing]; congr 1
    · have hgen : ∀ (b1 b2 : B) (h : b1 = b2)
          (φ : TangentSpace IB b1 →L[ℝ] ℝ) (u : TangentSpace IB b1),
          (h ▸ φ) (h ▸ u) = φ u := by rintro b1 _ rfl φ u; rfl
      exact hgen (γ_φ t).1 (principalProj G P (γ_p t)) (h_proj t) (γ_φ t).2
        ((hbase t).symm ▸ (γ_V t).2)
    · simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]; ring
  have hpoly : HasDerivAt (fun t : ℝ ↦ A X + (B' X + A Z) * t + B' Z * (t * t))
      (B' X + A Z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (B' X + A Z) * t) (B' X + A Z) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (B' X + A Z)
    have h2 : HasDerivAt (fun t : ℝ ↦ B' Z * (t * t)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (B' Z)
    exact ((h1.const_add (A X)).add h2).congr_deriv (add_zero _)
  rw [h_eq]
  exact (h_pair_deriv.add hpoly).congr_deriv (by ring)

end Common

end BaseVars

end Papers.arxiv_2401_01700
