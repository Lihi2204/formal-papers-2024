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

public import Papers.arxiv_2401_01700.PrincipalConnection
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Tangent and Cotangent Trivializations of a Principal Bundle with Connection

Formalizes Section 4.1 (`main.tex` lines 320–362) of Grabowska–Korzeb–Krawczyk, *Tulczyjew triple
on the Atiyah algebroid with connection* (`arXiv:2401.01700v1`):

* `i_{TP} : TP ≃ₘ^∞ (π *ᵖ TB) × 𝔤` and `TrivTangent` (`\eqref{eq:triv_TP}`,
  `\eqref{eq:triv_TP_inv}`)
* `i_{T^*P} : T^*P ≃ₘ^∞ (π *ᵖ T^*B) × 𝔤^*`, `TrivCotangent`, and pairing (`\eqref{eq:triv_T*P}`,
  `\eqref{eq:ev_TP}`)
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

/-- Trivialized tangent space `P ×_B TB × 𝔤` (`\eqref{eq:triv_TP}`). -/
@[ext]
structure TrivTangent
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] where
  /-- Base point `p ∈ P`. -/
  point : ManifoldTotalSpace G P
  /-- Base tangent vector `v ∈ T_{π(p)} B`. -/
  vec : TangentSpace IB (principalProj G P point)
  /-- Lie algebra element `X ∈ 𝔤`. -/
  alg : GroupLieAlgebra IG G

/-- Trivialized cotangent space `P ×_B T^*B × 𝔤^*` (`\eqref{eq:triv_T*P}`). -/
@[ext]
structure TrivCotangent
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] where
  /-- Base point `p ∈ P`. -/
  point : ManifoldTotalSpace G P
  /-- Base covector `φ ∈ T^*_{π(p)} B`. -/
  covec : TangentSpace IB (principalProj G P point) →L[ℝ] ℝ
  /-- Dual Lie algebra element `A ∈ 𝔤^*`. -/
  coad : StrongDual ℝ (GroupLieAlgebra IG G)

section Common

variable
  {IB : ModelWithCorners ℝ EB HB}
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- The bundle projection `π : P → B` as a smooth map `C^∞⟮IB.prod IG, P; IB, B⟯`. -/
@[expose] def PrincipalConnection.principalProjContMDiffMap (_ : PrincipalConnection IB IG G P) :
    C^∞⟮IB.prod IG, ManifoldTotalSpace G P; IB, B⟯ :=
  ⟨principalProj G P, contMDiff_principalProj IB IG G P ∞⟩

@[simp]
theorem PrincipalConnection.principalProjContMDiffMap_apply
    (conn : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P) :
    conn.principalProjContMDiffMap p = principalProj G P p := by rfl

/-! ### Section 4.1: Trivializations `i_{TP}` and `i_{T^*P}` and pairing `\eqref{eq:ev_TP}` -/

/-- Pullback tangent bundle `π^* TB = TotalSpace EB (π *ᵖ TB)` over `P`. -/
abbrev PullbackTangent (conn : PrincipalConnection IB IG G P) :=
  TotalSpace EB (Bundle.Pullback
    (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) (TangentSpace IB))

/-- Pullback cotangent bundle `π^* T^*B = TotalSpace (EB →L[ℝ] ℝ) (π *ᵖ T^*B)` over `P`. -/
abbrev PullbackCotangent (conn : PrincipalConnection IB IG G P) :=
  TotalSpace (EB →L[ℝ] ℝ) (Bundle.Pullback
    (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
    (fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ))

/-- Forward map of the tangent bundle trivialization `i_{TP} : TP → (π^* TB) × 𝔤`
(`\eqref{eq:triv_TP}`). -/
@[expose] def PrincipalConnection.trivTPToPullback (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    PullbackTangent conn × EG :=
  (TotalSpace.mk' EB (E := Bundle.Pullback
      (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) (TangentSpace IB))
      V.proj (mfderiv (IB.prod IG) IB (principalProj G P) V.proj V.2),
    conn.evalLinear V.proj V.2)

/-- Inverse map of `i_{TP} : (π^* TB) × 𝔤 → TP` (`\eqref{eq:triv_TP_inv}`). -/
@[expose] def PrincipalConnection.trivTPFromPullback (conn : PrincipalConnection IB IG G P)
    (q : PullbackTangent conn × EG) :
    TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
  TotalSpace.mk' (EB × EG) q.1.proj
    (conn.horizontalLift q.1.proj q.1.2 +
      rightFundamentalCLM IB IG G P q.1.proj q.2)

@[simp]
theorem PrincipalConnection.trivTPToPullback_fst_proj (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTPToPullback V).1.proj = V.proj := by rfl

@[simp]
theorem PrincipalConnection.trivTPToPullback_fst_snd (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTPToPullback V).1.2 =
      mfderiv (IB.prod IG) IB (principalProj G P) V.proj V.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTPToPullback_snd (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTPToPullback V).2 = conn.evalLinear V.proj V.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTPFromPullback_proj (conn : PrincipalConnection IB IG G P)
    (q : PullbackTangent conn × EG) :
    (conn.trivTPFromPullback q).proj = q.1.proj := by rfl

@[simp]
theorem PrincipalConnection.trivTPFromPullback_snd (conn : PrincipalConnection IB IG G P)
    (q : PullbackTangent conn × EG) :
    (conn.trivTPFromPullback q).2 =
      conn.horizontalLift q.1.proj q.1.2 +
        rightFundamentalCLM IB IG G P q.1.proj q.2 := by rfl

theorem PrincipalConnection.trivTPFromPullback_trivTPToPullback
    (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    conn.trivTPFromPullback (conn.trivTPToPullback V) = V := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change conn.horizontalLift V.proj (mfderiv (IB.prod IG) IB (principalProj G P) V.proj V.2) +
      rightFundamentalCLM IB IG G P V.proj (conn.evalLinear V.proj V.2) = V.2
  rw [rightFundamentalCLM_apply]
  exact (conn.eq_horizontalLift_add_fundamental V.proj V.2).symm

theorem PrincipalConnection.trivTPToPullback_trivTPFromPullback
    (conn : PrincipalConnection IB IG G P)
    (q : PullbackTangent conn × EG) :
    conn.trivTPToPullback (conn.trivTPFromPullback q) = q := by
  rcases q with ⟨⟨p, v⟩, X⟩
  let v' : TangentSpace IB (principalProj G P p) := v
  let X' : GroupLieAlgebra IG G := X
  refine Prod.ext (TotalSpace.ext rfl (heq_of_eq ?_)) ?_
  · change mfderiv (IB.prod IG) IB (principalProj G P) p
        (conn.horizontalLift p v' + rightFundamentalCLM IB IG G P p X') = v'
    rw [rightFundamentalCLM_apply, map_add, conn.mfderiv_principalProj_horizontalLift,
      mfderiv_principalProj_rightFundamentalVectorField, add_zero]
  · change conn.evalLinear p
        (conn.horizontalLift p v' + rightFundamentalCLM IB IG G P p X') = X'
    rw [rightFundamentalCLM_apply, map_add, conn.evalLinear_horizontalLift,
      conn.evalLinear_fundamental, zero_add]

/-- Smoothness of `i_{TP} : TP → (π^* TB) × 𝔤`. -/
theorem PrincipalConnection.contMDiff_trivTPToPullback (conn : PrincipalConnection IB IG G P) :
    ContMDiff (IB.prod IG).tangent (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) ∞
      conn.trivTPToPullback := by
  refine ContMDiff.prodMk ?_ ?_
  · rw [Bundle.Pullback.contMDiff_iff conn.principalProjContMDiffMap
      (contMDiff_principalProj IB IG G P ∞)]
    refine ⟨contMDiff_proj (TangentSpace (IB.prod IG)), ?_⟩
    exact (contMDiff_principalProj IB IG G P ∞).contMDiff_tangentMap le_rfl
  · intro V
    exact conn.contMDiffAt_evalLinear_apply (V := fun W : TangentBundle (IB.prod IG)
      (ManifoldTotalSpace G P) ↦ W.2) contMDiffAt_id

/-- Smoothness of `i_{TP}⁻¹ : (π^* TB) × 𝔤 → TP`. -/
theorem PrincipalConnection.contMDiff_trivTPFromPullback (conn : PrincipalConnection IB IG G P) :
    ContMDiff (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) (IB.prod IG).tangent ∞
      conn.trivTPFromPullback := by
  intro q
  have h1 : ContMDiffAt (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) (IB.prod IG).tangent ∞
      (fun x : PullbackTangent conn × EG ↦
        (TotalSpace.mk' (EB × EG) x.1.proj (conn.horizontalLift x.1.proj x.1.2) :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) q :=
    conn.contMDiffAt_horizontalLift_comp ((contMDiff_proj _).contMDiffAt.comp q contMDiffAt_fst)
      ((Bundle.Pullback.contMDiff_lift conn.principalProjContMDiffMap
        (contMDiff_principalProj IB IG G P ∞)).contMDiffAt.comp q contMDiffAt_fst)
  have h2 : ContMDiffAt (((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)) (IB.prod IG).tangent ∞
      (fun x : PullbackTangent conn × EG ↦
        (TotalSpace.mk' (EB × EG) x.1.proj (rightFundamentalCLM IB IG G P x.1.proj x.2) :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) q := by
    refine (contMDiffAt_totalSpaceMk_rightFundamentalVectorField (IG := IG) (G := G) (P := P)
      (p := fun x : PullbackTangent conn × EG ↦ x.1.proj)
      (X := fun x : PullbackTangent conn × EG ↦ (x.2 : GroupLieAlgebra IG G))
      ((contMDiff_proj _).contMDiffAt.comp q contMDiffAt_fst)
      contMDiffAt_snd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
        TotalSpace.ext rfl (heq_of_eq
          (rightFundamentalCLM_apply (IB := IB) (IG := IG) (G := G) (P := P) x.1.proj x.2)))
  exact h1.add_sectionAlong h2

/-- The smooth diffeomorphism `i_{TP} : TP ≃ₘ^∞ (π^* TB) × 𝔤` (`\eqref{eq:triv_TP}`). -/
@[expose] def PrincipalConnection.trivTPDiffeomorph (conn : PrincipalConnection IB IG G P) :
    TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ≃ₘ^∞⟮(IB.prod IG).tangent,
      ((IB.prod IG).prod 𝓘(ℝ, EB)).prod 𝓘(ℝ, EG)⟯
      (PullbackTangent conn × EG) where
  toFun := conn.trivTPToPullback
  invFun := conn.trivTPFromPullback
  left_inv := conn.trivTPFromPullback_trivTPToPullback
  right_inv := conn.trivTPToPullback_trivTPFromPullback
  contMDiff_toFun := conn.contMDiff_trivTPToPullback
  contMDiff_invFun := conn.contMDiff_trivTPFromPullback

@[simp]
theorem PrincipalConnection.trivTPDiffeomorph_apply (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    conn.trivTPDiffeomorph V = conn.trivTPToPullback V := by rfl

@[simp]
theorem PrincipalConnection.trivTPDiffeomorph_symm_apply (conn : PrincipalConnection IB IG G P)
    (q : PullbackTangent conn × EG) :
    conn.trivTPDiffeomorph.symm q = conn.trivTPFromPullback q := by rfl

/-- The tangent trivialization `i_{TP} : TP ≃ P ×_B TB × 𝔤` (`\eqref{eq:triv_TP}`). -/
@[expose] def PrincipalConnection.trivTP (conn : PrincipalConnection IB IG G P) :
    TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ≃ TrivTangent IB IG G P where
  toFun V := ⟨V.proj, mfderiv (IB.prod IG) IB (principalProj G P) V.proj V.2,
    conn.evalLinear V.proj V.2⟩
  invFun q := TotalSpace.mk' (EB × EG) q.point
    (conn.horizontalLift q.point q.vec +
      rightFundamentalVectorField (IB.prod IG) q.alg q.point)
  left_inv V :=
    TotalSpace.ext rfl (heq_of_eq (conn.eq_horizontalLift_add_fundamental V.proj V.2).symm)
  right_inv q := by
    rcases q with ⟨p, v, X⟩
    ext
    · rfl
    · change mfderiv (IB.prod IG) IB (principalProj G P) p
          (conn.horizontalLift p v + rightFundamentalVectorField (IB.prod IG) X p) = v
      rw [map_add, conn.mfderiv_principalProj_horizontalLift,
        mfderiv_principalProj_rightFundamentalVectorField, add_zero]
    · change conn.evalLinear p
          (conn.horizontalLift p v + rightFundamentalVectorField (IB.prod IG) X p) = X
      rw [map_add, conn.evalLinear_horizontalLift, conn.evalLinear_fundamental, zero_add]

@[simp]
theorem PrincipalConnection.trivTP_point (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTP V).point = V.proj := by rfl

@[simp]
theorem PrincipalConnection.trivTP_vec (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTP V).vec = mfderiv (IB.prod IG) IB (principalProj G P) V.proj V.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTP_alg (conn : PrincipalConnection IB IG G P)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTP V).alg = conn.evalLinear V.proj V.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTP_symm_proj (conn : PrincipalConnection IB IG G P)
    (q : TrivTangent IB IG G P) :
    (conn.trivTP.symm q).proj = q.point := by rfl

@[simp]
theorem PrincipalConnection.trivTP_symm_snd (conn : PrincipalConnection IB IG G P)
    (q : TrivTangent IB IG G P) :
    (conn.trivTP.symm q).2 =
      conn.horizontalLift q.point q.vec +
        rightFundamentalVectorField (IB.prod IG) q.alg q.point := by rfl

/-- Smoothness of `p ↦ conn.horizontalLift p` as a Hom bundle section `Hom(π^* TB, TP)`. -/
private theorem contMDiff_horizontalLift_homSection (conn : PrincipalConnection IB IG G P) :
    ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] (EB × EG))) ∞
      (fun p : ManifoldTotalSpace G P ↦
        TotalSpace.mk' (EB →L[ℝ] (EB × EG))
          (E := fun q ↦ Bundle.Pullback
              (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
              (TangentSpace IB) q →L[ℝ] TangentSpace (IB.prod IG) q)
          p (conn.horizontalLift p)) := by
  intro p₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set b₀ := ((ManifoldTotalSpace.homeomorph G P).symm p₀).proj
  have hb₀ : principalProj G P p₀ = b₀ := principalProj_apply p₀
  set eP := trivializationAt G P b₀
  set eB := trivializationAt EB (TangentSpace IB) b₀
  let Φ : B × G → ManifoldTotalSpace G P := fun y ↦
    ManifoldTotalSpace.homeomorph G P (eP.toOpenPartialHomeomorph.symm y)
  let g : ManifoldTotalSpace G P → G := fun p ↦
    (eP ((ManifoldTotalSpace.homeomorph G P).symm p)).2
  have hg : ContMDiffAt (IB.prod IG) IG ∞ g p₀ :=
    ManifoldTotalSpace.contMDiffAt_trivializationAt_snd ∞ IB IG p₀
  have htgt : (b₀, g p₀) ∈ eP.target := eP.mem_target.2 (mem_baseSet_trivializationAt G P b₀)
  have hΦ : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ Φ (b₀, g p₀) :=
    (ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := ∞) (IB := IB) (IF := IG)
      eP).contMDiffAt (eP.open_target.mem_nhds htgt)
  let pair : ManifoldTotalSpace G P → B × G := fun p ↦ (principalProj G P p, g p)
  have hpair₀ : pair p₀ = (b₀, g p₀) := Prod.ext hb₀ rfl
  have hpair : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ pair p₀ :=
    (contMDiff_principalProj IB IG G P ∞ p₀).prodMk hg
  have hΦ' : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ Φ (pair p₀) := hpair₀.symm ▸ hΦ
  have hdΦ : ContMDiffAt (IB.prod IG) 𝓘(ℝ, (EB × EG) →L[ℝ] (EB × EG)) ∞
      (inTangentCoordinates (IB.prod IG) (IB.prod IG) pair (Φ ∘ pair)
        (fun p ↦ mfderiv (IB.prod IG) (IB.prod IG) Φ (pair p)) p₀) p₀ :=
    ((hΦ'.mfderiv_const (m := ∞) (by simp)).comp p₀ hpair).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hnhdsP : ∀ᶠ p in 𝓝 p₀, principalProj G P p ∈ eP.baseSet :=
    ((contMDiff_principalProj IB IG G P 1).continuous.continuousAt).preimage_mem_nhds
      (eP.open_baseSet.mem_nhds (hb₀ ▸ mem_baseSet_trivializationAt G P b₀))
  have hnhdsB : ∀ᶠ p in 𝓝 p₀, principalProj G P p ∈ eB.baseSet :=
    ((contMDiff_principalProj IB IG G P 1).continuous.continuousAt).preimage_mem_nhds
      (eB.open_baseSet.mem_nhds (hb₀ ▸ mem_baseSet_trivializationAt EB (TangentSpace IB) b₀))
  have hnhdsG : ∀ᶠ p in 𝓝 p₀, g p ∈ (chartAt HG (g p₀)).source :=
    hg.continuousAt.preimage_mem_nhds (((chartAt HG (g p₀)).open_source).mem_nhds
      (mem_chart_source HG (g p₀)))
  have hΦeq : ∀ᶠ p in 𝓝 p₀, Φ (pair p) = p := by
    filter_upwards [hnhdsP] with p hp
    have hp' : ((ManifoldTotalSpace.homeomorph G P).symm p).proj ∈ eP.baseSet := by
      rwa [← principalProj_apply]
    simp only [Φ, pair, g, principalProj_apply]
    rw [eP.symm_apply_mk_proj (eP.mem_source.2 hp'), Homeomorph.apply_symm_apply]
  have hpr : ContMDiffAt (IB.prod IG) 𝓘(ℝ, (EB × EG) →L[ℝ] (EB × EG)) ∞
      (fun p ↦ ContinuousLinearMap.inCoordinates (EB × EG) (TangentSpace (IB.prod IG))
        (EB × EG) (TangentSpace (IB.prod IG)) p₀ p p₀ p (conn.horizontalProj p)) p₀ :=
    ((contMDiffAt_hom_bundle _).mp (conn.contMDiff_horizontalProjSection p₀)).2
  have hinl : ContMDiffAt (IB.prod IG) 𝓘(ℝ, EB →L[ℝ] (EB × EG)) ∞
      (fun _ : ManifoldTotalSpace G P ↦ ContinuousLinearMap.inl ℝ EB EG) p₀ :=
    contMDiffAt_const
  have hcomp := (hpr.clm_comp hdΦ).clm_comp hinl
  refine hcomp.congr_of_eventuallyEq ?_
  have hnhdsP0 : ∀ᶠ p in 𝓝 p₀,
      p ∈ (trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).baseSet :=
    ((trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).open_baseSet).mem_nhds
      (mem_baseSet_trivializationAt _ _ p₀)
  filter_upwards [hnhdsP, hnhdsB, hnhdsG, hΦeq, hnhdsP0] with p hpP hpB hgG hΦp hp0
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hpair_mem : pair p ∈ (chartAt (ModelProd HB HG) (pair p₀)).source := by
    refine ⟨?_, hgG⟩
    have hpB' : principalProj G P p ∈ (chartAt HB (principalProj G P p₀)).source := by
      rw [hb₀]; simpa [eB, TangentBundle.trivializationAt_baseSet] using hpB
    exact hpB'
  have hΦpair_eq : Φ (pair p₀) = p₀ := by
    simp only [Φ, pair, g, principalProj_apply]
    rw [eP.symm_apply_mk_proj (eP.mem_source.2 (mem_baseSet_trivializationAt G P b₀)),
      Homeomorph.apply_symm_apply]
  let vb : TangentSpace IB (principalProj G P p) := eB.symmL ℝ (principalProj G P p) v
  let vpair : TangentSpace (IB.prod IG) (pair p) := ((vb : EB), (0 : EG))
  have hprod_symm : (trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) (pair p₀)).symmL ℝ
      (pair p) (v, 0) = vpair := by
    have h := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := IB) (J := IG) (p := pair p₀) (q := pair p) hpair_mem (v, 0)
    apply (TauCeti.Manifold.tangentSpaceProdEquiv (I := IB) (J := IG) (pair p)).injective
    rw [h, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    change ((trivializationAt EB (TangentSpace IB) (principalProj G P p₀)).symmL ℝ
        (principalProj G P p) v,
      (trivializationAt EG (TangentSpace IG) (g p₀)).symmL ℝ (g p) 0) = (vb, (0 : EG))
    rw [map_zero]
    refine Prod.ext ?_ rfl
    change (trivializationAt EB (TangentSpace IB) (principalProj G P p₀)).symmL ℝ
      (principalProj G P p) v = eB.symmL ℝ (principalProj G P p) v
    rw [hb₀]
  have hpull_symm : (trivializationAt EB (Bundle.Pullback
      (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) (TangentSpace IB)) p₀).symmL ℝ
      p v = vb := by
    have hpB' : p ∈ ((trivializationAt EB (TangentSpace IB)
        (conn.principalProjContMDiffMap p₀)).pullback conn.principalProjContMDiffMap).baseSet := by
      simpa [Trivialization.pullback_baseSet, eB, hb₀] using hpB
    have hcle := Trivialization.continuousLinearEquivAt_pullback (𝕜 := ℝ)
      (trivializationAt EB (TangentSpace IB) (conn.principalProjContMDiffMap p₀))
      conn.principalProjContMDiffMap p hpB'
    have h1 := congrFun (((trivializationAt EB (TangentSpace IB)
      (conn.principalProjContMDiffMap p₀)).pullback
        conn.principalProjContMDiffMap).continuousLinearEquivAt_symm_apply ℝ p hpB') v
    have h2 := congrFun (eB.continuousLinearEquivAt_symm_apply ℝ (principalProj G P p) hpB) v
    have hL : ((trivializationAt EB (TangentSpace IB)
        (conn.principalProjContMDiffMap p₀)).pullback conn.principalProjContMDiffMap).symmL ℝ p v =
        (((trivializationAt EB (TangentSpace IB)
          (conn.principalProjContMDiffMap p₀)).pullback
            conn.principalProjContMDiffMap).continuousLinearEquivAt ℝ p hpB').symm v := by
      rw [Trivialization.symmL_apply _ hpB', h1]
    have hR : vb = (eB.continuousLinearEquivAt ℝ (principalProj G P p) hpB).symm v := by
      change eB.symmL ℝ (principalProj G P p) v = _
      rw [Trivialization.symmL_apply _ hpB, h2]
    change ((trivializationAt EB (TangentSpace IB)
      (conn.principalProjContMDiffMap p₀)).pullback conn.principalProjContMDiffMap).symmL ℝ p v = _
    rw [hL, hcle]
    change ((trivializationAt EB (TangentSpace IB) (principalProj G P p₀)).continuousLinearEquivAt ℝ
        (principalProj G P p) (by rwa [hb₀])).symm v = vb
    rw [hR]
    have hgen : ∀ (b₁ b₂ : B) (hb : b₁ = b₂)
        (h1 : principalProj G P p ∈ (trivializationAt EB (TangentSpace IB) b₁).baseSet)
        (h2 : principalProj G P p ∈ (trivializationAt EB (TangentSpace IB) b₂).baseSet),
        ((trivializationAt EB (TangentSpace IB) b₁).continuousLinearEquivAt ℝ
            (principalProj G P p) h1).symm v =
          ((trivializationAt EB (TangentSpace IB) b₂).continuousLinearEquivAt ℝ
            (principalProj G P p) h2).symm v := by
      rintro b₁ _ rfl _ _; rfl
    exact hgen (principalProj G P p₀) b₀ hb₀ _ hpB
  let w : TangentSpace (IB.prod IG) p :=
    (hΦp ▸ mfderiv (IB.prod IG) (IB.prod IG) Φ (pair p) vpair)
  have hlift : conn.horizontalProj p w = conn.horizontalLift p vb := by
    apply conn.horizontalLift_unique _ (conn.horizontalProj_mem_horizontal p w)
    rw [conn.mfderiv_principalProj_horizontalProj]
    have htgt_p : pair p ∈ eP.target := eP.mem_target.2 hpP
    have hΦd := ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := 1) (IB := IB)
      (IF := IG) eP).contMDiffAt (eP.open_target.mem_nhds htgt_p)).mdifferentiableAt one_ne_zero
    have hprojΦ : principalProj G P ∘ Φ =ᶠ[𝓝 (pair p)] Prod.fst := by
      filter_upwards [eP.open_target.mem_nhds htgt_p] with y hy
      simpa [Φ] using eP.proj_symm_apply hy
    have hc := mfderiv_comp_apply_of_eq (pair p)
      ((contMDiff_principalProj IB IG G P 1 p).mdifferentiableAt one_ne_zero) hΦd hΦp vpair
    rw [hprojΦ.mfderiv_eq, mfderiv_fst] at hc
    have hw : mfderiv (IB.prod IG) IB (principalProj G P) p w =
        mfderiv (IB.prod IG) IB (principalProj G P) p (mfderiv (IB.prod IG) (IB.prod IG) Φ
          (pair p) vpair) := by
      dsimp only [w]
      have hgen : ∀ (q : ManifoldTotalSpace G P) (hq : q = p) (u : TangentSpace (IB.prod IG) q),
          mfderiv (IB.prod IG) IB (principalProj G P) p (hq ▸ u) =
            mfderiv (IB.prod IG) IB (principalProj G P) p u := by
        rintro q rfl u; rfl
      exact hgen (Φ (pair p)) hΦp _
    rw [hw, ← hc]; rfl
  set eTP := trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀
  have hsymm_apply : eTP.symmL ℝ p (eTP.continuousLinearMapAt ℝ p w) = w :=
    eTP.symmL_continuousLinearMapAt hp0 w
  have hgoal :
      eTP.continuousLinearMapAt ℝ p
        (conn.horizontalProj p
          (eTP.symmL ℝ p
            ((trivializationAt (EB × EG) (TangentSpace (IB.prod IG))
                (Φ (pair p₀))).continuousLinearMapAt ℝ (Φ (pair p))
              (mfderiv (IB.prod IG) (IB.prod IG) Φ (pair p)
                ((trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) (pair p₀)).symmL ℝ
                  (pair p) (v, 0)))))) =
      eTP.continuousLinearMapAt ℝ p
        (conn.horizontalLift p
          ((trivializationAt EB (Bundle.Pullback
            (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
            (TangentSpace IB)) p₀).symmL ℝ p v)) := by
    rw [hΦpair_eq, hprod_symm, hpull_symm]
    have hclm : (trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).continuousLinearMapAt ℝ
        (Φ (pair p)) (mfderiv (IB.prod IG) (IB.prod IG) Φ (pair p) vpair) =
        eTP.continuousLinearMapAt ℝ p w := by
      dsimp only [w, eTP]
      have hgen : ∀ (q : ManifoldTotalSpace G P) (hq : q = p) (u : TangentSpace (IB.prod IG) q),
          (trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).continuousLinearMapAt ℝ q u =
            (trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).continuousLinearMapAt ℝ p
              (hq ▸ u) := by
        rintro q rfl u; rfl
      exact hgen (Φ (pair p)) hΦp _
    rw [hclm, hsymm_apply, hlift]
  exact hgoal.symm

/-- Forward map of the cotangent bundle trivialization `i_{T^*P} : T^*P → (π^* T^*B) × 𝔤^*`
(`\eqref{eq:triv_T*P}`). -/
@[expose] def PrincipalConnection.trivTStarPToPullback (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    PullbackCotangent conn × (EG →L[ℝ] ℝ) :=
  (TotalSpace.mk' (EB →L[ℝ] ℝ) (E := Bundle.Pullback
      (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
      (fun b : B ↦ TangentSpace IB b →L[ℝ] ℝ))
      α.proj (α.2.comp (conn.horizontalLift α.proj)),
    α.2.comp (rightFundamentalCLM IB IG G P α.proj))

/-- Inverse map of `i_{T^*P} : (π^* T^*B) × 𝔤^* → T^*P` (`\eqref{eq:triv_T*P}`). -/
@[expose] def PrincipalConnection.trivTStarPFromPullback (conn : PrincipalConnection IB IG G P)
    (q : PullbackCotangent conn × (EG →L[ℝ] ℝ)) :
    CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) :=
  TotalSpace.mk' ((EB × EG) →L[ℝ] ℝ) q.1.proj
    (q.1.2.comp (mfderiv (IB.prod IG) IB (principalProj G P) q.1.proj) +
      q.2.comp (conn.evalLinear q.1.proj))

@[simp]
theorem PrincipalConnection.trivTStarPToPullback_fst_proj (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTStarPToPullback α).1.proj = α.proj := by rfl

@[simp]
theorem PrincipalConnection.trivTStarPToPullback_fst_snd (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTStarPToPullback α).1.2 = α.2.comp (conn.horizontalLift α.proj) := by rfl

@[simp]
theorem PrincipalConnection.trivTStarPToPullback_snd (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTStarPToPullback α).2 = α.2.comp (rightFundamentalCLM IB IG G P α.proj) := by rfl

@[simp]
theorem PrincipalConnection.trivTStarPFromPullback_proj (conn : PrincipalConnection IB IG G P)
    (q : PullbackCotangent conn × (EG →L[ℝ] ℝ)) :
    (conn.trivTStarPFromPullback q).proj = q.1.proj := by rfl

@[simp]
theorem PrincipalConnection.trivTStarPFromPullback_snd (conn : PrincipalConnection IB IG G P)
    (q : PullbackCotangent conn × (EG →L[ℝ] ℝ)) :
    (conn.trivTStarPFromPullback q).2 =
      q.1.2.comp (mfderiv (IB.prod IG) IB (principalProj G P) q.1.proj) +
        q.2.comp (conn.evalLinear q.1.proj) := by rfl

theorem PrincipalConnection.trivTStarPFromPullback_trivTStarPToPullback
    (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    conn.trivTStarPFromPullback (conn.trivTStarPToPullback α) = α := by
  refine CotangentBundle.ext rfl fun v ↦ ?_
  change α.2 (conn.horizontalLift α.proj
        (mfderiv (IB.prod IG) IB (principalProj G P) α.proj v)) +
      α.2 (rightFundamentalCLM IB IG G P α.proj (conn.evalLinear α.proj v)) = α.2 v
  rw [← map_add, rightFundamentalCLM_apply, ← conn.eq_horizontalLift_add_fundamental α.proj v]

theorem PrincipalConnection.trivTStarPToPullback_trivTStarPFromPullback
    (conn : PrincipalConnection IB IG G P)
    (q : PullbackCotangent conn × (EG →L[ℝ] ℝ)) :
    conn.trivTStarPToPullback (conn.trivTStarPFromPullback q) = q := by
  rcases q with ⟨⟨p, φ⟩, A⟩
  let φ' : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ := φ
  let A' : StrongDual ℝ (GroupLieAlgebra IG G) := A
  refine Prod.ext (TotalSpace.ext rfl (heq_of_eq (ContinuousLinearMap.ext fun v ↦ ?_)))
    (ContinuousLinearMap.ext fun X ↦ ?_)
  · let v' : TangentSpace IB (principalProj G P p) := v
    change φ' (mfderiv (IB.prod IG) IB (principalProj G P) p (conn.horizontalLift p v')) +
        A' (conn.evalLinear p (conn.horizontalLift p v')) = φ' v'
    rw [conn.mfderiv_principalProj_horizontalLift, conn.evalLinear_horizontalLift, map_zero,
      add_zero]
  · let X' : GroupLieAlgebra IG G := X
    change φ' (mfderiv (IB.prod IG) IB (principalProj G P) p
          (rightFundamentalCLM IB IG G P p X')) +
        A' (conn.evalLinear p (rightFundamentalCLM IB IG G P p X')) = A' X'
    rw [rightFundamentalCLM_apply, mfderiv_principalProj_rightFundamentalVectorField,
      conn.evalLinear_fundamental, map_zero, zero_add]

/-- Smoothness of `i_{T^*P} : T^*P → (π^* T^*B) × 𝔤^*`. -/
theorem PrincipalConnection.contMDiff_trivTStarPToPullback
    (conn : PrincipalConnection IB IG G P) :
    ContMDiff ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞
      conn.trivTStarPToPullback := by
  have hproj : ContMDiff ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) (IB.prod IG) ∞
      (fun α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ α.proj) :=
    contMDiff_proj _
  refine ContMDiff.prodMk ?_ ?_
  · rw [Bundle.Pullback.contMDiff_iff conn.principalProjContMDiffMap
      (contMDiff_principalProj IB IG G P ∞)]
    refine ⟨hproj, ?_⟩
    have hcomp := ContMDiff.clm_bundle_comp (b := fun α : CotangentBundle (IB.prod IG)
        (ManifoldTotalSpace G P) ↦ α.proj)
      (V₁ := Bundle.Pullback (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B)
        (TangentSpace IB))
      (V₂ := TangentSpace (IB.prod IG))
      (V₃ := Bundle.Trivial (ManifoldTotalSpace G P) ℝ)
      (A := fun α ↦ α.2)
      (C := fun α ↦ conn.horizontalLift α.proj)
      contMDiff_id ((contMDiff_horizontalLift_homSection conn).comp hproj)
    intro α₀
    have h1 := ((contMDiffAt_hom_bundle _).mp (hcomp α₀)).2
    rw [contMDiffAt_hom_bundle]
    refine ⟨(contMDiff_principalProj IB IG G P ∞).contMDiffAt.comp α₀ (hproj α₀), ?_⟩
    have hnhds : ∀ᶠ α in 𝓝 α₀,
        principalProj G P α.proj ∈
          (trivializationAt EB (TangentSpace IB) (principalProj G P α₀.proj)).baseSet :=
      (((contMDiff_principalProj IB IG G P ∞).comp hproj).continuous.continuousAt).preimage_mem_nhds
        ((trivializationAt EB (TangentSpace IB) (principalProj G P α₀.proj)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ _))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with α hα
    ext v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Bundle.Trivial.eq_trivialization, Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply]
    have hα' : α.proj ∈ ((trivializationAt EB (TangentSpace IB)
        (conn.principalProjContMDiffMap α₀.proj)).pullback
          conn.principalProjContMDiffMap).baseSet := hα
    have hcle := Trivialization.continuousLinearEquivAt_pullback (𝕜 := ℝ)
      (trivializationAt EB (TangentSpace IB) (conn.principalProjContMDiffMap α₀.proj))
      conn.principalProjContMDiffMap α.proj hα'
    have hL1 := congrFun ((trivializationAt EB (TangentSpace IB)
      (principalProj G P α₀.proj)).continuousLinearEquivAt_symm_apply ℝ
        (principalProj G P α.proj) hα) v
    have hR1 := congrFun (((trivializationAt EB (TangentSpace IB)
      (conn.principalProjContMDiffMap α₀.proj)).pullback
        conn.principalProjContMDiffMap).continuousLinearEquivAt_symm_apply ℝ α.proj hα') v
    have hL : (trivializationAt EB (TangentSpace IB) (principalProj G P α₀.proj)).symmL ℝ
        (principalProj G P α.proj) v =
        ((trivializationAt EB (TangentSpace IB)
          (principalProj G P α₀.proj)).continuousLinearEquivAt ℝ
            (principalProj G P α.proj) hα).symm v := by
      rw [Trivialization.symmL_apply _ hα, hL1]
    have hR : ((trivializationAt EB (TangentSpace IB)
        (conn.principalProjContMDiffMap α₀.proj)).pullback
          conn.principalProjContMDiffMap).symmL ℝ α.proj v =
        (((trivializationAt EB (TangentSpace IB)
          (conn.principalProjContMDiffMap α₀.proj)).pullback
            conn.principalProjContMDiffMap).continuousLinearEquivAt ℝ α.proj hα').symm v := by
      rw [Trivialization.symmL_apply _ hα', hR1]
    change α.2 (conn.horizontalLift α.proj
        ((trivializationAt EB (TangentSpace IB) (principalProj G P α₀.proj)).symmL ℝ
          (principalProj G P α.proj) v)) =
      α.2 (conn.horizontalLift α.proj
        (((trivializationAt EB (TangentSpace IB)
          (conn.principalProjContMDiffMap α₀.proj)).pullback
            conn.principalProjContMDiffMap).symmL ℝ α.proj v))
    rw [hL, hR, hcle]
    rfl
  · have hcomp := ContMDiff.clm_bundle_comp (b := fun α : CotangentBundle (IB.prod IG)
        (ManifoldTotalSpace G P) ↦ α.proj)
      (V₁ := Bundle.Trivial (ManifoldTotalSpace G P) EG)
      (V₂ := TangentSpace (IB.prod IG))
      (V₃ := Bundle.Trivial (ManifoldTotalSpace G P) ℝ)
      (A := fun α ↦ α.2)
      (C := fun α ↦ rightFundamentalCLM IB IG G P α.proj)
      contMDiff_id
      ((contMDiff_rightFundamentalCLM (IB := IB) (IG := IG) (G := G) (P := P)).comp hproj)
    intro α₀
    have h1 := ((contMDiffAt_hom_bundle _).mp (hcomp α₀)).2
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦
      ContinuousLinearMap.ext fun X ↦ by
        simp [ContinuousLinearMap.inCoordinates, Bundle.Trivial.eq_trivialization,
          Bundle.Trivial.symmL_trivialization, Bundle.Trivial.continuousLinearMapAt_trivialization])

/-- Smoothness of `i_{T^*P}⁻¹ : (π^* T^*B) × 𝔤^* → T^*P`. -/
theorem PrincipalConnection.contMDiff_trivTStarPFromPullback
    (conn : PrincipalConnection IB IG G P) :
    ContMDiff (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
      ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) ∞
      conn.trivTStarPFromPullback := by
  have hproj : ContMDiff (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
      (IB.prod IG) ∞ (fun q : PullbackCotangent conn × (EG →L[ℝ] ℝ) ↦ q.1.proj) :=
    (contMDiff_proj _).comp contMDiff_fst
  have h1 : ContMDiff (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
      ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) ∞
      (fun q : PullbackCotangent conn × (EG →L[ℝ] ℝ) ↦
        (TotalSpace.mk' ((EB × EG) →L[ℝ] ℝ) q.1.proj
          (q.1.2.comp (mfderiv (IB.prod IG) IB (principalProj G P) q.1.proj)) :
          CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :=
    CotangentBundle.contMDiff_mk_comp_mfderiv
      (Ψ := fun q : PullbackCotangent conn × (EG →L[ℝ] ℝ) ↦
        Bundle.Pullback.lift (conn.principalProjContMDiffMap : ManifoldTotalSpace G P → B) q.1)
      (g := fun q ↦ q.1.proj) (f := principalProj G P)
      (fun _ ↦ rfl)
      ((Bundle.Pullback.contMDiff_lift conn.principalProjContMDiffMap
        (contMDiff_principalProj IB IG G P ∞)).comp contMDiff_fst)
      hproj (contMDiff_principalProj IB IG G P ∞) (by simp)
  have h2 : ContMDiff (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
      ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ)) ∞
      (fun q : PullbackCotangent conn × (EG →L[ℝ] ℝ) ↦
        (TotalSpace.mk' ((EB × EG) →L[ℝ] ℝ) q.1.proj
          (q.2.comp (conn.evalLinear q.1.proj)) :
          CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) := by
    have hA : ContMDiff (((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ))
        ((IB.prod IG).prod 𝓘(ℝ, EG →L[ℝ] ℝ)) ∞
        (fun q : PullbackCotangent conn × (EG →L[ℝ] ℝ) ↦
          TotalSpace.mk' (EG →L[ℝ] ℝ)
            (E := fun p ↦ Bundle.Trivial (ManifoldTotalSpace G P) EG p →L[ℝ]
              Bundle.Trivial (ManifoldTotalSpace G P) ℝ p) q.1.proj q.2) := by
      intro q₀
      rw [contMDiffAt_hom_bundle]
      refine ⟨hproj q₀, contMDiffAt_snd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦
        ContinuousLinearMap.ext fun X ↦ by
          simp [ContinuousLinearMap.inCoordinates, Bundle.Trivial.eq_trivialization,
            Bundle.Trivial.symmL_trivialization,
            Bundle.Trivial.continuousLinearMapAt_trivialization])⟩
    exact ContMDiff.clm_bundle_comp (b := fun q : PullbackCotangent conn × (EG →L[ℝ] ℝ) ↦
        q.1.proj)
      (V₁ := TangentSpace (IB.prod IG))
      (V₂ := Bundle.Trivial (ManifoldTotalSpace G P) EG)
      (V₃ := Bundle.Trivial (ManifoldTotalSpace G P) ℝ)
      hA (conn.contMDiff_evalLinear.comp hproj)
  exact h1.add_sectionAlong h2

/-- The smooth diffeomorphism `i_{T^*P} : T^*P ≃ₘ^∞ (π^* T^*B) × 𝔤^*` (`\eqref{eq:triv_T*P}`). -/
@[expose] def PrincipalConnection.trivTStarPDiffeomorph (conn : PrincipalConnection IB IG G P) :
    CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)
      ≃ₘ^∞⟮(IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ),
        ((IB.prod IG).prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod 𝓘(ℝ, EG →L[ℝ] ℝ)⟯
      (PullbackCotangent conn × (EG →L[ℝ] ℝ)) where
  toFun := conn.trivTStarPToPullback
  invFun := conn.trivTStarPFromPullback
  left_inv := conn.trivTStarPFromPullback_trivTStarPToPullback
  right_inv := conn.trivTStarPToPullback_trivTStarPFromPullback
  contMDiff_toFun := conn.contMDiff_trivTStarPToPullback
  contMDiff_invFun := conn.contMDiff_trivTStarPFromPullback

@[simp]
theorem PrincipalConnection.trivTStarPDiffeomorph_apply (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    conn.trivTStarPDiffeomorph α = conn.trivTStarPToPullback α := by rfl

@[simp]
theorem PrincipalConnection.trivTStarPDiffeomorph_symm_apply (conn : PrincipalConnection IB IG G P)
    (q : PullbackCotangent conn × (EG →L[ℝ] ℝ)) :
    conn.trivTStarPDiffeomorph.symm q = conn.trivTStarPFromPullback q := by rfl

/-- The cotangent trivialization `i_{T^*P} : T^*P ≃ P ×_B T^*B × 𝔤^*` (`\eqref{eq:triv_T*P}`). -/
@[expose] def PrincipalConnection.trivTStarP (conn : PrincipalConnection IB IG G P) :
    CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ≃ TrivCotangent IB IG G P where
  toFun α := ⟨α.proj, α.2.comp (conn.horizontalLift α.proj),
    α.2.comp (rightFundamentalCLM IB IG G P α.proj)⟩
  invFun q := TotalSpace.mk' ((EB × EG) →L[ℝ] ℝ) q.point
    (q.covec.comp (mfderiv (IB.prod IG) IB (principalProj G P) q.point) +
      q.coad.comp (conn.evalLinear q.point))
  left_inv α := conn.trivTStarPFromPullback_trivTStarPToPullback α
  right_inv q := by
    rcases q with ⟨p, φ, A⟩
    have hφ : (φ.comp (mfderiv (IB.prod IG) IB (principalProj G P) p) +
        A.comp (conn.evalLinear p)).comp (conn.horizontalLift p) = φ := by
      ext v
      change φ (mfderiv (IB.prod IG) IB (principalProj G P) p (conn.horizontalLift p v)) +
        A (conn.evalLinear p (conn.horizontalLift p v)) = φ v
      rw [conn.mfderiv_principalProj_horizontalLift, conn.evalLinear_horizontalLift,
        map_zero, add_zero]
    have hA : (φ.comp (mfderiv (IB.prod IG) IB (principalProj G P) p) +
        A.comp (conn.evalLinear p)).comp (rightFundamentalCLM IB IG G P p) = A := by
      ext X
      change φ (mfderiv (IB.prod IG) IB (principalProj G P) p
          (rightFundamentalCLM IB IG G P p X)) +
        A (conn.evalLinear p (rightFundamentalCLM IB IG G P p X)) = A X
      rw [rightFundamentalCLM_apply, mfderiv_principalProj_rightFundamentalVectorField,
        conn.evalLinear_fundamental, map_zero, zero_add]
    exact TrivCotangent.ext rfl hφ hA

@[simp]
theorem PrincipalConnection.trivTStarP_point (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTStarP α).point = α.proj := by rfl

@[simp]
theorem PrincipalConnection.trivTStarP_covec (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTStarP α).covec = α.2.comp (conn.horizontalLift α.proj) := by rfl

@[simp]
theorem PrincipalConnection.trivTStarP_coad (conn : PrincipalConnection IB IG G P)
    (α : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    (conn.trivTStarP α).coad = α.2.comp (rightFundamentalCLM IB IG G P α.proj) := by rfl

@[simp]
theorem PrincipalConnection.trivTStarP_symm_proj (conn : PrincipalConnection IB IG G P)
    (q : TrivCotangent IB IG G P) :
    (conn.trivTStarP.symm q).proj = q.point := by rfl

@[simp]
theorem PrincipalConnection.trivTStarP_symm_snd (conn : PrincipalConnection IB IG G P)
    (q : TrivCotangent IB IG G P) :
    (conn.trivTStarP.symm q).2 =
      q.covec.comp (mfderiv (IB.prod IG) IB (principalProj G P) q.point) +
        q.coad.comp (conn.evalLinear q.point) := by rfl

theorem PrincipalConnection.mfderiv_principalProj_trivTP_symm (conn : PrincipalConnection IB IG G P)
    (q : TrivTangent IB IG G P) :
    mfderiv (IB.prod IG) IB (principalProj G P) q.point (conn.trivTP.symm q).2 = q.vec := by
  rw [trivTP_symm_snd, map_add, conn.mfderiv_principalProj_horizontalLift,
    mfderiv_principalProj_rightFundamentalVectorField, add_zero]

theorem PrincipalConnection.evalLinear_trivTP_symm (conn : PrincipalConnection IB IG G P)
    (q : TrivTangent IB IG G P) :
    conn.evalLinear q.point (conn.trivTP.symm q).2 = q.alg := by
  rw [trivTP_symm_snd, map_add, conn.evalLinear_horizontalLift, conn.evalLinear_fundamental,
    zero_add]

theorem PrincipalConnection.trivTStarP_symm_comp_horizontalLift
    (conn : PrincipalConnection IB IG G P) (q : TrivCotangent IB IG G P) :
    (conn.trivTStarP.symm q).2.comp (conn.horizontalLift q.point) = q.covec := by
  ext v
  change q.covec (mfderiv (IB.prod IG) IB (principalProj G P) q.point
      (conn.horizontalLift q.point v)) +
    q.coad (conn.evalLinear q.point (conn.horizontalLift q.point v)) = q.covec v
  rw [conn.mfderiv_principalProj_horizontalLift, conn.evalLinear_horizontalLift, map_zero, add_zero]

theorem PrincipalConnection.trivTStarP_symm_comp_rightFundamentalCLM
    (conn : PrincipalConnection IB IG G P) (q : TrivCotangent IB IG G P) :
    (conn.trivTStarP.symm q).2.comp (rightFundamentalCLM IB IG G P q.point) = q.coad := by
  ext X
  change q.covec (mfderiv (IB.prod IG) IB (principalProj G P) q.point
      (rightFundamentalCLM IB IG G P q.point X)) +
    q.coad (conn.evalLinear q.point (rightFundamentalCLM IB IG G P q.point X)) = q.coad X
  rw [rightFundamentalCLM_apply, mfderiv_principalProj_rightFundamentalVectorField,
    conn.evalLinear_fundamental, map_zero, zero_add]

/-- Trivialized pairing between `T^*P` and `TP` (`\eqref{eq:ev_TP}`, `main.tex` L356):
`⟨i_{T^*P}⁻¹(p, φ, A), i_{TP}⁻¹(p, v, X)⟩ = φ(v) + A(X)`. -/
theorem PrincipalConnection.trivTP_pairing (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P)
    (φ : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ)
    (A : StrongDual ℝ (GroupLieAlgebra IG G))
    (v : TangentSpace IB (principalProj G P p))
    (X : GroupLieAlgebra IG G) :
    (conn.trivTStarP.symm ⟨p, φ, A⟩).2 (conn.trivTP.symm ⟨p, v, X⟩).2 = φ v + A X := by
  rw [trivTStarP_symm_snd, trivTP_symm_snd]
  change φ (mfderiv (IB.prod IG) IB (principalProj G P) p
        (conn.horizontalLift p v + rightFundamentalVectorField (IB.prod IG) X p)) +
      A (conn.evalLinear p
        (conn.horizontalLift p v + rightFundamentalVectorField (IB.prod IG) X p)) = φ v + A X
  rw [map_add (mfderiv (IB.prod IG) IB (principalProj G P) p),
    map_add (conn.evalLinear p), conn.mfderiv_principalProj_horizontalLift,
    mfderiv_principalProj_rightFundamentalVectorField, conn.evalLinear_horizontalLift,
    conn.evalLinear_fundamental, add_zero, zero_add]

end Common

end BaseVars

end Papers.arxiv_2401_01700
