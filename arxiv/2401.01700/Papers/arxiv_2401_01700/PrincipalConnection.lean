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

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Principal Connections and Curvature

Formalizes Section 3 of Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on the Atiyah algebroid with
connection* (`arXiv:2401.01700v1`): principal connection 1-forms, Ehresmann splittings, horizontal
lifts, and curvature 2-forms.

## Main declarations

* `principalProj`: bundle projection `π : ManifoldTotalSpace G P → B` and right-action helpers.
* `PrincipalConnection`: connection 1-form `ω ∈ Ω¹(P, 𝔤)`, Ehresmann splitting `TP = Hor P ⊕ Ver P`,
  horizontal projection `pr_H`, horizontal lift `v ↦ v^H_p`, and smoothness on pullback bundles.
* `PrincipalConnection.curvature`, `curvatureForm`, `curvatureHor`: curvature 2-form
  `Ω = pr_H^* dω`, `\eqref{alternative_omega}`, Cartan structure equation
  `\eqref{structure_equation}`, repaired `\eqref{eq:curv_abuse}`, and `G`-equivariance
  `R_g^* Ω = Ad_{g⁻¹} ∘ Ω`.
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

/-! ### Bundle projection and right-action helpers -/

/-- The bundle projection `π : P → B` on the charted total space `ManifoldTotalSpace G P`. -/
def principalProj {B : Type*} (G : Type*) (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    (p : ManifoldTotalSpace G P) : B :=
  ((ManifoldTotalSpace.homeomorph G P).symm p).proj

section Projection

variable {B G : Type*} {P : B → Type*} [TopologicalSpace (TotalSpace G P)]

@[simp] theorem principalProj_apply (p : ManifoldTotalSpace G P) :
    principalProj G P p = ((ManifoldTotalSpace.homeomorph G P).symm p).proj := (rfl)

theorem principalProj_homeomorph (x : TotalSpace G P) :
    principalProj G P (ManifoldTotalSpace.homeomorph G P x) = x.proj := by simp [principalProj]

theorem principalProj_op_smul [Monoid G] [∀ b, MulAction Gᵐᵒᵖ (P b)] (g : G)
    (p : ManifoldTotalSpace G P) :
    principalProj G P (op g • p) = principalProj G P p := by simp [principalProj]

end Projection

section SmoothProjectionBase

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]

/-- The bundle projection `principalProj G P` is `C^n`. -/
theorem contMDiff_principalProj (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [TopologicalSpace G] [ChartedSpace HG G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] (n : ℕ∞ω) :
    ContMDiff (IB.prod IG) IB n (principalProj G P) :=
  ManifoldTotalSpace.contMDiff_proj n G P IB IG

/-- Evaluation of fundamental vector fields `X ↦ σ(X)_p` as a continuous linear map `𝔤 →L[ℝ] T_p P`.
-/
def rightFundamentalCLM (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (p : ManifoldTotalSpace G P) :
    GroupLieAlgebra IG G →L[ℝ] TangentSpace (IB.prod IG) p :=
  mfderiv IG (IB.prod IG) (fun g : G ↦ op g • p) 1

end SmoothProjectionBase

section SmoothProjection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]

/-- Fundamental vector fields on a principal bundle are vertical: `dπ(σ(X)_p) = 0`. -/
@[simp]
theorem mfderiv_principalProj_rightFundamentalVectorField [Group G]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [ContMDiffMul IG 1 G]
    (p : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) IB (principalProj G P) p
        (rightFundamentalVectorField (IB.prod IG) X p) = 0 :=
  TauCeti.PrincipalBundle.mfderiv_proj_rightFundamentalVectorField p X

/-- The differential of `principalProj G P` is invariant under right translation `R_g`. -/
theorem mfderiv_principalProj_comp_op_smul [Group G]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [ContMDiffMul IG 1 G]
    (g : G) (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) IB (principalProj G P) (op g • p)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p v) =
      mfderiv (IB.prod IG) IB (principalProj G P) p v := by
  have hproj : MDifferentiableAt (IB.prod IG) IB (principalProj G P) (op g • p) :=
    (contMDiff_principalProj IB IG G P 1 (op g • p)).mdifferentiableAt one_ne_zero
  have hsmul : MDifferentiableAt (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p :=
    (contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) p).mdifferentiableAt one_ne_zero
  have hcomp : principalProj G P ∘ (fun y : ManifoldTotalSpace G P ↦ op g • y) =
      principalProj G P := funext fun y ↦ principalProj_op_smul g y
  have h := mfderiv_comp_apply_of_eq p hproj hsmul rfl v
  rw [hcomp] at h
  exact h.symm

@[simp]
theorem rightFundamentalCLM_apply [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    (p : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    rightFundamentalCLM IB IG G P p X = rightFundamentalVectorField (IB.prod IG) X p := by
  rw [rightFundamentalCLM, rightFundamentalVectorField_apply]; rfl

/-- `p ↦ rightFundamentalCLM IB IG G P p` is a smooth section of `Hom(P × 𝔤, TP)`. -/
theorem contMDiff_rightFundamentalCLM [Group G] [IsManifold IB ∞ B] [LieGroup IG ∞ G]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] :
    ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, EG →L[ℝ] EB × EG)) ∞
      (fun p : ManifoldTotalSpace G P ↦ TotalSpace.mk' (EG →L[ℝ] EB × EG)
        (E := fun q ↦ Bundle.Trivial (ManifoldTotalSpace G P) EG q →L[ℝ]
          TangentSpace (IB.prod IG) q)
        p (rightFundamentalCLM IB IG G P p)) := by
  intro p₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let f : ManifoldTotalSpace G P → G → ManifoldTotalSpace G P := fun p g ↦ op g • p
  let c : ManifoldTotalSpace G P → G := fun _ ↦ 1
  have hsmul : ContMDiffAt ((IB.prod IG).prod IG) (IB.prod IG) ∞ (Function.uncurry f) (p₀, c p₀) :=
    TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (p₀, (1 : G))
  have hd := hsmul.mfderiv (m := ∞) f c contMDiffAt_const (by simp)
  have hfc : (fun p ↦ f p (c p)) = id := funext fun p ↦ by simp [f, c]
  rw [hfc] at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
    ContinuousLinearMap.ext fun X ↦ ?_)
  simp only [ContinuousLinearMap.inCoordinates, inTangentCoordinates,
    Bundle.Trivial.eq_trivialization (ManifoldTotalSpace G P) EG (trivializationAt _ _ p₀),
    Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.comp_apply,
    rightFundamentalCLM, f, c]
  have h1 : (trivializationAt EG (TangentSpace IG) (1 : G)).symmL ℝ (1 : G) X = X :=
    TauCeti.Manifold.symmL_trivializationAt_self (1 : G) X
  exact congrArg ((trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).continuousLinearMapAt
    ℝ p ∘ mfderiv IG (IB.prod IG) (fun g : G ↦ op g • p) 1) h1.symm

/-- Along any `C^n` map `p : M → P` and `C^n` map `X : M → 𝔤`, `x ↦ ⟨p x, σ(X x)_{p x}⟩` is `C^n`.
-/
theorem contMDiffAt_totalSpaceMk_rightFundamentalVectorField [Group G]
    [IsManifold IB ∞ B] [LieGroup IG ∞ G]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG]
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {n : ℕ∞ω} [ENat.LEInfty n] {x₀ : M}
    {p : M → ManifoldTotalSpace G P} {X : M → GroupLieAlgebra IG G}
    (hp : ContMDiffAt IM (IB.prod IG) n p x₀)
    (hX : ContMDiffAt IM 𝓘(ℝ, EG) n (M' := EG) (fun x ↦ X x) x₀) :
    ContMDiffAt IM (IB.prod IG).tangent n
      (fun x ↦ (TotalSpace.mk' (EB × EG) (p x)
        (rightFundamentalVectorField (IB.prod IG) (X x) (p x)) :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x₀ := by
  have hR := ((contMDiff_rightFundamentalCLM (IB := IB) (IG := IG) (G := G) (P := P)).of_le
    ENat.LEInfty.out).contMDiffAt.comp x₀ hp
  have hX' : ContMDiffAt IM ((IB.prod IG).prod 𝓘(ℝ, EG)) n
      (fun x ↦ TotalSpace.mk' EG (E := Bundle.Trivial (ManifoldTotalSpace G P) EG) (p x) (X x))
      x₀ := Bundle.contMDiffAt_totalSpace_iff.2 ⟨hp, hX⟩
  exact (ContMDiffAt.clm_bundle_apply (b := p) hR hX').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦
      TotalSpace.ext rfl (heq_of_eq (rightFundamentalCLM_apply (p x) (X x)).symm))

private def localSectionThrough (p : ManifoldTotalSpace G P) (b : B) : ManifoldTotalSpace G P :=
  let x := (ManifoldTotalSpace.homeomorph G P).symm p
  let e := trivializationAt G P x.proj
  ManifoldTotalSpace.homeomorph G P (e.toOpenPartialHomeomorph.symm (b, (e x).2))

private theorem localSectionThrough_self (p : ManifoldTotalSpace G P) :
    localSectionThrough (G := G) (P := P) p (principalProj G P p) = p := by
  set x := (ManifoldTotalSpace.homeomorph G P).symm p
  have hx := (trivializationAt G P x.proj).mem_source.2 (mem_baseSet_trivializationAt G P x.proj)
  change ManifoldTotalSpace.homeomorph G P
    ((trivializationAt G P x.proj).toOpenPartialHomeomorph.symm (x.proj,
      (trivializationAt G P x.proj x).2)) = p
  rw [(trivializationAt G P x.proj).symm_apply_mk_proj hx, Homeomorph.apply_symm_apply]

private theorem mfderiv_principalProj_localSectionThrough (p : ManifoldTotalSpace G P)
    (v : TangentSpace IB (principalProj G P p)) :
    mfderiv (IB.prod IG) IB (principalProj G P) p
        (mfderiv IB (IB.prod IG) (localSectionThrough (G := G) (P := P) p)
          (principalProj G P p) v) = v := by
  set x := (ManifoldTotalSpace.homeomorph G P).symm p
  set e := trivializationAt G P x.proj
  have hs : MDifferentiableAt IB (IB.prod IG) (localSectionThrough (G := G) (P := P) p) x.proj :=
    (ManifoldTotalSpace.contMDiffAt_trivializationAt_symm (n := ∞) (IB := IB) (IF := IG)
      x.proj (e x).2).mdifferentiableAt (by simp)
  have hproj := (contMDiff_principalProj IB IG G P 1 p).mdifferentiableAt one_ne_zero
  have hcomp : principalProj G P ∘ localSectionThrough (G := G) (P := P) p =ᶠ[𝓝 x.proj] id := by
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P x.proj)] with b hb
    simpa [localSectionThrough] using e.proj_symm_apply' hb
  have h := mfderiv_comp_apply_of_eq x.proj hproj hs (localSectionThrough_self p) v
  rw [hcomp.mfderiv_eq, mfderiv_id] at h
  exact h.symm

end SmoothProjection

/-! ### Principal connection 1-form, Ehresmann splitting, and horizontal lift -/

/-- A **principal connection** on a smooth principal `G`-bundle `P → B` (Section 3 of
Grabowska–Korzeb–Krawczyk), given by a smooth `𝔤`-valued connection 1-form `ω ∈ Ω¹(P, 𝔤)` with
`ω(σ(X)) = X` (`\eqref{eq:pr_con_form_1}`) and `R_g^* ω = Ad_{g⁻¹} ∘ ω` (`\eqref{eq:pr_con_1form}`).
-/
structure PrincipalConnection
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    [ContMDiffFiberBundle ∞ G P IB IG] where
  /-- The `𝔤`-valued connection 1-form `ω ∈ Ω¹(P, 𝔤)` (model fibre `EG = GroupLieAlgebra IG G`). -/
  form : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1
  /-- Reproducing property on fundamental vector fields: `ω(σ(X)) = X`. -/
  apply_fundamental (p : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    form.1 p ![rightFundamentalVectorField (IB.prod IG) X p] = X
  /-- Right equivariance of the connection 1-form: `R_g^* ω = Ad_{g⁻¹} ∘ ω`. -/
  equivariant (g : G) (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    form.1 (op g • p)
        ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (form.1 p ![v])

namespace PrincipalConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  (conn : PrincipalConnection IB IG G P)

/-- Pointwise evaluation of the connection 1-form as a continuous linear map `T_p P →L[ℝ] 𝔤`. -/
@[expose] def evalLinear (p : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) p →L[ℝ] GroupLieAlgebra IG G :=
  SmoothForm.degreeOneEquiv conn.form p

/-- Pointwise evaluation of `conn.evalLinear` agrees with the underlying 1-form `conn.form`. -/
theorem evalLinear_apply (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    conn.evalLinear p v = conn.form.1 p ![v] :=
  SmoothForm.degreeOneEquiv_apply_apply_vec conn.form p v

@[simp]
theorem evalLinear_fundamental (p : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    conn.evalLinear p (rightFundamentalVectorField (IB.prod IG) X p) = X := by
  rw [evalLinear_apply, conn.apply_fundamental]

@[simp]
theorem evalLinear_op_smul (g : G) (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    conn.evalLinear (op g • p)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p v) =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (conn.evalLinear p v) := by
  rw [evalLinear_apply, evalLinear_apply, conn.equivariant]

/-- `p ↦ conn.evalLinear p` is a smooth section of `Hom(TP, P × 𝔤)`. -/
theorem contMDiff_evalLinear :
    ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] EG)) ∞
      (fun p ↦ TotalSpace.mk' ((EB × EG) →L[ℝ] EG)
        (E := fun q ↦ TangentSpace (IB.prod IG) q →L[ℝ]
          Bundle.Trivial (ManifoldTotalSpace G P) EG q)
        p (conn.evalLinear p)) :=
  (SmoothForm.degreeOneEquiv conn.form).contMDiff

/-- Evaluating `conn.evalLinear` along a `C^n` family of tangent vectors on `P` is `C^n`. -/
theorem contMDiffAt_evalLinear_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {n : ℕ∞ω} [ENat.LEInfty n] {x₀ : M}
    {p : M → ManifoldTotalSpace G P} {V : ∀ x, TangentSpace (IB.prod IG) (p x)}
    (hV : ContMDiffAt IM (IB.prod IG).tangent n
      (fun x ↦ (TotalSpace.mk' (EB × EG) (p x) (V x) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x₀) :
    ContMDiffAt IM 𝓘(ℝ, EG) n (M' := EG) (fun x ↦ conn.evalLinear (p x) (V x)) x₀ := by
  have hp : ContMDiffAt IM (IB.prod IG) n p x₀ := (Bundle.contMDiffAt_totalSpace_iff.mp hV).1
  have hω := ((conn.contMDiff_evalLinear).of_le ENat.LEInfty.out).contMDiffAt.comp x₀ hp
  exact (Bundle.contMDiffAt_totalSpace_iff.mp (ContMDiffAt.clm_bundle_apply (b := p)
    (F₂ := EG) (E₂ := Bundle.Trivial (ManifoldTotalSpace G P) EG)
    (ϕ := fun m ↦ (conn.evalLinear (p m) :
      TangentSpace (IB.prod IG) (p m) →L[ℝ] Bundle.Trivial (ManifoldTotalSpace G P) EG (p m)))
    hω hV)).2

/-- The Ehresmann horizontal subspace `Hor_p P := ker ω_p` at `p`. -/
def horizontalSubspace (p : ManifoldTotalSpace G P) :
    Submodule ℝ (TangentSpace (IB.prod IG) p) := (conn.evalLinear p).ker

@[simp] theorem mem_horizontalSubspace_iff (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    v ∈ conn.horizontalSubspace p ↔ conn.evalLinear p v = 0 := Iff.rfl

/-- The vertical subspace `Ver_p P := ker(dπ_p)` at `p`. -/
def verticalSubspace (_ : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P) :
    Submodule ℝ (TangentSpace (IB.prod IG) p) :=
  (mfderiv (IB.prod IG) IB (principalProj G P) p).ker

@[simp] theorem mem_verticalSubspace_iff (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    v ∈ conn.verticalSubspace p ↔ mfderiv (IB.prod IG) IB (principalProj G P) p v = 0 := Iff.rfl

/-- The horizontal projection `pr_H : T_p P →L[ℝ] T_p P` sending `v ↦ v - σ(ω(v))_p`. -/
def horizontalProj (p : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) p →L[ℝ] TangentSpace (IB.prod IG) p :=
  ContinuousLinearMap.id ℝ (TangentSpace (IB.prod IG) p) -
    (rightFundamentalCLM IB IG G P p).comp (conn.evalLinear p)

@[simp] theorem horizontalProj_apply (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    conn.horizontalProj p v =
      v - rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p v) p := by
  simp [horizontalProj]

theorem horizontalProj_mem_horizontal (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) : conn.evalLinear p (conn.horizontalProj p v) = 0 := by
  simp [horizontalProj_apply]

theorem horizontalProj_idempotent (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    conn.horizontalProj p (conn.horizontalProj p v) = conn.horizontalProj p v := by
  rw [horizontalProj_apply, horizontalProj_mem_horizontal, rightFundamentalVectorField_zero,
    Pi.zero_apply, sub_zero]

theorem horizontalProj_fundamental (p : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    conn.horizontalProj p (rightFundamentalVectorField (IB.prod IG) X p) = 0 := by
  simp [horizontalProj_apply]

/-- `horizontalProj` fixes every horizontal vector. -/
theorem horizontalProj_of_mem_horizontal {p : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) p} (hv : conn.evalLinear p v = 0) :
    conn.horizontalProj p v = v := by
  rw [horizontalProj_apply, hv, rightFundamentalVectorField_zero, Pi.zero_apply, sub_zero]

theorem mfderiv_principalProj_horizontalProj (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) IB (principalProj G P) p (conn.horizontalProj p v) =
      mfderiv (IB.prod IG) IB (principalProj G P) p v := by
  rw [horizontalProj_apply, map_sub, mfderiv_principalProj_rightFundamentalVectorField, sub_zero]

/-- The Ehresmann direct-sum decomposition `T_p P = Hor_p P ⊕ Ver_p P`. -/
theorem isCompl_horizontal_vertical (p : ManifoldTotalSpace G P) :
    IsCompl (conn.horizontalSubspace p) (conn.verticalSubspace p) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hvH hvV
    have hvV' : v ∈ LinearMap.range
        (TauCeti.PrincipalBundle.rightFundamentalLinearMap IB IG p) := by
      rw [TauCeti.PrincipalBundle.range_rightFundamentalLinearMap_eq_ker_mfderiv_proj]; exact hvV
    obtain ⟨X, rfl⟩ := hvV'
    have hX : X = 0 := by simpa [mem_horizontalSubspace_iff] using hvH
    simp [hX]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hsum : v = conn.horizontalProj p v +
        rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p v) p := by
      simp [horizontalProj_apply]
    rw [hsum]
    exact Submodule.add_mem_sup (conn.horizontalProj_mem_horizontal p v)
      (mfderiv_principalProj_rightFundamentalVectorField p (conn.evalLinear p v))

/-- Right-equivariance of the horizontal projection: `d(R_g)(pr_H v) = pr_H(d(R_g) v)`. -/
theorem horizontalProj_op_smul (g : G) (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p (conn.horizontalProj p v) =
      conn.horizontalProj (op g • p)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p v) := by
  rw [horizontalProj_apply, map_sub,
    TauCeti.PrincipalBundle.mfderiv_op_smul_rightFundamentalVectorField,
    ← conn.evalLinear_op_smul, horizontalProj_apply]

/-- Principal Ehresmann equivariance (`\eqref{eq:ehr_pr_con}`): `d(R_g)(Hor_p P) = Hor_{pg} P`. -/
theorem map_horizontalSubspace_op_smul (g : G) (p : ManifoldTotalSpace G P) :
    (conn.horizontalSubspace p).map
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p).toLinearMap =
      conn.horizontalSubspace (op g • p) := by
  ext w
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, mem_horizontalSubspace_iff]
  refine ⟨by rintro ⟨v, hv, rfl⟩; rw [conn.evalLinear_op_smul, hv, map_zero], fun hw ↦ ?_⟩
  have hpt : op g⁻¹ • (op g • p) = p := by
    rw [smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  refine ⟨mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g⁻¹ • y) (op g • p) w, ?_, ?_⟩
  · have h := conn.evalLinear_op_smul g⁻¹ (op g • p) w
    rw [hpt, hw, map_zero] at h; exact h
  · have hcomp : (fun y : ManifoldTotalSpace G P ↦ op g • y) ∘ (fun y ↦ op g⁻¹ • y) = id :=
      funext fun y ↦ by simp [smul_smul]
    have h := mfderiv_comp_apply_of_eq (op g • p)
      ((contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) p).mdifferentiableAt one_ne_zero)
      ((contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g⁻¹) (op g • p)).mdifferentiableAt
        one_ne_zero) hpt w
    rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at h; exact h.symm

/-- `p ↦ conn.horizontalProj p` is a smooth section of `End(TP)`. -/
theorem contMDiff_horizontalProjSection :
    ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] (EB × EG))) ∞
      (fun p ↦ TotalSpace.mk' ((EB × EG) →L[ℝ] (EB × EG))
        (E := fun q ↦ TangentSpace (IB.prod IG) q →L[ℝ] TangentSpace (IB.prod IG) q)
        p (conn.horizontalProj p)) := by
  have hId : ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] (EB × EG))) ∞
      (fun p : ManifoldTotalSpace G P ↦ TotalSpace.mk' ((EB × EG) →L[ℝ] (EB × EG))
        (E := fun q : ManifoldTotalSpace G P ↦
          TangentSpace (IB.prod IG) q →L[ℝ] TangentSpace (IB.prod IG) q)
        p (ContinuousLinearMap.id ℝ (TangentSpace (IB.prod IG) p))) := by
    refine (SmoothBundleForm.degreeOneEquiv (SmoothBundleForm.tangentIdentity (I := IB.prod IG)
      (M := ManifoldTotalSpace G P))).contMDiff.congr fun p ↦ ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext v
    simp [SmoothBundleForm.degreeOneEquiv_apply_apply, SmoothBundleForm.tangentIdentity_apply]
  have hComp : ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] (EB × EG))) ∞
      (fun p : ManifoldTotalSpace G P ↦ TotalSpace.mk' ((EB × EG) →L[ℝ] (EB × EG))
        (E := fun q : ManifoldTotalSpace G P ↦
          TangentSpace (IB.prod IG) q →L[ℝ] TangentSpace (IB.prod IG) q)
        p ((rightFundamentalCLM IB IG G P p).comp (conn.evalLinear p))) :=
    ContMDiff.clm_bundle_comp (b := id) (V₂ := Bundle.Trivial (ManifoldTotalSpace G P) EG)
      (A := fun p ↦ (rightFundamentalCLM IB IG G P p :
        Bundle.Trivial (ManifoldTotalSpace G P) EG p →L[ℝ] TangentSpace (IB.prod IG) p))
      (C := fun p ↦ (conn.evalLinear p :
        TangentSpace (IB.prod IG) p →L[ℝ] Bundle.Trivial (ManifoldTotalSpace G P) EG p))
      (contMDiff_rightFundamentalCLM (IB := IB) (IG := IG) (G := G) (P := P))
      conn.contMDiff_evalLinear
  exact hId.sub_section hComp

/-- Applying `conn.horizontalProj` preserves `C^n` regularity of any family of tangent vectors. -/
theorem contMDiffAt_horizontalProj_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {n : ℕ∞ω} [ENat.LEInfty n] {x₀ : M}
    {p : M → ManifoldTotalSpace G P} {V : ∀ x, TangentSpace (IB.prod IG) (p x)}
    (hV : ContMDiffAt IM (IB.prod IG).tangent n
      (fun x ↦ (TotalSpace.mk' (EB × EG) (p x) (V x) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x₀) :
    ContMDiffAt IM (IB.prod IG).tangent n
      (fun x ↦ (TotalSpace.mk' (EB × EG) (p x) (conn.horizontalProj (p x) (V x)) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x₀ := by
  have hp : ContMDiffAt IM (IB.prod IG) n p x₀ := (Bundle.contMDiffAt_totalSpace_iff.mp hV).1
  have hpr := ((conn.contMDiff_horizontalProjSection).of_le
    ENat.LEInfty.out).contMDiffAt.comp x₀ hp
  exact ContMDiffAt.clm_bundle_apply (b := p) hpr hV

/-- If `V` is a smooth vector field on `P`, then `p ↦ pr_H(V p)` is smooth. -/
theorem contMDiff_horizontalProj_field
    {V : ∀ p : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) p}
    (hV : ContMDiff (IB.prod IG) (IB.prod IG).tangent ∞
      (fun p ↦ (TotalSpace.mk' (EB × EG) p (V p) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)))) :
    ContMDiff (IB.prod IG) (IB.prod IG).tangent ∞
      (fun p ↦ (TotalSpace.mk' (EB × EG) p (conn.horizontalProj p (V p)) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :=
  fun p ↦ conn.contMDiffAt_horizontalProj_apply (hV p)

/-- Equivalence with Ehresmann connections (`main.tex` L290): `ω(w) = σ_p⁻¹(w - pr_H w)`. -/
theorem evalLinear_eq_verticalEquiv_symm_sub_horizontalProj (p : ManifoldTotalSpace G P)
    (w : TangentSpace (IB.prod IG) p) :
    conn.evalLinear p w =
      (TauCeti.PrincipalBundle.verticalLinearEquiv IB IG p).symm
        ⟨w - conn.horizontalProj p w, by
          rw [horizontalProj_apply, sub_sub_cancel]
          exact TauCeti.PrincipalBundle.mfderiv_proj_rightFundamentalVectorField p _⟩ :=
  ((TauCeti.PrincipalBundle.verticalLinearEquiv IB IG p).eq_symm_apply).2
    (Subtype.ext (by simp [horizontalProj_apply]))

/-! ### Horizontal lift -/

/-- The **horizontal lift** `v ↦ v^H_p` from `T_{π(p)} B` to `T_p P` (`main.tex` L269–273),
uniquely characterized by `dπ(v^H_p) = v` and `ω(v^H_p) = 0`. -/
def horizontalLift (p : ManifoldTotalSpace G P) :
    TangentSpace IB (principalProj G P p) →L[ℝ] TangentSpace (IB.prod IG) p :=
  (conn.horizontalProj p).comp
    (show TangentSpace IB (principalProj G P p) →L[ℝ] TangentSpace (IB.prod IG) p from
      mfderiv IB (IB.prod IG) (localSectionThrough (G := G) (P := P) p) (principalProj G P p))

@[simp]
theorem mfderiv_principalProj_horizontalLift (p : ManifoldTotalSpace G P)
    (v : TangentSpace IB (principalProj G P p)) :
    mfderiv (IB.prod IG) IB (principalProj G P) p (conn.horizontalLift p v) = v := by
  change mfderiv (IB.prod IG) IB (principalProj G P) p (conn.horizontalProj p _) = v
  rw [conn.mfderiv_principalProj_horizontalProj]
  exact mfderiv_principalProj_localSectionThrough p v

@[simp]
theorem evalLinear_horizontalLift (p : ManifoldTotalSpace G P)
    (v : TangentSpace IB (principalProj G P p)) :
    conn.evalLinear p (conn.horizontalLift p v) = 0 :=
  conn.horizontalProj_mem_horizontal p _

theorem horizontalProj_horizontalLift (p : ManifoldTotalSpace G P)
    (v : TangentSpace IB (principalProj G P p)) :
    conn.horizontalProj p (conn.horizontalLift p v) = conn.horizontalLift p v :=
  conn.horizontalProj_of_mem_horizontal (conn.evalLinear_horizontalLift p v)

/-- Uniqueness of the horizontal lift: any horizontal vector projecting to `v` equals `v^H_p`. -/
theorem horizontalLift_unique {p : ManifoldTotalSpace G P}
    {v : TangentSpace IB (principalProj G P p)} {w : TangentSpace (IB.prod IG) p}
    (hproj : mfderiv (IB.prod IG) IB (principalProj G P) p w = v)
    (hhor : conn.evalLinear p w = 0) :
    w = conn.horizontalLift p v :=
  sub_eq_zero.mp ((Submodule.disjoint_def.mp (conn.isCompl_horizontal_vertical p).disjoint) _
    (by simp [mem_horizontalSubspace_iff, hhor]) (by simp [mem_verticalSubspace_iff, hproj]))

@[simp]
theorem horizontalLift_mfderiv_principalProj (p : ManifoldTotalSpace G P)
    (w : TangentSpace (IB.prod IG) p) :
    conn.horizontalLift p (mfderiv (IB.prod IG) IB (principalProj G P) p w) =
      conn.horizontalProj p w :=
  (conn.horizontalLift_unique (conn.mfderiv_principalProj_horizontalProj p w)
    (conn.horizontalProj_mem_horizontal p w)).symm

/-- Every tangent vector `w ∈ T_p P` decomposes uniquely as `w = (dπ w)^H_p + σ(ω w)_p`. -/
theorem eq_horizontalLift_add_fundamental (p : ManifoldTotalSpace G P)
    (w : TangentSpace (IB.prod IG) p) :
    w = conn.horizontalLift p (mfderiv (IB.prod IG) IB (principalProj G P) p w) +
      rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p w) p := by
  rw [conn.horizontalLift_mfderiv_principalProj, horizontalProj_apply, sub_add_cancel]

/-- Right-invariance of horizontal lifts: `d(R_g)(v^H_p) = v^H_{pg}`. -/
@[simp]
theorem mfderiv_op_smul_horizontalLift (g : G) (p : ManifoldTotalSpace G P)
    (v : TangentSpace IB (principalProj G P p)) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p (conn.horizontalLift p v) =
      conn.horizontalLift (op g • p) v := by
  apply conn.horizontalLift_unique
  · rw [mfderiv_principalProj_comp_op_smul, conn.mfderiv_principalProj_horizontalLift]
  · rw [conn.evalLinear_op_smul, conn.evalLinear_horizontalLift, map_zero]

/-- Smoothness of horizontal lift along any `C^n` family `(p x, v x)`. -/
theorem contMDiffAt_horizontalLift_comp
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {n : ℕ∞ω} [ENat.LEInfty n] {x₀ : M}
    {p : M → ManifoldTotalSpace G P} {v : ∀ x, TangentSpace IB (principalProj G P (p x))}
    (hp : ContMDiffAt IM (IB.prod IG) n p x₀)
    (hv : ContMDiffAt IM IB.tangent n
      (fun x ↦ (TotalSpace.mk' EB (principalProj G P (p x)) (v x) : TangentBundle IB B)) x₀) :
    ContMDiffAt IM (IB.prod IG).tangent n
      (fun x ↦ (TotalSpace.mk' (EB × EG) (p x) (conn.horizontalLift (p x) (v x)) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x₀ := by
  have hn : n + 1 ≤ (∞ : ℕ∞ω) := by
    calc n + 1 ≤ (∞ : ℕ∞ω) + 1 := add_le_add_left ENat.LEInfty.out 1
    _ = (∞ : ℕ∞ω) := by simp
  set b₀ := principalProj G P (p x₀)
  set e := trivializationAt G P b₀
  let Φ : B × G → ManifoldTotalSpace G P := fun y ↦
    ManifoldTotalSpace.homeomorph G P (e.toOpenPartialHomeomorph.symm y)
  let g : M → G := fun x ↦ (e ((ManifoldTotalSpace.homeomorph G P).symm (p x))).2
  have hg : ContMDiffAt IM IG n g x₀ :=
    (ManifoldTotalSpace.contMDiffAt_trivializationAt_snd n IB IG (p x₀)).comp x₀ hp
  have htgt : (b₀, g x₀) ∈ e.target := e.mem_target.2 (mem_baseSet_trivializationAt G P b₀)
  have hTΦ := ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := ∞) (IB := IB)
    (IF := IG) e).contMDiffAt (e.open_target.mem_nhds htgt)).contMDiffAt_tangentMap
      (X := TotalSpace.mk' (EB × EG) (b₀, g x₀) (v x₀, 0)) hn
  have hpair : ContMDiffAt IM (IB.prod IG).tangent n
      (fun x ↦ (equivTangentBundleProd IB B IG G).symm
        (TotalSpace.mk' EB (principalProj G P (p x)) (v x),
          TotalSpace.mk' EG (g x) (0 : TangentSpace IG (g x)))) x₀ :=
    (contMDiff_equivTangentBundleProd_symm (I := IB) (M := B) (I' := IG) (M' := G) _).comp x₀
      (hv.prodMk (((contMDiff_zeroSection ℝ (TangentSpace IG)).contMDiffAt).comp x₀ hg))
  have hnhds : ∀ᶠ x in 𝓝 x₀, principalProj G P (p x) ∈ e.baseSet :=
    ((contMDiff_principalProj IB IG G P 1).continuous.continuousAt.comp
      hp.continuousAt).preimage_mem_nhds (e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt G P b₀))
  have hΦeq : ∀ᶠ x in 𝓝 x₀, Φ (principalProj G P (p x), g x) = p x := by
    filter_upwards [hnhds] with x hx
    simp only [Φ, g, principalProj]
    rw [e.symm_apply_mk_proj (e.mem_source.2 hx), Homeomorph.apply_symm_apply]
  let W : ∀ x, TangentSpace (IB.prod IG) (p x) := fun x ↦
    mfderiv (IB.prod IG) (IB.prod IG) Φ (principalProj G P (p x), g x) (v x, 0)
  have hW : ContMDiffAt IM (IB.prod IG).tangent n
      (fun x ↦ (TotalSpace.mk' (EB × EG) (p x) (W x) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x₀ := by
    refine (hTΦ.comp x₀ hpair).congr_of_eventuallyEq ?_
    filter_upwards [hΦeq] with x hx
    simp only [Function.comp_apply, equivTangentBundleProd, Equiv.coe_fn_symm_mk]
    have hmk : ∀ (y : ManifoldTotalSpace G P) (u : EB × EG),
        y = p x → u = W x →
        (⟨p x, W x⟩ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) = ⟨y, u⟩ := by
      rintro y u rfl rfl; rfl
    exact hmk _ _ hx rfl
  refine (conn.contMDiffAt_horizontalProj_apply hW).congr_of_eventuallyEq ?_
  filter_upwards [hnhds, hΦeq] with x hx hpx
  have hlift : conn.horizontalProj (p x) (W x) = conn.horizontalLift (p x) (v x) := by
    apply conn.horizontalLift_unique _ (conn.horizontalProj_mem_horizontal (p x) (W x))
    rw [conn.mfderiv_principalProj_horizontalProj]
    have htgt_x : (principalProj G P (p x), g x) ∈ e.target := e.mem_target.2 hx
    have hΦx := ((ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := 1) (IB := IB)
      (IF := IG) e).contMDiffAt (e.open_target.mem_nhds htgt_x)).mdifferentiableAt one_ne_zero
    have hcomp : principalProj G P ∘ Φ =ᶠ[𝓝 (principalProj G P (p x), g x)] Prod.fst := by
      filter_upwards [e.open_target.mem_nhds htgt_x] with y hy
      simpa [Φ] using e.proj_symm_apply hy
    have hc := mfderiv_comp_apply_of_eq (principalProj G P (p x), g x)
      ((contMDiff_principalProj IB IG G P 1 (p x)).mdifferentiableAt one_ne_zero) hΦx hpx (v x, 0)
    rw [hcomp.mfderiv_eq, mfderiv_fst] at hc; exact hc.symm
  simp only [hlift]

/-- The bundle projection packaged as a continuous map `C(ManifoldTotalSpace G P, B)`. -/
def principalProjContinuousMap (_ : PrincipalConnection IB IG G P) :
    ContinuousMap (ManifoldTotalSpace G P) B :=
  ⟨principalProj G P, (contMDiff_principalProj IB IG G P ∞).continuous⟩

/-- The horizontal lift `TotalSpace EB (π *ᵖ TB) → TP` on the pullback bundle is smooth. -/
theorem contMDiff_horizontalLift_pullback :
    ContMDiff ((IB.prod IG).prod 𝓘(ℝ, EB)) (IB.prod IG).tangent ∞
      (fun q : TotalSpace EB (Bundle.Pullback
          (conn.principalProjContinuousMap : ManifoldTotalSpace G P → B)
          (TangentSpace IB)) ↦
        (TotalSpace.mk' (EB × EG) q.proj (conn.horizontalLift q.proj q.2) :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) := fun q ↦
  conn.contMDiffAt_horizontalLift_comp (Bundle.contMDiffAt_proj _)
    (Bundle.Pullback.contMDiffAt_lift conn.principalProjContinuousMap
      (contMDiff_principalProj IB IG G P ∞ q.proj))

/-- The horizontal lift of a base vector field `v` on `B` as a vector field on `P`. -/
def horizontalLiftField (v : ∀ b : B, TangentSpace IB b) (p : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) p :=
  conn.horizontalLift p (v (principalProj G P p))

@[simp]
theorem horizontalLiftField_apply (v : ∀ b : B, TangentSpace IB b) (p : ManifoldTotalSpace G P) :
    conn.horizontalLiftField v p = conn.horizontalLift p (v (principalProj G P p)) :=
  (rfl)

/-- Pointwise smoothness of the horizontal lift of a base vector field `v`. -/
theorem contMDiffAt_horizontalLiftField {n : ℕ∞ω} [ENat.LEInfty n]
    {v : ∀ b : B, TangentSpace IB b} {p : ManifoldTotalSpace G P}
    (hv : ContMDiffAt IB IB.tangent n
      (fun b ↦ (TotalSpace.mk' EB b (v b) : TangentBundle IB B)) (principalProj G P p)) :
    ContMDiffAt (IB.prod IG) (IB.prod IG).tangent n
      (fun q ↦ (TotalSpace.mk' (EB × EG) q (conn.horizontalLiftField v q) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p :=
  conn.contMDiffAt_horizontalLift_comp contMDiffAt_id
    (hv.comp p ((contMDiff_principalProj IB IG G P ∞ p).of_le ENat.LEInfty.out))

/-- Global smoothness of the horizontal lift of a smooth base vector field `v`. -/
theorem contMDiff_horizontalLiftField {v : ∀ b : B, TangentSpace IB b}
    (hv : ContMDiff IB IB.tangent ∞
      (fun b ↦ (TotalSpace.mk' EB b (v b) : TangentBundle IB B))) :
    ContMDiff (IB.prod IG) (IB.prod IG).tangent ∞
      (fun q ↦ (TotalSpace.mk' (EB × EG) q (conn.horizontalLiftField v q) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :=
  fun p ↦ conn.contMDiffAt_horizontalLiftField (hv (principalProj G P p))

/-! ### Lie brackets with fundamental vector fields and curvature 2-form -/

/-- Any right-invariant vector field `V` on `P` differentiable at `p` commutes at `p` with every
fundamental vector field `σ(Y)`. -/
theorem mlieBracket_of_rightInvariant_rightFundamentalVectorField
    [CompleteSpace EB] [CompleteSpace EG]
    {V : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q} {p : ManifoldTotalSpace G P}
    (hV : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun q ↦ (TotalSpace.mk' (EB × EG) q (V q) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p)
    (hinv : ∀ (g : G) (q : ManifoldTotalSpace G P),
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) q (V q) = V (op g • q))
    (Y : GroupLieAlgebra IG G) :
    VectorField.mlieBracket (IB.prod IG) V (rightFundamentalVectorField (IB.prod IG) Y) p = 0 := by
  have : IsManifold IB (minSmoothness ℝ 2) B := IsManifold.of_le (n := ∞) (by simp)
  have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : IsManifold IG (minSmoothness ℝ 2) G := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle (minSmoothness ℝ 2) G P IB IG :=
    ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  let A : ManifoldTotalSpace G P × G → ManifoldTotalSpace G P := fun q ↦ op q.2 • q.1
  let Vtilde := TauCeti.Manifold.prodVectorField V (0 : ∀ g : G, TangentSpace IG g)
  let Ytilde := TauCeti.Manifold.prodVectorField
    (0 : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q)
    (mulInvariantVectorField (I := IG) Y)
  have h0G : MDifferentiableAt IG IG.tangent
      (fun g : G ↦ (TotalSpace.mk' EG g (0 : TangentSpace IG g) : TangentBundle IG G)) (1 : G) :=
    (contMDiff_zeroSection (n := 1) ℝ (TangentSpace IG) (1 : G)).mdifferentiableAt one_ne_zero
  have h0P : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun q : ManifoldTotalSpace G P ↦ (TotalSpace.mk' (EB × EG) q
        (0 : TangentSpace (IB.prod IG) q) :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p :=
    (contMDiff_zeroSection (n := 1) ℝ (TangentSpace (IB.prod IG)) p).mdifferentiableAt one_ne_zero
  have hY : MDifferentiableAt IG IG.tangent
      (fun g : G ↦ (TotalSpace.mk' EG g (mulInvariantVectorField (I := IG) Y g) :
        TangentBundle IG G)) (1 : G) := mdifferentiableAt_mulInvariantVectorField Y
  have hVrel : ∀ q : ManifoldTotalSpace G P × G,
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG) A q (Vtilde q) = V (A q) := by
    rintro ⟨q, g⟩
    dsimp only [A, Vtilde]
    have hv_eq : TauCeti.Manifold.prodVectorField V (0 : ∀ h : G, TangentSpace IG h) (q, g) =
        ((V q, 0) : (EB × EG) × EG) :=
      Prod.ext (TauCeti.Manifold.prodVectorField_fst V _ (q, g))
        (TauCeti.Manifold.prodVectorField_snd V _ (q, g))
    rw [hv_eq]
    refine (mfderiv_prod_eq_add_apply (v := ((V q, 0) : (EB × EG) × EG))
      ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG)
        (q, g)).mdifferentiableAt (by simp))).trans ?_
    have h0 : mfderiv IG (IB.prod IG) (fun h : G ↦ op h • q) g (0 : EG) = 0 := map_zero _
    dsimp only; rw [h0, add_zero, hinv g q]
  have hYrel : ∀ q : ManifoldTotalSpace G P × G,
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG) A q (Ytilde q) =
        rightFundamentalVectorField (IB.prod IG) Y (A q) := by
    rintro ⟨q, g⟩
    dsimp only [A, Ytilde]
    have hy_eq : TauCeti.Manifold.prodVectorField
          (0 : ∀ z : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) z)
          (mulInvariantVectorField (I := IG) Y) (q, g) =
        ((0, mulInvariantVectorField (I := IG) Y g) : (EB × EG) × EG) :=
      Prod.ext (TauCeti.Manifold.prodVectorField_fst _ _ (q, g))
        (TauCeti.Manifold.prodVectorField_snd _ _ (q, g))
    rw [hy_eq]
    refine (mfderiv_prod_eq_add_apply
      (v := ((0, mulInvariantVectorField (I := IG) Y g) : (EB × EG) × EG))
      ((TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG)
        (q, g)).mdifferentiableAt (by simp))).trans ?_
    have h0 : mfderiv (IB.prod IG) (IB.prod IG) (fun z : ManifoldTotalSpace G P ↦ op g • z) q
        (0 : EB × EG) = 0 := map_zero _
    dsimp only; rw [h0, zero_add]
    exact TauCeti.mfderiv_op_smul_mulInvariantVectorField
      (TauCeti.PrincipalBundle.mdifferentiableAt_orbit (n := 1) one_ne_zero q g) Y
  have hAp : op ((p, (1 : G)).2) • (p, (1 : G)).1 = p := by simp
  have hrel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG) (p, (1 : G)))
    (by simp) (TauCeti.Manifold.mdifferentiableAt_prodVectorField hV h0G)
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField h0P hY) (hAp.symm ▸ hV)
    (((TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField (n := ∞) (m := 1)
      (by simp) Y) (op (p, (1 : G)).2 • (p, (1 : G)).1)).mdifferentiableAt one_ne_zero)
    (Filter.Eventually.of_forall hVrel) (Filter.Eventually.of_forall hYrel)
  change mfderiv ((IB.prod IG).prod IG) (IB.prod IG) A (p, 1)
      (VectorField.mlieBracket ((IB.prod IG).prod IG)
        (TauCeti.Manifold.prodVectorField V 0)
        (TauCeti.Manifold.prodVectorField 0 (mulInvariantVectorField (I := IG) Y)) (p, 1)) = _
    at hrel
  rw [TauCeti.Manifold.mlieBracket_prodVectorField_horizontal_vertical hV hY, map_zero,
    hAp] at hrel
  exact hrel.symm

/-- Horizontal lifts of smooth base vector fields commute with all fundamental vector fields
(`main.tex` L437): `[v^H, σ(Y)] = 0`. -/
theorem mlieBracket_horizontalLift_fundamental [CompleteSpace EB] [CompleteSpace EG]
    {v : ∀ b : B, TangentSpace IB b}
    (hv : ContMDiff IB IB.tangent ∞
      (fun b ↦ (TotalSpace.mk' EB b (v b) : TangentBundle IB B)))
    (Y : GroupLieAlgebra IG G) :
    VectorField.mlieBracket (IB.prod IG) (conn.horizontalLiftField v)
        (rightFundamentalVectorField (IB.prod IG) Y) = 0 :=
  funext fun p ↦ mlieBracket_of_rightInvariant_rightFundamentalVectorField
    ((conn.contMDiff_horizontalLiftField hv p).mdifferentiableAt (by simp))
    (fun g q ↦ by
      have hvq : (v (principalProj G P (op g • q)) : EB) = (v (principalProj G P q) : EB) := by
        rw [principalProj_op_smul]
      rw [horizontalLiftField_apply, horizontalLiftField_apply, conn.mfderiv_op_smul_horizontalLift]
      exact congrArg (conn.horizontalLift (op g • q)) hvq.symm) Y

/-- The **curvature 2-form** `Ω := pr_H^* dω` (`main.tex` L292–295) as a `RoughForm`. -/
def curvature : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2 :=
  fun p ↦ (mextDeriv conn.form.1 p).compContinuousLinearMap (conn.horizontalProj p)

@[simp] theorem curvature_apply (p : ManifoldTotalSpace G P)
    (v : Fin 2 → TangentSpace (IB.prod IG) p) :
    conn.curvature p v = mextDeriv conn.form.1 p (fun i ↦ conn.horizontalProj p (v i)) := (rfl)

theorem curvature_apply_pair (p : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) p) :
    conn.curvature p ![v, w] =
      mextDeriv conn.form.1 p ![conn.horizontalProj p v, conn.horizontalProj p w] := by
  rw [curvature_apply]; congr 1; funext i; fin_cases i <;> rfl

/-- Evaluation of the curvature 2-form on a pair of tangent vectors `v, w ∈ T_p P`. -/
def curvatureEval (p : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) p) :
    GroupLieAlgebra IG G := conn.curvature p ![v, w]

@[simp] theorem curvatureEval_apply (p : ManifoldTotalSpace G P)
    (v w : TangentSpace (IB.prod IG) p) : conn.curvatureEval p v w = conn.curvature p ![v, w] :=
  (rfl)

/-- Evaluation of the exterior derivative `dω` on a pair of tangent vectors as a `𝔤`-element. -/
def extDerivEval (p : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) p) :
    GroupLieAlgebra IG G := mextDeriv conn.form.1 p ![v, w]

@[simp] theorem extDerivEval_apply (p : ManifoldTotalSpace G P)
    (v w : TangentSpace (IB.prod IG) p) :
    conn.extDerivEval p v w = mextDeriv conn.form.1 p ![v, w] := (rfl)

/-- Evaluation of curvature on horizontal lifts `v^H_p, w^H_p` (`main.tex` L309). -/
def curvatureHor (p : ManifoldTotalSpace G P) (v w : TangentSpace IB (principalProj G P p)) :
    GroupLieAlgebra IG G := conn.curvature p ![conn.horizontalLift p v, conn.horizontalLift p w]

@[simp] theorem curvatureHor_apply (p : ManifoldTotalSpace G P)
    (v w : TangentSpace IB (principalProj G P p)) :
    conn.curvatureHor p v w =
      conn.curvature p ![conn.horizontalLift p v, conn.horizontalLift p w] := (rfl)

/-- The curvature 2-form `Ω` is smooth. -/
theorem isSmoothForm_curvature : IsSmoothForm (IB.prod IG) ∞ conn.curvature := by
  rw [isSmoothForm_def]
  intro p₀
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hd_coord := ((contMDiffAt_continuousAlternatingMap_bundle _).mp
    ((isSmoothForm_mextDeriv (n := ∞) conn.form.isSmoothForm (by simp)).contMDiff p₀)).2
  have hpr_coord := ((contMDiffAt_hom_bundle _).mp (conn.contMDiff_horizontalProjSection p₀)).2
  have hcomp := (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := EB × EG) (F := EB × EG) (G := EG) (ι := Fin 2) ∞
    (fun h ↦ by cases h)).contMDiff _).comp p₀ hpr_coord).clm_apply hd_coord
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p₀)] with p hp
  ext v
  simp only [ContinuousAlternatingMap.inCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Bundle.Trivial.eq_trivialization (ManifoldTotalSpace G P) EG (trivializationAt _ _ p₀),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    Function.comp_apply, ContinuousLinearMap.id_apply, curvature_apply]
  congr 1; funext i
  exact ((trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) p₀).symmL_continuousLinearMapAt
    hp _).symm

/-- The curvature 2-form `Ω` packaged as a `SmoothForm` of degree 2. -/
def curvatureForm : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2 :=
  ⟨conn.curvature, conn.isSmoothForm_curvature.mem_smoothBundleForms⟩

@[simp] theorem curvatureForm_coe : conn.curvatureForm.1 = conn.curvature := (rfl)

/-- Alternative curvature formula (`\eqref{alternative_omega}`, `main.tex` L300):
`Ω(V, W) = -ω([pr_H V, pr_H W])`. -/
theorem curvature_eq_neg_form_mlieBracket_horizontalProj
    {V W : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q} {p : ManifoldTotalSpace G P}
    (hV : ContMDiffAt (IB.prod IG) (IB.prod IG).tangent 1
      (fun q ↦ (TotalSpace.mk' (EB × EG) q (V q) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p)
    (hW : ContMDiffAt (IB.prod IG) (IB.prod IG).tangent 1
      (fun q ↦ (TotalSpace.mk' (EB × EG) q (W q) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p) :
    conn.curvature p ![V p, W p] =
      (-conn.evalLinear p (VectorField.mlieBracket (IB.prod IG)
        (fun q ↦ conn.horizontalProj q (V q)) (fun q ↦ conn.horizontalProj q (W q)) p) : EG) := by
  have h := TauCeti.mextDeriv_apply_one (conn.form.mdifferentiableAt p)
    ((conn.contMDiffAt_horizontalProj_apply hV).mdifferentiableAt one_ne_zero)
    ((conn.contMDiffAt_horizontalProj_apply hW).mdifferentiableAt one_ne_zero)
  have h0 (U : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q) :
      (fun q ↦ (conn.form.1 q ![conn.horizontalProj q (U q)] : EG)) = fun _ ↦ (0 : EG) :=
    funext fun q ↦ by rw [← conn.evalLinear_apply]; exact conn.horizontalProj_mem_horizontal q (U q)
  rw [h0 W, h0 V, mvfderiv_const] at h
  simp only [zero_apply, sub_self, zero_sub] at h
  rw [conn.curvature_apply_pair, h, conn.evalLinear_apply]; rfl

/-- **Cartan structure equation** (`\eqref{structure_equation}`, `main.tex` L304):
`Ω(v, w) = dω(v, w) + [ω(v), ω(w)]`. -/
theorem curvature_eq_mextDeriv_add_bracket [CompleteSpace EB] [CompleteSpace EG]
    (p : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) p) :
    conn.curvatureEval p v w =
      conn.extDerivEval p v w + ⁅conn.evalLinear p v, conn.evalLinear p w⁆ := by
  have : IsManifold IB (minSmoothness ℝ 2) B := IsManifold.of_le (n := ∞) (by simp)
  have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle (minSmoothness ℝ 2) G P IB IG :=
    ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  have hfund (Z : GroupLieAlgebra IG G) : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun q ↦ (TotalSpace.mk' (EB × EG) q (rightFundamentalVectorField (IB.prod IG) Z q) :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) p :=
    ((TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField (n := ∞) (m := 1)
      (by simp) Z) p).mdifferentiableAt one_ne_zero
  have hmvf_const (f : ManifoldTotalSpace G P → EG) (c : EG) (hf : ∀ q, f q = c) :
      mvfderiv (IB.prod IG) f p = 0 := by rw [funext hf]; exact mvfderiv_const c
  have hVV (X Y : GroupLieAlgebra IG G) :
      conn.extDerivEval p (rightFundamentalVectorField (IB.prod IG) X p)
        (rightFundamentalVectorField (IB.prod IG) Y p) = -⁅X, Y⁆ := by
    have h := TauCeti.mextDeriv_apply_one (conn.form.mdifferentiableAt p) (hfund X) (hfund Y)
    rw [hmvf_const _ Y (fun q ↦ conn.apply_fundamental q Y),
      hmvf_const _ X (fun q ↦ conn.apply_fundamental q X),
      TauCeti.PrincipalBundle.mlieBracket_rightFundamentalVectorField X Y,
      conn.apply_fundamental] at h
    rw [extDerivEval_apply, h, zero_apply, zero_apply, sub_self]
    exact zero_sub (⁅X, Y⁆ : GroupLieAlgebra IG G)
  have hHV (u : TangentSpace (IB.prod IG) p) (hu : conn.evalLinear p u = 0)
      (Y : GroupLieAlgebra IG G) :
      conn.extDerivEval p u (rightFundamentalVectorField (IB.prod IG) Y p) = 0 := by
    set b₀ := principalProj G P p
    set uB := mfderiv (IB.prod IG) IB (principalProj G P) p u
    have hu_eq : u = conn.horizontalLift p uB := by
      rw [conn.horizontalLift_mfderiv_principalProj, conn.horizontalProj_of_mem_horizontal hu]
    let uField : ∀ b : B, TangentSpace IB b :=
      fun b ↦ (trivializationAt EB (TangentSpace IB) b₀).symm b uB
    have hu_sm : ContMDiffAt IB IB.tangent ∞
        (fun b ↦ (TotalSpace.mk' EB b (uField b) : TangentBundle IB B)) b₀ := by
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, (contMDiffAt_const (I := IB) (I' := 𝓘(ℝ, EB)) (M' := EB)
        (c := tangentSpaceCastModel IB b₀ uB)).congr_of_eventuallyEq ?_⟩
      filter_upwards [(trivializationAt EB (TangentSpace IB) b₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' b₀)] with b hb
      exact congrArg Prod.snd ((trivializationAt EB (TangentSpace IB) b₀).apply_mk_symm hb uB)
    let V := conn.horizontalLiftField uField
    have hVp : V p = u := by
      dsimp only [V]; rw [horizontalLiftField_apply, hu_eq]
      exact congrArg (conn.horizontalLift p)
        (TangentBundle.trivializationAt_symm_apply_self (I := IB) b₀ uB)
    have hVdiff := (conn.contMDiffAt_horizontalLiftField hu_sm).mdifferentiableAt (by simp)
    have hbr := mlieBracket_of_rightInvariant_rightFundamentalVectorField hVdiff
      (fun g q ↦ by
        have hvq : (uField (principalProj G P (op g • q)) : EB) =
            (uField (principalProj G P q) : EB) := by rw [principalProj_op_smul]
        rw [horizontalLiftField_apply, horizontalLiftField_apply,
          conn.mfderiv_op_smul_horizontalLift]
        exact congrArg (conn.horizontalLift (op g • q)) hvq.symm) Y
    rw [extDerivEval_apply, ← hVp]
    have h := TauCeti.mextDeriv_apply_one (conn.form.mdifferentiableAt p) hVdiff (hfund Y)
    rw [hmvf_const _ Y (fun q ↦ conn.apply_fundamental q Y),
      hmvf_const _ (0 : EG) (fun q ↦ by
        rw [← conn.evalLinear_apply]; exact conn.evalLinear_horizontalLift q _), hbr,
      ← conn.evalLinear_apply, map_zero] at h
    rw [h, zero_apply, zero_apply, sub_self]
    exact sub_zero (0 : EG)
  have hVH : conn.extDerivEval p (rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p v) p)
      (conn.horizontalProj p w) = 0 := by
    have hswap : conn.extDerivEval p
        (rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p v) p)
        (conn.horizontalProj p w) =
        -conn.extDerivEval p (conn.horizontalProj p w)
          (rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p v) p) :=
      TauCeti.mextDeriv_apply_swap conn.form.1 p _ _
    rw [hswap, hHV _ (conn.horizontalProj_mem_horizontal p w), neg_zero]
  have haddL (a b c : TangentSpace (IB.prod IG) p) :
      conn.extDerivEval p (a + b) c = conn.extDerivEval p a c + conn.extDerivEval p b c := by
    have h : ![a + b, c] = Function.update ![a, c] 0 (a + b) := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![a, c] 0 a = ![a, c] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![a, c] 0 b = ![b, c] := by ext i; fin_cases i <;> rfl
    change mextDeriv conn.form.1 p ![a + b, c] =
      mextDeriv conn.form.1 p ![a, c] + mextDeriv conn.form.1 p ![b, c]
    rw [h, (mextDeriv conn.form.1 p).map_update_add, h1, h2]
  have haddR (a b c : TangentSpace (IB.prod IG) p) :
      conn.extDerivEval p a (b + c) = conn.extDerivEval p a b + conn.extDerivEval p a c := by
    have h : ![a, b + c] = Function.update ![a, b] 1 (b + c) := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![a, b] 1 b = ![a, b] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![a, b] 1 c = ![a, c] := by ext i; fin_cases i <;> rfl
    change mextDeriv conn.form.1 p ![a, b + c] =
      mextDeriv conn.form.1 p ![a, b] + mextDeriv conn.form.1 p ![a, c]
    rw [h, (mextDeriv conn.form.1 p).map_update_add, h1, h2]
  have hcalc : conn.extDerivEval p v w =
      conn.extDerivEval p (conn.horizontalProj p v) (conn.horizontalProj p w) -
        ⁅conn.evalLinear p v, conn.evalLinear p w⁆ := by
    have hv : v = conn.horizontalProj p v +
        rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p v) p := by
      simp [horizontalProj_apply]
    have hw : w = conn.horizontalProj p w +
        rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p w) p := by
      simp [horizontalProj_apply]
    conv_lhs => rw [hv, hw]
    rw [haddL, haddR, haddR, hHV _ (conn.horizontalProj_mem_horizontal p v), hVH, hVV]; abel
  rw [curvatureEval_apply, conn.curvature_apply_pair, hcalc, sub_add_cancel]; rfl

/-- Repaired curvature-bracket formula (`\eqref{eq:curv_abuse}`, `main.tex` L312):
`[v^H, w^H]_p - [v, w]^H_p = -σ(Ω_p(v^H_p, w^H_p))_p`. -/
theorem mlieBracket_horizontalLiftField_sub [CompleteSpace EB] [CompleteSpace EG]
    {v w : ∀ b : B, TangentSpace IB b}
    (hv : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (v b) : TangentBundle IB B)))
    (hw : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (w b) : TangentBundle IB B)))
    (p : ManifoldTotalSpace G P) :
    VectorField.mlieBracket (IB.prod IG)
        (conn.horizontalLiftField v) (conn.horizontalLiftField w) p -
      conn.horizontalLift p (VectorField.mlieBracket IB v w (principalProj G P p)) =
      -rightFundamentalVectorField (IB.prod IG)
        (conn.curvatureHor p (v (principalProj G P p)) (w (principalProj G P p))) p := by
  have : IsManifold IB (minSmoothness ℝ 2) B := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IG (minSmoothness ℝ 2) G := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle (minSmoothness ℝ 2) G P IB IG :=
    ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  set Z := VectorField.mlieBracket (IB.prod IG)
    (conn.horizontalLiftField v) (conn.horizontalLiftField w) p
  have hprojZ : mfderiv (IB.prod IG) IB (principalProj G P) p Z =
      VectorField.mlieBracket IB v w (principalProj G P p) :=
    TauCeti.mfderiv_mlieBracket_of_eventually_related (contMDiff_principalProj IB IG G P ∞ p)
      (by simp) ((conn.contMDiff_horizontalLiftField hv p).mdifferentiableAt (by simp))
      ((conn.contMDiff_horizontalLiftField hw p).mdifferentiableAt (by simp))
      ((hv (principalProj G P p)).mdifferentiableAt (by simp))
      ((hw (principalProj G P p)).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun q ↦ conn.mfderiv_principalProj_horizontalLift q _)
      (Filter.Eventually.of_forall fun q ↦ conn.mfderiv_principalProj_horizontalLift q _)
  have hcurv : conn.curvatureHor p (v (principalProj G P p)) (w (principalProj G P p)) =
      -conn.evalLinear p Z := by
    have h := conn.curvature_eq_neg_form_mlieBracket_horizontalProj
      ((conn.contMDiff_horizontalLiftField hv p).of_le (by simp))
      ((conn.contMDiff_horizontalLiftField hw p).of_le (by simp))
    have hEq (u : ∀ b : B, TangentSpace IB b) :
        (fun q ↦ conn.horizontalProj q (conn.horizontalLiftField u q)) =
          conn.horizontalLiftField u := funext fun q ↦ conn.horizontalProj_horizontalLift q _
    rw [hEq v, hEq w] at h; exact h
  have hsplit := conn.eq_horizontalLift_add_fundamental p Z
  rw [hprojZ] at hsplit
  rw [sub_eq_of_eq_add' hsplit, hcurv, rightFundamentalVectorField_neg, Pi.neg_apply, neg_neg]

/-- Right-equivariance of the curvature 2-form: `R_g^* Ω = Ad_{g⁻¹} ∘ Ω`. -/
theorem curvature_op_smul (g : G) (p : ManifoldTotalSpace G P)
    (v w : TangentSpace (IB.prod IG) p) :
    conn.curvature (op g • p)
        ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p v,
          mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p w] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (conn.curvature p ![v, w]) := by
  let AdInv : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹
  have heq : TauCeti.mpullback (IB.prod IG) (IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op g • y) conn.form.1 =
      RoughForm.mapCoeff AdInv conn.form.1 := by
    ext q u
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    rw [hu, TauCeti.mpullback_apply, RoughForm.mapCoeff_apply]
    have hvec : (fun i : Fin 1 ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) q
        (![u 0] i)) = ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) q (u 0)] := by
      ext i; fin_cases i; rfl
    rw [hvec]; exact conn.equivariant g q (u 0)
  have hd_eq : TauCeti.mpullback (IB.prod IG) (IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op g • y) (mextDeriv conn.form.1) =
      RoughForm.mapCoeff AdInv (mextDeriv conn.form.1) := by
    rw [TauCeti.mpullback_mextDeriv (contMDiff_const_smul (op g))
      ((isSmoothBundleForm_def 1 conn.form.1).mpr (conn.form.contMDiff.of_le (by simp))),
      heq, TauCeti.mextDeriv_mapCoeff AdInv (conn.form.isSmoothForm.of_le (by simp))]
  have hpt := congrArg (fun φ : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2 ↦
    φ p ![conn.horizontalProj p v, conn.horizontalProj p w]) hd_eq
  rw [TauCeti.mpullback_apply_pair, RoughForm.mapCoeff_apply, conn.horizontalProj_op_smul,
    conn.horizontalProj_op_smul] at hpt
  rw [conn.curvature_apply_pair, conn.curvature_apply_pair]; exact hpt

/-- Right-equivariance of curvature evaluated on horizontal lifts. -/
theorem curvatureHor_op_smul (g : G) (p : ManifoldTotalSpace G P)
    (v w : TangentSpace IB (principalProj G P p)) :
    conn.curvatureHor (op g • p) v w =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (conn.curvatureHor p v w) := by
  have h := conn.curvature_op_smul g p (conn.horizontalLift p v) (conn.horizontalLift p w)
  rw [conn.mfderiv_op_smul_horizontalLift, conn.mfderiv_op_smul_horizontalLift] at h; exact h

end PrincipalConnection

end Papers.arxiv_2401_01700
