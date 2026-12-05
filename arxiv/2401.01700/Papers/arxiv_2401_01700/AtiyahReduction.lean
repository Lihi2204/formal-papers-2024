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

public import Mathlib.GroupTheory.GroupAction.Defs
public import Papers.arxiv_2401_01700.PrincipalTulczyjewTriple

/-!
# Atiyah Algebroid with Connection and Reduced Tulczyjew Triple

Formalizes Section 5 (`main.tex` lines 879–1194) of Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on
the Atiyah algebroid with connection* (`arXiv:2401.01700v1`), under standard Lean axioms:

* **§5 Introduction (`main.tex` L888–893)**: Right `G`-actions on `TrivTangent` (`TP`) and
  `TrivCotangent` (`T^*P`), quotient projections `quo` and `quoD`, orbit equivalences
  `TrivTangent / G ≃ TB ⊕_B ad P` (`i_{A(P)}`) and `TrivCotangent / G ≃ T^*B ⊕_B ad^* P`
  (`i_{A^*(P)}`), anchor `ρ̃_{A(P)} = pr_1`, and flatness criterion (`i_{A(P)}` preserves the
  horizontal Lie bracket as a direct-sum Lie algebroid iff `Ω = 0`).
* **§5.1 (`main.tex` L895–980)**: Semidirect product group `TangentLieGroup` (`G ⋉ 𝔤`, Remark 5.1),
  right `(G × 𝔤)`-action on `TrivDoubleTangent` (`\eqref{eq:TAP_equiv}`), invariant projection
  `trivTDeltaAP`, orbit bijection `muTAP` / inverse `jTAP` (`\eqref{eq:triv_TAP}`), and inherited
  double vector bundle projections (Remark 5.2).
* **§5.2 (`main.tex` L982–999)**: Reduced canonical flip relation `trivKappaAPRel` (`κ̃_{A(P)}`),
  explicit curvature-plus-bracket characterization, and fiberwise linearity once secondary-left and
  primary-right base points are fixed (Remark 5.3).
* **§5.3 (`main.tex` L1002–1030)**: Right `(G × 𝔤)`-action on `TrivTangentCotangent`, invariant
  projection `trivTDeltaAStarP`, and orbit bijection `muTAStarP` / inverse `jTAStarP`.
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

section BaseVars

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG]

/-- Trivialized tangent group `G ⋉ 𝔤` (`main.tex` L915, Remark 5.1) with semidirect multiplication
`(g₁, W₁) * (g₂, W₂) = (g₁ * g₂, Ad_{g₂⁻¹} W₁ + W₂)`. -/
@[ext]
structure TangentLieGroup (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] where
  /-- Group component `g ∈ G`. -/
  grp : G
  /-- Left-trivialized Lie algebra component `W ∈ 𝔤`. -/
  alg : GroupLieAlgebra IG G

/-- Trivialized Atiyah algebroid total space `TB ⊕_B ad P` (`main.tex` L890). -/
@[ext]
structure TrivAtiyah
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Base tangent vector `v ∈ TB`. -/
  tang : TangentBundle IB B
  /-- Adjoint bundle element `𝒳 ∈ (ad P)_{τ_B(v)}`. -/
  adj : AdjointBundle IG G P tang.1

/-- Trivialized dual Atiyah algebroid total space `T^*B ⊕_B ad^* P` (`main.tex` L892). -/
@[ext]
structure TrivDualAtiyah
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Base covector `α ∈ T^*B`. -/
  cot : CotangentBundle IB B
  /-- Coadjoint bundle element `𝒜 ∈ (ad^* P)_{π_B(α)}`. -/
  coad : CoadjointBundle IG G P cot.1

/-- Trivialized tangent of the Atiyah algebroid `T(TB) ×_B ad P ×_B ad P` (`\eqref{eq:triv_TAP}`,
`main.tex` L966). -/
@[ext]
structure TrivTangentAtiyah
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Iterated base tangent vector `V ∈ T(TB)`. -/
  ttang : TangentBundle IB.tangent (TangentBundle IB B)
  /-- Primary `ad P` component `𝒳 = [(p, X)]_{ad P}`. -/
  adj₁ : AdjointBundle IG G P ttang.1.1
  /-- Core / velocity `ad P` component `𝒵 = [(p, [Y, X]_𝔤 + Z)]_{ad P}`. -/
  adj₂ : AdjointBundle IG G P ttang.1.1

/-- Trivialized tangent of the dual Atiyah algebroid `T(T^*B) ×_B ad^* P ×_B ad^* P`
(`main.tex` L1029). -/
@[ext]
structure TrivTangentDualAtiyah
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Tangent-cotangent base element `α̇ ∈ T(T^*B)`. -/
  ttcot : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B)
  /-- Primary `ad^* P` component `𝒜 = [(p, A)]_{ad^* P}`. -/
  coad₁ : CoadjointBundle IG G P ttcot.1.1
  /-- Core / velocity `ad^* P` component `ℬ = [(p, B - ad^*_Y A)]_{ad^* P}`. -/
  coad₂ : CoadjointBundle IG G P ttcot.1.1

/-- Trivialized cotangent of the Atiyah algebroid `T^*(TB) ×_B ad P ×_B ad^* P`
(`main.tex` L1081). -/
@[ext]
structure TrivCotangentAtiyah
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Cotangent-tangent base element `ω ∈ T^*(TB)`. -/
  cotang : CotangentBundle IB.tangent (TangentBundle IB B)
  /-- Primary `ad P` component `𝒳 = [(p, X)]_{ad P}`. -/
  adj : AdjointBundle IG G P cotang.1.1
  /-- Core `ad^* P` component `𝒞 = [(p, C)]_{ad^* P}`. -/
  coad : CoadjointBundle IG G P cotang.1.1

/-- Trivialized cotangent of the dual Atiyah algebroid `T^*(T^*B) ×_B ad^* P ×_B ad P`
(`main.tex` L1140). -/
@[ext]
structure TrivCotangentDualAtiyah
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- Double-cotangent base element `Θ ∈ T^*(T^*B)`. -/
  cotcot : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B)
  /-- Primary `ad^* P` component `𝒜 = [(p, A)]_{ad^* P}`. -/
  coad : CoadjointBundle IG G P cotcot.1.1
  /-- Core `ad P` component `𝒵 = [(p, Z)]_{ad P}`. -/
  adj : AdjointBundle IG G P cotcot.1.1

section SemidirectGroup

variable {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG 1 G]

instance : One (TangentLieGroup IG G) := ⟨⟨1, 0⟩⟩

instance : Mul (TangentLieGroup IG G) :=
  ⟨fun x y ↦ ⟨x.grp * y.grp, Lie.adjointContinuousLinearMap (I := IG) y.grp⁻¹ x.alg + y.alg⟩⟩

instance : Inv (TangentLieGroup IG G) :=
  ⟨fun x ↦ ⟨x.grp⁻¹, -Lie.adjointContinuousLinearMap (I := IG) x.grp x.alg⟩⟩

omit [LieGroup IG 1 G] in
@[simp] theorem TangentLieGroup.one_grp : (1 : TangentLieGroup IG G).grp = 1 := rfl
omit [LieGroup IG 1 G] in
@[simp] theorem TangentLieGroup.one_alg : (1 : TangentLieGroup IG G).alg = 0 := rfl

@[simp] theorem TangentLieGroup.mul_grp (x y : TangentLieGroup IG G) :
    (x * y).grp = x.grp * y.grp := rfl

@[simp] theorem TangentLieGroup.mul_alg (x y : TangentLieGroup IG G) :
    (x * y).alg = Lie.adjointContinuousLinearMap (I := IG) y.grp⁻¹ x.alg + y.alg := rfl

@[simp] theorem TangentLieGroup.inv_grp (x : TangentLieGroup IG G) : x⁻¹.grp = x.grp⁻¹ := rfl

@[simp] theorem TangentLieGroup.inv_alg (x : TangentLieGroup IG G) :
    x⁻¹.alg = -Lie.adjointContinuousLinearMap (I := IG) x.grp x.alg := rfl

private theorem adjoint_inv_cancel (g : G) (X : GroupLieAlgebra IG G) :
    Lie.adjointContinuousLinearMap (I := IG) g
      (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X) = X := by
  have h := DFunLike.congr_fun (Lie.adjointContinuousLinearMap_mul (I := IG) g g⁻¹).symm X
  simpa [mul_inv_cancel, Lie.adjointContinuousLinearMap_one] using h

private theorem adjoint_cancel_inv (g : G) (X : GroupLieAlgebra IG G) :
    Lie.adjointContinuousLinearMap (I := IG) g⁻¹
      (Lie.adjointContinuousLinearMap (I := IG) g X) = X := by
  have h := DFunLike.congr_fun (Lie.adjointContinuousLinearMap_mul (I := IG) g⁻¹ g).symm X
  simpa [inv_mul_cancel, Lie.adjointContinuousLinearMap_one] using h

/-- Remark 5.1 (`main.tex` L914–916): `G × 𝔤` carries a semidirect group structure. -/
instance : Group (TangentLieGroup IG G) where
  mul_assoc a b c := TangentLieGroup.ext (mul_assoc _ _ _) <| by
    simp only [TangentLieGroup.mul_alg, TangentLieGroup.mul_grp, map_add, mul_inv_rev,
      Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply, add_assoc]
  one_mul a := TangentLieGroup.ext (one_mul _) <| by
    simp only [TangentLieGroup.mul_alg, TangentLieGroup.one_alg, map_zero, zero_add]
  mul_one a := TangentLieGroup.ext (mul_one _) <| by
    simp only [TangentLieGroup.mul_alg, TangentLieGroup.one_grp, TangentLieGroup.one_alg, inv_one,
      Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply, add_zero]
  inv_mul_cancel a := TangentLieGroup.ext (inv_mul_cancel _) <| by
    simp only [TangentLieGroup.mul_alg, TangentLieGroup.inv_alg, TangentLieGroup.one_alg, map_neg,
      adjoint_cancel_inv, neg_add_cancel]

end SemidirectGroup

section Common

variable
  {IB : ModelWithCorners ℝ EB HB}
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Associated bundle fiber helpers over `ManifoldTotalSpace G P` -/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
private lemma cast_assoc_mk {F : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    {b : B} (q : P b) (z : TotalSpace G P) (hz : z = ⟨b, q⟩) (h : b = z.proj) (v : F) :
    (h.symm ▸ AssociatedBundle.mk G z.2 v : AssociatedBundle G P F b) =
      AssociatedBundle.mk G q v := by
  cases hz; cases h; rfl

/-- Associated `ad P` class `[(p, X)]_{ad P}` transported along `hb : b = π(p)`. -/
def mkAdjointAt {b : B} (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p)
    (X : GroupLieAlgebra IG G) : AdjointBundle IG G P b :=
  (hb.trans (principalProj_apply p)).symm ▸
    AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm p).2
      (AdjointFiber.mk (IG := IG) (G := G) X)

/-- Associated `ad^* P` class `[(p, A)]_{ad^* P}` transported along `hb : b = π(p)`. -/
def mkCoadjointAt {b : B} (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p)
    (A : StrongDual ℝ (GroupLieAlgebra IG G)) : CoadjointBundle IG G P b :=
  (hb.trans (principalProj_apply p)).symm ▸
    AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm p).2
      (CoadjointFiber.mk (IG := IG) (G := G) A)

@[simp]
theorem mkAdjointAt_homeomorph {b : B} (q : P b)
    (h : b = principalProj G P (ManifoldTotalSpace.homeomorph G P ⟨b, q⟩))
    (X : GroupLieAlgebra IG G) :
    mkAdjointAt (ManifoldTotalSpace.homeomorph G P ⟨b, q⟩) h X =
      AssociatedBundle.mk G q (AdjointFiber.mk (IG := IG) (G := G) X) :=
  cast_assoc_mk q _ ((ManifoldTotalSpace.homeomorph G P).symm_apply_apply ⟨b, q⟩)
    (h.trans (principalProj_apply _)) _

@[simp]
theorem mkCoadjointAt_homeomorph {b : B} (q : P b)
    (h : b = principalProj G P (ManifoldTotalSpace.homeomorph G P ⟨b, q⟩))
    (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    mkCoadjointAt (ManifoldTotalSpace.homeomorph G P ⟨b, q⟩) h A =
      AssociatedBundle.mk G q (CoadjointFiber.mk (IG := IG) (G := G) A) :=
  cast_assoc_mk q _ ((ManifoldTotalSpace.homeomorph G P).symm_apply_apply ⟨b, q⟩)
    (h.trans (principalProj_apply _)) _

theorem mkAdjointAt_op_smul {b : B} (g : G) (p : ManifoldTotalSpace G P)
    (hb : b = principalProj G P p) (X : GroupLieAlgebra IG G) :
    mkAdjointAt (op g • p) (hb.trans (principalProj_op_smul g p).symm)
        (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X) =
      mkAdjointAt p hb X := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  simp only [ManifoldTotalSpace.smul_homeomorph, mkAdjointAt_homeomorph, mk_smul_adjoint]

@[simp]
theorem mkCoadjointAt_op_smul {b : B} (g : G) (p : ManifoldTotalSpace G P)
    (hb : b = principalProj G P p) (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    mkCoadjointAt (op g • p) (hb.trans (principalProj_op_smul g p).symm) (AdDual (IG := IG) g A) =
      mkCoadjointAt p hb A := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  simp only [ManifoldTotalSpace.smul_homeomorph, mkCoadjointAt_homeomorph, mk_smul_AdDual]

theorem mkAdjointAt_add {b : B} (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p)
    (X Y : GroupLieAlgebra IG G) :
    mkAdjointAt p hb (X + Y) = mkAdjointAt p hb X + mkAdjointAt p hb Y := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  simp only [mkAdjointAt_homeomorph]
  exact AssociatedBundle.mk_add q
    (AdjointFiber.mk (IG := IG) (G := G) X) (AdjointFiber.mk (IG := IG) (G := G) Y)

theorem mkCoadjointAt_add {b : B} (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p)
    (A B' : StrongDual ℝ (GroupLieAlgebra IG G)) :
    mkCoadjointAt p hb (A + B') = mkCoadjointAt p hb A + mkCoadjointAt p hb B' := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  simp only [mkCoadjointAt_homeomorph]
  exact AssociatedBundle.mk_add q
    (CoadjointFiber.mk (IG := IG) (G := G) A) (CoadjointFiber.mk (IG := IG) (G := G) B')

theorem mkCoadjointAt_neg {b : B} (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p)
    (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    mkCoadjointAt p hb (-A) = -mkCoadjointAt p hb A := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  simp only [mkCoadjointAt_homeomorph]
  have hneg : CoadjointFiber.mk (IG := IG) (G := G) (-A) =
      (-1 : ℝ) • CoadjointFiber.mk (IG := IG) (G := G) A :=
    CoadjointFiber.ext (by simp)
  rw [hneg, AssociatedBundle.mk_smul_scalar, neg_one_smul]

theorem mkAdjointAt_bracket [CompleteSpace EG] {b : B} (p : ManifoldTotalSpace G P)
    (hb : b = principalProj G P p) (X Y : GroupLieAlgebra IG G) :
    adjointBundleBracket (IG := IG) (G := G) (P := P)
        (mkAdjointAt p hb X) (mkAdjointAt p hb Y) =
      mkAdjointAt p hb ⁅X, Y⁆ := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  simp only [mkAdjointAt_homeomorph, adjointBundleBracket_mk]; rfl

theorem mkAdjointAt_bijective {b : B} (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p) :
    Function.Bijective (mkAdjointAt (IG := IG) p hb) := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  have hbij := AssociatedBundle.mk_bijective (G := G) (P := P) (F := AdjointFiber IG G) q
  refine ⟨fun X Y h ↦ ?_, fun u ↦ ?_⟩
  · simp only [mkAdjointAt_homeomorph] at h
    exact congrArg AdjointFiber.val (hbij.1 h)
  · obtain ⟨⟨X⟩, rfl⟩ := hbij.2 u
    exact ⟨X, mkAdjointAt_homeomorph q hb X⟩

theorem mkCoadjointAt_bijective {b : B} (p : ManifoldTotalSpace G P)
    (hb : b = principalProj G P p) :
    Function.Bijective (mkCoadjointAt (IG := IG) p hb) := by
  obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
  obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
  have hbij := AssociatedBundle.mk_bijective (G := G) (P := P) (F := CoadjointFiber IG G) q
  refine ⟨fun A B' h ↦ ?_, fun α ↦ ?_⟩
  · simp only [mkCoadjointAt_homeomorph] at h
    exact congrArg CoadjointFiber.val (hbij.1 h)
  · obtain ⟨⟨A⟩, rfl⟩ := hbij.2 α
    exact ⟨A, mkCoadjointAt_homeomorph q hb A⟩

/-- Canonical reference point in `ManifoldTotalSpace G P` over `b : B`. -/
def baseRefPoint (b : B) : ManifoldTotalSpace G P :=
  ManifoldTotalSpace.homeomorph G P ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
theorem baseRefPoint_proj (b : B) :
    b = principalProj G P (baseRefPoint (G := G) (P := P) b) :=
  (principalProj_homeomorph (G := G) (P := P)
    ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩).symm

theorem exists_op_smul_eq_of_proj_eq {p₁ p₂ : ManifoldTotalSpace G P}
    (h : principalProj G P p₁ = principalProj G P p₂) :
    ∃ g : G, op g • p₁ = p₂ := by
  obtain ⟨⟨b₁, q₁⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p₁
  obtain ⟨⟨b₂, q₂⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p₂
  simp only [principalProj_homeomorph] at h; subst b₂
  refine ⟨TauCeti.PrincipalBundle.division G q₁ q₂, ?_⟩
  rw [ManifoldTotalSpace.smul_homeomorph, TauCeti.PrincipalBundle.smul_division]

omit [IsManifold IB ∞ B] in
private lemma cast_vec_eq_model (IB : ModelWithCorners ℝ EB HB) {b₁ b₂ : B} (e : b₁ = b₂)
    (w : TangentSpace IB b₁) :
    tangentSpaceCastModel IB b₂ (e ▸ w) = tangentSpaceCastModel IB b₁ w := by
  cases e; rfl

omit [IsManifold IB ∞ B] in
private lemma cast_covec_apply (IB : ModelWithCorners ℝ EB HB) {b₁ b₂ : B} (e : b₁ = b₂)
    (α : TangentSpace IB b₁ →L[ℝ] ℝ) (w : EB) :
    (e ▸ α : TangentSpace IB b₂ →L[ℝ] ℝ) ((tangentSpaceCastModel IB b₂).symm w) =
      α ((tangentSpaceCastModel IB b₁).symm w) := by
  cases e; rfl

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
private lemma adj_eq_of_heq {b₁ b₂ : B} (hb : b₁ = b₂)
    {u : AdjointBundle IG G P b₁} {v : AdjointBundle IG G P b₂} (h : HEq u v) :
    (u : AdjointFiber IG G) = (v : AdjointFiber IG G) := by
  cases hb; exact eq_of_heq h

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
private lemma coad_eq_of_heq {b₁ b₂ : B} (hb : b₁ = b₂)
    {u : CoadjointBundle IG G P b₁} {v : CoadjointBundle IG G P b₂} (h : HEq u v) :
    (u : CoadjointFiber IG G) = (v : CoadjointFiber IG G) := by
  cases hb; exact eq_of_heq h

/-! ### Section 5 Intro: Trivialized Atiyah algebroid `A(P)` and dual `A^*(P)` -/

/-- Right `G`-action on `TrivTangent` (`TP`): `(p, v, X) · g = (p g, v, Ad_{g⁻¹} X)`
(`main.tex` L888–890). -/
instance : MulAction Gᵐᵒᵖ (TrivTangent IB IG G P) where
  smul g V :=
    { point := g • V.point
      vec := (principalProj_op_smul (unop g) V.point).symm ▸ V.vec
      alg := Lie.adjointContinuousLinearMap (I := IG) (unop g)⁻¹ V.alg }
  one_smul V := by
    rcases V with ⟨p, v, X⟩
    refine TrivTangent.ext (one_smul _ p)
      (cast_vec_eq_model IB (principalProj_op_smul 1 p).symm v) ?_
    dsimp only [HSMul.hSMul, SMul.smul]
    simp only [unop_one, inv_one, Lie.adjointContinuousLinearMap_one,
      ContinuousLinearMap.id_apply]
  mul_smul g h V := by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective h
    rcases V with ⟨p, v, X⟩
    have hm : op (h * g) • p = op g • (op h • p) := mul_smul (op g) (op h) p
    refine TrivTangent.ext hm ?_ ?_
    · dsimp only [HSMul.hSMul, SMul.smul]
      exact (cast_vec_eq_model IB (principalProj_op_smul (h * g) p).symm v).trans
        ((cast_vec_eq_model IB (principalProj_op_smul h p).symm v).symm.trans
          (cast_vec_eq_model IB (principalProj_op_smul g (op h • p)).symm _).symm)
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, mul_inv_rev, Lie.adjointContinuousLinearMap_mul,
        ContinuousLinearMap.comp_apply]

/-- Agreement of the right `G`-action on `TrivTangent` with the intrinsic tangent action
`tangentMap R_g` on `TP` (`\eqref{xy:TG_action}`, `main.tex` L902–905). -/
theorem PrincipalConnection.trivTP_tangentMap_op_smul
    (conn : PrincipalConnection IB IG G P) (g : G)
    (V : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) :
    conn.trivTP (tangentMap (IB.prod IG) (IB.prod IG) (fun q ↦ op g • q) V) =
      op g • conn.trivTP V := by
  rcases V with ⟨p, w⟩
  refine TrivTangent.ext rfl ?_ (conn.evalLinear_op_smul g p w)
  dsimp only [HSMul.hSMul, SMul.smul]
  exact (mfderiv_principalProj_comp_op_smul g p w).trans
    (cast_vec_eq_model IB (principalProj_op_smul g p).symm _).symm

/-- Right `G`-action on `TrivCotangent` (`T^*P`): `(p, φ, A) · g = (p g, φ, Ad^*_g A)`
(`main.tex` L892). -/
instance : MulAction Gᵐᵒᵖ (TrivCotangent IB IG G P) where
  smul g 𝔄 :=
    { point := g • 𝔄.point
      covec := (principalProj_op_smul (unop g) 𝔄.point).symm ▸ 𝔄.covec
      coad := AdDual (IG := IG) (unop g) 𝔄.coad }
  one_smul 𝔄 := by
    rcases 𝔄 with ⟨p, φ, A⟩
    refine TrivCotangent.ext (one_smul _ p) ?_ (AdDual_one A)
    exact ContinuousLinearMap.ext fun w : EB ↦
      cast_covec_apply IB (principalProj_op_smul 1 p).symm φ w
  mul_smul g h 𝔄 := by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective h
    rcases 𝔄 with ⟨p, φ, A⟩
    have hm : op (h * g) • p = op g • (op h • p) := mul_smul (op g) (op h) p
    refine TrivCotangent.ext hm ?_ (AdDual_mul h g A)
    exact ContinuousLinearMap.ext fun w : EB ↦
      (cast_covec_apply IB (principalProj_op_smul (h * g) p).symm φ w).trans
        ((cast_covec_apply IB (principalProj_op_smul h p).symm φ w).symm.trans
          (cast_covec_apply IB (principalProj_op_smul g (op h • p)).symm _ w).symm)

/-- Trivialized projection `quo : P ×_B TB × 𝔤 → TB ⊕_B ad P` (`main.tex` L890). -/
@[expose] def quo (V : TrivTangent IB IG G P) : TrivAtiyah IB IG G P where
  tang := ⟨principalProj G P V.point, V.vec⟩
  adj := mkAdjointAt V.point rfl V.alg

/-- Trivialized dual projection `quoD : P ×_B T^*B × 𝔤^* → T^*B ⊕_B ad^* P` (`main.tex` L892). -/
@[expose] def quoD (𝔄 : TrivCotangent IB IG G P) : TrivDualAtiyah IB IG G P where
  cot := ⟨principalProj G P 𝔄.point, 𝔄.covec⟩
  coad := mkCoadjointAt 𝔄.point rfl 𝔄.coad

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem quo_op_smul (g : G) (V : TrivTangent IB IG G P) :
    quo (op g • V) = quo V := by
  rcases V with ⟨p, v, X⟩
  have h1 : (⟨principalProj G P (op g • p), (principalProj_op_smul g p).symm ▸ v⟩ :
      TangentBundle IB B) = ⟨principalProj G P p, v⟩ := by
    have hgen : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (w : TangentSpace IB b₂),
        (⟨b₁, hb.symm ▸ w⟩ : TangentBundle IB B) = ⟨b₂, w⟩ := by rintro b₁ _ rfl w; rfl
    exact hgen _ _ (principalProj_op_smul g p) v
  refine TrivAtiyah.ext h1 ?_
  have h2 := mkAdjointAt_op_smul (b := principalProj G P p) g p rfl X
  have hgen : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (p' : ManifoldTotalSpace G P)
      (hp : b₁ = principalProj G P p') (Y : GroupLieAlgebra IG G),
      HEq (mkAdjointAt (IG := IG) p' hp Y)
        (mkAdjointAt (IG := IG) p' (hb.symm.trans hp) Y) := by
    rintro b₁ _ rfl p' hp Y; rfl
  exact adj_eq_of_heq (principalProj_op_smul g p)
    ((hgen _ _ (principalProj_op_smul g p) (op g • p) rfl _).trans (heq_of_eq h2))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem quoD_op_smul (g : G) (𝔄 : TrivCotangent IB IG G P) :
    quoD (op g • 𝔄) = quoD 𝔄 := by
  rcases 𝔄 with ⟨p, φ, A⟩
  have h1 : (⟨principalProj G P (op g • p), (principalProj_op_smul g p).symm ▸ φ⟩ :
      CotangentBundle IB B) = ⟨principalProj G P p, φ⟩ := by
    have hgen : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (α : TangentSpace IB b₂ →L[ℝ] ℝ),
        (⟨b₁, hb.symm ▸ α⟩ : CotangentBundle IB B) = ⟨b₂, α⟩ := by rintro b₁ _ rfl α; rfl
    exact hgen _ _ (principalProj_op_smul g p) φ
  refine TrivDualAtiyah.ext h1 ?_
  have h2 := mkCoadjointAt_op_smul (b := principalProj G P p) g p rfl A
  have hgen : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (p' : ManifoldTotalSpace G P)
      (hp : b₁ = principalProj G P p') (C : StrongDual ℝ (GroupLieAlgebra IG G)),
      HEq (mkCoadjointAt (IG := IG) p' hp C)
        (mkCoadjointAt (IG := IG) p' (hb.symm.trans hp) C) := by
    rintro b₁ _ rfl p' hp C; rfl
  exact coad_eq_of_heq (principalProj_op_smul g p)
    ((hgen _ _ (principalProj_op_smul g p) (op g • p) rfl _).trans (heq_of_eq h2))

/-- Orbit bijection `(P ×_B TB × 𝔤) / G ≃ TB ⊕_B ad P` (`i_{A(P)}`, `main.tex` L890). -/
def muAP :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ (TrivTangent IB IG G P) ≃ TrivAtiyah IB IG G P where
  toFun q := Quotient.liftOn' q quo fun _ y ⟨g, h⟩ ↦ by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    exact h ▸ quo_op_smul g y
  invFun a :=
    let p₀ := baseRefPoint (G := G) (P := P) a.tang.1
    let hb := baseRefPoint_proj (G := G) (P := P) a.tang.1
    let X := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 a.adj
    Quotient.mk'' ⟨p₀, hb ▸ a.tang.2, X⟩
  left_inv q := Quotient.inductionOn' q fun ⟨p, v, X⟩ ↦ by
    dsimp only
    simp only [Quotient.liftOn'_mk'', quo]
    let b := principalProj G P p
    let p₀ := baseRefPoint (G := G) (P := P) b
    have hb : b = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := p) hb.symm
    let X₀ := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 (mkAdjointAt p rfl X)
    have hX₀ : mkAdjointAt p₀ hb X₀ = mkAdjointAt p rfl X :=
      Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 _
    have hact : mkAdjointAt p₀ hb X₀ =
        mkAdjointAt (op g • p₀) (hb.trans (principalProj_op_smul g p₀).symm)
          (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X₀) :=
      (mkAdjointAt_op_smul g p₀ hb X₀).symm
    have heq_p : mkAdjointAt p rfl (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X₀) =
        mkAdjointAt p rfl X := by
      rw [← hX₀, hact]
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂)
          (Y : GroupLieAlgebra IG G),
          mkAdjointAt (IG := IG) p₂ e₂ Y = mkAdjointAt (IG := IG) p₁ e₁ Y := by
        rintro p₁ _ rfl e₁ e₂ Y; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen (op g • p₀) p hg (hb.trans (principalProj_op_smul g p₀).symm) rfl _
    have hX_eq := (mkAdjointAt_bijective (IG := IG) p rfl).1 heq_p
    let v₀ : TrivTangent IB IG G P := ⟨p₀, hb ▸ v, X₀⟩
    have hsmul : op g • v₀ = ⟨p, v, X⟩ := by
      refine TrivTangent.ext hg ?_ hX_eq
      dsimp only [HSMul.hSMul, SMul.smul, v₀]
      exact (cast_vec_eq_model IB (principalProj_op_smul g p₀).symm (hb ▸ v)).trans
        (cast_vec_eq_model IB hb v)
    change Quotient.mk'' v₀ = Quotient.mk'' ⟨p, v, X⟩
    rw [← hsmul]
    exact (MulAction.orbitRel.Quotient.quotient_smul_eq (g := op g)).symm
  right_inv a := by
    rcases a with ⟨⟨b, v⟩, u⟩
    dsimp only
    simp only [Quotient.liftOn'_mk'', quo]
    let p₀ := baseRefPoint (G := G) (P := P) b
    have hb : b = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b
    have hX := Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 u
    have h1 : (⟨principalProj G P p₀, hb ▸ v⟩ : TangentBundle IB B) = ⟨b, v⟩ := by
      have hgen : ∀ (b₁ b₂ : B) (e : b₁ = b₂) (w : TangentSpace IB b₁),
          (⟨b₂, e ▸ w⟩ : TangentBundle IB B) = ⟨b₁, w⟩ := by rintro b₁ _ rfl w; rfl
      exact hgen b (principalProj G P p₀) hb v
    refine TrivAtiyah.ext h1 ?_
    have hgen : ∀ (b₁ : B) (p : ManifoldTotalSpace G P) (e : b₁ = principalProj G P p)
        (Y : GroupLieAlgebra IG G),
        HEq (mkAdjointAt (IG := IG) p rfl Y) (mkAdjointAt (IG := IG) p e Y) := by
      rintro b₁ p rfl Y; rfl
    exact adj_eq_of_heq hb.symm ((hgen b p₀ hb _).trans (heq_of_eq hX))

/-- Orbit bijection `(P ×_B T^*B × 𝔤^*) / G ≃ T^*B ⊕_B ad^* P` (`i_{A^*(P)}`, `main.tex` L892). -/
def muAStarP :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ (TrivCotangent IB IG G P) ≃ TrivDualAtiyah IB IG G P where
  toFun q := Quotient.liftOn' q quoD fun _ y ⟨g, h⟩ ↦ by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    exact h ▸ quoD_op_smul g y
  invFun a :=
    let p₀ := baseRefPoint (G := G) (P := P) a.cot.1
    let hb := baseRefPoint_proj (G := G) (P := P) a.cot.1
    let A := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 a.coad
    Quotient.mk'' ⟨p₀, hb ▸ a.cot.2, A⟩
  left_inv q := Quotient.inductionOn' q fun ⟨p, φ, A⟩ ↦ by
    dsimp only
    simp only [Quotient.liftOn'_mk'', quoD]
    let b := principalProj G P p
    let p₀ := baseRefPoint (G := G) (P := P) b
    have hb : b = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := p) hb.symm
    let A₀ := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 (mkCoadjointAt p rfl A)
    have hA₀ : mkCoadjointAt p₀ hb A₀ = mkCoadjointAt p rfl A :=
      Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2
        (mkCoadjointAt p rfl A)
    have hA_eq : AdDual (IG := IG) g A₀ = A := by
      apply (mkCoadjointAt_bijective (IG := IG) p rfl).1
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂)
          (C : StrongDual ℝ (GroupLieAlgebra IG G)),
          mkCoadjointAt (IG := IG) p₂ e₂ C = mkCoadjointAt (IG := IG) p₁ e₁ C := by
        rintro p₁ _ rfl e₁ e₂ C; cases Subsingleton.elim e₁ e₂; rfl
      rw [hgen (op g • p₀) p hg (hb.trans (principalProj_op_smul g p₀).symm) rfl,
        mkCoadjointAt_op_smul g p₀ hb A₀, hA₀]
    let a₀ : TrivCotangent IB IG G P := ⟨p₀, hb ▸ φ, A₀⟩
    have hsmul : op g • a₀ = ⟨p, φ, A⟩ := by
      refine TrivCotangent.ext hg ?_ hA_eq
      dsimp only [HSMul.hSMul, SMul.smul, a₀]
      exact ContinuousLinearMap.ext fun w : EB ↦
        (cast_covec_apply IB (principalProj_op_smul g p₀).symm (hb ▸ φ) w).trans
          (cast_covec_apply IB hb φ w)
    change Quotient.mk'' a₀ = Quotient.mk'' ⟨p, φ, A⟩
    rw [← hsmul]
    exact (MulAction.orbitRel.Quotient.quotient_smul_eq (g := op g)).symm
  right_inv a := by
    rcases a with ⟨⟨b, φ⟩, c⟩
    dsimp only
    simp only [Quotient.liftOn'_mk'', quoD]
    let p₀ := baseRefPoint (G := G) (P := P) b
    have hb : b = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b
    have hA := Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 c
    have h1 : (⟨principalProj G P p₀, hb ▸ φ⟩ : CotangentBundle IB B) = ⟨b, φ⟩ := by
      have hgen : ∀ (b₁ b₂ : B) (e : b₁ = b₂) (α : TangentSpace IB b₁ →L[ℝ] ℝ),
          (⟨b₂, e ▸ α⟩ : CotangentBundle IB B) = ⟨b₁, α⟩ := by rintro b₁ _ rfl α; rfl
      exact hgen b (principalProj G P p₀) hb φ
    refine TrivDualAtiyah.ext h1 ?_
    have hgen : ∀ (b₁ : B) (p : ManifoldTotalSpace G P) (e : b₁ = principalProj G P p)
        (C : StrongDual ℝ (GroupLieAlgebra IG G)),
        HEq (mkCoadjointAt (IG := IG) p rfl C) (mkCoadjointAt (IG := IG) p e C) := by
      rintro b₁ p rfl C; rfl
    exact coad_eq_of_heq hb.symm ((hgen b p₀ hb _).trans (heq_of_eq hA))

/-- Trivialized anchor `ρ̃_{A(P)} := pr_1 : TB ⊕_B ad P → TB` (`main.tex` L1116). -/
@[expose] def trivAtiyahAnchor (a : TrivAtiyah IB IG G P) : TangentBundle IB B := a.tang

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem trivAtiyahAnchor_quo (V : TrivTangent IB IG G P) :
    trivAtiyahAnchor (quo V) = ⟨principalProj G P V.point, V.vec⟩ := rfl

/-- **Flatness criterion for the Atiyah algebroid splitting (`main.tex` L890)**:
under `quo ∘ i_{TP}`, the Lie bracket `[χ^H, η^H]` of horizontal lifts of base vector fields `χ, η`
projects to `([χ, η], [(p, -Ω_p(χ, η))]_{ad P})`, so its `ad P` component vanishes iff
`Ω_p(χ(π(p)), η(π(p))) = 0`. -/
theorem PrincipalConnection.quo_trivTP_mlieBracket_horizontalLiftField
    [CompleteSpace EB] [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P)
    {χ η : ∀ b : B, TangentSpace IB b}
    (hχ : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (χ b) : TangentBundle IB B)))
    (hη : ContMDiff IB IB.tangent ∞ (fun b ↦ (TotalSpace.mk' EB b (η b) : TangentBundle IB B)))
    (p : ManifoldTotalSpace G P) :
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    quo (conn.trivTP ⟨p, VectorField.mlieBracket (IB.prod IG)
        (conn.horizontalLiftField χ) (conn.horizontalLiftField η) p⟩) =
      { tang := ⟨principalProj G P p, VectorField.mlieBracket IB χ η (principalProj G P p)⟩
        adj := mkAdjointAt p rfl
          (-conn.curvatureHor p (χ (principalProj G P p)) (η (principalProj G P p))) } ∧
    (mkAdjointAt p rfl
        (-conn.curvatureHor p (χ (principalProj G P p)) (η (principalProj G P p))) = 0 ↔
      conn.curvatureHor p (χ (principalProj G P p)) (η (principalProj G P p)) = 0) := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have hsub := eq_add_of_sub_eq (conn.mlieBracket_horizontalLiftField_sub hχ hη p)
  have htriv : conn.trivTP ⟨p, VectorField.mlieBracket (IB.prod IG)
      (conn.horizontalLiftField χ) (conn.horizontalLiftField η) p⟩ =
      ⟨p, VectorField.mlieBracket IB χ η (principalProj G P p),
        -conn.curvatureHor p (χ (principalProj G P p)) (η (principalProj G P p))⟩ := by
    refine TrivTangent.ext rfl ?_ ?_
    · change mfderiv (IB.prod IG) IB (principalProj G P) p
        (VectorField.mlieBracket (IB.prod IG)
          (conn.horizontalLiftField χ) (conn.horizontalLiftField η) p) = _
      rw [hsub, map_add, map_neg, mfderiv_principalProj_rightFundamentalVectorField,
        conn.mfderiv_principalProj_horizontalLift, neg_zero, zero_add]
    · change conn.evalLinear p
        (VectorField.mlieBracket (IB.prod IG)
          (conn.horizontalLiftField χ) (conn.horizontalLiftField η) p) = _
      rw [hsub, map_add, map_neg, conn.evalLinear_fundamental, conn.evalLinear_horizontalLift,
        add_zero]
  refine ⟨by rw [htriv]; rfl, ?_⟩
  have h0_gen : ∀ {b : B} (hb : b = principalProj G P p),
      mkAdjointAt (IG := IG) p hb 0 = 0 := by
    intro b hb
    obtain ⟨⟨b', q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
    obtain rfl : b = b' := hb.trans (principalProj_homeomorph ⟨b', q⟩)
    rw [mkAdjointAt_homeomorph]; exact AssociatedBundle.mk_zero q
  have h0 : mkAdjointAt (IG := IG) p rfl 0 = 0 := h0_gen rfl
  rw [← h0, (mkAdjointAt_bijective (IG := IG) p rfl).1.eq_iff, neg_eq_zero]

/-! ### Section 5.1: Reduction of trivialized `T(TP)` to `T A(P)` -/

/-- Right `(G × 𝔤)`-action on `TrivDoubleTangent` (`\eqref{eq:TAP_equiv}`, `main.tex` L942):
`(p, V, X, Y, Z) · (g, W) = (p g, V, Ad_{g⁻¹} X, Ad_{g⁻¹} Y + W, [Ad_{g⁻¹} X, W]_𝔤 + Ad_{g⁻¹} Z)`.
-/
instance [CompleteSpace EG] :
    MulAction (TangentLieGroup IG G)ᵐᵒᵖ (TrivDoubleTangent IB IG G P) where
  smul gw q :=
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    { point := op (unop gw).grp • q.point
      ttang := q.ttang
      base_eq := q.base_eq.trans (principalProj_op_smul (unop gw).grp q.point).symm
      alg₁ := Lie.adjointContinuousLinearMap (I := IG) (unop gw).grp⁻¹ q.alg₁
      alg₂ := Lie.adjointContinuousLinearMap (I := IG) (unop gw).grp⁻¹ q.alg₂ + (unop gw).alg
      alg₃ := ⁅Lie.adjointContinuousLinearMap (I := IG) (unop gw).grp⁻¹ q.alg₁, (unop gw).alg⁆ +
        Lie.adjointContinuousLinearMap (I := IG) (unop gw).grp⁻¹ q.alg₃ }
  one_smul q := by
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    rcases q with ⟨p, V, hbase, X, Y, Z⟩
    refine TrivDoubleTangent.ext (one_smul Gᵐᵒᵖ p) rfl ?_ ?_ ?_
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [unop_one, TangentLieGroup.one_grp, inv_one, Lie.adjointContinuousLinearMap_one,
        ContinuousLinearMap.id_apply]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [unop_one, TangentLieGroup.one_grp, TangentLieGroup.one_alg, inv_one,
        Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply, add_zero]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [unop_one, TangentLieGroup.one_grp, TangentLieGroup.one_alg, inv_one,
        Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply, lie_zero, zero_add]
  mul_smul gw₁ gw₂ q := by
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    obtain ⟨⟨g₂, W₂⟩, rfl⟩ := MulOpposite.op_surjective gw₁
    obtain ⟨⟨g₁, W₁⟩, rfl⟩ := MulOpposite.op_surjective gw₂
    rcases q with ⟨p, V, hbase, X, Y, Z⟩
    refine TrivDoubleTangent.ext (mul_smul (op g₂) (op g₁) p) rfl ?_ ?_ ?_
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, TangentLieGroup.mul_grp, mul_inv_rev,
        Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, TangentLieGroup.mul_grp, TangentLieGroup.mul_alg, mul_inv_rev,
        Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply, map_add, add_assoc]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, TangentLieGroup.mul_grp, TangentLieGroup.mul_alg, mul_inv_rev,
        Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply, map_add,
        Lie.adjointContinuousLinearMap_lie, lie_add]
      abel

omit [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Canonical orbit gauge-fixing (`\eqref{eq:TAP_equiv}`, `main.tex` L943): acting by `(1, -Y)`
sends `(p, V, X, Y, Z)` to `(p, V, X, 0, [Y, X]_𝔤 + Z)`. -/
theorem trivDoubleTangent_smul_one_neg [CompleteSpace EG]
    (q : TrivDoubleTangent IB IG G P) :
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    op (TangentLieGroup.mk (IG := IG) 1 (-q.alg₂)) • q =
      { point := q.point
        ttang := q.ttang
        base_eq := q.base_eq
        alg₁ := q.alg₁
        alg₂ := 0
        alg₃ := ⁅q.alg₂, q.alg₁⁆ + q.alg₃ } := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  rcases q with ⟨p, V, hbase, X, Y, Z⟩
  refine TrivDoubleTangent.ext (one_smul Gᵐᵒᵖ p) rfl ?_ ?_ ?_
  · dsimp only [HSMul.hSMul, SMul.smul, unop_op]
    simp only [inv_one, Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
  · dsimp only [HSMul.hSMul, SMul.smul, unop_op]
    simp only [inv_one, Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply,
      add_neg_cancel]
  · dsimp only [HSMul.hSMul, SMul.smul, unop_op]
    simp only [inv_one, Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply,
      lie_neg, lie_skew Y X]

/-- `(G × 𝔤)`-invariant projection `T̃δ_{A(P)} : P ×_B T(TB) × 𝔤³ → T(TB) ×_B ad P ×_B ad P`
(`\eqref{eq:triv_TAP}`, `main.tex` L949–950). -/
@[expose] def trivTDeltaAP
    (q : TrivDoubleTangent IB IG G P) : TrivTangentAtiyah IB IG G P :=
  { ttang := q.ttang
    adj₁ := mkAdjointAt q.point q.base_eq q.alg₁
    adj₂ := mkAdjointAt q.point q.base_eq (⁅q.alg₂, q.alg₁⁆ + q.alg₃) }

omit [ContMDiffFiberBundle ∞ G P IB IG] in
/-- `(G × 𝔤)`-invariance of `trivTDeltaAP` (`main.tex` L952). -/
@[simp]
theorem trivTDeltaAP_op_smul [CompleteSpace EG]
    (gw : TangentLieGroup IG G) (q : TrivDoubleTangent IB IG G P) :
    trivTDeltaAP (op gw • q) = trivTDeltaAP q := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  rcases gw with ⟨g, W⟩; rcases q with ⟨p, V, hbase, X, Y, Z⟩
  refine TrivTangentAtiyah.ext rfl (mkAdjointAt_op_smul g p hbase X) ?_
  have halg : ⁅Lie.adjointContinuousLinearMap (I := IG) g⁻¹ Y + W,
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X⁆ +
      (⁅Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X, W⁆ +
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ Z) =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (⁅Y, X⁆ + Z) := by
    rw [add_lie, ← Lie.adjointContinuousLinearMap_lie (I := IG) g⁻¹, map_add,
      ← lie_skew W _]
    abel
  dsimp only [trivTDeltaAP, HSMul.hSMul, SMul.smul, unop_op]
  change mkAdjointAt (op g • p) (hbase.trans (principalProj_op_smul g p).symm) _ =
    mkAdjointAt p hbase (⁅Y, X⁆ + Z)
  rw [halg, mkAdjointAt_op_smul]

/-- Orbit bijection `μ_{TA(P)} : TrivDoubleTangent / (G × 𝔤) ≃ T(TB) ×_B ad P ×_B ad P`
with explicit inverse `j_{TA(P)}` (`main.tex` L954–966). -/
def muTAP [CompleteSpace EG] :
    MulAction.orbitRel.Quotient (TangentLieGroup IG G)ᵐᵒᵖ (TrivDoubleTangent IB IG G P) ≃
      TrivTangentAtiyah IB IG G P where
  toFun q := Quotient.liftOn' q trivTDeltaAP fun _ y ⟨gw, h⟩ ↦ by
    obtain ⟨gw, rfl⟩ := MulOpposite.op_surjective gw
    exact h ▸ trivTDeltaAP_op_smul gw y
  invFun u :=
    let p₀ := baseRefPoint (G := G) (P := P) u.ttang.1.1
    let hb := baseRefPoint_proj (G := G) (P := P) u.ttang.1.1
    let X := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 u.adj₁
    let T := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 u.adj₂
    Quotient.mk'' ⟨p₀, u.ttang, hb, X, 0, T⟩
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTDeltaAP]
    have hgauge := trivDoubleTangent_smul_one_neg x
    let p₀ := baseRefPoint (G := G) (P := P) x.ttang.1.1
    have hb : x.ttang.1.1 = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) x.ttang.1.1
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := x.point)
      (hb.symm.trans x.base_eq)
    let X₀ := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2
      (mkAdjointAt x.point x.base_eq x.alg₁)
    let T₀ := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2
      (mkAdjointAt x.point x.base_eq (⁅x.alg₂, x.alg₁⁆ + x.alg₃))
    have hX₀ : mkAdjointAt p₀ hb X₀ = mkAdjointAt x.point x.base_eq x.alg₁ :=
      Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 _
    have hT₀ : mkAdjointAt p₀ hb T₀ =
        mkAdjointAt x.point x.base_eq (⁅x.alg₂, x.alg₁⁆ + x.alg₃) :=
      Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 _
    have hcast_eq : ∀ (Y : GroupLieAlgebra IG G),
        mkAdjointAt (op g • p₀) (hb.trans (principalProj_op_smul g p₀).symm) Y =
          mkAdjointAt x.point x.base_eq Y := by
      intro Y
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : x.ttang.1.1 = principalProj G P p₁) (e₂ : x.ttang.1.1 = principalProj G P p₂),
          mkAdjointAt (IG := IG) p₁ e₁ Y = mkAdjointAt (IG := IG) p₂ e₂ Y := by
        rintro p₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen _ _ hg (hb.trans (principalProj_op_smul g p₀).symm) x.base_eq
    have hX_eq : Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X₀ = x.alg₁ := by
      apply (mkAdjointAt_bijective (IG := IG) x.point x.base_eq).1
      rw [← hcast_eq, mkAdjointAt_op_smul g p₀ hb X₀, hX₀]
    have hT_eq : Lie.adjointContinuousLinearMap (I := IG) g⁻¹ T₀ = ⁅x.alg₂, x.alg₁⁆ + x.alg₃ := by
      apply (mkAdjointAt_bijective (IG := IG) x.point x.base_eq).1
      rw [← hcast_eq, mkAdjointAt_op_smul g p₀ hb T₀, hT₀]
    let x₀ : TrivDoubleTangent IB IG G P := ⟨p₀, x.ttang, hb, X₀, 0, T₀⟩
    have hsmul : op (TangentLieGroup.mk (IG := IG) g 0) • x₀ =
        op (TangentLieGroup.mk (IG := IG) 1 (-x.alg₂)) • x := by
      rw [hgauge]
      refine TrivDoubleTangent.ext hg rfl hX_eq ?_ ?_
      · dsimp only [HSMul.hSMul, SMul.smul, unop_op, x₀]
        rw [map_zero, add_zero]
      · dsimp only [HSMul.hSMul, SMul.smul, unop_op, x₀]
        rw [lie_zero, zero_add, hT_eq]
    have hq1 : (Quotient.mk'' x₀ :
        MulAction.orbitRel.Quotient (TangentLieGroup IG G)ᵐᵒᵖ _) =
        Quotient.mk'' (op (TangentLieGroup.mk (IG := IG) g 0) • x₀) :=
      (MulAction.orbitRel.Quotient.quotient_smul_eq (g := op _)).symm
    change Quotient.mk'' x₀ = Quotient.mk'' x
    rw [hq1, hsmul]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq (g := op _)
  right_inv u := by
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    rcases u with ⟨V, u₁, u₂⟩
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTDeltaAP]
    let p₀ := baseRefPoint (G := G) (P := P) V.1.1
    have hb : V.1.1 = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) V.1.1
    have hu₁ := Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 u₁
    have hu₂ := Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 u₂
    refine TrivTangentAtiyah.ext rfl hu₁ ?_
    change mkAdjointAt p₀ hb (⁅(0 : GroupLieAlgebra IG G), _⁆ + _) = u₂
    rw [zero_lie, zero_add]
    exact hu₂

/-- Inherited double vector bundle projections and core inclusion on `TrivTangentAtiyah`
(Remark 5.2, `main.tex` L970–979). -/
@[expose] def trivTAPPrimaryProj (u : TrivTangentAtiyah IB IG G P) : TrivAtiyah IB IG G P :=
  ⟨tauTM IB u.ttang, (congrArg TotalSpace.proj (tauTM_apply IB u.ttang)).symm ▸ u.adj₁⟩

/-- Secondary projection `Tτ_B ∘ pr_1 : T A(P) → TB` (`main.tex` L974). -/
@[expose] def trivTAPSecondaryProj (u : TrivTangentAtiyah IB IG G P) : TangentBundle IB B :=
  tangentTauM IB u.ttang

/-- Core inclusion `TB ⊕_B ad P ↪ T A(P)` (`main.tex` L975). -/
@[expose] def trivTAPCoreInclusion (c : TrivAtiyah IB IG G P) : TrivTangentAtiyah IB IG G P where
  ttang := coreElement IB c.tang.1 c.tang.2
  adj₁ := 0
  adj₂ := (congrArg TotalSpace.proj (coreElement_proj IB c.tang.1 c.tang.2)).symm ▸ c.adj

omit [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem trivTAPPrimaryProj_coreInclusion (c : TrivAtiyah IB IG G P) :
    trivTAPPrimaryProj (trivTAPCoreInclusion c) = ⟨⟨c.tang.1, 0⟩, 0⟩ := by
  refine TrivAtiyah.ext (tauTM_coreElement IB c.tang.1 c.tang.2) ?_
  have hgen : ∀ (b₁ b₂ : B) (e : b₁ = b₂),
      HEq (e ▸ (0 : AdjointBundle IG G P b₁)) (0 : AdjointBundle IG G P b₂) := by
    rintro b₁ _ rfl; rfl
  exact adj_eq_of_heq (congrArg TotalSpace.proj (tauTM_coreElement IB c.tang.1 c.tang.2))
    (hgen _ _ _)

omit [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem trivTAPSecondaryProj_coreInclusion (c : TrivAtiyah IB IG G P) :
    trivTAPSecondaryProj (trivTAPCoreInclusion c) = ⟨c.tang.1, 0⟩ :=
  tangentTauM_coreElement IB c.tang.1 c.tang.2

/-! ### Section 5.2: Reduction of the trivialized canonical flip -/

/-- Intrinsic curvature section `[(p, Ω_p(v, w))]_{ad P} ∈ (ad P)_b` (`main.tex` L994), proved
independent of the representative `p ∈ P_b`. -/
def PrincipalConnection.curvatureAdjointSection (conn : PrincipalConnection IB IG G P)
    (b : B) (v w : TangentSpace IB b) : AdjointBundle IG G P b :=
  let p₀ := baseRefPoint (G := G) (P := P) b
  let hb := baseRefPoint_proj (G := G) (P := P) b
  mkAdjointAt p₀ hb (conn.curvatureHor p₀ (hb ▸ v) (hb ▸ w))

/-- Point-independence of `curvatureAdjointSection`: for every `p` with `b = π(p)`,
`[(p, Ω_p(v, w))]_{ad P} = conn.curvatureAdjointSection b v w`. -/
theorem PrincipalConnection.mkAdjointAt_curvatureHor_eq
    (conn : PrincipalConnection IB IG G P) {b : B} (p : ManifoldTotalSpace G P)
    (hb : b = principalProj G P p) (v w : TangentSpace IB b) :
    mkAdjointAt p hb (conn.curvatureHor p (hb ▸ v) (hb ▸ w)) =
      conn.curvatureAdjointSection b v w := by
  dsimp only [curvatureAdjointSection]
  set p₀ := baseRefPoint (G := G) (P := P) b
  set hb₀ := baseRefPoint_proj (G := G) (P := P) b
  obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := p) (hb₀.symm.trans hb)
  have hl (z : TangentSpace IB b) :
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) p₀
          (conn.horizontalLift p₀ (hb₀ ▸ z)) =
        conn.horizontalLift (op g • p₀)
          ((hb₀.trans (principalProj_op_smul g p₀).symm) ▸ z) := by
    rw [conn.mfderiv_op_smul_horizontalLift]
    have hcast : ∀ (b₁ b₂ : B) (e : b₁ = b₂) (u : TangentSpace IB b₁),
        tangentSpaceCastModel IB b₂ (e ▸ u) = tangentSpaceCastModel IB b₁ u := by
      rintro b₁ _ rfl u; rfl
    exact congrArg (fun u : EB ↦ conn.horizontalLift (op g • p₀) u)
      ((hcast _ _ hb₀ z).trans (hcast _ _ (hb₀.trans (principalProj_op_smul g p₀).symm) z).symm)
  have hcurv := conn.curvature_op_smul g p₀
    (conn.horizontalLift p₀ (hb₀ ▸ v)) (conn.horizontalLift p₀ (hb₀ ▸ w))
  rw [hl v, hl w] at hcurv
  have hcurv_hor : conn.curvatureHor (op g • p₀)
      ((hb₀.trans (principalProj_op_smul g p₀).symm) ▸ v)
      ((hb₀.trans (principalProj_op_smul g p₀).symm) ▸ w) =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹
        (conn.curvatureHor p₀ (hb₀ ▸ v) (hb₀ ▸ w)) := by
    rw [PrincipalConnection.curvatureHor_apply, PrincipalConnection.curvatureHor_apply]
    exact hcurv
  have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
      (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂),
      mkAdjointAt p₂ e₂ (conn.curvatureHor p₂ (e₂ ▸ v) (e₂ ▸ w)) =
        mkAdjointAt p₁ e₁ (conn.curvatureHor p₁ (e₁ ▸ v) (e₁ ▸ w)) := by
    rintro p₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
  rw [hgen (op g • p₀) p hg (hb₀.trans (principalProj_op_smul g p₀).symm) hb,
    hcurv_hor, mkAdjointAt_op_smul]

/-- Reduced canonical flip relation `κ̃_{A(P)}` on `TrivTangentAtiyah` (`main.tex` L985–995):
`(V, 𝒳, 𝒵₁) ~ (𝒰, 𝒴, 𝒵₂)` iff there exists `q ∈ TrivDoubleTangent` with
`T̃δ_{A(P)}(q) = (V, 𝒳, 𝒵₁)` and `T̃δ_{A(P)}(κ̃_P(q)) = (𝒰, 𝒴, 𝒵₂)`. -/
@[expose] def PrincipalConnection.trivKappaAPRel
    (conn : PrincipalConnection IB IG G P)
    (u₁ u₂ : TrivTangentAtiyah IB IG G P) : Prop :=
  ∃ q : TrivDoubleTangent IB IG G P,
    trivTDeltaAP q = u₁ ∧ trivTDeltaAP (conn.trivKappaP q) = u₂

/-- **Explicit formula for the reduced canonical flip relation (`main.tex` L992–995)**:
`u₁ ~_{κ̃_{A(P)}} u₂` iff `u₂.ttang = κ_B(u₁.ttang)` and
`u₂.adj₂ = u₁.adj₂ + [u₁.adj₁, u₂.adj₁]_{ad P} + [(p, Ω_p(τ_{TB}(V), Tτ_B(V)))]_{ad P}`. -/
theorem PrincipalConnection.trivKappaAPRel_iff [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P)
    (u₁ u₂ : TrivTangentAtiyah IB IG G P) :
    conn.trivKappaAPRel u₁ u₂ ↔
      ∃ hU : u₂.ttang = canonicalFlip IB u₁.ttang,
        have hb : u₂.ttang.1.1 = u₁.ttang.1.1 :=
          (congrArg (fun z : TangentBundle IB.tangent (TangentBundle IB B) ↦ z.1.1) hU).trans
            (canonicalFlip_proj_proj IB u₁.ttang)
        (hb ▸ u₂.adj₂ : AdjointBundle IG G P u₁.ttang.1.1) =
          u₁.adj₂ +
            adjointBundleBracket (IG := IG) (G := G) (P := P) u₁.adj₁ (hb ▸ u₂.adj₁) +
            conn.curvatureAdjointSection u₁.ttang.1.1
              ((congrArg TotalSpace.proj (tauTM_apply IB u₁.ttang)) ▸ (tauTM IB u₁.ttang).2)
              ((tangentTauM_proj IB u₁.ttang) ▸ (tangentTauM IB u₁.ttang).2) := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have hcast_trans : ∀ (b₁ b₂ b₃ : B) (e₁ : b₁ = b₂) (e₂ : b₂ = b₃) (x : TangentSpace IB b₁),
      ((e₁.trans e₂) ▸ x) = (e₂ ▸ (e₁ ▸ x)) := by rintro b₁ _ _ rfl rfl x; rfl
  constructor
  · rintro ⟨⟨p, ⟨⟨b, v₁⟩, wv⟩, hbase, X, Y, Z⟩, rfl, rfl⟩
    dsimp only at hbase
    refine ⟨rfl, ?_⟩
    let V₀ : TangentBundle IB.tangent (TangentBundle IB B) := ⟨⟨b, v₁⟩, wv⟩
    have hcast_mk : ∀ (b' : B) (e : b' = b) (ep : b' = principalProj G P p)
        (W : GroupLieAlgebra IG G),
        (e ▸ mkAdjointAt (IG := IG) p ep W : AdjointBundle IG G P b) =
          mkAdjointAt (IG := IG) p hbase W := by
      rintro _ rfl ep W; cases Subsingleton.elim ep hbase; rfl
    have hcurv := conn.mkAdjointAt_curvatureHor_eq p hbase
      ((show (tauTM IB V₀).1 = b from congrArg TotalSpace.proj (tauTM_apply IB V₀)) ▸
        (tauTM IB V₀).2)
      ((show (tangentTauM IB V₀).1 = b from tangentTauM_proj IB V₀) ▸ (tangentTauM IB V₀).2)
    have hbr := mkAdjointAt_bracket (IG := IG) p hbase X Y
    let hb_flip : (canonicalFlip IB V₀).1.1 = b :=
      (congrArg (fun z : TangentBundle IB.tangent (TangentBundle IB B) ↦ z.1.1)
        (rfl : canonicalFlip IB V₀ = canonicalFlip IB V₀)).trans (canonicalFlip_proj_proj IB V₀)
    have hc_eq :
        (hb_flip ▸ mkAdjointAt p ((canonicalFlip_proj_proj IB V₀).trans hbase)
          (⁅X, Y⁆ + (Z + conn.curvatureHor p
            (((congrArg TotalSpace.proj (tauTM_apply IB V₀)).trans hbase) ▸ (tauTM IB V₀).2)
            (((tangentTauM_proj IB V₀).trans hbase) ▸ (tangentTauM IB V₀).2) + ⁅Y, X⁆)) :
          AdjointBundle IG G P b) =
        mkAdjointAt p hbase
          (⁅X, Y⁆ + (Z + conn.curvatureHor p
            (hbase ▸ ((show (tauTM IB V₀).1 = b from
              congrArg TotalSpace.proj (tauTM_apply IB V₀)) ▸ (tauTM IB V₀).2))
            (hbase ▸ ((show (tangentTauM IB V₀).1 = b from
              tangentTauM_proj IB V₀) ▸ (tangentTauM IB V₀).2)) + ⁅Y, X⁆)) := by
      rw [hcast_mk]
      rw [hcast_trans _ _ _ (show (tauTM IB V₀).1 = b from
            congrArg TotalSpace.proj (tauTM_apply IB V₀)) hbase,
        hcast_trans _ _ _ (show (tangentTauM IB V₀).1 = b from tangentTauM_proj IB V₀) hbase]
    have hy_eq :
        (hb_flip ▸ mkAdjointAt p ((canonicalFlip_proj_proj IB V₀).trans hbase) Y :
          AdjointBundle IG G P b) = mkAdjointAt p hbase Y :=
      hcast_mk _ hb_flip _ Y
    have hrhs : mkAdjointAt p hbase (⁅Y, X⁆ + Z) +
          adjointBundleBracket (IG := IG) (G := G) (P := P) (mkAdjointAt p hbase X)
            (hb_flip ▸ mkAdjointAt p ((canonicalFlip_proj_proj IB V₀).trans hbase) Y) +
          conn.curvatureAdjointSection b
            ((show (tauTM IB V₀).1 = b from congrArg TotalSpace.proj (tauTM_apply IB V₀)) ▸
              (tauTM IB V₀).2)
            ((show (tangentTauM IB V₀).1 = b from tangentTauM_proj IB V₀) ▸
              (tangentTauM IB V₀).2) =
        mkAdjointAt p hbase
          ((⁅Y, X⁆ + Z) + ⁅X, Y⁆ + conn.curvatureHor p
            (hbase ▸ ((show (tauTM IB V₀).1 = b from
              congrArg TotalSpace.proj (tauTM_apply IB V₀)) ▸ (tauTM IB V₀).2))
            (hbase ▸ ((show (tangentTauM IB V₀).1 = b from
              tangentTauM_proj IB V₀) ▸ (tangentTauM IB V₀).2))) := by
      rw [hy_eq, ← hcurv, hbr, ← mkAdjointAt_add, ← mkAdjointAt_add]
    refine hc_eq.trans ((congrArg (mkAdjointAt p hbase) ?_).trans hrhs.symm)
    rw [← lie_skew X Y]
    abel
  · rcases u₁ with ⟨⟨⟨b₁, v₁⟩, wv⟩, X_ad, Z₁_ad⟩
    rcases u₂ with ⟨U, Y_ad, Z₂_ad⟩
    rintro ⟨hU, hZ₂⟩
    dsimp only at hU hZ₂
    subst hU
    let V₀ : TangentBundle IB.tangent (TangentBundle IB B) := ⟨⟨b₁, v₁⟩, wv⟩
    let hb_flip : (canonicalFlip IB V₀).1.1 = b₁ :=
      (congrArg (fun z : TangentBundle IB.tangent (TangentBundle IB B) ↦ z.1.1)
        (rfl : canonicalFlip IB V₀ = canonicalFlip IB V₀)).trans (canonicalFlip_proj_proj IB V₀)
    let p₀ := baseRefPoint (G := G) (P := P) b₁
    have hb : b₁ = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b₁
    obtain ⟨X, rfl⟩ := (mkAdjointAt_bijective (IG := IG) p₀ hb).2 X_ad
    obtain ⟨Y, hY⟩ := (mkAdjointAt_bijective (IG := IG) p₀ hb).2 (hb_flip ▸ Y_ad)
    obtain ⟨T, rfl⟩ := (mkAdjointAt_bijective (IG := IG) p₀ hb).2 Z₁_ad
    refine ⟨⟨p₀, V₀, hb, X, Y, T - ⁅Y, X⁆⟩, ?_, ?_⟩
    · refine TrivTangentAtiyah.ext rfl rfl ?_
      change mkAdjointAt p₀ hb (⁅Y, X⁆ + (T - ⁅Y, X⁆)) = mkAdjointAt p₀ hb T
      rw [add_sub_cancel]
    · refine TrivTangentAtiyah.ext rfl ?_ ?_
      · refine adj_eq_of_heq (canonicalFlip_proj_proj IB V₀) ?_
        have hgen2 : ∀ (b' : B) (hb' : b' = b₁) (e₁ : b' = principalProj G P p₀)
            (y_ad : AdjointBundle IG G P b'),
            mkAdjointAt (IG := IG) p₀ hb Y = (hb' ▸ y_ad) →
            HEq (mkAdjointAt (IG := IG) p₀ e₁ Y) y_ad := by
          rintro _ rfl e₁ y_ad hy; cases Subsingleton.elim e₁ hb; exact heq_of_eq hy
        exact hgen2 (canonicalFlip IB V₀).1.1 hb_flip
          ((canonicalFlip_proj_proj IB V₀).trans hb) Y_ad hY
      · have hcurv := conn.mkAdjointAt_curvatureHor_eq p₀ hb
          ((show (tauTM IB V₀).1 = b₁ from congrArg TotalSpace.proj (tauTM_apply IB V₀)) ▸
            (tauTM IB V₀).2)
          ((show (tangentTauM IB V₀).1 = b₁ from tangentTauM_proj IB V₀) ▸ (tangentTauM IB V₀).2)
        have hbr := mkAdjointAt_bracket (IG := IG) p₀ hb X Y
        have heq_b₁ : mkAdjointAt p₀ hb
            (⁅X, Y⁆ + ((T - ⁅Y, X⁆) + conn.curvatureHor p₀
              (((congrArg TotalSpace.proj (tauTM_apply IB V₀)).trans hb) ▸ (tauTM IB V₀).2)
              (((tangentTauM_proj IB V₀).trans hb) ▸ (tangentTauM IB V₀).2) + ⁅Y, X⁆)) =
            (hb_flip ▸ Z₂_ad) := by
          change _ = hb_flip ▸ Z₂_ad
          rw [hZ₂, ← hY]
          rw [hcast_trans _ _ _ (show (tauTM IB V₀).1 = b₁ from
                congrArg TotalSpace.proj (tauTM_apply IB V₀)) hb,
            hcast_trans _ _ _ (show (tangentTauM IB V₀).1 = b₁ from tangentTauM_proj IB V₀) hb]
          rw [← hcurv, hbr, ← mkAdjointAt_add, ← mkAdjointAt_add]
          exact congrArg (mkAdjointAt p₀ hb) (by rw [← lie_skew X Y]; abel)
        refine adj_eq_of_heq (canonicalFlip_proj_proj IB V₀) ?_
        have hgen2 : ∀ (b' : B) (hb' : b' = b₁) (e₁ : b' = principalProj G P p₀)
            (W : GroupLieAlgebra IG G) (z₂ : AdjointBundle IG G P b'),
            mkAdjointAt (IG := IG) p₀ hb W = (hb' ▸ z₂) →
            HEq (mkAdjointAt (IG := IG) p₀ e₁ W) z₂ := by
          rintro _ rfl e₁ W z₂ hz; cases Subsingleton.elim e₁ hb; exact heq_of_eq hz
        exact hgen2 (canonicalFlip IB V₀).1.1 hb_flip
          ((canonicalFlip_proj_proj IB V₀).trans hb) _ Z₂_ad heq_b₁

/-- Remark 5.3 (`main.tex` L997–999): fixing the secondary base point `w₀ ∈ T_b B` on the left and
the primary base point `(w₀, 𝒴)` on the right turns `κ̃_{A(P)}` into a single-valued map
`(V, 𝒳, 𝒵₁) ↦ (κ_B(V), 𝒴, 𝒵₁ + [𝒳, 𝒴]_{ad P} + [(p, Ω_p(τ_{TB}(V), w₀))]_{ad P})`. -/
@[expose] def PrincipalConnection.trivKappaAPFixedBase
    (conn : PrincipalConnection IB IG G P)
    {b : B} (𝒴 : AdjointBundle IG G P b)
    (u₁ : TrivTangentAtiyah IB IG G P) (hb : u₁.ttang.1.1 = b) :
    TrivTangentAtiyah IB IG G P :=
  let 𝒴' : AdjointBundle IG G P u₁.ttang.1.1 := hb.symm ▸ 𝒴
  let z : AdjointBundle IG G P u₁.ttang.1.1 :=
    u₁.adj₂ + adjointBundleBracket (IG := IG) (G := G) (P := P) u₁.adj₁ 𝒴' +
      conn.curvatureAdjointSection u₁.ttang.1.1
        ((congrArg TotalSpace.proj (tauTM_apply IB u₁.ttang)) ▸ (tauTM IB u₁.ttang).2)
        ((tangentTauM_proj IB u₁.ttang) ▸ (tangentTauM IB u₁.ttang).2)
  { ttang := canonicalFlip IB u₁.ttang
    adj₁ := (canonicalFlip_proj_proj IB u₁.ttang).symm ▸ 𝒴'
    adj₂ := (canonicalFlip_proj_proj IB u₁.ttang).symm ▸ z }

theorem PrincipalConnection.trivKappaAPRel_trivKappaAPFixedBase [CompleteSpace EG]
    (conn : PrincipalConnection IB IG G P)
    {b : B} (𝒴 : AdjointBundle IG G P b)
    (u₁ : TrivTangentAtiyah IB IG G P) (hb : u₁.ttang.1.1 = b) :
    conn.trivKappaAPRel u₁ (conn.trivKappaAPFixedBase 𝒴 u₁ hb) := by
  cases hb
  have hU : (conn.trivKappaAPFixedBase 𝒴 u₁ rfl).ttang = canonicalFlip IB u₁.ttang := rfl
  refine (conn.trivKappaAPRel_iff _ _).2 ⟨hU, ?_⟩
  have hcancel : ∀ (b₁ b₂ : B) (e₁ : b₁ = b₂) (e₂ : b₂ = b₁) (x : AdjointBundle IG G P b₁),
      (e₂ ▸ (e₁ ▸ x) : AdjointBundle IG G P b₁) = x := by
    rintro b₁ _ rfl e₂ x; cases e₂; rfl
  exact (hcancel u₁.ttang.1.1 (canonicalFlip IB u₁.ttang).1.1
    (canonicalFlip_proj_proj IB u₁.ttang).symm _ _).trans
    (congrArg
      (fun y : AdjointBundle IG G P u₁.ttang.1.1 ↦
        u₁.adj₂ + adjointBundleBracket (IG := IG) (G := G) (P := P) u₁.adj₁ y +
          conn.curvatureAdjointSection u₁.ttang.1.1
            ((congrArg TotalSpace.proj (tauTM_apply IB u₁.ttang)) ▸ (tauTM IB u₁.ttang).2)
            ((tangentTauM_proj IB u₁.ttang) ▸ (tangentTauM IB u₁.ttang).2))
      (hcancel u₁.ttang.1.1 (canonicalFlip IB u₁.ttang).1.1
        (canonicalFlip_proj_proj IB u₁.ttang).symm _ 𝒴).symm)

/-! ### Section 5.3: Reduction of trivialized `T(T^*P)` to `T A^*(P)` -/

/-- Right `(G × 𝔤)`-action on `TrivTangentCotangent` (`main.tex` L1011):
`(p, α̇, A, Y, B) · (g, W) = (p g, α̇, Ad^*_g A, Ad_{g⁻¹} Y + W, Ad^*_g B + (Ad_g ∘ ad_W)^* A)`. -/
instance [FiniteDimensional ℝ EG] :
    MulAction (TangentLieGroup IG G)ᵐᵒᵖ (TrivTangentCotangent IB IG G P) where
  smul gw q :=
    { point := op (unop gw).grp • q.point
      ttcot := q.ttcot
      base_eq := q.base_eq.trans (principalProj_op_smul (unop gw).grp q.point).symm
      coad := AdDual (IG := IG) (unop gw).grp q.coad
      alg := Lie.adjointContinuousLinearMap (I := IG) (unop gw).grp⁻¹ q.alg + (unop gw).alg
      coadDot := AdDual (IG := IG) (unop gw).grp q.coadDot +
        adDual (IG := IG) (unop gw).alg (AdDual (IG := IG) (unop gw).grp q.coad) }
  one_smul q := by
    let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    rcases q with ⟨p, αdot, hbase, A, Y, Bdot⟩
    refine TrivTangentCotangent.ext (one_smul Gᵐᵒᵖ p) rfl (AdDual_one A) ?_ ?_
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [unop_one, TangentLieGroup.one_grp, TangentLieGroup.one_alg, inv_one,
        Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply, add_zero]
    · dsimp only [HSMul.hSMul, SMul.smul]
      ext Z
      simp only [unop_one, TangentLieGroup.one_grp, TangentLieGroup.one_alg, AdDual_one,
        add_apply, adDual_apply, zero_lie, map_zero, add_zero]
  mul_smul gw₁ gw₂ q := by
    let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    obtain ⟨⟨g₂, W₂⟩, rfl⟩ := MulOpposite.op_surjective gw₁
    obtain ⟨⟨g₁, W₁⟩, rfl⟩ := MulOpposite.op_surjective gw₂
    rcases q with ⟨p, αdot, hbase, A, Y, Bdot⟩
    refine TrivTangentCotangent.ext (mul_smul (op g₂) (op g₁) p) rfl (AdDual_mul g₁ g₂ A) ?_ ?_
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, TangentLieGroup.mul_grp, TangentLieGroup.mul_alg, mul_inv_rev,
        Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply, map_add, add_assoc]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, TangentLieGroup.mul_grp, TangentLieGroup.mul_alg]
      have hadd : AdDual (IG := IG) g₂
          (AdDual (IG := IG) g₁ Bdot + adDual (IG := IG) W₁ (AdDual (IG := IG) g₁ A)) =
          AdDual (IG := IG) (g₁ * g₂) Bdot +
            adDual (IG := IG) (Lie.adjointContinuousLinearMap (I := IG) g₂⁻¹ W₁)
              (AdDual (IG := IG) (g₁ * g₂) A) := by
        have hlin : AdDual (IG := IG) g₂
            (AdDual (IG := IG) g₁ Bdot + adDual (IG := IG) W₁ (AdDual (IG := IG) g₁ A)) =
            AdDual (IG := IG) g₂ (AdDual (IG := IG) g₁ Bdot) +
              AdDual (IG := IG) g₂ (adDual (IG := IG) W₁ (AdDual (IG := IG) g₁ A)) := by
          ext Z; simp only [add_apply, AdDual_apply]
        rw [hlin, ← AdDual_mul, AdDual_adDual, ← AdDual_mul]
      rw [hadd, add_assoc]
      congr 1
      rw [← AdDual_mul g₁ g₂ A]
      ext Z
      simp only [add_apply, adDual_apply, add_lie, map_add]

/-- `(G × 𝔤)`-invariant projection `T̃δ_{A^*(P)} : TrivTangentCotangent → TrivTangentDualAtiyah`
(`main.tex` L1016–1017). -/
@[expose] def trivTDeltaAStarP [FiniteDimensional ℝ EG]
    (q : TrivTangentCotangent IB IG G P) : TrivTangentDualAtiyah IB IG G P where
  ttcot := q.ttcot
  coad₁ := mkCoadjointAt q.point q.base_eq q.coad
  coad₂ := mkCoadjointAt q.point q.base_eq (q.coadDot - adDual (IG := IG) q.alg q.coad)

omit [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem trivTDeltaAStarP_op_smul [FiniteDimensional ℝ EG]
    (gw : TangentLieGroup IG G) (q : TrivTangentCotangent IB IG G P) :
    trivTDeltaAStarP (op gw • q) = trivTDeltaAStarP q := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  rcases gw with ⟨g, W⟩; rcases q with ⟨p, αdot, hbase, A, Y, Bdot⟩
  refine TrivTangentDualAtiyah.ext rfl (mkCoadjointAt_op_smul g p hbase A) ?_
  have hcoad : AdDual (IG := IG) g Bdot + adDual (IG := IG) W (AdDual (IG := IG) g A) -
      adDual (IG := IG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ Y + W)
        (AdDual (IG := IG) g A) =
      AdDual (IG := IG) g (Bdot - adDual (IG := IG) Y A) := by
    have hadd : adDual (IG := IG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ Y + W)
        (AdDual (IG := IG) g A) =
        adDual (IG := IG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ Y)
          (AdDual (IG := IG) g A) +
          adDual (IG := IG) W (AdDual (IG := IG) g A) := by
      ext Z; simp only [add_apply, adDual_apply, add_lie, map_add]
    rw [hadd, ← AdDual_adDual]
    ext Z; simp only [add_apply, sub_apply, AdDual_apply]; ring
  dsimp only [trivTDeltaAStarP, HSMul.hSMul, SMul.smul, unop_op]
  change mkCoadjointAt (op g • p) (hbase.trans (principalProj_op_smul g p).symm) _ =
    mkCoadjointAt p hbase _
  rw [hcoad, mkCoadjointAt_op_smul]

/-- Orbit bijection `μ_{TA^*(P)} : TrivTangentCotangent / (G × 𝔤) ≃ T(T^*B) ×_B ad^* P ×_B ad^* P`
with explicit inverse `j_{TA^*(P)}` (`main.tex` L1021–1029). -/
def muTAStarP [FiniteDimensional ℝ EG] :
    MulAction.orbitRel.Quotient (TangentLieGroup IG G)ᵐᵒᵖ (TrivTangentCotangent IB IG G P) ≃
      TrivTangentDualAtiyah IB IG G P where
  toFun q := Quotient.liftOn' q trivTDeltaAStarP fun _ y ⟨gw, h⟩ ↦ by
    obtain ⟨gw, rfl⟩ := MulOpposite.op_surjective gw
    exact h ▸ trivTDeltaAStarP_op_smul gw y
  invFun u :=
    let p₀ := baseRefPoint (G := G) (P := P) u.ttcot.1.1
    let hb := baseRefPoint_proj (G := G) (P := P) u.ttcot.1.1
    let A := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 u.coad₁
    let B' := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 u.coad₂
    Quotient.mk'' ⟨p₀, u.ttcot, hb, A, 0, B'⟩
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTDeltaAStarP]
    let p₀ := baseRefPoint (G := G) (P := P) x.ttcot.1.1
    have hb : x.ttcot.1.1 = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) x.ttcot.1.1
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := x.point)
      (hb.symm.trans x.base_eq)
    let A₀ := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2
      (mkCoadjointAt x.point x.base_eq x.coad)
    let B₀ := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2
      (mkCoadjointAt x.point x.base_eq (x.coadDot - adDual (IG := IG) x.alg x.coad))
    have hA₀ : mkCoadjointAt p₀ hb A₀ = mkCoadjointAt x.point x.base_eq x.coad :=
      Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 _
    have hB₀ : mkCoadjointAt p₀ hb B₀ =
        mkCoadjointAt x.point x.base_eq (x.coadDot - adDual (IG := IG) x.alg x.coad) :=
      Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 _
    have hcast_eq : ∀ (C : StrongDual ℝ (GroupLieAlgebra IG G)),
        mkCoadjointAt (op g • p₀) (hb.trans (principalProj_op_smul g p₀).symm) C =
          mkCoadjointAt x.point x.base_eq C := by
      intro C
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : x.ttcot.1.1 = principalProj G P p₁) (e₂ : x.ttcot.1.1 = principalProj G P p₂),
          mkCoadjointAt (IG := IG) p₁ e₁ C = mkCoadjointAt (IG := IG) p₂ e₂ C := by
        rintro p₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
      exact hgen _ _ hg (hb.trans (principalProj_op_smul g p₀).symm) x.base_eq
    have hA_eq : AdDual (IG := IG) g A₀ = x.coad := by
      apply (mkCoadjointAt_bijective (IG := IG) x.point x.base_eq).1
      rw [← hcast_eq, mkCoadjointAt_op_smul g p₀ hb A₀, hA₀]
    have hB_eq : AdDual (IG := IG) g B₀ = x.coadDot - adDual (IG := IG) x.alg x.coad := by
      apply (mkCoadjointAt_bijective (IG := IG) x.point x.base_eq).1
      rw [← hcast_eq, mkCoadjointAt_op_smul g p₀ hb B₀, hB₀]
    let x₀ : TrivTangentCotangent IB IG G P := ⟨p₀, x.ttcot, hb, A₀, 0, B₀⟩
    have hsmul : op (TangentLieGroup.mk (IG := IG) g x.alg) • x₀ = x := by
      refine TrivTangentCotangent.ext hg rfl hA_eq ?_ ?_
      · dsimp only [HSMul.hSMul, SMul.smul, unop_op, x₀]
        rw [map_zero, zero_add]
      · dsimp only [HSMul.hSMul, SMul.smul, unop_op, x₀]
        rw [hB_eq, hA_eq, sub_add_cancel]
    have hq1 : (Quotient.mk'' x₀ :
        MulAction.orbitRel.Quotient (TangentLieGroup IG G)ᵐᵒᵖ _) =
        Quotient.mk'' (op (TangentLieGroup.mk (IG := IG) g x.alg) • x₀) :=
      (MulAction.orbitRel.Quotient.quotient_smul_eq (g := op _)).symm
    change Quotient.mk'' x₀ = Quotient.mk'' x
    rw [hq1, hsmul]
  right_inv u := by
    let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    rcases u with ⟨αdot, c₁, c₂⟩
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTDeltaAStarP]
    let p₀ := baseRefPoint (G := G) (P := P) αdot.1.1
    have hb : αdot.1.1 = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) αdot.1.1
    have hc₁ := Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 c₁
    have hc₂ := Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 c₂
    have h0 : adDual (IG := IG) (0 : GroupLieAlgebra IG G)
        (Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 c₁) = 0 := by
      ext Z; simp only [adDual_apply, zero_lie, map_zero, zero_apply]
    refine TrivTangentDualAtiyah.ext rfl hc₁ ?_
    change mkCoadjointAt p₀ hb (_ - adDual (0 : GroupLieAlgebra IG G) _) = c₂
    rw [h0, sub_zero]
    exact hc₂

end Common

end BaseVars

end Papers.arxiv_2401_01700

end
