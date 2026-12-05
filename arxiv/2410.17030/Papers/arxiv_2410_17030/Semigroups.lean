module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkursun-Ozcan,
   Svetlana Gorokhova, "Collective order boundedness of sets of operators between ordered vector
   spaces", arXiv:2410.17030 (v1), https://arxiv.org/abs/2410.17030v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17030.NormBoundedness
public import PaperLib.Analysis.Semigroups.EberleinErgodic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import PaperLib.Analysis.Normed.WeakCompactnessCriterion
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Applications of Collective Order Boundedness to Commutative Operator Semigroups

This module formalizes the beginning of Section 3 (`Proposition 3.1` and `Theorem 3.2`) of
`arXiv:2410.17030v1`: commutative operator semigroups, collective (weak) compactness above a
(weakly) compact operator in a collectively order to norm bounded commutative semigroup, and
strong convergence of the Eberlein ergodic net over the strong operator topology closure
`sotClosure (convexHull ℝ 𝒢)` for collectively almost order bounded commutative semigroups on
ordered Banach spaces with weakly compact order intervals. All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsCommOpSemigroup`, `IsCollCompact`, `IsCollWeaklyCompact`: commutative operator semigroups
  and collectively (weakly) compact operator families.
- `sotClosure`, `subset_sotClosure`, `sotClosure_mono`, `closure_subset_sotClosure`: strong
  operator topology (pointwise convergence `X →Lₚₜ[ℝ] Y`) closure of operator sets and its basic
  inclusion properties.
- `isCollCompact_above_convexHull_of_isCollOrderToNormBounded`,
  `isCollCompact_above_of_isCollOrderToNormBounded`,
  `isCollWeaklyCompact_above_convexHull_of_isCollOrderToNormBounded`,
  `isCollWeaklyCompact_above_of_isCollOrderToNormBounded`: collective (weak) compactness of the
  upper section `{S | S ⪰ S₀}` in `convexHull ℝ 𝒢` and `𝒢` when `S₀ ∈ 𝒢` is (weakly) compact.
- `isBoundedCommConvexOpSemigroup_sotClosure_convexHull_of_isCollAlmostOrderBounded`,
  `isBoundedCommConvexOpSemigroup_closure_convexHull_of_isCollAlmostOrderBounded`,
  `isBoundedCommConvexOpSemigroup_convexHull_of_isCollAlmostOrderBounded`: boundedness of
  `sotClosure (convexHull ℝ 𝒢)`, `closure (convexHull ℝ 𝒢)`, and `convexHull ℝ 𝒢`, together with
  relative weak compactness of their orbits.
- `exists_eberleinProj_of_isCollAlmostOrderBounded`: strong convergence of the Eberlein net
  `(S)_{S ∈ sotClosure (convexHull ℝ 𝒢)}` to a bounded linear ergodic projection `P` belonging to
  `sotClosure (convexHull ℝ 𝒢)` with range `{x | ∀ G ∈ 𝒢, G x = x}`.

## Source correspondence

- `Section 3` (`arXiv:2410.17030v1`, lines 438–455): `IsCommOpSemigroup`, `IsCollCompact`,
  `IsCollWeaklyCompact`.
- `Proposition 3.1` (`arXiv:2410.17030v1`, lines 449–466):
  `isCollCompact_above_convexHull_of_isCollOrderToNormBounded`,
  `isCollCompact_above_of_isCollOrderToNormBounded`,
  `isCollWeaklyCompact_above_convexHull_of_isCollOrderToNormBounded`,
  `isCollWeaklyCompact_above_of_isCollOrderToNormBounded`.
- `Theorem 3.2` (`arXiv:2410.17030v1`, lines 468–485):
  `isBoundedCommConvexOpSemigroup_sotClosure_convexHull_of_isCollAlmostOrderBounded`,
  `isBoundedCommConvexOpSemigroup_closure_convexHull_of_isCollAlmostOrderBounded`,
  `exists_eberleinProj_of_isCollAlmostOrderBounded`.
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2410_17030

/-! ### Commutative Operator Semigroups and Collective (Weak) Compactness -/

section Definitions

/-- A set `𝒢 : Set (X →L[ℝ] X)` of continuous linear operators on a real normed space `X` is a
*commutative operator semigroup* if it is nonempty, closed under operator composition, and
pairwise commuting. -/
def IsCommOpSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒢 : Set (X →L[ℝ] X)) : Prop :=
  𝒢.Nonempty ∧ (∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T ∈ 𝒢) ∧ (∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T = T.comp S)

theorem isCommOpSemigroup_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒢 : Set (X →L[ℝ] X)) :
    IsCommOpSemigroup 𝒢 =
      (𝒢.Nonempty ∧ (∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T ∈ 𝒢) ∧
        (∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T = T.comp S)) := by
  simp [IsCommOpSemigroup]

@[simp, grind =]
theorem isCommOpSemigroup_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒢 : Set (X →L[ℝ] X)) :
    IsCommOpSemigroup 𝒢 ↔
      𝒢.Nonempty ∧ (∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T ∈ 𝒢) ∧
        (∀ S ∈ 𝒢, ∀ T ∈ 𝒢, S.comp T = T.comp S) := by
  simp [IsCommOpSemigroup]

/-- A set `𝒯 : Set (X →L[ℝ] Y)` of continuous linear operators between real normed spaces is
*collectively compact* if `⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1` has compact norm closure
in `Y`. -/
def IsCollCompact {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) : Prop :=
  IsCompact (closure (⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1))

theorem isCollCompact_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollCompact 𝒯 =
      IsCompact (closure (⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1)) := by
  simp [IsCollCompact]

@[simp, grind =]
theorem isCollCompact_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollCompact 𝒯 ↔
      IsCompact (closure (⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1)) := by
  simp [IsCollCompact]

/-- A set `𝒯 : Set (X →L[ℝ] Y)` of continuous linear operators between real normed spaces is
*collectively weakly compact* if `⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1` has compact closure
in `WeakSpace ℝ Y`. -/
def IsCollWeaklyCompact {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) : Prop :=
  IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1)))

theorem isCollWeaklyCompact_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollWeaklyCompact 𝒯 =
      IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1))) := by
  simp [IsCollWeaklyCompact]

@[simp, grind =]
theorem isCollWeaklyCompact_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollWeaklyCompact 𝒯 ↔
      IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1))) := by
  simp [IsCollWeaklyCompact]

/-- The closure of a set `𝒮 : Set (X →L[ℝ] Y)` in the strong operator topology
(the topology of pointwise convergence `X →Lₚₜ[ℝ] Y`). -/
@[expose] noncomputable def sotClosure {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒮 : Set (X →L[ℝ] Y)) : Set (X →L[ℝ] Y) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y ⁻¹'
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y '' 𝒮)

/-- Every set `𝒮 : Set (X →L[ℝ] Y)` is contained in its strong operator topology closure
`sotClosure 𝒮`. -/
theorem subset_sotClosure {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒮 : Set (X →L[ℝ] Y)) :
    𝒮 ⊆ sotClosure 𝒮 := fun S hS ↦
  let φ := ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y
  (subset_closure : (φ '' 𝒮 : Set (X →Lₚₜ[ℝ] Y)) ⊆ closure (φ '' 𝒮)) ⟨S, hS, rfl⟩

/-- The strong operator topology closure `sotClosure` is monotone with respect to set
inclusion. -/
theorem sotClosure_mono {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒮 𝒯 : Set (X →L[ℝ] Y)} (h : 𝒮 ⊆ 𝒯) :
    sotClosure 𝒮 ⊆ sotClosure 𝒯 :=
  Set.preimage_mono (closure_mono (Set.image_mono h))

/-- The operator-norm closure of `𝒮 : Set (X →L[ℝ] Y)` is contained in its strong operator
topology closure `sotClosure 𝒮`. -/
theorem closure_subset_sotClosure {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒮 : Set (X →L[ℝ] Y)) :
    closure 𝒮 ⊆ sotClosure 𝒮 := fun S hS ↦
  image_closure_subset_closure_image
    (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y).continuous ⟨S, hS, rfl⟩

end Definitions

/-! ### Internal Weak-Boundedness and Semigroup Closure Helpers -/

section Helpers

/-- Every weakly compact subset of a real normed space is norm-bounded. -/
private lemma isBounded_of_isCompact_toWeakSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set X} (hW : IsCompact (toWeakSpace ℝ X '' W)) :
    Bornology.IsBounded W := by
  refine isBounded_iff_forall_norm_le.mpr ?_
  let J := NormedSpace.inclusionInDoubleDualLi ℝ (E := X)
  have hpt : ∀ f : StrongDual ℝ X, ∃ C : ℝ, ∀ w : W, ‖J w.1 f‖ ≤ C := fun f ↦ by
    have hev : Continuous (fun z : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ X).flip f
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hW.image hev).isBounded
    refine ⟨C, fun w ↦ ?_⟩
    have hmem : f ((toWeakSpace ℝ X).symm (toWeakSpace ℝ X w.1)) ∈
        (fun z : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm z)) '' (toWeakSpace ℝ X '' W) :=
      ⟨toWeakSpace ℝ X w.1, ⟨w.1, w.2, rfl⟩, rfl⟩
    rw [LinearEquiv.symm_apply_apply] at hmem
    have hJw : J w.1 f = f w.1 := rfl
    rw [hJw]
    exact hC _ hmem
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun w : W ↦ J w.1) hpt
  exact ⟨C, fun x hx ↦ by
    simpa [J] using (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map x ▸ hC ⟨x, hx⟩⟩

/-- If order intervals in `Y` are weakly compact, then every collectively almost order bounded
set of linear operators into `Y` is collectively order to norm bounded. -/
private lemma isCollOrderToNormBounded_of_isCollAlmostOrderBounded_of_isCompact_Icc
    {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
    (hIcc : ∀ u v : Y, IsCompact (toWeakSpace ℝ Y '' Set.Icc u v))
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollAlmostOrderBounded 𝒯) :
    IsCollOrderToNormBounded 𝒯 := fun a b ↦ by
  obtain ⟨u, v, huv⟩ := h𝒯 a b 1 zero_lt_one
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_of_isCompact_toWeakSpace (hIcc u v))
  refine isBounded_iff_forall_norm_le.mpr ⟨C + 1, fun w hw ↦ ?_⟩
  simp only [Set.mem_iUnion, Set.mem_image] at hw
  obtain ⟨T, hT, x, hx, rfl⟩ := hw
  obtain ⟨y, hy, z, hz, hTx⟩ := huv T hT x hx
  rw [hTx, one_smul]
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  calc ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le y z
    _ ≤ C + 1 := add_le_add (hC y hy) hz

/-- The norm closure of a bounded commutative convex operator semigroup is again a bounded
commutative convex operator semigroup. -/
private lemma isBoundedCommConvexOpSemigroup_closure
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {𝒮 : Set (X →L[ℝ] X)} (h𝒮 : OperatorSemigroups.IsBoundedCommConvexOpSemigroup 𝒮) :
    OperatorSemigroups.IsBoundedCommConvexOpSemigroup (closure 𝒮) := by
  have hleft_mul : ∀ S ∈ 𝒮, ∀ T ∈ closure 𝒮, S.comp T ∈ closure 𝒮 := fun S hS T hT ↦ by
    have himg : (fun U : X →L[ℝ] X ↦ S.comp U) '' 𝒮 ⊆ closure 𝒮 := by
      rintro _ ⟨U, hU, rfl⟩; exact subset_closure (h𝒮.mul_mem hS hU)
    exact closure_minimal himg isClosed_closure
      (image_closure_subset_closure_image (ContinuousLinearMap.compL ℝ X X X S).continuous
        ⟨T, hT, rfl⟩)
  have hmul : ∀ S ∈ closure 𝒮, ∀ T ∈ closure 𝒮, S.comp T ∈ closure 𝒮 := fun S hS T hT ↦ by
    have himg : (fun U : X →L[ℝ] X ↦ U.comp T) '' 𝒮 ⊆ closure 𝒮 := by
      rintro _ ⟨U, hU, rfl⟩; exact hleft_mul U hU T hT
    exact closure_minimal himg isClosed_closure
      (image_closure_subset_closure_image
        ((ContinuousLinearMap.compL ℝ X X X).flip T).continuous ⟨S, hS, rfl⟩)
  have hleft_comm : ∀ S ∈ 𝒮, ∀ T ∈ closure 𝒮, S.comp T = T.comp S := fun S hS T hT ↦
    closure_minimal (s := 𝒮) (t := {U : X →L[ℝ] X | S.comp U = U.comp S})
      (fun U hU ↦ h𝒮.comm hS hU)
      (isClosed_eq (ContinuousLinearMap.compL ℝ X X X S).continuous
        ((ContinuousLinearMap.compL ℝ X X X).flip S).continuous) hT
  have hcomm : ∀ S ∈ closure 𝒮, ∀ T ∈ closure 𝒮, S.comp T = T.comp S := fun S hS T hT ↦
    closure_minimal (s := 𝒮) (t := {U : X →L[ℝ] X | U.comp T = T.comp U})
      (fun U hU ↦ hleft_comm U hU T hT)
      (isClosed_eq ((ContinuousLinearMap.compL ℝ X X X).flip T).continuous
        (ContinuousLinearMap.compL ℝ X X X T).continuous) hS
  obtain ⟨M, hM, hMbdd⟩ := h𝒮.bounded
  have hbdd : ∀ S ∈ closure 𝒮, ‖S‖ ≤ M := fun S hS ↦
    mem_closedBall_zero_iff.mp (closure_minimal
      (fun U hU ↦ mem_closedBall_zero_iff.mpr (hMbdd U hU))
      (Metric.isClosed_closedBall (x := (0 : X →L[ℝ] X)) (ε := M)) hS)
  rw [OperatorSemigroups.isBoundedCommConvexOpSemigroup_def]
  exact ⟨h𝒮.nonempty.mono subset_closure, h𝒮.convex.closure, hmul, hcomm, M, hM, hbdd⟩

/-- The strong operator topology closure of a bounded commutative convex operator semigroup is
again a bounded commutative convex operator semigroup. -/
private lemma isBoundedCommConvexOpSemigroup_sotClosure
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {𝒮 : Set (X →L[ℝ] X)} (h𝒮 : OperatorSemigroups.IsBoundedCommConvexOpSemigroup 𝒮) :
    OperatorSemigroups.IsBoundedCommConvexOpSemigroup (sotClosure 𝒮) := by
  let φ := ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X X
  let _ : ContinuousSMul ℝ (X →Lₚₜ[ℝ] X) :=
    UniformConvergenceCLM.continuousSMul (RingHom.id ℝ) X {s : Set X | s.Finite}
      (fun _ hs ↦ hs.isVonNBounded)
  have hconv : Convex ℝ (sotClosure 𝒮) :=
    (h𝒮.convex.linear_image φ.toLinearMap).closure.linear_preimage φ.toLinearMap
  have hleft_mul : ∀ S ∈ 𝒮, ∀ T ∈ sotClosure 𝒮, S.comp T ∈ sotClosure 𝒮 := fun S hS T hT ↦ by
    let postS : (X →Lₚₜ[ℝ] X) →L[ℝ] (X →Lₚₜ[ℝ] X) := PointwiseConvergenceCLM.postcomp X S
    have himg : postS '' (φ '' 𝒮) ⊆ closure (φ '' 𝒮) := by
      rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      exact subset_closure ⟨S.comp U, h𝒮.mul_mem hS hU, rfl⟩
    exact closure_minimal himg isClosed_closure
      (image_closure_subset_closure_image postS.continuous ⟨φ T, hT, rfl⟩)
  have hmul : ∀ S ∈ sotClosure 𝒮, ∀ T ∈ sotClosure 𝒮, S.comp T ∈ sotClosure 𝒮 :=
    fun S hS T hT ↦ by
      let preT : (X →Lₚₜ[ℝ] X) →L[ℝ] (X →Lₚₜ[ℝ] X) := PointwiseConvergenceCLM.precomp X T
      have himg : preT '' (φ '' 𝒮) ⊆ closure (φ '' 𝒮) := by
        rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩
        exact hleft_mul U hU T hT
      exact closure_minimal himg isClosed_closure
        (image_closure_subset_closure_image preT.continuous ⟨φ S, hS, rfl⟩)
  have hleft_comm : ∀ S ∈ 𝒮, ∀ T ∈ sotClosure 𝒮, S.comp T = T.comp S := fun S hS T hT ↦ by
    let postS : (X →Lₚₜ[ℝ] X) →L[ℝ] (X →Lₚₜ[ℝ] X) := PointwiseConvergenceCLM.postcomp X S
    let preS : (X →Lₚₜ[ℝ] X) →L[ℝ] (X →Lₚₜ[ℝ] X) := PointwiseConvergenceCLM.precomp X S
    have heq : postS (φ T) = preS (φ T) :=
      closure_minimal (s := φ '' 𝒮) (t := {V : X →Lₚₜ[ℝ] X | postS V = preS V})
        (by
          rintro _ ⟨U, hU, rfl⟩
          exact congrArg φ (h𝒮.comm hS hU))
        (isClosed_eq postS.continuous preS.continuous) hT
    ext x
    exact DFunLike.congr_fun heq x
  have hcomm : ∀ S ∈ sotClosure 𝒮, ∀ T ∈ sotClosure 𝒮, S.comp T = T.comp S :=
    fun S hS T hT ↦ by
      let preT : (X →Lₚₜ[ℝ] X) →L[ℝ] (X →Lₚₜ[ℝ] X) := PointwiseConvergenceCLM.precomp X T
      let postT : (X →Lₚₜ[ℝ] X) →L[ℝ] (X →Lₚₜ[ℝ] X) := PointwiseConvergenceCLM.postcomp X T
      have heq : preT (φ S) = postT (φ S) :=
        closure_minimal (s := φ '' 𝒮) (t := {V : X →Lₚₜ[ℝ] X | preT V = postT V})
          (by
            rintro _ ⟨U, hU, rfl⟩
            exact congrArg φ (hleft_comm U hU T hT))
          (isClosed_eq preT.continuous postT.continuous) hS
      ext x
      exact DFunLike.congr_fun heq x
  obtain ⟨M, hM, hMbdd⟩ := h𝒮.bounded
  have hbdd : ∀ S ∈ sotClosure 𝒮, ‖S‖ ≤ M := fun S hS ↦ by
    refine ContinuousLinearMap.opNorm_le_bound S hM fun x ↦ ?_
    have hclosed_x : IsClosed {V : X →Lₚₜ[ℝ] X | ‖V x‖ ≤ M * ‖x‖} :=
      isClosed_le (continuous_eval_const x).norm continuous_const
    have hsub_x : φ '' 𝒮 ⊆ {V : X →Lₚₜ[ℝ] X | ‖V x‖ ≤ M * ‖x‖} := by
      rintro _ ⟨U, hU, rfl⟩
      exact (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right (hMbdd U hU) (norm_nonneg x))
    exact closure_minimal hsub_x hclosed_x hS
  rw [OperatorSemigroups.isBoundedCommConvexOpSemigroup_def]
  exact ⟨h𝒮.nonempty.mono (subset_sotClosure 𝒮), hconv, hmul, hcomm, M, hM, hbdd⟩

/-- Evaluating operators in `convexHull ℝ (Set.range f)` at a vector `z` yields the convex hull
of `{f i z | i : ι}`. -/
theorem eval_convexHull_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (f : ι → E →L[ℝ] E) (z : E) :
    {y : E | ∃ S ∈ convexHull ℝ (Set.range f), S z = y} =
      convexHull ℝ {y : E | ∃ i : ι, f i z = y} := by
  let ev : (E →L[ℝ] E) →ₗ[ℝ] E :=
    { toFun := fun S ↦ S z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h1 : ev '' Set.range f = {y : E | ∃ i : ι, f i z = y} := by ext y; simp [ev]
  change ev '' convexHull ℝ (Set.range f) = _
  rw [LinearMap.image_convexHull, h1]

end Helpers

/-! ### Collective (Weak) Compactness Above a (Weakly) Compact Operator -/

section Proposition31

/-- Let `𝒢` be a collectively order to norm bounded commutative operator semigroup on an ordered
Banach space `X` with a closed generating cone, containing a compact operator `S₀`. Then
`{S ∈ convexHull ℝ 𝒢 | S ⪰ S₀}` is collectively compact. -/
theorem isCollCompact_above_convexHull_of_isCollOrderToNormBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (honb : IsCollOrderToNormBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢))
    {S₀ : X →L[ℝ] X} (hS₀_mem : S₀ ∈ 𝒢)
    (hS₀_comp : IsCompact (closure (S₀ '' Metric.closedBall (0 : X) 1))) :
    IsCollCompact
      {S ∈ convexHull ℝ 𝒢 | OperatorSemigroups.opSemigroupDivLe (convexHull ℝ 𝒢) S₀ S} := by
  obtain ⟨M, hMbdd⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_clm_of_isCollOrderToNormBounded hclosed hgen honb)
  let M₁ : ℝ := max M 1
  have hM₁_ge_one : 1 ≤ M₁ := le_max_right M 1
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge_one
  have hconv := OperatorSemigroups.isBoundedCommConvexOpSemigroup_convexHull
    h𝒢.1 h𝒢.2.1 h𝒢.2.2 hM₁_pos.le
    (fun S hS ↦ (hMbdd S hS).trans (le_max_left M 1))
  have hconv_bdd : ∀ S ∈ convexHull ℝ 𝒢, ‖S‖ ≤ M₁ := fun S hS ↦
    mem_closedBall_zero_iff.mp (convexHull_min
      (fun U hU ↦ mem_closedBall_zero_iff.mpr ((hMbdd U hU).trans (le_max_left M 1)))
      (convex_closedBall (0 : X →L[ℝ] X) M₁) hS)
  have hsub :
      (⋃ S ∈ {S ∈ convexHull ℝ 𝒢 |
          OperatorSemigroups.opSemigroupDivLe (convexHull ℝ 𝒢) S₀ S},
        S '' Metric.closedBall (0 : X) 1) ⊆
      (fun z : X ↦ M₁ • z) '' closure (S₀ '' Metric.closedBall (0 : X) 1) := by
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_image] at hw
    obtain ⟨S, hST, x, hx, rfl⟩ := hw
    obtain ⟨_, hdiv⟩ := hST
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [OperatorSemigroups.opSemigroupDivLe_def] at hdiv
    rcases hdiv with rfl | ⟨R, hR, rfl⟩
    · refine ⟨S₀ (M₁⁻¹ • x), subset_closure ⟨M₁⁻¹ • x, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hM₁_pos.le)]
        calc M₁⁻¹ * ‖x‖ ≤ 1 * 1 :=
              mul_le_mul (inv_le_one_of_one_le₀ hM₁_ge_one) hx (norm_nonneg x) zero_le_one
          _ = 1 := one_mul 1
      · dsimp only
        rw [map_smul, smul_smul, mul_inv_cancel₀ hM₁_pos.ne', one_smul]
    · have hcomm : R.comp S₀ = S₀.comp R :=
        hconv.comm hR (subset_convexHull ℝ 𝒢 hS₀_mem)
      rw [hcomm, ContinuousLinearMap.comp_apply]
      refine ⟨S₀ (M₁⁻¹ • R x), subset_closure ⟨M₁⁻¹ • R x, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hM₁_pos.le)]
        have hRx : ‖R x‖ ≤ M₁ := by
          calc ‖R x‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
            _ ≤ M₁ * 1 := mul_le_mul (hconv_bdd R hR) hx (norm_nonneg x) hM₁_pos.le
            _ = M₁ := mul_one M₁
        calc M₁⁻¹ * ‖R x‖ ≤ M₁⁻¹ * M₁ := mul_le_mul_of_nonneg_left hRx (inv_nonneg.mpr hM₁_pos.le)
          _ = 1 := inv_mul_cancel₀ hM₁_pos.ne'
      · dsimp only
        rw [map_smul, smul_smul, mul_inv_cancel₀ hM₁_pos.ne', one_smul]
  have hK : IsCompact ((fun z : X ↦ M₁ • z) '' closure (S₀ '' Metric.closedBall (0 : X) 1)) :=
    hS₀_comp.image (continuous_const_smul M₁)
  exact IsCompact.of_isClosed_subset hK isClosed_closure (closure_minimal hsub hK.isClosed)

/-- Under the hypotheses of `isCollCompact_above_convexHull_of_isCollOrderToNormBounded`,
`{S ∈ 𝒢 | S ⪰ S₀}` is collectively compact. -/
theorem isCollCompact_above_of_isCollOrderToNormBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (honb : IsCollOrderToNormBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢))
    {S₀ : X →L[ℝ] X} (hS₀_mem : S₀ ∈ 𝒢)
    (hS₀_comp : IsCompact (closure (S₀ '' Metric.closedBall (0 : X) 1))) :
    IsCollCompact {S ∈ 𝒢 | OperatorSemigroups.opSemigroupDivLe 𝒢 S₀ S} := by
  have hbig := isCollCompact_above_convexHull_of_isCollOrderToNormBounded
    hclosed hgen h𝒢 honb hS₀_mem hS₀_comp
  have hsub :
      (⋃ S ∈ {S ∈ 𝒢 | OperatorSemigroups.opSemigroupDivLe 𝒢 S₀ S},
        S '' Metric.closedBall (0 : X) 1) ⊆
      (⋃ S ∈ {S ∈ convexHull ℝ 𝒢 |
          OperatorSemigroups.opSemigroupDivLe (convexHull ℝ 𝒢) S₀ S},
        S '' Metric.closedBall (0 : X) 1) := by
    refine Set.biUnion_subset_biUnion_left fun S ⟨hS𝒢, hdiv⟩ ↦ ⟨subset_convexHull ℝ 𝒢 hS𝒢, ?_⟩
    rw [OperatorSemigroups.opSemigroupDivLe_def] at hdiv ⊢
    rcases hdiv with rfl | ⟨R, hR, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨R, subset_convexHull ℝ 𝒢 hR, rfl⟩
  exact IsCompact.of_isClosed_subset hbig isClosed_closure (closure_mono hsub)

/-- Let `𝒢` be a collectively order to norm bounded commutative operator semigroup on an ordered
Banach space `X` with a closed generating cone, containing a weakly compact operator `S₀`. Then
`{S ∈ convexHull ℝ 𝒢 | S ⪰ S₀}` is collectively weakly compact. -/
theorem isCollWeaklyCompact_above_convexHull_of_isCollOrderToNormBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (honb : IsCollOrderToNormBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢))
    {S₀ : X →L[ℝ] X} (hS₀_mem : S₀ ∈ 𝒢)
    (hS₀_wcomp : IsCompact (closure (toWeakSpace ℝ X '' (S₀ '' Metric.closedBall (0 : X) 1)))) :
    IsCollWeaklyCompact
      {S ∈ convexHull ℝ 𝒢 | OperatorSemigroups.opSemigroupDivLe (convexHull ℝ 𝒢) S₀ S} := by
  obtain ⟨M, hMbdd⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_clm_of_isCollOrderToNormBounded hclosed hgen honb)
  let M₁ : ℝ := max M 1
  have hM₁_ge_one : 1 ≤ M₁ := le_max_right M 1
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge_one
  have hconv := OperatorSemigroups.isBoundedCommConvexOpSemigroup_convexHull
    h𝒢.1 h𝒢.2.1 h𝒢.2.2 hM₁_pos.le
    (fun S hS ↦ (hMbdd S hS).trans (le_max_left M 1))
  have hconv_bdd : ∀ S ∈ convexHull ℝ 𝒢, ‖S‖ ≤ M₁ := fun S hS ↦
    mem_closedBall_zero_iff.mp (convexHull_min
      (fun U hU ↦ mem_closedBall_zero_iff.mpr ((hMbdd U hU).trans (le_max_left M 1)))
      (convex_closedBall (0 : X →L[ℝ] X) M₁) hS)
  have hsub :
      toWeakSpace ℝ X '' (⋃ S ∈ {S ∈ convexHull ℝ 𝒢 |
          OperatorSemigroups.opSemigroupDivLe (convexHull ℝ 𝒢) S₀ S},
        S '' Metric.closedBall (0 : X) 1) ⊆
      (fun w : WeakSpace ℝ X ↦ M₁ • w) ''
        closure (toWeakSpace ℝ X '' (S₀ '' Metric.closedBall (0 : X) 1)) := by
    intro w hw
    simp only [Set.mem_image, Set.mem_iUnion] at hw
    obtain ⟨_, ⟨S, hST, x, hx, rfl⟩, rfl⟩ := hw
    obtain ⟨_, hdiv⟩ := hST
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [OperatorSemigroups.opSemigroupDivLe_def] at hdiv
    rcases hdiv with rfl | ⟨R, hR, rfl⟩
    · refine ⟨toWeakSpace ℝ X (S₀ (M₁⁻¹ • x)),
        subset_closure ⟨S₀ (M₁⁻¹ • x), ⟨M₁⁻¹ • x, ?_, rfl⟩, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hM₁_pos.le)]
        calc M₁⁻¹ * ‖x‖ ≤ 1 * 1 :=
              mul_le_mul (inv_le_one_of_one_le₀ hM₁_ge_one) hx (norm_nonneg x) zero_le_one
          _ = 1 := one_mul 1
      · dsimp only
        rw [map_smul S₀, map_smul (toWeakSpace ℝ X), smul_smul, mul_inv_cancel₀ hM₁_pos.ne',
          one_smul]
    · have hcomm : R.comp S₀ = S₀.comp R :=
        hconv.comm hR (subset_convexHull ℝ 𝒢 hS₀_mem)
      rw [hcomm, ContinuousLinearMap.comp_apply]
      refine ⟨toWeakSpace ℝ X (S₀ (M₁⁻¹ • R x)),
        subset_closure ⟨S₀ (M₁⁻¹ • R x), ⟨M₁⁻¹ • R x, ?_, rfl⟩, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hM₁_pos.le)]
        have hRx : ‖R x‖ ≤ M₁ := by
          calc ‖R x‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
            _ ≤ M₁ * 1 := mul_le_mul (hconv_bdd R hR) hx (norm_nonneg x) hM₁_pos.le
            _ = M₁ := mul_one M₁
        calc M₁⁻¹ * ‖R x‖ ≤ M₁⁻¹ * M₁ := mul_le_mul_of_nonneg_left hRx (inv_nonneg.mpr hM₁_pos.le)
          _ = 1 := inv_mul_cancel₀ hM₁_pos.ne'
      · dsimp only
        rw [map_smul S₀, map_smul (toWeakSpace ℝ X), smul_smul, mul_inv_cancel₀ hM₁_pos.ne',
          one_smul]
  have hK : IsCompact ((fun w : WeakSpace ℝ X ↦ M₁ • w) ''
      closure (toWeakSpace ℝ X '' (S₀ '' Metric.closedBall (0 : X) 1))) :=
    hS₀_wcomp.image (continuous_const_smul M₁)
  exact IsCompact.of_isClosed_subset hK isClosed_closure (closure_minimal hsub hK.isClosed)

/-- Under the hypotheses of `isCollWeaklyCompact_above_convexHull_of_isCollOrderToNormBounded`,
`{S ∈ 𝒢 | S ⪰ S₀}` is collectively weakly compact. -/
theorem isCollWeaklyCompact_above_of_isCollOrderToNormBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (honb : IsCollOrderToNormBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢))
    {S₀ : X →L[ℝ] X} (hS₀_mem : S₀ ∈ 𝒢)
    (hS₀_wcomp : IsCompact (closure (toWeakSpace ℝ X '' (S₀ '' Metric.closedBall (0 : X) 1)))) :
    IsCollWeaklyCompact {S ∈ 𝒢 | OperatorSemigroups.opSemigroupDivLe 𝒢 S₀ S} := by
  have hbig := isCollWeaklyCompact_above_convexHull_of_isCollOrderToNormBounded
    hclosed hgen h𝒢 honb hS₀_mem hS₀_wcomp
  have hsub :
      toWeakSpace ℝ X '' (⋃ S ∈ {S ∈ 𝒢 | OperatorSemigroups.opSemigroupDivLe 𝒢 S₀ S},
        S '' Metric.closedBall (0 : X) 1) ⊆
      toWeakSpace ℝ X '' (⋃ S ∈ {S ∈ convexHull ℝ 𝒢 |
          OperatorSemigroups.opSemigroupDivLe (convexHull ℝ 𝒢) S₀ S},
        S '' Metric.closedBall (0 : X) 1) := by
    refine Set.image_mono (Set.biUnion_subset_biUnion_left fun S ⟨hS𝒢, hdiv⟩ ↦
      ⟨subset_convexHull ℝ 𝒢 hS𝒢, ?_⟩)
    rw [OperatorSemigroups.opSemigroupDivLe_def] at hdiv ⊢
    rcases hdiv with rfl | ⟨R, hR, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨R, subset_convexHull ℝ 𝒢 hR, rfl⟩
  exact IsCompact.of_isClosed_subset hbig isClosed_closure (closure_mono hsub)

end Proposition31

/-! ### Strong Convergence of Collectively Almost Order Bounded Semigroups -/

section Theorem32

/-- For any vector `x : X`, the convex-hull orbit `{S x | S ∈ convexHull ℝ 𝒢}` lies inside a
weakly compact set `W ⊆ X`. -/
private lemma exists_isCompact_toWeakSpace_cover_convexHull
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    {𝒢 : Set (X →L[ℝ] X)}
    (haob : IsCollAlmostOrderBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢))
    (x : X) :
    ∃ W : Set X, IsCompact (toWeakSpace ℝ X '' W) ∧ ∀ S ∈ convexHull ℝ 𝒢, S x ∈ W := by
  have honb := isCollOrderToNormBounded_of_isCollAlmostOrderBounded_of_isCompact_Icc hIcc haob
  have horb_nonneg : ∀ z : X, 0 ≤ z →
      IsCompact (toWeakSpace ℝ X '' closure (convexHull ℝ (⋃ S ∈ 𝒢, S '' Set.Icc (-z) z))) := by
    intro z _
    let A : Set X := ⋃ S ∈ 𝒢, S '' Set.Icc (-z) z
    have hA_bdd : Bornology.IsBounded A := by
      have heq : A = ⋃ T ∈ ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢),
          T '' Set.Icc (-z) z := by
        ext w; simp [A]
      rw [heq]; exact honb (-z) z
    refine hA_bdd.isCompact_toWeakSpace_closure_convexHull_of_forall_subset_add_ball fun ε hε ↦ ?_
    obtain ⟨u, v, huv⟩ := haob (-z) z ε hε
    refine ⟨Set.Icc u v, convex_Icc u v, hIcc u v, ?_⟩
    intro w hw
    dsimp only [A] at hw
    simp only [Set.mem_iUnion, Set.mem_image] at hw
    obtain ⟨S, hS, u', hu', rfl⟩ := hw
    obtain ⟨y, hy, e, he, hSw⟩ := huv (S : X →ₗ[ℝ] X) ⟨S, hS, rfl⟩ u' hu'
    exact Set.mem_add.mpr ⟨y, hy, ε • e, Set.smul_mem_smul_set he, hSw.symm⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, rfl⟩ := hgen x
  let C₁ : Set X := closure (convexHull ℝ (⋃ S ∈ 𝒢, S '' Set.Icc (-x₁) x₁))
  let C₂ : Set X := closure (convexHull ℝ (⋃ S ∈ 𝒢, S '' Set.Icc (-x₂) x₂))
  have hC₁_comp : IsCompact (toWeakSpace ℝ X '' C₁) := horb_nonneg x₁ hx₁
  have hC₂_comp : IsCompact (toWeakSpace ℝ X '' C₂) := horb_nonneg x₂ hx₂
  have hdiff_comp : IsCompact (toWeakSpace ℝ X '' (C₁ - C₂)) := by
    have himg : toWeakSpace ℝ X '' (C₁ - C₂) =
        (fun p : WeakSpace ℝ X × WeakSpace ℝ X ↦ p.1 - p.2) ''
          ((toWeakSpace ℝ X '' C₁) ×ˢ (toWeakSpace ℝ X '' C₂)) := by
      ext w
      simp only [Set.mem_image, Set.mem_sub, Set.mem_prod]
      constructor
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨(toWeakSpace ℝ X a, toWeakSpace ℝ X b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩,
          (map_sub (toWeakSpace ℝ X) a b).symm⟩
      · rintro ⟨⟨wa, wb⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, map_sub (toWeakSpace ℝ X) a b⟩
    rw [himg]
    exact (hC₁_comp.prod hC₂_comp).image (continuous_fst.sub continuous_snd)
  have hdiff_conv : Convex ℝ (C₁ - C₂) :=
    ((convex_convexHull ℝ _).closure).sub ((convex_convexHull ℝ _).closure)
  have h𝒢_mem : ∀ G ∈ 𝒢, G (x₁ - x₂) ∈ C₁ - C₂ := fun G hG ↦ by
    rw [map_sub]
    refine Set.sub_mem_sub ?_ ?_
    · exact subset_closure (subset_convexHull ℝ _ (Set.mem_biUnion hG
        ⟨x₁, ⟨(neg_nonpos.mpr hx₁).trans hx₁, le_rfl⟩, rfl⟩))
    · exact subset_closure (subset_convexHull ℝ _ (Set.mem_biUnion hG
        ⟨x₂, ⟨(neg_nonpos.mpr hx₂).trans hx₂, le_rfl⟩, rfl⟩))
  have hconv_mem : ∀ S ∈ convexHull ℝ 𝒢, S (x₁ - x₂) ∈ C₁ - C₂ := fun S hS ↦
    convexHull_min (s := 𝒢)
      (t := (fun T : X →L[ℝ] X ↦ T (x₁ - x₂)) ⁻¹' (C₁ - C₂))
      h𝒢_mem (hdiff_conv.linear_preimage
      { toFun := fun T : X →L[ℝ] X ↦ T (x₁ - x₂)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }) hS
  exact ⟨C₁ - C₂, hdiff_comp, hconv_mem⟩

/-- If `𝒢` is a collectively almost order bounded commutative operator semigroup on an ordered
Banach space `X` with a closed generating cone and weakly compact order intervals, then
`sotClosure (convexHull ℝ 𝒢)` is a bounded commutative convex operator semigroup whose orbits are
relatively weakly compact. -/
theorem isBoundedCommConvexOpSemigroup_sotClosure_convexHull_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (haob : IsCollAlmostOrderBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢)) :
    OperatorSemigroups.IsBoundedCommConvexOpSemigroup (sotClosure (convexHull ℝ 𝒢)) ∧
      ∀ x : X, IsCompact (closure (toWeakSpace ℝ X ''
        {y : X | ∃ S ∈ sotClosure (convexHull ℝ 𝒢), S x = y})) := by
  have honb := isCollOrderToNormBounded_of_isCollAlmostOrderBounded_of_isCompact_Icc hIcc haob
  obtain ⟨M, hMbdd⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_clm_of_isCollOrderToNormBounded hclosed hgen honb)
  have hconv := OperatorSemigroups.isBoundedCommConvexOpSemigroup_convexHull
    h𝒢.1 h𝒢.2.1 h𝒢.2.2 (le_max_right M 0) (fun S hS ↦ (hMbdd S hS).trans (le_max_left M 0))
  refine ⟨isBoundedCommConvexOpSemigroup_sotClosure hconv, fun x ↦ ?_⟩
  obtain ⟨W, hW_comp, hW_sub⟩ := exists_isCompact_toWeakSpace_cover_convexHull hgen hIcc haob x
  let φ := ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X X
  have hev_cont : Continuous (fun T : X →Lₚₜ[ℝ] X ↦ toWeakSpace ℝ X (T x)) :=
    (toWeakSpaceCLM ℝ X).continuous.comp (continuous_eval_const x)
  have himg_sub : (fun T : X →Lₚₜ[ℝ] X ↦ toWeakSpace ℝ X (T x)) '' (φ '' convexHull ℝ 𝒢) ⊆
      toWeakSpace ℝ X '' W := by
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T x, hW_sub T hT, rfl⟩
  have hsub_cl : toWeakSpace ℝ X '' {y : X | ∃ S ∈ sotClosure (convexHull ℝ 𝒢), S x = y} ⊆
      toWeakSpace ℝ X '' W := by
    rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    exact closure_minimal himg_sub hW_comp.isClosed
      (image_closure_subset_closure_image hev_cont ⟨φ S, hS, rfl⟩)
  exact IsCompact.of_isClosed_subset hW_comp isClosed_closure
    (closure_minimal hsub_cl hW_comp.isClosed)

/-- If `𝒢` is a collectively almost order bounded commutative operator semigroup on an ordered
Banach space `X` with a closed generating cone and weakly compact order intervals, then
`closure (convexHull ℝ 𝒢)` is a bounded commutative convex operator semigroup whose orbits are
relatively weakly compact. -/
theorem isBoundedCommConvexOpSemigroup_closure_convexHull_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (haob : IsCollAlmostOrderBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢)) :
    OperatorSemigroups.IsBoundedCommConvexOpSemigroup (closure (convexHull ℝ 𝒢)) ∧
      ∀ x : X, IsCompact
        (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ closure (convexHull ℝ 𝒢), S x = y})) := by
  have honb := isCollOrderToNormBounded_of_isCollAlmostOrderBounded_of_isCompact_Icc hIcc haob
  obtain ⟨M, hMbdd⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_clm_of_isCollOrderToNormBounded hclosed hgen honb)
  have hconv := OperatorSemigroups.isBoundedCommConvexOpSemigroup_convexHull
    h𝒢.1 h𝒢.2.1 h𝒢.2.2 (le_max_right M 0) (fun S hS ↦ (hMbdd S hS).trans (le_max_left M 0))
  obtain ⟨_, horb_sot⟩ :=
    isBoundedCommConvexOpSemigroup_sotClosure_convexHull_of_isCollAlmostOrderBounded
      hclosed hgen hIcc h𝒢 haob
  refine ⟨isBoundedCommConvexOpSemigroup_closure hconv, fun x ↦ ?_⟩
  have hsub : toWeakSpace ℝ X '' {y : X | ∃ S ∈ closure (convexHull ℝ 𝒢), S x = y} ⊆
      toWeakSpace ℝ X '' {y : X | ∃ S ∈ sotClosure (convexHull ℝ 𝒢), S x = y} := by
    refine Set.image_mono ?_
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, closure_subset_sotClosure (convexHull ℝ 𝒢) hS, rfl⟩
  exact IsCompact.of_isClosed_subset (horb_sot x) isClosed_closure (closure_mono hsub)

/-- Under the hypotheses of
`isBoundedCommConvexOpSemigroup_closure_convexHull_of_isCollAlmostOrderBounded`, the convex hull
`convexHull ℝ 𝒢` is itself a bounded commutative convex operator semigroup with relatively weakly
compact orbits. -/
theorem isBoundedCommConvexOpSemigroup_convexHull_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (haob : IsCollAlmostOrderBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢)) :
    OperatorSemigroups.IsBoundedCommConvexOpSemigroup (convexHull ℝ 𝒢) ∧
      ∀ z : X, IsCompact
        (closure (toWeakSpace ℝ X '' {y : X | ∃ S ∈ convexHull ℝ 𝒢, S z = y})) := by
  obtain ⟨h𝒮_cl, horb_cl⟩ :=
    isBoundedCommConvexOpSemigroup_closure_convexHull_of_isCollAlmostOrderBounded
      hclosed hgen hIcc h𝒢 haob
  obtain ⟨M, hM, hMbdd⟩ := h𝒮_cl.bounded
  have h𝒮₀ := OperatorSemigroups.isBoundedCommConvexOpSemigroup_convexHull
    h𝒢.1 h𝒢.2.1 h𝒢.2.2 hM (fun S hS ↦ hMbdd S (subset_closure (subset_convexHull ℝ 𝒢 hS)))
  refine ⟨h𝒮₀, fun z ↦ ?_⟩
  have hsub : toWeakSpace ℝ X '' {y : X | ∃ S ∈ convexHull ℝ 𝒢, S z = y} ⊆
      toWeakSpace ℝ X '' {y : X | ∃ S ∈ closure (convexHull ℝ 𝒢), S z = y} := by
    refine Set.image_mono ?_
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, subset_closure hS, rfl⟩
  exact IsCompact.of_isClosed_subset (horb_cl z) isClosed_closure (closure_mono hsub)

/-- If `𝒢` is a collectively almost order bounded commutative operator semigroup on an ordered
Banach space `X` with a closed generating cone and weakly compact order intervals, then there
exists a bounded linear projection `P ∈ sotClosure (convexHull ℝ 𝒢)` (`P.comp P = P`) onto the
common fixed-point space of `𝒢` such that the net `(S)_{S ∈ sotClosure (convexHull ℝ 𝒢)}` directed
by left divisibility converges strongly to `P`. -/
theorem exists_eberleinProj_of_isCollAlmostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hIcc : ∀ a b : X, IsCompact (toWeakSpace ℝ X '' Set.Icc a b))
    {𝒢 : Set (X →L[ℝ] X)} (h𝒢 : IsCommOpSemigroup 𝒢)
    (haob : IsCollAlmostOrderBounded ((fun S : X →L[ℝ] X ↦ (S : X →ₗ[ℝ] X)) '' 𝒢)) :
    let 𝒮 := sotClosure (convexHull ℝ 𝒢)
    ∃ P : X →L[ℝ] X,
      P ∈ 𝒮 ∧
      P.comp P = P ∧
      Set.range P = {x : X | ∀ G ∈ 𝒢, G x = x} ∧
      (∀ G ∈ 𝒢, G.comp P = P ∧ P.comp G = P) ∧
      (∀ S ∈ 𝒮, S.comp P = P ∧ P.comp S = P) ∧
      let h𝒮 :=
        (isBoundedCommConvexOpSemigroup_sotClosure_convexHull_of_isCollAlmostOrderBounded
          hclosed hgen hIcc h𝒢 haob).1
      ∀ x : X,
        let _ := h𝒮.preorder
        Tendsto (fun e : OperatorSemigroups.OpSemigroupElem 𝒮 ↦ e.val x) atTop (𝓝 (P x)) := by
  intro 𝒮
  obtain ⟨h𝒮, horb⟩ :=
    isBoundedCommConvexOpSemigroup_sotClosure_convexHull_of_isCollAlmostOrderBounded
      hclosed hgen hIcc h𝒢 haob
  let P := OperatorSemigroups.eberleinProj 𝒮 h𝒮 horb
  have hP_mem : P ∈ 𝒮 := by
    let _ := h𝒮.preorder
    let _ := h𝒮.isDirectedOrder
    have _ : Nonempty (OperatorSemigroups.OpSemigroupElem 𝒮) := h𝒮.nonempty_elem
    let φ := ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X X
    have hP_tendsto :
        Tendsto (fun e : OperatorSemigroups.OpSemigroupElem 𝒮 ↦ φ e.val) atTop (𝓝 (φ P)) :=
      PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun x ↦
        OperatorSemigroups.tendsto_eberleinProj 𝒮 h𝒮 horb x
    exact (@isClosed_closure (X →Lₚₜ[ℝ] X) inferInstance (φ '' convexHull ℝ 𝒢)).mem_of_tendsto
      hP_tendsto (Eventually.of_forall fun e ↦ e.prop)
  have hrange : Set.range P = {x : X | ∀ G ∈ 𝒢, G x = x} := by
    rw [OperatorSemigroups.range_eberleinProj_eq 𝒮 h𝒮 horb]
    ext y
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hy G hG ↦ hy G (subset_sotClosure (convexHull ℝ 𝒢) (subset_convexHull ℝ 𝒢 hG)),
      fun hy S hS ↦ ?_⟩
    have hconv_fix : Convex ℝ {T : X →L[ℝ] X | T y = y} := by
      intro T₁ hT₁ T₂ hT₂ a b _ _ hab
      change (a • T₁ + b • T₂) y = y
      rw [add_apply, smul_apply, smul_apply, hT₁, hT₂, ← add_smul, hab, one_smul]
    have hhull : ∀ T ∈ convexHull ℝ 𝒢, T y = y :=
      fun T hT ↦ convexHull_min (fun G hG ↦ hy G hG) hconv_fix hT
    let φ := ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X X
    have hsub : φ '' convexHull ℝ 𝒢 ⊆ {V : X →Lₚₜ[ℝ] X | V y = y} := by
      rintro _ ⟨T, hT, rfl⟩
      exact hhull T hT
    exact closure_minimal hsub (isClosed_eq (continuous_eval_const y) continuous_const) hS
  have hSP : ∀ S ∈ 𝒮, S.comp P = P ∧ P.comp S = P := fun S hS ↦
    ⟨by ext x; exact OperatorSemigroups.apply_eberleinProj_eq_self 𝒮 h𝒮 horb hS x,
      OperatorSemigroups.eberleinProj_comp_of_mem 𝒮 h𝒮 horb hS⟩
  have hGP : ∀ G ∈ 𝒢, G.comp P = P ∧ P.comp G = P := fun G hG ↦
    hSP G (subset_sotClosure (convexHull ℝ 𝒢) (subset_convexHull ℝ 𝒢 hG))
  refine ⟨P, hP_mem, OperatorSemigroups.eberleinProj_comp_eberleinProj 𝒮 h𝒮 horb, hrange, hGP,
    hSP, ?_⟩
  dsimp only
  intro x
  exact OperatorSemigroups.tendsto_eberleinProj 𝒮 h𝒮 horb x

end Theorem32

end Papers.arxiv_2410_17030

end
