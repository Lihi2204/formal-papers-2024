module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v1), https://arxiv.org/abs/2408.02785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Pair.Class
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Homotopy.Cube.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
import TauCeti.AlgebraicTopology.Homotopy.Relative.Pair.Homotopy
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Geometry.Sphere.Circle
import TauCeti.Topology.Homotopy.Cube.Concatenation
import TauCeti.Topology.Homotopy.GenLoop.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Higher Free Homotopy Groups over a Base Subset

This module formalizes the second part of Section 6 (`\section{Free homotopy groups}`,
`main.tex` lines 533–560) of Jerzy Dydak, *Splitting of homotopy idempotents revisited*,
`arXiv:2408.02785v1`. Given a path-connected subset `A ⊆ X` satisfying the sharp sphere
null-homotopy hypotheses `IsFreeHomotopyBase n X A` for `n ≥ 2`, we construct the higher free
homotopy groups `FreeHomotopyGroup n X A` (Definition 6.7), prove well-definedness of three-way
concatenation and commutativity (Exercises 6.8–6.9), and establish canonical group isomorphisms
with pointed homotopy groups, under subset inclusions, and under non-disjoint intersections
(Exercise 6.10, Corollary 6.11). All declarations in this module are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes (Note 4, `README.md`)

In the definition of `πₙ(X, A)` for `n > 1` (`main.tex` lines 534–535), the printed hypothesis
requires every map `Sᵏ → A` for `k ≤ n` to be null-homotopic in `X`. Taking `n = 2`, `X = D²`,
and `A = ∂D² ≅ S¹`, every `Sᵏ → A` is null-homotopic in the contractible disk `X`, yet
`π₂(D², x₀) = 0` fails to surject onto pair-homotopy classes `(I², ∂I²) → (D², ∂D²)`
(`printedHigherConnectivityInX_counterexample`). The sharp hypothesis (`IsFreeHomotopyBase`)
requires maps `Sᵏ → A` to be null-homotopic in `A` for `1 ≤ k < n` and null-homotopic in `X`
for `k = n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open CategoryTheory Set Topology TauCeti
open scoped unitInterval Topology.Homotopy

universe u

/-! ### Higher free homotopy groups `πₙ(X, A)` for `n ≥ 2` (Def 6.7, Ex 6.8–6.10, Cor 6.11) -/

/-- Sharp standing hypothesis on `A ⊆ X` for `FreeHomotopyGroup n X A` (`n ≥ 2`): `A` is
path-connected, every map `Sᵏ → A` for `1 ≤ k < n` is null-homotopic in `A`, and every map
`Sⁿ → A` is null-homotopic in `X`. -/
class IsFreeHomotopyBase (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) : Prop where
  isPathConnected : IsPathConnected A
  nullhomotopic_sphere_sub : ∀ {k : ℕ}, 1 ≤ k → k < n →
    ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, A), f.Nullhomotopic
  nullhomotopic_sphere_ambient :
    ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, A),
      ((ContinuousMap.subtypeVal A).comp f).Nullhomotopic

theorem IsFreeHomotopyBase.subsingleton_homotopyGroup {n k : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Set X} [hA : IsFreeHomotopyBase n X A] (hk1 : 1 ≤ k) (hkn : k < n) (a₀ : A) :
    Subsingleton (HomotopyGroup (Fin k) A a₀) := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x; obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  exact ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).mpr
    (hA.nullhomotopic_sphere_sub hk1 hkn (GenLoop.toSphere p))).trans
    ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere q).mpr
      (hA.nullhomotopic_sphere_sub hk1 hkn (GenLoop.toSphere q))).symm

theorem IsFreeHomotopyBase.simplyConnectedSpace {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Set X} [hA : IsFreeHomotopyBase n X A] (hn : 2 ≤ n) : SimplyConnectedSpace A := by
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA.isPathConnected
  let a₀ : A := ⟨_, hA.isPathConnected.nonempty.some_mem⟩
  have : Subsingleton (HomotopyGroup (Fin 1) A a₀) :=
    hA.subsingleton_homotopyGroup le_rfl (by omega) a₀
  have : Subsingleton (FundamentalGroup A a₀) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.injective.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup a₀

theorem IsFreeHomotopyBase.of_contractibleSpace (n : ℕ) {X : Type u} [TopologicalSpace X]
    (A : Set X) [ContractibleSpace A] : IsFreeHomotopyBase n X A where
  isPathConnected := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  nullhomotopic_sphere_sub _ _ f :=
    ((contractible_iff_id_nullhomotopic A).mp inferInstance).comp_left f
  nullhomotopic_sphere_ambient f :=
    (((contractible_iff_id_nullhomotopic A).mp inferInstance).comp_left f).comp_right
      (ContinuousMap.subtypeVal A)

instance IsFreeHomotopyBase.singleton (n : ℕ) {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IsFreeHomotopyBase n X {x₀} :=
  IsFreeHomotopyBase.of_contractibleSpace n {x₀}

/-- A continuous map of pairs `a : (Iⁿ, ∂Iⁿ) → (X, A)` (Definition 6.7). -/
structure FreeRelCube (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) where
  /-- The underlying continuous map `Iⁿ → X`. -/
  toContinuousMap : C(I^(Fin n), X)
  boundary_mapsTo : MapsTo toContinuousMap (Cube.boundary (Fin n)) A

namespace FreeRelCube

variable {n m : ℕ} {X : Type u} [TopologicalSpace X] {A B : Set X}

instance instFunLike : FunLike (FreeRelCube n X A) (I^(Fin n)) X where
  coe a := a.toContinuousMap
  coe_injective a b h := by cases a; cases b; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toContinuousMap (a : FreeRelCube n X A) : ⇑a.toContinuousMap = a := rfl
@[ext] theorem ext {a b : FreeRelCube n X A} (h : ∀ z, a z = b z) : a = b := DFunLike.ext a b h

/-- Inclusion `B ⊆ A` on relative cubes. -/
@[expose] def ofSubset (hBA : B ⊆ A) (a : FreeRelCube n X B) : FreeRelCube n X A :=
  ⟨a.toContinuousMap, a.boundary_mapsTo.mono_right hBA⟩

@[simp] theorem ofSubset_apply (hBA : B ⊆ A) (a : FreeRelCube n X B) (z : I^(Fin n)) :
    a.ofSubset hBA z = a z := rfl

/-- Constant relative cube at `x₀ ∈ A`. -/
@[expose] def const {x₀ : X} (hx₀ : x₀ ∈ A) : FreeRelCube n X A :=
  ⟨ContinuousMap.const _ x₀, fun _ _ ↦ hx₀⟩

@[simp] theorem const_apply {x₀ : X} (hx₀ : x₀ ∈ A) (z : I^(Fin n)) :
    (const (n := n) hx₀) z = x₀ := rfl

/-- Pair homotopy of maps `(Iⁿ, ∂Iⁿ) → (X, A)`. -/
def RelHomotopic (a b : FreeRelCube n X A) : Prop :=
  a.toContinuousMap.HomotopicWith b.toContinuousMap (fun f ↦ MapsTo f (Cube.boundary (Fin n)) A)

theorem equivalence_relHomotopic : Equivalence (@RelHomotopic n X _ A) :=
  ⟨fun a ↦ .refl _ a.boundary_mapsTo, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private theorem cubeSplit_symm_update_last (s : I) (t : I^(Fin (m + 1))) (c : I) :
    (cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) c) =
      Function.update ((cubeSplitHomeomorph (m + 1)).symm (s, t)) (Fin.last (m + 1)) c := by
  ext i; refine Fin.cases (by simp [cubeSplitHomeomorph_symm_apply]) (fun j ↦ ?_) i
  simp only [cubeSplitHomeomorph_symm_apply, Fin.cons_succ]
  by_cases hj : j = Fin.last m
  · subst hj; simp [Fin.succ_last]
  · have hne : j.succ ≠ Fin.last (m + 1) := fun h ↦
      hj (Fin.succ_inj.mp (h.trans (Fin.succ_last m).symm))
    simp [hj, hne]

/-- Underlying map `I × I^(Fin (m + 1)) → X` via `TauCeti.cubeSplitHomeomorph`. -/
@[expose] def toProd (a : FreeRelCube (m + 2) X A) : C(I × I^(Fin (m + 1)), X) :=
  a.toContinuousMap.comp
    ((cubeSplitHomeomorph (m + 1)).symm : C(I × I^(Fin (m + 1)), I^(Fin (m + 2))))

theorem toProd_mapsTo (a : FreeRelCube (m + 2) X A) :
    MapsTo a.toProd (Cube.prodBoundary (Fin (m + 1))) A :=
  fun _ hw ↦ a.boundary_mapsTo (cubeSplitHomeomorph_symm_mem_boundary hw)

/-- Three-way concatenation `a * v * b` of `(m + 2)`-cubes along the last coordinate `Fin.last`
using a bridging homotopy `v : I^(Fin (m + 2)) → A` between the faces `a|_{tₙ = 1}` and
`b|_{tₙ = 0}` (Definition 6.7 / Exercise 6.8). -/
def concat (a b : FreeRelCube (m + 2) X A) (v : C(I^(Fin (m + 2)), A))
    (hv0 : ∀ z, (v (Function.update z (Fin.last (m + 1)) 0) : X) =
      a (Function.update z (Fin.last (m + 1)) 1))
    (hv1 : ∀ z, (v (Function.update z (Fin.last (m + 1)) 1) : X) =
      b (Function.update z (Fin.last (m + 1)) 0)) : FreeRelCube (m + 2) X A :=
  let vP : C(I × I^(Fin (m + 1)), X) :=
    ((ContinuousMap.subtypeVal A).comp v).comp
      ((cubeSplitHomeomorph (m + 1)).symm : C(I × I^(Fin (m + 1)), I^(Fin (m + 2))))
  have hav : ∀ s t, a.toProd (s, Function.update t (Fin.last m) 1) =
      vP (s, Function.update t (Fin.last m) 0) := fun s t ↦ by
    change a ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 1)) =
      (v ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 0)) : X)
    rw [cubeSplit_symm_update_last, cubeSplit_symm_update_last]; exact (hv0 _).symm
  let avP := cubeTransAt (Fin.last m) a.toProd vP hav
  have havb : ∀ s t, avP (s, Function.update t (Fin.last m) 1) =
      b.toProd (s, Function.update t (Fin.last m) 0) := fun s t ↦ by
    rw [cubeTransAt_update_one]
    change (v ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 1)) : X) =
      b ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 0))
    rw [cubeSplit_symm_update_last, cubeSplit_symm_update_last]; exact hv1 _
  ⟨(cubeTransAt (Fin.last m) avP b.toProd havb).comp
      (cubeSplitHomeomorph (m + 1) : C(I^(Fin (m + 2)), I × I^(Fin (m + 1)))),
    fun _ hz ↦ mapsTo_cubeTransAt
      (mapsTo_cubeTransAt a.toProd_mapsTo (fun _ _ ↦ (v _).2) hav) b.toProd_mapsTo havb
      (cubeSplitHomeomorph_mem_prodBoundary_iff.mpr hz)⟩

/-- Pointwise evaluation of `FreeRelCube.concat`: `a` on `[0, 1 / 4]`, the bridging homotopy `v` on
`(1 / 4, 1 / 2]`, and `b` on `(1 / 2, 1]` along the last coordinate. -/
@[simp]
theorem concat_apply (a b : FreeRelCube (m + 2) X A) (v : C(I^(Fin (m + 2)), A))
    (hv0 : ∀ z, (v (Function.update z (Fin.last (m + 1)) 0) : X) =
      a (Function.update z (Fin.last (m + 1)) 1))
    (hv1 : ∀ z, (v (Function.update z (Fin.last (m + 1)) 1) : X) =
      b (Function.update z (Fin.last (m + 1)) 0))
    (z : I^(Fin (m + 2))) :
    a.concat b v hv0 hv1 z =
      if (z (Fin.last (m + 1)) : ℝ) ≤ 1 / 4 then
        a (Function.update z (Fin.last (m + 1))
          (projIcc 0 1 zero_le_one (4 * (z (Fin.last (m + 1)) : ℝ))))
      else if (z (Fin.last (m + 1)) : ℝ) ≤ 1 / 2 then
        (v (Function.update z (Fin.last (m + 1))
          (projIcc 0 1 zero_le_one (4 * (z (Fin.last (m + 1)) : ℝ) - 1))) : X)
      else
        b (Function.update z (Fin.last (m + 1))
          (projIcc 0 1 zero_le_one (2 * (z (Fin.last (m + 1)) : ℝ) - 1))) := by
  have hsplit_eq : (cubeSplitHomeomorph (m + 1) z).2 (Fin.last m) = z (Fin.last (m + 1)) := by
    simp [cubeSplitHomeomorph_apply, Fin.tail, Fin.succ_last]
  have hupd (c : I) : (cubeSplitHomeomorph (m + 1)).symm
      ((cubeSplitHomeomorph (m + 1) z).1,
        Function.update (cubeSplitHomeomorph (m + 1) z).2 (Fin.last m) c) =
      Function.update z (Fin.last (m + 1)) c := by
    rw [cubeSplit_symm_update_last, (cubeSplitHomeomorph (m + 1)).symm_apply_apply]
  change (cubeTransAt (Fin.last m) _ b.toProd _) (cubeSplitHomeomorph (m + 1) z) = _
  rw [cubeTransAt_apply, hsplit_eq]
  split_ifs with h12 h14 h14'
  · rw [cubeTransAt_apply]
    simp only [Function.update_self]
    have hp2 : (projIcc 0 1 zero_le_one (2 * (z (Fin.last (m + 1)) : ℝ)) : ℝ) =
        2 * (z (Fin.last (m + 1)) : ℝ) :=
      congrArg Subtype.val
        (projIcc_of_mem zero_le_one ⟨by linarith [(z (Fin.last (m + 1))).2.1], by linarith⟩)
    rw [hp2]
    split_ifs with h2
    · rw [Function.update_idem]
      change a ((cubeSplitHomeomorph (m + 1)).symm _) = _
      rw [hupd]; congr 3; ring
    · exfalso; linarith
  · rw [cubeTransAt_apply]
    simp only [Function.update_self]
    have hp2 : (projIcc 0 1 zero_le_one (2 * (z (Fin.last (m + 1)) : ℝ)) : ℝ) =
        2 * (z (Fin.last (m + 1)) : ℝ) :=
      congrArg Subtype.val
        (projIcc_of_mem zero_le_one ⟨by linarith [(z (Fin.last (m + 1))).2.1], by linarith⟩)
    rw [hp2]
    split_ifs with h2
    · exfalso; linarith
    · rw [Function.update_idem]
      change (v ((cubeSplitHomeomorph (m + 1)).symm _) : X) = _
      rw [hupd]; congr 4; ring
  · linarith
  · change b ((cubeSplitHomeomorph (m + 1)).symm _) = _
    rw [hupd]

/-- Reversing a relative `(m + 2)`-cube along its last coordinate. -/
def symmLast (a : FreeRelCube (m + 2) X A) : FreeRelCube (m + 2) X A :=
  ⟨(cubeSymmAt (Fin.last m) a.toProd).comp
      (cubeSplitHomeomorph (m + 1) : C(I^(Fin (m + 2)), I × I^(Fin (m + 1)))),
    fun _ hz ↦ mapsTo_cubeSymmAt a.toProd_mapsTo
      (cubeSplitHomeomorph_mem_prodBoundary_iff.mpr hz)⟩

/-- Pointwise evaluation of `FreeRelCube.symmLast`: reverses the last coordinate via `σ`. -/
@[simp]
theorem symmLast_apply (a : FreeRelCube (m + 2) X A) (z : I^(Fin (m + 2))) :
    a.symmLast z = a (Function.update z (Fin.last (m + 1)) (σ (z (Fin.last (m + 1))))) := by
  change cubeSymmAt (Fin.last m) a.toProd (cubeSplitHomeomorph (m + 1) z) = _
  rw [cubeSymmAt_apply]
  have hupd : (fun i : Fin (m + 1) ↦
      if i = Fin.last m then σ ((cubeSplitHomeomorph (m + 1) z).2 (Fin.last m))
      else (cubeSplitHomeomorph (m + 1) z).2 i) =
      Function.update (cubeSplitHomeomorph (m + 1) z).2 (Fin.last m)
        (σ (z (Fin.last (m + 1)))) := by
    ext i
    by_cases hi : i = Fin.last m
    · subst hi; simp [cubeSplitHomeomorph_apply, Fin.tail, Fin.succ_last]
    · simp [hi]
  rw [hupd]
  change a ((cubeSplitHomeomorph (m + 1)).symm
    ((cubeSplitHomeomorph (m + 1) z).1,
      Function.update (cubeSplitHomeomorph (m + 1) z).2 (Fin.last m)
        (σ (z (Fin.last (m + 1)))))) = _
  rw [cubeSplit_symm_update_last, (cubeSplitHomeomorph (m + 1)).symm_apply_apply]

/-- For any `a, b : FreeRelCube (m + 2) X A` with `A` path-connected, there exists a bridging
homotopy `v : I^(Fin (m + 2)) → A` from the face `a|_{tₙ = 1}` to `b|_{tₙ = 0}`. -/
theorem exists_bridging_homotopy [hA : IsFreeHomotopyBase (m + 2) X A]
    (a b : FreeRelCube (m + 2) X A) :
    ∃ v : C(I^(Fin (m + 2)), A),
      (∀ z, (v (Function.update z (Fin.last (m + 1)) 0) : X) =
        a (Function.update z (Fin.last (m + 1)) 1)) ∧
      (∀ z, (v (Function.update z (Fin.last (m + 1)) 1) : X) =
        b (Function.update z (Fin.last (m + 1)) 0)) := by
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA.isPathConnected
  have hupd (c : I) : Continuous fun z : I^(Fin (m + 2)) ↦
      Function.update z (Fin.last (m + 1)) c :=
    continuous_pi fun i ↦ by
      by_cases hi : i = Fin.last (m + 1)
      · subst hi; simp [continuous_const]
      · simp [hi, continuous_apply]
  let f₀ : C(I^(Fin (m + 2)), A) :=
    ⟨fun z ↦ ⟨a (Function.update z (Fin.last (m + 1)) 1),
      a.boundary_mapsTo ⟨Fin.last (m + 1), by simp⟩⟩,
      (a.toContinuousMap.continuous.comp (hupd 1)).subtype_mk _⟩
  let f₁ : C(I^(Fin (m + 2)), A) :=
    ⟨fun z ↦ ⟨b (Function.update z (Fin.last (m + 1)) 0),
      b.boundary_mapsTo ⟨Fin.last (m + 1), by simp⟩⟩,
      (b.toContinuousMap.continuous.comp (hupd 0)).subtype_mk _⟩
  let H₁ : f₀.Homotopy (ContinuousMap.const _ (f₀ 0)) :=
    { toFun := fun p ↦ f₀ ((cubeContraction (Fin (m + 2))).symm p)
      continuous_toFun := f₀.continuous.comp (cubeContraction (Fin (m + 2))).symm.continuous
      map_zero_left := fun z ↦ congrArg f₀ ((cubeContraction (Fin (m + 2))).symm.apply_zero z)
      map_one_left := fun z ↦ congrArg f₀ ((cubeContraction (Fin (m + 2))).symm.apply_one z) }
  let H₂ : (ContinuousMap.const _ (f₀ 0)).Homotopy (ContinuousMap.const _ (f₁ 0)) :=
    { toFun := fun p ↦ PathConnectedSpace.somePath (f₀ 0) (f₁ 0) p.1
      continuous_toFun :=
        (PathConnectedSpace.somePath (f₀ 0) (f₁ 0)).continuous.comp
          (continuous_fst (Y := I^(Fin (m + 2))))
      map_zero_left := fun _ ↦ Path.source _
      map_one_left := fun _ ↦ Path.target _ }
  let H₃ : (ContinuousMap.const _ (f₁ 0)).Homotopy f₁ :=
    { toFun := fun p ↦ f₁ (cubeContraction (Fin (m + 2)) p)
      continuous_toFun := f₁.continuous.comp (cubeContraction (Fin (m + 2))).continuous
      map_zero_left := fun z ↦ congrArg f₁ ((cubeContraction (Fin (m + 2))).apply_zero z)
      map_one_left := fun z ↦ congrArg f₁ ((cubeContraction (Fin (m + 2))).apply_one z) }
  let H := (H₁.trans H₂).trans H₃
  refine ⟨⟨fun z ↦ H (z (Fin.last (m + 1)), z),
    H.continuous.comp ((continuous_apply _).prodMk continuous_id)⟩, fun z ↦ ?_, fun z ↦ ?_⟩
  · change (H (Function.update z (Fin.last (m + 1)) 0 (Fin.last (m + 1)), _) : X) = _
    rw [Function.update_self, H.apply_zero]; simp [f₀]
  · change (H (Function.update z (Fin.last (m + 1)) 1 (Fin.last (m + 1)), _) : X) = _
    rw [Function.update_self, H.apply_one]; simp [f₁]

end FreeRelCube

/-- Setoid on `FreeRelCube n X A` given by pair homotopy `FreeRelCube.RelHomotopic`. -/
@[expose] def freeRelCubeSetoid (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) :
    Setoid (FreeRelCube n X A) :=
  ⟨FreeRelCube.RelHomotopic, FreeRelCube.equivalence_relHomotopic⟩

/-- The `n`-th free homotopy group `πₙ(X, A)` as pair-homotopy classes of maps
`(Iⁿ, ∂Iⁿ) → (X, A)` (Definition 6.7). -/
@[expose] def FreeHomotopyGroup (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) : Type u :=
  Quotient (freeRelCubeSetoid n X A)

namespace FreeHomotopyGroup

variable {n m : ℕ} {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- Quotient map `FreeRelCube n X A → FreeHomotopyGroup n X A`. -/
@[expose] def mk (a : FreeRelCube n X A) : FreeHomotopyGroup n X A :=
  Quotient.mk (freeRelCubeSetoid n X A) a

theorem mk_surjective : Function.Surjective (@mk n X _ A) := Quotient.mk_surjective

@[simp] theorem mk_eq_mk_iff {a b : FreeRelCube n X A} : mk a = mk b ↔ a.RelHomotopic b :=
  Quotient.eq

theorem sound {a b : FreeRelCube n X A} (h : a.RelHomotopic b) : mk a = mk b :=
  mk_eq_mk_iff.mpr h

/-- Pointed pair `(X, A, x₀)` as a `TauCeti.BasedTopPair`. -/
abbrev basedPair {x₀ : X} (hx₀ : x₀ ∈ A) : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of X) A, ⟨x₀, hx₀⟩⟩

private theorem toProd_homotopicWith_iff {a b : FreeRelCube (m + 2) X A} :
    a.RelHomotopic b ↔
      a.toProd.HomotopicWith b.toProd (fun f ↦ MapsTo f (Cube.prodBoundary (Fin (m + 1))) A) := by
  let e := cubeSplitHomeomorph (m + 1)
  refine ⟨fun ⟨H⟩ ↦ ⟨{
    toFun := fun p ↦ H (p.1, e.symm p.2)
    continuous_toFun :=
      H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
    map_zero_left := fun w ↦ H.apply_zero (e.symm w)
    map_one_left := fun w ↦ H.apply_one (e.symm w)
    prop' := fun t w hw ↦ H.prop t (cubeSplitHomeomorph_symm_mem_boundary hw) }⟩,
  fun ⟨H⟩ ↦ ⟨{
    toFun := fun p ↦ H (p.1, e p.2)
    continuous_toFun :=
      H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    map_zero_left := fun z ↦ (H.apply_zero (e z)).trans (congrArg a (e.symm_apply_apply z))
    map_one_left := fun z ↦ (H.apply_one (e z)).trans (congrArg b (e.symm_apply_apply z))
    prop' := fun t z hz ↦ H.prop t (cubeSplitHomeomorph_mem_prodBoundary_iff.mpr hz) }⟩⟩

/-- Canonical bijection `FreeHomotopyGroup (m + 2) X A ≃ RelHomotopyGroup (Fin (m + 1)) (X, A, x₀)`
via `TauCeti.RelHomotopyGroup.pairClass`. -/
def toRelHomotopyGroup [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    FreeHomotopyGroup (m + 2) X A ≃ RelHomotopyGroup (Fin (m + 1)) (basedPair hx₀) := by
  have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
  refine Equiv.ofBijective (Quotient.lift (s := freeRelCubeSetoid (m + 2) X A)
    (fun a ↦ RelHomotopyGroup.pairClass (Y := TopCat.of X) (B := A)
      ⟨x₀, hx₀⟩ a.toProd a.toProd_mapsTo)
    (fun _ _ h ↦ RelHomotopyGroup.pairClass_eq_of_homotopicWith _
      (toProd_homotopicWith_iff.mp h)))
    ⟨fun z₁ z₂ h ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := mk_surjective z₁; obtain ⟨b, rfl⟩ := mk_surjective z₂
    obtain ⟨p, hp⟩ := RelHomotopyGroup.mk_surjective
      (RelHomotopyGroup.pairClass (Y := TopCat.of X) (B := A) ⟨x₀, hx₀⟩ a.toProd a.toProd_mapsTo)
    have ha := (RelHomotopyGroup.pairClass_eq_mk_iff (p := p)).mp hp.symm
    have hb := (RelHomotopyGroup.pairClass_eq_mk_iff (p := p)).mp (h.symm.trans hp.symm)
    exact sound (toProd_homotopicWith_iff.mpr (ha.trans hb.symm))
  · obtain ⟨p, rfl⟩ := RelHomotopyGroup.mk_surjective w
    let a : FreeRelCube (m + 2) X A :=
      ⟨p.1.comp (cubeSplitHomeomorph (m + 1) : C(I^(Fin (m + 2)), I × I^(Fin (m + 1)))),
        fun z hz ↦ by
          rcases Cube.mem_prodBoundary_iff.mp
              (cubeSplitHomeomorph_mem_prodBoundary_iff.mpr hz) with (h0 | h1) | hb
          · have hmem : p.1 (0, (cubeSplitHomeomorph (m + 1) z).2) ∈
                Set.range (TopPair.ofSubset (X := TopCat.of X) A).map :=
              RelGenLoop.apply_zero_mem_range p _
            rw [TopPair.range_ofSubset_map] at hmem
            change p.1 (cubeSplitHomeomorph (m + 1) z) ∈ A
            have hfst : cubeSplitHomeomorph (m + 1) z = (0, (cubeSplitHomeomorph (m + 1) z).2) :=
              Prod.ext h0 rfl
            rwa [hfst]
          · have heq := RelGenLoop.apply_one p (cubeSplitHomeomorph (m + 1) z).2
            change p.1 (1, (cubeSplitHomeomorph (m + 1) z).2) = x₀ at heq
            change p.1 (cubeSplitHomeomorph (m + 1) z) ∈ A
            have hfst : cubeSplitHomeomorph (m + 1) z = (1, (cubeSplitHomeomorph (m + 1) z).2) :=
              Prod.ext h1 rfl
            rwa [hfst, heq]
          · have heq := RelGenLoop.apply_of_mem_boundary p (cubeSplitHomeomorph (m + 1) z).1 hb
            change p.1 (cubeSplitHomeomorph (m + 1) z) = x₀ at heq
            change p.1 (cubeSplitHomeomorph (m + 1) z) ∈ A
            rwa [heq]⟩
    refine ⟨mk a, ?_⟩
    have ha : a.toProd = p.1 := by
      ext w; exact congrArg p.1 ((cubeSplitHomeomorph (m + 1)).apply_symm_apply w)
    exact (RelHomotopyGroup.pairClass_eq_of_homotopicWith
      (ha ▸ a.toProd_mapsTo) (ha ▸ .refl _ a.toProd_mapsTo)).trans
        (RelHomotopyGroup.pairClass_coe p _)

@[simp]
theorem toRelHomotopyGroup_mk [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X} (hx₀ : x₀ ∈ A)
    (a : FreeRelCube (m + 2) X A) :
    let _ : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
    toRelHomotopyGroup hx₀ (mk a) =
      RelHomotopyGroup.pairClass (Y := TopCat.of X) (B := A)
        ⟨x₀, hx₀⟩ a.toProd a.toProd_mapsTo := by
  rw [toRelHomotopyGroup.eq_1]; rfl

private theorem toRelHomotopyGroup_concat [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (a b : FreeRelCube (m + 2) X A) (v : C(I^(Fin (m + 2)), A))
    (hv0 : ∀ z, (v (Function.update z (Fin.last (m + 1)) 0) : X) =
      a (Function.update z (Fin.last (m + 1)) 1))
    (hv1 : ∀ z, (v (Function.update z (Fin.last (m + 1)) 1) : X) =
      b (Function.update z (Fin.last (m + 1)) 0)) :
    toRelHomotopyGroup hx₀ (mk (a.concat b v hv0 hv1)) =
      toRelHomotopyGroup hx₀ (mk a) * toRelHomotopyGroup hx₀ (mk b) := by
  have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
  have hSub : Subsingleton (HomotopyGroup (Fin (m + 1)) A ⟨x₀, hx₀⟩) :=
    hA.subsingleton_homotopyGroup (by omega) (by omega) ⟨x₀, hx₀⟩
  let vP : C(I × I^(Fin (m + 1)), X) :=
    ((ContinuousMap.subtypeVal A).comp v).comp
      ((cubeSplitHomeomorph (m + 1)).symm : C(I × I^(Fin (m + 1)), I^(Fin (m + 2))))
  have hav : ∀ s t, a.toProd (s, Function.update t (Fin.last m) 1) =
      vP (s, Function.update t (Fin.last m) 0) := fun s t ↦ by
    change a ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 1)) =
      (v ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 0)) : X)
    rw [FreeRelCube.cubeSplit_symm_update_last, FreeRelCube.cubeSplit_symm_update_last]
    exact (hv0 _).symm
  have havb : ∀ s t, (cubeTransAt (Fin.last m) a.toProd vP hav)
      (s, Function.update t (Fin.last m) 1) = b.toProd (s, Function.update t (Fin.last m) 0) :=
    fun s t ↦ by
      rw [cubeTransAt_update_one]
      change (v ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 1)) : X) =
        b ((cubeSplitHomeomorph (m + 1)).symm (s, Function.update t (Fin.last m) 0))
      rw [FreeRelCube.cubeSplit_symm_update_last, FreeRelCube.cubeSplit_symm_update_last]
      exact hv1 _
  have h1 : (a.concat b v hv0 hv1).toProd =
      cubeTransAt (Fin.last m) (cubeTransAt (Fin.last m) a.toProd vP hav) b.toProd havb := by
    ext w
    exact congrArg
      (cubeTransAt (Fin.last m) (cubeTransAt (Fin.last m) a.toProd vP hav) b.toProd havb)
      ((cubeSplitHomeomorph (m + 1)).apply_symm_apply w)
  change RelHomotopyGroup.pairClass (Y := TopCat.of X) (B := A)
      ⟨x₀, hx₀⟩ (a.concat b v hv0 hv1).toProd _ = _
  have hvP : RelHomotopyGroup.pairClass (Y := TopCat.of X) (B := A)
      ⟨x₀, hx₀⟩ vP (fun _ _ ↦ (v _).2) = default :=
    RelHomotopyGroup.pairClass_eq_default_of_range_subset (fun _ ⟨_, hw⟩ ↦ hw ▸ (v _).2)
  rw [RelHomotopyGroup.pairClass_eq_of_homotopicWith
      (g' := cubeTransAt (Fin.last m) (cubeTransAt (Fin.last m) a.toProd vP hav) b.toProd havb)
      (h1 ▸ (a.concat b v hv0 hv1).toProd_mapsTo)
      (h1 ▸ .refl _ (a.concat b v hv0 hv1).toProd_mapsTo),
    RelHomotopyGroup.pairClass_cubeTransAt (Fin.last m) (mapsTo_cubeTransAt a.toProd_mapsTo
      (fun _ _ ↦ (v _).2) hav) b.toProd_mapsTo,
    RelHomotopyGroup.pairClass_cubeTransAt (Fin.last m) a.toProd_mapsTo (fun _ _ ↦ (v _).2),
    hvP, ← RelHomotopyGroup.one_eq_default, one_mul]
  exact RelHomotopyGroup.mul_comm_of_subsingleton (X := basedPair hx₀) hSub _ _

private theorem toRelHomotopyGroup_symmLast [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (a : FreeRelCube (m + 2) X A) :
    toRelHomotopyGroup hx₀ (mk a.symmLast) = (toRelHomotopyGroup hx₀ (mk a))⁻¹ := by
  have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
  have h1 : a.symmLast.toProd = cubeSymmAt (Fin.last m) a.toProd := by
    ext w; exact congrArg (cubeSymmAt (Fin.last m) a.toProd)
      ((cubeSplitHomeomorph (m + 1)).apply_symm_apply w)
  change RelHomotopyGroup.pairClass (Y := TopCat.of X) (B := A)
      ⟨x₀, hx₀⟩ a.symmLast.toProd _ = _
  rw [RelHomotopyGroup.pairClass_eq_of_homotopicWith (h1 ▸ a.symmLast.toProd_mapsTo)
    (h1 ▸ .refl _ a.symmLast.toProd_mapsTo),
    RelHomotopyGroup.pairClass_cubeSymmAt (Fin.last m) a.toProd_mapsTo]
  rfl

/-- Exercise 6.8: three-way concatenation `[a * v * b]` is independent of the bridging homotopy `v`
in `A` and of the representatives `a, b`. -/
theorem concat_relHomotopic [hA : IsFreeHomotopyBase (m + 2) X A]
    {a₁ a₂ b₁ b₂ : FreeRelCube (m + 2) X A} (ha : a₁.RelHomotopic a₂) (hb : b₁.RelHomotopic b₂)
    (v₁ v₂ : C(I^(Fin (m + 2)), A)) (hv₁0 hv₁1 hv₂0 hv₂1) :
    (a₁.concat b₁ v₁ hv₁0 hv₁1).RelHomotopic (a₂.concat b₂ v₂ hv₂0 hv₂1) := by
  have hx₀ := hA.isPathConnected.nonempty.some_mem
  rw [← mk_eq_mk_iff]; apply (toRelHomotopyGroup hx₀).injective
  rw [toRelHomotopyGroup_concat, toRelHomotopyGroup_concat, sound ha, sound hb]

theorem mul_wellDefined [hA : IsFreeHomotopyBase (m + 2) X A]
    (a₁ b₁ a₂ b₂ : FreeRelCube (m + 2) X A)
    (ha : (freeRelCubeSetoid (m + 2) X A).r a₁ a₂)
    (hb : (freeRelCubeSetoid (m + 2) X A).r b₁ b₂) :
    let h₁ := FreeRelCube.exists_bridging_homotopy a₁ b₁
    let h₂ := FreeRelCube.exists_bridging_homotopy a₂ b₂
    mk (a₁.concat b₁ h₁.choose h₁.choose_spec.1 h₁.choose_spec.2) =
      mk (a₂.concat b₂ h₂.choose h₂.choose_spec.1 h₂.choose_spec.2) :=
  sound (concat_relHomotopic ha hb _ _ _ _ _ _)

theorem inv_wellDefined [hA : IsFreeHomotopyBase (m + 2) X A] (a₁ a₂ : FreeRelCube (m + 2) X A)
    (h : (freeRelCubeSetoid (m + 2) X A).r a₁ a₂) : mk a₁.symmLast = mk a₂.symmLast := by
  have hx₀ := hA.isPathConnected.nonempty.some_mem
  apply (toRelHomotopyGroup hx₀).injective
  rw [toRelHomotopyGroup_symmLast, toRelHomotopyGroup_symmLast, sound h]

/-- Multiplication on `FreeHomotopyGroup (m + 2) X A` induced by `[a] * [b] = [a * v * b]`. -/
@[expose] def mul [hA : IsFreeHomotopyBase (m + 2) X A] (z₁ z₂ : FreeHomotopyGroup (m + 2) X A) :
    FreeHomotopyGroup (m + 2) X A :=
  Quotient.lift₂ (s₁ := freeRelCubeSetoid (m + 2) X A) (s₂ := freeRelCubeSetoid (m + 2) X A)
    (fun a b ↦ let h := FreeRelCube.exists_bridging_homotopy a b
      mk (a.concat b h.choose h.choose_spec.1 h.choose_spec.2)) mul_wellDefined z₁ z₂

/-- Inversion on `FreeHomotopyGroup (m + 2) X A` induced by reversing the last coordinate. -/
@[expose] def inv [hA : IsFreeHomotopyBase (m + 2) X A] (z : FreeHomotopyGroup (m + 2) X A) :
    FreeHomotopyGroup (m + 2) X A :=
  Quotient.lift (s := freeRelCubeSetoid (m + 2) X A) (fun a ↦ mk a.symmLast) inv_wellDefined z

private theorem mul_mk_eq [hA : IsFreeHomotopyBase (m + 2) X A] (a b : FreeRelCube (m + 2) X A) :
    mul (mk a) (mk b) =
      let h := FreeRelCube.exists_bridging_homotopy a b
      mk (a.concat b h.choose h.choose_spec.1 h.choose_spec.2) := rfl

private theorem inv_mk_eq [hA : IsFreeHomotopyBase (m + 2) X A] (a : FreeRelCube (m + 2) X A) :
    inv (mk a) = mk a.symmLast := rfl

/-- Exercise 6.9: `FreeHomotopyGroup (m + 2) X A` is an abelian group (`CommGroup`). -/
instance instCommGroup [hA : IsFreeHomotopyBase (m + 2) X A] :
    CommGroup (FreeHomotopyGroup (m + 2) X A) where
  mul := mul
  one := mk (FreeRelCube.const hA.isPathConnected.nonempty.some_mem)
  inv := inv
  mul_assoc x y z := by
    have hx₀ := hA.isPathConnected.nonempty.some_mem
    obtain ⟨a, rfl⟩ := mk_surjective x; obtain ⟨b, rfl⟩ := mk_surjective y
    obtain ⟨c, rfl⟩ := mk_surjective z; apply (toRelHomotopyGroup hx₀).injective
    change toRelHomotopyGroup hx₀ (mul (mul (mk a) (mk b)) (mk c)) =
      toRelHomotopyGroup hx₀ (mul (mk a) (mul (mk b) (mk c)))
    simp only [mul_mk_eq, toRelHomotopyGroup_concat, mul_assoc]
  one_mul x := by
    have hx₀ := hA.isPathConnected.nonempty.some_mem
    have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
    obtain ⟨a, rfl⟩ := mk_surjective x; apply (toRelHomotopyGroup hx₀).injective
    change toRelHomotopyGroup hx₀ (mul (mk (FreeRelCube.const hx₀)) (mk a)) = _
    rw [mul_mk_eq, toRelHomotopyGroup_concat]
    have h1 : toRelHomotopyGroup (m := m) hx₀ (mk (FreeRelCube.const hx₀)) = 1 := by
      rw [RelHomotopyGroup.one_eq_default]
      exact RelHomotopyGroup.pairClass_eq_default_of_range_subset (fun _ ⟨_, hw⟩ ↦ hw ▸ hx₀)
    rw [h1, one_mul]
  mul_one x := by
    have hx₀ := hA.isPathConnected.nonempty.some_mem
    have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
    obtain ⟨a, rfl⟩ := mk_surjective x; apply (toRelHomotopyGroup hx₀).injective
    change toRelHomotopyGroup hx₀ (mul (mk a) (mk (FreeRelCube.const hx₀))) = _
    rw [mul_mk_eq, toRelHomotopyGroup_concat]
    have h1 : toRelHomotopyGroup (m := m) hx₀ (mk (FreeRelCube.const hx₀)) = 1 := by
      rw [RelHomotopyGroup.one_eq_default]
      exact RelHomotopyGroup.pairClass_eq_default_of_range_subset (fun _ ⟨_, hw⟩ ↦ hw ▸ hx₀)
    rw [h1, mul_one]
  inv_mul_cancel x := by
    have hx₀ := hA.isPathConnected.nonempty.some_mem
    have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
    obtain ⟨a, rfl⟩ := mk_surjective x; apply (toRelHomotopyGroup hx₀).injective
    change toRelHomotopyGroup hx₀ (mul (inv (mk a)) (mk a)) =
      toRelHomotopyGroup hx₀ (mk (FreeRelCube.const hx₀))
    rw [inv_mk_eq, mul_mk_eq, toRelHomotopyGroup_concat,
      toRelHomotopyGroup_symmLast, inv_mul_cancel, RelHomotopyGroup.one_eq_default]
    exact (RelHomotopyGroup.pairClass_eq_default_of_range_subset (fun _ ⟨_, hw⟩ ↦ hw ▸ hx₀)).symm
  mul_comm x y := by
    let x₀ := hA.isPathConnected.nonempty.some
    have hx₀ : x₀ ∈ A := hA.isPathConnected.nonempty.some_mem
    have hSub : Subsingleton (HomotopyGroup (Fin (m + 1)) A ⟨x₀, hx₀⟩) :=
      hA.subsingleton_homotopyGroup (by omega) (by omega) ⟨x₀, hx₀⟩
    obtain ⟨a, rfl⟩ := mk_surjective x; obtain ⟨b, rfl⟩ := mk_surjective y
    apply (toRelHomotopyGroup hx₀).injective
    change toRelHomotopyGroup hx₀ (mul (mk a) (mk b)) = toRelHomotopyGroup hx₀ (mul (mk b) (mk a))
    simp only [mul_mk_eq, toRelHomotopyGroup_concat]
    exact RelHomotopyGroup.mul_comm_of_subsingleton (X := basedPair hx₀) hSub _ _

theorem mul_mk [hA : IsFreeHomotopyBase (m + 2) X A] (a b : FreeRelCube (m + 2) X A)
    (v : C(I^(Fin (m + 2)), A)) (hv0 hv1) : mk a * mk b = mk (a.concat b v hv0 hv1) := by
  have hx₀ := hA.isPathConnected.nonempty.some_mem
  apply (toRelHomotopyGroup hx₀).injective
  change toRelHomotopyGroup hx₀ (mul (mk a) (mk b)) = _
  rw [mul_mk_eq, toRelHomotopyGroup_concat, toRelHomotopyGroup_concat]

theorem one_eq_mk_const [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    (1 : FreeHomotopyGroup (m + 2) X A) = mk (FreeRelCube.const hx₀) := by
  have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
  apply (toRelHomotopyGroup hx₀).injective
  rw [show toRelHomotopyGroup (m := m) hx₀ 1 = 1 from by
      rw [RelHomotopyGroup.one_eq_default]
      exact RelHomotopyGroup.pairClass_eq_default_of_range_subset
        (fun _ ⟨_, hw⟩ ↦ hw ▸ hA.isPathConnected.nonempty.some_mem),
    RelHomotopyGroup.one_eq_default]
  exact (RelHomotopyGroup.pairClass_eq_default_of_range_subset (fun _ ⟨_, hw⟩ ↦ hw ▸ hx₀)).symm

@[simp]
theorem inv_mk [hA : IsFreeHomotopyBase (m + 2) X A] (a : FreeRelCube (m + 2) X A) :
    (mk a)⁻¹ = mk a.symmLast :=
  rfl

/-- Multiplicative isomorphism `FreeHomotopyGroup (m + 2) X A ≃* RelHomotopyGroup (Fin (m + 1))`. -/
def toRelHomotopyGroupMulEquiv [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    FreeHomotopyGroup (m + 2) X A ≃* RelHomotopyGroup (Fin (m + 1)) (basedPair hx₀) where
  toEquiv := toRelHomotopyGroup hx₀
  map_mul' z₁ z₂ := by
    obtain ⟨a, rfl⟩ := mk_surjective z₁; obtain ⟨b, rfl⟩ := mk_surjective z₂
    exact toRelHomotopyGroup_concat hx₀ a b _ _ _

@[simp]
theorem toRelHomotopyGroupMulEquiv_apply [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (z : FreeHomotopyGroup (m + 2) X A) :
    toRelHomotopyGroupMulEquiv hx₀ z = toRelHomotopyGroup hx₀ z := by
  rw [toRelHomotopyGroupMulEquiv.eq_1]; rfl

@[simp]
theorem toRelHomotopyGroupMulEquiv_symm_apply [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (w : RelHomotopyGroup (Fin (m + 1)) (basedPair hx₀)) :
    (toRelHomotopyGroupMulEquiv hx₀).symm w = (toRelHomotopyGroup hx₀).symm w := by
  rw [toRelHomotopyGroupMulEquiv.eq_1]; rfl

theorem toRelHomotopyGroupMulEquiv_mk [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (a : FreeRelCube (m + 2) X A) :
    let _ : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
    toRelHomotopyGroupMulEquiv hx₀ (mk a) =
      RelHomotopyGroup.pairClass (Y := TopCat.of X) (B := A)
        ⟨x₀, hx₀⟩ a.toProd a.toProd_mapsTo :=
  (toRelHomotopyGroupMulEquiv_apply hx₀ (mk a)).trans (toRelHomotopyGroup_mk hx₀ a)

/-- Exercise 6.10 (pointed vs free):
`HomotopyGroup (Fin (m + 2)) X x₀ ≃* FreeHomotopyGroup (m + 2) X A`. -/
def homotopyGroupMulEquiv [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    HomotopyGroup (Fin (m + 2)) X x₀ ≃* FreeHomotopyGroup (m + 2) X A := by
  let eFin := HomotopyGroup.congrMulEquiv (X := X) (x := x₀) (finSuccEquiv (m + 1))
  let hSub : Subsingleton (HomotopyGroup (Fin (m + 1)) A ⟨x₀, hx₀⟩) :=
    hA.subsingleton_homotopyGroup (by omega) (by omega) ⟨x₀, hx₀⟩
  let hBij : Function.Bijective
      (RelHomotopyGroup.ofHomotopyGroupHom (N := Fin (m + 1)) (X := basedPair hx₀)) :=
    ⟨(injective_iff_map_eq_one _).mpr fun a ha ↦ by
        rw [RelHomotopyGroup.ofHomotopyGroupHom_apply, RelHomotopyGroup.one_eq_default,
          ← RelHomotopyGroup.mem_range_homotopyGroupMap_iff] at ha
        rcases ha with ⟨c, rfl⟩
        let eA := HomotopyGroup.congrMulEquiv (X := (basedPair hx₀).pair.snd)
          (x := (basedPair hx₀).basepoint) (finSuccEquiv (m + 1))
        let c' := eA.symm c
        obtain ⟨p, hp⟩ := Quotient.exists_rep c'
        have hc : c = eA c' := (eA.apply_symm_apply c).symm
        have hcomm := ContinuousMap.map_congrMulEquiv
          (X := (basedPair hx₀).pair.snd) (x := (basedPair hx₀).basepoint)
          (Y := (basedPair hx₀).pair.fst)
          (y := (basedPair hx₀).pair.map (basedPair hx₀).basepoint)
          (basedPair hx₀).pair.map.hom rfl (finSuccEquiv (m + 1)) c'
        let p' : Ω^ (Fin (m + 2)) A ⟨x₀, hx₀⟩ := p
        have h1 : HomotopyGroup.map (basedPair hx₀).pair.map.hom rfl c' = 1 := by
          rw [← hp]
          exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere
            (GenLoop.map (ContinuousMap.subtypeVal A) rfl p')).mpr
            (GenLoop.toSphere_map (ContinuousMap.subtypeVal A) rfl p' ▸
              hA.nullhomotopic_sphere_ambient (GenLoop.toSphere p'))
        calc HomotopyGroup.map (basedPair hx₀).pair.map.hom rfl c
            = HomotopyGroup.map (basedPair hx₀).pair.map.hom rfl (eA c') := congrArg _ hc
          _ = HomotopyGroup.congrMulEquiv (finSuccEquiv (m + 1))
                (HomotopyGroup.map (basedPair hx₀).pair.map.hom rfl c') := hcomm
          _ = HomotopyGroup.congrMulEquiv (finSuccEquiv (m + 1)) 1 := congrArg _ h1
          _ = 1 := map_one _,
      fun y ↦ by
        obtain ⟨x, hx⟩ :=
          RelHomotopyGroup.surjective_ofHomotopyGroup_of_subsingleton (X := basedPair hx₀) hSub y
        exact ⟨x, by rwa [RelHomotopyGroup.ofHomotopyGroupHom_apply]⟩⟩
  exact (eFin.trans (MulEquiv.ofBijective _ hBij)).trans (toRelHomotopyGroupMulEquiv hx₀).symm

@[simp]
theorem homotopyGroupMulEquiv_mk [hA : IsFreeHomotopyBase (m + 2) X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (γ : Ω^ (Fin (m + 2)) X x₀) :
    homotopyGroupMulEquiv hx₀ ⟦γ⟧ =
      mk ⟨γ.1, fun z hz ↦ (γ.2 z hz).symm ▸ hx₀⟩ := by
  have : SimplyConnectedSpace A := hA.simplyConnectedSpace (by omega)
  apply (toRelHomotopyGroup hx₀).injective
  let p := RelGenLoop.ofGenLoop (X := basedPair hx₀) (GenLoop.congr x₀ (finSuccEquiv (m + 1)) γ)
  have happly : toRelHomotopyGroup hx₀ (homotopyGroupMulEquiv hx₀ ⟦γ⟧) =
      RelHomotopyGroup.mk p := by
    simp only [homotopyGroupMulEquiv]
    change toRelHomotopyGroup hx₀ ((toRelHomotopyGroup hx₀).symm _) = _
    rw [(toRelHomotopyGroup hx₀).apply_symm_apply]
    refine (RelHomotopyGroup.ofHomotopyGroupHom_apply _).trans ?_
    exact (congrArg (RelHomotopyGroup.ofHomotopyGroup (X := basedPair hx₀))
      (HomotopyGroup.congrMulEquiv_mk (finSuccEquiv (m + 1)) γ)).trans
      (RelHomotopyGroup.ofHomotopyGroup_mk (X := basedPair hx₀)
        (GenLoop.congr x₀ (finSuccEquiv (m + 1)) γ))
  rw [happly]
  let c : FreeRelCube (m + 2) X A := ⟨γ.1, fun z hz ↦ (γ.2 z hz).symm ▸ hx₀⟩
  have heq : c.toProd = p.1 := by
    ext ⟨s, t⟩
    have hp : p.1 (s, t) = (GenLoop.congr x₀ (finSuccEquiv (m + 1)) γ)
        ((piOptionEquivProdHomeomorph fun _ ↦ I).symm (s, t)) :=
      (congrFun (RelGenLoop.coe_coe p) (s, t)).trans (RelGenLoop.ofGenLoop_apply _ _)
    change γ.1 ((cubeSplitHomeomorph (m + 1)).symm (s, t)) = p.1 (s, t)
    rw [hp, GenLoop.congr_apply, cubeSplitHomeomorph_symm_apply]
    apply congrArg γ.1; ext i
    refine Fin.cases ?_ ?_ i <;>
      simp [piOptionEquivProdHomeomorph_symm_apply_none,
        piOptionEquivProdHomeomorph_symm_apply_some]
  have hhom : p.1.HomotopicWith c.toProd
      (fun f ↦ MapsTo f (Cube.prodBoundary (Fin (m + 1))) A) := by
    rw [← heq]; exact .refl c.toProd c.toProd_mapsTo
  exact (RelHomotopyGroup.pairClass_coe p (heq ▸ c.toProd_mapsTo)).symm.trans
    (RelHomotopyGroup.pairClass_eq_of_homotopicWith c.toProd_mapsTo hhom)

/-- Natural inclusion homomorphism `πₙ(X, B) →* πₙ(X, A)` for `B ⊆ A` (`n = m + 2`). -/
def mapSubsetHom [hB : IsFreeHomotopyBase (m + 2) X B] [hA : IsFreeHomotopyBase (m + 2) X A]
    (hBA : B ⊆ A) : FreeHomotopyGroup (m + 2) X B →* FreeHomotopyGroup (m + 2) X A where
  toFun := Quotient.lift (s := freeRelCubeSetoid (m + 2) X B) (fun a ↦ mk (a.ofSubset hBA))
    (fun _ _ ⟨H⟩ ↦ sound ⟨⟨H.toHomotopy, fun t z hz ↦ hBA (H.prop t hz)⟩⟩)
  map_one' := by
    change mk ((FreeRelCube.const hB.isPathConnected.nonempty.some_mem).ofSubset hBA) = 1
    rw [one_eq_mk_const (hBA hB.isPathConnected.nonempty.some_mem)]; rfl
  map_mul' z₁ z₂ := by
    obtain ⟨a, rfl⟩ := mk_surjective z₁; obtain ⟨b, rfl⟩ := mk_surjective z₂
    let h := FreeRelCube.exists_bridging_homotopy a b
    rw [mul_mk a b h.choose h.choose_spec.1 h.choose_spec.2]
    change mk ((a.concat b h.choose h.choose_spec.1 h.choose_spec.2).ofSubset hBA) =
      mk (a.ofSubset hBA) * mk (b.ofSubset hBA)
    rw [mul_mk (a.ofSubset hBA) (b.ofSubset hBA) ((ContinuousMap.inclusion hBA).comp h.choose)
      h.choose_spec.1 h.choose_spec.2]
    refine congrArg (mk (A := A)) (FreeRelCube.ext fun z ↦ ?_)
    change (cubeTransAt (Fin.last m) _ _ _) (cubeSplitHomeomorph (m + 1) z) =
      (cubeTransAt (Fin.last m) _ _ _) (cubeSplitHomeomorph (m + 1) z)
    simp only [cubeTransAt_apply]
    split_ifs <;> rfl

@[simp]
theorem mapSubsetHom_mk [IsFreeHomotopyBase (m + 2) X B] [IsFreeHomotopyBase (m + 2) X A]
    (hBA : B ⊆ A) (a : FreeRelCube (m + 2) X B) :
    mapSubsetHom hBA (mk a) = mk (a.ofSubset hBA) := by
  rw [mapSubsetHom.eq_1]; rfl

/-- Exercise 6.10 (`B ⊆ A`): `FreeHomotopyGroup (m + 2) X B ≃* FreeHomotopyGroup (m + 2) X A`. -/
def mulEquivOfSubset [hB : IsFreeHomotopyBase (m + 2) X B] [hA : IsFreeHomotopyBase (m + 2) X A]
    (hBA : B ⊆ A) : FreeHomotopyGroup (m + 2) X B ≃* FreeHomotopyGroup (m + 2) X A := by
  have hx₀B := hB.isPathConnected.nonempty.some_mem
  have hcomp :
      (mapSubsetHom hBA : FreeHomotopyGroup (m + 2) X B → FreeHomotopyGroup (m + 2) X A) ∘
        homotopyGroupMulEquiv hx₀B = homotopyGroupMulEquiv (hBA hx₀B) := by
    funext x; obtain ⟨γ, rfl⟩ := Quotient.exists_rep x
    change mapSubsetHom hBA (homotopyGroupMulEquiv hx₀B ⟦γ⟧) = homotopyGroupMulEquiv (hBA hx₀B) ⟦γ⟧
    rw [homotopyGroupMulEquiv_mk, homotopyGroupMulEquiv_mk]; rfl
  exact MulEquiv.ofBijective (mapSubsetHom hBA)
    ((Function.Bijective.of_comp_iff (mapSubsetHom hBA)
      (homotopyGroupMulEquiv hx₀B).bijective).mp
      (hcomp.symm ▸ (homotopyGroupMulEquiv (hBA hx₀B)).bijective))

@[simp]
theorem mulEquivOfSubset_apply [IsFreeHomotopyBase (m + 2) X B] [IsFreeHomotopyBase (m + 2) X A]
    (hBA : B ⊆ A) (z : FreeHomotopyGroup (m + 2) X B) :
    mulEquivOfSubset hBA z = mapSubsetHom hBA z := by
  rw [mulEquivOfSubset.eq_1]; rfl

theorem mulEquivOfSubset_mk [IsFreeHomotopyBase (m + 2) X B] [IsFreeHomotopyBase (m + 2) X A]
    (hBA : B ⊆ A) (a : FreeRelCube (m + 2) X B) :
    mulEquivOfSubset hBA (mk a) = mk (a.ofSubset hBA) :=
  (mulEquivOfSubset_apply hBA (mk a)).trans (mapSubsetHom_mk hBA a)

/-- Corollary 6.11: if `A` and `B` satisfy `IsFreeHomotopyBase (m + 2)` and `(A ∩ B).Nonempty`,
then `FreeHomotopyGroup (m + 2) X A ≃* FreeHomotopyGroup (m + 2) X B`. -/
def mulEquivOfInterNonempty [IsFreeHomotopyBase (m + 2) X A] [IsFreeHomotopyBase (m + 2) X B]
    (hAB : (A ∩ B).Nonempty) : FreeHomotopyGroup (m + 2) X A ≃* FreeHomotopyGroup (m + 2) X B :=
  let hx₀ := hAB.some_mem
  (mulEquivOfSubset (Set.singleton_subset_iff.mpr hx₀.1)).symm.trans
    (mulEquivOfSubset (Set.singleton_subset_iff.mpr hx₀.2))

end FreeHomotopyGroup

/-! ### Compiling counterexample for Formalization Note 4 (`README.md`) -/

/-- Counterexample (Formalization Note 4, `README.md`): for `n = 2`, `X = D²`, and `A = ∂D² ≅ S¹`,
`A` is path-connected, every sphere map `Sᵏ → A` (`k ≤ 2`) is null-homotopic in `X`, and
`π₂(X, x₀)` is trivial, yet there exists `a : FreeRelCube 2 X A` not pair-homotopic in `(X, A)`
to any constant map. -/
theorem printedHigherConnectivityInX_counterexample :
    let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let A : Set X := {x | ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1}
    ∃ (x₀ : X) (hx₀ : x₀ ∈ A),
      IsPathConnected A ∧
      (∀ (k : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, A)),
        ((ContinuousMap.subtypeVal A).comp f).Nullhomotopic) ∧
      Subsingleton (HomotopyGroup (Fin 2) X x₀) ∧
      ∃ a : FreeRelCube 2 X A, ¬ a.RelHomotopic (FreeRelCube.const hx₀) := by
  intro X A
  have hXcontr : ContractibleSpace X :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hsX (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      (s : EuclideanSpace ℝ (Fin 2)) ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, mem_sphere_zero_iff_norm.mp s.2]
  let eSA : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ A :=
    { toFun := fun s ↦ ⟨⟨s.1, hsX s⟩, mem_sphere_zero_iff_norm.mp s.2⟩
      invFun := fun x ↦ ⟨x.1.1, mem_sphere_zero_iff_norm.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk hsX).subtype_mk
        (fun s ↦ mem_sphere_zero_iff_norm.mp s.2)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun x ↦ mem_sphere_zero_iff_norm.mpr x.2) }
  have hApc : PathConnectedSpace A :=
    (eSA.symm.trans EuclideanSpace.sphereHomeomorphCircle).symm.surjective.pathConnectedSpace
      (eSA.symm.trans EuclideanSpace.sphereHomeomorphCircle).symm.continuous
  let x₀ : X := (eSA (sphereNorthPole 1)).1
  have hx₀ : x₀ ∈ A := (eSA (sphereNorthPole 1)).2
  refine ⟨x₀, hx₀, isPathConnected_iff_pathConnectedSpace.mpr hApc,
    fun _ f ↦ ((contractible_iff_id_nullhomotopic X).mp hXcontr).comp_left
      ((ContinuousMap.subtypeVal A).comp f),
    HomotopyGroup.subsingleton_of_contractibleSpace, ?_⟩
  let a : FreeRelCube 2 X A :=
    ⟨⟨fun y ↦ ((diskHomeomorphCube.{0} 2).symm y).down,
      continuous_induced_dom.comp (diskHomeomorphCube.{0} 2).symm.continuous⟩,
      fun y hy ↦ (norm_down_diskHomeomorphCube_symm_eq_one_iff y).mpr hy⟩
  refine ⟨a, fun ⟨H⟩ ↦ TauCeti.not_contractibleSpace_sphere
    (E := EuclideanSpace ℝ (Fin 2)) ((contractible_iff_id_nullhomotopic _).mpr ?_)⟩
  let sToCube : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, I^(Fin 2)) :=
    ⟨fun s ↦ diskHomeomorphCube.{0} 2 ⟨(eSA s).1⟩,
      (diskHomeomorphCube.{0} 2).continuous.comp
        (continuous_induced_rng.mpr (continuous_subtype_val.comp eSA.continuous))⟩
  have hmem (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      sToCube s ∈ Cube.boundary (Fin 2) :=
    (diskHomeomorphCube_mem_boundary_iff (n := 2) _).mpr
      ((mem_range_diskBoundaryInclusion_iff _).mpr (mem_sphere_zero_iff_norm.mp s.2))
  refine ⟨eSA.symm ⟨x₀, hx₀⟩, ⟨{
    toFun := fun p ↦ eSA.symm ⟨H (p.1, sToCube p.2), H.prop p.1 (hmem p.2)⟩
    continuous_toFun := eSA.symm.continuous.comp
      ((H.continuous.comp
        (continuous_fst.prodMk (sToCube.continuous.comp continuous_snd))).subtype_mk _)
    map_zero_left := fun s ↦ by
      apply eSA.injective; apply Subtype.ext; apply Subtype.ext
      have h0 : H (0, sToCube s) = a (sToCube s) := H.apply_zero (sToCube s)
      change (H (0, sToCube s) : EuclideanSpace ℝ (Fin 2)) = s.1
      rw [h0]
      have h1 : (diskHomeomorphCube.{0} 2).symm (sToCube s) = ULift.up (eSA s).1 :=
        (diskHomeomorphCube.{0} 2).symm_apply_apply (ULift.up (eSA s).1 : TopCat.disk.{0} 2)
      change (((diskHomeomorphCube.{0} 2).symm (sToCube s)).down : EuclideanSpace ℝ (Fin 2)) = s.1
      rw [h1]; rfl
    map_one_left := fun s ↦ by
      apply eSA.injective; apply Subtype.ext
      change H (1, sToCube s) = x₀
      exact H.apply_one (sToCube s) }⟩⟩

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

private theorem contractibleSpace_singleton_prod_Icc {Y : Type*} [TopologicalSpace Y] (p₀ : Y)
    {a b : ℝ} (hab : a ≤ b) :
    ContractibleSpace ↥({p₀} ×ˢ Set.Icc a b) := by
  let e : ↥({p₀} ×ˢ Set.Icc a b) ≃ₜ Set.Icc a b :=
    { toFun := fun x ↦ ⟨x.1.2, x.2.2⟩
      invFun := fun y ↦ ⟨(p₀, y.1), Set.mk_mem_prod rfl y.2⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext (Set.mem_singleton_iff.mp x.2.1).symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  have : ContractibleSpace (Set.Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, Set.left_mem_Icc.mpr hab⟩
  exact e.contractibleSpace

private theorem nontrivial_singleton_prod_Icc {Y : Type*} (p₀ : Y) {a b : ℝ} (hab : a < b) :
    Nontrivial ↥({p₀} ×ˢ Set.Icc a b) :=
  ⟨⟨⟨(p₀, a), ⟨rfl, Set.left_mem_Icc.mpr hab.le⟩⟩,
    ⟨(p₀, b), ⟨rfl, Set.right_mem_Icc.mpr hab.le⟩⟩,
    fun h ↦ hab.ne (congrArg (fun x ↦ x.1.2) h)⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `X = S² × ℝ` with overlapping
nontrivial contractible intervals `A = {p₀} × [0, 2]`, `B = {p₀} × [1, 3]`, and
`C = {p₀} × [1, 2]`, showing that `IsFreeHomotopyBase 2 X A`, `IsFreeHomotopyBase 2 X B`,
`IsFreeHomotopyBase 2 X C`, and `Nontrivial (FreeHomotopyGroup 2 X A)` hold simultaneously. -/
theorem freeHomotopyGroup_nondegenerate_witness :
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let X := S2 × ℝ
    let p₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp [S2]⟩
    let A : Set X := {p₀} ×ˢ Set.Icc (0 : ℝ) 2
    let B : Set X := {p₀} ×ˢ Set.Icc (1 : ℝ) 3
    let C : Set X := {p₀} ×ˢ Set.Icc (1 : ℝ) 2
    IsFreeHomotopyBase 2 X A ∧
      IsFreeHomotopyBase 2 X B ∧
      IsFreeHomotopyBase 2 X C ∧
      Nontrivial A ∧ Nontrivial B ∧ Nontrivial C ∧
      A ≠ B ∧ C ⊆ A ∧ C ≠ A ∧ (A ∩ B).Nonempty ∧
      Nontrivial (FreeHomotopyGroup 2 X A) := by
  intro S2 X p₀ A B C
  have hAc : ContractibleSpace A := contractibleSpace_singleton_prod_Icc p₀ (by norm_num)
  have hBc : ContractibleSpace B := contractibleSpace_singleton_prod_Icc p₀ (by norm_num)
  have hCc : ContractibleSpace C := contractibleSpace_singleton_prod_Icc p₀ (by norm_num)
  have hA : IsFreeHomotopyBase 2 X A := IsFreeHomotopyBase.of_contractibleSpace 2 A
  have hB : IsFreeHomotopyBase 2 X B := IsFreeHomotopyBase.of_contractibleSpace 2 B
  have hC : IsFreeHomotopyBase 2 X C := IsFreeHomotopyBase.of_contractibleSpace 2 C
  have hAnt : Nontrivial A := nontrivial_singleton_prod_Icc p₀ (by norm_num)
  have hBnt : Nontrivial B := nontrivial_singleton_prod_Icc p₀ (by norm_num)
  have hCnt : Nontrivial C := nontrivial_singleton_prod_Icc p₀ (by norm_num)
  have hABne : A ≠ B := fun h ↦ by
    have hmem : (p₀, (0 : ℝ)) ∈ B := h ▸ ⟨rfl, by norm_num⟩
    linarith [hmem.2.1]
  have hCA : C ⊆ A := fun _ hx ↦ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  have hCAne : C ≠ A := fun h ↦ by
    have hmem : (p₀, (0 : ℝ)) ∈ C := h.symm ▸ ⟨rfl, by norm_num⟩
    linarith [hmem.2.1]
  have hABinter : (A ∩ B).Nonempty := ⟨(p₀, 1), ⟨rfl, by norm_num⟩, ⟨rfl, by norm_num⟩⟩
  have hx₀ : (p₀, (0 : ℝ)) ∈ A := ⟨rfl, by norm_num⟩
  let sec : C(S2, X) := ⟨fun s ↦ (s, (0 : ℝ)), continuous_id.prodMk continuous_const⟩
  let proj : C(X, S2) := ⟨Prod.fst, continuous_fst⟩
  have hinj : Function.Injective
      (HomotopyGroup.map (N := Fin 2) (x := p₀) (y := (p₀, (0 : ℝ))) sec rfl) := by
    intro a b hab
    have h1 := HomotopyGroup.map_map_of_comp_eq_id (N := Fin 2)
      proj sec rfl rfl (ContinuousMap.ext fun _ ↦ rfl) a
    have h2 := HomotopyGroup.map_map_of_comp_eq_id (N := Fin 2)
      proj sec rfl rfl (ContinuousMap.ext fun _ ↦ rfl) b
    rw [← h1, ← h2, hab]
  have hS2nt : Nontrivial (HomotopyGroup (Fin 2) S2 p₀) :=
    TauCeti.nontrivial_homotopyGroup_sphere (n := 0)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) p₀
  have hXnt : Nontrivial (HomotopyGroup (Fin 2) X (p₀, (0 : ℝ))) := hinj.nontrivial
  have hFnt : Nontrivial (FreeHomotopyGroup 2 X A) :=
    (FreeHomotopyGroup.homotopyGroupMulEquiv (m := 0) hx₀).injective.nontrivial
  exact ⟨hA, hB, hC, hAnt, hBnt, hCnt, hABne, hCA, hCAne, hABinter, hFnt⟩

end Papers.arxiv_2408_02785
