module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v2), https://arxiv.org/abs/2408.02785v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.AlgebraicTopology.UniversalCover.Basic

import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Geometry.Sphere.Circle
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Homotopy.GenLoop.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.Path

/-!
# Free Fundamental Group and Universal Cover over a Base Subset

This module formalizes the first part of Section 6 (`\section{Free homotopy groups}`,
`main.tex` lines 495–532) of Jerzy Dydak, *Splitting of homotopy idempotents revisited*,
`arXiv:2408.02785v2`. Given a path-connected subset `A ⊆ X` such that every map `S¹ → A` is
null-homotopic in `X`, we construct the free fundamental group `FreeFundamentalGroup X A`
(Exercises 6.2–6.4, Corollary 6.5) and the basepoint-free universal cover `FreeUniversalCover X A`
with its deck action (Exercise 6.6), establishing canonical isomorphisms with the pointed
fundamental group and pointed universal cover as well as naturality under subset inclusions and
non-disjoint intersections. All declarations in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes (Note 3, `README.md`)

In the definition of `π₁(X, A)` (`main.tex` lines 498–500), the printed relation asks for paths
`u, v` in `A` joining `a(1)` to `b(0)` and `b(1)` to `a(1)` with `a * u * b * v ≃ a` rel
endpoints. Even for `A = {1}` on `X = Circle`, this reduces to `a * b ≃ a`, which is not
reflexive (`printedFreeRelPathFormula_not_reflexive`). The repaired relation
(`FreeRelPath.RelHomotopic`, equivalent to pair homotopy of maps `(I, ∂I) → (X, A)`) asks for `u`
from `a(0)` to `b(0)` and `v` from `b(1)` to `a(1)` in `A` such that `u * b * v ≃ a` rel
endpoints.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open CategoryTheory Set Topology TauCeti
open scoped unitInterval Topology.Homotopy

universe u

private theorem path_trans_congr_apply {X : Type*} [TopologicalSpace X] {x₁ y₁ z₁ x₂ y₂ z₂ : X}
    (p₁ : Path x₁ y₁) (q₁ : Path y₁ z₁) (p₂ : Path x₂ y₂) (q₂ : Path y₂ z₂)
    (hp : ∀ τ, p₁ τ = p₂ τ) (hq : ∀ τ, q₁ τ = q₂ τ) (t : I) :
    (p₁.trans q₁) t = (p₂.trans q₂) t := by
  simp only [Path.trans_apply]; split_ifs <;> [exact hp _; exact hq _]

private theorem map_trans_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {x y z : X} (p : Path x y) (q : Path y z) :
    (p.trans q).map hf = (p.map hf).trans (q.map hf) := by
  ext t; simp [Path.trans_apply]

private theorem path_homotopic_of_quot {X : Type*} [TopologicalSpace X] {x y : X}
    {p q : Path x y} (h : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q) :
    p.Homotopic q := Path.Homotopic.Quotient.eq.mp h

/-! ### Base subset condition for the free fundamental group -/

/-- Standing hypothesis on a subset `A ⊆ X` for the free fundamental group: `A` is path-connected
and every continuous map from the unit circle sphere into `A` is null-homotopic in `X`. -/
class IsFreeFundamentalBase (X : Type u) [TopologicalSpace X] (A : Set X) : Prop where
  isPathConnected : IsPathConnected A
  nullhomotopic_sphere :
    ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, A),
      ((ContinuousMap.subtypeVal A).comp f).Nullhomotopic

theorem isFreeFundamentalBase_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsFreeFundamentalBase X A ↔
      IsPathConnected A ∧
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, A),
          ((ContinuousMap.subtypeVal A).comp f).Nullhomotopic :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp]
theorem isFreeFundamentalBase_iff_circle {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsFreeFundamentalBase X A ↔
      IsPathConnected A ∧
        ∀ f : C(Circle, A), ((ContinuousMap.subtypeVal A).comp f).Nullhomotopic := by
  rw [isFreeFundamentalBase_iff]
  let sToC : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    EuclideanSpace.sphereHomeomorphCircle
  let cToS : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    EuclideanSpace.sphereHomeomorphCircle.symm
  refine and_congr_right fun _ ↦ ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · exact (by ext z; simp [sToC, cToS] :
      (((ContinuousMap.subtypeVal A).comp (f.comp sToC)).comp cToS) =
        (ContinuousMap.subtypeVal A).comp f) ▸ (h (f.comp sToC)).comp_left cToS
  · exact (by ext z; simp [sToC, cToS] :
      (((ContinuousMap.subtypeVal A).comp (f.comp cToS)).comp sToC) =
        (ContinuousMap.subtypeVal A).comp f) ▸ (h (f.comp cToS)).comp_left sToC

theorem isFreeFundamentalBase_iff_loop_homotopic {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsFreeFundamentalBase X A ↔
      IsPathConnected A ∧
        ∀ (a₀ : A) (γ : Path a₀ a₀),
          (γ.map continuous_subtype_val).Homotopic (Path.refl (a₀ : X)) := by
  rw [isFreeFundamentalBase_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a₀ γ ↦ ?_, fun h f ↦ ?_⟩
  · let p : Ω^ (Fin 1) A a₀ := (genLoopEquivOfUnique (Fin 1)).symm γ
    have h1 := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere
      (GenLoop.map (ContinuousMap.subtypeVal A) rfl p)).mpr
      (GenLoop.toSphere_map (ContinuousMap.subtypeVal A) rfl p ▸ h (GenLoop.toSphere p))
    have hfg := congrArg (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)) h1
    have hmap : genLoopEquivOfUnique (Fin 1) (GenLoop.map (ContinuousMap.subtypeVal A) rfl p) =
        γ.map continuous_subtype_val := by
      ext t
      exact (GenLoop.map_apply (ContinuousMap.subtypeVal A) rfl p (fun _ ↦ t)).trans
        (congrArg Subtype.val (DFunLike.congr_fun
          ((genLoopEquivOfUnique (Fin 1)).apply_symm_apply γ) t))
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk _) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (a₀ : X))) at hfg
    rw [hmap] at hfg; exact Quotient.exact (congrArg CategoryTheory.End.asHom hfg)
  · let a₀ : A := f (sphereNorthPole 1)
    let p : Ω^ (Fin 1) A a₀ := (GenLoop.sphereEquiv 1 A a₀).symm ⟨f, rfl⟩
    have hto : GenLoop.toSphere p = f := by
      rw [← GenLoop.coe_sphereEquiv_apply p, Equiv.apply_symm_apply]
    rw [← hto, ← GenLoop.toSphere_map (ContinuousMap.subtypeVal A) rfl p,
      ← HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere]
    apply (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).injective; ext
    change Path.Homotopic.Quotient.mk
        (genLoopEquivOfUnique (Fin 1) (GenLoop.map (ContinuousMap.subtypeVal A) rfl p)) =
      Path.Homotopic.Quotient.mk (Path.refl (a₀ : X))
    have hmap : genLoopEquivOfUnique (Fin 1) (GenLoop.map (ContinuousMap.subtypeVal A) rfl p) =
        (genLoopEquivOfUnique (Fin 1) p).map continuous_subtype_val := by
      ext t; exact GenLoop.map_apply (ContinuousMap.subtypeVal A) rfl p (fun _ ↦ t)
    exact hmap ▸ Quotient.sound (h a₀ (genLoopEquivOfUnique (Fin 1) p))

theorem IsFreeFundamentalBase.loop_homotopic_refl {X : Type u} [TopologicalSpace X] {A : Set X}
    [hA : IsFreeFundamentalBase X A] {a₀ : A} (γ : Path a₀ a₀) :
    (γ.map continuous_subtype_val).Homotopic (Path.refl (a₀ : X)) :=
  (isFreeFundamentalBase_iff_loop_homotopic.mp hA).2 a₀ γ

theorem IsFreeFundamentalBase.path_homotopic_in_space {X : Type u} [TopologicalSpace X]
    {A : Set X} [IsFreeFundamentalBase X A] {a₀ a₁ : A} (u v : Path a₀ a₁) :
    (u.map continuous_subtype_val).Homotopic (v.map continuous_subtype_val) :=
  Path.Homotopic.of_trans_symm <|
    (by ext t; simp [Path.trans_apply] : (u.map continuous_subtype_val).trans
      (v.map continuous_subtype_val).symm = (u.trans v.symm).map continuous_subtype_val) ▸
      IsFreeFundamentalBase.loop_homotopic_refl (u.trans v.symm)

theorem IsFreeFundamentalBase.of_simplyConnectedSpace {X : Type u} [TopologicalSpace X]
    {A : Set X} [SimplyConnectedSpace A] : IsFreeFundamentalBase X A :=
  isFreeFundamentalBase_iff_loop_homotopic.mpr
    ⟨isPathConnected_iff_pathConnectedSpace.mpr inferInstance, fun a₀ γ ↦
      (SimplyConnectedSpace.paths_homotopic γ (Path.refl a₀)).map (ContinuousMap.subtypeVal A)⟩

theorem IsFreeFundamentalBase.of_contractibleSpace {X : Type u} [TopologicalSpace X]
    (A : Set X) [ContractibleSpace A] : IsFreeFundamentalBase X A :=
  IsFreeFundamentalBase.of_simplyConnectedSpace

instance IsFreeFundamentalBase.singleton {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IsFreeFundamentalBase X {x₀} :=
  IsFreeFundamentalBase.of_contractibleSpace {x₀}

/-! ### Relative paths and the free fundamental group -/

/-- A continuous map `a : (I, ∂I) → (X, A)`, i.e., a path in `X` with both endpoints in `A`. -/
structure FreeRelPath (X : Type u) [TopologicalSpace X] (A : Set X) where
  /-- The underlying continuous map `I → X`. -/
  toContinuousMap : C(I, X)
  zero_mem : toContinuousMap 0 ∈ A
  one_mem : toContinuousMap 1 ∈ A

namespace FreeRelPath

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

instance instFunLike : FunLike (FreeRelPath X A) I X where
  coe a := a.toContinuousMap
  coe_injective a b h := by cases a; cases b; congr; exact DFunLike.coe_injective h

@[simp]
theorem coe_toContinuousMap (a : FreeRelPath X A) : ⇑a.toContinuousMap = a := rfl

@[simp]
theorem mk_apply (f : C(I, X)) (h0 : f 0 ∈ A) (h1 : f 1 ∈ A) (t : I) :
    (⟨f, h0, h1⟩ : FreeRelPath X A) t = f t := rfl

@[ext]
theorem ext {a b : FreeRelPath X A} (h : ∀ t, a t = b t) : a = b := DFunLike.ext a b h

/-- Initial point of `a` in the base subset `A`. -/
abbrev startPt (a : FreeRelPath X A) : A := ⟨a 0, a.zero_mem⟩

/-- Terminal point of `a` in the base subset `A`. -/
abbrev endPt (a : FreeRelPath X A) : A := ⟨a 1, a.one_mem⟩

/-- Underlying path in `X` from `a 0` to `a 1`. -/
@[expose] def toPath (a : FreeRelPath X A) : Path (a 0) (a 1) where
  toContinuousMap := a.toContinuousMap
  source' := rfl
  target' := rfl

@[simp]
theorem toPath_apply (a : FreeRelPath X A) (t : I) : a.toPath t = a t := rfl

/-- Construct a `FreeRelPath` from a `Path x y` with `x, y ∈ A`. -/
@[expose] def ofPath {x y : X} (hx : x ∈ A) (hy : y ∈ A) (p : Path x y) : FreeRelPath X A where
  toContinuousMap := p.toContinuousMap
  zero_mem := by simpa using hx
  one_mem := by simpa using hy

@[simp]
theorem ofPath_apply {x y : X} (hx : x ∈ A) (hy : y ∈ A) (p : Path x y) (t : I) :
    ofPath hx hy p t = p t := rfl

/-- Constant relative path at `x₀ ∈ A`. -/
@[expose] def const {x₀ : X} (hx₀ : x₀ ∈ A) : FreeRelPath X A :=
  ofPath hx₀ hx₀ (Path.refl x₀)

@[simp]
theorem const_apply {x₀ : X} (hx₀ : x₀ ∈ A) (t : I) : const hx₀ t = x₀ := rfl

/-- Reversed relative path. -/
@[expose] def symm (a : FreeRelPath X A) : FreeRelPath X A :=
  ofPath a.one_mem a.zero_mem a.toPath.symm

@[simp]
theorem symm_apply (a : FreeRelPath X A) (t : I) : a.symm t = a (σ t) := rfl

/-- Inclusion of base subsets `B ⊆ A` on relative paths. -/
@[expose] def ofSubset (hBA : B ⊆ A) (a : FreeRelPath X B) : FreeRelPath X A where
  toContinuousMap := a.toContinuousMap
  zero_mem := hBA a.zero_mem
  one_mem := hBA a.one_mem

@[simp]
theorem ofSubset_apply (hBA : B ⊆ A) (a : FreeRelPath X B) (t : I) :
    a.ofSubset hBA t = a t := rfl

/-- Three-way concatenation `a * v * b` along a connecting path `v` in `A` from `a 1` to `b 0`. -/
@[expose] def concat (a b : FreeRelPath X A) (v : Path a.endPt b.startPt) : FreeRelPath X A :=
  ofPath a.zero_mem b.one_mem ((a.toPath.trans (v.map continuous_subtype_val)).trans b.toPath)

@[simp]
theorem concat_apply (a b : FreeRelPath X A) (v : Path a.endPt b.startPt) (t : I) :
    a.concat b v t = ((a.toPath.trans (v.map continuous_subtype_val)).trans b.toPath) t := rfl

/-- Repaired homotopy relation on relative paths `(I, ∂I) → (X, A)`: there exist paths `u` in `A`
from `a 0` to `b 0` and `v` in `A` from `b 1` to `a 1` such that `u * b * v` is homotopic to `a`
relative to `{0, 1}` in `X`. -/
def RelHomotopic (a b : FreeRelPath X A) : Prop :=
  ∃ (u : Path a.startPt b.startPt) (v : Path b.endPt a.endPt),
    ((u.map continuous_subtype_val).trans
      (b.toPath.trans (v.map continuous_subtype_val))).Homotopic a.toPath

theorem relHomotopic_iff {a b : FreeRelPath X A} :
    a.RelHomotopic b ↔
      ∃ (u : Path a.startPt b.startPt) (v : Path b.endPt a.endPt),
        ((u.map continuous_subtype_val).trans
          (b.toPath.trans (v.map continuous_subtype_val))).Homotopic a.toPath :=
  Iff.rfl

/-- Pair-homotopy characterization of `FreeRelPath.RelHomotopic`: `a` and `b` are related iff
they are homotopic through continuous maps sending `0` and `1` into `A`. -/
theorem relHomotopic_iff_homotopicWith {a b : FreeRelPath X A} :
    a.RelHomotopic b ↔
      a.toContinuousMap.HomotopicWith b.toContinuousMap (fun f ↦ f 0 ∈ A ∧ f 1 ∈ A) := by
  constructor
  · rintro ⟨u, v, h⟩
    let uX := u.map continuous_subtype_val; let vX := v.map continuous_subtype_val
    obtain ⟨H₀⟩ := h.symm
    have h₁ : a.toContinuousMap.HomotopicWith (uX.trans (b.toPath.trans vX)).toContinuousMap
        (fun f ↦ f 0 ∈ A ∧ f 1 ∈ A) :=
      ⟨{ toHomotopy := H₀.toHomotopy
         prop' := fun s ↦ ⟨(H₀.prop s 0 (Or.inl rfl)).symm ▸ a.zero_mem,
           (H₀.prop s 1 (Or.inr rfl)).symm ▸ a.one_mem⟩ }⟩
    have hidx (s t : I) : (s : ℝ) / 2 + (1 - 3 / 4 * (s : ℝ)) * (t : ℝ) ∈ I :=
      ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2], by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩
    have hhalf (x : I) : (x : ℝ) / 2 ∈ I := ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    refine h₁.trans ⟨{
      toFun := fun p ↦ (uX.trans (b.toPath.trans vX))
        ⟨(p.1 : ℝ) / 2 + (1 - 3 / 4 * (p.1 : ℝ)) * (p.2 : ℝ), hidx p.1 p.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t ↦ congrArg (uX.trans (b.toPath.trans vX)) (Subtype.ext (by simp))
      map_one_left := fun t ↦ by
        rw [show (⟨((1 : I) : ℝ) / 2 + (1 - 3 / 4 * ((1 : I) : ℝ)) * (t : ℝ), hidx 1 t⟩ : I) =
              ⟨1 / 2 + (t : ℝ) / 4, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ from
            Subtype.ext (by simp; ring),
          Path.trans_apply_of_eq_two_mul_sub_one uX (b.toPath.trans vX) ⟨(t : ℝ) / 2, hhalf t⟩
            (by simp; ring),
          Path.trans_apply_of_eq_two_mul b.toPath vX t (by simp; ring)]; rfl
      prop' := fun s ↦ ⟨by
        rw [ContinuousMap.coe_mk, show (⟨(s : ℝ) / 2 + (1 - 3 / 4 * (s : ℝ)) * ((0 : I) : ℝ),
            hidx s 0⟩ : I) = ⟨(s : ℝ) / 2, hhalf s⟩ from Subtype.ext (by simp),
          Path.trans_apply_of_eq_two_mul uX (b.toPath.trans vX) s (by simp; ring)]
        exact (u s).2, by
        have hq : 1 - (s : ℝ) / 4 ∈ I := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
        have hq2 : 1 - (s : ℝ) / 2 ∈ I := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
        rw [ContinuousMap.coe_mk, show (⟨(s : ℝ) / 2 + (1 - 3 / 4 * (s : ℝ)) * ((1 : I) : ℝ),
            hidx s 1⟩ : I) = ⟨1 - (s : ℝ) / 4, hq⟩ from Subtype.ext (by simp; ring),
          Path.trans_apply_of_eq_two_mul_sub_one uX (b.toPath.trans vX) ⟨1 - (s : ℝ) / 2, hq2⟩
            (by simp; ring),
          Path.trans_apply_of_eq_two_mul_sub_one b.toPath vX (σ s) (by simp; ring)]
        exact (v (σ s)).2⟩ }⟩
  · rintro ⟨H⟩
    let u : Path a.startPt b.startPt :=
      ⟨⟨fun s ↦ ⟨H (s, 0), (H.prop s).1⟩, by fun_prop⟩,
        Subtype.ext (H.apply_zero 0), Subtype.ext (H.apply_one 0)⟩
    let vRev : Path a.endPt b.endPt :=
      ⟨⟨fun s ↦ ⟨H (s, 1), (H.prop s).2⟩, by fun_prop⟩,
        Subtype.ext (H.apply_zero 1), Subtype.ext (H.apply_one 1)⟩
    refine ⟨u, vRev.symm, ?_⟩
    let mid (s : I) : Path ((u.map continuous_subtype_val) s)
        ((vRev.map continuous_subtype_val) s) := ⟨⟨fun t ↦ H (s, t), by fun_prop⟩, rfl, rfl⟩
    let pathAt (s : I) : Path (a 0) (a 1) :=
      (((u.map continuous_subtype_val).initialSegmentFamily s).trans (mid s)).trans
        ((vRev.map continuous_subtype_val).initialSegmentFamily s).symm
    have hcont : Continuous fun p : I × I ↦ pathAt p.1 p.2 :=
      Path.trans_continuous_family
        (fun s ↦ ((u.map continuous_subtype_val).initialSegmentFamily s).trans (mid s))
        (Path.trans_continuous_family _ (Path.continuous_initialSegmentFamily_uncurry _)
          mid H.continuous)
        (fun s ↦ ((vRev.map continuous_subtype_val).initialSegmentFamily s).symm)
        ((Path.continuous_initialSegmentFamily_uncurry (vRev.map continuous_subtype_val)).comp
          (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
    have hp0 : pathAt 0 = ((Path.refl (a 0)).trans a.toPath).trans (Path.refl (a 1)) := by
      ext t; exact path_trans_congr_apply _ _ _ _ (path_trans_congr_apply _ _ _ _
        (fun _ ↦ by rw [Path.initialSegmentFamily_zero]; rfl)
        (fun τ ↦ (H.apply_zero τ).trans (toPath_apply a τ).symm))
        (fun _ ↦ by rw [Path.symm_apply, Path.initialSegmentFamily_zero]; rfl) t
    have hp1 : pathAt 1 = ((u.map continuous_subtype_val).trans b.toPath).trans
        (vRev.symm.map continuous_subtype_val) := by
      ext t; exact path_trans_congr_apply _ _ _ _ (path_trans_congr_apply _ _ _ _
        (fun _ ↦ by rw [Path.initialSegmentFamily_one]; rfl)
        (fun τ ↦ (H.apply_one τ).trans (toPath_apply b τ).symm))
        (fun _ ↦ by rw [Path.symm_apply, Path.initialSegmentFamily_one]; rfl) t
    have hhom : (pathAt 0).Homotopic (pathAt 1) :=
      Path.homotopic_of_continuous_square (fun p ↦ pathAt p.1 p.2) hcont
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s ↦ (pathAt s).source) (fun s ↦ (pathAt s).target)
    have h0 : (pathAt 0).Homotopic a.toPath := hp0.symm ▸
      ((Path.Homotopic.refl_trans a.toPath).hcomp (Path.Homotopic.refl _)).trans
        (Path.Homotopic.trans_refl a.toPath)
    exact (Path.Homotopic.trans_assoc _ _ _).symm.trans (hp1 ▸ hhom.symm.trans h0)

@[refl] theorem RelHomotopic.refl (a : FreeRelPath X A) : a.RelHomotopic a :=
  relHomotopic_iff_homotopicWith.mpr (ContinuousMap.HomotopicWith.refl _ ⟨a.zero_mem, a.one_mem⟩)

@[symm] theorem RelHomotopic.symm {a b : FreeRelPath X A} (h : a.RelHomotopic b) :
    b.RelHomotopic a :=
  relHomotopic_iff_homotopicWith.mpr (relHomotopic_iff_homotopicWith.mp h).symm

@[trans] theorem RelHomotopic.trans {a b c : FreeRelPath X A} (h₁ : a.RelHomotopic b)
    (h₂ : b.RelHomotopic c) : a.RelHomotopic c :=
  relHomotopic_iff_homotopicWith.mpr
    ((relHomotopic_iff_homotopicWith.mp h₁).trans (relHomotopic_iff_homotopicWith.mp h₂))

theorem equivalence_relHomotopic : Equivalence (@RelHomotopic X _ A) :=
  ⟨RelHomotopic.refl, RelHomotopic.symm, RelHomotopic.trans⟩

theorem toContinuousMap_homotopicWith_of_path_homotopic {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    {p q : Path x y} (h : p.Homotopic q) :
    p.toContinuousMap.HomotopicWith q.toContinuousMap (fun f ↦ f 0 ∈ A ∧ f 1 ∈ A) := by
  obtain ⟨H⟩ := h
  exact ⟨{ toHomotopy := H.toHomotopy
           prop' := fun s ↦ ⟨by change H (s, 0) ∈ A; rw [H.eq_fst s (.inl rfl)]; simpa using hx,
             by change H (s, 1) ∈ A; rw [H.eq_fst s (.inr rfl)]; simpa using hy⟩ }⟩

private theorem concat_zero (a b : FreeRelPath X A) (v : Path a.endPt b.startPt) :
    (a.concat b v) 0 = a 0 :=
  ((a.toPath.trans (v.map continuous_subtype_val)).trans b.toPath).source

private theorem concat_one (a b : FreeRelPath X A) (v : Path a.endPt b.startPt) :
    (a.concat b v) 1 = b 1 :=
  ((a.toPath.trans (v.map continuous_subtype_val)).trans b.toPath).target

/-- Soundness of three-way concatenation `a * v * b` up to `RelHomotopic`: the relative homotopy
class is independent of both the connecting path `v` in `A` and the representatives `a, b`. -/
theorem concat_relHomotopic [IsFreeFundamentalBase X A]
    {a₁ a₂ b₁ b₂ : FreeRelPath X A} (ha : a₁.RelHomotopic a₂) (hb : b₁.RelHomotopic b₂)
    (w₁ : Path a₁.endPt b₁.startPt) (w₂ : Path a₂.endPt b₂.startPt) :
    (a₁.concat b₁ w₁).RelHomotopic (a₂.concat b₂ w₂) := by
  rcases ha with ⟨ua, va, ha⟩; rcases hb with ⟨ub, vb, hb⟩
  let uA := ua.map continuous_subtype_val; let vA := va.map continuous_subtype_val
  let uB := ub.map continuous_subtype_val; let vB := vb.map continuous_subtype_val
  let w₁X := w₁.map continuous_subtype_val; let w₂X := w₂.map continuous_subtype_val
  have hmid : (vA.trans (w₁X.trans uB)).Homotopic w₂X := by
    have h := IsFreeFundamentalBase.path_homotopic_in_space (va.trans (w₁.trans ub)) w₂
    rwa [map_trans_path, map_trans_path] at h
  have hpath : (uA.trans (((a₂.toPath.trans w₂X).trans b₂.toPath).trans vB)).Homotopic
      ((a₁.toPath.trans w₁X).trans b₁.toPath) := by
    apply path_homotopic_of_quot
    have hqa : Path.Homotopic.Quotient.mk a₁.toPath = (Path.Homotopic.Quotient.mk uA).trans
        ((Path.Homotopic.Quotient.mk a₂.toPath).trans (Path.Homotopic.Quotient.mk vA)) :=
      Quotient.sound ha.symm
    have hqb : Path.Homotopic.Quotient.mk b₁.toPath = (Path.Homotopic.Quotient.mk uB).trans
        ((Path.Homotopic.Quotient.mk b₂.toPath).trans (Path.Homotopic.Quotient.mk vB)) :=
      Quotient.sound hb.symm
    have hqm : (Path.Homotopic.Quotient.mk vA).trans ((Path.Homotopic.Quotient.mk w₁X).trans
        (Path.Homotopic.Quotient.mk uB)) = Path.Homotopic.Quotient.mk w₂X := by
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.mpr hmid
    simp only [Path.Homotopic.Quotient.mk_trans]
    rw [hqa, hqb, ← hqm]; simp only [Path.Homotopic.Quotient.trans_assoc]
  have h01 := concat_zero a₁ b₁ w₁; have h02 := concat_zero a₂ b₂ w₂
  have h12 := concat_one a₂ b₂ w₂; have h11 := concat_one a₁ b₁ w₁
  refine ⟨ua.cast (Subtype.ext h01) (Subtype.ext h02),
    vb.cast (Subtype.ext h12) (Subtype.ext h11), ?_⟩
  have hL : (((ua.cast (Subtype.ext h01) (Subtype.ext h02) :
        Path (a₁.concat b₁ w₁).startPt (a₂.concat b₂ w₂).startPt).map
        continuous_subtype_val).trans
      ((a₂.concat b₂ w₂).toPath.trans ((vb.cast (Subtype.ext h12) (Subtype.ext h11) :
        Path (a₂.concat b₂ w₂).endPt (a₁.concat b₁ w₁).endPt).map continuous_subtype_val))) =
      (uA.trans (((a₂.toPath.trans w₂X).trans b₂.toPath).trans vB)).cast h01 h11 := by
    ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl)
      (fun τ ↦ path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) τ) t
  have hR : (a₁.concat b₁ w₁).toPath =
      ((a₁.toPath.trans w₁X).trans b₁.toPath).cast h01 h11 := by ext _; rfl
  rw [hL, hR]; exact hpath.pathCast h01 h11

theorem symm_relHomotopic {a b : FreeRelPath X A} (h : a.RelHomotopic b) :
    a.symm.RelHomotopic b.symm := by
  rw [relHomotopic_iff_homotopicWith] at h ⊢; obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun p ↦ H (p.1, σ p.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun t ↦ H.apply_zero (σ t)
           map_one_left := fun t ↦ H.apply_one (σ t)
           prop' := fun s ↦ ⟨by simpa using (H.prop s).2, by simpa using (H.prop s).1⟩ }⟩

end FreeRelPath

/-! ### The free fundamental group `π₁(X, A)` -/

/-- Setoid on relative paths `(I, ∂I) → (X, A)` given by `FreeRelPath.RelHomotopic`. -/
@[expose] def freeRelPathSetoid (X : Type u) [TopologicalSpace X] (A : Set X) :
    Setoid (FreeRelPath X A) where
  r := FreeRelPath.RelHomotopic
  iseqv := FreeRelPath.equivalence_relHomotopic

/-- The free fundamental group `π₁(X, A)` of a pair `(X, A)` with `A` path-connected and all
loops in `A` null-homotopic in `X`. -/
@[expose] def FreeFundamentalGroup (X : Type u) [TopologicalSpace X] (A : Set X) : Type u :=
  Quotient (freeRelPathSetoid X A)

namespace FreeFundamentalGroup

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

/-- Quotient constructor `FreeRelPath X A → FreeFundamentalGroup X A`. -/
@[expose] def mk (a : FreeRelPath X A) : FreeFundamentalGroup X A :=
  Quotient.mk (freeRelPathSetoid X A) a

theorem mk_surjective : Function.Surjective (@mk X _ A) :=
  Quotient.mk_surjective

@[simp]
theorem mk_eq_mk_iff {a b : FreeRelPath X A} : mk a = mk b ↔ a.RelHomotopic b :=
  Quotient.eq

theorem sound {a b : FreeRelPath X A} (h : a.RelHomotopic b) : mk a = mk b :=
  mk_eq_mk_iff.mpr h

/-- Canonical path in `A` between any two points of `A`. -/
def joinA [hA : IsFreeFundamentalBase X A]
    {a b : X} (ha : a ∈ A) (hb : b ∈ A) : Path (⟨a, ha⟩ : A) ⟨b, hb⟩ :=
  let j := hA.isPathConnected.joinedIn a ha b hb
  Path.codRestrict j.somePath (fun t ↦ j.somePath_mem t)

theorem const_relHomotopic_const [hA : IsFreeFundamentalBase X A] {x₀ x₁ : X}
    (hx₀ : x₀ ∈ A) (hx₁ : x₁ ∈ A) :
    (FreeRelPath.const hx₀).RelHomotopic (FreeRelPath.const hx₁) := by
  let uA : Path (⟨x₀, hx₀⟩ : A) ⟨x₁, hx₁⟩ := joinA hx₀ hx₁
  let u := uA.map continuous_subtype_val
  exact ⟨uA, uA.symm, ((Path.Homotopic.refl u).hcomp (Path.Homotopic.refl_trans u.symm)).trans
    (Path.Homotopic.trans_symm u)⟩

/-- Any relative path in `FreeRelPath X A` is `RelHomotopic` to a loop at `x₀ ∈ A`. -/
theorem exists_relHomotopic_ofPath_loop [hA : IsFreeFundamentalBase X A]
    {x₀ : X} (hx₀ : x₀ ∈ A) (a : FreeRelPath X A) :
    ∃ γ : Path x₀ x₀, a.RelHomotopic (FreeRelPath.ofPath hx₀ hx₀ γ) := by
  let u₀ : Path a.startPt ⟨x₀, hx₀⟩ := joinA a.zero_mem hx₀
  let v₀ : Path ⟨x₀, hx₀⟩ a.endPt := (joinA a.one_mem hx₀).symm
  let uX := u₀.map continuous_subtype_val
  let vX := v₀.map continuous_subtype_val
  let γ : Path x₀ x₀ := (uX.symm.trans a.toPath).trans vX.symm
  have h0 : (FreeRelPath.ofPath hx₀ hx₀ γ).startPt = ⟨x₀, hx₀⟩ := Subtype.ext γ.source
  have h1 : (FreeRelPath.ofPath hx₀ hx₀ γ).endPt = ⟨x₀, hx₀⟩ := Subtype.ext γ.target
  refine ⟨γ, u₀.cast rfl h0, v₀.cast h1 rfl, ?_⟩
  have hq : (uX.trans (γ.trans vX)).Homotopic a.toPath := by
    apply path_homotopic_of_quot
    simp only [γ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have heq : (((u₀.cast rfl h0).map continuous_subtype_val).trans
      ((FreeRelPath.ofPath hx₀ hx₀ γ).toPath.trans
        ((v₀.cast h1 rfl).map continuous_subtype_val))) =
      uX.trans (γ.trans vX) := by
    ext t
    exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl)
      (fun τ ↦ path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) τ) t
  exact heq.symm ▸ hq

/-- Two loops at `x₀ ∈ A` are `RelHomotopic` in `(X, A)` iff they are `Path.Homotopic` in `X`. -/
theorem relHomotopic_ofPath_loop_iff [hA : IsFreeFundamentalBase X A]
    {x₀ : X} (hx₀ : x₀ ∈ A) {γ₁ γ₂ : Path x₀ x₀} :
    (FreeRelPath.ofPath hx₀ hx₀ γ₁).RelHomotopic (FreeRelPath.ofPath hx₀ hx₀ γ₂) ↔
      γ₁.Homotopic γ₂ := by
  refine ⟨fun ⟨u, v, h⟩ ↦ ?_, fun h ↦ FreeRelPath.relHomotopic_iff_homotopicWith.mpr
    (FreeRelPath.toContinuousMap_homotopicWith_of_path_homotopic hx₀ hx₀ h)⟩
  have h01 : (⟨x₀, hx₀⟩ : A) = (FreeRelPath.ofPath hx₀ hx₀ γ₁).startPt := Subtype.ext γ₁.source.symm
  have h02 : (⟨x₀, hx₀⟩ : A) = (FreeRelPath.ofPath hx₀ hx₀ γ₂).startPt := Subtype.ext γ₂.source.symm
  have h12 : (⟨x₀, hx₀⟩ : A) = (FreeRelPath.ofPath hx₀ hx₀ γ₂).endPt := Subtype.ext γ₂.target.symm
  have h11 : (⟨x₀, hx₀⟩ : A) = (FreeRelPath.ofPath hx₀ hx₀ γ₁).endPt := Subtype.ext γ₁.target.symm
  have hu := IsFreeFundamentalBase.loop_homotopic_refl (u.cast h01 h02)
  have hv := IsFreeFundamentalBase.loop_homotopic_refl (v.cast h12 h11)
  have hL : ((u.map continuous_subtype_val).trans
      ((FreeRelPath.ofPath hx₀ hx₀ γ₂).toPath.trans (v.map continuous_subtype_val))) =
      (((u.cast h01 h02).map continuous_subtype_val).trans
        (γ₂.trans ((v.cast h12 h11).map continuous_subtype_val))).cast γ₁.source γ₁.target := by
    ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl)
      (fun τ ↦ path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) τ) t
  have hR : (FreeRelPath.ofPath hx₀ hx₀ γ₁).toPath = γ₁.cast γ₁.source γ₁.target := by ext _; rfl
  rw [hL, hR] at h
  have h' : (((u.cast h01 h02).map continuous_subtype_val).trans
      (γ₂.trans ((v.cast h12 h11).map continuous_subtype_val))).Homotopic γ₁ := by
    convert h.pathCast γ₁.source.symm γ₁.target.symm using 1 <;> ext _ <;> rfl
  exact h'.symm.trans
    ((Path.Homotopic.hcomp hu (Path.Homotopic.hcomp (Path.Homotopic.refl γ₂) hv)).trans
      ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl γ₂)))

private theorem exists_op_fromPath {x₀ : X} (g : (FundamentalGroup X x₀)ᵐᵒᵖ) :
    ∃ γ : Path x₀ x₀,
      g = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  induction g using MulOpposite.rec' with | h p =>
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  exact ⟨γ, congrArg MulOpposite.op (CategoryTheory.End.ext hγ.symm)⟩

/-- Canonical bijection `(FundamentalGroup X x₀)ᵐᵒᵖ ≃ FreeFundamentalGroup X A` for `x₀ ∈ A`. -/
def ofFundamentalGroupOpEquiv [hA : IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    (FundamentalGroup X x₀)ᵐᵒᵖ ≃ FreeFundamentalGroup X A :=
  Equiv.ofBijective
    (fun g ↦ Quotient.liftOn (s := Path.Homotopic.setoid x₀ x₀) g.unop.toPath
      (fun γ ↦ mk (FreeRelPath.ofPath hx₀ hx₀ γ))
      (fun _ _ h ↦ sound ((relHomotopic_ofPath_loop_iff hx₀).mpr h)))
    ⟨fun g₁ g₂ h ↦ by
      obtain ⟨γ₁, rfl⟩ := exists_op_fromPath g₁; obtain ⟨γ₂, rfl⟩ := exists_op_fromPath g₂
      apply MulOpposite.unop_injective; apply CategoryTheory.End.ext
      exact Path.Homotopic.Quotient.eq.mpr
        ((relHomotopic_ofPath_loop_iff hx₀).mp (mk_eq_mk_iff.mp h)),
    fun z ↦ by
      obtain ⟨a, rfl⟩ := mk_surjective z
      obtain ⟨γ, hγ⟩ := exists_relHomotopic_ofPath_loop hx₀ a
      exact ⟨MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)),
        (sound hγ).symm⟩⟩

@[simp] theorem ofFundamentalGroupOpEquiv_mk [IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (γ : Path x₀ x₀) :
    ofFundamentalGroupOpEquiv hx₀ (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ))) = mk (FreeRelPath.ofPath hx₀ hx₀ γ) := by rfl

theorem mk_concat_eq [hA : IsFreeFundamentalBase X A]
    (a b : FreeRelPath X A) (v : Path a.endPt b.startPt) :
    mk (a.concat b v) = mk (a.concat b (joinA a.one_mem b.zero_mem)) :=
  sound (FreeRelPath.concat_relHomotopic (FreeRelPath.RelHomotopic.refl a)
    (FreeRelPath.RelHomotopic.refl b) v (joinA a.one_mem b.zero_mem))

theorem mul_wellDefined [hA : IsFreeFundamentalBase X A] (a₁ b₁ a₂ b₂ : FreeRelPath X A)
    (ha : (freeRelPathSetoid X A).r a₁ a₂) (hb : (freeRelPathSetoid X A).r b₁ b₂) :
    mk (a₁.concat b₁ (joinA a₁.one_mem b₁.zero_mem)) =
      mk (a₂.concat b₂ (joinA a₂.one_mem b₂.zero_mem)) :=
  sound (FreeRelPath.concat_relHomotopic ha hb _ _)

theorem inv_wellDefined (a₁ a₂ : FreeRelPath X A) (h : (freeRelPathSetoid X A).r a₁ a₂) :
    mk a₁.symm = mk a₂.symm := sound (FreeRelPath.symm_relHomotopic h)

/-- Multiplication on `FreeFundamentalGroup X A` induced by `[a] * [b] = [a * v * b]`. -/
@[expose] def mul [hA : IsFreeFundamentalBase X A] (z₁ z₂ : FreeFundamentalGroup X A) :
    FreeFundamentalGroup X A :=
  Quotient.lift₂ (s₁ := freeRelPathSetoid X A) (s₂ := freeRelPathSetoid X A)
    (fun a b ↦ mk (a.concat b (joinA a.one_mem b.zero_mem))) mul_wellDefined z₁ z₂

/-- Inversion on `FreeFundamentalGroup X A` induced by `[a]⁻¹ = [a.symm]`. -/
@[expose] def inv (z : FreeFundamentalGroup X A) : FreeFundamentalGroup X A :=
  Quotient.lift (s := freeRelPathSetoid X A) (fun a ↦ mk a.symm) inv_wellDefined z

private theorem ofFundamentalGroupOpEquiv_mul [hA : IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (g₁ g₂ : (FundamentalGroup X x₀)ᵐᵒᵖ) :
    ofFundamentalGroupOpEquiv hx₀ (g₁ * g₂) =
      mul (ofFundamentalGroupOpEquiv hx₀ g₁) (ofFundamentalGroupOpEquiv hx₀ g₂) := by
  obtain ⟨γ₁, rfl⟩ := exists_op_fromPath g₁; obtain ⟨γ₂, rfl⟩ := exists_op_fromPath g₂
  have hmul : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)) *
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₂)) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁.trans γ₂))) := by
    apply MulOpposite.unop_injective; apply CategoryTheory.End.ext
    exact (Path.Homotopic.Quotient.mk_trans γ₁ γ₂).symm
  rw [hmul, ofFundamentalGroupOpEquiv_mk, ofFundamentalGroupOpEquiv_mk,
    ofFundamentalGroupOpEquiv_mk]
  change mk (FreeRelPath.ofPath hx₀ hx₀ (γ₁.trans γ₂)) =
    mk ((FreeRelPath.ofPath hx₀ hx₀ γ₁).concat (FreeRelPath.ofPath hx₀ hx₀ γ₂) _)
  let v0 : Path (FreeRelPath.ofPath hx₀ hx₀ γ₁).endPt (FreeRelPath.ofPath hx₀ hx₀ γ₂).startPt :=
    (Path.refl (⟨x₀, hx₀⟩ : A)).cast (Subtype.ext γ₁.target) (Subtype.ext γ₂.source)
  rw [← mk_concat_eq _ _ v0, show (FreeRelPath.ofPath hx₀ hx₀ γ₁).concat
      (FreeRelPath.ofPath hx₀ hx₀ γ₂) v0 =
      FreeRelPath.ofPath hx₀ hx₀ ((γ₁.trans (Path.refl x₀)).trans γ₂) by
    ext t; exact path_trans_congr_apply _ _ _ _
      (fun τ ↦ path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) τ) (fun _ ↦ rfl) t]
  exact sound ((relHomotopic_ofPath_loop_iff hx₀).mpr
    (Path.Homotopic.hcomp (Path.Homotopic.trans_refl γ₁).symm (Path.Homotopic.refl γ₂)))

private theorem ofFundamentalGroupOpEquiv_inv [hA : IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (g : (FundamentalGroup X x₀)ᵐᵒᵖ) :
    ofFundamentalGroupOpEquiv hx₀ g⁻¹ = inv (ofFundamentalGroupOpEquiv hx₀ g) := by
  obtain ⟨γ, rfl⟩ := exists_op_fromPath g
  have hinv : (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) := by
    apply MulOpposite.unop_injective; apply CategoryTheory.End.ext
    exact (Path.Homotopic.Quotient.mk_symm γ).symm
  rw [hinv, ofFundamentalGroupOpEquiv_mk, ofFundamentalGroupOpEquiv_mk]
  exact congrArg mk (FreeRelPath.ext fun _ ↦ rfl)

instance instGroup [hA : IsFreeFundamentalBase X A] : Group (FreeFundamentalGroup X A) where
  mul := mul
  one := mk (FreeRelPath.const hA.isPathConnected.nonempty.some_mem)
  inv := inv
  mul_assoc a b c := by
    let hx₀ := hA.isPathConnected.nonempty.some_mem
    obtain ⟨a, rfl⟩ := (ofFundamentalGroupOpEquiv hx₀).surjective a
    obtain ⟨b, rfl⟩ := (ofFundamentalGroupOpEquiv hx₀).surjective b
    obtain ⟨c, rfl⟩ := (ofFundamentalGroupOpEquiv hx₀).surjective c
    change mul (mul _ _) _ = mul _ (mul _ _)
    rw [← ofFundamentalGroupOpEquiv_mul, ← ofFundamentalGroupOpEquiv_mul,
      ← ofFundamentalGroupOpEquiv_mul, ← ofFundamentalGroupOpEquiv_mul, mul_assoc]
  one_mul a := by
    let hx₀ := hA.isPathConnected.nonempty.some_mem
    obtain ⟨a, rfl⟩ := (ofFundamentalGroupOpEquiv hx₀).surjective a
    change mul (ofFundamentalGroupOpEquiv hx₀ 1) _ = _
    rw [← ofFundamentalGroupOpEquiv_mul, one_mul]
  mul_one a := by
    let hx₀ := hA.isPathConnected.nonempty.some_mem
    obtain ⟨a, rfl⟩ := (ofFundamentalGroupOpEquiv hx₀).surjective a
    change mul _ (ofFundamentalGroupOpEquiv hx₀ 1) = _
    rw [← ofFundamentalGroupOpEquiv_mul, mul_one]
  inv_mul_cancel a := by
    let hx₀ := hA.isPathConnected.nonempty.some_mem
    obtain ⟨a, rfl⟩ := (ofFundamentalGroupOpEquiv hx₀).surjective a
    change mul (inv _) _ = ofFundamentalGroupOpEquiv hx₀ 1
    rw [← ofFundamentalGroupOpEquiv_inv, ← ofFundamentalGroupOpEquiv_mul, inv_mul_cancel]

theorem mul_mk [hA : IsFreeFundamentalBase X A]
    (a b : FreeRelPath X A) (v : Path a.endPt b.startPt) : mk a * mk b = mk (a.concat b v) :=
  (mk_concat_eq a b v).symm

theorem one_eq_mk_const [hA : IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    (1 : FreeFundamentalGroup X A) = mk (FreeRelPath.const hx₀) :=
  sound (const_relHomotopic_const _ hx₀)

@[simp] theorem inv_mk [hA : IsFreeFundamentalBase X A] (a : FreeRelPath X A) :
    (mk a)⁻¹ = mk a.symm := rfl

/-- Exercise 6.4 (pointed vs free): `FreeFundamentalGroup X A ≃* (FundamentalGroup X x₀)ᵐᵒᵖ`. -/
def mulEquivFundamentalGroupOp [hA : IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    FreeFundamentalGroup X A ≃* (FundamentalGroup X x₀)ᵐᵒᵖ :=
  ({ toEquiv := ofFundamentalGroupOpEquiv hx₀
     map_mul' := ofFundamentalGroupOpEquiv_mul hx₀ } :
    (FundamentalGroup X x₀)ᵐᵒᵖ ≃* FreeFundamentalGroup X A).symm

@[simp] theorem mulEquivFundamentalGroupOp_symm_mk [IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (γ : Path x₀ x₀) :
    (mulEquivFundamentalGroupOp hx₀).symm
      (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      mk (FreeRelPath.ofPath hx₀ hx₀ γ) := by rfl

/-- Comparison isomorphism `FundamentalGroup X x₀ ≃* FreeFundamentalGroup X A` matching
`FundamentalGroup`'s `End` order via inversion `(·)⁻¹ : Gᵐᵒᵖ ≃* G`. -/
def fundamentalGroupMulEquiv [hA : IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    FundamentalGroup X x₀ ≃* FreeFundamentalGroup X A :=
  (MulEquiv.inv' (FundamentalGroup X x₀)).trans (mulEquivFundamentalGroupOp hx₀).symm

/-- Evaluation of `fundamentalGroupMulEquiv` on a pointed loop `γ` at `x₀ ∈ A` (reversing `γ`
because `FundamentalGroup` composes loops in categorical `End` order). -/
@[simp] theorem fundamentalGroupMulEquiv_mk [IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (γ : Path x₀ x₀) :
    fundamentalGroupMulEquiv hx₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      mk (FreeRelPath.ofPath hx₀ hx₀ γ.symm) := by
  change (mulEquivFundamentalGroupOp hx₀).symm
    (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹) = _
  rw [show (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm) from
    CategoryTheory.End.ext (Path.Homotopic.Quotient.mk_symm γ).symm]
  exact mulEquivFundamentalGroupOp_symm_mk hx₀ γ.symm

private theorem mapSubset_wellDefined (hBA : B ⊆ A) (a b : FreeRelPath X B)
    (h : (freeRelPathSetoid X B).r a b) : mk (a.ofSubset hBA) = mk (b.ofSubset hBA) := by
  rw [mk_eq_mk_iff, FreeRelPath.relHomotopic_iff_homotopicWith]
  obtain ⟨H⟩ := FreeRelPath.relHomotopic_iff_homotopicWith.mp h
  exact ⟨⟨H.toHomotopy, fun s ↦ ⟨hBA (H.prop s).1, hBA (H.prop s).2⟩⟩⟩

/-- Inclusion homomorphism `π₁(X, B) →* π₁(X, A)` for `B ⊆ A`. -/
def mapSubsetHom [hB : IsFreeFundamentalBase X B] [hA : IsFreeFundamentalBase X A]
    (hBA : B ⊆ A) : FreeFundamentalGroup X B →* FreeFundamentalGroup X A where
  toFun := Quotient.lift (s := freeRelPathSetoid X B) (fun a ↦ mk (a.ofSubset hBA))
    (mapSubset_wellDefined hBA)
  map_one' := by
    change mk ((FreeRelPath.const hB.isPathConnected.nonempty.some_mem).ofSubset hBA) = 1
    rw [one_eq_mk_const (hBA hB.isPathConnected.nonempty.some_mem)]
    exact congrArg (mk (A := A)) (FreeRelPath.ext fun _ ↦ rfl)
  map_mul' z₁ z₂ := by
    obtain ⟨a, rfl⟩ := mk_surjective z₁; obtain ⟨b, rfl⟩ := mk_surjective z₂
    change mk ((a.concat b (joinA (A := B) a.one_mem b.zero_mem)).ofSubset hBA) =
      mk (a.ofSubset hBA) * mk (b.ofSubset hBA)
    rw [mul_mk (a.ofSubset hBA) (b.ofSubset hBA)
      ((joinA (A := B) a.one_mem b.zero_mem).map (ContinuousMap.inclusion hBA).continuous)]
    exact congrArg (mk (A := A)) (FreeRelPath.ext fun _ ↦ rfl)

@[simp] theorem mapSubsetHom_mk [IsFreeFundamentalBase X B] [IsFreeFundamentalBase X A]
    (hBA : B ⊆ A) (a : FreeRelPath X B) :
    mapSubsetHom hBA (mk a) = mk (a.ofSubset hBA) := by rfl

/-- Exercise 6.4 (`B ⊆ A`): the natural inclusion `π₁(X, B) ≃* π₁(X, A)` is an isomorphism. -/
def mulEquivOfSubset [hB : IsFreeFundamentalBase X B] [hA : IsFreeFundamentalBase X A]
    (hBA : B ⊆ A) : FreeFundamentalGroup X B ≃* FreeFundamentalGroup X A := by
  have hx₀B := hB.isPathConnected.nonempty.some_mem
  have hcomp : (mapSubsetHom hBA : FreeFundamentalGroup X B → FreeFundamentalGroup X A) ∘
      ofFundamentalGroupOpEquiv hx₀B = ofFundamentalGroupOpEquiv (hBA hx₀B) := by
    funext g; obtain ⟨γ, rfl⟩ := exists_op_fromPath g
    exact congrArg (mk (A := A)) (FreeRelPath.ext fun _ ↦ rfl)
  exact MulEquiv.ofBijective (mapSubsetHom hBA)
    ((Function.Bijective.of_comp_iff (mapSubsetHom hBA)
      (ofFundamentalGroupOpEquiv hx₀B).bijective).mp
      (hcomp.symm ▸ (ofFundamentalGroupOpEquiv (hBA hx₀B)).bijective))

theorem mulEquivOfSubset_apply [IsFreeFundamentalBase X B] [IsFreeFundamentalBase X A]
    (hBA : B ⊆ A) (z : FreeFundamentalGroup X B) :
    mulEquivOfSubset hBA z = mapSubsetHom hBA z := by rfl

@[simp] theorem mulEquivOfSubset_mk [IsFreeFundamentalBase X B] [IsFreeFundamentalBase X A]
    (hBA : B ⊆ A) (a : FreeRelPath X B) :
    mulEquivOfSubset hBA (mk a) = mk (a.ofSubset hBA) := by rfl

/-- Corollary 6.5: if `A` and `B` satisfy `IsFreeFundamentalBase` and `A ∩ B` is nonempty,
then `FreeFundamentalGroup X A ≃* FreeFundamentalGroup X B`. -/
def mulEquivOfInterNonempty [IsFreeFundamentalBase X A] [IsFreeFundamentalBase X B]
    (hAB : (A ∩ B).Nonempty) : FreeFundamentalGroup X A ≃* FreeFundamentalGroup X B :=
  let hx₀ := hAB.some_mem
  (mulEquivOfSubset (Set.singleton_subset_iff.mpr hx₀.1)).symm.trans
    (mulEquivOfSubset (Set.singleton_subset_iff.mpr hx₀.2))

end FreeFundamentalGroup

/-! ### Basepoint-free universal cover (Exercise 6.6) -/

/-- A continuous path `a : I → X` starting in `A`, i.e., `a : (I, 0) → (X, A)`. -/
structure FreeBasedPath (X : Type u) [TopologicalSpace X] (A : Set X) where
  /-- The underlying continuous map `I → X`. -/
  toContinuousMap : C(I, X)
  zero_mem : toContinuousMap 0 ∈ A

namespace FreeBasedPath

variable {X : Type u} [TopologicalSpace X] {A : Set X}

instance instFunLike : FunLike (FreeBasedPath X A) I X where
  coe a := a.toContinuousMap
  coe_injective a b h := by cases a; cases b; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toContinuousMap (a : FreeBasedPath X A) : ⇑a.toContinuousMap = a := rfl
@[ext] theorem ext {a b : FreeBasedPath X A} (h : ∀ t, a t = b t) : a = b := DFunLike.ext a b h

/-- Initial point of `a` in `A`. -/
abbrev startPt (a : FreeBasedPath X A) : A := ⟨a 0, a.zero_mem⟩

/-- Convert a `FreeBasedPath` into a `Path (a 0) (a 1)`. -/
@[expose] def toPath (a : FreeBasedPath X A) : Path (a 0) (a 1) := ⟨a.toContinuousMap, rfl, rfl⟩

@[simp] theorem toPath_apply (a : FreeBasedPath X A) (t : I) : a.toPath t = a t := rfl

/-- Append a path `δ : Path (a 1) y` to `a : FreeBasedPath X A`. -/
@[expose] def append (a : FreeBasedPath X A) {y : X} (δ : Path (a 1) y) : FreeBasedPath X A :=
  ⟨(a.toPath.trans δ).toContinuousMap, by simpa using a.zero_mem⟩

@[simp] theorem append_apply (a : FreeBasedPath X A) {y : X} (δ : Path (a 1) y) (t : I) :
    (a.append δ) t = (a.toPath.trans δ) t := rfl

/-- Equivalence relation on `FreeBasedPath X A`: equal endpoint `a 1 = b 1` and existence of a
path `u` in `A` from `a 0` to `b 0` with `u * b ≃ a` rel endpoints in `X`. -/
def RelHomotopic (a b : FreeBasedPath X A) : Prop :=
  ∃ (h1 : a 1 = b 1) (u : Path a.startPt b.startPt),
    ((u.map continuous_subtype_val).trans (b.toPath.cast rfl h1)).Homotopic a.toPath

theorem relHomotopic_equivalence : Equivalence (@RelHomotopic X _ A) := by
  refine ⟨fun a ↦ ⟨rfl, Path.refl _, ?_⟩, fun {a b} ⟨h1, u, h⟩ ↦ ⟨h1.symm, u.symm, ?_⟩,
    fun {a b c} ⟨h1, u, ha⟩ ⟨h2, v, hb⟩ ↦ ⟨h1.trans h2, u.trans v, ?_⟩⟩
  · exact (show ((Path.refl a.startPt).map continuous_subtype_val).trans (a.toPath.cast rfl rfl) =
      (Path.refl (a 0)).trans a.toPath by
      ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) t).symm ▸
      Path.Homotopic.refl_trans a.toPath
  · have h' := h.pathCast rfl h1.symm
    rw [show (((u.map continuous_subtype_val).trans (b.toPath.cast rfl h1)).cast rfl h1.symm) =
        (u.map continuous_subtype_val).trans b.toPath by ext _; rfl] at h'
    apply path_homotopic_of_quot
    rw [show u.symm.map continuous_subtype_val = (u.map continuous_subtype_val).symm by ext _; rfl,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.eq.mpr h', Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  · have hb' := hb.pathCast rfl h1
    rw [show (((v.map continuous_subtype_val).trans (c.toPath.cast rfl h2)).cast rfl h1) =
        (v.map continuous_subtype_val).trans (c.toPath.cast rfl (h1.trans h2)) by
      ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) t] at hb'
    apply path_homotopic_of_quot
    rw [map_trans_path, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.mpr hb', ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr ha

end FreeBasedPath

/-- Setoid on `FreeBasedPath X A` given by `FreeBasedPath.RelHomotopic`. -/
@[expose] def freeBasedPathSetoid (X : Type u) [TopologicalSpace X] (A : Set X) :
    Setoid (FreeBasedPath X A) :=
  ⟨FreeBasedPath.RelHomotopic, FreeBasedPath.relHomotopic_equivalence⟩

/-- Basepoint-free universal cover `X̃_A` constructed from paths `(I, 0) → (X, A)` modulo
homotopy relative to `{1}` keeping `0` in `A` (Exercise 6.6). -/
@[expose] def FreeUniversalCover (X : Type u) [TopologicalSpace X] (A : Set X) : Type u :=
  Quotient (freeBasedPathSetoid X A)

namespace FreeUniversalCover

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- Quotient map `FreeBasedPath X A → FreeUniversalCover X A`. -/
@[expose] def mk (a : FreeBasedPath X A) : FreeUniversalCover X A :=
  Quotient.mk (freeBasedPathSetoid X A) a

theorem mk_surjective : Function.Surjective (@mk X _ A) := Quotient.mk_surjective

theorem proj_wellDefined (a b : FreeBasedPath X A) (h : (freeBasedPathSetoid X A).r a b) :
    a 1 = b 1 := h.1

/-- Endpoint projection `FreeUniversalCover X A → X`. -/
@[expose] def proj (z : FreeUniversalCover X A) : X :=
  Quotient.liftOn (s := freeBasedPathSetoid X A) z (fun a ↦ a 1) proj_wellDefined

@[simp] theorem proj_mk (a : FreeBasedPath X A) : proj (mk a) = a 1 := rfl

private theorem toUniversalCoverAux_wellDefined [IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (a b : FreeBasedPath X A) (hrel : (freeBasedPathSetoid X A).r a b) :
    TauCeti.UniversalCover.mk (a 1) (Path.Homotopic.Quotient.mk
      (((FreeFundamentalGroup.joinA hx₀ a.zero_mem).map
        continuous_subtype_val).trans a.toPath)) =
    TauCeti.UniversalCover.mk (b 1) (Path.Homotopic.Quotient.mk
      (((FreeFundamentalGroup.joinA hx₀ b.zero_mem).map
        continuous_subtype_val).trans b.toPath)) := by
  rcases hrel with ⟨h1, u, h⟩
  have hu : ((FreeFundamentalGroup.joinA hx₀ a.zero_mem).trans u).map
      continuous_subtype_val |>.Homotopic
      ((FreeFundamentalGroup.joinA hx₀ b.zero_mem).map continuous_subtype_val) :=
    IsFreeFundamentalBase.path_homotopic_in_space _ _
  have h' : ((u.map continuous_subtype_val).trans b.toPath).Homotopic
      (a.toPath.cast rfl h1.symm) := by
    have h1' := h.pathCast rfl h1.symm
    rwa [show (((u.map continuous_subtype_val).trans (b.toPath.cast rfl h1)).cast rfl h1.symm) =
      (u.map continuous_subtype_val).trans b.toPath by ext _; rfl] at h1'
  apply UniversalCover.ext h1
  exact (Path.Homotopic.Quotient.cast_heq rfl h1.symm).symm.trans (heq_of_eq (by
    rw [← Path.Homotopic.Quotient.mk_cast,
      show ((((FreeFundamentalGroup.joinA hx₀ a.zero_mem).map continuous_subtype_val).trans
        a.toPath).cast rfl h1.symm) = ((FreeFundamentalGroup.joinA hx₀ a.zero_mem).map
          continuous_subtype_val).trans (a.toPath.cast rfl h1.symm) by
        ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) t,
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.eq.mpr h',
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.mk_trans, ← map_trans_path,
      Path.Homotopic.Quotient.eq.mpr hu, ← Path.Homotopic.Quotient.mk_trans]))

/-- Canonical bijection `FreeUniversalCover X A ≃ TauCeti.UniversalCover x₀` for `x₀ ∈ A`. -/
def toUniversalCoverEquiv [hA : IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    FreeUniversalCover X A ≃ TauCeti.UniversalCover x₀ where
  toFun := Quotient.lift (s := freeBasedPathSetoid X A)
    (fun a ↦ TauCeti.UniversalCover.mk (a 1) (Path.Homotopic.Quotient.mk
      (((FreeFundamentalGroup.joinA hx₀ a.zero_mem).map continuous_subtype_val).trans a.toPath)))
    (toUniversalCoverAux_wellDefined hx₀)
  invFun e := Quotient.liftOn (s := Path.Homotopic.setoid x₀ e.proj) e.path
    (fun p : Path x₀ e.proj ↦ mk ⟨p.toContinuousMap, by simpa using hx₀⟩)
    (fun p₁ p₂ h ↦ Quotient.sound (s := freeBasedPathSetoid X A)
      ⟨p₁.target.trans p₂.target.symm,
       ((Path.refl (⟨x₀, hx₀⟩ : A)).cast (Subtype.ext p₁.source) (Subtype.ext p₂.source) :
         Path (⟨p₁.toContinuousMap, by simpa using hx₀⟩ : FreeBasedPath X A).startPt
           (⟨p₂.toContinuousMap, by simpa using hx₀⟩ : FreeBasedPath X A).startPt), by
        rw [show ((((Path.refl (⟨x₀, hx₀⟩ : A)).cast (Subtype.ext p₁.source)
              (Subtype.ext p₂.source) :
                Path (⟨p₁.toContinuousMap, by simpa using hx₀⟩ : FreeBasedPath X A).startPt
                  (⟨p₂.toContinuousMap, by simpa using hx₀⟩ : FreeBasedPath X A).startPt).map
                continuous_subtype_val).trans
              ((⟨p₂.toContinuousMap, by simpa using hx₀⟩ : FreeBasedPath X A).toPath.cast rfl
                (p₁.target.trans p₂.target.symm))) =
              ((Path.refl x₀).trans p₂).cast p₁.source p₁.target by
            ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) t,
          show (⟨p₁.toContinuousMap, by simpa using hx₀⟩ : FreeBasedPath X A).toPath =
            p₁.cast p₁.source p₁.target by ext _; rfl]
        exact ((Path.Homotopic.refl_trans p₂).trans h.symm).pathCast p₁.source p₁.target⟩)
  left_inv z := by
    obtain ⟨a, rfl⟩ := mk_surjective z
    let p := ((FreeFundamentalGroup.joinA hx₀ a.zero_mem).map
      continuous_subtype_val).trans a.toPath
    let q : FreeBasedPath X A := ⟨p.toContinuousMap, by simpa using hx₀⟩
    refine Quotient.sound (s := freeBasedPathSetoid X A)
      ⟨p.target, ((FreeFundamentalGroup.joinA hx₀ a.zero_mem).cast (Subtype.ext p.source) rfl :
        Path q.startPt a.startPt), ?_⟩
    rw [show ((((FreeFundamentalGroup.joinA hx₀ a.zero_mem).cast (Subtype.ext p.source) rfl :
          Path q.startPt a.startPt).map continuous_subtype_val).trans
          (a.toPath.cast rfl p.target)) = p.cast p.source p.target by
        ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) t,
      show q.toPath = p.cast p.source p.target by ext _; rfl]
  right_inv := by
    rintro ⟨x, q⟩; obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    apply UniversalCover.ext p.target
    have h0 : (⟨x₀, hx₀⟩ : A) = ⟨p 0, p.source.symm ▸ hx₀⟩ := Subtype.ext p.source.symm
    have hloop : ((FreeFundamentalGroup.joinA hx₀ (p.source.symm ▸ hx₀)).cast rfl h0).map
        continuous_subtype_val |>.Homotopic (Path.refl x₀) :=
      IsFreeFundamentalBase.loop_homotopic_refl _
    exact (Path.Homotopic.Quotient.cast_heq rfl p.target.symm).symm.trans (heq_of_eq (by
      change (Path.Homotopic.Quotient.mk _).cast rfl p.target.symm = Path.Homotopic.Quotient.mk p
      rw [← Path.Homotopic.Quotient.mk_cast,
        show ((((FreeFundamentalGroup.joinA hx₀ (p.source.symm ▸ hx₀)).map
            continuous_subtype_val).trans
            (⟨p.toContinuousMap, by simpa using hx₀⟩ : FreeBasedPath X A).toPath).cast rfl
              p.target.symm) = (((FreeFundamentalGroup.joinA hx₀ (p.source.symm ▸ hx₀)).cast
            rfl h0).map continuous_subtype_val).trans p by
          ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) t]
      exact Path.Homotopic.Quotient.eq.mpr
        ((Path.Homotopic.hcomp hloop (Path.Homotopic.refl p)).trans
          (Path.Homotopic.refl_trans p))))

@[simp] theorem toUniversalCoverEquiv_mk [IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A)
    (a : FreeBasedPath X A) :
    toUniversalCoverEquiv hx₀ (mk a) =
      TauCeti.UniversalCover.mk (a 1) (Path.Homotopic.Quotient.mk
        (((FreeFundamentalGroup.joinA hx₀ a.zero_mem).map
          continuous_subtype_val).trans a.toPath)) := by rfl

@[simp] theorem toUniversalCoverEquiv_proj [IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A)
    (z : FreeUniversalCover X A) : UniversalCover.proj (toUniversalCoverEquiv hx₀ z) = proj z := by
  obtain ⟨a, rfl⟩ := mk_surjective z; rfl

private theorem toUniversalCoverEquiv_comp_symm [IsFreeFundamentalBase X A] {x₀ x₁ : X}
    (hx₀ : x₀ ∈ A) (hx₁ : x₁ ∈ A) (e : TauCeti.UniversalCover x₀) :
    toUniversalCoverEquiv hx₁ ((toUniversalCoverEquiv hx₀).symm e) =
      TauCeti.UniversalCover.mk e.proj
        ((Path.Homotopic.Quotient.mk
          ((FreeFundamentalGroup.joinA hx₁ hx₀).map continuous_subtype_val)).trans e.path) := by
  obtain ⟨z, rfl⟩ := (toUniversalCoverEquiv hx₀).surjective e
  rw [(toUniversalCoverEquiv hx₀).symm_apply_apply]; obtain ⟨a, rfl⟩ := mk_surjective z
  refine UniversalCover.ext rfl (heq_of_eq ?_)
  have hjoin : ((FreeFundamentalGroup.joinA hx₁ hx₀).trans
      (FreeFundamentalGroup.joinA hx₀ a.zero_mem)).map continuous_subtype_val |>.Homotopic
      ((FreeFundamentalGroup.joinA hx₁ a.zero_mem).map continuous_subtype_val) :=
    IsFreeFundamentalBase.path_homotopic_in_space _ _
  change Path.Homotopic.Quotient.mk _ = (Path.Homotopic.Quotient.mk _).trans
    (Path.Homotopic.Quotient.mk _)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.trans_assoc]
  congr 1; rw [← Path.Homotopic.Quotient.mk_trans, ← map_trans_path]
  exact (Path.Homotopic.Quotient.eq.mpr hjoin).symm

/-- Canonical topology on `FreeUniversalCover X A` making `toUniversalCoverEquiv hx₀` a
homeomorphism for every `x₀ ∈ A` (independent of `x₀` by `UniversalCover.continuous_prepend`). -/
instance instTopologicalSpace [hA : IsFreeFundamentalBase X A] :
    TopologicalSpace (FreeUniversalCover X A) :=
  TopologicalSpace.induced
    (toUniversalCoverEquiv hA.isPathConnected.nonempty.some_mem) inferInstance

/-- For any `x₀ ∈ A`, `FreeUniversalCover X A` is canonically homeomorphic over `X` to
`TauCeti.UniversalCover x₀`. -/
def freeUniversalCoverHomeomorph [hA : IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A) :
    FreeUniversalCover X A ≃ₜ TauCeti.UniversalCover x₀ where
  toEquiv := toUniversalCoverEquiv hx₀
  continuous_toFun := by
    let hx₁ := hA.isPathConnected.nonempty.some_mem
    have hcomp : (toUniversalCoverEquiv hx₀ : FreeUniversalCover X A → TauCeti.UniversalCover x₀) =
        (fun e ↦ TauCeti.UniversalCover.mk e.proj ((Path.Homotopic.Quotient.mk
          ((FreeFundamentalGroup.joinA hx₀ hx₁).map continuous_subtype_val)).trans e.path)) ∘
          toUniversalCoverEquiv hx₁ :=
      funext fun z ↦ by
        simpa using toUniversalCoverEquiv_comp_symm hx₁ hx₀ (toUniversalCoverEquiv hx₁ z)
    change Continuous ⇑(toUniversalCoverEquiv hx₀); rw [hcomp]
    exact (UniversalCover.continuous_prepend _).comp continuous_induced_dom
  continuous_invFun := by
    let hx₁ := hA.isPathConnected.nonempty.some_mem; rw [continuous_induced_rng]
    change Continuous (toUniversalCoverEquiv hx₁ ∘ (toUniversalCoverEquiv hx₀).symm)
    rw [show toUniversalCoverEquiv hx₁ ∘ (toUniversalCoverEquiv hx₀).symm = _ from
      funext (toUniversalCoverEquiv_comp_symm hx₀ hx₁)]
    exact UniversalCover.continuous_prepend _

theorem freeUniversalCoverHomeomorph_apply [IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (z : FreeUniversalCover X A) :
    freeUniversalCoverHomeomorph hx₀ z = toUniversalCoverEquiv hx₀ z := by rfl

@[simp] theorem freeUniversalCoverHomeomorph_mk [IsFreeFundamentalBase X A] {x₀ : X}
    (hx₀ : x₀ ∈ A) (a : FreeBasedPath X A) :
    freeUniversalCoverHomeomorph hx₀ (mk a) =
      TauCeti.UniversalCover.mk (a 1) (Path.Homotopic.Quotient.mk
        (((FreeFundamentalGroup.joinA hx₀ a.zero_mem).map
          continuous_subtype_val).trans a.toPath)) := by rfl

@[simp] theorem freeUniversalCoverHomeomorph_proj [IsFreeFundamentalBase X A]
    {x₀ : X} (hx₀ : x₀ ∈ A) (z : FreeUniversalCover X A) :
    UniversalCover.proj (freeUniversalCoverHomeomorph hx₀ z) = proj z :=
  toUniversalCoverEquiv_proj hx₀ z

theorem continuous_proj [hA : IsFreeFundamentalBase X A] : Continuous (proj (X := X) (A := A)) := by
  let hx₀ := hA.isPathConnected.nonempty.some_mem
  rw [show proj (X := X) (A := A) = UniversalCover.proj ∘ freeUniversalCoverHomeomorph hx₀ from
    funext fun z ↦ (freeUniversalCoverHomeomorph_proj hx₀ z).symm]
  exact (UniversalCover.continuous_proj _).comp (freeUniversalCoverHomeomorph hx₀).continuous

theorem proj_surjective [PathConnectedSpace X] [hA : IsFreeFundamentalBase X A] :
    Function.Surjective (proj (X := X) (A := A)) := by
  let hx₀ := hA.isPathConnected.nonempty.some_mem
  rw [show proj (X := X) (A := A) = UniversalCover.proj ∘ toUniversalCoverEquiv hx₀ from
    funext fun z ↦ (toUniversalCoverEquiv_proj hx₀ z).symm]
  exact UniversalCover.proj_surjective.comp (toUniversalCoverEquiv hx₀).surjective

theorem isCoveringMap_proj [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    [hA : IsFreeFundamentalBase X A] : IsCoveringMap (proj (X := X) (A := A)) := by
  let x₀ := hA.isPathConnected.nonempty.some; have hx₀ := hA.isPathConnected.nonempty.some_mem
  rw [show proj (X := X) (A := A) =
      UniversalCover.proj (x₀ := x₀) ∘ freeUniversalCoverHomeomorph hx₀
    from funext fun z ↦ (freeUniversalCoverHomeomorph_proj hx₀ z).symm]
  exact (UniversalCover.isCoveringMap x₀).comp_homeomorph (freeUniversalCoverHomeomorph hx₀)

theorem simplyConnectedSpace_freeUniversalCover [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] [hA : IsFreeFundamentalBase X A] :
    SimplyConnectedSpace (FreeUniversalCover X A) :=
  (freeUniversalCoverHomeomorph
    hA.isPathConnected.nonempty.some_mem).toHomotopyEquiv.simplyConnectedSpace

/-- Concatenation `a * v * x` defining the deck action of `FreeRelPath` on `FreeBasedPath`. -/
def smulPath (a : FreeRelPath X A) (x : FreeBasedPath X A) (v : Path a.endPt x.startPt) :
    FreeBasedPath X A :=
  ⟨((a.toPath.trans (v.map continuous_subtype_val)).trans x.toPath).toContinuousMap, by
    change ((a.toPath.trans (v.map continuous_subtype_val)).trans x.toPath) 0 ∈ A
    rw [Path.source]; exact a.zero_mem⟩

private theorem smulPath_zero (a : FreeRelPath X A) (x : FreeBasedPath X A)
    (v : Path a.endPt x.startPt) : smulPath a x v 0 = a 0 :=
  ((a.toPath.trans (v.map continuous_subtype_val)).trans x.toPath).source

private theorem smulPath_one (a : FreeRelPath X A) (x : FreeBasedPath X A)
    (v : Path a.endPt x.startPt) : smulPath a x v 1 = x 1 :=
  ((a.toPath.trans (v.map continuous_subtype_val)).trans x.toPath).target

theorem smulPath_relHomotopic [IsFreeFundamentalBase X A]
    {a₁ a₂ : FreeRelPath X A} {x₁ x₂ : FreeBasedPath X A}
    (ha : a₁.RelHomotopic a₂) (hx : x₁.RelHomotopic x₂)
    (v₁ : Path a₁.endPt x₁.startPt) (v₂ : Path a₂.endPt x₂.startPt) :
    (smulPath a₁ x₁ v₁).RelHomotopic (smulPath a₂ x₂ v₂) := by
  rcases ha with ⟨ua, va, ha⟩; rcases hx with ⟨hx1, ux, hx⟩
  let uA := ua.map continuous_subtype_val; let vA := va.map continuous_subtype_val
  let uX := ux.map continuous_subtype_val; let v₁X := v₁.map continuous_subtype_val
  let v₂X := v₂.map continuous_subtype_val
  have hmid : (vA.trans (v₁X.trans uX)).Homotopic v₂X := by
    have h := IsFreeFundamentalBase.path_homotopic_in_space (va.trans (v₁.trans ux)) v₂
    rwa [map_trans_path, map_trans_path] at h
  have hpath : (uA.trans ((a₂.toPath.trans v₂X).trans (x₂.toPath.cast rfl hx1))).Homotopic
      ((a₁.toPath.trans v₁X).trans x₁.toPath) := by
    apply path_homotopic_of_quot
    have hqa : Path.Homotopic.Quotient.mk a₁.toPath = (Path.Homotopic.Quotient.mk uA).trans
        ((Path.Homotopic.Quotient.mk a₂.toPath).trans (Path.Homotopic.Quotient.mk vA)) :=
      Quotient.sound ha.symm
    have hqx : Path.Homotopic.Quotient.mk x₁.toPath = (Path.Homotopic.Quotient.mk uX).trans
        (Path.Homotopic.Quotient.mk (x₂.toPath.cast rfl hx1)) := Quotient.sound hx.symm
    have hqm : (Path.Homotopic.Quotient.mk vA).trans ((Path.Homotopic.Quotient.mk v₁X).trans
        (Path.Homotopic.Quotient.mk uX)) = Path.Homotopic.Quotient.mk v₂X := by
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.mpr hmid
    simp only [Path.Homotopic.Quotient.mk_trans]
    rw [hqa, hqx, ← hqm]; simp only [Path.Homotopic.Quotient.trans_assoc]
  have h01 := smulPath_zero a₁ x₁ v₁; have h02 := smulPath_zero a₂ x₂ v₂
  have h11 := smulPath_one a₁ x₁ v₁; have h12 := smulPath_one a₂ x₂ v₂
  refine ⟨h11.trans (hx1.trans h12.symm), (ua.cast (Subtype.ext h01) (Subtype.ext h02) :
    Path (smulPath a₁ x₁ v₁).startPt (smulPath a₂ x₂ v₂).startPt), ?_⟩
  rw [show ((((ua.cast (Subtype.ext h01) (Subtype.ext h02) :
        Path (smulPath a₁ x₁ v₁).startPt (smulPath a₂ x₂ v₂).startPt).map
        continuous_subtype_val).trans
      ((smulPath a₂ x₂ v₂).toPath.cast rfl (h11.trans (hx1.trans h12.symm))))) =
      (uA.trans ((a₂.toPath.trans v₂X).trans (x₂.toPath.cast rfl hx1))).cast h01 h11 by
      ext t; exact path_trans_congr_apply _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) t,
    show (smulPath a₁ x₁ v₁).toPath = ((a₁.toPath.trans v₁X).trans x₁.toPath).cast h01 h11 by
      ext _; rfl]
  exact hpath.pathCast h01 h11

theorem smul_wellDefined [IsFreeFundamentalBase X A] (a₁ x₁ a₂ x₂ : _)
    (ha : (freeRelPathSetoid X A).r a₁ a₂) (hx : (freeBasedPathSetoid X A).r x₁ x₂) :
    mk (smulPath a₁ x₁ (FreeFundamentalGroup.joinA a₁.one_mem x₁.zero_mem)) =
      mk (smulPath a₂ x₂ (FreeFundamentalGroup.joinA a₂.one_mem x₂.zero_mem)) :=
  Quotient.sound (s := freeBasedPathSetoid X A) (smulPath_relHomotopic ha hx _ _)

/-- Deck action of `FreeFundamentalGroup X A` on `FreeUniversalCover X A`: `[a] • [x] = [a * v * x]`
for any connecting path `v` in `A` from `a 1` to `x 0` (Exercise 6.6). -/
instance instSMul [IsFreeFundamentalBase X A] :
    SMul (FreeFundamentalGroup X A) (FreeUniversalCover X A) where
  smul := Quotient.lift₂ (s₁ := freeRelPathSetoid X A) (s₂ := freeBasedPathSetoid X A)
    (fun a x ↦ mk (smulPath a x (FreeFundamentalGroup.joinA a.one_mem x.zero_mem)))
    smul_wellDefined

theorem smul_mk [IsFreeFundamentalBase X A] (a : FreeRelPath X A) (x : FreeBasedPath X A)
    (v : Path a.endPt x.startPt) : FreeFundamentalGroup.mk a • mk x = mk (smulPath a x v) :=
  Quotient.sound (s := freeBasedPathSetoid X A) (smulPath_relHomotopic
    (FreeRelPath.RelHomotopic.refl a) (FreeBasedPath.relHomotopic_equivalence.1 x) _ v)

theorem toUniversalCoverEquiv_smul [hA : IsFreeFundamentalBase X A] {x₀ : X} (hx₀ : x₀ ∈ A)
    (g : FreeFundamentalGroup X A) (z : FreeUniversalCover X A) :
    toUniversalCoverEquiv hx₀ (g • z) =
      (FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀).symm g •
        toUniversalCoverEquiv hx₀ z := by
  let k := (FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀).symm g
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective k⁻¹.toPath
  have hg : g = FreeFundamentalGroup.mk (FreeRelPath.ofPath hx₀ hx₀ γ) := by
    rw [← (FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀).apply_symm_apply g]
    change FreeFundamentalGroup.ofFundamentalGroupOpEquiv hx₀ (MulOpposite.op k⁻¹) = _
    rw [CategoryTheory.End.ext hγ.symm]; rfl
  have hk_eq : (FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀).symm
      (FreeFundamentalGroup.mk (FreeRelPath.ofPath hx₀ hx₀ γ)) = k := by rw [← hg]
  obtain ⟨x, rfl⟩ := mk_surjective z; rw [hg, hk_eq]
  let a := FreeRelPath.ofPath hx₀ hx₀ γ
  let v : Path a.endPt x.startPt :=
    (FreeFundamentalGroup.joinA hx₀ x.zero_mem).cast (Subtype.ext γ.target) rfl
  rw [smul_mk a x v]
  change TauCeti.UniversalCover.mk (x₀ := x₀) (smulPath a x v 1) _ =
    k • TauCeti.UniversalCover.mk (x₀ := x₀) (x 1) _
  rw [UniversalCover.smul_mk, ← hγ]; apply UniversalCover.ext (smulPath_one a x v)
  have h0 : (⟨x₀, hx₀⟩ : A) = ⟨smulPath a x v 0, (smulPath a x v).zero_mem⟩ :=
    Subtype.ext ((smulPath_zero a x v).trans γ.source).symm
  have hloop : ((FreeFundamentalGroup.joinA hx₀ (smulPath a x v).zero_mem).cast rfl h0).map
      continuous_subtype_val |>.Homotopic (Path.refl x₀) :=
    IsFreeFundamentalBase.loop_homotopic_refl _
  exact (Path.Homotopic.Quotient.cast_heq rfl (smulPath_one a x v).symm).symm.trans (heq_of_eq (by
    rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
    let j₁ := (FreeFundamentalGroup.joinA hx₀ (smulPath a x v).zero_mem).map
      continuous_subtype_val
    let j₁' := ((FreeFundamentalGroup.joinA hx₀ (smulPath a x v).zero_mem).cast rfl h0).map
      continuous_subtype_val
    let j₂ := (FreeFundamentalGroup.joinA hx₀ x.zero_mem).map continuous_subtype_val
    have h1 : ∀ t, (smulPath a x v).toPath t = ((γ.trans j₂).trans x.toPath) t := fun t ↦
      path_trans_congr_apply (a.toPath.trans (v.map continuous_subtype_val)) x.toPath
        (γ.trans j₂) x.toPath (fun τ ↦ path_trans_congr_apply a.toPath
          (v.map continuous_subtype_val) γ j₂ (fun _ ↦ rfl) (fun _ ↦ rfl) τ) (fun _ ↦ rfl) t
    rw [show ((j₁.trans (smulPath a x v).toPath).cast rfl (smulPath_one a x v).symm) =
        j₁'.trans ((γ.trans j₂).trans x.toPath) by
      ext t; exact path_trans_congr_apply j₁ (smulPath a x v).toPath j₁'
        ((γ.trans j₂).trans x.toPath) (fun _ ↦ rfl) h1 t]
    exact Path.Homotopic.Quotient.eq.mpr
      ((Path.Homotopic.hcomp hloop (Path.Homotopic.refl _)).trans
        ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_assoc γ j₂ x.toPath)))))

@[simp] theorem proj_smul [hA : IsFreeFundamentalBase X A] (g : FreeFundamentalGroup X A)
    (z : FreeUniversalCover X A) : proj (g • z) = proj z := by
  let hx₀ := hA.isPathConnected.nonempty.some_mem
  rw [← toUniversalCoverEquiv_proj hx₀, toUniversalCoverEquiv_smul, UniversalCover.proj_smul,
    toUniversalCoverEquiv_proj]

instance instMulAction [hA : IsFreeFundamentalBase X A] :
    MulAction (FreeFundamentalGroup X A) (FreeUniversalCover X A) where
  one_smul z := by
    let hx₀ := hA.isPathConnected.nonempty.some_mem
    apply (toUniversalCoverEquiv hx₀).injective
    rw [toUniversalCoverEquiv_smul, map_one, one_smul]
  mul_smul g₁ g₂ z := by
    let hx₀ := hA.isPathConnected.nonempty.some_mem
    apply (toUniversalCoverEquiv hx₀).injective
    rw [toUniversalCoverEquiv_smul, map_mul, mul_smul, ← toUniversalCoverEquiv_smul,
      ← toUniversalCoverEquiv_smul]

theorem freeUniversalCoverHomeomorph_smul [hA : IsFreeFundamentalBase X A]
    {x₀ : X} (hx₀ : x₀ ∈ A) (g : FreeFundamentalGroup X A) (z : FreeUniversalCover X A) :
    freeUniversalCoverHomeomorph hx₀ (g • z) =
      (FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀).symm g •
        freeUniversalCoverHomeomorph hx₀ z :=
  toUniversalCoverEquiv_smul hx₀ g z

instance instContinuousConstSMul [hA : IsFreeFundamentalBase X A] :
    ContinuousConstSMul (FreeFundamentalGroup X A) (FreeUniversalCover X A) :=
  let hx₀ := hA.isPathConnected.nonempty.some_mem
  (freeUniversalCoverHomeomorph hx₀).isInducing.continuousConstSMul
    (FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀).symm
    (fun {g z} ↦ freeUniversalCoverHomeomorph_smul hx₀ g z)

end FreeUniversalCover

/-! ### Compiling counterexample for Formalization Note 3 (`README.md`) -/

/-- Literal printed homotopy relation (`main.tex` lines 498–500): there exist paths `u` in `A` from
`a 1` to `b 0` and `v` in `A` from `b 1` to `a 1` with `a * u * b * v ≃ a` rel endpoints. -/
def PrintedRelPathHomotopic {X : Type u} [TopologicalSpace X] {A : Set X}
    (a b : FreeRelPath X A) : Prop :=
  ∃ (u : Path a.endPt b.startPt) (v : Path b.endPt a.endPt),
    (((a.toPath.trans (u.map continuous_subtype_val)).trans b.toPath).trans
      (v.map continuous_subtype_val)).Homotopic a.toPath

/-- Counterexample (Formalization Note 3, `README.md`): on `X = Circle` and `A = {1}`, the printed
relation `PrintedRelPathHomotopic` is not reflexive on the generator `Circle.expLoop`. -/
theorem printedFreeRelPathFormula_not_reflexive :
    ¬ ∀ a : FreeRelPath Circle {(1 : Circle)}, PrintedRelPathHomotopic a a := by
  intro hrefl
  let a : FreeRelPath Circle {(1 : Circle)} :=
    FreeRelPath.ofPath (Set.mem_singleton 1) (Set.mem_singleton 1) Circle.expLoop
  rcases hrefl a with ⟨u, v, h⟩
  have htot := Circle.angleChange_eq_of_homotopic h
  rw [Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_trans] at htot
  have ha : Circle.angleChange a.toPath = Circle.angleChange Circle.expLoop :=
    Circle.angleChange_congr _ _ fun _ ↦ rfl
  have hu : Circle.angleChange (u.map continuous_subtype_val) = 0 :=
    (Circle.angleChange_congr _ (Path.refl (1 : Circle)) fun s ↦
      Set.mem_singleton_iff.mp (u s).2).trans (Circle.angleChange_refl 1)
  have hv : Circle.angleChange (v.map continuous_subtype_val) = 0 :=
    (Circle.angleChange_congr _ (Path.refl (1 : Circle)) fun s ↦
      Set.mem_singleton_iff.mp (v s).2).trans (Circle.angleChange_refl 1)
  rw [ha, hu, hv, Circle.angleChange_eq_degree_mul, Circle.degree_expLoop] at htot
  push_cast at htot
  linarith [Real.pi_pos]

/-! ### Non-degenerate joint-hypothesis witness -/

private theorem isFreeFundamentalBase_singleton_prod_Icc {a b : ℝ} (hab : a ≤ b) :
    IsFreeFundamentalBase (Circle × ℝ) ({(1 : Circle)} ×ˢ Set.Icc a b) := by
  let e : ↥({(1 : Circle)} ×ˢ Set.Icc a b) ≃ₜ ↥(Set.Icc a b) :=
    { toFun := fun x ↦ ⟨x.1.2, x.2.2⟩
      invFun := fun y ↦ ⟨(1, y.1), ⟨rfl, y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext x.2.1.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val |>.subtype_mk _
      continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  have hIcc : ContractibleSpace ↥(Set.Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, left_mem_Icc.mpr hab⟩
  have hSub : ContractibleSpace ↥({(1 : Circle)} ×ˢ Set.Icc a b) :=
    e.toHomotopyEquiv.contractibleSpace
  exact IsFreeFundamentalBase.of_contractibleSpace ({(1 : Circle)} ×ˢ Set.Icc a b)

/-- Unconditional non-degenerate joint-hypothesis witness: on `X = Circle × ℝ` with overlapping
interval base subsets `A = {1} × [0, 2]`, `B = {1} × [1, 3]`, and `C = {1} × [1, 2]`, the
covering-theoretic hypotheses (`PathConnectedSpace`, `LocallyPathConnectedSpace`,
`TauCeti.SemilocallySimplyConnectedSpace`, and `IsFreeFundamentalBase` for `A`, `B`, `C`) hold
simultaneously, the base subsets are nontrivial and distinct with `C ⊂ A` and `(A ∩ B).Nonempty`,
and `FreeFundamentalGroup X A` is nontrivial. -/
theorem freeFundamentalGroup_nondegenerate_witness :
    let X := Circle × ℝ
    let A : Set X := {(1 : Circle)} ×ˢ Set.Icc (0 : ℝ) 2
    let B : Set X := {(1 : Circle)} ×ˢ Set.Icc (1 : ℝ) 3
    let C : Set X := {(1 : Circle)} ×ˢ Set.Icc (1 : ℝ) 2
    IsFreeFundamentalBase X A ∧ IsFreeFundamentalBase X B ∧ IsFreeFundamentalBase X C ∧
      PathConnectedSpace X ∧ LocallyPathConnectedSpace X ∧
      TauCeti.SemilocallySimplyConnectedSpace X ∧
      Nontrivial A ∧ Nontrivial B ∧ Nontrivial C ∧
      A ≠ B ∧ C ⊆ A ∧ C ≠ A ∧ (A ∩ B).Nonempty ∧
      Nontrivial (FreeFundamentalGroup X A) := by
  let X := Circle × ℝ
  let A : Set X := {(1 : Circle)} ×ˢ Set.Icc (0 : ℝ) 2
  let B : Set X := {(1 : Circle)} ×ˢ Set.Icc (1 : ℝ) 3
  let C : Set X := {(1 : Circle)} ×ˢ Set.Icc (1 : ℝ) 2
  have hA : IsFreeFundamentalBase X A := isFreeFundamentalBase_singleton_prod_Icc (by norm_num)
  have hB : IsFreeFundamentalBase X B := isFreeFundamentalBase_singleton_prod_Icc (by norm_num)
  have hC : IsFreeFundamentalBase X C := isFreeFundamentalBase_singleton_prod_Icc (by norm_num)
  have hPC : PathConnectedSpace X := inferInstance
  have hLPC_circle : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  have hLPC : LocallyPathConnectedSpace X := inferInstance
  have hSLSC_circle : TauCeti.SemilocallySimplyConnectedSpace Circle :=
    TauCeti.SemilocallySimplyConnectedSpace.of_isCoveringMap
      Circle.isCoveringMap_exp Circle.exp_surjective
  have hSLSC : TauCeti.SemilocallySimplyConnectedSpace X := inferInstance
  have hNontrivA : Nontrivial A :=
    ⟨⟨⟨(1, 0), ⟨rfl, by norm_num⟩⟩, ⟨(1, 1), ⟨rfl, by norm_num⟩⟩, fun h ↦ by
      have h2 := congrArg (fun p : A ↦ p.1.2) h; norm_num at h2⟩⟩
  have hNontrivB : Nontrivial B :=
    ⟨⟨⟨(1, 1), ⟨rfl, by norm_num⟩⟩, ⟨(1, 2), ⟨rfl, by norm_num⟩⟩, fun h ↦ by
      have h2 := congrArg (fun p : B ↦ p.1.2) h; norm_num at h2⟩⟩
  have hNontrivC : Nontrivial C :=
    ⟨⟨⟨(1, 1), ⟨rfl, by norm_num⟩⟩, ⟨(1, 2), ⟨rfl, by norm_num⟩⟩, fun h ↦ by
      have h2 := congrArg (fun p : C ↦ p.1.2) h; norm_num at h2⟩⟩
  have hAneB : A ≠ B := fun h ↦ by
    have hm : ((1 : Circle), (0 : ℝ)) ∈ B := h ▸ ⟨rfl, by norm_num⟩
    rcases hm with ⟨_, h1, _⟩; linarith
  have hCsubA : C ⊆ A := fun ⟨_, _⟩ ⟨hz, hr⟩ ↦ ⟨hz, by linarith [hr.1], hr.2⟩
  have hCneA : C ≠ A := fun h ↦ by
    have hm : ((1 : Circle), (0 : ℝ)) ∈ C := h.symm ▸ ⟨rfl, by norm_num⟩
    rcases hm with ⟨_, h1, _⟩; linarith
  have hInter : (A ∩ B).Nonempty :=
    ⟨((1 : Circle), (1 : ℝ)), ⟨⟨rfl, by norm_num⟩, ⟨rfl, by norm_num⟩⟩⟩
  let x₀ : X := ((1 : Circle), (0 : ℝ))
  have hx₀ : x₀ ∈ A := ⟨rfl, by norm_num⟩
  let γ : Path x₀ x₀ := Circle.expLoop.prod (Path.refl (0 : ℝ))
  let g : FundamentalGroup X x₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hg_ne : g ≠ 1 := by
    intro hg
    have hhom : γ.Homotopic (Path.refl x₀) :=
      Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom hg)
    have hdeg := (Circle.degree_congr _ Circle.expLoop (fun _ ↦ rfl)).symm.trans
      ((Circle.degree_eq_of_homotopic (hhom.map ContinuousMap.fst)).trans
        (Circle.degree_congr _ (Path.refl (1 : Circle)) (fun _ ↦ rfl)))
    rw [Circle.degree_expLoop, Circle.degree_refl] at hdeg
    omega
  have hNontrivFG : Nontrivial (FreeFundamentalGroup X A) :=
    ⟨⟨FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀ g, 1, fun h ↦
      hg_ne ((FreeFundamentalGroup.fundamentalGroupMulEquiv hx₀).injective
        (h.trans (map_one _).symm))⟩⟩
  exact ⟨hA, hB, hC, hPC, hLPC, hSLSC, hNontrivA, hNontrivB, hNontrivC,
    hAneB, hCsubA, hCneA, hInter, hNontrivFG⟩

end Papers.arxiv_2408_02785
