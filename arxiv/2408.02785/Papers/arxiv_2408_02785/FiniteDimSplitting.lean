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

public import PaperLib.AlgebraicTopology.Cellular.DimensionBound
public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
public import PaperLib.Topology.CWComplex.MappingTelescope
public import Papers.arxiv_2408_02785.Defs
public import TauCeti.Topology.CWComplex.Classical.Sigma
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
import Papers.arxiv_2408_02785.TelescopeCover
import PaperLib.AlgebraicTopology.UniversalCover.Functoriality
import PaperLib.GroupTheory.SpecificGroups.ThompsonInfinitePresentation
import PaperLib.Topology.CWComplex.Connectedness
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Papers.arxiv_2408_02785.DimensionLemma
import Papers.arxiv_2408_02785.ThompsonAlgebra
import Papers.arxiv_2408_02785.UnpointedObstruction
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.AlgebraicTopology.UniversalCover.BasepointChange
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient
import TauCeti.Topology.CWComplex.Classical.CellularApproximation
import TauCeti.Topology.CWComplex.Classical.Covering
import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Splitting of Unpointed Homotopy Idempotents on Finite-Dimensional CW Complexes

This module formalizes **Theorem 5.3** (`\label{MainResult}`, `main.tex` lines 394–439) of
Jerzy Dydak, *Splitting of homotopy idempotents revisited*, `arXiv:2408.02785v2`: every unpointed
homotopy idempotent `f : C(K, K)` on a finite-dimensional Hausdorff CW complex `K` splits in the
unpointed CW homotopy category. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_02785.mainResult_connected`: **Theorem 5.3** (connected case): every
  unpointed homotopy idempotent on a connected finite-dimensional Hausdorff CW complex splits.
- `Papers.arxiv_2408_02785.mainResult`: **Theorem 5.3** (general, possibly disconnected case):
  every unpointed homotopy idempotent on a finite-dimensional Hausdorff CW complex splits.
- `Papers.arxiv_2408_02785.mainResult_sphere_witness`,
  `Papers.arxiv_2408_02785.mainResult_disconnected_witness`: non-vacuity witnesses exercising
  both the connected and disconnected statements on genuine finite-dimensional CW complexes
  (`Sphere1` and `Σ _ : Bool, Sphere1`).

## Source correspondence

- Theorem 5.3 (`\label{MainResult}`, `main.tex` lines 394–439): `mainResult_connected`,
  `mainResult`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open AlgebraicTopology CategoryTheory ContinuousMap HomologicalComplex Limits Set Topology
open Topology.CWComplex Topology.RelCWComplex TauCeti ThompsonGroupF
open scoped Simplicial unitInterval

universe u

/-! ### Section 1: Zero-Cell Existence and Pointed Cellular Approximation -/

section PointedCellular

private theorem exists_nat_cellDim_le {K : Type u} [TopologicalSpace K]
    [CWComplex (univ (α := K))] [RelCWComplex.FiniteDimensional (univ (α := K))] :
    ∃ d : ℕ, RelCWComplex.cellDim (univ : Set K) ≤ (d : ℕ∞) := by
  have hlt : RelCWComplex.cellDim (univ : Set K) < (⊤ : WithBot ℕ∞) :=
    (RelCWComplex.cellDim_lt_top_iff_finiteDimensional (C := (univ : Set K))).mpr inferInstance
  rcases h : RelCWComplex.cellDim (univ : Set K) with _ | a
  · exact ⟨0, bot_le⟩
  · cases a with
    | top =>
      rw [h] at hlt
      exact (lt_irrefl _ hlt).elim
    | coe d => exact ⟨d, le_rfl⟩

private theorem nonempty_zero_cell {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] [Nonempty K] :
    Nonempty (cell (univ : Set K) 0) := by
  by_contra h0
  have hempty : ∀ n : ℕ, (skeletonLT (univ : Set K) (n : ℕ∞) : Set K) = ∅ := by
    intro n
    induction n with
    | zero =>
      ext x
      simp [skeletonLT_zero_eq_base]
    | succ n ih =>
      have hcell_empty : ∀ m ≤ n, IsEmpty (cell (univ : Set K) m) := by
        intro m hm
        cases m with
        | zero => exact not_nonempty_iff.mp h0
        | succ k =>
          refine ⟨fun i ↦ ?_⟩
          have hsph : (Pi.single (0 : Fin (k + 1)) (1 : ℝ)) ∈
              Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
            rw [Metric.mem_sphere, dist_zero_right]
            simp [Pi.norm_single]
          have hmem : map (C := (univ : Set K)) (k + 1) i (Pi.single 0 1) ∈
              cellFrontier (C := (univ : Set K)) (k + 1) i :=
            ⟨Pi.single 0 1, hsph, rfl⟩
          have hsub := CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set K)) (k + 1) i hmem
          have hmono : (skeletonLT (univ : Set K) ((k + 1 : ℕ) : ℕ∞) : Set K) ⊆
              (skeletonLT (univ : Set K) (n : ℕ∞) : Set K) :=
            CWComplex.skeletonLT_mono (by exact_mod_cast hm)
          have hmemn := hmono hsub
          rw [ih] at hmemn
          exact hmemn
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at hx
      obtain ⟨m, hm, j, _⟩ := hx
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (by exact_mod_cast hm)
      exact (hcell_empty m hmn).false j
  obtain ⟨x⟩ := ‹Nonempty K›
  have hx : x ∈ ⋃ n : ℕ, (skeletonLT (univ : Set K) (n : ℕ∞) : Set K) := by
    rw [CWComplex.iUnion_skeletonLT_eq_complex]
    exact mem_univ x
  simp only [mem_iUnion] at hx
  obtain ⟨n, hn⟩ := hx
  rw [hempty n] at hn
  exact hn

/-- Single `0`-cell subcomplex `{map 0 i₀ ![]}` of `CWComplex (univ : Set K)`. -/
private def zeroCellSubcomplex {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (i₀ : cell (univ : Set K) 0) : Subcomplex (univ : Set K) :=
  Subcomplex.mk (closedCell (C := (univ : Set K)) 0 i₀)
    (fun n ↦ match n with
      | 0 => {i₀}
      | _ + 1 => ∅)
    CWComplex.isClosed_closedCell
    (by
      ext x
      simp only [empty_union, mem_iUnion]
      constructor
      · rintro ⟨n, ⟨j, hj⟩, hx⟩
        cases n with
        | zero =>
          obtain rfl : j = i₀ := mem_singleton_iff.mp hj
          rwa [CWComplex.openCell_zero_eq_singleton, ← CWComplex.closedCell_zero_eq_singleton] at hx
        | succ _ => exact hj.elim
      · intro hx
        refine ⟨0, ⟨i₀, mem_singleton i₀⟩, ?_⟩
        rwa [CWComplex.closedCell_zero_eq_singleton, ← CWComplex.openCell_zero_eq_singleton] at hx)

private theorem zeroCellSubcomplex_toSet {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (i₀ : cell (univ : Set K) 0) :
    (zeroCellSubcomplex i₀ : Set K) = {map (C := (univ : Set K)) 0 i₀ ![]} :=
  CWComplex.closedCell_zero_eq_singleton

private theorem skeletonLT_zeroCellSubcomplex_rel {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (i₀ : cell (univ : Set K) 0) (n : ℕ) :
    ((@RelCWComplex.skeletonLT K _ _ (univ : Set K) (zeroCellSubcomplex i₀ : Set K)
        (zeroCellSubcomplex i₀).relCWComplex ((n + 1 : ℕ) : ℕ∞)) : Set K) =
      ((CWComplex.skeletonLT (C := (univ : Set K)) ((n + 1 : ℕ) : ℕ∞)) : Set K) := by
  let E := zeroCellSubcomplex i₀
  ext x
  have hrel_iff :
      x ∈ ((@RelCWComplex.skeletonLT K _ _ (univ : Set K) (E : Set K)
          E.relCWComplex ((n + 1 : ℕ) : ℕ∞)) : Set K) ↔
        x ∈ (E : Set K) ∨ ∃ (m : ℕ), (m : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) ∧
          ∃ j : @RelCWComplex.cell K _ (univ : Set K) (E : Set K) E.relCWComplex m,
            x ∈ @RelCWComplex.openCell K _ (univ : Set K) (E : Set K) E.relCWComplex m j := by
    let _ : RelCWComplex (univ : Set K) (E : Set K) := E.relCWComplex
    rw [SetLike.mem_coe, RelCWComplex.mem_skeletonLT_iff (C := (univ : Set K)) (D := (E : Set K))]
    simp only [exists_prop]
  rw [hrel_iff,
    SetLike.mem_coe (p := CWComplex.skeletonLT (C := (univ : Set K)) ((n + 1 : ℕ) : ℕ∞)),
    CWComplex.mem_skeletonLT_iff (C := (univ : Set K))]
  constructor
  · rintro (hxE | ⟨m, hm, j, hxj⟩)
    · refine ⟨0, by exact_mod_cast Nat.zero_lt_succ n, i₀, ?_⟩
      change x ∈ closedCell (C := (univ : Set K)) 0 i₀ at hxE
      rwa [CWComplex.closedCell_zero_eq_singleton, ← CWComplex.openCell_zero_eq_singleton] at hxE
    · exact ⟨m, hm, (E.relCWComplexCellEquiv m j : cell (univ : Set K) m),
        (E.openCell_relCWComplex m j) ▸ hxj⟩
  · rintro ⟨m, hm, j, hxj⟩
    by_cases hj : j ∈ E.I m
    · exact Or.inl (E.openCell_subset_of_mem hj hxj)
    · refine Or.inr ⟨m, hm, (E.relCWComplexCellEquiv m).symm ⟨j, hj⟩, ?_⟩
      rw [E.openCell_relCWComplex m]
      simpa only [Equiv.apply_symm_apply] using hxj

/-- Every continuous self-map on a connected Hausdorff CW complex is freely homotopic to a cellular
map fixing a `0`-cell `x₀`. -/
private theorem exists_homotopic_pointed_cellular {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] [ConnectedSpace K] (f : C(K, K)) :
    ∃ (x₀ : K) (f₁ : C(K, K)),
      f₁ x₀ = x₀ ∧ f.Homotopic f₁ ∧
        IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f₁.restrictPreimage univ)) := by
  obtain ⟨i₀⟩ := nonempty_zero_cell (K := K)
  let x₀ : K := map (C := (univ : Set K)) 0 i₀ ![]
  obtain ⟨f₀, hf₀, hff₀⟩ := exists_homotopic_pointed f x₀
  let E : Subcomplex (univ : Set K) := zeroCellSubcomplex i₀
  have hEset : (E : Set K) = {x₀} := zeroCellSubcomplex_toSet i₀
  let f₀Top : TopCat.of (univ : Set K) ⟶ TopCat.of (univ : Set K) :=
    TopCat.ofHom (f₀.restrictPreimage univ)
  let baseSet : Set (univ : Set K) := {x | (x : K) ∈ (E : Set K)}
  have hf₀Maps : MapsTo f₀Top baseSet baseSet := by
    intro x hx
    rw [mem_ofPred_eq, hEset, mem_singleton_iff] at hx ⊢
    change f₀ x.1 = x₀
    rw [hx, hf₀]
  obtain ⟨gTop, hgRelCell, hrel⟩ := by
    let _ : RelCWComplex (univ : Set K) (E : Set K) := E.relCWComplex
    exact TauCeti.exists_isCellular_homotopicRel (C := (univ : Set K)) (D := (E : Set K))
      (C' := (univ : Set K)) (E := (E : Set K)) f₀Top hf₀Maps
  let eU : (univ : Set K) ≃ₜ K := Homeomorph.Set.univ K
  let f₁ : C(K, K) :=
    (eU : C((univ : Set K), K)).comp (gTop.hom.comp (eU.symm : C(K, (univ : Set K))))
  have hf₁x₀ : f₁ x₀ = x₀ := by
    have hmem : (⟨x₀, mem_univ x₀⟩ : (univ : Set K)) ∈ baseSet := by
      rw [mem_ofPred_eq, hEset, mem_singleton_iff]
    have heq := hrel.fst_eq_snd hmem
    change (gTop.hom ⟨x₀, mem_univ x₀⟩ : K) = x₀
    rw [← heq]
    exact hf₀
  have hf₀f₁ : f₀.Homotopic f₁ := by
    have hcomp :=
      ((ContinuousMap.Homotopic.refl (eU : C((univ : Set K), K))).comp hrel.homotopic).comp
        (ContinuousMap.Homotopic.refl (eU.symm : C(K, (univ : Set K))))
    have hl : ((eU : C((univ : Set K), K)).comp f₀Top.hom).comp
        (eU.symm : C(K, (univ : Set K))) = f₀ := by
      ext x; rfl
    have hr : ((eU : C((univ : Set K), K)).comp gTop.hom).comp
        (eU.symm : C(K, (univ : Set K))) = f₁ := by
      ext x; rfl
    simpa only [hl, hr] using hcomp
  have hf₁Restr : (TopCat.ofHom (f₁.restrictPreimage univ) :
      TopCat.of (univ : Set K) ⟶ TopCat.of (univ : Set K)) = gTop := by
    ext x; rfl
  have hf₁Cell :
      IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f₁.restrictPreimage univ)) := by
    rw [hf₁Restr]
    intro n x hx
    cases n with
    | zero =>
      rw [mem_ofPred_eq, Nat.cast_zero, ← SetLike.mem_coe, skeletonLT_zero_eq_base] at hx
      exact hx.elim
    | succ m =>
      rw [mem_ofPred_eq, ← SetLike.mem_coe] at hx ⊢
      have hskel := skeletonLT_zeroCellSubcomplex_rel i₀ m
      change (gTop x : K) ∈ ((CWComplex.skeletonLT (C := (univ : Set K))
        ((m + 1 : ℕ) : ℕ∞)) : Set K)
      change (x : K) ∈ ((CWComplex.skeletonLT (C := (univ : Set K))
        ((m + 1 : ℕ) : ℕ∞)) : Set K) at hx
      rw [← hskel] at hx ⊢
      exact hgRelCell (m + 1) hx
  exact ⟨x₀, f₁, hf₁x₀, hff₀.trans hf₀f₁, hf₁Cell⟩

end PointedCellular

/-! ### Section 2: Universal-Cover Homotopy Lift and Iterated Deck-Action Relation -/

section UniversalCoverAction

private def deckSmulMap {K : Type u} [TopologicalSpace K] {x₀ : K}
    (g : FundamentalGroup K x₀) : C(UniversalCover x₀, UniversalCover x₀) :=
  ⟨fun e ↦ g • e, continuous_const_smul g⟩

private theorem deckSmulMap_apply {K : Type u} [TopologicalSpace K] {x₀ : K}
    (g : FundamentalGroup K x₀) (e : UniversalCover x₀) :
    deckSmulMap g e = g • e := rfl

private theorem deckSmulMap_mul {K : Type u} [TopologicalSpace K] {x₀ : K}
    (g h : FundamentalGroup K x₀) :
    (deckSmulMap g).comp (deckSmulMap h) = deckSmulMap (g * h) :=
  ContinuousMap.ext fun e ↦ (mul_smul g h e).symm

private theorem deckSmulMap_one {K : Type u} [TopologicalSpace K] {x₀ : K} :
    deckSmulMap (1 : FundamentalGroup K x₀) = ContinuousMap.id (UniversalCover x₀) :=
  ContinuousMap.ext fun e ↦ one_smul (FundamentalGroup K x₀) e

private def iterC {X : Type u} [TopologicalSpace X] (f : C(X, X)) (k : ℕ) : C(X, X) :=
  ⟨f^[k], f.continuous.iterate k⟩

private theorem iterC_zero {X : Type u} [TopologicalSpace X] (f : C(X, X)) :
    iterC f 0 = ContinuousMap.id X :=
  ContinuousMap.ext fun _ ↦ rfl

private theorem iterC_succ_left {X : Type u} [TopologicalSpace X] (f : C(X, X)) (k : ℕ) :
    iterC f (k + 1) = f.comp (iterC f k) :=
  ContinuousMap.ext fun x ↦ Function.iterate_succ_apply' (⇑f) k x

private theorem iterC_add {X : Type u} [TopologicalSpace X] (f : C(X, X)) (a b : ℕ) :
    iterC f (a + b) = (iterC f a).comp (iterC f b) :=
  ContinuousMap.ext fun x ↦ Function.iterate_add_apply (⇑f) a b x

private theorem liftHomotopy_mapOfEq {K : Type u} [TopologicalSpace K]
    [LocallyPathConnectedSpace K] [SemilocallySimplyConnectedSpace K]
    {x₀ : K} {f₀ f₁ : C(K, K)} (hf₀ : f₀ x₀ = x₀) (hf₁ : f₁ x₀ = x₀)
    (H : f₀.Homotopy f₁) :
    (UniversalCover.mapOfEq f₀ hf₀).Homotopic
      ((deckSmulMap (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hf₀ hf₁ H)))⁻¹).comp
        (UniversalCover.mapOfEq f₁ hf₁)) := by
  let Htilde := UniversalCover.liftHomotopy H x₀
  let p : Path x₀ (f₀ x₀) := (Path.refl x₀).cast rfl hf₀
  let Φ : UniversalCover (f₀ x₀) ≃ₜ UniversalCover x₀ :=
    UniversalCover.basepointChangeHomeomorph p
  have hcast_zero : ∀ {a : K} (ha : a = x₀) {z : K} (q : Path.Homotopic.Quotient a z),
      (Path.Homotopic.Quotient.mk ((Path.refl x₀).cast rfl ha)).trans q =
        q.cast ha.symm rfl := by
    rintro _ rfl z q
    simp
  have hcast_one : ∀ {a b : K} (ha : a = x₀) (hb : b = x₀) (γ : Path a b) {z : K}
      (q : Path.Homotopic.Quotient b z),
      (Path.Homotopic.Quotient.mk ((Path.refl x₀).cast rfl ha)).trans
        ((Path.Homotopic.Quotient.mk γ).trans q) =
        (Path.Homotopic.Quotient.mk (γ.cast ha.symm hb.symm)).trans (q.cast hb.symm rfl) := by
    rintro _ _ rfl rfl γ z q
    simp
  refine ⟨{
    toFun := fun q ↦ Φ (Htilde q)
    continuous_toFun := Φ.continuous.comp Htilde.continuous
    map_zero_left := fun e ↦ by
      rw [UniversalCover.liftHomotopy_zero]
      rcases e with ⟨x, q⟩
      change UniversalCover.basepointChangeHomeomorph p
          (UniversalCover.map f₀ (UniversalCover.mk x q)) = _
      rw [UniversalCover.map_mk, UniversalCover.mapOfEq_mk,
        UniversalCover.basepointChangeHomeomorph_apply_mk]
      congr 1
      exact hcast_zero hf₀ (q.map f₀)
    map_one_left := fun e ↦ by
      rw [UniversalCover.liftHomotopy_one]
      rcases e with ⟨x, q⟩
      change UniversalCover.basepointChangeHomeomorph p
          (UniversalCover.basepointChangeHomeomorph (H.evalAt x₀)
            (UniversalCover.map f₁ (UniversalCover.mk x q))) =
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hf₀ hf₁ H)))⁻¹ •
            UniversalCover.mapOfEq f₁ hf₁ (UniversalCover.mk x q)
      rw [UniversalCover.map_mk, UniversalCover.basepointChangeHomeomorph_apply_mk,
        UniversalCover.basepointChangeHomeomorph_apply_mk, UniversalCover.mapOfEq_mk,
        UniversalCover.inv_smul_mk]
      congr 1
      change (Path.Homotopic.Quotient.mk p).trans
          ((Path.Homotopic.Quotient.mk (H.evalAt x₀)).trans (q.map f₁)) =
        (Path.Homotopic.Quotient.mk (homotopyBasepointLoop hf₀ hf₁ H)).trans
          ((q.map f₁).cast hf₁.symm rfl)
      rw [homotopyBasepointLoop_def]
      exact hcast_one hf₀ hf₁ (H.evalAt x₀) (q.map f₁)
  }⟩

private theorem iterC_universalLift_comp_smul {K : Type u} [TopologicalSpace K]
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (i : ℕ) (g : FundamentalGroup K x₀) :
    (iterC (UniversalCover.mapOfEq f hx₀) i).comp (deckSmulMap g) =
      (deckSmulMap (((FundamentalGroup.mapOfEq f hx₀)^[i]) g)).comp
        (iterC (UniversalCover.mapOfEq f hx₀) i) := by
  induction i with
  | zero =>
    rw [iterC_zero, Function.iterate_zero_apply]
    exact ContinuousMap.ext fun _ ↦ rfl
  | succ i ih =>
    rw [iterC_succ_left, ContinuousMap.comp_assoc, ih, ← ContinuousMap.comp_assoc]
    have hstep :
        (UniversalCover.mapOfEq f hx₀).comp
          (deckSmulMap (((FundamentalGroup.mapOfEq f hx₀)^[i]) g)) =
        (deckSmulMap (((FundamentalGroup.mapOfEq f hx₀)^[i + 1]) g)).comp
          (UniversalCover.mapOfEq f hx₀) := by
      refine ContinuousMap.ext fun e ↦ ?_
      change UniversalCover.mapOfEq f hx₀ ((((FundamentalGroup.mapOfEq f hx₀)^[i]) g) • e) =
        (((FundamentalGroup.mapOfEq f hx₀)^[i + 1]) g) • UniversalCover.mapOfEq f hx₀ e
      rw [UniversalCover.mapOfEq_smul, Function.iterate_succ_apply']
    rw [hstep, ContinuousMap.comp_assoc]

private theorem universalLift_iterate_smul_homotopic {K : Type u} [TopologicalSpace K]
    [LocallyPathConnectedSpace K] [SemilocallySimplyConnectedSpace K]
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (H : f.Homotopy (f.comp f))
    {k i : ℕ} (hik : i < k) :
    let ftilde := UniversalCover.mapOfEq f hx₀
    (iterC ftilde k).Homotopic
      ((deckSmulMap (inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma i))).comp
        (iterC ftilde (k + 1))) := by
  intro ftilde
  have hbase : ftilde.Homotopic
      ((deckSmulMap (idempotentLoopElement f hx₀ H)).comp (ftilde.comp ftilde)) := by
    have h1 := liftHomotopy_mapOfEq hx₀ (by simp [hx₀]) H
    rw [← UniversalCover.mapOfEq_comp f f hx₀ hx₀] at h1
    simpa [idempotentLoopElement_def, ftilde] using h1
  have hsplit : k = i + (1 + (k - i - 1)) := by omega
  have hsplit1 : k + 1 = i + (2 + (k - i - 1)) := by omega
  have hl : iterC ftilde k =
      (iterC ftilde i).comp (ftilde.comp (iterC ftilde (k - i - 1))) := by
    conv_lhs => rw [hsplit]
    rw [iterC_add, iterC_add]
    exact ContinuousMap.ext fun _ ↦ rfl
  have hr : (deckSmulMap (inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma i))).comp
      (iterC ftilde (k + 1)) =
      (iterC ftilde i).comp
        (((deckSmulMap (idempotentLoopElement f hx₀ H)).comp (ftilde.comp ftilde)).comp
          (iterC ftilde (k - i - 1))) := by
    rw [inducedThompsonHom_gamma]
    have h2 : iterC ftilde (k + 1) =
        (iterC ftilde i).comp ((ftilde.comp ftilde).comp (iterC ftilde (k - i - 1))) := by
      conv_lhs => rw [hsplit1]
      rw [iterC_add, iterC_add]
      exact ContinuousMap.ext fun _ ↦ rfl
    rw [h2, ← ContinuousMap.comp_assoc, ← iterC_universalLift_comp_smul f hx₀ i]
    exact ContinuousMap.ext fun _ ↦ rfl
  rw [hl, hr]
  exact (ContinuousMap.Homotopic.refl (iterC ftilde i)).comp
    (hbase.comp (ContinuousMap.Homotopic.refl (iterC ftilde (k - i - 1))))

private theorem universalLift_freeAbelianGen_homotopic {K : Type u} [TopologicalSpace K]
    [LocallyPathConnectedSpace K] [SemilocallySimplyConnectedSpace K]
    {x₀ : K} (f : C(K, K)) (hx₀ : f x₀ = x₀) (H : f.Homotopy (f.comp f))
    {k j : ℕ} (hj : 3 * j + 1 < k) :
    let ftilde := UniversalCover.mapOfEq f hx₀
    ((deckSmulMap (inducedThompsonHom f hx₀ H (ThompsonGroupFReal.freeAbelianGen j))).comp
        (iterC ftilde (k + 1))).Homotopic (iterC ftilde (k + 1)) := by
  intro ftilde
  have h1 := universalLift_iterate_smul_homotopic f hx₀ H (by omega : 3 * j < k)
  have h2 := universalLift_iterate_smul_homotopic f hx₀ H hj
  have h12 :
      ((deckSmulMap (inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma (3 * j + 1)))).comp
          (iterC ftilde (k + 1))).Homotopic
        ((deckSmulMap (inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma (3 * j)))).comp
          (iterC ftilde (k + 1))) :=
    h2.symm.trans h1
  have hpost := (ContinuousMap.Homotopic.refl
    (deckSmulMap (inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma (3 * j)))⁻¹)).comp h12
  rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, deckSmulMap_mul, deckSmulMap_mul,
    inv_mul_cancel, deckSmulMap_one, ContinuousMap.id_comp] at hpost
  have hgen :
      (inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma (3 * j)))⁻¹ *
        inducedThompsonHom f hx₀ H (ThompsonGroupFReal.gamma (3 * j + 1)) =
      inducedThompsonHom f hx₀ H (ThompsonGroupFReal.freeAbelianGen j) := by
    rw [ThompsonGroupFReal.freeAbelianGen_def, map_mul, map_inv]
  rwa [hgen] at hpost

end UniversalCoverAction

/-! ### Section 3: Covering CW Dimension, Top Homology Degree, and Telescope Stage Factorization -/

section HomologySupport

private theorem cellDim_cwComplexPreimage_le {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] {C : Set B} [CWComplex C] {p : E → B}
    (hp : IsCoveringMap p) {d : ℕ} (hd : RelCWComplex.cellDim C ≤ (d : ℕ∞)) :
    let _ := cwComplexPreimage C hp
    RelCWComplex.cellDim (p ⁻¹' C) ≤ (d : ℕ∞) := by
  let _ := cwComplexPreimage C hp
  rw [RelCWComplex.cellDim_le_iff]
  intro q ⟨c⟩
  exact (RelCWComplex.le_cellDim_of_nonempty_cell (C := C)
    ⟨(cellPreimageEquiv C hp q c).1⟩).trans hd

private theorem isZero_singularHomology_of_cellDim_lt {X : Type u} [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {R : Type u} [CommRing R] {d q : ℕ}
    (hd : RelCWComplex.cellDim (univ : Set X) ≤ (d : ℕ∞)) (hq : d < q) :
    IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of X)) := by
  have hempty : IsEmpty (cell (univ : Set X) q) := by
    refine ⟨fun c ↦ ?_⟩
    have hle : ((q : ℕ∞) : WithBot ℕ∞) ≤ (d : ℕ∞) :=
      (RelCWComplex.le_cellDim_of_nonempty_cell (C := (univ : Set X)) ⟨c⟩).trans hd
    have hqd : q ≤ d := by exact_mod_cast hle
    omega
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let KC := cellularChainComplex (univ : Set X) M
  have _ : Subsingleton (KC.X q) := by
    have _ : Subsingleton (cell (univ : Set X) q →₀ R) := inferInstance
    let e : (cell (univ : Set X) q →₀ R) ≃ₗ[R] (KC.X q : ModuleCat.{u} R) :=
      (cellularChainBasis (univ : Set X) R q).repr.symm.trans
        (eqToIso (cellularChainComplex_X (univ : Set X) M q).symm).toLinearEquiv
    exact e.symm.toEquiv.subsingleton
  have hH0 : IsZero (KC.homology q) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    have _ : Subsingleton (KC.cycles q) :=
      ((ModuleCat.mono_iff_injective (KC.iCycles q)).mp inferInstance).subsingleton
    exact ((ModuleCat.epi_iff_surjective (KC.homologyπ q)).mp inferInstance).subsingleton
  let iso : KC.homology q ≅ ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj M).obj
      (TopCat.of X) :=
    cellularSingularHomologyIsoOfCWComplex (univ : Set X) M q ≪≫
      ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj M).mapIso
        (TopCat.isoOfHomeo (Homeomorph.Set.univ X))
  exact hH0.of_iso iso.symm

private theorem not_isZero_singularHomology_zero {X : Type u} [TopologicalSpace X]
    [Nonempty X] {R : Type u} [CommRing R] [Nontrivial R] :
    ¬ IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).obj
      (TopCat.of X)) := by
  intro hZ
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let F := (singularHomologyFunctor.{u} (ModuleCat.{u} R) 0).obj M
  let c : TopCat.of PUnit.{u + 1} ⟶ TopCat.of X := TopCat.ofHom ⟨fun _ ↦ x₀, continuous_const⟩
  let t : TopCat.of X ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  have hct : c ≫ t = 𝟙 (TopCat.of PUnit.{u + 1}) := by
    ext ⟨⟩
  have hid : 𝟙 (F.obj (TopCat.of PUnit.{u + 1})) = 0 := by
    calc 𝟙 (F.obj (TopCat.of PUnit.{u + 1}))
        = F.map (c ≫ t) := by rw [hct, CategoryTheory.Functor.map_id]
      _ = F.map c ≫ F.map t := F.map_comp c t
      _ = 0 := by rw [hZ.eq_of_src (F.map t) 0, Limits.comp_zero]
  have _ : Subsingleton (F.obj (TopCat.of PUnit.{u + 1})) := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : a = 0 := congrArg (fun φ ↦ φ a) hid
    have hb : b = 0 := congrArg (fun φ ↦ φ b) hid
    exact ha.trans hb.symm
  have hrank : Module.finrank R (F.obj (TopCat.of PUnit.{u + 1})) = 1 := by
    have h1 := ModuleCat.finrank_singularHomology_of_contractibleSpace
      (k := R) (M := M) (X := TopCat.of PUnit.{u + 1}) 0
    simp only [↓reduceIte] at h1
    exact h1.trans (Module.finrank_self R)
  rw [Module.finrank_zero_of_subsingleton] at hrank
  exact zero_ne_one hrank

private theorem exists_top_nonzero_singularHomology {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [Nonempty X] {d : ℕ}
    (hd : RelCWComplex.cellDim (univ : Set X) ≤ (d : ℕ∞)) :
    let R := ULift.{u} ℤ
    ∃ r ≤ d,
      (∀ q > r, IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).obj (TopCat.of X))) ∧
      ∃ x : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) r).obj (ModuleCat.of R R)).obj
          (TopCat.of X), x ≠ 0 := by
  classical
  intro R
  let S : Finset ℕ := (Finset.range (d + 1)).filter fun q ↦
    ¬ IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).obj (TopCat.of X))
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ d, not_isZero_singularHomology_zero⟩
  let r : ℕ := S.max' ⟨0, h0S⟩
  have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrS).1)
  have hr_nz : ¬ IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) r).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := (Finset.mem_filter.mp hrS).2
  have hvanish : ∀ q > r, IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
    intro q hq
    by_cases hqd : q ≤ d
    · by_contra hnq
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqd), hnq⟩
      exact (not_lt.mpr (Finset.le_max' S q hqS)) hq
    · exact isZero_singularHomology_of_cellDim_lt hd (Nat.lt_of_not_ge hqd)
  have hnt : Nontrivial (((singularHomologyFunctor.{u} (ModuleCat.{u} R) r).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
    by_contra hnot
    exact hr_nz (ModuleCat.isZero_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp hnot))
  obtain ⟨x, hx⟩ := exists_ne (0 : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) r).obj
    (ModuleCat.of R R)).obj (TopCat.of X))
  exact ⟨r, hrd, hvanish, x, hx⟩

private theorem compactSpace_toTop_obj (n : SimplexCategory) :
    CompactSpace (SimplexCategory.toTop.{u}.obj n) := by
  change CompactSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n.len + 1))))
  exact Homeomorph.ulift.symm.compactSpace

private theorem singularChains_map_f_injective {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] {R : Type u} [CommRing R] (f : C(A, B)) (hf : Function.Injective f)
    (n : ℕ) :
    Function.Injective (((singularChains R).map (TopCat.ofHom f)).f n) := by
  have hsset_inj :
      Function.Injective ((TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋n⦌)) := by
    intro s₁ s₂ h
    apply TauCeti.TopCat.simplexMap_injective
    ext t
    have h' := congrArg (fun τ ↦ TauCeti.TopCat.simplexMap τ t) h
    rw [TauCeti.TopCat.simplexMap_app, TauCeti.TopCat.simplexMap_app] at h'
    exact hf h'
  intro c₁ c₂ h
  apply ((TopCat.toSSet.obj (TopCat.of A)).chainsLinearEquivFinsupp R n).injective
  apply Finsupp.mapDomain_injective hsset_inj
  have hc := congrArg ((TopCat.toSSet.obj (TopCat.of B)).chainsLinearEquivFinsupp R n) h
  let c₁' : ((TopCat.toSSet.obj (TopCat.of A)).chainComplex (ModuleCat.of R R)).X n := c₁
  let c₂' : ((TopCat.toSSet.obj (TopCat.of A)).chainComplex (ModuleCat.of R R)).X n := c₂
  have hc1 := (TopCat.toSSet.obj (TopCat.of A)).chainsLinearEquivFinsupp_chainComplexMap_f
    (TopCat.toSSet.map (TopCat.ofHom f)) c₁'
  have hc2 := (TopCat.toSSet.obj (TopCat.of A)).chainsLinearEquivFinsupp_chainComplexMap_f
    (TopCat.toSSet.map (TopCat.ofHom f)) c₂'
  exact hc1.symm.trans (hc.trans hc2)

private theorem doubleTelescopeIncl_homotopic_add_iterate {X : Type u} [TopologicalSpace X]
    (seq : ∀ _ : ℤ, C(X, X)) (f : C(X, X)) (hseq : ∀ n, seq n = f) (M : ℤ) (k : ℕ) :
    (doubleTelescopeIncl seq M).Homotopic
      ((doubleTelescopeIncl seq (M + (k : ℤ))).comp (iterC f k)) := by
  induction k with
  | zero =>
    rw [Int.ofNat_zero, add_zero, iterC_zero, ContinuousMap.comp_id]
  | succ k ih =>
    have hstep :=
      (doubleTelescopeIncl_homotopic_succ_comp seq (M + (k : ℤ))).comp
        (ContinuousMap.Homotopic.refl (iterC f k))
    have hadd : M + (k : ℤ) + 1 = M + ((k + 1 : ℕ) : ℤ) := by omega
    rw [hseq (M + (k : ℤ)), hadd, ContinuousMap.comp_assoc, ← iterC_succ_left] at hstep
    exact ih.trans hstep

private def localPushPath {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (K : ℕ) (i : ℤ) (x : X i) (r : ℝ) :
    DoubleMappingTelescope f :=
  match K with
  | 0 => DoubleMappingTelescope.mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
  | K + 1 =>
    if r ≤ 1 then DoubleMappingTelescope.mk f ⟨i, (x, projIcc 0 1 zero_le_one r)⟩
    else localPushPath f K (i + 1) (f i x) (r - 1)

private theorem localPushPath_nonpos {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (K : ℕ) (i : ℤ) (x : X i) {r : ℝ} (hr : r ≤ 0) :
    localPushPath f K i x r = DoubleMappingTelescope.mk f ⟨i, (x, 0)⟩ := by
  have h0 : projIcc 0 1 zero_le_one r = (0 : I) := projIcc_of_le_left zero_le_one hr
  cases K with
  | zero => simp [localPushPath, h0]
  | succ K => simp [localPushPath, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : r ≤ 1) h, h0]

private theorem localPushPath_unitInterval {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (K : ℕ) (i : ℤ) (x : X i) (t : I) :
    localPushPath f K i x (t : ℝ) = DoubleMappingTelescope.mk f ⟨i, (x, t)⟩ := by
  cases K with
  | zero => simp [localPushPath]
  | succ K => simp [localPushPath, t.2.2]

private theorem continuous_localPushPath {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (K : ℕ) (i : ℤ) :
    Continuous (fun p : X i × ℝ ↦ localPushPath f K i p.1 p.2) := by
  induction K generalizing i with
  | zero =>
    exact (DoubleMappingTelescope.mk f).continuous.comp
      (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  | succ K ih =>
    simp only [localPushPath]
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p hp ↦ ?_
    · exact (DoubleMappingTelescope.mk f).continuous.comp
        (continuous_sigmaMk.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
    · exact (ih (i + 1)).comp
        (((f i).continuous.comp continuous_fst).prodMk (continuous_snd.sub continuous_const))
    · have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
      rw [hp, sub_self, localPushPath_nonpos f K (i + 1) (f i p.1) le_rfl, h1]
      exact DoubleMappingTelescope.mk_glue f i p.1

private theorem localPushPath_add_one {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (K : ℕ) (i : ℤ) (x : X i) {r : ℝ} (hr : 0 ≤ r) :
    localPushPath f (K + 1) i x (r + 1) = localPushPath f K (i + 1) (f i x) r := by
  simp only [localPushPath]; split_ifs with h
  · obtain rfl : r = 0 := by linarith
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
    rw [zero_add, localPushPath_nonpos f K (i + 1) (f i x) le_rfl, h1]
    exact DoubleMappingTelescope.mk_glue f i x
  · rw [add_sub_cancel_right]

private theorem localPushPath_at_end_mem_range {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (K : ℕ) :
    ∀ (i j : ℤ) (_ : i + ((K + 1 : ℕ) : ℤ) = j) (x : X i),
      localPushPath f K i x ((K : ℝ) + 1) ∈ range (doubleTelescopeIncl f j) := by
  induction K with
  | zero =>
    intro i j h x
    obtain rfl : j = i + 1 := by omega
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
    refine ⟨f i x, ?_⟩
    simp only [localPushPath, Nat.cast_zero, zero_add, h1]
    rw [DoubleMappingTelescope.mk_glue f i x, doubleTelescopeIncl_apply]
  | succ K ih =>
    intro i j h x
    have hcast : ((K + 1 : ℕ) : ℝ) + 1 = ((K : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, localPushPath_add_one f K i x (by positivity)]
    exact ih (i + 1) j (by omega) (f i x)

private def localStageCylHomotopy {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (N i : ℤ) : C((X i × I) × I, DoubleMappingTelescope f) :=
  if _ : i < N then
    let K := (N - 1 - i).toNat
    ⟨fun p ↦ localPushPath f K i p.1.1 ((1 - (p.2 : ℝ)) * (p.1.2 : ℝ) + (p.2 : ℝ) * ((K : ℝ) + 1)),
      (continuous_localPushPath f K i).comp
        ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))⟩
  else
    ⟨fun p ↦ DoubleMappingTelescope.mk f ⟨i, p.1⟩,
      (DoubleMappingTelescope.mk f).continuous.comp (continuous_sigmaMk.comp continuous_fst)⟩

private def localStagePushHomotopy {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (N : ℤ) :
    C(I × DoubleMappingTelescope f, DoubleMappingTelescope f) :=
  telHomotopy f (localStageCylHomotopy f N) fun i x s ↦ by
    simp only [localStageCylHomotopy]
    by_cases hi : i + 1 < N
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < N) h,
        dite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simp only [ContinuousMap.coe_mk, Icc.coe_one, mul_one, Icc.coe_zero, mul_zero, zero_add]
      set K₁ := (N - 1 - (i + 1)).toNat
      have hK : (N - 1 - i).toNat = K₁ + 1 := by omega
      rw [hK, show (1 - (s : ℝ)) + (s : ℝ) * (((K₁ + 1 : ℕ) : ℝ) + 1) =
        (s : ℝ) * ((K₁ : ℝ) + 1) + 1 by push_cast; ring]
      exact localPushPath_add_one f K₁ i x (mul_nonneg s.2.1 (by positivity))
    · by_cases heq : i + 1 = N
      · rw [dite_eq_left_iff.mpr fun h ↦ absurd (by omega : i < N) h,
          dite_eq_right_iff.mpr fun h ↦ absurd h hi]
        have hK0 : (N - 1 - i).toNat = 0 := by omega
        simp only [hK0, ContinuousMap.coe_mk, Icc.coe_one, mul_one, Nat.cast_zero, zero_add]
        rw [show (1 - (s : ℝ)) + (s : ℝ) = ((1 : I) : ℝ) by simp,
          localPushPath_unitInterval f 0 i x 1]
        exact DoubleMappingTelescope.mk_glue f i x
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ i < N),
          dite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact DoubleMappingTelescope.mk_glue f i x

private theorem localStagePushHomotopy_zero {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]
    (f : ∀ n : ℤ, C(X n, X (n + 1))) (N : ℤ) (z : DoubleMappingTelescope f) :
    localStagePushHomotopy f N (0, z) = z := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  rw [localStagePushHomotopy, telHomotopy_mk]; simp only [localStageCylHomotopy]; split_ifs
  · simp only [ContinuousMap.coe_mk, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact localPushPath_unitInterval f (N - 1 - i).toNat i x t
  · rfl

private theorem localStagePushHomotopy_one_mem_range_incl {X : ℤ → Type u}
    [∀ n, TopologicalSpace (X n)] (f : ∀ n : ℤ, C(X n, X (n + 1))) (N : ℤ)
    {z : DoubleMappingTelescope f} (hz : doubleTelescopeHeight f z ≤ (N : ℝ)) :
    localStagePushHomotopy f N (1, z) ∈ range (doubleTelescopeIncl f N) := by
  obtain ⟨⟨i, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f z
  simp only [doubleTelescopeHeight_mk] at hz
  rw [localStagePushHomotopy, telHomotopy_mk]; simp only [localStageCylHomotopy]; split_ifs with hlt
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact localPushPath_at_end_mem_range f (N - 1 - i).toNat i N (by omega) x
  · have hi : i = N := by
      have : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_of_not_gt hlt
      exact_mod_cast le_antisymm (by linarith [t.2.1]) this
    subst hi
    obtain rfl : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1])
    exact ⟨x, doubleTelescopeIncl_apply f i x⟩

/-- Every singular homology class of a bi-infinite mapping telescope `DoubleMappingTelescope seq`
factors through some stage inclusion `doubleTelescopeIncl seq M`. -/
private theorem exists_stage_factorization_singularHomology {X : ℤ → Type u}
    [∀ n, TopologicalSpace (X n)] (seq : ∀ n : ℤ, C(X n, X (n + 1))) {R : Type u} [CommRing R]
    (r : ℕ)
    (w : ((singularChains R).obj (TopCat.of (DoubleMappingTelescope seq))).homology r) :
    ∃ (M : ℤ) (y : ((singularChains R).obj (TopCat.of (X M))).homology r),
      ContinuousMap.singularHomologyMap R r (doubleTelescopeIncl seq M) y = w := by
  classical
  let Y := DoubleMappingTelescope seq
  let CY := (singularChains R).obj (TopCat.of Y)
  have hsurj : Function.Surjective (CY.homologyπ r) :=
    (ModuleCat.epi_iff_surjective (CY.homologyπ r)).mp inferInstance
  obtain ⟨c, rfl⟩ := hsurj w
  let z : CY.X r := CY.iCycles r c
  let zF : ((TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋r⦌)) →₀ R :=
    (TopCat.toSSet.obj (TopCat.of Y)).chainsLinearEquivFinsupp R r z
  have _ : CompactSpace (SimplexCategory.toTop.{u}.obj ⦋r⦌) := compactSpace_toTop_obj ⦋r⦌
  have hbd : ∀ (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋r⦌)),
      ∃ m : ℤ, ∀ t : SimplexCategory.toTop.{u}.obj ⦋r⦌,
        doubleTelescopeHeight seq (TauCeti.TopCat.simplexMap s t) ≤ (m : ℝ) := by
    intro s
    obtain ⟨hi, hhi⟩ :=
      (isCompact_range
        ((doubleTelescopeHeight seq).continuous.comp
          (TauCeti.TopCat.simplexMap s).continuous)).bddAbove
    exact ⟨⌈hi⌉, fun t ↦ (hhi (mem_range_self t)).trans (Int.le_ceil hi)⟩
  choose bound hbound using hbd
  let M : ℤ := zF.support.fold max 0 bound
  have hM : ∀ s ∈ zF.support, ∀ t : SimplexCategory.toTop.{u}.obj ⦋r⦌,
      doubleTelescopeHeight seq (TauCeti.TopCat.simplexMap s t) ≤ (M : ℝ) := by
    intro s hs t
    have hfold : ∀ (S : Finset _) (_ : s ∈ S), bound s ≤ S.fold max 0 bound := by
      intro S
      induction S using Finset.induction with
      | empty => intro h; exact (Finset.notMem_empty s h).elim
      | @insert a S ha ih =>
        intro h
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp h with rfl | hS
        · exact le_max_left _ _
        · exact (ih hS).trans (le_max_right _ _)
    have hle : bound s ≤ M := hfold zF.support hs
    exact (hbound s t).trans (by exact_mod_cast hle)
  let U : Set Y := Set.ofPred fun p : Y ↦ doubleTelescopeHeight seq p ≤ (M : ℝ)
  let ιU : C(U, Y) := ContinuousMap.subtypeVal U
  let CU := (singularChains R).obj (TopCat.of U)
  have hlift : ∀ (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋r⦌)), s ∈ zF.support →
      ∃ sU : (TopCat.toSSet.obj (TopCat.of U)).obj (Opposite.op ⦋r⦌),
        (TopCat.toSSet.map (TopCat.ofHom ιU)).app (Opposite.op ⦋r⦌) sU = s := by
    intro s hs
    let gU : C(SimplexCategory.toTop.{u}.obj ⦋r⦌, U) :=
      ⟨fun t ↦ ⟨TauCeti.TopCat.simplexMap s t, hM s hs t⟩,
        (TauCeti.TopCat.simplexMap s).continuous.subtype_mk (hM s hs)⟩
    obtain ⟨sU, hsU⟩ :=
      TauCeti.TopCat.simplexMap_surjective (X := TopCat.of U) (n := Opposite.op ⦋r⦌) gU
    refine ⟨sU, TauCeti.TopCat.simplexMap_injective ?_⟩
    rw [TauCeti.TopCat.simplexMap_app, hsU]
    ext t
    rfl
  let fU : ((TopCat.toSSet.obj (TopCat.of U)).obj (Opposite.op ⦋r⦌)) →₀ R :=
    zF.support.sum fun s ↦
      if hs : s ∈ zF.support then Finsupp.single (hlift s hs).choose (zF s) else 0
  have hfU_map : Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ιU)).app (Opposite.op ⦋r⦌))
      fU = zF := by
    dsimp only [fU]
    rw [← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
    calc
      ∑ s ∈ zF.support, (Finsupp.mapDomain.addMonoidHom _)
          (if hs : s ∈ zF.support then Finsupp.single (hlift s hs).choose (zF s) else 0)
          = ∑ s ∈ zF.support, Finsupp.single s (zF s) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            split_ifs
            rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
              (hlift s hs).choose_spec]
      _ = zF := Finsupp.sum_single zF
  let zU : CU.X r := ((TopCat.toSSet.obj (TopCat.of U)).chainsLinearEquivFinsupp R r).symm fU
  have hzU_map : ((singularChains R).map (TopCat.ofHom ιU)).f r zU = z := by
    apply ((TopCat.toSSet.obj (TopCat.of Y)).chainsLinearEquivFinsupp R r).injective
    let zU' : ((TopCat.toSSet.obj (TopCat.of U)).chainComplex (ModuleCat.of R R)).X r := zU
    have h1 := (TopCat.toSSet.obj (TopCat.of U)).chainsLinearEquivFinsupp_chainComplexMap_f
      (TopCat.toSSet.map (TopCat.ofHom ιU)) zU'
    have h2 : ((TopCat.toSSet.obj (TopCat.of U)).chainsLinearEquivFinsupp R r) zU' = fU :=
      LinearEquiv.apply_symm_apply _ fU
    exact h1.trans ((congrArg (Finsupp.mapDomain _) h2).trans hfU_map)
  have hzU_cyc : ∀ j : ℕ, CU.d r j zU = 0 := by
    intro j
    apply singularChains_map_f_injective ιU Subtype.val_injective j
    rw [map_zero]
    have hcomm := congrArg (fun φ ↦ φ zU) (((singularChains R).map (TopCat.ofHom ιU)).comm r j)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcomm
    rw [← hcomm, hzU_map]
    change (CY.iCycles r ≫ CY.d r j) c = 0
    rw [CY.iCycles_d]
    rfl
  have hnext : CU.d r (ComplexShape.down ℕ |>.next r) zU = 0 := hzU_cyc _
  let kU : ModuleCat.of R R ⟶ CU.X r := ModuleCat.ofHom (LinearMap.toSpanSingleton R (CU.X r) zU)
  have hkU : kU ≫ CU.d r (ComplexShape.down ℕ |>.next r) = 0 := by
    ext
    change CU.d r (ComplexShape.down ℕ |>.next r)
      (LinearMap.toSpanSingleton R (CU.X r) zU 1) = 0
    simp [hnext]
  let cU_map : ModuleCat.of R R ⟶ CU.cycles r :=
    CU.liftCycles kU (ComplexShape.down ℕ |>.next r) rfl hkU
  let cU : CU.cycles r := cU_map (1 : R)
  have hcU_i : CU.iCycles r cU = zU := by
    have hfac := congrArg (fun φ : ModuleCat.of R R ⟶ CU.X r ↦ φ (1 : R))
      (CU.liftCycles_i kU (ComplexShape.down ℕ |>.next r) rfl hkU)
    change CU.iCycles r cU = LinearMap.toSpanSingleton R (CU.X r) zU 1 at hfac
    simpa only [LinearMap.toSpanSingleton_apply, one_smul] using hfac
  have hcU_maps :
      HomologicalComplex.cyclesMap ((singularChains R).map (TopCat.ofHom ιU)) r cU = c := by
    apply ((ModuleCat.mono_iff_injective (CY.iCycles r)).mp inferInstance)
    have h := congrArg (fun φ ↦ φ cU)
      (HomologicalComplex.cyclesMap_i ((singularChains R).map (TopCat.ofHom ιU)) r)
    simp only [ModuleCat.comp_apply] at h
    rw [h, hcU_i, hzU_map]
  have hw_fac :
      ContinuousMap.singularHomologyMap R r ιU (CU.homologyπ r cU) = CY.homologyπ r c := by
    change HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom ιU)) r
        (CU.homologyπ r cU) = CY.homologyπ r c
    rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
      ModuleCat.comp_apply, hcU_maps]
  let ρ : C(Y, Y) :=
    ⟨fun p ↦ localStagePushHomotopy seq M (1, p),
      (localStagePushHomotopy seq M).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hρ_id : (ContinuousMap.id Y).Homotopic ρ :=
    ⟨{ toFun := localStagePushHomotopy seq M
       continuous_toFun := (localStagePushHomotopy seq M).continuous
       map_zero_left := localStagePushHomotopy_zero seq M
       map_one_left := fun _ ↦ rfl }⟩
  have hρU_mem : ∀ u : U, ρ (ιU u) ∈ range (doubleTelescopeIncl seq M) := fun u ↦
    localStagePushHomotopy_one_mem_range_incl seq M u.2
  choose rU_fun hrU using hρU_mem
  have hrU_cont : Continuous rU_fun :=
    (isClosedEmbedding_doubleTelescopeIncl seq M).isEmbedding.continuous_iff.mpr
      ((ρ.continuous.comp ιU.continuous).congr fun u ↦ (hrU u).symm)
  let rU : C(U, X M) := ⟨rU_fun, hrU_cont⟩
  have hcomp_eq : ρ.comp ιU = (doubleTelescopeIncl seq M).comp rU := by
    ext u
    exact (hrU u).symm
  refine ⟨M, ContinuousMap.singularHomologyMap R r rU (CU.homologyπ r cU), ?_⟩
  rw [← ContinuousMap.singularHomologyMap_comp, ← hcomp_eq, ContinuousMap.singularHomologyMap_comp,
    hw_fac, ← ContinuousMap.singularHomologyMap_eq_of_homotopic R r hρ_id,
    ContinuousMap.singularHomologyMap_id]

end HomologySupport

/-! ### Section 4: Proof of Theorem 5.3 (`mainResult_connected` and `mainResult`) -/

section MainTheorem

private theorem subgroupQuotient_cwComplex_cellDim {B : Type u} [TopologicalSpace B] [T2Space B]
    [CWComplex (univ : Set B)] (z₀ : B) (H : Subgroup (FundamentalGroup B z₀)) {d : ℕ}
    (hd : RelCWComplex.cellDim (univ : Set B) ≤ (d : ℕ∞)) :
    let _ : CWComplex (univ : Set (UniversalCover.SubgroupQuotient z₀ H)) :=
      cwComplexPreimage (univ : Set B) (UniversalCover.isCoveringMap_subgroupQuotientProj z₀ H)
    RelCWComplex.cellDim (univ : Set (UniversalCover.SubgroupQuotient z₀ H)) ≤ (d : ℕ∞) :=
  cellDim_cwComplexPreimage_le (UniversalCover.isCoveringMap_subgroupQuotientProj z₀ H) hd

/-- Every unpointed homotopy idempotent on a connected finite-dimensional Hausdorff CW complex
splits in the unpointed CW homotopy category. -/
theorem mainResult_connected {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ (α := K))] [ConnectedSpace K]
    [RelCWComplex.FiniteDimensional (univ (α := K))]
    {f : C(K, K)} (hf : IsHomotopyIdempotent f) :
    SplitsHomotopyIdempotent f := by
  by_contra hns
  obtain ⟨x₀, f₁, hx₀, hff₁, hf₁_cell⟩ := exists_homotopic_pointed_cellular f
  have hf₁_idem : IsHomotopyIdempotent f₁ := hf.of_homotopic hff₁
  have hf₁_ns : ¬ SplitsHomotopyIdempotent f₁ := fun hs ↦
    hns ((SplitsHomotopyIdempotent.homotopy_invariant hff₁).mpr hs)
  obtain ⟨H⟩ := hf₁_idem.homotopic_comp_self
  obtain ⟨m, hm⟩ := exists_nat_cellDim_le (K := K)
  have _ : PathConnectedSpace K := pathConnectedSpace_of_connectedSpace_cwComplex
  have hθ_inj : Function.Injective (inducedThompsonHom f₁ hx₀ H) :=
    algebraicObstruction f₁ hx₀ H hf₁_ns
  let _ : CWComplex (univ : Set (Telescope f₁)) := cwComplexTelescope f₁ hf₁_cell
  have hdimTel : RelCWComplex.cellDim (univ : Set (Telescope f₁)) ≤ ((m + 1 : ℕ) : ℕ∞) :=
    cellDim_telescope_le f₁ hf₁_cell hm
  let z₀ : Telescope f₁ := doubleTelescopeIncl (fun _ : ℤ ↦ f₁) 0 x₀
  let E := UniversalCover z₀
  have hcovE : IsCoveringMap (UniversalCover.proj : E → Telescope f₁) :=
    UniversalCover.isCoveringMap z₀
  have _ : T2Space E := hcovE.t2Space
  let _ : CWComplex (univ : Set E) := cwComplexPreimage (univ : Set (Telescope f₁)) hcovE
  have hdimE : RelCWComplex.cellDim (univ : Set E) ≤ ((m + 1 : ℕ) : ℕ∞) :=
    cellDim_cwComplexPreimage_le hcovE hdimTel
  let R := ULift.{u} ℤ
  obtain ⟨r, hr_le, hvanish, x, hx_ne⟩ := exists_top_nonzero_singularHomology (X := E) hdimE
  obtain ⟨eTel, heTel⟩ := universalCoverOfTel_self f₁ x₀ hx₀ hf₁_cell
  let seq := universalLiftSeq (fun _ : ℤ ↦ f₁) (fun _ ↦ x₀) (fun _ ↦ hx₀)
  let liftTel := universalCoverTelLift (fun _ : ℤ ↦ f₁) (fun _ ↦ x₀) (fun _ ↦ hx₀)
    (fun _ ↦ hf₁_cell)
  let xTel : ((singularChains R).obj (TopCat.of (DoubleMappingTelescope seq))).homology r :=
    (eTel.singularHomologyIso (ModuleCat.of R R) r).inv x
  have hxTel_map : ContinuousMap.singularHomologyMap R r liftTel xTel = x := by
    have h1 := (eTel.singularHomologyIso (ModuleCat.of R R) r).inv_hom_id_apply x
    rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, heTel] at h1
    exact h1
  let ftilde : C(UniversalCover x₀, UniversalCover x₀) := UniversalCover.mapOfEq f₁ hx₀
  have hseq_def : ∀ n : ℤ, seq n = ftilde := fun n ↦
    universalLiftSeq_def (fun _ : ℤ ↦ f₁) (fun _ ↦ x₀) (fun _ ↦ hx₀) n
  obtain ⟨M, y, hy⟩ := exists_stage_factorization_singularHomology seq r xTel
  let k : ℕ := 3 * m + 7
  let N : ℤ := M + ((k + 1 : ℕ) : ℤ)
  have hstage_hom :
      (doubleTelescopeIncl seq M).Homotopic
        ((doubleTelescopeIncl seq N).comp (iterC ftilde (k + 1))) :=
    doubleTelescopeIncl_homotopic_add_iterate seq ftilde hseq_def M (k + 1)
  have hx_fac :
      ContinuousMap.singularHomologyMap R r
        (liftTel.comp ((doubleTelescopeIncl seq N).comp (iterC ftilde (k + 1))))
        y = x := by
    rw [ContinuousMap.singularHomologyMap_comp,
      ← ContinuousMap.singularHomologyMap_eq_of_homotopic R r hstage_hom, hy, hxTel_map]
  let ψ : Multiplicative (Fin (m + 2) → ℤ) →* FundamentalGroup (Telescope f₁) z₀ :=
    (stageFundamentalGroupHom (fun _ : ℤ ↦ f₁) (fun _ ↦ x₀) (fun _ ↦ hx₀) N).comp
      ((inducedThompsonHom f₁ hx₀ H).comp (thompsonFreeAbelianFinHom (m + 2)))
  have hψ_inj : Function.Injective ψ :=
    (stageFundamentalGroupHom_comp_inducedThompsonHom_injective f₁ hx₀ H hθ_inj N).comp
      (thompsonFreeAbelianFinHom_injective (m + 2))
  let Hsub : Subgroup (FundamentalGroup (Telescope f₁) z₀) := ψ.range
  have _ : ContinuousConstSMul Hsub E := ⟨fun g ↦ continuous_const_smul g.1⟩
  let eH : Hsub ≃* Multiplicative (Fin (m + 2) → ℤ) :=
    (MulEquiv.ofBijective ψ.rangeRestrict
      ⟨fun a b hab ↦ hψ_inj (congrArg Subtype.val hab), ψ.rangeRestrict_surjective⟩).symm
  have hx_gen : ∀ j : Fin (m + 2),
      coveringDeckHomologyMap (E := E) (R := R) (ψ (Multiplicative.ofAdd (Pi.single j 1))) r x =
        x := by
    intro j
    have hψj : ψ (Multiplicative.ofAdd (Pi.single j 1)) =
        stageFundamentalGroupHom (fun _ : ℤ ↦ f₁) (fun _ ↦ x₀) (fun _ ↦ hx₀) N
          (inducedThompsonHom f₁ hx₀ H (ThompsonGroupFReal.freeAbelianGen j.1)) := by
      simp only [ψ, MonoidHom.comp_apply, thompsonFreeAbelianFinHom_single, zpow_one]
    have hsmul_comm :
        (deckSmulMap (ψ (Multiplicative.ofAdd (Pi.single j 1)))).comp
            (liftTel.comp ((doubleTelescopeIncl seq N).comp (iterC ftilde (k + 1)))) =
          liftTel.comp ((doubleTelescopeIncl seq N).comp
            ((deckSmulMap (inducedThompsonHom f₁ hx₀ H
                (ThompsonGroupFReal.freeAbelianGen j.1))).comp
              (iterC ftilde (k + 1)))) := by
      refine ContinuousMap.ext fun u ↦ ?_
      rw [hψj]
      exact (universalCoverTelLift_incl_smul (fun _ : ℤ ↦ f₁) (fun _ ↦ x₀) (fun _ ↦ hx₀)
        (fun _ ↦ hf₁_cell) N _ _).symm
    have hact_hom :
        ((deckSmulMap (ψ (Multiplicative.ofAdd (Pi.single j 1)))).comp
            (liftTel.comp ((doubleTelescopeIncl seq N).comp (iterC ftilde (k + 1))))).Homotopic
          (liftTel.comp ((doubleTelescopeIncl seq N).comp (iterC ftilde (k + 1)))) := by
      rw [hsmul_comm]
      exact (ContinuousMap.Homotopic.refl liftTel).comp
        ((ContinuousMap.Homotopic.refl (doubleTelescopeIncl seq N)).comp
          (universalLift_freeAbelianGen_homotopic f₁ hx₀ H (by omega : 3 * j.1 + 1 < k)))
    have hcov_eq :
        coveringDeckHomologyMap (E := E) (R := R) (ψ (Multiplicative.ofAdd (Pi.single j 1))) r x =
          ContinuousMap.singularHomologyMap R r
            (deckSmulMap (ψ (Multiplicative.ofAdd (Pi.single j 1)))) x := by
      rw [coveringDeckHomologyMap_def]
      rfl
    rw [hcov_eq, ← hx_fac, ← ContinuousMap.singularHomologyMap_comp,
      ContinuousMap.singularHomologyMap_eq_of_homotopic R r hact_hom, hx_fac]
  have hx_inv_sub : ∀ g : Hsub, coveringDeckHomologyMap (E := E) (R := R) g r x = x := by
    have hmul : ∀ g₁ g₂ : FundamentalGroup (Telescope f₁) z₀,
        coveringDeckHomologyMap (E := E) (R := R) g₁ r x = x →
        coveringDeckHomologyMap (E := E) (R := R) g₂ r x = x →
        coveringDeckHomologyMap (E := E) (R := R) (g₁ * g₂) r x = x := by
      intro g₁ g₂ h1 h2
      rw [← coveringDeckHomologyMap_mul_apply, h2, h1]
    have hinv : ∀ g : FundamentalGroup (Telescope f₁) z₀,
        coveringDeckHomologyMap (E := E) (R := R) g r x = x →
        coveringDeckHomologyMap (E := E) (R := R) g⁻¹ r x = x := by
      intro g hg
      have h1 : coveringDeckHomologyMap (E := E) (R := R) g⁻¹ r
          (coveringDeckHomologyMap (E := E) (R := R) g r x) = x := by
        rw [coveringDeckHomologyMap_mul_apply, inv_mul_cancel, coveringDeckHomologyMap_one]
        rfl
      rwa [hg] at h1
    have hzpow : ∀ (g : FundamentalGroup (Telescope f₁) z₀) (n : ℤ),
        coveringDeckHomologyMap (E := E) (R := R) g r x = x →
        coveringDeckHomologyMap (E := E) (R := R) (g ^ n) r x = x := by
      intro g n hg
      induction n using Int.induction_on with
      | zero =>
        rw [zpow_zero, coveringDeckHomologyMap_one]
        rfl
      | succ k ih =>
        rw [zpow_add, zpow_one]
        exact hmul _ _ ih hg
      | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
        exact hmul _ _ ih (hinv g hg)
    have hψ_all : ∀ v : Fin (m + 2) → ℤ,
        coveringDeckHomologyMap (E := E) (R := R) (ψ (Multiplicative.ofAdd v)) r x = x := by
      intro v
      have hv : Multiplicative.ofAdd v =
          ∏ j : Fin (m + 2), Multiplicative.ofAdd (Pi.single j (1 : ℤ)) ^ v j := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, toAdd_prod]
        ext i
        rw [Finset.sum_apply]
        have hterm : ∀ j : Fin (m + 2),
            (Multiplicative.toAdd
                (Multiplicative.ofAdd (Pi.single j (1 : ℤ) : Fin (m + 2) → ℤ) ^ v j)) i =
              if i = j then v j else 0 := by
          intro j
          rw [toAdd_zpow, toAdd_ofAdd, Pi.smul_apply, zsmul_eq_mul, Pi.single_apply]
          split_ifs <;> simp
        simp_rw [hterm]
        simp
      have hprod : ∀ S : Finset (Fin (m + 2)),
          coveringDeckHomologyMap (E := E) (R := R)
            (ψ (∏ j ∈ S, Multiplicative.ofAdd (Pi.single j (1 : ℤ)) ^ v j)) r x = x := by
        intro S
        induction S using Finset.induction with
        | empty =>
          rw [Finset.prod_empty, map_one, coveringDeckHomologyMap_one]
          rfl
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, map_mul]
          refine hmul _ _ ?_ ih
          rw [map_zpow]
          exact hzpow _ (v a) (hx_gen a)
      rw [hv]
      exact hprod Finset.univ
    intro ⟨g, hg⟩
    have hsub_eq : coveringDeckHomologyMap (E := E) (R := R) (⟨g, hg⟩ : Hsub) r x =
        coveringDeckHomologyMap (E := E) (R := R) g r x := by
      rw [coveringDeckHomologyMap_def, coveringDeckHomologyMap_def]
    rw [hsub_eq]
    obtain ⟨v, rfl⟩ := hg
    exact hψ_all v.toAdd
  let B := UniversalCover.SubgroupQuotient z₀ Hsub
  let qH : E → B := UniversalCover.subgroupQuotientMap z₀ Hsub
  have _ : T2Space B := UniversalCover.instT2SpaceSubgroupQuotient z₀ Hsub
  let _ : CWComplex (univ : Set B) :=
    cwComplexPreimage (univ : Set (Telescope f₁))
      (UniversalCover.isCoveringMap_subgroupQuotientProj z₀ Hsub)
  have hdimB : RelCWComplex.cellDim (univ : Set B) ≤ ((m + 1 : ℕ) : ℕ∞) :=
    subgroupQuotient_cwComplex_cellDim z₀ Hsub hdimTel
  have hqH : IsQuotientCoveringMap qH Hsub :=
    UniversalCover.isQuotientCoveringMap_subgroupQuotientMap z₀ Hsub
  have hbound :=
    (dimensionLemma_covering (E := E) (B := B) (R := R) hqH eH hvanish hx_ne hx_inv_sub).2
  have hle : (((m + 2 + r : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((m + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    hbound.trans hdimB
  have hnat : m + 2 + r ≤ m + 1 := by exact_mod_cast hle
  omega

private theorem mem_componentSubcomplex_of_joined {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] {c : ConnectedComponents (univ : Set K)} {x y : K}
    (hx : x ∈ (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K))
    (hxy : Joined x y) :
    y ∈ (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K) := by
  change x ∈ Topology.CWComplex.componentSubcomplex (univ : Set K) c at hx
  change y ∈ Topology.CWComplex.componentSubcomplex (univ : Set K) c
  rw [Topology.CWComplex.mem_componentSubcomplex_iff] at hx ⊢
  obtain ⟨_, hxc⟩ := hx
  refine ⟨mem_univ y, ?_⟩
  rw [← hxc]
  obtain ⟨γ⟩ := hxy
  have hsub : Joined (⟨x, mem_univ x⟩ : (univ : Set K)) ⟨y, mem_univ y⟩ :=
    ⟨{ toFun := fun t ↦ ⟨γ t, mem_univ _⟩
       continuous_toFun := γ.continuous.subtype_mk _
       source' := Subtype.ext γ.source
       target' := Subtype.ext γ.target }⟩
  exact (ConnectedComponents.coe_eq_coe' (x := (⟨y, mem_univ y⟩ : (univ : Set K)))
    (y := ⟨x, mem_univ x⟩)).mpr
    ((Topology.CWComplex.pathComponent_eq_connectedComponent (C := (univ : Set K))
      ⟨x, mem_univ x⟩) ▸ hsub)

private theorem splice_sigma_homotopy {ι : Type u} {A : ι → Type u} [∀ i, TopologicalSpace (A i)]
    {Z : Type u} [TopologicalSpace Z] {g₀ g₁ : ∀ i, C(A i, Z)}
    (hh : ∀ i, (g₀ i).Homotopic (g₁ i)) :
    (⟨fun p : Σ i, A i ↦ g₀ p.1 p.2, continuous_sigma fun i ↦ (g₀ i).continuous⟩ :
        C(Σ i, A i, Z)).Homotopic
      ⟨fun p : Σ i, A i ↦ g₁ p.1 p.2, continuous_sigma fun i ↦ (g₁ i).continuous⟩ := by
  let Hc : ∀ i, (g₀ i).Homotopy (g₁ i) := fun i ↦ (hh i).some
  let eProd : (I × Σ i, A i) ≃ₜ (Σ i, A i × I) :=
    (Homeomorph.prodComm I (Σ i, A i)).trans Homeomorph.sigmaProdDistrib
  refine ⟨{
    toFun := fun q ↦ Hc q.2.1 (q.1, q.2.2)
    continuous_toFun := by
      have hcomp :
          (fun q : I × Σ i, A i ↦ Hc q.2.1 (q.1, q.2.2)) =
            (fun r : Σ i, A i × I ↦ Hc r.1 (r.2.2, r.2.1)) ∘ eProd := by
        funext ⟨t, ⟨i, x⟩⟩
        rfl
      rw [hcomp]
      exact (continuous_sigma fun i ↦
        (Hc i).continuous.comp (continuous_snd.prodMk continuous_fst)).comp eProd.continuous
    map_zero_left := fun ⟨i, x⟩ ↦ (Hc i).map_zero_left x
    map_one_left := fun ⟨i, x⟩ ↦ (Hc i).map_one_left x
  }⟩

/-- If `f : C(K, K)` is an unpointed homotopy idempotent on a finite-dimensional Hausdorff CW
complex `K` (not necessarily connected), then `f` splits in the unpointed CW homotopy category. -/
theorem mainResult {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ (α := K))] [RelCWComplex.FiniteDimensional (univ (α := K))]
    {f : C(K, K)} (hf : IsHomotopyIdempotent f) :
    SplitsHomotopyIdempotent f := by
  let comp (c : ConnectedComponents (univ : Set K)) : Set K :=
    (Topology.CWComplex.componentSubcomplex (univ : Set K) c : Set K)
  let fU : C((univ : Set K), (univ : Set K)) := f.restrictPreimage univ
  let φ : ConnectedComponents (univ : Set K) → ConnectedComponents (univ : Set K) :=
    Quotient.lift (fun x : (univ : Set K) ↦ ConnectedComponents.mk (fU x)) fun x y hxy ↦ by
      have hcc : x ∈ connectedComponent y := by
        rw [← connectedComponent_eq_iff_mem]
        exact hxy
      exact (ConnectedComponents.coe_eq_coe').mpr
        (fU.continuous.mapsTo_connectedComponent y hcc)
  have hφ_mk : ∀ x : K, φ (ConnectedComponents.mk ⟨x, mem_univ x⟩) =
      ConnectedComponents.mk ⟨f x, mem_univ (f x)⟩ := fun _ ↦ rfl
  have hφ_idem : ∀ c, φ (φ c) = φ c := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hφ_mk x.1, hφ_mk (f x.1)]
    obtain ⟨H⟩ := (isHomotopyIdempotent_def f).mp hf
    have hjoin : Joined (⟨f (f x.1), mem_univ _⟩ : (univ : Set K)) ⟨f x.1, mem_univ _⟩ :=
      ⟨{ toFun := fun t ↦ ⟨H (t, x.1), mem_univ _⟩
         continuous_toFun :=
           (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
         source' := Subtype.ext (H.apply_zero x.1)
         target' := Subtype.ext (H.apply_one x.1) }⟩
    exact (ConnectedComponents.coe_eq_coe').mpr
      ((Topology.CWComplex.pathComponent_eq_connectedComponent (C := (univ : Set K))
        ⟨f x.1, mem_univ _⟩) ▸ hjoin.symm)
  have hf_maps : ∀ c (x : comp c), f x.1 ∈ comp (φ c) := by
    intro c ⟨x, hx⟩
    change x ∈ Topology.CWComplex.componentSubcomplex (univ : Set K) c at hx
    change f x ∈ Topology.CWComplex.componentSubcomplex (univ : Set K) (φ c)
    rw [Topology.CWComplex.mem_componentSubcomplex_iff] at hx ⊢
    refine ⟨mem_univ (f x), ?_⟩
    rw [← hx.2, hφ_mk x]
  let fComp (c : ConnectedComponents (univ : Set K)) : C(comp c, comp (φ c)) :=
    ⟨fun x ↦ ⟨f x.1, hf_maps c x⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let FixedComp := { c : ConnectedComponents (univ : Set K) // φ c = c }
  have hfSelf_mem : ∀ (c : FixedComp) (x : comp c.1), f x.1 ∈ comp c.1 := fun c x ↦ by
    have hfx : f x.1 ∈ comp (φ c.1) := hf_maps c.1 x
    rwa [c.2] at hfx
  let fSelf (c : FixedComp) : C(comp c.1, comp c.1) :=
    ⟨fun x ↦ ⟨f x.1, hfSelf_mem c x⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk (hfSelf_mem c)⟩
  have hfSelf_idem : ∀ c : FixedComp, IsHomotopyIdempotent (fSelf c) := by
    intro c
    rw [isHomotopyIdempotent_def]
    obtain ⟨H⟩ := (isHomotopyIdempotent_def f).mp hf
    have hmem : ∀ p : I × comp c.1, H (p.1, p.2.1) ∈ comp c.1 := by
      rintro ⟨t, x⟩
      have h0 : H (0, x.1) ∈ comp c.1 := by
        rw [H.apply_zero]
        change f (f x.1) ∈ comp c.1
        have h1 : f (f x.1) ∈ comp (φ (φ c.1)) := hf_maps (φ c.1) ⟨f x.1, hf_maps c.1 x⟩
        rwa [c.2, c.2] at h1
      have hmulI : ∀ s : I, s.1 * t.1 ∈ I := fun s ↦
        ⟨mul_nonneg s.2.1 t.2.1, (mul_le_of_le_one_left t.2.1 s.2.2).trans t.2.2⟩
      have hjoin : Joined (H (0, x.1)) (H (t, x.1)) := by
        let γ : Path (H (0, x.1)) (H (t, x.1)) :=
          { toFun := fun s ↦ H (⟨s.1 * t.1, hmulI s⟩, x.1)
            continuous_toFun :=
              H.continuous.comp ((Continuous.subtype_mk
                (continuous_subtype_val.mul continuous_const) hmulI).prodMk continuous_const)
            source' := by
              have h0' : (⟨(0 : I).1 * t.1, hmulI 0⟩ : I) = 0 := by ext; simp
              exact congrArg (fun u ↦ H (u, x.1)) h0'
            target' := by
              have h1' : (⟨(1 : I).1 * t.1, hmulI 1⟩ : I) = t := by ext; simp
              exact congrArg (fun u ↦ H (u, x.1)) h1' }
        exact ⟨γ⟩
      exact mem_componentSubcomplex_of_joined h0 hjoin
    exact ⟨{
      toFun := fun p ↦ ⟨H (p.1, p.2.1), hmem p⟩
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk hmem
      map_zero_left := fun x ↦ Subtype.ext (H.apply_zero x.1)
      map_one_left := fun x ↦ Subtype.ext (H.apply_one x.1)
    }⟩
  obtain ⟨dK, hdK⟩ := exists_nat_cellDim_le (K := K)
  have hsplit_comp : ∀ c : FixedComp,
      ∃ (Lc : Type u) (_ : TopologicalSpace Lc) (_ : T2Space Lc) (_ : CWComplex (univ : Set Lc))
        (dc : C(comp c.1, Lc)) (uc : C(Lc, comp c.1)),
        (dc.comp uc).Homotopic (.id Lc) ∧ (fSelf c).Homotopic (uc.comp dc) := by
    intro c
    let _ : CWComplex (univ : Set (comp c.1)) := AlgebraicTopology.cwComplexUniv (comp c.1)
    have _ : ConnectedSpace (comp c.1) :=
      isConnected_iff_connectedSpace.mp (Topology.CWComplex.isConnected_componentSubcomplex c.1)
    have hdimc : RelCWComplex.cellDim (univ : Set (comp c.1)) ≤ (dK : ℕ∞) := by
      rw [AlgebraicTopology.cellDim_cwComplexUniv (comp c.1), RelCWComplex.cellDim_le_iff]
      intro n ⟨i⟩
      exact (RelCWComplex.le_cellDim_of_nonempty_cell (C := (univ : Set K)) ⟨i.1⟩).trans hdK
    have _ : RelCWComplex.FiniteDimensional (univ : Set (comp c.1)) :=
      (RelCWComplex.cellDim_lt_top_iff_finiteDimensional (C := (univ : Set (comp c.1)))).mp
        (lt_of_le_of_lt hdimc (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top dK)))
    exact (splitsHomotopyIdempotent_def (fSelf c)).mp (mainResult_connected (hfSelf_idem c))
  choose Lc τLc hT2c hCWc dc uc hduc hudc using hsplit_comp
  let L := Σ c : FixedComp, Lc c
  let _ : ∀ c, TopologicalSpace (Lc c) := τLc
  let _ : ∀ c, T2Space (Lc c) := hT2c
  let _ : ∀ c, CWComplex (univ : Set (Lc c)) := hCWc
  let _ : CWComplex (univ : Set L) := Topology.CWComplex.sigmaUniv
  let S := Σ c : ConnectedComponents (univ : Set K), comp c
  let Φ : S ≃ₜ K :=
    (Topology.CWComplex.sigmaComponentHomeomorph (univ : Set K)).trans (Homeomorph.Set.univ K)
  let u : C(L, K) :=
    ⟨fun p ↦ (uc p.1 p.2 : K),
      continuous_sigma fun c ↦ continuous_subtype_val.comp (uc c).continuous⟩
  let dSigma : C(S, L) :=
    ⟨fun p ↦ ⟨⟨φ p.1, hφ_idem p.1⟩, dc ⟨φ p.1, hφ_idem p.1⟩ (fComp p.1 p.2)⟩,
      continuous_sigma fun c ↦ continuous_sigmaMk.comp
        ((dc ⟨φ c, hφ_idem c⟩).continuous.comp (fComp c).continuous)⟩
  let d : C(K, L) := dSigma.comp (Φ.symm : C(K, S))
  have hdu : (d.comp u).Homotopic (.id L) := by
    have hdu_eq : d.comp u =
        ⟨fun p : L ↦ ⟨p.1, dc p.1 (fSelf p.1 (uc p.1 p.2))⟩,
          continuous_sigma fun c ↦ continuous_sigmaMk.comp
            ((dc c).continuous.comp ((fSelf c).continuous.comp (uc c).continuous))⟩ := by
      have hpt : ∀ (a b : FixedComp), a = b → ∀ (p : comp a.1) (q : comp b.1),
          (p : K) = (q : K) → HEq (dc a p) (dc b q) := by
        rintro a _ rfl p q h
        rw [Subtype.ext h]
      refine ContinuousMap.ext fun ⟨c, y⟩ ↦ ?_
      change dSigma (Φ.symm (uc c y : K)) = _
      have hsymm : Φ.symm (uc c y : K) = ⟨c.1, uc c y⟩ := by
        apply Φ.injective
        rw [Homeomorph.apply_symm_apply]
        exact (Topology.CWComplex.sigmaComponentHomeomorph_apply
          (C := (univ : Set K)) ⟨c.1, uc c y⟩).symm
      rw [hsymm]
      dsimp only [dSigma, ContinuousMap.coe_mk]
      have hc_eq : (⟨φ c.1, hφ_idem c.1⟩ : FixedComp) = c := Subtype.ext c.2
      exact Sigma.ext hc_eq (hpt _ _ hc_eq _ _ rfl)
    rw [hdu_eq]
    have hcomp_hom : ∀ c : FixedComp,
        ((ContinuousMap.sigmaMk (i := c)).comp
            ((dc c).comp ((fSelf c).comp (uc c)))).Homotopic
          ((ContinuousMap.sigmaMk (i := c)).comp (.id (Lc c))) := by
      intro c
      have h1 : ((dc c).comp ((fSelf c).comp (uc c))).Homotopic
          ((dc c).comp (((uc c).comp (dc c)).comp (uc c))) :=
        (ContinuousMap.Homotopic.refl (dc c)).comp
          ((hudc c).comp (ContinuousMap.Homotopic.refl (uc c)))
      have hassoc : (dc c).comp (((uc c).comp (dc c)).comp (uc c)) =
          ((dc c).comp (uc c)).comp ((dc c).comp (uc c)) := by
        ext y; rfl
      have h2 : (((dc c).comp (uc c)).comp ((dc c).comp (uc c))).Homotopic (.id (Lc c)) := by
        simpa [ContinuousMap.id_comp] using (hduc c).comp (hduc c)
      exact (ContinuousMap.Homotopic.refl _).comp (h1.trans (hassoc ▸ h2))
    exact splice_sigma_homotopy (g₀ := fun c ↦ (ContinuousMap.sigmaMk (i := c)).comp
        ((dc c).comp ((fSelf c).comp (uc c))))
      (g₁ := fun c ↦ (ContinuousMap.sigmaMk (i := c)).comp (.id (Lc c))) hcomp_hom
  have hud : f.Homotopic (u.comp d) := by
    have hs_hom : ((f.comp f).comp (Φ : C(S, K))).Homotopic (u.comp dSigma) := by
      have hcomp_hom : ∀ c : ConnectedComponents (univ : Set K),
          ((ContinuousMap.subtypeVal (comp (φ c))).comp
              ((fSelf ⟨φ c, hφ_idem c⟩).comp (fComp c))).Homotopic
            ((ContinuousMap.subtypeVal (comp (φ c))).comp
              (((uc ⟨φ c, hφ_idem c⟩).comp (dc ⟨φ c, hφ_idem c⟩)).comp (fComp c))) :=
        fun c ↦ (ContinuousMap.Homotopic.refl _).comp
          ((hudc ⟨φ c, hφ_idem c⟩).comp (ContinuousMap.Homotopic.refl (fComp c)))
      have hspl := splice_sigma_homotopy hcomp_hom
      have hl : (⟨fun p : S ↦ ((fSelf ⟨φ p.1, hφ_idem p.1⟩ (fComp p.1 p.2)) : K),
            continuous_sigma fun c ↦
              ((ContinuousMap.subtypeVal (comp (φ c))).comp
                ((fSelf ⟨φ c, hφ_idem c⟩).comp (fComp c))).continuous⟩ : C(S, K)) =
          (f.comp f).comp (Φ : C(S, K)) := by
        ext ⟨c, x⟩
        change f (f x.1) = f (f (Φ ⟨c, x⟩))
        have hΦ : Φ ⟨c, x⟩ = x.1 :=
          Topology.CWComplex.sigmaComponentHomeomorph_apply (C := (univ : Set K)) ⟨c, x⟩
        rw [hΦ]
      have hr : (⟨fun p : S ↦
            ((uc ⟨φ p.1, hφ_idem p.1⟩ (dc ⟨φ p.1, hφ_idem p.1⟩ (fComp p.1 p.2))) : K),
            continuous_sigma fun c ↦
              ((ContinuousMap.subtypeVal (comp (φ c))).comp
                (((uc ⟨φ c, hφ_idem c⟩).comp (dc ⟨φ c, hφ_idem c⟩)).comp (fComp c))).continuous⟩ :
            C(S, K)) = u.comp dSigma := by
        ext ⟨c, x⟩; rfl
      rw [← hl, ← hr]
      exact hspl
    have hff_ud : (f.comp f).Homotopic (u.comp d) := by
      have h1 := hs_hom.comp (ContinuousMap.Homotopic.refl (Φ.symm : C(K, S)))
      have hl : ((f.comp f).comp (Φ : C(S, K))).comp (Φ.symm : C(K, S)) = f.comp f := by
        ext x; simp
      have hr : (u.comp dSigma).comp (Φ.symm : C(K, S)) = u.comp d := by
        ext x; rfl
      rwa [hl, hr] at h1
    exact hf.homotopic_comp_self.trans hff_ud
  exact (splitsHomotopyIdempotent_def f).mpr
    ⟨L, inferInstance, inferInstance, inferInstance, d, u, hdu, hud⟩

end MainTheorem

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `mainResult_connected` on `Sphere1` equipped with its canonical
`1`-dimensional CW complex structure and a nontrivial constant homotopy idempotent. -/
theorem mainResult_sphere_witness :
    let _ := sphereCWComplex (Fintype.card_fin 2)
    let _ := AlgebraicTopology.cwComplexUniv (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let f : C(Sphere1, Sphere1) := ContinuousMap.const Sphere1 Sphere1.east
    ConnectedSpace Sphere1 ∧
      RelCWComplex.FiniteDimensional (univ : Set Sphere1) ∧
      IsHomotopyIdempotent f ∧
      SplitsHomotopyIdempotent f := by
  let _ := sphereCWComplex (Fintype.card_fin 2)
  let _ := AlgebraicTopology.cwComplexUniv (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hdim_s : RelCWComplex.cellDim (univ : Set Sphere1) ≤ ((1 : ℕ) : ℕ∞) := by
    rw [AlgebraicTopology.cellDim_cwComplexUniv, RelCWComplex.cellDim_le_iff]
    intro n ⟨i⟩
    by_contra hgt
    have h2 : 2 ≤ n := by
      have : ¬ n ≤ 1 := fun h ↦ hgt (by exact_mod_cast h)
      omega
    exact (TauCeti.isEmpty_cell_sphereCWComplex (Fintype.card_fin 2) h2).false i
  have hfd : RelCWComplex.FiniteDimensional (univ : Set Sphere1) :=
    (RelCWComplex.cellDim_lt_top_iff_finiteDimensional (C := (univ : Set Sphere1))).mp
      (lt_of_le_of_lt hdim_s (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1)))
  have hconn : ConnectedSpace Sphere1 :=
    (EuclideanSpace.sphereHomeomorphCircle.symm.surjective).connectedSpace
      EuclideanSpace.sphereHomeomorphCircle.symm.continuous
  let f : C(Sphere1, Sphere1) := ContinuousMap.const Sphere1 Sphere1.east
  have hf : IsHomotopyIdempotent f := by
    rw [isHomotopyIdempotent_def]
    have hcomp : f.comp f = f := by ext x; rfl
    rw [hcomp]
  exact ⟨hconn, hfd, hf, mainResult_connected hf⟩

/-- Non-vacuity witness for `mainResult` on the disconnected `1`-dimensional CW complex
`Σ _ : Bool, Sphere1`, using the idempotent collapsing both circle components onto the `false`
component. -/
theorem mainResult_disconnected_witness :
    let _ := sphereCWComplex (Fintype.card_fin 2)
    let _ := AlgebraicTopology.cwComplexUniv (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let _ : CWComplex (univ : Set (Σ _ : Bool, Sphere1)) := Topology.CWComplex.sigmaUniv
    let f : C(Σ _ : Bool, Sphere1, Σ _ : Bool, Sphere1) :=
      ⟨fun p ↦ ⟨false, p.2⟩,
        continuous_sigma fun _ ↦
          @continuous_sigmaMk Bool (fun _ ↦ Sphere1) _ false⟩
    ¬ ConnectedSpace (Σ _ : Bool, Sphere1) ∧
      RelCWComplex.FiniteDimensional (univ : Set (Σ _ : Bool, Sphere1)) ∧
      IsHomotopyIdempotent f ∧
      SplitsHomotopyIdempotent f := by
  let _ := sphereCWComplex (Fintype.card_fin 2)
  let _ := AlgebraicTopology.cwComplexUniv (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let _ : CWComplex (univ : Set (Σ _ : Bool, Sphere1)) := Topology.CWComplex.sigmaUniv
  have hdim_s : RelCWComplex.cellDim (univ : Set Sphere1) ≤ ((1 : ℕ) : ℕ∞) := by
    rw [AlgebraicTopology.cellDim_cwComplexUniv, RelCWComplex.cellDim_le_iff]
    intro n ⟨i⟩
    by_contra hgt
    have h2 : 2 ≤ n := by
      have : ¬ n ≤ 1 := fun h ↦ hgt (by exact_mod_cast h)
      omega
    exact (TauCeti.isEmpty_cell_sphereCWComplex (Fintype.card_fin 2) h2).false i
  have hdim_sig : RelCWComplex.cellDim (univ : Set (Σ _ : Bool, Sphere1)) ≤ ((1 : ℕ) : ℕ∞) := by
    rw [RelCWComplex.cellDim_le_iff]
    intro n ⟨i⟩
    exact (RelCWComplex.le_cellDim_of_nonempty_cell (C := (univ : Set Sphere1))
      ⟨(Topology.CWComplex.sigmaUnivCellEquiv n i).2⟩).trans hdim_s
  have hfd : RelCWComplex.FiniteDimensional (univ : Set (Σ _ : Bool, Sphere1)) :=
    (RelCWComplex.cellDim_lt_top_iff_finiteDimensional
      (C := (univ : Set (Σ _ : Bool, Sphere1)))).mp
      (lt_of_le_of_lt hdim_sig (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1)))
  have hnotconn : ¬ ConnectedSpace (Σ _ : Bool, Sphere1) := by
    intro hconn
    have hcont : Continuous (Sigma.fst : (Σ _ : Bool, Sphere1) → Bool) :=
      continuous_sigma fun b ↦ continuous_const (y := b)
    have hsurj : Function.Surjective (Sigma.fst : (Σ _ : Bool, Sphere1) → Bool) :=
      fun b ↦ ⟨⟨b, Sphere1.east⟩, rfl⟩
    have hconnBool : ConnectedSpace Bool := hsurj.connectedSpace hcont
    have hclopen : IsClopen ({false} : Set Bool) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    rcases isClopen_iff.mp hclopen with hempty | huniv
    · exact (hempty ▸ mem_singleton false : false ∈ (∅ : Set Bool))
    · exact Bool.noConfusion (mem_singleton_iff.mp (huniv ▸ mem_univ true))
  let f : C(Σ _ : Bool, Sphere1, Σ _ : Bool, Sphere1) :=
    ⟨fun p ↦ ⟨false, p.2⟩,
      continuous_sigma fun _ ↦
        @continuous_sigmaMk Bool (fun _ ↦ Sphere1) _ false⟩
  have hf : IsHomotopyIdempotent f := by
    rw [isHomotopyIdempotent_def]
    have hcomp : f.comp f = f := ContinuousMap.ext fun _ ↦ rfl
    rw [hcomp]
  exact ⟨hnotconn, hfd, hf, mainResult hf⟩

end Witnesses

end Papers.arxiv_2408_02785
