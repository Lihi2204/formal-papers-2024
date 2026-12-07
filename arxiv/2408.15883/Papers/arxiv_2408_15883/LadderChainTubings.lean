module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.PlaneBinaryTubing
public import Papers.arxiv_2408_15883.CompatibleLabelings
public import Papers.arxiv_2408_15883.ApproximationODEs
public import Papers.arxiv_2408_15883.ChainApproximation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Tubing Specializations: Rainbow (Ladders) and Chain (Corollas)

Formalizes the combinatorial tree-tubing derivations of the rainbow approximation (Section 3.1.1)
and the chain approximation (Section 3.1.2) of `arXiv:2408.15883v3` (`resurgent_tubings.tex`)
under standard Lean axioms:

1. **Shared grafting decomposition for compatible labelings**: `approxOuterTubeRootZero`,
   `approxOuterTubeSub`, `approxOuterParts_graftEquiv`, `approxCompatibleLabeling_graftEquiv`,
   `approxOuterCount`, `approxStageCount`, and `approxOuterCount_graftEquiv`.
2. **Section 3.1.1 Rainbow combinatorics (`OrderedTree.IsLadder`)**:
   `isLadder_graftAtSlot_iff`, `rainbowTubingGamma`, `rainbowTubingOuter`,
   `isRainbowSolution_rainbowTubing`, `rainbowTubingGamma_eq_rainbowAnomalousDim`,
   `rainbowTubingOuter_eq_rainbowOuterSeries`, and `card_planeBinaryTubing_isLadder_eq_catalan`.
3. **Section 3.1.2 Chain combinatorics (`OrderedTree.IsCorolla`)**:
   `isCorolla_graftAtSlot_iff`, `approx_card_filter_odd_Icc`, `chainTubingGamma`,
   `chainTubingOuter`, `isChainSolution_chainTubing`, `chainTubingGamma_eq_chainAnomalousDim`,
   `chainTubingOuter_eq_chainOuterSeries`, and `card_planeBinaryTubing_isCorolla_eq_factorial`.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - Section 3.1.1 (lines 574–587): `isLadder_graftAtSlot_iff`, `rainbowTubingGamma`,
    `rainbowTubingOuter`, `isRainbowSolution_rainbowTubing`,
    `rainbowTubingGamma_eq_rainbowAnomalousDim`, `card_planeBinaryTubing_isLadder_eq_catalan`.
  - Section 3.1.2 (lines 588–615): `isCorolla_graftAtSlot_iff`, `chainTubingGamma`,
    `chainTubingOuter`, `isChainSolution_chainTubing`, `chainTubingGamma_eq_chainAnomalousDim`,
    `card_planeBinaryTubing_isCorolla_eq_factorial`.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators Nat

/-! ### 1. Shared Grafting Decomposition for Compatible Labelings -/

section SharedGrafting

/-- Maximal proper upper tube rooted at `0`: the upper part of the full vertex set in `x`. -/
noncomputable def approxOuterTubeRootZero {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) :
    Finset ℕ :=
  x.tree.indexPreOrder.upperPart x.tubing.tubes x.tree.indexPreOrder.vertexFinset

theorem approxOuterTubeRootZero_def {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) :
    approxOuterTubeRootZero x =
      x.tree.indexPreOrder.upperPart x.tubing.tubes x.tree.indexPreOrder.vertexFinset := by rfl

/-- For `n ≥ 2`, `approxOuterTubeRootZero x` belongs to `x.tree.indexPreOrder.upperTubes`. -/
theorem approxOuterTubeRootZero_mem_upperTubes {n : ℕ} (hn : 2 ≤ n)
    (x : OrderedTree.PlaneBinaryTubing n) :
    approxOuterTubeRootZero x ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes := by
  rw [approxOuterTubeRootZero_def, OrderedTree.upperTubes_def]
  refine mem_image_of_mem _ (OrderedTree.mem_nonSingletonTubes_iff.mpr
    ⟨x.tubing.isBinaryTubing.vertexFinset_mem, ?_⟩)
  rw [OrderedTree.card_vertexFinset_of_isDistinctLabels x.tree.isDistinctLabels_indexPreOrder,
    OrderedTree.nodeCount_indexPreOrder, x.nodeCount_tree]
  exact hn

/-- Bundled subtype representative of `approxOuterTubeRootZero x` in `upperTubes` for `n ≥ 2`. -/
noncomputable def approxOuterTubeSub {n : ℕ} (hn : 2 ≤ n)
    (x : OrderedTree.PlaneBinaryTubing n) :
    {U // U ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes} :=
  ⟨approxOuterTubeRootZero x, approxOuterTubeRootZero_mem_upperTubes hn x⟩

@[simp]
theorem approxOuterTubeSub_val {n : ℕ} (hn : 2 ≤ n) (x : OrderedTree.PlaneBinaryTubing n) :
    (approxOuterTubeSub hn x).1 = approxOuterTubeRootZero x := by rfl

/-- The tube root of `approxOuterTubeRootZero x` is `0` for `n ≥ 2`. -/
theorem tubeRoot_approxOuterTubeRootZero {n : ℕ} (hn : 2 ≤ n)
    (x : OrderedTree.PlaneBinaryTubing n) :
    x.tree.indexPreOrder.tubeRoot (approxOuterTubeRootZero x) = 0 := by
  have hns : x.tree.indexPreOrder.vertexFinset ∈ OrderedTree.nonSingletonTubes x.tubing.tubes := by
    refine OrderedTree.mem_nonSingletonTubes_iff.mpr
      ⟨x.tubing.isBinaryTubing.vertexFinset_mem, ?_⟩
    rw [OrderedTree.card_vertexFinset_of_isDistinctLabels x.tree.isDistinctLabels_indexPreOrder,
      OrderedTree.nodeCount_indexPreOrder, x.nodeCount_tree]
    exact hn
  rw [approxOuterTubeRootZero_def,
    OrderedTree.tubeRoot_upperPart x.tree.isDistinctLabels_indexPreOrder
      x.tubing.isBinaryTubing hns,
    OrderedTree.tubeRoot_vertexFinset x.tree.isDistinctLabels_indexPreOrder,
    OrderedTree.label_indexPreOrder]

/-- Under `OrderedTree.planeBinaryTubingGraftEquiv n hn p`, the upper and lower parts of the
outermost tube are precisely the embedded right and left vertex sets. -/
theorem approxOuterParts_graftEquiv {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
    approxOuterTubeRootZero x =
      p.2.2.1.tree.indexPreOrder.vertexFinset.image (OrderedTree.planeBinaryTubingGraftRightMap p) ∧
    x.tree.indexPreOrder.lowerPart x.tubing.tubes x.tree.indexPreOrder.vertexFinset =
      p.2.1.tree.indexPreOrder.vertexFinset.image
        (OrderedTree.planeBinaryTubingGraftLeftMap p) := by
  intro x
  obtain ⟨hdisj, hpart⟩ := OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p
  have hV₁ : p.2.1.tree.indexPreOrder.vertexFinset.image
      (OrderedTree.planeBinaryTubingGraftLeftMap p) ∈ x.tubing.tubes := by
    rw [OrderedTree.planeBinaryTubingGraftEquiv_tubing_tubes n hn p,
      OrderedTree.mem_graftTubing_iff]
    exact Or.inr (Or.inl (OrderedTree.mem_mapTubing_iff.mpr
      ⟨_, p.2.1.tubing.isBinaryTubing.vertexFinset_mem, rfl⟩))
  have hV₂ : p.2.2.1.tree.indexPreOrder.vertexFinset.image
      (OrderedTree.planeBinaryTubingGraftRightMap p) ∈ x.tubing.tubes := by
    rw [OrderedTree.planeBinaryTubingGraftEquiv_tubing_tubes n hn p,
      OrderedTree.mem_graftTubing_iff]
    exact Or.inr (Or.inr (OrderedTree.mem_mapTubing_iff.mpr
      ⟨_, p.2.2.1.tubing.isBinaryTubing.vertexFinset_mem, rfl⟩))
  have h0 : 0 ∈ p.2.2.1.tree.indexPreOrder.vertexFinset := by
    rw [← OrderedTree.label_indexPreOrder p.2.2.1.tree]
    exact p.2.2.1.tree.indexPreOrder.label_mem_vertexFinset
  have hrt : x.tree.indexPreOrder.tubeRoot x.tree.indexPreOrder.vertexFinset ∈
      p.2.2.1.tree.indexPreOrder.vertexFinset.image
        (OrderedTree.planeBinaryTubingGraftRightMap p) := by
    rw [OrderedTree.tubeRoot_vertexFinset x.tree.isDistinctLabels_indexPreOrder,
      OrderedTree.label_indexPreOrder, ← OrderedTree.planeBinaryTubingGraftRightMap_zero p]
    exact mem_image_of_mem _ h0
  exact OrderedTree.upperPart_and_lowerPart_eq_of_bipartition x.tubing.isBinaryTubing
    hV₂ hV₁ hdisj.symm (by rw [hpart, union_comm]) hrt

private theorem approx_tubeRoot_right {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1))
    {C : Finset ℕ} (hC : C ∈ p.2.2.1.tubing.tubes) :
    (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.tubeRoot
        (C.image (OrderedTree.planeBinaryTubingGraftRightMap p)) =
      OrderedTree.planeBinaryTubingGraftRightMap p (p.2.2.1.tree.indexPreOrder.tubeRoot C) := by
  let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
  set v := p.2.2.1.tree.indexPreOrder.tubeRoot C with hv_def
  have hv_mem : v ∈ p.2.2.1.tree.indexPreOrder.vertexFinset :=
    (p.2.2.1.tubing.isBinaryTubing.isTube hC).subset_vertexFinset
      (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
        (p.2.2.1.tubing.isBinaryTubing.isTube hC))
  have hC_rf : C ∈ p.2.2.1.tree.indexPreOrder.rootFiber p.2.2.1.tubing.tubes v :=
    OrderedTree.mem_rootFiber_iff.mpr ⟨hC, rfl⟩
  by_cases hv0 : v = 0
  · have hmem : C.image (OrderedTree.planeBinaryTubingGraftRightMap p) ∈
        x.tree.indexPreOrder.rootFiber x.tubing.tubes 0 := by
      rw [OrderedTree.planeBinaryTubingGraftEquiv_rootFiber_zero n hn p]
      exact mem_insert_of_mem (OrderedTree.mem_mapTubing_iff.mpr ⟨C, hv0 ▸ hC_rf, rfl⟩)
    rw [(OrderedTree.mem_rootFiber_iff.mp hmem).2, hv0,
      OrderedTree.planeBinaryTubingGraftRightMap_zero]
  · have hmem : C.image (OrderedTree.planeBinaryTubingGraftRightMap p) ∈
        x.tree.indexPreOrder.rootFiber x.tubing.tubes
          (OrderedTree.planeBinaryTubingGraftRightMap p v) := by
      rw [OrderedTree.planeBinaryTubingGraftEquiv_rootFiber_right_ne_zero n hn p hv_mem hv0]
      exact OrderedTree.mem_mapTubing_iff.mpr ⟨C, hC_rf, rfl⟩
    exact (OrderedTree.mem_rootFiber_iff.mp hmem).2

private theorem approx_upperTube_spec_left {n : ℕ}
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1))
    {A : Finset ℕ} (hA : A ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes) :
    A ∈ p.2.1.tubing.tubes ∧ A.Nonempty ∧ A ⊆ p.2.1.tree.indexPreOrder.vertexFinset := by
  have hpart := (OrderedTree.upperTubes_and_lowerTubes_partition
    p.2.1.tree.isDistinctLabels_indexPreOrder p.2.1.tubing.isBinaryTubing).1
  have hAτ : A ∈ p.2.1.tubing.tubes := (Finset.ext_iff.mp hpart A).mp (mem_union_left _ hA)
  have hAt := p.2.1.tubing.isBinaryTubing.isTube hAτ
  exact ⟨hAτ, hAt.nonempty, hAt.subset_vertexFinset⟩

private theorem approx_upperTube_spec_right {n : ℕ}
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1))
    {B : Finset ℕ} (hB : B ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes) :
    B ∈ p.2.2.1.tubing.tubes ∧ B.Nonempty ∧ B ⊂ p.2.2.1.tree.indexPreOrder.vertexFinset := by
  have hpart := OrderedTree.upperTubes_and_lowerTubes_partition
    p.2.2.1.tree.isDistinctLabels_indexPreOrder p.2.2.1.tubing.isBinaryTubing
  have hBτ : B ∈ p.2.2.1.tubing.tubes := (Finset.ext_iff.mp hpart.1 B).mp (mem_union_left _ hB)
  have hBt := p.2.2.1.tubing.isBinaryTubing.isTube hBτ
  have hne : B ≠ p.2.2.1.tree.indexPreOrder.vertexFinset := fun hEq ↦ by
    have hlow : p.2.2.1.tree.indexPreOrder.vertexFinset ∈
        p.2.2.1.tree.indexPreOrder.lowerTubes p.2.2.1.tubing.tubes := by
      rw [OrderedTree.lowerTubes_def]; exact mem_insert_self _ _
    exact disjoint_left.mp hpart.2.1 (hEq ▸ hB) hlow
  exact ⟨hBτ, hBt.nonempty, Finset.ssubset_iff_subset_ne.mpr ⟨hBt.subset_vertexFinset, hne⟩⟩

private theorem approx_image_eq_iff {α β : Type*} [DecidableEq β]
    {S A B : Finset α} {f : α → β} (hf : Set.InjOn f (S : Set α)) (hA : A ⊆ S) (hB : B ⊆ S) :
    A.image f = B.image f ↔ A = B := by
  refine ⟨fun h ↦ Subset.antisymm ?_ ?_, fun h ↦ by rw [h]⟩
  · intro a ha
    obtain ⟨b, hb, hEq⟩ := mem_image.mp (h ▸ mem_image_of_mem f ha)
    exact (hf (hB hb) (hA ha) hEq) ▸ hb
  · intro b hb
    obtain ⟨a, ha, hEq⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem f hb)
    exact (hf (hA ha) (hB hb) hEq) ▸ ha

private theorem approx_image_ssubset_iff {α β : Type*} [DecidableEq β]
    {S A B : Finset α} {f : α → β} (hf : Set.InjOn f (S : Set α)) (hA : A ⊆ S) (hB : B ⊆ S) :
    A.image f ⊂ B.image f ↔ A ⊂ B := by
  have hsub : A.image f ⊆ B.image f ↔ A ⊆ B := by
    refine ⟨fun h a ha ↦ ?_, image_subset_image⟩
    obtain ⟨b, hb, hEq⟩ := mem_image.mp (h (mem_image_of_mem f ha))
    exact (hf (hB hb) (hA ha) hEq) ▸ hb
  rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne, hsub, ne_eq, ne_eq,
    approx_image_eq_iff hf hA hB]

private theorem approx_le_outer_of_rootZero_le {m n : ℕ} (a : Fin m → ℕ)
    (x : OrderedTree.PlaneBinaryTubing n)
    (ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes) (j : Fin m)
    (houter : ∀ h₂ : 2 ≤ n, (ℓ.toFun (approxOuterTubeSub h₂ x)).1 ≤ j)
    (B : {U // U ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes})
    (hrt : x.tree.indexPreOrder.tubeRoot B.1 = 0) :
    (ℓ.toFun B).1 ≤ j := by
  have hpart := OrderedTree.upperTubes_and_lowerTubes_partition
    x.tree.isDistinctLabels_indexPreOrder x.tubing.isBinaryTubing
  have h2 : 2 ≤ n := by
    have hpos : 0 < (x.tree.indexPreOrder.upperTubes x.tubing.tubes).card :=
      Finset.card_pos.mpr ⟨B.1, B.2⟩
    have hc := hpart.2.2.1; rw [OrderedTree.nodeCount_indexPreOrder, x.nodeCount_tree] at hc
    omega
  have hBτ : B.1 ∈ x.tubing.tubes := (Finset.ext_iff.mp hpart.1 B.1).mp (mem_union_left _ B.2)
  have hBt := x.tubing.isBinaryTubing.isTube hBτ
  have hBne : B.1 ≠ x.tree.indexPreOrder.vertexFinset := fun hEq ↦ by
    have hlow : x.tree.indexPreOrder.vertexFinset ∈
        x.tree.indexPreOrder.lowerTubes x.tubing.tubes := by
      rw [OrderedTree.lowerTubes_def]; exact mem_insert_self _ _
    exact disjoint_left.mp hpart.2.1 (hEq ▸ B.2) hlow
  have hns : x.tree.indexPreOrder.vertexFinset ∈ OrderedTree.nonSingletonTubes x.tubing.tubes := by
    refine OrderedTree.mem_nonSingletonTubes_iff.mpr
      ⟨x.tubing.isBinaryTubing.vertexFinset_mem, ?_⟩
    rw [OrderedTree.card_vertexFinset_of_isDistinctLabels x.tree.isDistinctLabels_indexPreOrder,
      OrderedTree.nodeCount_indexPreOrder, x.nodeCount_tree]
    exact h2
  have hspec := OrderedTree.upperPart_and_lowerPart_spec
    x.tree.isDistinctLabels_indexPreOrder x.tubing.isBinaryTubing hns
  have hcases := OrderedTree.ssubset_subset_bipartition x.tubing.isBinaryTubing.isLaminar
    hspec.1 hspec.2.1 (x.tubing.isBinaryTubing.isTube hspec.1).nonempty
    (OrderedTree.disjoint_upperPart_lowerPart _ _ _)
    (OrderedTree.upperPart_union_lowerPart _ _ _) hBτ hBt.nonempty
    (Finset.ssubset_iff_subset_ne.mpr ⟨hBt.subset_vertexFinset, hBne⟩)
  have h0B : 0 ∈ B.1 := hrt ▸ OrderedTree.tubeRoot_mem x.tree.isDistinctLabels_indexPreOrder hBt
  have h0up : 0 ∈ approxOuterTubeRootZero x := by
    rw [← tubeRoot_approxOuterTubeRootZero h2 x]
    exact OrderedTree.tubeRoot_mem x.tree.isDistinctLabels_indexPreOrder
      (x.tubing.isBinaryTubing.isTube hspec.1)
  have hBsub : B.1 ⊆ approxOuterTubeRootZero x := hcases.resolve_right fun hlo ↦
    disjoint_left.mp (OrderedTree.disjoint_upperPart_lowerPart _ _ _) h0up (hlo h0B)
  rcases eq_or_ssubset_of_subset hBsub with hEq | hss
  · have hBeq : B = approxOuterTubeSub h2 x := Subtype.ext hEq
    rw [hBeq]; exact houter h2
  · exact ((isCompatibleLabeling_def a _ _ _).mp ℓ.compatible B (approxOuterTubeSub h2 x)
      (hrt.trans (tubeRoot_approxOuterTubeRootZero h2 x).symm) hss).trans (houter h2)

private noncomputable def approxUpperTubeSplitEquiv {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    (Unit ⊕ {A // A ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes} ⊕
        {B // B ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes}) ≃
      {C // C ∈ (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.upperTubes
        (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes} :=
  let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
  let ι₁ := OrderedTree.planeBinaryTubingGraftLeftMap p
  let ι₂ := OrderedTree.planeBinaryTubingGraftRightMap p
  have hinj₁ := OrderedTree.planeBinaryTubingGraft_injOn_left p
  have hinj₂ := OrderedTree.planeBinaryTubingGraft_injOn_right p
  have hpart := OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p
  have hup := OrderedTree.planeBinaryTubingGraftEquiv_upperTubes n hn p
  have houter : approxOuterTubeRootZero x = p.2.2.1.tree.indexPreOrder.vertexFinset.image ι₂ :=
    (approxOuterParts_graftEquiv hn p).1
  have hmem₁ : ∀ A : {A // A ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes},
      A.1.image ι₁ ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes := fun A ↦ by
    dsimp only [x, ι₁]; rw [hup]
    exact mem_insert_of_mem (mem_union_left _ (OrderedTree.mem_mapTubing_iff.mpr ⟨A.1, A.2, rfl⟩))
  have hmem₂ : ∀ B : {B // B ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes},
      B.1.image ι₂ ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes := fun B ↦ by
    dsimp only [x, ι₂]; rw [hup]
    exact mem_insert_of_mem (mem_union_right _ (OrderedTree.mem_mapTubing_iff.mpr ⟨B.1, B.2, rfl⟩))
  have hV₂_ne_left : ∀ {A : Finset ℕ},
      A ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes →
      A.image ι₁ ≠ approxOuterTubeRootZero x := fun hA hEq ↦ by
    obtain ⟨_, ⟨v, hv⟩, hAsub⟩ := approx_upperTube_spec_left p hA
    exact disjoint_left.mp hpart.1 (mem_image_of_mem ι₁ (hAsub hv))
      (houter ▸ hEq ▸ mem_image_of_mem ι₁ hv)
  have hV₂_ne_right : ∀ {B : Finset ℕ},
      B ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes →
      B.image ι₂ ≠ approxOuterTubeRootZero x := fun hB hEq ↦ by
    obtain ⟨_, _, hBss⟩ := approx_upperTube_spec_right p hB
    exact ((approx_image_ssubset_iff hinj₂ hBss.subset Subset.rfl).mpr hBss).ne (houter ▸ hEq)
  have hleft_ne_right : ∀ {A B : Finset ℕ},
      A ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes →
      B ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes →
      A.image ι₁ ≠ B.image ι₂ := fun hA hB hEq ↦ by
    obtain ⟨_, ⟨v, hv⟩, hAsub⟩ := approx_upperTube_spec_left p hA
    obtain ⟨_, _, hBss⟩ := approx_upperTube_spec_right p hB
    exact disjoint_left.mp hpart.1 (mem_image_of_mem ι₁ (hAsub hv))
      (image_subset_image hBss.subset (hEq ▸ mem_image_of_mem ι₁ hv))
  let toU := Sum.elim (fun _ : Unit ↦ approxOuterTubeSub hn x)
    (Sum.elim (fun A ↦ ⟨A.1.image ι₁, hmem₁ A⟩) (fun B ↦ ⟨B.1.image ι₂, hmem₂ B⟩))
  Equiv.ofBijective toU ⟨by
    rintro (⟨⟩ | A₁ | B₁) (⟨⟩ | A₂ | B₂) hEq
    · rfl
    · exact absurd (congrArg Subtype.val hEq).symm (hV₂_ne_left A₂.2)
    · exact absurd (congrArg Subtype.val hEq).symm (hV₂_ne_right B₂.2)
    · exact absurd (congrArg Subtype.val hEq) (hV₂_ne_left A₁.2)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext ((approx_image_eq_iff hinj₁
        (approx_upperTube_spec_left p A₁.2).2.2 (approx_upperTube_spec_left p A₂.2).2.2).mp
        (congrArg Subtype.val hEq)))
    · exact absurd (congrArg Subtype.val hEq) (hleft_ne_right A₁.2 B₂.2)
    · exact absurd (congrArg Subtype.val hEq) (hV₂_ne_right B₁.2)
    · exact absurd (congrArg Subtype.val hEq).symm (hleft_ne_right A₂.2 B₁.2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext ((approx_image_eq_iff hinj₂
        (approx_upperTube_spec_right p B₁.2).2.2.subset
        (approx_upperTube_spec_right p B₂.2).2.2.subset).mp (congrArg Subtype.val hEq))),
    fun ⟨C, hC⟩ ↦ by
      have hC' : C ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes := hC
      dsimp only [x] at hC'; rw [hup, mem_insert, mem_union] at hC'
      rcases hC' with rfl | hC₁ | hC₂
      · exact ⟨Sum.inl (), Subtype.ext houter⟩
      · obtain ⟨A, hA, rfl⟩ := OrderedTree.mem_mapTubing_iff.mp hC₁
        exact ⟨Sum.inr (Sum.inl ⟨A, hA⟩), rfl⟩
      · obtain ⟨B, hB, rfl⟩ := OrderedTree.mem_mapTubing_iff.mp hC₂
        exact ⟨Sum.inr (Sum.inr ⟨B, hB⟩), rfl⟩⟩

/-- Canonical equivalence decomposing compatible labelings of a grafted plane binary tubing
`x = planeBinaryTubingGraftEquiv n hn p` into the outer label `(j, c)` on `approxOuterTubeSub hn x`,
an unrestricted compatible labeling on `p.2.1`, and a compatible labeling on `p.2.2.1` whose
outermost label (when `2 ≤ p.1.1`) is at most `j`. -/
noncomputable def approxCompatibleLabeling_graftEquiv {m n : ℕ} (a : Fin m → ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    CompatibleLabeling a (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder
        (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes ≃
      (j : Fin m) × Fin (a j) ×
        CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
        {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
          ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 ≤ j} :=
  let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
  let ι₁ := OrderedTree.planeBinaryTubingGraftLeftMap p
  let ι₂ := OrderedTree.planeBinaryTubingGraftRightMap p
  let eU := approxUpperTubeSplitEquiv hn p
  have hinj₁ := OrderedTree.planeBinaryTubingGraft_injOn_left p
  have hinj₂ := OrderedTree.planeBinaryTubingGraft_injOn_right p
  have hpart := OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p
  have houter := (approxOuterParts_graftEquiv hn p).1
  have heU0 : eU (Sum.inl ()) = approxOuterTubeSub hn x := rfl
  have heU1 : ∀ A, (eU (Sum.inr (Sum.inl A))).1 = A.1.image ι₁ := fun _ ↦ rfl
  have heU2 : ∀ B, (eU (Sum.inr (Sum.inr B))).1 = B.1.image ι₂ := fun _ ↦ rfl
  have hrt₁ : ∀ A : {A // A ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes},
      x.tree.indexPreOrder.tubeRoot (eU (Sum.inr (Sum.inl A))).1 =
        ι₁ (p.2.1.tree.indexPreOrder.tubeRoot A.1) := fun A ↦
    OrderedTree.planeBinaryTubingGraftEquiv_tubeRoot_left n hn p
      (p.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_left p A.2).1)
  have hrt₂ : ∀ B : {B // B ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes},
      x.tree.indexPreOrder.tubeRoot (eU (Sum.inr (Sum.inr B))).1 =
        ι₂ (p.2.2.1.tree.indexPreOrder.tubeRoot B.1) := fun B ↦
    approx_tubeRoot_right hn p (approx_upperTube_spec_right p B.2).1
  have hrt0 : x.tree.indexPreOrder.tubeRoot (eU (Sum.inl ())).1 = ι₂ 0 := by
    change x.tree.indexPreOrder.tubeRoot (approxOuterTubeRootZero x) =
      OrderedTree.planeBinaryTubingGraftRightMap p 0
    rw [tubeRoot_approxOuterTubeRootZero hn x, OrderedTree.planeBinaryTubingGraftRightMap_zero]
  have h0V₂ : 0 ∈ p.2.2.1.tree.indexPreOrder.vertexFinset := by
    rw [← OrderedTree.label_indexPreOrder p.2.2.1.tree]
    exact p.2.2.1.tree.indexPreOrder.label_mem_vertexFinset
  have hdisj_rt : ∀ (A : {A // A ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes})
      (v : ℕ), v ∈ p.2.2.1.tree.indexPreOrder.vertexFinset →
      x.tree.indexPreOrder.tubeRoot (eU (Sum.inr (Sum.inl A))).1 ≠ ι₂ v := fun A v hv hEq ↦ by
    rw [hrt₁ A] at hEq
    have hrtA : p.2.1.tree.indexPreOrder.tubeRoot A.1 ∈ p.2.1.tree.indexPreOrder.vertexFinset :=
      (approx_upperTube_spec_left p A.2).2.2
        (OrderedTree.tubeRoot_mem p.2.1.tree.isDistinctLabels_indexPreOrder
          (p.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_left p A.2).1))
    exact disjoint_left.mp hpart.1 (mem_image_of_mem ι₁ hrtA) (hEq ▸ mem_image_of_mem ι₂ hv)
  { toFun := fun ℓ ↦
      let out := ℓ.toFun (approxOuterTubeSub hn x)
      let ℓ₁ : CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes :=
        ⟨fun A ↦ ℓ.toFun (eU (Sum.inr (Sum.inl A))), (isCompatibleLabeling_def _ _ _ _).mpr
          fun A₁ A₂ hrt hss ↦
            (isCompatibleLabeling_def _ _ _ _).mp ℓ.compatible _ _
              (by rw [hrt₁ A₁, hrt₁ A₂, hrt])
              (by rw [heU1, heU1]; exact (approx_image_ssubset_iff hinj₁
                (approx_upperTube_spec_left p A₁.2).2.2
                (approx_upperTube_spec_left p A₂.2).2.2).mpr hss)⟩
      let ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes :=
        ⟨fun B ↦ ℓ.toFun (eU (Sum.inr (Sum.inr B))), (isCompatibleLabeling_def _ _ _ _).mpr
          fun B₁ B₂ hrt hss ↦
            (isCompatibleLabeling_def _ _ _ _).mp ℓ.compatible _ _
              (by rw [hrt₂ B₁, hrt₂ B₂, hrt])
              (by rw [heU2, heU2]; exact (approx_image_ssubset_iff hinj₂
                (approx_upperTube_spec_right p B₁.2).2.2.subset
                (approx_upperTube_spec_right p B₂.2).2.2.subset).mpr hss)⟩
      ⟨out.1, out.2, ℓ₁, ⟨ℓ₂, fun h₂ ↦ by
        let hB := approxOuterTubeSub h₂ p.2.2.1
        have hss : (eU (Sum.inr (Sum.inr hB))).1 ⊂ (approxOuterTubeSub hn x).1 := by
          rw [heU2, approxOuterTubeSub_val hn x, houter]
          exact (approx_image_ssubset_iff hinj₂
            (approx_upperTube_spec_right p hB.2).2.2.subset Subset.rfl).mpr
            (approx_upperTube_spec_right p hB.2).2.2
        exact (isCompatibleLabeling_def _ _ _ _).mp ℓ.compatible _ _
          (by
            rw [← heU0, hrt₂ hB, approxOuterTubeSub_val,
              tubeRoot_approxOuterTubeRootZero h₂ p.2.2.1, hrt0]) hss⟩⟩
    invFun := fun ⟨j, c, ℓ₁, ⟨ℓ₂, hle⟩⟩ ↦
      ⟨fun C ↦ Sum.elim (fun _ ↦ ⟨j, c⟩) (Sum.elim ℓ₁.toFun ℓ₂.toFun) (eU.symm C),
        (isCompatibleLabeling_def _ _ _ _).mpr fun C₁ C₂ hrt hss ↦ by
          obtain ⟨q₁, rfl⟩ := eU.surjective C₁
          obtain ⟨q₂, rfl⟩ := eU.surjective C₂
          rw [eU.symm_apply_apply, eU.symm_apply_apply]
          rcases q₁ with ⟨⟩ | A₁ | B₁ <;> rcases q₂ with ⟨⟩ | A₂ | B₂
          · exact le_rfl
          · exact absurd (hrt0 ▸ hrt).symm (hdisj_rt A₂ 0 h0V₂)
          · exfalso
            have hsub : (eU (Sum.inr (Sum.inr B₂))).1 ⊆ (eU (Sum.inl ())).1 := by
              rw [heU2, heU0, approxOuterTubeSub_val, houter]
              exact image_subset_image (approx_upperTube_spec_right p B₂.2).2.2.subset
            exact not_ssubset_of_subset hsub hss
          · exact absurd (hrt0 ▸ hrt) (hdisj_rt A₁ 0 h0V₂)
          · have h1 := (approx_upperTube_spec_left p A₁.2).2.2
            have h2 := (approx_upperTube_spec_left p A₂.2).2.2
            have hr1 := h1 (OrderedTree.tubeRoot_mem p.2.1.tree.isDistinctLabels_indexPreOrder
              (p.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_left p A₁.2).1))
            have hr2 := h2 (OrderedTree.tubeRoot_mem p.2.1.tree.isDistinctLabels_indexPreOrder
              (p.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_left p A₂.2).1))
            rw [hrt₁ A₁, hrt₁ A₂] at hrt
            rw [heU1, heU1] at hss
            exact (isCompatibleLabeling_def _ _ _ _).mp ℓ₁.compatible A₁ A₂ (hinj₁ hr1 hr2 hrt)
              ((approx_image_ssubset_iff hinj₁ h1 h2).mp hss)
          · have hr2 := (approx_upperTube_spec_right p B₂.2).2.2.subset
              (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
                (p.2.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_right p B₂.2).1))
            exact absurd (hrt₂ B₂ ▸ hrt) (hdisj_rt A₁ _ hr2)
          · have hr1 := (approx_upperTube_spec_right p B₁.2).2.2.subset
              (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
                (p.2.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_right p B₁.2).1))
            rw [hrt₂ B₁, hrt0] at hrt
            exact approx_le_outer_of_rootZero_le a p.2.2.1 ℓ₂ j hle B₁ (hinj₂ hr1 h0V₂ hrt)
          · have hr1 := (approx_upperTube_spec_right p B₁.2).2.2.subset
              (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
                (p.2.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_right p B₁.2).1))
            exact absurd (hrt₂ B₁ ▸ hrt).symm (hdisj_rt A₂ _ hr1)
          · have h1 := (approx_upperTube_spec_right p B₁.2).2.2.subset
            have h2 := (approx_upperTube_spec_right p B₂.2).2.2.subset
            have hr1 := h1 (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
              (p.2.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_right p B₁.2).1))
            have hr2 := h2 (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
              (p.2.2.1.tubing.isBinaryTubing.isTube (approx_upperTube_spec_right p B₂.2).1))
            rw [hrt₂ B₁, hrt₂ B₂] at hrt
            rw [heU2, heU2] at hss
            exact (isCompatibleLabeling_def _ _ _ _).mp ℓ₂.compatible B₁ B₂ (hinj₂ hr1 hr2 hrt)
              ((approx_image_ssubset_iff hinj₂ h1 h2).mp hss)⟩
    left_inv := fun ℓ ↦ by
      apply CompatibleLabeling.ext; funext C
      obtain ⟨q, rfl⟩ := eU.surjective C
      dsimp only; rw [eU.symm_apply_apply]
      rcases q with ⟨⟩ | A | B <;> rfl
    right_inv := fun ⟨j, c, ℓ₁, ⟨ℓ₂, hle⟩⟩ ↦ by
      have h0 : eU.symm (approxOuterTubeSub hn x) = Sum.inl () := eU.symm_apply_eq.mpr rfl
      have haux :
          ∀ {u : Σ k : Fin m, Fin (a k)} {j₀ : Fin m} {c₀ : Fin (a j₀)} (_ : u = ⟨j₀, c₀⟩)
            {x₁ y₁ : CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes} (_ : x₁ = y₁)
            {x₂ y₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes}
            (_ : x₂ = y₂)
            {hx : ∀ h₂ : 2 ≤ p.1.1, (x₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 ≤ u.1}
            {hy : ∀ h₂ : 2 ≤ p.1.1, (y₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 ≤ j₀},
            (⟨u.1, u.2, x₁, ⟨x₂, hx⟩⟩ : (k : Fin m) × Fin (a k) ×
              CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
              {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
                ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 ≤ k}) =
              ⟨j₀, c₀, y₁, ⟨y₂, hy⟩⟩ := by
        rintro _ _ _ rfl _ _ rfl _ _ rfl _ _; rfl
      refine haux ?_ ?_ ?_
      · dsimp only; rw [h0]; rfl
      · apply CompatibleLabeling.ext; funext A; simp [eU.symm_apply_apply]
      · apply CompatibleLabeling.ext; funext B; simp [eU.symm_apply_apply] }

/-- `approxCompatibleLabeling_graftEquiv` preserves the outer-label index `.1`. -/
@[simp]
theorem approxCompatibleLabeling_graftEquiv_fst {m n : ℕ} (a : Fin m → ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1))
    (ℓ : CompatibleLabeling a (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder
      (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes) :
    (approxCompatibleLabeling_graftEquiv a hn p ℓ).1 = (ℓ.toFun (approxOuterTubeSub hn _)).1 := by
  rfl

/-- Number of compatible labelings of `x : PlaneBinaryTubing n` whose outermost upper tube
receives a letter from alphabet `j` (`0` for `n < 2`). -/
noncomputable def approxOuterCount {m n : ℕ} (a : Fin m → ℕ) (j : Fin m)
    (x : OrderedTree.PlaneBinaryTubing n) : ℕ :=
  if hn : 2 ≤ n then
    Fintype.card {ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes //
      (ℓ.toFun (approxOuterTubeSub hn x)).1 = j}
  else 0

theorem approxOuterCount_def {m n : ℕ} (a : Fin m → ℕ) (j : Fin m)
    (x : OrderedTree.PlaneBinaryTubing n) :
    approxOuterCount a j x =
      if hn : 2 ≤ n then
        Fintype.card {ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes //
          (ℓ.toFun (approxOuterTubeSub hn x)).1 = j}
      else 0 := by rfl

/-- Number of compatible labelings of `x : PlaneBinaryTubing n` whose outermost upper tube (when
`2 ≤ n`) receives a letter from an alphabet `≤ j`. -/
noncomputable def approxStageCount {m n : ℕ} (a : Fin m → ℕ) (j : Fin m)
    (x : OrderedTree.PlaneBinaryTubing n) : ℕ :=
  if 2 ≤ n then ∑ i : Fin m with i ≤ j, approxOuterCount a i x
  else compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes

theorem approxStageCount_def {m n : ℕ} (a : Fin m → ℕ) (j : Fin m)
    (x : OrderedTree.PlaneBinaryTubing n) :
    approxStageCount a j x =
      if 2 ≤ n then ∑ i : Fin m with i ≤ j, approxOuterCount a i x
      else compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes := by rfl

/-- On the unique `1`-vertex plane binary tubing, there is exactly `1` compatible labeling. -/
theorem approx_compatibleLabelingCount_one {m : ℕ} (a : Fin m → ℕ)
    (x : OrderedTree.PlaneBinaryTubing 1) :
    compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes = 1 := by
  have hup_card := (OrderedTree.upperTubes_and_lowerTubes_partition
    x.tree.isDistinctLabels_indexPreOrder x.tubing.isBinaryTubing).2.2.1
  rw [OrderedTree.nodeCount_indexPreOrder, x.nodeCount_tree] at hup_card
  have hup_empty : x.tree.indexPreOrder.upperTubes x.tubing.tubes = ∅ :=
    Finset.card_eq_zero.mp hup_card
  have hno : ∀ U : {U // U ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes}, False := fun U ↦
    notMem_empty U.1 (hup_empty ▸ U.2)
  have huniq : Unique (CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes) :=
    { default := ⟨fun U ↦ (hno U).elim, (isCompatibleLabeling_def _ _ _ _).mpr
        fun U ↦ (hno U).elim⟩
      uniq := fun ℓ ↦ by apply CompatibleLabeling.ext; funext U; exact (hno U).elim }
  rw [compatibleLabelingCount_def]; exact Fintype.card_unique

/-- Summing `approxOuterCount a j x` over all `j : Fin m` recovers `compatibleLabelingCount` for
`n ≥ 2`. -/
theorem approx_sum_outerCount {m n : ℕ} (a : Fin m → ℕ) (hn : 2 ≤ n)
    (x : OrderedTree.PlaneBinaryTubing n) :
    ∑ j : Fin m, approxOuterCount a j x =
      compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes := by
  classical
  let e : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes ≃
      (j : Fin m) × {ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes //
        (ℓ.toFun (approxOuterTubeSub hn x)).1 = j} :=
    { toFun := fun ℓ ↦ ⟨(ℓ.toFun (approxOuterTubeSub hn x)).1, ⟨ℓ, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨j, ⟨ℓ, hj⟩⟩ ↦ Sigma.ext hj (by subst hj; rfl) }
  rw [compatibleLabelingCount_def, Fintype.card_congr e, Fintype.card_sigma]
  exact sum_congr rfl fun j _ ↦ by simp [approxOuterCount_def, hn]

/-- Multiplicative grafting formula for `approxOuterCount`. -/
theorem approxOuterCount_graftEquiv {m n : ℕ} (a : Fin m → ℕ) (j : Fin m) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    approxOuterCount a j (OrderedTree.planeBinaryTubingGraftEquiv n hn p) =
      a j * compatibleLabelingCount a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes *
        approxStageCount a j p.2.2.1 := by
  classical
  let e := approxCompatibleLabeling_graftEquiv a hn p
  let Q := fun k : Fin m ↦ Fin (a k) ×
    CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
    {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
      ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 ≤ k}
  let efib : {ℓ : CompatibleLabeling a
        (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder
        (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes //
      (ℓ.toFun (approxOuterTubeSub hn _)).1 = j} ≃ Q j :=
    { toFun := fun ⟨ℓ, hℓ⟩ ↦
        have h1 : (e ℓ).1 = j := (approxCompatibleLabeling_graftEquiv_fst a hn p ℓ).trans hℓ
        cast (congrArg Q h1) (e ℓ).2
      invFun := fun q ↦ ⟨e.symm ⟨j, q⟩, by
        rw [← approxCompatibleLabeling_graftEquiv_fst a hn p, e.apply_symm_apply]⟩
      left_inv := fun ⟨ℓ, hℓ⟩ ↦ Subtype.ext (by
        have h1 : (e ℓ).1 = j := (approxCompatibleLabeling_graftEquiv_fst a hn p ℓ).trans hℓ
        have hpair : (⟨j, cast (congrArg Q h1) (e ℓ).2⟩ : (k : Fin m) × Q k) = e ℓ :=
          Sigma.ext h1.symm (cast_heq _ _)
        exact (congrArg e.symm hpair).trans (e.symm_apply_apply ℓ))
      right_inv := fun q ↦ by
        have hEq : e (e.symm ⟨j, q⟩) = ⟨j, q⟩ := e.apply_symm_apply ⟨j, q⟩
        exact eq_of_heq ((cast_heq _ _).trans (by rw [hEq])) }
  rw [approxOuterCount_def]
  simp only [hn, ↓reduceDIte]
  rw [Fintype.card_congr efib, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    ← compatibleLabelingCount_def, mul_assoc]
  congr 1
  rw [approxStageCount_def]
  split_ifs with h₂
  · let e₂ : {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
        ∀ h : 2 ≤ p.1.1, (ℓ₂.toFun (approxOuterTubeSub h p.2.2.1)).1 ≤ j} ≃
        (i : {i : Fin m // i ≤ j}) ×
          {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
            (ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 = i.1} :=
      { toFun := fun ⟨ℓ₂, hℓ₂⟩ ↦ ⟨⟨(ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1, hℓ₂ h₂⟩, ⟨ℓ₂, rfl⟩⟩
        invFun := fun ⟨⟨i, hij⟩, ⟨ℓ₂, hi⟩⟩ ↦ ⟨ℓ₂, fun _ ↦ hi.symm ▸ hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨i, hij⟩, ⟨ℓ₂, hi⟩⟩ ↦ by
          refine Sigma.ext (Subtype.ext hi) ?_
          have haux : ∀ (k : Fin m) (hk : k ≤ j)
              (h : (ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 = k),
              HEq (⟨ℓ₂, rfl⟩ : {ℓ // (ℓ.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 =
                (ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1})
                (⟨ℓ₂, h⟩ : {ℓ // (ℓ.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 = k}) := by
            rintro _ _ rfl; rfl
          exact haux i hij hi }
    rw [Fintype.card_congr e₂, Fintype.card_sigma,
      show ∑ i : {i : Fin m // i ≤ j}, Fintype.card
          {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
            (ℓ₂.toFun (approxOuterTubeSub h₂ p.2.2.1)).1 = i.1} =
        ∑ i : Fin m with i ≤ j, approxOuterCount a i p.2.2.1 from by
        have hcoe := (Finset.sum_coe_sort (univ.filter fun i : Fin m ↦ i ≤ j)
          (fun i ↦ approxOuterCount a i p.2.2.1)).symm
        rw [hcoe]
        refine Fintype.sum_equiv
          { toFun := fun i ↦ ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩⟩
            invFun := fun i ↦ ⟨i.1, (mem_filter.mp i.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun i ↦ ?_
        simp [approxOuterCount_def, h₂]]
  · let e₂ : {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
        ∀ h : 2 ≤ p.1.1, (ℓ₂.toFun (approxOuterTubeSub h p.2.2.1)).1 ≤ j} ≃
        CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes :=
      { toFun := Subtype.val, invFun := fun ℓ₂ ↦ ⟨ℓ₂, fun h ↦ absurd h h₂⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e₂, ← compatibleLabelingCount_def]

/-- Cardinality of odd integers in `Finset.Icc 1 (2 * i - 1)` is `i` for all `i ≥ 1`. -/
theorem approx_card_filter_odd_Icc {i : ℕ} (hi : 1 ≤ i) :
    ((Finset.Icc 1 (2 * i - 1)).filter Odd).card = i := by
  classical
  have heq : (Finset.Icc 1 (2 * i - 1)).filter Odd =
      (Finset.range i).image (fun k ↦ 2 * k + 1) := by
    ext x; simp only [mem_filter, mem_Icc, mem_image, mem_range]
    exact ⟨fun ⟨⟨hx1, hx2⟩, ⟨k, hk⟩⟩ ↦ ⟨k, by omega, hk.symm⟩,
      fun ⟨k, hk, hx⟩ ↦ ⟨⟨by omega, by omega⟩, ⟨k, hx.symm⟩⟩⟩
  rw [heq, card_image_of_injective _ (fun a b h ↦ by omega), card_range]

/-- Shared decomposition identity for any tubing predicate `P` holding on the unique `1`-vertex
tubing: if `γ` and `L` have the `P`-filtered compatible-labeling and outer-count coefficients,
then `constantCoeff γ = 0`, `constantCoeff (L j) = 0`, `γ = X + ∑_k L_k`, and
`[x^k](X + ∑_{i ≤ j} L_i)` equals the `P`-filtered sum of `approxStageCount`. -/
theorem approx_filtered_gamma_and_stage {m : ℕ} (a : Fin m → ℕ)
    (P : ∀ {n : ℕ}, OrderedTree.PlaneBinaryTubing n → Prop)
    [∀ n, DecidablePred (P (n := n))]
    (hP1 : P (default : OrderedTree.PlaneBinaryTubing 1))
    (γ : PowerSeries ℚ) (L : Fin m → PowerSeries ℚ)
    (hγ : ∀ n, coeff n γ = (∑ x : OrderedTree.PlaneBinaryTubing n with P x,
      compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ))
    (hL : ∀ j n, coeff n (L j) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with P x, approxOuterCount a j x : ℚ)) :
    constantCoeff γ = 0 ∧ (∀ j, constantCoeff (L j) = 0) ∧
    γ = X + ∑ k : Fin m, L k ∧
    ∀ (j : Fin m) {k : ℕ}, 1 ≤ k →
      coeff k (X + ∑ i : Fin m with i ≤ j, L i) =
        (∑ x : OrderedTree.PlaneBinaryTubing k with P x, approxStageCount a j x : ℚ) := by
  have hcγ : constantCoeff γ = 0 := by rw [← coeff_zero_eq_constantCoeff, hγ 0]; simp
  have hcL : ∀ j, constantCoeff (L j) = 0 := fun j ↦ by
    rw [← coeff_zero_eq_constantCoeff, hL j 0]; simp
  have hL1 : ∀ k : Fin m, coeff 1 (L k) = 0 := fun k ↦ by
    rw [hL k 1]; simp [approxOuterCount_def]
  have hfil1 : (univ.filter fun x : OrderedTree.PlaneBinaryTubing 1 ↦ P x) = {default} := by
    ext x; simp [Unique.eq_default x, hP1]
  have hγ_eq : γ = X + ∑ k : Fin m, L k := by
    ext n
    rcases n with _ | _ | n
    · simp [coeff_zero_eq_constantCoeff, hcγ, hcL]
    · rw [hγ 1, map_add, coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_sum,
        sum_eq_zero fun k _ ↦ hL1 k, add_zero, hfil1, sum_singleton,
        approx_compatibleLabelingCount_one, Nat.cast_one]
    · rw [hγ (n + 2), map_add, coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega, zero_add, map_sum]
      simp_rw [hL _ (n + 2), ← Nat.cast_sum]
      rw [sum_comm]
      exact congrArg Nat.cast (sum_congr rfl fun x _ ↦
        (approx_sum_outerCount a (by omega) x).symm)
  refine ⟨hcγ, hcL, hγ_eq, fun j {k} hk ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hk with rfl | h2
  · rw [map_add, coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_sum,
      sum_eq_zero fun i _ ↦ hL1 i, add_zero, hfil1, sum_singleton, approxStageCount_def,
      ite_eq_right_iff.mpr (by omega), approx_compatibleLabelingCount_one, Nat.cast_one]
  · rw [map_add, coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega, zero_add, map_sum]
    simp_rw [hL _ k, ← Nat.cast_sum]
    rw [sum_comm]
    exact congrArg Nat.cast (sum_congr rfl fun x _ ↦ by
      rw [approxStageCount_def, ite_eq_left_iff.mpr (by omega)])

/-- At $m = 1, a_1 = 1$, every binary tubing has exactly `1` compatible labeling. -/
theorem approx_compatibleLabelingCount_unit {t : OrderedTree ℕ} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) :
    compatibleLabelingCount (![1] : Fin 1 → ℕ) t τ = 1 := by
  rw [compatibleLabelingCount_eq_prod _ ht hτ]
  refine prod_eq_one fun v _ ↦ ?_
  rw [admissibleWordCount_eq_sum_monotone]
  have huniq : Unique {j : Fin (t.rootMultiplicity τ v - 1) → Fin 1 // Monotone j} :=
    { default := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
      uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun k ↦ Fin.eq_zero (f k)) }
  rw [Fintype.sum_unique]
  exact prod_eq_one fun k _ ↦ by simp [Fin.eq_zero]

end SharedGrafting

/-! ### 2. Section 3.1.1 Rainbow Combinatorics (`OrderedTree.IsLadder`) -/

section RainbowTubings

private theorem length_graftInChildren_ge {α : Type*} (cs : List (OrderedTree α)) (pos : ℕ)
    (t₁ : OrderedTree α) : cs.length ≤ (OrderedTree.graftInChildren cs pos t₁).length := by
  induction cs generalizing pos with
  | nil => simp [OrderedTree.graftInChildren_nil]
  | cons c cs ih =>
    rw [OrderedTree.graftInChildren_cons]; split_ifs
    · simp
    · simp
    · simp only [List.length_cons]; have := ih (pos - (c.slotCount + 1)); omega

/-- Grafting characterization of ladders (Section 3.1.1): inserting `t₁` into `t₂` at slot `pos`
(`1 ≤ pos ≤ t₂.slotCount`) yields a ladder iff both `t₁` and `t₂` are ladders and `pos` is the
unique bottom-of-ladder slot `t₂.nodeCount`. -/
theorem isLadder_graftAtSlot_iff {α : Type*} {t₁ t₂ : OrderedTree α} {pos : ℕ}
    (hp₁ : 1 ≤ pos) (hp₂ : pos ≤ t₂.slotCount) :
    (t₂.graftAtSlot pos t₁).IsLadder ↔ t₁.IsLadder ∧ t₂.IsLadder ∧ pos = t₂.nodeCount := by
  induction t₂ generalizing pos with
  | node r cs ih =>
    rcases cs with _ | ⟨c, _ | ⟨d, ds⟩⟩
    · have hslot : (OrderedTree.node r []).slotCount = 1 := by
        rw [OrderedTree.slotCount_def, OrderedTree.nodeCount_leaf]
      have hpos : pos = 1 := by omega
      subst hpos
      rw [OrderedTree.graftAtSlot_node, OrderedTree.graftInChildren_nil,
        OrderedTree.isLadder_node_iff, OrderedTree.isLadder_node_iff, OrderedTree.nodeCount_leaf]
      simp
    · have hnc : (OrderedTree.node r [c]).nodeCount = 1 + c.nodeCount := by
        simp [OrderedTree.nodeCount_node]
      have hsc_c : c.slotCount = 2 * c.nodeCount - 1 := OrderedTree.slotCount_def c
      have hnc_c : 1 ≤ c.nodeCount := c.nodeCount_pos
      have hsc : (OrderedTree.node r [c]).slotCount = 2 * (1 + c.nodeCount) - 1 := by
        rw [OrderedTree.slotCount_def, hnc]
      rw [OrderedTree.graftAtSlot_node, OrderedTree.graftInChildren_cons]
      split_ifs with h1 h2
      · rw [OrderedTree.isLadder_node_iff]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          show ¬ (2 ≤ 1) by omega, false_and, false_iff]
        rintro ⟨_, _, hpos⟩; omega
      · rw [OrderedTree.isLadder_node_iff, OrderedTree.isLadder_node_iff]
        simp only [List.length_singleton, le_refl, true_and, List.mem_singleton, forall_eq]
        rw [ih c List.mem_cons_self (by omega) (by omega), hnc,
          show pos - 1 = c.nodeCount ↔ pos = 1 + c.nodeCount by omega]
      · rw [OrderedTree.graftInChildren_nil, OrderedTree.isLadder_node_iff]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          show ¬ (2 ≤ 1) by omega, false_and, false_iff]
        rintro ⟨_, _, hpos⟩; omega
    · rw [OrderedTree.graftAtSlot_node, OrderedTree.isLadder_node_iff,
        OrderedTree.isLadder_node_iff]
      have hlen := length_graftInChildren_ge (c :: d :: ds) pos t₁
      simp only [List.length_cons] at hlen ⊢
      exact ⟨fun ⟨h, _⟩ ↦ by omega, fun ⟨_, ⟨h, _⟩, _⟩ ↦ by omega⟩

/-- Section 3.1.1 combinatorial rainbow anomalous dimension summing compatible labelings over all
binary tubings of ladder trees. -/
noncomputable def rainbowTubingGamma {m : ℕ} (a : Fin m → ℕ) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsLadder,
      compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ)

/-- Section 3.1.1 combinatorial rainbow outer-label series $L_j^{\mathrm{rainbow}}(x)$. -/
noncomputable def rainbowTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsLadder, approxOuterCount a j x : ℚ)

theorem rainbowTubingGamma_def {m : ℕ} (a : Fin m → ℕ) :
    rainbowTubingGamma a = mk fun n ↦
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsLadder,
        compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := by rfl

theorem rainbowTubingOuter_def {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    rainbowTubingOuter a j = mk fun n ↦
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsLadder,
        approxOuterCount a j x : ℚ) := by rfl

@[simp]
theorem coeff_rainbowTubingGamma {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff n (rainbowTubingGamma a) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsLadder,
        compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := coeff_mk n _

@[simp]
theorem coeff_rainbowTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) (n : ℕ) :
    coeff n (rainbowTubingOuter a j) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsLadder,
        approxOuterCount a j x : ℚ) := coeff_mk n _

/-- Section 3.1.1: the ladder-tree compatible-labeling series `(rainbowTubingGamma a,
rainbowTubingOuter a)` solves the $m$-parameter rainbow algebraic system `IsRainbowSolution`. -/
theorem isRainbowSolution_rainbowTubing {m : ℕ} (a : Fin m → ℕ) :
    IsRainbowSolution (fun j ↦ (a j : ℚ)) (rainbowTubingGamma a) (rainbowTubingOuter a) := by
  classical
  have hbase := approx_filtered_gamma_and_stage a
    (fun {n} (x : OrderedTree.PlaneBinaryTubing n) ↦ x.tree.IsLadder)
    (OrderedTree.isLadder_leaf ()) (rainbowTubingGamma a) (rainbowTubingOuter a)
    (coeff_rainbowTubingGamma a) (coeff_rainbowTubingOuter a)
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun j ↦ ?_⟩
  ext n
  rcases n with _ | _ | n
  · simp [coeff_zero_eq_constantCoeff, hbase.1, hbase.2.1]
  · rw [coeff_rainbowTubingOuter, mul_assoc, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun r s ↦
        coeff r (rainbowTubingGamma a) *
          coeff s (X + ∑ i : Fin m with i ≤ j, rainbowTubingOuter a i),
      sum_range_succ, range_one, sum_singleton]
    simp [approxOuterCount_def, coeff_zero_eq_constantCoeff, hbase.2.1]
  · have hn : 2 ≤ n + 2 := by omega
    rw [coeff_rainbowTubingOuter, mul_assoc, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun r s ↦
        coeff r (rainbowTubingGamma a) *
          coeff s (X + ∑ i : Fin m with i ≤ j, rainbowTubingOuter a i)]
    have hIco : ∑ k ∈ range (n + 3),
          coeff k (rainbowTubingGamma a) *
            coeff (n + 2 - k) (X + ∑ i : Fin m with i ≤ j, rainbowTubingOuter a i) =
        ∑ i ∈ Finset.Ico 1 (n + 2),
          coeff (n + 2 - i) (rainbowTubingGamma a) *
            coeff i (X + ∑ r : Fin m with r ≤ j, rainbowTubingOuter a r) := by
      have hsplit : range (n + 3) = insert 0 (insert (n + 2) (Finset.Ico 1 (n + 2))) := by
        ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      have h0 : coeff 0 (rainbowTubingGamma a) = 0 := by
        rw [coeff_zero_eq_constantCoeff, hbase.1]
      have hS0 : coeff 0 (X + ∑ i : Fin m with i ≤ j, rainbowTubingOuter a i) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_add, constantCoeff_X, map_sum,
          sum_eq_zero fun i _ ↦ hbase.2.1 i, add_zero]
      rw [h0, zero_mul, zero_add, Nat.sub_self, hS0, mul_zero, zero_add]
      refine sum_bij (fun k _ ↦ n + 2 - k)
        (fun k hk ↦ mem_Ico.mpr ⟨by have := mem_Ico.mp hk; omega,
          by have := mem_Ico.mp hk; omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := mem_Ico.mp hk₁; have := mem_Ico.mp hk₂; omega)
        (fun i hi ↦ ⟨n + 2 - i, mem_Ico.mpr ⟨by have := mem_Ico.mp hi; omega,
          by have := mem_Ico.mp hi; omega⟩, by have := mem_Ico.mp hi; omega⟩)
        (fun k hk ↦ by rw [Nat.sub_sub_self (by have := mem_Ico.mp hk; omega)])
    rw [hIco]
    have hrhs : (a j : ℚ) * ∑ i ∈ Finset.Ico 1 (n + 2),
          coeff (n + 2 - i) (rainbowTubingGamma a) *
            coeff i (X + ∑ r : Fin m with r ≤ j, rainbowTubingOuter a r) =
        ((∑ i ∈ Finset.Ico 1 (n + 2),
          (∑ x₁ : OrderedTree.PlaneBinaryTubing (n + 2 - i) with x₁.tree.IsLadder,
            compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes) *
          (∑ x₂ : OrderedTree.PlaneBinaryTubing i with x₂.tree.IsLadder,
            approxStageCount a j x₂) * a j : ℕ) : ℚ) := by
      rw [Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [coeff_rainbowTubingGamma, hbase.2.2.2 j (mem_Ico.mp hi).1]
      push_cast; ring
    rw [hrhs, ← Nat.cast_sum]; congr 1
    let e := OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn
    have hsum_e : ∑ x : OrderedTree.PlaneBinaryTubing (n + 2) with x.tree.IsLadder,
          approxOuterCount a j x =
        ∑ p : (i : Finset.Ico 1 (n + 2)) × OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
            OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
          if (e p).tree.IsLadder then approxOuterCount a j (e p) else 0 := by
      rw [sum_filter]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hsum_e, Fintype.sum_sigma, ← sum_coe_sort (Finset.Ico 1 (n + 2))]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi1 : 1 ≤ i.1 := (mem_Ico.mp i.2).1
    have hpos_mem : i.1 ∈ Finset.Icc 1 (2 * i.1 - 1) := mem_Icc.mpr ⟨hi1, by omega⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (x₁ : OrderedTree.PlaneBinaryTubing (n + 2 - i.1))
        (x₂ : OrderedTree.PlaneBinaryTubing i.1),
        (∑ pos : Finset.Icc 1 (2 * i.1 - 1),
          if (e ⟨i, x₁, x₂, pos⟩).tree.IsLadder then approxOuterCount a j (e ⟨i, x₁, x₂, pos⟩)
          else 0) =
        if x₁.tree.IsLadder ∧ x₂.tree.IsLadder then
          a j * compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes *
            approxStageCount a j x₂
        else 0 := fun x₁ x₂ ↦ by
      have hterm : ∀ pos : Finset.Icc 1 (2 * i.1 - 1),
          (if (e ⟨i, x₁, x₂, pos⟩).tree.IsLadder then approxOuterCount a j (e ⟨i, x₁, x₂, pos⟩)
            else 0) =
          if pos = ⟨i.1, hpos_mem⟩ then
            (if x₁.tree.IsLadder ∧ x₂.tree.IsLadder then
              a j * compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes *
                approxStageCount a j x₂ else 0)
          else 0 := fun pos ↦ by
        have hpos_iff : (e ⟨i, x₁, x₂, pos⟩).tree.IsLadder ↔
            x₁.tree.IsLadder ∧ x₂.tree.IsLadder ∧ pos = ⟨i.1, hpos_mem⟩ := by
          rw [OrderedTree.planeBinaryTubingGraftEquiv_tree]
          have hslot : x₂.tree.slotCount = 2 * i.1 - 1 := by
            rw [OrderedTree.slotCount_def, x₂.nodeCount_tree]
          have hpos2 : pos.1 ≤ x₂.tree.slotCount := hslot.symm ▸ (mem_Icc.mp pos.2).2
          rw [isLadder_graftAtSlot_iff (mem_Icc.mp pos.2).1 hpos2,
            x₂.nodeCount_tree, Subtype.ext_iff]
        rw [approxOuterCount_graftEquiv a j hn ⟨i, x₁, x₂, pos⟩]
        by_cases hpos_eq : pos = ⟨i.1, hpos_mem⟩
        · by_cases hL : x₁.tree.IsLadder ∧ x₂.tree.IsLadder
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpos_iff.mpr ⟨hL.1, hL.2, hpos_eq⟩) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hpos_eq h,
              ite_eq_left_iff.mpr fun h ↦ absurd hL h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨(hpos_iff.mp h).1, (hpos_iff.mp h).2.1⟩ hL,
              ite_eq_left_iff.mpr fun h ↦ absurd hpos_eq h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hL]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpos_iff.mp h).2.2 hpos_eq,
            ite_eq_right_iff.mpr fun h ↦ absurd h hpos_eq]
      rw [sum_congr rfl fun pos _ ↦ hterm pos]
      simp
    simp_rw [hinner]
    rw [sum_mul, sum_mul, sum_filter]
    refine sum_congr rfl fun x₁ _ ↦ ?_
    by_cases h₁ : x₁.tree.IsLadder
    · simp only [h₁, true_and, ↓reduceIte]
      rw [sum_filter, mul_sum, sum_mul]
      refine sum_congr rfl fun x₂ _ ↦ ?_; split_ifs <;> ring
    · simp [h₁]

/-- Section 3.1.1 identification: `rainbowTubingGamma a = rainbowAnomalousDim`. -/
theorem rainbowTubingGamma_eq_rainbowAnomalousDim {m : ℕ} (a : Fin m → ℕ) :
    rainbowTubingGamma a = rainbowAnomalousDim (fun j ↦ (a j : ℚ)) :=
  (eq_rainbowAnomalousDim_of_isRainbowSolution (isRainbowSolution_rainbowTubing a)).1

/-- Section 3.1.1 outer-label identification: `rainbowTubingOuter a = rainbowOuterSeries`. -/
theorem rainbowTubingOuter_eq_rainbowOuterSeries {m : ℕ} (a : Fin m → ℕ) :
    rainbowTubingOuter a = rainbowOuterSeries (fun j ↦ (a j : ℚ)) :=
  (eq_rainbowAnomalousDim_of_isRainbowSolution (isRainbowSolution_rainbowTubing a)).2

/-- Section 3.1.1 specialization ($m = 1, a_1 = 1$): the number of binary tubings of ladder trees
on `n + 1` vertices equals `catalan n`. -/
theorem card_planeBinaryTubing_isLadder_eq_catalan (n : ℕ) :
    Fintype.card {x : OrderedTree.PlaneBinaryTubing (n + 1) // x.tree.IsLadder} = catalan n := by
  have h := congrArg (coeff (n + 1)) (rainbowTubingGamma_eq_rainbowAnomalousDim (![1] : Fin 1 → ℕ))
  have hcast : (fun j : Fin 1 ↦ ((![1] : Fin 1 → ℕ) j : ℚ)) = (![(1 : ℚ)] : Fin 1 → ℚ) := by
    ext j; fin_cases j; simp
  rw [hcast, coeff_rainbowTubingGamma, coeff_succ_rainbowAnomalousDim_one, ← Nat.cast_sum] at h
  have hsum : (∑ x : OrderedTree.PlaneBinaryTubing (n + 1) with x.tree.IsLadder,
      compatibleLabelingCount (![1] : Fin 1 → ℕ) x.tree.indexPreOrder x.tubing.tubes) =
      Fintype.card {x : OrderedTree.PlaneBinaryTubing (n + 1) // x.tree.IsLadder} := by
    rw [sum_congr rfl fun x _ ↦ approx_compatibleLabelingCount_unit
      x.tree.isDistinctLabels_indexPreOrder x.tubing.isBinaryTubing,
      sum_const, smul_eq_mul, mul_one, Fintype.card_subtype]
  rw [hsum] at h
  exact_mod_cast h

end RainbowTubings

/-! ### 3. Section 3.1.2 Chain Combinatorics (`OrderedTree.IsCorolla`) -/

section ChainTubings

private theorem graftInChildren_ne_nil {α : Type*} (cs : List (OrderedTree α)) (pos : ℕ)
    (t₁ : OrderedTree α) : OrderedTree.graftInChildren cs pos t₁ ≠ [] := by
  rcases cs with _ | ⟨c, cs⟩
  · simp [OrderedTree.graftInChildren_nil]
  · rw [OrderedTree.graftInChildren_cons]; split_ifs <;> simp

/-- Grafting characterization of corollas (Section 3.1.2): inserting `t₁` into `t₂` at slot `pos`
(`1 ≤ pos ≤ t₂.slotCount`) yields a corolla iff `t₁` is a single vertex, `t₂` is a corolla, and
`pos` is an odd (root-adjacent) slot. -/
theorem isCorolla_graftAtSlot_iff {α : Type*} {t₁ t₂ : OrderedTree α} {pos : ℕ}
    (hp₁ : 1 ≤ pos) (hp₂ : pos ≤ t₂.slotCount) :
    (t₂.graftAtSlot pos t₁).IsCorolla ↔ t₁.nodeCount = 1 ∧ t₂.IsCorolla ∧ Odd pos := by
  rcases t₂ with ⟨r, cs⟩
  rw [OrderedTree.graftAtSlot_node, OrderedTree.isCorolla_node_iff, OrderedTree.isCorolla_node_iff,
    OrderedTree.nodeCount_eq_one_iff]
  induction cs generalizing pos with
  | nil =>
    have hslot : (OrderedTree.node r []).slotCount = 1 := by
      rw [OrderedTree.slotCount_def, OrderedTree.nodeCount_leaf]
    have hpos : pos = 1 := by omega
    subst hpos; simp [OrderedTree.graftInChildren_nil]
  | cons c cs ih =>
    have hsc_c : c.slotCount = 2 * c.nodeCount - 1 := OrderedTree.slotCount_def c
    have hnc_c : 1 ≤ c.nodeCount := c.nodeCount_pos
    have hslot_step : (OrderedTree.node r (c :: cs)).slotCount =
        c.slotCount + 1 + (OrderedTree.node r cs).slotCount := by
      rw [OrderedTree.slotCount_def, OrderedTree.slotCount_def, OrderedTree.slotCount_def,
        OrderedTree.nodeCount_node, OrderedTree.nodeCount_node]
      simp only [List.map_cons, List.sum_cons]
      have : 1 ≤ 1 + (cs.map OrderedTree.nodeCount).sum := by omega
      omega
    rw [OrderedTree.graftInChildren_cons]
    split_ifs with h1 h2
    · have hpos : pos = 1 := by omega
      subst hpos; simp
    · constructor
      · intro h
        have hc := h (c.graftAtSlot (pos - 1) t₁) List.mem_cons_self
        rw [OrderedTree.graftAtSlot_def] at hc
        exact absurd hc (graftInChildren_ne_nil c.children (pos - 1) t₁)
      · rintro ⟨_, hcor, hodd⟩
        have hc_nc : c.nodeCount = 1 :=
          (OrderedTree.nodeCount_eq_one_iff c).mpr (hcor c List.mem_cons_self)
        have hpos2 : pos = 2 := by omega
        subst hpos2; exact absurd hodd (by decide)
    · simp only [List.mem_cons, forall_eq_or_imp]
      rw [ih (by omega) (by omega)]
      constructor
      · rintro ⟨hc_leaf, ht1, hcs, hodd⟩
        have hc_nc : c.nodeCount = 1 := (OrderedTree.nodeCount_eq_one_iff c).mpr hc_leaf
        have hsub : pos - (c.slotCount + 1) = pos - 2 := by omega
        rw [hsub] at hodd
        obtain ⟨k, hk⟩ := hodd
        exact ⟨ht1, ⟨hc_leaf, hcs⟩, ⟨k + 1, by omega⟩⟩
      · rintro ⟨ht1, ⟨hc_leaf, hcs⟩, ⟨k, hk⟩⟩
        have hc_nc : c.nodeCount = 1 := (OrderedTree.nodeCount_eq_one_iff c).mpr hc_leaf
        have hsub : pos - (c.slotCount + 1) = pos - 2 := by omega
        rw [hsub]
        exact ⟨hc_leaf, ht1, hcs, ⟨k - 1, by omega⟩⟩

/-- Section 3.1.2 combinatorial chain anomalous dimension summing compatible labelings over all
binary tubings of corolla trees. -/
noncomputable def chainTubingGamma {m : ℕ} (a : Fin m → ℕ) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsCorolla,
      compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ)

/-- Section 3.1.2 combinatorial chain outer-label series $L_j^{\mathrm{chain}}(x)$. -/
noncomputable def chainTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : PowerSeries ℚ :=
  mk fun n ↦
    (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsCorolla, approxOuterCount a j x : ℚ)

theorem chainTubingGamma_def {m : ℕ} (a : Fin m → ℕ) :
    chainTubingGamma a = mk fun n ↦
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsCorolla,
        compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := by rfl

theorem chainTubingOuter_def {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    chainTubingOuter a j = mk fun n ↦
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsCorolla,
        approxOuterCount a j x : ℚ) := by rfl

@[simp]
theorem coeff_chainTubingGamma {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff n (chainTubingGamma a) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsCorolla,
        compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := coeff_mk n _

@[simp]
theorem coeff_chainTubingOuter {m : ℕ} (a : Fin m → ℕ) (j : Fin m) (n : ℕ) :
    coeff n (chainTubingOuter a j) =
      (∑ x : OrderedTree.PlaneBinaryTubing n with x.tree.IsCorolla,
        approxOuterCount a j x : ℚ) := coeff_mk n _

/-- Section 3.1.2: the corolla-tree compatible-labeling series `(chainTubingGamma a,
chainTubingOuter a)` solves the $m$-parameter chain linear differential system `IsChainSolution`. -/
theorem isChainSolution_chainTubing {m : ℕ} (a : Fin m → ℕ) :
    IsChainSolution (fun j ↦ (a j : ℚ)) (chainTubingGamma a) (chainTubingOuter a) := by
  classical
  have hbase := approx_filtered_gamma_and_stage a
    (fun {n} (x : OrderedTree.PlaneBinaryTubing n) ↦ x.tree.IsCorolla)
    (OrderedTree.isCorolla_leaf ()) (chainTubingGamma a) (chainTubingOuter a)
    (coeff_chainTubingGamma a) (coeff_chainTubingOuter a)
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun j ↦ ?_⟩
  ext n
  rcases n with _ | _ | n
  · simp [coeff_zero_eq_constantCoeff]
  · rw [coeff_chainTubingOuter, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_eulerOp]
    simp [approxOuterCount_def]
  · have hn : 2 ≤ n + 2 := by omega
    rw [coeff_chainTubingOuter, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_eulerOp,
      hbase.2.2.2 j (Nat.succ_pos n)]
    rw [show (a j : ℚ) * (((n + 1 : ℕ) : ℚ) *
        (∑ x₂ : OrderedTree.PlaneBinaryTubing (n + 1) with x₂.tree.IsCorolla,
          approxStageCount a j x₂ : ℚ)) =
        (((n + 1) * ∑ x₂ : OrderedTree.PlaneBinaryTubing (n + 1) with x₂.tree.IsCorolla,
          a j * approxStageCount a j x₂ : ℕ) : ℚ) by
        rw [Nat.cast_mul, Nat.cast_sum, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun _ _ ↦ by push_cast; ring]
    rw [← Nat.cast_sum]; congr 1
    let e := OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn
    have hsum_e : ∑ x : OrderedTree.PlaneBinaryTubing (n + 2) with x.tree.IsCorolla,
          approxOuterCount a j x =
        ∑ p : (i : Finset.Ico 1 (n + 2)) × OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
            OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
          if (e p).tree.IsCorolla then approxOuterCount a j (e p) else 0 := by
      rw [sum_filter]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [hsum_e, Fintype.sum_sigma]
    have hmem_n1 : n + 1 ∈ Finset.Ico 1 (n + 2) := mem_Ico.mpr ⟨by omega, by omega⟩
    have honly : ∀ i : Finset.Ico 1 (n + 2), i ≠ ⟨n + 1, hmem_n1⟩ →
        (∑ q : OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
            OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
          if (e ⟨i, q⟩).tree.IsCorolla then approxOuterCount a j (e ⟨i, q⟩) else 0) = 0 := by
      intro i hi
      refine sum_eq_zero fun ⟨x₁, x₂, pos⟩ _ ↦ ite_eq_right_iff.mpr fun hcor ↦ False.elim ?_
      rw [OrderedTree.planeBinaryTubingGraftEquiv_tree] at hcor
      have hslot : x₂.tree.slotCount = 2 * i.1 - 1 := by
        rw [OrderedTree.slotCount_def, x₂.nodeCount_tree]
      have hpos2 : pos.1 ≤ x₂.tree.slotCount := hslot.symm ▸ (mem_Icc.mp pos.2).2
      have h1 := ((isCorolla_graftAtSlot_iff (mem_Icc.mp pos.2).1 hpos2).mp hcor).1
      rw [x₁.nodeCount_tree] at h1
      have hi_lt : i.1 < n + 2 := (mem_Ico.mp i.2).2
      exact hi (Subtype.ext (show i.1 = n + 1 by omega))
    rw [Fintype.sum_eq_single ⟨n + 1, hmem_n1⟩ honly, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsub1 : n + 2 - (n + 1) = 1 := by omega
    have huniq₁ : Unique (OrderedTree.PlaneBinaryTubing (n + 2 - (n + 1))) :=
      cast (congrArg (fun k ↦ Unique (OrderedTree.PlaneBinaryTubing k)) hsub1.symm)
        OrderedTree.PlaneBinaryTubing.instUniqueOne
    rw [Fintype.sum_unique]
    have hcnt₁ : compatibleLabelingCount a (default : OrderedTree.PlaneBinaryTubing
        (n + 2 - (n + 1))).tree.indexPreOrder (default : OrderedTree.PlaneBinaryTubing
        (n + 2 - (n + 1))).tubing.tubes = 1 := by
      have : ∀ (k : ℕ) (hk : k = 1) (x : OrderedTree.PlaneBinaryTubing k),
          compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes = 1 := by
        rintro _ rfl x; exact approx_compatibleLabelingCount_one a x
      exact this _ hsub1 _
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun x₂ _ ↦ ?_
    have hslot : x₂.tree.slotCount = 2 * (n + 1) - 1 := by
      rw [OrderedTree.slotCount_def, x₂.nodeCount_tree]
    have hterm : ∀ pos : Finset.Icc 1 (2 * (n + 1) - 1),
        (if (e ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩).tree.IsCorolla then
          approxOuterCount a j (e ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩) else 0) =
        if x₂.tree.IsCorolla then
          (if Odd pos.1 then a j * approxStageCount a j x₂ else 0) else 0 := fun pos ↦ by
      have hpos2 : pos.1 ≤ x₂.tree.slotCount := hslot.symm ▸ (mem_Icc.mp pos.2).2
      have hiff : (e ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩).tree.IsCorolla ↔
          x₂.tree.IsCorolla ∧ Odd pos.1 := by
        rw [OrderedTree.planeBinaryTubingGraftEquiv_tree,
          isCorolla_graftAtSlot_iff (mem_Icc.mp pos.2).1 hpos2,
          OrderedTree.PlaneBinaryTubing.nodeCount_tree]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub1, h⟩⟩
      rw [approxOuterCount_graftEquiv a j hn ⟨⟨n + 1, hmem_n1⟩, default, x₂, pos⟩, hcnt₁, mul_one]
      by_cases hcor : x₂.tree.IsCorolla
      · by_cases hodd : Odd pos.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ⟨hcor, hodd⟩) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hcor h,
            ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).2 hodd,
            ite_eq_left_iff.mpr fun h ↦ absurd hcor h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h).1 hcor,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcor]
    simp_rw [hterm]
    by_cases hcor : x₂.tree.IsCorolla
    · simp only [hcor, ↓reduceIte]
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 1
      have hcard : (univ.filter fun pos : Finset.Icc 1 (2 * (n + 1) - 1) ↦ Odd pos.1).card =
          ((Finset.Icc 1 (2 * (n + 1) - 1)).filter Odd).card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨⟨k, hk⟩, h⟩ ↦ ⟨k, mem_filter.mpr ⟨hk, (mem_filter.mp h).2⟩⟩
            invFun := fun ⟨k, hk⟩ ↦
              ⟨⟨k, (mem_filter.mp hk).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hcard, approx_card_filter_odd_Icc (by omega)]
    · simp [hcor]

/-- Section 3.1.2 identification: `chainTubingGamma a = chainAnomalousDim`. -/
theorem chainTubingGamma_eq_chainAnomalousDim {m : ℕ} (a : Fin m → ℕ) :
    chainTubingGamma a = chainAnomalousDim (fun j ↦ (a j : ℚ)) :=
  (eq_chainAnomalousDim_of_isChainSolution (isChainSolution_chainTubing a)).1

/-- Section 3.1.2 outer-label identification: `chainTubingOuter a = chainOuterSeries`. -/
theorem chainTubingOuter_eq_chainOuterSeries {m : ℕ} (a : Fin m → ℕ) :
    chainTubingOuter a = chainOuterSeries (fun j ↦ (a j : ℚ)) :=
  (eq_chainAnomalousDim_of_isChainSolution (isChainSolution_chainTubing a)).2

/-- Section 3.1.2 specialization ($m = 1, a_1 = 1$): the number of binary tubings of corolla trees
on `n + 1` vertices equals `n!`. -/
theorem card_planeBinaryTubing_isCorolla_eq_factorial (n : ℕ) :
    Fintype.card {x : OrderedTree.PlaneBinaryTubing (n + 1) // x.tree.IsCorolla} = n.factorial := by
  have h := congrArg (coeff (n + 1)) (chainTubingGamma_eq_chainAnomalousDim (![1] : Fin 1 → ℕ))
  have hcast : (fun j : Fin 1 ↦ ((![1] : Fin 1 → ℕ) j : ℚ)) = (![(1 : ℚ)] : Fin 1 → ℚ) := by
    ext j; fin_cases j; simp
  rw [hcast, coeff_chainTubingGamma, coeff_succ_chainAnomalousDim_one, one_pow, one_mul,
    ← Nat.cast_sum] at h
  have hsum : (∑ x : OrderedTree.PlaneBinaryTubing (n + 1) with x.tree.IsCorolla,
      compatibleLabelingCount (![1] : Fin 1 → ℕ) x.tree.indexPreOrder x.tubing.tubes) =
      Fintype.card {x : OrderedTree.PlaneBinaryTubing (n + 1) // x.tree.IsCorolla} := by
    rw [sum_congr rfl fun x _ ↦ approx_compatibleLabelingCount_unit
      x.tree.isDistinctLabels_indexPreOrder x.tubing.isBinaryTubing,
      sum_const, smul_eq_mul, mul_one, Fintype.card_subtype]
  rw [hsum] at h
  exact_mod_cast h

end ChainTubings

end Papers.arxiv_2408_15883
