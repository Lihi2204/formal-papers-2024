module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe E. Shiff, Noah A. Rosenberg,
   "Enumeration of rooted binary perfect phylogenies", arXiv:2410.14915 (v1),
   https://arxiv.org/abs/2410.14915v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.PNat.Basic

import Mathlib.Data.Finset.Attach
import Mathlib.Data.Fintype.Quotient

/-!
# Rooted Binary Perfect Phylogenies: Core Structures, Refinement Order, and Counting Functions

This module formalizes the foundational definitions and preliminaries from Sections 1 and 2 of
Chloe E. Shiff and Noah A. Rosenberg, *"Enumeration of rooted binary perfect phylogenies"*
(`arXiv:2410.14915v1`):

1. **Unlabeled trees and perfect phylogenies (§2.1)**:
   - `UnlabeledTree`: rooted non-plane binary unlabeled trees (`Quotient` of
     `BinaryTreeShape.sameNonplanarTreeSetoid Unit`), with leaf count `UnlabeledTree.numLeaves`.
   - `PerfectPhylogeny`: rooted non-plane binary perfect phylogenies (`Quotient` of
     `BinaryTreeShape.sameNonplanarTreeSetoid ℕ+`), where each leaf carries a positive integer
     multiplicity, with `PerfectPhylogeny.numLeaves`, `PerfectPhylogeny.sampleSize`,
     `PerfectPhylogeny.shape`, and the single-leaf `trivialPhylogeny`.
2. **Refinement partial order via cherry collapse (§2.2)**:
   - `CherryCollapseStep` and its reflexive-transitive closure `Refines`, inducing
     `instPartialOrderPerfectPhylogeny` in which `trivialPhylogeny` is the unique maximal element
     for each fixed sample size `s ≥ 1`.
3. **Constructive enumeration functions and Section 2.3 identities**:
   - `u` ($u_n$), `b` ($b_s$), `bLeaf` ($b_{s,n}$), `IsCaterpillar`, `gLeaf` ($g_{s,n}$),
     `g` ($g_s$), and `N` ($N_{s,T}$).
   - Partition identities $b_s = \sum_{n=1}^s b_{s,n}$ (`b_eq_sum_bLeaf`), $b_{n,n} = u_n$
     (`bLeaf_self_eq_u`), $g_s = \sum_{n=2}^s g_{s,n}$ (`g_eq_sum_gLeaf`), and $u_s \le b_s$
     (`u_le_b`, `u_lt_b_of_two_le`).

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 2.1: `UnlabeledTree`, `PerfectPhylogeny`, `trivialPhylogeny`, `sampleSize`, `numLeaves`,
    `fig1Phylogeny`.
  - Section 2.2: `CherryCollapseStep`, `Refines`, `instPartialOrderPerfectPhylogeny`,
    `refines_trivialPhylogeny`.
  - Section 2.3: `u`, `b`, `bLeaf`, `IsCaterpillar`, `gLeaf`, `g`, `N`,
    `b_eq_sum_bLeaf`, `bLeaf_self_eq_u`, `g_eq_sum_gLeaf`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2410_14915

/-! ### 1. Unlabeled Trees and Perfect Phylogenies (§2.1) -/

/-- A rooted non-plane binary unlabeled tree, defined as an equivalence class of leaf-unlabeled
planar binary trees modulo arbitrary left/right swaps of sibling subtrees. -/
abbrev UnlabeledTree : Type :=
  Quotient (BinaryTreeShape.sameNonplanarTreeSetoid Unit)

/-- Decidable equality on `UnlabeledTree`. -/
instance instDecidableEqUnlabeledTree : DecidableEq UnlabeledTree :=
  @Quotient.decidableEq _ (BinaryTreeShape.sameNonplanarTreeSetoid Unit)
    BinaryTreeShape.instDecidableRelSameNonplanarTree

/-- The single-leaf rooted binary unlabeled tree. -/
def unlabeledLeaf : UnlabeledTree :=
  Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid Unit) (.leaf ())

/-- Inhabited instance on `UnlabeledTree` via `unlabeledLeaf`. -/
instance instInhabitedUnlabeledTree : Inhabited UnlabeledTree :=
  ⟨unlabeledLeaf⟩

/-- Join two rooted non-plane binary unlabeled subtrees under a shared root. -/
def unlabeledBranch : UnlabeledTree → UnlabeledTree → UnlabeledTree :=
  Quotient.lift₂
    (fun l r ↦ Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid Unit) (.branch l r))
    fun _ _ _ _ hl hr ↦ Quotient.sound (BinaryTreeShape.SameNonplanarTree.branch hl hr)

/-- Unfolding of `unlabeledBranch` on representatives. -/
theorem unlabeledBranch_mk (l r : BinaryTreeShape Unit) :
    unlabeledBranch (Quotient.mk _ l) (Quotient.mk _ r) = Quotient.mk _ (.branch l r) :=
  rfl

/-- `unlabeledBranch` is commutative because trees are non-plane. -/
theorem unlabeledBranch_comm (T₁ T₂ : UnlabeledTree) :
    unlabeledBranch T₁ T₂ = unlabeledBranch T₂ T₁ := by
  induction T₁ using Quotient.ind with
  | _ l =>
    induction T₂ using Quotient.ind with
    | _ r =>
      exact Quotient.sound (BinaryTreeShape.SameNonplanarTree.branch_swap_self l r)

/-- Two branched unlabeled trees are equal if and only if their child pairs agree up to order. -/
theorem unlabeledBranch_eq_iff {T₁ T₂ S₁ S₂ : UnlabeledTree} :
    unlabeledBranch T₁ T₂ = unlabeledBranch S₁ S₂ ↔
      (T₁ = S₁ ∧ T₂ = S₂) ∨ (T₁ = S₂ ∧ T₂ = S₁) := by
  induction T₁ using Quotient.ind with
  | _ l₁ =>
    induction T₂ using Quotient.ind with
    | _ r₁ =>
      induction S₁ using Quotient.ind with
      | _ l₂ =>
        induction S₂ using Quotient.ind with
        | _ r₂ =>
          refine ⟨fun h ↦ ?_, ?_⟩
          · have hrel : BinaryTreeShape.SameNonplanarTree (.branch l₁ r₁) (.branch l₂ r₂) :=
              Quotient.exact h
            rcases BinaryTreeShape.SameNonplanarTree.branch_iff.mp hrel with
              ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact .inl ⟨Quotient.sound h1, Quotient.sound h2⟩
            · exact .inr ⟨Quotient.sound h1, Quotient.sound h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Quotient.sound
                (BinaryTreeShape.SameNonplanarTree.branch (Quotient.exact h1) (Quotient.exact h2))
            · exact Quotient.sound
                (BinaryTreeShape.SameNonplanarTree.branch_swap
                  (Quotient.exact h1) (Quotient.exact h2))

/-- A single-leaf unlabeled tree is never equal to a branched unlabeled tree. -/
@[simp]
theorem unlabeledLeaf_ne_unlabeledBranch (T₁ T₂ : UnlabeledTree) :
    unlabeledLeaf ≠ unlabeledBranch T₁ T₂ := by
  induction T₁ using Quotient.ind with
  | _ l =>
    induction T₂ using Quotient.ind with
    | _ r =>
      intro h
      have hrel : BinaryTreeShape.SameNonplanarTree (.leaf ()) (.branch l r) :=
        Quotient.exact h
      cases hrel

/-- `UnlabeledTree` is nontrivial, witnessed by the 1-leaf and 2-leaf trees. -/
instance instNontrivialUnlabeledTree : Nontrivial UnlabeledTree :=
  ⟨⟨unlabeledLeaf, unlabeledBranch unlabeledLeaf unlabeledLeaf,
    unlabeledLeaf_ne_unlabeledBranch _ _⟩⟩

/-- Number of leaves of a rooted binary unlabeled tree. -/
def UnlabeledTree.numLeaves : UnlabeledTree → ℕ :=
  Quotient.lift (fun t ↦ t.numBranches + 1) fun _ _ h ↦
    congrArg (· + 1) h.numBranches_eq

/-- Unfolding of `UnlabeledTree.numLeaves` on representatives. -/
theorem UnlabeledTree.numLeaves_mk (t : BinaryTreeShape Unit) :
    UnlabeledTree.numLeaves (Quotient.mk _ t) = t.numBranches + 1 :=
  rfl

@[simp, grind =]
theorem UnlabeledTree.numLeaves_unlabeledLeaf : unlabeledLeaf.numLeaves = 1 :=
  rfl

@[simp, grind =]
theorem UnlabeledTree.numLeaves_unlabeledBranch (T₁ T₂ : UnlabeledTree) :
    (unlabeledBranch T₁ T₂).numLeaves = T₁.numLeaves + T₂.numLeaves := by
  induction T₁ using Quotient.ind with
  | _ l =>
    induction T₂ using Quotient.ind with
    | _ r =>
      simp only [unlabeledBranch_mk, UnlabeledTree.numLeaves_mk,
        BinaryTreeShape.numBranches_branch]
      omega

/-- Every rooted binary unlabeled tree has at least one leaf. -/
theorem UnlabeledTree.numLeaves_pos (T : UnlabeledTree) : 1 ≤ T.numLeaves := by
  induction T using Quotient.ind with
  | _ t => simp [UnlabeledTree.numLeaves_mk]

/-- An unlabeled tree has one leaf if and only if it is `unlabeledLeaf`. -/
theorem UnlabeledTree.numLeaves_eq_one_iff {T : UnlabeledTree} :
    T.numLeaves = 1 ↔ T = unlabeledLeaf := by
  induction T using Quotient.ind with
  | _ t =>
    cases t with
    | leaf u =>
      cases u
      simp [UnlabeledTree.numLeaves_mk, unlabeledLeaf]
    | branch l r =>
      simp only [UnlabeledTree.numLeaves_mk, BinaryTreeShape.numBranches_branch]
      refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
      exact absurd h.symm (unlabeledLeaf_ne_unlabeledBranch (Quotient.mk _ l) (Quotient.mk _ r))

/-- Any unlabeled tree with at least two leaves decomposes as `unlabeledBranch T₁ T₂`. -/
theorem exists_unlabeledBranch_of_two_le {T : UnlabeledTree} (h : 2 ≤ T.numLeaves) :
    ∃ T₁ T₂, T = unlabeledBranch T₁ T₂ := by
  induction T using Quotient.ind with
  | _ t =>
    cases t with
    | leaf _ => simp [UnlabeledTree.numLeaves_mk] at h
    | branch l r => exact ⟨Quotient.mk _ l, Quotient.mk _ r, rfl⟩

/-- Structural induction principle for `UnlabeledTree`. -/
@[elab_as_elim]
theorem unlabeledTree_induction {motive : UnlabeledTree → Prop}
    (leaf : motive unlabeledLeaf)
    (branch : ∀ T₁ T₂, motive T₁ → motive T₂ → motive (unlabeledBranch T₁ T₂))
    (T : UnlabeledTree) : motive T := by
  induction T using Quotient.ind with
  | _ t =>
    induction t with
    | leaf _ => exact leaf
    | branch l r ihl ihr => exact branch (Quotient.mk _ l) (Quotient.mk _ r) ihl ihr

/-- Map a function across leaf labels of a `BinaryTreeShape`. -/
def mapShape {α β : Type*} (f : α → β) : BinaryTreeShape α → BinaryTreeShape β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (mapShape f l) (mapShape f r)

@[simp]
theorem mapShape_leaf {α β : Type*} (f : α → β) (a : α) :
    mapShape f (.leaf a) = .leaf (f a) :=
  rfl

@[simp]
theorem mapShape_branch {α β : Type*} (f : α → β) (l r : BinaryTreeShape α) :
    mapShape f (.branch l r) = .branch (mapShape f l) (mapShape f r) :=
  rfl

/-- Sum of `ℕ+` leaf multiplicities of a planar `BinaryTreeShape ℕ+`. -/
def shapeSampleSize : BinaryTreeShape ℕ+ → ℕ
  | .leaf a => (a : ℕ)
  | .branch l r => shapeSampleSize l + shapeSampleSize r

@[simp]
theorem shapeSampleSize_leaf (a : ℕ+) : shapeSampleSize (.leaf a) = (a : ℕ) :=
  rfl

@[simp]
theorem shapeSampleSize_branch (l r : BinaryTreeShape ℕ+) :
    shapeSampleSize (.branch l r) = shapeSampleSize l + shapeSampleSize r :=
  rfl

theorem shapeSampleSize_eq_of_sameNonplanarTree {t₁ t₂ : BinaryTreeShape ℕ+}
    (h : BinaryTreeShape.SameNonplanarTree t₁ t₂) :
    shapeSampleSize t₁ = shapeSampleSize t₂ := by
  induction h with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [ihl, ihr]
  | branch_swap _ _ ih1 ih2 => simp [ih1, ih2]; omega

theorem mapShape_sameNonplanarTree {α β : Type*} (f : α → β)
    {t₁ t₂ : BinaryTreeShape α} (h : BinaryTreeShape.SameNonplanarTree t₁ t₂) :
    BinaryTreeShape.SameNonplanarTree (mapShape f t₁) (mapShape f t₂) := by
  induction h with
  | leaf a => exact .leaf (f a)
  | branch _ _ ihl ihr => exact .branch ihl ihr
  | branch_swap _ _ ih1 ih2 => exact .branch_swap ih1 ih2

/-- A rooted non-plane binary perfect phylogeny: a rooted non-plane binary tree whose leaves carry
positive integer multiplicities (`ℕ+`). -/
abbrev PerfectPhylogeny : Type :=
  Quotient (BinaryTreeShape.sameNonplanarTreeSetoid ℕ+)

/-- Decidable equality on `PerfectPhylogeny`. -/
instance instDecidableEqPerfectPhylogeny : DecidableEq PerfectPhylogeny :=
  @Quotient.decidableEq _ (BinaryTreeShape.sameNonplanarTreeSetoid ℕ+)
    BinaryTreeShape.instDecidableRelSameNonplanarTree

/-- The trivial perfect phylogeny consisting of a single leaf with multiplicity `s : ℕ+`. -/
def trivialPhylogeny (s : ℕ+) : PerfectPhylogeny :=
  Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid ℕ+) (.leaf s)

/-- Inhabited instance on `PerfectPhylogeny` via `trivialPhylogeny 1`. -/
instance instInhabitedPerfectPhylogeny : Inhabited PerfectPhylogeny :=
  ⟨trivialPhylogeny 1⟩

/-- Join two rooted binary perfect phylogenies under a shared root. -/
def phylogenyBranch : PerfectPhylogeny → PerfectPhylogeny → PerfectPhylogeny :=
  Quotient.lift₂
    (fun l r ↦ Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid ℕ+) (.branch l r))
    fun _ _ _ _ hl hr ↦ Quotient.sound (BinaryTreeShape.SameNonplanarTree.branch hl hr)

/-- Unfolding of `phylogenyBranch` on representatives. -/
theorem phylogenyBranch_mk (l r : BinaryTreeShape ℕ+) :
    phylogenyBranch (Quotient.mk _ l) (Quotient.mk _ r) = Quotient.mk _ (.branch l r) :=
  rfl

/-- `phylogenyBranch` is commutative because perfect phylogenies are non-plane. -/
theorem phylogenyBranch_comm (P₁ P₂ : PerfectPhylogeny) :
    phylogenyBranch P₁ P₂ = phylogenyBranch P₂ P₁ := by
  induction P₁ using Quotient.ind with
  | _ l =>
    induction P₂ using Quotient.ind with
    | _ r =>
      exact Quotient.sound (BinaryTreeShape.SameNonplanarTree.branch_swap_self l r)

/-- Injectivity of `trivialPhylogeny`. -/
@[simp]
theorem trivialPhylogeny_inj {a b : ℕ+} :
    trivialPhylogeny a = trivialPhylogeny b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hrel : BinaryTreeShape.SameNonplanarTree (.leaf a) (.leaf b) := Quotient.exact h
  cases hrel
  rfl

/-- Two branched perfect phylogenies are equal if and only if their child pairs agree up to
order. -/
theorem phylogenyBranch_eq_iff {P₁ P₂ Q₁ Q₂ : PerfectPhylogeny} :
    phylogenyBranch P₁ P₂ = phylogenyBranch Q₁ Q₂ ↔
      (P₁ = Q₁ ∧ P₂ = Q₂) ∨ (P₁ = Q₂ ∧ P₂ = Q₁) := by
  induction P₁ using Quotient.ind with
  | _ l₁ =>
    induction P₂ using Quotient.ind with
    | _ r₁ =>
      induction Q₁ using Quotient.ind with
      | _ l₂ =>
        induction Q₂ using Quotient.ind with
        | _ r₂ =>
          refine ⟨fun h ↦ ?_, ?_⟩
          · have hrel : BinaryTreeShape.SameNonplanarTree (.branch l₁ r₁) (.branch l₂ r₂) :=
              Quotient.exact h
            rcases BinaryTreeShape.SameNonplanarTree.branch_iff.mp hrel with
              ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact .inl ⟨Quotient.sound h1, Quotient.sound h2⟩
            · exact .inr ⟨Quotient.sound h1, Quotient.sound h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Quotient.sound
                (BinaryTreeShape.SameNonplanarTree.branch (Quotient.exact h1) (Quotient.exact h2))
            · exact Quotient.sound
                (BinaryTreeShape.SameNonplanarTree.branch_swap
                  (Quotient.exact h1) (Quotient.exact h2))

/-- A trivial (single-leaf) perfect phylogeny is never equal to a branched perfect phylogeny. -/
@[simp]
theorem trivialPhylogeny_ne_phylogenyBranch (a : ℕ+) (P₁ P₂ : PerfectPhylogeny) :
    trivialPhylogeny a ≠ phylogenyBranch P₁ P₂ := by
  induction P₁ using Quotient.ind with
  | _ l =>
    induction P₂ using Quotient.ind with
    | _ r =>
      intro h
      have hrel : BinaryTreeShape.SameNonplanarTree (.leaf a) (.branch l r) := Quotient.exact h
      cases hrel

/-- `PerfectPhylogeny` is nontrivial, witnessed by 1-leaf and 2-leaf perfect phylogenies. -/
instance instNontrivialPerfectPhylogeny : Nontrivial PerfectPhylogeny :=
  ⟨⟨trivialPhylogeny 1, phylogenyBranch (trivialPhylogeny 1) (trivialPhylogeny 1),
    trivialPhylogeny_ne_phylogenyBranch 1 _ _⟩⟩

/-- Number of leaves of a rooted binary perfect phylogeny. -/
def PerfectPhylogeny.numLeaves : PerfectPhylogeny → ℕ :=
  Quotient.lift (fun t ↦ t.numBranches + 1) fun _ _ h ↦
    congrArg (· + 1) h.numBranches_eq

/-- Unfolding of `PerfectPhylogeny.numLeaves` on representatives. -/
theorem PerfectPhylogeny.numLeaves_mk (t : BinaryTreeShape ℕ+) :
    PerfectPhylogeny.numLeaves (Quotient.mk _ t) = t.numBranches + 1 :=
  rfl

@[simp, grind =]
theorem PerfectPhylogeny.numLeaves_trivialPhylogeny (a : ℕ+) :
    (trivialPhylogeny a).numLeaves = 1 :=
  rfl

@[simp, grind =]
theorem PerfectPhylogeny.numLeaves_phylogenyBranch (P₁ P₂ : PerfectPhylogeny) :
    (phylogenyBranch P₁ P₂).numLeaves = P₁.numLeaves + P₂.numLeaves := by
  induction P₁ using Quotient.ind with
  | _ l =>
    induction P₂ using Quotient.ind with
    | _ r =>
      simp only [phylogenyBranch_mk, PerfectPhylogeny.numLeaves_mk,
        BinaryTreeShape.numBranches_branch]
      omega

/-- Sample size of a rooted binary perfect phylogeny, defined as the sum of its leaf
multiplicities. -/
def PerfectPhylogeny.sampleSize : PerfectPhylogeny → ℕ :=
  Quotient.lift shapeSampleSize fun _ _ h ↦ shapeSampleSize_eq_of_sameNonplanarTree h

/-- Unfolding of `PerfectPhylogeny.sampleSize` on representatives. -/
theorem PerfectPhylogeny.sampleSize_mk (t : BinaryTreeShape ℕ+) :
    PerfectPhylogeny.sampleSize (Quotient.mk _ t) = shapeSampleSize t :=
  rfl

@[simp, grind =]
theorem PerfectPhylogeny.sampleSize_trivialPhylogeny (a : ℕ+) :
    (trivialPhylogeny a).sampleSize = (a : ℕ) :=
  rfl

@[simp, grind =]
theorem PerfectPhylogeny.sampleSize_phylogenyBranch (P₁ P₂ : PerfectPhylogeny) :
    (phylogenyBranch P₁ P₂).sampleSize = P₁.sampleSize + P₂.sampleSize := by
  induction P₁ using Quotient.ind with
  | _ l =>
    induction P₂ using Quotient.ind with
    | _ r =>
      simp [phylogenyBranch_mk, PerfectPhylogeny.sampleSize_mk]

/-- Underlying unlabeled tree shape obtained by forgetting the leaf multiplicities of a perfect
phylogeny. -/
def PerfectPhylogeny.shape : PerfectPhylogeny → UnlabeledTree :=
  Quotient.lift (fun t ↦ Quotient.mk _ (mapShape (fun _ ↦ ()) t))
    fun _ _ h ↦ Quotient.sound (mapShape_sameNonplanarTree _ h)

/-- Unfolding of `PerfectPhylogeny.shape` on representatives. -/
theorem PerfectPhylogeny.shape_mk (t : BinaryTreeShape ℕ+) :
    PerfectPhylogeny.shape (Quotient.mk _ t) = Quotient.mk _ (mapShape (fun _ ↦ ()) t) :=
  rfl

@[simp, grind =]
theorem PerfectPhylogeny.shape_trivialPhylogeny (a : ℕ+) :
    (trivialPhylogeny a).shape = unlabeledLeaf :=
  rfl

@[simp, grind =]
theorem PerfectPhylogeny.shape_phylogenyBranch (P₁ P₂ : PerfectPhylogeny) :
    (phylogenyBranch P₁ P₂).shape = unlabeledBranch P₁.shape P₂.shape := by
  induction P₁ using Quotient.ind with
  | _ l =>
    induction P₂ using Quotient.ind with
    | _ r =>
      rfl

/-- Every perfect phylogeny has at least one leaf. -/
theorem PerfectPhylogeny.numLeaves_pos (P : PerfectPhylogeny) : 1 ≤ P.numLeaves := by
  induction P using Quotient.ind with
  | _ t => simp [PerfectPhylogeny.numLeaves_mk]

/-- The number of leaves of a perfect phylogeny equals the number of leaves of its unlabeled
shape. -/
@[simp]
theorem PerfectPhylogeny.numLeaves_shape (P : PerfectPhylogeny) :
    P.shape.numLeaves = P.numLeaves := by
  induction P using Quotient.ind with
  | _ t =>
    induction t with
    | leaf _ => simp [PerfectPhylogeny.shape_mk, UnlabeledTree.numLeaves_mk,
        PerfectPhylogeny.numLeaves_mk]
    | branch l r ihl ihr =>
      simp only [PerfectPhylogeny.shape_mk, mapShape_branch, UnlabeledTree.numLeaves_mk,
        BinaryTreeShape.numBranches_branch, PerfectPhylogeny.numLeaves_mk] at ihl ihr ⊢
      omega

/-- Since every leaf multiplicity is at least `1`, the number of leaves is at most the sample
size. -/
theorem PerfectPhylogeny.numLeaves_le_sampleSize (P : PerfectPhylogeny) :
    P.numLeaves ≤ P.sampleSize := by
  induction P using Quotient.ind with
  | _ t =>
    induction t with
    | leaf a =>
      simp only [PerfectPhylogeny.numLeaves_mk, BinaryTreeShape.numBranches_leaf, zero_add,
        PerfectPhylogeny.sampleSize_mk, shapeSampleSize_leaf]
      exact a.pos
    | branch l r ihl ihr =>
      simp only [PerfectPhylogeny.numLeaves_mk, BinaryTreeShape.numBranches_branch,
        PerfectPhylogeny.sampleSize_mk, shapeSampleSize_branch] at ihl ihr ⊢
      omega

/-- Every perfect phylogeny has sample size at least `1`. -/
theorem PerfectPhylogeny.sampleSize_pos (P : PerfectPhylogeny) : 1 ≤ P.sampleSize :=
  P.numLeaves_pos.trans P.numLeaves_le_sampleSize

/-- A perfect phylogeny has one leaf if and only if it is `trivialPhylogeny a` for some `a`. -/
theorem PerfectPhylogeny.numLeaves_eq_one_iff {P : PerfectPhylogeny} :
    P.numLeaves = 1 ↔ ∃ a, P = trivialPhylogeny a := by
  induction P using Quotient.ind with
  | _ t =>
    cases t with
    | leaf a => exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl⟩
    | branch l r =>
      simp only [PerfectPhylogeny.numLeaves_mk, BinaryTreeShape.numBranches_branch]
      refine ⟨fun h ↦ by omega, ?_⟩
      rintro ⟨a, ha⟩
      exact absurd ha.symm
        (trivialPhylogeny_ne_phylogenyBranch a (Quotient.mk _ l) (Quotient.mk _ r))

/-- Any perfect phylogeny with at least two leaves decomposes as `phylogenyBranch P₁ P₂`. -/
theorem exists_phylogenyBranch_of_two_le {P : PerfectPhylogeny} (h : 2 ≤ P.numLeaves) :
    ∃ P₁ P₂, P = phylogenyBranch P₁ P₂ := by
  induction P using Quotient.ind with
  | _ t =>
    cases t with
    | leaf _ => simp [PerfectPhylogeny.numLeaves_mk] at h
    | branch l r => exact ⟨Quotient.mk _ l, Quotient.mk _ r, rfl⟩

/-- Structural induction principle for `PerfectPhylogeny`. -/
@[elab_as_elim]
theorem perfectPhylogeny_induction {motive : PerfectPhylogeny → Prop}
    (leaf : ∀ a : ℕ+, motive (trivialPhylogeny a))
    (branch : ∀ P₁ P₂, motive P₁ → motive P₂ → motive (phylogenyBranch P₁ P₂))
    (P : PerfectPhylogeny) : motive P := by
  induction P using Quotient.ind with
  | _ t =>
    induction t with
    | leaf a => exact leaf a
    | branch l r ihl ihr => exact branch (Quotient.mk _ l) (Quotient.mk _ r) ihl ihr

/-- When `P.sampleSize = P.numLeaves`, every leaf of `P` has multiplicity `1`, so `P` is uniquely
determined by its unlabeled shape `P.shape`. -/
theorem shape_injective_of_sampleSize_eq_numLeaves {P₁ P₂ : PerfectPhylogeny}
    (h₁ : P₁.sampleSize = P₁.numLeaves) (h₂ : P₂.sampleSize = P₂.numLeaves)
    (hs : P₁.shape = P₂.shape) : P₁ = P₂ := by
  induction P₁ using perfectPhylogeny_induction generalizing P₂ with
  | leaf a =>
    have hP₂ : P₂.numLeaves = 1 := by
      rw [← P₂.numLeaves_shape, ← hs, PerfectPhylogeny.shape_trivialPhylogeny,
        UnlabeledTree.numLeaves_unlabeledLeaf]
    obtain ⟨b, rfl⟩ := PerfectPhylogeny.numLeaves_eq_one_iff.mp hP₂
    simp only [PerfectPhylogeny.sampleSize_trivialPhylogeny,
      PerfectPhylogeny.numLeaves_trivialPhylogeny] at h₁ h₂
    exact congrArg trivialPhylogeny (PNat.coe_injective (h₁.trans h₂.symm))
  | branch L₁ R₁ ihL ihR =>
    have hP₂ : 2 ≤ P₂.numLeaves := by
      rw [← P₂.numLeaves_shape, ← hs, PerfectPhylogeny.shape_phylogenyBranch,
        UnlabeledTree.numLeaves_unlabeledBranch]
      have := L₁.shape.numLeaves_pos
      have := R₁.shape.numLeaves_pos
      omega
    obtain ⟨L₂, R₂, rfl⟩ := exists_phylogenyBranch_of_two_le hP₂
    simp only [PerfectPhylogeny.sampleSize_phylogenyBranch,
      PerfectPhylogeny.numLeaves_phylogenyBranch] at h₁ h₂
    have hL₁ := L₁.numLeaves_le_sampleSize
    have hR₁ := R₁.numLeaves_le_sampleSize
    have hL₂ := L₂.numLeaves_le_sampleSize
    have hR₂ := R₂.numLeaves_le_sampleSize
    simp only [PerfectPhylogeny.shape_phylogenyBranch, unlabeledBranch_eq_iff] at hs
    rcases hs with ⟨hsL, hsR⟩ | ⟨hsL, hsR⟩
    · rw [ihL (by omega) (by omega) hsL, ihR (by omega) (by omega) hsR]
    · rw [phylogenyBranch_comm L₂ R₂, ihL (by omega) (by omega) hsL,
        ihR (by omega) (by omega) hsR]

/-- Canonical map turning an unlabeled tree into a perfect phylogeny by assigning multiplicity `1`
to every leaf. -/
def UnlabeledTree.toPerfectPhylogeny : UnlabeledTree → PerfectPhylogeny :=
  Quotient.lift (fun t ↦ Quotient.mk _ (mapShape (fun _ ↦ (1 : ℕ+)) t))
    fun _ _ h ↦ Quotient.sound (mapShape_sameNonplanarTree _ h)

/-- Unfolding of `UnlabeledTree.toPerfectPhylogeny` on representatives. -/
@[simp]
theorem UnlabeledTree.toPerfectPhylogeny_mk (t : BinaryTreeShape Unit) :
    UnlabeledTree.toPerfectPhylogeny
      (Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid Unit) t) =
      Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid ℕ+)
        (mapShape (fun _ ↦ (1 : ℕ+)) t) :=
  rfl

@[simp, grind =]
theorem UnlabeledTree.toPerfectPhylogeny_unlabeledLeaf :
    unlabeledLeaf.toPerfectPhylogeny = trivialPhylogeny 1 :=
  rfl

@[simp, grind =]
theorem UnlabeledTree.toPerfectPhylogeny_unlabeledBranch (T₁ T₂ : UnlabeledTree) :
    (unlabeledBranch T₁ T₂).toPerfectPhylogeny =
      phylogenyBranch T₁.toPerfectPhylogeny T₂.toPerfectPhylogeny := by
  induction T₁ using Quotient.ind with
  | _ l =>
    induction T₂ using Quotient.ind with
    | _ r =>
      rfl

@[simp]
theorem UnlabeledTree.shape_toPerfectPhylogeny (T : UnlabeledTree) :
    T.toPerfectPhylogeny.shape = T := by
  induction T using unlabeledTree_induction with
  | leaf => rfl
  | branch T₁ T₂ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
theorem UnlabeledTree.numLeaves_toPerfectPhylogeny (T : UnlabeledTree) :
    T.toPerfectPhylogeny.numLeaves = T.numLeaves := by
  rw [← T.toPerfectPhylogeny.numLeaves_shape, T.shape_toPerfectPhylogeny]

@[simp]
theorem UnlabeledTree.sampleSize_toPerfectPhylogeny (T : UnlabeledTree) :
    T.toPerfectPhylogeny.sampleSize = T.numLeaves := by
  induction T using unlabeledTree_induction with
  | leaf => rfl
  | branch T₁ T₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Concrete 8-leaf, sample-size-17 example perfect phylogeny from Figure 1. -/
def fig1Phylogeny : PerfectPhylogeny :=
  phylogenyBranch
    (phylogenyBranch
      (phylogenyBranch (phylogenyBranch (trivialPhylogeny 2) (trivialPhylogeny 1))
        (trivialPhylogeny 3))
      (phylogenyBranch (trivialPhylogeny 3) (trivialPhylogeny 1)))
    (phylogenyBranch (phylogenyBranch (trivialPhylogeny 4) (trivialPhylogeny 1))
      (trivialPhylogeny 2))

/-- Figure 1 verification: `fig1Phylogeny` has `8` leaves and sample size `17`. -/
theorem fig1Phylogeny_invariants :
    fig1Phylogeny.numLeaves = 8 ∧ fig1Phylogeny.sampleSize = 17 := by
  simp [fig1Phylogeny]

/-! ### 2. Refinement Partial Order via Cherry Collapse (§2.2) -/

/-- A single cherry-collapse operation on a rooted binary perfect phylogeny: replacing a cherry
(an internal node with two leaf children of multiplicities `a` and `b`) by a single leaf of
multiplicity `a + b`. -/
inductive CherryCollapseStep : PerfectPhylogeny → PerfectPhylogeny → Prop
  | root (a b : ℕ+) :
      CherryCollapseStep
        (phylogenyBranch (trivialPhylogeny a) (trivialPhylogeny b))
        (trivialPhylogeny (a + b))
  | branch {P₁ P₂ Q : PerfectPhylogeny} :
      CherryCollapseStep P₁ P₂ →
      CherryCollapseStep (phylogenyBranch P₁ Q) (phylogenyBranch P₂ Q)

/-- Collapsing a cherry preserves the total sample size. -/
theorem sampleSize_eq_of_cherryCollapseStep {A B : PerfectPhylogeny}
    (h : CherryCollapseStep A B) : A.sampleSize = B.sampleSize := by
  induction h with
  | root a b => simp
  | branch _ ih => simp [ih]

/-- Collapsing a cherry strictly decreases the number of leaves by `1`. -/
theorem numLeaves_cherryCollapseStep {A B : PerfectPhylogeny}
    (h : CherryCollapseStep A B) : A.numLeaves = B.numLeaves + 1 := by
  induction h with
  | root a b => simp
  | branch _ ih => simp [ih]; omega

/-- The refinement relation of Palacios et al. (2022) (§2.2): `A` refines `B` if and only if `B`
can be produced from `A` by collapsing zero or more cherries. -/
def Refines (A B : PerfectPhylogeny) : Prop :=
  Relation.ReflTransGen CherryCollapseStep A B

/-- Unfolding of `Refines`. -/
theorem refines_def (A B : PerfectPhylogeny) :
    Refines A B ↔ Relation.ReflTransGen CherryCollapseStep A B :=
  Iff.rfl

@[refl]
theorem Refines.refl (A : PerfectPhylogeny) : Refines A A :=
  Relation.ReflTransGen.refl

@[trans]
theorem Refines.trans {A B C : PerfectPhylogeny} (h₁ : Refines A B) (h₂ : Refines B C) :
    Refines A C :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Refinement preserves sample size. -/
theorem sampleSize_eq_of_refines {A B : PerfectPhylogeny} (h : Refines A B) :
    A.sampleSize = B.sampleSize := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (sampleSize_eq_of_cherryCollapseStep hstep)

/-- If `A` refines `B`, then `B.numLeaves ≤ A.numLeaves`, with equality if and only if `A = B`. -/
theorem numLeaves_le_and_eq_iff_of_refines {A B : PerfectPhylogeny} (h : Refines A B) :
    B.numLeaves ≤ A.numLeaves ∧ (A.numLeaves = B.numLeaves → A = B) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ ↦ rfl⟩
  | @tail B C _ hstep ih =>
    have hbc := numLeaves_cherryCollapseStep hstep
    exact ⟨by omega, fun heq ↦ absurd (by omega : B.numLeaves < B.numLeaves) (lt_irrefl _)⟩

/-- Antisymmetry of `Refines`. -/
theorem Refines.antisymm {A B : PerfectPhylogeny} (h₁ : Refines A B) (h₂ : Refines B A) :
    A = B :=
  (numLeaves_le_and_eq_iff_of_refines h₁).2
    (le_antisymm (numLeaves_le_and_eq_iff_of_refines h₂).1
      (numLeaves_le_and_eq_iff_of_refines h₁).1)

/-- Partial order on `PerfectPhylogeny` induced by cherry collapse (`A ≤ B` means `A` refines
`B`). -/
instance instPartialOrderPerfectPhylogeny : PartialOrder PerfectPhylogeny where
  le := Refines
  le_refl := Refines.refl
  le_trans _ _ _ := Refines.trans
  le_antisymm _ _ := Refines.antisymm

/-- Refinement is compatible with `phylogenyBranch`. -/
theorem refines_phylogenyBranch {P₁ P₂ Q₁ Q₂ : PerfectPhylogeny}
    (h₁ : Refines P₁ P₂) (h₂ : Refines Q₁ Q₂) :
    Refines (phylogenyBranch P₁ Q₁) (phylogenyBranch P₂ Q₂) := by
  have leftStep : ∀ {A B C : PerfectPhylogeny},
      Refines A B → Refines (phylogenyBranch A C) (phylogenyBranch B C) := by
    intro A B C hAB
    induction hAB with
    | refl => exact Refines.refl _
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (.branch hstep)
  refine (leftStep h₁).trans ?_
  rw [phylogenyBranch_comm P₂ Q₁, phylogenyBranch_comm P₂ Q₂]
  exact leftStep h₂

/-- Every perfect phylogeny of sample size `s` refines the trivial single-leaf perfect phylogeny
of multiplicity `s`, which is therefore the unique maximal element of sample size `s`. -/
theorem refines_trivialPhylogeny {P : PerfectPhylogeny} {s : ℕ+}
    (hs : P.sampleSize = (s : ℕ)) : Refines P (trivialPhylogeny s) := by
  induction P using perfectPhylogeny_induction generalizing s with
  | leaf a =>
    have ha : a = s := PNat.coe_injective hs
    subst ha
    exact Refines.refl _
  | branch P₁ P₂ ih₁ ih₂ =>
    let s₁ : ℕ+ := ⟨P₁.sampleSize, P₁.sampleSize_pos⟩
    let s₂ : ℕ+ := ⟨P₂.sampleSize, P₂.sampleSize_pos⟩
    have hbr : Refines (phylogenyBranch P₁ P₂)
        (phylogenyBranch (trivialPhylogeny s₁) (trivialPhylogeny s₂)) :=
      refines_phylogenyBranch (ih₁ rfl) (ih₂ rfl)
    have hroot : CherryCollapseStep
        (phylogenyBranch (trivialPhylogeny s₁) (trivialPhylogeny s₂))
        (trivialPhylogeny (s₁ + s₂)) :=
      CherryCollapseStep.root s₁ s₂
    have hs12 : s₁ + s₂ = s := by
      apply PNat.coe_injective
      change (s₁ : ℕ) + (s₂ : ℕ) = (s : ℕ)
      dsimp [s₁, s₂]
      rw [← hs, PerfectPhylogeny.sampleSize_phylogenyBranch]
    rw [hs12] at hroot
    exact Relation.ReflTransGen.tail hbr hroot

/-! ### 3. Constructive Finite Subtypes and Counting Functions (§2.3) -/

/-- Construct a `ℕ+` from a natural number and a positivity proof. -/
def mkPNat (n : ℕ) (hn : 0 < n) : ℕ+ := ⟨n, hn⟩

/-- Explicit list of positive integers `1, ..., s` as `ℕ+`. -/
def pnatListUpTo (s : ℕ) : List ℕ+ :=
  (List.range' 1 s).pmap mkPNat fun _ hn ↦ (List.mem_range'_1.mp hn).1

@[simp]
theorem mem_pnatListUpTo {s : ℕ} {a : ℕ+} :
    a ∈ pnatListUpTo s ↔ (a : ℕ) ≤ s := by
  dsimp only [pnatListUpTo]
  rw [List.mem_pmap]
  refine ⟨?_, fun h ↦ ⟨(a : ℕ), List.mem_range'_1.mpr ⟨a.pos, by omega⟩, Subtype.ext rfl⟩⟩
  rintro ⟨n, hn, rfl⟩
  have hlt := (List.mem_range'_1.mp hn).2
  change n ≤ s
  omega

private theorem mem_pnatListUpTo_of_mem_leafLabels {t : BinaryTreeShape ℕ+} {a : ℕ+}
    (ha : a ∈ t.leafLabels) : a ∈ pnatListUpTo (shapeSampleSize t) := by
  rw [mem_pnatListUpTo]
  induction t with
  | leaf b =>
    simp only [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha
    subst ha
    rfl
  | branch l r ihl ihr =>
    simp only [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha
    simp only [shapeSampleSize_branch]
    rcases ha with hl | hr
    · exact (ihl hl).trans (Nat.le_add_right _ _)
    · exact (ihr hr).trans (Nat.le_add_left _ _)

private theorem numBranches_le_sampleSize_sub_one (t : BinaryTreeShape ℕ+) :
    t.numBranches ≤ shapeSampleSize t - 1 := by
  have h := PerfectPhylogeny.numLeaves_le_sampleSize
    (Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid ℕ+) t)
  simp only [PerfectPhylogeny.numLeaves_mk, PerfectPhylogeny.sampleSize_mk] at h
  omega

/-- Explicit finite set of all perfect phylogenies of sample size `s`. -/
def phylogenyFinsetOfSampleSize (s : ℕ) : Finset PerfectPhylogeny :=
  ((BinaryTreeShape.treesOfFuel (pnatListUpTo s) (s - 1)).map
    (Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid ℕ+))).toFinset.filter
    fun P ↦ P.sampleSize = s

/-- Membership characterization for `phylogenyFinsetOfSampleSize`. -/
@[simp]
theorem mem_phylogenyFinsetOfSampleSize {s : ℕ} {P : PerfectPhylogeny} :
    P ∈ phylogenyFinsetOfSampleSize s ↔ P.sampleSize = s := by
  simp only [phylogenyFinsetOfSampleSize, Finset.mem_filter, List.mem_toFinset, List.mem_map,
    and_iff_right_iff_imp]
  intro hPs
  induction P using Quotient.ind with
  | _ t =>
    refine ⟨t, BinaryTreeShape.mem_treesOfFuel (fun a ha ↦ ?_) ?_, rfl⟩
    · rw [← hPs]
      exact mem_pnatListUpTo_of_mem_leafLabels ha
    · rw [← hPs]
      exact numBranches_le_sampleSize_sub_one t

/-- Constructive `Fintype` instance for perfect phylogenies of a fixed sample size `s`. -/
instance instFintypePerfectPhylogenyOfSampleSize (s : ℕ) :
    Fintype {P : PerfectPhylogeny // P.sampleSize = s} :=
  Fintype.subtype (phylogenyFinsetOfSampleSize s) fun _ ↦ mem_phylogenyFinsetOfSampleSize

/-- Constructive `Fintype` instance for constrained subtypes of perfect phylogenies of fixed
sample size `s`. -/
instance instFintypePerfectPhylogenySampleSizeAnd (s : ℕ) (Q : PerfectPhylogeny → Prop)
    [DecidablePred Q] :
    Fintype {P : PerfectPhylogeny // P.sampleSize = s ∧ Q P} :=
  Fintype.ofEquiv {P : {P : PerfectPhylogeny // P.sampleSize = s} // Q P.1}
    { toFun := fun ⟨⟨P, h1⟩, h2⟩ ↦ ⟨P, h1, h2⟩
      invFun := fun ⟨P, h1, h2⟩ ↦ ⟨⟨P, h1⟩, h2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Explicit finite set of all unlabeled binary trees with `n` leaves. -/
def unlabeledTreeFinsetOfNumLeaves (n : ℕ) : Finset UnlabeledTree :=
  ((BinaryTreeShape.treesOfFuel [()] (n - 1)).map
    (Quotient.mk (BinaryTreeShape.sameNonplanarTreeSetoid Unit))).toFinset.filter
    fun T ↦ T.numLeaves = n

/-- Membership characterization for `unlabeledTreeFinsetOfNumLeaves`. -/
@[simp]
theorem mem_unlabeledTreeFinsetOfNumLeaves {n : ℕ} {T : UnlabeledTree} :
    T ∈ unlabeledTreeFinsetOfNumLeaves n ↔ T.numLeaves = n := by
  simp only [unlabeledTreeFinsetOfNumLeaves, Finset.mem_filter, List.mem_toFinset, List.mem_map,
    and_iff_right_iff_imp]
  intro hTn
  induction T using Quotient.ind with
  | _ t =>
    refine ⟨t, BinaryTreeShape.mem_treesOfFuel (fun a _ ↦ by cases a; simp) ?_, rfl⟩
    simp only [UnlabeledTree.numLeaves_mk] at hTn
    omega

/-- Constructive `Fintype` instance for unlabeled binary trees with `n` leaves. -/
instance instFintypeUnlabeledTreeOfNumLeaves (n : ℕ) :
    Fintype {T : UnlabeledTree // T.numLeaves = n} :=
  Fintype.subtype (unlabeledTreeFinsetOfNumLeaves n) fun _ ↦ mem_unlabeledTreeFinsetOfNumLeaves

/-- Predicate characterizing rooted binary unlabeled caterpillar trees with `n ≥ 2` leaves:
generated by the 2-leaf tree and adjoining a single leaf to an existing caterpillar tree. -/
inductive IsCaterpillar : UnlabeledTree → Prop
  | two : IsCaterpillar (unlabeledBranch unlabeledLeaf unlabeledLeaf)
  | succ {T : UnlabeledTree} :
      IsCaterpillar T → IsCaterpillar (unlabeledBranch T unlabeledLeaf)

/-- Every caterpillar unlabeled tree has at least two leaves. -/
theorem two_le_numLeaves_of_isCaterpillar {T : UnlabeledTree} (h : IsCaterpillar T) :
    2 ≤ T.numLeaves := by
  induction h with
  | two => simp
  | succ _ ih => simp; omega

/-- Canonical `n`-leaf unlabeled caterpillar tree (defined for `n ≥ 2`; for `n < 2` defaults to
`unlabeledLeaf`). -/
def caterpillarShape : ℕ → UnlabeledTree
  | 0 => unlabeledLeaf
  | 1 => unlabeledLeaf
  | 2 => unlabeledBranch unlabeledLeaf unlabeledLeaf
  | n + 3 => unlabeledBranch (caterpillarShape (n + 2)) unlabeledLeaf

@[simp]
theorem caterpillarShape_two :
    caterpillarShape 2 = unlabeledBranch unlabeledLeaf unlabeledLeaf :=
  rfl

@[simp]
theorem caterpillarShape_add_three (n : ℕ) :
    caterpillarShape (n + 3) = unlabeledBranch (caterpillarShape (n + 2)) unlabeledLeaf :=
  rfl

/-- Number of leaves of `caterpillarShape n` for `n ≥ 2`. -/
@[simp]
theorem numLeaves_caterpillarShape {n : ℕ} (hn : 2 ≤ n) :
    (caterpillarShape n).numLeaves = n := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => simp
  | k + 3 =>
    have ih := numLeaves_caterpillarShape (n := k + 2) (by omega)
    simp [caterpillarShape_add_three, ih]

/-- `caterpillarShape n` satisfies `IsCaterpillar` for all `n ≥ 2`. -/
theorem isCaterpillar_caterpillarShape {n : ℕ} (hn : 2 ≤ n) :
    IsCaterpillar (caterpillarShape n) := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => exact .two
  | k + 3 => exact .succ (isCaterpillar_caterpillarShape (n := k + 2) (by omega))

/-- Every `IsCaterpillar` tree with `n` leaves equals `caterpillarShape n`. -/
theorem eq_caterpillarShape_of_isCaterpillar {T : UnlabeledTree} (h : IsCaterpillar T) :
    T = caterpillarShape T.numLeaves := by
  induction h with
  | two => simp
  | @succ T hT ih =>
    have h2 := two_le_numLeaves_of_isCaterpillar hT
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
    have hnum : (unlabeledBranch T unlabeledLeaf).numLeaves = k + 3 := by
      simp [hk]
    rw [hnum, caterpillarShape_add_three]
    congr 1
    simpa [hk] using ih

/-- An unlabeled tree satisfies `IsCaterpillar` if and only if it has at least two leaves and
equals `caterpillarShape T.numLeaves`. -/
theorem isCaterpillar_iff_eq_caterpillarShape {T : UnlabeledTree} :
    IsCaterpillar T ↔ 2 ≤ T.numLeaves ∧ T = caterpillarShape T.numLeaves := by
  refine ⟨fun h ↦ ⟨two_le_numLeaves_of_isCaterpillar h, eq_caterpillarShape_of_isCaterpillar h⟩,
    fun ⟨h2, hT⟩ ↦ ?_⟩
  rw [hT]
  exact isCaterpillar_caterpillarShape h2

/-- Decidability of `IsCaterpillar`. -/
instance instDecidablePredIsCaterpillar : DecidablePred IsCaterpillar := fun T ↦
  decidable_of_iff (2 ≤ T.numLeaves ∧ T = caterpillarShape T.numLeaves)
    isCaterpillar_iff_eq_caterpillarShape.symm

/-- `u n`: the number of rooted binary unlabeled trees with `n` leaves (OEIS A001190, with
`u 0 = 0`). -/
def u (n : ℕ) : ℕ :=
  Fintype.card {T : UnlabeledTree // T.numLeaves = n}

/-- Definitional unfolding of `u`. -/
theorem u_def (n : ℕ) : u n = Fintype.card {T : UnlabeledTree // T.numLeaves = n} :=
  rfl

/-- `b s`: the number of rooted binary perfect phylogenies with sample size `s` (OEIS A113822, with
`b 0 = 0`). -/
def b (s : ℕ) : ℕ :=
  Fintype.card {P : PerfectPhylogeny // P.sampleSize = s}

/-- Definitional unfolding of `b`. -/
theorem b_def (s : ℕ) : b s = Fintype.card {P : PerfectPhylogeny // P.sampleSize = s} :=
  rfl

/-- `bLeaf s n`: the number $b_{s,n}$ of rooted binary perfect phylogenies with sample size `s` and
`n` leaves. -/
def bLeaf (s n : ℕ) : ℕ :=
  Fintype.card {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = n}

/-- Definitional unfolding of `bLeaf`. -/
theorem bLeaf_def (s n : ℕ) :
    bLeaf s n = Fintype.card {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = n} :=
  rfl

/-- `gLeaf s n`: the number $g_{s,n}$ of rooted binary perfect phylogenies with sample size `s` and
caterpillar shape with `n` leaves (`n ≥ 2`; `0` for `n < 2`). -/
def gLeaf (s n : ℕ) : ℕ :=
  Fintype.card {P : PerfectPhylogeny //
    P.sampleSize = s ∧ P.numLeaves = n ∧ IsCaterpillar P.shape}

/-- Definitional unfolding of `gLeaf`. -/
theorem gLeaf_def (s n : ℕ) :
    gLeaf s n = Fintype.card {P : PerfectPhylogeny //
      P.sampleSize = s ∧ P.numLeaves = n ∧ IsCaterpillar P.shape} :=
  rfl

/-- `g s`: the total number $g_s$ of rooted binary perfect phylogenies with sample size `s` and any
caterpillar shape. -/
def g (s : ℕ) : ℕ :=
  Fintype.card {P : PerfectPhylogeny // P.sampleSize = s ∧ IsCaterpillar P.shape}

/-- Definitional unfolding of `g`. -/
theorem g_def (s : ℕ) :
    g s = Fintype.card {P : PerfectPhylogeny // P.sampleSize = s ∧ IsCaterpillar P.shape} :=
  rfl

/-- `N s T`: the number $N_{s,T}$ of rooted binary perfect phylogenies with sample size `s` and
specified unlabeled tree shape `T`. -/
def N (s : ℕ) (T : UnlabeledTree) : ℕ :=
  Fintype.card {P : PerfectPhylogeny // P.sampleSize = s ∧ P.shape = T}

/-- Definitional unfolding of `N`. -/
theorem N_def (s : ℕ) (T : UnlabeledTree) :
    N s T = Fintype.card {P : PerfectPhylogeny // P.sampleSize = s ∧ P.shape = T} :=
  rfl

/-! ### 4. Base Cases and Section 2.3 Partition Identities -/

@[simp]
theorem u_zero : u 0 = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun T ↦ ?_⟩
  have h := T.1.numLeaves_pos
  omega

@[simp]
theorem u_one : u 1 = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨unlabeledLeaf, rfl⟩, fun ⟨T, hT⟩ ↦ Subtype.ext ?_⟩
  exact UnlabeledTree.numLeaves_eq_one_iff.mp hT

@[simp]
theorem b_zero : b 0 = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun P ↦ ?_⟩
  have h := P.1.sampleSize_pos
  omega

@[simp]
theorem b_one : b 1 = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨trivialPhylogeny 1, rfl⟩, fun ⟨P, hP⟩ ↦ Subtype.ext ?_⟩
  have hleaves : P.numLeaves = 1 := by
    have h1 := P.numLeaves_pos
    have h2 := P.numLeaves_le_sampleSize
    omega
  obtain ⟨a, rfl⟩ := PerfectPhylogeny.numLeaves_eq_one_iff.mp hleaves
  simp only [PerfectPhylogeny.sampleSize_trivialPhylogeny] at hP
  exact congrArg trivialPhylogeny (PNat.coe_injective hP)

@[simp]
theorem bLeaf_zero_left (n : ℕ) : bLeaf 0 n = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun P ↦ ?_⟩
  have h := P.1.sampleSize_pos
  omega

@[simp]
theorem bLeaf_zero_right (s : ℕ) : bLeaf s 0 = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun P ↦ ?_⟩
  have h := P.1.numLeaves_pos
  omega

/-- When `s < n`, there are zero perfect phylogenies with sample size `s` and `n` leaves. -/
theorem bLeaf_of_lt {s n : ℕ} (h : s < n) : bLeaf s n = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun P ↦ ?_⟩
  have hle := P.1.numLeaves_le_sampleSize
  omega

/-- For any `s ≥ 1`, there is a unique perfect phylogeny with sample size `s` and `1` leaf, namely
`trivialPhylogeny ⟨s, hs⟩`. -/
theorem bLeaf_one_right {s : ℕ} (hs : 1 ≤ s) : bLeaf s 1 = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨trivialPhylogeny ⟨s, hs⟩, ⟨rfl, rfl⟩⟩, fun ⟨P, hsP, hnP⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨a, rfl⟩ := PerfectPhylogeny.numLeaves_eq_one_iff.mp hnP
  simp only [PerfectPhylogeny.sampleSize_trivialPhylogeny] at hsP
  exact congrArg trivialPhylogeny (PNat.coe_injective hsP)

/-- Section 2.3 partition identity: $b_s = \sum_{n=1}^s b_{s,n}$ for every `s ≥ 0`. -/
theorem b_eq_sum_bLeaf (s : ℕ) :
    b s = ∑ n ∈ Finset.Icc 1 s, bLeaf s n := by
  let instF : Fintype {n : ℕ // n ∈ Finset.Icc 1 s} :=
    Fintype.subtype (Finset.Icc 1 s) fun _ ↦ Iff.rfl
  have heq : {P : PerfectPhylogeny // P.sampleSize = s} ≃
      Σ n : {n : ℕ // n ∈ Finset.Icc 1 s},
        {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = n.1} :=
    { toFun := fun ⟨P, hP⟩ ↦
        ⟨⟨P.numLeaves, Finset.mem_Icc.mpr
          ⟨P.numLeaves_pos, hP ▸ P.numLeaves_le_sampleSize⟩⟩, ⟨P, hP, rfl⟩⟩
      invFun := fun ⟨_, ⟨P, hP, _⟩⟩ ↦ ⟨P, hP⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, rfl⟩⟩ ↦ rfl }
  rw [b, Fintype.card_congr heq, Fintype.card_sigma, ← Finset.sum_attach (Finset.Icc 1 s)]
  rfl

/-- Section 2.3 identity: $b_{n,n} = u_n$, since every leaf of an `n`-leaf perfect phylogeny of
sample size `n` must carry multiplicity `1`. -/
theorem bLeaf_self_eq_u (n : ℕ) : bLeaf n n = u n := by
  refine Fintype.card_congr
    { toFun := fun ⟨P, _, hn⟩ ↦ ⟨P.shape, by simpa using hn⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T.toPerfectPhylogeny, ⟨by simp [hT], by simp [hT]⟩⟩
      left_inv := fun ⟨P, hs, hn⟩ ↦ Subtype.ext <|
        shape_injective_of_sampleSize_eq_numLeaves (by simp) (hs.trans hn.symm) (by simp)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (T.shape_toPerfectPhylogeny) }

/-- When `n < 2`, `gLeaf s n = 0`. -/
theorem gLeaf_of_lt_two {s n : ℕ} (hn : n < 2) : gLeaf s n = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun P ↦ ?_⟩
  have h2 := two_le_numLeaves_of_isCaterpillar P.2.2.2
  have hsh := P.1.numLeaves_shape
  omega

/-- When `s < n`, `gLeaf s n = 0`. -/
theorem gLeaf_of_lt {s n : ℕ} (h : s < n) : gLeaf s n = 0 := by
  refine Fintype.card_eq_zero_iff.mpr ⟨fun P ↦ ?_⟩
  have hle := P.1.numLeaves_le_sampleSize
  omega

/-- For `n ≥ 2`, `gLeaf s n` equals `N s (caterpillarShape n)`. -/
theorem gLeaf_eq_N_caterpillarShape {s n : ℕ} (hn : 2 ≤ n) :
    gLeaf s n = N s (caterpillarShape n) := by
  refine Fintype.card_congr
    { toFun := fun ⟨P, hs, hnl, hcat⟩ ↦ ⟨P, ⟨hs, by
        rw [eq_caterpillarShape_of_isCaterpillar hcat, P.numLeaves_shape, hnl]⟩⟩
      invFun := fun ⟨P, hs, hshape⟩ ↦ ⟨P, ⟨hs, by
        rw [← P.numLeaves_shape, hshape, numLeaves_caterpillarShape hn], by
        rw [hshape]; exact isCaterpillar_caterpillarShape hn⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Section 2.3 partition identity: $g_s = \sum_{n=2}^s g_{s,n}$. -/
theorem g_eq_sum_gLeaf (s : ℕ) :
    g s = ∑ n ∈ Finset.Icc 2 s, gLeaf s n := by
  let instF : Fintype {n : ℕ // n ∈ Finset.Icc 2 s} :=
    Fintype.subtype (Finset.Icc 2 s) fun _ ↦ Iff.rfl
  have heq : {P : PerfectPhylogeny // P.sampleSize = s ∧ IsCaterpillar P.shape} ≃
      Σ n : {n : ℕ // n ∈ Finset.Icc 2 s}, {P : PerfectPhylogeny //
        P.sampleSize = s ∧ P.numLeaves = n.1 ∧ IsCaterpillar P.shape} :=
    { toFun := fun ⟨P, hP, hcat⟩ ↦
        ⟨⟨P.numLeaves, Finset.mem_Icc.mpr
          ⟨by rw [← P.numLeaves_shape]; exact two_le_numLeaves_of_isCaterpillar hcat,
            hP ▸ P.numLeaves_le_sampleSize⟩⟩, ⟨P, hP, rfl, hcat⟩⟩
      invFun := fun ⟨_, ⟨P, hP, _, hcat⟩⟩ ↦ ⟨P, hP, hcat⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, rfl, _⟩⟩ ↦ rfl }
  rw [g, Fintype.card_congr heq, Fintype.card_sigma, ← Finset.sum_attach (Finset.Icc 2 s)]
  rfl

/-- Partition of `b s` across all unlabeled tree shapes `T` with `T.numLeaves ≤ s`. -/
theorem b_eq_sum_N (s : ℕ) :
    b s = ∑ n ∈ Finset.Icc 1 s, ∑ T : {T : UnlabeledTree // T.numLeaves = n}, N s T.1 := by
  rw [b_eq_sum_bLeaf]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have heq : {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = n} ≃
      Σ T : {T : UnlabeledTree // T.numLeaves = n},
        {P : PerfectPhylogeny // P.sampleSize = s ∧ P.shape = T.1} :=
    { toFun := fun ⟨P, hs, hn⟩ ↦ ⟨⟨P.shape, by simp [hn]⟩, ⟨P, hs, rfl⟩⟩
      invFun := fun ⟨⟨T, hT⟩, ⟨P, hs, hsh⟩⟩ ↦ ⟨P, hs, by rw [← P.numLeaves_shape, hsh, hT]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, rfl⟩⟩ ↦ rfl }
  rw [bLeaf, Fintype.card_congr heq, Fintype.card_sigma]
  rfl

/-- Every unlabeled tree with `s` leaves embeds into the perfect phylogenies of sample size `s` via
all-1 leaf multiplicities, giving $u_s \le b_s$. -/
theorem u_le_b (s : ℕ) : u s ≤ b s := by
  rw [← bLeaf_self_eq_u s]
  refine Fintype.card_le_of_injective
    (fun x : {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = s} ↦
      (⟨x.1, x.2.1⟩ : {P : PerfectPhylogeny // P.sampleSize = s}))
    fun x₁ x₂ h ↦ Subtype.ext
      ((Subtype.ext_iff (p := fun P : PerfectPhylogeny ↦ P.sampleSize = s)).mp h)

/-- For `s ≥ 2`, $u_s < b_s$ strictly, since `trivialPhylogeny ⟨s, _⟩` has `1 < s` leaves. -/
theorem u_lt_b_of_two_le {s : ℕ} (hs : 2 ≤ s) : u s < b s := by
  rw [← bLeaf_self_eq_u s]
  let triv : ℕ+ := ⟨s, by omega⟩
  refine Fintype.card_lt_of_injective_of_notMem
    (fun x : {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = s} ↦
      (⟨x.1, x.2.1⟩ : {P : PerfectPhylogeny // P.sampleSize = s}))
    (fun x₁ x₂ h ↦ Subtype.ext
      ((Subtype.ext_iff (p := fun P : PerfectPhylogeny ↦ P.sampleSize = s)).mp h))
    (b := (⟨trivialPhylogeny triv, rfl⟩ :
      {P : PerfectPhylogeny // P.sampleSize = s})) ?_
  intro hmem
  rcases hmem with ⟨⟨P, hsP, hnP⟩, hEq⟩
  have hP : P = trivialPhylogeny triv := Subtype.ext_iff.mp hEq
  have h1 : P.numLeaves = 1 := by
    rw [hP]
    rfl
  omega

end Papers.arxiv_2410_14915
