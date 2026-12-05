module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqi Liang, Jesús Pérez-Ríos,
   "Classical Grand Angular Momentum in N-Body Problems", arXiv:2405.05233,
   https://arxiv.org/abs/2405.05233, DOI: https://doi.org/10.1007/s00601-025-01996-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.JacobiTree
public import Papers.arxiv_2405_05233.GrandAngularMomentum

/-!
# Hyperspherical Coordinate Trees and Tree Angular Speed

Hyperspherical coordinate binary trees, Aquilanti hyperangle ranges, global coordinate surjectivity
for left-leaf-aligned trees, the worked six-dimensional $N = 3$ trees (`cascadedSixTree` and
`twoForkSixTree`), and the tree angular speed theorem for
$\dot{\hat{\boldsymbol{\rho}}} \cdot \dot{\hat{\boldsymbol{\rho}}}$ and squared grand angular
momentum $\Lambda^2$ from Zhongqi Liang and Jesús Pérez-Ríos, *Classical Grand Angular Momentum in
N-Body Problems* (`arXiv:2405.05233`, DOI `10.1007/s00601-025-01996-8`).

## Main declarations (in `Papers.arxiv_2405_05233`)

* `IsLeftLeafAligned`, `hypersphericalUnit`,
  `hypersphericalCoord`, `norm_hypersphericalUnit_sq`,
  `norm_hypersphericalUnit`, `hypersphericalUnit_mem_sphere`,
  `norm_hypersphericalCoord`, `norm_hypersphericalCoord_of_nonneg`.
* `sum_subtreeLeaves_hypersphericalCoord_sq`,
  `sum_leftLeaves_hypersphericalCoord_sq`,
  `sum_rightLeaves_hypersphericalCoord_sq`, `leafEuclideanEquivFin`.
* `hyperangleRange`, `surjective_hypersphericalCoord_of_isLeftLeafAligned`,
  `exists_not_surjective_of_not_isLeftLeafAligned`.
* `sphericalForkTree3`, `cascadedSixTree`, `twoForkSixTree`,
  `leafEuclideanEquivFin_hypersphericalCoord_cascadedSixTree`,
  `leafEuclideanEquivFin_hypersphericalCoord_twoForkSixTree`.
* `treeAngularSpeedSq`, `treeAngularSpeedSq_branch`,
  `hypersphericalUnitDeriv`, `hasDerivAt_hypersphericalUnit`,
  `norm_deriv_hypersphericalUnit_sq_of_hasDerivAt`,
  `norm_deriv_hypersphericalUnit_sq`, `grandAngularSq_hypersphericalCoord`,
  `grandAngularSq_cascadedSixTree`, `grandAngularSq_twoForkSixTree`.

## Source correspondence

* `main.tex`:
  - `\label{hpsph}` (lines 275–278): `hypersphericalUnit`, `hypersphericalCoord`,
    `hyperangleRange`, `IsLeftLeafAligned`,
    `surjective_hypersphericalCoord_of_isLeftLeafAligned`.
  - `\label{fig:tree_1}` and Eqs. (18)–(19) (lines 279–408): `sphericalForkTree3`,
    `cascadedSixTree`, `twoForkSixTree`,
    `leafEuclideanEquivFin_hypersphericalCoord_cascadedSixTree`,
    `leafEuclideanEquivFin_hypersphericalCoord_twoForkSixTree`.
  - `\label{thm1}` and $\Lambda^2$ separation (lines 438–523): `treeAngularSpeedSq`,
    `treeAngularSpeedSq_branch`, `treeAngularSpeedSq_branch_leaf_left`,
    `treeAngularSpeedSq_branch_leaf_right`, `hasDerivAt_hypersphericalUnit`,
    `norm_deriv_hypersphericalUnit_sq_of_hasDerivAt`,
    `norm_deriv_hypersphericalUnit_sq`, `grandAngularSq_hypersphericalCoord`,
    `grandAngularSq_cascadedSixTree`, `grandAngularSq_twoForkSixTree`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_05233

open Dynamics BinaryTreeShape

section LeftLeafAligned
variable {α : Type*}

/-- A binary tree shape is left-leaf-aligned if at every internal branch, whenever one child is a
single leaf and the other contains further branches, the single leaf sits on the left. -/
def IsLeftLeafAligned : BinaryTreeShape α → Prop
  | .leaf _ => True
  | .branch l r => ¬ (0 < l.numBranches ∧ r.numBranches = 0) ∧
      IsLeftLeafAligned l ∧ IsLeftLeafAligned r
@[simp] theorem isLeftLeafAligned_leaf (a : α) : IsLeftLeafAligned (.leaf a : BinaryTreeShape α) :=
  trivial
@[simp, grind =] theorem isLeftLeafAligned_branch_iff (l r : BinaryTreeShape α) :
    IsLeftLeafAligned (.branch l r : BinaryTreeShape α) ↔
      ¬ (0 < l.numBranches ∧ r.numBranches = 0) ∧ IsLeftLeafAligned l ∧ IsLeftLeafAligned r :=
  Iff.rfl
/-- Computable decidability of `IsLeftLeafAligned` for arbitrary label types. -/
instance instDecidableIsLeftLeafAligned : (t : BinaryTreeShape α) → Decidable (IsLeftLeafAligned t)
  | .leaf _ => inferInstanceAs (Decidable True)
  | .branch l r =>
    let _ := instDecidableIsLeftLeafAligned l; let _ := instDecidableIsLeftLeafAligned r
    inferInstanceAs (Decidable (¬ (0 < l.numBranches ∧ r.numBranches = 0) ∧
      IsLeftLeafAligned l ∧ IsLeftLeafAligned r))
end LeftLeafAligned

/-! ### 1. Hyperspherical Tree Coordinate Map, Unit-Sphere Norms, and Subtree Partial Norms -/

section TreeCoordinates
variable {α : Type*}

private lemma sum_leafNode_branch {M : Type*} [AddCommMonoid M]
    (l r : BinaryTreeShape α) (f : (BinaryTreeShape.branch l r).LeafNode → M) :
    ∑ ℓ, f ℓ = (∑ i : l.LeafNode, f (.left i)) + ∑ j : r.LeafNode, f (.right j) := by
  rw [← (l.leafEquivSum r).symm.sum_comp, Fintype.sum_sum_type]; rfl
private lemma sum_internalNode_branch {M : Type*} [AddCommMonoid M]
    (l r : BinaryTreeShape α) (g : (BinaryTreeShape.branch l r).InternalNode → M) :
    ∑ v, g v = g .root + (∑ u : l.InternalNode, g (.left u)) +
      ∑ w : r.InternalNode, g (.right w) := by
  rw [← (l.internalEquivUnitSum r).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, add_assoc]; rfl

/-- Assemble hyperangles on `BinaryTreeShape.branch l r` from `.root`, left, and right angles. -/
def branchAngles {l r : BinaryTreeShape α} (θ₀ : ℝ) (γL : l.InternalNode → ℝ)
    (γR : r.InternalNode → ℝ) : (BinaryTreeShape.branch l r).InternalNode → ℝ
  | .root => θ₀ | .left u => γL u | .right w => γR w
section BranchAnglesSimp
variable {l r : BinaryTreeShape α} (θ₀ : ℝ) (γL : l.InternalNode → ℝ) (γR : r.InternalNode → ℝ)
@[simp, grind =] theorem branchAngles_root : branchAngles θ₀ γL γR .root = θ₀ := rfl
@[simp, grind =] theorem branchAngles_left (u : l.InternalNode) :
    branchAngles θ₀ γL γR (.left u) = γL u := rfl
@[simp, grind =] theorem branchAngles_right (w : r.InternalNode) :
    branchAngles θ₀ γL γR (.right w) = γR w := rfl
@[simp, grind =] theorem branchAngles_comp_left : branchAngles θ₀ γL γR ∘ .left = γL := rfl
@[simp, grind =] theorem branchAngles_comp_right : branchAngles θ₀ γL γR ∘ .right = γR := rfl
end BranchAnglesSimp

/-- Unit-sphere direction vector $\hat{\boldsymbol{\rho}}(t, \gamma)$ in
`EuclideanSpace ℝ t.LeafNode` read from a binary hyperspherical tree `t`. -/
noncomputable def hypersphericalUnit (t : BinaryTreeShape α) (γ : t.InternalNode → ℝ) :
    EuclideanSpace ℝ t.LeafNode :=
  WithLp.toLp 2 fun ℓ ↦ (∏ w ∈ t.leafLeftAncestors ℓ, Real.cos (γ w)) *
    (∏ u ∈ t.leafRightAncestors ℓ, Real.sin (γ u))
theorem hypersphericalUnit_def (t : BinaryTreeShape α) (γ : t.InternalNode → ℝ) :
    hypersphericalUnit t γ = WithLp.toLp 2 fun ℓ ↦
      (∏ w ∈ t.leafLeftAncestors ℓ, Real.cos (γ w)) *
        (∏ u ∈ t.leafRightAncestors ℓ, Real.sin (γ u)) := rfl
/-- Hyperspherical coordinate vector $\boldsymbol{\rho}(t, \rho, \gamma) =
\rho \, \hat{\boldsymbol{\rho}}(t, \gamma)$ in `EuclideanSpace ℝ t.LeafNode`. -/
noncomputable def hypersphericalCoord (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) : EuclideanSpace ℝ t.LeafNode := ρ • hypersphericalUnit t γ
theorem hypersphericalCoord_def (t : BinaryTreeShape α) (ρ : ℝ) (γ : t.InternalNode → ℝ) :
    hypersphericalCoord t ρ γ = ρ • hypersphericalUnit t γ := rfl
@[simp, grind =] theorem hypersphericalUnit_apply (t : BinaryTreeShape α)
    (γ : t.InternalNode → ℝ) (ℓ : t.LeafNode) :
    hypersphericalUnit t γ ℓ = (∏ w ∈ t.leafLeftAncestors ℓ, Real.cos (γ w)) *
      (∏ u ∈ t.leafRightAncestors ℓ, Real.sin (γ u)) := rfl
@[simp, grind =] theorem hypersphericalCoord_apply (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) (ℓ : t.LeafNode) :
    hypersphericalCoord t ρ γ ℓ = ρ * ((∏ w ∈ t.leafLeftAncestors ℓ, Real.cos (γ w)) *
      (∏ u ∈ t.leafRightAncestors ℓ, Real.sin (γ u))) := rfl
private lemma hypersphericalCoord_eq_mul_unit (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) (ℓ : t.LeafNode) :
    hypersphericalCoord t ρ γ ℓ = ρ * hypersphericalUnit t γ ℓ := rfl

@[simp high, grind =] theorem hypersphericalUnit_leaf (a : α)
    (γ : (BinaryTreeShape.leaf a).InternalNode → ℝ) :
    hypersphericalUnit (.leaf a) γ .here = 1 := by simp [hypersphericalUnit_apply]
@[simp high, grind =] theorem hypersphericalUnit_branch_left (l r : BinaryTreeShape α)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (i : l.LeafNode) :
    hypersphericalUnit (.branch l r) γ (.left i) =
      Real.cos (γ .root) * hypersphericalUnit l (fun u ↦ γ (.left u)) i := by
  rw [hypersphericalUnit_apply, hypersphericalUnit_apply, BinaryTreeShape.leafLeftAncestors_left,
    BinaryTreeShape.leafRightAncestors_left, Finset.prod_insert (by simp), Finset.prod_map,
    Finset.prod_map, mul_assoc]; rfl
@[simp high, grind =] theorem hypersphericalUnit_branch_right (l r : BinaryTreeShape α)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (j : r.LeafNode) :
    hypersphericalUnit (.branch l r) γ (.right j) =
      Real.sin (γ .root) * hypersphericalUnit r (fun w ↦ γ (.right w)) j := by
  rw [hypersphericalUnit_apply, hypersphericalUnit_apply, BinaryTreeShape.leafLeftAncestors_right,
    BinaryTreeShape.leafRightAncestors_right, Finset.prod_insert (by simp), Finset.prod_map,
    Finset.prod_map]
  change (∏ w ∈ r.leafLeftAncestors j, Real.cos (γ (.right w))) *
      (Real.sin (γ .root) * ∏ u ∈ r.leafRightAncestors j, Real.sin (γ (.right u))) =
    Real.sin (γ .root) * ((∏ w ∈ r.leafLeftAncestors j, Real.cos (γ (.right w))) *
      ∏ u ∈ r.leafRightAncestors j, Real.sin (γ (.right u))); ring
/-- Recursive left-branch factorization of `hypersphericalCoord` on `BinaryTreeShape.branch l r`. -/
theorem hypersphericalCoord_branch_left (l r : BinaryTreeShape α) (ρ : ℝ)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (i : l.LeafNode) :
    hypersphericalCoord (.branch l r) ρ γ (.left i) =
      (ρ * Real.cos (γ .root)) * hypersphericalUnit l (fun u ↦ γ (.left u)) i := by
  rw [hypersphericalCoord_eq_mul_unit, hypersphericalUnit_branch_left, mul_assoc]
/-- Recursive right-branch factorization of `hypersphericalCoord` on
`BinaryTreeShape.branch l r`. -/
theorem hypersphericalCoord_branch_right (l r : BinaryTreeShape α) (ρ : ℝ)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (j : r.LeafNode) :
    hypersphericalCoord (.branch l r) ρ γ (.right j) =
      (ρ * Real.sin (γ .root)) * hypersphericalUnit r (fun w ↦ γ (.right w)) j := by
  rw [hypersphericalCoord_eq_mul_unit, hypersphericalUnit_branch_right, mul_assoc]

private lemma sum_branch_left_sq (l r : BinaryTreeShape α)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (s : Finset l.LeafNode) :
    (∑ i ∈ s, (hypersphericalUnit (.branch l r) γ (.left i)) ^ 2) =
      (Real.cos (γ .root)) ^ 2 * ∑ i ∈ s, (hypersphericalUnit l (fun u ↦ γ (.left u)) i) ^ 2 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hypersphericalUnit_branch_left, mul_pow]
private lemma sum_branch_right_sq (l r : BinaryTreeShape α)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (s : Finset r.LeafNode) :
    (∑ j ∈ s, (hypersphericalUnit (.branch l r) γ (.right j)) ^ 2) =
      (Real.sin (γ .root)) ^ 2 * ∑ j ∈ s, (hypersphericalUnit r (fun w ↦ γ (.right w)) j) ^ 2 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hypersphericalUnit_branch_right, mul_pow]

/-- The squared Euclidean norm of `hypersphericalUnit t γ` equals `1`. -/
@[grind =] theorem norm_hypersphericalUnit_sq (t : BinaryTreeShape α) (γ : t.InternalNode → ℝ) :
    ‖hypersphericalUnit t γ‖ ^ 2 = 1 := by
  induction t with
  | leaf a =>
    rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton]
    have hdef : (default : (BinaryTreeShape.leaf a).LeafNode) = .here := rfl
    rw [hdef, hypersphericalUnit_leaf, one_pow]
  | branch l r ihl ihr =>
    have hL := ihl (fun u ↦ γ (.left u)); have hR := ihr (fun w ↦ γ (.right w))
    rw [EuclideanSpace.real_norm_sq_eq] at hL hR ⊢
    rw [sum_leafNode_branch, sum_branch_left_sq, sum_branch_right_sq, hL, hR, mul_one, mul_one,
      Real.cos_sq_add_sin_sq]
/-- `hypersphericalUnit t γ` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_hypersphericalUnit (t : BinaryTreeShape α) (γ : t.InternalNode → ℝ) :
    ‖hypersphericalUnit t γ‖ = 1 :=
  (sq_eq_one_iff.mp (norm_hypersphericalUnit_sq t γ)).resolve_right
    (by linarith [norm_nonneg (hypersphericalUnit t γ)])
/-- Every `hypersphericalUnit t γ` lies on the unit sphere in `EuclideanSpace ℝ t.LeafNode`. -/
theorem hypersphericalUnit_mem_sphere (t : BinaryTreeShape α) (γ : t.InternalNode → ℝ) :
    hypersphericalUnit t γ ∈ Metric.sphere (0 : EuclideanSpace ℝ t.LeafNode) 1 := by simp
/-- The Euclidean norm of `hypersphericalCoord t ρ γ` equals `|ρ|`. -/
@[simp, grind =] theorem norm_hypersphericalCoord (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) : ‖hypersphericalCoord t ρ γ‖ = |ρ| := by
  rw [hypersphericalCoord_def, norm_smul, Real.norm_eq_abs, norm_hypersphericalUnit, mul_one]
/-- When `0 ≤ ρ`, the Euclidean norm of `hypersphericalCoord t ρ γ` recovers `ρ`. -/
theorem norm_hypersphericalCoord_of_nonneg (t : BinaryTreeShape α) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (γ : t.InternalNode → ℝ) : ‖hypersphericalCoord t ρ γ‖ = ρ := by
  rw [norm_hypersphericalCoord, abs_of_nonneg hρ]

private lemma prod_ancestors_left (l r : BinaryTreeShape α)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (u : l.InternalNode) :
    (∏ u' ∈ (BinaryTreeShape.branch l r).nodeRightAncestors (.left u), (Real.sin (γ u')) ^ 2) *
      (∏ w' ∈ (BinaryTreeShape.branch l r).nodeLeftAncestors (.left u), (Real.cos (γ w')) ^ 2) =
      (Real.cos (γ .root)) ^ 2 *
        ((∏ u' ∈ l.nodeRightAncestors u, (Real.sin (γ (.left u'))) ^ 2) *
          (∏ w' ∈ l.nodeLeftAncestors u, (Real.cos (γ (.left w'))) ^ 2)) := by
  rw [BinaryTreeShape.nodeRightAncestors_left, BinaryTreeShape.nodeLeftAncestors_left,
    Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map]
  dsimp only [Function.Embedding.coeFn_mk]; ring
private lemma prod_ancestors_right (l r : BinaryTreeShape α)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (w : r.InternalNode) :
    (∏ u' ∈ (BinaryTreeShape.branch l r).nodeRightAncestors (.right w), (Real.sin (γ u')) ^ 2) *
      (∏ w' ∈ (BinaryTreeShape.branch l r).nodeLeftAncestors (.right w), (Real.cos (γ w')) ^ 2) =
      (Real.sin (γ .root)) ^ 2 *
        ((∏ u' ∈ r.nodeRightAncestors w, (Real.sin (γ (.right u'))) ^ 2) *
          (∏ w' ∈ r.nodeLeftAncestors w, (Real.cos (γ (.right w'))) ^ 2)) := by
  rw [BinaryTreeShape.nodeRightAncestors_right, BinaryTreeShape.nodeLeftAncestors_right,
    Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map]
  dsimp only [Function.Embedding.coeFn_mk]; ring

/-- Sum of squared unit-sphere coordinates over `t.leftLeaves v`. -/
theorem sum_leftLeaves_hypersphericalUnit_sq (t : BinaryTreeShape α)
    (γ : t.InternalNode → ℝ) (v : t.InternalNode) :
    ∑ ℓ ∈ t.leftLeaves v, (hypersphericalUnit t γ ℓ) ^ 2 =
      (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) * (Real.cos (γ v)) ^ 2 := by
  induction t with | leaf _ => exact isEmptyElim v | branch l r ihl ihr => cases v with
  | root =>
    have hL := (EuclideanSpace.real_norm_sq_eq _).symm.trans
      (norm_hypersphericalUnit_sq l (fun u ↦ γ (.left u)))
    rw [BinaryTreeShape.leftLeaves_root, BinaryTreeShape.nodeRightAncestors_root,
      BinaryTreeShape.nodeLeftAncestors_root, Finset.prod_empty, Finset.prod_empty, Finset.sum_map]
    change ∑ i : l.LeafNode, (hypersphericalUnit (.branch l r) γ (.left i)) ^ 2 = _
    rw [sum_branch_left_sq, hL]; ring
  | left u =>
    rw [BinaryTreeShape.leftLeaves_left, prod_ancestors_left, Finset.sum_map]
    change ∑ i ∈ l.leftLeaves u, (hypersphericalUnit (.branch l r) γ (.left i)) ^ 2 = _
    rw [sum_branch_left_sq, ihl (fun u' ↦ γ (.left u')) u]; ring
  | right w =>
    rw [BinaryTreeShape.leftLeaves_right, prod_ancestors_right, Finset.sum_map]
    change ∑ j ∈ r.leftLeaves w, (hypersphericalUnit (.branch l r) γ (.right j)) ^ 2 = _
    rw [sum_branch_right_sq, ihr (fun w' ↦ γ (.right w')) w]; ring
/-- Sum of squared unit-sphere coordinates over `t.rightLeaves v`. -/
theorem sum_rightLeaves_hypersphericalUnit_sq (t : BinaryTreeShape α)
    (γ : t.InternalNode → ℝ) (v : t.InternalNode) :
    ∑ ℓ ∈ t.rightLeaves v, (hypersphericalUnit t γ ℓ) ^ 2 =
      (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) * (Real.sin (γ v)) ^ 2 := by
  induction t with | leaf _ => exact isEmptyElim v | branch l r ihl ihr => cases v with
  | root =>
    have hR := (EuclideanSpace.real_norm_sq_eq _).symm.trans
      (norm_hypersphericalUnit_sq r (fun w ↦ γ (.right w)))
    rw [BinaryTreeShape.rightLeaves_root, BinaryTreeShape.nodeRightAncestors_root,
      BinaryTreeShape.nodeLeftAncestors_root, Finset.prod_empty, Finset.prod_empty, Finset.sum_map]
    change ∑ j : r.LeafNode, (hypersphericalUnit (.branch l r) γ (.right j)) ^ 2 = _
    rw [sum_branch_right_sq, hR]; ring
  | left u =>
    rw [BinaryTreeShape.rightLeaves_left, prod_ancestors_left, Finset.sum_map]
    change ∑ i ∈ l.rightLeaves u, (hypersphericalUnit (.branch l r) γ (.left i)) ^ 2 = _
    rw [sum_branch_left_sq, ihl (fun u' ↦ γ (.left u')) u]; ring
  | right w =>
    rw [BinaryTreeShape.rightLeaves_right, prod_ancestors_right, Finset.sum_map]
    change ∑ j ∈ r.rightLeaves w, (hypersphericalUnit (.branch l r) γ (.right j)) ^ 2 = _
    rw [sum_branch_right_sq, ihr (fun w' ↦ γ (.right w')) w]; ring
/-- Sum of squared unit-sphere coordinates over `t.subtreeLeaves v`. -/
theorem sum_subtreeLeaves_hypersphericalUnit_sq (t : BinaryTreeShape α)
    (γ : t.InternalNode → ℝ) (v : t.InternalNode) :
    ∑ ℓ ∈ t.subtreeLeaves v, (hypersphericalUnit t γ ℓ) ^ 2 =
      (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) := by
  rw [t.subtreeLeaves_def, Finset.sum_union (t.disjoint_leftLeaves_rightLeaves v),
    sum_leftLeaves_hypersphericalUnit_sq, sum_rightLeaves_hypersphericalUnit_sq]
  linear_combination (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
    (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) * Real.cos_sq_add_sin_sq (γ v)

private lemma sum_hypersphericalCoord_sq_eq (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) (s : Finset t.LeafNode) :
    (∑ ℓ ∈ s, (hypersphericalCoord t ρ γ ℓ) ^ 2) =
      ρ ^ 2 * ∑ ℓ ∈ s, (hypersphericalUnit t γ ℓ) ^ 2 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [hypersphericalCoord_eq_mul_unit, mul_pow]
/-- Partial norm-squared of `hypersphericalCoord t ρ γ` over `t.subtreeLeaves v`. -/
theorem sum_subtreeLeaves_hypersphericalCoord_sq (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) (v : t.InternalNode) :
    ∑ ℓ ∈ t.subtreeLeaves v, (hypersphericalCoord t ρ γ ℓ) ^ 2 =
      ρ ^ 2 * (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) := by
  rw [sum_hypersphericalCoord_sq_eq, sum_subtreeLeaves_hypersphericalUnit_sq, mul_assoc]
/-- Partial norm-squared of `hypersphericalCoord t ρ γ` over `t.leftLeaves v`. -/
theorem sum_leftLeaves_hypersphericalCoord_sq (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) (v : t.InternalNode) :
    ∑ ℓ ∈ t.leftLeaves v, (hypersphericalCoord t ρ γ ℓ) ^ 2 =
      ρ ^ 2 * (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) * (Real.cos (γ v)) ^ 2 := by
  rw [sum_hypersphericalCoord_sq_eq, sum_leftLeaves_hypersphericalUnit_sq]; ring
/-- Partial norm-squared of `hypersphericalCoord t ρ γ` over `t.rightLeaves v`. -/
theorem sum_rightLeaves_hypersphericalCoord_sq (t : BinaryTreeShape α) (ρ : ℝ)
    (γ : t.InternalNode → ℝ) (v : t.InternalNode) :
    ∑ ℓ ∈ t.rightLeaves v, (hypersphericalCoord t ρ γ ℓ) ^ 2 =
      ρ ^ 2 * (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) * (Real.sin (γ v)) ^ 2 := by
  rw [sum_hypersphericalCoord_sq_eq, sum_rightLeaves_hypersphericalUnit_sq]; ring

/-- Canonical linear isometric equivalence `EuclideanSpace ℝ t.LeafNode ≃ₗᵢ[ℝ] EuclideanSpace ℝ
(Fin N)` for a duplicate-free tree `t : BinaryTreeShape (Fin N)` covering `Fin N`. -/
noncomputable def leafEuclideanEquivFin {N : ℕ} {t : BinaryTreeShape (Fin N)}
    (hd : t.leafLabels.Nodup) (hmem : ∀ i : Fin N, i ∈ t.leafLabels) :
    EuclideanSpace ℝ t.LeafNode ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (t.leafEquivFin hd hmem)
@[simp, grind =] theorem leafEuclideanEquivFin_apply_leafLabel {N : ℕ}
    {t : BinaryTreeShape (Fin N)} (hd : t.leafLabels.Nodup)
    (hmem : ∀ i : Fin N, i ∈ t.leafLabels) (x : EuclideanSpace ℝ t.LeafNode) (ℓ : t.LeafNode) :
    leafEuclideanEquivFin hd hmem x (t.leafLabel ℓ) = x ℓ := by
  simp only [leafEuclideanEquivFin, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]
  exact congrArg x.ofLp ((t.leafEquivFin hd hmem).symm_apply_eq.mpr rfl)
private lemma leafEuclideanEquivFin_eq_of_forall {N : ℕ} {t : BinaryTreeShape (Fin N)}
    (hd : t.leafLabels.Nodup) (hmem : ∀ i : Fin N, i ∈ t.leafLabels)
    (x : EuclideanSpace ℝ t.LeafNode) (y : EuclideanSpace ℝ (Fin N))
    (h : ∀ ℓ : t.LeafNode, x ℓ = y (t.leafLabel ℓ)) : leafEuclideanEquivFin hd hmem x = y := by
  apply (leafEuclideanEquivFin hd hmem).symm.injective; ext ℓ
  rw [LinearIsometryEquiv.symm_apply_apply, h ℓ,
    ← leafEuclideanEquivFin_apply_leafLabel hd hmem ((leafEuclideanEquivFin hd hmem).symm y) ℓ,
    LinearIsometryEquiv.apply_symm_apply]
end TreeCoordinates

/-! ### 2. Aquilanti Hyperangle Ranges and Coordinate Surjectivity -/

section HyperangleSurjectivity
variable {α : Type*}

/-- Aquilanti hyperangle interval assigned to internal vertex `v : t.InternalNode`:
`[0, 2π)` if neither branch has further internal nodes, `[0, π / 2]` if both branches have further
internal nodes, and `[0, π]` otherwise. -/
noncomputable def hyperangleRange (t : BinaryTreeShape α) (v : t.InternalNode) : Set ℝ :=
  if (t.leftSubtree v).numBranches = 0 ∧ (t.rightSubtree v).numBranches = 0 then
    Set.Ico 0 (2 * Real.pi)
  else if 0 < (t.leftSubtree v).numBranches ∧ 0 < (t.rightSubtree v).numBranches then
    Set.Icc 0 (Real.pi / 2)
  else Set.Icc 0 Real.pi
theorem hyperangleRange_def (t : BinaryTreeShape α) (v : t.InternalNode) : hyperangleRange t v =
    if (t.leftSubtree v).numBranches = 0 ∧ (t.rightSubtree v).numBranches = 0 then
      Set.Ico 0 (2 * Real.pi)
    else if 0 < (t.leftSubtree v).numBranches ∧ 0 < (t.rightSubtree v).numBranches then
      Set.Icc 0 (Real.pi / 2)
    else Set.Icc 0 Real.pi := rfl
@[simp, grind =] theorem hyperangleRange_branch_left (l r : BinaryTreeShape α)
    (u : l.InternalNode) : hyperangleRange (.branch l r) (.left u) = hyperangleRange l u := rfl
@[simp, grind =] theorem hyperangleRange_branch_right (l r : BinaryTreeShape α)
    (w : r.InternalNode) : hyperangleRange (.branch l r) (.right w) = hyperangleRange r w := rfl
/-- When both child subtrees of `v` have zero internal branches, `hyperangleRange t v = [0, 2π)`. -/
theorem hyperangleRange_of_both_zero {t : BinaryTreeShape α} {v : t.InternalNode}
    (hL : (t.leftSubtree v).numBranches = 0) (hR : (t.rightSubtree v).numBranches = 0) :
    hyperangleRange t v = Set.Ico 0 (2 * Real.pi) := by simp [hyperangleRange_def, hL, hR]
@[simp, grind =] theorem hyperangleRange_cherry_root (a b : α) :
    hyperangleRange (.branch (.leaf a) (.leaf b)) .root = Set.Ico 0 (2 * Real.pi) := by
  simp [hyperangleRange_def]
/-- When both child subtrees of `v` contain internal branches,
`hyperangleRange t v = [0, π / 2]`. -/
theorem hyperangleRange_of_both_pos {t : BinaryTreeShape α} {v : t.InternalNode}
    (hL : 0 < (t.leftSubtree v).numBranches) (hR : 0 < (t.rightSubtree v).numBranches) :
    hyperangleRange t v = Set.Icc 0 (Real.pi / 2) := by
  simp [hyperangleRange_def, hL, hR, hL.ne']
/-- When the left child of `v` is a leaf and the right child branches,
`hyperangleRange t v = [0, π]`. -/
theorem hyperangleRange_of_left_zero_right_pos {t : BinaryTreeShape α} {v : t.InternalNode}
    (hL : (t.leftSubtree v).numBranches = 0) (hR : 0 < (t.rightSubtree v).numBranches) :
    hyperangleRange t v = Set.Icc 0 Real.pi := by simp [hyperangleRange_def, hL, hR.ne']
/-- When the left child of `v` branches and the right child is a leaf,
`hyperangleRange t v = [0, π]`. -/
theorem hyperangleRange_of_left_pos_right_zero {t : BinaryTreeShape α} {v : t.InternalNode}
    (hL : 0 < (t.leftSubtree v).numBranches) (hR : (t.rightSubtree v).numBranches = 0) :
    hyperangleRange t v = Set.Icc 0 Real.pi := by simp [hyperangleRange_def, hL.ne', hR]

private lemma arccos_polar_dichotomy (a b : ℝ) :
    (a = 0 ∧ b = 0) ∨ ∃ ρ > 0, -1 ≤ a / ρ ∧ a / ρ ≤ 1 ∧
      ρ * Real.cos (Real.arccos (a / ρ)) = a ∧ ρ * Real.sin (Real.arccos (a / ρ)) = |b| := by
  set ρ := √(a ^ 2 + b ^ 2)
  have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hρ0 : ρ = 0
  · rw [hρ0, zero_pow two_ne_zero] at hρ_sq
    exact Or.inl ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])⟩
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ0)
    have habs_a : |a| ≤ ρ := by
      rw [← sq_le_sq₀ (abs_nonneg a) hρ_pos.le, sq_abs, hρ_sq]; linarith [sq_nonneg b]
    have hlo : -1 ≤ a / ρ := (le_div_iff₀ hρ_pos).mpr (by linarith [neg_abs_le a])
    have hhi : a / ρ ≤ 1 := (div_le_iff₀ hρ_pos).mpr (by linarith [le_abs_self a])
    have hcos : ρ * Real.cos (Real.arccos (a / ρ)) = a := by
      rw [Real.cos_arccos hlo hhi, mul_div_cancel₀ a hρ0]
    have hsin : ρ * Real.sin (Real.arccos (a / ρ)) = |b| := by
      rw [Real.sin_arccos, ← Real.sqrt_sq hρ_pos.le, ← Real.sqrt_mul (sq_nonneg ρ),
        Real.sqrt_sq hρ_pos.le]
      have halg : ρ ^ 2 * (1 - (a / ρ) ^ 2) = b ^ 2 := by field_simp [hρ0]; linarith [hρ_sq]
      rw [halg, Real.sqrt_sq_eq_abs]
    exact Or.inr ⟨ρ, hρ_pos, hlo, hhi, hcos, hsin⟩
private lemma exists_mem_Ico_two_pi_cos_sin (a b : ℝ) :
    ∃ ρ ≥ 0, ∃ θ ∈ Set.Ico 0 (2 * Real.pi), ρ * Real.cos θ = a ∧ ρ * Real.sin θ = b := by
  rcases arccos_polar_dichotomy a b with ⟨rfl, rfl⟩ | ⟨ρ, hρ, _, _, hcos, hsin⟩
  · exact ⟨0, le_rfl, 0, ⟨le_rfl, by positivity⟩, by simp, by simp⟩
  · set α := Real.arccos (a / ρ)
    by_cases hb : 0 ≤ b
    · refine ⟨ρ, hρ.le, α, ⟨Real.arccos_nonneg _, ?_⟩, hcos, by rwa [abs_of_nonneg hb] at hsin⟩
      linarith [Real.arccos_le_pi (a / ρ), Real.pi_pos]
    · push Not at hb
      have hα_pos : 0 < α := lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 ↦ by
        have hsin0 : ρ * Real.sin α = 0 := by rw [← h0, Real.sin_zero, mul_zero]
        rw [hsin, abs_of_neg hb] at hsin0; linarith
      refine ⟨ρ, hρ.le, 2 * Real.pi - α, ⟨by linarith [Real.arccos_le_pi (a / ρ)], by linarith⟩,
        ?_, ?_⟩
      · rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
        exact hcos
      · rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg,
          mul_neg, hsin, abs_of_neg hb, neg_neg]
private lemma exists_mem_Icc_pi_cos_sin {a b : ℝ} (hb : 0 ≤ b) :
    ∃ ρ ≥ 0, ∃ θ ∈ Set.Icc 0 Real.pi, ρ * Real.cos θ = a ∧ ρ * Real.sin θ = b := by
  rcases arccos_polar_dichotomy a b with ⟨rfl, rfl⟩ | ⟨ρ, hρ, _, _, hcos, hsin⟩
  · exact ⟨0, le_rfl, 0, ⟨le_rfl, Real.pi_nonneg⟩, by simp, by simp⟩
  · exact ⟨ρ, hρ.le, Real.arccos (a / ρ), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, hcos,
      by rwa [abs_of_nonneg hb] at hsin⟩
private lemma exists_mem_Icc_pi_div_two_cos_sin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ρ ≥ 0, ∃ θ ∈ Set.Icc 0 (Real.pi / 2), ρ * Real.cos θ = a ∧ ρ * Real.sin θ = b := by
  rcases arccos_polar_dichotomy a b with ⟨rfl, rfl⟩ | ⟨ρ, hρ, _, _, hcos, hsin⟩
  · exact ⟨0, le_rfl, 0, ⟨le_rfl, by positivity⟩, by simp, by simp⟩
  · exact ⟨ρ, hρ.le, Real.arccos (a / ρ),
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (div_nonneg ha hρ.le)⟩, hcos,
      by rwa [abs_of_nonneg hb] at hsin⟩

private lemma branchAngles_mem_hyperangleRange {l r : BinaryTreeShape α} {θ₀ : ℝ}
    {γL : l.InternalNode → ℝ} {γR : r.InternalNode → ℝ}
    (h₀ : θ₀ ∈ hyperangleRange (.branch l r) .root) (hL : ∀ u, γL u ∈ hyperangleRange l u)
    (hR : ∀ w, γR w ∈ hyperangleRange r w) (v : (BinaryTreeShape.branch l r).InternalNode) :
    branchAngles θ₀ γL γR v ∈ hyperangleRange (.branch l r) v := by
  cases v with | root => exact h₀ | left u => exact hL u | right w => exact hR w
private lemma hypersphericalCoord_branchAngles_eq {l r : BinaryTreeShape α} {ρ θ₀ : ℝ}
    {γL : l.InternalNode → ℝ} {γR : r.InternalNode → ℝ}
    {x : EuclideanSpace ℝ (BinaryTreeShape.branch l r).LeafNode}
    (hL : ∀ i : l.LeafNode, (ρ * Real.cos θ₀) * hypersphericalUnit l γL i = x (.left i))
    (hR : ∀ j : r.LeafNode, (ρ * Real.sin θ₀) * hypersphericalUnit r γR j = x (.right j)) :
    hypersphericalCoord (.branch l r) ρ (branchAngles θ₀ γL γR) = x := by
  ext ℓ; cases ℓ with
  | left i => rw [hypersphericalCoord_branch_left, branchAngles_root]; exact hL i
  | right j => rw [hypersphericalCoord_branch_right, branchAngles_root]; exact hR j

/-- **Global surjectivity of hyperspherical tree coordinates**: for any left-leaf-aligned binary
tree `t : BinaryTreeShape α` with `0 < t.numBranches`, every `x : EuclideanSpace ℝ t.LeafNode` is
realized as `hypersphericalCoord t ρ γ` for some `ρ ≥ 0` and `γ` in `hyperangleRange t`. -/
theorem surjective_hypersphericalCoord_of_isLeftLeafAligned {t : BinaryTreeShape α}
    (ht : IsLeftLeafAligned t) (hb : 0 < t.numBranches) (x : EuclideanSpace ℝ t.LeafNode) :
    ∃ ρ ≥ 0, ∃ γ : t.InternalNode → ℝ,
      (∀ v, γ v ∈ hyperangleRange t v) ∧ hypersphericalCoord t ρ γ = x := by
  induction t with | leaf a => simp at hb | branch l r ihl ihr =>
    rcases (isLeftLeafAligned_branch_iff l r).mp ht with ⟨hno_bad, hl_al, hr_al⟩
    by_cases hL : l.numBranches = 0
    · rcases (BinaryTreeShape.numBranches_eq_zero_iff l).mp hL with ⟨a, rfl⟩
      by_cases hR : r.numBranches = 0
      · rcases (BinaryTreeShape.numBranches_eq_zero_iff r).mp hR with ⟨b, rfl⟩
        obtain ⟨ρ, hρ, θ₀, hθ₀, hcos, hsin⟩ :=
          exists_mem_Ico_two_pi_cos_sin (x (.left .here)) (x (.right .here))
        exact ⟨ρ, hρ, branchAngles θ₀ isEmptyElim isEmptyElim,
          branchAngles_mem_hyperangleRange (by simpa using hθ₀) isEmptyElim isEmptyElim,
          hypersphericalCoord_branchAngles_eq
            (fun | .here => by rw [hypersphericalUnit_leaf, mul_one, hcos])
            (fun | .here => by rw [hypersphericalUnit_leaf, mul_one, hsin])⟩
      · have hR_pos := Nat.pos_of_ne_zero hR
        obtain ⟨ρR, hρR, γR, hγR, hxR⟩ := ihr hr_al hR_pos (WithLp.toLp 2 fun j ↦ x (.right j))
        obtain ⟨ρ, hρ, θ₀, hθ₀, hcos, hsin⟩ := exists_mem_Icc_pi_cos_sin (a := x (.left .here)) hρR
        exact ⟨ρ, hρ, branchAngles θ₀ isEmptyElim γR, branchAngles_mem_hyperangleRange
          (by rwa [hyperangleRange_of_left_zero_right_pos (by simp) (by simpa using hR_pos)])
          isEmptyElim hγR, hypersphericalCoord_branchAngles_eq
            (fun | .here => by rw [hypersphericalUnit_leaf, mul_one, hcos])
            (fun j ↦ by rw [hsin]; exact congr_fun (congrArg WithLp.ofLp hxR) j)⟩
    · have hL_pos := Nat.pos_of_ne_zero hL
      have hR_pos := Nat.pos_of_ne_zero fun hR0 ↦ hno_bad ⟨hL_pos, hR0⟩
      obtain ⟨ρL, hρL, γL, hγL, hxL⟩ := ihl hl_al hL_pos (WithLp.toLp 2 fun i ↦ x (.left i))
      obtain ⟨ρR, hρR, γR, hγR, hxR⟩ := ihr hr_al hR_pos (WithLp.toLp 2 fun j ↦ x (.right j))
      obtain ⟨ρ, hρ, θ₀, hθ₀, hcos, hsin⟩ := exists_mem_Icc_pi_div_two_cos_sin hρL hρR
      exact ⟨ρ, hρ, branchAngles θ₀ γL γR, branchAngles_mem_hyperangleRange
        (by rwa [hyperangleRange_of_both_pos (by simpa using hL_pos) (by simpa using hR_pos)])
        hγL hγR, hypersphericalCoord_branchAngles_eq
          (fun i ↦ by rw [hcos]; exact congr_fun (congrArg WithLp.ofLp hxL) i)
          (fun j ↦ by rw [hsin]; exact congr_fun (congrArg WithLp.ofLp hxR) j)⟩

/-- Sharpness of `IsLeftLeafAligned`: on the misaligned 3-leaf tree
`.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)`, no negative right-leaf coordinate is realized. -/
theorem exists_not_surjective_of_not_isLeftLeafAligned :
    ∃ (t : BinaryTreeShape (Fin 3)) (x : EuclideanSpace ℝ t.LeafNode),
      0 < t.numBranches ∧ ¬ IsLeftLeafAligned t ∧
      ¬ ∃ ρ ≥ 0, ∃ γ : t.InternalNode → ℝ,
        (∀ v, γ v ∈ hyperangleRange t v) ∧ hypersphericalCoord t ρ γ = x := by
  let t : BinaryTreeShape (Fin 3) := .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)
  refine ⟨t, WithLp.toLp 2 fun _ ↦ -1, by decide, by decide, ?_⟩
  rintro ⟨ρ, hρ, γ, hγ, hx⟩
  have hrange : hyperangleRange t .root = Set.Icc 0 Real.pi :=
    hyperangleRange_of_left_pos_right_zero (by decide) (by decide)
  have hsin : 0 ≤ Real.sin (γ .root) := Real.sin_nonneg_of_mem_Icc (hrange ▸ hγ .root)
  have hval : hypersphericalCoord t ρ γ (.right .here) = -1 :=
    congr_fun (congrArg WithLp.ofLp hx) (.right .here)
  rw [hypersphericalCoord_branch_right, hypersphericalUnit_leaf, mul_one] at hval
  linarith [mul_nonneg hρ hsin]
end HyperangleSurjectivity

/-! ### 3. Worked $N = 3$ Hyperspherical Trees (`sphericalForkTree3`, `cascadedSixTree`,
`twoForkSixTree`) -/

section WorkedThreeBodyTrees

/-- Three-leaf spherical fork `.branch (.leaf z) (.branch (.leaf x) (.leaf y))` for 3D spherical
coordinates: left leaf `z` gets `cos θ` and right cherry `(x, y)` gets
`(sin θ cos φ, sin θ sin φ)`. -/
abbrev sphericalForkTree3 {α : Type*} (z x y : α) : BinaryTreeShape α :=
  .branch (.leaf z) (.branch (.leaf x) (.leaf y))
theorem sphericalForkTree3_def {α : Type*} (z x y : α) :
    sphericalForkTree3 z x y = .branch (.leaf z) (.branch (.leaf x) (.leaf y)) := rfl
/-- Every 3D spherical fork is left-leaf-aligned. -/
theorem isLeftLeafAligned_sphericalForkTree3 {α : Type*} (z x y : α) :
    IsLeftLeafAligned (sphericalForkTree3 z x y) := by simp
/-- Hyperangle assignment on `sphericalForkTree3 z x y` with colatitude `θ` and azimuth `φ`. -/
def sphericalForkAngles {α : Type*} {z x y : α} (θ φ : ℝ) :
    (sphericalForkTree3 z x y).InternalNode → ℝ :=
  branchAngles θ isEmptyElim (branchAngles φ isEmptyElim isEmptyElim)
@[simp, grind =] theorem sphericalForkAngles_root {α : Type*} {z x y : α} (θ φ : ℝ) :
    sphericalForkAngles (z := z) (x := x) (y := y) θ φ .root = θ := rfl
@[simp, grind =] theorem sphericalForkAngles_right_root {α : Type*} {z x y : α} (θ φ : ℝ) :
    sphericalForkAngles (z := z) (x := x) (y := y) θ φ (.right .root) = φ := rfl
/-- Componentwise evaluation of `hypersphericalCoord` on `sphericalForkTree3 z x y`. -/
theorem hypersphericalCoord_sphericalForkTree3 {α : Type*} (z x y : α) (ρ : ℝ)
    (γ : (sphericalForkTree3 z x y).InternalNode → ℝ) :
    hypersphericalCoord (sphericalForkTree3 z x y) ρ γ (.left .here) =
        ρ * Real.cos (γ .root) ∧
      hypersphericalCoord (sphericalForkTree3 z x y) ρ γ (.right (.left .here)) =
        ρ * Real.sin (γ .root) * Real.cos (γ (.right .root)) ∧
      hypersphericalCoord (sphericalForkTree3 z x y) ρ γ (.right (.right .here)) =
        ρ * Real.sin (γ .root) * Real.sin (γ (.right .root)) :=
  ⟨by rw [hypersphericalCoord_branch_left, hypersphericalUnit_leaf, mul_one],
   by rw [hypersphericalCoord_branch_right, hypersphericalUnit_branch_left,
        hypersphericalUnit_leaf, mul_one, mul_assoc],
   by rw [hypersphericalCoord_branch_right, hypersphericalUnit_branch_right,
        hypersphericalUnit_leaf, mul_one, mul_assoc]⟩

/-- Six-leaf cascaded spherical tree on `Fin 6` joining single leaves `5, 4, 3, 2` on the left to
cherry `(1, 0)`. -/
abbrev cascadedSixTree : BinaryTreeShape (Fin 6) :=
  .branch (.leaf 5) (.branch (.leaf 4) (.branch (.leaf 3) (.branch (.leaf 2)
    (.branch (.leaf 1) (.leaf 0)))))
theorem cascadedSixTree_def : cascadedSixTree = .branch (.leaf 5) (.branch (.leaf 4)
    (.branch (.leaf 3) (.branch (.leaf 2) (.branch (.leaf 1) (.leaf 0))))) := rfl
/-- `cascadedSixTree` is left-leaf-aligned. -/
theorem isLeftLeafAligned_cascadedSixTree : IsLeftLeafAligned cascadedSixTree := by decide
/-- Duplicate-freeness of the leaf labels of `cascadedSixTree`. -/
theorem cascadedSixTree_nodup : cascadedSixTree.leafLabels.Nodup := by decide
/-- Every element of `Fin 6` appears in `cascadedSixTree.leafLabels`. -/
theorem cascadedSixTree_mem (i : Fin 6) : i ∈ cascadedSixTree.leafLabels := by
  fin_cases i <;> decide
/-- Hyperangles on `cascadedSixTree` placing `γ₅` at the root down to `γ₁` at cherry `(1, 0)`. -/
def cascadedSixAngles (γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ) : cascadedSixTree.InternalNode → ℝ :=
  branchAngles γ₅ isEmptyElim (branchAngles γ₄ isEmptyElim
    (branchAngles γ₃ isEmptyElim (branchAngles γ₂ isEmptyElim
      (branchAngles γ₁ isEmptyElim isEmptyElim))))
/-- Six-component evaluation of `hypersphericalCoord cascadedSixTree` in
`EuclideanSpace ℝ (Fin 6)`. -/
theorem leafEuclideanEquivFin_hypersphericalCoord_cascadedSixTree (ρ γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ) :
    leafEuclideanEquivFin cascadedSixTree_nodup cascadedSixTree_mem
        (hypersphericalCoord cascadedSixTree ρ (cascadedSixAngles γ₁ γ₂ γ₃ γ₄ γ₅)) =
      (!₂[ρ * Real.sin γ₁ * Real.sin γ₂ * Real.sin γ₃ * Real.sin γ₄ * Real.sin γ₅,
          ρ * Real.cos γ₁ * Real.sin γ₂ * Real.sin γ₃ * Real.sin γ₄ * Real.sin γ₅,
          ρ * Real.cos γ₂ * Real.sin γ₃ * Real.sin γ₄ * Real.sin γ₅,
          ρ * Real.cos γ₃ * Real.sin γ₄ * Real.sin γ₅,
          ρ * Real.cos γ₄ * Real.sin γ₅, ρ * Real.cos γ₅] : EuclideanSpace ℝ (Fin 6)) := by
  refine leafEuclideanEquivFin_eq_of_forall _ _ _ _ fun ℓ ↦ ?_
  rcases ℓ with _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
    (simp only [cascadedSixAngles, hypersphericalCoord_eq_mul_unit,
      hypersphericalUnit_branch_right, hypersphericalUnit_branch_left, hypersphericalUnit_leaf,
      branchAngles_root, branchAngles_right, BinaryTreeShape.leafLabel_left,
      BinaryTreeShape.leafLabel_right, BinaryTreeShape.leafLabel_here, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring)

/-- Six-leaf coupled two-fork spherical tree on `Fin 6` joining `sphericalForkTree3 5 4 3` (left)
and `sphericalForkTree3 2 1 0` (right). -/
abbrev twoForkSixTree : BinaryTreeShape (Fin 6) :=
  .branch (sphericalForkTree3 5 4 3) (sphericalForkTree3 2 1 0)
theorem twoForkSixTree_def :
    twoForkSixTree = .branch (sphericalForkTree3 5 4 3) (sphericalForkTree3 2 1 0) := rfl
/-- `twoForkSixTree` is left-leaf-aligned. -/
theorem isLeftLeafAligned_twoForkSixTree : IsLeftLeafAligned twoForkSixTree := by decide
/-- Duplicate-freeness of the leaf labels of `twoForkSixTree`. -/
theorem twoForkSixTree_nodup : twoForkSixTree.leafLabels.Nodup := by decide
/-- Every element of `Fin 6` appears in `twoForkSixTree.leafLabels`. -/
theorem twoForkSixTree_mem (i : Fin 6) : i ∈ twoForkSixTree.leafLabels := by
  fin_cases i <;> decide
/-- Hyperangles on `twoForkSixTree` with root `γ₀`, right fork `(θ₁, φ₁)`, and left `(θ₂, φ₂)`. -/
def twoForkSixAngles (γ₀ θ₁ φ₁ θ₂ φ₂ : ℝ) : twoForkSixTree.InternalNode → ℝ :=
  branchAngles γ₀ (sphericalForkAngles θ₂ φ₂) (sphericalForkAngles θ₁ φ₁)
/-- Six-component evaluation of `hypersphericalCoord twoForkSixTree` in
`EuclideanSpace ℝ (Fin 6)`. -/
theorem leafEuclideanEquivFin_hypersphericalCoord_twoForkSixTree (ρ γ₀ θ₁ φ₁ θ₂ φ₂ : ℝ) :
    leafEuclideanEquivFin twoForkSixTree_nodup twoForkSixTree_mem
        (hypersphericalCoord twoForkSixTree ρ (twoForkSixAngles γ₀ θ₁ φ₁ θ₂ φ₂)) =
      (!₂[ρ * Real.sin γ₀ * Real.sin θ₁ * Real.sin φ₁,
          ρ * Real.sin γ₀ * Real.sin θ₁ * Real.cos φ₁, ρ * Real.sin γ₀ * Real.cos θ₁,
          ρ * Real.cos γ₀ * Real.sin θ₂ * Real.sin φ₂,
          ρ * Real.cos γ₀ * Real.sin θ₂ * Real.cos φ₂,
          ρ * Real.cos γ₀ * Real.cos θ₂] : EuclideanSpace ℝ (Fin 6)) := by
  refine leafEuclideanEquivFin_eq_of_forall _ _ _ _ fun ℓ ↦ ?_
  rcases ℓ with _ | (_ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) | (_ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;>
    (simp only [twoForkSixAngles, sphericalForkAngles, hypersphericalCoord_eq_mul_unit,
      hypersphericalUnit_branch_right, hypersphericalUnit_branch_left, hypersphericalUnit_leaf,
      branchAngles_root, branchAngles_left, branchAngles_right, BinaryTreeShape.leafLabel_left,
      BinaryTreeShape.leafLabel_right, BinaryTreeShape.leafLabel_here, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring)
end WorkedThreeBodyTrees

/-! ### 4. Tree Angular Speed Theorem and Grand Angular Momentum in Hyperspherical Coordinates -/

section TreeAngularSpeed
variable {α : Type*}

/-- Squared angular speed $\sum_v \dot{\gamma}_v^2 (\prod_{u \in R(v)} \sin^2 \gamma_u)
(\prod_{w \in L(v)} \cos^2 \gamma_w)$ read directly from a hyperspherical binary tree `t`. -/
noncomputable def treeAngularSpeedSq (t : BinaryTreeShape α) (γ γ' : t.InternalNode → ℝ) : ℝ :=
  ∑ v : t.InternalNode, (γ' v) ^ 2 * (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
    (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2)
theorem treeAngularSpeedSq_def (t : BinaryTreeShape α) (γ γ' : t.InternalNode → ℝ) :
    treeAngularSpeedSq t γ γ' = ∑ v : t.InternalNode,
      (γ' v) ^ 2 * (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) := rfl
@[simp, grind =] theorem treeAngularSpeedSq_leaf (a : α)
    (γ γ' : (BinaryTreeShape.leaf a).InternalNode → ℝ) :
    treeAngularSpeedSq (.leaf a) γ γ' = 0 := by simp [treeAngularSpeedSq_def]

/-- Inductive branch splitting identity for `treeAngularSpeedSq`. -/
theorem treeAngularSpeedSq_branch (l r : BinaryTreeShape α)
    (γ γ' : (BinaryTreeShape.branch l r).InternalNode → ℝ) :
    treeAngularSpeedSq (.branch l r) γ γ' = (γ' .root) ^ 2 +
      (Real.sin (γ .root)) ^ 2 * treeAngularSpeedSq r (γ ∘ .right) (γ' ∘ .right) +
      (Real.cos (γ .root)) ^ 2 * treeAngularSpeedSq l (γ ∘ .left) (γ' ∘ .left) := by
  rw [treeAngularSpeedSq_def, sum_internalNode_branch]
  have hL : (∑ u : l.InternalNode, (γ' (.left u)) ^ 2 *
      (∏ u' ∈ (BinaryTreeShape.branch l r).nodeRightAncestors (.left u), (Real.sin (γ u')) ^ 2) *
      (∏ w' ∈ (BinaryTreeShape.branch l r).nodeLeftAncestors (.left u), (Real.cos (γ w')) ^ 2)) =
      (Real.cos (γ .root)) ^ 2 * treeAngularSpeedSq l (γ ∘ .left) (γ' ∘ .left) := by
    rw [treeAngularSpeedSq_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_assoc, prod_ancestors_left]; dsimp only [Function.comp_apply]; ring
  have hR : (∑ w : r.InternalNode, (γ' (.right w)) ^ 2 *
      (∏ u' ∈ (BinaryTreeShape.branch l r).nodeRightAncestors (.right w), (Real.sin (γ u')) ^ 2) *
      (∏ w' ∈ (BinaryTreeShape.branch l r).nodeLeftAncestors (.right w), (Real.cos (γ w')) ^ 2)) =
      (Real.sin (γ .root)) ^ 2 * treeAngularSpeedSq r (γ ∘ .right) (γ' ∘ .right) := by
    rw [treeAngularSpeedSq_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_assoc, prod_ancestors_right]; dsimp only [Function.comp_apply]; ring
  rw [hL, hR, BinaryTreeShape.nodeRightAncestors_root, BinaryTreeShape.nodeLeftAncestors_root,
    Finset.prod_empty, Finset.prod_empty]; ring
/-- Right-branch specialization of `treeAngularSpeedSq_branch` when the left child is a leaf. -/
theorem treeAngularSpeedSq_branch_leaf_left (a : α) (r : BinaryTreeShape α)
    (γ γ' : (BinaryTreeShape.branch (.leaf a) r).InternalNode → ℝ) :
    treeAngularSpeedSq (.branch (.leaf a) r) γ γ' =
      (γ' .root) ^ 2 + (Real.sin (γ .root)) ^ 2 * treeAngularSpeedSq r (γ ∘ .right) (γ' ∘ .right) :=
  by rw [treeAngularSpeedSq_branch, treeAngularSpeedSq_leaf, mul_zero, add_zero]
/-- Left-branch specialization of `treeAngularSpeedSq_branch` when the right child is a leaf. -/
theorem treeAngularSpeedSq_branch_leaf_right (l : BinaryTreeShape α) (b : α)
    (γ γ' : (BinaryTreeShape.branch l (.leaf b)).InternalNode → ℝ) :
    treeAngularSpeedSq (.branch l (.leaf b)) γ γ' =
      (γ' .root) ^ 2 + (Real.cos (γ .root)) ^ 2 * treeAngularSpeedSq l (γ ∘ .left) (γ' ∘ .left) :=
  by rw [treeAngularSpeedSq_branch, treeAngularSpeedSq_leaf, mul_zero, add_zero]
/-- Base cherry case: on `.branch (.leaf a) (.leaf b)`, `treeAngularSpeedSq` is `(γ' .root)²`. -/
@[simp, grind =] theorem treeAngularSpeedSq_cherry (a b : α)
    (γ γ' : (BinaryTreeShape.branch (.leaf a) (.leaf b)).InternalNode → ℝ) :
    treeAngularSpeedSq (.branch (.leaf a) (.leaf b)) γ γ' = (γ' .root) ^ 2 := by
  rw [treeAngularSpeedSq_branch_leaf_left, treeAngularSpeedSq_leaf, mul_zero, add_zero]

/-- Inductive tangent vector $\dot{\hat{\boldsymbol{\rho}}}(t, \gamma, \dot{\gamma})$ in
`EuclideanSpace ℝ t.LeafNode` representing the directional derivative of `hypersphericalUnit t`. -/
noncomputable def hypersphericalUnitDeriv :
    (t : BinaryTreeShape α) → (t.InternalNode → ℝ) → (t.InternalNode → ℝ) →
      EuclideanSpace ℝ t.LeafNode
  | .leaf _, _, _ => 0
  | .branch l r, γ, γ' =>
    WithLp.toLp 2 fun
      | .left i =>
        -(γ' .root) * Real.sin (γ .root) * hypersphericalUnit l (γ ∘ .left) i +
          Real.cos (γ .root) * hypersphericalUnitDeriv l (γ ∘ .left) (γ' ∘ .left) i
      | .right j =>
        (γ' .root) * Real.cos (γ .root) * hypersphericalUnit r (γ ∘ .right) j +
          Real.sin (γ .root) * hypersphericalUnitDeriv r (γ ∘ .right) (γ' ∘ .right) j
@[simp, grind =] theorem hypersphericalUnitDeriv_leaf (a : α)
    (γ γ' : (BinaryTreeShape.leaf a).InternalNode → ℝ) :
    hypersphericalUnitDeriv (.leaf a) γ γ' = 0 := rfl
@[simp, grind =] theorem hypersphericalUnitDeriv_branch_left (l r : BinaryTreeShape α)
    (γ γ' : (BinaryTreeShape.branch l r).InternalNode → ℝ) (i : l.LeafNode) :
    hypersphericalUnitDeriv (.branch l r) γ γ' (.left i) =
      -(γ' .root) * Real.sin (γ .root) * hypersphericalUnit l (γ ∘ .left) i +
        Real.cos (γ .root) * hypersphericalUnitDeriv l (γ ∘ .left) (γ' ∘ .left) i := rfl
@[simp, grind =] theorem hypersphericalUnitDeriv_branch_right (l r : BinaryTreeShape α)
    (γ γ' : (BinaryTreeShape.branch l r).InternalNode → ℝ) (j : r.LeafNode) :
    hypersphericalUnitDeriv (.branch l r) γ γ' (.right j) =
      (γ' .root) * Real.cos (γ .root) * hypersphericalUnit r (γ ∘ .right) j +
        Real.sin (γ .root) * hypersphericalUnitDeriv r (γ ∘ .right) (γ' ∘ .right) j := rfl

private lemma sum_scaled_unit_mul_tangent {ι : Type*} [Fintype ι] {u u' : ι → ℝ}
    (hu : ∑ i, (u i) ^ 2 = 1) (horth : ∑ i, u i * u' i = 0) (a b : ℝ) :
    ∑ i, (b * u i) * (a * u i + b * u' i) = a * b := by
  have h : (∑ i, (b * u i) * (a * u i + b * u' i)) =
      a * b * (∑ i, (u i) ^ 2) + b ^ 2 * ∑ i, u i * u' i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h, hu, horth]; ring
private lemma sum_scaled_tangent_sq {ι : Type*} [Fintype ι] {u u' : ι → ℝ}
    (hu : ∑ i, (u i) ^ 2 = 1) (horth : ∑ i, u i * u' i = 0) (a b : ℝ) :
    ∑ i, (a * u i + b * u' i) ^ 2 = a ^ 2 + b ^ 2 * ∑ i, (u' i) ^ 2 := by
  have h : (∑ i, (a * u i + b * u' i) ^ 2) =
      a ^ 2 * (∑ i, (u i) ^ 2) + 2 * a * b * (∑ i, u i * u' i) + b ^ 2 * ∑ i, (u' i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h, hu, horth]; ring
private lemma sum_hypersphericalUnit_mul_deriv_eq_zero (t : BinaryTreeShape α)
    (γ γ' : t.InternalNode → ℝ) :
    ∑ ℓ : t.LeafNode, hypersphericalUnit t γ ℓ * hypersphericalUnitDeriv t γ γ' ℓ = 0 := by
  induction t with | leaf a => simp | branch l r ihl ihr =>
    have hnormL := (EuclideanSpace.real_norm_sq_eq _).symm.trans
      (norm_hypersphericalUnit_sq l (γ ∘ .left))
    have hnormR := (EuclideanSpace.real_norm_sq_eq _).symm.trans
      (norm_hypersphericalUnit_sq r (γ ∘ .right))
    rw [sum_leafNode_branch]
    simp_rw [hypersphericalUnit_branch_left, hypersphericalUnitDeriv_branch_left,
      hypersphericalUnit_branch_right, hypersphericalUnitDeriv_branch_right]
    change (∑ i : l.LeafNode, (Real.cos (γ .root) * hypersphericalUnit l (γ ∘ .left) i) *
        (-(γ' .root) * Real.sin (γ .root) * hypersphericalUnit l (γ ∘ .left) i +
          Real.cos (γ .root) * hypersphericalUnitDeriv l (γ ∘ .left) (γ' ∘ .left) i)) +
      (∑ j : r.LeafNode, (Real.sin (γ .root) * hypersphericalUnit r (γ ∘ .right) j) *
        ((γ' .root) * Real.cos (γ .root) * hypersphericalUnit r (γ ∘ .right) j +
          Real.sin (γ .root) * hypersphericalUnitDeriv r (γ ∘ .right) (γ' ∘ .right) j)) = 0
    rw [sum_scaled_unit_mul_tangent hnormL (ihl (γ ∘ .left) (γ' ∘ .left)),
      sum_scaled_unit_mul_tangent hnormR (ihr (γ ∘ .right) (γ' ∘ .right))]; ring
/-- Orthogonality between `hypersphericalUnit t γ` and `hypersphericalUnitDeriv t γ γ'`. -/
@[simp, grind =] theorem inner_hypersphericalUnit_hypersphericalUnitDeriv
    (t : BinaryTreeShape α) (γ γ' : t.InternalNode → ℝ) :
    ⟪hypersphericalUnit t γ, hypersphericalUnitDeriv t γ γ'⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simpa [dotProduct, mul_comm] using sum_hypersphericalUnit_mul_deriv_eq_zero t γ γ'
/-- Algebraic core of the tree angular speed theorem:
`‖hypersphericalUnitDeriv t γ γ'‖ ^ 2 = treeAngularSpeedSq t γ γ'`. -/
theorem norm_hypersphericalUnitDeriv_sq (t : BinaryTreeShape α) (γ γ' : t.InternalNode → ℝ) :
    ‖hypersphericalUnitDeriv t γ γ'‖ ^ 2 = treeAngularSpeedSq t γ γ' := by
  induction t with
  | leaf a => simp
  | branch l r ihl ihr =>
    have hnormL := norm_hypersphericalUnit_sq l (γ ∘ .left)
    have hnormR := norm_hypersphericalUnit_sq r (γ ∘ .right)
    have hihL := ihl (γ ∘ .left) (γ' ∘ .left); have hihR := ihr (γ ∘ .right) (γ' ∘ .right)
    rw [EuclideanSpace.real_norm_sq_eq] at hnormL hnormR hihL hihR ⊢
    rw [sum_leafNode_branch, treeAngularSpeedSq_branch]
    simp_rw [hypersphericalUnitDeriv_branch_left, hypersphericalUnitDeriv_branch_right]
    rw [sum_scaled_tangent_sq hnormL (sum_hypersphericalUnit_mul_deriv_eq_zero l _ _),
      sum_scaled_tangent_sq hnormR (sum_hypersphericalUnit_mul_deriv_eq_zero r _ _), hihL, hihR]
    linear_combination (γ' .root) ^ 2 * Real.sin_sq_add_cos_sq (γ .root)

private lemma hasDerivAt_leafNode_iff {t : BinaryTreeShape α}
    {u : ℝ → EuclideanSpace ℝ t.LeafNode} {u' : EuclideanSpace ℝ t.LeafNode} {s : ℝ} :
    HasDerivAt u u' s ↔ ∀ ℓ : t.LeafNode, HasDerivAt (fun τ ↦ u τ ℓ) (u' ℓ) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun ℓ ↦ ?_
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt]; rfl
/-- Time derivative of `τ ↦ hypersphericalUnit t (fun v ↦ γ v τ)` in `HasDerivAt` form. -/
theorem hasDerivAt_hypersphericalUnit (t : BinaryTreeShape α)
    {γ : t.InternalNode → ℝ → ℝ} {γ' : t.InternalNode → ℝ} {s : ℝ}
    (hγ : ∀ v, HasDerivAt (γ v) (γ' v) s) :
    HasDerivAt (fun τ ↦ hypersphericalUnit t (fun v ↦ γ v τ))
      (hypersphericalUnitDeriv t (fun v ↦ γ v s) γ') s := by
  induction t with
  | leaf a =>
    rw [hasDerivAt_leafNode_iff]; intro ℓ; cases ℓ; simpa using hasDerivAt_const s (1 : ℝ)
  | branch l r ihl ihr =>
    have hL := hasDerivAt_leafNode_iff.mp (ihl fun u ↦ hγ (.left u))
    have hR := hasDerivAt_leafNode_iff.mp (ihr fun w ↦ hγ (.right w))
    rw [hasDerivAt_leafNode_iff]; intro ℓ; cases ℓ with
    | left i =>
      simp only [hypersphericalUnit_branch_left, hypersphericalUnitDeriv_branch_left,
        Function.comp_def]
      exact ((hγ .root).cos.mul (hL i)).congr_deriv (by ring)
    | right j =>
      simp only [hypersphericalUnit_branch_right, hypersphericalUnitDeriv_branch_right,
        Function.comp_def]
      exact ((hγ .root).sin.mul (hR j)).congr_deriv (by ring)

/-- **Tree angular speed theorem (`HasDerivAt` form)**: if every hyperangle `γ v` has derivative
`γ' v` at `s`, then `τ ↦ hypersphericalUnit t (fun v ↦ γ v τ)` has a derivative `u'` at `s` whose
squared Euclidean norm equals `treeAngularSpeedSq t (fun v ↦ γ v s) γ'`. -/
theorem norm_deriv_hypersphericalUnit_sq_of_hasDerivAt (t : BinaryTreeShape α)
    {γ : t.InternalNode → ℝ → ℝ} {γ' : t.InternalNode → ℝ} {s : ℝ}
    (hγ : ∀ v, HasDerivAt (γ v) (γ' v) s) :
    ∃ u' : EuclideanSpace ℝ t.LeafNode,
      HasDerivAt (fun τ ↦ hypersphericalUnit t (fun v ↦ γ v τ)) u' s ∧
        ‖u'‖ ^ 2 = treeAngularSpeedSq t (fun v ↦ γ v s) γ' :=
  ⟨hypersphericalUnitDeriv t (fun v ↦ γ v s) γ',
    hasDerivAt_hypersphericalUnit t hγ, norm_hypersphericalUnitDeriv_sq t _ _⟩
/-- **Tree angular speed theorem (`deriv` form)**: for any binary hyperspherical tree `t` and
differentiable hyperangle curves `γ : t.InternalNode → ℝ → ℝ` at `s`,
$\|\frac{d}{d\tau}\hat{\boldsymbol{\rho}}(t, \gamma(\tau))\big|_{\tau=s}\|^2 =
\sum_v (\gamma_v'(s))^2 (\prod_{u \in R(v)} \sin^2 \gamma_u(s))
(\prod_{w \in L(v)} \cos^2 \gamma_w(s))$. -/
theorem norm_deriv_hypersphericalUnit_sq (t : BinaryTreeShape α)
    {γ : t.InternalNode → ℝ → ℝ} {s : ℝ} (hγ : ∀ v, DifferentiableAt ℝ (γ v) s) :
    ‖deriv (fun τ ↦ hypersphericalUnit t (fun v ↦ γ v τ)) s‖ ^ 2 =
      ∑ v : t.InternalNode, (deriv (γ v) s) ^ 2 *
        (∏ u ∈ t.nodeRightAncestors v, (Real.sin (γ u s)) ^ 2) *
        (∏ w ∈ t.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 2) := by
  rw [(hasDerivAt_hypersphericalUnit t fun v ↦ (hγ v).hasDerivAt).deriv,
    norm_hypersphericalUnitDeriv_sq, treeAngularSpeedSq_def]

/-- **Squared grand angular momentum in hyperspherical tree coordinates**: for differentiable `ρ`
and `γ` at `s`, setting `r τ := hypersphericalCoord t (ρ τ) (fun v ↦ γ v τ)`,
$\Lambda^2(r(s), \mu r'(s)) = \mu^2 \rho(s)^4 \, \mathrm{treeAngularSpeedSq}(t, \gamma(s),
\gamma'(s))$. -/
theorem grandAngularSq_hypersphericalCoord (μ : ℝ) (t : BinaryTreeShape α)
    {ρ : ℝ → ℝ} {γ : t.InternalNode → ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (hγ : ∀ v, DifferentiableAt ℝ (γ v) s) :
    grandAngularSq (hypersphericalCoord t (ρ s) (fun v ↦ γ v s))
        (μ • deriv (fun τ ↦ hypersphericalCoord t (ρ τ) (fun v ↦ γ v τ)) s) =
      μ ^ 2 * (ρ s) ^ 4 * treeAngularSpeedSq t (fun v ↦ γ v s) (fun v ↦ deriv (γ v) s) := by
  have hu := (hasDerivAt_hypersphericalUnit t fun v ↦ (hγ v).hasDerivAt).differentiableAt
  have hnorm : ∀ᶠ τ in 𝓝 s, ‖hypersphericalUnit t (fun v ↦ γ v τ)‖ = 1 :=
    Filter.Eventually.of_forall fun _ ↦ norm_hypersphericalUnit t _
  simp only [hypersphericalCoord_def]
  rw [grandAngularSq_radial_smul μ hρ hu hnorm, norm_deriv_hypersphericalUnit_sq t hγ,
    treeAngularSpeedSq_def]

/-! ### 5. Explicit Tree Angular Speed and $\Lambda^2$ Evaluations on Six-Dimensional Trees -/

private lemma hasDerivAt_branchAngles {l r : BinaryTreeShape α}
    {θ₀ : ℝ → ℝ} {θ₀' : ℝ} {γL : l.InternalNode → ℝ → ℝ} {γL' : l.InternalNode → ℝ}
    {γR : r.InternalNode → ℝ → ℝ} {γR' : r.InternalNode → ℝ} {s : ℝ}
    (hθ₀ : HasDerivAt θ₀ θ₀' s) (hL : ∀ u, HasDerivAt (γL u) (γL' u) s)
    (hR : ∀ w, HasDerivAt (γR w) (γR' w) s) (v : (BinaryTreeShape.branch l r).InternalNode) :
    HasDerivAt (fun τ ↦ branchAngles (θ₀ τ) (fun u ↦ γL u τ) (fun w ↦ γR w τ) v)
      (branchAngles θ₀' γL' γR' v) s := by
  cases v with | root => exact hθ₀ | left u => exact hL u | right w => exact hR w
/-- On `sphericalForkTree3 z x y`, `treeAngularSpeedSq` evaluates to `θ'² + φ'² * sin² θ`. -/
theorem treeAngularSpeedSq_sphericalForkTree3 (z x y : α)
    (γ γ' : (sphericalForkTree3 z x y).InternalNode → ℝ) :
    treeAngularSpeedSq (sphericalForkTree3 z x y) γ γ' =
      (γ' .root) ^ 2 + (γ' (.right .root)) ^ 2 * (Real.sin (γ .root)) ^ 2 := by
  rw [treeAngularSpeedSq_branch_leaf_left, treeAngularSpeedSq_cherry]
  dsimp only [Function.comp_apply]; ring
private lemma hasDerivAt_sphericalForkAngles {z x y : α} {θ φ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hφ : DifferentiableAt ℝ φ s) :
    ∀ v : (sphericalForkTree3 z x y).InternalNode,
      HasDerivAt (fun τ ↦ sphericalForkAngles (θ τ) (φ τ) v)
        (sphericalForkAngles (deriv θ s) (deriv φ s) v) s :=
  hasDerivAt_branchAngles hθ.hasDerivAt isEmptyElim
    (hasDerivAt_branchAngles hφ.hasDerivAt isEmptyElim isEmptyElim)

/-- Explicit evaluation of `treeAngularSpeedSq` on `cascadedSixTree` (standard 5-sphere metric). -/
theorem treeAngularSpeedSq_cascadedSixTree (γ₁ γ₂ γ₃ γ₄ γ₅ γ₁' γ₂' γ₃' γ₄' γ₅' : ℝ) :
    treeAngularSpeedSq cascadedSixTree
        (cascadedSixAngles γ₁ γ₂ γ₃ γ₄ γ₅) (cascadedSixAngles γ₁' γ₂' γ₃' γ₄' γ₅') =
      γ₅' ^ 2 + γ₄' ^ 2 * (Real.sin γ₅) ^ 2 + γ₃' ^ 2 * (Real.sin γ₄) ^ 2 * (Real.sin γ₅) ^ 2 +
        γ₂' ^ 2 * (Real.sin γ₃) ^ 2 * (Real.sin γ₄) ^ 2 * (Real.sin γ₅) ^ 2 +
        γ₁' ^ 2 * (Real.sin γ₂) ^ 2 * (Real.sin γ₃) ^ 2 * (Real.sin γ₄) ^ 2 *
          (Real.sin γ₅) ^ 2 := by
  simp only [cascadedSixAngles, treeAngularSpeedSq_branch_leaf_left, treeAngularSpeedSq_leaf,
    branchAngles_root, branchAngles_comp_right, mul_zero, add_zero]; ring
private lemma hasDerivAt_cascadedSixAngles {γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ → ℝ} {s : ℝ}
    (h₁ : DifferentiableAt ℝ γ₁ s) (h₂ : DifferentiableAt ℝ γ₂ s) (h₃ : DifferentiableAt ℝ γ₃ s)
    (h₄ : DifferentiableAt ℝ γ₄ s) (h₅ : DifferentiableAt ℝ γ₅ s) :
    ∀ v : cascadedSixTree.InternalNode,
      HasDerivAt (fun τ ↦ cascadedSixAngles (γ₁ τ) (γ₂ τ) (γ₃ τ) (γ₄ τ) (γ₅ τ) v)
        (cascadedSixAngles (deriv γ₁ s) (deriv γ₂ s) (deriv γ₃ s) (deriv γ₄ s) (deriv γ₅ s) v) s :=
  hasDerivAt_branchAngles h₅.hasDerivAt isEmptyElim (hasDerivAt_branchAngles h₄.hasDerivAt
    isEmptyElim (hasDerivAt_branchAngles h₃.hasDerivAt isEmptyElim
      (hasDerivAt_branchAngles h₂.hasDerivAt isEmptyElim
        (hasDerivAt_branchAngles h₁.hasDerivAt isEmptyElim isEmptyElim))))
/-- Unit-sphere squared angular speed on `cascadedSixTree`. -/
theorem norm_deriv_hypersphericalUnit_cascadedSixTree_sq {γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ → ℝ} {s : ℝ}
    (h₁ : DifferentiableAt ℝ γ₁ s) (h₂ : DifferentiableAt ℝ γ₂ s) (h₃ : DifferentiableAt ℝ γ₃ s)
    (h₄ : DifferentiableAt ℝ γ₄ s) (h₅ : DifferentiableAt ℝ γ₅ s) :
    ‖deriv (fun τ ↦ hypersphericalUnit cascadedSixTree
        (cascadedSixAngles (γ₁ τ) (γ₂ τ) (γ₃ τ) (γ₄ τ) (γ₅ τ))) s‖ ^ 2 =
      (deriv γ₅ s) ^ 2 + (deriv γ₄ s) ^ 2 * (Real.sin (γ₅ s)) ^ 2 +
        (deriv γ₃ s) ^ 2 * (Real.sin (γ₄ s)) ^ 2 * (Real.sin (γ₅ s)) ^ 2 +
        (deriv γ₂ s) ^ 2 * (Real.sin (γ₃ s)) ^ 2 * (Real.sin (γ₄ s)) ^ 2 * (Real.sin (γ₅ s)) ^ 2 +
        (deriv γ₁ s) ^ 2 * (Real.sin (γ₂ s)) ^ 2 * (Real.sin (γ₃ s)) ^ 2 *
          (Real.sin (γ₄ s)) ^ 2 * (Real.sin (γ₅ s)) ^ 2 := by
  have hd := hasDerivAt_cascadedSixAngles h₁ h₂ h₃ h₄ h₅
  rw [(hasDerivAt_hypersphericalUnit cascadedSixTree hd).deriv, norm_hypersphericalUnitDeriv_sq,
    treeAngularSpeedSq_cascadedSixTree]
/-- Squared grand angular momentum $\Lambda^2$ on `cascadedSixTree`. -/
theorem grandAngularSq_cascadedSixTree (μ : ℝ) {ρ γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (h₁ : DifferentiableAt ℝ γ₁ s) (h₂ : DifferentiableAt ℝ γ₂ s)
    (h₃ : DifferentiableAt ℝ γ₃ s) (h₄ : DifferentiableAt ℝ γ₄ s) (h₅ : DifferentiableAt ℝ γ₅ s) :
    grandAngularSq (hypersphericalCoord cascadedSixTree (ρ s)
        (cascadedSixAngles (γ₁ s) (γ₂ s) (γ₃ s) (γ₄ s) (γ₅ s)))
      (μ • deriv (fun τ ↦ hypersphericalCoord cascadedSixTree (ρ τ)
        (cascadedSixAngles (γ₁ τ) (γ₂ τ) (γ₃ τ) (γ₄ τ) (γ₅ τ))) s) =
      μ ^ 2 * (ρ s) ^ 4 * ((deriv γ₅ s) ^ 2 + (deriv γ₄ s) ^ 2 * (Real.sin (γ₅ s)) ^ 2 +
        (deriv γ₃ s) ^ 2 * (Real.sin (γ₄ s)) ^ 2 * (Real.sin (γ₅ s)) ^ 2 +
        (deriv γ₂ s) ^ 2 * (Real.sin (γ₃ s)) ^ 2 * (Real.sin (γ₄ s)) ^ 2 * (Real.sin (γ₅ s)) ^ 2 +
        (deriv γ₁ s) ^ 2 * (Real.sin (γ₂ s)) ^ 2 * (Real.sin (γ₃ s)) ^ 2 *
          (Real.sin (γ₄ s)) ^ 2 * (Real.sin (γ₅ s)) ^ 2) := by
  have hd := fun v ↦ (hasDerivAt_cascadedSixAngles h₁ h₂ h₃ h₄ h₅ v).differentiableAt
  rw [grandAngularSq_hypersphericalCoord μ cascadedSixTree hρ hd, treeAngularSpeedSq_def,
    ← norm_deriv_hypersphericalUnit_sq cascadedSixTree hd,
    norm_deriv_hypersphericalUnit_cascadedSixTree_sq h₁ h₂ h₃ h₄ h₅]

/-- Explicit evaluation of `treeAngularSpeedSq` on `twoForkSixTree`. -/
theorem treeAngularSpeedSq_twoForkSixTree (γ₀ θ₁ φ₁ θ₂ φ₂ γ₀' θ₁' φ₁' θ₂' φ₂' : ℝ) :
    treeAngularSpeedSq twoForkSixTree
        (twoForkSixAngles γ₀ θ₁ φ₁ θ₂ φ₂) (twoForkSixAngles γ₀' θ₁' φ₁' θ₂' φ₂') =
      γ₀' ^ 2 + (θ₁' ^ 2 + φ₁' ^ 2 * (Real.sin θ₁) ^ 2) * (Real.sin γ₀) ^ 2 +
        (θ₂' ^ 2 + φ₂' ^ 2 * (Real.sin θ₂) ^ 2) * (Real.cos γ₀) ^ 2 := by
  rw [twoForkSixAngles, twoForkSixAngles, treeAngularSpeedSq_branch, branchAngles_root,
    branchAngles_root, branchAngles_comp_left, branchAngles_comp_left, branchAngles_comp_right,
    branchAngles_comp_right, treeAngularSpeedSq_sphericalForkTree3,
    treeAngularSpeedSq_sphericalForkTree3]
  simp only [sphericalForkAngles_root, sphericalForkAngles_right_root]; ring
private lemma hasDerivAt_twoForkSixAngles {γ₀ θ₁ φ₁ θ₂ φ₂ : ℝ → ℝ} {s : ℝ}
    (hγ₀ : DifferentiableAt ℝ γ₀ s) (hθ₁ : DifferentiableAt ℝ θ₁ s) (hφ₁ : DifferentiableAt ℝ φ₁ s)
    (hθ₂ : DifferentiableAt ℝ θ₂ s) (hφ₂ : DifferentiableAt ℝ φ₂ s) :
    ∀ v : twoForkSixTree.InternalNode,
      HasDerivAt (fun τ ↦ twoForkSixAngles (γ₀ τ) (θ₁ τ) (φ₁ τ) (θ₂ τ) (φ₂ τ) v)
        (twoForkSixAngles (deriv γ₀ s) (deriv θ₁ s) (deriv φ₁ s) (deriv θ₂ s) (deriv φ₂ s) v) s :=
  hasDerivAt_branchAngles hγ₀.hasDerivAt (hasDerivAt_sphericalForkAngles hθ₂ hφ₂)
    (hasDerivAt_sphericalForkAngles hθ₁ hφ₁)
/-- Unit-sphere squared angular speed on `twoForkSixTree`. -/
theorem norm_deriv_hypersphericalUnit_twoForkSixTree_sq {γ₀ θ₁ φ₁ θ₂ φ₂ : ℝ → ℝ} {s : ℝ}
    (hγ₀ : DifferentiableAt ℝ γ₀ s) (hθ₁ : DifferentiableAt ℝ θ₁ s) (hφ₁ : DifferentiableAt ℝ φ₁ s)
    (hθ₂ : DifferentiableAt ℝ θ₂ s) (hφ₂ : DifferentiableAt ℝ φ₂ s) :
    ‖deriv (fun τ ↦ hypersphericalUnit twoForkSixTree
        (twoForkSixAngles (γ₀ τ) (θ₁ τ) (φ₁ τ) (θ₂ τ) (φ₂ τ))) s‖ ^ 2 =
      (deriv γ₀ s) ^ 2 +
        ((deriv θ₁ s) ^ 2 + (deriv φ₁ s) ^ 2 * (Real.sin (θ₁ s)) ^ 2) * (Real.sin (γ₀ s)) ^ 2 +
        ((deriv θ₂ s) ^ 2 + (deriv φ₂ s) ^ 2 * (Real.sin (θ₂ s)) ^ 2) * (Real.cos (γ₀ s)) ^ 2 := by
  have hd := hasDerivAt_twoForkSixAngles hγ₀ hθ₁ hφ₁ hθ₂ hφ₂
  rw [(hasDerivAt_hypersphericalUnit twoForkSixTree hd).deriv, norm_hypersphericalUnitDeriv_sq,
    treeAngularSpeedSq_twoForkSixTree]
/-- Squared grand angular momentum $\Lambda^2$ on `twoForkSixTree`. -/
theorem grandAngularSq_twoForkSixTree (μ : ℝ) {ρ γ₀ θ₁ φ₁ θ₂ φ₂ : ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (hγ₀ : DifferentiableAt ℝ γ₀ s)
    (hθ₁ : DifferentiableAt ℝ θ₁ s) (hφ₁ : DifferentiableAt ℝ φ₁ s)
    (hθ₂ : DifferentiableAt ℝ θ₂ s) (hφ₂ : DifferentiableAt ℝ φ₂ s) :
    grandAngularSq (hypersphericalCoord twoForkSixTree (ρ s)
        (twoForkSixAngles (γ₀ s) (θ₁ s) (φ₁ s) (θ₂ s) (φ₂ s)))
      (μ • deriv (fun τ ↦ hypersphericalCoord twoForkSixTree (ρ τ)
        (twoForkSixAngles (γ₀ τ) (θ₁ τ) (φ₁ τ) (θ₂ τ) (φ₂ τ))) s) =
      μ ^ 2 * (ρ s) ^ 4 * ((deriv γ₀ s) ^ 2 +
        ((deriv θ₁ s) ^ 2 + (deriv φ₁ s) ^ 2 * (Real.sin (θ₁ s)) ^ 2) * (Real.sin (γ₀ s)) ^ 2 +
        ((deriv θ₂ s) ^ 2 + (deriv φ₂ s) ^ 2 * (Real.sin (θ₂ s)) ^ 2) * (Real.cos (γ₀ s)) ^ 2) := by
  have hd := fun v ↦ (hasDerivAt_twoForkSixAngles hγ₀ hθ₁ hφ₁ hθ₂ hφ₂ v).differentiableAt
  rw [grandAngularSq_hypersphericalCoord μ twoForkSixTree hρ hd, treeAngularSpeedSq_def,
    ← norm_deriv_hypersphericalUnit_sq twoForkSixTree hd,
    norm_deriv_hypersphericalUnit_twoForkSixTree_sq hγ₀ hθ₁ hφ₁ hθ₂ hφ₂]
end TreeAngularSpeed
end Papers.arxiv_2405_05233
end
