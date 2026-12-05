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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2405_05233.HypersphericalTree

/-!
# Three-Dimensional Angular Momentum Decomposition of Grand Angular Momentum

Formalizes Section 4.1 (`\label{L}`, Eqs. (20)–(21), lines
518–652) of Zhongqi Liang and Jesús Pérez-Ríos, *Classical Grand Angular Momentum in N-Body
Problems* (`arXiv:2405.05233`, DOI `10.1007/s00601-025-01996-8`).

Given a binary macro-tree `T : BinaryTreeShape α` whose `N - 1` leaves represent virtual bodies and
whose `N - 2` internal vertices represent relative cluster joinings, attaching a three-leaf
spherical fork to each leaf produces a hyperspherical tree `attachSphericalForks T` with `3 N - 3`
leaves and `3 N - 4` hyperangles. We prove that the squared grand angular momentum `Λ²` decomposes
into `2 N - 3` three-dimensional squared angular momenta: `N - 1` virtual-body angular momenta
`L_i²` and `N - 2` relative node angular momenta `L_γ²`, weighted by products of `csc²` and `sec²`
along paths to the root, together with the `N = 3` and `N = 4` worked formulas and unweighted
coordinate invariance.

## Main declarations (in `Papers.arxiv_2405_05233`)

* Spherical-fork tree attachment: `attachSphericalForks`, `attachSphericalForksLeafEquiv`,
  `attachSphericalForksInternalEquiv`, `numBranches_attachSphericalForks`,
  `sphericalForkTreeAngles`.
* Virtual-body and branch radii: `forkRadius`, `forkRadius_eq_hypersphericalCoord`,
  `sum_forkRadius_sq`, `forkVec3`, `grandAngularSq_forkVec3`,
  `branchLeftRadius`, `branchRightRadius`, `nodeSubtreeRadius`,
  `inv_sin_sq_eq_nodeSubtreeRadius_div_branchRightRadius`,
  `inv_cos_sq_eq_nodeSubtreeRadius_div_branchLeftRadius`,
  `arctan_branchRightRadius_div_branchLeftRadius`.
* Relative node angular momentum and main decomposition: `nodeRelVec3`,
  `grandAngularSq_nodeRelVec3`, `grandAngularSq_nodeRelVec3_branchRadius`,
  `grandAngularSq_eq_sum_fork_add_sum_node`,
  `grandAngularSq_eq_sum_fork_add_sum_node_radius_ratio`.
* Worked `N = 3`, `N = 4`, and unweighted coordinates:
  `threeBodyForkMacroTree`, `grandAngularSq_threeBodyForkMacroTree`,
  `fourBodyForkMacroTree`, `grandAngularSq_fourBodyForkMacroTree`,
  `grandAngularSq_forkVec3_unweighted`.

## Source correspondence

* `main.tex`, `\label{L}` (lines 518–652):
  - Three-body decomposition (lines 520–542): `threeBodyForkMacroTree`,
    `grandAngularSq_threeBodyForkMacroTree`.
  - Spherical-fork decomposition (`\label{thm2}`, lines 544–565): `attachSphericalForks`,
    `attachSphericalForksLeafEquiv`, `attachSphericalForksInternalEquiv`,
    `grandAngularSq_forkVec3`, `grandAngularSq_nodeRelVec3_branchRadius`,
    `grandAngularSq_eq_sum_fork_add_sum_node`.
  - Trigonometric radius ratios and `3`D vector form (lines 567–576):
    `inv_sin_sq_eq_nodeSubtreeRadius_div_branchRightRadius`,
    `inv_cos_sq_eq_nodeSubtreeRadius_div_branchLeftRadius`, `nodeRelVec3`,
    `grandAngularSq_nodeRelVec3`.
  - Four-body example (`\label{fig:3}`, lines 578–583): `fourBodyForkMacroTree`,
    `grandAngularSq_fourBodyForkMacroTree`.
  - Unweighted coordinates (line 584): `grandAngularSq_forkVec3_unweighted`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_05233

open Dynamics BinaryTreeShape

/-! ### 1. Spherical-Fork Attachment on Binary Trees -/

section SphericalForkAttachment

/-- Attach a three-leaf spherical fork `sphericalForkTree3 (a, 2) (a, 0) (a, 1)` (representing
Cartesian `(z, x, y)` components of a virtual body) to every leaf `a` of `T`. -/
def attachSphericalForks {α : Type*} : BinaryTreeShape α → BinaryTreeShape (α × Fin 3)
  | .leaf a => sphericalForkTree3 (a, 2) (a, 0) (a, 1)
  | .branch l r => .branch (attachSphericalForks l) (attachSphericalForks r)

@[simp, grind =] theorem attachSphericalForks_leaf {α : Type*} (a : α) :
    attachSphericalForks (.leaf a) = sphericalForkTree3 (a, 2) (a, 0) (a, 1) := rfl

@[simp, grind =] theorem attachSphericalForks_branch {α : Type*} (l r : BinaryTreeShape α) :
    attachSphericalForks (.branch l r) =
      .branch (attachSphericalForks l) (attachSphericalForks r) := rfl

/-- Canonical leaf bijection for a single three-leaf spherical fork attached to `.leaf a`. -/
def leafSphericalForkEquiv {α : Type*} (a : α) :
    (sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1)).LeafNode ≃
      (BinaryTreeShape.leaf a).LeafNode × Fin 3 where
  toFun
    | .left .here => (.here, 2)
    | .right (.left .here) => (.here, 0)
    | .right (.right .here) => (.here, 1)
  invFun
    | (.here, ⟨0, _⟩) => .right (.left .here)
    | (.here, ⟨1, _⟩) => .right (.right .here)
    | (.here, ⟨2, _⟩) => .left .here
  left_inv ℓ := by rcases ℓ with _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  right_inv p := by rcases p with ⟨⟨⟩, k⟩; fin_cases k <;> rfl

@[simp, grind =] theorem leafSphericalForkEquiv_left {α : Type*} (a : α) :
    leafSphericalForkEquiv a (.left .here) = (.here, 2) := rfl

@[simp, grind =] theorem leafSphericalForkEquiv_right_left {α : Type*} (a : α) :
    leafSphericalForkEquiv a (.right (.left .here)) = (.here, 0) := rfl

@[simp, grind =] theorem leafSphericalForkEquiv_right_right {α : Type*} (a : α) :
    leafSphericalForkEquiv a (.right (.right .here)) = (.here, 1) := rfl

/-- Canonical bijection between leaf positions of `attachSphericalForks T` and
`T.LeafNode × Fin 3`. -/
def attachSphericalForksLeafEquiv {α : Type*} :
    (T : BinaryTreeShape α) → (attachSphericalForks T).LeafNode ≃ T.LeafNode × Fin 3
  | .leaf a => leafSphericalForkEquiv a
  | .branch l r =>
    ((attachSphericalForks l).leafEquivSum (attachSphericalForks r)).trans <|
      (Equiv.sumCongr (attachSphericalForksLeafEquiv l) (attachSphericalForksLeafEquiv r)).trans <|
        (Equiv.sumProdDistrib l.LeafNode r.LeafNode (Fin 3)).symm.trans <|
          Equiv.prodCongr (l.leafEquivSum r).symm (Equiv.refl (Fin 3))

@[grind =] theorem attachSphericalForksLeafEquiv_leaf {α : Type*} (a : α)
    (ℓ : (sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1)).LeafNode) :
    attachSphericalForksLeafEquiv (.leaf a) ℓ = leafSphericalForkEquiv a ℓ := rfl

@[grind =] theorem attachSphericalForksLeafEquiv_branch_left {α : Type*}
    (l r : BinaryTreeShape α) (i : (attachSphericalForks l).LeafNode) :
    attachSphericalForksLeafEquiv (.branch l r) (.left i) =
      (.left (attachSphericalForksLeafEquiv l i).1, (attachSphericalForksLeafEquiv l i).2) :=
  rfl

@[grind =] theorem attachSphericalForksLeafEquiv_branch_right {α : Type*}
    (l r : BinaryTreeShape α) (j : (attachSphericalForks r).LeafNode) :
    attachSphericalForksLeafEquiv (.branch l r) (.right j) =
      (.right (attachSphericalForksLeafEquiv r j).1, (attachSphericalForksLeafEquiv r j).2) :=
  rfl

/-- Canonical internal-vertex partition for a single three-leaf spherical fork attached to
`.leaf a`. -/
def internalSphericalForkEquiv {α : Type*} (a : α) :
    (sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1)).InternalNode ≃
      (BinaryTreeShape.leaf a).InternalNode ⊕
        (BinaryTreeShape.leaf a).LeafNode ⊕ (BinaryTreeShape.leaf a).LeafNode where
  toFun
    | .root => .inr (.inl .here)
    | .right .root => .inr (.inr .here)
    | .left u => by cases u
    | .right (.left u) => by cases u
    | .right (.right u) => by cases u
  invFun
    | .inl v => isEmptyElim v
    | .inr (.inl .here) => .root
    | .inr (.inr .here) => .right .root
  left_inv v := by rcases v with _ | u | _ | u | u <;> first | rfl | cases u
  right_inv s := by rcases s with v | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> first | rfl | exact isEmptyElim v

/-- Reindexing equivalence grouping internal vertices of a branch of spherical forks. -/
def branchInternalSplitEquiv (V_L V_R L_L L_R : Type*) :
    Unit ⊕ (V_L ⊕ L_L ⊕ L_L) ⊕ (V_R ⊕ L_R ⊕ L_R) ≃
      (Unit ⊕ V_L ⊕ V_R) ⊕ (L_L ⊕ L_R) ⊕ (L_L ⊕ L_R) where
  toFun
    | .inl u => .inl (.inl u)
    | .inr (.inl (.inl vL)) => .inl (.inr (.inl vL))
    | .inr (.inl (.inr (.inl lL))) => .inr (.inl (.inl lL))
    | .inr (.inl (.inr (.inr rL))) => .inr (.inr (.inl rL))
    | .inr (.inr (.inl vR)) => .inl (.inr (.inr vR))
    | .inr (.inr (.inr (.inl lR))) => .inr (.inl (.inr lR))
    | .inr (.inr (.inr (.inr rR))) => .inr (.inr (.inr rR))
  invFun
    | .inl (.inl u) => .inl u
    | .inl (.inr (.inl vL)) => .inr (.inl (.inl vL))
    | .inl (.inr (.inr vR)) => .inr (.inr (.inl vR))
    | .inr (.inl (.inl lL)) => .inr (.inl (.inr (.inl lL)))
    | .inr (.inl (.inr lR)) => .inr (.inr (.inr (.inl lR)))
    | .inr (.inr (.inl rL)) => .inr (.inl (.inr (.inr rL)))
    | .inr (.inr (.inr rR)) => .inr (.inr (.inr (.inr rR)))
  left_inv s := by rcases s with u | (vL | lL | rL) | (vR | lR | rR) <;> rfl
  right_inv s := by rcases s with (u | vL | vR) | (lL | lR) | (rL | rR) <;> rfl

/-- Canonical partition of internal vertices of `attachSphericalForks T` into `T.InternalNode`
(additional relative hyperangles `γ`), `T.LeafNode` (fork colatitudes `θ`), and `T.LeafNode`
(fork azimuths `φ`). -/
def attachSphericalForksInternalEquiv {α : Type*} :
    (T : BinaryTreeShape α) →
      (attachSphericalForks T).InternalNode ≃ T.InternalNode ⊕ T.LeafNode ⊕ T.LeafNode
  | .leaf a => internalSphericalForkEquiv a
  | .branch l r =>
    ((attachSphericalForks l).internalEquivUnitSum (attachSphericalForks r)).trans <|
      (Equiv.sumCongr (Equiv.refl Unit)
        (Equiv.sumCongr (attachSphericalForksInternalEquiv l)
          (attachSphericalForksInternalEquiv r))).trans <|
        (branchInternalSplitEquiv l.InternalNode r.InternalNode l.LeafNode r.LeafNode).trans <|
          Equiv.sumCongr (l.internalEquivUnitSum r).symm
            (Equiv.sumCongr (l.leafEquivSum r).symm (l.leafEquivSum r).symm)

/-- `attachSphericalForks T` has `3 * T.numBranches + 2` internal vertices (hence `3 * N - 4`
hyperangles when `T` has `N - 1` leaves and `N - 2` internal vertices). -/
@[simp, grind =] theorem numBranches_attachSphericalForks {α : Type*} (T : BinaryTreeShape α) :
    (attachSphericalForks T).numBranches = 3 * T.numBranches + 2 := by
  have h := Fintype.card_congr (attachSphericalForksInternalEquiv T)
  simp only [Fintype.card_sum, card_internalNode, card_leafNode] at h
  omega

/-- Assemble all hyperangles on `attachSphericalForks T` from macro-tree angles
`γ : T.InternalNode → ℝ` and spherical-fork angles `θ φ : T.LeafNode → ℝ`. -/
def sphericalForkTreeAngles {α : Type*} :
    (T : BinaryTreeShape α) → (T.InternalNode → ℝ) → (T.LeafNode → ℝ) → (T.LeafNode → ℝ) →
      (attachSphericalForks T).InternalNode → ℝ
  | .leaf _, _, θ, φ => sphericalForkAngles (θ .here) (φ .here)
  | .branch l r, γ, θ, φ =>
    branchAngles (γ .root)
      (sphericalForkTreeAngles l (γ ∘ .left) (θ ∘ .left) (φ ∘ .left))
      (sphericalForkTreeAngles r (γ ∘ .right) (θ ∘ .right) (φ ∘ .right))

@[simp, grind =] theorem sphericalForkTreeAngles_leaf {α : Type*} (a : α)
    (γ : (BinaryTreeShape.leaf a).InternalNode → ℝ)
    (θ φ : (BinaryTreeShape.leaf a).LeafNode → ℝ) :
    sphericalForkTreeAngles (.leaf a) γ θ φ = sphericalForkAngles (θ .here) (φ .here) := rfl

@[simp, grind =] theorem sphericalForkTreeAngles_branch {α : Type*} (l r : BinaryTreeShape α)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ)
    (θ φ : (BinaryTreeShape.branch l r).LeafNode → ℝ) :
    sphericalForkTreeAngles (.branch l r) γ θ φ =
      branchAngles (γ .root)
        (sphericalForkTreeAngles l (γ ∘ .left) (θ ∘ .left) (φ ∘ .left))
        (sphericalForkTreeAngles r (γ ∘ .right) (θ ∘ .right) (φ ∘ .right)) := rfl

end SphericalForkAttachment

/-! ### 2. Virtual-Body Radii, Fork Angular Momenta, and Branch Radii -/

section RadiiAndForkAngularMomentum

/-- Virtual-body radial coordinate `ρ_i = ρ (∏_{u ∈ R(i)} sin γ_u) (∏_{w ∈ L(i)} cos γ_w)` for leaf
`i : T.LeafNode` of a macro-tree `T`. -/
noncomputable def forkRadius {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ)
    (γ : T.InternalNode → ℝ) (i : T.LeafNode) : ℝ :=
  ρ * (∏ u ∈ T.leafRightAncestors i, Real.sin (γ u)) *
    (∏ w ∈ T.leafLeftAncestors i, Real.cos (γ w))

theorem forkRadius_def {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ)
    (γ : T.InternalNode → ℝ) (i : T.LeafNode) :
    forkRadius T ρ γ i = ρ * (∏ u ∈ T.leafRightAncestors i, Real.sin (γ u)) *
      (∏ w ∈ T.leafLeftAncestors i, Real.cos (γ w)) := rfl

/-- `forkRadius T ρ γ i` coincides with the `i`-th Cartesian component of
`hypersphericalCoord T ρ γ`. -/
theorem forkRadius_eq_hypersphericalCoord {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ)
    (γ : T.InternalNode → ℝ) (i : T.LeafNode) :
    forkRadius T ρ γ i = hypersphericalCoord T ρ γ i := by
  rw [forkRadius_def, hypersphericalCoord_apply]; ring

@[simp, grind =] theorem forkRadius_leaf {α : Type*} (a : α) (ρ : ℝ)
    (γ : (BinaryTreeShape.leaf a).InternalNode → ℝ) :
    forkRadius (.leaf a) ρ γ .here = ρ := by
  rw [forkRadius_eq_hypersphericalCoord, hypersphericalCoord_apply]; simp

@[simp, grind =] theorem forkRadius_branch_left {α : Type*} (l r : BinaryTreeShape α) (ρ : ℝ)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (i : l.LeafNode) :
    forkRadius (.branch l r) ρ γ (.left i) =
      forkRadius l (ρ * Real.cos (γ .root)) (γ ∘ .left) i := by
  rw [forkRadius_eq_hypersphericalCoord, hypersphericalCoord_branch_left,
    forkRadius_eq_hypersphericalCoord, hypersphericalCoord_def]; rfl

@[simp, grind =] theorem forkRadius_branch_right {α : Type*} (l r : BinaryTreeShape α) (ρ : ℝ)
    (γ : (BinaryTreeShape.branch l r).InternalNode → ℝ) (j : r.LeafNode) :
    forkRadius (.branch l r) ρ γ (.right j) =
      forkRadius r (ρ * Real.sin (γ .root)) (γ ∘ .right) j := by
  rw [forkRadius_eq_hypersphericalCoord, hypersphericalCoord_branch_right,
    forkRadius_eq_hypersphericalCoord, hypersphericalCoord_def]; rfl

/-- Sum of squared virtual-body radii `∑ i : T.LeafNode, ρ_i²` equals `ρ²`. -/
theorem sum_forkRadius_sq {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ) (γ : T.InternalNode → ℝ) :
    ∑ i : T.LeafNode, (forkRadius T ρ γ i) ^ 2 = ρ ^ 2 := by
  have hnorm := norm_hypersphericalCoord T ρ γ
  have hsq : ‖hypersphericalCoord T ρ γ‖ ^ 2 = ρ ^ 2 := by rw [hnorm, sq_abs]
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  simpa only [forkRadius_eq_hypersphericalCoord] using hsq

/-- Three-dimensional Cartesian position vector `(r sin θ cos φ, r sin θ sin φ, r cos θ)` of a
virtual body in spherical coordinates `(r, θ, φ)`. -/
noncomputable def forkVec3 (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

theorem forkVec3_def (r θ φ : ℝ) :
    forkVec3 r θ φ = !₂[r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] :=
  rfl

theorem forkVec3_eq_smul_colatUnitRadial (r θ φ : ℝ) :
    forkVec3 r θ φ = r • WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) := by
  ext k; fin_cases k <;>
    simp [forkVec3_def, Geometry.Sphere.colatUnitRadial_def, mul_assoc]

/-- Each leaf component of `hypersphericalCoord (attachSphericalForks T) ρ` equals the corresponding
component of `forkVec3 (forkRadius T ρ γ i) (θ i) (φ i)`. -/
theorem hypersphericalCoord_attachSphericalForks_apply {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ)
    (γ : T.InternalNode → ℝ) (θ φ : T.LeafNode → ℝ) (ℓ : (attachSphericalForks T).LeafNode) :
    hypersphericalCoord (attachSphericalForks T) ρ (sphericalForkTreeAngles T γ θ φ) ℓ =
      forkVec3 (forkRadius T ρ γ (attachSphericalForksLeafEquiv T ℓ).1)
        (θ (attachSphericalForksLeafEquiv T ℓ).1)
        (φ (attachSphericalForksLeafEquiv T ℓ).1)
        (attachSphericalForksLeafEquiv T ℓ).2 := by
  induction T generalizing ρ with
  | leaf a =>
    have hcomp := hypersphericalCoord_sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1) ρ
      (sphericalForkAngles (θ .here) (φ .here))
    simp only [sphericalForkAngles_root, sphericalForkAngles_right_root] at hcomp
    rcases ℓ with _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · change hypersphericalCoord (sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1)) ρ
          (sphericalForkAngles (θ .here) (φ .here)) (.left .here) = _
      rw [hcomp.1, attachSphericalForksLeafEquiv_leaf, leafSphericalForkEquiv_left,
        forkRadius_leaf]
      simp [forkVec3_def]
    · change hypersphericalCoord (sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1)) ρ
          (sphericalForkAngles (θ .here) (φ .here)) (.right (.left .here)) = _
      rw [hcomp.2.1, attachSphericalForksLeafEquiv_leaf, leafSphericalForkEquiv_right_left,
        forkRadius_leaf]
      simp [forkVec3_def, mul_assoc]
    · change hypersphericalCoord (sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1)) ρ
          (sphericalForkAngles (θ .here) (φ .here)) (.right (.right .here)) = _
      rw [hcomp.2.2, attachSphericalForksLeafEquiv_leaf, leafSphericalForkEquiv_right_right,
        forkRadius_leaf]
      simp [forkVec3_def, mul_assoc]
  | branch l r ihl ihr =>
    cases ℓ with
    | left i =>
      have hleft := ihl (ρ * Real.cos (γ .root)) (γ ∘ .left) (θ ∘ .left) (φ ∘ .left) i
      change hypersphericalCoord (.branch (attachSphericalForks l) (attachSphericalForks r)) ρ
          (branchAngles (γ .root)
            (sphericalForkTreeAngles l (γ ∘ .left) (θ ∘ .left) (φ ∘ .left))
            (sphericalForkTreeAngles r (γ ∘ .right) (θ ∘ .right) (φ ∘ .right))) (.left i) = _
      rw [hypersphericalCoord_branch_left, branchAngles_root]
      simp only [branchAngles_left]
      rw [hypersphericalCoord_def, PiLp.smul_apply, smul_eq_mul] at hleft
      rw [hleft, attachSphericalForksLeafEquiv_branch_left, forkRadius_branch_left]
      rfl
    | right j =>
      have hright := ihr (ρ * Real.sin (γ .root)) (γ ∘ .right) (θ ∘ .right) (φ ∘ .right) j
      change hypersphericalCoord (.branch (attachSphericalForks l) (attachSphericalForks r)) ρ
          (branchAngles (γ .root)
            (sphericalForkTreeAngles l (γ ∘ .left) (θ ∘ .left) (φ ∘ .left))
            (sphericalForkTreeAngles r (γ ∘ .right) (θ ∘ .right) (φ ∘ .right))) (.right j) = _
      rw [hypersphericalCoord_branch_right, branchAngles_root]
      simp only [branchAngles_right]
      rw [hypersphericalCoord_def, PiLp.smul_apply, smul_eq_mul] at hright
      rw [hright, attachSphericalForksLeafEquiv_branch_right, forkRadius_branch_right]
      rfl

/-- **Three-dimensional spherical-fork angular momentum**: each spherical fork `i` contributes
`L_i² = μ² r(s)⁴ (θ'(s)² + φ'(s)² sin² θ(s))` to the squared grand angular momentum. -/
theorem grandAngularSq_forkVec3 (μ : ℝ) {r θ φ : ℝ → ℝ} {s : ℝ}
    (hr : DifferentiableAt ℝ r s) (hθ : DifferentiableAt ℝ θ s) (hφ : DifferentiableAt ℝ φ s) :
    grandAngularSq (forkVec3 (r s) (θ s) (φ s))
        (μ • deriv (fun τ ↦ forkVec3 (r τ) (θ τ) (φ τ)) s) =
      μ ^ 2 * (r s) ^ 4 * ((deriv θ s) ^ 2 + (deriv φ s) ^ 2 * (Real.sin (θ s)) ^ 2) := by
  simp_rw [forkVec3_eq_smul_colatUnitRadial]
  exact grandAngularSq_colatitude μ hr hθ hφ

/-- Left-branch collective radius `ρ_{γ L} = √(∑_{i ∈ leftLeaves v} r_i²)` at an internal node `v`
of a macro-tree `T`. -/
noncomputable def branchLeftRadius {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) : ℝ :=
  √(∑ i ∈ T.leftLeaves v, (r i) ^ 2)

/-- Right-branch collective radius `ρ_{γ R} = √(∑_{j ∈ rightLeaves v} r_j²)` at an internal node
`v` of a macro-tree `T`. -/
noncomputable def branchRightRadius {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) : ℝ :=
  √(∑ j ∈ T.rightLeaves v, (r j) ^ 2)

/-- Subtree collective radius `ρ_γ = √(∑_{ℓ ∈ subtreeLeaves v} r_ℓ²)` at an internal node `v`
of a macro-tree `T`. -/
noncomputable def nodeSubtreeRadius {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) : ℝ :=
  √(∑ ℓ ∈ T.subtreeLeaves v, (r ℓ) ^ 2)

theorem branchLeftRadius_def {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) :
    branchLeftRadius T r v = √(∑ i ∈ T.leftLeaves v, (r i) ^ 2) := rfl

theorem branchRightRadius_def {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) :
    branchRightRadius T r v = √(∑ j ∈ T.rightLeaves v, (r j) ^ 2) := rfl

theorem nodeSubtreeRadius_def {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) :
    nodeSubtreeRadius T r v = √(∑ ℓ ∈ T.subtreeLeaves v, (r ℓ) ^ 2) := rfl

@[simp, grind =] theorem branchLeftRadius_sq {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) :
    (branchLeftRadius T r v) ^ 2 = ∑ i ∈ T.leftLeaves v, (r i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem branchRightRadius_sq {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) :
    (branchRightRadius T r v) ^ 2 = ∑ j ∈ T.rightLeaves v, (r j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem nodeSubtreeRadius_sq {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) :
    (nodeSubtreeRadius T r v) ^ 2 = ∑ ℓ ∈ T.subtreeLeaves v, (r ℓ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Pythagorean splitting `ρ_γ² = ρ_{γ L}² + ρ_{γ R}²` at every internal node `v`. -/
theorem nodeSubtreeRadius_sq_eq_add {α : Type*} (T : BinaryTreeShape α)
    (r : T.LeafNode → ℝ) (v : T.InternalNode) :
    (nodeSubtreeRadius T r v) ^ 2 =
      (branchLeftRadius T r v) ^ 2 + (branchRightRadius T r v) ^ 2 := by
  rw [nodeSubtreeRadius_sq, branchLeftRadius_sq, branchRightRadius_sq, T.subtreeLeaves_def,
    Finset.sum_union (T.disjoint_leftLeaves_rightLeaves v)]

/-- Evaluation of `(nodeSubtreeRadius T (forkRadius T ρ γ) v)²`. -/
theorem nodeSubtreeRadius_forkRadius_sq {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ)
    (γ : T.InternalNode → ℝ) (v : T.InternalNode) :
    (nodeSubtreeRadius T (forkRadius T ρ γ) v) ^ 2 =
      ρ ^ 2 * (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) := by
  rw [nodeSubtreeRadius_sq]
  simpa only [forkRadius_eq_hypersphericalCoord] using
    sum_subtreeLeaves_hypersphericalCoord_sq T ρ γ v

/-- Left-branch projection identity `ρ_{γ L}² = ρ_γ² cos² γ_v`. -/
theorem branchLeftRadius_forkRadius_sq {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ)
    (γ : T.InternalNode → ℝ) (v : T.InternalNode) :
    (branchLeftRadius T (forkRadius T ρ γ) v) ^ 2 =
      (nodeSubtreeRadius T (forkRadius T ρ γ) v) ^ 2 * (Real.cos (γ v)) ^ 2 := by
  rw [branchLeftRadius_sq, nodeSubtreeRadius_forkRadius_sq]
  simpa only [forkRadius_eq_hypersphericalCoord] using sum_leftLeaves_hypersphericalCoord_sq T ρ γ v

/-- Right-branch projection identity `ρ_{γ R}² = ρ_γ² sin² γ_v`. -/
theorem branchRightRadius_forkRadius_sq {α : Type*} (T : BinaryTreeShape α) (ρ : ℝ)
    (γ : T.InternalNode → ℝ) (v : T.InternalNode) :
    (branchRightRadius T (forkRadius T ρ γ) v) ^ 2 =
      (nodeSubtreeRadius T (forkRadius T ρ γ) v) ^ 2 * (Real.sin (γ v)) ^ 2 := by
  rw [branchRightRadius_sq, nodeSubtreeRadius_forkRadius_sq]
  simpa only [forkRadius_eq_hypersphericalCoord] using
    sum_rightLeaves_hypersphericalCoord_sq T ρ γ v

/-- Identity `csc² γ_v = ρ_γ² / ρ_{γ R}²` when `sin γ_v ≠ 0` and `ρ_γ ≠ 0`. -/
theorem inv_sin_sq_eq_nodeSubtreeRadius_div_branchRightRadius {α : Type*} (T : BinaryTreeShape α)
    {ρ : ℝ} (hρ : ρ ≠ 0) (γ : T.InternalNode → ℝ)
    (hγ : ∀ w, Real.cos (γ w) ≠ 0 ∧ Real.sin (γ w) ≠ 0) (v : T.InternalNode) :
    ((Real.sin (γ v)) ^ 2)⁻¹ =
      (nodeSubtreeRadius T (forkRadius T ρ γ) v) ^ 2 /
        (branchRightRadius T (forkRadius T ρ γ) v) ^ 2 := by
  have hsub : (nodeSubtreeRadius T (forkRadius T ρ γ) v) ^ 2 ≠ 0 := by
    rw [nodeSubtreeRadius_forkRadius_sq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hρ)
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero 2 (hγ u).2))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero 2 (hγ w).1)
  rw [branchRightRadius_forkRadius_sq, div_mul_eq_div_div, div_self hsub, one_div]

/-- Identity `sec² γ_v = ρ_γ² / ρ_{γ L}²` when `cos γ_v ≠ 0` and `ρ_γ ≠ 0`. -/
theorem inv_cos_sq_eq_nodeSubtreeRadius_div_branchLeftRadius {α : Type*} (T : BinaryTreeShape α)
    {ρ : ℝ} (hρ : ρ ≠ 0) (γ : T.InternalNode → ℝ)
    (hγ : ∀ w, Real.cos (γ w) ≠ 0 ∧ Real.sin (γ w) ≠ 0) (v : T.InternalNode) :
    ((Real.cos (γ v)) ^ 2)⁻¹ =
      (nodeSubtreeRadius T (forkRadius T ρ γ) v) ^ 2 /
        (branchLeftRadius T (forkRadius T ρ γ) v) ^ 2 := by
  have hsub : (nodeSubtreeRadius T (forkRadius T ρ γ) v) ^ 2 ≠ 0 := by
    rw [nodeSubtreeRadius_forkRadius_sq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hρ)
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero 2 (hγ u).2))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero 2 (hγ w).1)
  rw [branchLeftRadius_forkRadius_sq, div_mul_eq_div_div, div_self hsub, one_div]

/-- On the principal quadrant `0 < ρ` and `γ w ∈ (0, π / 2)`, `γ_v = arctan(ρ_{γ R} / ρ_{γ L})`. -/
theorem arctan_branchRightRadius_div_branchLeftRadius {α : Type*} (T : BinaryTreeShape α)
    {ρ : ℝ} (hρ : 0 < ρ) {γ : T.InternalNode → ℝ}
    (hγ : ∀ w, γ w ∈ Set.Ioo 0 (Real.pi / 2)) (v : T.InternalNode) :
    Real.arctan
        (branchRightRadius T (forkRadius T ρ γ) v /
          branchLeftRadius T (forkRadius T ρ γ) v) = γ v := by
  have hcos_pos : ∀ w, 0 < Real.cos (γ w) := fun w ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hγ w).1, Real.pi_pos], (hγ w).2⟩
  have hsin_pos : ∀ w, 0 < Real.sin (γ w) := fun w ↦
    Real.sin_pos_of_mem_Ioo ⟨(hγ w).1, by linarith [(hγ w).2, Real.pi_pos]⟩
  have hsub_pos : 0 < nodeSubtreeRadius T (forkRadius T ρ γ) v := by
    rw [nodeSubtreeRadius_def]; refine Real.sqrt_pos.mpr ?_
    rw [← nodeSubtreeRadius_sq, nodeSubtreeRadius_forkRadius_sq]
    exact mul_pos (mul_pos (sq_pos_of_pos hρ)
      (Finset.prod_pos fun u _ ↦ sq_pos_of_pos (hsin_pos u)))
      (Finset.prod_pos fun w _ ↦ sq_pos_of_pos (hcos_pos w))
  have hLn : 0 ≤ branchLeftRadius T (forkRadius T ρ γ) v := Real.sqrt_nonneg _
  have hL : branchLeftRadius T (forkRadius T ρ γ) v =
      nodeSubtreeRadius T (forkRadius T ρ γ) v * Real.cos (γ v) := by
    rw [← Real.sqrt_sq (mul_nonneg hsub_pos.le (hcos_pos v).le), mul_pow,
      ← branchLeftRadius_forkRadius_sq, Real.sqrt_sq hLn]
  have hRn : 0 ≤ branchRightRadius T (forkRadius T ρ γ) v := Real.sqrt_nonneg _
  have hR : branchRightRadius T (forkRadius T ρ γ) v =
      nodeSubtreeRadius T (forkRadius T ρ γ) v * Real.sin (γ v) := by
    rw [← Real.sqrt_sq (mul_nonneg hsub_pos.le (hsin_pos v).le), mul_pow,
      ← branchRightRadius_forkRadius_sq, Real.sqrt_sq hRn]
  rw [hR, hL, mul_div_mul_left _ _ hsub_pos.ne', ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith [(hγ v).1, Real.pi_pos]) (hγ v).2

end RadiiAndForkAngularMomentum

/-! ### 3. Additional-Node Relative Angular Momentum and Theorem 2 Decomposition -/

section NodeAngularMomentumAndDecomposition

private lemma hasDerivAt_euclidean_fin_iff {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt u u' t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ u s i) (u' i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt]; rfl

/-- Three-dimensional relative vector `ρ_γ = (ρ_{γ R}, ρ_{γ L}, 0)` associated with an additional
node `γ` of a hyperspherical tree. -/
noncomputable def nodeRelVec3 (rL rR : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[rR, rL, 0]

theorem nodeRelVec3_def (rL rR : ℝ) : nodeRelVec3 rL rR = !₂[rR, rL, 0] := rfl

/-- **Three-dimensional relative node angular momentum**: for differentiable branch radii `rL, rR`
at `s`, `Λ²(ρ_γ(s), μ ρ_γ'(s)) = μ² (rR'(s) rL(s) - rR(s) rL'(s))²`. -/
theorem grandAngularSq_nodeRelVec3 (μ : ℝ) {rL rR : ℝ → ℝ} {s : ℝ}
    (hrL : DifferentiableAt ℝ rL s) (hrR : DifferentiableAt ℝ rR s) :
    grandAngularSq (nodeRelVec3 (rL s) (rR s))
        (μ • deriv (fun τ ↦ nodeRelVec3 (rL τ) (rR τ)) s) =
      μ ^ 2 * (deriv rR s * rL s - rR s * deriv rL s) ^ 2 := by
  have hd : HasDerivAt (fun τ ↦ nodeRelVec3 (rL τ) (rR τ))
      !₂[deriv rR s, deriv rL s, 0] s := by
    rw [hasDerivAt_euclidean_fin_iff]
    intro k; fin_cases k
    · simpa [nodeRelVec3_def] using hrR.hasDerivAt
    · simpa [nodeRelVec3_def] using hrL.hasDerivAt
    · simpa [nodeRelVec3_def] using hasDerivAt_const s (0 : ℝ)
  rw [hd.deriv, grandAngularSq_def]
  simp only [Fin.sum_univ_three, grandAngularTensor_apply, nodeRelVec3_def,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℝ) (s : ℝ) (hf : ∀ i ∈ S, DifferentiableAt ℝ (f i) s) :
    DifferentiableAt ℝ (fun τ ↦ ∏ i ∈ S, f i τ) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfun : (fun τ ↦ ∏ i ∈ insert a S, f i τ) = fun τ ↦ f a τ * ∏ i ∈ S, f i τ :=
      funext fun τ ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_hasDerivAt_of_ne_zero {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) (hfs : f s ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ |f s| = ε * f s ∧
      HasDerivAt (fun τ ↦ |f τ|) (ε * f') s := by
  rcases lt_or_gt_of_ne hfs with hneg | hpos
  · refine ⟨-1, Or.inr rfl, by rw [abs_of_neg hneg]; ring, ?_⟩
    have hev : (fun τ ↦ |f τ|) =ᶠ[𝓝 s] fun τ ↦ -f τ :=
      (hf.continuousAt.eventually (Iio_mem_nhds hneg)).mono fun τ hτ ↦ abs_of_neg hτ
    exact (hf.neg.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · refine ⟨1, Or.inl rfl, by rw [abs_of_pos hpos]; ring, ?_⟩
    have hev : (fun τ ↦ |f τ|) =ᶠ[𝓝 s] f :=
      (hf.continuousAt.eventually (Ioi_mem_nhds hpos)).mono fun τ hτ ↦ abs_of_pos hτ
    exact (hf.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- **Relative node angular momentum in branch-radius coordinates**: when `ρ(s) ≠ 0` and
`cos γ_w(s) ≠ 0`, `sin γ_w(s) ≠ 0` for all internal nodes `w` of `T`, the relative
three-dimensional angular momentum `L_v²` at `v : T.InternalNode` evaluates to
`μ² ρ_v(s)⁴ (γ_v'(s))²`. -/
theorem grandAngularSq_nodeRelVec3_branchRadius {α : Type*} (μ : ℝ) (T : BinaryTreeShape α)
    {ρ : ℝ → ℝ} {γ : T.InternalNode → ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (hγ : ∀ w, DifferentiableAt ℝ (γ w) s)
    (hρs : ρ s ≠ 0) (hγs : ∀ w, Real.cos (γ w s) ≠ 0 ∧ Real.sin (γ w s) ≠ 0)
    (v : T.InternalNode) :
    let rL := fun τ ↦ branchLeftRadius T (forkRadius T (ρ τ) fun w ↦ γ w τ) v
    let rR := fun τ ↦ branchRightRadius T (forkRadius T (ρ τ) fun w ↦ γ w τ) v
    grandAngularSq (nodeRelVec3 (rL s) (rR s))
        (μ • deriv (fun τ ↦ nodeRelVec3 (rL τ) (rR τ)) s) =
      μ ^ 2 * (nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 4 *
        (deriv (γ v) s) ^ 2 := by
  intro rL rR
  set amp : ℝ → ℝ := fun τ ↦
    ρ τ * (∏ u ∈ T.nodeRightAncestors v, Real.sin (γ u τ)) *
      (∏ w ∈ T.nodeLeftAncestors v, Real.cos (γ w τ))
  have hamp_diff : DifferentiableAt ℝ amp s :=
    (hρ.mul (differentiableAt_finset_prod _ _ s fun u _ ↦ (hγ u).sin)).mul
      (differentiableAt_finset_prod _ _ s fun w _ ↦ (hγ w).cos)
  have hamp_ne : amp s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hρs (Finset.prod_ne_zero_iff.mpr fun u _ ↦ (hγs u).2))
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hγs w).1)
  have hamp_sq : ∀ τ, (nodeSubtreeRadius T (forkRadius T (ρ τ) fun w ↦ γ w τ) v) ^ 2 =
      (amp τ) ^ 2 := fun τ ↦ by
    rw [nodeSubtreeRadius_forkRadius_sq]; dsimp only [amp]
    rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hrL_abs : rL = fun τ ↦ |amp τ * Real.cos (γ v τ)| := funext fun τ ↦ by
    dsimp only [rL]; rw [branchLeftRadius_def, ← branchLeftRadius_sq,
      branchLeftRadius_forkRadius_sq, hamp_sq, ← mul_pow, Real.sqrt_sq_eq_abs]
  have hrR_abs : rR = fun τ ↦ |amp τ * Real.sin (γ v τ)| := funext fun τ ↦ by
    dsimp only [rR]; rw [branchRightRadius_def, ← branchRightRadius_sq,
      branchRightRadius_forkRadius_sq, hamp_sq, ← mul_pow, Real.sqrt_sq_eq_abs]
  obtain ⟨εL, hεL, habsL, hdL⟩ := abs_hasDerivAt_of_ne_zero
    (hamp_diff.hasDerivAt.mul (hγ v).hasDerivAt.cos) (mul_ne_zero hamp_ne (hγs v).1)
  obtain ⟨εR, hεR, habsR, hdR⟩ := abs_hasDerivAt_of_ne_zero
    (hamp_diff.hasDerivAt.mul (hγ v).hasDerivAt.sin) (mul_ne_zero hamp_ne (hγs v).2)
  dsimp only [Pi.mul_apply] at hdL hdR habsL habsR
  rw [← hrL_abs] at hdL; rw [← hrR_abs] at hdR
  rw [grandAngularSq_nodeRelVec3 μ hdL.differentiableAt hdR.differentiableAt,
    hdL.deriv, hdR.deriv, hrL_abs, hrR_abs]
  dsimp only
  rw [habsL, habsR]
  have hεL_sq : εL ^ 2 = 1 := by rcases hεL with rfl | rfl <;> norm_num
  have hεR_sq : εR ^ 2 = 1 := by rcases hεR with rfl | rfl <;> norm_num
  have hsub4 : (nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 4 = (amp s) ^ 4 := by
    calc (nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 4
        = ((nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 2) ^ 2 := by ring
      _ = ((amp s) ^ 2) ^ 2 := by rw [hamp_sq]
      _ = (amp s) ^ 4 := by ring
  rw [hsub4]
  set da := deriv amp s; set dγ := deriv (γ v) s
  have hcalc : (εR * (da * Real.sin (γ v s) + amp s * (Real.cos (γ v s) * dγ))) *
        (εL * (amp s * Real.cos (γ v s))) -
      (εR * (amp s * Real.sin (γ v s))) *
        (εL * (da * Real.cos (γ v s) + amp s * (-Real.sin (γ v s) * dγ))) =
      (εL * εR) * (amp s) ^ 2 * dγ * ((Real.cos (γ v s)) ^ 2 + (Real.sin (γ v s)) ^ 2) := by
    ring
  rw [hcalc, Real.cos_sq_add_sin_sq, mul_one, mul_pow, mul_pow, mul_pow, hεL_sq, hεR_sq]; ring

private lemma default_leafNode_eq_here {α : Type*} (a : α) :
    (default : (BinaryTreeShape.leaf a).LeafNode) = .here := rfl

private lemma sum_leafNode_branch {α M : Type*} [AddCommMonoid M]
    (l r : BinaryTreeShape α) (f : (BinaryTreeShape.branch l r).LeafNode → M) :
    ∑ ℓ, f ℓ = (∑ i : l.LeafNode, f (.left i)) + ∑ j : r.LeafNode, f (.right j) := by
  rw [← (l.leafEquivSum r).symm.sum_comp, Fintype.sum_sum_type]; rfl

private lemma sum_internalNode_branch {α M : Type*} [AddCommMonoid M]
    (l r : BinaryTreeShape α) (g : (BinaryTreeShape.branch l r).InternalNode → M) :
    ∑ v, g v = g .root + (∑ u : l.InternalNode, g (.left u)) +
      ∑ w : r.InternalNode, g (.right w) := by
  rw [← (l.internalEquivUnitSum r).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, add_assoc]; rfl

/-- Inductive decomposition of `treeAngularSpeedSq` on `attachSphericalForks T` into
`T.LeafNode` spherical-fork terms and `T.InternalNode` relative terms. -/
theorem treeAngularSpeedSq_attachSphericalForks {α : Type*} (T : BinaryTreeShape α)
    (γ γ' : T.InternalNode → ℝ) (θ θ' φ φ' : T.LeafNode → ℝ) :
    treeAngularSpeedSq (attachSphericalForks T)
        (sphericalForkTreeAngles T γ θ φ) (sphericalForkTreeAngles T γ' θ' φ') =
      (∑ i : T.LeafNode, ((θ' i) ^ 2 + (φ' i) ^ 2 * (Real.sin (θ i)) ^ 2) *
        (∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w)) ^ 2)) +
      ∑ v : T.InternalNode, (γ' v) ^ 2 *
        (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u)) ^ 2) *
        (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w)) ^ 2) := by
  induction T with
  | leaf a =>
    change treeAngularSpeedSq
        (sphericalForkTree3 (α := α × Fin 3) (a, 2) (a, 0) (a, 1))
        (sphericalForkAngles (θ .here) (φ .here))
        (sphericalForkAngles (θ' .here) (φ' .here)) = _
    rw [treeAngularSpeedSq_sphericalForkTree3]
    simp [sphericalForkAngles_root, sphericalForkAngles_right_root, default_leafNode_eq_here]
  | branch l r ihl ihr =>
    change treeAngularSpeedSq (.branch (attachSphericalForks l) (attachSphericalForks r))
        (branchAngles (γ .root)
          (sphericalForkTreeAngles l (γ ∘ .left) (θ ∘ .left) (φ ∘ .left))
          (sphericalForkTreeAngles r (γ ∘ .right) (θ ∘ .right) (φ ∘ .right)))
        (branchAngles (γ' .root)
          (sphericalForkTreeAngles l (γ' ∘ .left) (θ' ∘ .left) (φ' ∘ .left))
          (sphericalForkTreeAngles r (γ' ∘ .right) (θ' ∘ .right) (φ' ∘ .right))) = _
    rw [treeAngularSpeedSq_branch, branchAngles_root, branchAngles_root, branchAngles_comp_left,
      branchAngles_comp_left, branchAngles_comp_right, branchAngles_comp_right,
      ihl (γ ∘ .left) (γ' ∘ .left) (θ ∘ .left) (θ' ∘ .left) (φ ∘ .left) (φ' ∘ .left),
      ihr (γ ∘ .right) (γ' ∘ .right) (θ ∘ .right) (θ' ∘ .right) (φ ∘ .right) (φ' ∘ .right),
      sum_leafNode_branch l r, sum_internalNode_branch l r]
    have hleafL : (∑ i : l.LeafNode, ((θ' (.left i)) ^ 2 +
          (φ' (.left i)) ^ 2 * (Real.sin (θ (.left i))) ^ 2) *
          (∏ u ∈ (BinaryTreeShape.branch l r).leafRightAncestors (.left i), (Real.sin (γ u)) ^ 2) *
          (∏ w ∈ (BinaryTreeShape.branch l r).leafLeftAncestors (.left i),
            (Real.cos (γ w)) ^ 2)) =
        (Real.cos (γ .root)) ^ 2 * ∑ i : l.LeafNode, (((θ' ∘ .left) i) ^ 2 +
          ((φ' ∘ .left) i) ^ 2 * (Real.sin ((θ ∘ .left) i)) ^ 2) *
          (∏ u ∈ l.leafRightAncestors i, (Real.sin ((γ ∘ .left) u)) ^ 2) *
          (∏ w ∈ l.leafLeftAncestors i, (Real.cos ((γ ∘ .left) w)) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [leafRightAncestors_left, leafLeftAncestors_left, Finset.prod_insert (by simp),
        Finset.prod_map, Finset.prod_map]
      dsimp only [Function.Embedding.coeFn_mk, Function.comp_apply]; ring
    have hleafR : (∑ j : r.LeafNode, ((θ' (.right j)) ^ 2 +
          (φ' (.right j)) ^ 2 * (Real.sin (θ (.right j))) ^ 2) *
          (∏ u ∈ (BinaryTreeShape.branch l r).leafRightAncestors (.right j),
            (Real.sin (γ u)) ^ 2) *
          (∏ w ∈ (BinaryTreeShape.branch l r).leafLeftAncestors (.right j),
            (Real.cos (γ w)) ^ 2)) =
        (Real.sin (γ .root)) ^ 2 * ∑ j : r.LeafNode, (((θ' ∘ .right) j) ^ 2 +
          ((φ' ∘ .right) j) ^ 2 * (Real.sin ((θ ∘ .right) j)) ^ 2) *
          (∏ u ∈ r.leafRightAncestors j, (Real.sin ((γ ∘ .right) u)) ^ 2) *
          (∏ w ∈ r.leafLeftAncestors j, (Real.cos ((γ ∘ .right) w)) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leafRightAncestors_right, leafLeftAncestors_right, Finset.prod_insert (by simp),
        Finset.prod_map, Finset.prod_map]
      dsimp only [Function.Embedding.coeFn_mk, Function.comp_apply]; ring
    have hnodeL : (∑ u : l.InternalNode, (γ' (.left u)) ^ 2 *
          (∏ u' ∈ (BinaryTreeShape.branch l r).nodeRightAncestors (.left u),
            (Real.sin (γ u')) ^ 2) *
          (∏ w' ∈ (BinaryTreeShape.branch l r).nodeLeftAncestors (.left u),
            (Real.cos (γ w')) ^ 2)) =
        (Real.cos (γ .root)) ^ 2 * ∑ u : l.InternalNode, ((γ' ∘ .left) u) ^ 2 *
          (∏ u' ∈ l.nodeRightAncestors u, (Real.sin ((γ ∘ .left) u')) ^ 2) *
          (∏ w' ∈ l.nodeLeftAncestors u, (Real.cos ((γ ∘ .left) w')) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [nodeRightAncestors_left, nodeLeftAncestors_left, Finset.prod_insert (by simp),
        Finset.prod_map, Finset.prod_map]
      dsimp only [Function.Embedding.coeFn_mk, Function.comp_apply]; ring
    have hnodeR : (∑ w : r.InternalNode, (γ' (.right w)) ^ 2 *
          (∏ u' ∈ (BinaryTreeShape.branch l r).nodeRightAncestors (.right w),
            (Real.sin (γ u')) ^ 2) *
          (∏ w' ∈ (BinaryTreeShape.branch l r).nodeLeftAncestors (.right w),
            (Real.cos (γ w')) ^ 2)) =
        (Real.sin (γ .root)) ^ 2 * ∑ w : r.InternalNode, ((γ' ∘ .right) w) ^ 2 *
          (∏ u' ∈ r.nodeRightAncestors w, (Real.sin ((γ ∘ .right) u')) ^ 2) *
          (∏ w' ∈ r.nodeLeftAncestors w, (Real.cos ((γ ∘ .right) w')) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [nodeRightAncestors_right, nodeLeftAncestors_right, Finset.prod_insert (by simp),
        Finset.prod_map, Finset.prod_map]
      dsimp only [Function.Embedding.coeFn_mk, Function.comp_apply]; ring
    rw [hleafL, hleafR, hnodeL, hnodeR, nodeRightAncestors_root, nodeLeftAncestors_root,
      Finset.prod_empty, Finset.prod_empty]
    ring

private lemma differentiableAt_sphericalForkTreeAngles {α : Type*} (T : BinaryTreeShape α)
    {γ : T.InternalNode → ℝ → ℝ} {θ φ : T.LeafNode → ℝ → ℝ} {s : ℝ}
    (hγ : ∀ w, DifferentiableAt ℝ (γ w) s)
    (hθ : ∀ i, DifferentiableAt ℝ (θ i) s) (hφ : ∀ i, DifferentiableAt ℝ (φ i) s)
    (z : (attachSphericalForks T).InternalNode) :
    DifferentiableAt ℝ
      (fun τ ↦ sphericalForkTreeAngles T (fun w ↦ γ w τ) (fun i ↦ θ i τ) (fun i ↦ φ i τ) z) s := by
  induction T with
  | leaf a =>
    rcases z with _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact hθ .here
    · exact hφ .here
  | branch l r ihl ihr =>
    rcases z with _ | u | w
    · exact hγ .root
    · exact ihl (fun u' ↦ hγ (.left u')) (fun i ↦ hθ (.left i)) (fun i ↦ hφ (.left i)) u
    · exact ihr (fun w' ↦ hγ (.right w')) (fun j ↦ hθ (.right j)) (fun j ↦ hφ (.right j)) w

private lemma deriv_sphericalForkTreeAngles {α : Type*} (T : BinaryTreeShape α)
    {γ : T.InternalNode → ℝ → ℝ} {θ φ : T.LeafNode → ℝ → ℝ} {s : ℝ}
    (z : (attachSphericalForks T).InternalNode) :
    deriv (fun τ ↦ sphericalForkTreeAngles T (fun w ↦ γ w τ) (fun i ↦ θ i τ) (fun i ↦ φ i τ) z) s =
      sphericalForkTreeAngles T (fun w ↦ deriv (γ w) s) (fun i ↦ deriv (θ i) s)
        (fun i ↦ deriv (φ i) s) z := by
  induction T with
  | leaf a =>
    rcases z with _ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  | branch l r ihl ihr =>
    rcases z with _ | u | w
    · rfl
    · exact ihl u
    · exact ihr w

/-- **Spherical-fork tree decomposition of squared grand angular momentum**: in any hyperspherical
tree `attachSphericalForks T` obtained by attaching spherical forks to the leaves of `T`, the
squared grand angular momentum `Λ²` decomposes into the `N - 1` virtual-body `3`D angular momenta
`L_i²` and `N - 2` relative node `3`D angular momenta `L_v²`, weighted by products of `csc²` (for
right ancestors) and `sec²` (for left ancestors) along paths to the root. -/
theorem grandAngularSq_eq_sum_fork_add_sum_node {α : Type*} (μ : ℝ) (T : BinaryTreeShape α)
    {ρ : ℝ → ℝ} {γ : T.InternalNode → ℝ → ℝ} {θ φ : T.LeafNode → ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (hγ : ∀ w, DifferentiableAt ℝ (γ w) s)
    (hθ : ∀ i, DifferentiableAt ℝ (θ i) s) (hφ : ∀ i, DifferentiableAt ℝ (φ i) s)
    (hρs : ρ s ≠ 0) (hγs : ∀ w, Real.cos (γ w s) ≠ 0 ∧ Real.sin (γ w s) ≠ 0) :
    let Γ := fun τ ↦ sphericalForkTreeAngles T (fun w ↦ γ w τ) (fun i ↦ θ i τ) (fun i ↦ φ i τ)
    let rFork := fun i τ ↦ forkRadius T (ρ τ) (fun w ↦ γ w τ) i
    let LForkSq := fun i ↦
      grandAngularSq (forkVec3 (rFork i s) (θ i s) (φ i s))
        (μ • deriv (fun τ ↦ forkVec3 (rFork i τ) (θ i τ) (φ i τ)) s)
    let rL := fun v τ ↦ branchLeftRadius T (forkRadius T (ρ τ) fun w ↦ γ w τ) v
    let rR := fun v τ ↦ branchRightRadius T (forkRadius T (ρ τ) fun w ↦ γ w τ) v
    let LNodeSq := fun v ↦
      grandAngularSq (nodeRelVec3 (rL v s) (rR v s))
        (μ • deriv (fun τ ↦ nodeRelVec3 (rL v τ) (rR v τ)) s)
    grandAngularSq (hypersphericalCoord (attachSphericalForks T) (ρ s) (Γ s))
        (μ • deriv (fun τ ↦ hypersphericalCoord (attachSphericalForks T) (ρ τ) (Γ τ)) s) =
      (∑ i : T.LeafNode, LForkSq i *
        (∏ u ∈ T.leafRightAncestors i, ((Real.sin (γ u s)) ^ 2)⁻¹) *
        (∏ w ∈ T.leafLeftAncestors i, ((Real.cos (γ w s)) ^ 2)⁻¹)) +
      ∑ v : T.InternalNode, LNodeSq v *
        (∏ u ∈ T.nodeRightAncestors v, ((Real.sin (γ u s)) ^ 2)⁻¹) *
        (∏ w ∈ T.nodeLeftAncestors v, ((Real.cos (γ w s)) ^ 2)⁻¹) := by
  intro Γ rFork LForkSq rL rR LNodeSq
  have hΓ_diff : ∀ z : (attachSphericalForks T).InternalNode,
      DifferentiableAt ℝ (fun τ ↦ Γ τ z) s :=
    differentiableAt_sphericalForkTreeAngles T hγ hθ hφ
  have hrFork_diff : ∀ i : T.LeafNode, DifferentiableAt ℝ (rFork i) s := fun i ↦
    (hρ.mul (differentiableAt_finset_prod _ _ s fun u _ ↦ (hγ u).sin)).mul
      (differentiableAt_finset_prod _ _ s fun w _ ↦ (hγ w).cos)
  have hΓ_deriv : ∀ z : (attachSphericalForks T).InternalNode,
      deriv (fun τ ↦ Γ τ z) s =
        sphericalForkTreeAngles T (fun w ↦ deriv (γ w) s) (fun i ↦ deriv (θ i) s)
          (fun i ↦ deriv (φ i) s) z :=
    deriv_sphericalForkTreeAngles T
  rw [grandAngularSq_hypersphericalCoord μ (attachSphericalForks T) hρ hΓ_diff,
    show (fun z ↦ deriv (fun τ ↦ Γ τ z) s) =
      sphericalForkTreeAngles T (fun w ↦ deriv (γ w) s) (fun i ↦ deriv (θ i) s)
        (fun i ↦ deriv (φ i) s) from funext hΓ_deriv,
    treeAngularSpeedSq_attachSphericalForks, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [LForkSq]
    rw [grandAngularSq_forkVec3 μ (hrFork_diff i) (hθ i) (hφ i)]
    have hrFork4 : (rFork i s) ^ 4 =
        (ρ s) ^ 4 * (∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u s)) ^ 4) *
          (∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w s)) ^ 4) := by
      dsimp only [rFork, forkRadius]
      rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    rw [hrFork4]
    have hsin_prod : (∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u s)) ^ 4) *
        (∏ u ∈ T.leafRightAncestors i, ((Real.sin (γ u s)) ^ 2)⁻¹) =
        ∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u s)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hsu : Real.sin (γ u s) ≠ 0 := (hγs u).2; field_simp [hsu]
    have hcos_prod : (∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w s)) ^ 4) *
        (∏ w ∈ T.leafLeftAncestors i, ((Real.cos (γ w s)) ^ 2)⁻¹) =
        ∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w s)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hcw : Real.cos (γ w s) ≠ 0 := (hγs w).1; field_simp [hcw]
    symm
    calc μ ^ 2 * ((ρ s) ^ 4 * (∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u s)) ^ 4) *
          (∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w s)) ^ 4)) *
          ((deriv (θ i) s) ^ 2 + (deriv (φ i) s) ^ 2 * (Real.sin (θ i s)) ^ 2) *
          (∏ u ∈ T.leafRightAncestors i, ((Real.sin (γ u s)) ^ 2)⁻¹) *
          (∏ w ∈ T.leafLeftAncestors i, ((Real.cos (γ w s)) ^ 2)⁻¹)
        = μ ^ 2 * (ρ s) ^ 4 * ((deriv (θ i) s) ^ 2 + (deriv (φ i) s) ^ 2 * (Real.sin (θ i s)) ^ 2) *
          ((∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u s)) ^ 4) *
            (∏ u ∈ T.leafRightAncestors i, ((Real.sin (γ u s)) ^ 2)⁻¹)) *
          ((∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w s)) ^ 4) *
            (∏ w ∈ T.leafLeftAncestors i, ((Real.cos (γ w s)) ^ 2)⁻¹)) := by ring
      _ = μ ^ 2 * (ρ s) ^ 4 *
          (((deriv (θ i) s) ^ 2 + (deriv (φ i) s) ^ 2 * (Real.sin (θ i s)) ^ 2) *
          (∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u s)) ^ 2) *
          (∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w s)) ^ 2)) := by
        rw [hsin_prod, hcos_prod]; ring
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [LNodeSq]
    rw [grandAngularSq_nodeRelVec3_branchRadius μ T hρ hγ hρs hγs v]
    have hsub4 : (nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 4 =
        (ρ s) ^ 4 * (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 4) *
          (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 4) := by
      calc (nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 4
          = ((nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 2) ^ 2 := by ring
        _ = ((ρ s) ^ 2 * (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 2) *
              (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 2)) ^ 2 := by
            rw [nodeSubtreeRadius_forkRadius_sq]
        _ = (ρ s) ^ 4 * (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 4) *
              (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 4) := by
            simp_rw [mul_pow, ← Finset.prod_pow, ← pow_mul]
    rw [hsub4]
    have hsin_prod : (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 4) *
        (∏ u ∈ T.nodeRightAncestors v, ((Real.sin (γ u s)) ^ 2)⁻¹) =
        ∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hsu : Real.sin (γ u s) ≠ 0 := (hγs u).2; field_simp [hsu]
    have hcos_prod : (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 4) *
        (∏ w ∈ T.nodeLeftAncestors v, ((Real.cos (γ w s)) ^ 2)⁻¹) =
        ∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hcw : Real.cos (γ w s) ≠ 0 := (hγs w).1; field_simp [hcw]
    symm
    calc μ ^ 2 * ((ρ s) ^ 4 * (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 4) *
          (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 4)) * (deriv (γ v) s) ^ 2 *
          (∏ u ∈ T.nodeRightAncestors v, ((Real.sin (γ u s)) ^ 2)⁻¹) *
          (∏ w ∈ T.nodeLeftAncestors v, ((Real.cos (γ w s)) ^ 2)⁻¹)
        = μ ^ 2 * (ρ s) ^ 4 * (deriv (γ v) s) ^ 2 *
          ((∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 4) *
            (∏ u ∈ T.nodeRightAncestors v, ((Real.sin (γ u s)) ^ 2)⁻¹)) *
          ((∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 4) *
            (∏ w ∈ T.nodeLeftAncestors v, ((Real.cos (γ w s)) ^ 2)⁻¹)) := by ring
      _ = μ ^ 2 * (ρ s) ^ 4 * ((deriv (γ v) s) ^ 2 *
          (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 2) *
          (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 2)) := by
        rw [hsin_prod, hcos_prod]; ring

/-- Radius-ratio form of the spherical-fork tree decomposition:
`Λ² = ∑_i L_i² (ρ / ρ_i)² + ∑_v L_v² (ρ / ρ_v)²`. -/
theorem grandAngularSq_eq_sum_fork_add_sum_node_radius_ratio {α : Type*} (μ : ℝ)
    (T : BinaryTreeShape α) {ρ : ℝ → ℝ} {γ : T.InternalNode → ℝ → ℝ}
    {θ φ : T.LeafNode → ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (hγ : ∀ w, DifferentiableAt ℝ (γ w) s)
    (hθ : ∀ i, DifferentiableAt ℝ (θ i) s) (hφ : ∀ i, DifferentiableAt ℝ (φ i) s)
    (hρs : ρ s ≠ 0) (hγs : ∀ w, Real.cos (γ w s) ≠ 0 ∧ Real.sin (γ w s) ≠ 0) :
    let Γ := fun τ ↦ sphericalForkTreeAngles T (fun w ↦ γ w τ) (fun i ↦ θ i τ) (fun i ↦ φ i τ)
    let rFork := fun i τ ↦ forkRadius T (ρ τ) (fun w ↦ γ w τ) i
    let LForkSq := fun i ↦
      grandAngularSq (forkVec3 (rFork i s) (θ i s) (φ i s))
        (μ • deriv (fun τ ↦ forkVec3 (rFork i τ) (θ i τ) (φ i τ)) s)
    let rL := fun v τ ↦ branchLeftRadius T (forkRadius T (ρ τ) fun w ↦ γ w τ) v
    let rR := fun v τ ↦ branchRightRadius T (forkRadius T (ρ τ) fun w ↦ γ w τ) v
    let LNodeSq := fun v ↦
      grandAngularSq (nodeRelVec3 (rL v s) (rR v s))
        (μ • deriv (fun τ ↦ nodeRelVec3 (rL v τ) (rR v τ)) s)
    grandAngularSq (hypersphericalCoord (attachSphericalForks T) (ρ s) (Γ s))
        (μ • deriv (fun τ ↦ hypersphericalCoord (attachSphericalForks T) (ρ τ) (Γ τ)) s) =
      (∑ i : T.LeafNode, LForkSq i * (ρ s / rFork i s) ^ 2) +
        ∑ v : T.InternalNode,
          LNodeSq v * (ρ s / nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 2 := by
  intro Γ rFork LForkSq rL rR LNodeSq
  rw [grandAngularSq_eq_sum_fork_add_sum_node μ T hρ hγ hθ hφ hρs hγs]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsi : (∏ u ∈ T.leafRightAncestors i, (Real.sin (γ u s)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero 2 (hγs u).2
    have hci : (∏ w ∈ T.leafLeftAncestors i, (Real.cos (γ w s)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero 2 (hγs w).1
    have hratio : (ρ s / rFork i s) ^ 2 =
        (∏ u ∈ T.leafRightAncestors i, ((Real.sin (γ u s)) ^ 2)⁻¹) *
          (∏ w ∈ T.leafLeftAncestors i, ((Real.cos (γ w s)) ^ 2)⁻¹) := by
      dsimp only [rFork, forkRadius]
      rw [div_pow, mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
        Finset.prod_inv_distrib, Finset.prod_inv_distrib]
      field_simp [hρs, hsi, hci]
    rw [hratio, mul_assoc]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsv : (∏ u ∈ T.nodeRightAncestors v, (Real.sin (γ u s)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero 2 (hγs u).2
    have hcv : (∏ w ∈ T.nodeLeftAncestors v, (Real.cos (γ w s)) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero 2 (hγs w).1
    have hratio : (ρ s / nodeSubtreeRadius T (forkRadius T (ρ s) fun w ↦ γ w s) v) ^ 2 =
        (∏ u ∈ T.nodeRightAncestors v, ((Real.sin (γ u s)) ^ 2)⁻¹) *
          (∏ w ∈ T.nodeLeftAncestors v, ((Real.cos (γ w s)) ^ 2)⁻¹) := by
      rw [div_pow, nodeSubtreeRadius_forkRadius_sq, Finset.prod_inv_distrib,
        Finset.prod_inv_distrib]
      field_simp [hρs, hsv, hcv]
    rw [hratio, mul_assoc]

end NodeAngularMomentumAndDecomposition

/-! ### 4. Worked N = 3, N = 4 (Fig. 3), and Unweighted Coordinate Formulas -/

section WorkedExamplesAndUnweighted

/-- Two-leaf macro-tree `.branch (.leaf 1) (.leaf 0)` for `N = 3`: left leaf `1` corresponds to
virtual body `2` (`cos α`) and right leaf `0` corresponds to virtual body `1` (`sin α`). -/
abbrev threeBodyForkMacroTree : BinaryTreeShape (Fin 2) := .branch (.leaf 1) (.leaf 0)

/-- Leaf selector assigning `(x₂, x₁)` to the left and right leaves of `threeBodyForkMacroTree`. -/
def threeBodyForkLeafSelect {β : Type*} (x₂ x₁ : β) :
    threeBodyForkMacroTree.LeafNode → β
  | .left .here => x₂
  | .right .here => x₁

private lemma sum_threeBodyForkMacroTree_leaf (f : threeBodyForkMacroTree.LeafNode → ℝ) :
    ∑ i : threeBodyForkMacroTree.LeafNode, f i = f (.left .here) + f (.right .here) := by
  rw [sum_leafNode_branch, Fintype.sum_unique, Fintype.sum_unique]
  simp only [default_leafNode_eq_here]

private lemma sum_threeBodyForkMacroTree_internal (f : threeBodyForkMacroTree.InternalNode → ℝ) :
    ∑ v : threeBodyForkMacroTree.InternalNode, f v = f .root := by
  rw [sum_internalNode_branch]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- Three-body spherical-fork decomposition on `threeBodyForkMacroTree`:
`Λ² = L_{2,1}² + L₁² csc² α + L₂² sec² α`. -/
theorem grandAngularSq_threeBodyForkMacroTree (μ : ℝ)
    {ρ α θ₁ φ₁ θ₂ φ₂ : ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (hα : DifferentiableAt ℝ α s)
    (hθ₁ : DifferentiableAt ℝ θ₁ s) (hφ₁ : DifferentiableAt ℝ φ₁ s)
    (hθ₂ : DifferentiableAt ℝ θ₂ s) (hφ₂ : DifferentiableAt ℝ φ₂ s)
    (hρs : ρ s ≠ 0) (hαs : Real.cos (α s) ≠ 0 ∧ Real.sin (α s) ≠ 0) :
    let γ : threeBodyForkMacroTree.InternalNode → ℝ → ℝ := fun _ ↦ α
    let θ := threeBodyForkLeafSelect θ₂ θ₁
    let φ := threeBodyForkLeafSelect φ₂ φ₁
    let Γ := fun τ ↦ sphericalForkTreeAngles threeBodyForkMacroTree
      (fun w ↦ γ w τ) (fun i ↦ θ i τ) (fun i ↦ φ i τ)
    let r₁ := fun τ ↦ forkRadius threeBodyForkMacroTree (ρ τ) (fun w ↦ γ w τ) (.right .here)
    let r₂ := fun τ ↦ forkRadius threeBodyForkMacroTree (ρ τ) (fun w ↦ γ w τ) (.left .here)
    let L₁Sq := grandAngularSq (forkVec3 (r₁ s) (θ₁ s) (φ₁ s))
      (μ • deriv (fun τ ↦ forkVec3 (r₁ τ) (θ₁ τ) (φ₁ τ)) s)
    let L₂Sq := grandAngularSq (forkVec3 (r₂ s) (θ₂ s) (φ₂ s))
      (μ • deriv (fun τ ↦ forkVec3 (r₂ τ) (θ₂ τ) (φ₂ τ)) s)
    let rL := fun τ ↦ branchLeftRadius threeBodyForkMacroTree
      (forkRadius threeBodyForkMacroTree (ρ τ) fun w ↦ γ w τ) .root
    let rR := fun τ ↦ branchRightRadius threeBodyForkMacroTree
      (forkRadius threeBodyForkMacroTree (ρ τ) fun w ↦ γ w τ) .root
    let L₂₁Sq := grandAngularSq (nodeRelVec3 (rL s) (rR s))
      (μ • deriv (fun τ ↦ nodeRelVec3 (rL τ) (rR τ)) s)
    grandAngularSq (hypersphericalCoord (attachSphericalForks threeBodyForkMacroTree) (ρ s) (Γ s))
        (μ • deriv (fun τ ↦
          hypersphericalCoord (attachSphericalForks threeBodyForkMacroTree) (ρ τ) (Γ τ)) s) =
      L₂₁Sq + L₁Sq * ((Real.sin (α s)) ^ 2)⁻¹ + L₂Sq * ((Real.cos (α s)) ^ 2)⁻¹ := by
  intro γ θ φ Γ r₁ r₂ L₁Sq L₂Sq rL rR L₂₁Sq
  have hθ_diff : ∀ i : threeBodyForkMacroTree.LeafNode, DifferentiableAt ℝ (θ i) s := by
    rintro (_ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact hθ₂
    · exact hθ₁
  have hφ_diff : ∀ i : threeBodyForkMacroTree.LeafNode, DifferentiableAt ℝ (φ i) s := by
    rintro (_ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact hφ₂
    · exact hφ₁
  have hprod₁ : ∀ f : threeBodyForkMacroTree.InternalNode → ℝ,
      ∏ x ∈ insert (.root : threeBodyForkMacroTree.InternalNode) ∅, f x = f .root :=
    fun f ↦ by simp
  have hmain := grandAngularSq_eq_sum_fork_add_sum_node μ threeBodyForkMacroTree hρ
    (fun _ ↦ hα) hθ_diff hφ_diff hρs (fun _ ↦ hαs)
  dsimp only at hmain
  rw [hmain, sum_threeBodyForkMacroTree_leaf, sum_threeBodyForkMacroTree_internal]
  simp only [leafRightAncestors_left, leafLeftAncestors_left, leafRightAncestors_right,
    leafLeftAncestors_right, leafRightAncestors_here, leafLeftAncestors_here,
    nodeRightAncestors_root, nodeLeftAncestors_root, Finset.map_empty,
    Finset.prod_empty, hprod₁, mul_one]
  dsimp only [γ, θ, φ, threeBodyForkLeafSelect, L₁Sq, L₂Sq, L₂₁Sq, r₁, r₂, rL, rR]
  ac_rfl

/-- Three-leaf macro-tree `.branch (.branch (.leaf 2) (.leaf 1)) (.leaf 0)` for `N = 4`: root angle
`γ_{32,1}` separates virtual body `1` (right leaf `0`) from the left subtree joined at `γ_{3,2}`
between virtual body `3` (left-left leaf `2`) and virtual body `2` (left-right leaf `1`). -/
abbrev fourBodyForkMacroTree : BinaryTreeShape (Fin 3) :=
  .branch (.branch (.leaf 2) (.leaf 1)) (.leaf 0)

/-- Internal-node selector assigning `x₃₂₁` to `.root` and `x₃₂` to `.left .root` of
`fourBodyForkMacroTree`. -/
def fourBodyForkInternalSelect {β : Type*} (x₃₂₁ x₃₂ : β) :
    fourBodyForkMacroTree.InternalNode → β
  | .root => x₃₂₁
  | .left .root => x₃₂
  | .left (.left u) => isEmptyElim u
  | .left (.right u) => isEmptyElim u
  | .right u => isEmptyElim u

/-- Leaf selector assigning `(x₃, x₂, x₁)` to the three leaves of `fourBodyForkMacroTree`. -/
def fourBodyForkLeafSelect {β : Type*} (x₃ x₂ x₁ : β) :
    fourBodyForkMacroTree.LeafNode → β
  | .left (.left .here) => x₃
  | .left (.right .here) => x₂
  | .right .here => x₁

private lemma sum_fourBodyForkMacroTree_leaf (f : fourBodyForkMacroTree.LeafNode → ℝ) :
    ∑ i : fourBodyForkMacroTree.LeafNode, f i =
      f (.left (.left .here)) + f (.left (.right .here)) + f (.right .here) := by
  rw [sum_leafNode_branch, sum_leafNode_branch, Fintype.sum_unique, Fintype.sum_unique,
    Fintype.sum_unique]
  simp only [default_leafNode_eq_here]

private lemma sum_fourBodyForkMacroTree_internal (f : fourBodyForkMacroTree.InternalNode → ℝ) :
    ∑ v : fourBodyForkMacroTree.InternalNode, f v = f .root + f (.left .root) := by
  rw [sum_internalNode_branch, sum_internalNode_branch]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- Four-body spherical-fork decomposition on `fourBodyForkMacroTree`:
`Λ² = L_{32,1}² + L₁² csc² γ_{32,1} +`
`(L_{3,2}² + L₃² sec² γ_{3,2} + L₂² csc² γ_{3,2}) sec² γ_{32,1}`
decomposes `9`D grand angular momentum into `2 * 4 - 3 = 5` three-dimensional angular momenta. -/
theorem grandAngularSq_fourBodyForkMacroTree (μ : ℝ)
    {ρ γ₃₂₁ γ₃₂ θ₁ φ₁ θ₂ φ₂ θ₃ φ₃ : ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) (hγ₃₂₁ : DifferentiableAt ℝ γ₃₂₁ s)
    (hγ₃₂ : DifferentiableAt ℝ γ₃₂ s)
    (hθ₁ : DifferentiableAt ℝ θ₁ s) (hφ₁ : DifferentiableAt ℝ φ₁ s)
    (hθ₂ : DifferentiableAt ℝ θ₂ s) (hφ₂ : DifferentiableAt ℝ φ₂ s)
    (hθ₃ : DifferentiableAt ℝ θ₃ s) (hφ₃ : DifferentiableAt ℝ φ₃ s)
    (hρs : ρ s ≠ 0)
    (hγ₃₂₁s : Real.cos (γ₃₂₁ s) ≠ 0 ∧ Real.sin (γ₃₂₁ s) ≠ 0)
    (hγ₃₂s : Real.cos (γ₃₂ s) ≠ 0 ∧ Real.sin (γ₃₂ s) ≠ 0) :
    let γ := fourBodyForkInternalSelect γ₃₂₁ γ₃₂
    let θ := fourBodyForkLeafSelect θ₃ θ₂ θ₁
    let φ := fourBodyForkLeafSelect φ₃ φ₂ φ₁
    let Γ := fun τ ↦ sphericalForkTreeAngles fourBodyForkMacroTree
      (fun w ↦ γ w τ) (fun i ↦ θ i τ) (fun i ↦ φ i τ)
    let r₁ := fun τ ↦ forkRadius fourBodyForkMacroTree (ρ τ) (fun w ↦ γ w τ) (.right .here)
    let r₂ := fun τ ↦
      forkRadius fourBodyForkMacroTree (ρ τ) (fun w ↦ γ w τ) (.left (.right .here))
    let r₃ := fun τ ↦
      forkRadius fourBodyForkMacroTree (ρ τ) (fun w ↦ γ w τ) (.left (.left .here))
    let L₁Sq := grandAngularSq (forkVec3 (r₁ s) (θ₁ s) (φ₁ s))
      (μ • deriv (fun τ ↦ forkVec3 (r₁ τ) (θ₁ τ) (φ₁ τ)) s)
    let L₂Sq := grandAngularSq (forkVec3 (r₂ s) (θ₂ s) (φ₂ s))
      (μ • deriv (fun τ ↦ forkVec3 (r₂ τ) (θ₂ τ) (φ₂ τ)) s)
    let L₃Sq := grandAngularSq (forkVec3 (r₃ s) (θ₃ s) (φ₃ s))
      (μ • deriv (fun τ ↦ forkVec3 (r₃ τ) (θ₃ τ) (φ₃ τ)) s)
    let rL_root := fun τ ↦ branchLeftRadius fourBodyForkMacroTree
      (forkRadius fourBodyForkMacroTree (ρ τ) fun w ↦ γ w τ) .root
    let rR_root := fun τ ↦ branchRightRadius fourBodyForkMacroTree
      (forkRadius fourBodyForkMacroTree (ρ τ) fun w ↦ γ w τ) .root
    let L₃₂₁Sq := grandAngularSq (nodeRelVec3 (rL_root s) (rR_root s))
      (μ • deriv (fun τ ↦ nodeRelVec3 (rL_root τ) (rR_root τ)) s)
    let rL_left := fun τ ↦ branchLeftRadius fourBodyForkMacroTree
      (forkRadius fourBodyForkMacroTree (ρ τ) fun w ↦ γ w τ) (.left .root)
    let rR_left := fun τ ↦ branchRightRadius fourBodyForkMacroTree
      (forkRadius fourBodyForkMacroTree (ρ τ) fun w ↦ γ w τ) (.left .root)
    let L₃₂Sq := grandAngularSq (nodeRelVec3 (rL_left s) (rR_left s))
      (μ • deriv (fun τ ↦ nodeRelVec3 (rL_left τ) (rR_left τ)) s)
    grandAngularSq (hypersphericalCoord (attachSphericalForks fourBodyForkMacroTree) (ρ s) (Γ s))
        (μ • deriv (fun τ ↦
          hypersphericalCoord (attachSphericalForks fourBodyForkMacroTree) (ρ τ) (Γ τ)) s) =
      L₃₂₁Sq + L₁Sq * ((Real.sin (γ₃₂₁ s)) ^ 2)⁻¹ +
        (L₃₂Sq + L₃Sq * ((Real.cos (γ₃₂ s)) ^ 2)⁻¹ + L₂Sq * ((Real.sin (γ₃₂ s)) ^ 2)⁻¹) *
          ((Real.cos (γ₃₂₁ s)) ^ 2)⁻¹ := by
  intro γ θ φ Γ r₁ r₂ r₃ L₁Sq L₂Sq L₃Sq rL_root rR_root L₃₂₁Sq rL_left rR_left L₃₂Sq
  have hγ_diff : ∀ w : fourBodyForkMacroTree.InternalNode, DifferentiableAt ℝ (γ w) s := by
    rintro (_ | (_ | u | u) | u)
    · exact hγ₃₂₁
    · exact hγ₃₂
    · exact isEmptyElim u
    · exact isEmptyElim u
    · exact isEmptyElim u
  have hθ_diff : ∀ i : fourBodyForkMacroTree.LeafNode, DifferentiableAt ℝ (θ i) s := by
    rintro (_ | (_ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩)
    · exact hθ₃
    · exact hθ₂
    · exact hθ₁
  have hφ_diff : ∀ i : fourBodyForkMacroTree.LeafNode, DifferentiableAt ℝ (φ i) s := by
    rintro (_ | (_ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩)
    · exact hφ₃
    · exact hφ₂
    · exact hφ₁
  have hγ_ne : ∀ w : fourBodyForkMacroTree.InternalNode,
      Real.cos (γ w s) ≠ 0 ∧ Real.sin (γ w s) ≠ 0 := by
    rintro (_ | (_ | u | u) | u)
    · exact hγ₃₂₁s
    · exact hγ₃₂s
    · exact isEmptyElim u
    · exact isEmptyElim u
    · exact isEmptyElim u
  have hprod_singleton : ∀ {l r : BinaryTreeShape (Fin 3)}
      (f : (BinaryTreeShape.branch l r).InternalNode → ℝ),
      ∏ x ∈ insert .root ∅, f x = f .root :=
    fun f ↦ by simp
  have hprod_pair : ∀ f : fourBodyForkMacroTree.InternalNode → ℝ,
      ∏ x ∈ insert (.root : fourBodyForkMacroTree.InternalNode)
        (Finset.map ⟨InternalNode.left, InternalNode.left_injective⟩ (insert .root ∅)), f x =
        f .root * f (.left .root) :=
    fun f ↦ by simp
  have hmain := grandAngularSq_eq_sum_fork_add_sum_node μ fourBodyForkMacroTree
    hρ hγ_diff hθ_diff hφ_diff hρs hγ_ne
  dsimp only at hmain
  rw [hmain, sum_fourBodyForkMacroTree_leaf, sum_fourBodyForkMacroTree_internal]
  simp only [leafRightAncestors_left, leafLeftAncestors_left, leafRightAncestors_right,
    leafLeftAncestors_right, leafRightAncestors_here, leafLeftAncestors_here,
    nodeRightAncestors_root, nodeLeftAncestors_root, nodeRightAncestors_left,
    nodeLeftAncestors_left, Finset.map_empty, hprod_pair, Finset.prod_map,
    Function.Embedding.coeFn_mk, hprod_singleton, Finset.prod_empty, mul_one]
  have hγ_root : γ .root = γ₃₂₁ := rfl
  have hγ_left : γ (.left .root) = γ₃₂ := rfl
  have hθ_ll : θ (.left (.left .here)) = θ₃ := rfl
  have hθ_lr : θ (.left (.right .here)) = θ₂ := rfl
  have hθ_r : θ (.right .here) = θ₁ := rfl
  have hφ_ll : φ (.left (.left .here)) = φ₃ := rfl
  have hφ_lr : φ (.left (.right .here)) = φ₂ := rfl
  have hφ_r : φ (.right .here) = φ₁ := rfl
  rw [hγ_root, hγ_left, hθ_ll, hθ_lr, hθ_r, hφ_ll, hφ_lr, hφ_r]
  change L₃Sq * (((Real.cos (γ₃₂₁ s)) ^ 2)⁻¹ * ((Real.cos (γ₃₂ s)) ^ 2)⁻¹) +
      L₂Sq * ((Real.sin (γ₃₂ s)) ^ 2)⁻¹ * ((Real.cos (γ₃₂₁ s)) ^ 2)⁻¹ +
      L₁Sq * ((Real.sin (γ₃₂₁ s)) ^ 2)⁻¹ +
      (L₃₂₁Sq + L₃₂Sq * ((Real.cos (γ₃₂₁ s)) ^ 2)⁻¹) =
    L₃₂₁Sq + L₁Sq * ((Real.sin (γ₃₂₁ s)) ^ 2)⁻¹ +
      (L₃₂Sq + L₃Sq * ((Real.cos (γ₃₂ s)) ^ 2)⁻¹ + L₂Sq * ((Real.sin (γ₃₂ s)) ^ 2)⁻¹) *
        ((Real.cos (γ₃₂₁ s)) ^ 2)⁻¹
  ring

/-- **Invariance under unweighted coordinate rescaling**: under mass-weighted rescaling
`r_MW(τ) = √(μ_i / μ) r_unw(τ)` with `0 < μ` and `0 < μ_i`, the three-dimensional angular
momentum squared `L_i²` of virtual body `i` in mass-weighted coordinates equals its
three-dimensional angular momentum squared `μ_i² r_unw(s)⁴ (θ'(s)² + φ'(s)² sin² θ(s))` in
unweighted coordinates. -/
theorem grandAngularSq_forkVec3_unweighted {μ μᵢ : ℝ} (hμ : 0 < μ) (hμᵢ : 0 < μᵢ)
    {rUnw θ φ : ℝ → ℝ} {s : ℝ}
    (hr : DifferentiableAt ℝ rUnw s) (hθ : DifferentiableAt ℝ θ s) (hφ : DifferentiableAt ℝ φ s) :
    let rMW := fun τ ↦ Real.sqrt (μᵢ / μ) * rUnw τ
    grandAngularSq (forkVec3 (rMW s) (θ s) (φ s))
        (μ • deriv (fun τ ↦ forkVec3 (rMW τ) (θ τ) (φ τ)) s) =
      grandAngularSq (forkVec3 (rUnw s) (θ s) (φ s))
        (μᵢ • deriv (fun τ ↦ forkVec3 (rUnw τ) (θ τ) (φ τ)) s) := by
  intro rMW
  rw [grandAngularSq_forkVec3 μ (hr.const_mul _) hθ hφ, grandAngularSq_forkVec3 μᵢ hr hθ hφ]
  have hsq : (Real.sqrt (μᵢ / μ)) ^ 4 = (μᵢ / μ) ^ 2 := by
    calc (Real.sqrt (μᵢ / μ)) ^ 4 = ((Real.sqrt (μᵢ / μ)) ^ 2) ^ 2 := by ring
      _ = (μᵢ / μ) ^ 2 := by rw [Real.sq_sqrt (div_nonneg hμᵢ.le hμ.le)]
  rw [mul_pow, hsq]; field_simp [hμ.ne']

end WorkedExamplesAndUnweighted

end Papers.arxiv_2405_05233
