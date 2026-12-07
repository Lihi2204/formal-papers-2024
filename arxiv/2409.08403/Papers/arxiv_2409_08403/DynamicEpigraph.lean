module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Medal, Samuel Affar, "A Successive
   Refinement for Solving Stochastic Programs with Decision-Dependent Random Capacities",
   arXiv:2409.08403, https://arxiv.org/abs/2409.08403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08403.BoundsAndTrees
public import PaperLib.Optimization.StochasticProgramming.TreeEpigraph


import Mathlib.Tactic.Linarith

/-!
# Dynamic Tree-Epigraph Reformulation and Selection Rules

Formalization of the path-product expansion, dynamic mean-value lower-bound epigraph
reformulation, leaf selection rule, and component selection rules from Hugh Medal and Samuel Affar,
*A Successive Refinement for Solving Stochastic Programs with Decision-Dependent Random
Capacities* (`arXiv:2409.08403`), proved under standard Lean axioms:

1. **Path-product expansion (`leafPathSteps`, `leafPathProb`, `expandedMasterObj`)**: explicit
   root-to-leaf arc sequence factorization matching `Optimization.leafProb` and `treeNodeProb`,
   and equivalence of the expanded master problem with `treeMasterLowerBound`.
2. **Dynamic tree-epigraph reformulation (`IsEpiRecourseFeasible`, `epiMasterLowerBound`)**:
   equivalence `epiMasterLowerBound_eq_treeMasterLowerBound` via
   `Optimization.sum_leafProb_mul_le_root`, `Optimization.canonicalTreeEpigraph`, and
   second-stage LP duality.
3. **Leaf selection (`leafGap`, `selectMaxGapLeaf`)**: decomposition of the upper-minus-lower
   bound gap into nonnegative leaf gaps, existence of an unfixed coordinate whenever a leaf gap is
   strictly positive and upper/lower functions agree on grid points, and optimal leaf selection.
4. **Component selection & one-step gap reduction (`expectedChildGap`, `refinedChildGapSum`,
   `selectMinExpectedGapCoord`, `selectMinRefinedGapCoord`)**: one-step Jensen gap monotonicity
   and exact telescoping bound-gap update under `SupportPartitionTree.refineLeaf`.

## Main declarations

- `leafPathSteps`, `leafPathProb`, `leafPathProb_eq_leafProb`, `leafPathProb_eq_treeNodeProb`,
  `expandedMasterObj`, `expandedMasterObj_eq_treeMasterObj`, `expandedMasterInf`,
  `expandedMasterInf_eq_treeMasterLowerBound`.
- `IsEpiRecourseFeasible`, `epiMasterLowerBound`, `treeLowerBound_le_root_of_epiFeasible`,
  `epiMasterLowerBound_eq_treeMasterLowerBound_of_probWeights`,
  `epiMasterLowerBound_eq_treeMasterLowerBound`, `epiMasterLowerBound_mono_refine`,
  `epiMasterLowerBound_fullTree_eq_multiProgramOptVal`.
- `leafGap`, `sum_leafGap_eq_sub`, `leafGap_nonneg_of_probWeights`, `leafGap_nonneg`,
  `leafCondExp_eq_grid_of_all_fixed`, `not_all_fixed_of_leafGap_pos`,
  `exists_unfixed_of_leafGap_pos`, `selectMaxGapLeaf`, `selectMaxGapLeaf_spec`.
- `expectedChildGap`, `refinedChildGapSum`, `refinedChildGapSum_le_leafGap`,
  `expectedChildGap_le_refinedChildGapSum`, `expectedChildGap_le_leafGap`,
  `sum_leafGap_refineLeaf_eq`, `sum_leafGap_refineLeaf_le`, `selectMinExpectedGapCoord`,
  `selectMinExpectedGapCoord_spec`, `selectMinRefinedGapCoord`, `selectMinRefinedGapCoord_spec`,
  `selectMinRefinedGapCoord_minimizes_boundGap`.

## Source correspondence

Corresponds to `ArXiV.tex`:
- Section 5 (lines 388–408): `Eq. (20)`, `Eqs. (21)–(21e)`.
- Section 5.1 (lines 410–420): leaf gap `D^\lambda(\mathbf{x})` and leaf selection rule.
- Section 5.2 (lines 421–427): component selection rule and child-gap objective.

## Formalization Notes

In `ArXiV.tex` (Section 5.2, lines 424 and 453), the component
selection objective writes `\sum_{\kappa=0}^K (\sum_{\ell=0}^L f_i(\kappa;\ell) x_{i\ell})
D^{\Lambda(\lambda,i,\kappa)}(\mathbf{x})`. Because `D^{\Lambda(\lambda,i,\kappa)}(\mathbf{x})`
already includes the full leaf probability `\mathbb{P}[\Lambda(\lambda,i,\kappa) \mid \mathbf{x}]`
`= \mathbb{P}[\lambda \mid \mathbf{x}] \mathbb{P}[\xi_i = \kappa \mid \mathbf{x}]`, the post-split
upper-minus-lower bound gap replaces `D^\lambda(\mathbf{x})` by
`\sum_{\kappa=0}^K D^{\Lambda(\lambda,i,\kappa)}(\mathbf{x})` (`refinedChildGapSum`); the extra
factor `\sum_{\ell=0}^L f_i(\kappa;\ell) x_{i\ell}` double-counts the transition probability and
can select a component whose resulting bound gap is strictly larger
(`selectMinRefinedGapCoord_minimizes_boundGap` vs. `expectedChildGap`; see also
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2409_08403

/-! ### 1. Path-product expansion -/

section PathProductExpansion

/-- Sequence of `(splitComp, branchOutcome)` pairs along the root-to-leaf path of `l`. -/
@[expose] def leafPathSteps {n K : ℕ} :
    {T : Optimization.SupportPartitionTree n K} → Optimization.SupportLeaf T →
      List (Fin n × Fin (K + 1))
  | .leaf, .here => []
  | .branch i _, .child κ l => (i, κ) :: leafPathSteps l

lemma leafPathSteps_def {n K : ℕ} {T : Optimization.SupportPartitionTree n K}
    (l : Optimization.SupportLeaf T) :
    leafPathSteps l = match T, l with
      | .leaf, .here => []
      | .branch i _, .child κ l' => (i, κ) :: leafPathSteps l' := by cases l <;> rfl

@[simp, grind =] lemma leafPathSteps_here {n K : ℕ} :
    leafPathSteps (.here : Optimization.SupportLeaf (.leaf : Optimization.SupportPartitionTree n K))
      = [] := rfl

@[simp, grind =] lemma leafPathSteps_child {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → Optimization.SupportPartitionTree n K} (κ : Fin (K + 1))
    (l : Optimization.SupportLeaf (c κ)) :
    leafPathSteps (.child κ l : Optimization.SupportLeaf (.branch i c)) =
      (i, κ) :: leafPathSteps l := rfl

/-- Expanded root-to-leaf path probability obtained by multiplying the conditional arc
probabilities along the path to leaf `l`. -/
@[expose] def leafPathProb {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) : ℝ :=
  ((leafPathSteps l).map fun step ↦ discreteMarginalProb f x step.1 step.2).prod

lemma leafPathProb_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) : leafPathProb f x T l =
      ((leafPathSteps l).map fun step ↦ discreteMarginalProb f x step.1 step.2).prod := rfl

@[simp, grind =] lemma leafPathProb_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (x : Fin n → Fin (L + 1) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T) :
    leafPathProb f x T l =
      ((leafPathSteps l).map fun step ↦ discreteMarginalProb f x step.1 step.2).prod := rfl

theorem leafPathProb_leaf {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) : leafPathProb f x .leaf .here = 1 := by simp

theorem leafPathProb_branch {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) {i : Fin n}
    {c : Fin (K + 1) → Optimization.SupportPartitionTree n K} (κ : Fin (K + 1))
    (l : Optimization.SupportLeaf (c κ)) : leafPathProb f x (.branch i c) (.child κ l) =
      discreteMarginalProb f x i κ * leafPathProb f x (c κ) l := by simp

/-- The path-product probability `leafPathProb f x T l` agrees identically with
`Optimization.leafProb (discreteMarginalProb f x) T l`. -/
theorem leafPathProb_eq_leafProb {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) :
    ∀ {T : Optimization.SupportPartitionTree n K} (l : Optimization.SupportLeaf T),
      leafPathProb f x T l = Optimization.leafProb (discreteMarginalProb f x) T l
  | .leaf, .here => by rw [leafPathProb_leaf, Optimization.leafProb_leaf]
  | .branch i c, .child κ l => by
    rw [leafPathProb_branch, Optimization.leafProb_branch, leafPathProb_eq_leafProb f x l]

/-- On any path-distinct partition tree `T`, `leafPathProb f x T l` agrees with
`treeNodeProb f x l.toNode`. -/
theorem leafPathProb_eq_treeNodeProb {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (x : Fin n → Fin (L + 1) → ℝ) {T : Optimization.SupportPartitionTree n K}
    (hT : T.IsPathDistinct) (l : Optimization.SupportLeaf T) :
    leafPathProb f x T l = treeNodeProb f x l.toNode :=
  (leafPathProb_eq_leafProb f x l).trans (treeLeafProb_eq_leafProb f x hT l).symm

/-- Expanded partition-tree master objective substituting the root-to-leaf arc product
`leafPathProb f x T l` for leaf probabilities. -/
@[expose] def expandedMasterObj {n K L : ℕ} (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ) : ℝ :=
  cost x + ∑ l : Optimization.SupportLeaf T,
    leafPathProb f x T l * Θ (Optimization.leafCondExp (discreteMarginalProb f x) T l)

lemma expandedMasterObj_def {n K L : ℕ} (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ) :
    expandedMasterObj cost f Θ T x = cost x + ∑ l : Optimization.SupportLeaf T,
      leafPathProb f x T l * Θ (Optimization.leafCondExp (discreteMarginalProb f x) T l) := rfl

@[simp, grind =] lemma expandedMasterObj_apply {n K L : ℕ}
    (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) : expandedMasterObj cost f Θ T x = cost x +
      ∑ l : Optimization.SupportLeaf T,
        leafPathProb f x T l * Θ (Optimization.leafCondExp (discreteMarginalProb f x) T l) := rfl

/-- Exact equality between the path-expanded objective `expandedMasterObj` and the mean-value
lower bound master objective `cost x + treeLowerBound f Θ T x`. -/
theorem expandedMasterObj_eq_treeMasterObj {n K L : ℕ}
    (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) :
    expandedMasterObj cost f Θ T x = cost x + treeLowerBound f Θ T x := by
  rw [expandedMasterObj_apply, treeLowerBound_apply]
  exact congrArg (cost x + ·) (Finset.sum_congr rfl fun l _ ↦ by rw [leafPathProb_eq_leafProb])

/-- Infimal value of the path-expanded master problem over feasible first-stage decisions `X`. -/
@[expose] noncomputable def expandedMasterInf {n K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K) : ℝ :=
  sInf (expandedMasterObj cost f Θ T '' X)

lemma expandedMasterInf_def {n K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K) :
    expandedMasterInf X cost f Θ T = sInf (expandedMasterObj cost f Θ T '' X) := rfl

@[simp, grind =] lemma expandedMasterInf_apply {n K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) :
    expandedMasterInf X cost f Θ T = sInf (expandedMasterObj cost f Θ T '' X) := rfl

/-- The path-expanded master problem has the exact same optimal value as `treeMasterLowerBound`.
-/
theorem expandedMasterInf_eq_treeMasterLowerBound {n K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) :
    expandedMasterInf X cost f Θ T = treeMasterLowerBound X cost f Θ T := by
  rw [expandedMasterInf_apply, treeMasterLowerBound_apply,
    show expandedMasterObj cost f Θ T = fun x ↦ cost x + treeLowerBound f Θ T x from
      funext fun x ↦ expandedMasterObj_eq_treeMasterObj cost f Θ T x]

end PathProductExpansion

/-! ### 2. Dynamic tree-epigraph reformulation -/

section EpigraphReformulation

/-- Joint feasibility in the dynamic tree-epigraph master formulation on partition tree `T`:
`x ∈ X`, node epigraph variables `θ : SupportNode T → ℝ` satisfy the recursive conditional
expectation inequalities above leaf second-stage costs `P.q ⬝ᵥ y l`, and each leaf vector `y l`
is recourse-feasible at `Optimization.leafCondExp (discreteMarginalProb f x) T l`. -/
@[expose] def IsEpiRecourseFeasible {m n n₂ K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ)
    (θ : Optimization.SupportNode T → ℝ) (y : Optimization.SupportLeaf T → Fin n₂ → ℝ) : Prop :=
  x ∈ X ∧
    Optimization.IsTreeEpigraphFeasible (discreteMarginalProb f x) T (fun l ↦ P.q ⬝ᵥ y l) θ ∧
    ∀ l : Optimization.SupportLeaf T,
      P.IsFeasible (Optimization.leafCondExp (discreteMarginalProb f x) T l) (y l)

lemma isEpiRecourseFeasible_def {m n n₂ K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ)
    (θ : Optimization.SupportNode T → ℝ) (y : Optimization.SupportLeaf T → Fin n₂ → ℝ) :
    IsEpiRecourseFeasible X f P T x θ y = (x ∈ X ∧
      Optimization.IsTreeEpigraphFeasible (discreteMarginalProb f x) T (fun l ↦ P.q ⬝ᵥ y l) θ ∧
      ∀ l : Optimization.SupportLeaf T,
        P.IsFeasible (Optimization.leafCondExp (discreteMarginalProb f x) T l) (y l)) := rfl

@[simp, grind =] lemma isEpiRecourseFeasible_iff {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {P : RecourseLP m n n₂} {T : Optimization.SupportPartitionTree n K}
    {x : Fin n → Fin (L + 1) → ℝ} {θ : Optimization.SupportNode T → ℝ}
    {y : Optimization.SupportLeaf T → Fin n₂ → ℝ} :
    IsEpiRecourseFeasible X f P T x θ y ↔ x ∈ X ∧
      Optimization.IsTreeEpigraphFeasible (discreteMarginalProb f x) T (fun l ↦ P.q ⬝ᵥ y l) θ ∧
      ∀ l : Optimization.SupportLeaf T,
        P.IsFeasible (Optimization.leafCondExp (discreteMarginalProb f x) T l) (y l) := .rfl

/-- First-stage membership of an epigraph-feasible triple `(x, θ, y)`. -/
theorem IsEpiRecourseFeasible.mem {m n n₂ K L : ℕ} {X : Set (Fin n → Fin (L + 1) → ℝ)}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {P : RecourseLP m n n₂}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    {θ : Optimization.SupportNode T → ℝ} {y : Optimization.SupportLeaf T → Fin n₂ → ℝ}
    (h : IsEpiRecourseFeasible X f P T x θ y) : x ∈ X := h.1

/-- Recursive tree-epigraph feasibility of `(θ, y)` inside `IsEpiRecourseFeasible`. -/
theorem IsEpiRecourseFeasible.treeEpigraph {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {P : RecourseLP m n n₂} {T : Optimization.SupportPartitionTree n K}
    {x : Fin n → Fin (L + 1) → ℝ} {θ : Optimization.SupportNode T → ℝ}
    {y : Optimization.SupportLeaf T → Fin n₂ → ℝ}
    (h : IsEpiRecourseFeasible X f P T x θ y) :
    Optimization.IsTreeEpigraphFeasible (discreteMarginalProb f x) T (fun l ↦ P.q ⬝ᵥ y l) θ :=
  h.2.1

/-- Leaf recourse feasibility of `y l` inside `IsEpiRecourseFeasible`. -/
theorem IsEpiRecourseFeasible.leafFeasible {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {P : RecourseLP m n n₂} {T : Optimization.SupportPartitionTree n K}
    {x : Fin n → Fin (L + 1) → ℝ} {θ : Optimization.SupportNode T → ℝ}
    {y : Optimization.SupportLeaf T → Fin n₂ → ℝ}
    (h : IsEpiRecourseFeasible X f P T x θ y) (l : Optimization.SupportLeaf T) :
    P.IsFeasible (Optimization.leafCondExp (discreteMarginalProb f x) T l) (y l) := h.2.2 l

/-- Optimal value of the dynamic tree-epigraph lower-bound problem on partition tree `T`. -/
@[expose] noncomputable def epiMasterLowerBound {m n n₂ K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (P : RecourseLP m n n₂) (T : Optimization.SupportPartitionTree n K) : ℝ :=
  sInf {v : ℝ | ∃ x θ y, IsEpiRecourseFeasible X f P T x θ y ∧
    v = cost x + θ (Optimization.SupportNode.rootNode T)}

lemma epiMasterLowerBound_def {m n n₂ K L : ℕ} (X : Set (Fin n → Fin (L + 1) → ℝ))
    (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ) (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (P : RecourseLP m n n₂) (T : Optimization.SupportPartitionTree n K) :
    epiMasterLowerBound X cost f P T = sInf {v : ℝ | ∃ x θ y, IsEpiRecourseFeasible X f P T x θ y ∧
      v = cost x + θ (Optimization.SupportNode.rootNode T)} := rfl

@[simp, grind =] lemma epiMasterLowerBound_apply {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (T : Optimization.SupportPartitionTree n K) :
    epiMasterLowerBound X cost f P T = sInf {v : ℝ | ∃ x θ y, IsEpiRecourseFeasible X f P T x θ y ∧
      v = cost x + θ (Optimization.SupportNode.rootNode T)} := rfl

/-- Any epigraph-feasible `(x, θ, y)` lower-bounds `θ (rootNode T)` by
`treeLowerBound f P.recourseVal T x`. -/
theorem treeLowerBound_le_root_of_epiFeasible {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ}
    {P : RecourseLP m n n₂} {T : Optimization.SupportPartitionTree n K}
    {x : Fin n → Fin (L + 1) → ℝ} {θ : Optimization.SupportNode T → ℝ}
    {y : Optimization.SupportLeaf T → Fin n₂ → ℝ}
    (hm : ∀ i κ, 0 ≤ discreteMarginalProb f x i κ)
    (hD : ∃ α β, P.IsDualFeasible α β) (hFeas : IsEpiRecourseFeasible X f P T x θ y) :
    treeLowerBound f P.recourseVal T x ≤ θ (Optimization.SupportNode.rootNode T) := by
  rw [treeLowerBound_apply]
  refine (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
    (P.recourseVal_le (P.bddBelow_of_dualFeasible hD _) (hFeas.leafFeasible l))
    (Optimization.leafProb_nonneg hm l)).trans
    (Optimization.sum_leafProb_mul_le_root hm hFeas.treeEpigraph)

/-- Exact equivalence `epiMasterLowerBound = treeMasterLowerBound` for general
probability-weighted feasible regions `X`. -/
theorem epiMasterLowerBound_eq_treeMasterLowerBound_of_probWeights {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (T : Optimization.SupportPartitionTree n K)
    (hm : ∀ x ∈ X, ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i))
    (hBdd : BddBelow ((fun x ↦ cost x + treeLowerBound f P.recourseVal T x) '' X))
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y₀, P.IsFeasible ξ y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    epiMasterLowerBound X cost f P T = treeMasterLowerBound X cost f P.recourseVal T := by
  classical
  let A : Set ℝ := {v : ℝ | ∃ x θ y, IsEpiRecourseFeasible X f P T x θ y ∧
    v = cost x + θ (Optimization.SupportNode.rootNode T)}
  let B : Set ℝ := (fun x ↦ cost x + treeLowerBound f P.recourseVal T x) '' X
  change sInf A = sInf B
  have hBA : B ⊆ A := by
    rintro v ⟨x, hx, rfl⟩
    have hLeafP : ∀ l : Optimization.SupportLeaf T,
        ∃ y₀, P.IsFeasible (Optimization.leafCondExp (discreteMarginalProb f x) T l) y₀ :=
      fun l ↦ hP _ (Optimization.leafCondExp_mem_box (hm x hx) l)
    let yOpt : Optimization.SupportLeaf T → Fin n₂ → ℝ := fun l ↦
      (P.exists_primalOptimal_and_dualOptimal_recourse (hLeafP l) hD).choose
    have hyOpt : ∀ l : Optimization.SupportLeaf T,
        P.IsPrimalOptimal (Optimization.leafCondExp (discreteMarginalProb f x) T l) (yOpt l) :=
      fun l ↦ (P.exists_primalOptimal_and_dualOptimal_recourse
        (hLeafP l) hD).choose_spec.choose_spec.choose_spec.1
    let θOpt := Optimization.canonicalTreeEpigraph (discreteMarginalProb f x) T
      (fun l ↦ P.q ⬝ᵥ yOpt l)
    refine ⟨x, θOpt, yOpt, ⟨hx, Optimization.isTreeEpigraphFeasible_canonicalTreeEpigraph _ _ _,
      fun l ↦ (hyOpt l).isFeasible⟩, ?_⟩
    dsimp only [θOpt]; rw [Optimization.canonicalTreeEpigraph_root_eq, treeLowerBound_apply]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [(hyOpt l).dotProduct_eq_recourseVal]
  have hAB : ∀ v ∈ A, ∃ b ∈ B, b ≤ v := by
    rintro v ⟨x, θ, y, hFeas, rfl⟩
    exact ⟨cost x + treeLowerBound f P.recourseVal T x, ⟨x, hFeas.mem, rfl⟩, add_le_add_right
      (treeLowerBound_le_root_of_epiFeasible (fun i κ ↦ (hm x hFeas.mem i).nonneg κ) hD hFeas) _⟩
  rcases Set.eq_empty_or_nonempty X with rfl | hXne
  · simp [A, B, isEpiRecourseFeasible_iff]
  · have hBne : B.Nonempty := hXne.image _
    have hAbdd : BddBelow A := let ⟨δ, hδ⟩ := hBdd; ⟨δ, fun v hv ↦
      let ⟨_, hb, hbv⟩ := hAB v hv; (hδ hb).trans hbv⟩
    refine le_antisymm (csInf_le_csInf hAbdd hBne hBA) (le_csInf (hBne.mono hBA) fun v hv ↦ ?_)
    obtain ⟨b, hb, hbv⟩ := hAB v hv; exact (csInf_le hBdd hb).trans hbv

/-- Exact equivalence `epiMasterLowerBound = treeMasterLowerBound` over any one-hot binary
feasible set `X`. -/
theorem epiMasterLowerBound_eq_treeMasterLowerBound {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (T : Optimization.SupportPartitionTree n K)
    (hX : ∀ x ∈ X, IsOneHotBinary x) (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y₀, P.IsFeasible ξ y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    epiMasterLowerBound X cost f P T = treeMasterLowerBound X cost f P.recourseVal T :=
  epiMasterLowerBound_eq_treeMasterLowerBound_of_probWeights X cost f P T
    (fun x hx ↦ isProbWeights_discreteMarginalProb hf (hX x hx))
    (bddBelow_image_of_subset_isOneHotBinary hX _) hP hD

/-- Monotonicity of the dynamic epigraph lower bound under super-tree refinement. -/
theorem epiMasterLowerBound_mono_refine {m n n₂ K L : ℕ}
    {X : Set (Fin n → Fin (L + 1) → ℝ)} (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    {T T' : Optimization.SupportPartitionTree n K} (hNe : X.Nonempty)
    (hX : ∀ x ∈ X, IsOneHotBinary x) (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hT' : T'.IsPathDistinct) (hRef : IsSuperTree T T')
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y₀, P.IsFeasible ξ y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    epiMasterLowerBound X cost f P T ≤ epiMasterLowerBound X cost f P T' := by
  rw [epiMasterLowerBound_eq_treeMasterLowerBound X cost f P T hX hf hP hD,
    epiMasterLowerBound_eq_treeMasterLowerBound X cost f P T' hX hf hP hD]
  exact treeMasterLowerBound_mono_refine cost hNe hX hf hT' hRef
    (P.convexOn_recourseVal_of_dualFeasible (Optimization.convex_supportBox n K) hP hD)

/-- At the full partition tree `Optimization.fullTree n K`, `epiMasterLowerBound` equals the
deterministic-equivalent optimal value `multiProgramOptVal X cost f P`. -/
theorem epiMasterLowerBound_fullTree_eq_multiProgramOptVal {m n n₂ K L : ℕ}
    (X : Set (Fin n → Fin (L + 1) → ℝ)) (cost : (Fin n → Fin (L + 1) → ℝ) → ℝ)
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (P : RecourseLP m n n₂)
    (hX : ∀ x ∈ X, IsOneHotBinary x) (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hP : ∀ ξ ∈ Optimization.supportBox n K, ∃ y₀, P.IsFeasible ξ y₀)
    (hD : ∃ α β, P.IsDualFeasible α β) :
    epiMasterLowerBound X cost f P (Optimization.fullTree n K) =
      multiProgramOptVal X cost f P := by
  rw [epiMasterLowerBound_eq_treeMasterLowerBound X cost f P _ hX hf hP hD]
  exact treeMasterLowerBound_fullTree_eq_multiProgramOptVal X cost f P hX hf
    (fun ξ ↦ hP _ (Optimization.gridPoint_mem_supportBox ξ)) hD

end EpigraphReformulation

/-! ### 3. Leaf selection rule -/

section LeafSelection

/-- Probability-weighted bound difference `D^\lambda(x)` at leaf `l` of partition tree `T`. -/
@[expose] def leafGap {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) (l : Optimization.SupportLeaf T) : ℝ :=
  Optimization.leafProb (discreteMarginalProb f x) T l *
    (Θtilde (Optimization.leafCondExp (discreteMarginalProb f x) T l) -
      Θ (Optimization.leafCondExp (discreteMarginalProb f x) T l))

lemma leafGap_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) (l : Optimization.SupportLeaf T) :
    leafGap f Θ Θtilde T x l = Optimization.leafProb (discreteMarginalProb f x) T l *
      (Θtilde (Optimization.leafCondExp (discreteMarginalProb f x) T l) -
        Θ (Optimization.leafCondExp (discreteMarginalProb f x) T l)) := rfl

@[simp, grind =] lemma leafGap_apply {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) (l : Optimization.SupportLeaf T) :
    leafGap f Θ Θtilde T x l = Optimization.leafProb (discreteMarginalProb f x) T l *
      (Θtilde (Optimization.leafCondExp (discreteMarginalProb f x) T l) -
        Θ (Optimization.leafCondExp (discreteMarginalProb f x) T l)) := rfl

/-- The sum of leaf gaps over all leaves of `T` equals `treeUpperBound - treeLowerBound`. -/
theorem sum_leafGap_eq_sub {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (x : Fin n → Fin (L + 1) → ℝ) :
    ∑ l : Optimization.SupportLeaf T, leafGap f Θ Θtilde T x l =
      treeUpperBound f Θtilde T x - treeLowerBound f Θ T x := by
  simp only [leafGap_apply, treeUpperBound_apply, treeLowerBound_apply, mul_sub,
    Finset.sum_sub_distrib]

/-- Nonnegativity of `leafGap` from nonnegative marginal weights and pointwise domination
`Θ ≤ Θtilde` on `supportBox n K`. -/
theorem leafGap_nonneg_of_probWeights {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ i, Optimization.IsProbWeights (discreteMarginalProb f x i))
    (hDom : ∀ z ∈ Optimization.supportBox n K, Θ z ≤ Θtilde z)
    (l : Optimization.SupportLeaf T) : 0 ≤ leafGap f Θ Θtilde T x l := by
  rw [leafGap_apply]
  exact mul_nonneg (Optimization.leafProb_nonneg (fun i κ ↦ (hm i).nonneg κ) l)
    (sub_nonneg.mpr (hDom _ (Optimization.leafCondExp_mem_box hm l)))

/-- Nonnegativity of `leafGap` for any one-hot binary allocation `x` when `Θ ≤ Θtilde` on
`supportBox n K`. -/
theorem leafGap_nonneg {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) (hx : IsOneHotBinary x)
    (hDom : ∀ z ∈ Optimization.supportBox n K, Θ z ≤ Θtilde z)
    (l : Optimization.SupportLeaf T) : 0 ≤ leafGap f Θ Θtilde T x l :=
  leafGap_nonneg_of_probWeights (isProbWeights_discreteMarginalProb hf hx) hDom l

private lemma exists_grid_agree_fixedCoords {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : Optimization.SupportPartitionTree n K} (l : Optimization.SupportLeaf T),
      ∃ ξ : Fin n → Fin (K + 1),
        ∀ i ∈ l.fixedCoords, Optimization.leafCondExp p T l i = (ξ i : ℝ)
  | .leaf, .here => ⟨fun _ ↦ 0, fun _ hi ↦ by simp at hi⟩
  | .branch j _, .child κ l' => by
    obtain ⟨ξ', hξ'⟩ := exists_grid_agree_fixedCoords p l'
    refine ⟨Function.update ξ' j κ, fun i hi ↦ ?_⟩
    rw [Optimization.SupportLeaf.fixedCoords_child, Finset.mem_insert] at hi
    rw [Optimization.leafCondExp_branch]
    rcases hi with rfl | hi'
    · rw [Function.update_self, Function.update_self]
    · by_cases hij : i = j
      · subst hij; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hij, Function.update_of_ne hij]; exact hξ' i hi'

/-- If every coordinate is fixed at leaf `l`, then `leafCondExp` coincides with a discrete grid
point `ξ : Fin n → Fin (K + 1)`. -/
theorem leafCondExp_eq_grid_of_all_fixed {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {T : Optimization.SupportPartitionTree n K} {l : Optimization.SupportLeaf T}
    (hAll : l.fixedCoords = Finset.univ) :
    ∃ ξ : Fin n → Fin (K + 1), Optimization.leafCondExp p T l = fun i ↦ (ξ i : ℝ) :=
  let ⟨ξ, hξ⟩ := exists_grid_agree_fixedCoords p l
  ⟨ξ, funext fun i ↦ hξ i (hAll.symm ▸ Finset.mem_univ i)⟩

/-- If `leafGap f Θ Θtilde T x l > 0` and `Θtilde` agrees with `Θ` on grid points
`Fin n → Fin (K + 1)`, then not all coordinates can be fixed at leaf `l`. -/
theorem not_all_fixed_of_leafGap_pos {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    {l : Optimization.SupportLeaf T} (hPos : 0 < leafGap f Θ Θtilde T x l)
    (hGrid : ∀ ξ : Fin n → Fin (K + 1), Θtilde (fun i ↦ (ξ i : ℝ)) = Θ (fun i ↦ (ξ i : ℝ))) :
    l.fixedCoords ≠ Finset.univ := by
  intro hAll; obtain ⟨ξ, hξ⟩ := leafCondExp_eq_grid_of_all_fixed (discreteMarginalProb f x) hAll
  rw [leafGap_apply, hξ, hGrid ξ, sub_self, mul_zero] at hPos; exact lt_irrefl 0 hPos

/-- Existence of an unfixed coordinate `i ∉ l.fixedCoords` whenever `0 < leafGap f Θ Θtilde T x l`
and `Θtilde` equals `Θ` on grid points. -/
theorem exists_unfixed_of_leafGap_pos {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {x : Fin n → Fin (L + 1) → ℝ}
    {l : Optimization.SupportLeaf T} (hPos : 0 < leafGap f Θ Θtilde T x l)
    (hGrid : ∀ ξ : Fin n → Fin (K + 1), Θtilde (fun i ↦ (ξ i : ℝ)) = Θ (fun i ↦ (ξ i : ℝ))) :
    ∃ i : Fin n, i ∉ l.fixedCoords := by
  by_contra hAll; push Not at hAll
  exact not_all_fixed_of_leafGap_pos hPos hGrid (Finset.eq_univ_iff_forall.mpr hAll)

/-- Leaf-selection rule picking a leaf `lStar` maximizing `leafGap f Θ Θtilde T x`. -/
@[expose] noncomputable def selectMaxGapLeaf {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ) :
    Optimization.SupportLeaf T :=
  (Finset.univ.exists_max_image (leafGap f Θ Θtilde T x) Finset.univ_nonempty).choose

/-- Optimality specification for `selectMaxGapLeaf`: no leaf has strictly larger gap. -/
theorem selectMaxGapLeaf_spec {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (x : Fin n → Fin (L + 1) → ℝ)
    (l : Optimization.SupportLeaf T) :
    leafGap f Θ Θtilde T x l ≤ leafGap f Θ Θtilde T x (selectMaxGapLeaf f Θ Θtilde T x) :=
  (Finset.univ.exists_max_image (leafGap f Θ Θtilde T x)
    Finset.univ_nonempty).choose_spec.2 l (Finset.mem_univ l)

end LeafSelection

/-! ### 4. Component selection and one-step gap reduction -/

section ComponentSelection

/-- Marginal-weighted child gap objective `∑ κ, p_i(κ) D^{\Lambda(\lambda,i,\kappa)}(x)` used in
the component selection rule. -/
@[expose] def expectedChildGap {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) (x : Fin n → Fin (L + 1) → ℝ) : ℝ :=
  ∑ κ : Fin (K + 1), discreteMarginalProb f x i κ *
    leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ)

lemma expectedChildGap_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) (x : Fin n → Fin (L + 1) → ℝ) :
    expectedChildGap f Θ Θtilde T l i x = ∑ κ : Fin (K + 1), discreteMarginalProb f x i κ *
      leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ) := rfl

@[simp, grind =] lemma expectedChildGap_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T) (i : Fin n)
    (x : Fin n → Fin (L + 1) → ℝ) :
    expectedChildGap f Θ Θtilde T l i x = ∑ κ : Fin (K + 1), discreteMarginalProb f x i κ *
      leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ) := rfl

/-- Sum of child leaf gaps `∑ κ, D^{\Lambda(\lambda,i,\kappa)}(x)` created by splitting leaf
`l` along coordinate `i`. -/
@[expose] def refinedChildGapSum {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) (x : Fin n → Fin (L + 1) → ℝ) : ℝ :=
  ∑ κ : Fin (K + 1),
    leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ)

lemma refinedChildGapSum_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) (x : Fin n → Fin (L + 1) → ℝ) :
    refinedChildGapSum f Θ Θtilde T l i x = ∑ κ : Fin (K + 1),
      leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ) := rfl

@[simp, grind =] lemma refinedChildGapSum_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T) (i : Fin n)
    (x : Fin n → Fin (L + 1) → ℝ) :
    refinedChildGapSum f Θ Θtilde T l i x = ∑ κ : Fin (K + 1),
      leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ) := rfl

/-- Monotone one-step reduction of the child gap sum under splitting an unfixed coordinate `i`:
`refinedChildGapSum f Θ Θtilde T l i x ≤ leafGap f Θ Θtilde T x l` for convex `Θ` and concave
`Θtilde`. -/
theorem refinedChildGapSum_le_leafGap {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {l : Optimization.SupportLeaf T} {i : Fin n}
    {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ j, Optimization.IsProbWeights (discreteMarginalProb f x j))
    (hi : i ∉ l.fixedCoords) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ)
    (hΘtilde : ConcaveOn ℝ (Optimization.supportBox n K) Θtilde) :
    refinedChildGapSum f Θ Θtilde T l i x ≤ leafGap f Θ Θtilde T x l := by
  let p := discreteMarginalProb f x
  have hFactor : refinedChildGapSum f Θ Θtilde T l i x = Optimization.leafProb p T l *
      (∑ κ : Fin (K + 1), p i κ * Θtilde (Optimization.leafCondExp p (T.refineLeaf l i)
          (Optimization.refinedChildLeaf l i κ)) -
        ∑ κ : Fin (K + 1), p i κ * Θ (Optimization.leafCondExp p (T.refineLeaf l i)
          (Optimization.refinedChildLeaf l i κ))) := by
    simp only [refinedChildGapSum_apply, leafGap_apply, p,
      Optimization.leafProb_refinedChildLeaf, mul_assoc, ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib]
  rw [hFactor, leafGap_apply]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (Optimization.sum_mul_refinedChildLeaf_le_of_concaveOn hm l hi hΘtilde)
      (Optimization.le_sum_mul_refinedChildLeaf_of_convexOn hm l hi hΘ))
    (Optimization.leafProb_nonneg (fun j κ ↦ (hm j).nonneg κ) l)

/-- Under probability weights and `Θ ≤ Θtilde` on `supportBox n K`, `expectedChildGap` is at most
`refinedChildGapSum`. -/
theorem expectedChildGap_le_refinedChildGapSum {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {l : Optimization.SupportLeaf T} {i : Fin n}
    {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ j, Optimization.IsProbWeights (discreteMarginalProb f x j))
    (hDom : ∀ z ∈ Optimization.supportBox n K, Θ z ≤ Θtilde z) :
    expectedChildGap f Θ Θtilde T l i x ≤ refinedChildGapSum f Θ Θtilde T l i x := by
  rw [expectedChildGap_apply, refinedChildGapSum_apply]
  refine Finset.sum_le_sum fun κ _ ↦ ?_
  simpa using mul_le_mul_of_nonneg_right ((hm i).le_one κ)
    (leafGap_nonneg_of_probWeights hm hDom (Optimization.refinedChildLeaf l i κ))

/-- Monotone one-step improvement for `expectedChildGap` when `Θ ≤ Θtilde` on `supportBox n K`,
`Θ` is convex, and `Θtilde` is concave. -/
theorem expectedChildGap_le_leafGap {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {l : Optimization.SupportLeaf T} {i : Fin n}
    {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ j, Optimization.IsProbWeights (discreteMarginalProb f x j))
    (hi : i ∉ l.fixedCoords) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ)
    (hΘtilde : ConcaveOn ℝ (Optimization.supportBox n K) Θtilde)
    (hDom : ∀ z ∈ Optimization.supportBox n K, Θ z ≤ Θtilde z) :
    expectedChildGap f Θ Θtilde T l i x ≤ leafGap f Θ Θtilde T x l :=
  (expectedChildGap_le_refinedChildGapSum hm hDom).trans
    (refinedChildGapSum_le_leafGap hm hi hΘ hΘtilde)

/-- Exact telescoping total-gap update under splitting leaf `l` along coordinate `i`. -/
theorem sum_leafGap_refineLeaf_eq {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (i : Fin n) (x : Fin n → Fin (L + 1) → ℝ) :
    ∑ l' : Optimization.SupportLeaf (T.refineLeaf l i),
        leafGap f Θ Θtilde (T.refineLeaf l i) x l' =
      (∑ l' : Optimization.SupportLeaf T, leafGap f Θ Θtilde T x l') -
        (leafGap f Θ Θtilde T x l - refinedChildGapSum f Θ Θtilde T l i x) := by
  classical
  rw [Optimization.sum_supportLeaf_refineLeaf l i]
  have hUnsplit :
      ∑ l' : {a : Optimization.SupportLeaf T // a ≠ l},
          leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.unsplitLeaf l i l') =
        ∑ l' : {a : Optimization.SupportLeaf T // a ≠ l}, leafGap f Θ Θtilde T x l'.1 := by
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    simp only [leafGap_apply, Optimization.leafProb_unsplitLeaf,
      Optimization.leafCondExp_unsplitLeaf]
  have hSplitT : ∑ l' : Optimization.SupportLeaf T, leafGap f Θ Θtilde T x l' =
      (∑ l' : {a : Optimization.SupportLeaf T // a ≠ l}, leafGap f Θ Θtilde T x l'.1) +
        leafGap f Θ Θtilde T x l := by
    rw [← Finset.sum_erase_add Finset.univ (fun a ↦ leafGap f Θ Θtilde T x a) (Finset.mem_univ l)]
    exact congrArg (· + leafGap f Θ Θtilde T x l) (Finset.sum_subtype (Finset.univ.erase l)
      (p := fun a ↦ a ≠ l) (fun a ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
      (fun a ↦ leafGap f Θ Θtilde T x a))
  rw [hUnsplit, ← refinedChildGapSum_apply, hSplitT]; ring

/-- Splitting leaf `l` on an unfixed coordinate `i ∉ l.fixedCoords` does not increase the total
leaf gap. -/
theorem sum_leafGap_refineLeaf_le {n K L : ℕ}
    {f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ} {Θ Θtilde : (Fin n → ℝ) → ℝ}
    {T : Optimization.SupportPartitionTree n K} {l : Optimization.SupportLeaf T} {i : Fin n}
    {x : Fin n → Fin (L + 1) → ℝ}
    (hm : ∀ j, Optimization.IsProbWeights (discreteMarginalProb f x j))
    (hi : i ∉ l.fixedCoords) (hΘ : ConvexOn ℝ (Optimization.supportBox n K) Θ)
    (hΘtilde : ConcaveOn ℝ (Optimization.supportBox n K) Θtilde) :
    ∑ l' : Optimization.SupportLeaf (T.refineLeaf l i),
        leafGap f Θ Θtilde (T.refineLeaf l i) x l' ≤
      ∑ l' : Optimization.SupportLeaf T, leafGap f Θ Θtilde T x l' := by
  rw [sum_leafGap_refineLeaf_eq]; linarith [refinedChildGapSum_le_leafGap hm hi hΘ hΘtilde]

/-- Component-selection rule choosing an unfixed coordinate minimizing `expectedChildGap`. -/
@[expose] noncomputable def selectMinExpectedGapCoord {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (x : Fin n → Fin (L + 1) → ℝ) (hUnf : ∃ i : Fin n, i ∉ l.fixedCoords) :
    {i : Fin n // i ∉ l.fixedCoords} :=
  let s := Finset.univ.filter (fun i ↦ i ∉ l.fixedCoords)
  have hs : s.Nonempty := let ⟨i, hi⟩ := hUnf; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let hex := s.exists_min_image (fun i ↦ expectedChildGap f Θ Θtilde T l i x) hs
  ⟨hex.choose, (Finset.mem_filter.mp hex.choose_spec.1).2⟩

/-- Minimality specification for `selectMinExpectedGapCoord`. -/
theorem selectMinExpectedGapCoord_spec {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (x : Fin n → Fin (L + 1) → ℝ) (hUnf : ∃ i : Fin n, i ∉ l.fixedCoords)
    (i : Fin n) (hi : i ∉ l.fixedCoords) :
    expectedChildGap f Θ Θtilde T l (selectMinExpectedGapCoord f Θ Θtilde T l x hUnf).1 x ≤
      expectedChildGap f Θ Θtilde T l i x := by
  classical
  let s := Finset.univ.filter (fun j ↦ j ∉ l.fixedCoords)
  exact (s.exists_min_image (fun j ↦ expectedChildGap f Θ Θtilde T l j x)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).choose_spec.2
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Component-selection rule choosing an unfixed coordinate minimizing the total post-refinement
child gap sum `refinedChildGapSum`. -/
@[expose] noncomputable def selectMinRefinedGapCoord {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (x : Fin n → Fin (L + 1) → ℝ) (hUnf : ∃ i : Fin n, i ∉ l.fixedCoords) :
    {i : Fin n // i ∉ l.fixedCoords} :=
  let s := Finset.univ.filter (fun i ↦ i ∉ l.fixedCoords)
  have hs : s.Nonempty := let ⟨i, hi⟩ := hUnf; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let hex := s.exists_min_image (fun i ↦ refinedChildGapSum f Θ Θtilde T l i x) hs
  ⟨hex.choose, (Finset.mem_filter.mp hex.choose_spec.1).2⟩

/-- Minimality specification for `selectMinRefinedGapCoord`. -/
theorem selectMinRefinedGapCoord_spec {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (x : Fin n → Fin (L + 1) → ℝ) (hUnf : ∃ i : Fin n, i ∉ l.fixedCoords)
    (i : Fin n) (hi : i ∉ l.fixedCoords) :
    refinedChildGapSum f Θ Θtilde T l (selectMinRefinedGapCoord f Θ Θtilde T l x hUnf).1 x ≤
      refinedChildGapSum f Θ Θtilde T l i x := by
  classical
  let s := Finset.univ.filter (fun j ↦ j ∉ l.fixedCoords)
  exact (s.exists_min_image (fun j ↦ refinedChildGapSum f Θ Θtilde T l j x)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).choose_spec.2
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- `selectMinRefinedGapCoord` minimizes the resulting bound gap
`treeUpperBound f Θtilde (T.refineLeaf l i) x - treeLowerBound f Θ (T.refineLeaf l i) x` among
all unfixed coordinates `i ∉ l.fixedCoords`. -/
theorem selectMinRefinedGapCoord_minimizes_boundGap {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (x : Fin n → Fin (L + 1) → ℝ) (hUnf : ∃ i : Fin n, i ∉ l.fixedCoords)
    (i : Fin n) (hi : i ∉ l.fixedCoords) :
    let iStar := (selectMinRefinedGapCoord f Θ Θtilde T l x hUnf).1
    treeUpperBound f Θtilde (T.refineLeaf l iStar) x -
        treeLowerBound f Θ (T.refineLeaf l iStar) x ≤
      treeUpperBound f Θtilde (T.refineLeaf l i) x - treeLowerBound f Θ (T.refineLeaf l i) x := by
  intro iStar; rw [← sum_leafGap_eq_sub, ← sum_leafGap_eq_sub, sum_leafGap_refineLeaf_eq,
    sum_leafGap_refineLeaf_eq]; linarith [selectMinRefinedGapCoord_spec f Θ Θtilde T l x hUnf i hi]

end ComponentSelection

end Papers.arxiv_2409_08403
