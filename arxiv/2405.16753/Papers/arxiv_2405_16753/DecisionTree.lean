module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhefan Li, Pingyi Fan, "Multi-answer
   Constrained Optimal Querying: Maximum Information Gain Coding", arXiv:2405.16753 (v1),
   https://arxiv.org/abs/2405.16753v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2405_16753.Partitions

/-!
# $D$-ary Query Decision Trees and Maximum Information Gain Coding (MIGC)

Formalizes $D$-ary identification decision trees, constrained and unconstrained MIGC decision
trees (`arXiv:2405.16753v1`, Sections II--III), prefix-free codeword extraction `codeword`,
codeword lengths `codeLength`, existence of unconstrained MIGC decision trees, and the path
extraction API `nodeAlong` used in the optimality analysis.

## Main declarations
- `DecisionTree`, `DecisionTree.support`, `DecisionTree.IsValidTree`, `DecisionTree.IsValidFor`
- `DecisionTree.IsConstrainedMIGCTree`, `DecisionTree.IsMIGCTree`,
  `DecisionTree.isMIGCTree_iff_constrained_univ`
- `DecisionTree.codeword?`, `DecisionTree.codeword`, `DecisionTree.codeLength`,
  `DecisionTree.IsValidFor.isPrefixFreeCode`,
  `DecisionTree.IsValidFor.pmfEntropyBase_le_expectedCodeLength`
- `DecisionTree.nodeAlong`, `DecisionTree.exists_isMIGCTree`

## Source correspondence
In `MIGC.tex` (`arXiv:2405.16753v1`, Sections II--III-A):
- Decision-tree representation (`MIGC.tex:225-247`, `MIGC.tex:288-301`):
  `DecisionTree`, `DecisionTree.IsValidTree`, `DecisionTree.IsValidFor`
- Constrained and unconstrained top-down MIGC construction (`MIGC.tex:288-290`):
  `DecisionTree.IsConstrainedMIGCTree`, `DecisionTree.IsMIGCTree`,
  `DecisionTree.exists_isMIGCTree`

## Formalization Notes
None in the decision-tree construction.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_16753

/-- A $D$-ary identification decision tree over source alphabet `X`:
- `empty` represents an empty subset node (`∅`),
- `leaf x` represents a singleton leaf node `{x}`,
- `branch ch` splits a non-singleton subset into `D` child subtrees `ch : Fin D → DecisionTree D X`.
-/
inductive DecisionTree (D : ℕ) (X : Type*) : Type _
  | empty : DecisionTree D X
  | leaf (x : X) : DecisionTree D X
  | branch (ch : Fin D → DecisionTree D X) : DecisionTree D X

namespace DecisionTree

variable {X : Type*} {D : ℕ}

/-- The subset of symbols covered by a decision tree. -/
def support [DecidableEq X] : DecisionTree D X → Finset X
  | .empty => ∅
  | .leaf x => {x}
  | .branch ch => Finset.univ.biUnion fun j ↦ support (ch j)

/-- Simplification for `support .empty`. -/
@[simp, grind =] lemma support_empty [DecidableEq X] :
    (empty : DecisionTree D X).support = ∅ := by rfl

/-- Simplification for `support (.leaf x)`. -/
@[simp, grind =] lemma support_leaf [DecidableEq X] (x : X) :
    (leaf x : DecisionTree D X).support = {x} := by rfl

/-- Simplification for `support (.branch ch)`. -/
@[simp, grind =] lemma support_branch [DecidableEq X] (ch : Fin D → DecisionTree D X) :
    (branch ch).support = Finset.univ.biUnion fun j ↦ (ch j).support := by rfl

/-- A decision tree is structurally valid if every internal `branch` node covers at least two
distinct symbols, partitions its support into pairwise disjoint child supports, and has valid
subtrees. -/
def IsValidTree [DecidableEq X] : DecisionTree D X → Prop
  | .empty => True
  | .leaf _ => True
  | .branch ch =>
      2 ≤ (branch ch).support.card ∧
      Pairwise (fun j q ↦ Disjoint (ch j).support (ch q).support) ∧
      ∀ j : Fin D, IsValidTree (ch j)

/-- Simplification of `IsValidTree` at `.empty`. -/
@[simp] lemma isValidTree_empty [DecidableEq X] :
    (empty : DecisionTree D X).IsValidTree ↔ True := by
  simp [IsValidTree]

/-- Simplification of `IsValidTree` at `.leaf x`. -/
@[simp] lemma isValidTree_leaf [DecidableEq X] (x : X) :
    (leaf x : DecisionTree D X).IsValidTree ↔ True := by
  simp [IsValidTree]

/-- Simplification of `IsValidTree` at `.branch ch`. -/
@[simp] lemma isValidTree_branch [DecidableEq X] (ch : Fin D → DecisionTree D X) :
    (branch ch).IsValidTree ↔
      2 ≤ (branch ch).support.card ∧
      Pairwise (fun j q ↦ Disjoint (ch j).support (ch q).support) ∧
      ∀ j : Fin D, (ch j).IsValidTree := by
  simp [IsValidTree]

/-- A decision tree `t` is valid for a subset `V : Finset X` if `t.IsValidTree` and
`t.support = V`. -/
def IsValidFor [DecidableEq X] (V : Finset X) (t : DecisionTree D X) : Prop :=
  t.IsValidTree ∧ t.support = V

/-- Definitional unfolding of `IsValidFor`. -/
lemma isValidFor_def [DecidableEq X] (V : Finset X) (t : DecisionTree D X) :
    t.IsValidFor V = (t.IsValidTree ∧ t.support = V) := by rfl

/-- Equivalence characterization of `IsValidFor`. -/
@[simp, grind =] lemma isValidFor_iff [DecidableEq X] (V : Finset X) (t : DecisionTree D X) :
    t.IsValidFor V ↔ t.IsValidTree ∧ t.support = V := by rfl

/-- The `DPartition D t.support` induced by the children of a valid `branch ch` node. -/
def branchPartition [DecidableEq X] {ch : Fin D → DecisionTree D X}
    (hdisj : Pairwise fun j q ↦ Disjoint (ch j).support (ch q).support) :
    DPartition D (branch ch).support :=
  DPartition.ofBiUnion (fun j ↦ (ch j).support) (support_branch ch).symm hdisj

/-- Evaluation of `branchPartition` parts. -/
@[simp, grind =] lemma branchPartition_parts [DecidableEq X] {ch : Fin D → DecisionTree D X}
    (hdisj : Pairwise fun j q ↦ Disjoint (ch j).support (ch q).support) (j : Fin D) :
    (branchPartition hdisj).parts j = (ch j).support := by
  simp only [branchPartition, DPartition.ofBiUnion_parts]

/-- Constrained MIGC decision tree predicate (`MIGC.tex:288-290`): at every internal `branch`
node with support `V` (`2 ≤ V.card`), the induced child partition equals `Q.restrict V hVA` for
some global query `Q ∈ A` whose restriction is optimal among `{Q'.restrict V h | Q' ∈ A}`. -/
def IsConstrainedMIGCTree [Fintype X] [DecidableEq X] (p : PMF X)
    (A : Set (DPartition D (Finset.univ : Finset X))) : DecisionTree D X → Prop
  | .empty => True
  | .leaf _ => True
  | .branch ch =>
      2 ≤ (branch ch).support.card ∧
      Pairwise (fun j q ↦ Disjoint (ch j).support (ch q).support) ∧
      (∃ (S : DPartition D (branch ch).support),
        (∀ j, S.parts j = (ch j).support) ∧
        IsOptimalPartition p
          {R : DPartition D (branch ch).support |
            ∃ Q ∈ A, R = Q.restrict (branch ch).support (Finset.subset_univ _)} S) ∧
      ∀ j : Fin D, IsConstrainedMIGCTree p A (ch j)

/-- Simplification of `IsConstrainedMIGCTree` at `.empty`. -/
@[simp] lemma isConstrainedMIGCTree_empty [Fintype X] [DecidableEq X] (p : PMF X)
    (A : Set (DPartition D (Finset.univ : Finset X))) :
    (empty : DecisionTree D X).IsConstrainedMIGCTree p A ↔ True := by
  simp [IsConstrainedMIGCTree]

/-- Simplification of `IsConstrainedMIGCTree` at `.leaf x`. -/
@[simp] lemma isConstrainedMIGCTree_leaf [Fintype X] [DecidableEq X] (p : PMF X)
    (A : Set (DPartition D (Finset.univ : Finset X))) (x : X) :
    (leaf x : DecisionTree D X).IsConstrainedMIGCTree p A ↔ True := by
  simp [IsConstrainedMIGCTree]

/-- Simplification of `IsConstrainedMIGCTree` at `.branch ch`. -/
@[simp] lemma isConstrainedMIGCTree_branch [Fintype X] [DecidableEq X] (p : PMF X)
    (A : Set (DPartition D (Finset.univ : Finset X))) (ch : Fin D → DecisionTree D X) :
    (branch ch).IsConstrainedMIGCTree p A ↔
      2 ≤ (branch ch).support.card ∧
      Pairwise (fun j q ↦ Disjoint (ch j).support (ch q).support) ∧
      (∃ (S : DPartition D (branch ch).support),
        (∀ j, S.parts j = (ch j).support) ∧
        IsOptimalPartition p
          {R : DPartition D (branch ch).support |
            ∃ Q ∈ A, R = Q.restrict (branch ch).support (Finset.subset_univ _)} S) ∧
      ∀ j : Fin D, (ch j).IsConstrainedMIGCTree p A := by
  simp [IsConstrainedMIGCTree]

/-- Unconstrained MIGC decision tree predicate (`MIGC.tex:288-290`): at every internal `branch`
node with support `V` (`2 ≤ V.card`), the child partition is an optimal unconstrained $D$-ary
partition of `V`. -/
def IsMIGCTree [DecidableEq X] (p : PMF X) : DecisionTree D X → Prop
  | .empty => True
  | .leaf _ => True
  | .branch ch =>
      2 ≤ (branch ch).support.card ∧
      Pairwise (fun j q ↦ Disjoint (ch j).support (ch q).support) ∧
      (∃ (S : DPartition D (branch ch).support),
        (∀ j, S.parts j = (ch j).support) ∧
        IsOptimalUnconstrainedPartition p S) ∧
      ∀ j : Fin D, IsMIGCTree p (ch j)

/-- Simplification of `IsMIGCTree` at `.empty`. -/
@[simp] lemma isMIGCTree_empty [DecidableEq X] (p : PMF X) :
    (empty : DecisionTree D X).IsMIGCTree p ↔ True := by simp [IsMIGCTree]

/-- Simplification of `IsMIGCTree` at `.leaf x`. -/
@[simp] lemma isMIGCTree_leaf [DecidableEq X] (p : PMF X) (x : X) :
    (leaf x : DecisionTree D X).IsMIGCTree p ↔ True := by simp [IsMIGCTree]

/-- Simplification of `IsMIGCTree` at `.branch ch`. -/
@[simp] lemma isMIGCTree_branch [DecidableEq X] (p : PMF X) (ch : Fin D → DecisionTree D X) :
    (branch ch).IsMIGCTree p ↔
      2 ≤ (branch ch).support.card ∧
      Pairwise (fun j q ↦ Disjoint (ch j).support (ch q).support) ∧
      (∃ (S : DPartition D (branch ch).support),
        (∀ j, S.parts j = (ch j).support) ∧
        IsOptimalUnconstrainedPartition p S) ∧
      ∀ j : Fin D, (ch j).IsMIGCTree p := by simp [IsMIGCTree]

/-- Every unconstrained MIGC decision tree is structurally valid. -/
lemma IsMIGCTree.isValidTree [DecidableEq X] {p : PMF X} {t : DecisionTree D X}
    (hmigc : t.IsMIGCTree p) : t.IsValidTree := by
  induction t with
  | empty => simp
  | leaf x => simp
  | branch ch ih =>
    rw [isMIGCTree_branch] at hmigc
    rw [isValidTree_branch]
    exact ⟨hmigc.1, hmigc.2.1, fun j ↦ ih j (hmigc.2.2.2 j)⟩

/-- Every constrained MIGC decision tree is structurally valid. -/
lemma IsConstrainedMIGCTree.isValidTree [Fintype X] [DecidableEq X] {p : PMF X}
    {A : Set (DPartition D (Finset.univ : Finset X))} {t : DecisionTree D X}
    (hmigc : t.IsConstrainedMIGCTree p A) : t.IsValidTree := by
  induction t with
  | empty => simp
  | leaf x => simp
  | branch ch ih =>
    simp only [IsConstrainedMIGCTree] at hmigc
    rw [isValidTree_branch]
    exact ⟨hmigc.1, hmigc.2.1, fun j ↦ ih j (hmigc.2.2.2 j)⟩

/-- Every `R : DPartition D V` arises as `Q.restrict V (Finset.subset_univ V)` for a global
partition `Q` (when `0 < D` and `X` is finite). -/
lemma exists_restrict_eq [Fintype X] [DecidableEq X] [NeZero D] {V : Finset X}
    (R : DPartition D V) :
    ∃ Q : DPartition D (Finset.univ : Finset X),
      R = Q.restrict V (Finset.subset_univ V) := by
  let Q : DPartition D (Finset.univ : Finset X) := {
    parts := fun j ↦ if j = 0 then R.parts 0 ∪ (Finset.univ \ V) else R.parts j
    mem_iff := fun x ↦ by
      simp only [Finset.mem_univ, true_iff]
      by_cases hxV : x ∈ V
      · obtain ⟨j, hxj⟩ := (R.mem_iff x).mp hxV
        refine ⟨j, ?_⟩
        by_cases hj0 : j = 0
        · subst hj0; simp [hxj]
        · simp [hj0, hxj]
      · exact ⟨0, by simp [hxV]⟩
    disjoint := fun i j hij ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hdisj := fun {a b : Fin D} (hab : a ≠ b) ↦ Finset.disjoint_left.mp (R.disjoint hab)
      split_ifs at hxi hxj with hi hj hj'
      · exact hij (hi.trans hj.symm)
      · rcases Finset.mem_union.mp hxi with hx0 | hxnotV
        · exact hdisj (hi ▸ hij) hx0 hxj
        · exact (Finset.mem_sdiff.mp hxnotV).2 (R.parts_subset j hxj)
      · rcases Finset.mem_union.mp hxj with hx0 | hxnotV
        · subst hj'; exact hdisj hij.symm hx0 hxi
        · exact (Finset.mem_sdiff.mp hxnotV).2 (R.parts_subset i hxi)
      · exact hdisj hij hxi hxj }
  refine ⟨Q, DPartition.ext (funext fun j ↦ ?_)⟩
  rw [DPartition.restrict_parts]
  by_cases hj0 : j = 0
  · subst hj0
    ext x
    simp only [Q, ite_true, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    exact ⟨fun hxj ↦ ⟨Or.inl hxj, R.parts_subset 0 hxj⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_right (· h2)⟩
  · ext x
    simp only [Q, hj0, ite_false, Finset.mem_inter]
    exact ⟨fun hxj ↦ ⟨hxj, R.parts_subset j hxj⟩, fun h ↦ h.1⟩

/-- Unconstrained MIGC coincides with constrained MIGC under `A = Set.univ` when `0 < D`. -/
theorem isMIGCTree_iff_constrained_univ [Fintype X] [DecidableEq X] [NeZero D] (p : PMF X)
    (t : DecisionTree D X) :
    t.IsMIGCTree p ↔ t.IsConstrainedMIGCTree p Set.univ := by
  induction t with
  | empty => simp [IsMIGCTree, IsConstrainedMIGCTree]
  | leaf x => simp [IsMIGCTree, IsConstrainedMIGCTree]
  | branch ch ih =>
    simp only [isMIGCTree_branch, IsConstrainedMIGCTree, isOptimalPartition_iff,
      Set.mem_ofPred_eq, Set.mem_univ, true_and]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_
      (forall_congr' fun j ↦ ih j)
    refine ⟨?_, ?_⟩
    · rintro ⟨S, hparts, hopt⟩
      refine ⟨S, hparts, exists_restrict_eq S, ?_⟩
      rintro R ⟨_, rfl⟩
      exact (isOptimalUnconstrainedPartition_iff p).mp hopt _
    · rintro ⟨S, hparts, _, hopt⟩
      refine ⟨S, hparts, (isOptimalUnconstrainedPartition_iff p).mpr fun R ↦ ?_⟩
      exact hopt R (exists_restrict_eq R)

/-! ### Prefix-free codewords and codeword lengths induced by a decision tree -/

/-- Optional $D$-ary codeword locating `x : X` inside `t : DecisionTree D X`. -/
def codeword? [DecidableEq X] (x : X) : DecisionTree D X → Option (List (Fin D))
  | .empty => none
  | .leaf y => if x = y then some [] else none
  | .branch ch =>
      (List.ofFn (fun j : Fin D ↦ (j, codeword? x (ch j)))).findSome?
        fun p ↦ p.2.map (p.1 :: ·)

/-- $D$-ary codeword of `x : X` in `t : DecisionTree D X` (defaulting to `[]` if `x ∉ t.support`).
-/
def codeword [DecidableEq X] (t : DecisionTree D X) (x : X) : List (Fin D) :=
  (t.codeword? x).getD []

/-- Codeword length (query depth) $L_D(x)$ of symbol `x : X` in `t : DecisionTree D X`. -/
def codeLength [DecidableEq X] (t : DecisionTree D X) (x : X) : ℕ :=
  (t.codeword x).length

/-- Unfolding formula for `DecisionTree.codeLength`. -/
lemma codeLength_def [DecidableEq X] (t : DecisionTree D X) (x : X) :
    t.codeLength x = (t.codeword x).length := by rfl

/-- Evaluation of `codeword?` at `.empty`. -/
@[simp] lemma codeword?_empty [DecidableEq X] (x : X) :
    (empty : DecisionTree D X).codeword? x = none := by
  simp [codeword?]

/-- Evaluation of `codeword?` at `.leaf y`. -/
@[simp] lemma codeword?_leaf [DecidableEq X] (x y : X) :
    (leaf y : DecisionTree D X).codeword? x = if x = y then some [] else none := by
  simp [codeword?]

/-- Evaluation of `codeword` at `.leaf x`. -/
@[simp] lemma codeword_leaf [DecidableEq X] (x : X) :
    (leaf x : DecisionTree D X).codeword x = [] := by
  simp [codeword]

/-- Evaluation of `codeLength` at `.leaf x`. -/
@[simp] lemma codeLength_leaf [DecidableEq X] (x : X) :
    (leaf x : DecisionTree D X).codeLength x = 0 := by
  simp [codeLength_def]

private lemma findSome?_ofFn_eq_some_of_unique {α β : Type*} {n : ℕ}
    (g : Fin n → α) (f : α → Option β) {j₀ : Fin n} {y : β}
    (hj₀ : f (g j₀) = some y) (huniq : ∀ j : Fin n, j ≠ j₀ → f (g j) = none) :
    (List.ofFn g).findSome? f = some y := by
  induction n with
  | zero => exact Fin.elim0 j₀
  | succ m ih =>
    rw [List.ofFn_succ, List.findSome?_cons]
    revert j₀
    intro j₀
    refine Fin.cases ?_ ?_ j₀
    · intro hj₀ _
      rw [hj₀]
    · intro k hk huniq
      have hk0 : (0 : Fin (m + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      rw [huniq 0 hk0]
      exact ih (fun i ↦ g i.succ) hk fun i hik ↦
        huniq i.succ (fun h ↦ hik (Fin.succ_inj.mp h))

/-- `t.codeword? x = some w` implies `x ∈ t.support`. -/
lemma mem_support_of_codeword?_eq_some [DecidableEq X] {t : DecisionTree D X}
    {x : X} {w : List (Fin D)} (hw : t.codeword? x = some w) :
    x ∈ t.support := by
  induction t generalizing w with
  | empty => simp at hw
  | leaf y =>
    simp only [codeword?_leaf] at hw
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy] at hw
  | branch ch ih =>
    simp only [codeword?, List.findSome?_eq_some_iff] at hw
    rcases hw with ⟨_, a, _, heq_list, hmap, _⟩
    have hmem : a ∈ List.ofFn fun j : Fin D ↦ (j, codeword? x (ch j)) := by
      rw [heq_list]
      simp
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hmem
    rcases Option.map_eq_some_iff.mp hmap with ⟨w', hw', _⟩
    simp only [support_branch, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨j', ih j' hw'⟩

/-- At a valid `branch ch` node, if `x ∈ (ch j₀).support` and `(ch j₀).codeword? x = some w₀`,
then `(branch ch).codeword? x = some (j₀ :: w₀)`. -/
lemma codeword?_branch_of_eq_some [DecidableEq X] {ch : Fin D → DecisionTree D X}
    (hdisj : Pairwise fun j q ↦ Disjoint (ch j).support (ch q).support)
    {x : X} {j₀ : Fin D} (hxj₀ : x ∈ (ch j₀).support) {w₀ : List (Fin D)}
    (hw₀ : (ch j₀).codeword? x = some w₀) :
    (branch ch).codeword? x = some (j₀ :: w₀) := by
  simp only [codeword?]
  refine findSome?_ofFn_eq_some_of_unique
    (fun j : Fin D ↦ (j, codeword? x (ch j))) (fun p ↦ p.2.map (p.1 :: ·))
    (j₀ := j₀) (y := j₀ :: w₀) (by simp [hw₀]) fun j hjj₀ ↦ ?_
  have hnone : (ch j).codeword? x = none := by
    by_contra hne
    obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp hne
    exact (Finset.disjoint_left.mp (hdisj hjj₀)) (mem_support_of_codeword?_eq_some hw') hxj₀
  simp [hnone]

/-- In a valid decision tree `t`, every symbol `x ∈ t.support` has a `some w` codeword. -/
lemma exists_codeword?_eq_some [DecidableEq X] {t : DecisionTree D X} (hval : t.IsValidTree)
    {x : X} (hx : x ∈ t.support) :
    ∃ w : List (Fin D), t.codeword? x = some w := by
  induction t with
  | empty => simp at hx
  | leaf y =>
    simp only [support_leaf, Finset.mem_singleton] at hx
    subst hx
    exact ⟨[], by simp⟩
  | branch ch ih =>
    rw [isValidTree_branch] at hval
    simp only [support_branch, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨j₀, hxj₀⟩ := hx
    obtain ⟨w₀, hw₀⟩ := ih j₀ (hval.2.2 j₀) hxj₀
    exact ⟨j₀ :: w₀, codeword?_branch_of_eq_some hval.2.1 hxj₀ hw₀⟩

/-- At a valid `branch ch` node, if `x ∈ (ch j₀).support`, then
`(branch ch).codeword x = j₀ :: (ch j₀).codeword x`. -/
lemma codeword_branch_of_mem [DecidableEq X] {ch : Fin D → DecisionTree D X}
    (hval : (branch ch).IsValidTree) {x : X} {j₀ : Fin D} (hxj₀ : x ∈ (ch j₀).support) :
    (branch ch).codeword x = j₀ :: (ch j₀).codeword x := by
  rw [isValidTree_branch] at hval
  obtain ⟨w₀, hw₀⟩ := exists_codeword?_eq_some (hval.2.2 j₀) hxj₀
  simp [codeword, codeword?_branch_of_eq_some hval.2.1 hxj₀ hw₀, hw₀]

/-- At a valid `branch ch` node, if `x ∈ (ch j₀).support`, then
`(branch ch).codeLength x = (ch j₀).codeLength x + 1`. -/
lemma codeLength_branch_of_mem [DecidableEq X] {ch : Fin D → DecisionTree D X}
    (hval : (branch ch).IsValidTree) {x : X} {j₀ : Fin D} (hxj₀ : x ∈ (ch j₀).support) :
    (branch ch).codeLength x = (ch j₀).codeLength x + 1 := by
  simp [codeLength_def, codeword_branch_of_mem hval hxj₀]

/-- Prefix-freeness of `codeword?` in a valid decision tree: if `t.codeword? x₁ = some w₁`,
`t.codeword? x₂ = some w₂`, and `w₁ <+: w₂`, then `x₁ = x₂`. -/
lemma eq_of_codeword?_prefix [DecidableEq X] {t : DecisionTree D X} (hval : t.IsValidTree)
    {x₁ x₂ : X} {w₁ w₂ : List (Fin D)}
    (hw₁ : t.codeword? x₁ = some w₁) (hw₂ : t.codeword? x₂ = some w₂)
    (hpref : w₁ <+: w₂) : x₁ = x₂ := by
  induction t generalizing w₁ w₂ with
  | empty => simp at hw₁
  | leaf y =>
    simp only [codeword?_leaf] at hw₁ hw₂
    have h1 : x₁ = y := by
      by_cases h : x₁ = y
      · exact h
      · simp [h] at hw₁
    have h2 : x₂ = y := by
      by_cases h : x₂ = y
      · exact h
      · simp [h] at hw₂
    exact h1.trans h2.symm
  | branch ch ih =>
    rw [isValidTree_branch] at hval
    have hx₁ : x₁ ∈ (branch ch).support := mem_support_of_codeword?_eq_some hw₁
    have hx₂ : x₂ ∈ (branch ch).support := mem_support_of_codeword?_eq_some hw₂
    simp only [support_branch, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨j₁, hxj₁⟩ := hx₁
    obtain ⟨j₂, hxj₂⟩ := hx₂
    obtain ⟨u₁, hu₁⟩ := exists_codeword?_eq_some (hval.2.2 j₁) hxj₁
    obtain ⟨u₂, hu₂⟩ := exists_codeword?_eq_some (hval.2.2 j₂) hxj₂
    have heq₁ : j₁ :: u₁ = w₁ := Option.some.inj <|
      (codeword?_branch_of_eq_some hval.2.1 hxj₁ hu₁).symm.trans hw₁
    have heq₂ : j₂ :: u₂ = w₂ := Option.some.inj <|
      (codeword?_branch_of_eq_some hval.2.1 hxj₂ hu₂).symm.trans hw₂
    rw [← heq₁, ← heq₂] at hpref
    obtain ⟨rfl, hpref'⟩ := List.cons_prefix_cons.mp hpref
    exact ih j₁ (hval.2.2 j₁) hu₁ hu₂ hpref'

/-- Every decision tree valid for `Finset.univ` induces an injective prefix-free $D$-ary code
`t.codeword : X → List (Fin D)`. -/
theorem IsValidFor.isPrefixFreeCode [Fintype X] [DecidableEq X]
    {t : DecisionTree D X} (hval : t.IsValidFor (Finset.univ : Finset X)) :
    InformationTheory.IsPrefixFreeCode t.codeword := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]
  intro x₁ x₂ hpref
  have hx₁ : x₁ ∈ t.support := hval.2.symm ▸ Finset.mem_univ x₁
  have hx₂ : x₂ ∈ t.support := hval.2.symm ▸ Finset.mem_univ x₂
  obtain ⟨w₁, hw₁⟩ := exists_codeword?_eq_some hval.1 hx₁
  obtain ⟨w₂, hw₂⟩ := exists_codeword?_eq_some hval.1 hx₂
  have hc₁ : t.codeword x₁ = w₁ := by simp [codeword, hw₁]
  have hc₂ : t.codeword x₂ = w₂ := by simp [codeword, hw₂]
  rw [hc₁, hc₂] at hpref
  exact eq_of_codeword?_prefix hval.1 hw₁ hw₂ hpref

/-- **Universal source-coding lower bound for valid $D$-ary decision trees**: for $D \ge 2$ and
any valid decision tree `t` for `Finset.univ`, $H_D(p) \le L(p, \ell_t)$. -/
theorem IsValidFor.pmfEntropyBase_le_expectedCodeLength [Fintype X] [DecidableEq X] {D : ℕ}
    (hD : 2 ≤ D) (p : PMF X) {t : DecisionTree D X}
    (hval : t.IsValidFor (Finset.univ : Finset X)) :
    InformationTheory.pmfEntropyBase D p ≤
      InformationTheory.expectedCodeLength p t.codeLength := by
  have hcard : Fintype.card (Fin D) = D := Fintype.card_fin D
  have hpf := IsValidFor.isPrefixFreeCode hval
  have hle := hpf.pmfEntropyBase_le_expectedCodeLength (by simpa [hcard] using hD) p
  rwa [hcard] at hle

/-! ### Path extraction along prefixes of codewords (`nodeAlong`) -/

/-- Follow a prefix path `w : List (Fin D)` down a decision tree `t`. -/
def nodeAlong : DecisionTree D X → List (Fin D) → DecisionTree D X
  | t, [] => t
  | .branch ch, j :: rest => nodeAlong (ch j) rest
  | .empty, _ :: _ => .empty
  | .leaf _, _ :: _ => .empty

/-- Simplification of `nodeAlong` on the empty path `[]`. -/
@[simp, grind =] lemma nodeAlong_nil (t : DecisionTree D X) :
    t.nodeAlong [] = t := by
  cases t <;> rfl

/-- Simplification of `nodeAlong` on `(.branch ch)` and `j :: rest`. -/
@[simp, grind =] lemma nodeAlong_branch_cons (ch : Fin D → DecisionTree D X)
    (j : Fin D) (rest : List (Fin D)) :
    (branch ch).nodeAlong (j :: rest) = (ch j).nodeAlong rest := by rfl

/-- In a valid decision tree `t`, if `x ∈ t.support` and `n ≤ t.codeLength x`, then
`t.nodeAlong ((t.codeword x).take n)` is a valid subtree containing `x`. -/
lemma isValidTree_and_mem_nodeAlong_take [DecidableEq X] {t : DecisionTree D X}
    (hval : t.IsValidTree) {x : X} (hx : x ∈ t.support) :
    ∀ {n : ℕ}, n ≤ t.codeLength x →
      (t.nodeAlong ((t.codeword x).take n)).IsValidTree ∧
        x ∈ (t.nodeAlong ((t.codeword x).take n)).support := by
  induction t with
  | empty => simp at hx
  | leaf y =>
    intro n hn
    simp only [support_leaf, Finset.mem_singleton] at hx
    subst hx
    simp only [codeLength_leaf, nonpos_iff_eq_zero] at hn
    subst hn
    simp [hval]
  | branch ch ih =>
    intro n hn
    cases n with
    | zero =>
      exact ⟨hval, hx⟩
    | succ m =>
      have hval_b := hval
      rw [isValidTree_branch] at hval_b
      simp only [support_branch, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨j₀, hxj₀⟩ := hx
      have hcw := codeword_branch_of_mem hval hxj₀
      have hcl : (branch ch).codeLength x = (ch j₀).codeLength x + 1 := by
        simp [codeLength_def, hcw]
      rw [hcl] at hn
      have hm : m ≤ (ch j₀).codeLength x := Nat.succ_le_succ_iff.mp hn
      rw [hcw, List.take_succ_cons, nodeAlong_branch_cons]
      exact ih j₀ (hval_b.2.2 j₀) hxj₀ hm

/-- In an unconstrained MIGC decision tree `t`, every prefix `w.take n` of `w = t.codeword x`
(`n ≤ t.codeLength x`) lands at an unconstrained MIGC subtree. -/
lemma isMIGCTree_nodeAlong_take [DecidableEq X] {p : PMF X} {t : DecisionTree D X}
    (hmigc : t.IsMIGCTree p) {x : X} (hx : x ∈ t.support) :
    ∀ {n : ℕ}, n ≤ t.codeLength x →
      (t.nodeAlong ((t.codeword x).take n)).IsMIGCTree p := by
  induction t with
  | empty => simp at hx
  | leaf y =>
    intro n hn
    simp only [support_leaf, Finset.mem_singleton] at hx
    subst hx
    simp only [codeLength_leaf, nonpos_iff_eq_zero] at hn
    subst hn
    simp [hmigc]
  | branch ch ih =>
    intro n hn
    cases n with
    | zero => exact hmigc
    | succ m =>
      have hval := hmigc.isValidTree
      rw [isMIGCTree_branch] at hmigc
      simp only [support_branch, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨j₀, hxj₀⟩ := hx
      have hcw := codeword_branch_of_mem hval hxj₀
      have hcl : (branch ch).codeLength x = (ch j₀).codeLength x + 1 := by
        simp [codeLength_def, hcw]
      rw [hcl] at hn
      have hm : m ≤ (ch j₀).codeLength x := Nat.succ_le_succ_iff.mp hn
      rw [hcw, List.take_succ_cons, nodeAlong_branch_cons]
      exact ih j₀ (hmigc.2.2.2 j₀) hxj₀ hm

/-- If `n < t.codeLength x` in a valid decision tree `t` with `x ∈ t.support`, then
`t.nodeAlong ((t.codeword x).take n)` is a `branch ch` node where `(t.codeword x)[n]` selects
the child containing `x`, and `t.nodeAlong ((t.codeword x).take (n + 1)) = ch ((t.codeword x)[n])`.
-/
lemma nodeAlong_take_eq_branch [DecidableEq X] {t : DecisionTree D X}
    (hval : t.IsValidTree) {x : X} (hx : x ∈ t.support) :
    ∀ {n : ℕ} (hn : n < t.codeLength x),
      ∃ ch : Fin D → DecisionTree D X,
        t.nodeAlong ((t.codeword x).take n) = .branch ch ∧
        x ∈ (ch ((t.codeword x)[n]'(by simpa [codeLength_def] using hn))).support ∧
        t.nodeAlong ((t.codeword x).take (n + 1)) =
          ch ((t.codeword x)[n]'(by simpa [codeLength_def] using hn)) := by
  induction t with
  | empty => simp at hx
  | leaf y =>
    intro n hn
    simp only [support_leaf, Finset.mem_singleton] at hx
    subst hx
    simp at hn
  | branch ch ih =>
    intro n hn
    have hval' := hval
    rw [isValidTree_branch] at hval'
    simp only [support_branch, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨j₀, hxj₀⟩ := hx
    have hcw := codeword_branch_of_mem hval hxj₀
    cases n with
    | zero =>
      refine ⟨ch, by simp, ?_, ?_⟩
      · simpa [hcw] using hxj₀
      · simp [hcw]
    | succ m =>
      have hcl : (branch ch).codeLength x = (ch j₀).codeLength x + 1 := by
        simp [codeLength_def, hcw]
      rw [hcl] at hn
      have hm : m < (ch j₀).codeLength x := Nat.succ_lt_succ_iff.mp hn
      obtain ⟨ch', hnode, hmem, hnext⟩ := ih j₀ (hval'.2.2 j₀) hxj₀ hm
      refine ⟨ch', ?_, ?_, ?_⟩
      · simpa [hcw, List.take_succ_cons, nodeAlong_branch_cons] using hnode
      · simpa [hcw] using hmem
      · simpa [hcw, List.take_succ_cons, nodeAlong_branch_cons] using hnext

/-! ### Existence of unconstrained MIGC decision trees -/

/-- For $D \ge 2$ and any distribution `p` with positive mass on `V`, there exists a valid
unconstrained MIGC decision tree covering `V`. -/
theorem exists_isMIGCTree_of_subset [Finite X] [DecidableEq X] {D : ℕ} (hD : 2 ≤ D)
    {p : PMF X} {V : Finset X} (hpV : ∀ x ∈ V, p x ≠ 0) :
    ∃ t : DecisionTree D X, t.IsMIGCTree p ∧ t.support = V := by
  have hneD : NeZero D := ⟨by omega⟩
  suffices h : ∀ (n : ℕ) (W : Finset X), W.card = n → (∀ x ∈ W, p x ≠ 0) →
      ∃ t : DecisionTree D X, t.IsMIGCTree p ∧ t.support = W from
    h V.card V rfl hpV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWcard hpW
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Finset.card_eq_zero] at hWcard
      subst hWcard
      exact ⟨.empty, by simp⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hWcard
      exact ⟨.leaf x, by simp⟩
    · have hW2 : 2 ≤ W.card := by omega
      obtain ⟨S, hSopt⟩ := exists_isOptimalUnconstrainedPartition (D := D) p W
      have ⟨hnotW, _⟩ := hSopt.exists_two_pos_parts hD hW2 hpW
      have hcard_lt : ∀ j : Fin D, (S.parts j).card < n := by
        intro j
        rw [← hWcard]
        refine Finset.card_lt_card ⟨S.parts_subset j, fun hsub ↦ ?_⟩
        exact hnotW j (Finset.Subset.antisymm (S.parts_subset j) hsub)
      have hsub_ex : ∀ j : Fin D, ∃ tj : DecisionTree D X,
          tj.IsMIGCTree p ∧ tj.support = S.parts j := fun j ↦
        ih (S.parts j).card (hcard_lt j) (S.parts j) rfl fun x hx ↦ hpW x (S.parts_subset j hx)
      let ch : Fin D → DecisionTree D X := fun j ↦ Classical.choose (hsub_ex j)
      have hch_migc : ∀ j : Fin D, (ch j).IsMIGCTree p := fun j ↦
        (Classical.choose_spec (hsub_ex j)).1
      have hch_supp : ∀ j : Fin D, (ch j).support = S.parts j := fun j ↦
        (Classical.choose_spec (hsub_ex j)).2
      have hsupp_eq : (branch ch).support = W := by
        simp only [support_branch, hch_supp]
        exact S.biUnion_parts
      have hdisj : Pairwise fun j q ↦ Disjoint (ch j).support (ch q).support := by
        intro j q hjq
        rw [hch_supp j, hch_supp q]
        exact S.disjoint hjq
      refine ⟨branch ch, ?_, hsupp_eq⟩
      rw [isMIGCTree_branch]
      refine ⟨by simpa [hsupp_eq] using hW2, hdisj, ?_, hch_migc⟩
      let S' : DPartition D (branch ch).support :=
        { parts := S.parts
          mem_iff := fun x ↦ by rw [hsupp_eq]; exact S.mem_iff x
          disjoint := S.disjoint }
      refine ⟨S', fun j ↦ (hch_supp j).symm, ?_⟩
      rw [isOptimalUnconstrainedPartition_iff]
      intro R
      let R' : DPartition D W :=
        { parts := R.parts
          mem_iff := fun x ↦ by rw [← hsupp_eq]; exact R.mem_iff x
          disjoint := R.disjoint }
      have hle := (isOptimalUnconstrainedPartition_iff p).mp hSopt R'
      simpa [partitionEntropy_def, S', R'] using hle

/-- **Existence of unconstrained MIGC decision trees**: for $D \ge 2$ and any full-support
discrete distribution `p : PMF X`, there exists a valid unconstrained MIGC decision tree
covering `Finset.univ`. -/
theorem exists_isMIGCTree [Fintype X] [DecidableEq X] {D : ℕ} (hD : 2 ≤ D)
    {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    ∃ t : DecisionTree D X, t.IsMIGCTree p ∧ t.IsValidFor (Finset.univ : Finset X) := by
  obtain ⟨t, hmigc, hsupp⟩ :=
    exists_isMIGCTree_of_subset (X := X) hD (V := Finset.univ) fun x _ ↦ hp x
  exact ⟨t, hmigc, ⟨hmigc.isValidTree, hsupp⟩⟩

end DecisionTree

end Papers.arxiv_2405_16753

end
