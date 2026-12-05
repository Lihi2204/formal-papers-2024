module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Equidecomposable magmas",
   arXiv:2407.17698, https://arxiv.org/abs/2407.17698, DOI:
   https://doi.org/10.1007/s00012-020-00685-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2407_17698.EquidecDefs
public import Papers.arxiv_2407_17698.EquidecExamples

import Mathlib.Computability.MyhillNerode

/-!
# Planar Binary Trees and Formal Languages as Equidecomposable Magmas

Formalization under standard Lean axioms of the planar binary tree and formal-language examples
of equidecomposable magmas and semiringoids from Sections 3, 4, and 5 of Carles Cardó,
*Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`
(`equi.tex`).

## Main declarations

- **Trees (`LabelledPlanarTree α`, `PlanarBinaryTree`) and guarded fixed points**:
  `LabelledPlanarTree`, `LabelledPlanarTree.leaf`, `LabelledPlanarTree.leftSubtree`,
  `LabelledPlanarTree.rightSubtree`, `LabelledPlanarTree.fullInfiniteTree`,
  `LabelledPlanarTree.IsFinite`, `LabelledPlanarTree.guardedFixedPoint`, `PlanarBinaryTree`,
  `PlanarBinaryTree.oneVertex`, `PlanarBinaryTree.ofCyclic`, `PlanarBinaryTree.finiteSubmagma`,
  `PlanarBinaryTree.infiniteSubmagma`, `PlanarBinaryTree.substProd`,
  `PlanarBinaryTree.instIsLeftAddSemiringoid`.
- **Languages $\mathbf{Lan}$ (`BinaryLanguage`), submagmas, and leaf-path embedding $\Psi$**:
  `Set.eq_and_eq_of_union_eq_of_disjoint`, `BinaryLanguage`, `BinaryLanguage.empty`,
  `BinaryLanguage.betaStar`, `BinaryLanguage.instIsRightAddSemiringoid`,
  `BinaryLanguage.IsPrefixFree`, `BinaryLanguage.prefixFreeSubmagma`,
  `BinaryLanguage.regularSubmagma`, `BinaryLanguage.contextFreeSubmagma`,
  `BinaryLanguage.nonemptyFiniteSubmagma`, `BinaryLanguage.cardGradation`,
  `BinaryLanguage.exists_nonemptyFinite_ncard_mul_ne`, `PlanarBinaryTree.toBinaryLanguage`,
  `PlanarBinaryTree.cyclicFreeAddEquivClosureOne`,
  `PlanarBinaryTree.cyclicFreeSemiringoidAntiEquivClosureOne`,
  `BinaryLanguage.closure_singleton_one_lt_top`.

## Source correspondence
- `equi.tex` Section 3: Example 3.4 (`PlanarBinaryTree`,
  `PlanarBinaryTree.finiteSubmagma`, `PlanarBinaryTree.infiniteSubmagma`,
  `PlanarBinaryTree.ofCyclic_primerExemple`); Example 3.7
  (`\label{ExampLan}`: `Set.eq_and_eq_of_union_eq_of_disjoint`, `BinaryLanguage`,
  `BinaryLanguage.prefixFreeSubmagma`, `BinaryLanguage.regularSubmagma`,
  `BinaryLanguage.contextFreeSubmagma`, `PlanarBinaryTree.toBinaryLanguage`); Example 3.8
  (`BinaryLanguage.add_mul`, `BinaryLanguage.instIsRightAddSemiringoid`,
  `PlanarBinaryTree.substProd`, `PlanarBinaryTree.instIsLeftAddSemiringoid`,
  `PlanarBinaryTree.toBinaryLanguage_comp_ofCyclic_mul`,
  `PlanarBinaryTree.cyclicFreeSemiringoidAntiEquivClosureOne`,
  `PlanarBinaryTree.substProd_two_rightComb_three`).
- `equi.tex` Section 4: Example 4.1 (`PlanarBinaryTree.not_isFree`);
  Example 4.2 (`BinaryLanguage.not_isFree`, `BinaryLanguage.nonemptyFiniteSubmagma`,
  `BinaryLanguage.cardGradation`, `BinaryLanguage.exists_nonemptyFinite_ncard_mul_ne`).
- `equi.tex` Section 5: Example 5.11(2) & (4)
  (`PlanarBinaryTree.closure_singleton_oneVertex`, `BinaryLanguage.isDecomposable_iff_nil_notMem`).

## Formalization Notes
- **`arXiv:2407.17698v1`, Section 4, Example 4.2 (lines 397–399)**: $\mathbf{Fin}$ requires
  non-empty finite languages (`BinaryLanguage.nonemptyFiniteSubmagma`) so $|L| \in \mathbb{N}_+$;
  while $|L \oplus L'| = |L| + |L'|$ (`BinaryLanguage.ncard_toLanguage_add`), $\ell(LL') =
  \ell(L)\ell(L')$ is a statement discrepancy in general: $|LL'| \le |L| \cdot |L'|$
  (`BinaryLanguage.ncard_toLanguage_mul_le`) with equality if $L$ is prefix-free
  (`BinaryLanguage.ncard_toLanguage_mul_eq_of_isPrefixFree`), whereas $L = \{\varepsilon, \alpha\}$
  has $|LL| = 3 \ne 4 = |L| \cdot |L|$ (`BinaryLanguage.exists_nonemptyFinite_ncard_mul_ne`).
- **`arXiv:2407.17698v1`, Section 3, Example 3.7 (lines 325, 338) & Section 5, Example 5.11(4)
  (lines 649–651)**: `Set.eq_and_eq_of_union_eq_of_disjoint` needs only $X \cap T = Z \cap Y =
  \emptyset$; prefix-freeness requires $y \ne \varepsilon$ (`BinaryLanguage.IsPrefixFree`); and
  decomposability in $\mathbf{Lan} = 2^{\Sigma^*}$ is $\varepsilon \notin L$
  (`BinaryLanguage.isDecomposable_iff_nil_notMem`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17698

open scoped Computability
universe u
/-! ### 1. Disjoint Union Decomposition and Leaf-Labelled Planar Binary Trees -/

/-- Unique union decomposition: if `Disjoint X T` and `Disjoint Z Y`, `X ∪ Y = Z ∪ T` implies
`X = Z ∧ Y = T`. -/
theorem Set.eq_and_eq_of_union_eq_of_disjoint {α : Type*} {X Y Z T : Set α}
    (hXT : Disjoint X T) (hZY : Disjoint Z Y) (h : X ∪ Y = Z ∪ T) : X = Z ∧ Y = T := by
  have hsub : ∀ {A B C D : Set α}, Disjoint A D → A ∪ B = C ∪ D → A ⊆ C := fun hAD hEq a ha ↦
    (hEq ▸ Set.mem_union_left _ ha).resolve_right (Set.disjoint_left.mp hAD ha)
  have h' : Y ∪ X = T ∪ Z := by rw [Set.union_comm Y X, Set.union_comm T Z, h]
  exact ⟨Set.Subset.antisymm (hsub hXT h) (hsub hZY h.symm),
    Set.Subset.antisymm (hsub hZY.symm h') (hsub hXT.symm h'.symm)⟩
/-- A non-empty rooted planar binary tree of finite or infinite depth whose leaves carry labels in
`α`. Vertices are addressed by bit-paths in `List Bool` (`false` = left, `true` = right). -/
@[ext] structure LabelledPlanarTree (α : Type u) where
  /-- Bit-paths of internal (branching) vertices. -/
  internal : Set (List Bool)
  /-- Partial assignment of leaf labels in `α` to bit-paths. -/
  leaves : List Bool → Option α
  /-- The root path `[]` is either an internal vertex or a leaf. -/
  root_mem : [] ∈ internal ∨ (leaves []).isSome
  /-- Internal vertices carry no leaf label. -/
  leaves_eq_none_of_internal : ∀ ⦃p : List Bool⦄, p ∈ internal → leaves p = none
  /-- A child path `p ++ [b]` is a vertex (internal or leaf) iff `p` is an internal vertex. -/
  child_iff_internal (p : List Bool) (b : Bool) :
    (p ++ [b] ∈ internal ∨ (leaves (p ++ [b])).isSome) ↔ p ∈ internal
namespace LabelledPlanarTree
section Basic
variable {α : Type u}
private lemma not_internal_of_leaves_isSome {T : LabelledPlanarTree α} {p : List Bool}
    (h : (T.leaves p).isSome) : p ∉ T.internal :=
  fun hp ↦ by simp [T.leaves_eq_none_of_internal hp] at h
/-- A planar binary tree is uniquely determined by its leaf-labelling function `leaves`. -/
theorem leaves_injective : Function.Injective (@LabelledPlanarTree.leaves α) := by
  intro T₁ T₂ hleaves; ext p a
  · induction p using List.reverseRecOn with
    | nil =>
      have h0 (T : LabelledPlanarTree α) : [] ∈ T.internal ↔ ¬ (T.leaves []).isSome :=
        ⟨fun h hs ↦ not_internal_of_leaves_isSome hs h, fun h ↦ T.root_mem.resolve_right h⟩
      rw [h0, h0, hleaves]
    | append_singleton p b ih =>
      have hs (T : LabelledPlanarTree α) :
          p ++ [b] ∈ T.internal ↔ p ∈ T.internal ∧ ¬ (T.leaves (p ++ [b])).isSome :=
        ⟨fun h ↦ ⟨(T.child_iff_internal p b).mp (Or.inl h), fun hs ↦
          not_internal_of_leaves_isSome hs h⟩,
          fun ⟨hp, hnl⟩ ↦ ((T.child_iff_internal p b).mpr hp).resolve_right hnl⟩
      rw [hs, hs, ih, hleaves]
  · rw [hleaves]
private lemma internal_of_append_mem_internal {T : LabelledPlanarTree α} {p : List Bool} :
    ∀ {q : List Bool}, p ++ q ∈ T.internal → p ∈ T.internal := fun {q} ↦
  List.reverseRecOn q (by simp) fun q b ih h ↦
    ih ((T.child_iff_internal (p ++ q) b).mp (Or.inl (by simpa [List.append_assoc] using h)))
private lemma internal_of_append_cons_leaves_isSome {T : LabelledPlanarTree α} {p : List Bool}
    {b : Bool} : ∀ {q : List Bool}, (T.leaves (p ++ b :: q)).isSome → p ∈ T.internal := fun {q} ↦
  List.reverseRecOn q (fun h ↦ (T.child_iff_internal p b).mp (Or.inr h)) fun q c _ h ↦
    internal_of_append_mem_internal
      ((T.child_iff_internal (p ++ b :: q) c).mp (Or.inr (by simpa using h)))
private lemma eq_nil_of_leaves_isSome_append {T : LabelledPlanarTree α} {p : List Bool}
    (hp : (T.leaves p).isSome) : ∀ {q : List Bool}, (T.leaves (p ++ q)).isSome → q = []
  | [], _ => rfl
  | _ :: _, hpq =>
    (not_internal_of_leaves_isSome hp (internal_of_append_cons_leaves_isSome hpq)).elim
/-- Single-leaf planar binary tree carrying label `a : α` at the root `[]`. -/
def leaf (a : α) : LabelledPlanarTree α := ⟨∅, fun | [] => some a | _ :: _ => none, Or.inr rfl,
  fun _ hp ↦ hp.elim, fun p _ ↦ by cases p <;> simp⟩
@[simp, grind =] theorem internal_leaf (a : α) : (leaf a).internal = ∅ := rfl
@[simp, grind =] theorem leaves_leaf_nil (a : α) : (leaf a).leaves [] = some a := rfl
@[simp, grind =] theorem leaves_leaf_cons (a : α) (b : Bool) (p : List Bool) :
    (leaf a).leaves (b :: p) = none := rfl
/-- `LabelledPlanarTree.leaf` is injective. -/
theorem leaf_injective : Function.Injective (@leaf α) :=
  fun _ _ h ↦ by simpa using congrArg (fun T ↦ T.leaves []) h
@[simp, grind =] theorem leaf_inj {a b : α} : leaf a = leaf b ↔ a = b := leaf_injective.eq_iff
/-- Binary magma addition on `LabelledPlanarTree α`, joining `T₁` and `T₂` at a new root `[]`. -/
instance instAdd : Add (LabelledPlanarTree α) where
  add T₁ T₂ :=
    { internal := {p | match p with
        | [] => True | false :: q => q ∈ T₁.internal | true :: q => q ∈ T₂.internal}
      leaves := fun | [] => none | false :: q => T₁.leaves q | true :: q => T₂.leaves q
      root_mem := Or.inl trivial
      leaves_eq_none_of_internal
        | [], _ => rfl
        | false :: _, hp => T₁.leaves_eq_none_of_internal hp
        | true :: _, hp => T₂.leaves_eq_none_of_internal hp
      child_iff_internal
        | [], false => by simpa using T₁.root_mem
        | [], true => by simpa using T₂.root_mem
        | false :: q, b => T₁.child_iff_internal q b
        | true :: q, b => T₂.child_iff_internal q b }
@[simp] theorem nil_mem_internal_add (T₁ T₂ : LabelledPlanarTree α) :
    [] ∈ (T₁ + T₂).internal := trivial
@[simp, grind =] theorem cons_false_mem_internal_add (T₁ T₂ : LabelledPlanarTree α)
    (p : List Bool) : false :: p ∈ (T₁ + T₂).internal ↔ p ∈ T₁.internal := Iff.rfl
@[simp, grind =] theorem cons_true_mem_internal_add (T₁ T₂ : LabelledPlanarTree α)
    (p : List Bool) : true :: p ∈ (T₁ + T₂).internal ↔ p ∈ T₂.internal := Iff.rfl
@[simp, grind =] theorem leaves_add_nil (T₁ T₂ : LabelledPlanarTree α) :
    (T₁ + T₂).leaves [] = none := rfl
@[simp, grind =] theorem leaves_add_cons_false (T₁ T₂ : LabelledPlanarTree α) (p : List Bool) :
    (T₁ + T₂).leaves (false :: p) = T₁.leaves p := rfl
@[simp, grind =] theorem leaves_add_cons_true (T₁ T₂ : LabelledPlanarTree α) (p : List Bool) :
    (T₁ + T₂).leaves (true :: p) = T₂.leaves p := rfl
private lemma internal_add_eq (T₁ T₂ : LabelledPlanarTree α) :
    (T₁ + T₂).internal = insert [] (((false :: ·) '' T₁.internal) ∪ ((true :: ·) '' T₂.internal)) :=
  by ext (_ | ⟨_ | _, _⟩) <;> simp
/-- Left subtree of a planar binary tree `T` whose root `[]` is internal. -/
def leftSubtree (T : LabelledPlanarTree α) (h : [] ∈ T.internal) : LabelledPlanarTree α :=
  ⟨{p | false :: p ∈ T.internal}, fun p ↦ T.leaves (false :: p),
    (T.child_iff_internal [] false).mpr h, fun _ hp ↦ T.leaves_eq_none_of_internal hp,
    fun p b ↦ T.child_iff_internal (false :: p) b⟩
/-- Right subtree of a planar binary tree `T` whose root `[]` is internal. -/
def rightSubtree (T : LabelledPlanarTree α) (h : [] ∈ T.internal) : LabelledPlanarTree α :=
  ⟨{p | true :: p ∈ T.internal}, fun p ↦ T.leaves (true :: p),
    (T.child_iff_internal [] true).mpr h, fun _ hp ↦ T.leaves_eq_none_of_internal hp,
    fun p b ↦ T.child_iff_internal (true :: p) b⟩
@[simp, grind =] theorem leaves_leftSubtree {T : LabelledPlanarTree α} (h : [] ∈ T.internal)
    (p : List Bool) : (T.leftSubtree h).leaves p = T.leaves (false :: p) := rfl
@[simp, grind =] theorem leaves_rightSubtree {T : LabelledPlanarTree α} (h : [] ∈ T.internal)
    (p : List Bool) : (T.rightSubtree h).leaves p = T.leaves (true :: p) := rfl
@[simp] theorem leftSubtree_add_rightSubtree (T : LabelledPlanarTree α) (h : [] ∈ T.internal) :
    T.leftSubtree h + T.rightSubtree h = T :=
  leaves_injective <| funext fun
    | [] => (T.leaves_eq_none_of_internal h).symm | false :: _ => rfl | true :: _ => rfl
variable (α) in
/-- `LabelledPlanarTree α` is an equidecomposable additive magma. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma (LabelledPlanarTree α) where
  eq_of_add_eq_add h :=
    ⟨leaves_injective (funext fun p ↦ by simpa using congrArg (fun T ↦ T.leaves (false :: p)) h),
      leaves_injective (funext fun p ↦ by simpa using congrArg (fun T ↦ T.leaves (true :: p)) h)⟩
/-- Every single-leaf tree `leaf a` is indecomposable in `LabelledPlanarTree α`. -/
theorem isIndecomposable_leaf (a : α) : AddMagma.IsIndecomposable (leaf a) :=
  AddMagma.isIndecomposable_iff.mpr fun T₁ T₂ h ↦
    by have hroot : [] ∈ (leaf a).internal := h ▸ nil_mem_internal_add T₁ T₂; simp at hroot
/-- A tree `T : LabelledPlanarTree α` is decomposable iff its root `[]` is an internal vertex. -/
@[simp, grind =] theorem isDecomposable_iff_root_internal (T : LabelledPlanarTree α) :
    AddMagma.IsDecomposable T ↔ [] ∈ T.internal :=
  ⟨by rintro ⟨T₁, T₂, rfl⟩; exact nil_mem_internal_add T₁ T₂,
    fun h ↦ ⟨T.leftSubtree h, T.rightSubtree h, (T.leftSubtree_add_rightSubtree h).symm⟩⟩
/-- A tree `T : LabelledPlanarTree α` is indecomposable iff `T = leaf a` for some `a : α`. -/
theorem isIndecomposable_iff_exists_leaf (T : LabelledPlanarTree α) :
    AddMagma.IsIndecomposable T ↔ ∃ a : α, T = leaf a := by
  rw [AddMagma.isIndecomposable_def, isDecomposable_iff_root_internal]
  refine ⟨fun hnot ↦ ?_, by rintro ⟨a, rfl⟩; simp⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (T.root_mem.resolve_left hnot)
  refine ⟨a, leaves_injective (funext fun p ↦ ?_)⟩; rcases p with _ | ⟨b, q⟩
  · exact ha
  · exact Classical.byContradiction fun hne ↦ hnot (internal_of_append_cons_leaves_isSome
      (p := []) (Option.isSome_iff_ne_none.mpr hne))
/-- The full infinite binary tree $t$ with no leaves (`internal = Set.univ`, `leaves = none`). -/
def fullInfiniteTree : LabelledPlanarTree α :=
  ⟨Set.univ, fun _ ↦ none, Or.inl trivial, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
@[simp, grind =] theorem internal_fullInfiniteTree :
    (fullInfiniteTree : LabelledPlanarTree α).internal = Set.univ := rfl
@[simp, grind =] theorem leaves_fullInfiniteTree (p : List Bool) :
    (fullInfiniteTree : LabelledPlanarTree α).leaves p = none := rfl
/-- The full infinite binary tree satisfies $t + t = t$. -/
@[simp, grind =] theorem fullInfiniteTree_add_fullInfiniteTree :
    (fullInfiniteTree : LabelledPlanarTree α) + fullInfiniteTree = fullInfiniteTree :=
  leaves_injective <| funext fun | [] | false :: _ | true :: _ => rfl
/-- A planar binary tree `T` has finite depth iff its set of internal vertices is finite. -/
def IsFinite (T : LabelledPlanarTree α) : Prop := T.internal.Finite
lemma isFinite_def (T : LabelledPlanarTree α) : T.IsFinite ↔ T.internal.Finite := Iff.rfl
@[simp] theorem isFinite_leaf (a : α) : (leaf a).IsFinite := Set.finite_empty
/-- A sum `T₁ + T₂` is finite iff both `T₁` and `T₂` are finite. -/
@[simp, grind =] theorem isFinite_add_iff {T₁ T₂ : LabelledPlanarTree α} :
    (T₁ + T₂).IsFinite ↔ T₁.IsFinite ∧ T₂.IsFinite := by
  rw [isFinite_def, isFinite_def, isFinite_def, internal_add_eq]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ((h₁.image _).union (h₂.image _)).insert []⟩
  have hu := h.subset (Set.subset_insert _ _)
  exact ⟨(hu.subset Set.subset_union_left).of_finite_image (List.cons_injective (a := false)).injOn,
    (hu.subset Set.subset_union_right).of_finite_image (List.cons_injective (a := true)).injOn⟩
private lemma ncard_internal_add {T₁ T₂ : LabelledPlanarTree α}
    (h₁ : T₁.IsFinite) (h₂ : T₂.IsFinite) :
    (T₁ + T₂).internal.ncard = T₁.internal.ncard + T₂.internal.ncard + 1 := by
  have hd : Disjoint ((false :: ·) '' T₁.internal) ((true :: ·) '' T₂.internal) :=
    Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, hEq⟩; cases hEq)
  rw [internal_add_eq, Set.ncard_insert_of_notMem (by simp) ((h₁.image _).union (h₂.image _)),
    Set.ncard_union_eq hd (h₁.image _) (h₂.image _),
    Set.ncard_image_of_injective _ (List.cons_injective (a := false)),
    Set.ncard_image_of_injective _ (List.cons_injective (a := true))]
/-- The full infinite binary tree is not finite. -/
@[simp] theorem not_isFinite_fullInfiniteTree :
    ¬ (fullInfiniteTree : LabelledPlanarTree α).IsFinite :=
  Set.infinite_univ_iff.mpr <| Infinite.of_injective (fun n : ℕ ↦ List.replicate n false)
    fun _ _ h ↦ by simpa using congrArg List.length h
end Basic

/-! ### 2. Guarded Polynomial Fixed Points in `LabelledPlanarTree` -/

section GuardedFixedPoint
variable {A : Type u}
private def AgreeUpTo {α : Type u} (k : ℕ) (T₁ T₂ : LabelledPlanarTree α) : Prop :=
  ∀ p : List Bool, p.length < k →
    (p ∈ T₁.internal ↔ p ∈ T₂.internal) ∧ T₁.leaves p = T₂.leaves p
private lemma agreeUpTo_succ_add {α : Type u} {k : ℕ} {S₁ S₂ T₁ T₂ : LabelledPlanarTree α}
    (hS : AgreeUpTo k S₁ S₂) (hT : AgreeUpTo k T₁ T₂) : AgreeUpTo (k + 1) (S₁ + T₁) (S₂ + T₂)
  | [], _ => ⟨Iff.rfl, rfl⟩
  | false :: q, hp => hS q (Nat.lt_of_succ_lt_succ hp)
  | true :: q, hp => hT q (Nat.lt_of_succ_lt_succ hp)
private lemma agreeUpTo_eval {B : Type*} {α : Type u} {k : ℕ}
    {v₁ v₂ : B → LabelledPlanarTree α} (hv : ∀ a : B, AgreeUpTo k (v₁ a) (v₂ a))
    (P : FreeAddMagma B) : AgreeUpTo k (FreeAddMagma.eval P v₁) (FreeAddMagma.eval P v₂) := by
  induction P with
  | ih1 a => exact hv a
  | ih2 _ _ ihQ ihR => exact fun p hp ↦ agreeUpTo_succ_add ihQ ihR p (hp.trans_le (Nat.le_succ k))
/-- Finite-step tree approximations to the fixed point of `φ : A → FreeAddMagma A`. -/
noncomputable def guardedApprox (φ : A → FreeAddMagma A) :
    ℕ → A → LabelledPlanarTree {x : A | φ x = _root_.FreeAddMagma.of x}
  | 0, a => by
    classical exact if ha : a ∈ {x | φ x = _root_.FreeAddMagma.of x} then leaf ⟨a, ha⟩
      else fullInfiniteTree
  | n + 1, a => by
    classical exact if ha : a ∈ {x | φ x = _root_.FreeAddMagma.of x} then leaf ⟨a, ha⟩
      else FreeAddMagma.eval (φ a) (guardedApprox φ n)
private abbrev FixedGen (φ : A → FreeAddMagma A) : Set A := {x | φ x = _root_.FreeAddMagma.of x}
private lemma guardedApprox_of_mem (φ : A → FreeAddMagma A) (n : ℕ) {a : A} (ha : a ∈ FixedGen φ) :
    guardedApprox φ n a = leaf ⟨a, ha⟩ := by cases n <;> simp [guardedApprox, ha]
private lemma guardedApprox_succ_of_notMem (φ : A → FreeAddMagma A) (n : ℕ) {a : A}
    (ha : a ∉ FixedGen φ) :
    guardedApprox φ (n + 1) a = FreeAddMagma.eval (φ a) (guardedApprox φ n) := by
  simp [guardedApprox, ha]
private lemma agreeUpTo_guardedApprox {φ : A → FreeAddMagma A}
    (hguard : ∀ a : A, a ∉ FixedGen φ → ∃ u v : FreeAddMagma A, φ a = u + v) :
    ∀ {k m : ℕ}, k ≤ m → ∀ a : A, AgreeUpTo k (guardedApprox φ k a) (guardedApprox φ m a)
  | 0, _, _, _ => fun _ hp ↦ (Nat.not_lt_zero _ hp).elim
  | k + 1, m, hkm, a => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
      ⟨m - 1, (Nat.succ_pred_eq_of_pos ((Nat.succ_pos _).trans_le hkm)).symm⟩
    by_cases ha : a ∈ FixedGen φ
    · rw [guardedApprox_of_mem φ (k + 1) ha, guardedApprox_of_mem φ (m' + 1) ha]
      exact fun _ _ ↦ ⟨Iff.rfl, rfl⟩
    · obtain ⟨u, v, huv⟩ := hguard a ha
      have ih := agreeUpTo_guardedApprox hguard (Nat.le_of_succ_le_succ hkm)
      rw [guardedApprox_succ_of_notMem φ k ha, guardedApprox_succ_of_notMem φ m' ha, huv]
      exact agreeUpTo_succ_add (agreeUpTo_eval ih u) (agreeUpTo_eval ih v)
/-- Tree-valued fixed point of a guarded formal magma system `φ : A → FreeAddMagma A`. -/
noncomputable def guardedFixedPoint (φ : A → FreeAddMagma A)
    (hguard : ∀ a : A, a ∉ {x : A | φ x = _root_.FreeAddMagma.of x} →
      ∃ u v : FreeAddMagma A, φ a = u + v)
    (a : A) : LabelledPlanarTree {x : A | φ x = _root_.FreeAddMagma.of x} where
  internal := {p | p ∈ (guardedApprox φ (p.length + 1) a).internal}
  leaves p := (guardedApprox φ (p.length + 1) a).leaves p
  root_mem := (guardedApprox φ 1 a).root_mem
  leaves_eq_none_of_internal _ hp := (guardedApprox φ _ a).leaves_eq_none_of_internal hp
  child_iff_internal p b := by
    let m := (p ++ [b]).length + 1
    have hag := agreeUpTo_guardedApprox hguard (show p.length + 1 ≤ m by simp [m]) a p
      (Nat.lt_succ_self _)
    change (p ++ [b] ∈ (guardedApprox φ m a).internal ∨
        ((guardedApprox φ m a).leaves (p ++ [b])).isSome) ↔
      p ∈ (guardedApprox φ (p.length + 1) a).internal
    rw [hag.1]; exact (guardedApprox φ m a).child_iff_internal p b

section GuardedProps
variable {φ : A → FreeAddMagma A}
private lemma agreeUpTo_guardedFixedPoint
    (hguard : ∀ a : A, a ∉ FixedGen φ → ∃ u v : FreeAddMagma A, φ a = u + v)
    (k : ℕ) (a : A) : AgreeUpTo k (guardedApprox φ k a) (guardedFixedPoint φ hguard a) :=
  fun p hp ↦ let h := agreeUpTo_guardedApprox hguard (Nat.succ_le_of_lt hp) a p (Nat.lt_succ_self _)
    ⟨h.1.symm, h.2.symm⟩
/-- Fixed-point identity for `guardedFixedPoint`. -/
theorem guardedFixedPoint_eq_eval
    (hguard : ∀ a : A, a ∉ {x : A | φ x = _root_.FreeAddMagma.of x} →
      ∃ u v : FreeAddMagma A, φ a = u + v)
    (a : A) :
    guardedFixedPoint φ hguard a = FreeAddMagma.eval (φ a) (guardedFixedPoint φ hguard) := by
  by_cases ha : a ∈ FixedGen φ
  · have hφ : φ a = _root_.FreeAddMagma.of a := ha; rw [hφ, FreeAddMagma.eval_of]
  · obtain ⟨u, v, huv⟩ := hguard a ha; apply leaves_injective; funext p
    have h₁ := agreeUpTo_guardedFixedPoint hguard (p.length + 1) a p (Nat.lt_succ_self _)
    have hag := agreeUpTo_guardedFixedPoint hguard p.length
    have h₂ := agreeUpTo_succ_add (agreeUpTo_eval hag u) (agreeUpTo_eval hag v) p
      (Nat.lt_succ_self _)
    rw [guardedApprox_succ_of_notMem φ p.length ha, huv] at h₁
    rw [huv]; exact h₁.2.symm.trans h₂.2
private lemma isFinite_and_ncard_le_eval_of_mem_varSet {B : Type*} {α : Type u}
    {P : FreeAddMagma B} {v : B → LabelledPlanarTree α} {b : B}
    (hfin : (FreeAddMagma.eval P v).IsFinite) (hb : b ∈ FreeAddMagma.varSet P) :
    (v b).IsFinite ∧ (v b).internal.ncard ≤ (FreeAddMagma.eval P v).internal.ncard := by
  induction P with
  | ih1 a =>
    rw [FreeAddMagma.varSet_of, Set.mem_singleton_iff] at hb; subst hb; exact ⟨hfin, le_rfl⟩
  | ih2 _ _ ihQ ihR =>
    rw [FreeAddMagma.eval_add] at hfin ⊢
    obtain ⟨hQ, hR⟩ := isFinite_add_iff.mp hfin; have hcard := ncard_internal_add hQ hR
    exact hb.elim (fun hQb ↦ ⟨(ihQ hQ hQb).1, by have := (ihQ hQ hQb).2; omega⟩)
      fun hRb ↦ ⟨(ihR hR hRb).1, by have := (ihR hR hRb).2; omega⟩
variable {hguard : ∀ a : A, a ∉ {x : A | φ x = _root_.FreeAddMagma.of x} →
  ∃ u v : FreeAddMagma A, φ a = u + v}
/-- On fixed generators `a ∈ {x : A | φ x = FreeAddMagma.of x}`, `guardedFixedPoint` is `leaf`. -/
@[simp, grind =] theorem guardedFixedPoint_of_mem {a : A}
    (ha : a ∈ {x : A | φ x = _root_.FreeAddMagma.of x}) :
    guardedFixedPoint φ hguard a = leaf ⟨a, ha⟩ :=
  leaves_injective <| funext fun p ↦
    congrArg (fun T ↦ T.leaves p) (guardedApprox_of_mem φ (p.length + 1) ha)
/-- Self-referential non-fixed generators yield infinite fixed-point trees. -/
theorem not_isFinite_guardedFixedPoint_of_mem_varSet {b : A}
    (hb : b ∉ {x : A | φ x = _root_.FreeAddMagma.of x}) (hvar : b ∈ FreeAddMagma.varSet (φ b)) :
    ¬ (guardedFixedPoint φ hguard b).IsFinite := by
  intro hfin; let F := guardedFixedPoint φ hguard; obtain ⟨u, v, huv⟩ := hguard b hb
  have hEq : F b = FreeAddMagma.eval u F + FreeAddMagma.eval v F := by
    simpa [F, huv] using guardedFixedPoint_eq_eval hguard b
  have hfinF : (F b).IsFinite := hfin; rw [hEq] at hfinF
  obtain ⟨hu, hv⟩ := isFinite_add_iff.mp hfinF
  have hcard :
      (F b).internal.ncard =
        (FreeAddMagma.eval u F).internal.ncard + (FreeAddMagma.eval v F).internal.ncard + 1 :=
    by rw [hEq, ncard_internal_add hu hv]
  rw [huv, FreeAddMagma.varSet_add] at hvar; rcases hvar with hbu | hbv
  · have ⟨_, hle⟩ := isFinite_and_ncard_le_eval_of_mem_varSet hu hbu; omega
  · have ⟨_, hle⟩ := isFinite_and_ncard_le_eval_of_mem_varSet hv hbv; omega
end GuardedProps
end GuardedFixedPoint
end LabelledPlanarTree

/-! ### 3. Unlabelled Planar Binary Trees $\mathbf{Tree}$ (`PlanarBinaryTree`) -/

/-- The additive magma $\mathbf{Tree}$ of unlabelled planar binary trees. -/
abbrev PlanarBinaryTree : Type := LabelledPlanarTree Unit

namespace PlanarBinaryTree
/-- The one-vertex planar binary tree $\circ$. -/
def oneVertex : PlanarBinaryTree := LabelledPlanarTree.leaf ()
lemma oneVertex_def : oneVertex = LabelledPlanarTree.leaf () := rfl
/-- `oneVertex` is indecomposable in `PlanarBinaryTree`. -/
theorem isIndecomposable_oneVertex : AddMagma.IsIndecomposable oneVertex :=
  LabelledPlanarTree.isIndecomposable_leaf ()
/-- The indecomposable elements of `PlanarBinaryTree` consist solely of `{oneVertex}`. -/
@[simp, grind =] theorem indecSet_eq_singleton_oneVertex :
    AddMagma.indecSet PlanarBinaryTree = {oneVertex} := by
  ext T; simp [AddMagma.mem_indecSet, LabelledPlanarTree.isIndecomposable_iff_exists_leaf,
    Unique.exists_iff, oneVertex_def]
/-- Canonical additive homomorphism $\Phi : \mathbb{M} \to \mathbf{Tree}$ sending $1$ to $\circ$. -/
def ofCyclic : CyclicFreeAddMagma →ₙ+ PlanarBinaryTree :=
  _root_.FreeAddMagma.lift (fun _ ↦ oneVertex)
lemma ofCyclic_def : ofCyclic = _root_.FreeAddMagma.lift (fun _ ↦ oneVertex) := rfl
@[simp, grind =] theorem ofCyclic_gen : ofCyclic CyclicFreeAddMagma.gen = oneVertex := rfl
@[simp, grind =] theorem ofCyclic_add (x y : CyclicFreeAddMagma) :
    ofCyclic (x + y) = ofCyclic x + ofCyclic y := rfl
/-- $\Phi : \mathbb{M} \to \mathbf{Tree}$ is injective (a magma monomorphism). -/
theorem ofCyclic_injective : Function.Injective ofCyclic := by
  intro x y h; induction x using _root_.FreeAddMagma.recOnAdd generalizing y with
  | ih1 u =>
    cases u; induction y using _root_.FreeAddMagma.recOnAdd with
    | ih1 v => cases v; rfl
    | ih2 y₁ y₂ _ _ => exact (isIndecomposable_oneVertex ⟨ofCyclic y₁, ofCyclic y₂, h⟩).elim
  | ih2 x₁ x₂ ih₁ ih₂ =>
    induction y using _root_.FreeAddMagma.recOnAdd with
    | ih1 v => cases v; exact (isIndecomposable_oneVertex ⟨ofCyclic x₁, ofCyclic x₂, h.symm⟩).elim
    | ih2 _ _ _ _ => obtain ⟨h₁, h₂⟩ := add_inj_iff.mp h; exact congrArg₂ (· + ·) (ih₁ h₁) (ih₂ h₂)
/-- A planar binary tree belongs to $\Phi(\mathbb{M})$ iff it is finite. -/
theorem mem_range_ofCyclic_iff_isFinite {T : PlanarBinaryTree} :
    T ∈ Set.range ofCyclic ↔ T.IsFinite := by
  refine ⟨by rintro ⟨x, rfl⟩; induction x using _root_.FreeAddMagma.recOnAdd with
    | ih1 _ => exact LabelledPlanarTree.isFinite_leaf ()
    | ih2 _ _ ih₁ ih₂ => exact LabelledPlanarTree.isFinite_add_iff.mpr ⟨ih₁, ih₂⟩, fun hT ↦ ?_⟩
  suffices ∀ (n : ℕ) (S : PlanarBinaryTree), S.IsFinite → S.internal.ncard = n →
      S ∈ Set.range ofCyclic from this T.internal.ncard T hT rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro S hS hn; by_cases hroot : [] ∈ S.internal
    · have hdecomp := S.leftSubtree_add_rightSubtree hroot
      obtain ⟨hL, hR⟩ := LabelledPlanarTree.isFinite_add_iff.mp (hdecomp.symm ▸ hS)
      have hcard : n = (S.leftSubtree hroot).internal.ncard +
          (S.rightSubtree hroot).internal.ncard + 1 := by
        rw [← hn, ← LabelledPlanarTree.ncard_internal_add hL hR]
        exact congrArg (fun X ↦ X.internal.ncard) hdecomp.symm
      obtain ⟨x₁, hx₁⟩ := ih _ (by omega) (S.leftSubtree hroot) hL rfl
      obtain ⟨x₂, hx₂⟩ := ih _ (by omega) (S.rightSubtree hroot) hR rfl
      exact ⟨x₁ + x₂, by rw [ofCyclic_add, hx₁, hx₂, hdecomp]⟩
    · have hind : S ∈ AddMagma.indecSet PlanarBinaryTree := by
        rwa [AddMagma.mem_indecSet, AddMagma.isIndecomposable_def,
          LabelledPlanarTree.isDecomposable_iff_root_internal]
      rw [indecSet_eq_singleton_oneVertex, Set.mem_singleton_iff] at hind
      exact ⟨CyclicFreeAddMagma.gen, hind.symm⟩
/-- The submagma $\mathbf{Tree}_{<\infty} = \Phi(\mathbb{M})$ of finite planar binary trees. -/
def finiteSubmagma : AddSubsemigroup PlanarBinaryTree :=
  ⟨Set.range ofCyclic, by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, rfl⟩⟩
@[simp, norm_cast] theorem coe_finiteSubmagma :
    (finiteSubmagma : Set PlanarBinaryTree) = Set.range ofCyclic := rfl
@[simp, grind =] theorem mem_finiteSubmagma_iff {T : PlanarBinaryTree} :
    T ∈ finiteSubmagma ↔ T.IsFinite := mem_range_ofCyclic_iff_isFinite
/-- The carrier of `finiteSubmagma` is precisely `{T | T.IsFinite}`. -/
theorem coe_finiteSubmagma_eq_setOf_isFinite :
    (finiteSubmagma : Set PlanarBinaryTree) = {T | T.IsFinite} :=
  Set.ext fun _ ↦ mem_finiteSubmagma_iff
/-- The submagma $\mathbf{Tree}_\infty = \mathbf{Tree} \setminus \Phi(\mathbb{M})$. -/
def infiniteSubmagma : AddSubsemigroup PlanarBinaryTree :=
  ⟨(Set.range ofCyclic)ᶜ, fun hx _ hxy ↦ hx (mem_range_ofCyclic_iff_isFinite.mpr
    (LabelledPlanarTree.isFinite_add_iff.mp (mem_range_ofCyclic_iff_isFinite.mp hxy)).1)⟩
@[simp, norm_cast] theorem coe_infiniteSubmagma :
    (infiniteSubmagma : Set PlanarBinaryTree) = (Set.range ofCyclic)ᶜ := rfl
@[simp, grind =] theorem mem_infiniteSubmagma_iff {T : PlanarBinaryTree} :
    T ∈ infiniteSubmagma ↔ ¬ T.IsFinite := not_congr mem_range_ofCyclic_iff_isFinite
/-- The carrier of `infiniteSubmagma` is precisely `{T | ¬ T.IsFinite}`. -/
theorem coe_infiniteSubmagma_eq_setOf_not_isFinite :
    (infiniteSubmagma : Set PlanarBinaryTree) = {T | ¬ T.IsFinite} :=
  Set.ext fun _ ↦ mem_infiniteSubmagma_iff
/-- The submagma generated by `{oneVertex}` equals `finiteSubmagma`. -/
@[simp] theorem closure_singleton_oneVertex :
    AddSubsemigroup.closure ({oneVertex} : Set PlanarBinaryTree) = finiteSubmagma := by
  refine le_antisymm (AddSubsemigroup.closure_le.mpr
    (Set.singleton_subset_iff.mpr ⟨CyclicFreeAddMagma.gen, rfl⟩)) ?_
  rintro _ ⟨x, rfl⟩; induction x using _root_.FreeAddMagma.recOnAdd with
  | ih1 _ => exact AddSubsemigroup.subset_closure (Set.mem_singleton _)
  | ih2 _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
/-- Additive isomorphism $\mathbb{M} \simeq_+ \mathbf{Tree}_{<\infty}$ induced by `ofCyclic`. -/
noncomputable def cyclicFreeAddEquivFiniteSubmagma : CyclicFreeAddMagma ≃+ finiteSubmagma :=
  { Equiv.ofBijective (fun x ↦ ⟨ofCyclic x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h ↦ ofCyclic_injective (congrArg Subtype.val h),
        by rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩⟩ with map_add' := fun _ _ ↦ rfl }
@[simp, grind =] theorem coe_cyclicFreeAddEquivFiniteSubmagma (x : CyclicFreeAddMagma) :
    (cyclicFreeAddEquivFiniteSubmagma x : PlanarBinaryTree) = ofCyclic x := rfl
/-- `PlanarBinaryTree` admits no positive-integer gradation $\mathbf{Tree} \to \mathbb{N}_+$. -/
theorem isEmpty_addHom_pnat : IsEmpty (PlanarBinaryTree →ₙ+ ℕ+) :=
  ⟨fun ℓ ↦ (PNat.lt_add_right (ℓ LabelledPlanarTree.fullInfiniteTree) _).ne'
    (by rw [← map_add, LabelledPlanarTree.fullInfiniteTree_add_fullInfiniteTree])⟩
/-- `PlanarBinaryTree` is not a free additive magma. -/
theorem not_isFree : ¬ AddMagma.IsFree PlanarBinaryTree :=
  fun ⟨_, ⟨e⟩⟩ ↦ isEmpty_addHom_pnat.false (FreeAddMagma.pnatLength.comp e.toAddHom)
end PlanarBinaryTree

/-! ### 4. Magma and Right Semiringoid of Formal Languages $\mathbf{Lan}$ (`BinaryLanguage`) -/

/-- The magma and right semiringoid $\mathbf{Lan} = 2^{\Sigma^*}$ of formal languages over `Bool`,
with addition $L_1 \oplus L_2 = \alpha L_1 \cup \beta L_2$ and concatenation product. -/
@[ext]
structure BinaryLanguage where
  /-- Underlying formal language over `Bool`. -/
  toLanguage : Language Bool

namespace BinaryLanguage
/-- Prefixed-union magma addition on `BinaryLanguage`. -/
instance instAdd : Add BinaryLanguage :=
  ⟨fun L₁ L₂ ↦ ⟨({[false]} : Language Bool) * L₁.toLanguage +
    ({[true]} : Language Bool) * L₂.toLanguage⟩⟩
lemma add_def (L₁ L₂ : BinaryLanguage) :
    L₁ + L₂ = ⟨({[false]} : Language Bool) * L₁.toLanguage +
      ({[true]} : Language Bool) * L₂.toLanguage⟩ := rfl
theorem toLanguage_add (L₁ L₂ : BinaryLanguage) :
    (L₁ + L₂).toLanguage = ({[false]} : Language Bool) * L₁.toLanguage +
      ({[true]} : Language Bool) * L₂.toLanguage := rfl
/-- Multiplicative identity $\varepsilon = \{[]\}$ on `BinaryLanguage`. -/
instance instOne : One BinaryLanguage := ⟨⟨1⟩⟩
lemma one_def : (1 : BinaryLanguage) = ⟨1⟩ := rfl
@[simp, grind =] theorem toLanguage_one : (1 : BinaryLanguage).toLanguage = 1 := rfl
/-- Concatenation multiplication on `BinaryLanguage`. -/
instance instMul : Mul BinaryLanguage := ⟨fun L₁ L₂ ↦ ⟨L₁.toLanguage * L₂.toLanguage⟩⟩
lemma mul_def (L₁ L₂ : BinaryLanguage) : L₁ * L₂ = ⟨L₁.toLanguage * L₂.toLanguage⟩ := rfl
@[simp, grind =] theorem toLanguage_mul (L₁ L₂ : BinaryLanguage) :
    (L₁ * L₂).toLanguage = L₁.toLanguage * L₂.toLanguage := rfl
/-- Monoid structure on `BinaryLanguage` inherited from `Language Bool`. -/
instance instMonoid : Monoid BinaryLanguage :=
  { mul_assoc := fun _ _ _ ↦ BinaryLanguage.ext (mul_assoc _ _ _),
    one_mul := fun _ ↦ BinaryLanguage.ext (one_mul _),
    mul_one := fun _ ↦ BinaryLanguage.ext (mul_one _) }
/-- Inhabited instance on `BinaryLanguage` via the empty language. -/
instance instInhabited : Inhabited BinaryLanguage := ⟨⟨0⟩⟩
private def wordSet (L : BinaryLanguage) : Set (List Bool) := {w | w ∈ L.toLanguage}
private lemma wordSet_add (L₁ L₂ : BinaryLanguage) :
    (L₁ + L₂).wordSet = ((false :: ·) '' L₁.wordSet) ∪ ((true :: ·) '' L₂.wordSet) := by
  ext w; change w ∈ (L₁ + L₂).toLanguage ↔ _
  rw [toLanguage_add, Language.mem_add, Language.mem_mul, Language.mem_mul]; refine ⟨?_, ?_⟩
  · rintro (⟨a, ha, u, hu, rfl⟩ | ⟨a, ha, u, hu, rfl⟩)
    · change a = [false] at ha; subst ha; exact Or.inl ⟨u, hu, rfl⟩
    · change a = [true] at ha; subst ha; exact Or.inr ⟨u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    exacts [Or.inl ⟨_, rfl, u, hu, rfl⟩, Or.inr ⟨_, rfl, u, hu, rfl⟩]
@[simp] theorem nil_notMem_toLanguage_add (L₁ L₂ : BinaryLanguage) :
    [] ∉ (L₁ + L₂).toLanguage := by change [] ∉ (L₁ + L₂).wordSet; simp [wordSet_add]
@[simp, grind =] theorem cons_false_mem_toLanguage_add (L₁ L₂ : BinaryLanguage) (w : List Bool) :
    false :: w ∈ (L₁ + L₂).toLanguage ↔ w ∈ L₁.toLanguage := by
  change false :: w ∈ (L₁ + L₂).wordSet ↔ w ∈ L₁.wordSet; simp [wordSet_add]
@[simp, grind =] theorem cons_true_mem_toLanguage_add (L₁ L₂ : BinaryLanguage) (w : List Bool) :
    true :: w ∈ (L₁ + L₂).toLanguage ↔ w ∈ L₂.toLanguage := by
  change true :: w ∈ (L₁ + L₂).wordSet ↔ w ∈ L₂.wordSet; simp [wordSet_add]
/-- `BinaryLanguage` is an equidecomposable additive magma. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma BinaryLanguage where
  eq_of_add_eq_add h := by
    have hd : ∀ S₁ S₂ : Set (List Bool), Disjoint ((false :: ·) '' S₁) ((true :: ·) '' S₂) :=
      fun _ _ ↦ Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, hEq⟩; cases hEq)
    have hset : wordSet (_ + _) = wordSet (_ + _) := congrArg wordSet h
    rw [wordSet_add, wordSet_add] at hset
    obtain ⟨hL, hR⟩ := Set.eq_and_eq_of_union_eq_of_disjoint (hd _ _) (hd _ _) hset
    exact ⟨BinaryLanguage.ext (Language.ext (Set.ext_iff.mp
        ((Set.image_eq_image (List.cons_injective (a := false))).mp hL))),
      BinaryLanguage.ext (Language.ext (Set.ext_iff.mp
        ((Set.image_eq_image (List.cons_injective (a := true))).mp hR)))⟩
/-- `BinaryLanguage` is uncountable. -/
theorem not_countable_binaryLanguage : ¬ Countable BinaryLanguage := fun h ↦ by
  obtain ⟨f, hf⟩ := exists_injective_nat BinaryLanguage
  have hinj : Function.Injective (fun n : ℕ ↦ List.replicate n false) :=
    fun _ _ hEq ↦ by simpa using congrArg List.length hEq
  exact Function.cantor_injective (fun S : Set ℕ ↦ f ⟨(List.replicate · false) '' S⟩)
    fun _ _ hEq ↦ Set.image_injective.mpr hinj (congrArg BinaryLanguage.toLanguage (hf hEq))
/-- Right distributivity $(L_1 \oplus L_2) \cdot S = L_1 S \oplus L_2 S$ on `BinaryLanguage`. -/
theorem add_mul (L₁ L₂ S : BinaryLanguage) : (L₁ + L₂) * S = L₁ * S + L₂ * S :=
  BinaryLanguage.ext <| by
    rw [toLanguage_mul, toLanguage_add, toLanguage_add, toLanguage_mul, toLanguage_mul,
      right_distrib, mul_assoc, mul_assoc]
/-- `(BinaryLanguage, ⊕, ·, ε)` is a right semiringoid. -/
instance instIsRightAddSemiringoid : IsRightAddSemiringoid BinaryLanguage := ⟨add_mul⟩
/-- The empty binary language $\emptyset$. -/
def empty : BinaryLanguage := ⟨0⟩
lemma empty_def : empty = ⟨0⟩ := rfl
@[simp, grind =] theorem toLanguage_empty : empty.toLanguage = 0 := rfl
/-- The empty language satisfies $\emptyset \oplus \emptyset = \emptyset$. -/
@[simp, grind =] theorem empty_add_empty : empty + empty = empty :=
  BinaryLanguage.ext (by simp [toLanguage_add])
/-- The Kleene-star language $\beta^* = \{[\mathrm{true}]\}^*$. -/
def betaStar : BinaryLanguage := ⟨({[true]} : Language Bool)∗⟩
lemma betaStar_def : betaStar = ⟨({[true]} : Language Bool)∗⟩ := rfl
@[simp, grind =] theorem toLanguage_betaStar :
    betaStar.toLanguage = ({[true]} : Language Bool)∗ := rfl
/-- Multiplicative idempotence $\beta^* \cdot \beta^* = \beta^*$ in `BinaryLanguage`. -/
@[simp, grind =] theorem betaStar_mul_betaStar : betaStar * betaStar = betaStar :=
  BinaryLanguage.ext (kstar_mul_kstar _)
/-- Non-free additive relation $\varepsilon \oplus \beta^* \alpha = \beta^* \alpha$. -/
theorem one_add_betaStar_mul_singleton_false :
    (1 : BinaryLanguage) + (betaStar * ⟨({[false]} : Language Bool)⟩) =
      betaStar * ⟨({[false]} : Language Bool)⟩ := BinaryLanguage.ext <| by
  rw [toLanguage_add, toLanguage_one, toLanguage_mul, toLanguage_betaStar]
  calc ({[false]} : Language Bool) * 1 + {[true]} * (({[true]} : Language Bool)∗ * {[false]})
      = (1 + {[true]} * ({[true]} : Language Bool)∗) * {[false]} := by
        rw [right_distrib, one_mul, mul_one, mul_assoc]
    _ = ({[true]} : Language Bool)∗ * {[false]} := by rw [Language.one_add_self_mul_kstar_eq_kstar]
/-- `BinaryLanguage` admits no positive-integer gradation $\mathbf{Lan} \to \mathbb{N}_+$. -/
theorem isEmpty_addHom_pnat : IsEmpty (BinaryLanguage →ₙ+ ℕ+) :=
  ⟨fun ℓ ↦ (PNat.lt_add_right (ℓ empty) (ℓ empty)).ne' (by rw [← map_add, empty_add_empty])⟩
/-- `BinaryLanguage` is not a free additive magma. -/
theorem not_isFree : ¬ AddMagma.IsFree BinaryLanguage :=
  fun ⟨_, ⟨e⟩⟩ ↦ isEmpty_addHom_pnat.false (FreeAddMagma.pnatLength.comp e.toAddHom)
/-- A binary language `L` is decomposable under $\oplus$ iff `[] ∉ L.toLanguage`. -/
@[simp, grind =] theorem isDecomposable_iff_nil_notMem (L : BinaryLanguage) :
    AddMagma.IsDecomposable L ↔ [] ∉ L.toLanguage := by
  refine ⟨by rintro ⟨L₁, L₂, rfl⟩; exact nil_notMem_toLanguage_add L₁ L₂, fun hnil ↦ ?_⟩
  refine ⟨⟨{w | false :: w ∈ L.toLanguage}⟩, ⟨{w | true :: w ∈ L.toLanguage}⟩, ?_⟩
  ext (_ | ⟨_ | _, u⟩)
  · simp [hnil]
  · exact (cons_false_mem_toLanguage_add ⟨{w | false :: w ∈ L.toLanguage}⟩
      ⟨{w | true :: w ∈ L.toLanguage}⟩ u).symm
  · exact (cons_true_mem_toLanguage_add ⟨{w | false :: w ∈ L.toLanguage}⟩
      ⟨{w | true :: w ∈ L.toLanguage}⟩ u).symm
/-- A binary language `L` is indecomposable under $\oplus$ iff `[] ∈ L.toLanguage`. -/
@[simp, grind =] theorem isIndecomposable_iff_nil_mem (L : BinaryLanguage) :
    AddMagma.IsIndecomposable L ↔ [] ∈ L.toLanguage := by
  rw [AddMagma.isIndecomposable_def, isDecomposable_iff_nil_notMem, Classical.not_not]

/-! ### 5. Prefix-Free, Regular, Context-Free, and Finite Language Submagmas -/

/-- A binary language `L` is prefix-free if `x ++ y ∈ L.toLanguage` with `y ≠ []` implies
`x ∉ L.toLanguage`. -/
def IsPrefixFree (L : BinaryLanguage) : Prop :=
  ∀ ⦃x y : List Bool⦄, x ++ y ∈ L.toLanguage → y ≠ [] → x ∉ L.toLanguage
lemma isPrefixFree_def (L : BinaryLanguage) :
    L.IsPrefixFree ↔ ∀ ⦃x y : List Bool⦄, x ++ y ∈ L.toLanguage → y ≠ [] → x ∉ L.toLanguage :=
  Iff.rfl
@[simp] theorem isPrefixFree_one : (1 : BinaryLanguage).IsPrefixFree := fun _ _ hxy hy hx ↦ by
  rw [toLanguage_one, Language.mem_one] at hx hxy; subst hx; exact hy (by simpa using hxy)
@[simp, grind =] theorem isPrefixFree_add_iff {L₁ L₂ : BinaryLanguage} :
    (L₁ + L₂).IsPrefixFree ↔ L₁.IsPrefixFree ∧ L₂.IsPrefixFree := by
  refine ⟨fun h ↦ ⟨fun x y hxy hy hx ↦ h (x := false :: x) (y := y)
      ((cons_false_mem_toLanguage_add L₁ L₂ (x ++ y)).mpr hxy) hy
      ((cons_false_mem_toLanguage_add L₁ L₂ x).mpr hx),
    fun x y hxy hy hx ↦ h (x := true :: x) (y := y)
      ((cons_true_mem_toLanguage_add L₁ L₂ (x ++ y)).mpr hxy) hy
      ((cons_true_mem_toLanguage_add L₁ L₂ x).mpr hx)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ (_ | ⟨_ | _, x⟩) y hxy hy hx
  · exact nil_notMem_toLanguage_add L₁ L₂ hx
  · exact h₁ ((cons_false_mem_toLanguage_add L₁ L₂ (x ++ y)).mp hxy) hy
      ((cons_false_mem_toLanguage_add L₁ L₂ x).mp hx)
  · exact h₂ ((cons_true_mem_toLanguage_add L₁ L₂ (x ++ y)).mp hxy) hy
      ((cons_true_mem_toLanguage_add L₁ L₂ x).mp hx)
/-- The submagma of prefix-free binary languages. -/
def prefixFreeSubmagma : AddSubsemigroup BinaryLanguage :=
  ⟨{L | L.IsPrefixFree}, fun h₁ h₂ ↦ isPrefixFree_add_iff.mpr ⟨h₁, h₂⟩⟩
@[simp, norm_cast] theorem coe_prefixFreeSubmagma :
    (prefixFreeSubmagma : Set BinaryLanguage) = {L | L.IsPrefixFree} := rfl
@[simp, grind =] theorem mem_prefixFreeSubmagma_iff {L : BinaryLanguage} :
    L ∈ prefixFreeSubmagma ↔ L.IsPrefixFree := Iff.rfl
private lemma isRegular_singleton_cons_mul (b : Bool) {L : Language Bool} (hL : L.IsRegular) :
    (({[b]} : Language Bool) * L).IsRegular := by
  apply Language.IsRegular.of_finite_range_leftQuotient
  refine ((hL.finite_range_leftQuotient.insert 0).insert ({[b]} * L)).subset ?_
  rintro _ ⟨_ | ⟨c, w⟩, rfl⟩
  · exact Set.mem_insert _ _
  · by_cases hcb : c = b
    · subst hcb
      have hq : (({[c]} : Language Bool) * L).leftQuotient (c :: w) = L.leftQuotient w := by
        ext y; rw [Language.mem_leftQuotient, Language.mem_leftQuotient, Language.mem_mul]
        exact ⟨by rintro ⟨a, ha, u, hu, h⟩; change a = [c] at ha; subst ha; cases h; exact hu,
          fun hy ↦ ⟨[c], rfl, w ++ y, hy, rfl⟩⟩
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨w, hq.symm⟩)
    · have hq : (({[b]} : Language Bool) * L).leftQuotient (c :: w) = 0 := by
        ext y; rw [Language.mem_leftQuotient, Language.mem_mul]
        simp only [Language.notMem_zero, iff_false, not_exists, not_and]
        intro a ha _ _ h; change a = [b] at ha; subst ha; cases h; exact hcb rfl
      exact Set.mem_insert_of_mem _ (hq ▸ Set.mem_insert _ _)
/-- The submagma of regular binary languages. -/
def regularSubmagma : AddSubsemigroup BinaryLanguage where
  carrier := {L | L.toLanguage.IsRegular}
  add_mem' h₁ h₂ := by
    exact (isRegular_singleton_cons_mul false h₁).add (isRegular_singleton_cons_mul true h₂)
@[simp, norm_cast] theorem coe_regularSubmagma :
    (regularSubmagma : Set BinaryLanguage) = {L | L.toLanguage.IsRegular} := rfl
@[simp, grind =] theorem mem_regularSubmagma_iff {L : BinaryLanguage} :
    L ∈ regularSubmagma ↔ L.toLanguage.IsRegular := Iff.rfl

section ContextFree
private inductive AddNT (N₁ N₂ : Type) : Type
  | init : AddNT N₁ N₂ | left : N₁ → AddNT N₁ N₂ | right : N₂ → AddNT N₁ N₂
private def mapSym {T N₁ N₂ : Type*} (f : N₁ → N₂) : Symbol T N₁ → Symbol T N₂
  | .terminal t => .terminal t | .nonterminal n => .nonterminal (f n)
private lemma mapSym_injective {T N₁ N₂ : Type*} {f : N₁ → N₂} (hf : Function.Injective f) :
    Function.Injective (mapSym (T := T) f)
  | .terminal _, .terminal _, h => congrArg _ (Symbol.terminal.inj h)
  | .nonterminal _, .nonterminal _, h => congrArg _ (hf (Symbol.nonterminal.inj h))
private lemma map_mapSym_terminal {T N₁ N₂ : Type*} (f : N₁ → N₂) (w : List T) :
    (w.map Symbol.terminal).map (mapSym f) = w.map Symbol.terminal := by
  induction w <;> simp [mapSym, *]
private def mapRule {T N₁ N₂ : Type*} (f : N₁ → N₂) (r : ContextFreeRule T N₁) :
    ContextFreeRule T N₂ := ⟨f r.input, r.output.map (mapSym f)⟩
private lemma rewrites_mapRule {T N₁ N₂ : Type*} (f : N₁ → N₂) {r : ContextFreeRule T N₁}
    {u v : List (Symbol T N₁)} (hr : r.Rewrites u v) :
    (mapRule f r).Rewrites (u.map (mapSym f)) (v.map (mapSym f)) := by
  induction hr with
  | head s => simpa [mapRule, mapSym, List.map_append] using .head (s.map (mapSym f))
  | cons x _ ih => exact .cons (mapSym f x) ih
private lemma rewrites_of_rewrites_mapRule {T N₁ N₂ : Type*} {f : N₁ → N₂}
    (hf : Function.Injective f) {r : ContextFreeRule T N₁}
    {u : List (Symbol T N₁)} {z : List (Symbol T N₂)}
    (hr : (mapRule f r).Rewrites (u.map (mapSym f)) z) :
    ∃ v : List (Symbol T N₁), r.Rewrites u v ∧ z = v.map (mapSym f) := by
  generalize hw : u.map (mapSym f) = w at hr; induction hr generalizing u with
  | head _ =>
    rcases u with _ | ⟨_ | n, xs⟩ <;> try cases hw
    injection hw with hhd htl; obtain rfl := hf (Symbol.nonterminal.inj hhd); subst htl
    exact ⟨r.output ++ xs, .head xs, by simp [mapRule, List.map_append]⟩
  | cons _ _ ih =>
    rcases u with _ | ⟨y, ys⟩
    · cases hw
    · injection hw with hhd htl; subst hhd; obtain ⟨v, hv, rfl⟩ := ih htl
      exact ⟨y :: v, .cons y hv, rfl⟩
private lemma derives_cons_terminal_mapSym_iff {g₀ G : ContextFreeGrammar Bool}
    {f : g₀.NT → G.NT} (hf : Function.Injective f) (b : Bool)
    (hsub : ∀ r₀ ∈ g₀.rules, mapRule f r₀ ∈ G.rules)
    (hinv : ∀ r ∈ G.rules, ∀ n : g₀.NT, r.input = f n → ∃ r₀ ∈ g₀.rules, r = mapRule f r₀)
    (u : List (Symbol Bool g₀.NT)) (z : List (Symbol Bool G.NT)) :
    G.Derives (.terminal b :: u.map (mapSym f)) z ↔
      ∃ v : List (Symbol Bool g₀.NT), g₀.Derives u v ∧ z = .terminal b :: v.map (mapSym f) := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · generalize hs : (.terminal b :: u.map (mapSym f) : List (Symbol Bool G.NT)) = s at hd
    induction hd generalizing u with
    | refl => exact ⟨u, .refl _, hs.symm⟩
    | tail _ hprod ih =>
      subst hs; obtain ⟨v₁, hv₁, rfl⟩ := ih u rfl; obtain ⟨r, hrmem, hrw⟩ := hprod
      have hin := hrw.nonterminal_input_mem
      simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map] at hin
      obtain ⟨_ | n, -, hsym⟩ := hin
      · simp [mapSym] at hsym
      · obtain ⟨r₀, hr₀, rfl⟩ := hinv r hrmem n (Symbol.nonterminal.inj hsym).symm
        cases hrw with | cons _ hrw' =>
          obtain ⟨v₂, hrv₂, rfl⟩ := rewrites_of_rewrites_mapRule hf hrw'
          exact ⟨v₂, hv₁.trans_produces ⟨r₀, hr₀, hrv₂⟩, rfl⟩
  · rintro ⟨v, hdv, rfl⟩; induction hdv with
    | refl => rfl
    | tail _ hprod ih =>
      obtain ⟨r₀, hr₀, hrw⟩ := hprod
      exact ih.trans_produces
        ⟨mapRule f r₀, hsub r₀ hr₀, ContextFreeRule.Rewrites.cons _ (rewrites_mapRule f hrw)⟩
private noncomputable def addCFGRules (g₁ g₂ : ContextFreeGrammar Bool) :
    Finset (ContextFreeRule Bool (AddNT g₁.NT g₂.NT)) := by
  classical exact {⟨.init, [.terminal true, .nonterminal (.right g₂.initial)]⟩,
    ⟨.init, [.terminal false, .nonterminal (.left g₁.initial)]⟩} ∪
    g₁.rules.image (mapRule AddNT.left) ∪ g₂.rules.image (mapRule AddNT.right)
private noncomputable def addCFG (g₁ g₂ : ContextFreeGrammar Bool) : ContextFreeGrammar Bool :=
  ⟨AddNT g₁.NT g₂.NT, .init, addCFGRules g₁ g₂⟩
private lemma mem_addCFG_rules (g₁ g₂ : ContextFreeGrammar Bool)
    (r : ContextFreeRule Bool (AddNT g₁.NT g₂.NT)) :
    r ∈ (addCFG g₁ g₂).rules ↔
      r = ⟨.init, [.terminal true, .nonterminal (.right g₂.initial)]⟩ ∨
      r = ⟨.init, [.terminal false, .nonterminal (.left g₁.initial)]⟩ ∨
      (∃ r₁ ∈ g₁.rules, mapRule AddNT.left r₁ = r) ∨
      (∃ r₂ ∈ g₂.rules, mapRule AddNT.right r₂ = r) := by
  classical change r ∈ addCFGRules g₁ g₂ ↔ _
  simp only [addCFGRules, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, or_assoc]
private lemma finish_branch {g₀ : ContextFreeGrammar Bool} {N : Type} {f : g₀.NT → N}
    (hf : Function.Injective f) {b : Bool} {v₀ : List (Symbol Bool g₀.NT)} :
    ∀ {w : List Bool}, w.map (Symbol.terminal (N := N)) = .terminal b :: v₀.map (mapSym f) →
      g₀.Derives [.nonterminal g₀.initial] v₀ → ∃ u, w = b :: u ∧ u ∈ g₀.language
  | _ :: u, hw, hv₀ => by
    injection hw with hcb hmap; obtain rfl := Symbol.terminal.inj hcb
    rw [← map_mapSym_terminal f u] at hmap
    obtain rfl := List.map_injective_iff.mpr (mapSym_injective hf) hmap; exact ⟨u, rfl, hv₀⟩
/-- The submagma of context-free binary languages. -/
def contextFreeSubmagma : AddSubsemigroup BinaryLanguage where
  carrier := {L | L.toLanguage.IsContextFree}
  add_mem' {L₁ L₂} h₁ h₂ := by
    obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := h₁, h₂
    let f₁ : g₁.NT → (addCFG g₁ g₂).NT := AddNT.left
    let f₂ : g₂.NT → (addCFG g₁ g₂).NT := AddNT.right
    have hbr₁ := derives_cons_terminal_mapSym_iff (G := addCFG g₁ g₂) (f := f₁)
      (fun _ _ ↦ AddNT.left.inj) false
      (fun r₀ hr₀ ↦ (mem_addCFG_rules g₁ g₂ _).mpr (Or.inr (Or.inr (Or.inl ⟨r₀, hr₀, rfl⟩))))
      fun r hr _ hn ↦ by
        rcases (mem_addCFG_rules g₁ g₂ r).mp hr with rfl | rfl | ⟨r₀, hr₀, rfl⟩ | ⟨_, _, rfl⟩ <;>
          first | exact ⟨r₀, hr₀, rfl⟩ | cases hn
    have hbr₂ := derives_cons_terminal_mapSym_iff (G := addCFG g₁ g₂) (f := f₂)
      (fun _ _ ↦ AddNT.right.inj) true
      (fun r₀ hr₀ ↦ (mem_addCFG_rules g₁ g₂ _).mpr (Or.inr (Or.inr (Or.inr ⟨r₀, hr₀, rfl⟩))))
      fun r hr _ hn ↦ by
        rcases (mem_addCFG_rules g₁ g₂ r).mp hr with rfl | rfl | ⟨_, _, rfl⟩ | ⟨r₀, hr₀, rfl⟩ <;>
          first | exact ⟨r₀, hr₀, rfl⟩ | cases hn
    refine ⟨addCFG g₁ g₂, Language.ext fun w ↦ ?_⟩
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_iff_eq_or_head]
    have hne : [Symbol.nonterminal (addCFG g₁ g₂).initial] ≠ w.map Symbol.terminal := by
      cases w <;> simp
    simp only [hne, false_or]; refine ⟨?_, ?_⟩
    · rintro ⟨v, ⟨r, hrmem, hrw⟩, hdv⟩
      generalize hu0 : ([Symbol.nonterminal (addCFG g₁ g₂).initial] : List _) = u0 at hrw
      have ⟨hin, hv⟩ : r.input = .init ∧ v = r.output := by
        cases hrw with
        | head =>
          injection hu0 with h1 h2; subst h2
          exact ⟨(Symbol.nonterminal.inj h1).symm, List.append_nil _⟩
        | cons _ hrs => injection hu0 with _ h2; subst h2; cases hrs
      rw [hv] at hdv
      rcases (mem_addCFG_rules g₁ g₂ r).mp hrmem with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨v₂, hv₂, hw⟩ := (hbr₂ [.nonterminal g₂.initial] _).mp hdv
        obtain ⟨u, rfl, hu⟩ := finish_branch (fun _ _ ↦ AddNT.right.inj) hw hv₂
        exact (cons_true_mem_toLanguage_add L₁ L₂ u).mpr (hg₂ ▸ hu)
      · obtain ⟨v₁, hv₁, hw⟩ := (hbr₁ [.nonterminal g₁.initial] _).mp hdv
        obtain ⟨u, rfl, hu⟩ := finish_branch (fun _ _ ↦ AddNT.left.inj) hw hv₁
        exact (cons_false_mem_toLanguage_add L₁ L₂ u).mpr (hg₁ ▸ hu)
      · cases hin
      · cases hin
    · rintro hw; rcases w with _ | ⟨_ | _, u⟩
      · exact (nil_notMem_toLanguage_add L₁ L₂ hw).elim
      · have hu : u ∈ g₁.language := hg₁.symm ▸ (cons_false_mem_toLanguage_add L₁ L₂ u).mp hw
        have hdv := (hbr₁ [.nonterminal g₁.initial] _).mpr ⟨u.map Symbol.terminal, hu, rfl⟩
        exact ⟨_, ⟨_, (mem_addCFG_rules g₁ g₂ _).mpr (Or.inr (Or.inl rfl)), .input_output⟩,
          by rwa [map_mapSym_terminal f₁] at hdv⟩
      · have hu : u ∈ g₂.language := hg₂.symm ▸ (cons_true_mem_toLanguage_add L₁ L₂ u).mp hw
        have hdv := (hbr₂ [.nonterminal g₂.initial] _).mpr ⟨u.map Symbol.terminal, hu, rfl⟩
        exact ⟨_, ⟨_, (mem_addCFG_rules g₁ g₂ _).mpr (Or.inl rfl), .input_output⟩,
          by rwa [map_mapSym_terminal f₂] at hdv⟩
@[simp, norm_cast] theorem coe_contextFreeSubmagma :
    (contextFreeSubmagma : Set BinaryLanguage) = {L | L.toLanguage.IsContextFree} := rfl
@[simp, grind =] theorem mem_contextFreeSubmagma_iff {L : BinaryLanguage} :
    L ∈ contextFreeSubmagma ↔ L.toLanguage.IsContextFree := Iff.rfl
end ContextFree

section FiniteLanguages
@[simp, grind =] theorem finite_toLanguage_add_iff {L₁ L₂ : BinaryLanguage} :
    (L₁ + L₂).toLanguage.Finite ↔ L₁.toLanguage.Finite ∧ L₂.toLanguage.Finite := by
  change (L₁ + L₂).wordSet.Finite ↔ L₁.wordSet.Finite ∧ L₂.wordSet.Finite
  rw [wordSet_add, Set.finite_union,
    Set.finite_image_iff (List.cons_injective (a := false)).injOn,
    Set.finite_image_iff (List.cons_injective (a := true)).injOn]
/-- Additivity of language cardinality $|L_1 \oplus L_2| = |L_1| + |L_2|$ for finite languages. -/
theorem ncard_toLanguage_add {L₁ L₂ : BinaryLanguage}
    (h₁ : L₁.toLanguage.Finite) (h₂ : L₂.toLanguage.Finite) :
    (L₁ + L₂).toLanguage.ncard = L₁.toLanguage.ncard + L₂.toLanguage.ncard := by
  change (L₁ + L₂).wordSet.ncard = L₁.wordSet.ncard + L₂.wordSet.ncard
  have h₁' : L₁.wordSet.Finite := h₁; have h₂' : L₂.wordSet.Finite := h₂
  have hd : Disjoint ((false :: ·) '' L₁.wordSet) ((true :: ·) '' L₂.wordSet) :=
    Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, hEq⟩; cases hEq)
  rw [wordSet_add, Set.ncard_union_eq hd (h₁'.image _) (h₂'.image _),
    Set.ncard_image_of_injective _ (List.cons_injective (a := false)),
    Set.ncard_image_of_injective _ (List.cons_injective (a := true))]
/-- The submagma $\mathbf{Fin}$ of non-empty finite binary languages. -/
def nonemptyFiniteSubmagma : AddSubsemigroup BinaryLanguage :=
  ⟨{L | L.toLanguage.Nonempty ∧ L.toLanguage.Finite}, fun {L₁ L₂} ⟨⟨w, hw⟩, h₁⟩ ⟨_, h₂⟩ ↦
    ⟨⟨false :: w, (cons_false_mem_toLanguage_add L₁ L₂ w).mpr hw⟩,
      finite_toLanguage_add_iff.mpr ⟨h₁, h₂⟩⟩⟩
@[simp, norm_cast] theorem coe_nonemptyFiniteSubmagma :
    (nonemptyFiniteSubmagma : Set BinaryLanguage) =
      {L | L.toLanguage.Nonempty ∧ L.toLanguage.Finite} := rfl
@[simp, grind =] theorem mem_nonemptyFiniteSubmagma_iff {L : BinaryLanguage} :
    L ∈ nonemptyFiniteSubmagma ↔ L.toLanguage.Nonempty ∧ L.toLanguage.Finite := Iff.rfl
/-- Positive-integer cardinality gradation $\ell(L) = |L|$ on `nonemptyFiniteSubmagma`. -/
noncomputable def cardGradation : nonemptyFiniteSubmagma →ₙ+ ℕ+ :=
  ⟨fun L ↦ ⟨L.1.toLanguage.ncard, (Set.ncard_pos L.2.2).mpr L.2.1⟩,
    fun L₁ L₂ ↦ Subtype.ext (ncard_toLanguage_add L₁.2.2 L₂.2.2)⟩
lemma cardGradation_def (L : nonemptyFiniteSubmagma) :
    cardGradation L = ⟨L.1.toLanguage.ncard, (Set.ncard_pos L.2.2).mpr L.2.1⟩ := rfl
@[simp, grind =] theorem coe_cardGradation (L : nonemptyFiniteSubmagma) :
    (cardGradation L : ℕ) = L.1.toLanguage.ncard := rfl
/-- Singleton language `{w}` bundled as an element of `nonemptyFiniteSubmagma`. -/
def singletonNonemptyFinite (w : List Bool) : nonemptyFiniteSubmagma :=
  ⟨⟨({w} : Set (List Bool))⟩, Set.singleton_nonempty w, Set.finite_singleton w⟩
@[simp, grind =] theorem coe_singletonNonemptyFinite (w : List Bool) :
    (singletonNonemptyFinite w : BinaryLanguage) = ⟨({w} : Set (List Bool))⟩ := rfl
@[simp, grind =] theorem cardGradation_singletonNonemptyFinite (w : List Bool) :
    cardGradation (singletonNonemptyFinite w) = 1 := Subtype.ext (Set.ncard_singleton w)
/-- Every singleton language `{w}` is indecomposable in `nonemptyFiniteSubmagma`. -/
theorem isIndecomposable_singletonNonemptyFinite (w : List Bool) :
    AddMagma.IsIndecomposable (singletonNonemptyFinite w) :=
  AddMagma.isIndecomposable_iff.mpr fun x y h ↦
    (((one_le : 1 ≤ cardGradation x).trans_lt (PNat.lt_add_right _ _)).ne
      (by simpa using congrArg cardGradation h)).elim
/-- `nonemptyFiniteSubmagma` is not finitely generated as an additive magma. -/
theorem not_exists_finite_closure_eq_top_nonemptyFiniteSubmagma :
    ¬ ∃ S : Set nonemptyFiniteSubmagma, S.Finite ∧ AddSubsemigroup.closure S = ⊤ := by
  rintro ⟨S, hSfin, hSgen⟩
  have hind_mem : ∀ z ∈ AddSubsemigroup.closure S, AddMagma.IsIndecomposable z → z ∈ S := by
    intro z hz hind; induction hz using AddSubsemigroup.closure_induction with
    | mem _ hw => exact hw
    | add x y _ _ _ _ => exact (AddMagma.not_isIndecomposable_add x y hind).elim
  have hsub : Set.range singletonNonemptyFinite ⊆ S := fun _ ⟨w, h⟩ ↦
    h ▸ hind_mem _ (hSgen.symm ▸ trivial) (isIndecomposable_singletonNonemptyFinite w)
  have hinj : Function.Injective (fun n : ℕ ↦ singletonNonemptyFinite (List.replicate n false)) :=
    fun _ _ h ↦ by
      have h' := Set.singleton_eq_singleton_iff.mp (congrArg (fun x ↦ x.1.wordSet) h)
      simpa using congrArg List.length h'
  exact (Set.infinite_range_of_injective hinj).mono
    (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩) (hSfin.subset hsub)
private lemma wordSet_mul (L₁ L₂ : BinaryLanguage) :
    (L₁ * L₂).wordSet =
      (fun p : List Bool × List Bool ↦ p.1 ++ p.2) '' (L₁.wordSet ×ˢ L₂.wordSet) := by
  ext w; change w ∈ L₁.toLanguage * L₂.toLanguage ↔ _; rw [Language.mem_mul]; simp [wordSet]
/-- Submultiplicativity $|L_1 L_2| \le |L_1| \cdot |L_2|$ for finite binary languages. -/
theorem ncard_toLanguage_mul_le {L₁ L₂ : BinaryLanguage}
    (h₁ : L₁.toLanguage.Finite) (h₂ : L₂.toLanguage.Finite) :
    (L₁ * L₂).toLanguage.ncard ≤ L₁.toLanguage.ncard * L₂.toLanguage.ncard := by
  change (L₁ * L₂).wordSet.ncard ≤ L₁.wordSet.ncard * L₂.wordSet.ncard
  have h₁' : L₁.wordSet.Finite := h₁; have h₂' : L₂.wordSet.Finite := h₂
  rw [wordSet_mul, ← Set.ncard_prod]; exact Set.ncard_image_le (h₁'.prod h₂')
/-- Exact multiplicativity $|L_1 L_2| = |L_1| \cdot |L_2|$ when $L_1$ is prefix-free. -/
theorem ncard_toLanguage_mul_eq_of_isPrefixFree {L₁ L₂ : BinaryLanguage}
    (hpf : L₁.IsPrefixFree) :
    (L₁ * L₂).toLanguage.ncard = L₁.toLanguage.ncard * L₂.toLanguage.ncard := by
  change (L₁ * L₂).wordSet.ncard = L₁.wordSet.ncard * L₂.wordSet.ncard
  have hinj : Set.InjOn (fun p : List Bool × List Bool ↦ p.1 ++ p.2)
      (L₁.wordSet ×ˢ L₂.wordSet) := by
    rintro ⟨u₁, v₁⟩ ⟨hu₁, _⟩ ⟨u₂, v₂⟩ ⟨hu₂, _⟩ hEq; dsimp only at hu₁ hu₂ hEq
    rcases List.append_eq_append_iff.mp hEq with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · obtain rfl : c = [] := Classical.byContradiction fun hc ↦ hpf hu₂ hc hu₁; simp
    · obtain rfl : c = [] := Classical.byContradiction fun hc ↦ hpf hu₁ hc hu₂; simp
  rw [wordSet_mul, hinj.ncard_image, Set.ncard_prod]
/-- Statement-discrepancy witness: for $L = \{\varepsilon, \alpha\} \in \mathbf{Fin}$,
$LL = \{\varepsilon, \alpha, \alpha\alpha\}$ has cardinality $3 \ne 4 = |L| \cdot |L|$. -/
theorem exists_nonemptyFinite_ncard_mul_ne :
    ∃ L ∈ nonemptyFiniteSubmagma,
      (L * L).toLanguage.ncard = 3 ∧ L.toLanguage.ncard * L.toLanguage.ncard = 4 ∧
        (L * L).toLanguage.ncard ≠ L.toLanguage.ncard * L.toLanguage.ncard := by
  let F : Finset (List Bool) := {[], [false]}; let L : BinaryLanguage := ⟨(F : Set (List Bool))⟩
  have hF : L.wordSet = (F : Set (List Bool)) := rfl
  have hLcard : L.toLanguage.ncard = 2 := by
    change L.wordSet.ncard = 2; rw [hF, Set.ncard_coe_finset]; decide
  have hLL : (L * L).wordSet = (((F ×ˢ F).image fun p ↦ p.1 ++ p.2) : Set (List Bool)) := by
    rw [wordSet_mul, hF, Finset.coe_image, Finset.coe_product]
  have hLLcard : (L * L).toLanguage.ncard = 3 := by
    change (L * L).wordSet.ncard = 3; rw [hLL, Set.ncard_coe_finset]; decide
  have hprod : L.toLanguage.ncard * L.toLanguage.ncard = 4 := by rw [hLcard]
  exact ⟨L, ⟨⟨[], by simp [L, F]⟩, F.finite_toSet⟩, hLLcard, hprod, by rw [hLLcard, hprod]; decide⟩
end FiniteLanguages
end BinaryLanguage

/-! ### 6. Tree-to-Language Monomorphism $\Psi$, Tree Ringoid Product, and Anti-Isomorphism -/

namespace PlanarBinaryTree
/-- The leaf-path monomorphism $\Psi : \mathbf{Tree} \to \mathbf{Lan}$ sending a planar binary tree
`T` to the language of bit-paths of its leaves. -/
def toBinaryLanguage : PlanarBinaryTree →ₙ+ BinaryLanguage where
  toFun T := ⟨{p | T.leaves p = some ()}⟩
  map_add' T₁ T₂ := by
    ext (_ | ⟨_ | _, q⟩)
    · exact ⟨fun h : (T₁ + T₂).leaves [] = some () ↦ (by cases h), fun h ↦
        (BinaryLanguage.nil_notMem_toLanguage_add ⟨{p | T₁.leaves p = _}⟩ ⟨{p | T₂.leaves p = _}⟩
          h).elim⟩
    · exact (BinaryLanguage.cons_false_mem_toLanguage_add
        ⟨{p | T₁.leaves p = _}⟩ ⟨{p | T₂.leaves p = _}⟩ q).symm
    · exact (BinaryLanguage.cons_true_mem_toLanguage_add
        ⟨{p | T₁.leaves p = _}⟩ ⟨{p | T₂.leaves p = _}⟩ q).symm
lemma toBinaryLanguage_def (T : PlanarBinaryTree) :
    toBinaryLanguage T = ⟨{p | T.leaves p = some ()}⟩ := rfl
@[simp, grind =] theorem mem_toLanguage_toBinaryLanguage {T : PlanarBinaryTree} {p : List Bool} :
    p ∈ (toBinaryLanguage T).toLanguage ↔ T.leaves p = some () := Iff.rfl
@[simp, grind =] theorem toBinaryLanguage_oneVertex : toBinaryLanguage oneVertex = 1 := by
  ext (_ | ⟨_, _⟩) <;> simp [oneVertex_def]
/-- $\Psi : \mathbf{Tree} \to \mathbf{Lan}$ is injective on all finite and infinite trees. -/
theorem toBinaryLanguage_injective : Function.Injective toBinaryLanguage := fun _ _ h ↦
  LabelledPlanarTree.leaves_injective <| by ext p ⟨⟩; simpa using congrArg (p ∈ ·.toLanguage) h
/-- Tree substitution product $x \bullet y$ on `PlanarBinaryTree`. -/
noncomputable def substProd (x y : PlanarBinaryTree) : PlanarBinaryTree where
  internal := y.internal ∪ {w | ∃ p q, w = p ++ q ∧ y.leaves p = some () ∧ q ∈ x.internal}
  leaves w := by
    classical exact if ∃ p q, w = p ++ q ∧ y.leaves p = some () ∧ x.leaves q = some ()
      then some () else none
  root_mem := by
    classical rcases y.root_mem with hy | hy
    · exact Or.inl (Or.inl hy)
    · obtain ⟨⟨⟩, hy⟩ := Option.isSome_iff_exists.mp hy; rcases x.root_mem with hx | hx
      · exact Or.inl (Or.inr ⟨[], [], rfl, hy, hx⟩)
      · obtain ⟨⟨⟩, hx⟩ := Option.isSome_iff_exists.mp hx
        exact Or.inr (Option.isSome_ite.mpr ⟨[], [], rfl, hy, hx⟩)
  leaves_eq_none_of_internal := by
    classical intro w hw; simp only [ite_eq_right_iff, reduceCtorEq, imp_false, not_exists, not_and]
    rintro p q rfl hyp hxq; rcases hw with hyw | ⟨p', q', hEq, hyp', hxq'⟩
    · exact LabelledPlanarTree.not_internal_of_leaves_isSome (by rw [hyp]; rfl)
        (LabelledPlanarTree.internal_of_append_mem_internal hyw)
    · have hqq : q = q' := by
        rcases List.append_eq_append_iff.mp hEq with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
        · obtain rfl := y.eq_nil_of_leaves_isSome_append (by rw [hyp]; rfl) (by rw [hyp']; rfl); rfl
        · obtain rfl := y.eq_nil_of_leaves_isSome_append (by rw [hyp']; rfl) (by rw [hyp]; rfl); rfl
      subst hqq; exact LabelledPlanarTree.not_internal_of_leaves_isSome (by rw [hxq]; rfl) hxq'
  child_iff_internal := by
    classical intro w b; simp only [Option.isSome_ite]; refine ⟨fun h ↦ ?_, ?_⟩
    · have h' : w ++ [b] ∈ y.internal ∨ ∃ p q, w ++ [b] = p ++ q ∧ y.leaves p = some () ∧
          (q ∈ x.internal ∨ (x.leaves q).isSome) := by
        rcases h with (hywb | ⟨p, q, hEq, hyp, hxq⟩) | ⟨p, q, hEq, hyp, hxq⟩
        · exact Or.inl hywb
        · exact Or.inr ⟨p, q, hEq, hyp, Or.inl hxq⟩
        · exact Or.inr ⟨p, q, hEq, hyp, Or.inr (by rw [hxq]; rfl)⟩
      rcases h' with hywb | ⟨p, q, hEq, hyp, hxq⟩
      · exact Or.inl ((y.child_iff_internal w b).mp (Or.inl hywb))
      · rcases List.eq_nil_or_concat q with rfl | ⟨q', c, hq⟩
        · simp only [List.append_nil] at hEq; subst hEq
          exact Or.inl ((y.child_iff_internal _ b).mp (Or.inr (by rw [hyp]; rfl)))
        · rw [hq, List.concat_eq_append, ← List.append_assoc] at hEq
          obtain rfl : b = c := by simpa using congrArg List.getLast? hEq
          rw [hq, List.concat_eq_append] at hxq
          exact Or.inr ⟨p, q', List.append_cancel_right hEq, hyp,
            (x.child_iff_internal q' b).mp hxq⟩
    · rintro (hyw | ⟨p, q, rfl, hyp, hxq⟩)
      · refine ((y.child_iff_internal w b).mpr hyw).elim (Or.inl ∘ Or.inl) fun hywb ↦ ?_
        obtain ⟨⟨⟩, hywb⟩ := Option.isSome_iff_exists.mp hywb
        exact x.root_mem.elim (fun hx0 ↦ Or.inl (Or.inr ⟨w ++ [b], [], by simp, hywb, hx0⟩))
          fun hx0 ↦ let ⟨⟨⟩, hx0⟩ := Option.isSome_iff_exists.mp hx0
            Or.inr ⟨w ++ [b], [], by simp, hywb, hx0⟩
      · exact ((x.child_iff_internal q b).mpr hxq).elim
          (fun hxqb ↦ Or.inl (Or.inr ⟨p, q ++ [b], List.append_assoc p q [b], hyp, hxqb⟩))
          fun hxqb ↦ let ⟨⟨⟩, hxqb⟩ := Option.isSome_iff_exists.mp hxqb
            Or.inr ⟨p, q ++ [b], List.append_assoc p q [b], hyp, hxqb⟩
/-- Under $\Psi$, substitution reverses product: $\Psi(x \bullet y) = \Psi(y) \Psi(x)$. -/
@[simp, grind =] theorem toBinaryLanguage_substProd (x y : PlanarBinaryTree) :
    toBinaryLanguage (substProd x y) = toBinaryLanguage y * toBinaryLanguage x := by
  classical ext w; rw [mem_toLanguage_toBinaryLanguage, BinaryLanguage.toLanguage_mul,
    Language.mem_mul]; dsimp [substProd]; split_ifs with h
  · obtain ⟨p, q, rfl, hyp, hxq⟩ := h; exact ⟨fun _ ↦ ⟨p, hyp, q, hxq, rfl⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ False.elim (by cases h'),
      by rintro ⟨p, hyp, q, hxq, rfl⟩; exact (h ⟨p, q, rfl, hyp, hxq⟩).elim⟩
/-- Right identity $x \bullet \circ = x$ for `substProd`. -/
@[simp, grind =] theorem substProd_oneVertex (x : PlanarBinaryTree) : substProd x oneVertex = x :=
  toBinaryLanguage_injective (by simp)
/-- Left identity $\circ \bullet y = y$ for `substProd`. -/
@[simp, grind =] theorem oneVertex_substProd (y : PlanarBinaryTree) : substProd oneVertex y = y :=
  toBinaryLanguage_injective (by simp)
/-- Associativity $(x \bullet y) \bullet z = x \bullet (y \bullet z)$ for `substProd`. -/
theorem substProd_assoc (x y z : PlanarBinaryTree) :
    substProd (substProd x y) z = substProd x (substProd y z) :=
  toBinaryLanguage_injective (by simp [mul_assoc])
/-- Left distributivity $x \bullet (y + z) = x \bullet y + x \bullet z$. -/
theorem substProd_add (x y z : PlanarBinaryTree) :
    substProd x (y + z) = substProd x y + substProd x z :=
  toBinaryLanguage_injective (by simp [BinaryLanguage.add_mul])
/-- Monoid structure on `PlanarBinaryTree` with multiplication `substProd` and unit `oneVertex`. -/
noncomputable instance instMonoid : Monoid PlanarBinaryTree :=
  { mul := substProd, one := oneVertex, one_mul := oneVertex_substProd,
    mul_one := substProd_oneVertex, mul_assoc := substProd_assoc }
lemma mul_def (x y : PlanarBinaryTree) : x * y = substProd x y := rfl
lemma one_def : (1 : PlanarBinaryTree) = oneVertex := rfl
/-- Left distributivity $x \cdot (y + z) = x \cdot y + x \cdot z$ on `PlanarBinaryTree`. -/
theorem mul_add (x y z : PlanarBinaryTree) : x * (y + z) = x * y + x * z := substProd_add x y z
/-- `(PlanarBinaryTree, +, ·, ∘)` is a left semiringoid. -/
instance instIsLeftAddSemiringoid : IsLeftAddSemiringoid PlanarBinaryTree := ⟨substProd_add⟩
/-- `ofCyclic` preserves multiplication: $\Phi(x \cdot y) = \Phi(x) \bullet \Phi(y)$. -/
@[simp, grind =] theorem ofCyclic_mul (x y : CyclicFreeAddMagma) :
    ofCyclic (x * y) = substProd (ofCyclic x) (ofCyclic y) := by
  induction y using _root_.FreeAddMagma.recOnAdd with
  | ih1 u =>
    cases u; change ofCyclic (x * 1) = substProd (ofCyclic x) (ofCyclic .gen); simp
  | ih2 _ _ ih₁ ih₂ =>
    rw [IsLeftAddSemiringoid.mul_add, ofCyclic_add, ofCyclic_add, substProd_add, ih₁, ih₂]
/-- Image identity $(\Psi \circ \Phi)(\mathbb{M}) = \langle \varepsilon \rangle$. -/
theorem range_toBinaryLanguage_comp_ofCyclic :
    Set.range (toBinaryLanguage.comp ofCyclic) =
      (AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage) :
        Set BinaryLanguage) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; induction x using _root_.FreeAddMagma.recOnAdd with
    | ih1 u =>
      cases u; simpa [← CyclicFreeAddMagma.gen_def] using
        AddSubsemigroup.subset_closure (Set.mem_singleton (1 : BinaryLanguage))
    | ih2 _ _ ih₁ ih₂ => rw [SetLike.mem_coe, map_add]; exact add_mem ih₁ ih₂
  · let S : AddSubsemigroup BinaryLanguage := ⟨Set.range (toBinaryLanguage.comp ofCyclic),
      by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩⟩
    exact AddSubsemigroup.closure_le (S := S).mpr
      (Set.singleton_subset_iff.mpr ⟨1, by simp [CyclicFreeAddMagma.one_def]⟩)
/-- $\Psi \circ \Phi$ reverses multiplication: $f(x \cdot y) = f(y) \cdot f(x)$. -/
@[simp, grind =] theorem toBinaryLanguage_comp_ofCyclic_mul (x y : CyclicFreeAddMagma) :
    (toBinaryLanguage.comp ofCyclic) (x * y) =
      (toBinaryLanguage.comp ofCyclic) y * (toBinaryLanguage.comp ofCyclic) x := by
  simp [AddHom.comp_apply]
/-- Additive isomorphism $\mathbb{M} \simeq_+ \langle \varepsilon \rangle$. -/
noncomputable def cyclicFreeAddEquivClosureOne :
    CyclicFreeAddMagma ≃+ AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage) :=
  { Equiv.ofBijective (fun x ↦ ⟨(toBinaryLanguage.comp ofCyclic) x,
        SetLike.mem_coe.mp ((Set.ext_iff.mp range_toBinaryLanguage_comp_ofCyclic _).mp ⟨x, rfl⟩)⟩)
      ⟨fun _ _ h ↦ (toBinaryLanguage_injective.comp ofCyclic_injective) (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (Set.ext_iff.mp range_toBinaryLanguage_comp_ofCyclic y).mpr hy
          ⟨x, Subtype.ext hx⟩⟩ with
    map_add' := fun x y ↦ Subtype.ext (map_add (toBinaryLanguage.comp ofCyclic) x y) }
@[simp, grind =] theorem coe_cyclicFreeAddEquivClosureOne (x : CyclicFreeAddMagma) :
    (cyclicFreeAddEquivClosureOne x : BinaryLanguage) = (toBinaryLanguage.comp ofCyclic) x := rfl
/-- `cyclicFreeAddEquivClosureOne` sends `1` to `1`. -/
@[grind =] theorem coe_cyclicFreeAddEquivClosureOne_one :
    (cyclicFreeAddEquivClosureOne 1 : BinaryLanguage) = 1 := by simp [CyclicFreeAddMagma.one_def]
/-- `cyclicFreeAddEquivClosureOne` reverses substitution multiplication into concatenation. -/
@[grind =] theorem coe_cyclicFreeAddEquivClosureOne_mul (x y : CyclicFreeAddMagma) :
    (cyclicFreeAddEquivClosureOne (x * y) : BinaryLanguage) =
      (cyclicFreeAddEquivClosureOne y : BinaryLanguage) *
        (cyclicFreeAddEquivClosureOne x : BinaryLanguage) :=
  toBinaryLanguage_comp_ofCyclic_mul x y
end PlanarBinaryTree

namespace BinaryLanguage
/-- The multiplicative identity $\varepsilon = 1$ belongs to $\langle \varepsilon \rangle$. -/
theorem one_mem_closure_singleton_one :
    (1 : BinaryLanguage) ∈
      AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage) :=
  AddSubsemigroup.subset_closure (Set.mem_singleton 1)
/-- The cyclic additive submagma $\langle \varepsilon \rangle$ is closed under language
concatenation. -/
theorem mul_mem_closure_singleton_one {L₁ L₂ : BinaryLanguage}
    (h₁ : L₁ ∈ AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage))
    (h₂ : L₂ ∈ AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage)) :
    L₁ * L₂ ∈ AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage) := by
  induction h₁ using AddSubsemigroup.closure_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; simpa using h₂
  | add x y _ _ ihx ihy => rw [add_mul]; exact add_mem ihx ihy
/-- The cyclic submagma $\langle \varepsilon \rangle$ generated by `1 : BinaryLanguage` is strictly
smaller than $\mathbf{Lan} = \mathbf{Lan} \cdot \varepsilon$. -/
theorem closure_singleton_one_lt_top :
    AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage) < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hne : ∀ L ∈ AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage),
      L.toLanguage.Nonempty := fun L hL ↦ by
    induction hL using AddSubsemigroup.closure_induction with
    | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨[], rfl⟩
    | add x y _ _ ihx _ =>
      obtain ⟨w, hw⟩ := ihx; exact ⟨false :: w, (cons_false_mem_toLanguage_add x y w).mpr hw⟩
  obtain ⟨w, hw⟩ := hne empty (htop.symm ▸ trivial)
  exact Language.notMem_zero w hw
end BinaryLanguage

/-- Induced concatenation monoid structure on the cyclic submagma $\langle \varepsilon \rangle$ of
`BinaryLanguage`. -/
scoped instance instMonoidClosureSingletonOne :
    Monoid (AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage)) where
  one := ⟨1, BinaryLanguage.one_mem_closure_singleton_one⟩
  mul a b := ⟨a.1 * b.1, BinaryLanguage.mul_mem_closure_singleton_one a.2 b.2⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)

/-- The cyclic submagma $\langle \varepsilon \rangle$ of `BinaryLanguage` is a right semiringoid
under $\oplus$ and concatenation. -/
scoped instance BinaryLanguage.instIsRightAddSemiringoidClosureSingletonOne :
    IsRightAddSemiringoid
      (AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage)) where
  add_mul a b c := Subtype.ext (BinaryLanguage.add_mul a.1 b.1 c.1)

namespace PlanarBinaryTree
/-- Semiringoid anti-isomorphism $\mathbb{M} \simeq \langle \varepsilon \rangle^{\mathrm{op}}$
between the cyclic free magma `(CyclicFreeAddMagma, +, *, 1)` and the cyclic language submagma
$\langle \varepsilon \rangle \subset \mathbf{Lan}$. -/
noncomputable def cyclicFreeSemiringoidAntiEquivClosureOne :
    AddSemiringoidEquiv CyclicFreeAddMagma
      (AddSubsemigroup.closure ({(1 : BinaryLanguage)} : Set BinaryLanguage))ᵐᵒᵖ :=
  AddSemiringoidEquiv.mkAnti cyclicFreeAddEquivClosureOne.toEquiv
    (map_add cyclicFreeAddEquivClosureOne)
    (fun x y ↦ Subtype.ext (coe_cyclicFreeAddEquivClosureOne_mul x y))

@[simp, grind =] theorem unop_cyclicFreeSemiringoidAntiEquivClosureOne_apply
    (x : CyclicFreeAddMagma) :
    (cyclicFreeSemiringoidAntiEquivClosureOne x).unop = cyclicFreeAddEquivClosureOne x := rfl

/-- Concrete tree identity for Example 3.4 (`equi.tex:291`): $\Phi((1+1)+(1+(1+1)))$ equals the
5-leaf planar binary tree joined by root sums of `oneVertex`. -/
theorem ofCyclic_primerExemple :
    ofCyclic ((CyclicFreeAddMagma.gen + CyclicFreeAddMagma.gen) +
      (CyclicFreeAddMagma.gen + (CyclicFreeAddMagma.gen + CyclicFreeAddMagma.gen))) =
      (oneVertex + oneVertex) + (oneVertex + (oneVertex + oneVertex)) := by
  simp only [ofCyclic_add, ofCyclic_gen]

/-- Concrete tree substitution product identity for Example 3.8 (`equi.tex:370`): hanging
$\Phi(1+1)$ at each leaf of $\Phi(1+(1+1))$ gives $\Phi((1+1)+((1+1)+(1+1)))$. -/
theorem substProd_two_rightComb_three :
    substProd (ofCyclic CyclicFreeAddMagma.two) (ofCyclic (CyclicFreeAddMagma.rightComb 3)) =
      ofCyclic (CyclicFreeAddMagma.two +
        (CyclicFreeAddMagma.two + CyclicFreeAddMagma.two)) := by
  have h3 : CyclicFreeAddMagma.rightComb 3 =
      CyclicFreeAddMagma.gen + (CyclicFreeAddMagma.gen + CyclicFreeAddMagma.gen) := by
    rw [show (3 : ℕ+) = (2 : ℕ+) + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
      show (2 : ℕ+) = (1 : ℕ+) + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
      CyclicFreeAddMagma.rightComb_one]
  rw [← ofCyclic_mul, h3]
  simp only [IsLeftAddSemiringoid.mul_add, CyclicFreeAddMagma.mul_gen]
end PlanarBinaryTree

end Papers.arxiv_2407_17698

