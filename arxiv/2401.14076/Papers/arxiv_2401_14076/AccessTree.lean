module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2401_14076.ScaledRLWE
import CslibFrontier.Foundations.Algebra.Negacyclic

/-!
# Section 3.2: Access Trees, Threshold Sharing (`Share`), and Recovery (`Combain`)

Formalizes Section 3.2 of Shida Shamsazad, *Quantum Resistant Ciphertext-Policy Attribute-Based
Encryption Scheme with Flexible Access Structure* (`arXiv:2401.14076`, `paper.md:70-125`),
bridging access-tree satisfaction to `Cslib.Crypto.Protocols.SecretSharing.AccessStructure` and
bottom-up Lagrange recovery over `R_q = ℤ_q[X] / (X^n + 1)` to
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`.

## Main definitions

* `Papers.arxiv_2401_14076.AccessTree`: threshold access trees with attribute-labeled leaves.
* `Papers.arxiv_2401_14076.AccessTree.satisfies` and
  `Papers.arxiv_2401_14076.AccessTree.evalSat`: satisfaction predicate `F_T(Att) ∈ {0, 1}`.
* `Papers.arxiv_2401_14076.AccessTree.toAccessStructure`: monotone `AccessStructure` induced by
  an access tree.
* `Papers.arxiv_2401_14076.AccessTree.IsWellFormed` and
  `Papers.arxiv_2401_14076.AccessTree.HasDistinctLeaves`: threshold-range (`1 ≤ k_v ≤ |ch_v| < q`)
  and distinct-leaf-attribute predicates.
* `Papers.arxiv_2401_14076.TreeRandomness`, `Papers.arxiv_2401_14076.shareMap`, and
  `Papers.arxiv_2401_14076.sampleTreeRandomness` (with equation lemmas
  `sampleTreeRandomness_leaf`, `sampleTreeRandomness_node`, `sampleChildren_nil`,
  `sampleChildren_cons`): top-down polynomial secret sharing `Share(T, q, r)` over `R_q`
  (Eq. (2)–(3)).
* `Papers.arxiv_2401_14076.combine`: bottom-up Lagrange interpolation recovery
  `Combain(T, q, {q_v}_{v ∈ S})` over `R_q` (Eq. (4)–(5)).
* `Papers.arxiv_2401_14076.paperLagrangeWeight`: literal formula printed in `paper.md:121`.

## Main results

* `Papers.arxiv_2401_14076.AccessTree.satisfies_mono`: monotonicity of access-tree satisfaction.
* `Papers.arxiv_2401_14076.shareMap_add_const`: exact affine-shift identity
  `shareMap T r rand a = r + shareMap T 0 rand a` for every leaf attribute `a` (used in the
  second Ring-LWE hybrid of Theorem 5).
* `Papers.arxiv_2401_14076.combine_add`, `Papers.arxiv_2401_14076.combine_mul_const`:
  `R_q`-linearity of `combine` (matching Eq. (14)).
* `Papers.arxiv_2401_14076.combine_shareMap_eq`: exact secret recovery
  `combine T S (shareMap T r rand) = r` for every prime `q`, well-formed distinct-leaf tree `T`,
  and satisfying attribute set `S`.
* `Papers.arxiv_2401_14076.paperLagrangeWeight_counterexample`: counterexample showing the
  index-swapped Lagrange formula printed in `paper.md:121` fails on `q = 5`, `S = {1, 2}`,
  `P(y) = y`, alongside the repaired recovery theorem.
* `Papers.arxiv_2401_14076.accessTree_nonvacuous`: non-degenerate 2-level threshold tree witness.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

/-- A threshold access tree (`paper.md:72-79`): leaves carry attributes in `Attr` (with implicit
threshold `1`), and inner nodes carry a threshold value `k_v` and an ordered list of children. -/
inductive AccessTree (Attr : Type*) where
  /-- A leaf node associated with an attribute `attr`. -/
  | leaf (attr : Attr)
  /-- An inner node with threshold `threshold` and ordered child subtrees `children`. -/
  | node (threshold : ℕ) (children : List (AccessTree Attr))

namespace AccessTree

private theorem sizeOf_get_lt {Attr : Type*} (k : ℕ) (cs : List (AccessTree Attr))
    (i : Fin cs.length) :
    sizeOf (cs.get i) < sizeOf (AccessTree.node k cs) := by
  have h1 : sizeOf (cs.get i) < sizeOf cs := List.sizeOf_lt_of_mem (List.get_mem cs i)
  have h2 : sizeOf cs < sizeOf (AccessTree.node k cs) := by simp
  omega

/-- Computable Boolean evaluation `F_T(att) ∈ {0, 1}` of an access tree (`paper.md:74-79`). -/
def evalSat {Attr : Type*} [DecidableEq Attr] : AccessTree Attr → Finset Attr → Bool
  | .leaf a, att => decide (a ∈ att)
  | .node k cs, att => decide (k ≤ countSat cs att)
where
  /-- Number of children in a list satisfied by `att`. -/
  countSat : List (AccessTree Attr) → Finset Attr → ℕ
    | [], _ => 0
    | c :: rest, att => (if c.evalSat att then 1 else 0) + countSat rest att

private theorem countSat_eq_card_filter {Attr : Type*} [DecidableEq Attr]
    (cs : List (AccessTree Attr)) (att : Finset Attr) :
    evalSat.countSat cs att =
      (Finset.univ.filter fun i : Fin cs.length => (cs.get i).evalSat att = true).card := by
  induction cs with
  | nil => simp [evalSat.countSat]
  | cons c rest ih =>
    simp only [evalSat.countSat, ih]
    have hcard :
        (Finset.univ.filter fun i : Fin (c :: rest).length =>
            ((c :: rest).get i).evalSat att = true).card =
          (if c.evalSat att = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin rest.length =>
              (rest.get i).evalSat att = true).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Fin.sum_univ_succ (fun i : Fin (rest.length + 1) =>
        if ((c :: rest).get i).evalSat att = true then 1 else 0)
    exact hcard.symm

/-- Propositional satisfaction predicate `F_T(att) = 1` (`paper.md:74-79`): a leaf is satisfied
iff its attribute lies in `att`, and an inner node with threshold `k` is satisfied iff at least
`k` of its children are satisfied. -/
def satisfies {Attr : Type*} : AccessTree Attr → Finset Attr → Prop
  | .leaf a, att => a ∈ att
  | .node k cs, att =>
      ∃ S : Finset (Fin cs.length), S.card = k ∧ ∀ i ∈ S, (cs.get i).satisfies att
termination_by T => T
decreasing_by
  exact sizeOf_get_lt k cs i

/-- A leaf access tree is satisfied iff its attribute belongs to `att`. -/
@[simp]
theorem satisfies_leaf {Attr : Type*} (a : Attr) (att : Finset Attr) :
    (AccessTree.leaf a).satisfies att ↔ a ∈ att := by
  simp [satisfies]

/-- An inner threshold node is satisfied iff at least `k` of its children are satisfied. -/
theorem satisfies_node {Attr : Type*} (k : ℕ) (cs : List (AccessTree Attr)) (att : Finset Attr) :
    (AccessTree.node k cs).satisfies att ↔
      ∃ S : Finset (Fin cs.length), S.card = k ∧ ∀ i ∈ S, (cs.get i).satisfies att := by
  simp [satisfies]

/-- `evalSat T att = true` characterizes `T.satisfies att`. -/
theorem evalSat_eq_true_iff {Attr : Type*} [DecidableEq Attr]
    (T : AccessTree Attr) (att : Finset Attr) :
    T.evalSat att = true ↔ T.satisfies att := by
  match T with
  | .leaf a => simp [evalSat]
  | .node k cs =>
    have hih : ∀ i : Fin cs.length, (cs.get i).evalSat att = true ↔ (cs.get i).satisfies att :=
      fun i => evalSat_eq_true_iff (cs.get i) att
    simp only [evalSat, satisfies, decide_eq_true_eq, countSat_eq_card_filter]
    constructor
    · intro hle
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
      refine ⟨S, hScard, fun i hi => (hih i).mp ?_⟩
      exact (Finset.mem_filter.mp (hSsub hi)).2
    · rintro ⟨S, hScard, hSsat⟩
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin cs.length => (cs.get i).evalSat att = true) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hih i).mpr (hSsat i hi)⟩
      calc k = S.card := hScard.symm
        _ ≤ _ := Finset.card_le_card hsub
termination_by T
decreasing_by
  exact sizeOf_get_lt k cs i

/-- Satisfaction of an access tree is monotone with respect to attribute sets. -/
theorem satisfies_mono {Attr : Type*} (T : AccessTree Attr) : Monotone T.satisfies := by
  intro att₁ att₂ hsub hsat
  match T with
  | .leaf a =>
    simp only [satisfies] at hsat ⊢
    exact hsub hsat
  | .node k cs =>
    simp only [satisfies] at hsat ⊢
    obtain ⟨S, hScard, hSsat⟩ := hsat
    exact ⟨S, hScard, fun i hi => satisfies_mono (cs.get i) hsub (hSsat i hi)⟩
termination_by T
decreasing_by
  exact sizeOf_get_lt k cs i

/-- Every access tree defines a canonical monotone `AccessStructure` in `CslibFrontier`. -/
def toAccessStructure {Attr : Type*} (T : AccessTree Attr) : AccessStructure Attr where
  authorized := T.satisfies
  mono := T.satisfies_mono

/-- Well-formedness of an access tree over `ℤ_q`: every inner node has threshold `1 ≤ k_v ≤ |ch_v|`
and strictly fewer than `q` children so evaluation points `1, ..., |ch_v|` are distinct nonzero
elements of `ℤ_q`. -/
def IsWellFormed {Attr : Type*} (q : ℕ) : AccessTree Attr → Prop
  | .leaf _ => True
  | .node k cs =>
      1 ≤ k ∧ k ≤ cs.length ∧ cs.length < q ∧ ∀ i : Fin cs.length, (cs.get i).IsWellFormed q
termination_by T => T
decreasing_by
  exact sizeOf_get_lt k cs i

/-- Every leaf access tree is well-formed for any modulus `q`. -/
@[simp]
theorem isWellFormed_leaf {Attr : Type*} (q : ℕ) (a : Attr) :
    (AccessTree.leaf a).IsWellFormed q := by
  simp [IsWellFormed]

/-- An inner node is well-formed iff `1 ≤ k ≤ |cs| < q` and every child is well-formed. -/
theorem isWellFormed_node {Attr : Type*} (q k : ℕ) (cs : List (AccessTree Attr)) :
    (AccessTree.node k cs).IsWellFormed q ↔
      1 ≤ k ∧ k ≤ cs.length ∧ cs.length < q ∧ ∀ i : Fin cs.length, (cs.get i).IsWellFormed q := by
  simp [IsWellFormed]

/-- Computable Boolean decision procedure for `IsWellFormed q`. -/
def isWellFormedBool {Attr : Type*} (q : ℕ) : AccessTree Attr → Bool
  | .leaf _ => true
  | .node k cs => decide (1 ≤ k ∧ k ≤ cs.length ∧ cs.length < q) && allWellFormed q cs
where
  /-- Helper checking `isWellFormedBool q` on every child in a list. -/
  allWellFormed (q : ℕ) : List (AccessTree Attr) → Bool
    | [] => true
    | c :: rest => c.isWellFormedBool q && allWellFormed q rest

private theorem allWellFormed_eq_true_iff {Attr : Type*} (q : ℕ) (cs : List (AccessTree Attr)) :
    isWellFormedBool.allWellFormed q cs = true ↔
      ∀ i : Fin cs.length, (cs.get i).isWellFormedBool q = true := by
  induction cs with
  | nil => simp [isWellFormedBool.allWellFormed]
  | cons c rest ih =>
    simp only [isWellFormedBool.allWellFormed, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hc, hrest⟩ i
      exact Fin.cases hc hrest i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

/-- `isWellFormedBool q T = true` characterizes `T.IsWellFormed q`. -/
theorem isWellFormedBool_eq_true_iff {Attr : Type*} (q : ℕ) (T : AccessTree Attr) :
    T.isWellFormedBool q = true ↔ T.IsWellFormed q := by
  match T with
  | .leaf _ => simp [isWellFormedBool]
  | .node k cs =>
    simp only [isWellFormedBool, IsWellFormed, Bool.and_eq_true, decide_eq_true_eq,
      allWellFormed_eq_true_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hall⟩
      exact ⟨h1, h2, h3, fun i => (isWellFormedBool_eq_true_iff q (cs.get i)).mp (hall i)⟩
    · rintro ⟨h1, h2, h3, hall⟩
      exact ⟨⟨h1, h2, h3⟩, fun i => (isWellFormedBool_eq_true_iff q (cs.get i)).mpr (hall i)⟩
termination_by T
decreasing_by
  all_goals exact sizeOf_get_lt k cs i

/-- Ordered list of leaf attributes occurring in an access tree. -/
def leafList {Attr : Type*} : AccessTree Attr → List Attr
  | .leaf a => [a]
  | .node _ cs => concatLeaves cs
where
  /-- Helper concatenating leaf attribute lists across a list of child subtrees. -/
  concatLeaves : List (AccessTree Attr) → List Attr
    | [] => []
    | c :: rest => c.leafList ++ concatLeaves rest

/-- Finite set `L_T` of leaf attributes of an access tree. -/
def leafAttrs {Attr : Type*} [DecidableEq Attr] (T : AccessTree Attr) : Finset Attr :=
  T.leafList.toFinset

/-- Predicate stating that every leaf of `T` carries a distinct attribute (`L_T ⊆ U`, matching
Eq. (11) and Eq. (21) of `paper.md`). -/
def HasDistinctLeaves {Attr : Type*} (T : AccessTree Attr) : Prop :=
  T.leafList.Nodup

/-- The leaf list of a single-leaf tree is the singleton `[a]`. -/
@[simp]
theorem leafList_leaf {Attr : Type*} (a : Attr) : (AccessTree.leaf a).leafList = [a] := by
  rfl

/-- An attribute belongs to `T.leafAttrs` iff it occurs in `T.leafList`. -/
theorem mem_leafAttrs_iff {Attr : Type*} [DecidableEq Attr] (T : AccessTree Attr) (a : Attr) :
    a ∈ T.leafAttrs ↔ a ∈ T.leafList :=
  List.mem_toFinset

/-- Computable Boolean decision procedure for `HasDistinctLeaves`. -/
def hasDistinctLeavesBool {Attr : Type*} [DecidableEq Attr] (T : AccessTree Attr) : Bool :=
  decide T.leafList.Nodup

/-- `hasDistinctLeavesBool T = true` characterizes `T.HasDistinctLeaves`. -/
theorem hasDistinctLeavesBool_eq_true_iff {Attr : Type*} [DecidableEq Attr]
    (T : AccessTree Attr) :
    T.hasDistinctLeavesBool = true ↔ T.HasDistinctLeaves := by
  simp [hasDistinctLeavesBool, HasDistinctLeaves]

/-- The leaf attribute set of a single-leaf tree is the singleton `{a}`. -/
@[simp]
theorem leafAttrs_leaf {Attr : Type*} [DecidableEq Attr] (a : Attr) :
    (AccessTree.leaf a).leafAttrs = {a} := by
  simp [leafAttrs]

/-- Every single-leaf access tree has distinct leaves. -/
@[simp]
theorem hasDistinctLeaves_leaf {Attr : Type*} (a : Attr) :
    (AccessTree.leaf a).HasDistinctLeaves := by
  simp [HasDistinctLeaves, leafList]

/-- The leaf list of an inner node is the concatenation of its children's leaf lists. -/
theorem leafList_node {Attr : Type*} (k : ℕ) (cs : List (AccessTree Attr)) :
    (AccessTree.node k cs).leafList = cs.flatMap leafList := by
  change leafList.concatLeaves cs = cs.flatMap leafList
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [leafList.concatLeaves, ih]

/-- An inner node has distinct leaves iff the concatenated child leaf lists have no duplicates. -/
theorem hasDistinctLeaves_node {Attr : Type*} (k : ℕ) (cs : List (AccessTree Attr)) :
    (AccessTree.node k cs).HasDistinctLeaves ↔ (cs.flatMap leafList).Nodup := by
  simp [HasDistinctLeaves, leafList_node]

private theorem mem_concatLeaves_iff {Attr : Type*} (cs : List (AccessTree Attr)) (a : Attr) :
    a ∈ leafList.concatLeaves cs ↔ ∃ i : Fin cs.length, a ∈ (cs.get i).leafList := by
  induction cs with
  | nil => simp [leafList.concatLeaves]
  | cons c rest ih =>
    simp only [leafList.concatLeaves, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      exact Fin.cases Or.inl (fun j hj => Or.inr ⟨j, hj⟩) i hi

private theorem nodup_concatLeaves_iff {Attr : Type*} (cs : List (AccessTree Attr)) :
    (leafList.concatLeaves cs).Nodup ↔
      (∀ i : Fin cs.length, (cs.get i).leafList.Nodup) ∧
        ∀ i j : Fin cs.length, i ≠ j → ∀ a, a ∈ (cs.get i).leafList → a ∉ (cs.get j).leafList := by
  induction cs with
  | nil => simp [leafList.concatLeaves]
  | cons c rest ih =>
    simp only [leafList.concatLeaves, List.nodup_append, ih]
    constructor
    · rintro ⟨hc, ⟨hrest, hdisj⟩, hcross⟩
      refine ⟨fun i => Fin.cases hc hrest i, fun i j hij a ha => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i hij ha
      · intro hj ha0
        refine Fin.cases (fun h0 => (h0 rfl).elim) (fun j' _ haj => ?_) j hj
        exact hcross a ha0 a ((mem_concatLeaves_iff rest a).mpr ⟨j', haj⟩) rfl
      · intro hj hai
        refine Fin.cases (fun _ ha0 => ?_) (fun j' hij' => ?_) j hj
        · exact hcross a ha0 a ((mem_concatLeaves_iff rest a).mpr ⟨i', hai⟩) rfl
        · exact hdisj i' j' (fun h => hij' (congrArg Fin.succ h)) a hai
    · rintro ⟨hall, hdisj⟩
      refine ⟨hall 0, ⟨fun i => hall i.succ, fun i j hij a ha =>
        hdisj i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) a ha⟩, ?_⟩
      intro a ha0 b hb hab
      subst hab
      obtain ⟨j, haj⟩ := (mem_concatLeaves_iff rest a).mp hb
      exact hdisj 0 j.succ (Fin.succ_ne_zero j).symm a ha0 haj

/-- For an inner node with distinct leaves, every child subtree also has distinct leaves. -/
theorem hasDistinctLeaves_child {Attr : Type*} {k : ℕ} {cs : List (AccessTree Attr)}
    (h : (AccessTree.node k cs).HasDistinctLeaves) (i : Fin cs.length) :
    (cs.get i).HasDistinctLeaves :=
  ((nodup_concatLeaves_iff cs).mp h).1 i

/-- For an inner node with distinct leaves, distinct children have disjoint leaf attribute sets. -/
theorem disjoint_leafList_of_hasDistinctLeaves {Attr : Type*} {k : ℕ}
    {cs : List (AccessTree Attr)} (h : (AccessTree.node k cs).HasDistinctLeaves)
    {i j : Fin cs.length} (hij : i ≠ j) {a : Attr} (ha : a ∈ (cs.get i).leafList) :
    a ∉ (cs.get j).leafList :=
  ((nodup_concatLeaves_iff cs).mp h).2 i j hij a ha

/-- Structural induction principle for `AccessTree` with induction hypotheses over children. -/
@[elab_as_elim]
theorem recOn' {Attr : Type*} {motive : AccessTree Attr → Prop}
    (T : AccessTree Attr)
    (leaf : ∀ a : Attr, motive (.leaf a))
    (node : ∀ (k : ℕ) (cs : List (AccessTree Attr)),
      (∀ c ∈ cs, motive c) → motive (.node k cs)) :
    motive T := by
  match T with
  | .leaf a => exact leaf a
  | .node k cs =>
    refine node k cs fun c hc => ?_
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact recOn' (cs.get i) leaf node
termination_by T
decreasing_by
  exact sizeOf_get_lt k cs i

/-- `T.HasDistinctLeaves` means `T.leafList` has no duplicates. -/
theorem hasDistinctLeaves_iff {Attr : Type*} (T : AccessTree Attr) :
    T.HasDistinctLeaves ↔ T.leafList.Nodup :=
  Iff.rfl

/-- Boolean satisfaction of a leaf checks membership in `att`. -/
@[simp]
theorem evalSat_leaf {Attr : Type*} [DecidableEq Attr] (a : Attr) (att : Finset Attr) :
    (AccessTree.leaf a).evalSat att = decide (a ∈ att) := by
  rfl

/-- Boolean satisfaction of an inner node checks if at least `k` children evaluate to `true`. -/
theorem evalSat_node_count {Attr : Type*} [DecidableEq Attr] (k : ℕ)
    (cs : List (AccessTree Attr)) (att : Finset Attr) :
    (AccessTree.node k cs).evalSat att =
      decide (k ≤ (cs.map (·.evalSat att)).count true) := by
  simp only [evalSat]
  congr 2
  induction cs with
  | nil => simp [evalSat.countSat]
  | cons c rest ih =>
    simp only [evalSat.countSat, List.map_cons, List.count_cons, ih]
    cases c.evalSat att <;> simp [Nat.add_comm]

end AccessTree

/-- Higher-order polynomial sharing randomness for an access tree `T` over a ring `R`: each leaf
needs no randomness, and each inner node with threshold `k` stores `k - 1` random higher-degree
coefficients together with randomness for each child subtree (`paper.md:87-91`). -/
inductive TreeRandomness {Attr : Type*} (R : Type*) : AccessTree Attr → Type _ where
  /-- Leaves carry degree-`0` polynomials and require no extra randomness. -/
  | leaf (a : Attr) : TreeRandomness R (.leaf a)
  /-- Inner nodes store `k - 1` random higher-order coefficients and child randomness. -/
  | node {k : ℕ} {cs : List (AccessTree Attr)}
      (tail : Fin (k - 1) → R)
      (children : (i : Fin cs.length) → TreeRandomness R (cs.get i)) :
      TreeRandomness R (.node k cs)

/-- Evaluate the degree-`(k - 1)` sharing polynomial `q_v(y) = r + ∑_{j=1}^{k-1} α_j y^j`
over `R_q` at `x : ZMod q` (`paper.md:89-90`). -/
def evalSharePoly {n q k : ℕ} (r : Rq n q) (tail : Fin (k - 1) → Rq n q) (x : ZMod q) :
    Rq n q :=
  r + ∑ j : Fin (k - 1), (x ^ (j.val + 1)) • tail j

/-- Equation lemma exposing the definition of `evalSharePoly`. -/
theorem evalSharePoly_eq {n q k : ℕ} (r : Rq n q) (tail : Fin (k - 1) → Rq n q) (x : ZMod q) :
    evalSharePoly r tail x = r + ∑ j : Fin (k - 1), (x ^ (j.val + 1)) • tail j := by
  rfl

/-- Shifting the constant term of `evalSharePoly` shifts its value by the same constant. -/
theorem evalSharePoly_add_const {n q k : ℕ} (r : Rq n q) (tail : Fin (k - 1) → Rq n q)
    (x : ZMod q) :
    evalSharePoly r tail x = r + evalSharePoly 0 tail x := by
  simp only [evalSharePoly, zero_add]

/-- Each coordinate `c : Fin n` of `evalSharePoly r tail x` equals the evaluation of the
corresponding `Cslib` Shamir sharing polynomial over `ZMod q`. -/
theorem coeffs_evalSharePoly_eq_shamir {n q k : ℕ} [Fact q.Prime]
    (r : Rq n q) (tail : Fin (k - 1) → Rq n q) (x : ZMod q) (c : Fin n) :
    (evalSharePoly r tail x).coeffs c =
      (Shamir.Polynomial.sharingPolynomial (r.coeffs c)
        (Shamir.Polynomial.tailPolynomial (k - 1) (fun j => (tail j).coeffs c))).eval x := by
  let tPoly := Shamir.Polynomial.tailPolynomial (k - 1) (fun j => (tail j).coeffs c)
  have ht_eval : tPoly.eval x = ∑ j : Fin (k - 1), (tail j).coeffs c * x ^ j.val := by
    by_cases h0 : tPoly = 0
    · rw [h0, _root_.Polynomial.eval_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcoeff : (tail j).coeffs c = 0 := by
        rw [← Shamir.Polynomial.tailPolynomial_coeff (k - 1) (fun j => (tail j).coeffs c) j]
        change tPoly.coeff j = 0
        rw [h0, _root_.Polynomial.coeff_zero]
      simp [hcoeff]
    · have hnat : tPoly.natDegree < k - 1 := by
        have hlt := Shamir.Polynomial.tailPolynomial_degree_lt (k - 1) (fun j => (tail j).coeffs c)
        exact (_root_.Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt
      rw [_root_.Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Shamir.Polynomial.tailPolynomial_coeff]
  simp only [evalSharePoly, Negacyclic.coeffs_add, Negacyclic.coeffs_sum, Negacyclic.coeffs_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Shamir.Polynomial.sharingPolynomial_eval]
  rw [show (Shamir.Polynomial.tailPolynomial (k - 1) (fun j => (tail j).coeffs c)).eval x =
    tPoly.eval x from rfl, ht_eval, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']
  ring

/-- Top-down secret sharing `Share(T, q, r)` (`paper.md:81-98`, Eq. (2)–(3)), producing a map
assigning each leaf attribute `a ∈ L_T` its leaf share `q_a(0) ∈ R_q` (and `0` outside `L_T`). -/
def shareMap {Attr : Type*} [DecidableEq Attr] {n q : ℕ} :
    (T : AccessTree Attr) → Rq n q → TreeRandomness (Rq n q) T → Attr → Rq n q
  | .leaf a, r, .leaf _, x => if x = a then r else 0
  | .node _ cs, r, .node tail ch, x =>
      ∑ i : Fin cs.length,
        shareMap (cs.get i) (evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q)) (ch i) x

/-- Sharing a secret on a single-leaf tree assigns `r` to that leaf's attribute and `0`
elsewhere. -/
@[simp]
theorem shareMap_leaf {Attr : Type*} [DecidableEq Attr] {n q : ℕ} (a x : Attr) (r : Rq n q) :
    shareMap (.leaf a) r (.leaf a) x = if x = a then r else 0 := by
  rfl

/-- Sharing a secret on an inner node sums the recursively shared child secrets evaluated at
`i + 1 : ZMod q`. -/
theorem shareMap_node {Attr : Type*} [DecidableEq Attr] {n q k : ℕ}
    (cs : List (AccessTree Attr)) (r : Rq n q) (tail : Fin (k - 1) → Rq n q)
    (ch : (i : Fin cs.length) → TreeRandomness (Rq n q) (cs.get i)) (x : Attr) :
    shareMap (.node k cs) r (.node tail ch) x =
      ∑ i : Fin cs.length,
        shareMap (cs.get i) (evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q)) (ch i) x := by
  rfl

/-- `shareMap` returns `0` for any attribute not appearing among the leaves of `T`. -/
theorem shareMap_eq_zero_of_not_mem {Attr : Type*} [DecidableEq Attr] {n q : ℕ}
    (T : AccessTree Attr) (r : Rq n q) (rand : TreeRandomness (Rq n q) T) {x : Attr}
    (hx : x ∉ T.leafList) :
    shareMap T r rand x = 0 := by
  match T, rand with
  | .leaf a, .leaf _ =>
    have hne : x ≠ a := by simpa [AccessTree.leafList] using hx
    simp [hne]
  | .node k cs, .node tail ch =>
    simp only [shareMap]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hxi : x ∉ (cs.get i).leafList := fun hmem =>
      hx ((AccessTree.mem_concatLeaves_iff cs x).mpr ⟨i, hmem⟩)
    exact shareMap_eq_zero_of_not_mem (cs.get i) _ (ch i) hxi

/-- On a distinct-leaf inner node, `shareMap` restricted to the leaves of child `i` equals
`shareMap` of child `i` on its delegated secret `q_v(i + 1)`. -/
theorem shareMap_node_eq_child {Attr : Type*} [DecidableEq Attr] {n q k : ℕ}
    {cs : List (AccessTree Attr)}
    (hdist : (AccessTree.node k cs).HasDistinctLeaves)
    (r : Rq n q) (tail : Fin (k - 1) → Rq n q)
    (ch : (i : Fin cs.length) → TreeRandomness (Rq n q) (cs.get i))
    (i : Fin cs.length) {x : Attr} (hx : x ∈ (cs.get i).leafList) :
    shareMap (.node k cs) r (.node tail ch) x =
      shareMap (cs.get i) (evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q)) (ch i) x := by
  simp only [shareMap]
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)
  exact shareMap_eq_zero_of_not_mem (cs.get j) _ (ch j)
    (AccessTree.disjoint_leafList_of_hasDistinctLeaves hdist hji.symm hx)

/-- **Affine-shift identity for access-tree sharing**: for any tree `T` with distinct leaves,
any secret `r ∈ R_q`, any sharing randomness `rand`, and any leaf attribute `x ∈ L_T`,
`shareMap T r rand x = r + shareMap T 0 rand x`. This identity drives the second Ring-LWE
hybrid in Theorem 5. -/
theorem shareMap_add_const {Attr : Type*} [DecidableEq Attr] {n q : ℕ}
    (T : AccessTree Attr) (hdist : T.HasDistinctLeaves)
    (r : Rq n q) (rand : TreeRandomness (Rq n q) T) {x : Attr}
    (hx : x ∈ T.leafList) :
    shareMap T r rand x = r + shareMap T 0 rand x := by
  match T, rand with
  | .leaf a, .leaf _ =>
    have hxa : x = a := by simpa [AccessTree.leafList] using hx
    subst hxa
    simp
  | .node k cs, .node tail ch =>
    obtain ⟨i, hxi⟩ := (AccessTree.mem_concatLeaves_iff cs x).mp hx
    rw [shareMap_node_eq_child hdist r tail ch i hxi,
      shareMap_node_eq_child hdist 0 tail ch i hxi,
      evalSharePoly_add_const r tail ((i.val + 1 : ℕ) : ZMod q)]
    have hdist_i := AccessTree.hasDistinctLeaves_child hdist i
    rw [shareMap_add_const (cs.get i) hdist_i _ (ch i) hxi,
      shareMap_add_const (cs.get i) hdist_i (evalSharePoly 0 tail ((i.val + 1 : ℕ) : ZMod q))
        (ch i) hxi,
      add_assoc]

/-- Canonical deterministic selection of `k` satisfied child indices for an inner node. -/
def selectChildren {Attr : Type*} [DecidableEq Attr] (k : ℕ)
    (cs : List (AccessTree Attr)) (S : Finset Attr) : Finset (Fin cs.length) :=
  (((List.finRange cs.length).filter fun i => (cs.get i).evalSat S).take k).toFinset

private theorem selectChildren_spec {Attr : Type*} [DecidableEq Attr] {k : ℕ}
    {cs : List (AccessTree Attr)} {S : Finset Attr}
    (hsat : (AccessTree.node k cs).satisfies S) :
    (selectChildren k cs S).card = k ∧
      ∀ i ∈ selectChildren k cs S, (cs.get i).satisfies S := by
  let filt := (List.finRange cs.length).filter fun i => (cs.get i).evalSat S
  have hnodup : filt.Nodup := (List.nodup_finRange cs.length).filter _
  have hnodup_take : (filt.take k).Nodup := hnodup.take
  have hlen : k ≤ filt.length := by
    have hsat_bool := (AccessTree.evalSat_eq_true_iff (.node k cs) S).mpr hsat
    simp only [AccessTree.evalSat, decide_eq_true_eq,
      AccessTree.countSat_eq_card_filter] at hsat_bool
    have hcard_filt : filt.toFinset.card = filt.length := List.toFinset_card_of_nodup hnodup
    have hfinset : filt.toFinset =
        Finset.univ.filter (fun i : Fin cs.length => (cs.get i).evalSat S = true) := by
      ext i
      simp [filt]
    rw [← hcard_filt, hfinset]
    exact hsat_bool
  constructor
  · rw [selectChildren, List.toFinset_card_of_nodup hnodup_take, List.length_take, min_eq_left hlen]
  · intro i hi
    have hmem : i ∈ filt := List.mem_of_mem_take (List.mem_toFinset.mp hi)
    have hbool : (cs.get i).evalSat S = true := (List.mem_filter.mp hmem).2
    exact (AccessTree.evalSat_eq_true_iff (cs.get i) S).mp hbool

/-- Standard Lagrange interpolation weight at `0` for child indices `J ⊆ Fin m` evaluated at
points `i + 1 ∈ ℤ_q` (using `Cslib`'s `Shamir.Polynomial.lagrangeWeightAtZero`). -/
noncomputable def lagrangeCoeffAtZero {q m : ℕ} [Fact q.Prime]
    (J : Finset (Fin m)) (i : J) : ZMod q :=
  Shamir.Polynomial.lagrangeWeightAtZero (fun j : J => ((j.1.val + 1 : ℕ) : ZMod q)) i

/-- Bottom-up secret recovery algorithm `Combain(T, q, vals)` (`paper.md:100-124`, Eq. (4)–(5))
using the standard Lagrange weights `lagrangeCoeffAtZero` at `0`. -/
noncomputable def combine {Attr : Type*} [DecidableEq Attr] {n q : ℕ} [Fact q.Prime] :
    AccessTree Attr → Finset Attr → (Attr → Rq n q) → Rq n q
  | .leaf a, _, vals => vals a
  | .node k cs, S, vals =>
      let J := selectChildren k cs S
      ∑ i : J, lagrangeCoeffAtZero (q := q) J i • combine (cs.get i.1) S vals
termination_by T => T
decreasing_by
  exact AccessTree.sizeOf_get_lt k cs i.1

/-- On a single-leaf tree, `combine` returns the value at that leaf's attribute. -/
@[simp]
theorem combine_leaf {Attr : Type*} [DecidableEq Attr] {n q : ℕ} [Fact q.Prime]
    (a : Attr) (S : Finset Attr) (vals : Attr → Rq n q) :
    combine (.leaf a) S vals = vals a := by
  simp [combine]

/-- `combine` depends only on the values assigned to leaf attributes of `T`. -/
theorem combine_congr {Attr : Type*} [DecidableEq Attr] {n q : ℕ} [Fact q.Prime]
    (T : AccessTree Attr) (S : Finset Attr) (f g : Attr → Rq n q)
    (hfg : ∀ x ∈ T.leafList, f x = g x) :
    combine T S f = combine T S g := by
  match T with
  | .leaf a =>
    simp only [combine]
    exact hfg a (by simp [AccessTree.leafList])
  | .node k cs =>
    simp only [combine]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact combine_congr (cs.get j.1) S f g fun x hx =>
      hfg x ((AccessTree.mem_concatLeaves_iff cs x).mpr ⟨j.1, hx⟩)
termination_by T
decreasing_by
  exact AccessTree.sizeOf_get_lt k cs j.1

/-- `combine` is additive in the leaf values (matching Eq. (14) of `paper.md`). -/
theorem combine_add {Attr : Type*} [DecidableEq Attr] {n q : ℕ} [Fact q.Prime]
    (T : AccessTree Attr) (S : Finset Attr) (vals₁ vals₂ : Attr → Rq n q) :
    combine T S (fun a => vals₁ a + vals₂ a) = combine T S vals₁ + combine T S vals₂ := by
  match T with
  | .leaf a => simp
  | .node k cs =>
    simp only [combine]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [combine_add (cs.get i.1) S vals₁ vals₂, smul_add]
termination_by T
decreasing_by
  exact AccessTree.sizeOf_get_lt k cs i.1

/-- `combine` commutes with multiplication by a constant polynomial `c ∈ R_q` (matching
Eq. (14): `Combain(T, q, {r_i * (u * s)}) = r * (u * s)`). -/
theorem combine_mul_const {Attr : Type*} [DecidableEq Attr] {n q : ℕ} [Fact q.Prime]
    (T : AccessTree Attr) (S : Finset Attr) (c : Rq n q) (vals : Attr → Rq n q) :
    combine T S (fun a => vals a * c) = combine T S vals * c := by
  match T with
  | .leaf a => simp
  | .node k cs =>
    simp only [combine, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [combine_mul_const (cs.get i.1) S c vals, smul_mul_assoc]
termination_by T
decreasing_by
  exact AccessTree.sizeOf_get_lt k cs i.1

/-- **Section 3.2 Recovery Theorem (`paper.md:100-124`, Eq. (4)–(5))**: for any prime `q`, any
well-formed access tree `T` with distinct leaf attributes, any satisfying attribute set `S`,
any secret `r ∈ R_q`, and any sharing randomness `rand`, `combine T S (shareMap T r rand) = r`. -/
theorem combine_shareMap_eq {Attr : Type*} [DecidableEq Attr] {n q : ℕ} [Fact q.Prime]
    (T : AccessTree Attr) (hwf : T.IsWellFormed q) (hdist : T.HasDistinctLeaves)
    (S : Finset Attr) (hsat : T.satisfies S)
    (r : Rq n q) (rand : TreeRandomness (Rq n q) T) :
    combine T S (shareMap T r rand) = r := by
  match T, rand with
  | .leaf a, .leaf _ =>
    simp
  | .node k cs, .node tail ch =>
    simp only [AccessTree.IsWellFormed] at hwf
    obtain ⟨hk1, _, hlenq, hwf_ch⟩ := hwf
    obtain ⟨hJcard, hJsat⟩ := selectChildren_spec hsat
    let J := selectChildren k cs S
    have hchild : ∀ i : J,
        combine (cs.get i.1) S (shareMap (.node k cs) r (.node tail ch)) =
          evalSharePoly r tail ((i.1.val + 1 : ℕ) : ZMod q) := by
      intro i
      have hagree : ∀ x ∈ (cs.get i.1).leafList,
          shareMap (.node k cs) r (.node tail ch) x =
            shareMap (cs.get i.1) (evalSharePoly r tail ((i.1.val + 1 : ℕ) : ZMod q)) (ch i.1) x :=
        fun x hx => shareMap_node_eq_child hdist r tail ch i.1 hx
      rw [combine_congr (cs.get i.1) S _ _ hagree]
      exact combine_shareMap_eq (cs.get i.1) (hwf_ch i.1)
        (AccessTree.hasDistinctLeaves_child hdist i.1) S (hJsat i.1 i.2) _ (ch i.1)
    apply Negacyclic.ext
    funext c
    simp only [combine, Negacyclic.coeffs_sum, Negacyclic.coeffs_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [hchild, coeffs_evalSharePoly_eq_shamir]
    let x : J → ZMod q := fun j => ((j.1.val + 1 : ℕ) : ZMod q)
    have hinj : Function.Injective x := by
      intro a b hab
      have ha : a.1.val + 1 < q := by omega
      have hb : b.1.val + 1 < q := by omega
      have hval : a.1.val + 1 = b.1.val + 1 := by
        have h1 : ((a.1.val + 1 : ℕ) : ZMod q).val = ((b.1.val + 1 : ℕ) : ZMod q).val :=
          congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
      exact Subtype.ext (Fin.ext (by omega))
    have hdeg :
        (Shamir.Polynomial.sharingPolynomial (r.coeffs c)
          (Shamir.Polynomial.tailPolynomial (k - 1) (fun j => (tail j).coeffs c))).degree <
          (Fintype.card J : WithBot ℕ) := by
      have hcardJ : Fintype.card J = k := by simpa [Fintype.card_coe] using hJcard
      rw [hcardJ]
      have hlt := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ
        (r.coeffs c) (k - 1) (fun j => (tail j).coeffs c)
      have hk_eq : ((k - 1 : ℕ) : WithBot ℕ) + 1 = (k : WithBot ℕ) := by
        exact_mod_cast Nat.sub_add_cancel hk1
      rwa [hk_eq] at hlt
    have hrec := Shamir.Polynomial.reconstruct_sharingPolynomial_eq_secret
      (F := ZMod q) (x := x) hinj hdeg
    rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hrec
    simpa only [lagrangeCoeffAtZero, x, mul_comm] using hrec
termination_by T
decreasing_by
  exact AccessTree.sizeOf_get_lt k cs i.1

mutual
  /-- Sampling uniform `TreeRandomness` for an access tree `T` in `ProbComp`. -/
  noncomputable def sampleTreeRandomness {Attr : Type} {n q : ℕ} [NeZero q] :
      (T : AccessTree Attr) → ProbComp (TreeRandomness (Rq n q) T)
    | .leaf a => pure (.leaf a)
    | .node k cs => do
        let tail ← ProbComp.uniform (Fin (k - 1) → Rq n q)
        let ch ← sampleTreeChildren cs
        return .node tail ch

  /-- Helper sampling randomness independently for each child subtree in a list. -/
  noncomputable def sampleTreeChildren {Attr : Type} {n q : ℕ} [NeZero q] :
      (cs : List (AccessTree Attr)) →
        ProbComp ((i : Fin cs.length) → TreeRandomness (Rq n q) (cs.get i))
    | [] => pure fun i => Fin.elim0 i
    | c :: rest => do
        let rHead ← sampleTreeRandomness c
        let rTail ← sampleTreeChildren rest
        return fun i => Fin.cases rHead rTail i
end

/-- Sampling `TreeRandomness` for a leaf returns `pure (.leaf a)`. -/
theorem sampleTreeRandomness_leaf {Attr : Type} {n q : ℕ} [NeZero q] (a : Attr) :
    sampleTreeRandomness (n := n) (q := q) (.leaf a) = pure (.leaf a) := by
  rfl

/-- Sampling `TreeRandomness` for an inner node draws `tail` uniformly and samples child
randomness. -/
theorem sampleTreeRandomness_node {Attr : Type} {n q : ℕ} [NeZero q]
    (k : ℕ) (cs : List (AccessTree Attr)) :
    sampleTreeRandomness (n := n) (q := q) (.node k cs) = do
      let tail ← ProbComp.uniform (Fin (k - 1) → Rq n q)
      let ch ← sampleTreeChildren cs
      return .node tail ch := by
  rfl

/-- Sampling child `TreeRandomness` over an empty child list returns `pure Fin.elim0`. -/
theorem sampleChildren_nil {Attr : Type} {n q : ℕ} [NeZero q] :
    sampleTreeChildren (Attr := Attr) (n := n) (q := q) [] =
      pure (fun i => Fin.elim0 i) := by
  rfl

/-- Sampling child `TreeRandomness` over `c :: rest` samples the head then the tail. -/
theorem sampleChildren_cons {Attr : Type} {n q : ℕ} [NeZero q]
    (c : AccessTree Attr) (rest : List (AccessTree Attr)) :
    sampleTreeChildren (n := n) (q := q) (c :: rest) = do
      let rHead ← sampleTreeRandomness c
      let rTail ← sampleTreeChildren rest
      return fun i => Fin.cases rHead rTail i := by
  rfl

/-- Literal Lagrange weight formula printed in `paper.md:121`:
`∏_{t ≠ j} (-x_j) / (x_t - x_j)` (which swaps the indices in the numerator relative to the
standard Lagrange basis weight at `0`, `∏_{t ≠ j} (-x_t) / (x_j - x_t)`). -/
noncomputable def paperLagrangeWeight {q : ℕ} [Fact q.Prime]
    (S : Finset (ZMod q)) (j : ZMod q) : ZMod q :=
  ∏ t ∈ S.erase j, (-j) / (t - j)

/-- **Section 3.2 Equation (5) Counterexample (`paper.md:121`, Eq. (5))**: over `ℤ_5` with
evaluation points `S = {1, 2}` and linear polynomial `P(y) = y` (`P(0) = 0, P(1) = 1, P(2) = 2`),
the literal formula `paperLagrangeWeight` printed in `paper.md:121` evaluates to `3 ≠ 0 = P(0)`,
whereas the standard Lagrange weight at `0` recovers `P(0) = 0`. -/
theorem paperLagrangeWeight_counterexample :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let S : Finset (ZMod 5) := {1, 2}
    (∑ j ∈ S, paperLagrangeWeight S j * j) ≠ 0 := by
  have h12 : (1 : ZMod 5) ≠ 2 := by decide
  have he1 : ({1, 2} : Finset (ZMod 5)).erase 1 = {2} := by decide
  have he2 : ({1, 2} : Finset (ZMod 5)).erase 2 = {1} := by decide
  have h2sub1 : (2 : ZMod 5) - 1 = 1 := by decide
  have h1sub2 : (1 : ZMod 5) - 2 = -1 := by decide
  have hval : (-1 : ZMod 5) * 1 + 2 * 2 = 3 := by decide
  have h3ne0 : (3 : ZMod 5) ≠ 0 := by decide
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Finset.sum_pair h12]
  simp only [paperLagrangeWeight, he1, he2, Finset.prod_singleton, h2sub1, h1sub2, div_one,
    div_neg, neg_neg]
  rw [hval]
  exact h3ne0

/-- Non-vacuity witness for Section 3.2: a non-degenerate 2-level threshold access tree
(root 2-of-3 over a 1-of-2 OR inner node `{0, 1}` and two leaves `2, 3`) over `ℤ_7` is
well-formed, has distinct leaves, is satisfied by `{1, 2}` and not by `{0, 1}`, and satisfies
exact secret recovery `combine_shareMap_eq`. -/
theorem accessTree_nonvacuous :
    let T : AccessTree (Fin 4) :=
      .node 2 [.node 1 [.leaf 0, .leaf 1], .leaf 2, .leaf 3]
    T.IsWellFormed 7 ∧ T.HasDistinctLeaves ∧
      T.satisfies ({1, 2} : Finset (Fin 4)) ∧
      ¬ T.satisfies ({0, 1} : Finset (Fin 4)) := by
  let T : AccessTree (Fin 4) :=
    .node 2 [.node 1 [.leaf 0, .leaf 1], .leaf 2, .leaf 3]
  refine ⟨(AccessTree.isWellFormedBool_eq_true_iff 7 T).mp (by decide), ?_,
    (AccessTree.evalSat_eq_true_iff T {1, 2}).mp (by decide), ?_⟩
  · change T.leafList.Nodup
    decide
  · intro hsat
    have htrue := (AccessTree.evalSat_eq_true_iff T {0, 1}).mpr hsat
    exact Bool.false_ne_true (Eq.trans (by decide) htrue)

end Papers.arxiv_2401_14076
