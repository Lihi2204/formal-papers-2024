module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.ProofSearchDecidable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Proof-Search States, Cardinality Bounds, and Well-Founded Termination Measure

Formalizes the generation-tree depth and branching bounds (`lem:termination-label-intro`),
well-founded proof-search states (`SearchState`), state transition builders (`stepNonGen`,
`stepAddChild`, `stepAddIoa`), and the strictly decreasing termination measure
(`SearchState.measure`) for Section 5 of Lyon and van Berkel (`arXiv:2402.03148v2`) under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2402_03148.ChildKey`, `childKeySet`: Tags for generating tree edges.
- `Papers.arxiv_2402_03148.depthBound`, `branchBound`, `maxTreeVerts`, `maxIoaVerts`,
  `maxLabels`, `maxAtoms`: Explicit finite termination bounds.
- `Papers.arxiv_2402_03148.unblocked_depth_le`: Pigeonhole depth bound for unblocked vertices.
- `Papers.arxiv_2402_03148.SearchState`, `SearchState.init`, `SearchState.stepNonGen`,
  `SearchState.stepAddChild`, `SearchState.stepAddIoa`, `SearchState.measure`,
  `SearchState.label_intro_bounds`: Search states, transitions, and `lem:termination-label-intro`.

## Source correspondence
- `proofsearch_new.tex` (`lem:termination-label-intro`, `thm:termination-prove`, lines 763–811).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### `ChildKey`, Finite Bounds, and Depth Bound for Unblocked Nodes -/

/-- Tag recording which generating rule created each non-root vertex of the generation tree. -/
inductive ChildKey (n : ℕ) : Type
  | box (ψ : Formula n) : ChildKey n
  | ought (i : Fin n) (ψ : Formula n) : ChildKey n
  | d2 (i : Fin n) : ChildKey n
  | agBox (i : Fin n) (ψ : Formula n) : ChildKey n
  deriving DecidableEq

/-- Boolean recognizer for `[i]`-generating child keys. -/
def ChildKey.isAgBox {n : ℕ} : ChildKey n → Bool
  | .agBox _ _ => true
  | _ => false

/-- Semantic witness condition guaranteed by each generating tree edge `(p, u)`. -/
def ChildWitness {n : ℕ} (w₀ : ℕ) (Λ : Sequent n) (p u : ℕ) : ChildKey n → Prop
  | .box ψ => p = w₀ ∧ (u, ψ) ∈ Λ.gamma
  | .ought i ψ => p = w₀ ∧ (i, u) ∈ Λ.ideal ∧ (u, ψ) ∈ Λ.gamma
  | .d2 i => p = w₀ ∧ (i, u) ∈ Λ.ideal
  | .agBox i ψ => (i, p, u) ∈ Λ.rel ∧ (u, ψ) ∈ Λ.gamma

@[simp] theorem childWitness_box {n : ℕ} (w₀ : ℕ) (Λ : Sequent n) (p u : ℕ) (ψ : Formula n) :
    ChildWitness w₀ Λ p u (.box ψ) ↔ p = w₀ ∧ (u, ψ) ∈ Λ.gamma := Iff.rfl

@[simp] theorem childWitness_ought {n : ℕ} (w₀ : ℕ) (Λ : Sequent n) (p u : ℕ) (i : Fin n)
    (ψ : Formula n) :
    ChildWitness w₀ Λ p u (.ought i ψ) ↔ p = w₀ ∧ (i, u) ∈ Λ.ideal ∧ (u, ψ) ∈ Λ.gamma := Iff.rfl

@[simp] theorem childWitness_d2 {n : ℕ} (w₀ : ℕ) (Λ : Sequent n) (p u : ℕ) (i : Fin n) :
    ChildWitness w₀ Λ p u (.d2 i) ↔ p = w₀ ∧ (i, u) ∈ Λ.ideal := Iff.rfl

@[simp] theorem childWitness_agBox {n : ℕ} (w₀ : ℕ) (Λ : Sequent n) (p u : ℕ) (i : Fin n)
    (ψ : Formula n) :
    ChildWitness w₀ Λ p u (.agBox i ψ) ↔ (i, p, u) ∈ Λ.rel ∧ (u, ψ) ∈ Λ.gamma := Iff.rfl

theorem childWitness_mono {n : ℕ} {w₀ p u : ℕ} {Λ Λ' : Sequent n} {key : ChildKey n}
    (hsub : Λ ⊆ Λ') (hw : ChildWitness w₀ Λ p u key) : ChildWitness w₀ Λ' p u key := by
  cases key with
  | box ψ => exact ⟨hw.1, Sequent.subset_gamma hsub hw.2⟩
  | ought i ψ => exact ⟨hw.1, Sequent.subset_ideal hsub hw.2.1, Sequent.subset_gamma hsub hw.2.2⟩
  | d2 i => exact ⟨hw.1, Sequent.subset_ideal hsub hw.2⟩
  | agBox i ψ => exact ⟨Sequent.subset_rel hsub hw.1, Sequent.subset_gamma hsub hw.2⟩

/-- Finite set of all `ChildKey n` tags permitted for subformulae of `φ₀`. -/
def childKeySet (n : ℕ) (φ₀ : Formula n) : Finset (ChildKey n) :=
  φ₀.subformulas.image ChildKey.box ∪
  ((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image (fun p ↦ ChildKey.ought p.1 p.2) ∪
  (Finset.univ : Finset (Fin n)).image ChildKey.d2 ∪
  ((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image (fun p ↦ ChildKey.agBox p.1 p.2)

theorem mem_childKeySet_box {n : ℕ} {φ₀ ψ : Formula n} (h : ψ ∈ φ₀.subformulas) :
    ChildKey.box ψ ∈ childKeySet n φ₀ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ h)))

theorem mem_childKeySet_ought {n : ℕ} {φ₀ ψ : Formula n} (i : Fin n) (h : ψ ∈ φ₀.subformulas) :
    ChildKey.ought i ψ ∈ childKeySet n φ₀ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, ψ), Finset.mem_product.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩)))

theorem mem_childKeySet_d2 {n : ℕ} {φ₀ : Formula n} (i : Fin n) :
    ChildKey.d2 i ∈ childKeySet n φ₀ :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem mem_childKeySet_agBox {n : ℕ} {φ₀ ψ : Formula n} (i : Fin n) (h : ψ ∈ φ₀.subformulas) :
    ChildKey.agBox i ψ ∈ childKeySet n φ₀ :=
  Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, ψ), Finset.mem_product.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩)

/-- Explicit upper bound on generation-tree depth (`lem:termination-label-intro`). -/
def depthBound (n : ℕ) (φ₀ : Formula n) : ℕ :=
  2 ^ (n + φ₀.subformulas.card) + 1

/-- Upper bound on the branching factor of a generation tree. -/
def branchBound (n : ℕ) (φ₀ : Formula n) : ℕ :=
  (childKeySet n φ₀).card

/-- Explicit upper bound on the number of non-`Ioa^T` vertices in a generation tree. -/
def maxTreeVerts (n : ℕ) (φ₀ : Formula n) : ℕ :=
  ∑ d ∈ Finset.range (depthBound n φ₀ + 1), (branchBound n φ₀) ^ d

/-- Explicit upper bound on the number of `Ioa^T`-labels. -/
def maxIoaVerts (n : ℕ) (φ₀ : Formula n) : ℕ :=
  (maxTreeVerts n φ₀) ^ n

/-- Explicit upper bound on `Lab(Λ).card`. -/
def maxLabels (n : ℕ) (φ₀ : Formula n) : ℕ :=
  maxTreeVerts n φ₀ + maxIoaVerts n φ₀

/-- Explicit upper bound on total relational, ideality, and formula atoms in `Λ`. -/
def maxAtoms (n : ℕ) (φ₀ : Formula n) : ℕ :=
  n * (maxLabels n φ₀) ^ 2 + n * maxLabels n φ₀ + maxLabels n φ₀ * φ₀.subformulas.card

theorem branchBound_le (n : ℕ) (φ₀ : Formula n) :
    branchBound n φ₀ ≤ φ₀.subformulas.card * (2 * n + 1) + n := by
  have h1 : (φ₀.subformulas.image ChildKey.box).card ≤ φ₀.subformulas.card := Finset.card_image_le
  have h2 : (((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image
      (fun p ↦ ChildKey.ought p.1 p.2)).card ≤ n * φ₀.subformulas.card :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have h3 : ((Finset.univ : Finset (Fin n)).image ChildKey.d2).card ≤ n :=
    Finset.card_image_le.trans (by simp)
  have h4 : (((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image
      (fun p ↦ ChildKey.agBox p.1 p.2)).card ≤ n * φ₀.subformulas.card :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  unfold branchBound childKeySet
  have hu1 := Finset.card_union_le
    (φ₀.subformulas.image ChildKey.box ∪
      ((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image (fun p ↦ ChildKey.ought p.1 p.2) ∪
      (Finset.univ : Finset (Fin n)).image ChildKey.d2)
    (((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image (fun p ↦ ChildKey.agBox p.1 p.2))
  have hu2 := Finset.card_union_le
    (φ₀.subformulas.image ChildKey.box ∪
      ((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image (fun p ↦ ChildKey.ought p.1 p.2))
    ((Finset.univ : Finset (Fin n)).image ChildKey.d2)
  have hu3 := Finset.card_union_le
    (φ₀.subformulas.image ChildKey.box)
    (((Finset.univ : Finset (Fin n)) ×ˢ φ₀.subformulas).image (fun p ↦ ChildKey.ought p.1 p.2))
  linarith

/-- Key pigeonhole bound: every unblocked vertex in a subformula-closed rooted generation tree
has depth at most `2 ^ (n + φ₀.subformulas.card)`. -/
theorem unblocked_depth_le {n : ℕ} {Λ : Sequent n} {T : GenTree} {φ₀ : Formula n}
    (hT : T.IsTree) (hsub : ∀ {w ψ}, (w, ψ) ∈ Λ.gamma → ψ ∈ φ₀.subformulas)
    {p : ℕ} (hp : p ∈ T.vertices) (hunb : Unblocked Λ T p) :
    T.depth p ≤ 2 ^ (n + φ₀.subformulas.card) := by
  by_contra hgt
  set d := T.depth p
  have hstep_root : GenTree.parentStep T d p = some T.root :=
    GenTree.parentStep_depth_root hT hp
  let node : Fin d → ℕ := fun j ↦ if j.1 = 0 then p else (GenTree.parentStep T j.1 p).getD 0
  have hnode_pos : ∀ j : Fin d, 0 < j.1 → GenTree.parentStep T j.1 p = some (node j) := by
    intro j hj
    rcases GenTree.parentStep_some_le (Nat.le_of_lt j.2) hstep_root with ⟨w, hw⟩
    simp [node, Nat.ne_of_gt hj, hw]
  have hnode_ne_root : ∀ j : Fin d, node j ≠ T.root := by
    intro j hroot
    by_cases hj : j.1 = 0
    · simp only [node, hj, ↓reduceIte] at hroot
      have : T.depth p = 0 := by rw [hroot, GenTree.depth_root]
      omega
    · have hrem : GenTree.parentStep T (d - j.1) (node j) = some T.root := by
        have hadd : j.1 + (d - j.1) = d := Nat.add_sub_of_le (Nat.le_of_lt j.2)
        have h' := hstep_root
        rw [← hadd, GenTree.parentStep_add, hnode_pos j (Nat.pos_of_ne_zero hj)] at h'
        simpa using h'
      have hanc : T.ProperAncestor T.root (node j) :=
        GenTree.parentStep_some_imp_properAncestor (Nat.sub_pos_of_lt j.2) hrem
      rw [hroot] at hanc
      exact T.not_properAncestor_root T.root hanc
  let cod : Finset (Finset (Fin n) × Finset (Formula n)) :=
    (Finset.univ : Finset (Finset (Fin n))) ×ˢ φ₀.subformulas.powerset
  let prof : Fin d → Finset (Fin n) × Finset (Formula n) :=
    fun j ↦ (Λ.idealAt (node j), Λ.restrict (node j))
  have hmaps : Set.MapsTo prof (Finset.univ : Finset (Fin d)) cod := by
    intro j _
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr ?_⟩
    intro ψ hψ
    exact hsub (Sequent.mem_restrict_iff.mp hψ)
  have hcod_card : cod.card = 2 ^ (n + φ₀.subformulas.card) := by
    simp [cod, Finset.card_product, Finset.card_powerset, Fintype.card_finset, pow_add]
  have hcard : cod.card < (Finset.univ : Finset (Fin d)).card := by
    rw [hcod_card, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps with ⟨j₁, _, j₂, _, hne, heq⟩
  have hcontra : ∀ a b : Fin d, a.1 < b.1 → prof a = prof b → False := by
    intro a b hlt hab
    have hb_pos : 0 < b.1 := by omega
    have hanc12 : T.ProperAncestor (node b) (node a) := by
      by_cases ha0 : a.1 = 0
      · simp only [node, ha0, ↓reduceIte]
        exact GenTree.parentStep_some_imp_properAncestor hb_pos (hnode_pos b hb_pos)
      · have hstep12 : GenTree.parentStep T (b.1 - a.1) (node a) = some (node b) := by
          have hadd : a.1 + (b.1 - a.1) = b.1 := Nat.add_sub_of_le (Nat.le_of_lt hlt)
          have h2 := hnode_pos b hb_pos
          rw [← hadd, GenTree.parentStep_add, hnode_pos a (Nat.pos_of_ne_zero ha0)] at h2
          simpa using h2
        exact GenTree.parentStep_some_imp_properAncestor (Nat.sub_pos_of_lt hlt) hstep12
    have hideal : ∀ i : Fin n, (i, node a) ∈ Λ.ideal ↔ (i, node b) ∈ Λ.ideal := by
      intro i
      have h1 := congrArg Prod.fst hab
      simp only [prof] at h1
      rw [← Sequent.mem_idealAt_iff, h1, Sequent.mem_idealAt_iff]
    have hrest : Λ.restrict (node a) = Λ.restrict (node b) := congrArg Prod.snd hab
    have hdb : DirectlyBlocked Λ T (node a) :=
      (directlyBlocked_iff Λ T _).mpr
        ⟨node b, (directlyBlockedBy_iff Λ T _ _).mpr ⟨hanc12, hnode_ne_root b, hideal, hrest⟩⟩
    by_cases ha0 : a.1 = 0
    · simp only [node, ha0, ↓reduceIte] at hdb
      exact (unblocked_iff Λ T p).mp hunb ((blocked_iff Λ T p).mpr (Or.inl hdb))
    · have hanc01 : T.ProperAncestor (node a) p :=
        GenTree.parentStep_some_imp_properAncestor (Nat.pos_of_ne_zero ha0)
          (hnode_pos a (Nat.pos_of_ne_zero ha0))
      exact (unblocked_iff Λ T p).mp hunb
        ((blocked_iff Λ T p).mpr (Or.inr ((indirectlyBlocked_iff Λ T p).mpr ⟨node a, hanc01, hdb⟩)))
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
  · exact hcontra j₁ j₂ hlt' heq
  · exact hcontra j₂ j₁ hgt' heq.symm

/-! ### `SearchState`, Cardinality Bounds, and Strictly Decreasing Measure -/

/-- Well-founded proof-search state tracking sequent, `Ioa^T`-labels, generation tree,
`Ioa^T`-anchors, child creation keys, and all termination invariants. -/
structure SearchState (n k w₀ : ℕ) (φ₀ : Formula n) where
  /-- Current labeled sequent `Λ`. -/
  Λ : Sequent n
  /-- Finite set of `Ioa^T`-labels introduced so far. -/
  ioa : Finset ℕ
  /-- Generation tree of non-`Ioa^T` labels. -/
  T : GenTree
  /-- Anchor map recording the non-`Ioa^T` predecessors of each `Ioa^T`-label. -/
  anchor : ℕ → Fin n → ℕ
  /-- Generating-rule tag for each non-root vertex in `T`. -/
  childKey : ℕ → Option (ChildKey n)
  /-- The generation tree is rooted at `w₀`. -/
  root_eq : T.root = w₀
  /-- The input labeled formula `(w₀, φ₀)` remains in `Λ.gamma`. -/
  init_mem : (w₀, φ₀) ∈ Λ.gamma
  /-- Every formula in `Λ.gamma` is a subformula of `φ₀`. -/
  sub_closed : ∀ {w ψ}, (w, ψ) ∈ Λ.gamma → ψ ∈ φ₀.subformulas
  /-- `T` is a rooted tree. -/
  isTree : T.IsTree
  /-- All tree vertices appear in `Λ.labels`. -/
  verts_sub : T.vertices ⊆ Λ.labels
  /-- All `Ioa^T`-labels appear in `Λ.labels`. -/
  ioa_sub : ioa ⊆ Λ.labels
  /-- Every non-`Ioa^T` label in `Λ.labels` is a vertex of `T`. -/
  verts_cov : ∀ x ∈ Λ.labels, x ∉ ioa → x ∈ T.vertices
  /-- Tree vertices are disjoint from `Ioa^T`-labels. -/
  verts_disj : ∀ x ∈ T.vertices, x ∉ ioa
  /-- Every `Ioa^T`-label is linked to its non-`Ioa^T` tree anchors in `Λ.rel`. -/
  anchor_mem : ∀ z ∈ ioa, ∀ i : Fin n, anchor z i ∈ T.vertices ∧ (i, anchor z i, z) ∈ Λ.rel
  /-- Distinct `Ioa^T`-labels have distinct anchor tuples. -/
  anchor_inj : ∀ z₁ ∈ ioa, ∀ z₂ ∈ ioa, anchor z₁ = anchor z₂ → z₁ = z₂
  /-- The root has no child-creation key. -/
  childKey_root : childKey w₀ = none
  /-- Every non-root vertex has a parent in `T` and a valid `ChildKey` in `childKeySet n φ₀`. -/
  child_spec : ∀ u ∈ T.vertices, u ≠ w₀ →
    ∃ p ∈ T.vertices, ∃ key ∈ childKeySet n φ₀, T.parent u = some p ∧ childKey u = some key
  /-- No parent has two distinct children with the same `ChildKey`. -/
  child_inj : ∀ u₁ ∈ T.vertices, u₁ ≠ w₀ → ∀ u₂ ∈ T.vertices, u₂ ≠ w₀ →
    T.parent u₁ = T.parent u₂ → childKey u₁ = childKey u₂ → u₁ = u₂
  /-- Semantic witness invariant for each tagged tree edge. -/
  child_witness : ∀ u ∈ T.vertices, ∀ p key,
    T.parent u = some p → childKey u = some key → ChildWitness w₀ Λ p u key
  /-- Every tree vertex has depth bounded by `depthBound n φ₀`. -/
  depth_bound : ∀ u ∈ T.vertices, T.depth u ≤ depthBound n φ₀

namespace SearchState

/-- Total count of relational, ideality, and formula atoms in `s.Λ`. -/
def atomCount {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) : ℕ :=
  s.Λ.rel.card + s.Λ.ideal.card + s.Λ.gamma.card

/-- Initial search state for `∅ ⇒ w₀ : φ₀`. -/
def init (n k w₀ : ℕ) (φ₀ : Formula n) : SearchState n k w₀ φ₀ where
  Λ := Sequent.singleton n w₀ φ₀
  ioa := ∅
  T := GenTree.singleton w₀
  anchor := fun _ _ ↦ w₀
  childKey := fun _ ↦ none
  root_eq := GenTree.singleton_root w₀
  init_mem := by simp [Sequent.singleton_gamma]
  sub_closed := by
    intro w ψ h
    simp only [Sequent.singleton_gamma, Finset.mem_singleton, Prod.mk.injEq] at h
    exact h.2 ▸ Formula.mem_subformulas_self φ₀
  isTree := GenTree.singleton_isTree w₀
  verts_sub := by
    intro x hx
    simp only [GenTree.singleton_vertices, Finset.mem_singleton] at hx
    subst hx
    exact Sequent.mem_labels_iff.mpr
      (Or.inr (Or.inr (Or.inr ⟨φ₀, by simp [Sequent.singleton_gamma]⟩)))
  ioa_sub := Finset.empty_subset _
  verts_cov := by
    intro x hx _
    rw [Sequent.mem_labels_iff] at hx
    simp only [Sequent.singleton_rel, Sequent.singleton_ideal, Sequent.singleton_gamma,
      Finset.notMem_empty, exists_false, false_or, Finset.mem_singleton, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl, _⟩
    simp
  verts_disj := fun _ _ h ↦ by simp at h
  anchor_mem := fun _ h ↦ by simp at h
  anchor_inj := fun _ h ↦ by simp at h
  childKey_root := rfl
  child_spec := fun u hu hne ↦ by
    simp only [GenTree.singleton_vertices, Finset.mem_singleton] at hu
    exact absurd hu hne
  child_inj := fun u₁ hu₁ hne ↦ by
    simp only [GenTree.singleton_vertices, Finset.mem_singleton] at hu₁
    exact absurd hu₁ hne
  child_witness := fun _ _ _ _ hp _ ↦ by simp at hp
  depth_bound := fun u hu ↦ by
    simp only [GenTree.singleton_vertices, Finset.mem_singleton] at hu
    subst hu
    have h0 := GenTree.depth_root (GenTree.singleton u)
    rw [GenTree.singleton_root] at h0
    omega

/-- Vertices of `s.T` at exact depth `d`. -/
def levelSet {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) (d : ℕ) : Finset ℕ :=
  s.T.vertices.filter (fun u ↦ s.T.depth u = d)

theorem levelSet_card_le {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) (d : ℕ) :
    (s.levelSet d).card ≤ (branchBound n φ₀) ^ d := by
  induction d with
  | zero =>
    have hsub : s.levelSet 0 ⊆ {w₀} := by
      intro u hu
      simp only [levelSet, Finset.mem_filter, Finset.mem_singleton] at hu ⊢
      by_contra hne
      rcases s.child_spec u hu.1 hne with ⟨p, _, _, _, hp, _⟩
      have hsucc := GenTree.depth_eq_succ_of_parent s.isTree hp
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ d ih =>
    let f : ℕ → ℕ × ChildKey n :=
      fun u ↦ ((s.T.parent u).getD w₀, (s.childKey u).getD (.box φ₀))
    have hmaps : Set.MapsTo f (s.levelSet (d + 1) : Set ℕ)
        ((s.levelSet d ×ˢ childKeySet n φ₀ : Finset (ℕ × ChildKey n)) : Set (ℕ × ChildKey n)) := by
      intro u hu
      simp only [Finset.mem_coe, levelSet, Finset.mem_filter] at hu
      have hne : u ≠ w₀ := by
        intro hEq; subst hEq; have hr := s.T.depth_root; rw [s.root_eq] at hr; omega
      rcases s.child_spec u hu.1 hne with ⟨p, hp_mem, key, hkey_mem, hp, hkey⟩
      have hdp : s.T.depth p = d := by
        have hsucc := GenTree.depth_eq_succ_of_parent s.isTree hp
        omega
      rw [Finset.mem_coe, Finset.mem_product]
      simp only [f, hp, hkey, Option.getD_some]
      exact ⟨Finset.mem_filter.mpr ⟨hp_mem, hdp⟩, hkey_mem⟩
    have hinj : Set.InjOn f (s.levelSet (d + 1)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_coe, levelSet, Finset.mem_filter] at hu₁ hu₂
      have hne₁ : u₁ ≠ w₀ := by
        intro hEq; subst hEq; have hr := s.T.depth_root; rw [s.root_eq] at hr; omega
      have hne₂ : u₂ ≠ w₀ := by
        intro hEq; subst hEq; have hr := s.T.depth_root; rw [s.root_eq] at hr; omega
      rcases s.child_spec u₁ hu₁.1 hne₁ with ⟨p₁, _, key₁, _, hp₁, hk₁⟩
      rcases s.child_spec u₂ hu₂.1 hne₂ with ⟨p₂, _, key₂, _, hp₂, hk₂⟩
      simp only [f, hp₁, hk₁, hp₂, hk₂, Option.getD_some, Prod.mk.injEq] at heq
      exact s.child_inj u₁ hu₁.1 hne₁ u₂ hu₂.1 hne₂
        (by rw [hp₁, hp₂, heq.1]) (by rw [hk₁, hk₂, heq.2])
    calc (s.levelSet (d + 1)).card
        ≤ (s.levelSet d ×ˢ childKeySet n φ₀).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = (s.levelSet d).card * branchBound n φ₀ := Finset.card_product _ _
      _ ≤ (branchBound n φ₀) ^ d * branchBound n φ₀ := Nat.mul_le_mul_right _ ih
      _ = (branchBound n φ₀) ^ (d + 1) := by rw [pow_succ]

theorem vertices_card_le {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    s.T.vertices.card ≤ maxTreeVerts n φ₀ := by
  have hsub : s.T.vertices ⊆ (Finset.range (depthBound n φ₀ + 1)).biUnion s.levelSet := by
    intro u hu
    refine Finset.mem_biUnion.mpr ⟨s.T.depth u, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (s.depth_bound u hu)
    · exact Finset.mem_filter.mpr ⟨hu, rfl⟩
  calc s.T.vertices.card
      ≤ ((Finset.range (depthBound n φ₀ + 1)).biUnion s.levelSet).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Finset.range (depthBound n φ₀ + 1), (s.levelSet d).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range (depthBound n φ₀ + 1), (branchBound n φ₀) ^ d :=
        Finset.sum_le_sum (fun d _ ↦ s.levelSet_card_le d)

theorem ioa_card_le {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    s.ioa.card ≤ maxIoaVerts n φ₀ := by
  have hmaps : Set.MapsTo s.anchor s.ioa (Fintype.piFinset (fun _ : Fin n ↦ s.T.vertices)) := by
    intro z hz
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun i ↦ (s.anchor_mem z hz i).1
  have hinj : Set.InjOn s.anchor s.ioa := fun z₁ hz₁ z₂ hz₂ heq ↦ s.anchor_inj z₁ hz₁ z₂ hz₂ heq
  calc s.ioa.card
      ≤ (Fintype.piFinset (fun _ : Fin n ↦ s.T.vertices)).card :=
        Finset.card_le_card_of_injOn s.anchor hmaps hinj
    _ = s.T.vertices.card ^ n := by simp [Fintype.card_piFinset]
    _ ≤ (maxTreeVerts n φ₀) ^ n := Nat.pow_le_pow_left s.vertices_card_le n

theorem labels_card_le {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    s.Λ.labels.card ≤ maxLabels n φ₀ := by
  have hsub : s.Λ.labels ⊆ s.T.vertices ∪ s.ioa := by
    intro x hx
    by_cases hioa : x ∈ s.ioa
    · exact Finset.mem_union_right _ hioa
    · exact Finset.mem_union_left _ (s.verts_cov x hx hioa)
  calc s.Λ.labels.card
      ≤ (s.T.vertices ∪ s.ioa).card := Finset.card_le_card hsub
    _ ≤ s.T.vertices.card + s.ioa.card := Finset.card_union_le _ _
    _ ≤ maxTreeVerts n φ₀ + maxIoaVerts n φ₀ := Nat.add_le_add s.vertices_card_le s.ioa_card_le

theorem atomCount_le {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    s.atomCount ≤ maxAtoms n φ₀ := by
  have hrel_sub : s.Λ.rel ⊆ (Finset.univ : Finset (Fin n)) ×ˢ (s.Λ.labels ×ˢ s.Λ.labels) := by
    intro ⟨i, w, u⟩ h
    exact Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_product.mpr
      ⟨Sequent.mem_labels_iff.mpr (Or.inl ⟨i, u, h⟩),
       Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, h⟩))⟩⟩
  have hrel_le : s.Λ.rel.card ≤ n * (maxLabels n φ₀) ^ 2 := by
    calc s.Λ.rel.card
        ≤ ((Finset.univ : Finset (Fin n)) ×ˢ (s.Λ.labels ×ˢ s.Λ.labels)).card :=
          Finset.card_le_card hrel_sub
      _ = n * s.Λ.labels.card ^ 2 := by simp [Finset.card_product, sq]
      _ ≤ n * (maxLabels n φ₀) ^ 2 :=
          Nat.mul_le_mul_left n (Nat.pow_le_pow_left s.labels_card_le 2)
  have hid_sub : s.Λ.ideal ⊆ (Finset.univ : Finset (Fin n)) ×ˢ s.Λ.labels := by
    intro ⟨i, w⟩ h
    exact Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, h⟩)))⟩
  have hid_le : s.Λ.ideal.card ≤ n * maxLabels n φ₀ := by
    calc s.Λ.ideal.card
        ≤ ((Finset.univ : Finset (Fin n)) ×ˢ s.Λ.labels).card := Finset.card_le_card hid_sub
      _ = n * s.Λ.labels.card := by simp [Finset.card_product]
      _ ≤ n * maxLabels n φ₀ := Nat.mul_le_mul_left n s.labels_card_le
  have hgam_sub : s.Λ.gamma ⊆ s.Λ.labels ×ˢ φ₀.subformulas := by
    intro ⟨w, ψ⟩ h
    exact Finset.mem_product.mpr
      ⟨Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨ψ, h⟩))), s.sub_closed h⟩
  have hgam_le : s.Λ.gamma.card ≤ maxLabels n φ₀ * φ₀.subformulas.card := by
    calc s.Λ.gamma.card
        ≤ (s.Λ.labels ×ˢ φ₀.subformulas).card := Finset.card_le_card hgam_sub
      _ = s.Λ.labels.card * φ₀.subformulas.card := Finset.card_product _ _
      _ ≤ maxLabels n φ₀ * φ₀.subformulas.card := Nat.mul_le_mul_right _ s.labels_card_le
  unfold atomCount maxAtoms
  omega

/-- Well-founded lexicographic termination measure on `SearchState`. -/
def measure {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) : ℕ :=
  (maxTreeVerts n φ₀ - s.T.vertices.card) * ((maxIoaVerts n φ₀ + 1) * (maxAtoms n φ₀ + 1)) +
  (maxIoaVerts n φ₀ - s.ioa.card) * (maxAtoms n φ₀ + 1) +
  (maxAtoms n φ₀ - s.atomCount)

theorem measure_lt_of_verts_lt {n k w₀ : ℕ} {φ₀ : Formula n} {s s' : SearchState n k w₀ φ₀}
    (h : s.T.vertices.card < s'.T.vertices.card) : s'.measure < s.measure := by
  have hv' := s'.vertices_card_le
  set M := maxTreeVerts n φ₀
  set I := maxIoaVerts n φ₀
  set A := maxAtoms n φ₀
  have h1 : M - s'.T.vertices.card + 1 ≤ M - s.T.vertices.card := by omega
  have h2 : (I - s'.ioa.card) * (A + 1) + (A - s'.atomCount) < (I + 1) * (A + 1) := by
    have hi_le : I - s'.ioa.card ≤ I := Nat.sub_le I _
    have ha_lt : A - s'.atomCount < A + 1 := by omega
    nlinarith
  have h3 : (M - s'.T.vertices.card + 1) * ((I + 1) * (A + 1)) ≤
      (M - s.T.vertices.card) * ((I + 1) * (A + 1)) :=
    Nat.mul_le_mul_right _ h1
  unfold measure
  nlinarith

theorem measure_lt_of_ioa_lt {n k w₀ : ℕ} {φ₀ : Formula n} {s s' : SearchState n k w₀ φ₀}
    (hv : s'.T.vertices.card = s.T.vertices.card) (h : s.ioa.card < s'.ioa.card) :
    s'.measure < s.measure := by
  have hi' := s'.ioa_card_le
  set I := maxIoaVerts n φ₀
  set A := maxAtoms n φ₀
  have h1 : I - s'.ioa.card + 1 ≤ I - s.ioa.card := by omega
  have h2 : A - s'.atomCount < A + 1 := by omega
  have h3 : (I - s'.ioa.card + 1) * (A + 1) ≤ (I - s.ioa.card) * (A + 1) :=
    Nat.mul_le_mul_right _ h1
  unfold measure
  rw [hv]
  nlinarith

theorem measure_lt_of_atoms_lt {n k w₀ : ℕ} {φ₀ : Formula n} {s s' : SearchState n k w₀ φ₀}
    (hv : s'.T.vertices.card = s.T.vertices.card) (hi : s'.ioa.card = s.ioa.card)
    (h : s.atomCount < s'.atomCount) : s'.measure < s.measure := by
  have ha' := s'.atomCount_le
  unfold measure
  rw [hv, hi]
  omega

/-- Non-generating state transition preserving `T`, `ioa`, `anchor`, and `childKey`. -/
def stepNonGen {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) (Λ' : Sequent n)
    (hsub : s.Λ ⊆ Λ') (hlab : Λ'.labels = s.Λ.labels)
    (hsub_cl : ∀ {w ψ}, (w, ψ) ∈ Λ'.gamma → ψ ∈ φ₀.subformulas) :
    SearchState n k w₀ φ₀ where
  Λ := Λ'
  ioa := s.ioa
  T := s.T
  anchor := s.anchor
  childKey := s.childKey
  root_eq := s.root_eq
  init_mem := Sequent.subset_gamma hsub s.init_mem
  sub_closed := hsub_cl
  isTree := s.isTree
  verts_sub := hlab.symm ▸ s.verts_sub
  ioa_sub := hlab.symm ▸ s.ioa_sub
  verts_cov := fun x hx hnioa ↦ s.verts_cov x (hlab ▸ hx) hnioa
  verts_disj := s.verts_disj
  anchor_mem := fun z hz i ↦
    ⟨(s.anchor_mem z hz i).1, Sequent.subset_rel hsub (s.anchor_mem z hz i).2⟩
  anchor_inj := s.anchor_inj
  childKey_root := s.childKey_root
  child_spec := s.child_spec
  child_inj := s.child_inj
  child_witness := fun u hu p key hp hk ↦
    childWitness_mono hsub (s.child_witness u hu p key hp hk)
  depth_bound := s.depth_bound

theorem stepNonGen_measure_lt {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀)
    (Λ' : Sequent n) (hsub : s.Λ ⊆ Λ') (hlab : Λ'.labels = s.Λ.labels)
    (hsub_cl : ∀ {w ψ}, (w, ψ) ∈ Λ'.gamma → ψ ∈ φ₀.subformulas)
    (hatom : s.atomCount < Λ'.rel.card + Λ'.ideal.card + Λ'.gamma.card) :
    (s.stepNonGen Λ' hsub hlab hsub_cl).measure < s.measure :=
  measure_lt_of_atoms_lt rfl rfl hatom

/-- Generating state transition adding a fresh non-`Ioa^T` child `v` to an unblocked vertex `p`. -/
def stepAddChild {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) (Λ' : Sequent n)
    (p v : ℕ) (key : ChildKey n)
    (hp : p ∈ s.T.vertices) (hp_unb : Unblocked s.Λ s.T p)
    (hv : v ∉ s.Λ.labels) (hv_ioa : v ∉ s.ioa) (hkey : key ∈ childKeySet n φ₀)
    (hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some p → s.childKey u ≠ some key)
    (hsub : s.Λ ⊆ Λ') (hsub_cl : ∀ {w ψ}, (w, ψ) ∈ Λ'.gamma → ψ ∈ φ₀.subformulas)
    (hv_lab : v ∈ Λ'.labels) (hnew_lab : ∀ x ∈ Λ'.labels, x = v ∨ x ∈ s.Λ.labels)
    (hwit : ChildWitness w₀ Λ' p v key) :
    SearchState n k w₀ φ₀ where
  Λ := Λ'
  ioa := s.ioa
  T := s.T.addEdge p v
  anchor := s.anchor
  childKey := fun x ↦ if x = v then some key else s.childKey x
  root_eq := by rw [GenTree.addEdge_root, s.root_eq]
  init_mem := Sequent.subset_gamma hsub s.init_mem
  sub_closed := hsub_cl
  isTree := GenTree.addEdge_isTree s.isTree hp (fun hm ↦ hv (s.verts_sub hm))
  verts_sub := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro x hx
    rw [GenTree.addEdge_vertices hp hvT, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hv_lab
    · exact Sequent.labels_mono hsub (s.verts_sub hx)
  ioa_sub := s.ioa_sub.trans (Sequent.labels_mono hsub)
  verts_cov := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro x hx hnioa
    rw [GenTree.addEdge_vertices hp hvT, Finset.mem_insert]
    rcases hnew_lab x hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (s.verts_cov x hx' hnioa)
  verts_disj := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro x hx
    rw [GenTree.addEdge_vertices hp hvT, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hv_ioa
    · exact s.verts_disj x hx
  anchor_mem := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro z hz i
    rw [GenTree.addEdge_vertices hp hvT]
    exact ⟨Finset.mem_insert_of_mem (s.anchor_mem z hz i).1,
      Sequent.subset_rel hsub (s.anchor_mem z hz i).2⟩
  anchor_inj := s.anchor_inj
  childKey_root := by
    have hroot_mem : w₀ ∈ s.T.vertices := by
      have hm := s.T.root_mem; rwa [s.root_eq] at hm
    have hne : w₀ ≠ v := fun hEq ↦ hv (hEq ▸ s.verts_sub hroot_mem)
    simp [hne, s.childKey_root]
  child_spec := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro u hu hne
    rw [GenTree.addEdge_vertices hp hvT, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · refine ⟨p, ?_, key, hkey, GenTree.addEdge_parent_self hp hvT, by simp⟩
      rw [GenTree.addEdge_vertices hp hvT]
      exact Finset.mem_insert_of_mem hp
    · have huv : u ≠ v := fun hEq ↦ hvT (hEq ▸ hu)
      rcases s.child_spec u hu hne with ⟨q, hq, k', hk', hpar, hck⟩
      refine ⟨q, ?_, k', hk',
        by rw [GenTree.addEdge_parent_ne hp hvT huv, hpar], by simp [huv, hck]⟩
      rw [GenTree.addEdge_vertices hp hvT]
      exact Finset.mem_insert_of_mem hq
  child_inj := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro u₁ hu₁ hne₁ u₂ hu₂ hne₂ hpar hck
    rw [GenTree.addEdge_vertices hp hvT, Finset.mem_insert] at hu₁ hu₂
    rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
    · rfl
    · have hne : u₂ ≠ u₁ := fun hEq ↦ hvT (hEq ▸ hu₂)
      rw [GenTree.addEdge_parent_self hp hvT, GenTree.addEdge_parent_ne hp hvT hne] at hpar
      simp only [↓reduceIte, hne] at hck
      exact absurd hck.symm (hno_dup u₂ hu₂ hne₂ hpar.symm)
    · have hne : u₁ ≠ u₂ := fun hEq ↦ hvT (hEq ▸ hu₁)
      rw [GenTree.addEdge_parent_ne hp hvT hne, GenTree.addEdge_parent_self hp hvT] at hpar
      simp only [hne, ↓reduceIte] at hck
      exact absurd hck (hno_dup u₁ hu₁ hne₁ hpar)
    · have hne1 : u₁ ≠ v := fun hEq ↦ hvT (hEq ▸ hu₁)
      have hne2 : u₂ ≠ v := fun hEq ↦ hvT (hEq ▸ hu₂)
      rw [GenTree.addEdge_parent_ne hp hvT hne1, GenTree.addEdge_parent_ne hp hvT hne2] at hpar
      simp only [hne1, hne2, ↓reduceIte] at hck
      exact s.child_inj u₁ hu₁ hne₁ u₂ hu₂ hne₂ hpar hck
  child_witness := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro u hu q k' hpar hck
    rw [GenTree.addEdge_vertices hp hvT, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · rw [GenTree.addEdge_parent_self hp hvT, Option.some.injEq] at hpar
      simp only [↓reduceIte, Option.some.injEq] at hck
      subst hpar; subst hck
      exact hwit
    · have huv : u ≠ v := fun hEq ↦ hvT (hEq ▸ hu)
      rw [GenTree.addEdge_parent_ne hp hvT huv] at hpar
      simp only [huv, ↓reduceIte] at hck
      exact childWitness_mono hsub (s.child_witness u hu q k' hpar hck)
  depth_bound := by
    have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
    intro u hu
    rw [GenTree.addEdge_vertices hp hvT, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · rw [GenTree.depth_addEdge_self s.isTree hp hvT]
      exact Nat.add_le_add_right (unblocked_depth_le s.isTree s.sub_closed hp hp_unb) 1
    · rw [GenTree.depth_addEdge_of_mem s.isTree hp hvT hu]
      exact s.depth_bound u hu

theorem stepAddChild_measure_lt {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀)
    (Λ' : Sequent n) (p v : ℕ) (key : ChildKey n)
    (hp : p ∈ s.T.vertices) (hp_unb : Unblocked s.Λ s.T p)
    (hv : v ∉ s.Λ.labels) (hv_ioa : v ∉ s.ioa) (hkey : key ∈ childKeySet n φ₀)
    (hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some p → s.childKey u ≠ some key)
    (hsub : s.Λ ⊆ Λ') (hsub_cl : ∀ {w ψ}, (w, ψ) ∈ Λ'.gamma → ψ ∈ φ₀.subformulas)
    (hv_lab : v ∈ Λ'.labels) (hnew_lab : ∀ x ∈ Λ'.labels, x = v ∨ x ∈ s.Λ.labels)
    (hwit : ChildWitness w₀ Λ' p v key) :
    (s.stepAddChild Λ' p v key hp hp_unb hv hv_ioa hkey hno_dup hsub hsub_cl
      hv_lab hnew_lab hwit).measure < s.measure := by
  have hvT : v ∉ s.T.vertices := fun hm ↦ hv (s.verts_sub hm)
  apply measure_lt_of_verts_lt
  change s.T.vertices.card < (s.T.addEdge p v).vertices.card
  rw [GenTree.addEdge_vertices hp hvT, Finset.card_insert_of_notMem hvT]
  exact Nat.lt_succ_self _

/-- Single `IOA` step adding one fresh `Ioa^T`-label for a tuple `w` of tree vertices. -/
def stepAddIoa {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) (hn : 0 < n)
    (w : Fin n → ℕ) (hw : ∀ i : Fin n, w i ∈ s.T.vertices)
    (hno_dup : ∀ z ∈ s.ioa, s.anchor z ≠ w) :
    SearchState n k w₀ φ₀ where
  Λ := ⟨s.Λ.rel ∪ ioaAtoms w (ioaOpStepLabel (s.Λ, s.ioa)), s.Λ.ideal, s.Λ.gamma⟩
  ioa := insert (ioaOpStepLabel (s.Λ, s.ioa)) s.ioa
  T := s.T
  anchor := fun z ↦ if z = ioaOpStepLabel (s.Λ, s.ioa) then w else s.anchor z
  childKey := s.childKey
  root_eq := s.root_eq
  init_mem := s.init_mem
  sub_closed := s.sub_closed
  isTree := s.isTree
  verts_sub := s.verts_sub.trans (Sequent.labels_mono
    (Sequent.subset_mk Finset.subset_union_left Finset.Subset.rfl Finset.Subset.rfl))
  ioa_sub := by
    have hsub_ioa : s.Λ ⊆ ⟨s.Λ.rel ∪ ioaAtoms w (ioaOpStepLabel (s.Λ, s.ioa)),
        s.Λ.ideal, s.Λ.gamma⟩ :=
      Sequent.subset_mk Finset.subset_union_left Finset.Subset.rfl Finset.Subset.rfl
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨⟨0, hn⟩, w ⟨0, hn⟩,
        Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)⟩))
    · exact Sequent.labels_mono hsub_ioa (s.ioa_sub hx)
  verts_cov := by
    intro x hx hnioa
    simp only [Finset.mem_insert, not_or] at hnioa
    rcases mem_labels_union_ioa hx with h' | ⟨i, hxw⟩ | hxu
    · exact s.verts_cov x h' hnioa.2
    · exact hxw ▸ hw i
    · exact absurd hxu hnioa.1
  verts_disj := by
    intro x hx
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun hEq ↦ ioaOpStepLabel_not_mem_labels (s.Λ, s.ioa) (hEq ▸ s.verts_sub hx),
      s.verts_disj x hx⟩
  anchor_mem := by
    intro z hz i
    rw [Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · simp only [↓reduceIte]
      exact ⟨hw i, Finset.mem_union_right _ (mem_ioaAtoms_iff.mpr ⟨rfl, rfl⟩)⟩
    · have hne : z ≠ ioaOpStepLabel (s.Λ, s.ioa) :=
        fun hEq ↦ ioaOpStepLabel_not_mem_ioa (s.Λ, s.ioa) (hEq ▸ hz)
      simp only [hne, ↓reduceIte]
      exact ⟨(s.anchor_mem z hz i).1, Finset.mem_union_left _ (s.anchor_mem z hz i).2⟩
  anchor_inj := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_insert] at hz₁ hz₂
    rcases hz₁ with rfl | hz₁ <;> rcases hz₂ with rfl | hz₂
    · rfl
    · have hne : z₂ ≠ ioaOpStepLabel (s.Λ, s.ioa) :=
        fun hEq ↦ ioaOpStepLabel_not_mem_ioa (s.Λ, s.ioa) (hEq ▸ hz₂)
      simp only [↓reduceIte, hne] at heq
      exact absurd heq.symm (hno_dup z₂ hz₂)
    · have hne : z₁ ≠ ioaOpStepLabel (s.Λ, s.ioa) :=
        fun hEq ↦ ioaOpStepLabel_not_mem_ioa (s.Λ, s.ioa) (hEq ▸ hz₁)
      simp only [hne, ↓reduceIte] at heq
      exact absurd heq (hno_dup z₁ hz₁)
    · have hne1 : z₁ ≠ ioaOpStepLabel (s.Λ, s.ioa) :=
        fun hEq ↦ ioaOpStepLabel_not_mem_ioa (s.Λ, s.ioa) (hEq ▸ hz₁)
      have hne2 : z₂ ≠ ioaOpStepLabel (s.Λ, s.ioa) :=
        fun hEq ↦ ioaOpStepLabel_not_mem_ioa (s.Λ, s.ioa) (hEq ▸ hz₂)
      simp only [hne1, hne2, ↓reduceIte] at heq
      exact s.anchor_inj z₁ hz₁ z₂ hz₂ heq
  childKey_root := s.childKey_root
  child_spec := s.child_spec
  child_inj := s.child_inj
  child_witness := fun u hu p key hp hk ↦
    childWitness_mono
      (Sequent.subset_mk Finset.subset_union_left Finset.Subset.rfl Finset.Subset.rfl)
      (s.child_witness u hu p key hp hk)
  depth_bound := s.depth_bound

theorem stepAddIoa_measure_lt {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀)
    (hn : 0 < n) (w : Fin n → ℕ) (hw : ∀ i : Fin n, w i ∈ s.T.vertices)
    (hno_dup : ∀ z ∈ s.ioa, s.anchor z ≠ w) :
    (s.stepAddIoa hn w hw hno_dup).measure < s.measure :=
  measure_lt_of_ioa_lt rfl (by
    change s.ioa.card < (insert (ioaOpStepLabel (s.Λ, s.ioa)) s.ioa).card
    rw [Finset.card_insert_of_notMem (ioaOpStepLabel_not_mem_ioa (s.Λ, s.ioa))]
    exact Nat.lt_succ_self _)

@[simp] theorem init_Λ (n k w₀ : ℕ) (φ₀ : Formula n) :
    (init n k w₀ φ₀).Λ = Sequent.singleton n w₀ φ₀ := by rfl

@[simp] theorem atomCount_def {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    s.atomCount = s.Λ.rel.card + s.Λ.ideal.card + s.Λ.gamma.card := by rfl

@[simp] theorem stepNonGen_Λ {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀)
    (Λ' : Sequent n) (hsub : s.Λ ⊆ Λ') (hlab : Λ'.labels = s.Λ.labels)
    (hsub_cl : ∀ {w ψ}, (w, ψ) ∈ Λ'.gamma → ψ ∈ φ₀.subformulas) :
    (s.stepNonGen Λ' hsub hlab hsub_cl).Λ = Λ' := by rfl

@[simp] theorem stepAddChild_Λ {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀)
    (Λ' : Sequent n) (p v : ℕ) (key : ChildKey n)
    (hp : p ∈ s.T.vertices) (hp_unb : Unblocked s.Λ s.T p)
    (hv : v ∉ s.Λ.labels) (hv_ioa : v ∉ s.ioa) (hkey : key ∈ childKeySet n φ₀)
    (hno_dup : ∀ u ∈ s.T.vertices, u ≠ w₀ → s.T.parent u = some p → s.childKey u ≠ some key)
    (hsub : s.Λ ⊆ Λ') (hsub_cl : ∀ {w ψ}, (w, ψ) ∈ Λ'.gamma → ψ ∈ φ₀.subformulas)
    (hv_lab : v ∈ Λ'.labels) (hnew_lab : ∀ x ∈ Λ'.labels, x = v ∨ x ∈ s.Λ.labels)
    (hwit : ChildWitness w₀ Λ' p v key) :
    (s.stepAddChild Λ' p v key hp hp_unb hv hv_ioa hkey hno_dup hsub hsub_cl
      hv_lab hnew_lab hwit).Λ = Λ' := by rfl

@[simp] theorem stepAddIoa_Λ {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀)
    (hn : 0 < n) (w : Fin n → ℕ) (hw : ∀ i : Fin n, w i ∈ s.T.vertices)
    (hno_dup : ∀ z ∈ s.ioa, s.anchor z ≠ w) :
    (s.stepAddIoa hn w hw hno_dup).Λ =
      ⟨s.Λ.rel ∪ ioaAtoms w (ioaOpStepLabel (s.Λ, s.ioa)), s.Λ.ideal, s.Λ.gamma⟩ := by rfl

theorem root_mem_verts {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    w₀ ∈ s.T.vertices := by
  have hm := s.T.root_mem; rwa [s.root_eq] at hm

theorem root_activeUnblocked {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    IsActiveUnblocked s.Λ s.T s.ioa s.anchor w₀ := by
  have hr := s.root_mem_verts
  have hunb : Unblocked s.Λ s.T w₀ := by have h := unblocked_root s.Λ s.T; rwa [s.root_eq] at h
  rw [isActiveUnblocked_iff]
  exact ⟨s.verts_sub hr, by simp [s.verts_disj w₀ hr, hunb]⟩

theorem child_of_unblocked_eligible {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀)
    {p u : ℕ} (hp_unb : Unblocked s.Λ s.T p) (hu : u ∈ s.T.vertices)
    (hpar : s.T.parent u = some p) :
    EligibleAgBoxTarget s.Λ s.T s.ioa s.anchor u := by
  have hnot_ind : ¬ IndirectlyBlocked s.Λ s.T u := by
    rw [indirectlyBlocked_iff]; rintro ⟨z, hanc, hzdir⟩
    rw [GenTree.properAncestor_iff] at hanc
    cases hanc with
    | single h1 =>
      rw [hpar, Option.some.injEq] at h1; subst h1
      exact (unblocked_iff s.Λ s.T p).mp hp_unb ((blocked_iff s.Λ s.T p).mpr (Or.inl hzdir))
    | tail hprev h2 =>
      rw [hpar, Option.some.injEq] at h2; subst h2
      exact (unblocked_iff s.Λ s.T p).mp hp_unb
        ((blocked_iff s.Λ s.T p).mpr (Or.inr ((indirectlyBlocked_iff s.Λ s.T p).mpr
          ⟨z, (GenTree.properAncestor_iff s.T z p).mpr hprev, hzdir⟩)))
  rw [eligibleAgBoxTarget_iff]
  by_cases hdir : DirectlyBlocked s.Λ s.T u
  · exact Or.inr ⟨s.verts_disj u hu, hdir, hnot_ind⟩
  · refine Or.inl ((isActiveUnblocked_iff s.Λ s.T s.ioa s.anchor u).mpr ⟨s.verts_sub hu, ?_⟩)
    simp [s.verts_disj u hu, unblocked_iff, blocked_iff, hdir, hnot_ind]

private theorem unique_root_child_of_key {n k w₀ : ℕ} {φ₀ : Formula n}
    (s : SearchState n k w₀ φ₀) (key : ChildKey n)
    (hroot : ∀ u ∈ s.T.vertices, ∀ p, s.T.parent u = some p → s.childKey u = some key → p = w₀) :
    (s.T.vertices.filter (fun u ↦ s.childKey u = some key)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro u₁ hu₁ u₂ hu₂
  simp only [Finset.mem_filter] at hu₁ hu₂
  have hne₁ : u₁ ≠ w₀ := fun hEq ↦ by rw [hEq, s.childKey_root] at hu₁; cases hu₁.2
  have hne₂ : u₂ ≠ w₀ := fun hEq ↦ by rw [hEq, s.childKey_root] at hu₂; cases hu₂.2
  rcases s.child_spec u₁ hu₁.1 hne₁ with ⟨p₁, _, _, _, hp₁, _⟩
  rcases s.child_spec u₂ hu₂.1 hne₂ with ⟨p₂, _, _, _, hp₂, _⟩
  have heq₁ : p₁ = w₀ := hroot u₁ hu₁.1 p₁ hp₁ hu₁.2
  have heq₂ : p₂ = w₀ := hroot u₂ hu₂.1 p₂ hp₂ hu₂.2
  exact s.child_inj u₁ hu₁.1 hne₁ u₂ hu₂.1 hne₂
    (by rw [hp₁, hp₂, heq₁, heq₂]) (by rw [hu₁.2, hu₂.2])

/-- `lem:termination-label-intro` bounds on any reachable `SearchState`:
(1) at most 1 `box`-child per subformula, (2) at most 1 `ought`-child per `(i, ψ)`,
(3) at most 1 `d2`-child per agent `i`, (4) at most `maxTreeVerts n φ₀` `[i]`-children,
and (5) at most `maxIoaVerts n φ₀` `Ioa^T`-labels. -/
theorem label_intro_bounds {n k w₀ : ℕ} {φ₀ : Formula n} (s : SearchState n k w₀ φ₀) :
    (∀ ψ : Formula n, (s.T.vertices.filter (fun u ↦ s.childKey u = some (.box ψ))).card ≤ 1) ∧
    (∀ (i : Fin n) (ψ : Formula n),
      (s.T.vertices.filter (fun u ↦ s.childKey u = some (.ought i ψ))).card ≤ 1) ∧
    (∀ i : Fin n, (s.T.vertices.filter (fun u ↦ s.childKey u = some (.d2 i))).card ≤ 1) ∧
    (s.T.vertices.filter (fun u ↦ (s.childKey u).any ChildKey.isAgBox)).card ≤
        maxTreeVerts n φ₀ ∧
    s.ioa.card ≤ maxIoaVerts n φ₀ := by
  refine ⟨?_, ?_, ?_, ?_, s.ioa_card_le⟩
  · intro ψ
    exact s.unique_root_child_of_key (.box ψ)
      (fun u hu p hp hk ↦ (s.child_witness u hu p _ hp hk).1)
  · intro i ψ
    exact s.unique_root_child_of_key (.ought i ψ)
      (fun u hu p hp hk ↦ (s.child_witness u hu p _ hp hk).1)
  · intro i
    exact s.unique_root_child_of_key (.d2 i)
      (fun u hu p hp hk ↦ (s.child_witness u hu p _ hp hk).1)
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans s.vertices_card_le

end SearchState

end

end Papers.arxiv_2402_03148
