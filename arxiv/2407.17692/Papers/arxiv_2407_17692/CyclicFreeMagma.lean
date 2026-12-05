module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Papers.arxiv_2407_17692.Unidecomposable

/-!
# The Cyclic Free Magma, Subtree Partial Order, and Catalan Enumeration

This module formalizes the cyclic free magma `FreeAddMagma Unit`, its subtree partial order,
dyadic and left/right comb tree families, and Catalan enumeration of homogeneous slices in
Section 2 of Carles Cardó, *Arithmetic and $k$-maximality of the cyclic
free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.instOneUnit`,
  `Papers.arxiv_2407_17692.FreeAddMagma.one_def`,
  `Papers.arxiv_2407_17692.FreeAddMagma.le_add_left`,
  `Papers.arxiv_2407_17692.FreeAddMagma.le_add_right`,
  `Papers.arxiv_2407_17692.FreeAddMagma.ImmChild`,
  `Papers.arxiv_2407_17692.FreeAddMagma.instPartialOrderUnit`,
  `Papers.arxiv_2407_17692.FreeAddMagma.instWellFoundedLTUnit`
- `Papers.arxiv_2407_17692.FreeAddMagma.two`,
  `Papers.arxiv_2407_17692.FreeAddMagma.dyadicTree`,
  `Papers.arxiv_2407_17692.FreeAddMagma.leftComb`,
  `Papers.arxiv_2407_17692.FreeAddMagma.rightComb`
- `Papers.arxiv_2407_17692.FreeAddMagma.lengthSlice`,
  `Papers.arxiv_2407_17692.FreeAddMagma.equivBinaryTreeUnit`,
  `Papers.arxiv_2407_17692.FreeAddMagma.univLengthFinset`,
  `Papers.arxiv_2407_17692.FreeAddMagma.card_univLengthFinset`

## Source correspondence

- `\label{FreeMagma}`: `FreeAddMagma.instOneUnit`, `FreeAddMagma.ImmChild`,
  `FreeAddMagma.instPartialOrderUnit`, `FreeAddMagma.dyadicTree`, `FreeAddMagma.leftComb`,
  `FreeAddMagma.rightComb`, `FreeAddMagma.lengthSlice`, `FreeAddMagma.univLengthFinset`,
  `FreeAddMagma.card_univLengthFinset`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

/-! ### Part 5: The cyclic free magma `FreeAddMagma Unit` -/

namespace FreeAddMagma
open _root_.FreeAddMagma

section CyclicOrderAndTrees

/-- The unique generator `1 := FreeAddMagma.of ()` of the cyclic free magma `FreeAddMagma Unit`. -/
scoped instance instOneUnit : One (FreeAddMagma Unit) := ⟨of ()⟩

theorem one_def : (1 : FreeAddMagma Unit) = of () := rfl

@[scoped simp]
theorem of_unit_eq_one (u : Unit) : of u = (1 : FreeAddMagma Unit) := rfl

@[simp]
theorem length_one : (1 : FreeAddMagma Unit).length = 1 := rfl

@[simp]
theorem add_ne_one (x y : FreeAddMagma Unit) : x + y ≠ 1 := add_ne_of x y ()

@[simp]
theorem one_ne_add (x y : FreeAddMagma Unit) : (1 : FreeAddMagma Unit) ≠ x + y := of_ne_add () x y

/-- An element of `FreeAddMagma Unit` has length `1` if and only if it equals `1`. -/
theorem length_eq_one_iff {x : FreeAddMagma Unit} : x.length = 1 ↔ x = 1 := by
  refine FreeAddMagma.recOnAdd x (fun u ↦ by simp) fun y z _ _ ↦ ?_
  have hy := length_pos y
  have hz := length_pos z
  simp only [length_add, add_ne_one, iff_false]
  omega

/-- Every element of `FreeAddMagma Unit` is either `1` or a sum `y + z`. -/
theorem eq_one_or_exists_add (x : FreeAddMagma Unit) :
    x = 1 ∨ ∃ y z : FreeAddMagma Unit, x = y + z := by
  cases x with
  | of u => exact Or.inl rfl
  | add y z => exact Or.inr ⟨y, z, rfl⟩

/-- An element of `FreeAddMagma Unit` is distinct from `1` if and only if its length is at least
`2`. -/
theorem ne_one_iff_two_le_length {x : FreeAddMagma Unit} : x ≠ 1 ↔ 2 ≤ x.length := by
  have hx := length_pos x
  rw [ne_eq, ← length_eq_one_iff]
  omega

/-- Immediate summand relation $z \to z'$ on `FreeAddMagma Unit`: `z = x + y` and `z'` is either
`x` or `y`. -/
def ImmChild (z z' : FreeAddMagma Unit) : Prop :=
  ∃ x y : FreeAddMagma Unit, z = x + y ∧ (z' = x ∨ z' = y)

theorem immChild_def (z z' : FreeAddMagma Unit) :
    ImmChild z z' = (∃ x y : FreeAddMagma Unit, z = x + y ∧ (z' = x ∨ z' = y)) := rfl

@[simp, grind =]
theorem immChild_iff {z z' : FreeAddMagma Unit} :
    ImmChild z z' ↔ ∃ x y : FreeAddMagma Unit, z = x + y ∧ (z' = x ∨ z' = y) := Iff.rfl

/-- Left summand step `(x + y) → x`. -/
theorem immChild_add_left (x y : FreeAddMagma Unit) : ImmChild (x + y) x := ⟨x, y, rfl, Or.inl rfl⟩

/-- Right summand step `(x + y) → y`. -/
theorem immChild_add_right (x y : FreeAddMagma Unit) : ImmChild (x + y) y :=
  ⟨x, y, rfl, Or.inr rfl⟩

/-- Every immediate summand has strictly smaller length. -/
theorem length_lt_of_immChild {z z' : FreeAddMagma Unit} (h : ImmChild z z') :
    z'.length < z.length := by
  rcases h with ⟨x, y, rfl, rfl | rfl⟩
  · have hy := length_pos y
    simp only [length_add]
    omega
  · have hx := length_pos x
    simp only [length_add]
    omega

private theorem eq_or_length_lt_of_reflTransGen_immChild {y x : FreeAddMagma Unit}
    (h : Relation.ReflTransGen ImmChild y x) : x = y ∨ x.length < y.length := by
  induction h with
  | refl => exact Or.inl rfl
  | tail hab hbc ih =>
    have hlt := length_lt_of_immChild hbc
    rcases ih with rfl | hlt'
    · exact Or.inr hlt
    · exact Or.inr (Nat.lt_trans hlt hlt')

/-- Subtree partial order on `FreeAddMagma Unit`, where `x ≤ y` means `y` reduces to `x` under the
reflexive-transitive closure of `ImmChild`. -/
scoped instance instPartialOrderUnit : PartialOrder (FreeAddMagma Unit) where
  le x y := Relation.ReflTransGen ImmChild y x
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ hxy hyz := Relation.ReflTransGen.trans hyz hxy
  le_antisymm x y hxy hyx := by
    rcases eq_or_length_lt_of_reflTransGen_immChild hxy with rfl | h1
    · rfl
    · rcases eq_or_length_lt_of_reflTransGen_immChild hyx with h | h2
      · exact h.symm
      · exact (Nat.lt_asymm h1 h2).elim

theorem le_iff_reflTransGen_immChild {x y : FreeAddMagma Unit} :
    x ≤ y ↔ Relation.ReflTransGen ImmChild y x := Iff.rfl

/-- `1` is the minimum element of `FreeAddMagma Unit`. -/
@[simp]
theorem one_le (x : FreeAddMagma Unit) : 1 ≤ x := by
  induction x with
  | ih1 u => exact le_rfl
  | ih2 a b iha _ =>
    exact iha.trans (Relation.ReflTransGen.single (immChild_add_left a b))

/-- Left summand inequality `x ≤ x + y`. -/
theorem le_add_left (x y : FreeAddMagma Unit) : x ≤ x + y :=
  Relation.ReflTransGen.single (immChild_add_left x y)

/-- Right summand inequality `y ≤ x + y`. -/
theorem le_add_right (x y : FreeAddMagma Unit) : y ≤ x + y :=
  Relation.ReflTransGen.single (immChild_add_right x y)

/-- Monotonicity of length with respect to the subtree partial order. -/
theorem length_le_of_le {x y : FreeAddMagma Unit} (h : x ≤ y) : x.length ≤ y.length := by
  rcases eq_or_length_lt_of_reflTransGen_immChild h with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt hlt

/-- Strict monotonicity of length with respect to `<` on `FreeAddMagma Unit`. -/
theorem length_lt_of_lt {x y : FreeAddMagma Unit} (h : x < y) : x.length < y.length := by
  rcases eq_or_length_lt_of_reflTransGen_immChild h.le with rfl | hlt
  · exact (lt_irrefl _ h).elim
  · exact hlt

/-- Strict left summand inequality `x < x + y`. -/
theorem lt_add_left (x y : FreeAddMagma Unit) : x < x + y :=
  lt_of_le_of_ne (le_add_left x y) fun h ↦ by
    have hlen := congrArg length h
    have hy := length_pos y
    simp only [length_add] at hlen
    omega

/-- Strict right summand inequality `y < x + y`. -/
theorem lt_add_right (x y : FreeAddMagma Unit) : y < x + y :=
  lt_of_le_of_ne (le_add_right x y) fun h ↦ by
    have hlen := congrArg length h
    have hx := length_pos x
    simp only [length_add] at hlen
    omega

/-- Subtree characterization at a sum: `u ≤ x + y` iff `u = x + y`, `u ≤ x`, or `u ≤ y`. -/
theorem le_add_iff {u x y : FreeAddMagma Unit} :
    u ≤ x + y ↔ u = x + y ∨ u ≤ x ∨ u ≤ y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [le_iff_reflTransGen_immChild, Relation.ReflTransGen.cases_head_iff] at h
    rcases h with h | ⟨c, hc, hcu⟩
    · exact Or.inl h.symm
    · rcases hc with ⟨x', y', hxy, rfl | rfl⟩
      · obtain ⟨rfl, rfl⟩ := add_inj.mp hxy
        exact Or.inr (Or.inl hcu)
      · obtain ⟨rfl, rfl⟩ := add_inj.mp hxy
        exact Or.inr (Or.inr hcu)
  · rintro (rfl | hux | huy)
    · exact le_rfl
    · exact hux.trans (le_add_left x y)
    · exact huy.trans (le_add_right x y)

/-- The strict subtree order `<` on `FreeAddMagma Unit` is well-founded. -/
scoped instance instWellFoundedLTUnit : WellFoundedLT (FreeAddMagma Unit) :=
  Subrelation.wf (fun {_ _} h ↦ length_lt_of_lt h) (InvImage.wf length wellFounded_lt)

/-- The element `2 := 1 + 1` of `FreeAddMagma Unit`. -/
def two : FreeAddMagma Unit := 1 + 1

theorem two_def : (two : FreeAddMagma Unit) = 1 + 1 := rfl

@[simp]
theorem length_two : two.length = 2 := rfl

/-- Full symmetric binary trees $2^k$ in `FreeAddMagma Unit`: `dyadicTree 0 = 1` and
`dyadicTree (k + 1) = dyadicTree k + dyadicTree k`. -/
def dyadicTree : ℕ → FreeAddMagma Unit
  | 0 => 1
  | k + 1 => dyadicTree k + dyadicTree k

@[simp]
theorem dyadicTree_zero : dyadicTree 0 = 1 := rfl

theorem dyadicTree_succ (k : ℕ) : dyadicTree (k + 1) = dyadicTree k + dyadicTree k := rfl

@[simp]
theorem dyadicTree_one : dyadicTree 1 = two := rfl

@[simp]
theorem length_dyadicTree (k : ℕ) : (dyadicTree k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dyadicTree_succ, length_add, ih, Nat.pow_succ]
    omega

/-- Left-comb trees $n_-$ in `FreeAddMagma Unit`, with `leftComb 1 = 1` and
`leftComb (n + 1) = leftComb n + 1` for `n ≥ 1` (and `leftComb 0 = 1`). -/
def leftComb : ℕ → FreeAddMagma Unit
  | 0 => 1
  | 1 => 1
  | n + 2 => leftComb (n + 1) + 1

@[simp]
theorem leftComb_zero : leftComb 0 = 1 := rfl

@[simp]
theorem leftComb_one : leftComb 1 = 1 := rfl

theorem leftComb_add_two (n : ℕ) : leftComb (n + 2) = leftComb (n + 1) + 1 := rfl

@[simp]
theorem leftComb_two_eq_two : leftComb 2 = two := rfl

/-- Recursion step `(n + 1)_- = n_- + 1` for `1 ≤ n`. -/
theorem leftComb_succ_of_pos {n : ℕ} (hn : 1 ≤ n) : leftComb (n + 1) = leftComb n + 1 := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- `leftComb n` has length `n` for all `1 ≤ n`. -/
theorem length_leftComb {n : ℕ} (hn : 1 ≤ n) : (leftComb n).length = n := by
  induction n with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero => rfl
    | succ k => rw [leftComb_add_two, length_add, ihm (Nat.succ_pos k), length_one]

/-- `leftComb` is injective on `Set.Ici 1`. -/
theorem leftComb_injOn : Set.InjOn leftComb (Set.Ici 1) :=
  fun m hm n hn hmn ↦ by rw [← length_leftComb hm, hmn, length_leftComb hn]

/-- Right-comb trees $n_+$ in `FreeAddMagma Unit`, with `rightComb 1 = 1` and
`rightComb (n + 1) = 1 + rightComb n` for `n ≥ 1` (and `rightComb 0 = 1`). -/
def rightComb : ℕ → FreeAddMagma Unit
  | 0 => 1
  | 1 => 1
  | n + 2 => 1 + rightComb (n + 1)

@[simp]
theorem rightComb_zero : rightComb 0 = 1 := rfl

@[simp]
theorem rightComb_one : rightComb 1 = 1 := rfl

theorem rightComb_add_two (n : ℕ) : rightComb (n + 2) = 1 + rightComb (n + 1) := rfl

@[simp]
theorem rightComb_two_eq_two : rightComb 2 = two := rfl

/-- Recursion step `(n + 1)_+ = 1 + n_+` for `1 ≤ n`. -/
theorem rightComb_succ_of_pos {n : ℕ} (hn : 1 ≤ n) : rightComb (n + 1) = 1 + rightComb n := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- `rightComb n` has length `n` for all `1 ≤ n`. -/
theorem length_rightComb {n : ℕ} (hn : 1 ≤ n) : (rightComb n).length = n := by
  induction n with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero => rfl
    | succ k =>
      rw [rightComb_add_two, length_add, length_one, ihm (Nat.succ_pos k)]
      omega

/-- `rightComb` is injective on `Set.Ici 1`. -/
theorem rightComb_injOn : Set.InjOn rightComb (Set.Ici 1) :=
  fun m hm n hn hmn ↦ by rw [← length_rightComb hm, hmn, length_rightComb hn]

end CyclicOrderAndTrees

section CatalanEnumeration

/-- Homogeneous slice `(X)_n = {x ∈ X | x.length = n}` of a subset `X` of `FreeAddMagma Unit`. -/
def lengthSlice (X : Set (FreeAddMagma Unit)) (n : ℕ) : Set (FreeAddMagma Unit) :=
  {x ∈ X | x.length = n}

theorem lengthSlice_def (X : Set (FreeAddMagma Unit)) (n : ℕ) :
    lengthSlice X n = {x ∈ X | x.length = n} := rfl

@[simp, grind =]
theorem mem_lengthSlice_iff {X : Set (FreeAddMagma Unit)} {n : ℕ} {x : FreeAddMagma Unit} :
    x ∈ lengthSlice X n ↔ x ∈ X ∧ x.length = n := Iff.rfl

@[simp]
theorem lengthSlice_zero (X : Set (FreeAddMagma Unit)) : lengthSlice X 0 = ∅ := by
  ext x
  have hx := length_pos x
  simp only [mem_lengthSlice_iff, Set.mem_empty_iff_false, iff_false]
  omega

/-- Canonical bijection between elements of the cyclic free magma `FreeAddMagma Unit` and rooted
planar binary trees `BinaryTree Unit`, sending `1` to `BinaryTree.nil` and `x + y` to
`BinaryTree.node () x y`. -/
def equivBinaryTreeUnit : FreeAddMagma Unit ≃ BinaryTree Unit where
  toFun x := FreeAddMagma.rec (fun _ ↦ .nil) (fun _ _ l r ↦ .node () l r) x
  invFun t := BinaryTree.rec 1 (fun _ _ _ l r ↦ l + r) t
  left_inv x := by
    induction x with
    | ih1 u => rfl
    | ih2 a b iha ihb =>
      change BinaryTree.rec 1 (fun _ _ _ l r ↦ l + r)
          (.node () (FreeAddMagma.rec _ _ a) (FreeAddMagma.rec _ _ b)) = a + b
      exact congrArg₂ (· + ·) iha ihb
  right_inv t := by
    induction t with
    | nil => rfl
    | node u l r ihl ihr =>
      cases u
      exact congrArg₂ (BinaryTree.node ()) ihl ihr

@[simp]
theorem equivBinaryTreeUnit_one : equivBinaryTreeUnit 1 = .nil := rfl

@[simp]
theorem equivBinaryTreeUnit_add (x y : FreeAddMagma Unit) :
    equivBinaryTreeUnit (x + y) = .node () (equivBinaryTreeUnit x) (equivBinaryTreeUnit y) := rfl

@[simp]
theorem equivBinaryTreeUnit_symm_nil : equivBinaryTreeUnit.symm .nil = 1 := rfl

@[simp]
theorem equivBinaryTreeUnit_symm_node (u : Unit) (l r : BinaryTree Unit) :
    equivBinaryTreeUnit.symm (.node u l r) =
      equivBinaryTreeUnit.symm l + equivBinaryTreeUnit.symm r := rfl

/-- An element of `FreeAddMagma Unit` of length `n` corresponds to a binary tree with `n - 1`
internal nodes: `(equivBinaryTreeUnit x).numNodes + 1 = x.length`. -/
@[simp]
theorem numNodes_equivBinaryTreeUnit_add_one (x : FreeAddMagma Unit) :
    (equivBinaryTreeUnit x).numNodes + 1 = x.length := by
  induction x with
  | ih1 u => rfl
  | ih2 a b iha ihb =>
    simp only [equivBinaryTreeUnit_add, BinaryTree.numNodes, length_add]
    omega

/-- Finite set of all elements of `FreeAddMagma Unit` of length `n`. -/
def univLengthFinset : ℕ → Finset (FreeAddMagma Unit)
  | 0 => ∅
  | n + 1 => (BinaryTree.treesOfNumNodesEq n).map equivBinaryTreeUnit.symm.toEmbedding

@[simp]
theorem univLengthFinset_zero : univLengthFinset 0 = ∅ := rfl

@[simp, grind =]
theorem mem_univLengthFinset {n : ℕ} {x : FreeAddMagma Unit} :
    x ∈ univLengthFinset n ↔ x.length = n := by
  cases n with
  | zero =>
    have hx := length_pos x
    simp only [univLengthFinset_zero, Finset.notMem_empty, false_iff]
    omega
  | succ k =>
    simp only [univLengthFinset, Finset.mem_map_equiv, Equiv.symm_symm,
      BinaryTree.mem_treesOfNumNodesEq]
    have h := numNodes_equivBinaryTreeUnit_add_one x
    omega

@[simp, norm_cast]
theorem coe_univLengthFinset (n : ℕ) :
    (univLengthFinset n : Set (FreeAddMagma Unit)) = lengthSlice Set.univ n := by
  ext x
  simp

/-- Every homogeneous slice `lengthSlice X n` in `FreeAddMagma Unit` is finite. -/
theorem finite_lengthSlice (X : Set (FreeAddMagma Unit)) (n : ℕ) :
    (lengthSlice X n).Finite :=
  (univLengthFinset n).finite_toSet.subset fun _ hx ↦ mem_univLengthFinset.mpr hx.2

/-- For every `1 ≤ n`, the number of elements in `FreeAddMagma Unit` of length `n` equals the
Catalan number `catalan (n - 1)`. -/
theorem card_univLengthFinset {n : ℕ} (hn : 1 ≤ n) :
    (univLengthFinset n).card = catalan (n - 1) := by
  cases n with
  | zero => omega
  | succ k => simp [univLengthFinset, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- Concrete check `|(\mathbb{M})_1| = 1`. -/
theorem card_univLengthFinset_one : (univLengthFinset 1).card = 1 := by
  rw [card_univLengthFinset (by omega)]
  exact catalan_zero

/-- Concrete check `|(\mathbb{M})_2| = 1`. -/
theorem card_univLengthFinset_two : (univLengthFinset 2).card = 1 := by
  rw [card_univLengthFinset (by omega)]
  exact catalan_one

/-- Concrete check `|(\mathbb{M})_3| = 2`. -/
theorem card_univLengthFinset_three : (univLengthFinset 3).card = 2 := by
  rw [card_univLengthFinset (by omega)]
  exact catalan_two

/-- Concrete check `|(\mathbb{M})_4| = 5`. -/
theorem card_univLengthFinset_four : (univLengthFinset 4).card = 5 := by
  rw [card_univLengthFinset (by omega)]
  exact catalan_three

/-- Concrete check `|(\mathbb{M})_5| = 14`. -/
theorem card_univLengthFinset_five : (univLengthFinset 5).card = 14 := by
  rw [card_univLengthFinset (by omega)]
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

/-- Explicit enumeration $(\mathbb{M})_1 = \{1\}$. -/
theorem univLengthFinset_one : univLengthFinset 1 = {1} := by
  ext x
  simp [length_eq_one_iff]

/-- Explicit enumeration $(\mathbb{M})_2 = \{2\}$. -/
theorem univLengthFinset_two : univLengthFinset 2 = {two} :=
  (Finset.eq_of_subset_of_card_le (by intro x hx; simp_all)
    (by rw [card_univLengthFinset_two]; decide)).symm

/-- Explicit enumeration $(\mathbb{M})_3 = \{3_-, 3_+\}$. -/
theorem univLengthFinset_three : univLengthFinset 3 = {leftComb 3, rightComb 3} :=
  (Finset.eq_of_subset_of_card_le
    (by
      rintro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_univLengthFinset.mpr rfl)
    (by rw [card_univLengthFinset_three]; decide)).symm

/-- Explicit enumeration $(\mathbb{M})_4 = \{4_-, 1 + 3_-, 2^2, 3_+ + 1, 4_+\}$. -/
theorem univLengthFinset_four :
    univLengthFinset 4 =
      {leftComb 4, 1 + leftComb 3, dyadicTree 2, rightComb 3 + 1, rightComb 4} :=
  (Finset.eq_of_subset_of_card_le
    (by
      rintro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [mem_univLengthFinset] <;> rfl)
    (by rw [card_univLengthFinset_four]; decide)).symm

end CatalanEnumeration

end FreeAddMagma

end Papers.arxiv_2407_17692
