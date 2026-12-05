module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Alexis de Colnet, Friedrich
   Slivovsky, Stefan Szeider, "Hardness of Random Reordered Encodings of Parity for Resolution
   and CDCL", arXiv:2402.00542, https://arxiv.org/abs/2402.00542. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00542.ParityFormulas
public import Papers.arxiv_2402_00542.Switching
public import Mathlib.Data.Nat.Log

/-!
# Binary Parity Trees, Balanced Shapes, and Swap Decompositions

This module provides the shared tree-reordering data structures used by both the DRAT⁻/DRAT
reordering proof (`Reordering`) and the Extended Resolution reordering proof (`ReorderingER`):

* `ParityTree`: rooted binary XOR trees over `Literal V` leaves and internal Tseitin variables `V`,
  with `rootLit`, `clauses`, `treeCNF`, `leaves`, `auxVars`, `depth`, `size`, `nonLeftSpine`,
  `IsLeftComb`, `SameShape`, and `Valid`.
* `buildBalShape`: balanced binary tree skeleton of size `m ≥ 1` and depth `≤ Nat.log 2 m + 1`.
* `buildLeftComb` & `leftComb_treeCNF_perm_parityChain`: exact equivalence between left combs and
  `parityChain`.
* `pathToIdx`, `setLeaf`, `getLeaf`, and `exists_swap_list_perm`: root-to-leaf path indexing and
  `≤ N`-swap selection-sort decomposition of any permutation `π ∈ Equiv.Perm (Fin N)`.
-/

public section

namespace Papers.arxiv_2402_00542

open Cslib Cslib.Logic.PL

/-! ### Binary Parity Trees, Shapes, and Paths -/

section ParityTrees

variable {V : Type*}

/-- A rooted binary XOR tree with literal leaves and internal Tseitin variables. -/
inductive ParityTree (V : Type*) where
  /-- Leaf holding a literal. -/
  | leaf (l : Literal V)
  /-- Internal XOR node computing `aux = left.rootLit ⊕ right.rootLit`. -/
  | node (left right : ParityTree V) (aux : V)

namespace ParityTree

/-- Root literal of a `ParityTree`: the leaf literal or `(aux, true)` at an internal node. -/
@[expose] def rootLit : ParityTree V → Literal V
  | .leaf l => l
  | .node _ _ p => (p, true)

/-- CNF clauses defining every internal node of a `ParityTree`. -/
@[expose] def clauses : ParityTree V → CNF V
  | .leaf _ => []
  | .node L R p => xor3 L.rootLit R.rootLit (p, true) ++ L.clauses ++ R.clauses

/-- Complete CNF of a `ParityTree` together with two top literals `(q₁, q₂)`. -/
@[expose] def treeCNF (t : ParityTree V) (q₁ q₂ : Literal V) : CNF V :=
  xor3 t.rootLit q₁ q₂ ++ t.clauses

/-- In-order list of leaf literals of a `ParityTree`. -/
@[expose] def leaves : ParityTree V → List (Literal V)
  | .leaf l => [l]
  | .node L R _ => L.leaves ++ R.leaves

/-- List of internal auxiliary variables of a `ParityTree`. -/
@[expose] def auxVars : ParityTree V → List V
  | .leaf _ => []
  | .node L R p => p :: (L.auxVars ++ R.auxVars)

/-- Height (depth) of a `ParityTree`. -/
@[expose] def depth : ParityTree V → ℕ
  | .leaf _ => 0
  | .node L R _ => max L.depth R.depth + 1

/-- Number of leaves of a `ParityTree` (`= t.leaves.length`). -/
@[expose] def size : ParityTree V → ℕ
  | .leaf _ => 1
  | .node L R _ => L.size + R.size

/-- Potential measuring distance from a left comb: number of internal nodes off the left spine. -/
@[expose] def nonLeftSpine : ParityTree V → ℕ
  | .leaf _ => 0
  | .node L R _ => L.nonLeftSpine + R.auxVars.length

/-- Predicate that a `ParityTree` is a left comb (every right child is a leaf). -/
@[expose] def IsLeftComb : ParityTree V → Prop
  | .leaf _ => True
  | .node L (.leaf _) _ => L.IsLeftComb
  | .node _ (.node _ _ _) _ => False

/-- Two parity trees (possibly over different variable types) have identical binary-tree shape. -/
@[expose] def SameShape {W : Type*} : ParityTree V → ParityTree W → Prop
  | .leaf _, .leaf _ => True
  | .node L₁ R₁ _, .node L₂ R₂ _ => L₁.SameShape L₂ ∧ R₁.SameShape R₂
  | _, _ => False

/-- Structural validity of a `ParityTree`: pairwise distinct internal variables, pairwise distinct
leaf variables, and disjointness between internal and leaf variables. -/
@[expose] def Valid (t : ParityTree V) : Prop :=
  t.auxVars.Nodup ∧ (t.leaves.map Prod.fst).Nodup ∧
    ∀ p ∈ t.auxVars, ∀ l ∈ t.leaves, p ≠ l.1

@[simp] theorem rootLit_leaf (l : Literal V) : (ParityTree.leaf l).rootLit = l := rfl
@[simp] theorem rootLit_node (L R : ParityTree V) (p : V) :
    (ParityTree.node L R p).rootLit = (p, true) := rfl
@[simp] theorem clauses_leaf (l : Literal V) : (ParityTree.leaf l).clauses = [] := rfl
@[simp] theorem clauses_node (L R : ParityTree V) (p : V) :
    (ParityTree.node L R p).clauses =
      xor3 L.rootLit R.rootLit (p, true) ++ L.clauses ++ R.clauses := rfl
theorem treeCNF_eq (t : ParityTree V) (q₁ q₂ : Literal V) :
    t.treeCNF q₁ q₂ = xor3 t.rootLit q₁ q₂ ++ t.clauses := rfl
@[simp] theorem leaves_leaf (l : Literal V) : (ParityTree.leaf l).leaves = [l] := rfl
@[simp] theorem leaves_node (L R : ParityTree V) (p : V) :
    (ParityTree.node L R p).leaves = L.leaves ++ R.leaves := rfl
@[simp] theorem auxVars_leaf (l : Literal V) : (ParityTree.leaf l).auxVars = [] := rfl
@[simp] theorem auxVars_node (L R : ParityTree V) (p : V) :
    (ParityTree.node L R p).auxVars = p :: (L.auxVars ++ R.auxVars) := rfl
@[simp] theorem depth_leaf (l : Literal V) : (ParityTree.leaf l).depth = 0 := rfl
@[simp] theorem depth_node (L R : ParityTree V) (p : V) :
    (ParityTree.node L R p).depth = max L.depth R.depth + 1 := rfl
@[simp] theorem size_leaf (l : Literal V) : (ParityTree.leaf l).size = 1 := rfl
@[simp] theorem size_node (L R : ParityTree V) (p : V) :
    (ParityTree.node L R p).size = L.size + R.size := rfl
@[simp] theorem nonLeftSpine_leaf (l : Literal V) : (ParityTree.leaf l).nonLeftSpine = 0 := rfl
@[simp] theorem nonLeftSpine_node (L R : ParityTree V) (p : V) :
    (ParityTree.node L R p).nonLeftSpine = L.nonLeftSpine + R.auxVars.length := rfl

theorem length_leaves (t : ParityTree V) : t.leaves.length = t.size := by
  induction t with
  | leaf _ => rfl
  | node L R _ ihL ihR => simp [leaves, size, ihL, ihR]

theorem length_auxVars_add_one (t : ParityTree V) : t.auxVars.length + 1 = t.size := by
  induction t with
  | leaf _ => rfl
  | node L R _ ihL ihR => simp [auxVars, size]; omega

theorem size_pos (t : ParityTree V) : 0 < t.size := by
  induction t with
  | leaf _ => simp [size]
  | node _ _ _ ihL _ => simp [size]; omega

theorem nonLeftSpine_le_auxVars (t : ParityTree V) : t.nonLeftSpine ≤ t.auxVars.length := by
  induction t with
  | leaf _ => simp [nonLeftSpine, auxVars]
  | node L R _ ihL _ => simp [nonLeftSpine, auxVars]; omega

theorem SameShape.size_eq {W : Type*} {t₁ : ParityTree V} {t₂ : ParityTree W}
    (h : t₁.SameShape t₂) : t₁.size = t₂.size := by
  induction t₁ generalizing t₂ with
  | leaf _ => cases t₂ with | leaf _ => rfl | node _ _ _ => exact h.elim
  | node L₁ R₁ _ ihL ihR =>
    cases t₂ with
    | leaf _ => exact h.elim
    | node L₂ R₂ _ => simp [size, ihL h.1, ihR h.2]

theorem SameShape.depth_eq {W : Type*} {t₁ : ParityTree V} {t₂ : ParityTree W}
    (h : t₁.SameShape t₂) : t₁.depth = t₂.depth := by
  induction t₁ generalizing t₂ with
  | leaf _ => cases t₂ with | leaf _ => rfl | node _ _ _ => exact h.elim
  | node L₁ R₁ _ ihL ihR =>
    cases t₂ with
    | leaf _ => exact h.elim
    | node L₂ R₂ _ => simp [depth, ihL h.1, ihR h.2]

theorem SameShape.refl (t : ParityTree V) : t.SameShape t := by
  induction t with
  | leaf _ => trivial
  | node _ _ _ ihL ihR => exact ⟨ihL, ihR⟩

theorem SameShape.trans {W U : Type*} {t₁ : ParityTree V} {t₂ : ParityTree W}
    {t₃ : ParityTree U} (h₁ : t₁.SameShape t₂) (h₂ : t₂.SameShape t₃) : t₁.SameShape t₃ := by
  induction t₁ generalizing t₂ t₃ with
  | leaf _ =>
    cases t₂ with
    | leaf _ => cases t₃ with | leaf _ => trivial | node _ _ _ => exact h₂.elim
    | node _ _ _ => exact h₁.elim
  | node L₁ R₁ _ ihL ihR =>
    cases t₂ with
    | leaf _ => exact h₁.elim
    | node L₂ R₂ _ =>
      cases t₃ with
      | leaf _ => exact h₂.elim
      | node L₃ R₃ _ => exact ⟨ihL h₁.1 h₂.1, ihR h₁.2 h₂.2⟩

/-- Root variable belongs either to `auxVars` (for an internal node) or to `leaves` (for a leaf). -/
theorem rootLit_mem_leaves_or_aux (t : ParityTree V) :
    t.rootLit ∈ t.leaves ∨ t.rootLit.1 ∈ t.auxVars := by
  cases t with
  | leaf l => exact Or.inl (by simp [rootLit, leaves])
  | node _ _ p => exact Or.inr (by simp [rootLit, auxVars])

/-- Every variable occurring in `t.clauses` belongs either to `t.auxVars` or to `t.leaves`. -/
theorem mem_clauses_var (t : ParityTree V) {cl : Clause V} (hcl : cl ∈ t.clauses)
    {l : Literal V} (hl : l ∈ cl) :
    l.1 ∈ t.auxVars ∨ ∃ m ∈ t.leaves, l.1 = m.1 := by
  induction t generalizing cl with
  | leaf _ => simp [clauses] at hcl
  | node L R p ihL ihR =>
    simp only [clauses, List.mem_append] at hcl
    rcases hcl with (hcl | hcl) | hcl
    · obtain ⟨ba, bb, bc, -, rfl⟩ := (mem_xor3_iff _ _ _ _).1 hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rcases L.rootLit_mem_leaves_or_aux with hL | hL
        · exact Or.inr ⟨L.rootLit, List.mem_append_left _ hL, by simp⟩
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa using hL)))
      · rcases R.rootLit_mem_leaves_or_aux with hR | hR
        · exact Or.inr ⟨R.rootLit, List.mem_append_right _ hR, by simp⟩
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa using hR)))
      · exact Or.inl (by simp [auxVars])
    · rcases ihL hcl hl with h | ⟨m, hm, heq⟩
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      · exact Or.inr ⟨m, List.mem_append_left _ hm, heq⟩
    · rcases ihR hcl hl with h | ⟨m, hm, heq⟩
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      · exact Or.inr ⟨m, List.mem_append_right _ hm, heq⟩

/-- Subtree validity for the left child of a valid node. -/
theorem Valid.left {L R : ParityTree V} {p : V} (h : (ParityTree.node L R p).Valid) : L.Valid := by
  rcases h with ⟨haux, hlv, hdisj⟩
  simp only [auxVars, List.nodup_cons, List.nodup_append, leaves, List.map_append] at haux hlv
  refine ⟨haux.2.1, hlv.1, fun q hq l hl =>
    hdisj q (List.mem_cons_of_mem _ (List.mem_append_left _ hq)) l (List.mem_append_left _ hl)⟩

/-- Subtree validity for the right child of a valid node. -/
theorem Valid.right {L R : ParityTree V} {p : V} (h : (ParityTree.node L R p).Valid) : R.Valid := by
  rcases h with ⟨haux, hlv, hdisj⟩
  simp only [auxVars, List.nodup_cons, List.nodup_append, leaves, List.map_append] at haux hlv
  refine ⟨haux.2.2.1, hlv.2.1, fun q hq l hl =>
    hdisj q (List.mem_cons_of_mem _ (List.mem_append_right _ hq)) l (List.mem_append_right _ hl)⟩

/-- Key separation properties at an internal node of a valid `ParityTree`. -/
theorem Valid.node_sep {L R : ParityTree V} {p : V} (h : (ParityTree.node L R p).Valid) :
    p ≠ L.rootLit.1 ∧ p ≠ R.rootLit.1 ∧ L.rootLit.1 ≠ R.rootLit.1 ∧
    (∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ≠ p) ∧
    (∀ cl ∈ R.clauses, ∀ l ∈ cl, l.1 ≠ p) ∧
    (∀ q ∈ L.auxVars, q ≠ p ∧ q ≠ R.rootLit.1 ∧ ∀ cl ∈ R.clauses, ∀ l ∈ cl, l.1 ≠ q) ∧
    (∀ q ∈ R.auxVars, q ≠ p ∧ q ≠ L.rootLit.1 ∧ ∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ≠ q) := by
  rcases h with ⟨haux, hlv, hdisj⟩
  simp only [auxVars, List.nodup_cons, List.mem_append, not_or, List.nodup_append,
    leaves, List.map_append] at haux hlv
  have hpL : p ≠ L.rootLit.1 := by
    rcases L.rootLit_mem_leaves_or_aux with hL | hL
    · exact hdisj p List.mem_cons_self _ (List.mem_append_left _ hL)
    · exact fun heq => haux.1.1 (heq ▸ hL)
  have hpR : p ≠ R.rootLit.1 := by
    rcases R.rootLit_mem_leaves_or_aux with hR | hR
    · exact hdisj p List.mem_cons_self _ (List.mem_append_right _ hR)
    · exact fun heq => haux.1.2 (heq ▸ hR)
  have hLR : L.rootLit.1 ≠ R.rootLit.1 := by
    rcases L.rootLit_mem_leaves_or_aux with hL | hL <;>
    rcases R.rootLit_mem_leaves_or_aux with hR | hR
    · exact hlv.2.2 _ (List.mem_map.2 ⟨_, hL, rfl⟩) _ (List.mem_map.2 ⟨_, hR, rfl⟩)
    · exact (hdisj _ (List.mem_cons_of_mem _ (List.mem_append_right _ hR)) _
        (List.mem_append_left _ hL)).symm
    · exact hdisj _ (List.mem_cons_of_mem _ (List.mem_append_left _ hL)) _
        (List.mem_append_right _ hR)
    · exact haux.2.2.2 _ hL _ hR
  have hLcl : ∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ≠ p := fun cl hcl l hl => by
    rcases L.mem_clauses_var hcl hl with h1 | ⟨m, hm, heq⟩
    · exact fun h => haux.1.1 (h ▸ h1)
    · exact fun h =>
        hdisj p List.mem_cons_self m (List.mem_append_left _ hm) (heq.symm.trans h).symm
  have hRcl : ∀ cl ∈ R.clauses, ∀ l ∈ cl, l.1 ≠ p := fun cl hcl l hl => by
    rcases R.mem_clauses_var hcl hl with h1 | ⟨m, hm, heq⟩
    · exact fun h => haux.1.2 (h ▸ h1)
    · exact fun h =>
        hdisj p List.mem_cons_self m (List.mem_append_right _ hm) (heq.symm.trans h).symm
  have hLaux : ∀ q ∈ L.auxVars, q ≠ p ∧ q ≠ R.rootLit.1 ∧
      ∀ cl ∈ R.clauses, ∀ l ∈ cl, l.1 ≠ q := fun q hq => by
    refine ⟨fun h => haux.1.1 (h ▸ hq), ?_, fun cl hcl l hl => ?_⟩
    · rcases R.rootLit_mem_leaves_or_aux with hR | hR
      · exact hdisj q (List.mem_cons_of_mem _ (List.mem_append_left _ hq)) _
          (List.mem_append_right _ hR)
      · exact haux.2.2.2 q hq _ hR
    · rcases R.mem_clauses_var hcl hl with h1 | ⟨m, hm, heq⟩
      · exact (haux.2.2.2 q hq _ h1).symm
      · exact fun h => hdisj q (List.mem_cons_of_mem _ (List.mem_append_left _ hq)) m
          (List.mem_append_right _ hm) (heq.symm.trans h).symm
  have hRaux : ∀ q ∈ R.auxVars, q ≠ p ∧ q ≠ L.rootLit.1 ∧
      ∀ cl ∈ L.clauses, ∀ l ∈ cl, l.1 ≠ q := fun q hq => by
    refine ⟨fun h => haux.1.2 (h ▸ hq), ?_, fun cl hcl l hl => ?_⟩
    · rcases L.rootLit_mem_leaves_or_aux with hL | hL
      · exact hdisj q (List.mem_cons_of_mem _ (List.mem_append_right _ hq)) _
          (List.mem_append_left _ hL)
      · exact (haux.2.2.2 _ hL q hq).symm
    · rcases L.mem_clauses_var hcl hl with h1 | ⟨m, hm, heq⟩
      · exact haux.2.2.2 _ h1 q hq
      · exact fun h => hdisj q (List.mem_cons_of_mem _ (List.mem_append_right _ hq)) m
          (List.mem_append_left _ hm) (heq.symm.trans h).symm
  exact ⟨hpL, hpR, hLR, hLcl, hRcl, hLaux, hRaux⟩

/-- Build a balanced binary tree skeleton of size `m ≥ 1` and depth `≤ Nat.log 2 m + 1`. -/
def buildBalShape : (m : ℕ) → 1 ≤ m → ParityTree Unit
  | 1, _ => .leaf ((), true)
  | m + 2, _ =>
    let half := (m + 2) / 2
    .node (buildBalShape half (by omega)) (buildBalShape (m + 2 - half) (by omega)) ()
termination_by m => m

theorem buildBalShape_size (m : ℕ) (hm : 1 ≤ m) : (buildBalShape m hm).size = m := by
  match m, hm with
  | 1, _ => simp [buildBalShape]
  | m + 2, _ =>
    rw [buildBalShape, size, buildBalShape_size, buildBalShape_size]
    omega
termination_by m

theorem buildBalShape_pow_depth_lt (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (buildBalShape m hm).depth < 2 * m := by
  match m, hm with
  | 1, _ => simp [buildBalShape]
  | m + 2, _ =>
    rw [buildBalShape, depth]
    set half := (m + 2) / 2
    have ihL := buildBalShape_pow_depth_lt half (by omega)
    have ihR := buildBalShape_pow_depth_lt (m + 2 - half) (by omega)
    rw [pow_succ']
    have hL : 2 * 2 ^ (buildBalShape half (by omega)).depth < 2 * (m + 2) := by omega
    have hR : 2 * 2 ^ (buildBalShape (m + 2 - half) (by omega)).depth < 2 * (m + 2) := by
      cases hd : (buildBalShape (m + 2 - half) (by omega)).depth with
      | zero => omega
      | succ k =>
        rw [hd, pow_succ'] at ihR
        rw [pow_succ']
        omega
    rcases le_total (buildBalShape half (by omega)).depth
        (buildBalShape (m + 2 - half) (by omega)).depth with h | h
    · rw [max_eq_right h]; exact hR
    · rw [max_eq_left h]; exact hL
termination_by m

theorem buildBalShape_depth_le (m : ℕ) (hm : 1 ≤ m) :
    (buildBalShape m hm).depth ≤ Nat.log 2 m + 1 := by
  have hlt := buildBalShape_pow_depth_lt m hm
  cases hd : (buildBalShape m hm).depth with
  | zero => omega
  | succ k =>
    rw [hd, pow_succ'] at hlt
    have hlog : k ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega

/-- Build a left comb from a nonempty list of literals and `ls.length - 1` auxiliary variables. -/
def buildLeftComb : (ls : List (Literal V)) → (ts : List V) →
    ls.length = ts.length + 1 → ParityTree V
  | [l], [], _ => .leaf l
  | l₁ :: l₂ :: ls, t :: ts, h =>
    let rec go (acc : ParityTree V) : (rs : List (Literal V)) → (us : List V) →
        rs.length = us.length → ParityTree V
      | [], [], _ => acc
      | r :: rs, u :: us, hr => go (.node acc (.leaf r) u) rs us (by simpa using hr)
    go (.node (.leaf l₁) (.leaf l₂) t) ls ts (by simpa using h)

private theorem buildLeftComb_go_leaves (acc : ParityTree V) (rs : List (Literal V))
    (us : List V) (h : rs.length = us.length) :
    (buildLeftComb.go acc rs us h).leaves = acc.leaves ++ rs := by
  induction rs generalizing acc us with
  | nil => cases us with
    | nil => simp [buildLeftComb.go]
    | cons _ _ => simp at h
  | cons r rs ih => cases us with
    | nil => simp at h
    | cons u us =>
      simp only [buildLeftComb.go, ih, leaves, List.append_assoc, List.singleton_append]

private theorem buildLeftComb_go_auxVars (acc : ParityTree V) (rs : List (Literal V))
    (us : List V) (h : rs.length = us.length) :
    (buildLeftComb.go acc rs us h).auxVars = us.reverse ++ acc.auxVars := by
  induction rs generalizing acc us with
  | nil => cases us with
    | nil => simp [buildLeftComb.go]
    | cons _ _ => simp at h
  | cons r rs ih => cases us with
    | nil => simp at h
    | cons u us =>
      simp only [buildLeftComb.go, ih, auxVars, List.append_nil, List.reverse_cons,
        List.append_assoc, List.singleton_append]

private theorem buildLeftComb_go_isLeftComb (acc : ParityTree V) (hacc : acc.IsLeftComb)
    (rs : List (Literal V)) (us : List V) (h : rs.length = us.length) :
    (buildLeftComb.go acc rs us h).IsLeftComb := by
  induction rs generalizing acc us with
  | nil => cases us with
    | nil => exact hacc
    | cons _ _ => simp at h
  | cons r rs ih => cases us with
    | nil => simp at h
    | cons u us => exact ih (.node acc (.leaf r) u) hacc us _

theorem buildLeftComb_leaves (ls : List (Literal V)) (ts : List V)
    (h : ls.length = ts.length + 1) : (buildLeftComb ls ts h).leaves = ls := by
  match ls, ts, h with
  | [l], [], _ => rfl
  | l₁ :: l₂ :: ls, t :: ts, h =>
    simp [buildLeftComb, buildLeftComb_go_leaves, leaves]

theorem buildLeftComb_auxVars (ls : List (Literal V)) (ts : List V)
    (h : ls.length = ts.length + 1) : (buildLeftComb ls ts h).auxVars = ts.reverse := by
  match ls, ts, h with
  | [l], [], _ => rfl
  | l₁ :: l₂ :: ls, t :: ts, h =>
    simp [buildLeftComb, buildLeftComb_go_auxVars, auxVars]

theorem buildLeftComb_isLeftComb (ls : List (Literal V)) (ts : List V)
    (h : ls.length = ts.length + 1) : (buildLeftComb ls ts h).IsLeftComb := by
  match ls, ts, h with
  | [l], [], _ => trivial
  | l₁ :: l₂ :: ls, t :: ts, h =>
    exact buildLeftComb_go_isLeftComb (.node (.leaf l₁) (.leaf l₂) t) trivial ls ts _

/-- Any left comb `t` of size `m + 2` has `t.rootLit = (T m, true)` and `t.clauses` a `List.Perm`
of the prefix XOR chain of `parityChain (m + 4) X T` when `X` indexes `t.leaves` and `T` indexes
`t.auxVars.reverse`. -/
theorem leftComb_clauses_perm_prefix {m : ℕ} (t : ParityTree V) (hlc : t.IsLeftComb)
    (hsz : t.size = m + 2) (X : Fin (m + 2) → Literal V) (T : Fin (m + 1) → V)
    (hX : ∀ i : Fin (m + 2), t.leaves[i.val]'(by rw [length_leaves]; omega) = X i)
    (hT : ∀ j : Fin (m + 1), t.auxVars.reverse[j.val]'(by
      rw [List.length_reverse]; have := t.length_auxVars_add_one; omega) = T j) :
    t.rootLit = (T ⟨m, by omega⟩, true) ∧
    List.Perm t.clauses
      (xor3 (X ⟨0, by omega⟩) (X ⟨1, by omega⟩) (T ⟨0, by omega⟩, true) ++
        (List.finRange m).flatMap fun j =>
          xor3 (T ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
            (T ⟨j.val + 1, by omega⟩, true)) := by
  induction m generalizing t with
  | zero =>
    cases t with
    | leaf _ => simp [size] at hsz
    | node L R p =>
      cases R with
      | node _ _ _ => exact hlc.elim
      | leaf r =>
        cases L with
        | node L₁ L₂ _ =>
          have h1 := L₁.size_pos; have h2 := L₂.size_pos
          simp [size] at hsz; omega
        | leaf l =>
          have h0 : l = X ⟨0, by omega⟩ := by simpa [leaves] using hX ⟨0, by omega⟩
          have h1 : r = X ⟨1, by omega⟩ := by simpa [leaves] using hX ⟨1, by omega⟩
          have hp : p = T ⟨0, by omega⟩ := by simpa [auxVars] using hT ⟨0, by omega⟩
          simp [rootLit, clauses, h0, h1, hp]
  | succ m ih =>
    cases t with
    | leaf _ => simp [size] at hsz
    | node L R p =>
      cases R with
      | node _ _ _ => exact hlc.elim
      | leaf r =>
        have hLsz : L.size = m + 2 := by simp [size] at hsz; omega
        have hLaux : L.auxVars.length = m + 1 := by have := L.length_auxVars_add_one; omega
        have hLlv : L.leaves.length = m + 2 := by rw [length_leaves]; exact hLsz
        have hp : p = T ⟨m + 1, by omega⟩ := by
          have h := hT ⟨m + 1, by omega⟩
          simp only [auxVars, List.append_nil, List.reverse_cons] at h
          rw [List.getElem_append_right (by rw [List.length_reverse]; omega)] at h
          simpa [List.length_reverse, hLaux] using h
        have hr : r = X ⟨m + 2, by omega⟩ := by
          have h := hX ⟨m + 2, by omega⟩
          simp only [leaves] at h
          rw [List.getElem_append_right (by omega)] at h
          simpa [hLlv] using h
        have hih := ih L hlc hLsz (fun i => X ⟨i.val, by omega⟩) (fun j => T ⟨j.val, by omega⟩)
          (fun i => by
            have h := hX ⟨i.val, by omega⟩
            simp only [leaves] at h
            rw [List.getElem_append_left (by omega)] at h
            exact h)
          (fun j => by
            have h := hT ⟨j.val, by omega⟩
            simp only [auxVars, List.append_nil, List.reverse_cons] at h
            rw [List.getElem_append_left (by rw [List.length_reverse]; omega)] at h
            exact h)
        refine ⟨by simp [rootLit, hp], ?_⟩
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
          List.flatMap_map, ← List.append_assoc]
        have hmap : (List.finRange m).flatMap (fun a : Fin m =>
              xor3 (T ⟨a.castSucc.val, by omega⟩, true) (X ⟨a.castSucc.val + 2, by omega⟩)
                (T ⟨a.castSucc.val + 1, by omega⟩, true)) =
            (List.finRange m).flatMap (fun j : Fin m =>
              xor3 (T ⟨j.val, by omega⟩, true) (X ⟨j.val + 2, by omega⟩)
                (T ⟨j.val + 1, by omega⟩, true)) :=
          List.flatMap_congr fun _ _ => rfl
        rw [hmap]
        simp only [clauses, List.append_nil, hih.1, hr, hp, Fin.val_last]
        exact List.perm_append_comm.trans (hih.2.append_right _)

/-- Any left comb `t` of size `m + 2` together with `(q₁, q₂)` has `treeCNF t q₁ q₂` a
`List.Perm` of `parityChain (m + 4) X T`. -/
theorem leftComb_treeCNF_perm_parityChain {m : ℕ} (t : ParityTree V) (hlc : t.IsLeftComb)
    (hsz : t.size = m + 2) (q₁ q₂ : Literal V)
    (X : Fin (m + 4) → Literal V) (T : Fin (m + 1) → V)
    (hX : ∀ i : Fin (m + 2), t.leaves[i.val]'(by rw [length_leaves]; omega) = X ⟨i.val, by omega⟩)
    (hq₁ : q₁ = X ⟨m + 2, by omega⟩) (hq₂ : q₂ = X ⟨m + 3, by omega⟩)
    (hT : ∀ j : Fin (m + 1), t.auxVars.reverse[j.val]'(by
      rw [List.length_reverse]; have := t.length_auxVars_add_one; omega) = T j) :
    List.Perm (treeCNF t q₁ q₂) (parityChain (m + 4) X T) := by
  have hpre := leftComb_clauses_perm_prefix t hlc hsz (fun i => X ⟨i.val, by omega⟩) T hX hT
  simp only [treeCNF, parityChain_add_four, hpre.1, hq₁, hq₂]
  exact List.perm_append_comm.trans (hpre.2.append_right _)

/-- Root-to-leaf path (`false` = left, `true` = right) to the `k`-th in-order leaf
(`k < t.size`). -/
@[expose] def pathToIdx : ParityTree V → ℕ → List Bool
  | .leaf _, _ => []
  | .node L R _, k =>
    if k < L.size then false :: pathToIdx L k else true :: pathToIdx R (k - L.size)

/-- Replace the leaf reached by `path` with `newL`. -/
@[expose] def setLeaf : ParityTree V → List Bool → Literal V → ParityTree V
  | .leaf _, _, newL => .leaf newL
  | .node L R p, false :: rest, newL => .node (setLeaf L rest newL) R p
  | .node L R p, true :: rest, newL => .node L (setLeaf R rest newL) p
  | t, [], _ => t

/-- Valid path to a leaf inside a `ParityTree`. -/
@[expose] def ValidPath : ParityTree V → List Bool → Prop
  | .leaf _, [] => True
  | .node L _ _, false :: rest => L.ValidPath rest
  | .node _ R _, true :: rest => R.ValidPath rest
  | _, _ => False

/-- Leaf literal at a valid path. -/
@[expose] def getLeaf : ParityTree V → List Bool → Literal V → Literal V
  | .leaf l, _, _ => l
  | .node L _ _, false :: rest, d => getLeaf L rest d
  | .node _ R _, true :: rest, d => getLeaf R rest d
  | _, [], d => d

@[simp] theorem getLeaf_leaf (l : Literal V) (path : List Bool) (d : Literal V) :
    (ParityTree.leaf l).getLeaf path d = l := rfl
@[simp] theorem getLeaf_node_false (L R : ParityTree V) (p : V) (rest : List Bool) (d : Literal V) :
    (ParityTree.node L R p).getLeaf (false :: rest) d = L.getLeaf rest d := rfl
@[simp] theorem getLeaf_node_true (L R : ParityTree V) (p : V) (rest : List Bool) (d : Literal V) :
    (ParityTree.node L R p).getLeaf (true :: rest) d = R.getLeaf rest d := rfl
@[simp] theorem setLeaf_leaf (l : Literal V) (path : List Bool) (newL : Literal V) :
    (ParityTree.leaf l).setLeaf path newL = ParityTree.leaf newL := rfl
@[simp] theorem setLeaf_node_false (L R : ParityTree V) (p : V) (rest : List Bool)
    (newL : Literal V) :
    (ParityTree.node L R p).setLeaf (false :: rest) newL =
      ParityTree.node (L.setLeaf rest newL) R p := rfl
@[simp] theorem setLeaf_node_true (L R : ParityTree V) (p : V) (rest : List Bool)
    (newL : Literal V) :
    (ParityTree.node L R p).setLeaf (true :: rest) newL =
      ParityTree.node L (R.setLeaf rest newL) p := rfl

theorem pathToIdx_valid (t : ParityTree V) {k : ℕ} (hk : k < t.size) :
    t.ValidPath (t.pathToIdx k) := by
  induction t generalizing k with
  | leaf _ => trivial
  | node L R _ ihL ihR =>
    simp only [pathToIdx]
    split_ifs with h
    · exact ihL h
    · exact ihR (by simp [size] at hk; omega)

theorem pathToIdx_length_le_depth (t : ParityTree V) (k : ℕ) :
    (t.pathToIdx k).length ≤ t.depth := by
  induction t generalizing k with
  | leaf _ => simp [pathToIdx, depth]
  | node L R _ ihL ihR =>
    simp only [pathToIdx, depth]
    split_ifs
    · have := ihL k; simp; omega
    · have := ihR (k - L.size); simp; omega

theorem setLeaf_sameShape (t : ParityTree V) (path : List Bool) (newL : Literal V) :
    t.SameShape (t.setLeaf path newL) := by
  induction t generalizing path with
  | leaf _ => trivial
  | node L R p ihL ihR =>
    cases path with
    | nil => exact SameShape.refl _
    | cons b rest =>
      cases b
      · exact ⟨ihL rest, SameShape.refl R⟩
      · exact ⟨SameShape.refl L, ihR rest⟩

theorem setLeaf_auxVars (t : ParityTree V) (path : List Bool) (newL : Literal V) :
    (t.setLeaf path newL).auxVars = t.auxVars := by
  induction t generalizing path with
  | leaf _ => rfl
  | node L R p ihL ihR =>
    cases path with
    | nil => rfl
    | cons b rest =>
      cases b <;> simp [setLeaf, auxVars, ihL, ihR]

theorem getLeaf_pathToIdx (t : ParityTree V) {k : ℕ} (hk : k < t.size) (d : Literal V) :
    t.getLeaf (t.pathToIdx k) d = t.leaves[k]'(by rw [length_leaves]; exact hk) := by
  induction t generalizing k with
  | leaf l =>
    have hk0 : k = 0 := by simp [size] at hk; omega
    subst hk0; rfl
  | node L R _ ihL ihR =>
    simp only [pathToIdx, leaves]
    split_ifs with h
    · rw [getLeaf, ihL h, List.getElem_append_left (by rw [length_leaves]; exact h)]
    · rw [getLeaf, ihR (by simp [size] at hk; omega),
        List.getElem_append_right (by rw [length_leaves]; omega)]
      congr 1; rw [length_leaves]

theorem setLeaf_pathToIdx_leaves (t : ParityTree V) {k : ℕ} (hk : k < t.size) (newL : Literal V) :
    (t.setLeaf (t.pathToIdx k) newL).leaves = t.leaves.set k newL := by
  induction t generalizing k with
  | leaf l =>
    have hk0 : k = 0 := by simp [size] at hk; omega
    subst hk0; rfl
  | node L R _ ihL ihR =>
    simp only [pathToIdx, leaves]
    have hLlen : L.leaves.length = L.size := length_leaves L
    split_ifs with h
    · rw [setLeaf, leaves, ihL h]
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      by_cases hiL : i < L.leaves.length
      · rw [List.getElem_append_left (by simp [hiL])]
        by_cases hik : i = k
        · subst hik; simp
        · rw [List.getElem_set_ne (Ne.symm hik), List.getElem_set_ne (Ne.symm hik),
            List.getElem_append_left hiL]
      · have hik : k ≠ i := by omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_set_ne hik,
          List.getElem_append_right (by omega)]
        simp
    · rw [setLeaf, leaves, ihR (by simp [size] at hk; omega)]
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      by_cases hiL : i < L.leaves.length
      · have hik : k ≠ i := by omega
        rw [List.getElem_append_left hiL, List.getElem_set_ne hik, List.getElem_append_left hiL]
      · rw [List.getElem_append_right (by omega)]
        by_cases hik : i = k
        · subst hik
          simp only [List.getElem_set_self, hLlen]
        · rw [List.getElem_set_ne (Ne.symm hik), List.getElem_append_right (by omega)]
          simp only [hLlen, List.getElem_set_ne (show k - L.size ≠ i - L.size by omega)]

theorem setLeaf_valid {t : ParityTree V} (hv : t.Valid) {k : ℕ} (hk : k < t.size)
    {newL : Literal V} (hnew_aux : ∀ p ∈ t.auxVars, p ≠ newL.1)
    (hnew_lv : ∀ l ∈ t.leaves, l.1 ≠ newL.1) :
    (t.setLeaf (t.pathToIdx k) newL).Valid := by
  rcases hv with ⟨haux, hlv, hdisj⟩
  refine ⟨by rw [setLeaf_auxVars]; exact haux, ?_, ?_⟩
  · rw [setLeaf_pathToIdx_leaves t hk, List.map_set]
    have hnot : newL.1 ∉ t.leaves.map Prod.fst := by
      intro hmem
      obtain ⟨l, hl, heq⟩ := List.mem_map.1 hmem
      exact hnew_lv l hl heq
    rw [List.nodup_iff_injective_getElem] at hlv ⊢
    intro i j heq
    have hi : i.val < (t.leaves.map Prod.fst).length := by simpa using i.isLt
    have hj : j.val < (t.leaves.map Prod.fst).length := by simpa using j.isLt
    by_cases hik : i.val = k <;> by_cases hjk : j.val = k
    · exact Fin.ext (hik.trans hjk.symm)
    · dsimp only at heq
      simp only [hik, List.getElem_set_self, List.getElem_set_ne (Ne.symm hjk)] at heq
      exact absurd (heq ▸ List.getElem_mem hj) hnot
    · dsimp only at heq
      simp only [hjk, List.getElem_set_self, List.getElem_set_ne (Ne.symm hik)] at heq
      exact absurd (heq.symm ▸ List.getElem_mem hi) hnot
    · dsimp only at heq
      rw [List.getElem_set_ne (Ne.symm hik), List.getElem_set_ne (Ne.symm hjk)] at heq
      exact Fin.ext (congrArg (Fin.val (n := (t.leaves.map Prod.fst).length))
        (@hlv ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq))
  · intro p hp l hl
    rw [setLeaf_auxVars] at hp
    rw [setLeaf_pathToIdx_leaves t hk] at hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
    simp only [List.length_set] at hi
    by_cases hik : i = k
    · subst hik; rw [List.getElem_set_self]; exact hnew_aux p hp
    · rw [List.getElem_set_ne (Ne.symm hik)]
      exact hdisj p hp _ (List.getElem_mem hi)

/-- `getLeaf` along a valid path returns an element of `t.leaves`. -/
theorem getLeaf_mem_leaves (t : ParityTree V) {path : List Bool}
    (hp : t.ValidPath path) (d : Literal V) : t.getLeaf path d ∈ t.leaves := by
  induction t generalizing path with
  | leaf l => simp [getLeaf, leaves]
  | node L R _ ihL ihR =>
    cases path with
    | nil => exact hp.elim
    | cons b rest =>
      cases b
      · exact List.mem_append_left _ (ihL hp)
      · exact List.mem_append_right _ (ihR hp)

/-- Every leaf of `t.setLeaf path newL` is either `newL` or in `t.leaves`. -/
theorem mem_setLeaf_leaves (t : ParityTree V) (path : List Bool) (newL l : Literal V)
    (hl : l ∈ (t.setLeaf path newL).leaves) : l = newL ∨ l ∈ t.leaves := by
  induction t generalizing path with
  | leaf _ =>
    simp only [setLeaf, leaves, List.mem_singleton] at hl
    exact Or.inl hl
  | node L R _ ihL ihR =>
    cases path with
    | nil => exact Or.inr hl
    | cons b rest =>
      cases b
      · simp only [setLeaf, leaves, List.mem_append] at hl ⊢
        rcases hl with h1 | h2
        · exact (ihL rest h1).elim Or.inl (fun h => Or.inr (Or.inl h))
        · exact Or.inr (Or.inr h2)
      · simp only [setLeaf, leaves, List.mem_append] at hl ⊢
        rcases hl with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact (ihR rest h2).elim Or.inl (fun h => Or.inr (Or.inr h))

end ParityTree

/-- Decompose any permutation `π ∈ Equiv.Perm (Fin N)` into at most `N` position swaps
(selection sort): folding `fun ρ p => (Equiv.swap p.1 p.2).trans ρ` from `Equiv.refl` reaches
`π`. -/
theorem exists_swap_list_perm (N : ℕ) (π : Equiv.Perm (Fin N)) :
    ∃ sw : List (Fin N × Fin N), sw.length ≤ N ∧
      sw.foldl (fun ρ p => (Equiv.swap p.1 p.2).trans ρ) (Equiv.refl (Fin N)) = π := by
  suffices ∀ (r k : ℕ), r = N - k → k ≤ N → ∀ ρ : Equiv.Perm (Fin N),
      (∀ i : Fin N, i.val < k → ρ i = π i) →
      ∃ sw : List (Fin N × Fin N), sw.length ≤ r ∧
        sw.foldl (fun τ p => (Equiv.swap p.1 p.2).trans τ) ρ = π by
    exact this N 0 (Nat.sub_zero N).symm (Nat.zero_le N) (Equiv.refl _) (fun _ h => by omega)
  intro r
  induction r with
  | zero =>
    intro k hr hk ρ hfix
    refine ⟨[], le_rfl, ?_⟩
    apply Equiv.ext
    intro i
    exact hfix i (by omega)
  | succ r ih =>
    intro k hr hk ρ hfix
    have hklt : k < N := by omega
    let cur : Fin N := ⟨k, hklt⟩
    let targetPos : Fin N := ρ.symm (π cur)
    let ρ' : Equiv.Perm (Fin N) := (Equiv.swap cur targetPos).trans ρ
    have hfix' : ∀ i : Fin N, i.val < k + 1 → ρ' i = π i := by
      intro i hi
      by_cases hik : i = cur
      · subst hik
        simp [ρ', targetPos]
      · have hilt : i.val < k := by
          have : i.val ≠ k := fun h => hik (Fin.ext h)
          omega
        have hne_t : i ≠ targetPos := by
          intro h
          have h1 : ρ i = π cur := by rw [h]; simp [targetPos]
          have h2 : π i = π cur := (hfix i hilt).symm.trans h1
          exact hik (π.injective h2)
        simp only [ρ', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hik hne_t]
        exact hfix i hilt
    obtain ⟨sw, hlen, heq⟩ := ih (k + 1) (by omega) (by omega) ρ' hfix'
    exact ⟨(cur, targetPos) :: sw, by simp; omega, heq⟩

end ParityTrees

end Papers.arxiv_2402_00542
