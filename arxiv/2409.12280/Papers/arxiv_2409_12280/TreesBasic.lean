module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hagelstein, Blanca Radillo-Murguia,
   Alex Stokolos, "Remarks on the construction of $K_\sigma$ sets associated to trees not
   satisfying a separation condition", arXiv:2409.12280, https://arxiv.org/abs/2409.12280.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Binary Trees and Subtree Structure

This module formalizes under standard Lean axioms the rooted infinite binary tree $\mathscr{B}$,
rays, ancestor/descendant relations, graph-theoretic rooted subtrees, height truncations, and
finite tree height from Section 2 of Hagelstein, Radillo-Murguia, and Stokolos (`arXiv:2409.12280`).

## Main declarations

* `Papers.arxiv_2409_12280.BinaryVertex`, `Papers.arxiv_2409_12280.origin`,
  `Papers.arxiv_2409_12280.child`, `Papers.arxiv_2409_12280.height`,
  `Papers.arxiv_2409_12280.binaryTreeLevel`, `Papers.arxiv_2409_12280.binaryTreeGraph`:
  the rooted infinite binary tree $\mathscr{B}$, its level sets $\mathscr{B}_n$, and its graph-tree
  proof `Papers.arxiv_2409_12280.binaryTreeGraph_isTree`.
* `Papers.arxiv_2409_12280.IsRayIn`, `Papers.arxiv_2409_12280.raysIn`,
  `Papers.arxiv_2409_12280.IsDescendantIn`, `Papers.arxiv_2409_12280.IsAncestorIn`,
  `Papers.arxiv_2409_12280.IsDescendant`, `Papers.arxiv_2409_12280.IsAncestor`:
  rays $\mathfrak{R}_{\mathscr{T}}(v)$ and ancestor/descendant relations in subtrees and in
  $\mathscr{B}$.
* `Papers.arxiv_2409_12280.IsRootedSubtree`, `Papers.arxiv_2409_12280.IsSubtree`,
  `Papers.arxiv_2409_12280.truncateTree`, `Papers.arxiv_2409_12280.binaryTreeTrunc`,
  `Papers.arxiv_2409_12280.HasFiniteHeight`, `Papers.arxiv_2409_12280.treeHeight`:
  induced graph-theoretic rooted subtrees, prefix-closure equivalence, height truncations
  $\mathscr{T}^h$ and $\mathscr{B}^M$, and finite tree height $h(\mathscr{T})$.

## Source correspondence

* Section 2 (`p51f.tex`, lines 199–209) in `arXiv:2409.12280`.
-/

@[expose] public section

namespace Papers.arxiv_2409_12280

/-! ### 1. The Infinite Binary Tree $\mathscr{B}$ -/

/-- A vertex of the rooted infinite binary tree $\mathscr{B}$, represented by its finite list of
branch choices in `Fin 2` from the origin. -/
@[ext]
structure BinaryVertex where
  /-- The sequence of binary branch choices (`0` or `1`) from the origin to this vertex. -/
  bits : List (Fin 2)
  deriving DecidableEq

/-- The origin vertex $v_0$ of the binary tree $\mathscr{B}$, corresponding to the empty bit list
(written as the $1$-string `0` in the source paper). -/
def origin : BinaryVertex := ⟨[]⟩

theorem origin_def : origin = ⟨[]⟩ := rfl
@[simp] theorem origin_bits : origin.bits = [] := rfl
instance instInhabitedBinaryVertex : Inhabited BinaryVertex := ⟨origin⟩

instance instCountableBinaryVertex : Countable BinaryVertex :=
  Function.Injective.countable (f := BinaryVertex.bits) fun _ _ ↦ BinaryVertex.ext

instance instInfiniteBinaryVertex : Infinite BinaryVertex :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨List.replicate n 0⟩ : BinaryVertex)) fun m n h ↦ by
    simpa using congrArg (fun v : BinaryVertex ↦ v.bits.length) h

/-- The $b$-th child $c_b(v)$ of a vertex $v \in \mathscr{B}$ for $b \in \{0, 1\}$. -/
def child (b : Fin 2) (v : BinaryVertex) : BinaryVertex := ⟨v.bits ++ [b]⟩

theorem child_def (b : Fin 2) (v : BinaryVertex) : child b v = ⟨v.bits ++ [b]⟩ := rfl
@[simp] theorem child_bits (b : Fin 2) (v : BinaryVertex) : (child b v).bits = v.bits ++ [b] := rfl

@[simp] theorem child_inj {b₁ b₂ : Fin 2} {u v : BinaryVertex} :
    child b₁ u = child b₂ v ↔ b₁ = b₂ ∧ u = v := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  have hbits : u.bits ++ [b₁] = v.bits ++ [b₂] := congrArg BinaryVertex.bits h
  have hlen : u.bits.length = v.bits.length := by
    have h' := congrArg List.length hbits
    rw [List.length_append, List.length_append, List.length_singleton,
      List.length_singleton] at h'; omega
  obtain ⟨hu, hb⟩ := List.append_inj hbits hlen
  exact ⟨List.singleton_inj.mp hb, BinaryVertex.ext hu⟩

/-- Taking the $b$-th child is injective. -/
theorem child_injective (b : Fin 2) : Function.Injective (child b) :=
  fun _ _ h ↦ (child_inj.mp h).2

@[simp] theorem child_ne_origin (b : Fin 2) (v : BinaryVertex) : child b v ≠ origin := fun h ↦ by
  have := congrArg (fun w : BinaryVertex ↦ w.bits.length) h; simp at this

@[simp] theorem origin_ne_child (b : Fin 2) (v : BinaryVertex) : origin ≠ child b v :=
  (child_ne_origin b v).symm

/-- The parent vertex obtained by dropping the final branch bit (fixing `origin`). -/
def parent (v : BinaryVertex) : BinaryVertex := ⟨v.bits.dropLast⟩

theorem parent_def (v : BinaryVertex) : parent v = ⟨v.bits.dropLast⟩ := rfl
@[simp] theorem parent_bits (v : BinaryVertex) : (parent v).bits = v.bits.dropLast := rfl
@[simp] theorem parent_origin : parent origin = origin := rfl
@[simp] theorem parent_child (b : Fin 2) (v : BinaryVertex) : parent (child b v) = v := by
  ext1; simp

/-- Every non-origin vertex is a child of its parent. -/
theorem exists_eq_child_parent {v : BinaryVertex} (hv : v ≠ origin) :
    ∃ b : Fin 2, v = child b (parent v) := by
  have hne : v.bits ≠ [] := fun h ↦ hv (BinaryVertex.ext h)
  exact ⟨v.bits.getLast hne, BinaryVertex.ext (List.dropLast_append_getLast hne).symm⟩

/-- Predicate stating that `w` is one of the two children $c_0(u)$ or $c_1(u)$ of `u`. -/
def IsChild (u w : BinaryVertex) : Prop := w = child 0 u ∨ w = child 1 u

theorem isChild_def (u w : BinaryVertex) : IsChild u w ↔ w = child 0 u ∨ w = child 1 u := Iff.rfl
@[simp] theorem isChild_iff {u w : BinaryVertex} : IsChild u w ↔ w = child 0 u ∨ w = child 1 u :=
  Iff.rfl

/-- `w` is a child of `u` if and only if `w = child b u` for some `b : Fin 2`. -/
theorem isChild_iff_exists {u w : BinaryVertex} : IsChild u w ↔ ∃ b : Fin 2, w = child b u := by
  rw [isChild_iff, Fin.exists_fin_two]

theorem isChild_child (b : Fin 2) (u : BinaryVertex) : IsChild u (child b u) :=
  isChild_iff_exists.mpr ⟨b, rfl⟩

theorem IsChild.parent_eq {u w : BinaryVertex} (h : IsChild u w) : parent w = u := by
  rcases h with rfl | rfl <;> simp

theorem IsChild.unique_left {u₁ u₂ w : BinaryVertex} (h₁ : IsChild u₁ w) (h₂ : IsChild u₂ w) :
    u₁ = u₂ := by rw [← h₁.parent_eq, h₂.parent_eq]

theorem IsChild.isPrefix {u w : BinaryVertex} (h : IsChild u w) : u.bits <+: w.bits := by
  rcases h with rfl | rfl <;> exact ⟨[_], rfl⟩

/-- The height $h(v)$ of a vertex $v \in \mathscr{B}$, equal to the length of its bit sequence. -/
def height (v : BinaryVertex) : ℕ := v.bits.length

theorem height_def (v : BinaryVertex) : height v = v.bits.length := rfl
@[simp] theorem height_mk (s : List (Fin 2)) : height ⟨s⟩ = s.length := rfl
@[simp] theorem height_origin : height origin = 0 := rfl
@[simp] theorem height_child (b : Fin 2) (v : BinaryVertex) : height (child b v) = height v + 1 :=
  by simp [height]
@[simp] theorem height_eq_zero_iff {v : BinaryVertex} : height v = 0 ↔ v = origin := by
  cases v; simp [height, origin]

theorem IsChild.height_eq {u w : BinaryVertex} (h : IsChild u w) : height w = height u + 1 := by
  rcases h with rfl | rfl <;> simp

/-- Appends a sequence of branch bits `s` to a vertex `v`. -/
def appendBits (v : BinaryVertex) (s : List (Fin 2)) : BinaryVertex := ⟨v.bits ++ s⟩

theorem appendBits_def (v : BinaryVertex) (s : List (Fin 2)) :
    appendBits v s = ⟨v.bits ++ s⟩ := rfl
@[simp] theorem appendBits_bits (v : BinaryVertex) (s : List (Fin 2)) :
    (appendBits v s).bits = v.bits ++ s := rfl
@[simp] theorem height_appendBits (v : BinaryVertex) (s : List (Fin 2)) :
    height (appendBits v s) = height v + s.length := by simp [height]
@[simp] theorem appendBits_nil (v : BinaryVertex) : appendBits v [] = v := by ext1; simp
@[simp] theorem origin_appendBits (s : List (Fin 2)) : appendBits origin s = ⟨s⟩ := by ext1; simp
@[simp] theorem appendBits_append (v : BinaryVertex) (s t : List (Fin 2)) :
    appendBits (appendBits v s) t = appendBits v (s ++ t) := by ext1; simp
@[simp] theorem appendBits_singleton (v : BinaryVertex) (b : Fin 2) :
    appendBits v [b] = child b v := rfl
theorem isPrefix_appendBits (v : BinaryVertex) (s : List (Fin 2)) :
    v.bits <+: (appendBits v s).bits := ⟨s, rfl⟩

/-- Truncates a vertex `v` to at most its first `k` branch bits. -/
def takeHeight (k : ℕ) (v : BinaryVertex) : BinaryVertex := ⟨v.bits.take k⟩

theorem takeHeight_def (k : ℕ) (v : BinaryVertex) : takeHeight k v = ⟨v.bits.take k⟩ := rfl
@[simp] theorem takeHeight_bits (k : ℕ) (v : BinaryVertex) :
    (takeHeight k v).bits = v.bits.take k := rfl
@[simp] theorem height_takeHeight (k : ℕ) (v : BinaryVertex) :
    height (takeHeight k v) = min k (height v) := by simp [height]
theorem height_takeHeight_of_le {k : ℕ} {v : BinaryVertex} (hk : k ≤ height v) :
    height (takeHeight k v) = k := by simp [hk]
@[simp] theorem takeHeight_zero (v : BinaryVertex) : takeHeight 0 v = origin := rfl
@[simp] theorem takeHeight_origin (k : ℕ) : takeHeight k origin = origin := by ext1; simp
@[simp] theorem takeHeight_height (v : BinaryVertex) : takeHeight (height v) v = v := by
  ext1; simp [height]
theorem takeHeight_of_height_le {k : ℕ} {v : BinaryVertex} (hk : height v ≤ k) :
    takeHeight k v = v := BinaryVertex.ext (List.take_of_length_le hk)
@[simp] theorem takeHeight_takeHeight (j k : ℕ) (v : BinaryVertex) :
    takeHeight j (takeHeight k v) = takeHeight (min j k) v := by ext1; simp [List.take_take]
@[simp] theorem takeHeight_appendBits_left (v : BinaryVertex) (s : List (Fin 2)) :
    takeHeight (height v) (appendBits v s) = v := by ext1; simp [height]
theorem takeHeight_appendBits_of_le {k : ℕ} {v : BinaryVertex} (s : List (Fin 2))
    (hk : k ≤ height v) : takeHeight k (appendBits v s) = takeHeight k v := by
  ext1; simp [List.take_append_of_le_length (by simpa [height] using hk)]
theorem takeHeight_bits_isPrefix (k : ℕ) (v : BinaryVertex) :
    (takeHeight k v).bits <+: v.bits := List.take_prefix k v.bits

/-- If `u.bits` is a prefix of `v.bits`, truncating `v` at `height u` recovers `u`. -/
theorem takeHeight_eq_of_isPrefix {u v : BinaryVertex} (h : u.bits <+: v.bits) :
    takeHeight (height u) v = u := by
  obtain ⟨t, ht⟩ := h; exact BinaryVertex.ext (by simp [height, ← ht])

/-- `u.bits` is a prefix of `v.bits` iff `height u ≤ height v` and `takeHeight (height u) v = u`. -/
theorem isPrefix_iff_takeHeight {u v : BinaryVertex} :
    u.bits <+: v.bits ↔ height u ≤ height v ∧ takeHeight (height u) v = u := by
  refine ⟨fun h ↦ ⟨by simpa [height] using h.length_le, takeHeight_eq_of_isPrefix h⟩,
    fun ⟨_, htake⟩ ↦ ?_⟩
  rw [← htake]; exact takeHeight_bits_isPrefix (height u) v

lemma isPrefix_of_isPrefix_of_length_le {α : Type*} {a b c : List α}
    (hab : a <+: c) (hbc : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  obtain ⟨s, rfl⟩ := hab; obtain ⟨t, ht⟩ := hbc
  have htake : (a ++ s).take a.length = (b ++ t).take a.length :=
    congrArg (List.take a.length) ht.symm
  rw [List.take_left, List.take_append_of_le_length hlen] at htake
  rw [htake]; exact List.take_prefix a.length b

lemma eq_of_isPrefix_of_height_eq {u v w : BinaryVertex}
    (hu : u.bits <+: w.bits) (hv : v.bits <+: w.bits) (hh : height u = height v) : u = v := by
  rw [← takeHeight_eq_of_isPrefix hu, hh, takeHeight_eq_of_isPrefix hv]

lemma eq_of_isPrefix_antisymm {u v : BinaryVertex}
    (huv : u.bits <+: v.bits) (hvu : v.bits <+: u.bits) : u = v :=
  eq_of_isPrefix_of_height_eq huv (List.prefix_refl _)
    (le_antisymm (by simpa [height] using huv.length_le) (by simpa [height] using hvu.length_le))

/-- Level $n$ of the binary tree, $\mathscr{B}_n = \{v \in \mathscr{B} : h(v) = n\}$. -/
def binaryTreeLevel (n : ℕ) : Set BinaryVertex := {v | height v = n}

theorem binaryTreeLevel_def (n : ℕ) : binaryTreeLevel n = {v | height v = n} := rfl
@[simp] theorem mem_binaryTreeLevel_iff {n : ℕ} {v : BinaryVertex} :
    v ∈ binaryTreeLevel n ↔ height v = n := Iff.rfl
theorem binaryTreeLevel_zero : binaryTreeLevel 0 = {origin} := by ext v; simp

/-- Level $n + 1$ of the binary tree is the union of `{child 0 v, child 1 v}` over $v \in
\mathscr{B}_n$. -/
theorem binaryTreeLevel_succ (n : ℕ) :
    binaryTreeLevel (n + 1) = ⋃ v ∈ binaryTreeLevel n, {child 0 v, child 1 v} := by
  ext w
  simp only [mem_binaryTreeLevel_iff, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    have hw_ne : w ≠ origin := fun h ↦ by simp [h] at hw
    obtain ⟨b, hb⟩ := exists_eq_child_parent hw_ne
    refine ⟨parent w, by rw [hb, height_child] at hw; omega, ?_⟩
    fin_cases b <;> [exact Or.inl hb; exact Or.inr hb]
  · rintro ⟨v, rfl, rfl | rfl⟩ <;> simp

theorem iUnion_binaryTreeLevel : (⋃ n : ℕ, binaryTreeLevel n) = Set.univ := by ext v; simp

/-- Equivalence between level $\mathscr{B}_n$ and functions `Fin n → Fin 2`. -/
def binaryTreeLevelEquiv (n : ℕ) : binaryTreeLevel n ≃ (Fin n → Fin 2) where
  toFun v i := v.1.bits[i.val]'(by have : v.1.bits.length = n := v.2; omega)
  invFun f := ⟨⟨List.ofFn f⟩, by simp [height]⟩
  left_inv v := by
    ext1; ext1; have hv : v.1.bits.length = n := v.2
    exact List.ext_getElem (by simp [hv]) fun i _ _ ↦ by simp
  right_inv f := by funext i; simp

@[simp] theorem binaryTreeLevelEquiv_apply (n : ℕ) (v : binaryTreeLevel n) (i : Fin n) :
    binaryTreeLevelEquiv n v i = v.1.bits[i.val]'(by have : v.1.bits.length = n := v.2; omega) :=
  rfl
@[simp] theorem binaryTreeLevelEquiv_symm_apply (n : ℕ) (f : Fin n → Fin 2) :
    ((binaryTreeLevelEquiv n).symm f).1 = ⟨List.ofFn f⟩ := rfl

instance instFintypeBinaryTreeLevel (n : ℕ) : Fintype (binaryTreeLevel n) :=
  Fintype.ofEquiv (Fin n → Fin 2) (binaryTreeLevelEquiv n).symm

theorem card_binaryTreeLevel (n : ℕ) : Fintype.card (binaryTreeLevel n) = 2 ^ n := by
  rw [Fintype.card_congr (binaryTreeLevelEquiv n)]; simp

theorem natCard_binaryTreeLevel (n : ℕ) : Nat.card (binaryTreeLevel n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_binaryTreeLevel]

@[simp] theorem ncard_binaryTreeLevel (n : ℕ) : (binaryTreeLevel n).ncard = 2 ^ n := by
  rw [← Nat.card_coe_set_eq, natCard_binaryTreeLevel]

/-- The simple graph structure on the binary tree $\mathscr{B}$, connecting each vertex to its two
children. -/
def binaryTreeGraph : SimpleGraph BinaryVertex where
  Adj u w := IsChild u w ∨ IsChild w u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> have := h.height_eq <;> omega⟩

@[simp] theorem binaryTreeGraph_adj {u w : BinaryVertex} :
    binaryTreeGraph.Adj u w ↔ IsChild u w ∨ IsChild w u := Iff.rfl

private lemma reachable_origin_mk (s : List (Fin 2)) :
    binaryTreeGraph.Reachable origin ⟨s⟩ := by
  induction s using List.reverseRecOn with
  | nil => exact SimpleGraph.Reachable.refl origin
  | append_singleton xs b ih =>
    exact ih.trans (SimpleGraph.Adj.reachable (Or.inl (isChild_child b ⟨xs⟩)))

private lemma deleteEdge_child_preserve {u : BinaryVertex} {b : Fin 2} {x y : BinaryVertex}
    (hadj : (binaryTreeGraph.deleteEdges {s(u, child b u)}).Adj x y) :
    (child b u).bits <+: x.bits ↔ (child b u).bits <+: y.bits := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
  obtain ⟨hadj, hne⟩ := hadj
  have step : ∀ {p q : BinaryVertex}, IsChild p q → (p, q) ≠ (u, child b u) →
      ((child b u).bits <+: p.bits ↔ (child b u).bits <+: q.bits) := by
    intro p q hpq hpq_ne
    obtain ⟨b', rfl⟩ := isChild_iff_exists.mp hpq
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t ++ [b'], by simp [← ht]⟩, fun hpref ↦ ?_⟩
    by_cases hlen : (child b u).bits.length ≤ p.bits.length
    · exact isPrefix_of_isPrefix_of_length_le hpref ⟨[b'], rfl⟩ hlen
    · obtain ⟨t, ht⟩ := hpref
      have ht_len : t.length = 0 := by
        have := congrArg List.length ht; simp at this hlen; omega
      have ht0 : t = [] := List.length_eq_zero_iff.mp ht_len
      obtain ⟨rfl, rfl⟩ := child_inj.mp (BinaryVertex.ext (by simpa [ht0] using ht))
      exact False.elim (hpq_ne rfl)
  rcases hadj with hxy | hyx
  · exact step hxy fun h ↦ hne (by cases h; rfl)
  · exact (step hyx fun h ↦ hne (by cases h; exact Sym2.eq_swap)).symm

private lemma isBridge_child (u : BinaryVertex) (b : Fin 2) :
    binaryTreeGraph.IsBridge s(u, child b u) := by
  have hadj : binaryTreeGraph.Adj u (child b u) := Or.inl (isChild_child b u)
  rw [SimpleGraph.isBridge_iff_not_isEdgeReachable_two hadj, SimpleGraph.isEdgeReachable_two]
  intro hall; obtain ⟨p⟩ := hall s(u, child b u)
  have hiff : ∀ {x y : BinaryVertex}
      (_ : (binaryTreeGraph.deleteEdges {s(u, child b u)}).Walk x y),
      (child b u).bits <+: x.bits ↔ (child b u).bits <+: y.bits := fun q ↦ by
    induction q with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (deleteEdge_child_preserve h).trans ih
  have hlen := ((hiff p).mpr (List.prefix_refl _)).length_le; simp at hlen

/-- The binary tree graph $\mathscr{B}$ is a connected acyclic graph (`SimpleGraph.IsTree`). -/
theorem binaryTreeGraph_isTree : binaryTreeGraph.IsTree where
  connected := ⟨fun u v ↦ (reachable_origin_mk u.bits).symm.trans (reachable_origin_mk v.bits)⟩
  isAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u w hadj
    rcases hadj with huw | hwu
    · obtain ⟨b, rfl⟩ := isChild_iff_exists.mp huw; exact isBridge_child u b
    · obtain ⟨b, rfl⟩ := isChild_iff_exists.mp hwu; rw [Sym2.eq_swap]; exact isBridge_child w b

/-! ### 2. Rays and Ancestor/Descendant Relations -/

/-- Predicate stating that `R` is a ray in `T` rooted at `v`: either an infinite child-step
sequence in `T` starting at `v`, or a finite child-step sequence in `T` starting at `v` and
terminating at a vertex with no children in `T`. -/
def IsRayIn (T : Set BinaryVertex) (v : BinaryVertex) (R : Set BinaryVertex) : Prop :=
  R ⊆ T ∧
  ((∃ f : ℕ → BinaryVertex, f 0 = v ∧ (∀ j, IsChild (f j) (f (j + 1))) ∧ R = Set.range f) ∨
   (∃ (m : ℕ) (f : Fin (m + 1) → BinaryVertex),
     f 0 = v ∧ (∀ j : Fin m, IsChild (f j.castSucc) (f j.succ)) ∧
     (∀ w ∈ T, ¬ IsChild (f (Fin.last m)) w) ∧ R = Set.range f))

theorem isRayIn_def (T : Set BinaryVertex) (v : BinaryVertex) (R : Set BinaryVertex) :
    IsRayIn T v R ↔
      R ⊆ T ∧
      ((∃ f : ℕ → BinaryVertex, f 0 = v ∧ (∀ j, IsChild (f j) (f (j + 1))) ∧ R = Set.range f) ∨
       (∃ (m : ℕ) (f : Fin (m + 1) → BinaryVertex),
         f 0 = v ∧ (∀ j : Fin m, IsChild (f j.castSucc) (f j.succ)) ∧
         (∀ w ∈ T, ¬ IsChild (f (Fin.last m)) w) ∧ R = Set.range f)) := Iff.rfl

/-- The collection $\mathfrak{R}_{\mathscr{T}}(v)$ of all rays in `T` rooted at `v`. -/
def raysIn (T : Set BinaryVertex) (v : BinaryVertex) : Set (Set BinaryVertex) := {R | IsRayIn T v R}

theorem raysIn_def (T : Set BinaryVertex) (v : BinaryVertex) :
    raysIn T v = {R | IsRayIn T v R} := rfl
@[simp] theorem mem_raysIn_iff {T : Set BinaryVertex} {v : BinaryVertex} {R : Set BinaryVertex} :
    R ∈ raysIn T v ↔ IsRayIn T v R := Iff.rfl

lemma nat_chain_height {f : ℕ → BinaryVertex} (hf : ∀ j, IsChild (f j) (f (j + 1)))
    (j : ℕ) : height (f j) = height (f 0) + j := by
  induction j with
  | zero => simp
  | succ j ih => rw [(hf j).height_eq, ih]; omega

lemma nat_chain_isPrefix {f : ℕ → BinaryVertex} (hf : ∀ j, IsChild (f j) (f (j + 1)))
    {i j : ℕ} (hij : i ≤ j) : (f i).bits <+: (f j).bits := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact List.prefix_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hf j).isPrefix

lemma fin_chain_height {m : ℕ} {f : Fin (m + 1) → BinaryVertex}
    (hf : ∀ j : Fin m, IsChild (f j.castSucc) (f j.succ)) (j : Fin (m + 1)) :
    height (f j) = height (f 0) + j.val := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih => rw [(hf i).height_eq, ih, Fin.val_succ, Fin.val_castSucc]; omega

lemma fin_chain_isPrefix {m : ℕ} {f : Fin (m + 1) → BinaryVertex}
    (hf : ∀ j : Fin m, IsChild (f j.castSucc) (f j.succ)) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (f i).bits <+: (f j).bits := by
  induction j using Fin.induction with
  | zero => have hi : i = 0 := Fin.le_zero_iff.mp hij; subst hi; exact List.prefix_refl _
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (hf k).isPrefix

private lemma fin_chain_range_eq {m : ℕ} {v : BinaryVertex} {f : Fin (m + 1) → BinaryVertex}
    (hf0 : f 0 = v) (hf : ∀ j : Fin m, IsChild (f j.castSucc) (f j.succ)) :
    Set.range f = {u : BinaryVertex | v.bits <+: u.bits ∧ u.bits <+: (f (Fin.last m)).bits} := by
  ext u; simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨hf0 ▸ fin_chain_isPrefix hf (Fin.zero_le j), fin_chain_isPrefix hf (Fin.le_last j)⟩
  · rintro ⟨hvu, huw⟩
    have hhw : height (f (Fin.last m)) = height v + m := by
      simpa [hf0] using fin_chain_height hf (Fin.last m)
    have hle1 : height v ≤ height u := by simpa [height] using hvu.length_le
    have hle2 : height u ≤ height v + m := by
      have := huw.length_le; simp only [← height_def] at this; omega
    let idx : Fin (m + 1) := ⟨height u - height v, by omega⟩
    refine ⟨idx, eq_of_isPrefix_of_height_eq (fin_chain_isPrefix hf (Fin.le_last idx)) huw ?_⟩
    rw [fin_chain_height hf idx, hf0]; dsimp [idx]; omega

theorem IsRayIn.subset {T : Set BinaryVertex} {v : BinaryVertex} {R : Set BinaryVertex}
    (h : IsRayIn T v R) : R ⊆ T := h.1

theorem IsRayIn.mem_self {T : Set BinaryVertex} {v : BinaryVertex} {R : Set BinaryVertex}
    (h : IsRayIn T v R) : v ∈ R := by
  rcases h.2 with ⟨f, rfl, _, rfl⟩ | ⟨_, f, rfl, _, _, rfl⟩ <;> exact ⟨0, rfl⟩

theorem IsRayIn.root_mem {T : Set BinaryVertex} {v : BinaryVertex} {R : Set BinaryVertex}
    (h : IsRayIn T v R) : v ∈ T := h.subset h.mem_self

theorem IsRayIn.isPrefix_of_mem {T : Set BinaryVertex} {v u : BinaryVertex} {R : Set BinaryVertex}
    (h : IsRayIn T v R) (hu : u ∈ R) : v.bits <+: u.bits := by
  rcases h.2 with ⟨f, rfl, hf, rfl⟩ | ⟨_, f, rfl, hf, _, rfl⟩
  · obtain ⟨j, rfl⟩ := hu; exact nat_chain_isPrefix hf (Nat.zero_le j)
  · obtain ⟨j, rfl⟩ := hu; exact fin_chain_isPrefix hf (Fin.zero_le j)

theorem IsRayIn.eq_of_height_eq {T : Set BinaryVertex} {v u₁ u₂ : BinaryVertex}
    {R : Set BinaryVertex} (h : IsRayIn T v R) (h₁ : u₁ ∈ R) (h₂ : u₂ ∈ R)
    (hh : height u₁ = height u₂) : u₁ = u₂ := by
  rcases h.2 with ⟨f, _, hf, rfl⟩ | ⟨_, f, _, hf, _, rfl⟩
  · obtain ⟨i, rfl⟩ := h₁; obtain ⟨j, rfl⟩ := h₂
    have hhi : height (f i) = height (f 0) + i := nat_chain_height hf i
    have hhj : height (f j) = height (f 0) + j := nat_chain_height hf j
    have hij : i = j := by omega
    rw [hij]
  · obtain ⟨i, rfl⟩ := h₁; obtain ⟨j, rfl⟩ := h₂
    have hhi : height (f i) = height (f 0) + i.val := fin_chain_height hf i
    have hhj : height (f j) = height (f 0) + j.val := fin_chain_height hf j
    have hij : i = j := Fin.ext (by omega)
    rw [hij]

lemma isRayIn_of_isRayIn_child {T : Set BinaryVertex} {v w : BinaryVertex}
    {R : Set BinaryVertex} (hvw : IsChild v w) (hmem : v ∈ T) (hR : IsRayIn T w R) :
    IsRayIn T v (insert v R) := by
  refine ⟨Set.insert_subset hmem hR.1, ?_⟩
  rcases hR.2 with ⟨g, hg0, hg, rfl⟩ | ⟨m, g, hg0, hg, hleaf, rfl⟩
  · let f : ℕ → BinaryVertex := fun
      | 0 => v
      | k + 1 => g k
    refine Or.inl ⟨f, rfl, fun j ↦ ?_, ?_⟩
    · cases j with
      | zero => simpa [f, hg0] using hvw
      | succ k => exact hg k
    · ext x; simp only [Set.mem_insert_iff, Set.mem_range]
      refine ⟨fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) (fun ⟨j, hj⟩ ↦ ⟨j + 1, hj⟩), ?_⟩
      rintro ⟨_ | k, hk⟩ <;> [exact Or.inl hk.symm; exact Or.inr ⟨k, hk⟩]
  · refine Or.inr ⟨m + 1, Fin.cons v g, rfl, fun j ↦ ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun i ↦ hg i) j
      simpa [Fin.cons_zero, Fin.cons_succ, hg0] using hvw
    · have hlast : (Fin.cons v g : Fin (m + 2) → BinaryVertex) (Fin.last (m + 1)) =
          g (Fin.last m) := by
        rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.cons_succ]
      rwa [hlast]
    · ext x; simp only [Set.mem_insert_iff, Set.mem_range]
      exact ⟨fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩,
        fun ⟨j, hj⟩ ↦ Fin.cases (fun h ↦ Or.inl h.symm) (fun i h ↦ Or.inr ⟨i, h⟩) j hj⟩

lemma isRayIn_prepend {T : Set BinaryVertex} {v u : BinaryVertex} {R : Set BinaryVertex}
    (hvu : v.bits <+: u.bits)
    (hmem : ∀ w : BinaryVertex, v.bits <+: w.bits → w.bits <+: u.bits → w ∈ T)
    (hR : IsRayIn T u R) :
    IsRayIn T v ({w : BinaryVertex | v.bits <+: w.bits ∧ w.bits <+: u.bits} ∪ R) := by
  obtain ⟨s, hs⟩ := hvu
  have hu_eq : u = appendBits v s := BinaryVertex.ext hs.symm
  subst hu_eq
  induction s using List.reverseRecOn generalizing R with
  | nil =>
    have hR' : IsRayIn T v R := by simpa [appendBits_nil] using hR
    have hset : {w : BinaryVertex | v.bits <+: w.bits ∧ w.bits <+: (appendBits v []).bits} ∪ R =
        R := by
      ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, appendBits_nil, or_iff_right_iff_imp]
      intro ⟨h1, h2⟩
      have hw : w = v := eq_of_isPrefix_antisymm h2 h1
      rw [hw]
      exact hR'.mem_self
    rwa [hset]
  | append_singleton xs b ih =>
    let u' := appendBits v xs
    have hu'T : u' ∈ T := hmem u' (isPrefix_appendBits v xs) ⟨[b], by simp [u']⟩
    have hchild : IsChild u' (appendBits v (xs ++ [b])) := by
      rw [← appendBits_append, appendBits_singleton]; exact isChild_child b u'
    have hR' : IsRayIn T u' (insert u' R) := isRayIn_of_isRayIn_child hchild hu'T hR
    have hmem' : ∀ w : BinaryVertex, v.bits <+: w.bits → w.bits <+: u'.bits → w ∈ T :=
      fun w hvw hwu ↦ hmem w hvw (hwu.trans ⟨[b], by simp [u']⟩)
    have hind := ih (R := insert u' R) hmem' hR' rfl
    have hset : {w : BinaryVertex | v.bits <+: w.bits ∧ w.bits <+: u'.bits} ∪ insert u' R =
        {w | v.bits <+: w.bits ∧ w.bits <+: (appendBits v (xs ++ [b])).bits} ∪ R := by
      ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro (⟨hvw, hwu⟩ | rfl | hwR)
        · exact Or.inl ⟨hvw, hwu.trans ⟨[b], by simp [u']⟩⟩
        · exact Or.inl ⟨isPrefix_appendBits v xs, ⟨[b], by simp [u']⟩⟩
        · exact Or.inr hwR
      · rintro (⟨hvw, hwu⟩ | hwR)
        · by_cases hlen : w.bits.length ≤ u'.bits.length
          · exact Or.inl ⟨hvw, isPrefix_of_isPrefix_of_length_le hwu ⟨[b], by simp [u']⟩ hlen⟩
          · have hlast : (appendBits v (xs ++ [b])).bits.length ≤ w.bits.length := by
              simp only [u', appendBits_bits, List.length_append, List.length_singleton] at hlen ⊢
              omega
            have heq : w = appendBits v (xs ++ [b]) :=
              eq_of_isPrefix_of_height_eq hwu (List.prefix_refl _)
                (le_antisymm (by simpa [height] using hwu.length_le)
                  (by simpa [height] using hlast))
            exact Or.inr (Or.inr (heq ▸ hR.mem_self))
        · exact Or.inr (Or.inr hwR)
    exact (congrArg (IsRayIn T v) hset).mp hind

/-- In the full binary tree $\mathscr{B}$ (`Set.univ`), rays rooted at `v` are precisely infinite
child-step sequences starting at `v`. -/
theorem isRayIn_univ_iff {v : BinaryVertex} {R : Set BinaryVertex} :
    IsRayIn Set.univ v R ↔
      ∃ f : ℕ → BinaryVertex, f 0 = v ∧ (∀ j, IsChild (f j) (f (j + 1))) ∧ R = Set.range f := by
  rw [isRayIn_def]; simp only [Set.subset_univ, true_and, Set.mem_univ, forall_const]
  exact ⟨fun h ↦ h.elim id fun ⟨_, _, _, _, hleaf, _⟩ ↦
    False.elim (hleaf (child 0 _) (isChild_child 0 _)), Or.inl⟩

/-- Every vertex `v ∈ T` is the root of at least one ray in `T`. -/
theorem raysIn_nonempty {T : Set BinaryVertex} {v : BinaryVertex} (hv : v ∈ T) :
    (raysIn T v).Nonempty := by
  classical
  let g : ℕ → BinaryVertex :=
    Nat.rec v fun _ u ↦ if child 0 u ∈ T then child 0 u else child 1 u
  have hg_zero : g 0 = v := rfl
  have hg_step : ∀ j, IsChild (g j) (g (j + 1)) := fun j ↦ by
    change IsChild (g j) (if child 0 (g j) ∈ T then child 0 (g j) else child 1 (g j))
    split_ifs <;> simp
  by_cases hall : ∀ j, g j ∈ T
  · refine ⟨Set.range g, fun _ ⟨j, hj⟩ ↦ hj ▸ hall j, Or.inl ⟨g, hg_zero, hg_step, rfl⟩⟩
  · push Not at hall
    let k := Nat.find hall
    have hk_not : g k ∉ T := Nat.find_spec hall
    have hk_pos : 0 < k := by by_contra hk0; exact hk_not ((show k = 0 by omega) ▸ hv)
    let m := k - 1
    have hkm : m + 1 = k := by omega
    let f : Fin (m + 1) → BinaryVertex := fun j ↦ g j.val
    refine ⟨Set.range f, fun _ ⟨j, hj⟩ ↦ hj ▸ of_not_not (Nat.find_min hall (by omega)),
      Or.inr ⟨m, f, hg_zero, fun j ↦ hg_step j.val, fun w hw hchild ↦ ?_, rfl⟩⟩
    have hgm_next : g (m + 1) ∉ T := hkm ▸ hk_not
    change (if child 0 (g m) ∈ T then child 0 (g m) else child 1 (g m)) ∉ T at hgm_next
    rcases isChild_iff.mp hchild with rfl | rfl <;> split_ifs at hgm_next with h0 <;>
      first | exact hgm_next h0 | exact h0 hw | exact hgm_next hw

/-- `u` is a descendant of `v` in `T` if `u` lies on some ray of `T` rooted at `v`. -/
def IsDescendantIn (T : Set BinaryVertex) (v u : BinaryVertex) : Prop :=
  ∃ R ∈ raysIn T v, u ∈ R

theorem isDescendantIn_def (T : Set BinaryVertex) (v u : BinaryVertex) :
    IsDescendantIn T v u ↔ ∃ R ∈ raysIn T v, u ∈ R := Iff.rfl

/-- `v` is an ancestor of `u` in `T` if `u` is a descendant of `v` in `T`. -/
def IsAncestorIn (T : Set BinaryVertex) (v u : BinaryVertex) : Prop := IsDescendantIn T v u

theorem isAncestorIn_def (T : Set BinaryVertex) (v u : BinaryVertex) :
    IsAncestorIn T v u ↔ IsDescendantIn T v u := Iff.rfl

/-- `u` is a descendant of `v` in the full binary tree $\mathscr{B}$. -/
def IsDescendant (v u : BinaryVertex) : Prop := IsDescendantIn Set.univ v u
theorem isDescendant_def (v u : BinaryVertex) : IsDescendant v u ↔ IsDescendantIn Set.univ v u :=
  Iff.rfl

/-- `v` is an ancestor of `u` in the full binary tree $\mathscr{B}$. -/
def IsAncestor (v u : BinaryVertex) : Prop := IsAncestorIn Set.univ v u
theorem isAncestor_def (v u : BinaryVertex) : IsAncestor v u ↔ IsAncestorIn Set.univ v u :=
  Iff.rfl

theorem IsDescendantIn.isPrefix {T : Set BinaryVertex} {v u : BinaryVertex}
    (h : IsDescendantIn T v u) : v.bits <+: u.bits := by
  obtain ⟨R, hR, hu⟩ := h; exact hR.isPrefix_of_mem hu

theorem IsAncestorIn.isPrefix {T : Set BinaryVertex} {v u : BinaryVertex}
    (h : IsAncestorIn T v u) : v.bits <+: u.bits := IsDescendantIn.isPrefix h

@[simp] theorem isDescendant_iff_isPrefix {v u : BinaryVertex} :
    IsDescendant v u ↔ v.bits <+: u.bits := by
  refine ⟨IsDescendantIn.isPrefix, fun hvu ↦ ?_⟩
  obtain ⟨R, hR⟩ := raysIn_nonempty (Set.mem_univ u)
  exact ⟨{w | v.bits <+: w.bits ∧ w.bits <+: u.bits} ∪ R,
    isRayIn_prepend hvu (fun _ _ _ ↦ Set.mem_univ _) hR, Or.inr hR.mem_self⟩

@[simp] theorem isAncestor_iff_isPrefix {v u : BinaryVertex} :
    IsAncestor v u ↔ v.bits <+: u.bits := isDescendant_iff_isPrefix

/-! ### 3. Rooted Subtrees, Height Truncation, and Finite Tree Height -/

/-- `T` is a subtree of $\mathscr{B}$ rooted at `r` if `r ∈ T`, the induced subgraph on `T` is a
tree, and `r` has minimal height among all vertices of `T`. -/
def IsRootedSubtree (T : Set BinaryVertex) (r : BinaryVertex) : Prop :=
  r ∈ T ∧ (binaryTreeGraph.induce T).IsTree ∧ ∀ u ∈ T, height r ≤ height u

theorem isRootedSubtree_def (T : Set BinaryVertex) (r : BinaryVertex) :
    IsRootedSubtree T r ↔
      r ∈ T ∧ (binaryTreeGraph.induce T).IsTree ∧ ∀ u ∈ T, height r ≤ height u := Iff.rfl

theorem IsRootedSubtree.root_mem {T : Set BinaryVertex} {r : BinaryVertex}
    (h : IsRootedSubtree T r) : r ∈ T := h.1
theorem IsRootedSubtree.nonempty {T : Set BinaryVertex} {r : BinaryVertex}
    (h : IsRootedSubtree T r) : T.Nonempty := ⟨r, h.1⟩

private lemma path_prefix_and_mem_support {x y : BinaryVertex}
    (p : binaryTreeGraph.Walk x y) (hp : p.IsPath) (hno : ∀ w ∈ p.support, ¬ IsChild w x) :
    x.bits <+: y.bits ∧
      ∀ w : BinaryVertex, x.bits <+: w.bits → w.bits <+: y.bits → w ∈ p.support := by
  induction p with
  | @nil v =>
    refine ⟨List.prefix_refl _, fun w hvw hwv ↦ ?_⟩
    simp [eq_of_isPrefix_antisymm hvw hwv]
  | @cons a z b hadj q ih =>
    obtain ⟨hq, ha_not_mem⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp
    have hz_mem : z ∈ (SimpleGraph.Walk.cons hadj q).support := by
      simp [SimpleGraph.Walk.start_mem_support]
    have haz : IsChild a z := hadj.elim id fun h ↦ False.elim (hno z hz_mem h)
    obtain ⟨hzb, hmem_q⟩ := ih hq fun w hw hwz ↦ ha_not_mem (hwz.unique_left haz ▸ hw)
    refine ⟨haz.isPrefix.trans hzb, fun w haw hwb ↦ ?_⟩
    by_cases hlen : w.bits.length ≤ a.bits.length
    · have hw : w = a := eq_of_isPrefix_of_height_eq hwb (haz.isPrefix.trans hzb)
        (le_antisymm (by simpa [height] using hlen) (by simpa [height] using haw.length_le))
      simp [hw]
    · have hzw_len : z.bits.length ≤ w.bits.length := by
        have := haz.height_eq; simp only [height_def] at this; omega
      exact List.mem_cons_of_mem a
        (hmem_q w (isPrefix_of_isPrefix_of_length_le hzb hwb hzw_len) hwb)

/-- Algebraic characterization of rooted subtrees: `T` is a subtree rooted at `r` iff `r ∈ T`,
every `u ∈ T` has `r.bits` as a prefix, and `T` is closed under intermediate prefixes. -/
theorem isRootedSubtree_iff_prefix {T : Set BinaryVertex} {r : BinaryVertex} :
    IsRootedSubtree T r ↔
      r ∈ T ∧ ∀ u ∈ T, r.bits <+: u.bits ∧
        ∀ w : BinaryVertex, r.bits <+: w.bits → w.bits <+: u.bits → w ∈ T := by
  constructor
  · rintro ⟨hr, htree, hmin⟩
    refine ⟨hr, fun u hu ↦ ?_⟩
    obtain ⟨p₀⟩ := htree.connected ⟨r, hr⟩ ⟨u, hu⟩
    let p₁ := p₀.toPath
    let emb := SimpleGraph.Embedding.induce (G := binaryTreeGraph) T
    let p : binaryTreeGraph.Walk r u := p₁.1.map emb.toHom
    have hsupp : ∀ w ∈ p.support, w ∈ T := fun w hw ↦ by
      have hw' : w ∈ (p₁.1.map emb.toHom).support := hw
      rw [SimpleGraph.Walk.support_map] at hw'
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw'
      exact x.2
    have hno : ∀ w ∈ p.support, ¬ IsChild w r := fun w hw hwr ↦ by
      have hle := hmin w (hsupp w hw); have hhr := hwr.height_eq; omega
    obtain ⟨hru, hmem⟩ := path_prefix_and_mem_support p (p₁.2.map emb.injective) hno
    exact ⟨hru, fun w hrw hwu ↦ hsupp w (hmem w hrw hwu)⟩
  · rintro ⟨hr, hpref⟩
    have hreach : ∀ s : List (Fin 2), (hs : appendBits r s ∈ T) →
        (binaryTreeGraph.induce T).Reachable ⟨r, hr⟩ ⟨appendBits r s, hs⟩ := fun s ↦ by
      induction s using List.reverseRecOn with
      | nil =>
        intro hs
        rw [show (⟨appendBits r [], hs⟩ : T) = ⟨r, hr⟩ from Subtype.ext (appendBits_nil r)]
      | append_singleton xs b ih =>
        intro hs
        have hxs_mem : appendBits r xs ∈ T :=
          (hpref _ hs).2 (appendBits r xs) (isPrefix_appendBits r xs) ⟨[b], by simp⟩
        have hadj : (binaryTreeGraph.induce T).Adj ⟨appendBits r xs, hxs_mem⟩
            ⟨appendBits r (xs ++ [b]), hs⟩ := by
          change binaryTreeGraph.Adj (appendBits r xs) (appendBits r (xs ++ [b]))
          rw [← appendBits_append, appendBits_singleton]; exact Or.inl (isChild_child b _)
        exact (ih hxs_mem).trans hadj.reachable
    refine ⟨hr, ⟨?_, binaryTreeGraph_isTree.isAcyclic.induce T⟩, fun u hu ↦ ?_⟩
    · have : Nonempty T := ⟨⟨r, hr⟩⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      have hreach_pt : ∀ z : T, (binaryTreeGraph.induce T).Reachable ⟨r, hr⟩ z := fun z ↦ by
        obtain ⟨sz, hsz⟩ := (hpref z.1 z.2).1
        have hz_eq_v : appendBits r sz = z.1 := BinaryVertex.ext hsz
        have hz_mem : appendBits r sz ∈ T := hz_eq_v.symm ▸ z.2
        have hz_eq : z = ⟨appendBits r sz, hz_mem⟩ := Subtype.ext hz_eq_v.symm
        rw [hz_eq]; exact hreach sz hz_mem
      exact (hreach_pt x).symm.trans (hreach_pt y)
    · simpa [height] using (hpref u hu).1.length_le

/-- Singleton sets `{v}` are rooted subtrees at `v`. -/
theorem isRootedSubtree_singleton (v : BinaryVertex) : IsRootedSubtree {v} v := by
  rw [isRootedSubtree_iff_prefix]
  refine ⟨rfl, fun u hu ↦ ?_⟩
  subst hu; exact ⟨List.prefix_refl _, fun w hvw hwv ↦ eq_of_isPrefix_antisymm hwv hvw⟩

/-- In a rooted subtree `T`, `IsDescendantIn T v u` for `v, u ∈ T` is equivalent to
`v.bits <+: u.bits`. -/
theorem isDescendantIn_iff_isPrefix {T : Set BinaryVertex} {r v u : BinaryVertex}
    (hT : IsRootedSubtree T r) (hv : v ∈ T) (hu : u ∈ T) :
    IsDescendantIn T v u ↔ v.bits <+: u.bits := by
  rw [isRootedSubtree_iff_prefix] at hT
  refine ⟨IsDescendantIn.isPrefix, fun hvu ↦ ?_⟩
  obtain ⟨R, hR⟩ := raysIn_nonempty hu
  exact ⟨{w | v.bits <+: w.bits ∧ w.bits <+: u.bits} ∪ R,
    isRayIn_prepend hvu (fun w hvw hwu ↦ (hT.2 u hu).2 w ((hT.2 v hv).1.trans hvw) hwu) hR,
    Or.inr hR.mem_self⟩

theorem isAncestorIn_iff_isPrefix {T : Set BinaryVertex} {r v u : BinaryVertex}
    (hT : IsRootedSubtree T r) (hv : v ∈ T) (hu : u ∈ T) :
    IsAncestorIn T v u ↔ v.bits <+: u.bits := isDescendantIn_iff_isPrefix hT hv hu

theorem isAncestorIn_iff_isAncestor {T : Set BinaryVertex} {r v u : BinaryVertex}
    (hT : IsRootedSubtree T r) (hv : v ∈ T) (hu : u ∈ T) :
    IsAncestorIn T v u ↔ IsAncestor v u := by
  rw [isAncestorIn_iff_isPrefix hT hv hu, isAncestor_iff_isPrefix]

/-- `T` is a subtree of $\mathscr{B}$ (rooted at `origin`). -/
def IsSubtree (T : Set BinaryVertex) : Prop := IsRootedSubtree T origin
theorem isSubtree_def (T : Set BinaryVertex) : IsSubtree T ↔ IsRootedSubtree T origin := Iff.rfl

theorem isSubtree_iff_prefix {T : Set BinaryVertex} :
    IsSubtree T ↔ origin ∈ T ∧ ∀ u ∈ T, ∀ w : BinaryVertex, w.bits <+: u.bits → w ∈ T := by
  rw [isSubtree_def, isRootedSubtree_iff_prefix]; simp

theorem isSubtree_univ : IsSubtree Set.univ := by rw [isSubtree_iff_prefix]; simp

/-- Height truncation $\mathscr{T}^h = \{v \in \mathscr{T} : h(v) \le h\}$ of a set of vertices. -/
def truncateTree (T : Set BinaryVertex) (h : ℕ) : Set BinaryVertex := {v ∈ T | height v ≤ h}
theorem truncateTree_def (T : Set BinaryVertex) (h : ℕ) :
    truncateTree T h = {v ∈ T | height v ≤ h} := rfl
@[simp] theorem mem_truncateTree_iff {T : Set BinaryVertex} {h : ℕ} {v : BinaryVertex} :
    v ∈ truncateTree T h ↔ v ∈ T ∧ height v ≤ h := Iff.rfl

theorem isRootedSubtree_truncateTree {T : Set BinaryVertex} {r : BinaryVertex} {h : ℕ}
    (hT : IsRootedSubtree T r) (hr : height r ≤ h) :
    IsRootedSubtree (truncateTree T h) r := by
  rw [isRootedSubtree_iff_prefix] at hT ⊢
  refine ⟨⟨hT.1, hr⟩, fun u ⟨huT, huh⟩ ↦ ⟨(hT.2 u huT).1, fun w hrw hwu ↦ ?_⟩⟩
  have hwh : height w ≤ height u := by simpa [height] using hwu.length_le
  exact ⟨(hT.2 u huT).2 w hrw hwu, hwh.trans huh⟩

theorem isSubtree_truncateTree {T : Set BinaryVertex} (hT : IsSubtree T) (h : ℕ) :
    IsSubtree (truncateTree T h) := isRootedSubtree_truncateTree hT (by simp)

/-- The truncated binary tree $\mathscr{B}^M$ of vertices of height at most `M`. -/
def binaryTreeTrunc (M : ℕ) : Set BinaryVertex := truncateTree Set.univ M
theorem binaryTreeTrunc_def (M : ℕ) : binaryTreeTrunc M = truncateTree Set.univ M := rfl
@[simp] theorem mem_binaryTreeTrunc_iff {M : ℕ} {v : BinaryVertex} :
    v ∈ binaryTreeTrunc M ↔ height v ≤ M := by simp [binaryTreeTrunc]
theorem isSubtree_binaryTreeTrunc (M : ℕ) : IsSubtree (binaryTreeTrunc M) :=
  isSubtree_truncateTree isSubtree_univ M

/-- Predicate stating that `T` has uniformly bounded vertex heights. -/
def HasFiniteHeight (T : Set BinaryVertex) : Prop := ∃ M : ℕ, ∀ v ∈ T, height v ≤ M
theorem hasFiniteHeight_def (T : Set BinaryVertex) :
    HasFiniteHeight T ↔ ∃ M : ℕ, ∀ v ∈ T, height v ≤ M := Iff.rfl

theorem HasFiniteHeight.bddAbove_image_height {T : Set BinaryVertex} (h : HasFiniteHeight T) :
    BddAbove (height '' T) := by
  obtain ⟨M, hM⟩ := h; exact ⟨M, fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hM v hv⟩

theorem HasFiniteHeight.mono {S T : Set BinaryVertex} (hST : S ⊆ T) (hT : HasFiniteHeight T) :
    HasFiniteHeight S := by obtain ⟨M, hM⟩ := hT; exact ⟨M, fun v hv ↦ hM v (hST hv)⟩

theorem hasFiniteHeight_truncateTree (T : Set BinaryVertex) (h : ℕ) :
    HasFiniteHeight (truncateTree T h) := ⟨h, fun _ hv ↦ hv.2⟩

theorem hasFiniteHeight_binaryTreeTrunc (M : ℕ) : HasFiniteHeight (binaryTreeTrunc M) :=
  hasFiniteHeight_truncateTree Set.univ M

theorem HasFiniteHeight.finite {T : Set BinaryVertex} (hT : HasFiniteHeight T) : T.Finite := by
  obtain ⟨M, hM⟩ := hT
  have hcov : T ⊆ ⋃ n ∈ Finset.range (M + 1), binaryTreeLevel n := fun v hv ↦ by
    simp only [Set.mem_iUnion, Finset.mem_range, mem_binaryTreeLevel_iff]
    exact ⟨height v, Nat.lt_succ_of_le (hM v hv), rfl⟩
  exact (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ ↦
    Set.toFinite (binaryTreeLevel n)).subset hcov

/-- The height $h(\mathscr{T}) = \sup_{v \in \mathscr{T}} h(v)$ of a tree `T`. -/
noncomputable def treeHeight (T : Set BinaryVertex) : ℕ := sSup (height '' T)
theorem treeHeight_def (T : Set BinaryVertex) : treeHeight T = sSup (height '' T) := rfl

theorem height_le_treeHeight {T : Set BinaryVertex} (hfin : HasFiniteHeight T)
    {v : BinaryVertex} (hv : v ∈ T) : height v ≤ treeHeight T :=
  le_csSup hfin.bddAbove_image_height ⟨v, hv, rfl⟩

theorem exists_mem_height_eq_treeHeight {T : Set BinaryVertex} (hne : T.Nonempty)
    (hfin : HasFiniteHeight T) : ∃ v ∈ T, height v = treeHeight T := by
  simpa [treeHeight] using Nat.sSup_mem (hne.image height) hfin.bddAbove_image_height

theorem treeHeight_eq_iff {T : Set BinaryVertex} {M : ℕ} (hne : T.Nonempty)
    (hfin : HasFiniteHeight T) :
    treeHeight T = M ↔ (∀ v ∈ T, height v ≤ M) ∧ ∃ v ∈ T, height v = M := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ hv ↦ height_le_treeHeight hfin hv,
    exists_mem_height_eq_treeHeight hne hfin⟩, fun ⟨hle, v₀, hv₀, hv₀_eq⟩ ↦ ?_⟩
  exact le_antisymm (csSup_le (hne.image height) fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hle v hv)
    (hv₀_eq ▸ height_le_treeHeight hfin hv₀)

@[simp] theorem treeHeight_binaryTreeTrunc (M : ℕ) : treeHeight (binaryTreeTrunc M) = M := by
  rw [treeHeight_eq_iff ⟨origin, by simp⟩ (hasFiniteHeight_binaryTreeTrunc M)]
  refine ⟨fun _ hv ↦ mem_binaryTreeTrunc_iff.mp hv, ⟨List.replicate M 0⟩, ?_, by simp⟩; simp

private lemma isRayIn_prefix_interval {T : Set BinaryVertex} {r v w : BinaryVertex}
    (hT : IsRootedSubtree T r) (hv : v ∈ T) (hwT : w ∈ T) (hvw : v.bits <+: w.bits)
    (hleaf : ∀ b : Fin 2, child b w ∉ T) :
    IsRayIn T v {u : BinaryVertex | v.bits <+: u.bits ∧ u.bits <+: w.bits} := by
  have hR_w : IsRayIn T w {w} := ⟨Set.singleton_subset_iff.mpr hwT, Or.inr ⟨0, fun _ ↦ w, rfl,
    fun j ↦ Fin.elim0 j, fun x hx hc ↦ by
      obtain ⟨b, rfl⟩ := isChild_iff_exists.mp hc; exact hleaf b hx, by simp⟩⟩
  have hrw : r.bits <+: v.bits := (isRootedSubtree_iff_prefix.mp hT).2 v hv |>.1
  have hmem : ∀ u, v.bits <+: u.bits → u.bits <+: w.bits → u ∈ T := fun u hvu huw ↦
    (isRootedSubtree_iff_prefix.mp hT).2 w hwT |>.2 u (hrw.trans hvu) huw
  have hprep := isRayIn_prepend hvw hmem hR_w
  have hset : {u | v.bits <+: u.bits ∧ u.bits <+: w.bits} ∪ {w} =
      {u | v.bits <+: u.bits ∧ u.bits <+: w.bits} :=
    Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr ⟨hvw, List.prefix_refl _⟩)
  rwa [hset] at hprep

/-- In a finite-height rooted subtree `T`, rays rooted at `v ∈ T` correspond bijectively to leaves
`w ∈ T` having `v.bits` as a prefix. -/
theorem isRayIn_iff_exists_leaf_of_isRootedSubtree {T : Set BinaryVertex} {r v : BinaryVertex}
    {R : Set BinaryVertex} (hT : IsRootedSubtree T r) (hv : v ∈ T) (hfin : HasFiniteHeight T) :
    IsRayIn T v R ↔
      ∃ w ∈ T, v.bits <+: w.bits ∧ (∀ b : Fin 2, child b w ∉ T) ∧
        R = {u : BinaryVertex | v.bits <+: u.bits ∧ u.bits <+: w.bits} := by
  constructor
  · rintro ⟨hsub, ⟨f, rfl, hf, rfl⟩ | ⟨m, f, hf0, hf, hleaf, rfl⟩⟩
    · obtain ⟨M, hM⟩ := hfin
      have hbad := hM (f (M + 1)) (hsub ⟨M + 1, rfl⟩)
      rw [nat_chain_height hf] at hbad; omega
    · exact ⟨f (Fin.last m), hsub ⟨Fin.last m, rfl⟩,
        hf0 ▸ fin_chain_isPrefix hf (Fin.zero_le _),
        fun b hb ↦ hleaf (child b _) hb (isChild_child b _), fin_chain_range_eq hf0 hf⟩
  · rintro ⟨w, hwT, hvw, hleaf, rfl⟩; exact isRayIn_prefix_interval hT hv hwT hvw hleaf

theorem isRayIn_iff_exists_leaf {T : Set BinaryVertex} {v : BinaryVertex} {R : Set BinaryVertex}
    (hT : IsRootedSubtree T v) (hfin : HasFiniteHeight T) :
    IsRayIn T v R ↔
      ∃ w ∈ T, v.bits <+: w.bits ∧ (∀ b : Fin 2, child b w ∉ T) ∧
        R = {u : BinaryVertex | v.bits <+: u.bits ∧ u.bits <+: w.bits} :=
  isRayIn_iff_exists_leaf_of_isRootedSubtree hT hT.1 hfin

end Papers.arxiv_2409_12280
