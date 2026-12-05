module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shafiq ur Rehman, Raheela Tahir, Farhat
   Noor, "Some Properties of Order-Divisor Graphs of Finite Groups", arXiv:2408.14104v1,
   https://arxiv.org/abs/2408.14104. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Order-Divisor Graphs of Finite Groups: Core Definitions

This module defines the order-divisor graph $OD(G)$ of a group $G$ (both multiplicative
`orderDivisorGraph` and additive `addOrderDivisorGraph`), the canonical graph isomorphism between
`addOrderDivisorGraph A` and `orderDivisorGraph (Multiplicative A)`, the composite-number
predicate `IsComposite`, and the lower/upper neighbor sets and lower/upper vertex degrees
$L\mathrm{deg}(x)$ and $U\mathrm{deg}(x)$ within $OD(G)$.

## Main declarations

* `Papers.arxiv_2408_14104.orderDivisorGraph`: The order-divisor graph $OD(G)$ of a
  multiplicative group $G$, with vertex set $G$ and adjacency between elements of distinct orders
  one of which divides the other.
* `Papers.arxiv_2408_14104.addOrderDivisorGraph`: The order-divisor graph $OD(A)$ of an additive
  group $A$ (such as $\mathbb{Z}_n = \mathrm{ZMod}\ n$).
* `Papers.arxiv_2408_14104.addOrderDivisorGraphIso`: The canonical graph isomorphism
  `addOrderDivisorGraph A ≃g orderDivisorGraph (Multiplicative A)`.
* `Papers.arxiv_2408_14104.IsComposite`: Predicate asserting that a natural number $n$ is
  composite ($1 < n$ and $\neg n.\mathrm{Prime}$).
* `Papers.arxiv_2408_14104.IsLowerVertex`, `Papers.arxiv_2408_14104.IsUpperVertex`: The
  lower-vertex / upper-vertex orientation on edges of $OD(G)$.
* `Papers.arxiv_2408_14104.lowerNeighbors`, `Papers.arxiv_2408_14104.upperNeighbors`,
  `Papers.arxiv_2408_14104.lowerDegree`, `Papers.arxiv_2408_14104.upperDegree`: Lower and
  upper neighbor finsets and lower/upper degrees $L\mathrm{deg}(x)$ and $U\mathrm{deg}(x)$ in
  $OD(G)$ (with additive counterparts `addLowerNeighbors`, `addUpperNeighbors`,
  `addLowerDegree`, `addUpperDegree`).
* `Papers.arxiv_2408_14104.degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree`: Partition of
  the degree of any vertex in $OD(G)$ as $\mathrm{deg}(x) = L\mathrm{deg}(x) + U\mathrm{deg}(x)$.

## Source correspondence

* Order-divisor graph $OD(G)$: `Main-ODG-2.tex`, lines 137--139 and
  210--218.
* Lower and upper vertices: `Main-ODG-2.tex`, Definition (lines
  394--396).
* Lower and upper degrees $L\mathrm{deg}(x)$ and $U\mathrm{deg}(x)$:
  `Main-ODG-2.tex`, Definition (lines 397--399).
-/

public section

namespace Papers.arxiv_2408_14104

open SimpleGraph Finset

/-! ### Composite natural numbers -/

/-- A natural number `n` is composite if `1 < n` and `n` is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime

theorem isComposite_def (n : ℕ) : IsComposite n = (1 < n ∧ ¬ n.Prime) := by rfl

@[simp, grind =]
theorem isComposite_iff {n : ℕ} : IsComposite n ↔ 1 < n ∧ ¬ n.Prime := by rfl

instance instDecidablePredIsComposite : DecidablePred IsComposite :=
  fun n ↦ decidable_of_iff (1 < n ∧ ¬ n.Prime) isComposite_iff.symm

theorem IsComposite.one_lt {n : ℕ} (h : IsComposite n) : 1 < n := h.1

theorem IsComposite.not_prime {n : ℕ} (h : IsComposite n) : ¬ n.Prime := h.2

theorem IsComposite.ne_zero {n : ℕ} (h : IsComposite n) : n ≠ 0 := by
  have := h.1
  omega

theorem IsComposite.ne_one {n : ℕ} (h : IsComposite n) : n ≠ 1 := by
  have := h.1
  omega

theorem not_isComposite_zero : ¬ IsComposite 0 := by
  simp

theorem not_isComposite_one : ¬ IsComposite 1 := by
  simp

theorem Nat.Prime.not_isComposite {p : ℕ} (hp : p.Prime) : ¬ IsComposite p := by
  simp [hp]

theorem isComposite_of_dvd {m n : ℕ} (hm : IsComposite m) (hdvd : m ∣ n) (hn : 0 < n) :
    IsComposite n := by
  have hle : m ≤ n := Nat.le_of_dvd hn hdvd
  refine ⟨lt_of_lt_of_le hm.1 hle, fun hprime ↦ ?_⟩
  rcases hprime.eq_one_or_self_of_dvd m hdvd with rfl | rfl
  · exact hm.ne_one rfl
  · exact hm.2 hprime

theorem isComposite_mul {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : IsComposite (a * b) := by
  have hlt : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
  refine ⟨by omega, fun hprime ↦ ?_⟩
  rcases (Nat.dvd_prime hprime).mp (dvd_mul_right a b) with h1 | hab
  · omega
  · omega

/-! ### Order-divisor graph of a multiplicative or additive group -/

/-- The order-divisor graph $OD(G)$ of a group $G$: vertices are elements of $G$, and two vertices
$a, b \in G$ are adjacent if and only if they have distinct orders and the order of one divides the
order of the other. -/
def orderDivisorGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj a b := orderOf a ≠ orderOf b ∧ (orderOf a ∣ orderOf b ∨ orderOf b ∣ orderOf a)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem orderDivisorGraph_def (G : Type*) [Group G] :
    orderDivisorGraph G =
      { Adj := fun a b ↦ orderOf a ≠ orderOf b ∧ (orderOf a ∣ orderOf b ∨ orderOf b ∣ orderOf a)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem orderDivisorGraph_adj {G : Type*} [Group G] {a b : G} :
    (orderDivisorGraph G).Adj a b ↔
      orderOf a ≠ orderOf b ∧ (orderOf a ∣ orderOf b ∨ orderOf b ∣ orderOf a) := by rfl

/-- The order-divisor graph $OD(A)$ of an additive group $A$: vertices are elements of $A$, and two
vertices $a, b \in A$ are adjacent if and only if they have distinct additive orders and the
additive order of one divides the additive order of the other. -/
def addOrderDivisorGraph (A : Type*) [AddGroup A] : SimpleGraph A where
  Adj a b := addOrderOf a ≠ addOrderOf b ∧
    (addOrderOf a ∣ addOrderOf b ∨ addOrderOf b ∣ addOrderOf a)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem addOrderDivisorGraph_def (A : Type*) [AddGroup A] :
    addOrderDivisorGraph A =
      { Adj := fun a b ↦ addOrderOf a ≠ addOrderOf b ∧
          (addOrderOf a ∣ addOrderOf b ∨ addOrderOf b ∣ addOrderOf a)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem addOrderDivisorGraph_adj {A : Type*} [AddGroup A] {a b : A} :
    (addOrderDivisorGraph A).Adj a b ↔
      addOrderOf a ≠ addOrderOf b ∧
        (addOrderOf a ∣ addOrderOf b ∨ addOrderOf b ∣ addOrderOf a) := by rfl

/-- The canonical graph isomorphism between `addOrderDivisorGraph A` and
`orderDivisorGraph (Multiplicative A)`. -/
def addOrderDivisorGraphIso (A : Type*) [AddGroup A] :
    addOrderDivisorGraph A ≃g orderDivisorGraph (Multiplicative A) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by
    intro a b
    simp [orderOf_ofAdd_eq_addOrderOf]

@[simp]
theorem addOrderDivisorGraphIso_apply {A : Type*} [AddGroup A] (a : A) :
    addOrderDivisorGraphIso A a = Multiplicative.ofAdd a := by rfl

@[simp]
theorem addOrderDivisorGraphIso_symm_apply {A : Type*} [AddGroup A] (a : Multiplicative A) :
    (addOrderDivisorGraphIso A).symm a = Multiplicative.toAdd a := by rfl

/-- A group isomorphism induces a graph isomorphism between order-divisor graphs. -/
def orderDivisorGraphIsoOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    orderDivisorGraph G ≃g orderDivisorGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp [MulEquiv.orderOf_eq]

@[simp]
theorem orderDivisorGraphIsoOfMulEquiv_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x : G) :
    orderDivisorGraphIsoOfMulEquiv e x = e x := by rfl

@[simp]
theorem orderDivisorGraphIsoOfMulEquiv_symm_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (y : H) :
    (orderDivisorGraphIsoOfMulEquiv e).symm y = e.symm y := by rfl

/-! ### Universal identity vertex and connectedness -/

section FiniteGroup

variable {G : Type*} [Group G]

theorem orderDivisorGraph_adj_one_iff {x : G} :
    (orderDivisorGraph G).Adj 1 x ↔ x ≠ 1 := by
  refine ⟨fun h hx ↦ h.1 (by simp [hx]), fun hx ↦ ?_⟩
  have hne1 : orderOf x ≠ 1 := by
    rwa [ne_eq, orderOf_eq_one_iff]
  exact ⟨by simp [hne1.symm], Or.inl (by simp)⟩

theorem orderDivisorGraph_one_adj_iff {x : G} :
    (orderDivisorGraph G).Adj x 1 ↔ x ≠ 1 := by
  rw [adj_comm, orderDivisorGraph_adj_one_iff]

/-- In any group `G`, the identity element `1` is adjacent to every other vertex in
`orderDivisorGraph G`. -/
theorem isUniversal_orderDivisorGraph_one :
    (orderDivisorGraph G).IsUniversal (1 : G) := by
  intro x hx
  exact orderDivisorGraph_adj_one_iff.mpr hx.symm

/-- In any group `G`, `starGraph 1` is a spanning subgraph of `orderDivisorGraph G`. -/
theorem starGraph_one_le_orderDivisorGraph :
    starGraph (1 : G) ≤ orderDivisorGraph G :=
  starGraph_le_iff.mpr isUniversal_orderDivisorGraph_one

/-- In any group `G`, `orderDivisorGraph G` is connected. -/
theorem connected_orderDivisorGraph :
    (orderDivisorGraph G).Connected :=
  .of_isUniversal isUniversal_orderDivisorGraph_one

/-- In any finite group `G`, the degree of the identity element `1` in `orderDivisorGraph G` is
`|G| - 1`. -/
theorem degree_orderDivisorGraph_one [Fintype G] [DecidableRel (orderDivisorGraph G).Adj] :
    (orderDivisorGraph G).degree (1 : G) = Fintype.card G - 1 := by
  classical
  have hset : (orderDivisorGraph G).neighborFinset (1 : G) = Finset.univ.erase (1 : G) := by
    ext x
    rw [mem_neighborFinset, orderDivisorGraph_adj_one_iff, Finset.mem_erase]
    simp
  rw [SimpleGraph.degree, hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

end FiniteGroup

section FiniteAddGroup

variable {A : Type*} [AddGroup A]

theorem addOrderDivisorGraph_adj_zero_iff {x : A} :
    (addOrderDivisorGraph A).Adj 0 x ↔ x ≠ 0 := by
  have := @orderDivisorGraph_adj_one_iff (Multiplicative A) _ (Multiplicative.ofAdd x)
  simpa [orderOf_ofAdd_eq_addOrderOf] using this

theorem addOrderDivisorGraph_zero_adj_iff {x : A} :
    (addOrderDivisorGraph A).Adj x 0 ↔ x ≠ 0 := by
  rw [adj_comm, addOrderDivisorGraph_adj_zero_iff]

/-- In any additive group `A`, `0` is a universal vertex of `addOrderDivisorGraph A`. -/
theorem isUniversal_addOrderDivisorGraph_zero :
    (addOrderDivisorGraph A).IsUniversal (0 : A) := by
  intro x hx
  exact addOrderDivisorGraph_adj_zero_iff.mpr hx.symm

/-- In any additive group `A`, `addOrderDivisorGraph A` is connected. -/
theorem connected_addOrderDivisorGraph :
    (addOrderDivisorGraph A).Connected :=
  .of_isUniversal isUniversal_addOrderDivisorGraph_zero

/-- In any finite additive group `A`, the degree of `0` in `addOrderDivisorGraph A` is
`|A| - 1`. -/
theorem degree_addOrderDivisorGraph_zero [Fintype A] [DecidableRel (addOrderDivisorGraph A).Adj] :
    (addOrderDivisorGraph A).degree (0 : A) = Fintype.card A - 1 := by
  classical
  have hset : (addOrderDivisorGraph A).neighborFinset (0 : A) = Finset.univ.erase (0 : A) := by
    ext x
    rw [mem_neighborFinset, addOrderDivisorGraph_adj_zero_iff, Finset.mem_erase]
    simp
  rw [SimpleGraph.degree, hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

end FiniteAddGroup

/-! ### Lower and upper vertices and lower/upper degrees -/

section LowerUpperDegree

variable {G : Type*} [Group G]

/-- In an edge `{x, y}` of `orderDivisorGraph G`, `x` is a lower vertex relative to `y` if the
order of `x` strictly divides the order of `y`. -/
def IsLowerVertex (x y : G) : Prop :=
  orderOf x ≠ orderOf y ∧ orderOf x ∣ orderOf y

theorem isLowerVertex_def (x y : G) :
    IsLowerVertex x y = (orderOf x ≠ orderOf y ∧ orderOf x ∣ orderOf y) := by rfl

@[simp, grind =]
theorem isLowerVertex_iff {x y : G} :
    IsLowerVertex x y ↔ orderOf x ≠ orderOf y ∧ orderOf x ∣ orderOf y := by rfl

/-- In an edge `{x, y}` of `orderDivisorGraph G`, `y` is an upper vertex relative to `x` if the
order of `x` strictly divides the order of `y`. -/
def IsUpperVertex (y x : G) : Prop :=
  orderOf x ≠ orderOf y ∧ orderOf x ∣ orderOf y

theorem isUpperVertex_def (y x : G) :
    IsUpperVertex y x = (orderOf x ≠ orderOf y ∧ orderOf x ∣ orderOf y) := by rfl

@[simp, grind =]
theorem isUpperVertex_iff {y x : G} :
    IsUpperVertex y x ↔ orderOf x ≠ orderOf y ∧ orderOf x ∣ orderOf y := by rfl

theorem isUpperVertex_iff_isLowerVertex {x y : G} :
    IsUpperVertex y x ↔ IsLowerVertex x y := by rfl

theorem orderDivisorGraph_adj_iff_isLowerVertex_or_isUpperVertex {x y : G} :
    (orderDivisorGraph G).Adj x y ↔ IsLowerVertex y x ∨ IsUpperVertex y x := by
  simp [IsLowerVertex, IsUpperVertex, ne_comm, or_comm, and_or_left]

theorem not_isLowerVertex_and_isUpperVertex {x y : G} :
    ¬ (IsLowerVertex y x ∧ IsUpperVertex y x) := by
  rintro ⟨⟨hne, h1⟩, ⟨_, h2⟩⟩
  exact hne (Nat.dvd_antisymm h1 h2)

/-- The finset of lower neighbors of `x` in `orderDivisorGraph G`: elements `y : G` whose order
strictly divides `orderOf x`. -/
noncomputable def lowerNeighbors [Fintype G] (x : G) : Finset G :=
  by classical exact Finset.univ.filter (fun y ↦ IsLowerVertex y x)

theorem lowerNeighbors_def [Fintype G] (x : G) :
    lowerNeighbors x =
      by classical exact Finset.univ.filter (fun y ↦ IsLowerVertex y x) := by rfl

@[simp]
theorem mem_lowerNeighbors [Fintype G] {x y : G} :
    y ∈ lowerNeighbors x ↔ orderOf y ≠ orderOf x ∧ orderOf y ∣ orderOf x := by
  classical
  simp [lowerNeighbors_def]

/-- The finset of upper neighbors of `x` in `orderDivisorGraph G`: elements `y : G` whose order is
a proper multiple of `orderOf x`. -/
noncomputable def upperNeighbors [Fintype G] (x : G) : Finset G :=
  by classical exact Finset.univ.filter (fun y ↦ IsUpperVertex y x)

theorem upperNeighbors_def [Fintype G] (x : G) :
    upperNeighbors x =
      by classical exact Finset.univ.filter (fun y ↦ IsUpperVertex y x) := by rfl

@[simp]
theorem mem_upperNeighbors [Fintype G] {x y : G} :
    y ∈ upperNeighbors x ↔ orderOf x ≠ orderOf y ∧ orderOf x ∣ orderOf y := by
  classical
  simp [upperNeighbors_def]

/-- The lower degree $L\mathrm{deg}(x)$ of a vertex $x$ in $OD(G)$: the number of lower vertices
adjacent to $x$. -/
noncomputable def lowerDegree [Fintype G] (x : G) : ℕ :=
  (lowerNeighbors x).card

theorem lowerDegree_def [Fintype G] (x : G) :
    lowerDegree x = (lowerNeighbors x).card := by rfl

/-- The upper degree $U\mathrm{deg}(x)$ of a vertex $x$ in $OD(G)$: the number of upper vertices
adjacent to $x$. -/
noncomputable def upperDegree [Fintype G] (x : G) : ℕ :=
  (upperNeighbors x).card

theorem upperDegree_def [Fintype G] (x : G) :
    upperDegree x = (upperNeighbors x).card := by rfl

theorem disjoint_lowerNeighbors_upperNeighbors [Fintype G] (x : G) :
    Disjoint (lowerNeighbors x) (upperNeighbors x) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [mem_lowerNeighbors] at hy1
  rw [mem_upperNeighbors] at hy2
  exact hy1.1 (Nat.dvd_antisymm hy1.2 hy2.2)

theorem neighborFinset_orderDivisorGraph_eq_union [Fintype G] [DecidableEq G]
    [DecidableRel (orderDivisorGraph G).Adj] (x : G) :
    (orderDivisorGraph G).neighborFinset x = lowerNeighbors x ∪ upperNeighbors x := by
  ext y
  simp only [mem_neighborFinset, Finset.mem_union, mem_lowerNeighbors, mem_upperNeighbors,
    orderDivisorGraph_adj]
  tauto

/-- Every vertex degree in $OD(G)$ decomposes as
$\mathrm{deg}(x) = L\mathrm{deg}(x) + U\mathrm{deg}(x)$. -/
theorem degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree [Fintype G]
    [DecidableRel (orderDivisorGraph G).Adj] (x : G) :
    (orderDivisorGraph G).degree x = lowerDegree x + upperDegree x := by
  classical
  rw [SimpleGraph.degree, neighborFinset_orderDivisorGraph_eq_union,
    Finset.card_union_of_disjoint (disjoint_lowerNeighbors_upperNeighbors x),
    lowerDegree_def, upperDegree_def]

end LowerUpperDegree

section AddLowerUpperDegree

variable {A : Type*} [AddGroup A]

/-- The finset of lower neighbors of `x` in `addOrderDivisorGraph A`: elements `y : A` whose
additive order strictly divides `addOrderOf x`. -/
noncomputable def addLowerNeighbors [Fintype A] (x : A) : Finset A :=
  by classical exact Finset.univ.filter (fun y ↦ addOrderOf y ≠ addOrderOf x ∧
    addOrderOf y ∣ addOrderOf x)

theorem addLowerNeighbors_def [Fintype A] (x : A) :
    addLowerNeighbors x =
      by classical exact Finset.univ.filter (fun y ↦ addOrderOf y ≠ addOrderOf x ∧
        addOrderOf y ∣ addOrderOf x) := by rfl

@[simp]
theorem mem_addLowerNeighbors [Fintype A] {x y : A} :
    y ∈ addLowerNeighbors x ↔ addOrderOf y ≠ addOrderOf x ∧ addOrderOf y ∣ addOrderOf x := by
  classical
  simp [addLowerNeighbors_def]

/-- The finset of upper neighbors of `x` in `addOrderDivisorGraph A`: elements `y : A` whose
additive order is a proper multiple of `addOrderOf x`. -/
noncomputable def addUpperNeighbors [Fintype A] (x : A) : Finset A :=
  by classical exact Finset.univ.filter (fun y ↦ addOrderOf x ≠ addOrderOf y ∧
    addOrderOf x ∣ addOrderOf y)

theorem addUpperNeighbors_def [Fintype A] (x : A) :
    addUpperNeighbors x =
      by classical exact Finset.univ.filter (fun y ↦ addOrderOf x ≠ addOrderOf y ∧
        addOrderOf x ∣ addOrderOf y) := by rfl

@[simp]
theorem mem_addUpperNeighbors [Fintype A] {x y : A} :
    y ∈ addUpperNeighbors x ↔ addOrderOf x ≠ addOrderOf y ∧ addOrderOf x ∣ addOrderOf y := by
  classical
  simp [addUpperNeighbors_def]

/-- The lower degree $L\mathrm{deg}(x)$ of a vertex $x$ in $OD(A)$ for an additive group $A$. -/
noncomputable def addLowerDegree [Fintype A] (x : A) : ℕ :=
  (addLowerNeighbors x).card

theorem addLowerDegree_def [Fintype A] (x : A) :
    addLowerDegree x = (addLowerNeighbors x).card := by rfl

/-- The upper degree $U\mathrm{deg}(x)$ of a vertex $x$ in $OD(A)$ for an additive group $A$. -/
noncomputable def addUpperDegree [Fintype A] (x : A) : ℕ :=
  (addUpperNeighbors x).card

theorem addUpperDegree_def [Fintype A] (x : A) :
    addUpperDegree x = (addUpperNeighbors x).card := by rfl

theorem disjoint_addLowerNeighbors_addUpperNeighbors [Fintype A] (x : A) :
    Disjoint (addLowerNeighbors x) (addUpperNeighbors x) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [mem_addLowerNeighbors] at hy1
  rw [mem_addUpperNeighbors] at hy2
  exact hy1.1 (Nat.dvd_antisymm hy1.2 hy2.2)

theorem neighborFinset_addOrderDivisorGraph_eq_union [Fintype A] [DecidableEq A]
    [DecidableRel (addOrderDivisorGraph A).Adj] (x : A) :
    (addOrderDivisorGraph A).neighborFinset x = addLowerNeighbors x ∪ addUpperNeighbors x := by
  ext y
  simp only [mem_neighborFinset, Finset.mem_union, mem_addLowerNeighbors, mem_addUpperNeighbors,
    addOrderDivisorGraph_adj]
  tauto

/-- Every vertex degree in $OD(A)$ decomposes as
$\mathrm{deg}(x) = L\mathrm{deg}(x) + U\mathrm{deg}(x)$. -/
theorem degree_addOrderDivisorGraph_eq_addLowerDegree_add_addUpperDegree [Fintype A]
    [DecidableRel (addOrderDivisorGraph A).Adj] (x : A) :
    (addOrderDivisorGraph A).degree x = addLowerDegree x + addUpperDegree x := by
  classical
  rw [SimpleGraph.degree, neighborFinset_addOrderDivisorGraph_eq_union,
    Finset.card_union_of_disjoint (disjoint_addLowerNeighbors_addUpperNeighbors x),
    addLowerDegree_def, addUpperDegree_def]

end AddLowerUpperDegree

end Papers.arxiv_2408_14104
