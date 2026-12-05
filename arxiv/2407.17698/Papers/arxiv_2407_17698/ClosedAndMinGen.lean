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

public import Papers.arxiv_2407_17698.EquidecDefs

/-!
# Closed Sets, Minimal Generating Sets in Free Magmas, and Closed Submagmas

Formalization under standard Lean axioms of Sections 2.5–2.6 (*Minimal generator sets $\mathcal{G}$
and closed sets*) and Lemma 6.2 (*Closed submagmas of a free magma*) of Carles Cardó,
*Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`
(`equi.tex`).

## Main declarations

- **Closed sets and closed submagmas**:
  `AddMagma.IsClosedSet`, `AddMagma.ClosedSet`, `AddMagma.IsClosedSet.complSubsemigroup`,
  `AddSubsemigroup.IsClosed`, `AddSubsemigroup.isClosed_iff`, `AddSubsemigroup.giClosure`.
- **Minimal generating sets $\mathcal{G}(N)$ in free magmas**:
  `FreeAddMagma.submagmaSupport`, `FreeAddMagma.minGenSet`, `FreeAddMagma.mem_minGenSet_iff`,
  `FreeAddMagma.minGenSet_eq_image_indecSet`, `FreeAddMagma.closure_minGenSet`,
  `FreeAddMagma.minGenSet_closure_subset`, `FreeAddMagma.minGenSet_subset_of_closure_eq`,
  `FreeAddMagma.isLeast_minGenSet`, `FreeAddMagma.add_mem_iff_or_mem_minGenSet`.
- **Statement discrepancy witnesses and closed-submagma order isomorphism**:
  `FreeAddMagma.not_monotone_minGenSet`, `FreeAddMagma.not_antitone_minGenSet`,
  `FreeAddMagma.not_galoisConnection_closure_minGenSet`,
  `FreeAddMagma.not_galoisConnection_nonempty_closure_minGenSet`,
  `FreeAddMagma.isClosed_iff_minGenSet_subset_range_of`,
  `AddSubsemigroup.IsClosed.minGenSet_eq_image_of`, `FreeAddMagma.closedSubmagmaOrderIso`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`):
- Section 2 (`\label{Preliminaries}`, lines 222–246):
  - Definition 2.7 & Lemma 2.8 (`\label{DefMinGen}`, lines 224–235):
    `FreeAddMagma.submagmaSupport`, `FreeAddMagma.minGenSet`, `FreeAddMagma.closure_minGenSet`,
    `FreeAddMagma.minGenSet_closure_subset`, `FreeAddMagma.minGenSet_subset_of_closure_eq`,
    `FreeAddMagma.isLeast_minGenSet`.
  - Lemma 2.9 (`\label{SubmagmaCondition}`, lines 237–240):
    `FreeAddMagma.add_mem_iff_or_mem_minGenSet`.
  - Definition 2.10 & lattice/complement remarks (lines 242–246):
    `AddMagma.IsClosedSet`, `AddMagma.ClosedSet`, `AddMagma.IsClosedSet.complSubsemigroup`,
    `AddSubsemigroup.IsClosed`, `AddSubsemigroup.isClosed_iff`.
- Section 6 (`\label{ClosedSubMagmas}`, lines 706–713):
  - Lemma 6.2 (`\label{LemaClosedMagmas}`, lines 706–713):
    `FreeAddMagma.isClosed_iff_minGenSet_subset_range_of`,
    `AddSubsemigroup.IsClosed.minGenSet_eq_image_of`, `FreeAddMagma.closedSubmagmaOrderIso`.

## Formalization Notes

- **`arXiv:2407.17698v1`, Section 2, Lemma 2.8 (lines 232–233)**:
  The first three claims of Lemma 2.8 hold unconditionally: $\mathcal{G}(N)$ is the unique minimal
  generating set of $N$ (`FreeAddMagma.isLeast_minGenSet`,
  `FreeAddMagma.minGenSet_subset_of_closure_eq`), $\langle \mathcal{G}(N) \rangle = N$
  (`FreeAddMagma.closure_minGenSet`), and $\mathcal{G}(\langle X \rangle) \subseteq X$
  (`FreeAddMagma.minGenSet_closure_subset`). However, the concluding sentence *"In particular,
  $\langle \cdot \rangle$ and $\mathcal{G}$ form a Galois connection"* is a statement discrepancy
  when $\langle \cdot \rangle$ and $\mathcal{G}$ are viewed on all subsets and (non-empty)
  submagmas of $\mathbb{M}_A$: because decomposing elements within a larger submagma can eliminate
  composite generators while introducing shorter ones, $\mathcal{G}$ is neither monotone nor
  antitone (`FreeAddMagma.not_monotone_minGenSet`, `FreeAddMagma.not_antitone_minGenSet`). On the
  cyclic free magma $\mathbb{M} = \mathbb{M}_{\{1\}}$, taking $X = \{1 + 1\}$ and $N = \mathbb{M}$
  yields $\langle X \rangle \subseteq N$ whereas $X \not\subseteq \{1\} = \mathcal{G}(N)$
  (`FreeAddMagma.not_galoisConnection_closure_minGenSet`, and restricted to non-empty subsets and
  non-empty submagmas in `FreeAddMagma.not_galoisConnection_nonempty_closure_minGenSet`). Two
  companion order-theoretic statements hold cleanly: $\langle \cdot \rangle$ and underlying-set
  coercion form a Galois insertion on any magma (`AddSubsemigroup.giClosure`), and restricting to
  closed submagmas of $\mathbb{M}_A$ yields an order isomorphism with subsets of the generator set
  (`FreeAddMagma.closedSubmagmaOrderIso`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17698

/-! ### 1. Closed Sets and Closed Submagmas -/

namespace AddMagma

section ClosedSet

variable {M : Type*} [Add M]

/-- A subset `X` of an additive magma `M` is closed if `x + y ∈ X` implies `x ∈ X` and `y ∈ X`. -/
def IsClosedSet (X : Set M) : Prop := ∀ ⦃x y : M⦄, x + y ∈ X → x ∈ X ∧ y ∈ X

lemma isClosedSet_def (X : Set M) :
    IsClosedSet X ↔ ∀ ⦃x y : M⦄, x + y ∈ X → x ∈ X ∧ y ∈ X := Iff.rfl

/-- Left summand membership for a closed set `X`. -/
theorem IsClosedSet.left {X : Set M} (hX : IsClosedSet X) {x y : M} (h : x + y ∈ X) : x ∈ X :=
  (hX h).1

/-- Right summand membership for a closed set `X`. -/
theorem IsClosedSet.right {X : Set M} (hX : IsClosedSet X) {x y : M} (h : x + y ∈ X) : y ∈ X :=
  (hX h).2

variable (M) in
@[simp]
theorem isClosedSet_empty : IsClosedSet (∅ : Set M) :=
  fun _ _ h ↦ False.elim h

variable (M) in
@[simp]
theorem isClosedSet_univ : IsClosedSet (Set.univ : Set M) :=
  fun _ _ _ ↦ ⟨trivial, trivial⟩

/-- The intersection of two closed sets is closed. -/
theorem IsClosedSet.inter {X Y : Set M} (hX : IsClosedSet X) (hY : IsClosedSet Y) :
    IsClosedSet (X ∩ Y) :=
  fun _ _ h ↦ ⟨⟨hX.left h.1, hY.left h.2⟩, ⟨hX.right h.1, hY.right h.2⟩⟩

/-- The union of two closed sets is closed. -/
theorem IsClosedSet.union {X Y : Set M} (hX : IsClosedSet X) (hY : IsClosedSet Y) :
    IsClosedSet (X ∪ Y) := by
  rintro x y (h | h)
  · exact ⟨Or.inl (hX.left h), Or.inl (hX.right h)⟩
  · exact ⟨Or.inr (hY.left h), Or.inr (hY.right h)⟩

/-- Arbitrary intersections of closed sets are closed. -/
theorem isClosedSet_sInter {S : Set (Set M)} (hS : ∀ X ∈ S, IsClosedSet X) :
    IsClosedSet (⋂₀ S) :=
  fun _ _ h ↦ ⟨fun X hX ↦ (hS X hX).left (h X hX), fun X hX ↦ (hS X hX).right (h X hX)⟩

/-- Arbitrary unions of closed sets are closed. -/
theorem isClosedSet_sUnion {S : Set (Set M)} (hS : ∀ X ∈ S, IsClosedSet X) :
    IsClosedSet (⋃₀ S) := by
  rintro x y ⟨X, hXS, hxy⟩
  exact ⟨⟨X, hXS, (hS X hXS).left hxy⟩, ⟨X, hXS, (hS X hXS).right hxy⟩⟩

/-- Indexed intersections of closed sets are closed. -/
theorem isClosedSet_iInter {ι : Sort*} {f : ι → Set M} (hf : ∀ i, IsClosedSet (f i)) :
    IsClosedSet (⋂ i, f i) :=
  isClosedSet_sInter (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Indexed unions of closed sets are closed. -/
theorem isClosedSet_iUnion {ι : Sort*} {f : ι → Set M} (hf : ∀ i, IsClosedSet (f i)) :
    IsClosedSet (⋃ i, f i) :=
  isClosedSet_sUnion (by rintro _ ⟨i, rfl⟩; exact hf i)

variable (M) in
/-- The set of indecomposable elements of any magma is vacuously a closed set. -/
theorem isClosedSet_indecSet : IsClosedSet (indecSet M) :=
  fun x y h ↦ (not_isIndecomposable_add x y h).elim

/-- The complement `Xᶜ` of a closed set `X ⊆ M` forms an additive submagma of `M`. -/
def IsClosedSet.complSubsemigroup {X : Set M} (hX : IsClosedSet X) : AddSubsemigroup M where
  carrier := Xᶜ
  add_mem' ha _ hxy := ha (hX.left hxy)

@[simp, norm_cast]
theorem IsClosedSet.coe_complSubsemigroup {X : Set M} (hX : IsClosedSet X) :
    (hX.complSubsemigroup : Set M) = Xᶜ := rfl

@[simp, grind =]
theorem IsClosedSet.mem_complSubsemigroup {X : Set M} (hX : IsClosedSet X) {x : M} :
    x ∈ hX.complSubsemigroup ↔ x ∉ X := Iff.rfl

end ClosedSet

/-- Bundled closed subsets of an additive magma `M`, forming a complete lattice under inclusion
with bottom `∅` and top `Set.univ`. -/
@[ext]
structure ClosedSet (M : Type*) [Add M] where
  /-- Underlying carrier set. -/
  carrier : Set M
  /-- Proof that `carrier` is closed downwards under `+`. -/
  isClosedSet' : IsClosedSet carrier

namespace ClosedSet

variable {M : Type*} [Add M]

/-- Coercion from `ClosedSet M` to `Set M`. -/
instance instSetLike : SetLike (ClosedSet M) M where
  coe := ClosedSet.carrier
  coe_injective C₁ C₂ h := by cases C₁; cases C₂; congr

/-- Every bundled `ClosedSet` satisfies `AddMagma.IsClosedSet`. -/
theorem isClosedSet (C : ClosedSet M) : IsClosedSet (C : Set M) := C.isClosedSet'

@[simp]
theorem mem_mk {X : Set M} {hX : IsClosedSet X} {x : M} :
    x ∈ (⟨X, hX⟩ : ClosedSet M) ↔ x ∈ X := Iff.rfl

/-- Top closed set `Set.univ`. -/
instance instTop : Top (ClosedSet M) := ⟨⟨Set.univ, isClosedSet_univ M⟩⟩

/-- Bottom closed set `∅`. -/
instance instBot : Bot (ClosedSet M) := ⟨⟨∅, isClosedSet_empty M⟩⟩

/-- Binary join of closed sets via set union. -/
instance instMax : Max (ClosedSet M) :=
  ⟨fun C₁ C₂ ↦ ⟨(C₁ : Set M) ∪ C₂, C₁.isClosedSet.union C₂.isClosedSet⟩⟩

/-- Binary meet of closed sets via set intersection. -/
instance instMin : Min (ClosedSet M) :=
  ⟨fun C₁ C₂ ↦ ⟨(C₁ : Set M) ∩ C₂, C₁.isClosedSet.inter C₂.isClosedSet⟩⟩

/-- Supremum of a family of closed sets via set union. -/
instance instSupSet : SupSet (ClosedSet M) :=
  ⟨fun S ↦ ⟨⋃ C ∈ S, (C : Set M),
    isClosedSet_iUnion fun C ↦ isClosedSet_iUnion fun _ ↦ C.isClosedSet⟩⟩

/-- Infimum of a family of closed sets via set intersection. -/
instance instInfSet : InfSet (ClosedSet M) :=
  ⟨fun S ↦ ⟨⋂ C ∈ S, (C : Set M),
    isClosedSet_iInter fun C ↦ isClosedSet_iInter fun _ ↦ C.isClosedSet⟩⟩

@[simp, norm_cast] theorem coe_top : ((⊤ : ClosedSet M) : Set M) = Set.univ := rfl
@[simp, norm_cast] theorem coe_bot : ((⊥ : ClosedSet M) : Set M) = ∅ := rfl
@[simp, norm_cast] theorem coe_sup (C₁ C₂ : ClosedSet M) :
    ((C₁ ⊔ C₂ : ClosedSet M) : Set M) = (C₁ : Set M) ∪ (C₂ : Set M) := rfl
@[simp, norm_cast] theorem coe_inf (C₁ C₂ : ClosedSet M) :
    ((C₁ ⊓ C₂ : ClosedSet M) : Set M) = (C₁ : Set M) ∩ (C₂ : Set M) := rfl
@[simp, norm_cast] theorem coe_sSup (S : Set (ClosedSet M)) :
    ((sSup S : ClosedSet M) : Set M) = ⋃ C ∈ S, (C : Set M) := rfl
@[simp, norm_cast] theorem coe_sInf (S : Set (ClosedSet M)) :
    ((sInf S : ClosedSet M) : Set M) = ⋂ C ∈ S, (C : Set M) := rfl

/-- Closed subsets of an additive magma `M` form a complete lattice with `⊥ = ∅` and `⊤ = univ`. -/
instance instCompleteLattice : CompleteLattice (ClosedSet M) where
  __ := PartialOrder.lift (SetLike.coe : ClosedSet M → Set M) SetLike.coe_injective
  sup := (· ⊔ ·)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf := (· ⊓ ·)
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup := SupSet.sSup
  isLUB_sSup _ :=
    ⟨fun _ hC ↦ Set.subset_biUnion_of_mem (u := SetLike.coe) hC,
      fun _ hB ↦ Set.iUnion₂_subset fun _ hC ↦ hB hC⟩
  sInf := InfSet.sInf
  isGLB_sInf _ :=
    ⟨fun _ hC ↦ Set.biInter_subset_of_mem (t := SetLike.coe) hC,
      fun _ hB ↦ Set.subset_iInter₂ fun _ hC ↦ hB hC⟩
  top := ⊤
  le_top _ := Set.subset_univ _
  bot := ⊥
  bot_le _ := Set.empty_subset _

@[simp] theorem mem_top (x : M) : x ∈ (⊤ : ClosedSet M) := trivial
@[simp] theorem notMem_bot (x : M) : x ∉ (⊥ : ClosedSet M) := id
@[simp] theorem mem_sup {C₁ C₂ : ClosedSet M} {x : M} : x ∈ C₁ ⊔ C₂ ↔ x ∈ C₁ ∨ x ∈ C₂ := Iff.rfl
@[simp] theorem mem_inf {C₁ C₂ : ClosedSet M} {x : M} : x ∈ C₁ ⊓ C₂ ↔ x ∈ C₁ ∧ x ∈ C₂ := Iff.rfl
@[simp] theorem mem_sSup {S : Set (ClosedSet M)} {x : M} :
    x ∈ sSup S ↔ ∃ C ∈ S, x ∈ C := by simp [← SetLike.mem_coe]
@[simp] theorem mem_sInf {S : Set (ClosedSet M)} {x : M} :
    x ∈ sInf S ↔ ∀ C ∈ S, x ∈ C := by simp [← SetLike.mem_coe]
@[simp, norm_cast] theorem coe_iSup {ι : Sort*} (f : ι → ClosedSet M) :
    ((⨆ i, f i : ClosedSet M) : Set M) = ⋃ i, (f i : Set M) := by simp [iSup]
@[simp, norm_cast] theorem coe_iInf {ι : Sort*} (f : ι → ClosedSet M) :
    ((⨅ i, f i : ClosedSet M) : Set M) = ⋂ i, (f i : Set M) := by simp [iInf]
@[simp] theorem mem_iSup {ι : Sort*} {f : ι → ClosedSet M} {x : M} :
    x ∈ ⨆ i, f i ↔ ∃ i, x ∈ f i := by simp [← SetLike.mem_coe]
@[simp] theorem mem_iInf {ι : Sort*} {f : ι → ClosedSet M} {x : M} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by simp [← SetLike.mem_coe]

/-- The complement of a bundled closed set as a submagma of `M`. -/
def complSubsemigroup (C : ClosedSet M) : AddSubsemigroup M :=
  C.isClosedSet.complSubsemigroup

@[simp, norm_cast] theorem coe_complSubsemigroup (C : ClosedSet M) :
    (C.complSubsemigroup : Set M) = (C : Set M)ᶜ := rfl

@[simp, grind =] theorem mem_complSubsemigroup (C : ClosedSet M) {x : M} :
    x ∈ C.complSubsemigroup ↔ x ∉ C := Iff.rfl

end ClosedSet

end AddMagma

namespace AddSubsemigroup

open _root_.AddSubsemigroup

section ClosedSubmagma

variable {M : Type*} [Add M]

/-- The Galois insertion between `AddSubsemigroup.closure : Set M → AddSubsemigroup M` and
coercion to `Set M`. -/
def giClosure : GaloisInsertion (closure : Set M → AddSubsemigroup M) SetLike.coe :=
  _root_.AddSubsemigroup.gi M

/-- An additive submagma `N ≤ M` is closed if its underlying carrier set is a closed set in `M`. -/
def IsClosed (N : AddSubsemigroup M) : Prop := AddMagma.IsClosedSet (N : Set M)

lemma isClosed_def (N : AddSubsemigroup M) : IsClosed N ↔ AddMagma.IsClosedSet (N : Set M) :=
  Iff.rfl

/-- A submagma `N` is closed iff `x + y ∈ N` is equivalent to `x ∈ N ∧ y ∈ N` for all `x, y`. -/
theorem isClosed_iff (N : AddSubsemigroup M) :
    IsClosed N ↔ ∀ x y : M, x + y ∈ N ↔ x ∈ N ∧ y ∈ N :=
  ⟨fun hN _ _ ↦ ⟨fun h ↦ hN h, fun ⟨hx, hy⟩ ↦ N.add_mem hx hy⟩,
    fun h a b hxy ↦ (h a b).mp hxy⟩

/-- Left summand membership in a closed submagma. -/
theorem IsClosed.left {N : AddSubsemigroup M} (hN : IsClosed N) {x y : M} (h : x + y ∈ N) :
    x ∈ N := AddMagma.IsClosedSet.left hN h

/-- Right summand membership in a closed submagma. -/
theorem IsClosed.right {N : AddSubsemigroup M} (hN : IsClosed N) {x y : M} (h : x + y ∈ N) :
    y ∈ N := AddMagma.IsClosedSet.right hN h

variable (M) in
@[simp]
theorem isClosed_bot : IsClosed (⊥ : AddSubsemigroup M) :=
  AddMagma.isClosedSet_empty M

variable (M) in
@[simp]
theorem isClosed_top : IsClosed (⊤ : AddSubsemigroup M) :=
  AddMagma.isClosedSet_univ M

/-- The intersection of two closed submagmas is closed. -/
theorem IsClosed.inf {N₁ N₂ : AddSubsemigroup M} (h₁ : IsClosed N₁) (h₂ : IsClosed N₂) :
    IsClosed (N₁ ⊓ N₂) := h₁.inter h₂

/-- Arbitrary infima of closed submagmas are closed. -/
theorem isClosed_sInf {S : Set (AddSubsemigroup M)} (hS : ∀ N ∈ S, IsClosed N) :
    IsClosed (sInf S) := by
  rw [isClosed_def, coe_sInf]
  exact AddMagma.isClosedSet_iInter fun N ↦ AddMagma.isClosedSet_iInter fun hN ↦ hS N hN

/-- Indexed infima of closed submagmas are closed. -/
theorem isClosed_iInf {ι : Sort*} {f : ι → AddSubsemigroup M} (hf : ∀ i, IsClosed (f i)) :
    IsClosed (⨅ i, f i) :=
  isClosed_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

end ClosedSubmagma

end AddSubsemigroup

/-! ### 2. Minimal Generating Sets $\mathcal{G}(N)$ in Free Magmas -/

namespace FreeAddMagma

open _root_.FreeAddMagma

section MinGenSet

variable {α : Type*}

/-- Recursive support map $g_N : \mathbb{M}_A \to 2^{\mathbb{M}_A}$ decomposing an element along
summands that belong to `N`, stopping at elements not decomposable inside `N`. -/
def submagmaSupport (N : AddSubsemigroup (FreeAddMagma α)) :
    FreeAddMagma α → Set (FreeAddMagma α)
  | of a => {of a}
  | x + y =>
    {w | (x ∈ N ∧ y ∈ N ∧ w ∈ submagmaSupport N x ∪ submagmaSupport N y) ∨
      (¬(x ∈ N ∧ y ∈ N) ∧ w = x + y)}

@[simp, grind =]
theorem submagmaSupport_of (N : AddSubsemigroup (FreeAddMagma α)) (a : α) :
    submagmaSupport N (of a) = {of a} := rfl

/-- When `x ∈ N` and `y ∈ N`, `submagmaSupport N (x + y)` splits as the union of the supports of
`x` and `y`. -/
theorem submagmaSupport_add_of_mem {N : AddSubsemigroup (FreeAddMagma α)}
    {x y : FreeAddMagma α} (hx : x ∈ N) (hy : y ∈ N) :
    submagmaSupport N (x + y) = submagmaSupport N x ∪ submagmaSupport N y := by
  ext w
  simp [submagmaSupport, hx, hy]

/-- When `¬(x ∈ N ∧ y ∈ N)`, `submagmaSupport N (x + y)` is the singleton `{x + y}`. -/
theorem submagmaSupport_add_of_not_mem {N : AddSubsemigroup (FreeAddMagma α)}
    {x y : FreeAddMagma α} (h : ¬(x ∈ N ∧ y ∈ N)) :
    submagmaSupport N (x + y) = {x + y} := by
  ext w
  simp only [submagmaSupport, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun hw ↦ hw.elim (fun ⟨hx, hy, _⟩ ↦ (h ⟨hx, hy⟩).elim) And.right,
    fun hw ↦ Or.inr ⟨h, hw⟩⟩

/-- Recursive `if-then-else` formula for `submagmaSupport N (x + y)`. -/
theorem submagmaSupport_add (N : AddSubsemigroup (FreeAddMagma α)) (x y : FreeAddMagma α)
    [Decidable (x ∈ N ∧ y ∈ N)] :
    submagmaSupport N (x + y) =
      if x ∈ N ∧ y ∈ N then submagmaSupport N x ∪ submagmaSupport N y else {x + y} := by
  split_ifs with h
  · exact submagmaSupport_add_of_mem h.1 h.2
  · exact submagmaSupport_add_of_not_mem h

/-- For every `z ∈ N`, `submagmaSupport N z` is contained in `N`. -/
theorem submagmaSupport_subset {N : AddSubsemigroup (FreeAddMagma α)} {z : FreeAddMagma α}
    (hz : z ∈ N) : submagmaSupport N z ⊆ N := by
  induction z with
  | ih1 _ => simpa using hz
  | ih2 x y ihx ihy =>
    by_cases h : x ∈ N ∧ y ∈ N
    · rw [submagmaSupport_add_of_mem h.1 h.2]
      exact Set.union_subset (ihx h.1) (ihy h.2)
    · rw [submagmaSupport_add_of_not_mem h]
      simpa using hz

/-- Every `z : FreeAddMagma α` belongs to the submagma generated by `submagmaSupport N z`. -/
theorem mem_closure_submagmaSupport (N : AddSubsemigroup (FreeAddMagma α)) (z : FreeAddMagma α) :
    z ∈ _root_.AddSubsemigroup.closure (submagmaSupport N z) := by
  induction z with
  | ih1 _ => exact _root_.AddSubsemigroup.subset_closure (by simp)
  | ih2 x y ihx ihy =>
    by_cases h : x ∈ N ∧ y ∈ N
    · rw [submagmaSupport_add_of_mem h.1 h.2]
      exact add_mem
        (_root_.AddSubsemigroup.closure_mono Set.subset_union_left ihx)
        (_root_.AddSubsemigroup.closure_mono Set.subset_union_right ihy)
    · rw [submagmaSupport_add_of_not_mem h]
      exact _root_.AddSubsemigroup.subset_closure (Set.mem_singleton _)

private lemma not_and_mem_of_mem_submagmaSupport {N : AddSubsemigroup (FreeAddMagma α)}
    {z w : FreeAddMagma α} (hw : w ∈ submagmaSupport N z) {x y : FreeAddMagma α}
    (hxy : w = x + y) : ¬(x ∈ N ∧ y ∈ N) := by
  induction z with
  | ih1 a =>
    simp only [submagmaSupport_of, Set.mem_singleton_iff] at hw
    exact (of_ne_add a x y (hw.symm.trans hxy)).elim
  | ih2 u v ihu ihv =>
    by_cases h : u ∈ N ∧ v ∈ N
    · rw [submagmaSupport_add_of_mem h.1 h.2] at hw
      exact hw.elim ihu ihv
    · rw [submagmaSupport_add_of_not_mem h, Set.mem_singleton_iff] at hw
      obtain ⟨rfl, rfl⟩ := add_eq_add_iff.mp (hw.symm.trans hxy)
      exact h

private lemma self_mem_submagmaSupport_of_indec {N : AddSubsemigroup (FreeAddMagma α)}
    {z : FreeAddMagma α} (h : ∀ x y : FreeAddMagma α, z = x + y → ¬(x ∈ N ∧ y ∈ N)) :
    z ∈ submagmaSupport N z := by
  induction z with
  | ih1 _ => simp
  | ih2 x y _ _ =>
    rw [submagmaSupport_add_of_not_mem (h x y rfl)]
    exact Set.mem_singleton _

/-- The minimal generating set $\mathcal{G}(N) = \bigcup_{z \in N} g_N(z)$ of a submagma
`N ≤ FreeAddMagma α` (with $\mathcal{G}(\bot) = \emptyset$). -/
def minGenSet (N : AddSubsemigroup (FreeAddMagma α)) : Set (FreeAddMagma α) :=
  ⋃ z ∈ (N : Set (FreeAddMagma α)), submagmaSupport N z

lemma minGenSet_def (N : AddSubsemigroup (FreeAddMagma α)) :
    minGenSet N = ⋃ z ∈ (N : Set (FreeAddMagma α)), submagmaSupport N z := rfl

@[simp, grind =]
theorem minGenSet_bot : minGenSet (⊥ : AddSubsemigroup (FreeAddMagma α)) = ∅ := by
  simp [minGenSet_def]

/-- `minGenSet N` is contained in `N`. -/
theorem minGenSet_subset (N : AddSubsemigroup (FreeAddMagma α)) : minGenSet N ⊆ N :=
  Set.iUnion₂_subset fun _ hz ↦ submagmaSupport_subset hz

/-- An element `z` belongs to `minGenSet N` iff `z ∈ N` and `z` cannot be written as `x + y` with
both `x ∈ N` and `y ∈ N`. -/
@[grind =]
theorem mem_minGenSet_iff {N : AddSubsemigroup (FreeAddMagma α)} {z : FreeAddMagma α} :
    z ∈ minGenSet N ↔ z ∈ N ∧ ∀ x y : FreeAddMagma α, z = x + y → ¬(x ∈ N ∧ y ∈ N) := by
  constructor
  · intro hz
    refine ⟨minGenSet_subset N hz, fun x y hxy ↦ ?_⟩
    rw [minGenSet_def, Set.mem_iUnion₂] at hz
    obtain ⟨_, -, hw⟩ := hz
    exact not_and_mem_of_mem_submagmaSupport hw hxy
  · rintro ⟨hz, hind⟩
    rw [minGenSet_def, Set.mem_iUnion₂]
    exact ⟨z, hz, self_mem_submagmaSupport_of_indec hind⟩

@[simp, grind =]
theorem minGenSet_top :
    minGenSet (⊤ : AddSubsemigroup (FreeAddMagma α)) = Set.range (@of α) := by
  ext z
  rw [mem_minGenSet_iff]
  induction z with
  | ih1 _ => simp
  | ih2 _ _ _ _ => simp

/-- `minGenSet N` coincides with the image in `FreeAddMagma α` of the indecomposable elements of
`N` viewed as an additive magma in its own right. -/
theorem minGenSet_eq_image_indecSet (N : AddSubsemigroup (FreeAddMagma α)) :
    minGenSet N = Subtype.val '' AddMagma.indecSet N := by
  ext z
  rw [mem_minGenSet_iff]
  constructor
  · rintro ⟨hz, hind⟩
    refine ⟨⟨z, hz⟩, AddMagma.isIndecomposable_iff.mpr fun x y hxy ↦ ?_, rfl⟩
    exact hind x.1 y.1 (congrArg Subtype.val hxy) ⟨x.2, y.2⟩
  · rintro ⟨⟨w, hw⟩, hwind, rfl⟩
    refine ⟨hw, fun x y hxy ⟨hx, hy⟩ ↦ ?_⟩
    exact AddMagma.isIndecomposable_iff.mp hwind ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext hxy)

/-- The submagma generated by `minGenSet N` equals `N`. -/
@[simp, grind =]
theorem closure_minGenSet (N : AddSubsemigroup (FreeAddMagma α)) :
    _root_.AddSubsemigroup.closure (minGenSet N) = N := by
  apply le_antisymm (_root_.AddSubsemigroup.closure_le.mpr (minGenSet_subset N))
  intro z hz
  exact _root_.AddSubsemigroup.closure_mono
    (Set.subset_biUnion_of_mem (u := submagmaSupport N) hz)
    (mem_closure_submagmaSupport N z)

/-- For every subset `X ⊆ FreeAddMagma α`, the minimal generating set of `closure X` is contained
in `X`. -/
theorem minGenSet_closure_subset (X : Set (FreeAddMagma α)) :
    minGenSet (_root_.AddSubsemigroup.closure X) ⊆ X := by
  intro z hz
  obtain ⟨hz_mem, hz_indec⟩ := mem_minGenSet_iff.mp hz
  induction hz_mem using _root_.AddSubsemigroup.closure_induction with
  | mem _ hw => exact hw
  | add x y hx hy _ _ => exact (hz_indec x y rfl ⟨hx, hy⟩).elim

/-- Every generating set `X` of a submagma `N ≤ FreeAddMagma α` contains `minGenSet N`. -/
theorem minGenSet_subset_of_closure_eq {N : AddSubsemigroup (FreeAddMagma α)}
    {X : Set (FreeAddMagma α)} (h : _root_.AddSubsemigroup.closure X = N) :
    minGenSet N ⊆ X :=
  h ▸ minGenSet_closure_subset X

/-- `minGenSet N` is the unique least (inclusion-minimal) generating set of `N`. -/
theorem isLeast_minGenSet (N : AddSubsemigroup (FreeAddMagma α)) :
    IsLeast {X : Set (FreeAddMagma α) | _root_.AddSubsemigroup.closure X = N} (minGenSet N) :=
  ⟨closure_minGenSet N, fun _ hX ↦ minGenSet_subset_of_closure_eq hX⟩

/-- In a free additive magma, a sum `x + y` belongs to a submagma `N` iff either both `x ∈ N` and
`y ∈ N`, or `x + y` belongs to the minimal generating set `minGenSet N`. -/
theorem add_mem_iff_or_mem_minGenSet (N : AddSubsemigroup (FreeAddMagma α))
    (x y : FreeAddMagma α) :
    x + y ∈ N ↔ (x ∈ N ∧ y ∈ N) ∨ x + y ∈ minGenSet N := by
  constructor
  · intro hxy
    by_cases h : x ∈ N ∧ y ∈ N
    · exact Or.inl h
    · refine Or.inr (mem_minGenSet_iff.mpr ⟨hxy, fun _ _ h_eq ↦ ?_⟩)
      obtain ⟨rfl, rfl⟩ := add_eq_add_iff.mp h_eq
      exact h
  · rintro (⟨hx, hy⟩ | hgen)
    · exact N.add_mem hx hy
    · exact minGenSet_subset N hgen

end MinGenSet

/-! ### 3. Galois-Connection Counterexamples and Closed-Submagma Order Isomorphism -/

section GaloisCounterexamples

private lemma two_le_pnatLength_of_mem_closure_two {z : CyclicFreeAddMagma}
    (hz : z ∈ _root_.AddSubsemigroup.closure
      ({CyclicFreeAddMagma.two} : Set CyclicFreeAddMagma)) :
    2 ≤ pnatLength z := by
  induction hz using _root_.AddSubsemigroup.closure_induction with
  | mem w hw => rw [Set.mem_singleton_iff] at hw; subst hw; exact le_rfl
  | add _ _ _ _ ihx _ => exact ihx.trans (PNat.lt_add_right _ _).le

private lemma four_le_pnatLength_of_mem_closure_four {z : CyclicFreeAddMagma}
    (hz : z ∈ _root_.AddSubsemigroup.closure
      ({CyclicFreeAddMagma.two + CyclicFreeAddMagma.two} : Set CyclicFreeAddMagma)) :
    4 ≤ pnatLength z := by
  induction hz using _root_.AddSubsemigroup.closure_induction with
  | mem w hw => rw [Set.mem_singleton_iff] at hw; subst hw; decide
  | add _ _ _ _ ihx _ => exact ihx.trans (PNat.lt_add_right _ _).le

private def closureFour : AddSubsemigroup CyclicFreeAddMagma :=
  _root_.AddSubsemigroup.closure ({CyclicFreeAddMagma.two + CyclicFreeAddMagma.two})

private def closureTwo : AddSubsemigroup CyclicFreeAddMagma :=
  _root_.AddSubsemigroup.closure ({CyclicFreeAddMagma.two})

private lemma closureFour_le_closureTwo : closureFour ≤ closureTwo := by
  have htwo : CyclicFreeAddMagma.two ∈ closureTwo :=
    _root_.AddSubsemigroup.subset_closure (Set.mem_singleton _)
  exact _root_.AddSubsemigroup.closure_le.mpr
    (Set.singleton_subset_iff.mpr (closureTwo.add_mem htwo htwo))

/-- `minGenSet` is not monotone with respect to submagma inclusion on `CyclicFreeAddMagma`:
for $N_1 = \langle \{2 + 2\} \rangle \le N_2 = \langle \{2\} \rangle$, the element $2 + 2$ belongs
to $\mathcal{G}(N_1)$ but not to $\mathcal{G}(N_2)$. -/
theorem not_monotone_minGenSet :
    ¬ Monotone (minGenSet : AddSubsemigroup CyclicFreeAddMagma → Set CyclicFreeAddMagma) := by
  intro hmono
  have htwo_N₂ : CyclicFreeAddMagma.two ∈ closureTwo :=
    _root_.AddSubsemigroup.subset_closure (Set.mem_singleton _)
  have htwo_not_N₁ : CyclicFreeAddMagma.two ∉ closureFour := fun hmem ↦ by
    have hlen := four_le_pnatLength_of_mem_closure_four hmem; revert hlen; decide
  have hfour_min₁ : CyclicFreeAddMagma.two + CyclicFreeAddMagma.two ∈ minGenSet closureFour := by
    rw [mem_minGenSet_iff]
    refine ⟨_root_.AddSubsemigroup.subset_closure (Set.mem_singleton _), fun _ _ hxy ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := add_eq_add_iff.mp hxy
    exact fun ⟨hx, _⟩ ↦ htwo_not_N₁ hx
  exact (mem_minGenSet_iff.mp (hmono closureFour_le_closureTwo hfour_min₁)).2 _ _ rfl
    ⟨htwo_N₂, htwo_N₂⟩

/-- `minGenSet` is not antitone with respect to submagma inclusion on `CyclicFreeAddMagma`:
for $N_1 = \langle \{2 + 2\} \rangle \le N_2 = \langle \{2\} \rangle$, the element $2$ belongs to
$\mathcal{G}(N_2)$ but not to $\mathcal{G}(N_1)$. -/
theorem not_antitone_minGenSet :
    ¬ Antitone (minGenSet : AddSubsemigroup CyclicFreeAddMagma → Set CyclicFreeAddMagma) := by
  intro hanti
  have htwo_N₂ : CyclicFreeAddMagma.two ∈ closureTwo :=
    _root_.AddSubsemigroup.subset_closure (Set.mem_singleton _)
  have hgen_not_N₂ : CyclicFreeAddMagma.gen ∉ closureTwo := fun hmem ↦ by
    have hlen := two_le_pnatLength_of_mem_closure_two hmem; revert hlen; decide
  have htwo_min₂ : CyclicFreeAddMagma.two ∈ minGenSet closureTwo := by
    rw [mem_minGenSet_iff]
    refine ⟨htwo_N₂, fun _ _ hxy ↦ ?_⟩
    rw [CyclicFreeAddMagma.two_def] at hxy
    obtain ⟨rfl, rfl⟩ := add_eq_add_iff.mp hxy
    exact fun ⟨hx, _⟩ ↦ hgen_not_N₂ hx
  have hlen := four_le_pnatLength_of_mem_closure_four
    (minGenSet_subset closureFour (hanti closureFour_le_closureTwo htwo_min₂))
  revert hlen; decide

/-- `AddSubsemigroup.closure` and `minGenSet` do not form a Galois connection on
`CyclicFreeAddMagma`: for $X = \{1 + 1\}$ and $N = \top = \mathbb{M}$, $\langle X \rangle \le N$
holds whereas $X \subseteq \mathcal{G}(N) = \{1\}$ fails. -/
theorem not_galoisConnection_closure_minGenSet :
    ¬ GaloisConnection
      (_root_.AddSubsemigroup.closure :
        Set CyclicFreeAddMagma → AddSubsemigroup CyclicFreeAddMagma)
      minGenSet :=
  fun hgc ↦ not_monotone_minGenSet hgc.monotone_u

/-- Even when restricted strictly to non-empty subsets and non-empty submagmas of the non-empty
cyclic free magma $\mathbb{M}$, `AddSubsemigroup.closure` and `minGenSet` do not form a Galois
connection. -/
theorem not_galoisConnection_nonempty_closure_minGenSet :
    ¬ GaloisConnection
      (fun X : {S : Set CyclicFreeAddMagma // S.Nonempty} ↦
        (⟨_root_.AddSubsemigroup.closure X.1, X.2.mono _root_.AddSubsemigroup.subset_closure⟩ :
          {N : AddSubsemigroup CyclicFreeAddMagma // (N : Set CyclicFreeAddMagma).Nonempty}))
      (fun N ↦ ⟨minGenSet N.1, by
        obtain ⟨x, hx⟩ := N.2
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        have hN_bot : N.1 = ⊥ := by
          rw [← closure_minGenSet N.1, h_empty, _root_.AddSubsemigroup.closure_empty]
        rw [hN_bot] at hx
        exact hx⟩) := by
  intro hgc
  let X : {S : Set CyclicFreeAddMagma // S.Nonempty} :=
    ⟨{CyclicFreeAddMagma.two}, Set.singleton_nonempty _⟩
  let N : {N : AddSubsemigroup CyclicFreeAddMagma // (N : Set CyclicFreeAddMagma).Nonempty} :=
    ⟨⊤, ⟨CyclicFreeAddMagma.gen, trivial⟩⟩
  have hle : _root_.AddSubsemigroup.closure X.1 ≤ N.1 := le_top
  have hmem : CyclicFreeAddMagma.two ∈ minGenSet (⊤ : AddSubsemigroup CyclicFreeAddMagma) :=
    (hgc X N).mp hle (Set.mem_singleton _)
  rw [minGenSet_top, Set.mem_range] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact of_ne_add u _ _ hu

end GaloisCounterexamples

/-- A submagma `N` of `FreeAddMagma α` is closed iff its minimal generating set consists solely of
generators in `Set.range of`. -/
theorem isClosed_iff_minGenSet_subset_range_of {α : Type*}
    (N : AddSubsemigroup (FreeAddMagma α)) :
    AddSubsemigroup.IsClosed N ↔ minGenSet N ⊆ Set.range (@of α) := by
  constructor
  · intro hN z hz
    obtain ⟨hzN, hind⟩ := mem_minGenSet_iff.mp hz
    induction z with
    | ih1 a => exact ⟨a, rfl⟩
    | ih2 x y _ _ => exact (hind x y rfl (hN hzN)).elim
  · intro hsub x y hxy
    rcases (add_mem_iff_or_mem_minGenSet N x y).mp hxy with h | hgen
    · exact h
    · obtain ⟨a, ha⟩ := hsub hgen
      exact (of_ne_add a x y ha).elim

end FreeAddMagma

/-- For a closed submagma `N` of `FreeAddMagma α`, `minGenSet N` equals `of '' {a | of a ∈ N}`. -/
theorem AddSubsemigroup.IsClosed.minGenSet_eq_image_of {α : Type*}
    {N : AddSubsemigroup (FreeAddMagma α)} (hN : AddSubsemigroup.IsClosed N) :
    FreeAddMagma.minGenSet N =
      _root_.FreeAddMagma.of '' {a : α | _root_.FreeAddMagma.of a ∈ N} := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := (FreeAddMagma.isClosed_iff_minGenSet_subset_range_of N).mp hN hz
    exact ⟨a, FreeAddMagma.minGenSet_subset N hz, rfl⟩
  · rintro ⟨a, haN, rfl⟩
    exact FreeAddMagma.mem_minGenSet_iff.mpr
      ⟨haN, fun x y hxy ↦ (FreeAddMagma.of_ne_add a x y hxy).elim⟩

namespace FreeAddMagma

open _root_.FreeAddMagma

section ClosedSubmagmas

variable {α : Type*}

private def varSubsetSubsemigroup (S : Set α) : AddSubsemigroup (FreeAddMagma α) where
  carrier := {z : FreeAddMagma α | varSet z ⊆ S}
  add_mem' hx hy := Set.union_subset hx hy

private lemma closure_image_of_eq_varSubsetSubsemigroup (S : Set α) :
    _root_.AddSubsemigroup.closure (of '' S) = varSubsetSubsemigroup S := by
  apply le_antisymm
  · rw [_root_.AddSubsemigroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    exact Set.singleton_subset_iff.mpr ha
  · intro z hz
    change varSet z ⊆ S at hz
    induction z with
    | ih1 a => exact _root_.AddSubsemigroup.subset_closure ⟨a, hz (Set.mem_singleton a), rfl⟩
    | ih2 _ _ ihx ihy =>
      exact add_mem
        (ihx (Set.Subset.trans Set.subset_union_left hz))
        (ihy (Set.Subset.trans Set.subset_union_right hz))

/-- Membership in the submagma generated by `of '' S` is equivalent to `varSet z ⊆ S`. -/
theorem mem_closure_image_of_iff {S : Set α} {z : FreeAddMagma α} :
    z ∈ _root_.AddSubsemigroup.closure (of '' S) ↔ varSet z ⊆ S := by
  rw [closure_image_of_eq_varSubsetSubsemigroup]
  rfl

/-- For any subset `S ⊆ α`, the submagma generated by `of '' S` is closed. -/
theorem isClosed_closure_image_of (S : Set α) :
    AddSubsemigroup.IsClosed (_root_.AddSubsemigroup.closure (of '' S)) := by
  intro x y hxy
  change x + y ∈ _root_.AddSubsemigroup.closure (of '' S) at hxy
  rw [mem_closure_image_of_iff, varSet_add] at hxy
  exact ⟨mem_closure_image_of_iff.mpr (Set.Subset.trans Set.subset_union_left hxy),
    mem_closure_image_of_iff.mpr (Set.Subset.trans Set.subset_union_right hxy)⟩

variable (α) in
/-- Order isomorphism between closed submagmas of `FreeAddMagma α` and subsets of `α`, sending
`N` to `{a : α | of a ∈ N}` and `S` to `AddSubsemigroup.closure (of '' S)`. -/
def closedSubmagmaOrderIso :
    {N : AddSubsemigroup (FreeAddMagma α) // AddSubsemigroup.IsClosed N} ≃o Set α where
  toFun N := {a : α | of a ∈ N.1}
  invFun S := ⟨_root_.AddSubsemigroup.closure (of '' S), isClosed_closure_image_of S⟩
  left_inv := by
    rintro ⟨N, hN⟩
    ext z
    have hEq : _root_.AddSubsemigroup.closure (of '' {a : α | of a ∈ N}) = N := by
      rw [← hN.minGenSet_eq_image_of, closure_minGenSet]
    exact SetLike.ext_iff.mp hEq z
  right_inv S := by ext a; simp [mem_closure_image_of_iff]
  map_rel_iff' := by
    rintro ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    refine ⟨fun hsub ↦ ?_, fun h a ha ↦ h ha⟩
    change N₁ ≤ N₂
    have hgen : minGenSet N₁ ⊆ minGenSet N₂ := by
      rw [hN₁.minGenSet_eq_image_of, hN₂.minGenSet_eq_image_of]
      exact Set.image_mono hsub
    rw [← closure_minGenSet N₁, ← closure_minGenSet N₂]
    exact _root_.AddSubsemigroup.closure_mono hgen

@[simp, grind =]
theorem closedSubmagmaOrderIso_apply
    (N : {N : AddSubsemigroup (FreeAddMagma α) // AddSubsemigroup.IsClosed N}) :
    closedSubmagmaOrderIso α N = {a : α | of a ∈ N.1} := rfl

@[simp, grind =]
theorem closedSubmagmaOrderIso_symm_apply (S : Set α) :
    ((closedSubmagmaOrderIso α).symm S).1 = _root_.AddSubsemigroup.closure (of '' S) := rfl

end ClosedSubmagmas

end FreeAddMagma

attribute [scoped simp, scoped grind =] FreeAddMagma.mem_closure_image_of_iff

end Papers.arxiv_2407_17698
