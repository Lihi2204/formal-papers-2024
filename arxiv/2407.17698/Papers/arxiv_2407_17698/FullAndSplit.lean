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

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Order.Lattice
public import Papers.arxiv_2407_17698.DiamondAndPresentationExamples
public import Papers.arxiv_2407_17698.NonEMagmaExamples
public import Papers.arxiv_2407_17698.EquidecExamples

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.FinCases

/-!
# Full Magmas, Sequence Shuffle Magmas, and the Initial-Full Split

Formalization under standard Lean axioms of Section 5 (Definition 5.1, Examples 5.2–5.3,
Example 5.6, Remark 5.7, Notation 5.8, Lemma 5.9, Theorem 5.10, and Example 5.11(1)–(4)) and the
Section 8, Example 8.4 fullness bridge (`equi.tex`, lines 501–656 and 1031–1036) of Carles Cardó,
*Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`
(`equi.tex`).

## Main declarations

- **Fullness & examples**: `AddMagma.IsFull`, `AddMagma.isFull_def`,
  `AddMagma.isFull_iff_surjective`, `AddMagma.isFull_iff_range_add_eq_univ`,
  `AddMagma.isFull_iff_indecSet_eq_empty`, `AddMagma.isFull_iff_initialSubmagma_eq_bot`,
  `AddMagma.isEquidec_and_isFull_iff_bijective`, `AddEquiv.isFull_iff`,
  `AddMagma.isFull_subsemigroup_iff`, `AddMagma.isFull_iff_forall_mem_isDecomposable`,
  `AddMagma.isFull_of_subsingleton`, `AddMagma.semilatticeInf_isFull`,
  `AddMagma.semilatticeSup_isFull`, `AddMagma.isFull_of_addMonoid`, `AddMagma.monoid_isFull`,
  `AddMagma.group_isFull`, `AddMagma.empty_isSemigraded_and_isFull`,
  `AddMagma.IsSemigraded.not_isFull`, `AddMagma.isFull_freeAddMagma_iff`, `Prod.isFull_iff`,
  `AddMagma.EquidecFreeProd.isFull`, `AddHom.isFull_srange`, `PNatDiamondMagma.isFull`,
  `NonEMagmaJT.isFull`, `AddMagma.EMagma.isFull_iff_fixedSet_eq_empty`,
  `AddMagma.CyclicEquidecMagma.isFull_iff_ne_gen`.
- **Sequence shuffle magma $\mathbf{Seq}(X)$**: `SeqMagma`, `SeqMagma.instIsEquidecAddMagma`,
  `SeqMagma.isFull`, `SeqMagma.equivPUnit`, `SeqMagma.mapHom`, `SeqMagma.ofSet`,
  `SeqMagma.equivOfSet`, `SeqMagma.singleSeqWith`, `SeqMagma.freeEquivClosureWith`,
  `SeqMagma.singleSeq`, `SeqMagma.freeEquivClosure`, `SeqMagma.finFreeEquivClosure`,
  `SeqMagma.IsPeriodicSeq`, `SeqMagma.leastPeriod`, `SeqMagma.leastPeriod_add_le`,
  `SeqMagma.periodicSubmagma`, `SeqMagma.periodicSubmagma_lt_top`.
- **Largest full submagma $\mathfrak{F}(M)$ & closedness**: `AddMagma.isFull_sSup`,
  `AddMagma.isFull_iSup`, `AddMagma.fullSubmagma`, `AddMagma.isFull_fullSubmagma`,
  `AddMagma.fullSubmagma_eq_top_iff`, `AddEquiv.map_fullSubmagma`,
  `AddMagma.isClosed_of_isFull_subsemigroup`, `AddMagma.isClosed_fullSubmagma`,
  `AddMagma.IsFull.inf_of_isEquidec`, `FullInterCounterexample`, `AddMagma.not_forall_isFull_inf`,
  `PNatDiamondMagma.not_isFull_geThreeSubmagma`.
- **Initial-full split, disproofs & non-vacuity**: `AddMagma.disjoint_initialSubmagma_fullSubmagma`,
  `AddMagma.complInitialSubmagma`, `AddMagma.initialSubmagma_union_fullSubmagma_eq_univ_iff`,
  `AddMagma.not_forall_initialSubmagma_union_fullSubmagma_eq_univ`,
  `FreeAddMagma.fullSubmagma_eq_bot`, `PlanarBinaryTree.initialSubmagma_eq_finiteSubmagma`,
  `PlanarBinaryTree.fullSubmagma_eq_singleton_fullInfiniteTree`,
  `PlanarBinaryTree.fullSubmagma_ne_infiniteSubmagma`,
  `BinaryLanguage.fullSubmagma_eq_singleton_empty`,
  `BinaryLanguage.range_add_ne_setOf_firstSet_eq_sigma`,
  `BinaryLanguage.initialSubmagma_ne_closure_one_union_range_add`,
  `BinaryLanguage.initialSubmagma_ne_closure_one_sup_prefixed`,
  `BinaryLanguage.isFree_nonemptyFiniteSubmagma`,
  `SeqMagma.exists_isFree_not_le_initialSubmagma`.

## Source correspondence

- `equi.tex` Section 4, Example 4.2 (line 398): `BinaryLanguage.isFree_nonemptyFiniteSubmagma`.
- `equi.tex` Section 5 (`\label{FullMagmas}`, lines 501–656): Definition 5.1 & Examples 5.2–5.3
  (lines 506–518), Example 5.6 (lines 560–589), Remark 5.7 & Notation 5.8 & Lemma 5.9
  (lines 593–607), Theorem 5.10 & Example 5.11(1)–(4) (lines 609–656).
- `equi.tex` Section 8, Example 8.4 (`\label{FreeFullEmagmas}`, line 1035):
  `AddMagma.EMagma.isFull_iff_fixedSet_eq_empty`.

## Formalization Notes

- **`arXiv:2407.17698v1`, Section 5, Theorem 5.10 (`\label{TheoSplit}`, lines 609–623)**:
  While $\mathfrak{I}(M)$ is free, $M \setminus \mathfrak{I}(M)$ is a submagma, $\mathfrak{F}(M)$
  is closed, and $\mathfrak{I}(M) \cap \mathfrak{F}(M) = \emptyset$, line 618 erroneously infers
  that $M \setminus \mathfrak{I}(M)$ is full because no element of it is indecomposable in $M$,
  missing mixed sums $x + y \notin \mathfrak{I}(M)$ with $x \in \mathfrak{I}(M)$ and
  $y \notin \mathfrak{I}(M)$. Thus $M = \mathfrak{I}(M) \sqcup \mathfrak{F}(M)$ fails in general
  (`AddMagma.not_forall_initialSubmagma_union_fullSubmagma_eq_univ`), witnessed by
  `fullInfiniteTree + oneVertex` in `PlanarBinaryTree` and `empty + 1` in `BinaryLanguage`.
- **`arXiv:2407.17698v1`, Section 5, Example 5.11(2) (lines 632–635)**:
  $\mathfrak{I}(\mathbf{Tree}) = \mathbf{Tree}_{<\infty}$ holds, whereas
  $\mathfrak{F}(\mathbf{Tree}) = \mathbf{Tree}_\infty$ fails:
  `PlanarBinaryTree.fullSubmagma_eq_singleton_fullInfiniteTree` shows
  $\mathfrak{F}(\mathbf{Tree}) = \{t\}$, while
  $t + \circ \in \mathbf{Tree}_\infty \setminus \mathfrak{F}(\mathbf{Tree})$
  (`PlanarBinaryTree.fullSubmagma_ne_infiniteSubmagma`).
- **`arXiv:2407.17698v1`, Section 5, Example 5.11(4) (lines 644–655)**:
  Line 649 falsely claims
  $\mathbf{Lan} \oplus \mathbf{Lan} = \{L \mid \mathrm{First}(L) = \Sigma\}$,
  failing at both $\emptyset = \emptyset \oplus \emptyset$ and $\{[\mathrm{false}]\} = \varepsilon
  \oplus \emptyset$ (`BinaryLanguage.range_add_ne_setOf_firstSet_eq_sigma`). Lines 645 and 652
  falsely equate $\mathfrak{I}(\mathbf{Lan})$ with
  $\langle \varepsilon \rangle \vee \langle \alpha \mathbf{Lan} \cup \beta \mathbf{Lan} \rangle =
  \langle \{\varepsilon\} \cup (\mathbf{Lan} \oplus \mathbf{Lan}) \rangle$, whereas every element
  of $\langle \{\varepsilon\} \cup (\mathbf{Lan} \oplus \mathbf{Lan}) \rangle$ is either
  $\varepsilon$ or decomposable; $L_0 = \{\varepsilon, [\mathrm{false}]\}$ lies in
  $\mathfrak{I}(\mathbf{Lan})$ yet outside both claimed submagmas.
-/

public section

namespace Papers.arxiv_2407_17698

universe u

/-! ### 1. Full Magmas, Characterizations, and Examples -/

namespace AddMagma

section IsFull

variable {M N : Type*} [Add M] [Add N]

variable (M) in
/-- An additive magma `M` is full if every element `z : M` is decomposable as `x + y`. -/
def IsFull : Prop := ∀ z : M, IsDecomposable z

variable (M) in
lemma isFull_def : IsFull M ↔ ∀ z : M, IsDecomposable z := by rfl

/-- Every element of a full additive magma is decomposable. -/
theorem IsFull.isDecomposable (h : IsFull M) (z : M) : IsDecomposable z := by exact h z

variable (M) in
/-- A magma is full iff binary addition `M × M → M` is surjective. -/
theorem isFull_iff_surjective :
    IsFull M ↔ Function.Surjective (fun p : M × M ↦ p.1 + p.2) := by
  rw [isFull_def]
  exact ⟨fun h z ↦ let ⟨x, y, hxy⟩ := h z; ⟨(x, y), hxy.symm⟩,
    fun h z ↦ let ⟨⟨x, y⟩, hxy⟩ := h z; ⟨x, y, hxy.symm⟩⟩

variable (M) in
/-- A magma is full iff the range of addition equals `Set.univ` ($M + M = M$). -/
theorem isFull_iff_range_add_eq_univ :
    IsFull M ↔ Set.range (fun p : M × M ↦ p.1 + p.2) = Set.univ :=
  (isFull_iff_surjective M).trans Set.range_eq_univ.symm

variable (M) in
/-- A magma is full iff its set of indecomposable elements is empty. -/
theorem isFull_iff_indecSet_eq_empty : IsFull M ↔ indecSet M = ∅ := by
  rw [isFull_def, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun z ↦ by rw [mem_indecSet, isIndecomposable_def, Classical.not_not]

variable (M) in
/-- A magma is full iff its initial submagma is empty (`⊥`). -/
theorem isFull_iff_initialSubmagma_eq_bot : IsFull M ↔ initialSubmagma M = ⊥ := by
  rw [isFull_iff_indecSet_eq_empty, initialSubmagma_def]
  refine ⟨fun h ↦ by rw [h, AddSubsemigroup.closure_empty], fun h ↦ ?_⟩
  exact Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    (h ▸ AddSubsemigroup.subset_closure hz : z ∈ (⊥ : AddSubsemigroup M))

variable (M) in
/-- A magma is both equidecomposable and full iff binary addition `M × M → M` is bijective. -/
theorem isEquidec_and_isFull_iff_bijective :
    IsEquidecAddMagma M ∧ IsFull M ↔ Function.Bijective (fun p : M × M ↦ p.1 + p.2) := by
  rw [isEquidecAddMagma_iff_injective, isFull_iff_surjective]; rfl

/-- Fullness transfers along additive magma isomorphisms. -/
theorem IsFull.of_equiv (h : IsFull M) (e : M ≃+ N) : IsFull N := by
  intro w; exact (AddEquiv.isDecomposable_iff e.symm).mp (h.isDecomposable (e.symm w))

/-- Characterization of fullness for an additive submagma `N : AddSubsemigroup M`. -/
theorem isFull_subsemigroup_iff (N : AddSubsemigroup M) :
    IsFull N ↔ ∀ z ∈ N, ∃ x ∈ N, ∃ y ∈ N, z = x + y := by
  rw [isFull_def]
  exact ⟨fun h z hz ↦ let ⟨x, y, hxy⟩ := h ⟨z, hz⟩; ⟨x.1, x.2, y.1, y.2, congrArg Subtype.val hxy⟩,
    fun h ⟨z, hz⟩ ↦ let ⟨x, hx, y, hy, hxy⟩ := h z hz; ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext hxy⟩⟩

/-- Generator criterion for fullness: if `A` generates `M`, `M` is full iff `A` is decomposable. -/
theorem isFull_iff_forall_mem_isDecomposable {A : Set M}
    (hA : AddSubsemigroup.closure A = ⊤) : IsFull M ↔ ∀ a ∈ A, IsDecomposable a := by
  refine ⟨fun h a _ ↦ h.isDecomposable a, fun h z ↦ ?_⟩
  have hz : z ∈ AddSubsemigroup.closure A := hA.symm ▸ trivial
  induction hz using AddSubsemigroup.closure_induction with
  | mem a ha => exact h a ha
  | add x y _ _ _ _ => exact isDecomposable_add x y

end IsFull

end AddMagma

/-- Additive magma isomorphisms preserve `AddMagma.IsFull`. -/
theorem AddEquiv.isFull_iff {M N : Type*} [Add M] [Add N] (e : M ≃+ N) :
    AddMagma.IsFull M ↔ AddMagma.IsFull N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

namespace AddMagma

section Examples

section AddExamples

variable (M : Type*) [Add M]

/-- Every subsingleton additive magma (including `Empty` and `PUnit`) is full. -/
theorem isFull_of_subsingleton [Subsingleton M] : IsFull M := by
  intro z; exact ⟨z, z, Subsingleton.elim _ _⟩

/-- The trivial one-element magma `PUnit` is full. -/
theorem punit_isFull : IsFull PUnit := isFull_of_subsingleton PUnit

/-- Every idempotent magma (`∀ x, x + x = x`) is full. -/
theorem isFull_of_forall_add_self (h : ∀ x : M, x + x = x) : IsFull M := by
  intro x; exact ⟨x, x, (h x).symm⟩

/-- Every empty additive magma is vacuously semigraded. -/
theorem isSemigraded_of_isEmpty [IsEmpty M] : IsSemigraded M :=
  ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩

end AddExamples

/-- Every meet-semilattice `(L, ⊓)` is a full magma. -/
theorem semilatticeInf_isFull (L : Type*) [SemilatticeInf L] : @IsFull L ⟨(· ⊓ ·)⟩ := by
  intro x; exact ⟨x, x, (inf_idem x).symm⟩

/-- Every join-semilattice `(L, ⊔)` is a full magma. -/
theorem semilatticeSup_isFull (L : Type*) [SemilatticeSup L] : @IsFull L ⟨(· ⊔ ·)⟩ := by
  intro x; exact ⟨x, x, (sup_idem x).symm⟩

/-- Every additive monoid is full via `x = 0 + x`. -/
theorem isFull_of_addMonoid (M : Type*) [AddMonoid M] : IsFull M := by
  intro x; exact ⟨0, x, (zero_add x).symm⟩

/-- Every multiplicative monoid `(G, *)` is a full magma via `g = 1 * g`. -/
theorem monoid_isFull (G : Type*) [Monoid G] : @IsFull G ⟨(· * ·)⟩ := by
  intro g; exact ⟨1, g, (one_mul g).symm⟩

/-- Every group `(G, *)` is a full magma. -/
theorem group_isFull (G : Type*) [Group G] : @IsFull G ⟨(· * ·)⟩ := monoid_isFull G

/-- The empty magma is both semigraded and full, showing the necessity of `[Nonempty M]`. -/
theorem empty_isSemigraded_and_isFull :
    @IsSemigraded Empty ⟨fun e ↦ e.elim⟩ ∧ @IsFull Empty ⟨fun e ↦ e.elim⟩ :=
  ⟨@isSemigraded_of_isEmpty Empty ⟨fun e ↦ e.elim⟩ _,
    @isFull_of_subsingleton Empty ⟨fun e ↦ e.elim⟩ _⟩

/-- No nonempty semigraded additive magma is full. -/
theorem IsSemigraded.not_isFull {M : Type*} [Add M] [Nonempty M] (h : IsSemigraded M) :
    ¬ IsFull M := fun hfull ↦ by
  have hi : initialSubmagma M = ⊤ := h.isInitial
  rw [(isFull_iff_initialSubmagma_eq_bot M).mp hfull] at hi
  obtain ⟨m⟩ := ‹Nonempty M›
  exact (hi ▸ trivial : m ∈ (⊥ : AddSubsemigroup M))

end Examples

end AddMagma

/-- Free magmas on a nonempty set of generators are not full. -/
theorem FreeAddMagma.not_isFull {α : Type*} [Nonempty α] :
    ¬ AddMagma.IsFull (FreeAddMagma α) := fun h ↦ by
  obtain ⟨a⟩ := ‹Nonempty α›
  rw [AddMagma.isFull_iff_indecSet_eq_empty, FreeAddMagma.indecSet_eq_range_of] at h
  exact ((Set.eq_empty_iff_forall_notMem.mp h) (_root_.FreeAddMagma.of a) ⟨a, rfl⟩).elim

/-- `FreeAddMagma α` is full iff the generator type `α` is empty. -/
theorem AddMagma.isFull_freeAddMagma_iff {α : Type*} :
    AddMagma.IsFull (FreeAddMagma α) ↔ IsEmpty α :=
  ⟨fun h ↦ ⟨fun a ↦ @FreeAddMagma.not_isFull α ⟨a⟩ h⟩,
    fun _ ↦ AddMagma.isFull_of_subsingleton (FreeAddMagma α)⟩

/-- `PlanarBinaryTree` is not full (`oneVertex` is indecomposable). -/
theorem PlanarBinaryTree.not_isFull : ¬ AddMagma.IsFull PlanarBinaryTree := by
  intro h; exact isIndecomposable_oneVertex (h.isDecomposable oneVertex)

/-- `BinaryLanguage` is not full (`1` is indecomposable). -/
theorem BinaryLanguage.not_isFull : ¬ AddMagma.IsFull BinaryLanguage := by
  intro h; simpa [isDecomposable_iff_nil_notMem] using h.isDecomposable 1

/-- Direct products of full additive magmas are full. -/
theorem Prod.isFull {M N : Type*} [Add M] [Add N]
    (hM : AddMagma.IsFull M) (hN : AddMagma.IsFull N) : AddMagma.IsFull (M × N) := by
  intro p; exact AddMagma.isDecomposable_prod_iff.mpr ⟨hM.isDecomposable p.1, hN.isDecomposable p.2⟩

/-- When both factors are nonempty, `M × N` is full iff both `M` and `N` are full. -/
theorem Prod.isFull_iff {M N : Type*} [Add M] [Add N] [Nonempty M] [Nonempty N] :
    AddMagma.IsFull (M × N) ↔ AddMagma.IsFull M ∧ AddMagma.IsFull N := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun h ↦ Prod.isFull h.1 h.2⟩
  · obtain ⟨y₀⟩ := ‹Nonempty N›
    exact (AddMagma.isDecomposable_prod_iff.mp (h.isDecomposable (x, y₀))).1
  · obtain ⟨x₀⟩ := ‹Nonempty M›
    exact (AddMagma.isDecomposable_prod_iff.mp (h.isDecomposable (x₀, y))).2

/-- Homomorphic images of full additive magmas are full. -/
theorem AddHom.isFull_srange {M N : Type*} [Add M] [Add N]
    (f : M →ₙ+ N) (hM : AddMagma.IsFull M) : AddMagma.IsFull f.srange := by
  rintro ⟨_, x, rfl⟩
  obtain ⟨a, b, rfl⟩ := hM.isDecomposable x
  exact ⟨⟨f a, a, rfl⟩, ⟨f b, b, rfl⟩, Subtype.ext (map_add f a b)⟩

namespace AddMagma.EquidecFreeProd

/-- The images of `inl` and `inr` generate `EquidecFreeProd M N`. -/
theorem closure_image_inl_union_inr (M N : Type u) [Add M] [Add N] :
    AddSubsemigroup.closure
      ((inl '' (Set.univ : Set M)) ∪ (inr '' (Set.univ : Set N))) = ⊤ := by
  refine (AddSubsemigroup.eq_top_iff' _).mpr fun z ↦ ?_
  obtain ⟨t, rfl⟩ := PresentedEquidec.mk_surjective (equidecFreeProdRelSet M N) z
  induction t using _root_.FreeAddMagma.recOnAdd with
  | ih1 s => cases s with
    | inl m => exact AddSubsemigroup.subset_closure (Or.inl ⟨m, trivial, rfl⟩)
    | inr n => exact AddSubsemigroup.subset_closure (Or.inr ⟨n, trivial, rfl⟩)
  | ih2 u v ihu ihv => rw [map_add]; exact add_mem ihu ihv

/-- Equidecomposable free products of full magmas are full. -/
theorem isFull {M N : Type u} [Add M] [Add N] (hM : IsFull M) (hN : IsFull N) :
    IsFull (EquidecFreeProd M N) := by
  rw [isFull_iff_forall_mem_isDecomposable (closure_image_inl_union_inr M N)]
  rintro _ (⟨m, -, rfl⟩ | ⟨n, -, rfl⟩)
  · exact (hM.isDecomposable m).map inl
  · exact (hN.isDecomposable n).map inr

end AddMagma.EquidecFreeProd

/-- `PNatDiamondMagma` is full. -/
theorem PNatDiamondMagma.isFull : AddMagma.IsFull PNatDiamondMagma := by exact forall_isDecomposable

/-- `NonEMagmaJT` is full. -/
theorem NonEMagmaJT.isFull : AddMagma.IsFull NonEMagmaJT := by exact forall_isDecomposable

/-- When `φ` is in E-form, `EMagma φ` is full iff `fixedSet φ = ∅`. -/
theorem AddMagma.EMagma.isFull_iff_fixedSet_eq_empty {A : Type u} {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) :
    AddMagma.IsFull (AddMagma.EMagma φ) ↔ AddMagma.EMagma.fixedSet φ = ∅ :=
  (AddMagma.isFull_def _).trans (forall_isDecomposable_iff_fixedSet_eq_empty hφ)

/-- A cyclic equidecomposable magma $\mathcal{C}_x$ is full iff `x ≠ CyclicFreeAddMagma.gen`. -/
theorem AddMagma.CyclicEquidecMagma.isFull_iff_ne_gen {x : CyclicFreeAddMagma} :
    AddMagma.IsFull (AddMagma.CyclicEquidecMagma x) ↔ x ≠ CyclicFreeAddMagma.gen :=
  (AddMagma.isFull_def _).trans forall_isDecomposable_iff_ne_gen

/-! ### 2. The Sequence Shuffle Magma $\mathbf{Seq}(X)$ -/

/-- The equidecomposable full magma $\mathbf{Seq}(X)$ of infinite sequences `ℕ → X` equipped with
binary interleaving shuffle addition. -/
@[ext] structure SeqMagma (X : Type u) where
  /-- Underlying `ℕ`-indexed sequence. -/
  seq : ℕ → X

namespace SeqMagma

section Basic

variable {X : Type u}

/-- Interleaving shuffle addition `(a₀, a₁, …) ⋎ (b₀, b₁, …) = (a₀, b₀, a₁, b₁, …)`. -/
instance instAdd (X : Type u) : Add (SeqMagma X) where
  add s t := ⟨fun n ↦ if n % 2 = 0 then s.seq (n / 2) else t.seq (n / 2)⟩

@[simp, grind =] theorem seq_add (s t : SeqMagma X) (n : ℕ) :
    (s + t).seq n = if n % 2 = 0 then s.seq (n / 2) else t.seq (n / 2) := by rfl

@[grind =] theorem seq_add_two_mul (s t : SeqMagma X) (k : ℕ) :
    (s + t).seq (2 * k) = s.seq k := by rw [seq_add]; simp

@[grind =] theorem seq_add_two_mul_add_one (s t : SeqMagma X) (k : ℕ) :
    (s + t).seq (2 * k + 1) = t.seq k := by
  rw [seq_add, ite_eq_right_iff.mpr (by intro h; omega)]; exact congrArg t.seq (by omega)

variable (X) in
/-- `SeqMagma X` is always equidecomposable. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma (SeqMagma X) where
  eq_of_add_eq_add {s₁ t₁ s₂ t₂} h :=
    ⟨SeqMagma.ext <| funext fun k ↦ by
      simpa only [seq_add_two_mul] using congrArg (fun z : SeqMagma X ↦ z.seq (2 * k)) h,
     SeqMagma.ext <| funext fun k ↦ by
      simpa only [seq_add_two_mul_add_one] using
        congrArg (fun z : SeqMagma X ↦ z.seq (2 * k + 1)) h⟩

variable (X) in
/-- `SeqMagma X` is always full, decomposing any sequence into its even and odd subsequences. -/
theorem isFull : AddMagma.IsFull (SeqMagma X) := by
  intro s
  refine ⟨⟨fun k ↦ s.seq (2 * k)⟩, ⟨fun k ↦ s.seq (2 * k + 1)⟩,
    SeqMagma.ext <| funext fun n ↦ ?_⟩
  rw [seq_add]; split_ifs with hn <;> exact congrArg s.seq (by omega)

variable (X) in
/-- When `X` is a nonempty subsingleton, `SeqMagma X` is isomorphic to `PUnit`. -/
noncomputable def equivPUnit [Nonempty X] [Subsingleton X] : SeqMagma X ≃+ PUnit :=
  @AddEquiv.punitOfSubsingleton (SeqMagma X) _
    ⟨fun a b ↦ SeqMagma.ext <| funext fun n ↦ Subsingleton.elim (a.seq n) (b.seq n)⟩
    ⟨fun _ ↦ Classical.arbitrary X⟩

end Basic

section Submagmas

/-- Pointwise map homomorphism `SeqMagma X →ₙ+ SeqMagma Y` induced by `f : X → Y`. -/
def mapHom {X : Type*} {Y : Type*} (f : X → Y) : SeqMagma X →ₙ+ SeqMagma Y where
  toFun s := ⟨fun n ↦ f (s.seq n)⟩
  map_add' s t := by
    ext n; change f ((s + t).seq n) = _; rw [seq_add, seq_add]; split_ifs <;> rfl

@[simp, grind =] theorem seq_mapHom {X Y : Type*} (f : X → Y) (s : SeqMagma X) (n : ℕ) :
    (mapHom f s).seq n = f (s.seq n) := by rfl

/-- `mapHom f` is injective whenever `f` is injective. -/
theorem mapHom_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (mapHom f) := fun _ _ h ↦
  SeqMagma.ext <| funext fun n ↦ hf (congrArg (fun z : SeqMagma Y ↦ z.seq n) h)

/-- The submagma `{s : SeqMagma X | ∀ n, s.seq n ∈ S}` of sequences in `S : Set X`. -/
def ofSet {X : Type*} (S : Set X) : AddSubsemigroup (SeqMagma X) where
  carrier := {s | ∀ n, s.seq n ∈ S}
  add_mem' {s t} hs ht n := by
    rw [seq_add]; split_ifs
    · exact hs _
    · exact ht _

@[simp, norm_cast] theorem coe_ofSet {X : Type*} (S : Set X) :
    (ofSet S : Set (SeqMagma X)) = {s | ∀ n, s.seq n ∈ S} := by rfl

@[simp, grind =] theorem mem_ofSet {X : Type*} {S : Set X} {s : SeqMagma X} :
    s ∈ ofSet S ↔ ∀ n, s.seq n ∈ S := by rfl

/-- Canonical isomorphism `SeqMagma S ≃+ ofSet S` for any subset `S : Set X`. -/
def equivOfSet {X : Type*} (S : Set X) : SeqMagma S ≃+ ofSet S where
  toFun s := ⟨mapHom Subtype.val s, fun n ↦ (s.seq n).2⟩
  invFun s := ⟨fun n ↦ ⟨s.1.seq n, mem_ofSet.mp s.2 n⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := Subtype.ext (map_add (mapHom Subtype.val) _ _)

@[simp, grind =] theorem coe_equivOfSet_apply {X : Type*} (S : Set X) (s : SeqMagma S) :
    (equivOfSet S s : SeqMagma X) = mapHom Subtype.val s := by rfl

@[simp, grind =] theorem seq_equivOfSet_symm {X : Type*} (S : Set X) (s : ofSet S) (n : ℕ) :
    ((equivOfSet S).symm s).seq n = ⟨s.1.seq n, mem_ofSet.mp s.2 n⟩ := by rfl

/-- Sequence `(a, x₀, x₀, …)` placing `a` at index `0` and `x₀` at all positive indices. -/
def singleSeqWith {X : Type*} (x₀ a : X) : SeqMagma X := ⟨fun | 0 => a | _ + 1 => x₀⟩

lemma singleSeqWith_def {X : Type*} (x₀ a : X) :
    singleSeqWith x₀ a = ⟨fun | 0 => a | _ + 1 => x₀⟩ := by rfl

@[simp, grind =] theorem singleSeqWith_zero {X : Type*} (x₀ a : X) :
    (singleSeqWith x₀ a).seq 0 = a := by rfl

@[simp, grind =] theorem singleSeqWith_succ {X : Type*} (x₀ a : X) (n : ℕ) :
    (singleSeqWith x₀ a).seq (n + 1) = x₀ := by rfl

private lemma lift_singleSeqWith_zero_ne {X : Type*} (x₀ : X)
    (t : FreeAddMagma {y : X // y ≠ x₀}) :
    (_root_.FreeAddMagma.lift (fun y : {y : X // y ≠ x₀} ↦ singleSeqWith x₀ y.1) t).seq 0 ≠
      x₀ := by
  induction t using _root_.FreeAddMagma.recOnAdd with
  | ih1 y => simpa using y.2
  | ih2 u v ihu _ =>
    rw [map_add, show (0 : ℕ) = 2 * 0 from rfl, seq_add_two_mul]; exact ihu

/-- The homomorphism from `FreeAddMagma {y : X // y ≠ x₀}` into `SeqMagma X` sending `of y` to
`(y, x₀, x₀, …)` is injective. -/
theorem lift_singleSeqWith_injective {X : Type*} (x₀ : X) :
    Function.Injective
      (_root_.FreeAddMagma.lift (fun y : {y : X // y ≠ x₀} ↦ singleSeqWith x₀ y.1)) := by
  let φ := _root_.FreeAddMagma.lift (fun y : {y : X // y ≠ x₀} ↦ singleSeqWith x₀ y.1)
  intro t₁ t₂ h
  induction t₁ using _root_.FreeAddMagma.recOnAdd generalizing t₂ with
  | ih1 a => induction t₂ using _root_.FreeAddMagma.recOnAdd with
    | ih1 b =>
      have h0 := congrArg (fun z : SeqMagma X ↦ z.seq 0) h
      simp only [_root_.FreeAddMagma.lift_of, singleSeqWith_zero] at h0
      exact congrArg _root_.FreeAddMagma.of (Subtype.ext h0)
    | ih2 u v _ _ =>
      have h1 := congrArg (fun z : SeqMagma X ↦ z.seq 1) h
      have hL : (φ (_root_.FreeAddMagma.of a)).seq 1 = x₀ := by dsimp [φ]; rfl
      have hR : (φ (u + v)).seq 1 = (φ v).seq 0 := by
        dsimp [φ]; rw [map_add, show (1 : ℕ) = 2 * 0 + 1 from rfl, seq_add_two_mul_add_one]
      exact (lift_singleSeqWith_zero_ne x₀ v (by rw [← hR, ← h1, hL])).elim
  | ih2 u₁ v₁ ihu ihv => induction t₂ using _root_.FreeAddMagma.recOnAdd with
    | ih1 b =>
      have h1 := congrArg (fun z : SeqMagma X ↦ z.seq 1) h
      have hL : (φ (u₁ + v₁)).seq 1 = (φ v₁).seq 0 := by
        dsimp [φ]; rw [map_add, show (1 : ℕ) = 2 * 0 + 1 from rfl, seq_add_two_mul_add_one]
      have hR : (φ (_root_.FreeAddMagma.of b)).seq 1 = x₀ := by dsimp [φ]; rfl
      exact (lift_singleSeqWith_zero_ne x₀ v₁ (by rw [← hL, h1, hR])).elim
    | ih2 u₂ v₂ _ _ =>
      change φ u₁ + φ v₁ = φ u₂ + φ v₂ at h
      obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add h
      exact congrArg₂ (· + ·) (ihu hu) (ihv hv)

private noncomputable def freeEquivClosureOfInjective {B M : Type*} [Add M]
    (f : B → M) (hf : Function.Injective (_root_.FreeAddMagma.lift f)) :
    FreeAddMagma B ≃+ AddSubsemigroup.closure (Set.range f) :=
  let φ := _root_.FreeAddMagma.lift f
  have hmem : ∀ t : FreeAddMagma B, φ t ∈ AddSubsemigroup.closure (Set.range f) := fun t ↦ by
    induction t using _root_.FreeAddMagma.recOnAdd with
    | ih1 b => exact AddSubsemigroup.subset_closure ⟨b, rfl⟩
    | ih2 _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
  let φHom : FreeAddMagma B →ₙ+ AddSubsemigroup.closure (Set.range f) :=
    { toFun := fun t ↦ ⟨φ t, hmem t⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y) }
  have hsurj : Function.Surjective φHom := by
    rintro ⟨z, hz⟩
    induction hz using AddSubsemigroup.closure_induction with
    | mem _ hx => obtain ⟨b, rfl⟩ := hx; exact ⟨_root_.FreeAddMagma.of b, rfl⟩
    | add _ _ _ _ ihx ihy =>
      obtain ⟨tx, htx⟩ := ihx; obtain ⟨ty, hty⟩ := ihy
      exact ⟨tx + ty, by rw [map_add φHom, htx, hty]; rfl⟩
  AddEquiv.ofBijective φHom ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), hsurj⟩

/-- Isomorphism `FreeAddMagma {y : X // y ≠ x₀} ≃+ closure (singleSeqWith x₀ '' {y | y ≠ x₀})`. -/
noncomputable def freeEquivClosureWith {X : Type u} (x₀ : X) :
    FreeAddMagma {y : X // y ≠ x₀} ≃+
      AddSubsemigroup.closure (singleSeqWith x₀ '' {y : X | y ≠ x₀}) :=
  have hr : Set.range (fun y : {y : X // y ≠ x₀} ↦ singleSeqWith x₀ y.1) =
      singleSeqWith x₀ '' {y : X | y ≠ x₀} := by
    ext s; simp [Set.mem_image, Set.mem_range]
  (freeEquivClosureOfInjective _ (lift_singleSeqWith_injective x₀)).trans
    (AddEquiv.subsemigroupCongr (congrArg AddSubsemigroup.closure hr))

/-- Generator sequence `(some a, none, none, …)` in `SeqMagma (Option A)`. -/
def singleSeq {A : Type*} (a : A) : SeqMagma (Option A) := singleSeqWith none (some a)

lemma singleSeq_def {A : Type*} (a : A) :
    singleSeq a = singleSeqWith none (some a) := by rfl

@[simp, grind =] theorem singleSeq_zero {A : Type*} (a : A) :
    (singleSeq a).seq 0 = some a := by rfl

@[simp, grind =] theorem singleSeq_succ {A : Type*} (a : A) (n : ℕ) :
    (singleSeq a).seq (n + 1) = none := by rfl

/-- The canonical lift `FreeAddMagma A →ₙ+ SeqMagma (Option A)` via `singleSeq` is injective. -/
theorem lift_singleSeq_injective (A : Type*) :
    Function.Injective (_root_.FreeAddMagma.lift (singleSeq : A → SeqMagma (Option A))) := by
  let e : A ≃ {y : Option A // y ≠ none} :=
    { toFun := fun a ↦ ⟨some a, Option.some_ne_none a⟩
      invFun := fun y ↦ y.1.get (Option.isSome_iff_ne_none.mpr y.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨y, hy⟩ ↦ by cases y with | none => exact (hy rfl).elim | some a => rfl }
  have hcomp : _root_.FreeAddMagma.lift (singleSeq : A → SeqMagma (Option A)) =
      (_root_.FreeAddMagma.lift fun y : {y : Option A // y ≠ none} ↦
        singleSeqWith none y.1).comp (FreeAddMagma.mapEquiv e).toAddHom := by ext a; rfl
  rw [hcomp]
  exact (lift_singleSeqWith_injective none).comp (FreeAddMagma.mapEquiv e).injective

/-- Free magma embedding `FreeAddMagma A ≃+ closure (Set.range singleSeq)`. -/
noncomputable def freeEquivClosure (A : Type u) :
    FreeAddMagma A ≃+ AddSubsemigroup.closure (Set.range (singleSeq : A → SeqMagma (Option A))) :=
  freeEquivClosureOfInjective singleSeq (lift_singleSeq_injective A)

@[simp, grind =] theorem coe_freeEquivClosure_of (A : Type u) (a : A) :
    (freeEquivClosure A (_root_.FreeAddMagma.of a) : SeqMagma (Option A)) = singleSeq a := by
  rfl

/-- Finite free magma embedding `FreeAddMagma (Fin n) ≃+ closure { (i.succ, 0, 0, …) }` into
`SeqMagma (Fin (n + 1))`. -/
noncomputable def finFreeEquivClosure (n : ℕ) :
    FreeAddMagma (Fin n) ≃+
      AddSubsemigroup.closure
        (Set.range fun i : Fin n ↦ singleSeqWith (0 : Fin (n + 1)) i.succ) := by
  let e : Fin n ≃ {y : Fin (n + 1) // y ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun y ↦ y.1.pred y.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun y ↦ Subtype.ext (Fin.succ_pred y.1 y.2) }
  have hinj : Function.Injective (_root_.FreeAddMagma.lift
      fun i : Fin n ↦ singleSeqWith (0 : Fin (n + 1)) i.succ) := by
    have hcomp : (_root_.FreeAddMagma.lift fun i : Fin n ↦ singleSeqWith (0 : Fin (n + 1)) i.succ) =
        (_root_.FreeAddMagma.lift fun y : {y : Fin (n + 1) // y ≠ 0} ↦
          singleSeqWith (0 : Fin (n + 1)) y.1).comp (FreeAddMagma.mapEquiv e).toAddHom := by
      ext i; rfl
    rw [hcomp]
    exact (lift_singleSeqWith_injective (0 : Fin (n + 1))).comp (FreeAddMagma.mapEquiv e).injective
  exact freeEquivClosureOfInjective _ hinj

/-- A sequence `s : SeqMagma X` is periodic if it admits a positive period `T : ℕ+`. -/
def IsPeriodicSeq {X : Type*} (s : SeqMagma X) : Prop :=
  ∃ T : ℕ+, ∀ n m : ℕ, n % (T : ℕ) = m % (T : ℕ) → s.seq n = s.seq m

lemma isPeriodicSeq_def {X : Type*} (s : SeqMagma X) :
    IsPeriodicSeq s ↔
      ∃ T : ℕ+, ∀ n m : ℕ, n % (T : ℕ) = m % (T : ℕ) → s.seq n = s.seq m := by rfl

private lemma exists_nat_period {X : Type*} {s : SeqMagma X} (hs : IsPeriodicSeq s) :
    ∃ T : ℕ, 0 < T ∧ ∀ n m : ℕ, n % T = m % T → s.seq n = s.seq m :=
  let ⟨T, hT⟩ := hs; ⟨T, T.pos, hT⟩

/-- Least positive period `τ(s)` of a periodic sequence `s : SeqMagma X`. -/
noncomputable def leastPeriod {X : Type*} {s : SeqMagma X} (hs : IsPeriodicSeq s) : ℕ+ := by
  classical exact ⟨Nat.find (exists_nat_period hs), (Nat.find_spec (exists_nat_period hs)).1⟩

/-- The least period of a periodic sequence is a period. -/
theorem leastPeriod_spec {X : Type*} {s : SeqMagma X} (hs : IsPeriodicSeq s) :
    ∀ n m : ℕ, n % (leastPeriod hs : ℕ) = m % (leastPeriod hs : ℕ) → s.seq n = s.seq m := by
  classical exact (Nat.find_spec (exists_nat_period hs)).2

/-- Minimality of `leastPeriod`: every period `T : ℕ+` satisfies `leastPeriod hs ≤ T`. -/
theorem leastPeriod_le {X : Type*} {s : SeqMagma X} (hs : IsPeriodicSeq s) {T : ℕ+}
    (hT : ∀ n m : ℕ, n % (T : ℕ) = m % (T : ℕ) → s.seq n = s.seq m) :
    leastPeriod hs ≤ T := by
  classical exact Subtype.coe_le_coe.mp (Nat.find_le ⟨T.pos, hT⟩)

private lemma div_two_mod_eq {n L : ℕ} : (n / 2) % L = (n % (2 * L) / 2) % L := by
  conv_lhs => rw [← Nat.div_add_mod n (2 * L), Nat.mul_assoc]
  rw [Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_mod]

private lemma isPeriod_two_mul_lcm {X : Type*} {s₁ s₂ : SeqMagma X}
    (h₁ : IsPeriodicSeq s₁) (h₂ : IsPeriodicSeq s₂) :
    ∀ n m : ℕ,
      n % (2 * Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ)) =
        m % (2 * Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ)) →
      (s₁ + s₂).seq n = (s₁ + s₂).seq m := by
  intro n m hnm
  set L := Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ)
  have hmod2 : n % 2 = m % 2 := by
    rw [← Nat.mod_mod_of_dvd n ⟨L, rfl⟩, hnm, Nat.mod_mod_of_dvd m ⟨L, rfl⟩]
  have hdivL : (n / 2) % L = (m / 2) % L := by
    rw [div_two_mod_eq, hnm, ← div_two_mod_eq]
  have hs₁ : s₁.seq (n / 2) = s₁.seq (m / 2) := leastPeriod_spec h₁ _ _ <| by
    have hdvd : (leastPeriod h₁ : ℕ) ∣ L := Nat.dvd_lcm_left _ _
    rw [← Nat.mod_mod_of_dvd (n / 2) hdvd, hdivL, Nat.mod_mod_of_dvd (m / 2) hdvd]
  have hs₂ : s₂.seq (n / 2) = s₂.seq (m / 2) := leastPeriod_spec h₂ _ _ <| by
    have hdvd : (leastPeriod h₂ : ℕ) ∣ L := Nat.dvd_lcm_right _ _
    rw [← Nat.mod_mod_of_dvd (n / 2) hdvd, hdivL, Nat.mod_mod_of_dvd (m / 2) hdvd]
  rw [seq_add, seq_add, hmod2]; split_ifs <;> assumption

/-- The shuffle sum of two periodic sequences is periodic. -/
theorem IsPeriodicSeq.add {X : Type*} {s₁ s₂ : SeqMagma X}
    (h₁ : IsPeriodicSeq s₁) (h₂ : IsPeriodicSeq s₂) : IsPeriodicSeq (s₁ + s₂) := by
  have hL : 0 < Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (leastPeriod h₁).pos.ne' (leastPeriod h₂).pos.ne')
  exact ⟨⟨2 * Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ), Nat.mul_pos (by decide) hL⟩,
    isPeriod_two_mul_lcm h₁ h₂⟩

/-- Bound on the least period of a shuffle sum: `τ(s₁ + s₂) ≤ 2 * lcm(τ(s₁), τ(s₂))`. -/
theorem leastPeriod_add_le {X : Type*} {s₁ s₂ : SeqMagma X}
    (h₁ : IsPeriodicSeq s₁) (h₂ : IsPeriodicSeq s₂) :
    (leastPeriod (h₁.add h₂) : ℕ) ≤
      2 * Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ) := by
  have hL : 0 < Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (leastPeriod h₁).pos.ne' (leastPeriod h₂).pos.ne')
  let T : ℕ+ := ⟨2 * Nat.lcm (leastPeriod h₁ : ℕ) (leastPeriod h₂ : ℕ), Nat.mul_pos (by decide) hL⟩
  exact leastPeriod_le (h₁.add h₂) (T := T) (isPeriod_two_mul_lcm h₁ h₂)

/-- The submagma $\mathbf{Per}(X)$ of periodic sequences in `SeqMagma X`. -/
def periodicSubmagma (X : Type*) : AddSubsemigroup (SeqMagma X) where
  carrier := {s | IsPeriodicSeq s}
  add_mem' h₁ h₂ := IsPeriodicSeq.add h₁ h₂

@[simp, norm_cast] theorem coe_periodicSubmagma (X : Type*) :
    (periodicSubmagma X : Set (SeqMagma X)) = {s | IsPeriodicSeq s} := by rfl

@[simp, grind =] theorem mem_periodicSubmagma {X : Type*} {s : SeqMagma X} :
    s ∈ periodicSubmagma X ↔ IsPeriodicSeq s := by rfl

/-- Whenever `X` has at least two elements, `periodicSubmagma X` is a proper submagma of
`SeqMagma X`, witnessed by the indicator sequence of perfect squares. -/
theorem periodicSubmagma_lt_top (X : Type*) [Nontrivial X] : periodicSubmagma X < ⊤ := by
  classical
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let sqSeq : SeqMagma X := ⟨fun n ↦ if ∃ k : ℕ, n = k * k then x₀ else x₁⟩
  have hper : IsPeriodicSeq sqSeq := by rw [← mem_periodicSubmagma, htop]; trivial
  obtain ⟨T, hT⟩ := hper
  let t : ℕ := T
  have htpos : 0 < t := T.pos
  have hmod : (t * t) % t = (t * t + t) % t := by
    rw [Nat.mul_mod_right, show t * t + t = t * (t + 1) by rw [Nat.mul_add, Nat.mul_one],
      Nat.mul_mod_right]
  have heq := hT (t * t) (t * t + t) hmod
  have hsq : sqSeq.seq (t * t) = x₀ := by
    dsimp only [sqSeq]; split_ifs with h
    · rfl
    · exact (h ⟨t, rfl⟩).elim
  have hnot : ¬ ∃ k : ℕ, t * t + t = k * k := by
    rintro ⟨k, hk⟩
    rcases le_or_gt k t with hle | hgt
    · have : k * k ≤ t * t := Nat.mul_le_mul hle hle; omega
    · have h1 : (t + 1) * (t + 1) ≤ k * k := Nat.mul_le_mul hgt hgt
      have h2 : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
  have hnsq : sqSeq.seq (t * t + t) = x₁ := by
    dsimp only [sqSeq]; split_ifs; rfl
  rw [hsq, hnsq] at heq; exact hne heq

end Submagmas

end SeqMagma

/-! ### 3. Largest Full Submagma $\mathfrak{F}(M)$ and Closedness -/

namespace AddMagma

section FullSubmagma

variable {M : Type*} [Add M]

/-- The supremum of any family of full submagmas of `M` is full. -/
theorem isFull_sSup {S : Set (AddSubsemigroup M)} (hS : ∀ N ∈ S, IsFull N) :
    IsFull ↥(sSup S) := by
  have hcl : sSup S = AddSubsemigroup.closure (⋃ N ∈ S, (N : Set M)) := by
    refine le_antisymm (sSup_le fun N hN x hx ↦ ?_)
      (AddSubsemigroup.closure_le.mpr (Set.iUnion₂_subset fun N hN ↦ le_sSup hN))
    exact AddSubsemigroup.subset_closure (Set.mem_biUnion hN hx)
  rw [isFull_subsemigroup_iff]
  intro z hz
  rw [hcl] at hz
  induction hz using AddSubsemigroup.closure_induction with
  | mem w hw =>
    obtain ⟨N, hNS, hwN⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨x, hxN, y, hyN, rfl⟩ := (isFull_subsemigroup_iff N).mp (hS N hNS) w hwN
    exact ⟨x, le_sSup hNS hxN, y, le_sSup hNS hyN, rfl⟩
  | add x y hx hy _ _ => rw [← hcl] at hx hy; exact ⟨x, hx, y, hy, rfl⟩

/-- The indexed supremum of any family of full submagmas of `M` is full. -/
theorem isFull_iSup {ι : Sort*} {f : ι → AddSubsemigroup M} (hf : ∀ i, IsFull (f i)) :
    IsFull ↥(⨆ i, f i) := isFull_sSup (by rintro _ ⟨i, rfl⟩; exact hf i)

variable (M) in
/-- The largest full submagma $\mathfrak{F}(M)$ of an additive magma `M`. -/
def fullSubmagma : AddSubsemigroup M := sSup {N : AddSubsemigroup M | IsFull N}

variable (M) in
lemma fullSubmagma_def : fullSubmagma M = sSup {N : AddSubsemigroup M | IsFull N} := by rfl

variable (M) in
/-- `AddMagma.fullSubmagma M` is a full submagma of `M`. -/
theorem isFull_fullSubmagma : IsFull (fullSubmagma M) := by
  rw [fullSubmagma_def]; exact isFull_sSup fun _ hN ↦ hN

/-- Every full submagma of `M` is contained in `AddMagma.fullSubmagma M`. -/
theorem le_fullSubmagma_of_isFull {N : AddSubsemigroup M} (hN : IsFull N) :
    N ≤ fullSubmagma M := by rw [fullSubmagma_def]; exact le_sSup hN

/-- Every element of a full submagma of `M` belongs to `AddMagma.fullSubmagma M`. -/
theorem mem_fullSubmagma_of_isFull {N : AddSubsemigroup M} (hN : IsFull N) {x : M}
    (hx : x ∈ N) : x ∈ fullSubmagma M := le_fullSubmagma_of_isFull hN hx

variable (M) in
/-- `AddMagma.fullSubmagma M = ⊤` iff `M` is full. -/
theorem fullSubmagma_eq_top_iff : fullSubmagma M = ⊤ ↔ IsFull M :=
  ⟨fun h ↦ (AddEquiv.isFull_iff AddSubsemigroup.topEquiv).mp (h ▸ isFull_fullSubmagma M),
   fun h ↦ top_le_iff.mp
     (le_fullSubmagma_of_isFull ((AddEquiv.isFull_iff AddSubsemigroup.topEquiv).mpr h))⟩

/-- When `M` is full, `AddMagma.fullSubmagma M = ⊤`. -/
theorem IsFull.fullSubmagma_eq_top (h : IsFull M) : fullSubmagma M = ⊤ :=
  (fullSubmagma_eq_top_iff M).mpr h

/-- When `M` is full, `AddMagma.initialSubmagma M = ⊥`. -/
theorem IsFull.initialSubmagma_eq_bot (h : IsFull M) : initialSubmagma M = ⊥ :=
  (isFull_iff_initialSubmagma_eq_bot M).mp h

variable (M) in
@[simp] theorem fullSubmagma_subsingleton [Subsingleton M] : fullSubmagma M = ⊤ :=
  (isFull_of_subsingleton M).fullSubmagma_eq_top

/-- Every full submagma of an equidecomposable magma is closed. -/
theorem isClosed_of_isFull_subsemigroup [IsEquidecAddMagma M] {N : AddSubsemigroup M}
    (hN : IsFull N) : AddSubsemigroup.IsClosed N := by
  rw [AddSubsemigroup.isClosed_def, isClosedSet_def]
  intro x y hxy
  obtain ⟨x', hx', y', hy', heq⟩ := (isFull_subsemigroup_iff N).mp hN (x + y) hxy
  obtain ⟨rfl, rfl⟩ := IsEquidecAddMagma.eq_of_add_eq_add heq
  exact ⟨hx', hy'⟩

variable (M) in
/-- In an equidecomposable magma `M`, `AddMagma.fullSubmagma M` is closed. -/
theorem isClosed_fullSubmagma [IsEquidecAddMagma M] :
    AddSubsemigroup.IsClosed (fullSubmagma M) :=
  isClosed_of_isFull_subsemigroup (isFull_fullSubmagma M)

/-- In an equidecomposable magma, the intersection of two full submagmas is full. -/
theorem IsFull.inf_of_isEquidec [IsEquidecAddMagma M] {N₁ N₂ : AddSubsemigroup M}
    (h₁ : IsFull N₁) (h₂ : IsFull N₂) : IsFull ↥(N₁ ⊓ N₂) := by
  rw [isFull_subsemigroup_iff]
  intro z hz
  obtain ⟨x, hx₁, y, hy₁, rfl⟩ := (isFull_subsemigroup_iff N₁).mp h₁ z hz.1
  have hcl := isClosed_of_isFull_subsemigroup h₂
  exact ⟨x, ⟨hx₁, hcl.left hz.2⟩, y, ⟨hy₁, hcl.right hz.2⟩, rfl⟩

end FullSubmagma

end AddMagma

private lemma map_isFull {A B : Type*} [Add A] [Add B] (φ : A ≃+ B)
    (S : AddSubsemigroup A) (hS : AddMagma.IsFull S) :
    AddMagma.IsFull (S.map (φ : A →ₙ+ B)) := by
  let eS : S ≃+ S.map (φ : A →ₙ+ B) :=
    { toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by obtain ⟨a, ha, hae⟩ := y.2; simpa [← hae] using ha⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1) }
  exact (AddEquiv.isFull_iff eS).mp hS

/-- Additive magma isomorphisms preserve the largest full submagma `AddMagma.fullSubmagma`. -/
@[simp, grind =] theorem AddEquiv.map_fullSubmagma {M N : Type*} [Add M] [Add N] (e : M ≃+ N) :
    (AddMagma.fullSubmagma M).map (e : M →ₙ+ N) = AddMagma.fullSubmagma N := by
  refine le_antisymm (AddMagma.le_fullSubmagma_of_isFull
    (map_isFull e _ (AddMagma.isFull_fullSubmagma M))) fun y hy ↦ ?_
  have hy' : e.symm y ∈ AddMagma.fullSubmagma M :=
    AddMagma.le_fullSubmagma_of_isFull (map_isFull e.symm _ (AddMagma.isFull_fullSubmagma N))
      ⟨y, hy, rfl⟩
  exact ⟨e.symm y, hy', e.apply_symm_apply y⟩

/-! #### Counterexamples for non-equidecomposable intersections and full non-full submagmas -/

/-- Explicit four-element non-equidecomposable magma whose full submagmas `{0, 2, 3}` and
`{1, 2, 3}` intersect in the non-full submagma `{2, 3}`. -/
@[ext] structure FullInterCounterexample where
  /-- Underlying `Fin 4` value. -/
  val : Fin 4
  deriving DecidableEq

namespace FullInterCounterexample

/-- Binary magma addition on `FullInterCounterexample`. -/
instance instAdd : Add FullInterCounterexample where
  add x y := ⟨match x.val, y.val with
    | 0, 0 => 0 | 0, 2 | 0, 3 | 2, 0 | 3, 0 => 2
    | 1, 1 => 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 2
    | 2, 2 | 2, 3 | 3, 2 | 3, 3 => 3 | _, _ => 0⟩

/-- `FullInterCounterexample` is not equidecomposable (`2 + 2 = 3 = 3 + 3`). -/
theorem not_isEquidecAddMagma : ¬ IsEquidecAddMagma FullInterCounterexample := fun h ↦ by
  have heq : (⟨2⟩ : FullInterCounterexample) + ⟨2⟩ = ⟨3⟩ + ⟨3⟩ := rfl
  exact absurd (congrArg FullInterCounterexample.val (@IsEquidecAddMagma.left _ _ h _ _ _ _ heq))
    (by decide)

/-- The submagma `{0, 2, 3}` of `FullInterCounterexample`. -/
def submagmaLeft : AddSubsemigroup FullInterCounterexample where
  carrier := {x | x.val ≠ 1}
  add_mem' {x y} hx hy := by
    have hx' : x.val ≠ 1 := hx
    have hy' : y.val ≠ 1 := hy
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp_all [HAdd.hAdd, Add.add]

@[simp] theorem mem_submagmaLeft {x : FullInterCounterexample} :
    x ∈ submagmaLeft ↔ x.val ≠ 1 := by rfl

/-- The submagma `{1, 2, 3}` of `FullInterCounterexample`. -/
def submagmaRight : AddSubsemigroup FullInterCounterexample where
  carrier := {x | x.val ≠ 0}
  add_mem' {x y} hx hy := by
    have hx' : x.val ≠ 0 := hx
    have hy' : y.val ≠ 0 := hy
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp_all [HAdd.hAdd, Add.add]

@[simp] theorem mem_submagmaRight {x : FullInterCounterexample} :
    x ∈ submagmaRight ↔ x.val ≠ 0 := by rfl

/-- `{0, 2, 3}` is a full submagma of `FullInterCounterexample`. -/
theorem isFull_submagmaLeft : AddMagma.IsFull submagmaLeft := by
  rw [AddMagma.isFull_subsemigroup_iff]
  rintro ⟨v⟩ hv
  rw [mem_submagmaLeft] at hv
  fin_cases v
  · exact ⟨⟨0⟩, by simp, ⟨0⟩, by simp, rfl⟩
  · exact (hv rfl).elim
  · exact ⟨⟨0⟩, by simp, ⟨2⟩, by simp, rfl⟩
  · exact ⟨⟨2⟩, by simp, ⟨2⟩, by simp, rfl⟩

/-- `{1, 2, 3}` is a full submagma of `FullInterCounterexample`. -/
theorem isFull_submagmaRight : AddMagma.IsFull submagmaRight := by
  rw [AddMagma.isFull_subsemigroup_iff]
  rintro ⟨v⟩ hv
  rw [mem_submagmaRight] at hv
  fin_cases v
  · exact (hv rfl).elim
  · exact ⟨⟨1⟩, by simp, ⟨1⟩, by simp, rfl⟩
  · exact ⟨⟨1⟩, by simp, ⟨2⟩, by simp, rfl⟩
  · exact ⟨⟨2⟩, by simp, ⟨2⟩, by simp, rfl⟩

/-- The intersection `{2, 3}` is not a full submagma (`2` is indecomposable inside `{2, 3}`). -/
theorem not_isFull_inf : ¬ AddMagma.IsFull ↥(submagmaLeft ⊓ submagmaRight) := by
  rw [AddMagma.isFull_subsemigroup_iff]
  intro h
  obtain ⟨⟨a⟩, ⟨ha1, ha0⟩, ⟨b⟩, ⟨hb1, hb0⟩, heq⟩ :=
    h ⟨2⟩ ⟨mem_submagmaLeft.mpr (by decide), mem_submagmaRight.mpr (by decide)⟩
  rw [SetLike.mem_coe, mem_submagmaLeft] at ha1 hb1
  rw [SetLike.mem_coe, mem_submagmaRight] at ha0 hb0
  have hv : (2 : Fin 4) = (⟨a⟩ + ⟨b⟩ : FullInterCounterexample).val :=
    congrArg FullInterCounterexample.val heq
  fin_cases a <;> fin_cases b <;>
    first | exact (ha1 rfl).elim | exact (ha0 rfl).elim | exact (hb1 rfl).elim |
      exact (hb0 rfl).elim | exact absurd hv (by decide)

end FullInterCounterexample

/-- In general (without equidecomposability), the intersection of two full submagmas need not be
full. -/
theorem AddMagma.not_forall_isFull_inf :
    ¬ ∀ (M : Type) [Add M] (N₁ N₂ : AddSubsemigroup M),
      IsFull N₁ → IsFull N₂ → IsFull ↥(N₁ ⊓ N₂) := fun H ↦
  FullInterCounterexample.not_isFull_inf
    (H FullInterCounterexample FullInterCounterexample.submagmaLeft
      FullInterCounterexample.submagmaRight FullInterCounterexample.isFull_submagmaLeft
      FullInterCounterexample.isFull_submagmaRight)

/-- The free submagma `PNatDiamondMagma.geThreeSubmagma` is not full inside the full magma
`PNatDiamondMagma`. -/
theorem PNatDiamondMagma.not_isFull_geThreeSubmagma :
    ¬ AddMagma.IsFull PNatDiamondMagma.geThreeSubmagma :=
  @AddMagma.IsSemigraded.not_isFull PNatDiamondMagma.geThreeSubmagma _
    ⟨⟨⟨3⟩, mem_geThreeSubmagma_iff.mpr (by decide)⟩⟩ PNatDiamondMagma.isSemigraded_geThreeSubmagma

/-- A full equidecomposable magma can contain a non-full submagma. -/
theorem AddMagma.exists_isFull_subsemigroup_not_isFull :
    ∃ (M : Type) (_ : Add M), IsFull M ∧ ∃ N : AddSubsemigroup M, ¬ IsFull N :=
  ⟨PNatDiamondMagma, inferInstance, PNatDiamondMagma.isFull,
    PNatDiamondMagma.geThreeSubmagma, PNatDiamondMagma.not_isFull_geThreeSubmagma⟩

/-! ### 4. Initial-Full Split, Disproofs on $\mathbf{Tree}$ and $\mathbf{Lan}$, and Non-Vacuity -/

namespace AddMagma

section Split

variable (M : Type*) [Add M] [IsEquidecAddMagma M]

/-- In an equidecomposable magma `M`, the initial part $\mathfrak{I}(M)$ and largest full
submagma $\mathfrak{F}(M)$ are disjoint. -/
theorem disjoint_initialSubmagma_fullSubmagma :
    Disjoint (initialSubmagma M : Set M) (fullSubmagma M : Set M) := by
  rw [Set.disjoint_left]
  intro x hxI hxF
  rw [SetLike.mem_coe, initialSubmagma_def] at hxI
  induction hxI using AddSubsemigroup.closure_induction with
  | mem a ha =>
    obtain ⟨u, -, v, -, rfl⟩ := (isFull_subsemigroup_iff _).mp (isFull_fullSubmagma M) a hxF
    exact (not_isIndecomposable_add u v ha).elim
  | add u v _ _ ihu _ => exact ihu ((isClosed_fullSubmagma M).left hxF)

/-- In an equidecomposable magma `M`, the complement $M \setminus \mathfrak{I}(M)$ is a
submagma. -/
def complInitialSubmagma : AddSubsemigroup M := (isClosed_initialSubmagma M).complSubsemigroup

@[simp, norm_cast] theorem coe_complInitialSubmagma :
    (complInitialSubmagma M : Set M) = (initialSubmagma M : Set M)ᶜ := by rfl

@[simp, grind =] theorem mem_complInitialSubmagma {x : M} :
    x ∈ complInitialSubmagma M ↔ x ∉ initialSubmagma M := by rfl

/-- In an equidecomposable magma, `fullSubmagma M` is contained in `complInitialSubmagma M`. -/
theorem fullSubmagma_le_complInitialSubmagma : fullSubmagma M ≤ complInitialSubmagma M :=
  fun _ hxF hxI ↦ Set.disjoint_left.mp (disjoint_initialSubmagma_fullSubmagma M) hxI hxF

/-- In an equidecomposable magma `M`, `M = \mathfrak{I}(M) \sqcup \mathfrak{F}(M)` holds iff the
complement submagma `complInitialSubmagma M` is full. -/
theorem initialSubmagma_union_fullSubmagma_eq_univ_iff :
    (initialSubmagma M : Set M) ∪ (fullSubmagma M : Set M) = Set.univ ↔
      IsFull (complInitialSubmagma M) := by
  constructor
  · intro huniv
    have heq : fullSubmagma M = complInitialSubmagma M := by
      refine le_antisymm (fullSubmagma_le_complInitialSubmagma M) fun x hx ↦ ?_
      exact (huniv.symm ▸ trivial : x ∈ (initialSubmagma M : Set M) ∪ _).resolve_left hx
    rw [← heq]; exact isFull_fullSubmagma M
  · intro hfull; ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
    by_cases hx : x ∈ initialSubmagma M
    · exact Or.inl hx
    · exact Or.inr (le_fullSubmagma_of_isFull hfull hx)

end Split

/-- Membership in $\mathfrak{I}(M) \cup \mathfrak{F}(M)$ when `complInitialSubmagma M` is full. -/
theorem initialSubmagma_union_fullSubmagma_mem {M : Type*} [Add M] [IsEquidecAddMagma M]
    (h : IsFull (complInitialSubmagma M)) (x : M) :
    x ∈ (initialSubmagma M : Set M) ∪ (fullSubmagma M : Set M) := by
  rw [(initialSubmagma_union_fullSubmagma_eq_univ_iff M).mpr h]; trivial

/-- In any equidecomposable initial magma, `fullSubmagma M = ⊥`. -/
theorem IsInitial.fullSubmagma_eq_bot {M : Type*} [Add M] [IsEquidecAddMagma M]
    (h : IsInitial M) : fullSubmagma M = ⊥ := by
  ext x; simp only [AddSubsemigroup.notMem_bot, iff_false]
  intro hxF
  have hxI : x ∈ (initialSubmagma M : Set M) := by rw [isInitial_def] at h; rw [h]; trivial
  exact Set.disjoint_left.mp (disjoint_initialSubmagma_fullSubmagma M) hxI hxF

/-- In any initial magma, $\mathfrak{I}(M) \cup \mathfrak{F}(M) = M$. -/
theorem IsInitial.initialSubmagma_union_fullSubmagma_eq_univ {M : Type*} [Add M]
    (h : IsInitial M) : (initialSubmagma M : Set M) ∪ (fullSubmagma M : Set M) = Set.univ := by
  rw [isInitial_def] at h; rw [h, AddSubsemigroup.coe_top, Set.univ_union]

/-- In any full magma, $\mathfrak{I}(M) \cup \mathfrak{F}(M) = M$. -/
theorem IsFull.initialSubmagma_union_fullSubmagma_eq_univ {M : Type*} [Add M]
    (h : IsFull M) : (initialSubmagma M : Set M) ∪ (fullSubmagma M : Set M) = Set.univ := by
  rw [h.fullSubmagma_eq_top, AddSubsemigroup.coe_top, Set.union_univ]

end AddMagma

/-- Every free additive magma has empty full part (`fullSubmagma (FreeAddMagma α) = ⊥`). -/
@[simp] theorem FreeAddMagma.fullSubmagma_eq_bot (α : Type*) :
    AddMagma.fullSubmagma (FreeAddMagma α) = ⊥ := (FreeAddMagma.isInitial α).fullSubmagma_eq_bot

/-- `PNatDiamondMagma` has empty initial part. -/
@[simp] theorem PNatDiamondMagma.initialSubmagma_eq_bot :
    AddMagma.initialSubmagma PNatDiamondMagma = ⊥ := PNatDiamondMagma.isFull.initialSubmagma_eq_bot

/-- `PNatDiamondMagma` equals its own full part. -/
@[simp] theorem PNatDiamondMagma.fullSubmagma_eq_top :
    AddMagma.fullSubmagma PNatDiamondMagma = ⊤ := PNatDiamondMagma.isFull.fullSubmagma_eq_top

/-- `SeqMagma X` has empty initial part. -/
@[simp] theorem SeqMagma.initialSubmagma_eq_bot (X : Type u) :
    AddMagma.initialSubmagma (SeqMagma X) = ⊥ := (SeqMagma.isFull X).initialSubmagma_eq_bot

/-- `SeqMagma X` equals its own full part. -/
@[simp] theorem SeqMagma.fullSubmagma_eq_top (X : Type u) :
    AddMagma.fullSubmagma (SeqMagma X) = ⊤ := (SeqMagma.isFull X).fullSubmagma_eq_top

/-- When `A` is nonempty, `SeqMagma (Option A)` contains a free submagma not contained in its
initial part (`⊥`), showing that $\mathfrak{I}(M)$ need not be the largest free submagma. -/
theorem SeqMagma.exists_isFree_not_le_initialSubmagma (A : Type u) [Nonempty A] :
    ∃ N : AddSubsemigroup (SeqMagma (Option A)),
      AddMagma.IsFree N ∧ ¬ N ≤ AddMagma.initialSubmagma (SeqMagma (Option A)) := by
  let N := AddSubsemigroup.closure (Set.range (singleSeq : A → SeqMagma (Option A)))
  refine ⟨N, (FreeAddMagma.isFree A).of_equiv (freeEquivClosure A), fun hle ↦ ?_⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  have hmem : singleSeq a ∈ AddMagma.initialSubmagma (SeqMagma (Option A)) :=
    hle (AddSubsemigroup.subset_closure ⟨a, rfl⟩)
  rw [SeqMagma.initialSubmagma_eq_bot] at hmem; exact hmem

namespace PlanarBinaryTree

/-- The initial part of `PlanarBinaryTree` coincides with `PlanarBinaryTree.finiteSubmagma`. -/
@[simp] theorem initialSubmagma_eq_finiteSubmagma :
    AddMagma.initialSubmagma PlanarBinaryTree = finiteSubmagma := by
  rw [AddMagma.initialSubmagma_def, indecSet_eq_singleton_oneVertex, closure_singleton_oneVertex]

private lemma leaves_eq_none_of_mem_isFull {N : AddSubsemigroup PlanarBinaryTree}
    (hN : AddMagma.IsFull N) (p : List Bool) : ∀ T ∈ N, T.leaves p = none := by
  induction p with
  | nil =>
    intro T hT
    obtain ⟨T₁, -, T₂, -, rfl⟩ := (AddMagma.isFull_subsemigroup_iff N).mp hN T hT
    exact LabelledPlanarTree.leaves_add_nil T₁ T₂
  | cons b q ih =>
    intro T hT
    obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := (AddMagma.isFull_subsemigroup_iff N).mp hN T hT
    cases b
    · simpa [LabelledPlanarTree.leaves_add_cons_false] using ih T₁ hT₁
    · simpa [LabelledPlanarTree.leaves_add_cons_true] using ih T₂ hT₂

/-- The largest full submagma of `PlanarBinaryTree` consists solely of `{fullInfiniteTree}`. -/
@[simp] theorem fullSubmagma_eq_singleton_fullInfiniteTree :
    (AddMagma.fullSubmagma PlanarBinaryTree : Set PlanarBinaryTree) =
      {LabelledPlanarTree.fullInfiniteTree} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro T hT
    rw [SetLike.mem_coe] at hT; rw [Set.mem_singleton_iff]
    exact LabelledPlanarTree.leaves_injective <| funext fun p ↦
      leaves_eq_none_of_mem_isFull (AddMagma.isFull_fullSubmagma PlanarBinaryTree) p T hT
  · let F : AddSubsemigroup PlanarBinaryTree :=
      { carrier := {LabelledPlanarTree.fullInfiniteTree}
        add_mem' := by
          rintro _ _ rfl rfl; exact LabelledPlanarTree.fullInfiniteTree_add_fullInfiniteTree }
    have hF : AddMagma.IsFull F := by
      rw [AddMagma.isFull_subsemigroup_iff]
      rintro _ rfl
      exact ⟨_, rfl, _, rfl, LabelledPlanarTree.fullInfiniteTree_add_fullInfiniteTree.symm⟩
    exact Set.singleton_subset_iff.mpr (AddMagma.mem_fullSubmagma_of_isFull hF rfl)

/-- The infinite tree `fullInfiniteTree + oneVertex` belongs to `infiniteSubmagma`. -/
theorem fullInfiniteTree_add_oneVertex_mem_infiniteSubmagma :
    LabelledPlanarTree.fullInfiniteTree + oneVertex ∈ infiniteSubmagma := by
  rw [mem_infiniteSubmagma_iff, LabelledPlanarTree.isFinite_add_iff]
  exact fun h ↦ LabelledPlanarTree.not_isFinite_fullInfiniteTree h.1

/-- `fullInfiniteTree + oneVertex` lies in neither `initialSubmagma` nor `fullSubmagma`. -/
theorem fullInfiniteTree_add_oneVertex_notMem_initial_union_full :
    LabelledPlanarTree.fullInfiniteTree + oneVertex ∉
      (AddMagma.initialSubmagma PlanarBinaryTree : Set PlanarBinaryTree) ∪
        (AddMagma.fullSubmagma PlanarBinaryTree : Set PlanarBinaryTree) := by
  rintro (hI | hF)
  · rw [SetLike.mem_coe, initialSubmagma_eq_finiteSubmagma, mem_finiteSubmagma_iff,
      LabelledPlanarTree.isFinite_add_iff] at hI
    exact LabelledPlanarTree.not_isFinite_fullInfiniteTree hI.1
  · rw [fullSubmagma_eq_singleton_fullInfiniteTree, Set.mem_singleton_iff] at hF
    have heq := hF.trans LabelledPlanarTree.fullInfiniteTree_add_fullInfiniteTree.symm
    have h1 := (IsEquidecAddMagma.right heq : oneVertex = LabelledPlanarTree.fullInfiniteTree)
    rw [oneVertex_def] at h1
    exact LabelledPlanarTree.not_isFinite_fullInfiniteTree
      (h1 ▸ LabelledPlanarTree.isFinite_leaf ())

/-- `fullSubmagma PlanarBinaryTree` is strictly smaller than `infiniteSubmagma`. -/
theorem fullSubmagma_ne_infiniteSubmagma :
    AddMagma.fullSubmagma PlanarBinaryTree ≠ infiniteSubmagma := fun h ↦
  fullInfiniteTree_add_oneVertex_notMem_initial_union_full <|
    Or.inr (h ▸ fullInfiniteTree_add_oneVertex_mem_infiniteSubmagma)

/-- `PlanarBinaryTree` fails to split as $\mathfrak{I}(\mathbf{Tree}) \cup
\mathfrak{F}(\mathbf{Tree})$. -/
theorem initialSubmagma_union_fullSubmagma_ne_univ :
    (AddMagma.initialSubmagma PlanarBinaryTree : Set PlanarBinaryTree) ∪
      (AddMagma.fullSubmagma PlanarBinaryTree : Set PlanarBinaryTree) ≠ Set.univ := fun h ↦
  fullInfiniteTree_add_oneVertex_notMem_initial_union_full (h.symm ▸ trivial)

end PlanarBinaryTree

namespace BinaryLanguage

private lemma word_notMem_of_mem_isFull {N : AddSubsemigroup BinaryLanguage}
    (hN : AddMagma.IsFull N) (w : List Bool) : ∀ L ∈ N, w ∉ L.toLanguage := by
  induction w with
  | nil =>
    intro L hL
    obtain ⟨L₁, -, L₂, -, rfl⟩ := (AddMagma.isFull_subsemigroup_iff N).mp hN L hL
    exact nil_notMem_toLanguage_add L₁ L₂
  | cons b u ih =>
    intro L hL
    obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := (AddMagma.isFull_subsemigroup_iff N).mp hN L hL
    cases b
    · simpa [cons_false_mem_toLanguage_add] using ih L₁ hL₁
    · simpa [cons_true_mem_toLanguage_add] using ih L₂ hL₂

/-- The largest full submagma of `BinaryLanguage` consists solely of `{BinaryLanguage.empty}`. -/
@[simp] theorem fullSubmagma_eq_singleton_empty :
    (AddMagma.fullSubmagma BinaryLanguage : Set BinaryLanguage) = {empty} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro L hL
    rw [SetLike.mem_coe] at hL; rw [Set.mem_singleton_iff]; ext w
    have hnw := word_notMem_of_mem_isFull (AddMagma.isFull_fullSubmagma BinaryLanguage) w L hL
    simp [hnw]
  · let F : AddSubsemigroup BinaryLanguage :=
      { carrier := {empty}, add_mem' := by rintro _ _ rfl rfl; exact empty_add_empty }
    have hF : AddMagma.IsFull F := by
      rw [AddMagma.isFull_subsemigroup_iff]; rintro _ rfl
      exact ⟨_, rfl, _, rfl, empty_add_empty.symm⟩
    exact Set.singleton_subset_iff.mpr (AddMagma.mem_fullSubmagma_of_isFull hF rfl)

/-- The language `empty + 1` (`{ [true] }`) lies in neither `initialSubmagma BinaryLanguage` nor
`fullSubmagma BinaryLanguage`. -/
theorem empty_add_one_notMem_initial_union_full :
    empty + (1 : BinaryLanguage) ∉
      (AddMagma.initialSubmagma BinaryLanguage : Set BinaryLanguage) ∪
        (AddMagma.fullSubmagma BinaryLanguage : Set BinaryLanguage) := by
  rintro (hI | hF)
  · have heI : empty ∈ AddMagma.initialSubmagma BinaryLanguage :=
      (AddMagma.isClosed_initialSubmagma BinaryLanguage).left hI
    have heF : empty ∈ AddMagma.fullSubmagma BinaryLanguage := by
      rw [← SetLike.mem_coe, fullSubmagma_eq_singleton_empty]; rfl
    exact Set.disjoint_left.mp
      (AddMagma.disjoint_initialSubmagma_fullSubmagma BinaryLanguage) heI heF
  · rw [fullSubmagma_eq_singleton_empty, Set.mem_singleton_iff] at hF
    have h1 : (1 : BinaryLanguage) = empty :=
      IsEquidecAddMagma.right (hF.trans empty_add_empty.symm)
    have hnil : [] ∈ (empty : BinaryLanguage).toLanguage :=
      h1 ▸ (by rw [toLanguage_one, Language.mem_one])
    exact Language.notMem_zero [] hnil

/-- `BinaryLanguage` fails to split as $\mathfrak{I}(\mathbf{Lan}) \cup
\mathfrak{F}(\mathbf{Lan})$. -/
theorem initialSubmagma_union_fullSubmagma_ne_univ :
    (AddMagma.initialSubmagma BinaryLanguage : Set BinaryLanguage) ∪
      (AddMagma.fullSubmagma BinaryLanguage : Set BinaryLanguage) ≠ Set.univ := fun h ↦
  empty_add_one_notMem_initial_union_full (h.symm ▸ trivial)

/-- The set of first symbols `First(L)` of words in `L` (`none` for `[]`, `some b` for `b :: _`).
-/
def firstSet (L : BinaryLanguage) : Set (Option Bool) := List.head? '' L.toLanguage

lemma firstSet_def (L : BinaryLanguage) : firstSet L = List.head? '' L.toLanguage := by rfl

@[simp, grind =] theorem mem_firstSet {L : BinaryLanguage} {o : Option Bool} :
    o ∈ firstSet L ↔ ∃ w ∈ L.toLanguage, w.head? = o := by rfl

/-- The empty language has `firstSet empty = ∅`. -/
@[simp] theorem firstSet_empty : firstSet empty = ∅ := by
  ext o; simp [mem_firstSet, Language.notMem_zero]

/-- `1 + empty` has `firstSet (1 + empty) = {some false}`. -/
@[simp] theorem firstSet_one_add_empty :
    firstSet ((1 : BinaryLanguage) + empty) = {some false} := by
  ext o; rw [mem_firstSet, Set.mem_singleton_iff]; constructor
  · rintro ⟨_ | ⟨_ | _, u⟩, hw, rfl⟩
    · exact (nil_notMem_toLanguage_add _ _ hw).elim
    · rfl
    · exact (Language.notMem_zero u ((cons_true_mem_toLanguage_add 1 empty u).mp hw)).elim
  · rintro rfl
    exact ⟨[false], (cons_false_mem_toLanguage_add 1 empty []).mpr
      (by rw [toLanguage_one, Language.mem_one]), rfl⟩

/-- `range (· + ·)` on `BinaryLanguage` does not coincide with `{L | firstSet L = Set.range some}`,
witnessed by both `empty` and `1 + empty`. -/
theorem range_add_ne_setOf_firstSet_eq_sigma :
    Set.range (fun p : BinaryLanguage × BinaryLanguage ↦ p.1 + p.2) ≠
      {L : BinaryLanguage | firstSet L = Set.range some} := by
  intro heq
  have h1 : (1 : BinaryLanguage) + empty ∈
      Set.range (fun p : BinaryLanguage × BinaryLanguage ↦ p.1 + p.2) := ⟨(1, empty), rfl⟩
  rw [heq, Set.mem_ofPred_eq, firstSet_one_add_empty] at h1
  have htrue : some true ∈ ({some false} : Set (Option Bool)) := h1 ▸ ⟨true, rfl⟩
  simp at htrue

private lemma mem_or_isDecomposable_of_mem_closure_one_union_range_add
    {L : BinaryLanguage}
    (hL : L ∈ AddSubsemigroup.closure
      ({(1 : BinaryLanguage)} ∪
        Set.range (fun p : BinaryLanguage × BinaryLanguage ↦ p.1 + p.2))) :
    L = 1 ∨ AddMagma.IsDecomposable L := by
  induction hL using AddSubsemigroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨⟨a, b⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (AddMagma.isDecomposable_add a b)
  | add x y _ _ _ _ => exact Or.inr (AddMagma.isDecomposable_add x y)

private lemma L0_notMem_closure_one_union_range_add :
    let L₀ : BinaryLanguage := ⟨({[], [false]} : Set (List Bool))⟩
    L₀ ∈ AddMagma.initialSubmagma BinaryLanguage ∧
      L₀ ∉ AddSubsemigroup.closure
        ({(1 : BinaryLanguage)} ∪
          Set.range (fun p : BinaryLanguage × BinaryLanguage ↦ p.1 + p.2)) := by
  let L₀ : BinaryLanguage := ⟨({[], [false]} : Set (List Bool))⟩
  have hnil : [] ∈ L₀.toLanguage := by change [] ∈ ({[], [false]} : Set (List Bool)); simp
  have hfalse : [false] ∈ L₀.toLanguage := by
    change [false] ∈ ({[], [false]} : Set (List Bool)); simp
  refine ⟨AddMagma.subset_initialSubmagma _ ((isIndecomposable_iff_nil_mem L₀).mpr hnil), ?_⟩
  intro hC
  rcases mem_or_isDecomposable_of_mem_closure_one_union_range_add hC with h1 | hdec
  · have hmem : [false] ∈ (1 : BinaryLanguage).toLanguage := h1 ▸ hfalse
    rw [toLanguage_one, Language.mem_one] at hmem; cases hmem
  · exact (isDecomposable_iff_nil_notMem L₀).mp hdec hnil

/-- `initialSubmagma BinaryLanguage` does not equal the submagma generated by `{1}` and
decomposable languages, witnessed by `{[], [false]}`. -/
theorem initialSubmagma_ne_closure_one_union_range_add :
    AddMagma.initialSubmagma BinaryLanguage ≠
      AddSubsemigroup.closure
        ({(1 : BinaryLanguage)} ∪
          Set.range (fun p : BinaryLanguage × BinaryLanguage ↦ p.1 + p.2)) := fun heq ↦
  L0_notMem_closure_one_union_range_add.2 (heq ▸ L0_notMem_closure_one_union_range_add.1)

/-- `initialSubmagma BinaryLanguage` does not equal `closure {1} ⊔ closure (α Lan ∪ β Lan)`. -/
theorem initialSubmagma_ne_closure_one_sup_prefixed :
    AddMagma.initialSubmagma BinaryLanguage ≠
      AddSubsemigroup.closure {(1 : BinaryLanguage)} ⊔
        AddSubsemigroup.closure
          (Set.range (fun L : BinaryLanguage ↦ L + empty) ∪
            Set.range (fun L : BinaryLanguage ↦ empty + L)) := by
  intro heq
  have hle :
      AddSubsemigroup.closure {(1 : BinaryLanguage)} ⊔
        AddSubsemigroup.closure
          (Set.range (fun L : BinaryLanguage ↦ L + empty) ∪
            Set.range (fun L : BinaryLanguage ↦ empty + L)) ≤
      AddSubsemigroup.closure
        ({(1 : BinaryLanguage)} ∪
          Set.range (fun p : BinaryLanguage × BinaryLanguage ↦ p.1 + p.2)) := by
    refine sup_le (AddSubsemigroup.closure_mono Set.subset_union_left)
      (AddSubsemigroup.closure_mono ?_)
    rintro _ (⟨L, rfl⟩ | ⟨L, rfl⟩)
    · exact Or.inr ⟨(L, empty), rfl⟩
    · exact Or.inr ⟨(empty, L), rfl⟩
  exact L0_notMem_closure_one_union_range_add.2
    (hle (heq ▸ L0_notMem_closure_one_union_range_add.1))

/-- Example 4.2 (`equi.tex:398`): the submagma `nonemptyFiniteSubmagma` of nonempty finite
binary languages is graded (by `cardGradation`), hence free as an additive magma. -/
theorem isFree_nonemptyFiniteSubmagma : AddMagma.IsFree nonemptyFiniteSubmagma :=
  (AddMagma.isFree_iff_isEquidec_and_isGraded _).mpr ⟨inferInstance, ⟨cardGradation⟩⟩

end BinaryLanguage

/-- Not every equidecomposable magma splits as the union of its initial and full parts. -/
theorem AddMagma.not_forall_initialSubmagma_union_fullSubmagma_eq_univ :
    ¬ ∀ (M : Type) [Add M] [IsEquidecAddMagma M],
      (initialSubmagma M : Set M) ∪ (fullSubmagma M : Set M) = Set.univ := fun H ↦
  BinaryLanguage.initialSubmagma_union_fullSubmagma_ne_univ (H BinaryLanguage)

/-! #### Standing-hypothesis non-vacuity of the initial-full split -/

/-- Non-vacuity of the split on the trivial equidecomposable magma `PUnit`. -/
theorem AddMagma.punit_initialSubmagma_union_fullSubmagma_eq_univ :
    (initialSubmagma PUnit : Set PUnit) ∪ (fullSubmagma PUnit : Set PUnit) = Set.univ :=
  punit_isFull.initialSubmagma_union_fullSubmagma_eq_univ

/-- Non-vacuity of the split on free magmas `FreeAddMagma α`. -/
theorem FreeAddMagma.initialSubmagma_union_fullSubmagma_eq_univ (α : Type*) :
    (AddMagma.initialSubmagma (FreeAddMagma α) : Set (FreeAddMagma α)) ∪
      (AddMagma.fullSubmagma (FreeAddMagma α) : Set (FreeAddMagma α)) = Set.univ :=
  (FreeAddMagma.isInitial α).initialSubmagma_union_fullSubmagma_eq_univ

/-- Non-vacuity of the split on `PNatDiamondMagma`. -/
theorem PNatDiamondMagma.initialSubmagma_union_fullSubmagma_eq_univ :
    (AddMagma.initialSubmagma PNatDiamondMagma : Set PNatDiamondMagma) ∪
      (AddMagma.fullSubmagma PNatDiamondMagma : Set PNatDiamondMagma) = Set.univ :=
  PNatDiamondMagma.isFull.initialSubmagma_union_fullSubmagma_eq_univ

/-- Non-vacuity of the split on `SeqMagma X`. -/
theorem SeqMagma.initialSubmagma_union_fullSubmagma_eq_univ (X : Type u) :
    (AddMagma.initialSubmagma (SeqMagma X) : Set (SeqMagma X)) ∪
      (AddMagma.fullSubmagma (SeqMagma X) : Set (SeqMagma X)) = Set.univ :=
  (SeqMagma.isFull X).initialSubmagma_union_fullSubmagma_eq_univ

end Papers.arxiv_2407_17698
