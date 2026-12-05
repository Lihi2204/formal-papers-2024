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

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Notation, Free Magmas, Polynomials, and Equidecomposable Magmas

Formalization under standard Lean axioms of Sections 2.1–2.4 (*Notation and preliminaries on
magmas*: decomposability, iterated sum generation, free magmas, cyclic free magma notation, and
magma polynomials) and Definition 3.1 (*Equidecomposable magmas*) of Carles Cardó,
*Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`
(`equi.tex`).

An additive magma (possibly empty) is modeled by `(M : Type*) [Add M]`, the trivial one-element
magma $\mathcal{I} = \{0\}$ by `PUnit`, submagmas by `AddSubsemigroup M`, free magmas
$\mathbb{M}_A$ by `FreeAddMagma A`, and positive integers $\mathbb{N} = \{1, 2, 3, \dots\}$ by
`ℕ+`.

## Main declarations

- **Equidecomposable magmas**:
  `IsEquidecAddMagma`, `IsEquidecAddMagma.left`, `IsEquidecAddMagma.right`, `add_inj_iff`,
  `isEquidecAddMagma_iff_injective`, `Function.Injective.isEquidecAddMagma`,
  `AddEquiv.isEquidecAddMagma`, `FreeAddMagma.instIsEquidecAddMagma`.
- **Constructor injectivity, disjointness, and length bounds on `FreeAddMagma`**:
  `FreeAddMagma.of_injective`, `FreeAddMagma.of_inj`, `FreeAddMagma.of_ne_add`,
  `FreeAddMagma.add_ne_of`, `FreeAddMagma.add_eq_add_iff`, `FreeAddMagma.length_left_lt`,
  `FreeAddMagma.length_right_lt`, `FreeAddMagma.length_eq_one_iff`,
  `FreeAddMagma.one_lt_length_iff`.
- **Decomposability and indecomposable elements**:
  `AddMagma.IsDecomposable`, `AddMagma.IsIndecomposable`, `AddMagma.indecSet`.
- **Iterated sum levels $\langle\!\langle X \rangle\!\rangle$ and submagma generation**:
  `AddMagma.genLevel`, `AddMagma.iteratedGen`, `AddMagma.closure_coe_eq_iteratedGen`,
  `AddMagma.sup_eq_closure_union`.
- **Free magmas, positive length $\ell : \mathbb{M}_A \to \mathbb{N}_+$, and cyclic free magma**:
  `AddMagma.IsFree`, `AddMagma.isFree_iff_exists_universal`, `FreeAddMagma.pnatLength`,
  `FreeAddMagma.pnatLength_surjective`, `FreeAddMagma.indecSet_eq_range_of`,
  `FreeAddMagma.closure_range_of`, `CyclicFreeAddMagma`, `CyclicFreeAddMagma.gen`,
  `CyclicFreeAddMagma.two`, `CyclicFreeAddMagma.leftComb`, `CyclicFreeAddMagma.rightComb`.
- **Polynomials over a magma**:
  `FreeAddMagma.varSet`, `FreeAddMagma.IsFullVarTerm`, `FreeAddMagma.eval`,
  `FreeAddMagma.eval_congr`, `FreeAddMagma.eval_map`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`):
- Section 2 (`\label{Preliminaries}`, lines 165–220):
  - Decomposable and indecomposable elements, trivial magma $\mathcal{I}$ (lines 168–170):
    `AddMagma.IsDecomposable`, `AddMagma.IsIndecomposable`, `AddMagma.indecSet`,
    `AddMagma.indecSet_subsingleton`.
  - Definition 2.1 & Lemma 2.2 (`\label{GeneratorSets}`, lines 175–191):
    `AddMagma.genLevel`, `AddMagma.iteratedGen`, `AddMagma.closure_coe_eq_iteratedGen`,
    `AddMagma.sup_eq_closure_union`.
  - Definition 2.3 & Remark 2.4 (`\label{DefFreeMag}`, lines 193–202):
    `AddMagma.IsFree`, `AddMagma.isFree_iff_exists_universal`, `FreeAddMagma.pnatLength`,
    `FreeAddMagma.pnatLength_surjective`, `FreeAddMagma.indecSet_eq_range_of`,
    `FreeAddMagma.closure_range_of`.
  - Notation 2.5 (`\label{NotationCardo}`, lines 204–211):
    `CyclicFreeAddMagma`, `CyclicFreeAddMagma.gen`, `CyclicFreeAddMagma.two`,
    `CyclicFreeAddMagma.leftComb`, `CyclicFreeAddMagma.rightComb`.
  - Definition 2.6 (lines 213–220):
    `FreeAddMagma.varSet`, `FreeAddMagma.IsFullVarTerm`, `FreeAddMagma.eval`,
    `FreeAddMagma.eval_congr`.
- Section 3 (`\label{EquidecMagmas}`, lines 251–264):
  - Definition 3.1 & Example 3.2 (lines 255–264):
    `IsEquidecAddMagma`, `isEquidecAddMagma_iff_injective`, `instIsEquidecAddMagmaOfSubsingleton`,
    `FreeAddMagma.instIsEquidecAddMagma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17698

universe u

/-! ### 1. Equidecomposable Magmas and `FreeAddMagma` Structure -/

/-- An additive magma `M` is equidecomposable (`equidec`) if the addition operation
`+ : M × M → M` is injective, so that `x + y = x' + y'` implies `x = x'` and `y = y'`. -/
class IsEquidecAddMagma (M : Type*) [Add M] : Prop where
  /-- Equality of two sums forces equality of both left and right summands. -/
  eq_of_add_eq_add : ∀ {x y x' y' : M}, x + y = x' + y' → x = x' ∧ y = y'

section Equidec

variable {M N : Type*} [Add M] [Add N]

variable (M) in
lemma isEquidecAddMagma_def :
    IsEquidecAddMagma M ↔ ∀ ⦃x y x' y' : M⦄, x + y = x' + y' → x = x' ∧ y = y' :=
  ⟨fun h _ _ _ _ hxy ↦ h.eq_of_add_eq_add hxy, fun h ↦ ⟨fun hxy ↦ h hxy⟩⟩

/-- Left cancellation of decomposition in an equidecomposable magma. -/
theorem IsEquidecAddMagma.left [IsEquidecAddMagma M] {x y x' y' : M}
    (h : x + y = x' + y') : x = x' := (IsEquidecAddMagma.eq_of_add_eq_add h).1

/-- Right cancellation of decomposition in an equidecomposable magma. -/
theorem IsEquidecAddMagma.right [IsEquidecAddMagma M] {x y x' y' : M}
    (h : x + y = x' + y') : y = y' := (IsEquidecAddMagma.eq_of_add_eq_add h).2

/-- In an equidecomposable magma, two sums are equal iff their left and right summands match. -/
theorem add_inj_iff [IsEquidecAddMagma M] {x y x' y' : M} :
    x + y = x' + y' ↔ x = x' ∧ y = y' :=
  ⟨IsEquidecAddMagma.eq_of_add_eq_add, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

attribute [scoped simp, scoped grind =] add_inj_iff

variable (M) in
/-- An additive magma `M` is equidecomposable iff `(x, y) ↦ x + y` is injective on `M × M`. -/
theorem isEquidecAddMagma_iff_injective :
    IsEquidecAddMagma M ↔ Function.Injective (fun p : M × M ↦ p.1 + p.2) := by
  rw [isEquidecAddMagma_def]
  refine ⟨fun h ⟨x, y⟩ ⟨x', y'⟩ hxy ↦ ?_, fun h x y x' y' hxy ↦ Prod.mk.inj (h hxy)⟩
  obtain ⟨rfl, rfl⟩ := h hxy
  rfl

/-- Pullback of `IsEquidecAddMagma` along an injective additive homomorphism `f : M →ₙ+ N`. -/
theorem Function.Injective.isEquidecAddMagma [IsEquidecAddMagma N] {f : M →ₙ+ N}
    (hf : Function.Injective f) : IsEquidecAddMagma M where
  eq_of_add_eq_add {x y x' y'} h := by
    have hN : f x + f y = f x' + f y' := by rw [← map_add, h, map_add]
    obtain ⟨hx, hy⟩ := IsEquidecAddMagma.eq_of_add_eq_add hN
    exact ⟨hf hx, hf hy⟩

/-- Transfer of `IsEquidecAddMagma` across an additive equivalence `e : M ≃+ N`. -/
theorem AddEquiv.isEquidecAddMagma [IsEquidecAddMagma N] (e : M ≃+ N) :
    IsEquidecAddMagma M :=
  Function.Injective.isEquidecAddMagma (f := e.toAddHom) e.injective

/-- Invariance of `IsEquidecAddMagma` under additive isomorphism. -/
theorem AddEquiv.isEquidecAddMagma_iff (e : M ≃+ N) :
    IsEquidecAddMagma M ↔ IsEquidecAddMagma N :=
  ⟨fun _ ↦ AddEquiv.isEquidecAddMagma e.symm, fun _ ↦ AddEquiv.isEquidecAddMagma e⟩

variable (M) in
/-- Every subsingleton additive magma (including the empty magma and the trivial magma `PUnit`)
is equidecomposable. -/
instance instIsEquidecAddMagmaOfSubsingleton [Subsingleton M] :
    IsEquidecAddMagma M where
  eq_of_add_eq_add _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Every submagma of an equidecomposable magma is equidecomposable. -/
instance AddSubsemigroup.instIsEquidecAddMagma [IsEquidecAddMagma M] (S : AddSubsemigroup M) :
    IsEquidecAddMagma S where
  eq_of_add_eq_add h := by
    obtain ⟨hx, hy⟩ := IsEquidecAddMagma.eq_of_add_eq_add (congrArg Subtype.val h)
    exact ⟨Subtype.ext hx, Subtype.ext hy⟩

/-- A direct product of two equidecomposable magmas is equidecomposable. -/
instance Prod.instIsEquidecAddMagma [IsEquidecAddMagma M] [IsEquidecAddMagma N] :
    IsEquidecAddMagma (M × N) where
  eq_of_add_eq_add h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨hx1, hy1⟩ := IsEquidecAddMagma.eq_of_add_eq_add h1
    obtain ⟨hx2, hy2⟩ := IsEquidecAddMagma.eq_of_add_eq_add h2
    exact ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩

end Equidec

namespace FreeAddMagma

open _root_.FreeAddMagma

section Constructors

variable {α : Type*}

private def isLeaf : FreeAddMagma α → Bool
  | of _ => true
  | _ + _ => false

private def unOf (d : α) : FreeAddMagma α → α
  | of a => a
  | _ + _ => d

private def leftChild (d : FreeAddMagma α) : FreeAddMagma α → FreeAddMagma α
  | of _ => d
  | x + _ => x

private def rightChild (d : FreeAddMagma α) : FreeAddMagma α → FreeAddMagma α
  | of _ => d
  | _ + y => y

/-- The canonical generator inclusion `FreeAddMagma.of : α → FreeAddMagma α` is injective. -/
theorem of_injective : Function.Injective (@of α) :=
  fun a _ h ↦ congrArg (unOf a) h

/-- Equality of generators in `FreeAddMagma α`. -/
theorem of_inj {a b : α} : of a = of b ↔ a = b := of_injective.eq_iff

/-- A generator `of a` in `FreeAddMagma α` is never a sum `x + y`. -/
theorem of_ne_add (a : α) (x y : FreeAddMagma α) : of a ≠ x + y :=
  fun h ↦ Bool.noConfusion (congrArg isLeaf h)

/-- A sum `x + y` in `FreeAddMagma α` is never a generator `of a`. -/
theorem add_ne_of (x y : FreeAddMagma α) (a : α) : x + y ≠ of a :=
  (of_ne_add a x y).symm

variable (α) in
/-- Free additive magmas are equidecomposable. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma (FreeAddMagma α) where
  eq_of_add_eq_add {x y _ _} h := ⟨congrArg (leftChild x) h, congrArg (rightChild y) h⟩

/-- Two sums in `FreeAddMagma α` are equal iff both summands are equal. -/
theorem add_eq_add_iff {x₁ y₁ x₂ y₂ : FreeAddMagma α} :
    x₁ + y₁ = x₂ + y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := add_inj_iff

/-- In a free additive magma, the length of the left summand is strictly less than the length of
the sum. -/
theorem length_left_lt (x y : FreeAddMagma α) : x.length < (x + y).length := by
  simpa using y.length_pos

/-- In a free additive magma, the length of the right summand is strictly less than the length of
the sum. -/
theorem length_right_lt (x y : FreeAddMagma α) : y.length < (x + y).length := by
  simpa [Nat.add_comm] using x.length_pos

/-- An element of `FreeAddMagma α` has length `1` iff it is a generator `of a`. -/
theorem length_eq_one_iff {x : FreeAddMagma α} : x.length = 1 ↔ ∃ a : α, x = of a := by
  induction x with
  | ih1 a => simp
  | ih2 y z _ _ =>
    have hy := y.length_pos
    have hz := z.length_pos
    simp only [length, add_ne_of, exists_false, iff_false]
    omega

/-- An element of `FreeAddMagma α` has length strictly greater than `1` iff it is a sum `y + z`. -/
theorem one_lt_length_iff {x : FreeAddMagma α} :
    1 < x.length ↔ ∃ y z : FreeAddMagma α, x = y + z := by
  induction x with
  | ih1 a => simp
  | ih2 y z _ _ =>
    refine ⟨fun _ ↦ ⟨y, z, rfl⟩, fun _ ↦ ?_⟩
    have hy := y.length_pos
    have hz := z.length_pos
    simp only [length]
    omega

end Constructors

end FreeAddMagma

attribute [scoped simp, scoped grind =] FreeAddMagma.of_inj FreeAddMagma.add_eq_add_iff
attribute [scoped simp] FreeAddMagma.of_ne_add FreeAddMagma.add_ne_of

/-- When `α` is empty, `FreeAddMagma α` is empty. -/
scoped instance instIsEmptyFreeAddMagma {α : Type*} [IsEmpty α] : IsEmpty (FreeAddMagma α) :=
  ⟨fun x ↦ _root_.FreeAddMagma.recOnAdd x isEmptyElim fun _ _ hx _ ↦ hx⟩

/-! ### 2. Decomposability and Indecomposable Elements -/

namespace AddMagma

section Indecomposable

variable {M N : Type*} [Add M] [Add N]

/-- An element `z` of an additive magma `M` is decomposable if `z = x + y` for some `x, y : M`. -/
def IsDecomposable (z : M) : Prop := ∃ x y : M, z = x + y

lemma isDecomposable_def (z : M) : IsDecomposable z ↔ ∃ x y : M, z = x + y := Iff.rfl

@[simp]
theorem isDecomposable_add (x y : M) : IsDecomposable (x + y) := ⟨x, y, rfl⟩

/-- Additive homomorphisms preserve decomposable elements. -/
theorem IsDecomposable.map {z : M} (hz : IsDecomposable z) (f : M →ₙ+ N) :
    IsDecomposable (f z) := by
  obtain ⟨x, y, rfl⟩ := hz
  exact ⟨f x, f y, map_add f x y⟩

/-- An element `z` of an additive magma `M` is indecomposable if it cannot be written as `x + y`. -/
def IsIndecomposable (z : M) : Prop := ¬ IsDecomposable z

lemma isIndecomposable_def (z : M) : IsIndecomposable z ↔ ¬ IsDecomposable z := Iff.rfl

theorem isIndecomposable_iff {z : M} : IsIndecomposable z ↔ ∀ x y : M, z ≠ x + y := by
  simp [isIndecomposable_def, isDecomposable_def]

@[simp]
theorem not_isIndecomposable_add (x y : M) : ¬ IsIndecomposable (x + y) :=
  fun h ↦ h (isDecomposable_add x y)

variable (M) in
/-- The set $M \setminus (M + M)$ of indecomposable elements of an additive magma `M`. -/
def indecSet : Set M := {z : M | IsIndecomposable z}

variable (M) in
lemma indecSet_def : indecSet M = {z : M | IsIndecomposable z} := rfl

@[simp, grind =]
theorem mem_indecSet {z : M} : z ∈ indecSet M ↔ IsIndecomposable z := Iff.rfl

variable (M) in
/-- The complement of `indecSet M` is the set of decomposable elements of `M`. -/
theorem compl_indecSet : (indecSet M)ᶜ = {z : M | IsDecomposable z} := by
  ext z; simp [isIndecomposable_def]

variable (M) in
/-- The complement of `indecSet M` equals the image of `+ : M × M → M`. -/
theorem compl_indecSet_eq_range_add :
    (indecSet M)ᶜ = Set.range (fun p : M × M ↦ p.1 + p.2) := by
  ext z; simp [compl_indecSet, isDecomposable_def, eq_comm]

variable (M) in
/-- Every subsingleton magma (both the empty magma and the trivial magma `PUnit`) has no
indecomposable elements. -/
@[simp]
theorem indecSet_subsingleton [Subsingleton M] : indecSet M = ∅ := by
  ext z
  simp only [mem_indecSet, isIndecomposable_iff, Set.mem_empty_iff_false, iff_false, not_forall,
    Decidable.not_not]
  exact ⟨z, z, Subsingleton.elim _ _⟩

end Indecomposable

end AddMagma

section AddEquivIndecomposable

variable {M N : Type*} [Add M] [Add N]

@[simp, grind =]
theorem AddEquiv.isDecomposable_iff (e : M ≃+ N) {z : M} :
    AddMagma.IsDecomposable (e z) ↔ AddMagma.IsDecomposable z :=
  ⟨fun h ↦ by simpa using h.map e.symm.toAddHom, fun h ↦ h.map e.toAddHom⟩

@[simp, grind =]
theorem AddEquiv.isIndecomposable_iff (e : M ≃+ N) {z : M} :
    AddMagma.IsIndecomposable (e z) ↔ AddMagma.IsIndecomposable z := by
  simp [AddMagma.isIndecomposable_def]

end AddEquivIndecomposable

/-! ### 3. Iterated Sum Levels $\langle\!\langle X \rangle\!\rangle$ and Submagma Closure -/

namespace AddMagma

section IteratedGen

variable {M : Type*} [Add M]

/-- The `k`-th iterated sum level $X_k$ of a subset `X ⊆ M` for `k : ℕ+`, defined recursively by
$X_1 = X$ and $X_k = \bigcup_{i + j = k} (X_i + X_j)$ for $k > 1$. -/
def genLevel (X : Set M) (k : ℕ+) : Set M :=
  if _ : k = 1 then
    X
  else
    {z : M | ∃ (i j : ℕ+) (_ : i + j = k),
      ∃ x ∈ genLevel X i, ∃ y ∈ genLevel X j, z = x + y}
termination_by k.1
decreasing_by
  · rename_i h_eq; subst h_eq; exact PNat.lt_add_right i j
  · rename_i h_eq; subst h_eq; exact PNat.lt_add_left j i

/-- Unfolding formula for `AddMagma.genLevel`. -/
theorem genLevel_def (X : Set M) (k : ℕ+) :
    genLevel X k = if k = 1 then X else
      {z : M | ∃ i j : ℕ+, i + j = k ∧ ∃ x ∈ genLevel X i, ∃ y ∈ genLevel X j, z = x + y} := by
  rw [genLevel]
  split_ifs
  · rfl
  · ext z
    simp

@[simp, grind =]
theorem genLevel_one (X : Set M) : genLevel X 1 = X := by
  rw [genLevel_def]; simp

/-- Recursive formula for `genLevel X k` when `1 < k`. -/
theorem genLevel_of_one_lt (X : Set M) {k : ℕ+} (hk : 1 < k) :
    genLevel X k =
      {z : M | ∃ i j : ℕ+, i + j = k ∧ ∃ x ∈ genLevel X i, ∃ y ∈ genLevel X j, z = x + y} := by
  rw [genLevel_def]; simp [hk.ne']

/-- Adding an element of level `i` and an element of level `j` produces an element of level
`i + j`. -/
theorem add_mem_genLevel {X : Set M} {i j : ℕ+} {x y : M}
    (hx : x ∈ genLevel X i) (hy : y ∈ genLevel X j) :
    x + y ∈ genLevel X (i + j) := by
  have hk : 1 < i + j := (one_le : 1 ≤ i).trans_lt (PNat.lt_add_right i j)
  rw [genLevel_of_one_lt X hk]
  exact ⟨i, j, rfl, x, hx, y, hy, rfl⟩

/-- `genLevel` is monotone with respect to set inclusion. -/
theorem genLevel_mono {X Y : Set M} (hXY : X ⊆ Y) (k : ℕ+) :
    genLevel X k ⊆ genLevel Y k := by
  induction k using PNat.strongInductionOn with
  | _ k ih =>
    rcases eq_or_lt_of_le (one_le : 1 ≤ k) with h1 | hk
    · subst h1; simpa using hXY
    · rw [genLevel_of_one_lt X hk, genLevel_of_one_lt Y hk]
      rintro z ⟨i, j, rfl, x, hx, y, hy, rfl⟩
      exact ⟨i, j, rfl, x, ih i (PNat.lt_add_right i j) hx, y, ih j (PNat.lt_add_left j i) hy, rfl⟩

@[simp]
theorem genLevel_empty (k : ℕ+) : genLevel (∅ : Set M) k = ∅ := by
  induction k using PNat.strongInductionOn with
  | _ k ih =>
    rcases eq_or_lt_of_le (one_le : 1 ≤ k) with h1 | hk
    · subst h1; simp
    · rw [genLevel_of_one_lt _ hk]
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro i j rfl x hx
      rw [ih i (PNat.lt_add_right i j)] at hx
      exact hx.elim

/-- The union $\langle\!\langle X \rangle\!\rangle = \bigcup_{k \ge 1} X_k$ of all iterated sum
levels of `X`. -/
def iteratedGen (X : Set M) : Set M := ⋃ k : ℕ+, genLevel X k

lemma iteratedGen_def (X : Set M) : iteratedGen X = ⋃ k : ℕ+, genLevel X k := rfl

@[simp, grind =] theorem mem_iteratedGen {X : Set M} {z : M} :
    z ∈ iteratedGen X ↔ ∃ k : ℕ+, z ∈ genLevel X k := Set.mem_iUnion

/-- Every subset `X` is contained in `iteratedGen X` via level `1`. -/
theorem subset_iteratedGen (X : Set M) : X ⊆ iteratedGen X :=
  fun _ hz ↦ mem_iteratedGen.mpr ⟨1, by simpa using hz⟩

/-- `iteratedGen X` is closed under magma addition. -/
theorem add_mem_iteratedGen {X : Set M} {x y : M}
    (hx : x ∈ iteratedGen X) (hy : y ∈ iteratedGen X) : x + y ∈ iteratedGen X := by
  obtain ⟨i, hi⟩ := mem_iteratedGen.mp hx
  obtain ⟨j, hj⟩ := mem_iteratedGen.mp hy
  exact mem_iteratedGen.mpr ⟨i + j, add_mem_genLevel hi hj⟩

variable (M) in
@[simp] theorem iteratedGen_empty : iteratedGen (∅ : Set M) = ∅ := by
  simp [iteratedGen_def]

private lemma genLevel_subset_closure (X : Set M) (k : ℕ+) :
    genLevel X k ⊆ AddSubsemigroup.closure X := by
  induction k using PNat.strongInductionOn with
  | _ k ih =>
    rcases eq_or_lt_of_le (one_le : 1 ≤ k) with h1 | hk
    · subst h1; simp
    · rw [genLevel_of_one_lt X hk]
      rintro z ⟨i, j, rfl, x, hx, y, hy, rfl⟩
      exact add_mem (ih i (PNat.lt_add_right i j) hx) (ih j (PNat.lt_add_left j i) hy)

/-- The underlying set of the submagma $\langle X \rangle$ generated by `X` equals the iterated sum
union $\langle\!\langle X \rangle\!\rangle = \bigcup_{k \ge 1} X_k$. -/
theorem closure_coe_eq_iteratedGen (X : Set M) :
    (AddSubsemigroup.closure X : Set M) = iteratedGen X := by
  apply Set.Subset.antisymm
  · let S : AddSubsemigroup M := { carrier := iteratedGen X, add_mem' := add_mem_iteratedGen }
    exact AddSubsemigroup.closure_le (S := S).mpr (subset_iteratedGen X)
  · exact Set.iUnion_subset (genLevel_subset_closure X)

theorem mem_closure_iff_exists_genLevel {X : Set M} {z : M} :
    z ∈ AddSubsemigroup.closure X ↔ ∃ k : ℕ+, z ∈ genLevel X k := by
  rw [← SetLike.mem_coe, closure_coe_eq_iteratedGen, mem_iteratedGen]

/-- The join $N \vee N'$ of two submagmas equals the submagma generated by the union of their
carriers. -/
theorem sup_eq_closure_union (N N' : AddSubsemigroup M) :
    N ⊔ N' = AddSubsemigroup.closure ((N : Set M) ∪ N') := by
  rw [AddSubsemigroup.closure_union, AddSubsemigroup.closure_eq, AddSubsemigroup.closure_eq]

end IteratedGen

/-! ### 4. Free Magmas and Universal Mapping Property -/

section IsFree

/-- An additive magma `M` is free if it is isomorphic to `FreeAddMagma A` for some type `A`. -/
def IsFree (M : Type u) [Add M] : Prop := ∃ A : Type u, Nonempty (M ≃+ FreeAddMagma A)

lemma isFree_def (M : Type u) [Add M] :
    IsFree M ↔ ∃ A : Type u, Nonempty (M ≃+ FreeAddMagma A) := Iff.rfl

/-- Freeness transfers across additive magma isomorphisms. -/
theorem IsFree.of_equiv {M N : Type u} [Add M] [Add N] (hM : IsFree M) (e : M ≃+ N) :
    IsFree N := by
  obtain ⟨A, ⟨eA⟩⟩ := hM
  exact ⟨A, ⟨e.symm.trans eA⟩⟩

/-- Every empty additive magma is free (over the empty generator type). -/
theorem isFree_of_isEmpty (M : Type u) [Add M] [IsEmpty M] : IsFree M :=
  ⟨PEmpty.{u + 1}, ⟨{ Equiv.equivOfIsEmpty M (FreeAddMagma PEmpty.{u + 1}) with
    map_add' := fun x ↦ isEmptyElim x }⟩⟩

/-- Every free additive magma is equidecomposable. -/
theorem IsFree.isEquidecAddMagma {M : Type u} [Add M] (hM : IsFree M) :
    IsEquidecAddMagma M := by
  obtain ⟨_, ⟨e⟩⟩ := hM
  exact AddEquiv.isEquidecAddMagma e

/-- Universal mapping property characterization of `AddMagma.IsFree`: an additive magma `M` is
free iff there exist a type `A` and a map `ι : A → M` such that every function `A → N` into an
additive magma `N` extends uniquely to an additive homomorphism `M →ₙ+ N`. -/
theorem isFree_iff_exists_universal {M : Type u} [Add M] :
    IsFree M ↔ ∃ (A : Type u) (ι : A → M),
      ∀ (N : Type u) [Add N] (f : A → N), ∃! F : M →ₙ+ N, F ∘ ι = f := by
  constructor
  · rintro ⟨A, ⟨e⟩⟩
    refine ⟨A, e.symm ∘ _root_.FreeAddMagma.of, fun N _ f ↦ ?_⟩
    refine ⟨(_root_.FreeAddMagma.lift f).comp e.toAddHom, ?_, ?_⟩
    · ext a; simp
    · intro G hG
      ext x
      have hG' : G.comp e.symm.toAddHom ∘ _root_.FreeAddMagma.of = f := by rw [← hG]; rfl
      have hEq : G.comp e.symm.toAddHom = _root_.FreeAddMagma.lift f := by
        ext a; exact congrFun hG' a
      simpa using DFunLike.congr_fun hEq (e x)
  · rintro ⟨A, ι, huniv⟩
    obtain ⟨Φ, hΦ, -⟩ := huniv (FreeAddMagma A) _root_.FreeAddMagma.of
    let Ψ : FreeAddMagma A →ₙ+ M := _root_.FreeAddMagma.lift ι
    have hΨΦ_comp : (Ψ.comp Φ) ∘ ι = ι := by
      ext a
      have hΦa : Φ (ι a) = _root_.FreeAddMagma.of a := congrFun hΦ a
      change Ψ (Φ (ι a)) = ι a
      rw [hΦa]
      simp [Ψ]
    obtain ⟨_, _, huniqM⟩ := huniv M ι
    have hΨΦ : Ψ.comp Φ = AddHom.id M :=
      (huniqM (Ψ.comp Φ) hΨΦ_comp).trans (huniqM (AddHom.id M) rfl).symm
    have hΦΨ : Φ.comp Ψ = AddHom.id (FreeAddMagma A) := by
      ext a
      change Φ (Ψ (_root_.FreeAddMagma.of a)) = _root_.FreeAddMagma.of a
      simp only [_root_.FreeAddMagma.lift_of, Ψ]
      exact congrFun hΦ a
    exact ⟨A, ⟨{
      toFun := Φ
      invFun := Ψ
      left_inv := fun x ↦ DFunLike.congr_fun hΨΦ x
      right_inv := fun y ↦ DFunLike.congr_fun hΦΨ y
      map_add' := Φ.map_add' }⟩⟩

end IsFree

end AddMagma

/-- Every `FreeAddMagma α` is a free additive magma. -/
theorem FreeAddMagma.isFree (α : Type u) : AddMagma.IsFree (FreeAddMagma α) :=
  ⟨α, ⟨AddEquiv.refl _⟩⟩

/-- Invariance of `AddMagma.IsFree` under additive magma isomorphism. -/
theorem AddEquiv.isFree_iff {M N : Type u} [Add M] [Add N] (e : M ≃+ N) :
    AddMagma.IsFree M ↔ AddMagma.IsFree N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-! ### 5. Positive Length, Cyclic Free Magma, and Polynomials over a Magma -/

namespace FreeAddMagma

open _root_.FreeAddMagma

section LengthAndGenerators

variable {α : Type*}

/-- Positive-integer length homomorphism $\ell : \mathbb{M}_A \to \mathbb{N}_+$ sending each
generator to `1`. -/
def pnatLength : FreeAddMagma α →ₙ+ ℕ+ := lift (fun _ ↦ 1)

lemma pnatLength_def : (@pnatLength α) = lift (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem pnatLength_of (a : α) : pnatLength (of a) = 1 := rfl

@[simp, grind =]
theorem pnatLength_add (x y : FreeAddMagma α) :
    pnatLength (x + y) = pnatLength x + pnatLength y := rfl

@[simp, grind =]
theorem coe_pnatLength (x : FreeAddMagma α) : (pnatLength x : ℕ) = x.length := by
  induction x with
  | ih1 _ => rfl
  | ih2 _ _ ihx ihy => simp [ihx, ihy]

/-- When the generator type `α` is nonempty, `pnatLength : FreeAddMagma α →ₙ+ ℕ+` is surjective
(an epimorphism of additive magmas). -/
theorem pnatLength_surjective [Nonempty α] : Function.Surjective (@pnatLength α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro n
  induction n with
  | one => exact ⟨of a, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x + of a, by simp [hx]⟩

/-- An element of `FreeAddMagma α` belongs to the `k`-th iterated sum level of `Set.range of` iff
its positive length equals `k`. -/
theorem mem_genLevel_range_of_iff_pnatLength_eq {x : FreeAddMagma α} {k : ℕ+} :
    x ∈ AddMagma.genLevel (Set.range (@of α)) k ↔ pnatLength x = k := by
  induction x generalizing k with
  | ih1 a =>
    rcases eq_or_lt_of_le (one_le : 1 ≤ k) with h1 | hk
    · subst h1; simp
    · rw [AddMagma.genLevel_of_one_lt _ hk]; simp [hk.ne]
  | ih2 y z ihy ihz =>
    rcases eq_or_lt_of_le (one_le : 1 ≤ k) with h1 | hk
    · subst h1
      simp only [AddMagma.genLevel_one, Set.mem_range, pnatLength_add]
      refine ⟨fun ⟨a, ha⟩ ↦ (of_ne_add a y z ha).elim, fun h ↦ ?_⟩
      exact (((one_le : 1 ≤ pnatLength y).trans_lt (PNat.lt_add_right _ _)).ne' h).elim
    · rw [AddMagma.genLevel_of_one_lt _ hk]
      simp only [Set.mem_ofPred_eq, pnatLength_add]
      constructor
      · rintro ⟨i, j, rfl, y', hy', z', hz', h_eq⟩
        obtain ⟨rfl, rfl⟩ := add_eq_add_iff.mp h_eq
        rw [ihy.mp hy', ihz.mp hz']
      · intro h
        exact ⟨pnatLength y, pnatLength z, h, y, ihy.mpr rfl, z, ihz.mpr rfl, rfl⟩

variable (α) in
/-- The indecomposable elements of `FreeAddMagma α` are precisely the generators `Set.range of`. -/
theorem indecSet_eq_range_of :
    AddMagma.indecSet (FreeAddMagma α) = Set.range (@of α) := by
  ext x
  induction x with
  | ih1 _ => simp [AddMagma.isIndecomposable_iff]
  | ih2 _ _ _ _ => simp

variable (α) in
/-- The generators `Set.range of` generate the entire free additive magma `FreeAddMagma α`. -/
theorem closure_range_of :
    AddSubsemigroup.closure (Set.range (@of α)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x with
  | ih1 a => exact AddSubsemigroup.subset_closure ⟨a, rfl⟩
  | ih2 _ _ ihy ihz => exact add_mem ihy ihz

end LengthAndGenerators

end FreeAddMagma

attribute [scoped simp] FreeAddMagma.closure_range_of

/-- The cyclic free additive magma $\mathbb{M} = \mathbb{M}_{\{1\}}$ on a single generator. -/
abbrev CyclicFreeAddMagma : Type := FreeAddMagma Unit

namespace CyclicFreeAddMagma

/-- The canonical generator $1$ of the cyclic free additive magma $\mathbb{M}$. -/
def gen : CyclicFreeAddMagma := _root_.FreeAddMagma.of ()

lemma gen_def : gen = _root_.FreeAddMagma.of () := rfl
@[simp, grind =] theorem pnatLength_gen : FreeAddMagma.pnatLength gen = 1 := rfl
@[simp, grind =] theorem length_gen : gen.length = 1 := rfl

/-- The element $2 = 1 + 1$ in the cyclic free additive magma $\mathbb{M}$. -/
def two : CyclicFreeAddMagma := gen + gen

lemma two_def : two = gen + gen := rfl
@[simp, grind =] theorem pnatLength_two : FreeAddMagma.pnatLength two = 2 := rfl
@[simp, grind =] theorem length_two : two.length = 2 := rfl

/-- Left-associated comb elements $n_-$ in $\mathbb{M}$, defined by $1_- = 1$ and
$(n + 1)_- = n_- + 1$. -/
def leftComb (n : ℕ+) : CyclicFreeAddMagma := PNat.recOn n gen (fun _ ih ↦ ih + gen)

lemma leftComb_def (n : ℕ+) : leftComb n = PNat.recOn n gen (fun _ ih ↦ ih + gen) := rfl
@[simp, grind =] theorem leftComb_one : leftComb 1 = gen := rfl
@[simp, grind =] theorem leftComb_add_one (n : ℕ+) : leftComb (n + 1) = leftComb n + gen :=
  PNat.recOn_succ n (p := fun _ ↦ CyclicFreeAddMagma) gen (fun _ ih ↦ ih + gen)

@[simp, grind =]
theorem pnatLength_leftComb (n : ℕ+) : FreeAddMagma.pnatLength (leftComb n) = n := by
  induction n with
  | one => rfl
  | succ _ ih => simp [ih]

@[simp, grind =] theorem length_leftComb (n : ℕ+) : (leftComb n).length = n := by
  rw [← FreeAddMagma.coe_pnatLength, pnatLength_leftComb]

/-- `leftComb` is injective on `ℕ+`. -/
theorem leftComb_injective : Function.Injective leftComb :=
  fun _ _ h ↦ by simpa using congrArg FreeAddMagma.pnatLength h

@[simp, grind =] theorem leftComb_inj {m n : ℕ+} : leftComb m = leftComb n ↔ m = n :=
  leftComb_injective.eq_iff

/-- Right-associated comb elements $n_+$ in $\mathbb{M}$, defined by $1_+ = 1$ and
$(n + 1)_+ = 1 + n_+$. -/
def rightComb (n : ℕ+) : CyclicFreeAddMagma := PNat.recOn n gen (fun _ ih ↦ gen + ih)

lemma rightComb_def (n : ℕ+) : rightComb n = PNat.recOn n gen (fun _ ih ↦ gen + ih) := rfl
@[simp, grind =] theorem rightComb_one : rightComb 1 = gen := rfl
@[simp, grind =] theorem rightComb_add_one (n : ℕ+) : rightComb (n + 1) = gen + rightComb n :=
  PNat.recOn_succ n (p := fun _ ↦ CyclicFreeAddMagma) gen (fun _ ih ↦ gen + ih)

@[simp, grind =]
theorem pnatLength_rightComb (n : ℕ+) : FreeAddMagma.pnatLength (rightComb n) = n := by
  induction n with
  | one => rfl
  | succ _ ih => simp [ih, add_comm]

@[simp, grind =] theorem length_rightComb (n : ℕ+) : (rightComb n).length = n := by
  rw [← FreeAddMagma.coe_pnatLength, pnatLength_rightComb]

/-- `rightComb` is injective on `ℕ+`. -/
theorem rightComb_injective : Function.Injective rightComb :=
  fun _ _ h ↦ by simpa using congrArg FreeAddMagma.pnatLength h

@[simp, grind =] theorem rightComb_inj {m n : ℕ+} : rightComb m = rightComb n ↔ m = n :=
  rightComb_injective.eq_iff

end CyclicFreeAddMagma

namespace FreeAddMagma

open _root_.FreeAddMagma

section Polynomials

variable {α β M N : Type*} [Add M] [Add N]

/-- The set of variables occurring at the leaves of a magma polynomial term `P : FreeAddMagma α`. -/
def varSet : FreeAddMagma α → Set α
  | of a => {a}
  | x + y => varSet x ∪ varSet y

@[simp, grind =] theorem varSet_of (a : α) : varSet (of a) = {a} := rfl
@[simp, grind =] theorem varSet_add (x y : FreeAddMagma α) :
    varSet (x + y) = varSet x ∪ varSet y := rfl

/-- Every term in `FreeAddMagma α` involves at least one variable. -/
theorem varSet_nonempty (P : FreeAddMagma α) : (varSet P).Nonempty := by
  induction P with
  | ih1 a => exact ⟨a, rfl⟩
  | ih2 _ _ ihx _ => exact ihx.mono Set.subset_union_left

/-- Every term in `FreeAddMagma α` involves only finitely many variables. -/
theorem varSet_finite (P : FreeAddMagma α) : (varSet P).Finite := by
  induction P with
  | ih1 a => exact Set.finite_singleton a
  | ih2 _ _ ihx ihy => exact ihx.union ihy

@[simp, grind =] theorem varSet_map (f : α → β) (P : FreeAddMagma α) :
    varSet (map f P) = f '' varSet P := by
  induction P with
  | ih1 _ => simp
  | ih2 _ _ ihx ihy => simp [map_add, ihx, ihy, Set.image_union]

/-- Predicate asserting that every variable in `α` actually occurs in `P : FreeAddMagma α`. -/
def IsFullVarTerm (P : FreeAddMagma α) : Prop := ∀ a : α, a ∈ varSet P

lemma isFullVarTerm_def (P : FreeAddMagma α) :
    IsFullVarTerm P ↔ ∀ a : α, a ∈ varSet P := Iff.rfl

theorem isFullVarTerm_iff_varSet_eq_univ {P : FreeAddMagma α} :
    IsFullVarTerm P ↔ varSet P = Set.univ := Set.eq_univ_iff_forall.symm

/-- If every element of `α` occurs in `P`, then `α` is finite. -/
theorem IsFullVarTerm.finite {P : FreeAddMagma α} (hP : IsFullVarTerm P) : Finite α :=
  Set.finite_univ_iff.mp (isFullVarTerm_iff_varSet_eq_univ.mp hP ▸ varSet_finite P)

/-- Evaluation of a magma polynomial term `P : FreeAddMagma α` on a valuation `v : α → M`. -/
def eval (P : FreeAddMagma α) (v : α → M) : M := lift v P

lemma eval_def (P : FreeAddMagma α) (v : α → M) : eval P v = lift v P := rfl
@[simp, grind =] theorem eval_of (a : α) (v : α → M) : eval (of a) v = v a := rfl
@[simp, grind =] theorem eval_add (P Q : FreeAddMagma α) (v : α → M) :
    eval (P + Q) v = eval P v + eval Q v := rfl

/-- Evaluating `P` depends only on the values of `v` at variables in `varSet P`. -/
theorem eval_congr {P : FreeAddMagma α} {v w : α → M}
    (h : ∀ a ∈ varSet P, v a = w a) : eval P v = eval P w := by
  induction P with
  | ih1 a => exact h a rfl
  | ih2 _ _ ihx ihy =>
    simp only [eval_add]
    rw [ihx (fun a ha ↦ h a (Set.mem_union_left _ ha)),
      ihy (fun a ha ↦ h a (Set.mem_union_right _ ha))]

@[simp, grind =]
theorem eval_map (f : α → β) (P : FreeAddMagma α) (v : β → M) :
    eval (map f P) v = eval P (v ∘ f) := by
  induction P with
  | ih1 _ => rfl
  | ih2 _ _ ihx ihy => simp [map_add, ihx, ihy]

@[simp, grind =]
theorem map_eval (f : M →ₙ+ N) (P : FreeAddMagma α) (v : α → M) :
    f (eval P v) = eval P (f ∘ v) := by
  induction P with
  | ih1 _ => rfl
  | ih2 _ _ ihx ihy => simp [map_add, ihx, ihy]

@[simp, grind =]
theorem eval_of_self (P : FreeAddMagma α) : eval P of = P := by
  induction P with
  | ih1 _ => rfl
  | ih2 _ _ ihx ihy => simp [ihx, ihy]

end Polynomials

end FreeAddMagma

end Papers.arxiv_2407_17698
