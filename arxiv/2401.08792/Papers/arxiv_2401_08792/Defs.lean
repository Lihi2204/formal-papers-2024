module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Algebra.VectorLattice.Fragment
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Analysis.Convex.Hull
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 1 Definitions: Disjoint Sets, Limited/Dunford–Pettis Sets, and Classical Operators

Foundational definitions and Section 1 remarks of Emelyanov, Erkurşun-Özcan, and Gorokhova,
*d-Operators in Banach Lattices* (`arXiv:2401.08792`), formalized under standard Lean axioms:

1. **Disjointness and uniform convergence**: `IsPairwiseDisjoint`, `IsDisjointBounded`,
   `IsDisjointSeq`, and `TendstoUniformlyZeroOn`.
2. **Limited and Dunford–Pettis sets**: `IsLimitedSet`, `IsAlmostLimitedSet`,
   `IsDunfordPettisSet`, and `IsAlmostDunfordPettisSet`, with stability, compactness, bidual
   transfer, and reflexive characterizations.
3. **Limited and Andrews operators**: `IsLimitedOperator`, `IsAlmostLimitedOperator`,
   `IsAndrewsOperator`, and `IsAlmostAndrewsOperator`, with dual norm-null characterizations,
   subspace/ideal closure, operator inclusions, and reflexive codomain equivalences.

## Main declarations

- `Papers.arxiv_2401_08792.IsPairwiseDisjoint`, `Papers.arxiv_2401_08792.IsDisjointBounded`,
  `Papers.arxiv_2401_08792.IsDisjointSeq`, `Papers.arxiv_2401_08792.TendstoUniformlyZeroOn`
- `Papers.arxiv_2401_08792.IsLimitedSet`, `Papers.arxiv_2401_08792.IsAlmostLimitedSet`,
  `Papers.arxiv_2401_08792.IsDunfordPettisSet`,
  `Papers.arxiv_2401_08792.IsAlmostDunfordPettisSet`
- `Papers.arxiv_2401_08792.isLimitedSet_of_isCompact_closure`,
  `Papers.arxiv_2401_08792.isDunfordPettisSet_of_isLimitedSet_inclusionInDoubleDual`,
  `Papers.arxiv_2401_08792.isLimitedSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual`

## Source correspondence (`main.tex`, Section 1)

- Section 1 preliminaries: `IsPairwiseDisjoint`, `IsDisjointBounded`, `IsDisjointSeq`,
  `TendstoUniformlyZeroOn`
- `\label{limited and DP set}`: set classes, symmetric closed convex hull stability,
  `isLimitedSet_of_isCompact_closure`, `isDunfordPettisSet_of_isLimitedSet_inclusionInDoubleDual`
- `\label{Andrews operators}` (set equivalences in reflexive spaces):
  `isLimitedSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual`,
  `isDunfordPettisSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual`

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2401_08792

/-! ### Section 1: Disjointness and Uniform Convergence on Sets -/

section Disjointness

private lemma abs_posPart_le_abs {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (x : E) : |x⁺| ≤ |x| := by
  rw [abs_of_nonneg (posPart_nonneg x)]
  exact sup_le (le_abs_self x) (abs_nonneg x)

private lemma abs_negPart_le_abs {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (x : E) : |x⁻| ≤ |x| := by
  rw [abs_of_nonneg (negPart_nonneg x)]
  exact sup_le (neg_le_abs x) (abs_nonneg x)

private lemma isBounded_image_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {D : Set E} (hD : Bornology.IsBounded D) {g : E → E} (hg : ∀ x, ‖g x‖ ≤ ‖x‖) :
    Bornology.IsBounded (g '' D) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hD
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hg x).trans (hC x hx)

section Pairwise

variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- A subset `D` of a lattice-ordered abelian group is *pairwise disjoint* if any two distinct
elements of `D` are disjoint in `VectorLattice.Disjoint`. -/
def IsPairwiseDisjoint (D : Set E) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → x ≠ y → VectorLattice.Disjoint x y

lemma isPairwiseDisjoint_def (D : Set E) : IsPairwiseDisjoint D ↔
    ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → x ≠ y → VectorLattice.Disjoint x y := Iff.rfl

@[simp, grind =]
lemma isPairwiseDisjoint_iff {D : Set E} : IsPairwiseDisjoint D ↔
    ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → x ≠ y → VectorLattice.Disjoint x y := Iff.rfl

/-- The empty set is pairwise disjoint. -/
theorem isPairwiseDisjoint_empty : IsPairwiseDisjoint (∅ : Set E) := fun _ _ hx ↦ False.elim hx

/-- Every singleton set is pairwise disjoint. -/
theorem isPairwiseDisjoint_singleton (x : E) : IsPairwiseDisjoint ({x} : Set E) :=
  fun _ _ ha hb hne ↦ absurd (ha.trans hb.symm) hne

/-- Any subset of a pairwise disjoint set is pairwise disjoint. -/
theorem IsPairwiseDisjoint.subset {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂)
    (hD₂ : IsPairwiseDisjoint D₂) : IsPairwiseDisjoint D₁ :=
  fun _ _ hx hy hne ↦ hD₂ (hsub hx) (hsub hy) hne

variable [IsOrderedAddMonoid E]

private lemma isPairwiseDisjoint_map_of_abs_le {D : Set E} (hD : IsPairwiseDisjoint D)
    {g : E → E} (hg : ∀ x, |g x| ≤ |x|) : IsPairwiseDisjoint (g '' D) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne
  exact VectorLattice.disjoint_of_abs_le_left (hg x)
    (VectorLattice.disjoint_of_abs_le_right (hg y) (hD hx hy fun h ↦ hne (congrArg g h)))

/-- Inserting `0` into a pairwise disjoint set preserves pairwise disjointness. -/
theorem IsPairwiseDisjoint.insert_zero {D : Set E} (hD : IsPairwiseDisjoint D) :
    IsPairwiseDisjoint (insert 0 D) := by
  rintro x y (rfl | hx) (rfl | hy) hne
  · exact absurd rfl hne
  · exact VectorLattice.disjoint_zero_left y
  · exact VectorLattice.disjoint_zero_right x
  · exact hD hx hy hne

/-- Taking moduli preserves pairwise disjointness. -/
theorem IsPairwiseDisjoint.abs_image {D : Set E} (hD : IsPairwiseDisjoint D) :
    IsPairwiseDisjoint ((fun x : E ↦ |x|) '' D) :=
  isPairwiseDisjoint_map_of_abs_le hD fun x ↦ (abs_abs x).le

/-- Taking positive parts preserves pairwise disjointness. -/
theorem IsPairwiseDisjoint.posPart_image {D : Set E} (hD : IsPairwiseDisjoint D) :
    IsPairwiseDisjoint ((fun x : E ↦ x⁺) '' D) :=
  isPairwiseDisjoint_map_of_abs_le hD abs_posPart_le_abs

/-- Taking negative parts preserves pairwise disjointness. -/
theorem IsPairwiseDisjoint.negPart_image {D : Set E} (hD : IsPairwiseDisjoint D) :
    IsPairwiseDisjoint ((fun x : E ↦ x⁻) '' D) :=
  isPairwiseDisjoint_map_of_abs_le hD abs_negPart_le_abs

/-- Pointwise real rescaling of a pairwise disjoint set remains pairwise disjoint. -/
theorem IsPairwiseDisjoint.image_smul [Module ℝ E] [PosSMulMono ℝ E] {D : Set E}
    (hD : IsPairwiseDisjoint D) (c : E → ℝ) :
    IsPairwiseDisjoint ((fun x : E ↦ c x • x) '' D) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne
  exact VectorLattice.disjoint_smul_left (c x)
    (VectorLattice.disjoint_smul_right (c y) (hD hx hy fun h ↦ hne (by rw [h])))

end Pairwise

section DisjointBounded

variable {E : Type*} [SeminormedAddCommGroup E] [Lattice E]

/-- A subset `D` of a seminormed lattice is *disjoint bounded* if it is pairwise disjoint and
norm-bounded. -/
def IsDisjointBounded (D : Set E) : Prop := IsPairwiseDisjoint D ∧ Bornology.IsBounded D

lemma isDisjointBounded_def (D : Set E) :
    IsDisjointBounded D ↔ IsPairwiseDisjoint D ∧ Bornology.IsBounded D := Iff.rfl

@[simp, grind =]
lemma isDisjointBounded_iff {D : Set E} :
    IsDisjointBounded D ↔ IsPairwiseDisjoint D ∧ Bornology.IsBounded D := Iff.rfl

theorem IsDisjointBounded.isPairwiseDisjoint {D : Set E} (hD : IsDisjointBounded D) :
    IsPairwiseDisjoint D := hD.1

theorem IsDisjointBounded.isBounded {D : Set E} (hD : IsDisjointBounded D) :
    Bornology.IsBounded D := hD.2

/-- The empty set is disjoint bounded. -/
theorem isDisjointBounded_empty : IsDisjointBounded (∅ : Set E) :=
  ⟨isPairwiseDisjoint_empty, Bornology.isBounded_empty⟩

/-- Every singleton set is disjoint bounded. -/
theorem isDisjointBounded_singleton (x : E) : IsDisjointBounded ({x} : Set E) :=
  ⟨isPairwiseDisjoint_singleton x, Bornology.isBounded_singleton⟩

/-- Any subset of a disjoint bounded set is disjoint bounded. -/
theorem IsDisjointBounded.subset {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂)
    (hD₂ : IsDisjointBounded D₂) : IsDisjointBounded D₁ :=
  ⟨hD₂.1.subset hsub, hD₂.2.subset hsub⟩

end DisjointBounded

section DisjointBoundedSolid

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- Taking moduli preserves disjoint boundedness in a normed Riesz space. -/
theorem IsDisjointBounded.abs_image {D : Set E} (hD : IsDisjointBounded D) :
    IsDisjointBounded ((fun x : E ↦ |x|) '' D) :=
  ⟨hD.1.abs_image, isBounded_image_of_norm_le hD.2 fun x ↦ HasSolidNorm.solid (abs_abs x).le⟩

/-- Taking positive parts preserves disjoint boundedness in a normed Riesz space. -/
theorem IsDisjointBounded.posPart_image {D : Set E} (hD : IsDisjointBounded D) :
    IsDisjointBounded ((fun x : E ↦ x⁺) '' D) :=
  ⟨hD.1.posPart_image,
   isBounded_image_of_norm_le hD.2 fun x ↦ HasSolidNorm.solid (abs_posPart_le_abs x)⟩

/-- Taking negative parts preserves disjoint boundedness in a normed Riesz space. -/
theorem IsDisjointBounded.negPart_image {D : Set E} (hD : IsDisjointBounded D) :
    IsDisjointBounded ((fun x : E ↦ x⁻) '' D) :=
  ⟨hD.1.negPart_image,
   isBounded_image_of_norm_le hD.2 fun x ↦ HasSolidNorm.solid (abs_negPart_le_abs x)⟩

end DisjointBoundedSolid

section DisjointSeq

variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- A sequence `x : ℕ → E` is *disjoint* if `x m` and `x n` are disjoint whenever `m ≠ n`. -/
def IsDisjointSeq (x : ℕ → E) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≠ n → VectorLattice.Disjoint (x m) (x n)

lemma isDisjointSeq_def (x : ℕ → E) :
    IsDisjointSeq x ↔ ∀ ⦃m n : ℕ⦄, m ≠ n → VectorLattice.Disjoint (x m) (x n) := Iff.rfl

@[simp, grind =]
lemma isDisjointSeq_iff {x : ℕ → E} :
    IsDisjointSeq x ↔ ∀ ⦃m n : ℕ⦄, m ≠ n → VectorLattice.Disjoint (x m) (x n) := Iff.rfl

/-- Reindexing a disjoint sequence by an injective map preserves disjointness. -/
theorem IsDisjointSeq.comp_injective {x : ℕ → E} (hx : IsDisjointSeq x) {φ : ℕ → ℕ}
    (hφ : Function.Injective φ) : IsDisjointSeq (x ∘ φ) := fun _ _ hmn ↦ hx (hφ.ne hmn)

/-- Every subsequence of a disjoint sequence is disjoint. -/
theorem IsDisjointSeq.subseq {x : ℕ → E} (hx : IsDisjointSeq x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsDisjointSeq (x ∘ φ) := hx.comp_injective hφ.injective

/-- Negating a disjoint sequence preserves disjointness. -/
theorem IsDisjointSeq.neg {x : ℕ → E} (hx : IsDisjointSeq x) : IsDisjointSeq (-x) :=
  fun _ _ hmn ↦ VectorLattice.disjoint_neg_left.mpr (VectorLattice.disjoint_neg_right.mpr (hx hmn))

/-- The range of any disjoint sequence is pairwise disjoint. -/
theorem IsDisjointSeq.range {x : ℕ → E} (hx : IsDisjointSeq x) :
    IsPairwiseDisjoint (Set.range x) := by
  rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩ hne; exact hx (fun hmn ↦ hne (congrArg x hmn))

/-- An injective sequence with pairwise disjoint range is a disjoint sequence. -/
theorem isDisjointSeq_of_isPairwiseDisjoint_range {x : ℕ → E}
    (hrange : IsPairwiseDisjoint (Set.range x)) (hinj : Function.Injective x) : IsDisjointSeq x :=
  fun _ _ hmn ↦ hrange (mem_range_self _) (mem_range_self _) (hinj.ne hmn)

/-- An injective sequence taking values in a pairwise disjoint set is a disjoint sequence. -/
theorem isDisjointSeq_of_mem_of_injective {D : Set E} (hD : IsPairwiseDisjoint D) {x : ℕ → E}
    (hx : ∀ n, x n ∈ D) (hinj : Function.Injective x) : IsDisjointSeq x :=
  fun m n hmn ↦ hD (hx m) (hx n) (hinj.ne hmn)

variable [IsOrderedAddMonoid E]

private lemma isDisjointSeq_map_of_abs_le {x : ℕ → E} (hx : IsDisjointSeq x) {g : E → E}
    (hg : ∀ z, |g z| ≤ |z|) : IsDisjointSeq (fun n ↦ g (x n)) := fun m n hmn ↦
  VectorLattice.disjoint_of_abs_le_left (hg (x m))
    (VectorLattice.disjoint_of_abs_le_right (hg (x n)) (hx hmn))

/-- Taking moduli preserves disjointness of sequences. -/
theorem IsDisjointSeq.abs {x : ℕ → E} (hx : IsDisjointSeq x) : IsDisjointSeq (fun n ↦ |x n|) :=
  isDisjointSeq_map_of_abs_le hx fun z ↦ (abs_abs z).le

/-- Taking positive parts preserves disjointness of sequences. -/
theorem IsDisjointSeq.posPart {x : ℕ → E} (hx : IsDisjointSeq x) :
    IsDisjointSeq (fun n ↦ (x n)⁺) :=
  isDisjointSeq_map_of_abs_le hx abs_posPart_le_abs

/-- Taking negative parts preserves disjointness of sequences. -/
theorem IsDisjointSeq.negPart {x : ℕ → E} (hx : IsDisjointSeq x) :
    IsDisjointSeq (fun n ↦ (x n)⁻) :=
  isDisjointSeq_map_of_abs_le hx abs_negPart_le_abs

/-- Termwise real scaling preserves disjointness of sequences. -/
theorem IsDisjointSeq.smul [Module ℝ E] [PosSMulMono ℝ E] {x : ℕ → E} (hx : IsDisjointSeq x)
    (c : ℕ → ℝ) : IsDisjointSeq (fun n ↦ c n • x n) :=
  fun m n hmn ↦ VectorLattice.disjoint_smul_left (c m)
    (VectorLattice.disjoint_smul_right (c n) (hx hmn))

end DisjointSeq

end Disjointness

section UniformZero

/-- A sequence of functions `g : ℕ → Y → Z` converges uniformly to `0` on `A : Set Y`
(`gₙ ⇉ 0 (A)`) if for every `ε > 0` there is `N` such that `‖g n y‖ < ε` for all `n ≥ N`
and `y ∈ A`. -/
def TendstoUniformlyZeroOn {Y Z : Type*} [SeminormedAddCommGroup Z]
    (g : ℕ → Y → Z) (A : Set Y) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ A, ‖g n y‖ < ε

lemma tendstoUniformlyZeroOn_def {Y Z : Type*} [SeminormedAddCommGroup Z]
    (g : ℕ → Y → Z) (A : Set Y) :
    TendstoUniformlyZeroOn g A ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ A, ‖g n y‖ < ε := Iff.rfl

@[simp, grind =]
lemma tendstoUniformlyZeroOn_iff {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g : ℕ → Y → Z} {A : Set Y} :
    TendstoUniformlyZeroOn g A ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ A, ‖g n y‖ < ε := Iff.rfl

/-- Non-strict characterization of uniform convergence to zero on a set. -/
theorem tendstoUniformlyZeroOn_iff_le {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g : ℕ → Y → Z} {A : Set Y} :
    TendstoUniformlyZeroOn g A ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ A, ‖g n y‖ ≤ ε :=
  ⟨fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun n hn y hy ↦ (hN n hn y hy).le⟩,
   fun h ε hε ↦ let ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
     ⟨N, fun n hn y hy ↦ (hN n hn y hy).trans_lt (half_lt_self hε)⟩⟩

/-- Every sequence converges uniformly to zero on the empty set. -/
theorem tendstoUniformlyZeroOn_empty {Y Z : Type*} [SeminormedAddCommGroup Z] (g : ℕ → Y → Z) :
    TendstoUniformlyZeroOn g ∅ := fun _ _ ↦ ⟨0, fun _ _ _ hy ↦ False.elim hy⟩

/-- Uniform convergence to zero passes to subsets. -/
theorem TendstoUniformlyZeroOn.mono {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g : ℕ → Y → Z} {A₁ A₂ : Set Y} (hsub : A₁ ⊆ A₂) (hg : TendstoUniformlyZeroOn g A₂) :
    TendstoUniformlyZeroOn g A₁ :=
  fun ε hε ↦ let ⟨N, hN⟩ := hg ε hε; ⟨N, fun n hn y hy ↦ hN n hn y (hsub hy)⟩

/-- Uniform convergence to zero is preserved under finite unions of sets. -/
theorem TendstoUniformlyZeroOn.union {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g : ℕ → Y → Z} {A₁ A₂ : Set Y} (hg₁ : TendstoUniformlyZeroOn g A₁)
    (hg₂ : TendstoUniformlyZeroOn g A₂) : TendstoUniformlyZeroOn g (A₁ ∪ A₂) := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := hg₁ ε hε; obtain ⟨N₂, hN₂⟩ := hg₂ ε hε
  exact ⟨max N₁ N₂, fun n hn y hy ↦ hy.elim
    (fun h ↦ hN₁ n ((le_max_left N₁ N₂).trans hn) y h)
    (fun h ↦ hN₂ n ((le_max_right N₁ N₂).trans hn) y h)⟩

/-- Uniform convergence to zero is closed under pointwise addition of sequences. -/
theorem TendstoUniformlyZeroOn.add {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g₁ g₂ : ℕ → Y → Z} {A : Set Y} (hg₁ : TendstoUniformlyZeroOn g₁ A)
    (hg₂ : TendstoUniformlyZeroOn g₂ A) :
    TendstoUniformlyZeroOn (fun n y ↦ g₁ n y + g₂ n y) A := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := hg₁ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hg₂ (ε / 2) (half_pos hε)
  exact ⟨max N₁ N₂, fun n hn y hy ↦ (norm_add_le _ _).trans_lt
    ((add_lt_add (hN₁ n ((le_max_left _ _).trans hn) y hy)
      (hN₂ n ((le_max_right _ _).trans hn) y hy)).trans_eq (add_halves ε))⟩

/-- Uniform convergence to zero is closed under negation. -/
theorem TendstoUniformlyZeroOn.neg {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g : ℕ → Y → Z} {A : Set Y} (hg : TendstoUniformlyZeroOn g A) :
    TendstoUniformlyZeroOn (fun n y ↦ -g n y) A := fun ε hε ↦
  let ⟨N, hN⟩ := hg ε hε; ⟨N, fun n hn y hy ↦ by simpa only [norm_neg] using hN n hn y hy⟩

/-- Uniform convergence to zero is closed under pointwise subtraction. -/
theorem TendstoUniformlyZeroOn.sub {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g₁ g₂ : ℕ → Y → Z} {A : Set Y} (hg₁ : TendstoUniformlyZeroOn g₁ A)
    (hg₂ : TendstoUniformlyZeroOn g₂ A) : TendstoUniformlyZeroOn (fun n y ↦ g₁ n y - g₂ n y) A := by
  simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg

/-- Uniform convergence to zero is closed under real scalar multiplication. -/
theorem TendstoUniformlyZeroOn.smul {Y Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y → Z} {A : Set Y} (hg : TendstoUniformlyZeroOn g A) (c : ℝ) :
    TendstoUniformlyZeroOn (fun n y ↦ c • g n y) A := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := hg (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  rw [norm_smul]
  exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left (hN n hn y hy) (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity))))

/-- Pointwise norm domination preserves uniform convergence to zero on a set. -/
theorem TendstoUniformlyZeroOn.of_norm_le {Y Z₁ Z₂ : Type*} [SeminormedAddCommGroup Z₁]
    [SeminormedAddCommGroup Z₂] {g : ℕ → Y → Z₁} {h : ℕ → Y → Z₂} {A : Set Y}
    (hg : TendstoUniformlyZeroOn g A) (hle : ∀ n, ∀ y ∈ A, ‖h n y‖ ≤ ‖g n y‖) :
    TendstoUniformlyZeroOn h A := fun ε hε ↦
  let ⟨N, hN⟩ := hg ε hε; ⟨N, fun n hn y hy ↦ (hle n y hy).trans_lt (hN n hn y hy)⟩

/-- Uniform convergence to zero of continuous functions extends from a set to its closure. -/
theorem TendstoUniformlyZeroOn.closure {Y Z : Type*} [TopologicalSpace Y]
    [SeminormedAddCommGroup Z] {g : ℕ → Y → Z} {A : Set Y}
    (hg : TendstoUniformlyZeroOn g A) (hcont : ∀ n, Continuous (g n)) :
    TendstoUniformlyZeroOn g (_root_.closure A) := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn y hy ↦ (closure_minimal (fun z hz ↦ (hN n hn z hz).le)
    (isClosed_Iic.preimage (hcont n).norm) hy).trans_lt (half_lt_self hε)⟩

/-- Uniform convergence to zero of continuous linear maps extends from `A` to
`closure (convexHull ℝ A)`. -/
theorem TendstoUniformlyZeroOn.closure_convexHull {Y Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y →L[ℝ] Z} {A : Set Y} (hg : TendstoUniformlyZeroOn (fun n y ↦ g n y) A) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) (_root_.closure (_root_.convexHull ℝ A)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε)
  let S : Set Y := ⋂ n, ⋂ (_ : N ≤ n), g n ⁻¹' Metric.closedBall 0 (ε / 2)
  have hsub : _root_.closure (_root_.convexHull ℝ A) ⊆ S := closure_minimal
    (convexHull_min (fun y hy ↦ by
        dsimp only [S]
        simp only [mem_iInter, mem_preimage, Metric.mem_closedBall, dist_zero_right]
        exact fun n hn ↦ (hN n hn y hy).le)
      (convex_iInter fun n ↦ convex_iInter fun _ ↦
        (convex_closedBall (0 : Z) (ε / 2)).linear_preimage (g n).toLinearMap))
    (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      Metric.isClosed_closedBall.preimage (g n).continuous)
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  have hyS := hsub hy
  dsimp only [S] at hyS
  simp only [mem_iInter, mem_preimage, Metric.mem_closedBall, dist_zero_right] at hyS
  exact (hyS n hn).trans_lt (half_lt_self hε)

/-- Uniform convergence to zero of continuous linear maps extends to `convexHull ℝ A`. -/
theorem TendstoUniformlyZeroOn.convexHull {Y Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y →L[ℝ] Z} {A : Set Y} (hg : TendstoUniformlyZeroOn (fun n y ↦ g n y) A) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) (_root_.convexHull ℝ A) :=
  hg.closure_convexHull.mono subset_closure

/-- Uniform convergence to zero of continuous linear maps passes to `-A`. -/
theorem TendstoUniformlyZeroOn.neg_set {Y Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y →L[ℝ] Z} {A : Set Y} (hg : TendstoUniformlyZeroOn (fun n y ↦ g n y) A) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) (-A) := fun ε hε ↦
  let ⟨N, hN⟩ := hg ε hε
  ⟨N, fun n hn y hy ↦ by rw [← norm_neg, ← map_neg]; exact hN n hn (-y) hy⟩

/-- Uniform convergence to zero of continuous linear maps extends to the symmetric closed convex
hull `closure (convexHull ℝ (A ∪ -A))`. -/
theorem TendstoUniformlyZeroOn.convexHull_symm {Y Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y →L[ℝ] Z} {A : Set Y} (hg : TendstoUniformlyZeroOn (fun n y ↦ g n y) A) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) (_root_.closure (_root_.convexHull ℝ (A ∪ -A))) :=
  (hg.union hg.neg_set).closure_convexHull

/-- Uniform convergence to zero of continuous linear maps is preserved under set addition. -/
theorem TendstoUniformlyZeroOn.add_set {Y Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y →L[ℝ] Z} {A B : Set Y} (hgA : TendstoUniformlyZeroOn (fun n y ↦ g n y) A)
    (hgB : TendstoUniformlyZeroOn (fun n y ↦ g n y) B) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) (A + B) := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := hgA (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hgB (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, ?_⟩
  rintro n hn _ ⟨a, ha, b, hb, rfl⟩
  dsimp only; rw [map_add]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hN₁ n ((le_max_left _ _).trans hn) a ha)
    (hN₂ n ((le_max_right _ _).trans hn) b hb)).trans_eq (add_halves ε))

/-- Uniform convergence to zero of continuous linear maps is preserved under set scaling. -/
theorem TendstoUniformlyZeroOn.smul_set {Y Z : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y →L[ℝ] Z} {A : Set Y} (hg : TendstoUniformlyZeroOn (fun n y ↦ g n y) A) (c : ℝ) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) (c • A) := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := (hg.smul c) ε hε
  refine ⟨N, ?_⟩
  rintro n hn _ ⟨a, ha, rfl⟩; simpa only [map_smul] using hN n hn a ha

/-- Uniform convergence to zero on a nonempty set is equivalent to `sSup` of the norms converging
to zero, assuming the norms are bounded above on `A` for each index. -/
theorem tendstoUniformlyZeroOn_iff_tendsto_sSup {Y Z : Type*} [SeminormedAddCommGroup Z]
    {g : ℕ → Y → Z} {A : Set Y} (hAne : A.Nonempty)
    (hbdd : ∀ n, BddAbove ((fun y ↦ ‖g n y‖) '' A)) :
    TendstoUniformlyZeroOn g A ↔
      Filter.Tendsto (fun n ↦ sSup ((fun y ↦ ‖g n y‖) '' A)) Filter.atTop (nhds 0) := by
  constructor
  · intro hg; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε); obtain ⟨y₀, hy₀⟩ := hAne
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnonneg : 0 ≤ sSup ((fun y ↦ ‖g n y‖) '' A) :=
      (norm_nonneg (g n y₀)).trans (le_csSup (hbdd n) ⟨y₀, hy₀, rfl⟩)
    have hle : sSup ((fun y ↦ ‖g n y‖) '' A) ≤ ε / 2 :=
      csSup_le ⟨‖g n y₀‖, y₀, hy₀, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact (hN n hn y hy).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; exact hle.trans_lt (half_lt_self hε)
  · intro h ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
    refine ⟨N, fun n hn y hy ↦ ?_⟩
    have hdist := hN n hn; rw [Real.dist_eq, sub_zero] at hdist
    exact (le_csSup (hbdd n) ⟨y, hy, rfl⟩).trans_lt ((le_abs_self _).trans_lt hdist)

/-- For continuous linear maps on a nonempty bounded set, uniform convergence to zero is
equivalent to `sSup` of the norms converging to zero. -/
theorem tendstoUniformlyZeroOn_clm_iff_tendsto_sSup {Y Z : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ℕ → Y →L[ℝ] Z} {A : Set Y} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) A ↔
      Filter.Tendsto (fun n ↦ sSup ((fun y ↦ ‖g n y‖) '' A)) Filter.atTop (nhds 0) := by
  refine tendstoUniformlyZeroOn_iff_tendsto_sSup hAne fun n ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hAbdd
  refine ⟨‖g n‖ * C, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((g n).le_opNorm y).trans (mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _))

end UniformZero

/-! ### Section 2: Limited, Almost Limited, Dunford–Pettis, and Almost Dunford–Pettis Sets -/

section SetHelpers

private lemma isBounded_neg_set {Y : Type*} [SeminormedAddCommGroup Y] {A : Set Y}
    (hA : Bornology.IsBounded A) : Bornology.IsBounded (-A) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  exact isBounded_iff_forall_norm_le.mpr ⟨C, fun y hy ↦ by simpa only [norm_neg] using hC (-y) hy⟩

private lemma isBounded_add_set {Y : Type*} [SeminormedAddCommGroup Y] {A B : Set Y}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) : Bornology.IsBounded (A + B) := by
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp hA
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp hB
  refine isBounded_iff_forall_norm_le.mpr ⟨C₁ + C₂, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (norm_add_le a b).trans (add_le_add (hC₁ a ha) (hC₂ b hb))

private lemma isBounded_smul_set {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : ℝ) {A : Set Y} (hA : Bornology.IsBounded A) : Bornology.IsBounded (c • A) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * C, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC a ha) (norm_nonneg c)

private lemma isBounded_convexHull {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set Y} (hA : Bornology.IsBounded A) : Bornology.IsBounded (convexHull ℝ A) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Y)).mp hA
  exact (Metric.isBounded_closedBall (r := R)).subset (convexHull_min hR (convex_closedBall 0 R))

private lemma isBounded_convexHull_symm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set Y} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (closure (convexHull ℝ (A ∪ -A))) :=
  (isBounded_convexHull (hA.union (isBounded_neg_set hA))).closure

private lemma tendsto_toWeakDual_zero_iff {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℕ → StrongDual ℝ Y} :
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) ↔
      ∀ y : Y, Filter.Tendsto (fun n ↦ f n y) Filter.atTop (nhds 0) := by
  refine ⟨fun hf y ↦ ?_, fun h ↦ tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun y ↦ h y⟩
  change Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n) y)
    Filter.atTop (nhds ((0 : WeakDual ℝ Y) y))
  exact ((WeakDual.eval_continuous y).tendsto 0).comp hf

private lemma tendsto_toWeakSpace_zero_eval {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℕ → StrongDual ℝ Y}
    (hf : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n)) Filter.atTop (nhds 0))
    (Φ : StrongDual ℝ (StrongDual ℝ Y)) :
    Filter.Tendsto (fun n ↦ Φ (f n)) Filter.atTop (nhds 0) := by
  have hf0 : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n))
      Filter.atTop (nhds (toWeakSpace ℝ (StrongDual ℝ Y) 0)) := by rwa [map_zero]
  simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto
    (𝕜 := ℝ) (E := StrongDual ℝ Y) (x := 0)).mp hf0 Φ

private lemma tendsto_toWeakDual_zero_of_toWeakSpace {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℕ → StrongDual ℝ Y}
    (hf : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) :=
  tendsto_toWeakDual_zero_iff.mpr fun y ↦ by
    simpa using tendsto_toWeakSpace_zero_eval hf (NormedSpace.inclusionInDoubleDual ℝ Y y)

private lemma tendsto_toWeakSpace_precomp {Y Z : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] (T : Y →L[ℝ] Z)
    {f : ℕ → StrongDual ℝ Z}
    (hf : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Z) (f n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (ContinuousLinearMap.precomp ℝ T (f n)))
      Filter.atTop (nhds 0) := by
  have h0 := ((WeakSpace.map (ContinuousLinearMap.precomp ℝ T)).continuous.tendsto 0).comp hf
  rw [map_zero] at h0
  exact h0.congr fun _ ↦ rfl

private lemma tendstoUniformlyZeroOn_of_isCompact_closure_of_bdd_pointwise
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set Y} (hA : IsCompact (closure A)) {f : ℕ → StrongDual ℝ Y}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hpt : ∀ z : Y, Filter.Tendsto (fun n ↦ f n z) Filter.atTop (nhds 0)) :
    TendstoUniformlyZeroOn (fun n y ↦ f n y) A := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hfM : ∀ n, ‖f n‖ ≤ M := fun n ↦ (hM₀ (f n) (mem_range_self n)).trans (le_max_left M₀ 1)
  intro ε hε
  obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp
    (hA.totallyBounded.subset subset_closure) (ε / (2 * M)) (by positivity)
  have hev : ∀ᶠ n in Filter.atTop, ∀ z ∈ t, ‖f n z‖ < ε / 2 :=
    ht_fin.eventually_all.mpr fun z _ ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using
        (hpt z).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (hcov hy)
  rw [Metric.mem_ball, dist_eq_norm] at hyz
  have hdiff : ‖f n (y - z)‖ < ε / 2 :=
    ((f n).le_opNorm (y - z)).trans_lt <|
      (mul_le_mul_of_nonneg_right (hfM n) (norm_nonneg _)).trans_lt <|
        (mul_lt_mul_of_pos_left hyz hMpos).trans_eq (by field_simp)
  calc ‖f n y‖ = ‖f n (y - z) + f n z‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖f n (y - z)‖ + ‖f n z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff (hN n hn z hzt)
    _ = ε := add_halves ε

end SetHelpers

section SetDefs

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- A bounded subset `A` of a normed space `Y` is *limited* if every weak*-null sequence in
`StrongDual ℝ Y` converges uniformly to `0` on `A`. -/
def IsLimitedSet (A : Set Y) : Prop :=
  Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ Y,
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) →
      TendstoUniformlyZeroOn (fun n y ↦ f n y) A

lemma isLimitedSet_def (A : Set Y) : IsLimitedSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ Y,
      Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) →
        TendstoUniformlyZeroOn (fun n y ↦ f n y) A := Iff.rfl

@[simp, grind =]
lemma isLimitedSet_iff {A : Set Y} : IsLimitedSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ Y,
      Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) →
        TendstoUniformlyZeroOn (fun n y ↦ f n y) A := Iff.rfl

/-- A bounded subset `A` of a normed Riesz space `F` is *almost limited* if every disjoint
weak*-null sequence in `OrderedDual F` converges uniformly to `0` on `A`. -/
def IsAlmostLimitedSet (A : Set F) : Prop :=
  Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n)))
      Filter.atTop (nhds 0) →
    TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) A

lemma isAlmostLimitedSet_def (A : Set F) : IsAlmostLimitedSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
      Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n)))
        Filter.atTop (nhds 0) →
      TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) A := Iff.rfl

@[simp, grind =]
lemma isAlmostLimitedSet_iff {A : Set F} : IsAlmostLimitedSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
      Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n)))
        Filter.atTop (nhds 0) →
      TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) A := Iff.rfl

/-- A bounded subset `A` of a normed space `Y` is a *Dunford–Pettis set* if every weakly null
sequence in `StrongDual ℝ Y` converges uniformly to `0` on `A`. -/
def IsDunfordPettisSet (A : Set Y) : Prop :=
  Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ Y,
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n)) Filter.atTop (nhds 0) →
      TendstoUniformlyZeroOn (fun n y ↦ f n y) A

lemma isDunfordPettisSet_def (A : Set Y) : IsDunfordPettisSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ Y,
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n)) Filter.atTop (nhds 0) →
        TendstoUniformlyZeroOn (fun n y ↦ f n y) A := Iff.rfl

@[simp, grind =]
lemma isDunfordPettisSet_iff {A : Set Y} : IsDunfordPettisSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → StrongDual ℝ Y,
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n)) Filter.atTop (nhds 0) →
        TendstoUniformlyZeroOn (fun n y ↦ f n y) A := Iff.rfl

/-- A bounded subset `A` of a normed Riesz space `F` is an *almost Dunford–Pettis set* if every
disjoint weakly null sequence in `OrderedDual F` converges uniformly to `0` on `A`. -/
def IsAlmostDunfordPettisSet (A : Set F) : Prop :=
  Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
      Filter.atTop (nhds 0) →
    TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) A

lemma isAlmostDunfordPettisSet_def (A : Set F) : IsAlmostDunfordPettisSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
        Filter.atTop (nhds 0) →
      TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) A := Iff.rfl

@[simp, grind =]
lemma isAlmostDunfordPettisSet_iff {A : Set F} : IsAlmostDunfordPettisSet A ↔
    Bornology.IsBounded A ∧ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
        Filter.atTop (nhds 0) →
      TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) A := Iff.rfl

end SetDefs

section SetInclusions

/-- Every limited set is a Dunford–Pettis set. -/
theorem IsLimitedSet.isDunfordPettisSet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set Y} (hA : IsLimitedSet A) : IsDunfordPettisSet A :=
  ⟨hA.1, fun f hf ↦ hA.2 f (tendsto_toWeakDual_zero_of_toWeakSpace hf)⟩

/-- Every limited set in a normed Riesz space is almost limited. -/
theorem IsLimitedSet.isAlmostLimitedSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] {A : Set F}
    (hA : IsLimitedSet A) : IsAlmostLimitedSet A :=
  ⟨hA.1, fun f _ hf ↦ hA.2 (fun n ↦ OrderedDual.ofOrderedDual (f n)) hf⟩

/-- Every Dunford–Pettis set in a normed Riesz space is almost Dunford–Pettis. -/
theorem IsDunfordPettisSet.isAlmostDunfordPettisSet {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {A : Set F} (hA : IsDunfordPettisSet A) : IsAlmostDunfordPettisSet A :=
  ⟨hA.1, fun f _ hf ↦ hA.2 (fun n ↦ OrderedDual.ofOrderedDual (f n)) hf⟩

/-- Every almost limited set in a normed Riesz space is almost Dunford–Pettis. -/
theorem IsAlmostLimitedSet.isAlmostDunfordPettisSet {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {A : Set F} (hA : IsAlmostLimitedSet A) : IsAlmostDunfordPettisSet A :=
  ⟨hA.1, fun f hd hf ↦ hA.2 f hd (tendsto_toWeakDual_zero_of_toWeakSpace hf)⟩

end SetInclusions

section SetStability

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

theorem IsLimitedSet.isBounded {A : Set Y} (hA : IsLimitedSet A) : Bornology.IsBounded A := hA.1

/-- The empty set is limited. -/
theorem isLimitedSet_empty : IsLimitedSet (∅ : Set Y) :=
  ⟨Bornology.isBounded_empty, fun f _ ↦ tendstoUniformlyZeroOn_empty (fun n y ↦ f n y)⟩

/-- Every singleton set is limited. -/
theorem isLimitedSet_singleton (y : Y) : IsLimitedSet ({y} : Set Y) := by
  refine ⟨Bornology.isBounded_singleton, fun f hf ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_toWeakDual_zero_iff.mp hf y) ε hε
  exact ⟨N, fun n hn z hz ↦ by rw [mem_singleton_iff.mp hz]; simpa [Real.dist_eq] using hN n hn⟩

/-- Subsets of limited sets are limited. -/
theorem IsLimitedSet.subset {A₁ A₂ : Set Y} (hsub : A₁ ⊆ A₂) (hA₂ : IsLimitedSet A₂) :
    IsLimitedSet A₁ := ⟨hA₂.1.subset hsub, fun f hf ↦ (hA₂.2 f hf).mono hsub⟩

/-- Finite unions of limited sets are limited. -/
theorem IsLimitedSet.union {A₁ A₂ : Set Y} (hA₁ : IsLimitedSet A₁) (hA₂ : IsLimitedSet A₂) :
    IsLimitedSet (A₁ ∪ A₂) :=
  ⟨hA₁.1.union hA₂.1, fun f hf ↦ (hA₁.2 f hf).union (hA₂.2 f hf)⟩

/-- Negatives of limited sets are limited. -/
theorem IsLimitedSet.neg {A : Set Y} (hA : IsLimitedSet A) : IsLimitedSet (-A) :=
  ⟨isBounded_neg_set hA.1, fun f hf ↦ (hA.2 f hf).neg_set⟩

/-- Sums of limited sets are limited. -/
theorem IsLimitedSet.add {A B : Set Y} (hA : IsLimitedSet A) (hB : IsLimitedSet B) :
    IsLimitedSet (A + B) :=
  ⟨isBounded_add_set hA.1 hB.1, fun f hf ↦ (hA.2 f hf).add_set (hB.2 f hf)⟩

/-- Scalar multiples of limited sets are limited. -/
theorem IsLimitedSet.smul {A : Set Y} (hA : IsLimitedSet A) (c : ℝ) : IsLimitedSet (c • A) :=
  ⟨isBounded_smul_set c hA.1, fun f hf ↦ (hA.2 f hf).smul_set c⟩

/-- Closures of limited sets are limited. -/
theorem IsLimitedSet.closure {A : Set Y} (hA : IsLimitedSet A) : IsLimitedSet (_root_.closure A) :=
  ⟨hA.1.closure, fun f hf ↦ (hA.2 f hf).closure fun n ↦ (f n).continuous⟩

/-- Convex hulls of limited sets are limited. -/
theorem IsLimitedSet.convexHull {A : Set Y} (hA : IsLimitedSet A) :
    IsLimitedSet (_root_.convexHull ℝ A) :=
  ⟨isBounded_convexHull hA.1, fun f hf ↦ (hA.2 f hf).convexHull⟩

/-- Closed convex circled hulls of limited sets are limited. -/
theorem IsLimitedSet.convexHull_symm {A : Set Y} (hA : IsLimitedSet A) :
    IsLimitedSet (_root_.closure (_root_.convexHull ℝ (A ∪ -A))) :=
  ⟨isBounded_convexHull_symm hA.1, fun f hf ↦ (hA.2 f hf).convexHull_symm⟩

/-- Continuous linear images of limited sets are limited. -/
theorem IsLimitedSet.image_clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Set Y} (hA : IsLimitedSet A) (T : Y →L[ℝ] Z) : IsLimitedSet (T '' A) := by
  refine ⟨T.lipschitzWith.isBounded_image hA.1, fun f hf ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 (fun n ↦ (f n).comp T)
    (tendsto_toWeakDual_zero_iff.mpr fun x ↦ tendsto_toWeakDual_zero_iff.mp hf (T x)) ε hε
  refine ⟨N, ?_⟩; rintro n hn _ ⟨x, hx, rfl⟩; exact hN n hn x hx

theorem IsAlmostLimitedSet.isBounded {A : Set F} (hA : IsAlmostLimitedSet A) :
    Bornology.IsBounded A := hA.1

/-- The empty set is almost limited. -/
theorem isAlmostLimitedSet_empty : IsAlmostLimitedSet (∅ : Set F) :=
  ⟨Bornology.isBounded_empty,
   fun f _ _ ↦ tendstoUniformlyZeroOn_empty (fun n y ↦ OrderedDual.ofOrderedDual (f n) y)⟩

/-- Every singleton set is almost limited. -/
theorem isAlmostLimitedSet_singleton (y : F) : IsAlmostLimitedSet ({y} : Set F) :=
  (isLimitedSet_singleton y).isAlmostLimitedSet

/-- Subsets of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.subset {A₁ A₂ : Set F} (hsub : A₁ ⊆ A₂)
    (hA₂ : IsAlmostLimitedSet A₂) : IsAlmostLimitedSet A₁ :=
  ⟨hA₂.1.subset hsub, fun f hd hf ↦ (hA₂.2 f hd hf).mono hsub⟩

/-- Finite unions of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.union {A₁ A₂ : Set F} (hA₁ : IsAlmostLimitedSet A₁)
    (hA₂ : IsAlmostLimitedSet A₂) : IsAlmostLimitedSet (A₁ ∪ A₂) :=
  ⟨hA₁.1.union hA₂.1, fun f hd hf ↦ (hA₁.2 f hd hf).union (hA₂.2 f hd hf)⟩

/-- Negatives of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.neg {A : Set F} (hA : IsAlmostLimitedSet A) : IsAlmostLimitedSet (-A) :=
  ⟨isBounded_neg_set hA.1, fun f hd hf ↦ (hA.2 f hd hf).neg_set⟩

/-- Sums of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.add {A B : Set F} (hA : IsAlmostLimitedSet A)
    (hB : IsAlmostLimitedSet B) : IsAlmostLimitedSet (A + B) :=
  ⟨isBounded_add_set hA.1 hB.1, fun f hd hf ↦ (hA.2 f hd hf).add_set (hB.2 f hd hf)⟩

/-- Scalar multiples of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.smul {A : Set F} (hA : IsAlmostLimitedSet A) (c : ℝ) :
    IsAlmostLimitedSet (c • A) :=
  ⟨isBounded_smul_set c hA.1, fun f hd hf ↦ (hA.2 f hd hf).smul_set c⟩

/-- Closures of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.closure {A : Set F} (hA : IsAlmostLimitedSet A) :
    IsAlmostLimitedSet (_root_.closure A) :=
  ⟨hA.1.closure, fun f hd hf ↦
    (hA.2 f hd hf).closure fun n ↦ (OrderedDual.ofOrderedDual (f n)).continuous⟩

/-- Convex hulls of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.convexHull {A : Set F} (hA : IsAlmostLimitedSet A) :
    IsAlmostLimitedSet (_root_.convexHull ℝ A) :=
  ⟨isBounded_convexHull hA.1, fun f hd hf ↦ (hA.2 f hd hf).convexHull⟩

/-- Closed convex circled hulls of almost limited sets are almost limited. -/
theorem IsAlmostLimitedSet.convexHull_symm {A : Set F} (hA : IsAlmostLimitedSet A) :
    IsAlmostLimitedSet (_root_.closure (_root_.convexHull ℝ (A ∪ -A))) :=
  ⟨isBounded_convexHull_symm hA.1, fun f hd hf ↦ (hA.2 f hd hf).convexHull_symm⟩

theorem IsDunfordPettisSet.isBounded {A : Set Y} (hA : IsDunfordPettisSet A) :
    Bornology.IsBounded A := hA.1

/-- The empty set is a Dunford–Pettis set. -/
theorem isDunfordPettisSet_empty : IsDunfordPettisSet (∅ : Set Y) :=
  ⟨Bornology.isBounded_empty, fun f _ ↦ tendstoUniformlyZeroOn_empty (fun n y ↦ f n y)⟩

/-- Every singleton set is a Dunford–Pettis set. -/
theorem isDunfordPettisSet_singleton (y : Y) : IsDunfordPettisSet ({y} : Set Y) :=
  (isLimitedSet_singleton y).isDunfordPettisSet

/-- Subsets of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.subset {A₁ A₂ : Set Y} (hsub : A₁ ⊆ A₂)
    (hA₂ : IsDunfordPettisSet A₂) : IsDunfordPettisSet A₁ :=
  ⟨hA₂.1.subset hsub, fun f hf ↦ (hA₂.2 f hf).mono hsub⟩

/-- Finite unions of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.union {A₁ A₂ : Set Y} (hA₁ : IsDunfordPettisSet A₁)
    (hA₂ : IsDunfordPettisSet A₂) : IsDunfordPettisSet (A₁ ∪ A₂) :=
  ⟨hA₁.1.union hA₂.1, fun f hf ↦ (hA₁.2 f hf).union (hA₂.2 f hf)⟩

/-- Negatives of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.neg {A : Set Y} (hA : IsDunfordPettisSet A) : IsDunfordPettisSet (-A) :=
  ⟨isBounded_neg_set hA.1, fun f hf ↦ (hA.2 f hf).neg_set⟩

/-- Sums of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.add {A B : Set Y} (hA : IsDunfordPettisSet A)
    (hB : IsDunfordPettisSet B) : IsDunfordPettisSet (A + B) :=
  ⟨isBounded_add_set hA.1 hB.1, fun f hf ↦ (hA.2 f hf).add_set (hB.2 f hf)⟩

/-- Scalar multiples of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.smul {A : Set Y} (hA : IsDunfordPettisSet A) (c : ℝ) :
    IsDunfordPettisSet (c • A) :=
  ⟨isBounded_smul_set c hA.1, fun f hf ↦ (hA.2 f hf).smul_set c⟩

/-- Closures of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.closure {A : Set Y} (hA : IsDunfordPettisSet A) :
    IsDunfordPettisSet (_root_.closure A) :=
  ⟨hA.1.closure, fun f hf ↦ (hA.2 f hf).closure fun n ↦ (f n).continuous⟩

/-- Convex hulls of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.convexHull {A : Set Y} (hA : IsDunfordPettisSet A) :
    IsDunfordPettisSet (_root_.convexHull ℝ A) :=
  ⟨isBounded_convexHull hA.1, fun f hf ↦ (hA.2 f hf).convexHull⟩

/-- Closed convex circled hulls of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.convexHull_symm {A : Set Y} (hA : IsDunfordPettisSet A) :
    IsDunfordPettisSet (_root_.closure (_root_.convexHull ℝ (A ∪ -A))) :=
  ⟨isBounded_convexHull_symm hA.1, fun f hf ↦ (hA.2 f hf).convexHull_symm⟩

/-- Continuous linear images of Dunford–Pettis sets are Dunford–Pettis sets. -/
theorem IsDunfordPettisSet.image_clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Set Y} (hA : IsDunfordPettisSet A) (T : Y →L[ℝ] Z) : IsDunfordPettisSet (T '' A) := by
  refine ⟨T.lipschitzWith.isBounded_image hA.1, fun f hf ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 (fun n ↦ ContinuousLinearMap.precomp ℝ T (f n))
    (tendsto_toWeakSpace_precomp T hf) ε hε
  refine ⟨N, ?_⟩; rintro n hn _ ⟨x, hx, rfl⟩; exact hN n hn x hx

theorem IsAlmostDunfordPettisSet.isBounded {A : Set F} (hA : IsAlmostDunfordPettisSet A) :
    Bornology.IsBounded A := hA.1

/-- The empty set is an almost Dunford–Pettis set. -/
theorem isAlmostDunfordPettisSet_empty : IsAlmostDunfordPettisSet (∅ : Set F) :=
  ⟨Bornology.isBounded_empty,
   fun f _ _ ↦ tendstoUniformlyZeroOn_empty (fun n y ↦ OrderedDual.ofOrderedDual (f n) y)⟩

/-- Every singleton set is an almost Dunford–Pettis set. -/
theorem isAlmostDunfordPettisSet_singleton (y : F) : IsAlmostDunfordPettisSet ({y} : Set F) :=
  (isDunfordPettisSet_singleton y).isAlmostDunfordPettisSet

/-- Subsets of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.subset {A₁ A₂ : Set F} (hsub : A₁ ⊆ A₂)
    (hA₂ : IsAlmostDunfordPettisSet A₂) : IsAlmostDunfordPettisSet A₁ :=
  ⟨hA₂.1.subset hsub, fun f hd hf ↦ (hA₂.2 f hd hf).mono hsub⟩

/-- Finite unions of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.union {A₁ A₂ : Set F} (hA₁ : IsAlmostDunfordPettisSet A₁)
    (hA₂ : IsAlmostDunfordPettisSet A₂) : IsAlmostDunfordPettisSet (A₁ ∪ A₂) :=
  ⟨hA₁.1.union hA₂.1, fun f hd hf ↦ (hA₁.2 f hd hf).union (hA₂.2 f hd hf)⟩

/-- Negatives of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.neg {A : Set F} (hA : IsAlmostDunfordPettisSet A) :
    IsAlmostDunfordPettisSet (-A) :=
  ⟨isBounded_neg_set hA.1, fun f hd hf ↦ (hA.2 f hd hf).neg_set⟩

/-- Sums of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.add {A B : Set F} (hA : IsAlmostDunfordPettisSet A)
    (hB : IsAlmostDunfordPettisSet B) : IsAlmostDunfordPettisSet (A + B) :=
  ⟨isBounded_add_set hA.1 hB.1, fun f hd hf ↦ (hA.2 f hd hf).add_set (hB.2 f hd hf)⟩

/-- Scalar multiples of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.smul {A : Set F} (hA : IsAlmostDunfordPettisSet A) (c : ℝ) :
    IsAlmostDunfordPettisSet (c • A) :=
  ⟨isBounded_smul_set c hA.1, fun f hd hf ↦ (hA.2 f hd hf).smul_set c⟩

/-- Closures of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.closure {A : Set F} (hA : IsAlmostDunfordPettisSet A) :
    IsAlmostDunfordPettisSet (_root_.closure A) :=
  ⟨hA.1.closure, fun f hd hf ↦
    (hA.2 f hd hf).closure fun n ↦ (OrderedDual.ofOrderedDual (f n)).continuous⟩

/-- Convex hulls of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.convexHull {A : Set F} (hA : IsAlmostDunfordPettisSet A) :
    IsAlmostDunfordPettisSet (_root_.convexHull ℝ A) :=
  ⟨isBounded_convexHull hA.1, fun f hd hf ↦ (hA.2 f hd hf).convexHull⟩

/-- Closed convex circled hulls of almost Dunford–Pettis sets are almost Dunford–Pettis sets. -/
theorem IsAlmostDunfordPettisSet.convexHull_symm {A : Set F} (hA : IsAlmostDunfordPettisSet A) :
    IsAlmostDunfordPettisSet (_root_.closure (_root_.convexHull ℝ (A ∪ -A))) :=
  ⟨isBounded_convexHull_symm hA.1, fun f hd hf ↦ (hA.2 f hd hf).convexHull_symm⟩

end SetStability

section SetRelations

private lemma surjective_inclusionInDoubleDual_strongDual {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Y)) := by
  intro Φ; refine ⟨Φ.comp (NormedSpace.inclusionInDoubleDual ℝ Y), ?_⟩
  ext g; obtain ⟨y, rfl⟩ := hY g; rfl

/-- In a Banach space, every relatively compact set is limited. -/
theorem isLimitedSet_of_isCompact_closure {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {A : Set Y} (hA : IsCompact (closure A)) : IsLimitedSet A := by
  refine ⟨hA.isBounded.subset subset_closure, fun f hf ↦ ?_⟩
  have hbdd : Bornology.IsBounded (Set.range f) :=
    (WeakDual.isBounded_iff_isVonNBounded.mpr
      (hf.isCompact_insert_range.isVonNBounded ℝ)).subset (subset_insert _ _)
  exact tendstoUniformlyZeroOn_of_isCompact_closure_of_bdd_pointwise hA hbdd
    (tendsto_toWeakDual_zero_iff.mp hf)

/-- Every relatively compact set in a normed space is a Dunford–Pettis set. -/
theorem isDunfordPettisSet_of_isCompact_closure {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {A : Set Y} (hA : IsCompact (closure A)) : IsDunfordPettisSet A := by
  refine ⟨hA.isBounded.subset subset_closure, fun f hf ↦ ?_⟩
  have hf0 : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n))
      Filter.atTop (nhds (toWeakSpace ℝ (StrongDual ℝ Y) 0)) := by rwa [map_zero]
  exact tendstoUniformlyZeroOn_of_isCompact_closure_of_bdd_pointwise hA
    hf0.isBounded_range_of_toWeakSpace fun z ↦ by
      simpa using tendsto_toWeakSpace_zero_eval hf (NormedSpace.inclusionInDoubleDual ℝ Y z)

/-- If the canonical bidual image of `A` is limited in the bidual, then `A` is a Dunford–Pettis
set. -/
theorem isDunfordPettisSet_of_isLimitedSet_inclusionInDoubleDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}
    (hJA : IsLimitedSet (NormedSpace.inclusionInDoubleDual ℝ X '' A)) :
    IsDunfordPettisSet A := by
  refine ⟨?_, fun f hf ε hε ↦ ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hJA.1
    exact isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx ↦
      ((NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x).symm.trans_le
        (hC _ (mem_image_of_mem _ hx))⟩
  · let Φ : ℕ → StrongDual ℝ (StrongDual ℝ (StrongDual ℝ X)) :=
      fun n ↦ NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X) (f n)
    have hΦ : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (Φ n)) Filter.atTop (nhds 0) :=
      tendsto_toWeakDual_zero_iff.mpr fun Ψ ↦ by simpa [Φ] using tendsto_toWeakSpace_zero_eval hf Ψ
    obtain ⟨N, hN⟩ := hJA.2 Φ hΦ ε hε
    exact ⟨N, fun n hn x hx ↦ hN n hn _ (mem_image_of_mem _ hx)⟩

/-- In the dual of a reflexive normed space, weak* and weak convergence of sequences coincide. -/
theorem tendsto_toWeakDual_iff_tendsto_toWeakSpace_of_surjective_inclusionInDoubleDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {f : ℕ → StrongDual ℝ Y} :
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n)) Filter.atTop (nhds 0) := by
  refine ⟨fun hf ↦ ?_, tendsto_toWeakDual_zero_of_toWeakSpace⟩
  have h0 : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f n))
      Filter.atTop (nhds (toWeakSpace ℝ (StrongDual ℝ Y) 0)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto
      (𝕜 := ℝ) (E := StrongDual ℝ Y) (x := 0)).mpr fun Φ ↦ by
        obtain ⟨y, rfl⟩ := hY Φ; simpa using tendsto_toWeakDual_zero_iff.mp hf y
  rwa [map_zero] at h0

/-- In a reflexive normed space, Dunford–Pettis sets coincide with relatively compact sets. -/
theorem isDunfordPettisSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) {A : Set Y} :
    IsDunfordPettisSet A ↔ IsCompact (closure A) := by
  refine ⟨fun hA ↦ ?_, isDunfordPettisSet_of_isCompact_closure⟩
  have hA_cl := hA.closure
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  obtain ⟨a, φ, hφ, hw⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hY hA_cl.1) hu
  have hnorm_lim : Filter.Tendsto (fun n ↦ u (φ n)) Filter.atTop (nhds a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; by_contra hnot
    obtain ⟨s, hs, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hlarge : ∃ᶠ n in Filter.atTop, ε ≤ ‖u (φ n) - a‖ := hfreq.mono fun n hn ↦ by
      by_contra! h; exact hn (hball (by simpa [Real.norm_eq_abs] using h))
    obtain ⟨ψ, hψ, hψε⟩ := Filter.extraction_of_frequently_atTop hlarge
    choose f hf_norm hf_apply using fun k ↦ exists_dual_vector'' ℝ (u (φ (ψ k)) - a)
    obtain ⟨_, ⟨f₀, -, rfl⟩, σ, hσ, hg_lim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall
        (surjective_inclusionInDoubleDual_strongDual hY) 0 1)
      (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ Y) (f k))
      fun k ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hf_norm k))
    let g : ℕ → StrongDual ℝ Y := fun k ↦ f (σ k) - f₀
    have hg_weak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g k))
        Filter.atTop (nhds 0) := by
      simpa [g] using hg_lim.sub_const (toWeakSpace ℝ (StrongDual ℝ Y) f₀)
    have h1 : Filter.Tendsto (fun k ↦ g k (u (φ (ψ (σ k))))) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := hA_cl.2 g hg_weak δ hδ
      exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk _ (hu (φ (ψ (σ k))))⟩
    have h2 : Filter.Tendsto (fun k ↦ g k a) Filter.atTop (nhds 0) := by
      simpa using tendsto_toWeakSpace_zero_eval hg_weak (NormedSpace.inclusionInDoubleDual ℝ Y a)
    have h3 : Filter.Tendsto (fun k ↦ f₀ (u (φ (ψ (σ k))) - a)) Filter.atTop (nhds 0) := by
      have hw' := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (hw.comp (hψ.comp hσ).tendsto_atTop) f₀
      simpa [map_sub, sub_self] using hw'.sub_const (f₀ a)
    have h123 := (h1.sub h2).add h3; rw [sub_self, add_zero] at h123
    have hsum : Filter.Tendsto (fun k ↦ ‖u (φ (ψ (σ k))) - a‖) Filter.atTop (nhds 0) :=
      h123.congr fun k ↦ by
        have hk : f (σ k) (u (φ (ψ (σ k))) - a) = ‖u (φ (ψ (σ k))) - a‖ := by
          simpa using hf_apply (σ k)
        simp only [g, sub_apply, map_sub] at hk ⊢; linarith
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hsum ε hε
    have hkk := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hkk
    exact (hψε (σ k)).not_gt hkk
  exact ⟨a, isClosed_closure.mem_of_tendsto hnorm_lim (Eventually.of_forall fun n ↦ hu (φ n)),
    φ, hφ, hnorm_lim⟩

/-- In a reflexive normed space, limited sets coincide with relatively compact sets. -/
theorem isLimitedSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) {A : Set Y} :
    IsLimitedSet A ↔ IsCompact (closure A) := by
  let _ : CompleteSpace Y :=
    ((NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).isometry.isUniformInducing.completeSpace_congr
      hY).2 inferInstance
  exact ⟨fun hA ↦
      (isDunfordPettisSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual hY).mp
        hA.isDunfordPettisSet,
    isLimitedSet_of_isCompact_closure⟩

/-- In a reflexive normed space, limited sets coincide with Dunford–Pettis sets. -/
theorem isLimitedSet_iff_isDunfordPettisSet_of_surjective_inclusionInDoubleDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) {A : Set Y} :
    IsLimitedSet A ↔ IsDunfordPettisSet A :=
  (isLimitedSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual hY).trans
    (isDunfordPettisSet_iff_isCompact_closure_of_surjective_inclusionInDoubleDual hY).symm

end SetRelations

/-! ### Section 3: Concrete Witnesses -/

section Witnesses

/-- Concrete witness: `{(1, 0), (0, 1)}` is a disjoint bounded subset of `ℝ × ℝ`. -/
theorem isDisjointBounded_pair_real_prod :
    IsDisjointBounded ({((1, 0) : ℝ × ℝ), (0, 1)} : Set (ℝ × ℝ)) := by
  refine ⟨?_, (Set.toFinite _).isBounded⟩
  rintro x y (rfl | hx) (rfl | hy) hne
  · exact absurd rfl hne
  · rw [mem_singleton_iff.mp hy, VectorLattice.disjoint_iff]
    exact Prod.ext (by change min |(1 : ℝ)| |(0 : ℝ)| = 0; norm_num)
      (by change min |(0 : ℝ)| |(1 : ℝ)| = 0; norm_num)
  · rw [mem_singleton_iff.mp hx, VectorLattice.disjoint_iff]
    exact Prod.ext (by change min |(0 : ℝ)| |(1 : ℝ)| = 0; norm_num)
      (by change min |(1 : ℝ)| |(0 : ℝ)| = 0; norm_num)
  · exact absurd ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm) hne

/-- Concrete witness: the closed unit ball of `ℝ` is limited. -/
theorem isLimitedSet_closedBall_real : IsLimitedSet (Metric.closedBall (0 : ℝ) 1) :=
  isLimitedSet_of_isCompact_closure
    (by simpa [Metric.isClosed_closedBall.closure_eq] using isCompact_closedBall (0 : ℝ) 1)

end Witnesses

end Papers.arxiv_2401_08792
