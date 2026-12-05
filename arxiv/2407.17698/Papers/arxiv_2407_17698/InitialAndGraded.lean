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
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2407_17698.ClosedAndMinGen

import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Denumerable

/-!
# Graded, Semigraded, Initial, Free Magmas, and Direct Products

Formalization under standard Lean axioms of Section 4 (*Graded, semigraded, initial and free
magmas*) and the direct-product freeness results of Section 5 (Theorem 5.12 and Example 5.13) of
Carles Cardó, *Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`
(`equi.tex`).

## Main declarations

- **Gradations and positive-integer counterexample**: `AddMagma.IsGraded`,
  `AddMagma.IsGraded.comap`, `AddEquiv.isGraded_iff`, `FreeAddMagma.isGraded`,
  `AddMagma.IsFree.isGraded`, `PNat.isGraded`, `PNat.not_isFree`.
- **Initial part $\mathfrak{I}(M)$ and initial magmas**:
  `AddMagma.indecSet_subset_of_closure_eq_top`, `AddMagma.initialSubmagma`, `AddMagma.IsInitial`,
  `AddEquiv.image_indecSet`, `AddEquiv.map_initialSubmagma`, `AddEquiv.isInitial_iff`,
  `FreeAddMagma.initialSubmagma_eq_top`, `FreeAddMagma.isInitial`, `AddMagma.IsFree.isInitial`,
  `AddMagma.isClosed_initialSubmagma`.
- **Level partition and freeness characterization via initiality**:
  `AddMagma.genLevel_indecSet_unique`, `AddMagma.pairwise_disjoint_genLevel_indecSet`,
  `AddMagma.freeToInitialSubmagma`, `AddMagma.initialSubmagmaEquivFree`,
  `AddMagma.mem_genLevel_indecSet_iff_pnatLength_eq`, `AddMagma.isFree_initialSubmagma`,
  `AddMagma.equivFreeOfIsInitial`, `AddMagma.isFree_iff_isInitial_and_isEquidec`.
- **Semigradations and four-way freeness equivalence**: `AddMagma.IsSemigraded`,
  `AddMagma.IsSemigraded.comap`, `AddEquiv.isSemigraded_iff`, `AddMagma.IsGraded.isSemigraded`,
  `AddMagma.IsSemigraded.isInitial`, `AddMagma.IsGraded.isInitial`,
  `AddMagma.isFree_iff_isEquidec_and_isGraded`, `AddMagma.isFree_iff_isEquidec_and_isSemigraded`,
  `AddMagma.tfae_isFree`.
- **Exponential magma $\mathbb{N}_\uparrow$ and right-constant boolean magma**: `PNatExpMagma`,
  `PNatExpMagma.instIsEquidecAddMagma`, `PNatExpMagma.isSemigraded`, `PNatExpMagma.isFree`,
  `PNatExpMagma.isGraded`, `PNatExpMagma.isIndecomposable_of_not_six_dvd`,
  `PNatExpMagma.infinite_indecSet`, `PNatExpMagma.not_exists_finite_closure_eq_top`,
  `BoolRightConstMagma`, `BoolRightConstMagma.indecSet_eq`, `BoolRightConstMagma.isInitial`,
  `BoolRightConstMagma.not_isSemigraded`, `BoolRightConstMagma.not_isGraded`.
- **Direct product of a free magma with an equidecomposable magma**: `FreeAddMagma.mapEquiv`,
  `instCountableFreeAddMagma`, `AddMagma.indecSet_prod`, `AddMagma.indecSet_prod_freeAddMagma`,
  `FreeAddMagma.isGraded_prod`, `FreeAddMagma.isInitial_prod`, `FreeAddMagma.prodEquidecEquiv`,
  `FreeAddMagma.isFree_prod_of_isEquidec`, `FreeAddMagma.prodPUnitEquiv`,
  `FreeAddMagma.prodEquivOfIndecSetEqEmpty`, `FreeAddMagma.prodFreeEquiv`,
  `FreeAddMagma.nonempty_prod_addEquiv_nat`, `AddMagma.prodPow`, `AddMagma.prodPowEquivPi`,
  `CyclicFreeAddMagma.isEmpty_addEquiv_prod_self`,
  `CyclicFreeAddMagma.nonempty_prod_self_addEquiv_nat`,
  `CyclicFreeAddMagma.nonempty_prodPow_addEquiv_nat`,
  `CyclicFreeAddMagma.nonempty_prod_three_addEquiv_nat`,
  `CyclicFreeAddMagma.nonempty_prodPow_addEquiv_prodPow`,
  `CyclicFreeAddMagma.isEmpty_addEquiv_prodPow`, `CyclicFreeAddMagma.nonempty_pi_addEquiv_nat`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`):
- Section 4 (`\label{GradSemiIniFree}`, lines 378–497):
  - Gradations and Example 4.1 (lines 382–386): `AddMagma.IsGraded`, `FreeAddMagma.isGraded`,
    `AddMagma.IsFree.isGraded`, `AddEquiv.isGraded_iff`, `PNat.isGraded`, `PNat.not_isFree`.
  - Remark 4.3 (`\label{ReIndecomposable}`, lines 401–402):
    `AddMagma.indecSet_subset_of_closure_eq_top`.
  - Definition 4.4 (lines 404–409): `AddMagma.initialSubmagma`, `AddMagma.IsInitial`,
    `AddEquiv.map_initialSubmagma`, `AddEquiv.isInitial_iff`,
    `FreeAddMagma.initialSubmagma_eq_top`, `FreeAddMagma.isInitial`,
    `AddMagma.isClosed_initialSubmagma`.
  - Theorem 4.5 (`\label{TeoInitEqui}`, lines 413–453):
    `AddMagma.pairwise_disjoint_genLevel_indecSet`, `AddMagma.initialSubmagmaEquivFree`,
    `AddMagma.isFree_initialSubmagma`, `AddMagma.equivFreeOfIsInitial`,
    `AddMagma.isFree_iff_isInitial_and_isEquidec`.
  - Definition 4.6 & Proposition 4.7 (`\label{PropImplications}`, lines 455–472):
    `AddMagma.IsSemigraded`, `AddMagma.IsGraded.isSemigraded`, `AddMagma.IsSemigraded.isInitial`.
  - Theorem 4.8 (`\label{CoroEquiva}`, lines 474–483): `AddMagma.tfae_isFree`,
    `AddMagma.isFree_iff_isEquidec_and_isGraded`, `AddMagma.isFree_iff_isEquidec_and_isSemigraded`.
  - Example 4.9 (lines 485–491): `PNatExpMagma`, `PNatExpMagma.instIsEquidecAddMagma`,
    `PNatExpMagma.isSemigraded`, `PNatExpMagma.isFree`,
    `PNatExpMagma.isIndecomposable_of_not_six_dvd`, `PNatExpMagma.infinite_indecSet`,
    `PNatExpMagma.not_exists_finite_closure_eq_top`.
  - Example 4.10 (lines 493–496): `BoolRightConstMagma`, `BoolRightConstMagma.isInitial`,
    `BoolRightConstMagma.not_isSemigraded`, `BoolRightConstMagma.not_isGraded`.
- Section 5 (Theorem 5.12 `\label{TeoProduct}` & Example 5.13, lines 659–686):
  - Indecomposable elements of a product (lines 664–665): `AddMagma.indecSet_prod`,
    `AddMagma.indecSet_prod_freeAddMagma`.
  - Theorem 5.12 (`\label{TeoProduct}`, lines 659–667): `FreeAddMagma.prodEquidecEquiv`,
    `FreeAddMagma.isFree_prod_of_isEquidec`.
  - Example 5.13 (1)–(3) (lines 669–686): `FreeAddMagma.prodPUnitEquiv`,
    `FreeAddMagma.prodEquivOfIndecSetEqEmpty`, `FreeAddMagma.prodFreeEquiv`,
    `CyclicFreeAddMagma.isEmpty_addEquiv_prod_self`,
    `CyclicFreeAddMagma.nonempty_prod_self_addEquiv_nat`,
    `CyclicFreeAddMagma.nonempty_prod_three_addEquiv_nat`,
    `CyclicFreeAddMagma.nonempty_prodPow_addEquiv_nat`,
    `CyclicFreeAddMagma.nonempty_pi_addEquiv_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17698

universe u v

/-! ### 1. Gradations and Positive Integers -/

namespace AddMagma

section Graded

variable {M N : Type*} [Add M] [Add N]

variable (M) in
/-- An additive magma `M` is graded if it admits an additive homomorphism `ℓ : M →ₙ+ ℕ+`. -/
def IsGraded : Prop := Nonempty (M →ₙ+ ℕ+)

variable (M) in
lemma isGraded_def : IsGraded M ↔ Nonempty (M →ₙ+ ℕ+) := Iff.rfl

/-- Pullback of a gradation along any additive homomorphism `f : M →ₙ+ N`. -/
theorem IsGraded.comap (h : IsGraded N) (f : M →ₙ+ N) : IsGraded M := let ⟨ℓ⟩ := h; ⟨ℓ.comp f⟩

/-- Transfer of `AddMagma.IsGraded` across an additive magma isomorphism. -/
theorem IsGraded.of_equiv (h : IsGraded M) (e : M ≃+ N) : IsGraded N := h.comap (e.symm : N →ₙ+ M)

end Graded
end AddMagma

/-- Invariance of `AddMagma.IsGraded` under additive magma isomorphism. -/
theorem AddEquiv.isGraded_iff {M N : Type*} [Add M] [Add N] (e : M ≃+ N) :
    AddMagma.IsGraded M ↔ AddMagma.IsGraded N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Every free additive magma `FreeAddMagma α` is graded via `FreeAddMagma.pnatLength`. -/
theorem FreeAddMagma.isGraded (α : Type*) : AddMagma.IsGraded (FreeAddMagma α) :=
  ⟨FreeAddMagma.pnatLength⟩

/-- Every free additive magma is graded. -/
theorem AddMagma.IsFree.isGraded {M : Type u} [Add M] (h : AddMagma.IsFree M) :
    AddMagma.IsGraded M := by
  obtain ⟨A, ⟨e⟩⟩ := (AddMagma.isFree_def M).mp h
  exact (FreeAddMagma.isGraded A).of_equiv e.symm

namespace PNat

/-- The positive integers `ℕ+` under addition form a graded magma via the identity homomorphism. -/
theorem isGraded : AddMagma.IsGraded ℕ+ := ⟨AddHom.id ℕ+⟩

private lemma not_isEquidecAddMagma_aux : ¬ IsEquidecAddMagma ℕ+ := fun h ↦ by
  have heq : (1 : ℕ+) = 2 := @IsEquidecAddMagma.left ℕ+ _ h 1 2 2 1 rfl
  exact absurd (congrArg Subtype.val heq) (by decide)

/-- Although `ℕ+` is graded, it is not a free additive magma. -/
theorem not_isFree : ¬ AddMagma.IsFree ℕ+ := fun h ↦ not_isEquidecAddMagma_aux h.isEquidecAddMagma

end PNat

/-! ### 2. Initial Part $\mathfrak{I}(M)$ and Initial Magmas -/

namespace AddMagma

section Initial

variable {M : Type*} [Add M]

/-- Every generating set `A` of an additive magma `M` contains all indecomposable elements
$M \setminus (M + M)$. -/
theorem indecSet_subset_of_closure_eq_top {A : Set M} (hA : AddSubsemigroup.closure A = ⊤) :
    indecSet M ⊆ A := by
  intro z hz
  have hmem : z ∈ AddSubsemigroup.closure A := hA.symm ▸ trivial
  induction hmem using AddSubsemigroup.closure_induction with
  | mem _ hw => exact hw
  | add x y _ _ _ _ => exact (not_isIndecomposable_add x y hz).elim

variable (M) in
/-- The initial part $\mathfrak{I}(M) = \langle M \setminus (M + M) \rangle$ of an additive magma
`M`, defined as the submagma generated by its indecomposable elements. -/
def initialSubmagma : AddSubsemigroup M := AddSubsemigroup.closure (indecSet M)

variable (M) in
lemma initialSubmagma_def : initialSubmagma M = AddSubsemigroup.closure (indecSet M) := rfl

variable (M) in
/-- All indecomposable elements belong to `initialSubmagma M`. -/
theorem subset_initialSubmagma : indecSet M ⊆ initialSubmagma M := AddSubsemigroup.subset_closure

/-- Every indecomposable element belongs to `initialSubmagma M`. -/
theorem IsIndecomposable.mem_initialSubmagma {z : M} (hz : IsIndecomposable z) :
    z ∈ initialSubmagma M := subset_initialSubmagma M hz

variable (M) in
@[simp] theorem initialSubmagma_subsingleton [Subsingleton M] : initialSubmagma M = ⊥ := by
  rw [initialSubmagma_def, indecSet_subsingleton, AddSubsemigroup.closure_empty]

variable (M) in
/-- An additive magma `M` is initial if it is generated entirely by its indecomposable elements,
i.e., $\mathfrak{I}(M) = M$. -/
def IsInitial : Prop := initialSubmagma M = ⊤

variable (M) in
lemma isInitial_def : IsInitial M ↔ initialSubmagma M = ⊤ := Iff.rfl

/-- An additive magma `M` is initial iff every element belongs to `initialSubmagma M`. -/
theorem isInitial_iff_forall_mem : IsInitial M ↔ ∀ x : M, x ∈ initialSubmagma M :=
  AddSubsemigroup.eq_top_iff' _

variable (M) in
/-- Every empty additive magma is initial. -/
theorem isInitial_of_isEmpty [IsEmpty M] : IsInitial M :=
  isInitial_iff_forall_mem.mpr fun x ↦ isEmptyElim x

variable (M) in
/-- In any equidecomposable magma `M`, the initial submagma $\mathfrak{I}(M)$ is closed downwards
under decompositions (`x + y ∈ initialSubmagma M → x ∈ initialSubmagma M ∧ y ∈ initialSubmagma M`).
-/
theorem isClosed_initialSubmagma [IsEquidecAddMagma M] :
    AddSubsemigroup.IsClosed (initialSubmagma M) := by
  rw [AddSubsemigroup.isClosed_def, isClosedSet_def]
  suffices ∀ z ∈ initialSubmagma M, ∀ x y : M, z = x + y →
      x ∈ initialSubmagma M ∧ y ∈ initialSubmagma M from fun x y hxy ↦ this (x + y) hxy x y rfl
  intro z hz; rw [initialSubmagma_def] at hz
  induction hz using AddSubsemigroup.closure_induction with
  | mem _ hw => rintro x y rfl; exact (not_isIndecomposable_add x y hw).elim
  | add _ _ hu hv _ _ =>
    intro x y hxy; obtain ⟨rfl, rfl⟩ := IsEquidecAddMagma.eq_of_add_eq_add hxy; exact ⟨hu, hv⟩

end Initial

end AddMagma

section AddEquivInitial

variable {M N : Type*} [Add M] [Add N]

/-- Additive equivalences map `indecSet M` bijectively onto `indecSet N`. -/
@[simp, grind =] theorem AddEquiv.image_indecSet (e : M ≃+ N) :
    e '' AddMagma.indecSet M = AddMagma.indecSet N := by
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (AddEquiv.isIndecomposable_iff e).mpr hx,
    fun hy ↦ ⟨e.symm y, (AddEquiv.isIndecomposable_iff e.symm).mpr hy, e.apply_symm_apply y⟩⟩

/-- Additive equivalences map the initial part of `M` onto the initial part of `N`. -/
@[simp, grind =] theorem AddEquiv.map_initialSubmagma (e : M ≃+ N) :
    (AddMagma.initialSubmagma M).map (e : M →ₙ+ N) = AddMagma.initialSubmagma N := by
  rw [AddMagma.initialSubmagma_def, AddMagma.initialSubmagma_def, AddHom.map_mclosure]
  exact congrArg AddSubsemigroup.closure (AddEquiv.image_indecSet e)

/-- Transfer of `AddMagma.IsInitial` across an additive magma isomorphism. -/
theorem AddMagma.IsInitial.of_equiv (h : AddMagma.IsInitial M) (e : M ≃+ N) :
    AddMagma.IsInitial N := by
  rw [AddMagma.isInitial_def] at h ⊢
  rw [← AddEquiv.map_initialSubmagma e, h, AddSubsemigroup.map_equiv_top]

/-- Invariance of `AddMagma.IsInitial` under additive magma isomorphism. -/
theorem AddEquiv.isInitial_iff (e : M ≃+ N) : AddMagma.IsInitial M ↔ AddMagma.IsInitial N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end AddEquivInitial

namespace FreeAddMagma

/-- The initial part of `FreeAddMagma α` is the whole magma `⊤`. -/
@[simp, grind =]
theorem initialSubmagma_eq_top (α : Type*) : AddMagma.initialSubmagma (FreeAddMagma α) = ⊤ := by
  rw [AddMagma.initialSubmagma_def, indecSet_eq_range_of, closure_range_of]

/-- Every free additive magma `FreeAddMagma α` is initial. -/
theorem isInitial (α : Type*) : AddMagma.IsInitial (FreeAddMagma α) := initialSubmagma_eq_top α

end FreeAddMagma

/-- Every free additive magma is initial. -/
theorem AddMagma.IsFree.isInitial {M : Type u} [Add M] (h : AddMagma.IsFree M) :
    AddMagma.IsInitial M := by
  obtain ⟨A, ⟨e⟩⟩ := (AddMagma.isFree_def M).mp h
  exact (FreeAddMagma.isInitial A).of_equiv e.symm

/-! ### 3. Level Partition and Freeness of Initial Equidecomposable Magmas -/

namespace AddMagma

section TeoInitEqui

/-- In an equidecomposable magma `M`, each element belongs to at most one iterated sum level
`genLevel (indecSet M) k` of the indecomposable elements. -/
theorem genLevel_indecSet_unique {M : Type*} [Add M] [IsEquidecAddMagma M] {i j : ℕ+} {x : M}
    (hi : x ∈ genLevel (indecSet M) i) (hj : x ∈ genLevel (indecSet M) j) : i = j := by
  induction i using PNat.strongInductionOn generalizing j x with
  | _ i ih =>
    rcases eq_or_lt_of_le (one_le : 1 ≤ i) with rfl | hi_gt
    · rw [genLevel_one] at hi
      rcases eq_or_lt_of_le (one_le : 1 ≤ j) with rfl | hj_gt
      · rfl
      · rw [genLevel_of_one_lt _ hj_gt] at hj
        obtain ⟨_, _, -, u, -, v, -, rfl⟩ := hj
        exact (not_isIndecomposable_add u v hi).elim
    · rw [genLevel_of_one_lt _ hi_gt] at hi
      obtain ⟨i₁, i₂, rfl, u₁, hu₁, v₁, hv₁, rfl⟩ := hi
      rcases eq_or_lt_of_le (one_le : 1 ≤ j) with rfl | hj_gt
      · rw [genLevel_one] at hj
        exact (not_isIndecomposable_add u₁ v₁ hj).elim
      · rw [genLevel_of_one_lt _ hj_gt] at hj
        obtain ⟨j₁, j₂, rfl, u₂, hu₂, v₂, hv₂, hsum⟩ := hj
        obtain ⟨rfl, rfl⟩ := IsEquidecAddMagma.eq_of_add_eq_add hsum
        rw [ih i₁ (PNat.lt_add_right i₁ i₂) hu₁ hu₂, ih i₂ (PNat.lt_add_left i₂ i₁) hv₁ hv₂]

/-- In an equidecomposable magma `M`, the iterated sum levels `genLevel (indecSet M) k` for
`k : ℕ+` are pairwise disjoint. -/
theorem pairwise_disjoint_genLevel_indecSet (M : Type*) [Add M] [IsEquidecAddMagma M] :
    Pairwise (Function.onFun Disjoint (genLevel (indecSet M))) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (genLevel_indecSet_unique hxi hxj)

private theorem lift_injective_of_indec {α M : Type*} [Add M] [IsEquidecAddMagma M] {g : α → M}
    (hg : Function.Injective g) (hind : ∀ a : α, IsIndecomposable (g a)) :
    Function.Injective (_root_.FreeAddMagma.lift g) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | ih1 a =>
    induction t₂ with
    | ih1 b => exact congrArg _root_.FreeAddMagma.of (hg h)
    | ih2 _ _ _ _ =>
      simp only [_root_.FreeAddMagma.lift_of, map_add] at h
      exact (not_isIndecomposable_add _ _ (h ▸ hind a)).elim
  | ih2 _ _ ihu ihv =>
    induction t₂ with
    | ih1 b =>
      simp only [_root_.FreeAddMagma.lift_of, map_add] at h
      exact (not_isIndecomposable_add _ _ (h.symm ▸ hind b)).elim
    | ih2 _ _ _ _ =>
      simp only [map_add] at h
      obtain ⟨hu, hv⟩ := IsEquidecAddMagma.eq_of_add_eq_add h
      rw [ihu hu, ihv hv]

/-- Canonical additive homomorphism from `FreeAddMagma (indecSet M)` to `initialSubmagma M`
extending the inclusion of indecomposable elements. -/
def freeToInitialSubmagma (M : Type u) [Add M] :
    FreeAddMagma (indecSet M) →ₙ+ initialSubmagma M :=
  _root_.FreeAddMagma.lift (fun a ↦ ⟨a.1, subset_initialSubmagma M a.2⟩)

@[simp, grind =] theorem coe_freeToInitialSubmagma_of (M : Type u) [Add M] (a : indecSet M) :
    (freeToInitialSubmagma M (_root_.FreeAddMagma.of a) : M) = a.1 := rfl

private lemma coe_freeToInitialSubmagma_eq_lift {M : Type u} [Add M]
    (t : FreeAddMagma (indecSet M)) :
    (freeToInitialSubmagma M t : M) =
      _root_.FreeAddMagma.lift (Subtype.val : indecSet M → M) t := by
  induction t with | ih1 _ => rfl | ih2 _ _ ihu ihv => simp [map_add, ihu, ihv]

private lemma coe_freeToInitialSubmagma_mem_genLevel {M : Type u} [Add M]
    (t : FreeAddMagma (indecSet M)) :
    (freeToInitialSubmagma M t : M) ∈ genLevel (indecSet M) (FreeAddMagma.pnatLength t) := by
  induction t with
  | ih1 a => rw [FreeAddMagma.pnatLength_of, genLevel_one]; exact a.2
  | ih2 _ _ ihu ihv => exact add_mem_genLevel ihu ihv

/-- `freeToInitialSubmagma M` is surjective onto `initialSubmagma M` for any additive magma `M`. -/
theorem freeToInitialSubmagma_surjective (M : Type u) [Add M] :
    Function.Surjective (freeToInitialSubmagma M) := by
  rintro ⟨z, hz⟩
  suffices ∃ t : FreeAddMagma (indecSet M), (freeToInitialSubmagma M t : M) = z from
    let ⟨t, ht⟩ := this; ⟨t, Subtype.ext ht⟩
  rw [initialSubmagma_def] at hz
  induction hz using AddSubsemigroup.closure_induction with
  | mem w hw => exact ⟨_root_.FreeAddMagma.of ⟨w, hw⟩, rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨tx, htx⟩ := ihx; obtain ⟨ty, hty⟩ := ihy
    exact ⟨tx + ty, show (freeToInitialSubmagma M tx : M) + (freeToInitialSubmagma M ty : M) = _ by
      rw [htx, hty]⟩

/-- When `M` is equidecomposable, `freeToInitialSubmagma M` is injective. -/
theorem freeToInitialSubmagma_injective (M : Type u) [Add M] [IsEquidecAddMagma M] :
    Function.Injective (freeToInitialSubmagma M) := fun t₁ t₂ h ↦ by
  have hval : (freeToInitialSubmagma M t₁ : M) = (freeToInitialSubmagma M t₂ : M) :=
    congrArg Subtype.val h
  rw [coe_freeToInitialSubmagma_eq_lift, coe_freeToInitialSubmagma_eq_lift] at hval
  exact lift_injective_of_indec Subtype.val_injective (fun a ↦ a.2) hval

/-- For any equidecomposable magma `M`, its initial submagma $\mathfrak{I}(M)$ is canonically
isomorphic to the free additive magma `FreeAddMagma (indecSet M)` on its indecomposable elements. -/
noncomputable def initialSubmagmaEquivFree (M : Type u) [Add M] [IsEquidecAddMagma M] :
    initialSubmagma M ≃+ FreeAddMagma (indecSet M) :=
  (AddEquiv.ofBijective (freeToInitialSubmagma M)
    ⟨freeToInitialSubmagma_injective M, freeToInitialSubmagma_surjective M⟩).symm

@[simp, grind =] theorem initialSubmagmaEquivFree_symm_apply (M : Type u) [Add M]
    [IsEquidecAddMagma M] (t : FreeAddMagma (indecSet M)) :
    (initialSubmagmaEquivFree M).symm t = freeToInitialSubmagma M t := rfl

theorem initialSubmagmaEquivFree_symm_of (M : Type u) [Add M] [IsEquidecAddMagma M]
    (a : indecSet M) :
    ((initialSubmagmaEquivFree M).symm (_root_.FreeAddMagma.of a) : M) = a.1 := rfl

@[simp, grind =] theorem initialSubmagmaEquivFree_indec (M : Type u) [Add M] [IsEquidecAddMagma M]
    (a : indecSet M) :
    initialSubmagmaEquivFree M ⟨a.1, subset_initialSubmagma M a.2⟩ = _root_.FreeAddMagma.of a :=
  (initialSubmagmaEquivFree M).symm.injective (by rw [AddEquiv.symm_apply_apply]; rfl)

/-- Under `initialSubmagmaEquivFree M`, membership of `z : initialSubmagma M` in the `k`-th
iterated sum level of `indecSet M` coincides with having positive length `k`. -/
theorem mem_genLevel_indecSet_iff_pnatLength_eq {M : Type u} [Add M] [IsEquidecAddMagma M]
    (z : initialSubmagma M) (k : ℕ+) :
    (z : M) ∈ genLevel (indecSet M) k ↔
      FreeAddMagma.pnatLength (initialSubmagmaEquivFree M z) = k := by
  have hz : freeToInitialSubmagma M (initialSubmagmaEquivFree M z) = z :=
    (initialSubmagmaEquivFree M).symm_apply_apply z
  have hmem :
      (z : M) ∈ genLevel (indecSet M) (FreeAddMagma.pnatLength (initialSubmagmaEquivFree M z)) := by
    rw [← congrArg Subtype.val hz]
    exact coe_freeToInitialSubmagma_mem_genLevel (initialSubmagmaEquivFree M z)
  exact ⟨fun hk ↦ genLevel_indecSet_unique hmem hk, fun hk ↦ hk ▸ hmem⟩

/-- The initial part $\mathfrak{I}(M)$ of any equidecomposable additive magma `M` is free. -/
theorem isFree_initialSubmagma (M : Type u) [Add M] [IsEquidecAddMagma M] :
    IsFree (initialSubmagma M) := ⟨indecSet M, ⟨initialSubmagmaEquivFree M⟩⟩

/-- Canonical isomorphism `M ≃+ FreeAddMagma (indecSet M)` for an initial equidecomposable magma. -/
noncomputable def equivFreeOfIsInitial {M : Type u} [Add M] [IsEquidecAddMagma M]
    (hM : IsInitial M) : M ≃+ FreeAddMagma (indecSet M) :=
  ({ toFun := fun x ↦ ⟨x, isInitial_iff_forall_mem.mp hM x⟩, invFun := Subtype.val,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl } : M ≃+ initialSubmagma M).trans (initialSubmagmaEquivFree M)

@[simp, grind =] theorem equivFreeOfIsInitial_symm_of {M : Type u} [Add M] [IsEquidecAddMagma M]
    (hM : IsInitial M) (a : indecSet M) :
    (equivFreeOfIsInitial hM).symm (_root_.FreeAddMagma.of a) = a.1 := rfl

@[simp, grind =] theorem equivFreeOfIsInitial_indec {M : Type u} [Add M] [IsEquidecAddMagma M]
    (hM : IsInitial M) (a : indecSet M) :
    equivFreeOfIsInitial hM a.1 = _root_.FreeAddMagma.of a :=
  (equivFreeOfIsInitial hM).symm.injective (by rw [AddEquiv.symm_apply_apply]; rfl)

/-- An additive magma `M` is free if and only if it is initial and equidecomposable. -/
theorem isFree_iff_isInitial_and_isEquidec (M : Type u) [Add M] :
    IsFree M ↔ IsInitial M ∧ IsEquidecAddMagma M :=
  ⟨fun h ↦ ⟨h.isInitial, h.isEquidecAddMagma⟩,
    fun ⟨hInit, hEqui⟩ ↦ ⟨indecSet M, ⟨@equivFreeOfIsInitial M _ hEqui hInit⟩⟩⟩

end TeoInitEqui

/-! ### 4. Semigraded Magmas and Four-Way Equivalence for Freeness -/

section Semigraded

variable {M N : Type*} [Add M] [Add N]

variable (M) in
/-- An additive magma `M` is semigraded if there exists a function `μ : M → ℕ+` satisfying
`μ x < μ (x + y)` and `μ y < μ (x + y)` for all `x, y : M`. -/
def IsSemigraded : Prop := ∃ μ : M → ℕ+, ∀ x y : M, μ x < μ (x + y) ∧ μ y < μ (x + y)

variable (M) in
lemma isSemigraded_def :
    IsSemigraded M ↔ ∃ μ : M → ℕ+, ∀ x y : M, μ x < μ (x + y) ∧ μ y < μ (x + y) := Iff.rfl

/-- Pullback of a semigradation along any additive homomorphism `f : M →ₙ+ N`. -/
theorem IsSemigraded.comap (h : IsSemigraded N) (f : M →ₙ+ N) : IsSemigraded M :=
  let ⟨μ, hμ⟩ := h; ⟨fun x ↦ μ (f x), fun x y ↦ by simpa only [map_add] using hμ (f x) (f y)⟩

/-- Transfer of `AddMagma.IsSemigraded` across an additive magma isomorphism. -/
theorem IsSemigraded.of_equiv (h : IsSemigraded M) (e : M ≃+ N) : IsSemigraded N :=
  h.comap (e.symm : N →ₙ+ M)

/-- Every graded additive magma is semigraded. -/
theorem IsGraded.isSemigraded (h : IsGraded M) : IsSemigraded M := by
  obtain ⟨ℓ⟩ := h; refine ⟨ℓ, fun x y ↦ ?_⟩; rw [map_add]
  exact ⟨PNat.lt_add_right (ℓ x) (ℓ y), PNat.lt_add_left (ℓ y) (ℓ x)⟩

/-- Every semigraded additive magma is initial. -/
theorem IsSemigraded.isInitial (h : IsSemigraded M) : IsInitial M := by
  obtain ⟨μ, hμ⟩ := h; rw [isInitial_iff_forall_mem]
  suffices ∀ (n : ℕ+) (z : M), μ z = n → z ∈ initialSubmagma M from fun z ↦ this (μ z) z rfl
  intro n; induction n using PNat.strongInductionOn with
  | _ n ih =>
    intro z hz; by_cases hdec : IsDecomposable z
    · obtain ⟨x, y, rfl⟩ := hdec; obtain ⟨hx, hy⟩ := hμ x y
      exact add_mem (ih (μ x) (hz ▸ hx) x rfl) (ih (μ y) (hz ▸ hy) y rfl)
    · exact subset_initialSubmagma M hdec

/-- Every graded additive magma is initial. -/
theorem IsGraded.isInitial (h : IsGraded M) : IsInitial M := h.isSemigraded.isInitial
end Semigraded
end AddMagma

/-- Invariance of `AddMagma.IsSemigraded` under additive magma isomorphism. -/
theorem AddEquiv.isSemigraded_iff {M N : Type*} [Add M] [Add N] (e : M ≃+ N) :
    AddMagma.IsSemigraded M ↔ AddMagma.IsSemigraded N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

namespace AddMagma
section TFAE

/-- An additive magma `M` is free if and only if it is equidecomposable and graded. -/
theorem isFree_iff_isEquidec_and_isGraded (M : Type u) [Add M] :
    IsFree M ↔ IsEquidecAddMagma M ∧ IsGraded M :=
  ⟨fun h ↦ ⟨h.isEquidecAddMagma, h.isGraded⟩,
    fun ⟨hEqui, hGrad⟩ ↦ (isFree_iff_isInitial_and_isEquidec M).mpr ⟨hGrad.isInitial, hEqui⟩⟩

/-- An additive magma `M` is free if and only if it is equidecomposable and semigraded. -/
theorem isFree_iff_isEquidec_and_isSemigraded (M : Type u) [Add M] :
    IsFree M ↔ IsEquidecAddMagma M ∧ IsSemigraded M :=
  ⟨fun h ↦ ⟨h.isEquidecAddMagma, h.isGraded.isSemigraded⟩,
    fun ⟨hEqui, hSemi⟩ ↦ (isFree_iff_isInitial_and_isEquidec M).mpr ⟨hSemi.isInitial, hEqui⟩⟩

/-- For any additive magma `M`, the following four conditions are equivalent:
(1) equidecomposable and graded, (2) equidecomposable and semigraded,
(3) equidecomposable and initial, and (4) free. -/
theorem tfae_isFree (M : Type u) [Add M] :
    List.TFAE [IsEquidecAddMagma M ∧ IsGraded M, IsEquidecAddMagma M ∧ IsSemigraded M,
      IsEquidecAddMagma M ∧ IsInitial M, IsFree M] := by
  refine List.tfae_of_forall (b := IsFree M) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl | rfl | rfl
  · exact (isFree_iff_isEquidec_and_isGraded M).symm
  · exact (isFree_iff_isEquidec_and_isSemigraded M).symm
  · exact and_comm.trans (isFree_iff_isInitial_and_isEquidec M).symm
  · exact Iff.rfl
end TFAE
end AddMagma

/-! ### 5. Exponential Magma $\mathbb{N}_\uparrow$ and Right-Constant Boolean Magma -/

/-- The positive integers equipped with $x \uparrow y = 2^x \cdot 3^y$. -/
@[ext] structure PNatExpMagma where
  /-- Underlying positive integer value. -/
  val : ℕ+
  deriving DecidableEq

namespace PNatExpMagma

/-- Binary operation $x + y = 2^x \cdot 3^y$ on `PNatExpMagma`. -/
instance instAdd : Add PNatExpMagma where
  add x y := ⟨⟨2 ^ (x.val : ℕ) * 3 ^ (y.val : ℕ),
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))⟩⟩

@[simp, grind =] theorem coe_val_add (x y : PNatExpMagma) :
    ((x + y).val : ℕ) = 2 ^ (x.val : ℕ) * 3 ^ (y.val : ℕ) := rfl

private lemma three_pow_mod_two (b : ℕ) : 3 ^ b % 2 = 1 := by
  induction b with | zero => rfl | succ _ _ => omega

private lemma three_pow_ne_two_pow_succ_mul (b c d : ℕ) : 3 ^ b ≠ 2 ^ (c + 1) * 3 ^ d := fun h ↦ by
  have hmod := congrArg (· % 2) h
  simp only [pow_succ', mul_assoc, Nat.mul_mod_right, three_pow_mod_two] at hmod; omega

private lemma two_pow_mul_three_pow_inj {a b c d : ℕ}
    (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have hac : a = c := by
    induction a generalizing c with
    | zero =>
      cases c with
      | zero => rfl
      | succ c => exact (three_pow_ne_two_pow_succ_mul b c d (by simpa using h)).elim
    | succ a ih =>
      cases c with
      | zero => exact (three_pow_ne_two_pow_succ_mul d a b (by simpa using h.symm)).elim
      | succ c =>
        refine congrArg Nat.succ (ih (Nat.mul_left_cancel (by decide : 0 < 2) ?_))
        simpa [pow_succ', mul_assoc] using h
  subst hac
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3)
    (Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) h)⟩

/-- `PNatExpMagma` is equidecomposable by uniqueness of powers of `2` and `3`. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma PNatExpMagma where
  eq_of_add_eq_add h :=
    let ⟨hx, hy⟩ := two_pow_mul_three_pow_inj (congrArg (fun z : PNatExpMagma ↦ (z.val : ℕ)) h)
    ⟨PNatExpMagma.ext (Subtype.ext hx), PNatExpMagma.ext (Subtype.ext hy)⟩

/-- `PNatExpMagma` is semigraded via the identity valuation `μ x = x.val`. -/
theorem isSemigraded : AddMagma.IsSemigraded PNatExpMagma := by
  refine ⟨fun x ↦ x.val, fun x y ↦ ?_⟩
  change (x.val : ℕ) < 2 ^ (x.val : ℕ) * 3 ^ (y.val : ℕ) ∧
    (y.val : ℕ) < 2 ^ (x.val : ℕ) * 3 ^ (y.val : ℕ)
  have h2 : 1 ≤ 2 ^ (x.val : ℕ) := Nat.one_le_pow _ _ (by decide)
  have h3 : 1 ≤ 3 ^ (y.val : ℕ) := Nat.one_le_pow _ _ (by decide)
  exact ⟨lt_of_lt_of_le Nat.lt_two_pow_self
      (by simpa using Nat.mul_le_mul_left (2 ^ (x.val : ℕ)) h3),
    lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3))
      (by simpa using Nat.mul_le_mul_right (3 ^ (y.val : ℕ)) h2)⟩

/-- `PNatExpMagma` is a free additive magma. -/
theorem isFree : AddMagma.IsFree PNatExpMagma :=
  (AddMagma.isFree_iff_isEquidec_and_isSemigraded PNatExpMagma).mpr ⟨inferInstance, isSemigraded⟩

/-- `PNatExpMagma` admits a gradation. -/
theorem isGraded : AddMagma.IsGraded PNatExpMagma := isFree.isGraded

/-- Every element `x : PNatExpMagma` whose underlying positive integer is not divisible by `6`
is indecomposable under $u \uparrow v = 2^u \cdot 3^v$. -/
theorem isIndecomposable_of_not_six_dvd {x : PNatExpMagma} (h : ¬ (6 ∣ (x.val : ℕ))) :
    AddMagma.IsIndecomposable x := by
  rw [AddMagma.isIndecomposable_iff]; rintro u v rfl
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero u.val.pos.ne'
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero v.val.pos.ne'
  exact h ⟨2 ^ a * 3 ^ b, by rw [coe_val_add, ha, hb, pow_succ', pow_succ', Nat.mul_assoc,
    Nat.mul_left_comm (2 ^ a) 3 (3 ^ b), ← Nat.mul_assoc]⟩

/-- Every positive integer not divisible by `6` gives a member of `AddMagma.indecSet PNatExpMagma`.
-/
theorem mk_mem_indecSet_of_not_six_dvd {n : ℕ+} (h : ¬ (6 ∣ (n : ℕ))) :
    (⟨n⟩ : PNatExpMagma) ∈ AddMagma.indecSet PNatExpMagma := isIndecomposable_of_not_six_dvd h

private def sixMulAddOne (k : ℕ) : PNatExpMagma := ⟨⟨6 * k + 1, by omega⟩⟩

private lemma sixMulAddOne_injective : Function.Injective sixMulAddOne := fun k₁ k₂ h ↦ by
  have hval : 6 * k₁ + 1 = 6 * k₂ + 1 := congrArg (fun x : PNatExpMagma ↦ (x.val : ℕ)) h; omega

private lemma sixMulAddOne_indec (k : ℕ) : AddMagma.IsIndecomposable (sixMulAddOne k) :=
  isIndecomposable_of_not_six_dvd (by change ¬ (6 ∣ 6 * k + 1); omega)

/-- `PNatExpMagma` has infinitely many indecomposable elements. -/
theorem infinite_indecSet : (AddMagma.indecSet PNatExpMagma).Infinite :=
  Set.infinite_of_injective_forall_mem sixMulAddOne_injective sixMulAddOne_indec

/-- `PNatExpMagma` is not finitely generated as an additive magma. -/
theorem not_exists_finite_closure_eq_top :
    ¬ ∃ A : Set PNatExpMagma, A.Finite ∧ AddSubsemigroup.closure A = ⊤ := fun ⟨_, hAfin, hAtop⟩ ↦
  infinite_indecSet (hAfin.subset (AddMagma.indecSet_subset_of_closure_eq_top hAtop))

end PNatExpMagma

/-- Two-element magma `{false, true}` with constant right-absorbing addition `x + y = ⟨true⟩`,
witnessing that `AddMagma.IsInitial` is strictly weaker than `AddMagma.IsSemigraded`. -/
@[ext] structure BoolRightConstMagma where
  /-- Underlying boolean carrier (`false` corresponds to generator $a$, `true` to constant $b$). -/
  val : Bool
  deriving DecidableEq

namespace BoolRightConstMagma

/-- Constant addition `x + y = ⟨true⟩` on `BoolRightConstMagma`. -/
instance instAdd : Add BoolRightConstMagma where add _ _ := ⟨true⟩

@[simp, grind =] theorem add_eq (x y : BoolRightConstMagma) : x + y = ⟨true⟩ := rfl

/-- The unique indecomposable element of `BoolRightConstMagma` is `⟨false⟩`. -/
@[simp, grind =] theorem indecSet_eq : AddMagma.indecSet BoolRightConstMagma = {⟨false⟩} := by
  ext ⟨b⟩; cases b
  · simp [AddMagma.isIndecomposable_iff]
  · simp only [AddMagma.mem_indecSet, AddMagma.isIndecomposable_iff, add_eq, Set.mem_singleton_iff,
      mk.injEq, Bool.true_eq_false, iff_false, not_forall, Decidable.not_not]
    exact ⟨⟨false⟩, ⟨false⟩, trivial⟩

/-- `BoolRightConstMagma` is initial, generated by its unique indecomposable element `⟨false⟩`. -/
theorem isInitial : AddMagma.IsInitial BoolRightConstMagma := by
  rw [AddMagma.isInitial_iff_forall_mem]; rintro ⟨b⟩
  have hfalse : (⟨false⟩ : BoolRightConstMagma) ∈ AddMagma.initialSubmagma BoolRightConstMagma :=
    AddMagma.subset_initialSubmagma _ (by simp)
  cases b
  · exact hfalse
  · exact add_mem hfalse hfalse

/-- `BoolRightConstMagma` is not semigraded because `⟨true⟩ + ⟨true⟩ = ⟨true⟩`. -/
theorem not_isSemigraded : ¬ AddMagma.IsSemigraded BoolRightConstMagma :=
  fun ⟨μ, hμ⟩ ↦ lt_irrefl (μ ⟨true⟩) (hμ ⟨true⟩ ⟨true⟩).1

/-- `BoolRightConstMagma` is not graded. -/
theorem not_isGraded : ¬ AddMagma.IsGraded BoolRightConstMagma :=
  fun h ↦ not_isSemigraded h.isSemigraded

end BoolRightConstMagma

/-! ### 6. Direct Product of a Free Magma with an Equidecomposable Magma -/

namespace FreeAddMagma

open _root_.FreeAddMagma

/-- An equivalence `e : α ≃ β` of generator types induces an additive isomorphism
`FreeAddMagma α ≃+ FreeAddMagma β`. -/
def mapEquiv {α : Type u} {β : Type v} (e : α ≃ β) : FreeAddMagma α ≃+ FreeAddMagma β where
  toFun := map e
  invFun := map e.symm
  left_inv x := by induction x with | ih1 _ => simp | ih2 _ _ hx hy => simp [map_add, hx, hy]
  right_inv y := by induction y with | ih1 _ => simp | ih2 _ _ hx hy => simp [map_add, hx, hy]
  map_add' := (map e).map_add'

@[simp, grind =] theorem mapEquiv_of {α : Type u} {β : Type v} (e : α ≃ β) (a : α) :
    mapEquiv e (of a) = of (e a) := rfl

@[simp, grind =] theorem mapEquiv_symm {α : Type u} {β : Type v} (e : α ≃ β) :
    (mapEquiv e).symm = mapEquiv e.symm := rfl

@[simp, grind =] theorem pnatLength_map {α : Type u} {β : Type v} (f : α → β) (x : FreeAddMagma α) :
    pnatLength (map f x) = pnatLength x := by
  induction x with | ih1 _ => rfl | ih2 _ _ ihx ihy => simp [map_add, ihx, ihy]

private lemma map_injective {α : Type u} {β : Type v} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro x y h; induction x generalizing y with
  | ih1 a => induction y with
    | ih1 _ => exact congrArg of (hf (of_inj.mp h))
    | ih2 u v _ _ => exact (of_ne_add (f a) (map f u) (map f v) h).elim
  | ih2 u₁ v₁ ihu ihv => induction y with
    | ih1 b => exact (add_ne_of (map f u₁) (map f v₁) (f b) h).elim
    | ih2 _ _ _ _ => simp only [map_add, add_eq_add_iff] at h; rw [ihu h.1, ihv h.2]

end FreeAddMagma

/-- If `α` is countable, then `FreeAddMagma α` is countable. -/
scoped instance instCountableFreeAddMagma {α : Type u} [Countable α] :
    Countable (FreeAddMagma α) := by
  obtain ⟨f, hf⟩ := exists_injective_nat α
  have henc : Function.Injective (_root_.FreeAddMagma.lift PNatExpMagma.sixMulAddOne) :=
    AddMagma.lift_injective_of_indec PNatExpMagma.sixMulAddOne_injective
      PNatExpMagma.sixMulAddOne_indec
  have hval : Function.Injective (fun p : PNatExpMagma ↦ (p.val : ℕ)) :=
    fun _ _ h ↦ PNatExpMagma.ext (Subtype.ext h)
  exact Function.Injective.countable (hval.comp (henc.comp (FreeAddMagma.map_injective hf)))

namespace AddMagma

/-- A pair `p : N × M` in a direct product of additive magmas is decomposable iff both coordinates
`p.1` and `p.2` are decomposable. -/
theorem isDecomposable_prod_iff {N : Type u} {M : Type v} [Add N] [Add M] {p : N × M} :
    IsDecomposable p ↔ IsDecomposable p.1 ∧ IsDecomposable p.2 := by
  rcases p with ⟨x, y⟩; simp only [isDecomposable_def, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  exact ⟨fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, hx, hy⟩ ↦ ⟨⟨x₁, x₂, hx⟩, ⟨y₁, y₂, hy⟩⟩,
    fun ⟨⟨x₁, x₂, hx⟩, ⟨y₁, y₂, hy⟩⟩ ↦ ⟨(x₁, y₁), (x₂, y₂), hx, hy⟩⟩

/-- A pair `p : N × M` in a direct product of additive magmas is indecomposable iff at least one
coordinate is indecomposable. -/
theorem isIndecomposable_prod_iff {N : Type u} {M : Type v} [Add N] [Add M] {p : N × M} :
    IsIndecomposable p ↔ IsIndecomposable p.1 ∨ IsIndecomposable p.2 := by
  rw [isIndecomposable_def, isDecomposable_prod_iff, not_and_or]; rfl

/-- For any additive magmas `N` and `M`, the indecomposable set of `N × M` is
$(\mathrm{Ind}(N) \times M) \cup (N \times \mathrm{Ind}(M))$. -/
theorem indecSet_prod (N : Type u) (M : Type v) [Add N] [Add M] :
    indecSet (N × M) = indecSet N ×ˢ Set.univ ∪ Set.univ ×ˢ indecSet M := by
  ext ⟨x, y⟩; simp [isIndecomposable_prod_iff]

/-- The indecomposable elements of `FreeAddMagma A × M` are
$(\mathrm{range}(\mathrm{of}) \times M) \cup (\mathbb{M}_A \times \mathrm{Ind}(M))$. -/
theorem indecSet_prod_freeAddMagma (A : Type u) (M : Type v) [Add M] :
    indecSet (FreeAddMagma A × M) =
      Set.range _root_.FreeAddMagma.of ×ˢ Set.univ ∪ Set.univ ×ˢ indecSet M := by
  rw [indecSet_prod, FreeAddMagma.indecSet_eq_range_of]

/-- Iterated right-associated direct product power $M^k$ of a type `M`, defined so that
`prodPow M 0 = PUnit`, `prodPow M 1 = M`, `prodPow M 2 = M × M`, and `prodPow M 3 = M × M × M`
definitionally. -/
def prodPow (M : Type u) : ℕ → Type u
  | 0 => PUnit
  | 1 => M
  | n + 2 => M × prodPow M (n + 1)

/-- Coordinatewise addition on `AddMagma.prodPow M k`. -/
instance instAddProdPow (M : Type u) [Add M] : ∀ k : ℕ, Add (prodPow M k)
  | 0 => inferInstanceAs (Add PUnit)
  | 1 => ‹Add M›
  | n + 2 => @Prod.instAdd M (prodPow M (n + 1)) ‹Add M› (instAddProdPow M (n + 1))

/-- Canonical additive isomorphism between `prodPow M k` and `Fin k → M`. -/
def prodPowEquivPi (M : Type u) [Add M] : ∀ k : ℕ, prodPow M k ≃+ (Fin k → M)
  | 0 =>
    { toFun := fun _ i ↦ Fin.elim0 i, invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i,
      map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
  | 1 =>
    { toFun := fun m _ ↦ m, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ by rw [Subsingleton.elim i 0],
      map_add' := fun _ _ ↦ rfl }
  | n + 2 =>
    { toFun := fun p i ↦ Fin.cases p.1 (prodPowEquivPi M (n + 1) p.2) i
      invFun := fun f ↦ (f 0, (prodPowEquivPi M (n + 1)).symm (fun j ↦ f j.succ))
      left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl ((prodPowEquivPi M (n + 1)).symm_apply_apply y)
      right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun j ↦
        show prodPowEquivPi M (n + 1) ((prodPowEquivPi M (n + 1)).symm _) j = f j.succ by
          rw [AddEquiv.apply_symm_apply]) i
      map_add' := fun ⟨_, y₁⟩ ⟨_, y₂⟩ ↦ funext fun i ↦ Fin.cases rfl (fun j ↦
        show prodPowEquivPi M (n + 1) (y₁ + y₂) j =
          prodPowEquivPi M (n + 1) y₁ j + prodPowEquivPi M (n + 1) y₂ j by rw [map_add]; rfl) i }
end AddMagma

namespace FreeAddMagma

open _root_.FreeAddMagma

/-- For any `A` and additive magma `M`, `FreeAddMagma A × M` is graded via `p ↦ pnatLength p.1`. -/
theorem isGraded_prod (A : Type u) (M : Type v) [Add M] : AddMagma.IsGraded (FreeAddMagma A × M) :=
  (isGraded A).comap (AddHom.fst (FreeAddMagma A) M)

/-- For any `A` and additive magma `M`, `FreeAddMagma A × M` is initial. -/
theorem isInitial_prod (A : Type u) (M : Type v) [Add M] :
    AddMagma.IsInitial (FreeAddMagma A × M) := (isGraded_prod A M).isInitial

/-- For any `A` and equidecomposable `M`, `FreeAddMagma A × M` is canonically isomorphic to the
free additive magma on $(\mathrm{range}(\mathrm{of}) \times M) \cup (\mathbb{M}_A \times
\mathrm{Ind}(M))$. -/
noncomputable def prodEquidecEquiv (A : Type u) (M : Type v) [Add M] [IsEquidecAddMagma M] :
    FreeAddMagma A × M ≃+
      FreeAddMagma ↑(Set.range (@of A) ×ˢ (Set.univ : Set M) ∪ Set.univ ×ˢ AddMagma.indecSet M) :=
  (AddMagma.equivFreeOfIsInitial (isInitial_prod A M)).trans
    (mapEquiv (Equiv.subtypeEquivRight fun _ ↦
      Set.ext_iff.mp (AddMagma.indecSet_prod_freeAddMagma A M) _))

@[simp, grind =] theorem prodEquidecEquiv_symm_of (A : Type u) (M : Type v) [Add M]
    [IsEquidecAddMagma M]
    (g : ↑(Set.range (@of A) ×ˢ (Set.univ : Set M) ∪ Set.univ ×ˢ AddMagma.indecSet M)) :
    (prodEquidecEquiv A M).symm (of g) = g.1 := by simp [prodEquidecEquiv]

@[simp, grind =] theorem prodEquidecEquiv_indec (A : Type u) (M : Type v) [Add M]
    [IsEquidecAddMagma M]
    (g : ↑(Set.range (@of A) ×ˢ (Set.univ : Set M) ∪ Set.univ ×ˢ AddMagma.indecSet M)) :
    prodEquidecEquiv A M g.1 = of g :=
  (prodEquidecEquiv A M).symm.injective
    (by rw [AddEquiv.symm_apply_apply, prodEquidecEquiv_symm_of])

/-- The direct product of a free magma `FreeAddMagma A` with an equidecomposable magma `M` in the
same universe is a free additive magma. -/
theorem isFree_prod_of_isEquidec (A M : Type u) [Add M] [IsEquidecAddMagma M] :
    AddMagma.IsFree (FreeAddMagma A × M) := ⟨_, ⟨prodEquidecEquiv A M⟩⟩

/-- Direct product of `FreeAddMagma A` with the trivial one-element magma `PUnit` is isomorphic
to `FreeAddMagma A` ($\mathbb{M}_A \times \mathcal{I} \cong \mathbb{M}_A$). -/
def prodPUnitEquiv (A : Type u) : FreeAddMagma A × PUnit.{v + 1} ≃+ FreeAddMagma A where
  toFun p := p.1; invFun x := (x, PUnit.unit)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp, grind =] theorem prodPUnitEquiv_apply (A : Type u) (p : FreeAddMagma A × PUnit.{v + 1}) :
    prodPUnitEquiv A p = p.1 := rfl

@[simp, grind =] theorem prodPUnitEquiv_symm_apply (A : Type u) (x : FreeAddMagma A) :
    (prodPUnitEquiv.{u, v} A).symm x = (x, PUnit.unit) := rfl

/-- Bijection between `A × M` and the indecomposable set of `FreeAddMagma A × M` when
`AddMagma.indecSet M = ∅`. -/
noncomputable def genEquivOfIndecSetEqEmpty (A : Type u) (M : Type v) [Add M]
    (hM : AddMagma.indecSet M = ∅) :
    A × M ≃ ↑(Set.range (@of A) ×ˢ (Set.univ : Set M) ∪ Set.univ ×ˢ AddMagma.indecSet M) :=
  Equiv.ofBijective (fun p ↦ ⟨(of p.1, p.2), Or.inl ⟨⟨p.1, rfl⟩, trivial⟩⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      let ⟨ha, hm⟩ := Prod.mk.inj (congrArg Subtype.val h); Prod.ext (of_injective ha) hm,
     by rintro ⟨⟨x, m⟩, ⟨⟨a, ha⟩, -⟩ | ⟨-, hm⟩⟩
        · dsimp only at ha; subst ha; exact ⟨(a, m), rfl⟩
        · dsimp only at hm; rw [hM] at hm; exact hm.elim⟩

/-- When an equidecomposable magma `M` has no indecomposable elements (`AddMagma.indecSet M = ∅`,
i.e., `M` is full), `FreeAddMagma A × M` is isomorphic to `FreeAddMagma (A × M)`. -/
noncomputable def prodEquivOfIndecSetEqEmpty (A : Type u) (M : Type v) [Add M]
    [IsEquidecAddMagma M] (hM : AddMagma.indecSet M = ∅) :
    FreeAddMagma A × M ≃+ FreeAddMagma (A × M) :=
  (prodEquidecEquiv A M).trans (mapEquiv (genEquivOfIndecSetEqEmpty A M hM).symm)

@[simp, grind =] theorem prodEquivOfIndecSetEqEmpty_symm_of (A : Type u) (M : Type v) [Add M]
    [IsEquidecAddMagma M] (hM : AddMagma.indecSet M = ∅) (p : A × M) :
    (prodEquivOfIndecSetEqEmpty A M hM).symm (of p) = (of p.1, p.2) := by
  simp only [prodEquivOfIndecSetEqEmpty, genEquivOfIndecSetEqEmpty, AddEquiv.symm_trans_apply,
    mapEquiv_symm, Equiv.symm_symm, mapEquiv_of, prodEquidecEquiv_symm_of]; rfl

@[simp, grind =] theorem prodEquivOfIndecSetEqEmpty_of (A : Type u) (M : Type v) [Add M]
    [IsEquidecAddMagma M] (hM : AddMagma.indecSet M = ∅) (a : A) (m : M) :
    prodEquivOfIndecSetEqEmpty A M hM (of a, m) = of (a, m) :=
  (prodEquivOfIndecSetEqEmpty A M hM).symm.injective
    (by rw [AddEquiv.symm_apply_apply, prodEquivOfIndecSetEqEmpty_symm_of])

/-- Direct product of two free additive magmas `FreeAddMagma A × FreeAddMagma B` is canonically
isomorphic to the free additive magma generated by
$(\mathrm{range}(\mathrm{of}_A) \times \mathbb{M}_B) \cup
(\mathbb{M}_A \times \mathrm{range}(\mathrm{of}_B))$. -/
noncomputable def prodFreeEquiv (A : Type u) (B : Type v) :
    FreeAddMagma A × FreeAddMagma B ≃+
      FreeAddMagma ↑(Set.range (@of A) ×ˢ (Set.univ : Set (FreeAddMagma B)) ∪
        Set.univ ×ˢ Set.range (@of B)) :=
  (prodEquidecEquiv A (FreeAddMagma B)).trans
    (mapEquiv (Equiv.subtypeEquivRight fun _ ↦ by simp [indecSet_eq_range_of]))

@[simp, grind =] theorem prodFreeEquiv_symm_of (A : Type u) (B : Type v)
    (g : ↑(Set.range (@of A) ×ˢ (Set.univ : Set (FreeAddMagma B)) ∪
      Set.univ ×ˢ Set.range (@of B))) :
    (prodFreeEquiv A B).symm (of g) = g.1 := by simp [prodFreeEquiv]

/-- For any nonempty countable generator types `A` and `B`, the direct product
`FreeAddMagma A × FreeAddMagma B` is isomorphic to `FreeAddMagma ℕ`
($\mathbb{M}_A \times \mathbb{M}_B \cong \mathbb{M}_\omega$). -/
theorem nonempty_prod_addEquiv_nat (A : Type u) (B : Type v) [Countable A] [Nonempty A]
    [Countable B] [Nonempty B] :
    Nonempty (FreeAddMagma A × FreeAddMagma B ≃+ FreeAddMagma ℕ) := by
  let S : Set (FreeAddMagma A × FreeAddMagma B) :=
    Set.range (@of A) ×ˢ (Set.univ : Set (FreeAddMagma B)) ∪ Set.univ ×ˢ Set.range (@of B)
  obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
  let embB : ℕ → FreeAddMagma B :=
    fun n ↦ map (fun _ : Unit ↦ b₀) (CyclicFreeAddMagma.leftComb ⟨n + 1, Nat.succ_pos n⟩)
  have hembB : Function.Injective embB := fun _ _ h ↦ Nat.succ.inj <| congrArg Subtype.val <|
    CyclicFreeAddMagma.leftComb_injective (map_injective (fun _ _ _ ↦ rfl) h)
  let embS : ℕ → S := fun n ↦ ⟨(of a₀, embB n), Or.inl ⟨⟨a₀, rfl⟩, trivial⟩⟩
  have : Infinite S :=
    Infinite.of_injective embS fun _ _ h ↦ hembB (Prod.mk.inj (congrArg Subtype.val h)).2
  obtain ⟨e⟩ : Nonempty (S ≃ ℕ) := nonempty_equiv_of_countable
  exact ⟨(prodFreeEquiv A B).trans (mapEquiv e)⟩

end FreeAddMagma

namespace CyclicFreeAddMagma

private lemma not_nonempty_addEquiv_nat : IsEmpty (CyclicFreeAddMagma ≃+ FreeAddMagma ℕ) := by
  refine ⟨fun e ↦ ?_⟩
  have himg := AddEquiv.image_indecSet e
  rw [FreeAddMagma.indecSet_eq_range_of, FreeAddMagma.indecSet_eq_range_of] at himg
  obtain ⟨_, ⟨⟨⟩, rfl⟩, he0⟩ :
      _root_.FreeAddMagma.of 0 ∈ e '' Set.range (@_root_.FreeAddMagma.of Unit) :=
    himg ▸ ⟨0, rfl⟩
  obtain ⟨_, ⟨⟨⟩, rfl⟩, he1⟩ :
      _root_.FreeAddMagma.of 1 ∈ e '' Set.range (@_root_.FreeAddMagma.of Unit) :=
    himg ▸ ⟨1, rfl⟩
  exact absurd (FreeAddMagma.of_injective (he0.symm.trans he1)) (by decide)

/-- The cyclic free magma $\mathbb{M}$ is not isomorphic to its direct square $\mathbb{M}^2$
($\mathbb{M} \not\cong \mathbb{M}^2$). -/
theorem isEmpty_addEquiv_prod_self :
    IsEmpty (CyclicFreeAddMagma ≃+ CyclicFreeAddMagma × CyclicFreeAddMagma) :=
  let ⟨e₂⟩ := FreeAddMagma.nonempty_prod_addEquiv_nat Unit Unit
  ⟨fun e ↦ not_nonempty_addEquiv_nat.false (e.trans e₂)⟩

/-- The direct square $\mathbb{M}^2$ of the cyclic free magma is isomorphic to `FreeAddMagma ℕ`
($\mathbb{M}^2 \cong \mathbb{M}_\omega$). -/
theorem nonempty_prod_self_addEquiv_nat :
    Nonempty (CyclicFreeAddMagma × CyclicFreeAddMagma ≃+ FreeAddMagma ℕ) :=
  FreeAddMagma.nonempty_prod_addEquiv_nat Unit Unit

/-- Every iterated direct product power $\mathbb{M}^{n + 2}$ ($n \ge 0$) of the cyclic free magma
is isomorphic to `FreeAddMagma ℕ` ($\mathbb{M}^2 \cong \mathbb{M}^3 \cong \cdots \cong
\mathbb{M}_\omega$). -/
theorem nonempty_prodPow_addEquiv_nat (n : ℕ) :
    Nonempty (AddMagma.prodPow CyclicFreeAddMagma (n + 2) ≃+ FreeAddMagma ℕ) := by
  induction n with
  | zero => exact nonempty_prod_self_addEquiv_nat
  | succ n ih =>
    obtain ⟨en⟩ := ih; obtain ⟨eω⟩ := FreeAddMagma.nonempty_prod_addEquiv_nat Unit ℕ
    exact ⟨({ Equiv.prodCongr (Equiv.refl _) en.toEquiv with
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (map_add en _ _) } :
        CyclicFreeAddMagma × AddMagma.prodPow CyclicFreeAddMagma (n + 2) ≃+
          CyclicFreeAddMagma × FreeAddMagma ℕ).trans eω⟩

/-- The threefold direct product $\mathbb{M} \times \mathbb{M} \times \mathbb{M}$ is isomorphic to
`FreeAddMagma ℕ` ($\mathbb{M}^3 \cong \mathbb{M}_\omega$). -/
theorem nonempty_prod_three_addEquiv_nat :
    Nonempty (CyclicFreeAddMagma × CyclicFreeAddMagma × CyclicFreeAddMagma ≃+ FreeAddMagma ℕ) :=
  nonempty_prodPow_addEquiv_nat 1

/-- Any two iterated product powers $\mathbb{M}^{m + 2}$ and $\mathbb{M}^{n + 2}$ are isomorphic
($\mathbb{M}^{m + 2} \cong \mathbb{M}^{n + 2}$). -/
theorem nonempty_prodPow_addEquiv_prodPow (m n : ℕ) :
    Nonempty (AddMagma.prodPow CyclicFreeAddMagma (m + 2) ≃+
      AddMagma.prodPow CyclicFreeAddMagma (n + 2)) :=
  let ⟨em⟩ := nonempty_prodPow_addEquiv_nat m
  let ⟨en⟩ := nonempty_prodPow_addEquiv_nat n
  ⟨em.trans en.symm⟩

/-- For every `n : ℕ`, the cyclic free magma $\mathbb{M}$ is not isomorphic to $\mathbb{M}^{n + 2}$.
-/
theorem isEmpty_addEquiv_prodPow (n : ℕ) :
    IsEmpty (CyclicFreeAddMagma ≃+ AddMagma.prodPow CyclicFreeAddMagma (n + 2)) :=
  let ⟨en⟩ := nonempty_prodPow_addEquiv_nat n
  ⟨fun e ↦ not_nonempty_addEquiv_nat.false (e.trans en)⟩

/-- Every `(n + 2)`-fold Pi-product `Fin (n + 2) → CyclicFreeAddMagma` is isomorphic to
`FreeAddMagma ℕ`. -/
theorem nonempty_pi_addEquiv_nat (n : ℕ) :
    Nonempty ((Fin (n + 2) → CyclicFreeAddMagma) ≃+ FreeAddMagma ℕ) :=
  let ⟨en⟩ := nonempty_prodPow_addEquiv_nat n
  ⟨(AddMagma.prodPowEquivPi CyclicFreeAddMagma (n + 2)).symm.trans en⟩

end CyclicFreeAddMagma

end Papers.arxiv_2407_17698
