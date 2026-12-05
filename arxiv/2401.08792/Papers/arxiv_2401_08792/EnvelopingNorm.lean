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

public import Mathlib.Analysis.Normed.Operator.Basic
public import PaperLib.Analysis.Normed.BanachLattice.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Enveloping Space and Enveloping Norm for Operator Subspaces

This module develops the enveloping space and enveloping norm for a linear subspace `P` of
continuous linear operators between real Banach lattices `E` and `F`, and proves that when `P`
is closed in the operator norm, the linear span of its positive cone is a Banach space under the
enveloping norm.

## Main declarations

- `Papers.arxiv_2401_08792.IsPositiveOperator`: positivity of a continuous linear operator.
- `Papers.arxiv_2401_08792.OperatorLe`: positive-cone order relation on continuous linear
  operators.
- `Papers.arxiv_2401_08792.positiveConeOperators`: positive cone of a linear subspace
  `P : Submodule ℝ (E →L[ℝ] F)`.
- `Papers.arxiv_2401_08792.regularSubspace`: the real linear span of
  `positiveConeOperators P`.
- `Papers.arxiv_2401_08792.EnvelopingSpace`: wrapper type for `regularSubspace P`, equipped
  with `NormedAddCommGroup` and `NormedSpace ℝ` instances induced by `envelopingNorm`.
- `Papers.arxiv_2401_08792.envelopingMajorantSet`,
  `Papers.arxiv_2401_08792.envelopingNorm`: enveloping norm as the infimum of operator norms
  of majorants in `P`.
- `Papers.arxiv_2401_08792.opNorm_le_two_mul_envelopingNorm`,
  `Papers.arxiv_2401_08792.continuous_envelopingSpace_val`: bound on the operator norm by twice
  the enveloping norm and continuity of the inclusion into `E →L[ℝ] F`.
- `Papers.arxiv_2401_08792.instCompleteSpaceEnvelopingSpace`: completeness of
  `EnvelopingSpace P` when `P` is norm-closed.

## Source correspondence

- `\label{enveloping norm}` (`main.tex`, `arXiv:2401.08792`):
  `positiveConeOperators`, `regularSubspace`, `EnvelopingSpace`, `envelopingNorm`,
  `instNormedAddCommGroupEnvelopingSpace`, `instNormedSpaceEnvelopingSpace`,
  `instCompleteSpaceEnvelopingSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08792

open Filter
open scoped Topology

/-! ### Operator Order and Positive Cone of an Operator Subspace -/

section OperatorOrder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- A continuous linear operator `T : E →L[ℝ] F` is *positive* if `0 ≤ x` implies `0 ≤ T x`. -/
def IsPositiveOperator (T : E →L[ℝ] F) : Prop :=
  ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x

/-- Equality characterization of `IsPositiveOperator`. -/
theorem isPositiveOperator_def (T : E →L[ℝ] F) :
    IsPositiveOperator T = ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x := by
  rfl

/-- Defining equivalence for `IsPositiveOperator`. -/
theorem isPositiveOperator_iff (T : E →L[ℝ] F) :
    IsPositiveOperator T ↔ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x :=
  Iff.rfl

/-- Applying a positive continuous linear operator to a nonnegative vector yields a nonnegative
vector. -/
theorem isPositiveOperator_apply {T : E →L[ℝ] F} (hT : IsPositiveOperator T) {x : E}
    (hx : 0 ≤ x) : 0 ≤ T x :=
  hT hx

/-- The zero operator is positive. -/
theorem isPositiveOperator_zero : IsPositiveOperator (0 : E →L[ℝ] F) := fun _ _ ↦ le_rfl

/-- The sum of two positive continuous linear operators is positive. -/
theorem IsPositiveOperator.add [IsOrderedAddMonoid F] {S T : E →L[ℝ] F}
    (hS : IsPositiveOperator S) (hT : IsPositiveOperator T) : IsPositiveOperator (S + T) := by
  intro x hx
  simpa only [add_apply] using add_nonneg (hS hx) (hT hx)

/-- A nonnegative scalar multiple of a positive continuous linear operator is positive. -/
theorem IsPositiveOperator.smul [PosSMulMono ℝ F] {c : ℝ} {T : E →L[ℝ] F} (hc : 0 ≤ c)
    (hT : IsPositiveOperator T) : IsPositiveOperator (c • T) := by
  intro x hx
  simpa only [smul_apply] using smul_nonneg hc (hT hx)

/-- Positive continuous linear operators between ordered normed groups are monotone. -/
theorem isPositiveOperator_iff_monotone [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    (T : E →L[ℝ] F) : IsPositiveOperator T ↔ Monotone T := by
  refine ⟨fun hT x y hxy ↦ ?_, fun hT x hx ↦ ?_⟩
  · rw [← sub_nonneg] at hxy ⊢
    simpa only [map_sub] using hT hxy
  · simpa only [map_zero] using hT hx

/-- A positive continuous linear operator is monotone. -/
theorem IsPositiveOperator.mono [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] {T : E →L[ℝ] F}
    (hT : IsPositiveOperator T) : Monotone T :=
  (isPositiveOperator_iff_monotone T).mp hT

/-- The cone of positive continuous linear operators is closed in the operator norm topology
when the codomain has an order-closed topology. -/
theorem isClosed_isPositiveOperator [OrderClosedTopology F] :
    IsClosed {T : E →L[ℝ] F | IsPositiveOperator T} := by
  have heq : {T : E →L[ℝ] F | IsPositiveOperator T} =
      ⋂ x ∈ {x : E | 0 ≤ x}, (fun T : E →L[ℝ] F ↦ T x) ⁻¹' {y : F | 0 ≤ y} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, isPositiveOperator_iff]
  rw [heq]
  exact isClosed_biInter fun x _ ↦ isClosed_Ici.preimage (continuous_eval_const x)

/-- Pointwise order on continuous linear operators: `OperatorLe S T` holds if `S x ≤ T x` for all
nonnegative `x : E`. -/
def OperatorLe (S T : E →L[ℝ] F) : Prop :=
  ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x

/-- Equality characterization of `OperatorLe`. -/
theorem operatorLe_def (S T : E →L[ℝ] F) :
    OperatorLe S T = ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x := by
  rfl

/-- Defining equivalence for `OperatorLe`. -/
theorem operatorLe_iff (S T : E →L[ℝ] F) :
    OperatorLe S T ↔ ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x :=
  Iff.rfl

/-- Applying `OperatorLe S T` to a nonnegative vector `x` gives `S x ≤ T x`. -/
theorem operatorLe_apply {S T : E →L[ℝ] F} (hST : OperatorLe S T) {x : E} (hx : 0 ≤ x) :
    S x ≤ T x :=
  hST hx

/-- `OperatorLe S T` holds if and only if `T - S` is a positive operator. -/
theorem operatorLe_iff_isPositiveOperator_sub [IsOrderedAddMonoid F]
    (S T : E →L[ℝ] F) : OperatorLe S T ↔ IsPositiveOperator (T - S) := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [sub_apply, sub_nonneg] using h hx
  · simpa only [sub_apply, sub_nonneg] using h hx

/-- Reflexivity of `OperatorLe`. -/
theorem operatorLe_refl (T : E →L[ℝ] F) : OperatorLe T T := fun _ _ ↦ le_rfl

/-- Transitivity of `OperatorLe`. -/
theorem OperatorLe.trans {R S T : E →L[ℝ] F} (hRS : OperatorLe R S) (hST : OperatorLe S T) :
    OperatorLe R T := fun _ hx ↦ (hRS hx).trans (hST hx)

/-- Addition preserves `OperatorLe`. -/
theorem OperatorLe.add_le_add [IsOrderedAddMonoid F] {S₁ T₁ S₂ T₂ : E →L[ℝ] F}
    (h₁ : OperatorLe S₁ T₁) (h₂ : OperatorLe S₂ T₂) : OperatorLe (S₁ + S₂) (T₁ + T₂) := by
  intro x hx
  simpa only [add_apply] using _root_.add_le_add (h₁ hx) (h₂ hx)

/-- Negation reverses `OperatorLe`. -/
theorem OperatorLe.neg_le_neg [IsOrderedAddMonoid F] {S T : E →L[ℝ] F}
    (hST : OperatorLe S T) : OperatorLe (-T) (-S) := by
  intro x hx
  calc
    (-T) x = -T x := neg_apply T x
    _ = S x + (-S x + -T x) := by abel
    _ ≤ T x + (-S x + -T x) := _root_.add_le_add (hST hx) le_rfl
    _ = (-S) x := by rw [neg_apply]; abel

/-- Finite sums preserve `OperatorLe`. -/
theorem OperatorLe.sum [IsOrderedAddMonoid F] {ι : Type*} (s : Finset ι)
    {f g : ι → E →L[ℝ] F} (h : ∀ i ∈ s, OperatorLe (f i) (g i)) :
    OperatorLe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro x hx
  simpa only [FunLike.coe_sum, Finset.sum_apply] using
    Finset.sum_le_sum fun i hi ↦ h i hi hx

/-- Nonnegative scalar multiplication preserves `OperatorLe`. -/
theorem OperatorLe.smul_of_nonneg [PosSMulMono ℝ F] {c : ℝ} (hc : 0 ≤ c) {S T : E →L[ℝ] F}
    (hST : OperatorLe S T) : OperatorLe (c • S) (c • T) := by
  intro x hx
  simpa only [smul_apply] using smul_le_smul_of_nonneg_left (hST hx) hc

/-- Passing `OperatorLe` to limits along a filter when the codomain has an order-closed
topology. -/
theorem OperatorLe.tendsto [OrderClosedTopology F] {α : Type*} {l : Filter α} [l.NeBot]
    {u v : α → E →L[ℝ] F} {S T : E →L[ℝ] F} (hu : Tendsto u l (𝓝 S))
    (hv : Tendsto v l (𝓝 T)) (huv : ∀ᶠ a in l, OperatorLe (u a) (v a)) :
    OperatorLe S T := by
  intro x hx
  have hev : Continuous (fun A : E →L[ℝ] F ↦ A x) := continuous_eval_const x
  exact le_of_tendsto_of_tendsto ((hev.tendsto S).comp hu) ((hev.tendsto T).comp hv)
    (huv.mono fun _ h ↦ h hx)

end OperatorOrder

section OperatorOrderLattice

/-- Antisymmetry of `OperatorLe` on operators from a lattice-ordered group into a partial
order, using the decomposition `x = x⁺ - x⁻`. -/
theorem OperatorLe.antisymm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
    {S T : E →L[ℝ] F} (hST : OperatorLe S T) (hTS : OperatorLe T S) : S = T := by
  ext x
  have hpos : S x⁺ = T x⁺ := le_antisymm (hST (posPart_nonneg x)) (hTS (posPart_nonneg x))
  have hneg : S x⁻ = T x⁻ := le_antisymm (hST (negPart_nonneg x)) (hTS (negPart_nonneg x))
  calc
    S x = S (x⁺ - x⁻) := by rw [posPart_sub_negPart]
    _ = S x⁺ - S x⁻ := map_sub S _ _
    _ = T x⁺ - T x⁻ := by rw [hpos, hneg]
    _ = T (x⁺ - x⁻) := (map_sub T _ _).symm
    _ = T x := by rw [posPart_sub_negPart]

/-- If `OperatorLe (-S) T` and `OperatorLe T S`, then `|T x| ≤ S x` for every `0 ≤ x`. -/
theorem OperatorLe.abs_le_of_neg_le_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {S T : E →L[ℝ] F} (hneg : OperatorLe (-S) T) (hpos : OperatorLe T S) {x : E}
    (hx : 0 ≤ x) : |T x| ≤ S x :=
  sup_le (hpos hx) (neg_le.mp (by simpa only [neg_apply] using hneg hx))

end OperatorOrderLattice

section PositiveConeAndSpan

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- The positive cone of a linear subspace `P : Submodule ℝ (E →L[ℝ] F)` consists of all
positive operators belonging to `P`. -/
def positiveConeOperators (P : Submodule ℝ (E →L[ℝ] F)) : Set (E →L[ℝ] F) :=
  {T : E →L[ℝ] F | T ∈ P ∧ IsPositiveOperator T}

/-- Equality characterization of `positiveConeOperators`. -/
theorem positiveConeOperators_def (P : Submodule ℝ (E →L[ℝ] F)) :
    positiveConeOperators P = {T : E →L[ℝ] F | T ∈ P ∧ IsPositiveOperator T} := by
  rfl

/-- Membership characterization for `positiveConeOperators`. -/
theorem mem_positiveConeOperators_iff (P : Submodule ℝ (E →L[ℝ] F)) (T : E →L[ℝ] F) :
    T ∈ positiveConeOperators P ↔ T ∈ P ∧ IsPositiveOperator T :=
  Iff.rfl

/-- The linear span of the positive cone of `P : Submodule ℝ (E →L[ℝ] F)`. -/
def regularSubspace (P : Submodule ℝ (E →L[ℝ] F)) : Submodule ℝ (E →L[ℝ] F) :=
  Submodule.span ℝ (positiveConeOperators P)

/-- Equality characterization of `regularSubspace`. -/
theorem regularSubspace_def (P : Submodule ℝ (E →L[ℝ] F)) :
    regularSubspace P = Submodule.span ℝ (positiveConeOperators P) := by
  rfl

/-- Every operator in `regularSubspace P` belongs to `P`. -/
theorem regularSubspace_le (P : Submodule ℝ (E →L[ℝ] F)) : regularSubspace P ≤ P :=
  Submodule.span_le.mpr fun _ hT ↦ ((mem_positiveConeOperators_iff P _).mp hT).1

/-- Every element of `regularSubspace P` is a difference of two positive operators in `P`, and
conversely. -/
theorem mem_regularSubspace_iff_exists_sub [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    (P : Submodule ℝ (E →L[ℝ] F)) (T : E →L[ℝ] F) :
    T ∈ regularSubspace P ↔
      ∃ T₁ ∈ positiveConeOperators P, ∃ T₂ ∈ positiveConeOperators P, T = T₁ - T₂ := by
  constructor
  · intro hT
    rw [regularSubspace_def] at hT
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
    · intro A hA
      exact ⟨A, hA, 0, ⟨P.zero_mem, isPositiveOperator_zero⟩, (sub_zero A).symm⟩
    · exact ⟨0, ⟨P.zero_mem, isPositiveOperator_zero⟩, 0,
        ⟨P.zero_mem, isPositiveOperator_zero⟩, (sub_zero 0).symm⟩
    · rintro _ _ _ _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
      refine ⟨A₁ + B₁, ⟨P.add_mem hA₁.1 hB₁.1, hA₁.2.add hB₁.2⟩,
        A₂ + B₂, ⟨P.add_mem hA₂.1 hB₂.1, hA₂.2.add hB₂.2⟩, ?_⟩
      abel
    · rintro c _ _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
      rcases le_total 0 c with hc | hc
      · refine ⟨c • A₁, ⟨P.smul_mem c hA₁.1, hA₁.2.smul hc⟩,
          c • A₂, ⟨P.smul_mem c hA₂.1, hA₂.2.smul hc⟩, ?_⟩
        rw [smul_sub]
      · have hnegc : 0 ≤ -c := neg_nonneg.mpr hc
        refine ⟨(-c) • A₂, ⟨P.smul_mem (-c) hA₂.1, hA₂.2.smul hnegc⟩,
          (-c) • A₁, ⟨P.smul_mem (-c) hA₁.1, hA₁.2.smul hnegc⟩, ?_⟩
        rw [neg_smul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, smul_sub]
  · rintro ⟨T₁, hT₁, T₂, hT₂, rfl⟩
    rw [regularSubspace_def]
    exact Submodule.sub_mem _ (Submodule.subset_span hT₁) (Submodule.subset_span hT₂)

/-- An operator `T` lies in `regularSubspace P` if and only if `T ∈ P` and `±T ≤ S` for some
`S ∈ P`. -/
theorem mem_regularSubspace_iff [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    (P : Submodule ℝ (E →L[ℝ] F)) (T : E →L[ℝ] F) :
    T ∈ regularSubspace P ↔
      T ∈ P ∧ ∃ S ∈ P, OperatorLe (-S) T ∧ OperatorLe T S := by
  constructor
  · intro hT
    refine ⟨regularSubspace_le P hT, ?_⟩
    obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := (mem_regularSubspace_iff_exists_sub P T).mp hT
    refine ⟨T₁ + T₂, P.add_mem hT₁.1 hT₂.1, ?_, ?_⟩
    · intro x hx
      have h1 : -T₁ x ≤ T₁ x := (neg_nonpos.mpr (hT₁.2 hx)).trans (hT₁.2 hx)
      rw [neg_apply, add_apply, sub_apply, neg_add, sub_eq_add_neg]
      exact _root_.add_le_add h1 le_rfl
    · intro x hx
      have h2 : -T₂ x ≤ T₂ x := (neg_nonpos.mpr (hT₂.2 hx)).trans (hT₂.2 hx)
      rw [sub_apply, add_apply, sub_eq_add_neg]
      exact _root_.add_le_add le_rfl h2
  · rintro ⟨hTP, S, hSP, hneg, hpos⟩
    have h1 : (1 / 2 : ℝ) • (S + T) ∈ positiveConeOperators P := by
      refine ⟨P.smul_mem _ (P.add_mem hSP hTP), ?_⟩
      intro x hx
      rw [smul_apply, add_apply]
      refine smul_nonneg (by norm_num) ?_
      have hxle : -S x ≤ T x := by simpa only [neg_apply] using hneg hx
      have hle := _root_.add_le_add hxle (le_refl (S x))
      rw [neg_add_cancel, add_comm] at hle
      exact hle
    have h2 : (1 / 2 : ℝ) • (S - T) ∈ positiveConeOperators P := by
      refine ⟨P.smul_mem _ (P.sub_mem hSP hTP), ?_⟩
      intro x hx
      rw [smul_apply, sub_apply]
      exact smul_nonneg (by norm_num) (sub_nonneg.mpr (hpos hx))
    have hTeq : T = (1 / 2 : ℝ) • (S + T) - (1 / 2 : ℝ) • (S - T) := by
      rw [smul_add, smul_sub, add_sub_sub_cancel, ← add_smul]
      norm_num
    exact (mem_regularSubspace_iff_exists_sub P T).mpr ⟨_, h1, _, h2, hTeq⟩

end PositiveConeAndSpan

/-! ### Enveloping Space and Enveloping Norm -/

section EnvelopingSpaceDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- Wrapper type for `regularSubspace P` equipped with the enveloping norm structure. -/
@[ext]
structure EnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) : Type _ where
  /-- The underlying continuous linear operator in `E →L[ℝ] F`. -/
  val : E →L[ℝ] F
  /-- Membership of the operator in `regularSubspace P`. -/
  property : val ∈ regularSubspace P

/-- Construct an element of `EnvelopingSpace P` from an operator in `regularSubspace P`. -/
def toEnvelopingSpace {P : Submodule ℝ (E →L[ℝ] F)} (T : E →L[ℝ] F)
    (hT : T ∈ regularSubspace P) : EnvelopingSpace P :=
  ⟨T, hT⟩

/-- Equality characterization of `toEnvelopingSpace`. -/
theorem toEnvelopingSpace_def {P : Submodule ℝ (E →L[ℝ] F)} (T : E →L[ℝ] F)
    (hT : T ∈ regularSubspace P) : toEnvelopingSpace T hT = ⟨T, hT⟩ := by
  rfl

/-- The underlying operator of `toEnvelopingSpace T hT` is `T`. -/
@[simp, grind =]
theorem val_toEnvelopingSpace {P : Submodule ℝ (E →L[ℝ] F)} (T : E →L[ℝ] F)
    (hT : T ∈ regularSubspace P) : (toEnvelopingSpace T hT).val = T := by
  rfl

/-- Reconstructing an `EnvelopingSpace P` element from its value and membership returns itself. -/
@[simp, grind =]
theorem toEnvelopingSpace_val {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) :
    toEnvelopingSpace T.val T.property = T := by
  rfl

/-- The projection `EnvelopingSpace.val` is injective. -/
theorem val_injective {P : Submodule ℝ (E →L[ℝ] F)} :
    Function.Injective (fun T : EnvelopingSpace P ↦ T.val) :=
  fun _ _ h ↦ EnvelopingSpace.ext h

instance instZeroEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) : Zero (EnvelopingSpace P) where
  zero := ⟨0, (regularSubspace P).zero_mem⟩

instance instAddEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) : Add (EnvelopingSpace P) where
  add S T := ⟨S.val + T.val, (regularSubspace P).add_mem S.property T.property⟩

instance instNegEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) : Neg (EnvelopingSpace P) where
  neg T := ⟨-T.val, (regularSubspace P).neg_mem T.property⟩

instance instSubEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) : Sub (EnvelopingSpace P) where
  sub S T := ⟨S.val - T.val, (regularSubspace P).sub_mem S.property T.property⟩

instance instSMulNatEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    SMul ℕ (EnvelopingSpace P) where
  smul n T := ⟨n • T.val, (regularSubspace P).nsmul_mem T.property n⟩

instance instSMulIntEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    SMul ℤ (EnvelopingSpace P) where
  smul n T :=
    ⟨n • T.val, by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact (regularSubspace P).smul_mem _ T.property⟩

instance instSMulRealEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    SMul ℝ (EnvelopingSpace P) where
  smul c T := ⟨c • T.val, (regularSubspace P).smul_mem c T.property⟩

instance instAddCommGroupEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    AddCommGroup (EnvelopingSpace P) :=
  val_injective.addCommGroup EnvelopingSpace.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleRealEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    Module ℝ (EnvelopingSpace P) :=
  val_injective.module ℝ
    { toFun := EnvelopingSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Underlying operator of the zero element in `EnvelopingSpace P`. -/
@[simp, grind =]
theorem val_zero (P : Submodule ℝ (E →L[ℝ] F)) : (0 : EnvelopingSpace P).val = 0 :=
  rfl

/-- Underlying operator of a sum in `EnvelopingSpace P`. -/
@[simp, grind =]
theorem val_add {P : Submodule ℝ (E →L[ℝ] F)} (S T : EnvelopingSpace P) :
    (S + T).val = S.val + T.val :=
  rfl

/-- Underlying operator of a negation in `EnvelopingSpace P`. -/
@[simp, grind =]
theorem val_neg {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) : (-T).val = -T.val :=
  rfl

/-- Underlying operator of a difference in `EnvelopingSpace P`. -/
@[simp, grind =]
theorem val_sub {P : Submodule ℝ (E →L[ℝ] F)} (S T : EnvelopingSpace P) :
    (S - T).val = S.val - T.val :=
  rfl

/-- Underlying operator of a scalar multiple in `EnvelopingSpace P`. -/
@[simp, grind =]
theorem val_smul {P : Submodule ℝ (E →L[ℝ] F)} (c : ℝ) (T : EnvelopingSpace P) :
    (c • T).val = c • T.val :=
  rfl

/-- Linear inclusion of `EnvelopingSpace P` into `E →L[ℝ] F`. -/
def valLinearMap (P : Submodule ℝ (E →L[ℝ] F)) : EnvelopingSpace P →ₗ[ℝ] (E →L[ℝ] F) where
  toFun := EnvelopingSpace.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `valLinearMap P` returns `T.val`. -/
@[simp, grind =]
theorem valLinearMap_apply (P : Submodule ℝ (E →L[ℝ] F)) (T : EnvelopingSpace P) :
    valLinearMap P T = T.val := by
  rfl

/-- Underlying operator of a finite sum in `EnvelopingSpace P`. -/
@[simp]
theorem val_sum {P : Submodule ℝ (E →L[ℝ] F)} {ι : Type*} (s : Finset ι)
    (f : ι → EnvelopingSpace P) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (valLinearMap P) f s

end EnvelopingSpaceDef

section EnvelopingNormProps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- The set of operator norms of majorants `S ∈ P` satisfying `-S ≤ T.val ≤ S`. -/
def envelopingMajorantSet (P : Submodule ℝ (E →L[ℝ] F)) (T : EnvelopingSpace P) : Set ℝ :=
  {r : ℝ | ∃ S : E →L[ℝ] F, S ∈ P ∧ OperatorLe (-S) T.val ∧ OperatorLe T.val S ∧ r = ‖S‖}

/-- Equality characterization of `envelopingMajorantSet`. -/
theorem envelopingMajorantSet_def (P : Submodule ℝ (E →L[ℝ] F)) (T : EnvelopingSpace P) :
    envelopingMajorantSet P T =
      {r : ℝ | ∃ S : E →L[ℝ] F, S ∈ P ∧ OperatorLe (-S) T.val ∧ OperatorLe T.val S ∧ r = ‖S‖} := by
  rfl

/-- Membership characterization for `envelopingMajorantSet`. -/
theorem mem_envelopingMajorantSet_iff (P : Submodule ℝ (E →L[ℝ] F)) (T : EnvelopingSpace P)
    (r : ℝ) :
    r ∈ envelopingMajorantSet P T ↔
      ∃ S : E →L[ℝ] F, S ∈ P ∧ OperatorLe (-S) T.val ∧ OperatorLe T.val S ∧ r = ‖S‖ :=
  Iff.rfl

/-- The majorant-norm set `envelopingMajorantSet P T` is nonempty for every
`T : EnvelopingSpace P`. -/
theorem envelopingMajorantSet_nonempty [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    (P : Submodule ℝ (E →L[ℝ] F)) (T : EnvelopingSpace P) :
    (envelopingMajorantSet P T).Nonempty := by
  obtain ⟨_, S, hSP, hneg, hpos⟩ := (mem_regularSubspace_iff P T.val).mp T.property
  exact ⟨‖S‖, S, hSP, hneg, hpos, rfl⟩

/-- The majorant-norm set `envelopingMajorantSet P T` is bounded below by `0`. -/
theorem envelopingMajorantSet_bddBelow (P : Submodule ℝ (E →L[ℝ] F)) (T : EnvelopingSpace P) :
    BddBelow (envelopingMajorantSet P T) :=
  ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

/-- The enveloping norm of `T : EnvelopingSpace P`, defined as the infimum of operator norms of
majorants `S ∈ P` with `±T.val ≤ S`. -/
noncomputable def envelopingNorm {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) : ℝ :=
  sInf (envelopingMajorantSet P T)

/-- Equality characterization of `envelopingNorm`. -/
theorem envelopingNorm_def {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) :
    envelopingNorm T = sInf (envelopingMajorantSet P T) := by
  rfl

/-- Any majorant `S ∈ P` with `±T.val ≤ S` bounds `envelopingNorm T` from above by `‖S‖`. -/
theorem envelopingNorm_le_of_majorant {P : Submodule ℝ (E →L[ℝ] F)} {T : EnvelopingSpace P}
    {S : E →L[ℝ] F} (hSP : S ∈ P) (hneg : OperatorLe (-S) T.val)
    (hpos : OperatorLe T.val S) : envelopingNorm T ≤ ‖S‖ :=
  csInf_le (envelopingMajorantSet_bddBelow P T) ⟨S, hSP, hneg, hpos, rfl⟩

/-- If `envelopingNorm T < r`, there exists a majorant `S ∈ P` of `T.val` with `‖S‖ < r`. -/
theorem exists_majorant_lt_of_envelopingNorm_lt [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {P : Submodule ℝ (E →L[ℝ] F)} {T : EnvelopingSpace P} {r : ℝ} (hr : envelopingNorm T < r) :
    ∃ S : E →L[ℝ] F, S ∈ P ∧ OperatorLe (-S) T.val ∧ OperatorLe T.val S ∧ ‖S‖ < r := by
  obtain ⟨_, ⟨S, hSP, hneg, hpos, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (envelopingMajorantSet_bddBelow P T)
      (envelopingMajorantSet_nonempty P T)).mp hr
  exact ⟨S, hSP, hneg, hpos, hlt⟩

/-- The enveloping norm is nonnegative. -/
theorem envelopingNorm_nonneg {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) :
    0 ≤ envelopingNorm T :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- The enveloping norm of `0` is `0`. -/
theorem envelopingNorm_zero (P : Submodule ℝ (E →L[ℝ] F)) :
    envelopingNorm (0 : EnvelopingSpace P) = 0 := by
  refine le_antisymm ?_ (envelopingNorm_nonneg 0)
  have h0 := envelopingNorm_le_of_majorant (T := (0 : EnvelopingSpace P)) P.zero_mem
    (by rw [neg_zero]; exact operatorLe_refl 0) (operatorLe_refl 0)
  simpa only [norm_zero] using h0

private lemma envelopingNorm_smul_le [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {P : Submodule ℝ (E →L[ℝ] F)} (c : ℝ) (T : EnvelopingSpace P) :
    envelopingNorm (c • T) ≤ ‖c‖ * envelopingNorm T := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, norm_zero, zero_mul, envelopingNorm_zero, le_rfl]
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    suffices h : envelopingNorm (c • T) / ‖c‖ ≤ envelopingNorm T from
      ((div_le_iff₀ hcpos).mp h).trans_eq (mul_comm _ _)
    refine le_csInf (envelopingMajorantSet_nonempty P T) ?_
    rintro _ ⟨S, hSP, hneg, hpos, rfl⟩
    rw [div_le_iff₀ hcpos, mul_comm]
    have hS'mem : ‖c‖ • S ∈ P := P.smul_mem ‖c‖ hSP
    have hS'neg : OperatorLe (-(‖c‖ • S)) (c • T).val := by
      intro x hx
      rw [val_smul, neg_apply, smul_apply, smul_apply]
      rcases le_total 0 c with h0c | hc0
      · rw [Real.norm_of_nonneg h0c, ← smul_neg]
        exact smul_le_smul_of_nonneg_left (by simpa only [neg_apply] using hneg hx) h0c
      · have hnegc : 0 ≤ -c := neg_nonneg.mpr hc0
        rw [Real.norm_of_nonpos hc0, neg_smul]
        have hle := smul_le_smul_of_nonneg_left (hpos hx) hnegc
        rw [neg_smul, neg_smul] at hle
        exact neg_le.mp hle
    have hS'pos : OperatorLe (c • T).val (‖c‖ • S) := by
      intro x hx
      rw [val_smul, smul_apply, smul_apply]
      rcases le_total 0 c with h0c | hc0
      · rw [Real.norm_of_nonneg h0c]
        exact smul_le_smul_of_nonneg_left (hpos hx) h0c
      · have hnegc : 0 ≤ -c := neg_nonneg.mpr hc0
        rw [Real.norm_of_nonpos hc0, neg_smul]
        have hle := smul_le_smul_of_nonneg_left (by simpa only [neg_apply] using hneg hx) hnegc
        rw [smul_neg, neg_smul, neg_smul, neg_le_neg_iff] at hle
        exact hle
    calc
      envelopingNorm (c • T) ≤ ‖‖c‖ • S‖ := envelopingNorm_le_of_majorant hS'mem hS'neg hS'pos
      _ = ‖c‖ * ‖S‖ := by rw [norm_smul, norm_norm]

/-- The enveloping norm is positively homogeneous:
`envelopingNorm (c • T) = ‖c‖ * envelopingNorm T`. -/
theorem envelopingNorm_smul [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {P : Submodule ℝ (E →L[ℝ] F)} (c : ℝ) (T : EnvelopingSpace P) :
    envelopingNorm (c • T) = ‖c‖ * envelopingNorm T := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, norm_zero, zero_mul, envelopingNorm_zero]
  · refine le_antisymm (envelopingNorm_smul_le c T) ?_
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := envelopingNorm_smul_le c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ hcpos).mp hinv

/-- The enveloping norm satisfies negation invariance. -/
theorem envelopingNorm_neg [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) :
    envelopingNorm (-T) = envelopingNorm T := by
  have h : -T = (-1 : ℝ) • T := (neg_one_smul ℝ T).symm
  rw [h, envelopingNorm_smul, norm_neg, norm_one, one_mul]

/-- The enveloping norm satisfies the triangle inequality. -/
theorem envelopingNorm_add_le [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {P : Submodule ℝ (E →L[ℝ] F)} (S T : EnvelopingSpace P) :
    envelopingNorm (S + T) ≤ envelopingNorm S + envelopingNorm T := by
  have hstep : ∀ r₁ ∈ envelopingMajorantSet P S, ∀ r₂ ∈ envelopingMajorantSet P T,
      envelopingNorm (S + T) ≤ r₁ + r₂ := by
    rintro _ ⟨A, hAP, hAneg, hApos, rfl⟩ _ ⟨B, hBP, hBneg, hBpos, rfl⟩
    have hABneg : OperatorLe (-(A + B)) (S + T).val := by
      rw [neg_add, val_add]
      exact hAneg.add_le_add hBneg
    have hABpos : OperatorLe (S + T).val (A + B) := by
      rw [val_add]
      exact hApos.add_le_add hBpos
    calc
      envelopingNorm (S + T) ≤ ‖A + B‖ :=
        envelopingNorm_le_of_majorant (P.add_mem hAP hBP) hABneg hABpos
      _ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
  have h1 : ∀ r₁ ∈ envelopingMajorantSet P S,
      envelopingNorm (S + T) - r₁ ≤ envelopingNorm T := fun r₁ hr₁ ↦
    le_csInf (envelopingMajorantSet_nonempty P T) fun r₂ hr₂ ↦
      sub_le_iff_le_add'.mpr (hstep r₁ hr₁ r₂ hr₂)
  have h2 : envelopingNorm (S + T) - envelopingNorm T ≤ envelopingNorm S :=
    le_csInf (envelopingMajorantSet_nonempty P S) fun r₁ hr₁ ↦
      sub_le_iff_le_add'.mpr (by linarith [h1 r₁ hr₁])
  linarith

noncomputable instance instNormEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    Norm (EnvelopingSpace P) where
  norm := envelopingNorm

/-- The norm on `EnvelopingSpace P` equals `envelopingNorm`. -/
theorem norm_envelopingSpace_def {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) :
    ‖T‖ = envelopingNorm T :=
  rfl

end EnvelopingNormProps

section EnvelopingNormSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F]

/-- The operator norm of `T.val` is bounded above by twice the enveloping norm of `T`. -/
theorem opNorm_le_two_mul_envelopingNorm {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) :
    ‖T.val‖ ≤ 2 * envelopingNorm T := by
  suffices h : ‖T.val‖ / 2 ≤ envelopingNorm T by linarith
  refine le_csInf (envelopingMajorantSet_nonempty P T) ?_
  rintro _ ⟨S, _, hneg, hpos, rfl⟩
  rw [div_le_iff₀ two_pos, mul_comm]
  refine ContinuousLinearMap.opNorm_le_bound T.val (by positivity) fun x ↦ ?_
  have hnonneg : ∀ ⦃y : E⦄, 0 ≤ y → ‖T.val y‖ ≤ ‖S‖ * ‖y‖ := by
    intro y hy
    have habs : |T.val y| ≤ S y := OperatorLe.abs_le_of_neg_le_of_le hneg hpos hy
    have hSnonneg : 0 ≤ S y := (abs_nonneg (T.val y)).trans habs
    have hnorm : ‖T.val y‖ ≤ ‖S y‖ :=
      HasSolidNorm.solid (habs.trans_eq (abs_of_nonneg hSnonneg).symm)
    exact hnorm.trans (S.le_opNorm y)
  have hpos_le : ‖x⁺‖ ≤ ‖x‖ := by
    have habs : |x⁺| ≤ |x| := by
      rw [abs_of_nonneg (posPart_nonneg x), ← posPart_add_negPart x]
      exact le_add_of_nonneg_right (negPart_nonneg x)
    exact HasSolidNorm.solid habs
  have hneg_le : ‖x⁻‖ ≤ ‖x‖ := by
    have habs : |x⁻| ≤ |x| := by
      rw [abs_of_nonneg (negPart_nonneg x), ← posPart_add_negPart x]
      exact le_add_of_nonneg_left (posPart_nonneg x)
    exact HasSolidNorm.solid habs
  calc
    ‖T.val x‖ = ‖T.val (x⁺ - x⁻)‖ := by rw [posPart_sub_negPart]
    _ = ‖T.val x⁺ - T.val x⁻‖ := by rw [map_sub]
    _ ≤ ‖T.val x⁺‖ + ‖T.val x⁻‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖x⁺‖ + ‖S‖ * ‖x⁻‖ := add_le_add (hnonneg (posPart_nonneg x))
      (hnonneg (negPart_nonneg x))
    _ ≤ ‖S‖ * ‖x‖ + ‖S‖ * ‖x‖ := by
      have hS0 : 0 ≤ ‖S‖ := norm_nonneg S
      exact add_le_add (mul_le_mul_of_nonneg_left hpos_le hS0)
        (mul_le_mul_of_nonneg_left hneg_le hS0)
    _ = 2 * ‖S‖ * ‖x‖ := by ring

/-- An element of `EnvelopingSpace P` has enveloping norm `0` if and only if it is `0`. -/
theorem envelopingNorm_eq_zero_iff {P : Submodule ℝ (E →L[ℝ] F)} (T : EnvelopingSpace P) :
    envelopingNorm T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ envelopingNorm_zero P⟩
  refine val_injective (ContinuousLinearMap.ext fun x ↦ ?_)
  dsimp only
  rw [val_zero, zero_apply]
  refine norm_le_zero_iff.mp ?_
  calc
    ‖T.val x‖ ≤ ‖T.val‖ * ‖x‖ := T.val.le_opNorm x
    _ ≤ (2 * envelopingNorm T) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (opNorm_le_two_mul_envelopingNorm T) (norm_nonneg x)
    _ = 0 := by rw [h, mul_zero, zero_mul]

noncomputable instance instNormedAddCommGroupEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    NormedAddCommGroup (EnvelopingSpace P) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := envelopingNorm_nonneg
      norm_smul := envelopingNorm_smul
      norm_triangle := envelopingNorm_add_le
      norm_eq_zero_iff := envelopingNorm_eq_zero_iff }

noncomputable instance instNormedSpaceEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F)) :
    NormedSpace ℝ (EnvelopingSpace P) where
  norm_smul_le c T := (envelopingNorm_smul c T).le

/-- The inclusion `EnvelopingSpace P → (E →L[ℝ] F)` is `2`-Lipschitz. -/
theorem lipschitzWith_envelopingSpace_val (P : Submodule ℝ (E →L[ℝ] F)) :
    LipschitzWith 2 (fun T : EnvelopingSpace P ↦ T.val) := by
  refine LipschitzWith.of_dist_le_mul fun S T ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← val_sub, NNReal.coe_ofNat]
  exact opNorm_le_two_mul_envelopingNorm (S - T)

/-- The canonical inclusion `EnvelopingSpace P → (E →L[ℝ] F)` is continuous. -/
@[fun_prop]
theorem continuous_envelopingSpace_val (P : Submodule ℝ (E →L[ℝ] F)) :
    Continuous (fun T : EnvelopingSpace P ↦ T.val) :=
  (lipschitzWith_envelopingSpace_val P).continuous

/-- The canonical inclusion `EnvelopingSpace P →L[ℝ] (E →L[ℝ] F)` as a continuous linear map
of norm at most `2`. -/
noncomputable def valCLM (P : Submodule ℝ (E →L[ℝ] F)) : EnvelopingSpace P →L[ℝ] (E →L[ℝ] F) :=
  (valLinearMap P).mkContinuous 2 fun T ↦ opNorm_le_two_mul_envelopingNorm T

/-- Application of `valCLM P` returns the underlying operator `T.val`. -/
@[simp, grind =]
theorem valCLM_apply (P : Submodule ℝ (E →L[ℝ] F)) (T : EnvelopingSpace P) :
    valCLM P T = T.val := by
  rfl

/-- Norm bound `‖valCLM P‖ ≤ 2`. -/
theorem norm_valCLM_le (P : Submodule ℝ (E →L[ℝ] F)) : ‖valCLM P‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

end EnvelopingNormSpace

/-! ### Completeness under the Enveloping Norm -/

section Completeness

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]

private lemma telescoping_diff_sum {A : Type*} [AddCommGroup A] (a : ℕ → A) (m N : ℕ) :
    ∑ k ∈ Finset.range N, (a (m + k + 1) - a (m + k)) = a (m + N) - a m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_assoc]
    abel

/-- If `P : Submodule ℝ (E →L[ℝ] F)` is closed in the operator norm and `F` is a Banach
lattice, then `EnvelopingSpace P` is complete under the enveloping norm. -/
theorem instCompleteSpaceEnvelopingSpace (P : Submodule ℝ (E →L[ℝ] F))
    (hP : IsClosed (P : Set (E →L[ℝ] F))) : CompleteSpace (EnvelopingSpace P) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨φ, hφmono, hφdist⟩ :=
    Metric.exists_subseq_bounded_of_cauchySeq u hu (fun k ↦ (1 / 2 : ℝ) ^ k) (fun _ ↦ by positivity)
  have hstep : ∀ k : ℕ, envelopingNorm (u (φ (k + 1)) - u (φ k)) < (1 / 2 : ℝ) ^ k := by
    intro k
    simpa only [← norm_envelopingSpace_def, ← dist_eq_norm] using
      hφdist k (φ (k + 1)) (hφmono.monotone (Nat.le_succ k))
  choose S hS using fun k : ℕ ↦ exists_majorant_lt_of_envelopingNorm_lt (hstep k)
  let d : ℕ → E →L[ℝ] F := fun k ↦ (u (φ (k + 1))).val - (u (φ k)).val
  have hS_norm_summable : ∀ m : ℕ, Summable (fun k : ℕ ↦ ‖S (m + k)‖) := by
    intro m
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hS (m + k)).2.2.2.le) ?_
    exact summable_geometric_two.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
  have hS_summable : ∀ m : ℕ, Summable (fun k : ℕ ↦ S (m + k)) := fun m ↦
    Summable.of_norm (hS_norm_summable m)
  have hd_summable : Summable d := by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left 2) fun k ↦ ?_
    have hnorm := opNorm_le_two_mul_envelopingNorm (u (φ (k + 1)) - u (φ k))
    rw [val_sub] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (hstep k).le zero_le_two)
  let T₀ : E →L[ℝ] F := (u (φ 0)).val + ∑' k : ℕ, d k
  have hφ_tendsto : Tendsto (fun N : ℕ ↦ (u (φ N)).val) atTop (𝓝 T₀) := by
    have hsum := hd_summable.hasSum.tendsto_sum_nat
    have htel : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, d k) =
        fun N : ℕ ↦ (u (φ N)).val - (u (φ 0)).val := by
      funext N
      simpa only [d, zero_add] using telescoping_diff_sum (fun n ↦ (u (φ n)).val) 0 N
    rw [htel] at hsum
    have hadd := hsum.const_add (u (φ 0)).val
    simpa only [T₀, add_sub_cancel] using hadd
  have hT₀_mem_P : T₀ ∈ P := by
    refine hP.mem_of_tendsto hφ_tendsto (Eventually.of_forall fun N ↦ ?_)
    exact regularSubspace_le P (u (φ N)).property
  let U : ℕ → E →L[ℝ] F := fun m ↦ ∑' k : ℕ, S (m + k)
  have hU_mem_P : ∀ m : ℕ, U m ∈ P := by
    intro m
    refine hP.mem_of_tendsto (hS_summable m).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ ?_)
    exact P.sum_mem fun k _ ↦ (hS (m + k)).1
  have hU_maj : ∀ m : ℕ, OperatorLe (-U m) (T₀ - (u (φ m)).val) ∧
      OperatorLe (T₀ - (u (φ m)).val) (U m) := by
    intro m
    have hU_tendsto : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, S (m + k)) atTop (𝓝 (U m)) :=
      (hS_summable m).hasSum.tendsto_sum_nat
    have hd_tendsto : Tendsto (fun N ↦ (u (φ (m + N))).val - (u (φ m)).val) atTop
        (𝓝 (T₀ - (u (φ m)).val)) := by
      have hshift : Tendsto (fun N ↦ (u (φ (m + N))).val) atTop (𝓝 T₀) := by
        simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat m).mpr hφ_tendsto
      exact hshift.sub_const (u (φ m)).val
    have hmaj_fin : ∀ N : ℕ,
        OperatorLe (-(∑ k ∈ Finset.range N, S (m + k))) ((u (φ (m + N))).val - (u (φ m)).val) ∧
        OperatorLe ((u (φ (m + N))).val - (u (φ m)).val) (∑ k ∈ Finset.range N, S (m + k)) := by
      intro N
      have htel : (u (φ (m + N))).val - (u (φ m)).val = ∑ k ∈ Finset.range N, d (m + k) :=
        (telescoping_diff_sum (fun n ↦ (u (φ n)).val) m N).symm
      rw [htel]
      refine ⟨?_, ?_⟩
      · rw [← Finset.sum_neg_distrib]
        exact OperatorLe.sum (Finset.range N) fun k _ ↦ by
          simpa only [d, val_sub] using (hS (m + k)).2.1
      · exact OperatorLe.sum (Finset.range N) fun k _ ↦ by
          simpa only [d, val_sub] using (hS (m + k)).2.2.1
    refine ⟨?_, ?_⟩
    · exact OperatorLe.tendsto hU_tendsto.neg hd_tendsto
        (Eventually.of_forall fun N ↦ (hmaj_fin N).1)
    · exact OperatorLe.tendsto hd_tendsto hU_tendsto
        (Eventually.of_forall fun N ↦ (hmaj_fin N).2)
  have hT₀_reg : T₀ ∈ regularSubspace P := by
    have hdiff_reg : T₀ - (u (φ 0)).val ∈ regularSubspace P :=
      (mem_regularSubspace_iff P (T₀ - (u (φ 0)).val)).mpr
        ⟨P.sub_mem hT₀_mem_P (regularSubspace_le P (u (φ 0)).property),
          U 0, hU_mem_P 0, hU_maj 0⟩
    simpa only [sub_add_cancel] using (regularSubspace P).add_mem hdiff_reg (u (φ 0)).property
  let L : EnvelopingSpace P := toEnvelopingSpace T₀ hT₀_reg
  refine ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hu hφmono.tendsto_atTop ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ m : ℕ, ‖u (φ m) - L‖ ≤ (1 / 2 : ℝ) ^ m * 2 := by
    intro m
    rw [norm_sub_rev, norm_envelopingSpace_def]
    have hnorm_U : envelopingNorm (L - u (φ m)) ≤ ‖U m‖ := by
      refine envelopingNorm_le_of_majorant (hU_mem_P m) ?_ ?_
      · dsimp [L]
        simpa only [val_sub, val_toEnvelopingSpace] using (hU_maj m).1
      · dsimp [L]
        simpa only [val_sub, val_toEnvelopingSpace] using (hU_maj m).2
    have hsum_geom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (m + k)) ((1 / 2 : ℝ) ^ m * 2) := by
      have hg : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
        convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        norm_num
      simpa only [pow_add] using hg.mul_left ((1 / 2 : ℝ) ^ m)
    have hU_norm : ‖U m‖ ≤ (1 / 2 : ℝ) ^ m * 2 :=
      tsum_of_norm_bounded hsum_geom fun k ↦ (hS (m + k)).2.2.2.le
    exact hnorm_U.trans hU_norm
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul] using hpow.mul_const 2

/-- Typeclass instance form of completeness for `EnvelopingSpace P` given
`[Fact (IsClosed (P : Set (E →L[ℝ] F)))]`. -/
instance instCompleteSpaceEnvelopingSpaceOfFact (P : Submodule ℝ (E →L[ℝ] F))
    [hP : Fact (IsClosed (P : Set (E →L[ℝ] F)))] : CompleteSpace (EnvelopingSpace P) :=
  instCompleteSpaceEnvelopingSpace P hP.out

end Completeness

end Papers.arxiv_2401_08792

end
