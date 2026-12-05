module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumajit Dey, Sudip Kumar Acharyya,
   Dhananjoy Mandal, "Structure spaces and allied problems on a class of rings of measurable
   functions", arXiv:2408.00505 (v1), https://arxiv.org/abs/2408.00505v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_00505/README.md.
-/

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.BooleanSubalgebra

import PaperLib.Order.BooleanAlgebra.SigmaComplete
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.MetricSpace.Sequences

/-!
# $\chi$-Rings, Measurable Filters, and Surjective $\mathcal{Z}_S$-Correspondences

This module formalizes the foundational function-ring, filter, ultrafilter, and local-invertibility
structures from Sections 1 and 2 of Soumajit Dey, Sudip Kumar Acharyya, and Dhananjoy Mandal,
*Structure spaces and allied problems on a class of rings of measurable functions*
(`arXiv:2408.00505v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_00505.MeasurableFun`, `Papers.arxiv_2408_00505.MeasurableFun.const`,
  `Papers.arxiv_2408_00505.chi`, `Papers.arxiv_2408_00505.zeroSet`,
  `Papers.arxiv_2408_00505.pointwiseInv`,
  `Papers.arxiv_2408_00505.instIsVonNeumannRegularMeasurableFun`,
  `Papers.arxiv_2408_00505.isUnit_measurableFun_iff_zeroSet_eq_empty`: ambient commutative
  reduced lattice-ordered $\mathbb{R}$-algebra $\mathcal{M}(X, \mathcal{A})$ of real-valued
  measurable functions, characteristic functions, zero sets, and von Neumann regularity.
- `Papers.arxiv_2408_00505.boundedSubring`,
  `Papers.arxiv_2408_00505.IsIntermediateMeasurableRing`,
  `Papers.arxiv_2408_00505.IsChiRing`, `Papers.arxiv_2408_00505.chiSubring`,
  `Papers.arxiv_2408_00505.finiteIntRangeSubring`,
  `Papers.arxiv_2408_00505.finiteIntRangeSubring_le`,
  `Papers.arxiv_2408_00505.finiteIntRangeSubring_eq_sInf`,
  `Papers.arxiv_2408_00505.chiRingAddIdeal`,
  `Papers.arxiv_2408_00505.not_isIntermediateMeasurableRing_chiRingAddIdeal`,
  `Papers.arxiv_2408_00505.simpleSubring`,
  `Papers.arxiv_2408_00505.simpleSubring_lt_boundedSubring`,
  `Papers.arxiv_2408_00505.not_isIntermediateMeasurableRing_simpleSubring`,
  `Papers.arxiv_2408_00505.instInfiniteMeasurableSetSubtypeIccZeroOne`: bounded, intermediate,
  finite-integer-range, $\mathcal{M}_F + I$, and simple $\chi$-rings, non-intermediate separation
  theorems, and the Borel $[0, 1]$ instance.
- `Papers.arxiv_2408_00505.measurableBooleanSubalgebra`,
  `Papers.arxiv_2408_00505.IsMeasurableFilter`, `Papers.arxiv_2408_00505.MeasurableFilter`,
  `Papers.arxiv_2408_00505.MeasurableFilter.equivProperPFilter`,
  `Papers.arxiv_2408_00505.MeasurableUltrafilter`,
  `Papers.arxiv_2408_00505.MeasurableUltrafilter.toFilter`,
  `Papers.arxiv_2408_00505.MeasurableUltrafilter.sets`,
  `Papers.arxiv_2408_00505.stoneSet`: $\mathcal{A}$-filters, $\mathcal{A}$-ultrafilters, and the
  compact Hausdorff zero-dimensional Stone space $(\mathcal{U}_X, \tau)$ with clopen basis $S_E$.
- `Papers.arxiv_2408_00505.IsSetRegular`, `Papers.arxiv_2408_00505.zSet`,
  `Papers.arxiv_2408_00505.zIdealSet`, `Papers.arxiv_2408_00505.zIdealFilter`,
  `Papers.arxiv_2408_00505.zAmbientSet`, `Papers.arxiv_2408_00505.zAmbientPreimage`,
  `Papers.arxiv_2408_00505.zPreimageIdeal`,
  `Papers.arxiv_2408_00505.zIdealSet_preimage_inter`,
  `Papers.arxiv_2408_00505.zIdealFilter_surjective`,
  `Papers.arxiv_2408_00505.IsPseudoPrimeIdeal`,
  `Papers.arxiv_2408_00505.zIdealUltrafilter`,
  `Papers.arxiv_2408_00505.zIdealSet_eq_of_isPseudoPrimeIdeal_le`,
  `Papers.arxiv_2408_00505.zMap`,
  `Papers.arxiv_2408_00505.exists_isMaximal_zIdealSet_eq`,
  `Papers.arxiv_2408_00505.zMap_surjective`: $E$-regularity, $\mathcal{Z}_S(f)$ and
  $\mathcal{Z}_S[I]$, filter and ultrafilter surjections, and pseudo-prime extension invariance.

## Source correspondence

- Section 1 (lines 88–101): `MeasurableFun`, `boundedSubring`, `IsIntermediateMeasurableRing`,
  `IsChiRing`, `simpleSubring`, `instInfiniteMeasurableSetSubtypeIccZeroOne`,
  `not_isIntermediateMeasurableRing_simpleSubring`, `instIsVonNeumannRegularMeasurableFun`.
- Definition 2.1 & examples (lines 107–110): `IsChiRing`, `finiteIntRangeSubring`,
  `finiteIntRangeSubring_le`, `finiteIntRangeSubring_eq_sInf`,
  `not_isIntermediateMeasurableRing_finiteIntRangeSubring`, `chiRingAddIdeal`,
  `not_isIntermediateMeasurableRing_chiRingAddIdeal`, `simpleSubring_lt_boundedSubring`.
- Definition 2.2 & filter preliminaries (lines 112–118): `IsSetRegular`, `zSet`, `zIdealSet`,
  `zIdealFilter`, `zAmbientSet`, `zAmbientPreimage`, `zPreimageIdeal`,
  `isMeasurableFilter_zSet_iff`, `isMeasurableFilter_zIdealSet`, `mem_zAmbientSet_iff`.
- Theorem 2.3 & Remark 2.4: `zIdealSet_preimage_inter`,
  `zPreimageIdeal_comap_ne_top`, `zIdealFilter_surjective`.
- Theorem 2.5 & Remark 2.6: `IsPseudoPrimeIdeal`,
  `zIdealUltrafilter`, `zIdealUltrafilter_sets`, `zIdealSet_eq_of_isPseudoPrimeIdeal_le`,
  `zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal`, `chiSubring_compl_mem_iff_mem_zIdealSet`,
  `chiSubring_mem_iff_compl_mem_zIdealSet`.
- Theorem 2.7, Remark 2.8 & Stone basis (line 182):
  `exists_isMaximal_zIdealSet_eq`, `zMap`, `zMap_surjective`, `stoneSet`,
  `isTopologicalBasis_stoneSet`, `eq_sInter_stoneSet_of_isClosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00505

/-! ### 1. Ambient Ring $\mathcal{M}(X, \mathcal{A})$ of Measurable Real-Valued Functions -/

/-- The ambient ring $\mathcal{M}(X, \mathcal{A})$ of all $\mathcal{A}$-measurable real-valued
functions on a measurable space `X`. -/
@[ext]
structure MeasurableFun (X : Type*) [MeasurableSpace X] where
  /-- The underlying function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Measurability of `toFun`. -/
  measurable_toFun : Measurable toFun

namespace MeasurableFun

section BasicAPI

variable {X : Type*} [MeasurableSpace X]

instance instFunLike : FunLike (MeasurableFun X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem coe_mk (f : X → ℝ) (hf : Measurable f) :
    ⇑(⟨f, hf⟩ : MeasurableFun X) = f := rfl
@[simp, grind =] theorem mk_apply (f : X → ℝ) (hf : Measurable f) (x : X) :
    (⟨f, hf⟩ : MeasurableFun X) x = f x := rfl
@[simp, grind =] theorem toFun_eq_coe (f : MeasurableFun X) : f.toFun = ⇑f := rfl

/-- Every element of `MeasurableFun X` is measurable. -/
@[fun_prop] theorem measurable (f : MeasurableFun X) : Measurable (f : X → ℝ) := f.measurable_toFun

variable (X) in
/-- The constant measurable function taking value `r : ℝ` everywhere on `X`. -/
def const (r : ℝ) : MeasurableFun X := ⟨fun _ ↦ r, measurable_const⟩

/-- Definitional unfolding of `MeasurableFun.const`. -/
theorem const_def (r : ℝ) : const X r = ⟨fun _ ↦ r, measurable_const⟩ := rfl
@[simp, grind =] theorem const_apply (r : ℝ) (x : X) : const X r x = r := rfl

instance instZero : Zero (MeasurableFun X) := ⟨⟨0, measurable_const⟩⟩
instance instOne : One (MeasurableFun X) := ⟨⟨1, measurable_const⟩⟩
instance instAdd : Add (MeasurableFun X) := ⟨fun f g ↦ ⟨⇑f + ⇑g, f.measurable.add g.measurable⟩⟩
instance instNeg : Neg (MeasurableFun X) := ⟨fun f ↦ ⟨-⇑f, f.measurable.neg⟩⟩
instance instSub : Sub (MeasurableFun X) := ⟨fun f g ↦ ⟨⇑f - ⇑g, f.measurable.sub g.measurable⟩⟩
instance instMul : Mul (MeasurableFun X) := ⟨fun f g ↦ ⟨⇑f * ⇑g, f.measurable.mul g.measurable⟩⟩
instance instNatCast : NatCast (MeasurableFun X) := ⟨fun n ↦ ⟨(n : X → ℝ), measurable_const⟩⟩
instance instIntCast : IntCast (MeasurableFun X) := ⟨fun z ↦ ⟨(z : X → ℝ), measurable_const⟩⟩
instance instPow : Pow (MeasurableFun X) ℕ := ⟨fun f n ↦ ⟨(⇑f) ^ n, f.measurable.pow_const n⟩⟩
instance instSMulReal : SMul ℝ (MeasurableFun X) := ⟨fun r f ↦ ⟨r • ⇑f, f.measurable.const_smul r⟩⟩
instance instSMulNat : SMul ℕ (MeasurableFun X) := ⟨fun n f ↦ ⟨n • ⇑f, f.measurable.const_smul n⟩⟩
instance instSMulInt : SMul ℤ (MeasurableFun X) := ⟨fun z f ↦ ⟨z • ⇑f, f.measurable.const_smul z⟩⟩

@[simp, grind =] theorem zero_apply (x : X) : (0 : MeasurableFun X) x = 0 := rfl
@[simp, grind =] theorem one_apply (x : X) : (1 : MeasurableFun X) x = 1 := rfl
@[simp, grind =] theorem add_apply (f g : MeasurableFun X) (x : X) : (f + g) x = f x + g x := rfl
@[simp, grind =] theorem neg_apply (f : MeasurableFun X) (x : X) : (-f) x = -f x := rfl
@[simp, grind =] theorem sub_apply (f g : MeasurableFun X) (x : X) : (f - g) x = f x - g x := rfl
@[simp, grind =] theorem mul_apply (f g : MeasurableFun X) (x : X) : (f * g) x = f x * g x := rfl
@[simp, grind =] theorem natCast_apply (n : ℕ) (x : X) : (n : MeasurableFun X) x = n := rfl
@[simp, grind =] theorem intCast_apply (z : ℤ) (x : X) : (z : MeasurableFun X) x = z := rfl
@[simp, grind =]
theorem pow_apply (f : MeasurableFun X) (n : ℕ) (x : X) : (f ^ n) x = f x ^ n := rfl
@[simp, grind =]
theorem smul_apply (r : ℝ) (f : MeasurableFun X) (x : X) : (r • f) x = r * f x := rfl

@[simp, norm_cast] theorem coe_zero : ⇑(0 : MeasurableFun X) = 0 := rfl
@[simp, norm_cast] theorem coe_one : ⇑(1 : MeasurableFun X) = 1 := rfl
@[simp, norm_cast] theorem coe_add (f g : MeasurableFun X) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp, norm_cast] theorem coe_neg (f : MeasurableFun X) : ⇑(-f) = -⇑f := rfl
@[simp, norm_cast] theorem coe_sub (f g : MeasurableFun X) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp, norm_cast] theorem coe_mul (f g : MeasurableFun X) : ⇑(f * g) = ⇑f * ⇑g := rfl
@[simp, norm_cast] theorem coe_pow (f : MeasurableFun X) (n : ℕ) : ⇑(f ^ n) = (⇑f) ^ n := rfl
@[simp, norm_cast] theorem coe_smul (r : ℝ) (f : MeasurableFun X) : ⇑(r • f) = r • ⇑f := rfl

/-- Pointwise commutative ring structure on `MeasurableFun X`. -/
instance instCommRing : CommRing (MeasurableFun X) :=
  DFunLike.coe_injective.commRing _
    coe_zero coe_one coe_add coe_mul coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) coe_pow (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Coercion `MeasurableFun X →+* (X → ℝ)` as a ring homomorphism. -/
def coeFnRingHom : MeasurableFun X →+* (X → ℝ) where
  toFun := DFunLike.coe
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `MeasurableFun.coeFnRingHom`. -/
theorem coeFnRingHom_def :
    (coeFnRingHom (X := X) : MeasurableFun X → (X → ℝ)) = DFunLike.coe := rfl
@[simp, grind =] theorem coeFnRingHom_apply (f : MeasurableFun X) : coeFnRingHom f = ⇑f := rfl

/-- Pointwise evaluation of a finite sum in `MeasurableFun X`. -/
@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → MeasurableFun X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact rfl
  | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, add_apply, ih]

/-- `MeasurableFun X` is a reduced ring. -/
instance instIsReduced : IsReduced (MeasurableFun X) where
  eq_zero f := fun ⟨n, hn⟩ ↦ DFunLike.ext _ _ fun x ↦
    eq_zero_of_pow_eq_zero (n := n) (by simpa [pow_apply] using DFunLike.congr_fun hn x)

/-- Pointwise partial order on `MeasurableFun X`. -/
instance instPartialOrder : PartialOrder (MeasurableFun X) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective
@[simp, grind =] theorem le_def {f g : MeasurableFun X} : f ≤ g ↔ ∀ x : X, f x ≤ g x := Iff.rfl

instance instMax : Max (MeasurableFun X) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x ⊔ g x, Measurable.sup f.measurable g.measurable⟩⟩
instance instMin : Min (MeasurableFun X) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x ⊓ g x, Measurable.inf f.measurable g.measurable⟩⟩

@[simp, grind =] theorem sup_apply (f g : MeasurableFun X) (x : X) : (f ⊔ g) x = f x ⊔ g x := rfl
@[simp, grind =] theorem inf_apply (f g : MeasurableFun X) (x : X) : (f ⊓ g) x = f x ⊓ g x := rfl

/-- Pointwise lattice structure on `MeasurableFun X`. -/
instance instLattice : Lattice (MeasurableFun X) :=
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise distributive lattice structure on `MeasurableFun X`. -/
instance instDistribLattice : DistribLattice (MeasurableFun X) :=
  DFunLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (MeasurableFun X) :=
  Function.Injective.module ℝ coeFnRingHom.toAddMonoidHom DFunLike.coe_injective coe_smul

/-- Constant-function ring homomorphism `ℝ →+* MeasurableFun X`. -/
def constRingHom : ℝ →+* MeasurableFun X where
  toFun := const X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `MeasurableFun.constRingHom`. -/
theorem constRingHom_def (r : ℝ) : constRingHom r = const X r := rfl
@[simp, grind =] theorem constRingHom_apply (r : ℝ) (x : X) : constRingHom r x = r := rfl

/-- `ℝ`-algebra structure on `MeasurableFun X` via constant functions. -/
instance instAlgebraReal : Algebra ℝ (MeasurableFun X) where
  algebraMap := constRingHom
  commutes' r f := DFunLike.ext _ _ fun x ↦ mul_comm r (f x)
  smul_def' _ _ := rfl

@[simp, grind =]
theorem algebraMap_apply (r : ℝ) (x : X) : algebraMap ℝ (MeasurableFun X) r x = r := rfl
theorem algebraMap_eq_const (r : ℝ) : algebraMap ℝ (MeasurableFun X) r = const X r := rfl

@[simp] theorem const_zero : const X 0 = 0 := rfl
@[simp] theorem const_one : const X 1 = 1 := rfl
@[simp] theorem const_add (r s : ℝ) : const X (r + s) = const X r + const X s := rfl
@[simp] theorem const_sub (r s : ℝ) : const X (r - s) = const X r - const X s := rfl
@[simp] theorem const_neg (r : ℝ) : const X (-r) = -const X r := rfl
@[simp] theorem const_mul (r s : ℝ) : const X (r * s) = const X r * const X s := rfl
@[simp] theorem const_natCast (n : ℕ) : const X (n : ℝ) = (n : MeasurableFun X) := rfl
@[simp] theorem const_intCast (z : ℤ) : const X (z : ℝ) = (z : MeasurableFun X) := rfl

/-- Over a nonempty measurable space `X`, `MeasurableFun X` is nontrivial. -/
instance instNontrivial [Nonempty X] : Nontrivial (MeasurableFun X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨0, 1, fun h ↦ zero_ne_one (DFunLike.congr_fun h x₀)⟩⟩

end BasicAPI

end MeasurableFun

section AmbientOperations

variable {X : Type*} [MeasurableSpace X]

/-- Characteristic function $\chi_E \in \mathcal{M}(X, \mathcal{A})$ of a measurable set `E`. -/
noncomputable def chi (E : Set X) (hE : MeasurableSet E) : MeasurableFun X :=
  ⟨E.indicator 1, measurable_one.indicator hE⟩

/-- Definitional unfolding of `chi`. -/
theorem chi_def (E : Set X) (hE : MeasurableSet E) :
    chi E hE = ⟨E.indicator 1, measurable_one.indicator hE⟩ := rfl
@[simp, grind =] theorem chi_apply (E : Set X) (hE : MeasurableSet E) (x : X) :
    chi E hE x = E.indicator (1 : X → ℝ) x := rfl
theorem chi_apply_of_mem {E : Set X} (hE : MeasurableSet E) {x : X} (hx : x ∈ E) :
    chi E hE x = 1 := Set.indicator_of_mem hx 1
theorem chi_apply_of_notMem {E : Set X} (hE : MeasurableSet E) {x : X} (hx : x ∉ E) :
    chi E hE x = 0 := Set.indicator_of_notMem hx 1

@[simp, grind =] theorem chi_empty : chi (∅ : Set X) MeasurableSet.empty = 0 := by ext x; simp
@[simp, grind =] theorem chi_univ : chi (Set.univ : Set X) MeasurableSet.univ = 1 := by ext x; simp
@[simp, grind =] theorem chi_inter {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    chi (E ∩ F) (hE.inter hF) = chi E hE * chi F hF := by
  ext x; by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F <;> simp [hxE, hxF]
@[simp, grind =] theorem chi_compl {E : Set X} (hE : MeasurableSet E) :
    chi Eᶜ hE.compl = 1 - chi E hE := by ext x; by_cases hx : x ∈ E <;> simp [hx]
@[grind =] theorem chi_mul_chi_compl {E : Set X} (hE : MeasurableSet E) :
    chi E hE * chi Eᶜ hE.compl = 0 := by ext x; by_cases hx : x ∈ E <;> simp [hx]

/-- Every characteristic function `chi E hE` is an idempotent in `MeasurableFun X`. -/
theorem isIdempotentElem_chi {E : Set X} (hE : MeasurableSet E) :
    IsIdempotentElem (chi E hE) := by
  change chi E hE * chi E hE = chi E hE; rw [← chi_inter hE hE]; congr 1; exact Set.inter_self E

/-- Zero set $Z(f) = \{x \in X \mid f(x) = 0\}$ of a measurable function `f`. -/
def zeroSet (f : MeasurableFun X) : Set X := {x : X | f x = 0}

/-- Definitional unfolding of `zeroSet`. -/
theorem zeroSet_def (f : MeasurableFun X) : zeroSet f = {x : X | f x = 0} := rfl
@[simp, grind =]
theorem mem_zeroSet_iff {f : MeasurableFun X} {x : X} : x ∈ zeroSet f ↔ f x = 0 := Iff.rfl
theorem measurableSet_zeroSet (f : MeasurableFun X) : MeasurableSet (zeroSet f) :=
  f.measurable (measurableSet_singleton 0)

@[simp, grind =] theorem zeroSet_zero : zeroSet (0 : MeasurableFun X) = Set.univ := by ext x; simp
@[simp, grind =] theorem zeroSet_one : zeroSet (1 : MeasurableFun X) = ∅ := by ext x; simp
@[simp, grind =] theorem zeroSet_mul (f g : MeasurableFun X) :
    zeroSet (f * g) = zeroSet f ∪ zeroSet g := by ext x; simp [mul_eq_zero]
@[simp, grind =] theorem zeroSet_pow (f : MeasurableFun X) {n : ℕ} (hn : 0 < n) :
    zeroSet (f ^ n) = zeroSet f := by ext x; simp [pow_eq_zero_iff hn.ne']
@[simp, grind =] theorem zeroSet_chi {E : Set X} (hE : MeasurableSet E) :
    zeroSet (chi E hE) = Eᶜ := by ext x; by_cases hx : x ∈ E <;> simp [hx]
@[grind =] theorem zeroSet_chi_compl {E : Set X} (hE : MeasurableSet E) :
    zeroSet (chi Eᶜ hE.compl) = E := by rw [zeroSet_chi, compl_compl]

@[simp, grind =] theorem zeroSet_add_sq (f g : MeasurableFun X) :
    zeroSet (f ^ 2 + g ^ 2) = zeroSet f ∩ zeroSet g := by
  ext x
  simp only [mem_zeroSet_iff, MeasurableFun.add_apply, MeasurableFun.pow_apply, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg (f x), sq_nonneg (g x)],
      by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]⟩,
    fun ⟨hf, hg⟩ ↦ by rw [hf, hg]; norm_num⟩

/-- Pointwise reciprocal `x ↦ (f x)⁻¹` (taking value `0` on `zeroSet f` by `0⁻¹ = 0` in `ℝ`). -/
noncomputable def pointwiseInv (f : MeasurableFun X) : MeasurableFun X :=
  ⟨fun x ↦ (f x)⁻¹, f.measurable.inv⟩

/-- Definitional unfolding of `pointwiseInv`. -/
theorem pointwiseInv_def (f : MeasurableFun X) :
    pointwiseInv f = ⟨fun x ↦ (f x)⁻¹, f.measurable.inv⟩ := rfl
@[simp, grind =]
theorem pointwiseInv_apply (f : MeasurableFun X) (x : X) : pointwiseInv f x = (f x)⁻¹ := rfl

/-- Fundamental von Neumann regularity identity `f * pointwiseInv f * f = f`. -/
@[simp, grind =] theorem mul_pointwiseInv_mul_self (f : MeasurableFun X) :
    f * pointwiseInv f * f = f := by
  ext x; change f x * (f x)⁻¹ * f x = f x
  by_cases hx : f x = 0
  · simp [hx]
  · rw [mul_inv_cancel₀ hx, one_mul]

/-- The ambient ring $\mathcal{M}(X, \mathcal{A})$ is von Neumann regular. -/
instance instIsVonNeumannRegularMeasurableFun : Ring.IsVonNeumannRegular (MeasurableFun X) where
  exists_mul_self f := ⟨pointwiseInv f, mul_pointwiseInv_mul_self f⟩

/-- An element `f : MeasurableFun X` is a unit iff its zero set is empty. -/
@[simp, grind =] theorem isUnit_measurableFun_iff_zeroSet_eq_empty {f : MeasurableFun X} :
    IsUnit f ↔ zeroSet f = ∅ := by
  refine ⟨fun ⟨u, hu⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun h ↦ ?_⟩
  · have hmul : (u.val * u.inv) x = (1 : MeasurableFun X) x := DFunLike.congr_fun u.val_inv x
    rw [MeasurableFun.mul_apply, MeasurableFun.one_apply, hu, mem_zeroSet_iff.mp hx, zero_mul]
      at hmul
    exact zero_ne_one hmul
  · refine isUnit_iff_exists_inv.mpr ⟨pointwiseInv f, ?_⟩
    ext x; have hfx : f x ≠ 0 := fun h0 ↦ Set.eq_empty_iff_forall_notMem.mp h x h0
    change f x * (f x)⁻¹ = 1; exact mul_inv_cancel₀ hfx

end AmbientOperations

/-! ### 2. $\chi$-Rings, Intermediate Rings, and Section 2 Constructions -/

section ChiRingsAndExamples

variable {X : Type*} [MeasurableSpace X]

/-- Every subring of `MeasurableFun X` is reduced. -/
instance instIsReducedSubring (S : Subring (MeasurableFun X)) : IsReduced S where
  eq_zero f := fun ⟨n, hn⟩ ↦ Subtype.ext <|
    eq_zero_of_pow_eq_zero (by simpa [Subring.coe_pow] using congrArg Subtype.val hn)

@[simp] theorem subring_zero_apply {S : Subring (MeasurableFun X)} (x : X) :
    ((0 : S) : MeasurableFun X) x = 0 := rfl
@[simp] theorem subring_one_apply {S : Subring (MeasurableFun X)} (x : X) :
    ((1 : S) : MeasurableFun X) x = 1 := rfl
@[simp] theorem subring_add_apply {S : Subring (MeasurableFun X)} (f g : S) (x : X) :
    ((f + g : S) : MeasurableFun X) x = f.1 x + g.1 x := rfl
@[simp] theorem subring_sub_apply {S : Subring (MeasurableFun X)} (f g : S) (x : X) :
    ((f - g : S) : MeasurableFun X) x = f.1 x - g.1 x := rfl
@[simp] theorem subring_mul_apply {S : Subring (MeasurableFun X)} (f g : S) (x : X) :
    ((f * g : S) : MeasurableFun X) x = f.1 x * g.1 x := rfl
@[simp] theorem subring_pow_apply {S : Subring (MeasurableFun X)} (f : S) (n : ℕ) (x : X) :
    ((f ^ n : S) : MeasurableFun X) x = f.1 x ^ n := rfl

variable (X) in
/-- The subring $\mathcal{M}^*(X, \mathcal{A})$ of bounded real-valued measurable functions on
`X`. -/
def boundedSubring : Subring (MeasurableFun X) where
  carrier := {f : MeasurableFun X | ∃ C : ℝ, ∀ x : X, |f x| ≤ C}
  mul_mem' {f g} := by
    rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩; refine ⟨|C₁| * |C₂|, fun x ↦ ?_⟩
    change |f x * g x| ≤ |C₁| * |C₂|; rw [abs_mul]
    exact mul_le_mul ((h₁ x).trans (le_abs_self C₁)) ((h₂ x).trans (le_abs_self C₂))
      (abs_nonneg _) (abs_nonneg _)
  one_mem' := ⟨1, fun _ ↦ by change |(1 : ℝ)| ≤ 1; norm_num⟩
  add_mem' {f g} := by
    rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩; exact ⟨C₁ + C₂, fun x ↦ by
      change |f x + g x| ≤ C₁ + C₂; exact (abs_add_le (f x) (g x)).trans (add_le_add (h₁ x) (h₂ x))⟩
  zero_mem' := ⟨0, fun _ ↦ by change |(0 : ℝ)| ≤ 0; norm_num⟩
  neg_mem' {f} := by
    rintro ⟨C, h⟩; exact ⟨C, fun x ↦ by change |-f x| ≤ C; rw [abs_neg]; exact h x⟩

/-- Definitional characterization of `boundedSubring` via its underlying set carrier. -/
theorem boundedSubring_def :
    (boundedSubring X : Set (MeasurableFun X)) =
      {f : MeasurableFun X | ∃ C : ℝ, ∀ x : X, |f x| ≤ C} := rfl
@[simp, grind =] theorem mem_boundedSubring_iff {f : MeasurableFun X} :
    f ∈ boundedSubring X ↔ ∃ C : ℝ, ∀ x : X, |f x| ≤ C := Iff.rfl

theorem const_mem_boundedSubring (r : ℝ) : MeasurableFun.const X r ∈ boundedSubring X :=
  ⟨|r|, fun _ ↦ le_rfl⟩
theorem chi_mem_boundedSubring (E : Set X) (hE : MeasurableSet E) :
    chi E hE ∈ boundedSubring X := ⟨1, fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]⟩

/-- A subring `S` of `MeasurableFun X` is an *intermediate ring of measurable functions* if
`boundedSubring X ≤ S`. -/
class IsIntermediateMeasurableRing (S : Subring (MeasurableFun X)) : Prop where
  /-- Every bounded measurable function belongs to `S`. -/
  bounded_le : boundedSubring X ≤ S

/-- Definitional unfolding of `IsIntermediateMeasurableRing`. -/
theorem isIntermediateMeasurableRing_def (S : Subring (MeasurableFun X)) :
    IsIntermediateMeasurableRing S = (boundedSubring X ≤ S) :=
  propext ⟨fun h ↦ h.bounded_le, fun h ↦ ⟨h⟩⟩
@[simp, grind =] theorem isIntermediateMeasurableRing_iff {S : Subring (MeasurableFun X)} :
    IsIntermediateMeasurableRing S ↔ boundedSubring X ≤ S := ⟨fun h ↦ h.bounded_le, fun h ↦ ⟨h⟩⟩

instance instIsIntermediateMeasurableRingBounded :
    IsIntermediateMeasurableRing (boundedSubring X) := ⟨le_rfl⟩
instance instIsIntermediateMeasurableRingTop :
    IsIntermediateMeasurableRing (⊤ : Subring (MeasurableFun X)) := ⟨le_top⟩

/-- A subring `S` of `MeasurableFun X` is a *$\chi$-ring* if `chi E hE ∈ S` for every measurable
set `E`. -/
class IsChiRing (S : Subring (MeasurableFun X)) : Prop where
  /-- Characteristic functions of measurable sets belong to `S`. -/
  chi_mem : ∀ (E : Set X) (hE : MeasurableSet E), chi E hE ∈ S

/-- Definitional unfolding of `IsChiRing`. -/
theorem isChiRing_def (S : Subring (MeasurableFun X)) :
    IsChiRing S = (∀ (E : Set X) (hE : MeasurableSet E), chi E hE ∈ S) :=
  propext ⟨fun h ↦ h.chi_mem, fun h ↦ ⟨h⟩⟩
@[simp, grind =] theorem isChiRing_iff {S : Subring (MeasurableFun X)} :
    IsChiRing S ↔ ∀ (E : Set X) (hE : MeasurableSet E), chi E hE ∈ S :=
  ⟨fun h ↦ h.chi_mem, fun h ↦ ⟨h⟩⟩

instance IsIntermediateMeasurableRing.toIsChiRing (S : Subring (MeasurableFun X))
    [IsIntermediateMeasurableRing S] : IsChiRing S where
  chi_mem E hE := IsIntermediateMeasurableRing.bounded_le (chi_mem_boundedSubring E hE)
instance instIsChiRingBoundedSubring : IsChiRing (boundedSubring X) := inferInstance
instance instIsChiRingTop : IsChiRing (⊤ : Subring (MeasurableFun X)) := inferInstance

/-- Characteristic function $\chi_E$ bundled as an element of a $\chi$-ring `S`. -/
noncomputable def chiSubring (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) : S := ⟨chi E hE, IsChiRing.chi_mem E hE⟩

/-- Definitional unfolding of `chiSubring`. -/
theorem chiSubring_def (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) :
    chiSubring S E hE = ⟨chi E hE, IsChiRing.chi_mem E hE⟩ := rfl
@[simp, grind =] theorem chiSubring_coe (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) :
    (chiSubring S E hE : MeasurableFun X) = chi E hE := rfl
@[simp, grind =] theorem chiSubring_empty (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiSubring S ∅ MeasurableSet.empty = 0 := Subtype.ext chi_empty
@[simp, grind =] theorem chiSubring_univ (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiSubring S Set.univ MeasurableSet.univ = 1 := Subtype.ext chi_univ
@[simp, grind =] theorem chiSubring_inter (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    chiSubring S (E ∩ F) (hE.inter hF) = chiSubring S E hE * chiSubring S F hF :=
  Subtype.ext (chi_inter hE hF)
@[simp, grind =] theorem chiSubring_compl (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    chiSubring S Eᶜ hE.compl = 1 - chiSubring S E hE := Subtype.ext (chi_compl hE)
@[grind =] theorem chiSubring_mul_compl (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    chiSubring S E hE * chiSubring S Eᶜ hE.compl = 0 := Subtype.ext (chi_mul_chi_compl hE)

instance instNontrivialSubring [Nonempty X] (S : Subring (MeasurableFun X)) : Nontrivial S := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  exact zero_ne_one (α := ℝ) (DFunLike.congr_fun (congrArg Subtype.val h) x₀)

variable (X) in
/-- The subring $\mathcal{M}_F(X, \mathcal{A})$ of measurable functions whose range is contained in
a finite subset of $\mathbb{Z}$. -/
def finiteIntRangeSubring : Subring (MeasurableFun X) where
  carrier := {f : MeasurableFun X | ∃ F : Finset ℤ, ∀ x : X, ∃ z ∈ F, f x = (z : ℝ)}
  mul_mem' {f g} := by
    rintro ⟨F₁, h₁⟩ ⟨F₂, h₂⟩; classical
    refine ⟨F₁.biUnion fun a ↦ F₂.image fun b ↦ a * b, fun x ↦ ?_⟩
    obtain ⟨a, ha, hfa⟩ := h₁ x; obtain ⟨b, hb, hgb⟩ := h₂ x
    exact ⟨a * b, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ hb⟩,
      by change f x * g x = ↑(a * b); rw [hfa, hgb, Int.cast_mul]⟩
  one_mem' := ⟨{1}, fun _ ↦ ⟨1, Finset.mem_singleton_self 1, by change (1 : ℝ) = ↑(1 : ℤ); simp⟩⟩
  add_mem' {f g} := by
    rintro ⟨F₁, h₁⟩ ⟨F₂, h₂⟩; classical
    refine ⟨F₁.biUnion fun a ↦ F₂.image fun b ↦ a + b, fun x ↦ ?_⟩
    obtain ⟨a, ha, hfa⟩ := h₁ x; obtain ⟨b, hb, hgb⟩ := h₂ x
    exact ⟨a + b, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ hb⟩,
      by change f x + g x = ↑(a + b); rw [hfa, hgb, Int.cast_add]⟩
  zero_mem' := ⟨{0}, fun _ ↦ ⟨0, Finset.mem_singleton_self 0, by change (0 : ℝ) = ↑(0 : ℤ); simp⟩⟩
  neg_mem' {f} := by
    rintro ⟨F, h⟩; classical
    refine ⟨F.image Neg.neg, fun x ↦ ?_⟩; obtain ⟨a, ha, hfa⟩ := h x
    exact ⟨-a, Finset.mem_image_of_mem _ ha, by change -f x = ↑(-a); rw [hfa, Int.cast_neg]⟩

/-- Definitional characterization of `finiteIntRangeSubring` via its underlying set carrier. -/
theorem finiteIntRangeSubring_def :
    (finiteIntRangeSubring X : Set (MeasurableFun X)) =
      {f : MeasurableFun X | ∃ F : Finset ℤ, ∀ x : X, ∃ z ∈ F, f x = (z : ℝ)} := rfl
@[simp, grind =] theorem mem_finiteIntRangeSubring_iff {f : MeasurableFun X} :
    f ∈ finiteIntRangeSubring X ↔ ∃ F : Finset ℤ, ∀ x : X, ∃ z ∈ F, f x = (z : ℝ) := Iff.rfl

instance instIsChiRingFiniteIntRangeSubring : IsChiRing (finiteIntRangeSubring X) where
  chi_mem E hE := ⟨{0, 1}, fun x ↦ by
    by_cases hx : x ∈ E
    · exact ⟨1, by simp, by simp [hx]⟩
    · exact ⟨0, by simp, by simp [hx]⟩⟩

/-- `finiteIntRangeSubring X` is contained in every $\chi$-ring `S` over `X`. -/
theorem finiteIntRangeSubring_le (S : Subring (MeasurableFun X)) [IsChiRing S] :
    finiteIntRangeSubring X ≤ S := by
  rintro f ⟨F, hF⟩
  have hmeas : ∀ z : ℤ, MeasurableSet {x : X | f x = (z : ℝ)} := fun z ↦
    MeasurableFun.measurable f (measurableSet_singleton (z : ℝ))
  have hdecomp : f = ∑ z ∈ F, (z : MeasurableFun X) * chi {x : X | f x = (z : ℝ)} (hmeas z) := by
    refine DFunLike.ext _ _ fun x ↦ ?_; rw [MeasurableFun.sum_apply]; obtain ⟨z₀, hz₀, hfx⟩ := hF x
    rw [Finset.sum_eq_single z₀]
    · simp [chi_apply_of_mem (hmeas z₀) hfx, hfx]
    · intro z _ hne
      simp [chi_apply_of_notMem (hmeas z) fun hy ↦ hne (Int.cast_injective (hy.symm.trans hfx))]
    · intro hz₀'; exact (hz₀' hz₀).elim
  rw [hdecomp]; exact S.sum_mem fun z _ ↦ S.mul_mem (intCast_mem S z) (IsChiRing.chi_mem _ _)

/-- `finiteIntRangeSubring X` equals the intersection of all $\chi$-rings on `X`. -/
theorem finiteIntRangeSubring_eq_sInf :
    finiteIntRangeSubring X = sInf {S : Subring (MeasurableFun X) | IsChiRing S} :=
  le_antisymm (le_sInf fun S hS ↦ @finiteIntRangeSubring_le X _ S hS)
    (sInf_le (show IsChiRing (finiteIntRangeSubring X) from inferInstance))

private lemma half_const_notMem_finiteIntRangeSubring [Nonempty X] :
    MeasurableFun.const X (1 / 2 : ℝ) ∉ finiteIntRangeSubring X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; rintro ⟨F, hF⟩; obtain ⟨z, _, hz⟩ := hF x₀
  simp only [MeasurableFun.const_apply] at hz
  have h2 : (2 * z : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z : ℝ) = 1)
  omega

/-- Over a nonempty space `X`, `finiteIntRangeSubring X` is not an intermediate ring. -/
theorem not_isIntermediateMeasurableRing_finiteIntRangeSubring [Nonempty X] :
    ¬ IsIntermediateMeasurableRing (finiteIntRangeSubring X) := fun h ↦
  half_const_notMem_finiteIntRangeSubring (h.bounded_le (const_mem_boundedSubring (1 / 2)))

/-- The sum $\mathcal{M}_F(X, \mathcal{A}) + I$ bundled as a subring of `MeasurableFun X`. -/
def chiRingAddIdeal (I : Ideal (MeasurableFun X)) : Subring (MeasurableFun X) where
  carrier := {h : MeasurableFun X | ∃ f ∈ finiteIntRangeSubring X, ∃ g ∈ I, f + g = h}
  mul_mem' := by
    rintro _ _ ⟨f₁, hf₁, g₁, hg₁, rfl⟩ ⟨f₂, hf₂, g₂, hg₂, rfl⟩
    exact ⟨f₁ * f₂, (finiteIntRangeSubring X).mul_mem hf₁ hf₂, f₁ * g₂ + g₁ * f₂ + g₁ * g₂,
      I.add_mem (I.add_mem (I.mul_mem_left f₁ hg₂) (I.mul_mem_right f₂ hg₁))
        (I.mul_mem_left g₁ hg₂), by ring⟩
  one_mem' := ⟨1, (finiteIntRangeSubring X).one_mem, 0, I.zero_mem, add_zero 1⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁, g₁, hg₁, rfl⟩ ⟨f₂, hf₂, g₂, hg₂, rfl⟩
    exact ⟨f₁ + f₂, (finiteIntRangeSubring X).add_mem hf₁ hf₂, g₁ + g₂, I.add_mem hg₁ hg₂, by ring⟩
  zero_mem' := ⟨0, (finiteIntRangeSubring X).zero_mem, 0, I.zero_mem, add_zero 0⟩
  neg_mem' := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact ⟨-f, (finiteIntRangeSubring X).neg_mem hf, -g, I.neg_mem hg, by ring⟩

/-- Definitional characterization of `chiRingAddIdeal` via its underlying set carrier. -/
theorem chiRingAddIdeal_def (I : Ideal (MeasurableFun X)) :
    (chiRingAddIdeal I : Set (MeasurableFun X)) =
      {h : MeasurableFun X | ∃ f ∈ finiteIntRangeSubring X, ∃ g ∈ I, f + g = h} := rfl

@[simp, grind =]
theorem mem_chiRingAddIdeal_iff {I : Ideal (MeasurableFun X)} {h : MeasurableFun X} :
    h ∈ chiRingAddIdeal I ↔ ∃ f ∈ finiteIntRangeSubring X, ∃ g ∈ I, f + g = h := Iff.rfl

instance instIsChiRingChiRingAddIdeal (I : Ideal (MeasurableFun X)) :
    IsChiRing (chiRingAddIdeal I) where
  chi_mem E hE :=
    mem_chiRingAddIdeal_iff.mpr ⟨chi E hE, IsChiRing.chi_mem E hE, 0, I.zero_mem, add_zero _⟩

/-- For any proper ideal `I ≠ ⊤` of `MeasurableFun X`, `chiRingAddIdeal I` is not an intermediate
ring of measurable functions. -/
theorem not_isIntermediateMeasurableRing_chiRingAddIdeal {I : Ideal (MeasurableFun X)}
    (hI : I ≠ ⊤) : ¬ IsIntermediateMeasurableRing (chiRingAddIdeal I) := by
  intro hInt
  obtain ⟨f, hf, g, hg, hfg⟩ := mem_chiRingAddIdeal_iff.mp <|
    hInt.bounded_le (const_mem_boundedSubring (X := X) (1 / 2))
  obtain ⟨F, hF⟩ := mem_finiteIntRangeSubring_iff.mp hf
  have hgunit : IsUnit g := by
    rw [isUnit_measurableFun_iff_zeroSet_eq_empty]
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨z, _, hfx⟩ := hF x
    have hgx : f x + g x = 1 / 2 := by simpa using DFunLike.congr_fun hfg x
    rw [mem_zeroSet_iff.mp hx, add_zero, hfx] at hgx
    have h2 : (2 * z : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z : ℝ) = 1)
    omega
  exact hI (I.eq_top_of_isUnit_mem hg hgunit)

variable (X) in
/-- The subring of simple measurable functions on `X` (measurable functions with finite range). -/
def simpleSubring : Subring (MeasurableFun X) where
  carrier := {f : MeasurableFun X | (Set.range f).Finite}
  mul_mem' {f g} hf hg := ((hf.prod hg).image fun p : ℝ × ℝ ↦ p.1 * p.2).subset <| by
    rintro _ ⟨x, rfl⟩; exact ⟨(f x, g x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
  one_mem' := (Set.finite_singleton (1 : ℝ)).subset <| by rintro _ ⟨_, rfl⟩; exact rfl
  add_mem' {f g} hf hg := ((hf.prod hg).image fun p : ℝ × ℝ ↦ p.1 + p.2).subset <| by
    rintro _ ⟨x, rfl⟩; exact ⟨(f x, g x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
  zero_mem' := (Set.finite_singleton (0 : ℝ)).subset <| by rintro _ ⟨_, rfl⟩; exact rfl
  neg_mem' {f} hf := (hf.image Neg.neg).subset <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, rfl⟩

/-- Definitional characterization of `simpleSubring` via its underlying set carrier. -/
theorem simpleSubring_def :
    (simpleSubring X : Set (MeasurableFun X)) = {f : MeasurableFun X | (Set.range f).Finite} := rfl
@[simp, grind =] theorem mem_simpleSubring_iff {f : MeasurableFun X} :
    f ∈ simpleSubring X ↔ (Set.range f).Finite := Iff.rfl

instance instIsChiRingSimpleSubring : IsChiRing (simpleSubring X) where
  chi_mem E hE := mem_simpleSubring_iff.mpr <|
    (({0, 1} : Set ℝ).toFinite).subset <| by rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ E <;> simp [hx]

/-- Every simple measurable function is bounded (`simpleSubring X ≤ boundedSubring X`). -/
theorem simpleSubring_le_boundedSubring : simpleSubring X ≤ boundedSubring X := by
  intro f hf; rw [mem_simpleSubring_iff] at hf
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · exact ⟨0, fun x ↦ (IsEmpty.false x).elim⟩
  · have hfin : (Set.range fun x : X ↦ |f x|).Finite :=
      (hf.image abs).subset <| by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, rfl⟩
    let s : Finset ℝ := hfin.toFinset
    have hsne : s.Nonempty := let ⟨x₀⟩ := hNe; ⟨|f x₀|, hfin.mem_toFinset.mpr ⟨x₀, rfl⟩⟩
    exact ⟨s.max' hsne, fun x ↦ Finset.le_max' s |f x| (hfin.mem_toFinset.mpr ⟨x, rfl⟩)⟩

end ChiRingsAndExamples

/-! ### 3. $\mathcal{A}$-Filters, Ultrafilters, and the Stone Space $(\mathcal{U}_X, \tau)$ -/

section MeasurableFiltersAndStoneSpace

variable (X : Type*) [MeasurableSpace X]

/-- The $\sigma$-algebra of measurable sets on `X` viewed as a `BooleanSubalgebra (Set X)`. -/
def measurableBooleanSubalgebra : BooleanSubalgebra (Set X) where
  carrier := {E : Set X | MeasurableSet E}
  supClosed' _ hA _ hB := hA.union hB
  infClosed' _ hA _ hB := hA.inter hB
  compl_mem' hA := hA.compl
  bot_mem' := MeasurableSet.empty

/-- Definitional characterization of `measurableBooleanSubalgebra`. -/
theorem measurableBooleanSubalgebra_def :
    (measurableBooleanSubalgebra X : Set (Set X)) = {E : Set X | MeasurableSet E} := rfl

variable {X}

@[simp, grind =] theorem mem_measurableBooleanSubalgebra_iff {E : Set X} :
    E ∈ measurableBooleanSubalgebra X ↔ MeasurableSet E := Iff.rfl

/-- Equivalence between `measurableBooleanSubalgebra X` and `{E : Set X // MeasurableSet E}`. -/
def measurableBooleanSubalgebraEquivSubtype :
    measurableBooleanSubalgebra X ≃ {E : Set X // MeasurableSet E} := Equiv.refl _
/-- Definitional unfolding of `measurableBooleanSubalgebraEquivSubtype`. -/
theorem measurableBooleanSubalgebraEquivSubtype_def :
    measurableBooleanSubalgebraEquivSubtype (X := X) = Equiv.refl _ := rfl

/-- When `{E : Set X // MeasurableSet E}` is infinite, `simpleSubring X < boundedSubring X`. -/
theorem simpleSubring_lt_boundedSubring [Infinite {E : Set X // MeasurableSet E}] :
    simpleSubring X < boundedSubring X := by
  refine lt_of_le_not_ge simpleSubring_le_boundedSubring fun hle ↦ ?_
  have : Infinite (measurableBooleanSubalgebra X) :=
    Equiv.infinite_iff measurableBooleanSubalgebraEquivSubtype |>.mpr inferInstance
  obtain ⟨E, hEne, hEdisj⟩ :=
    BooleanAlgebra.exists_infinite_antichain_of_infinite (measurableBooleanSubalgebra X)
  have hterm_bound : ∀ n : ℕ, ∀ x : X,
      ‖(1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_mul, one_div_pow]
    by_cases hx : x ∈ (E n).1
    · rw [chi_apply_of_mem (E n).2 hx, abs_one, mul_one, abs_of_nonneg (by positivity)]
    · rw [chi_apply_of_notMem (E n).2 hx, abs_zero, mul_zero]; positivity
  have hsum_bound : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_geometric_two.comp_injective Nat.succ_injective
  have hunif : TendstoUniformly
      (fun N x ↦ ∑ n ∈ Finset.range N, (1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x)
      (fun x ↦ ∑' n : ℕ, (1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x) Filter.atTop :=
    tendstoUniformly_tsum_nat hsum_bound hterm_bound
  have hmeas : Measurable (fun x : X ↦ ∑' n : ℕ, (1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x) :=
    measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦
        measurable_const.mul (chi (E n).1 (E n).2).measurable)
      (tendsto_pi_nhds.mpr fun x ↦ hunif.tendsto_at x)
  let f : MeasurableFun X :=
    ⟨fun x ↦ ∑' n : ℕ, (1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x, hmeas⟩
  have hf_val : ∀ (k : ℕ) {x : X}, x ∈ (E k).1 → f x = 1 / 2 ^ (k + 1) := by
    intro k x hxk
    change (∑' n : ℕ, (1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x) = 1 / 2 ^ (k + 1)
    rw [tsum_eq_single k]
    · rw [chi_apply_of_mem (E k).2 hxk, mul_one]
    · intro n hnk
      have hdisj_set : Disjoint (E n).1 (E k).1 := by
        rw [Set.disjoint_iff_inter_eq_empty]
        exact congrArg Subtype.val (disjoint_iff.mp (hEdisj hnk))
      rw [chi_apply_of_notMem (E n).2 (Set.disjoint_right.mp hdisj_set hxk), mul_zero]
  have hf_bounded : f ∈ boundedSubring X := by
    refine ⟨1, fun x ↦ ?_⟩
    by_cases hx : ∃ k : ℕ, x ∈ (E k).1
    · obtain ⟨k, hxk⟩ := hx; rw [hf_val k hxk, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
    · push Not at hx
      have h0 : f x = 0 := by
        change (∑' n : ℕ, (1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x) = 0
        have hfun : (fun n : ℕ ↦ (1 / 2 ^ (n + 1) : ℝ) * chi (E n).1 (E n).2 x) = fun _ ↦ 0 := by
          ext n; rw [chi_apply_of_notMem (E n).2 (hx n), mul_zero]
        rw [hfun, tsum_zero]
      simp [h0]
  have hf_simple : (Set.range f).Finite := mem_simpleSubring_iff.mp (hle hf_bounded)
  have hpoint : ∀ k : ℕ, ∃ x : X, x ∈ (E k).1 := fun k ↦
    Set.nonempty_iff_ne_empty.mpr fun hempty ↦ hEne k (Subtype.ext hempty)
  choose pt hpt using hpoint
  let g : ℕ → Set.range f := fun k ↦ ⟨f (pt k), ⟨pt k, rfl⟩⟩
  have hginj : Function.Injective g := by
    intro m n hmn
    have hv : (1 : ℝ) / 2 ^ (m + 1) = 1 / 2 ^ (n + 1) := by
      simpa [g, hf_val m (hpt m), hf_val n (hpt n)] using congrArg Subtype.val hmn
    have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (n + 1) :=
      inv_injective (by simpa [one_div] using hv)
    exact Nat.succ_injective (pow_right_injective₀ (by positivity) (by norm_num) hpow)
  exact hf_simple.not_infinite (Set.infinite_coe_iff.mp (Infinite.of_injective g hginj))

/-- When `{E : Set X // MeasurableSet E}` is infinite, `simpleSubring X` is not intermediate. -/
theorem not_isIntermediateMeasurableRing_simpleSubring
    [Infinite {E : Set X // MeasurableSet E}] :
    ¬ IsIntermediateMeasurableRing (simpleSubring X) := fun h ↦
  (simpleSubring_lt_boundedSubring (X := X)).not_ge h.bounded_le

/-- Concrete Borel measurable instance on `[0, 1] ⊆ ℝ`. -/
instance instInfiniteMeasurableSetSubtypeIccZeroOne :
    Infinite {E : Set (Set.Icc (0 : ℝ) 1) // MeasurableSet E} := by
  let pt : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(1 : ℝ) / ((n : ℝ) + 1), by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨{pt n}, measurableSet_singleton (pt n)⟩ :
      {E : Set (Set.Icc (0 : ℝ) 1) // MeasurableSet E})) fun m n h ↦ ?_
  have hpt : pt m = pt n := Set.singleton_injective (congrArg Subtype.val h)
  have hval : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val hpt
  have hdenom : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective (by simpa [one_div] using hval)
  exact_mod_cast add_right_cancel hdenom

/-- A family `F : Set (Set X)` is an *$\mathcal{A}$-filter* on `X` if it is a proper filter of
measurable subsets of `X` closed under finite intersections and measurable supersets. -/
def IsMeasurableFilter (F : Set (Set X)) : Prop :=
  Set.univ ∈ F ∧ ∅ ∉ F ∧ (∀ ⦃A : Set X⦄, A ∈ F → MeasurableSet A) ∧
    (∀ ⦃A B : Set X⦄, A ∈ F → B ∈ F → A ∩ B ∈ F) ∧
    (∀ ⦃A B : Set X⦄, A ∈ F → MeasurableSet B → A ⊆ B → B ∈ F)

/-- Definitional unfolding of `IsMeasurableFilter`. -/
theorem isMeasurableFilter_def (F : Set (Set X)) :
    IsMeasurableFilter F =
      (Set.univ ∈ F ∧ ∅ ∉ F ∧ (∀ ⦃A : Set X⦄, A ∈ F → MeasurableSet A) ∧
        (∀ ⦃A B : Set X⦄, A ∈ F → B ∈ F → A ∩ B ∈ F) ∧
        (∀ ⦃A B : Set X⦄, A ∈ F → MeasurableSet B → A ⊆ B → B ∈ F)) := rfl
@[grind =] theorem isMeasurableFilter_iff {F : Set (Set X)} :
    IsMeasurableFilter F ↔
      Set.univ ∈ F ∧ ∅ ∉ F ∧ (∀ ⦃A : Set X⦄, A ∈ F → MeasurableSet A) ∧
        (∀ ⦃A B : Set X⦄, A ∈ F → B ∈ F → A ∩ B ∈ F) ∧
        (∀ ⦃A B : Set X⦄, A ∈ F → MeasurableSet B → A ⊆ B → B ∈ F) := Iff.rfl

variable (X) in
/-- Bundled $\mathcal{A}$-filter of measurable subsets on `X`. -/
@[ext]
structure MeasurableFilter where
  /-- The underlying collection of measurable sets. -/
  carrier : Set (Set X)
  /-- Proof that `carrier` satisfies `IsMeasurableFilter`. -/
  isMeasurableFilter' : IsMeasurableFilter carrier

namespace MeasurableFilter

instance instSetLike : SetLike (MeasurableFilter X) (Set X) where
  coe F := F.carrier
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr

@[simp, grind =] theorem coe_mk (s : Set (Set X)) (hs : IsMeasurableFilter s) :
    ((⟨s, hs⟩ : MeasurableFilter X) : Set (Set X)) = s := rfl
@[simp, grind =] theorem mem_mk {s : Set (Set X)} {hs : IsMeasurableFilter s} {E : Set X} :
    E ∈ (⟨s, hs⟩ : MeasurableFilter X) ↔ E ∈ s := Iff.rfl
theorem isMeasurableFilter (F : MeasurableFilter X) : IsMeasurableFilter (F : Set (Set X)) :=
  F.isMeasurableFilter'

@[simp] theorem univ_mem (F : MeasurableFilter X) : Set.univ ∈ F := F.isMeasurableFilter.1
@[simp] theorem empty_notMem (F : MeasurableFilter X) : ∅ ∉ F := F.isMeasurableFilter.2.1
theorem measurableSet_of_mem (F : MeasurableFilter X) {A : Set X} (hA : A ∈ F) :
    MeasurableSet A := F.isMeasurableFilter.2.2.1 hA
theorem inter_mem (F : MeasurableFilter X) {A B : Set X} (hA : A ∈ F) (hB : B ∈ F) :
    A ∩ B ∈ F := F.isMeasurableFilter.2.2.2.1 hA hB
theorem mem_of_subset (F : MeasurableFilter X) {A B : Set X} (hA : A ∈ F) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : B ∈ F := F.isMeasurableFilter.2.2.2.2 hA hB hAB

@[simp, grind =] theorem inter_mem_iff {F : MeasurableFilter X} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : A ∩ B ∈ F ↔ A ∈ F ∧ B ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_subset h hA Set.inter_subset_left,
      F.mem_of_subset h hB Set.inter_subset_right⟩, fun ⟨ha, hb⟩ ↦ F.inter_mem ha hb⟩

instance instPartialOrder : PartialOrder (MeasurableFilter X) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective
@[simp, grind =] theorem le_def {F₁ F₂ : MeasurableFilter X} :
    F₁ ≤ F₂ ↔ (F₁ : Set (Set X)) ⊆ F₂ := Iff.rfl

/-- Order-preserving equivalence between `MeasurableFilter X` and proper order filters on
`measurableBooleanSubalgebra X`. -/
def equivProperPFilter :
    MeasurableFilter X ≃o {F : Order.PFilter (measurableBooleanSubalgebra X) // F.IsProper} where
  toFun F :=
    ⟨Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {E : measurableBooleanSubalgebra X | E.1 ∈ F})
          ⟨⊤, F.univ_mem⟩
          (fun A hA B hB ↦ ⟨A ⊓ B, F.inter_mem hA hB, inf_le_left, inf_le_right⟩)
          (fun {A B} hAB hA ↦ F.mem_of_subset hA B.2 hAB),
      Order.PFilter.isProper_iff_bot_notMem.mpr F.empty_notMem⟩
  invFun G :=
    { carrier :=
        {E : Set X | ∃ hE : MeasurableSet E, (⟨E, hE⟩ : measurableBooleanSubalgebra X) ∈ G.1}
      isMeasurableFilter' :=
        ⟨⟨MeasurableSet.univ, G.1.top_mem⟩,
          fun ⟨_, hbot⟩ ↦ Order.PFilter.isProper_iff_bot_notMem.mp G.2 hbot,
          fun _ ⟨hA, _⟩ ↦ hA,
          fun _ _ ⟨hA, ha⟩ ⟨hB, hb⟩ ↦ ⟨hA.inter hB, G.1.inf_mem ha hb⟩,
          fun _ _ ⟨_, ha⟩ hB hAB ↦ ⟨hB, G.1.mem_of_le hAB ha⟩⟩ }
  left_inv F := SetLike.ext fun E ↦ by
    change (∃ hE : MeasurableSet E, E ∈ F) ↔ E ∈ F
    exact ⟨fun ⟨_, hE⟩ ↦ hE, fun hE ↦ ⟨F.measurableSet_of_mem hE, hE⟩⟩
  right_inv G := Subtype.ext <| SetLike.ext fun E ↦ by
    change (∃ hE : MeasurableSet E.1, (⟨E.1, hE⟩ : measurableBooleanSubalgebra X) ∈ G.1) ↔ E ∈ G.1
    exact ⟨fun ⟨_, hE⟩ ↦ hE, fun hE ↦ ⟨E.2, hE⟩⟩
  map_rel_iff' {F₁ F₂} :=
    ⟨fun h E hE ↦ @h ⟨E, F₁.measurableSet_of_mem hE⟩ hE, fun h _ hE ↦ h hE⟩

/-- Definitional characterization of `equivProperPFilter` via filter membership. -/
theorem equivProperPFilter_def (F : MeasurableFilter X) (E : measurableBooleanSubalgebra X) :
    E ∈ (equivProperPFilter F).1 ↔ E.1 ∈ F := by rfl
@[simp, grind =]
theorem mem_equivProperPFilter_apply (F : MeasurableFilter X) (E : measurableBooleanSubalgebra X) :
    E ∈ (equivProperPFilter F).1 ↔ E.1 ∈ F := by rfl
@[simp, grind =]
theorem mem_equivProperPFilter_symm_apply
    (G : {F : Order.PFilter (measurableBooleanSubalgebra X) // F.IsProper}) (E : Set X) :
    E ∈ equivProperPFilter.symm G ↔
      ∃ hE : MeasurableSet E, (⟨E, hE⟩ : measurableBooleanSubalgebra X) ∈ G.1 := by rfl

end MeasurableFilter

variable (X) in
/-- The Stone space $\mathcal{U}_X$ of all $\mathcal{A}$-ultrafilters on `(X, \mathcal{A})`,
realized directly as `StoneSpectrum (measurableBooleanSubalgebra X)`. -/
abbrev MeasurableUltrafilter : Type _ := StoneSpectrum (measurableBooleanSubalgebra X)

/-- Definitional unfolding of `MeasurableUltrafilter`. -/
theorem measurableUltrafilter_def (Y : Type*) [MeasurableSpace Y] :
    MeasurableUltrafilter Y = StoneSpectrum (measurableBooleanSubalgebra Y) := rfl

namespace MeasurableUltrafilter

/-- Underlying bundled `MeasurableFilter X` of an $\mathcal{A}$-ultrafilter `U`. -/
def toFilter (U : MeasurableUltrafilter X) : MeasurableFilter X :=
  MeasurableFilter.equivProperPFilter.symm ⟨U.toPFilter, U.isPrime.isProper⟩
/-- Definitional unfolding of `toFilter`. -/
theorem toFilter_def (U : MeasurableUltrafilter X) :
    U.toFilter = MeasurableFilter.equivProperPFilter.symm ⟨U.toPFilter, U.isPrime.isProper⟩ := rfl

/-- Underlying family of measurable subsets `U.sets : Set (Set X)` of `U`. -/
def sets (U : MeasurableUltrafilter X) : Set (Set X) := (U.toFilter : Set (Set X))
/-- Definitional unfolding of `sets`. -/
theorem sets_def (U : MeasurableUltrafilter X) : U.sets = (U.toFilter : Set (Set X)) := rfl

@[simp, grind =]
theorem coe_toFilter (U : MeasurableUltrafilter X) : (U.toFilter : Set (Set X)) = U.sets := rfl
@[simp, grind =] theorem mem_toFilter_iff {U : MeasurableUltrafilter X} {E : Set X} :
    E ∈ U.toFilter ↔ E ∈ U.sets := Iff.rfl

@[simp, grind =] theorem mem_sets_iff {U : MeasurableUltrafilter X} {E : Set X} :
    E ∈ U.sets ↔ ∃ hE : MeasurableSet E, (⟨E, hE⟩ : measurableBooleanSubalgebra X) ∈ U := by
  rw [sets_def, SetLike.mem_coe, toFilter_def, MeasurableFilter.mem_equivProperPFilter_symm_apply]
  rfl

@[grind =] theorem mem_sets_of_measurableSet_iff {U : MeasurableUltrafilter X} {E : Set X}
    (hE : MeasurableSet E) :
    E ∈ U.sets ↔ (⟨E, hE⟩ : measurableBooleanSubalgebra X) ∈ U := by
  rw [mem_sets_iff]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hE, h⟩⟩

theorem isMeasurableFilter_sets (U : MeasurableUltrafilter X) : IsMeasurableFilter U.sets :=
  U.toFilter.isMeasurableFilter
theorem measurableSet_of_mem_sets {U : MeasurableUltrafilter X} {E : Set X} (h : E ∈ U.sets) :
    MeasurableSet E := (mem_sets_iff.mp h).1
theorem univ_mem_sets (U : MeasurableUltrafilter X) : Set.univ ∈ U.sets :=
  U.toFilter.univ_mem
theorem empty_notMem_sets (U : MeasurableUltrafilter X) : ∅ ∉ U.sets :=
  U.toFilter.empty_notMem

@[grind =] theorem inter_mem_sets_iff {U : MeasurableUltrafilter X} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : A ∩ B ∈ U.sets ↔ A ∈ U.sets ∧ B ∈ U.sets := by
  rw [mem_sets_of_measurableSet_iff (hA.inter hB), mem_sets_of_measurableSet_iff hA,
    mem_sets_of_measurableSet_iff hB]
  exact StoneSpectrum.inf_mem_iff (B := measurableBooleanSubalgebra X) (a := ⟨A, hA⟩) (b := ⟨B, hB⟩)

@[grind =] theorem union_mem_sets_iff {U : MeasurableUltrafilter X} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : A ∪ B ∈ U.sets ↔ A ∈ U.sets ∨ B ∈ U.sets := by
  rw [mem_sets_of_measurableSet_iff (hA.union hB), mem_sets_of_measurableSet_iff hA,
    mem_sets_of_measurableSet_iff hB]
  exact StoneSpectrum.sup_mem_iff (B := measurableBooleanSubalgebra X) (a := ⟨A, hA⟩) (b := ⟨B, hB⟩)

@[grind =] theorem compl_mem_sets_iff {U : MeasurableUltrafilter X} {E : Set X}
    (hE : MeasurableSet E) : Eᶜ ∈ U.sets ↔ E ∉ U.sets := by
  rw [mem_sets_of_measurableSet_iff hE.compl, mem_sets_of_measurableSet_iff hE]
  exact StoneSpectrum.compl_mem_iff (B := measurableBooleanSubalgebra X) (a := ⟨E, hE⟩)

theorem mem_or_compl_mem_sets (U : MeasurableUltrafilter X) {E : Set X} (hE : MeasurableSet E) :
    E ∈ U.sets ∨ Eᶜ ∈ U.sets := by
  rw [mem_sets_of_measurableSet_iff hE, mem_sets_of_measurableSet_iff hE.compl]
  exact StoneSpectrum.mem_or_compl_mem (B := measurableBooleanSubalgebra X) U ⟨E, hE⟩

/-- Two $\mathcal{A}$-ultrafilters with the same underlying sets are equal. -/
theorem sets_injective : Function.Injective (sets (X := X)) := by
  intro U₁ U₂ h; apply StoneSpectrum.ext; ext E
  change (E : measurableBooleanSubalgebra X) ∈ U₁ ↔ (E : measurableBooleanSubalgebra X) ∈ U₂
  rw [← mem_sets_of_measurableSet_iff E.2, ← mem_sets_of_measurableSet_iff E.2, h]

/-- Maximality of $\mathcal{A}$-ultrafilters among $\mathcal{A}$-filters. -/
theorem eq_of_sets_subset_of_isMeasurableFilter {U : MeasurableUltrafilter X} {F : Set (Set X)}
    (hF : IsMeasurableFilter F) (hsub : U.sets ⊆ F) : U.sets = F := by
  let Fb : MeasurableFilter X := ⟨F, hF⟩
  let G := MeasurableFilter.equivProperPFilter Fb
  have hle : U.toPFilter ≤ G.1 := fun E hE ↦ hsub ((mem_sets_of_measurableSet_iff E.2).mpr hE)
  have heq : U.toPFilter = G.1 := Order.PFilter.eq_of_le_of_isPrime U.isPrime G.2 hle
  have hG : (⟨U.toPFilter, U.isPrime.isProper⟩ :
      {P : Order.PFilter (measurableBooleanSubalgebra X) // P.IsProper}) = G := Subtype.ext heq
  calc U.sets = (MeasurableFilter.equivProperPFilter.symm G : Set (Set X)) := by
        rw [sets_def, toFilter_def, hG]
    _ = (Fb : Set (Set X)) := by rw [MeasurableFilter.equivProperPFilter.symm_apply_apply]
    _ = F := rfl

/-- Every $\mathcal{A}$-filter extends to an $\mathcal{A}$-ultrafilter. -/
theorem exists_sets_superset_of_isMeasurableFilter {F : Set (Set X)}
    (hF : IsMeasurableFilter F) : ∃ U : MeasurableUltrafilter X, F ⊆ U.sets := by
  let G := MeasurableFilter.equivProperPFilter ⟨F, hF⟩
  have hdisj : Disjoint (G.1 : Set (measurableBooleanSubalgebra X))
      (Order.Ideal.principal (⊥ : measurableBooleanSubalgebra X) :
        Set (measurableBooleanSubalgebra X)) := by
    rw [Set.disjoint_left]; intro E hEG hEbot
    exact Order.PFilter.isProper_iff_bot_notMem.mp G.2
      (le_bot_iff.mp (Order.Ideal.mem_principal.mp hEbot) ▸ hEG)
  obtain ⟨P, hP, hGP, -⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨⟨P, hP⟩, fun E hE ↦ (mem_sets_of_measurableSet_iff (hF.2.2.1 hE)).mpr (hGP hE)⟩

/-- Construct an $\mathcal{A}$-ultrafilter from an $\mathcal{A}$-filter `F` satisfying
`E ∈ F ∨ Eᶜ ∈ F` for every measurable set `E`. -/
def ofIsMeasurableFilter {F : Set (Set X)} (hF : IsMeasurableFilter F)
    (hor : ∀ ⦃E : Set X⦄, MeasurableSet E → E ∈ F ∨ Eᶜ ∈ F) : MeasurableUltrafilter X :=
  let G := MeasurableFilter.equivProperPFilter ⟨F, hF⟩
  have hU : G.1.IsUltrafilter := ⟨G.2, fun E ↦ by
    simpa [G, MeasurableFilter.mem_equivProperPFilter_apply] using hor E.2⟩
  ⟨G.1, hU.isPrime⟩

/-- Definitional characterization of `ofIsMeasurableFilter` via its underlying `toPFilter`. -/
theorem ofIsMeasurableFilter_def {F : Set (Set X)} (hF : IsMeasurableFilter F)
    (hor : ∀ ⦃E : Set X⦄, MeasurableSet E → E ∈ F ∨ Eᶜ ∈ F) :
    (ofIsMeasurableFilter hF hor).toPFilter =
      (MeasurableFilter.equivProperPFilter ⟨F, hF⟩).1 := rfl
@[simp, grind =] theorem sets_ofIsMeasurableFilter {F : Set (Set X)} (hF : IsMeasurableFilter F)
    (hor : ∀ ⦃E : Set X⦄, MeasurableSet E → E ∈ F ∨ Eᶜ ∈ F) :
    (ofIsMeasurableFilter hF hor).sets = F := by
  ext E
  change E ∈ (MeasurableFilter.equivProperPFilter.symm
    (MeasurableFilter.equivProperPFilter ⟨F, hF⟩)) ↔ E ∈ F
  rw [MeasurableFilter.equivProperPFilter.symm_apply_apply]; rfl

end MeasurableUltrafilter

/-- Basic Stone clopen set $S_E = \{\mathcal{U} \in \mathcal{U}_X \mid E \in \mathcal{U}\}$ on
`MeasurableUltrafilter X`. -/
def stoneSet (E : Set X) (hE : MeasurableSet E) : Set (MeasurableUltrafilter X) :=
  StoneSpectrum.basicSet (⟨E, hE⟩ : measurableBooleanSubalgebra X)

/-- Definitional unfolding of `stoneSet`. -/
theorem stoneSet_def (E : Set X) (hE : MeasurableSet E) :
    stoneSet E hE = StoneSpectrum.basicSet (⟨E, hE⟩ : measurableBooleanSubalgebra X) := rfl
@[simp, grind =]
theorem mem_stoneSet_iff {E : Set X} {hE : MeasurableSet E} {U : MeasurableUltrafilter X} :
    U ∈ stoneSet E hE ↔ E ∈ U.sets :=
  (MeasurableUltrafilter.mem_sets_of_measurableSet_iff hE).symm
@[simp, grind =] theorem stoneSet_empty : stoneSet (∅ : Set X) MeasurableSet.empty = ∅ :=
  StoneSpectrum.basicSet_bot (B := measurableBooleanSubalgebra X)
@[simp, grind =]
theorem stoneSet_univ : stoneSet (Set.univ : Set X) MeasurableSet.univ = Set.univ :=
  StoneSpectrum.basicSet_top (B := measurableBooleanSubalgebra X)
@[simp, grind =]
theorem stoneSet_inter {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    stoneSet (E ∩ F) (hE.inter hF) = stoneSet E hE ∩ stoneSet F hF :=
  StoneSpectrum.basicSet_inf (B := measurableBooleanSubalgebra X) ⟨E, hE⟩ ⟨F, hF⟩
@[simp, grind =]
theorem stoneSet_union {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    stoneSet (E ∪ F) (hE.union hF) = stoneSet E hE ∪ stoneSet F hF :=
  StoneSpectrum.basicSet_sup (B := measurableBooleanSubalgebra X) ⟨E, hE⟩ ⟨F, hF⟩
@[simp, grind =] theorem stoneSet_compl {E : Set X} (hE : MeasurableSet E) :
    stoneSet Eᶜ hE.compl = (stoneSet E hE)ᶜ :=
  StoneSpectrum.basicSet_compl (B := measurableBooleanSubalgebra X) ⟨E, hE⟩

/-- Every basic Stone set `stoneSet E hE` is clopen in `MeasurableUltrafilter X`. -/
theorem isClopen_stoneSet (E : Set X) (hE : MeasurableSet E) : IsClopen (stoneSet E hE) :=
  StoneSpectrum.isClopen_basicSet (B := measurableBooleanSubalgebra X) ⟨E, hE⟩
theorem isOpen_stoneSet (E : Set X) (hE : MeasurableSet E) : IsOpen (stoneSet E hE) :=
  (isClopen_stoneSet E hE).2
theorem isClosed_stoneSet (E : Set X) (hE : MeasurableSet E) : IsClosed (stoneSet E hE) :=
  (isClopen_stoneSet E hE).1

/-- The family `{stoneSet E hE | E ∈ \mathcal{A}}` is an open topological basis for
`MeasurableUltrafilter X`. -/
theorem isTopologicalBasis_stoneSet :
    TopologicalSpace.IsTopologicalBasis
      {S : Set (MeasurableUltrafilter X) |
        ∃ (E : Set X) (hE : MeasurableSet E), S = stoneSet E hE} := by
  convert StoneSpectrum.isTopologicalBasis_range_basicSet (B := measurableBooleanSubalgebra X)
    using 1
  ext S; simp only [Set.mem_ofPred_eq, Set.mem_range, stoneSet_def]
  exact ⟨fun ⟨E, hE, hS⟩ ↦ ⟨⟨E, hE⟩, hS.symm⟩, fun ⟨⟨E, hE⟩, hS⟩ ↦ ⟨E, hE, hS.symm⟩⟩

/-- Closed-set basis property of `{stoneSet E hE | E ∈ \mathcal{A}}`. -/
theorem eq_sInter_stoneSet_of_isClosed {K : Set (MeasurableUltrafilter X)} (hK : IsClosed K) :
    K = ⋂₀ {S : Set (MeasurableUltrafilter X) |
      (∃ (E : Set X) (hE : MeasurableSet E), S = stoneSet E hE) ∧ K ⊆ S} := by
  refine Set.Subset.antisymm (fun U hU S ⟨_, hKS⟩ ↦ hKS hU) fun U hU ↦ ?_
  by_contra hUK
  obtain ⟨_, ⟨E, hE, rfl⟩, hUmem, hsub⟩ :=
    isTopologicalBasis_stoneSet.exists_subset_of_mem_open hUK hK.isOpen_compl
  have hKS : K ⊆ stoneSet Eᶜ hE.compl := by
    rw [stoneSet_compl hE]; exact Set.subset_compl_comm.mp hsub
  have hUcompl : U ∈ stoneSet Eᶜ hE.compl := hU _ ⟨⟨Eᶜ, hE.compl, rfl⟩, hKS⟩
  rw [stoneSet_compl hE] at hUcompl; exact hUcompl hUmem

end MeasurableFiltersAndStoneSpace

/-! ### 4. $E$-Regularity, $\mathcal{Z}_S$, Pseudo-Prime Ideals, and Surjections -/

section ZFiltersAndSurjections

variable {X : Type*} [MeasurableSpace X]

/-- An element `f` of a subring `S ≤ MeasurableFun X` is *$E$-regular* if there exists `g : S`
such that `f x * g x = 1` for all `x ∈ E`. -/
def IsSetRegular (S : Subring (MeasurableFun X)) (f : S) (E : Set X) : Prop :=
  ∃ g : S, ∀ x ∈ E, f.1 x * g.1 x = 1

/-- Definitional unfolding of `IsSetRegular`. -/
theorem isSetRegular_def (S : Subring (MeasurableFun X)) (f : S) (E : Set X) :
    IsSetRegular S f E = (∃ g : S, ∀ x ∈ E, f.1 x * g.1 x = 1) := rfl
@[grind =] theorem isSetRegular_iff {S : Subring (MeasurableFun X)} {f : S} {E : Set X} :
    IsSetRegular S f E ↔ ∃ g : S, ∀ x ∈ E, f.1 x * g.1 x = 1 := Iff.rfl
@[simp] theorem isSetRegular_empty (S : Subring (MeasurableFun X)) (f : S) :
    IsSetRegular S f ∅ := ⟨0, fun _ hx ↦ hx.elim⟩

@[simp, grind =] theorem isSetRegular_univ_iff_isUnit {S : Subring (MeasurableFun X)} {f : S} :
    IsSetRegular S f Set.univ ↔ IsUnit f := by
  refine ⟨fun ⟨g, hg⟩ ↦ isUnit_iff_exists_inv.mpr ⟨g, Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_⟩,
    fun hf ↦ ?_⟩
  · simpa using hg x (Set.mem_univ x)
  · obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hf
    exact ⟨g, fun x _ ↦ by simpa using DFunLike.congr_fun (congrArg Subtype.val hg) x⟩

theorem IsSetRegular.mono {S : Subring (MeasurableFun X)} {f : S} {E F : Set X}
    (h : IsSetRegular S f F) (hEF : E ⊆ F) : IsSetRegular S f E :=
  let ⟨g, hg⟩ := h; ⟨g, fun x hx ↦ hg x (hEF hx)⟩

/-- In a $\chi$-ring `S`, `E`-regularity is closed under binary measurable unions. -/
theorem IsSetRegular.union {S : Subring (MeasurableFun X)} [IsChiRing S] {f : S}
    {E₁ E₂ : Set X} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (h₁ : IsSetRegular S f E₁) (h₂ : IsSetRegular S f E₂) :
    IsSetRegular S f (E₁ ∪ E₂) := by
  obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
  refine ⟨g₁ * chiSubring S E₁ hE₁ + g₂ * chiSubring S (E₂ \ E₁) (hE₂.diff hE₁), fun x hx ↦ ?_⟩
  simp only [subring_add_apply, subring_mul_apply, chiSubring_coe]
  by_cases hx₁ : x ∈ E₁
  · rw [chi_apply_of_mem hE₁ hx₁, chi_apply_of_notMem (hE₂.diff hE₁) (fun h ↦ h.2 hx₁),
      mul_one, mul_zero, add_zero]; exact hg₁ x hx₁
  · rw [chi_apply_of_notMem hE₁ hx₁, chi_apply_of_mem (hE₂.diff hE₁) ⟨hx.resolve_left hx₁, hx₁⟩,
      mul_zero, zero_add, mul_one]; exact hg₂ x (hx.resolve_left hx₁)

@[simp, grind =] theorem isSetRegular_pow_iff {S : Subring (MeasurableFun X)} {f : S} {E : Set X}
    {n : ℕ} (hn : 0 < n) : IsSetRegular S (f ^ n) E ↔ IsSetRegular S f E := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨f ^ k * g, fun x hx ↦ ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g ^ (k + 1), fun x hx ↦ ?_⟩⟩
    · have hgk := hg x hx; simp only [subring_pow_apply, subring_mul_apply] at hgk ⊢
      calc f.1 x * (f.1 x ^ k * g.1 x) = f.1 x ^ (k + 1) * g.1 x := by rw [pow_succ']; ring
        _ = 1 := hgk
    · simp only [subring_pow_apply]
      calc f.1 x ^ (k + 1) * g.1 x ^ (k + 1) = (f.1 x * g.1 x) ^ (k + 1) := (mul_pow _ _ _).symm
        _ = 1 := by rw [hg x hx, one_pow]

/-- The family $\mathcal{Z}_S(f) = \{E \in \mathcal{A} \mid f \text{ is } E^c\text{-regular}\}$. -/
def zSet (S : Subring (MeasurableFun X)) (f : S) : Set (Set X) :=
  {E : Set X | MeasurableSet E ∧ IsSetRegular S f Eᶜ}

/-- Definitional unfolding of `zSet`. -/
theorem zSet_def (S : Subring (MeasurableFun X)) (f : S) :
    zSet S f = {E : Set X | MeasurableSet E ∧ IsSetRegular S f Eᶜ} := rfl
@[simp, grind =] theorem mem_zSet_iff {S : Subring (MeasurableFun X)} {f : S} {E : Set X} :
    E ∈ zSet S f ↔ MeasurableSet E ∧ IsSetRegular S f Eᶜ := Iff.rfl
theorem univ_mem_zSet (S : Subring (MeasurableFun X)) (f : S) : Set.univ ∈ zSet S f :=
  ⟨MeasurableSet.univ, by simp⟩
@[grind =] theorem empty_mem_zSet_iff_isUnit {S : Subring (MeasurableFun X)} {f : S} :
    ∅ ∈ zSet S f ↔ IsUnit f := by simp [mem_zSet_iff]

/-- Every set `E ∈ zSet S f` contains the zero set `zeroSet f.1`. -/
theorem zeroSet_subset_of_mem_zSet {S : Subring (MeasurableFun X)} {f : S} {E : Set X}
    (hE : E ∈ zSet S f) : zeroSet f.1 ⊆ E := by
  obtain ⟨_, g, hg⟩ := hE; intro x hx; by_contra hxE
  have h1 := hg x hxE; rw [mem_zeroSet_iff.mp hx, zero_mul] at h1; exact zero_ne_one h1

@[simp, grind =] theorem zSet_pow (S : Subring (MeasurableFun X)) (f : S) {n : ℕ} (hn : 0 < n) :
    zSet S (f ^ n) = zSet S f := by ext E; simp [mem_zSet_iff, isSetRegular_pow_iff hn]
@[simp, grind =] theorem zSet_chiSubring (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    zSet S (chiSubring S E hE) = {F : Set X | MeasurableSet F ∧ Eᶜ ⊆ F} := by
  ext F
  refine ⟨fun hF ↦ ⟨hF.1, zeroSet_chi hE ▸ zeroSet_subset_of_mem_zSet hF⟩,
    fun ⟨hFm, hsub⟩ ↦ ⟨hFm, ⟨1, fun x hxFc ↦ ?_⟩⟩⟩
  simp [chi_apply_of_mem hE (Set.notMem_compl_iff.mp fun hxEc ↦ hxFc (hsub hxEc))]
@[grind =] theorem zSet_chiSubring_compl (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    zSet S (chiSubring S Eᶜ hE.compl) = {F : Set X | MeasurableSet F ∧ E ⊆ F} := by
  rw [zSet_chiSubring S hE.compl, compl_compl]

theorem zSet_mul_left_subset (S : Subring (MeasurableFun X)) (f g : S) :
    zSet S (g * f) ⊆ zSet S f := by
  rintro E ⟨hEm, h, hh⟩; refine ⟨hEm, ⟨g * h, fun x hx ↦ ?_⟩⟩
  have hhx := hh x hx; simp only [subring_mul_apply] at hhx ⊢; linarith
theorem zSet_mul_right_subset (S : Subring (MeasurableFun X)) (f g : S) :
    zSet S (f * g) ⊆ zSet S f := by rw [mul_comm]; exact zSet_mul_left_subset S f g

/-- In a $\chi$-ring `S`, `zSet S f` is an $\mathcal{A}$-filter iff `f` is not a unit in `S`. -/
@[simp, grind =]
theorem isMeasurableFilter_zSet_iff {S : Subring (MeasurableFun X)} [IsChiRing S] (f : S) :
    IsMeasurableFilter (zSet S f) ↔ ¬ IsUnit f := by
  refine ⟨fun h hf ↦ h.2.1 (empty_mem_zSet_iff_isUnit.mpr hf), fun hnu ↦ ?_⟩
  refine ⟨univ_mem_zSet S f, fun hempty ↦ hnu (empty_mem_zSet_iff_isUnit.mp hempty),
    fun _ hA ↦ hA.1, fun A B hA hB ↦ ⟨hA.1.inter hB.1, ?_⟩,
    fun A B hA hBm hAB ↦ ⟨hBm, hA.2.mono (Set.compl_subset_compl.mpr hAB)⟩⟩
  rw [Set.compl_inter]; exact hA.2.union hA.1.compl hB.1.compl hB.2

/-- The family $\mathcal{Z}_S[I] = \bigcup_{f \in I} \mathcal{Z}_S(f)$ for an ideal `I` of `S`. -/
def zIdealSet (S : Subring (MeasurableFun X)) (I : Ideal S) : Set (Set X) := ⋃ f ∈ I, zSet S f
/-- Definitional unfolding of `zIdealSet`. -/
theorem zIdealSet_def (S : Subring (MeasurableFun X)) (I : Ideal S) :
    zIdealSet S I = ⋃ f ∈ I, zSet S f := rfl

@[simp, grind =] theorem mem_zIdealSet_iff {S : Subring (MeasurableFun X)} {I : Ideal S}
    {E : Set X} : E ∈ zIdealSet S I ↔ ∃ f ∈ I, E ∈ zSet S f := by
  rw [zIdealSet_def, Set.mem_iUnion₂]
  exact ⟨fun ⟨f, hf, hE⟩ ↦ ⟨f, hf, hE⟩, fun ⟨f, hf, hE⟩ ↦ ⟨f, hf, hE⟩⟩

theorem subset_zIdealSet_of_mem {S : Subring (MeasurableFun X)} {I : Ideal S} {f : S}
    (hf : f ∈ I) : zSet S f ⊆ zIdealSet S I := fun _ hE ↦ mem_zIdealSet_iff.mpr ⟨f, hf, hE⟩
theorem zIdealSet_mono {S : Subring (MeasurableFun X)} {I J : Ideal S} (hIJ : I ≤ J) :
    zIdealSet S I ⊆ zIdealSet S J := fun _ hE ↦
  let ⟨f, hf, hEf⟩ := mem_zIdealSet_iff.mp hE; mem_zIdealSet_iff.mpr ⟨f, hIJ hf, hEf⟩

@[simp, grind =] theorem zIdealSet_top (S : Subring (MeasurableFun X)) :
    zIdealSet S ⊤ = {E : Set X | MeasurableSet E} := by
  ext E; simp only [mem_zIdealSet_iff, Submodule.mem_top, true_and, mem_zSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hEm, _⟩ ↦ hEm, fun hEm ↦ ⟨1, hEm, ⟨1, fun _ _ ↦ by simp⟩⟩⟩

theorem chiSubring_mem_of_isSetRegular {S : Subring (MeasurableFun X)} [IsChiRing S]
    {I : Ideal S} {f : S} (hf : f ∈ I) {E : Set X} (hE : MeasurableSet E)
    (hreg : IsSetRegular S f E) : chiSubring S E hE ∈ I := by
  obtain ⟨g, hg⟩ := hreg
  have heq : chiSubring S E hE = f * (g * chiSubring S E hE) := by
    refine Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
    simp only [subring_mul_apply, chiSubring_coe]
    by_cases hx : x ∈ E
    · rw [chi_apply_of_mem hE hx, mul_one, hg x hx]
    · simp [chi_apply_of_notMem hE hx]
  rw [heq]; exact I.mul_mem_right _ hf

@[grind =]
theorem chiSubring_compl_mem_iff_mem_zIdealSet_of_ideal {S : Subring (MeasurableFun X)}
    [IsChiRing S] {I : Ideal S} {E : Set X} (hE : MeasurableSet E) :
    chiSubring S Eᶜ hE.compl ∈ I ↔ E ∈ zIdealSet S I := by
  refine ⟨fun hmem ↦ mem_zIdealSet_iff.mpr ⟨chiSubring S Eᶜ hE.compl, hmem, ?_⟩, fun hEz ↦ ?_⟩
  · rw [zSet_chiSubring_compl S hE]; exact ⟨hE, Set.Subset.rfl⟩
  · obtain ⟨f, hf, _, hreg⟩ := mem_zIdealSet_iff.mp hEz
    exact chiSubring_mem_of_isSetRegular hf hE.compl hreg

/-- For any proper ideal `I ≠ ⊤` in a $\chi$-ring `S`, `zIdealSet S I` is an $\mathcal{A}$-filter
on `X`. -/
theorem isMeasurableFilter_zIdealSet {S : Subring (MeasurableFun X)} [IsChiRing S]
    {I : Ideal S} (hI : I ≠ ⊤) : IsMeasurableFilter (zIdealSet S I) := by
  refine ⟨mem_zIdealSet_iff.mpr ⟨0, I.zero_mem, univ_mem_zSet S 0⟩,
    fun hempty ↦ ?_,
    fun A hA ↦ let ⟨_, _, hAf⟩ := mem_zIdealSet_iff.mp hA; hAf.1,
    fun A B hA hB ↦ ?_,
    fun A B hA hBm hAB ↦ ?_⟩
  · obtain ⟨f, hf, h0⟩ := mem_zIdealSet_iff.mp hempty
    exact hI (I.eq_top_of_isUnit_mem hf (empty_mem_zSet_iff_isUnit.mp h0))
  · have hAm : MeasurableSet A := let ⟨_, _, hAf⟩ := mem_zIdealSet_iff.mp hA; hAf.1
    have hBm : MeasurableSet B := let ⟨_, _, hBf⟩ := mem_zIdealSet_iff.mp hB; hBf.1
    have hAc := (chiSubring_compl_mem_iff_mem_zIdealSet_of_ideal hAm).mpr hA
    have hBc := (chiSubring_compl_mem_iff_mem_zIdealSet_of_ideal hBm).mpr hB
    rw [← chiSubring_compl_mem_iff_mem_zIdealSet_of_ideal (hAm.inter hBm)]
    have hident : chiSubring S (A ∩ B)ᶜ (hAm.inter hBm).compl =
        chiSubring S Aᶜ hAm.compl + chiSubring S Bᶜ hBm.compl -
          chiSubring S Aᶜ hAm.compl * chiSubring S Bᶜ hBm.compl := by
      refine Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
      simp only [subring_sub_apply, subring_add_apply, subring_mul_apply, chiSubring_coe]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    rw [hident]; exact I.sub_mem (I.add_mem hAc hBc) (I.mul_mem_right _ hAc)
  · obtain ⟨f, hf, hAf⟩ := mem_zIdealSet_iff.mp hA
    exact mem_zIdealSet_iff.mpr ⟨f, hf, hBm, hAf.2.mono (Set.compl_subset_compl.mpr hAB)⟩

/-- Bundled $\mathcal{A}$-filter $\mathcal{Z}_S[I]$ for a proper ideal `I ≠ ⊤` in `S`. -/
def zIdealFilter (S : Subring (MeasurableFun X)) [IsChiRing S] (I : Ideal S) (hI : I ≠ ⊤) :
    MeasurableFilter X := ⟨zIdealSet S I, isMeasurableFilter_zIdealSet hI⟩
/-- Definitional unfolding of `zIdealFilter`. -/
theorem zIdealFilter_def (S : Subring (MeasurableFun X)) [IsChiRing S]
    (I : Ideal S) (hI : I ≠ ⊤) :
    zIdealFilter S I hI = ⟨zIdealSet S I, isMeasurableFilter_zIdealSet hI⟩ := rfl
@[simp, grind =] theorem coe_zIdealFilter (S : Subring (MeasurableFun X)) [IsChiRing S]
    (I : Ideal S) (hI : I ≠ ⊤) : (zIdealFilter S I hI : Set (Set X)) = zIdealSet S I := rfl
@[simp, grind =] theorem mem_zIdealFilter_iff {S : Subring (MeasurableFun X)} [IsChiRing S]
    {I : Ideal S} {hI : I ≠ ⊤} {E : Set X} : E ∈ zIdealFilter S I hI ↔ E ∈ zIdealSet S I := Iff.rfl

/-- Ambient $\mathcal{Z}_{\mathcal{M}}(g)$ for `g : MeasurableFun X`. -/
def zAmbientSet (g : MeasurableFun X) : Set (Set X) :=
  {E : Set X | MeasurableSet E ∧ ∃ h : MeasurableFun X, ∀ x ∈ Eᶜ, g x * h x = 1}
/-- Definitional unfolding of `zAmbientSet`. -/
theorem zAmbientSet_def (g : MeasurableFun X) :
    zAmbientSet g =
      {E : Set X | MeasurableSet E ∧ ∃ h : MeasurableFun X, ∀ x ∈ Eᶜ, g x * h x = 1} := rfl

@[simp, grind =] theorem mem_zAmbientSet_iff {g : MeasurableFun X} {E : Set X} :
    E ∈ zAmbientSet g ↔ MeasurableSet E ∧ zeroSet g ⊆ E := by
  refine ⟨fun ⟨hEm, h, hh⟩ ↦ ⟨hEm, fun x hx ↦ ?_⟩, fun ⟨hEm, hsub⟩ ↦ ⟨hEm, ⟨pointwiseInv g, ?_⟩⟩⟩
  · by_contra hxE; have h1 := hh x hxE; rw [mem_zeroSet_iff.mp hx, zero_mul] at h1
    exact zero_ne_one h1
  · intro x hxEc; have hgx : g x ≠ 0 := fun h0 ↦ hxEc (hsub h0); simp [mul_inv_cancel₀ hgx]

/-- Preimage $\mathcal{Z}_{\mathcal{M}}^{-1}[F]$ of a family `F : Set (Set X)`. -/
def zAmbientPreimage (F : Set (Set X)) : Set (MeasurableFun X) :=
  {g : MeasurableFun X | zAmbientSet g ⊆ F}
/-- Definitional unfolding of `zAmbientPreimage`. -/
theorem zAmbientPreimage_def (F : Set (Set X)) :
    zAmbientPreimage F = {g : MeasurableFun X | zAmbientSet g ⊆ F} := rfl
@[simp, grind =] theorem mem_zAmbientPreimage_iff {F : Set (Set X)} {g : MeasurableFun X} :
    g ∈ zAmbientPreimage F ↔ zAmbientSet g ⊆ F := Iff.rfl

@[grind =]
theorem mem_zAmbientPreimage_filter_iff {F : MeasurableFilter X} {g : MeasurableFun X} :
    g ∈ zAmbientPreimage (F : Set (Set X)) ↔ zeroSet g ∈ F :=
  ⟨fun h ↦ h (mem_zAmbientSet_iff.mpr ⟨measurableSet_zeroSet g, Set.Subset.rfl⟩),
    fun hzg _ hE ↦ let ⟨hEm, hsub⟩ := mem_zAmbientSet_iff.mp hE; F.mem_of_subset hzg hEm hsub⟩

/-- Ideal $\mathcal{Z}_{\mathcal{M}}^{-1}[F]$ in `MeasurableFun X` for `F : MeasurableFilter X`. -/
def zPreimageIdeal (F : MeasurableFilter X) : Ideal (MeasurableFun X) where
  carrier := zAmbientPreimage (F : Set (Set X))
  add_mem' {f g} hf hg := mem_zAmbientPreimage_filter_iff.mpr <|
    F.mem_of_subset
      (F.inter_mem (mem_zAmbientPreimage_filter_iff.mp hf) (mem_zAmbientPreimage_filter_iff.mp hg))
      (measurableSet_zeroSet (f + g)) fun _ ⟨hfx, hgx⟩ ↦ by
        simp [mem_zeroSet_iff.mp hfx, mem_zeroSet_iff.mp hgx]
  zero_mem' := mem_zAmbientPreimage_filter_iff.mpr (by rw [zeroSet_zero]; exact F.univ_mem)
  smul_mem' c {f} hf := mem_zAmbientPreimage_filter_iff.mpr <|
    F.mem_of_subset (mem_zAmbientPreimage_filter_iff.mp hf) (measurableSet_zeroSet (c • f))
      fun x hfx ↦ by change c x * f x = 0; simp [mem_zeroSet_iff.mp hfx]

/-- Definitional characterization of `zPreimageIdeal` via its underlying set carrier. -/
theorem zPreimageIdeal_def (F : MeasurableFilter X) :
    (zPreimageIdeal F : Set (MeasurableFun X)) = zAmbientPreimage (F : Set (Set X)) := rfl
@[simp, grind =] theorem coe_zPreimageIdeal (F : MeasurableFilter X) :
    (zPreimageIdeal F : Set (MeasurableFun X)) = zAmbientPreimage (F : Set (Set X)) := rfl
@[simp, grind =] theorem mem_zPreimageIdeal_iff {F : MeasurableFilter X} {g : MeasurableFun X} :
    g ∈ zPreimageIdeal F ↔ zeroSet g ∈ F := mem_zAmbientPreimage_filter_iff

theorem zPreimageIdeal_ne_top (F : MeasurableFilter X) : zPreimageIdeal F ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one, mem_zPreimageIdeal_iff, zeroSet_one (X := X)]; exact F.empty_notMem
theorem zPreimageIdeal_comap_ne_top (S : Subring (MeasurableFun X)) (F : MeasurableFilter X) :
    (zPreimageIdeal F).comap S.subtype ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one, Ideal.mem_comap]
  exact (zPreimageIdeal F).ne_top_iff_one.mp (zPreimageIdeal_ne_top F)

/-- For every $\mathcal{A}$-ultrafilter `U`, `zPreimageIdeal U.toFilter` is maximal in
`MeasurableFun X`. -/
theorem isMaximal_zPreimageIdeal (U : MeasurableUltrafilter X) :
    (zPreimageIdeal U.toFilter).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨(zPreimageIdeal U.toFilter).ne_top_iff_one.mp (zPreimageIdeal_ne_top U.toFilter),
    fun J f hIJ hfI hfJ ↦ ?_⟩
  rw [mem_zPreimageIdeal_iff, MeasurableUltrafilter.mem_toFilter_iff] at hfI
  have hzc : (zeroSet f)ᶜ ∈ U.sets := (U.compl_mem_sets_iff (measurableSet_zeroSet f)).mpr hfI
  have hchi : chi (zeroSet f) (measurableSet_zeroSet f) ∈ zPreimageIdeal U.toFilter := by
    rw [mem_zPreimageIdeal_iff, zeroSet_chi, MeasurableUltrafilter.mem_toFilter_iff]; exact hzc
  have hident : (1 : MeasurableFun X) =
      chi (zeroSet f) (measurableSet_zeroSet f) + pointwiseInv f * f := by
    ext x; by_cases hx : f x = 0
    · have hmem : x ∈ zeroSet f := hx; simp [chi_apply_of_mem _ hmem, hx]
    · have hnot : x ∉ zeroSet f := hx; simp [chi_apply_of_notMem _ hnot, inv_mul_cancel₀ hx]
  have hmem := J.add_mem (hIJ hchi) (J.mul_mem_left (pointwiseInv f) hfJ)
  rwa [← hident] at hmem

theorem isPrime_zPreimageIdeal_comap (S : Subring (MeasurableFun X))
    (U : MeasurableUltrafilter X) :
    ((zPreimageIdeal U.toFilter).comap S.subtype).IsPrime := by
  have : (zPreimageIdeal U.toFilter).IsPrime := (isMaximal_zPreimageIdeal U).isPrime
  exact Ideal.IsPrime.comap S.subtype

/-- Every $\mathcal{A}$-filter `F` on `X` equals $\mathcal{Z}_S[\mathcal{Z}_{\mathcal{M}}^{-1}[F]
\cap S]$ for any $\chi$-ring `S`. -/
theorem zIdealSet_preimage_inter (S : Subring (MeasurableFun X)) [IsChiRing S]
    (F : MeasurableFilter X) :
    zIdealSet S ((zPreimageIdeal F).comap S.subtype) = (F : Set (Set X)) := by
  ext E; refine ⟨fun hE ↦ ?_, fun hEF ↦ ?_⟩
  · obtain ⟨f, hf, hEf⟩ := mem_zIdealSet_iff.mp hE
    rw [Ideal.mem_comap, Subring.coe_subtype, mem_zPreimageIdeal_iff] at hf
    exact F.mem_of_subset hf hEf.1 (zeroSet_subset_of_mem_zSet hEf)
  · have hEm : MeasurableSet E := F.measurableSet_of_mem hEF
    refine mem_zIdealSet_iff.mpr ⟨chiSubring S Eᶜ hEm.compl, ?_, ?_⟩
    · rw [Ideal.mem_comap, Subring.coe_subtype, chiSubring_coe, mem_zPreimageIdeal_iff,
        zeroSet_chi_compl hEm]; exact hEF
    · rw [zSet_chiSubring_compl S hEm]; exact ⟨hEm, Set.Subset.rfl⟩

/-- Surjectivity of $\mathcal{Z}_S$ from proper ideals of `S` onto `MeasurableFilter X`. -/
theorem zIdealFilter_surjective (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Function.Surjective (fun I : {I : Ideal S // I ≠ ⊤} ↦ zIdealFilter S I.1 I.2) := fun F ↦
  ⟨⟨(zPreimageIdeal F).comap S.subtype, zPreimageIdeal_comap_ne_top S F⟩, by
    ext E; change E ∈ zIdealSet S ((zPreimageIdeal F).comap S.subtype) ↔ E ∈ F
    rw [zIdealSet_preimage_inter]; rfl⟩

/-- An ideal `P` of a commutative semiring `R` is *pseudo-prime* if `P ≠ ⊤` and whenever
`a * b = 0`, either `a ∈ P` or `b ∈ P`. -/
def IsPseudoPrimeIdeal {R : Type*} [CommSemiring R] (P : Ideal R) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b = 0 → a ∈ P ∨ b ∈ P
/-- Definitional unfolding of `IsPseudoPrimeIdeal`. -/
theorem isPseudoPrimeIdeal_def {R : Type*} [CommSemiring R] (P : Ideal R) :
    IsPseudoPrimeIdeal P = (P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b = 0 → a ∈ P ∨ b ∈ P) := rfl
@[grind =] theorem isPseudoPrimeIdeal_iff {R : Type*} [CommSemiring R] {P : Ideal R} :
    IsPseudoPrimeIdeal P ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b = 0 → a ∈ P ∨ b ∈ P := Iff.rfl
theorem Ideal.IsPrime.isPseudoPrimeIdeal {R : Type*} [CommSemiring R] {P : Ideal R}
    (hP : P.IsPrime) : IsPseudoPrimeIdeal P :=
  ⟨hP.ne_top, fun _ _ hab ↦ hP.mem_or_mem (hab ▸ P.zero_mem)⟩

/-- Pseudo-prime bridge: `chiSubring S Eᶜ hE.compl ∈ P ↔ E ∈ zIdealSet S P`. -/
theorem chiSubring_compl_mem_iff_mem_zIdealSet {S : Subring (MeasurableFun X)} [IsChiRing S]
    {P : Ideal S} (hP : IsPseudoPrimeIdeal P) {E : Set X} (hE : MeasurableSet E) :
    chiSubring S Eᶜ hE.compl ∈ P ↔ E ∈ zIdealSet S P := by
  refine ⟨fun hmem ↦ mem_zIdealSet_iff.mpr ⟨chiSubring S Eᶜ hE.compl, hmem, ?_⟩, fun hEz ↦ ?_⟩
  · rw [zSet_chiSubring_compl S hE]; exact ⟨hE, Set.Subset.rfl⟩
  · rcases hP.2 (chiSubring_mul_compl S hE) with hmemE | hmemEc
    · have hEcz : Eᶜ ∈ zIdealSet S P := mem_zIdealSet_iff.mpr ⟨chiSubring S E hE, hmemE, by
        rw [zSet_chiSubring S hE]; exact ⟨hE.compl, Set.Subset.rfl⟩⟩
      have hF : IsMeasurableFilter (zIdealSet S P) := isMeasurableFilter_zIdealSet hP.1
      exact False.elim (hF.2.1 (by simpa using hF.2.2.2.1 hEz hEcz))
    · exact hmemEc

/-- Dual membership bridge for pseudo-prime ideals. -/
theorem chiSubring_mem_iff_compl_mem_zIdealSet {S : Subring (MeasurableFun X)} [IsChiRing S]
    {P : Ideal S} (hP : IsPseudoPrimeIdeal P) {E : Set X} (hE : MeasurableSet E) :
    chiSubring S E hE ∈ P ↔ Eᶜ ∈ zIdealSet S P := by
  simpa using chiSubring_compl_mem_iff_mem_zIdealSet hP hE.compl

/-- For any pseudo-prime ideal `P` in a $\chi$-ring `S`, `zIdealSet S P` is an
$\mathcal{A}$-ultrafilter on `X`, bundled in `MeasurableUltrafilter X`. -/
def zIdealUltrafilter {S : Subring (MeasurableFun X)} [IsChiRing S] {P : Ideal S}
    (hP : IsPseudoPrimeIdeal P) : MeasurableUltrafilter X :=
  MeasurableUltrafilter.ofIsMeasurableFilter (isMeasurableFilter_zIdealSet hP.1) fun E hE ↦ by
    rcases hP.2 (chiSubring_mul_compl S hE) with hmem | hmemc
    · exact Or.inr ((chiSubring_mem_iff_compl_mem_zIdealSet hP hE).mp hmem)
    · exact Or.inl ((chiSubring_compl_mem_iff_mem_zIdealSet hP hE).mp hmemc)

/-- Definitional characterization of `zIdealUltrafilter` via its underlying `sets`. -/
theorem zIdealUltrafilter_def {S : Subring (MeasurableFun X)} [IsChiRing S] {P : Ideal S}
    (hP : IsPseudoPrimeIdeal P) : (zIdealUltrafilter hP).sets = zIdealSet S P :=
  MeasurableUltrafilter.sets_ofIsMeasurableFilter _ _
@[simp, grind =] theorem zIdealUltrafilter_sets {S : Subring (MeasurableFun X)} [IsChiRing S]
    {P : Ideal S} (hP : IsPseudoPrimeIdeal P) : (zIdealUltrafilter hP).sets = zIdealSet S P :=
  zIdealUltrafilter_def hP

/-- If `P` is pseudo-prime in `S` and `J ≠ ⊤` satisfies `P ≤ J`, then
`zIdealSet S P = zIdealSet S J`. -/
theorem zIdealSet_eq_of_isPseudoPrimeIdeal_le {S : Subring (MeasurableFun X)} [IsChiRing S]
    {P J : Ideal S} (hP : IsPseudoPrimeIdeal P) (hJ : J ≠ ⊤) (hPJ : P ≤ J) :
    zIdealSet S P = zIdealSet S J := by
  have hsub : (zIdealUltrafilter hP).sets ⊆ zIdealSet S J := by
    rw [zIdealUltrafilter_sets]; exact zIdealSet_mono hPJ
  exact (zIdealUltrafilter_sets hP).symm.trans
    (MeasurableUltrafilter.eq_of_sets_subset_of_isMeasurableFilter
      (isMeasurableFilter_zIdealSet hJ) hsub)

/-- If `M` is maximal in `S` containing a pseudo-prime ideal `P`, then
`zIdealSet S P = zIdealSet S M`. -/
theorem zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal {S : Subring (MeasurableFun X)}
    [IsChiRing S] {P M : Ideal S} (hP : IsPseudoPrimeIdeal P) (hM : M.IsMaximal) (hPM : P ≤ M) :
    zIdealSet S P = zIdealSet S M :=
  zIdealSet_eq_of_isPseudoPrimeIdeal_le hP hM.ne_top hPM

/-- The map $\mathcal{Z}_S : \mathcal{M}_S \to \mathcal{U}_X$ sending each maximal ideal `M` of a
$\chi$-ring `S` to `zIdealUltrafilter` of `M.asIdeal`. -/
def zMap (S : Subring (MeasurableFun X)) [IsChiRing S] (M : MaximalSpectrum S) :
    MeasurableUltrafilter X :=
  zIdealUltrafilter (Ideal.IsPrime.isPseudoPrimeIdeal M.isMaximal.isPrime)
/-- Definitional unfolding of `zMap`. -/
theorem zMap_def (S : Subring (MeasurableFun X)) [IsChiRing S] (M : MaximalSpectrum S) :
    zMap S M = zIdealUltrafilter (Ideal.IsPrime.isPseudoPrimeIdeal M.isMaximal.isPrime) := rfl
@[simp, grind =] theorem zMap_sets (S : Subring (MeasurableFun X)) [IsChiRing S]
    (M : MaximalSpectrum S) : (zMap S M).sets = zIdealSet S M.asIdeal :=
  zIdealUltrafilter_sets (Ideal.IsPrime.isPseudoPrimeIdeal M.isMaximal.isPrime)

/-- Fundamental Stone-preimage bridge: `chiSubring S Eᶜ hE.compl ∈ M.asIdeal` iff
`M ∈ zMap S ⁻¹' stoneSet E hE`. -/
@[grind =] theorem chiSubring_compl_mem_asIdeal_iff (S : Subring (MeasurableFun X))
    [IsChiRing S] (M : MaximalSpectrum S) {E : Set X} (hE : MeasurableSet E) :
    chiSubring S Eᶜ hE.compl ∈ M.asIdeal ↔ M ∈ zMap S ⁻¹' stoneSet E hE := by
  rw [Set.mem_preimage, mem_stoneSet_iff (hE := hE), zMap_sets,
    chiSubring_compl_mem_iff_mem_zIdealSet
      (Ideal.IsPrime.isPseudoPrimeIdeal M.isMaximal.isPrime) hE]

/-- For every $\mathcal{A}$-ultrafilter `U` on `X`, there exists a maximal ideal `M` in any
$\chi$-ring `S` such that `zIdealSet S M = U.sets`. -/
theorem exists_isMaximal_zIdealSet_eq (S : Subring (MeasurableFun X)) [IsChiRing S]
    (U : MeasurableUltrafilter X) :
    ∃ M : Ideal S, M.IsMaximal ∧ zIdealSet S M = U.sets := by
  let P : Ideal S := (zPreimageIdeal U.toFilter).comap S.subtype
  have hPprime : P.IsPrime := isPrime_zPreimageIdeal_comap S U
  obtain ⟨M, hMmax, hPM⟩ := P.exists_le_maximal hPprime.ne_top
  refine ⟨M, hMmax, ?_⟩
  rw [← zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal
    (Ideal.IsPrime.isPseudoPrimeIdeal hPprime) hMmax hPM]
  exact zIdealSet_preimage_inter S U.toFilter

/-- Surjectivity of $\mathcal{Z}_S : \mathrm{MaximalSpectrum}\,S \to \mathcal{U}_X$ onto all
$\mathcal{A}$-ultrafilters on `X`. -/
theorem zMap_surjective (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Function.Surjective (zMap S) := by
  intro U; obtain ⟨M, hMmax, hMU⟩ := exists_isMaximal_zIdealSet_eq S U
  exact ⟨⟨M, hMmax⟩, MeasurableUltrafilter.sets_injective ((zMap_sets S ⟨M, hMmax⟩).trans hMU)⟩

end ZFiltersAndSurjections

end Papers.arxiv_2408_00505
