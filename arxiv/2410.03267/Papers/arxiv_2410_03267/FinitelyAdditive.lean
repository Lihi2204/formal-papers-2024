module

/- Source paper attribution (adapted work):
   Supporting module for the Lean 4 formalization of Michele Caprio, "Optimal Transport for
   $ε$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee", arXiv:2410.03267 (v1),
   https://arxiv.org/abs/2410.03267. Licensed under Apache-2.0.
-/

public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounded Borel Functions, Bounded Finitely Additive Charges, and Dunford–Schwartz Duality

This module provides:
1. `MeasureTheory.BoundedBorelMap X E`: bounded measurable functions `X → E` equipped with the
   supremum norm, indicator functions `BoundedBorelMap.indicator`, and constants
   `BoundedBorelMap.const`.
2. `MeasureTheory.BoundedCharge X`: bounded signed finitely additive set functions (charges) on a
   measurable space `X`, equipped with the total-variation norm, pointwise order, Dirac charges,
   coercion from finite measures `BoundedCharge.ofMeasure`, countable additivity, and conversion
   back to measures `BoundedCharge.toMeasure`.
3. `MeasureTheory.BoundedCharge.dualEquiv` and `MeasureTheory.BoundedCharge.integral`: the
   isometric isomorphism `BoundedCharge X ≃ₗᵢ[ℝ] StrongDual ℝ (BoundedBorelMap X ℝ)` and the
   associated charge integral, agreeing with the Bochner integral for countably additive
   nonnegative charges.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Function Set Topology
open scoped ENNReal NNReal

/-! ### 1. Bounded Borel measurable maps -/

/-- A bounded measurable function from a measurable space `X` to a normed space `E`. -/
structure BoundedBorelMap (X : Type*) (E : Type*) [MeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] where
  /-- The underlying function `X → E`. -/
  toFun : X → E
  /-- Measurability of the underlying function. -/
  measurable' : Measurable toFun
  /-- Uniform norm bound on the underlying function. -/
  bounded' : ∃ C : ℝ, ∀ x, ‖toFun x‖ ≤ C

namespace BoundedBorelMap

section Basic

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]

instance : FunLike (BoundedBorelMap X E) X E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Measurability of a `BoundedBorelMap`. -/
theorem measurable (f : BoundedBorelMap X E) : Measurable f := f.measurable'

/-- Uniform bound for a `BoundedBorelMap`. -/
theorem bounded (f : BoundedBorelMap X E) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := f.bounded'

/-- Extensionality for `BoundedBorelMap`. -/
@[ext]
theorem ext {f g : BoundedBorelMap X E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Constant bounded Borel map. -/
def const (c : E) : BoundedBorelMap X E where
  toFun := fun _ ↦ c
  measurable' := measurable_const
  bounded' := ⟨‖c‖, fun _ ↦ le_rfl⟩

/-- Evaluation of a constant bounded Borel map. -/
@[simp, grind =]
theorem const_apply (c : E) (x : X) : (const c : BoundedBorelMap X E) x = c := rfl

instance : Zero (BoundedBorelMap X E) := ⟨const 0⟩

instance : IsZeroApply (BoundedBorelMap X E) where

/-- Evaluation of the zero bounded Borel map. -/
@[simp]
theorem zero_apply (x : X) : (0 : BoundedBorelMap X E) x = 0 := rfl

/-- Supremum norm on `BoundedBorelMap X E`. -/
instance : Norm (BoundedBorelMap X E) where
  norm f := sSup (insert (0 : ℝ) (range fun x ↦ ‖f x‖))

private lemma bddAbove_norm_set (f : BoundedBorelMap X E) :
    BddAbove (insert (0 : ℝ) (range fun x ↦ ‖f x‖)) := by
  obtain ⟨C, hC⟩ := f.bounded
  refine ⟨max 0 C, ?_⟩
  rintro r (rfl | ⟨x, rfl⟩)
  · exact le_max_left 0 C
  · exact (hC x).trans (le_max_right 0 C)

/-- Pointwise norm is bounded by the supremum norm. -/
theorem norm_coe_le_norm (f : BoundedBorelMap X E) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  le_csSup (bddAbove_norm_set f) (mem_insert_of_mem _ ⟨x, rfl⟩)

/-- Nonnegativity of the supremum norm. -/
theorem norm_nonneg' (f : BoundedBorelMap X E) : 0 ≤ ‖f‖ :=
  le_csSup (bddAbove_norm_set f) (mem_insert _ _)

/-- Upper bound characterization of the supremum norm. -/
theorem norm_le {f : BoundedBorelMap X E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, ‖f x‖ ≤ C := by
  constructor
  · intro h x
    exact (f.norm_coe_le_norm x).trans h
  · intro h
    refine csSup_le (insert_nonempty _ _) ?_
    rintro r (rfl | ⟨x, rfl⟩)
    · exact hC
    · exact h x

private lemma norm_zero' : ‖(0 : BoundedBorelMap X E)‖ = 0 :=
  le_antisymm ((norm_le le_rfl).2 fun _ ↦ by simp) (norm_nonneg' 0)

end Basic

section Add

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
  [MeasurableAdd₂ E]

instance : Add (BoundedBorelMap X E) where
  add f g :=
    { toFun := fun x ↦ f x + g x
      measurable' := f.measurable.add g.measurable
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        obtain ⟨Cg, hCg⟩ := g.bounded
        exact ⟨Cf + Cg, fun x ↦ (norm_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩ }

instance : IsAddApply (BoundedBorelMap X E) where

/-- Evaluation of a sum of bounded Borel maps. -/
@[simp]
theorem add_apply (f g : BoundedBorelMap X E) (x : X) : (f + g) x = f x + g x := rfl

private lemma norm_add_le' (f g : BoundedBorelMap X E) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (norm_le (add_nonneg (norm_nonneg' f) (norm_nonneg' g))).2 fun x ↦
    (norm_add_le (f x) (g x)).trans (add_le_add (f.norm_coe_le_norm x) (g.norm_coe_le_norm x))

end Add

section Neg

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
  [MeasurableNeg E]

instance : Neg (BoundedBorelMap X E) where
  neg f :=
    { toFun := fun x ↦ -f x
      measurable' := f.measurable.neg
      bounded' := by
        obtain ⟨C, hC⟩ := f.bounded
        exact ⟨C, fun x ↦ by simpa using hC x⟩ }

instance : IsNegApply (BoundedBorelMap X E) where

/-- Evaluation of the negation of a bounded Borel map. -/
@[simp]
theorem neg_apply (f : BoundedBorelMap X E) (x : X) : (-f) x = -f x := rfl

private lemma norm_neg' (f : BoundedBorelMap X E) : ‖-f‖ = ‖f‖ :=
  le_antisymm
    ((norm_le (norm_nonneg' f)).2 fun x ↦ by simpa using f.norm_coe_le_norm x)
    ((norm_le (norm_nonneg' (-f))).2 fun x ↦ by simpa using (-f).norm_coe_le_norm x)

end Neg

section Algebra

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
  [MeasurableAdd₂ E] [MeasurableNeg E]

instance : Sub (BoundedBorelMap X E) where
  sub f g :=
    { toFun := fun x ↦ f x - g x
      measurable' := f.measurable.sub g.measurable
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        obtain ⟨Cg, hCg⟩ := g.bounded
        exact ⟨Cf + Cg, fun x ↦ (norm_sub_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩ }

instance : IsSubApply (BoundedBorelMap X E) where

/-- Evaluation of the difference of bounded Borel maps. -/
@[simp]
theorem sub_apply (f g : BoundedBorelMap X E) (x : X) : (f - g) x = f x - g x := rfl

instance : AddCommGroup (BoundedBorelMap X E) where
  add_assoc f g h := by ext x; exact add_assoc _ _ _
  zero_add f := by ext x; exact zero_add _
  add_zero f := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext x; exact neg_add_cancel _
  add_comm f g := by ext x; exact add_comm _ _
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg _ _

/-- Evaluation of a finite sum of bounded Borel maps. -/
@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → BoundedBorelMap X E) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

instance : NormedAddCommGroup (BoundedBorelMap X E) where
  dist_self f := by
    change ‖-f + f‖ = 0
    rw [neg_add_cancel]
    exact norm_zero'
  dist_comm f g := by
    change ‖-f + g‖ = ‖-g + f‖
    have h : -f + g = -(-g + f) := by abel
    rw [h, norm_neg']
  dist_triangle f g h := by
    change ‖-f + h‖ ≤ ‖-f + g‖ + ‖-g + h‖
    have heq : -f + h = (-f + g) + (-g + h) := by abel
    rw [heq]
    exact norm_add_le' _ _
  eq_of_dist_eq_zero {f g} h := by
    change ‖-f + g‖ = 0 at h
    ext x
    have hle : ‖(-f + g) x‖ ≤ 0 := h ▸ (-f + g).norm_coe_le_norm x
    have hz : (-f + g) x = 0 := norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
    simp only [add_apply, neg_apply] at hz
    exact neg_add_eq_zero.1 hz
  dist_eq _ _ := rfl

end Algebra

section SMul

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [MeasurableSMul₂ ℝ E]

instance : SMul ℝ (BoundedBorelMap X E) where
  smul c f :=
    { toFun := fun x ↦ c • f x
      measurable' := measurable_const.smul f.measurable
      bounded' := by
        obtain ⟨C, hC⟩ := f.bounded
        refine ⟨|c| * max 0 C, fun x ↦ ?_⟩
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_right 0 C)) (abs_nonneg c) }

instance : IsSMulApply ℝ (BoundedBorelMap X E) where

/-- Evaluation of a scalar multiple of a bounded Borel map. -/
@[simp]
theorem smul_apply (c : ℝ) (f : BoundedBorelMap X E) (x : X) : (c • f) x = c • f x := rfl

end SMul

section RealModule

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] [MeasurableSMul₂ ℝ E]

instance : Module ℝ (BoundedBorelMap X E) where
  one_smul f := by ext x; exact one_smul ℝ _
  mul_smul a b f := by ext x; exact mul_smul a b _
  smul_zero a := by ext x; exact smul_zero a
  smul_add a f g := by ext x; exact smul_add a _ _
  add_smul a b f := by ext x; exact add_smul a b _
  zero_smul f := by ext x; exact zero_smul ℝ _

instance : NormedSpace ℝ (BoundedBorelMap X E) where
  norm_smul_le c f := (norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg f))).2 fun x ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg c)

end RealModule

section Indicator

variable {X : Type*} [MeasurableSpace X]

/-- Real-valued indicator function `1_s` as a `BoundedBorelMap X ℝ`. -/
def indicator (s : Set X) (hs : MeasurableSet s) : BoundedBorelMap X ℝ where
  toFun := s.indicator (1 : X → ℝ)
  measurable' := measurable_const.indicator hs
  bounded' := ⟨1, fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx]⟩

/-- Evaluation of `BoundedBorelMap.indicator`. -/
@[simp, grind =]
theorem indicator_apply (s : Set X) (hs : MeasurableSet s) (x : X) :
    indicator s hs x = s.indicator (1 : X → ℝ) x := rfl

/-- The indicator of `∅` is `0`. -/
@[simp]
theorem indicator_empty : indicator (∅ : Set X) MeasurableSet.empty = 0 := by
  ext x; simp

/-- The indicator of `Set.univ` is `const 1`. -/
@[simp]
theorem indicator_univ : indicator (Set.univ : Set X) MeasurableSet.univ = const 1 := by
  ext x; simp

/-- The indicator of a disjoint union is the sum of the indicators. -/
theorem indicator_union_of_disjoint {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hdisj : Disjoint s t) :
    indicator (s ∪ t) (hs.union ht) = indicator s hs + indicator t ht := by
  ext x
  simp only [indicator_apply, add_apply]
  exact congrFun (Set.indicator_union_of_disjoint hdisj 1) x

/-- Every indicator has supremum norm at most `1`. -/
theorem norm_indicator_le_one (s : Set X) (hs : MeasurableSet s) : ‖indicator s hs‖ ≤ 1 :=
  (norm_le zero_le_one).2 fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- Every difference of indicators of disjoint sets has supremum norm at most `1`. -/
theorem norm_indicator_sub_indicator_le_one {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    ‖indicator s hs - indicator t ht‖ ≤ 1 := by
  refine (norm_le zero_le_one).2 fun x ↦ ?_
  by_cases hx : x ∈ s
  · have hxt : x ∉ t := disjoint_left.1 hdisj hx
    simp [hx, hxt]
  · by_cases hxt : x ∈ t <;> simp [hx, hxt]

end Indicator

end BoundedBorelMap

/-! ### 2. Bounded finitely additive charges -/

/-- A bounded signed finitely additive set function (charge) on a measurable space `X`,
normalized to vanish on non-measurable sets. -/
structure BoundedCharge (X : Type*) [MeasurableSpace X] where
  /-- Underlying real-valued set function. -/
  toFun : Set X → ℝ
  /-- Value on the empty set is `0`. -/
  empty' : toFun ∅ = 0
  /-- Value on non-measurable sets is `0`. -/
  not_measurable' : ∀ s, ¬ MeasurableSet s → toFun s = 0
  /-- Finite additivity on disjoint measurable sets. -/
  union' : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
    toFun (s ∪ t) = toFun s + toFun t
  /-- Uniform bound on measurable sets. -/
  bounded' : ∃ C : ℝ, ∀ s, MeasurableSet s → |toFun s| ≤ C

namespace BoundedCharge

variable {X : Type*} [MeasurableSpace X]

instance : FunLike (BoundedCharge X) (Set X) ℝ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

/-- Extensionality for bounded charges via measurable sets. -/
@[ext]
theorem ext {μ ν : BoundedCharge X} (h : ∀ s, MeasurableSet s → μ s = ν s) : μ = ν := by
  apply DFunLike.ext
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · change μ.toFun s = ν.toFun s
    rw [μ.not_measurable' s hs, ν.not_measurable' s hs]

/-- A bounded charge vanishes on `∅`. -/
@[simp, grind =]
theorem apply_empty (μ : BoundedCharge X) : μ ∅ = 0 := μ.empty'

/-- A bounded charge vanishes on non-measurable sets. -/
theorem apply_not_measurable (μ : BoundedCharge X) {s : Set X} (hs : ¬ MeasurableSet s) :
    μ s = 0 := μ.not_measurable' s hs

/-- Finite additivity of a bounded charge on disjoint measurable sets. -/
theorem apply_union (μ : BoundedCharge X) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    μ (s ∪ t) = μ s + μ t := μ.union' s t hs ht hdisj

/-- Uniform bound for a bounded charge on measurable sets. -/
theorem bounded (μ : BoundedCharge X) : ∃ C : ℝ, ∀ s, MeasurableSet s → |μ s| ≤ C := μ.bounded'

/-- Set-difference formula for a bounded charge on measurable sets. -/
theorem apply_sdiff (μ : BoundedCharge X) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) :
    μ (t \ s) = μ t - μ s := by
  have h := μ.apply_union hs (ht.diff hs) disjoint_sdiff_self_right
  rw [union_sdiff_cancel hst] at h
  linarith

/-- Complement formula for a bounded charge on measurable sets. -/
theorem apply_compl (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    μ Aᶜ = μ Set.univ - μ A := by
  have h := μ.apply_sdiff hA MeasurableSet.univ (subset_univ A)
  rwa [Set.compl_eq_univ_sdiff]

/-- Finite additivity over a `Finset` of pairwise disjoint measurable sets. -/
theorem apply_biUnion_finset (μ : BoundedCharge X) {ι : Type*} (I : Finset ι)
    {A : ι → Set X} (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    μ (⋃ i ∈ I, A i) = ∑ i ∈ I, μ (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_meas : MeasurableSet (A a) := hA a (Finset.mem_insert_self a s)
    have hs_meas : ∀ i ∈ s, MeasurableSet (A i) := fun i hi ↦
      hA i (Finset.mem_insert_of_mem hi)
    have hU_meas : MeasurableSet (⋃ i ∈ s, A i) := Finset.measurableSet_biUnion s hs_meas
    have hdisj_s : (s : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, μ.apply_union ha_meas hU_meas hdisj_a,
      Finset.sum_insert ha, ih hs_meas hdisj_s]

/-! #### Algebraic structure on `BoundedCharge` -/

instance : Zero (BoundedCharge X) where
  zero :=
    { toFun := fun _ ↦ 0
      empty' := rfl
      not_measurable' := fun _ _ ↦ rfl
      union' := fun _ _ _ _ _ ↦ by simp
      bounded' := ⟨0, fun _ _ ↦ by simp⟩ }

instance : IsZeroApply (BoundedCharge X) where

/-- Evaluation of the zero charge. -/
@[simp]
theorem zero_apply (A : Set X) : (0 : BoundedCharge X) A = 0 := rfl

instance : Add (BoundedCharge X) where
  add μ ν :=
    { toFun := fun s ↦ μ s + ν s
      empty' := by simp
      not_measurable' := fun s hs ↦ by
        rw [μ.apply_not_measurable hs, ν.apply_not_measurable hs, add_zero]
      union' := fun s t hs ht hd ↦ by
        rw [μ.apply_union hs ht hd, ν.apply_union hs ht hd]; ring
      bounded' := by
        obtain ⟨C₁, hC₁⟩ := μ.bounded
        obtain ⟨C₂, hC₂⟩ := ν.bounded
        exact ⟨C₁ + C₂, fun s hs ↦
          (abs_add_le (μ s) (ν s)).trans (add_le_add (hC₁ s hs) (hC₂ s hs))⟩ }

instance : IsAddApply (BoundedCharge X) where

/-- Evaluation of a sum of charges. -/
@[simp]
theorem add_apply (μ ν : BoundedCharge X) (A : Set X) : (μ + ν) A = μ A + ν A := rfl

instance : Neg (BoundedCharge X) where
  neg μ :=
    { toFun := fun s ↦ -μ s
      empty' := by simp
      not_measurable' := fun s hs ↦ by rw [μ.apply_not_measurable hs, neg_zero]
      union' := fun s t hs ht hd ↦ by rw [μ.apply_union hs ht hd]; ring
      bounded' := by
        obtain ⟨C, hC⟩ := μ.bounded
        exact ⟨C, fun s hs ↦ by simpa using hC s hs⟩ }

instance : IsNegApply (BoundedCharge X) where

/-- Evaluation of the negation of a charge. -/
@[simp]
theorem neg_apply (μ : BoundedCharge X) (A : Set X) : (-μ) A = -μ A := rfl

instance : Sub (BoundedCharge X) where
  sub μ ν :=
    { toFun := fun s ↦ μ s - ν s
      empty' := by simp
      not_measurable' := fun s hs ↦ by
        rw [μ.apply_not_measurable hs, ν.apply_not_measurable hs, sub_zero]
      union' := fun s t hs ht hd ↦ by
        rw [μ.apply_union hs ht hd, ν.apply_union hs ht hd]; ring
      bounded' := by
        obtain ⟨C₁, hC₁⟩ := μ.bounded
        obtain ⟨C₂, hC₂⟩ := ν.bounded
        exact ⟨C₁ + C₂, fun s hs ↦
          (abs_sub (μ s) (ν s)).trans (add_le_add (hC₁ s hs) (hC₂ s hs))⟩ }

instance : IsSubApply (BoundedCharge X) where

/-- Evaluation of the difference of charges. -/
@[simp]
theorem sub_apply (μ ν : BoundedCharge X) (A : Set X) : (μ - ν) A = μ A - ν A := rfl

instance : AddCommGroup (BoundedCharge X) where
  add_assoc μ ν ρ := by ext A _; exact add_assoc _ _ _
  zero_add μ := by ext A _; exact zero_add _
  add_zero μ := by ext A _; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel μ := by ext A _; exact neg_add_cancel _
  add_comm μ ν := by ext A _; exact add_comm _ _
  sub_eq_add_neg μ ν := by ext A _; exact sub_eq_add_neg _ _

instance : SMul ℝ (BoundedCharge X) where
  smul c μ :=
    { toFun := fun s ↦ c * μ s
      empty' := by simp
      not_measurable' := fun s hs ↦ by rw [μ.apply_not_measurable hs, mul_zero]
      union' := fun s t hs ht hd ↦ by rw [μ.apply_union hs ht hd]; ring
      bounded' := by
        obtain ⟨C, hC⟩ := μ.bounded
        refine ⟨|c| * max 0 C, fun s hs ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_right 0 C)) (abs_nonneg c) }

instance : IsSMulApply ℝ (BoundedCharge X) where

/-- Evaluation of a scalar multiple of a charge. -/
@[simp]
theorem smul_apply (c : ℝ) (μ : BoundedCharge X) (A : Set X) : (c • μ) A = c * μ A := rfl

instance : Module ℝ (BoundedCharge X) where
  one_smul μ := by ext A _; exact one_mul _
  mul_smul a b μ := by ext A _; exact mul_assoc a b _
  smul_zero a := by ext A _; exact mul_zero a
  smul_add a μ ν := by ext A _; exact mul_add a _ _
  add_smul a b μ := by ext A _; exact add_mul a b _
  zero_smul μ := by ext A _; exact zero_mul _

/-- Evaluation of a finite sum of bounded charges. -/
@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → BoundedCharge X) (A : Set X) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-! #### Order structure on `BoundedCharge` -/

instance : PartialOrder (BoundedCharge X) where
  le μ ν := ∀ A, MeasurableSet A → μ A ≤ ν A
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ A hA := (h₁ A hA).trans (h₂ A hA)
  le_antisymm _ _ h₁ h₂ := ext fun A hA ↦ le_antisymm (h₁ A hA) (h₂ A hA)

instance : IsOrderedAddMonoid (BoundedCharge X) where
  add_le_add_left _ _ h ν A hA := by
    simp only [add_apply]
    linarith [h A hA]

instance : PosSMulMono ℝ (BoundedCharge X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h A hA := mul_le_mul_of_nonneg_left (h A hA) hc

/-- Characterization of nonnegativity of a bounded charge. -/
theorem nonneg_iff {μ : BoundedCharge X} : 0 ≤ μ ↔ ∀ A, MeasurableSet A → 0 ≤ μ A :=
  Iff.rfl

/-- A nonnegative bounded charge is nonnegative on every set (measurable or not). -/
theorem nonneg_apply {μ : BoundedCharge X} (hμ : 0 ≤ μ) (A : Set X) : 0 ≤ μ A := by
  by_cases hA : MeasurableSet A
  · exact hμ A hA
  · rw [μ.apply_not_measurable hA]

/-- Monotonicity of a nonnegative bounded charge on measurable sets. -/
theorem mono_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : μ A ≤ μ B := by
  have hdiff : 0 ≤ μ (B \ A) := hμ _ (hB.diff hA)
  rw [μ.apply_sdiff hA hB hAB] at hdiff
  linarith

/-- A nonnegative bounded charge on any set is at most its total mass on `Set.univ`. -/
theorem apply_le_univ_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) (A : Set X) :
    μ A ≤ μ Set.univ := by
  by_cases hA : MeasurableSet A
  · exact mono_of_nonneg hμ hA MeasurableSet.univ (subset_univ A)
  · rw [μ.apply_not_measurable hA]
    exact hμ Set.univ MeasurableSet.univ

/-! #### Total-variation norm on `BoundedCharge` -/

/-- Total-variation norm `‖μ‖ = sup { μ(E) - μ(F) | E, F disjoint measurable }`. -/
instance : Norm (BoundedCharge X) where
  norm μ := sSup
    {r : ℝ | ∃ E F : Set X, MeasurableSet E ∧ MeasurableSet F ∧ Disjoint E F ∧ r = μ E - μ F}

private lemma tvSet_nonempty (μ : BoundedCharge X) :
    {r : ℝ | ∃ E F : Set X,
      MeasurableSet E ∧ MeasurableSet F ∧ Disjoint E F ∧ r = μ E - μ F}.Nonempty :=
  ⟨0, ∅, ∅, MeasurableSet.empty, MeasurableSet.empty, disjoint_empty _, by simp⟩

private lemma tvSet_bddAbove (μ : BoundedCharge X) :
    BddAbove {r : ℝ | ∃ E F : Set X,
      MeasurableSet E ∧ MeasurableSet F ∧ Disjoint E F ∧ r = μ E - μ F} := by
  obtain ⟨C, hC⟩ := μ.bounded
  refine ⟨2 * max 0 C, ?_⟩
  rintro r ⟨E, F, hE, hF, _, rfl⟩
  have h1 : μ E ≤ max 0 C := (le_abs_self _).trans ((hC E hE).trans (le_max_right 0 C))
  have h2 : -μ F ≤ max 0 C := (neg_le_abs _).trans ((hC F hF).trans (le_max_right 0 C))
  linarith

/-- Difference `μ E - μ F` for disjoint measurable `E, F` is bounded by `‖μ‖`. -/
theorem sub_le_norm (μ : BoundedCharge X) {E F : Set X} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hdisj : Disjoint E F) : μ E - μ F ≤ ‖μ‖ :=
  le_csSup (tvSet_bddAbove μ) ⟨E, F, hE, hF, hdisj, rfl⟩

/-- Nonnegativity of the total-variation norm. -/
theorem norm_nonneg' (μ : BoundedCharge X) : 0 ≤ ‖μ‖ := by
  have h := sub_le_norm μ MeasurableSet.empty MeasurableSet.empty (disjoint_empty _)
  simpa using h

/-- Characterization of upper bounds on the total-variation norm. -/
theorem norm_le_iff {μ : BoundedCharge X} {C : ℝ} :
    ‖μ‖ ≤ C ↔ ∀ E F : Set X, MeasurableSet E → MeasurableSet F → Disjoint E F →
      μ E - μ F ≤ C := by
  constructor
  · intro h E F hE hF hdisj
    exact (sub_le_norm μ hE hF hdisj).trans h
  · intro h
    refine csSup_le (tvSet_nonempty μ) ?_
    rintro r ⟨E, F, hE, hF, hdisj, rfl⟩
    exact h E F hE hF hdisj

/-- Pointwise bound `|μ A| ≤ ‖μ‖`. -/
theorem abs_apply_le_norm (μ : BoundedCharge X) (A : Set X) : |μ A| ≤ ‖μ‖ := by
  by_cases hA : MeasurableSet A
  · rw [abs_le]
    constructor
    · have h := sub_le_norm μ MeasurableSet.empty hA (empty_disjoint A)
      simp only [apply_empty, zero_sub] at h
      linarith
    · have h := sub_le_norm μ hA MeasurableSet.empty (disjoint_empty A)
      simp only [apply_empty, sub_zero] at h
      exact h
  · rw [μ.apply_not_measurable hA, abs_zero]
    exact norm_nonneg' μ

/-- For a finite family of pairwise disjoint measurable sets, `∑ |μ (A i)| ≤ ‖μ‖`. -/
theorem sum_abs_le_norm (μ : BoundedCharge X) {ι : Type*} (I : Finset ι)
    {A : ι → Set X} (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    ∑ i ∈ I, |μ (A i)| ≤ ‖μ‖ := by
  classical
  let Ip := I.filter fun i ↦ 0 ≤ μ (A i)
  let Im := I.filter fun i ↦ ¬ 0 ≤ μ (A i)
  let E := ⋃ i ∈ Ip, A i
  let F := ⋃ i ∈ Im, A i
  have hE : MeasurableSet E :=
    Finset.measurableSet_biUnion Ip fun i hi ↦ hA i (Finset.mem_of_mem_filter i hi)
  have hF : MeasurableSet F :=
    Finset.measurableSet_biUnion Im fun i hi ↦ hA i (Finset.mem_of_mem_filter i hi)
  have hdisj_EF : Disjoint E F := by
    rw [Set.disjoint_iUnion₂_left]
    intro i hi
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    have hiI : i ∈ I := Finset.mem_of_mem_filter i hi
    have hjI : j ∈ I := Finset.mem_of_mem_filter j hj
    have hne : i ≠ j := by
      intro heq
      subst heq
      exact (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hi).2
    exact hdisj hiI hjI hne
  have hμE : μ E = ∑ i ∈ Ip, μ (A i) :=
    μ.apply_biUnion_finset Ip (fun i hi ↦ hA i (Finset.mem_of_mem_filter i hi))
      (hdisj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  have hμF : μ F = ∑ i ∈ Im, μ (A i) :=
    μ.apply_biUnion_finset Im (fun i hi ↦ hA i (Finset.mem_of_mem_filter i hi))
      (hdisj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  have hsum : ∑ i ∈ I, |μ (A i)| = μ E - μ F := by
    rw [hμE, hμF, ← Finset.sum_filter_add_sum_filter_not I (fun i ↦ 0 ≤ μ (A i))]
    have hp : ∑ i ∈ Ip, |μ (A i)| = ∑ i ∈ Ip, μ (A i) :=
      Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.1 hi).2
    have hm : ∑ i ∈ Im, |μ (A i)| = -∑ i ∈ Im, μ (A i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ abs_of_neg (lt_of_not_ge (Finset.mem_filter.1 hi).2)
    rw [hp, hm, sub_eq_add_neg]
  rw [hsum]
  exact sub_le_norm μ hE hF hdisj_EF

private lemma norm_zero' : ‖(0 : BoundedCharge X)‖ = 0 :=
  le_antisymm (norm_le_iff.2 fun _ _ _ _ _ ↦ by simp) (norm_nonneg' 0)

private lemma norm_neg' (μ : BoundedCharge X) : ‖-μ‖ = ‖μ‖ := by
  refine le_antisymm ?_ ?_
  · refine norm_le_iff.2 fun E F hE hF hd ↦ ?_
    have h := sub_le_norm μ hF hE hd.symm
    simp only [neg_apply]
    linarith
  · refine norm_le_iff.2 fun E F hE hF hd ↦ ?_
    have h := sub_le_norm (-μ) hF hE hd.symm
    simp only [neg_apply] at h
    linarith

private lemma norm_add_le' (μ ν : BoundedCharge X) : ‖μ + ν‖ ≤ ‖μ‖ + ‖ν‖ :=
  norm_le_iff.2 fun E F hE hF hd ↦ by
    have h1 := sub_le_norm μ hE hF hd
    have h2 := sub_le_norm ν hE hF hd
    simp only [add_apply]
    linarith

instance : NormedAddCommGroup (BoundedCharge X) where
  dist_self μ := by
    change ‖-μ + μ‖ = 0
    rw [neg_add_cancel]
    exact norm_zero'
  dist_comm μ ν := by
    change ‖-μ + ν‖ = ‖-ν + μ‖
    have h : -μ + ν = -(-ν + μ) := by abel
    rw [h, norm_neg']
  dist_triangle μ ν ρ := by
    change ‖-μ + ρ‖ ≤ ‖-μ + ν‖ + ‖-ν + ρ‖
    have heq : -μ + ρ = (-μ + ν) + (-ν + ρ) := by abel
    rw [heq]
    exact norm_add_le' _ _
  eq_of_dist_eq_zero {μ ν} h := by
    change ‖-μ + ν‖ = 0 at h
    ext A _
    have hle : |(-μ + ν) A| ≤ 0 := h ▸ abs_apply_le_norm (-μ + ν) A
    have hz : (-μ + ν) A = 0 := abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
    simp only [add_apply, neg_apply] at hz
    exact neg_add_eq_zero.1 hz
  dist_eq _ _ := rfl

instance : NormedSpace ℝ (BoundedCharge X) where
  norm_smul_le c μ := norm_le_iff.2 fun E F hE hF hd ↦ by
    simp only [smul_apply, Real.norm_eq_abs]
    rw [← mul_sub]
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (sub_le_norm μ hE hF hd) hc
    · rw [abs_of_nonpos hc]
      have h := sub_le_norm μ hF hE hd.symm
      nlinarith

/-- For a nonnegative bounded charge, its total-variation norm equals its total mass on
`Set.univ`. -/
theorem norm_eq_apply_univ_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) :
    ‖μ‖ = μ Set.univ := by
  refine le_antisymm ?_ ?_
  · refine norm_le_iff.2 fun E F hE hF _ ↦ ?_
    have h1 : μ E ≤ μ Set.univ := apply_le_univ_of_nonneg hμ E
    have h2 : 0 ≤ μ F := hμ F hF
    linarith
  · have h := sub_le_norm μ MeasurableSet.univ MeasurableSet.empty (disjoint_empty _)
    simpa using h

/-! #### Dirac charges and charges from finite measures -/

/-- The Dirac point-mass bounded charge concentrated at `x : X`. -/
def dirac (x : X) : BoundedCharge X where
  toFun A := by classical exact if MeasurableSet A ∧ x ∈ A then 1 else 0
  empty' := by simp
  not_measurable' A hA := by classical simp [hA]
  union' A B hA hB hdisj := by
    classical
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := disjoint_left.1 hdisj hxA
      simp [hA, hB, hA.union hB, hxA, hxB]
    · by_cases hxB : x ∈ B <;> simp [hA, hB, hA.union hB, hxA, hxB]
  bounded' := ⟨1, fun A _ ↦ by classical split_ifs <;> norm_num⟩

/-- Every Dirac charge is nonnegative. -/
theorem dirac_nonneg (x : X) : 0 ≤ dirac x := fun A _ ↦ by
  classical
  change 0 ≤ if MeasurableSet A ∧ x ∈ A then (1 : ℝ) else 0
  split_ifs <;> norm_num

/-- Evaluation of a Dirac charge on a measurable set containing `x`. -/
@[simp, grind =]
theorem dirac_apply_of_mem (x : X) {A : Set X} (hA : MeasurableSet A) (hx : x ∈ A) :
    dirac x A = 1 := by
  classical
  change (if MeasurableSet A ∧ x ∈ A then (1 : ℝ) else 0) = 1
  simp [hA, hx]

/-- Evaluation of a Dirac charge on any set not containing `x`. -/
@[simp, grind =]
theorem dirac_apply_of_notMem (x : X) {A : Set X} (hx : x ∉ A) : dirac x A = 0 := by
  classical
  change (if MeasurableSet A ∧ x ∈ A then (1 : ℝ) else 0) = 0
  simp [hx]

/-- Coercion of a finite measure `P` to a bounded charge. -/
def ofMeasure (P : Measure X) [IsFiniteMeasure P] : BoundedCharge X where
  toFun A := by classical exact if MeasurableSet A then P.real A else 0
  empty' := by simp
  not_measurable' A hA := by classical simp [hA]
  union' A B hA hB hdisj := by
    classical
    simp only [hA, hB, hA.union hB, ↓reduceIte]
    exact measureReal_union hdisj hB
  bounded' := ⟨P.real Set.univ, fun A _ ↦ by
    classical
    by_cases hA : MeasurableSet A
    · simp only [hA, ↓reduceIte]
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ A)
    · simp only [hA, ↓reduceIte, abs_zero]
      exact measureReal_nonneg⟩

/-- Evaluation of `BoundedCharge.ofMeasure` on a measurable set. -/
@[simp, grind =]
theorem ofMeasure_apply (P : Measure X) [IsFiniteMeasure P] {A : Set X} (hA : MeasurableSet A) :
    ofMeasure P A = P.real A := by
  classical
  change (if MeasurableSet A then P.real A else 0) = P.real A
  simp [hA]

/-- `BoundedCharge.ofMeasure P` is nonnegative. -/
theorem ofMeasure_nonneg (P : Measure X) [IsFiniteMeasure P] : 0 ≤ ofMeasure P :=
  fun A hA ↦ by rw [ofMeasure_apply P hA]; exact measureReal_nonneg

/-! #### Countable additivity and conversion to a measure -/

/-- A bounded charge is countably additive when it satisfies countable additivity on every
pairwise disjoint sequence of measurable sets. -/
structure IsCountablyAdditive (μ : BoundedCharge X) : Prop where
  /-- Countable additivity in the form of `HasSum`. -/
  hasSum : ∀ {f : ℕ → Set X}, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) →
    HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n))

/-- Every charge coming from a finite measure is countably additive. -/
theorem isCountablyAdditive_ofMeasure (P : Measure X) [IsFiniteMeasure P] :
    (ofMeasure P).IsCountablyAdditive where
  hasSum {f} hf hdisj := by
    have hU : MeasurableSet (⋃ n, f n) := MeasurableSet.iUnion hf
    simp_rw [ofMeasure_apply P (hf _), ofMeasure_apply P hU, Measure.real]
    rw [measure_iUnion hdisj hf]
    have hfin : (∑' n, P (f n)) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hf]
      exact measure_ne_top P _
    rw [ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top P (f n))]
    exact ENNReal.hasSum_toReal hfin

/-- Convert a nonnegative countably additive bounded charge to a `Measure X`. -/
def toMeasure {μ : BoundedCharge X} (hμ : 0 ≤ μ) (hca : μ.IsCountablyAdditive) : Measure X :=
  Measure.ofMeasurable (fun s _ ↦ ENNReal.ofReal (μ s))
    (by simp)
    (fun f hf hdisj ↦ by
      have hsum := hca.hasSum hf hdisj
      rw [← hsum.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hμ _ (hf n)) hsum.summable)

/-- Evaluation of `toMeasure` on a measurable set. -/
@[simp]
theorem toMeasure_apply {μ : BoundedCharge X} (hμ : 0 ≤ μ) (hca : μ.IsCountablyAdditive)
    {A : Set X} (hA : MeasurableSet A) :
    toMeasure hμ hca A = ENNReal.ofReal (μ A) :=
  Measure.ofMeasurable_apply A hA

/-- `toMeasure` of a nonnegative countably additive bounded charge is a finite measure. -/
theorem isFiniteMeasure_toMeasure {μ : BoundedCharge X} (hμ : 0 ≤ μ)
    (hca : μ.IsCountablyAdditive) : IsFiniteMeasure (toMeasure hμ hca) :=
  ⟨by rw [toMeasure_apply hμ hca MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

/-- Round-trip identity: `toMeasure` recovers a finite measure `P` from `ofMeasure P`. -/
@[simp]
theorem toMeasure_ofMeasure (P : Measure X) [IsFiniteMeasure P] :
    toMeasure (ofMeasure_nonneg P) (isCountablyAdditive_ofMeasure P) = P := by
  ext A hA
  rw [toMeasure_apply (ofMeasure_nonneg P) (isCountablyAdditive_ofMeasure P) hA,
    ofMeasure_apply P hA, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P A)]

end BoundedCharge

end MeasureTheory

end

end

public section

noncomputable section

namespace MeasureTheory

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace BoundedCharge

section Duality

variable {X : Type*} [MeasurableSpace X]

private abbrev MeasSetSub (X : Type*) [MeasurableSpace X] := {A : Set X // MeasurableSet A}

private def simpleToBorel : (MeasSetSub X →₀ ℝ) →ₗ[ℝ] BoundedBorelMap X ℝ :=
  Finsupp.linearCombination ℝ fun p : MeasSetSub X ↦ BoundedBorelMap.indicator p.1 p.2

private lemma simpleToBorel_single (A : Set X) (hA : MeasurableSet A) :
    simpleToBorel (Finsupp.single ⟨A, hA⟩ (1 : ℝ)) = BoundedBorelMap.indicator A hA := by
  simp [simpleToBorel]

private def simpleChargeEval (μ : BoundedCharge X) : (MeasSetSub X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun p : MeasSetSub X ↦ μ p.1

private lemma simpleChargeEval_single (μ : BoundedCharge X) (A : Set X) (hA : MeasurableSet A) :
    simpleChargeEval μ (Finsupp.single ⟨A, hA⟩ (1 : ℝ)) = μ A := by
  simp [simpleChargeEval]

private lemma simpleToBorel_apply (g : MeasSetSub X →₀ ℝ) (x : X) :
    simpleToBorel g x = ∑ p ∈ g.support, g p * BoundedBorelMap.indicator p.1 p.2 x := by
  rw [simpleToBorel, Finsupp.linearCombination_apply, Finsupp.sum, BoundedBorelMap.finset_sum_apply]
  rfl

/-- Every bounded Borel function `f : BoundedBorelMap X ℝ` is uniformly approximated within
`1 / (n + 1)` by a finite linear combination of measurable indicators. -/
private lemma exists_simple_approx (f : BoundedBorelMap X ℝ) (n : ℕ) :
    ∃ g : MeasSetSub X →₀ ℝ,
      ((∀ x, 0 ≤ f x) → ∀ p ∈ g.support, 0 ≤ g p) ∧
      ‖f - simpleToBorel g‖ ≤ 1 / ((n : ℝ) + 1) := by
  classical
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let M : ℕ := Nat.ceil (‖f‖ / δ)
  let I : Finset ℤ := Finset.Icc (-(M + 1 : ℤ)) (M + 1)
  let S : ℤ → Set X := fun k ↦ {x | (k : ℝ) * δ ≤ f x ∧ f x < ((k + 1 : ℤ) : ℝ) * δ}
  have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun k ↦
    (f.measurable measurableSet_Ici).inter (f.measurable measurableSet_Iio)
  let g : MeasSetSub X →₀ ℝ :=
    ∑ k ∈ I, if 0 ≤ (k : ℝ) * δ ∨ ¬ (∀ x, 0 ≤ f x) then
      Finsupp.single ⟨S k, hS_meas k⟩ ((k : ℝ) * δ)
    else 0
  refine ⟨g, ?_, ?_⟩
  · intro hf0 p _
    have hcoeff : g p = ∑ k ∈ I,
        (if 0 ≤ (k : ℝ) * δ ∨ ¬ (∀ x, 0 ≤ f x) then
          Finsupp.single ⟨S k, hS_meas k⟩ ((k : ℝ) * δ)
        else 0) p := by
      simp [g]
    rw [hcoeff]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · have hk0 : 0 ≤ (k : ℝ) * δ := hk.resolve_right (not_not.2 hf0)
      by_cases hpeq : (⟨S k, hS_meas k⟩ : MeasSetSub X) = p
      · subst hpeq; simp [hk0]
      · simp [hpeq]
    · simp
  · refine (BoundedBorelMap.norm_le hδ_pos.le).2 fun x ↦ ?_
    have hfx_le : |f x| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    have hM_ge : ‖f‖ ≤ (M : ℝ) * δ := by
      have h1 : ‖f‖ / δ ≤ (M : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ hδ_pos).1 h1
    let k₀ : ℤ := Int.floor (f x / δ)
    have hk₀_le : (k₀ : ℝ) * δ ≤ f x := (le_div_iff₀ hδ_pos).1 (Int.floor_le _)
    have hk₀_lt : f x < ((k₀ + 1 : ℤ) : ℝ) * δ := by
      have hlt : f x / δ < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      push_cast
      exact (div_lt_iff₀ hδ_pos).1 hlt
    have hk₀_mem : k₀ ∈ I := by
      rw [Finset.mem_Icc]
      have hlo : -((M : ℝ) + 1) < (k₀ : ℝ) := by
        have h1 : -((M : ℝ) * δ) ≤ f x := by linarith [(abs_le.1 hfx_le).1]
        have h2 : -(M : ℝ) ≤ f x / δ := (le_div_iff₀ hδ_pos).2 (by linarith)
        have h3 : f x / δ < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
        linarith
      have hhi : (k₀ : ℝ) ≤ (M : ℝ) + 1 := by
        have h1 : f x ≤ (M : ℝ) * δ := (abs_le.1 hfx_le).2.trans hM_ge
        have h2 : f x / δ ≤ (M : ℝ) := (div_le_iff₀ hδ_pos).2 h1
        have h3 : (k₀ : ℝ) ≤ f x / δ := Int.floor_le _
        linarith
      constructor
      · have hlo' : (-(M + 1 : ℤ) : ℝ) < (k₀ : ℝ) := by push_cast; linarith
        exact le_of_lt (by exact_mod_cast hlo')
      · have hhi' : (k₀ : ℝ) ≤ ((M + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast hhi'
    have hval_eval : simpleToBorel g x = (k₀ : ℝ) * δ := by
      have hmap : simpleToBorel g = ∑ k ∈ I,
          simpleToBorel (if 0 ≤ (k : ℝ) * δ ∨ ¬ (∀ y, 0 ≤ f y) then
            Finsupp.single ⟨S k, hS_meas k⟩ ((k : ℝ) * δ)
          else 0) := map_sum simpleToBorel _ _
      rw [hmap, BoundedBorelMap.finset_sum_apply]
      rw [Finset.sum_eq_single k₀]
      · have hcond : 0 ≤ (k₀ : ℝ) * δ ∨ ¬ (∀ y, 0 ≤ f y) := by
          by_cases hf0 : ∀ y, 0 ≤ f y
          · left
            have h0 : 0 ≤ f x / δ := div_nonneg (hf0 x) hδ_pos.le
            have hk0_nn : (0 : ℤ) ≤ k₀ := Int.floor_nonneg.2 h0
            exact mul_nonneg (by exact_mod_cast hk0_nn) hδ_pos.le
          · exact Or.inr hf0
        simp only [hcond, ↓reduceIte, simpleToBorel, Finsupp.linearCombination_single,
          BoundedBorelMap.smul_apply, smul_eq_mul, BoundedBorelMap.indicator_apply]
        rw [Set.indicator_of_mem (show x ∈ S k₀ from ⟨hk₀_le, hk₀_lt⟩), Pi.one_apply, mul_one]
      · intro k _ hne
        split_ifs with hc
        · simp only [simpleToBorel, Finsupp.linearCombination_single, BoundedBorelMap.smul_apply,
            smul_eq_mul, BoundedBorelMap.indicator_apply]
          have hnot : x ∉ S k := by
            rintro ⟨h1, h2⟩
            have h1' : (k : ℝ) ≤ f x / δ := (le_div_iff₀ hδ_pos).2 h1
            have h2' : f x / δ < (k : ℝ) + 1 := by
              push_cast at h2; exact (div_lt_iff₀ hδ_pos).2 h2
            have heq : k = k₀ := (Int.floor_eq_iff.2 ⟨h1', h2'⟩).symm
            exact hne heq
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · rw [map_zero, BoundedBorelMap.zero_apply]
      · intro hnot; exact absurd hk₀_mem hnot
    rw [BoundedBorelMap.sub_apply, hval_eval, Real.norm_eq_abs, abs_le]
    push_cast at hk₀_lt
    constructor <;> linarith

private lemma denseRange_simpleToBorel : DenseRange (simpleToBorel (X := X)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨g, _, hle⟩ := exists_simple_approx f n
  refine ⟨g, ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hle hn

/-- Venn-diagram norm bound: `|∑ c_i μ(A_i)| ≤ ‖μ‖ * ‖∑ c_i 1_{A_i}‖`. -/
private lemma norm_simpleChargeEval_le (μ : BoundedCharge X) (g : MeasSetSub X →₀ ℝ) :
    ‖simpleChargeEval μ g‖ ≤ ‖μ‖ * ‖simpleToBorel g‖ := by
  classical
  let s := g.support
  -- Build the Venn-diagram atoms indexed by subsets `T ⊆ s` (`s.powerset`).
  let atom : Finset (MeasSetSub X) → Set X := fun T ↦
    (⋂ p ∈ T, p.1) ∩ (⋂ p ∈ s \ T, (p.1)ᶜ)
  have hatom_meas : ∀ T ∈ s.powerset, MeasurableSet (atom T) := fun T _ ↦
    (Finset.measurableSet_biInter T fun p _ ↦ p.2).inter
      (Finset.measurableSet_biInter (s \ T) fun p _ ↦ p.2.compl)
  have hatom_disj : (s.powerset : Set (Finset (MeasSetSub X))).PairwiseDisjoint atom := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    change Disjoint (atom T₁) (atom T₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext p
    constructor
    · intro hp₁
      by_contra hp₂
      have hp_diff : p ∈ s \ T₂ := Finset.mem_sdiff.2 ⟨hT₁ hp₁, hp₂⟩
      exact (Set.mem_iInter₂.1 hx₂.2 p hp_diff) (Set.mem_iInter₂.1 hx₁.1 p hp₁)
    · intro hp₂
      by_contra hp₁
      have hp_diff : p ∈ s \ T₁ := Finset.mem_sdiff.2 ⟨hT₂ hp₂, hp₁⟩
      exact (Set.mem_iInter₂.1 hx₁.2 p hp_diff) (Set.mem_iInter₂.1 hx₂.1 p hp₂)
  have hp_decomp : ∀ p ∈ s,
      p.1 = ⋃ T ∈ s.powerset.filter (fun T ↦ p ∈ T), atom T := by
    intro p hp
    ext x
    constructor
    · intro hxp
      let Tx : Finset (MeasSetSub X) := s.filter fun q ↦ x ∈ q.1
      refine Set.mem_iUnion₂.2 ⟨Tx, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
          Finset.mem_filter.2 ⟨hp, hxp⟩⟩
      · refine ⟨Set.mem_iInter₂.2 fun q hq ↦ (Finset.mem_filter.1 hq).2,
          Set.mem_iInter₂.2 fun q hq ↦ ?_⟩
        have hqs : q ∈ s := (Finset.mem_sdiff.1 hq).1
        have hqnot : q ∉ Tx := (Finset.mem_sdiff.1 hq).2
        intro hxq
        exact hqnot (Finset.mem_filter.2 ⟨hqs, hxq⟩)
    · intro hx
      obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iInter₂.1 hxT.1 p (Finset.mem_filter.1 hT).2
  have hμp : ∀ p ∈ s, μ p.1 = ∑ T ∈ s.powerset.filter (fun T ↦ p ∈ T), μ (atom T) := by
    intro p hp
    rw [hp_decomp p hp]
    exact μ.apply_biUnion_finset _
      (fun T hT ↦ hatom_meas T (Finset.mem_of_mem_filter T hT))
      (hatom_disj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)))
  have heval_eq :
      simpleChargeEval μ g = ∑ T ∈ s.powerset, (∑ p ∈ T, g p) * μ (atom T) := by
    change ∑ p ∈ s, g p * μ p.1 = _
    calc ∑ p ∈ s, g p * μ p.1
        = ∑ p ∈ s, ∑ T ∈ s.powerset.filter (fun T ↦ p ∈ T), g p * μ (atom T) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [hμp p hp, Finset.mul_sum]
      _ = ∑ p ∈ s, ∑ T ∈ s.powerset, if p ∈ T then g p * μ (atom T) else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_filter]
      _ = ∑ T ∈ s.powerset, ∑ p ∈ s, if p ∈ T then g p * μ (atom T) else 0 :=
            Finset.sum_comm
      _ = ∑ T ∈ s.powerset, (∑ p ∈ T, g p) * μ (atom T) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_mul]
            have hfilt : s.filter (fun p ↦ p ∈ T) = T := by
              ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hp ↦ Finset.mem_powerset.1 hT hp
            rw [hfilt]
  have hterm_le : ∀ T ∈ s.powerset,
      |(∑ p ∈ T, g p) * μ (atom T)| ≤ ‖simpleToBorel g‖ * |μ (atom T)| := by
    intro T hT
    rw [abs_mul]
    by_cases hne : (atom T).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hval : simpleToBorel g x = ∑ p ∈ T, g p := by
        rw [simpleToBorel_apply]
        have hTsub : T ⊆ s := Finset.mem_powerset.1 hT
        calc ∑ p ∈ s, g p * BoundedBorelMap.indicator p.1 p.2 x
            = ∑ p ∈ s, if p ∈ T then g p else 0 := by
                refine Finset.sum_congr rfl fun p hp ↦ ?_
                by_cases hpT : p ∈ T
                · have hxp : x ∈ p.1 := Set.mem_iInter₂.1 hx.1 p hpT
                  simp [hpT, hxp]
                · have hxnot : x ∉ p.1 :=
                    Set.mem_iInter₂.1 hx.2 p (Finset.mem_sdiff.2 ⟨hp, hpT⟩)
                  simp [hpT, hxnot]
          _ = ∑ p ∈ T, g p := by
                rw [← Finset.sum_filter]
                congr 1
                ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hp ↦ hTsub hp
      have hle : |∑ p ∈ T, g p| ≤ ‖simpleToBorel g‖ := by
        rw [← hval]
        simpa [Real.norm_eq_abs] using (simpleToBorel g).norm_coe_le_norm x
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, apply_empty, abs_zero, mul_zero, mul_zero]
  rw [Real.norm_eq_abs, heval_eq]
  calc |∑ T ∈ s.powerset, (∑ p ∈ T, g p) * μ (atom T)|
      ≤ ∑ T ∈ s.powerset, |(∑ p ∈ T, g p) * μ (atom T)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ s.powerset, ‖simpleToBorel g‖ * |μ (atom T)| := Finset.sum_le_sum hterm_le
    _ = ‖simpleToBorel g‖ * ∑ T ∈ s.powerset, |μ (atom T)| := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖simpleToBorel g‖ * ‖μ‖ :=
        mul_le_mul_of_nonneg_left (sum_abs_le_norm μ s.powerset hatom_meas hatom_disj)
          (norm_nonneg _)
    _ = ‖μ‖ * ‖simpleToBorel g‖ := mul_comm _ _

private def integralCLM (μ : BoundedCharge X) : StrongDual ℝ (BoundedBorelMap X ℝ) :=
  (simpleChargeEval μ).extendOfNorm simpleToBorel

private lemma integralCLM_indicator (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    integralCLM μ (BoundedBorelMap.indicator A hA) = μ A := by
  rw [← simpleToBorel_single A hA, integralCLM,
    LinearMap.extendOfNorm_eq denseRange_simpleToBorel ⟨‖μ‖, norm_simpleChargeEval_le μ⟩,
    simpleChargeEval_single]

private lemma norm_integralCLM_eq (μ : BoundedCharge X) : ‖integralCLM μ‖ = ‖μ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f ↦ ?_
    exact LinearMap.norm_extendOfNorm_apply_le denseRange_simpleToBorel ‖μ‖
      (norm_simpleChargeEval_le μ) f
  · refine norm_le_iff.2 fun E F hE hF hdisj ↦ ?_
    let f : BoundedBorelMap X ℝ :=
      BoundedBorelMap.indicator E hE - BoundedBorelMap.indicator F hF
    have hfeval : integralCLM μ f = μ E - μ F := by
      simp only [f, map_sub, integralCLM_indicator]
    have hle : |integralCLM μ f| ≤ ‖integralCLM μ‖ * ‖f‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (integralCLM μ) f
    calc μ E - μ F = integralCLM μ f := hfeval.symm
      _ ≤ |integralCLM μ f| := le_abs_self _
      _ ≤ ‖integralCLM μ‖ * ‖f‖ := hle
      _ ≤ ‖integralCLM μ‖ * 1 :=
          mul_le_mul_of_nonneg_left
            (BoundedBorelMap.norm_indicator_sub_indicator_le_one hE hF hdisj) (norm_nonneg _)
      _ = ‖integralCLM μ‖ := mul_one _

private lemma integralCLM_add (μ ν : BoundedCharge X) :
    integralCLM (μ + ν) = integralCLM μ + integralCLM ν := by
  change (simpleChargeEval (μ + ν)).extendOfNorm simpleToBorel = integralCLM μ + integralCLM ν
  refine LinearMap.extendOfNorm_unique denseRange_simpleToBorel ‖μ + ν‖
    (norm_simpleChargeEval_le (μ + ν)) (integralCLM μ + integralCLM ν) ?_
  apply Finsupp.lhom_ext'
  rintro ⟨A, hA⟩
  ext
  simp [LinearMap.comp_apply, Finsupp.lsingle_apply, simpleToBorel_single,
    integralCLM_indicator, simpleChargeEval_single]

private lemma integralCLM_smul (c : ℝ) (μ : BoundedCharge X) :
    integralCLM (c • μ) = c • integralCLM μ := by
  change (simpleChargeEval (c • μ)).extendOfNorm simpleToBorel = c • integralCLM μ
  refine LinearMap.extendOfNorm_unique denseRange_simpleToBorel ‖c • μ‖
    (norm_simpleChargeEval_le (c • μ)) (c • integralCLM μ) ?_
  apply Finsupp.lhom_ext'
  rintro ⟨A, hA⟩
  ext
  simp [LinearMap.comp_apply, Finsupp.lsingle_apply, simpleToBorel_single,
    integralCLM_indicator, simpleChargeEval_single]

private def dualEquivSymmFun (L : StrongDual ℝ (BoundedBorelMap X ℝ)) : BoundedCharge X where
  toFun A := by
    classical exact if hA : MeasurableSet A then L (BoundedBorelMap.indicator A hA) else 0
  empty' := by simp
  not_measurable' A hA := by classical simp [hA]
  union' A B hA hB hdisj := by
    classical
    simp only [hA, hB, hA.union hB, ↓reduceDIte]
    rw [BoundedBorelMap.indicator_union_of_disjoint hA hB hdisj, map_add]
  bounded' := ⟨‖L‖, fun A hA ↦ by
    classical
    simp only [hA, ↓reduceDIte]
    calc |L (BoundedBorelMap.indicator A hA)|
        ≤ ‖L‖ * ‖BoundedBorelMap.indicator A hA‖ := by
            simpa [Real.norm_eq_abs] using L.le_opNorm (BoundedBorelMap.indicator A hA)
      _ ≤ ‖L‖ * 1 :=
            mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_indicator_le_one A hA) (norm_nonneg L)
      _ = ‖L‖ := mul_one _⟩

private lemma dualEquivSymmFun_apply (L : StrongDual ℝ (BoundedBorelMap X ℝ))
    {A : Set X} (hA : MeasurableSet A) :
    dualEquivSymmFun L A = L (BoundedBorelMap.indicator A hA) := by
  classical
  change (if h : MeasurableSet A then L (BoundedBorelMap.indicator A h) else 0) = _
  simp [hA]

/-- **Dunford–Schwartz isometric duality**: the space `BoundedCharge X` of bounded finitely
additive signed charges is isometrically isomorphic to `StrongDual ℝ (BoundedBorelMap X ℝ)`. -/
def dualEquiv : BoundedCharge X ≃ₗᵢ[ℝ] StrongDual ℝ (BoundedBorelMap X ℝ) where
  toFun := integralCLM
  map_add' := integralCLM_add
  map_smul' := integralCLM_smul
  invFun := dualEquivSymmFun
  left_inv μ := by
    ext A hA
    rw [dualEquivSymmFun_apply _ hA, integralCLM_indicator]
  right_inv L := by
    change (simpleChargeEval (dualEquivSymmFun L)).extendOfNorm simpleToBorel = L
    refine LinearMap.extendOfNorm_unique denseRange_simpleToBorel ‖dualEquivSymmFun L‖
      (norm_simpleChargeEval_le (dualEquivSymmFun L)) L ?_
    apply Finsupp.lhom_ext'
    rintro ⟨A, hA⟩
    ext
    simp [LinearMap.comp_apply, Finsupp.lsingle_apply, simpleToBorel_single,
      simpleChargeEval_single, dualEquivSymmFun_apply _ hA]
  norm_map' := norm_integralCLM_eq

/-- Integral of a bounded Borel function with respect to a bounded charge. -/
@[expose] def integral (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) : ℝ :=
  dualEquiv μ f

/-- Definitional unfolding of `BoundedCharge.integral`. -/
theorem integral_def (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    μ.integral f = dualEquiv μ f := rfl

/-- Evaluation of `BoundedCharge.dualEquiv` in terms of `BoundedCharge.integral`. -/
theorem dualEquiv_apply (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    dualEquiv μ f = μ.integral f := rfl

/-- Evaluation of `BoundedCharge.dualEquiv.symm` on a measurable set. -/
theorem dualEquiv_symm_apply (L : StrongDual ℝ (BoundedBorelMap X ℝ))
    {A : Set X} (hA : MeasurableSet A) :
    dualEquiv.symm L A = L (BoundedBorelMap.indicator A hA) :=
  dualEquivSymmFun_apply L hA

/-- Integral of `0` is `0`. -/
@[simp]
theorem integral_zero (μ : BoundedCharge X) : μ.integral 0 = 0 :=
  map_zero (dualEquiv μ)

/-- Additivity of the charge integral in the integrand. -/
theorem integral_add (μ : BoundedCharge X) (f g : BoundedBorelMap X ℝ) :
    μ.integral (f + g) = μ.integral f + μ.integral g :=
  map_add (dualEquiv μ) f g

/-- Homogeneity of the charge integral in the integrand. -/
theorem integral_smul (μ : BoundedCharge X) (c : ℝ) (f : BoundedBorelMap X ℝ) :
    μ.integral (c • f) = c * μ.integral f :=
  map_smul (dualEquiv μ) c f

/-- Integral of an indicator equals the charge of the set. -/
@[simp]
theorem integral_indicator (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    μ.integral (BoundedBorelMap.indicator A hA) = μ A :=
  integralCLM_indicator μ hA

/-- Integral of a constant function `c` equals `c * μ Set.univ`. -/
@[simp]
theorem integral_const (μ : BoundedCharge X) (c : ℝ) :
    μ.integral (BoundedBorelMap.const c) = c * μ Set.univ := by
  have hconst : (BoundedBorelMap.const c : BoundedBorelMap X ℝ) =
      c • BoundedBorelMap.indicator Set.univ MeasurableSet.univ := by
    ext x; simp
  rw [hconst, integral_smul, integral_indicator]

/-- Additivity of the charge integral in the charge. -/
theorem add_integral (μ ν : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    (μ + ν).integral f = μ.integral f + ν.integral f := by
  simp [integral_def]

/-- Homogeneity of the charge integral in the charge. -/
theorem smul_integral (c : ℝ) (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    (c • μ).integral f = c * μ.integral f := by
  simp [integral_def]

/-- Integrating against a Dirac charge evaluates the function at the point. -/
@[simp]
theorem dirac_integral (x : X) (f : BoundedBorelMap X ℝ) :
    (dirac x).integral f = f x := by
  let evalCLM : StrongDual ℝ (BoundedBorelMap X ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun g ↦ by simpa [one_mul] using g.norm_coe_le_norm x)
  have heq : dualEquiv (dirac x) = evalCLM := by
    change (simpleChargeEval (dirac x)).extendOfNorm simpleToBorel = evalCLM
    refine LinearMap.extendOfNorm_unique denseRange_simpleToBorel ‖dirac x‖
      (norm_simpleChargeEval_le (dirac x)) evalCLM ?_
    apply Finsupp.lhom_ext'
    rintro ⟨A, hA⟩
    ext
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpleToBorel_single,
      simpleChargeEval_single]
    change BoundedBorelMap.indicator A hA x = dirac x A
    by_cases hx : x ∈ A
    · rw [BoundedBorelMap.indicator_apply, Set.indicator_of_mem hx, Pi.one_apply,
        dirac_apply_of_mem x hA hx]
    · rw [BoundedBorelMap.indicator_apply, Set.indicator_of_notMem hx,
        dirac_apply_of_notMem x hx]
  exact congrArg (fun L : StrongDual ℝ (BoundedBorelMap X ℝ) ↦ L f) heq

/-- Positivity of the integral with respect to a nonnegative bounded charge. -/
theorem integral_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) {f : BoundedBorelMap X ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.integral f := by
  choose g hg_nn hg_dist using fun n : ℕ ↦ exists_simple_approx f n
  have htend_f : Tendsto (fun n ↦ simpleToBorel (g n)) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖f - simpleToBorel (g n)‖
        ≤ 1 / ((n : ℝ) + 1) := hg_dist n
      _ ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      _ < ε := hN
  have htend_int : Tendsto (fun n ↦ μ.integral (simpleToBorel (g n))) atTop (𝓝 (μ.integral f)) :=
    (dualEquiv μ).continuous.continuousAt.tendsto.comp htend_f
  refine ge_of_tendsto htend_int (Eventually.of_forall fun n ↦ ?_)
  have hval : μ.integral (simpleToBorel (g n)) = simpleChargeEval μ (g n) :=
    LinearMap.extendOfNorm_eq denseRange_simpleToBorel ⟨‖μ‖, norm_simpleChargeEval_le μ⟩ (g n)
  rw [hval]
  change 0 ≤ ∑ p ∈ (g n).support, (g n) p * μ p.1
  exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (hg_nn n hf p hp) (hμ p.1 p.2)

/-- Monotonicity of the integral with respect to a nonnegative bounded charge. -/
theorem integral_mono {μ : BoundedCharge X} (hμ : 0 ≤ μ) {f g : BoundedBorelMap X ℝ}
    (hfg : ∀ x, f x ≤ g x) : μ.integral f ≤ μ.integral g := by
  have hsub : 0 ≤ μ.integral (g - f) :=
    integral_nonneg hμ fun x ↦ sub_nonneg.2 (hfg x)
  have hlin : μ.integral (g - f) = μ.integral g - μ.integral f := map_sub (dualEquiv μ) g f
  linarith

/-- For a nonnegative countably additive bounded charge, the charge integral coincides with the
Bochner integral against `toMeasure hμ hca`. -/
theorem integral_eq_bochner {μ : BoundedCharge X} (hμ : 0 ≤ μ) (hca : μ.IsCountablyAdditive)
    (f : BoundedBorelMap X ℝ) :
    μ.integral f = ∫ x, f x ∂(toMeasure hμ hca) := by
  let ν : Measure X := toMeasure hμ hca
  have : IsFiniteMeasure ν := isFiniteMeasure_toMeasure hμ hca
  have hint : ∀ g : BoundedBorelMap X ℝ, Integrable g ν := fun g ↦
    Integrable.of_bound g.measurable.aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
  let bochnerCLM : StrongDual ℝ (BoundedBorelMap X ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ x, g x ∂ν
        map_add' := fun g₁ g₂ ↦ MeasureTheory.integral_add (hint g₁) (hint g₂)
        map_smul' := fun c g ↦ by
          change ∫ x, c • g x ∂ν = c • ∫ x, g x ∂ν
          exact MeasureTheory.integral_smul c (g : X → ℝ) }
      (ν.real Set.univ)
      (fun g ↦ by
        calc ‖∫ x, g x ∂ν‖
            ≤ ∫ x, ‖g x‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, ‖g‖ ∂ν :=
              MeasureTheory.integral_mono (hint g).norm (integrable_const ‖g‖)
                fun x ↦ g.norm_coe_le_norm x
          _ = ν.real Set.univ * ‖g‖ := by rw [MeasureTheory.integral_const, smul_eq_mul])
  have heq : dualEquiv μ = bochnerCLM := by
    change (simpleChargeEval μ).extendOfNorm simpleToBorel = bochnerCLM
    refine LinearMap.extendOfNorm_unique denseRange_simpleToBorel ‖μ‖
      (norm_simpleChargeEval_le μ) bochnerCLM ?_
    apply Finsupp.lhom_ext'
    rintro ⟨A, hA⟩
    ext
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simpleToBorel_single,
      simpleChargeEval_single]
    change ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = μ A
    rw [MeasureTheory.integral_indicator hA, MeasureTheory.integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ, toMeasure_apply hμ hca hA,
      ENNReal.toReal_ofReal (hμ A hA)]
  exact congrArg (fun L : StrongDual ℝ (BoundedBorelMap X ℝ) ↦ L f) heq

end Duality

end BoundedCharge

end MeasureTheory

end

end
