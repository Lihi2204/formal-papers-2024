module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, "The pseudometric
   topology induced by upper asymptotic density", arXiv:2410.06559 (v1),
   https://arxiv.org/abs/2410.06559v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subadditive, Superadditive, and Conjugate Set Functions and Symmetric-Difference Spaces

Formalization of the directed index set `{(i, j) ∈ ℕ × ℕ : i ≤ j}` and the general set-function and
symmetric-difference pseudometric theory in Section 3 of Jonathan M. Keith, *The pseudometric
topology induced by upper asymptotic density* (`arXiv:2410.06559`):

1. **Measurable-set Boolean subalgebra and directed index helpers**:
   `MeasurableSpace.toBooleanSubalgebra` packages the measurable sets of a `MeasurableSpace X` as a
   `BooleanSubalgebra (Set X)` (agreeing with `⊤` for the discrete `MeasurableSpace`). The ordered
   pair type `{p : ℕ × ℕ // p.1 ≤ p.2}` is equipped with diamond-free `Inhabited` and
   `SemilatticeSup` instances, diagonal `Filter.atTop` cofinality, and `Finset.Icc` join, meet, and
   De Morgan identities.
2. **Subadditive, superadditive, co-subadditive, co-superadditive, and conjugate set functions**:
   `MeasureTheory.IsSubadditiveSetFun`, `MeasureTheory.IsSuperadditiveSetFun`,
   `MeasureTheory.IsCoSubadditiveSetFun`, `MeasureTheory.IsCoSuperadditiveSetFun`,
   `MeasureTheory.IsConjugateSetFunPair`, and `MeasureTheory.IsCountablySubadditiveSetFun` model
   `[0, 1]`-valued set functions on a field `ℱ : BooleanSubalgebra (Set X)`, together with
   indicator characterizations, monotonicity, finite join subadditivity, relative-complement bounds,
   and complement dualities `μ⁺(Aᶜ) = 1 - μ⁻(A)` and `μ⁻(Aᶜ) = 1 - μ⁺(A)`.
3. **Symmetric-difference pseudometric, σ-field completeness, and uniform continuity**:
   `MeasureTheory.SymmDiffSpace ℱ μ` equips `ℱ` with its Boolean algebra structure and the
   pseudometric `dist A B = μ (A ∆ B)` together with the complementation isometric equivalence,
   completeness for countably subadditive set functions on σ-fields, and `1`-Lipschitz / uniform
   continuity of `μ⁺` and `μ⁻`.
4. **Concrete non-additive conjugate witness**: `MeasureTheory.boolMaxUpperSetFun` and
   `MeasureTheory.boolMinLowerSetFun` form a countably subadditive / conjugate pair on
   `⊤ : BooleanSubalgebra (Set Bool)` exhibiting strict lower–upper gap and strict subadditivity on
   disjoint singletons.

## Main declarations

- `MeasurableSpace.toBooleanSubalgebra`, `MeasurableSpace.mem_toBooleanSubalgebra`,
  `MeasurableSpace.toBooleanSubalgebra_top`
- `MeasureTheory.instInhabitedOrderedNatPair`, `MeasureTheory.instSemilatticeSupOrderedNatPair`,
  `MeasureTheory.tendsto_diag_orderedNatPair_atTop`, `MeasureTheory.coe_finsetSup_Icc`,
  `MeasureTheory.coe_finsetInf_Icc`, `MeasureTheory.compl_finsetInf_Icc`,
  `MeasureTheory.compl_finsetSup_Icc`
- `MeasureTheory.indicator_one_le_add_iff`, `MeasureTheory.add_le_indicator_one_iff`,
  `MeasureTheory.coe_indicator_one_le_add_iff`, `MeasureTheory.add_le_coe_indicator_one_iff`,
  `MeasureTheory.indicator_one_le_tsum_iff`
- `MeasureTheory.IsSubadditiveSetFun`, `MeasureTheory.IsSuperadditiveSetFun`,
  `MeasureTheory.IsCoSubadditiveSetFun`, `MeasureTheory.IsCoSuperadditiveSetFun`,
  `MeasureTheory.IsConjugateSetFunPair`, `MeasureTheory.IsCountablySubadditiveSetFun`,
  `MeasureTheory.isCountablySubadditiveSetFun_iff_summable`
- `MeasureTheory.IsSubadditiveSetFun.mono`, `MeasureTheory.IsSuperadditiveSetFun.mono`,
  `MeasureTheory.IsSubadditiveSetFun.map_sup_le`,
  `MeasureTheory.IsSubadditiveSetFun.map_finsetSup_le`,
  `MeasureTheory.IsSubadditiveSetFun.map_symmDiff_triangle`,
  `MeasureTheory.IsCoSuperadditiveSetFun.map_sdiff_le`,
  `MeasureTheory.IsConjugateSetFunPair.map_compl_upper`,
  `MeasureTheory.IsConjugateSetFunPair.map_compl_lower`,
  `MeasureTheory.IsConjugateSetFunPair.lower_le_upper`,
  `MeasureTheory.IsConjugateSetFunPair.nontrivial`
- `MeasureTheory.SymmDiffSpace`, `MeasureTheory.SymmDiffSpace.orderIsoField`,
  `MeasureTheory.SymmDiffSpace.complIsometryEquiv`,
  `MeasureTheory.SymmDiffSpace.completeSpace_of_measurableSpace`,
  `MeasureTheory.SymmDiffSpace.completeSpace_top`
- `MeasureTheory.IsSubadditiveSetFun.abs_sub_le_symmDiff`,
  `MeasureTheory.IsCoSubadditiveSetFun.abs_sub_le_symmDiff`,
  `MeasureTheory.SymmDiffSpace.lipschitzWith_upper`,
  `MeasureTheory.SymmDiffSpace.uniformContinuous_upper`,
  `MeasureTheory.SymmDiffSpace.lipschitzWith_coSubadditive`,
  `MeasureTheory.SymmDiffSpace.uniformContinuous_coSubadditive`,
  `MeasureTheory.SymmDiffSpace.isClosed_setOf_eq`
- `MeasureTheory.boolMaxUpperSetFun`, `MeasureTheory.boolMinLowerSetFun`,
  `MeasureTheory.instIsCountablySubadditiveSetFunBoolMaxUpper`,
  `MeasureTheory.instIsConjugateSetFunPairBoolMaxMin`,
  `MeasureTheory.boolMaxMin_strict_gap_and_nonadditive`

## Source correspondence

`Keith_2024.tex`:
- Directed product order on `{(i, j) ∈ ℕ × ℕ : i ≤ j}` (lines 151–154):
  `MeasureTheory.instInhabitedOrderedNatPair`, `MeasureTheory.instSemilatticeSupOrderedNatPair`,
  `MeasureTheory.tendsto_diag_orderedNatPair_atTop`, `MeasureTheory.coe_finsetSup_Icc`,
  `MeasureTheory.coe_finsetInf_Icc`, `MeasureTheory.compl_finsetInf_Icc`,
  `MeasureTheory.compl_finsetSup_Icc`.
- `\label{sub_and_super}` (lines 231–276):
  `MeasureTheory.IsSubadditiveSetFun`, `MeasureTheory.IsSuperadditiveSetFun`,
  `MeasureTheory.IsCoSubadditiveSetFun`, `MeasureTheory.IsCoSuperadditiveSetFun`,
  `MeasureTheory.IsConjugateSetFunPair`, `MeasureTheory.IsSubadditiveSetFun.mono`,
  `MeasureTheory.IsSuperadditiveSetFun.mono`, `MeasureTheory.IsCountablySubadditiveSetFun`,
  `MeasureTheory.isCountablySubadditiveSetFun_iff_summable`.
- `\label{mu_plus_pseudometric}` (lines 280–289):
  `MeasureTheory.SymmDiffSpace`, `MeasureTheory.SymmDiffSpace.instPseudoMetricSpace`,
  `MeasureTheory.SymmDiffSpace.complIsometryEquiv`.
- `\label{countable_complete}` (lines 310–320):
  `MeasurableSpace.toBooleanSubalgebra`,
  `MeasureTheory.SymmDiffSpace.completeSpace_of_measurableSpace`,
  `MeasureTheory.SymmDiffSpace.completeSpace_top`.
- `\label{uniform_continuous}` (lines 328–343):
  `MeasureTheory.IsSubadditiveSetFun.abs_sub_le_symmDiff`,
  `MeasureTheory.IsCoSubadditiveSetFun.abs_sub_le_symmDiff`,
  `MeasureTheory.SymmDiffSpace.lipschitzWith_upper`,
  `MeasureTheory.SymmDiffSpace.uniformContinuous_upper`,
  `MeasureTheory.SymmDiffSpace.lipschitzWith_coSubadditive`,
  `MeasureTheory.SymmDiffSpace.uniformContinuous_coSubadditive`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ENNReal symmDiff Topology

/-! ### Measurable-set Boolean subalgebra -/

namespace MeasurableSpace

/-- The measurable sets of a measurable space `X` form a Boolean subalgebra of `Set X`. -/
def toBooleanSubalgebra (X : Type*) [MeasurableSpace X] : BooleanSubalgebra (Set X) where
  carrier := {A : Set X | MeasurableSet A}
  supClosed' _ hA _ hB := hA.union hB
  infClosed' _ hA _ hB := hA.inter hB
  compl_mem' hA := hA.compl
  bot_mem' := MeasurableSet.empty

/-- Definitional carrier formula for `MeasurableSpace.toBooleanSubalgebra`. -/
theorem toBooleanSubalgebra_def (X : Type*) [MeasurableSpace X] :
    (toBooleanSubalgebra X : Set (Set X)) = {A : Set X | MeasurableSet A} := rfl

@[simp, grind =]
theorem mem_toBooleanSubalgebra {X : Type*} [MeasurableSpace X] {A : Set X} :
    A ∈ toBooleanSubalgebra X ↔ MeasurableSet A := Iff.rfl

@[simp, grind =]
theorem toBooleanSubalgebra_top (X : Type*) :
    @toBooleanSubalgebra X ⊤ = (⊤ : BooleanSubalgebra (Set X)) :=
  BooleanSubalgebra.ext fun _ ↦ by simp [mem_toBooleanSubalgebra]

end MeasurableSpace

namespace MeasureTheory

/-! ### Directed index set `{p : ℕ × ℕ // p.1 ≤ p.2}` and `Finset.Icc` lattice identities -/

section OrderedNatPair

/-- The ordered index set `{p : ℕ × ℕ // p.1 ≤ p.2}` is inhabited by `(0, 0)`. -/
instance instInhabitedOrderedNatPair : Inhabited {p : ℕ × ℕ // p.1 ≤ p.2} :=
  ⟨⟨(0, 0), le_rfl⟩⟩

/-- Componentwise join makes `{p : ℕ × ℕ // p.1 ≤ p.2}` a join-semilattice under the product
order inherited from `ℕ × ℕ`. -/
instance instSemilatticeSupOrderedNatPair : SemilatticeSup {p : ℕ × ℕ // p.1 ≤ p.2} where
  sup p q := ⟨p.1 ⊔ q.1, sup_le_sup p.2 q.2⟩
  le_sup_left p q := le_sup_left (a := p.1) (b := q.1)
  le_sup_right p q := le_sup_right (a := p.1) (b := q.1)
  sup_le p q r hp hq := sup_le (a := p.1) (b := q.1) (c := r.1) hp hq

@[simp, grind =] theorem coe_default_orderedNatPair :
    ((default : {p : ℕ × ℕ // p.1 ≤ p.2}) : ℕ × ℕ) = (0, 0) := rfl

@[simp, norm_cast, grind =] theorem coe_sup_orderedNatPair (p q : {p : ℕ × ℕ // p.1 ≤ p.2}) :
    ((p ⊔ q : {p : ℕ × ℕ // p.1 ≤ p.2}) : ℕ × ℕ) = (p : ℕ × ℕ) ⊔ (q : ℕ × ℕ) := rfl

/-- The diagonal embedding `i ↦ (i, i)` tends to `Filter.atTop` on `{p : ℕ × ℕ // p.1 ≤ p.2}`. -/
theorem tendsto_diag_orderedNatPair_atTop :
    Tendsto (fun i : ℕ ↦ (⟨(i, i), le_rfl⟩ : {p : ℕ × ℕ // p.1 ≤ p.2})) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun ⟨⟨k, l⟩, hkl⟩ ↦ ⟨l, fun a ha ↦ ?_⟩
  exact ⟨hkl.trans ha, ha⟩

@[simp, norm_cast, grind =]
theorem val_symmDiff_booleanSubalgebra {α : Type*} [BooleanAlgebra α]
    {L : BooleanSubalgebra α} (a b : L) :
    ((a ∆ b : L) : α) = (a : α) ∆ (b : α) := rfl

@[simp, norm_cast, grind =]
theorem val_finsetSup_booleanSubalgebra {ι α : Type*} [BooleanAlgebra α]
    {L : BooleanSubalgebra α} (s : Finset ι) (f : ι → L) :
    ((s.sup f : L) : α) = s.sup (fun i ↦ (f i : α)) :=
  map_finset_sup L.subtype s f

@[simp, norm_cast, grind =]
theorem val_finsetInf_booleanSubalgebra {ι α : Type*} [BooleanAlgebra α]
    {L : BooleanSubalgebra α} (s : Finset ι) (f : ι → L) :
    ((s.inf f : L) : α) = s.inf (fun i ↦ (f i : α)) :=
  map_finset_inf L.subtype s f

/-- Coercion of a finite interval join `(Finset.Icc i j).sup seq` in `ℱ : BooleanSubalgebra (Set X)`
to `Set X` equals the bounded union `⋃ k ∈ Finset.Icc i j, (seq k : Set X)`. -/
theorem coe_finsetSup_Icc {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (seq : ℕ → ℱ) (i j : ℕ) :
    (((Finset.Icc i j).sup seq : ℱ) : Set X) = ⋃ k ∈ Finset.Icc i j, (seq k : Set X) := by
  rw [val_finsetSup_booleanSubalgebra, Finset.sup_set_eq_biUnion]

/-- Coercion of a finite interval meet `(Finset.Icc i j).inf seq` in `ℱ : BooleanSubalgebra (Set X)`
to `Set X` equals the bounded intersection `⋂ k ∈ Finset.Icc i j, (seq k : Set X)`. -/
theorem coe_finsetInf_Icc {X : Type*} {ℱ : BooleanSubalgebra (Set X)}
    (seq : ℕ → ℱ) (i j : ℕ) :
    (((Finset.Icc i j).inf seq : ℱ) : Set X) = ⋂ k ∈ Finset.Icc i j, (seq k : Set X) := by
  rw [val_finsetInf_booleanSubalgebra, Finset.inf_set_eq_iInter]

/-- De Morgan law for the complement of a `Finset.Icc` meet in any Boolean algebra. -/
theorem compl_finsetInf_Icc {B : Type*} [BooleanAlgebra B] (f : ℕ → B) (i j : ℕ) :
    ((Finset.Icc i j).inf f)ᶜ = (Finset.Icc i j).sup (fun k ↦ (f k)ᶜ) :=
  Finset.compl_inf (Finset.Icc i j) f

/-- De Morgan law for the complement of a `Finset.Icc` join in any Boolean algebra. -/
theorem compl_finsetSup_Icc {B : Type*} [BooleanAlgebra B] (f : ℕ → B) (i j : ℕ) :
    ((Finset.Icc i j).sup f)ᶜ = (Finset.Icc i j).inf (fun k ↦ (f k)ᶜ) :=
  Finset.compl_sup (Finset.Icc i j) f

end OrderedNatPair

/-! ### Indicator characterizations -/

section Indicators

variable {X : Type*}

/-- Pointwise domination `1_s ≤ 1_t + 1_u` of real indicator functions holds if and only if
`s ⊆ t ∪ u`. -/
theorem indicator_one_le_add_iff {s t u : Set X} :
    s.indicator (1 : X → ℝ) ≤ t.indicator 1 + u.indicator 1 ↔ s ⊆ t ∪ u := by
  refine ⟨fun h x hxs ↦ ?_, fun h x ↦ ?_⟩
  · by_contra hxtu
    have hx := h x
    simp only [Pi.add_apply, Pi.one_apply, indicator_of_mem hxs, mem_union, not_or] at hx hxtu
    rw [indicator_of_notMem hxtu.1, indicator_of_notMem hxtu.2] at hx
    linarith
  · simp only [Pi.add_apply]
    have ht : 0 ≤ t.indicator (1 : X → ℝ) x := by by_cases hxt : x ∈ t <;> simp [hxt]
    have hu : 0 ≤ u.indicator (1 : X → ℝ) x := by by_cases hxu : x ∈ u <;> simp [hxu]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, Pi.one_apply]
      rcases h hxs with hxt | hxu
      · rw [indicator_of_mem hxt, Pi.one_apply]
        linarith
      · rw [indicator_of_mem hxu, Pi.one_apply]
        linarith
    · rw [indicator_of_notMem hxs]
      linarith

/-- Pointwise domination `1_t + 1_u ≤ 1_s` of real indicator functions holds if and only if `t` and
`u` are disjoint and `t ∪ u ⊆ s`. -/
theorem add_le_indicator_one_iff {s t u : Set X} :
    t.indicator (1 : X → ℝ) + u.indicator 1 ≤ s.indicator 1 ↔ Disjoint t u ∧ t ∪ u ⊆ s := by
  refine ⟨fun h ↦ ⟨disjoint_left.mpr fun x hxt hxu ↦ ?_, fun x hx ↦ ?_⟩,
    fun ⟨hdisj, hsub⟩ x ↦ ?_⟩
  · have hx := h x
    have hs : s.indicator (1 : X → ℝ) x ≤ 1 := by
      by_cases hxs : x ∈ s <;> simp [hxs]
    simp only [Pi.add_apply, indicator_of_mem hxt, indicator_of_mem hxu, Pi.one_apply] at hx
    linarith
  · have hx' := h x
    have ht : 0 ≤ t.indicator (1 : X → ℝ) x := by by_cases hxt : x ∈ t <;> simp [hxt]
    have hu : 0 ≤ u.indicator (1 : X → ℝ) x := by by_cases hxu : x ∈ u <;> simp [hxu]
    by_contra hxs
    simp only [Pi.add_apply, indicator_of_notMem hxs] at hx'
    rcases hx with hxt | hxu
    · rw [indicator_of_mem hxt, Pi.one_apply] at hx'
      linarith
    · rw [indicator_of_mem hxu, Pi.one_apply] at hx'
      linarith
  · simp only [Pi.add_apply]
    have hs : 0 ≤ s.indicator (1 : X → ℝ) x := by by_cases hxs : x ∈ s <;> simp [hxs]
    by_cases hxt : x ∈ t
    · have hxu : x ∉ u := disjoint_left.mp hdisj hxt
      have hxs : x ∈ s := hsub (Or.inl hxt)
      simp [hxt, hxu, hxs]
    · by_cases hxu : x ∈ u
      · have hxs : x ∈ s := hsub (Or.inr hxu)
        simp [hxt, hxu, hxs]
      · simp [hxt, hxu, hs]

@[simp, grind =]
theorem coe_indicator_one_le_add_iff {ℱ : BooleanSubalgebra (Set X)} {A B C : ℱ} :
    (A : Set X).indicator (1 : X → ℝ) ≤ (B : Set X).indicator 1 + (C : Set X).indicator 1 ↔
      A ≤ B ⊔ C :=
  indicator_one_le_add_iff

@[simp, grind =]
theorem add_le_coe_indicator_one_iff {ℱ : BooleanSubalgebra (Set X)} {A B C : ℱ} :
    (B : Set X).indicator (1 : X → ℝ) + (C : Set X).indicator 1 ≤ (A : Set X).indicator 1 ↔
      Disjoint B C ∧ B ⊔ C ≤ A := by
  rw [add_le_indicator_one_iff]
  refine and_congr ?_ Iff.rfl
  rw [disjoint_iff, disjoint_iff, ← Subtype.coe_inj]
  rfl

/-- Pointwise domination `1_s ≤ ∑' k, 1_{seq k}` in `ℝ≥0∞` holds if and only if `s ⊆ ⋃ k, seq k`. -/
theorem indicator_one_le_tsum_iff {s : Set X} {seq : ℕ → Set X} :
    s.indicator (1 : X → ℝ≥0∞) ≤ ∑' k, (seq k).indicator (1 : X → ℝ≥0∞) ↔ s ⊆ ⋃ k, seq k := by
  refine ⟨fun h x hxs ↦ ?_, fun h x ↦ ?_⟩
  · by_contra hxU
    have hx := h x
    rw [ENNReal.tsum_apply] at hx
    simp only [mem_iUnion, not_exists] at hxU
    have hzero : (∑' k, (seq k).indicator (1 : X → ℝ≥0∞) x) = 0 := by
      simp [hxU]
    rw [indicator_of_mem hxs, Pi.one_apply, hzero] at hx
    exact zero_ne_one (le_bot_iff.mp hx).symm
  · rw [ENNReal.tsum_apply]
    by_cases hxs : x ∈ s
    · obtain ⟨k, hxk⟩ := mem_iUnion.mp (h hxs)
      rw [indicator_of_mem hxs, Pi.one_apply]
      exact le_trans (by simp [hxk]) (le_tsum (fun m ↦ (seq m).indicator (1 : X → ℝ≥0∞) x) k)
    · simp [hxs]

end Indicators

/-! ### Subadditive, superadditive, co-subadditive, co-superadditive, and conjugate set functions -/

section SetFunctions

variable {X : Type*}

/-- A `[0, 1]`-valued set function `μ` on a field `ℱ : BooleanSubalgebra (Set X)` is subadditive if
`μ ⊥ = 0` and `1_A ≤ 1_B + 1_C` implies `μ A ≤ μ B + μ C` for all `A, B, C : ℱ`. -/
class IsSubadditiveSetFun (ℱ : BooleanSubalgebra (Set X)) (μ : ℱ → ℝ) : Prop where
  /-- A subadditive set function maps the empty set to `0`. -/
  map_bot : μ ⊥ = 0
  /-- A subadditive set function takes values in `[0, 1]`. -/
  mem_Icc : ∀ A : ℱ, μ A ∈ Set.Icc 0 1
  /-- Finite subadditivity under indicator domination `1_A ≤ 1_B + 1_C`. -/
  le_add_of_indicator_le :
    ∀ {A B C : ℱ},
      (A : Set X).indicator (1 : X → ℝ) ≤ (B : Set X).indicator 1 + (C : Set X).indicator 1 →
        μ A ≤ μ B + μ C

/-- A `[0, 1]`-valued set function `μ` on a field `ℱ : BooleanSubalgebra (Set X)` is superadditive
if `μ ⊥ = 0` and `1_B + 1_C ≤ 1_A` implies `μ B + μ C ≤ μ A` for all `A, B, C : ℱ`. -/
class IsSuperadditiveSetFun (ℱ : BooleanSubalgebra (Set X)) (μ : ℱ → ℝ) : Prop where
  /-- A superadditive set function maps the empty set to `0`. -/
  map_bot : μ ⊥ = 0
  /-- A superadditive set function takes values in `[0, 1]`. -/
  mem_Icc : ∀ A : ℱ, μ A ∈ Set.Icc 0 1
  /-- Finite superadditivity under indicator domination `1_B + 1_C ≤ 1_A`. -/
  add_le_of_le_indicator :
    ∀ {A B C : ℱ},
      (B : Set X).indicator (1 : X → ℝ) + (C : Set X).indicator 1 ≤ (A : Set X).indicator 1 →
        μ B + μ C ≤ μ A

/-- A `[0, 1]`-valued set function `μLower` on `ℱ` is co-subadditive with respect to `μUpper` if
`1_A ≤ 1_B + 1_C` implies `μLower A ≤ μLower B + μUpper C` for all `A, B, C : ℱ`. -/
class IsCoSubadditiveSetFun (ℱ : BooleanSubalgebra (Set X)) (μLower μUpper : ℱ → ℝ) : Prop where
  /-- A co-subadditive set function takes values in `[0, 1]`. -/
  mem_Icc : ∀ A : ℱ, μLower A ∈ Set.Icc 0 1
  /-- Co-subadditivity under indicator domination `1_A ≤ 1_B + 1_C`. -/
  le_add_of_indicator_le :
    ∀ {A B C : ℱ},
      (A : Set X).indicator (1 : X → ℝ) ≤ (B : Set X).indicator 1 + (C : Set X).indicator 1 →
        μLower A ≤ μLower B + μUpper C

/-- A `[0, 1]`-valued set function `μUpper` on `ℱ` is co-superadditive with respect to `μLower` if
`1_B + 1_C ≤ 1_A` implies `μUpper B + μLower C ≤ μUpper A` for all `A, B, C : ℱ`. -/
class IsCoSuperadditiveSetFun (ℱ : BooleanSubalgebra (Set X)) (μUpper μLower : ℱ → ℝ) : Prop where
  /-- A co-superadditive set function takes values in `[0, 1]`. -/
  mem_Icc : ∀ A : ℱ, μUpper A ∈ Set.Icc 0 1
  /-- Co-superadditivity under indicator domination `1_B + 1_C ≤ 1_A`. -/
  add_le_of_le_indicator :
    ∀ {A B C : ℱ},
      (B : Set X).indicator (1 : X → ℝ) + (C : Set X).indicator 1 ≤ (A : Set X).indicator 1 →
        μUpper B + μLower C ≤ μUpper A

/-- Two normalized `[0, 1]`-valued set functions `(μUpper, μLower)` on `ℱ` form a conjugate pair if
`μUpper` is subadditive, `μLower` is superadditive, `μLower` is co-subadditive with respect to
`μUpper`, `μUpper` is co-superadditive with respect to `μLower`, and `μUpper ⊤ = μLower ⊤ = 1`. -/
class IsConjugateSetFunPair (ℱ : BooleanSubalgebra (Set X)) (μUpper μLower : ℱ → ℝ) : Prop where
  /-- The upper set function is subadditive. -/
  toIsSubadditiveSetFun : IsSubadditiveSetFun ℱ μUpper
  /-- The lower set function is superadditive. -/
  toIsSuperadditiveSetFun : IsSuperadditiveSetFun ℱ μLower
  /-- The lower set function is co-subadditive with respect to the upper set function. -/
  toIsCoSubadditiveSetFun : IsCoSubadditiveSetFun ℱ μLower μUpper
  /-- The upper set function is co-superadditive with respect to the lower set function. -/
  toIsCoSuperadditiveSetFun : IsCoSuperadditiveSetFun ℱ μUpper μLower
  /-- The upper set function assigns value `1` to `⊤`. -/
  map_top_upper : μUpper ⊤ = 1
  /-- The lower set function assigns value `1` to `⊤`. -/
  map_top_lower : μLower ⊤ = 1

attribute [instance]
  IsConjugateSetFunPair.toIsSubadditiveSetFun
  IsConjugateSetFunPair.toIsSuperadditiveSetFun
  IsConjugateSetFunPair.toIsCoSubadditiveSetFun
  IsConjugateSetFunPair.toIsCoSuperadditiveSetFun

@[simp, grind =]
theorem isSubadditiveSetFun_iff {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} :
    IsSubadditiveSetFun ℱ μ ↔
      μ ⊥ = 0 ∧ (∀ A : ℱ, μ A ∈ Set.Icc 0 1) ∧
        ∀ {A B C : ℱ}, A ≤ B ⊔ C → μ A ≤ μ B + μ C := by
  refine ⟨fun h ↦ ⟨h.map_bot, h.mem_Icc, fun hle ↦
    h.le_add_of_indicator_le (coe_indicator_one_le_add_iff.mpr hle)⟩,
    fun ⟨hbot, hIcc, hle⟩ ↦ ⟨hbot, hIcc, fun hind ↦
      hle (coe_indicator_one_le_add_iff.mp hind)⟩⟩

@[simp, grind =]
theorem isSuperadditiveSetFun_iff {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} :
    IsSuperadditiveSetFun ℱ μ ↔
      μ ⊥ = 0 ∧ (∀ A : ℱ, μ A ∈ Set.Icc 0 1) ∧
        ∀ {A B C : ℱ}, Disjoint B C → B ⊔ C ≤ A → μ B + μ C ≤ μ A := by
  refine ⟨fun h ↦ ⟨h.map_bot, h.mem_Icc, fun hdisj hle ↦
    h.add_le_of_le_indicator (add_le_coe_indicator_one_iff.mpr ⟨hdisj, hle⟩)⟩,
    fun ⟨hbot, hIcc, hle⟩ ↦ ⟨hbot, hIcc, fun hind ↦ by
      obtain ⟨hdisj, hsup⟩ := add_le_coe_indicator_one_iff.mp hind
      exact hle hdisj hsup⟩⟩

@[simp, grind =]
theorem isCoSubadditiveSetFun_iff {ℱ : BooleanSubalgebra (Set X)} {μLower μUpper : ℱ → ℝ} :
    IsCoSubadditiveSetFun ℱ μLower μUpper ↔
      (∀ A : ℱ, μLower A ∈ Set.Icc 0 1) ∧
        ∀ {A B C : ℱ}, A ≤ B ⊔ C → μLower A ≤ μLower B + μUpper C := by
  refine ⟨fun h ↦ ⟨h.mem_Icc, fun hle ↦
    h.le_add_of_indicator_le (coe_indicator_one_le_add_iff.mpr hle)⟩,
    fun ⟨hIcc, hle⟩ ↦ ⟨hIcc, fun hind ↦
      hle (coe_indicator_one_le_add_iff.mp hind)⟩⟩

@[simp, grind =]
theorem isCoSuperadditiveSetFun_iff {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ} :
    IsCoSuperadditiveSetFun ℱ μUpper μLower ↔
      (∀ A : ℱ, μUpper A ∈ Set.Icc 0 1) ∧
        ∀ {A B C : ℱ}, Disjoint B C → B ⊔ C ≤ A → μUpper B + μLower C ≤ μUpper A := by
  refine ⟨fun h ↦ ⟨h.mem_Icc, fun hdisj hle ↦
    h.add_le_of_le_indicator (add_le_coe_indicator_one_iff.mpr ⟨hdisj, hle⟩)⟩,
    fun ⟨hIcc, hle⟩ ↦ ⟨hIcc, fun hind ↦ by
      obtain ⟨hdisj, hsup⟩ := add_le_coe_indicator_one_iff.mp hind
      exact hle hdisj hsup⟩⟩

@[simp, grind =]
theorem isConjugateSetFunPair_iff {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ} :
    IsConjugateSetFunPair ℱ μUpper μLower ↔
      IsSubadditiveSetFun ℱ μUpper ∧ IsSuperadditiveSetFun ℱ μLower ∧
        IsCoSubadditiveSetFun ℱ μLower μUpper ∧ IsCoSuperadditiveSetFun ℱ μUpper μLower ∧
        μUpper ⊤ = 1 ∧ μLower ⊤ = 1 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- A subadditive set function maps `⊥` to `0`. -/
theorem IsSubadditiveSetFun.map_bot_eq {ℱ : BooleanSubalgebra (Set X)} (μ : ℱ → ℝ)
    [IsSubadditiveSetFun ℱ μ] : μ ⊥ = 0 :=
  IsSubadditiveSetFun.map_bot (ℱ := ℱ)

section SubadditiveAPI

variable {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} [IsSubadditiveSetFun ℱ μ]

/-- Every subadditive set function is nonnegative. -/
theorem IsSubadditiveSetFun.nonneg (A : ℱ) : 0 ≤ μ A :=
  (IsSubadditiveSetFun.mem_Icc (ℱ := ℱ) (μ := μ) A).1

/-- Every subadditive set function is bounded above by `1`. -/
theorem IsSubadditiveSetFun.le_one (A : ℱ) : μ A ≤ 1 :=
  (IsSubadditiveSetFun.mem_Icc (ℱ := ℱ) (μ := μ) A).2

/-- Order-form subadditivity: `A ≤ B ⊔ C` implies `μ A ≤ μ B + μ C`. -/
theorem IsSubadditiveSetFun.le_add {A B C : ℱ} (h : A ≤ B ⊔ C) : μ A ≤ μ B + μ C :=
  IsSubadditiveSetFun.le_add_of_indicator_le (coe_indicator_one_le_add_iff.mpr h)

/-- Every subadditive set function is co-subadditive with respect to itself. -/
theorem IsSubadditiveSetFun.isCoSubadditiveSetFun : IsCoSubadditiveSetFun ℱ μ μ where
  mem_Icc := IsSubadditiveSetFun.mem_Icc
  le_add_of_indicator_le := IsSubadditiveSetFun.le_add_of_indicator_le

/-- Every subadditive set function on a Boolean subalgebra of sets is monotone. -/
theorem IsSubadditiveSetFun.mono : Monotone μ := fun A B hAB ↦ by
  have h := IsSubadditiveSetFun.le_add (μ := μ) (B := B) (C := ⊥) (by simpa using hAB)
  rwa [IsSubadditiveSetFun.map_bot_eq μ, add_zero] at h

/-- Binary join subadditivity `μ (A ⊔ B) ≤ μ A + μ B`. -/
theorem IsSubadditiveSetFun.map_sup_le (A B : ℱ) : μ (A ⊔ B) ≤ μ A + μ B :=
  IsSubadditiveSetFun.le_add le_rfl

/-- Finite join subadditivity `μ (s.sup f) ≤ ∑ i ∈ s, μ (f i)` over any `Finset`. -/
theorem IsSubadditiveSetFun.map_finsetSup_le {ι : Type*} (s : Finset ι) (f : ι → ℱ) :
    μ (s.sup f) ≤ ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSubadditiveSetFun.map_bot_eq μ]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (IsSubadditiveSetFun.map_sup_le (f a) (s.sup f)).trans (add_le_add_right ih _)

/-- Symmetric-difference triangle inequality `μ (A ∆ C) ≤ μ (A ∆ B) + μ (B ∆ C)`. -/
theorem IsSubadditiveSetFun.map_symmDiff_triangle (A B C : ℱ) :
    μ (A ∆ C) ≤ μ (A ∆ B) + μ (B ∆ C) :=
  IsSubadditiveSetFun.le_add (symmDiff_triangle A B C)

end SubadditiveAPI

/-- A superadditive set function maps `⊥` to `0`. -/
theorem IsSuperadditiveSetFun.map_bot_eq {ℱ : BooleanSubalgebra (Set X)} (μ : ℱ → ℝ)
    [IsSuperadditiveSetFun ℱ μ] : μ ⊥ = 0 :=
  IsSuperadditiveSetFun.map_bot (ℱ := ℱ)

section SuperadditiveAPI

variable {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} [IsSuperadditiveSetFun ℱ μ]

/-- Every superadditive set function is nonnegative. -/
theorem IsSuperadditiveSetFun.nonneg (A : ℱ) : 0 ≤ μ A :=
  (IsSuperadditiveSetFun.mem_Icc (ℱ := ℱ) (μ := μ) A).1

/-- Every superadditive set function is bounded above by `1`. -/
theorem IsSuperadditiveSetFun.le_one (A : ℱ) : μ A ≤ 1 :=
  (IsSuperadditiveSetFun.mem_Icc (ℱ := ℱ) (μ := μ) A).2

/-- Order-form superadditivity: for disjoint `B` and `C` with `B ⊔ C ≤ A`, `μ B + μ C ≤ μ A`. -/
theorem IsSuperadditiveSetFun.add_le {A B C : ℱ} (hdisj : Disjoint B C) (hle : B ⊔ C ≤ A) :
    μ B + μ C ≤ μ A :=
  IsSuperadditiveSetFun.add_le_of_le_indicator (add_le_coe_indicator_one_iff.mpr ⟨hdisj, hle⟩)

/-- Disjoint binary join superadditivity `μ B + μ C ≤ μ (B ⊔ C)`. -/
theorem IsSuperadditiveSetFun.le_map_sup_of_disjoint {B C : ℱ} (hdisj : Disjoint B C) :
    μ B + μ C ≤ μ (B ⊔ C) :=
  IsSuperadditiveSetFun.add_le hdisj le_rfl

/-- Every superadditive set function on a Boolean subalgebra of sets is monotone. -/
theorem IsSuperadditiveSetFun.mono : Monotone μ := fun A B hAB ↦ by
  have h := IsSuperadditiveSetFun.add_le (μ := μ) (A := B) (B := A) (C := ⊥)
    disjoint_bot_right (by simpa using hAB)
  rwa [IsSuperadditiveSetFun.map_bot_eq μ, add_zero] at h

end SuperadditiveAPI

section CoAdditiveAPI

variable {ℱ : BooleanSubalgebra (Set X)}

/-- Every co-subadditive set function is nonnegative. -/
theorem IsCoSubadditiveSetFun.nonneg {μLower μUpper : ℱ → ℝ}
    [IsCoSubadditiveSetFun ℱ μLower μUpper] (A : ℱ) : 0 ≤ μLower A :=
  (IsCoSubadditiveSetFun.mem_Icc (ℱ := ℱ) (μLower := μLower) (μUpper := μUpper) A).1

/-- Every co-subadditive set function is bounded above by `1`. -/
theorem IsCoSubadditiveSetFun.le_one {μLower μUpper : ℱ → ℝ}
    [IsCoSubadditiveSetFun ℱ μLower μUpper] (A : ℱ) : μLower A ≤ 1 :=
  (IsCoSubadditiveSetFun.mem_Icc (ℱ := ℱ) (μLower := μLower) (μUpper := μUpper) A).2

/-- Order-form co-subadditivity: `A ≤ B ⊔ C` implies `μLower A ≤ μLower B + μUpper C`. -/
theorem IsCoSubadditiveSetFun.le_add {μLower μUpper : ℱ → ℝ}
    [IsCoSubadditiveSetFun ℱ μLower μUpper] {A B C : ℱ} (h : A ≤ B ⊔ C) :
    μLower A ≤ μLower B + μUpper C :=
  IsCoSubadditiveSetFun.le_add_of_indicator_le (coe_indicator_one_le_add_iff.mpr h)

/-- Every co-superadditive set function is nonnegative. -/
theorem IsCoSuperadditiveSetFun.nonneg {μUpper μLower : ℱ → ℝ}
    [IsCoSuperadditiveSetFun ℱ μUpper μLower] (A : ℱ) : 0 ≤ μUpper A :=
  (IsCoSuperadditiveSetFun.mem_Icc (ℱ := ℱ) (μUpper := μUpper) (μLower := μLower) A).1

/-- Every co-superadditive set function is bounded above by `1`. -/
theorem IsCoSuperadditiveSetFun.le_one {μUpper μLower : ℱ → ℝ}
    [IsCoSuperadditiveSetFun ℱ μUpper μLower] (A : ℱ) : μUpper A ≤ 1 :=
  (IsCoSuperadditiveSetFun.mem_Icc (ℱ := ℱ) (μUpper := μUpper) (μLower := μLower) A).2

/-- Order-form co-superadditivity: `Disjoint B C` and `B ⊔ C ≤ A` imply
`μUpper B + μLower C ≤ μUpper A`. -/
theorem IsCoSuperadditiveSetFun.add_le {μUpper μLower : ℱ → ℝ}
    [IsCoSuperadditiveSetFun ℱ μUpper μLower] {A B C : ℱ}
    (hdisj : Disjoint B C) (hle : B ⊔ C ≤ A) :
    μUpper B + μLower C ≤ μUpper A :=
  IsCoSuperadditiveSetFun.add_le_of_le_indicator (add_le_coe_indicator_one_iff.mpr ⟨hdisj, hle⟩)

/-- Relative-complement bound for co-superadditive set functions: if `B ≤ M`, then
`μUpper (M \ B) ≤ μUpper M - μLower B`. -/
theorem IsCoSuperadditiveSetFun.map_sdiff_le {μUpper μLower : ℱ → ℝ}
    [IsCoSuperadditiveSetFun ℱ μUpper μLower] {B M : ℱ} (h : B ≤ M) :
    μUpper (M \ B) ≤ μUpper M - μLower B := by
  have hadd := IsCoSuperadditiveSetFun.add_le (μUpper := μUpper) (μLower := μLower)
    (A := M) (B := M \ B) (C := B) disjoint_sdiff_self_left (sdiff_sup_cancel h).le
  linarith

end CoAdditiveAPI

section ConjugateAPI

variable {ℱ : BooleanSubalgebra (Set X)} {μUpper μLower : ℱ → ℝ}
  [IsConjugateSetFunPair ℱ μUpper μLower]

/-- Upper complement duality for a conjugate pair: `μUpper Aᶜ = 1 - μLower A`. -/
theorem IsConjugateSetFunPair.map_compl_upper (A : ℱ) : μUpper Aᶜ = 1 - μLower A := by
  have hsup := IsCoSuperadditiveSetFun.add_le (μUpper := μUpper) (μLower := μLower)
    (A := ⊤) (B := Aᶜ) (C := A) disjoint_compl_left le_top
  have hsub := IsCoSubadditiveSetFun.le_add (μLower := μLower) (μUpper := μUpper)
    (A := ⊤) (B := A) (C := Aᶜ) (sup_compl_eq_top (x := A)).ge
  have htopU : μUpper ⊤ = 1 :=
    IsConjugateSetFunPair.map_top_upper (ℱ := ℱ) (μUpper := μUpper) (μLower := μLower)
  have htopL : μLower ⊤ = 1 :=
    IsConjugateSetFunPair.map_top_lower (ℱ := ℱ) (μUpper := μUpper) (μLower := μLower)
  linarith

/-- Lower complement duality for a conjugate pair: `μLower Aᶜ = 1 - μUpper A`. -/
theorem IsConjugateSetFunPair.map_compl_lower (A : ℱ) : μLower Aᶜ = 1 - μUpper A := by
  have h := IsConjugateSetFunPair.map_compl_upper (μUpper := μUpper) (μLower := μLower) Aᶜ
  rw [compl_compl] at h
  linarith

/-- For a conjugate pair `(μUpper, μLower)`, the lower set function never exceeds the upper set
function: `μLower A ≤ μUpper A`. -/
theorem IsConjugateSetFunPair.lower_le_upper (A : ℱ) : μLower A ≤ μUpper A := by
  have h := IsCoSubadditiveSetFun.le_add (μLower := μLower) (μUpper := μUpper)
    (A := A) (B := ⊥) (C := A) (by simp)
  rwa [IsSuperadditiveSetFun.map_bot_eq μLower, zero_add] at h

end ConjugateAPI

/-- The domain Boolean subalgebra `ℱ` of any conjugate set-function pair is nontrivial (`⊥ ≠ ⊤`). -/
theorem IsConjugateSetFunPair.nontrivial {ℱ : BooleanSubalgebra (Set X)}
    (μUpper μLower : ℱ → ℝ) [IsConjugateSetFunPair ℱ μUpper μLower] : Nontrivial ℱ := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have h0 : μUpper ⊥ = 0 := IsSubadditiveSetFun.map_bot (ℱ := ℱ) (μ := μUpper)
  have h1 : μUpper ⊤ = 1 :=
    IsConjugateSetFunPair.map_top_upper (ℱ := ℱ) (μUpper := μUpper) (μLower := μLower)
  linarith [congrArg μUpper h]

/-! ### Countable subadditivity -/

/-- A `[0, 1]`-valued set function `μ` on `ℱ : BooleanSubalgebra (Set X)` is countably subadditive
if `μ ⊥ = 0` and `1_A ≤ ∑' k, 1_{seq k}` in `ℝ≥0∞` implies
`ENNReal.ofReal (μ A) ≤ ∑' k, ENNReal.ofReal (μ (seq k))`. -/
class IsCountablySubadditiveSetFun (ℱ : BooleanSubalgebra (Set X)) (μ : ℱ → ℝ) : Prop where
  /-- A countably subadditive set function maps the empty set to `0`. -/
  map_bot : μ ⊥ = 0
  /-- A countably subadditive set function takes values in `[0, 1]`. -/
  mem_Icc : ∀ A : ℱ, μ A ∈ Set.Icc 0 1
  /-- Countable subadditivity in `ℝ≥0∞` under countable indicator domination. -/
  le_tsum_of_indicator_le :
    ∀ (A : ℱ) (seq : ℕ → ℱ),
      (A : Set X).indicator (1 : X → ℝ≥0∞) ≤ ∑' k, (seq k : Set X).indicator (1 : X → ℝ≥0∞) →
        ENNReal.ofReal (μ A) ≤ ∑' k, ENNReal.ofReal (μ (seq k))

@[simp, grind =]
theorem isCountablySubadditiveSetFun_iff {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} :
    IsCountablySubadditiveSetFun ℱ μ ↔
      μ ⊥ = 0 ∧ (∀ A : ℱ, μ A ∈ Set.Icc 0 1) ∧
        ∀ (A : ℱ) (seq : ℕ → ℱ),
          (A : Set X).indicator (1 : X → ℝ≥0∞) ≤ ∑' k, (seq k : Set X).indicator (1 : X → ℝ≥0∞) →
            ENNReal.ofReal (μ A) ≤ ∑' k, ENNReal.ofReal (μ (seq k)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Real-series characterization of `MeasureTheory.IsCountablySubadditiveSetFun`: countable
subadditivity in `ℝ≥0∞` is equivalent to `μ A ≤ ∑' k, μ (seq k)` for every covering sequence with
`Summable (fun k ↦ μ (seq k))`. -/
theorem isCountablySubadditiveSetFun_iff_summable {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} :
    IsCountablySubadditiveSetFun ℱ μ ↔
      μ ⊥ = 0 ∧ (∀ A : ℱ, μ A ∈ Set.Icc 0 1) ∧
        ∀ (A : ℱ) (seq : ℕ → ℱ),
          (A : Set X) ⊆ ⋃ k, (seq k : Set X) →
            Summable (fun k ↦ μ (seq k)) → μ A ≤ ∑' k, μ (seq k) := by
  refine ⟨fun h ↦ ⟨h.map_bot, h.mem_Icc, fun A seq hsub hsum ↦ ?_⟩,
    fun ⟨hbot, hIcc, htsum⟩ ↦ ⟨hbot, hIcc, fun A seq hind ↦ ?_⟩⟩
  · have hnn : ∀ k, 0 ≤ μ (seq k) := fun k ↦ (h.mem_Icc (seq k)).1
    have hle := h.le_tsum_of_indicator_le A seq (indicator_one_le_tsum_iff.mpr hsub)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).mp hle
  · have hsub : (A : Set X) ⊆ ⋃ k, (seq k : Set X) := indicator_one_le_tsum_iff.mp hind
    have hnn : ∀ k, 0 ≤ μ (seq k) := fun k ↦ (hIcc (seq k)).1
    by_cases hsum : Summable (fun k ↦ μ (seq k))
    · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      exact ENNReal.ofReal_le_ofReal (htsum A seq hsub hsum)
    · have htop : (∑' k, ENNReal.ofReal (μ (seq k))) = ⊤ := by
        change (∑' k, ((μ (seq k)).toNNReal : ℝ≥0∞)) = ⊤
        rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
        intro hsum_nn
        apply hsum
        exact hsum_nn.congr fun k ↦ Real.coe_toNNReal _ (hnn k)
      rw [htop]
      exact le_top

/-- Countable subadditivity in `ℝ≥0∞` under set covering `(A : Set X) ⊆ ⋃ k, (seq k : Set X)`. -/
theorem IsCountablySubadditiveSetFun.ofReal_le_tsum_of_subset_iUnion
    {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} [IsCountablySubadditiveSetFun ℱ μ]
    {A : ℱ} {seq : ℕ → ℱ} (hsub : (A : Set X) ⊆ ⋃ k, (seq k : Set X)) :
    ENNReal.ofReal (μ A) ≤ ∑' k, ENNReal.ofReal (μ (seq k)) :=
  IsCountablySubadditiveSetFun.le_tsum_of_indicator_le A seq
    (indicator_one_le_tsum_iff.mpr hsub)

/-- Guarded real-series countable subadditivity under `(A : Set X) ⊆ ⋃ k, (seq k : Set X)` and
`Summable (fun k ↦ μ (seq k))`. -/
theorem IsCountablySubadditiveSetFun.le_tsum_of_subset_iUnion
    {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} [IsCountablySubadditiveSetFun ℱ μ]
    {A : ℱ} {seq : ℕ → ℱ} (hsub : (A : Set X) ⊆ ⋃ k, (seq k : Set X))
    (hsum : Summable (fun k ↦ μ (seq k))) :
    μ A ≤ ∑' k, μ (seq k) :=
  (isCountablySubadditiveSetFun_iff_summable.mp ‹_›).2.2 A seq hsub hsum

/-- Every countably subadditive set function is finitely subadditive. -/
instance instIsSubadditiveSetFunOfCountably {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ}
    [IsCountablySubadditiveSetFun ℱ μ] : IsSubadditiveSetFun ℱ μ := by
  rw [isSubadditiveSetFun_iff]
  refine ⟨IsCountablySubadditiveSetFun.map_bot (ℱ := ℱ),
    IsCountablySubadditiveSetFun.mem_Icc (ℱ := ℱ), fun {A B C} hle ↦ ?_⟩
  let seq : ℕ → ℱ := fun k ↦
    match k with
    | 0 => B
    | 1 => C
    | _ + 2 => ⊥
  have hsub : (A : Set X) ⊆ ⋃ k, (seq k : Set X) := by
    intro x hx
    rcases (hle : (A : Set X) ⊆ (B : Set X) ∪ (C : Set X)) hx with hxB | hxC
    · exact mem_iUnion.mpr ⟨0, hxB⟩
    · exact mem_iUnion.mpr ⟨1, hxC⟩
  have hsupp : ∀ k ∉ ({0, 1} : Finset ℕ), μ (seq k) = 0 := by
    intro k hk
    rcases k with _ | _ | k
    · exact False.elim (hk (by simp))
    · exact False.elim (hk (by simp))
    · exact IsCountablySubadditiveSetFun.map_bot (ℱ := ℱ)
  have hsum : Summable (fun k ↦ μ (seq k)) := summable_of_ne_finset_zero hsupp
  have hbound := IsCountablySubadditiveSetFun.le_tsum_of_subset_iUnion hsub hsum
  rwa [tsum_eq_sum hsupp, Finset.sum_pair zero_ne_one] at hbound

end SetFunctions

/-! ### Symmetric-difference pseudometric space `SymmDiffSpace` -/

section SymmDiffSpace

/-- Carrier equipping a Boolean subalgebra `ℱ : BooleanSubalgebra (Set X)` with the pseudometric
`dist A B = μ (A ∆ B)` induced by a subadditive set function `μ : ℱ → ℝ`. -/
@[ext]
structure SymmDiffSpace {X : Type*} (ℱ : BooleanSubalgebra (Set X)) (μ : ℱ → ℝ) where
  /-- Constructor wrapping an element of `ℱ` in `SymmDiffSpace ℱ μ`. -/
  ofField ::
  /-- Underlying element of the Boolean subalgebra `ℱ`. -/
  toField : ℱ

namespace SymmDiffSpace

section BooleanAlgebra

variable {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ}

@[simp] theorem toField_ofField (a : ℱ) : (ofField (μ := μ) a).toField = a := rfl
@[simp] theorem ofField_toField (A : SymmDiffSpace ℱ μ) : ofField A.toField = A := rfl

/-- The projection `SymmDiffSpace.toField` is injective. -/
theorem toField_injective : Function.Injective (toField (ℱ := ℱ) (μ := μ)) :=
  fun _ _ ↦ SymmDiffSpace.ext

@[simp, grind =] theorem toField_inj {A B : SymmDiffSpace ℱ μ} : A.toField = B.toField ↔ A = B :=
  toField_injective.eq_iff

/-- The constructor `SymmDiffSpace.ofField` is injective. -/
@[grind =] theorem ofField_inj {a b : ℱ} : ofField (μ := μ) a = ofField b ↔ a = b :=
  ⟨congrArg toField, congrArg ofField⟩

/-- Bottom element `⊥` on `SymmDiffSpace ℱ μ`. -/
instance instBot : Bot (SymmDiffSpace ℱ μ) where bot := ofField ⊥

/-- Top element `⊤` on `SymmDiffSpace ℱ μ`. -/
instance instTop : Top (SymmDiffSpace ℱ μ) where top := ofField ⊤

/-- Join `⊔` on `SymmDiffSpace ℱ μ`. -/
instance instSup : Max (SymmDiffSpace ℱ μ) where max A B := ofField (A.toField ⊔ B.toField)

/-- Meet `⊓` on `SymmDiffSpace ℱ μ`. -/
instance instInf : Min (SymmDiffSpace ℱ μ) where min A B := ofField (A.toField ⊓ B.toField)

/-- Complement `ᶜ` on `SymmDiffSpace ℱ μ`. -/
instance instCompl : Compl (SymmDiffSpace ℱ μ) where compl A := ofField A.toFieldᶜ

/-- Relative difference `\` on `SymmDiffSpace ℱ μ`. -/
instance instSDiff : SDiff (SymmDiffSpace ℱ μ) where sdiff A B := ofField (A.toField \ B.toField)

/-- Heyting implication `⇨` on `SymmDiffSpace ℱ μ`. -/
instance instHImp : HImp (SymmDiffSpace ℱ μ) where himp A B := ofField (A.toField ⇨ B.toField)

/-- Partial order on `SymmDiffSpace ℱ μ` inherited from `ℱ`. -/
instance instPartialOrder : PartialOrder (SymmDiffSpace ℱ μ) :=
  PartialOrder.lift toField toField_injective

/-- Inhabited structure on `SymmDiffSpace ℱ μ` with default element `⊥`. -/
instance instInhabited : Inhabited (SymmDiffSpace ℱ μ) := ⟨⊥⟩

@[simp, grind =] theorem toField_bot : (⊥ : SymmDiffSpace ℱ μ).toField = ⊥ := rfl
@[simp, grind =] theorem ofField_bot : ofField (μ := μ) (⊥ : ℱ) = ⊥ := rfl
@[simp, grind =] theorem toField_top : (⊤ : SymmDiffSpace ℱ μ).toField = ⊤ := rfl
@[simp, grind =] theorem ofField_top : ofField (μ := μ) (⊤ : ℱ) = ⊤ := rfl

@[simp, grind =]
theorem toField_sup (A B : SymmDiffSpace ℱ μ) : (A ⊔ B).toField = A.toField ⊔ B.toField := rfl

@[simp, grind =]
theorem ofField_sup (a b : ℱ) : ofField (μ := μ) (a ⊔ b) = ofField a ⊔ ofField b := rfl

@[simp, grind =]
theorem toField_inf (A B : SymmDiffSpace ℱ μ) : (A ⊓ B).toField = A.toField ⊓ B.toField := rfl

@[simp, grind =]
theorem ofField_inf (a b : ℱ) : ofField (μ := μ) (a ⊓ b) = ofField a ⊓ ofField b := rfl

@[simp, grind =] theorem toField_compl (A : SymmDiffSpace ℱ μ) : Aᶜ.toField = A.toFieldᶜ := rfl
@[simp, grind =] theorem ofField_compl (a : ℱ) : ofField (μ := μ) aᶜ = (ofField a)ᶜ := rfl

@[simp, grind =]
theorem toField_sdiff (A B : SymmDiffSpace ℱ μ) : (A \ B).toField = A.toField \ B.toField := rfl

@[simp, grind =]
theorem ofField_sdiff (a b : ℱ) : ofField (μ := μ) (a \ b) = ofField a \ ofField b := rfl

@[simp, grind =]
theorem toField_himp (A B : SymmDiffSpace ℱ μ) : (A ⇨ B).toField = A.toField ⇨ B.toField := rfl

@[simp, grind =]
theorem ofField_himp (a b : ℱ) : ofField (μ := μ) (a ⇨ b) = ofField a ⇨ ofField b := rfl

@[simp, grind =]
theorem toField_le_toField {A B : SymmDiffSpace ℱ μ} : A.toField ≤ B.toField ↔ A ≤ B := Iff.rfl

@[simp, grind =]
theorem ofField_le_ofField {a b : ℱ} : ofField (μ := μ) a ≤ ofField b ↔ a ≤ b := Iff.rfl

@[simp, grind =]
theorem toField_lt_toField {A B : SymmDiffSpace ℱ μ} : A.toField < B.toField ↔ A < B := Iff.rfl

@[simp, grind =]
theorem ofField_lt_ofField {a b : ℱ} : ofField (μ := μ) a < ofField b ↔ a < b := Iff.rfl

/-- Boolean algebra structure on `SymmDiffSpace ℱ μ` transported from `ℱ`. -/
instance instBooleanAlgebra : BooleanAlgebra (SymmDiffSpace ℱ μ) :=
  toField_injective.booleanAlgebra toField .rfl .rfl toField_sup toField_inf toField_top
    toField_bot toField_compl toField_sdiff toField_himp

@[simp, grind =]
theorem toField_symmDiff (A B : SymmDiffSpace ℱ μ) :
    (A ∆ B).toField = A.toField ∆ B.toField := rfl

@[simp, grind =]
theorem ofField_symmDiff (a b : ℱ) :
    ofField (μ := μ) (a ∆ b) = ofField a ∆ ofField b := rfl

/-- Canonical order isomorphism `ℱ ≃o SymmDiffSpace ℱ μ`. -/
def orderIsoField (ℱ : BooleanSubalgebra (Set X)) (μ : ℱ → ℝ) : ℱ ≃o SymmDiffSpace ℱ μ where
  toFun := ofField
  invFun := toField
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `SymmDiffSpace.orderIsoField`. -/
theorem orderIsoField_def (ℱ : BooleanSubalgebra (Set X)) (μ : ℱ → ℝ) :
    (orderIsoField ℱ μ : ℱ → SymmDiffSpace ℱ μ) = ofField := rfl

@[simp, grind =] theorem orderIsoField_apply (a : ℱ) : orderIsoField ℱ μ a = ofField a := rfl

@[simp, grind =] theorem orderIsoField_symm_apply (A : SymmDiffSpace ℱ μ) :
    (orderIsoField ℱ μ).symm A = A.toField := rfl

@[simp, grind =]
theorem toField_finsetSup {ι : Type*} (s : Finset ι) (f : ι → SymmDiffSpace ℱ μ) :
    (s.sup f).toField = s.sup (fun i ↦ (f i).toField) :=
  map_finset_sup (orderIsoField ℱ μ).symm s f

@[simp, grind =]
theorem ofField_finsetSup {ι : Type*} (s : Finset ι) (f : ι → ℱ) :
    ofField (μ := μ) (s.sup f) = s.sup (fun i ↦ ofField (f i)) :=
  map_finset_sup (orderIsoField ℱ μ) s f

@[simp, grind =]
theorem toField_finsetInf {ι : Type*} (s : Finset ι) (f : ι → SymmDiffSpace ℱ μ) :
    (s.inf f).toField = s.inf (fun i ↦ (f i).toField) :=
  map_finset_inf (orderIsoField ℱ μ).symm s f

@[simp, grind =]
theorem ofField_finsetInf {ι : Type*} (s : Finset ι) (f : ι → ℱ) :
    ofField (μ := μ) (s.inf f) = s.inf (fun i ↦ ofField (f i)) :=
  map_finset_inf (orderIsoField ℱ μ) s f

end BooleanAlgebra

section PseudoMetricSpace

variable {X : Type*} {ℱ : BooleanSubalgebra (Set X)} {μ : ℱ → ℝ} [IsSubadditiveSetFun ℱ μ]

/-- Pseudometric space structure on `SymmDiffSpace ℱ μ` with `dist A B = μ (A.toField ∆ B.toField)`
for any subadditive set function `μ`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (SymmDiffSpace ℱ μ) where
  dist A B := μ (A.toField ∆ B.toField)
  dist_self A := by simp [IsSubadditiveSetFun.map_bot_eq μ]
  dist_comm A B := by rw [symmDiff_comm]
  dist_triangle A B C := IsSubadditiveSetFun.map_symmDiff_triangle A.toField B.toField C.toField

/-- Definitional formula for distance on `SymmDiffSpace ℱ μ`. -/
theorem dist_eq (A B : SymmDiffSpace ℱ μ) : dist A B = μ (A.toField ∆ B.toField) := rfl

@[simp, grind =]
theorem dist_ofField (a b : ℱ) : dist (ofField (μ := μ) a) (ofField b) = μ (a ∆ b) := rfl

/-- Distances on `SymmDiffSpace ℱ μ` are bounded above by `1`. -/
theorem dist_le_one (A B : SymmDiffSpace ℱ μ) : dist A B ≤ 1 :=
  IsSubadditiveSetFun.le_one (A.toField ∆ B.toField)

@[simp, grind =]
theorem dist_compl_compl (A B : SymmDiffSpace ℱ μ) : dist Aᶜ Bᶜ = dist A B := by
  simp [dist_eq, compl_symmDiff_compl]

/-- Complementation `A ↦ Aᶜ` as an involutive isometric equivalence on `SymmDiffSpace ℱ μ`. -/
noncomputable def complIsometryEquiv : SymmDiffSpace ℱ μ ≃ᵢ SymmDiffSpace ℱ μ where
  toEquiv :=
    { toFun := Compl.compl
      invFun := Compl.compl
      left_inv := compl_compl
      right_inv := compl_compl }
  isometry_toFun := Isometry.of_dist_eq dist_compl_compl

/-- Definitional formula for `SymmDiffSpace.complIsometryEquiv`. -/
theorem complIsometryEquiv_def :
    (complIsometryEquiv (ℱ := ℱ) (μ := μ) : SymmDiffSpace ℱ μ → SymmDiffSpace ℱ μ) = Compl.compl :=
  rfl

@[simp, grind =]
theorem complIsometryEquiv_apply (A : SymmDiffSpace ℱ μ) :
    complIsometryEquiv A = Aᶜ := rfl

@[simp, grind =]
theorem complIsometryEquiv_symm :
    (complIsometryEquiv (ℱ := ℱ) (μ := μ)).symm = complIsometryEquiv := rfl

end PseudoMetricSpace

/-! ### Completeness for countably subadditive set functions on σ-fields -/

section Completeness

private lemma symmDiff_liminf_subset {X : Type*} (S : ℕ → Set X) (i : ℕ) :
    S i ∆ (⋃ k : ℕ, ⋂ j : {j : ℕ // k ≤ j}, S j.1) ⊆
      ⋃ m : ℕ, (S (i + m) ∆ S (i + m + 1)) := by
  intro x hx
  by_contra hxU
  simp only [mem_iUnion, not_exists] at hxU
  have hconst : ∀ m : ℕ, x ∈ S (i + m) ↔ x ∈ S i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : ¬ (x ∈ S (i + m) ∆ S (i + m + 1)) := hxU m
      have hiff : x ∈ S (i + m) ↔ x ∈ S (i + m + 1) := by
        by_cases h1 : x ∈ S (i + m) <;> by_cases h2 : x ∈ S (i + m + 1)
        · simp [h1, h2]
        · exact False.elim (hstep (Or.inl ⟨h1, h2⟩))
        · exact False.elim (hstep (Or.inr ⟨h2, h1⟩))
        · simp [h1, h2]
      exact hiff.symm.trans ih
  rcases hx with ⟨hxSi, hxNotLim⟩ | ⟨hxLim, hxNotSi⟩
  · apply hxNotLim
    refine mem_iUnion.mpr ⟨i, mem_iInter.mpr fun ⟨j, hij⟩ ↦ ?_⟩
    change x ∈ S j
    have hj : i + (j - i) = j := Nat.add_sub_of_le hij
    rw [← hj]
    exact (hconst (j - i)).mpr hxSi
  · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxLim
    have hmem : x ∈ S (i + k) := mem_iInter.mp hxk ⟨i + k, Nat.le_add_left k i⟩
    exact hxNotSi ((hconst k).mp hmem)

/-- For a measurable space `X` and a countably subadditive set function `μ` on the σ-field
`MeasurableSpace.toBooleanSubalgebra X`, the symmetric-difference pseudometric space
`SymmDiffSpace (MeasurableSpace.toBooleanSubalgebra X) μ` is complete. -/
theorem completeSpace_of_measurableSpace {X : Type*} [MeasurableSpace X]
    (μ : MeasurableSpace.toBooleanSubalgebra X → ℝ)
    [IsCountablySubadditiveSetFun (MeasurableSpace.toBooleanSubalgebra X) μ] :
    CompleteSpace (SymmDiffSpace (MeasurableSpace.toBooleanSubalgebra X) μ) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n ↦ (1 / 2 : ℝ) ^ n) (fun n ↦ by positivity) fun u hu ↦ ?_
  let S : ℕ → Set X := fun n ↦ ((u n).toField : Set X)
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦ (u n).toField.2
  let ASet : Set X := ⋃ k : ℕ, ⋂ j : {j : ℕ // k ≤ j}, S j.1
  have hASet : MeasurableSet ASet :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun j ↦ hS j.1
  let A : SymmDiffSpace (MeasurableSpace.toBooleanSubalgebra X) μ :=
    ofField ⟨ASet, hASet⟩
  refine ⟨A, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hUpper : ∀ i : ℕ, dist (u i) A ≤ (1 / 2 : ℝ) ^ i * 2 := by
    intro i
    let seq : ℕ → MeasurableSpace.toBooleanSubalgebra X :=
      fun m ↦ (u (i + m)).toField ∆ (u (i + m + 1)).toField
    have hsub : (((u i).toField ∆ A.toField : MeasurableSpace.toBooleanSubalgebra X) : Set X) ⊆
        ⋃ m : ℕ, (seq m : Set X) := symmDiff_liminf_subset S i
    have hle_geom : ∀ m : ℕ, μ (seq m) ≤ (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ m := by
      intro m
      have hlt : dist (u (i + m)) (u (i + m + 1)) < (1 / 2 : ℝ) ^ (i + m) :=
        hu (i + m) (i + m) (i + m + 1) le_rfl (Nat.le_succ _)
      rw [pow_add] at hlt
      exact hlt.le
    have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ m) :=
      summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ i)
    have hsum : Summable (fun m : ℕ ↦ μ (seq m)) :=
      Summable.of_nonneg_of_le (fun m ↦ IsSubadditiveSetFun.nonneg (seq m)) hle_geom hgeom
    calc
      dist (u i) A = μ ((u i).toField ∆ A.toField) := rfl
      _ ≤ ∑' m : ℕ, μ (seq m) :=
        IsCountablySubadditiveSetFun.le_tsum_of_subset_iUnion hsub hsum
      _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ m :=
        hsum.tsum_le_tsum hle_geom hgeom
      _ = (1 / 2 : ℝ) ^ i * 2 := by
        rw [tsum_mul_left, tsum_geometric_two]
  have htend : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by positivity) (by norm_num)).mul_const (2 : ℝ)
  exact squeeze_zero (fun i ↦ dist_nonneg) hUpper htend

/-- Instance form of completeness of `SymmDiffSpace (MeasurableSpace.toBooleanSubalgebra X) μ` for
countably subadditive `μ`. -/
instance instCompleteSpaceOfMeasurableSpace {X : Type*} [MeasurableSpace X]
    (μ : MeasurableSpace.toBooleanSubalgebra X → ℝ)
    [IsCountablySubadditiveSetFun (MeasurableSpace.toBooleanSubalgebra X) μ] :
    CompleteSpace (SymmDiffSpace (MeasurableSpace.toBooleanSubalgebra X) μ) :=
  completeSpace_of_measurableSpace μ

/-- Power-set specialization: for any countably subadditive set function `μ` on the full Boolean
algebra `⊤ : BooleanSubalgebra (Set X)`, `SymmDiffSpace ⊤ μ` is complete. -/
theorem completeSpace_top {X : Type*} (μ : (⊤ : BooleanSubalgebra (Set X)) → ℝ)
    [hμ : IsCountablySubadditiveSetFun (⊤ : BooleanSubalgebra (Set X)) μ] :
    CompleteSpace (SymmDiffSpace (⊤ : BooleanSubalgebra (Set X)) μ) := by
  let _ : MeasurableSpace X := ⊤
  have heq : MeasurableSpace.toBooleanSubalgebra X = (⊤ : BooleanSubalgebra (Set X)) :=
    MeasurableSpace.toBooleanSubalgebra_top X
  revert μ hμ
  rw [← heq]
  intro μ hμ
  exact completeSpace_of_measurableSpace μ

/-- Instance form of completeness of `SymmDiffSpace (⊤ : BooleanSubalgebra (Set X)) μ` for
countably subadditive `μ`. -/
instance instCompleteSpaceTop {X : Type*} (μ : (⊤ : BooleanSubalgebra (Set X)) → ℝ)
    [IsCountablySubadditiveSetFun (⊤ : BooleanSubalgebra (Set X)) μ] :
    CompleteSpace (SymmDiffSpace (⊤ : BooleanSubalgebra (Set X)) μ) :=
  completeSpace_top μ

end Completeness

end SymmDiffSpace

end SymmDiffSpace

/-! ### Lipschitz and uniform continuity -/

section UniformContinuity

variable {X : Type*} {ℱ : BooleanSubalgebra (Set X)}

/-- For a co-subadditive set function `μLower` with respect to `μUpper`,
`|μLower A - μLower B| ≤ μUpper (A ∆ B)` for all `A, B : ℱ`. -/
theorem IsCoSubadditiveSetFun.abs_sub_le_symmDiff {μLower μUpper : ℱ → ℝ}
    [IsCoSubadditiveSetFun ℱ μLower μUpper] (A B : ℱ) :
    |μLower A - μLower B| ≤ μUpper (A ∆ B) := by
  have hAB : μLower A ≤ μLower B + μUpper (A ∆ B) := by
    refine IsCoSubadditiveSetFun.le_add ?_
    rw [sup_comm]
    exact le_symmDiff_sup_right A B
  have hBA : μLower B ≤ μLower A + μUpper (A ∆ B) := by
    rw [← symmDiff_comm B A]
    refine IsCoSubadditiveSetFun.le_add ?_
    rw [sup_comm]
    exact le_symmDiff_sup_right B A
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a subadditive set function `μ`, `|μ A - μ B| ≤ μ (A ∆ B)` for all `A, B : ℱ`. -/
theorem IsSubadditiveSetFun.abs_sub_le_symmDiff {μ : ℱ → ℝ}
    [IsSubadditiveSetFun ℱ μ] (A B : ℱ) :
    |μ A - μ B| ≤ μ (A ∆ B) := by
  have _ : IsCoSubadditiveSetFun ℱ μ μ := IsSubadditiveSetFun.isCoSubadditiveSetFun
  exact IsCoSubadditiveSetFun.abs_sub_le_symmDiff A B

namespace SymmDiffSpace

/-- A subadditive set function `μ` is `1`-Lipschitz on `SymmDiffSpace ℱ μ`. -/
theorem lipschitzWith_upper {μ : ℱ → ℝ} [IsSubadditiveSetFun ℱ μ] :
    LipschitzWith 1 (fun A : SymmDiffSpace ℱ μ ↦ μ A.toField) :=
  LipschitzWith.mk_one fun A B ↦ by
    simpa [Real.dist_eq, dist_eq] using IsSubadditiveSetFun.abs_sub_le_symmDiff A.toField B.toField

/-- A subadditive set function `μ` is uniformly continuous on `SymmDiffSpace ℱ μ`. -/
theorem uniformContinuous_upper {μ : ℱ → ℝ} [IsSubadditiveSetFun ℱ μ] :
    UniformContinuous (fun A : SymmDiffSpace ℱ μ ↦ μ A.toField) :=
  lipschitzWith_upper.uniformContinuous

/-- A subadditive set function `μ` is continuous on `SymmDiffSpace ℱ μ`. -/
theorem continuous_upper {μ : ℱ → ℝ} [IsSubadditiveSetFun ℱ μ] :
    Continuous (fun A : SymmDiffSpace ℱ μ ↦ μ A.toField) :=
  uniformContinuous_upper.continuous

/-- Any set function `μLower` that is co-subadditive with respect to a subadditive set function
`μUpper` is `1`-Lipschitz on `SymmDiffSpace ℱ μUpper`. -/
theorem lipschitzWith_coSubadditive {μUpper μLower : ℱ → ℝ}
    [IsSubadditiveSetFun ℱ μUpper] [IsCoSubadditiveSetFun ℱ μLower μUpper] :
    LipschitzWith 1 (fun A : SymmDiffSpace ℱ μUpper ↦ μLower A.toField) :=
  LipschitzWith.mk_one fun A B ↦ by
    simpa [Real.dist_eq, dist_eq] using
      IsCoSubadditiveSetFun.abs_sub_le_symmDiff (μLower := μLower) (μUpper := μUpper)
        A.toField B.toField

/-- Any set function `μLower` that is co-subadditive with respect to a subadditive set function
`μUpper` is uniformly continuous on `SymmDiffSpace ℱ μUpper`. -/
theorem uniformContinuous_coSubadditive {μUpper μLower : ℱ → ℝ}
    [IsSubadditiveSetFun ℱ μUpper] [IsCoSubadditiveSetFun ℱ μLower μUpper] :
    UniformContinuous (fun A : SymmDiffSpace ℱ μUpper ↦ μLower A.toField) :=
  lipschitzWith_coSubadditive.uniformContinuous

/-- Any set function `μLower` that is co-subadditive with respect to a subadditive set function
`μUpper` is continuous on `SymmDiffSpace ℱ μUpper`. -/
theorem continuous_coSubadditive {μUpper μLower : ℱ → ℝ}
    [IsSubadditiveSetFun ℱ μUpper] [IsCoSubadditiveSetFun ℱ μLower μUpper] :
    Continuous (fun A : SymmDiffSpace ℱ μUpper ↦ μLower A.toField) :=
  uniformContinuous_coSubadditive.continuous

/-- The coincidence locus `{A : SymmDiffSpace ℱ μUpper | μUpper A.toField = μLower A.toField}` is
closed whenever `μUpper` is subadditive and `μLower` is co-subadditive with respect to `μUpper`. -/
theorem isClosed_setOf_eq {μUpper μLower : ℱ → ℝ}
    [IsSubadditiveSetFun ℱ μUpper] [IsCoSubadditiveSetFun ℱ μLower μUpper] :
    IsClosed {A : SymmDiffSpace ℱ μUpper | μUpper A.toField = μLower A.toField} :=
  isClosed_eq continuous_upper continuous_coSubadditive

end SymmDiffSpace

end UniformContinuity

/-! ### Concrete non-additive conjugate set-function witness on `Set Bool` -/

section NonAdditiveWitness

/-- Upper indicator capacity on `⊤ : BooleanSubalgebra (Set Bool)` assigning `0` to `⊥` and `1` to
every nonempty subset of `Bool`. -/
noncomputable def boolMaxUpperSetFun (A : (⊤ : BooleanSubalgebra (Set Bool))) : ℝ := by
  classical exact if A = ⊥ then 0 else 1

/-- Definitional formula for `MeasureTheory.boolMaxUpperSetFun`. -/
theorem boolMaxUpperSetFun_def (A : (⊤ : BooleanSubalgebra (Set Bool))) :
    boolMaxUpperSetFun A = (by classical exact if A = ⊥ then 0 else 1) := rfl

@[simp, grind =]
theorem boolMaxUpperSetFun_bot : boolMaxUpperSetFun ⊥ = 0 := by
  simp [boolMaxUpperSetFun_def]

@[simp, grind =]
theorem boolMaxUpperSetFun_of_ne_bot {A : (⊤ : BooleanSubalgebra (Set Bool))} (hA : A ≠ ⊥) :
    boolMaxUpperSetFun A = 1 := by
  simp [boolMaxUpperSetFun_def, hA]

/-- Lower dual capacity on `⊤ : BooleanSubalgebra (Set Bool)` assigning `1` to `⊤` and `0` to every
proper subset of `Bool`. -/
noncomputable def boolMinLowerSetFun (A : (⊤ : BooleanSubalgebra (Set Bool))) : ℝ := by
  classical exact if A = ⊤ then 1 else 0

/-- Definitional formula for `MeasureTheory.boolMinLowerSetFun`. -/
theorem boolMinLowerSetFun_def (A : (⊤ : BooleanSubalgebra (Set Bool))) :
    boolMinLowerSetFun A = (by classical exact if A = ⊤ then 1 else 0) := rfl

@[simp, grind =]
theorem boolMinLowerSetFun_top : boolMinLowerSetFun ⊤ = 1 := by
  simp [boolMinLowerSetFun_def]

@[simp, grind =]
theorem boolMinLowerSetFun_of_ne_top {A : (⊤ : BooleanSubalgebra (Set Bool))} (hA : A ≠ ⊤) :
    boolMinLowerSetFun A = 0 := by
  simp [boolMinLowerSetFun_def, hA]

private lemma bot_ne_top_boolTop :
    (⊥ : (⊤ : BooleanSubalgebra (Set Bool))) ≠ (⊤ : (⊤ : BooleanSubalgebra (Set Bool))) := by
  intro h
  have hset : (∅ : Set Bool) = Set.univ := congrArg Subtype.val h
  exact Set.empty_ne_univ hset

/-- `boolMaxUpperSetFun` is countably subadditive on `⊤ : BooleanSubalgebra (Set Bool)`. -/
instance instIsCountablySubadditiveSetFunBoolMaxUpper :
    IsCountablySubadditiveSetFun (⊤ : BooleanSubalgebra (Set Bool)) boolMaxUpperSetFun where
  map_bot := boolMaxUpperSetFun_bot
  mem_Icc A := by
    by_cases hA : A = ⊥ <;> simp [hA]
  le_tsum_of_indicator_le A seq hind := by
    by_cases hA : A = ⊥
    · simp [hA]
    · have hsub : (A : Set Bool) ⊆ ⋃ k, (seq k : Set Bool) := indicator_one_le_tsum_iff.mp hind
      have hne : (A : Set Bool).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        exact hA (Subtype.ext hemp)
      obtain ⟨b, hb⟩ := hne
      obtain ⟨k, hbk⟩ := mem_iUnion.mp (hsub hb)
      have hseqk : seq k ≠ ⊥ := by
        intro hk
        simp [hk] at hbk
      rw [boolMaxUpperSetFun_of_ne_bot hA]
      exact le_trans (by simp [hseqk])
        (le_tsum (fun m ↦ ENNReal.ofReal (boolMaxUpperSetFun (seq m))) k)

/-- `(boolMaxUpperSetFun, boolMinLowerSetFun)` is a conjugate set-function pair on
`⊤ : BooleanSubalgebra (Set Bool)`. -/
instance instIsConjugateSetFunPairBoolMaxMin :
    IsConjugateSetFunPair (⊤ : BooleanSubalgebra (Set Bool))
      boolMaxUpperSetFun boolMinLowerSetFun where
  toIsSubadditiveSetFun := inferInstance
  toIsSuperadditiveSetFun := by
    rw [isSuperadditiveSetFun_iff]
    refine ⟨boolMinLowerSetFun_of_ne_top bot_ne_top_boolTop, fun A ↦ ?_,
      fun {A B C} hdisj hle ↦ ?_⟩
    · by_cases hA : A = ⊤ <;> simp [hA]
    · by_cases hB : B = ⊤
      · have hC : C ≠ ⊤ := by
          intro hCtop
          have hbot : (⊤ : (⊤ : BooleanSubalgebra (Set Bool))) = ⊥ := by
            simpa [hB, hCtop] using hdisj.eq_bot
          exact bot_ne_top_boolTop hbot.symm
        have hA : A = ⊤ := top_unique (by simpa [hB] using hle)
        simp [hA, hB, hC]
      · by_cases hC : C = ⊤
        · have hA : A = ⊤ := top_unique (by simpa [hC] using hle)
          simp [hA, hB, hC]
        · have hA0 : 0 ≤ boolMinLowerSetFun A := by by_cases hA : A = ⊤ <;> simp [hA]
          simpa [hB, hC] using hA0
  toIsCoSubadditiveSetFun := by
    rw [isCoSubadditiveSetFun_iff]
    refine ⟨fun A ↦ by by_cases hA : A = ⊤ <;> simp [hA], fun {A B C} hle ↦ ?_⟩
    by_cases hA : A = ⊤
    · by_cases hC : C = ⊥
      · have hB : B = ⊤ := top_unique (by simpa [hA, hC] using hle)
        simp [hA, hB, hC]
      · have hB0 : 0 ≤ boolMinLowerSetFun B := by by_cases hB : B = ⊤ <;> simp [hB]
        rw [hA, boolMinLowerSetFun_top, boolMaxUpperSetFun_of_ne_bot hC]
        linarith
    · have hB0 : 0 ≤ boolMinLowerSetFun B := by by_cases hB : B = ⊤ <;> simp [hB]
      have hC0 : 0 ≤ boolMaxUpperSetFun C := IsSubadditiveSetFun.nonneg C
      rw [boolMinLowerSetFun_of_ne_top hA]
      linarith
  toIsCoSuperadditiveSetFun := by
    rw [isCoSuperadditiveSetFun_iff]
    refine ⟨IsSubadditiveSetFun.mem_Icc, fun {A B C} hdisj hle ↦ ?_⟩
    by_cases hC : C = ⊤
    · have hB : B = ⊥ := by simpa [hC] using hdisj
      have hA : A = ⊤ := top_unique (by simpa [hC] using hle)
      simp [hA, hB, hC, bot_ne_top_boolTop.symm]
    · by_cases hB : B = ⊥
      · have hA0 : 0 ≤ boolMaxUpperSetFun A := IsSubadditiveSetFun.nonneg A
        simpa [hB, hC] using hA0
      · have hA : A ≠ ⊥ := by
          intro hAbot
          apply hB
          exact le_bot_iff.mp (le_sup_left.trans (hle.trans_eq hAbot))
        simp [hA, hB, hC]
  map_top_upper := boolMaxUpperSetFun_of_ne_bot bot_ne_top_boolTop.symm
  map_top_lower := boolMinLowerSetFun_top

/-- Concrete non-additive separation witness: on the disjoint partition `{true} ⊔ {false} = ⊤` of
`Bool`, `boolMinLowerSetFun {true} < boolMaxUpperSetFun {true}` and
`boolMaxUpperSetFun ⊤ < boolMaxUpperSetFun {true} + boolMaxUpperSetFun {false}`. -/
theorem boolMaxMin_strict_gap_and_nonadditive :
    let t : (⊤ : BooleanSubalgebra (Set Bool)) := ⟨{true}, trivial⟩
    let f : (⊤ : BooleanSubalgebra (Set Bool)) := ⟨{false}, trivial⟩
    Disjoint t f ∧ t ⊔ f = ⊤ ∧
      boolMinLowerSetFun t < boolMaxUpperSetFun t ∧
      boolMaxUpperSetFun ⊤ < boolMaxUpperSetFun t + boolMaxUpperSetFun f := by
  intro t f
  have ht_ne_bot : t ≠ ⊥ := by
    intro h
    have hmem : true ∈ (∅ : Set Bool) := by
      simpa using (congrArg (fun s : Set Bool ↦ true ∈ s) (congrArg Subtype.val h)).mp rfl
    exact hmem
  have ht_ne_top : t ≠ ⊤ := by
    intro h
    have hmem : false ∈ ({true} : Set Bool) :=
      (congrArg (fun s : Set Bool ↦ false ∈ s) (congrArg Subtype.val h)).mpr trivial
    simp at hmem
  have hf_ne_bot : f ≠ ⊥ := by
    intro h
    have hmem : false ∈ (∅ : Set Bool) := by
      simpa using (congrArg (fun s : Set Bool ↦ false ∈ s) (congrArg Subtype.val h)).mp rfl
    exact hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjoint_iff]
    ext b
    simp [t, f]
  · ext b
    cases b <;> simp [t, f]
  · rw [boolMinLowerSetFun_of_ne_top ht_ne_top, boolMaxUpperSetFun_of_ne_bot ht_ne_bot]
    norm_num
  · rw [boolMaxUpperSetFun_of_ne_bot bot_ne_top_boolTop.symm,
      boolMaxUpperSetFun_of_ne_bot ht_ne_bot, boolMaxUpperSetFun_of_ne_bot hf_ne_bot]
    norm_num

end NonAdditiveWitness

end MeasureTheory
