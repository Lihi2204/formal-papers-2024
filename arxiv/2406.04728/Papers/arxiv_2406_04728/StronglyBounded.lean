module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.SetAlgebra.Charges
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Strongly Bounded Set Functions, Duality, and Upper/Lower Bounding Charges

This module formalizes Section 3 (`\label{SEC:SBOUNDED}`) of *Monotonic Decompositions of
Submodular Set Functions* (`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»`, built
on the canonical charge and duality carriers of `PaperLib.MeasureTheory.SetAlgebra.Charges`:

1. **Section 3.1 (Upper bounding charges)**:
   - Majorization (`φ ≤ upperCharge`), idempotence on nonnegative charges (`upperCharge = φ`),
     partition-refinement monotonicity, and the finite-domain singleton formula
     `upperCharge X = ∑ x ∈ X, φ {x}`.
   - Monotonicity of `upperCharge` and `upperCharge - φ`, strong-boundedness characterization via
     majorizing nonnegative charges, canonical monotonic sum-decomposition
     `φ = upperCharge + (φ - upperCharge)`, and uniqueness/minimality of `upperCharge`.
   - Countable additivity remark (line 287): when `φ` is strongly bounded, nonnegative, submodular
     with `φ ∅ = 0`, and continuous from below on `ℬ`, `upperCharge ℬ φ` is countably additive on
     disjoint unions in `ℬ` and continuous from below, which in turn implies `φ` is continuous from
     above on decreasing sequences in `ℬ` with empty intersection.
2. **Section 3.2 (Duality and lower bounding charges)**:
   - Properties of the `η`-dual `etaDual η φ` on `IsMSF ℬ η`, the canonical dual `canonDual ℬ φ`,
     vanishing on nonnegative charges, and the double-dual identity
     `canonDual ℬ (canonDual ℬ φ) X = φ X - upperCharge ℬ φ X + upperCharge ℬ (canonDual ℬ φ) X`.
   - **Theorem 3.1**: under `IsStronglyBoundedOn ℬ φ`, `lowerChargeOn ℬ φ` is a nonnegative charge,
     `φ - lowerChargeOn ℬ φ` is increasing on `ℬ`, and `lowerChargeOn ℬ φ` is the unique largest
     charge `α` on `ℬ` such that `φ - α` is increasing on `ℬ`.
   - **Unconditional dual-infimum lower bounding charge**: without requiring `IsStronglyBoundedOn`,
     for every increasing submodular `φ` on `ℬ` with `φ ∅ = 0`,
     `infLowerCharge ℬ φ X := sInf {∑ Q ∈ P.parts, (φ Set.univ - φ Qᶜ) | P measurable partition}`
     defines a real-valued nonnegative charge on `ℬ` that is always the unique largest charge `α`
     with `MonotoneOn (φ - α) ℬ`, and coincides with `lowerChargeOn ℬ φ` whenever
     `IsStronglyBoundedOn ℬ φ` holds.
   - **Remark 3.2 (`\label{REM:STRONG-MAP}`)**: diverging pairs `(upperCharge ℬ φ, φ)` and
     `(φ, lowerChargeOn ℬ φ)`, together with uniqueness/extremality among modular set functions
     vanishing at `∅` forming a diverging pair with `φ`.

## Main declarations

- `Papers.«arxiv-2406.04728».IsContinuousFromBelowOn`,
  `Papers.«arxiv-2406.04728».IsContinuousFromAboveOn`,
  `Papers.«arxiv-2406.04728».IsCountablyAdditiveOn`,
  `Papers.«arxiv-2406.04728».upperCharge_basic_properties`,
  `Papers.«arxiv-2406.04728».isStronglyBoundedOn_iff_exists_nonnegCharge_ge`,
  `Papers.«arxiv-2406.04728».upperCharge_canonical_sumDecomp_unique`,
  `Papers.«arxiv-2406.04728».upperCharge_countablyAdditive_of_continuousFromBelow`,
  `Papers.«arxiv-2406.04728».continuousFromAbove_of_continuousFromBelow_of_stronglyBounded`.
- `Papers.«arxiv-2406.04728».etaDual_basic_properties`,
  `Papers.«arxiv-2406.04728».canonDual_double_apply`,
  `Papers.«arxiv-2406.04728».canonDual_finThreeCapTwo_counterexample`,
  `Papers.«arxiv-2406.04728».theorem_lowerChargeOn_characterization`,
  `Papers.«arxiv-2406.04728».infLowerCharge`,
  `Papers.«arxiv-2406.04728».infLowerCharge_characterization`,
  `Papers.«arxiv-2406.04728».infLowerCharge_eq_lowerChargeOn`,
  `Papers.«arxiv-2406.04728».remark_diverging_upper_and_lower`.

## Source correspondence

Corresponds to Section 3 (`\label{SEC:SBOUNDED}`, Sections 3.1–3.2, equation `\label{EQ:MU-SUP-FG}`,
equation `\label{EQ:ENVELOP}`, Theorem 3.1, and Remark 3.2 `\label{REM:STRONG-MAP}`) of
`decomposition.tex` (`arXiv:2406.04728`).

## Formalization notes

In Section 3.2 (line 311 of `decomposition.tex`), the prose claims `φ** := (φ*)* = 0` and
`upperCharge (φ*) = 0`; while true when `φ` is a charge, both equalities fail for general
increasing submodular functions (witnessed by `canonDual_finThreeCapTwo_counterexample`, where
`upperCharge (φ*) Set.univ = 3 ≠ 0` and `φ** = finThreeCapTwo ≠ 0`). We prove both the paper's
Theorem 3.1 under the standing strong-boundedness hypothesis
(`theorem_lowerChargeOn_characterization`) and the unconditional dual-infimum formulation
(`infLowerCharge_characterization`).
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset Filter
open scoped Topology

/-! ### 1. Section 3.1: Upper Bounding Charges and Continuity Remarks -/

section UpperBoundingCharges

variable {α : Type*}

/-- Continuity from below on a set family `ℬ`: for every monotone sequence `A : ℕ → Set α` in `ℬ`
whose union lies in `ℬ`, `φ (A n) → φ (⋃ n, A n)`. -/
def IsContinuousFromBelowOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  ∀ A : ℕ → Set α, (∀ n, A n ∈ ℬ) → Monotone A → (⋃ n, A n) ∈ ℬ →
    Tendsto (fun n ↦ φ (A n)) atTop (𝓝 (φ (⋃ n, A n)))

/-- Definitional unfolding of `IsContinuousFromBelowOn`. -/
theorem isContinuousFromBelowOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsContinuousFromBelowOn ℬ φ =
      (∀ A : ℕ → Set α, (∀ n, A n ∈ ℬ) → Monotone A → (⋃ n, A n) ∈ ℬ →
        Tendsto (fun n ↦ φ (A n)) atTop (𝓝 (φ (⋃ n, A n)))) := by
  rfl

@[simp, grind =]
theorem isContinuousFromBelowOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsContinuousFromBelowOn ℬ φ ↔
      ∀ A : ℕ → Set α, (∀ n, A n ∈ ℬ) → Monotone A → (⋃ n, A n) ∈ ℬ →
        Tendsto (fun n ↦ φ (A n)) atTop (𝓝 (φ (⋃ n, A n))) := by
  rfl

/-- Continuity from above at `∅` on a set family `ℬ`: for every antitone sequence `B : ℕ → Set α`
in `ℬ` with empty intersection, `φ (B n) → 0`. -/
def IsContinuousFromAboveOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  ∀ B : ℕ → Set α, (∀ n, B n ∈ ℬ) → Antitone B → (⋂ n, B n) = ∅ →
    Tendsto (fun n ↦ φ (B n)) atTop (𝓝 0)

/-- Definitional unfolding of `IsContinuousFromAboveOn`. -/
theorem isContinuousFromAboveOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsContinuousFromAboveOn ℬ φ =
      (∀ B : ℕ → Set α, (∀ n, B n ∈ ℬ) → Antitone B → (⋂ n, B n) = ∅ →
        Tendsto (fun n ↦ φ (B n)) atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem isContinuousFromAboveOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsContinuousFromAboveOn ℬ φ ↔
      ∀ B : ℕ → Set α, (∀ n, B n ∈ ℬ) → Antitone B → (⋂ n, B n) = ∅ →
        Tendsto (fun n ↦ φ (B n)) atTop (𝓝 0) := by
  rfl

/-- Countable additivity on a set family `ℬ`: for every pairwise disjoint sequence `D : ℕ → Set α`
in `ℬ` whose union belongs to `ℬ`, `∑' n, μ (D n) = μ (⋃ n, D n)` with
`Summable (fun n ↦ μ (D n))`. -/
def IsCountablyAdditiveOn (ℬ : Set (Set α)) (μ : Set α → ℝ) : Prop :=
  ∀ D : ℕ → Set α, (∀ n, D n ∈ ℬ) → Pairwise (Function.onFun Disjoint D) → (⋃ n, D n) ∈ ℬ →
    HasSum (fun n ↦ μ (D n)) (μ (⋃ n, D n))

/-- Definitional unfolding of `IsCountablyAdditiveOn`. -/
theorem isCountablyAdditiveOn_def (ℬ : Set (Set α)) (μ : Set α → ℝ) :
    IsCountablyAdditiveOn ℬ μ =
      (∀ D : ℕ → Set α, (∀ n, D n ∈ ℬ) → Pairwise (Function.onFun Disjoint D) →
        (⋃ n, D n) ∈ ℬ → HasSum (fun n ↦ μ (D n)) (μ (⋃ n, D n))) := by
  rfl

@[simp, grind =]
theorem isCountablyAdditiveOn_iff (ℬ : Set (Set α)) (μ : Set α → ℝ) :
    IsCountablyAdditiveOn ℬ μ ↔
      ∀ D : ℕ → Set α, (∀ n, D n ∈ ℬ) → Pairwise (Function.onFun Disjoint D) →
        (⋃ n, D n) ∈ ℬ → HasSum (fun n ↦ μ (D n)) (μ (⋃ n, D n)) := by
  rfl

/-- Summary of the basic Section 3.1 properties of `upperCharge` on a set algebra `(α, ℬ)`:
majorization, partition-refinement monotonicity, monotonicity of `upperCharge` and
`upperCharge - φ`, and idempotence on nonnegative charges. -/
theorem upperCharge_basic_properties {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ X ∈ ℬ, 0 ≤ φ X)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    (∀ X ∈ ℬ, φ X ≤ upperCharge ℬ φ X) ∧
      (∀ {S : Set α} {Q P : Finpartition S}, Q ≤ P → IsAlgebraPartition ℬ Q →
        partitionSum P φ ≤ partitionSum Q φ) ∧
      MonotoneOn (upperCharge ℬ φ) ℬ ∧
      MonotoneOn (upperCharge ℬ φ - φ) ℬ ∧
      IsNonnegChargeOn ℬ (upperCharge ℬ φ) := by
  obtain ⟨huc, hmono_diff, -, -, -⟩ := upperCharge_spec hℬ hsub h0 hnn hsb
  exact ⟨fun _ hX ↦ le_upperCharge h0 hsb hX,
    fun hQP hQ ↦ partitionSum_le_of_le hℬ hsub h0 hQP hQ,
    huc.monotoneOn hℬ, hmono_diff, huc⟩

/-- Every nonnegative charge on a set algebra `ℬ` is strongly bounded and equals its own
`upperCharge` on `ℬ`. -/
theorem upperCharge_eq_self_for_nonnegCharge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set α → ℝ} (hμ : IsNonnegChargeOn ℬ μ) :
    IsStronglyBoundedOn ℬ μ ∧ ∀ X ∈ ℬ, upperCharge ℬ μ X = μ X :=
  upperCharge_eq_self_of_isNonnegChargeOn hℬ hμ

/-- On a finite ground type, `upperCharge Set.univ φ X = ∑ x ∈ X, φ {x}` for every nonnegative
submodular `φ` with `φ ∅ = 0`. -/
theorem upperCharge_finite_singleton_formula [Finite α] {φ : Set α → ℝ}
    (hsub : IsSubmodularOn Set.univ φ) (h0 : φ ∅ = 0) (hnn : ∀ X, 0 ≤ φ X) :
    IsStronglyBoundedOn Set.univ φ ∧
      ∀ X : Set α, upperCharge Set.univ φ X = ∑ x ∈ (Set.toFinite X).toFinset, φ {x} :=
  upperCharge_eq_sum_singletons hsub h0 hnn

/-- Characterization of strong boundedness (Section 3.1, line 287): a nonnegative submodular set
function `φ` on `ℬ` with `φ ∅ = 0` is strongly bounded if and only if there exists a nonnegative
charge `μ` on `ℬ` majorizing `φ` on `ℬ` (and in particular this holds for nonnegative modular
functions). -/
theorem isStronglyBoundedOn_iff_exists_nonnegCharge_ge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ X ∈ ℬ, 0 ≤ φ X) :
    IsStronglyBoundedOn ℬ φ ↔
      ∃ μ : Set α → ℝ, IsNonnegChargeOn ℬ μ ∧ ∀ X ∈ ℬ, φ X ≤ μ X := by
  constructor
  · intro hsb
    exact ⟨upperCharge ℬ φ, isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb,
      fun _ hX ↦ le_upperCharge h0 hsb hX⟩
  · rintro ⟨μ, hμ, hle⟩
    exact isStronglyBoundedOn_of_le_charge hℬ hμ.isChargeOn hle

/-- Canonical upper-charge sum-decomposition and minimality (Section 3.1, lines 287–293):
`φ = upperCharge ℬ φ + (φ - upperCharge ℬ φ)` decomposes `φ` into a nonnegative charge and a
decreasing submodular set function, and `upperCharge ℬ φ` is the unique smallest nonnegative
charge majorizing `φ` (and hence the unique smallest nonnegative charge occurring in such a
decomposition). -/
theorem upperCharge_canonical_sumDecomp_unique {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ X ∈ ℬ, 0 ≤ φ X)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsNonnegChargeOn ℬ (upperCharge ℬ φ) ∧
      IsSumDecompOn ℬ φ (upperCharge ℬ φ) (φ - upperCharge ℬ φ) ∧
      (∀ μ ψ : Set α → ℝ, IsNonnegChargeOn ℬ μ → IsSumDecompOn ℬ φ μ ψ →
        ∀ X ∈ ℬ, upperCharge ℬ φ X ≤ μ X) ∧
      (∀ μ : Set α → ℝ, IsNonnegChargeOn ℬ μ → (∀ X ∈ ℬ, φ X ≤ μ X) →
        (∀ ν : Set α → ℝ, IsNonnegChargeOn ℬ ν → (∀ X ∈ ℬ, φ X ≤ ν X) →
          ∀ X ∈ ℬ, μ X ≤ ν X) →
        ∀ X ∈ ℬ, μ X = upperCharge ℬ φ X) := by
  obtain ⟨huc, -, -, hdec, -⟩ := upperCharge_spec hℬ hsub h0 hnn hsb
  exact ⟨huc, hdec,
    fun _ _ hμ hμdec _ hX ↦ upperCharge_le_of_isSumDecompOn hℬ hμ hμdec hX,
    fun _ hμ hle hmin _ hX ↦ eq_upperCharge_of_minimal hℬ hsub h0 hnn hsb hμ hle hmin hX⟩

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity from below of `upperCharge ℬ φ` when `φ` is strongly bounded, nonnegative,
submodular with `φ ∅ = 0`, and continuous from below on `ℬ` (Section 3.1, line 287). -/
theorem upperCharge_continuousFromBelow_of_continuousFromBelow {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0)
    (hnn : ∀ X ∈ ℬ, 0 ≤ φ X) (hsb : IsStronglyBoundedOn ℬ φ)
    (hcont : IsContinuousFromBelowOn ℬ φ) :
    IsContinuousFromBelowOn ℬ (upperCharge ℬ φ) := by
  intro A hA hAmono hU
  have huc : IsNonnegChargeOn ℬ (upperCharge ℬ φ) :=
    isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have huc_mono : Monotone (fun n ↦ upperCharge ℬ φ (A n)) := fun m n hmn ↦
    huc.monotoneOn hℬ (hA m) (hA n) (hAmono hmn)
  have huc_le : ∀ n : ℕ, upperCharge ℬ φ (A n) ≤ upperCharge ℬ φ (⋃ k, A k) := fun n ↦
    huc.monotoneOn hℬ (hA n) hU (Set.subset_iUnion A n)
  have hbdd : BddAbove (Set.range (fun n ↦ upperCharge ℬ φ (A n))) :=
    ⟨upperCharge ℬ φ (⋃ k, A k), by rintro _ ⟨n, rfl⟩; exact huc_le n⟩
  set L : ℝ := ⨆ n : ℕ, upperCharge ℬ φ (A n)
  have htend : Tendsto (fun n ↦ upperCharge ℬ φ (A n)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup huc_mono hbdd
  have hL_le : L ≤ upperCharge ℬ φ (⋃ k, A k) := ciSup_le huc_le
  have hL_ge : upperCharge ℬ φ (⋃ k, A k) ≤ L := by
    have hL_nn : 0 ≤ L := (upperCharge_nonneg ℬ φ (A 0)).trans (le_ciSup hbdd 0)
    rw [upperCharge_def]
    refine ENNReal.toReal_le_of_le_ofReal hL_nn ?_
    rw [upperChargeENNReal_def]
    refine iSup₂_le fun P hP ↦ ENNReal.ofReal_le_ofReal ?_
    have hpart_tend : ∀ Q ∈ P.parts,
        Tendsto (fun n ↦ φ (Q ∩ A n)) atTop (𝓝 (φ Q)) := fun Q hQ ↦ by
      have hcovQ : (⋃ n, Q ∩ A n) = Q := by
        rw [← Set.inter_iUnion]
        exact Set.inter_eq_left.mpr (P.le hQ)
      have hQA_mem : ∀ n, Q ∩ A n ∈ ℬ := fun n ↦ hℬ.inter_mem (hP.mem hQ) (hA n)
      have hQA_mono : Monotone (fun n ↦ Q ∩ A n) := fun m n hmn ↦
        Set.inter_subset_inter_right Q (hAmono hmn)
      have h := hcont (fun n ↦ Q ∩ A n) hQA_mem hQA_mono (hcovQ.symm ▸ hP.mem hQ)
      rwa [hcovQ] at h
    have hsum_tend : Tendsto (fun n ↦ ∑ Q ∈ P.parts, φ (Q ∩ A n)) atTop
        (𝓝 (partitionSum P φ)) := by
      rw [partitionSum_def]
      exact tendsto_sum_finset P.parts hpart_tend
    have hsum_le : ∀ n : ℕ, ∑ Q ∈ P.parts, φ (Q ∩ A n) ≤ L := fun n ↦ by
      let Pn := P.restrict (Set.subset_iUnion A n)
      have hPn : IsAlgebraPartition ℬ Pn :=
        hP.restrict hℬ (hA n) (Set.subset_iUnion A n)
      have hEq : partitionSum Pn φ = ∑ Q ∈ P.parts, φ (Q ∩ A n) := by
        rw [partitionSum_def]
        exact Finpartition.sum_restrict P (Set.subset_iUnion A n) φ h0
      rw [← hEq]
      exact (partitionSum_le_upperCharge hsb (hA n) hPn).trans (le_ciSup hbdd n)
    exact le_of_tendsto hsum_tend (Eventually.of_forall hsum_le)
  have hLeq : L = upperCharge ℬ φ (⋃ k, A k) := le_antisymm hL_le hL_ge
  rwa [hLeq] at htend

/-- Countable additivity of `upperCharge ℬ φ` on disjoint unions in `ℬ` (Section 3.1, line 287):
when `φ` is strongly bounded, nonnegative, submodular with `φ ∅ = 0`, and continuous from below on
`ℬ`, `upperCharge ℬ φ` is a countably additive measure on `ℬ` (in particular
`upperCharge ℬ φ (⋃ n, D n) = ∑' n, upperCharge ℬ φ (D n)`). -/
theorem upperCharge_countablyAdditive_of_continuousFromBelow {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0)
    (hnn : ∀ X ∈ ℬ, 0 ≤ φ X) (hsb : IsStronglyBoundedOn ℬ φ)
    (hcont : IsContinuousFromBelowOn ℬ φ) :
    IsCountablyAdditiveOn ℬ (upperCharge ℬ φ) ∧
      ∀ D : ℕ → Set α, (∀ n, D n ∈ ℬ) → Pairwise (Function.onFun Disjoint D) → (⋃ n, D n) ∈ ℬ →
        upperCharge ℬ φ (⋃ n, D n) = ∑' n, upperCharge ℬ φ (D n) := by
  have huc : IsNonnegChargeOn ℬ (upperCharge ℬ φ) :=
    isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have huc_cont := upperCharge_continuousFromBelow_of_continuousFromBelow hℬ hsub h0 hnn hsb hcont
  have hca : IsCountablyAdditiveOn ℬ (upperCharge ℬ φ) := by
    intro D hD hdisj hU
    let A : ℕ → Set α := fun n ↦ ⋃ k ∈ Finset.range n, D k
    have hA_mem : ∀ n, A n ∈ ℬ := fun n ↦
      hℬ.biUnion_mem (Finset.range n) fun k _ ↦ hD k
    have hA_mono : Monotone A := fun m n hmn x hx ↦ by
      simp only [A, Set.mem_iUnion, Finset.mem_range] at hx ⊢
      obtain ⟨k, hk, hxk⟩ := hx
      exact ⟨k, hk.trans_le hmn, hxk⟩
    have hA_union : (⋃ n, A n) = ⋃ k, D k := by
      ext x
      simp only [A, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨_, k, _, hxk⟩ ↦ ⟨k, hxk⟩, fun ⟨k, hxk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hxk⟩⟩
    have hpartial : ∀ n : ℕ, ∑ k ∈ Finset.range n, upperCharge ℬ φ (D k) =
        upperCharge ℬ φ (A n) := by
      intro n
      induction n with
      | zero =>
        simp [A]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hdj : Disjoint (A m) (D m) := by
          rw [Set.disjoint_left]
          intro x hxA hxD
          simp only [A, Set.mem_iUnion, Finset.mem_range] at hxA
          obtain ⟨k, hkm, hxk⟩ := hxA
          exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt hkm)) hxk hxD
        have hAs : A (m + 1) = A m ∪ D m := by
          ext x
          simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
          constructor
          · rintro ⟨k, hk, hxk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inl ⟨k, hlt, hxk⟩
            · exact Or.inr hxk
          · rintro (⟨k, hk, hxk⟩ | hxm)
            · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
            · exact ⟨m, Nat.lt_succ_self m, hxm⟩
        rw [hAs, huc.isChargeOn.disjoint_union (hA_mem m) (hD m) hdj]
    have htend := huc_cont A hA_mem hA_mono (hA_union.symm ▸ hU)
    rw [hA_union] at htend
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ upperCharge_nonneg ℬ φ (D n))]
    simpa only [hpartial] using htend
  exact ⟨hca, fun D hD hdisj hU ↦ (hca D hD hdisj hU).tsum_eq.symm⟩

/-- Continuity from above at `∅` (Section 3.1, line 287): if `φ` is strongly bounded, nonnegative,
submodular with `φ ∅ = 0`, and continuous from below on `ℬ`, then `φ` is also continuous from above
on decreasing sequences in `ℬ` with empty intersection. -/
theorem continuousFromAbove_of_continuousFromBelow_of_stronglyBounded {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0)
    (hnn : ∀ X ∈ ℬ, 0 ≤ φ X) (hsb : IsStronglyBoundedOn ℬ φ)
    (hcont : IsContinuousFromBelowOn ℬ φ) :
    IsContinuousFromAboveOn ℬ φ := by
  intro B hB hBanti hI
  have huc : IsNonnegChargeOn ℬ (upperCharge ℬ φ) :=
    isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have huc_cont := upperCharge_continuousFromBelow_of_continuousFromBelow hℬ hsub h0 hnn hsb hcont
  let A : ℕ → Set α := fun n ↦ (B n)ᶜ
  have hA_mem : ∀ n, A n ∈ ℬ := fun n ↦ hℬ.compl_mem (hB n)
  have hA_mono : Monotone A := fun m n hmn ↦ Set.compl_subset_compl.mpr (hBanti hmn)
  have hA_union : (⋃ n, A n) = Set.univ := by
    rw [← Set.compl_iInter, hI, Set.compl_empty]
  have hAtend := huc_cont A hA_mem hA_mono (hA_union.symm ▸ hℬ.univ_mem)
  rw [hA_union] at hAtend
  have hBtend : Tendsto (fun n ↦ upperCharge ℬ φ (B n)) atTop (𝓝 0) := by
    have heq : ∀ n, upperCharge ℬ φ (B n) =
        upperCharge ℬ φ Set.univ - upperCharge ℬ φ (A n) := fun n ↦ by
      have hc := huc.isChargeOn.compl hℬ (hB n)
      dsimp only [A]; linarith
    simp_rw [heq]
    have hsub_t : Tendsto (fun n ↦ upperCharge ℬ φ Set.univ - upperCharge ℬ φ (A n)) atTop
        (𝓝 (upperCharge ℬ φ Set.univ - upperCharge ℬ φ Set.univ)) :=
      (tendsto_const_nhds (x := upperCharge ℬ φ Set.univ)).sub hAtend
    rwa [sub_self] at hsub_t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBtend
    (fun n ↦ hnn (B n) (hB n)) (fun n ↦ le_upperCharge h0 hsb (hB n))

end UpperBoundingCharges

/-! ### 2. Section 3.2: Duality, Theorem 3.1, Unconditional Lower Charge, and Remark 3.2 -/

section DualityAndLowerCharge

variable {α : Type*}

/-- Basic Section 3.2 properties of `etaDual` and `canonDual` (lines 297–311):
`etaDual η` preserves `IsMSF ℬ η`, vanishes on `η`, satisfies `upperCharge (etaDual η φ) ≤ η`
(`\label{EQ:ENVELOP}`), and `canonDual` vanishes identically on nonnegative charges. -/
theorem etaDual_basic_properties {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {η φ : Set α → ℝ}
    (hη : IsNonnegChargeOn ℬ η) (hφ : IsMSF ℬ η φ) :
    IsMSF ℬ η η ∧
      (∀ X ∈ ℬ, etaDual η η X = 0) ∧
      IsMSF ℬ η (etaDual η φ) ∧
      (∀ X ∈ ℬ, upperCharge ℬ (etaDual η φ) X ≤ η X) ∧
      (∀ X ∈ ℬ, canonDual ℬ η X = 0) := by
  have hd : IsMSF ℬ η (etaDual η φ) := etaDual.isMSF hℬ hη.isChargeOn hφ
  exact ⟨hη.isMSF hℬ,
    fun _ hX ↦ etaDual_self hℬ hη.isChargeOn hX,
    hd,
    fun _ hX ↦ upperCharge_le_of_le_nonnegCharge hℬ hη (fun _ hY ↦ hd.le hY) hX,
    fun _ hX ↦ canonDual_eq_zero_of_isNonnegChargeOn hℬ hη hX⟩

/-- Double canonical dual identity (Section 3.2, lines 318–322): for strongly bounded increasing
submodular `φ` with `φ ∅ = 0`,
`φ**(X) = φ(X) - upperCharge(X) + upperCharge(φ*)(X)` for all `X ∈ ℬ`. -/
theorem canonDual_double_apply {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) {X : Set α} (hX : X ∈ ℬ) :
    canonDual ℬ (canonDual ℬ φ) X =
      φ X - upperCharge ℬ φ X + upperCharge ℬ (canonDual ℬ φ) X := by
  have hlow := lowerChargeOn_eq_sub_upperCharge hℬ hsub hmono h0 hsb hX
  rw [lowerChargeOn_apply] at hlow
  linarith

/-- **Section 3.2 formalization note counterexample (`decomposition.tex:311`)**: the prose claims
`φ** := (φ*)* = 0` and `upperCharge (φ*) = 0`, which holds for charges but fails in general.
On `finThreeCapTwo` (`U_{2,3}` on `Fin 3`), `φ* X = if X = ∅ then 0 else 1`, so
`upperCharge Set.univ (φ*) Set.univ = 3 ≠ 0` and `φ** = finThreeCapTwo ≠ 0`. -/
theorem canonDual_finThreeCapTwo_counterexample :
    IsSubmodularOn Set.univ finThreeCapTwo ∧
      MonotoneOn finThreeCapTwo Set.univ ∧
      finThreeCapTwo ∅ = 0 ∧
      IsStronglyBoundedOn Set.univ finThreeCapTwo ∧
      upperCharge Set.univ (canonDual Set.univ finThreeCapTwo) Set.univ = 3 ∧
      upperCharge Set.univ (canonDual Set.univ finThreeCapTwo) Set.univ ≠ 0 ∧
      canonDual Set.univ (canonDual Set.univ finThreeCapTwo) = finThreeCapTwo ∧
      canonDual Set.univ (canonDual Set.univ finThreeCapTwo) Set.univ = 2 ∧
      canonDual Set.univ (canonDual Set.univ finThreeCapTwo) ≠ 0 := by
  classical
  obtain ⟨hsub, hmono, h0, -, hsb, -, -⟩ := finThreeCapTwo_witness
  have hnn : ∀ X : Set (Fin 3), 0 ≤ finThreeCapTwo X :=
    fun X ↦ hmono.nonneg_of_empty_eq_zero (Set.mem_univ _) h0 (Set.mem_univ X)
  have hfin : ∀ X : Set (Fin 3),
      finThreeCapTwo X = min (((Set.toFinite X).toFinset.card : ℕ) : ℝ) 2 := fun X ↦ by
    refine congrArg (min · (2 : ℝ)) (congrArg Nat.cast (congrArg Finset.card ?_))
    ext y; simp
  have hsing : ∀ x : Fin 3, finThreeCapTwo {x} = 1 := fun x ↦ by
    have hfilt : (Set.toFinite ({x} : Set (Fin 3))).toFinset = {x} := by ext y; simp
    rw [hfin, hfilt, Finset.card_singleton]; norm_num
  have huc : ∀ X : Set (Fin 3),
      upperCharge Set.univ finThreeCapTwo X =
        ((Set.toFinite X).toFinset.card : ℝ) := fun X ↦ by
    rw [(upperCharge_eq_sum_singletons hsub h0 hnn).2 X]
    simp_rw [hsing]
    simp
  have huniv_card : (Set.toFinite (Set.univ : Set (Fin 3))).toFinset.card = 3 := by
    have hfilt : (Set.toFinite (Set.univ : Set (Fin 3))).toFinset = Finset.univ := by ext y; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have huniv : finThreeCapTwo Set.univ = 2 := by
    rw [hfin, huniv_card]; norm_num
  have hstar_eq : ∀ X : Set (Fin 3),
      canonDual Set.univ finThreeCapTwo X = if X = ∅ then 0 else 1 := fun X ↦ by
    rw [canonDual_apply, huc, huniv, hfin]
    have hcompl_card : (Set.toFinite Xᶜ).toFinset.card + (Set.toFinite X).toFinset.card = 3 := by
      have hdisj : Disjoint (Set.toFinite Xᶜ).toFinset (Set.toFinite X).toFinset := by
        rw [Finset.disjoint_left]; intro y hyc hy
        rw [Set.Finite.mem_toFinset] at hyc hy
        exact hyc hy
      have hun : (Set.toFinite Xᶜ).toFinset ∪ (Set.toFinite X).toFinset = Finset.univ := by
        ext y; simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_compl_iff,
          Finset.mem_univ, iff_true]; exact not_or_of_imp id
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    have hle : (Set.toFinite X).toFinset.card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    by_cases hXe : X = ∅
    · subst hXe
      have hc0 : (Set.toFinite (∅ : Set (Fin 3))).toFinset.card = 0 := by simp
      rw [hc0, show (Set.toFinite (∅ : Set (Fin 3))ᶜ).toFinset.card = 3 by omega]
      simp; norm_num
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hXe
      have hpos : 1 ≤ (Set.toFinite X).toFinset.card :=
        Finset.card_pos.mpr ⟨x, (Set.toFinite X).mem_toFinset.mpr hx⟩
      rcases (by omega : (Set.toFinite X).toFinset.card = 1 ∨
          (Set.toFinite X).toFinset.card = 2 ∨ (Set.toFinite X).toFinset.card = 3) with
          hc1 | hc2 | hc3
      · rw [hc1, show (Set.toFinite Xᶜ).toFinset.card = 2 by omega]; simp [hXe]
      · rw [hc2, show (Set.toFinite Xᶜ).toFinset.card = 1 by omega]; simp [hXe]
      · rw [hc3, show (Set.toFinite Xᶜ).toFinset.card = 0 by omega]; simp [hXe]; norm_num
  have hmsf := canonDual.isMSF isSetAlgebra_univ hsub hmono h0 hsb
  have hnn_star : ∀ X : Set (Fin 3), 0 ≤ canonDual Set.univ finThreeCapTwo X :=
    fun X ↦ hmsf.nonneg (Set.mem_univ _) (Set.mem_univ X)
  have huc_star : ∀ X : Set (Fin 3),
      upperCharge Set.univ (canonDual Set.univ finThreeCapTwo) X =
        ((Set.toFinite X).toFinset.card : ℝ) := fun X ↦ by
    rw [(upperCharge_eq_sum_singletons hmsf.isSubmodularOn hmsf.empty_eq_zero hnn_star).2 X]
    have hsing_s : ∀ x : Fin 3, canonDual Set.univ finThreeCapTwo {x} = 1 := fun x ↦ by
      rw [hstar_eq]; simp [Set.singleton_ne_empty]
    simp_rw [hsing_s]
    simp
  have huc_star_univ : upperCharge Set.univ (canonDual Set.univ finThreeCapTwo) Set.univ = 3 := by
    rw [huc_star, huniv_card]; norm_num
  have hdbl : canonDual Set.univ (canonDual Set.univ finThreeCapTwo) = finThreeCapTwo := by
    ext X
    rw [canonDual_double_apply isSetAlgebra_univ hsub hmono h0 hsb (Set.mem_univ X),
      huc X, huc_star X]
    ring
  refine ⟨hsub, hmono, h0, hsb, huc_star_univ, by rw [huc_star_univ]; norm_num, hdbl,
    by rw [hdbl, huniv], fun h0eq ↦ by
      have := congrFun h0eq Set.univ
      rw [hdbl, huniv] at this
      norm_num at this⟩

/-- **Theorem 3.1** (Section 3.2, lines 313–334): under `IsStronglyBoundedOn ℬ φ` (the standing
context of Section 3 so `canonDual` is real-valued), for any increasing submodular `φ` on a set
algebra `ℬ` with `φ ∅ = 0`, `lowerChargeOn ℬ φ = φ - φ** = upperCharge ℬ φ - upperCharge ℬ (φ*)`
is a nonnegative charge on `ℬ`, `φ - lowerChargeOn ℬ φ` is increasing on `ℬ`, and
`lowerChargeOn ℬ φ` is the unique largest charge `α` on `ℬ` such that `φ - α` is increasing on
`ℬ`. -/
theorem theorem_lowerChargeOn_characterization {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    (∀ X ∈ ℬ, lowerChargeOn ℬ φ X =
        upperCharge ℬ φ X - upperCharge ℬ (canonDual ℬ φ) X) ∧
      IsNonnegChargeOn ℬ (lowerChargeOn ℬ φ) ∧
      MonotoneOn (φ - lowerChargeOn ℬ φ) ℬ ∧
      (∀ μ : Set α → ℝ, IsChargeOn ℬ μ → MonotoneOn (φ - μ) ℬ →
        ∀ X ∈ ℬ, μ X ≤ lowerChargeOn ℬ φ X) ∧
      (∀ μ : Set α → ℝ, IsChargeOn ℬ μ → MonotoneOn (φ - μ) ℬ →
        (∀ ν : Set α → ℝ, IsChargeOn ℬ ν → MonotoneOn (φ - ν) ℬ →
          ∀ X ∈ ℬ, ν X ≤ μ X) →
        ∀ X ∈ ℬ, μ X = lowerChargeOn ℬ φ X) := by
  obtain ⟨hlow, hmono_sub, hmax⟩ := lowerChargeOn_spec hℬ hsub hmono h0 hsb
  exact ⟨fun _ hX ↦ lowerChargeOn_eq_sub_upperCharge hℬ hsub hmono h0 hsb hX,
    hlow, hmono_sub, hmax,
    fun _ hμ hmonoμ hμmax _ hX ↦
      eq_lowerChargeOn_of_maximal hℬ hsub hmono h0 hsb hμ hmonoμ hμmax hX⟩

/-! #### Unconditional Dual-Infimum Lower Bounding Charge (without strong boundedness) -/

/-- The dual marginal cost `φ(Set.univ) - φ(Qᶜ)` summed over the parts `Q ∈ P.parts` of a finite
partition `P : Finpartition X`. -/
def dualPartitionSum (φ : Set α → ℝ) {X : Set α} (P : Finpartition X) : ℝ :=
  ∑ Q ∈ P.parts, (φ Set.univ - φ Qᶜ)

/-- Definitional unfolding of `dualPartitionSum`. -/
theorem dualPartitionSum_def (φ : Set α → ℝ) {X : Set α} (P : Finpartition X) :
    dualPartitionSum φ P = ∑ Q ∈ P.parts, (φ Set.univ - φ Qᶜ) := by
  rfl

/-- Unconditional lower bounding charge defined for any set function `φ` on a set algebra `ℬ` as
the infimum of `∑ Q ∈ P.parts, (φ Set.univ - φ Qᶜ)` over all finite measurable partitions `P` of
`X`. -/
noncomputable def infLowerCharge (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) : ℝ :=
  sInf ((fun P : {P : Finpartition X // IsAlgebraPartition ℬ P} ↦
    dualPartitionSum φ P.1) '' Set.univ)

/-- Definitional unfolding of `infLowerCharge`. -/
theorem infLowerCharge_def (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) :
    infLowerCharge ℬ φ X =
      sInf ((fun P : {P : Finpartition X // IsAlgebraPartition ℬ P} ↦
        dualPartitionSum φ P.1) '' Set.univ) := by
  rfl

private lemma dualPartitionSum_nonneg {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hmono : MonotoneOn φ ℬ) {X : Set α} {P : Finpartition X} (hP : IsAlgebraPartition ℬ P) :
    0 ≤ dualPartitionSum φ P := by
  rw [dualPartitionSum_def]
  exact Finset.sum_nonneg fun Q hQ ↦
    sub_nonneg.mpr (hmono (hℬ.compl_mem (hP.mem hQ)) hℬ.univ_mem (Set.subset_univ Qᶜ))

private lemma dualPartitionSum_nonempty {ℬ : Set (Set α)} {X : Set α} (hX : X ∈ ℬ)
    (φ : Set α → ℝ) :
    ((fun P : {P : Finpartition X // IsAlgebraPartition ℬ P} ↦
      dualPartitionSum φ P.1) '' Set.univ).Nonempty :=
  ⟨dualPartitionSum φ (⊤ : Finpartition X),
    ⟨⟨⊤, isAlgebraPartition_top hX⟩, Set.mem_univ _, rfl⟩⟩

private lemma dualPartitionSum_bddBelow {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hmono : MonotoneOn φ ℬ) (X : Set α) :
    BddBelow ((fun P : {P : Finpartition X // IsAlgebraPartition ℬ P} ↦
      dualPartitionSum φ P.1) '' Set.univ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨P, hP⟩, _, rfl⟩
  exact dualPartitionSum_nonneg hℬ hmono hP

/-- For any increasing `φ` on a set algebra `ℬ`, `infLowerCharge ℬ φ X` is nonnegative. -/
theorem infLowerCharge_nonneg {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hmono : MonotoneOn φ ℬ) (X : Set α) : 0 ≤ infLowerCharge ℬ φ X := by
  rw [infLowerCharge_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨⟨P, hP⟩, _, rfl⟩
  exact dualPartitionSum_nonneg hℬ hmono hP

/-- `infLowerCharge ℬ φ ∅ = 0` for every set algebra `ℬ` and increasing `φ`. -/
@[simp, grind =]
theorem infLowerCharge_empty {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hmono : MonotoneOn φ ℬ) : infLowerCharge ℬ φ ∅ = 0 := by
  apply le_antisymm
  · rw [infLowerCharge_def]
    have hP : IsAlgebraPartition ℬ (Finpartition.empty (Set α)) := isAlgebraPartition_empty ℬ
    have hle := csInf_le (dualPartitionSum_bddBelow hℬ hmono ∅)
      ⟨⟨Finpartition.empty (Set α), hP⟩, Set.mem_univ _, rfl⟩
    simpa [dualPartitionSum_def] using hle
  · exact infLowerCharge_nonneg hℬ hmono ∅

/-- Every measurable partition `P` of `X` bounds `infLowerCharge ℬ φ X` from above. -/
theorem infLowerCharge_le_dualPartitionSum {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hmono : MonotoneOn φ ℬ) {X : Set α} {P : Finpartition X}
    (hP : IsAlgebraPartition ℬ P) :
    infLowerCharge ℬ φ X ≤ dualPartitionSum φ P := by
  rw [infLowerCharge_def]
  exact csInf_le (dualPartitionSum_bddBelow hℬ hmono X) ⟨⟨P, hP⟩, Set.mem_univ _, rfl⟩

/-- `infLowerCharge ℬ φ X ≤ φ Set.univ - φ Xᶜ` for every `X ∈ ℬ`. -/
theorem infLowerCharge_le_sub_compl {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hmono : MonotoneOn φ ℬ) {X : Set α} (hX : X ∈ ℬ) :
    infLowerCharge ℬ φ X ≤ φ Set.univ - φ Xᶜ := by
  by_cases hXe : X = ∅
  · subst hXe
    rw [infLowerCharge_empty hℬ hmono, Set.compl_empty, sub_self]
  · let P := Finpartition.indiscrete hXe
    have hP : IsAlgebraPartition ℬ P := isAlgebraPartition_indiscrete hXe hX
    have hle := infLowerCharge_le_dualPartitionSum hℬ hmono hP
    simpa [dualPartitionSum_def, P] using hle

/-- Superadditivity of the dual marginal `Q ↦ φ Set.univ - φ Qᶜ` on disjoint sets in `ℬ` when `φ`
is submodular on `ℬ`. -/
private lemma sub_compl_disjoint_superadd {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ)
    (hdj : Disjoint A B) :
    (φ Set.univ - φ Aᶜ) + (φ Set.univ - φ Bᶜ) ≤ φ Set.univ - φ (A ∪ B)ᶜ := by
  have hs := hsub (hℬ.compl_mem hA) (hℬ.compl_mem hB)
  have hU : Aᶜ ∪ Bᶜ = Set.univ := by rw [← Set.compl_inter, hdj.inter_eq, Set.compl_empty]
  have hI : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := (Set.compl_union A B).symm
  rw [hU, hI] at hs
  linarith

/-- **Unconditional dual-infimum lower bounding charge theorem** (without `IsStronglyBoundedOn`):
for ANY increasing submodular `φ` on a set algebra `ℬ` with `φ ∅ = 0`, `infLowerCharge ℬ φ` is a
nonnegative charge on `ℬ`, `φ - infLowerCharge ℬ φ` is increasing on `ℬ`, and `infLowerCharge ℬ φ`
is the unique largest charge `μ` on `ℬ` such that `φ - μ` is increasing on `ℬ`. -/
theorem infLowerCharge_characterization {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (_h0 : φ ∅ = 0) :
    IsNonnegChargeOn ℬ (infLowerCharge ℬ φ) ∧
      MonotoneOn (φ - infLowerCharge ℬ φ) ℬ ∧
      (∀ μ : Set α → ℝ, IsChargeOn ℬ μ → MonotoneOn (φ - μ) ℬ →
        ∀ X ∈ ℬ, μ X ≤ infLowerCharge ℬ φ X) ∧
      (∀ μ : Set α → ℝ, IsChargeOn ℬ μ → MonotoneOn (φ - μ) ℬ →
        (∀ ν : Set α → ℝ, IsChargeOn ℬ ν → MonotoneOn (φ - ν) ℬ →
          ∀ X ∈ ℬ, ν X ≤ μ X) →
        ∀ X ∈ ℬ, μ X = infLowerCharge ℬ φ X) := by
  classical
  have hdisj_add : ∀ {A B : Set α}, A ∈ ℬ → B ∈ ℬ → Disjoint A B →
      infLowerCharge ℬ φ (A ∪ B) = infLowerCharge ℬ φ A + infLowerCharge ℬ φ B := by
    intro A B hA hB hdj
    apply le_antisymm
    · have hle_comb : ∀ (PA : Finpartition A) (_ : IsAlgebraPartition ℬ PA)
          (PB : Finpartition B) (_ : IsAlgebraPartition ℬ PB),
          infLowerCharge ℬ φ (A ∪ B) ≤ dualPartitionSum φ PA + dualPartitionSum φ PB := by
        intro PA hPA PB hPB
        let s : Fin 2 → Set α
          | 0 => A
          | 1 => B
        let Ps : ∀ i : Fin 2, Finpartition (s i)
          | 0 => PA
          | 1 => PB
        have hsup : (Finset.univ : Finset (Fin 2)).SupIndep s := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro i _ j _ hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hdj
          · exact hdj.symm
          · exact (hij rfl).elim
        have hcov : (Finset.univ : Finset (Fin 2)).sup s = A ∪ B := by
          rw [Finset.sup_set_eq_biUnion]
          ext x; simp [s, Fin.exists_fin_two]
        let P : Finpartition (A ∪ B) := (Finpartition.combine Ps hsup).copy hcov
        have hP : IsAlgebraPartition ℬ P := by
          intro C hC
          rw [Finpartition.copy_parts, Finpartition.combine_parts, Finset.mem_biUnion] at hC
          obtain ⟨i, _, hiC⟩ := hC
          fin_cases i
          · exact hPA.mem hiC
          · exact hPB.mem hiC
        have hsumP : dualPartitionSum φ P = dualPartitionSum φ PA + dualPartitionSum φ PB := by
          rw [dualPartitionSum_def, Finpartition.copy_parts,
            Finpartition.sum_combine Ps hsup (fun Q ↦ φ Set.univ - φ Qᶜ),
            Fin.sum_univ_two, dualPartitionSum_def, dualPartitionSum_def]
        rw [← hsumP]
        exact infLowerCharge_le_dualPartitionSum hℬ hmono hP
      have h1 : ∀ (PA : Finpartition A) (_ : IsAlgebraPartition ℬ PA),
          infLowerCharge ℬ φ (A ∪ B) - dualPartitionSum φ PA ≤ infLowerCharge ℬ φ B := by
        intro PA hPA
        rw [infLowerCharge_def ℬ φ B]
        refine le_csInf (dualPartitionSum_nonempty hB φ) ?_
        rintro _ ⟨⟨PB, hPB⟩, _, rfl⟩
        have hc := hle_comb PA hPA PB hPB
        dsimp only
        linarith
      have h2 : infLowerCharge ℬ φ (A ∪ B) - infLowerCharge ℬ φ B ≤ infLowerCharge ℬ φ A := by
        rw [infLowerCharge_def ℬ φ A]
        refine le_csInf (dualPartitionSum_nonempty hA φ) ?_
        rintro _ ⟨⟨PA, hPA⟩, _, rfl⟩
        have hc := h1 PA hPA
        dsimp only
        linarith
      linarith
    · rw [infLowerCharge_def ℬ φ (A ∪ B)]
      refine le_csInf (dualPartitionSum_nonempty (hℬ.union_mem hA hB) φ) ?_
      rintro _ ⟨⟨P, hP⟩, _, rfl⟩
      let PA := P.restrict (Set.subset_union_left : A ⊆ A ∪ B)
      let PB := P.restrict (Set.subset_union_right : B ⊆ A ∪ B)
      have hPA : IsAlgebraPartition ℬ PA := hP.restrict hℬ hA Set.subset_union_left
      have hPB : IsAlgebraPartition ℬ PB := hP.restrict hℬ hB Set.subset_union_right
      have hzero : φ Set.univ - φ (∅ : Set α)ᶜ = 0 := by rw [Set.compl_empty, sub_self]
      have hsumA : dualPartitionSum φ PA = ∑ Q ∈ P.parts, (φ Set.univ - φ (Q ∩ A)ᶜ) := by
        rw [dualPartitionSum_def]
        exact Finpartition.sum_restrict P Set.subset_union_left (fun R ↦ φ Set.univ - φ Rᶜ) hzero
      have hsumB : dualPartitionSum φ PB = ∑ Q ∈ P.parts, (φ Set.univ - φ (Q ∩ B)ᶜ) := by
        rw [dualPartitionSum_def]
        exact Finpartition.sum_restrict P Set.subset_union_right (fun R ↦ φ Set.univ - φ Rᶜ) hzero
      have hle_parts : dualPartitionSum φ PA + dualPartitionSum φ PB ≤ dualPartitionSum φ P := by
        rw [hsumA, hsumB, dualPartitionSum_def, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun Q hQ ↦ ?_
        have hQA : Q ∩ A ∈ ℬ := hℬ.inter_mem (hP.mem hQ) hA
        have hQB : Q ∩ B ∈ ℬ := hℬ.inter_mem (hP.mem hQ) hB
        have hQdj : Disjoint (Q ∩ A) (Q ∩ B) := by
          rw [Set.disjoint_left]
          rintro x ⟨_, hxA⟩ ⟨_, hxB⟩
          exact Set.disjoint_left.mp hdj hxA hxB
        have hQU : (Q ∩ A) ∪ (Q ∩ B) = Q := by
          rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr (P.le hQ)]
        have hs := sub_compl_disjoint_superadd hℬ hsub hQA hQB hQdj
        rwa [hQU] at hs
      exact (add_le_add (infLowerCharge_le_dualPartitionSum hℬ hmono hPA)
        (infLowerCharge_le_dualPartitionSum hℬ hmono hPB)).trans hle_parts
  have hnn_chg : IsNonnegChargeOn ℬ (infLowerCharge ℬ φ) :=
    ⟨⟨infLowerCharge_empty hℬ hmono, fun _ hA _ hB hdj ↦ hdisj_add hA hB hdj⟩,
      fun X _ ↦ infLowerCharge_nonneg hℬ hmono X⟩
  have hmono_diff : MonotoneOn (φ - infLowerCharge ℬ φ) ℬ := by
    rw [monotoneOn_sub_charge_iff_le_univ hℬ hsub hnn_chg.isChargeOn]
    intro X hX
    have hcomp := hnn_chg.isChargeOn.compl hℬ hX
    have hle := infLowerCharge_le_sub_compl hℬ hmono (hℬ.compl_mem hX)
    rw [compl_compl] at hle
    linarith
  have hmax : ∀ μ : Set α → ℝ, IsChargeOn ℬ μ → MonotoneOn (φ - μ) ℬ →
      ∀ X ∈ ℬ, μ X ≤ infLowerCharge ℬ φ X := by
    intro μ hμ hmonoμ X hX
    have hle_univ := (monotoneOn_sub_charge_iff_le_univ hℬ hsub hμ).mp hmonoμ
    rw [infLowerCharge_def]
    refine le_csInf (dualPartitionSum_nonempty hX φ) ?_
    rintro _ ⟨⟨P, hP⟩, _, rfl⟩
    dsimp only
    rw [← hμ.partitionSum_eq hℬ hP, partitionSum_def, dualPartitionSum_def]
    refine Finset.sum_le_sum fun Q hQ ↦ ?_
    have hQc := hle_univ Qᶜ (hℬ.compl_mem (hP.mem hQ))
    rw [hμ.compl hℬ (hP.mem hQ)] at hQc
    linarith
  have huniq : ∀ μ : Set α → ℝ, IsChargeOn ℬ μ → MonotoneOn (φ - μ) ℬ →
      (∀ ν : Set α → ℝ, IsChargeOn ℬ ν → MonotoneOn (φ - ν) ℬ →
        ∀ X ∈ ℬ, ν X ≤ μ X) →
      ∀ X ∈ ℬ, μ X = infLowerCharge ℬ φ X := fun μ hμ hmonoμ hμmax X hX ↦
    le_antisymm (hmax μ hμ hmonoμ X hX)
      (hμmax (infLowerCharge ℬ φ) hnn_chg.isChargeOn hmono_diff X hX)
  exact ⟨hnn_chg, hmono_diff, hmax, huniq⟩

/-- Whenever `φ` is strongly bounded on `ℬ`, `infLowerCharge ℬ φ` coincides with `lowerChargeOn ℬ φ`
on `ℬ`. -/
theorem infLowerCharge_eq_lowerChargeOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) {X : Set α} (hX : X ∈ ℬ) :
    infLowerCharge ℬ φ X = lowerChargeOn ℬ φ X := by
  obtain ⟨hinf, hmono_inf, hmax_inf, -⟩ := infLowerCharge_characterization hℬ hsub hmono h0
  exact eq_lowerChargeOn_of_maximal hℬ hsub hmono h0 hsb hinf.isChargeOn hmono_inf hmax_inf hX

/-- **Remark 3.2 (`\label{REM:STRONG-MAP}`)**: `(upperCharge ℬ φ, φ)` and `(φ, lowerChargeOn ℬ φ)`
are diverging pairs; moreover, `upperCharge ℬ φ` is the unique smallest modular set function
vanishing at `∅` forming a diverging pair `(α, φ)`, and `lowerChargeOn ℬ φ` is the unique largest
modular set function vanishing at `∅` forming a diverging pair `(φ, β)`. -/
theorem remark_diverging_upper_and_lower {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsDivergingOn ℬ (upperCharge ℬ φ) φ ∧
      IsDivergingOn ℬ φ (lowerChargeOn ℬ φ) ∧
      (∀ α : Set α → ℝ, IsModularOn ℬ α → α ∅ = 0 → IsDivergingOn ℬ α φ →
        ∀ X ∈ ℬ, upperCharge ℬ φ X ≤ α X) ∧
      (∀ β : Set α → ℝ, IsModularOn ℬ β → β ∅ = 0 → IsDivergingOn ℬ φ β →
        ∀ X ∈ ℬ, β X ≤ lowerChargeOn ℬ φ X) := by
  have hnn : ∀ X ∈ ℬ, 0 ≤ φ X :=
    fun _ hX ↦ MonotoneOn.nonneg_of_empty_eq_zero hmono hℬ.empty_mem h0 hX
  refine ⟨isDivergingOn_upperCharge hℬ hsub h0 hnn hsb,
    isDivergingOn_lowerChargeOn hℬ hsub hmono h0 hsb, ?_, ?_⟩
  · intro μ hmod hμ0 hdiv X hX
    have hchg : IsChargeOn ℬ μ := (isChargeOn_iff_isModularOn hℬ μ).mpr ⟨hmod, hμ0⟩
    have hle : ∀ Y ∈ ℬ, φ Y ≤ μ Y := fun Y hY ↦ by
      have hm := hdiv.monotoneOn_sub hℬ.empty_mem hY (Set.empty_subset Y)
      simp only [Pi.sub_apply, hμ0, h0, sub_self] at hm
      linarith
    have hnnμ : IsNonnegChargeOn ℬ μ := ⟨hchg, fun Y hY ↦ (hnn Y hY).trans (hle Y hY)⟩
    exact upperCharge_le_of_le_nonnegCharge hℬ hnnμ hle hX
  · intro ν hmod hν0 hdiv X hX
    have hchg : IsChargeOn ℬ ν := (isChargeOn_iff_isModularOn hℬ ν).mpr ⟨hmod, hν0⟩
    exact le_lowerChargeOn_of_monotoneOn_sub hℬ hsub hmono h0 hsb hchg hdiv.monotoneOn_sub hX

end DualityAndLowerCharge

end Papers.arxiv_2406_04728
