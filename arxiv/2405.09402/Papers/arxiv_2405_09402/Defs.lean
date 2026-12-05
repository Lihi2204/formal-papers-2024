module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira, "A Generalization of
   Varnavides's Theorem", arXiv:2405.09402, https://arxiv.org/abs/2405.09402. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field

/-!
# Core Definitions, Sparsity, Abundance, and Benchmarks

This file develops the foundational definitions and structural equivalences for homogeneous
translation-invariant linear equations in additive combinatorics, proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2405_09402.IsInvariantEq`: homogeneous invariant equation `∑ i, a i * x i = 0`
  with nonzero coefficients summing to zero.
* `Papers.arxiv_2405_09402.IsSolution`, `Papers.arxiv_2405_09402.IsDistinctSolution`,
  `Papers.arxiv_2405_09402.HasDistinctSolution`, `Papers.arxiv_2405_09402.solutionFinset`,
  `Papers.arxiv_2405_09402.solutionCount`, `Papers.arxiv_2405_09402.distinctSolutionFinset`,
  `Papers.arxiv_2405_09402.distinctSolutionCount`: solution predicates and counting functions on
  finite subsets of `ℕ`.
* `Papers.arxiv_2405_09402.IsTuranThreshold`, `Papers.arxiv_2405_09402.turanThreshold`:
  Turán threshold `R_E(ε)` in `ℝ≥0∞` and pigeonhole lower bounds.
* `Papers.arxiv_2405_09402.IsSupersatLowerBound`, `Papers.arxiv_2405_09402.supersatConst`:
  asymptotic supersaturation constant `R*_E(ε)`, attainment of the supremum, and monotonicity.
* `Papers.arxiv_2405_09402.IsSparse`, `Papers.arxiv_2405_09402.IsSparsePowerSaving`,
  `Papers.arxiv_2405_09402.isSparse_iff_isSparsePowerSaving`: polynomial Turán threshold versus
  power-saving density threshold.
* `Papers.arxiv_2405_09402.IsAbundant`, `Papers.arxiv_2405_09402.IsAbundantUniform`,
  `Papers.arxiv_2405_09402.finitary_solutionCount_ge_supersatConst`,
  `Papers.arxiv_2405_09402.isAbundant_iff_isAbundantUniform`,
  `Papers.arxiv_2405_09402.IsAbundant.isSparse`: interval-blowup de-asymptotization, uniform
  abundance equivalence, and proof that every abundant invariant equation is sparse.
* `Papers.arxiv_2405_09402.SatisfiesGeneralizedVarnavides`,
  `Papers.arxiv_2405_09402.GeneralizedVarnavidesProblem`: the generalized Varnavides problem for
  invariant linear equations.

## Source correspondence

* Abstract and Section 1 of Asaf Shapira, *A Generalization of Varnavides's Theorem*,
  `arXiv:2405.09402`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_09402

open scoped ENNReal Finset Topology

/-! ### 1. Invariant equations and solution counts -/

/-- A homogeneous linear equation with coefficient vector `a : Fin k → ℤ` is invariant if all
coefficients are nonzero and their sum vanishes. -/
def IsInvariantEq {k : ℕ} (a : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, a i ≠ 0) ∧ ∑ i : Fin k, a i = 0

/-- Unfolding equation for `IsInvariantEq`. -/
theorem isInvariantEq_def {k : ℕ} (a : Fin k → ℤ) :
    IsInvariantEq a = ((∀ i : Fin k, a i ≠ 0) ∧ ∑ i : Fin k, a i = 0) :=
  rfl

/-- Logical characterization of `IsInvariantEq`. -/
@[simp, grind =]
theorem isInvariantEq_iff {k : ℕ} {a : Fin k → ℤ} :
    IsInvariantEq a ↔ (∀ i : Fin k, a i ≠ 0) ∧ ∑ i : Fin k, a i = 0 :=
  Iff.rfl

/-- Every coefficient of an invariant equation is nonzero. -/
theorem IsInvariantEq.coeff_ne_zero {k : ℕ} {a : Fin k → ℤ} (ha : IsInvariantEq a) (i : Fin k) :
    a i ≠ 0 :=
  ha.1 i

/-- The coefficients of an invariant equation sum to zero. -/
theorem IsInvariantEq.sum_eq_zero {k : ℕ} {a : Fin k → ℤ} (ha : IsInvariantEq a) :
    ∑ i : Fin k, a i = 0 :=
  ha.2

/-- Any nonzero integer tuple whose entries sum to zero has `ℓ¹` norm at least `2`. -/
theorem two_le_sum_natAbs_of_ne_zero {k : ℕ} {a : Fin k → ℤ}
    (hne : ∃ i : Fin k, a i ≠ 0) (hsum : ∑ i : Fin k, a i = 0) :
    2 ≤ ∑ i : Fin k, (a i).natAbs := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hpos_neg : (∃ j, 0 < a j) ∧ (∃ j, a j < 0) := by
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · refine ⟨?_, ⟨i₀, hneg⟩⟩
      by_contra! hall
      have hnonpos : ∑ i ∈ Finset.univ.erase i₀, a i ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
      have hsp := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)).symm
      omega
    · refine ⟨⟨i₀, hpos⟩, ?_⟩
      by_contra! hall
      have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, a i := Finset.sum_nonneg fun j _ ↦ hall j
      have hsp := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)).symm
      omega
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hpos_neg
  have hjne : j₁ ≠ j₂ := by rintro rfl; omega
  calc
    2 = 1 + 1 := rfl
    _ ≤ (a j₁).natAbs + (a j₂).natAbs := by omega
    _ = ∑ i ∈ ({j₁, j₂} : Finset (Fin k)), (a i).natAbs := by simp [hjne]
    _ ≤ ∑ i : Fin k, (a i).natAbs := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A tuple `x : Fin k → ℕ` is a solution to `a` if `∑ i, a i * x i = 0` in `ℤ`. -/
def IsSolution {k : ℕ} (a : Fin k → ℤ) (x : Fin k → ℕ) : Prop :=
  ∑ i : Fin k, a i * (x i : ℤ) = 0

/-- Unfolding equation for `IsSolution`. -/
theorem isSolution_def {k : ℕ} (a : Fin k → ℤ) (x : Fin k → ℕ) :
    IsSolution a x = (∑ i : Fin k, a i * (x i : ℤ) = 0) :=
  rfl

/-- Logical characterization of `IsSolution`. -/
@[simp, grind =]
theorem isSolution_iff {k : ℕ} {a : Fin k → ℤ} {x : Fin k → ℕ} :
    IsSolution a x ↔ ∑ i : Fin k, a i * (x i : ℤ) = 0 :=
  Iff.rfl

/-- A tuple `x : Fin k → ℕ` is a solution in distinct integers if `x` is injective and satisfies
the linear equation `a`. -/
def IsDistinctSolution {k : ℕ} (a : Fin k → ℤ) (x : Fin k → ℕ) : Prop :=
  Function.Injective x ∧ IsSolution a x

/-- Unfolding equation for `IsDistinctSolution`. -/
theorem isDistinctSolution_def {k : ℕ} (a : Fin k → ℤ) (x : Fin k → ℕ) :
    IsDistinctSolution a x = (Function.Injective x ∧ IsSolution a x) :=
  rfl

/-- Logical characterization of `IsDistinctSolution`. -/
@[simp, grind =]
theorem isDistinctSolution_iff {k : ℕ} {a : Fin k → ℤ} {x : Fin k → ℕ} :
    IsDistinctSolution a x ↔ Function.Injective x ∧ IsSolution a x :=
  Iff.rfl

/-- A finite set `S : Finset ℕ` contains a solution to `a` in distinct integers if there is an
injective solution tuple with all entries in `S`. -/
def HasDistinctSolution {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) : Prop :=
  ∃ x : Fin k → ℕ, (∀ i, x i ∈ S) ∧ IsDistinctSolution a x

/-- Unfolding equation for `HasDistinctSolution`. -/
theorem hasDistinctSolution_def {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) :
    HasDistinctSolution a S = ∃ x : Fin k → ℕ, (∀ i, x i ∈ S) ∧ IsDistinctSolution a x :=
  rfl

/-- Logical characterization of `HasDistinctSolution`. -/
@[simp, grind =]
theorem hasDistinctSolution_iff {k : ℕ} {a : Fin k → ℤ} {S : Finset ℕ} :
    HasDistinctSolution a S ↔ ∃ x : Fin k → ℕ, (∀ i, x i ∈ S) ∧ IsDistinctSolution a x :=
  Iff.rfl

/-- Having a distinct solution is monotone under finset inclusion. -/
theorem HasDistinctSolution.mono {k : ℕ} {a : Fin k → ℤ} {S T : Finset ℕ} (hST : S ⊆ T)
    (hS : HasDistinctSolution a S) : HasDistinctSolution a T := by
  rcases hS with ⟨x, hxS, hx⟩
  exact ⟨x, fun i ↦ hST (hxS i), hx⟩

/-- Finite set of all `k`-tuples in `S^k` satisfying `∑ i, a i * x i = 0`. -/
def solutionFinset {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ S).filter fun x ↦ ∑ i : Fin k, a i * (x i : ℤ) = 0

/-- Membership characterization for `solutionFinset`. -/
@[simp, grind =]
theorem mem_solutionFinset {k : ℕ} {a : Fin k → ℤ} {S : Finset ℕ} {x : Fin k → ℕ} :
    x ∈ solutionFinset a S ↔ (∀ i, x i ∈ S) ∧ IsSolution a x := by
  simp [solutionFinset, IsSolution]

/-- Number of `k`-tuples in `S^k` satisfying the equation `a`. -/
def solutionCount {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) : ℕ :=
  #(solutionFinset a S)

/-- Unfolding equation for `solutionCount`. -/
theorem solutionCount_def {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) :
    solutionCount a S = #(solutionFinset a S) :=
  rfl

/-- Solution counts are monotone with respect to subset inclusion. -/
theorem solutionCount_mono {k : ℕ} {a : Fin k → ℤ} {S T : Finset ℕ} (hST : S ⊆ T) :
    solutionCount a S ≤ solutionCount a T := by
  rw [solutionCount_def, solutionCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [mem_solutionFinset] at hx ⊢
  exact ⟨fun i ↦ hST (hx.1 i), hx.2⟩

/-- Finite set of all injective `k`-tuples in `S^k` satisfying `∑ i, a i * x i = 0`. -/
def distinctSolutionFinset {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) : Finset (Fin k → ℕ) :=
  let _ : DecidablePred (Function.Injective : (Fin k → ℕ) → Prop) :=
    Fintype.decidableInjectiveFintype
  (solutionFinset a S).filter Function.Injective

/-- Membership characterization for `distinctSolutionFinset`. -/
@[simp, grind =]
theorem mem_distinctSolutionFinset {k : ℕ} {a : Fin k → ℤ} {S : Finset ℕ} {x : Fin k → ℕ} :
    x ∈ distinctSolutionFinset a S ↔ (∀ i, x i ∈ S) ∧ IsDistinctSolution a x := by
  simp only [distinctSolutionFinset, Finset.mem_filter, mem_solutionFinset, IsDistinctSolution]
  tauto

/-- Number of solutions in distinct integers to `a` inside `S`. -/
def distinctSolutionCount {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) : ℕ :=
  #(distinctSolutionFinset a S)

/-- Unfolding equation for `distinctSolutionCount`. -/
theorem distinctSolutionCount_def {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) :
    distinctSolutionCount a S = #(distinctSolutionFinset a S) :=
  rfl

/-- Every distinct solution is a solution, so `distinctSolutionCount a S ≤ solutionCount a S`. -/
theorem distinctSolutionCount_le_solutionCount {k : ℕ} (a : Fin k → ℤ) (S : Finset ℕ) :
    distinctSolutionCount a S ≤ solutionCount a S := by
  rw [distinctSolutionCount_def, solutionCount_def, distinctSolutionFinset]
  exact Finset.card_filter_le _ _

/-- Positivity of `distinctSolutionCount a S` is equivalent to `HasDistinctSolution a S`. -/
theorem distinctSolutionCount_pos_iff_hasDistinctSolution {k : ℕ} {a : Fin k → ℤ}
    {S : Finset ℕ} :
    0 < distinctSolutionCount a S ↔ HasDistinctSolution a S := by
  rw [distinctSolutionCount_def, Finset.card_pos, Finset.Nonempty, HasDistinctSolution]
  simp only [mem_distinctSolutionFinset]

/-- If at least one coefficient `a i₀` is nonzero, fixing all other `k - 1` coordinates in `S`
uniquely determines `x i₀`, so `solutionCount a S ≤ (#S) ^ (k - 1)`. -/
theorem solutionCount_le_card_pow_pred {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0)
    (S : Finset ℕ) :
    solutionCount a S ≤ (#S) ^ (k - 1) := by
  obtain ⟨i₀, hi₀⟩ := ha
  let proj : (Fin k → ℕ) → ({j : Fin k // j ≠ i₀} → ℕ) := fun x j ↦ x j.1
  let box : Finset ({j : Fin k // j ≠ i₀} → ℕ) := Fintype.piFinset fun _ ↦ S
  have hinj : Set.InjOn proj (solutionFinset a S : Set (Fin k → ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_solutionFinset] at hx hy
    have hrest : ∑ j ∈ Finset.univ.erase i₀, a j * (x j : ℤ) =
        ∑ j ∈ Finset.univ.erase i₀, a j * (y j : ℤ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hxj : x j = y j := congr_fun hxy ⟨j, Finset.ne_of_mem_erase hj⟩
      rw [hxj]
    have hx0 : a i₀ * (x i₀ : ℤ) + ∑ j ∈ Finset.univ.erase i₀, a j * (x j : ℤ) = 0 := by
      simpa [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] using hx.2
    have hy0 : a i₀ * (y i₀ : ℤ) + ∑ j ∈ Finset.univ.erase i₀, a j * (y j : ℤ) = 0 := by
      simpa [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] using hy.2
    have hxi₀ : x i₀ = y i₀ :=
      Int.ofNat.inj (mul_left_cancel₀ hi₀ (by linarith : a i₀ * (x i₀ : ℤ) = a i₀ * (y i₀ : ℤ)))
    ext j
    by_cases hj : j = i₀
    · subst hj; exact hxi₀
    · exact congr_fun hxy ⟨j, hj⟩
  have hmaps : (solutionFinset a S).image proj ⊆ box := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [mem_solutionFinset] at hx
    simp [box, proj, hx.1]
  have hcard_sub : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc
    solutionCount a S = #((solutionFinset a S).image proj) := by
      rw [solutionCount_def, Finset.card_image_of_injOn hinj]
    _ ≤ #box := Finset.card_le_card hmaps
    _ = (#S) ^ (k - 1) := by simp [box, hcard_sub]

/-- When `3 ≤ k` and every coefficient `a i` is nonzero, the number of non-distinct solutions in
`S` is at most `k.choose 2 * (#S) ^ (k - 2)`. -/
theorem solutionCount_sub_distinctSolutionCount_le {k : ℕ} {a : Fin k → ℤ} (hk : 3 ≤ k)
    (ha : ∀ i : Fin k, a i ≠ 0) (S : Finset ℕ) :
    solutionCount a S - distinctSolutionCount a S ≤ k.choose 2 * (#S) ^ (k - 2) := by
  classical
  let nonDist := (solutionFinset a S) \ (distinctSolutionFinset a S)
  have hsub_eq : solutionCount a S - distinctSolutionCount a S = #nonDist := by
    have hsub : distinctSolutionFinset a S ⊆ solutionFinset a S := by
      rw [distinctSolutionFinset]; exact Finset.filter_subset _ _
    rw [solutionCount_def, distinctSolutionCount_def]
    exact (Finset.card_sdiff_of_subset hsub).symm
  rw [hsub_eq]
  let pairs : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard 2
  let fiber (P : Finset (Fin k)) : Finset (Fin k → ℕ) :=
    nonDist.filter fun x ↦ ∀ i ∈ P, ∀ j ∈ P, x i = x j
  have hcover : nonDist ⊆ pairs.biUnion fiber := by
    intro x hx
    have hx_sd := Finset.mem_sdiff.mp hx
    have hnot_inj : ¬ Function.Injective x := fun hinj ↦ hx_sd.2
      (mem_distinctSolutionFinset.mpr
        ⟨(mem_solutionFinset.mp hx_sd.1).1, hinj, (mem_solutionFinset.mp hx_sd.1).2⟩)
    obtain ⟨i, j, hij_eq, hij_ne⟩ : ∃ i j : Fin k, x i = x j ∧ i ≠ j := by
      by_contra! hall
      exact hnot_inj fun i j h ↦ Classical.byContradiction fun hne ↦ hne (hall i j h)
    refine Finset.mem_biUnion.mpr ⟨{i, j},
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij_ne⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hx, fun u hu v hv ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hij_eq]
  have hfiber_le : ∀ P ∈ pairs, #(fiber P) ≤ (#S) ^ (k - 2) := by
    intro P hP
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    have hex_m : ∃ m : Fin k, m ∉ ({i, j} : Finset (Fin k)) := by
      by_contra! hall
      have hle : k ≤ 2 := by
        calc
          k = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
          _ ≤ #({i, j} : Finset (Fin k)) := Finset.card_le_card fun m _ ↦ hall m
          _ = 2 := Finset.card_pair hij
      omega
    obtain ⟨m, hm⟩ := hex_m
    have hmi : m ≠ i := fun h ↦ hm (by simp [h])
    have hmj : m ≠ j := fun h ↦ hm (by simp [h])
    let restSet : Finset (Fin k) := (Finset.univ.erase j).erase m
    have hcard_rest : #restSet = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      omega
    let proj : (Fin k → ℕ) → (restSet → ℕ) := fun x r ↦ x r.1
    let box : Finset (restSet → ℕ) := Fintype.piFinset fun _ ↦ S
    have hinj : Set.InjOn proj (fiber {i, j} : Set (Fin k → ℕ)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      simp only [fiber, nonDist, Finset.mem_filter, Finset.mem_sdiff, mem_solutionFinset] at hx hy
      have hxi : x i = y i := congr_fun hxy ⟨i, by simp [restSet, hij, hmi.symm]⟩
      have hxj : x j = y j := by
        rw [hx.2 j (by simp) i (by simp), hy.2 j (by simp) i (by simp), hxi]
      have hother : ∀ r : Fin k, r ≠ m → x r = y r := fun r hrm ↦ by
        by_cases hrj : r = j
        · subst hrj; exact hxj
        · exact congr_fun hxy ⟨r, by simp [restSet, hrm, hrj]⟩
      have hsum_eq : ∑ r ∈ Finset.univ.erase m, a r * (x r : ℤ) =
          ∑ r ∈ Finset.univ.erase m, a r * (y r : ℤ) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hother r (Finset.ne_of_mem_erase hr)]
      have hxm0 : a m * (x m : ℤ) + ∑ r ∈ Finset.univ.erase m, a r * (x r : ℤ) = 0 := by
        simpa [Finset.add_sum_erase _ _ (Finset.mem_univ m)] using hx.1.1.2
      have hym0 : a m * (y m : ℤ) + ∑ r ∈ Finset.univ.erase m, a r * (y r : ℤ) = 0 := by
        simpa [Finset.add_sum_erase _ _ (Finset.mem_univ m)] using hy.1.1.2
      have hxm : x m = y m :=
        Int.ofNat.inj (mul_left_cancel₀ (ha m) (by linarith : a m * (x m : ℤ) = a m * (y m : ℤ)))
      ext r
      by_cases hrm : r = m
      · subst hrm; exact hxm
      · exact hother r hrm
    have hmaps : (fiber {i, j}).image proj ⊆ box := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      simp only [fiber, nonDist, Finset.mem_filter, Finset.mem_sdiff, mem_solutionFinset] at hx
      simp [box, proj, hx.1.1.1]
    calc
      #(fiber {i, j}) = #((fiber {i, j}).image proj) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #box := Finset.card_le_card hmaps
      _ = (#S) ^ (k - 2) := by simp [box, hcard_rest]
  calc
    #nonDist ≤ #(pairs.biUnion fiber) := Finset.card_le_card hcover
    _ ≤ ∑ P ∈ pairs, #(fiber P) := Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ pairs, (#S) ^ (k - 2) := Finset.sum_le_sum hfiber_le
    _ = k.choose 2 * (#S) ^ (k - 2) := by simp [pairs, Finset.card_powersetCard]

/-- Additive form of `solutionCount_sub_distinctSolutionCount_le`. -/
theorem solutionCount_le_distinctSolutionCount_add {k : ℕ} {a : Fin k → ℤ} (hk : 3 ≤ k)
    (ha : ∀ i : Fin k, a i ≠ 0) (S : Finset ℕ) :
    solutionCount a S ≤ distinctSolutionCount a S + k.choose 2 * (#S) ^ (k - 2) := by
  have h := solutionCount_sub_distinctSolutionCount_le hk ha S
  have hle := distinctSolutionCount_le_solutionCount a S
  omega

/-! ### 2. Turán threshold `R_E(ε)` (`turanThreshold`) -/

/-- A positive integer `R ≥ 1` is an admissible Turán threshold for equation `a` at density `ε` if
every `n ≥ R` and every `S ⊆ {1, …, n}` with `#S ≥ ε * n` contains a solution to `a` in distinct
integers. -/
def IsTuranThreshold {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) (R : ℕ) : Prop :=
  1 ≤ R ∧ ∀ n : ℕ, R ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
    HasDistinctSolution a S

/-- Unfolding equation for `IsTuranThreshold`. -/
theorem isTuranThreshold_def {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) (R : ℕ) :
    IsTuranThreshold a ε R =
      (1 ≤ R ∧ ∀ n : ℕ, R ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
        HasDistinctSolution a S) :=
  rfl

/-- Logical characterization of `IsTuranThreshold`. -/
@[simp, grind =]
theorem isTuranThreshold_iff {k : ℕ} {a : Fin k → ℤ} {ε : ℝ} {R : ℕ} :
    IsTuranThreshold a ε R ↔
      1 ≤ R ∧ ∀ n : ℕ, R ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
        HasDistinctSolution a S :=
  Iff.rfl

/-- Upward closure of `IsTuranThreshold` in `R`. -/
theorem IsTuranThreshold.mono_nat {k : ℕ} {a : Fin k → ℤ} {ε : ℝ} {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) (h : IsTuranThreshold a ε R₁) : IsTuranThreshold a ε R₂ :=
  ⟨h.1.trans hR, fun n hn ↦ h.2 n (hR.trans hn)⟩

/-- Monotonicity of `IsTuranThreshold` with respect to larger density parameters `ε₁ ≤ ε₂`. -/
theorem IsTuranThreshold.anti_eps {k : ℕ} {a : Fin k → ℤ} {ε₁ ε₂ : ℝ} {R : ℕ}
    (hε : ε₁ ≤ ε₂) (h : IsTuranThreshold a ε₁ R) : IsTuranThreshold a ε₂ R :=
  ⟨h.1, fun n hn S hS hcard ↦
    h.2 n hn S hS ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)).trans hcard)⟩

/-- The Turán threshold `R_E(ε)` in `ℝ≥0∞`, defined as the infimum of all positive integers `R`
for which every subset of `{1, …, n}` (`n ≥ R`) of size at least `ε * n` contains a solution in
distinct integers, or `⊤` if no such integer exists. -/
noncomputable def turanThreshold {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (R : ℕ) (_ : IsTuranThreshold a ε R), (R : ℝ≥0∞)

/-- Unfolding equation for `turanThreshold`. -/
theorem turanThreshold_def {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) :
    turanThreshold a ε = ⨅ (R : ℕ) (_ : IsTuranThreshold a ε R), (R : ℝ≥0∞) :=
  rfl

/-- `turanThreshold a ε` is always at least `1`. -/
theorem one_le_turanThreshold {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) :
    1 ≤ turanThreshold a ε :=
  le_iInf₂ fun _ hR ↦ by exact_mod_cast hR.1

/-- `turanThreshold a ε = ⊤` if and only if no finite Turán threshold exists at density `ε`. -/
theorem turanThreshold_eq_top_iff {k : ℕ} {a : Fin k → ℤ} {ε : ℝ} :
    turanThreshold a ε = ⊤ ↔ ∀ R : ℕ, ¬ IsTuranThreshold a ε R := by
  simp [turanThreshold]

/-- `turanThreshold a ε ≠ ⊤` if and only if some finite Turán threshold exists at density `ε`. -/
theorem turanThreshold_ne_top_iff {k : ℕ} {a : Fin k → ℤ} {ε : ℝ} :
    turanThreshold a ε ≠ ⊤ ↔ ∃ R : ℕ, IsTuranThreshold a ε R := by
  rw [ne_eq, turanThreshold_eq_top_iff, not_forall]; simp

/-- When `turanThreshold a ε` is finite, it is attained by the smallest `R₀ : ℕ` satisfying
`IsTuranThreshold a ε R₀`. -/
theorem exists_isLeast_of_turanThreshold_ne_top {k : ℕ} {a : Fin k → ℤ} {ε : ℝ}
    (hfin : turanThreshold a ε ≠ ⊤) :
    ∃ R₀ : ℕ, turanThreshold a ε = R₀ ∧ IsLeast {R : ℕ | IsTuranThreshold a ε R} R₀ := by
  classical
  have hex : ∃ R : ℕ, IsTuranThreshold a ε R := turanThreshold_ne_top_iff.mp hfin
  let R₀ := Nat.find hex
  have hR₀ : IsTuranThreshold a ε R₀ := Nat.find_spec hex
  have hmin : ∀ R : ℕ, IsTuranThreshold a ε R → R₀ ≤ R := fun R hR ↦ Nat.find_min' hex hR
  refine ⟨R₀, le_antisymm (iInf₂_le R₀ hR₀) ?_, ⟨hR₀, fun R hR ↦ hmin R hR⟩⟩
  exact le_iInf₂ fun R hR ↦ by exact_mod_cast hmin R hR

/-- For every natural number `R`, `turanThreshold a ε ≤ R` is equivalent to
`IsTuranThreshold a ε R`. -/
theorem turanThreshold_le_natCast_iff {k : ℕ} {a : Fin k → ℤ} {ε : ℝ} {R : ℕ} :
    turanThreshold a ε ≤ (R : ℝ≥0∞) ↔ IsTuranThreshold a ε R := by
  refine ⟨fun hle ↦ ?_, fun h ↦ iInf₂_le R h⟩
  obtain ⟨R₀, hR₀_eq, hR₀_least⟩ :=
    exists_isLeast_of_turanThreshold_ne_top (ne_top_of_le_ne_top (ENNReal.natCast_ne_top R) hle)
  rw [hR₀_eq, Nat.cast_le] at hle
  exact hR₀_least.1.mono_nat hle

/-- `turanThreshold a` is antitone in the density parameter `ε`. -/
theorem antitone_turanThreshold {k : ℕ} (a : Fin k → ℤ) :
    Antitone (turanThreshold a) :=
  fun _ _ hε ↦ le_iInf₂ fun R hR ↦ iInf₂_le R (hR.anti_eps hε)

/-- Pigeonhole lower bound: for `2 ≤ k` and `0 < ε ≤ 1`, any set of size `k - 1` avoids distinct
`k`-variable solutions, forcing `ENNReal.ofReal ((k - 1) / ε) < turanThreshold a ε`. -/
theorem div_lt_turanThreshold {k : ℕ} (a : Fin k → ℤ) (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal (((k - 1 : ℕ) : ℝ) / ε) < turanThreshold a ε := by
  let n : ℕ := ⌊((k - 1 : ℕ) : ℝ) / ε⌋₊
  have hk1_le_n : k - 1 ≤ n := Nat.le_floor <| (le_div_iff₀ hε0).mpr <| by
    have : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  have hlt_succ : ((k - 1 : ℕ) : ℝ) / ε < (n + 1 : ℕ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (((k - 1 : ℕ) : ℝ) / ε)
  have hsucc_le : ((n + 1 : ℕ) : ℝ≥0∞) ≤ turanThreshold a ε := by
    refine le_iInf₂ fun R hR ↦ ?_
    suffices hRn : n + 1 ≤ R by exact_mod_cast hRn
    by_contra! hlt
    let S : Finset ℕ := Finset.Icc 1 (k - 1)
    have hS_dense : ε * (n : ℝ) ≤ (#S : ℝ) := by
      have hfl := mul_le_mul_of_nonneg_left
        (Nat.floor_le (div_nonneg (Nat.cast_nonneg (k - 1)) hε0.le)) hε0.le
      rw [mul_div_cancel₀ _ hε0.ne'] at hfl
      simpa [S] using hfl
    obtain ⟨x, hxS, hdist, -⟩ :=
      hR.2 n (Nat.lt_succ_iff.mp hlt) S (Finset.Icc_subset_Icc_right hk1_le_n) hS_dense
    have hcard_le : k ≤ #S := by
      calc
        k = #(Finset.univ.image x) := by
          rw [Finset.card_image_of_injective _ hdist, Finset.card_fin]
        _ ≤ #S := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hxS i)
    have hSc : #S = k - 1 := by simp [S]
    omega
  rw [← ENNReal.ofReal_natCast (n + 1)] at hsucc_le
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_succ).trans_le hsucc_le

/-- Any polynomial Turán bound `turanThreshold a ε ≤ ε ^ (-C)` for `2 ≤ k` forces `1 ≤ C`. -/
theorem one_le_of_turanThreshold_le_rpow {k : ℕ} {a : Fin k → ℤ} (hk : 2 ≤ k) {C : ℝ}
    (hbound : ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      turanThreshold a ε ≤ ENNReal.ofReal (ε ^ (-C))) :
    1 ≤ C := by
  obtain ⟨ε₁, hε₁, hC⟩ := hbound
  by_contra! hlt
  let ε : ℝ := min (ε₁ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₁) (by norm_num)
  have hε_lt_ε₁ : ε < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁)
  have hε_lt_one : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlt_real : ((k - 1 : ℕ) : ℝ) / ε < ε ^ (-C) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε_pos _)).mp
      ((div_lt_turanThreshold a hk hε_pos hε_lt_one.le).trans_le (hC ε hε_pos hε_lt_ε₁))
  have hk1_ge_one : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have hone_div : ε ^ (-1 : ℝ) < ε ^ (-C) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact (div_le_div_of_nonneg_right hk1_ge_one hε_pos.le).trans_lt hlt_real
  linarith [Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_one.le (by linarith : -1 ≤ -C)]

/-! ### 3. Supersaturation constant `R*_E(ε)` (`supersatConst`) -/

/-- A real number `r` is an asymptotic supersaturation lower bound for equation `a` at density `ε`
if there is a function `o : ℕ → ℝ` tending to `0` such that every subset `S ⊆ {1, …, n}` (`n ≥ 1`)
of size at least `ε * n` contains at least `(r - o n) * n ^ (k - 1)` solutions to `a`. -/
def IsSupersatLowerBound {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) (r : ℝ) : Prop :=
  ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
      (r - o n) * ((n : ℝ) ^ (k - 1)) ≤ (solutionCount a S : ℝ)

/-- Unfolding equation for `IsSupersatLowerBound`. -/
theorem isSupersatLowerBound_def {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) (r : ℝ) :
    IsSupersatLowerBound a ε r =
      (∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
          (r - o n) * ((n : ℝ) ^ (k - 1)) ≤ (solutionCount a S : ℝ)) :=
  rfl

/-- Logical characterization of `IsSupersatLowerBound`. -/
@[simp, grind =]
theorem isSupersatLowerBound_iff {k : ℕ} {a : Fin k → ℤ} {ε : ℝ} {r : ℝ} :
    IsSupersatLowerBound a ε r ↔
      ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
          (r - o n) * ((n : ℝ) ^ (k - 1)) ≤ (solutionCount a S : ℝ) :=
  Iff.rfl

/-- The supersaturation constant `R*_E(ε)`, defined as the supremum of all asymptotic lower-bound
constants `r` for `solutionCount a S / n ^ (k - 1)` over subsets `S ⊆ {1, …, n}` of size
at least `ε * n`. -/
noncomputable def supersatConst {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | IsSupersatLowerBound a ε r}

/-- Unfolding equation for `supersatConst`. -/
theorem supersatConst_def {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) :
    supersatConst a ε = sSup {r : ℝ | IsSupersatLowerBound a ε r} :=
  rfl

/-- Zero is trivially an asymptotic supersaturation lower bound. -/
theorem isSupersatLowerBound_zero {k : ℕ} (a : Fin k → ℤ) (ε : ℝ) :
    IsSupersatLowerBound a ε 0 :=
  ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ _ _ _ _ ↦ by simp⟩

/-- Downward closure of `IsSupersatLowerBound`. -/
theorem IsSupersatLowerBound.mono_right {k : ℕ} {a : Fin k → ℤ} {ε r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (h : IsSupersatLowerBound a ε r₂) : IsSupersatLowerBound a ε r₁ := by
  rcases h with ⟨o, ho, hbound⟩
  exact ⟨o, ho, fun n hn S hS hcard ↦
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (hbound n hn S hS hcard)⟩

/-- When at least one coefficient is nonzero and `ε ≤ 1`, every supersaturation lower bound `r`
satisfies `r ≤ 1`. -/
theorem le_one_of_isSupersatLowerBound {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0)
    {ε : ℝ} (hε : ε ≤ 1) {r : ℝ} (hr : IsSupersatLowerBound a ε r) : r ≤ 1 := by
  rcases hr with ⟨o, ho, hbound⟩
  by_contra! hgt
  have hev : ∀ᶠ n : ℕ in Filter.atTop, |o n| < (r - 1) / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp ho ((r - 1) / 2) (by linarith)] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let n := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  let S := Finset.Icc 1 n
  have hS_card : #S = n := by simp [S]
  have hlow := hbound n hn1 S (Finset.Subset.refl _) <| by
    rw [hS_card]; exact mul_le_of_le_one_left (Nat.cast_nonneg n) hε
  have hup : (solutionCount a S : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
    have := solutionCount_le_card_pow_pred ha S; rw [hS_card] at this; exact_mod_cast this
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) :=
    pow_pos (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)) _
  have hro_le : r - o n ≤ 1 := by nlinarith [hlow.trans hup]
  linarith [abs_lt.mp (hN₀ n (le_max_left _ _))]

/-- Bounded-above property of `{r : ℝ | IsSupersatLowerBound a ε r}` for `ε ≤ 1`. -/
theorem bddAbove_isSupersatLowerBound {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0)
    {ε : ℝ} (hε : ε ≤ 1) :
    BddAbove {r : ℝ | IsSupersatLowerBound a ε r} :=
  ⟨1, fun _ hr ↦ le_one_of_isSupersatLowerBound ha hε hr⟩

/-- When `(∃ i, a i ≠ 0)` and `ε ≤ 1`, `0 ≤ supersatConst a ε`. -/
theorem supersatConst_nonneg {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0)
    {ε : ℝ} (hε : ε ≤ 1) :
    0 ≤ supersatConst a ε :=
  le_csSup (bddAbove_isSupersatLowerBound ha hε) (isSupersatLowerBound_zero a ε)

/-- When `(∃ i, a i ≠ 0)` and `ε ≤ 1`, `supersatConst a ε ≤ 1`. -/
theorem supersatConst_le_one {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0)
    {ε : ℝ} (hε : ε ≤ 1) :
    supersatConst a ε ≤ 1 :=
  csSup_le ⟨0, isSupersatLowerBound_zero a ε⟩ fun _ hr ↦ le_one_of_isSupersatLowerBound ha hε hr

/-- The supremum `supersatConst a ε` is itself an asymptotic supersaturation lower bound, hence is
the greatest element of `{r : ℝ | IsSupersatLowerBound a ε r}`. -/
theorem isGreatest_supersatConst {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0)
    {ε : ℝ} (hε : ε ≤ 1) :
    IsGreatest {r : ℝ | IsSupersatLowerBound a ε r} (supersatConst a ε) := by
  classical
  refine ⟨?_, fun r hr ↦ le_csSup (bddAbove_isSupersatLowerBound ha hε) hr⟩
  let denseSubs (n : ℕ) : Finset (Finset ℕ) :=
    (Finset.Icc 1 n).powerset.filter fun S ↦ ε * (n : ℝ) ≤ (#S : ℝ)
  have hdense_ne : ∀ {n : ℕ}, 1 ≤ n → (denseSubs n).Nonempty := fun {n} _ ↦
    ⟨Finset.Icc 1 n, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by
      simp only [Nat.card_Icc, add_tsub_cancel_right]
      exact mul_le_of_le_one_left (Nat.cast_nonneg n) hε⟩⟩
  let ratio (n : ℕ) (S : Finset ℕ) : ℝ := (solutionCount a S : ℝ) / ((n : ℝ) ^ (k - 1))
  let minRatio (n : ℕ) : ℝ :=
    if hn : 1 ≤ n then (denseSubs n).inf' (hdense_ne hn) (ratio n) else 0
  let o (n : ℕ) : ℝ := max 0 (supersatConst a ε - minRatio n)
  refine ⟨o, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_, fun n hn S hS hcard ↦ ?_⟩
  · obtain ⟨r, ⟨o_r, ho_r, hbound_r⟩, hr_gt⟩ :=
      exists_lt_of_lt_csSup ⟨0, isSupersatLowerBound_zero a ε⟩
        (by linarith : supersatConst a ε - δ / 2 < supersatConst a ε)
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ho_r (δ / 2) (by linarith))
    refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hon : o_r n < δ / 2 := by
      have := hN₀ n ((le_max_left _ _).trans hn)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) :=
      pow_pos (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)) _
    have hmin_ge : r - o_r n ≤ minRatio n := by
      dsimp [minRatio]; split_ifs
      exact Finset.le_inf' _ _ fun S hS ↦ (le_div_iff₀ hpow_pos).mpr <| by
        simp only [denseSubs, Finset.mem_filter, Finset.mem_powerset] at hS
        exact hbound_r n hn1 S hS.1 hS.2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_lt hδ (by linarith)
  · have hS_mem : S ∈ denseSubs n :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hcard⟩
    have hmin_le : minRatio n ≤ ratio n S := by
      dsimp [minRatio]; split_ifs; exact Finset.inf'_le (ratio n) hS_mem
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) :=
      pow_pos (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) _
    have hsub : supersatConst a ε - o n ≤ minRatio n := by
      linarith [le_max_right 0 (supersatConst a ε - minRatio n)]
    exact (le_div_iff₀ hpow_pos).mp (hsub.trans hmin_le)

/-- Practical eventual lower-bound criterion for `supersatConst a ε`: it suffices for the bound
`(r - o n) * n ^ (k - 1) ≤ solutionCount a S` to hold for all `n ≥ N₀`. -/
theorem le_supersatConst_of_eventually_ge {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0)
    {ε : ℝ} (hε : ε ≤ 1) {r : ℝ} {o : ℕ → ℝ} (ho : Filter.Tendsto o Filter.atTop (nhds 0))
    {N₀ : ℕ}
    (hbound : ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
      (r - o n) * ((n : ℝ) ^ (k - 1)) ≤ (solutionCount a S : ℝ)) :
    r ≤ supersatConst a ε := by
  refine le_csSup (bddAbove_isSupersatLowerBound ha hε) ?_
  let o' : ℕ → ℝ := fun n ↦ if N₀ ≤ n then o n else max r 0
  have ho' : Filter.Tendsto o' Filter.atTop (nhds 0) :=
    ho.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ by simp [o', hn]⟩)
  refine ⟨o', ho', fun n _hn S hS hcard ↦ ?_⟩
  by_cases hnN : N₀ ≤ n
  · simpa [o', hnN] using hbound n hnN S hS hcard
  · simp only [o', hnN, ↓reduceIte]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left r 0))
      (by positivity)).trans (Nat.cast_nonneg _)

/-- `supersatConst a` is monotone on `(0, 1]`. -/
theorem monotoneOn_supersatConst {k : ℕ} {a : Fin k → ℤ} (ha : ∃ i : Fin k, a i ≠ 0) :
    MonotoneOn (supersatConst a) (Set.Ioc 0 1) := by
  intro ε₁ _hε₁ ε₂ hε₂ h12
  refine csSup_le ⟨0, isSupersatLowerBound_zero a ε₁⟩ fun r ⟨o, ho, hbound⟩ ↦
    le_csSup (bddAbove_isSupersatLowerBound ha hε₂.2)
      ⟨o, ho, fun n hn S hS hcard ↦
        hbound n hn S hS ((mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg n)).trans hcard)⟩

/-- For `3 ≤ k` and equations with all coefficients nonzero, `IsSupersatLowerBound` is unchanged if
`solutionCount` is replaced by `distinctSolutionCount`. -/
theorem isSupersatLowerBound_iff_distinctSolutionCount {k : ℕ} {a : Fin k → ℤ} (hk : 3 ≤ k)
    (ha : ∀ i : Fin k, a i ≠ 0) {ε r : ℝ} :
    IsSupersatLowerBound a ε r ↔
      ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
          (r - o n) * ((n : ℝ) ^ (k - 1)) ≤ (distinctSolutionCount a S : ℝ) := by
  constructor
  · rintro ⟨o, ho, hbound⟩
    let err : ℕ → ℝ := fun n ↦ (k.choose 2 : ℝ) / (n : ℝ)
    have herr : Filter.Tendsto err Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ⟨fun n ↦ o n + err n, by simpa using ho.add herr, fun n hn S hS hcard ↦ ?_⟩
    have hlow := hbound n hn S hS hcard
    have hcard_le : #S ≤ n := (Finset.card_le_card hS).trans (by simp)
    have hnat : solutionCount a S ≤ distinctSolutionCount a S + k.choose 2 * n ^ (k - 2) :=
      (solutionCount_le_distinctSolutionCount_add hk ha S).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard_le _)) _)
    have hsol_le : (solutionCount a S : ℝ) ≤
        (distinctSolutionCount a S : ℝ) + (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 2) := by
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have herr_mul : err n * (n : ℝ) ^ (k - 1) = (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; dsimp [err]; field_simp [hn_pos.ne']
    linarith
  · rintro ⟨o, ho, hbound⟩
    refine ⟨o, ho, fun n hn S hS hcard ↦ (hbound n hn S hS hcard).trans ?_⟩
    exact_mod_cast distinctSolutionCount_le_solutionCount a S

/-! ### 4. Sparsity, abundance, interval blowup, and Generalized Varnavides Problem -/

/-- An equation `a` is sparse if `turanThreshold a ε ≤ ε ^ (-C)` for some constant `C` and all
sufficiently small `ε > 0`. -/
def IsSparse {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ C : ℝ, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    turanThreshold a ε ≤ ENNReal.ofReal (ε ^ (-C))

/-- Unfolding equation for `IsSparse`. -/
theorem isSparse_def {k : ℕ} (a : Fin k → ℤ) :
    IsSparse a = ∃ C : ℝ, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      turanThreshold a ε ≤ ENNReal.ofReal (ε ^ (-C)) :=
  rfl

/-- Logical characterization of `IsSparse`. -/
@[simp, grind =]
theorem isSparse_iff {k : ℕ} {a : Fin k → ℤ} :
    IsSparse a ↔ ∃ C : ℝ, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      turanThreshold a ε ≤ ENNReal.ofReal (ε ^ (-C)) :=
  Iff.rfl

/-- Power-saving density formulation of sparsity: there exist `c > 0` and `N₀` such that for all
`n ≥ N₀`, every subset `S ⊆ {1, …, n}` with `#S ≥ n ^ (1 - c)` contains a distinct solution. -/
def IsSparsePowerSaving {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ c : ℝ, c > 0 ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
    (n : ℝ) ^ (1 - c) ≤ (#S : ℝ) → HasDistinctSolution a S

/-- Unfolding equation for `IsSparsePowerSaving`. -/
theorem isSparsePowerSaving_def {k : ℕ} (a : Fin k → ℤ) :
    IsSparsePowerSaving a = ∃ c : ℝ, c > 0 ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset ℕ,
      S ⊆ Finset.Icc 1 n → (n : ℝ) ^ (1 - c) ≤ (#S : ℝ) → HasDistinctSolution a S :=
  rfl

/-- Logical characterization of `IsSparsePowerSaving`. -/
@[simp, grind =]
theorem isSparsePowerSaving_iff {k : ℕ} {a : Fin k → ℤ} :
    IsSparsePowerSaving a ↔ ∃ c : ℝ, c > 0 ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset ℕ,
      S ⊆ Finset.Icc 1 n → (n : ℝ) ^ (1 - c) ≤ (#S : ℝ) → HasDistinctSolution a S :=
  Iff.rfl

/-- Equivalence between polynomial Turán threshold bounds (`IsSparse`) and power-saving subset size
bounds (`IsSparsePowerSaving`) for equations in `k ≥ 2` variables. -/
theorem isSparse_iff_isSparsePowerSaving {k : ℕ} {a : Fin k → ℤ} (hk : 2 ≤ k) :
    IsSparse a ↔ IsSparsePowerSaving a := by
  constructor
  · rintro ⟨C, ε₀, hε₀, hC⟩
    have hC1 : 1 ≤ C := one_le_of_turanThreshold_le_rpow hk ⟨ε₀, hε₀, hC⟩
    let c : ℝ := 1 / (2 * C)
    have hc_pos : 0 < c := by positivity
    let B_real : ℝ := max 2 ((2 / min ε₀ 1) ^ (1 / c))
    refine ⟨c, hc_pos, ⌈B_real⌉₊, fun n hn S hS hcard ↦ ?_⟩
    have hn_ge_B : B_real ≤ (n : ℝ) := (Nat.le_ceil B_real).trans (by exact_mod_cast hn)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn_ge_B
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    let ε : ℝ := (n : ℝ) ^ (-c)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
    have hmin_pos : 0 < min ε₀ 1 := lt_min hε₀ zero_lt_one
    have hdiv_le : 2 / min ε₀ 1 ≤ (n : ℝ) ^ c := by
      have := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hn_ge_B) hc_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hc_pos.ne', Real.rpow_one] at this
    have hε_lt_ε₀ : ε < ε₀ := by
      have hnc_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos _
      have hinv : ε ≤ min ε₀ 1 / 2 := by
        dsimp [ε]; rw [Real.rpow_neg hn_pos.le, inv_eq_one_div, div_le_iff₀ hnc_pos]
        have := mul_le_mul_of_nonneg_left hdiv_le (half_pos hmin_pos).le
        have hcancel : min ε₀ 1 / 2 * (2 / min ε₀ 1) = 1 := by field_simp [hmin_pos.ne']
        linarith
      exact hinv.trans_lt ((half_lt_self hmin_pos).trans_le (min_le_left _ _))
    have hrpow_eq : ε ^ (-C) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp [ε, c]; rw [← Real.rpow_mul hn_pos.le]; congr 1
      field_simp [show C ≠ 0 by linarith]
    have hle_n : turanThreshold a ε ≤ (n : ℝ≥0∞) := by
      refine (hC ε hε_pos hε_lt_ε₀).trans ?_
      rw [hrpow_eq, ← ENNReal.ofReal_natCast n]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_one_le : (1 : ℝ) ≤ (n : ℝ) := by linarith
      simpa using Real.rpow_le_rpow_of_exponent_le h_one_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hT := turanThreshold_le_natCast_iff.mp hle_n
    have hmul : ε * (n : ℝ) = (n : ℝ) ^ (1 - c) := by
      dsimp [ε]; rw [← Real.rpow_add_one hn_pos.ne']; ring_nf
    exact hT.2 n le_rfl S hS (hmul.trans_le hcard)
  · rintro ⟨c, hc_pos, N₀, hps⟩
    by_cases hc1 : 1 ≤ c
    · let M : ℕ := max N₀ 1
      refine ⟨1, min (1 / 2) (1 / (M : ℝ)), lt_min (by norm_num) (by positivity),
        fun ε hε0 hε ↦ ?_⟩
      have hM_le : (M : ℝ) ≤ ε ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, le_inv_comm₀ (by positivity) hε0, ← one_div]
        exact (hε.trans_le (min_le_right _ _)).le
      have hT : IsTuranThreshold a ε M := by
        refine ⟨le_max_right _ _, fun n hn S hS hcard ↦ ?_⟩
        have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
        have hrpow_le : (n : ℝ) ^ (1 - c) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
        have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (mul_pos hε0 (by linarith)) hcard
        have hS_ge_1 : (1 : ℝ) ≤ (#S : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hS_pos : 0 < #S)
        exact hps n hnN S hS (hrpow_le.trans hS_ge_1)
      exact (iInf₂_le M hT).trans <|
        (ENNReal.ofReal_natCast M).symm.trans_le (ENNReal.ofReal_le_ofReal hM_le)
    · push Not at hc1
      let C : ℝ := 2 / c
      let M : ℕ := max N₀ 1
      have hM1_pos : 0 < (M : ℝ) + 1 := by positivity
      let ε₀ : ℝ := min ((1 / 2 : ℝ) ^ c) (((M : ℝ) + 1) ^ (-c))
      refine ⟨C, ε₀, lt_min (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos hM1_pos _), fun ε hε0 hε ↦ ?_⟩
      let E : ℝ := ε ^ (-1 / c)
      let R : ℕ := ⌈E⌉₊
      have hE_eq : (ε⁻¹) ^ (1 / c) = E := by
        dsimp [E]; rw [Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]; ring_nf
      have htwo_le : 2 ≤ E := by
        have hinv_gt : ((1 / 2 : ℝ) ^ c)⁻¹ < ε⁻¹ :=
          inv_strictAnti₀ hε0 (hε.trans_le (min_le_left _ _))
        have hrpow := Real.rpow_le_rpow (by positivity) hinv_gt.le (one_div_pos.mpr hc_pos).le
        have hlhs : (((1 / 2 : ℝ) ^ c)⁻¹) ^ (1 / c) = 2 := by
          rw [← Real.inv_rpow (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num,
            ← Real.rpow_mul (by norm_num), mul_one_div_cancel hc_pos.ne', Real.rpow_one]
        rwa [hlhs, hE_eq] at hrpow
      have hR1 : 1 ≤ R := Nat.ceil_pos.mpr (by linarith)
      have hM_le_R : M ≤ R := by
        have hinv_gt : (((M : ℝ) + 1) ^ (-c))⁻¹ < ε⁻¹ :=
          inv_strictAnti₀ hε0 (hε.trans_le (min_le_right _ _))
        have hrpow := Real.rpow_le_rpow (by positivity) hinv_gt.le (one_div_pos.mpr hc_pos).le
        have hlhs : ((((M : ℝ) + 1) ^ (-c))⁻¹) ^ (1 / c) = (M : ℝ) + 1 := by
          rw [Real.rpow_neg hM1_pos.le, inv_inv, ← Real.rpow_mul hM1_pos.le,
            mul_one_div_cancel hc_pos.ne', Real.rpow_one]
        rw [hlhs, hE_eq] at hrpow
        exact Nat.cast_le.mp (by linarith [Nat.le_ceil E] : (M : ℝ) ≤ (R : ℝ))
      have hR_le_pow : (R : ℝ) ≤ ε ^ (-C) := by
        have hceil : (R : ℝ) < E + 1 := Nat.ceil_lt_add_one (by linarith)
        have hsq : E + 1 ≤ E ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith [htwo_le]
        have hmul : E ^ (2 : ℝ) = ε ^ (-C) := by
          dsimp [E, C]; rw [← Real.rpow_mul hε0.le]; congr 1; ring
        linarith
      have hT : IsTuranThreshold a ε R := by
        refine ⟨hR1, fun n hn S hS hcard ↦ ?_⟩
        have hnN : N₀ ≤ n := ((le_max_left _ _).trans hM_le_R).trans hn
        have hn_ge_E : E ≤ (n : ℝ) := (Nat.le_ceil E).trans (by exact_mod_cast hn)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hnc_ge : ε⁻¹ ≤ (n : ℝ) ^ c := by
          have := Real.rpow_le_rpow (by linarith) hn_ge_E hc_pos.le
          have hlhs : E ^ c = ε⁻¹ := by
            dsimp [E]; rw [← Real.rpow_mul hε0.le, div_mul_cancel₀ _ hc_pos.ne', Real.rpow_neg_one]
          rwa [hlhs] at this
        have hε_ge : (n : ℝ) ^ (-c) ≤ ε := by
          rw [Real.rpow_neg hn_pos.le]
          simpa using inv_anti₀ (inv_pos.mpr hε0) hnc_ge
        have hpow_le : (n : ℝ) ^ (1 - c) ≤ ε * (n : ℝ) := by
          rw [show (n : ℝ) ^ (1 - c) = (n : ℝ) ^ (-c) * (n : ℝ) by
            rw [← Real.rpow_add_one hn_pos.ne']; ring_nf]
          exact mul_le_mul_of_nonneg_right hε_ge hn_pos.le
        exact hps n hnN S hS (hpow_le.trans hcard)
      exact (iInf₂_le R hT).trans <|
        (ENNReal.ofReal_natCast R).symm.trans_le (ENNReal.ofReal_le_ofReal hR_le_pow)

/-- An equation `a` is abundant if `supersatConst a ε ≥ ε ^ C` for some constant `C` and all
sufficiently small `ε > 0`. -/
def IsAbundant {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ C : ℝ, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε ^ C ≤ supersatConst a ε

/-- Unfolding equation for `IsAbundant`. -/
theorem isAbundant_def {k : ℕ} (a : Fin k → ℤ) :
    IsAbundant a = ∃ C : ℝ, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε ^ C ≤ supersatConst a ε :=
  rfl

/-- Logical characterization of `IsAbundant`. -/
@[simp, grind =]
theorem isAbundant_iff {k : ℕ} {a : Fin k → ℤ} :
    IsAbundant a ↔ ∃ C : ℝ, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε ^ C ≤ supersatConst a ε :=
  Iff.rfl

/-- Finitary uniform abundance: there exist `c > 0` and `C > 0` such that for every `n ≥ 1`, every
`0 < ε ≤ 1`, and every `S ⊆ {1, …, n}` of size `#S ≥ ε * n`, `S` contains at least
`c * ε ^ C * n ^ (k - 1)` solutions to `a`. -/
def IsAbundantUniform {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ c : ℝ, c > 0 ∧ ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
      c * (ε ^ C) * ((n : ℝ) ^ (k - 1)) ≤ (solutionCount a S : ℝ)

/-- Unfolding equation for `IsAbundantUniform`. -/
theorem isAbundantUniform_def {k : ℕ} (a : Fin k → ℤ) :
    IsAbundantUniform a = ∃ c : ℝ, c > 0 ∧ ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
        c * (ε ^ C) * ((n : ℝ) ^ (k - 1)) ≤ (solutionCount a S : ℝ) :=
  rfl

/-- Logical characterization of `IsAbundantUniform`. -/
@[simp, grind =]
theorem isAbundantUniform_iff {k : ℕ} {a : Fin k → ℤ} :
    IsAbundantUniform a ↔ ∃ c : ℝ, c > 0 ∧ ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → ε * (n : ℝ) ≤ (#S : ℝ) →
        c * (ε ^ C) * ((n : ℝ) ^ (k - 1)) ≤ (solutionCount a S : ℝ) :=
  Iff.rfl

/-- Interval-blowup finitary lower bound: for any invariant equation `a` in `k ≥ 1` variables with
`B = ∑ i, (a i).natAbs`, every subset `S ⊆ {1, …, n}` (`n ≥ 1`) with `#S ≥ ε * n` (`0 < ε ≤ 1`)
satisfies `B ^ (k - 1) * supersatConst a (ε / B) * n ^ (k - 1) ≤ solutionCount a S`. -/
theorem finitary_solutionCount_ge_supersatConst {k : ℕ} {a : Fin k → ℤ} (hk : 1 ≤ k)
    (ha : IsInvariantEq a) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) (hcard : ε * (n : ℝ) ≤ (#S : ℝ)) :
    (((∑ i : Fin k, (a i).natAbs : ℕ) : ℝ) ^ (k - 1)) *
      supersatConst a (ε / (∑ i : Fin k, (a i).natAbs : ℕ)) * ((n : ℝ) ^ (k - 1)) ≤
        (solutionCount a S : ℝ) := by
  classical
  have hne : ∃ i : Fin k, a i ≠ 0 := ⟨⟨0, hk⟩, ha.coeff_ne_zero ⟨0, hk⟩⟩
  let B : ℕ := ∑ i : Fin k, (a i).natAbs
  have hB_pos : 0 < B := lt_of_lt_of_le (by omega : 0 < 2) (two_le_sum_natAbs_of_ne_zero hne ha.2)
  have hεB_le_one : ε / (B : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (hε1.trans (by exact_mod_cast hB_pos)) (by positivity)
  obtain ⟨⟨o, ho, hbound⟩, -⟩ := isGreatest_supersatConst hne hεB_le_one
  have hBn_pow_pos : (0 : ℝ) < ((B : ℝ) ^ (k - 1)) * ((n : ℝ) ^ (k - 1)) :=
    mul_pos (pow_pos (by exact_mod_cast hB_pos) _) (pow_pos (by exact_mod_cast hn) _)
  have hstep : ∀ L : ℕ, 1 ≤ L →
      supersatConst a (ε / (B : ℝ)) - o (B * n * L) ≤
        (solutionCount a S : ℝ) / (((B : ℝ) ^ (k - 1)) * ((n : ℝ) ^ (k - 1))) := by
    intro L hL
    let M : ℕ := B * L
    have hM_pos : 0 < M := Nat.mul_pos hB_pos hL
    let enc : ℕ × ℕ → ℕ := fun p ↦ (p.1 - 1) * M + p.2
    let S_L : Finset ℕ := (S ×ˢ Finset.Icc 1 L).image enc
    have hinj_enc : Set.InjOn enc ((S ×ˢ Finset.Icc 1 L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have hr₁ : p₁.2 - 1 < M :=
        (by omega : p₁.2 - 1 < L).trans_le (Nat.le_mul_of_pos_left L hB_pos)
      have hr₂ : p₂.2 - 1 < M :=
        (by omega : p₂.2 - 1 < L).trans_le (Nat.le_mul_of_pos_left L hB_pos)
      have heq' : (p₁.1 - 1) * M + (p₁.2 - 1) = (p₂.1 - 1) * M + (p₂.2 - 1) := by
        dsimp [enc] at heq; omega
      have hdiv : p₁.1 - 1 = p₂.1 - 1 := by
        have hd₁ : ((p₁.1 - 1) * M + (p₁.2 - 1)) / M = p₁.1 - 1 := by
          rw [mul_comm (p₁.1 - 1) M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr₁, add_zero]
        have hd₂ : ((p₂.1 - 1) * M + (p₂.2 - 1)) / M = p₂.1 - 1 := by
          rw [mul_comm (p₂.1 - 1) M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr₂, add_zero]
        rw [← hd₁, heq', hd₂]
      have hx1 := Finset.mem_Icc.mp (hS hp₁.1)
      have hx2 := Finset.mem_Icc.mp (hS hp₂.1)
      have hp1_eq : p₁.1 = p₂.1 := by omega
      exact Prod.ext hp1_eq (by dsimp [enc] at heq; rw [hp1_eq] at heq; omega)
    have hSL_sub : S_L ⊆ Finset.Icc 1 (B * n * L) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨x, r⟩, hxr, rfl⟩
      rw [Finset.mem_product, Finset.mem_Icc] at hxr
      have hx_Icc := Finset.mem_Icc.mp (hS hxr.1)
      refine Finset.mem_Icc.mpr ⟨by dsimp [enc]; omega, ?_⟩
      dsimp [enc, M]
      calc
        (x - 1) * (B * L) + r ≤ (n - 1) * (B * L) + B * L :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
            (hxr.2.2.trans (Nat.le_mul_of_pos_left L hB_pos))
        _ = n * (B * L) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        _ = B * n * L := by ring
    have hSL_card : #S_L = #S * L := by
      rw [Finset.card_image_of_injOn hinj_enc, Finset.card_product, Nat.card_Icc,
        add_tsub_cancel_right]
    have hSL_dense : (ε / (B : ℝ)) * ((B * n * L : ℕ) : ℝ) ≤ (#S_L : ℝ) := by
      rw [hSL_card]; push_cast
      have hB_ne : (B : ℝ) ≠ 0 := by positivity
      rw [show (ε / (B : ℝ)) * ((B : ℝ) * (n : ℝ) * (L : ℝ)) = (ε * (n : ℝ)) * (L : ℝ) by
        field_simp [hB_ne]]
      exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg L)
    have hSL_sol : solutionCount a S_L ≤ solutionCount a S * L ^ (k - 1) := by
      let qMap : ℕ → ℕ := fun z ↦ (z - 1) / M + 1
      let rMap : ℕ → ℕ := fun z ↦ (z - 1) % M + 1
      have hqr_enc : ∀ x ∈ S, ∀ r ∈ Finset.Icc 1 L,
          qMap (enc (x, r)) = x ∧ rMap (enc (x, r)) = r := by
        intro x hx r hr
        have hx1 := (Finset.mem_Icc.mp (hS hx)).1
        have hr_Icc := Finset.mem_Icc.mp hr
        have hr_lt : r - 1 < M :=
          (by omega : r - 1 < L).trans_le (Nat.le_mul_of_pos_left L hB_pos)
        have henc_sub : enc (x, r) - 1 = M * (x - 1) + (r - 1) := by
          dsimp [enc]; rw [mul_comm]; omega
        refine ⟨?_, ?_⟩
        · dsimp [qMap]; rw [henc_sub, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr_lt]; omega
        · dsimp [rMap]; rw [henc_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]; omega
      let splitMap : (Fin k → ℕ) → (Fin k → ℕ) × (Fin k → ℕ) :=
        fun z ↦ (fun i ↦ qMap (z i), fun i ↦ rMap (z i))
      have hinj_split : Set.InjOn splitMap (solutionFinset a S_L : Set (Fin k → ℕ)) := by
        intro z₁ hz₁ z₂ hz₂ hsp
        rw [Finset.mem_coe, mem_solutionFinset] at hz₁ hz₂
        ext i
        rcases Finset.mem_image.mp (hz₁.1 i) with ⟨⟨x₁, r₁⟩, h₁, hz₁_eq⟩
        rcases Finset.mem_image.mp (hz₂.1 i) with ⟨⟨x₂, r₂⟩, h₂, hz₂_eq⟩
        rw [Finset.mem_product] at h₁ h₂
        have hsp1 : qMap (z₁ i) = qMap (z₂ i) := congr_fun (congr_arg Prod.fst hsp) i
        have hsp2 : rMap (z₁ i) = rMap (z₂ i) := congr_fun (congr_arg Prod.snd hsp) i
        have hx_eq : x₁ = x₂ := by
          rwa [← hz₁_eq, (hqr_enc x₁ h₁.1 r₁ h₁.2).1,
            ← hz₂_eq, (hqr_enc x₂ h₂.1 r₂ h₂.2).1] at hsp1
        have hr_eq : r₁ = r₂ := by
          rwa [← hz₁_eq, (hqr_enc x₁ h₁.1 r₁ h₁.2).2,
            ← hz₂_eq, (hqr_enc x₂ h₂.1 r₂ h₂.2).2] at hsp2
        rw [← hz₁_eq, ← hz₂_eq, hx_eq, hr_eq]
      have hmaps_split : (solutionFinset a S_L).image splitMap ⊆
          solutionFinset a S ×ˢ solutionFinset a (Finset.Icc 1 L) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
        rw [mem_solutionFinset] at hz
        have hdec : ∀ i : Fin k, qMap (z i) ∈ S ∧ rMap (z i) ∈ Finset.Icc 1 L ∧
            (z i : ℤ) = ((qMap (z i) : ℤ) - 1) * (M : ℤ) + (rMap (z i) : ℤ) := by
          intro i
          rcases Finset.mem_image.mp (hz.1 i) with ⟨⟨x, r⟩, hxr, hzi⟩
          rw [Finset.mem_product] at hxr
          obtain ⟨hq, hrm⟩ := hqr_enc x hxr.1 r hxr.2
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hS hxr.1)).1
          refine ⟨hzi ▸ hq.symm ▸ hxr.1, hzi ▸ hrm.symm ▸ hxr.2, ?_⟩
          rw [← hzi, hq, hrm]
          have hsub_z : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := Nat.cast_sub hx1
          dsimp [enc]; rw [hsub_z]
        have hsum_split : (M : ℤ) * (∑ i : Fin k, a i * (qMap (z i) : ℤ)) +
            ∑ i : Fin k, a i * (rMap (z i) : ℤ) = 0 := by
          have hz_sol : ∑ i : Fin k, a i * (z i : ℤ) = 0 := hz.2
          have hcalc : ∑ i : Fin k, a i * (z i : ℤ) =
              (M : ℤ) * (∑ i : Fin k, a i * (qMap (z i) : ℤ)) - (M : ℤ) * (∑ i : Fin k, a i) +
              ∑ i : Fin k, a i * (rMap (z i) : ℤ) := by
            simp_rw [fun i ↦ (hdec i).2.2]
            have hterm : ∀ i : Fin k,
                a i * (((qMap (z i) : ℤ) - 1) * (M : ℤ) + (rMap (z i) : ℤ)) =
                  (M : ℤ) * (a i * (qMap (z i) : ℤ)) - (M : ℤ) * a i +
                    a i * (rMap (z i) : ℤ) := fun _ ↦ by ring
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [ha.2, mul_zero, sub_zero] at hcalc
          linarith
        have hr_abs_lt : |∑ i : Fin k, a i * (rMap (z i) : ℤ)| < (M : ℤ) := by
          have hr_shift : ∑ i : Fin k, a i * (rMap (z i) : ℤ) =
              ∑ i : Fin k, a i * ((rMap (z i) : ℤ) - 1) := by
            have : ∑ i : Fin k, a i * ((rMap (z i) : ℤ) - 1) =
                (∑ i : Fin k, a i * (rMap (z i) : ℤ)) - ∑ i : Fin k, a i := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
            rw [this, ha.2, sub_zero]
          have hB_eq : ∑ i : Fin k, |a i| = (B : ℤ) := by
            dsimp [B]; rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (Int.natCast_natAbs (a i)).symm
          rw [hr_shift]
          calc
            |∑ i : Fin k, a i * ((rMap (z i) : ℤ) - 1)|
              ≤ ∑ i : Fin k, |a i * ((rMap (z i) : ℤ) - 1)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin k, |a i| * |(rMap (z i) : ℤ) - 1| := by simp_rw [abs_mul]
            _ ≤ ∑ i : Fin k, |a i| * ((L : ℤ) - 1) := Finset.sum_le_sum fun i _ ↦ by
                have hri := Finset.mem_Icc.mp (hdec i).2.1
                exact mul_le_mul_of_nonneg_left
                  (by rw [abs_of_nonneg (by omega)]; omega) (abs_nonneg _)
            _ = (B : ℤ) * ((L : ℤ) - 1) := by rw [← Finset.sum_mul, hB_eq]
            _ < (B : ℤ) * (L : ℤ) := by
                have : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB_pos
                nlinarith
            _ = (M : ℤ) := rfl
        have hq_sol : ∑ i : Fin k, a i * (qMap (z i) : ℤ) = 0 := by
          by_contra hq_ne
          have hq_abs : 1 ≤ |∑ i : Fin k, a i * (qMap (z i) : ℤ)| := Int.one_le_abs hq_ne
          have hM_le : (M : ℤ) ≤ |(M : ℤ) * ∑ i : Fin k, a i * (qMap (z i) : ℤ)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
          have heq_neg : (M : ℤ) * ∑ i : Fin k, a i * (qMap (z i) : ℤ) =
              -(∑ i : Fin k, a i * (rMap (z i) : ℤ)) := by linarith
          rw [heq_neg, abs_neg] at hM_le; linarith
        rw [Finset.mem_product, mem_solutionFinset, mem_solutionFinset]
        exact ⟨⟨fun i ↦ (hdec i).1, hq_sol⟩, ⟨fun i ↦ (hdec i).2.1,
          by rw [hq_sol, mul_zero, zero_add] at hsum_split; exact hsum_split⟩⟩
      calc
        solutionCount a S_L = #((solutionFinset a S_L).image splitMap) := by
          rw [solutionCount_def, Finset.card_image_of_injOn hinj_split]
        _ ≤ #(solutionFinset a S ×ˢ solutionFinset a (Finset.Icc 1 L)) :=
          Finset.card_le_card hmaps_split
        _ = solutionCount a S * solutionCount a (Finset.Icc 1 L) := by
          rw [Finset.card_product, ← solutionCount_def, ← solutionCount_def]
        _ ≤ solutionCount a S * L ^ (k - 1) :=
          Nat.mul_le_mul_left _ (by simpa using solutionCount_le_card_pow_pred hne (Finset.Icc 1 L))
    have hlow_L := hbound (B * n * L) (Nat.mul_pos (Nat.mul_pos hB_pos hn) hL) S_L hSL_sub hSL_dense
    have hSL_r : (solutionCount a S_L : ℝ) ≤ (solutionCount a S : ℝ) * ((L : ℝ) ^ (k - 1)) := by
      exact_mod_cast hSL_sol
    have hpow_sp : ((B * n * L : ℕ) : ℝ) ^ (k - 1) =
        (((B : ℝ) ^ (k - 1)) * ((n : ℝ) ^ (k - 1))) * ((L : ℝ) ^ (k - 1)) := by
      push_cast; ring
    have hcomb : (supersatConst a (ε / (B : ℝ)) - o (B * n * L)) *
        (((B : ℝ) ^ (k - 1)) * ((n : ℝ) ^ (k - 1))) * ((L : ℝ) ^ (k - 1)) ≤
        (solutionCount a S : ℝ) * ((L : ℝ) ^ (k - 1)) := by
      rw [mul_assoc, ← hpow_sp]; exact hlow_L.trans hSL_r
    exact (le_div_iff₀ hBn_pow_pos).mpr
      (le_of_mul_le_mul_right hcomb (pow_pos (by exact_mod_cast hL) _))
  have hmul_atTop : Filter.Tendsto (fun L : ℕ ↦ B * n * L) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun m ↦
      ⟨m, fun L hL ↦ hL.trans (Nat.le_mul_of_pos_left L (Nat.mul_pos hB_pos hn))⟩
  have ho_sub : Filter.Tendsto (fun L : ℕ ↦ supersatConst a (ε / (B : ℝ)) - o (B * n * L))
      Filter.atTop (nhds (supersatConst a (ε / (B : ℝ)))) := by
    simpa using tendsto_const_nhds.sub (ho.comp hmul_atTop)
  have hlim := (le_div_iff₀ hBn_pow_pos).mp
    (le_of_tendsto ho_sub (Filter.eventually_atTop.mpr ⟨1, hstep⟩))
  linarith [show supersatConst a (ε / (B : ℝ)) * (((B : ℝ) ^ (k - 1)) * ((n : ℝ) ^ (k - 1))) =
    ((B : ℝ) ^ (k - 1)) * supersatConst a (ε / (B : ℝ)) * ((n : ℝ) ^ (k - 1)) by ring]

/-- Equivalence between asymptotic abundance (`IsAbundant`) and uniform finitary abundance
(`IsAbundantUniform`) for invariant equations in `k ≥ 1` variables. -/
theorem isAbundant_iff_isAbundantUniform {k : ℕ} {a : Fin k → ℤ} (hk : 1 ≤ k)
    (ha : IsInvariantEq a) :
    IsAbundant a ↔ IsAbundantUniform a := by
  have hne : ∃ i : Fin k, a i ≠ 0 := ⟨⟨0, hk⟩, ha.coeff_ne_zero ⟨0, hk⟩⟩
  constructor
  · rintro ⟨C₀, ε₀, hε₀, hC₀⟩
    let B : ℕ := ∑ i : Fin k, (a i).natAbs
    have hB2 : 2 ≤ B := two_le_sum_natAbs_of_ne_zero hne ha.2
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    let C : ℝ := max C₀ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := min (ε₀ / 2) (1 / (B : ℝ))
    have hδ_pos : 0 < δ := lt_min (half_pos hε₀) (by positivity)
    have hδ_lt_ε₀ : δ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
    have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans
      (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ B)) hB_pos.le)
    let c : ℝ := ((B : ℝ) ^ (k - 1)) * (δ ^ C)
    refine ⟨c, mul_pos (by positivity) (Real.rpow_pos_of_pos hδ_pos C), C, hC_pos,
      fun n hn ε hε0 hε1 S hS hcard ↦ ?_⟩
    have hfin := finitary_solutionCount_ge_supersatConst hk ha hn hε0 hε1 hS hcard
    suffices hle_sup : (δ ^ C) * (ε ^ C) ≤ supersatConst a (ε / (B : ℝ)) by
      have hmul : c * (ε ^ C) * ((n : ℝ) ^ (k - 1)) ≤
          ((B : ℝ) ^ (k - 1)) * supersatConst a (ε / (B : ℝ)) * ((n : ℝ) ^ (k - 1)) := by
        rw [show c * (ε ^ C) = ((B : ℝ) ^ (k - 1)) * ((δ ^ C) * (ε ^ C)) by dsimp [c]; ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle_sup (by positivity)) (by positivity)
      exact hmul.trans hfin
    have hεB_pos : 0 < ε / (B : ℝ) := div_pos hε0 hB_pos
    have hεB_le_one : ε / (B : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hε1.trans (by exact_mod_cast (by omega : 1 ≤ B))) hB_pos.le
    by_cases hsmall : ε / (B : ℝ) < δ
    · have hδ_le_invB : δ ≤ 1 / (B : ℝ) := min_le_right (ε₀ / 2) (1 / (B : ℝ))
      have hprod_le : δ * ε ≤ ε / (B : ℝ) := by
        simpa [one_div, inv_mul_eq_div] using mul_le_mul_of_nonneg_right hδ_le_invB hε0.le
      calc
        (δ ^ C) * (ε ^ C) = (δ * ε) ^ C := (Real.mul_rpow hδ_pos.le hε0.le).symm
        _ ≤ (ε / (B : ℝ)) ^ C := Real.rpow_le_rpow (by positivity) hprod_le hC_pos.le
        _ ≤ (ε / (B : ℝ)) ^ C₀ :=
          Real.rpow_le_rpow_of_exponent_ge hεB_pos hεB_le_one (le_max_left _ _)
        _ ≤ supersatConst a (ε / (B : ℝ)) := hC₀ _ hεB_pos (hsmall.trans hδ_lt_ε₀)
    · push Not at hsmall
      calc
        (δ ^ C) * (ε ^ C) ≤ (δ ^ C) * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one hε0.le hε1 hC_pos.le) (by positivity)
        _ = δ ^ C := mul_one _
        _ ≤ δ ^ C₀ := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one (le_max_left _ _)
        _ ≤ supersatConst a δ := hC₀ δ hδ_pos hδ_lt_ε₀
        _ ≤ supersatConst a (ε / (B : ℝ)) :=
          monotoneOn_supersatConst hne ⟨hδ_pos, hδ_le_one⟩ ⟨hεB_pos, hεB_le_one⟩ hsmall
  · rintro ⟨c, hc_pos, C, _hC_pos, hunif⟩
    refine ⟨C + 1, min 1 c, lt_min zero_lt_one hc_pos, fun ε hε0 hε ↦ ?_⟩
    have hε_le_one : ε ≤ 1 := (hε.trans_le (min_le_left _ _)).le
    have hε_le_c : ε ≤ c := (hε.trans_le (min_le_right _ _)).le
    have hsup : c * (ε ^ C) ≤ supersatConst a ε :=
      le_supersatConst_of_eventually_ge hne hε_le_one tendsto_const_nhds (N₀ := 1)
        fun n hn S hS hcard ↦ by simpa using hunif n hn ε hε0 hε_le_one S hS hcard
    have hpow_le : ε ^ (C + 1) ≤ c * (ε ^ C) := by
      rw [Real.rpow_add hε0, Real.rpow_one, mul_comm (ε ^ C) ε]
      exact mul_le_mul_of_nonneg_right hε_le_c (Real.rpow_nonneg hε0.le C)
    exact hpow_le.trans hsup

/-- Every abundant invariant equation in `k ≥ 3` variables is sparse. -/
theorem IsAbundant.isSparse {k : ℕ} {a : Fin k → ℤ} (hk : 3 ≤ k) (ha : IsInvariantEq a)
    (hab : IsAbundant a) : IsSparse a := by
  obtain ⟨c, hc_pos, C, _hC_pos, hunif⟩ := (isAbundant_iff_isAbundantUniform (by omega) ha).mp hab
  let K : ℝ := (k.choose 2 : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let ε₀ : ℝ := min (1 / 2) (c / K)
  refine ⟨C + 2, ε₀, lt_min (by norm_num) (div_pos hc_pos hK_pos), fun ε hε0 hε ↦ ?_⟩
  have hε_lt_half : ε < 1 / 2 := hε.trans_le (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := by linarith
  let E : ℝ := ε ^ (-(C + 1))
  let R : ℕ := ⌈E⌉₊
  have hinv_ge_2 : (2 : ℝ) ≤ ε⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hε0]; linarith
  have hpow_ge_2 : 2 ≤ E :=
    hinv_ge_2.trans <| (Real.rpow_neg_one ε).symm.trans_le <|
      Real.rpow_le_rpow_of_exponent_ge hε0 hε_le_one (by linarith)
  have hR1 : 1 ≤ R := Nat.ceil_pos.mpr (by linarith)
  have hR_le : (R : ℝ) ≤ ε ^ (-(C + 2)) := by
    have hceil : (R : ℝ) < E + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : 2 * E ≤ ε ^ (-(C + 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hinv_ge_2 (Real.rpow_nonneg hε0.le (-(C + 1)))
      rw [← Real.rpow_neg_one, ← Real.rpow_add hε0, show -1 + -(C + 1) = -(C + 2) by ring] at hmul
      exact hmul
    linarith
  have hK_lt : K < c * (ε ^ C) * E := by
    have hK_mul : K * ε < c := by
      have := hε.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hK_pos, mul_comm] at this
    have hmul := mul_lt_mul_of_pos_right hK_mul (inv_pos.mpr hε0)
    rw [mul_assoc, mul_inv_cancel₀ hε0.ne', mul_one] at hmul
    have hrhs : c * (ε ^ C) * E = c * ε⁻¹ := by
      dsimp [E]
      rw [mul_assoc, ← Real.rpow_add hε0, show C + -(C + 1) = -1 by ring, Real.rpow_neg_one]
    rwa [hrhs]
  have hT : IsTuranThreshold a ε R := by
    refine ⟨hR1, fun n hn S hS hcard ↦ ?_⟩
    have hn1 : 1 ≤ n := hR1.trans hn
    have hn_ge_E : E ≤ (n : ℝ) := (Nat.le_ceil E).trans (by exact_mod_cast hn)
    have hc_mul_gt : K < c * (ε ^ C) * (n : ℝ) :=
      hK_lt.trans_le (mul_le_mul_of_nonneg_left hn_ge_E (by positivity))
    have hsol_ge := hunif n hn1 ε hε0 hε_le_one S hS hcard
    have hcard_le : #S ≤ n := (Finset.card_le_card hS).trans (by simp)
    have hnat : solutionCount a S ≤ distinctSolutionCount a S + k.choose 2 * n ^ (k - 2) :=
      (solutionCount_le_distinctSolutionCount_add hk ha.coeff_ne_zero S).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard_le _)) _)
    have hsol_le : (solutionCount a S : ℝ) ≤
        (distinctSolutionCount a S : ℝ) + (k.choose 2 : ℝ) * ((n : ℝ) ^ (k - 2)) := by
      exact_mod_cast hnat
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (k - 2) := pow_pos (by exact_mod_cast hn1) _
    have hstrict : (k.choose 2 : ℝ) * ((n : ℝ) ^ (k - 2)) <
        c * (ε ^ C) * ((n : ℝ) ^ (k - 1)) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      have hchoose_lt : (k.choose 2 : ℝ) < c * (ε ^ C) * (n : ℝ) :=
        (by dsimp [K]; linarith : (k.choose 2 : ℝ) < K).trans hc_mul_gt
      have hmul := mul_lt_mul_of_pos_right hchoose_lt hn_pow_pos
      linarith [show c * (ε ^ C) * (n : ℝ) * ((n : ℝ) ^ (k - 2)) =
        c * (ε ^ C) * (((n : ℝ) ^ (k - 2)) * (n : ℝ)) by ring]
    have hdist_pos : 0 < distinctSolutionCount a S := by
      exact_mod_cast (by linarith : (0 : ℝ) < (distinctSolutionCount a S : ℝ))
    exact distinctSolutionCount_pos_iff_hasDistinctSolution.mp hdist_pos
  exact (iInf₂_le R hT).trans <|
    (ENNReal.ofReal_natCast R).symm.trans_le (ENNReal.ofReal_le_ofReal hR_le)

/-- An equation `a` satisfies the generalized Varnavides property if there exist `c > 0` and
`ε₀ > 0` such that for all `0 < ε < ε₀`, `turanThreshold a (ε ^ c)` is finite and
`1 / turanThreshold a (ε ^ c) ≤ ENNReal.ofReal (supersatConst a ε)`. -/
def SatisfiesGeneralizedVarnavides {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ c : ℝ, c > 0 ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    turanThreshold a (ε ^ c) ≠ ⊤ ∧
      1 / turanThreshold a (ε ^ c) ≤ ENNReal.ofReal (supersatConst a ε)

/-- Unfolding equation for `SatisfiesGeneralizedVarnavides`. -/
theorem satisfiesGeneralizedVarnavides_def {k : ℕ} (a : Fin k → ℤ) :
    SatisfiesGeneralizedVarnavides a = ∃ c : ℝ, c > 0 ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      turanThreshold a (ε ^ c) ≠ ⊤ ∧
        1 / turanThreshold a (ε ^ c) ≤ ENNReal.ofReal (supersatConst a ε) :=
  rfl

/-- Logical characterization of `SatisfiesGeneralizedVarnavides`. -/
@[simp, grind =]
theorem satisfiesGeneralizedVarnavides_iff {k : ℕ} {a : Fin k → ℤ} :
    SatisfiesGeneralizedVarnavides a ↔ ∃ c : ℝ, c > 0 ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      turanThreshold a (ε ^ c) ≠ ⊤ ∧
        1 / turanThreshold a (ε ^ c) ≤ ENNReal.ofReal (supersatConst a ε) :=
  Iff.rfl

/-- The generalized Varnavides problem asking whether every invariant linear equation in `k ≥ 3`
variables satisfies `SatisfiesGeneralizedVarnavides`. -/
def GeneralizedVarnavidesProblem : Prop :=
  ∀ ⦃k : ℕ⦄, 3 ≤ k → ∀ a : Fin k → ℤ, IsInvariantEq a → SatisfiesGeneralizedVarnavides a

/-- Unfolding equation for `GeneralizedVarnavidesProblem`. -/
theorem generalizedVarnavidesProblem_def :
    GeneralizedVarnavidesProblem =
      (∀ ⦃k : ℕ⦄, 3 ≤ k → ∀ a : Fin k → ℤ, IsInvariantEq a → SatisfiesGeneralizedVarnavides a) :=
  rfl

/-- Logical characterization of `GeneralizedVarnavidesProblem`. -/
@[simp, grind =]
theorem generalizedVarnavidesProblem_iff :
    GeneralizedVarnavidesProblem ↔
      ∀ ⦃k : ℕ⦄, 3 ≤ k → ∀ a : Fin k → ℤ, IsInvariantEq a → SatisfiesGeneralizedVarnavides a :=
  Iff.rfl

end Papers.arxiv_2405_09402
