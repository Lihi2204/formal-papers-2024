module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Miklós Bóna and Boris Pittel,
"Counting pairs of cycles whose product is a permutation with restricted cycle lengths",
arXiv:2407.10024 (v1), https://arxiv.org/abs/2407.10024. Original paper copyright (c) 2024
Miklós Bóna, Boris Pittel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2407_10024/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Permutations with Restricted Cycle Lengths and Exponential Generating Series

This module formalizes permutations with restricted cycle lengths ($A$-permutations) on
$\{1, \dots, N\}$ and their exponential generating series, multiplicity-sum expansions, complement
power-series relations, and exact rational and real-analytic closed forms for even, odd,
$d$-divisible, and derangement cycle-length sets.

## Main declarations

* **Cycle-length sets and $A$-permutations**:
  `Papers.arxiv_2407_10024.posCompl`, `Papers.arxiv_2407_10024.IsAPerm`,
  `Papers.arxiv_2407_10024.IsAPerm.of_isConj`,
  `Papers.arxiv_2407_10024.isAPerm_posCompl_iff`, `Papers.arxiv_2407_10024.aPermFinset`,
  `Papers.arxiv_2407_10024.permCount`, `Papers.arxiv_2407_10024.permProb`,
  `Papers.arxiv_2407_10024.permProbShift`, `Papers.arxiv_2407_10024.evenPos`,
  `Papers.arxiv_2407_10024.oddPos`, `Papers.arxiv_2407_10024.divPos`,
  `Papers.arxiv_2407_10024.derangementSet`,
  `Papers.arxiv_2407_10024.isAPerm_derangementSet_iff`.
* **Exponential generating series and multiplicity expansions**:
  `Papers.arxiv_2407_10024.cycleGenSeries`,
  `Papers.arxiv_2407_10024.permCount_eq_factorial_mul_coeff_exp`,
  `Papers.arxiv_2407_10024.permProb_eq_coeff_exp`,
  `Papers.arxiv_2407_10024.one_sub_X_mul_exp_cycleGenSeries_posCompl`,
  `Papers.arxiv_2407_10024.coeff_exp_neg_cycleGenSeries`,
  `Papers.arxiv_2407_10024.boundedMultFinset`, `Papers.arxiv_2407_10024.exactMultFinset`,
  `Papers.arxiv_2407_10024.permProb_eq_sum_boundedMultFinset`,
  `Papers.arxiv_2407_10024.permProb_posCompl_eq_sum_exactMultFinset`.
* **Analytic series and closed forms for $\mathcal{D}$, $\mathcal{E}$, $\mathcal{O}$, and
  derangements**:
  `Papers.arxiv_2407_10024.hasSum_cycleGenSeries_divPos_real`,
  `Papers.arxiv_2407_10024.hasSum_cycleGenSeries_evenPos_real`,
  `Papers.arxiv_2407_10024.hasSum_cycleGenSeries_oddPos_real`,
  `Papers.arxiv_2407_10024.coeff_exp_cycleGenSeries_divPos`,
  `Papers.arxiv_2407_10024.coeff_exp_neg_cycleGenSeries_divPos`,
  `Papers.arxiv_2407_10024.permProb_divPos_of_dvd`,
  `Papers.arxiv_2407_10024.permProb_divPos_of_not_dvd`,
  `Papers.arxiv_2407_10024.permProb_evenPos_of_even`,
  `Papers.arxiv_2407_10024.permProb_evenPos_of_odd`,
  `Papers.arxiv_2407_10024.permProb_oddPos_of_even`,
  `Papers.arxiv_2407_10024.permProb_oddPos_of_odd`,
  `Papers.arxiv_2407_10024.coeff_exp_cycleGenSeries_evenPos`,
  `Papers.arxiv_2407_10024.coeff_exp_neg_cycleGenSeries_evenPos`,
  `Papers.arxiv_2407_10024.exp_cycleGenSeries_oddPos_eq`,
  `Papers.arxiv_2407_10024.exp_neg_cycleGenSeries_oddPos_eq`,
  `Papers.arxiv_2407_10024.coeff_exp_cycleGenSeries_oddPos`,
  `Papers.arxiv_2407_10024.coeff_exp_neg_cycleGenSeries_oddPos`,
  `Papers.arxiv_2407_10024.permProb_derangementSet`,
  `Papers.arxiv_2407_10024.permProb_posCompl_derangementSet`,
  `Papers.arxiv_2407_10024.small_degree_perm_benchmarks`.

## Source correspondence

* `main.tex` (Section 1.1, Section 1.2 notes, and Section 2(a)):
  - `\label{1*}`: `Papers.arxiv_2407_10024.cycleGenSeries`,
    `Papers.arxiv_2407_10024.permCount_eq_factorial_mul_coeff_exp`.
  - `\label{2*}`: `Papers.arxiv_2407_10024.permProb_eq_coeff_exp`.
  - `\label{new?}` and Section 2(a) power-series complement derivation:
    `Papers.arxiv_2407_10024.one_sub_X_mul_exp_cycleGenSeries_posCompl`,
    `Papers.arxiv_2407_10024.coeff_exp_neg_cycleGenSeries`,
    `Papers.arxiv_2407_10024.boundedMultFinset`, `Papers.arxiv_2407_10024.exactMultFinset`,
    `Papers.arxiv_2407_10024.permProb_eq_sum_boundedMultFinset`,
    `Papers.arxiv_2407_10024.permProb_posCompl_eq_sum_exactMultFinset`.
  - `\label{2***}`: `Papers.arxiv_2407_10024.hasSum_cycleGenSeries_evenPos_real`,
    `Papers.arxiv_2407_10024.hasSum_cycleGenSeries_oddPos_real`.
  - `\label{2**}`: `Papers.arxiv_2407_10024.permProb_evenPos_of_even`,
    `Papers.arxiv_2407_10024.permProb_evenPos_of_odd`,
    `Papers.arxiv_2407_10024.permProb_oddPos_of_even`,
    `Papers.arxiv_2407_10024.permProb_oddPos_of_odd`.
  - `\label{6*}` and $p_N(\mathcal{D})$:
    `Papers.arxiv_2407_10024.hasSum_cycleGenSeries_divPos_real`,
    `Papers.arxiv_2407_10024.coeff_exp_cycleGenSeries_divPos`,
    `Papers.arxiv_2407_10024.coeff_exp_neg_cycleGenSeries_divPos`,
    `Papers.arxiv_2407_10024.permProb_divPos_of_dvd`,
    `Papers.arxiv_2407_10024.permProb_divPos_of_not_dvd`.
  - `\label{star}`: `Papers.arxiv_2407_10024.isAPerm_derangementSet_iff`,
    `Papers.arxiv_2407_10024.permProb_derangementSet`,
    `Papers.arxiv_2407_10024.permProb_posCompl_derangementSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10024

open Finset

/-! ### 1. Restricted cycle-length sets and $A$-permutations -/

/-- The positive-integer complement $A^c = \{1, 2, \dots\} \setminus A$ of a cycle-length set
$A \subseteq \mathbb{N}$. -/
def posCompl (A : Set ℕ) : Set ℕ := {r : ℕ | 1 ≤ r ∧ r ∉ A}

/-- Definitional unfolding of `Papers.arxiv_2407_10024.posCompl`. -/
theorem posCompl_def (A : Set ℕ) : posCompl A = {r : ℕ | 1 ≤ r ∧ r ∉ A} := by rfl

/-- Membership characterization of `Papers.arxiv_2407_10024.posCompl`. -/
@[simp, grind =]
theorem mem_posCompl_iff {A : Set ℕ} {r : ℕ} : r ∈ posCompl A ↔ 1 ≤ r ∧ r ∉ A := by rfl

/-- Double positive-integer complement recovers the positive elements of $A$. -/
theorem posCompl_posCompl (A : Set ℕ) : posCompl (posCompl A) = {r : ℕ | 1 ≤ r ∧ r ∈ A} := by
  ext r; simp only [mem_posCompl_iff, Set.mem_ofPred_eq]; tauto

/-- A permutation $\sigma \in \mathfrak{S}_N$ is an $A$-permutation if all parts of its cycle
partition (including fixed points as cycles of length $1$) belong to $A$. -/
def IsAPerm {N : ℕ} (A : Set ℕ) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ r ∈ σ.partition.parts, r ∈ A

/-- Definitional unfolding of `Papers.arxiv_2407_10024.IsAPerm`. -/
theorem isAPerm_def {N : ℕ} (A : Set ℕ) (σ : Equiv.Perm (Fin N)) :
    IsAPerm A σ = (∀ r ∈ σ.partition.parts, r ∈ A) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2407_10024.IsAPerm`. -/
@[simp, grind =]
theorem isAPerm_iff {N : ℕ} {A : Set ℕ} {σ : Equiv.Perm (Fin N)} :
    IsAPerm A σ ↔ ∀ r ∈ σ.partition.parts, r ∈ A := by rfl

/-- Being an $A$-permutation is invariant under conjugation in $\mathfrak{S}_N$. -/
theorem IsAPerm.of_isConj {N : ℕ} {A : Set ℕ} {σ τ : Equiv.Perm (Fin N)}
    (h : IsConj σ τ) (hσ : IsAPerm A σ) : IsAPerm A τ := fun r hr ↦
  hσ r ((Equiv.Perm.partition_eq_of_isConj.mp h).symm ▸ hr)

/-- Conjugate permutations in $\mathfrak{S}_N$ satisfy `IsAPerm A` simultaneously. -/
theorem isAPerm_iff_of_isConj {N : ℕ} {A : Set ℕ} {σ τ : Equiv.Perm (Fin N)}
    (h : IsConj σ τ) : IsAPerm A σ ↔ IsAPerm A τ :=
  ⟨IsAPerm.of_isConj h, IsAPerm.of_isConj h.symm⟩

/-- Since every cycle length of a permutation is at least $1$, being a `posCompl A`-permutation is
equivalent to being an $A^c$-permutation. -/
theorem isAPerm_posCompl_iff {N : ℕ} (A : Set ℕ) (σ : Equiv.Perm (Fin N)) :
    IsAPerm (posCompl A) σ ↔ IsAPerm Aᶜ σ := by
  simp only [isAPerm_iff, mem_posCompl_iff, Set.mem_compl_iff]
  exact ⟨fun h r hr ↦ (h r hr).2, fun h r hr ↦ ⟨σ.partition.parts_pos hr, h r hr⟩⟩

/-- The finite set of all $A$-permutations in $\mathfrak{S}_N$. -/
noncomputable def aPermFinset (N : ℕ) (A : Set ℕ) : Finset (Equiv.Perm (Fin N)) := by
  classical exact Finset.univ.filter (IsAPerm A)

/-- Membership characterization of `Papers.arxiv_2407_10024.aPermFinset`. -/
@[simp, grind =]
theorem mem_aPermFinset_iff {N : ℕ} {A : Set ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ aPermFinset N A ↔ IsAPerm A σ := by simp [aPermFinset]

/-- The count $\mathbb{P}_N(A)$ of permutations of $\{1, \dots, N\}$ whose cycle lengths all belong
to $A$. -/
noncomputable def permCount (N : ℕ) (A : Set ℕ) : ℕ := (aPermFinset N A).card

/-- Definitional unfolding of `Papers.arxiv_2407_10024.permCount`. -/
theorem permCount_def (N : ℕ) (A : Set ℕ) : permCount N A = (aPermFinset N A).card := by rfl

/-- At $N = 0$, the unique empty permutation vacuously satisfies `IsAPerm A`, so
$\mathbb{P}_0(A) = 1$. -/
@[simp]
theorem permCount_zero (A : Set ℕ) : permCount 0 A = 1 := by
  have huniv : aPermFinset 0 A = Finset.univ := by
    ext σ; simp only [mem_aPermFinset_iff, isAPerm_iff, Finset.mem_univ, iff_true]
    intro r hr
    have hsum : σ.partition.parts.sum = 0 := by simpa using σ.partition.parts_sum
    have hpos := σ.partition.parts_pos hr
    have hle := Multiset.le_sum_of_mem hr
    omega
  rw [permCount_def, huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_zero]

/-- With unrestricted cycle lengths $A = \mathbb{N}$, $\mathbb{P}_N(\mathbb{N}) = N!$. -/
@[simp]
theorem permCount_univ (N : ℕ) : permCount N Set.univ = N.factorial := by
  have huniv : aPermFinset N Set.univ = Finset.univ := by ext σ; simp
  rw [permCount_def, huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Upper bound $\mathbb{P}_N(A) \le N!$ for any $N \in \mathbb{N}$ and $A \subseteq \mathbb{N}$. -/
theorem permCount_le_factorial (N : ℕ) (A : Set ℕ) : permCount N A ≤ N.factorial := by
  rw [permCount_def]
  calc (aPermFinset N A).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin N))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = N.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The probability $p_N(A) = \mathbb{P}_N(A) / N!$ that a uniformly random permutation in
$\mathfrak{S}_N$ has all its cycle lengths in $A$. -/
noncomputable def permProb (N : ℕ) (A : Set ℕ) : ℚ := (permCount N A : ℚ) / (N.factorial : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2407_10024.permProb`. -/
theorem permProb_def (N : ℕ) (A : Set ℕ) :
    permProb N A = (permCount N A : ℚ) / (N.factorial : ℚ) := by rfl

/-- At $N = 0$, $p_0(A) = 1$ for every $A \subseteq \mathbb{N}$. -/
@[simp]
theorem permProb_zero (A : Set ℕ) : permProb 0 A = 1 := by simp [permProb_def]

/-- With unrestricted cycle lengths $A = \mathbb{N}$, $p_N(\mathbb{N}) = 1$. -/
@[simp]
theorem permProb_univ (N : ℕ) : permProb N Set.univ = 1 := by
  simp [permProb_def, Nat.cast_ne_zero.mpr N.factorial_ne_zero]

/-- Every probability $p_N(A)$ is nonnegative. -/
theorem zero_le_permProb (N : ℕ) (A : Set ℕ) : 0 ≤ permProb N A := by
  rw [permProb_def]; positivity

/-- Every probability $p_N(A)$ is at most $1$. -/
theorem permProb_le_one (N : ℕ) (A : Set ℕ) : permProb N A ≤ 1 := by
  rw [permProb_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos N))]
  exact_mod_cast permCount_le_factorial N A

/-- Shifted $A$-permutation probability sequence $n \mapsto p_{n-1}(A)$ with the boundary
convention $p_{-1}(A) = 0$ at $n = 0$. -/
noncomputable def permProbShift (n : ℕ) (A : Set ℕ) : ℚ :=
  match n with | 0 => 0 | m + 1 => permProb m A

/-- Definitional unfolding of `Papers.arxiv_2407_10024.permProbShift`. -/
theorem permProbShift_def (n : ℕ) (A : Set ℕ) :
    permProbShift n A = match n with | 0 => 0 | m + 1 => permProb m A := by rfl

/-- Boundary value $p_{-1}(A) = 0$ at $n = 0$. -/
@[simp, grind =]
theorem permProbShift_zero (A : Set ℕ) : permProbShift 0 A = 0 := by rfl

/-- Shifted value `permProbShift (m + 1) A = permProb m A`. -/
@[simp, grind =]
theorem permProbShift_succ (m : ℕ) (A : Set ℕ) : permProbShift (m + 1) A = permProb m A := by rfl

/-- The set $\mathcal{E} = \{2, 4, 6, \dots\}$ of even positive integers. -/
def evenPos : Set ℕ := {r : ℕ | 1 ≤ r ∧ Even r}

/-- Definitional unfolding of `Papers.arxiv_2407_10024.evenPos`. -/
theorem evenPos_def : evenPos = {r : ℕ | 1 ≤ r ∧ Even r} := by rfl

/-- Membership characterization of `Papers.arxiv_2407_10024.evenPos`. -/
@[simp, grind =]
theorem mem_evenPos_iff {r : ℕ} : r ∈ evenPos ↔ 1 ≤ r ∧ Even r := by rfl

/-- The set $\mathcal{O} = \{1, 3, 5, \dots\}$ of odd positive integers. -/
def oddPos : Set ℕ := {r : ℕ | 1 ≤ r ∧ Odd r}

/-- Definitional unfolding of `Papers.arxiv_2407_10024.oddPos`. -/
theorem oddPos_def : oddPos = {r : ℕ | 1 ≤ r ∧ Odd r} := by rfl

/-- Membership characterization of `Papers.arxiv_2407_10024.oddPos`. -/
@[simp, grind =]
theorem mem_oddPos_iff {r : ℕ} : r ∈ oddPos ↔ 1 ≤ r ∧ Odd r := by rfl

/-- The set $\mathcal{D} = \{r \ge 1 : d \mid r\}$ of positive integers divisible by $d$. -/
def divPos (d : ℕ) : Set ℕ := {r : ℕ | 1 ≤ r ∧ d ∣ r}

/-- Definitional unfolding of `Papers.arxiv_2407_10024.divPos`. -/
theorem divPos_def (d : ℕ) : divPos d = {r : ℕ | 1 ≤ r ∧ d ∣ r} := by rfl

/-- Membership characterization of `Papers.arxiv_2407_10024.divPos`. -/
@[simp, grind =]
theorem mem_divPos_iff {d r : ℕ} : r ∈ divPos d ↔ 1 ≤ r ∧ d ∣ r := by rfl

/-- The set $\{2, 3, \dots\}$ of cycle lengths at least $2$, characterizing derangements. -/
def derangementSet : Set ℕ := {r : ℕ | 2 ≤ r}

/-- Definitional unfolding of `Papers.arxiv_2407_10024.derangementSet`. -/
theorem derangementSet_def : derangementSet = {r : ℕ | 2 ≤ r} := by rfl

/-- Membership characterization of `Papers.arxiv_2407_10024.derangementSet`. -/
@[simp, grind =]
theorem mem_derangementSet_iff {r : ℕ} : r ∈ derangementSet ↔ 2 ≤ r := by rfl

/-- Computable decidability of membership in `Papers.arxiv_2407_10024.evenPos`. -/
instance instDecidablePredMemEvenPos : DecidablePred (· ∈ evenPos) :=
  fun r ↦ decidable_of_iff (1 ≤ r ∧ Even r) mem_evenPos_iff.symm

/-- Computable decidability of membership in `Papers.arxiv_2407_10024.oddPos`. -/
instance instDecidablePredMemOddPos : DecidablePred (· ∈ oddPos) :=
  fun r ↦ decidable_of_iff (1 ≤ r ∧ Odd r) mem_oddPos_iff.symm

/-- Computable decidability of membership in `Papers.arxiv_2407_10024.divPos`. -/
instance instDecidablePredMemDivPos (d : ℕ) : DecidablePred (· ∈ divPos d) :=
  fun r ↦ decidable_of_iff (1 ≤ r ∧ d ∣ r) mem_divPos_iff.symm

/-- Computable decidability of membership in `Papers.arxiv_2407_10024.derangementSet`. -/
instance instDecidablePredMemDerangementSet : DecidablePred (· ∈ derangementSet) :=
  fun r ↦ decidable_of_iff (2 ≤ r) mem_derangementSet_iff.symm

/-- The positive complement of the even positive integers is the odd positive integers. -/
@[simp]
theorem posCompl_evenPos : posCompl evenPos = oddPos := by
  ext r; simp only [mem_posCompl_iff, mem_evenPos_iff, mem_oddPos_iff, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.not_even_iff_odd.mp (h2 h1)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ Nat.not_even_iff_odd.mpr h2⟩⟩

/-- The positive complement of the odd positive integers is the even positive integers. -/
@[simp]
theorem posCompl_oddPos : posCompl oddPos = evenPos := by
  ext r; simp only [mem_posCompl_iff, mem_oddPos_iff, mem_evenPos_iff, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.not_odd_iff_even.mp (h2 h1)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ Nat.not_odd_iff_even.mpr h2⟩⟩

/-- Positive integers divisible by $2$ coincide with the even positive integers. -/
@[simp]
theorem divPos_two : divPos 2 = evenPos := by ext r; simp [even_iff_two_dvd]

/-- The positive complement of $\{2, 3, \dots\}$ is $\{1\}$. -/
@[simp]
theorem posCompl_derangementSet : posCompl derangementSet = {1} := by
  ext r; simp only [mem_posCompl_iff, mem_derangementSet_iff, Set.mem_singleton_iff]; omega

/-- A permutation of `Fin N` has all cycle lengths in $\{2, 3, \dots\}$ if and only if it is a
derangement. -/
theorem isAPerm_derangementSet_iff {N : ℕ} {σ : Equiv.Perm (Fin N)} :
    IsAPerm derangementSet σ ↔ σ ∈ derangements (Fin N) := by
  rw [isAPerm_iff, Equiv.Perm.parts_partition, Fintype.card_fin]
  constructor
  · intro h x hx
    have hx_not : x ∉ σ.support := Equiv.Perm.mem_support.not.mpr (not_not.mpr hx)
    have hlt : σ.support.card < N := by
      simpa using Finset.card_lt_card
        ⟨Finset.subset_univ _, fun hsub ↦ hx_not (hsub (Finset.mem_univ x))⟩
    have h1 : 1 ∈ σ.cycleType + Multiset.replicate (N - σ.support.card) 1 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have h2 : 2 ≤ 1 := mem_derangementSet_iff.mp (h 1 h1)
    omega
  · intro h r hr
    rw [mem_derangementSet_iff]
    rcases Multiset.mem_add.mp hr with hcyc | hrep
    · exact Equiv.Perm.two_le_of_mem_cycleType hcyc
    · have hsupp : σ.support = Finset.univ := by ext x; simp [Equiv.Perm.mem_support, h x]
      have hcard : σ.support.card = N := by simp [hsupp]
      rw [hcard, Nat.sub_self, Multiset.replicate_zero] at hrep
      cases hrep

/-! ### 2. Exponential generating series and multiplicity-sum formulas -/

/-- The exponential cycle-length generating series
$F_A(X) = \sum_{r \in A,\, r \ge 1} \frac{X^r}{r} \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def cycleGenSeries (A : Set ℕ) : PowerSeries ℚ :=
  PowerSeries.mk ({r ∈ A | 1 ≤ r}.indicator fun r : ℕ ↦ (r : ℚ)⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2407_10024.cycleGenSeries`. -/
theorem cycleGenSeries_def (A : Set ℕ) :
    cycleGenSeries A = PowerSeries.mk ({r ∈ A | 1 ≤ r}.indicator fun r : ℕ ↦ (r : ℚ)⁻¹) := by rfl

/-- Coefficient formula for `Papers.arxiv_2407_10024.cycleGenSeries`. -/
theorem coeff_cycleGenSeries (A : Set ℕ) (r : ℕ) :
    PowerSeries.coeff r (cycleGenSeries A) =
      {n ∈ A | 1 ≤ n}.indicator (fun n : ℕ ↦ (n : ℚ)⁻¹) r := by
  simp [cycleGenSeries_def]

/-- `if`-form coefficient formula for `Papers.arxiv_2407_10024.cycleGenSeries` when membership
in $A$ is decidable. -/
theorem coeff_cycleGenSeries_ite (A : Set ℕ) [DecidablePred (· ∈ A)] (r : ℕ) :
    PowerSeries.coeff r (cycleGenSeries A) = if 1 ≤ r ∧ r ∈ A then (r : ℚ)⁻¹ else 0 := by
  rw [coeff_cycleGenSeries]
  by_cases h : 1 ≤ r ∧ r ∈ A
  · have hmem : r ∈ {n ∈ A | 1 ≤ n} := ⟨h.2, h.1⟩
    rw [ite_eq_left h, Set.indicator_of_mem hmem]
  · have hnot : r ∉ {n ∈ A | 1 ≤ n} := fun hm ↦ h ⟨hm.2, hm.1⟩
    rw [ite_eq_right h, Set.indicator_of_notMem hnot]

/-- Coefficient of $X^r$ in `cycleGenSeries A` when $1 \le r$ and $r \in A$. -/
theorem coeff_cycleGenSeries_of_mem {A : Set ℕ} {r : ℕ} (hr : 1 ≤ r) (hA : r ∈ A) :
    PowerSeries.coeff r (cycleGenSeries A) = (r : ℚ)⁻¹ := by
  have hmem : r ∈ {n ∈ A | 1 ≤ n} := ⟨hA, hr⟩
  rw [coeff_cycleGenSeries, Set.indicator_of_mem hmem]

/-- Vanishing of the $r$-th coefficient of `cycleGenSeries A` when $r = 0$ or $r \notin A$. -/
theorem coeff_cycleGenSeries_of_notMem {A : Set ℕ} {r : ℕ} (h : ¬ (1 ≤ r ∧ r ∈ A)) :
    PowerSeries.coeff r (cycleGenSeries A) = 0 := by
  have hnot : r ∉ {n ∈ A | 1 ≤ n} := fun hm ↦ h ⟨hm.2, hm.1⟩
  rw [coeff_cycleGenSeries, Set.indicator_of_notMem hnot]

/-- The constant term (degree-$0$ coefficient) of `cycleGenSeries A` vanishes. -/
@[simp]
theorem coeff_zero_cycleGenSeries (A : Set ℕ) :
    PowerSeries.coeff 0 (cycleGenSeries A) = 0 :=
  coeff_cycleGenSeries_of_notMem (by simp)

/-- `PowerSeries.constantCoeff` of `cycleGenSeries A` is zero. -/
@[simp]
theorem constantCoeff_cycleGenSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (cycleGenSeries A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_cycleGenSeries]

/-- `cycleGenSeries A` has zero constant coefficient and therefore admits power-series
substitution. -/
theorem hasSubst_cycleGenSeries (A : Set ℕ) : PowerSeries.HasSubst (cycleGenSeries A) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_cycleGenSeries A)

/-- `-cycleGenSeries A` has zero constant coefficient and therefore admits power-series
substitution. -/
theorem hasSubst_neg_cycleGenSeries (A : Set ℕ) : PowerSeries.HasSubst (-cycleGenSeries A) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [map_neg, constantCoeff_cycleGenSeries, neg_zero])

private noncomputable def ambientMultFinset (k : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Fintype.piFinset fun _ : Finset.Icc 1 k ↦ Finset.range (k + 1)).image fun f ↦
    Finsupp.onFinset (Finset.Icc 1 k)
      (fun r ↦ if hr : r ∈ Finset.Icc 1 k then f ⟨r, hr⟩ else 0)
      (fun r hr ↦ by
        split_ifs at hr with h
        · exact h
        · contradiction)

private lemma mem_ambientMultFinset_of_le {k : ℕ} {μ : ℕ →₀ ℕ}
    (hpos : ∀ r ∈ μ.support, 1 ≤ r) (hsum : ∑ r ∈ μ.support, r * μ r ≤ k) :
    μ ∈ ambientMultFinset k := by
  rw [ambientMultFinset, Finset.mem_image]
  have hsupp_sub : μ.support ⊆ Finset.Icc 1 k := fun r hr ↦ by
    have hμr : 1 ≤ μ r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
    have hle := (Finset.single_le_sum (fun s _ ↦ Nat.zero_le (s * μ s)) hr).trans hsum
    exact Finset.mem_Icc.mpr ⟨hpos r hr, (Nat.le_mul_of_pos_right r hμr).trans hle⟩
  refine ⟨fun x ↦ μ x.1, Fintype.mem_piFinset.mpr fun x ↦ Finset.mem_range.mpr ?_, ?_⟩
  · by_cases hx : x.1 ∈ μ.support
    · have hle := (Finset.single_le_sum (fun s _ ↦ Nat.zero_le (s * μ s)) hx).trans hsum
      have hμk := (Nat.le_mul_of_pos_left (μ x.1) (Finset.mem_Icc.mp x.2).1).trans hle
      omega
    · rw [Finsupp.notMem_support_iff.mp hx]; exact Nat.succ_pos k
  · ext r; simp only [Finsupp.onFinset_apply]; split_ifs with hr
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hr (hsupp_sub hmem)).symm

/-- Finite set of multiplicity functions $\mu : \mathbb{N} \to_0 \mathbb{N}$ supported in
$\{r \in B : 1 \le r\}$ satisfying $\sum_r r \mu_r \le k$. -/
noncomputable def boundedMultFinset (B : Set ℕ) (k : ℕ) : Finset (ℕ →₀ ℕ) := by
  classical
  exact (ambientMultFinset k).filter fun μ ↦
    (↑μ.support : Set ℕ) ⊆ {r ∈ B | 1 ≤ r} ∧ ∑ r ∈ μ.support, r * μ r ≤ k

/-- Finite set of multiplicity functions $\mu : \mathbb{N} \to_0 \mathbb{N}$ supported in
$\{r \in B : 1 \le r\}$ satisfying $\sum_r r \mu_r = \ell$. -/
noncomputable def exactMultFinset (B : Set ℕ) (ℓ : ℕ) : Finset (ℕ →₀ ℕ) := by
  classical
  exact (ambientMultFinset ℓ).filter fun μ ↦
    (↑μ.support : Set ℕ) ⊆ {r ∈ B | 1 ≤ r} ∧ ∑ r ∈ μ.support, r * μ r = ℓ

/-- Membership characterization of `Papers.arxiv_2407_10024.boundedMultFinset`. -/
@[simp, grind =]
theorem mem_boundedMultFinset_iff {B : Set ℕ} {k : ℕ} {μ : ℕ →₀ ℕ} :
    μ ∈ boundedMultFinset B k ↔
      (↑μ.support : Set ℕ) ⊆ {r ∈ B | 1 ≤ r} ∧ ∑ r ∈ μ.support, r * μ r ≤ k := by
  classical
  rw [boundedMultFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨hsub, hsum⟩ ↦
    ⟨mem_ambientMultFinset_of_le (fun r hr ↦ (hsub hr).2) hsum, hsub, hsum⟩⟩

/-- Membership characterization of `Papers.arxiv_2407_10024.exactMultFinset`. -/
@[simp, grind =]
theorem mem_exactMultFinset_iff {B : Set ℕ} {ℓ : ℕ} {μ : ℕ →₀ ℕ} :
    μ ∈ exactMultFinset B ℓ ↔
      (↑μ.support : Set ℕ) ⊆ {r ∈ B | 1 ≤ r} ∧ ∑ r ∈ μ.support, r * μ r = ℓ := by
  classical
  rw [exactMultFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨hsub, hsum⟩ ↦
    ⟨mem_ambientMultFinset_of_le (fun r hr ↦ (hsub hr).2) hsum.le, hsub, hsum⟩⟩

private lemma subst_exp_add {f g : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp ℚ).subst (f + g) =
      (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g := by
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  have hc1 := PowerSeries.constantCoeff_subst_exp hfg
  have hc2 : PowerSeries.constantCoeff
      ((PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_subst_exp hf,
      PowerSeries.constantCoeff_subst_exp hg, mul_one]
  rw [← PowerSeries.logOf_inj hc1 hc2, PowerSeries.logOf_subst_exp hfg,
    PowerSeries.logOf_mul (PowerSeries.constantCoeff_subst_exp hf)
      (PowerSeries.constantCoeff_subst_exp hg),
    PowerSeries.logOf_subst_exp hf, PowerSeries.logOf_subst_exp hg]

private lemma coeff_subst_exp_monomial {a : ℕ} (ha : 1 ≤ a) (c : ℚ) (u : ℕ) :
    PowerSeries.coeff u ((PowerSeries.exp ℚ).subst (PowerSeries.monomial a c)) =
      if a ∣ u then c ^ (u / a) / ((u / a).factorial : ℚ) else 0 := by
  have ha0 : a ≠ 0 := by omega
  have hpow : ∀ d : ℕ, (PowerSeries.monomial a c) ^ d = PowerSeries.monomial (a * d) (c ^ d) := by
    intro d; induction d with
    | zero => simp [PowerSeries.monomial_zero_eq_C_apply]
    | succ d ih => rw [pow_succ, ih, PowerSeries.monomial_mul_monomial, pow_succ, Nat.mul_succ]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.monomial' ha0 c)]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m (by omega), finsum_eq_single _ m]
    · rw [hpow m, PowerSeries.coeff_monomial_same, PowerSeries.coeff_exp, smul_eq_mul]
      simp [div_eq_mul_inv, mul_comm]
    · intro d hd
      rw [hpow d, PowerSeries.coeff_monomial,
        ite_eq_right (fun heq : a * m = a * d ↦ hd ((Nat.mul_right_inj ha0).mp heq).symm),
        smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [hpow d, PowerSeries.coeff_monomial, ite_eq_right (fun heq : u = a * d ↦ hdvd ⟨d, heq⟩),
      smul_zero]

private lemma exactMultFinset_empty (n : ℕ) :
    exactMultFinset (∅ : Set ℕ) n = if n = 0 then {0} else ∅ := by
  ext μ; split_ifs with hn
  · subst hn
    simp only [mem_exactMultFinset_iff, Set.mem_empty_iff_false, false_and, Set.ofPred_false,
      Set.subset_empty_iff, Finset.coe_eq_empty, Finsupp.support_eq_empty, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ by subst h; simp⟩
  · simp only [mem_exactMultFinset_iff, Set.mem_empty_iff_false, false_and, Set.ofPred_false,
      Set.subset_empty_iff, Finset.coe_eq_empty, Finsupp.support_eq_empty,
      Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    simp only [Finsupp.support_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero, sum_const_zero]
    exact Ne.symm hn

private lemma support_add_single_of_notMem {ν : ℕ →₀ ℕ} {a m : ℕ}
    (ha : a ∉ ν.support) (hm : m ≠ 0) :
    (ν + Finsupp.single a m).support = insert a ν.support := by
  rw [Finsupp.support_add_eq, Finsupp.support_single a hm, Finset.union_comm]
  · rfl
  · rw [Finset.disjoint_left]
    intro r hr hrs
    exact ha (Finset.mem_singleton.mp (Finsupp.support_single_subset hrs) ▸ hr)

private lemma coeff_subst_exp_sum_finset (c : ℕ → ℚ) (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.exp ℚ).subst (∑ r ∈ S, PowerSeries.monomial r (c r))) =
      ∑ μ ∈ exactMultFinset (S : Set ℕ) n,
        ∏ r ∈ μ.support, (c r) ^ (μ r) / ((μ r).factorial : ℚ) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.sum_empty, PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp]
    simp only [Finset.coe_empty, exactMultFinset_empty]
    split_ifs with hn
    · subst hn; simp
    · simp [hn]
  | insert a S ha ih =>
    have ha1 : 1 ≤ a := hS a (Finset.mem_insert_self a S)
    have ha0 : a ≠ 0 := by omega
    have hS1 : ∀ r ∈ S, 1 ≤ r := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    have hc_mon : PowerSeries.constantCoeff (PowerSeries.monomial a (c a)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial]
      simp [ha0.symm]
    have hc_sum : PowerSeries.constantCoeff (∑ r ∈ S, PowerSeries.monomial r (c r)) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by have := hS1 r hr; omega
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial]
      simp [hr0.symm]
    rw [Finset.sum_insert ha, subst_exp_add hc_mon hc_sum, PowerSeries.coeff_mul]
    let img : Finset (ℕ × ℕ) := (Finset.range (n / a + 1)).image fun m ↦ (a * m, n - a * m)
    have himg_sub : img ⊆ Finset.antidiagonal n := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
      have hma : m * a ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      exact Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (mul_comm m a ▸ hma))
    rw [← Finset.sum_subset himg_sub]
    · rw [Finset.sum_image (fun m₁ _ m₂ _ heq ↦ (Nat.mul_right_inj ha0).mp (Prod.mk.inj heq).1),
        Finset.coe_insert]
      have hmaps : ∀ μ ∈ exactMultFinset (insert a (S : Set ℕ)) n,
          μ a ∈ Finset.range (n / a + 1) := fun μ hμ ↦ by
        rw [mem_exactMultFinset_iff] at hμ; rw [Finset.mem_range]
        by_cases ha_mem : a ∈ μ.support
        · have hle : a * μ a ≤ n := by
            rw [← hμ.2]; exact Finset.single_le_sum (fun s _ ↦ Nat.zero_le (s * μ s)) ha_mem
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith))
        · rw [Finsupp.notMem_support_iff.mp ha_mem]; exact Nat.succ_pos _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      dsimp only
      rw [coeff_subst_exp_monomial ha1, ite_eq_left (dvd_mul_right a m),
        Nat.mul_div_cancel_left m (by omega), ih hS1 (n - a * m), Finset.mul_sum]
      have hle_am : a * m ≤ n := mul_comm m a ▸
        (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      refine Finset.sum_nbij' (fun ν ↦ ν + Finsupp.single a m) (fun μ ↦ Finsupp.erase a μ)
        ?_ ?_ ?_ ?_ ?_
      · intro ν hν
        rw [mem_exactMultFinset_iff] at hν
        have ha_not : a ∉ ν.support := fun hmem ↦ ha (hν.1 hmem).1
        rw [Finset.mem_filter, mem_exactMultFinset_iff]
        refine ⟨⟨fun r hr ↦ ?_, ?_⟩, ?_⟩
        · rcases Finset.mem_union.mp (Finsupp.support_add hr) with hrν | hrs
          · exact ⟨Set.mem_insert_of_mem a (hν.1 hrν).1, (hν.1 hrν).2⟩
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hrs)]
            exact ⟨Set.mem_insert a _, ha1⟩
        · by_cases hm0 : m = 0
          · subst hm0; simpa using hν.2
          · rw [support_add_single_of_notMem ha_not hm0, Finset.sum_insert ha_not]
            have h1 : (ν + Finsupp.single a m) a = m := by
              rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp ha_not, zero_add,
                Finsupp.single_eq_same]
            have h2 : ∑ r ∈ ν.support, r * (ν + Finsupp.single a m) r =
                ∑ r ∈ ν.support, r * ν r := Finset.sum_congr rfl fun r hr ↦ by
              rw [Finsupp.add_apply,
                Finsupp.single_eq_of_ne (fun heq : r = a ↦ ha_not (heq ▸ hr)), add_zero]
            rw [h1, h2, hν.2]; omega
        · rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp ha_not, zero_add,
            Finsupp.single_eq_same]
      · intro μ hμ
        rw [Finset.mem_filter, mem_exactMultFinset_iff] at hμ
        rcases hμ with ⟨⟨hsub, hsum⟩, hμa⟩
        rw [mem_exactMultFinset_iff]
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · rw [Finset.mem_coe, Finsupp.support_erase, Finset.mem_erase] at hr
          have hm' := hsub (Finset.mem_coe.mpr hr.2)
          rcases Set.mem_insert_iff.mp hm'.1 with rfl | hrs
          · exact (hr.1 rfl).elim
          · exact ⟨hrs, hm'.2⟩
        · rw [Finsupp.support_erase]
          have hcongr : ∑ r ∈ μ.support.erase a, r * (Finsupp.erase a μ) r =
              ∑ r ∈ μ.support.erase a, r * μ r := Finset.sum_congr rfl fun r hr ↦ by
            rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hr)]
          rw [hcongr]
          by_cases ha_mem : a ∈ μ.support
          · have htot := Finset.sum_erase_add μ.support (fun r ↦ r * μ r) ha_mem
            rw [hμa, hsum] at htot; omega
          · have hm0 : m = 0 := by rw [← hμa, Finsupp.notMem_support_iff.mp ha_mem]
            rw [Finset.erase_eq_of_notMem ha_mem, hsum, hm0, mul_zero, Nat.sub_zero]
      · intro ν hν
        have ha_not : a ∉ ν.support := fun hmem ↦ ha ((mem_exactMultFinset_iff.mp hν).1 hmem).1
        ext r; by_cases hra : r = a
        · subst hra; rw [Finsupp.erase_same, Finsupp.notMem_support_iff.mp ha_not]
        · rw [Finsupp.erase_ne hra, Finsupp.add_apply, Finsupp.single_eq_of_ne hra, add_zero]
      · intro μ hμ
        have hμa : μ a = m := (Finset.mem_filter.mp hμ).2
        ext r; by_cases hra : r = a
        · subst hra; simp [hμa]
        · simp [hra]
      · intro ν hν
        have ha_not : a ∉ ν.support := fun hmem ↦ ha ((mem_exactMultFinset_iff.mp hν).1 hmem).1
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [support_add_single_of_notMem ha_not hm0, Finset.prod_insert ha_not]
          congr 1
          · have h1 : (ν + Finsupp.single a m) a = m := by
              rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp ha_not, zero_add,
                Finsupp.single_eq_same]
            rw [h1]
          · refine Finset.prod_congr rfl fun r hr ↦ ?_
            have h2 : (ν + Finsupp.single a m) r = ν r := by
              rw [Finsupp.add_apply,
                Finsupp.single_eq_of_ne (fun heq : r = a ↦ ha_not (heq ▸ hr)), add_zero]
            rw [h2]
    · intro p hp hnot
      rw [coeff_subst_exp_monomial ha1]
      have hndvd : ¬ a ∣ p.1 := by
        rintro ⟨m, hm⟩; apply hnot; rw [Finset.mem_image]
        have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        have hm_le : m ≤ n / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), by ext <;> dsimp <;> omega⟩
      simp [hndvd]

private lemma coeff_subst_exp_mk (B : Set ℕ) (c : ℕ → ℚ) (N : ℕ) :
    PowerSeries.coeff N
        ((PowerSeries.exp ℚ).subst (PowerSeries.mk ({r ∈ B | 1 ≤ r}.indicator c))) =
      ∑ μ ∈ exactMultFinset B N,
        ∏ r ∈ μ.support, (c r) ^ (μ r) / ((μ r).factorial : ℚ) := by
  classical
  let G : PowerSeries ℚ := PowerSeries.mk ({r ∈ B | 1 ≤ r}.indicator c)
  let S : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ B)
  let G_fin : PowerSeries ℚ := ∑ r ∈ S, PowerSeries.monomial r (c r)
  have hG0 : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [G])
  have hGfin0 : PowerSeries.HasSubst G_fin := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    rw [PowerSeries.coeff_monomial]; simp [show (0 : ℕ) ≠ r by omega])
  have hdvd : PowerSeries.X ^ (N + 1) ∣ G - G_fin := by
    rw [PowerSeries.X_pow_dvd_iff]; intro r hr
    rw [map_sub, sub_eq_zero, map_sum]
    simp only [G, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
    by_cases hmem : 1 ≤ r ∧ r ∈ B
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩, hmem.2⟩
      have hrB : r ∈ {n ∈ B | 1 ≤ n} := ⟨hmem.2, hmem.1⟩
      rw [Set.indicator_of_mem hrB,
        Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr.symm]) (fun hnot ↦ (hnot hrS).elim)]
      simp
    · have hrnB : r ∉ {n ∈ B | 1 ≤ n} := fun hm ↦ hmem ⟨hm.2, hm.1⟩
      rw [Set.indicator_of_notMem hrnB]; symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hb_mem : 1 ≤ b ∧ b ∈ B :=
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, (Finset.mem_filter.mp hb).2⟩
      simp [show r ≠ b from fun heq ↦ hmem (heq ▸ hb_mem)]
  have hcoeff_eq : PowerSeries.coeff N ((PowerSeries.exp ℚ).subst G) =
      PowerSeries.coeff N ((PowerSeries.exp ℚ).subst G_fin) := by
    rw [PowerSeries.coeff_subst' hG0, PowerSeries.coeff_subst' hGfin0]
    refine finsum_congr fun d ↦ ?_; congr 1
    have h0 := (PowerSeries.X_pow_dvd_iff.mp (hdvd.trans (sub_dvd_pow_sub_pow G G_fin d)))
      N (Nat.lt_succ_self N)
    rwa [map_sub, sub_eq_zero] at h0
  have hexact_eq : exactMultFinset (S : Set ℕ) N = exactMultFinset B N := by
    ext μ; simp only [mem_exactMultFinset_iff]
    refine ⟨fun ⟨hsub, hsum⟩ ↦ ⟨fun r hr ↦ ⟨(Finset.mem_filter.mp (hsub hr).1).2, (hsub hr).2⟩,
      hsum⟩, fun ⟨hsub, hsum⟩ ↦ ⟨fun r hr ↦ ?_, hsum⟩⟩
    have hm := hsub hr
    have hμr : 1 ≤ μ r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
    have hle : r * μ r ≤ N := by
      rw [← hsum]; exact Finset.single_le_sum (fun s _ ↦ Nat.zero_le (s * μ s)) hr
    exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm.2, (Nat.le_mul_of_pos_right r hμr).trans hle⟩, hm.1⟩), hm.2⟩
  change PowerSeries.coeff N ((PowerSeries.exp ℚ).subst G) = _
  rw [hcoeff_eq, coeff_subst_exp_sum_finset c S
    (fun r hr ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1) N, hexact_eq]

/-- Exponential generating function formula $\mathbb{P}_N(A) = N! \cdot [X^N] \exp(F_A(X))$
counting $A$-permutations of $\{1, \dots, N\}$. -/
theorem permCount_eq_factorial_mul_coeff_exp (N : ℕ) (A : Set ℕ) :
    (permCount N A : ℚ) =
      (N.factorial : ℚ) *
        PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (cycleGenSeries A)) := by
  classical
  let P_A : Finset N.Partition := Finset.univ.filter fun p : N.Partition ↦ ∀ r ∈ p.parts, r ∈ A
  let fib : N.Partition → Finset (Equiv.Perm (Fin N)) :=
    fun p ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ σ.partition.parts = p.parts
  have hdisj : (P_A : Set N.Partition).PairwiseDisjoint fib := fun p₁ _ p₂ _ hpne ↦
    Finset.disjoint_left.mpr fun σ h1 h2 ↦
      hpne (Nat.Partition.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hunion : P_A.biUnion fib = aPermFinset N A := by
    ext σ; simp only [Finset.mem_biUnion, mem_aPermFinset_iff, isAPerm_iff]
    refine ⟨fun ⟨p, hp, hσ⟩ r hr ↦
      (Finset.mem_filter.mp hp).2 r ((Finset.mem_filter.mp hσ).2 ▸ hr), fun hσ ↦ ?_⟩
    let p : N.Partition := Equiv.cast (congrArg Nat.Partition (Fintype.card_fin N)) σ.partition
    have hparts : p.parts = σ.partition.parts := TauCeti.parts_equivCast (Fintype.card_fin N) _
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun r hr ↦ hσ r (hparts ▸ hr)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hparts.symm⟩⟩
  have hcard : permCount N A = ∑ p ∈ P_A, N.factorial / TauCeti.zPart p := by
    rw [permCount_def, ← hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← TauCeti.card_partition_parts_div_zPart_fin N p, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hrat_sum :
      (permCount N A : ℚ) = (N.factorial : ℚ) * ∑ p ∈ P_A, (TauCeti.zPart p : ℚ)⁻¹ := by
    rw [hcard, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hz : (TauCeti.zPart p : ℚ) ≠ 0 := by exact_mod_cast (TauCeti.zPart_pos p).ne'
    have hdvd : (TauCeti.zPart p : ℚ) * ((N.factorial / TauCeti.zPart p : ℕ) : ℚ) =
        (N.factorial : ℚ) := by exact_mod_cast Nat.mul_div_cancel' (TauCeti.zPart_dvd_factorial p)
    rw [← hdvd, mul_comm (TauCeti.zPart p : ℚ), mul_assoc, mul_inv_cancel₀ hz, mul_one]
  rw [hrat_sum]; congr 1
  rw [cycleGenSeries_def, coeff_subst_exp_mk A (fun r ↦ (r : ℚ)⁻¹) N]
  refine Finset.sum_bij (fun (p : N.Partition) _ ↦ p.parts.toFinsupp) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp; rw [mem_exactMultFinset_iff]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, Multiset.toFinsupp_support, Multiset.mem_toFinset] at hr
      exact ⟨hp.2 r hr, p.parts_pos hr⟩
    · have hsum := Finsupp.sum_toMultiset p.parts.toFinsupp
      rw [Multiset.toFinsupp_toMultiset, p.parts_sum, Finsupp.sum] at hsum
      exact (Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]).trans hsum.symm
  · intro p₁ _ p₂ _ heq
    exact Nat.Partition.ext (Multiset.toFinsupp.injective heq)
  · intro μ hμ
    rw [mem_exactMultFinset_iff] at hμ
    have hpos : ∀ {r : ℕ}, r ∈ μ.toMultiset → 0 < r := fun {r} hr ↦ by
      have hrs : r ∈ μ.support := by rwa [← Finsupp.toFinset_toMultiset, Multiset.mem_toFinset]
      exact (hμ.1 hrs).2
    have hsum : μ.toMultiset.sum = N := by
      rw [Finsupp.sum_toMultiset, ← hμ.2, Finsupp.sum]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    let p : N.Partition := ⟨μ.toMultiset, hpos, hsum⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun r hr ↦ ?_⟩,
      Finsupp.toMultiset_toFinsupp μ⟩
    have hrs : r ∈ μ.support := by rwa [← Finsupp.toFinset_toMultiset, Multiset.mem_toFinset]
    exact (hμ.1 hrs).1
  · intro p _
    rw [TauCeti.zPart_def, Nat.cast_prod, ← Finset.prod_inv_distrib, Multiset.toFinsupp_support]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Multiset.toFinsupp_apply, TauCeti.partMultiplicity_eq_count, Nat.cast_mul, Nat.cast_pow,
      mul_inv, inv_pow, div_eq_mul_inv]

/-- Exponential generating function formula $p_N(A) = [X^N] \exp(F_A(X))$ for the probability that
a uniformly random permutation of $\{1, \dots, N\}$ is an $A$-permutation. -/
theorem permProb_eq_coeff_exp (N : ℕ) (A : Set ℕ) :
    permProb N A = PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (cycleGenSeries A)) := by
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  rw [permProb_def, permCount_eq_factorial_mul_coeff_exp, mul_div_cancel_left₀ _ hfac]

private lemma cycleGenSeries_add_posCompl (A : Set ℕ) :
    cycleGenSeries A + cycleGenSeries (posCompl A) = cycleGenSeries Set.univ := by
  classical
  ext r; rw [map_add, coeff_cycleGenSeries_ite, coeff_cycleGenSeries_ite, coeff_cycleGenSeries_ite]
  by_cases hr : 1 ≤ r
  · by_cases hA : r ∈ A <;> simp [hr, hA]
  · simp [hr]

private lemma one_sub_X_mul_exp_cycleGenSeries_univ :
    (1 - PowerSeries.X) * (PowerSeries.exp ℚ).subst (cycleGenSeries Set.univ) = 1 := by
  have heq : (PowerSeries.exp ℚ).subst (cycleGenSeries Set.univ) = PowerSeries.mk 1 := by
    ext n; rw [← permProb_eq_coeff_exp, permProb_univ, PowerSeries.coeff_mk, Pi.one_apply]
  rw [heq, mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ

/-- Complement generating-series identity
$(1 - X) \exp(F_{A^c}(X)) = \exp(-F_A(X))$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_X_mul_exp_cycleGenSeries_posCompl (A : Set ℕ) :
    (1 - PowerSeries.X) * (PowerSeries.exp ℚ).subst (cycleGenSeries (posCompl A)) =
      (PowerSeries.exp ℚ).subst (-cycleGenSeries A) := by
  have hunit : IsUnit ((PowerSeries.exp ℚ).subst (cycleGenSeries A)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.constantCoeff_subst_exp (constantCoeff_cycleGenSeries A)]
    exact isUnit_one
  refine hunit.mul_left_cancel ?_
  calc
    (PowerSeries.exp ℚ).subst (cycleGenSeries A) *
        ((1 - PowerSeries.X) * (PowerSeries.exp ℚ).subst (cycleGenSeries (posCompl A))) =
        (1 - PowerSeries.X) *
          ((PowerSeries.exp ℚ).subst (cycleGenSeries A) *
            (PowerSeries.exp ℚ).subst (cycleGenSeries (posCompl A))) := by ring
    _ = (1 - PowerSeries.X) *
          (PowerSeries.exp ℚ).subst (cycleGenSeries A + cycleGenSeries (posCompl A)) := by
        rw [subst_exp_add (constantCoeff_cycleGenSeries A)
          (constantCoeff_cycleGenSeries (posCompl A))]
    _ = 1 := by rw [cycleGenSeries_add_posCompl, one_sub_X_mul_exp_cycleGenSeries_univ]
    _ = (PowerSeries.exp ℚ).subst (cycleGenSeries A + -cycleGenSeries A) := by
        rw [add_neg_cancel, PowerSeries.subst_zero_eq_C_constantCoeff,
          PowerSeries.constantCoeff_exp]; simp
    _ = (PowerSeries.exp ℚ).subst (cycleGenSeries A) *
          (PowerSeries.exp ℚ).subst (-cycleGenSeries A) := by
        rw [subst_exp_add (constantCoeff_cycleGenSeries A)
          (by rw [map_neg, constantCoeff_cycleGenSeries, neg_zero])]

/-- Coefficient extraction $[X^\ell] \exp(-F_A(X)) = p_\ell(A^c) - p_{\ell-1}(A^c)$ with the
convention $p_{-1}(A^c) = 0$. -/
theorem coeff_exp_neg_cycleGenSeries (ℓ : ℕ) (A : Set ℕ) :
    PowerSeries.coeff ℓ ((PowerSeries.exp ℚ).subst (-cycleGenSeries A)) =
      permProb ℓ (posCompl A) - permProbShift ℓ (posCompl A) := by
  rw [← one_sub_X_mul_exp_cycleGenSeries_posCompl]
  cases ℓ with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, permProb_eq_coeff_exp,
      permProbShift_zero]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, permProb_eq_coeff_exp,
      permProbShift_succ, permProb_eq_coeff_exp]

/-- Explicit multiplicity-sum formula for $p_\ell(A^c)$ over exact partitions of $\ell$ supported
in $A^c$. -/
theorem permProb_posCompl_eq_sum_exactMultFinset (ℓ : ℕ) (A : Set ℕ) :
    permProb ℓ (posCompl A) =
      ∑ μ ∈ exactMultFinset (posCompl A) ℓ,
        ∏ r ∈ μ.support, (1 : ℚ) / ((r : ℚ) ^ (μ r) * ((μ r).factorial : ℚ)) := by
  rw [permProb_eq_coeff_exp, cycleGenSeries_def,
    coeff_subst_exp_mk (posCompl A) (fun r ↦ (r : ℚ)⁻¹) ℓ]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  rw [inv_pow, one_div, mul_inv, div_eq_mul_inv]

/-- Explicit alternating multiplicity-sum formula for $p_k(A)$ over bounded multiplicity functions
supported in $A^c$ with $\sum_r r \mu_r \le k$. -/
theorem permProb_eq_sum_boundedMultFinset (k : ℕ) (A : Set ℕ) :
    permProb k A =
      ∑ μ ∈ boundedMultFinset (posCompl A) k,
        ∏ r ∈ μ.support, ((-1 : ℚ) ^ (μ r)) / ((r : ℚ) ^ (μ r) * ((μ r).factorial : ℚ)) := by
  classical
  have hcc_eq : cycleGenSeries (posCompl (posCompl A)) = cycleGenSeries A := by
    ext r; rw [coeff_cycleGenSeries_ite, coeff_cycleGenSeries_ite, posCompl_posCompl]
    simp only [Set.mem_ofPred_eq]; by_cases hr : 1 ≤ r <;> simp [hr]
  have hid : (PowerSeries.exp ℚ).subst (cycleGenSeries A) =
      PowerSeries.mk 1 * (PowerSeries.exp ℚ).subst (-cycleGenSeries (posCompl A)) := by
    have h1 := one_sub_X_mul_exp_cycleGenSeries_posCompl (posCompl A)
    rw [hcc_eq] at h1
    calc (PowerSeries.exp ℚ).subst (cycleGenSeries A) =
          (PowerSeries.mk 1 * (1 - PowerSeries.X)) *
            (PowerSeries.exp ℚ).subst (cycleGenSeries A) := by
          rw [PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]
      _ = PowerSeries.mk 1 *
            ((1 - PowerSeries.X) * (PowerSeries.exp ℚ).subst (cycleGenSeries A)) := by ring
      _ = PowerSeries.mk 1 * (PowerSeries.exp ℚ).subst (-cycleGenSeries (posCompl A)) := by rw [h1]
  have hneg_mk : -cycleGenSeries (posCompl A) =
      PowerSeries.mk ({r ∈ posCompl A | 1 ≤ r}.indicator fun r : ℕ ↦ -(r : ℚ)⁻¹) := by
    ext r; rw [map_neg, coeff_cycleGenSeries, PowerSeries.coeff_mk, Set.indicator_neg]
  rw [permProb_eq_coeff_exp, hid, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum :
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.coeff j (PowerSeries.mk 1) *
          PowerSeries.coeff (k - j) ((PowerSeries.exp ℚ).subst (-cycleGenSeries (posCompl A))) =
      ∑ ℓ ∈ Finset.range (k + 1),
        PowerSeries.coeff ℓ ((PowerSeries.exp ℚ).subst (-cycleGenSeries (posCompl A))) := by
    rw [← Finset.sum_range_reflect
      (fun ℓ ↦ PowerSeries.coeff ℓ ((PowerSeries.exp ℚ).subst (-cycleGenSeries (posCompl A))))
      (k + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [PowerSeries.coeff_mk, Pi.one_apply, one_mul, Nat.add_sub_cancel]
  have hbi : (Finset.range (k + 1)).biUnion (exactMultFinset (posCompl A)) =
      boundedMultFinset (posCompl A) k := by
    ext μ; simp only [Finset.mem_biUnion, Finset.mem_range, mem_exactMultFinset_iff,
      mem_boundedMultFinset_iff]
    exact ⟨fun ⟨ℓ, _, hsub, hsum⟩ ↦ ⟨hsub, by omega⟩,
      fun ⟨hsub, hle⟩ ↦ ⟨∑ r ∈ μ.support, r * μ r, by omega, hsub, rfl⟩⟩
  have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (exactMultFinset (posCompl A)) :=
    fun ℓ₁ _ ℓ₂ _ hne ↦ Finset.disjoint_left.mpr fun μ h1 h2 ↦
      hne ((mem_exactMultFinset_iff.mp h1).2.symm.trans (mem_exactMultFinset_iff.mp h2).2)
  rw [hsum, ← hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [hneg_mk, coeff_subst_exp_mk (posCompl A) (fun r ↦ -(r : ℚ)⁻¹) ℓ]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

/-! ### 3. Analytic generating series and exact closed forms -/

/-- Real analytic identity $F_{\mathcal{D}}(x) = \frac{1}{d} \log((1 - x^d)^{-1})$ on $|x| < 1$
for integers $d > 1$. -/
theorem hasSum_cycleGenSeries_divPos_real {d : ℕ} (hd : 1 < d) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun r : ℕ ↦ if r ∈ divPos d then x ^ r / (r : ℝ) else 0)
      ((1 / (d : ℝ)) * Real.log ((1 - x ^ d)⁻¹)) := by
  have hd0 : d ≠ 0 := by omega
  have hxd : |x ^ d| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx hd0
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hxd).mul_left (1 / (d : ℝ))
  rw [Real.log_inv]
  have hinj : Function.Injective (fun k : ℕ ↦ d * (k + 1)) := fun a b hab ↦
    Nat.succ_inj.mp ((Nat.mul_right_inj hd0).mp hab)
  rw [← hinj.hasSum_iff]
  · refine hlog.congr_fun fun k ↦ ?_
    have hmem : d * (k + 1) ∈ divPos d := ⟨by nlinarith, dvd_mul_right d (k + 1)⟩
    simp only [Function.comp_apply, ite_eq_left hmem, pow_mul]; push_cast; field_simp
  · intro r hr
    have hnot : r ∉ divPos d := fun ⟨hr1, m, hm⟩ ↦ by
      subst hm; rcases m with _ | m
      · simp at hr1
      · exact hr ⟨m, rfl⟩
    simp [hnot]

/-- Real analytic identity $F_{\mathcal{E}}(x) = \log((1 - x^2)^{-1/2})$ on $|x| < 1$. -/
theorem hasSum_cycleGenSeries_evenPos_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun r : ℕ ↦ if r ∈ evenPos then x ^ r / (r : ℝ) else 0)
      (Real.log ((1 - x ^ 2) ^ (-(1 / 2 : ℝ)))) := by
  have h := hasSum_cycleGenSeries_divPos_real (d := 2) (by decide) hx
  have hx2 : 0 < 1 - x ^ 2 := by
    have habs : |x| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg x) hx (by decide)
    rw [sq_abs] at habs; linarith
  have hlog_eq : Real.log ((1 - x ^ 2) ^ (-(1 / 2 : ℝ))) =
      (1 / (2 : ℝ)) * Real.log ((1 - x ^ 2)⁻¹) := by
    rw [Real.log_rpow hx2, Real.log_inv]; ring
  rw [hlog_eq]
  exact h.congr_fun fun r ↦ by simp [divPos_two]

/-- Real analytic identity $F_{\mathcal{O}}(x) = \log(((1 + x) / (1 - x))^{1/2})$ on $|x| < 1$. -/
theorem hasSum_cycleGenSeries_oddPos_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun r : ℕ ↦ if r ∈ oddPos then x ^ r / (r : ℝ) else 0)
      (Real.log (((1 + x) / (1 - x)) ^ (1 / 2 : ℝ))) := by
  have hx_lt := abs_lt.mp hx
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have hlog := (Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_left (1 / 2 : ℝ)
  rw [Real.log_rpow (div_pos h1p h1m), Real.log_div h1p.ne' h1m.ne']
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp at hab; omega
  rw [← hinj.hasSum_iff]
  · refine hlog.congr_fun fun k ↦ ?_
    have hmem : 2 * k + 1 ∈ oddPos := ⟨by omega, ⟨k, rfl⟩⟩
    simp only [Function.comp_apply, ite_eq_left hmem]; push_cast; ring
  · intro r hr
    have hnot : r ∉ oddPos := fun ⟨_, k, hk⟩ ↦ hr ⟨k, hk.symm⟩
    simp [hnot]

private lemma one_sub_X_pow_mul_derivative_cycleGenSeries_divPos {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * PowerSeries.derivative (cycleGenSeries (divPos d)) =
      PowerSeries.X ^ (d - 1) := by
  ext n
  have hcd : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative (cycleGenSeries (divPos d))) =
      if d ∣ k + 1 then 1 else 0 := fun k ↦ by
    rw [PowerSeries.coeff_derivative, coeff_cycleGenSeries_ite]; simp only [mem_divPos_iff]
    by_cases h : d ∣ k + 1
    · rw [ite_eq_left ⟨by omega, ⟨by omega, h⟩⟩, ite_eq_left h]; push_cast
      exact inv_mul_cancel₀ (by positivity)
    · rw [ite_eq_right (fun hc ↦ h hc.2.2), ite_eq_right h, zero_mul]
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · rw [ite_eq_left hdn, ite_eq_right (by omega : n ≠ d - 1), hcd n, hcd (n - d)]
    have hmod : d ∣ n - d + 1 ↔ d ∣ n + 1 := by
      rw [show n + 1 = (n - d + 1) + d by omega, Nat.dvd_add_self_right]
    simp [hmod]
  · rw [ite_eq_right hdn, sub_zero, hcd n]
    by_cases hnd1 : n = d - 1
    · rw [ite_eq_left hnd1, ite_eq_left (by rw [show n + 1 = d by omega])]
    · rw [ite_eq_right hnd1, ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]

private lemma divPos_exp_recurrence {d : ℕ} (hd : 1 ≤ d) (s : ℚ) :
    let f := (PowerSeries.exp ℚ).subst (PowerSeries.C s * cycleGenSeries (divPos d))
    (∀ N, 1 ≤ N → N < d → PowerSeries.coeff N f = 0) ∧
      (∀ m : ℕ, ((m + d : ℕ) : ℚ) * PowerSeries.coeff (m + d) f =
        ((m : ℚ) + s) * PowerSeries.coeff m f) := by
  intro f
  have hsub : PowerSeries.HasSubst (PowerSeries.C s * cycleGenSeries (divPos d)) :=
    (hasSubst_cycleGenSeries (divPos d)).mul_right
  have hode : (1 - PowerSeries.X ^ d) * PowerSeries.derivative f =
      PowerSeries.C s * PowerSeries.X ^ (d - 1) * f := by
    dsimp [f]
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    calc (1 - PowerSeries.X ^ d) * (f * (PowerSeries.C s *
            PowerSeries.derivative (cycleGenSeries (divPos d)))) =
          PowerSeries.C s * ((1 - PowerSeries.X ^ d) *
            PowerSeries.derivative (cycleGenSeries (divPos d))) * f := by ring
      _ = PowerSeries.C s * PowerSeries.X ^ (d - 1) * f := by
          rw [one_sub_X_pow_mul_derivative_cycleGenSeries_divPos hd]
  constructor
  · intro N hN1 hNd
    have hcoeff := congrArg (PowerSeries.coeff (N - 1)) hode
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega), sub_zero, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero,
      show N - 1 + 1 = N by omega,
      show ((N - 1 : ℕ) : ℚ) + 1 = (N : ℚ) by exact_mod_cast (show N - 1 + 1 = N by omega)]
      at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (by exact_mod_cast (show N ≠ 0 by omega))
  · intro m
    have hcoeff := congrArg (PowerSeries.coeff (m + d - 1)) hode
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul',
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega : d - 1 ≤ m + d - 1), show m + d - 1 - (d - 1) = m by omega,
      show m + d - 1 + 1 = m + d by omega,
      show ((m + d - 1 : ℕ) : ℚ) + 1 = ((m + d : ℕ) : ℚ) by
        exact_mod_cast (show m + d - 1 + 1 = m + d by omega)] at hcoeff
    rcases m with _ | m
    · rw [ite_eq_right (by omega : ¬ d ≤ 0 + d - 1)] at hcoeff; simpa [mul_comm] using hcoeff
    · rw [ite_eq_left (by omega : d ≤ m + 1 + d - 1), show m + 1 + d - 1 - d = m by omega,
        PowerSeries.coeff_derivative, show ((m : ℕ) : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by
          push_cast; ring] at hcoeff
      linear_combination hcoeff

/-- Exact coefficient formula for $\exp(F_{\mathcal{D}}(X))$ for any $d \ge 1$. -/
theorem coeff_exp_cycleGenSeries_divPos {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (cycleGenSeries (divPos d))) =
      if d ∣ N then
        (∏ r ∈ Finset.range (N / d), ((r : ℚ) + (d : ℚ)⁻¹)) / ((N / d).factorial : ℚ)
      else 0 := by
  obtain ⟨hsmall, hstep⟩ := divPos_exp_recurrence hd 1
  simp only [map_one, one_mul] at hsmall hstep
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k (by omega)]
    induction k with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_subst_exp (constantCoeff_cycleGenSeries _)]
    | succ k ih =>
      have hrec := hstep (d * k)
      rw [show d * k + d = d * (k + 1) by ring, ih] at hrec
      have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
      have hdk_ne : ((d * (k + 1) : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (show d * (k + 1) ≠ 0 by positivity)
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      apply mul_left_cancel₀ hdk_ne
      rw [hrec]; push_cast; field_simp [hd_ne, hk1_ne]
  · induction N using Nat.strong_induction_on with
    | ind n ihn =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact (hdvd (dvd_zero d)).elim
      · by_cases hnd : n < d
        · exact hsmall n (by omega) hnd
        · have hnot_m : ¬ d ∣ n - d := fun hm ↦ hdvd (by
            rw [show n = (n - d) + d by omega]; exact dvd_add hm (dvd_refl d))
          have hrec := hstep (n - d)
          rw [show n - d + d = n by omega, ihn (n - d) (by omega) hnot_m, mul_zero] at hrec
          exact (mul_eq_zero.mp hrec).resolve_left (Nat.cast_ne_zero.mpr hn0)

/-- Exact coefficient formula for $\exp(-F_{\mathcal{D}}(X))$ for any $d \ge 1$. -/
theorem coeff_exp_neg_cycleGenSeries_divPos {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (-cycleGenSeries (divPos d))) =
      if N = 0 then 1
      else if d ∣ N then
        -((d : ℚ)⁻¹ / ((N / d).factorial : ℚ)) *
          ∏ r ∈ Finset.Ico 1 (N / d), ((r : ℚ) - (d : ℚ)⁻¹)
      else 0 := by
  obtain ⟨hsmall, hstep⟩ := divPos_exp_recurrence hd (-1)
  simp only [map_neg, map_one, neg_mul, one_mul] at hsmall hstep
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  split_ifs with hN0 hdvd
  · subst hN0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_subst_exp (by simp)]
  · obtain ⟨k, rfl⟩ := hdvd
    rcases k with _ | m
    · simp at hN0
    · rw [Nat.mul_div_cancel_left (m + 1) (by omega)]
      clear hN0
      induction m with
      | zero =>
        have hrec := hstep 0
        simp only [zero_add, Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.constantCoeff_subst_exp (by simp :
            PowerSeries.constantCoeff (-cycleGenSeries (divPos d)) = 0),
          mul_one, Finset.Ico_self, Finset.prod_empty, Nat.factorial_one, Nat.cast_one, div_one]
          at hrec ⊢
        apply mul_left_cancel₀ hd_ne; rw [hrec]; field_simp [hd_ne]
      | succ m ih =>
        have hrec := hstep (d * (m + 1))
        rw [show d * (m + 1) + d = d * (m + 2) by ring, ih] at hrec
        have hm2_ne : ((m : ℚ) + 2) ≠ 0 := by positivity
        have hdm_ne : ((d * (m + 2) : ℕ) : ℚ) ≠ 0 := by
          exact_mod_cast (show d * (m + 2) ≠ 0 by positivity)
        rw [show m + 1 + 1 = (m + 1) + 1 from rfl,
          Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.factorial_succ (m + 1)]
        apply mul_left_cancel₀ hdm_ne
        rw [show d * ((m + 1) + 1) = d * (m + 2) by ring, hrec]
        push_cast; field_simp [hd_ne, hm2_ne]; ring
  · induction N using Nat.strong_induction_on with
    | ind n ihn =>
      by_cases hnd : n < d
      · exact hsmall n (by omega) hnd
      · have hnot_m : ¬ d ∣ n - d := fun hm ↦ hdvd (by
          rw [show n = (n - d) + d by omega]; exact dvd_add hm (dvd_refl d))
        have hm0 : n - d ≠ 0 := fun h0 ↦ hnot_m (h0 ▸ dvd_zero d)
        have hrec := hstep (n - d)
        rw [show n - d + d = n by omega, ihn (n - d) (by omega) hm0 hnot_m, mul_zero] at hrec
        exact (mul_eq_zero.mp hrec).resolve_left (Nat.cast_ne_zero.mpr hN0)

/-- Closed-form probability $p_N(\mathcal{D}) = \frac{1}{(N/d)!} \prod_{r=0}^{N/d-1} (r + 1/d)$
when $d > 1$ divides $N$. -/
theorem permProb_divPos_of_dvd {d N : ℕ} (hd : 1 < d) (hN : d ∣ N) :
    permProb N (divPos d) =
      (1 / ((N / d).factorial : ℚ)) *
        ∏ r ∈ Finset.range (N / d), ((r : ℚ) + 1 / (d : ℚ)) := by
  rw [permProb_eq_coeff_exp, coeff_exp_cycleGenSeries_divPos (Nat.le_of_lt hd), ite_eq_left hN]
  simp [div_eq_mul_inv, mul_comm]

/-- Vanishing probability $p_N(\mathcal{D}) = 0$ when $d \nmid N$. -/
theorem permProb_divPos_of_not_dvd {d N : ℕ} (hN : ¬ d ∣ N) :
    permProb N (divPos d) = 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero 0)
    have hempty : aPermFinset N (divPos 0) = ∅ := by
      ext σ; simp only [mem_aPermFinset_iff, isAPerm_iff, mem_divPos_iff, zero_dvd_iff,
        Finset.notMem_empty, iff_false, not_forall]
      have hne : σ.partition.parts ≠ 0 := fun hemp ↦ hN0 (by
        have hsum := σ.partition.parts_sum
        rw [hemp, Multiset.sum_zero, Fintype.card_fin] at hsum; exact hsum.symm)
      obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
      exact ⟨r, hr, fun h ↦ by omega⟩
    simp [permProb_def, permCount_def, hempty]
  · rw [permProb_eq_coeff_exp, coeff_exp_cycleGenSeries_divPos (Nat.one_le_iff_ne_zero.mpr hd0),
      ite_eq_right hN]

private lemma prod_add_half_div_factorial (m : ℕ) :
    (∏ r ∈ Finset.range m, ((r : ℚ) + (2 : ℚ)⁻¹)) / (m.factorial : ℚ) =
      (2 : ℚ) ^ (-(2 * m : ℕ) : ℤ) * ((2 * m).choose m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcb : ((m + 1 : ℕ) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) =
        2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ m)
      simpa [Nat.centralBinom, mul_assoc] using h
    have hzpow : (2 : ℚ) ^ (-(2 * (m + 1) : ℕ) : ℤ) =
        (1 / 4 : ℚ) * (2 : ℚ) ^ (-(2 * m : ℕ) : ℤ) := by
      rw [show (-(2 * (m + 1) : ℕ) : ℤ) = -2 + (-(2 * m : ℕ) : ℤ) by omega,
        zpow_add₀ (by norm_num)]
      norm_num
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm (∏ _ ∈ _, _),
      mul_div_mul_comm, ih, hzpow]
    apply mul_left_cancel₀ hm1_ne
    calc
      ((m + 1 : ℕ) : ℚ) * (((m : ℚ) + 2⁻¹) / ((m + 1 : ℕ) : ℚ) *
          ((2 : ℚ) ^ (-(2 * m : ℕ) : ℤ) * ((2 * m).choose m : ℚ))) =
        ((m : ℚ) + 2⁻¹) * ((2 : ℚ) ^ (-(2 * m : ℕ) : ℤ) * ((2 * m).choose m : ℚ)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hm1_ne]
      _ = (1 / 4 : ℚ) * (2 : ℚ) ^ (-(2 * m : ℕ) : ℤ) *
          (2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ)) := by ring
      _ = ((m + 1 : ℕ) : ℚ) * ((1 / 4 : ℚ) * (2 : ℚ) ^ (-(2 * m : ℕ) : ℤ) *
          ((2 * (m + 1)).choose (m + 1) : ℚ)) := by rw [← hcb]; ring

/-- Exact coefficient formula for $\exp(F_{\mathcal{E}}(X))$. -/
theorem coeff_exp_cycleGenSeries_evenPos (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (cycleGenSeries evenPos)) =
      if Even N then (2 : ℚ) ^ (-(N : ℤ)) * (N.choose (N / 2) : ℚ) else 0 := by
  rw [← divPos_two, coeff_exp_cycleGenSeries_divPos (by decide)]
  by_cases hN : Even N
  · have hdvd : 2 ∣ N := even_iff_two_dvd.mp hN
    rw [ite_eq_left hdvd, ite_eq_left hN]
    obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m (by decide), Nat.cast_ofNat, prod_add_half_div_factorial m]
  · rw [ite_eq_right (fun hdvd ↦ hN (even_iff_two_dvd.mpr hdvd)), ite_eq_right hN]

/-- Closed-form probability $p_N(\mathcal{E}) = 2^{-N} \binom{N}{N/2}$ for even $N$. -/
theorem permProb_evenPos_of_even {N : ℕ} (hN : Even N) :
    permProb N evenPos = (2 : ℚ) ^ (-(N : ℤ)) * (N.choose (N / 2) : ℚ) := by
  rw [permProb_eq_coeff_exp, coeff_exp_cycleGenSeries_evenPos, ite_eq_left hN]

/-- Vanishing probability $p_N(\mathcal{E}) = 0$ for odd $N$. -/
theorem permProb_evenPos_of_odd {N : ℕ} (hN : Odd N) :
    permProb N evenPos = 0 := by
  rw [permProb_eq_coeff_exp, coeff_exp_cycleGenSeries_evenPos,
    ite_eq_right (Nat.not_even_iff_odd.mpr hN)]

private lemma prod_sub_half_div_factorial_succ (m : ℕ) :
    -((2 : ℚ)⁻¹ / ((m + 1).factorial : ℚ)) * ∏ r ∈ Finset.Ico 1 (m + 1), ((r : ℚ) - (2 : ℚ)⁻¹) =
      -((2 : ℚ) ^ (-(2 * m + 1 : ℤ)) * ((2 * m).choose m : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
  have hprod : ∏ r ∈ Finset.Ico 1 (m + 1), ((r : ℚ) - (2 : ℚ)⁻¹) =
      ∏ j ∈ Finset.range m, ((j : ℚ) + (2 : ℚ)⁻¹) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), Finset.prod_range_succ, ih]
      push_cast; ring
  have hzpow : (2 : ℚ) ^ (-(2 * m + 1 : ℤ)) =
      (2 : ℚ)⁻¹ * (2 : ℚ) ^ (-(2 * m : ℕ) : ℤ) := by
    rw [show (-(2 * m + 1 : ℤ)) = -1 + (-(2 * m : ℕ) : ℤ) by omega, zpow_add₀ (by norm_num)]
    norm_num
  rw [hprod, Nat.factorial_succ, Nat.cast_mul, neg_mul, neg_inj]
  calc (2 : ℚ)⁻¹ / (((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ)) * ∏ j ∈ range m, ((j : ℚ) + 2⁻¹)
      = (2 : ℚ)⁻¹ * ((∏ j ∈ range m, ((j : ℚ) + 2⁻¹)) / (m.factorial : ℚ)) /
          ((m + 1 : ℕ) : ℚ) := by ring
    _ = (2 : ℚ) ^ (-(2 * m + 1 : ℤ)) * ((2 * m).choose m : ℚ) / ((m + 1 : ℕ) : ℚ) := by
      rw [prod_add_half_div_factorial m, hzpow]; ring

/-- Exact central-binomial coefficient formula for $\exp(-F_{\mathcal{E}}(X)) = (1 - X^2)^{1/2}$. -/
theorem coeff_exp_neg_cycleGenSeries_evenPos (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (-cycleGenSeries evenPos)) =
      if N = 0 then 1
      else if Even N then
        -((2 : ℚ) ^ (-(N : ℤ) + 1) * ((N - 2).choose ((N - 2) / 2) : ℚ) / ((N / 2 : ℕ) : ℚ))
      else 0 := by
  rw [← divPos_two, coeff_exp_neg_cycleGenSeries_divPos (by decide)]
  split_ifs with hN0 hdvd hE hE2
  · rfl
  · obtain ⟨k, rfl⟩ := hdvd
    rcases k with _ | m
    · simp at hN0
    · rw [Nat.mul_div_cancel_left (m + 1) (by decide), Nat.cast_ofNat,
        prod_sub_half_div_factorial_succ m,
        show 2 * (m + 1) - 2 = 2 * m by omega, show (2 * m) / 2 = m by omega,
        show -(2 * m + 1 : ℤ) = -((2 * (m + 1) : ℕ) : ℤ) + 1 by omega]
  · exact (hE (even_iff_two_dvd.mpr hdvd)).elim
  · exact (hdvd (even_iff_two_dvd.mp hE2)).elim
  · rfl

/-- Power-series factorization $\exp(F_{\mathcal{O}}(X)) = (1 + X) \exp(F_{\mathcal{E}}(X))$. -/
theorem exp_cycleGenSeries_oddPos_eq :
    (PowerSeries.exp ℚ).subst (cycleGenSeries oddPos) =
      (1 + PowerSeries.X) * (PowerSeries.exp ℚ).subst (cycleGenSeries evenPos) := by
  have hlog_add : PowerSeries.log ℚ + cycleGenSeries evenPos = cycleGenSeries oddPos := by
    ext r; rw [map_add, PowerSeries.coeff_log, coeff_cycleGenSeries_ite, coeff_cycleGenSeries_ite]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      rw [ite_eq_right hr0]
      rcases Nat.even_or_odd r with hE | hO
      · simp [hr1, hE, Nat.not_odd_iff_even.mpr hE, Odd.neg_one_pow hE.add_one, div_eq_mul_inv]
      · simp [hr1, hO, Nat.not_even_iff_odd.mpr hO, Even.neg_one_pow (hO.add_odd odd_one),
          div_eq_mul_inv]
  rw [← hlog_add, subst_exp_add PowerSeries.constantCoeff_log (constantCoeff_cycleGenSeries _),
    PowerSeries.subst_exp_log ℚ]

/-- Power-series factorization $\exp(-F_{\mathcal{O}}(X)) = (1 - X) \exp(F_{\mathcal{E}}(X))$. -/
theorem exp_neg_cycleGenSeries_oddPos_eq :
    (PowerSeries.exp ℚ).subst (-cycleGenSeries oddPos) =
      (1 - PowerSeries.X) * (PowerSeries.exp ℚ).subst (cycleGenSeries evenPos) := by
  have h := one_sub_X_mul_exp_cycleGenSeries_posCompl oddPos
  rwa [posCompl_oddPos, eq_comm] at h

/-- Exact coefficient formula for $\exp(F_{\mathcal{O}}(X))$. -/
theorem coeff_exp_cycleGenSeries_oddPos (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (cycleGenSeries oddPos)) =
      if Even N then (2 : ℚ) ^ (-(N : ℤ)) * (N.choose (N / 2) : ℚ)
      else (2 : ℚ) ^ (-(N : ℤ) + 1) * ((N - 1).choose ((N - 1) / 2) : ℚ) := by
  rw [exp_cycleGenSeries_oddPos_eq]
  rcases N with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_subst_exp (constantCoeff_cycleGenSeries _)]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, coeff_exp_cycleGenSeries_evenPos,
      coeff_exp_cycleGenSeries_evenPos]
    by_cases hE : Even (m + 1)
    · simp [hE, show ¬ Even m from fun hm ↦ (Nat.not_odd_iff_even.mpr hE) hm.add_one]
    · have hEm : Even m := (Nat.even_or_odd m).resolve_right fun hm ↦ hE (hm.add_odd odd_one)
      simp only [ite_eq_right hE, ite_eq_left hEm, zero_add, Nat.add_sub_cancel]
      congr 2; push_cast; ring

/-- Exact coefficient formula for $\exp(-F_{\mathcal{O}}(X))$. -/
theorem coeff_exp_neg_cycleGenSeries_oddPos (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst (-cycleGenSeries oddPos)) =
      if Even N then (2 : ℚ) ^ (-(N : ℤ)) * (N.choose (N / 2) : ℚ)
      else -((2 : ℚ) ^ (-(N : ℤ) + 1) * ((N - 1).choose ((N - 1) / 2) : ℚ)) := by
  rw [exp_neg_cycleGenSeries_oddPos_eq]
  rcases N with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_subst_exp (constantCoeff_cycleGenSeries _)]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_exp_cycleGenSeries_evenPos,
      coeff_exp_cycleGenSeries_evenPos]
    by_cases hE : Even (m + 1)
    · simp [hE, show ¬ Even m from fun hm ↦ (Nat.not_odd_iff_even.mpr hE) hm.add_one]
    · have hEm : Even m := (Nat.even_or_odd m).resolve_right fun hm ↦ hE (hm.add_odd odd_one)
      simp only [ite_eq_right hE, ite_eq_left hEm, zero_sub, Nat.add_sub_cancel]
      congr 3; push_cast; ring

/-- Closed-form probability $p_N(\mathcal{O}) = 2^{-N} \binom{N}{N/2}$ for even $N$. -/
theorem permProb_oddPos_of_even {N : ℕ} (hN : Even N) :
    permProb N oddPos = (2 : ℚ) ^ (-(N : ℤ)) * (N.choose (N / 2) : ℚ) := by
  rw [permProb_eq_coeff_exp, coeff_exp_cycleGenSeries_oddPos, ite_eq_left hN]

/-- Closed-form probability $p_N(\mathcal{O}) = 2^{-N+1} \binom{N-1}{(N-1)/2}$ for odd $N$. -/
theorem permProb_oddPos_of_odd {N : ℕ} (hN : Odd N) :
    permProb N oddPos = (2 : ℚ) ^ (-(N : ℤ) + 1) * ((N - 1).choose ((N - 1) / 2) : ℚ) := by
  rw [permProb_eq_coeff_exp, coeff_exp_cycleGenSeries_oddPos,
    ite_eq_right (Nat.not_even_iff_odd.mpr hN)]

/-- Closed-form probability $p_\ell(\{2, 3, \dots\}^c) = 1 / \ell!$ for permutations whose cycles
all have length $1$. -/
theorem permProb_posCompl_derangementSet (ℓ : ℕ) :
    permProb ℓ (posCompl derangementSet) = 1 / (ℓ.factorial : ℚ) := by
  have hX : cycleGenSeries ({1} : Set ℕ) = PowerSeries.X := by
    ext r; rw [coeff_cycleGenSeries_ite, PowerSeries.coeff_X]
    rcases eq_or_ne r 1 with rfl | hr
    · simp
    · simp [hr]
  rw [permProb_eq_coeff_exp, posCompl_derangementSet, hX, PowerSeries.X_subst,
    PowerSeries.coeff_exp]
  simp

/-- Inclusion-exclusion sum $p_k(\{2, 3, \dots\}) = \sum_{\mu=0}^k (-1)^\mu / \mu!$ for the
derangement probability on $\{1, \dots, k\}$. -/
theorem permProb_derangementSet (k : ℕ) :
    permProb k derangementSet = ∑ μ ∈ Finset.range (k + 1), (-1 : ℚ) ^ μ / (μ.factorial : ℚ) := by
  rw [permProb_eq_sum_boundedMultFinset, posCompl_derangementSet]
  symm
  refine Finset.sum_nbij' (fun m ↦ Finsupp.single 1 m) (fun f ↦ f 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [mem_boundedMultFinset_iff]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hr)]; simp
    · by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [Finsupp.support_single 1 hm0]; simp [hmk]
  · intro f hf
    rw [mem_boundedMultFinset_iff] at hf; rw [Finset.mem_range]
    by_cases hf1 : 1 ∈ f.support
    · have hle : 1 * f 1 ≤ k :=
        (Finset.single_le_sum (fun s _ ↦ Nat.zero_le (s * f s)) hf1).trans hf.2
      omega
    · rw [Finsupp.notMem_support_iff.mp hf1]; exact Nat.succ_pos k
  · intro m _; simp
  · intro f hf
    rw [mem_boundedMultFinset_iff] at hf; ext r
    by_cases hr1 : r = 1
    · subst hr1; simp
    · rw [Finsupp.single_eq_of_ne hr1]
      by_contra hne
      exact hr1 (hf.1 (Finsupp.mem_support_iff.mpr (Ne.symm hne))).1
  · intro m _
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Finsupp.support_single 1 hm0, Finset.prod_singleton, Finsupp.single_eq_same]; simp

/-! ### 4. Small-$N$ sanity benchmarks ($N = 3, 4$) -/

private lemma permCount_eq_of_permProb {N : ℕ} {A : Set ℕ} {c : ℕ}
    (h : permProb N A = (c : ℚ) / (N.factorial : ℚ)) : permCount N A = c := by
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  rw [permProb_def, div_left_inj₀ hfac] at h
  exact_mod_cast h

/-- Sanity checks at $N = 3$ and $N = 4$ for `evenPos`, `oddPos`, and `derangementSet`. -/
theorem small_degree_perm_benchmarks :
    permProb 3 evenPos = 0 ∧ permCount 3 evenPos = 0 ∧
    permProb 4 evenPos = 3 / 8 ∧ permCount 4 evenPos = 9 ∧
    permProb 3 oddPos = 1 / 2 ∧ permCount 3 oddPos = 3 ∧
    permProb 4 oddPos = 3 / 8 ∧ permCount 4 oddPos = 9 ∧
    permProb 3 derangementSet = 1 / 3 ∧ permCount 3 derangementSet = 2 ∧
    permProb 4 derangementSet = 3 / 8 ∧ permCount 4 derangementSet = 9 := by
  have hp3e : permProb 3 evenPos = 0 := permProb_evenPos_of_odd (by decide)
  have hc3e : permCount 3 evenPos = 0 := permCount_eq_of_permProb (by simp [hp3e])
  have hp4e : permProb 4 evenPos = 3 / 8 := by
    rw [permProb_evenPos_of_even (by decide)]; norm_num [Nat.choose]
  have hc4e : permCount 4 evenPos = 9 :=
    permCount_eq_of_permProb (by rw [hp4e]; norm_num [Nat.factorial])
  have hp3o : permProb 3 oddPos = 1 / 2 := by
    rw [permProb_oddPos_of_odd (by decide)]; norm_num [Nat.choose]
  have hc3o : permCount 3 oddPos = 3 :=
    permCount_eq_of_permProb (by rw [hp3o]; norm_num [Nat.factorial])
  have hp4o : permProb 4 oddPos = 3 / 8 := by
    rw [permProb_oddPos_of_even (by decide)]; norm_num [Nat.choose]
  have hc4o : permCount 4 oddPos = 9 :=
    permCount_eq_of_permProb (by rw [hp4o]; norm_num [Nat.factorial])
  have hp3d : permProb 3 derangementSet = 1 / 3 := by
    rw [permProb_derangementSet]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hc3d : permCount 3 derangementSet = 2 :=
    permCount_eq_of_permProb (by rw [hp3d]; norm_num [Nat.factorial])
  have hp4d : permProb 4 derangementSet = 3 / 8 := by
    rw [permProb_derangementSet]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hc4d : permCount 4 derangementSet = 9 :=
    permCount_eq_of_permProb (by rw [hp4d]; norm_num [Nat.factorial])
  exact ⟨hp3e, hc3e, hp4e, hc4e, hp3o, hc3o, hp4o, hc4o, hp3d, hc3d, hp4d, hc4d⟩

end Papers.arxiv_2407_10024

end
