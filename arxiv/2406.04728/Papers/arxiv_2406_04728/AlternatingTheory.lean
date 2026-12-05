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

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.MeasureTheory.SetAlgebra.Alternating
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Alternating Set Functions, Coverage Equivalence, and Weak-Strong Hierarchy

This module formalizes Sections 4.1 (`\label{sec:kalternating}`) and 4.2
(`\label{sec:weaklykalternating}`) of *Monotonic Decompositions of Submodular Set Functions*
(`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»`, stated on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

1. **Basic properties of $k$-alternating set functions**: base-disjoint nonempty-increment
   characterizations, $\mathbb{R}$-linearity and the diminishing-returns recurrence for
   `MeasureTheory.alternatingSum`, iterated forward finite differences `iteratedFwdDiff` and
   evaluation of `alternatingSum` on cardinality-dependent set functions, downward monotonicity in
   $k$, and $1$- and $2$-alternating characterizations.
2. **Extremal rays, coverage functions, and partition-matroid cones**: normalized extremal elements
   `IsNormalizedExtremalInfAlt` of the finite $\infty$-alternating cone, linear independence and
   unique nonnegative expansion in principal hit indicators, equivalence with finite coverage
   functions `IsCoverageFunction`, equivalence with the conic hull of rank functions of
   unit-capacity partition matroids `IsUnitPartitionMatroid`, and the infinite-domain nonprincipal
   ultrafilter remark (`exists_isNormalizedExtremalInfAlt_nat_not_hitIndicator`).
3. **Hit-indicator alternating sums and truncated sums**: exact alternating-sum evaluation for
   `MeasureTheory.hitIndicator`, vanishing-tail characterization for nonnegative hit-indicator
   combinations, and sharp bounds for `sumHitIndicatorLe`.
4. **Weakly $k$-alternating set functions and hierarchy separation**: equivalence between
   $k$-alternating and simultaneous weak $\ell$-alternating for $1 \le \ell \le k$ via Venn-atom
   peeling, weak characterization of `MeasureTheory.IsInfAlternatingOn`, and explicit separation of
   $\ell$-alternating from $(\ell + 1)$-alternating for every $\ell \ge 1$.

## Main declarations

- `Papers.«arxiv-2406.04728».isKAlternatingOn_iff_disjoint_iUnion`,
  `Papers.«arxiv-2406.04728».isKAlternatingOn_iff_disjoint_iUnion_nonempty`,
  `Papers.«arxiv-2406.04728».alternatingSumLinearMap`,
  `Papers.«arxiv-2406.04728».alternatingSum_diminishing`,
  `Papers.«arxiv-2406.04728».iteratedFwdDiff`,
  `Papers.«arxiv-2406.04728».alternatingSum_ncard_singleton_eq_iteratedFwdDiff`,
  `Papers.«arxiv-2406.04728».isKAlternatingOn_of_le_of_ge_one`,
  `Papers.«arxiv-2406.04728».isKAlternatingOn_one_iff_monotoneOn`,
  `Papers.«arxiv-2406.04728».isKAlternatingOn_two_iff_monotoneOn_and_isSubmodularOn`.
- `Papers.«arxiv-2406.04728».IsNormalizedExtremalInfAlt`,
  `Papers.«arxiv-2406.04728».setOf_isNormalizedExtremalInfAlt_eq`,
  `Papers.«arxiv-2406.04728».exists_isNormalizedExtremalInfAlt_nat_not_hitIndicator`,
  `Papers.«arxiv-2406.04728».linearIndependent_hitIndicator`,
  `Papers.«arxiv-2406.04728».existsUnique_nonneg_sum_hitIndicator`,
  `Papers.«arxiv-2406.04728».coverageFn`, `Papers.«arxiv-2406.04728».IsCoverageFunction`,
  `Papers.«arxiv-2406.04728».isInfAlternatingOn_univ_iff_isCoverageFunction`,
  `Papers.«arxiv-2406.04728».IsUnitPartitionMatroid`,
  `Papers.«arxiv-2406.04728».hitIndicator_eq_partitionMatroid_rk`,
  `Papers.«arxiv-2406.04728».isInfAlternatingOn_univ_iff_mem_unitPartitionMatroid_cone`.
- `Papers.«arxiv-2406.04728».alternatingSum_hitIndicator_on_setAlgebra`,
  `Papers.«arxiv-2406.04728».forall_alternatingSum_eq_zero_iff_eq_zero_of_card_ge`,
  `Papers.«arxiv-2406.04728».sumHitIndicatorLe`,
  `Papers.«arxiv-2406.04728».alternatingSum_sumHitIndicatorLe_eq_zero_of_lt`,
  `Papers.«arxiv-2406.04728».alternatingSum_sumHitIndicatorLe_le_neg_one`,
  `Papers.«arxiv-2406.04728».alternatingSum_sumHitIndicatorLe_eq_zero_iff`,
  `Papers.«arxiv-2406.04728».alternatingSum_sumHitIndicatorLe_nonpos`.
- `Papers.«arxiv-2406.04728».isKAlternatingOn_iff_forall_Icc_isWeaklyKAlternatingOn`,
  `Papers.«arxiv-2406.04728».isInfAlternatingOn_iff_forall_ge_one_isWeaklyKAlternatingOn`,
  `Papers.«arxiv-2406.04728».exists_isKAlternatingOn_not_succ_of_lt_card`,
  `Papers.«arxiv-2406.04728».exists_isKAlternatingOn_not_succ`.

## Source correspondence

Corresponds to Sections 4.1 (`\label{sec:kalternating}`, `\label{lem:nonempty}`,
`\label{eq:diminishing}`, `\label{rem:discrete derivative}`, `\label{lem:alternating monotonicity}`,
`\label{lem:12-alternating}`, `\label{prop:extremal}`, `\label{rem:extremal_unique}`,
`\label{lem:extremal 1}`, `\label{lem:k_0}`, `\label{lem:extremal 2}`) and 4.2
(`\label{sec:weaklykalternating}`, `\label{lem:weak_strong_alternating_connection}`) of
`decomposition.tex` (`arXiv:2406.04728`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset
open scoped Function

universe u

/-! ### 1. Alternating Sums, Discrete Derivatives, and Basic Characterizations -/

section BasicAlternating

variable {J : Type*}

private lemma alternatingSum_eq_zero_of_empty_coord {k : ℕ} (φ : Set J → ℝ) (A₀ : Set J)
    {A : Fin k → Set J} {j : Fin k} (hj : A j = ∅) : alternatingSum φ A₀ A = 0 := by
  classical
  rw [alternatingSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun K : Finset (Fin k) ↦ j ∉ K)]
  have hcancel :
      ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin k) ↦ ¬ j ∉ K),
        (-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i) =
      - ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin k) ↦ j ∉ K),
        (-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i) := by
    rw [← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun K _ ↦ insert j K) (fun _ _ ↦ by simp)
      (fun K₁ hK₁ K₂ hK₂ heq ↦ ?_) (fun K hK ↦ ?_) (fun K hK ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK₁ hK₂
      ext i
      by_cases hij : i = j
      · subst hij; simp [hK₁, hK₂]
      · simpa [hij] using (show i ∈ insert j K₁ ↔ i ∈ insert j K₂ by rw [heq])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hK
      exact ⟨K.erase j, by simp, Finset.insert_erase hK⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      have hunion : (⋃ i ∈ insert j K, A i) = ⋃ i ∈ K, A i := by
        rw [Finset.set_biUnion_insert, hj, Set.empty_union]
      rw [Finset.card_insert_of_notMem hK, pow_succ, hunion]; ring
  rw [hcancel, add_neg_cancel]

/-- On a set algebra `ℬ`, $k$-alternatingness is equivalent to checking `alternatingSum φ A₀ A ≤ 0`
when `A₀` is disjoint from `⋃ i, A i` (proved by replacing each `A i` with `A i \ A₀`). -/
theorem isKAlternatingOn_iff_disjoint_iUnion {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (k : ℕ) (φ : Set J → ℝ) :
    IsKAlternatingOn ℬ k φ ↔
      φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
        Disjoint A₀ (⋃ i, A i) → alternatingSum φ A₀ A ≤ 0 := by
  rw [isKAlternatingOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h _ hA₀ A hA _ ↦ h hA₀ A hA, fun h A₀ hA₀ A hA ↦ ?_⟩
  rw [← alternatingSum_sdiff_base φ A₀ A]
  exact h hA₀ (fun i ↦ A i \ A₀) (fun i ↦ hℬ.sdiff_mem (hA i) hA₀)
    (Set.disjoint_iUnion_right.mpr fun _ ↦ Set.disjoint_sdiff_right)

/-- On a set algebra `ℬ`, $k$-alternatingness is equivalent to checking `alternatingSum φ A₀ A ≤ 0`
when `A₀` is disjoint from `⋃ i, A i` and every increment `A i` is nonempty, via base
disjointification `A i \ A₀` and pairwise empty-set cancellation. -/
theorem isKAlternatingOn_iff_disjoint_iUnion_nonempty {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (k : ℕ) (φ : Set J → ℝ) :
    IsKAlternatingOn ℬ k φ ↔
      φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
        Disjoint A₀ (⋃ i, A i) → (∀ i, (A i).Nonempty) → alternatingSum φ A₀ A ≤ 0 := by
  rw [isKAlternatingOn_iff_disjoint_iUnion hℬ k φ]
  refine and_congr_right fun _ ↦
    ⟨fun h _ hA₀ A hA hdj _ ↦ h hA₀ A hA hdj, fun h A₀ hA₀ A hA hdj ↦ ?_⟩
  by_cases hne : ∀ i, (A i).Nonempty
  · exact h hA₀ A hA hdj hne
  · push Not at hne; obtain ⟨j, hj⟩ := hne
    rw [alternatingSum_eq_zero_of_empty_coord φ A₀ hj]

/-- Evaluation of `MeasureTheory.alternatingSum` at fixed sets `(A₀, A)` bundled as an
`ℝ`-linear functional `(Set J → ℝ) →ₗ[ℝ] ℝ`. -/
noncomputable def alternatingSumLinearMap {k : ℕ} (A₀ : Set J) (A : Fin k → Set J) :
    (Set J → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := alternatingSum φ A₀ A
  map_add' φ ψ := alternatingSum_add φ ψ A₀ A
  map_smul' c φ := by simp [alternatingSum_smul]

/-- Definitional characterization of `alternatingSumLinearMap`. -/
theorem alternatingSumLinearMap_def {k : ℕ} (A₀ : Set J) (A : Fin k → Set J) (φ : Set J → ℝ) :
    alternatingSumLinearMap A₀ A φ = alternatingSum φ A₀ A := by rfl

@[simp, grind =]
theorem alternatingSumLinearMap_apply {k : ℕ} (A₀ : Set J) (A : Fin k → Set J) (φ : Set J → ℝ) :
    alternatingSumLinearMap A₀ A φ = alternatingSum φ A₀ A := by rfl

/-- Diminishing-returns recurrence expressing a $(k + 1)$-alternating sum as the difference of two
$k$-alternating sums at `A₀` and `A₀ ∪ A (Fin.last k)`. -/
theorem alternatingSum_diminishing {k : ℕ} (φ : Set J → ℝ) (A₀ : Set J)
    (A : Fin (k + 1) → Set J) :
    alternatingSum φ A₀ A = alternatingSum φ A₀ (A ∘ Fin.castSucc) -
      alternatingSum φ (A₀ ∪ A (Fin.last k)) (A ∘ Fin.castSucc) :=
  alternatingSum_succ φ A₀ A

/-- Iterated forward finite difference $\Delta^k g$ of a sequence `g : ℕ → ℝ`, defined recursively
by $\Delta^0 g(n) = g(n)$ and $\Delta^{k + 1} g(n) = \Delta^k g(n + 1) - \Delta^k g(n)$. -/
def iteratedFwdDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, g, n => g n
  | k + 1, g, n => iteratedFwdDiff k g (n + 1) - iteratedFwdDiff k g n

/-- Definitional unfolding of `iteratedFwdDiff` at `0` and `k + 1`. -/
theorem iteratedFwdDiff_def (g : ℕ → ℝ) (n : ℕ) :
    iteratedFwdDiff 0 g n = g n ∧
      ∀ k : ℕ, iteratedFwdDiff (k + 1) g n = iteratedFwdDiff k g (n + 1) - iteratedFwdDiff k g n :=
  ⟨by rfl, fun _ ↦ by rfl⟩

@[simp, grind =]
theorem iteratedFwdDiff_zero (g : ℕ → ℝ) (n : ℕ) : iteratedFwdDiff 0 g n = g n := by
  rfl

@[simp, grind =] theorem iteratedFwdDiff_succ (k : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    iteratedFwdDiff (k + 1) g n = iteratedFwdDiff k g (n + 1) - iteratedFwdDiff k g n := by rfl

/-- First forward finite difference $\Delta^1 g(n) = g(n + 1) - g(n)$. -/
theorem iteratedFwdDiff_one (g : ℕ → ℝ) (n : ℕ) : iteratedFwdDiff 1 g n = g (n + 1) - g n := by rfl

/-- On a finite ground set `J`, if `φ X = g X.ncard` depends only on cardinality, `A₀.ncard = n`,
and `a : Fin k ↪ J` enumerates `k` distinct elements outside `A₀`, then
`alternatingSum φ A₀ (fun i ↦ {a i}) = (-1 : ℝ) ^ k * iteratedFwdDiff k g n`. -/
theorem alternatingSum_ncard_singleton_eq_iteratedFwdDiff [Finite J] {g : ℕ → ℝ}
    {φ : Set J → ℝ} (hφ : ∀ X : Set J, φ X = g X.ncard) {k n : ℕ} :
    ∀ {A₀ : Set J}, A₀.ncard = n → ∀ (a : Fin k ↪ J), (∀ i, a i ∉ A₀) →
      alternatingSum φ A₀ (fun i ↦ {a i}) = (-1 : ℝ) ^ k * iteratedFwdDiff k g n := by
  induction k generalizing n with
  | zero =>
    intro A₀ hA₀ _ _; rw [alternatingSum_zero, hφ A₀, hA₀, pow_zero, one_mul, iteratedFwdDiff_zero]
  | succ k ih =>
    intro A₀ hA₀ a ha
    let a' : Fin k ↪ J :=
      ⟨fun i ↦ a (Fin.castSucc i), fun i j hij ↦ Fin.castSucc_injective k (a.injective hij)⟩
    have hcomp : ((fun i : Fin (k + 1) ↦ ({a i} : Set J)) ∘ Fin.castSucc) =
        fun i : Fin k ↦ ({a' i} : Set J) := rfl
    have hcard_ins : (A₀ ∪ {a (Fin.last k)}).ncard = n + 1 := by
      rw [Set.union_singleton, Set.ncard_insert_of_notMem (ha (Fin.last k)) A₀.toFinite, hA₀]
    have ha'_not : ∀ i : Fin k, a' i ∉ A₀ ∪ {a (Fin.last k)} := fun i hmem ↦
      hmem.elim (ha (Fin.castSucc i)) fun hlast ↦
        Fin.castSucc_ne_last i (a.injective (Set.mem_singleton_iff.mp hlast))
    rw [alternatingSum_diminishing, hcomp, ih hA₀ a' (fun i ↦ ha (Fin.castSucc i)),
      ih hcard_ins a' ha'_not, iteratedFwdDiff_succ, pow_succ]
    ring

/-- Downward monotonicity of $k$-alternatingness: if `φ` is $k$-alternating on `ℬ` and
`1 ≤ l ≤ k`, then `φ` is $l$-alternating on `ℬ` (proved by duplicating the final increment in the
diminishing-returns recurrence). -/
theorem isKAlternatingOn_of_le_of_ge_one {ℬ : Set (Set J)} {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    {φ : Set J → ℝ} (hφ : IsKAlternatingOn ℬ k φ) : IsKAlternatingOn ℬ l φ := by
  have hstep : ∀ {m : ℕ}, 1 ≤ m → IsKAlternatingOn ℬ (m + 1) φ → IsKAlternatingOn ℬ m φ := by
    intro m hm hsucc; rw [isKAlternatingOn_iff] at hsucc ⊢
    refine ⟨hsucc.1, fun A₀ hA₀ A hA ↦ ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    let B : Fin (d + 2) → Set J := @Fin.snoc (d + 1) (fun _ ↦ Set J) A (A (Fin.last d))
    have hB : ∀ j, B j ∈ ℬ := Fin.lastCases (by simpa [B] using hA (Fin.last d))
      fun i ↦ by simpa [B, @Fin.snoc_castSucc (d + 1) (fun _ ↦ Set J)] using hA i
    have hcast : B ∘ Fin.castSucc = A := by
      ext i; simp [B, @Fin.snoc_castSucc (d + 1) (fun _ ↦ Set J)]
    have hle := hsucc.2 hA₀ B hB
    rw [alternatingSum_diminishing, hcast, show B (Fin.last (d + 1)) = A (Fin.last d) by simp [B],
      alternatingSum_diminishing φ (A₀ ∪ A (Fin.last d)) A, Set.union_assoc, Set.union_self,
      sub_self, sub_zero] at hle
    exact hle
  induction hlk with
  | refl => exact hφ
  | @step m hlm ih => exact ih (hstep (hl.trans hlm) hφ)

/-- On a set algebra `ℬ`, a set function `φ` with `φ ∅ = 0` is $1$-alternating on `ℬ` if and only
if it is increasing on `ℬ`. -/
theorem isKAlternatingOn_one_iff_monotoneOn {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (h0 : φ ∅ = 0) : IsKAlternatingOn ℬ 1 φ ↔ MonotoneOn φ ℬ := by
  rw [isKAlternatingOn_one_iff hℬ φ, and_iff_right h0]

/-- On a set algebra `ℬ`, a set function `φ` with `φ ∅ = 0` is $2$-alternating on `ℬ` if and only
if it is increasing and submodular on `ℬ`. -/
theorem isKAlternatingOn_two_iff_monotoneOn_and_isSubmodularOn {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (h0 : φ ∅ = 0) :
    IsKAlternatingOn ℬ 2 φ ↔ MonotoneOn φ ℬ ∧ IsSubmodularOn ℬ φ := by
  constructor
  · intro h2
    refine ⟨(isKAlternatingOn_one_iff_monotoneOn hℬ h0).mp
      (isKAlternatingOn_of_le_of_ge_one le_rfl (by decide) h2), fun X hX Y hY ↦ ?_⟩
    let A : Fin 2 → Set J := ![X \ Y, Y \ X]
    have hA : ∀ i, A i ∈ ℬ := fun i ↦ by
      fin_cases i <;> [exact hℬ.sdiff_mem hX hY; exact hℬ.sdiff_mem hY hX]
    have hle := h2.alternatingSum_nonpos (hℬ.inter_mem hX hY) hA
    rw [alternatingSum_two, show (X ∩ Y) ∪ A 0 ∪ A 1 = X ∪ Y by ext x; simp [A],
      show (X ∩ Y) ∪ A 0 = X by ext x; simp [A],
      show (X ∩ Y) ∪ A 1 = Y by ext x; simp [A]; tauto] at hle
    linarith
  · rintro ⟨hmono, hsub⟩
    rw [isKAlternatingOn_iff_disjoint_iUnion hℬ 2 φ]
    refine ⟨h0, fun A₀ hA₀ A hA _ ↦ ?_⟩
    have hX := hℬ.union_mem hA₀ (hA 0)
    have hY := hℬ.union_mem hA₀ (hA 1)
    have hcap : A₀ ∪ (A 0 ∩ A 1) = (A₀ ∪ A 0) ∩ (A₀ ∪ A 1) := Set.union_inter_distrib_left _ _ _
    have hle1 := hmono hA₀ (hcap ▸ hℬ.inter_mem hX hY) Set.subset_union_left
    have hle2 := hsub hX hY
    rw [← hcap, show (A₀ ∪ A 0) ∪ (A₀ ∪ A 1) = A₀ ∪ A 0 ∪ A 1 by ext x; simp; tauto] at hle2
    rw [alternatingSum_two]; linarith

end BasicAlternating

/-! ### 2. Extremal Rays, Coverage Functions, and Partition-Matroid Cones -/

section ExtremalCoverageMatroid

private lemma sum_nonempty_finset_eq_erase_empty {J : Type*} [Fintype J] [DecidableEq J]
    (f : Finset J → ℝ) :
    (∑ A : {A : Finset J // A.Nonempty}, f A.1) =
      ∑ B ∈ (Finset.univ : Finset (Finset J)).erase ∅, f B :=
  Finset.sum_bij (fun A _ ↦ A.1)
    (fun A _ ↦ Finset.mem_erase.mpr ⟨A.2.ne_empty, Finset.mem_univ A.1⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun B hB ↦ ⟨⟨B, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- A set function `φ : Set J → ℝ` is a *normalized extremal element* of the convex cone of
$\infty$-alternating functions on `Set.univ` if `φ` is $\infty$-alternating on `Set.univ`,
normalized by `φ Set.univ = 1`, and generates an extreme ray of
`{ψ | IsInfAlternatingOn Set.univ ψ}`. -/
def IsNormalizedExtremalInfAlt {J : Type*} (φ : Set J → ℝ) : Prop :=
  IsInfAlternatingOn Set.univ φ ∧ φ Set.univ = 1 ∧
    ∀ ψ₁ ψ₂ : Set J → ℝ, IsInfAlternatingOn Set.univ ψ₁ → IsInfAlternatingOn Set.univ ψ₂ →
      φ = ψ₁ + ψ₂ → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ψ₁ = c₁ • φ ∧ ψ₂ = c₂ • φ

/-- Definitional unfolding of `IsNormalizedExtremalInfAlt`. -/
theorem isNormalizedExtremalInfAlt_def {J : Type*} (φ : Set J → ℝ) :
    IsNormalizedExtremalInfAlt φ =
      (IsInfAlternatingOn Set.univ φ ∧ φ Set.univ = 1 ∧
        ∀ ψ₁ ψ₂ : Set J → ℝ, IsInfAlternatingOn Set.univ ψ₁ → IsInfAlternatingOn Set.univ ψ₂ →
          φ = ψ₁ + ψ₂ → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ψ₁ = c₁ • φ ∧ ψ₂ = c₂ • φ) := by
  rfl

@[simp, grind =]
theorem isNormalizedExtremalInfAlt_iff {J : Type*} (φ : Set J → ℝ) :
    IsNormalizedExtremalInfAlt φ ↔
      IsInfAlternatingOn Set.univ φ ∧ φ Set.univ = 1 ∧
        ∀ ψ₁ ψ₂ : Set J → ℝ, IsInfAlternatingOn Set.univ ψ₁ → IsInfAlternatingOn Set.univ ψ₂ →
          φ = ψ₁ + ψ₂ → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ψ₁ = c₁ • φ ∧ ψ₂ = c₂ • φ := by
  rfl

/-- Choquet's characterization of normalized extremal $\infty$-alternating set functions over a
finite ground set `J`: `{φ | IsNormalizedExtremalInfAlt φ}` equals
`{hitIndicator A | A ⊆ Set.univ ∧ A.Nonempty}`. -/
theorem setOf_isNormalizedExtremalInfAlt_eq {J : Type*} [Finite J] :
    {φ : Set J → ℝ | IsNormalizedExtremalInfAlt φ} =
      {φ : Set J → ℝ | ∃ A : Set J, A ⊆ Set.univ ∧ A.Nonempty ∧ φ = hitIndicator A} := by
  let _ : Fintype J := Fintype.ofFinite J
  ext φ; simp only [Set.mem_ofPred_eq, isNormalizedExtremalInfAlt_iff]
  refine ⟨fun ⟨hφ, huniv, hext⟩ ↦ ?_, fun ⟨A, _, hAne, hAeq⟩ ↦ ?_⟩
  · obtain ⟨A, hAne, rfl⟩ := (isExtreme_isInfAlternatingOn_univ_iff hφ huniv).mp hext
    exact ⟨A, Set.subset_univ A, hAne, rfl⟩
  · subst hAeq
    have hφ := isInfAlternatingOn_hitIndicator Set.univ A
    have huniv := hitIndicator_univ_of_nonempty hAne
    exact ⟨hφ, huniv, (isExtreme_isInfAlternatingOn_univ_iff hφ huniv).mpr ⟨A, hAne, rfl⟩⟩

/-- **Remark 4.6 (`\label{rem:extremal_unique}`, infinite domains)**: over an infinite ground
set such as `ℕ`, the $\{0, 1\}$-charge attached to a nonprincipal ultrafilter extending
`Filter.cofinite` is a normalized extremal element of the $\infty$-alternating cone that does not
take the form `hitIndicator A` for any `A : Set ℕ`. -/
theorem exists_isNormalizedExtremalInfAlt_nat_not_hitIndicator :
    ∃ φ : Set ℕ → ℝ, IsNormalizedExtremalInfAlt φ ∧ ∀ A : Set ℕ, φ ≠ hitIndicator A := by
  classical
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter ℕ)
  let φ : Set ℕ → ℝ := fun X ↦ if X ∈ U then 1 else 0
  have hU_chg : IsNonnegChargeOn Set.univ φ := by
    refine ⟨⟨by simp [φ, Ultrafilter.empty_notMem], fun A _ B _ hdj ↦ ?_⟩,
      fun X _ ↦ by dsimp [φ]; split_ifs <;> norm_num⟩
    by_cases hA : A ∈ U <;> by_cases hB : B ∈ U
    · have hAB : A ∩ B ∈ U := Filter.inter_mem hA hB
      rw [hdj.inter_eq] at hAB
      exact False.elim (Ultrafilter.empty_notMem hAB)
    · have hUmem : A ∪ B ∈ U := Ultrafilter.union_mem_iff.mpr (Or.inl hA)
      simp [φ, hA, hB, hUmem]
    · have hUmem : A ∪ B ∈ U := Ultrafilter.union_mem_iff.mpr (Or.inr hB)
      simp [φ, hA, hB, hUmem]
    · have hUnot : A ∪ B ∉ U := mt Ultrafilter.union_mem_iff.mp (by tauto)
      simp [φ, hA, hB, hUnot]
  refine ⟨φ, ⟨hU_chg.isInfAlternatingOn isSetAlgebra_univ,
    (by dsimp [φ]; rw [ite_eq_left_iff]; exact fun h ↦ (h Filter.univ_mem).elim),
    fun ψ₁ ψ₂ h₁ h₂ hsum ↦ ?_⟩, fun A hEq ↦ ?_⟩
  · have hm₁ : MonotoneOn ψ₁ Set.univ := h₁.monotoneOn isSetAlgebra_univ
    have hm₂ : MonotoneOn ψ₂ Set.univ := h₂.monotoneOn isSetAlgebra_univ
    have hs₁ : IsSubmodularOn Set.univ ψ₁ := h₁.isSubmodularOn isSetAlgebra_univ
    have hs₂ : IsSubmodularOn Set.univ ψ₂ := h₂.isSubmodularOn isSetAlgebra_univ
    have hnn₁ : ∀ X : Set ℕ, 0 ≤ ψ₁ X :=
      fun X ↦ hm₁.nonneg_of_empty_eq_zero (Set.mem_univ _) h₁.empty_eq_zero (Set.mem_univ X)
    have hnn₂ : ∀ X : Set ℕ, 0 ≤ ψ₂ X :=
      fun X ↦ hm₂.nonneg_of_empty_eq_zero (Set.mem_univ _) h₂.empty_eq_zero (Set.mem_univ X)
    have hval : ∀ {ψ : Set ℕ → ℝ}, (∀ X, 0 ≤ ψ X) → MonotoneOn ψ Set.univ →
        IsSubmodularOn Set.univ ψ → ψ ∅ = 0 → (∀ X, X ∉ U → ψ X = 0) →
        ∀ X, ψ X = ψ Set.univ * φ X := by
      intro ψ hnn hm hs h0 hzero X
      by_cases hXU : X ∈ U
      · have hXcU : Xᶜ ∉ U := Ultrafilter.compl_mem_iff_notMem.mp.mt (not_not.mpr hXU)
        have hsub := hs (Set.mem_univ X) (Set.mem_univ Xᶜ)
        rw [Set.union_compl_self, Set.inter_compl_self, h0, add_zero, hzero Xᶜ hXcU,
          add_zero] at hsub
        have hle := hm (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X)
        simp only [φ, hXU, ↓reduceIte, mul_one]
        exact le_antisymm hle hsub
      · simp only [φ, hXU, ↓reduceIte, mul_zero]
        exact hzero X hXU
    have hz₁ : ∀ X, X ∉ U → ψ₁ X = 0 := fun X hXU ↦ by
      have h0X : φ X = 0 := by simp [φ, hXU]
      have hsX := congrFun hsum X
      simp only [Pi.add_apply, h0X] at hsX
      linarith [hnn₁ X, hnn₂ X]
    have hz₂ : ∀ X, X ∉ U → ψ₂ X = 0 := fun X hXU ↦ by
      have h0X : φ X = 0 := by simp [φ, hXU]
      have hsX := congrFun hsum X
      simp only [Pi.add_apply, h0X] at hsX
      linarith [hnn₁ X, hnn₂ X]
    refine ⟨ψ₁ Set.univ, hnn₁ Set.univ, ψ₂ Set.univ, hnn₂ Set.univ, ?_, ?_⟩
    · ext X; exact hval hnn₁ hm₁ hs₁ h₁.empty_eq_zero hz₁ X
    · ext X; exact hval hnn₂ hm₂ hs₂ h₂.empty_eq_zero hz₂ X
  · by_cases hAe : A.Nonempty
    · obtain ⟨a, haA⟩ := hAe
      have hsing_c : ({a} : Set ℕ)ᶜ ∈ U :=
        hU (Filter.le_cofinite_iff_compl_singleton_mem.mp le_rfl a)
      have hsing_not : ({a} : Set ℕ) ∉ U := Ultrafilter.compl_mem_iff_notMem.mp hsing_c
      have hEq_a := congrFun hEq ({a} : Set ℕ)
      have hphi_a : φ {a} = 0 := by simp [φ, hsing_not]
      have hhit_a : hitIndicator A {a} = 1 := hitIndicator_of_nonempty ⟨a, rfl, haA⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hAe] at hEq
      have hEq_u := congrFun hEq Set.univ
      have hphi_u : φ Set.univ = 1 := by
        dsimp [φ]; rw [ite_eq_left_iff]; exact fun h ↦ (h Filter.univ_mem).elim
      have hhit_u : hitIndicator (∅ : Set ℕ) Set.univ = 0 := hitIndicator_empty_left Set.univ
      linarith

/-- Linear independence over `ℝ` of the nonempty principal hit indicators
`A ↦ hitIndicator (A : Set J)` on a finite ground set `J`. -/
theorem linearIndependent_hitIndicator (J : Type*) [Finite J] :
    LinearIndependent ℝ (fun A : {A : Finset J // A.Nonempty} ↦ hitIndicator (A.1 : Set J)) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  rw [Fintype.linearIndependent_iff]
  intro g hg A
  let c : Finset J → ℝ := fun B ↦ if hB : B.Nonempty then g ⟨B, hB⟩ else 0
  have hrep : ∀ X : Set J, (0 : Set J → ℝ) X =
      ∑ B ∈ (Finset.univ : Finset (Finset J)).erase ∅, c B * hitIndicator (B : Set J) X := by
    intro X
    have hgX := congrFun hg X
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgX ⊢
    rw [← sum_nonempty_finset_eq_erase_empty (fun B ↦ c B * hitIndicator (B : Set J) X), ← hgX]
    exact Finset.sum_congr rfl fun B _ ↦ by simp [c, B.2]
  have hcA := eq_choquetCoeff_of_sum_hitIndicator hrep A.2
  have hczero : choquetCoeff (0 : Set J → ℝ) A.1 = 0 := by
    rw [choquetCoeff_def]; split_ifs <;> simp
  simpa [c, A.2, hczero] using hcA

/-- Unique nonnegative expansion of every $\infty$-alternating set function `φ` on `[Fintype J]` in
the basis of nonempty principal hit indicators `{hitIndicator (A : Set J) | A.Nonempty}`. -/
theorem existsUnique_nonneg_sum_hitIndicator {J : Type*} [Fintype J] {φ : Set J → ℝ}
    (hφ : IsInfAlternatingOn Set.univ φ) :
    ∃! α : {A : Finset J // A.Nonempty} → ℝ,
      (∀ A, 0 ≤ α A) ∧
        φ = ∑ A : {A : Finset J // A.Nonempty}, α A • hitIndicator (A.1 : Set J) := by
  classical
  refine ⟨fun A ↦ choquetCoeff φ A.1, ⟨fun A ↦ hφ.choquetCoeff_nonneg A.1, ?_⟩, ?_⟩
  · ext X; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_nonempty_finset_eq_erase_empty (fun B ↦ choquetCoeff φ B * hitIndicator (B : Set J) X)]
    exact (sum_choquetCoeff_hitIndicator hφ.empty_eq_zero X).symm
  · rintro α ⟨_, rfl⟩
    ext A
    let c : Finset J → ℝ := fun B ↦ if hB : B.Nonempty then α ⟨B, hB⟩ else 0
    have hrep : ∀ X : Set J,
        (∑ B : {B : Finset J // B.Nonempty}, α B • hitIndicator (B.1 : Set J)) X =
          ∑ B ∈ (Finset.univ : Finset (Finset J)).erase ∅, c B * hitIndicator (B : Set J) X := by
      intro X; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sum_nonempty_finset_eq_erase_empty (fun B ↦ c B * hitIndicator (B : Set J) X)]
      exact Finset.sum_congr rfl fun B _ ↦ by simp [c, B.2]
    simpa [c, A.2] using eq_choquetCoeff_of_sum_hitIndicator hrep A.2

/-- Weighted coverage function `X ↦ ∑ u with u ∈ ⋃ a ∈ X, fam a, w u` determined by a finite
universe `U`, weights `w : U → ℝ`, and subset family `fam : J → Set U`. -/
noncomputable def coverageFn {J U : Type*} [Fintype U] (w : U → ℝ) (fam : J → Set U)
    (X : Set J) : ℝ :=
  by classical exact ∑ u : U with u ∈ ⋃ a ∈ X, fam a, w u

/-- Definitional unfolding of `coverageFn`. -/
theorem coverageFn_def {J U : Type*} [Fintype U] (w : U → ℝ) (fam : J → Set U) (X : Set J) :
    coverageFn w fam X = (by classical exact ∑ u : U with u ∈ ⋃ a ∈ X, fam a, w u) := by rfl

@[simp, grind =]
theorem coverageFn_apply {J U : Type*} [Fintype U] (w : U → ℝ) (fam : J → Set U) (X : Set J) :
    coverageFn w fam X = (by classical exact ∑ u : U with u ∈ ⋃ a ∈ X, fam a, w u) := by rfl

/-- Bipartite-incidence expansion of `coverageFn` as a linear combination of principal hit
indicators `hitIndicator {a | u ∈ fam a}`. -/
theorem coverageFn_eq_sum_hitIndicator {J U : Type*} [Fintype U] (w : U → ℝ) (fam : J → Set U)
    (X : Set J) :
    coverageFn w fam X = ∑ u : U, w u * hitIndicator {a : J | u ∈ fam a} X := by
  classical
  rw [coverageFn_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hiff : (u ∈ ⋃ a ∈ X, fam a) ↔ (X ∩ {a : J | u ∈ fam a}).Nonempty := by
    simp only [Set.mem_iUnion, Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
  simp only [hitIndicator_def, hiff]; split_ifs <;> ring

/-- A set function `f : Set J → ℝ` is a *coverage function* if there exist a finite universe `U`,
nonnegative weights `w : U → ℝ`, and a family `fam : J → Set U` such that
`f X = ∑ u with u ∈ ⋃ a ∈ X, fam a, w u` for every `X : Set J`. -/
def IsCoverageFunction {J : Type u} (f : Set J → ℝ) : Prop :=
  ∃ (U : Type u) (_ : Fintype U) (w : U → ℝ) (fam : J → Set U),
    (∀ u, 0 ≤ w u) ∧ ∀ X : Set J, f X = (by classical exact ∑ u : U with u ∈ ⋃ a ∈ X, fam a, w u)

/-- Definitional unfolding of `IsCoverageFunction`. -/
theorem isCoverageFunction_def {J : Type u} (f : Set J → ℝ) :
    IsCoverageFunction f =
      (∃ (U : Type u) (_ : Fintype U) (w : U → ℝ) (fam : J → Set U),
        (∀ u, 0 ≤ w u) ∧
          ∀ X : Set J, f X = (by classical exact ∑ u : U with u ∈ ⋃ a ∈ X, fam a, w u)) := by rfl

@[simp, grind =]
theorem isCoverageFunction_iff {J : Type u} (f : Set J → ℝ) :
    IsCoverageFunction f ↔
      ∃ (U : Type u) (_ : Fintype U) (w : U → ℝ) (fam : J → Set U),
        (∀ u, 0 ≤ w u) ∧
          ∀ X : Set J, f X = (by classical exact ∑ u : U with u ∈ ⋃ a ∈ X, fam a, w u) := by rfl

/-- Equivalence of $\infty$-alternating set functions and coverage functions over a finite ground
set `J`. -/
theorem isInfAlternatingOn_univ_iff_isCoverageFunction {J : Type u} [Finite J]
    (f : Set J → ℝ) :
    IsInfAlternatingOn Set.univ f ↔ IsCoverageFunction f := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  constructor
  · intro hf
    refine ⟨Finset J, inferInstance, choquetCoeff f, fun a ↦ {A : Finset J | a ∈ A},
      hf.choquetCoeff_nonneg, fun X ↦ ?_⟩
    have hcov := coverageFn_eq_sum_hitIndicator (choquetCoeff f) (fun a ↦ {A : Finset J | a ∈ A}) X
    rw [coverageFn_def] at hcov
    rw [hcov, ← Finset.add_sum_erase (Finset.univ : Finset (Finset J)) _ (Finset.mem_univ ∅)]
    simp only [choquetCoeff_empty, zero_mul, zero_add]
    have hset : ∀ A : Finset J, {a : J | A ∈ {B : Finset J | a ∈ B}} = (A : Set J) := fun A ↦ by
      ext a; simp [Set.mem_ofPred_eq]
    simp_rw [hset]
    exact (sum_choquetCoeff_hitIndicator hf.empty_eq_zero X).symm
  · rintro ⟨U, _, w, fam, hw, hf⟩
    have hfun : f = fun X ↦
        ∑ u ∈ (Finset.univ : Finset U), w u * hitIndicator {a : J | u ∈ fam a} X := by
      ext X
      have hcov := coverageFn_eq_sum_hitIndicator w fam X
      rw [coverageFn_def] at hcov
      exact (hf X).trans hcov
    rw [hfun]
    exact isInfAlternatingOn_sum Finset.univ w (fun u _ ↦ hw u) _
      fun u _ ↦ isInfAlternatingOn_hitIndicator Set.univ {a : J | u ∈ fam a}

/-- A matroid `M` on `J` is a *unit-capacity partition matroid* (corresponding to partition matroids
with block upper bounds in `{0, 1}`) if `M = Matroid.partitionMatroid Set.univ P d hP` for a finite
pairwise disjoint family `P : Fin q → Set J` and capacities `d : Fin q → ℕ` with `∀ i, d i ≤ 1`. -/
def IsUnitPartitionMatroid {J : Type*} (M : Matroid J) : Prop :=
  ∃ (q : ℕ) (P : Fin q → Set J) (d : Fin q → ℕ) (hP : Pairwise (Disjoint on P)),
    (∀ i, d i ≤ 1) ∧ M = Matroid.partitionMatroid Set.univ P d hP

/-- Definitional unfolding of `IsUnitPartitionMatroid`. -/
theorem isUnitPartitionMatroid_def {J : Type*} (M : Matroid J) :
    IsUnitPartitionMatroid M =
      (∃ (q : ℕ) (P : Fin q → Set J) (d : Fin q → ℕ) (hP : Pairwise (Disjoint on P)),
        (∀ i, d i ≤ 1) ∧ M = Matroid.partitionMatroid Set.univ P d hP) := by rfl

@[simp, grind =]
theorem isUnitPartitionMatroid_iff {J : Type*} (M : Matroid J) :
    IsUnitPartitionMatroid M ↔
      ∃ (q : ℕ) (P : Fin q → Set J) (d : Fin q → ℕ) (hP : Pairwise (Disjoint on P)),
        (∀ i, d i ≤ 1) ∧ M = Matroid.partitionMatroid Set.univ P d hP := by rfl

/-- The rank function of any partition matroid with capacities `d i ≤ 1` decomposes as the sum of
principal hit indicators `∑ i, (d i : ℝ) * hitIndicator (P i) X`. -/
theorem partitionMatroid_rk_eq_sum_hitIndicator {J : Type*} {ι : Type*} [Fintype ι]
    (P : ι → Set J) (d : ι → ℕ) (hP : Pairwise (Disjoint on P)) (hd : ∀ i, d i ≤ 1) (X : Set J) :
    ((Matroid.partitionMatroid Set.univ P d hP).rk X : ℝ) =
      ∑ i : ι, (d i : ℝ) * hitIndicator (P i) X := by
  classical
  let M := Matroid.partitionMatroid Set.univ P d hP
  let S : Finset ι := Finset.univ.filter fun i ↦ d i = 1 ∧ (X ∩ P i).Nonempty
  have hsum : ∑ i : ι, (d i : ℝ) * hitIndicator (P i) X = (S.card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (by have := hd i; omega : d i = 0 ∨ d i = 1) with h0 | h1
    · simp [h0]
    · by_cases hne : (X ∩ P i).Nonempty
      · simp [h1, hne, hitIndicator_of_nonempty hne]
      · simp [h1, hne, hitIndicator_of_disjoint
          (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))]
  rw [hsum]
  suffices hrk : M.eRk X = (S.card : ℕ∞) by
    have htoNat : M.rk X = S.card := by rw [Matroid.rk_def, hrk, ENat.toNat_natCast]
    exact congrArg Nat.cast htoNat
  apply le_antisymm
  · rw [Matroid.eRk_le_iff]
    intro I hIX hI
    rw [Matroid.partitionMatroid_indep_iff] at hI
    have hI_sub : I ⊆ ⋃ i ∈ S, I ∩ P i := fun x hxI ↦ by
      obtain ⟨i, hxPi⟩ := Set.mem_iUnion.mp (hI.2.1 hxI)
      have hne_i : (I ∩ P i).Nonempty := ⟨x, hxI, hxPi⟩
      have hd_ge : (1 : ℕ∞) ≤ d i :=
        (Set.one_le_encard_iff_nonempty.mpr hne_i).trans (hI.2.2 i)
      have hd1 : d i = 1 := by have := Nat.cast_le.mp hd_ge; have := hd i; omega
      exact Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd1, x, hIX hxI, hxPi⟩, hxI, hxPi⟩
    calc I.encard ≤ (⋃ i ∈ S, I ∩ P i).encard := Set.encard_le_encard hI_sub
      _ ≤ ∑ i ∈ S, (1 : ℕ∞) := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a T haT ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert haT]
          exact (Set.encard_union_le _ _).trans
            (add_le_add ((hI.2.2 a).trans (Nat.cast_le.mpr (hd a))) ih)
      _ = (S.card : ℕ∞) := by simp
  · choose f hf using fun i : S ↦ (Finset.mem_filter.mp i.2).2.2
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne
      exact (hP fun h ↦ hne (Subtype.ext h)).le_bot ⟨(hf i₁).2, heq ▸ (hf i₂).2⟩
    let Ifin : Finset J := Finset.univ.image f
    rw [Matroid.le_eRk_iff]
    refine ⟨(Ifin : Set J), fun x hx ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact (hf i).1
    · rw [Matroid.partitionMatroid_indep_iff]
      refine ⟨Set.subset_univ _, fun x hx ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact Set.mem_iUnion.mpr ⟨i.1, (hf i).2⟩
      · by_cases hjS : j ∈ S
        · have hsub : (Ifin : Set J) ∩ P j ⊆ {f ⟨j, hjS⟩} := by
            rintro x ⟨hxI, hxP⟩
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
            have hij : i = ⟨j, hjS⟩ := Subtype.ext <| by
              by_contra hne; exact (hP hne).le_bot ⟨(hf i).2, hxP⟩
            simp [hij]
          exact (Set.encard_le_encard hsub).trans (by simp [(Finset.mem_filter.mp hjS).2.1])
        · have hemp : (Ifin : Set J) ∩ P j = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hxI hxP
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
            have hij : i.1 = j := by by_contra hne; exact (hP hne).le_bot ⟨(hf i).2, hxP⟩
            exact hjS (hij ▸ i.2)
          simp [hemp]
    · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hfinj,
        Finset.card_univ, Fintype.card_coe]

/-- Every principal hit indicator `hitIndicator A` coincides with the rank function `M.rk` of the
two-block partition matroid on `Set.univ` with blocks `(A, Aᶜ)` and capacities `(1, 0)`. -/
theorem hitIndicator_eq_partitionMatroid_rk {J : Type*} (A X : Set J)
    (hP : Pairwise (Disjoint on fun b : Bool ↦ if b then A else Aᶜ)) :
    hitIndicator A X =
      ((Matroid.partitionMatroid Set.univ (fun b : Bool ↦ if b then A else Aᶜ)
        (fun b : Bool ↦ if b then 1 else 0) hP).rk X : ℝ) := by
  rw [partitionMatroid_rk_eq_sum_hitIndicator _ _ hP (fun b ↦ by cases b <;> simp) X]; simp

private lemma twoBlock_pairwise_disjoint {J : Type*} (A : Set J) :
    Pairwise (Disjoint on fun i : Fin 2 ↦ if (i : ℕ) = 0 then A else Aᶜ) := by
  intro i₁ i₂ hne
  rcases i₁ with ⟨_ | _ | n₁, h₁⟩ <;> rcases i₂ with ⟨_ | _ | n₂, h₂⟩
  · exact False.elim (hne rfl)
  · simp [Function.onFun, disjoint_compl_right]
  · omega
  · simp [Function.onFun, disjoint_compl_left]
  · exact False.elim (hne rfl)
  · omega
  · omega
  · omega
  · omega

/-- On a finite ground set `J`, `φ` is $\infty$-alternating on `Set.univ` if and only if `φ` lies
in the conic hull (finite nonnegative linear combinations) of rank functions of unit-capacity
partition matroids on `Set.univ`. -/
theorem isInfAlternatingOn_univ_iff_mem_unitPartitionMatroid_cone {J : Type*} [Finite J]
    (φ : Set J → ℝ) :
    IsInfAlternatingOn Set.univ φ ↔
      ∃ (m : ℕ) (c : Fin m → ℝ) (M : Fin m → Matroid J),
        (∀ j, 0 ≤ c j) ∧ (∀ j, IsUnitPartitionMatroid (M j)) ∧
          ∀ X : Set J, φ X = ∑ j : Fin m, c j * ((M j).rk X : ℝ) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  constructor
  · intro hφ
    let idx := {A : Finset J // A.Nonempty}
    let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
    let Pj (j : Fin (Fintype.card idx)) : Fin 2 → Set J :=
      fun i ↦ if (i : ℕ) = 0 then ((e j).1 : Set J) else ((e j).1 : Set J)ᶜ
    let dj : Fin 2 → ℕ := fun i ↦ if (i : ℕ) = 0 then 1 else 0
    have hdj_le : ∀ i : Fin 2, dj i ≤ 1 := by rintro ⟨_ | _, _⟩ <;> simp [dj]
    let M : Fin (Fintype.card idx) → Matroid J := fun j ↦
      Matroid.partitionMatroid Set.univ (Pj j) dj (twoBlock_pairwise_disjoint ((e j).1 : Set J))
    have hM_unit : ∀ j, IsUnitPartitionMatroid (M j) := fun j ↦
      ⟨2, Pj j, dj, twoBlock_pairwise_disjoint _, hdj_le, rfl⟩
    have hM_rk : ∀ j X, ((M j).rk X : ℝ) = hitIndicator ((e j).1 : Set J) X := fun j X ↦ by
      rw [partitionMatroid_rk_eq_sum_hitIndicator (Pj j) dj _ hdj_le X, Fin.sum_univ_two]
      simp [Pj, dj]
    refine ⟨Fintype.card idx, fun j ↦ choquetCoeff φ (e j).1, M,
      fun j ↦ hφ.choquetCoeff_nonneg (e j).1, hM_unit, fun X ↦ ?_⟩
    simp_rw [hM_rk]
    rw [e.sum_comp (fun A : idx ↦ choquetCoeff φ A.1 * hitIndicator (A.1 : Set J) X),
      sum_nonempty_finset_eq_erase_empty (fun B ↦ choquetCoeff φ B * hitIndicator (B : Set J) X)]
    exact (sum_choquetCoeff_hitIndicator hφ.empty_eq_zero X).symm
  · rintro ⟨m, c, M, hc, hM, hφ⟩
    have hMrk : ∀ j : Fin m, IsInfAlternatingOn Set.univ (fun X : Set J ↦ ((M j).rk X : ℝ)) := by
      intro j
      obtain ⟨q, P, d, hP, hd, hMeq⟩ := hM j
      have hfun : (fun X : Set J ↦ ((M j).rk X : ℝ)) =
          fun X ↦ ∑ i ∈ (Finset.univ : Finset (Fin q)), (d i : ℝ) * hitIndicator (P i) X := by
        ext X; rw [hMeq]; exact partitionMatroid_rk_eq_sum_hitIndicator P d hP hd X
      rw [hfun]
      exact isInfAlternatingOn_sum Finset.univ (fun i ↦ (d i : ℝ)) (fun i _ ↦ Nat.cast_nonneg _) _
        fun i _ ↦ isInfAlternatingOn_hitIndicator Set.univ (P i)
    rw [funext hφ]
    exact isInfAlternatingOn_sum Finset.univ c (fun j _ ↦ hc j) _ fun j _ ↦ hMrk j

/-- Sharpness of unit block capacities: the uniform matroid `Matroid.unif 2 3` (a single-block
partition matroid with capacity `2`) has rank function that is not $3$-alternating. -/
theorem not_isKAlternatingOn_three_unif_two_three_rk :
    ¬ IsKAlternatingOn Set.univ 3 (fun X : Set (Fin 3) ↦ ((Matroid.unif 2 3).rk X : ℝ)) := by
  intro h
  have hle := h.alternatingSum_nonpos (Set.mem_univ (∅ : Set (Fin 3)))
    (A := fun i : Fin 3 ↦ ({i} : Set (Fin 3))) (fun _ ↦ Set.mem_univ _)
  let g : ℕ → ℝ := fun n ↦ ((min n 2 : ℕ) : ℝ)
  have hg : ∀ X : Set (Fin 3), ((Matroid.unif 2 3).rk X : ℝ) = g X.ncard :=
    fun X ↦ congrArg Nat.cast (Matroid.unif_rk_eq 2 3 X)
  have hval := alternatingSum_ncard_singleton_eq_iteratedFwdDiff (g := g) hg
    (Set.ncard_empty (Fin 3)) (Function.Embedding.refl (Fin 3)) (fun _ hx ↦ hx)
  have hd : iteratedFwdDiff 3 g 0 = -1 := by simp [iteratedFwdDiff, g]; norm_num
  change alternatingSum (fun X : Set (Fin 3) ↦ ((Matroid.unif 2 3).rk X : ℝ)) ∅
    (fun i : Fin 3 ↦ ({i} : Set (Fin 3))) = _ at hval
  rw [hd] at hval; linarith

end ExtremalCoverageMatroid

/-! ### 3. Hit-Indicator Alternating Sums and Truncated Sums -/

section HitIndicatorLemmas

/-- Exact formula for `alternatingSum (hitIndicator A) A₀ B` on a set algebra `(J, ℬ)` for `1 ≤ k`:
equals `-1` when `Disjoint A₀ A` and every `B i` intersects `A`, and `0` otherwise. -/
theorem alternatingSum_hitIndicator_on_setAlgebra {J : Type*} {ℬ : Set (Set J)}
    (_hℬ : IsSetAlgebra ℬ) {k : ℕ} (hk : 1 ≤ k) {A A₀ : Set J} (_hA : A ∈ ℬ) (_hA₀ : A₀ ∈ ℬ)
    {B : Fin k → Set J} (_hB : ∀ i, B i ∈ ℬ) :
    alternatingSum (hitIndicator A) A₀ B =
      (by classical exact if Disjoint A₀ A ∧ ∀ i, (B i ∩ A).Nonempty then -1 else 0) :=
  alternatingSum_hitIndicator hk A A₀ B

private lemma alternatingSum_hitIndicator_eq_zero_of_card_lt {J : Type*}
    {A : Finset J} {k : ℕ} (hlt : A.card < k) (A₀ : Set J) (A_fam : Fin k → Set J)
    (hdj : Pairwise (Disjoint on Fin.cons A₀ A_fam)) :
    alternatingSum (hitIndicator (A : Set J)) A₀ A_fam = 0 := by
  classical
  rw [alternatingSum_hitIndicator (by omega : 1 ≤ k)]
  have hnot : ¬ (Disjoint A₀ (A : Set J) ∧ ∀ i : Fin k, (A_fam i ∩ (A : Set J)).Nonempty) := by
    rintro ⟨-, hall⟩
    choose x hx using hall
    have hdjA : Pairwise (Disjoint on A_fam) := (pairwise_disjoint_cons_iff.mp hdj).2
    let f : Fin k → A := fun i ↦ ⟨x i, Finset.mem_coe.mp (hx i).2⟩
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne
      have hx_eq : x i₁ = x i₂ := congrArg Subtype.val heq
      exact (hdjA hne).le_bot ⟨(hx i₁).1, hx_eq ▸ (hx i₂).1⟩
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega
  simp [hnot]

private lemma exists_pairwise_disjoint_alternatingSum_hitIndicator_eq_neg_one {J : Type*}
    {A : Finset J} {k : ℕ} (hk : 1 ≤ k) (hkA : k ≤ A.card) :
    ∃ (A₀ : Set J) (A_fam : Fin k → Set J),
      Pairwise (Disjoint on Fin.cons A₀ A_fam) ∧
        alternatingSum (hitIndicator (A : Set J)) A₀ A_fam = -1 := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  have hcardA : Fintype.card A = A.card := Fintype.card_coe A
  let A_fam : Fin k → Set J := fun i ↦ {(e ⟨i.1, i.2.trans_le (hkA.trans_eq hcardA.symm)⟩ : J)}
  refine ⟨∅, A_fam, ?_, ?_⟩
  · rw [pairwise_disjoint_cons_iff]
    refine ⟨fun _ ↦ by simp, fun i₁ i₂ hne ↦ ?_⟩
    dsimp only [Function.onFun, A_fam]; rw [Set.disjoint_singleton]
    exact fun heq ↦ hne (Fin.ext (Fin.mk.inj (e.injective (Subtype.ext heq))))
  · rw [alternatingSum_hitIndicator hk]
    have hcond : Disjoint (∅ : Set J) (A : Set J) ∧ ∀ i, (A_fam i ∩ (A : Set J)).Nonempty :=
      ⟨by simp, fun i ↦ ⟨(e ⟨i.1, i.2.trans_le (hkA.trans_eq hcardA.symm)⟩ : J), rfl,
        Finset.mem_coe.mpr (e _).2⟩⟩
    simp [hcond]

/-- Vanishing-tail criterion for a nonnegative combination `φ = ∑_{A ≠ ∅} α A * hitIndicator A`
on a finite ground set `J`: for `1 ≤ k₀`, `alternatingSum φ A₀ A_fam = 0` holds for all `k ≥ k₀`
and pairwise disjoint `A₀, A₁, ..., A_k` if and only if `α A = 0` for all nonempty `A` with
`k₀ ≤ A.card`. -/
theorem forall_alternatingSum_eq_zero_iff_eq_zero_of_card_ge {J : Type*} [Fintype J]
    {φ : Set J → ℝ} {α : Finset J → ℝ} (hα : ∀ A : Finset J, A.Nonempty → 0 ≤ α A)
    (hφ : ∀ X : Set J, φ X =
      (by classical exact ∑ A : Finset J with A.Nonempty, α A * hitIndicator (A : Set J) X))
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (∀ k : ℕ, k₀ ≤ k → ∀ (A₀ : Set J) (A_fam : Fin k → Set J),
      Pairwise (Disjoint on Fin.cons A₀ A_fam) → alternatingSum φ A₀ A_fam = 0) ↔
      ∀ A : Finset J, A.Nonempty → k₀ ≤ A.card → α A = 0 := by
  classical
  have hlin : ∀ {k : ℕ} (A₀ : Set J) (A_fam : Fin k → Set J),
      alternatingSum φ A₀ A_fam =
        ∑ A : Finset J with A.Nonempty,
          α A * alternatingSum (hitIndicator (A : Set J)) A₀ A_fam := by
    intro k A₀ A_fam
    rw [funext hφ, alternatingSum_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    change alternatingSum (α A • hitIndicator (A : Set J)) A₀ A_fam = _
    exact alternatingSum_smul (α A) (hitIndicator (A : Set J)) A₀ A_fam
  constructor
  · intro hzero A hAne hkA
    obtain ⟨A₀, A_fam, hdj, hneg1⟩ :=
      exists_pairwise_disjoint_alternatingSum_hitIndicator_eq_neg_one
        (hk₀.trans hkA) le_rfl (A := A)
    have hsum0 := hzero A.card hkA A₀ A_fam hdj
    rw [hlin] at hsum0
    have hnonpos : ∀ B ∈ Finset.univ.filter (fun B : Finset J ↦ B.Nonempty),
        α B * alternatingSum (hitIndicator (B : Set J)) A₀ A_fam ≤ 0 := fun B hB ↦
      mul_nonpos_of_nonneg_of_nonpos (hα B (Finset.mem_filter.mp hB).2)
        ((isKAlternatingOn_hitIndicator Set.univ (hk₀.trans hkA) (B : Set J)).alternatingSum_nonpos
          (Set.mem_univ _) (fun _ ↦ Set.mem_univ _))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 A
      (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAne⟩)
    rw [hneg1] at hterm0
    linarith
  · intro hα0 k hk A₀ A_fam hdj
    rw [hlin]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    have hAne : A.Nonempty := (Finset.mem_filter.mp hA).2
    by_cases hcard : k₀ ≤ A.card
    · rw [hα0 A hAne hcard, zero_mul]
    · rw [alternatingSum_hitIndicator_eq_zero_of_card_lt (by omega) A₀ A_fam hdj, mul_zero]

/-- Specialization of `forall_alternatingSum_eq_zero_iff_eq_zero_of_card_ge` to the Choquet
coefficients of an $\infty$-alternating set function on `[Fintype J]`. -/
theorem IsInfAlternatingOn.forall_alternatingSum_eq_zero_iff_choquetCoeff_eq_zero {J : Type*}
    [Fintype J] {φ : Set J → ℝ} (hφ : IsInfAlternatingOn Set.univ φ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (∀ k : ℕ, k₀ ≤ k → ∀ (A₀ : Set J) (A_fam : Fin k → Set J),
      Pairwise (Disjoint on Fin.cons A₀ A_fam) → alternatingSum φ A₀ A_fam = 0) ↔
      ∀ A : Finset J, A.Nonempty → k₀ ≤ A.card → choquetCoeff φ A = 0 := by
  classical
  refine forall_alternatingSum_eq_zero_iff_eq_zero_of_card_ge
    (fun A _ ↦ hφ.choquetCoeff_nonneg A) (fun X ↦ ?_) hk₀
  have hfilt : (Finset.univ : Finset (Finset J)).filter Finset.Nonempty =
      (Finset.univ : Finset (Finset J)).erase ∅ := by
    ext A; simp [Finset.nonempty_iff_ne_empty]
  change φ X = ∑ A ∈ (Finset.univ : Finset (Finset J)).filter Finset.Nonempty,
    choquetCoeff φ A * hitIndicator (A : Set J) X
  rw [hfilt]
  exact (sum_choquetCoeff_hitIndicator hφ.empty_eq_zero X).symm

/-- Sum of principal hit indicators over all nonempty subsets `A : Finset J` of size at most `l`:
`sumHitIndicatorLe J l = ∑ A with A.Nonempty ∧ A.card ≤ l, hitIndicator (A : Set J)`. -/
noncomputable def sumHitIndicatorLe (J : Type*) [Fintype J] (l : ℕ) : Set J → ℝ :=
  by classical exact ∑ A : Finset J with A.Nonempty ∧ A.card ≤ l, hitIndicator (A : Set J)

/-- Definitional unfolding of `sumHitIndicatorLe`. -/
theorem sumHitIndicatorLe_def (J : Type*) [Fintype J] (l : ℕ) :
    sumHitIndicatorLe J l =
      (by classical exact ∑ A : Finset J with A.Nonempty ∧ A.card ≤ l, hitIndicator (A : Set J)) :=
  by rfl

@[simp, grind =]
theorem sumHitIndicatorLe_apply (J : Type*) [Fintype J] (l : ℕ) (X : Set J) :
    sumHitIndicatorLe J l X =
      (by classical exact
        ∑ A : Finset J with A.Nonempty ∧ A.card ≤ l, hitIndicator (A : Set J) X) := by
  classical
  simp [sumHitIndicatorLe_def]

/-- `sumHitIndicatorLe J l` is $\infty$-alternating on `Set.univ`. -/
theorem isInfAlternatingOn_sumHitIndicatorLe (J : Type*) [Fintype J] (l : ℕ) :
    IsInfAlternatingOn Set.univ (sumHitIndicatorLe J l) := by
  classical
  have hfun : sumHitIndicatorLe J l = fun X ↦
      ∑ A ∈ Finset.univ.filter (fun A : Finset J ↦ A.Nonempty ∧ A.card ≤ l),
        (1 : ℝ) * hitIndicator (A : Set J) X := by
    ext X; simp [sumHitIndicatorLe_apply]
  rw [hfun]
  exact isInfAlternatingOn_sum _ _ (fun _ _ ↦ zero_le_one) _
    fun A _ ↦ isInfAlternatingOn_hitIndicator Set.univ (A : Set J)

/-- Unconditionally (even if increments overlap or some `A_fam i = ∅`),
`alternatingSum (sumHitIndicatorLe J l) A₀ A_fam ≤ 0` for `1 ≤ k`. -/
theorem alternatingSum_sumHitIndicatorLe_nonpos {J : Type*} [Fintype J] (l : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (A₀ : Set J) (A_fam : Fin k → Set J) :
    alternatingSum (sumHitIndicatorLe J l) A₀ A_fam ≤ 0 :=
  ((isInfAlternatingOn_sumHitIndicatorLe J l).isKAlternatingOn hk).alternatingSum_nonpos
    (Set.mem_univ A₀) (fun _ ↦ Set.mem_univ _)

/-- For `l < k` and any pairwise disjoint `A₀, A₁, ..., A_k`,
`alternatingSum (sumHitIndicatorLe J l) A₀ A_fam = 0`. -/
theorem alternatingSum_sumHitIndicatorLe_eq_zero_of_lt {J : Type*} [Fintype J] {l k : ℕ}
    (hlk : l < k) (A₀ : Set J) (A_fam : Fin k → Set J)
    (hdj : Pairwise (Disjoint on Fin.cons A₀ A_fam)) :
    alternatingSum (sumHitIndicatorLe J l) A₀ A_fam = 0 := by
  classical
  let α : Finset J → ℝ := fun A ↦ if A.Nonempty ∧ A.card ≤ l then 1 else 0
  have hrep : ∀ X : Set J, sumHitIndicatorLe J l X =
      ∑ A : Finset J with A.Nonempty, α A * hitIndicator (A : Set J) X := by
    intro X
    rw [sumHitIndicatorLe_apply]
    simp only [α, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_filter]
    congr 1; ext A; simp
  exact (forall_alternatingSum_eq_zero_iff_eq_zero_of_card_ge
    (fun A _ ↦ by dsimp [α]; split_ifs <;> norm_num) hrep (k₀ := l + 1) (by omega)).mpr
    (fun A hAne hcard ↦ by simp [α, hAne, show ¬ A.card ≤ l by omega]) k (by omega) A₀ A_fam hdj

/-- For `1 ≤ k ≤ l` and pairwise disjoint `A₀, A₁, ..., A_k` with every `A_fam i` nonempty,
`alternatingSum (sumHitIndicatorLe J l) A₀ A_fam ≤ -1`. -/
theorem alternatingSum_sumHitIndicatorLe_le_neg_one {J : Type*} [Fintype J] {l k : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) {A₀ : Set J} {A_fam : Fin k → Set J}
    (hdj : Pairwise (Disjoint on Fin.cons A₀ A_fam)) (hne : ∀ i, (A_fam i).Nonempty) :
    alternatingSum (sumHitIndicatorLe J l) A₀ A_fam ≤ -1 := by
  classical
  choose x hx using hne
  let B : Finset J := Finset.univ.image x
  have hBne : B.Nonempty := ⟨x ⟨0, hk⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  have hBcard : B.card ≤ l := Finset.card_image_le.trans (by simp [hkl])
  let S : Finset (Finset J) := Finset.univ.filter fun A : Finset J ↦ A.Nonempty ∧ A.card ≤ l
  have hBmem : B ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ B, hBne, hBcard⟩
  have hsum : alternatingSum (sumHitIndicatorLe J l) A₀ A_fam =
      ∑ A ∈ S, alternatingSum (hitIndicator (A : Set J)) A₀ A_fam := by
    have hfun : sumHitIndicatorLe J l = fun X ↦ ∑ A ∈ S, hitIndicator (A : Set J) X := by
      ext X; simp [S, sumHitIndicatorLe_apply]
    rw [hfun, alternatingSum_sum]
  rw [hsum, ← Finset.add_sum_erase S _ hBmem]
  have hBval : alternatingSum (hitIndicator (B : Set J)) A₀ A_fam = -1 := by
    rw [alternatingSum_hitIndicator hk]
    have hdj0 : Disjoint A₀ (B : Set J) := Set.disjoint_right.mpr fun z hzB hz0 ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzB)
      exact ((pairwise_disjoint_cons_iff.mp hdj).1 i).le_bot ⟨hz0, hx i⟩
    have hhit : ∀ i : Fin k, (A_fam i ∩ (B : Set J)).Nonempty := fun i ↦
      ⟨x i, hx i, Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩
    simp [hdj0, hhit]
  have hrest : ∑ A ∈ S.erase B, alternatingSum (hitIndicator (A : Set J)) A₀ A_fam ≤ 0 :=
    Finset.sum_nonpos fun A _ ↦
      (isKAlternatingOn_hitIndicator Set.univ hk (A : Set J)).alternatingSum_nonpos
        (Set.mem_univ A₀) (fun _ ↦ Set.mem_univ _)
  linarith

/-- For `1 ≤ l`, `1 ≤ k`, and pairwise disjoint `A₀, A₁, ..., A_k` with every `A_fam i` nonempty,
`alternatingSum (sumHitIndicatorLe J l) A₀ A_fam = 0` holds if and only if `l < k` (and otherwise
the alternating sum is strictly negative, in fact `≤ -1`). -/
theorem alternatingSum_sumHitIndicatorLe_eq_zero_iff {J : Type*} [Fintype J] {l k : ℕ}
    (_hl : 1 ≤ l) (hk : 1 ≤ k) {A₀ : Set J} {A_fam : Fin k → Set J}
    (hdj : Pairwise (Disjoint on Fin.cons A₀ A_fam)) (hne : ∀ i, (A_fam i).Nonempty) :
    alternatingSum (sumHitIndicatorLe J l) A₀ A_fam = 0 ↔ l < k := by
  refine ⟨fun h0 ↦ ?_, fun hlk ↦ alternatingSum_sumHitIndicatorLe_eq_zero_of_lt hlk A₀ A_fam hdj⟩
  by_contra hnot
  linarith [alternatingSum_sumHitIndicatorLe_le_neg_one (l := l) hk (by omega) hdj hne]

/-- Counterexample to Lemma 4.9 (`lem:extremal 2`, `decomposition.tex:481–483`) when the
nonemptiness hypothesis `∀ i, (A_fam i).Nonempty` is omitted: on `Fin 1` with `l = 1`, `k = 1`,
`A₀ = ∅`, and `A_fam 0 = ∅`, the sets are pairwise disjoint and `¬ (1 < 1)`, yet
`alternatingSum (sumHitIndicatorLe (Fin 1) 1) ∅ (fun _ ↦ ∅) = 0`. -/
theorem lemma_4_9_empty_set_counterexample :
    Pairwise (Disjoint on Fin.cons (∅ : Set (Fin 1)) (fun _ : Fin 1 ↦ (∅ : Set (Fin 1)))) ∧
      ¬ (1 < 1) ∧
      alternatingSum (sumHitIndicatorLe (Fin 1) 1) (∅ : Set (Fin 1))
        (fun _ : Fin 1 ↦ (∅ : Set (Fin 1))) = 0 := by
  refine ⟨pairwise_disjoint_cons_iff.mpr ⟨fun _ ↦ disjoint_bot_left, fun i j hij ↦ by
    fin_cases i; fin_cases j; exact False.elim (hij rfl)⟩, Nat.lt_irrefl 1, ?_⟩
  exact alternatingSum_eq_zero_of_eq_empty _ _ (i₀ := (0 : Fin 1)) rfl

end HitIndicatorLemmas

/-! ### 4. Weakly $k$-Alternating Set Functions and Hierarchy Separation -/

section WeaklyAlternating

private def vennAtom {J : Type*} {k : ℕ} (A : Fin k → Set J) (S : Finset (Fin k)) : Set J :=
  (⋂ i ∈ S, A i) \ (⋃ j ∈ (Finset.univ \ S : Finset (Fin k)), A j)

private lemma mem_vennAtom_iff {J : Type*} {k : ℕ} {A : Fin k → Set J} {S : Finset (Fin k)}
    {x : J} :
    x ∈ vennAtom A S ↔ (∀ i ∈ S, x ∈ A i) ∧ ∀ j, j ∉ S → x ∉ A j := by
  simp [vennAtom]

private lemma vennAtom_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {k : ℕ}
    {A : Fin k → Set J} (hA : ∀ i, A i ∈ ℬ) {S : Finset (Fin k)} (hS : S.Nonempty) :
    vennAtom A S ∈ ℬ := by
  classical
  have hi_mem : ∀ (T : Finset (Fin k)), T.Nonempty → (⋂ i ∈ T, A i) ∈ ℬ := by
    intro T; induction T using Finset.induction_on with
    | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
    | insert a R _ ih =>
      intro _
      by_cases hR : R.Nonempty
      · rw [Finset.set_biInter_insert]; exact hℬ.inter_mem (hA a) (ih hR)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hR]; simpa using hA a
  exact hℬ.sdiff_mem (hi_mem S hS) (hℬ.biUnion_mem (Finset.univ \ S) fun j _ ↦ hA j)

private lemma alternatingSum_sub_sdiff_eq_snoc {J : Type*} {k m : ℕ} (φ : Set J → ℝ)
    (A₀ X : Set J) (A : Fin k → Set J) (S : Finset (Fin k))
    (e : Fin m ≃ (Finset.univ \ S : Finset (Fin k)))
    (hsub : ∀ i ∈ S, X ⊆ A i) (hdj : ∀ j, j ∉ S → Disjoint X (A j)) :
    alternatingSum φ A₀ A - alternatingSum φ (A₀ ∪ X) (fun i ↦ A i \ X) =
      alternatingSum φ A₀ (@Fin.snoc m (fun _ ↦ Set J) (fun r ↦ A (e r).1) X) := by
  classical
  let B : Fin m → Set J := fun r ↦ A (e r).1
  have hsnoc_cast : @Fin.snoc m (fun _ ↦ Set J) B X ∘ Fin.castSucc = B := by
    ext r; simp [@Fin.snoc_castSucc m (fun _ ↦ Set J)]
  rw [alternatingSum_diminishing φ A₀ (@Fin.snoc m (fun _ ↦ Set J) B X), hsnoc_cast,
    Fin.snoc_last, alternatingSum_def, alternatingSum_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun K : Finset (Fin k) ↦ (K ∩ S).Nonempty)]
  have hhit0 : ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin k) ↦ (K ∩ S).Nonempty),
      ((-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i) -
        (-1 : ℝ) ^ K.card * φ ((A₀ ∪ X) ∪ ⋃ i ∈ K, (A i \ X))) = 0 := by
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hK).2
    obtain ⟨hiK, hiS⟩ := Finset.mem_inter.mp hi₀
    have heq_set : A₀ ∪ (⋃ i ∈ K, A i) = (A₀ ∪ X) ∪ ⋃ i ∈ K, (A i \ X) := by
      ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨i, hi, hxi⟩ ↦
          if hxX : x ∈ X then Or.inl (Or.inr hxX) else Or.inr ⟨i, hi, hxi, hxX⟩,
        fun h ↦ h.elim (fun h0 ↦ h0.elim Or.inl fun hxX ↦ Or.inr ⟨i₀, hiK, hsub i₀ hiS hxX⟩)
          fun ⟨i, hi, hxi, _⟩ ↦ Or.inr ⟨i, hi, hxi⟩⟩
    rw [heq_set, sub_self]
  rw [hhit0, zero_add, alternatingSum_def, alternatingSum_def, ← Finset.sum_sub_distrib]
  let emb : Fin m ↪ Fin k := ⟨fun r ↦ (e r).1, fun r₁ r₂ h ↦ e.injective (Subtype.ext h)⟩
  have hemb : ∀ r, emb r = (e r).1 := fun _ ↦ rfl
  symm
  refine Finset.sum_bij (fun L _ ↦ L.map emb) (fun L _ ↦ ?_)
    (fun _ _ _ _ heq ↦ Finset.map_injective emb heq) (fun K hK ↦ ?_) (fun L _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty]
    ext i; simp only [Finset.mem_inter, Finset.mem_map, hemb, Finset.notMem_empty, iff_false,
      not_and, forall_exists_index, and_imp]
    rintro r - rfl hiS; exact (Finset.mem_sdiff.mp (e r).2).2 hiS
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_nonempty_iff_eq_empty] at hK
    refine ⟨Finset.univ.filter fun r : Fin m ↦ (e r).1 ∈ K, Finset.mem_univ _, ?_⟩
    ext i; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hemb]
    by_cases hiS : i ∈ S
    · have hiK : i ∉ K := fun h ↦ Finset.notMem_empty i (hK ▸ Finset.mem_inter.mpr ⟨h, hiS⟩)
      simp only [hiK, iff_false, not_exists, not_and]
      rintro r _ rfl; exact (Finset.mem_sdiff.mp (e r).2).2 hiS
    · have hiSc : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
      refine ⟨fun ⟨r, hrK, hri⟩ ↦ hri ▸ hrK, fun hiK ↦ ⟨e.symm ⟨i, hiSc⟩, ?_, ?_⟩⟩
      · rw [Equiv.apply_symm_apply]; exact hiK
      · rw [Equiv.apply_symm_apply]
  · have hunion1 : (⋃ i ∈ L.map emb, A i) = ⋃ r ∈ L, B r := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_map, hemb, B]
      exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hx⟩ ↦ ⟨r, hr, hx⟩, fun ⟨r, hr, hx⟩ ↦ ⟨(e r).1, ⟨r, hr, rfl⟩, hx⟩⟩
    have hunion2 : (⋃ i ∈ L.map emb, (A i \ X)) = ⋃ r ∈ L, B r := by
      ext x; simp only [Finset.mem_map, hemb, Set.mem_iUnion, Set.mem_sdiff, B]
      refine ⟨fun ⟨_, ⟨r, hr, rfl⟩, hxA, _⟩ ↦ ⟨r, hr, hxA⟩, fun ⟨r, hr, hxA⟩ ↦ ?_⟩
      have hdj_r := hdj (e r).1 (Finset.mem_sdiff.mp (e r).2).2
      exact ⟨(e r).1, ⟨r, hr, rfl⟩, hxA, fun hxX ↦ hdj_r.le_bot ⟨hxX, hxA⟩⟩
    rw [Finset.card_map, hunion1, hunion2, ← mul_sub]

/-- Connection between strong and weak $k$-alternating set functions on any set algebra `(J, ℬ)`
(`1 ≤ k`): `φ` is $k$-alternating on `ℬ` if and only if `φ` is weakly $l$-alternating on `ℬ` for
all `l ∈ Finset.Icc 1 k`. -/
theorem isKAlternatingOn_iff_forall_Icc_isWeaklyKAlternatingOn {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {k : ℕ} (hk : 1 ≤ k) (φ : Set J → ℝ) :
    IsKAlternatingOn ℬ k φ ↔ ∀ l ∈ Finset.Icc 1 k, IsWeaklyKAlternatingOn ℬ l φ := by
  classical
  constructor
  · intro hφ l hl
    rw [Finset.mem_Icc] at hl
    exact (isKAlternatingOn_of_le_of_ge_one hl.1 hl.2 hφ).isWeaklyKAlternatingOn
  · intro hw_top
    revert hw_top hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hw
      rw [isKAlternatingOn_iff]
      refine ⟨(hw 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)).empty_eq_zero, ?_⟩
      suffices hpeel : ∀ n : ℕ, ∀ {A₀ : Set J}, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
          (Finset.univ.filter fun S : Finset (Fin k) ↦ 2 ≤ S.card ∧ (vennAtom A S).Nonempty).card =
            n → alternatingSum φ A₀ A ≤ 0 from fun A₀ hA₀ A hA ↦ hpeel _ hA₀ A hA rfl
      intro n; induction n with
      | zero =>
        intro A₀ hA₀ A hA hcard0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
        have hpdj : Pairwise (Disjoint on A) := fun i₁ i₂ hne ↦ by
          dsimp only [Function.onFun]; rw [Set.disjoint_iff_inter_eq_empty]
          by_contra hne_emp
          obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr hne_emp
          let Sx : Finset (Fin k) := Finset.univ.filter fun i ↦ x ∈ A i
          have hSx_card : 2 ≤ Sx.card := by
            have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ Sx := fun i hi ↦ by
              rcases Finset.mem_insert.mp hi with rfl | hi2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
              · rw [Finset.mem_singleton.mp hi2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩
            exact (by simp [Finset.card_pair hne] : 2 ≤ ({i₁, i₂} : Finset (Fin k)).card).trans
              (Finset.card_le_card hsub)
          exact hcard0 (Finset.mem_univ Sx)
            ⟨hSx_card, x, mem_vennAtom_iff.mpr ⟨by simp [Sx], by simp [Sx]⟩⟩
        rw [← alternatingSum_sdiff_base φ A₀ A]
        have hdj_cons : Pairwise (Disjoint on Fin.cons A₀ (fun i ↦ A i \ A₀)) :=
          pairwise_disjoint_cons_iff.mpr ⟨fun _ ↦ Set.disjoint_sdiff_right,
            fun _ _ hne ↦ (hpdj hne).mono Set.sdiff_subset Set.sdiff_subset⟩
        exact ((isWeaklyKAlternatingOn_iff ℬ k φ).mp
          (hw k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩))).2 hA₀ _
          (fun i ↦ hℬ.sdiff_mem (hA i) hA₀) hdj_cons
      | succ n ihn =>
        intro A₀ hA₀ A hA hcard
        obtain ⟨S, hS_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
          fun S : Finset (Fin k) ↦ 2 ≤ S.card ∧ (vennAtom A S).Nonempty).card)
        obtain ⟨hS2, _⟩ := (Finset.mem_filter.mp hS_mem).2
        let X : Set J := vennAtom A S
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hXℬ : X ∈ ℬ := vennAtom_mem hℬ hA hSne
        have hsubX : ∀ i ∈ S, X ⊆ A i := fun i hi _ hx ↦ (mem_vennAtom_iff.mp hx).1 i hi
        have hdjX : ∀ j, j ∉ S → Disjoint X (A j) := fun j hj ↦
          Set.disjoint_left.mpr fun _ hxX hxAj ↦ (mem_vennAtom_iff.mp hxX).2 j hj hxAj
        let Sc : Finset (Fin k) := Finset.univ \ S
        let e : Fin Sc.card ≃ Sc := (finCongr (Fintype.card_coe Sc).symm).trans
          (Fintype.equivFin Sc).symm
        have hSc_lt : Sc.card + 1 < k := by
          have hsum_k : Sc.card + S.card = k := by
            simpa [Sc] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          omega
        have hdiff := alternatingSum_sub_sdiff_eq_snoc φ A₀ X A S e hsubX hdjX
        have hrem_le : alternatingSum φ A₀
            (@Fin.snoc Sc.card (fun _ ↦ Set J) (fun r ↦ A (e r).1) X) ≤ 0 := by
          have hk' : IsKAlternatingOn ℬ (Sc.card + 1) φ :=
            ih (Sc.card + 1) hSc_lt (by omega) fun l hl ↦ by
              rw [Finset.mem_Icc] at hl
              exact hw l (Finset.mem_Icc.mpr ⟨hl.1, hl.2.trans (by omega)⟩)
          exact hk'.alternatingSum_nonpos hA₀ (Fin.lastCases (by simpa using hXℬ) fun r ↦
            by simpa [@Fin.snoc_castSucc Sc.card (fun _ ↦ Set J)] using hA (e r).1)
        let A' : Fin k → Set J := fun i ↦ A i \ X
        have hfilt_eq :
            (Finset.univ.filter fun T : Finset (Fin k) ↦ 2 ≤ T.card ∧ (vennAtom A' T).Nonempty) =
              (Finset.univ.filter fun T : Finset (Fin k) ↦
                2 ≤ T.card ∧ (vennAtom A T).Nonempty).erase S := by
          ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hTS : T = S
          · subst hTS; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and]
            rintro _ ⟨x, hx⟩
            obtain ⟨i₀, hi₀⟩ := hSne
            have hxAi₀ := (mem_vennAtom_iff.mp hx).1 i₀ hi₀
            refine hxAi₀.2 (mem_vennAtom_iff.mpr ⟨fun i hi ↦ ((mem_vennAtom_iff.mp hx).1 i hi).1,
              fun j hj hxAj ↦ ?_⟩)
            exact if hxX : x ∈ X then hxAi₀.2 hxX else (mem_vennAtom_iff.mp hx).2 j hj ⟨hxAj, hxX⟩
          · simp only [ne_eq, hTS, not_false_eq_true, true_and]
            refine and_congr_right fun hT2 ↦ ?_
            obtain ⟨t₀, ht₀⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
            have hatom_eq : vennAtom A' T = vennAtom A T := by
              ext x; rw [mem_vennAtom_iff, mem_vennAtom_iff]
              refine ⟨fun ⟨hin, hout⟩ ↦ ⟨fun i hi ↦ (hin i hi).1,
                fun j hj hxj ↦ hout j hj ⟨hxj, (hin t₀ ht₀).2⟩⟩, fun ⟨hin, hout⟩ ↦ ?_⟩
              have hnotX : x ∉ X := fun hxX ↦ hTS <| (Finset.ext fun u ↦
                ⟨fun huS ↦ by_contra fun huT ↦ hout u huT ((mem_vennAtom_iff.mp hxX).1 u huS),
                  fun huT ↦ by_contra fun huS ↦ (mem_vennAtom_iff.mp hxX).2 u huS (hin u huT)⟩).symm
              exact ⟨fun i hi ↦ ⟨hin i hi, hnotX⟩, fun j hj hxj ↦ hout j hj hxj.1⟩
            rw [hatom_eq]
        have hcard' :
            (Finset.univ.filter fun T : Finset (Fin k) ↦
              2 ≤ T.card ∧ (vennAtom A' T).Nonempty).card = n := by
          rw [hfilt_eq, Finset.card_erase_of_mem hS_mem, hcard]; omega
        linarith [ihn (hℬ.union_mem hA₀ hXℬ) A' (fun i ↦ hℬ.sdiff_mem (hA i) hXℬ) hcard']

/-- On any set algebra `(J, ℬ)`, `φ` is $\infty$-alternating on `ℬ` if and only if `φ` is weakly
$k$-alternating on `ℬ` for all `k ≥ 1`. -/
theorem isInfAlternatingOn_iff_forall_ge_one_isWeaklyKAlternatingOn {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ) :
    IsInfAlternatingOn ℬ φ ↔ ∀ k : ℕ, 1 ≤ k → IsWeaklyKAlternatingOn ℬ k φ := by
  rw [isInfAlternatingOn_iff]
  refine ⟨fun ⟨_, hk⟩ k hk1 ↦ (hk k hk1).isWeaklyKAlternatingOn, fun hw ↦ ?_⟩
  refine ⟨(hw 1 le_rfl).empty_eq_zero, fun k hk ↦ ?_⟩
  rw [isKAlternatingOn_iff_forall_Icc_isWeaklyKAlternatingOn hℬ hk]
  exact fun l hl ↦ hw l (Finset.mem_Icc.mp hl).1

/-- For any finite ground set `J` with `1 ≤ l < Fintype.card J`, there exists a set function
`ψ : Set J → ℝ` (constructed as `sumHitIndicatorLe J l - hitIndicator X` for `X` of cardinality
`l + 1`) that is $l$-alternating on `Set.univ` yet not $(l + 1)$-alternating on `Set.univ`. -/
theorem exists_isKAlternatingOn_not_succ_of_lt_card {J : Type*} [Fintype J] {l : ℕ}
    (hl : 1 ≤ l) (hcard : l < Fintype.card J) :
    ∃ ψ : Set J → ℝ,
      IsKAlternatingOn Set.univ l ψ ∧ ¬ IsKAlternatingOn Set.univ (l + 1) ψ := by
  classical
  obtain ⟨X, -, hXcard⟩ :=
    Finset.exists_subset_card_eq (by simpa using Nat.succ_le_of_lt hcard : l + 1 ≤ Finset.univ.card)
  let ψ : Set J → ℝ := sumHitIndicatorLe J l - hitIndicator (X : Set J)
  refine ⟨ψ, ?_, ?_⟩
  · rw [isKAlternatingOn_iff_forall_Icc_isWeaklyKAlternatingOn isSetAlgebra_univ hl]
    intro k hk; rw [Finset.mem_Icc] at hk; rw [isWeaklyKAlternatingOn_iff]
    refine ⟨by simp [ψ], fun A₀ _ A_fam _ hdj ↦ ?_⟩
    by_cases hne : ∀ i, (A_fam i).Nonempty
    · rw [alternatingSum_sub]
      have h1 := alternatingSum_sumHitIndicatorLe_le_neg_one hk.1 hk.2 hdj hne
      have h2 : -1 ≤ alternatingSum (hitIndicator (X : Set J)) A₀ A_fam := by
        rw [alternatingSum_hitIndicator hk.1]; split_ifs <;> norm_num
      linarith
    · push Not at hne; obtain ⟨j, hj⟩ := hne
      rw [alternatingSum_eq_zero_of_eq_empty ψ A₀ hj]
  · intro hsucc
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    have hcardX : Fintype.card X = l + 1 := (Fintype.card_coe X).trans hXcard
    let e' : Fin (l + 1) ≃ X := (finCongr hcardX.symm).trans e
    let A_fam : Fin (l + 1) → Set J := fun i ↦ {(e' i : J)}
    have hdj : Pairwise (Disjoint on Fin.cons (∅ : Set J) A_fam) := by
      rw [pairwise_disjoint_cons_iff]
      refine ⟨fun _ ↦ by simp, fun i₁ i₂ hne ↦ ?_⟩
      dsimp only [Function.onFun, A_fam]; rw [Set.disjoint_singleton]
      exact fun heq ↦ hne (e'.injective (Subtype.ext heq))
    have hle := hsucc.alternatingSum_nonpos (Set.mem_univ (∅ : Set J))
      (A := A_fam) (fun _ ↦ Set.mem_univ _)
    have hval1 := alternatingSum_sumHitIndicatorLe_eq_zero_of_lt (Nat.lt_succ_self l) ∅ A_fam hdj
    have hval2 : alternatingSum (hitIndicator (X : Set J)) ∅ A_fam = -1 := by
      rw [alternatingSum_hitIndicator (by omega : 1 ≤ l + 1)]
      have hcond : Disjoint (∅ : Set J) (X : Set J) ∧
          ∀ i : Fin (l + 1), (A_fam i ∩ (X : Set J)).Nonempty :=
        ⟨by simp, fun i ↦ ⟨(e' i : J), rfl, Finset.mem_coe.mpr (e' i).2⟩⟩
      simp [hcond]
    rw [alternatingSum_sub, hval1, hval2] at hle; norm_num at hle

/-- Strict separation of the $k$-alternating hierarchy: for every `l ≥ 1`, there exist a finite
ground set `J` and a set function `ψ : Set J → ℝ` that is $l$-alternating on `Set.univ` yet not
$(l + 1)$-alternating on `Set.univ`. -/
theorem exists_isKAlternatingOn_not_succ {l : ℕ} (hl : 1 ≤ l) :
    ∃ (J : Type u) (_ : Fintype J) (ψ : Set J → ℝ),
      IsKAlternatingOn Set.univ l ψ ∧ ¬ IsKAlternatingOn Set.univ (l + 1) ψ := by
  let J := ULift.{u} (Fin (l + 1))
  obtain ⟨ψ, h1, h2⟩ := exists_isKAlternatingOn_not_succ_of_lt_card (J := J) hl (by simp [J])
  exact ⟨J, inferInstance, ψ, h1, h2⟩

end WeaklyAlternating

end Papers.arxiv_2406_04728
