module

/- Source paper attribution (adapted work):
   Adapted from: Kaimei Huang, Zhicong Lin, and Sherry H. F. Yan,
   "On a conjecture concerning the r-Euler-Mahonian statistic on permutations",
   arXiv:2408.04185 (https://arxiv.org/abs/2408.04185) and J. Combin. Theory Ser. A
   213 (2025), 106008 (https://doi.org/10.1016/j.jcta.2025.106008).
   Copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.Words.Standardization
public import TauCeti.Data.Finset.Inversions

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Section 1: Permutation Statistics and $r$-Euler-Mahonian Equidistribution

This module formalizes the permutation statistics from Section 1 of
`main.tex` on `Equiv.Perm (Fin n)` (using 0-indexed `0, ..., n - 1`
in correspondence with 1-indexed `1, ..., n`):

1. **Inversions and Denert's statistic**: `invCount`, `subword`, and `denert`, together with
   the exact bridge `wordInvCount_subword` identifying `Finset.inversions` with
   `List.wordInvCount` on extracted subwords.
2. **Rawlings's $r$-descent and $r$-major statistics**: `IsRDescentAt`, `rDescentSet`,
   `rDescentCount`, `rInvSet`, and `rMajorIndex`, with $r = 1$ reduction to
   `descentCount`/`majorIndex` and $r \ge n$ reduction to `0`/`invCount`.
3. **Liu's $r$-level Denert and $r$-level excedance statistics**: `IsRExcedancePlace`,
   `rExcedancePlaces`, `rExcedanceLetters`, `rNonExcedancePlaces`, `rDenert`,
   `IsRLevelExcedanceAt`, `rExcedanceSet`, and `rExcedanceCount`, with $r = 1$ reduction,
   $r > n$ reduction to `invCount`, the bound `rExcedanceCount_le_card_rExcedancePlaces`,
   running $n = 9$ examples, and $r = n = 3$ counterexamples separating `rDenert` from
   `invCount`.
4. **Euler-Mahonian and $r$-Euler-Mahonian equidistribution**: `IsREulerMahonian` and
   `IsEulerMahonian`, with equivalences to bivariate generating-polynomial identities
   over arbitrary commutative semirings and general additive-monoid sums.

## Main declarations

- `invCount`, `subword`, `wordInvCount_subword`, `denert`, `denert_eq_wordInvCount`.
- `IsRDescentAt`, `rDescentSet`, `rDescentCount`, `rInvSet`, `rMajorIndex`,
  `rMajorIndex_one`, `rMajorIndex_eq_invCount_of_le`.
- `IsRExcedancePlace`, `rExcedancePlaces`, `rExcedanceLetters`, `rNonExcedancePlaces`,
  `rDenert`, `rDenert_one`, `rDenert_eq_invCount_of_lt`, `IsRLevelExcedanceAt`,
  `rExcedanceSet`, `rExcedanceCount`, `rExcedanceCount_one`,
  `rExcedanceCount_le_card_rExcedancePlaces`.
- `IsREulerMahonian`, `isREulerMahonian_iff_sum_pow`, `IsEulerMahonian`,
  `isEulerMahonian_iff_sum_pow`.
- `fin9_running_example_stats`, `perm132_rDenert_three_ne_invCount`,
  `perm312_rDenert_three_ne_invCount`.

## Source correspondence

- `main.tex` (Section 1, lines 103–239):
  - Inversion number, Denert's statistic, $r$-descent, $r$-major index, $r$-level Denert's
    statistic, $r$-level excedance number, and $r$-Euler-Mahonian equidistribution.
  - Running example $\pi = 475398216 \in \mathfrak{S}_9$ (lines 114, 155–164, 181–187, 198,
    213–220, 224–225).

## Formalization Notes

- Lines 222 and 830–832 claim that $\mathrm{den}_r(\pi) = \mathrm{inv}(\pi)$ whenever $r \ge n$.
  At $r = n = 3$, $\pi = 132$ (`perm132_rDenert_three_ne_invCount`) has $\mathrm{den}_3 = 2 \ne 1 =
  \mathrm{inv}$ and $\pi = 312$ (`perm312_rDenert_three_ne_invCount`) has $\mathrm{den}_3 = 1 \ne 2
  = \mathrm{inv}$. The identity holds for all $r > n$ (`rDenert_eq_invCount_of_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

section InversionsAndSubwords

variable {n : ℕ}

/-- Filter-cardinality expression for `(s.inversions f).card` on `Fin n`, suitable for kernel
evaluation. -/
theorem card_inversions_eq_card_filter (f : Fin n → Fin n) (s : Finset (Fin n)) :
    (s.inversions f).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 ∧ f p.2 < f p.1).card := by
  congr 1
  ext p
  simp [Finset.mem_inversions]

/-- The inversion number $\mathrm{inv}(\sigma)$ of a permutation $\sigma \in \mathfrak{S}_n$,
counting pairs `(i, j)` with `i < j` and `σ j < σ i`. -/
def invCount (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.inversions σ).card

theorem invCount_def (σ : Perm (Fin n)) :
    (invCount σ) = (Finset.univ.inversions σ).card :=
  rfl

theorem invCount_eq_card_filter (σ : Perm (Fin n)) :
    (invCount σ) = (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [invCount_def, Finset.inversions_univ]

@[simp, grind =]
theorem invCount_zero (σ : Perm (Fin 0)) : (invCount σ) = 0 := by
  simp [invCount_def]

@[simp, grind =]
theorem invCount_finOne (σ : Perm (Fin 1)) : (invCount σ) = 0 := by
  have hsub : Finset.univ.inversions σ = ∅ := by
    ext ⟨i, j⟩
    simp [Fin.eq_zero i, Fin.eq_zero j]
  rw [invCount_def, hsub, Finset.card_empty]

variable (n) in
@[simp, grind =]
theorem invCount_perm_one : (invCount (1 : Perm (Fin n))) = 0 := by
  simp [invCount_def, Finset.inversions_eq_empty_of_monotone monotone_id]

/-- The subword of `σ : Perm (Fin n)` obtained by reading the values `σ i` at positions `i ∈ S`
in increasing index order. -/
def subword (σ : Perm (Fin n)) (S : Finset (Fin n)) : List (Fin n) :=
  (S.sort (· ≤ ·)).map σ

theorem subword_def (σ : Perm (Fin n)) (S : Finset (Fin n)) :
    (subword σ) S = (S.sort (· ≤ ·)).map σ :=
  rfl

@[simp, grind =]
theorem length_subword (σ : Perm (Fin n)) (S : Finset (Fin n)) :
    ((subword σ) S).length = S.card := by
  rw [subword_def, List.length_map, Finset.length_sort]

/-- The word inversion number of `(subword σ) S` equals `(S.inversions σ).card`. -/
theorem wordInvCount_subword (σ : Perm (Fin n)) (S : Finset (Fin n)) :
    ((subword σ) S).wordInvCount = (S.inversions σ).card := by
  rw [List.wordInvCount_def, List.wordInversions_def]
  let f : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have hlen : ((subword σ) S).length = S.card := (length_subword σ) S
  have hget : ∀ i : Fin ((subword σ) S).length,
      ((subword σ) S)[i.val] = σ (f (i.cast hlen)) := by
    intro i
    simp only [subword_def, List.getElem_map]
    rfl
  refine Finset.card_bij
    (fun p _ ↦ (f (p.1.cast hlen), f (p.2.cast hlen))) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_inversions] at hp
    rw [Finset.mem_inversions]
    refine ⟨Finset.orderEmbOfFin_mem S rfl _, Finset.orderEmbOfFin_mem S rfl _,
      f.strictMono (Fin.cast_strictMono hlen hp.2.2.1), ?_⟩
    have hij := hp.2.2.2
    simp only [List.get_eq_getElem] at hij
    simpa only [← hget] using hij
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext
      (Fin.ext (by simpa using congrArg Fin.val (f.injective h.1)))
      (Fin.ext (by simpa using congrArg Fin.val (f.injective h.2)))
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_inversions] at hp
    rcases hp with ⟨ha, hb, hab, hσ⟩
    have ha' : a ∈ Set.range f := by
      simpa only [f, Finset.range_orderEmbOfFin] using Finset.mem_coe.mpr ha
    have hb' : b ∈ Set.range f := by
      simpa only [f, Finset.range_orderEmbOfFin] using Finset.mem_coe.mpr hb
    obtain ⟨ia, rfl⟩ := ha'
    obtain ⟨ib, rfl⟩ := hb'
    refine ⟨(ia.cast hlen.symm, ib.cast hlen.symm), ?_, Prod.ext rfl rfl⟩
    rw [Finset.mem_inversions]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _,
      Fin.cast_strictMono hlen.symm (f.lt_iff_lt.mp hab), ?_⟩
    simp only [List.get_eq_getElem, hget]
    exact hσ

end InversionsAndSubwords

section DenertStatistic

variable {n : ℕ}

attribute [local instance] instDecidablePredIsExcedanceAt

/-- Denert's statistic $\mathrm{den}(\sigma) = \sum_{i \in \mathrm{Excp}(\sigma)} (i + 1) +
\mathrm{inv}(\mathrm{Exc}(\sigma)) + \mathrm{inv}(\mathrm{Nexc}(\sigma))$ on `Perm (Fin n)`. -/
def denert (σ : Perm (Fin n)) : ℕ :=
  (∑ i ∈ σ.excedanceSet, ((i : ℕ) + 1)) +
    (σ.excedanceSet.inversions σ).card + (σ.excedanceSetᶜ.inversions σ).card

theorem denert_def (σ : Perm (Fin n)) :
    (denert σ) = (∑ i ∈ σ.excedanceSet, ((i : ℕ) + 1)) +
      (σ.excedanceSet.inversions σ).card + (σ.excedanceSetᶜ.inversions σ).card :=
  rfl

/-- Word-inversion expansion of `denert`. -/
theorem denert_eq_wordInvCount (σ : Perm (Fin n)) :
    (denert σ) = (∑ i ∈ σ.excedanceSet, ((i : ℕ) + 1)) +
      ((subword σ) σ.excedanceSet).wordInvCount +
      ((subword σ) σ.excedanceSetᶜ).wordInvCount := by
  rw [denert_def, wordInvCount_subword, wordInvCount_subword]

@[simp, grind =]
theorem denert_zero (σ : Perm (Fin 0)) : (denert σ) = 0 := by
  simp [denert_def]

@[simp, grind =]
theorem denert_finOne (σ : Perm (Fin 1)) : (denert σ) = 0 := by
  have hexc : σ.excedanceSet = ∅ := by
    ext i
    simp [Fin.eq_zero i]
  have hc : σ.excedanceSetᶜ.inversions σ = ∅ := by
    ext ⟨i, j⟩
    simp [Fin.eq_zero i, Fin.eq_zero j]
  rw [denert_def, hc, hexc]
  simp

variable (n) in
@[simp, grind =]
theorem denert_perm_one : (denert (1 : Perm (Fin n))) = 0 := by
  simp [denert_def, Finset.inversions_eq_empty_of_monotone monotone_id]

end DenertStatistic

section RDescentAndRMajor

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has an $r$-descent at position `i : Fin n` if
`i + 1 < n` and `(σ (i + 1) : ℕ) + r ≤ (σ i : ℕ)`. -/
def IsRDescentAt (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  ∃ h : (i : ℕ) + 1 < n, (σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + r ≤ (σ i : ℕ)

@[simp, grind =]
theorem isRDescentAt_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    (IsRDescentAt σ) r i ↔ ∃ h : (i : ℕ) + 1 < n, (σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + r ≤ (σ i : ℕ) :=
  Iff.rfl

/-- Computable decidability of `IsRDescentAt`. -/
@[instance_reducible]
def instDecidablePredIsRDescentAt (σ : Perm (Fin n)) (r : ℕ) :
    DecidablePred ((IsRDescentAt σ) r) :=
  fun i ↦ inferInstanceAs
    (Decidable (∃ h : (i : ℕ) + 1 < n, (σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + r ≤ (σ i : ℕ)))

attribute [local instance] instDecidablePredIsRDescentAt

@[grind =]
theorem isRDescentAt_one_iff (σ : Perm (Fin n)) (i : Fin n) :
    (IsRDescentAt σ) 1 i ↔ σ.IsDescentAt i := by
  simp only [isRDescentAt_iff, isDescentAt_iff, Fin.lt_def]
  exact ⟨fun ⟨h, hle⟩ ↦ ⟨h, by omega⟩, fun ⟨h, hlt⟩ ↦ ⟨h, by omega⟩⟩

/-- The $r$-descent finset $\mathrm{rDes}(\sigma) = \{i \mid \sigma_{i+1} + r \le \sigma_i\}$
of a permutation $\sigma \in \mathfrak{S}_n$. -/
def rDescentSet (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred ((IsRDescentAt σ) r) := instDecidablePredIsRDescentAt σ r
  Finset.univ.filter ((IsRDescentAt σ) r)

theorem rDescentSet_def (σ : Perm (Fin n)) (r : ℕ) :
    (rDescentSet σ) r = Finset.univ.filter ((IsRDescentAt σ) r) :=
  rfl

@[simp, grind =]
theorem mem_rDescentSet_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ (rDescentSet σ) r ↔ (IsRDescentAt σ) r i := by
  simp [rDescentSet_def]

theorem castSucc_mem_rDescentSet_iff (σ : Perm (Fin (n + 1))) (r : ℕ) (j : Fin n) :
    j.castSucc ∈ (rDescentSet σ) r ↔ (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ) := by
  simp only [mem_rDescentSet_iff, isRDescentAt_iff, Fin.val_castSucc]
  exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨Nat.succ_lt_succ j.isLt, hle⟩⟩

theorem not_mem_rDescentSet_last (σ : Perm (Fin (n + 1))) (r : ℕ) :
    Fin.last n ∉ (rDescentSet σ) r := by
  simp [Fin.val_last]

@[simp, grind =]
theorem rDescentSet_one (σ : Perm (Fin n)) : (rDescentSet σ) 1 = σ.descentSet := by
  ext i
  simp [mem_descentSet_iff]

theorem rDescentSet_eq_empty_of_le (σ : Perm (Fin n)) {r : ℕ} (hr : n ≤ r) :
    (rDescentSet σ) r = ∅ := by
  ext i
  simp only [mem_rDescentSet_iff, isRDescentAt_iff, Finset.notMem_empty, iff_false, not_exists]
  intro h
  have hlt : (σ i : ℕ) < n := (σ i).isLt
  omega

@[simp, grind =]
theorem rDescentSet_zero (σ : Perm (Fin 0)) (r : ℕ) : (rDescentSet σ) r = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =]
theorem rDescentSet_finOne (σ : Perm (Fin 1)) (r : ℕ) : (rDescentSet σ) r = ∅ := by
  have hlt : ∀ i : Fin 1, ¬ ((i : ℕ) + 1 < 1) := fun i h ↦ by
    have hi := i.isLt
    omega
  ext i
  rw [mem_rDescentSet_iff, isRDescentAt_iff]
  exact ⟨fun ⟨h, _⟩ ↦ absurd h (hlt i), fun h ↦ absurd h (Finset.notMem_empty i)⟩

variable (n) in
@[simp, grind =]
theorem rDescentSet_perm_one {r : ℕ} (hr : 1 ≤ r) : (rDescentSet (1 : Perm (Fin n))) r = ∅ := by
  ext i
  simp only [mem_rDescentSet_iff, isRDescentAt_iff, Perm.one_apply, Finset.notMem_empty, iff_false,
    not_exists]
  intro h
  have hval : (⟨(i : ℕ) + 1, h⟩ : Fin n).val = (i : ℕ) + 1 := rfl
  omega

/-- The $r$-descent number $\mathrm{rdes}(\sigma) = \lvert \mathrm{rDes}(\sigma) \rvert$. -/
def rDescentCount (σ : Perm (Fin n)) (r : ℕ) : ℕ :=
  ((rDescentSet σ) r).card

theorem rDescentCount_def (σ : Perm (Fin n)) (r : ℕ) :
    (rDescentCount σ) r = ((rDescentSet σ) r).card :=
  rfl

theorem rDescentCount_succ_eq_card_filter (σ : Perm (Fin (n + 1))) (r : ℕ) :
    (rDescentCount σ) r =
      (Finset.univ.filter fun j : Fin n ↦ (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ)).card := by
  rw [rDescentCount_def]
  have hset : (rDescentSet σ) r =
      (Finset.univ.filter fun j : Fin n ↦ (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ)).map
        Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.val_last]
    · rw [castSucc_mem_rDescentSet_iff]; simp
  rw [hset, Finset.card_map]

@[simp, grind =]
theorem rDescentCount_one (σ : Perm (Fin n)) : (rDescentCount σ) 1 = σ.descentCount := by
  simp [rDescentCount_def, descentCount_def]

theorem rDescentCount_eq_zero_of_le (σ : Perm (Fin n)) {r : ℕ} (hr : n ≤ r) :
    (rDescentCount σ) r = 0 := by
  simp [rDescentCount_def, rDescentSet_eq_empty_of_le σ hr]

@[simp, grind =]
theorem rDescentCount_zero (σ : Perm (Fin 0)) (r : ℕ) : (rDescentCount σ) r = 0 := by
  simp [rDescentCount_def]

@[simp, grind =]
theorem rDescentCount_finOne (σ : Perm (Fin 1)) (r : ℕ) : (rDescentCount σ) r = 0 := by
  simp [rDescentCount_def]

variable (n) in
@[simp, grind =]
theorem rDescentCount_perm_one {r : ℕ} (hr : 1 ≤ r) : (rDescentCount (1 : Perm (Fin n))) r = 0 := by
  simp [rDescentCount_def, rDescentSet_perm_one n hr]

/-- The $r$-inversion finset $\mathrm{rInv}(\sigma) =
\{(i, j) \in \mathrm{Inv}(\sigma) \mid \sigma_i < \sigma_j + r\}$. -/
def rInvSet (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ.inversions σ).filter fun p ↦ (σ p.1 : ℕ) < (σ p.2 : ℕ) + r

theorem rInvSet_def (σ : Perm (Fin n)) (r : ℕ) :
    (rInvSet σ) r =
      (Finset.univ.inversions σ).filter fun p ↦ (σ p.1 : ℕ) < (σ p.2 : ℕ) + r :=
  rfl

@[simp, grind =]
theorem mem_rInvSet_iff (σ : Perm (Fin n)) (r : ℕ) (p : Fin n × Fin n) :
    p ∈ (rInvSet σ) r ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ (σ p.1 : ℕ) < (σ p.2 : ℕ) + r := by
  simp [rInvSet_def, Finset.mem_inversions, and_assoc]

@[simp, grind =]
theorem rInvSet_one (σ : Perm (Fin n)) : (rInvSet σ) 1 = ∅ := by
  ext p
  simp only [mem_rInvSet_iff, Fin.lt_def, Finset.notMem_empty, iff_false, not_and]
  intro _ h1 h2
  omega

theorem rInvSet_eq_inversions_of_le (σ : Perm (Fin n)) {r : ℕ} (hr : n ≤ r) :
    (rInvSet σ) r = Finset.univ.inversions σ := by
  rw [rInvSet_def, Finset.filter_eq_self]
  intro p _
  have hlt : (σ p.1 : ℕ) < n := (σ p.1).isLt
  omega

/-- Rawlings's $r$-major index $\mathrm{rmaj}(\sigma) =
\sum_{i \in \mathrm{rDes}(\sigma)} (i + 1) + \lvert \mathrm{rInv}(\sigma) \rvert$. -/
def rMajorIndex (σ : Perm (Fin n)) (r : ℕ) : ℕ :=
  (∑ i ∈ (rDescentSet σ) r, ((i : ℕ) + 1)) + ((rInvSet σ) r).card

theorem rMajorIndex_def (σ : Perm (Fin n)) (r : ℕ) :
    (rMajorIndex σ) r = (∑ i ∈ (rDescentSet σ) r, ((i : ℕ) + 1)) + ((rInvSet σ) r).card :=
  rfl

@[simp, grind =]
theorem rMajorIndex_one (σ : Perm (Fin n)) : (rMajorIndex σ) 1 = σ.majorIndex := by
  simp [rMajorIndex_def, majorIndex_def]

theorem rMajorIndex_eq_invCount_of_le (σ : Perm (Fin n)) {r : ℕ} (hr : n ≤ r) :
    (rMajorIndex σ) r = (invCount σ) := by
  rw [rMajorIndex_def, rDescentSet_eq_empty_of_le σ hr, rInvSet_eq_inversions_of_le σ hr,
    Finset.sum_empty, zero_add, invCount_def]

@[simp, grind =]
theorem rMajorIndex_zero (σ : Perm (Fin 0)) (r : ℕ) : (rMajorIndex σ) r = 0 := by
  simp [rMajorIndex_def, rInvSet_def]

@[simp, grind =]
theorem rMajorIndex_finOne (σ : Perm (Fin 1)) (r : ℕ) : (rMajorIndex σ) r = 0 := by
  have hinv : (rInvSet σ) r = ∅ := by
    ext ⟨i, j⟩
    simp [Fin.eq_zero i, Fin.eq_zero j]
  simp [rMajorIndex_def, hinv]

variable (n) in
@[simp, grind =]
theorem rMajorIndex_perm_one {r : ℕ} (hr : 1 ≤ r) : (rMajorIndex (1 : Perm (Fin n))) r = 0 := by
  simp [rMajorIndex_def, hr, rInvSet_def, Finset.inversions_eq_empty_of_monotone monotone_id]

end RDescentAndRMajor

section RLevelExcedanceAndDenert

variable {n : ℕ}

/-- Position `i : Fin n` is an $r$-level excedance place of `σ : Perm (Fin n)` when `i < σ i` and
`r ≤ (σ i : ℕ) + 1` (i.e., `σ_{i+1} ≥ r` in 1-indexed notation). -/
def IsRExcedancePlace (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  i < σ i ∧ r ≤ (σ i : ℕ) + 1

@[simp, grind =]
theorem isRExcedancePlace_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    (IsRExcedancePlace σ) r i ↔ i < σ i ∧ r ≤ (σ i : ℕ) + 1 :=
  Iff.rfl

/-- Computable decidability of `IsRExcedancePlace`. -/
@[instance_reducible]
def instDecidablePredIsRExcedancePlace (σ : Perm (Fin n)) (r : ℕ) :
    DecidablePred ((IsRExcedancePlace σ) r) :=
  fun i ↦ inferInstanceAs (Decidable (i < σ i ∧ r ≤ (σ i : ℕ) + 1))

attribute [local instance] instDecidablePredIsRExcedancePlace

@[grind =]
theorem isRExcedancePlace_one_iff (σ : Perm (Fin n)) (i : Fin n) :
    (IsRExcedancePlace σ) 1 i ↔ σ.IsExcedanceAt i := by
  simp [isRExcedancePlace_iff, isExcedanceAt_iff]

/-- The finset $\mathrm{Excp}_r(\sigma)$ of $r$-level excedance places of `σ : Perm (Fin n)`. -/
def rExcedancePlaces (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred ((IsRExcedancePlace σ) r) := instDecidablePredIsRExcedancePlace σ r
  Finset.univ.filter ((IsRExcedancePlace σ) r)

theorem rExcedancePlaces_def (σ : Perm (Fin n)) (r : ℕ) :
    (rExcedancePlaces σ) r = Finset.univ.filter ((IsRExcedancePlace σ) r) :=
  rfl

@[simp, grind =]
theorem mem_rExcedancePlaces_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ (rExcedancePlaces σ) r ↔ i < σ i ∧ r ≤ (σ i : ℕ) + 1 := by
  simp [rExcedancePlaces_def]

theorem not_mem_rExcedancePlaces_last (σ : Perm (Fin (n + 1))) (r : ℕ) :
    Fin.last n ∉ (rExcedancePlaces σ) r := by
  simp [not_lt_of_ge (Fin.le_last _)]

@[simp, grind =]
theorem rExcedancePlaces_one (σ : Perm (Fin n)) :
    (rExcedancePlaces σ) 1 = σ.excedanceSet := by
  ext i
  simp [mem_excedanceSet_iff]

theorem rExcedancePlaces_eq_empty_of_lt (σ : Perm (Fin n)) {r : ℕ} (hr : n < r) :
    (rExcedancePlaces σ) r = ∅ := by
  ext i
  simp only [mem_rExcedancePlaces_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hle
  have hlt : (σ i : ℕ) < n := (σ i).isLt
  omega

/-- The finset $\mathrm{Excl}_r(\sigma)$ of $r$-level excedance letters of `σ : Perm (Fin n)`. -/
def rExcedanceLetters (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  ((rExcedancePlaces σ) r).image σ

theorem rExcedanceLetters_def (σ : Perm (Fin n)) (r : ℕ) :
    (rExcedanceLetters σ) r = ((rExcedancePlaces σ) r).image σ :=
  rfl

@[simp, grind =]
theorem mem_rExcedanceLetters_iff (σ : Perm (Fin n)) (r : ℕ) (v : Fin n) :
    v ∈ (rExcedanceLetters σ) r ↔ σ.symm v < v ∧ r ≤ (v : ℕ) + 1 := by
  simp only [rExcedanceLetters_def, Finset.mem_image, mem_rExcedancePlaces_iff]
  constructor
  · rintro ⟨i, ⟨hi, hr⟩, rfl⟩
    simpa [Equiv.symm_apply_apply] using ⟨hi, hr⟩
  · rintro ⟨hv, hr⟩
    exact ⟨σ.symm v, by simpa [Equiv.apply_symm_apply] using ⟨hv, hr⟩, σ.apply_symm_apply v⟩

@[simp, grind =]
theorem card_rExcedanceLetters (σ : Perm (Fin n)) (r : ℕ) :
    ((rExcedanceLetters σ) r).card = ((rExcedancePlaces σ) r).card :=
  Finset.card_image_of_injective _ σ.injective

theorem le_of_mem_rExcedanceLetters {σ : Perm (Fin n)} {r : ℕ} {v : Fin n}
    (hv : v ∈ (rExcedanceLetters σ) r) : r ≤ (v : ℕ) + 1 :=
  ((mem_rExcedanceLetters_iff σ r v).mp hv).2

/-- The finset $\mathrm{Nexcp}_r(\sigma)$ of non-$r$-level excedance places of
`σ : Perm (Fin n)`. -/
def rNonExcedancePlaces (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  ((rExcedancePlaces σ) r)ᶜ

theorem rNonExcedancePlaces_def (σ : Perm (Fin n)) (r : ℕ) :
    (rNonExcedancePlaces σ) r = ((rExcedancePlaces σ) r)ᶜ :=
  rfl

@[simp, grind =]
theorem mem_rNonExcedancePlaces_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ (rNonExcedancePlaces σ) r ↔ ¬ (i < σ i ∧ r ≤ (σ i : ℕ) + 1) := by
  simp [rNonExcedancePlaces_def]

/-- Liu's $r$-level Denert statistic $\mathrm{den}_r(\sigma) =
\sum_{i \in \mathrm{Excp}_r(\sigma)} (i + 1) + \mathrm{inv}(\mathrm{Exc}_r(\sigma)) +
\mathrm{inv}(\mathrm{Nexc}_r(\sigma))$ on `Perm (Fin n)`. -/
def rDenert (σ : Perm (Fin n)) (r : ℕ) : ℕ :=
  (∑ i ∈ (rExcedancePlaces σ) r, ((i : ℕ) + 1)) +
    (((rExcedancePlaces σ) r).inversions σ).card +
    (((rNonExcedancePlaces σ) r).inversions σ).card

theorem rDenert_def (σ : Perm (Fin n)) (r : ℕ) :
    (rDenert σ) r = (∑ i ∈ (rExcedancePlaces σ) r, ((i : ℕ) + 1)) +
      (((rExcedancePlaces σ) r).inversions σ).card +
      (((rNonExcedancePlaces σ) r).inversions σ).card :=
  rfl

theorem rDenert_eq_wordInvCount (σ : Perm (Fin n)) (r : ℕ) :
    (rDenert σ) r = (∑ i ∈ (rExcedancePlaces σ) r, ((i : ℕ) + 1)) +
      ((subword σ) ((rExcedancePlaces σ) r)).wordInvCount +
      ((subword σ) ((rNonExcedancePlaces σ) r)).wordInvCount := by
  rw [rDenert_def, wordInvCount_subword, wordInvCount_subword]

@[simp, grind =]
theorem rDenert_one (σ : Perm (Fin n)) : (rDenert σ) 1 = (denert σ) := by
  simp [rDenert_def, denert_def, rNonExcedancePlaces_def]

theorem rDenert_eq_invCount_of_lt (σ : Perm (Fin n)) {r : ℕ} (hr : n < r) :
    (rDenert σ) r = (invCount σ) := by
  have he : (rExcedancePlaces σ) r = ∅ := (rExcedancePlaces_eq_empty_of_lt σ) hr
  have hc : (rNonExcedancePlaces σ) r = Finset.univ := by simp [rNonExcedancePlaces_def, he]
  rw [rDenert_def, he, hc]
  simp [invCount_def]

@[simp, grind =]
theorem rDenert_zero (σ : Perm (Fin 0)) (r : ℕ) : (rDenert σ) r = 0 := by
  have he : (rExcedancePlaces σ) r = ∅ := Finset.eq_empty_of_isEmpty _
  have hnc : (rNonExcedancePlaces σ) r = ∅ := Finset.eq_empty_of_isEmpty _
  rw [rDenert_def, he, hnc]
  simp

@[simp, grind =]
theorem rDenert_finOne (σ : Perm (Fin 1)) (r : ℕ) : (rDenert σ) r = 0 := by
  have he : (rExcedancePlaces σ) r = ∅ := by
    ext i
    simp [Fin.eq_zero i]
  have hnc : (((rNonExcedancePlaces σ) r).inversions σ) = ∅ := by
    ext ⟨i, j⟩
    simp [Fin.eq_zero i, Fin.eq_zero j]
  rw [rDenert_def, he, hnc]
  simp

variable (n) in
@[simp, grind =]
theorem rDenert_perm_one (r : ℕ) : (rDenert (1 : Perm (Fin n))) r = 0 := by
  have he : (rExcedancePlaces (1 : Perm (Fin n))) r = ∅ := by
    ext i
    simp
  simp [rDenert_def, he, rNonExcedancePlaces_def,
    Finset.inversions_eq_empty_of_monotone monotone_id]

/-- Position `i : Fin n` contributes to $\mathrm{exc}_r(\sigma)$ when `i < σ i` and
`r ≤ (i : ℕ) + 1` (i.e., `σ_i > i ≥ r` in 1-indexed notation). -/
def IsRLevelExcedanceAt (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  i < σ i ∧ r ≤ (i : ℕ) + 1

@[simp, grind =]
theorem isRLevelExcedanceAt_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    (IsRLevelExcedanceAt σ) r i ↔ i < σ i ∧ r ≤ (i : ℕ) + 1 :=
  Iff.rfl

/-- Computable decidability of `IsRLevelExcedanceAt`. -/
@[instance_reducible]
def instDecidablePredIsRLevelExcedanceAt (σ : Perm (Fin n)) (r : ℕ) :
    DecidablePred ((IsRLevelExcedanceAt σ) r) :=
  fun i ↦ inferInstanceAs (Decidable (i < σ i ∧ r ≤ (i : ℕ) + 1))

attribute [local instance] instDecidablePredIsRLevelExcedanceAt

/-- The finset `{i : Fin n | i < σ i ∧ r ≤ (i : ℕ) + 1}` counted by $\mathrm{exc}_r(\sigma)$. -/
def rExcedanceSet (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred ((IsRLevelExcedanceAt σ) r) := instDecidablePredIsRLevelExcedanceAt σ r
  Finset.univ.filter ((IsRLevelExcedanceAt σ) r)

theorem rExcedanceSet_def (σ : Perm (Fin n)) (r : ℕ) :
    (rExcedanceSet σ) r = Finset.univ.filter ((IsRLevelExcedanceAt σ) r) :=
  rfl

@[simp, grind =]
theorem mem_rExcedanceSet_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ (rExcedanceSet σ) r ↔ i < σ i ∧ r ≤ (i : ℕ) + 1 := by
  simp [rExcedanceSet_def]

theorem rExcedanceSet_subset_rExcedancePlaces (σ : Perm (Fin n)) (r : ℕ) :
    (rExcedanceSet σ) r ⊆ (rExcedancePlaces σ) r := by
  intro i hi
  rw [mem_rExcedanceSet_iff] at hi
  rw [mem_rExcedancePlaces_iff]
  exact ⟨hi.1, le_trans hi.2 (Nat.add_le_add_right hi.1.le 1)⟩

@[simp, grind =]
theorem rExcedanceSet_one (σ : Perm (Fin n)) : (rExcedanceSet σ) 1 = σ.excedanceSet := by
  ext i
  simp [mem_excedanceSet_iff]

theorem rExcedanceSet_eq_empty_of_le (σ : Perm (Fin n)) {r : ℕ} (hr : n ≤ r) :
    (rExcedanceSet σ) r = ∅ := by
  ext i
  simp only [mem_rExcedanceSet_iff, Fin.lt_def, Finset.notMem_empty, iff_false, not_and]
  intro hlt hle
  have hi : (σ i : ℕ) < n := (σ i).isLt
  omega

/-- Liu's $r$-level excedance number $\mathrm{exc}_r(\sigma) = \lvert \{i \mid \sigma_i > i \ge r\}
\rvert$. -/
def rExcedanceCount (σ : Perm (Fin n)) (r : ℕ) : ℕ :=
  ((rExcedanceSet σ) r).card

theorem rExcedanceCount_def (σ : Perm (Fin n)) (r : ℕ) :
    (rExcedanceCount σ) r = ((rExcedanceSet σ) r).card :=
  rfl

@[simp, grind =]
theorem rExcedanceCount_one (σ : Perm (Fin n)) : (rExcedanceCount σ) 1 = σ.excedanceCount := by
  simp [rExcedanceCount_def, excedanceCount_def]

theorem rExcedanceCount_eq_zero_of_le (σ : Perm (Fin n)) {r : ℕ} (hr : n ≤ r) :
    (rExcedanceCount σ) r = 0 := by
  simp [rExcedanceCount_def, rExcedanceSet_eq_empty_of_le σ hr]

/-- The bound $\mathrm{exc}_r(\sigma) \le \lvert \mathrm{Exc}_r(\sigma) \rvert$. -/
theorem rExcedanceCount_le_card_rExcedancePlaces (σ : Perm (Fin n)) (r : ℕ) :
    (rExcedanceCount σ) r ≤ ((rExcedancePlaces σ) r).card :=
  Finset.card_le_card ((rExcedanceSet_subset_rExcedancePlaces σ) r)

@[simp, grind =]
theorem rExcedanceCount_zero (σ : Perm (Fin 0)) (r : ℕ) : (rExcedanceCount σ) r = 0 := by
  simp [rExcedanceCount_def, rExcedanceSet_def]

@[simp, grind =]
theorem rExcedanceCount_finOne (σ : Perm (Fin 1)) (r : ℕ) : (rExcedanceCount σ) r = 0 := by
  have he : (rExcedanceSet σ) r = ∅ := by
    ext i
    simp [Fin.eq_zero i]
  simp [rExcedanceCount_def, he]

variable (n) in
@[simp, grind =]
theorem rExcedanceCount_perm_one (r : ℕ) : (rExcedanceCount (1 : Perm (Fin n))) r = 0 := by
  have he : (rExcedanceSet (1 : Perm (Fin n))) r = ∅ := by
    ext i
    simp
  simp [rExcedanceCount_def, he]

end RLevelExcedanceAndDenert

section EulerMahonian

/-- A pair `(st₁, st₂)` of permutation statistics is *$r$-Euler-Mahonian* if `(st₁, st₂)` and
`(rDescentCount · r, rMajorIndex · r)` are equidistributed over `Perm (Fin n)` for every `n`. -/
def IsREulerMahonian (st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ) (r : ℕ) : Prop :=
  ∀ (n k m : ℕ),
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ st₁ σ = k ∧ st₂ σ = m).card =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦
        (rDescentCount σ) r = k ∧ (rMajorIndex σ) r = m).card

theorem isREulerMahonian_def (st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ) (r : ℕ) :
    IsREulerMahonian st₁ st₂ r ↔
      ∀ (n k m : ℕ),
        (Finset.univ.filter fun σ : Perm (Fin n) ↦ st₁ σ = k ∧ st₂ σ = m).card =
          (Finset.univ.filter fun σ : Perm (Fin n) ↦
            (rDescentCount σ) r = k ∧ (rMajorIndex σ) r = m).card :=
  Iff.rfl

/-- General additive-monoid sum identity from `IsREulerMahonian`. -/
theorem IsREulerMahonian.sum_eq {st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ} {r : ℕ}
    (h : IsREulerMahonian st₁ st₂ r) (n : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    ∑ σ : Perm (Fin n), f (st₁ σ) (st₂ σ) =
      ∑ σ : Perm (Fin n), f ((rDescentCount σ) r) ((rMajorIndex σ) r) := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.univ : Finset (Perm (Fin n))).image fun σ ↦ (st₁ σ, st₂ σ)) ∪
      ((Finset.univ : Finset (Perm (Fin n))).image
        fun σ ↦ ((rDescentCount σ) r, (rMajorIndex σ) r))
  have hLHS :
      (∑ σ : Perm (Fin n), f (st₁ σ) (st₂ σ)) =
        ∑ p ∈ S, (Finset.univ.filter fun σ : Perm (Fin n) ↦
          st₁ σ = p.1 ∧ st₂ σ = p.2).card • f p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ ↦ (st₁ σ, st₂ σ))
      (fun σ _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcongr : Finset.univ.filter (fun σ : Perm (Fin n) ↦ (st₁ σ, st₂ σ) = p) =
        Finset.univ.filter (fun σ : Perm (Fin n) ↦ st₁ σ = p.1 ∧ st₂ σ = p.2) := by
      ext σ; simp [Prod.ext_iff]
    rw [Finset.sum_congr rfl (g := fun _ ↦ f p.1 p.2) (fun σ hσ ↦ by
      have hp := (Finset.mem_filter.mp hσ).2
      rw [← hp]), Finset.sum_const, hcongr]
  have hRHS :
      (∑ σ : Perm (Fin n), f ((rDescentCount σ) r) ((rMajorIndex σ) r)) =
        ∑ p ∈ S, (Finset.univ.filter fun σ : Perm (Fin n) ↦
          (rDescentCount σ) r = p.1 ∧ (rMajorIndex σ) r = p.2).card • f p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ ↦ ((rDescentCount σ) r, (rMajorIndex σ) r))
      (fun σ _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcongr : Finset.univ.filter
          (fun σ : Perm (Fin n) ↦ ((rDescentCount σ) r, (rMajorIndex σ) r) = p) =
        Finset.univ.filter
          (fun σ : Perm (Fin n) ↦ (rDescentCount σ) r = p.1 ∧ (rMajorIndex σ) r = p.2) := by
      ext σ; simp [Prod.ext_iff]
    rw [Finset.sum_congr rfl (g := fun _ ↦ f p.1 p.2) (fun σ hσ ↦ by
      have hp := (Finset.mem_filter.mp hσ).2
      rw [← hp]), Finset.sum_const, hcongr]
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h n p.1 p.2]

/-- Characterization of `IsREulerMahonian` by arbitrary `AddCommMonoid`-valued sums. -/
theorem isREulerMahonian_iff_sum_eq (st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ) (r : ℕ) :
    IsREulerMahonian st₁ st₂ r ↔
      ∀ (n : ℕ) {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M),
        ∑ σ : Perm (Fin n), f (st₁ σ) (st₂ σ) =
          ∑ σ : Perm (Fin n), f ((rDescentCount σ) r) ((rMajorIndex σ) r) := by
  constructor
  · intro h n M _ f
    exact h.sum_eq n f
  · intro h n k m
    have hsum := h n (M := ℕ) (fun a b ↦ if a = k ∧ b = m then 1 else 0)
    simpa only [Finset.sum_boole, Nat.cast_id] using hsum

/-- Bivariate generating-polynomial identity from `IsREulerMahonian` over any commutative
semiring `R`. -/
theorem IsREulerMahonian.sum_pow {st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ} {r : ℕ}
    (h : IsREulerMahonian st₁ st₂ r) (n : ℕ) {R : Type*} [CommSemiring R] (t q : R) :
    ∑ σ : Perm (Fin n), t ^ st₁ σ * q ^ st₂ σ =
      ∑ σ : Perm (Fin n), t ^ (rDescentCount σ) r * q ^ (rMajorIndex σ) r :=
  h.sum_eq n (fun a b ↦ t ^ a * q ^ b)

/-- Characterization of `IsREulerMahonian` by the bivariate generating-polynomial identity
$\sum_{\sigma \in \mathfrak{S}_n} t^{\mathrm{st}_1(\sigma)} q^{\mathrm{st}_2(\sigma)} =
\sum_{\sigma \in \mathfrak{S}_n} t^{\mathrm{rdes}(\sigma)} q^{\mathrm{rmaj}(\sigma)}$
over commutative semirings in `Type`. -/
theorem isREulerMahonian_iff_sum_pow (st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ) (r : ℕ) :
    IsREulerMahonian st₁ st₂ r ↔
      ∀ (n : ℕ) {R : Type} [CommSemiring R] (t q : R),
        ∑ σ : Perm (Fin n), t ^ st₁ σ * q ^ st₂ σ =
          ∑ σ : Perm (Fin n), t ^ (rDescentCount σ) r * q ^ (rMajorIndex σ) r := by
  constructor
  · intro h n R _ t q
    exact h.sum_pow n t q
  · intro h n k m
    let T : Polynomial (Polynomial ℕ) := Polynomial.C Polynomial.X
    let Q : Polynomial (Polynomial ℕ) := Polynomial.X
    have hpoly := h n T Q
    have hcoeff := congrArg (fun p : Polynomial (Polynomial ℕ) ↦ (p.coeff m).coeff k) hpoly
    have hside (u v : Perm (Fin n) → ℕ) :
        ((∑ σ : Perm (Fin n), T ^ u σ * Q ^ v σ).coeff m).coeff k =
          (Finset.univ.filter fun σ : Perm (Fin n) ↦ u σ = k ∧ v σ = m).card := by
      have hterm (σ : Perm (Fin n)) :
          T ^ u σ * Q ^ v σ = Polynomial.C (Polynomial.X ^ u σ) * Polynomial.X ^ v σ := by
        simp only [T, Q, Polynomial.C_pow]
      simp_rw [hterm, ← Polynomial.lcoeff_apply, map_sum, Polynomial.lcoeff_apply,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases h1 : u σ = k <;> by_cases h2 : v σ = m <;>
        simp [Polynomial.coeff_X_pow, h1, h2, Ne.symm]
    rw [hside st₁ st₂, hside (fun σ ↦ (rDescentCount σ) r) (fun σ ↦ (rMajorIndex σ) r)] at hcoeff
    exact hcoeff

/-- A pair `(st₁, st₂)` is *Euler-Mahonian* when it is $1$-Euler-Mahonian. -/
def IsEulerMahonian (st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ) : Prop :=
  IsREulerMahonian st₁ st₂ 1

theorem isEulerMahonian_def (st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ) :
    IsEulerMahonian st₁ st₂ ↔ IsREulerMahonian st₁ st₂ 1 :=
  Iff.rfl

theorem IsEulerMahonian.sum_pow {st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ}
    (h : IsEulerMahonian st₁ st₂) (n : ℕ) {R : Type*} [CommSemiring R] (t q : R) :
    ∑ σ : Perm (Fin n), t ^ st₁ σ * q ^ st₂ σ =
      ∑ σ : Perm (Fin n), t ^ σ.descentCount * q ^ σ.majorIndex := by
  simpa only [rDescentCount_one, rMajorIndex_one] using IsREulerMahonian.sum_pow h n t q

theorem isEulerMahonian_iff_sum_pow (st₁ st₂ : ∀ {n : ℕ}, Perm (Fin n) → ℕ) :
    IsEulerMahonian st₁ st₂ ↔
      ∀ (n : ℕ) {R : Type} [CommSemiring R] (t q : R),
        ∑ σ : Perm (Fin n), t ^ st₁ σ * q ^ st₂ σ =
          ∑ σ : Perm (Fin n), t ^ σ.descentCount * q ^ σ.majorIndex := by
  rw [isEulerMahonian_def, isREulerMahonian_iff_sum_pow]
  simp only [rDescentCount_one, rMajorIndex_one]

end EulerMahonian

section Witnesses

/-- Verification of the paper's running example $\pi = 475398216 \in \mathfrak{S}_9$. -/
theorem fin9_running_example_stats :
    let π := (PatternPerm.ofList [4, 7, 5, 3, 9, 8, 2, 1, 6]
      (by decide) (by decide) (by decide)).perm
    π.descentCount = 5 ∧ π.majorIndex = 23 ∧ π.excedanceCount = 5 ∧ (denert π) = 22 ∧
      (rDescentCount π) 2 = 3 ∧ (rMajorIndex π) 2 = 16 ∧
      (rDenert π) 5 = 24 ∧ (rExcedanceCount π) 5 = 2 := by
  dsimp only
  rw [denert_def, rMajorIndex_def, rInvSet_def, rDenert_def,
    card_inversions_eq_card_filter, card_inversions_eq_card_filter,
    card_inversions_eq_card_filter, card_inversions_eq_card_filter]
  simp only [Finset.inversions_univ]
  decide

/-- Erratum witness for lines 222 and 830–832: at $r = n = 3$, $\pi = 132$ has
$\mathrm{den}_3(\pi) = 2 \ne 1 = \mathrm{inv}(\pi)$. -/
theorem perm132_rDenert_three_ne_invCount :
    (rDenert PatternPerm.perm132.perm) 3 = 2 ∧
      (invCount PatternPerm.perm132.perm) = 1 ∧
      (rDenert PatternPerm.perm132.perm) 3 ≠ (invCount PatternPerm.perm132.perm) := by
  rw [rDenert_def, invCount_eq_card_filter,
    card_inversions_eq_card_filter, card_inversions_eq_card_filter]
  decide

/-- Erratum witness for lines 222 and 830–832: at $r = n = 3$, $\pi = 312$ has
$\mathrm{den}_3(\pi) = 1 \ne 2 = \mathrm{inv}(\pi)$. -/
theorem perm312_rDenert_three_ne_invCount :
    (rDenert PatternPerm.perm312.perm) 3 = 1 ∧
      (invCount PatternPerm.perm312.perm) = 2 ∧
      (rDenert PatternPerm.perm312.perm) 3 ≠ (invCount PatternPerm.perm312.perm) := by
  rw [rDenert_def, invCount_eq_card_filter,
    card_inversions_eq_card_filter, card_inversions_eq_card_filter]
  decide

end Witnesses

end Papers.arxiv_2408_04185
