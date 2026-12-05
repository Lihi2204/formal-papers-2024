module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Kai Jin, Zelin Ye, "Simple
   $k$-crashing Plan with a Good Approximation Ratio", arXiv:2404.10514,
   https://arxiv.org/abs/2404.10514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists

/-!
# Core Definitions for the $k$-LIS Problem

This module formalizes the problem setup and greedy algorithm of Section 3
(`\label{sec:k-LIS}`, `main.tex:680-715`) of Luo, Jin, and Ye, *Simple $k$-crashing Plan with a
Good Approximation Ratio* (`arXiv:2404.10514`).

## Main definitions

- `IsIncreasingSubseq`: a subset of indices `S : Finset (Fin n)` on which `ω : Fin n → α` is
  strictly increasing.
- `subseqList`: the concrete list subsequence extracted from `ω` at the sorted positions of `S`,
  bridging `IsIncreasingSubseq` to `List.Sublist` and `List.Pairwise (· < ·)`.
- `IsKLISSolution`, `totalLen`, `IsOptimalKLIS`: $k$ pairwise-disjoint increasing subsequences of
  `ω`, their total length, and optimal $k$-LIS solutions.
- `IsGreedyKLIS`: Algorithm 2 (`\label{alg:greedy}`, `main.tex:685-696`), iteratively selecting a
  longest remaining increasing subsequence and removing it.
- `greedyUsed`, `remSubseq` (`r_x(L_i)`), `greedyPrefixLen` (`g_x`): prefix removal and lengths.

## Main results

- `subseqList_sublist` and `subseqList_pairwise_lt_iff`: exact equivalence between
  `IsIncreasingSubseq ω S` and strictly increasing `List.Sublist`s of `List.ofFn ω`.
- `exists_isOptimalKLIS`: every finite sequence admits an optimal $k$-LIS solution.
- `exists_isGreedyKLIS`: Algorithm 2 always admits a valid execution for any `ω` and `k`.
- `card_remSubseq_le_greedy`: equation `(\ref{eqn:relation-a-r-extended})` (`main.tex:786`),
  `|r_{x-1}(L_i)| ≤ |A_x|`.
-/

public section

namespace Papers.arxiv_2404_10514

namespace KLIS

section SubseqList

variable {α : Type*} {n k : ℕ}

/-- Concrete `List α` subsequence of `List.ofFn ω` indexed by `S : Finset (Fin n)` in increasing
index order. -/
def subseqList (ω : Fin n → α) (S : Finset (Fin n)) : List α :=
  (S.sort (· ≤ ·)).map ω

theorem subseqList_length (ω : Fin n → α) (S : Finset (Fin n)) :
    (subseqList ω S).length = S.card := by
  simp [subseqList]

private theorem sort_pairwise_lt (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  have hsorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hsorted hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hsorted i j hi hj hij) (hnd i j hi hj hij)

/-- `subseqList ω S` is a genuine `List.Sublist` of `List.ofFn ω`. -/
theorem subseqList_sublist (ω : Fin n → α) (S : Finset (Fin n)) :
    List.Sublist (subseqList ω S) (List.ofFn ω) := by
  have hfin : List.Sublist (S.sort (· ≤ ·)) (List.finRange n) := by
    have hperm : List.Subperm (S.sort (· ≤ ·)) (List.finRange n) :=
      List.subperm_of_subset (S.sort_nodup (· ≤ ·)) fun x _ ↦ List.mem_finRange x
    have hfr : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa [Fin.lt_def] using hij
    exact List.sublist_of_subperm_of_pairwise hperm (sort_pairwise_lt S) hfr
  have hofFn : List.ofFn ω = (List.finRange n).map ω :=
    List.ext_getElem (by simp) (by simp)
  rw [hofFn]
  exact hfin.map ω

/-- Total length `|\mathcal{S}| = \sum_{i=1}^k |L_i|` of a family of `k` subsequences. -/
def totalLen (L : Fin k → Finset (Fin n)) : ℕ :=
  ∑ i : Fin k, (L i).card

theorem totalLen_eq_sum (L : Fin k → Finset (Fin n)) :
    totalLen L = ∑ i : Fin k, (L i).card := by
  rfl

/-- For pairwise-disjoint subsequences, `totalLen L` equals the cardinality of their union. -/
theorem totalLen_eq_card_biUnion {L : Fin k → Finset (Fin n)}
    (hdisj : Pairwise fun i j ↦ Disjoint (L i) (L j)) :
    totalLen L = (Finset.univ.biUnion L).card := by
  rw [totalLen_eq_sum, Finset.card_biUnion]
  intro i _ j _ hij
  exact hdisj hij

/-- The union of positions selected by the first `x` rounds of greedy (`A_1 ∪ ... ∪ A_x`). -/
def greedyUsed (A : Fin k → Finset (Fin n)) (x : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin k ↦ j.val < x).biUnion A

@[simp] theorem greedyUsed_zero (A : Fin k → Finset (Fin n)) :
    greedyUsed A 0 = ∅ := by
  simp [greedyUsed]

theorem greedyUsed_succ (A : Fin k → Finset (Fin n)) {x : ℕ} (hx : x < k) :
    greedyUsed A (x + 1) = greedyUsed A x ∪ A ⟨x, hx⟩ := by
  unfold greedyUsed
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨j, hj, hp⟩
    by_cases hlt : j.val < x
    · exact Or.inl ⟨j, hlt, hp⟩
    · have hjx : j.val = x := by omega
      have heq : j = ⟨x, hx⟩ := Fin.ext hjx
      subst heq
      exact Or.inr hp
  · rintro (⟨j, hj, hp⟩ | hp)
    · exact ⟨j, by omega, hp⟩
    · exact ⟨⟨x, hx⟩, Nat.lt_succ_self x, hp⟩

theorem mem_greedyUsed_iff (A : Fin k → Finset (Fin n)) (x : ℕ) (p : Fin n) :
    p ∈ greedyUsed A x ↔ ∃ j : Fin k, j.val < x ∧ p ∈ A j := by
  simp [greedyUsed]

/-- The remaining part `r_x(S) = S \ (A_1 ∪ ... ∪ A_x)` (`main.tex:713`). -/
def remSubseq (A : Fin k → Finset (Fin n)) (x : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S \ greedyUsed A x

theorem remSubseq_eq_sdiff (A : Fin k → Finset (Fin n)) (x : ℕ) (S : Finset (Fin n)) :
    remSubseq A x S = S \ greedyUsed A x := by
  rfl

theorem mem_remSubseq_iff (A : Fin k → Finset (Fin n)) (x : ℕ) (S : Finset (Fin n)) (p : Fin n) :
    p ∈ remSubseq A x S ↔ p ∈ S ∧ p ∉ greedyUsed A x := by
  simp [remSubseq]

@[simp] theorem remSubseq_zero (A : Fin k → Finset (Fin n)) (S : Finset (Fin n)) :
    remSubseq A 0 S = S := by
  simp [remSubseq]

theorem remSubseq_subset (A : Fin k → Finset (Fin n)) (x : ℕ) (S : Finset (Fin n)) :
    remSubseq A x S ⊆ S :=
  Finset.sdiff_subset

theorem disjoint_remSubseq_greedyUsed (A : Fin k → Finset (Fin n)) (x : ℕ) (S : Finset (Fin n)) :
    Disjoint (remSubseq A x S) (greedyUsed A x) :=
  Finset.sdiff_disjoint

/-- Total length `g_x = |A_1| + ... + |A_x|` of the first `x` greedy rounds (`main.tex:763`). -/
def greedyPrefixLen (A : Fin k → Finset (Fin n)) (x : ℕ) : ℕ :=
  ∑ j : Fin k with j.val < x, (A j).card

@[simp] theorem greedyPrefixLen_zero (A : Fin k → Finset (Fin n)) :
    greedyPrefixLen A 0 = 0 := by
  simp [greedyPrefixLen]

theorem greedyPrefixLen_full (A : Fin k → Finset (Fin n)) :
    greedyPrefixLen A k = totalLen A := by
  unfold greedyPrefixLen totalLen
  congr 1
  ext j
  simp

theorem greedyPrefixLen_succ (A : Fin k → Finset (Fin n)) {x : ℕ} (hx : x < k) :
    greedyPrefixLen A (x + 1) = greedyPrefixLen A x + (A ⟨x, hx⟩).card := by
  unfold greedyPrefixLen
  have hsplit : (Finset.univ.filter fun j : Fin k ↦ j.val < x + 1) =
      insert ⟨x, hx⟩ (Finset.univ.filter fun j : Fin k ↦ j.val < x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨x, hx⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < x) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

theorem card_greedyUsed_eq_greedyPrefixLen {A : Fin k → Finset (Fin n)}
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (x : ℕ) :
    (greedyUsed A x).card = greedyPrefixLen A x := by
  unfold greedyUsed greedyPrefixLen
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact hdisj hij

end SubseqList

section Ordered

variable {α : Type*} [LinearOrder α] {n k : ℕ}

/-- A subset of index positions `S : Finset (Fin n)` forms a strictly increasing subsequence of
`ω : Fin n → α` if `p < q` implies `ω p < ω q` for all `p, q ∈ S`. -/
def IsIncreasingSubseq (ω : Fin n → α) (S : Finset (Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p < q → ω p < ω q

theorem isIncreasingSubseq_iff (ω : Fin n → α) (S : Finset (Fin n)) :
    IsIncreasingSubseq ω S ↔ ∀ p ∈ S, ∀ q ∈ S, p < q → ω p < ω q := Iff.rfl

theorem isIncreasingSubseq_empty (ω : Fin n → α) : IsIncreasingSubseq ω ∅ := by
  intro p hp
  exact absurd hp (Finset.notMem_empty p)

theorem isIncreasingSubseq_singleton (ω : Fin n → α) (p : Fin n) :
    IsIncreasingSubseq ω {p} := by
  intro a ha b hb hlt
  rw [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact absurd hlt (lt_irrefl _)

theorem IsIncreasingSubseq.mono {ω : Fin n → α} {S T : Finset (Fin n)}
    (hT : IsIncreasingSubseq ω T) (hST : S ⊆ T) : IsIncreasingSubseq ω S :=
  fun p hp q hq hpq ↦ hT p (hST hp) q (hST hq) hpq

theorem isIncreasingSubseq_remSubseq {ω : Fin n → α} (A : Fin k → Finset (Fin n)) (x : ℕ)
    {S : Finset (Fin n)} (hS : IsIncreasingSubseq ω S) :
    IsIncreasingSubseq ω (remSubseq A x S) :=
  hS.mono (remSubseq_subset A x S)

/-- `subseqList ω S` is strictly increasing (`List.Pairwise (· < ·)`) if and only if
`IsIncreasingSubseq ω S`. -/
theorem subseqList_pairwise_lt_iff (ω : Fin n → α) (S : Finset (Fin n)) :
    (subseqList ω S).Pairwise (· < ·) ↔ IsIncreasingSubseq ω S := by
  unfold subseqList
  rw [List.pairwise_map]
  have hlt : (S.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt S
  constructor
  · intro h p hp q hq hpq
    rw [← Finset.mem_sort (r := (· ≤ ·))] at hp hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    rw [List.pairwise_iff_getElem] at h hlt
    have hij : i < j := by
      by_contra hge
      have hji : j ≤ i := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hji with rfl | hji'
      · exact lt_irrefl _ hpq
      · exact (lt_asymm hpq) (hlt j i hj hi hji')
    exact h i j hi hj hij
  · intro h
    rw [List.pairwise_iff_getElem] at hlt ⊢
    intro i j hi hj hij
    have hmem_i : (S.sort (· ≤ ·))[i] ∈ S :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hi)
    have hmem_j : (S.sort (· ≤ ·))[j] ∈ S :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hj)
    exact h _ hmem_i _ hmem_j (hlt i j hi hj hij)

/-- A feasible solution to the $k$-LIS problem: `k` pairwise-disjoint increasing subsequences of
`ω : Fin n → α`. -/
structure IsKLISSolution (ω : Fin n → α) (k : ℕ) (L : Fin k → Finset (Fin n)) : Prop where
  /-- Each chosen subsequence `L i` is strictly increasing. -/
  inc : ∀ i : Fin k, IsIncreasingSubseq ω (L i)
  /-- The `k` subsequences are pairwise disjoint in index positions. -/
  disjoint : Pairwise fun i j ↦ Disjoint (L i) (L j)

/-- Every feasible $k$-LIS solution has total length at most `n`. -/
theorem IsKLISSolution.totalLen_le {ω : Fin n → α} {L : Fin k → Finset (Fin n)}
    (hL : IsKLISSolution ω k L) : totalLen L ≤ n := by
  rw [totalLen_eq_card_biUnion hL.disjoint]
  simpa using (Finset.card_le_univ (Finset.univ.biUnion L))

/-- `L` is an optimal $k$-LIS solution for `ω` if it is feasible and maximizes `totalLen`. -/
structure IsOptimalKLIS (ω : Fin n → α) (k : ℕ) (L : Fin k → Finset (Fin n)) : Prop where
  /-- `L` is a feasible $k$-LIS solution. -/
  isSol : IsKLISSolution ω k L
  /-- No feasible $k$-LIS solution has strictly larger total length. -/
  max_len : ∀ L', IsKLISSolution ω k L' → totalLen L' ≤ totalLen L

/-- Every finite sequence `ω : Fin n → α` admits an optimal $k$-LIS solution. -/
theorem exists_isOptimalKLIS (ω : Fin n → α) (k : ℕ) :
    ∃ L : Fin k → Finset (Fin n), IsOptimalKLIS ω k L := by
  classical
  let sols : Finset (Fin k → Finset (Fin n)) :=
    Finset.univ.filter (IsKLISSolution ω k)
  have hne : sols.Nonempty := by
    refine ⟨fun _ ↦ ∅, ?_⟩
    simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ isIncreasingSubseq_empty ω, fun _ _ _ ↦ Finset.disjoint_empty_left _⟩
  obtain ⟨L, hLmem, hLmax⟩ := sols.exists_max_image totalLen hne
  simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at hLmem
  refine ⟨L, hLmem, fun L' hL' ↦ hLmax L' ?_⟩
  simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hL'

/-- When `1 ≤ n` and `1 ≤ k`, every optimal $k$-LIS solution has strictly positive total length. -/
theorem IsOptimalKLIS.pos_totalLen {ω : Fin n → α} {L : Fin k → Finset (Fin n)}
    (hn : 0 < n) (hk : 0 < k) (hL : IsOptimalKLIS ω k L) : 0 < totalLen L := by
  let L₁ : Fin k → Finset (Fin n) := fun i ↦ if i.val = 0 then {⟨0, hn⟩} else ∅
  have hsol : IsKLISSolution ω k L₁ := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i.val = 0
      · simp only [L₁, hi, ↓reduceIte]
        exact isIncreasingSubseq_singleton ω ⟨0, hn⟩
      · simp only [L₁, hi, ↓reduceIte]
        exact isIncreasingSubseq_empty ω
    · by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := fun h ↦ hij (Fin.ext (hi.trans h.symm))
        simp [L₁, hi, hj]
      · simp [L₁, hi]
  have hlen1 : totalLen L₁ = 1 := by
    rw [totalLen_eq_sum]
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp [L₁]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [L₁, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hle := hL.max_len L₁ hsol
  omega

/-- Algorithm 2 (`\label{alg:greedy}`, `main.tex:685-696`): `A` is a valid execution of the greedy
$k$-LIS algorithm on `ω` if `A` is a feasible $k$-LIS solution and at each round `i`, `A i` is a
longest increasing subsequence of `ω` disjoint from the positions selected in earlier rounds. -/
structure IsGreedyKLIS (ω : Fin n → α) (k : ℕ) (A : Fin k → Finset (Fin n)) : Prop where
  /-- `A` consists of `k` pairwise-disjoint increasing subsequences of `ω`. -/
  isSol : IsKLISSolution ω k A
  /-- At round `i`, `A i` has maximum length among all remaining increasing subsequences. -/
  greedy_step : ∀ (i : Fin k) (S : Finset (Fin n)),
    IsIncreasingSubseq ω S → Disjoint S (greedyUsed A i.val) → S.card ≤ (A i).card

/-- Equation `(\ref{eqn:relation-a-r-extended})` (`main.tex:786`): at round `x + 1` (`0 ≤ x < k`),
`|r_x(S)| ≤ |A_{x+1}|` for any increasing subsequence `S`. -/
theorem card_remSubseq_le_greedy {ω : Fin n → α} {A : Fin k → Finset (Fin n)}
    (hA : IsGreedyKLIS ω k A) {x : ℕ} (hx : x < k) {S : Finset (Fin n)}
    (hS : IsIncreasingSubseq ω S) :
    (remSubseq A x S).card ≤ (A ⟨x, hx⟩).card :=
  hA.greedy_step ⟨x, hx⟩ (remSubseq A x S)
    (isIncreasingSubseq_remSubseq A x hS) (disjoint_remSubseq_greedyUsed A x S)

/-- Algorithm 2 always admits at least one execution for any `ω` and `k`. -/
theorem exists_isGreedyKLIS (ω : Fin n → α) (k : ℕ) :
    ∃ A : Fin k → Finset (Fin n), IsGreedyKLIS ω k A := by
  classical
  have hbuild : ∀ m, ∃ A : Fin m → Finset (Fin n), IsGreedyKLIS ω m A := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i ↦ Fin.elim0 i, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
        fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨Aprev, hprev⟩ := ih
      let used : Finset (Fin n) := Finset.univ.biUnion Aprev
      let cands : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun S ↦ IsIncreasingSubseq ω S ∧ Disjoint S used
      have hne : cands.Nonempty := by
        refine ⟨∅, ?_⟩
        simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨isIncreasingSubseq_empty ω, Finset.disjoint_empty_left _⟩
      obtain ⟨Smax, hSmem, hSmax⟩ := cands.exists_max_image Finset.card hne
      simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and] at hSmem
      let A : Fin (m + 1) → Finset (Fin n) := Fin.snoc Aprev Smax
      have hsnoc_cast : ∀ (j : Fin (m + 1)) (hjm : j.val < m),
          A j = Aprev ⟨j.val, hjm⟩ := by
        intro j hjm
        simp [A, Fin.snoc, hjm]
        rfl
      have hused_eq : ∀ i : Fin (m + 1),
          greedyUsed A i.val =
            if h : i.val < m then greedyUsed Aprev i.val else used := by
        intro i
        by_cases hlt : i.val < m
        · simp only [hlt, ↓reduceDIte]
          ext p
          simp only [greedyUsed, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, hp⟩
            have hjm : j.val < m := lt_trans hj hlt
            refine ⟨⟨j.val, hjm⟩, hj, ?_⟩
            rwa [← hsnoc_cast j hjm]
          · rintro ⟨j, hj, hp⟩
            refine ⟨j.castSucc, hj, ?_⟩
            simpa [A] using hp
        · simp only [hlt, ↓reduceDIte]
          have heq : i.val = m := by omega
          ext p
          simp only [greedyUsed, used, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨j, hj, hp⟩
            have hjm : j.val < m := by omega
            refine ⟨⟨j.val, hjm⟩, ?_⟩
            rwa [← hsnoc_cast j hjm]
          · rintro ⟨j, hp⟩
            refine ⟨j.castSucc, by simp [heq, j.isLt], ?_⟩
            simpa [A] using hp
      refine ⟨A, ⟨?_, ?_⟩, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [A] using hSmem.1
        · simpa [A] using hprev.isSol.inc j
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
          have hdisj : Disjoint Smax (Aprev j') :=
            hSmem.2.mono_right (Finset.subset_biUnion_of_mem Aprev (Finset.mem_univ j'))
          simpa [A] using hdisj
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hne' ↦ ?_) j
          · have hdisj : Disjoint (Aprev i') Smax :=
              (hSmem.2.mono_right (Finset.subset_biUnion_of_mem Aprev (Finset.mem_univ i'))).symm
            simpa [A] using hdisj
          · have hne'' : i' ≠ j' := fun h ↦ hne' (congrArg Fin.castSucc h)
            simpa [A] using hprev.isSol.disjoint hne''
      · intro i S hSinc hSdisj
        rw [hused_eq i] at hSdisj
        revert hSdisj
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hSdisj
          have hnot : ¬ (Fin.last m).val < m := Nat.lt_irrefl m
          have hSdisj' : Disjoint S used := by
            simpa [hnot] using hSdisj
          have hmem : S ∈ cands := by
            simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hSinc, hSdisj'⟩
          simpa [A] using hSmax S hmem
        · intro hSdisj
          have hlt : (i'.castSucc : Fin (m + 1)).val < m := i'.isLt
          have hSdisj' : Disjoint S (greedyUsed Aprev i'.val) := by
            simpa [hlt] using hSdisj
          simpa [A] using hprev.greedy_step i' S hSinc hSdisj'
  exact hbuild k

end Ordered

end KLIS

end Papers.arxiv_2404_10514
