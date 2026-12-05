module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2409_06121.MexPrefixes
public import Papers.arxiv_2409_06121.OverpartitionMex

import Mathlib.Tactic.Ring

/-!
# Mex Fiber Decompositions and Exact Combinatorial Bijections

Fiber decompositions, exact bijection counting formulas, and small-`n` benchmark evaluations for
the four restricted minimal-excludant overpartition families and arithmetic mex sums in
`arXiv:2409.06121`:

1. Fiber sets and counts `restrictedOmexFiberCount`, `restrictedOmoexFiberCount`,
   `restrictedTildeOmexFiberCount`, `restrictedTildeOmoexFiberCount`, together with range
   summation decompositions of `restrictedOmexCount`, `restrictedOmoexCount`,
   `restrictedTildeOmexCount`, `restrictedTildeOmoexCount`, `sigmaRestrictedOmex`, and
   `sigmaRestrictedHalfOmoex`.
2. Four exact fiber bijections relating each mex fiber to `noOverlinePrefix` (`P_k`) and
   `noOddOverlinePrefix` (`Q_k`):
   - `restrictedOmexFiberCount_add_eq`
   - `restrictedOmoexFiberCount_add_eq`
   - `restrictedTildeOmexFiberCount_eq`
   - `restrictedTildeOmoexFiberCount_eq`
3. Exact paper benchmark values at `n = 3` (`\overline{m}(3) = 4`, `\overline{m}_o(3) = 3`,
   `\widetilde{m}(3) = 3`, `\widetilde{m}_o(3) = 1`) and `n = 1` separation witnesses for
   `sigmaOmex 1 = 4 ≠ 2 = sigmaRestrictedOmex 1` and
   `sigmaOmoex 1 = 6 ≠ 2 = sigmaRestrictedHalfOmoex 1` (`sigmaRestrictedOmoex 1 = 3`).

## Main declarations

- Fibers and sum decompositions: `restrictedOmexFiber`, `restrictedOmexFiberCount`,
  `restrictedOmoexFiber`, `restrictedOmoexFiberCount`, `restrictedTildeOmexFiber`,
  `restrictedTildeOmexFiberCount`, `restrictedTildeOmoexFiber`, `restrictedTildeOmoexFiberCount`,
  `restrictedOmexCount_eq_sum_range`, `restrictedOmoexCount_eq_sum_range`,
  `restrictedTildeOmexCount_eq_sum_range`, `restrictedTildeOmoexCount_eq_sum_range`,
  `sigmaRestrictedOmex_eq_sum_range`, `sigmaRestrictedHalfOmoex_eq_sum_range`.
- Fiber bijections: `restrictedOmexFiberCount_add_eq`, `restrictedOmoexFiberCount_add_eq`,
  `restrictedTildeOmexFiberCount_eq`, `restrictedTildeOmoexFiberCount_eq`.
- Small evaluations: `restrictedOmexCount_three`, `restrictedOmoexCount_three`,
  `restrictedTildeOmexCount_three`, `restrictedTildeOmoexCount_three`, `sigmaOmex_one`,
  `sigmaRestrictedOmex_one`, `sigmaOmoex_one`, `sigmaRestrictedOmoex_one`,
  `sigmaRestrictedHalfOmoex_one`.

## Source correspondence

- `\label{def:mex1}`, `\label{thm:mexsum1}` (combinatorial decomposition):
  `restrictedOmexFiberCount_add_eq`, `restrictedOmexCount_three`.
- `\label{def:mex2}`, `\label{thm:mexsum2}` (combinatorial decomposition):
  `restrictedOmoexFiberCount_add_eq`, `restrictedOmoexCount_three`.
- `\label{def:mexord1}`, `\label{thm:mexord1}` (combinatorial decomposition):
  `restrictedTildeOmexFiberCount_eq`, `restrictedTildeOmexCount_three`.
- `\label{def:mexord2}`, `\label{thm:mexord2}` (combinatorial decomposition):
  `restrictedTildeOmoexFiberCount_eq`, `restrictedTildeOmoexCount_three`.
- Section 1.2 & Sections 3.4--3.5 `q^1`-coefficient mismatch at `n = 1`: `sigmaOmex_one`,
  `sigmaRestrictedOmex_one`, `sigmaOmoex_one`, `sigmaRestrictedOmoex_one`,
  `sigmaRestrictedHalfOmoex_one`.

## Formalization Notes

- At `n = 1`, `sigmaOmex 1 = 4` while `sigmaRestrictedOmex 1 = 2`, and `sigmaOmoex 1 = 6` while
  `sigmaRestrictedOmoex 1 = 3` and `sigmaRestrictedHalfOmoex 1 = 2`, reflecting the discrepancy
  between the unrestricted sums in Section 1.2 and the series expanded in Sections 3.4--3.5.
-/

public section

namespace Papers.arxiv_2409_06121

open Nat.Partition

/-! ### Private Multiset Prefix and Fiber Summation Helpers -/

private theorem sum_comp_eq_sum_range_filter {α : Type*} (s : Finset α) (f : α → ℕ)
    (g : ℕ → ℕ) (N : ℕ) (hN : ∀ x ∈ s, f x < N) :
    ∑ x ∈ s, g (f x) = ∑ m ∈ Finset.range N, g m * (s.filter (fun x ↦ f x = m)).card := by
  have hmaps : Set.MapsTo f (s : Set α) (Finset.range N : Set ℕ) :=
    fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hN x hx))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ g (f x))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcon : ∑ x ∈ s with f x = m, g (f x) = ∑ _x ∈ s with f _x = m, g m :=
    Finset.sum_congr rfl fun x hx ↦ congrArg g (Finset.mem_filter.mp hx).2
  rw [hcon, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem card_eq_sum_range_filter {α : Type*} (s : Finset α) (f : α → ℕ) (N : ℕ)
    (hN : ∀ x ∈ s, f x < N) :
    s.card = ∑ m ∈ Finset.range N, (s.filter (fun x ↦ f x = m)).card := by
  simpa using sum_comp_eq_sum_range_filter s f (fun _ ↦ 1) N hN

private def subParts {n d : ℕ} (p : Nat.Partition n) (t : Multiset ℕ)
    (ht : t ≤ p.parts) (hsum : t.sum = d) : Nat.Partition (n - d) where
  parts := p.parts - t
  parts_pos ha := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
  parts_sum := by
    have h := congrArg Multiset.sum (Multiset.sub_add_cancel ht)
    rw [Multiset.sum_add, p.parts_sum, hsum] at h
    omega

private def addParts {n d : ℕ} (q : Nat.Partition (n - d)) (t : Multiset ℕ)
    (htpos : ∀ a ∈ t, 0 < a) (htsum : t.sum = d) (hdn : d ≤ n) : Nat.Partition n where
  parts := q.parts + t
  parts_pos ha := (Multiset.mem_add.mp ha).elim q.parts_pos (htpos _)
  parts_sum := by
    rw [Multiset.sum_add, q.parts_sum, htsum]
    omega

private theorem mem_subParts_of_notMem {a : ℕ} {s t : Multiset ℕ} (ha : a ∈ s) (hat : a ∉ t) :
    a ∈ s - t := by
  rw [← Multiset.count_pos, Multiset.count_sub]
  have h1 : 1 ≤ s.count a := Multiset.one_le_count_iff_mem.mpr ha
  have h0 : t.count a = 0 := Multiset.count_eq_zero.mpr hat
  omega

private theorem part_eq_of_sub_eq {n : ℕ} {t : Multiset ℕ} {p₁ p₂ : Nat.Partition n}
    (h1 : t ≤ p₁.parts) (h2 : t ≤ p₂.parts) (hsub : p₁.parts - t = p₂.parts - t) : p₁ = p₂ :=
  Nat.Partition.ext <| by
    calc p₁.parts = (p₁.parts - t) + t := (Multiset.sub_add_cancel h1).symm
      _ = (p₂.parts - t) + t := by rw [hsub]
      _ = p₂.parts := Multiset.sub_add_cancel h2

private theorem prefixIco_le_parts_of_lt_omex {n m : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hm : omex (p, S) = m) : prefixIco m ≤ p.parts :=
  (Multiset.le_iff_subset (nodup_prefixIco m)).mpr fun _ hj ↦
    mem_of_lt_omex (mem_prefixIco.mp hj).1 ((mem_prefixIco.mp hj).2.trans_eq hm.symm)

private theorem oddPrefix_le_parts_of_lt_omoex {n k : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hk : omoex (p, S) = 2 * k + 1) : oddPrefix k ≤ p.parts :=
  (Multiset.le_iff_subset (nodup_oddPrefix k)).mpr fun _ hj ↦
    mem_of_odd_lt_omoex (odd_of_mem_oddPrefix hj)
      ((mem_oddPrefix.mp hj).2.trans_le (by rw [hk]; exact Nat.le_succ (2 * k)))

private theorem two_prefixIco_add_le_parts {n m : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : IsRestrictedTildeOmex x) (hm : tildeOmex x = m) :
    prefixIco m + prefixIco m + {m} ≤ x.1.parts := by
  have hcnt := isRestrictedTildeOmex_iff_counts.mp hx
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_add, Multiset.count_add, count_prefixIco, Multiset.count_singleton]
  by_cases hlt : 1 ≤ a ∧ a < m <;> by_cases heq : a = m
  · subst heq; omega
  · rw [ite_eq_left hlt, ite_eq_right heq, add_zero]
    exact (hcnt.2.1 a hlt.1 (hm ▸ hlt.2)).2
  · subst heq
    rw [ite_eq_right hlt, ite_eq_left rfl, zero_add, zero_add]
    exact Multiset.one_le_count_iff_mem.mpr (hm ▸ hcnt.2.2)
  · rw [ite_eq_right hlt, ite_eq_right heq]
    exact Nat.zero_le _

private theorem two_oddPrefix_add_le_parts {n k : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : IsRestrictedTildeOmoex x) (hk : tildeOmoex x = 2 * k + 1) :
    oddPrefix k + oddPrefix k + {2 * k + 1} ≤ x.1.parts := by
  have hcnt := isRestrictedTildeOmoex_iff_counts.mp hx
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_add, Multiset.count_add, count_oddPrefix, Multiset.count_singleton]
  by_cases hlt : Odd a ∧ a < 2 * k <;> by_cases heq : a = 2 * k + 1
  · omega
  · rw [ite_eq_left hlt, ite_eq_right heq, add_zero]
    exact (hcnt.2.1 a hlt.1 (hk ▸ Nat.lt_trans hlt.2 (Nat.lt_succ_self _))).2
  · subst heq
    rw [ite_eq_right hlt, ite_eq_left rfl, zero_add, zero_add]
    exact Multiset.one_le_count_iff_mem.mpr (hk ▸ hcnt.2.2)
  · rw [ite_eq_right hlt, ite_eq_right heq]
    exact Nat.zero_le _

private theorem filter_lt_union_Ico_eq {S : Finset ℕ} {m : ℕ}
    (hpos : ∀ a ∈ S, 1 ≤ a) (hlt : ∀ j, 1 ≤ j → j < m → j ∈ S) (hnot : m ∉ S) :
    S.filter (m < ·) ∪ Finset.Ico 1 m = S := by
  ext a
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro (⟨ha, _⟩ | ⟨ha1, ham⟩)
    · exact ha
    · exact hlt a ha1 ham
  · intro ha
    by_cases hm : m < a
    · exact Or.inl ⟨ha, hm⟩
    · refine Or.inr ⟨hpos a ha, ?_⟩
      have hne : a ≠ m := fun he ↦ hnot (he ▸ ha)
      omega

private theorem filter_lt_union_Ico_cancel (S : Finset ℕ) (m : ℕ) (hlt : ∀ j ∈ S, m < j) :
    (S ∪ Finset.Ico 1 m).filter (m < ·) = S := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
  constructor
  · rintro ⟨ha | ha, hm⟩
    · exact ha
    · omega
  · intro ha
    exact ⟨Or.inl ha, hlt a ha⟩

private theorem filter_lt_union_oddFinset_eq {S : Finset ℕ} {k : ℕ}
    (hodd : ∀ a ∈ S, Odd a) (hlt : ∀ j, Odd j → j < 2 * k + 1 → j ∈ S) (hnot : 2 * k + 1 ∉ S) :
    S.filter (2 * k + 1 < ·) ∪ (Finset.range k).image (fun i ↦ 2 * i + 1) = S := by
  ext a
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨ha, _⟩ | ⟨i, hi, rfl⟩)
    · exact ha
    · exact hlt (2 * i + 1) ⟨i, rfl⟩ (by omega)
  · intro ha
    by_cases hm : 2 * k + 1 < a
    · exact Or.inl ⟨ha, hm⟩
    · right
      obtain ⟨i, rfl⟩ := hodd a ha
      have hne : 2 * i + 1 ≠ 2 * k + 1 := fun he ↦ hnot (he ▸ ha)
      exact ⟨i, by omega, rfl⟩

private theorem filter_lt_union_oddFinset_cancel (S : Finset ℕ) (k : ℕ)
    (hlt : ∀ j ∈ S, 2 * (k + 1) < j) :
    (S ∪ (Finset.range k).image (fun i ↦ 2 * i + 1)).filter (2 * k + 1 < ·) = S := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨ha | ⟨i, hi, rfl⟩, hm⟩
    · exact ha
    · omega
  · intro ha
    have := hlt a ha
    exact ⟨Or.inl ha, by omega⟩

private theorem le_sum_of_sub {n d : ℕ} {t : Multiset ℕ} {p : Nat.Partition n}
    (ht : t ≤ p.parts) (hsum : t.sum = d) : d ≤ n := by
  have h := congrArg Multiset.sum (Multiset.sub_add_cancel ht)
  rw [Multiset.sum_add, hsum, p.parts_sum] at h
  omega

private theorem le_sum_two_add {a b : ℕ} (ha : a ≤ b) : 2 * a ≤ a + b := by omega

private theorem odds_parts_add_oddPrefix {n d : ℕ} {p : Nat.Partition (n - d)} {t : Multiset ℕ}
    (hp : p ∈ odds (n - d)) (ht : ∀ a ∈ t, Odd a) (htpos : ∀ a ∈ t, 0 < a)
    (htsum : t.sum = d) (hdn : d ≤ n) :
    addParts p t htpos htsum hdn ∈ odds n := by
  simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro a ha
  rcases Multiset.mem_add.mp ha with ha | ha
  · exact hp a ha
  · exact Nat.not_even_iff_odd.mpr (ht a ha)

/-! ### Mex Fiber Sets, Counts, and Range Decompositions -/

section FiberDefs

/-- Overpartitions in `restrictedOmex n` with `omex x = m`. -/
@[expose] def restrictedOmexFiber (m n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (restrictedOmex n).filter (fun x ↦ omex x = m)

theorem restrictedOmexFiber_def (m n : ℕ) :
    restrictedOmexFiber m n = (restrictedOmex n).filter (fun x ↦ omex x = m) := rfl

@[simp, grind =]
theorem mem_restrictedOmexFiber {m n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedOmexFiber m n ↔ IsRestrictedOmex x ∧ omex x = m := by
  simp [restrictedOmexFiber_def]

/-- Cardinality of `restrictedOmexFiber m n`. -/
@[expose] def restrictedOmexFiberCount (m n : ℕ) : ℕ := (restrictedOmexFiber m n).card

theorem restrictedOmexFiberCount_def (m n : ℕ) :
    restrictedOmexFiberCount m n = (restrictedOmexFiber m n).card := rfl

@[simp, grind =]
theorem restrictedOmexFiberCount_zero_left (n : ℕ) : restrictedOmexFiberCount 0 n = 0 := by
  rw [restrictedOmexFiberCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 := omex_pos x
  have h2 := (mem_restrictedOmexFiber.mp hx).2
  omega

theorem restrictedOmexFiberCount_eq_zero_of_lt {m n : ℕ} (h : n < m * (m - 1) / 2) :
    restrictedOmexFiberCount m n = 0 := by
  rw [restrictedOmexFiberCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hm := (mem_restrictedOmexFiber.mp hx).2
  have hle := le_sum_of_sub (prefixIco_le_parts_of_lt_omex hm) (sum_prefixIco m)
  omega

theorem restrictedOmexFiberCount_eq_zero_of_gt {m n : ℕ} (h : n + 1 < m) :
    restrictedOmexFiberCount m n = 0 := by
  rw [restrictedOmexFiberCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 := omex_le_succ x
  have h2 := (mem_restrictedOmexFiber.mp hx).2
  omega

/-- Fiber decomposition `\overline{m}(n) = \sum_{m=0}^{n+1} \#\{\pi \in \mathcal{A}(n) :
\mathrm{omex}(\pi) = m\}`. -/
theorem restrictedOmexCount_eq_sum_range (n : ℕ) :
    restrictedOmexCount n = ∑ m ∈ Finset.range (n + 2), restrictedOmexFiberCount m n := by
  rw [restrictedOmexCount_def]
  exact card_eq_sum_range_filter (restrictedOmex n) omex (n + 2)
    fun x _ ↦ Nat.lt_succ_of_le (omex_le_succ x)

/-- Fiber decomposition `\sum_{\pi \in \mathcal{A}(n)} \mathrm{omex}(\pi) =
\sum_{m=0}^{n+1} m \cdot \#\{\pi \in \mathcal{A}(n) : \mathrm{omex}(\pi) = m\}`. -/
theorem sigmaRestrictedOmex_eq_sum_range (n : ℕ) :
    sigmaRestrictedOmex n = ∑ m ∈ Finset.range (n + 2), m * restrictedOmexFiberCount m n := by
  rw [sigmaRestrictedOmex_def]
  exact sum_comp_eq_sum_range_filter (restrictedOmex n) omex id (n + 2)
    fun x _ ↦ Nat.lt_succ_of_le (omex_le_succ x)

/-- Odd overpartitions in `restrictedOmoex n` with `omoex x = 2 * k + 1`. -/
@[expose] def restrictedOmoexFiber (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (restrictedOmoex n).filter (fun x ↦ omoex x = 2 * k + 1)

theorem restrictedOmoexFiber_def (k n : ℕ) :
    restrictedOmoexFiber k n = (restrictedOmoex n).filter (fun x ↦ omoex x = 2 * k + 1) := rfl

@[simp, grind =]
theorem mem_restrictedOmoexFiber {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedOmoexFiber k n ↔ IsRestrictedOmoex x ∧ omoex x = 2 * k + 1 := by
  simp [restrictedOmoexFiber_def]

/-- Cardinality of `restrictedOmoexFiber k n`. -/
@[expose] def restrictedOmoexFiberCount (k n : ℕ) : ℕ := (restrictedOmoexFiber k n).card

theorem restrictedOmoexFiberCount_def (k n : ℕ) :
    restrictedOmoexFiberCount k n = (restrictedOmoexFiber k n).card := rfl

theorem restrictedOmoexFiberCount_eq_zero_of_lt {k n : ℕ} (h : n < k ^ 2) :
    restrictedOmoexFiberCount k n = 0 := by
  rw [restrictedOmoexFiberCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hk := (mem_restrictedOmoexFiber.mp hx).2
  have hle := le_sum_of_sub (oddPrefix_le_parts_of_lt_omoex hk) (sum_oddPrefix k)
  omega

/-- Fiber decomposition `\overline{m}_o(n) = \sum_{k=0}^{n} \#\{\pi \in \mathcal{A}_o(n) :
\mathrm{omoex}(\pi) = 2k + 1\}`. -/
theorem restrictedOmoexCount_eq_sum_range (n : ℕ) :
    restrictedOmoexCount n = ∑ k ∈ Finset.range (n + 1), restrictedOmoexFiberCount k n := by
  rw [restrictedOmoexCount_def]
  have heq : ∀ x : Nat.Partition n × Finset ℕ,
      ((restrictedOmoex n).filter (fun y ↦ (omoex y - 1) / 2 = (omoex x - 1) / 2)) =
        (restrictedOmoex n).filter (fun y ↦ (omoex y - 1) / 2 = (omoex x - 1) / 2) := fun _ ↦ rfl
  have hsum := card_eq_sum_range_filter (restrictedOmoex n) (fun x ↦ (omoex x - 1) / 2) (n + 1)
    fun x _ ↦ by have h1 := omoex_le_two_mul_succ x; have h2 := omoex_pos x; omega
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter, restrictedOmoexFiber_def]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨j, hj⟩ := odd_omoex x
  omega

/-- Fiber decomposition `\sum_{\pi \in \mathcal{A}_o(n)} (\mathrm{omoex}(\pi) + 1) / 2 =
\sum_{k=0}^{n} (k + 1) \cdot \#\{\pi \in \mathcal{A}_o(n) : \mathrm{omoex}(\pi) = 2k + 1\}`. -/
theorem sigmaRestrictedHalfOmoex_eq_sum_range (n : ℕ) :
    sigmaRestrictedHalfOmoex n =
      ∑ k ∈ Finset.range (n + 1), (k + 1) * restrictedOmoexFiberCount k n := by
  rw [sigmaRestrictedHalfOmoex_def]
  have hcon :
      ∑ x ∈ restrictedOmoex n, (omoex x + 1) / 2 =
        ∑ x ∈ restrictedOmoex n, ((omoex x - 1) / 2 + 1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨j, hj⟩ := odd_omoex x
    omega
  rw [hcon, sum_comp_eq_sum_range_filter (restrictedOmoex n) (fun x ↦ (omoex x - 1) / 2)
    (fun k ↦ k + 1) (n + 1) fun x _ ↦ by
      have h1 := omoex_le_two_mul_succ x; have h2 := omoex_pos x; omega]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (fun c ↦ (k + 1) * c) (congrArg Finset.card ?_)
  ext x
  simp only [Finset.mem_filter, restrictedOmoexFiber_def]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨j, hj⟩ := odd_omoex x
  omega

/-- Overpartitions in `restrictedTildeOmex n` with `tildeOmex x = m`. -/
@[expose] def restrictedTildeOmexFiber (m n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (restrictedTildeOmex n).filter (fun x ↦ tildeOmex x = m)

theorem restrictedTildeOmexFiber_def (m n : ℕ) :
    restrictedTildeOmexFiber m n = (restrictedTildeOmex n).filter (fun x ↦ tildeOmex x = m) := rfl

@[simp, grind =]
theorem mem_restrictedTildeOmexFiber {m n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedTildeOmexFiber m n ↔ IsRestrictedTildeOmex x ∧ tildeOmex x = m := by
  simp [restrictedTildeOmexFiber_def]

/-- Cardinality of `restrictedTildeOmexFiber m n`. -/
@[expose] def restrictedTildeOmexFiberCount (m n : ℕ) : ℕ := (restrictedTildeOmexFiber m n).card

theorem restrictedTildeOmexFiberCount_def (m n : ℕ) :
    restrictedTildeOmexFiberCount m n = (restrictedTildeOmexFiber m n).card := rfl

@[simp, grind =]
theorem restrictedTildeOmexFiberCount_zero_left (n : ℕ) :
    restrictedTildeOmexFiberCount 0 n = 0 := by
  rw [restrictedTildeOmexFiberCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 := tildeOmex_pos x
  have h2 := (mem_restrictedTildeOmexFiber.mp hx).2
  omega

/-- Fiber decomposition `\widetilde{m}(n) = \sum_{m=0}^{n+1} \#\{\pi \in \widetilde{A}(n) :
\widetilde{\mathrm{omex}}(\pi) = \overline{m}\}`. -/
theorem restrictedTildeOmexCount_eq_sum_range (n : ℕ) :
    restrictedTildeOmexCount n =
      ∑ m ∈ Finset.range (n + 2), restrictedTildeOmexFiberCount m n := by
  rw [restrictedTildeOmexCount_def]
  have hsum := card_eq_sum_range_filter (restrictedTildeOmex n) tildeOmex (n + 2) fun x hx ↦
    Nat.lt_succ_of_le (tildeOmex_le_succ (isRestrictedTildeOmex_iff.mp
      (mem_restrictedTildeOmex.mp hx)).1)
  exact hsum

/-- Odd overpartitions in `restrictedTildeOmoex n` with `tildeOmoex x = 2 * k + 1`. -/
@[expose] def restrictedTildeOmoexFiber (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (restrictedTildeOmoex n).filter (fun x ↦ tildeOmoex x = 2 * k + 1)

theorem restrictedTildeOmoexFiber_def (k n : ℕ) :
    restrictedTildeOmoexFiber k n =
      (restrictedTildeOmoex n).filter (fun x ↦ tildeOmoex x = 2 * k + 1) := rfl

@[simp, grind =]
theorem mem_restrictedTildeOmoexFiber {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedTildeOmoexFiber k n ↔ IsRestrictedTildeOmoex x ∧ tildeOmoex x = 2 * k + 1 := by
  simp [restrictedTildeOmoexFiber_def]

/-- Cardinality of `restrictedTildeOmoexFiber k n`. -/
@[expose] def restrictedTildeOmoexFiberCount (k n : ℕ) : ℕ :=
  (restrictedTildeOmoexFiber k n).card

theorem restrictedTildeOmoexFiberCount_def (k n : ℕ) :
    restrictedTildeOmoexFiberCount k n = (restrictedTildeOmoexFiber k n).card := rfl

/-- Fiber decomposition `\widetilde{m}_o(n) = \sum_{k=0}^{n} \#\{\pi \in \widetilde{A}_o(n) :
\widetilde{\mathrm{omoex}}(\pi) = \overline{2k + 1}\}`. -/
theorem restrictedTildeOmoexCount_eq_sum_range (n : ℕ) :
    restrictedTildeOmoexCount n =
      ∑ k ∈ Finset.range (n + 1), restrictedTildeOmoexFiberCount k n := by
  rw [restrictedTildeOmoexCount_def]
  have hsum := card_eq_sum_range_filter (restrictedTildeOmoex n) (fun x ↦ (tildeOmoex x - 1) / 2)
    (n + 1) fun x hx ↦ by
      have h1 := tildeOmoex_le_two_mul_succ
        ((isOddOverpartition_iff.mp (isRestrictedTildeOmoex_iff.mp
          (mem_restrictedTildeOmoex.mp hx)).1).2)
      have h2 := tildeOmoex_pos x
      omega
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter, restrictedTildeOmoexFiber_def]
  refine and_congr_right fun _ ↦ ?_
  obtain ⟨j, hj⟩ := odd_tildeOmoex x
  omega

end FiberDefs

/-! ### Exact Fiber Counting Bijections -/

section FiberBijections

private theorem sum_two_prefixIco_add (m : ℕ) (hm : 1 ≤ m) :
    (prefixIco m + prefixIco m + ({m} : Multiset ℕ)).sum = m ^ 2 := by
  rw [Multiset.sum_add, Multiset.sum_add, sum_prefixIco, Multiset.sum_singleton]
  have h1 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
  have h2 : m * (m - 1) + m = m ^ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel]
    ring
  omega

private theorem sum_two_oddPrefix_add (k : ℕ) :
    (oddPrefix k + oddPrefix k + ({2 * k + 1} : Multiset ℕ)).sum = 2 * k ^ 2 + 2 * k + 1 := by
  rw [Multiset.sum_add, Multiset.sum_add, sum_oddPrefix, Multiset.sum_singleton]
  ring

/-- Bijection for `restrictedOmexFiber m n`: when `1 ≤ m` and `m * (m - 1) / 2 ≤ n`,
`restrictedOmexFiberCount m n` equals `# {y ∈ noOverlinePrefix m (n - m * (m - 1) / 2) | m ∉
y.1.parts}`. -/
theorem restrictedOmexFiberCount_eq_card_filter {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m * (m - 1) / 2 ≤ n) :
    restrictedOmexFiberCount m n =
      ((noOverlinePrefix m (n - m * (m - 1) / 2)).filter (fun y ↦ m ∉ y.1.parts)).card := by
  rw [restrictedOmexFiberCount_def]
  refine Finset.card_bij
    (fun x hx ↦
      let hmem := mem_restrictedOmexFiber.mp hx
      (subParts x.1 (prefixIco m) (prefixIco_le_parts_of_lt_omex hmem.2) (sum_prefixIco m), x.2))
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨hIs, hno⟩, hom⟩ := mem_restrictedOmexFiber.mp hx
    rw [Finset.mem_filter, mem_noOverlinePrefix]
    refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
    · have hne : j ≠ m := fun he ↦ notMem_omex x (hom ▸ he ▸ Multiset.mem_toFinset.mp (hIs hj))
      have hnot : j ∉ prefixIco m := fun hmem ↦
        hno j (mem_prefixIco.mp hmem).1 ((mem_prefixIco.mp hmem).2.trans_eq hom.symm) hj
      exact Multiset.mem_toFinset.mpr
        (mem_subParts_of_notMem (Multiset.mem_toFinset.mp (hIs hj)) hnot)
    · have hjpos : 1 ≤ j := x.1.parts_pos (Multiset.mem_toFinset.mp (hIs hj))
      have hne : j ≠ m := fun he ↦ notMem_omex x (hom ▸ he ▸ Multiset.mem_toFinset.mp (hIs hj))
      by_contra! hle
      exact hno j hjpos (by omega) hj
    · intro hmem
      exact notMem_omex x (hom ▸ Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem)
  · intro x hx y hy hxy
    have hpx := prefixIco_le_parts_of_lt_omex (mem_restrictedOmexFiber.mp hx).2
    have hpy := prefixIco_le_parts_of_lt_omex (mem_restrictedOmexFiber.mp hy).2
    exact Prod.ext (part_eq_of_sub_eq hpx hpy (congrArg (fun z ↦ z.1.parts) hxy))
      (Prod.mk.inj hxy).2
  · intro y hy
    simp only [Finset.mem_filter, mem_noOverlinePrefix] at hy
    rcases hy with ⟨⟨hIs, hlt⟩, hmnot⟩
    let p := addParts y.1 (prefixIco m) (fun _ ↦ pos_of_mem_prefixIco) (sum_prefixIco m) hmn
    have hom : omex (p, y.2) = m := (omex_eq_iff (p, y.2) m).mpr
      ⟨hm, fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with hmem | hmem
        · exact hmnot hmem
        · exact absurd (mem_prefixIco.mp hmem).2 (lt_irrefl m),
      fun j hj1 hjm ↦ Multiset.mem_add.mpr (Or.inr (mem_prefixIco.mpr ⟨hj1, hjm⟩))⟩
    refine ⟨(p, y.2), mem_restrictedOmexFiber.mpr ⟨⟨fun j hj ↦ ?_, fun j _ hjm hj ↦ ?_⟩, hom⟩,
      ?_⟩
    · exact Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hIs hj))))
    · have := hlt j hj; omega
    · exact Prod.ext (Nat.Partition.ext Multiset.add_sub_cancel_right) rfl

/-- Generating-function recurrence form of the `omex` fiber bijection: for `1 ≤ m` and every
`n : ℕ`,
`restrictedOmexFiberCount m n + [m*(m-1)/2 + m ≤ n] P_m(n - m*(m-1)/2 - m) =
[m*(m-1)/2 ≤ n] P_m(n - m*(m-1)/2)`. -/
theorem restrictedOmexFiberCount_add_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    restrictedOmexFiberCount m n +
        (if m * (m - 1) / 2 + m ≤ n
          then noOverlinePrefixCount m (n - (m * (m - 1) / 2 + m)) else 0) =
      if m * (m - 1) / 2 ≤ n then noOverlinePrefixCount m (n - m * (m - 1) / 2) else 0 := by
  by_cases hmn : m * (m - 1) / 2 ≤ n
  · rw [ite_eq_left hmn, restrictedOmexFiberCount_eq_card_filter hm hmn]
    have hcard := card_filter_noOverlinePrefix_notMem (n := n - m * (m - 1) / 2) hm
    have hiff : m * (m - 1) / 2 + m ≤ n ↔ m ≤ n - m * (m - 1) / 2 := by omega
    by_cases h2 : m ≤ n - m * (m - 1) / 2
    · have h2' : m * (m - 1) / 2 + m ≤ n := hiff.mpr h2
      rw [ite_eq_left h2', Nat.sub_add_eq]
      rwa [ite_eq_left h2] at hcard
    · have h2' : ¬ m * (m - 1) / 2 + m ≤ n := fun h ↦ h2 (hiff.mp h)
      rw [ite_eq_right h2']
      rwa [ite_eq_right h2] at hcard
  · have h2' : ¬ m * (m - 1) / 2 + m ≤ n := by omega
    rw [ite_eq_right hmn, ite_eq_right h2', restrictedOmexFiberCount_eq_zero_of_lt (by omega)]

/-- Bijection for `restrictedOmoexFiber k n`: when `k ^ 2 ≤ n`, `restrictedOmoexFiberCount k n`
equals `# {y ∈ noOddOverlinePrefix (k + 1) (n - k ^ 2) | 2 * k + 1 ∉ y.1.parts}`. -/
theorem restrictedOmoexFiberCount_eq_card_filter {k n : ℕ} (hkn : k ^ 2 ≤ n) :
    restrictedOmoexFiberCount k n =
      ((noOddOverlinePrefix (k + 1) (n - k ^ 2)).filter (fun y ↦ 2 * k + 1 ∉ y.1.parts)).card := by
  rw [restrictedOmoexFiberCount_def]
  refine Finset.card_bij
    (fun x hx ↦
      let hmem := mem_restrictedOmoexFiber.mp hx
      (subParts x.1 (oddPrefix k) (oddPrefix_le_parts_of_lt_omoex hmem.2) (sum_oddPrefix k), x.2))
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨ho, hno⟩, hom⟩ := mem_restrictedOmoexFiber.mp hx
    obtain ⟨hodd, hIs⟩ := isOddOverpartition_iff.mp ho
    rw [Finset.mem_filter, mem_noOddOverlinePrefix]
    refine ⟨⟨isOddOverpartition_iff.mpr ⟨?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩, ?_⟩
    · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hodd ⊢
      exact fun a ha ↦ hodd a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
    · have hnot : j ∉ oddPrefix k := fun hmem ↦
        hno j (pos_of_mem_oddPrefix hmem)
          ((mem_oddPrefix.mp hmem).2.trans (by omega : 2 * k < omoex x)) hj
      exact Multiset.mem_toFinset.mpr
        (mem_subParts_of_notMem (Multiset.mem_toFinset.mp (hIs hj)) hnot)
    · have hjpos : 1 ≤ j := x.1.parts_pos (Multiset.mem_toFinset.mp (hIs hj))
      have hjodd : ¬ Even j := by
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hodd
        exact hodd j (Multiset.mem_toFinset.mp (hIs hj))
      have hne1 : j ≠ 2 * k + 1 := fun he ↦
        notMem_omoex x (hom ▸ he ▸ Multiset.mem_toFinset.mp (hIs hj))
      have hne2 : j ≠ 2 * k + 2 := fun he ↦ hjodd ⟨k + 1, by omega⟩
      by_contra! hle
      exact hno j hjpos (by omega) hj
    · intro hmem
      exact notMem_omoex x (hom ▸ Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem)
  · intro x hx y hy hxy
    have hpx := oddPrefix_le_parts_of_lt_omoex (mem_restrictedOmoexFiber.mp hx).2
    have hpy := oddPrefix_le_parts_of_lt_omoex (mem_restrictedOmoexFiber.mp hy).2
    exact Prod.ext (part_eq_of_sub_eq hpx hpy (congrArg (fun z ↦ z.1.parts) hxy))
      (Prod.mk.inj hxy).2
  · intro y hy
    simp only [Finset.mem_filter, mem_noOddOverlinePrefix] at hy
    rcases hy with ⟨⟨hyOdd, hlt⟩, hmnot⟩
    obtain ⟨hyodds, hIs⟩ := isOddOverpartition_iff.mp hyOdd
    let p := addParts y.1 (oddPrefix k) (fun _ ↦ pos_of_mem_oddPrefix) (sum_oddPrefix k) hkn
    have hp_odds : p ∈ odds n := odds_parts_add_oddPrefix hyodds (fun _ ↦ odd_of_mem_oddPrefix)
      (fun _ ↦ pos_of_mem_oddPrefix) (sum_oddPrefix k) hkn
    have hom : omoex (p, y.2) = 2 * k + 1 := (omoex_eq_iff (p, y.2) (2 * k + 1)).mpr
      ⟨⟨k, rfl⟩, fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with hmem | hmem
        · exact hmnot hmem
        · have := (mem_oddPrefix.mp hmem).2; omega,
      fun j hj hjm ↦ Multiset.mem_add.mpr
        (Or.inr (mem_oddPrefix.mpr ⟨hj, by obtain ⟨i, rfl⟩ := hj; omega⟩))⟩
    refine ⟨(p, y.2), mem_restrictedOmoexFiber.mpr
      ⟨⟨isOddOverpartition_iff.mpr ⟨hp_odds, fun j hj ↦ ?_⟩, fun j _ hjm hj ↦ ?_⟩, hom⟩, ?_⟩
    · exact Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hIs hj))))
    · have := hlt j hj; omega
    · exact Prod.ext (Nat.Partition.ext Multiset.add_sub_cancel_right) rfl

/-- Generating-function recurrence form of the `omoex` fiber bijection: for all `k n : ℕ`,
`restrictedOmoexFiberCount k n + [(k+1)^2 ≤ n] Q_{k+1}(n - (k+1)^2) =
[k^2 ≤ n] Q_{k+1}(n - k^2)`. -/
theorem restrictedOmoexFiberCount_add_eq (k n : ℕ) :
    restrictedOmoexFiberCount k n +
        (if (k + 1) ^ 2 ≤ n then noOddOverlinePrefixCount (k + 1) (n - (k + 1) ^ 2) else 0) =
      if k ^ 2 ≤ n then noOddOverlinePrefixCount (k + 1) (n - k ^ 2) else 0 := by
  have hsq : k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 := by ring
  by_cases hkn : k ^ 2 ≤ n
  · rw [ite_eq_left hkn, restrictedOmoexFiberCount_eq_card_filter hkn]
    have hcard := card_filter_noOddOverlinePrefix_notMem k (n - k ^ 2)
    have hiff : (k + 1) ^ 2 ≤ n ↔ 2 * k + 1 ≤ n - k ^ 2 := by omega
    by_cases h2 : 2 * k + 1 ≤ n - k ^ 2
    · have h2' : (k + 1) ^ 2 ≤ n := hiff.mpr h2
      rw [ite_eq_left h2', ← hsq, Nat.sub_add_eq]
      rwa [ite_eq_left h2] at hcard
    · have h2' : ¬ (k + 1) ^ 2 ≤ n := fun h ↦ h2 (hiff.mp h)
      rw [ite_eq_right h2']
      rwa [ite_eq_right h2] at hcard
  · have h2' : ¬ (k + 1) ^ 2 ≤ n := fun h ↦ by omega
    rw [ite_eq_right hkn, ite_eq_right h2', restrictedOmoexFiberCount_eq_zero_of_lt (by omega)]

/-- Exact bijection for `restrictedTildeOmexFiber m n`: for `1 ≤ m` and every `n : ℕ`,
`restrictedTildeOmexFiberCount m n = if m ^ 2 ≤ n then noOverlinePrefixCount m (n - m ^ 2) else 0`.
-/
theorem restrictedTildeOmexFiberCount_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    restrictedTildeOmexFiberCount m n =
      if m ^ 2 ≤ n then noOverlinePrefixCount m (n - m ^ 2) else 0 := by
  by_cases hmn : m ^ 2 ≤ n
  · rw [ite_eq_left hmn, restrictedTildeOmexFiberCount_def, noOverlinePrefixCount_def]
    let t : Multiset ℕ := prefixIco m + prefixIco m + {m}
    have htpos : ∀ a ∈ t, 0 < a := fun a ha ↦ by
      rcases Multiset.mem_add.mp ha with ha | ha
      · rcases Multiset.mem_add.mp ha with ha | ha <;> exact pos_of_mem_prefixIco ha
      · rw [Multiset.mem_singleton] at ha; omega
    have htsum : t.sum = m ^ 2 := sum_two_prefixIco_add m hm
    refine Finset.card_bij
      (fun x hx ↦
        let hmem := mem_restrictedTildeOmexFiber.mp hx
        (subParts x.1 t (two_prefixIco_add_le_parts hmem.1 hmem.2) htsum, x.2.filter (m < ·)))
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxR, hxm⟩ := mem_restrictedTildeOmexFiber.mp hx
      have hcnt := isRestrictedTildeOmex_iff_counts.mp hxR
      rw [mem_noOverlinePrefix]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ (Finset.mem_filter.mp hj).2⟩
      rw [Finset.mem_filter] at hj
      have hj_parts : j ∈ x.1.parts := Multiset.mem_toFinset.mp (hcnt.1 hj.1)
      have hj_not : j ∉ t := fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with hmem | hmem
        · rcases Multiset.mem_add.mp hmem with hmem | hmem <;>
            have := (mem_prefixIco.mp hmem).2 <;> omega
        · rw [Multiset.mem_singleton] at hmem; omega
      exact Multiset.mem_toFinset.mpr (mem_subParts_of_notMem hj_parts hj_not)
    · intro x hx y hy hxy
      obtain ⟨hxR, hxm⟩ := mem_restrictedTildeOmexFiber.mp hx
      obtain ⟨hyR, hym⟩ := mem_restrictedTildeOmexFiber.mp hy
      have hcx := isRestrictedTildeOmex_iff_counts.mp hxR
      have hcy := isRestrictedTildeOmex_iff_counts.mp hyR
      have hp := part_eq_of_sub_eq (two_prefixIco_add_le_parts hxR hxm)
        (two_prefixIco_add_le_parts hyR hym) (congrArg (fun z ↦ z.1.parts) hxy)
      have hS := congrArg (fun S ↦ S ∪ Finset.Ico 1 m) (Prod.mk.inj hxy).2
      rw [filter_lt_union_Ico_eq (fun a ha ↦ x.1.parts_pos (Multiset.mem_toFinset.mp (hcx.1 ha)))
          (fun j hj1 hjm ↦ (hcx.2.1 j hj1 (hxm ▸ hjm)).1) (hxm ▸ notMem_tildeOmex x),
        filter_lt_union_Ico_eq (fun a ha ↦ y.1.parts_pos (Multiset.mem_toFinset.mp (hcy.1 ha)))
          (fun j hj1 hjm ↦ (hcy.2.1 j hj1 (hym ▸ hjm)).1) (hym ▸ notMem_tildeOmex y)] at hS
      exact Prod.ext hp hS
    · intro y hy
      obtain ⟨hIs, hlt⟩ := mem_noOverlinePrefix.mp hy
      let p := addParts y.1 t htpos htsum hmn
      let S := y.2 ∪ Finset.Ico 1 m
      have htilde : tildeOmex (p, S) = m := (tildeOmex_eq_iff (p, S) m).mpr
        ⟨hm, fun hmem ↦ by
          rcases Finset.mem_union.mp hmem with hmem | hmem
          · exact absurd (hlt m hmem) (lt_irrefl m)
          · exact absurd (Finset.mem_Ico.mp hmem).2 (lt_irrefl m),
        fun j hj1 hjm ↦ Finset.mem_union.mpr (Or.inr (Finset.mem_Ico.mpr ⟨hj1, hjm⟩))⟩
      have hxR : IsRestrictedTildeOmex (p, S) := isRestrictedTildeOmex_iff_counts.mpr
        ⟨fun a ha ↦ by
          rcases Finset.mem_union.mp ha with ha | ha
          · exact Multiset.mem_toFinset.mpr
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hIs ha))))
          · exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
                (mem_prefixIco.mpr (Finset.mem_Ico.mp ha))))))))
        , fun j hj1 hjm ↦ by
          rw [htilde] at hjm
          refine ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_Ico.mpr ⟨hj1, hjm⟩)), ?_⟩
          have hmem : j ∈ prefixIco m := mem_prefixIco.mpr ⟨hj1, hjm⟩
          have h1 : 1 ≤ (prefixIco m).count j := Multiset.one_le_count_iff_mem.mpr hmem
          change 2 ≤ (y.1.parts + (prefixIco m + prefixIco m + {m})).count j
          simp only [Multiset.count_add]; omega
        , by
          rw [htilde]
          exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_singleton.mpr rfl))))⟩
      refine ⟨(p, S), mem_restrictedTildeOmexFiber.mpr ⟨hxR, htilde⟩, ?_⟩
      exact Prod.ext (Nat.Partition.ext Multiset.add_sub_cancel_right)
        (filter_lt_union_Ico_cancel y.2 m hlt)
  · rw [ite_eq_right hmn, restrictedTildeOmexFiberCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxR, hxm⟩ := mem_restrictedTildeOmexFiber.mp hx
    have hle := le_sum_of_sub (two_prefixIco_add_le_parts hxR hxm) (sum_two_prefixIco_add m hm)
    omega

/-- Exact bijection for `restrictedTildeOmoexFiber k n`: for every `k n : ℕ`,
`restrictedTildeOmoexFiberCount k n =
if 2 * k ^ 2 + 2 * k + 1 ≤ n then noOddOverlinePrefixCount (k + 1) (n - (2 * k ^ 2 + 2 * k + 1))
else 0`. -/
theorem restrictedTildeOmoexFiberCount_eq (k n : ℕ) :
    restrictedTildeOmoexFiberCount k n =
      if 2 * k ^ 2 + 2 * k + 1 ≤ n
        then noOddOverlinePrefixCount (k + 1) (n - (2 * k ^ 2 + 2 * k + 1)) else 0 := by
  let d := 2 * k ^ 2 + 2 * k + 1
  let t : Multiset ℕ := oddPrefix k + oddPrefix k + {2 * k + 1}
  let F : Finset ℕ := (Finset.range k).image (fun i ↦ 2 * i + 1)
  have htodd : ∀ a ∈ t, Odd a := fun a ha ↦ by
    rcases Multiset.mem_add.mp ha with ha | ha
    · rcases Multiset.mem_add.mp ha with ha | ha <;> exact odd_of_mem_oddPrefix ha
    · rw [Multiset.mem_singleton] at ha; subst ha; exact ⟨k, rfl⟩
  have htpos : ∀ a ∈ t, 0 < a := fun a ha ↦ by obtain ⟨j, rfl⟩ := htodd a ha; omega
  have htsum : t.sum = d := sum_two_oddPrefix_add k
  by_cases hkn : d ≤ n
  · rw [ite_eq_left hkn, restrictedTildeOmoexFiberCount_def, noOddOverlinePrefixCount_def]
    refine Finset.card_bij
      (fun x hx ↦
        let hmem := mem_restrictedTildeOmoexFiber.mp hx
        (subParts x.1 t (two_oddPrefix_add_le_parts hmem.1 hmem.2) htsum,
          x.2.filter (2 * k + 1 < ·)))
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxR, hxk⟩ := mem_restrictedTildeOmoexFiber.mp hx
      have hcnt := isRestrictedTildeOmoex_iff_counts.mp hxR
      obtain ⟨hodd, hIs⟩ := isOddOverpartition_iff.mp hcnt.1
      rw [mem_noOddOverlinePrefix, isOddOverpartition_iff]
      refine ⟨⟨?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
      · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hodd ⊢
        exact fun a ha ↦ hodd a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
      · rw [Finset.mem_filter] at hj
        have hj_parts : j ∈ x.1.parts := Multiset.mem_toFinset.mp (hIs hj.1)
        have hj_not : j ∉ t := fun hmem ↦ by
          rcases Multiset.mem_add.mp hmem with hmem | hmem
          · rcases Multiset.mem_add.mp hmem with hmem | hmem <;>
              have := (mem_oddPrefix.mp hmem).2 <;> omega
          · rw [Multiset.mem_singleton] at hmem; omega
        exact Multiset.mem_toFinset.mpr (mem_subParts_of_notMem hj_parts hj_not)
      · rw [Finset.mem_filter] at hj
        have hjodd : ¬ Even j := by
          simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hodd
          exact hodd j (Multiset.mem_toFinset.mp (hIs hj.1))
        have hne : j ≠ 2 * k + 2 := fun he ↦ hjodd ⟨k + 1, by omega⟩
        omega
    · intro x hx y hy hxy
      obtain ⟨hxR, hxk⟩ := mem_restrictedTildeOmoexFiber.mp hx
      obtain ⟨hyR, hyk⟩ := mem_restrictedTildeOmoexFiber.mp hy
      have hcx := isRestrictedTildeOmoex_iff_counts.mp hxR
      have hcy := isRestrictedTildeOmoex_iff_counts.mp hyR
      obtain ⟨hxodds, hxIs⟩ := isOddOverpartition_iff.mp hcx.1
      obtain ⟨hyodds, hyIs⟩ := isOddOverpartition_iff.mp hcy.1
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hxodds hyodds
      have hp := part_eq_of_sub_eq (two_oddPrefix_add_le_parts hxR hxk)
        (two_oddPrefix_add_le_parts hyR hyk) (congrArg (fun z ↦ z.1.parts) hxy)
      have hS := congrArg (fun S ↦ S ∪ F) (Prod.mk.inj hxy).2
      rw [filter_lt_union_oddFinset_eq
            (fun a ha ↦ Nat.not_even_iff_odd.mp (hxodds a (Multiset.mem_toFinset.mp (hxIs ha))))
            (fun j hj hjm ↦ (hcx.2.1 j hj (hxk ▸ hjm)).1) (hxk ▸ notMem_tildeOmoex x),
          filter_lt_union_oddFinset_eq
            (fun a ha ↦ Nat.not_even_iff_odd.mp (hyodds a (Multiset.mem_toFinset.mp (hyIs ha))))
            (fun j hj hjm ↦ (hcy.2.1 j hj (hyk ▸ hjm)).1) (hyk ▸ notMem_tildeOmoex y)] at hS
      exact Prod.ext hp hS
    · intro y hy
      obtain ⟨hyOdd, hlt⟩ := mem_noOddOverlinePrefix.mp hy
      obtain ⟨hyodds, hIs⟩ := isOddOverpartition_iff.mp hyOdd
      let p := addParts y.1 t htpos htsum hkn
      have hp_odds : p ∈ odds n := odds_parts_add_oddPrefix hyodds htodd htpos htsum hkn
      let S := y.2 ∪ F
      have htilde : tildeOmoex (p, S) = 2 * k + 1 := (tildeOmoex_eq_iff (p, S) (2 * k + 1)).mpr
        ⟨⟨k, rfl⟩, fun hmem ↦ by
          rcases Finset.mem_union.mp hmem with hmem | hmem
          · have := hlt (2 * k + 1) hmem; omega
          · rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
            rw [Finset.mem_range] at hi
            omega,
        fun j hj hjm ↦ Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          (by obtain ⟨i, rfl⟩ := hj; exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)))⟩
      have hxR : IsRestrictedTildeOmoex (p, S) := isRestrictedTildeOmoex_iff_counts.mpr
        ⟨isOddOverpartition_iff.mpr ⟨hp_odds, fun a ha ↦ by
          rcases Finset.mem_union.mp ha with ha | ha
          · exact Multiset.mem_toFinset.mpr
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hIs ha))))
          · rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
            exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
                (mem_oddPrefix.mpr ⟨⟨i, rfl⟩,
                  by rw [Finset.mem_range] at hi; omega⟩)))))))⟩
        , fun j hj hjm ↦ by
          rw [htilde] at hjm
          obtain ⟨i, rfl⟩ := hj
          have hi : i < k := by omega
          refine ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr hi, rfl⟩)), ?_⟩
          have hmem : 2 * i + 1 ∈ oddPrefix k := mem_oddPrefix.mpr ⟨⟨i, rfl⟩, by omega⟩
          have h1 : 1 ≤ (oddPrefix k).count (2 * i + 1) := Multiset.one_le_count_iff_mem.mpr hmem
          change 2 ≤ (y.1.parts + (oddPrefix k + oddPrefix k + {2 * k + 1})).count (2 * i + 1)
          simp only [Multiset.count_add]; omega
        , by
          rw [htilde]
          exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr
            (Multiset.mem_singleton.mpr rfl))))⟩
      refine ⟨(p, S), mem_restrictedTildeOmoexFiber.mpr ⟨hxR, htilde⟩, ?_⟩
      exact Prod.ext (Nat.Partition.ext Multiset.add_sub_cancel_right)
        (filter_lt_union_oddFinset_cancel y.2 k hlt)
  · rw [ite_eq_right hkn, restrictedTildeOmoexFiberCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxR, hxk⟩ := mem_restrictedTildeOmoexFiber.mp hx
    have hle := le_sum_of_sub (two_oddPrefix_add_le_parts hxR hxk) htsum
    omega

end FiberBijections

/-! ### Small Exact Evaluations and Section 1.2 vs Section 3.4--3.5 Discrepancy Witnesses -/

section SmallEvaluations

private theorem noOverlinePrefixCount_of_gt {k n : ℕ} (h : n < k + 1) :
    noOverlinePrefixCount k n = noOverlinePrefixCount (k + 1) n := by
  have hrec := noOverlinePrefixCount_eq_add k n
  rw [ite_eq_right (by omega : ¬ k + 1 ≤ n), add_zero] at hrec
  exact hrec

private theorem noOddOverlinePrefixCount_of_gt {k n : ℕ} (h : n < 2 * k + 1) :
    noOddOverlinePrefixCount k n = noOddOverlinePrefixCount (k + 1) n := by
  have hrec := noOddOverlinePrefixCount_eq_add k n
  rw [ite_eq_right (by omega : ¬ 2 * k + 1 ≤ n), add_zero] at hrec
  exact hrec

private theorem noOverlinePrefixCount_one_one : noOverlinePrefixCount 1 1 = 1 := by
  have h0 := noOverlinePrefixCount_eq_add 0 1
  change noOverlinePrefixCount 0 1 = noOverlinePrefixCount 1 1 +
    (if 1 ≤ 1 then noOverlinePrefixCount 1 (1 - 1) else 0) at h0
  rw [noOverlinePrefixCount_zero, overpartitionCount_one, ite_eq_left le_rfl,
    Nat.sub_self, noOverlinePrefixCount_zero_right] at h0
  omega

private theorem noOverlinePrefixCount_one_two : noOverlinePrefixCount 1 2 = 3 := by
  have h0 := noOverlinePrefixCount_eq_add 0 2
  change noOverlinePrefixCount 0 2 = noOverlinePrefixCount 1 2 +
    (if 1 ≤ 2 then noOverlinePrefixCount 1 (2 - 1) else 0) at h0
  rw [noOverlinePrefixCount_zero, overpartitionCount_two, ite_eq_left (by omega : 1 ≤ 2),
    show 2 - 1 = 1 by rfl, noOverlinePrefixCount_one_one] at h0
  omega

private theorem noOverlinePrefixCount_one_three : noOverlinePrefixCount 1 3 = 5 := by
  have h0 := noOverlinePrefixCount_eq_add 0 3
  change noOverlinePrefixCount 0 3 = noOverlinePrefixCount 1 3 +
    (if 1 ≤ 3 then noOverlinePrefixCount 1 (3 - 1) else 0) at h0
  rw [noOverlinePrefixCount_zero, overpartitionCount_three, ite_eq_left (by omega : 1 ≤ 3),
    show 3 - 1 = 2 by rfl, noOverlinePrefixCount_one_two] at h0
  omega

private theorem noOverlinePrefixCount_two_two : noOverlinePrefixCount 2 2 = 2 := by
  have h1 := noOverlinePrefixCount_eq_add 1 2
  change noOverlinePrefixCount 1 2 = noOverlinePrefixCount 2 2 +
    (if 2 ≤ 2 then noOverlinePrefixCount 2 (2 - 2) else 0) at h1
  rw [noOverlinePrefixCount_one_two, ite_eq_left le_rfl, Nat.sub_self,
    noOverlinePrefixCount_zero_right] at h1
  omega

private theorem noOddOverlinePrefixCount_one_one : noOddOverlinePrefixCount 1 1 = 1 := by
  have h0 := noOddOverlinePrefixCount_eq_add 0 1
  change noOddOverlinePrefixCount 0 1 = noOddOverlinePrefixCount 1 1 +
    (if 1 ≤ 1 then noOddOverlinePrefixCount 1 (1 - 1) else 0) at h0
  rw [noOddOverlinePrefixCount_zero, oddOverpartitionCount_one, ite_eq_left le_rfl,
    Nat.sub_self, noOddOverlinePrefixCount_zero_right] at h0
  omega

private theorem noOddOverlinePrefixCount_one_two : noOddOverlinePrefixCount 1 2 = 1 := by
  have h0 := noOddOverlinePrefixCount_eq_add 0 2
  change noOddOverlinePrefixCount 0 2 = noOddOverlinePrefixCount 1 2 +
    (if 1 ≤ 2 then noOddOverlinePrefixCount 1 (2 - 1) else 0) at h0
  rw [noOddOverlinePrefixCount_zero, oddOverpartitionCount_two, ite_eq_left (by omega : 1 ≤ 2),
    show 2 - 1 = 1 by rfl, noOddOverlinePrefixCount_one_one] at h0
  omega

private theorem noOddOverlinePrefixCount_one_three : noOddOverlinePrefixCount 1 3 = 3 := by
  have h0 := noOddOverlinePrefixCount_eq_add 0 3
  change noOddOverlinePrefixCount 0 3 = noOddOverlinePrefixCount 1 3 +
    (if 1 ≤ 3 then noOddOverlinePrefixCount 1 (3 - 1) else 0) at h0
  rw [noOddOverlinePrefixCount_zero, oddOverpartitionCount_three, ite_eq_left (by omega : 1 ≤ 3),
    show 3 - 1 = 2 by rfl, noOddOverlinePrefixCount_one_two] at h0
  omega

private theorem noOddOverlinePrefixCount_two_two : noOddOverlinePrefixCount 2 2 = 1 := by
  rw [← noOddOverlinePrefixCount_of_gt (by omega : 2 < 2 * 1 + 1),
    noOddOverlinePrefixCount_one_two]

private theorem noOverlinePrefixCount_two_zero : noOverlinePrefixCount 2 0 = 1 :=
  noOverlinePrefixCount_zero_right 2

private theorem noOverlinePrefixCount_three_zero : noOverlinePrefixCount 3 0 = 1 :=
  noOverlinePrefixCount_zero_right 3

private theorem restrictedOmexFiberCount_one_one : restrictedOmexFiberCount 1 1 = 0 := by
  have h := restrictedOmexFiberCount_add_eq (m := 1) le_rfl 1
  change restrictedOmexFiberCount 1 1 + (if 1 ≤ 1 then noOverlinePrefixCount 1 0 else 0) =
    if 0 ≤ 1 then noOverlinePrefixCount 1 1 else 0 at h
  rw [ite_eq_left le_rfl, ite_eq_left (Nat.zero_le 1), noOverlinePrefixCount_zero_right,
    noOverlinePrefixCount_one_one] at h
  omega

private theorem restrictedOmexFiberCount_two_one : restrictedOmexFiberCount 2 1 = 1 := by
  have h := restrictedOmexFiberCount_add_eq (m := 2) (by decide) 1
  have hlt : ¬ (2 * (2 - 1) / 2 + 2 ≤ 1) := by decide
  have hle : 2 * (2 - 1) / 2 ≤ 1 := by decide
  rw [ite_eq_right hlt, add_zero, ite_eq_left hle, show 1 - 2 * (2 - 1) / 2 = 0 by decide,
    noOverlinePrefixCount_zero_right] at h
  exact h

private theorem restrictedOmoexFiberCount_zero_one : restrictedOmoexFiberCount 0 1 = 0 := by
  have h := restrictedOmoexFiberCount_add_eq 0 1
  change restrictedOmoexFiberCount 0 1 + (if 1 ≤ 1 then noOddOverlinePrefixCount 1 0 else 0) =
    if 0 ≤ 1 then noOddOverlinePrefixCount 1 1 else 0 at h
  rw [ite_eq_left le_rfl, ite_eq_left (Nat.zero_le 1), noOddOverlinePrefixCount_zero_right,
    noOddOverlinePrefixCount_one_one] at h
  omega

private theorem restrictedOmoexFiberCount_one_one : restrictedOmoexFiberCount 1 1 = 1 := by
  have h := restrictedOmoexFiberCount_add_eq 1 1
  have hlt : ¬ ((1 + 1) ^ 2 ≤ 1) := by decide
  rw [ite_eq_right hlt, add_zero, ite_eq_left (by decide : 1 ^ 2 ≤ 1),
    show 1 - 1 ^ 2 = 0 by rfl, noOddOverlinePrefixCount_zero_right] at h
  exact h

/-- Section 1 benchmark value `\overline{m}(3) = 4`. -/
theorem restrictedOmexCount_three : restrictedOmexCount 3 = 4 := by
  rw [restrictedOmexCount_eq_sum_range]
  have hf1 : restrictedOmexFiberCount 1 3 = 2 := by
    have h := restrictedOmexFiberCount_add_eq (m := 1) le_rfl 3
    change restrictedOmexFiberCount 1 3 + (if 1 ≤ 3 then noOverlinePrefixCount 1 2 else 0) =
      if 0 ≤ 3 then noOverlinePrefixCount 1 3 else 0 at h
    rw [ite_eq_left (by decide : 1 ≤ 3), ite_eq_left (by decide : 0 ≤ 3),
      noOverlinePrefixCount_one_two, noOverlinePrefixCount_one_three] at h
    omega
  have hf2 : restrictedOmexFiberCount 2 3 = 1 := by
    have h := restrictedOmexFiberCount_add_eq (m := 2) (by decide) 3
    have h1 : 2 * (2 - 1) / 2 + 2 ≤ 3 := by decide
    have h2 : 2 * (2 - 1) / 2 ≤ 3 := by decide
    rw [ite_eq_left h1, ite_eq_left h2] at h
    change restrictedOmexFiberCount 2 3 + noOverlinePrefixCount 2 0 =
      noOverlinePrefixCount 2 2 at h
    rw [noOverlinePrefixCount_two_zero, noOverlinePrefixCount_two_two] at h
    omega
  have hf3 : restrictedOmexFiberCount 3 3 = 1 := by
    have h := restrictedOmexFiberCount_add_eq (m := 3) (by decide) 3
    have h1 : ¬ (3 * (3 - 1) / 2 + 3 ≤ 3) := by decide
    have h2 : 3 * (3 - 1) / 2 ≤ 3 := by decide
    rw [ite_eq_right h1, add_zero, ite_eq_left h2] at h
    change restrictedOmexFiberCount 3 3 = noOverlinePrefixCount 3 0 at h
    rw [noOverlinePrefixCount_three_zero] at h
    exact h
  have hf4 : restrictedOmexFiberCount 4 3 = 0 :=
    restrictedOmexFiberCount_eq_zero_of_lt (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, restrictedOmexFiberCount_zero_left, hf1, hf2, hf3, hf4]

/-- Section 1 benchmark value `\overline{m}_o(3) = 3`. -/
theorem restrictedOmoexCount_three : restrictedOmoexCount 3 = 3 := by
  rw [restrictedOmoexCount_eq_sum_range]
  have hf0 : restrictedOmoexFiberCount 0 3 = 2 := by
    have h := restrictedOmoexFiberCount_add_eq 0 3
    rw [ite_eq_left (by decide : (0 + 1) ^ 2 ≤ 3), ite_eq_left (by decide : 0 ^ 2 ≤ 3)] at h
    change restrictedOmoexFiberCount 0 3 + noOddOverlinePrefixCount 1 2 =
      noOddOverlinePrefixCount 1 3 at h
    rw [noOddOverlinePrefixCount_one_two, noOddOverlinePrefixCount_one_three] at h
    omega
  have hf1 : restrictedOmoexFiberCount 1 3 = 1 := by
    have h := restrictedOmoexFiberCount_add_eq 1 3
    rw [ite_eq_right (by decide : ¬ (1 + 1) ^ 2 ≤ 3), add_zero,
      ite_eq_left (by decide : 1 ^ 2 ≤ 3)] at h
    change restrictedOmoexFiberCount 1 3 = noOddOverlinePrefixCount 2 2 at h
    rw [noOddOverlinePrefixCount_two_two] at h
    exact h
  have hf2 : restrictedOmoexFiberCount 2 3 = 0 :=
    restrictedOmoexFiberCount_eq_zero_of_lt (by decide)
  have hf3 : restrictedOmoexFiberCount 3 3 = 0 :=
    restrictedOmoexFiberCount_eq_zero_of_lt (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hf0, hf1, hf2, hf3]

/-- Section 1 benchmark value `\widetilde{m}(3) = 3`. -/
theorem restrictedTildeOmexCount_three : restrictedTildeOmexCount 3 = 3 := by
  rw [restrictedTildeOmexCount_eq_sum_range]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, restrictedTildeOmexFiberCount_zero_left,
    restrictedTildeOmexFiberCount_eq (m := 1) le_rfl 3,
    restrictedTildeOmexFiberCount_eq (m := 2) (by decide) 3,
    restrictedTildeOmexFiberCount_eq (m := 3) (by decide) 3,
    restrictedTildeOmexFiberCount_eq (m := 4) (by decide) 3]
  simp [noOverlinePrefixCount_one_two]

/-- Section 1 benchmark value `\widetilde{m}_o(3) = 1`. -/
theorem restrictedTildeOmoexCount_three : restrictedTildeOmoexCount 3 = 1 := by
  rw [restrictedTildeOmoexCount_eq_sum_range]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    restrictedTildeOmoexFiberCount_eq 0 3, restrictedTildeOmoexFiberCount_eq 1 3,
    restrictedTildeOmoexFiberCount_eq 2 3, restrictedTildeOmoexFiberCount_eq 3 3]
  simp [noOddOverlinePrefixCount_one_two]

/-- Exact evaluation of the unrestricted sum `\sigma\mathrm{omex}(1) = 4`. -/
theorem sigmaOmex_one : sigmaOmex 1 = 4 := by
  rw [sigmaOmex_def]
  have himg : overpartitions 1 = {(default, ∅), (default, {1})} := by
    ext ⟨p, S⟩
    have hp1 : (default : Nat.Partition 1).parts = {1} := by simp
    rw [mem_overpartitions, isOverpartition_iff, Subsingleton.elim p default, hp1,
      Multiset.toFinset_singleton, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Prod.mk.injEq]
    simp only [true_and, Finset.subset_singleton_iff]
  rw [himg, Finset.sum_pair (by decide)]
  have h1 : omex ((default : Nat.Partition 1), (∅ : Finset ℕ)) = 2 := by
    rw [omex_eq_iff]
    refine ⟨by decide, fun h ↦ by have := le_of_mem_parts h; omega, fun j hj1 hjm ↦ ?_⟩
    obtain rfl : j = 1 := by omega
    have hsum := (default : Nat.Partition 1).parts_sum
    by_contra hnot
    have h0 : (default : Nat.Partition 1).parts = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
        have hpos := (default : Nat.Partition 1).parts_pos ha
        have hle := le_of_mem_parts ha
        obtain rfl : a = 1 := by omega
        exact hnot ha
    rw [h0, Multiset.sum_zero] at hsum; omega
  have h2 : omex ((default : Nat.Partition 1), ({1} : Finset ℕ)) = 2 := by
    simpa [omex_eq_iff] using h1
  rw [h1, h2]

/-- Exact evaluation of the restricted sum `\sum_{\pi \in \mathcal{A}(1)} \mathrm{omex}(\pi) = 2`,
strictly smaller than `sigmaOmex 1 = 4`. -/
theorem sigmaRestrictedOmex_one : sigmaRestrictedOmex 1 = 2 := by
  rw [sigmaRestrictedOmex_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, zero_mul, zero_add, restrictedOmexFiberCount_one_one, mul_zero,
    zero_add, restrictedOmexFiberCount_two_one, mul_one]

/-- Exact evaluation of the unrestricted odd sum `\sigma\mathrm{omoex}(1) = 6`. -/
theorem sigmaOmoex_one : sigmaOmoex 1 = 6 := by
  rw [sigmaOmoex_def]
  have himg : oddOverpartitions 1 = {(default, ∅), (default, {1})} := by
    ext ⟨p, S⟩
    have hp1 : (default : Nat.Partition 1).parts = {1} := by simp
    have hmem : (default : Nat.Partition 1) ∈ odds 1 := by
      simp [odds, restricted]
    rw [mem_oddOverpartitions, isOddOverpartition_iff, Subsingleton.elim p default, hp1,
      Multiset.toFinset_singleton, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Prod.mk.injEq]
    simp only [true_and, hmem, Finset.subset_singleton_iff]
  rw [himg, Finset.sum_pair (by decide)]
  have h1 : omoex ((default : Nat.Partition 1), (∅ : Finset ℕ)) = 3 := by
    rw [omoex_eq_iff]
    refine ⟨⟨1, rfl⟩, fun h ↦ by have := le_of_mem_parts h; omega, fun j hj hjm ↦ ?_⟩
    obtain rfl : j = 1 := by obtain ⟨k, rfl⟩ := hj; omega
    have hsum := (default : Nat.Partition 1).parts_sum
    by_contra hnot
    have h0 : (default : Nat.Partition 1).parts = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
        have hpos := (default : Nat.Partition 1).parts_pos ha
        have hle := le_of_mem_parts ha
        obtain rfl : a = 1 := by omega
        exact hnot ha
    rw [h0, Multiset.sum_zero] at hsum; omega
  have h2 : omoex ((default : Nat.Partition 1), ({1} : Finset ℕ)) = 3 := by
    simpa [omoex_eq_iff] using h1
  rw [h1, h2]

/-- Exact evaluation of the half-shifted restricted odd sum `sigmaRestrictedHalfOmoex 1 = 2`,
strictly smaller than `sigmaOmoex 1 = 6`. -/
theorem sigmaRestrictedHalfOmoex_one : sigmaRestrictedHalfOmoex 1 = 2 := by
  rw [sigmaRestrictedHalfOmoex_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one,
    restrictedOmoexFiberCount_zero_one, mul_zero, zero_add, restrictedOmoexFiberCount_one_one,
    mul_one]

/-- Exact evaluation of the restricted odd sum `sigmaRestrictedOmoex 1 = 3`, strictly between
`sigmaRestrictedHalfOmoex 1 = 2` and `sigmaOmoex 1 = 6`. -/
theorem sigmaRestrictedOmoex_one : sigmaRestrictedOmoex 1 = 3 := by
  have h2 := two_mul_sigmaRestrictedHalfOmoex 1
  have hcnt : restrictedOmoexCount 1 = 1 := by
    rw [restrictedOmoexCount_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one,
      restrictedOmoexFiberCount_zero_one, restrictedOmoexFiberCount_one_one]
  rw [sigmaRestrictedHalfOmoex_one, hcnt] at h2
  omega

end SmallEvaluations

end Papers.arxiv_2409_06121
