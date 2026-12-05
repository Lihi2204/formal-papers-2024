module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.PermBijection

import Mathlib.Data.Finset.Sort

/-!
# Dyck-Path Peak Up-Runs and Top-Row Entry Gaps

This module defines the consecutive-difference infrastructure, Dyck-path peak up-run composition
`peakUpRuns`, and top-row gap composition `topRowGapList` / multiset `topRowGapMultiset`, and
proves that `avoids321DyckWordEquiv` composed with `alphaEquiv` reverses `topRowGapList` into
`peakUpRuns` (`\label{cor:321_bij2}` of `arXiv:2410.04860`).

## Main declarations

- `Papers.arxiv_2410_04860.adjDiffs`, `Papers.arxiv_2410_04860.partialSums`.
- `Papers.arxiv_2410_04860.peakUpRuns`, `Papers.arxiv_2410_04860.length_peakUpRuns`,
  `Papers.arxiv_2410_04860.one_le_of_mem_peakUpRuns`,
  `Papers.arxiv_2410_04860.sum_peakUpRuns`.
- `Papers.arxiv_2410_04860.topRowGapList`, `Papers.arxiv_2410_04860.topRowGapMultiset`,
  `Papers.arxiv_2410_04860.length_topRowGapList`,
  `Papers.arxiv_2410_04860.card_topRowGapMultiset`,
  `Papers.arxiv_2410_04860.one_le_of_mem_topRowGapMultiset`,
  `Papers.arxiv_2410_04860.sum_topRowGapMultiset`.
- `Papers.arxiv_2410_04860.peakUpRuns_avoids321DyckWordEquiv_alphaEquiv`,
  `Papers.arxiv_2410_04860.multiset_peakUpRuns_avoids321DyckWordEquiv_alphaEquiv`,
  `Papers.arxiv_2410_04860.card_peakFinset_avoids321DyckWordEquiv_alphaEquiv`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`,
Section 2, lines 273–296).

## Formalization Notes

None in this module (Section 2 refinement errata are proved in `PermRefinements.lean`).
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Order TauCeti DyckStep

/-! ### Consecutive differences and partial sums -/

/-- Two strictly increasing lists with identical membership are equal. -/
lemma eq_of_pairwise_lt_ext {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·)) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ :=
  ((List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)).mpr hm).eq_of_pairwise
    (fun _ _ _ _ hlt hgt ↦ absurd hlt (not_lt_of_gt hgt)) h1 h2

private lemma pairwise_lt_map_of_strictMono {α β : Type*} [Preorder α] [Preorder β] {l : List α}
    (hl : l.Pairwise (· < ·)) {f : α → β} (hf : ∀ a ∈ l, ∀ b ∈ l, a < b → f a < f b) :
    (l.map f).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hl; rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, ih hl.2 fun x hx y hy hxy ↦
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hf a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) (hl.1 b hb)

/-- Successive differences `(x₁ - prev, x₂ - x₁, ...)` of a list of natural numbers. -/
def adjDiffs (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - prev) :: adjDiffs x xs

/-- Definitional characterization of `adjDiffs`. -/
theorem adjDiffs_def (prev : ℕ) :
    adjDiffs prev = fun l ↦ match l with | [] => [] | x :: xs => (x - prev) :: adjDiffs x xs := by
  funext l; cases l <;> rfl

@[simp] theorem adjDiffs_nil (prev : ℕ) : adjDiffs prev [] = [] := (rfl)

@[simp] theorem adjDiffs_cons (prev x : ℕ) (xs : List ℕ) :
    adjDiffs prev (x :: xs) = (x - prev) :: adjDiffs x xs := (rfl)

/-- Prefix partial sums `(acc + c₁, acc + c₁ + c₂, ...)` starting from `acc`. -/
def partialSums (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => (acc + c) :: partialSums (acc + c) cs

/-- Definitional characterization of `partialSums`. -/
theorem partialSums_def (acc : ℕ) :
    partialSums acc = fun l ↦
      match l with | [] => [] | c :: cs => (acc + c) :: partialSums (acc + c) cs := by
  funext l; cases l <;> rfl

@[simp] theorem partialSums_nil (acc : ℕ) : partialSums acc [] = [] := (rfl)

@[simp] theorem partialSums_cons (acc c : ℕ) (cs : List ℕ) :
    partialSums acc (c :: cs) = (acc + c) :: partialSums (acc + c) cs := (rfl)

private lemma adjDiffs_eq_zipWith (prev : ℕ) (xs : List ℕ) :
    adjDiffs prev xs = List.zipWith (· - ·) xs (prev :: xs) := by
  induction xs generalizing prev with | nil => rfl | cons x xs ih => simp [ih x]

private lemma length_adjDiffs (prev : ℕ) (xs : List ℕ) :
    (adjDiffs prev xs).length = xs.length := by
  induction xs generalizing prev with | nil => rfl | cons x xs ih => simp [ih x]

/-- Successive differences invert prefix partial sums. -/
theorem adjDiffs_partialSums (acc : ℕ) (cs : List ℕ) :
    adjDiffs acc (partialSums acc cs) = cs := by
  induction cs generalizing acc with | nil => rfl | cons c cs ih => simp [ih]

private lemma one_le_mem_adjDiffs {prev : ℕ} : ∀ {xs : List ℕ},
    (∀ x ∈ xs, prev < x) → xs.Pairwise (· < ·) → ∀ {c : ℕ}, c ∈ adjDiffs prev xs → 1 ≤ c
  | [], _, _, _, hc => by cases hc
  | x :: xs, hprev, hpw, _, hc => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hc with rfl | hmem
    · have := hprev x (List.mem_cons_self ..); omega
    · exact one_le_mem_adjDiffs hpw.1 hpw.2 hmem

private lemma sum_adjDiffs {prev : ℕ} : ∀ {xs : List ℕ},
    (∀ x ∈ xs, prev ≤ x) → xs.Pairwise (· ≤ ·) →
    (adjDiffs prev xs).sum = if h : xs = [] then 0 else xs.getLast h - prev
  | [], _, _ => by simp
  | [x], _, _ => by simp
  | x :: y :: ys, hprev, hpw => by
    rw [List.pairwise_cons] at hpw
    have hx := hprev x (List.mem_cons_self ..); have ih := sum_adjDiffs hpw.1 hpw.2
    have hne : y :: ys ≠ [] := by simp
    have hle : x ≤ (y :: ys).getLast hne := hpw.1 _ (List.getLast_mem hne)
    rw [adjDiffs_cons, List.sum_cons, ih]
    simp only [hne, ↓reduceDIte, List.cons_ne_nil, List.getLast_cons hne]; omega

private lemma adjDiffs_append_singleton (prev : ℕ) (xs : List ℕ) (z : ℕ) :
    adjDiffs prev (xs ++ [z]) =
      adjDiffs prev xs ++ [z - if h : xs = [] then prev else xs.getLast h] := by
  induction xs generalizing prev with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rs =>
      have hne : b :: rs ≠ [] := List.cons_ne_nil b rs
      rw [List.cons_append, adjDiffs_cons, ih a]
      simp only [hne, ↓reduceDIte, List.cons_ne_nil, List.getLast_cons hne, adjDiffs_cons,
        List.cons_append]

private lemma adjDiffs_map_sub_reverse {N prev : ℕ} : ∀ {ys : List ℕ},
    (∀ y ∈ ys, prev < y ∧ y < N) → ys.Pairwise (· < ·) →
    adjDiffs 0 ((ys.reverse ++ [prev]).map (N - ·)) = (adjDiffs prev (ys ++ [N])).reverse
  | [], _, _ => by simp
  | y :: ys, hbound, hpw => by
    rw [List.pairwise_cons] at hpw
    have hy := hbound y (List.mem_cons_self ..)
    have ih := adjDiffs_map_sub_reverse (prev := y)
      (fun z hz ↦ ⟨hpw.1 z hz, (hbound z (List.mem_cons_of_mem _ hz)).2⟩) hpw.2
    have hne : (ys.reverse ++ [y]).map (N - ·) ≠ [] := by simp
    have hlast : ((ys.reverse ++ [y]).map (N - ·)).getLast hne = N - y := by
      rw [List.getLast_map hne, List.getLast_append_singleton]
    have hsplit : ((y :: ys).reverse ++ [prev]).map (N - ·) =
        (ys.reverse ++ [y]).map (N - ·) ++ [N - prev] := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_append]; simp
    rw [hsplit, adjDiffs_append_singleton]
    simp only [hne, ↓reduceDIte, hlast, ih, List.cons_append, adjDiffs_cons, List.reverse_cons,
      show (N - prev) - (N - y) = y - prev by omega]

/-! ### Peak up-runs of a Dyck word -/

private lemma exists_peak_between (p : DyckWord) {a b : ℕ} (hab : a < b)
    (hb : b < p.toList.length) (haU : p.toList[a]? = some U) (hbD : p.toList[b]? = some D) :
    ∃ k, a ≤ k ∧ k < b ∧ p.IsPeak k := by
  classical
  have hex : ∃ m, a < m ∧ m ≤ b ∧ p.toList[m]? = some D := ⟨b, hab, le_rfl, hbD⟩
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex - 1, by omega, by omega, (DyckWord.isPeak_def _ _).mpr ⟨?_,
    by rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hm.2.2⟩⟩
  by_cases hprev : Nat.find hex - 1 = a
  · rwa [hprev]
  · have hlt : Nat.find hex - 1 < p.toList.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some ((DyckStep.dichotomy _).resolve_right fun hD ↦ Nat.find_min hex
      (show Nat.find hex - 1 < Nat.find hex by omega)
      ⟨by omega, by omega, by rw [List.getElem?_eq_getElem hlt, hD]⟩)

private lemma count_U_take_peak_lt {p : DyckWord} {k₁ k₂ : ℕ} (h1 : p.IsPeak k₁)
    (h2 : p.IsPeak k₂) (h12 : k₁ < k₂) :
    (p.toList.take (k₁ + 1)).count U < (p.toList.take (k₂ + 1)).count U := by
  rw [DyckWord.isPeak_def] at h1 h2
  have hne : k₁ + 1 ≠ k₂ := fun h ↦ by have := h1.2; rw [h, h2.1] at this; cases this
  have hmono : (p.toList.take (k₁ + 1)).count U ≤ (p.toList.take k₂).count U := by
    have htake := List.take_append_drop (k₁ + 1) (p.toList.take k₂)
    rw [List.take_take, min_eq_left (by omega)] at htake
    rw [← htake, List.count_append]; exact Nat.le_add_right _ _
  have hsucc : (p.toList.take (k₂ + 1)).count U = (p.toList.take k₂).count U + 1 := by
    rw [List.take_add_one, List.count_append, h2.1]; simp
  omega

/-- The sequence of `U`-block lengths directly preceding each peak of a Dyck word `p`. -/
def peakUpRuns (p : DyckWord) : List ℕ :=
  let uCounts := (p.peakFinset.sort (· ≤ ·)).map fun k ↦ (p.toList.take (k + 1)).count U
  List.zipWith (· - ·) uCounts (0 :: uCounts)

/-- Definitional characterization of `peakUpRuns`. -/
theorem peakUpRuns_def (p : DyckWord) :
    peakUpRuns p =
      let uCounts := (p.peakFinset.sort (· ≤ ·)).map fun k ↦ (p.toList.take (k + 1)).count U
      List.zipWith (· - ·) uCounts (0 :: uCounts) := (rfl)

/-- `peakUpRuns p` expressed via `adjDiffs` of cumulative `U`-counts up to each peak. -/
theorem peakUpRuns_eq_adjDiffs (p : DyckWord) :
    peakUpRuns p =
      adjDiffs 0 ((p.peakFinset.sort (· ≤ ·)).map fun k ↦ (p.toList.take (k + 1)).count U) :=
  (adjDiffs_eq_zipWith 0 _).symm

@[simp] theorem peakUpRuns_zero : peakUpRuns 0 = [] := by
  have hempty : (0 : DyckWord).peakFinset = ∅ := by
    ext k; rw [DyckWord.mem_peakFinset, DyckWord.isPeak_def, DyckWord.toList_eq_nil.mpr rfl]; simp
  simp [peakUpRuns_eq_adjDiffs, hempty]

@[simp] theorem length_peakUpRuns (p : DyckWord) :
    (peakUpRuns p).length = p.peakFinset.card := by
  simp [peakUpRuns_eq_adjDiffs, length_adjDiffs]

/-- Every entry of `peakUpRuns p` is at least `1`. -/
theorem one_le_of_mem_peakUpRuns {p : DyckWord} {c : ℕ} (hc : c ∈ peakUpRuns p) : 1 ≤ c := by
  rw [peakUpRuns_eq_adjDiffs] at hc
  refine one_le_mem_adjDiffs ?_ ?_ hc
  · rintro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    have hpk := (DyckWord.isPeak_def _ _).mp
      ((DyckWord.mem_peakFinset p k).mp ((Finset.mem_sort (· ≤ ·)).mp hk))
    rw [List.take_add_one, List.count_append, hpk.1]; simp
  · exact pairwise_lt_map_of_strictMono p.peakFinset.sortedLT_sort.pairwise fun k₁ h1 k₂ h2 h12 ↦
      count_U_take_peak_lt ((DyckWord.mem_peakFinset p k₁).mp ((Finset.mem_sort (· ≤ ·)).mp h1))
        ((DyckWord.mem_peakFinset p k₂).mp ((Finset.mem_sort (· ≤ ·)).mp h2)) h12

private lemma getLast_sort_eq_max' {s : Finset ℕ} (hs : s.Nonempty) (hne : s.sort (· ≤ ·) ≠ []) :
    (s.sort (· ≤ ·)).getLast hne = s.max' hs := by
  refine le_antisymm
    (Finset.le_max' _ _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hne))) ?_
  obtain ⟨as, bs, hlist⟩ :=
    List.append_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (Finset.max'_mem _ hs))
  cases bs with
  | nil =>
    have hgl : (s.sort (· ≤ ·)).getLast hne = (as ++ [s.max' hs]).getLast (by simp) := by congr 1
    rw [hgl, List.getLast_append_singleton]
  | cons b _ =>
    have hpw := s.sortedLT_sort.pairwise; rw [hlist] at hpw
    have hlt :=
      (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 b (List.mem_cons_self ..)
    exact absurd (Finset.le_max' _ b ((Finset.mem_sort (· ≤ ·)).mp
      (hlist ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
      (not_le_of_gt hlt)

@[simp] theorem sum_peakUpRuns (p : DyckWord) : (peakUpRuns p).sum = p.semilength := by
  by_cases h0 : p = 0
  · subst h0; simp
  · have hne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr h0
    have hhead : p.toList[0]? = some U := by
      rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr hne), ← List.head_eq_getElem_zero hne,
        p.head_eq_U hne]
    have hlast : p.toList[p.toList.length - 1]? = some D := by
      rw [List.getElem?_eq_getElem (by have := List.length_pos_iff.mpr hne; omega),
        ← List.getLast_eq_getElem hne, p.getLast_eq_D hne]
    have hlt_len : 0 < p.toList.length - 1 := by
      by_contra! hle; rw [show p.toList.length - 1 = 0 by omega, hhead] at hlast; cases hlast
    obtain ⟨k0, _, _, hk0⟩ := exists_peak_between p hlt_len (by omega) hhead hlast
    have hne_pk : p.peakFinset.Nonempty := ⟨k0, (DyckWord.mem_peakFinset p k0).mpr hk0⟩
    set kMax := p.peakFinset.max' hne_pk
    have hsort_ne : p.peakFinset.sort (· ≤ ·) ≠ [] := fun hnil ↦ by
      have := (Finset.mem_sort (· ≤ ·)).mpr (Finset.max'_mem _ hne_pk)
      rw [hnil] at this; cases this
    have hdrop_U : (p.toList.drop (kMax + 1)).count U = 0 := by
      rw [List.count_eq_zero, List.mem_iff_getElem?]
      rintro ⟨j, hj⟩; rw [List.getElem?_drop] at hj
      have hlt : kMax + 1 + j < p.toList.length := by
        by_contra! hge; rw [List.getElem?_eq_none hge] at hj; cases hj
      have hjlt : kMax + 1 + j < p.toList.length - 1 := by
        by_contra! hge
        have heq : kMax + 1 + j = p.toList.length - 1 := by omega
        rw [heq] at hj; rw [hj] at hlast; cases hlast
      obtain ⟨k, _, _, hk⟩ := exists_peak_between p hjlt (by omega) hj hlast
      exact absurd (Finset.le_max' _ k ((DyckWord.mem_peakFinset p k).mpr hk)) (by omega)
    have htake_U : (p.toList.take (kMax + 1)).count U = p.semilength := by
      have hsplit := congrArg (List.count U) (List.take_append_drop (kMax + 1) p.toList)
      rw [List.count_append, hdrop_U, add_zero] at hsplit
      rw [hsplit, p.count_U_eq_count_D, ← p.semilength_eq_count_D]
    have hpw_lt : ((p.peakFinset.sort (· ≤ ·)).map fun k ↦
        (p.toList.take (k + 1)).count U).Pairwise (· < ·) :=
      pairwise_lt_map_of_strictMono p.peakFinset.sortedLT_sort.pairwise fun k₁ h1 k₂ h2 h12 ↦
        count_U_take_peak_lt ((DyckWord.mem_peakFinset p k₁).mp ((Finset.mem_sort (· ≤ ·)).mp h1))
          ((DyckWord.mem_peakFinset p k₂).mp ((Finset.mem_sort (· ≤ ·)).mp h2)) h12
    have hmap_ne : ((p.peakFinset.sort (· ≤ ·)).map fun k ↦
        (p.toList.take (k + 1)).count U) ≠ [] := by simp [hsort_ne]
    rw [peakUpRuns_eq_adjDiffs, sum_adjDiffs (fun _ _ ↦ Nat.zero_le _) (hpw_lt.imp le_of_lt)]
    simp only [hmap_ne, ↓reduceDIte, Nat.sub_zero]
    rw [List.getLast_map hmap_ne, getLast_sort_eq_max' hne_pk hsort_ne, htake_U]

/-! ### Top-row gap list and multiset bridge -/

/-- Forward gap composition `(a₂ - a₁, ..., aₘ - aₘ₋₁, (n - 1) - aₘ)` of the top-row entries
of `T : TwoRowRectFixedTotal n` ($n \ge 2$). -/
def topRowGapList {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) : List ℕ :=
  let entries := ((topRowEntryFinset hn T).sort (· ≤ ·)).map Fin.val
  List.zipWith (· - ·) (entries.tail ++ [n - 1]) entries

/-- Definitional characterization of `topRowGapList`. -/
theorem topRowGapList_def {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    topRowGapList hn T =
      let entries := ((topRowEntryFinset hn T).sort (· ≤ ·)).map Fin.val
      List.zipWith (· - ·) (entries.tail ++ [n - 1]) entries := (rfl)

/-- Unordered multiset (type $\mu$) of top-row gaps of `T : TwoRowRectFixedTotal n` ($n \ge 2$).
-/
def topRowGapMultiset {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) : Multiset ℕ :=
  Multiset.ofList (topRowGapList hn T)

/-- Definitional characterization of `topRowGapMultiset`. -/
theorem topRowGapMultiset_def {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    topRowGapMultiset hn T = Multiset.ofList (topRowGapList hn T) := (rfl)

private lemma map_val_sort_topRowEntryFinset_head {n : ℕ} (hn : 2 ≤ n)
    (T : TwoRowRectFixedTotal n) :
    ∃ ys : List ℕ,
      ((topRowEntryFinset hn T).sort (· ≤ ·)).map Fin.val = 0 :: ys ∧
      ys.Pairwise (· < ·) ∧ ∀ y ∈ ys, 0 < y ∧ y < n - 1 := by
  set A := ((topRowEntryFinset hn T).sort (· ≤ ·)).map Fin.val
  have hpw : A.Pairwise (· < ·) := pairwise_lt_map_of_strictMono
    (topRowEntryFinset hn T).sortedLT_sort.pairwise fun _ _ _ _ h ↦ Fin.lt_def.mp h
  have h0A : 0 ∈ A := List.mem_map.mpr ⟨⟨0, by omega⟩,
    (Finset.mem_sort (· ≤ ·)).mpr (zero_mem_topRowEntryFinset hn T), rfl⟩
  cases hA : A with
  | nil => rw [hA] at h0A; cases h0A
  | cons a ys =>
    rw [hA, List.pairwise_cons] at hpw
    have ha0 : a = 0 := by
      rw [hA] at h0A
      rcases List.mem_cons.mp h0A with hEq | hm
      · exact hEq.symm
      · exact absurd (hpw.1 0 hm) (Nat.not_lt_zero _)
    subst ha0
    refine ⟨ys, rfl, hpw.2, fun y hy ↦ ⟨hpw.1 y hy, ?_⟩⟩
    rcases List.mem_map.mp (hA ▸ List.mem_cons_of_mem _ hy) with ⟨x, _, rfl⟩; exact x.isLt

private lemma zipWith_append_right {α β γ : Type*} (f : α → β → γ) :
    ∀ {l₁ : List α} {l₂ l₃ : List β}, l₁.length ≤ l₂.length →
      List.zipWith f l₁ (l₂ ++ l₃) = List.zipWith f l₁ l₂
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | _ :: l₁, _ :: l₂, l₃, h => by
    simp only [List.cons_append, List.zipWith_cons_cons]
    exact congrArg _ (zipWith_append_right f (by simp only [List.length_cons] at h; omega))

private lemma topRowGapList_eq_adjDiffs {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    topRowGapList hn T =
      adjDiffs 0 ((((topRowEntryFinset hn T).sort (· ≤ ·)).map Fin.val).tail ++ [n - 1]) := by
  obtain ⟨ys, hA, _, _⟩ := map_val_sort_topRowEntryFinset_head hn T
  rw [topRowGapList_def, adjDiffs_eq_zipWith, hA]
  exact (zipWith_append_right (· - ·) (l₁ := ys ++ [n - 1]) (l₂ := 0 :: ys) (by simp)).symm

@[simp] theorem length_topRowGapList {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    (topRowGapList hn T).length = (topRowEntryFinset hn T).card := by
  obtain ⟨ys, hA, _, _⟩ := map_val_sort_topRowEntryFinset_head hn T
  have hlen : (0 :: ys).length = (topRowEntryFinset hn T).card := by
    rw [← hA, List.length_map, Finset.length_sort]
  rw [topRowGapList_eq_adjDiffs hn T, hA, List.tail_cons, length_adjDiffs, List.length_append,
    List.length_singleton]
  simpa only [List.length_cons] using hlen

@[simp] theorem card_topRowGapMultiset {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    (topRowGapMultiset hn T).card = (topRowEntryFinset hn T).card := by
  rw [topRowGapMultiset_def, Multiset.coe_card, length_topRowGapList]

/-- Every gap in `topRowGapList hn T` is at least `1`. -/
theorem one_le_of_mem_topRowGapList {n : ℕ} {hn : 2 ≤ n} {T : TwoRowRectFixedTotal n} {c : ℕ}
    (hc : c ∈ topRowGapList hn T) : 1 ≤ c := by
  obtain ⟨ys, hA, hpw, hbound⟩ := map_val_sort_topRowEntryFinset_head hn T
  rw [topRowGapList_eq_adjDiffs hn T, hA, List.tail_cons] at hc
  refine one_le_mem_adjDiffs (fun x hx ↦ ?_) ?_ hc
  · rcases List.mem_append.mp hx with hy | hz
    · exact (hbound x hy).1
    · rw [List.mem_singleton.mp hz]; omega
  · rw [List.pairwise_append]
    exact ⟨hpw, List.pairwise_singleton _ _, fun y hy z hz ↦ by
      rw [List.mem_singleton.mp hz]; exact (hbound y hy).2⟩

/-- Every gap in `topRowGapMultiset hn T` is at least `1`. -/
theorem one_le_of_mem_topRowGapMultiset {n : ℕ} {hn : 2 ≤ n} {T : TwoRowRectFixedTotal n}
    {c : ℕ} (hc : c ∈ topRowGapMultiset hn T) : 1 ≤ c :=
  one_le_of_mem_topRowGapList (Multiset.mem_coe.mp hc)

@[simp] theorem sum_topRowGapList {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    (topRowGapList hn T).sum = n - 1 := by
  obtain ⟨ys, hA, hpw, hbound⟩ := map_val_sort_topRowEntryFinset_head hn T
  rw [topRowGapList_eq_adjDiffs hn T, hA, List.tail_cons, sum_adjDiffs (fun _ _ ↦ Nat.zero_le _)]
  · have hne : ys ++ [n - 1] ≠ [] := by simp
    simp only [hne, ↓reduceDIte, List.getLast_append_singleton, Nat.sub_zero]
  · rw [List.pairwise_append]
    exact ⟨hpw.imp le_of_lt, List.pairwise_singleton _ _, fun y hy z hz ↦ by
      rw [List.mem_singleton.mp hz]; exact (hbound y hy).2.le⟩

@[simp] theorem sum_topRowGapMultiset {n : ℕ} (hn : 2 ≤ n) (T : TwoRowRectFixedTotal n) :
    (topRowGapMultiset hn T).sum = n - 1 := by
  rw [topRowGapMultiset_def, Multiset.sum_coe, sum_topRowGapList]

/-- Under `alphaEquiv` followed by `avoids321DyckWordEquiv`, the `U`-block lengths before peaks
of the resulting Dyck word equal the reverse of `topRowGapList hn T`. -/
theorem peakUpRuns_avoids321DyckWordEquiv_alphaEquiv {n : ℕ} (hn : 2 ≤ n)
    (T : TwoRowRectFixedTotal n) :
    peakUpRuns (avoids321DyckWordEquiv (n - 1) (alphaEquiv n hn T)).1 =
      (topRowGapList hn T).reverse := by
  set N := n - 1; set π := (alphaEquiv n hn T).1; set w := π * Fin.revPerm
  set p := (Equiv.Perm.krattenthalerDyckWord w).1
  rw [show (avoids321DyckWordEquiv N (alphaEquiv n hn T)).1 = p by
    rw [avoids321DyckWordEquiv_apply]]
  let peakOf : Fin N → ℕ := fun j ↦ (N - 1 - (w j).val) + j.val
  have hsort_pk : p.peakFinset.sort (· ≤ ·) = (w.lrMinFinset.sort (· ≤ ·)).map peakOf := by
    refine eq_of_pairwise_lt_ext p.peakFinset.sortedLT_sort.pairwise
      (pairwise_lt_map_of_strictMono w.lrMinFinset.sortedLT_sort.pairwise fun j₁ h1 j₂ h2 h12 ↦ by
        have hw := Fin.lt_def.mp (w.strictAntiOn_lrMinFinset
          ((Finset.mem_sort (· ≤ ·)).mp h1) ((Finset.mem_sort (· ≤ ·)).mp h2) h12)
        have hlt1 := (w j₁).isLt; have h12' := Fin.lt_def.mp h12; dsimp only [peakOf]; omega)
      fun k ↦ by
        rw [Finset.mem_sort, Equiv.Perm.mem_peakFinset_krattenthalerDyckWord_iff, List.mem_map]
        exact ⟨fun ⟨j, hj, hk⟩ ↦ ⟨j, (Finset.mem_sort (· ≤ ·)).mpr hj, hk.symm⟩,
          fun ⟨j, hj, hk⟩ ↦ ⟨j, (Finset.mem_sort (· ≤ ·)).mp hj, hk.symm⟩⟩
  have hU_map : (p.peakFinset.sort (· ≤ ·)).map (fun k ↦ (p.toList.take (k + 1)).count U) =
      ((w.lrMinFinset.sort (· ≤ ·)).map (fun j ↦ (w j).val)).map (N - ·) := by
    rw [hsort_pk, List.map_map, List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    have hj_lr : w.IsLRMin j :=
      (Equiv.Perm.mem_lrMinFinset w j).mp ((Finset.mem_sort (· ≤ ·)).mp hj)
    have hsum := Equiv.Perm.height_add_apply_add_eq_krattenthalerDyckWord w hj_lr
    have h2U := DyckWord.two_mul_count_U_eq_height_add p (peakOf j + 1)
    have hsemi : p.semilength = N := (Equiv.Perm.krattenthalerDyckWord w).2
    have hle_rev := Fin.le_def.mp hj_lr.le_rev; rw [Fin.val_rev] at hle_rev
    have hw_lt := (w j).isLt
    rw [show min (peakOf j + 1) (2 * p.semilength) = peakOf j + 1 from
      by rw [hsemi]; exact min_eq_left (by dsimp only [peakOf]; omega)] at h2U
    change p.height (peakOf j + 1) + (w j).val + j.val = N at hsum
    simp only [Function.comp_apply]; dsimp only [peakOf] at h2U hsum ⊢; omega
  have hrev_eq : ((w.lrMinFinset.sort (· ≤ ·)).map fun j ↦ (w j).val).reverse =
      ((topRowEntryFinset hn T).sort (· ≤ ·)).map Fin.val := by
    have hdec : ((w.lrMinFinset.sort (· ≤ ·)).map fun j ↦ (w j).val).Pairwise (· > ·) :=
      pairwise_lt_map_of_strictMono (β := ℕᵒᵈ) w.lrMinFinset.sortedLT_sort.pairwise
        fun j₁ h1 j₂ h2 h12 ↦ w.strictAntiOn_lrMinFinset ((Finset.mem_sort (· ≤ ·)).mp h1)
          ((Finset.mem_sort (· ≤ ·)).mp h2) h12
    refine eq_of_pairwise_lt_ext (List.pairwise_reverse.mpr hdec)
      (pairwise_lt_map_of_strictMono (topRowEntryFinset hn T).sortedLT_sort.pairwise
        fun _ _ _ _ h ↦ Fin.lt_def.mp h) fun x ↦ ?_
    rw [List.mem_reverse, List.mem_map, List.mem_map]
    have himg : w.lrMinFinset.image (fun j ↦ w j) = topRowEntryFinset hn T := by
      rw [← topRowEntries_eq_rightToLeftMinValues_alphaEquiv hn T,
        ← image_lrMinFinset_mul_revPerm π]
      ext y; simp [w, Equiv.Perm.coe_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, h⟩; subst h
      exact ⟨w j, (Finset.mem_sort (· ≤ ·)).mpr
        (himg ▸ Finset.mem_image_of_mem _ ((Finset.mem_sort (· ≤ ·)).mp hj)), rfl⟩
    · rintro ⟨y, hy, h⟩; subst h
      rcases Finset.mem_image.mp (himg.symm ▸ (Finset.mem_sort (· ≤ ·)).mp hy) with ⟨j, hj, hEq⟩
      exact ⟨j, (Finset.mem_sort (· ≤ ·)).mpr hj, congrArg Fin.val hEq⟩
  obtain ⟨ys, hA, hpw, hbound⟩ := map_val_sort_topRowEntryFinset_head hn T
  have hval_rev : (w.lrMinFinset.sort (· ≤ ·)).map (fun j ↦ (w j).val) = ys.reverse ++ [0] := by
    have h := congrArg List.reverse hrev_eq; rwa [List.reverse_reverse, hA, List.reverse_cons] at h
  rw [peakUpRuns_eq_adjDiffs, hU_map, hval_rev, topRowGapList_eq_adjDiffs hn T, hA, List.tail_cons]
  exact adjDiffs_map_sub_reverse hbound hpw

/-- Under `avoids321DyckWordEquiv ∘ alphaEquiv`, the peak up-run multiset equals
`topRowGapMultiset`. -/
theorem multiset_peakUpRuns_avoids321DyckWordEquiv_alphaEquiv {n : ℕ} (hn : 2 ≤ n)
    (T : TwoRowRectFixedTotal n) :
    Multiset.ofList (peakUpRuns (avoids321DyckWordEquiv (n - 1) (alphaEquiv n hn T)).1) =
      topRowGapMultiset hn T := by
  rw [peakUpRuns_avoids321DyckWordEquiv_alphaEquiv hn T, topRowGapMultiset_def,
    Multiset.coe_reverse]

/-- Under `avoids321DyckWordEquiv ∘ alphaEquiv`, Dyck peaks equal top-row entry count. -/
theorem card_peakFinset_avoids321DyckWordEquiv_alphaEquiv {n : ℕ} (hn : 2 ≤ n)
    (T : TwoRowRectFixedTotal n) :
    (avoids321DyckWordEquiv (n - 1) (alphaEquiv n hn T)).1.peakFinset.card =
      (topRowEntryFinset hn T).card := by
  rw [← length_peakUpRuns, peakUpRuns_avoids321DyckWordEquiv_alphaEquiv hn T, List.length_reverse,
    length_topRowGapList]

end Papers.arxiv_2410_04860
