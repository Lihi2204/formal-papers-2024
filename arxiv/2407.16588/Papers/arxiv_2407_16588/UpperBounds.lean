module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu
   Xiao, "A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem",
   arXiv:2407.16588, https://arxiv.org/abs/2407.16588. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2407_16588.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounding Rules and Pairwise Conflict Relations

This module formalizes Sections 4.1 ("Revisiting the Existing Upper Bounds") and 4.2 (Conflict
Vertices, Rules 1–5, and Bounding Rule 3 `OPT`) of Chunyu Luo, Yi Zhou, Zhengren Wang, and Mingyu
Xiao, *A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem*
(`arXiv:2407.16588`).

## Main definitions

- `sortedPrefixSum`: canonical sum of the `j` smallest weights `w(u)` in a finset `S`, computed
  via `Multiset.sort`.
- `packingCount`, `packingBound`, `packingBoundResidual`: Bounding Rule 1 (Packing Bound,
  `bounding_packing`, `main.tex:565-568`), both with budget $k$ and sharper budget $r(P)$.
- `IndepPartition`, `coloringCap`, `coloringBound`: Bounding Rule 2 (Coloring Bound,
  `bounding_coloring`, `main.tex:572-575`).
- `IsConflict`: Definition 4 (`main.tex:589-591`, conflict vertices relative to instance
  $I = (G, P, R)$ and lower bound $lb$).
- `conflictRule1`–`conflictRule5` and `combinedConflictRule`: the five conflict-detection rules
  of `main.tex:594-600`.
- `IsOptFeasible` and `optBound`: Bounding Rule 3 (`bounding_pack_color_exclusive`,
  `main.tex:611-624`, optimization problem `OPT`).

## Main results

- `sortedPrefixSum_le_of_subset`, `sortedPrefixSum_le_sum`,
  `exists_subset_sum_eq_sortedPrefixSum`: exact characterization of sorted prefix sums.
- `omegaK_le_packingBoundResidual`, `omegaK_le_packingBound`: soundness of Bounding Rule 1.
- `le_coloringCap_iff_choose_two_le`, `omegaK_le_coloringBound`,
  `omegaK_le_coloringBound_of_cover`: soundness of Bounding Rule 2.
- `conflictRule1_sound`–`conflictRule5_sound`, `combinedConflictRule_sound`: soundness of all
  five conflict rules.
- `optBound_valid_of_lt`, `omegaK_le_max_optBound`, `optBound_pruning_sound`: repaired soundness
  of Bounding Rule 3 (`OPT`) under $lb < \omega_k(I)$ (and branch-and-bound pruning soundness).
- `literal_optBound_counterexample`: connected 5-vertex ($K_5 - \{0,1\} - \{2,3\}$, $k = 2$,
  non-trivial $\omega_2(I) = 5 \ge k + 2$) counterexample showing that when $lb = \omega_k(I)$,
  Conflict Rule 5 forces `optBound = 4 < 5 = omegaK`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2407_16588

section SortedPrefixSums

/-- Elementwise dominance of sorted natural-number multisets: if `m₁ ≤ m₂`, then the `i`-th
smallest element of `m₂` is at most the `i`-th smallest element of `m₁` for all `i < m₁.card`. -/
private lemma multiset_sort_getD_le_of_le {m₁ m₂ : Multiset ℕ} (h : m₁ ≤ m₂) :
    ∀ i < (m₁.sort (· ≤ ·)).length,
      (m₂.sort (· ≤ ·)).getD i 0 ≤ (m₁.sort (· ≤ ·)).getD i 0 := by
  induction hn : m₂.card using Nat.strong_induction_on generalizing m₁ m₂ with
  | ind n ih =>
    intro i hi
    rw [Multiset.length_sort] at hi
    have hm1_ne : m₁ ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hi
      omega
    have hm2_ne : m₂ ≠ 0 := by
      intro h0
      rw [h0] at h
      exact hm1_ne (Multiset.le_zero.mp h)
    have hsort2 : ∃ a m₂', m₂ = a ::ₘ m₂' ∧ (∀ x ∈ m₂', a ≤ x) ∧
        m₂.sort (· ≤ ·) = a :: m₂'.sort (· ≤ ·) := by
      cases hs : m₂.sort (· ≤ ·) with
      | nil =>
        have hc := Multiset.length_sort (s := m₂) (r := (· ≤ ·))
        rw [hs, List.length_nil] at hc
        exact absurd (Multiset.card_eq_zero.mp hc.symm) hm2_ne
      | cons a tl =>
        have hpw : (a :: tl).Pairwise (· ≤ ·) := hs ▸ Multiset.pairwise_sort m₂ (· ≤ ·)
        have ha_le : ∀ x ∈ tl, a ≤ x := (List.pairwise_cons.mp hpw).1
        have heq : m₂ = a ::ₘ (tl : Multiset ℕ) := by
          have := Multiset.sort_eq m₂ (· ≤ ·)
          rw [hs] at this
          simpa using this.symm
        have htl_sorted : (tl : Multiset ℕ).sort (· ≤ ·) = tl := by
          have hcons := Multiset.sort_cons (s := (tl : Multiset ℕ)) (a := a) (r := (· ≤ ·))
            (fun x hx ↦ ha_le x (Multiset.mem_coe.mp hx))
          rw [← heq, hs] at hcons
          exact (List.cons.inj hcons).2.symm
        refine ⟨a, (tl : Multiset ℕ), heq, fun x hx ↦ ha_le x (Multiset.mem_coe.mp hx), ?_⟩
        rw [htl_sorted]
    have hsort1 : ∃ b m₁', m₁ = b ::ₘ m₁' ∧ (∀ x ∈ m₁', b ≤ x) ∧
        m₁.sort (· ≤ ·) = b :: m₁'.sort (· ≤ ·) := by
      cases hs : m₁.sort (· ≤ ·) with
      | nil =>
        have hc := Multiset.length_sort (s := m₁) (r := (· ≤ ·))
        rw [hs, List.length_nil] at hc
        exact absurd (Multiset.card_eq_zero.mp hc.symm) hm1_ne
      | cons b tl =>
        have hpw : (b :: tl).Pairwise (· ≤ ·) := hs ▸ Multiset.pairwise_sort m₁ (· ≤ ·)
        have hb_le : ∀ x ∈ tl, b ≤ x := (List.pairwise_cons.mp hpw).1
        have heq : m₁ = b ::ₘ (tl : Multiset ℕ) := by
          have := Multiset.sort_eq m₁ (· ≤ ·)
          rw [hs] at this
          simpa using this.symm
        have htl_sorted : (tl : Multiset ℕ).sort (· ≤ ·) = tl := by
          have hcons := Multiset.sort_cons (s := (tl : Multiset ℕ)) (a := b) (r := (· ≤ ·))
            (fun x hx ↦ hb_le x (Multiset.mem_coe.mp hx))
          rw [← heq, hs] at hcons
          exact (List.cons.inj hcons).2.symm
        refine ⟨b, (tl : Multiset ℕ), heq, fun x hx ↦ hb_le x (Multiset.mem_coe.mp hx), ?_⟩
        rw [htl_sorted]
    rcases hsort2 with ⟨a, m₂', hm₂, ha_le, hs2⟩
    rcases hsort1 with ⟨b, m₁', hm₁, hb_le, hs1⟩
    rw [hs2, hs1]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      have hb_in : b ∈ m₂ := Multiset.mem_of_le h (hm₁ ▸ Multiset.mem_cons_self b m₁')
      rw [hm₂, Multiset.mem_cons] at hb_in
      rcases hb_in with rfl | hb'
      · exact le_rfl
      · exact ha_le b hb'
    | succ j =>
      simp only [List.getD_cons_succ]
      have hcard2' : m₂'.card < n := by
        rw [← hn, hm₂, Multiset.card_cons]
        omega
      have hj : j < (m₁'.sort (· ≤ ·)).length := by
        rw [Multiset.length_sort]
        rw [hm₁, Multiset.card_cons] at hi
        omega
      have hle' : m₁' ≤ m₂' := by
        by_cases hab : b = a
        · subst hab
          rw [hm₁, hm₂] at h
          exact (Multiset.cons_le_cons_iff b).mp h
        · have ha_not : a ∉ m₁ := by
            intro ha1
            rw [hm₁, Multiset.mem_cons] at ha1
            rcases ha1 with hba | ha'
            · exact hab hba.symm
            · have hb_le_a := hb_le a ha'
              have hb_in : b ∈ m₂ := Multiset.mem_of_le h (hm₁ ▸ Multiset.mem_cons_self b m₁')
              rw [hm₂, Multiset.mem_cons] at hb_in
              rcases hb_in with hba2 | hb'
              · exact hab hba2
              · have ha_le_b := ha_le b hb'
                exact hab (le_antisymm hb_le_a ha_le_b)
          have hm1_le_m2' : m₁ ≤ m₂' := by
            rw [Multiset.le_iff_count] at h ⊢
            intro x
            by_cases hxa : x = a
            · subst hxa
              rw [Multiset.count_eq_zero.mpr ha_not]
              exact Nat.zero_le _
            · have hx := h x
              rw [hm₂, Multiset.count_cons_of_ne hxa] at hx
              exact hx
          exact le_trans (hm₁ ▸ Multiset.le_cons_self m₁' b) hm1_le_m2'
      exact ih m₂'.card hcard2' hle' rfl j hj

/-- Sum of the first `j` elements of a list `l : List ℕ` equals `∑ i ∈ range j, l.getD i 0`
when `j ≤ l.length`. -/
private lemma list_take_sum_eq_sum_getD (l : List ℕ) {j : ℕ} (hj : j ≤ l.length) :
    (l.take j).sum = ∑ i ∈ Finset.range j, l.getD i 0 := by
  induction l generalizing j with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hj
    subst hj
    simp
  | cons a tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ', List.getD_cons_zero,
        List.getD_cons_succ]
      rw [ih (by simpa using hj), add_comm]

/-- Canonical sum of the `j` smallest values of `w` on a finset `S` (`main.tex:567`, `644`). -/
def sortedPrefixSum {V : Type*} (S : Finset V) (w : V → ℕ) (j : ℕ) : ℕ :=
  (((S.val.map w).sort (· ≤ ·)).take j).sum

/-- `sortedPrefixSum S w 0 = 0`. -/
@[simp]
theorem sortedPrefixSum_zero {V : Type*} (S : Finset V) (w : V → ℕ) :
    sortedPrefixSum S w 0 = 0 := by
  simp [sortedPrefixSum]

/-- `sortedPrefixSum S w S.card = ∑ u ∈ S, w u`. -/
theorem sortedPrefixSum_card {V : Type*} (S : Finset V) (w : V → ℕ) :
    sortedPrefixSum S w S.card = ∑ u ∈ S, w u := by
  unfold sortedPrefixSum
  have hlen : ((S.val.map w).sort (· ≤ ·)).length = S.card := by
    rw [Multiset.length_sort, Multiset.card_map]
    rfl
  rw [← hlen, List.take_length]
  change ((S.val.map w).sort (· ≤ ·) : Multiset ℕ).sum = (S.val.map w).sum
  rw [Multiset.sort_eq]

/-- `sortedPrefixSum S w j` is monotone in `j`. -/
theorem sortedPrefixSum_mono_index {V : Type*} (S : Finset V) (w : V → ℕ) {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) :
    sortedPrefixSum S w j₁ ≤ sortedPrefixSum S w j₂ := by
  unfold sortedPrefixSum
  suffices hlist : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → (l.take a).sum ≤ (l.take b).sum from
    hlist _ j₁ j₂ h
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons x tl ih =>
    intro a b hab
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih a b (by omega)) x

/-- Subset monotonicity of `sortedPrefixSum`: if `T ⊆ S` and `j ≤ T.card`, then the `j` smallest
weights in `S` sum to at most the `j` smallest weights in `T`. -/
theorem sortedPrefixSum_le_of_subset {V : Type*} {T S : Finset V} (hTS : T ⊆ S) (w : V → ℕ)
    {j : ℕ} (hj : j ≤ T.card) :
    sortedPrefixSum S w j ≤ sortedPrefixSum T w j := by
  unfold sortedPrefixSum
  have hm : T.val.map w ≤ S.val.map w := Multiset.map_le_map (Finset.val_le_iff.mpr hTS)
  have hlenT : ((T.val.map w).sort (· ≤ ·)).length = T.card := by
    rw [Multiset.length_sort, Multiset.card_map]
    rfl
  have hlenS : ((S.val.map w).sort (· ≤ ·)).length = S.card := by
    rw [Multiset.length_sort, Multiset.card_map]
    rfl
  have hjS : j ≤ S.card := le_trans hj (Finset.card_le_card hTS)
  rw [list_take_sum_eq_sum_getD _ (hlenS.symm ▸ hjS),
    list_take_sum_eq_sum_getD _ (hlenT.symm ▸ hj)]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiT : i < ((T.val.map w).sort (· ≤ ·)).length := by
    rw [hlenT]
    exact lt_of_lt_of_le (Finset.mem_range.mp hi) hj
  exact multiset_sort_getD_le_of_le hm i hiT

/-- For any subset `T ⊆ S`, `sortedPrefixSum S w T.card ≤ ∑ u ∈ T, w u`. -/
theorem sortedPrefixSum_le_sum {V : Type*} {T S : Finset V} (hTS : T ⊆ S) (w : V → ℕ) :
    sortedPrefixSum S w T.card ≤ ∑ u ∈ T, w u := by
  rw [← sortedPrefixSum_card T w]
  exact sortedPrefixSum_le_of_subset hTS w le_rfl

/-- Every `j ≤ S.card` is attained by an actual `j`-element subset `T ⊆ S` whose weight sum
equals `sortedPrefixSum S w j`. -/
theorem exists_subset_sum_eq_sortedPrefixSum {V : Type*} (S : Finset V)
    (w : V → ℕ) {j : ℕ} (hj : j ≤ S.card) :
    ∃ T ⊆ S, T.card = j ∧ ∑ u ∈ T, w u = sortedPrefixSum S w j := by
  classical
  induction j generalizing S with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, by simp, by simp⟩
  | succ j ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S w hSne
    have hj' : j ≤ (S.erase v).card := by
      rw [Finset.card_erase_of_mem hvS]
      omega
    obtain ⟨T', hT'sub, hT'card, hT'sum⟩ := ih (S.erase v) hj'
    have hvnotT' : v ∉ T' := fun hv ↦ (Finset.mem_erase.mp (hT'sub hv)).1 rfl
    refine ⟨insert v T', Finset.insert_subset_iff.mpr
      ⟨hvS, Finset.Subset.trans hT'sub (Finset.erase_subset v S)⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvnotT', hT'card]
    · rw [Finset.sum_insert hvnotT', hT'sum]
      unfold sortedPrefixSum
      have hval : S.val = v ::ₘ (S.erase v).val := by
        rw [← Finset.insert_val_of_notMem (Finset.notMem_erase v S), Finset.insert_erase hvS]
      have hmap : S.val.map w = w v ::ₘ ((S.erase v).val.map w) := by
        rw [hval, Multiset.map_cons]
      have hmin_ms : ∀ b ∈ (S.erase v).val.map w, w v ≤ b := by
        intro b hb
        rcases Multiset.mem_map.mp hb with ⟨u, hu, rfl⟩
        exact hvmin u (Finset.mem_of_mem_erase hu)
      rw [hmap, Multiset.sort_cons (r := (· ≤ ·)) (a := w v) (s := (S.erase v).val.map w) hmin_ms,
        List.take_succ_cons, List.sum_cons]

private lemma sort_map_eq_map_of_pairwise {V : Type*} [DecidableEq V] {w : V → ℕ}
    {L : List V} (hnd : L.Nodup) (hpw : L.Pairwise (fun u v ↦ w u ≤ w v)) :
    (L.toFinset.val.map w).sort (· ≤ ·) = L.map w := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    have hval : (a :: tl).toFinset.val = a ::ₘ tl.toFinset.val := by
      rw [List.toFinset_cons, Finset.insert_val_of_notMem (by simpa using hnd.1)]
    rw [hval, Multiset.map_cons]
    have hmin : ∀ b ∈ tl.toFinset.val.map w, w a ≤ b := by
      intro b hb
      rcases Multiset.mem_map.mp hb with ⟨u, hu, rfl⟩
      exact hpw.1 u (List.mem_toFinset.mp hu)
    rw [Multiset.sort_cons (r := (· ≤ ·)) (a := w a) (s := tl.toFinset.val.map w) hmin,
      ih hnd.2 hpw.2, List.map_cons]

/-- For a nodup list `L` sorted in non-decreasing order of `w`, `sortedPrefixSum L.toFinset w j`
equals the sum of the first `j` entries of `L.map w`. -/
theorem sortedPrefixSum_toFinset_eq_take_sum {V : Type*} [DecidableEq V] {w : V → ℕ}
    {L : List V} (hnd : L.Nodup) (hpw : L.Pairwise (fun u v ↦ w u ≤ w v)) (j : ℕ) :
    sortedPrefixSum L.toFinset w j = ((L.map w).take j).sum := by
  unfold sortedPrefixSum
  rw [sort_map_eq_map_of_pairwise hnd hpw]

end SortedPrefixSums

section PackingAndColoringBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Largest `j ≤ |V \ P|` whose `j` smallest non-neighbor weights sum to at most `budget`
(`main.tex:567`). -/
def packingCount (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (budget : ℕ) : ℕ :=
  ((Finset.range ((Finset.univ \ P).card + 1)).filter fun j ↦
    sortedPrefixSum (Finset.univ \ P) (vertexWeight G P) j ≤ budget).sup id

/-- Characterization of `packingCount`: `j ≤ packingCount G P budget` whenever
`j ≤ |V \ P|` and `sortedPrefixSum (V \ P) (vertexWeight G P) j ≤ budget`. -/
theorem le_packingCount {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V} {budget j : ℕ}
    (hj : j ≤ (Finset.univ \ P).card)
    (hsum : sortedPrefixSum (Finset.univ \ P) (vertexWeight G P) j ≤ budget) :
    j ≤ packingCount G P budget := by
  unfold packingCount
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hsum⟩)

/-- `packingCount` is monotone in `budget`. -/
theorem packingCount_mono {G : SimpleGraph V} [DecidableRel G.Adj] (P : Finset V)
    {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    packingCount G P b₁ ≤ packingCount G P b₂ := by
  unfold packingCount
  refine Finset.sup_le fun j hj ↦ ?_
  rcases Finset.mem_filter.mp hj with ⟨hr, hs⟩
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hr, le_trans hs h⟩)

/-- Upper bound criterion for `packingCount`. -/
theorem packingCount_le_of_forall {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V}
    {budget B : ℕ}
    (hB : ∀ j ≤ (Finset.univ \ P).card,
      sortedPrefixSum (Finset.univ \ P) (vertexWeight G P) j ≤ budget → j ≤ B) :
    packingCount G P budget ≤ B := by
  unfold packingCount
  refine Finset.sup_le fun j hj ↦ ?_
  rcases Finset.mem_filter.mp hj with ⟨hr, hs⟩
  exact hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hs

/-- Bounding Rule 1 (Packing Bound with literal budget `k`, `bounding_packing`,
`main.tex:565-568`): $|P| + i$ where $i$ is largest with $\sum_{j=1}^i w(v_j) \le k$. -/
def packingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) : ℕ :=
  P.card + packingCount G P k

/-- Value formula for `packingBound`. -/
theorem packingBound_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) :
    packingBound G k P = P.card + packingCount G P k := by
  rfl

/-- Sharper Packing Bound using the residual budget $r(P) = k - |E(\overline{G[P]})|$
(`main.tex:562`), returning `0` when $r(P) < 0$. -/
def packingBoundResidual (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) : ℕ :=
  if 0 ≤ residualGap G k P then P.card + packingCount G P (residualGap G k P).toNat else 0

/-- Value formula for `packingBoundResidual` when $0 \le r(P)$. -/
theorem packingBoundResidual_eq_of_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : Finset V} (hgap : 0 ≤ residualGap G k P) :
    packingBoundResidual G k P = P.card + packingCount G P (residualGap G k P).toNat := by
  unfold packingBoundResidual
  simp only [hgap, ↓reduceIte]

/-- `packingBoundResidual` equals `0` when $r(P) < 0$. -/
theorem packingBoundResidual_eq_zero_of_neg {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : Finset V} (hneg : residualGap G k P < 0) :
    packingBoundResidual G k P = 0 := by
  unfold packingBoundResidual
  have hnot : ¬ (0 ≤ residualGap G k P) := not_le.mpr hneg
  simp only [hnot, ↓reduceIte]

/-- The residual-budget Packing Bound is at most the literal budget-`k` Packing Bound. -/
theorem packingBoundResidual_le_packingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) :
    packingBoundResidual G k P ≤ packingBound G k P := by
  unfold packingBoundResidual packingBound
  split_ifs with h
  · exact Nat.add_le_add_left (packingCount_mono P (residualGap_toNat_le G k P)) _
  · exact Nat.zero_le _

/-- Soundness of the residual-budget Packing Bound: $\omega_k(I) \le \text{packingBoundResidual}$.
-/
theorem omegaK_le_packingBoundResidual (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R : Finset V) :
    omegaK G k P R ≤ packingBoundResidual G k P := by
  refine omegaK_le_of_forall fun Q hQ ↦ ?_
  have hQcl : IsKDefectiveClique G k Q := (isFeasibleSolution_iff.mp hQ).1
  have hPQ : P ⊆ Q := hQ.subset_left
  have hPcl : IsKDefectiveClique G k P := hQcl.subset hPQ
  have hgap_nn : 0 ≤ residualGap G k P := isKDefectiveClique_iff_residualGap_nonneg.mp hPcl
  unfold packingBoundResidual
  simp only [hgap_nn, ↓reduceIte]
  let S := Q \ P
  have hdisj : Disjoint P S := Finset.disjoint_sdiff
  have hunion : P ∪ S = Q := Finset.union_sdiff_of_subset hPQ
  have hme := missingEdges_union_of_disjoint G hdisj
  rw [hunion] at hme
  have hQme : missingEdges G Q ≤ k := isKDefectiveClique_iff.mp hQcl
  have hsum_le : ∑ u ∈ S, vertexWeight G P u ≤ (residualGap G k P).toNat := by
    rw [residualGap_eq]
    omega
  have hSsub : S ⊆ Finset.univ \ P := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨_, huP⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huP⟩
  have hpref : sortedPrefixSum (Finset.univ \ P) (vertexWeight G P) S.card ≤
      (residualGap G k P).toNat :=
    le_trans (sortedPrefixSum_le_sum hSsub (vertexWeight G P)) hsum_le
  have hScard_le : S.card ≤ packingCount G P (residualGap G k P).toNat :=
    le_packingCount (Finset.card_le_card hSsub) hpref
  have hQcard : Q.card = P.card + S.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- Bounding Rule 1 (Packing Bound, `bounding_packing`, `main.tex:565-568`):
$\omega_k(I) \le |P| + i$ where $i$ is largest with $\sum_{j=1}^i w(v_j) \le k$. -/
theorem omegaK_le_packingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R : Finset V) :
    omegaK G k P R ≤ packingBound G k P :=
  le_trans (omegaK_le_packingBoundResidual G k P R) (packingBoundResidual_le_packingBound G k P)

/-- A partition of $V \setminus P$ into `χ` pairwise-disjoint independent sets $\Pi_1, \dots,
\Pi_\chi$ (`main.tex:571`, `613`). -/
@[ext]
structure IndepPartition (G : SimpleGraph V) (P : Finset V) (χ : ℕ) where
  /-- The independent sets $\Pi_0, \dots, \Pi_{\chi - 1}$. -/
  parts : Fin χ → Finset V
  /-- Each $\Pi_i$ is an independent set in `G`. -/
  isIndep : ∀ i : Fin χ, G.IsIndepSet (parts i : Set V)
  /-- Distinct color classes are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (parts i) (parts j)
  /-- The color classes cover exactly $V \setminus P$. -/
  cover : Finset.univ.biUnion parts = Finset.univ \ P

/-- Every part `part.parts i` is contained in `Finset.univ \ P`. -/
theorem IndepPartition.part_subset {G : SimpleGraph V} {P : Finset V} {χ : ℕ}
    (part : IndepPartition G P χ) (i : Fin χ) :
    part.parts i ⊆ Finset.univ \ P := by
  rw [← part.cover]
  exact Finset.subset_biUnion_of_mem part.parts (Finset.mem_univ i)

/-- Every part `part.parts i` is disjoint from `P`. -/
theorem IndepPartition.disjoint_part {G : SimpleGraph V} {P : Finset V} {χ : ℕ}
    (part : IndepPartition G P χ) (i : Fin χ) :
    Disjoint P (part.parts i) := by
  rw [Finset.disjoint_left]
  intro u huP huI
  exact (Finset.mem_sdiff.mp (part.part_subset i huI)).2 huP

/-- Construct an `IndepPartition` of $V \setminus P$ from any proper `χ`-coloring of
`G.induce (V \ P)`. -/
def IndepPartition.ofColoring {G : SimpleGraph V} {P : Finset V} {χ : ℕ}
    (c : (G.induce ((Finset.univ \ P : Finset V) : Set V)).Coloring (Fin χ)) :
    IndepPartition G P χ where
  parts i := (Finset.univ \ P).attach.filter (fun x ↦ c ⟨x.1, x.2⟩ = i) |>.map
    ⟨Subtype.val, Subtype.val_injective⟩
  isIndep i := by
    intro u hu v hv huv hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_attach, true_and, Function.Embedding.coeFn_mk] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    have hadj' : (G.induce ((Finset.univ \ P : Finset V) : Set V)).Adj ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ :=
      hadj
    have hne := c.valid hadj'
    exact hne (ha.trans hb.symm)
  pairwiseDisjoint := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk] at hui huj
    rcases hui with ⟨a, ha, rfl⟩
    rcases huj with ⟨b, hb, hba⟩
    have heq : (⟨a.1, a.2⟩ : ((Finset.univ \ P : Finset V) : Set V)) = ⟨b.1, b.2⟩ :=
      Subtype.ext hba.symm
    rw [heq] at ha
    exact hij (ha.symm.trans hb)
  cover := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter,
      Finset.mem_attach, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, a, _, rfl⟩
      exact a.2
    · intro hu
      exact ⟨c ⟨u, hu⟩, ⟨u, hu⟩, rfl, rfl⟩

/-- The coloring-bound per-class cap $\lfloor \frac{1 + \sqrt{8k + 1}}{2} \rfloor$
(`main.tex:574-576`). -/
noncomputable def coloringCap (k : ℕ) : ℕ :=
  Nat.floor ((1 + Real.sqrt (8 * (k : ℝ) + 1)) / 2)

/-- Exact characterization of `coloringCap`: `m ≤ coloringCap k ↔ m.choose 2 ≤ k`
(`main.tex:576`). -/
theorem le_coloringCap_iff_choose_two_le (k m : ℕ) :
    m ≤ coloringCap k ↔ m.choose 2 ≤ k := by
  unfold coloringCap
  have hnonneg : (0 : ℝ) ≤ (1 + Real.sqrt (8 * (k : ℝ) + 1)) / 2 := by
    have hsq := Real.sqrt_nonneg (8 * (k : ℝ) + 1)
    linarith
  rw [Nat.le_floor_iff hnonneg]
  have hchoose : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  constructor
  · intro hle
    cases m with
    | zero => simp
    | succ m =>
      have h1 : 2 * (m : ℝ) + 1 ≤ Real.sqrt (8 * (k : ℝ) + 1) := by
        push_cast at hle
        linarith
      have hsq : (2 * (m : ℝ) + 1) ^ 2 ≤ 8 * (k : ℝ) + 1 := by
        have h0 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
        have hsq_r : (Real.sqrt (8 * (k : ℝ) + 1)) ^ 2 = 8 * (k : ℝ) + 1 :=
          Real.sq_sqrt (by positivity)
        nlinarith
      have hnat : (2 * m + 1) ^ 2 ≤ 8 * k + 1 := by
        exact_mod_cast hsq
      have hid : (2 * m + 1) ^ 2 = 4 * ((m + 1) * m) + 1 := by ring
      have hc : 2 * (m + 1).choose 2 = (m + 1) * m := by
        simpa using hchoose
      have h8 : 4 * ((m + 1) * m) = 8 * (m + 1).choose 2 := by omega
      omega
  · intro hle
    cases m with
    | zero =>
      simpa using hnonneg
    | succ m =>
      have hc : 2 * (m + 1).choose 2 = (m + 1) * m := by
        simpa using hchoose
      have hnat : (2 * m + 1) ^ 2 ≤ 8 * k + 1 := by
        have hid : (2 * m + 1) ^ 2 = 4 * ((m + 1) * m) + 1 := by ring
        have h8 : 4 * ((m + 1) * m) = 8 * (m + 1).choose 2 := by omega
        omega
      have hreal : (2 * (m : ℝ) + 1) ^ 2 ≤ 8 * (k : ℝ) + 1 := by
        exact_mod_cast hnat
      have hsqrt : 2 * (m : ℝ) + 1 ≤ Real.sqrt (8 * (k : ℝ) + 1) :=
        Real.le_sqrt_of_sq_le hreal
      push_cast
      linarith

/-- Integer square-root formula: `coloringCap k = (1 + Nat.sqrt (8 * k + 1)) / 2`. -/
theorem coloringCap_eq_natSqrt (k : ℕ) :
    coloringCap k = (1 + Nat.sqrt (8 * k + 1)) / 2 := by
  let s := Nat.sqrt (8 * k + 1)
  have hs1 : s * s ≤ 8 * k + 1 := Nat.sqrt_le (8 * k + 1)
  have hs2 : 8 * k + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * k + 1)
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    let m := (1 + s) / 2 + 1
    have hm_le : m ≤ coloringCap k := hgt
    have hch : m.choose 2 ≤ k := (le_coloringCap_iff_choose_two_le k m).mp hm_le
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hge : s + 1 ≤ 2 * m - 1 := by omega
    have hsq : (s + 1) * (s + 1) ≤ (2 * m - 1) * (2 * m - 1) := Nat.mul_le_mul hge hge
    have hid : (2 * m - 1) * (2 * m - 1) = 4 * (m * (m - 1)) + 1 := by
      cases hm : m with
      | zero => omega
      | succ t =>
        have hsub : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
        rw [hsub, Nat.add_sub_cancel]
        ring
    have h8 : 4 * (m * (m - 1)) = 8 * m.choose 2 := by omega
    omega
  · rw [le_coloringCap_iff_choose_two_le]
    let m := (1 + s) / 2
    change m.choose 2 ≤ k
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    cases hm : m with
    | zero => simp
    | succ t =>
      have hle : 2 * t + 1 ≤ s := by omega
      have hsq : (2 * t + 1) * (2 * t + 1) ≤ s * s := Nat.mul_le_mul hle hle
      have hid : (2 * t + 1) * (2 * t + 1) = 4 * ((t + 1) * t) + 1 := by ring
      rw [hm] at h2
      simp only [Nat.add_sub_cancel] at h2
      have h8 : 4 * ((t + 1) * t) = 8 * (t + 1).choose 2 := by omega
      omega

/-- Bounding Rule 2 (Coloring Bound, `bounding_coloring`, `main.tex:572-575`):
$|P| + \sum_{j=1}^{\chi} \min(\lfloor \frac{1 + \sqrt{8k+1}}{2} \rfloor, |\Pi_j|)$. -/
noncomputable def coloringBound (G : SimpleGraph V) (k : ℕ) (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) : ℕ :=
  P.card + ∑ i : Fin χ, min (coloringCap k) (part.parts i).card

/-- Value formula for `coloringBound`. -/
theorem coloringBound_eq (G : SimpleGraph V) (k : ℕ) (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) :
    coloringBound G k P part =
      P.card + ∑ i : Fin χ, min (coloringCap k) (part.parts i).card := by rfl

/-- Generalized Bounding Rule 2 for any (not necessarily disjoint) cover of $V \setminus P$ by
independent sets $\Pi_1, \dots, \Pi_\chi$ (matching the wording of `main.tex:574`). -/
theorem omegaK_le_coloringBound_of_cover (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R : Finset V) {χ : ℕ} (parts : Fin χ → Finset V)
    (hindep : ∀ i : Fin χ, G.IsIndepSet (parts i : Set V))
    (hcover : Finset.univ \ P ⊆ Finset.univ.biUnion parts) :
    omegaK G k P R ≤ P.card + ∑ i : Fin χ, min (coloringCap k) (parts i).card := by
  refine omegaK_le_of_forall fun Q hQ ↦ ?_
  have hQcl : IsKDefectiveClique G k Q := (isFeasibleSolution_iff.mp hQ).1
  have hPQ : P ⊆ Q := hQ.subset_left
  let S := Q \ P
  have hQcard : Q.card = P.card + S.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPQ]
  have hSsub : S ⊆ Finset.univ.biUnion fun i : Fin χ ↦ S ∩ parts i := by
    intro u hu
    have huNP : u ∈ Finset.univ \ P :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
    rcases Finset.mem_biUnion.mp (hcover huNP) with ⟨i, _, hui⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hu, hui⟩⟩
  have hScard : S.card ≤ ∑ i : Fin χ, min (coloringCap k) (parts i).card := by
    calc
      S.card ≤ (Finset.univ.biUnion fun i : Fin χ ↦ S ∩ parts i).card := Finset.card_le_card hSsub
      _ ≤ ∑ i : Fin χ, (S ∩ parts i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin χ, min (coloringCap k) (parts i).card := by
        refine Finset.sum_le_sum fun i _ ↦ le_min ?_ (Finset.card_le_card Finset.inter_subset_right)
        rw [le_coloringCap_iff_choose_two_le]
        have hind_inter : G.IsIndepSet ((S ∩ parts i : Finset V) : Set V) := by
          intro x hx y hy hxy
          exact hindep i (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy
        have hsubQ : S ∩ parts i ⊆ Q :=
          Finset.Subset.trans Finset.inter_subset_left Finset.sdiff_subset
        calc
          (S ∩ parts i).card.choose 2 = missingEdges G (S ∩ parts i) :=
            (missingEdges_of_isIndepSet hind_inter).symm
          _ ≤ missingEdges G Q := missingEdges_mono hsubQ
          _ ≤ k := isKDefectiveClique_iff.mp hQcl
  omega

/-- Bounding Rule 2 (Coloring Bound, `bounding_coloring`, `main.tex:572-575`) for an
`IndepPartition` of $V \setminus P$. -/
theorem omegaK_le_coloringBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    omegaK G k P R ≤ coloringBound G k P part :=
  omegaK_le_coloringBound_of_cover G k P R part.parts part.isIndep (part.cover ▸ Finset.Subset.rfl)

end PackingAndColoringBounds

section ConflictVerticesBasic

variable {V : Type*} [DecidableEq V]

/-- Definition 4 (Conflict Vertices, `main.tex:589-591`): relative to instance $I = (G, P, R)$
and lower bound $lb$, two distinct vertices `u, v` are conflict vertices if no feasible solution
`Q` of $I$ containing both `u` and `v` has cardinality strictly greater than `lb`. -/
def IsConflict (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) (lb : ℕ)
    (u v : V) : Prop :=
  u ≠ v ∧ ∀ Q : Finset V, IsFeasibleSolution G k P R Q → u ∈ Q → v ∈ Q → Q.card ≤ lb

/-- `IsConflict` is symmetric. -/
theorem IsConflict.symm {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P R : Finset V}
    {lb : ℕ} {u v : V} (h : IsConflict G k P R lb u v) :
    IsConflict G k P R lb v u :=
  ⟨h.1.symm, fun Q hQ hv hu ↦ h.2 Q hQ hu hv⟩

/-- `IsConflict` is irreflexive. -/
theorem IsConflict.irrefl {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P R : Finset V}
    {lb : ℕ} (u : V) :
    ¬ IsConflict G k P R lb u u :=
  fun h ↦ h.1 rfl

/-- Conflict Rule 1 (`main.tex:595`, symmetrized for unordered `{u, v}`):
one vertex lies in `R`, the other in $V \setminus (P \cup R)$, and they are non-adjacent. -/
def conflictRule1 (G : SimpleGraph V) (P R : Finset V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧
    ((u ∈ R ∧ v ∉ P ∪ R) ∨ (v ∈ R ∧ u ∉ P ∪ R))

/-- Computable decidability of `conflictRule1`. -/
instance instDecidableConflictRule1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (P R : Finset V) (u v : V) : Decidable (conflictRule1 G P R u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v ∧
    ((u ∈ R ∧ v ∉ P ∪ R) ∨ (v ∈ R ∧ u ∉ P ∪ R))))

/-- Conflict Rule 2 (`main.tex:596`):
both distinct vertices lie in $V \setminus (P \cup R)$ and are non-adjacent. -/
def conflictRule2 (G : SimpleGraph V) (P R : Finset V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ P ∪ R ∧ v ∉ P ∪ R

/-- Computable decidability of `conflictRule2`. -/
instance instDecidableConflictRule2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (P R : Finset V) (u v : V) : Decidable (conflictRule2 G P R u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v ∧ u ∉ P ∪ R ∧ v ∉ P ∪ R))

/-- Conflict Rule 3 (`main.tex:597`):
$u, v \in V \setminus P$ (distinct) and $r(P \cup \{u, v\}) < 0$. -/
def conflictRule3 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V)
    (u v : V) : Prop :=
  u ≠ v ∧ u ∉ P ∧ v ∉ P ∧ residualGap G k (P ∪ {u, v}) < 0

/-- Computable decidability of `conflictRule3`. -/
instance instDecidableConflictRule3 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) (u v : V) : Decidable (conflictRule3 G k P u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ u ∉ P ∧ v ∉ P ∧ residualGap G k (P ∪ {u, v}) < 0))

/-- Soundness of Conflict Rule 1 (`main.tex:595`). -/
theorem conflictRule1_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P R : Finset V}
    {lb : ℕ} {u v : V} (h : conflictRule1 G P R u v) :
    IsConflict G k P R lb u v := by
  rcases h with ⟨hne, hnadj, ⟨_, hvnot⟩ | ⟨_, hunot⟩⟩
  · refine ⟨hne, fun Q hQ huQ hvQ ↦ ?_⟩
    have hvD : v ∈ maximalKDefectiveSet G Q :=
      mem_maximalKDefectiveSet.mpr ⟨hvQ, u, huQ, hne, fun hadj ↦ hnadj hadj.symm⟩
    exact absurd ((isFeasibleSolution_iff.mp hQ).2.2 hvD) hvnot
  · refine ⟨hne, fun Q hQ huQ hvQ ↦ ?_⟩
    have huD : u ∈ maximalKDefectiveSet G Q :=
      mem_maximalKDefectiveSet.mpr ⟨huQ, v, hvQ, hne.symm, hnadj⟩
    exact absurd ((isFeasibleSolution_iff.mp hQ).2.2 huD) hunot

/-- Soundness of Conflict Rule 2 (`main.tex:596`). -/
theorem conflictRule2_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P R : Finset V}
    {lb : ℕ} {u v : V} (h : conflictRule2 G P R u v) :
    IsConflict G k P R lb u v := by
  rcases h with ⟨hne, hnadj, hunot, _⟩
  refine ⟨hne, fun Q hQ huQ hvQ ↦ ?_⟩
  have huD : u ∈ maximalKDefectiveSet G Q :=
    mem_maximalKDefectiveSet.mpr ⟨huQ, v, hvQ, hne.symm, hnadj⟩
  exact absurd ((isFeasibleSolution_iff.mp hQ).2.2 huD) hunot

/-- Soundness of Conflict Rule 3 (`main.tex:597`). -/
theorem conflictRule3_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P R : Finset V}
    {lb : ℕ} {u v : V} (h : conflictRule3 G k P u v) :
    IsConflict G k P R lb u v := by
  rcases h with ⟨hne, _, _, hneg⟩
  refine ⟨hne, fun Q hQ huQ hvQ ↦ ?_⟩
  have hsub : P ∪ {u, v} ⊆ Q := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxP | hxuv
    · exact hQ.subset_left hxP
    · rcases Finset.mem_insert.mp hxuv with rfl | hxv
      · exact huQ
      · rw [Finset.mem_singleton.mp hxv]
        exact hvQ
  have hle := residualGap_anti (G := G) (k := k) hsub
  have hQnn : 0 ≤ residualGap G k Q :=
    isKDefectiveClique_iff_residualGap_nonneg.mp (isFeasibleSolution_iff.mp hQ).1
  omega

end ConflictVerticesBasic

section ConflictRulesFinite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conflict Rule 4 (`main.tex:598`):
$u, v \in V \setminus P$ (distinct), $\{u, v\} \in E$, and
$|N(u) \cap N(v) \cap (V \setminus P)| \le lb - (|P| + r(P) - w(u) - w(v) + 2)$ (in $\mathbb{Z}$).
-/
def conflictRule4 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) (lb : ℕ)
    (u v : V) : Prop :=
  u ≠ v ∧ u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧
    (((G.neighborFinset u ∩ G.neighborFinset v) \ P).card : ℤ) ≤
      (lb : ℤ) - ((P.card : ℤ) + residualGap G k P - (vertexWeight G P u : ℤ) -
        (vertexWeight G P v : ℤ) + 2)

/-- Computable decidability of `conflictRule4`. -/
instance instDecidableConflictRule4 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) (lb : ℕ) (u v : V) : Decidable (conflictRule4 G k P lb u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ u ∉ P ∧ v ∉ P ∧ G.Adj u v ∧
    (((G.neighborFinset u ∩ G.neighborFinset v) \ P).card : ℤ) ≤
      (lb : ℤ) - ((P.card : ℤ) + residualGap G k P - (vertexWeight G P u : ℤ) -
        (vertexWeight G P v : ℤ) + 2)))

/-- Conflict Rule 5 (`main.tex:599`):
$u, v \in V \setminus P$ (distinct), $\{u, v\} \notin E$, and
$|N(u) \cap N(v) \cap (V \setminus P)| \le lb - (|P| + r(P) - w(u) - w(v) + 1)$ (in $\mathbb{Z}$).
-/
def conflictRule5 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) (lb : ℕ)
    (u v : V) : Prop :=
  u ≠ v ∧ u ∉ P ∧ v ∉ P ∧ ¬ G.Adj u v ∧
    (((G.neighborFinset u ∩ G.neighborFinset v) \ P).card : ℤ) ≤
      (lb : ℤ) - ((P.card : ℤ) + residualGap G k P - (vertexWeight G P u : ℤ) -
        (vertexWeight G P v : ℤ) + 1)

/-- Computable decidability of `conflictRule5`. -/
instance instDecidableConflictRule5 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) (lb : ℕ) (u v : V) : Decidable (conflictRule5 G k P lb u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ u ∉ P ∧ v ∉ P ∧ ¬ G.Adj u v ∧
    (((G.neighborFinset u ∩ G.neighborFinset v) \ P).card : ℤ) ≤
      (lb : ℤ) - ((P.card : ℤ) + residualGap G k P - (vertexWeight G P u : ℤ) -
        (vertexWeight G P v : ℤ) + 1)))

/-- Combined conflict predicate formed by the disjunction of Conflict Rules 1–5
(`main.tex:594-600`). -/
def combinedConflictRule (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V)
    (lb : ℕ) (u v : V) : Prop :=
  conflictRule1 G P R u v ∨ conflictRule2 G P R u v ∨ conflictRule3 G k P u v ∨
    conflictRule4 G k P lb u v ∨ conflictRule5 G k P lb u v

/-- Computable decidability of `combinedConflictRule`. -/
instance instDecidableCombinedConflictRule (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R : Finset V) (lb : ℕ) : DecidableRel (combinedConflictRule G k P R lb) := fun u v ↦
  inferInstanceAs (Decidable (conflictRule1 G P R u v ∨ conflictRule2 G P R u v ∨
    conflictRule3 G k P u v ∨ conflictRule4 G k P lb u v ∨ conflictRule5 G k P lb u v))

/-- Helper counting missing edges when `u, v ∈ Q \ P` are distinct:
$|Q| \le |P| + 2 + |N(u) \cap N(v) \setminus P| + r(P) - w(u) - w(v) - |E(\overline{G[\{u,v\}]})|$.
-/
private lemma card_le_of_mem_feasible_pair {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R Q : Finset V} {u v : V} (hQ : IsFeasibleSolution G k P R Q)
    (hne : u ≠ v) (huP : u ∉ P) (hvP : v ∉ P) (huQ : u ∈ Q) (hvQ : v ∈ Q) :
    (Q.card : ℤ) ≤
      (P.card : ℤ) + 2 + (((G.neighborFinset u ∩ G.neighborFinset v) \ P).card : ℤ) +
        residualGap G k P - (vertexWeight G P u : ℤ) - (vertexWeight G P v : ℤ) -
        (missingEdges G {u, v} : ℤ) := by
  have hPQ : P ⊆ Q := hQ.subset_left
  have hQme : missingEdges G Q ≤ k := isKDefectiveClique_iff.mp (isFeasibleSolution_iff.mp hQ).1
  let Puv := P ∪ {u, v}
  have hdisjP : Disjoint P {u, v} := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact huP
    · rw [Finset.mem_singleton.mp hxv]
      exact hvP
  have hPuv_sub : Puv ⊆ Q := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxP | hxuv
    · exact hPQ hxP
    · rcases Finset.mem_insert.mp hxuv with rfl | hxv
      · exact huQ
      · rw [Finset.mem_singleton.mp hxv]
        exact hvQ
  let rest := Q \ Puv
  let A := rest.filter fun x ↦ G.Adj u x ∧ G.Adj v x
  let B := rest.filter fun x ↦ ¬ (G.Adj u x ∧ G.Adj v x)
  have hrest_part : A.card + B.card = rest.card := by
    have hdj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxA).2
    have hu : A ∪ B = rest := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdj, hu]
  have hA_sub : A ⊆ (G.neighborFinset u ∩ G.neighborFinset v) \ P := by
    intro x hxA
    rcases Finset.mem_filter.mp hxA with ⟨hxRest, hux, hvx⟩
    have hxnotPuv := (Finset.mem_sdiff.mp hxRest).2
    have hxnotP : x ∉ P := fun hxP ↦ hxnotPuv (Finset.mem_union_left _ hxP)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hux,
        (SimpleGraph.mem_neighborFinset G v x).mpr hvx⟩, hxnotP⟩
  have hA_le : A.card ≤ ((G.neighborFinset u ∩ G.neighborFinset v) \ P).card :=
    Finset.card_le_card hA_sub
  have hB_wt : B.card ≤ ∑ x ∈ rest, vertexWeight G Puv x := by
    calc
      B.card = ∑ _x ∈ B, 1 := by simp
      _ ≤ ∑ x ∈ B, vertexWeight G Puv x := by
        refine Finset.sum_le_sum fun x hxB ↦ ?_
        have hnot := (Finset.mem_filter.mp hxB).2
        rw [vertexWeight_eq]
        by_cases hux : G.Adj u x
        · have hvx : ¬ G.Adj v x := fun h ↦ hnot ⟨hux, h⟩
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (by simp), fun h ↦ hvx h.symm⟩⟩
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (by simp), fun h ↦ hux h.symm⟩⟩
      _ ≤ ∑ x ∈ rest, vertexWeight G Puv x :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ rest)
  have hme_Q : missingEdges G Q =
      missingEdges G Puv + (∑ x ∈ rest, vertexWeight G Puv x) + missingEdges G rest := by
    have hunion : Puv ∪ rest = Q := Finset.union_sdiff_of_subset hPuv_sub
    rw [← hunion, missingEdges_union_of_disjoint G Finset.disjoint_sdiff]
  have hme_Puv : missingEdges G Puv =
      missingEdges G P + vertexWeight G P u + vertexWeight G P v + missingEdges G {u, v} := by
    rw [missingEdges_union_of_disjoint G hdisjP, Finset.sum_pair hne]
    ring
  have hPuv_card : Puv.card = P.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisjP, Finset.card_pair hne]
  have hQ_card : Q.card = P.card + 2 + rest.card := by
    have hunion : Puv ∪ rest = Q := Finset.union_sdiff_of_subset hPuv_sub
    rw [← hunion, Finset.card_union_of_disjoint Finset.disjoint_sdiff, hPuv_card]
  rw [residualGap_eq]
  omega

/-- Soundness of Conflict Rule 4 (`main.tex:598`). -/
theorem conflictRule4_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P R : Finset V}
    {lb : ℕ} {u v : V} (h : conflictRule4 G k P lb u v) :
    IsConflict G k P R lb u v := by
  rcases h with ⟨hne, huP, hvP, hadj, hbound⟩
  refine ⟨hne, fun Q hQ huQ hvQ ↦ ?_⟩
  have hcard := card_le_of_mem_feasible_pair hQ hne huP hvP huQ hvQ
  have hme0 : missingEdges G {u, v} = 0 := by
    rw [missingEdges_eq_zero_iff_isClique]
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hxy
  rw [hme0] at hcard
  omega

/-- Soundness of Conflict Rule 5 (`main.tex:599`). -/
theorem conflictRule5_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P R : Finset V}
    {lb : ℕ} {u v : V} (h : conflictRule5 G k P lb u v) :
    IsConflict G k P R lb u v := by
  rcases h with ⟨hne, huP, hvP, hnadj, hbound⟩
  refine ⟨hne, fun Q hQ huQ hvQ ↦ ?_⟩
  have hcard := card_le_of_mem_feasible_pair hQ hne huP hvP huQ hvQ
  have hme1 : missingEdges G {u, v} = 1 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G {u, v}
    rw [Finset.sum_pair hne] at h2
    have hfu : (({u, v} : Finset V).filter fun w ↦ w ≠ u ∧ ¬ G.Adj u w) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne', _⟩
        · exact absurd rfl hne'
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hne.symm, hnadj⟩
    have hfv : (({u, v} : Finset V).filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w) = {u} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne', _⟩
        · rfl
        · exact absurd rfl hne'
      · rintro rfl
        exact ⟨Or.inl rfl, hne, fun h ↦ hnadj h.symm⟩
    rw [hfu, hfv, Finset.card_singleton, Finset.card_singleton] at h2
    omega
  rw [hme1] at hcard
  omega

/-- `combinedConflictRule` is sound with respect to Definition 4 (`IsConflict`). -/
theorem combinedConflictRule_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {u v : V} (h : combinedConflictRule G k P R lb u v) :
    IsConflict G k P R lb u v := by
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact conflictRule1_sound h1
  · exact conflictRule2_sound h2
  · exact conflictRule3_sound h3
  · exact conflictRule4_sound h4
  · exact conflictRule5_sound h5

/-- `combinedConflictRule` is symmetric. -/
theorem combinedConflictRule_symm {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {u v : V} (h : combinedConflictRule G k P R lb u v) :
    combinedConflictRule G k P R lb v u := by
  rcases h with h1 | h2 | h3 | h4 | h5
  · left
    rcases h1 with ⟨hne, hnadj, hc⟩
    exact ⟨hne.symm, fun ha ↦ hnadj ha.symm, hc.symm⟩
  · right; left
    rcases h2 with ⟨hne, hnadj, hu, hv⟩
    exact ⟨hne.symm, fun ha ↦ hnadj ha.symm, hv, hu⟩
  · right; right; left
    rcases h3 with ⟨hne, hu, hv, hneg⟩
    have hpair : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
    exact ⟨hne.symm, hv, hu, hpair ▸ hneg⟩
  · right; right; right; left
    rcases h4 with ⟨hne, hu, hv, hadj, hbd⟩
    refine ⟨hne.symm, hv, hu, hadj.symm, ?_⟩
    rw [Finset.inter_comm]
    linarith
  · right; right; right; right
    rcases h5 with ⟨hne, hu, hv, hnadj, hbd⟩
    refine ⟨hne.symm, hv, hu, fun ha ↦ hnadj ha.symm, ?_⟩
    rw [Finset.inter_comm]
    linarith

/-- `combinedConflictRule` is irreflexive. -/
theorem combinedConflictRule_irrefl {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} (u : V) :
    ¬ combinedConflictRule G k P R lb u u :=
  fun h ↦ (combinedConflictRule_sound h).1 rfl

/-- Conflict Rule 5 implies `combinedConflictRule`. -/
theorem combinedConflictRule_of_rule5 {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {u v : V}
    (hne : u ≠ v) (huP : u ∉ P) (hvP : v ∉ P) (hnadj : ¬ G.Adj u v)
    (hbd : (((G.neighborFinset u ∩ G.neighborFinset v) \ P).card : ℤ) ≤
      (lb : ℤ) - ((P.card : ℤ) + residualGap G k P - (vertexWeight G P u : ℤ) -
        (vertexWeight G P v : ℤ) + 1)) :
    combinedConflictRule G k P R lb u v :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨hne, huP, hvP, hnadj, hbd⟩)))

end ConflictRulesFinite

section OptBoundingRule

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility for optimization problem `OPT` (Bounding Rule 3,
`bounding_pack_color_exclusive`, `main.tex:619-623`):
choices `S i ⊆ part.parts i` satisfying the packing-and-coloring budget constraint (1) and the
conflict constraint (2). -/
def IsOptFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V)
    {χ : ℕ} (part : IndepPartition G P χ) (conflict : V → V → Prop)
    (S : Fin χ → Finset V) : Prop :=
  (∀ i : Fin χ, S i ⊆ part.parts i) ∧
    ((∑ i : Fin χ, ((S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u) : ℕ) : ℤ) ≤
      residualGap G k P ∧
    (∀ i : Fin χ, ∀ u ∈ S i, ∀ v ∈ S i, ¬ conflict u v)

/-- Component characterization of `IsOptFeasible`. -/
theorem isOptFeasible_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : Finset V}
    {χ : ℕ} {part : IndepPartition G P χ} {conflict : V → V → Prop} {S : Fin χ → Finset V} :
    IsOptFeasible G k P part conflict S ↔
      (∀ i : Fin χ, S i ⊆ part.parts i) ∧
        ((∑ i : Fin χ, ((S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u) : ℕ) : ℤ) ≤
          residualGap G k P ∧
        (∀ i : Fin χ, ∀ u ∈ S i, ∀ v ∈ S i, ¬ conflict u v) := by
  rfl

/-- Optimal objective value of `OPT` (`main.tex:620`), defined as `|P| + sup ∑ |S i|` over
all `OPT`-feasible families `S` (and `0` when $r(P) < 0$, where no `OPT`-feasible family exists).
-/
noncomputable def optBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V)
    {χ : ℕ} (part : IndepPartition G P χ) (conflict : V → V → Prop) : ℕ :=
  if 0 ≤ residualGap G k P then
    P.card + (@Finset.filter (Fin χ → Finset V)
      (fun S ↦ IsOptFeasible G k P part conflict S) (Classical.decPred _) Finset.univ).sup
      (fun S ↦ ∑ i : Fin χ, (S i).card)
  else 0

/-- `optBound` equals `0` when $r(P) < 0$. -/
theorem optBound_eq_zero_of_neg {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : Finset V} {χ : ℕ} {part : IndepPartition G P χ} {conflict : V → V → Prop}
    (hneg : residualGap G k P < 0) :
    optBound G k P part conflict = 0 := by
  unfold optBound
  have hnot : ¬ (0 ≤ residualGap G k P) := not_le.mpr hneg
  simp only [hnot, ↓reduceIte]

/-- Every `OPT`-feasible family `S` has objective value at most `optBound`. -/
theorem IsOptFeasible.obj_le_optBound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : Finset V} {χ : ℕ} {part : IndepPartition G P χ} {conflict : V → V → Prop}
    {S : Fin χ → Finset V} (hS : IsOptFeasible G k P part conflict S) :
    P.card + ∑ i : Fin χ, (S i).card ≤ optBound G k P part conflict := by
  have hgap : 0 ≤ residualGap G k P := le_trans (Nat.cast_nonneg _) (isOptFeasible_iff.mp hS).2.1
  unfold optBound
  simp only [hgap, ↓reduceIte]
  refine Nat.add_le_add_left ?_ P.card
  classical
  exact Finset.le_sup (f := fun T : Fin χ → Finset V ↦ ∑ i : Fin χ, (T i).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper bound criterion for `optBound`: if every `OPT`-feasible family has
`|P| + ∑ |S i| ≤ B`, then `optBound ≤ B`. -/
theorem optBound_le_of_forall {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : Finset V}
    {χ : ℕ} {part : IndepPartition G P χ} {conflict : V → V → Prop} {B : ℕ}
    (hB : ∀ S : Fin χ → Finset V, IsOptFeasible G k P part conflict S →
      P.card + ∑ i : Fin χ, (S i).card ≤ B) :
    optBound G k P part conflict ≤ B := by
  unfold optBound
  split_ifs with hgap
  · classical
    by_cases hne : (Finset.univ.filter fun S : Fin χ → Finset V ↦
        IsOptFeasible G k P part conflict S).Nonempty
    · obtain ⟨S, hSm, hSeq⟩ := Finset.exists_mem_eq_sup _ hne
        (fun T : Fin χ → Finset V ↦ ∑ i : Fin χ, (T i).card)
      rw [hSeq]
      exact hB S (Finset.mem_filter.mp hSm).2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : IsOptFeasible G k P part conflict (fun _ ↦ ∅) := by
        rw [isOptFeasible_iff]
        refine ⟨fun _ ↦ Finset.empty_subset _, ?_, fun _ _ hu ↦ by simp at hu⟩
        simpa using hgap
      have hmem : (fun _ : Fin χ ↦ (∅ : Finset V)) ∈
          Finset.univ.filter (fun S : Fin χ → Finset V ↦ IsOptFeasible G k P part conflict S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      rw [hne] at hmem
      simp at hmem
  · exact Nat.zero_le B

/-- Existence of an `OPT`-feasible family attaining `optBound` whenever `0 ≤ r(P)`. -/
theorem exists_optFeasible_eq_optBound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : Finset V} {χ : ℕ} {part : IndepPartition G P χ} {conflict : V → V → Prop}
    (hgap : 0 ≤ residualGap G k P) :
    ∃ S : Fin χ → Finset V, IsOptFeasible G k P part conflict S ∧
      P.card + ∑ i : Fin χ, (S i).card = optBound G k P part conflict := by
  unfold optBound
  simp only [hgap, ↓reduceIte]
  classical
  have h0 : IsOptFeasible G k P part conflict (fun _ ↦ ∅) := by
    rw [isOptFeasible_iff]
    refine ⟨fun _ ↦ Finset.empty_subset _, ?_, fun _ _ hu ↦ by simp at hu⟩
    simpa using hgap
  have hne : (Finset.univ.filter fun S : Fin χ → Finset V ↦
      IsOptFeasible G k P part conflict S).Nonempty :=
    ⟨fun _ ↦ ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨S, hSm, hSeq⟩ := Finset.exists_mem_eq_sup _ hne
    (fun T : Fin χ → Finset V ↦ ∑ i : Fin χ, (T i).card)
  exact ⟨S, (Finset.mem_filter.mp hSm).2, by rw [hSeq]⟩

/-- Repaired Bounding Rule 3 (`bounding_pack_color_exclusive`, `main.tex:611-624`):
for any sound conflict relation relative to `(G, k, P, R, lb)`, if `lb < omegaK G k P R`, then
`omegaK G k P R ≤ optBound G k P part conflict`. -/
theorem optBound_valid_of_lt {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {χ : ℕ} (part : IndepPartition G P χ) {conflict : V → V → Prop}
    (hconf : ∀ u v, conflict u v → IsConflict G k P R lb u v)
    (hlt : lb < omegaK G k P R) :
    omegaK G k P R ≤ optBound G k P part conflict := by
  obtain ⟨Q, hQfeas, hQcard⟩ :=
    exists_feasible_card_eq_omegaK (by omega : 0 < omegaK G k P R)
  have hQcl : IsKDefectiveClique G k Q := (isFeasibleSolution_iff.mp hQfeas).1
  have hPQ : P ⊆ Q := hQfeas.subset_left
  let S : Fin χ → Finset V := fun i ↦ Q ∩ part.parts i
  have hdisj_S : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (part.pairwiseDisjoint hij)
  have hbiUnion_S : Finset.univ.biUnion S = Q \ P := by
    ext u
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨i, huQ, huPi⟩
      exact ⟨huQ, (Finset.mem_sdiff.mp (part.part_subset i huPi)).2⟩
    · rintro ⟨huQ, huP⟩
      have huNP : u ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huP⟩
      rw [← part.cover] at huNP
      rcases Finset.mem_biUnion.mp huNP with ⟨i, _, huPi⟩
      exact ⟨i, huQ, huPi⟩
  have hsum_card : ∑ i : Fin χ, (S i).card = (Q \ P).card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_S hij), hbiUnion_S]
  have hQ_eq : P.card + ∑ i : Fin χ, (S i).card = Q.card := by
    rw [hsum_card, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hPQ]
  have hme_parts : ∑ i : Fin χ, (S i).card.choose 2 ≤ missingEdges G (Q \ P) := by
    have hstep : ∀ A : Finset (Fin χ),
        ∑ i ∈ A, (S i).card.choose 2 ≤ missingEdges G (A.biUnion S) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.biUnion_insert]
        have hdisj_a : Disjoint (S a) (s.biUnion S) := by
          rw [Finset.disjoint_biUnion_right]
          exact fun j hj ↦ hdisj_S (fun h ↦ ha (h ▸ hj))
        have hme_u := missingEdges_union_of_disjoint G hdisj_a
        have hind_a : G.IsIndepSet (S a : Set V) := fun x hx y hy hxy ↦
          part.isIndep a (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy
        have hme_a : missingEdges G (S a) = (S a).card.choose 2 :=
          missingEdges_of_isIndepSet hind_a
        omega
    have := hstep Finset.univ
    rwa [hbiUnion_S] at this
  have hsum_wt : ∑ i : Fin χ, ∑ u ∈ S i, vertexWeight G P u =
      ∑ u ∈ Q \ P, vertexWeight G P u := by
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj_S hij), hbiUnion_S]
  have hme_Q := missingEdges_union_of_disjoint G (P := P) (S := Q \ P) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hPQ] at hme_Q
  have hQme_le : missingEdges G Q ≤ k := isKDefectiveClique_iff.mp hQcl
  have hSfeas : IsOptFeasible G k P part conflict S := by
    rw [isOptFeasible_iff]
    refine ⟨fun i ↦ Finset.inter_subset_right, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hsum_wt, residualGap_eq]
      omega
    · intro i u hu v hv hc
      have hle := (hconf u v hc).2 Q hQfeas (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1
      omega
  rw [← hQcard, ← hQ_eq]
  exact hSfeas.obj_le_optBound

/-- Equivalent unconditional form of Bounding Rule 3:
$\omega_k(I) \le \max(\mathrm{OPT}, lb)$. -/
theorem omegaK_le_max_optBound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {χ : ℕ} (part : IndepPartition G P χ) {conflict : V → V → Prop}
    (hconf : ∀ u v, conflict u v → IsConflict G k P R lb u v) :
    omegaK G k P R ≤ max (optBound G k P part conflict) lb := by
  by_cases hlt : lb < omegaK G k P R
  · exact le_trans (optBound_valid_of_lt part hconf hlt) (le_max_left _ _)
  · exact le_trans (by omega) (le_max_right _ _)

/-- Branch-and-bound pruning soundness of Bounding Rule 3 (`main.tex:550`):
if $\mathrm{OPT} \le lb$, then $\omega_k(I) \le lb$. -/
theorem optBound_pruning_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {χ : ℕ} (part : IndepPartition G P χ) {conflict : V → V → Prop}
    (hconf : ∀ u v, conflict u v → IsConflict G k P R lb u v)
    (hle : optBound G k P part conflict ≤ lb) :
    omegaK G k P R ≤ lb := by
  have hmax := omegaK_le_max_optBound part hconf
  omega

/-- Counterexample to literal Bounding Rule 3 (`main.tex:616`) when $lb = \omega_k(I)$:
on the connected 5-vertex graph $K_5 - \{0, 1\} - \{2, 3\}$ with $k = 2$ (non-trivial maximum
2-defective clique of size $5 \ge k + 2 = 4$), $P = \{2, 3\} \ne \emptyset$, $R = \{0, 1, 4\}$,
$lb = 5$, and independent partition $\Pi_0 = \{0, 1\}, \Pi_1 = \{4\}$, Conflict Rule 5 marks
$\{0, 1\}$ as conflicting, making `optBound = 4 < 5 = omegaK`. -/
theorem literal_optBound_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj)
      (P R : Finset (Fin 5)) (part : IndepPartition G P 2),
      G.Connected ∧ P.Nonempty ∧ Disjoint P R ∧
        omegaK G 2 P R = 5 ∧
        optBound G 2 P part (combinedConflictRule G 2 P R 5) = 4 := by
  let adjB : Fin 5 → Fin 5 → Bool := fun i j ↦
    i != j && !((i == 0 && j == 1) || (i == 1 && j == 0) ||
      (i == 2 && j == 3) || (i == 3 && j == 2))
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun i j ↦ adjB i j = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable (adjB i j = true))
  let P : Finset (Fin 5) := {2, 3}
  let R : Finset (Fin 5) := {0, 1, 4}
  let part : IndepPartition G P 2 :=
    { parts := ![({0, 1} : Finset (Fin 5)), ({4} : Finset (Fin 5))]
      isIndep := by
        intro i
        fin_cases i
        · intro u hu v hv huv hadj
          revert u v hu hv huv hadj
          decide
        · intro u hu v hv huv hadj
          revert u v hu hv huv hadj
          decide
      pairwiseDisjoint := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      cover := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        revert v
        decide }
  have hme_all : missingEdges G Finset.univ = 2 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G Finset.univ
    have hs : ∑ u ∈ (Finset.univ : Finset (Fin 5)),
        #((Finset.univ : Finset (Fin 5)).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 4 := by decide
    omega
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Walk.nil⟩
    · by_cases hadj : G.Adj u v
      · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
      · have hu4 : G.Adj u 4 := by revert u v huv hadj; decide
        have h4v : G.Adj 4 v := by revert u v huv hadj; decide
        exact ⟨SimpleGraph.Walk.cons hu4 (SimpleGraph.Walk.cons h4v SimpleGraph.Walk.nil)⟩
  have hme_P : missingEdges G P = 1 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G P
    have hs : ∑ u ∈ P, #(P.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 2 := by decide
    omega
  have hgap_P : residualGap G 2 P = 1 := by
    rw [residualGap_eq, hme_P]
    norm_num
  have homega : omegaK G 2 P R = 5 := by
    apply le_antisymm
    · exact omegaK_le_of_forall fun Q _ ↦ le_trans (Finset.card_le_univ Q) (by decide)
    · have hfeas : IsFeasibleSolution G 2 P R Finset.univ := by
        rw [isFeasibleSolution_iff]
        refine ⟨?_, ?_, ?_⟩
        · rw [isKDefectiveClique_iff]
          omega
        · intro u hu
          rw [mem_maximalKDefectiveSet]
          revert u hu
          decide
        · intro u hu
          clear hu
          revert u
          decide
      exact le_trans (by decide) hfeas.card_le_omegaK
  have hconf01 : combinedConflictRule G 2 P R 5 0 1 := by
    right; right; right; right
    have hw0 : vertexWeight G P 0 = 0 := by rw [vertexWeight_eq]; decide
    have hw1 : vertexWeight G P 1 = 0 := by rw [vertexWeight_eq]; decide
    have hcn : ((G.neighborFinset 0 ∩ G.neighborFinset 1) \ P).card = 1 := by
      have heq : (G.neighborFinset 0 ∩ G.neighborFinset 1) \ P = {4} := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_singleton]
        revert v
        decide
      rw [heq]
      decide
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [hcn, hgap_P, hw0, hw1]
    have hPcard : P.card = 2 := by decide
    rw [hPcard]
    norm_num
  have hopt : optBound G 2 P part (combinedConflictRule G 2 P R 5) = 4 := by
    apply le_antisymm
    · refine optBound_le_of_forall fun S hS ↦ ?_
      rcases isOptFeasible_iff.mp hS with ⟨hsub, _, hcf⟩
      have h0 : (S 0).card ≤ 1 := by
        have hS0 : S 0 ⊆ ({0, 1} : Finset (Fin 5)) := hsub 0
        by_contra hgt
        push Not at hgt
        have h2 : (S 0).card = 2 := le_antisymm (le_trans (Finset.card_le_card hS0) (by decide)) hgt
        have heq : S 0 = {0, 1} := Finset.eq_of_subset_of_card_le hS0 (by
          have : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
          omega)
        exact hcf 0 0 (heq ▸ by decide) 1 (heq ▸ by decide) hconf01
      have h1 : (S 1).card ≤ 1 := le_trans (Finset.card_le_card (hsub 1)) (by decide)
      have hPcard : P.card = 2 := by decide
      rw [Fin.sum_univ_two, hPcard]
      omega
    · let S : Fin 2 → Finset (Fin 5) := ![({0} : Finset (Fin 5)), ({4} : Finset (Fin 5))]
      have hSfeas : IsOptFeasible G 2 P part (combinedConflictRule G 2 P R 5) S := by
        rw [isOptFeasible_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro i
          fin_cases i
          · exact by decide
          · exact by decide
        · rw [Fin.sum_univ_two, hgap_P]
          have hw0 : vertexWeight G P 0 = 0 := by rw [vertexWeight_eq]; decide
          have hw4 : vertexWeight G P 4 = 0 := by rw [vertexWeight_eq]; decide
          simp [S, hw0, hw4]
        · intro i u hu v hv
          fin_cases i
          · have hu0 : u = 0 := by simpa [S] using hu
            have hv0 : v = 0 := by simpa [S] using hv
            subst hu0; subst hv0
            exact combinedConflictRule_irrefl 0
          · have hu4 : u = 4 := by simpa [S] using hu
            have hv4 : v = 4 := by simpa [S] using hv
            subst hu4; subst hv4
            exact combinedConflictRule_irrefl 4
      have hval : P.card + ∑ i : Fin 2, (S i).card = 4 := by
        rw [Fin.sum_univ_two]
        decide
      exact hval ▸ hSfeas.obj_le_optBound
  exact ⟨G, instDec, P, R, part, hconn, by decide, by decide, homega, hopt⟩

end OptBoundingRule

end Papers.arxiv_2407_16588
