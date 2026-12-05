module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Ashofteh, Moharram N. Iradmusa,
   "Derangement Representation of Graphs", arXiv:2404.13424, https://arxiv.org/abs/2404.13424v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.TrianglePacking.CliqueDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2404_13424.Defs

import PaperLib.Combinatorics.LatinSquare.Completion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# General Bounds and Exact Baseline Values for the Derangement Representation Number

This module formalizes the Latin-square row-expansion constructions, general clique-decomposition
and complement-edge upper bounds, clique-number lower bound, Latin-square row-uniqueness helpers,
and exact derangement representation numbers of complete graphs, single-edge-deleted complete
graphs, and edgeless graphs from `arXiv:2404.13424v1` under standard Lean axioms.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2404_13424`:

* `latinPairExpand` and `latinSetExpand`: row expansions `L(r, s)` and `L(S)` of Latin squares of
  orders `n - 1` and `n - |S| + 1` to `n`-row arrays whose rows are permutations agreeing on a
  prescribed pair `{r, s}` or subset `S` and disagreeing everywhere else.
* `isDerangementRepresentable_of_isEdgeDisjointCliqueDecomp_compl` and
  `derangementRepNum_le_of_isEdgeDisjointCliqueDecomp_compl`: upper bound
  `\mathrm{drn}(G) ≤ s(n + 1) - \sum_{C ∈ D} |C|` for any edge-disjoint clique decomposition `D` of
  `Gᶜ` of size `s = |D| ≥ 2`.
* `derangementRepNum_top` and `derangementRepNum_completeGraph`: exact value
  `\mathrm{drn}(K_n) = n` for all `n : ℕ`.
* `cliqueNum_le_derangementRepNum`: lower bound `\omega(G) ≤ \mathrm{drn}(G)` for every finite
  simple graph `G`.
* `latinSquare_row_eq_of_eq_on_compl`, `row_eq_of_erase_eq_of_col_ne`,
  `IsDerangementMatrix.row_eq_of_isNClique_erase_eq`, and
  `not_isDerangementRepresentable_of_isNClique_erase_eq`: Latin-square and representation-array
  row-uniqueness lemmas when two cliques share all but one vertex.
* `derangementRepNum_completeGraphMinus_top_two`, `derangementRepNum_deleteEdges_top_singleton`,
  and `derangementRepNum_eq_card_of_card_edgeFinset_compl_eq_one`: exact value
  `\mathrm{drn}(K_n - K_2) = n` for `n ≥ 4`.
* `derangementRepNum_le_pred_card_mul_card_edgeFinset_compl`: upper bound
  `\mathrm{drn}(G) ≤ (n - 1) q(Gᶜ)` when `q(Gᶜ) ≥ 2`.
* `isIntersectingSet_iff_inv_mul_notMem_derangements` and
  `card_le_factorial_pred_of_isIntersectingSet`: derangement characterization of intersecting
  permutation families and the Deza--Frankl bound `|S| ≤ (n - 1)!` on `Equiv.Perm (Fin n)`.
* `derangementRepNum_bot_of_factorial_lt_le`, `derangementRepNum_emptyGraph_fin`, and
  `derangementRepNum_emptyGraph_one`: exact value `\mathrm{drn}(\overline{K_n}) = k + 1` for
  `(k - 1)! < n ≤ k!` (`k ≥ 1`), together with `\mathrm{drn}(\overline{K_1}) = 1`.

## Source correspondence

* `arXiv:2404.13424v1`, Theorem 4:
  - (1) `isDerangementMatrix_top_of_latinSquare`, `derangementRepNum_top`,
    `derangementRepNum_completeGraph`;
  - (2) `latinSquare_row_eq_of_eq_on_compl`, `row_eq_of_erase_eq_of_col_ne`,
    `derangementRepNum_completeGraphMinus_top_two`, `derangementRepNum_deleteEdges_top_singleton`,
    `derangementRepNum_eq_card_of_card_edgeFinset_compl_eq_one`;
  - (3) `derangementRepNum_le_pred_card_mul_card_edgeFinset_compl`.
* `arXiv:2404.13424v1`, Theorem 5:
  `sum_card_sub_add_one_eq`, `isDerangementRepresentable_of_isEdgeDisjointCliqueDecomp_compl`,
  `derangementRepNum_le_of_isEdgeDisjointCliqueDecomp_compl`.
* `arXiv:2404.13424v1`, Definition 8 (row expansion `L(r, s)`):
  `latinPairExpand`, `latinPairExpand_def`, `latinPairExpand_row_bijective`,
  `latinPairExpand_eq_of_pair`, `latinPairExpand_ne_of_not_pair`.
* `arXiv:2404.13424v1`, Corollary 9 (`\mathrm{drn}(G) ≥ \omega(G)`):
  `cliqueNum_le_derangementRepNum`.
* `arXiv:2404.13424v1`, Definition 10 (row expansion `L(S)`):
  `latinSetExpand`, `latinSetExpand_def`, `latinSetExpand_row_bijective`,
  `latinSetExpand_eq_of_mem`, `latinSetExpand_ne_of_not_both_mem`.
* `arXiv:2404.13424v1`, Definition 11 and Deza--Frankl citation:
  `isIntersectingSet_iff_inv_mul_notMem_derangements`,
  `card_le_factorial_pred_of_isIntersectingSet`.
* `arXiv:2404.13424v1`, Theorem 12:
  `isDerangementRepresentable_bot_succ_of_card_le_factorial`,
  `card_le_factorial_pred_of_isDerangementRepresentable_bot`,
  `derangementRepNum_bot_of_factorial_lt_le`, `derangementRepNum_emptyGraph_fin`,
  `derangementRepNum_emptyGraph_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2404_13424

/-! ### Pair and clique-set Latin-square row expansions `L(r, s)` and `L(S)` -/

section LatinExpansions

/-- Row expansion `L(r, s)` of a Latin square `L` of order `n - 1` along `r < s` in `Fin n`,
producing an `n × (n - 1)` array over `Fin (n - 1)` whose rows `r` and `s` coincide and all other
row pairs disagree in every column. -/
def latinPairExpand {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s : Fin n} (hrs : r < s)
    (i : Fin n) (j : Fin (n - 1)) : Fin (n - 1) :=
  if hi : i.1 < s.1 then
    L ⟨i.1, by have := s.2; omega⟩ j
  else if i = s then
    L ⟨r.1, by have : r.1 < s.1 := hrs; have := s.2; omega⟩ j
  else
    L ⟨i.1 - 1, by have := i.2; omega⟩ j

/-- Unfolding equation for `latinPairExpand`. -/
theorem latinPairExpand_def {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s : Fin n} (hrs : r < s) :
    latinPairExpand L hrs = fun i j ↦
      if hi : i.1 < s.1 then
        L ⟨i.1, by have := s.2; omega⟩ j
      else if i = s then
        L ⟨r.1, by have : r.1 < s.1 := hrs; have := s.2; omega⟩ j
      else
        L ⟨i.1 - 1, by have := i.2; omega⟩ j :=
  rfl

/-- Evaluation of `latinPairExpand` at a row index `i < s`. -/
@[simp, grind =]
theorem latinPairExpand_of_lt {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s i : Fin n}
    (hrs : r < s) (hi : i < s) (j : Fin (n - 1)) :
    latinPairExpand L hrs i j =
      L ⟨i.1, by have : i.1 < s.1 := hi; have := s.2; omega⟩ j := by
  have hi' : i.1 < s.1 := hi
  simp [latinPairExpand, hi']

/-- Evaluation of `latinPairExpand` at row `s`. -/
@[simp, grind =]
theorem latinPairExpand_self_right {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s : Fin n}
    (hrs : r < s) (j : Fin (n - 1)) :
    latinPairExpand L hrs s j =
      L ⟨r.1, by have : r.1 < s.1 := hrs; have := s.2; omega⟩ j := by
  simp [latinPairExpand]

/-- Evaluation of `latinPairExpand` at a row index `s < i`. -/
@[simp, grind =]
theorem latinPairExpand_of_gt {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s i : Fin n}
    (hrs : r < s) (hi : s < i) (j : Fin (n - 1)) :
    latinPairExpand L hrs i j =
      L ⟨i.1 - 1, by have : s.1 < i.1 := hi; have := i.2; omega⟩ j := by
  have hnotlt : ¬ i.1 < s.1 := by have : s.1 < i.1 := hi; omega
  have hne : i ≠ s := ne_of_gt hi
  simp [latinPairExpand, hnotlt, hne]

/-- Every row of `latinPairExpand L hrs` is a bijection on `Fin (n - 1)`. -/
theorem latinPairExpand_row_bijective {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s : Fin n}
    (hrs : r < s) (i : Fin n) :
    Function.Bijective (latinPairExpand L hrs i) := by
  rcases lt_trichotomy i s with hi | rfl | hi
  · have heq : latinPairExpand L hrs i =
        L ⟨i.1, by have : i.1 < s.1 := hi; have := s.2; omega⟩ :=
      funext fun j ↦ latinPairExpand_of_lt L hrs hi j
    rw [heq]
    exact L.row_bijective _
  · have heq : latinPairExpand L hrs i =
        L ⟨r.1, by have : r.1 < i.1 := hrs; have := i.2; omega⟩ :=
      funext fun j ↦ latinPairExpand_self_right L hrs j
    rw [heq]
    exact L.row_bijective _
  · have heq : latinPairExpand L hrs i =
        L ⟨i.1 - 1, by have : s.1 < i.1 := hi; have := i.2; omega⟩ :=
      funext fun j ↦ latinPairExpand_of_gt L hrs hi j
    rw [heq]
    exact L.row_bijective _

/-- Rows `r` and `s` of `latinPairExpand L hrs` agree in every column. -/
theorem latinPairExpand_eq_of_pair {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s : Fin n}
    (hrs : r < s) (j : Fin (n - 1)) :
    latinPairExpand L hrs r j = latinPairExpand L hrs s j := by
  rw [latinPairExpand_of_lt L hrs hrs, latinPairExpand_self_right L hrs]

/-- Distinct rows `i ≠ i'` not forming the pair `{r, s}` disagree in every column of
`latinPairExpand L hrs`. -/
theorem latinPairExpand_ne_of_not_pair {n : ℕ} (L : LatinSquare (Fin (n - 1))) {r s i i' : Fin n}
    (hrs : r < s) (hne : i ≠ i') (hpair : ¬ ((i = r ∧ i' = s) ∨ (i = s ∧ i' = r)))
    (j : Fin (n - 1)) :
    latinPairExpand L hrs i j ≠ latinPairExpand L hrs i' j := by
  have hrs_val : r.1 < s.1 := hrs
  have hne_val : i.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
  intro heq
  rcases lt_trichotomy i s with hi | his | hi <;>
    rcases lt_trichotomy i' s with hi' | hi's | hi'
  · rw [latinPairExpand_of_lt L hrs hi, latinPairExpand_of_lt L hrs hi'] at heq
    exact hne_val (congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq))
  · rw [hi's, latinPairExpand_of_lt L hrs hi, latinPairExpand_self_right L hrs] at heq
    have hir : i.1 = r.1 :=
      congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq)
    exact hpair (Or.inl ⟨Fin.ext hir, hi's⟩)
  · rw [latinPairExpand_of_lt L hrs hi, latinPairExpand_of_gt L hrs hi'] at heq
    have hidx : i.1 = i'.1 - 1 :=
      congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq)
    have : i.1 < s.1 := hi
    have : s.1 < i'.1 := hi'
    omega
  · rw [his, latinPairExpand_self_right L hrs, latinPairExpand_of_lt L hrs hi'] at heq
    have hri' : r.1 = i'.1 :=
      congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq)
    exact hpair (Or.inr ⟨his, Fin.ext hri'.symm⟩)
  · exact hne (his.trans hi's.symm)
  · rw [his, latinPairExpand_self_right L hrs, latinPairExpand_of_gt L hrs hi'] at heq
    have hidx : r.1 = i'.1 - 1 :=
      congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq)
    have : s.1 < i'.1 := hi'
    omega
  · rw [latinPairExpand_of_gt L hrs hi, latinPairExpand_of_lt L hrs hi'] at heq
    have hidx : i.1 - 1 = i'.1 :=
      congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq)
    have : s.1 < i.1 := hi
    have : i'.1 < s.1 := hi'
    omega
  · rw [hi's, latinPairExpand_of_gt L hrs hi, latinPairExpand_self_right L hrs] at heq
    have hidx : i.1 - 1 = r.1 :=
      congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq)
    have : s.1 < i.1 := hi
    omega
  · rw [latinPairExpand_of_gt L hrs hi, latinPairExpand_of_gt L hrs hi'] at heq
    have hidx : i.1 - 1 = i'.1 - 1 :=
      congrArg (fun x : Fin (n - 1) ↦ x.1) ((L.col_bijective j).injective heq)
    have : s.1 < i.1 := hi
    have : s.1 < i'.1 := hi'
    omega

private lemma card_univ_filter_lt_fin {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (· < i)).card = i.1 := by
  rw [← Finset.card_range i.1]
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
  have hlt : m < i.1 := Finset.mem_range.mp hm
  exact ⟨⟨m, hlt.trans i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩

private lemma card_univ_filter_gt_fin {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (i < ·)).card = n - 1 - i.1 := by
  have hunion : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter (· < i)) ∪ insert i (Finset.univ.filter (i < ·)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, true_and,
      true_iff]
    rcases lt_trichotomy x i with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  have hdisj : Disjoint (Finset.univ.filter (· < i))
      (insert i (Finset.univ.filter (i < ·))) := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hlt : x < i := (Finset.mem_filter.mp hx₁).2
    rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
    · exact lt_irrefl x hlt
    · exact lt_asymm hlt (Finset.mem_filter.mp hx₂).2
  have hnotmem : i ∉ (Finset.univ : Finset (Fin n)).filter (i < ·) := by simp
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem hnotmem, card_univ_filter_lt_fin] at hcard
  have := i.2
  omega

/-- Index bound for `latinSetExpand`: for any nonempty `S : Finset (Fin n)` and any
`i ∉ S.erase (S.min' hS)`, subtracting the count of elements in `S.erase (S.min' hS)` strictly
below `i` lands in `Fin (n - S.card + 1)`. -/
theorem latinSetExpand_sub_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) {i : Fin n}
    (hi : i ∉ S.erase (S.min' hS)) :
    i.1 - ((S.erase (S.min' hS)).filter (· < i)).card < n - S.card + 1 := by
  let s₁ := S.min' hS
  let T := S.erase s₁
  have hs₁ : s₁ ∈ S := Finset.min'_mem S hS
  have hS_le : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hT_card : T.card = S.card - 1 := Finset.card_erase_of_mem hs₁
  have hT_part : T = T.filter (· < i) ∪ T.filter (i < ·) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy x i with h | rfl | h
    · exact Or.inl ⟨hx, h⟩
    · exact False.elim (hi hx)
    · exact Or.inr ⟨hx, h⟩
  have hT_disj : Disjoint (T.filter (· < i)) (T.filter (i < ·)) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      lt_asymm (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hsum : (T.filter (· < i)).card + (T.filter (i < ·)).card = S.card - 1 := by
    rw [← Finset.card_union_of_disjoint hT_disj, ← hT_part, hT_card]
  have hlt_le : (T.filter (· < i)).card ≤ i.1 := by
    rw [← card_univ_filter_lt_fin i]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
  have hgt_le : (T.filter (i < ·)).card ≤ n - 1 - i.1 := by
    rw [← card_univ_filter_gt_fin i]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
  have hi_lt : i.1 < n := i.2
  change i.1 - (T.filter (· < i)).card < n - S.card + 1
  omega

/-- The minimum element `S.min' hS` of a nonempty `S : Finset (Fin n)` has value strictly less than
`n - S.card + 1`. -/
theorem latinSetExpand_min_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    (S.min' hS).1 < n - S.card + 1 := by
  have hnotmem : S.min' hS ∉ S.erase (S.min' hS) := Finset.notMem_erase _ _
  have hempty : (S.erase (S.min' hS)).filter (· < S.min' hS) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨hxE, hlt⟩ := Finset.mem_filter.mp hx
    exact not_le_of_gt hlt (Finset.min'_le S x (Finset.mem_of_mem_erase hxE))
  have hlt := latinSetExpand_sub_lt hS hnotmem
  rwa [hempty, Finset.card_empty, Nat.sub_zero] at hlt

private lemma latinSetExpand_idx_strictMono {n : ℕ} {T : Finset (Fin n)} {a b : Fin n}
    (hab : a < b) (ha : a ∉ T) :
    a.1 - (T.filter (· < a)).card < b.1 - (T.filter (· < b)).card := by
  let M := (Finset.univ : Finset (Fin n)).filter (fun x ↦ a ≤ x ∧ x < b)
  have hM_part : (Finset.univ : Finset (Fin n)).filter (· < b) =
      (Finset.univ.filter (· < a)) ∪ M := by
    ext x
    simp only [M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxb ↦ (lt_or_ge x a).imp id fun hax ↦ ⟨hax, hxb⟩,
      fun h ↦ h.elim (fun hxa ↦ hxa.trans hab) And.right⟩
  have hM_disj : Disjoint ((Finset.univ : Finset (Fin n)).filter (· < a)) M :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      not_le_of_gt (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2.1
  have hM_card : M.card = b.1 - a.1 := by
    have hc := congrArg Finset.card hM_part
    rw [Finset.card_union_of_disjoint hM_disj, card_univ_filter_lt_fin,
      card_univ_filter_lt_fin] at hc
    have hab_val : a.1 < b.1 := hab
    omega
  have hT_part : T.filter (· < b) = T.filter (· < a) ∪ T.filter (fun x ↦ a ≤ x ∧ x < b) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hxT, hxb⟩ ↦ (lt_or_ge x a).imp (fun hxa ↦ ⟨hxT, hxa⟩)
      (fun hax ↦ ⟨hxT, hax, hxb⟩),
      fun h ↦ h.elim (fun ⟨hxT, hxa⟩ ↦ ⟨hxT, hxa.trans hab⟩)
        (fun ⟨hxT, _, hxb⟩ ↦ ⟨hxT, hxb⟩)⟩
  have hT_disj : Disjoint (T.filter (· < a)) (T.filter (fun x ↦ a ≤ x ∧ x < b)) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      not_le_of_gt (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2.1
  have hsub_erase : T.filter (fun x ↦ a ≤ x ∧ x < b) ⊆ M.erase a := by
    intro x hx
    obtain ⟨hxT, hax, hxb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun h ↦ ha (h ▸ hxT),
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hax, hxb⟩⟩
  have ha_mem_M : a ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, hab⟩
  have hmid_lt : (T.filter (fun x ↦ a ≤ x ∧ x < b)).card < b.1 - a.1 := by
    have hle := Finset.card_le_card hsub_erase
    rw [Finset.card_erase_of_mem ha_mem_M, hM_card] at hle
    have hab_val : a.1 < b.1 := hab
    omega
  have hTb : (T.filter (· < b)).card =
      (T.filter (· < a)).card + (T.filter (fun x ↦ a ≤ x ∧ x < b)).card := by
    rw [hT_part, Finset.card_union_of_disjoint hT_disj]
  have ha_le : (T.filter (· < a)).card ≤ a.1 := by
    rw [← card_univ_filter_lt_fin a]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
  omega

/-- Row expansion `L(S)` of a Latin square `L` of order `n - |S| + 1` along a nonempty subset
`S : Finset (Fin n)`, producing an `n × (n - |S| + 1)` array over `Fin (n - |S| + 1)` in which all
rows indexed by `S` agree with row `S.min' hS` and any two distinct rows not both in `S` disagree
in every column. -/
def latinSetExpand {n : ℕ} {S : Finset (Fin n)} (L : LatinSquare (Fin (n - S.card + 1)))
    (hS : S.Nonempty) (i : Fin n) (j : Fin (n - S.card + 1)) : Fin (n - S.card + 1) :=
  if hi : i ∈ S.erase (S.min' hS) then
    L ⟨(S.min' hS).1, latinSetExpand_min_lt hS⟩ j
  else
    L ⟨i.1 - ((S.erase (S.min' hS)).filter (· < i)).card, latinSetExpand_sub_lt hS hi⟩ j

/-- Unfolding equation for `latinSetExpand`. -/
theorem latinSetExpand_def {n : ℕ} {S : Finset (Fin n)} (L : LatinSquare (Fin (n - S.card + 1)))
    (hS : S.Nonempty) :
    latinSetExpand L hS = fun i j ↦
      if hi : i ∈ S.erase (S.min' hS) then
        L ⟨(S.min' hS).1, latinSetExpand_min_lt hS⟩ j
      else
        L ⟨i.1 - ((S.erase (S.min' hS)).filter (· < i)).card, latinSetExpand_sub_lt hS hi⟩ j :=
  rfl

/-- Evaluation of `latinSetExpand` at any row `i ∈ S.erase (S.min' hS)`. -/
@[simp, grind =]
theorem latinSetExpand_of_mem_erase {n : ℕ} {S : Finset (Fin n)}
    (L : LatinSquare (Fin (n - S.card + 1))) (hS : S.Nonempty) {i : Fin n}
    (hi : i ∈ S.erase (S.min' hS)) (j : Fin (n - S.card + 1)) :
    latinSetExpand L hS i j = L ⟨(S.min' hS).1, latinSetExpand_min_lt hS⟩ j := by
  simp [latinSetExpand, hi]

/-- Evaluation of `latinSetExpand` at any row `i ∉ S.erase (S.min' hS)`. -/
@[simp, grind =]
theorem latinSetExpand_of_notMem_erase {n : ℕ} {S : Finset (Fin n)}
    (L : LatinSquare (Fin (n - S.card + 1))) (hS : S.Nonempty) {i : Fin n}
    (hi : i ∉ S.erase (S.min' hS)) (j : Fin (n - S.card + 1)) :
    latinSetExpand L hS i j =
      L ⟨i.1 - ((S.erase (S.min' hS)).filter (· < i)).card, latinSetExpand_sub_lt hS hi⟩ j := by
  simp [latinSetExpand, hi]

/-- Every row `i ∈ S` of `latinSetExpand L hS` equals row `(S.min' hS).1` of `L`. -/
theorem latinSetExpand_of_mem {n : ℕ} {S : Finset (Fin n)}
    (L : LatinSquare (Fin (n - S.card + 1))) (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S)
    (j : Fin (n - S.card + 1)) :
    latinSetExpand L hS i j = L ⟨(S.min' hS).1, latinSetExpand_min_lt hS⟩ j := by
  by_cases hmem : i ∈ S.erase (S.min' hS)
  · exact latinSetExpand_of_mem_erase L hS hmem j
  · have his : i = S.min' hS := by
      by_contra hne
      exact hmem (Finset.mem_erase.mpr ⟨hne, hi⟩)
    subst his
    rw [latinSetExpand_of_notMem_erase L hS hmem]
    have hempty : (S.erase (S.min' hS)).filter (· < S.min' hS) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      obtain ⟨hxE, hlt⟩ := Finset.mem_filter.mp hx
      exact not_le_of_gt hlt (Finset.min'_le S x (Finset.mem_of_mem_erase hxE))
    congr 2
    rw [hempty, Finset.card_empty, Nat.sub_zero]

/-- Every row of `latinSetExpand L hS` is a bijection on `Fin (n - S.card + 1)`. -/
theorem latinSetExpand_row_bijective {n : ℕ} {S : Finset (Fin n)}
    (L : LatinSquare (Fin (n - S.card + 1))) (hS : S.Nonempty) (i : Fin n) :
    Function.Bijective (latinSetExpand L hS i) := by
  by_cases hi : i ∈ S.erase (S.min' hS)
  · have heq : latinSetExpand L hS i = L ⟨(S.min' hS).1, latinSetExpand_min_lt hS⟩ :=
      funext fun j ↦ latinSetExpand_of_mem_erase L hS hi j
    rw [heq]
    exact L.row_bijective _
  · have heq : latinSetExpand L hS i =
        L ⟨i.1 - ((S.erase (S.min' hS)).filter (· < i)).card, latinSetExpand_sub_lt hS hi⟩ :=
      funext fun j ↦ latinSetExpand_of_notMem_erase L hS hi j
    rw [heq]
    exact L.row_bijective _

/-- Any two rows `i, i' ∈ S` agree in every column of `latinSetExpand L hS`. -/
theorem latinSetExpand_eq_of_mem {n : ℕ} {S : Finset (Fin n)}
    (L : LatinSquare (Fin (n - S.card + 1))) (hS : S.Nonempty) {i i' : Fin n}
    (hi : i ∈ S) (hi' : i' ∈ S) (j : Fin (n - S.card + 1)) :
    latinSetExpand L hS i j = latinSetExpand L hS i' j := by
  rw [latinSetExpand_of_mem L hS hi, latinSetExpand_of_mem L hS hi']

/-- Any two distinct rows `i ≠ i'` not both belonging to `S` disagree in every column of
`latinSetExpand L hS`. -/
theorem latinSetExpand_ne_of_not_both_mem {n : ℕ} {S : Finset (Fin n)}
    (L : LatinSquare (Fin (n - S.card + 1))) (hS : S.Nonempty) {i i' : Fin n}
    (hne : i ≠ i') (hnot : ¬ (i ∈ S ∧ i' ∈ S)) (j : Fin (n - S.card + 1)) :
    latinSetExpand L hS i j ≠ latinSetExpand L hS i' j := by
  let s₁ := S.min' hS
  have hs₁ : s₁ ∈ S := Finset.min'_mem S hS
  let f : Fin n → Fin n := fun x ↦ if x ∈ S then s₁ else x
  have hf_eq : ∀ x : Fin n, latinSetExpand L hS x j = latinSetExpand L hS (f x) j := fun x ↦ by
    dsimp only [f]
    split_ifs with hx
    · exact latinSetExpand_eq_of_mem L hS hx hs₁ j
    · rfl
  have hf_notMem : ∀ x : Fin n, f x ∉ S.erase s₁ := fun x ↦ by
    dsimp only [f]
    split_ifs with hx
    · exact Finset.notMem_erase s₁ S
    · exact fun h ↦ hx (Finset.mem_of_mem_erase h)
  have hf_ne : f i ≠ f i' := by
    dsimp only [f]
    split_ifs with hi hi' hi'
    · exact False.elim (hnot ⟨hi, hi'⟩)
    · exact fun h ↦ hi' (h ▸ hs₁)
    · exact fun h ↦ hi (h.symm ▸ hs₁)
    · exact hne
  rw [hf_eq i, hf_eq i', latinSetExpand_of_notMem_erase L hS (hf_notMem i),
    latinSetExpand_of_notMem_erase L hS (hf_notMem i')]
  intro heq
  have hidx : (f i).1 - ((S.erase s₁).filter (· < f i)).card =
      (f i').1 - ((S.erase s₁).filter (· < f i')).card :=
    congrArg (fun x : Fin (n - S.card + 1) ↦ x.1) ((L.col_bijective j).injective heq)
  rcases lt_or_gt_of_ne hf_ne with hlt | hgt
  · exact absurd hidx (ne_of_lt (latinSetExpand_idx_strictMono hlt (hf_notMem i)))
  · exact absurd hidx (ne_of_gt (latinSetExpand_idx_strictMono hgt (hf_notMem i')))

end LatinExpansions

/-! ### Edge-disjoint clique-decomposition upper bound on `\mathrm{drn}(G)` -/

section CliqueDecompositionBound

private def canonicalLatinSquareFin : ∀ k : ℕ, LatinSquare (Fin k)
  | 0 => ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | k + 1 => LatinSquare.add (Fin (k + 1))

/-- Arithmetic identity rewriting `∑ C ∈ D, (Fintype.card V - C.card + 1)` as
`D.card * (Fintype.card V + 1) - ∑ C ∈ D, C.card`. -/
theorem sum_card_sub_add_one_eq {V : Type*} [Fintype V] (D : Finset (Finset V)) :
    ∑ C ∈ D, (Fintype.card V - C.card + 1) =
      D.card * (Fintype.card V + 1) - ∑ C ∈ D, C.card := by
  have hadd :
      (∑ C ∈ D, (Fintype.card V - C.card + 1)) + ∑ C ∈ D, C.card =
        D.card * (Fintype.card V + 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ C ∈ D, (Fintype.card V - C.card + 1) + C.card = Fintype.card V + 1 :=
      fun C _ ↦ by
        have hle : C.card ≤ Fintype.card V := Finset.card_le_univ C
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  omega

/-- If `D` is an edge-disjoint clique decomposition of `Gᶜ` with `2 ≤ D.card`, then `G` admits a
derangement representation of degree `D.card * (Fintype.card V + 1) - ∑ C ∈ D, C.card`. -/
theorem isDerangementRepresentable_of_isEdgeDisjointCliqueDecomp_compl
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Finset (Finset V)} (hD : Gᶜ.IsEdgeDisjointCliqueDecomp D) (hs : 2 ≤ D.card) :
    IsDerangementRepresentable G (D.card * (Fintype.card V + 1) - ∑ C ∈ D, C.card) := by
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let S (C : D) : Finset (Fin n) := C.1.map eV.toEmbedding
  have hS_card : ∀ C : D, (S C).card = C.1.card := fun C ↦ Finset.card_map _
  have hS_nonempty : ∀ C : D, (S C).Nonempty := fun C ↦ by
    refine Finset.card_pos.mp ?_
    have h2 : 2 ≤ C.1.card := hD.two_le_card C.2
    rw [hS_card]
    omega
  have hmem_S : ∀ (C : D) (v : V), eV v ∈ S C ↔ v ∈ C.1 := fun C v ↦ by
    simp [S]
  let blockPerm (v : V) (C : D) : Equiv.Perm (Fin (n - (S C).card + 1)) :=
    Equiv.ofBijective
      (latinSetExpand (canonicalLatinSquareFin (n - (S C).card + 1)) (hS_nonempty C) (eV v))
      (latinSetExpand_row_bijective _ (hS_nonempty C) (eV v))
  let α := Σ C : D, Fin (n - (S C).card + 1)
  let σ (v : V) : Equiv.Perm α :=
    { toFun := fun p ↦ ⟨p.1, blockPerm v p.1 p.2⟩
      invFun := fun p ↦ ⟨p.1, (blockPerm v p.1).symm p.2⟩
      left_inv := fun ⟨C, j⟩ ↦ congrArg (Sigma.mk C) ((blockPerm v C).symm_apply_apply j)
      right_inv := fun ⟨C, j⟩ ↦ congrArg (Sigma.mk C) ((blockPerm v C).apply_symm_apply j) }
  let N := D.card * (n + 1) - ∑ C ∈ D, C.card
  have hcard_α : Fintype.card α = N := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, hS_card]
    rw [Finset.sum_coe_sort D (fun C ↦ n - C.card + 1)]
    exact sum_card_sub_add_one_eq D
  let eα : α ≃ Fin N := Fintype.equivFinOfCardEq hcard_α
  refine ⟨fun v ↦ eα.permCongr (σ v), ?_, ?_⟩
  · intro v u hπ
    by_contra hne
    have hσ : σ v = σ u := eα.permCongr.injective hπ
    have hmem_all : ∀ C ∈ D, v ∈ C ∧ u ∈ C := by
      intro C hC
      let C' : D := ⟨C, hC⟩
      let j₀ : Fin (n - (S C').card + 1) := ⟨0, by omega⟩
      have heq_p : σ v ⟨C', j₀⟩ = σ u ⟨C', j₀⟩ := DFunLike.congr_fun hσ ⟨C', j₀⟩
      have heq_j : blockPerm v C' j₀ = blockPerm u C' j₀ := eq_of_heq (Sigma.mk.inj heq_p).2
      rw [← hmem_S C' v, ← hmem_S C' u]
      by_contra hnot
      exact latinSetExpand_ne_of_not_both_mem _ (hS_nonempty C') (eV.injective.ne hne) hnot j₀ heq_j
    obtain ⟨C₁, hC₁, C₂, hC₂, hCne⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
    have hv₁₂ : v ∈ C₁ ∩ C₂ := Finset.mem_inter.mpr ⟨(hmem_all C₁ hC₁).1, (hmem_all C₂ hC₂).1⟩
    have hu₁₂ : u ∈ C₁ ∩ C₂ := Finset.mem_inter.mpr ⟨(hmem_all C₁ hC₁).2, (hmem_all C₂ hC₂).2⟩
    have hpair_sub : ({v, u} : Finset V) ⊆ C₁ ∩ C₂ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv₁₂
      · exact (Finset.mem_singleton.mp hw) ▸ hu₁₂
    have h2 : 2 ≤ (C₁ ∩ C₂).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hpair_sub
    have h1 : (C₁ ∩ C₂).card ≤ 1 := hD.card_inter_le_one hC₁ hC₂ hCne
    omega
  · intro v u
    have hiff : (∀ i : Fin N, eα.permCongr (σ v) i ≠ eα.permCongr (σ u) i) ↔
        ∀ p : α, σ v p ≠ σ u p := by
      constructor
      · intro h p hp
        exact h (eα p) (by simp [hp])
      · intro h i hi
        exact h (eα.symm i) (eα.injective (by simpa using hi))
    rw [hiff]
    by_cases hadj : G.Adj v u
    · refine ⟨fun _ ⟨C, j⟩ hp ↦ ?_, fun _ ↦ hadj⟩
      have heq_j : blockPerm v C j = blockPerm u C j := eq_of_heq (Sigma.mk.inj hp).2
      have hnot_both : ¬ (eV v ∈ S C ∧ eV u ∈ S C) := by
        rintro ⟨hvS, huS⟩
        have hvC : v ∈ (C.1 : Set V) := (hmem_S C v).mp hvS
        have huC : u ∈ (C.1 : Set V) := (hmem_S C u).mp huS
        have hcadj : Gᶜ.Adj v u := hD.isClique C.2 hvC huC hadj.ne
        exact hcadj.2 hadj
      exact latinSetExpand_ne_of_not_both_mem _ (hS_nonempty C)
        (eV.injective.ne hadj.ne) hnot_both j heq_j
    · refine ⟨fun h ↦ False.elim (hadj h), fun hall ↦ False.elim ?_⟩
      by_cases hne : v = u
      · subst hne
        obtain ⟨C₀, hC₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
        let C' : D := ⟨C₀, hC₀⟩
        exact hall ⟨C', ⟨0, by omega⟩⟩ rfl
      · have hcadj : Gᶜ.Adj v u := ⟨hne, hadj⟩
        obtain ⟨C₀, hC₀, hvC, huC⟩ := hD.2.2 hcadj
        let C' : D := ⟨C₀, hC₀⟩
        let j₀ : Fin (n - (S C').card + 1) := ⟨0, by omega⟩
        refine hall ⟨C', j₀⟩ (congrArg (Sigma.mk C') ?_)
        exact latinSetExpand_eq_of_mem _ (hS_nonempty C')
          ((hmem_S C' v).mpr hvC) ((hmem_S C' u).mpr huC) j₀

/-- Clique-decomposition upper bound on the derangement representation number: if `D` is an
edge-disjoint clique decomposition of `Gᶜ` with `2 ≤ D.card`, then
`\mathrm{drn}(G) ≤ D.card * (Fintype.card V + 1) - ∑ C ∈ D, C.card`. -/
theorem derangementRepNum_le_of_isEdgeDisjointCliqueDecomp_compl
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : Finset (Finset V)} (hD : Gᶜ.IsEdgeDisjointCliqueDecomp D) (hs : 2 ≤ D.card) :
    derangementRepNum G ≤ D.card * (Fintype.card V + 1) - ∑ C ∈ D, C.card :=
  derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_of_isEdgeDisjointCliqueDecomp_compl hD hs)

end CliqueDecompositionBound

/-! ### Complete graphs, clique-number lower bound, `K_n - K_2`, and complement-edge bound -/

section CompleteAndNearlyCompleteBaseline

/-- Every Latin square of positive order `m ≥ 1` on `Fin m` forms a derangement `m`-representation
array for the complete graph on `Fin m`. -/
theorem isDerangementMatrix_top_of_latinSquare {m : ℕ} (hm : 1 ≤ m) (L : LatinSquare (Fin m)) :
    IsDerangementMatrix (⊤ : SimpleGraph (Fin m)) L := by
  let j₀ : Fin m := ⟨0, hm⟩
  refine ⟨fun v ↦ (L.row_bijective v).injective, ?_, fun v u ↦ ?_⟩
  · intro v u hEq
    exact (L.col_bijective j₀).injective (congr_fun hEq j₀)
  · simp only [SimpleGraph.top_adj]
    exact ⟨fun hne j heq ↦ hne ((L.col_bijective j).injective heq),
      fun hall hEq ↦ hall j₀ (congrArg (fun x ↦ L x j₀) hEq)⟩

/-- The derangement representation number of the complete graph `SimpleGraph.completeGraph (Fin n)`
equals `n` for every `n : ℕ`. -/
theorem derangementRepNum_completeGraph (n : ℕ) :
    derangementRepNum (SimpleGraph.completeGraph (Fin n)) = n := by
  rcases n with _ | m
  · exact derangementRepNum_of_isEmpty _
  · rw [SimpleGraph.completeGraph_eq_top, derangementRepNum_eq_iff]
    refine ⟨(isDerangementMatrix_top_of_latinSquare (Nat.le_add_left 1 m)
        (LatinSquare.add (Fin (m + 1)))).isDerangementRepresentable, ?_⟩
    intro k hk ⟨π, hπ⟩
    have hk_pos : 1 ≤ k := hπ.one_le_of_nonempty
    let i₀ : Fin k := ⟨0, hk_pos⟩
    have hinj : Function.Injective (fun v : Fin (m + 1) ↦ π v i₀) := by
      intro v u hEq
      by_contra hne
      exact (hπ.adj_iff.mp hne) i₀ hEq
    have hle : m + 1 ≤ k := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
    omega

/-- The derangement representation number of the complete graph `⊤` on any finite vertex type `V`
equals `Nat.card V`. -/
@[simp]
theorem derangementRepNum_top {V : Type*} [Finite V] :
    derangementRepNum (⊤ : SimpleGraph V) = Nat.card V := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFinOfCardEq rfl
  let iso : (⊤ : SimpleGraph V) ≃g SimpleGraph.completeGraph (Fin (Nat.card V)) :=
    { toEquiv := e
      map_rel_iff' := by simp }
  rw [derangementRepNum_congr iso, derangementRepNum_completeGraph]

/-- Clique-number lower bound: every finite simple graph `G` satisfies
`G.cliqueNum ≤ derangementRepNum G`. -/
theorem cliqueNum_le_derangementRepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ derangementRepNum G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hind_top : G.induce (s : Set V) = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.top_adj, ne_eq,
      Subtype.mk.injEq]
    exact ⟨G.ne_of_adj, fun hne ↦ hs.isClique hu hv hne⟩
  have hcard : Nat.card (s : Set V) = G.cliqueNum := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hs.card_eq]
  calc
    G.cliqueNum = Nat.card (s : Set V) := hcard.symm
    _ = derangementRepNum (⊤ : SimpleGraph (s : Set V)) := derangementRepNum_top.symm
    _ = derangementRepNum (G.induce (s : Set V)) := by rw [hind_top]
    _ ≤ derangementRepNum G := derangementRepNum_induce_le G (s : Set V)

/-- Last-row uniqueness for bundled Latin squares: if two Latin squares `L₁, L₂ : LatinSquare α`
agree on every row distinct from `r`, then they also agree on row `r`. -/
theorem latinSquare_row_eq_of_eq_on_compl {α : Type*} {L₁ L₂ : LatinSquare α} {r : α}
    (h : ∀ i ≠ r, L₁ i = L₂ i) :
    L₁ r = L₂ r := by
  ext j
  obtain ⟨i, hi⟩ := (L₁.col_bijective j).surjective (L₂ r j)
  by_cases hir : i = r
  · exact hir ▸ hi
  · have h₂ : L₂ i j = L₂ r j := (congr_fun (h i hir) j).symm.trans hi
    exact False.elim (hir ((L₂.col_bijective j).injective h₂))

/-- Array-level Latin-square row uniqueness: if `M : V → Fin m → Fin m` is columnwise pairwise
distinct on two `m`-element vertex subsets `S₁, S₂ : Finset V` satisfying
`S₁.erase u₁ = S₂.erase u₂` with `u₂ ∈ S₂`, then `M u₁ = M u₂`. -/
theorem row_eq_of_erase_eq_of_col_ne {V : Type*} [DecidableEq V] {m : ℕ}
    {M : V → Fin m → Fin m} {S₁ S₂ : Finset V} {u₁ u₂ : V}
    (hu₂ : u₂ ∈ S₂) (hS₁ : S₁.card = m)
    (herase : S₁.erase u₁ = S₂.erase u₂)
    (hcol₁ : ∀ x ∈ S₁, ∀ y ∈ S₁, x ≠ y → ∀ j : Fin m, M x j ≠ M y j)
    (hcol₂ : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≠ y → ∀ j : Fin m, M x j ≠ M y j) :
    M u₁ = M u₂ := by
  funext j
  have hinj₁ : Set.InjOn (fun x ↦ M x j) (S₁ : Set V) := fun x hx y hy hEq ↦ by
    by_contra hne
    exact hcol₁ x hx y hy hne j hEq
  have himg_card : (S₁.image (fun x ↦ M x j)).card = (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_image_of_injOn hinj₁, hS₁, Finset.card_univ, Fintype.card_fin]
  have himg_univ : S₁.image (fun x ↦ M x j) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) himg_card.ge
  obtain ⟨x, hxS₁, hxEq⟩ := Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ (M u₂ j))
  by_cases hxu₁ : x = u₁
  · exact hxu₁ ▸ hxEq
  · have hxErase : x ∈ S₂.erase u₂ := herase ▸ Finset.mem_erase.mpr ⟨hxu₁, hxS₁⟩
    obtain ⟨hxu₂, hxS₂⟩ := Finset.mem_erase.mp hxErase
    exact False.elim (hcol₂ x hxS₂ u₂ hu₂ hxu₂ j hxEq)

/-- In any derangement `m`-representation array `M` of `G`, if two `m`-cliques `S₁` and `S₂` satisfy
`S₁.erase u₁ = S₂.erase u₂` with `u₂ ∈ S₂`, then `M u₁ = M u₂`. -/
theorem IsDerangementMatrix.row_eq_of_isNClique_erase_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} {M : V → Fin m → Fin m} (hM : IsDerangementMatrix G M)
    {S₁ S₂ : Finset V} {u₁ u₂ : V} (hC₁ : G.IsNClique m S₁) (hC₂ : G.IsNClique m S₂)
    (hu₂ : u₂ ∈ S₂) (herase : S₁.erase u₁ = S₂.erase u₂) :
    M u₁ = M u₂ :=
  row_eq_of_erase_eq_of_col_ne hu₂ hC₁.card_eq herase
    (fun _ hx _ hy hne ↦ hM.adj_iff.mp (hC₁.isClique hx hy hne))
    (fun _ hx _ hy hne ↦ hM.adj_iff.mp (hC₂.isClique hx hy hne))

/-- If `G` contains two `m`-cliques `S₁` and `S₂` with `u₂ ∈ S₂`, `u₁ ≠ u₂`, and
`S₁.erase u₁ = S₂.erase u₂`, then `G` admits no derangement `m`-representation. -/
theorem not_isDerangementRepresentable_of_isNClique_erase_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} {S₁ S₂ : Finset V} {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (hC₁ : G.IsNClique m S₁) (hC₂ : G.IsNClique m S₂)
    (hu₂ : u₂ ∈ S₂) (herase : S₁.erase u₁ = S₂.erase u₂) :
    ¬ IsDerangementRepresentable G m := by
  rw [isDerangementRepresentable_iff_exists_isDerangementMatrix]
  rintro ⟨M, hM⟩
  exact hne (hM.injective (hM.row_eq_of_isNClique_erase_eq hC₁ hC₂ hu₂ herase))

private def kMinusK2RectVal (n j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then 0 else if j + 1 < n then j + 1 else 2

private def kMinusK2ModVal (n j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 1 else if j + 1 < n then j + 1 else 2

private def kMinusK2Rect {n : ℕ} (hn : 4 ≤ n) (i : Fin 2) (j : Fin n) : Fin n :=
  if i.1 = 0 then j else ⟨kMinusK2RectVal n j.1, by dsimp [kMinusK2RectVal]; split_ifs <;> omega⟩

private def kMinusK2ModRow {n : ℕ} (hn : 4 ≤ n) (j : Fin n) : Fin n :=
  ⟨kMinusK2ModVal n j.1, by dsimp [kMinusK2ModVal]; split_ifs <;> omega⟩

private lemma isLatinRectangle_kMinusK2Rect {n : ℕ} (hn : 4 ≤ n) :
    IsLatinRectangle (kMinusK2Rect hn) := by
  refine ⟨fun i j₁ j₂ hEq ↦ ?_, fun j i₁ i₂ hEq ↦ ?_⟩
  · dsimp only [kMinusK2Rect] at hEq
    split_ifs at hEq with hi
    · exact hEq
    · have hval : kMinusK2RectVal n j₁.1 = kMinusK2RectVal n j₂.1 := congrArg Fin.val hEq
      have hj₁ := j₁.2
      have hj₂ := j₂.2
      dsimp only [kMinusK2RectVal] at hval
      split_ifs at hval <;> exact Fin.ext (by omega)
  · by_contra hne
    have h01 : kMinusK2Rect hn 0 j ≠ kMinusK2Rect hn 1 j := by
      intro h
      have hval : j.1 = kMinusK2RectVal n j.1 := congrArg Fin.val h
      have hj := j.2
      dsimp only [kMinusK2RectVal] at hval
      split_ifs at hval <;> omega
    have hi₁ : i₁.1 = 0 ∨ i₁.1 = 1 := by have := i₁.2; omega
    have hi₂ : i₂.1 = 0 ∨ i₂.1 = 1 := by have := i₂.2; omega
    rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2
    · exact hne (Fin.ext (h1.trans h2.symm))
    · exact h01 ((congrArg (fun x ↦ kMinusK2Rect hn x j) (Fin.ext h1)).symm.trans
        (hEq.trans (congrArg (fun x ↦ kMinusK2Rect hn x j) (Fin.ext h2))))
    · exact h01 ((congrArg (fun x ↦ kMinusK2Rect hn x j) (Fin.ext h2)).symm.trans
        (hEq.symm.trans (congrArg (fun x ↦ kMinusK2Rect hn x j) (Fin.ext h1))))
    · exact hne (Fin.ext (h1.trans h2.symm))

private lemma injective_kMinusK2ModRow {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (kMinusK2ModRow hn) := by
  intro j₁ j₂ hEq
  have hval : kMinusK2ModVal n j₁.1 = kMinusK2ModVal n j₂.1 := congrArg Fin.val hEq
  have hj₁ := j₁.2
  have hj₂ := j₂.2
  dsimp only [kMinusK2ModVal] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

/-- For every `n ≥ 4`, the single-edge-deleted complete graph `K_n - K_2` admits a derangement
`n`-representation. -/
theorem isDerangementRepresentable_completeGraphMinus_top_two {n : ℕ} (hn : 4 ≤ n) :
    IsDerangementRepresentable (completeGraphMinus n (⊤ : SimpleGraph (Fin 2))) n := by
  let emb : Fin 2 ↪ Fin n := Fin.castLEEmb (by omega : 2 ≤ n)
  obtain ⟨L, hL⟩ := (isLatinRectangle_kMinusK2Rect hn).exists_latinSquare_comp_embedding emb
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hL₀ : ∀ j : Fin n, L v₀ j = j := fun j ↦ hL 0 j
  have hL₁ : ∀ j : Fin n, L v₁ j = kMinusK2Rect hn 1 j := fun j ↦ hL 1 j
  let M : Fin n → Fin n → Fin n := fun i j ↦ if i = v₁ then kMinusK2ModRow hn j else L i j
  let rowSrc (j i : Fin n) : Fin n := if i = v₁ then (if j.1 < 2 then v₀ else v₁) else i
  have hM_eq : ∀ i j : Fin n, M i j = L (rowSrc j i) j := fun i j ↦ by
    dsimp only [M, rowSrc]
    split_ifs with hi hj2
    · rw [hL₀]
      apply Fin.ext
      change kMinusK2ModVal n j.1 = j.1
      dsimp only [kMinusK2ModVal]
      split_ifs <;> omega
    · rw [hL₁]
      apply Fin.ext
      change kMinusK2ModVal n j.1 = kMinusK2RectVal n j.1
      dsimp only [kMinusK2ModVal, kMinusK2RectVal]
      split_ifs <;> omega
    · rfl
  have hsrc_ge : ∀ (j x : Fin n), ¬ x.1 < 2 → rowSrc j x = x := fun j x hx ↦ by
    have hxv₁ : x ≠ v₁ := fun h ↦ hx (by simp [h, v₁])
    simp [rowSrc, hxv₁]
  have hsrc_lt : ∀ (j x : Fin n), x.1 < 2 → (rowSrc j x).1 < 2 := fun j x hx ↦ by
    dsimp only [rowSrc]
    split_ifs
    · exact Nat.zero_lt_two
    · exact Nat.one_lt_two
    · exact hx
  have hsrc_ne : ∀ {u w : Fin n}, u ≠ w → ¬ (u.1 < 2 ∧ w.1 < 2) →
      ∀ j : Fin n, rowSrc j u ≠ rowSrc j w := by
    intro u w hne hnot j hsrc
    by_cases hu2 : u.1 < 2 <;> by_cases hw2 : w.1 < 2
    · exact hnot ⟨hu2, hw2⟩
    · rw [hsrc_ge j w hw2] at hsrc
      exact hw2 (hsrc ▸ hsrc_lt j u hu2)
    · rw [hsrc_ge j u hu2] at hsrc
      exact hu2 (hsrc.symm ▸ hsrc_lt j w hw2)
    · rw [hsrc_ge j u hu2, hsrc_ge j w hw2] at hsrc
      exact hne hsrc
  refine IsDerangementMatrix.isDerangementRepresentable (M := M) ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [M]
    split_ifs
    · exact injective_kMinusK2ModRow hn
    · exact (L.row_bijective i).injective
  · intro u w hEq
    by_contra hne
    by_cases hpair : u.1 < 2 ∧ w.1 < 2
    · let j₂ : Fin n := ⟨2, by omega⟩
      have heq₂ : L (rowSrc j₂ u) j₂ = L (rowSrc j₂ w) j₂ := by
        rw [← hM_eq, ← hM_eq, congr_fun hEq j₂]
      have hsrc₂ : rowSrc j₂ u = rowSrc j₂ w := (L.col_bijective j₂).injective heq₂
      have hsame : ∀ x : Fin n, rowSrc j₂ x = x := fun x ↦ by
        dsimp only [rowSrc, j₂]
        split_ifs with hx hlt
        · omega
        · exact hx.symm
        · rfl
      rw [hsame u, hsame w] at hsrc₂
      exact hne hsrc₂
    · have heq₀ : L (rowSrc v₀ u) v₀ = L (rowSrc v₀ w) v₀ := by
        rw [← hM_eq, ← hM_eq, congr_fun hEq v₀]
      exact hsrc_ne hne hpair v₀ ((L.col_bijective v₀).injective heq₀)
  · intro u w
    rw [completeGraphMinus_adj]
    have hadj_iff : (u ≠ w ∧ ∀ (hu : u.1 < 2) (hw : w.1 < 2),
        ¬ (⊤ : SimpleGraph (Fin 2)).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩) ↔
        u ≠ w ∧ ¬ (u.1 < 2 ∧ w.1 < 2) := by
      refine and_congr_right fun hne ↦ ⟨fun h ⟨hu, hw⟩ ↦ ?_, fun h hu hw _ ↦ h ⟨hu, hw⟩⟩
      exact h hu hw (fun hEq ↦ hne (Fin.ext (congrArg (fun x : Fin 2 ↦ x.1) hEq)))
    rw [hadj_iff]
    by_cases hne : u = w
    · subst hne
      exact ⟨fun h ↦ False.elim (h.1 rfl), fun hall ↦ False.elim (hall v₀ rfl)⟩
    · by_cases hpair : u.1 < 2 ∧ w.1 < 2
      · refine ⟨fun h ↦ False.elim (h.2 hpair), fun hall ↦ False.elim (hall v₀ ?_)⟩
        rw [hM_eq, hM_eq]
        congr 1
        have hsrc₀ : ∀ x : Fin n, x.1 < 2 → rowSrc v₀ x = v₀ := fun x hx ↦ by
          apply Fin.ext
          dsimp only [rowSrc, v₀, v₁]
          split_ifs with h1 h2
          · rfl
          · omega
          · have : x.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
            omega
        rw [hsrc₀ u hpair.1, hsrc₀ w hpair.2]
      · refine ⟨fun _ j hEq ↦ ?_, fun _ ↦ ⟨hne, hpair⟩⟩
        rw [hM_eq, hM_eq] at hEq
        exact hsrc_ne hne hpair j ((L.col_bijective j).injective hEq)

/-- For every `n ≥ 4`, `\mathrm{drn}(K_n - K_2) = n`. -/
theorem derangementRepNum_completeGraphMinus_top_two {n : ℕ} (hn : 4 ≤ n) :
    derangementRepNum (completeGraphMinus n (⊤ : SimpleGraph (Fin 2))) = n := by
  let G := completeGraphMinus n (⊤ : SimpleGraph (Fin 2))
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hv₀_val : v₀.1 = 0 := rfl
  have hv₁_val : v₁.1 = 1 := rfl
  let S₁ : Finset (Fin n) := Finset.univ.erase v₁
  let S₂ : Finset (Fin n) := Finset.univ.erase v₀
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁]
  have hC₁ : G.IsNClique (n - 1) S₁ := by
    refine ⟨fun x hx y hy hne ↦ ?_, by simp [S₁]⟩
    have hx₁ : x.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext (h.trans hv₁_val.symm))
    have hy₁ : y.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hy).1 (Fin.ext (h.trans hv₁_val.symm))
    refine ⟨hne, fun hux huy _ ↦ ?_⟩
    exact hne (Fin.ext (by omega))
  have hC₂ : G.IsNClique (n - 1) S₂ := by
    refine ⟨fun x hx y hy hne ↦ ?_, by simp [S₂]⟩
    have hx₀ : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext (h.trans hv₀_val.symm))
    have hy₀ : y.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hy).1 (Fin.ext (h.trans hv₀_val.symm))
    refine ⟨hne, fun hux huy _ ↦ ?_⟩
    exact hne (Fin.ext (by omega))
  have hnot_pred : ¬ IsDerangementRepresentable G (n - 1) :=
    not_isDerangementRepresentable_of_isNClique_erase_eq hv₀₁ hC₁ hC₂
      (Finset.mem_erase.mpr ⟨hv₀₁.symm, Finset.mem_univ v₁⟩)
      Finset.erase_right_comm
  have hcliq_le : n - 1 ≤ derangementRepNum G := by
    have h1 : n - 1 ≤ G.cliqueNum := hC₁.card_eq ▸ hC₁.isClique.card_le_cliqueNum
    exact h1.trans (cliqueNum_le_derangementRepNum G)
  have hub : derangementRepNum G ≤ n :=
    derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementRepresentable_completeGraphMinus_top_two hn)
  have hne_pred : derangementRepNum G ≠ n - 1 := fun heq ↦
    hnot_pred (heq ▸ isDerangementRepresentable_derangementRepNum G)
  change derangementRepNum G = n
  omega

/-- Deleting any single edge `{u, v}` (`u ≠ v`) from the complete graph on a finite vertex type `V`
with `4 ≤ Fintype.card V` yields a graph with derangement representation number `Fintype.card V`. -/
theorem derangementRepNum_deleteEdges_top_singleton {V : Type*} [Fintype V] {u v : V}
    (hne : u ≠ v) (hcard : 4 ≤ Fintype.card V) :
    derangementRepNum ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}) = Fintype.card V := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : Fin 2 ↪ Fin (Fintype.card V) :=
    ⟨fun i ↦ if i.1 = 0 then eV u else eV v, fun i₁ i₂ h ↦ by
      have hi₁ : i₁.1 = 0 ∨ i₁.1 = 1 := by have := i₁.2; omega
      have hi₂ : i₂.1 = 0 ∨ i₂.1 = 1 := by have := i₂.2; omega
      rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2
      · exact Fin.ext (h1.trans h2.symm)
      · simp only [h1, h2, ↓reduceIte, one_ne_zero] at h
        exact False.elim (hne (eV.injective h))
      · simp only [h1, h2, ↓reduceIte, one_ne_zero] at h
        exact False.elim (hne (eV.injective h.symm))
      · exact Fin.ext (h1.trans h2.symm)⟩
  have hf_apply : ∀ k : Fin 2, f k = if k.1 = 0 then eV u else eV v := fun _ ↦ rfl
  let iso : (⊤ : SimpleGraph V).deleteEdges {s(u, v)} ≃g ((⊤ : SimpleGraph (Fin 2)).map f)ᶜ :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} ↦ by
        simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
          Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, SimpleGraph.compl_adj,
          SimpleGraph.map_adj, eV.injective.eq_iff, ne_eq]
        refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
        · rintro ⟨i, j, hij, hai, hbj⟩
          rw [hf_apply] at hai hbj
          have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
          have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
          rcases hi with h1 | h1 <;> rcases hj with h2 | h2
          · exact False.elim (hij (Fin.ext (h1.trans h2.symm)))
          · simp only [h1, h2, ↓reduceIte, one_ne_zero] at hai hbj
            exact Or.inl ⟨eV.injective hai.symm, eV.injective hbj.symm⟩
          · simp only [h1, h2, ↓reduceIte, one_ne_zero] at hai hbj
            exact Or.inr ⟨eV.injective hai.symm, eV.injective hbj.symm⟩
          · exact False.elim (hij (Fin.ext (h1.trans h2.symm)))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨0, 1, by decide, rfl, rfl⟩
          · exact ⟨1, 0, by decide, rfl, rfl⟩ }
  rw [derangementRepNum_congr iso,
    derangementRepNum_compl_map_eq_completeGraphMinus SimpleGraph.Iso.refl f,
    derangementRepNum_completeGraphMinus_top_two hcard]

/-- Any finite simple graph `G` on `4 ≤ Fintype.card V` vertices whose complement has exactly one
edge satisfies `derangementRepNum G = Fintype.card V`. -/
theorem derangementRepNum_eq_card_of_card_edgeFinset_compl_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hq : #Gᶜ.edgeFinset = 1) (hcard : 4 ≤ Fintype.card V) :
    derangementRepNum G = Fintype.card V := by
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hq
  induction e using Sym2.ind with | _ u v =>
  have he_mem : s(u, v) ∈ Gᶜ.edgeFinset := he_eq ▸ Finset.mem_singleton_self _
  have hcadj : Gᶜ.Adj u v := Gᶜ.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he_mem)
  have hG_eq : G = (⊤ : SimpleGraph V).deleteEdges {s(u, v)} := by
    ext a b
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
    constructor
    · intro hab
      refine ⟨hab.ne, fun hsym ↦ ?_⟩
      have hmem' : s(a, b) ∈ Gᶜ.edgeFinset := hsym ▸ he_mem
      exact (Gᶜ.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hmem')).2 hab
    · rintro ⟨hab_ne, hnot_eq⟩
      by_contra hnot_adj
      have hmem' : s(a, b) ∈ Gᶜ.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ⟨hab_ne, hnot_adj⟩
      exact hnot_eq (Finset.mem_singleton.mp (he_eq ▸ hmem'))
  rw [hG_eq]
  exact derangementRepNum_deleteEdges_top_singleton hcadj.ne hcard

/-- Complement-edge upper bound: if `#Gᶜ.edgeFinset ≥ 2`, then
`derangementRepNum G ≤ (Fintype.card V - 1) * #Gᶜ.edgeFinset`. -/
theorem derangementRepNum_le_pred_card_mul_card_edgeFinset_compl
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hq : 2 ≤ #Gᶜ.edgeFinset) :
    derangementRepNum G ≤ (Fintype.card V - 1) * #Gᶜ.edgeFinset := by
  have hs : 2 ≤ Gᶜ.singleEdgeCliqueDecomp.card := by
    rwa [SimpleGraph.card_singleEdgeCliqueDecomp]
  have hle := derangementRepNum_le_of_isEdgeDisjointCliqueDecomp_compl
    (SimpleGraph.isEdgeDisjointCliqueDecomp_singleEdgeCliqueDecomp Gᶜ) hs
  rw [SimpleGraph.card_singleEdgeCliqueDecomp, SimpleGraph.sum_card_singleEdgeCliqueDecomp] at hle
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #Gᶜ.edgeFinset)
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (Gᶜ.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  have harith : #Gᶜ.edgeFinset * (Fintype.card V + 1) - 2 * #Gᶜ.edgeFinset =
      (Fintype.card V - 1) * #Gᶜ.edgeFinset := by
    have hn' : Fintype.card V + 1 = (Fintype.card V - 1) + 2 := by omega
    have hmul : #Gᶜ.edgeFinset * (Fintype.card V + 1) =
        (Fintype.card V - 1) * #Gᶜ.edgeFinset + 2 * #Gᶜ.edgeFinset := by
      rw [hn', mul_add, mul_comm #Gᶜ.edgeFinset, mul_comm #Gᶜ.edgeFinset 2]
    omega
  exact hle.trans_eq harith

end CompleteAndNearlyCompleteBaseline

/-! ### Intersecting permutation families, Deza--Frankl, and edgeless graphs `\overline{K_n}` -/

section IntersectingAndEmptyGraphs

/-- A set of permutations `S : Set (Equiv.Perm α)` is intersecting if every two permutations in
`S` agree on at least one point of `α`. -/
def _root_.Equiv.Perm.IsIntersectingSet {α : Type*} (S : Set (Equiv.Perm α)) : Prop :=
  ∀ g ∈ S, ∀ h ∈ S, ∃ x : α, g x = h x

/-- A set of permutations `S : Set (Equiv.Perm α)` is intersecting if and only if for every
`g, h ∈ S`, the quotient `h⁻¹ * g` is not a derangement on `α`. -/
theorem isIntersectingSet_iff_inv_mul_notMem_derangements {α : Type*}
    {S : Set (Equiv.Perm α)} :
    Equiv.Perm.IsIntersectingSet S ↔ ∀ g ∈ S, ∀ h ∈ S, h⁻¹ * g ∉ derangements α := by
  refine forall₂_congr fun g _ ↦ forall₂_congr fun h _ ↦ ?_
  change (∃ x : α, g x = h x) ↔ ¬ ∀ x : α, (h⁻¹ * g) x ≠ x
  push Not
  refine exists_congr fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simp [hx]
  · simpa using congrArg h hx

/-- **Deza--Frankl bound**: for `1 ≤ n`, every intersecting family
`S : Finset (Equiv.Perm (Fin n))` has cardinality at most `(n - 1).factorial`. -/
theorem card_le_factorial_pred_of_isIntersectingSet {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Equiv.Perm (Fin n))}
    (hS : Equiv.Perm.IsIntersectingSet (S : Set (Equiv.Perm (Fin n)))) :
    S.card ≤ (n - 1).factorial := by
  have : NeZero n := ⟨by omega⟩
  let f : S × Fin n → Equiv.Perm (Fin n) := fun p ↦ Equiv.addLeft p.2 * p.1.1
  have hf : Function.Injective f := by
    rintro ⟨⟨g, hg⟩, a⟩ ⟨⟨h, hh⟩, b⟩ hEq
    obtain ⟨x, hx⟩ := hS g hg h hh
    have hx' : a + g x = b + h x := DFunLike.congr_fun hEq x
    have hab : a = b := add_right_cancel (hx'.trans (by rw [hx]))
    subst hab
    have hgh : g = h := mul_left_cancel hEq
    exact Prod.ext (Subtype.ext hgh) rfl
  have hcard : S.card * n ≤ n.factorial := by
    simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_perm] using
      Fintype.card_le_of_injective f hf
  have hfac : n.factorial = (n - 1).factorial * n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [Nat.factorial_succ, mul_comm]
  rw [hfac] at hcard
  exact Nat.le_of_mul_le_mul_right hcard hn

/-- If `Fintype.card V ≤ k.factorial`, the edgeless graph `(⊥ : SimpleGraph V)` admits a
derangement `(k + 1)`-representation obtained by extending distinct permutations of `Fin k` with a
common fixed point in `Fin (k + 1)`. -/
theorem isDerangementRepresentable_bot_succ_of_card_le_factorial {V : Type*} [Fintype V]
    {k : ℕ} (hle : Fintype.card V ≤ k.factorial) :
    IsDerangementRepresentable (⊥ : SimpleGraph V) (k + 1) := by
  have hcard : Fintype.card V ≤ Fintype.card (Equiv.Perm (Fin k)) := by
    simpa [Fintype.card_perm, Fintype.card_fin] using hle
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
  let liftPerm (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
    { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
      invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
      left_inv := fun x ↦ Fin.cases rfl (fun j ↦ by simp) x
      right_inv := fun x ↦ Fin.cases rfl (fun j ↦ by simp) x }
  have hlift_inj : Function.Injective liftPerm := fun σ τ hEq ↦ by
    ext j
    have hj := DFunLike.congr_fun hEq j.succ
    exact congrArg Fin.val (Fin.succ_injective k hj)
  refine ⟨fun v ↦ liftPerm (φ v), hlift_inj.comp φ.injective, fun v u ↦ ?_⟩
  simp only [SimpleGraph.bot_adj, false_iff, not_forall, not_ne_iff]
  exact ⟨0, rfl⟩

/-- Any derangement `t`-representation (`1 ≤ t`) of the edgeless graph `(⊥ : SimpleGraph V)` forces
`Fintype.card V ≤ (t - 1).factorial`. -/
theorem card_le_factorial_pred_of_isDerangementRepresentable_bot {V : Type*} [Fintype V]
    {t : ℕ} (ht : 1 ≤ t) (h : IsDerangementRepresentable (⊥ : SimpleGraph V) t) :
    Fintype.card V ≤ (t - 1).factorial := by
  classical
  obtain ⟨π, hπ⟩ := h
  let S : Finset (Equiv.Perm (Fin t)) := Finset.univ.image π
  have hS_card : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hπ.injective, Finset.card_univ]
  have hS_int : Equiv.Perm.IsIntersectingSet (S : Set (Equiv.Perm (Fin t))) := by
    rintro g hg g' hg'
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg')
    exact hπ.not_adj_iff.mp (by simp)
  rw [← hS_card]
  exact card_le_factorial_pred_of_isIntersectingSet ht hS_int

/-- Exact derangement representation number of a finite edgeless graph: if `1 ≤ k` and
`(k - 1).factorial < Fintype.card V ≤ k.factorial`, then
`derangementRepNum (⊥ : SimpleGraph V) = k + 1`. -/
theorem derangementRepNum_bot_of_factorial_lt_le {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hlt : (k - 1).factorial < Fintype.card V)
    (hle : Fintype.card V ≤ k.factorial) :
    derangementRepNum (⊥ : SimpleGraph V) = k + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hlt
  rw [derangementRepNum_eq_iff]
  refine ⟨isDerangementRepresentable_bot_succ_of_card_le_factorial hle, ?_⟩
  intro t ht hrep
  have hpos : 0 < Fintype.card V := (Nat.factorial_pos m).trans hlt
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  have ht1 : 1 ≤ t := hrep.one_le_of_nonempty
  have hcard_le := card_le_factorial_pred_of_isDerangementRepresentable_bot ht1 hrep
  have hfac_le : (t - 1).factorial ≤ m.factorial := Nat.factorial_le (by omega)
  omega

/-- For `1 ≤ k` and `(k - 1).factorial < n ≤ k.factorial`, the edgeless graph on `Fin n` satisfies
`derangementRepNum (⊥ : SimpleGraph (Fin n)) = k + 1`. -/
theorem derangementRepNum_emptyGraph_fin {n k : ℕ} (hk : 1 ≤ k)
    (hlt : (k - 1).factorial < n) (hle : n ≤ k.factorial) :
    derangementRepNum (⊥ : SimpleGraph (Fin n)) = k + 1 :=
  derangementRepNum_bot_of_factorial_lt_le hk (by simpa [Fintype.card_fin] using hlt)
    (by simpa [Fintype.card_fin] using hle)

/-- On a singleton vertex type `Fin 1`, the edgeless graph coincides with `⊤` and has derangement
representation number `1`. -/
@[simp]
theorem derangementRepNum_emptyGraph_one :
    derangementRepNum (⊥ : SimpleGraph (Fin 1)) = 1 := by
  have heq : (⊥ : SimpleGraph (Fin 1)) = ⊤ := Subsingleton.elim _ _
  rw [heq, derangementRepNum_top, Nat.card_fin]

end IntersectingAndEmptyGraphs

end Papers.arxiv_2404_13424
