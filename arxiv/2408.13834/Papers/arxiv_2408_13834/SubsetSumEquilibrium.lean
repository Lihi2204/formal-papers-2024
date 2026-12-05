module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13834.SubsetSumGame

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Equilibrium Analysis of the Subset Sum Occupation Game

This module formalizes Lemmas 2.3 and 2.4 and Corollary 2.5 from Section 2 of Chunlei Liu,
*"An NP-hard generalization of Nim"* (`arXiv:2408.13834v1`):

1. **Lemma 2.3 (`truth_subsetSumGame_eq_zero_of_subset_or_superset`,
   `truth_subsetSumGame_eq_one_of_ssubset_or_superset`)**:
   - When there exists a subset $I \subseteq \mathrm{Fin}\, n$ such that
     $|\bigcup_{i \in I} Y_i| = t$, inductive characterization of winning ($\mathrm{Truth}(A) = 1$)
     and losing ($\mathrm{Truth}(A) = 0$) positions along the subset lattice $J \subseteq I$ or
     $I \subseteq J$.
2. **Lemma 2.4 (`truth_subsetSumGame_eq_one_of_no_subsetSum`,
   `truth_subsetSumGame_eq_zero_of_no_subsetSum`) and counterexamples**:
   - When no subset $I \subseteq \mathrm{Fin}\, n$ satisfies $|\bigcup_{i \in I} Y_i| = t$ (with
     $n \ge 1$ and $t_i \ge 1$), inductive characterization of the alternating outcomes
     $\mathrm{Truth}(A) = 1$ (in the first item, where $|A \cap V| = |A \cap W| - 1 = n - |J|$ and
     $J_1 \subseteq J$) and $\mathrm{Truth}(A) = 0$ (in the second item, where
     $|A \cap V| = |A \cap W| = n - |J|$ and $J' \subseteq J$).
   - Counterexamples `lemma_2_4_item1_counterexample` and
     `lemma_2_4_item2_unconstrained_sub_counterexample` certifying the two source discrepancies in
     Lemma 2.4.
3. **Corollary 2.5 (`truth_univ_subsetSumGame_eq_one_of_exists_subsetSum`,
   `truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum`,
   `truth_univ_subsetSumGame_eq_one_iff`)**:
   - $\mathrm{Truth}(X) = 1$ if and only if there is a subset $I \subseteq \mathrm{Fin}\, n$ whose
     numbers sum to $t$, and $\mathrm{Truth}(X) = 0$ otherwise.

## Main declarations

- `Papers.arxiv_2408_13834.truth_subsetSumGame_eq_zero_of_subset_or_superset`
- `Papers.arxiv_2408_13834.truth_subsetSumGame_eq_one_of_ssubset_or_superset`
- `Papers.arxiv_2408_13834.truth_subsetSumGame_eq_one_of_no_subsetSum`
- `Papers.arxiv_2408_13834.truth_subsetSumGame_eq_zero_of_no_subsetSum`
- `Papers.arxiv_2408_13834.lemma_2_4_item1_counterexample`
- `Papers.arxiv_2408_13834.lemma_2_4_item2_unconstrained_sub_counterexample`
- `Papers.arxiv_2408_13834.truth_univ_subsetSumGame_eq_one_of_exists_subsetSum`
- `Papers.arxiv_2408_13834.truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum`
- `Papers.arxiv_2408_13834.truth_univ_subsetSumGame_eq_one_iff`

## Source correspondence

- `main.tex` (`arXiv:2408.13834v1`):
  - Lines 132–235 (Lemma 2.3): `truth_subsetSumGame_eq_zero_of_subset_or_superset`,
    `truth_subsetSumGame_eq_one_of_ssubset_or_superset`.
  - Lines 237–304 (Lemma 2.4): `truth_subsetSumGame_eq_one_of_no_subsetSum`,
    `truth_subsetSumGame_eq_zero_of_no_subsetSum`,
    `lemma_2_4_item1_counterexample`,
    `lemma_2_4_item2_unconstrained_sub_counterexample`.
  - Lines 306–316 (Corollary 2.5): `truth_univ_subsetSumGame_eq_one_of_exists_subsetSum`,
    `truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum`,
    `truth_univ_subsetSumGame_eq_one_iff`.

## Formalization Notes

See `README.md#formalization-notes` for full details on Lemma 2.4 (`arXiv:2408.13834v1`,
lines 237–304):
1. In the first item of Lemma 2.4 (line 247), the printed conclusion $\mathrm{Truth}(A) = 0$ is a
   typographical slip for $\mathrm{Truth}(A) = 1$ (confirmed by line 282 of the proof, which
   applies the first item by induction to deduce $\mathrm{Truth}(A - \sigma) = 1$, and certified by
   `lemma_2_4_item1_counterexample`).
2. In Lemma 2.4 (lines 245–252), the subset $J'$ (or $J_1$) tracking the already-deducted $L$-blocks
   must satisfy $J' \subseteq J$ ($J_1 \subseteq J$), as used in the inductive proof when
   $j_0 \notin J$ is adjoined to $J'$ (certified by
   `lemma_2_4_item2_unconstrained_sub_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2408_13834

open Function Set

/-! ### 1. Lemma 2.3: Winning invariant when a subset summing to $t$ exists -/

section Lemma23

variable {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}

private lemma lemma_2_3_combined {I : Finset (Fin n)}
    (hI : (I.biUnion (yPiece n ts t)).card = t) :
    ∀ k : ℕ,
      (∀ (J : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = k →
        (J ⊂ I ∨ (I ⊆ J ∧ J ⊂ Finset.univ)) →
        (A ∩ vSet n ts t).card = n - J.card →
        (A ∩ wSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J ∩ I, ts j) + n - 1 - J.card →
        (subsetSumGame n ts t).truth A = 1) ∧
      (∀ (J : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = k →
        (J ⊆ I ∨ I ⊆ J) →
        ((A ∩ vSet n ts t).card : ℤ) = ((A ∩ wSet n ts t).card : ℤ) - 1 →
        (A ∩ vSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J ∩ I, ts j) + n - J.card →
        (subsetSumGame n ts t).truth A = 0) := by
  have hIt : ∑ i ∈ I, ts i = t := by
    simpa [card_biUnion_yPiece] using hI
  intro k
  induction k with
  | zero =>
    have hitem2 : ∀ (J : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = 0 →
        (J ⊂ I ∨ (I ⊆ J ∧ J ⊂ Finset.univ)) →
        (A ∩ vSet n ts t).card = n - J.card →
        (A ∩ wSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J ∩ I, ts j) + n - 1 - J.card →
        (subsetSumGame n ts t).truth A = 1 := by
      intro J _ hJ0 hJ_cases _ _ _ _
      have hJ_lt : J.card < n := by
        rcases hJ_cases with hJI | ⟨_, hJu⟩
        · exact lt_of_lt_of_le (Finset.card_lt_card hJI)
            (by simpa using Finset.card_le_univ I)
        · simpa using Finset.card_lt_card hJu
      omega
    refine ⟨hitem2, fun J A hJ0 _ hVW _ _ hL ↦ ?_⟩
    have hJ_le : J.card ≤ n := by simpa using Finset.card_le_univ J
    have hJ_card : J.card = n := by omega
    have hJ_univ : J = Finset.univ :=
      Finset.eq_univ_of_card J (by simpa using hJ_card)
    have hJI_eq : J ∩ I = I := by
      rw [hJ_univ, Finset.univ_inter]
    have hL0 : (A ∩ lSet n ts t).card = 0 := by
      rw [hL, hJI_eq, hIt, Nat.sub_self, Nat.mul_zero, Nat.zero_add, hJ_card, Nat.sub_self]
    have hlt : (A ∩ vSet n ts t).card < (A ∩ wSet n ts t).card := by omega
    rw [OccupationGame.truth_eq_zero_iff, admissible_subsetSumGame_eq_O2_of_lt hlt]
    intro σ hσ
    have hd := destruct_admissible_O2 hσ
    omega
  | succ k ih =>
    have hitem2 : ∀ (J : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = k + 1 →
        (J ⊂ I ∨ (I ⊆ J ∧ J ⊂ Finset.univ)) →
        (A ∩ vSet n ts t).card = n - J.card →
        (A ∩ wSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J ∩ I, ts j) + n - 1 - J.card →
        (subsetSumGame n ts t).truth A = 1 := by
      intro J A hJk hJ_cases hV hW hAY hL
      have hge : (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card := by omega
      rw [OccupationGame.truth_eq_one_iff, admissible_subsetSumGame_eq_O1_of_ge hge]
      rcases hJ_cases with hJI | ⟨hIJ, hJu⟩
      · obtain ⟨j₀, hj₀I, hj₀J⟩ := Finset.exists_of_ssubset hJI
        have hJ_sub : J ⊆ I := hJI.subset
        have hJI_eq : J ∩ I = J := Finset.inter_eq_left.mpr hJ_sub
        have hins_sub : insert j₀ J ⊆ I := Finset.insert_subset_iff.mpr ⟨hj₀I, hJ_sub⟩
        have hins_inter : insert j₀ J ∩ I = insert j₀ J :=
          Finset.inter_eq_left.mpr hins_sub
        have hsum_le : ∑ j ∈ J, ts j + ts j₀ ≤ t := by
          rw [← hIt, add_comm, ← Finset.sum_insert hj₀J]
          exact Finset.sum_le_sum_of_subset hins_sub
        have h1 : 2 * n * ts j₀ ≤ 2 * n * (t - ∑ j ∈ J, ts j) :=
          Nat.mul_le_mul_left (2 * n) (by omega)
        have hL_bound : (if true then 2 * n * ts j₀ else 0) ≤ (A ∩ lSet n ts t).card := by
          simp only [↓reduceIte, hL, hJI_eq]
          omega
        obtain ⟨σ, hσ, hV', hW', hY', hL', _⟩ :=
          exists_admissible_O1 hj₀J (by omega) (by omega) hAY true hL_bound
        refine ⟨σ, hσ, ?_⟩
        have hcard_ins : (insert j₀ J).card = J.card + 1 := Finset.card_insert_of_notMem hj₀J
        refine ih.2 (insert j₀ J) (A \ σ) (by omega) (.inl hins_sub)
          (by omega) (by omega) hY' ?_
        simp only [↓reduceIte] at hL'
        rw [hL', hL, hJI_eq, hins_inter, Finset.sum_insert hj₀J, hcard_ins]
        have hmul : 2 * n * (t - (ts j₀ + ∑ x ∈ J, ts x)) =
            2 * n * (t - ∑ x ∈ J, ts x) - 2 * n * ts j₀ := by
          rw [← Nat.mul_sub_left_distrib]
          congr 1
          omega
        rw [hmul]
        omega
      · obtain ⟨j₀, _, hj₀J⟩ := Finset.exists_of_ssubset hJu
        have hJI_eq : J ∩ I = I := Finset.inter_eq_right.mpr hIJ
        have hins_sup : I ⊆ insert j₀ J := hIJ.trans (Finset.subset_insert j₀ J)
        have hins_inter : insert j₀ J ∩ I = I := Finset.inter_eq_right.mpr hins_sup
        obtain ⟨σ, hσ, hV', hW', hY', hL', _⟩ :=
          exists_admissible_O1 hj₀J (by omega) (by omega) hAY false (by simp)
        refine ⟨σ, hσ, ?_⟩
        have hcard_ins : (insert j₀ J).card = J.card + 1 := Finset.card_insert_of_notMem hj₀J
        refine ih.2 (insert j₀ J) (A \ σ) (by omega) (.inr hins_sup)
          (by omega) (by omega) hY' ?_
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hL'
        rw [hL', hL, hJI_eq, hins_inter, hcard_ins]
        omega
    refine ⟨hitem2, fun J A hJk hJ_cases hVW hV hAY hL ↦ ?_⟩
    have hlt : (A ∩ vSet n ts t).card < (A ∩ wSet n ts t).card := by omega
    rw [OccupationGame.truth_eq_zero_iff, admissible_subsetSumGame_eq_O2_of_lt hlt]
    intro σ hσ
    obtain ⟨_, _, hV', hW', hY', hL', _⟩ := destruct_admissible_O2 hσ
    have hJ_lt : J.card < n := by omega
    have hJ_ssub_univ : J ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun hJu ↦ by
        rw [hJu, Finset.card_univ, Fintype.card_fin] at hJ_lt
        exact Nat.lt_irrefl n hJ_lt
    have hJ_cases' : J ⊂ I ∨ (I ⊆ J ∧ J ⊂ Finset.univ) := by
      rcases hJ_cases with hJI | hIJ
      · by_cases hEq : J = I
        · subst hEq
          exact .inr ⟨Subset.rfl, hJ_ssub_univ⟩
        · exact .inl (Finset.ssubset_iff_subset_ne.mpr ⟨hJI, hEq⟩)
      · exact .inr ⟨hIJ, hJ_ssub_univ⟩
    exact hitem2 J (A \ σ) hJk hJ_cases' (by omega) (by omega) (hY'.trans hAY) (by omega)

/-- **Lemma 2.3 (first item)**: Suppose there is a subset $I \subseteq \mathrm{Fin}\, n$ such that
$\bigcup_{i \in I} Y_i$ has $t$ elements. For any $A \subseteq X$ and
$J \subseteq \mathrm{Fin}\, n$, if $J \subseteq I$ or $I \subseteq J$,
$|A \cap V| = |A \cap W| - 1 = n - |J|$ (which automatically implies $A \in S$),
$A \cap Y = \bigcup_{j \notin J} Y_j$, and
$|A \cap L| = 2n(t - \sum_{j \in J \cap I} t_j) + n - |J|$, then $\mathrm{Truth}(A) = 0$. -/
theorem truth_subsetSumGame_eq_zero_of_subset_or_superset {I J : Finset (Fin n)}
    (hI : (I.biUnion (yPiece n ts t)).card = t)
    {A : Finset (SubsetSumCarrier n ts t)}
    (hJ : J ⊆ I ∨ I ⊆ J)
    (hVW : ((A ∩ vSet n ts t).card : ℤ) = ((A ∩ wSet n ts t).card : ℤ) - 1)
    (hV : (A ∩ vSet n ts t).card = n - J.card)
    (hAY : A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t))
    (hL : (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J ∩ I, ts j) + n - J.card) :
    (subsetSumGame n ts t).truth A = 0 :=
  (lemma_2_3_combined hI (n - J.card)).2 J A rfl hJ hVW hV hAY hL

/-- **Lemma 2.3 (second item)**: Suppose there is a subset $I \subseteq \mathrm{Fin}\, n$ such that
$\bigcup_{i \in I} Y_i$ has $t$ elements. For any $A \subseteq X$ and
$J \subseteq \mathrm{Fin}\, n$, if $J \subsetneq I$ or
$I \subseteq J \subsetneq \mathrm{Finset.univ}$, $|A \cap V| = |A \cap W| = n - |J|$
(which automatically implies $A \in S$), $A \cap Y = \bigcup_{j \notin J} Y_j$, and
$|A \cap L| = 2n(t - \sum_{j \in J \cap I} t_j) + n - 1 - |J|$, then $\mathrm{Truth}(A) = 1$. -/
theorem truth_subsetSumGame_eq_one_of_ssubset_or_superset {I J : Finset (Fin n)}
    (hI : (I.biUnion (yPiece n ts t)).card = t)
    {A : Finset (SubsetSumCarrier n ts t)}
    (hJ : J ⊂ I ∨ (I ⊆ J ∧ J ⊂ Finset.univ))
    (hV : (A ∩ vSet n ts t).card = n - J.card)
    (hW : (A ∩ wSet n ts t).card = n - J.card)
    (hAY : A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t))
    (hL : (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J ∩ I, ts j) + n - 1 - J.card) :
    (subsetSumGame n ts t).truth A = 1 :=
  (lemma_2_3_combined hI (n - J.card)).1 J A rfl hJ hV hW hAY hL

end Lemma23

/-! ### 2. Lemma 2.4: Losing invariant when no subset sums to $t$, plus errata counterexamples -/

section Lemma24

variable {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}

private lemma lemma_2_4_combined (hn : 1 ≤ n) (hts : ∀ i : Fin n, 1 ≤ ts i)
    (hNo : ¬ ∃ I : Finset (Fin n), (I.biUnion (yPiece n ts t)).card = t) :
    ∀ k : ℕ,
      (∀ (J J' : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = k →
        J' ⊆ J →
        (A ∩ vSet n ts t).card = n - J.card →
        (A ∩ wSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J', ts j) + n - 1 - J.card →
        ∑ j ∈ J', ts j < t →
        (subsetSumGame n ts t).truth A = 0) ∧
      (∀ (J J₁ : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = k →
        J₁ ⊆ J →
        ((A ∩ vSet n ts t).card : ℤ) = ((A ∩ wSet n ts t).card : ℤ) - 1 →
        (A ∩ vSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J₁, ts j) + n - J.card →
        ∑ j ∈ J₁, ts j < t →
        (subsetSumGame n ts t).truth A = 1) := by
  have hNo_sum : ∀ I : Finset (Fin n), ∑ i ∈ I, ts i ≠ t := by
    intro I hsum
    apply hNo
    exact ⟨I, by simpa [card_biUnion_yPiece] using hsum⟩
  intro k
  induction k with
  | zero =>
    have hitem2 : ∀ (J J' : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = 0 →
        J' ⊆ J →
        (A ∩ vSet n ts t).card = n - J.card →
        (A ∩ wSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J', ts j) + n - 1 - J.card →
        ∑ j ∈ J', ts j < t →
        (subsetSumGame n ts t).truth A = 0 := by
      intro J _ A hJ0 _ hV hW hAY _ _
      have hge : (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card := by omega
      rw [OccupationGame.truth_eq_zero_iff, admissible_subsetSumGame_eq_O1_of_ge hge]
      intro σ hσ
      have hd := destruct_admissible_O1 hts hAY hσ
      omega
    refine ⟨hitem2, fun J J₁ A hJ0 hJ₁ hVW hV hAY hL hsum_lt ↦ ?_⟩
    have hJ_le : J.card ≤ n := by simpa using Finset.card_le_univ J
    have hlt : (A ∩ vSet n ts t).card < (A ∩ wSet n ts t).card := by omega
    rw [OccupationGame.truth_eq_one_iff, admissible_subsetSumGame_eq_O2_of_lt hlt]
    have hL_pos : 1 ≤ (A ∩ lSet n ts t).card := by
      have h2n : 2 * n * 1 ≤ 2 * n * (t - ∑ j ∈ J₁, ts j) :=
        Nat.mul_le_mul_left (2 * n) (by omega)
      rw [Nat.mul_one] at h2n
      omega
    obtain ⟨σ, hσ, hV', hW', hY', hL', _⟩ := exists_admissible_O2 (by omega) hL_pos
    refine ⟨σ, hσ, ?_⟩
    exact hitem2 J J₁ (A \ σ) hJ0 hJ₁ (by omega) (by omega) (hY'.trans hAY) (by omega) hsum_lt
  | succ k ih =>
    have hitem2 : ∀ (J J' : Finset (Fin n)) (A : Finset (SubsetSumCarrier n ts t)),
        n - J.card = k + 1 →
        J' ⊆ J →
        (A ∩ vSet n ts t).card = n - J.card →
        (A ∩ wSet n ts t).card = n - J.card →
        A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t) →
        (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J', ts j) + n - 1 - J.card →
        ∑ j ∈ J', ts j < t →
        (subsetSumGame n ts t).truth A = 0 := by
      intro J J' A hJk hJ' hV hW hAY hL hsum_lt
      have hge : (A ∩ wSet n ts t).card ≤ (A ∩ vSet n ts t).card := by omega
      rw [OccupationGame.truth_eq_zero_iff, admissible_subsetSumGame_eq_O1_of_ge hge]
      intro σ hσ
      obtain ⟨_, hV', hW', _, j₀, hj₀J, hY', hL_cases⟩ :=
        destruct_admissible_O1 hts hAY hσ
      have hcard_ins : (insert j₀ J).card = J.card + 1 := Finset.card_insert_of_notMem hj₀J
      rcases hL_cases with hL0 | ⟨hL_le, hL2n⟩
      · refine ih.2 (insert j₀ J) J' (A \ σ) (by omega)
          (hJ'.trans (Finset.subset_insert j₀ J)) (by omega) (by omega) hY' ?_ hsum_lt
        rw [hL0, hL, hcard_ins]
        omega
      · have hj₀J' : j₀ ∉ J' := fun h ↦ hj₀J (hJ' h)
        have hrem_lt : n - 1 - J.card < 2 * n := by omega
        have hts_le : ts j₀ ≤ t - ∑ j ∈ J', ts j := by
          rw [hL] at hL_le
          by_contra hgt
          push Not at hgt
          have h1 : 2 * n * ((t - ∑ j ∈ J', ts j) + 1) ≤ 2 * n * ts j₀ :=
            Nat.mul_le_mul_left (2 * n) hgt
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega
        have h2n_le : 2 * n * ts j₀ ≤ 2 * n * (t - ∑ j ∈ J', ts j) :=
          Nat.mul_le_mul_left (2 * n) hts_le
        have hsum_ins_le : ∑ j ∈ insert j₀ J', ts j ≤ t := by
          rw [Finset.sum_insert hj₀J']
          omega
        have hsum_ins_ne : ∑ j ∈ insert j₀ J', ts j ≠ t := hNo_sum (insert j₀ J')
        have hsum_ins_lt : ∑ j ∈ insert j₀ J', ts j < t :=
          lt_of_le_of_ne hsum_ins_le hsum_ins_ne
        refine ih.2 (insert j₀ J) (insert j₀ J') (A \ σ) (by omega)
          (Finset.insert_subset_insert j₀ hJ') (by omega) (by omega) hY' ?_ hsum_ins_lt
        rw [hL2n, hL, Finset.sum_insert hj₀J', hcard_ins]
        have hmul : 2 * n * (t - (ts j₀ + ∑ x ∈ J', ts x)) =
            2 * n * (t - ∑ x ∈ J', ts x) - 2 * n * ts j₀ := by
          rw [← Nat.mul_sub_left_distrib]
          congr 1
          omega
        rw [hmul]
        omega
    refine ⟨hitem2, fun J J₁ A hJk hJ₁ hVW hV hAY hL hsum_lt ↦ ?_⟩
    have hlt : (A ∩ vSet n ts t).card < (A ∩ wSet n ts t).card := by omega
    rw [OccupationGame.truth_eq_one_iff, admissible_subsetSumGame_eq_O2_of_lt hlt]
    have hL_pos : 1 ≤ (A ∩ lSet n ts t).card := by
      have h2n : 2 * n * 1 ≤ 2 * n * (t - ∑ j ∈ J₁, ts j) :=
        Nat.mul_le_mul_left (2 * n) (by omega)
      rw [Nat.mul_one] at h2n
      omega
    obtain ⟨σ, hσ, hV', hW', hY', hL', _⟩ := exists_admissible_O2 (by omega) hL_pos
    refine ⟨σ, hσ, ?_⟩
    exact hitem2 J J₁ (A \ σ) hJk hJ₁ (by omega) (by omega) (hY'.trans hAY) (by omega) hsum_lt

/-- **Lemma 2.4 (first item, repaired)**: Suppose $n \ge 1$, $t_i \ge 1$ for all $i$, and there is
no subset $I \subseteq \mathrm{Fin}\, n$ such that $\bigcup_{i \in I} Y_i$ has $t$ elements. For any
$A \subseteq X$ and $J_1 \subseteq J \subseteq \mathrm{Fin}\, n$, if
$|A \cap V| = |A \cap W| - 1 = n - |J|$ (which automatically implies $A \in S$),
$A \cap Y = \bigcup_{j \notin J} Y_j$, $|A \cap L| = 2n(t - \sum_{j \in J_1} t_j) + n - |J|$, and
$\sum_{j \in J_1} t_j < t$, then $\mathrm{Truth}(A) = 1$ (matching the value
$\mathrm{Truth}(A - \sigma) = 1$ used on line 282 of the source proof). -/
theorem truth_subsetSumGame_eq_one_of_no_subsetSum (hn : 1 ≤ n) (hts : ∀ i : Fin n, 1 ≤ ts i)
    (hNo : ¬ ∃ I : Finset (Fin n), (I.biUnion (yPiece n ts t)).card = t)
    {J J₁ : Finset (Fin n)} {A : Finset (SubsetSumCarrier n ts t)}
    (hJ₁ : J₁ ⊆ J)
    (hVW : ((A ∩ vSet n ts t).card : ℤ) = ((A ∩ wSet n ts t).card : ℤ) - 1)
    (hV : (A ∩ vSet n ts t).card = n - J.card)
    (hAY : A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t))
    (hL : (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J₁, ts j) + n - J.card)
    (hsum : ∑ j ∈ J₁, ts j < t) :
    (subsetSumGame n ts t).truth A = 1 :=
  (lemma_2_4_combined hn hts hNo (n - J.card)).2 J J₁ A rfl hJ₁ hVW hV hAY hL hsum

/-- **Lemma 2.4 (second item)**: Suppose $n \ge 1$, $t_i \ge 1$ for all $i$, and there is no subset
$I \subseteq \mathrm{Fin}\, n$ such that $\bigcup_{i \in I} Y_i$ has $t$ elements. For any
$A \subseteq X$ and $J' \subseteq J \subseteq \mathrm{Fin}\, n$, if
$|A \cap V| = |A \cap W| = n - |J|$ (which automatically implies $A \in S$),
$A \cap Y = \bigcup_{j \notin J} Y_j$, $|A \cap L| = 2n(t - \sum_{j \in J'} t_j) + n - 1 - |J|$, and
$\sum_{j \in J'} t_j < t$, then $\mathrm{Truth}(A) = 0$. -/
theorem truth_subsetSumGame_eq_zero_of_no_subsetSum (hn : 1 ≤ n) (hts : ∀ i : Fin n, 1 ≤ ts i)
    (hNo : ¬ ∃ I : Finset (Fin n), (I.biUnion (yPiece n ts t)).card = t)
    {J J' : Finset (Fin n)} {A : Finset (SubsetSumCarrier n ts t)}
    (hJ' : J' ⊆ J)
    (hV : (A ∩ vSet n ts t).card = n - J.card)
    (hW : (A ∩ wSet n ts t).card = n - J.card)
    (hAY : A ∩ ySet n ts t = Jᶜ.biUnion (yPiece n ts t))
    (hL : (A ∩ lSet n ts t).card = 2 * n * (t - ∑ j ∈ J', ts j) + n - 1 - J.card)
    (hsum : ∑ j ∈ J', ts j < t) :
    (subsetSumGame n ts t).truth A = 0 :=
  (lemma_2_4_combined hn hts hNo (n - J.card)).1 J J' A rfl hJ' hV hW hAY hL hsum

/-- **Errata Counterexample for Lemma 2.4 Item 1 (`arXiv:2408.13834v1`, line 247)**:
Take $n = 1$, $t_1 = 2$, $t = 1$ (so no subset of $\{2\}$ sums to $1$), $J = \{0\}$,
$J_1 = \emptyset \subseteq J$, and $A = W \cup L \in S$. Then $A$ satisfies every hypothesis of
Lemma 2.4 Item 1 ($|A \cap V| = |A \cap W| - 1 = 1 - |J| = 0$,
$A \cap Y = \emptyset = \bigcup_{j \notin J} Y_j$, $|A \cap L| = 2 = 2(1)(1 - 0) + 1 - 1$, and
$\sum_{j \in J_1} t_j = 0 < 1$), yet $\mathrm{Truth}(A) = 1 \ne 0$. -/
theorem lemma_2_4_item1_counterexample :
    let ts : Fin 1 → ℕ := fun _ ↦ 2
    let A : Finset (SubsetSumCarrier 1 ts 1) := wSet 1 ts 1 ∪ lSet 1 ts 1
    let J : Finset (Fin 1) := Finset.univ
    let J₁ : Finset (Fin 1) := ∅
    (¬ ∃ I : Finset (Fin 1), (I.biUnion (yPiece 1 ts 1)).card = 1) ∧
      A ∈ subsetSumStates 1 ts 1 ∧
      J₁ ⊆ J ∧
      ((A ∩ vSet 1 ts 1).card : ℤ) = ((A ∩ wSet 1 ts 1).card : ℤ) - 1 ∧
      (A ∩ vSet 1 ts 1).card = 1 - J.card ∧
      A ∩ ySet 1 ts 1 = Jᶜ.biUnion (yPiece 1 ts 1) ∧
      (A ∩ lSet 1 ts 1).card = 2 * 1 * (1 - ∑ j ∈ J₁, ts j) + 1 - J.card ∧
      ∑ j ∈ J₁, ts j < 1 ∧
      (subsetSumGame 1 ts 1).truth A = 1 ∧
      (subsetSumGame 1 ts 1).truth A ≠ 0 := by
  dsimp only
  let ts : Fin 1 → ℕ := fun _ ↦ 2
  let A : Finset (SubsetSumCarrier 1 ts 1) := wSet 1 ts 1 ∪ lSet 1 ts 1
  let J : Finset (Fin 1) := Finset.univ
  let J₁ : Finset (Fin 1) := ∅
  have hNo : ¬ ∃ I : Finset (Fin 1), (I.biUnion (yPiece 1 ts 1)).card = 1 := by
    rintro ⟨I, hI⟩
    rw [card_biUnion_yPiece] at hI
    have hcases : I = ∅ ∨ I = {0} := by
      by_cases h0 : (0 : Fin 1) ∈ I
      · exact .inr (Finset.ext fun x ↦ by fin_cases x; simp [h0])
      · exact .inl (Finset.eq_empty_of_forall_notMem fun x hx ↦ h0 (by fin_cases x; exact hx))
    rcases hcases with rfl | rfl <;> simp [ts] at hI
  have hAV : A ∩ vSet 1 ts 1 = ∅ := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_vSet_wSet 1 ts 1).symm,
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_vSet_lSet 1 ts 1).symm,
      Finset.union_empty]
  have hAW : A ∩ wSet 1 ts 1 = wSet 1 ts 1 := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right, Finset.inter_self,
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_wSet_lSet 1 ts 1).symm,
      Finset.union_empty]
  have hAY : A ∩ ySet 1 ts 1 = ∅ := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_wSet_ySet 1 ts 1),
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_lSet_ySet 1 ts 1),
      Finset.union_empty]
  have hAL : A ∩ lSet 1 ts 1 = lSet 1 ts 1 := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right, Finset.inter_self,
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_wSet_lSet 1 ts 1),
      Finset.empty_union]
  have hAS : A ∈ subsetSumStates 1 ts 1 := by
    rw [mem_subsetSumStates_iff, hAV, hAW, card_wSet, Finset.card_empty]
    omega
  have hVW_goal : ((A ∩ vSet 1 ts 1).card : ℤ) = ((A ∩ wSet 1 ts 1).card : ℤ) - 1 := by
    rw [hAV, hAW, card_wSet, Finset.card_empty]
    rfl
  have hV_goal : (A ∩ vSet 1 ts 1).card = 1 - J.card := by
    rw [hAV]; rfl
  have hJc : Jᶜ = (∅ : Finset (Fin 1)) := Finset.compl_univ
  have hAY_goal : A ∩ ySet 1 ts 1 = Jᶜ.biUnion (yPiece 1 ts 1) := by
    rw [hAY, hJc, Finset.biUnion_empty]
  have hL_goal : (A ∩ lSet 1 ts 1).card = 2 * 1 * (1 - ∑ j ∈ J₁, ts j) + 1 - J.card := by
    rw [hAL, card_lSet]; rfl
  have hTruth1 : (subsetSumGame 1 ts 1).truth A = 1 :=
    truth_subsetSumGame_eq_one_of_no_subsetSum (J := J) (J₁ := J₁) (by decide) (fun _ ↦ by decide)
      hNo (Finset.empty_subset _) hVW_goal hV_goal hAY_goal hL_goal (by decide)
  exact ⟨hNo, hAS, Finset.empty_subset _, hVW_goal, hV_goal, hAY_goal, hL_goal, by decide,
    hTruth1, by rw [hTruth1]; decide⟩

/-- **Errata Counterexample for Unconstrained $J'$ in Lemma 2.4 Item 2 (`arXiv:2408.13834v1`,
lines 249–251)**:
Take $n = 2$, $t_1 = 1$, $t_2 = 3$, $t = 2$ (no subset of $\{1, 3\}$ sums to $2$). Let
$J = \{1\}$ (the second index) and $J' = \{0\} \not\subseteq J$ (the first index), and let $A \in S$
have $|A \cap V| = |A \cap W| = 2 - |J| = 1$, $A \cap Y = Y_0 = \bigcup_{j \notin J} Y_j$, and
$|A \cap L| = 4 = 2(2)(2 - t_0) + 2 - 1 - |J|$ with $\sum_{j \in J'} t_j = 1 < 2$. Because
$0 \notin J$ is still unplayed while $0 \in J'$ was already deducted from $|A \cap L|$, Player 1 can
play $j_0 = 0 \notin J$ and remove $2n t_0 = 4$ elements from $L$, leaving $|(A \setminus \sigma)
\cap L| = 0$ with $|(A \setminus \sigma) \cap W| = 1 > 0 = |(A \setminus \sigma) \cap V|$ so that
Player 2 has no legal move in $O_2$; hence $\mathrm{Truth}(A) = 1 \ne 0$. -/
theorem lemma_2_4_item2_unconstrained_sub_counterexample :
    let ts : Fin 2 → ℕ := ![1, 3]
    let V₁ : Finset (SubsetSumCarrier 2 ts 2) := {vEmb 2 ts 2 0}
    let W₁ : Finset (SubsetSumCarrier 2 ts 2) := {wEmb 2 ts 2 0}
    let L₄ : Finset (SubsetSumCarrier 2 ts 2) :=
      (Finset.univ.filter (fun l : Fin 9 ↦ l.1 < 4)).map (lEmb 2 ts 2)
    let A : Finset (SubsetSumCarrier 2 ts 2) := V₁ ∪ W₁ ∪ L₄ ∪ yPiece 2 ts 2 0
    let J : Finset (Fin 2) := {1}
    let J' : Finset (Fin 2) := {0}
    (¬ ∃ I : Finset (Fin 2), (I.biUnion (yPiece 2 ts 2)).card = 2) ∧
      A ∈ subsetSumStates 2 ts 2 ∧
      ¬ (J' ⊆ J) ∧
      (A ∩ vSet 2 ts 2).card = 2 - J.card ∧
      (A ∩ wSet 2 ts 2).card = 2 - J.card ∧
      A ∩ ySet 2 ts 2 = Jᶜ.biUnion (yPiece 2 ts 2) ∧
      (A ∩ lSet 2 ts 2).card = 2 * 2 * (2 - ∑ j ∈ J', ts j) + 2 - 1 - J.card ∧
      ∑ j ∈ J', ts j < 2 ∧
      (subsetSumGame 2 ts 2).truth A = 1 := by
  dsimp only
  let ts : Fin 2 → ℕ := ![1, 3]
  let V₁ : Finset (SubsetSumCarrier 2 ts 2) := {vEmb 2 ts 2 0}
  let W₁ : Finset (SubsetSumCarrier 2 ts 2) := {wEmb 2 ts 2 0}
  let L₄ : Finset (SubsetSumCarrier 2 ts 2) :=
    (Finset.univ.filter (fun l : Fin 9 ↦ l.1 < 4)).map (lEmb 2 ts 2)
  let A : Finset (SubsetSumCarrier 2 ts 2) := V₁ ∪ W₁ ∪ L₄ ∪ yPiece 2 ts 2 0
  let J : Finset (Fin 2) := {1}
  let J' : Finset (Fin 2) := {0}
  have hNo : ¬ ∃ I : Finset (Fin 2), (I.biUnion (yPiece 2 ts 2)).card = 2 := by
    rintro ⟨I, hI⟩
    rw [card_biUnion_yPiece] at hI
    revert I
    decide
  have hV₁V : V₁ ⊆ vSet 2 ts 2 :=
    Finset.singleton_subset_iff.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ 0))
  have hW₁W : W₁ ⊆ wSet 2 ts 2 :=
    Finset.singleton_subset_iff.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ 0))
  have hL₄L : L₄ ⊆ lSet 2 ts 2 :=
    Finset.map_subset_map.mpr (Finset.filter_subset _ _)
  have hY₀Y : yPiece 2 ts 2 0 ⊆ ySet 2 ts 2 := yPiece_subset_ySet 2 ts 2 0
  have hAV : A ∩ vSet 2 ts 2 = V₁ := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hV₁V,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hW₁W (disjoint_vSet_wSet 2 ts 2).symm),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hL₄L (disjoint_vSet_lSet 2 ts 2).symm),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hY₀Y (disjoint_vSet_ySet 2 ts 2).symm),
      Finset.union_empty, Finset.union_empty, Finset.union_empty]
  have hAW : A ∩ wSet 2 ts 2 = W₁ := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hW₁W,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hV₁V (disjoint_vSet_wSet 2 ts 2)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hL₄L (disjoint_wSet_lSet 2 ts 2).symm),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hY₀Y (disjoint_wSet_ySet 2 ts 2).symm),
      Finset.empty_union, Finset.union_empty, Finset.union_empty]
  have hAL : A ∩ lSet 2 ts 2 = L₄ := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hL₄L,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hV₁V (disjoint_vSet_lSet 2 ts 2)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hW₁W (disjoint_wSet_lSet 2 ts 2)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hY₀Y (disjoint_lSet_ySet 2 ts 2).symm),
      Finset.empty_union, Finset.empty_union, Finset.union_empty]
  have hJc : Jᶜ = ({0} : Finset (Fin 2)) := by decide
  have hAY : A ∩ ySet 2 ts 2 = Jᶜ.biUnion (yPiece 2 ts 2) := by
    dsimp only [A]
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY₀Y,
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hV₁V (disjoint_vSet_ySet 2 ts 2)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hW₁W (disjoint_wSet_ySet 2 ts 2)),
      Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hL₄L (disjoint_lSet_ySet 2 ts 2)),
      Finset.union_empty, Finset.union_empty, Finset.empty_union, hJc, Finset.singleton_biUnion]
  have hcardL₄ : L₄.card = 4 := by decide
  have hcardV₁ : V₁.card = 1 := Finset.card_singleton _
  have hcardW₁ : W₁.card = 1 := Finset.card_singleton _
  have hAS : A ∈ subsetSumStates 2 ts 2 := by
    rw [mem_subsetSumStates_iff, hAV, hAW, hcardV₁, hcardW₁]
    omega
  have hTruth1 : (subsetSumGame 2 ts 2).truth A = 1 := by
    rw [OccupationGame.truth_eq_one_iff,
      admissible_subsetSumGame_eq_O1_of_ge (by rw [hAV, hcardV₁, hAW, hcardW₁])]
    have hj₀ : (0 : Fin 2) ∉ J := by decide
    obtain ⟨σ, hσ, hV', hW', _, hL', _⟩ :=
      exists_admissible_O1 (j₀ := 0) hj₀ (by rw [hAV, hcardV₁])
        (by rw [hAV, hcardV₁, hAW, hcardW₁]) hAY true (by rw [hAL, hcardL₄]; decide)
    refine ⟨σ, hσ, ?_⟩
    have hlt' : ((A \ σ) ∩ vSet 2 ts 2).card < ((A \ σ) ∩ wSet 2 ts 2).card := by
      rw [hV', hW', hAV, hAW, hcardV₁, hcardW₁]
      decide
    rw [OccupationGame.truth_eq_zero_iff, admissible_subsetSumGame_eq_O2_of_lt hlt']
    intro τ hτ
    have hd := destruct_admissible_O2 hτ
    have hL'_zero : ((A \ σ) ∩ lSet 2 ts 2).card = 0 := by
      rw [hL', hAL, hcardL₄]
      rfl
    omega
  exact ⟨hNo, hAS, by decide, by rw [hAV, hcardV₁]; rfl, by rw [hAW, hcardW₁]; rfl, hAY,
    by rw [hAL, hcardL₄]; rfl, by decide, hTruth1⟩

end Lemma24

/-! ### 3. Corollary 2.5: Equilibrium value of the initial position $X$ -/

section Corollary25

variable {n : ℕ} {ts : Fin n → ℕ} {t : ℕ}

private lemma univ_inter_ySet_eq_compl_empty_biUnion :
    (Finset.univ : Finset (SubsetSumCarrier n ts t)) ∩ ySet n ts t =
      (∅ : Finset (Fin n))ᶜ.biUnion (yPiece n ts t) := by
  rw [Finset.univ_inter, Finset.compl_empty]
  rfl

/-- **Corollary 2.5 (first item)**: For $n \ge 1$, if there is a subset
$I \subseteq \mathrm{Fin}\, n$ whose corresponding numbers sum to $t$ ($\sum_{i \in I} t_i = t$),
then $\mathrm{Truth}(X) = 1$ in `subsetSumGame n ts t`. -/
theorem truth_univ_subsetSumGame_eq_one_of_exists_subsetSum (hn : 1 ≤ n)
    (hEx : ∃ I : Finset (Fin n), ∑ i ∈ I, ts i = t) :
    (subsetSumGame n ts t).truth Finset.univ = 1 := by
  rcases hEx with ⟨I, hIt⟩
  have hI : (I.biUnion (yPiece n ts t)).card = t := by
    rw [card_biUnion_yPiece, hIt]
  have h0_cases : (∅ : Finset (Fin n)) ⊂ I ∨
      (I ⊆ ∅ ∧ (∅ : Finset (Fin n)) ⊂ Finset.univ) := by
    by_cases hIE : I = ∅
    · subst hIE
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.card_pos.mp (by simp; omega)
      exact .inr ⟨Subset.rfl, Finset.empty_ssubset.mpr hne⟩
    · exact .inl (Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hIE))
  refine truth_subsetSumGame_eq_one_of_ssubset_or_superset hI h0_cases
    (by simp) (by simp) univ_inter_ySet_eq_compl_empty_biUnion ?_
  simp

/-- **Corollary 2.5 (second item)**: For $n \ge 1$ and $t_i \ge 1$, if there is no subset
$I \subseteq \mathrm{Fin}\, n$ whose corresponding numbers sum to $t$, then
$\mathrm{Truth}(X) = 0$ in `subsetSumGame n ts t`. -/
theorem truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum (hn : 1 ≤ n)
    (hts : ∀ i : Fin n, 1 ≤ ts i)
    (hNo : ¬ ∃ I : Finset (Fin n), ∑ i ∈ I, ts i = t) :
    (subsetSumGame n ts t).truth Finset.univ = 0 := by
  have hNo' : ¬ ∃ I : Finset (Fin n), (I.biUnion (yPiece n ts t)).card = t := by
    rintro ⟨I, hI⟩
    rw [card_biUnion_yPiece] at hI
    exact hNo ⟨I, hI⟩
  have ht_pos : 0 < t := by
    by_contra ht0
    obtain rfl : t = 0 := by omega
    exact hNo ⟨∅, Finset.sum_empty⟩
  refine truth_subsetSumGame_eq_zero_of_no_subsetSum hn hts hNo'
    (J := ∅) (J' := ∅) (Subset.rfl)
    (by simp) (by simp) univ_inter_ySet_eq_compl_empty_biUnion ?_
    (by simpa using ht_pos)
  simp

/-- **Corollary 2.5 (equivalence form)**: For $n \ge 1$ and $t_i \ge 1$,
$\mathrm{Truth}(X) = 1$ in `subsetSumGame n ts t` if and only if there exists a subset
$I \subseteq \mathrm{Fin}\, n$ such that $\sum_{i \in I} t_i = t$. -/
theorem truth_univ_subsetSumGame_eq_one_iff (hn : 1 ≤ n) (hts : ∀ i : Fin n, 1 ≤ ts i) :
    (subsetSumGame n ts t).truth Finset.univ = 1 ↔
      ∃ I : Finset (Fin n), ∑ i ∈ I, ts i = t := by
  constructor
  · intro h1
    by_contra hNo
    have h0 := truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum hn hts hNo
    omega
  · exact truth_univ_subsetSumGame_eq_one_of_exists_subsetSum hn

end Corollary25

end Papers.arxiv_2408_13834
