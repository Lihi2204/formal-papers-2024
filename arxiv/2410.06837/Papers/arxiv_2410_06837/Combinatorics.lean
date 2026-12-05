module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Inenaga, "Faster and Simpler
   Online Computation of String Net Frequency", arXiv:2410.06837,
   https://arxiv.org/abs/2410.06837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06837.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Properties of String Net Frequency and Weiner Links

This module formalizes the combinatorial results from Sections 2.2, 2.4, and 3.1 of
Shunsuke Inenaga, *"Faster and Simpler Online Computation of String Net Frequency"*
(`arXiv:2410.06837`), including a self-contained proof of Blumer et al.'s `3n - 4` upper bound
on hard and soft Weiner links under standard Lean axioms.

## Main results

* `isMaximalRepeat_of_netFreq_pos` (`lem:NF_MR`, `main.tex:313-315`): `φ_S(w) ≥ 1 → w ∈ M(S)`.
* `card_internalBranchingNodes_le`, `card_suffixTreeNodes_le`, `card_maximalRepeats_le`,
  `card_posNetFreq_le` (`main.tex:337-338, 458-459`): `|M(S)| ≤ n - 1`, `|NF^+(S)| ≤ n - 1`,
  and `|V(STree(S))| ≤ 2n - 1`.
* `card_weinerLinks_le` (`lem:DAWG_linear`, Blumer et al. 1985, `main.tex:492-495`): for `n > 2`,
  the total number of hard and soft Weiner links in `STree(S)` is at most `3n - 4`.
* `unique_right_of_mem_netOccPairs`, `unique_left_of_mem_netOccPairs` (`lem:unique_pair`,
  `main.tex:527-534`): uniqueness of pairing characters in `Φ_S(w)`.
* `netFreq_le_min_card_ext` (`coro:NF_upperbound`, `main.tex:550-555`):
  `φ_S(w) ≤ min(|Σ^L_w|, |Σ^R_w|)`.
* `sum_netFreq_le_length_sub_one`, `sum_netFreq_le` (`lem:total_NF_upperbound`,
  `main.tex:560-563`): `∑_{w ∈ Substr(S)} φ_S(w) ≤ n - 1 ≤ 2n - 2`.
* `unique_repeat_with_sentinel_right` (`main.tex:500-515`): at most one repeat `w` and left
  character `α` can satisfy `(α, $) ∈ Φ_S(w)`.
* `example1_posNetFreq`, `example1_cons_posNetFreq` (`main.tex:398-427`): verified computation
  of Example 1.
-/

public section

namespace Papers.arxiv_2410_06837

universe u

section GeneralCombinatorics

variable {α : Type u} [DecidableEq α]

/-! ### Lemma 1 (`lem:NF_MR`): positive net frequency implies maximal repeat -/

/-- **Lemma 1 (`lem:NF_MR`, `main.tex:313-315`)**: if `φ_S(w) ≥ 1`, then `w ∈ M(S)`. -/
theorem isMaximalRepeat_of_netFreq_pos {S w : List α} (h : 1 ≤ netFreq S w) :
    IsMaximalRepeat S w := by
  have hne : (netOccPairs S w).Nonempty := Finset.card_pos.mp (by rwa [← netFreq_eq_card])
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  obtain ⟨hrep, _, ha, hb⟩ := mem_netOccPairs_iff.mp hab
  rw [isMaximalRepeat_iff, isLeftMaximal_iff, isRightMaximal_iff]
  refine ⟨⟨hrep, ?_⟩, ⟨hrep, ?_⟩⟩
  · -- Left-maximality
    by_cases hpre : w <+: S
    · exact Or.inl hpre
    · right
      -- Two distinct occurrences of `w` in `S`, neither at index `0`
      have hcard : 2 ≤ (occPositions S w).card := by rw [← occ_eq_card]; exact isRepeat_iff.mp hrep
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (occPositions S w).card)
      rw [mem_occPositions_iff] at hi hj
      have hi0 : 0 < i := by
        by_contra h0
        have hiEq : i = 0 := by omega
        exact hpre (by simpa [hiEq] using hi.2)
      have hj0 : 0 < j := by
        by_contra h0
        have hjEq : j = 0 := by omega
        exact hpre (by simpa [hjEq] using hj.2)
      have hci : S[i - 1]'(by omega) :: w <+: S.drop (i - 1) := by
        have hdrop : S.drop (i - 1) = S[i - 1]'(by omega) :: S.drop i := by
          have := List.drop_eq_getElem_cons (l := S) (i := i - 1) (by omega)
          simpa [Nat.sub_add_cancel hi0] using this
        rw [hdrop, List.cons_prefix_cons]
        exact ⟨rfl, hi.2⟩
      have hcj : S[j - 1]'(by omega) :: w <+: S.drop (j - 1) := by
        have hdrop : S.drop (j - 1) = S[j - 1]'(by omega) :: S.drop j := by
          have := List.drop_eq_getElem_cons (l := S) (i := j - 1) (by omega)
          simpa [Nat.sub_add_cancel hj0] using this
        rw [hdrop, List.cons_prefix_cons]
        exact ⟨rfl, hj.2⟩
      have hmi : S[i - 1]'(by omega) ∈ leftExt S w :=
        mem_leftExt_iff.mpr (occ_pos_iff.mpr ⟨i - 1, by omega, hci⟩)
      have hmj : S[j - 1]'(by omega) ∈ leftExt S w :=
        mem_leftExt_iff.mpr (occ_pos_iff.mpr ⟨j - 1, by omega, hcj⟩)
      have haMem : a ∈ leftExt S w := mem_leftExt_iff.mpr (by omega)
      by_cases hia : S[i - 1]'(by omega) = a
      · have hja : S[j - 1]'(by omega) ≠ a := by
          intro hja
          have heq := eq_of_occ_eq_one ha (by omega) (hia ▸ hci) (by omega) (hja ▸ hcj)
          omega
        have hsub : ({S[j - 1]'(by omega), a} : Finset α) ⊆ leftExt S w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.card_pair hja]; exact Finset.card_le_card hsub
      · have hsub : ({S[i - 1]'(by omega), a} : Finset α) ⊆ leftExt S w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.card_pair hia]; exact Finset.card_le_card hsub
  · -- Right-maximality
    by_cases hsuf : w <:+ S
    · exact Or.inl hsuf
    · right
      have hcard : 2 ≤ (occPositions S w).card := by rw [← occ_eq_card]; exact isRepeat_iff.mp hrep
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (occPositions S w).card)
      rw [mem_occPositions_iff] at hi hj
      obtain ⟨ti, hti⟩ := hi.2
      obtain ⟨tj, htj⟩ := hj.2
      have hti_ne : ti ≠ [] := by
        intro h0; subst h0; rw [List.append_nil] at hti
        exact hsuf (hti ▸ List.drop_suffix i S)
      have htj_ne : tj ≠ [] := by
        intro h0; subst h0; rw [List.append_nil] at htj
        exact hsuf (htj ▸ List.drop_suffix j S)
      obtain ⟨bi, ti', rfl⟩ := List.exists_cons_of_ne_nil hti_ne
      obtain ⟨bj, tj', rfl⟩ := List.exists_cons_of_ne_nil htj_ne
      have hbi_pre : w ++ [bi] <+: S.drop i :=
        ⟨ti', by rw [List.append_assoc, List.singleton_append]; exact hti⟩
      have hbj_pre : w ++ [bj] <+: S.drop j :=
        ⟨tj', by rw [List.append_assoc, List.singleton_append]; exact htj⟩
      have hmi : bi ∈ rightExt S w := mem_rightExt_iff.mpr (occ_pos_iff.mpr ⟨i, hi.1, hbi_pre⟩)
      have hmj : bj ∈ rightExt S w := mem_rightExt_iff.mpr (occ_pos_iff.mpr ⟨j, hj.1, hbj_pre⟩)
      have hbMem : b ∈ rightExt S w := mem_rightExt_iff.mpr (by omega)
      by_cases hib : bi = b
      · have hjb : bj ≠ b := by
          intro hjb
          have heq := eq_of_occ_eq_one hb hi.1 (hib ▸ hbi_pre) hj.1 (hjb ▸ hbj_pre)
          exact hij heq
        have hsub : ({bj, b} : Finset α) ⊆ rightExt S w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.card_pair hjb]; exact Finset.card_le_card hsub
      · have hsub : ({bi, b} : Finset α) ⊆ rightExt S w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.card_pair hib]; exact Finset.card_le_card hsub

/-- Simplified membership in `posNetFreq S` using Lemma 1 (`main.tex:335-336`). -/
theorem mem_posNetFreq_iff_netFreq_pos {S w : List α} {k : ℕ} :
    (w, k) ∈ posNetFreq S ↔ 1 ≤ netFreq S w ∧ k = netFreq S w := by
  rw [mem_posNetFreq_iff]
  exact ⟨fun h => h.2, fun h => ⟨isMaximalRepeat_of_netFreq_pos h.1, h⟩⟩

/-! ### Lemma 3 (`lem:unique_pair`), Corollary 1 (`coro:NF_upperbound`), Lemma 4 -/

/-- **Lemma 3a (`lem:unique_pair`, `main.tex:527-531`)**: for a fixed left character `α`, at most
one right character `β` can pair with `α` in `Φ_S(w)`. -/
theorem unique_right_of_mem_netOccPairs {S w : List α} {a b b' : α}
    (h : (a, b) ∈ netOccPairs S w) (hne : b' ≠ b) : (a, b') ∉ netOccPairs S w := by
  intro h'
  obtain ⟨_, hab, ha, _⟩ := mem_netOccPairs_iff.mp h
  obtain ⟨_, hab', _, _⟩ := mem_netOccPairs_iff.mp h'
  obtain ⟨i, hi, hprei⟩ := occ_pos_iff.mp (by omega : 0 < occ S (a :: w ++ [b]))
  obtain ⟨j, hj, hprej⟩ := occ_pos_iff.mp (by omega : 0 < occ S (a :: w ++ [b']))
  have hpi : a :: w <+: S.drop i := (List.prefix_append (a :: w) [b]).trans hprei
  have hpj : a :: w <+: S.drop j := (List.prefix_append (a :: w) [b']).trans hprej
  have hij : i = j := eq_of_occ_eq_one ha hi hpi hj hpj
  subst hij
  obtain ⟨ti, hti⟩ := hprei
  obtain ⟨tj, htj⟩ := hprej
  have heq : (a :: w ++ [b]) ++ ti = (a :: w ++ [b']) ++ tj := hti.trans htj.symm
  simp only [List.cons_append, List.append_assoc, List.cons.injEq,
    List.append_cancel_left_eq] at heq
  exact hne heq.2.1.symm

/-- **Lemma 3b (`lem:unique_pair`, `main.tex:532-533`)**: for a fixed right character `β`, at most
one left character `α` can pair with `β` in `Φ_S(w)`. -/
theorem unique_left_of_mem_netOccPairs {S w : List α} {a a' b : α}
    (h : (a, b) ∈ netOccPairs S w) (hne : a' ≠ a) : (a', b) ∉ netOccPairs S w := by
  intro h'
  obtain ⟨_, hab, _, hb⟩ := mem_netOccPairs_iff.mp h
  obtain ⟨_, hab', _, _⟩ := mem_netOccPairs_iff.mp h'
  obtain ⟨i, hi, hprei⟩ := occ_pos_iff.mp (by omega : 0 < occ S (a :: w ++ [b]))
  obtain ⟨j, hj, hprej⟩ := occ_pos_iff.mp (by omega : 0 < occ S (a' :: w ++ [b]))
  obtain ⟨ti, hti⟩ := hprei
  obtain ⟨tj, htj⟩ := hprej
  have hi1 : i + 1 < S.length := by
    have := congrArg List.length hti
    simp only [List.length_append, List.length_cons, List.length_drop] at this
    omega
  have hj1 : j + 1 < S.length := by
    have := congrArg List.length htj
    simp only [List.length_append, List.length_cons, List.length_drop] at this
    omega
  have hpi : w ++ [b] <+: S.drop (i + 1) := by
    refine ⟨ti, ?_⟩
    have hdrop : S.drop (i + 1) = (S.drop i).tail := by rw [← List.drop_drop, List.drop_one]
    rw [hdrop, ← hti]; rfl
  have hpj : w ++ [b] <+: S.drop (j + 1) := by
    refine ⟨tj, ?_⟩
    have hdrop : S.drop (j + 1) = (S.drop j).tail := by rw [← List.drop_drop, List.drop_one]
    rw [hdrop, ← htj]; rfl
  have hij1 : i + 1 = j + 1 := eq_of_occ_eq_one hb hi1 hpi hj1 hpj
  have hij : i = j := by omega
  subst hij
  have heq : (a :: w ++ [b]) ++ ti = (a' :: w ++ [b]) ++ tj := hti.trans htj.symm
  simp only [List.cons_append, List.cons.injEq] at heq
  exact hne heq.1.symm

/-- **Corollary 1 (`coro:NF_upperbound`, `main.tex:550-555`)**: for any string `w`,
`φ_S(w) ≤ min(|Σ^L_w|, |Σ^R_w|)`. -/
theorem netFreq_le_min_card_ext (S w : List α) :
    netFreq S w ≤ min (leftExt S w).card (rightExt S w).card := by
  rw [Nat.le_min, netFreq_eq_card]
  constructor
  · refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hEq => ?_)
    · simp only [Finset.mem_coe] at hp ⊢
      obtain ⟨_, _, ha, _⟩ := mem_netOccPairs_iff.mp hp
      exact mem_leftExt_iff.mpr (by omega)
    · simp only [Finset.mem_coe] at hp₁ hp₂
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      dsimp only at hEq
      subst hEq
      by_contra hne
      have hbne : b₂ ≠ b₁ := fun h => hne (by rw [h])
      exact unique_right_of_mem_netOccPairs hp₁ hbne hp₂
  · refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hEq => ?_)
    · simp only [Finset.mem_coe] at hp ⊢
      obtain ⟨_, _, _, hb⟩ := mem_netOccPairs_iff.mp hp
      exact mem_rightExt_iff.mpr (by omega)
    · simp only [Finset.mem_coe] at hp₁ hp₂
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      dsimp only at hEq
      subst hEq
      by_contra hne
      have hane : a₂ ≠ a₁ := fun h => hne (by rw [h])
      exact unique_left_of_mem_netOccPairs hp₁ hane hp₂

/-- Distinct net occurrences `(w, (α, β))` occupy distinct starting positions in `S`, giving the
sharp global sum bound `∑_{w ∈ Substr(S)} φ_S(w) ≤ |S| - 1` (for `|S| ≥ 1`, `main.tex:565`). -/
theorem sum_netFreq_le_length_sub_one (S : List α) (hS : 1 ≤ S.length) :
    ∑ w ∈ substrs S, netFreq S w ≤ S.length - 1 := by
  classical
  set P := (substrs S).sigma fun w => netOccPairs S w
  have hsum : ∑ w ∈ substrs S, netFreq S w = P.card := by
    simp only [P, Finset.card_sigma, netFreq_eq_card]
  rw [hsum]
  have hex : ∀ x ∈ P, ∃ i < S.length - 1, x.2.1 :: x.1 ++ [x.2.2] <+: S.drop i := by
    intro x hx
    simp only [P, Finset.mem_sigma, mem_substrs_iff] at hx
    have hmem := mem_netOccPairs_iff.mp (show (x.2.1, x.2.2) ∈ netOccPairs S x.1 from hx.2)
    obtain ⟨i, hi, hpre⟩ := occ_pos_iff.mp (by omega : 0 < occ S (x.2.1 :: x.1 ++ [x.2.2]))
    have hlen := hpre.length_le
    simp only [List.length_cons, List.length_append, List.length_drop, List.length_nil] at hlen
    exact ⟨i, by omega, hpre⟩
  choose f hf using hex
  have hcard : P.card ≤ (Finset.range (S.length - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ P then f x hx else 0)
      (fun x hx => ?_) (fun x hx y hy hEq => ?_)
    · simp only [Finset.mem_coe] at hx ⊢
      simp only [hx, ↓reduceDIte, Finset.mem_range]
      exact (hf x hx).1
    · simp only [Finset.mem_coe] at hx hy
      simp only [hx, hy, ↓reduceDIte] at hEq
      have hx' := hx
      have hy' := hy
      simp only [P, Finset.mem_sigma, mem_substrs_iff] at hx' hy'
      have hmx := mem_netOccPairs_iff.mp (show (x.2.1, x.2.2) ∈ netOccPairs S x.1 from hx'.2)
      have hmy := mem_netOccPairs_iff.mp (show (y.2.1, y.2.2) ∈ netOccPairs S y.1 from hy'.2)
      obtain ⟨_, hprex⟩ := hf x hx
      obtain ⟨_, hprey⟩ := hf y hy
      rw [← hEq] at hprey
      have hlen_eq : x.1.length = y.1.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpre_xy : x.2.1 :: x.1 ++ [x.2.2] <+: y.2.1 :: y.1 := by
            have h1 : x.2.1 :: x.1 ++ [x.2.2] <+: S.drop (f x hx) := hprex
            have h2 : y.2.1 :: y.1 <+: S.drop (f x hx) :=
              (List.prefix_append (y.2.1 :: y.1) [y.2.2]).trans hprey
            have hlen1 : (x.2.1 :: x.1 ++ [x.2.2]).length ≤ (y.2.1 :: y.1).length := by
              simp only [List.length_cons, List.length_append, List.length_nil]; omega
            have ht1 := List.prefix_iff_eq_take.mp h1
            have ht2 := List.prefix_iff_eq_take.mp h2
            rw [List.prefix_iff_eq_take, ht2, List.take_take, Nat.min_eq_left hlen1]
            exact ht1
          have hinf : x.1 ++ [x.2.2] <:+: y.1 := (List.cons_prefix_cons.mp hpre_xy).2.isInfix
          have hocc := occ_le_of_infix (S := S) hinf
          have hrep : 2 ≤ occ S y.1 := isRepeat_iff.mp hmy.1
          have h1 : occ S (x.1 ++ [x.2.2]) = 1 := hmx.2.2.2
          omega
        · have hpre_yx : y.2.1 :: y.1 ++ [y.2.2] <+: x.2.1 :: x.1 := by
            have h1 : y.2.1 :: y.1 ++ [y.2.2] <+: S.drop (f x hx) := hprey
            have h2 : x.2.1 :: x.1 <+: S.drop (f x hx) :=
              (List.prefix_append (x.2.1 :: x.1) [x.2.2]).trans hprex
            have hlen1 : (y.2.1 :: y.1 ++ [y.2.2]).length ≤ (x.2.1 :: x.1).length := by
              simp only [List.length_cons, List.length_append, List.length_nil]; omega
            have ht1 := List.prefix_iff_eq_take.mp h1
            have ht2 := List.prefix_iff_eq_take.mp h2
            rw [List.prefix_iff_eq_take, ht2, List.take_take, Nat.min_eq_left hlen1]
            exact ht1
          have hinf : y.1 ++ [y.2.2] <:+: x.1 := (List.cons_prefix_cons.mp hpre_yx).2.isInfix
          have hocc := occ_le_of_infix (S := S) hinf
          have hrep : 2 ≤ occ S x.1 := isRepeat_iff.mp hmx.1
          have h1 : occ S (y.1 ++ [y.2.2]) = 1 := hmy.2.2.2
          omega
      have hstr_eq : x.2.1 :: x.1 ++ [x.2.2] = y.2.1 :: y.1 ++ [y.2.2] := by
        have ht1 := List.prefix_iff_eq_take.mp hprex
        have ht2 := List.prefix_iff_eq_take.mp hprey
        have hl : (x.2.1 :: x.1 ++ [x.2.2]).length = (y.2.1 :: y.1 ++ [y.2.2]).length := by
          simp only [List.length_cons, List.length_append, List.length_nil]; omega
        rw [ht1, hl, ← ht2]
      rcases x with ⟨wx, ⟨ax, bx⟩⟩
      rcases y with ⟨wy, ⟨ay, by_⟩⟩
      dsimp only at hstr_eq hlen_eq
      simp only [List.cons_append, List.cons.injEq] at hstr_eq
      obtain ⟨rfl, htail⟩ := hstr_eq
      have hwb := List.append_inj htail hlen_eq
      rcases hwb with ⟨rfl, hbEq⟩
      simp only [List.cons.injEq, and_true] at hbEq
      subst hbEq
      rfl
  simpa only [Finset.card_range] using hcard

/-- **Lemma 4 (`lem:total_NF_upperbound`, `main.tex:560-563`)**: for any string `S` of length
`n ≥ 1`, `∑_{w ∈ Substr(S)} φ_S(w) ≤ 2n - 2`. -/
theorem sum_netFreq_le (S : List α) (hS : 1 ≤ S.length) :
    ∑ w ∈ substrs S, netFreq S w ≤ 2 * S.length - 2 := by
  have h := sum_netFreq_le_length_sub_one S hS
  omega

/-! ### Suffix tree node counts, maximal repeat counts, and Blumer's `3n - 4` bound -/

/-- The finite set of internal branching nodes of `STree(S)`. -/
def internalBranchingNodes (S : List α) : Finset (List α) :=
  (suffixTreeNodes S).filter (IsInternalBranchingNode S)

/-- Membership in `internalBranchingNodes S`. -/
theorem mem_internalBranchingNodes_iff {S w : List α} :
    w ∈ internalBranchingNodes S ↔ IsInternalBranchingNode S w := by
  simp only [internalBranchingNodes, Finset.mem_filter, mem_suffixTreeNodes_iff,
    and_iff_right_iff_imp]
  exact fun h => isSuffixTreeNode_iff.mpr (Or.inr (Or.inl h))

/-- Children of a node `v` in `STree(S)`. -/
def childrenNodes (S v : List α) : Finset (List α) :=
  (suffixTreeNodes S).filter fun w => parentNode S w = some v

/-- Every right-extension `b ∈ rightExt S v` of a suffix-tree node `v` determines a unique child
`locus S (v ++ [b])` of `v` in `STree(S)`. -/
theorem card_childrenNodes_eq_card_rightExt {S v : List α} (hv : IsSuffixTreeNode S v) :
    (childrenNodes S v).card = (rightExt S v).card := by
  classical
  have hlocus : ∀ b ∈ rightExt S v, ∃ w, locus S (v ++ [b]) = some w := by
    intro b hb
    exact Option.isSome_iff_exists.mp
      ((locus_isSome_iff_occ_pos (List.append_ne_nil_of_right_ne_nil v (by simp))).mpr
        (mem_rightExt_iff.mp hb))
  choose f hf using hlocus
  refine Eq.symm (Finset.card_bij (fun b hb => f b hb) ?_ ?_ ?_)
  · intro b hb
    have hloc := hf b hb
    obtain ⟨hwNode, hvb, hmin⟩ := locus_eq_some_iff.mp hloc
    simp only [childrenNodes, Finset.mem_filter, mem_suffixTreeNodes_iff]
    refine ⟨hwNode, parentNode_eq_some_iff.mpr ⟨hv, (List.prefix_append v [b]).trans hvb, ?_, ?_⟩⟩
    · intro hEq
      have := congrArg List.length hEq
      have hle := hvb.length_le
      simp only [List.length_append, List.length_singleton] at hle
      omega
    · intro x hxNode hvx hxw
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        have hvx_lt : v.length < x.length := by
          have hle := hvx.length_le
          by_contra hge
          exact hxv (hvx.eq_of_length (by omega)).symm
        have hvbx : v ++ [b] <+: x := by
          have hle : (v ++ [b]).length ≤ x.length := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 := List.prefix_iff_eq_take.mp hvb
          have h2 := List.prefix_iff_eq_take.mp hxw
          rw [List.prefix_iff_eq_take, h2, List.take_take, Nat.min_eq_left hle]
          exact h1
        have hwx : f b hb <+: x := hmin x hxNode hvbx
        exact hxw.eq_of_length (Nat.le_antisymm hxw.length_le hwx.length_le)
  · intro b₁ hb₁ b₂ hb₂ hEq
    obtain ⟨_, hvb₁, _⟩ := locus_eq_some_iff.mp (hf b₁ hb₁)
    obtain ⟨_, hvb₂, _⟩ := locus_eq_some_iff.mp (hf b₂ hb₂)
    rw [hEq] at hvb₁
    obtain ⟨t₁, ht₁⟩ := hvb₁
    obtain ⟨t₂, ht₂⟩ := hvb₂
    have h := ht₁.trans ht₂.symm
    simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
      List.cons.injEq] at h
    exact h.1
  · intro w hw
    simp only [childrenNodes, Finset.mem_filter, mem_suffixTreeNodes_iff] at hw
    obtain ⟨hwNode, hpar⟩ := hw
    obtain ⟨_, hvw, hvne, hmax⟩ := parentNode_eq_some_iff.mp hpar
    obtain ⟨t, ht⟩ := hvw
    have htne : t ≠ [] := by
      intro h0; subst h0; rw [List.append_nil] at ht; exact hvne ht
    obtain ⟨b, ts, rfl⟩ := List.exists_cons_of_ne_nil htne
    have hvb : v ++ [b] <+: w := ⟨ts, by rw [List.append_assoc, List.singleton_append]; exact ht⟩
    have hbMem : b ∈ rightExt S v := by
      rw [mem_rightExt_iff]
      exact occ_pos_of_isInfix (List.append_ne_nil_of_right_ne_nil v (by simp))
        (hvb.isInfix.trans (isInfix_of_isSuffixTreeNode hwNode))
    refine ⟨b, hbMem, ?_⟩
    obtain ⟨hfNode, hfpre, hfmin⟩ := locus_eq_some_iff.mp (hf b hbMem)
    have hfw : f b hbMem <+: w := hfmin w hwNode hvb
    have hvf : v <+: f b hbMem := (List.prefix_append v [b]).trans hfpre
    have hfne : f b hbMem ≠ v := by
      intro h0
      have hle := hfpre.length_le
      have := congrArg List.length h0
      simp only [List.length_append, List.length_singleton] at hle
      omega
    exact (hmax (f b hbMem) hfNode hvf hfw).resolve_left hfne

/-- Under a unique sentinel, no leaf has any right-extension. -/
theorem EndsWithUniqueSentinel.rightExt_eq_empty_of_isLeaf {sentinel : α} {S w : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (hleaf : IsLeafNode S w) :
    rightExt S w = ∅ := by
  obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  obtain ⟨i, hi, hpre⟩ := occ_pos_iff.mp (mem_rightExt_iff.mp hb)
  have hw1 := hS.occ_eq_one_of_suffix hsuf hne
  obtain ⟨p, hp⟩ := hsuf
  have hplen : p.length < S.length := by
    have h := congrArg List.length hp
    have hwpos : 0 < w.length := List.length_pos_of_ne_nil hne
    rw [List.length_append] at h; omega
  have hip : i = p.length :=
    eq_of_occ_eq_one hw1 hi ((List.prefix_append w [b]).trans hpre) hplen
      ⟨[], by rw [List.append_nil, ← hp, List.drop_left]⟩
  subst hip
  have hlen := hpre.length_le
  have hdrop : S.drop p.length = w := by rw [← hp, List.drop_left]
  rw [hdrop, List.length_append, List.length_singleton] at hlen
  omega

/-- Double-counting identity in `STree(S)`: the sum of right-extension degrees over all
explicit nodes equals `|V(STree(S))| - 1`. -/
theorem sum_card_rightExt_suffixTreeNodes (S : List α) :
    ∑ v ∈ suffixTreeNodes S, (rightExt S v).card = (suffixTreeNodes S).card - 1 := by
  have hsum : ∑ v ∈ suffixTreeNodes S, (rightExt S v).card =
      ∑ v ∈ suffixTreeNodes S, (childrenNodes S v).card := by
    refine Finset.sum_congr rfl fun v hv => ?_
    exact (card_childrenNodes_eq_card_rightExt (mem_suffixTreeNodes_iff.mp hv)).symm
  rw [hsum]
  have hpart : ((suffixTreeNodes S).erase []).card =
      ∑ v ∈ suffixTreeNodes S, (childrenNodes S v).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_erase, mem_suffixTreeNodes_iff, Finset.mem_biUnion, childrenNodes,
        Finset.mem_filter]
      constructor
      · rintro ⟨hwne, hwNode⟩
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (parentNode_isSome_of_ne_nil (S := S) hwne)
        exact ⟨u, (parentNode_eq_some_iff.mp hu).1, hwNode, hu⟩
      · rintro ⟨u, _, hwNode, hpar⟩
        refine ⟨?_, hwNode⟩
        intro hw0; subst hw0; simp at hpar
    · intro u₁ _ u₂ _ hne
      change Disjoint (childrenNodes S u₁) (childrenNodes S u₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [childrenNodes, Finset.mem_filter] at hw₁ hw₂
      exact hne (Option.some.inj (hw₁.2.symm.trans hw₂.2))
  rw [← hpart, Finset.card_erase_of_mem (mem_suffixTreeNodes_iff.mpr (isSuffixTreeNode_nil S))]

/-- Partition of `suffixTreeNodes S` when `2 ≤ S.length`: the root `[]` is an internal
branching node, so every node is either an internal branching node or a leaf (disjointly). -/
theorem suffixTreeNodes_eq_union_of_two_le {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (h2 : 2 ≤ S.length) :
    suffixTreeNodes S = internalBranchingNodes S ∪ nonemptySuffixes S ∧
      Disjoint (internalBranchingNodes S) (nonemptySuffixes S) := by
  have hroot : IsInternalBranchingNode S [] := by
    have hrm : IsRightMaximal S [] :=
      isRightMaximal_iff.mpr ⟨by rw [isRepeat_iff, occ_nil]; exact h2, Or.inl List.nil_suffix⟩
    exact isInternalBranchingNode_iff.mpr (hS.isRightMaximal_iff_two_le_card_rightExt.mp hrm)
  constructor
  · ext w
    simp only [mem_suffixTreeNodes_iff, Finset.mem_union, mem_internalBranchingNodes_iff,
      mem_nonemptySuffixes_iff, isSuffixTreeNode_iff, isLeafNode_iff]
    constructor
    · rintro (rfl | hint | hleaf)
      · exact Or.inl hroot
      · exact Or.inl hint
      · exact Or.inr hleaf
    · rintro (hint | hleaf)
      · exact Or.inr (Or.inl hint)
      · exact Or.inr (Or.inr hleaf)
  · rw [Finset.disjoint_left]
    intro w hint hleaf
    rw [mem_internalBranchingNodes_iff] at hint
    rw [mem_nonemptySuffixes_iff] at hleaf
    exact hS.not_isInternalBranching_of_isLeaf (isLeafNode_iff.mpr hleaf) hint

/-- Under a unique sentinel, `STree(S)` has at most `n - 1` internal branching nodes
(`main.tex:459`). -/
theorem card_internalBranchingNodes_le {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) :
    (internalBranchingNodes S).card ≤ S.length - 1 := by
  by_cases h2 : 2 ≤ S.length
  · obtain ⟨hunion, hdisj⟩ := suffixTreeNodes_eq_union_of_two_le hS h2
    have hsum := sum_card_rightExt_suffixTreeNodes S
    rw [hunion, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj,
      card_nonemptySuffixes] at hsum
    have hleaf_zero : ∑ v ∈ nonemptySuffixes S, (rightExt S v).card = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [hS.rightExt_eq_empty_of_isLeaf (isLeafNode_iff.mpr (mem_nonemptySuffixes_iff.mp hv)),
        Finset.card_empty]
    rw [hleaf_zero, Nat.add_zero] at hsum
    have hge : 2 * (internalBranchingNodes S).card ≤
        ∑ v ∈ internalBranchingNodes S, (rightExt S v).card := by
      calc 2 * (internalBranchingNodes S).card
          = ∑ _v ∈ internalBranchingNodes S, 2 := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ internalBranchingNodes S, (rightExt S v).card :=
              Finset.sum_le_sum fun v hv =>
                isInternalBranchingNode_iff.mp (mem_internalBranchingNodes_iff.mp hv)
    omega
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    have hempty : internalBranchingNodes S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hrep : 2 ≤ occ S w :=
        (isInternalBranchingNode_iff.mp (mem_internalBranchingNodes_iff.mp hw)).trans
          (card_rightExt_le_occ S w)
      have hle := occ_le_length S w
      omega
    rw [hempty, Finset.card_empty]; omega

/-- Sharper bound when the root `[]` has at least `3` right-extensions: `STree(S)` has at most
`n - 2` internal branching nodes. -/
theorem card_internalBranchingNodes_le_sub_two {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (h3 : 3 ≤ (rightExt S []).card) :
    (internalBranchingNodes S).card ≤ S.length - 2 := by
  have h2 : 2 ≤ S.length := by
    have := card_rightExt_le_occ S []
    rw [occ_nil] at this; omega
  obtain ⟨hunion, hdisj⟩ := suffixTreeNodes_eq_union_of_two_le hS h2
  have hsum := sum_card_rightExt_suffixTreeNodes S
  rw [hunion, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj,
    card_nonemptySuffixes] at hsum
  have hleaf_zero : ∑ v ∈ nonemptySuffixes S, (rightExt S v).card = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [hS.rightExt_eq_empty_of_isLeaf (isLeafNode_iff.mpr (mem_nonemptySuffixes_iff.mp hv)),
      Finset.card_empty]
  rw [hleaf_zero, Nat.add_zero] at hsum
  have hnilMem : [] ∈ internalBranchingNodes S :=
    mem_internalBranchingNodes_iff.mpr (isInternalBranchingNode_iff.mpr (by omega))
  have hsplit := Finset.add_sum_erase (internalBranchingNodes S) (fun v => (rightExt S v).card)
    hnilMem
  have herase_ge : 2 * ((internalBranchingNodes S).erase []).card ≤
      ∑ v ∈ (internalBranchingNodes S).erase [], (rightExt S v).card := by
    calc 2 * ((internalBranchingNodes S).erase []).card
        = ∑ _v ∈ (internalBranchingNodes S).erase [], 2 := by
            rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ (internalBranchingNodes S).erase [], (rightExt S v).card :=
            Finset.sum_le_sum fun v hv =>
              isInternalBranchingNode_iff.mp
                (mem_internalBranchingNodes_iff.mp (Finset.mem_of_mem_erase hv))
  have hcard_erase : ((internalBranchingNodes S).erase []).card + 1 =
      (internalBranchingNodes S).card := Finset.card_erase_add_one hnilMem
  omega

/-- Total number of explicit nodes in `STree(S)`: `|V(STree(S))| ≤ 2n - 1` (`main.tex:458-459`,
with `|V(STree([sentinel]))| = 2`). -/
theorem card_suffixTreeNodes_le {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (h2 : 2 ≤ S.length) :
    (suffixTreeNodes S).card ≤ 2 * S.length - 1 := by
  obtain ⟨hunion, hdisj⟩ := suffixTreeNodes_eq_union_of_two_le hS h2
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_nonemptySuffixes]
  have := card_internalBranchingNodes_le hS
  omega

/-- Total number of explicit nodes in `STree(S)` is always at most `2 * S.length` (even for
`n = 1`). -/
theorem card_suffixTreeNodes_le_two_mul {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) :
    (suffixTreeNodes S).card ≤ 2 * S.length := by
  by_cases h2 : 2 ≤ S.length
  · have := card_suffixTreeNodes_le hS h2; omega
  · have h1 : S.length = 1 := by have := hS.length_pos; omega
    have hsub : suffixTreeNodes S ⊆ insert [] (nonemptySuffixes S) := by
      intro w hw
      rw [mem_suffixTreeNodes_iff, isSuffixTreeNode_iff] at hw
      rw [Finset.mem_insert, mem_nonemptySuffixes_iff]
      rcases hw with rfl | hint | hleaf
      · exact Or.inl rfl
      · exfalso
        have hrep : 2 ≤ occ S w :=
          (isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ S w)
        have hle := occ_le_length S w
        omega
      · exact Or.inr (isLeafNode_iff.mp hleaf)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [card_nonemptySuffixes] at hle
    omega

/-- Bound on the number of maximal repeats (`main.tex:337`): `|M(S)| ≤ n - 1` under a unique
sentinel. -/
theorem card_maximalRepeats_le {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) :
    (maximalRepeats S).card ≤ S.length - 1 := by
  have hsub : maximalRepeats S ⊆ internalBranchingNodes S := by
    intro w hw
    rw [mem_maximalRepeats_iff, isMaximalRepeat_iff] at hw
    rw [mem_internalBranchingNodes_iff, isInternalBranchingNode_iff]
    exact hS.isRightMaximal_iff_two_le_card_rightExt.mp hw.2
  exact (Finset.card_le_card hsub).trans (card_internalBranchingNodes_le hS)

/-- Bound on `|NF^+(S)|` (`main.tex:338`): `|NF^+(S)| ≤ n - 1` under a unique sentinel. -/
theorem card_posNetFreq_le {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) :
    (posNetFreq S).card ≤ S.length - 1 := by
  have hle : (posNetFreq S).card ≤ (maximalRepeats S).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hEq => ?_)
    · simp only [Finset.mem_coe] at hp ⊢
      exact mem_maximalRepeats_iff.mpr (mem_posNetFreq_iff.mp hp).1
    · simp only [Finset.mem_coe] at hp₁ hp₂
      rcases p₁ with ⟨w₁, k₁⟩
      rcases p₂ with ⟨w₂, k₂⟩
      dsimp only at hEq
      subst hEq
      have h1 := (mem_posNetFreq_iff.mp hp₁).2.2
      have h2 := (mem_posNetFreq_iff.mp hp₂).2.2
      exact Prod.ext rfl (h1.trans h2.symm)
  exact hle.trans (card_maximalRepeats_le hS)

/-- Bound on total right-extensions of internal nodes (`main.tex:557-558`):
`∑_{v ∈ I} |Σ^R_v| ≤ 2n - 2` for `n ≥ 2`. -/
theorem sum_card_rightExt_internal_le {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (h2 : 2 ≤ S.length) :
    ∑ v ∈ internalBranchingNodes S, (rightExt S v).card ≤ 2 * S.length - 2 := by
  obtain ⟨hunion, hdisj⟩ := suffixTreeNodes_eq_union_of_two_le hS h2
  have hsum := sum_card_rightExt_suffixTreeNodes S
  rw [hunion, Finset.sum_union hdisj] at hsum
  have hleaf_zero : ∑ v ∈ nonemptySuffixes S, (rightExt S v).card = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [hS.rightExt_eq_empty_of_isLeaf (isLeafNode_iff.mpr (mem_nonemptySuffixes_iff.mp hv)),
      Finset.card_empty]
  rw [hleaf_zero, Nat.add_zero, ← hunion] at hsum
  have hnodes := card_suffixTreeNodes_le hS h2
  omega

/-! ### Lemma 2 (`lem:DAWG_linear`, Blumer et al. 1985): at most `3n - 4` Weiner links -/

/-- The hard Weiner links `(v, a)` of `STree(S)` (where `a :: v` is itself a node). -/
private def hardWeinerLinks (S : List α) : Finset (List α × α) :=
  (weinerLinks S).filter fun p => IsSuffixTreeNode S (p.2 :: p.1)

/-- The soft Weiner links `(v, a)` of `STree(S)` (where `a :: v` is not a node). -/
private def softWeinerLinks (S : List α) : Finset (List α × α) :=
  (weinerLinks S).filter fun p => ¬ IsSuffixTreeNode S (p.2 :: p.1)

private theorem card_hardWeinerLinks (S : List α) :
    (hardWeinerLinks S).card = (suffixTreeNodes S).card - 1 := by
  have hbij : (hardWeinerLinks S).card = ((suffixTreeNodes S).erase []).card := by
    refine Finset.card_bij (fun p _ => p.2 :: p.1) ?_ ?_ ?_
    · intro p hp
      simp only [hardWeinerLinks, Finset.mem_filter] at hp
      exact Finset.mem_erase.mpr ⟨List.cons_ne_nil _ _, mem_suffixTreeNodes_iff.mpr hp.2⟩
    · rintro ⟨v₁, a₁⟩ _ ⟨v₂, a₂⟩ _ hEq
      simp only [List.cons.injEq] at hEq
      exact Prod.ext hEq.2 hEq.1
    · intro w hw
      rw [Finset.mem_erase, mem_suffixTreeNodes_iff] at hw
      obtain ⟨a, v, rfl⟩ := List.exists_cons_of_ne_nil hw.1
      refine ⟨(v, a), ?_, rfl⟩
      simp only [hardWeinerLinks, Finset.mem_filter, mem_weinerLinks_iff]
      refine ⟨⟨isSuffixTreeNode_of_cons hw.2, ?_⟩, hw.2⟩
      exact occ_pos_of_isInfix (List.cons_ne_nil a v) (isInfix_of_isSuffixTreeNode hw.2)
  rw [hbij, Finset.card_erase_of_mem (mem_suffixTreeNodes_iff.mpr (isSuffixTreeNode_nil S))]

/-- Key injection for soft Weiner links: mapping each soft Weiner link `(v, a)` with
`W_link_a(v) = w` (`a :: v ⊊ w`) to `i + v.length + 1`, where `w` occurs at position `i`,
is injective into `{1, ..., S.length - 1}`. -/
private theorem softWeinerLinks_inj {S : List α} :
    ∃ f : List α × α → ℕ,
      (∀ p ∈ softWeinerLinks S, 1 ≤ f p ∧ f p < S.length ∧
        (f p = 1 → p.1 = [] ∧ [p.2] <+: S)) ∧
      Set.InjOn f (softWeinerLinks S : Set (List α × α)) := by
  classical
  have hex : ∀ p ∈ softWeinerLinks S,
      ∃ i w, weinerLink S p.2 p.1 = some w ∧ i < S.length ∧ w <+: S.drop i ∧
        (p.2 :: p.1).length < w.length := by
    intro p hp
    simp only [softWeinerLinks, Finset.mem_filter] at hp
    obtain ⟨hpW, hnotNode⟩ := hp
    obtain ⟨hv, hocc⟩ := mem_weinerLinks_iff.mp (show (p.1, p.2) ∈ weinerLinks S from hpW)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (weinerLink_isSome_iff.mpr ⟨hv, hocc⟩)
    obtain ⟨_, hwNode, hpre, _⟩ := weinerLink_eq_some_iff.mp hw
    have hne : w ≠ p.2 :: p.1 := fun h => hnotNode (h ▸ hwNode)
    have hlt : (p.2 :: p.1).length < w.length := by
      have hle := hpre.length_le
      by_contra hge
      exact hne (hpre.eq_of_length (by omega)).symm
    have hwocc : 0 < occ S w := by
      have hloc : locus S (p.2 :: p.1) = some w := by
        obtain ⟨_, hwN, hpr, hmin⟩ := weinerLink_eq_some_iff.mp hw
        exact locus_eq_some_iff.mpr ⟨hwN, hpr, hmin⟩
      rw [← occ_eq_of_locus_eq_some hloc]
      exact hocc
    obtain ⟨i, hi, hwi⟩ := occ_pos_iff.mp hwocc
    exact ⟨i, w, hw, hi, hwi, hlt⟩
  choose idx dest hspec using hex
  let f : List α × α → ℕ := fun p =>
    if hp : p ∈ softWeinerLinks S then idx p hp + (p.2 :: p.1).length else 0
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    have h := hspec p hp
    simp only [f, hp, ↓reduceDIte]
    have hlen := h.2.2.1.length_le
    rw [List.length_drop] at hlen
    have h1 : 1 ≤ idx p hp + (p.2 :: p.1).length := by simp only [List.length_cons]; omega
    have h2 : idx p hp + (p.2 :: p.1).length < S.length := by omega
    refine ⟨h1, h2, fun hEq1 => ?_⟩
    simp only [List.length_cons] at hEq1
    have hidx0 : idx p hp = 0 := by omega
    have hv0 : p.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨hv0, ?_⟩
    obtain ⟨_, _, hpre, _⟩ := weinerLink_eq_some_iff.mp h.1
    have hdrop0 : dest p hp <+: S := by simpa [hidx0] using h.2.2.1
    simpa [hv0] using hpre.trans hdrop0
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_coe] at hp₁ hp₂
    simp only [f, hp₁, hp₂, ↓reduceDIte] at hEq
    have h₁ := hspec p₁ hp₁
    have h₂ := hspec p₂ hp₂
    have hp₁' := hp₁
    have hp₂' := hp₂
    simp only [softWeinerLinks, Finset.mem_filter] at hp₁' hp₂'
    have hw₁ := mem_weinerLinks_iff.mp (show (p₁.1, p₁.2) ∈ weinerLinks S from hp₁'.1)
    have hw₂ := mem_weinerLinks_iff.mp (show (p₂.1, p₂.2) ∈ weinerLinks S from hp₂'.1)
    obtain ⟨_, _, hpre₁, _⟩ := weinerLink_eq_some_iff.mp h₁.1
    obtain ⟨_, _, hpre₂, _⟩ := weinerLink_eq_some_iff.mp h₂.1
    have htake₁ :
        (S.take (idx p₁ hp₁ + (p₁.2 :: p₁.1).length)).drop (idx p₁ hp₁) = p₁.2 :: p₁.1 := by
      have hdrop : p₁.2 :: p₁.1 <+: S.drop (idx p₁ hp₁) := hpre₁.trans h₁.2.2.1
      rw [List.drop_take, Nat.add_sub_cancel_left]
      exact (List.prefix_iff_eq_take.mp hdrop).symm
    have htake₂ :
        (S.take (idx p₂ hp₂ + (p₂.2 :: p₂.1).length)).drop (idx p₂ hp₂) = p₂.2 :: p₂.1 := by
      have hdrop : p₂.2 :: p₂.1 <+: S.drop (idx p₂ hp₂) := hpre₂.trans h₂.2.2.1
      rw [List.drop_take, Nat.add_sub_cancel_left]
      exact (List.prefix_iff_eq_take.mp hdrop).symm
    set P := S.take (idx p₁ hp₁ + (p₁.2 :: p₁.1).length)
    have hsuf₁ : p₁.2 :: p₁.1 <:+ P := by
      rw [← htake₁]; exact List.drop_suffix (idx p₁ hp₁) P
    have hsuf₂ : p₂.2 :: p₂.1 <:+ P := by
      have hdrop₂ : (S.take (idx p₂ hp₂ + (p₂.2 :: p₂.1).length)).drop (idx p₂ hp₂) <:+
          S.take (idx p₂ hp₂ + (p₂.2 :: p₂.1).length) := List.drop_suffix _ _
      rw [htake₂] at hdrop₂
      simpa only [P, hEq] using hdrop₂
    rcases lt_trichotomy p₁.1.length p₂.1.length with hlt | heqLen | hgt
    · exfalso
      have hsuf12 : p₁.2 :: p₁.1 <:+ p₂.1 := by
        have h12 : p₁.2 :: p₁.1 <:+ p₂.2 :: p₂.1 := by
          have hle : (p₁.2 :: p₁.1).length ≤ (p₂.2 :: p₂.1).length := by simp; omega
          exact List.suffix_of_suffix_length_le hsuf₁ hsuf₂ hle
        rw [List.suffix_cons_iff] at h12
        refine h12.resolve_left ?_
        intro hC; have := congrArg List.length hC; simp at this; omega
      exact hp₁'.2 (isSuffixTreeNode_of_suffix hw₂.1 hsuf12)
    · have hlen12 : (p₁.2 :: p₁.1).length = (p₂.2 :: p₂.1).length := by simp [heqLen]
      have hconsEq : p₁.2 :: p₁.1 = p₂.2 :: p₂.1 :=
        (List.suffix_of_suffix_length_le hsuf₁ hsuf₂ (le_of_eq hlen12)).eq_of_length hlen12
      simp only [List.cons.injEq] at hconsEq
      exact Prod.ext hconsEq.2 hconsEq.1
    · exfalso
      have hsuf21 : p₂.2 :: p₂.1 <:+ p₁.1 := by
        have h21 : p₂.2 :: p₂.1 <:+ p₁.2 :: p₁.1 := by
          have hle : (p₂.2 :: p₂.1).length ≤ (p₁.2 :: p₁.1).length := by simp; omega
          exact List.suffix_of_suffix_length_le hsuf₂ hsuf₁ hle
        rw [List.suffix_cons_iff] at h21
        refine h21.resolve_left ?_
        intro hC; have := congrArg List.length hC; simp at this; omega
      exact hp₂'.2 (isSuffixTreeNode_of_suffix hw₁.1 hsuf21)

private theorem card_softWeinerLinks_le (S : List α) :
    (softWeinerLinks S).card ≤ S.length - 1 := by
  obtain ⟨f, hbound, hinj⟩ := softWeinerLinks_inj (S := S)
  have hsub : (softWeinerLinks S).card ≤ (Finset.Ico 1 S.length).card := by
    refine Finset.card_le_card_of_injOn f (fun p hp => ?_) hinj
    simp only [Finset.mem_coe, Finset.mem_Ico] at hp ⊢
    exact ⟨(hbound p hp).1, (hbound p hp).2.1⟩
  simpa only [Nat.card_Ico] using hsub

private theorem card_weinerLinks_eq_add (S : List α) :
    (weinerLinks S).card = (hardWeinerLinks S).card + (softWeinerLinks S).card := by
  have hunion : weinerLinks S = hardWeinerLinks S ∪ softWeinerLinks S := by
    ext p
    simp only [hardWeinerLinks, softWeinerLinks, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (hardWeinerLinks S) (softWeinerLinks S) := by
    unfold hardWeinerLinks softWeinerLinks
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact h2 h1
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- **Lemma 2 (`lem:DAWG_linear`, Blumer et al. 1985, `main.tex:492-495`)**: for any sentinel-
terminated string `S` of length `n > 2`, the total number of hard and soft Weiner links in
`STree(S)` is at most `3n - 4`. -/
theorem card_weinerLinks_le {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (h3 : 2 < S.length) :
    (weinerLinks S).card ≤ 3 * S.length - 4 := by
  rw [card_weinerLinks_eq_add, card_hardWeinerLinks]
  by_cases hroot3 : 3 ≤ (rightExt S []).card
  · obtain ⟨hunion, hdisj⟩ := suffixTreeNodes_eq_union_of_two_le hS (by omega)
    have hV : (suffixTreeNodes S).card ≤ 2 * S.length - 2 := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, card_nonemptySuffixes]
      have := card_internalBranchingNodes_le_sub_two hS hroot3
      omega
    have hsoft := card_softWeinerLinks_le S
    omega
  · obtain ⟨T, rfl, hT⟩ := endsWithUniqueSentinel_iff.mp hS
    simp only [List.length_append, List.length_singleton] at h3 ⊢
    have hT2 : 2 ≤ T.length := by omega
    have hTne : T ≠ [] := by intro h0; subst h0; simp at hT2
    obtain ⟨c, T', rfl⟩ := List.exists_cons_of_ne_nil hTne
    have hT'ne : T' ≠ [] := by intro h0; subst h0; simp at hT2
    obtain ⟨c', T'', rfl⟩ := List.exists_cons_of_ne_nil hT'ne
    have hc_ne : c ≠ sentinel := fun h => hT (h ▸ List.mem_cons_self)
    have hc'_eq : c' = c := by
      by_contra hne
      have hc'_ne : c' ≠ sentinel :=
        fun h => hT (h ▸ List.mem_cons_of_mem c List.mem_cons_self)
      have hmc : c ∈ rightExt ((c :: c' :: T'') ++ [sentinel]) [] :=
        mem_rightExt_iff.mpr (occ_pos_of_isInfix (by simp) ⟨[], c' :: T'' ++ [sentinel], by simp⟩)
      have hmc' : c' ∈ rightExt ((c :: c' :: T'') ++ [sentinel]) [] :=
        mem_rightExt_iff.mpr (occ_pos_of_isInfix (by simp) ⟨[c], T'' ++ [sentinel], by simp⟩)
      have hms : sentinel ∈ rightExt ((c :: c' :: T'') ++ [sentinel]) [] :=
        mem_rightExt_iff.mpr (occ_pos_of_isInfix (by simp) ⟨c :: c' :: T'', [], by simp⟩)
      have hsub :
          ({c, c', sentinel} : Finset α) ⊆ rightExt ((c :: c' :: T'') ++ [sentinel]) [] := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({c, c', sentinel} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hc'_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hne, hc_ne⟩
      have := hcard3 ▸ Finset.card_le_card hsub
      omega
    subst c'
    -- `[c]` is followed by `c` (at index 0) and by `sentinel` (at the end of `T`), wait:
    -- even simpler, EVERY element of `c :: c :: T''` must equal `c`!
    have hall_c : ∀ x ∈ T'', x = c := by
      intro x hx
      by_contra hne
      have hx_ne : x ≠ sentinel :=
        fun h => hT (h ▸ List.mem_cons_of_mem c (List.mem_cons_of_mem c hx))
      have hmc : c ∈ rightExt ((c :: c :: T'') ++ [sentinel]) [] :=
        mem_rightExt_iff.mpr (occ_pos_of_isInfix (by simp) ⟨[], c :: T'' ++ [sentinel], by simp⟩)
      have hmx : x ∈ rightExt ((c :: c :: T'') ++ [sentinel]) [] := by
        rw [mem_rightExt_iff, List.nil_append]
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx
        exact occ_pos_of_isInfix (by simp) ⟨c :: c :: l₁, l₂ ++ [sentinel], by simp [hl]⟩
      have hms : sentinel ∈ rightExt ((c :: c :: T'') ++ [sentinel]) [] :=
        mem_rightExt_iff.mpr (occ_pos_of_isInfix (by simp) ⟨c :: c :: T'', [], by simp⟩)
      have hsub : ({c, x, sentinel} : Finset α) ⊆ rightExt ((c :: c :: T'') ++ [sentinel]) [] := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have hcard3 : ({c, x, sentinel} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hx_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hne, hc_ne⟩
      have := hcard3 ▸ Finset.card_le_card hsub
      omega
    -- Hence the last element of `c :: c :: T''` is `c`, so `[c, sentinel]` occurs, and `[c, c]`
    -- occurs at index 0, so `[c]` is an internal branching node of `STree(S)`!
    have hc_node : IsSuffixTreeNode ((c :: c :: T'') ++ [sentinel]) [c] := by
      rw [isSuffixTreeNode_iff]; right; left
      have hcc : c ∈ rightExt ((c :: c :: T'') ++ [sentinel]) [c] :=
        mem_rightExt_iff.mpr (occ_pos_of_isInfix (by simp) ⟨[], T'' ++ [sentinel], by simp⟩)
      have hcs : sentinel ∈ rightExt ((c :: c :: T'') ++ [sentinel]) [c] := by
        rw [mem_rightExt_iff]
        have hlast_eq : (c :: c :: T'').getLast (by simp) = c := by
          have hmem := List.getLast_mem (l := c :: c :: T'') (by simp)
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · exact h
          · exact h
          · exact hall_c _ h
        have hdrop : (c :: c :: T'') = (c :: c :: T'').dropLast ++ [c] := by
          conv_lhs => rw [← List.dropLast_append_getLast (l := c :: c :: T'') (by simp), hlast_eq]
        exact occ_pos_of_isInfix (by simp) ⟨(c :: c :: T'').dropLast, [], by
          rw [List.append_nil, ← List.append_assoc, ← hdrop]⟩
      have hsub : ({c, sentinel} : Finset α) ⊆ rightExt ((c :: c :: T'') ++ [sentinel]) [c] := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      rw [isInternalBranchingNode_iff, ← Finset.card_pair hc_ne]
      exact Finset.card_le_card hsub
    obtain ⟨f, hbound, hinj⟩ := softWeinerLinks_inj (S := (c :: c :: T'') ++ [sentinel])
    have hsoft : (softWeinerLinks ((c :: c :: T'') ++ [sentinel])).card ≤
        ((c :: c :: T'') ++ [sentinel]).length - 2 := by
      have hle : (softWeinerLinks ((c :: c :: T'') ++ [sentinel])).card ≤
          (Finset.Ico 2 ((c :: c :: T'') ++ [sentinel]).length).card := by
        refine Finset.card_le_card_of_injOn f (fun p hp => ?_) hinj
        simp only [Finset.mem_coe, Finset.mem_Ico] at hp ⊢
        have hb := hbound p hp
        refine ⟨?_, hb.2.1⟩
        by_contra hlt2
        have hf1 : f p = 1 := by omega
        obtain ⟨hp1, hpre⟩ := hb.2.2 hf1
        have hp2 : p.2 = c := by
          simpa only [List.cons_append, List.cons_prefix_cons, List.nil_prefix, and_true] using hpre
        have hnot := (Finset.mem_filter.mp hp).2
        rw [hp1, hp2] at hnot
        exact hnot hc_node
      simpa only [Nat.card_Ico] using hle
    have hV := card_suffixTreeNodes_le (sentinel := sentinel)
      (endsWithUniqueSentinel_iff.mpr ⟨c :: c :: T'', rfl, hT⟩) (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil] at hV hsoft ⊢
    omega

/-- Global linear bound `|weinerLinks S| ≤ 3 * S.length` holding for all sentinel-terminated
strings (including `n = 1, 2`). -/
theorem card_weinerLinks_le_three_mul {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) :
    (weinerLinks S).card ≤ 3 * S.length := by
  rw [card_weinerLinks_eq_add, card_hardWeinerLinks]
  have hV := card_suffixTreeNodes_le_two_mul hS
  have hsoft := card_softWeinerLinks_le S
  omega

/-! ### Sentinel uniqueness remark (`main.tex:500-515`) -/

/-- **Sentinel remark (`main.tex:500-515`)**: if `S` ends with a unique end-marker `sentinel`,
there is at most one repeat `w` and one left character `α` such that `(α, sentinel) ∈ Φ_S(w)`. -/
theorem unique_repeat_with_sentinel_right {sentinel : α} {S w₁ w₂ : List α} {a₁ a₂ : α}
    (hS : EndsWithUniqueSentinel sentinel S)
    (h₁ : (a₁, sentinel) ∈ netOccPairs S w₁) (h₂ : (a₂, sentinel) ∈ netOccPairs S w₂) :
    w₁ = w₂ ∧ a₁ = a₂ := by
  obtain ⟨T, rfl, hT⟩ := endsWithUniqueSentinel_iff.mp hS
  obtain ⟨hrep₁, _, ha₁, hb₁⟩ := mem_netOccPairs_iff.mp h₁
  obtain ⟨hrep₂, _, ha₂, hb₂⟩ := mem_netOccPairs_iff.mp h₂
  have hsuf_of : ∀ w, 0 < occ (T ++ [sentinel]) (w ++ [sentinel]) → w <:+ T := by
    intro w hpos
    obtain ⟨i, hi, t, ht⟩ := occ_pos_iff.mp hpos
    have hlen : w.length + 1 + t.length = T.length + 1 - i := by
      simpa only [List.length_append, List.length_singleton, List.length_drop]
        using congrArg List.length ht
    have hidx : i + w.length < (T ++ [sentinel]).length := by
      simp only [List.length_append, List.length_singleton] at hi ⊢; omega
    have hchar : (T ++ [sentinel])[i + w.length] = sentinel := by
      have h1 : ((T ++ [sentinel]).drop i)[w.length]'(by rw [List.length_drop]; omega) =
          sentinel := by
        have h2 : ((w ++ [sentinel]) ++ t)[w.length]'(by simp) = sentinel := by
          simp only [List.getElem_append_left (by simp : w.length < (w ++ [sentinel]).length),
            List.getElem_append_right (le_refl w.length), Nat.sub_self, List.getElem_singleton]
        simpa only [ht] using h2
      simpa only [List.getElem_drop] using h1
    have hlast := (EndsWithUniqueSentinel.getElem_eq_iff
      (endsWithUniqueSentinel_iff.mpr ⟨T, rfl, hT⟩) hidx).mp hchar
    simp only [List.length_append, List.length_singleton] at hlast
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht0
    rw [List.append_nil] at ht
    have hTdrop : T.drop i ++ [sentinel] = w ++ [sentinel] := by
      rw [← List.drop_append_of_le_length (by omega : i ≤ T.length)]
      exact ht.symm
    exact (List.append_cancel_right hTdrop) ▸ List.drop_suffix i T
  have hsuf₁ : w₁ <:+ T := hsuf_of w₁ (by omega)
  have hsuf₂ : w₂ <:+ T := hsuf_of w₂ (by omega)
  have hsufa₁ : a₁ :: w₁ <:+ T := by
    obtain ⟨_, hab₁, _, _⟩ := mem_netOccPairs_iff.mp h₁
    exact hsuf_of (a₁ :: w₁) (by omega)
  have hsufa₂ : a₂ :: w₂ <:+ T := by
    obtain ⟨_, hab₂, _, _⟩ := mem_netOccPairs_iff.mp h₂
    exact hsuf_of (a₂ :: w₂) (by omega)
  have hwEq : w₁ = w₂ := by
    rcases lt_trichotomy w₁.length w₂.length with hlt | heq | hgt
    · exfalso
      have ha1_suf_w2 : a₁ :: w₁ <:+ w₂ :=
        List.suffix_of_suffix_length_le hsufa₁ hsuf₂ (by simp; omega)
      have hocc := occ_le_of_infix (S := T ++ [sentinel]) ha1_suf_w2.isInfix
      have : 2 ≤ occ (T ++ [sentinel]) w₂ := isRepeat_iff.mp hrep₂
      omega
    · exact (List.suffix_of_suffix_length_le hsuf₁ hsuf₂ (le_of_eq heq)).eq_of_length heq
    · exfalso
      have ha2_suf_w1 : a₂ :: w₂ <:+ w₁ :=
        List.suffix_of_suffix_length_le hsufa₂ hsuf₁ (by simp; omega)
      have hocc := occ_le_of_infix (S := T ++ [sentinel]) ha2_suf_w1.isInfix
      have : 2 ≤ occ (T ++ [sentinel]) w₁ := isRepeat_iff.mp hrep₁
      omega
  subst hwEq
  refine ⟨rfl, ?_⟩
  by_contra hne
  exact unique_left_of_mem_netOccPairs h₁ (Ne.symm hne) h₂

/-- `posNetFreq S` equals `(posNetFreqList S).toFinset`. -/
theorem posNetFreq_eq_toFinset (S : List α) : posNetFreq S = (posNetFreqList S).toFinset := by
  ext ⟨w, k⟩
  rw [mem_posNetFreq_iff_netFreq_pos, List.mem_toFinset, mem_posNetFreqList_iff]
  dsimp only
  constructor
  · rintro ⟨hpos, rfl⟩
    have hrep : 2 ≤ occ S w :=
      isRepeat_iff.mp (isLeftMaximal_iff.mp (isMaximalRepeat_iff.mp
        (isMaximalRepeat_of_netFreq_pos hpos)).1).1
    exact ⟨isInfix_of_occ_pos (by omega), hrep, hpos, rfl⟩
  · rintro ⟨_, _, hpos, hk⟩
    exact ⟨hpos, hk⟩

private def substrsOfLen (S : List α) (l : ℕ) : List (List α) :=
  (List.range (S.length + 1 - l)).map fun i => (S.drop i).take l

private def posNetFreqOfLen (S : List α) (l : ℕ) : List (List α × ℕ) :=
  (((substrsOfLen S l).filter fun w => decide (2 ≤ occList S w)).dedup.filter
    fun w => decide (1 ≤ netFreqList S w)).map fun w => (w, netFreqList S w)

omit [DecidableEq α] in
private theorem mem_substrsOfLen_of_infix {S w : List α} (h : w <:+: S) :
    w ∈ substrsOfLen S w.length := by
  obtain ⟨p, q, hpq⟩ := h
  have hlen : p.length + w.length + q.length = S.length := by
    simpa only [List.length_append] using congrArg List.length hpq
  simp only [substrsOfLen, List.mem_map, List.mem_range]
  refine ⟨p.length, by omega, ?_⟩
  rw [← hpq, List.append_assoc, List.drop_left, List.take_left]

private theorem mem_posNetFreqOfLen_iff {S w : List α} {k : ℕ} :
    (w, k) ∈ posNetFreqOfLen S w.length ↔ (w, k) ∈ posNetFreq S := by
  rw [mem_posNetFreq_iff_netFreq_pos]
  simp only [posNetFreqOfLen, List.mem_map, List.mem_filter, List.mem_dedup, decide_eq_true_eq,
    ← occ_eq_occList, ← netFreq_eq_netFreqList]
  constructor
  · rintro ⟨u, ⟨⟨_, _⟩, hpos⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hpos, rfl⟩
  · rintro ⟨hpos, rfl⟩
    have hrep : 2 ≤ occ S w :=
      isRepeat_iff.mp (isLeftMaximal_iff.mp (isMaximalRepeat_iff.mp
        (isMaximalRepeat_of_netFreq_pos hpos)).1).1
    exact ⟨w, ⟨⟨mem_substrsOfLen_of_infix (isInfix_of_occ_pos (by omega)), hrep⟩, hpos⟩, rfl⟩

private theorem length_lt_of_no_repeat_len {S w : List α} {k : ℕ}
    (hno : ∀ u ∈ substrsOfLen S k, occList S u ≤ 1) (hpos : 1 ≤ netFreq S w) :
    w.length < k := by
  by_contra hge
  have hle : k ≤ w.length := by omega
  have hrep : 2 ≤ occ S w :=
    isRepeat_iff.mp (isLeftMaximal_iff.mp (isMaximalRepeat_iff.mp
      (isMaximalRepeat_of_netFreq_pos hpos)).1).1
  have hinf : w.take k <:+: S :=
    (List.take_prefix k w).isInfix.trans (isInfix_of_occ_pos (by omega))
  have htake_len : (w.take k).length = k := List.length_take_of_le hle
  have hmem : w.take k ∈ substrsOfLen S k := by
    have h1 := mem_substrsOfLen_of_infix hinf
    rwa [htake_len] at h1
  have h1 := hno (w.take k) hmem
  rw [← occ_eq_occList] at h1
  have h2 := occ_le_of_prefix (S := S) (List.take_prefix k w)
  omega

/-! ### Example 1 (`main.tex:398-427`) -/

/-- The string `S = ababbababcababbb$` from Example 1 (`main.tex:399`). -/
@[expose] def example1String : List Char :=
  "ababbababcababbb$".toList

/-- Verified positive net frequencies `NF^+(S)` for Example 1 (`main.tex:412`). -/
theorem example1_posNetFreq :
    posNetFreq example1String =
      {("bb".toList, 1), ("bab".toList, 1), ("abab".toList, 1), ("ababb".toList, 1)} := by
  have hno6 : ∀ u ∈ substrsOfLen example1String 6, occList example1String u ≤ 1 := by decide
  have h0 : posNetFreqOfLen example1String 0 = [] := by decide
  have h1 : posNetFreqOfLen example1String 1 = [] := by decide
  have h2 : posNetFreqOfLen example1String 2 = [("bb".toList, 1)] := by decide
  have h3 : posNetFreqOfLen example1String 3 = [("bab".toList, 1)] := by decide
  have h4 : posNetFreqOfLen example1String 4 = [("abab".toList, 1)] := by decide
  have h5 : posNetFreqOfLen example1String 5 = [("ababb".toList, 1)] := by decide
  ext ⟨w, k⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hm
    have hlt := length_lt_of_no_repeat_len hno6 (mem_posNetFreq_iff_netFreq_pos.mp hm).1
    have hml := mem_posNetFreqOfLen_iff.mpr hm
    interval_cases w.length
    · rw [h0] at hml; simp at hml
    · rw [h1] at hml; simp at hml
    · rw [h2] at hml; simp only [List.mem_singleton, Prod.mk.injEq] at hml; exact Or.inl hml
    · rw [h3] at hml
      simp only [List.mem_singleton, Prod.mk.injEq] at hml; exact Or.inr (Or.inl hml)
    · rw [h4] at hml
      simp only [List.mem_singleton, Prod.mk.injEq] at hml; exact Or.inr (Or.inr (Or.inl hml))
    · rw [h5] at hml
      simp only [List.mem_singleton, Prod.mk.injEq] at hml; exact Or.inr (Or.inr (Or.inr hml))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mem_posNetFreqOfLen_iff.mp
        (by change _ ∈ posNetFreqOfLen example1String 2; rw [h2]; simp)
    · exact mem_posNetFreqOfLen_iff.mp
        (by change _ ∈ posNetFreqOfLen example1String 3; rw [h3]; simp)
    · exact mem_posNetFreqOfLen_iff.mp
        (by change _ ∈ posNetFreqOfLen example1String 4; rw [h4]; simp)
    · exact mem_posNetFreqOfLen_iff.mp
        (by change _ ∈ posNetFreqOfLen example1String 5; rw [h5]; simp)

/-- Verified positive net frequencies `NF^+(bS)` after prepending `'b'` in Example 1
(`main.tex:426`). -/
theorem example1_cons_posNetFreq :
    posNetFreq ('b' :: example1String) =
      {("bb".toList, 1), ("ababb".toList, 2), ("babab".toList, 1)} := by
  have hno6 : ∀ u ∈ substrsOfLen ('b' :: example1String) 6,
      occList ('b' :: example1String) u ≤ 1 := by decide
  have h0 : posNetFreqOfLen ('b' :: example1String) 0 = [] := by decide
  have h1 : posNetFreqOfLen ('b' :: example1String) 1 = [] := by decide
  have h2 : posNetFreqOfLen ('b' :: example1String) 2 = [("bb".toList, 1)] := by decide
  have h3 : posNetFreqOfLen ('b' :: example1String) 3 = [] := by decide
  have h4 : posNetFreqOfLen ('b' :: example1String) 4 = [] := by decide
  have h5 : posNetFreqOfLen ('b' :: example1String) 5 =
      [("babab".toList, 1), ("ababb".toList, 2)] := by decide
  ext ⟨w, k⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hm
    have hlt := length_lt_of_no_repeat_len hno6 (mem_posNetFreq_iff_netFreq_pos.mp hm).1
    have hml := mem_posNetFreqOfLen_iff.mpr hm
    interval_cases w.length
    · rw [h0] at hml; simp at hml
    · rw [h1] at hml; simp at hml
    · rw [h2] at hml; simp only [List.mem_singleton, Prod.mk.injEq] at hml; exact Or.inl hml
    · rw [h3] at hml; simp at hml
    · rw [h4] at hml; simp at hml
    · rw [h5] at hml
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hml
      rcases hml with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mem_posNetFreqOfLen_iff.mp
        (by change _ ∈ posNetFreqOfLen ('b' :: example1String) 2; rw [h2]; simp)
    · exact mem_posNetFreqOfLen_iff.mp
        (by change _ ∈ posNetFreqOfLen ('b' :: example1String) 5; rw [h5]; simp)
    · exact mem_posNetFreqOfLen_iff.mp
        (by change _ ∈ posNetFreqOfLen ('b' :: example1String) 5; rw [h5]; simp)

end GeneralCombinatorics

end Papers.arxiv_2410_06837
