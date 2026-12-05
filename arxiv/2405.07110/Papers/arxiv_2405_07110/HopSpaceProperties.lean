module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2405_07110.HopOperator
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeRepresentation

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Connectivity and Quadratic Neighborhood Size of HOP Tree Space

This module formalizes Proposition 1(2)–(3) (`\label{prop:HOP_properties}`(2)–(3)) and
Equation (1) of Chauve, Colijn, and Zhang,
*A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`), under standard Lean
axioms:

1. **Connectivity (`Proposition 1(2)`, `\label{prop:HOP_properties}`(2))**:
   `caterpillarList`, `caterpillarRep`, and `hopGraph_connected`.
2. **Exact neighborhood characterization and quadratic bounds (`Proposition 1(3)`)**:
`validHopMoveSet`, `canonicalHopSet`, `hopNeighborhood`,
   `hopNeighborhood_card_eq`, `hopNeighborhood_card_lower`, and `hopNeighborhood_card_upper`.

## Source correspondence

- `results.tex` (`\label{ssec:HOP}`, lines 193–232):
  - `\label{prop:HOP_properties}`(2): `caterpillarRep`, `hopGraph_connected`.
  - `\label{prop:HOP_properties}`(3) & `\label{eq:HOP_ngb}`: `validHopMoveSet`,
    `hopNeighborhood_card_eq`, `hopNeighborhood_card_lower`, `hopNeighborhood_card_upper`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 4. Connectedness of the HOP Space Graph (Proposition 1.(2)) -/

section HopConnected

/-- Canonical caterpillar tree representation `(1, 2, 1, 3, 2, ..., n, n - 1, n)` on `n` taxa
(`results.tex`, line 209). -/
def caterpillarList : ℕ → List ℕ
  | 0 => []
  | 1 => [1, 1]
  | m + 2 => (caterpillarList (m + 1)).dropLast ++ [m + 2, m + 1, m + 2]

theorem caterpillarList_length {n : ℕ} (hn : 1 ≤ n) : (caterpillarList n).length = 2 * n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [caterpillarList]
    simp only [List.length_append, List.length_dropLast, List.length_cons, List.length_nil, ih]
    omega

theorem caterpillarList_dropLast_concat {n : ℕ} (hn : 1 ≤ n) :
    (caterpillarList n).dropLast ++ [n] = caterpillarList n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm _ =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_eq_add_one]
    rw [caterpillarList, List.dropLast_append_of_ne_nil (by simp)]
    simp

theorem caterpillarList_dropLast_succ {k : ℕ} (hk : 1 ≤ k) :
    (caterpillarList (k + 1)).dropLast = (caterpillarList k).dropLast ++ [k + 1, k] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [caterpillarList, List.dropLast_append_of_ne_nil (by simp)]
  rfl

theorem caterpillarList_mem_le {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ caterpillarList n) :
    1 ≤ x ∧ x ≤ n := by
  induction n, hn using Nat.le_induction with
  | base => simp [caterpillarList] at hx; omega
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [caterpillarList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h1 | h2 | h3 | h4
    · have := ih (List.mem_of_mem_dropLast h1); omega
    · omega
    · omega
    · omega

theorem caterpillarList_count {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (caterpillarList n).count i = 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hi_eq : i = 1 := by omega
    subst hi_eq; decide
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_eq_add_one] at ih hin ⊢
    have hcount_eq : (caterpillarList (d + 2)).count i =
        (caterpillarList (d + 1)).count i + [d + 2, d + 2].count i := by
      have hperm : (caterpillarList (d + 2)).Perm
          (caterpillarList (d + 1) ++ [d + 2, d + 2]) := by
        have h1 : (caterpillarList (d + 2)).Perm
            ((caterpillarList (d + 1)).dropLast ++ (d + 1) :: (d + 2) :: [d + 2]) := by
          dsimp only [caterpillarList]
          exact List.Perm.append_left _ (List.Perm.swap (d + 1) (d + 2) [d + 2])
        have h2 : (caterpillarList (d + 1)).dropLast ++ (d + 1) :: (d + 2) :: [d + 2] =
            caterpillarList (d + 1) ++ [d + 2, d + 2] := by
          rw [← caterpillarList_dropLast_concat (by omega : 1 ≤ d + 1), List.append_assoc]; simp
        rwa [h2] at h1
      rw [hperm.count_eq, List.count_append]
    rw [hcount_eq]
    by_cases hid : i ≤ d + 1
    · have h0 : [d + 2, d + 2].count i = 0 := by simp [List.count_cons]; omega
      rw [ih hid, h0]
    · have heq : i = d + 2 := by omega
      have h0 : (caterpillarList (d + 1)).count i = 0 :=
        List.count_eq_zero.mpr (fun hm' ↦ by have := caterpillarList_mem_le (by omega) hm'; omega)
      subst heq; rw [h0]; simp

theorem caterpillarList_getElem_zero {n : ℕ} (hn : 1 ≤ n) :
    (caterpillarList n)[0]? = some 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_eq_add_one] at ih ⊢
    have hlen : (caterpillarList (d + 1)).length = 2 * (d + 1) :=
      caterpillarList_length (by omega)
    have h0 : (caterpillarList (d + 1))[0]'(by omega) = 1 := by
      have h := ih
      rw [List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    rw [caterpillarList, List.getElem?_eq_getElem (by simp [List.length_dropLast, hlen]),
      List.getElem_append_left (by simp [List.length_dropLast, hlen]; omega),
      List.getElem_dropLast, h0]

theorem caterpillarList_firstIdx_secondIdx {n : ℕ} (hn : 1 ≤ n) :
    (∀ i, 1 ≤ i → i ≤ n → firstIdx (caterpillarList n) i = if i = 1 then 0 else 2 * i - 3) ∧
    (∀ i, 1 ≤ i → i ≤ n →
      secondIdx (caterpillarList n) i = if i = n then 2 * n - 1 else 2 * i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun i hi1 hin ↦ ?_, fun i hi1 hin ↦ ?_⟩
    · have hi_eq : i = 1 := by omega
      subst hi_eq; rfl
    · have hi_eq : i = 1 := by omega
      subst hi_eq; rfl
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨ihf, ihs⟩ := ih
    simp only [Nat.succ_eq_add_one, Nat.add_assoc] at ihf ihs ⊢
    have hlen_prev : (caterpillarList (d + 1)).length = 2 * (d + 1) :=
      caterpillarList_length (by omega)
    have hlen_dl : ((caterpillarList (d + 1)).dropLast).length = 2 * d + 1 := by
      rw [List.length_dropLast, hlen_prev]; omega
    have hlen_cur : (caterpillarList (d + 2)).length = 2 * (d + 2) :=
      caterpillarList_length (by omega)
    have hget_dl : ∀ p (hp : p < 2 * d + 1),
        (caterpillarList (d + 2))[p]'(by omega) =
          (caterpillarList (d + 1))[p]'(by omega) := by
      intro p hp
      simp only [caterpillarList]
      rw [List.getElem_append_left (by simp only [List.length_dropLast]; omega),
        List.getElem_dropLast]
    have hpair : ∀ i, 1 ≤ i → i ≤ d + 2 →
        firstIdx (caterpillarList (d + 2)) i = (if i = 1 then 0 else 2 * i - 3) ∧
        secondIdx (caterpillarList (d + 2)) i = (if i = d + 2 then 2 * (d + 2) - 1 else 2 * i) := by
      intro i hi1 hin
      refine firstIdx_eq_and_secondIdx_eq_of_getElem
        (caterpillarList_count (by omega) hi1 hin)
        (by split_ifs <;> omega)
        (by rw [hlen_cur]; split_ifs <;> omega) ?_ ?_
      · by_cases hid : i ≤ d + 1
        · have hf_prev := ihf i hi1 hid
          have hflt : (if i = 1 then 0 else 2 * i - 3) < 2 * d + 1 := by split_ifs <;> omega
          have h1 := getElem_firstIdx (v := caterpillarList (d + 1)) (x := i)
            (List.count_pos_iff.mp (by rw [caterpillarList_count (by omega) hi1 hid]; omega))
          rw [hget_dl _ hflt]
          simp only [hf_prev] at h1
          exact h1
        · have heq : i = d + 2 := by omega
          subst heq
          have hif : (if d + 2 = 1 then 0 else 2 * (d + 2) - 3) = 2 * d + 1 := by
            split_ifs <;> omega
          simp only [hif, caterpillarList]
          rw [List.getElem_append_right (by simp only [List.length_dropLast]; omega)]
          have hidx : 2 * d + 1 - ((caterpillarList (d + 1)).dropLast).length = 0 := by
            simp only [List.length_dropLast, hlen_prev]; omega
          simp only [hidx, List.getElem_cons_zero]
      · by_cases hid1 : i ≤ d
        · have hs_prev := ihs i hi1 (by omega)
          rw [ite_eq_right (by omega : ¬(i = d + 1))] at hs_prev
          split_ifs <;> try omega
          have hslt : 2 * i < 2 * d + 1 := by omega
          have h1 := getElem_secondIdx (v := caterpillarList (d + 1)) (x := i)
            (by rw [caterpillarList_count (by omega) hi1 (by omega)])
          rw [hget_dl _ hslt]
          simp only [hs_prev] at h1
          exact h1
        · by_cases hid2 : i = d + 1
          · subst hid2
            split_ifs <;> try omega
            simp only [caterpillarList]
            rw [List.getElem_append_right (by simp only [List.length_dropLast, hlen_prev]; omega)]
            simp only [List.length_dropLast, hlen_prev]
            have hidx : 2 * (d + 1) - (2 * (d + 1) - 1) = 1 := by omega
            simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
          · have heq : i = d + 2 := by omega
            subst heq
            split_ifs <;> try omega
            simp only [caterpillarList]
            rw [List.getElem_append_right (by simp only [List.length_dropLast, hlen_prev]; omega)]
            simp only [List.length_dropLast, hlen_prev]
            have hidx : 2 * (d + 2) - 1 - (2 * (d + 1) - 1) = 2 := by omega
            simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    exact ⟨fun i hi1 hin ↦ (hpair i hi1 hin).1, fun i hi1 hin ↦ (hpair i hi1 hin).2⟩

theorem isTreeRepresentation_caterpillarList {n : ℕ} (hn : 1 ≤ n) :
    IsTreeRepresentation n (caterpillarList n) := by
  obtain ⟨hf, hs⟩ := caterpillarList_firstIdx_secondIdx hn
  refine ⟨caterpillarList_length hn, fun i hi1 hin ↦ caterpillarList_count hn hi1 hin,
    caterpillarList_getElem_zero hn, ?_, ?_⟩
  · intro i hi2 hin
    rw [hf i (by omega) hin, hs (i - 1) (by omega) (by omega)]
    split_ifs <;> omega
  · intro i hi2 hin
    rw [hs (i - 1) (by omega) (by omega), hs i (by omega) hin]
    split_ifs <;> omega

/-- The canonical caterpillar tree representation on `n` taxa (`1 ≤ n`). -/
def caterpillarRep (n : ℕ) (hn : 1 ≤ n) : TreeRepresentation n :=
  ⟨caterpillarList n, isTreeRepresentation_caterpillarList hn⟩

theorem hop_reachable_of_hop {n j k : ℕ} {u v : TreeRepresentation n}
    (hval : IsValidHop u.1 j k) (heq : u.hop j k hval = v) :
    (hopGraph n).Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨huv, j, k, hval, heq⟩

theorem hopMove_take_of_le {l : List ℕ} {j k : ℕ} (hk : k ≤ j) (hj : j < l.length) :
    (hopMove l j k).take (k + 1) = l.take k ++ [l[j]'hj] := by
  rw [hopMove_def]; dsimp only; rw [hopTargetPos_def]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), List.eraseIdx_eq_take_drop_succ,
    List.getElem?_eq_getElem hj, Option.toList_some,
    List.take_append_of_le_length (by
      rw [List.length_append, List.length_take, List.length_singleton,
        List.length_append, List.length_take, List.length_drop]; omega),
    List.take_of_length_le (by
      rw [List.length_append, List.length_take, List.length_singleton,
        List.length_append, List.length_take, List.length_drop]; omega),
    List.take_append_of_le_length (by rw [List.length_take]; omega),
    List.take_take, Nat.min_eq_left hk]

theorem hopMove_take_of_lt {l : List ℕ} {j k : ℕ} (hjk : j < k) (hj : j < l.length) :
    (hopMove l j k).take j = l.take j := by
  rw [hopMove_def]; dsimp only; rw [hopTargetPos_def]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hjk (by omega)), List.eraseIdx_eq_take_drop_succ,
    List.getElem?_eq_getElem hj, Option.toList_some,
    List.take_append,
    show j - (List.take (k - 1) (List.take j l ++ List.drop (j + 1) l) ++ [l[j]'hj]).length =
      0 by
      rw [List.length_append, List.length_take, List.length_singleton, List.length_append,
        List.length_take, List.length_drop]; omega,
    List.take_zero, List.append_nil, List.take_append,
    show j - (List.take (k - 1) (List.take j l ++ List.drop (j + 1) l)).length = 0 by
      rw [List.length_take, List.length_append, List.length_take, List.length_drop]; omega,
    List.take_zero, List.append_nil, List.take_take, Nat.min_eq_left (by omega : j ≤ k - 1),
    List.take_append,
    show j - (List.take j l).length = 0 by rw [List.length_take]; omega,
    List.take_zero, List.append_nil, List.take_take, Nat.min_self]

private theorem getElem_hop_ne {n j k m : ℕ} (v : TreeRepresentation n) (hval : IsValidHop v.1 j k)
    (hm_lt : m < (v.hop j k hval).1.length) (hm_ne : m ≠ hopTargetPos j k) :
    (v.hop j k hval).1[m]'hm_lt =
      v.1[unshiftIdx j (hopTargetPos j k) m]'(by
        have hlen : (v.hop j k hval).1.length = v.1.length := hopMove_length v.1 j k
        have hlen_v : v.1.length = 2 * n := v.length_eq
        have hj := (isValidHop_iff.mp hval).1
        have hk := (isValidHop_iff.mp hval).2.2.2.2
        have hsk := v.secondIdx_lt_length' (i := v.1[j]'hj - 1)
          (by
            by_contra h0; have hx1 : v.1[j]'hj = 1 := by
              obtain ⟨h1, _⟩ := (v.mem_iff).mp (List.getElem_mem hj); omega
            have hfj := (occAt_eq_one_iff hj).mp (isValidHop_iff.mp hval).2.2.1
            have := v.firstIdx_one; rw [← hx1, hfj] at this
            have := (isValidHop_iff.mp hval).2.1; omega)
          (by obtain ⟨_, h2⟩ := (v.mem_iff).mp (List.getElem_mem hj); omega)
        dsimp only [unshiftIdx_def, hopTargetPos_def]; split_ifs <;> omega) := by
  have hj := (isValidHop_iff.mp hval).1
  have hlen_v : v.1.length = 2 * n := v.length_eq
  have hk_le : k ≤ v.1.length := by
    have hk := (isValidHop_iff.mp hval).2.2.2.2
    have hsk := v.secondIdx_lt_length' (i := v.1[j]'hj - 1)
      (by
        by_contra h0; have hx1 : v.1[j]'hj = 1 := by
          obtain ⟨h1, _⟩ := (v.mem_iff).mp (List.getElem_mem hj); omega
        have hfj := (occAt_eq_one_iff hj).mp (isValidHop_iff.mp hval).2.2.1
        have := v.firstIdx_one; rw [← hx1, hfj] at this
        have := (isValidHop_iff.mp hval).2.1; omega)
      (by obtain ⟨_, h2⟩ := (v.mem_iff).mp (List.getElem_mem hj); omega)
    omega
  have hm_lt' : m < v.1.length := by
    have hlen : (v.hop j k hval).1.length = v.1.length := hopMove_length v.1 j k; omega
  exact getElem_hopMove_ne hj hk_le hm_lt' hm_ne

theorem caterpillar_extend_step {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (v : TreeRepresentation n)
    (hpref : v.1.take (2 * k - 1) = (caterpillarList k).dropLast) :
    ∃ w : TreeRepresentation n,
      w.1.take (2 * k + 1) = (caterpillarList (k + 1)).dropLast ∧
      (hopGraph n).Reachable v w := by
  have hdl_len : ((caterpillarList k).dropLast).length = 2 * k - 1 := by
    rw [List.length_dropLast, caterpillarList_length hk1]
  have hdl_mem_le : ∀ x ∈ (caterpillarList k).dropLast, x ≤ k := fun x hx ↦
    (caterpillarList_mem_le hk1 (List.mem_of_mem_dropLast hx)).2
  have hfk1_ge : 2 * k - 1 ≤ firstIdx v.1 (k + 1) := by
    by_contra hlt
    have hflt : firstIdx v.1 (k + 1) < (v.1.take (2 * k - 1)).length := by
      rw [hpref, hdl_len]; omega
    have hmem : k + 1 ∈ (caterpillarList k).dropLast := by
      rw [← hpref]
      have h1 : (v.1.take (2 * k - 1))[firstIdx v.1 (k + 1)]'hflt = k + 1 := by
        rw [List.getElem_take]
        exact getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, by omega⟩)
      exact h1 ▸ List.getElem_mem hflt
    have := hdl_mem_le (k + 1) hmem; omega
  have hfk1_lt_sk : firstIdx v.1 (k + 1) < secondIdx v.1 k :=
    v.firstIdx_lt_secondIdx_pred (by omega) (by omega)
  have hval1 : IsValidHop v.1 (firstIdx v.1 (k + 1)) (2 * k - 1) := by
    rw [isValidHop_iff]
    refine ⟨by rw [v.length_eq]; exact v.firstIdx_lt_length' (by omega) (by omega),
      by omega,
      occAt_firstIdx ((v.mem_iff).mpr ⟨by omega, by omega⟩),
      by omega, ?_⟩
    have hget := getElem_firstIdx (v := v.1) (x := k + 1) ((v.mem_iff).mpr ⟨by omega, by omega⟩)
    rw [hget, Nat.add_sub_cancel]; omega
  let v₁ := v.hop (firstIdx v.1 (k + 1)) (2 * k - 1) hval1
  have hv₁_pref : v₁.1.take (2 * k) = (caterpillarList k).dropLast ++ [k + 1] := by
    have htake := hopMove_take_of_le (l := v.1) hfk1_ge
      (by rw [v.length_eq]; exact v.firstIdx_lt_length' (by omega) (by omega))
    rw [show 2 * k - 1 + 1 = 2 * k by omega, hpref,
      getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, by omega⟩)] at htake
    exact htake
  have hr_v_v₁ : (hopGraph n).Reachable v v₁ := hop_reachable_of_hop hval1 rfl
  suffices hphase2 : ∀ (d : ℕ) (w : TreeRepresentation n),
      w.1.take (2 * k) = (caterpillarList k).dropLast ++ [k + 1] →
      secondIdx w.1 k - 2 * k = d →
      ∃ w' : TreeRepresentation n,
        w'.1.take (2 * k + 1) = (caterpillarList (k + 1)).dropLast ∧
        (hopGraph n).Reachable w w' by
    obtain ⟨w', hw'_pref, hr_v₁_w'⟩ :=
      hphase2 (secondIdx v₁.1 k - 2 * k) v₁ hv₁_pref rfl
    exact ⟨w', hw'_pref, hr_v_v₁.trans hr_v₁_w'⟩
  intro d; induction d with
  | zero =>
    intro w hw_pref hd0
    have hsk_ge : 2 * k ≤ secondIdx w.1 k := by
      by_contra hlt
      have hcnt_take : (w.1.take (2 * k)).count k = 1 := by
        rw [hw_pref, List.count_append, List.count_singleton]
        have hif : (if (k + 1 == k) = true then 1 else 0) = 0 := by simp
        rw [hif]
        have hcat_cnt : ((caterpillarList k).dropLast ++ [k]).count k = 2 := by
          rw [caterpillarList_dropLast_concat hk1]; exact caterpillarList_count hk1 hk1 le_rfl
        rw [List.count_append, List.count_singleton_self] at hcat_cnt; omega
      have hfk_lt : firstIdx w.1 k < 2 * k := by
        have := firstIdx_lt_secondIdx w.1 k; omega
      have hsk_lt : secondIdx w.1 k < (w.1.take (2 * k)).length := by
        rw [List.length_take, w.length_eq, Nat.min_eq_left (by omega)]; omega
      have h2 := two_le_count_of_getElem_eq (i := firstIdx w.1 k) (j := secondIdx w.1 k)
        (firstIdx_lt_secondIdx w.1 k) hsk_lt
        (by rw [List.getElem_take, List.getElem_take,
          getElem_firstIdx ((w.mem_iff).mpr ⟨hk1, by omega⟩),
          getElem_secondIdx (by rw [w.count_eq_two hk1 (by omega)])])
      rw [List.getElem_take (h := hsk_lt),
        getElem_secondIdx (by rw [w.count_eq_two hk1 (by omega)])] at h2
      omega
    have hsk_eq : secondIdx w.1 k = 2 * k := by omega
    have hsk_lt_w : 2 * k < w.1.length := by rw [w.length_eq]; omega
    have hw_2k : w.1[2 * k]'hsk_lt_w = k := by
      have h1 := getElem_secondIdx (v := w.1) (x := k) (by rw [w.count_eq_two hk1 (by omega)])
      simp only [hsk_eq] at h1; exact h1
    refine ⟨w, ?_, SimpleGraph.Reachable.refl w⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hsk_lt_w, Option.toList_some, hw_2k, hw_pref,
      caterpillarList_dropLast_succ hk1, List.append_assoc, List.cons_append, List.nil_append]
  | succ d' ih =>
    intro w hw_pref hd
    have h2k_lt_sk : 2 * k < secondIdx w.1 k := by omega
    have h2k_lt_w : 2 * k < w.1.length := by rw [w.length_eq]; omega
    set y := w.1[2 * k]'h2k_lt_w
    obtain ⟨hy1, hyn⟩ := (w.mem_iff).mp (List.getElem_mem h2k_lt_w)
    have htake_le : ∀ r (hr : r < 2 * k), w.1[r]'(by omega) ≤ k + 1 := by
      intro r hr
      have hr' : r < (w.1.take (2 * k)).length := by rw [hw_pref]; simp [hdl_len]; omega
      have hmem : w.1[r]'(by omega) ∈ (caterpillarList k).dropLast ++ [k + 1] := by
        rw [← hw_pref, ← List.getElem_take]; exact List.getElem_mem hr'
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · have := hdl_mem_le _ h1; omega
      · omega
    have hfk_lt : firstIdx w.1 k < 2 * k := by
      have hcnt_dl : ((caterpillarList k).dropLast).count k = 1 := by
        have hcat := caterpillarList_count hk1 hk1 le_rfl
        rw [← caterpillarList_dropLast_concat hk1, List.count_append,
          List.count_singleton_self] at hcat
        omega
      have hk_mem : k ∈ w.1.take (2 * k) := by
        rw [hw_pref, List.mem_append]; exact Or.inl (List.count_pos_iff.mp (by omega))
      have hfk_t_lt : firstIdx (w.1.take (2 * k)) k < (w.1.take (2 * k)).length :=
        firstIdx_lt_length hk_mem
      have hfk_t_lt2k : firstIdx (w.1.take (2 * k)) k < 2 * k := by
        rw [List.length_take, w.length_eq] at hfk_t_lt; omega
      have hle := firstIdx_le_of_getElem (v := w.1) (j := firstIdx (w.1.take (2 * k)) k)
        (by omega)
      have hget_t : w.1[firstIdx (w.1.take (2 * k)) k]'(by omega) = k := by
        have h1 := getElem_firstIdx hk_mem; rwa [List.getElem_take] at h1
      rw [hget_t] at hle; omega
    have hy_ge_k2 : k + 2 ≤ y := by
      by_contra hlt
      by_cases hy_eq_k : y = k
      · have hsk_lt_w : secondIdx w.1 k < w.1.length := by
          rw [w.length_eq]; exact w.secondIdx_lt_length' hk1 (by omega)
        have hfk_eq := getElem_firstIdx (v := w.1) (x := k) ((w.mem_iff).mpr ⟨hk1, by omega⟩)
        have hsk_eq := getElem_secondIdx (v := w.1) (x := k) (by rw [w.count_eq_two hk1 (by omega)])
        have h3 := three_le_count_of_getElem_eq hfk_lt h2k_lt_sk hsk_lt_w
          (hfk_eq.trans hsk_eq.symm) (hy_eq_k.trans hsk_eq.symm)
        rw [hsk_eq, w.count_eq_two hk1 (by omega)] at h3; omega
      · by_cases hy_eq_k1 : y = k + 1
        · have h2k1_lt : 2 * k - 1 < (w.1.take (2 * k)).length := by
            rw [hw_pref]; simp [hdl_len]
          have hw_2k1 : w.1[2 * k - 1]'(by omega) = k + 1 := by
            rw [← List.getElem_take (h := h2k1_lt)]
            simp only [hw_pref]
            rw [List.getElem_append_right (by omega)]
            have : 2 * k - 1 - ((caterpillarList k).dropLast).length = 0 := by omega
            simp only [this, List.getElem_cons_zero]
          have hsk1_lt_w : secondIdx w.1 (k + 1) < w.1.length := by
            rw [w.length_eq]; exact w.secondIdx_lt_length' (by omega) (by omega)
          have hsk1_eq := getElem_secondIdx (v := w.1) (x := k + 1)
            (by rw [w.count_eq_two (by omega) (by omega)])
          have hmono := w.secondIdx_mono hk1 (by omega : k < k + 1) (by omega : k + 1 ≤ n)
          have h3 := three_le_count_of_getElem_eq (by omega : 2 * k - 1 < 2 * k)
            (by omega : 2 * k < secondIdx w.1 (k + 1)) hsk1_lt_w
            (hw_2k1.trans hsk1_eq.symm) (hy_eq_k1.trans hsk1_eq.symm)
          rw [hsk1_eq, w.count_eq_two (by omega) (by omega)] at h3; omega
        · have hy_lt_k : y < k := by omega
          have hcnt_take : (w.1.take (2 * k)).count y = 2 := by
            rw [hw_pref, List.count_append, List.count_singleton]
            have hif : (if (k + 1 == y) = true then 1 else 0) = 0 := by simp; omega
            rw [hif, Nat.add_zero]
            have hcat := caterpillarList_count hk1 hy1 (by omega : y ≤ k)
            rw [← caterpillarList_dropLast_concat hk1, List.count_append,
              List.count_singleton] at hcat
            have hif2 : (if (k == y) = true then 1 else 0) = 0 := by simp; omega
            rw [hif2, Nat.add_zero] at hcat
            exact hcat
          have hcnt_succ : (w.1.take (2 * k + 1)).count y = 3 := by
            rw [List.take_add_one, List.getElem?_eq_getElem h2k_lt_w, Option.toList_some,
              List.count_append, List.count_singleton_self, hcnt_take]
          have hle_cnt : (w.1.take (2 * k + 1)).count y ≤ w.1.count y :=
            (List.take_sublist (2 * k + 1) w.1).count_le y
          rw [hcnt_succ, w.count_eq_two hy1 hyn] at hle_cnt; omega
    have hfy_eq : firstIdx w.1 y = 2 * k := by
      apply Nat.le_antisymm
      · exact firstIdx_le_of_getElem h2k_lt_w
      · by_contra hlt
        have hg := getElem_firstIdx ((w.mem_iff).mpr ⟨hy1, hyn⟩)
        have hle := htake_le (firstIdx w.1 y) (by omega)
        rw [hg] at hle; omega
    have hocc_2k : occAt w.1 (2 * k) = 1 := by
      rw [occAt_eq_one_iff h2k_lt_w]; exact hfy_eq
    have hsk_lt_sy1 : secondIdx w.1 k < secondIdx w.1 (y - 1) :=
      w.secondIdx_mono hk1 (by omega : k < y - 1) (by omega)
    have h2k_lt_sy1 : 2 * k < secondIdx w.1 (y - 1) := by omega
    have hval2 : IsValidHop w.1 (2 * k) (secondIdx w.1 (y - 1)) := by
      rw [isValidHop_iff]
      refine ⟨h2k_lt_w, by omega, hocc_2k, by omega, ?_⟩
      change secondIdx w.1 (y - 1) ≤ secondIdx w.1 (y - 1); exact le_rfl
    let w' := w.hop (2 * k) (secondIdx w.1 (y - 1)) hval2
    have hw'_pref : w'.1.take (2 * k) = (caterpillarList k).dropLast ++ [k + 1] := by
      dsimp only [w', TreeRepresentation.hop_def]
      rw [hopMove_take_of_lt h2k_lt_sy1 h2k_lt_w, hw_pref]
    have hsk_new : secondIdx w'.1 k = secondIdx w.1 k - 1 := by
      have hsk_lt_w' : secondIdx w.1 k - 1 < w'.1.length := by
        rw [w'.length_eq]; have := w.secondIdx_lt_length' hk1 (by omega); omega
      have hfk_ne : firstIdx w.1 k ≠ 2 * k := fun heq ↦ by
        have hg := getElem_firstIdx ((w.mem_iff).mpr ⟨hk1, by omega⟩); simp only [heq] at hg; omega
      have hfk_get : w'.1[firstIdx w.1 k]'(by
          rw [w'.length_eq]; exact w.firstIdx_lt_length' hk1 (by omega)) = k := by
        rw [getElem_hop_ne w hval2 _ (by dsimp only [hopTargetPos_def]; split_ifs <;> omega)]
        have hush : unshiftIdx (2 * k) (hopTargetPos (2 * k) (secondIdx w.1 (y - 1)))
            (firstIdx w.1 k) = firstIdx w.1 k := by
          dsimp only [unshiftIdx_def, hopTargetPos_def]; split_ifs <;> omega
        simp only [hush]; exact getElem_firstIdx ((w.mem_iff).mpr ⟨hk1, by omega⟩)
      have hsk_get : w'.1[secondIdx w.1 k - 1]'hsk_lt_w' = k := by
        rw [getElem_hop_ne w hval2 hsk_lt_w'
          (by dsimp only [hopTargetPos_def]; split_ifs <;> omega)]
        have hush : unshiftIdx (2 * k) (hopTargetPos (2 * k) (secondIdx w.1 (y - 1)))
            (secondIdx w.1 k - 1) = secondIdx w.1 k := by
          dsimp only [unshiftIdx_def, hopTargetPos_def]; split_ifs <;> omega
        simp only [hush]; exact getElem_secondIdx (by rw [w.count_eq_two hk1 (by omega)])
      exact (firstIdx_eq_and_secondIdx_eq_of_getElem
        (w'.count_eq_two hk1 (by omega)) (by omega) hsk_lt_w' hfk_get hsk_get).2
    obtain ⟨w'', hw''_pref, hr_w'_w''⟩ := ih w' hw'_pref (by omega)
    exact ⟨w'', hw''_pref, (hop_reachable_of_hop hval2 rfl).trans hr_w'_w''⟩

/-- **Proposition 1.(2)** (`\label{prop:HOP_properties}`, `results.tex` lines 197 & 209–210):
for any fixed taxa ordering (`1 ≤ n`), the HOP tree space graph `hopGraph n` is connected. -/
theorem hopGraph_connected {n : ℕ} (hn : 1 ≤ n) : (hopGraph n).Connected := by
  have hreach : ∀ v : TreeRepresentation n, (hopGraph n).Reachable v (caterpillarRep n hn) := by
    intro v
    have hind : ∀ k, 1 ≤ k → k ≤ n →
        ∃ w : TreeRepresentation n,
          w.1.take (2 * k - 1) = (caterpillarList k).dropLast ∧
          (hopGraph n).Reachable v w := by
      intro k hk1 hkn
      induction k, hk1 using Nat.le_induction with
      | base =>
        refine ⟨v, ?_, SimpleGraph.Reachable.refl v⟩
        have hlen : 1 ≤ v.1.length := by rw [v.length_eq]; omega
        rw [show 2 * 1 - 1 = 0 + 1 by rfl, List.take_add_one, List.take_zero,
          List.getElem?_eq_getElem hlen, Option.toList_some, v.getElem_zero]; rfl
      | succ m hm ih =>
        obtain ⟨w, hw_pref, hr_vw⟩ := ih (by omega)
        obtain ⟨w', hw'_pref, hr_ww'⟩ := caterpillar_extend_step hm hkn w hw_pref
        exact ⟨w', hw'_pref, hr_vw.trans hr_ww'⟩
    obtain ⟨w, hw_pref, hr_vw⟩ := hind n hn le_rfl
    have hw_eq : w = caterpillarRep n hn := by
      ext1
      have hlen_w : w.1.length = 2 * n := w.length_eq
      have hlen_c : (caterpillarRep n hn).1.length = 2 * n := (caterpillarRep n hn).length_eq
      have hlast_w : w.1[2 * n - 1]'(by omega) = n := by
        have h1 := getElem_secondIdx (v := w.1) (x := n) (by rw [w.count_eq_two hn le_rfl])
        simp only [w.secondIdx_last] at h1; exact h1
      have hlast_c : (caterpillarRep n hn).1[2 * n - 1]'(by omega) = n := by
        have h1 := getElem_secondIdx (v := (caterpillarRep n hn).1) (x := n)
          (by rw [(caterpillarRep n hn).count_eq_two hn le_rfl])
        simp only [(caterpillarRep n hn).secondIdx_last] at h1; exact h1
      have htake_c : (caterpillarRep n hn).1.take (2 * n - 1) = (caterpillarList n).dropLast := by
        dsimp only [caterpillarRep]; rw [List.dropLast_eq_take, caterpillarList_length hn]
      have hsplit_w : w.1 = w.1.take (2 * n - 1) ++ [w.1[2 * n - 1]'(by omega)] := by
        have := List.take_append_drop (2 * n - 1) w.1
        have hdrop : w.1.drop (2 * n - 1) = [w.1[2 * n - 1]'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
        rw [← hdrop, this]
      have hsplit_c : (caterpillarRep n hn).1 =
          (caterpillarRep n hn).1.take (2 * n - 1) ++
            [(caterpillarRep n hn).1[2 * n - 1]'(by omega)] := by
        have := List.take_append_drop (2 * n - 1) (caterpillarRep n hn).1
        have hdrop : (caterpillarRep n hn).1.drop (2 * n - 1) =
            [(caterpillarRep n hn).1[2 * n - 1]'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
        rw [← hdrop, this]
      rw [hsplit_w, hsplit_c, hw_pref, htake_c, hlast_w, hlast_c]
    rwa [hw_eq] at hr_vw
  exact { preconnected := fun u v ↦ (hreach u).trans (hreach v).symm,
          nonempty := ⟨caterpillarRep n hn⟩ }

end HopConnected

/-! ### 5. Exact HOP Neighborhood and Quadratic Size Bounds (Proposition 1.(3)) -/

section HopNeighborhood

instance decidableIsValidHop (v : List ℕ) (j k : ℕ) : Decidable (IsValidHop v j k) := by
  rw [isValidHop_iff]; infer_instance

/-- The move set `\label{eq:HOP_ngb}` (`results.tex`, lines 224–230) in 0-based indexing,
excluding `k ∈ {j, j + 1, j + 2}`. -/
def validHopMoveSet {n : ℕ} (v : TreeRepresentation n) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 (2 * n) ×ˢ Finset.Ico 1 (2 * n)).filter (fun p ↦
    occAt v.1 p.1 = 1 ∧
    p.2 ≤ secondIdx v.1 (v.1.getD p.1 0 - 1) ∧
    p.2 ≠ p.1 ∧ p.2 ≠ p.1 + 1 ∧ p.2 ≠ p.1 + 2)

/-- All nontrivial valid HOP index pairs `(j, k)` (`k ∉ {j, j + 1}`) for `v`. -/
def allNontrivialHopSet {n : ℕ} (v : TreeRepresentation n) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 (2 * n) ×ˢ Finset.Ico 1 (2 * n)).filter (fun p ↦
    IsValidHop v.1 p.1 p.2 ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1 + 1)

/-- Duplicate adjacent-swap HOP pairs `(j, j + 2)` where position `j + 1` is also a first
occurrence (`occAt v.1 (j + 1) = 1`), which produce the same vector as `(j + 1, j)`
(`results.tex`, lines 218–220). -/
def dupSwapSet {n : ℕ} (v : TreeRepresentation n) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 (2 * n)).filter (fun j ↦
    IsValidHop v.1 j (j + 2) ∧ occAt v.1 (j + 1) = 1)).image (fun j ↦ (j, j + 2))

/-- Canonical HOP move set obtained by removing duplicate `(j, j + 2)` adjacent-swap pairs. -/
def canonicalHopSet {n : ℕ} (v : TreeRepresentation n) : Finset (ℕ × ℕ) :=
  allNontrivialHopSet v \ dupSwapSet v

/-- The HOP neighborhood of `v` in `hopGraph n`. -/
def hopNeighborhood {n : ℕ} (v : TreeRepresentation n) : Finset (TreeRepresentation n) :=
  (allNontrivialHopSet v).image (fun p ↦
    if h : IsValidHop v.1 p.1 p.2 then v.hop p.1 p.2 h else v)

theorem mem_allNontrivialHopSet_iff {n : ℕ} (v : TreeRepresentation n) (p : ℕ × ℕ) :
    p ∈ allNontrivialHopSet v ↔ IsValidHop v.1 p.1 p.2 ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1 + 1 := by
  simp only [allNontrivialHopSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩⟩
  · exact (isValidHop_iff.mp h.1).2.1
  · rw [← v.length_eq]; exact (isValidHop_iff.mp h.1).1
  · exact (isValidHop_iff.mp h.1).2.2.2.1
  · obtain ⟨hj, hj1, hocc, _, hk2⟩ := isValidHop_iff.mp h.1
    obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj)
    have hfj := (occAt_eq_one_iff hj).mp hocc
    have hx2 : 2 ≤ v.1[p.1]'hj := by
      by_contra hlt; have hx1' : v.1[p.1]'hj = 1 := by omega
      have := v.firstIdx_one; rw [← hx1', hfj] at this; omega
    have := v.secondIdx_lt_length' (i := v.1[p.1]'hj - 1) (by omega) (by omega); omega

theorem validHopMoveSet_subset_allNontrivialHopSet {n : ℕ} (v : TreeRepresentation n) :
    validHopMoveSet v ⊆ allNontrivialHopSet v := by
  intro p hp
  simp only [validHopMoveSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
  rw [mem_allNontrivialHopSet_iff, isValidHop_iff]
  have hj : p.1 < v.1.length := by rw [v.length_eq]; exact hp.1.1.2
  have hgetd : v.1.getD p.1 0 = v.1[p.1]'hj := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  refine ⟨⟨hj, hp.1.1.1, hp.2.1, hp.1.2.1, ?_⟩, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have h2 := hp.2.2.1; rwa [hgetd] at h2

theorem mem_hopNeighborhood_iff {n : ℕ} (v u : TreeRepresentation n) :
    u ∈ hopNeighborhood v ↔ (hopGraph n).Adj v u := by
  simp only [hopNeighborhood, Finset.mem_image, mem_allNontrivialHopSet_iff]
  constructor
  · rintro ⟨⟨j, k⟩, ⟨hval, hkj, hkj1⟩, rfl⟩
    simp only [hval, ↓reduceDIte]
    refine ⟨?_, j, k, hval, rfl⟩
    intro heq
    have hfst_hop := (firstIdx_hopMove_targetPos v hval).1
    have hfst_v : firstIdx v.1 (v.1[j]'(isValidHop_iff.mp hval).1) = j :=
      (occAt_eq_one_iff (isValidHop_iff.mp hval).1).mp (isValidHop_iff.mp hval).2.2.1
    have hfst_eq : firstIdx (v.hop j k hval).1 (v.1[j]'(isValidHop_iff.mp hval).1) =
        firstIdx v.1 (v.1[j]'(isValidHop_iff.mp hval).1) :=
      congrArg (fun w : TreeRepresentation n ↦ firstIdx w.1 _) heq.symm
    have hpos_ne : hopTargetPos j k ≠ j := by
      dsimp only [hopTargetPos_def]; split_ifs <;> omega
    exact hpos_ne (hfst_hop.symm.trans (hfst_eq.trans hfst_v))
  · rintro ⟨hne, j, k, hval, rfl⟩
    have hkj : k ≠ j := fun heq ↦ hne (TreeRepresentation.ext (by
      dsimp only [TreeRepresentation.hop_def]
      exact ((congrArg (hopMove v.1 j) heq).trans (hopMove_self v.1 j)).symm))
    have hkj1 : k ≠ j + 1 := fun heq ↦ hne (TreeRepresentation.ext (by
      dsimp only [TreeRepresentation.hop_def]
      exact ((congrArg (hopMove v.1 j) heq).trans (hopMove_succ v.1 j)).symm))
    refine ⟨(j, k), ⟨hval, hkj, hkj1⟩, ?_⟩
    simp only [hval, ↓reduceDIte]

theorem hopTargetPos_inj_of_nontrivial {j k₁ k₂ : ℕ}
    (_hk1_j : k₁ ≠ j) (_hk1_j1 : k₁ ≠ j + 1) (hk2_j : k₂ ≠ j) (hk2_j1 : k₂ ≠ j + 1)
    (heq : hopTargetPos j k₁ = hopTargetPos j k₂) : k₁ = k₂ := by
  dsimp only [hopTargetPos_def] at heq; split_ifs at heq <;> omega

theorem canonicalHopSet_injOn {n : ℕ} (v : TreeRepresentation n) :
    Set.InjOn (fun p : ℕ × ℕ ↦ hopMove v.1 p.1 p.2) (canonicalHopSet v) := by
  rintro ⟨j₁, k₁⟩ hp₁ ⟨j₂, k₂⟩ hp₂ hmove
  dsimp only at hmove
  rw [Finset.mem_coe] at hp₁ hp₂
  simp only [canonicalHopSet, Finset.mem_sdiff, mem_allNontrivialHopSet_iff,
    dupSwapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
  obtain ⟨⟨hval₁, hk1_j1, hk1_j1'⟩, hndup₁⟩ := hp₁
  obtain ⟨⟨hval₂, hk2_j2, hk2_j2'⟩, hndup₂⟩ := hp₂
  obtain ⟨hj1_lt, hj1_ge, hocc1, hk1_ge, hk1_le⟩ := isValidHop_iff.mp hval₁
  obtain ⟨hj2_lt, hj2_ge, hocc2, hk2_ge, hk2_le⟩ := isValidHop_iff.mp hval₂
  have hfj1 : firstIdx v.1 (v.1[j₁]'hj1_lt) = j₁ := (occAt_eq_one_iff hj1_lt).mp hocc1
  have hfj2 : firstIdx v.1 (v.1[j₂]'hj2_lt) = j₂ := (occAt_eq_one_iff hj2_lt).mp hocc2
  have hfst1 := (firstIdx_hopMove_targetPos v hval₁).1
  have hfst2 := (firstIdx_hopMove_targetPos v hval₂).1
  have hlen_v : v.1.length = 2 * n := v.length_eq
  have hk1_le_len : k₁ ≤ v.1.length := by
    obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj1_lt)
    have hx2 : 2 ≤ v.1[j₁]'hj1_lt := by
      by_contra hlt; have hx1' : v.1[j₁]'hj1_lt = 1 := by omega
      have := v.firstIdx_one; rw [← hx1', hfj1] at this; omega
    have := v.secondIdx_lt_length' (i := v.1[j₁]'hj1_lt - 1) (by omega) (by omega); omega
  have hk2_le_len : k₂ ≤ v.1.length := by
    obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj2_lt)
    have hx2 : 2 ≤ v.1[j₂]'hj2_lt := by
      by_contra hlt; have hx1' : v.1[j₂]'hj2_lt = 1 := by omega
      have := v.firstIdx_one; rw [← hx1', hfj2] at this; omega
    have := v.secondIdx_lt_length' (i := v.1[j₂]'hj2_lt - 1) (by omega) (by omega); omega
  by_cases hx_eq : v.1[j₁]'hj1_lt = v.1[j₂]'hj2_lt
  · have hj_eq : j₁ = j₂ := by rw [← hfj1, ← hfj2, hx_eq]
    subst hj_eq
    have hpos_eq : hopTargetPos j₁ k₁ = hopTargetPos j₁ k₂ := by
      rw [← hfst1, ← hfst2, hmove]
    exact Prod.ext rfl (hopTargetPos_inj_of_nontrivial hk1_j1 hk1_j1' hk2_j2 hk2_j2' hpos_eq)
  · exfalso
    have hj_ne : j₁ ≠ j₂ := fun heq ↦ by subst heq; exact hx_eq rfl
    have hpos1_ne : hopTargetPos j₁ k₁ ≠ j₁ := by dsimp only [hopTargetPos_def]; split_ifs <;> omega
    have hpos2_ne : hopTargetPos j₂ k₂ ≠ j₂ := by dsimp only [hopTargetPos_def]; split_ifs <;> omega
    have hpos2_eq : hopTargetPos j₂ k₂ = shiftIdx j₁ (hopTargetPos j₁ k₁) j₂ := by
      have h1 : (hopMove v.1 j₁ k₁)[shiftIdx j₁ (hopTargetPos j₁ k₁) j₂]'(by
          rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj1_lt hk1_le_len hj2_lt) =
          v.1[j₂]'hj2_lt :=
        getElem_hopMove_shiftIdx hj1_lt hk1_le_len hj2_lt hj_ne.symm
      have hocc_sh : occAt (hopMove v.1 j₁ k₁) (shiftIdx j₁ (hopTargetPos j₁ k₁) j₂) = 1 := by
        rw [occAt_hopMove_shiftIdx v hval₁ hj2_lt hj_ne.symm, hocc2]
      have hfst_sh : firstIdx (hopMove v.1 j₁ k₁) (v.1[j₂]'hj2_lt) =
          shiftIdx j₁ (hopTargetPos j₁ k₁) j₂ := by
        have h := (occAt_eq_one_iff (by
          rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj1_lt hk1_le_len hj2_lt)).mp hocc_sh
        rwa [h1] at h
      rw [← hfst2, ← hmove, hfst_sh]
    have hpos1_eq : hopTargetPos j₁ k₁ = shiftIdx j₂ (hopTargetPos j₂ k₂) j₁ := by
      have h1 : (hopMove v.1 j₂ k₂)[shiftIdx j₂ (hopTargetPos j₂ k₂) j₁]'(by
          rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj2_lt hk2_le_len hj1_lt) =
          v.1[j₁]'hj1_lt :=
        getElem_hopMove_shiftIdx hj2_lt hk2_le_len hj1_lt hj_ne
      have hocc_sh : occAt (hopMove v.1 j₂ k₂) (shiftIdx j₂ (hopTargetPos j₂ k₂) j₁) = 1 := by
        rw [occAt_hopMove_shiftIdx v hval₂ hj1_lt hj_ne, hocc1]
      have hfst_sh : firstIdx (hopMove v.1 j₂ k₂) (v.1[j₁]'hj1_lt) =
          shiftIdx j₂ (hopTargetPos j₂ k₂) j₁ := by
        have h := (occAt_eq_one_iff (by
          rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hj2_lt hk2_le_len hj1_lt)).mp hocc_sh
        rwa [h1] at h
      rw [← hfst1, hmove, hfst_sh]
    by_cases hj12 : j₁ < j₂
    · have hcase : j₂ = j₁ + 1 ∧ k₁ = j₁ + 2 := by
        dsimp only [shiftIdx_def] at hpos2_eq hpos1_eq
        by_cases hkj1 : k₁ ≤ j₁ <;> by_cases hkj2 : k₂ ≤ j₂ <;>
          simp only [hopTargetPos_def, hkj1, hkj2, ↓reduceIte] at hpos2_eq hpos1_eq <;>
          split_ifs at hpos2_eq hpos1_eq <;> omega
      apply hndup₁
      refine ⟨j₁, ⟨⟨hj1_ge, by rw [← v.length_eq]; exact hj1_lt⟩, ?_, ?_⟩, ?_⟩
      · rwa [← hcase.2]
      · rwa [← hcase.1]
      · exact Prod.ext rfl hcase.2.symm
    · have hj21 : j₂ < j₁ := by omega
      have hcase : j₁ = j₂ + 1 ∧ k₂ = j₂ + 2 := by
        dsimp only [shiftIdx_def] at hpos2_eq hpos1_eq
        by_cases hkj1 : k₁ ≤ j₁ <;> by_cases hkj2 : k₂ ≤ j₂ <;>
          simp only [hopTargetPos_def, hkj1, hkj2, ↓reduceIte] at hpos2_eq hpos1_eq <;>
          split_ifs at hpos2_eq hpos1_eq <;> omega
      apply hndup₂
      refine ⟨j₂, ⟨⟨hj2_ge, by rw [← v.length_eq]; exact hj2_lt⟩, ?_, ?_⟩, ?_⟩
      · rwa [← hcase.2]
      · rwa [← hcase.1]
      · exact Prod.ext rfl hcase.2.symm

theorem hopNeighborhood_eq_image_canonicalHopSet {n : ℕ} (v : TreeRepresentation n) :
    hopNeighborhood v = (canonicalHopSet v).image (fun p ↦
      if h : IsValidHop v.1 p.1 p.2 then v.hop p.1 p.2 h else v) := by
  ext u; simp only [hopNeighborhood, canonicalHopSet, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨j, k⟩, hp, rfl⟩
    by_cases hdup : (j, k) ∈ dupSwapSet v
    · simp only [dupSwapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico] at hdup
      obtain ⟨j', ⟨⟨hj'1, hj'2⟩, hval', hocc'⟩, hpair⟩ := hdup
      injection hpair with hj_eq hk_eq; subst hj_eq; subst hk_eq
      have hj'1_lt : j' + 1 < v.1.length := by
        obtain ⟨hj'_lt, _, _, _, hk2'⟩ := isValidHop_iff.mp hval'
        obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj'_lt)
        have := v.secondIdx_lt_length' (i := v.1[j']'hj'_lt - 1)
          (by
            by_contra hlt; have hx1' : v.1[j']'hj'_lt = 1 := by omega
            have hfj' := (occAt_eq_one_iff hj'_lt).mp (isValidHop_iff.mp hval').2.2.1
            have := v.firstIdx_one; rw [← hx1', hfj'] at this; omega)
          (by omega)
        rw [v.length_eq]; omega
      have hval_swap : IsValidHop v.1 (j' + 1) j' := by
        rw [isValidHop_iff]
        refine ⟨hj'1_lt, by omega, hocc', hj'1, ?_⟩
        obtain ⟨hy1, hyn⟩ := (v.mem_iff).mp (List.getElem_mem hj'1_lt)
        have hfj'1 := (occAt_eq_one_iff hj'1_lt).mp hocc'
        have hy2 : 2 ≤ v.1[j' + 1]'hj'1_lt := by
          by_contra hlt; have hy1' : v.1[j' + 1]'hj'1_lt = 1 := by omega
          have := v.firstIdx_one; rw [← hy1', hfj'1] at this; omega
        have := v.firstIdx_lt_secondIdx_pred hy2 hyn
        omega
      refine ⟨(j' + 1, j'),
        ⟨(mem_allNontrivialHopSet_iff v _).mpr ⟨hval_swap, by omega, by omega⟩, ?_⟩, ?_⟩
      · simp only [dupSwapSet, Finset.mem_image]; rintro ⟨m, _, hm⟩; injection hm; omega
      · simp only [hval', hval_swap, ↓reduceDIte]
        ext1; dsimp only [TreeRepresentation.hop_def]
        exact (hopMove_swap_eq v.1 hj'1_lt).symm
    · exact ⟨(j, k), ⟨hp, hdup⟩, rfl⟩
  · rintro ⟨p, ⟨hp, _⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

theorem hopNeighborhood_card_eq_canonical {n : ℕ} (v : TreeRepresentation n) :
    (hopNeighborhood v).card = (allNontrivialHopSet v).card - (dupSwapSet v).card := by
  rw [hopNeighborhood_eq_image_canonicalHopSet, Finset.card_image_of_injOn]
  · have hsub : dupSwapSet v ⊆ allNontrivialHopSet v := by
      intro p hp
      simp only [dupSwapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico] at hp
      obtain ⟨j, ⟨_, hval, _⟩, rfl⟩ := hp
      exact (mem_allNontrivialHopSet_iff v _).mpr ⟨hval, by omega, by omega⟩
    rw [canonicalHopSet, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    dsimp only at heq
    have hp₁' := (Finset.mem_sdiff.mp hp₁).1
    have hp₂' := (Finset.mem_sdiff.mp hp₂).1
    rw [mem_allNontrivialHopSet_iff] at hp₁' hp₂'
    split_ifs at heq with h₁ h₂
    · exact canonicalHopSet_injOn v hp₁ hp₂ (congrArg Subtype.val heq)
    · exact absurd hp₂'.1 h₂
    · exact absurd hp₁'.1 h₁
    · exact absurd hp₁'.1 h₁

theorem allNontrivialHopSet_card {n : ℕ} (v : TreeRepresentation n) :
    (allNontrivialHopSet v).card =
      ∑ i ∈ Finset.Icc 2 n, (secondIdx v.1 (i - 1) - 2) := by
  have hn := v.pos_of_nonempty
  have hbij : (allNontrivialHopSet v).card =
      ((Finset.Icc 2 n).sigma (fun i ↦
        (Finset.Icc 1 (secondIdx v.1 (i - 1))).filter (fun k ↦
          k ≠ firstIdx v.1 i ∧ k ≠ firstIdx v.1 i + 1))).card := by
    refine Finset.card_bij (fun p hp ↦ ⟨v.1.getD p.1 0, p.2⟩) ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp
      rw [mem_allNontrivialHopSet_iff, isValidHop_iff] at hp
      obtain ⟨⟨hj, hj1, hocc, hk1, hk2⟩, hkj, hkj1⟩ := hp
      dsimp only at hj hj1 hocc hk1 hk2 hkj hkj1
      have hgetd : v.1.getD j 0 = v.1[j]'hj := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj)
      have hfj : firstIdx v.1 (v.1[j]'hj) = j := (occAt_eq_one_iff hj).mp hocc
      have hx2 : 2 ≤ v.1[j]'hj := by
        by_contra hlt; have hx1' : v.1[j]'hj = 1 := by omega
        have := v.firstIdx_one; rw [← hx1', hfj] at this; omega
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, hgetd, hfj]
      exact ⟨⟨hx2, hxn⟩, ⟨hk1, hk2⟩, hkj, hkj1⟩
    · rintro ⟨j₁, k₁⟩ hp₁ ⟨j₂, k₂⟩ hp₂ heq
      rw [mem_allNontrivialHopSet_iff, isValidHop_iff] at hp₁ hp₂
      obtain ⟨⟨hj1, _, hocc1, _, _⟩, _, _⟩ := hp₁
      obtain ⟨⟨hj2, _, hocc2, _, _⟩, _, _⟩ := hp₂
      dsimp only at hj1 hocc1 hj2 hocc2 heq
      have hi_eq : v.1.getD j₁ 0 = v.1.getD j₂ 0 := congrArg Sigma.fst heq
      have hk_eq : k₁ = k₂ := Sigma.mk.inj_iff.mp heq |>.2 |> eq_of_heq
      have hgetd1 : v.1.getD j₁ 0 = v.1[j₁]'hj1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
      have hgetd2 : v.1.getD j₂ 0 = v.1[j₂]'hj2 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
      rw [hgetd1, hgetd2] at hi_eq
      have hfj1 := (occAt_eq_one_iff hj1).mp hocc1
      have hfj2 := (occAt_eq_one_iff hj2).mp hocc2
      have hj_eq : j₁ = j₂ := by rw [← hfj1, ← hfj2, hi_eq]
      exact Prod.ext hj_eq hk_eq
    · rintro ⟨i, k⟩ hik
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hik
      obtain ⟨⟨hi2, hin⟩, ⟨hk1, hk2⟩, hkj, hkj1⟩ := hik
      have hfi_lt : firstIdx v.1 i < v.1.length := by
        rw [v.length_eq]; exact v.firstIdx_lt_length' (by omega) hin
      have hfi_ge1 : 1 ≤ firstIdx v.1 i := by
        by_contra h0; have hf0 : firstIdx v.1 i = 0 := by omega
        have hg := getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hin⟩)
        simp only [hf0, v.getElem_zero] at hg; omega
      have hgetd : v.1.getD (firstIdx v.1 i) 0 = i := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt,
          getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hin⟩)]
      have hval : IsValidHop v.1 (firstIdx v.1 i) k := by
        rw [isValidHop_iff]
        refine ⟨hfi_lt, hfi_ge1, occAt_firstIdx ((v.mem_iff).mpr ⟨by omega, hin⟩), hk1, ?_⟩
        rw [getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hin⟩)]
        exact hk2
      refine ⟨(firstIdx v.1 i, k), (mem_allNontrivialHopSet_iff v _).mpr ⟨hval, hkj, hkj1⟩, ?_⟩
      exact Sigma.ext hgetd (heq_of_eq rfl)
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hfi_ge1 : 1 ≤ firstIdx v.1 i := by
    by_contra h0; have hf0 : firstIdx v.1 i = 0 := by omega
    have hg := getElem_firstIdx ((v.mem_iff).mpr ⟨by omega, hi.2⟩)
    simp only [hf0, v.getElem_zero] at hg; omega
  have hfi1_le : firstIdx v.1 i + 1 ≤ secondIdx v.1 (i - 1) :=
    v.firstIdx_lt_secondIdx_pred hi.1 hi.2
  have hsub_eq :
      (Finset.Icc 1 (secondIdx v.1 (i - 1))).filter (fun k ↦
        k ≠ firstIdx v.1 i ∧ k ≠ firstIdx v.1 i + 1) =
      Finset.Icc 1 (secondIdx v.1 (i - 1)) \ {firstIdx v.1 i, firstIdx v.1 i + 1} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  have hpair_sub :
      ({firstIdx v.1 i, firstIdx v.1 i + 1} : Finset ℕ) ⊆ Finset.Icc 1 (secondIdx v.1 (i - 1)) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
  have hpair_card : ({firstIdx v.1 i, firstIdx v.1 i + 1} : Finset ℕ).card = 2 :=
    Finset.card_pair (by omega)
  rw [hsub_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub,
    Nat.card_Icc, hpair_card]
  omega

/-- **Proposition 1.(3) — Exact HOP neighborhood cardinality** (`results.tex`, lines 214–221):
each taxon `i ∈ {2, ..., n}` admits `secondIdx v (i - 1) - 2` nontrivial HOP target positions,
minus the linear number of duplicate adjacent-swap pairs `(j, j + 2)` / `(j + 1, j)`. -/
theorem hopNeighborhood_card_eq {n : ℕ} (v : TreeRepresentation n) :
    (hopNeighborhood v).card =
      (∑ i ∈ Finset.Icc 2 n, (secondIdx v.1 (i - 1) - 2)) - (dupSwapSet v).card := by
  rw [hopNeighborhood_card_eq_canonical, allNontrivialHopSet_card]

theorem dupSwapSet_card_le {n : ℕ} (hn : 2 ≤ n) (v : TreeRepresentation n) :
    (dupSwapSet v).card ≤ n - 2 := by
  let S := (Finset.Ico 1 (2 * n)).filter (fun j ↦
    IsValidHop v.1 j (j + 2) ∧ occAt v.1 (j + 1) = 1)
  have hcard_le_S : (dupSwapSet v).card ≤ S.card := Finset.card_image_le
  have hmap_sub : S.image (fun j ↦ v.1.getD j 0) ⊆ Finset.Icc 2 n := by
    intro x hx
    rw [Finset.mem_image] at hx; rcases hx with ⟨j, hjS, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hjS
    obtain ⟨hj_lt, hj1, hocc, _, _⟩ := isValidHop_iff.mp hjS.2.1
    have hgetd : v.1.getD j 0 = v.1[j]'hj_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj_lt)
    have hfj := (occAt_eq_one_iff hj_lt).mp hocc
    have hx2 : 2 ≤ v.1[j]'hj_lt := by
      by_contra hlt; have hx1' : v.1[j]'hj_lt = 1 := by omega
      have := v.firstIdx_one; rw [← hx1', hfj] at this; omega
    rw [hgetd, Finset.mem_Icc]; exact ⟨hx2, hxn⟩
  have hmap_inj : Set.InjOn (fun j ↦ v.1.getD j 0) S := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe] at hj₁ hj₂
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
    obtain ⟨hj1_lt, _, hocc1, _, _⟩ := isValidHop_iff.mp hj₁.2.1
    obtain ⟨hj2_lt, _, hocc2, _, _⟩ := isValidHop_iff.mp hj₂.2.1
    have hgetd1 : v.1.getD j₁ 0 = v.1[j₁]'hj1_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1_lt]
    have hgetd2 : v.1.getD j₂ 0 = v.1[j₂]'hj2_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2_lt]
    have heq' : v.1.getD j₁ 0 = v.1.getD j₂ 0 := heq
    rw [hgetd1, hgetd2] at heq'
    rw [← (occAt_eq_one_iff hj1_lt).mp hocc1, ← (occAt_eq_one_iff hj2_lt).mp hocc2, heq']
  by_cases hSne : S.Nonempty
  · have hjmax_mem : S.max' hSne ∈ S := Finset.max'_mem S hSne
    set jmax := S.max' hSne
    have hjmax_prop := hjmax_mem
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hjmax_prop
    obtain ⟨hj_lt, _, hocc_max, _, hk2⟩ := isValidHop_iff.mp hjmax_prop.2.1
    obtain ⟨hx1, hxn⟩ := (v.mem_iff).mp (List.getElem_mem hj_lt)
    have hfj := (occAt_eq_one_iff hj_lt).mp hocc_max
    have hx2 : 2 ≤ v.1[jmax]'hj_lt := by
      by_contra hlt; have hx1' : v.1[jmax]'hj_lt = 1 := by omega
      have := v.firstIdx_one; rw [← hx1', hfj] at this; omega
    have hj1_lt : jmax + 1 < v.1.length := by
      have := v.secondIdx_lt_length' (i := v.1[jmax]'hj_lt - 1) (by omega) (by omega)
      rw [v.length_eq]; omega
    let y := v.1[jmax + 1]'hj1_lt
    obtain ⟨hy1, hyn⟩ := (v.mem_iff).mp (List.getElem_mem hj1_lt)
    have hfy1 : firstIdx v.1 y = jmax + 1 := (occAt_eq_one_iff hj1_lt).mp hjmax_prop.2.2
    have hy2 : 2 ≤ y := by
      by_contra hlt; have hy1' : y = 1 := by omega
      have := v.firstIdx_one; rw [← hy1', hfy1] at this; omega
    have hy_not_mem : y ∉ S.image (fun j ↦ v.1.getD j 0) := by
      intro hym
      rw [Finset.mem_image] at hym; rcases hym with ⟨j', hj'S, hj'_eq⟩
      have hj'S' := hj'S
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hj'S'
      obtain ⟨hj'_lt, _, hocc', _, _⟩ := isValidHop_iff.mp hj'S'.2.1
      have hgetd' : v.1.getD j' 0 = v.1[j']'hj'_lt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'_lt]
      rw [hgetd'] at hj'_eq
      have hfj' : firstIdx v.1 y = j' := by rw [← hj'_eq]; exact (occAt_eq_one_iff hj'_lt).mp hocc'
      have hj'_le : j' ≤ S.max' hSne := Finset.le_max' S j' hj'S
      omega
    have hssub : S.image (fun j ↦ v.1.getD j 0) ⊂ Finset.Icc 2 n :=
      ⟨hmap_sub, fun hsub ↦ hy_not_mem (hsub (Finset.mem_Icc.mpr ⟨hy2, hyn⟩))⟩
    have hlt_card := Finset.card_lt_card hssub
    rw [Finset.card_image_of_injOn hmap_inj, Nat.card_Icc] at hlt_card
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have : S.card = 0 := by rw [hSne, Finset.card_empty]
    omega

/-- **Proposition 1.(3) — Quadratic lower bound** (`results.tex`, lines 216–221):
for `2 ≤ n`, every tree representation has at least `(n - 2) ^ 2` HOP neighbors. -/
theorem hopNeighborhood_card_lower {n : ℕ} (hn : 2 ≤ n) (v : TreeRepresentation n) :
    (n - 2) ^ 2 ≤ (hopNeighborhood v).card := by
  have hsum_eq : ∑ i ∈ Finset.Icc 2 n, 2 * (i - 2) = (n - 2) * (n - 1) := by
    clear v
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      have h1 : m + 1 - 2 = (m - 2) + 1 := by omega
      have h2 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [h1, h2]
      have hmul : ((m - 2) + 1) * ((m - 1) + 1) = (m - 2) * (m - 1) + (m - 2) + (m - 1) + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
  rw [hopNeighborhood_card_eq]
  have hsum_ge : (n - 2) * (n - 1) ≤ ∑ i ∈ Finset.Icc 2 n, (secondIdx v.1 (i - 1) - 2) := by
    rw [← hsum_eq]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have h2m := v.two_mul_le_secondIdx (by omega : 1 ≤ i - 1) (by omega : i - 1 < n)
    omega
  have hdup := dupSwapSet_card_le hn v
  have hprod : (n - 2) * (n - 1) = (n - 2) ^ 2 + (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_add, Nat.mul_one, sq]
  omega

/-- **Proposition 1.(3) — Quadratic upper bound** (`results.tex`, lines 215–221):
every tree representation has at most `(2 * n - 2) ^ 2` HOP neighbors. -/
theorem hopNeighborhood_card_upper {n : ℕ} (v : TreeRepresentation n) :
    (hopNeighborhood v).card ≤ (2 * n - 2) ^ 2 := by
  have hn := v.pos_of_nonempty
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : ∑ i ∈ Finset.Icc 2 1, (secondIdx v.1 (i - 1) - 2) = 0 := by simp
    rw [hopNeighborhood_card_eq, h0]; simp
  · have hn2 : 2 ≤ n := by omega
    rw [hopNeighborhood_card_eq]
    have hsum_le : ∑ i ∈ Finset.Icc 2 n, (secondIdx v.1 (i - 1) - 2) ≤ (2 * n - 2) ^ 2 := by
      have hterm : ∀ i ∈ Finset.Icc 2 n, secondIdx v.1 (i - 1) - 2 ≤ 2 * n - 2 := by
        intro i hi; rw [Finset.mem_Icc] at hi
        have hlt := v.secondIdx_mono (by omega : 1 ≤ i - 1) (by omega : i - 1 < n) le_rfl
        have hsl := v.secondIdx_last; omega
      calc ∑ i ∈ Finset.Icc 2 n, (secondIdx v.1 (i - 1) - 2)
          ≤ ∑ _i ∈ Finset.Icc 2 n, (2 * n - 2) := Finset.sum_le_sum hterm
        _ = (n - 1) * (2 * n - 2) := by simp [Nat.card_Icc]
        _ ≤ (2 * n - 2) * (2 * n - 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * n - 2) ^ 2 := (sq _).symm
    omega

end HopNeighborhood

end Papers.arxiv_2405_07110
