module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Grace Wisdom, "Leaky
   forcing and resilience of Cartesian products of $K_n$", arXiv:2411.03178v1,
   https://arxiv.org/abs/2411.03178v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.DirectProduct

import Papers.arxiv_2411_03178.ColumnExtensions
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# $1$-Resilience of $K_n \times P_t$ and Odd-$t$ Boundary Characterization

Alternating $1$-leaky forcing sets, $4$-phase bidirectional forcing chains, exact $0$- and
$1$-leaky forcing numbers, $1$-resilience of $K_n \times P_t$ (`3 ≤ n`), the sharp repaired locus
including `(n, t) = (2, 1)`, and the $n = 2$ odd-$t \ge 3$ counterexamples, formalized under
standard Lean axioms from Rebekah Herrman and Grace Wisdom, *Leaky forcing and resilience of
Cartesian products of $K_n$* (`arXiv:2411.03178v1`).

## Main declarations

- **Alternating sets & $4$-phase chain**:
  `Papers.arxiv_2411_03178.pathCompleteEvenSet`,
  `Papers.arxiv_2411_03178.ncard_pathCompleteEvenSet`, and
  `Papers.arxiv_2411_03178.isLeakyForcingSet_one_pathCompleteEvenSet`.
- **Exact $1$-resilience of $K_n \times P_t$ & boundary sharpness**:
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_tensor_path_even`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_tensor_path_even`,
  `Papers.arxiv_2411_03178.isLeakyResilient_one_complete_tensor_path_even`,
  `Papers.arxiv_2411_03178.complete_tensor_path_eq_bot_of_le_one`,
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_tensor_path_odd`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_tensor_path_odd`,
  `Papers.arxiv_2411_03178.isLeakyResilient_one_complete_tensor_path_odd`,
  `Papers.arxiv_2411_03178.complete_tensor_path_one_resilient`,
  `Papers.arxiv_2411_03178.complete_tensor_path_one_resilient_repaired`,
  `Papers.arxiv_2411_03178.not_isLeakyResilient_one_complete_two_tensor_path`, and
  `Papers.arxiv_2411_03178.counterexample_complete_two_tensor_path_three`.

## Source correspondence

Corresponds to `LeakyForcing.tex`.

## Formalization Notes

- In `LeakyForcing.tex`, the odd-$t$ branch of
  Theorem 2.1 writes $n \ge 2$, whereas for $n = 2$ and odd $t \ge 3$,
  $K_2 \times P_t \cong P_t \sqcup P_t$ has $Z_{(0)} = 2 < 4 = Z_{(1)}$
  (`not_isLeakyResilient_one_complete_two_tensor_path`,
  `counterexample_complete_two_tensor_path_three`). The sharp locus is `3 ≤ n` or
  `(n, t) = (2, 1)` (`complete_tensor_path_one_resilient_repaired`).
-/

public section

namespace Papers.arxiv_2411_03178

open PaperLib.SimpleGraph

/-! ### 1. Alternating $1$-Leaky Forcing Set and $4$-Phase Chain for $K_n \times P_t$ (`Even t`) -/

section PathCompleteEven

private lemma ncard_set_eq_sum_col {n t : ℕ} (S : Set (Fin n × Fin t)) :
    S.ncard = ∑ c : Fin t, ({i : Fin n | (i, c) ∈ S}).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card',
    show S.toFinset = Finset.univ.filter (fun p : Fin n × Fin t ↦ p ∈ S) by ext; simp,
    Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card', show ({i : Fin n | (i, c) ∈ S}).toFinset =
    Finset.univ.filter (fun i : Fin n ↦ (i, c) ∈ S) by ext; simp, Finset.card_filter]

/-- Canonical $1$-leaky forcing set on $K_n \times P_t$ (having size `(n - 2) * t` when `3 ≤ n`):
in even columns we omit rows `0` and `1`, and in odd columns we omit rows `1` and `2`. -/
def pathCompleteEvenSet (n t : ℕ) : Set (Fin n × Fin t) :=
  {p | if p.2.val % 2 = 0 then 2 ≤ p.1.val else p.1.val ≠ 1 ∧ p.1.val ≠ 2}

lemma pathCompleteEvenSet_def (n t : ℕ) : pathCompleteEvenSet n t =
    {p | if p.2.val % 2 = 0 then 2 ≤ p.1.val else p.1.val ≠ 1 ∧ p.1.val ≠ 2} := by rfl

@[simp, grind =]
lemma mem_pathCompleteEvenSet_iff {n t : ℕ} (p : Fin n × Fin t) : p ∈ pathCompleteEvenSet n t ↔
    if p.2.val % 2 = 0 then 2 ≤ p.1.val else p.1.val ≠ 1 ∧ p.1.val ≠ 2 := by rfl

/-- For `3 ≤ n`, `pathCompleteEvenSet n t` has exact cardinality `(n - 2) * t`. -/
theorem ncard_pathCompleteEvenSet {n t : ℕ} (hn : 3 ≤ n) :
    (pathCompleteEvenSet n t).ncard = (n - 2) * t := by
  classical
  rw [ncard_set_eq_sum_col]
  have hcol : ∀ c : Fin t, ({i : Fin n | (i, c) ∈ pathCompleteEvenSet n t}).ncard = n - 2 := by
    intro c; rw [Set.ncard_eq_toFinset_card']
    have hcard_pair : ∀ a b : ℕ, a < n → b < n → a ≠ b →
        ({i : Fin n | i.val ≠ a ∧ i.val ≠ b} : Finset (Fin n)).card = n - 2 := fun a b ha hb h ↦ by
      rw [show ({i : Fin n | i.val ≠ a ∧ i.val ≠ b} : Finset (Fin n)) =
        Finset.univ \ ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (Fin n)) by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair (fun e ↦ h (congrArg Fin.val e))]
    by_cases hpar : c.val % 2 = 0
    · rw [show ({i : Fin n | (i, c) ∈ pathCompleteEvenSet n t}).toFinset =
        Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 0 ∧ i.val ≠ 1) by ext i; simp [hpar]; omega]
      exact hcard_pair 0 1 (by omega) (by omega) (by omega)
    · rw [show ({i : Fin n | (i, c) ∈ pathCompleteEvenSet n t}).toFinset =
        Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 1 ∧ i.val ≠ 2) by ext i; simp [hpar]]
      exact hcard_pair 1 2 (by omega) (by omega) (by omega)
  calc ∑ c : Fin t, ({i : Fin n | (i, c) ∈ pathCompleteEvenSet n t}).ncard
      = ∑ _c : Fin t, (n - 2) := Finset.sum_congr rfl fun c _ ↦ hcol c
    _ = (n - 2) * t := by simp [mul_comm]

private lemma isForcingSeq_append {V : Type*} {G : SimpleGraph V} {B : Set V}
    {L₁ L₂ : List (V × V)} (h₁ : G.IsForcingSeq B L₁)
    (h₂ : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂) : G.IsForcingSeq B (L₁ ++ L₂) := by
  rw [SimpleGraph.isForcingSeq_iff] at h₁ h₂ ⊢; intro i
  by_cases hi : i.1 < L₁.length
  · rw [show SimpleGraph.forcingPrefix B (L₁ ++ L₂) i.1 = SimpleGraph.forcingPrefix B L₁ i.1 by
      ext v; simp [SimpleGraph.mem_forcingPrefix, List.take_append_of_le_length hi.le]]
    simpa [List.getElem_append_left hi] using h₁ ⟨i.1, hi⟩
  · have hlen : i.1 < L₁.length + L₂.length := List.length_append ▸ i.2
    rw [show SimpleGraph.forcingPrefix B (L₁ ++ L₂) i.1 =
        SimpleGraph.forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i.1 - L₁.length) by
      ext v; simp only [SimpleGraph.mem_forcingPrefix, List.take_append,
        List.take_of_length_le (Nat.le_of_not_lt hi), List.map_append, List.mem_append,
        Set.mem_union, Set.mem_ofPred_eq]; tauto]
    simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using h₂ ⟨i.1 - L₁.length, by omega⟩

private def pceFwdSeq {n m : ℕ} (src tgt : Fin n) :
    List ((Fin n × Fin (2 * m)) × (Fin n × Fin (2 * m))) :=
  List.ofFn fun k : Fin m ↦
    ((src, ⟨2 * k.1, by have := k.isLt; omega⟩), (tgt, ⟨2 * k.1 + 1, by have := k.isLt; omega⟩))

private def pceBwdSeq {n m : ℕ} (src tgt : Fin n) :
    List ((Fin n × Fin (2 * m)) × (Fin n × Fin (2 * m))) :=
  List.ofFn fun j : Fin m ↦ ((src, ⟨2 * (m - 1 - j.1) + 1, by have := j.isLt; omega⟩),
    (tgt, ⟨2 * (m - 1 - j.1), by have := j.isLt; omega⟩))

private lemma isForcingSeq_pceFwd {n m : ℕ} (src tgt : Fin n) (hst : src ≠ tgt)
    (A : Set (Fin n × Fin (2 * m)))
    (hsrc : ∀ (k : ℕ) (hk : k < m), (src, (⟨2 * k, by omega⟩ : Fin (2 * m))) ∈ A)
    (htgt : ∀ (k : ℕ) (hk : k < m), (tgt, (⟨2 * k + 1, by omega⟩ : Fin (2 * m))) ∉ A)
    (hodd : ∀ (r : Fin n) (c : Fin (2 * m)), c.val % 2 = 1 → (r, c) ∉ A → r = tgt ∨ r = src) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph (2 * m))).IsForcingSeq A
      (pceFwdSeq src tgt) := by
  rw [SimpleGraph.isForcingSeq_iff]; intro i
  have hi : i.1 < m := by simpa [pceFwdSeq] using i.2
  have hget : (pceFwdSeq src tgt)[i.1]'i.2 =
      ((src, ⟨2 * i.1, by omega⟩), (tgt, ⟨2 * i.1 + 1, by omega⟩)) := by simp [pceFwdSeq]
  have hpref : ∀ w : Fin n × Fin (2 * m),
      w ∈ SimpleGraph.forcingPrefix A (pceFwdSeq src tgt) i.1 ↔
        w ∈ A ∨ (w.1 = tgt ∧ w.2.val % 2 = 1 ∧ w.2.val < 2 * i.1) := by
    intro w; simp only [SimpleGraph.mem_forcingPrefix, List.mem_map]
    refine or_congr_right ⟨fun ⟨p, hp, hpw⟩ ↦ ?_, fun ⟨hr, hp, hlt⟩ ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
      have hjlt : j < i.1 := (lt_min_iff.mp hj).1
      have hgj : (pceFwdSeq src tgt)[j]'(by simpa [pceFwdSeq] using lt_trans hjlt hi) =
          ((src, ⟨2 * j, by omega⟩), (tgt, ⟨2 * j + 1, by omega⟩)) := by simp [pceFwdSeq]
      rw [hgj] at hpw; rw [← hpw]; exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
    · refine ⟨_, List.mem_take_iff_getElem.mpr ⟨w.2.val / 2, by simp [pceFwdSeq]; omega, rfl⟩, ?_⟩
      simp only [pceFwdSeq, List.getElem_ofFn]; exact Prod.ext hr.symm (Fin.ext (by dsimp; omega))
  simp only [Fin.getElem_fin, hget, SimpleGraph.zeroForces_iff, SimpleGraph.tensorProd_adj,
    SimpleGraph.top_adj, SimpleGraph.pathGraph_adj, hpref]
  refine ⟨Or.inl (hsrc i.1 hi), ?_, ⟨hst, Or.inl (by dsimp)⟩, fun ⟨r, c⟩ ⟨hr_ne, hc⟩ hnot ↦ ?_⟩
  · rintro (hA | ⟨_, _, hlt⟩) <;> [exact htgt i.1 hi hA; omega]
  · have hcpar : c.val % 2 = 1 := by dsimp at hc; omega
    have hr_tgt : r = tgt :=
      (hodd r c hcpar (fun h ↦ hnot (Or.inl h))).resolve_right (Ne.symm hr_ne)
    have hclt : ¬ c.val < 2 * i.1 := fun hlt ↦ hnot (Or.inr ⟨hr_tgt, hcpar, hlt⟩)
    exact Prod.ext hr_tgt (Fin.ext (by dsimp at hc ⊢; omega))

private lemma isForcingSeq_pceBwd {n m : ℕ} (src tgt : Fin n) (hst : src ≠ tgt)
    (A : Set (Fin n × Fin (2 * m)))
    (hsrc : ∀ (k : ℕ) (hk : k < m), (src, (⟨2 * k + 1, by omega⟩ : Fin (2 * m))) ∈ A)
    (htgt : ∀ (k : ℕ) (hk : k < m), (tgt, (⟨2 * k, by omega⟩ : Fin (2 * m))) ∉ A)
    (heven : ∀ (r : Fin n) (c : Fin (2 * m)), c.val % 2 = 0 → (r, c) ∉ A → r = tgt ∨ r = src) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph (2 * m))).IsForcingSeq A
      (pceBwdSeq src tgt) := by
  rw [SimpleGraph.isForcingSeq_iff]; intro i
  have hi : i.1 < m := by simpa [pceBwdSeq] using i.2
  have hget : (pceBwdSeq src tgt)[i.1]'i.2 =
      ((src, ⟨2 * (m - 1 - i.1) + 1, by omega⟩), (tgt, ⟨2 * (m - 1 - i.1), by omega⟩)) := by
    simp [pceBwdSeq]
  have hpref : ∀ w : Fin n × Fin (2 * m),
      w ∈ SimpleGraph.forcingPrefix A (pceBwdSeq src tgt) i.1 ↔
        w ∈ A ∨ (w.1 = tgt ∧ w.2.val % 2 = 0 ∧ 2 * (m - i.1) ≤ w.2.val) := by
    intro w; simp only [SimpleGraph.mem_forcingPrefix, List.mem_map]
    refine or_congr_right ⟨fun ⟨p, hp, hpw⟩ ↦ ?_, fun ⟨hr, hp, hge⟩ ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
      have hjlt : j < i.1 := (lt_min_iff.mp hj).1
      have hgj : (pceBwdSeq src tgt)[j]'(by simpa [pceBwdSeq] using lt_trans hjlt hi) =
          ((src, ⟨2 * (m - 1 - j) + 1, by omega⟩), (tgt, ⟨2 * (m - 1 - j), by omega⟩)) := by
        simp [pceBwdSeq]
      rw [hgj] at hpw; rw [← hpw]; exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
    · refine ⟨_, List.mem_take_iff_getElem.mpr
        ⟨m - 1 - w.2.val / 2, by simp [pceBwdSeq]; omega, rfl⟩, ?_⟩
      simp only [pceBwdSeq, List.getElem_ofFn]; exact Prod.ext hr.symm (Fin.ext (by dsimp; omega))
  simp only [Fin.getElem_fin, hget, SimpleGraph.zeroForces_iff, SimpleGraph.tensorProd_adj,
    SimpleGraph.top_adj, SimpleGraph.pathGraph_adj, hpref]
  refine ⟨Or.inl (hsrc (m - 1 - i.1) (by omega)), ?_, ⟨hst, Or.inr (by dsimp)⟩,
    fun ⟨r, c⟩ ⟨hr_ne, hc⟩ hnot ↦ ?_⟩
  · rintro (hA | ⟨_, _, hge⟩) <;> [exact htgt (m - 1 - i.1) (by omega) hA; omega]
  · have hcpar : c.val % 2 = 0 := by dsimp at hc; omega
    have hr_tgt : r = tgt :=
      (heven r c hcpar (fun h ↦ hnot (Or.inl h))).resolve_right (Ne.symm hr_ne)
    have hcge : ¬ 2 * (m - i.1) ≤ c.val := fun hge ↦ hnot (Or.inr ⟨hr_tgt, hcpar, hge⟩)
    exact Prod.ext hr_tgt (Fin.ext (by dsimp at hc ⊢; omega))

private def pceSet1 (n t : ℕ) : Set (Fin n × Fin t) :=
  {p | if p.2.val % 2 = 0 then 2 ≤ p.1.val else p.1.val ≠ 2}
private def pceSet2 (n t : ℕ) : Set (Fin n × Fin t) :=
  {p | if p.2.val % 2 = 0 then p.1.val ≠ 1 else p.1.val ≠ 2}
private def pceSet3 (n t : ℕ) : Set (Fin n × Fin t) :=
  {p | p.2.val % 2 = 0 → p.1.val ≠ 1}

private lemma pce_union_phase1 (n m : ℕ) (hn : 3 ≤ n) : pathCompleteEvenSet n (2 * m) ∪
    {v | v ∈ (pceFwdSeq (⟨2, by omega⟩ : Fin n) ⟨1, by omega⟩).map Prod.snd} =
      pceSet1 n (2 * m) := by
  ext ⟨r, c⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_map, pceFwdSeq, List.mem_ofFn,
    mem_pathCompleteEvenSet_iff, pceSet1]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨_, ⟨k, rfl⟩, hrc⟩
    · split_ifs at h ⊢ <;> [exact h; exact h.2]
    · have hr := congrArg (fun x : Fin n × Fin (2 * m) ↦ x.1.val) hrc
      have hc := congrArg (fun x : Fin n × Fin (2 * m) ↦ x.2.val) hrc
      dsimp at hr hc; split_ifs <;> omega
  · by_cases hpar : c.val % 2 = 0
    · left; simpa [hpar] using h
    · simp only [hpar, ↓reduceIte] at h
      rcases eq_or_ne r.val 1 with hr1 | hr1
      · exact Or.inr ⟨_, ⟨⟨c.val / 2, by omega⟩, rfl⟩,
          Prod.ext (Fin.ext hr1.symm) (Fin.ext (by dsimp; omega))⟩
      · left; simp [hpar, hr1, h]

private lemma pce_union_phase2 (n m : ℕ) (hn : 3 ≤ n) : pceSet1 n (2 * m) ∪
    {v | v ∈ (pceBwdSeq (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩).map Prod.snd} =
      pceSet2 n (2 * m) := by
  ext ⟨r, c⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_map, pceBwdSeq, List.mem_ofFn,
    pceSet1, pceSet2]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨_, ⟨j, rfl⟩, hrc⟩
    · split_ifs at h ⊢ <;> [omega; exact h]
    · have hr := congrArg (fun x : Fin n × Fin (2 * m) ↦ x.1.val) hrc
      have hc := congrArg (fun x : Fin n × Fin (2 * m) ↦ x.2.val) hrc
      dsimp at hr hc; split_ifs <;> omega
  · by_cases hpar : c.val % 2 = 0
    · simp only [hpar, ↓reduceIte] at h
      rcases eq_or_ne r.val 0 with hr0 | hr0
      · exact Or.inr ⟨_, ⟨⟨m - 1 - c.val / 2, by omega⟩, rfl⟩,
          Prod.ext (Fin.ext hr0.symm) (Fin.ext (by dsimp; omega))⟩
      · left; simp only [hpar, ↓reduceIte]; omega
    · left; simpa [hpar] using h

private lemma pce_union_phase3 (n m : ℕ) (hn : 3 ≤ n) : pceSet2 n (2 * m) ∪
    {v | v ∈ (pceFwdSeq (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩).map Prod.snd} =
      pceSet3 n (2 * m) := by
  ext ⟨r, c⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_map, pceFwdSeq, List.mem_ofFn,
    pceSet2, pceSet3]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨_, ⟨k, rfl⟩, hrc⟩
    · split_ifs at h with hpar <;> [exact fun _ ↦ h; exact fun hc ↦ absurd hc hpar]
    · have := congrArg (fun x : Fin n × Fin (2 * m) ↦ x.2.val) hrc; dsimp at this; intro; omega
  · by_cases hpar : c.val % 2 = 0
    · left; simp only [hpar, ↓reduceIte]; exact h hpar
    · rcases eq_or_ne r.val 2 with hr2 | hr2
      · exact Or.inr ⟨_, ⟨⟨c.val / 2, by omega⟩, rfl⟩,
          Prod.ext (Fin.ext hr2.symm) (Fin.ext (by dsimp; omega))⟩
      · left; simp [hpar, hr2]

private def pceFullSeq (n m : ℕ) (hn : 3 ≤ n) :
    List ((Fin n × Fin (2 * m)) × (Fin n × Fin (2 * m))) :=
  pceFwdSeq (⟨2, by omega⟩ : Fin n) ⟨1, by omega⟩ ++
    (pceBwdSeq (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ ++
      (pceFwdSeq (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩ ++
        pceBwdSeq (⟨2, by omega⟩ : Fin n) ⟨1, by omega⟩))

private lemma isForcingSeq_pceFullSeq (n m : ℕ) (hn : 3 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph (2 * m))).IsForcingSeq
      (pathCompleteEvenSet n (2 * m)) (pceFullSeq n m hn) := by
  have hne21 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
  have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
  have hne02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
  refine isForcingSeq_append (isForcingSeq_pceFwd ⟨2, by omega⟩ ⟨1, by omega⟩ hne21 _
    (fun k hk ↦ by simp) (fun k hk h ↦ by simp at h) fun r c hc hnot ↦ by
      have hne0 : c.val % 2 ≠ 0 := by omega
      simp only [mem_pathCompleteEvenSet_iff, hne0, ↓reduceIte] at hnot
      exact (by omega : r.val = 1 ∨ r.val = 2).elim (fun h ↦ Or.inl (Fin.ext h))
        (fun h ↦ Or.inr (Fin.ext h))) ?_
  rw [pce_union_phase1 n m hn]
  refine isForcingSeq_append (isForcingSeq_pceBwd ⟨1, by omega⟩ ⟨0, by omega⟩ hne10 _
    (fun k hk ↦ by simp [pceSet1]) (fun k hk h ↦ by simp [pceSet1] at h) fun r c hc hnot ↦ by
      simp only [pceSet1, Set.mem_ofPred_eq, hc, ↓reduceIte] at hnot
      exact (by omega : r.val = 0 ∨ r.val = 1).elim (fun h ↦ Or.inl (Fin.ext h))
        (fun h ↦ Or.inr (Fin.ext h))) ?_
  rw [pce_union_phase2 n m hn]
  refine isForcingSeq_append (isForcingSeq_pceFwd ⟨0, by omega⟩ ⟨2, by omega⟩ hne02 _
    (fun k hk ↦ by simp [pceSet2]) (fun k hk h ↦ by simp [pceSet2] at h) fun r c hc hnot ↦ by
      have hne0 : c.val % 2 ≠ 0 := by omega
      simp only [pceSet2, Set.mem_ofPred_eq, hne0, ↓reduceIte] at hnot
      exact Or.inl (Fin.ext (by push Not at hnot; exact hnot))) ?_
  rw [pce_union_phase3 n m hn]
  exact isForcingSeq_pceBwd ⟨2, by omega⟩ ⟨1, by omega⟩ hne21 _
    (fun k hk ↦ by simp [pceSet3]) (fun k hk h ↦ by simp [pceSet3] at h) fun r c hc hnot ↦ by
      simp only [pceSet3, Set.mem_ofPred_eq] at hnot; push Not at hnot
      exact Or.inl (Fin.ext hnot.2)

private def swap02 (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨2, by omega⟩ else if i.val = 2 then ⟨0, by omega⟩ else i

private lemma swap02_invol (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : swap02 n hn (swap02 n hn i) = i := by
  dsimp [swap02]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]; exact Fin.ext h0.symm
  · by_cases h2 : i.val = 2 <;> simp only [h0, h2, ↓reduceIte]
    exact Fin.ext h2.symm

private def pathCompleteEvenAuto (n m : ℕ) (hn : 3 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph (2 * m))) ≃g
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph (2 * m))) where
  toFun p := (swap02 n hn p.1, p.2.rev); invFun p := (swap02 n hn p.1, p.2.rev)
  left_inv p := Prod.ext (swap02_invol n hn p.1) (Fin.rev_rev p.2)
  right_inv p := Prod.ext (swap02_invol n hn p.1) (Fin.rev_rev p.2)
  map_rel_iff' := by
    rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
    simp only [SimpleGraph.tensorProd_adj, SimpleGraph.top_adj, SimpleGraph.pathGraph_adj]
    refine and_congr ?_ (by have := c₁.isLt; have := c₂.isLt; dsimp; omega)
    change swap02 n hn i₁ ≠ swap02 n hn i₂ ↔ i₁ ≠ i₂
    exact not_congr ⟨fun h ↦ by
      calc i₁ = swap02 n hn (swap02 n hn i₁) := (swap02_invol n hn i₁).symm
        _ = swap02 n hn (swap02 n hn i₂) := congrArg (swap02 n hn) h
        _ = i₂ := swap02_invol n hn i₂, fun h ↦ by rw [h]⟩

private lemma pathCompleteEvenAuto_image (n m : ℕ) (hn : 3 ≤ n) :
    (pathCompleteEvenAuto n m hn) '' pathCompleteEvenSet n (2 * m) =
      pathCompleteEvenSet n (2 * m) := by
  have himg : ∀ r : Fin n, ∀ c : Fin (2 * m),
      (swap02 n hn r, c.rev) ∈ pathCompleteEvenSet n (2 * m) ↔
        (r, c) ∈ pathCompleteEvenSet n (2 * m) := fun r c ↦ by
    have hclt := c.isLt; simp only [mem_pathCompleteEvenSet_iff, Fin.val_rev, swap02]
    by_cases hc : c.val % 2 = 0 <;> by_cases h0 : r.val = 0 <;> by_cases h2 : r.val = 2 <;>
      simp [hc, h0, h2] <;> omega
  ext ⟨r, c⟩
  refine ⟨fun ⟨⟨r', c'⟩, h', heq⟩ ↦ heq ▸ (himg r' c').mpr h',
    fun h ↦ ⟨pathCompleteEvenAuto n m hn (r, c), (himg r c).mpr h,
      (pathCompleteEvenAuto n m hn).left_inv (r, c)⟩⟩

private def pceForcer (n m : ℕ) (hn : 3 ≤ n) (p : Fin n × Fin (2 * m)) : Fin n × Fin (2 * m) :=
  if hp : p.2.val % 2 = 0 then (if p.1.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩,
    ⟨p.2.val + 1, by have := p.2.isLt; omega⟩)
  else (if p.1.val = 1 then ⟨2, by omega⟩ else ⟨0, by omega⟩,
    ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)

private lemma pceForcer_mem_seq {n m : ℕ} (hn : 3 ≤ n) {p : Fin n × Fin (2 * m)}
    (hp : p ∉ pathCompleteEvenSet n (2 * m)) : (pceForcer n m hn p, p) ∈ pceFullSeq n m hn := by
  rcases p with ⟨r, c⟩; have hclt := c.isLt
  simp only [mem_pathCompleteEvenSet_iff] at hp; dsimp [pceForcer]
  by_cases hcpar : c.val % 2 = 0
  · simp only [hcpar, ↓reduceIte, ↓reduceDIte] at hp ⊢
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1
    · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_ofFn.mpr ?_))
      exact ⟨⟨m - 1 - c.val / 2, by omega⟩, Prod.ext (Prod.ext (by simp [hr0])
        (Fin.ext (by dsimp; omega))) (Prod.ext (Fin.ext hr0.symm) (Fin.ext (by dsimp; omega)))⟩
    · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_ofFn.mpr ?_)))
      exact ⟨⟨m - 1 - c.val / 2, by omega⟩, Prod.ext (Prod.ext (by simp [hr1])
        (Fin.ext (by dsimp; omega))) (Prod.ext (Fin.ext hr1.symm) (Fin.ext (by dsimp; omega)))⟩
  · simp only [hcpar, ↓reduceIte, ↓reduceDIte] at hp ⊢
    rcases (by omega : r.val = 1 ∨ r.val = 2) with hr1 | hr2
    · refine List.mem_append_left _ (List.mem_ofFn.mpr ?_)
      exact ⟨⟨c.val / 2, by omega⟩, Prod.ext (Prod.ext (by simp [hr1])
        (Fin.ext (by dsimp; omega))) (Prod.ext (Fin.ext hr1.symm) (Fin.ext (by dsimp; omega)))⟩
    · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_ofFn.mpr ?_)))
      exact ⟨⟨c.val / 2, by omega⟩, Prod.ext (Prod.ext (by simp [hr2])
        (Fin.ext (by dsimp; omega))) (Prod.ext (Fin.ext hr2.symm) (Fin.ext (by dsimp; omega)))⟩

/-- For `3 ≤ n` and `Even t`, `pathCompleteEvenSet n t` is a `1`-leaky forcing set of
$K_n \times P_t$. -/
theorem isLeakyForcingSet_one_pathCompleteEvenSet {n t : ℕ} (hn : 3 ≤ n) (heven : Even t) :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1
      (pathCompleteEvenSet n t) := by
  obtain ⟨m, rfl⟩ := heven; rw [← two_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro L _ _; exact Set.eq_univ_of_forall fun p ↦ p.2.elim0
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun ⟨r, c⟩ hvB ↦ ?_
  let φ := pathCompleteEvenAuto n m hn
  have hφv_not : φ (r, c) ∉ pathCompleteEvenSet n (2 * m) := fun hmem ↦
    hvB (φ.injective.mem_set_image.mp (by rw [pathCompleteEvenAuto_image]; exact hmem))
  have hfor1 : IsOriginatingForce
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph (2 * m)))
      (pathCompleteEvenSet n (2 * m)) (pceForcer n m hn (r, c)) (r, c) :=
    ⟨pceFullSeq n m hn, isForcingSeq_pceFullSeq n m hn, pceForcer_mem_seq hn hvB⟩
  have hfor2 : IsOriginatingForce
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph (2 * m)))
      (φ '' pathCompleteEvenSet n (2 * m)) (φ (pceForcer n m hn (φ (r, c)))) (φ (φ (r, c))) :=
    (Iso.isOriginatingForce_iff φ (pathCompleteEvenSet n (2 * m)) (pceForcer n m hn (φ (r, c)))
      (φ (r, c))).mpr ⟨pceFullSeq n m hn, isForcingSeq_pceFullSeq n m hn,
        pceForcer_mem_seq hn hφv_not⟩
  rw [pathCompleteEvenAuto_image,
    show φ (φ (r, c)) = (r, c) from (pathCompleteEvenAuto n m hn).left_inv (r, c)] at hfor2
  refine ⟨pceForcer n m hn (r, c), φ (pceForcer n m hn (φ (r, c))), ?_, hfor1, hfor2⟩
  intro heq
  have h1 : (pceForcer n m hn (r, c)).1.val =
      (swap02 n hn (pceForcer n m hn (swap02 n hn r, c.rev)).1).val :=
    congrArg (fun p : Fin n × Fin (2 * m) ↦ p.1.val) heq
  have hclt := c.isLt; simp only [mem_pathCompleteEvenSet_iff] at hvB
  simp only [pceForcer, swap02, Fin.val_rev] at h1
  by_cases hc : c.val % 2 = 0
  · have hc' : (2 * m - (c.val + 1)) % 2 ≠ 0 := by omega
    simp only [hc, ↓reduceIte] at hvB
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr | hr <;> simp [hc, hc', hr] at h1
  · have hc' : (2 * m - (c.val + 1)) % 2 = 0 := by omega
    simp only [hc, ↓reduceIte] at hvB
    rcases (by omega : r.val = 1 ∨ r.val = 2) with hr | hr <;> simp [hc, hc', hr] at h1

end PathCompleteEven

/-! ### 2. $1$-Resilience of $K_n \times P_t$, Sharpness Counterexamples, and TikZ Figures -/

section PathCompleteResilience

private lemma res_bounds_of_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hlow : k ≤ G.zeroForcingNumber) (hup : leakyForcingNumber G 1 ≤ k) :
    IsLeakyResilient G 1 ∧ leakyForcingNumber G 1 = k ∧ G.zeroForcingNumber = k := by
  have h0le := zeroForcingNumber_le_leakyForcingNumber G 1
  have h0eq := le_antisymm (h0le.trans hup) hlow; have h1eq := le_antisymm hup (hlow.trans h0le)
  exact ⟨(isLeakyResilient_iff G 1).mpr (h1eq.trans h0eq.symm), h1eq, h0eq⟩

/-- For `3 ≤ n` and `Even t`, $Z_{(0)}(K_n \times P_t) = (n - 2)t$. -/
theorem zeroForcingNumber_complete_tensor_path_even {n t : ℕ} (hn : 3 ≤ n) (heven : Even t) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)).zeroForcingNumber =
      (n - 2) * t :=
  (isLeakyResilient_and_eq_of_isLeakyForcingSet
    (isLeakyForcingSet_one_pathCompleteEvenSet hn heven)
    (ncard_pathCompleteEvenSet hn).le
    le_zeroForcingNumber_top_tensorProd_pathGraph_even).2.2

/-- For `3 ≤ n` and `Even t`, $Z_{(1)}(K_n \times P_t) = (n - 2)t$. -/
theorem leakyForcingNumber_one_complete_tensor_path_even {n t : ℕ} (hn : 3 ≤ n) (heven : Even t) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1 =
      (n - 2) * t :=
  (isLeakyResilient_and_eq_of_isLeakyForcingSet
    (isLeakyForcingSet_one_pathCompleteEvenSet hn heven)
    (ncard_pathCompleteEvenSet hn).le
    le_zeroForcingNumber_top_tensorProd_pathGraph_even).2.1

/-- For `3 ≤ n` and `Even t`, $K_n \times P_t$ is $1$-resilient. -/
theorem isLeakyResilient_one_complete_tensor_path_even {n t : ℕ} (hn : 3 ≤ n) (heven : Even t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1 :=
  (isLeakyResilient_and_eq_of_isLeakyForcingSet
    (isLeakyForcingSet_one_pathCompleteEvenSet hn heven)
    (ncard_pathCompleteEvenSet hn).le
    le_zeroForcingNumber_top_tensorProd_pathGraph_even).1

theorem complete_tensor_path_eq_bot_of_le_one {n t : ℕ} (h : n ≤ 1 ∨ t ≤ 1) :
    (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t) = ⊥ := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  simp only [SimpleGraph.tensorProd_adj, SimpleGraph.top_adj, SimpleGraph.pathGraph_adj,
    SimpleGraph.bot_adj, ne_eq, Fin.ext_iff, iff_false, not_and, not_or]
  intro hne
  have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hc₁ := c₁.isLt; have hc₂ := c₂.isLt
  rcases h with hn | ht <;> omega

private lemma complete_tensor_path_odd_bounds {n t : ℕ} (hn : 3 ≤ n) (hodd : Odd t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1 ∧
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1 =
        (n - 2) * t + 2 ∧
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)).zeroForcingNumber =
        (n - 2) * t + 2 := by
  refine res_bounds_of_le
    (le_zeroForcingNumber_top_tensorProd_pathGraph_odd (by omega) hodd) ?_
  obtain ⟨k, rfl⟩ := hodd; rcases eq_or_ne k 0 with rfl | hk
  · change leakyForcingNumber
      ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph 1)) 1 ≤ (n - 2) * 1 + 2
    rw [complete_tensor_path_eq_bot_of_le_one (Or.inr le_rfl),
      leakyForcingNumber_bot_of_fintype]; simp; omega
  · have hpad := leakyForcingNumber_complete_tensor_path_le_add_mul_sub (n := n)
      (m := 2 * k) (k := 2 * k + 1) (by omega) 1
    rw [leakyForcingNumber_one_complete_tensor_path_even hn ⟨k, two_mul k⟩] at hpad
    exact hpad.trans_eq (by
      rw [show 2 * k + 1 - 2 * k = 1 by omega, Nat.mul_one, Nat.mul_add, Nat.mul_one]; omega)

/-- For `3 ≤ n` and `Odd t`, $Z_{(0)}(K_n \times P_t) = (n - 2)t + 2$. -/
theorem zeroForcingNumber_complete_tensor_path_odd {n t : ℕ} (hn : 3 ≤ n) (hodd : Odd t) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)).zeroForcingNumber =
      (n - 2) * t + 2 := (complete_tensor_path_odd_bounds hn hodd).2.2

/-- For `3 ≤ n` and `Odd t`, $Z_{(1)}(K_n \times P_t) = (n - 2)t + 2$. -/
theorem leakyForcingNumber_one_complete_tensor_path_odd {n t : ℕ} (hn : 3 ≤ n) (hodd : Odd t) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1 =
      (n - 2) * t + 2 := (complete_tensor_path_odd_bounds hn hodd).2.1

/-- For `3 ≤ n` and `Odd t`, $K_n \times P_t$ is $1$-resilient. -/
theorem isLeakyResilient_one_complete_tensor_path_odd {n t : ℕ} (hn : 3 ≤ n) (hodd : Odd t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1 :=
  (complete_tensor_path_odd_bounds hn hodd).1

/-- Unified $1$-resilience of $K_n \times P_t$ for all `3 ≤ n` and all `t : ℕ`. -/
theorem complete_tensor_path_one_resilient {n t : ℕ} (hn : 3 ≤ n) :
    let G := (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)
    IsLeakyResilient G 1 ∧ leakyForcingNumber G 1 = G.zeroForcingNumber ∧
      G.zeroForcingNumber = if Even t then (n - 2) * t else (n - 2) * t + 2 := by
  rcases Nat.even_or_odd t with hev | hodd
  · have hres := isLeakyResilient_one_complete_tensor_path_even hn hev
    exact ⟨hres, (isLeakyResilient_iff _ 1).mp hres,
      by simp [hev, zeroForcingNumber_complete_tensor_path_even hn hev]⟩
  · have hres := isLeakyResilient_one_complete_tensor_path_odd hn hodd
    have hne : ¬ Even t := Nat.not_even_iff_odd.mpr hodd
    exact ⟨hres, (isLeakyResilient_iff _ 1).mp hres,
      by simp [hne, zeroForcingNumber_complete_tensor_path_odd hn hodd]⟩

/-- Sharp repaired $1$-resilience characterization for $K_n \times P_t$, covering `3 ≤ n` (all `t`)
together with the isolated edgeless odd-`t` boundary case `(n, t) = (2, 1)`. -/
theorem complete_tensor_path_one_resilient_repaired {n t : ℕ}
    (hvalid : (Even t ∧ 3 ≤ n) ∨ (Odd t ∧ (3 ≤ n ∨ (n = 2 ∧ t = 1)))) :
    let G := (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)
    IsLeakyResilient G 1 ∧ leakyForcingNumber G 1 = G.zeroForcingNumber ∧
      G.zeroForcingNumber = if Even t then (n - 2) * t else (n - 2) * t + 2 := by
  rcases hvalid with ⟨_, hn⟩ | ⟨_, hn | ⟨rfl, rfl⟩⟩
  · exact complete_tensor_path_one_resilient hn
  · exact complete_tensor_path_one_resilient hn
  · have hbot := complete_tensor_path_eq_bot_of_le_one (n := 2) (t := 1) (Or.inr le_rfl)
    have h0 : ((⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.pathGraph 1)).zeroForcingNumber =
        2 := by rw [hbot, SimpleGraph.zeroForcingNumber_bot]; simp
    have h1 : leakyForcingNumber
        ((⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.pathGraph 1)) 1 = 2 := by
      simp [hbot, leakyForcingNumber_bot_of_fintype]
    have hres : IsLeakyResilient
        ((⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.pathGraph 1)) 1 := by
      rw [isLeakyResilient_iff, h0, h1]
    exact ⟨hres, (isLeakyResilient_iff _ 1).mp hres, by simp [h0]⟩

/-- Sharpness of `3 ≤ n` at `n = 2`: for every `2 ≤ t`, $Z_{(0)}(K_2 \times P_t) = 2 =
(2 - 2)t + 2$ whereas $Z_{(1)}(K_2 \times P_t) = 4$, so $K_2 \times P_t$ is not $1$-resilient. -/
theorem not_isLeakyResilient_one_complete_two_tensor_path {t : ℕ} (ht : 2 ≤ t) :
    let G := (⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.pathGraph t)
    G.zeroForcingNumber = (2 - 2) * t + 2 ∧ leakyForcingNumber G 1 = 4 ∧
      ¬ IsLeakyResilient G 1 :=
  ⟨by simpa using zeroForcingNumber_top_fin_two_tensorProd_pathGraph (by omega),
    leakyForcingNumber_one_top_fin_two_tensorProd_pathGraph ht,
    not_isLeakyResilient_one_top_fin_two_tensorProd_pathGraph ht⟩

/-- Concrete odd-`t` counterexample $K_2 \times P_3$: $Z_{(0)}(K_2 \times P_3) = 2 < 4 =
Z_{(1)}(K_2 \times P_3)$, so $K_2 \times P_3$ is not $1$-resilient. -/
theorem counterexample_complete_two_tensor_path_three :
    let G := (⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.pathGraph 3)
    G.zeroForcingNumber = 2 ∧ leakyForcingNumber G 1 = 4 ∧ ¬ IsLeakyResilient G 1 :=
  not_isLeakyResilient_one_complete_two_tensor_path (by omega)

/-- Direct refutation of the unguarded odd-`t` universal $1$-resilience claim for $2 \le n$:
the `n = 2, t = 3` (`Odd 3`) instance fails $1$-resilience. -/
theorem not_forall_two_le_odd_isLeakyResilient_one_complete_tensor_path :
    ¬ ∀ ⦃n t : ℕ⦄, 2 ≤ n → Odd t →
      IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph t)) 1 :=
  fun h ↦ counterexample_complete_two_tensor_path_three.2.2 (h le_rfl ⟨1, rfl⟩)

end PathCompleteResilience

end Papers.arxiv_2411_03178
