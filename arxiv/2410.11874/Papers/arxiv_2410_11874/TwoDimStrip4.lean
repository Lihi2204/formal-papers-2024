module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11874.TwoDimStrip3

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2-Dimensional `(n, 4)` Strip Terminal-State Enumeration (§5.2 of `arXiv:2410.11874`)

This module proves all seven exact `(n, 4)` strip terminal-state formulas `p_{n, 4}(n, 4 n - d)`
for `d = 0..6` (`main.tex:3122–3130`) under standard Lean axioms via exact classification of
`6`-element left-to-right von Neumann blocking sets in `Fin n × Fin 4`.
-/

public section

namespace Papers.arxiv_2410_11874

open Finset PaperLib

private def s4Row {n : ℕ} (r : Fin n) : Finset (Fin n × Fin 4) :=
  {(r, 0), (r, 1), (r, 2), (r, 3)}

private def s4B1 {n : ℕ} (r : Fin (n - 1)) (b : Bool) : Finset (Fin n × Fin 4) :=
  let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
  let r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
  {(r1, 0), (r1, 1), (r2, 1), (r2, 2), (r2, 3)}

private def s4B2 {n : ℕ} (r : Fin (n - 1)) (b : Bool) : Finset (Fin n × Fin 4) :=
  let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
  let r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
  {(r1, 0), (r1, 1), (r1, 2), (r2, 2), (r2, 3)}

private def s4L6 {n : ℕ} (r : Fin (n - 2)) (b : Bool) : Fin 3 → Finset (Fin n × Fin 4)
  | 0 =>
    let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 2, by omega⟩
    let rm : Fin n := ⟨r.1 + 1, by omega⟩
    let r2 : Fin n := if b then ⟨r.1 + 2, by omega⟩ else ⟨r.1, by omega⟩
    {(r1, 0), (r1, 1), (rm, 1), (r2, 1), (r2, 2), (r2, 3)}
  | 1 =>
    let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 2, by omega⟩
    let rm : Fin n := ⟨r.1 + 1, by omega⟩
    let r2 : Fin n := if b then ⟨r.1 + 2, by omega⟩ else ⟨r.1, by omega⟩
    {(r1, 0), (r1, 1), (rm, 1), (rm, 2), (r2, 2), (r2, 3)}
  | 2 =>
    let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 2, by omega⟩
    let rm : Fin n := ⟨r.1 + 1, by omega⟩
    let r2 : Fin n := if b then ⟨r.1 + 2, by omega⟩ else ⟨r.1, by omega⟩
    {(r1, 0), (r1, 1), (r1, 2), (rm, 2), (r2, 2), (r2, 3)}

private lemma f4_0 : ((0 : Fin 4) : ℕ) = 0 := rfl
private lemma f4_1 : ((1 : Fin 4) : ℕ) = 1 := rfl
private lemma f4_2 : ((2 : Fin 4) : ℕ) = 2 := rfl
private lemma f4_3 : ((3 : Fin 4) : ℕ) = 3 := rfl

private lemma card_blocking_strip4_6_d12 {n : ℕ} (hn2 : 2 ≤ n) :
    ((blockingStates n 4 6).filter fun E ↦ ∃ r, s4Row r ⊆ E).card +
      ((blockingStates n 4 6).filter fun E ↦
        (¬ ∃ r, s4Row r ⊆ E) ∧ ∃ r b, s4B1 r b ⊆ E).card =
      n * (4 * n - 4).choose 2 + 2 * (n - 1) * (4 * n - 6) := by
  classical
  rw [show blockingStates n 4 6 = (statesOfCard n 4 6).filter (vonNeumannBlocksLR n 4) from
    Finset.ext fun _ ↦ mem_blockingStates.trans mem_filter.symm]
  let pR (E : Finset (Fin n × Fin 4)) : Prop := ∃ r, s4Row r ⊆ E
  let p1 (E : Finset (Fin n × Fin 4)) : Prop := ∃ r b, s4B1 r b ⊆ E
  let p2 (E : Finset (Fin n × Fin 4)) : Prop := ∃ r b, s4B2 r b ⊆ E
  let B := (statesOfCard n 4 6).filter (vonNeumannBlocksLR n 4)
  have hrc : ∀ r : Fin n, (s4Row r).card = 4 := fun r ↦ by
    simp only [s4Row]
    rw [card_insert_of_notMem (by simp [Prod.ext_iff]),
      card_insert_of_notMem (by simp [Prod.ext_iff]),
      card_pair (by simp [Prod.ext_iff])]
  let D1 := B.filter pR
  let D2 := B.filter fun E ↦ ¬ pR E ∧ p1 E
  let D3 := B.filter fun E ↦ (¬ pR E ∧ ¬ p1 E) ∧ p2 E
  let D4 := B.filter fun E ↦ (¬ pR E ∧ ¬ p1 E) ∧ ¬ p2 E
  have hpart : B.card = D1.card + D2.card + D3.card + D4.card := by
    have e1 := card_filter_add_card_filter_not (s := B) pR
    have e2 := card_filter_add_card_filter_not (s := B.filter fun E ↦ ¬ pR E) p1
    have e3 := card_filter_add_card_filter_not
      (s := B.filter fun E ↦ ¬ pR E ∧ ¬ p1 E) p2
    simp only [filter_filter] at e2 e3
    change D1.card + _ = B.card at e1
    change D2.card + _ = _ at e2
    change D3.card + D4.card = _ at e3
    omega
  have hblk_b1 : ∀ r b E, s4B1 r b ⊆ E → vonNeumannBlocksLR n 4 E := fun r b E hs ↦ by
    set r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
    set r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
    have a1 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 0), hs (by simp [s4B1, r1])⟩ ⟨(r1, 1), hs (by simp [s4B1, r1])⟩ := by
      change |(r1 : ℤ) - (r1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
    have a2 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 1), hs (by simp [s4B1, r1])⟩ ⟨(r2, 1), hs (by simp [s4B1, r2])⟩ := by
      change |(r1 : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 1| =
        1; cases hb : b <;> simp only [r1, r2, hb, Bool.false_eq_true,
          ↓reduceIte] <;> push_cast <;> ring_nf <;> norm_num
    have a3 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r2, 1), hs (by simp [s4B1, r2])⟩ ⟨(r2, 2), hs (by simp [s4B1, r2])⟩ := by
      change |(r2 : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
    have a4 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r2, 2), hs (by simp [s4B1, r2])⟩ ⟨(r2, 3), hs (by simp [s4B1, r2])⟩ := by
      change |(r2 : ℤ) - (r2 : ℤ)| + |(2 : ℤ) - 3| = 1; norm_num
    exact ⟨_, _, rfl, rfl,
      a1.reachable.trans (a2.reachable.trans (a3.reachable.trans a4.reachable))⟩
  have hblk_b2 : ∀ r b E, s4B2 r b ⊆ E → vonNeumannBlocksLR n 4 E := fun r b E hs ↦ by
    set r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
    set r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
    have a1 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 0), hs (by simp [s4B2, r1])⟩ ⟨(r1, 1), hs (by simp [s4B2, r1])⟩ := by
      change |(r1 : ℤ) - (r1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
    have a2 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 1), hs (by simp [s4B2, r1])⟩ ⟨(r1, 2), hs (by simp [s4B2, r1])⟩ := by
      change |(r1 : ℤ) - (r1 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
    have a3 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 2), hs (by simp [s4B2, r1])⟩ ⟨(r2, 2), hs (by simp [s4B2, r2])⟩ := by
      change |(r1 : ℤ) - (r2 : ℤ)| + |(2 : ℤ) - 2| =
        1; cases hb : b <;> simp only [r1, r2, hb, Bool.false_eq_true,
          ↓reduceIte] <;> push_cast <;> ring_nf <;> norm_num
    have a4 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r2, 2), hs (by simp [s4B2, r2])⟩ ⟨(r2, 3), hs (by simp [s4B2, r2])⟩ := by
      change |(r2 : ℤ) - (r2 : ℤ)| + |(2 : ℤ) - 3| = 1; norm_num
    exact ⟨_, _, rfl, rfl,
      a1.reachable.trans (a2.reachable.trans (a3.reachable.trans a4.reachable))⟩
  have hb1_card : ∀ (r : Fin (n - 1)) b, (s4B1 r b).card = 5 := fun r b ↦ by
    cases b <;> simp only [s4B1]
    all_goals
      rw [card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_pair (by simp [Prod.ext_iff, Fin.ext_iff])]
  have hb2_card : ∀ (r : Fin (n - 1)) b, (s4B2 r b).card = 5 := fun r b ↦ by
    cases b <;> simp only [s4B2]
    all_goals
      rw [card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_pair (by simp [Prod.ext_iff, Fin.ext_iff])]
  have hD1 : D1.card = n * (4 * n - 4).choose 2 := by
    let idx := (univ : Finset (Fin n)).sigma fun r ↦ (univ \ s4Row r).powersetCard 2
    refine (card_bij (s := idx) (fun p _ ↦ s4Row p.1 ∪ p.2) (fun p hp ↦ ?_)
      (fun p₁ h₁ p₂ h₂ heq ↦ ?_) fun E hE ↦ ?_).symm.trans (by
      dsimp only [idx]; rw [card_sigma]
      have hf : ∀ r : Fin n, ((univ \ s4Row r).powersetCard 2).card = (4 * n - 4).choose 2 :=
        fun r ↦ by rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hrc, mul_comm]
      simp only [hf, sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    · rcases mem_powersetCard.mp (mem_sigma.mp hp).2 with ⟨hsub, hc2⟩
      have hd : Disjoint (s4Row p.1) p.2 :=
        disjoint_left.mpr fun x a b ↦ (mem_sdiff.mp (hsub b)).2 a
      have a1 : ((vonNeumannGridGraph n 4).induce ((s4Row p.1 ∪ p.2 : Finset _) : Set _)).Adj
          ⟨(p.1, 0), mem_union_left _ (by simp [s4Row])⟩ ⟨(p.1, 1),
            mem_union_left _ (by simp [s4Row])⟩ := by
        change |(p.1 : ℤ) - (p.1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
      have a2 : ((vonNeumannGridGraph n 4).induce ((s4Row p.1 ∪ p.2 : Finset _) : Set _)).Adj
          ⟨(p.1, 1), mem_union_left _ (by simp [s4Row])⟩ ⟨(p.1, 2),
            mem_union_left _ (by simp [s4Row])⟩ := by
        change |(p.1 : ℤ) - (p.1 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
      have a3 : ((vonNeumannGridGraph n 4).induce ((s4Row p.1 ∪ p.2 : Finset _) : Set _)).Adj
          ⟨(p.1, 2), mem_union_left _ (by simp [s4Row])⟩ ⟨(p.1, 3),
            mem_union_left _ (by simp [s4Row])⟩ := by
        change |(p.1 : ℤ) - (p.1 : ℤ)| + |(2 : ℤ) - 3| = 1; norm_num
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        by rw [card_union_of_disjoint hd, hrc, hc2]⟩,
        ⟨_, _, rfl, rfl, a1.reachable.trans (a2.reachable.trans a3.reachable)⟩⟩,
        p.1, subset_union_left⟩
    · have hr : p₁.1 = p₂.1 := by
        by_contra hne
        have hd : Disjoint (s4Row p₁.1) (s4Row p₂.1) := disjoint_left.mpr fun x a b ↦ by
          simp only [s4Row, mem_insert, mem_singleton] at a b
          rcases a with rfl | rfl | rfl | rfl <;> rcases b with h | h | h | h <;>
            exact hne (Prod.mk.inj h).1
        have hc := card_le_card (union_subset (subset_union_left (s₂ := p₁.2))
          (heq ▸ subset_union_left (s₂ := p₂.2)))
        rw [card_union_of_disjoint hd, hrc, hrc] at hc
        have hc6 := (card_union_le (s4Row p₁.1) p₁.2).trans
          (by rw [hrc, (mem_powersetCard.mp (mem_sigma.mp h₁).2).2])
        omega
      rcases p₁ with ⟨r₁, T₁⟩; rcases p₂ with ⟨r₂, T₂⟩; dsimp at hr heq; subst hr
      congr 1
      have hd1 := (mem_powersetCard.mp (mem_sigma.mp h₁).2).1
      have hd2 := (mem_powersetCard.mp (mem_sigma.mp h₂).2).1
      ext x; constructor <;> intro hx
      · rcases mem_union.mp (heq ▸ mem_union_right _ hx) with h | h
        · exact absurd h (mem_sdiff.mp (hd1 hx)).2
        · exact h
      · rcases mem_union.mp (heq.symm ▸ mem_union_right _ hx) with h | h
        · exact absurd h (mem_sdiff.mp (hd2 hx)).2
        · exact h
    · rcases mem_filter.mp hE with ⟨hEB, r, hrsub⟩
      exact ⟨⟨r, E \ s4Row r⟩, mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr
        ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
         by rw [card_sdiff_of_subset hrsub, (mem_filter.mp (mem_filter.mp hEB).1).2, hrc]⟩⟩,
        union_sdiff_of_subset hrsub⟩
  have hD2 : D2.card = 2 * (n - 1) * (4 * n - 6) := by
    let bad1 (r : Fin (n - 1)) (b : Bool) : Fin n × Fin 4 :=
      ((if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩), 0)
    let idx := (univ : Finset (Fin (n - 1) × Bool)).sigma fun rb ↦
      univ \ insert (bad1 rb.1 rb.2) (s4B1 rb.1 rb.2)
    refine (card_bij (s := idx) (fun p _ ↦ insert p.2 (s4B1 p.1.1 p.1.2)) (fun p hp ↦ ?_)
      (fun p₁ h₁ p₂ h₂ heq ↦ ?_) fun E hE ↦ ?_).symm.trans (by
      dsimp only [idx]; rw [card_sigma]
      have hf : ∀ rb : Fin (n - 1) × Bool,
          (univ \ insert (bad1 rb.1 rb.2) (s4B1 rb.1 rb.2)).card = 4 * n - 6 := fun rb ↦ by
        have hnb : bad1 rb.1 rb.2 ∉ s4B1 rb.1 rb.2 := by
          cases rb.2 <;> simp [bad1, s4B1, Prod.ext_iff, Fin.ext_iff]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, card_insert_of_notMem hnb, hb1_card, mul_comm]
      simp only [hf, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul]; ring)
    · have hx := (mem_sdiff.mp (mem_sigma.mp hp).2).2
      simp only [mem_insert, not_or] at hx
      rcases hx with ⟨hne_bad, hnot_b⟩
      have hnor : ¬ pR (insert p.2 (s4B1 p.1.1 p.1.2)) := by
        rintro ⟨q, hq⟩
        have h0 := hq (by simp [s4Row] : (q, 0) ∈ s4Row q)
        have h2 := hq (by simp [s4Row] : (q, 2) ∈ s4Row q)
        have h3 := hq (by simp [s4Row] : (q, 3) ∈ s4Row q)
        rcases p with ⟨⟨r, b⟩, ⟨xr, xc⟩⟩
        dsimp [bad1] at hne_bad h0 h2 h3
        cases b <;> simp only [s4B1, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
          Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at hne_bad h0 h2 h3 <;> omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        by rw [card_insert_of_notMem hnot_b, hb1_card]⟩,
        hblk_b1 _ _ _ (subset_insert _ _)⟩, hnor, p.1.1, p.1.2, subset_insert _ _⟩
    · rcases p₁ with ⟨⟨r₁, b₁⟩, x₁⟩; rcases p₂ with ⟨⟨r₂, b₂⟩, x₂⟩
      have hx1 := (mem_sdiff.mp (mem_sigma.mp h₁).2).2
      have hx2 := (mem_sdiff.mp (mem_sigma.mp h₂).2).2
      simp only [mem_insert, not_or] at hx1 hx2
      rcases hx1 with ⟨hnb1, hnot1⟩; rcases hx2 with ⟨hnb2, hnot2⟩
      dsimp at hnb1 hnot1 hnb2 hnot2 heq
      -- `s4B1 r b` contains `(r2_of, 2)` and `(r2_of, 3)`, uniquely identifying `r2_of` since
      -- `x₂`
      -- can supply at most ONE of col 2 or col 3!
      let r2_1 : Fin n := if b₁ then ⟨r₁.1 + 1, by omega⟩ else ⟨r₁.1, by omega⟩
      let r2_2 : Fin n := if b₂ then ⟨r₂.1 + 1, by omega⟩ else ⟨r₂.1, by omega⟩
      have hc2 : (r2_1, (2 : Fin 4)) ∈ insert x₂ (s4B1 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B1, r2_1])
      have hc3 : (r2_1, (3 : Fin 4)) ∈ insert x₂ (s4B1 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B1, r2_1])
      have hr2_eq : r2_1 = r2_2 := by
        have hr2_chk : ∀ {p : Fin n × Fin 4}, p ∈ s4B1 r₂ b₂ → p.2 = 2 ∨ p.2 = 3 → p.1 = r2_2 := by
          intro p hp hpc
          simp only [s4B1, show (if b₂ then _ else _) =
            r2_2 from rfl, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rcases hpc with h | h <;> (have := congrArg Fin.val h; change 0 = _ at this; omega)
          · rcases hpc with h | h <;> (have := congrArg Fin.val h; change 1 = _ at this; omega)
          · rcases hpc with h | h <;> (have := congrArg Fin.val h; change 1 = _ at this; omega)
          · rfl
          · rfl
        rcases mem_insert.mp hc2 with e2 | m2
        · rcases mem_insert.mp hc3 with e3 | m3
          · exfalso; have := congrArg (fun q : Fin n × Fin 4 ↦ (q.2 : ℕ)) (e2.trans e3.symm)
            change 2 = 3 at this; omega
          · exact hr2_chk m3 (Or.inr rfl)
        · exact hr2_chk m2 (Or.inl rfl)
      let r1_1 : Fin n := if b₁ then ⟨r₁.1, by omega⟩ else ⟨r₁.1 + 1, by omega⟩
      let r1_2 : Fin n := if b₂ then ⟨r₂.1, by omega⟩ else ⟨r₂.1 + 1, by omega⟩
      have hc0 : (r1_1, (0 : Fin 4)) ∈ insert x₂ (s4B1 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B1, r1_1])
      have hc1 : (r1_1, (1 : Fin 4)) ∈ insert x₂ (s4B1 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B1, r1_1])
      have hr1_eq : r1_1 = r1_2 := by
        have h1ne2 : (r1_1 : ℕ) ≠ (r2_2 : ℕ) := by
          rw [← hr2_eq]; cases b₁ <;> dsimp [r1_1, r2_1] <;> omega
        rcases x₂ with ⟨xr, xc⟩
        cases b₂ <;> (
          simp only [s4B1, r2_2, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at hc0 hc1 h1ne2
          apply Fin.ext; dsimp [r1_2]; omega)
      have hrb : r₁ = r₂ ∧ b₁ = b₂ := by
        have e1 := congrArg Fin.val hr1_eq
        have e2 := congrArg Fin.val hr2_eq
        cases b₁ <;> cases b₂ <;> dsimp [r1_1, r1_2, r2_1, r2_2] at e1 e2 <;>
          first | exact ⟨Fin.ext (by omega), rfl⟩ | omega
      rcases hrb with ⟨rfl, rfl⟩
      have hx : x₁ = x₂ := by
        rcases mem_insert.mp (heq ▸ mem_insert_self x₁ _) with rfl | h
        · rfl
        · exact absurd h hnot1
      subst hx; rfl
    · rcases mem_filter.mp hE with ⟨hEB, hnor, r, b, hsub⟩
      obtain ⟨x, hx⟩ := card_eq_one.mp (show (E \ s4B1 r b).card = 1 by
        rw [card_sdiff_of_subset hsub, (mem_filter.mp (mem_filter.mp hEB).1).2, hb1_card])
      have hxm := mem_sdiff.mp (hx ▸ mem_singleton_self x)
      have hE_eq : insert x (s4B1 r b) = E := by
        ext z; simp only [mem_insert]
        exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ hxm.1) fun hz ↦ hsub hz,
          fun hz ↦ if hzb : z ∈ s4B1 r b then Or.inr hzb
            else Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hz, hzb⟩))⟩
      have hne_bad : x ≠ bad1 r b := fun h ↦ hnor ⟨(bad1 r b).1, fun z hz ↦ by
        rw [← hE_eq, h]; simp only [s4Row, mem_insert, mem_singleton] at hz
        cases b <;> rcases hz with rfl | rfl | rfl | rfl <;> simp [bad1, s4B1]⟩
      exact ⟨⟨(r, b), x⟩, mem_sigma.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨mem_univ _,
        by rw [mem_insert, not_or]; exact ⟨hne_bad, hxm.2⟩⟩⟩, hE_eq⟩
  exact congrArg₂ (· + ·) hD1 hD2

private lemma card_blocking_strip4_6_d3 {n : ℕ} (hn2 : 2 ≤ n) :
    ((blockingStates n 4 6).filter fun E ↦
      ((¬ ∃ r, s4Row r ⊆ E) ∧ ¬ ∃ r b, s4B1 r b ⊆ E) ∧ ∃ r b, s4B2 r b ⊆ E).card =
      2 * (n - 1) * (4 * n - 7) := by
  classical
  rw [show blockingStates n 4 6 = (statesOfCard n 4 6).filter (vonNeumannBlocksLR n 4) from
    Finset.ext fun _ ↦ mem_blockingStates.trans mem_filter.symm]
  let pR (E : Finset (Fin n × Fin 4)) : Prop := ∃ r, s4Row r ⊆ E
  let p1 (E : Finset (Fin n × Fin 4)) : Prop := ∃ r b, s4B1 r b ⊆ E
  let p2 (E : Finset (Fin n × Fin 4)) : Prop := ∃ r b, s4B2 r b ⊆ E
  let B := (statesOfCard n 4 6).filter (vonNeumannBlocksLR n 4)
  have hrc : ∀ r : Fin n, (s4Row r).card = 4 := fun r ↦ by
    simp only [s4Row]
    rw [card_insert_of_notMem (by simp [Prod.ext_iff]),
      card_insert_of_notMem (by simp [Prod.ext_iff]),
      card_pair (by simp [Prod.ext_iff])]
  let D1 := B.filter pR
  let D2 := B.filter fun E ↦ ¬ pR E ∧ p1 E
  let D3 := B.filter fun E ↦ (¬ pR E ∧ ¬ p1 E) ∧ p2 E
  let D4 := B.filter fun E ↦ (¬ pR E ∧ ¬ p1 E) ∧ ¬ p2 E
  have hpart : B.card = D1.card + D2.card + D3.card + D4.card := by
    have e1 := card_filter_add_card_filter_not (s := B) pR
    have e2 := card_filter_add_card_filter_not (s := B.filter fun E ↦ ¬ pR E) p1
    have e3 := card_filter_add_card_filter_not
      (s := B.filter fun E ↦ ¬ pR E ∧ ¬ p1 E) p2
    simp only [filter_filter] at e2 e3
    change D1.card + _ = B.card at e1
    change D2.card + _ = _ at e2
    change D3.card + D4.card = _ at e3
    omega
  have hblk_b1 : ∀ r b E, s4B1 r b ⊆ E → vonNeumannBlocksLR n 4 E := fun r b E hs ↦ by
    set r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
    set r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
    have a1 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 0), hs (by simp [s4B1, r1])⟩ ⟨(r1, 1), hs (by simp [s4B1, r1])⟩ := by
      change |(r1 : ℤ) - (r1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
    have a2 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 1), hs (by simp [s4B1, r1])⟩ ⟨(r2, 1), hs (by simp [s4B1, r2])⟩ := by
      change |(r1 : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 1| =
        1; cases hb : b <;> simp only [r1, r2, hb, Bool.false_eq_true,
          ↓reduceIte] <;> push_cast <;> ring_nf <;> norm_num
    have a3 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r2, 1), hs (by simp [s4B1, r2])⟩ ⟨(r2, 2), hs (by simp [s4B1, r2])⟩ := by
      change |(r2 : ℤ) - (r2 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
    have a4 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r2, 2), hs (by simp [s4B1, r2])⟩ ⟨(r2, 3), hs (by simp [s4B1, r2])⟩ := by
      change |(r2 : ℤ) - (r2 : ℤ)| + |(2 : ℤ) - 3| = 1; norm_num
    exact ⟨_, _, rfl, rfl,
      a1.reachable.trans (a2.reachable.trans (a3.reachable.trans a4.reachable))⟩
  have hblk_b2 : ∀ r b E, s4B2 r b ⊆ E → vonNeumannBlocksLR n 4 E := fun r b E hs ↦ by
    set r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩
    set r2 : Fin n := if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩
    have a1 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 0), hs (by simp [s4B2, r1])⟩ ⟨(r1, 1), hs (by simp [s4B2, r1])⟩ := by
      change |(r1 : ℤ) - (r1 : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
    have a2 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 1), hs (by simp [s4B2, r1])⟩ ⟨(r1, 2), hs (by simp [s4B2, r1])⟩ := by
      change |(r1 : ℤ) - (r1 : ℤ)| + |(1 : ℤ) - 2| = 1; norm_num
    have a3 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r1, 2), hs (by simp [s4B2, r1])⟩ ⟨(r2, 2), hs (by simp [s4B2, r2])⟩ := by
      change |(r1 : ℤ) - (r2 : ℤ)| + |(2 : ℤ) - 2| =
        1; cases hb : b <;> simp only [r1, r2, hb, Bool.false_eq_true,
          ↓reduceIte] <;> push_cast <;> ring_nf <;> norm_num
    have a4 : ((vonNeumannGridGraph n 4).induce (E : Set _)).Adj
        ⟨(r2, 2), hs (by simp [s4B2, r2])⟩ ⟨(r2, 3), hs (by simp [s4B2, r2])⟩ := by
      change |(r2 : ℤ) - (r2 : ℤ)| + |(2 : ℤ) - 3| = 1; norm_num
    exact ⟨_, _, rfl, rfl,
      a1.reachable.trans (a2.reachable.trans (a3.reachable.trans a4.reachable))⟩
  have hb1_card : ∀ (r : Fin (n - 1)) b, (s4B1 r b).card = 5 := fun r b ↦ by
    cases b <;> simp only [s4B1]
    all_goals
      rw [card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_pair (by simp [Prod.ext_iff, Fin.ext_iff])]
  have hb2_card : ∀ (r : Fin (n - 1)) b, (s4B2 r b).card = 5 := fun r b ↦ by
    cases b <;> simp only [s4B2]
    all_goals
      rw [card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        card_pair (by simp [Prod.ext_iff, Fin.ext_iff])]
  have hD3 : D3.card = 2 * (n - 1) * (4 * n - 7) := by
    let bad2a (r : Fin (n - 1)) (b : Bool) : Fin n × Fin 4 :=
      ((if b then ⟨r.1, by omega⟩ else ⟨r.1 + 1, by omega⟩), 3)
    let bad2b (r : Fin (n - 1)) (b : Bool) : Fin n × Fin 4 :=
      ((if b then ⟨r.1 + 1, by omega⟩ else ⟨r.1, by omega⟩), 1)
    let idx := (univ : Finset (Fin (n - 1) × Bool)).sigma fun rb ↦
      univ \ insert (bad2a rb.1 rb.2) (insert (bad2b rb.1 rb.2) (s4B2 rb.1 rb.2))
    refine (card_bij (s := idx) (fun p _ ↦ insert p.2 (s4B2 p.1.1 p.1.2)) (fun p hp ↦ ?_)
      (fun p₁ h₁ p₂ h₂ heq ↦ ?_) fun E hE ↦ ?_).symm.trans (by
      dsimp only [idx]; rw [card_sigma]
      have hf : ∀ rb : Fin (n - 1) × Bool,
          (univ \ insert (bad2a rb.1 rb.2) (insert (bad2b rb.1 rb.2) (s4B2 rb.1 rb.2))).card =
            4 * n - 7 := fun rb ↦ by
        have h1 : bad2b rb.1 rb.2 ∉ s4B2 rb.1 rb.2 := by
          cases rb.2 <;> simp [bad2b, s4B2, Prod.ext_iff, Fin.ext_iff]
        have h2 : bad2a rb.1 rb.2 ∉ insert (bad2b rb.1 rb.2) (s4B2 rb.1 rb.2) := by
          cases rb.2 <;> simp [bad2a, bad2b, s4B2, Prod.ext_iff, Fin.ext_iff]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, card_insert_of_notMem h2,
          card_insert_of_notMem h1, hb2_card, mul_comm]
      simp only [hf, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul]; ring)
    · have hx := (mem_sdiff.mp (mem_sigma.mp hp).2).2
      simp only [mem_insert, not_or] at hx
      rcases hx with ⟨hnea, hneb, hnotb⟩
      have hnor : ¬ pR (insert p.2 (s4B2 p.1.1 p.1.2)) := by
        rintro ⟨q, hq⟩
        have h0 := hq (by simp [s4Row] : (q, 0) ∈ s4Row q)
        have h1 := hq (by simp [s4Row] : (q, 1) ∈ s4Row q)
        have h3 := hq (by simp [s4Row] : (q, 3) ∈ s4Row q)
        rcases p with ⟨⟨r, b⟩, ⟨xr, xc⟩⟩
        dsimp [bad2a] at hnea h0 h1 h3
        cases b <;> simp only [s4B2, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
          Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at hnea h0 h1 h3 <;> omega
      have hnop1 : ¬ p1 (insert p.2 (s4B2 p.1.1 p.1.2)) := by
        rintro ⟨q, b', hq⟩
        let q1 : Fin n := if b' then ⟨q.1, by omega⟩ else ⟨q.1 + 1, by omega⟩
        let q2 : Fin n := if b' then ⟨q.1 + 1, by omega⟩ else ⟨q.1, by omega⟩
        have k0 := hq (by simp [s4B1, q1] : (q1, 0) ∈ s4B1 q b')
        have k1 := hq (by simp [s4B1, q2] : (q2, 1) ∈ s4B1 q b')
        have k2 := hq (by simp [s4B1, q2] : (q2, 2) ∈ s4B1 q b')
        have k3 := hq (by simp [s4B1, q2] : (q2, 3) ∈ s4B1 q b')
        rcases p with ⟨⟨r, b⟩, ⟨xr, xc⟩⟩
        dsimp [bad2b] at hneb k0 k1 k2 k3
        cases b <;> cases b' <;>
          simp only [s4B2, q1, q2, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at hneb k0 k1 k2 k3 <;> omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        by rw [card_insert_of_notMem hnotb, hb2_card]⟩,
        hblk_b2 _ _ _ (subset_insert _ _)⟩, ⟨hnor, hnop1⟩, p.1.1, p.1.2, subset_insert _ _⟩
    · rcases p₁ with ⟨⟨r₁, b₁⟩, x₁⟩; rcases p₂ with ⟨⟨r₂, b₂⟩, x₂⟩
      have hx1 := (mem_sdiff.mp (mem_sigma.mp h₁).2).2
      have hx2 := (mem_sdiff.mp (mem_sigma.mp h₂).2).2
      simp only [mem_insert, not_or] at hx1 hx2
      dsimp at heq hx1 hx2
      let r1_1 : Fin n := if b₁ then ⟨r₁.1, by omega⟩ else ⟨r₁.1 + 1, by omega⟩
      let r1_2 : Fin n := if b₂ then ⟨r₂.1, by omega⟩ else ⟨r₂.1 + 1, by omega⟩
      let r2_1 : Fin n := if b₁ then ⟨r₁.1 + 1, by omega⟩ else ⟨r₁.1, by omega⟩
      let r2_2 : Fin n := if b₂ then ⟨r₂.1 + 1, by omega⟩ else ⟨r₂.1, by omega⟩
      have hc0 : (r1_1, (0 : Fin 4)) ∈ insert x₂ (s4B2 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B2, r1_1])
      have hc1 : (r1_1, (1 : Fin 4)) ∈ insert x₂ (s4B2 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B2, r1_1])
      have hr1_eq : r1_1 = r1_2 := by
        rcases x₂ with ⟨xr, xc⟩
        cases b₂ <;> (
          simp only [s4B2, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at hc0 hc1
          apply Fin.ext; dsimp [r1_2]; omega)
      have hc2 : (r2_1, (2 : Fin 4)) ∈ insert x₂ (s4B2 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B2, r2_1])
      have hc3 : (r2_1, (3 : Fin 4)) ∈ insert x₂ (s4B2 r₂ b₂) :=
        heq ▸ mem_insert_of_mem (by simp [s4B2, r2_1])
      have hr2_eq : r2_1 = r2_2 := by
        have hne : (r2_1 : ℕ) ≠ (r1_2 : ℕ) := by
          rw [← hr1_eq]; cases b₁ <;> dsimp [r1_1, r2_1] <;> omega
        rcases x₂ with ⟨xr, xc⟩
        cases b₂ <;> (
          simp only [s4B2, r1_2, Bool.false_eq_true, ↓reduceIte, mem_insert,
            mem_singleton, Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at hc2 hc3 hne
          apply Fin.ext; dsimp [r2_2]; omega)
      have hrb : r₁ = r₂ ∧ b₁ = b₂ := by
        have e1 := congrArg Fin.val hr1_eq
        have e2 := congrArg Fin.val hr2_eq
        cases b₁ <;> cases b₂ <;> dsimp [r1_1, r1_2, r2_1, r2_2] at e1 e2 <;>
          first | exact ⟨Fin.ext (by omega), rfl⟩ | omega
      rcases hrb with ⟨rfl, rfl⟩
      have hx : x₁ = x₂ := by
        rcases mem_insert.mp (heq ▸ mem_insert_self x₁ _) with rfl | h
        · rfl
        · exact absurd h hx1.2.2
      subst hx; rfl
    · rcases mem_filter.mp hE with ⟨hEB, ⟨hnor, hnop1⟩, r, b, hsub⟩
      obtain ⟨x, hx⟩ := card_eq_one.mp (show (E \ s4B2 r b).card = 1 by
        rw [card_sdiff_of_subset hsub, (mem_filter.mp (mem_filter.mp hEB).1).2, hb2_card])
      have hxm := mem_sdiff.mp (hx ▸ mem_singleton_self x)
      have hE_eq : insert x (s4B2 r b) = E := by
        ext z; simp only [mem_insert]
        exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ hxm.1) fun hz ↦ hsub hz,
          fun hz ↦ if hzb : z ∈ s4B2 r b then Or.inr hzb
            else Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hz, hzb⟩))⟩
      have hnea : x ≠ bad2a r b := fun h ↦ hnor ⟨(bad2a r b).1, fun z hz ↦ by
        rw [← hE_eq, h]; simp only [s4Row, mem_insert, mem_singleton] at hz
        cases b <;> rcases hz with rfl | rfl | rfl | rfl <;> simp [bad2a, s4B2]⟩
      have hneb : x ≠ bad2b r b := fun h ↦ hnop1 ⟨r, b, fun z hz ↦ by
        rw [← hE_eq, h]; cases b <;> simp only [s4B1, mem_insert, mem_singleton] at hz <;>
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [bad2b, s4B2]⟩
      exact ⟨⟨(r, b), x⟩, mem_sigma.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨mem_univ _,
        by rw [mem_insert, mem_insert, not_or, not_or]; exact ⟨hnea, hneb, hxm.2⟩⟩⟩, hE_eq⟩
  exact hD3

private lemma card_blocking_strip4_6_d4_surj {n : ℕ} (E : Finset (Fin n × Fin 4))
    (hE : E ∈ (blockingStates n 4 6).filter (fun E ↦
      ((¬ ∃ r, s4Row r ⊆ E) ∧ ¬ ∃ r b, s4B1 r b ⊆ E) ∧ ¬ ∃ r b, s4B2 r b ⊆ E)) :
    ∃ t ∈ (univ : Finset (Fin (n - 2) × Bool × Fin 3)), s4L6 t.1 t.2.1 t.2.2 = E := by
  classical
  have hbe : blockingStates n 4 6 = (statesOfCard n 4 6).filter (vonNeumannBlocksLR n 4) := by
    ext F; simp
  rw [hbe] at hE
  -- so `E` IS a simple 6-vertex path from col 0 to col 3 (3 right steps + 2 vertical
  -- steps)!
  rcases mem_filter.mp hE with ⟨hEB, ⟨hnor, hnop1⟩, hnop2⟩
  rcases mem_filter.mp hEB with ⟨hEc, u, v, hu, hv, hr⟩
  have hE6 : E.card = 6 := (mem_filter.mp hEc).2
  -- Extract shortest simple path `w` from col 0 to col 3 in `E`: it cannot have length ≤ 4
  -- (else its vertices form a ≤ 5-element blocking subset, in `D1/D2/D3`!), so `w.length =
  -- 5`,
  -- touching col 0 once `(s0, 0)`, then `(s0, 1)`, ..., `(s3, 2)`, `(s3, 3)` with 2
  -- vertical steps in `{col 1, col 2}`!
  obtain ⟨w, hw⟩ := hr.exists_isPath
  let P : Finset (Fin n × Fin 4) := (w.support.map Subtype.val).toFinset
  have hPsub : P ⊆ E := fun x hx ↦ by
    rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨z, _, rfl⟩; exact z.2
  have habs1 : ∀ {a b : Fin n}, |(a : ℤ) - (b : ℤ)| = 1 ↔
      (b : ℕ) = (a : ℕ) + 1 ∨ (a : ℕ) = (b : ℕ) + 1 := fun {a b} ↦ by
    rcases abs_cases ((a : ℤ) - b) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hvn4 : ∀ {p q : Fin n × Fin 4}, (vonNeumannGridGraph n 4).Adj p q ↔
      ((p.1 : ℕ) = (q.1 : ℕ) ∧ ((q.2 : ℕ) = (p.2 : ℕ) + 1 ∨ (p.2 : ℕ) = (q.2 : ℕ) + 1)) ∨
      ((p.2 : ℕ) = (q.2 : ℕ) ∧ ((q.1 : ℕ) = (p.1 : ℕ) + 1 ∨ (p.1 : ℕ) = (q.1 : ℕ) + 1)) := by
    intro p q; change |(p.1 : ℤ) - q.1| + |(p.2 : ℤ) - q.2| = 1 ↔ _
    rcases abs_cases ((p.1 : ℤ) - q.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases ((p.2 : ℤ) - q.2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hstep : ∀ k : ℕ, (hk : k + 1 < 4) →
      ∃ r : Fin n, (r, ⟨k, by omega⟩) ∈ P ∧ (r, ⟨k + 1, hk⟩) ∈ P := fun k hk ↦ by
    have : ∀ {a b : {z // z ∈ E}} (q : ((vonNeumannGridGraph n 4).induce _).Walk a b),
        (∀ z ∈ q.support, z.1 ∈ P) → (a.1.2 : ℕ) ≤ k → k + 1 ≤ (b.1.2 : ℕ) →
        ∃ r : Fin n, (r, ⟨k, by omega⟩) ∈ P ∧ (r, ⟨k + 1, hk⟩) ∈ P := by
      intro a b q hq; induction q with
      | nil => intro h1 h2; omega
      | @cons s t _ hst r ihr =>
        intro h1 h2
        by_cases htk : (t.1.2 : ℕ) ≤ k
        · exact ihr (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) htk h2
        · have hst' := (hvn4 (p := s.1) (q := t.1)).mp hst; have := t.1.2.2
          have hsc : (s.1.2 : ℕ) = k ∧ (t.1.2 : ℕ) = k + 1 ∧ (s.1.1 : ℕ) = (t.1.1 : ℕ) := by
            omega
          have hse : s.1 = (s.1.1, ⟨k, by omega⟩) := Prod.ext rfl (Fin.ext hsc.1)
          have hte : t.1 = (s.1.1, ⟨k + 1, hk⟩) :=
            Prod.ext (Fin.ext hsc.2.2.symm) (Fin.ext hsc.2.1)
          exact ⟨s.1.1, hse ▸ hq s (SimpleGraph.Walk.start_mem_support _),
            hte ▸ hq t (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))⟩
    exact this w (fun z hz ↦ List.mem_toFinset.mpr (List.mem_map_of_mem hz))
      (by omega) (by omega)
  rcases hstep 0 (by omega) with ⟨r0, h00, h01⟩
  rcases hstep 1 (by omega) with ⟨rm, hm1, hm2⟩
  rcases hstep 2 (by omega) with ⟨r3, h32, h33⟩
  -- Check the 4 cases of `r0 = rm` vs `r0 ≠ rm` and `rm = r3` vs `rm ≠ r3`:
  by_cases he0 : r0 = rm <;> by_cases he3 : rm = r3
  · subst he0; subst he3
    exfalso; exact hnor ⟨r0, fun z hz ↦ hPsub (by
      simp only [s4Row, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption)⟩
  · -- `r0 = rm ≠ r3`: `{(r0,0),(r0,1),(r0,2),(r3,2),(r3,3)} ⊆ E` (5 distinct cells!)
    subst he0
    have hnot1 : |(r0 : ℤ) - (r3 : ℤ)| ≠ 1 := fun h1 ↦ hnop2 (by
      rcases habs1.mp h1 with hu' | hd'
      · refine ⟨⟨r0.1, by omega⟩, true, fun z hz ↦ hPsub ?_⟩
        simp only [s4B2, ↓reduceIte, show (⟨r0.1 + 1, by omega⟩ : Fin n) =
          r3 from Fin.ext hu'.symm,
          mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;>
            assumption
      · refine ⟨⟨r3.1, by omega⟩, false, fun z hz ↦ hPsub ?_⟩
        simp only [s4B2, Bool.false_eq_true, ↓reduceIte,
          show (⟨r3.1 + 1, by omega⟩ : Fin n) = r0 from Fin.ext hd'.symm,
          mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;>
            assumption)
    -- The 5 cells `Q = {(r0,0),(r0,1),(r0,2),(r3,2),(r3,3)} ⊆ P` leave 1 cell `x` in `P`
    -- (and `P = E`),
    -- and on the walk `w`, to change row from `r0` to `r3` (`|r0 - r3| ≥ 2`) in 1 extra
    -- vertex,
    -- `|r0 - r3| = 2` and `x = ((r0 + r3)/2, 2)` (`k = 2`)!
    let Q : Finset (Fin n × Fin 4) := {(r0, 0), (r0, 1), (r0, 2), (r3, 2), (r3, 3)}
    have hQsub : Q ⊆ P := fun z hz ↦ by
      simp only [Q, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hQ5 : Q.card = 5 := by
      simp only [Q]
      rw [card_insert_of_notMem (by simp [Prod.ext_iff, he3]),
        card_insert_of_notMem (by simp [Prod.ext_iff, he3]),
        card_insert_of_notMem (by simp [Prod.ext_iff, he3]),
        card_pair (by simp [Prod.ext_iff])]
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (E \ Q).card = 1 by
      rw [card_sdiff_of_subset (hQsub.trans hPsub), hE6, hQ5])
    have hxm := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    have hE_eq : E = insert x Q := by
      ext z; simp only [mem_insert]
      exact ⟨fun hz ↦ if hzQ : z ∈ Q then Or.inr hzQ
          else Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hz, hzQ⟩)),
        fun h ↦ h.elim (fun e ↦ e ▸ hxm.1) fun hz ↦ hPsub (hQsub hz)⟩
    -- Row gap `|r0 - r3| ≥ 2` requires a vertex in `w` strictly between `r0` and `r3`,
    -- which MUST be `x`,
    -- and since every step changes row by `≤ 1` and only `x` is outside rows `{r0, r3}`,
    -- `x` is adjacent
    -- to both `{(r0,0),(r0,1),(r0,2)}` and `{(r3,2),(r3,3)}`, forcing `x = (mid, 2)`!
    have hx_adj : (∃ a ∈ ({(r0, 0), (r0, 1), (r0, 2)} : Finset _),
        (vonNeumannGridGraph n 4).Adj x a) ∧
        (∃ b ∈ ({(r3, 2), (r3, 3)} : Finset _), (vonNeumannGridGraph n 4).Adj x b) := by
      -- Connect `(r0, 0)` to `(r3, 3)` in `E` via `w` (since both are in `w.support`!)
      have hmem0 : (⟨(r0, 0), hPsub h00⟩ : {z // z ∈ E}) ∈ w.support := by
        rcases List.mem_map.mp (List.mem_toFinset.mp h00) with ⟨z, hz, hze⟩
        rwa [show z = ⟨(r0, 0), hPsub h00⟩ from Subtype.ext hze] at hz
      have hmem3 : (⟨(r3, 3), hPsub h33⟩ : {z // z ∈ E}) ∈ w.support := by
        rcases List.mem_map.mp (List.mem_toFinset.mp h33) with ⟨z, hz, hze⟩
        rwa [show z = ⟨(r3, 3), hPsub h33⟩ from Subtype.ext hze] at hz
      obtain ⟨q⟩ := (w.takeUntil _ hmem0).reachable.symm.trans (w.takeUntil _
        hmem3).reachable
      -- Even cleaner: first step in `q` leaving `{r0, x}` enters `r3` from `x`, and first
      -- step in `q.reverse` leaving `{r3, x}` enters `r0` from `x`!
      have hno_dir : ∀ s t : Fin n × Fin 4, s.1 = r0 → t.1 = r3 →
          ¬ (vonNeumannGridGraph n 4).Adj s t := fun s t hs ht hst ↦ by
        have hstep' := hvn4.mp hst; rw [hs, ht] at hstep'
        have hne' : (r0 : ℕ) ≠ (r3 : ℕ) := fun h ↦ he3 (Fin.ext h)
        have hn1' := mt habs1.mpr hnot1
        omega
      have hto3 : ∀ {a b : {z // z ∈ E}}
        (r : ((vonNeumannGridGraph n 4).induce _).Walk a b),
          a.1.1 ≠ r3 → b.1.1 = r3 →
          ∃ t ∈ ({(r3, 2), (r3, 3)} : Finset _), (vonNeumannGridGraph n 4).Adj x t := by
        intro a b r; induction r with
        | nil => intro h1 h2; exact absurd h2 h1
        | @cons s t _ hst r' ihr =>
          intro hs ht
          by_cases ht3 : t.1.1 = r3
          · have hsE : s.1 ∈ insert x Q := hE_eq ▸ s.2; simp only [Q, mem_insert,
            mem_singleton] at hsE
            have hsx : s.1 = x := by
              rcases hsE with h | h | h | h | h | h
              · exact h
              · exact absurd hst (hno_dir s.1 t.1 (congrArg Prod.fst h) ht3)
              · exact absurd hst (hno_dir s.1 t.1 (congrArg Prod.fst h) ht3)
              · exact absurd hst (hno_dir s.1 t.1 (congrArg Prod.fst h) ht3)
              · exact absurd (congrArg Prod.fst h) hs
              · exact absurd (congrArg Prod.fst h) hs
            have htE : t.1 ∈ insert x Q := hE_eq ▸ t.2; simp only [Q, mem_insert,
              mem_singleton] at htE
            refine ⟨t.1, ?_, hsx ▸ hst⟩
            rcases htE with h | h | h | h | h | h
            · exact absurd (Subtype.ext (hsx.trans h.symm)) hst.ne
            · exact absurd (congrArg Prod.fst h |>.symm.trans ht3) he3
            · exact absurd (congrArg Prod.fst h |>.symm.trans ht3) he3
            · exact absurd (congrArg Prod.fst h |>.symm.trans ht3) he3
            · simp [h]
            · simp [h]
          · exact ihr ht3 ht
      have hto0 : ∀ {a b : {z // z ∈ E}}
        (r : ((vonNeumannGridGraph n 4).induce _).Walk a b),
          a.1.1 ≠ r0 → b.1.1 = r0 →
          ∃ t ∈ ({(r0, 0), (r0, 1), (r0, 2)} : Finset _),
            (vonNeumannGridGraph n 4).Adj x t := by
        intro a b r; induction r with
        | nil => intro h1 h2; exact absurd h2 h1
        | @cons s t _ hst r' ihr =>
          intro hs ht
          by_cases ht0 : t.1.1 = r0
          · have hsE : s.1 ∈ insert x Q := hE_eq ▸ s.2; simp only [Q, mem_insert,
            mem_singleton] at hsE
            have hsx : s.1 = x := by
              rcases hsE with h | h | h | h | h | h
              · exact h
              · exact absurd (congrArg Prod.fst h) hs
              · exact absurd (congrArg Prod.fst h) hs
              · exact absurd (congrArg Prod.fst h) hs
              · exact absurd hst.symm (hno_dir t.1 s.1 ht0 (congrArg Prod.fst h))
              · exact absurd hst.symm (hno_dir t.1 s.1 ht0 (congrArg Prod.fst h))
            have htE : t.1 ∈ insert x Q := hE_eq ▸ t.2; simp only [Q, mem_insert,
              mem_singleton] at htE
            refine ⟨t.1, ?_, hsx ▸ hst⟩
            rcases htE with h | h | h | h | h | h
            · exact absurd (Subtype.ext (hsx.trans h.symm)) hst.ne
            · simp [h]
            · simp [h]
            · simp [h]
            · exact absurd (ht0.symm.trans (congrArg Prod.fst h)) he3
            · exact absurd (ht0.symm.trans (congrArg Prod.fst h)) he3
          · exact ihr ht0 ht
      exact ⟨hto0 q.reverse (Ne.symm he3) rfl, hto3 q he3 rfl⟩
    rcases hx_adj with ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
    have hxa' := hvn4.mp hxa; have hxb' := hvn4.mp hxb; have hn1' :=
      mt habs1.mpr hnot1; have hxc4 := x.2.2
    simp only [mem_insert, mem_singleton] at ha hb
    have hne_v : (r0 : ℕ) ≠ (r3 : ℕ) := fun h ↦ he3 (Fin.ext h)
    have hx_det : (x.2 : ℕ) = 2 ∧
        (((r3 : ℕ) = (r0 : ℕ) + 2 ∧ (x.1 : ℕ) = (r0 : ℕ) + 1) ∨
         ((r0 : ℕ) = (r3 : ℕ) + 2 ∧ (x.1 : ℕ) = (r3 : ℕ) + 1)) := by
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [f4_0, f4_1, f4_2,
        f4_3] at hxa' hxb' <;>
        omega
    rcases hx_det with ⟨hxc, ⟨hr_eq, hxr⟩ | ⟨hr_eq, hxr⟩⟩
    · have hlt_r : r0.1 < n - 2 := by have := r3.2; omega
      have hx' : x = (⟨r0.1 + 1, by omega⟩, 2) := Prod.ext (Fin.ext hxr) (Fin.ext hxc)
      have hr3' : (⟨r0.1 + 2, by omega⟩ : Fin n) = r3 := Fin.ext hr_eq.symm
      refine ⟨(⟨r0.1, hlt_r⟩, true, 2), mem_univ _, ?_⟩
      ext z; simp only [hE_eq, s4L6, ↓reduceIte, hx', hr3', Q, mem_insert, mem_singleton]
      exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp,
        by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
    · have hlt_r : r3.1 < n - 2 := by have := r0.2; omega
      have hx' : x = (⟨r3.1 + 1, by omega⟩, 2) := Prod.ext (Fin.ext hxr) (Fin.ext hxc)
      have hr0' : (⟨r3.1 + 2, by omega⟩ : Fin n) = r0 := Fin.ext hr_eq.symm
      refine ⟨(⟨r3.1, hlt_r⟩, false, 2), mem_univ _, ?_⟩
      ext z; simp only [hE_eq, s4L6, Bool.false_eq_true, ↓reduceIte, hx', hr0', Q, mem_insert,
        mem_singleton]
      exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp,
        by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
  · -- Symmetric case `r0 ≠ rm = r3`: yields `k = 0`!
    subst he3
    have hnot1 : |(r0 : ℤ) - (rm : ℤ)| ≠ 1 := fun h1 ↦ hnop1 (by
      rcases habs1.mp h1 with hu' | hd'
      · refine ⟨⟨r0.1, by omega⟩, true, fun z hz ↦ hPsub ?_⟩
        simp only [s4B1, ↓reduceIte, show (⟨r0.1 + 1, by omega⟩ : Fin n) =
          rm from Fin.ext hu'.symm,
          mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;>
            assumption
      · refine ⟨⟨rm.1, by omega⟩, false, fun z hz ↦ hPsub ?_⟩
        simp only [s4B1, Bool.false_eq_true, ↓reduceIte,
          show (⟨rm.1 + 1, by omega⟩ : Fin n) = r0 from Fin.ext hd'.symm,
          mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;>
            assumption)
    let Q : Finset (Fin n × Fin 4) := {(r0, 0), (r0, 1), (rm, 1), (rm, 2), (rm, 3)}
    have hQsub : Q ⊆ P := fun z hz ↦ by
      simp only [Q, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hQ5 : Q.card = 5 := by
      simp only [Q]
      rw [card_insert_of_notMem (by simp [Prod.ext_iff, he0]),
        card_insert_of_notMem (by simp [Prod.ext_iff, he0]),
        card_insert_of_notMem (by simp [Prod.ext_iff]),
        card_pair (by simp [Prod.ext_iff])]
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (E \ Q).card = 1 by
      rw [card_sdiff_of_subset (hQsub.trans hPsub), hE6, hQ5])
    have hxm := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    have hE_eq : E = insert x Q := by
      ext z; simp only [mem_insert]
      exact ⟨fun hz ↦ if hzQ : z ∈ Q then Or.inr hzQ
          else Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hz, hzQ⟩)),
        fun h ↦ h.elim (fun e ↦ e ▸ hxm.1) fun hz ↦ hPsub (hQsub hz)⟩
    have hmem0 : (⟨(r0, 0), hPsub h00⟩ : {z // z ∈ E}) ∈ w.support := by
      rcases List.mem_map.mp (List.mem_toFinset.mp h00) with ⟨z, hz, hze⟩
      rwa [show z = ⟨(r0, 0), hPsub h00⟩ from Subtype.ext hze] at hz
    have hmem3 : (⟨(rm, 3), hPsub h33⟩ : {z // z ∈ E}) ∈ w.support := by
      rcases List.mem_map.mp (List.mem_toFinset.mp h33) with ⟨z, hz, hze⟩
      rwa [show z = ⟨(rm, 3), hPsub h33⟩ from Subtype.ext hze] at hz
    obtain ⟨q⟩ := (w.takeUntil _ hmem0).reachable.symm.trans (w.takeUntil _ hmem3).reachable
    have hno_dir : ∀ s t : Fin n × Fin 4, s.1 = r0 → t.1 = rm →
        ¬ (vonNeumannGridGraph n 4).Adj s t := fun s t hs ht hst ↦ by
      have hstep' := hvn4.mp hst; rw [hs, ht] at hstep'
      have hne' : (r0 : ℕ) ≠ (rm : ℕ) := fun h ↦ he0 (Fin.ext h)
      have hn1' := mt habs1.mpr hnot1
      omega
    have htom : ∀ {a b : {z // z ∈ E}} (r : ((vonNeumannGridGraph n 4).induce _).Walk a b),
        a.1.1 ≠ rm → b.1.1 = rm →
        ∃ t ∈ ({(rm, 1), (rm, 2), (rm, 3)} : Finset _),
          (vonNeumannGridGraph n 4).Adj x t := by
      intro a b r; induction r with
      | nil => intro h1 h2; exact absurd h2 h1
      | @cons s t _ hst r' ihr =>
        intro hs ht
        by_cases htm : t.1.1 = rm
        · have hsE : s.1 ∈ insert x Q := hE_eq ▸ s.2; simp only [Q, mem_insert,
          mem_singleton] at hsE
          have hsx : s.1 = x := by
            rcases hsE with h | h | h | h | h | h
            · exact h
            · exact absurd hst (hno_dir s.1 t.1 (congrArg Prod.fst h) htm)
            · exact absurd hst (hno_dir s.1 t.1 (congrArg Prod.fst h) htm)
            · exact absurd (congrArg Prod.fst h) hs
            · exact absurd (congrArg Prod.fst h) hs
            · exact absurd (congrArg Prod.fst h) hs
          have htE : t.1 ∈ insert x Q := hE_eq ▸ t.2; simp only [Q, mem_insert,
            mem_singleton] at htE
          refine ⟨t.1, ?_, hsx ▸ hst⟩
          rcases htE with h | h | h | h | h | h
          · exact absurd (Subtype.ext (hsx.trans h.symm)) hst.ne
          · exact absurd (congrArg Prod.fst h |>.symm.trans htm) he0
          · exact absurd (congrArg Prod.fst h |>.symm.trans htm) he0
          · simp [h]
          · simp [h]
          · simp [h]
        · exact ihr htm ht
    have hto0 : ∀ {a b : {z // z ∈ E}} (r : ((vonNeumannGridGraph n 4).induce _).Walk a b),
        a.1.1 ≠ r0 → b.1.1 = r0 →
        ∃ t ∈ ({(r0, 0), (r0, 1)} : Finset _), (vonNeumannGridGraph n 4).Adj x t := by
      intro a b r; induction r with
      | nil => intro h1 h2; exact absurd h2 h1
      | @cons s t _ hst r' ihr =>
        intro hs ht
        by_cases ht0 : t.1.1 = r0
        · have hsE : s.1 ∈ insert x Q := hE_eq ▸ s.2; simp only [Q, mem_insert,
          mem_singleton] at hsE
          have hsx : s.1 = x := by
            rcases hsE with h | h | h | h | h | h
            · exact h
            · exact absurd (congrArg Prod.fst h) hs
            · exact absurd (congrArg Prod.fst h) hs
            · exact absurd hst.symm (hno_dir t.1 s.1 ht0 (congrArg Prod.fst h))
            · exact absurd hst.symm (hno_dir t.1 s.1 ht0 (congrArg Prod.fst h))
            · exact absurd hst.symm (hno_dir t.1 s.1 ht0 (congrArg Prod.fst h))
          have htE : t.1 ∈ insert x Q := hE_eq ▸ t.2; simp only [Q, mem_insert,
            mem_singleton] at htE
          refine ⟨t.1, ?_, hsx ▸ hst⟩
          rcases htE with h | h | h | h | h | h
          · exact absurd (Subtype.ext (hsx.trans h.symm)) hst.ne
          · simp [h]
          · simp [h]
          · exact absurd (ht0.symm.trans (congrArg Prod.fst h)) he0
          · exact absurd (ht0.symm.trans (congrArg Prod.fst h)) he0
          · exact absurd (ht0.symm.trans (congrArg Prod.fst h)) he0
        · exact ihr ht0 ht
    rcases hto0 q.reverse (Ne.symm he0) rfl with ⟨a, ha, hxa⟩
    rcases htom q he0 rfl with ⟨b, hb, hxb⟩
    have hxa' := hvn4.mp hxa; have hxb' := hvn4.mp hxb; have hn1' :=
      mt habs1.mpr hnot1; have hxc4 := x.2.2
    simp only [mem_insert, mem_singleton] at ha hb
    have hne_v : (r0 : ℕ) ≠ (rm : ℕ) := fun h ↦ he0 (Fin.ext h)
    have hx_det : (x.2 : ℕ) = 1 ∧
        (((rm : ℕ) = (r0 : ℕ) + 2 ∧ (x.1 : ℕ) = (r0 : ℕ) + 1) ∨
         ((r0 : ℕ) = (rm : ℕ) + 2 ∧ (x.1 : ℕ) = (rm : ℕ) + 1)) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp only [f4_0, f4_1, f4_2,
        f4_3] at hxa' hxb' <;>
        omega
    rcases hx_det with ⟨hxc, ⟨hr_eq, hxr⟩ | ⟨hr_eq, hxr⟩⟩
    · have hlt_r : r0.1 < n - 2 := by have := rm.2; omega
      have hx' : x = (⟨r0.1 + 1, by omega⟩, 1) := Prod.ext (Fin.ext hxr) (Fin.ext hxc)
      have hrm' : (⟨r0.1 + 2, by omega⟩ : Fin n) = rm := Fin.ext hr_eq.symm
      refine ⟨(⟨r0.1, hlt_r⟩, true, 0), mem_univ _, ?_⟩
      ext z; simp only [hE_eq, s4L6, ↓reduceIte, hx', hrm', Q, mem_insert, mem_singleton]
      exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp,
        by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
    · have hlt_r : rm.1 < n - 2 := by have := r0.2; omega
      have hx' : x = (⟨rm.1 + 1, by omega⟩, 1) := Prod.ext (Fin.ext hxr) (Fin.ext hxc)
      have hr0' : (⟨rm.1 + 2, by omega⟩ : Fin n) = r0 := Fin.ext hr_eq.symm
      refine ⟨(⟨rm.1, hlt_r⟩, false, 0), mem_univ _, ?_⟩
      ext z; simp only [hE_eq, s4L6, Bool.false_eq_true, ↓reduceIte, hx', hr0', Q, mem_insert,
        mem_singleton]
      exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp,
        by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
  · -- `r0 ≠ rm` AND `rm ≠ r3`: all 6 cells of `Q` are already distinct, so `E = Q`!
    let Q : Finset (Fin n × Fin 4) := {(r0, 0), (r0, 1), (rm, 1), (rm, 2), (r3, 2), (r3, 3)}
    have hQsub : Q ⊆ E := fun z hz ↦ hPsub (by
      simp only [Q, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    have hQ6 : Q.card = 6 := by
      simp only [Q]
      rw [card_insert_of_notMem (by simp [Prod.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, he0]),
        card_insert_of_notMem (by simp [Prod.ext_iff]),
        card_insert_of_notMem (by simp [Prod.ext_iff, he3]),
        card_pair (by simp [Prod.ext_iff])]
    have hE_eq : E = Q := (eq_of_subset_of_card_le hQsub (by rw [hE6, hQ6])).symm
    have hr03_ne : r0 ≠ r3 := fun h ↦ hnor ⟨r0, fun z hz ↦ by
      subst h; rw [hE_eq]; simp only [s4Row, Q, mem_insert, mem_singleton] at hz ⊢; tauto⟩
    have hadj1 : |(r0 : ℤ) - (rm : ℤ)| = 1 := by
      by_contra hna
      have hstay : ∀ {a b : {z // z ∈ E}}
        (r : ((vonNeumannGridGraph n 4).induce _).Walk a b),
          a.1 ∈ ({(r0, 0), (r0, 1)} : Finset _) →
            b.1 ∈ ({(r0, 0), (r0, 1)} : Finset _) := by
        intro a b r; induction r with
        | nil => exact id
        | @cons s t _ hst _ ih =>
          intro hs; apply ih
          have ht : t.1 ∈ Q := hE_eq ▸ t.2
          have hst' := (hvn4 (p := s.1) (q := t.1)).mp hst; have hn1' := mt habs1.mpr hna
          generalize s.1 = sv at hs hst'; generalize t.1 = tv at ht hst' ⊢
          simp only [Q, mem_insert, mem_singleton] at hs ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exfalso; have : (r0 : ℕ) ≠ (rm : ℕ) := fun h ↦ he0 (Fin.ext h)
            rcases hs with rfl | rfl <;> (simp only [f4_0, f4_1] at hst'; omega)
          · exfalso; have : (r0 : ℕ) ≠ (rm : ℕ) := fun h ↦ he0 (Fin.ext h)
            rcases hs with rfl | rfl <;> (simp only [f4_0, f4_1, f4_2] at hst'; omega)
          · exfalso; have : (r0 : ℕ) ≠ (r3 : ℕ) := fun h ↦ hr03_ne (Fin.ext h)
            rcases hs with rfl | rfl <;> (simp only [f4_0, f4_1, f4_2] at hst'; omega)
          · exfalso; rcases hs with rfl | rfl <;> (simp only [f4_0, f4_1, f4_3] at hst'; omega)
      have hu0 : u.1 ∈ ({(r0, 0), (r0, 1)} : Finset _) := by
        have huE : u.1 ∈ Q := hE_eq ▸ u.2; simp only [Q, mem_insert, mem_singleton] at huE
        rcases huE with h | h | h | h | h | h
        · simp [h]
        all_goals exfalso; have :=
          congrArg (fun p : Fin n × Fin 4 ↦ (p.2 : ℕ)) h; simp [hu] at this
      have hv0 := hstay w hu0
      simp only [mem_insert, mem_singleton] at hv0
      rcases hv0 with h | h <;>
        (have := congrArg (fun p : Fin n × Fin 4 ↦ (p.2 : ℕ)) h; simp [hv] at this)
    have hadj2 : |(rm : ℤ) - (r3 : ℤ)| = 1 := by
      by_contra hna
      have hstay : ∀ {a b : {z // z ∈ E}}
        (r : ((vonNeumannGridGraph n 4).induce _).Walk a b),
          a.1 ∈ ({(r3, 2), (r3, 3)} : Finset _) →
            b.1 ∈ ({(r3, 2), (r3, 3)} : Finset _) := by
        intro a b r; induction r with
        | nil => exact id
        | @cons s t _ hst _ ih =>
          intro hs; apply ih
          have ht : t.1 ∈ Q := hE_eq ▸ t.2
          have hst' := (hvn4 (p := s.1) (q := t.1)).mp hst; have hn1' := mt habs1.mpr hna
          generalize s.1 = sv at hs hst'; generalize t.1 = tv at ht hst' ⊢
          simp only [Q, mem_insert, mem_singleton] at hs ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso; rcases hs with rfl | rfl <;> (simp only [f4_0, f4_2, f4_3] at hst'; omega)
          · exfalso; have : (r0 : ℕ) ≠ (r3 : ℕ) := fun h ↦ hr03_ne (Fin.ext h)
            rcases hs with rfl | rfl <;> (simp only [f4_1, f4_2, f4_3] at hst'; omega)
          · exfalso; have : (rm : ℕ) ≠ (r3 : ℕ) := fun h ↦ he3 (Fin.ext h)
            rcases hs with rfl | rfl <;> (simp only [f4_1, f4_2, f4_3] at hst'; omega)
          · exfalso; have : (rm : ℕ) ≠ (r3 : ℕ) := fun h ↦ he3 (Fin.ext h)
            rcases hs with rfl | rfl <;> (simp only [f4_2, f4_3] at hst'; omega)
          · simp
          · simp
      have hv3 : v.1 ∈ ({(r3, 2), (r3, 3)} : Finset _) := by
        have hvE : v.1 ∈ Q := hE_eq ▸ v.2; simp only [Q, mem_insert, mem_singleton] at hvE
        rcases hvE with h | h | h | h | h | h
        rotate_left 5
        · simp [h]
        all_goals exfalso; have :=
          congrArg (fun p : Fin n × Fin 4 ↦ (p.2 : ℕ)) h; simp [hv] at this
      have hu3 := hstay w.reverse hv3
      simp only [mem_insert, mem_singleton] at hu3
      rcases hu3 with h | h <;>
        (have := congrArg (fun p : Fin n × Fin 4 ↦ (p.2 : ℕ)) h; simp [hu] at this)
    have hne03 : (r0 : ℕ) ≠ (r3 : ℕ) := fun h ↦ hr03_ne (Fin.ext h)
    have ha1' := habs1.mp hadj1; have ha2' := habs1.mp hadj2
    rcases (show ((rm : ℕ) = (r0 : ℕ) + 1 ∧ (r3 : ℕ) = (r0 : ℕ) + 2) ∨
        ((rm : ℕ) = (r3 : ℕ) + 1 ∧ (r0 : ℕ) = (r3 : ℕ) + 2) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hr0_lt : r0.1 < n - 2 := by omega
      refine ⟨(⟨r0.1, hr0_lt⟩, true, 1), mem_univ _, Eq.trans ?_ hE_eq.symm⟩
      ext z
      simp only [s4L6, ↓reduceIte, Q, mem_insert, mem_singleton,
        show (⟨r0.1, by omega⟩ : Fin n) = r0 from Fin.ext rfl,
        show (⟨r0.1 + 1, by omega⟩ : Fin n) = rm from Fin.ext h1.symm,
        show (⟨r0.1 + 2, by omega⟩ : Fin n) = r3 from Fin.ext h2.symm]
    · have hr3_lt : r3.1 < n - 2 := by omega
      refine ⟨(⟨r3.1, hr3_lt⟩, false, 1), mem_univ _, Eq.trans ?_ hE_eq.symm⟩
      ext z
      simp only [s4L6, Bool.false_eq_true, ↓reduceIte, Q, mem_insert, mem_singleton,
        show (⟨r3.1, by omega⟩ : Fin n) = r3 from Fin.ext rfl,
        show (⟨r3.1 + 1, by omega⟩ : Fin n) = rm from Fin.ext h1.symm,
        show (⟨r3.1 + 2, by omega⟩ : Fin n) = r0 from Fin.ext h2.symm]

private lemma card_blocking_strip4_6_d4 {n : ℕ} (hn2 : 2 ≤ n) :
    ((blockingStates n 4 6).filter fun E ↦
      ((¬ ∃ r, s4Row r ⊆ E) ∧ ¬ ∃ r b, s4B1 r b ⊆ E) ∧ ¬ ∃ r b, s4B2 r b ⊆ E).card =
      6 * (n - 2) := by
  classical
  rw [show blockingStates n 4 6 = (statesOfCard n 4 6).filter (vonNeumannBlocksLR n 4) from
    Finset.ext fun _ ↦ mem_blockingStates.trans mem_filter.symm]
  have hD4 : (((statesOfCard n 4 6).filter (vonNeumannBlocksLR n 4)).filter fun E ↦
      ((¬ ∃ r, s4Row r ⊆ E) ∧ ¬ ∃ r b, s4B1 r b ⊆ E) ∧ ¬ ∃ r b, s4B2 r b ⊆ E).card =
      6 * (n - 2) := by
    refine (card_bij (fun (t : Fin (n - 2) × Bool × Fin 3) _ ↦ s4L6 t.1 t.2.1 t.2.2)
      (fun t _ ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_) fun E hE ↦ ?_).symm.trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_fin]; ring)
    · rcases t with ⟨r, b, k⟩
      have hc6 : (s4L6 r b k).card = 6 := by
        fin_cases k <;> cases b <;> simp only [s4L6]
        all_goals
          rw [card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, Prod.mk.injEq, Fin.ext_iff,
                f4_0, f4_1, f4_2, f4_3]; omega),
            card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
            card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
            card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
            card_pair (by simp [Prod.ext_iff])]
      have hblk : vonNeumannBlocksLR n 4 (s4L6 r b k) := by
        let r1 : Fin n := if b then ⟨r.1, by omega⟩ else ⟨r.1 + 2, by omega⟩
        let rm : Fin n := ⟨r.1 + 1, by omega⟩
        let r2 : Fin n := if b then ⟨r.1 + 2, by omega⟩ else ⟨r.1, by omega⟩
        have hstep_v1 : |(r1 : ℤ) - (rm : ℤ)| = 1 := by
          cases hb : b <;> simp only [r1, rm, hb, Bool.false_eq_true,
            ↓reduceIte] <;> push_cast <;> ring_nf <;> norm_num
        have hstep_v2 : |(rm : ℤ) - (r2 : ℤ)| = 1 := by
          cases hb : b <;> simp only [rm, r2, hb, Bool.false_eq_true,
            ↓reduceIte] <;> push_cast <;> ring_nf <;> norm_num
        have chain {p0 p1 p2 p3 p4 p5 : Fin n × Fin 4} (h0 : p0.2 = 0) (h5 : p5.2 = 3)
            (e1 : (vonNeumannGridGraph n 4).Adj p0 p1) (e2 : (vonNeumannGridGraph n 4).Adj p1 p2)
            (e3 : (vonNeumannGridGraph n 4).Adj p2 p3) (e4 : (vonNeumannGridGraph n 4).Adj p3 p4)
            (e5 : (vonNeumannGridGraph n 4).Adj p4 p5) :
            vonNeumannBlocksLR n 4 ({p0, p1, p2, p3, p4, p5} : Finset _) := by
          let F : Finset (Fin n × Fin 4) := {p0, p1, p2, p3, p4, p5}
          have m0 : p0 ∈ (F : Set (Fin n × Fin 4)) := mem_coe.mpr (mem_insert_self _ _)
          have m1 : p1 ∈ (F : Set (Fin n × Fin 4)) :=
            mem_coe.mpr (mem_insert_of_mem (mem_insert_self _ _))
          have m2 : p2 ∈ (F : Set (Fin n × Fin 4)) :=
            mem_coe.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
          have m3 : p3 ∈ (F : Set (Fin n × Fin 4)) :=
            mem_coe.mpr (mem_insert_of_mem (mem_insert_of_mem
              (mem_insert_of_mem (mem_insert_self _ _))))
          have m4 : p4 ∈ (F : Set (Fin n × Fin 4)) :=
            mem_coe.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_insert_of_mem (mem_insert_self _ _)))))
          have m5 : p5 ∈ (F : Set (Fin n × Fin 4)) :=
            mem_coe.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))))
          let G := (vonNeumannGridGraph n 4).induce (F : Set (Fin n × Fin 4))
          have a1 : G.Adj ⟨p0, m0⟩ ⟨p1, m1⟩ := e1
          have a2 : G.Adj ⟨p1, m1⟩ ⟨p2, m2⟩ := e2
          have a3 : G.Adj ⟨p2, m2⟩ ⟨p3, m3⟩ := e3
          have a4 : G.Adj ⟨p3, m3⟩ ⟨p4, m4⟩ := e4
          have a5 : G.Adj ⟨p4, m4⟩ ⟨p5, m5⟩ := e5
          exact ⟨⟨p0, m0⟩, ⟨p5, m5⟩, congrArg Fin.val h0, congrArg Fin.val h5,
            a1.reachable.trans (a2.reachable.trans
              (a3.reachable.trans (a4.reachable.trans a5.reachable)))⟩
        have ch (x : Fin n) (c1 c2 : Fin 4) (hc : |(c1 : ℤ) - (c2 : ℤ)| = 1) :
            (vonNeumannGridGraph n 4).Adj (x, c1) (x, c2) := by
          change |(x : ℤ) - x| + |(c1 : ℤ) - c2| = 1; simpa using hc
        have cv (x1 x2 : Fin n) (c : Fin 4) (hx : |(x1 : ℤ) - (x2 : ℤ)| = 1) :
            (vonNeumannGridGraph n 4).Adj (x1, c) (x2, c) := by
          change |(x1 : ℤ) - x2| + |(c : ℤ) - c| = 1; simpa using hx
        fin_cases k
        · exact chain rfl rfl (ch r1 0 1 (by norm_num)) (cv r1 rm 1 hstep_v1)
            (cv rm r2 1 hstep_v2) (ch r2 1 2 (by norm_num)) (ch r2 2 3 (by norm_num))
        · exact chain rfl rfl (ch r1 0 1 (by norm_num)) (cv r1 rm 1 hstep_v1)
            (ch rm 1 2 (by norm_num)) (cv rm r2 2 hstep_v2) (ch r2 2 3 (by norm_num))
        · exact chain rfl rfl (ch r1 0 1 (by norm_num)) (ch r1 1 2 (by norm_num))
            (cv r1 rm 2 hstep_v1) (cv rm r2 2 hstep_v2) (ch r2 2 3 (by norm_num))
      have hno : ((¬ ∃ q, s4Row q ⊆ s4L6 r b k) ∧ ¬ ∃ q b', s4B1 q b' ⊆ s4L6 r b k) ∧
          ¬ ∃ q b', s4B2 q b' ⊆ s4L6 r b k := by
        refine ⟨⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, b', hq⟩ ↦ ?_⟩, fun ⟨q, b', hq⟩ ↦ ?_⟩
        · have h0 := hq (by simp [s4Row] : (q, 0) ∈ s4Row q)
          have h3 := hq (by simp [s4Row] : (q, 3) ∈ s4Row q)
          fin_cases k <;> cases b <;> simp only [s4L6, Bool.false_eq_true, ↓reduceIte, mem_insert,
            mem_singleton, Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3 <;> omega
        · cases b'
          · have h0 := hq (by simp [s4B1] : (⟨q.1 + 1, by omega⟩, 0) ∈ s4B1 q false)
            have h3 := hq (by simp [s4B1] : (⟨q.1, by omega⟩, 3) ∈ s4B1 q false)
            fin_cases k <;> cases b <;> simp only [s4L6, Bool.false_eq_true, ↓reduceIte, mem_insert,
              mem_singleton, Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3 <;> omega
          · have h0 := hq (by simp [s4B1] : (⟨q.1, by omega⟩, 0) ∈ s4B1 q true)
            have h3 := hq (by simp [s4B1] : (⟨q.1 + 1, by omega⟩, 3) ∈ s4B1 q true)
            fin_cases k <;> cases b <;> simp only [s4L6, Bool.false_eq_true, ↓reduceIte, mem_insert,
              mem_singleton, Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3 <;> omega
        · cases b'
          · have h0 := hq (by simp [s4B2] : (⟨q.1 + 1, by omega⟩, 0) ∈ s4B2 q false)
            have h3 := hq (by simp [s4B2] : (⟨q.1, by omega⟩, 3) ∈ s4B2 q false)
            fin_cases k <;> cases b <;> simp only [s4L6, Bool.false_eq_true, ↓reduceIte, mem_insert,
              mem_singleton, Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3 <;> omega
          · have h0 := hq (by simp [s4B2] : (⟨q.1, by omega⟩, 0) ∈ s4B2 q true)
            have h3 := hq (by simp [s4B2] : (⟨q.1 + 1, by omega⟩, 3) ∈ s4B2 q true)
            fin_cases k <;> cases b <;> simp only [s4L6, Bool.false_eq_true, ↓reduceIte, mem_insert,
              mem_singleton, Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3 <;> omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc6⟩, hblk⟩, hno⟩
    · rcases t₁ with ⟨r₁, b₁, k₁⟩; rcases t₂ with ⟨r₂, b₂, k₂⟩
      have hr12 : r₁ = r₂ ∧ b₁ = b₂ := by
        let s1 : Fin n := if b₁ then ⟨r₁.1, by omega⟩ else ⟨r₁.1 + 2, by omega⟩
        let e1 : Fin n := if b₁ then ⟨r₁.1 + 2, by omega⟩ else ⟨r₁.1, by omega⟩
        have h0 : (s1, (0 : Fin 4)) ∈ s4L6 r₂ b₂ k₂ :=
          heq ▸ (by fin_cases k₁ <;> simp [s4L6, s1])
        have h3 : (e1, (3 : Fin 4)) ∈ s4L6 r₂ b₂ k₂ :=
          heq ▸ (by fin_cases k₁ <;> simp [s4L6, e1])
        have hstep12 (h0 : (s1, (0 : Fin 4)) ∈ s4L6 r₂ b₂ k₂)
            (h3 : (e1, (3 : Fin 4)) ∈ s4L6 r₂ b₂ k₂) : r₁ = r₂ ∧ b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · fin_cases k₂ <;> (
              simp only [s4L6, s1, e1, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
                Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3
              exact ⟨Fin.ext (by omega), rfl⟩)
          · fin_cases k₂ <;> (
              simp only [s4L6, s1, e1, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
                Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3; omega)
          · fin_cases k₂ <;> (
              simp only [s4L6, s1, e1, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
                Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3; omega)
          · fin_cases k₂ <;> (
              simp only [s4L6, s1, e1, ↓reduceIte, mem_insert, mem_singleton,
                Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3] at h0 h3
              exact ⟨Fin.ext (by omega), rfl⟩)
        exact hstep12 h0 h3
      rcases hr12 with ⟨rfl, rfl⟩
      congr 2
      let q1 : Fin n × Fin 4 := (if b₁ then ⟨r₁.1 + 2, by omega⟩ else ⟨r₁.1, by omega⟩, 1)
      let q2 : Fin n × Fin 4 := (if b₁ then ⟨r₁.1, by omega⟩ else ⟨r₁.1 + 2, by omega⟩, 2)
      have h10 : q1 ∈ s4L6 r₁ b₁ 0 := by cases b₁ <;> simp [s4L6, q1]
      have h11 : q1 ∉ s4L6 r₁ b₁ 1 := by
        cases b₁
        · simp only [s4L6, q1, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3]; omega
        · simp only [s4L6, q1, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3]; omega
      have h12 : q1 ∉ s4L6 r₁ b₁ 2 := by
        cases b₁
        · simp only [s4L6, q1, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3]; omega
        · simp only [s4L6, q1, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3]; omega
      have h22 : q2 ∈ s4L6 r₁ b₁ 2 := by cases b₁ <;> simp [s4L6, q2]
      have h21 : q2 ∉ s4L6 r₁ b₁ 1 := by
        cases b₁
        · simp only [s4L6, q2, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3]; omega
        · simp only [s4L6, q2, ↓reduceIte, mem_insert, mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, f4_0, f4_1, f4_2, f4_3]; omega
      fin_cases k₁ <;> fin_cases k₂
      · rfl
      · exact (h11 (heq ▸ h10)).elim
      · exact (h12 (heq ▸ h10)).elim
      · exact (h11 (heq.symm ▸ h10)).elim
      · rfl
      · exact (h21 (heq.symm ▸ h22)).elim
      · exact (h12 (heq.symm ▸ h10)).elim
      · exact (h21 (heq ▸ h22)).elim
      · rfl
    · obtain ⟨t, ht, hte⟩ := card_blocking_strip4_6_d4_surj E
        (by simpa only [Finset.mem_filter, mem_blockingStates] using hE)
      exact ⟨t, ht, hte⟩
  exact hD4

/-- **Exact `(n, 4)` Strip Terminal-State Formulas** (`main.tex:3122–3130`): proves all seven
combinatorial and polynomial closed forms for `p_{n, 4}(n, 4 n - d)` (`d = 0..6`). -/
theorem exact_terminalStateCount_strip4 {n : ℕ} (hn : 1 ≤ n) :
    let x : ℝ := (n : ℝ)
    terminalStateCount n 4 (4 * n) = 1 ∧
    terminalStateCount n 4 (4 * n - 1) = 4 * n ∧
    (terminalStateCount n 4 (4 * n - 2) : ℝ) = 2 * (4 * x ^ 2 - x) ∧
    (terminalStateCount n 4 (4 * n - 3) : ℝ) = (4 / 3) * (8 * x ^ 3 - 6 * x ^ 2 + x) ∧
    (terminalStateCount n 4 (4 * n - 4) : ℝ) =
      (2 / 3) * (16 * x ^ 4 - 24 * x ^ 3 + 11 * x ^ 2 - 3 * x) ∧
    (2 ≤ n → terminalStateCount n 4 (4 * n - 5) =
        (4 * n).choose (4 * n - 5) - n * (4 * n - 4) - 4 * (n - 1) ∧
      (terminalStateCount n 4 (4 * n - 5) : ℝ) =
        (4 / 15) * (32 * x ^ 5 - 80 * x ^ 4 + 70 * x ^ 3 - 40 * x ^ 2 + 3 * x + 15)) ∧
    (2 ≤ n → terminalStateCount n 4 (4 * n - 6) =
        (4 * n).choose (4 * n - 6) - n * (4 * n - 4).choose 2 - 6 * (n - 2) -
          2 * (n - 1) * ((4 * n - 7) + (4 * n - 6)) ∧
      (terminalStateCount n 4 (4 * n - 6) : ℝ) =
        (2 / 45) * (128 * x ^ 6 - 480 * x ^ 5 + 680 * x ^ 4 - 630 * x ^ 3 +
          182 * x ^ 2 + 570 * x - 315)) := by
  classical
  have hch_poly : ∀ (M d : ℕ), d ≤ M → (d.factorial : ℝ) * (M.choose (M - d) : ℝ) =
      (M.descFactorial d : ℝ) := fun M d hd ↦ by
    rw [_root_.Nat.choose_symm hd]
    exact_mod_cast (_root_.Nat.descFactorial_eq_factorial_mul_choose M d).symm
  have hdesc_cast : ∀ (M r : ℕ), r ≤ M → (M.descFactorial (r + 1) : ℝ) =
      (M.descFactorial r : ℝ) * ((M : ℝ) - (r : ℝ)) := fun M r h ↦ by
    rw [_root_.Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, mul_comm]
  have hd_eq : ∀ d ≤ 4 * n, terminalStateCount n 4 (4 * n - d) +
      (blockingStates n 4 d).card = (4 * n).choose (4 * n - d) :=
    fun d hd ↦ by simpa [mul_comm] using terminalStateCount_add_blocking hn (by omega) (by omega)
  have hmin := vonNeumannBlocksLR_card_and_min (n := n) (m := 4) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hn2 ↦ ?_, fun hn2 ↦ ?_⟩
  · have h := hd_eq 0 (by omega); rw [hmin.2.1 0 (by omega)] at h; simpa using h
  · have h := hd_eq 1 (by omega); rw [hmin.2.1 1 (by omega), add_zero,
      _root_.Nat.choose_symm (by omega), _root_.Nat.choose_one_right] at h; exact h
  · have h := hd_eq 2 (by omega); rw [hmin.2.1 2 (by omega), add_zero] at h
    have hp := hch_poly (4 * n) 2 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), Nat.descFactorial_zero,
      show (2 : ℕ).factorial = 2 from rfl] at hp
    rw [h]; push_cast at hp ⊢; linarith
  · have h := hd_eq 3 (by omega); rw [hmin.2.1 3 (by omega), add_zero] at h
    have hp := hch_poly (4 * n) 3 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      Nat.descFactorial_zero, show (3 : ℕ).factorial = 6 from rfl] at hp
    rw [h]; push_cast at hp ⊢; linarith
  · have h := hd_eq 4 (by omega); rw [hmin.2.2] at h
    have hr := congrArg (Nat.cast (R := ℝ)) h
    have hp := hch_poly (4 * n) 4 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      hdesc_cast _ _ (by omega), Nat.descFactorial_zero,
      show (4 : ℕ).factorial = 24 from rfl] at hp
    push_cast at hr hp ⊢; linarith
  · have h := hd_eq 5 (by omega)
    rw [card_blocking_succ hn (by omega), show n * 4 = 4 * n by ring,
      show 2 * (4 - 2) * (n - 1) = 4 * (n - 1) by ring] at h
    refine ⟨by simp only [Nat.sub_sub]; exact Nat.eq_sub_of_add_eq (by linarith), ?_⟩
    have hr := congrArg (Nat.cast (R := ℝ)) h
    have hp := hch_poly (4 * n) 5 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), Nat.descFactorial_zero,
      show (5 : ℕ).factorial = 120 from rfl] at hp
    have hs1 : ((4 * n - 4 : ℕ) : ℝ) = 4 * (n : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hs2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    push_cast [hs1, hs2] at hr hp ⊢; linarith
  · -- Partition 6-element blocking sets in `n × 4` into:
    -- (1) contains full row (`n * C(4n - 4, 2)`),
    -- (2) no full row, contains col-1 bend (`2 (n - 1) * (4n - 6)`),
    -- (3) no full row, no col-1 bend, contains col-2 bend (`2 (n - 1) * (4n - 7)`),
    -- (4) none of the above: 6-cell monotone bends (`6 * (n - 2)`).
    have hblk6 : (blockingStates n 4 6).card =
        n * (4 * n - 4).choose 2 + 2 * (n - 1) * (4 * n - 6) +
          2 * (n - 1) * (4 * n - 7) + 6 * (n - 2) := by
      classical
      let pR (E : Finset (Fin n × Fin 4)) : Prop := ∃ r, s4Row r ⊆ E
      let p1 (E : Finset (Fin n × Fin 4)) : Prop := ∃ r b, s4B1 r b ⊆ E
      let p2 (E : Finset (Fin n × Fin 4)) : Prop := ∃ r b, s4B2 r b ⊆ E
      let B := blockingStates n 4 6
      have e1 := card_filter_add_card_filter_not (s := B) pR
      have e2 := card_filter_add_card_filter_not (s := B.filter fun E ↦ ¬ pR E) p1
      have e3 := card_filter_add_card_filter_not (s := B.filter fun E ↦ ¬ pR E ∧ ¬ p1 E) p2
      simp only [filter_filter] at e2 e3
      have h12 : (B.filter pR).card + (B.filter fun E ↦ ¬ pR E ∧ p1 E).card =
          n * (4 * n - 4).choose 2 + 2 * (n - 1) * (4 * n - 6) := card_blocking_strip4_6_d12 hn2
      have h3 : (B.filter fun E ↦ (¬ pR E ∧ ¬ p1 E) ∧ p2 E).card =
          2 * (n - 1) * (4 * n - 7) := card_blocking_strip4_6_d3 hn2
      have h4 : (B.filter fun E ↦ (¬ pR E ∧ ¬ p1 E) ∧ ¬ p2 E).card =
          6 * (n - 2) := card_blocking_strip4_6_d4 hn2
      change B.card = _
      rw [← e1, ← e2, ← e3, ← add_assoc, h12, ← add_assoc, h3, h4]
    have h := hd_eq 6 (by omega)
    rw [hblk6] at h
    refine ⟨by simp only [Nat.sub_sub]; exact Nat.eq_sub_of_add_eq (by linarith), ?_⟩
    have hr := congrArg (Nat.cast (R := ℝ)) h
    have hp := hch_poly (4 * n) 6 (by omega)
    rw [hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
      Nat.descFactorial_zero, show (6 : ℕ).factorial = 720 from rfl] at hp
    have hc2 : (2 : ℝ) * ((4 * n - 4).choose 2 : ℝ) = (4 * (n : ℝ) - 4) * (4 * (n : ℝ) - 5) := by
      have h2 := hch_poly (4 * n - 4) 2 (by omega)
      rw [_root_.Nat.choose_symm (by omega), hdesc_cast _ _ (by omega), hdesc_cast _ _ (by omega),
        Nat.descFactorial_zero, Nat.cast_sub (by omega : 4 ≤ 4 * n),
        show (2 : ℕ).factorial = 2 from rfl] at h2
      push_cast at h2; linarith
    have hmul : (n : ℝ) * ((4 * n - 4).choose 2 : ℝ) =
        (n : ℝ) * (4 * (n : ℝ) - 4) * (4 * (n : ℝ) - 5) / 2 := by
      have := congrArg ((n : ℝ) * ·) hc2; linarith
    have hs1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hs2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hs6 : ((4 * n - 6 : ℕ) : ℝ) = 4 * (n : ℝ) - 6 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hs7 : ((4 * n - 7 : ℕ) : ℝ) = 4 * (n : ℝ) - 7 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul] at hr
    push_cast [hs1, hs2, hs6, hs7] at hr hp ⊢; linarith

end Papers.arxiv_2410_11874
