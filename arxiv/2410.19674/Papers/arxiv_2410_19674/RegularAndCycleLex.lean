module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Tarkeshwar
   Singh, "Some Results on Local Distance Antimagic Chromatic Number of Graphs",
   arXiv:2410.19674, https://arxiv.org/abs/2410.19674. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

import PaperLib.Combinatorics.BlockDesign.MagicRectangle
import PaperLib.Combinatorics.FailedZeroForcing.Products
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_19674.MatricesAndBipartiteLex

/-!
# Regular 3-Colorable Graphs and Odd Cycles under Lexicographic Products

Formalizes the regular 3-colorable graph results, complete tripartite products, and odd cycle
lexicographic products (`work1.tex` L529–762) of Almeida and Singh, "Some Results on Local
Distance Antimagic Chromatic Number of Graphs" (`arXiv:2410.19674`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Regular 3-colorable graphs**: `regular_threeColorable_lexProd_bot_even` and
  `regular_threeColorable_lexProd_bot_odd`.
- **Complete tripartite graphs**: `completeTripartite_eq_lex_even` and
  `completeTripartite_eq_lex_odd`.
- **Odd cycles**: `cyclewithemptyeven`, `cyclewithemptyodd`, and
  `cycle_odd_lexProd_bot_eq_three`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_19674

open SimpleGraph

/-! ### 1. Generic Bijection, Weight-Bound, and Cycle Helpers -/

private lemma bijOn_sum_shift {α β : Type*} {f : α → ℕ} {g : β → ℕ} {N₁ N₂ : ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 N₁))
    (hg : Set.BijOn g Set.univ (Set.Icc 1 N₂)) :
    Set.BijOn (Sum.elim f (fun b ↦ g b + N₁)) Set.univ (Set.Icc 1 (N₁ + N₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | b) _
    · have ha := Set.mem_Icc.mp (hf.mapsTo (Set.mem_univ a))
      simp only [Sum.elim_inl]
      exact ⟨ha.1, by omega⟩
    · have hb := Set.mem_Icc.mp (hg.mapsTo (Set.mem_univ b))
      simp only [Sum.elim_inr]
      exact ⟨by omega, by omega⟩
  · rintro (a₁ | b₁) _ (a₂ | b₂) _ heq
    · exact congrArg Sum.inl (hf.injOn (Set.mem_univ a₁) (Set.mem_univ a₂) heq)
    · have ha := Set.mem_Icc.mp (hf.mapsTo (Set.mem_univ a₁))
      have hb := Set.mem_Icc.mp (hg.mapsTo (Set.mem_univ b₂))
      simp only [Sum.elim_inl, Sum.elim_inr] at heq
      omega
    · have hb := Set.mem_Icc.mp (hg.mapsTo (Set.mem_univ b₁))
      have ha := Set.mem_Icc.mp (hf.mapsTo (Set.mem_univ a₂))
      simp only [Sum.elim_inl, Sum.elim_inr] at heq
      omega
    · exact congrArg Sum.inr (hg.injOn (Set.mem_univ b₁) (Set.mem_univ b₂) (by
        simp only [Sum.elim_inr] at heq
        omega))
  · intro y hy
    rw [Set.mem_Icc] at hy
    by_cases hyn : y ≤ N₁
    · obtain ⟨a, _, ha⟩ := hf.surjOn (show y ∈ Set.Icc 1 N₁ from ⟨hy.1, hyn⟩)
      exact ⟨Sum.inl a, Set.mem_univ _, ha⟩
    · obtain ⟨b, _, hb⟩ := hg.surjOn (show y - N₁ ∈ Set.Icc 1 N₂ from ⟨by omega, by omega⟩)
      exact ⟨Sum.inr b, Set.mem_univ _, by simp only [Sum.elim_inr]; omega⟩

private lemma lexProd_bot_le_three_of_weights
    {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    [DecidableRel (G.lexProd (⊥ : SimpleGraph (Fin n))).Adj] {f : V × Fin n → ℕ}
    (hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (V × Fin n))))
    {w₀ w₁ w₂ : ℕ}
    (hproper : ∀ p q : V × Fin n, (G.lexProd (⊥ : SimpleGraph (Fin n))).Adj p q →
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p ≠
        (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f q)
    (hmem : ∀ p : V × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p ∈ ({w₀, w₁, w₂} : Set ℕ)) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤ 3 := by
  have hf_lda : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, fun p q hpq ↦ hproper p q hpq⟩
  have hw_sub :
      (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {w₀, w₁, w₂} := by
    rintro y hy
    obtain ⟨p, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    exact hmem p
  have h3 : ({w₀, w₁, w₂} : Set ℕ).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  have hnc : ((G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 3 :=
    (Set.ncard_le_ncard hw_sub (Set.toFinite _)).trans h3
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf_lda).trans
    (Nat.cast_le.mpr hnc)

private lemma fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma cycleGraph_adj_eq_add_one_or_sub {m : ℕ} [NeZero m] (hm3 : 3 ≤ m)
    {u v : Fin m} :
    (cycleGraph m).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj']
  have hone : ∀ x : Fin m, x.val = 1 ↔ x = 1 := fun x ↦ by
    constructor
    · intro hx
      exact Fin.ext (by rw [hx, Fin.val_one' m, Nat.mod_eq_of_lt (by omega)])
    · intro hx
      rw [hx, Fin.val_one' m, Nat.mod_eq_of_lt (by omega)]
  rw [hone, hone, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  constructor
  · rintro (h | h)
    · exact Or.inr (by rw [h, add_comm])
    · exact Or.inl (by rw [h, add_comm])
  · rintro (h | h)
    · exact Or.inr (by rw [h, add_comm])
    · exact Or.inl (by rw [h, add_comm])

private lemma cycleGraph_neighborFinset_three_le {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (v : Fin m) :
    (cycleGraph m).neighborFinset v = {v - 1, v + 1} := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  exact cycleGraph_neighborFinset

private lemma cycleGraph_sub_one_ne_add_one {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (v : Fin m) :
    v - 1 ≠ v + 1 := by
  intro h
  have h2 : (1 + 1 : Fin m) = 0 := by
    calc (1 + 1 : Fin m) = (v + 1) - (v - 1) := by abel
      _ = 0 := by rw [h, sub_self]
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one' m, h1m, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  omega

private lemma not_colorable_two_cycleGraph_of_odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    ¬ (cycleGraph m).Colorable 2 := by
  rintro ⟨c⟩
  have instNeZero : NeZero m := ⟨by omega⟩
  let v : ℕ → Fin m := fun k ↦ ⟨k % m, Nat.mod_lt _ (by omega)⟩
  have hv_succ : ∀ k : ℕ, v (k + 1) = v k + 1 := fun k ↦ by
    apply Fin.ext
    have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [v, Fin.val_add, Fin.val_one' m, h1m, Nat.mod_add_mod]
  have hadj : ∀ k : ℕ, (cycleGraph m).Adj (v k) (v (k + 1)) := fun k ↦ by
    rw [cycleGraph_adj_eq_add_one_or_sub hm3]
    left
    exact hv_succ k
  have hpar : ∀ k : ℕ, c (v k) = c (v 0) ↔ Even k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hne : c (v k) ≠ c (v (k + 1)) := c.valid (hadj k)
      have h01 : ∀ a b : Fin 2, a ≠ b → (b = c (v 0) ↔ a ≠ c (v 0)) := fun a b hab ↦ by
        have ha := a.isLt
        have hb := b.isLt
        have hc := (c (v 0)).isLt
        simp only [Fin.ext_iff, ne_eq] at hab ⊢
        omega
      rw [Nat.even_add_one, ← ih]
      exact h01 (c (v k)) (c (v (k + 1))) hne
  have hcast : v m = v 0 := Fin.ext (by simp [v])
  have hev : Even m := (hpar m).mp (by rw [hcast])
  exact (Nat.not_odd_iff_even.mpr hev) hmo

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : Fin m) :
    (j + 1).val = if j.val + 1 = m then 0 else j.val + 1 := by
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, Fin.val_one' m, h1m]
  have hj : j.val < m := j.isLt
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (j : Fin m) :
    (j - 1).val = if j.val = 0 then m - 1 else j.val - 1 := by
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_sub, Fin.val_one' m, h1m]
  have hj : j.val < m := j.isLt
  split_ifs with h
  · rw [h]
    simp only [Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  · have hsum : m - 1 + j.val = (j.val - 1) + m := by omega
    rw [hsum, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_add_one {m : ℕ} [NeZero m] (hm3 : 3 ≤ m) (j : Fin m) :
    (j + 1) + 1 = j + 2 := by
  rw [add_assoc]
  congr 1
  exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m)])

private lemma chromaticNumber_cycleGraph_of_odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    (cycleGraph m).chromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by norm_num,
    chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨⟨Coloring.mk
    (fun i : Fin m ↦
      if i.val = m - 1 then (2 : Fin 3) else (⟨i.val % 2, by omega⟩ : Fin 3))
    ?_⟩, not_colorable_two_cycleGraph_of_odd hm3 hmo⟩
  intro u v huv
  obtain ⟨t, rfl⟩ := hmo
  rw [cycleGraph_adj_eq_add_one_or_sub hm3] at huv
  have hstep : ∀ a b : Fin (2 * t + 1), b = a + 1 →
      (if a.val = 2 * t + 1 - 1 then (2 : Fin 3) else ⟨a.val % 2, by omega⟩) ≠
        (if b.val = 2 * t + 1 - 1 then (2 : Fin 3) else ⟨b.val % 2, by omega⟩) := by
    intro a b hab
    have hbv := fin_add_one_val (by omega) a
    rw [← hab] at hbv
    have ha : a.val < 2 * t + 1 := a.isLt
    intro heq
    have hval := congrArg Fin.val heq
    split_ifs at hbv hval <;> simp only [Fin.val_two] at hval <;> omega
  rcases huv with rfl | rfl
  · exact hstep u (u + 1) rfl
  · exact (hstep v (v + 1) rfl).symm

/-! ### 2. Regular 3-Colorable Graphs (`work1.tex:529-602`) -/

private lemma regular_threeColorable_classes_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree (2 * r))
    (hχ : G.chromaticNumber = 3) (c : G.Coloring (Fin 3)) :
    1 ≤ r ∧
      1 ≤ (Finset.univ.filter fun v ↦ c v = 0).card ∧
      1 ≤ (Finset.univ.filter fun v ↦ c v = 1).card ∧
      1 ≤ (Finset.univ.filter fun v ↦ c v = 2).card := by
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
      rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u, hr0, mul_zero] at hpos
      omega
    have hcol : G.Colorable 1 := colorable_one_iff.mpr hbot
    have hle : G.chromaticNumber ≤ 1 := hcol.chromaticNumber_le
    rw [hχ] at hle
    exact absurd hle (by decide)
  have hsurj : Function.Surjective c :=
    le_chromaticNumber_iff_forall_surjective.mp (hχ ▸ le_rfl) c
  have hclass : ∀ i : Fin 3, 1 ≤ (Finset.univ.filter fun v ↦ c v = i).card := fun i ↦ by
    obtain ⟨v, hv⟩ := hsurj i
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  exact ⟨hr, hclass 0, hclass 1, hclass 2⟩

private lemma regular_threeColorable_lexProd_bot_of_matrices
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r n : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hχ : G.chromaticNumber = 3) (c : G.Coloring (Fin 3))
    (hsplit : ∀ v : V, ∀ i : Fin 3, i ≠ c v →
      (Finset.univ.filter (fun w ↦ G.Adj v w ∧ c w = i)).card = r)
    (hk1 : 1 ≤ (Finset.univ.filter fun v ↦ c v = 0).card)
    (hs1 : 1 ≤ (Finset.univ.filter fun v ↦ c v = 1).card)
    (ht1 : 1 ≤ (Finset.univ.filter fun v ↦ c v = 2).card)
    (M₀ : Matrix (Fin n) (Fin (Finset.univ.filter fun v ↦ c v = 0).card) ℕ)
    (M₁ : Matrix (Fin n) (Fin (Finset.univ.filter fun v ↦ c v = 1).card) ℕ)
    (M₂ : Matrix (Fin n) (Fin (Finset.univ.filter fun v ↦ c v = 2).card) ℕ)
    (hM₀_bij : Set.BijOn
      (fun p : Fin n × Fin (Finset.univ.filter fun v ↦ c v = 0).card ↦ M₀ p.1 p.2)
      Set.univ (Set.Icc 1 (n * (Finset.univ.filter fun v ↦ c v = 0).card)))
    (hM₁_bij : Set.BijOn
      (fun p : Fin n × Fin (Finset.univ.filter fun v ↦ c v = 1).card ↦ M₁ p.1 p.2)
      Set.univ (Set.Icc 1 (n * (Finset.univ.filter fun v ↦ c v = 1).card)))
    (hM₂_bij : Set.BijOn
      (fun p : Fin n × Fin (Finset.univ.filter fun v ↦ c v = 2).card ↦ M₂ p.1 p.2)
      Set.univ (Set.Icc 1 (n * (Finset.univ.filter fun v ↦ c v = 2).card)))
    (hM₀_sum : ∀ j : Fin (Finset.univ.filter fun v ↦ c v = 0).card,
      2 * ∑ i : Fin n, M₀ i j = n * (n * (Finset.univ.filter fun v ↦ c v = 0).card + 1))
    (hM₁_sum : ∀ j : Fin (Finset.univ.filter fun v ↦ c v = 1).card,
      2 * ∑ i : Fin n, M₁ i j = n * (n * (Finset.univ.filter fun v ↦ c v = 1).card + 1))
    (hM₂_sum : ∀ j : Fin (Finset.univ.filter fun v ↦ c v = 2).card,
      2 * ∑ i : Fin n, M₂ i j = n * (n * (Finset.univ.filter fun v ↦ c v = 2).card + 1)) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 3 := by
  classical
  let V₀ : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let V₁ : Finset V := Finset.univ.filter fun v ↦ c v = 1
  let V₂ : Finset V := Finset.univ.filter fun v ↦ c v = 2
  let k : ℕ := V₀.card
  let s : ℕ := V₁.card
  let t : ℕ := V₂.card
  have hV₀_card : Fintype.card V₀ = k := Fintype.card_coe V₀
  have hV₁_card : Fintype.card V₁ = s := Fintype.card_coe V₁
  have hV₂_card : Fintype.card V₂ = t := Fintype.card_coe V₂
  let e₀ : V₀ ≃ Fin k := Fintype.equivFinOfCardEq hV₀_card
  let e₁ : V₁ ≃ Fin s := Fintype.equivFinOfCardEq hV₁_card
  let e₂ : V₂ ≃ Fin t := Fintype.equivFinOfCardEq hV₂_card
  have hcardV : Fintype.card V = k + s + t := by
    have hd01 : Disjoint V₀ V₁ := Finset.disjoint_left.mpr fun v hv0 hv1 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V₀, V₁] at hv0 hv1
      omega
    have hd012 : Disjoint (V₀ ∪ V₁) V₂ := Finset.disjoint_left.mpr fun v hv01 hv2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, V₀, V₁, V₂]
        at hv01 hv2
      omega
    have hunion : V₀ ∪ V₁ ∪ V₂ = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        V₀, V₁, V₂]
      rcases fin3_eq_cases (c v) with h | h | h <;> simp [h]
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01]
  let eV : V ≃ Fin k ⊕ (Fin s ⊕ Fin t) :=
    { toFun := fun v ↦
        if hv0 : c v = 0 then Sum.inl (e₀ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩⟩)
        else if hv1 : c v = 1 then
          Sum.inr (Sum.inl (e₁ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩⟩))
        else
          Sum.inr (Sum.inr (e₂ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by
            rcases fin3_eq_cases (c v) with h | h | h
            · exact absurd h hv0
            · exact absurd h hv1
            · exact h⟩⟩))
      invFun := fun
        | Sum.inl j => (e₀.symm j).1
        | Sum.inr (Sum.inl j) => (e₁.symm j).1
        | Sum.inr (Sum.inr j) => (e₂.symm j).1
      left_inv := fun v ↦ by
        by_cases hv0 : c v = 0
        · simp [hv0]
        · by_cases hv1 : c v = 1
          · simp [hv1]
          · simp [hv0, hv1]
      right_inv := by
        rintro (j | (j | j))
        · have hj : c (e₀.symm j).1 = 0 := (Finset.mem_filter.mp (e₀.symm j).2).2
          simp [hj]
        · have hj : c (e₁.symm j).1 = 1 := (Finset.mem_filter.mp (e₁.symm j).2).2
          simp [hj]
        · have hj : c (e₂.symm j).1 = 2 := (Finset.mem_filter.mp (e₂.symm j).2).2
          simp [hj] }
  have heV_0 : ∀ {v : V} {j : Fin k}, eV v = Sum.inl j → c v = 0 := fun {v j} hv ↦ by
    dsimp [eV] at hv
    split_ifs at hv with h0 h1
    exact h0
  have heV_1 : ∀ {v : V} {j : Fin s}, eV v = Sum.inr (Sum.inl j) → c v = 1 := fun {v j} hv ↦ by
    dsimp [eV] at hv
    split_ifs at hv with h0 h1
    · exact h1
    · cases hv
  have heV_2 : ∀ {v : V} {j : Fin t}, eV v = Sum.inr (Sum.inr j) → c v = 2 := fun {v j} hv ↦ by
    dsimp [eV] at hv
    split_ifs at hv with h0 h1
    · cases hv
    · have h0v : (c v).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have h1v : (c v).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
      have hcv := (c v).isLt
      exact Fin.ext (by omega)
  have hlower :
      3 ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    calc (3 : ℕ∞)
        = G.chromaticNumber := hχ.symm
      _ = (G.lexProd (⊥ : SimpleGraph (Fin n))).chromaticNumber :=
          (chromaticNumber_lexProd_bot G (Fin n)).symm
      _ ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber :=
          chromaticNumber_le_localDistanceAntimagicChromaticNumber _
  refine le_antisymm ?_ hlower
  let f : V × Fin n → ℕ := fun p ↦
    match eV p.1 with
    | Sum.inl j => M₀ p.2 j
    | Sum.inr (Sum.inl j) => M₁ p.2 j + n * k
    | Sum.inr (Sum.inr j) => M₂ p.2 j + n * (k + s)
  let ψ : V × Fin n ≃ (Fin n × Fin k) ⊕ ((Fin n × Fin s) ⊕ (Fin n × Fin t)) :=
    { toFun := fun p ↦ match eV p.1 with
        | Sum.inl j => Sum.inl (p.2, j)
        | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (p.2, j))
        | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr (p.2, j))
      invFun := fun
        | Sum.inl q => (eV.symm (Sum.inl q.2), q.1)
        | Sum.inr (Sum.inl q) => (eV.symm (Sum.inr (Sum.inl q.2)), q.1)
        | Sum.inr (Sum.inr q) => (eV.symm (Sum.inr (Sum.inr q.2)), q.1)
      left_inv := fun ⟨v, i⟩ ↦ by
        dsimp only
        cases hv : eV v with
        | inl j => simp [← hv, eV.symm_apply_apply]
        | inr bc =>
          cases bc with
          | inl j => simp [← hv, eV.symm_apply_apply]
          | inr j => simp [← hv, eV.symm_apply_apply]
      right_inv := by
        rintro (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)) <;> simp }
  have hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (V × Fin n))) := by
    have hcard_vf : Fintype.card (V × Fin n) = n * k + (n * s + n * t) := by
      rw [Fintype.card_prod, Fintype.card_fin, hcardV]
      ring
    have h12 : Set.BijOn
        (Sum.elim (fun q : Fin n × Fin s ↦ M₁ q.1 q.2)
          (fun q : Fin n × Fin t ↦ M₂ q.1 q.2 + n * s))
        Set.univ (Set.Icc 1 (n * s + n * t)) := bijOn_sum_shift hM₁_bij hM₂_bij
    have h012 := bijOn_sum_shift hM₀_bij h12
    have hf_eq : f = (Sum.elim (fun q : Fin n × Fin k ↦ M₀ q.1 q.2)
        (fun q ↦ Sum.elim (fun q : Fin n × Fin s ↦ M₁ q.1 q.2)
          (fun q : Fin n × Fin t ↦ M₂ q.1 q.2 + n * s) q + n * k)) ∘ ψ := by
      ext ⟨v, i⟩
      cases hev : eV v with
      | inl j =>
        dsimp only [f, ψ, Equiv.coe_fn_mk, Function.comp_apply]
        rw [hev]
        rfl
      | inr bc =>
        cases bc with
        | inl j =>
          dsimp only [f, ψ, Equiv.coe_fn_mk, Function.comp_apply]
          rw [hev]
          rfl
        | inr j =>
          dsimp only [f, ψ, Equiv.coe_fn_mk, Function.comp_apply]
          rw [hev]
          dsimp only [Sum.elim]
          ring
    rw [hcard_vf, hf_eq]
    exact h012.comp ψ.bijective.bijOn_univ
  let F₀ : ℕ := n * (n * k + 1) / 2
  let F₁ : ℕ := n * (n * s + 1) / 2 + n ^ 2 * k
  let F₂ : ℕ := n * (n * t + 1) / 2 + n ^ 2 * (k + s)
  have hF₀_two : 2 * F₀ = n ^ 2 * k + n := by
    have h := hM₀_sum ⟨0, hk1⟩
    change 2 * ∑ i : Fin n, M₀ i ⟨0, hk1⟩ = n * (n * k + 1) at h
    have hdiv : 2 * (n * (n * k + 1) / 2) = n * (n * k + 1) := by omega
    dsimp only [F₀]
    rw [hdiv]
    ring
  have hF₁_two : 2 * F₁ = n ^ 2 * (2 * k + s) + n := by
    have h := hM₁_sum ⟨0, hs1⟩
    change 2 * ∑ i : Fin n, M₁ i ⟨0, hs1⟩ = n * (n * s + 1) at h
    have hdiv : 2 * (n * (n * s + 1) / 2) = n * (n * s + 1) := by omega
    dsimp only [F₁]
    rw [mul_add, hdiv]
    ring
  have hF₂_two : 2 * F₂ = n ^ 2 * (2 * k + 2 * s + t) + n := by
    have h := hM₂_sum ⟨0, ht1⟩
    change 2 * ∑ i : Fin n, M₂ i ⟨0, ht1⟩ = n * (n * t + 1) at h
    have hdiv : 2 * (n * (n * t + 1) / 2) = n * (n * t + 1) := by omega
    dsimp only [F₂]
    rw [mul_add, hdiv]
    ring
  have hk_pos : 1 ≤ k := hk1
  have hs_pos : 1 ≤ s := hs1
  have ht_pos : 1 ≤ t := ht1
  have hF₀₁ : F₀ < F₁ := by
    have hmul : k < 2 * k + s := by omega
    have hlt : n ^ 2 * k + n < n ^ 2 * (2 * k + s) + n := by nlinarith
    have h2lt : 2 * F₀ < 2 * F₁ := by rw [hF₀_two, hF₁_two]; exact hlt
    omega
  have hF₁₂ : F₁ < F₂ := by
    have hmul : 2 * k + s < 2 * k + 2 * s + t := by omega
    have hlt : n ^ 2 * (2 * k + s) + n < n ^ 2 * (2 * k + 2 * s + t) + n := by nlinarith
    have h2lt : 2 * F₁ < 2 * F₂ := by rw [hF₁_two, hF₂_two]; exact hlt
    omega
  have hfib : ∀ v : V,
      ∑ x : Fin n, f (v, x) = if c v = 0 then F₀ else if c v = 1 then F₁ else F₂ := fun v ↦ by
    cases hev : eV v with
    | inl j =>
      have hv0 : c v = 0 := heV_0 hev
      have hsum : ∑ x : Fin n, f (v, x) = ∑ x : Fin n, M₀ x j :=
        Finset.sum_congr rfl fun x _ ↦ by dsimp [f]; rw [hev]
      have h2 := hM₀_sum j
      change 2 * ∑ x : Fin n, M₀ x j = n * (n * k + 1) at h2
      simp only [hv0, ↓reduceIte, F₀]
      rw [hsum]
      omega
    | inr bc =>
      cases bc with
      | inl j =>
        have hv1 : c v = 1 := heV_1 hev
        have hsum : ∑ x : Fin n, f (v, x) = (∑ x : Fin n, M₁ x j) + n * (n * k) := by
          have hcon : ∑ x : Fin n, f (v, x) = ∑ x : Fin n, (M₁ x j + n * k) :=
            Finset.sum_congr rfl fun x _ ↦ by dsimp [f]; rw [hev]
          rw [hcon, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        have h2 := hM₁_sum j
        change 2 * ∑ x : Fin n, M₁ x j = n * (n * s + 1) at h2
        simp only [hv1, one_ne_zero, ↓reduceIte, F₁]
        rw [hsum]
        have hsq : n * (n * k) = n ^ 2 * k := by ring
        omega
      | inr j =>
        have hv2 : c v = 2 := heV_2 hev
        have hsum : ∑ x : Fin n, f (v, x) = (∑ x : Fin n, M₂ x j) + n * (n * (k + s)) := by
          have hcon : ∑ x : Fin n, f (v, x) = ∑ x : Fin n, (M₂ x j + n * (k + s)) :=
            Finset.sum_congr rfl fun x _ ↦ by dsimp [f]; rw [hev]
          rw [hcon, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        have h2 := hM₂_sum j
        change 2 * ∑ x : Fin n, M₂ x j = n * (n * t + 1) at h2
        simp only [hv2, Fin.reduceEq, ↓reduceIte, F₂]
        rw [hsum]
        have hsq : n * (n * (k + s)) = n ^ 2 * (k + s) := by ring
        omega
  let w₀ : ℕ := r * (F₁ + F₂)
  let w₁ : ℕ := r * (F₀ + F₂)
  let w₂ : ℕ := r * (F₀ + F₁)
  have hw_val : ∀ p : V × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p =
        if c p.1 = 0 then w₀ else if c p.1 = 1 then w₁ else w₂ := fun ⟨u, i⟩ ↦ by
    rw [neighborSum_lexProd_bot]
    let S₀ : Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ c w = 0
    let S₁ : Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ c w = 1
    let S₂ : Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ c w = 2
    have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun w hw0 hw1 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀, S₁] at hw0 hw1
      omega
    have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.mpr fun w hw01 hw2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S₁, S₂]
        at hw01 hw2
      omega
    have hunion : S₀ ∪ S₁ ∪ S₂ = G.neighborFinset u := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset,
        S₀, S₁, S₂]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases fin3_eq_cases (c w) with hc | hc | hc
        · exact Or.inl (Or.inl ⟨h, hc⟩)
        · exact Or.inl (Or.inr ⟨h, hc⟩)
        · exact Or.inr ⟨h, hc⟩
    have hsplit_sum :
        ∑ v ∈ G.neighborFinset u, ∑ x : Fin n, f (v, x) =
          S₀.card * F₀ + S₁.card * F₁ + S₂.card * F₂ := by
      rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
      have hs0 : ∑ v ∈ S₀, ∑ x : Fin n, f (v, x) = S₀.card * F₀ := by
        rw [Finset.sum_eq_card_nsmul (b := F₀) fun v hv ↦ by
          rw [hfib v, (Finset.mem_filter.mp hv).2.2]; simp, smul_eq_mul]
      have hs1 : ∑ v ∈ S₁, ∑ x : Fin n, f (v, x) = S₁.card * F₁ := by
        rw [Finset.sum_eq_card_nsmul (b := F₁) fun v hv ↦ by
          rw [hfib v, (Finset.mem_filter.mp hv).2.2]; simp, smul_eq_mul]
      have hs2 : ∑ v ∈ S₂, ∑ x : Fin n, f (v, x) = S₂.card * F₂ := by
        rw [Finset.sum_eq_card_nsmul (b := F₂) fun v hv ↦ by
          rw [hfib v, (Finset.mem_filter.mp hv).2.2]; simp, smul_eq_mul]
      rw [hs0, hs1, hs2]
    have hself_empty : ∀ j : Fin 3, c u = j →
        (Finset.univ.filter fun w ↦ G.Adj u w ∧ c w = j).card = 0 := fun j hj ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ ⟨hadj, hcw⟩
      exact c.valid hadj (hj.trans hcw.symm)
    rw [hsplit_sum]
    rcases fin3_eq_cases (c u) with hcu | hcu | hcu
    · have hc0 : S₀.card = 0 := hself_empty 0 hcu
      have hc1 : S₁.card = r := hsplit u 1 (by simp [hcu])
      have hc2 : S₂.card = r := hsplit u 2 (by simp [hcu])
      rw [hc0, hc1, hc2]
      simp only [hcu, ↓reduceIte, w₀]
      ring
    · have hc0 : S₀.card = r := hsplit u 0 (by simp [hcu])
      have hc1 : S₁.card = 0 := hself_empty 1 hcu
      have hc2 : S₂.card = r := hsplit u 2 (by simp [hcu])
      rw [hc0, hc1, hc2]
      simp only [hcu, one_ne_zero, ↓reduceIte, w₁]
      ring
    · have hc0 : S₀.card = r := hsplit u 0 (by simp [hcu])
      have hc1 : S₁.card = r := hsplit u 1 (by simp [hcu])
      have hc2 : S₂.card = 0 := hself_empty 2 hcu
      rw [hc0, hc1, hc2]
      simp only [hcu, Fin.reduceEq, ↓reduceIte, w₂]
      ring
  have hw₀₁ : w₁ < w₀ := by
    dsimp [w₀, w₁]
    nlinarith
  have hw₁₂ : w₂ < w₁ := by
    dsimp [w₁, w₂]
    nlinarith
  have hproper : ∀ p q : V × Fin n, (G.lexProd (⊥ : SimpleGraph (Fin n))).Adj p q →
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p ≠
        (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f q := by
    intro p q hpq
    rw [hw_val p, hw_val q]
    have hne : c p.1 ≠ c q.1 := c.valid (lexProd_bot_adj.mp hpq)
    rcases fin3_eq_cases (c p.1) with hcp | hcp | hcp <;>
      rcases fin3_eq_cases (c q.1) with hcq | hcq | hcq
    · exact absurd (hcp.trans hcq.symm) hne
    · simp only [hcp, hcq, ↓reduceIte, one_ne_zero]; omega
    · simp only [hcp, hcq, ↓reduceIte, Fin.reduceEq]; omega
    · simp only [hcp, hcq, ↓reduceIte, one_ne_zero]; omega
    · exact absurd (hcp.trans hcq.symm) hne
    · simp only [hcp, hcq, ↓reduceIte, one_ne_zero, Fin.reduceEq]; omega
    · simp only [hcp, hcq, ↓reduceIte, Fin.reduceEq]; omega
    · simp only [hcp, hcq, ↓reduceIte, one_ne_zero, Fin.reduceEq]; omega
    · exact absurd (hcp.trans hcq.symm) hne
  have hmem : ∀ p : V × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p ∈ ({w₀, w₁, w₂} : Set ℕ) := by
    intro p
    rw [hw_val p]
    split_ifs <;> simp
  exact lexProd_bot_le_three_of_weights hf_bij hproper hmem

/-- **Regular 3-colorable graphs with even `n ≥ 2`** (`work1.tex:529-553`): if `G` is
`2r`-regular with `χ(G) = 3` and every vertex has `r` neighbors in each of the other two color
classes of a 3-coloring `c`, then `χ_{ld}(G[K_n^c]) = 3`. -/
theorem regular_threeColorable_lexProd_bot_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r n : ℕ} (hn : 2 ≤ n) (hne : Even n)
    (hreg : G.IsRegularOfDegree (2 * r)) (hχ : G.chromaticNumber = 3)
    (c : G.Coloring (Fin 3))
    (hsplit : ∀ v : V, ∀ i : Fin 3, i ≠ c v →
      (Finset.univ.filter (fun w ↦ G.Adj v w ∧ c w = i)).card = r) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 3 := by
  obtain ⟨hr, hk1, hs1, ht1⟩ := regular_threeColorable_classes_pos hreg hχ c
  exact regular_threeColorable_lexProd_bot_of_matrices (by omega) hr hχ c hsplit
    hk1 hs1 ht1 (matrixA n _) (matrixA n _) (matrixA n _)
    (matrixA_bijOn n _) (matrixA_bijOn n _) (matrixA_bijOn n _)
    (fun j ↦ matrixA_two_mul_sum_col hne j)
    (fun j ↦ matrixA_two_mul_sum_col hne j)
    (fun j ↦ matrixA_two_mul_sum_col hne j)

/-- **Regular 3-colorable graphs with odd `n ≥ 3`** (`work1.tex:563-595`, repaired for `n ≥ 3`):
if `G` is `2r`-regular with `χ(G) = 3`, all three color classes of `c` have odd size, and every
vertex has `r` neighbors in each of the other two color classes, then `χ_{ld}(G[K_n^c]) = 3`. -/
theorem regular_threeColorable_lexProd_bot_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r n : ℕ} (hn : 3 ≤ n) (hno : Odd n)
    (hreg : G.IsRegularOfDegree (2 * r)) (hχ : G.chromaticNumber = 3)
    (c : G.Coloring (Fin 3))
    (hsplit : ∀ v : V, ∀ i : Fin 3, i ≠ c v →
      (Finset.univ.filter (fun w ↦ G.Adj v w ∧ c w = i)).card = r)
    (hk : Odd (Finset.univ.filter fun v ↦ c v = 0).card)
    (hs : Odd (Finset.univ.filter fun v ↦ c v = 1).card)
    (ht : Odd (Finset.univ.filter fun v ↦ c v = 2).card) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 3 := by
  obtain ⟨hr, hk1, hs1, ht1⟩ := regular_threeColorable_classes_pos hreg hχ c
  obtain ⟨M₀, hM₀⟩ := Matrix.exists_isColumnMagicRectangle_of_odd hn hno hk1 hk
  obtain ⟨M₁, hM₁⟩ := Matrix.exists_isColumnMagicRectangle_of_odd hn hno hs1 hs
  obtain ⟨M₂, hM₂⟩ := Matrix.exists_isColumnMagicRectangle_of_odd hn hno ht1 ht
  exact regular_threeColorable_lexProd_bot_of_matrices (by omega) hr hχ c hsplit
    hk1 hs1 ht1 M₀ M₁ M₂
    (by simpa only [Fintype.card_fin] using hM₀.bijOn)
    (by simpa only [Fintype.card_fin] using hM₁.bijOn)
    (by simpa only [Fintype.card_fin] using hM₂.bijOn)
    (fun j ↦ by simpa only [Fintype.card_fin] using hM₀.two_mul_sum_col j)
    (fun j ↦ by simpa only [Fintype.card_fin] using hM₁.two_mul_sum_col j)
    (fun j ↦ by simpa only [Fintype.card_fin] using hM₂.two_mul_sum_col j)

private lemma completeTripartite_eq_lex_setup (m : ℕ) (hm : 1 ≤ m) :
    (completeMultipartiteGraphFin ![m, m, m]).IsRegularOfDegree (2 * m) ∧
      (completeMultipartiteGraphFin ![m, m, m]).chromaticNumber = 3 ∧
      ∃ c : (completeMultipartiteGraphFin ![m, m, m]).Coloring (Fin 3),
        (∀ v : Σ i : Fin 3, Fin (![m, m, m] i), ∀ i : Fin 3, i ≠ c v →
          (Finset.univ.filter fun w ↦
            (completeMultipartiteGraphFin ![m, m, m]).Adj v w ∧ c w = i).card = m) ∧
        (∀ i : Fin 3,
          (Finset.univ.filter fun v : Σ a : Fin 3, Fin (![m, m, m] a) ↦ c v = i).card = m) := by
  have hval : ∀ x : Fin 3, ![m, m, m] x = m := fun x ↦ by fin_cases x <;> rfl
  have hreg : (completeMultipartiteGraphFin ![m, m, m]).IsRegularOfDegree (2 * m) := by
    rintro ⟨k, j⟩
    rw [degree_completeMultipartiteGraphFin, Fin.sum_univ_three]
    simp only [hval]
    omega
  have hχ : (completeMultipartiteGraphFin ![m, m, m]).chromaticNumber = 3 := by
    let rep : ∀ i : Fin 3, Fin (![m, m, m] i) := fun i ↦
      ⟨0, by rw [hval i]; exact hm⟩
    simpa using completeMultipartiteGraph.chromaticNumber
      (V := fun i : Fin 3 ↦ Fin (![m, m, m] i)) rep
  let c : (completeMultipartiteGraphFin ![m, m, m]).Coloring (Fin 3) :=
    Coloring.mk (fun v ↦ v.1) fun {u v} huv ↦ completeMultipartiteGraphFin_adj.mp huv
  have hclass : ∀ i : Fin 3,
      (Finset.univ.filter fun v : Σ a : Fin 3, Fin (![m, m, m] a) ↦ c v = i).card = m := by
    intro i
    let F := Finset.univ.filter fun v : Σ a : Fin 3, Fin (![m, m, m] a) ↦ c v = i
    have hcard : F.card = ![m, m, m] i := by
      rw [← Fintype.card_coe F, ← Fintype.card_fin (![m, m, m] i)]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨k, b⟩, hb⟩ ↦ by
            have hk : k = i := (Finset.mem_filter.mp hb).2
            exact Fin.cast (by subst hk; rfl) b
          invFun := fun b ↦ ⟨⟨i, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          left_inv := fun ⟨⟨k, b⟩, hb⟩ ↦ by
            have hk : k = i := (Finset.mem_filter.mp hb).2
            subst hk
            rfl
          right_inv := fun b ↦ rfl }
    fin_cases i <;> simpa [F] using hcard
  have hsplit : ∀ v : Σ a : Fin 3, Fin (![m, m, m] a), ∀ i : Fin 3, i ≠ c v →
      (Finset.univ.filter fun w ↦
        (completeMultipartiteGraphFin ![m, m, m]).Adj v w ∧ c w = i).card = m := by
    intro v i hiv
    have hfeq : (Finset.univ.filter fun w : Σ a : Fin 3, Fin (![m, m, m] a) ↦
        (completeMultipartiteGraphFin ![m, m, m]).Adj v w ∧ c w = i) =
        Finset.univ.filter fun w : Σ a : Fin 3, Fin (![m, m, m] a) ↦ c w = i := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, completeMultipartiteGraphFin_adj]
      exact ⟨fun h ↦ h.2, fun h ↦ by
        have hw : w.1 = i := h
        have hv : i ≠ v.1 := hiv
        exact ⟨by rw [hw]; exact hv.symm, h⟩⟩
    rw [hfeq]
    exact hclass i
  exact ⟨hreg, hχ, c, hsplit, hclass⟩

/-- **Balanced complete tripartite graphs with even `n ≥ 2`** (`work1.tex:555-557`):
`χ_{ld}(K_{m,m,m}[K_n^c]) = 3` for all `m ≥ 1` and even `n ≥ 2`. -/
theorem completeTripartite_eq_lex_even {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hne : Even n) :
    ((completeMultipartiteGraphFin ![m, m, m]).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 3 := by
  obtain ⟨hreg, hχ, c, hsplit, _⟩ := completeTripartite_eq_lex_setup m hm
  exact regular_threeColorable_lexProd_bot_even hn hne hreg hχ c hsplit

/-- **Balanced complete tripartite graphs with odd `m, n ≥ 1`** (`work1.tex:596-598`):
`χ_{ld}(K_{m,m,m}[K_n^c]) = 3` for all odd `m ≥ 1` and odd `n ≥ 1`. -/
theorem completeTripartite_eq_lex_odd {m n : ℕ} (hm : 1 ≤ m) (hmo : Odd m) (hn : 1 ≤ n)
    (hno : Odd n) :
    ((completeMultipartiteGraphFin ![m, m, m]).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 3 := by
  by_cases hn1 : n = 1
  · subst hn1
    have e := lexProdUniqueRightIso (completeMultipartiteGraphFin ![m, m, m])
      (⊥ : SimpleGraph (Fin 1))
    rw [e.localDistanceAntimagicChromaticNumber_eq]
    simpa using localDistanceAntimagicChromaticNumber_completeMultipartiteGraphFin ![m, m, m]
      fun i ↦ by fin_cases i <;> simp [hm]
  · have hn3 : 3 ≤ n := by
      obtain ⟨k, rfl⟩ := hno
      omega
    obtain ⟨hreg, hχ, c, hsplit, hclass⟩ := completeTripartite_eq_lex_setup m hm
    exact regular_threeColorable_lexProd_bot_odd hn3 hno hreg hχ c hsplit
      ((hclass 0).symm ▸ hmo) ((hclass 1).symm ▸ hmo) ((hclass 2).symm ▸ hmo)

private lemma cycle_mod_three_setup {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) (hm3d : 3 ∣ m) :
    (cycleGraph m).IsRegularOfDegree (2 * 1) ∧
      (cycleGraph m).chromaticNumber = 3 ∧
      ∃ c : (cycleGraph m).Coloring (Fin 3),
        (∀ v : Fin m, ∀ i : Fin 3, i ≠ c v →
          (Finset.univ.filter fun w ↦ (cycleGraph m).Adj v w ∧ c w = i).card = 1) ∧
        (∀ i : Fin 3, Odd (Finset.univ.filter fun v : Fin m ↦ c v = i).card) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hreg : (cycleGraph (k + 3)).IsRegularOfDegree (2 * 1) :=
    fun _ ↦ cycleGraph_degree_three_le
  have hχ : (cycleGraph (k + 3)).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd hm3 hmo
  obtain ⟨q, hq⟩ := hm3d
  let c : (cycleGraph (k + 3)).Coloring (Fin 3) :=
    Coloring.mk (fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩) fun {u v} huv ↦ by
      rw [cycleGraph_adj_eq_add_one_or_sub hm3] at huv
      intro heq
      have hmod : u.val % 3 = v.val % 3 := congrArg Fin.val heq
      have hstep : ∀ a b : Fin (k + 3), b = a + 1 → a.val % 3 ≠ b.val % 3 := fun a b hab ↦ by
        have hbv := fin_add_one_val (by omega) a
        rw [← hab] at hbv
        have ha : a.val < k + 3 := a.isLt
        split_ifs at hbv <;> omega
      rcases huv with rfl | rfl
      · exact hstep u (u + 1) rfl hmod
      · exact hstep v (v + 1) rfl hmod.symm
  have hc_add : ∀ v : Fin (k + 3), (c (v + 1)).val = (v.val + 1) % 3 := fun v ↦ by
    have hv := fin_add_one_val (by omega) v
    have hvlt : v.val < k + 3 := v.isLt
    change (v + 1).val % 3 = (v.val + 1) % 3
    split_ifs at hv <;> omega
  have hc_sub : ∀ v : Fin (k + 3), (c (v - 1)).val = (v.val + 2) % 3 := fun v ↦ by
    have hv := fin_sub_one_val (by omega) v
    have hvlt : v.val < k + 3 := v.isLt
    change (v - 1).val % 3 = (v.val + 2) % 3
    split_ifs at hv <;> omega
  have hsplit : ∀ v : Fin (k + 3), ∀ i : Fin 3, i ≠ c v →
      (Finset.univ.filter fun w ↦ (cycleGraph (k + 3)).Adj v w ∧ c w = i).card = 1 := by
    intro v i hiv
    have hi3 : i.val < 3 := i.isLt
    have hne_val : i.val ≠ v.val % 3 := fun h ↦ hiv (Fin.ext h)
    have hsub_ne_add : c (v - 1) ≠ c (v + 1) := by
      intro h
      have hval := congrArg Fin.val h
      rw [hc_sub, hc_add] at hval
      omega
    have hfeq : (Finset.univ.filter fun w : Fin (k + 3) ↦
        (cycleGraph (k + 3)).Adj v w ∧ c w = i) =
        if i.val = (v.val + 1) % 3 then {v + 1} else {v - 1} := by
      have hadj_iff : ∀ w : Fin (k + 3), (cycleGraph (k + 3)).Adj v w ↔ w = v - 1 ∨ w = v + 1 :=
        fun w ↦ by
          rw [← (cycleGraph (k + 3)).mem_neighborFinset v w,
            cycleGraph_neighborFinset_three_le hm3 v, Finset.mem_insert, Finset.mem_singleton]
      have hca := hc_add v
      have hcs := hc_sub v
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_iff]
      split_ifs with h1
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcw⟩
          · exact absurd (Fin.ext (by rw [hcw, h1, ← hca])) hsub_ne_add
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Fin.ext (by rw [hca, h1])⟩
      · have h2 : i.val = (v.val + 2) % 3 := by omega
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcw⟩
          · rfl
          · exact absurd (Fin.ext (by rw [hcw, h2, ← hcs])) hsub_ne_add.symm
        · rintro rfl
          exact ⟨Or.inl rfl, Fin.ext (by rw [hcs, h2])⟩
    rw [hfeq]
    split_ifs <;> simp
  have hodd_class : ∀ i : Fin 3,
      Odd (Finset.univ.filter fun v : Fin (k + 3) ↦ c v = i).card := by
    intro i
    let F := Finset.univ.filter fun v : Fin (k + 3) ↦ c v = i
    have hcard : F.card = q := by
      rw [← Fintype.card_coe F, ← Fintype.card_fin q]
      refine Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ ↦ ⟨v.val / 3, by
            have := v.isLt
            omega⟩
          invFun := fun t ↦ ⟨⟨3 * t.val + i.val, by
            have := t.isLt; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
              have := i.isLt; change (3 * t.val + i.val) % 3 = i.val; omega)⟩⟩
          left_inv := fun ⟨v, hv⟩ ↦ by
            have hcv : v.val % 3 = i.val := congrArg Fin.val (Finset.mem_filter.mp hv).2
            exact Subtype.ext (Fin.ext (by dsimp only; omega))
          right_inv := fun t ↦ Fin.ext (by
            have := i.isLt; dsimp only; omega) }
    rw [hcard]
    obtain ⟨a, ha⟩ := hmo
    have hq_odd : q % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hq_odd
  exact ⟨hreg, hχ, c, hsplit, hodd_class⟩

/-- **Odd cycles divisible by `3` with even `n ≥ 2`** (`work1.tex:559-561`, repaired for odd `m
≥ 3` with `3 ∣ m`):
`χ_{ld}(C_m[K_n^c]) = 3`. -/
theorem cyclewithemptyeven {m n : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) (hm3d : 3 ∣ m) (hn : 2 ≤ n)
    (hne : Even n) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber =
      3 := by
  obtain ⟨hreg, hχ, c, hsplit, _⟩ := cycle_mod_three_setup hm3 hmo hm3d
  exact regular_threeColorable_lexProd_bot_even hn hne hreg hχ c hsplit

/-- **Odd cycles divisible by `3` with odd `n ≥ 3`** (`work1.tex:600-602`, repaired for odd `m ≥
3` with `3 ∣ m` and `n ≥ 3`):
`χ_{ld}(C_m[K_n^c]) = 3`. -/
theorem cyclewithemptyodd {m n : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) (hm3d : 3 ∣ m) (hn : 3 ≤ n)
    (hno : Odd n) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber =
      3 := by
  obtain ⟨hreg, hχ, c, hsplit, hodd⟩ := cycle_mod_three_setup hm3 hmo hm3d
  exact regular_threeColorable_lexProd_bot_odd hn hno hreg hχ c hsplit
    (hodd 0) (hodd 1) (hodd 2)

/-! ### 3. General Odd Cycles `C_m[K_n^c]` for Odd `m ≥ 5` and `n ≥ 3` (`work1.tex:604-762`) -/

private def blkOfSum {ka kb kc : ℕ} : Fin ka ⊕ (Fin kb ⊕ Fin kc) → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

private def blockFiberSum (sa sb sc : ℕ) : Fin 3 → ℕ
  | 0 => sa
  | 1 => sb
  | 2 => sc

private lemma exists_cycle_block_columns {n ka kb kc : ℕ}
    (hn : 3 ≤ n) (hka : 1 ≤ ka) (hka_odd : Odd ka) (hkb : 1 ≤ kb) (hkbc : kb = kc) :
    ∃ (colA : Fin ka → Fin n → ℕ) (colB : Fin kb → Fin n → ℕ) (colC : Fin kc → Fin n → ℕ)
      (sa sb sc : ℕ),
      sa < sb ∧ sb < sc ∧
      Set.BijOn (fun p : (Fin ka ⊕ (Fin kb ⊕ Fin kc)) × Fin n ↦
        (Sum.elim colA (Sum.elim colB colC) p.1) p.2)
        Set.univ (Set.Icc 1 (n * (ka + kb + kc))) ∧
      (∀ j, ∑ i : Fin n, colA j i = sa) ∧
      (∀ j, ∑ i : Fin n, colB j i = sb) ∧
      (∀ j, ∑ i : Fin n, colC j i = sc) := by
  by_cases hne : Even n
  · let colA : Fin ka → Fin n → ℕ := fun j i ↦ matrixA n ka i j
    let colB : Fin kb → Fin n → ℕ := fun j i ↦ matrixA n kb i j + n * ka
    let colC : Fin kc → Fin n → ℕ := fun j i ↦ matrixA n kc i j + n * (ka + kb)
    let sa : ℕ := n * (n * ka + 1) / 2
    let sb : ℕ := n * (n * kb + 1) / 2 + n ^ 2 * ka
    let sc : ℕ := n * (n * kc + 1) / 2 + n ^ 2 * (ka + kb)
    have h2a := matrixA_two_mul_sum_col hne (⟨0, hka⟩ : Fin ka)
    have h2b := matrixA_two_mul_sum_col hne (⟨0, hkb⟩ : Fin kb)
    have h2c := matrixA_two_mul_sum_col hne (⟨0, by omega⟩ : Fin kc)
    have hdiva : 2 * (n * (n * ka + 1) / 2) = n * (n * ka + 1) := by omega
    have hdivb : 2 * (n * (n * kb + 1) / 2) = n * (n * kb + 1) := by omega
    have hdivc : 2 * (n * (n * kc + 1) / 2) = n * (n * kc + 1) := by omega
    have hsa : sa < sb := by
      have hmul : n ^ 2 * ka < n ^ 2 * (2 * ka + kb) := by nlinarith
      have h2sa : 2 * sa = n ^ 2 * ka + n := by dsimp only [sa]; rw [hdiva]; ring
      have h2sb : 2 * sb = n ^ 2 * (2 * ka + kb) + n := by
        dsimp only [sb]; rw [mul_add, hdivb]; ring
      omega
    have hsb : sb < sc := by
      have hmul : n ^ 2 * (2 * ka + kb) < n ^ 2 * (2 * ka + 2 * kb + kc) := by nlinarith
      have h2sb : 2 * sb = n ^ 2 * (2 * ka + kb) + n := by
        dsimp only [sb]; rw [mul_add, hdivb]; ring
      have h2sc : 2 * sc = n ^ 2 * (2 * ka + 2 * kb + kc) + n := by
        dsimp only [sc]; rw [mul_add, hdivc]; ring
      omega
    let ψ : (Fin ka ⊕ (Fin kb ⊕ Fin kc)) × Fin n ≃
        (Fin n × Fin ka) ⊕ ((Fin n × Fin kb) ⊕ (Fin n × Fin kc)) :=
      { toFun := fun
          | (Sum.inl j, i) => Sum.inl (i, j)
          | (Sum.inr (Sum.inl j), i) => Sum.inr (Sum.inl (i, j))
          | (Sum.inr (Sum.inr j), i) => Sum.inr (Sum.inr (i, j))
        invFun := fun
          | Sum.inl (i, j) => (Sum.inl j, i)
          | Sum.inr (Sum.inl (i, j)) => (Sum.inr (Sum.inl j), i)
          | Sum.inr (Sum.inr (i, j)) => (Sum.inr (Sum.inr j), i)
        left_inv := by rintro ⟨(j | (j | j)), i⟩ <;> rfl
        right_inv := by rintro (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)) <;> rfl }
    have hbij : Set.BijOn (fun p : (Fin ka ⊕ (Fin kb ⊕ Fin kc)) × Fin n ↦
        (Sum.elim colA (Sum.elim colB colC) p.1) p.2)
        Set.univ (Set.Icc 1 (n * (ka + kb + kc))) := by
      have hbc := bijOn_sum_shift (matrixA_bijOn n kb) (matrixA_bijOn n kc)
      have habc := bijOn_sum_shift (matrixA_bijOn n ka) hbc
      have heq : (fun p : (Fin ka ⊕ (Fin kb ⊕ Fin kc)) × Fin n ↦
          (Sum.elim colA (Sum.elim colB colC) p.1) p.2) =
          (Sum.elim (fun q : Fin n × Fin ka ↦ matrixA n ka q.1 q.2)
            (fun q ↦ Sum.elim (fun q : Fin n × Fin kb ↦ matrixA n kb q.1 q.2)
              (fun q : Fin n × Fin kc ↦ matrixA n kc q.1 q.2 + n * kb) q + n * ka)) ∘ ψ := by
        funext p
        rcases p with ⟨j | (j | j), i⟩
        · rfl
        · rfl
        · dsimp only [Function.comp_apply, ψ, Equiv.coe_fn_mk, colC, Sum.elim]; ring
      rw [heq, show n * (ka + kb + kc) = n * ka + (n * kb + n * kc) by ring]
      exact habc.comp ψ.bijective.bijOn_univ
    refine ⟨colA, colB, colC, sa, sb, sc, hsa, hsb, hbij, ?_, ?_, ?_⟩
    · intro j
      exact matrixA_sum_col hne j
    · intro j
      dsimp [colB, sb]
      rw [Finset.sum_add_distrib, matrixA_sum_col hne j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    · intro j
      dsimp [colC, sc]
      rw [Finset.sum_add_distrib, matrixA_sum_col hne j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
  · subst hkbc
    have hno : Odd n := Nat.not_even_iff_odd.mp hne
    obtain ⟨M, hM⟩ := Matrix.exists_isColumnMagicRectangle_of_odd hn hno hka hka_odd
    let colA : Fin ka → Fin n → ℕ := fun j i ↦ M i j
    let colB : Fin kb → Fin n → ℕ := fun j i ↦ matrixB n kb i j + n * ka
    let colC : Fin kb → Fin n → ℕ := fun j i ↦ matrixC n kb i j + n * ka
    let sa : ℕ := n * (n * ka + 1) / 2
    let sb : ℕ := kb * n ^ 2 - 4 * kb + 2 + n ^ 2 * ka
    let sc : ℕ := kb * n ^ 2 + 4 * kb + n - 2 + n ^ 2 * ka
    have h4 : 4 * kb ≤ kb * n ^ 2 := by
      have hn2 : 9 ≤ n ^ 2 := by nlinarith
      nlinarith
    have hsa : sa < sb := by
      have h2 := hM.two_mul_sum_col ⟨0, hka⟩
      simp only [Fintype.card_fin] at h2
      have hdiv : 2 * sa = n ^ 2 * ka + n := by
        dsimp [sa]
        have : n ^ 2 * ka + n = n * (n * ka + 1) := by ring
        omega
      have hnlt : n < n ^ 2 * ka := by
        have h1 : n * 3 ≤ n * n := Nat.mul_le_mul_left n hn
        have h2' : n * n ≤ n * n * ka := Nat.le_mul_of_pos_right _ hka
        have hsq : n ^ 2 * ka = n * n * ka := by ring
        omega
      have h9 : 9 * kb ≤ kb * n ^ 2 := by
        have hn2 : 9 ≤ n ^ 2 := by nlinarith
        nlinarith
      dsimp [sb]
      omega
    have hsb : sb < sc := by
      dsimp [sb, sc]
      omega
    let ψ : (Fin ka ⊕ (Fin kb ⊕ Fin kb)) × Fin n ≃
        (Fin n × Fin ka) ⊕ ((Fin n × Fin kb) ⊕ (Fin n × Fin kb)) :=
      { toFun := fun
          | (Sum.inl j, i) => Sum.inl (i, j)
          | (Sum.inr (Sum.inl j), i) => Sum.inr (Sum.inl (i, j))
          | (Sum.inr (Sum.inr j), i) => Sum.inr (Sum.inr (i, j))
        invFun := fun
          | Sum.inl (i, j) => (Sum.inl j, i)
          | Sum.inr (Sum.inl (i, j)) => (Sum.inr (Sum.inl j), i)
          | Sum.inr (Sum.inr (i, j)) => (Sum.inr (Sum.inr j), i)
        left_inv := by rintro ⟨(j | (j | j)), i⟩ <;> rfl
        right_inv := by rintro (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)) <;> rfl }
    have hbij : Set.BijOn (fun p : (Fin ka ⊕ (Fin kb ⊕ Fin kb)) × Fin n ↦
        (Sum.elim colA (Sum.elim colB colC) p.1) p.2)
        Set.univ (Set.Icc 1 (n * (ka + kb + kb))) := by
      have hM_bij : Set.BijOn (fun q : Fin n × Fin ka ↦ M q.1 q.2) Set.univ (Set.Icc 1 (n * ka)) :=
        by simpa only [Fintype.card_fin] using hM.bijOn
      have hBC_bij := matrixBC_bijOn (m := kb) hn
      have habc := bijOn_sum_shift hM_bij hBC_bij
      have heq : (fun p : (Fin ka ⊕ (Fin kb ⊕ Fin kb)) × Fin n ↦
          (Sum.elim colA (Sum.elim colB colC) p.1) p.2) =
          (Sum.elim (fun q : Fin n × Fin ka ↦ M q.1 q.2)
            (fun q ↦ Sum.elim (fun q : Fin n × Fin kb ↦ matrixB n kb q.1 q.2)
              (fun q : Fin n × Fin kb ↦ matrixC n kb q.1 q.2) q + n * ka)) ∘ ψ := by
        funext p
        rcases p with ⟨j | (j | j), i⟩ <;> rfl
      rw [heq, show n * (ka + kb + kb) = n * ka + 2 * kb * n by ring]
      exact habc.comp ψ.bijective.bijOn_univ
    refine ⟨colA, colB, colC, sa, sb, sc, hsa, hsb, hbij, ?_, ?_, ?_⟩
    · intro j
      simpa only [colA, Fintype.card_fin] using hM.sum_col j
    · intro j
      dsimp [colB, sb]
      rw [Finset.sum_add_distrib, matrixB_sum_col hn hno hkb j, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hmul₁ : kb * n ^ 2 = n ^ 2 * kb := by ring
      have hmul₂ : n * (n * ka) = n ^ 2 * ka := by ring
      omega
    · intro j
      dsimp [colC, sc]
      rw [Finset.sum_add_distrib, matrixC_sum_col hn hno hkb j, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hmul₁ : kb * n ^ 2 = n ^ 2 * kb := by ring
      have hmul₂ : n * (n * ka) = n ^ 2 * ka := by ring
      omega

private lemma cycle_lexProd_bot_le_three_of_blocks {m n ka kb kc : ℕ} [NeZero m]
    (hm3 : 3 ≤ m) (hn : 3 ≤ n) (hka : 1 ≤ ka) (hka_odd : Odd ka) (hkb : 1 ≤ kb)
    (hkbc : kb = kc) (hsum : ka + kb + kc = m)
    (e : Fin m ≃ Fin ka ⊕ (Fin kb ⊕ Fin kc))
    (hw : ∀ sa sb sc : ℕ, sa < sb → sb < sc →
      ∃ w₀ w₁ w₂ : ℕ,
        (∀ j : Fin m,
          blockFiberSum sa sb sc (blkOfSum (e (j - 1))) +
            blockFiberSum sa sb sc (blkOfSum (e (j + 1))) ∈ ({w₀, w₁, w₂} : Set ℕ)) ∧
        (∀ j : Fin m,
          blockFiberSum sa sb sc (blkOfSum (e (j - 1))) +
            blockFiberSum sa sb sc (blkOfSum (e (j + 1))) ≠
          blockFiberSum sa sb sc (blkOfSum (e j)) +
            blockFiberSum sa sb sc (blkOfSum (e (j + 2))))) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      3 := by
  classical
  obtain ⟨colA, colB, colC, sa, sb, sc, hsa, hsb, hbij, hsumA, hsumB, hsumC⟩ :=
    exists_cycle_block_columns hn hka hka_odd hkb hkbc
  obtain ⟨w₀, w₁, w₂, hw_mem, hw_adj⟩ := hw sa sb sc hsa hsb
  let f : Fin m × Fin n → ℕ := fun p ↦ Sum.elim colA (Sum.elim colB colC) (e p.1) p.2
  have hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (Fin m × Fin n))) := by
    let ψ : Fin m × Fin n ≃ (Fin ka ⊕ (Fin kb ⊕ Fin kc)) × Fin n :=
      Equiv.prodCongr e (Equiv.refl (Fin n))
    have hcard : Fintype.card (Fin m × Fin n) = n * (ka + kb + kc) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hsum, mul_comm]
    have hf_eq : f = (fun p : (Fin ka ⊕ (Fin kb ⊕ Fin kc)) × Fin n ↦
        (Sum.elim colA (Sum.elim colB colC) p.1) p.2) ∘ ψ := rfl
    rw [hcard, hf_eq]
    exact hbij.comp ψ.bijective.bijOn_univ
  have hfib : ∀ u : Fin m,
      ∑ i : Fin n, f (u, i) = blockFiberSum sa sb sc (blkOfSum (e u)) := fun u ↦ by
    cases he : e u with
    | inl a => simpa [f, he, blkOfSum, blockFiberSum] using hsumA a
    | inr bc =>
      cases bc with
      | inl b => simpa [f, he, blkOfSum, blockFiberSum] using hsumB b
      | inr c => simpa [f, he, blkOfSum, blockFiberSum] using hsumC c
  have hns : ∀ (j : Fin m) (i : Fin n),
      ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (j, i) =
        blockFiberSum sa sb sc (blkOfSum (e (j - 1))) +
          blockFiberSum sa sb sc (blkOfSum (e (j + 1))) := fun j i ↦ by
    rw [neighborSum_lexProd_bot, cycleGraph_neighborFinset_three_le hm3 j,
      Finset.sum_pair (cycleGraph_sub_one_ne_add_one hm3 j), hfib (j - 1), hfib (j + 1)]
  have hproper : ∀ p q : Fin m × Fin n,
      ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).Adj p q →
      ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p ≠
        ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f q := by
    rintro ⟨u, i₁⟩ ⟨v, i₂⟩ hpq
    rw [hns u i₁, hns v i₂]
    have huv := (cycleGraph_adj_eq_add_one_or_sub hm3).mp (lexProd_bot_adj.mp hpq)
    rcases huv with rfl | rfl
    · have h1 : (u + 1) - 1 = u := add_sub_cancel_right u 1
      have h2 : (u + 1) + 1 = u + 2 := fin_add_one_add_one hm3 u
      rw [h1, h2]
      exact hw_adj u
    · have h1 : (v + 1) - 1 = v := add_sub_cancel_right v 1
      have h2 : (v + 1) + 1 = v + 2 := fin_add_one_add_one hm3 v
      rw [h1, h2]
      exact (hw_adj v).symm
  exact lexProd_bot_le_three_of_weights hf_bij hproper (fun ⟨j, i⟩ ↦ by
    rw [hns j i]
    exact hw_mem j)

private lemma cycle_odd_mod_six_one {m n : ℕ} (hm5 : 5 ≤ m) (h6 : m % 6 = 1) (hn : 3 ≤ n) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      3 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 6 * q + 1 := ⟨m / 6, by omega⟩
  have hq : 1 ≤ q := by omega
  let e : Fin (6 * q + 1) ≃ Fin (2 * q + 1) ⊕ (Fin (2 * q) ⊕ Fin (2 * q)) :=
    { toFun := fun j ↦
        if h0 : j.val % 3 = 0 then Sum.inl ⟨j.val / 3, by have := j.isLt; omega⟩
        else if h1 : j.val % 3 = 1 then Sum.inr (Sum.inl ⟨j.val / 3, by have := j.isLt; omega⟩)
        else Sum.inr (Sum.inr ⟨j.val / 3, by have := j.isLt; omega⟩)
      invFun := fun
        | Sum.inl a => ⟨3 * a.val, by have := a.isLt; omega⟩
        | Sum.inr (Sum.inl b) => ⟨3 * b.val + 1, by have := b.isLt; omega⟩
        | Sum.inr (Sum.inr c) => ⟨3 * c.val + 2, by have := c.isLt; omega⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        have hj : j.val < 6 * q + 1 := j.isLt
        dsimp only
        split_ifs <;> dsimp only <;> omega
      right_inv := by
        rintro (a | (b | c))
        · have ha : a.val < 2 * q + 1 := a.isLt
          dsimp only
          rw [dite_eq_left (by omega)]
          exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
        · have hb : b.val < 2 * q := b.isLt
          dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
        · have hc : c.val < 2 * q := c.isLt
          dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega)) }
  have hblk : ∀ j : Fin (6 * q + 1),
      blkOfSum (e j) = if j.val % 3 = 0 then 0 else if j.val % 3 = 1 then 1 else 2 := fun j ↦ by
    dsimp [e]
    split_ifs <;> rfl
  refine cycle_lexProd_bot_le_three_of_blocks (by omega) hn (by omega) ⟨q, by omega⟩
    (by omega) rfl (by omega) e fun sa sb sc hsa hsb ↦ ?_
  let W : Fin (6 * q + 1) → ℕ := fun j ↦
    blockFiberSum sa sb sc (blkOfSum (e (j - 1))) +
      blockFiberSum sa sb sc (blkOfSum (e (j + 1)))
  have hw_val : ∀ j : Fin (6 * q + 1),
      W j = if j.val = 0 then sa + sb
        else if j.val = 6 * q then sa + sc
        else if j.val % 3 = 0 then sb + sc
        else if j.val % 3 = 1 then sa + sc
        else sa + sb := fun j ↦ by
    have hj : j.val < 6 * q + 1 := j.isLt
    have hsub := fin_sub_one_val (by omega) j
    have hadd := fin_add_one_val (by omega) j
    have hL : blkOfSum (e (j - 1)) =
        if j.val = 0 then 0 else if j.val % 3 = 0 then 2
        else if j.val % 3 = 1 then 0 else 1 := by
      rw [hblk (j - 1), hsub]
      split_ifs <;> omega
    have hR : blkOfSum (e (j + 1)) =
        if j.val = 6 * q then 0 else if j.val % 3 = 0 then 1
        else if j.val % 3 = 1 then 2 else 0 := by
      rw [hblk (j + 1), hadd]
      split_ifs <;> omega
    dsimp [W]
    rw [hL, hR]
    split_ifs <;> dsimp only [blockFiberSum] <;> omega
  refine ⟨sa + sb, sa + sc, sb + sc, fun j ↦ ?_, fun j ↦ ?_⟩
  · change W j ∈ _
    rw [hw_val j]
    split_ifs <;> simp
  · have h1 : (j + 1) - 1 = j := add_sub_cancel_right j 1
    have h2 : (j + 1) + 1 = j + 2 := fin_add_one_add_one (by omega) j
    have hne : W j ≠ W (j + 1) := by
      rw [hw_val j, hw_val (j + 1), fin_add_one_val (by omega) j]
      have hj : j.val < 6 * q + 1 := j.isLt
      split_ifs <;> first | contradiction | omega
    dsimp only [W] at hne
    rw [h1, h2] at hne
    exact hne

private lemma cycle_odd_mod_four_one {m n : ℕ} (hm5 : 5 ≤ m) (h4 : m % 4 = 1) (hn : 3 ≤ n) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      3 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
  have hq : 1 ≤ q := by omega
  let e : Fin (4 * q + 1) ≃ Fin (2 * q + 1) ⊕ (Fin q ⊕ Fin q) :=
    { toFun := fun j ↦
        if htop : j.val = 4 * q then Sum.inl ⟨2 * q, by omega⟩
        else if h0 : j.val % 4 = 0 then Sum.inr (Sum.inl ⟨j.val / 4, by have := j.isLt; omega⟩)
        else if h1 : j.val % 4 = 1 then Sum.inr (Sum.inr ⟨j.val / 4, by have := j.isLt; omega⟩)
        else if h2 : j.val % 4 = 2 then Sum.inl ⟨j.val / 4, by have := j.isLt; omega⟩
        else Sum.inl ⟨q + j.val / 4, by have := j.isLt; omega⟩
      invFun := fun
        | Sum.inl a =>
          if ha1 : a.val < q then ⟨4 * a.val + 2, by have := a.isLt; omega⟩
          else if ha2 : a.val < 2 * q then ⟨4 * (a.val - q) + 3, by have := a.isLt; omega⟩
          else ⟨4 * q, by omega⟩
        | Sum.inr (Sum.inl b) => ⟨4 * b.val, by have := b.isLt; omega⟩
        | Sum.inr (Sum.inr c) => ⟨4 * c.val + 1, by have := c.isLt; omega⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        have hj : j.val < 4 * q + 1 := j.isLt
        dsimp only
        split_ifs <;> dsimp only <;> (try split_ifs) <;> (try dsimp only) <;> omega
      right_inv := by
        rintro (a | (b | c))
        · have ha : a.val < 2 * q + 1 := a.isLt
          dsimp only
          by_cases ha1 : a.val < q
          · rw [dite_eq_left ha1, dite_eq_right (by dsimp only; omega),
              dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
              dite_eq_left (by dsimp only; omega)]
            exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          · rw [dite_eq_right ha1]
            by_cases ha2 : a.val < 2 * q
            · rw [dite_eq_left ha2, dite_eq_right (by dsimp only; omega),
                dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
                dite_eq_right (by dsimp only; omega)]
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            · rw [dite_eq_right ha2, dite_eq_left rfl]
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
        · have hb : b.val < q := b.isLt
          dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
        · have hc : c.val < q := c.isLt
          dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega)) }
  have hblk : ∀ j : Fin (4 * q + 1),
      blkOfSum (e j) =
        if j.val = 4 * q then 0
        else if j.val % 4 = 0 then 1
        else if j.val % 4 = 1 then 2
        else 0 := fun j ↦ by
    dsimp [e]
    split_ifs <;> rfl
  refine cycle_lexProd_bot_le_three_of_blocks (by omega) hn (by omega) ⟨q, by omega⟩
    (by omega) rfl (by omega) e fun sa sb sc hsa hsb ↦ ?_
  let W : Fin (4 * q + 1) → ℕ := fun j ↦
    blockFiberSum sa sb sc (blkOfSum (e (j - 1))) +
      blockFiberSum sa sb sc (blkOfSum (e (j + 1)))
  have hw_val : ∀ j : Fin (4 * q + 1),
      W j = if j.val = 4 * q - 1 then 2 * sa
        else if j.val = 4 * q then sa + sb
        else if j.val % 2 = 0 then sa + sc
        else sa + sb := fun j ↦ by
    have hj : j.val < 4 * q + 1 := j.isLt
    have hsub := fin_sub_one_val (by omega) j
    have hadd := fin_add_one_val (by omega) j
    have hL : blkOfSum (e (j - 1)) =
        if j.val = 0 then 0 else if j.val % 4 = 1 then 1
        else if j.val % 4 = 2 then 2 else 0 := by
      rw [hblk (j - 1), hsub]
      split_ifs <;> omega
    have hR : blkOfSum (e (j + 1)) =
        if j.val = 4 * q then 1 else if j.val = 4 * q - 1 then 0
        else if j.val % 4 = 0 then 2 else if j.val % 4 = 3 then 1 else 0 := by
      rw [hblk (j + 1), hadd]
      split_ifs <;> omega
    dsimp [W]
    rw [hL, hR]
    split_ifs <;> dsimp only [blockFiberSum] <;> omega
  refine ⟨2 * sa, sa + sb, sa + sc, fun j ↦ ?_, fun j ↦ ?_⟩
  · change W j ∈ _
    rw [hw_val j]
    split_ifs <;> simp
  · have h1 : (j + 1) - 1 = j := add_sub_cancel_right j 1
    have h2 : (j + 1) + 1 = j + 2 := fin_add_one_add_one (by omega) j
    have hne : W j ≠ W (j + 1) := by
      have hj : j.val < 4 * q + 1 := j.isLt
      rw [hw_val j, hw_val (j + 1), fin_add_one_val (by omega) j]
      by_cases htop : j.val = 4 * q
      · have hne1 : 4 * q ≠ 4 * q - 1 := by omega
        have hne2 : (0 : ℕ) ≠ 4 * q - 1 := by omega
        have hne3 : (0 : ℕ) ≠ 4 * q := by omega
        simp only [htop, hne1, hne2, hne3, ↓reduceIte]
        omega
      · have hne1 : j.val + 1 ≠ 4 * q + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim)]
        by_cases hpen : j.val = 4 * q - 1
        · have heq2 : 4 * q - 1 + 1 = 4 * q := by omega
          have hne2 : 4 * q ≠ 4 * q - 1 := by omega
          simp only [hpen, heq2, hne2, ↓reduceIte]
          omega
        · by_cases hpen2 : j.val = 4 * q - 2
          · have heq2 : j.val + 1 = 4 * q - 1 := by omega
            simp only [hpen, htop, heq2, ↓reduceIte]
            split_ifs <;> omega
          · have hne2 : j.val + 1 ≠ 4 * q - 1 := by omega
            have hne3 : j.val + 1 ≠ 4 * q := by omega
            simp only [hpen, htop, hne2, hne3, ↓reduceIte]
            split_ifs <;> omega
    dsimp only [W] at hne
    rw [h1, h2] at hne
    exact hne

private lemma cycle_odd_mod_four_three {m n : ℕ} (hm5 : 5 ≤ m) (h4 : m % 4 = 3) (hn : 3 ≤ n) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      3 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have hq : 1 ≤ q := by omega
  let e : Fin (4 * q + 3) ≃ Fin (2 * q + 1) ⊕ (Fin (q + 1) ⊕ Fin (q + 1)) :=
    { toFun := fun j ↦
        if h0 : j.val % 4 = 0 then Sum.inr (Sum.inl ⟨j.val / 4, by have := j.isLt; omega⟩)
        else if h1 : j.val % 4 = 1 then Sum.inr (Sum.inr ⟨j.val / 4, by have := j.isLt; omega⟩)
        else if h2 : j.val % 4 = 2 then Sum.inl ⟨j.val / 4, by have := j.isLt; omega⟩
        else Sum.inl ⟨(q + 1) + j.val / 4, by have := j.isLt; omega⟩
      invFun := fun
        | Sum.inl a =>
          if ha1 : a.val < q + 1 then ⟨4 * a.val + 2, by have := a.isLt; omega⟩
          else ⟨4 * (a.val - (q + 1)) + 3, by have := a.isLt; omega⟩
        | Sum.inr (Sum.inl b) => ⟨4 * b.val, by have := b.isLt; omega⟩
        | Sum.inr (Sum.inr c) => ⟨4 * c.val + 1, by have := c.isLt; omega⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        have hj : j.val < 4 * q + 3 := j.isLt
        dsimp only
        split_ifs <;> dsimp only <;> (try split_ifs) <;> (try dsimp only) <;> omega
      right_inv := by
        rintro (a | (b | c))
        · have ha : a.val < 2 * q + 1 := a.isLt
          dsimp only
          by_cases ha1 : a.val < q + 1
          · rw [dite_eq_left ha1, dite_eq_right (by dsimp only; omega),
              dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
            exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          · rw [dite_eq_right ha1, dite_eq_right (by dsimp only; omega),
              dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega)]
            exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
        · have hb : b.val < q + 1 := b.isLt
          dsimp only
          rw [dite_eq_left (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
        · have hc : c.val < q + 1 := c.isLt
          dsimp only
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega)) }
  have hblk : ∀ j : Fin (4 * q + 3),
      blkOfSum (e j) =
        if j.val % 4 = 0 then 1 else if j.val % 4 = 1 then 2 else 0 := fun j ↦ by
    dsimp [e]
    split_ifs <;> rfl
  refine cycle_lexProd_bot_le_three_of_blocks (by omega) hn (by omega) ⟨q, by omega⟩
    (by omega) rfl (by omega) e fun sa sb sc hsa hsb ↦ ?_
  let W : Fin (4 * q + 3) → ℕ := fun j ↦
    blockFiberSum sa sb sc (blkOfSum (e (j - 1))) +
      blockFiberSum sa sb sc (blkOfSum (e (j + 1)))
  have hw_val : ∀ j : Fin (4 * q + 3),
      W j = if j.val = 4 * q + 2 then sb + sc
        else if j.val % 2 = 0 then sa + sc
        else sa + sb := fun j ↦ by
    have hj : j.val < 4 * q + 3 := j.isLt
    have hsub := fin_sub_one_val (by omega) j
    have hadd := fin_add_one_val (by omega) j
    have hL : blkOfSum (e (j - 1)) =
        if j.val = 0 then 0 else if j.val % 4 = 1 then 1
        else if j.val % 4 = 2 then 2 else 0 := by
      rw [hblk (j - 1), hsub]
      split_ifs <;> omega
    have hR : blkOfSum (e (j + 1)) =
        if j.val = 4 * q + 2 then 1 else if j.val % 4 = 0 then 2
        else if j.val % 4 = 3 then 1 else 0 := by
      rw [hblk (j + 1), hadd]
      split_ifs <;> omega
    dsimp [W]
    rw [hL, hR]
    split_ifs <;> dsimp only [blockFiberSum] <;> omega
  refine ⟨sb + sc, sa + sc, sa + sb, fun j ↦ ?_, fun j ↦ ?_⟩
  · change W j ∈ _
    rw [hw_val j]
    split_ifs <;> simp
  · have h1 : (j + 1) - 1 = j := add_sub_cancel_right j 1
    have h2 : (j + 1) + 1 = j + 2 := fin_add_one_add_one (by omega) j
    have hne : W j ≠ W (j + 1) := by
      rw [hw_val j, hw_val (j + 1), fin_add_one_val (by omega) j]
      have hj : j.val < 4 * q + 3 := j.isLt
      split_ifs <;> first | contradiction | omega
    dsimp only [W] at hne
    rw [h1, h2] at hne
    exact hne

/-- **Odd cycles with arbitrary `n ≥ 3`** (`work1.tex:604-762`):
`χ_{ld}(C_m[K_n^c]) = 3` for every odd `m ≥ 5` and `n ≥ 3`. -/
theorem cycle_odd_lexProd_bot_eq_three {m n : ℕ} (hm5 : 5 ≤ m) (hmo : Odd m) (hn : 3 ≤ n) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber =
      3 := by
  have hlower : 3 ≤
      ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber :=
    by
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    calc (3 : ℕ∞)
        = (cycleGraph m).chromaticNumber := (chromaticNumber_cycleGraph_of_odd (by omega) hmo).symm
      _ = ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).chromaticNumber :=
          (chromaticNumber_lexProd_bot (cycleGraph m) (Fin n)).symm
      _ ≤ ((cycleGraph m).lexProd
          (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber :=
          chromaticNumber_le_localDistanceAntimagicChromaticNumber _
  refine le_antisymm ?_ hlower
  have hm_odd : m % 2 = 1 := Nat.odd_iff.mp hmo
  by_cases hm3d : 3 ∣ m
  · by_cases hne : Even n
    · exact (cyclewithemptyeven (by omega) hmo hm3d (by omega) hne).le
    · exact (cyclewithemptyodd (by omega) hmo hm3d hn (Nat.not_even_iff_odd.mp hne)).le
  · have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
    rcases hm6 with h1 | h5
    · exact cycle_odd_mod_six_one hm5 h1 hn
    · have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases hm4 with h41 | h43
      · exact cycle_odd_mod_four_one hm5 h41 hn
      · exact cycle_odd_mod_four_three hm5 h43 hn

end Papers.arxiv_2410_19674
