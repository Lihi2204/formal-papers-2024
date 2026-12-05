module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kaibel–Weltge Non-Negative Rank Bound and Bounded-Degree Expanding Graphs

This module provides the two combinatorial ingredients for the unconditional proof of Theorem 1
(`thm:sq_succinct`, `main.tex:185-187`) in `SquaredSuccinctness.lean`:

1. **Kaibel–Weltge (2015) lower bound**: any non-negative `N`-term factorization of the squared
   unique-disjointness kernel `uDisjSq r x y = (1 - ∑_i x_i y_i)^2` satisfies `3^r ≤ N * 2^r`
   (`nonneg_factorization_uDisjSq_lb`).
2. **Bounded-degree expanding graph & induced matching**: for all `d ≥ 300`, there exist four
   permutations `π : Fin 4 → Equiv.Perm (Fin d)` whose induced simple graph (maximum degree `≤ 8`,
   at most `4 d` edges) has strictly more than `d / 30` crossing edges across every balanced cut
   (`exists_four_perm_expander`), yielding a linear-size (`r = d / 4320`) induced matching across
   every balanced cut (`exists_induced_matching`).

## Main definitions

- `uDisjSq`: the squared unique-disjointness kernel `(1 - ∑_i x_i y_i)^2`.
- `permAdj`, `permEdges`, `crossCount`: simple graph and cut-crossing count induced by four
  permutations.

## Main results

- `kaibel_weltge_card`: Kaibel–Weltge bound on disjoint pairs avoiding cardinality-1 intersections.
- `nonneg_factorization_uDisjSq_lb`: `(3 / 2)^r` lower bound on non-negative factorizations of
  `uDisjSq r`.
- `exists_four_perm_expander`: probabilistic existence of a 4-permutation expander for `d ≥ 300`.
- `exists_induced_matching`: greedy extraction of an induced matching from crossing edges.
-/

public section

namespace Papers.arxiv_2408_00876

section KaibelWeltge

/-- The squared unique-disjointness function `(1 - ⟨x, y⟩)^2` on pairs of Boolean vectors. -/
def uDisjSq (r : ℕ) (x y : Fin r → Bool) : ℝ :=
  (1 - ∑ i : Fin r, if x i && y i then (1 : ℝ) else 0) ^ 2

/-- Expansion formula for `uDisjSq`. -/
theorem uDisjSq_eq (r : ℕ) (x y : Fin r → Bool) :
    uDisjSq r x y = (1 - ∑ i : Fin r, if x i && y i then (1 : ℝ) else 0) ^ 2 := by
  rfl

/-- Disjoint pairs of subsets from `X` and `Y`. -/
private def disjointPairs {r : ℕ} (X Y : Finset (Finset (Fin r))) :
    Finset (Finset (Fin r) × Finset (Fin r)) :=
  (X ×ˢ Y).filter (fun p => Disjoint p.1 p.2)

private def dropLast {r : ℕ} (s : Finset (Fin (r + 1))) : Finset (Fin r) :=
  Finset.univ.filter (fun i : Fin r => i.castSucc ∈ s)

private theorem mem_dropLast {r : ℕ} {s : Finset (Fin (r + 1))} {i : Fin r} :
    i ∈ dropLast s ↔ i.castSucc ∈ s := by
  simp [dropLast]

private theorem dropLast_inter {r : ℕ} (s t : Finset (Fin (r + 1))) :
    dropLast (s ∩ t) = dropLast s ∩ dropLast t := by
  ext i
  simp [mem_dropLast]

private theorem dropLast_disjoint {r : ℕ} {s t : Finset (Fin (r + 1))} (h : Disjoint s t) :
    Disjoint (dropLast s) (dropLast t) := by
  rw [Finset.disjoint_left] at h ⊢
  intro i hi ht
  exact h (mem_dropLast.mp hi) (mem_dropLast.mp ht)

private theorem card_dropLast_of_notMem {r : ℕ} {s : Finset (Fin (r + 1))}
    (h : Fin.last r ∉ s) : (dropLast s).card = s.card := by
  refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
  · intro i hi; exact mem_dropLast.mp hi
  · intro _ _ _ _ heq; exact Fin.castSucc_injective r heq
  · intro j hj
    have hne : j ≠ Fin.last r := fun heq => h (heq ▸ hj)
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨i, mem_dropLast.mpr hj, rfl⟩

private theorem card_inter_eq_one_of_disjoint_dropLast {r : ℕ} {s t : Finset (Fin (r + 1))}
    (hs : Fin.last r ∈ s) (ht : Fin.last r ∈ t) (hd : Disjoint (dropLast s) (dropLast t)) :
    (s ∩ t).card = 1 := by
  have heq : s ∩ t = {Fin.last r} := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hjs, hjt⟩
      by_contra hne
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact Finset.disjoint_left.mp hd (mem_dropLast.mpr hjs) (mem_dropLast.mpr hjt)
    · rintro rfl; exact ⟨hs, ht⟩
  rw [heq, Finset.card_singleton]

private theorem eq_of_dropLast_eq_and_last_iff {r : ℕ} {s₁ s₂ : Finset (Fin (r + 1))}
    (hd : dropLast s₁ = dropLast s₂) (hl : Fin.last r ∈ s₁ ↔ Fin.last r ∈ s₂) : s₁ = s₂ := by
  ext j
  by_cases hj : j = Fin.last r
  · subst hj; exact hl
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    have := Finset.ext_iff.mp hd i
    simpa [mem_dropLast] using this

/-- Kaibel–Weltge (2015) bound: if `X, Y ⊆ 2^{[r]}` satisfy `|x ∩ y| ≠ 1` for all `x ∈ X`,
`y ∈ Y`, then there are at most `2^r` disjoint pairs `(x, y) ∈ X × Y`. -/
theorem kaibel_weltge_card {r : ℕ} (X Y : Finset (Finset (Fin r)))
    (havoid : ∀ x ∈ X, ∀ y ∈ Y, (x ∩ y).card ≠ 1) :
    ((X ×ˢ Y).filter (fun p => Disjoint p.1 p.2)).card ≤ 2 ^ r := by
  induction r with
  | zero =>
    calc ((X ×ˢ Y).filter (fun p => Disjoint p.1 p.2)).card
        ≤ (Finset.univ : Finset (Finset (Fin 0) × Finset (Fin 0))).card := Finset.card_le_univ _
      _ = 1 := by decide
      _ = 2 ^ 0 := rfl
  | succ r ih =>
    let X₀ : Finset (Finset (Fin r)) := (X.filter (fun s => Fin.last r ∉ s)).image dropLast
    let X₁ : Finset (Finset (Fin r)) := (X.filter (fun s => Fin.last r ∈ s)).image dropLast
    let Y₀ : Finset (Finset (Fin r)) := (Y.filter (fun t => Fin.last r ∉ t)).image dropLast
    let Y₁ : Finset (Finset (Fin r)) := (Y.filter (fun t => Fin.last r ∈ t)).image dropLast
    have havoid_L : ∀ x ∈ X₀ ∪ X₁, ∀ y ∈ Y₀, (x ∩ y).card ≠ 1 := by
      intro x hx y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht_f, rfl⟩
      rcases Finset.mem_filter.mp ht_f with ⟨htY, ht_not⟩
      have hx' : ∃ s ∈ X, dropLast s = x := by
        rcases Finset.mem_union.mp hx with hx0 | hx1
        · rcases Finset.mem_image.mp hx0 with ⟨s, hs, rfl⟩
          exact ⟨s, (Finset.mem_filter.mp hs).1, rfl⟩
        · rcases Finset.mem_image.mp hx1 with ⟨s, hs, rfl⟩
          exact ⟨s, (Finset.mem_filter.mp hs).1, rfl⟩
      rcases hx' with ⟨s, hsX, rfl⟩
      rw [← dropLast_inter, card_dropLast_of_notMem (fun h => ht_not (Finset.mem_inter.mp h).2)]
      exact havoid s hsX t htY
    have havoid_R : ∀ x ∈ X₀, ∀ y ∈ Y₀ ∪ Y₁, (x ∩ y).card ≠ 1 := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨s, hs_f, rfl⟩
      rcases Finset.mem_filter.mp hs_f with ⟨hsX, hs_not⟩
      have hy' : ∃ t ∈ Y, dropLast t = y := by
        rcases Finset.mem_union.mp hy with hy0 | hy1
        · rcases Finset.mem_image.mp hy0 with ⟨t, ht, rfl⟩
          exact ⟨t, (Finset.mem_filter.mp ht).1, rfl⟩
        · rcases Finset.mem_image.mp hy1 with ⟨t, ht, rfl⟩
          exact ⟨t, (Finset.mem_filter.mp ht).1, rfl⟩
      rcases hy' with ⟨t, htY, rfl⟩
      rw [← dropLast_inter, card_dropLast_of_notMem (fun h => hs_not (Finset.mem_inter.mp h).1)]
      exact havoid s hsX t htY
    have hno11 : ∀ x ∈ X₁, ∀ y ∈ Y₁, ¬ Disjoint x y := by
      intro x hx y hy hd
      rcases Finset.mem_image.mp hx with ⟨s, hs_f, rfl⟩
      rcases Finset.mem_filter.mp hs_f with ⟨hsX, hs_in⟩
      rcases Finset.mem_image.mp hy with ⟨t, ht_f, rfl⟩
      rcases Finset.mem_filter.mp ht_f with ⟨htY, ht_in⟩
      exact havoid s hsX t htY (card_inter_eq_one_of_disjoint_dropLast hs_in ht_in hd)
    let D := disjointPairs X Y
    let D₀₀ := D.filter (fun p => Fin.last r ∉ p.1 ∧ Fin.last r ∉ p.2)
    let D₁₀ := D.filter (fun p => Fin.last r ∈ p.1 ∧ Fin.last r ∉ p.2)
    let D₀₁ := D.filter (fun p => Fin.last r ∉ p.1 ∧ Fin.last r ∈ p.2)
    have hD_sub : D ⊆ D₀₀ ∪ D₁₀ ∪ D₀₁ := by
      intro p hp
      have hd : Disjoint p.1 p.2 := (Finset.mem_filter.mp hp).2
      by_cases h1 : Fin.last r ∈ p.1 <;> by_cases h2 : Fin.last r ∈ p.2
      · exfalso; exact Finset.disjoint_left.mp hd h1 h2
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩))
    have hD_card : D.card ≤ D₀₀.card + D₁₀.card + D₀₁.card := by
      calc D.card ≤ (D₀₀ ∪ D₁₀ ∪ D₀₁).card := Finset.card_le_card hD_sub
        _ ≤ (D₀₀ ∪ D₁₀).card + D₀₁.card := Finset.card_union_le _ _
        _ ≤ D₀₀.card + D₁₀.card + D₀₁.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hmap_le : ∀ (A B : Finset (Finset (Fin r))) (b₁ b₂ : Bool)
        (hA : ∀ s ∈ X, decide (Fin.last r ∈ s) = b₁ → dropLast s ∈ A)
        (hB : ∀ t ∈ Y, decide (Fin.last r ∈ t) = b₂ → dropLast t ∈ B),
        (D.filter (fun p => decide (Fin.last r ∈ p.1) = b₁ ∧
          decide (Fin.last r ∈ p.2) = b₂)).card ≤ (disjointPairs A B).card := by
      intro A B b₁ b₂ hA hB
      refine Finset.card_le_card_of_injOn (fun p => (dropLast p.1, dropLast p.2)) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpD, hb1, hb2⟩
        rcases Finset.mem_filter.mp hpD with ⟨hpXY, hdisj⟩
        rcases Finset.mem_product.mp hpXY with ⟨hp1, hp2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hA p.1 hp1 hb1, hB p.2 hp2 hb2⟩, dropLast_disjoint hdisj⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨_, hb1₁, hb2₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, hb1₂, hb2₂⟩
        have h1 : dropLast p₁.1 = dropLast p₂.1 := congrArg Prod.fst heq
        have h2 : dropLast p₁.2 = dropLast p₂.2 := congrArg Prod.snd heq
        have hl1 : Fin.last r ∈ p₁.1 ↔ Fin.last r ∈ p₂.1 := by
          have : decide (Fin.last r ∈ p₁.1) = decide (Fin.last r ∈ p₂.1) := hb1₁.trans hb1₂.symm
          simpa using congrArg (· = true) this
        have hl2 : Fin.last r ∈ p₁.2 ↔ Fin.last r ∈ p₂.2 := by
          have : decide (Fin.last r ∈ p₁.2) = decide (Fin.last r ∈ p₂.2) := hb2₁.trans hb2₂.symm
          simpa using congrArg (· = true) this
        exact Prod.ext (eq_of_dropLast_eq_and_last_iff h1 hl1)
          (eq_of_dropLast_eq_and_last_iff h2 hl2)
    have h00 : D₀₀.card ≤ (disjointPairs X₀ Y₀).card := by
      have heq : D₀₀ = D.filter (fun p => decide (Fin.last r ∈ p.1) = false ∧
          decide (Fin.last r ∈ p.2) = false) := by ext p; simp [D₀₀]
      rw [heq]
      exact hmap_le X₀ Y₀ false false
        (fun s hs hb =>
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using hb⟩, rfl⟩)
        (fun t ht hb =>
          Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, by simpa using hb⟩, rfl⟩)
    have h10 : D₁₀.card ≤ (disjointPairs X₁ Y₀).card := by
      have heq : D₁₀ = D.filter (fun p => decide (Fin.last r ∈ p.1) = true ∧
          decide (Fin.last r ∈ p.2) = false) := by ext p; simp [D₁₀]
      rw [heq]
      exact hmap_le X₁ Y₀ true false
        (fun s hs hb =>
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using hb⟩, rfl⟩)
        (fun t ht hb =>
          Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, by simpa using hb⟩, rfl⟩)
    have h01 : D₀₁.card ≤ (disjointPairs X₀ Y₁).card := by
      have heq : D₀₁ = D.filter (fun p => decide (Fin.last r ∈ p.1) = false ∧
          decide (Fin.last r ∈ p.2) = true) := by ext p; simp [D₀₁]
      rw [heq]
      exact hmap_le X₀ Y₁ false true
        (fun s hs hb =>
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using hb⟩, rfl⟩)
        (fun t ht hb =>
          Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, by simpa using hb⟩, rfl⟩)
    have hsum_le : (disjointPairs X₀ Y₀).card + (disjointPairs X₁ Y₀).card +
        (disjointPairs X₀ Y₁).card ≤
        (disjointPairs (X₀ ∪ X₁) Y₀).card + (disjointPairs X₀ (Y₀ ∪ Y₁)).card := by
      have hcard_eq : ∀ (A B : Finset (Finset (Fin r))),
          (disjointPairs A B).card =
            ∑ p : Finset (Fin r) × Finset (Fin r),
              if Disjoint p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ B then 1 else 0 := by
        intro A B
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1
        ext p
        simp [disjointPairs, and_comm]
      rw [hcard_eq, hcard_eq, hcard_eq, hcard_eq, hcard_eq,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      by_cases hd : Disjoint p.1 p.2
      · by_cases hx0 : p.1 ∈ X₀ <;> by_cases hx1 : p.1 ∈ X₁ <;>
          by_cases hy0 : p.2 ∈ Y₀ <;> by_cases hy1 : p.2 ∈ Y₁
        · exfalso; exact hno11 p.1 hx1 p.2 hy1 hd
        all_goals simp [hd, hx0, hx1, hy0, hy1]
      · simp [hd]
    have hL : (disjointPairs (X₀ ∪ X₁) Y₀).card ≤ 2 ^ r := ih (X₀ ∪ X₁) Y₀ havoid_L
    have hR : (disjointPairs X₀ (Y₀ ∪ Y₁)).card ≤ 2 ^ r := ih X₀ (Y₀ ∪ Y₁) havoid_R
    change D.card ≤ 2 ^ (r + 1)
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    omega

/-- Non-negative rank lower bound for `uDisjSq r`: any non-negative `N`-term factorization
`uDisjSq r x y = ∑ i : Fin N, G i x * H i y` satisfies `3^r ≤ N * 2^r`. -/
theorem nonneg_factorization_uDisjSq_lb {r N : ℕ}
    (G H : Fin N → (Fin r → Bool) → ℝ)
    (hG : ∀ i x, 0 ≤ G i x) (hH : ∀ i y, 0 ≤ H i y)
    (hfac : ∀ x y, uDisjSq r x y = ∑ i : Fin N, G i x * H i y) :
    3 ^ r ≤ N * 2 ^ r := by
  let vecOf (s : Finset (Fin r)) : Fin r → Bool := fun k => decide (k ∈ s)
  let suppG (i : Fin N) : Finset (Finset (Fin r)) :=
    Finset.univ.filter (fun s => 0 < G i (vecOf s))
  let suppH (i : Fin N) : Finset (Finset (Fin r)) :=
    Finset.univ.filter (fun t => 0 < H i (vecOf t))
  have hsum_inter : ∀ (s t : Finset (Fin r)),
      (∑ k : Fin r, if vecOf s k && vecOf t k then (1 : ℝ) else 0) = ((s ∩ t).card : ℝ) := by
    intro s t
    have hfilt : s ∩ t = Finset.univ.filter (fun k : Fin r => vecOf s k && vecOf t k) := by
      ext k; simp [vecOf]
    rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  have havoid : ∀ (i : Fin N), ∀ s ∈ suppG i, ∀ t ∈ suppH i, (s ∩ t).card ≠ 1 := by
    intro i s hs t ht hcard1
    have hGi : 0 < G i (vecOf s) := (Finset.mem_filter.mp hs).2
    have hHi : 0 < H i (vecOf t) := (Finset.mem_filter.mp ht).2
    have hval0 : uDisjSq r (vecOf s) (vecOf t) = 0 := by
      unfold uDisjSq
      rw [hsum_inter, hcard1]
      norm_num
    have hpos : 0 < ∑ j : Fin N, G j (vecOf s) * H j (vecOf t) := by
      have hterm : 0 < G i (vecOf s) * H i (vecOf t) := mul_pos hGi hHi
      have hle : G i (vecOf s) * H i (vecOf t) ≤
          ∑ j : Fin N, G j (vecOf s) * H j (vecOf t) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hG j _) (hH j _)) (Finset.mem_univ i)
      linarith
    linarith [hfac (vecOf s) (vecOf t)]
  let allDisj : Finset (Finset (Fin r) × Finset (Fin r)) :=
    Finset.univ.filter (fun p => Disjoint p.1 p.2)
  have hall_card : allDisj.card = 3 ^ r := by
    have heq : allDisj.card = Fintype.card (Fin r → Fin 3) := by
      refine Finset.card_bij
        (fun p _ => fun k : Fin r => if k ∈ p.1 then (1 : Fin 3) else if k ∈ p.2 then 2 else 0)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hfun
        have hd₁ : Disjoint p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hd₂ : Disjoint p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        ext k
        · have hk := congrFun hfun k
          by_cases h1 : k ∈ p₁.1 <;> by_cases h2 : k ∈ p₂.1
          · simp [h1, h2]
          · exfalso
            by_cases h2' : k ∈ p₂.2 <;> simp [h1, h2, h2'] at hk
          · exfalso
            by_cases h1' : k ∈ p₁.2 <;> simp [h1, h2, h1'] at hk
          · simp [h1, h2]
        · have hk := congrFun hfun k
          by_cases h1 : k ∈ p₁.2 <;> by_cases h2 : k ∈ p₂.2
          · simp [h1, h2]
          · exfalso
            have hn1 : k ∉ p₁.1 := Finset.disjoint_right.mp hd₁ h1
            by_cases h2' : k ∈ p₂.1 <;> simp [h1, h2, hn1, h2'] at hk
          · exfalso
            have hn2 : k ∉ p₂.1 := Finset.disjoint_right.mp hd₂ h2
            by_cases h1' : k ∈ p₁.1 <;> simp [h1, h2, hn2, h1'] at hk
          · simp [h1, h2]
      · intro f _
        let s : Finset (Fin r) := Finset.univ.filter (fun k => f k = 1)
        let t : Finset (Fin r) := Finset.univ.filter (fun k => f k = 2)
        have hst : Disjoint s t := by
          rw [Finset.disjoint_left]
          intro k hks hkt
          have h1 : f k = 1 := (Finset.mem_filter.mp hks).2
          have h2 : f k = 2 := (Finset.mem_filter.mp hkt).2
          rw [h1] at h2; cases h2
        refine ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, ?_⟩
        funext k
        have hfk : f k = 0 ∨ f k = 1 ∨ f k = 2 := by
          have := (f k).2; omega
        rcases hfk with h0 | h1 | h2
        · simp [s, t, h0]
        · simp [s, h1]
        · simp [s, t, h2]
    rw [heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcover : allDisj ⊆
      Finset.univ.biUnion (fun i : Fin N => disjointPairs (suppG i) (suppH i)) := by
    intro p hp
    have hd : Disjoint p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hval1 : uDisjSq r (vecOf p.1) (vecOf p.2) = 1 := by
      unfold uDisjSq
      rw [hsum_inter, Finset.disjoint_iff_inter_eq_empty.mp hd]
      norm_num
    have hsum1 : ∑ i : Fin N, G i (vecOf p.1) * H i (vecOf p.2) = 1 := by
      rw [← hfac, hval1]
    have hex : ∃ i : Fin N, 0 < G i (vecOf p.1) * H i (vecOf p.2) := by
      by_contra hno
      push Not at hno
      have hle : ∑ i : Fin N, G i (vecOf p.1) * H i (vecOf p.2) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => hno i)
      linarith
    rcases hex with ⟨i, hi_pos⟩
    have hGi_pos : 0 < G i (vecOf p.1) := by
      rcases lt_or_eq_of_le (hG i (vecOf p.1)) with hlt | heq
      · exact hlt
      · rw [← heq, zero_mul] at hi_pos; linarith
    have hHi_pos : 0 < H i (vecOf p.2) := by
      rcases lt_or_eq_of_le (hH i (vecOf p.2)) with hlt | heq
      · exact hlt
      · rw [← heq, mul_zero] at hi_pos; linarith
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGi_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHi_pos⟩⟩, hd⟩⟩
  calc 3 ^ r = allDisj.card := hall_card.symm
    _ ≤ (Finset.univ.biUnion (fun i : Fin N => disjointPairs (suppG i) (suppH i))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ i : Fin N, (disjointPairs (suppG i) (suppH i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, 2 ^ r :=
        Finset.sum_le_sum (fun i _ => kaibel_weltge_card (suppG i) (suppH i) (havoid i))
    _ = N * 2 ^ r := by simp

end KaibelWeltge

section BoundedDegreeExpander

/-- Number of elements of `A` mapped outside `A` by permutation `π`. -/
def crossCount {d : ℕ} (A : Finset (Fin d)) (π : Equiv.Perm (Fin d)) : ℕ :=
  (A.filter (fun i => π i ∉ A)).card

/-- Expansion formula for `crossCount`. -/
theorem crossCount_eq {d : ℕ} (A : Finset (Fin d)) (π : Equiv.Perm (Fin d)) :
    crossCount A π = (A.filter (fun i => π i ∉ A)).card := by
  rfl

private theorem card_perm_image_eq_le {d : ℕ} (A R : Finset (Fin d)) (hcard : A.card = R.card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => A.image π = R)).card ≤
      A.card.factorial * (Finset.univ \ A).card.factorial := by
  let B : Finset (Fin d) := Finset.univ \ A
  let B' : Finset (Fin d) := Finset.univ \ R
  have hBcard : B.card = B'.card := by
    simp only [B, B', Finset.card_sdiff, Finset.inter_univ]
    rw [hcard]
  let S := Finset.univ.filter (fun π : Equiv.Perm (Fin d) => A.image π = R)
  have hbijA : ∀ (π : Equiv.Perm (Fin d)) (hπ : π ∈ S), Function.Bijective (fun a : A =>
      (⟨π a.1, by
        have himg : A.image π = R := (Finset.mem_filter.mp hπ).2
        rw [← himg]; exact Finset.mem_image_of_mem π a.2⟩ : R)) := by
    intro π hπ
    have himg : A.image π = R := (Finset.mem_filter.mp hπ).2
    constructor
    · intro a₁ a₂ h; exact Subtype.ext (π.injective (congrArg Subtype.val h))
    · intro r
      have hr : r.1 ∈ A.image π := himg.symm ▸ r.2
      rcases Finset.mem_image.mp hr with ⟨a, ha, haeq⟩
      exact ⟨⟨a, ha⟩, Subtype.ext haeq⟩
  have hbijB : ∀ (π : Equiv.Perm (Fin d)) (hπ : π ∈ S), Function.Bijective (fun b : B =>
      (⟨π b.1, by
        have himg : A.image π = R := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hR => ?_⟩
        have hr : π b.1 ∈ A.image π := himg.symm ▸ hR
        rcases Finset.mem_image.mp hr with ⟨a, ha, haeq⟩
        have hba : a = b.1 := π.injective haeq
        exact (Finset.mem_sdiff.mp b.2).2 (hba ▸ ha)⟩ : B')) := by
    intro π hπ
    have himg : A.image π = R := (Finset.mem_filter.mp hπ).2
    constructor
    · intro b₁ b₂ h; exact Subtype.ext (π.injective (congrArg Subtype.val h))
    · intro b'
      refine ⟨⟨π.symm b'.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA => ?_⟩⟩,
        Subtype.ext (π.apply_symm_apply b'.1)⟩
      have hmem : b'.1 ∈ R := by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨π.symm b'.1, hA, π.apply_symm_apply b'.1⟩
      exact (Finset.mem_sdiff.mp b'.2).2 hmem
  classical
  have hle : S.card ≤ Fintype.card ((A ≃ R) × (B ≃ B')) := by
    let encode : Equiv.Perm (Fin d) → (A ≃ R) × (B ≃ B') := fun π =>
      if hπ : π ∈ S then
        (Equiv.ofBijective _ (hbijA π hπ), Equiv.ofBijective _ (hbijB π hπ))
      else
        (Fintype.equivOfCardEq (by simp [hcard]), Fintype.equivOfCardEq (by simp [hBcard]))
    have hinj : Set.InjOn encode S := by
      intro π₁ hπ₁ π₂ hπ₂ heq
      have h1 : π₁ ∈ S := hπ₁
      have h2 : π₂ ∈ S := hπ₂
      dsimp only [encode] at heq
      simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      ext i
      by_cases hi : i ∈ A
      · have hval : π₁ i = π₂ i := by
          simpa [Equiv.ofBijective] using congrArg (fun e : A ≃ R => (e ⟨i, hi⟩).1) heq.1
        exact congrArg Fin.val hval
      · have hiB : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        have hval : π₁ i = π₂ i := by
          simpa [Equiv.ofBijective] using congrArg (fun e : B ≃ B' => (e ⟨i, hiB⟩).1) heq.2
        exact congrArg Fin.val hval
    calc S.card
        ≤ (Finset.univ : Finset ((A ≃ R) × (B ≃ B'))).card :=
          Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) hinj
      _ = Fintype.card ((A ≃ R) × (B ≃ B')) := Finset.card_univ
  have hcardA : Fintype.card (A ≃ R) = A.card.factorial := by
    have eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    have eR : R ≃ Fin A.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hcard])
    rw [Fintype.card_congr (Equiv.equivCongr eA eR), Fintype.card_perm, Fintype.card_fin]
  have hcardB : Fintype.card (B ≃ B') = B.card.factorial := by
    have eB : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
    have eB' : B' ≃ Fin B.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hBcard])
    rw [Fintype.card_congr (Equiv.equivCongr eB eB'), Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_prod, hcardA, hcardB] at hle
  exact hle

private theorem card_perm_crossCount_eq_le {d : ℕ} (A : Finset (Fin d)) (j : ℕ) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => crossCount A π = j)).card ≤
      Nat.choose A.card j * Nat.choose (Finset.univ \ A).card j *
        (A.card.factorial * (Finset.univ \ A).card.factorial) := by
  let B : Finset (Fin d) := Finset.univ \ A
  let Rset : Finset (Finset (Fin d)) :=
    Finset.univ.filter (fun R => R.card = A.card ∧ (R ∩ B).card = j)
  have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin d) => crossCount A π = j) ⊆
      Rset.biUnion
        (fun R => Finset.univ.filter (fun π : Equiv.Perm (Fin d) => A.image π = R)) := by
    intro π hπ
    have hcj : crossCount A π = j := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_biUnion.mpr ⟨A.image π, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.card_image_of_injective A π.injective, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have himg_eq : (A.filter (fun i => π i ∉ A)).image π = A.image π ∩ B := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, B, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨hiA, hni⟩, rfl⟩
        exact ⟨⟨i, hiA, rfl⟩, hni⟩
      · rintro ⟨⟨i, hiA, rfl⟩, hni⟩
        exact ⟨i, ⟨hiA, hni⟩, rfl⟩
    rw [← himg_eq, Finset.card_image_of_injective _ π.injective]
    exact hcj
  have hRcard : Rset.card ≤ Nat.choose A.card j * Nat.choose B.card j := by
    by_cases hj : j ≤ A.card
    · have hle : Rset.card ≤
          (A.powersetCard (A.card - j) ×ˢ B.powersetCard j).card := by
        refine Finset.card_le_card_of_injOn (fun R => (R ∩ A, R ∩ B)) ?_ ?_
        · intro R hR
          rcases (Finset.mem_filter.mp hR).2 with ⟨hRc, hRB⟩
          have hdisj : Disjoint (R ∩ A) (R ∩ B) := by
            rw [Finset.disjoint_left]
            intro x hxA hxB
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxB).2).2 (Finset.mem_inter.mp hxA).2
          have hunion : (R ∩ A) ∪ (R ∩ B) = R := by
            ext x
            by_cases hxA : x ∈ A <;> simp [B, hxA]
          have hRA : (R ∩ A).card = A.card - j := by
            have hsum := Finset.card_union_of_disjoint hdisj
            rw [hunion, hRc, hRB] at hsum
            omega
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hRA⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hRB⟩⟩
        · intro R₁ _ R₂ _ heq
          have h1 : R₁ ∩ A = R₂ ∩ A := congrArg Prod.fst heq
          have h2 : R₁ ∩ B = R₂ ∩ B := congrArg Prod.snd heq
          ext x
          by_cases hxA : x ∈ A
          · have := Finset.ext_iff.mp h1 x; simpa [hxA] using this
          · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩
            have := Finset.ext_iff.mp h2 x; simpa [hxB] using this
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Nat.choose_symm hj] at hle
      exact hle
    · have hempty : Rset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro R hR
        rcases (Finset.mem_filter.mp hR).2 with ⟨hRc, hRB⟩
        have hle : (R ∩ B).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  calc (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => crossCount A π = j)).card
      ≤ (Rset.biUnion (fun R =>
          Finset.univ.filter (fun π : Equiv.Perm (Fin d) => A.image π = R))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ R ∈ Rset, (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => A.image π = R)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _R ∈ Rset, (A.card.factorial * B.card.factorial) :=
        Finset.sum_le_sum (fun R hR =>
          card_perm_image_eq_le A R ((Finset.mem_filter.mp hR).2.1.symm))
    _ = Rset.card * (A.card.factorial * B.card.factorial) := by simp
    _ ≤ Nat.choose A.card j * Nat.choose B.card j * (A.card.factorial * B.card.factorial) :=
        Nat.mul_le_mul_right _ hRcard

private theorem choose_three_mul_lb (m : ℕ) : 5 ^ m ≤ 2 * Nat.choose (3 * m) m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m =>
      have hstep : (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) *
            Nat.choose (3 * (m + 1)) (m + 1) =
          (m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1) *
            Nat.choose (3 * (m + 2)) (m + 2) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * (m + 1) by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m + 2 ≤ 3 * (m + 2) by omega)
        have hs1 : 3 * (m + 1) - (m + 1) = 2 * (m + 1) := by omega
        have hs2 : 3 * (m + 2) - (m + 2) = 2 * (m + 1) + 2 := by omega
        rw [hs1] at h1
        rw [hs2] at h2
        have hfac3 : (3 * (m + 2)).factorial =
            (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) *
              (3 * (m + 1)).factorial := by
          rw [show 3 * (m + 2) = (3 * (m + 1) + 2) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hfac2 : (2 * (m + 1) + 2).factorial =
            (2 * (m + 1) + 2) * (2 * (m + 1) + 1) * (2 * (m + 1)).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hfac1 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
        have hpos : 0 < (m + 1).factorial * (2 * (m + 1)).factorial :=
          mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) *
                Nat.choose (3 * (m + 1)) (m + 1) * ((m + 1).factorial * (2 * (m + 1)).factorial)
            = (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) *
                (Nat.choose (3 * (m + 1)) (m + 1) * (m + 1).factorial * (2 * (m + 1)).factorial) :=
              by ring
          _ = (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) *
                (3 * (m + 1)).factorial := by rw [h1]
          _ = (3 * (m + 2)).factorial := hfac3.symm
          _ = Nat.choose (3 * (m + 2)) (m + 2) * (m + 2).factorial *
                (2 * (m + 1) + 2).factorial := h2.symm
          _ = (m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1) *
                Nat.choose (3 * (m + 2)) (m + 2) *
                ((m + 1).factorial * (2 * (m + 1)).factorial) := by rw [hfac1, hfac2]; ring
      have hcoeff : 5 * ((m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1)) ≤
          (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) := by
        have hdiff : (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) =
            5 * ((m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1)) +
              m * (7 * m ^ 2 + 25 * m + 22) := by ring
        omega
      have hpos : 0 < (m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1) := by positivity
      apply Nat.le_of_mul_le_mul_left _ hpos
      calc (m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1) * 5 ^ (m + 2)
          = 5 * ((m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1)) * 5 ^ (m + 1) := by ring
        _ ≤ (3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) *
              (2 * Nat.choose (3 * (m + 1)) (m + 1)) := Nat.mul_le_mul hcoeff ih
        _ = 2 * ((3 * (m + 1) + 3) * (3 * (m + 1) + 2) * (3 * (m + 1) + 1) *
              Nat.choose (3 * (m + 1)) (m + 1)) := by ring
        _ = 2 * ((m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1) *
              Nat.choose (3 * (m + 2)) (m + 2)) := by rw [hstep]
        _ = (m + 2) * (2 * (m + 1) + 2) * (2 * (m + 1) + 1) *
              (2 * Nat.choose (3 * (m + 2)) (m + 2)) := by ring

private theorem choose_le_of_le_half {d m k : ℕ} (hmk : m ≤ k) (hk : k ≤ d / 2) :
    Nat.choose d m ≤ Nat.choose d k := by
  induction k with
  | zero =>
    have : m = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases hle : m ≤ k
    · have hprev := ih hle (by omega)
      have hstep : Nat.choose d k ≤ Nat.choose d (k + 1) := by
        have hmul := Nat.choose_succ_right_eq d k
        have hcmp : k + 1 ≤ d - k := by omega
        have h1 : (k + 1) * Nat.choose d k ≤ (d - k) * Nat.choose d k :=
          Nat.mul_le_mul_right _ hcmp
        rw [mul_comm (d - k) _] at h1
        rw [← hmul, mul_comm (Nat.choose d (k + 1)) (k + 1)] at h1
        exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)
      exact le_trans hprev hstep
    · have : m = k + 1 := by omega
      subst this; exact le_rfl

private theorem choose_balanced_lb {d a : ℕ} (h1 : d ≤ 3 * a) (h2 : 3 * a ≤ 2 * d) :
    5 ^ d ≤ 200 * (Nat.choose d a) ^ 3 := by
  let m := d / 3
  let r := d % 3
  have hdr : d = 3 * m + r := (Nat.div_add_mod d 3).symm
  have hr : r ≤ 2 := by omega
  let a' := min a (d - a)
  have ha'_choose : Nat.choose d a = Nat.choose d a' := by
    by_cases hle : a ≤ d - a
    · simp [a', hle]
    · simp only [a', min_eq_right (by omega : d - a ≤ a)]
      exact (Nat.choose_symm (by omega)).symm
  have hm_le_a' : m ≤ a' := by omega
  have ha'_le_half : a' ≤ d / 2 := by omega
  have hchoose_ge : Nat.choose (3 * m) m ≤ Nat.choose d a := by
    rw [ha'_choose]
    calc Nat.choose (3 * m) m
        ≤ Nat.choose d m := Nat.choose_le_choose m (by omega)
      _ ≤ Nat.choose d a' := choose_le_of_le_half hm_le_a' ha'_le_half
  have h5m := choose_three_mul_lb m
  have h5r : 5 ^ r ≤ 25 := by
    calc 5 ^ r ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) hr
      _ = 25 := by norm_num
  calc 5 ^ d = 5 ^ (3 * m + r) := by rw [← hdr]
    _ = 5 ^ r * (5 ^ m) ^ 3 := by rw [pow_add, mul_comm 3 m, pow_mul, mul_comm]
    _ ≤ 25 * (2 * Nat.choose (3 * m) m) ^ 3 :=
        Nat.mul_le_mul h5r (Nat.pow_le_pow_left h5m 3)
    _ ≤ 25 * (2 * Nat.choose d a) ^ 3 :=
        Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hchoose_ge) 3)
    _ = 200 * (Nat.choose d a) ^ 3 := by ring

private theorem choose_le_pow_rat (d j : ℕ) :
    (Nat.choose d j : ℚ) ≤ (21 / 20 : ℚ) ^ d * 20 ^ j := by
  by_cases hj : j ≤ d
  · have hbinom : ((1 : ℚ) / 20 + 1) ^ d =
        ∑ i ∈ Finset.range (d + 1), (1 / 20 : ℚ) ^ i * 1 ^ (d - i) * (Nat.choose d i : ℚ) :=
      add_pow (1 / 20 : ℚ) 1 d
    have hsingle : (1 / 20 : ℚ) ^ j * (Nat.choose d j : ℚ) ≤ (21 / 20 : ℚ) ^ d := by
      have hterm := Finset.single_le_sum
        (f := fun i => (1 / 20 : ℚ) ^ i * 1 ^ (d - i) * (Nat.choose d i : ℚ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : j < d + 1))
      simp only [one_pow, mul_one] at hterm hbinom
      have hsum_eq : (1 / 20 : ℚ) + 1 = 21 / 20 := by norm_num
      rw [hsum_eq] at hbinom
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsingle (show (0 : ℚ) ≤ 20 ^ j by positivity)
    have hcancel : (1 / 20 : ℚ) ^ j * (Nat.choose d j : ℚ) * 20 ^ j = (Nat.choose d j : ℚ) := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    rw [hcancel] at hmul
    exact hmul
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]
    positivity

private theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [pow_succ]
    omega

/-- Probabilistic existence of a 4-permutation bounded-degree expanding graph on `Fin d`
(`d ≥ 300`): across every balanced subset `A` (`d / 3 ≤ |A| ≤ 2 d / 3`), at least one of the four
permutations maps strictly more than `d / 30` vertices of `A` outside `A`. -/
theorem exists_four_perm_expander (d : ℕ) (hd : 300 ≤ d) :
    ∃ π : Fin 4 → Equiv.Perm (Fin d),
      ∀ A : Finset (Fin d), d ≤ 3 * A.card → 3 * A.card ≤ 2 * d →
        ∃ m : Fin 4, d / 30 < crossCount A (π m) := by
  let k := d / 30
  let balanced : Finset (Finset (Fin d)) :=
    Finset.univ.filter (fun A => d ≤ 3 * A.card ∧ 3 * A.card ≤ 2 * d)
  let bad (A : Finset (Fin d)) : Finset (Fin 4 → Equiv.Perm (Fin d)) :=
    Finset.univ.filter (fun π => ∀ m : Fin 4, crossCount A (π m) ≤ k)
  have hbad_lt : ∀ A ∈ balanced, 2 ^ d * (bad A).card < (d.factorial) ^ 4 := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨hA1, hA2⟩
    let a := A.card
    let B : Finset (Fin d) := Finset.univ \ A
    let b := B.card
    have hab : a + b = d := by
      have hcard : B.card = (Finset.univ : Finset (Fin d)).card -
          (A ∩ (Finset.univ : Finset (Fin d))).card := Finset.card_sdiff
      simp only [Finset.card_univ, Fintype.card_fin, Finset.inter_univ] at hcard
      have hale : a ≤ d := by simpa [a] using Finset.card_le_univ A
      omega
    have hfac_d : d.factorial = Nat.choose d a * (a.factorial * b.factorial) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ d by omega)
      rw [show d - a = b by omega] at h
      linarith [mul_assoc (Nat.choose d a) a.factorial b.factorial]
    let S₁ : Finset (Equiv.Perm (Fin d)) :=
      Finset.univ.filter (fun σ => crossCount A σ ≤ k)
    have hbad_eq : (bad A).card = S₁.card ^ 4 := by
      have heq : bad A = Fintype.piFinset (fun _ : Fin 4 => S₁) := by
        ext π
        simp [bad, S₁, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let sumJ : ℕ := ∑ j ∈ Finset.range (k + 1), Nat.choose a j * Nat.choose b j
    have hS₁_le : S₁.card ≤ sumJ * (a.factorial * b.factorial) := by
      have hsub : S₁ ⊆ (Finset.range (k + 1)).biUnion
          (fun j => Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => crossCount A σ = j)) := by
        intro σ hσ
        have hle : crossCount A σ ≤ k := (Finset.mem_filter.mp hσ).2
        exact Finset.mem_biUnion.mpr ⟨crossCount A σ, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc S₁.card
          ≤ ((Finset.range (k + 1)).biUnion (fun j =>
              Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => crossCount A σ = j))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => crossCount A σ = j)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              Nat.choose a j * Nat.choose b j * (a.factorial * b.factorial) :=
            Finset.sum_le_sum (fun j _ => card_perm_crossCount_eq_le A j)
        _ = sumJ * (a.factorial * b.factorial) := (Finset.sum_mul _ _ _).symm
    have hcore : 2 ^ d * sumJ ^ 4 < (Nat.choose d a) ^ 4 := by
      have hterm_rat : ∀ j ∈ Finset.range (k + 1),
          ((Nat.choose a j * Nat.choose b j : ℕ) : ℚ) ^ 30 ≤ (10000 : ℚ) ^ d := by
        intro j hj
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        have hj30 : 30 * j ≤ d := by omega
        have ha_le : Nat.choose a j ≤ Nat.choose d j := Nat.choose_le_choose j (by omega)
        have hb_le : Nat.choose b j ≤ Nat.choose d j := Nat.choose_le_choose j (by omega)
        have hprod_le : ((Nat.choose a j * Nat.choose b j : ℕ) : ℚ) ≤
            ((21 / 20 : ℚ) ^ d * 20 ^ j) ^ 2 := by
          have h1 : ((Nat.choose a j * Nat.choose b j : ℕ) : ℚ) ≤
              (Nat.choose d j : ℚ) * (Nat.choose d j : ℚ) := by
            exact_mod_cast Nat.mul_le_mul ha_le hb_le
          have hc := choose_le_pow_rat d j
          have h2 : (Nat.choose d j : ℚ) * (Nat.choose d j : ℚ) ≤
              ((21 / 20 : ℚ) ^ d * 20 ^ j) * ((21 / 20 : ℚ) ^ d * 20 ^ j) :=
            mul_le_mul hc hc (by positivity) (by positivity)
          linarith [sq ((21 / 20 : ℚ) ^ d * 20 ^ j)]
        have h21_10 : (21 / 20 : ℚ) ^ 10 ≤ 17 / 10 := by norm_num
        have h21_60 : (21 / 20 : ℚ) ^ 60 * 400 ≤ 10000 := by
          have h6 : ((21 / 20 : ℚ) ^ 10) ^ 6 ≤ (17 / 10 : ℚ) ^ 6 :=
            pow_le_pow_left₀ (by positivity) h21_10 6
          have h60 : (21 / 20 : ℚ) ^ 60 = ((21 / 20 : ℚ) ^ 10) ^ 6 := by ring
          rw [h60]
          have hnum : (17 / 10 : ℚ) ^ 6 * 400 ≤ 10000 := by norm_num
          linarith
        have hrhs_eq : (((21 / 20 : ℚ) ^ d * 20 ^ j) ^ 2) ^ 30 =
            ((21 / 20 : ℚ) ^ 60) ^ d * (400 : ℚ) ^ (30 * j) := by
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
          rw [show d * (2 * 30) = 60 * d by ring, pow_mul]
          rw [show j * (2 * 30) = 2 * (30 * j) by ring, pow_mul]
          norm_num
        calc ((Nat.choose a j * Nat.choose b j : ℕ) : ℚ) ^ 30
            ≤ (((21 / 20 : ℚ) ^ d * 20 ^ j) ^ 2) ^ 30 :=
              pow_le_pow_left₀ (by positivity) hprod_le 30
          _ = ((21 / 20 : ℚ) ^ 60) ^ d * (400 : ℚ) ^ (30 * j) := hrhs_eq
          _ ≤ ((21 / 20 : ℚ) ^ 60) ^ d * (400 : ℚ) ^ d := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_right₀ (by norm_num) hj30
          _ = ((21 / 20 : ℚ) ^ 60 * 400) ^ d := (mul_pow _ _ d).symm
          _ ≤ (10000 : ℚ) ^ d := pow_le_pow_left₀ (by positivity) h21_60 d
      have hsumJ_30 : (sumJ : ℕ) ^ 30 ≤ (d + 1) ^ 30 * 10000 ^ d := by
        have hrat : (sumJ : ℚ) ^ 30 ≤ ((d + 1 : ℚ) ^ 30) * (10000 : ℚ) ^ d := by
          have hne_r : (Finset.range (k + 1)).Nonempty :=
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          have hmax : ∃ j₀ ∈ Finset.range (k + 1),
              ∀ j ∈ Finset.range (k + 1),
                Nat.choose a j * Nat.choose b j ≤ Nat.choose a j₀ * Nat.choose b j₀ :=
            Finset.exists_max_image (Finset.range (k + 1))
              (fun j => Nat.choose a j * Nat.choose b j) hne_r
          rcases hmax with ⟨j₀, hj₀, hmax_j⟩
          have hsum_le : sumJ ≤ (d + 1) * (Nat.choose a j₀ * Nat.choose b j₀) := by
            calc sumJ ≤ ∑ _j ∈ Finset.range (k + 1), (Nat.choose a j₀ * Nat.choose b j₀) :=
                  Finset.sum_le_sum (fun j hj => hmax_j j hj)
              _ = (k + 1) * (Nat.choose a j₀ * Nat.choose b j₀) := by simp
              _ ≤ (d + 1) * (Nat.choose a j₀ * Nat.choose b j₀) :=
                  Nat.mul_le_mul_right _ (by omega)
          have hq_le :
              (sumJ : ℚ) ≤ (d + 1 : ℚ) * ((Nat.choose a j₀ * Nat.choose b j₀ : ℕ) : ℚ) := by
            exact_mod_cast hsum_le
          calc (sumJ : ℚ) ^ 30
              ≤ ((d + 1 : ℚ) * ((Nat.choose a j₀ * Nat.choose b j₀ : ℕ) : ℚ)) ^ 30 :=
                pow_le_pow_left₀ (by positivity) hq_le 30
            _ = (d + 1 : ℚ) ^ 30 * ((Nat.choose a j₀ * Nat.choose b j₀ : ℕ) : ℚ) ^ 30 :=
                mul_pow _ _ 30
            _ ≤ (d + 1 : ℚ) ^ 30 * (10000 : ℚ) ^ d :=
                mul_le_mul_of_nonneg_left (hterm_rat j₀ hj₀) (by positivity)
        exact_mod_cast hrat
      have hconst : 2 ^ 30 * 10000 ^ 4 * 256 ≤ 5 ^ 40 := by norm_num
      have hpoly : 200 ^ 40 * (d + 1) ^ 120 < 256 ^ d := by
        let t := d / 200
        have hd1 : d + 1 ≤ 2 ^ (t + 8) := by
          have ht : t + 1 ≤ 2 ^ t := nat_add_one_le_two_pow t
          have h200 : d + 1 ≤ 200 * (t + 1) := by omega
          calc d + 1 ≤ 200 * (t + 1) := h200
            _ ≤ 256 * 2 ^ t := Nat.mul_le_mul (by norm_num) ht
            _ = 2 ^ (t + 8) := by rw [pow_add]; ring
        have hexp : 120 * (t + 8) < 8 * (d - 40) := by omega
        have h200_le : 200 ^ 40 ≤ 256 ^ 40 := Nat.pow_le_pow_left (by norm_num) 40
        have h120 : (d + 1) ^ 120 < 256 ^ (d - 40) := by
          calc (d + 1) ^ 120
              ≤ (2 ^ (t + 8)) ^ 120 := Nat.pow_le_pow_left hd1 120
            _ = 2 ^ (120 * (t + 8)) := by rw [← pow_mul, mul_comm]
            _ < 2 ^ (8 * (d - 40)) := Nat.pow_lt_pow_right (by norm_num) hexp
            _ = 256 ^ (d - 40) := by rw [pow_mul]; norm_num
        calc 200 ^ 40 * (d + 1) ^ 120
            < 256 ^ 40 * 256 ^ (d - 40) :=
              Nat.mul_lt_mul_of_le_of_lt h200_le h120 (by positivity)
          _ = 256 ^ (40 + (d - 40)) := (pow_add 256 40 (d - 40)).symm
          _ = 256 ^ d := by rw [Nat.add_sub_of_le (by omega)]
      have hpow30 : (2 ^ d * sumJ ^ 4) ^ 30 < ((Nat.choose d a) ^ 4) ^ 30 := by
        have hbal := choose_balanced_lb hA1 hA2
        have hbal40 : 5 ^ (40 * d) ≤ 200 ^ 40 * ((Nat.choose d a) ^ 4) ^ 30 := by
          calc 5 ^ (40 * d) = (5 ^ d) ^ 40 := by rw [← pow_mul, mul_comm]
            _ ≤ (200 * (Nat.choose d a) ^ 3) ^ 40 := Nat.pow_le_pow_left hbal 40
            _ = 200 ^ 40 * ((Nat.choose d a) ^ 4) ^ 30 := by ring
        apply Nat.lt_of_mul_lt_mul_left (a := 200 ^ 40)
        calc 200 ^ 40 * (2 ^ d * sumJ ^ 4) ^ 30
            = 200 ^ 40 * (2 ^ (30 * d) * (sumJ ^ 30) ^ 4) := by ring
          _ ≤ 200 ^ 40 * (2 ^ (30 * d) * ((d + 1) ^ 30 * 10000 ^ d) ^ 4) := by
              apply Nat.mul_le_mul_left
              apply Nat.mul_le_mul_left
              exact Nat.pow_le_pow_left hsumJ_30 4
          _ = (200 ^ 40 * (d + 1) ^ 120) * (2 ^ 30 * 10000 ^ 4) ^ d := by
              rw [mul_pow, ← pow_mul, ← pow_mul, show 30 * 4 = 120 by rfl,
                show d * 4 = 4 * d by ring, pow_mul 10000 4 d, pow_mul 2 30 d, mul_pow]
              ring
          _ < 256 ^ d * (2 ^ 30 * 10000 ^ 4) ^ d :=
              Nat.mul_lt_mul_of_pos_right hpoly (by positivity)
          _ = (2 ^ 30 * 10000 ^ 4 * 256) ^ d := by rw [mul_comm, ← mul_pow]
          _ ≤ (5 ^ 40) ^ d := Nat.pow_le_pow_left hconst d
          _ = 5 ^ (40 * d) := (pow_mul 5 40 d).symm
          _ ≤ 200 ^ 40 * ((Nat.choose d a) ^ 4) ^ 30 := hbal40
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_left hge 30
      omega
    rw [hbad_eq, hfac_d]
    have hfac_pos : 0 < (a.factorial * b.factorial) ^ 4 :=
      pow_pos (mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)) 4
    calc 2 ^ d * S₁.card ^ 4
        ≤ 2 ^ d * (sumJ * (a.factorial * b.factorial)) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS₁_le 4)
      _ = (2 ^ d * sumJ ^ 4) * (a.factorial * b.factorial) ^ 4 := by rw [mul_pow]; ring
      _ < (Nat.choose d a) ^ 4 * (a.factorial * b.factorial) ^ 4 :=
          Nat.mul_lt_mul_of_pos_right hcore hfac_pos
      _ = (Nat.choose d a * (a.factorial * b.factorial)) ^ 4 := (mul_pow _ _ 4).symm
  have hbal_card : balanced.card ≤ 2 ^ d := by
    calc balanced.card ≤ (Finset.univ : Finset (Finset (Fin d))).card := Finset.card_le_univ _
      _ = 2 ^ d := by simp
  have hunion_lt : (balanced.biUnion bad).card <
      (Finset.univ : Finset (Fin 4 → Equiv.Perm (Fin d))).card := by
    have huniv_card : (Finset.univ : Finset (Fin 4 → Equiv.Perm (Fin d))).card =
        (d.factorial) ^ 4 := by
      simp [Fintype.card_pi, Fintype.card_perm]
    rw [huniv_card]
    by_cases hne : balanced.Nonempty
    · obtain ⟨A₀, hA₀, hmax⟩ := Finset.exists_max_image balanced (fun A => (bad A).card) hne
      calc (balanced.biUnion bad).card
          ≤ ∑ A ∈ balanced, (bad A).card := Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ balanced, (bad A₀).card := Finset.sum_le_sum hmax
        _ = balanced.card * (bad A₀).card := by simp
        _ ≤ 2 ^ d * (bad A₀).card := Nat.mul_le_mul_right _ hbal_card
        _ < (d.factorial) ^ 4 := hbad_lt A₀ hA₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.biUnion_empty, Finset.card_empty]
      positivity
  have hne_compl : ((Finset.univ : Finset (Fin 4 → Equiv.Perm (Fin d))) \
      balanced.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin 4 → Equiv.Perm (Fin d))) ⊆ balanced.biUnion bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hempty
    have := Finset.card_le_card hsub
    omega
  obtain ⟨π, hπ⟩ := hne_compl
  have hπ_not : π ∉ balanced.biUnion bad := (Finset.mem_sdiff.mp hπ).2
  refine ⟨π, fun A hA1 hA2 => ?_⟩
  have hA_mem : A ∈ balanced := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1, hA2⟩
  have hnot_bad : π ∉ bad A := fun hb => hπ_not (Finset.mem_biUnion.mpr ⟨A, hA_mem, hb⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot_bad
  exact hnot_bad

end BoundedDegreeExpander

section InducedMatching

/-- Simple undirected adjacency induced by four permutations `π : Fin 4 → Perm (Fin d)`. -/
@[expose] def permAdj {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) (u w : Fin d) : Prop :=
  u ≠ w ∧ ∃ m : Fin 4, π m u = w ∨ π m w = u

/-- Decidability of `permAdj`. -/
instance permAdjDecidable {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) :
    DecidableRel (permAdj π) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Symmetry of `permAdj`. -/
theorem permAdj_symm {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) {u w : Fin d}
    (h : permAdj π u w) : permAdj π w u :=
  ⟨h.1.symm, h.2.imp (fun _ hm => hm.symm)⟩

/-- Closed neighborhood `N[u]` in the 4-permutation graph. -/
private def closedNbr {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) (u : Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun w => w = u ∨ permAdj π u w)

private theorem card_nbr_le_eight {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) (u : Fin d) :
    (Finset.univ.filter (fun w => permAdj π u w)).card ≤ 8 := by
  let S : Finset (Fin d) :=
    (Finset.univ : Finset (Fin 4)).image (fun m => π m u) ∪
    (Finset.univ : Finset (Fin 4)).image (fun m => (π m).symm u)
  have hsub : Finset.univ.filter (fun w => permAdj π u w) ⊆ S := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2.2 with ⟨m, hm | hm⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩)
      rw [← hm, Equiv.symm_apply_apply]
  calc (Finset.univ.filter (fun w => permAdj π u w)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin 4)).image (fun m => π m u)).card +
          ((Finset.univ : Finset (Fin 4)).image (fun m => (π m).symm u)).card :=
        Finset.card_union_le _ _
    _ ≤ 4 + 4 := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 8 := rfl

private theorem card_closedNbr_le_nine {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) (u : Fin d) :
    (closedNbr π u).card ≤ 9 := by
  have hsub : closedNbr π u ⊆ insert u (Finset.univ.filter (fun w => permAdj π u w)) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with rfl | hadj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
  calc (closedNbr π u).card
      ≤ (insert u (Finset.univ.filter (fun w => permAdj π u w))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun w => permAdj π u w)).card + 1 := Finset.card_insert_le _ _
    _ ≤ 8 + 1 := Nat.add_le_add_right (card_nbr_le_eight π u) 1
    _ = 9 := rfl

/-- Canonical set of undirected edges `(u, w)` with `u < w` of the 4-permutation graph. -/
def permEdges {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) : Finset (Fin d × Fin d) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ permAdj π p.1 p.2)

/-- Membership criterion for `permEdges`. -/
theorem mem_permEdges_iff {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) {e : Fin d × Fin d} :
    e ∈ permEdges π ↔ e.1 < e.2 ∧ permAdj π e.1 e.2 := by
  simp [permEdges]

/-- The 4-permutation graph has at most `4 * d` undirected edges. -/
theorem card_permEdges_le {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d)) :
    (permEdges π).card ≤ 4 * d := by
  let f : Fin 4 × Fin d → Fin d × Fin d := fun p =>
    if p.2 < π p.1 p.2 then (p.2, π p.1 p.2) else (π p.1 p.2, p.2)
  have hsub : permEdges π ⊆ (Finset.univ : Finset (Fin 4 × Fin d)).image f := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hlt, _, m, hm | hm⟩
    · refine Finset.mem_image.mpr ⟨(m, e.1), Finset.mem_univ _, ?_⟩
      simp only [f, hm, hlt, ↓reduceIte]
    · refine Finset.mem_image.mpr ⟨(m, e.2), Finset.mem_univ _, ?_⟩
      have hnot : ¬ e.2 < e.1 := not_lt.mpr (le_of_lt hlt)
      simp only [f, hm, hnot, ↓reduceIte]
  calc (permEdges π).card
      ≤ ((Finset.univ : Finset (Fin 4 × Fin d)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 4 × Fin d)).card := Finset.card_image_le
    _ = 4 * d := by simp

/-- Greedy induced matching extraction: if a subset `S ⊆ X × Y` of crossing edges of the
4-permutation graph has `|S| ≥ 144 * r`, then `S` contains an induced matching of size `r`. -/
theorem exists_induced_matching {d : ℕ} (π : Fin 4 → Equiv.Perm (Fin d))
    {X Y : Finset (Fin d)} (hdisj : Disjoint X Y) :
    ∀ (r : ℕ) (S : Finset (Fin d × Fin d)),
      (∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y ∧ permAdj π e.1 e.2) →
      144 * r ≤ S.card →
      ∃ (u w : Fin r → Fin d),
        (∀ k, (u k, w k) ∈ S) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ w i ≠ w j ∧
          ¬ permAdj π (u i) (u j) ∧ ¬ permAdj π (w i) (w j) ∧ ¬ permAdj π (u i) (w j)) := by
  intro r
  induction r with
  | zero =>
    intro _ _ _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    intro S hS hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨a, b⟩, hab⟩ := hne
    let U : Finset (Fin d) := closedNbr π a ∪ closedNbr π b
    let S' : Finset (Fin d × Fin d) := S.filter (fun e => e.1 ∉ U ∧ e.2 ∉ U)
    have hdel_le : (S \ S').card ≤ 144 := by
      let hit : Finset (Fin d × Fin d) := S.filter (fun e => e.1 ∈ U ∨ e.2 ∈ U)
      have hsub : S \ S' ⊆ hit := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heS, henot⟩
        simp only [S', Finset.mem_filter, heS, true_and, not_and_or, not_not] at henot
        exact Finset.mem_filter.mpr ⟨heS, henot⟩
      have hhit_sub : hit ⊆ U.biUnion (fun z =>
          S.filter (fun e => e.1 = z ∨ e.2 = z)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heS, hz | hz⟩
        · exact Finset.mem_biUnion.mpr ⟨e.1, hz, Finset.mem_filter.mpr ⟨heS, Or.inl rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨e.2, hz, Finset.mem_filter.mpr ⟨heS, Or.inr rfl⟩⟩
      have hdeg_z : ∀ z : Fin d, (S.filter (fun e => e.1 = z ∨ e.2 = z)).card ≤ 8 := by
        intro z
        calc (S.filter (fun e => e.1 = z ∨ e.2 = z)).card
            ≤ (Finset.univ.filter (fun w => permAdj π z w)).card := by
              refine Finset.card_le_card_of_injOn (fun e => if e.1 = z then e.2 else e.1) ?_ ?_
              · intro e he
                rcases Finset.mem_filter.mp he with ⟨heS, h1 | h2⟩
                · simp only [h1, ↓reduceIte]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ (hS e heS).2.2⟩
                · have hne1 : e.1 ≠ z := by
                    intro h1
                    have hzX : z ∈ X := h1 ▸ (hS e heS).1
                    have hzY : z ∈ Y := h2 ▸ (hS e heS).2.1
                    exact Finset.disjoint_left.mp hdisj hzX hzY
                  simp only [hne1, ↓reduceIte]
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, permAdj_symm π (h2 ▸ (hS e heS).2.2)⟩
              · intro e₁ he₁ e₂ he₂ heq
                rcases Finset.mem_filter.mp he₁ with ⟨he₁S, h1₁ | h2₁⟩ <;>
                  rcases Finset.mem_filter.mp he₂ with ⟨he₂S, h1₂ | h2₂⟩
                · simp only [h1₁, h1₂, ↓reduceIte] at heq
                  exact Prod.ext (h1₁.trans h1₂.symm) heq
                · exfalso
                  exact Finset.disjoint_left.mp hdisj
                    (h1₁ ▸ (hS e₁ he₁S).1) (h2₂ ▸ (hS e₂ he₂S).2.1)
                · exfalso
                  exact Finset.disjoint_left.mp hdisj
                    (h1₂ ▸ (hS e₂ he₂S).1) (h2₁ ▸ (hS e₁ he₁S).2.1)
                · have hn1 : e₁.1 ≠ z := fun h =>
                    Finset.disjoint_left.mp hdisj (h ▸ (hS e₁ he₁S).1) (h2₁ ▸ (hS e₁ he₁S).2.1)
                  have hn2 : e₂.1 ≠ z := fun h =>
                    Finset.disjoint_left.mp hdisj (h ▸ (hS e₂ he₂S).1) (h2₂ ▸ (hS e₂ he₂S).2.1)
                  simp only [hn1, hn2, ↓reduceIte] at heq
                  exact Prod.ext heq (h2₁.trans h2₂.symm)
          _ ≤ 8 := card_nbr_le_eight π z
      have hU_card : U.card ≤ 18 := by
        calc U.card ≤ (closedNbr π a).card + (closedNbr π b).card := Finset.card_union_le _ _
          _ ≤ 9 + 9 := Nat.add_le_add (card_closedNbr_le_nine π a) (card_closedNbr_le_nine π b)
          _ = 18 := rfl
      calc (S \ S').card ≤ hit.card := Finset.card_le_card hsub
        _ ≤ (U.biUnion (fun z => S.filter (fun e => e.1 = z ∨ e.2 = z))).card :=
            Finset.card_le_card hhit_sub
        _ ≤ ∑ z ∈ U, (S.filter (fun e => e.1 = z ∨ e.2 = z)).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ U, 8 := Finset.sum_le_sum (fun z _ => hdeg_z z)
        _ = U.card * 8 := by simp
        _ ≤ 18 * 8 := Nat.mul_le_mul_right 8 hU_card
        _ = 144 := rfl
    have hS'_card : 144 * r ≤ S'.card := by
      have hsub : S' ⊆ S := Finset.filter_subset _ S
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨u', w', hmem', hind'⟩ := ih S' (fun e he => hS e (Finset.filter_subset _ S he)) hS'_card
    let u : Fin (r + 1) → Fin d := Fin.cons a u'
    let w : Fin (r + 1) → Fin d := Fin.cons b w'
    have hnotU : ∀ j : Fin r, u' j ∉ U ∧ w' j ∉ U := fun j =>
      (Finset.mem_filter.mp (hmem' j)).2
    have hnot_in : ∀ z ∉ U, z ≠ a ∧ z ≠ b ∧ ¬ permAdj π a z ∧ ¬ permAdj π b z := by
      intro z hz
      refine ⟨fun h => hz (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)),
        fun h => hz (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)),
        fun h => hz (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)),
        fun h => hz (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩))⟩
    refine ⟨u, w, ?_, ?_⟩
    · intro k
      refine Fin.cases hab (fun j => (Finset.filter_subset _ S) (hmem' j)) k
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => ?_) j
        obtain ⟨huU, hwU⟩ := hnotU j'
        obtain ⟨hua, _, hna_u, _⟩ := hnot_in (u' j') huU
        obtain ⟨_, hwb, hna_w, hnb_w⟩ := hnot_in (w' j') hwU
        exact ⟨hua.symm, hwb.symm, hna_u, hnb_w, hna_w⟩
      · refine Fin.cases (fun _ => ?_) (fun j' hne => ?_) j
        · obtain ⟨huU, hwU⟩ := hnotU i'
          obtain ⟨hua, _, hna_u, hnb_u⟩ := hnot_in (u' i') huU
          obtain ⟨_, hwb, _, hnb_w⟩ := hnot_in (w' i') hwU
          exact ⟨hua, hwb, fun h => hna_u (permAdj_symm π h),
            fun h => hnb_w (permAdj_symm π h), fun h => hnb_u (permAdj_symm π h)⟩
        · exact hind' i' j' (fun h => hne (congrArg Fin.succ h))

end InducedMatching

end Papers.arxiv_2408_00876

end
