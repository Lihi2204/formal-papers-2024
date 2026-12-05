

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savari Prabhu, T. Jenifer Janany, Sandi
   Klavžar, "Metric dimensions of generalized Sierpiński graphs over squares", arXiv:2404.00771v1,
   https://arxiv.org/abs/2404.00771v1, DOI: https://doi.org/10.1016/j.amc.2025.129528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph
/-!
# Resolving Sets for Generalized Sierpiński Graphs over Squares
This module formalizes the resolving set family $R_r$ for $S_{C_4}^r$
(`(cycleGraph 4).sierpinskiGraph r`), its cardinality recurrence and closed form, the computable
distance `SimpleGraph.squareDist`, corner eccentricity ($2^{r+1} - 2$) and global diameter
($5 \cdot 2^{r-1} - 4$) bounds, block and opposite-block separation lemmas, the involution
`SimpleGraph.flipSquareIso`, and the inductive proof that $R_r$ is a metric generator (and edge
metric generator) of $S_{C_4}^r$ for $r \ge 1$.
## Main declarations
* `SimpleGraph.squareCornerWord`, `SimpleGraph.squareCornerWord_def`,
  `SimpleGraph.squareResolvingSet`, `SimpleGraph.squareResolvingSet_def`,
  `SimpleGraph.squareResolvingSet_two`, `SimpleGraph.squareResolvingSet_three`,
  `SimpleGraph.const_zero_mem_squareResolvingSet`, `SimpleGraph.const_one_mem_squareResolvingSet`,
  `SimpleGraph.snoc_const_two_zero_mem_squareResolvingSet`,
  `SimpleGraph.snoc_const_three_one_mem_squareResolvingSet`,
  `SimpleGraph.card_squareResolvingSet_recurrence`,
  `SimpleGraph.card_squareResolvingSet_recurrence_two_ne`, `SimpleGraph.three_dvd_two_add_four_pow`,
  `SimpleGraph.three_mul_card_squareResolvingSet`, `SimpleGraph.card_squareResolvingSet`,
  `SimpleGraph.squareDist`, `SimpleGraph.squareDist_def`, `SimpleGraph.squareDist_eq_dist`,
  `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_const_le`,
  `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_corner_le`,
  `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_le`,
  `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_three_counterexample`,
  `SimpleGraph.dist_const_snoc_corner`, `SimpleGraph.dist_snoc_add_two_const`,
  `SimpleGraph.dist_block_opposite_lt_of_head_ne`, `SimpleGraph.dist_corner_block_sep`,
  `SimpleGraph.dist_core_block_sep`, `SimpleGraph.dist_cons_const_add_two_eq_of_opposite`,
  `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_cons_all_three_eq`,
  `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_four_witness_eq`, `SimpleGraph.flipFin4`,
  `SimpleGraph.flipCycle4Iso`, `SimpleGraph.flipSquareIso`,
  `SimpleGraph.flipSquareIso_mem_squareResolvingSet_iff`, `SimpleGraph.squareCoreResolvingSet`,
  `SimpleGraph.eq_corner_twin_pair_of_forall_dist_eq_squareCoreResolvingSet`,
  `SimpleGraph.isMetricGenerator_squareResolvingSet`,
  `SimpleGraph.isEdgeMetricGenerator_squareResolvingSet`,
  `SimpleGraph.metricDim_sierpinskiGraph_cycleGraph_four_le`,
  `SimpleGraph.edgeMetricDim_sierpinskiGraph_cycleGraph_four_le`.
## Source correspondence
* `gsemd15arXiv.tex` (`arXiv:2404.00771v1`), Section 4,
  `\label{main}`.
-/

@[expose] public section

namespace Papers.arxiv_2404_00771

open SimpleGraph

/-! ### 1. The Resolving Set Family $R_r$ -/
section ResolvingFamily
/-- The corner word `a b^n c` of length `n + 2` over `Fin 4`. -/
def squareCornerWord (a b c : Fin 4) (n : ℕ) : Fin (n + 2) → Fin 4 :=
  Fin.cons a (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) b) c)
/-- Definitional expansion of `SimpleGraph.squareCornerWord`. -/
theorem squareCornerWord_def (a b c : Fin 4) (n : ℕ) : squareCornerWord a b c n =
    Fin.cons a (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) b) c) := rfl
@[simp] theorem squareCornerWord_zero (a b c : Fin 4) (n : ℕ) :
    squareCornerWord a b c n 0 = a := by simp [squareCornerWord]
@[simp] theorem squareCornerWord_succ (a b c : Fin 4) (n : ℕ) (i : Fin (n + 1)) :
    squareCornerWord a b c n i.succ =
      Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) b) c i := by simp [squareCornerWord]
@[simp] theorem squareCornerWord_last (a b c : Fin 4) (n : ℕ) :
    squareCornerWord a b c n (Fin.last (n + 1)) = c := by
  rw [← Fin.succ_last, squareCornerWord_succ, Fin.snoc_last]
@[simp] theorem tail_squareCornerWord (a b c : Fin 4) (n : ℕ) :
    Fin.tail (squareCornerWord a b c n) =
      Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) b) c := by simp [squareCornerWord]
private lemma snoc_const_same {α : Type*} (a : α) (n : ℕ) :
    Fin.snoc (α := fun _ ↦ α) (Function.const (Fin n) a) a = Function.const (Fin (n + 1)) a := by
  ext i; cases i using Fin.lastCases <;> simp
private lemma cons_const_same {α : Type*} (a : α) (n : ℕ) :
    Fin.cons (α := fun _ ↦ α) a (Function.const (Fin n) a) = Function.const (Fin (n + 1)) a := by
  ext i; cases i using Fin.cases <;> simp
private lemma cons_snoc_const {α : Type*} (a b : α) (n : ℕ) :
    Fin.cons (α := fun _ ↦ α) a (Fin.snoc (α := fun _ ↦ α) (Function.const (Fin n) a) b) =
      Fin.snoc (α := fun _ ↦ α) (Function.const (Fin (n + 1)) a) b := by
  rw [Fin.cons_snoc_eq_snoc_cons, cons_const_same]

/-- The resolving set family $R_r \subseteq (\mathrm{Fin}\, 4)^r$ for $S_{C_4}^r$. -/
def squareResolvingSet : (r : ℕ) → Finset (Fin r → Fin 4)
  | 0 => ∅ | 1 => {fun _ ↦ 0, fun _ ↦ 1}
  | n + 2 =>
      ((squareResolvingSet (n + 1)).image (Fin.cons 0) \
        {squareCornerWord 0 1 1 n, squareCornerWord 0 3 1 n}) ∪
      ((squareResolvingSet (n + 1)).image (Fin.cons 1) \
        {squareCornerWord 1 0 0 n, squareCornerWord 1 2 0 n}) ∪
      ((squareResolvingSet (n + 1)).image (Fin.cons 2) \
        {squareCornerWord 2 1 1 n, squareCornerWord 2 3 1 n}) ∪
      ((squareResolvingSet (n + 1)).image (Fin.cons 3) \
        {squareCornerWord 3 0 0 n, squareCornerWord 3 2 0 n})
/-- Definitional expansion of `SimpleGraph.squareResolvingSet`. -/
theorem squareResolvingSet_def (r : ℕ) : squareResolvingSet r = match r with
    | 0 => ∅ | 1 => {fun _ ↦ 0, fun _ ↦ 1}
    | n + 2 =>
        ((squareResolvingSet (n + 1)).image (Fin.cons 0) \
          {squareCornerWord 0 1 1 n, squareCornerWord 0 3 1 n}) ∪
        ((squareResolvingSet (n + 1)).image (Fin.cons 1) \
          {squareCornerWord 1 0 0 n, squareCornerWord 1 2 0 n}) ∪
        ((squareResolvingSet (n + 1)).image (Fin.cons 2) \
          {squareCornerWord 2 1 1 n, squareCornerWord 2 3 1 n}) ∪
        ((squareResolvingSet (n + 1)).image (Fin.cons 3) \
          {squareCornerWord 3 0 0 n, squareCornerWord 3 2 0 n}) := by
  cases r with | zero => rfl | succ r => cases r <;> rfl
@[simp] theorem squareResolvingSet_zero : squareResolvingSet 0 = ∅ := rfl
@[simp] theorem squareResolvingSet_one : squareResolvingSet 1 = {fun _ ↦ 0, fun _ ↦ 1} := rfl
private lemma finset_two_sdiff_eq {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α) \ {b, b} = {a} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, h⟩ ↦ hx.resolve_right fun hb ↦ h (hb ▸ Or.inl rfl),
    fun hx ↦ ⟨Or.inl hx, by simp [hx, hab]⟩⟩
private lemma finset_four_sdiff_eq {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α) \ {b, d} = {a, c} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun ⟨hx, hb, hd⟩ ↦ by rcases hx with rfl | rfl | rfl | rfl <;>
      first | exact (hb rfl).elim | exact (hd rfl).elim | simp,
    fun hx ↦ by rcases hx with rfl | rfl <;> simp [hab, had, hcb, hcd]⟩
private lemma cons_vec_two (a b c : Fin 4) : Fin.cons a ![b, c] = ![a, b, c] := by
  ext i; fin_cases i <;> rfl
private lemma cons_vec_one (a b : Fin 4) : Fin.cons a (fun _ : Fin 1 ↦ b) = ![a, b] := by
  ext i; fin_cases i <;> rfl
private lemma cornerWord_zero_eq (a b c : Fin 4) : squareCornerWord a b c 0 = ![a, c] := by
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact squareCornerWord_last a b c 0
private lemma cornerWord_one_eq (a b c : Fin 4) : squareCornerWord a b c 1 = ![a, b, c] := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    change squareCornerWord a b c 1 (0 : Fin 2).succ = b; rw [squareCornerWord_succ]
    change Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 1) b) c (0 : Fin 1).castSucc = b
    simp
  | ⟨2, _⟩ => exact squareCornerWord_last a b c 1

/-- Explicit enumeration of `SimpleGraph.squareResolvingSet 2`. -/
theorem squareResolvingSet_two :
    squareResolvingSet 2 = {![0, 0], ![1, 1], ![2, 0], ![3, 1]} := by
  rw [squareResolvingSet_def 2]; dsimp only; rw [squareResolvingSet_one]
  simp only [Finset.image_insert, Finset.image_singleton, cons_vec_one, cornerWord_zero_eq]
  have hne : ∀ a b p : Fin 4, a ≠ b → (![p, a] : Fin 2 → Fin 4) ≠ ![p, b] :=
    fun _ _ _ hab h ↦ hab (congrFun h 1)
  rw [Finset.pair_comm ![1, 0] ![1, 1], Finset.pair_comm ![3, 0] ![3, 1],
    finset_two_sdiff_eq (hne 0 1 0 (by decide)), finset_two_sdiff_eq (hne 1 0 1 (by decide)),
    finset_two_sdiff_eq (hne 0 1 2 (by decide)), finset_two_sdiff_eq (hne 1 0 3 (by decide))]
  simp only [Finset.singleton_union, Finset.insert_union]

/-- Explicit enumeration of `SimpleGraph.squareResolvingSet 3`. -/
theorem squareResolvingSet_three : squareResolvingSet 3 =
    {![0, 0, 0], ![0, 2, 0], ![1, 1, 1], ![1, 3, 1],
      ![2, 0, 0], ![2, 2, 0], ![3, 1, 1], ![3, 3, 1]} := by
  rw [squareResolvingSet_def 3]; dsimp only; rw [squareResolvingSet_two]
  simp only [Finset.image_insert, Finset.image_singleton, cons_vec_two, cornerWord_one_eq]
  have hne : ∀ u v : Fin 3 → Fin 4, u 1 ≠ v 1 → u ≠ v := fun _ _ h heq ↦ h (congrFun heq 1)
  have hf : ∀ p a b c d x y : Fin 4, a ≠ b → a ≠ d → c ≠ b → c ≠ d →
      ({![p, a, x], ![p, b, y], ![p, c, x], ![p, d, y]} : Finset (Fin 3 → Fin 4)) \
        {![p, b, y], ![p, d, y]} = {![p, a, x], ![p, c, x]} := fun _ _ _ _ _ _ _ h1 h2 h3 h4 ↦
    finset_four_sdiff_eq (hne _ _ h1) (hne _ _ h2) (hne _ _ h3) (hne _ _ h4)
  rw [Finset.insert_comm ![1, 0, 0], Finset.pair_comm ![1, 2, 0], Finset.insert_comm ![3, 0, 0],
    Finset.pair_comm ![3, 2, 0], hf 0 0 1 2 3 0 1 (by decide) (by decide) (by decide) (by decide),
    hf 1 1 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide),
    hf 2 0 1 2 3 0 1 (by decide) (by decide) (by decide) (by decide),
    hf 3 1 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide)]
  simp only [Finset.insert_union, Finset.singleton_union]
private lemma mem_image_cons_iff {n : ℕ} {S : Finset (Fin n → Fin 4)} {a : Fin 4}
    {x : Fin (n + 1) → Fin 4} : x ∈ S.image (Fin.cons a) ↔ x 0 = a ∧ Fin.tail x ∈ S := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨u, huS, hux⟩ ↦ ?_, fun ⟨hx0, htail⟩ ↦ ⟨Fin.tail x, htail, ?_⟩⟩
  · subst hux; exact ⟨rfl, by simpa using huS⟩
  · rw [← hx0, Fin.cons_self_tail]
@[simp] theorem mem_squareResolvingSet_succ_succ_iff (n : ℕ) (x : Fin (n + 2) → Fin 4) :
    x ∈ squareResolvingSet (n + 2) ↔ Fin.tail x ∈ squareResolvingSet (n + 1) ∧
      ((x 0 = 0 ∧ x ≠ squareCornerWord 0 1 1 n ∧ x ≠ squareCornerWord 0 3 1 n) ∨
       (x 0 = 1 ∧ x ≠ squareCornerWord 1 0 0 n ∧ x ≠ squareCornerWord 1 2 0 n) ∨
       (x 0 = 2 ∧ x ≠ squareCornerWord 2 1 1 n ∧ x ≠ squareCornerWord 2 3 1 n) ∨
       (x 0 = 3 ∧ x ≠ squareCornerWord 3 0 0 n ∧ x ≠ squareCornerWord 3 2 0 n)) := by
  rw [squareResolvingSet_def (n + 2)]; dsimp only
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_image_cons_iff, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  exact ⟨by rintro (((⟨⟨h0, ht⟩, h⟩ | ⟨⟨h0, ht⟩, h⟩) | ⟨⟨h0, ht⟩, h⟩) | ⟨⟨h0, ht⟩, h⟩) <;>
      exact ⟨ht, by simp [*]⟩,
    by rintro ⟨ht, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩ <;> simp [*]⟩
private lemma ne_squareCornerWord_of_last_ne {n : ℕ} {x : Fin (n + 2) → Fin 4}
    {a b c : Fin 4} (h : x (Fin.last (n + 1)) ≠ c) : x ≠ squareCornerWord a b c n :=
  fun heq ↦ h (by rw [heq, squareCornerWord_last])

/-- The all-zero corner `0^r` belongs to `squareResolvingSet r` for every `1 ≤ r`. -/
theorem const_zero_mem_squareResolvingSet {r : ℕ} (hr : 1 ≤ r) :
    Function.const (Fin r) 0 ∈ squareResolvingSet r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m with
  | zero => rw [squareResolvingSet_one]; exact Finset.mem_insert_self _ _
  | succ m ih =>
    rw [mem_squareResolvingSet_succ_succ_iff]
    exact ⟨ih (by omega), Or.inl ⟨rfl, ne_squareCornerWord_of_last_ne (by simp),
      ne_squareCornerWord_of_last_ne (by simp)⟩⟩

/-- The all-one corner `1^r` belongs to `squareResolvingSet r` for every `1 ≤ r`. -/
theorem const_one_mem_squareResolvingSet {r : ℕ} (hr : 1 ≤ r) :
    Function.const (Fin r) 1 ∈ squareResolvingSet r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m with
  | zero =>
    rw [squareResolvingSet_one]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  | succ m ih =>
    rw [mem_squareResolvingSet_succ_succ_iff]
    exact ⟨ih (by omega), Or.inr (Or.inl ⟨rfl, ne_squareCornerWord_of_last_ne (by simp),
      ne_squareCornerWord_of_last_ne (by simp)⟩)⟩
private lemma snoc_const_mem_aux (a b c : Fin 4)
    (hab : (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 0))
    (hmem : Function.const (Fin 1) b ∈ squareResolvingSet 1) (n : ℕ) :
    Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) a) b ∈
      squareResolvingSet (n + 2) := by
  have hbc : b ≠ c := by rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  induction n with
  | zero =>
    rw [mem_squareResolvingSet_succ_succ_iff]
    have ht : Fin.tail (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 1) a) b) =
        Function.const (Fin 1) b := by ext i; fin_cases i; rfl
    have hl : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 1) a) b (Fin.last 1) ≠ c := by
      rw [Fin.snoc_last]; exact hbc
    rw [ht]; refine ⟨hmem, ?_⟩; rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by simp, ne_squareCornerWord_of_last_ne hl,
        ne_squareCornerWord_of_last_ne hl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp, ne_squareCornerWord_of_last_ne hl,
        ne_squareCornerWord_of_last_ne hl⟩))
  | succ n ih =>
    rw [← cons_snoc_const a b (n + 1), mem_squareResolvingSet_succ_succ_iff]
    have hl : Fin.cons (α := fun _ ↦ Fin 4) a (Fin.snoc (α := fun _ ↦ Fin 4)
        (Function.const (Fin (n + 1)) a) b) (Fin.last (n + 2)) ≠ c := by
      rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]; exact hbc
    refine ⟨by simpa using ih, ?_⟩; rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, ne_squareCornerWord_of_last_ne hl,
        ne_squareCornerWord_of_last_ne hl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, ne_squareCornerWord_of_last_ne hl,
        ne_squareCornerWord_of_last_ne hl⟩))

/-- The corner word `2^{n+1} 0` belongs to `squareResolvingSet (n + 2)` for every `n`. -/
theorem snoc_const_two_zero_mem_squareResolvingSet (n : ℕ) :
    Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 2) 0 ∈
      squareResolvingSet (n + 2) :=
  snoc_const_mem_aux 2 0 1 (Or.inl ⟨rfl, rfl, rfl⟩) (const_zero_mem_squareResolvingSet le_rfl) n

/-- The corner word `3^{n+1} 1` belongs to `squareResolvingSet (n + 2)` for every `n`. -/
theorem snoc_const_three_one_mem_squareResolvingSet (n : ℕ) :
    Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 3) 1 ∈
      squareResolvingSet (n + 2) :=
  snoc_const_mem_aux 3 1 0 (Or.inr ⟨rfl, rfl, rfl⟩) (const_one_mem_squareResolvingSet le_rfl) n

end ResolvingFamily
/-! ### 2. Cardinality Recurrence and Closed Form -/
section Cardinality
private lemma squareResolvingBlock_card_eq {n : ℕ} (a b₁ b₂ c : Fin 4) (hb : b₁ ≠ b₂)
    (ht1 : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) b₁) c ∈
      squareResolvingSet (n + 2)) (ht2 : Fin.snoc (α := fun _ ↦ Fin 4)
      (Function.const (Fin (n + 1)) b₂) c ∈ squareResolvingSet (n + 2)) :
    ((squareResolvingSet (n + 2)).image (Fin.cons a) \
        {squareCornerWord a b₁ c (n + 1), squareCornerWord a b₂ c (n + 1)}).card =
      (squareResolvingSet (n + 2)).card - 2 := by
  have h1 : ∀ b : Fin 4, squareCornerWord a b c (n + 1) 1 = b := fun b ↦ by
    change squareCornerWord a b c (n + 1) (0 : Fin (n + 2)).succ = b; rw [squareCornerWord_succ]
    change Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) b) c
      (0 : Fin (n + 1)).castSucc = b; simp
  have hne : squareCornerWord a b₁ c (n + 1) ≠ squareCornerWord a b₂ c (n + 1) :=
    fun heq ↦ hb ((h1 b₁).symm.trans ((congrFun heq 1).trans (h1 b₂)))
  have hsub : {squareCornerWord a b₁ c (n + 1), squareCornerWord a b₂ c (n + 1)} ⊆
      (squareResolvingSet (n + 2)).image (Fin.cons a) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [mem_image_cons_iff] <;>
      [exact ⟨rfl, by simpa using ht1⟩; exact ⟨rfl, by simpa using ht2⟩]
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne,
    Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ ↦ Fin 4) a)]
private lemma disjoint_image_cons {m : ℕ} (S T : Finset (Fin m → Fin 4)) {a b : Fin 4}
    (hab : a ≠ b) (U V : Finset (Fin (m + 1) → Fin 4)) :
    Disjoint (S.image (Fin.cons a) \ U) (T.image (Fin.cons b) \ V) := by
  rw [Finset.disjoint_left]; intro x hx hy; exact hab ((mem_image_cons_iff.mp
    (Finset.mem_sdiff.mp hx).1).1.symm.trans (mem_image_cons_iff.mp (Finset.mem_sdiff.mp hy).1).1)
/-- For every `r ≥ 3`, `squareResolvingSet r` satisfies `|R_r| = 4 * (|R_{r - 1}| - 2)`. -/
theorem card_squareResolvingSet_recurrence {r : ℕ} (hr : 3 ≤ r) :
    (squareResolvingSet r).card = 4 * ((squareResolvingSet (r - 1)).card - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 3 := ⟨r - 3, by omega⟩
  rw [show n + 3 - 1 = n + 2 by omega, squareResolvingSet_def (n + 3)]; dsimp only
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_image_cons _ _ (by decide) _ _, disjoint_image_cons _ _ (by decide) _ _⟩,
        disjoint_image_cons _ _ (by decide) _ _⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨disjoint_image_cons _ _ (by decide) _ _, disjoint_image_cons _ _ (by decide) _ _⟩),
      Finset.card_union_of_disjoint (disjoint_image_cons _ _ (by decide) _ _)]
  have hs0 : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 0) 0 ∈
      squareResolvingSet (n + 2) := by
    rw [snoc_const_same]; exact const_zero_mem_squareResolvingSet (by omega)
  have hs1 : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 1) 1 ∈
      squareResolvingSet (n + 2) := by
    rw [snoc_const_same]; exact const_one_mem_squareResolvingSet (by omega)
  rw [squareResolvingBlock_card_eq 0 1 3 1 (by decide) hs1
      (snoc_const_three_one_mem_squareResolvingSet n), squareResolvingBlock_card_eq 1 0 2 0
      (by decide) hs0 (snoc_const_two_zero_mem_squareResolvingSet n), squareResolvingBlock_card_eq
      2 1 3 1 (by decide) hs1 (snoc_const_three_one_mem_squareResolvingSet n),
    squareResolvingBlock_card_eq 3 0 2 0 (by decide) hs0
      (snoc_const_two_zero_mem_squareResolvingSet n)]; omega
private lemma card_squareResolvingSet_one : (squareResolvingSet 1).card = 2 := by
  rw [squareResolvingSet_one]; exact Finset.card_pair (fun h ↦ absurd (congrFun h 0) (by decide))
private lemma card_squareResolvingSet_two : (squareResolvingSet 2).card = 4 := by
  rw [squareResolvingSet_two]
  have hne : ∀ a b c d : Fin 4, a ≠ c → (![a, b] : Fin 2 → Fin 4) ≠ ![c, d] :=
    fun _ _ _ _ hac heq ↦ hac (congrFun heq 0)
  rw [Finset.card_insert_of_notMem (by simp [hne 0 0 1 1 (by decide), hne 0 0 2 0 (by decide),
        hne 0 0 3 1 (by decide)]), Finset.card_insert_of_notMem (by simp [hne 1 1 2 0 (by decide),
        hne 1 1 3 1 (by decide)]), Finset.card_pair (hne 2 0 3 1 (by decide))]

/-- Witness showing that `|R_r| = 4(|R_{r-1}| - 2)` fails at `r = 2`. -/
theorem card_squareResolvingSet_recurrence_two_ne :
    (squareResolvingSet 2).card ≠ 4 * ((squareResolvingSet 1).card - 2) := by
  rw [card_squareResolvingSet_two, card_squareResolvingSet_one]; decide

/-- Divisibility `3 ∣ 2 + 4 ^ n` for every natural number `n`. -/
theorem three_dvd_two_add_four_pow (n : ℕ) : 3 ∣ 2 + 4 ^ n := by
  induction n with | zero => decide | succ n ih =>
    have hpow : 2 + 4 ^ (n + 1) = (2 + 4 ^ n) + 3 * 4 ^ n := by rw [pow_succ]; omega
    rw [hpow]; exact dvd_add ih (dvd_mul_right 3 (4 ^ n))

/-- Cleared-denominator cardinality identity `3 * |R_r| = 4 * (2 + 4 ^ (r - 2))` for `2 ≤ r`. -/
theorem three_mul_card_squareResolvingSet {r : ℕ} (hr : 2 ≤ r) :
    3 * (squareResolvingSet r).card = 4 * (2 + 4 ^ (r - 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩; rw [Nat.add_sub_cancel]; clear hr
  induction n with | zero => rw [card_squareResolvingSet_two]; norm_num | succ n ih =>
    have hge2 : 2 ≤ (squareResolvingSet (n + 2)).card := by
      have h4pow : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide); omega
    rw [card_squareResolvingSet_recurrence (by omega), show n + 3 - 1 = n + 2 by omega]
    have hsub : 3 * (4 * ((squareResolvingSet (n + 2)).card - 2)) =
        4 * (3 * (squareResolvingSet (n + 2)).card - 6) := by omega
    rw [hsub, ih, pow_succ]; omega

/-- Exact cardinality formula `|R_r| = 4 * (2 + 4 ^ (r - 2)) / 3` for every `2 ≤ r`. -/
theorem card_squareResolvingSet {r : ℕ} (hr : 2 ≤ r) :
    (squareResolvingSet r).card = 4 * (2 + 4 ^ (r - 2)) / 3 := by
  have hmul := three_mul_card_squareResolvingSet hr; omega
end Cardinality

/-! ### 3. Computable Distance, Diameter Bound, and Key Distance Lemmas -/
section Distances
private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite :=
  ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩
private lemma cycleGraph_four_adj_of_ne_of_ne_add_two {a b : Fin 4}
    (hne : a ≠ b) (hopp : b ≠ a + 2) : (cycleGraph 4).Adj a b := by
  revert hne hopp; fin_cases a <;> fin_cases b <;> decide
private lemma cycleGraph_four_adj_add_one (a : Fin 4) : (cycleGraph 4).Adj a (a + 1) := by
  fin_cases a <;> decide
private lemma cycleGraph_four_adj_add_three (a : Fin 4) : (cycleGraph 4).Adj a (a + 3) := by
  fin_cases a <;> decide
private lemma cycleGraph_four_adj_add_one_of_eq_or_add_two {a b : Fin 4}
    (h : b = a ∨ b = a + 2) : (cycleGraph 4).Adj (a + 1) b := by
  revert h; fin_cases a <;> fin_cases b <;> decide
private lemma cycleGraph_four_adj_add_three_of_eq_or_add_two {a b : Fin 4}
    (h : b = a ∨ b = a + 2) : (cycleGraph 4).Adj (a + 3) b := by
  revert h; fin_cases a <;> fin_cases b <;> decide
private lemma cycleGraph_four_opp_add_two {a b : Fin 4} (h : a = b + 2) : b = a + 2 := by
  revert h; fin_cases a <;> fin_cases b <;> decide

/-- Computable distance on `Fin r → Fin 4` matching `(cycleGraph 4).sierpinskiGraph r`. -/
def squareDist : (r : ℕ) → (Fin r → Fin 4) → (Fin r → Fin 4) → ℕ
  | 0, _, _ => 0
  | r + 1, x, y =>
      let a := x 0; let b := y 0; let u := Fin.tail x; let w := Fin.tail y
      if a = b then squareDist r u w else if b = a + 2 then 2 ^ (r + 1) + min
        (squareDist r u (Function.const (Fin r) (a + 1)) +
          squareDist r (Function.const (Fin r) (a + 1)) w)
        (squareDist r u (Function.const (Fin r) (a + 3)) +
          squareDist r (Function.const (Fin r) (a + 3)) w)
      else squareDist r u (Function.const (Fin r) b) + 1 + squareDist r (Function.const (Fin r) a) w
/-- Definitional expansion of `SimpleGraph.squareDist`. -/
theorem squareDist_def (r : ℕ) (x y : Fin r → Fin 4) : squareDist r x y = match r with
    | 0 => 0
    | r + 1 => let a := x 0; let b := y 0; let u := Fin.tail x; let w := Fin.tail y
        if a = b then squareDist r u w else if b = a + 2 then 2 ^ (r + 1) + min
          (squareDist r u (Function.const (Fin r) (a + 1)) +
            squareDist r (Function.const (Fin r) (a + 1)) w)
          (squareDist r u (Function.const (Fin r) (a + 3)) +
            squareDist r (Function.const (Fin r) (a + 3)) w)
        else squareDist r u (Function.const (Fin r) b) + 1 +
          squareDist r (Function.const (Fin r) a) w := by cases r <;> rfl
@[simp] theorem squareDist_zero (x y : Fin 0 → Fin 4) : squareDist 0 x y = 0 := rfl
theorem squareDist_succ (r : ℕ) (x y : Fin (r + 1) → Fin 4) : squareDist (r + 1) x y =
    if x 0 = y 0 then squareDist r (Fin.tail x) (Fin.tail y) else if y 0 = x 0 + 2 then
      2 ^ (r + 1) + min (squareDist r (Fin.tail x) (Function.const (Fin r) (x 0 + 1)) +
        squareDist r (Function.const (Fin r) (x 0 + 1)) (Fin.tail y))
        (squareDist r (Fin.tail x) (Function.const (Fin r) (x 0 + 3)) +
          squareDist r (Function.const (Fin r) (x 0 + 3)) (Fin.tail y))
    else squareDist r (Fin.tail x) (Function.const (Fin r) (y 0)) + 1 +
      squareDist r (Function.const (Fin r) (x 0)) (Fin.tail y) := rfl

/-- `SimpleGraph.squareDist` equals the graph distance of `(cycleGraph 4).sierpinskiGraph r`. -/
theorem squareDist_eq_dist (r : ℕ) (x y : Fin r → Fin 4) :
    squareDist r x y = ((cycleGraph 4).sierpinskiGraph r).dist x y := by
  induction r with
  | zero => simp [Subsingleton.elim x y]
  | succ r ih =>
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [squareDist_succ]; split_ifs with h1 h2
    · conv_rhs => rw [hx, hy, h1]; rw [sierpinskiGraph_succ_dist_cons]
      exact ih (Fin.tail x) (Fin.tail y)
    · conv_rhs => rw [hx, hy, h2]; rw [dist_sierpinskiGraph_cycleGraph_four_cons_add_two]
      simp [ih]
    · have hadj := cycleGraph_four_adj_of_ne_of_ne_add_two h1 h2
      conv_rhs => rw [hx, hy]
      rw [isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj
        (connected_cycleGraph_add_one (n := 3)) hadj]; simp [ih]
private lemma min_dist_const_adj_and_const_le : ∀ (r : ℕ) (u : Fin r → Fin 4),
    (∀ a : Fin 4, min (((cycleGraph 4).sierpinskiGraph r).dist u (Function.const (Fin r) (a + 1)))
      (((cycleGraph 4).sierpinskiGraph r).dist u (Function.const (Fin r) (a + 3))) ≤ 2 ^ r - 1) ∧
    (∀ c : Fin 4,
      ((cycleGraph 4).sierpinskiGraph r).dist u (Function.const (Fin r) c) ≤ 2 ^ (r + 1) - 2)
  | 0, u => by refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩ <;> simp
  | r + 1, u => by
    have ih := min_dist_const_adj_and_const_le r (Fin.tail u)
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
    have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    have hconst_le : ∀ c : Fin 4, ((cycleGraph 4).sierpinskiGraph (r + 1)).dist u
        (Function.const (Fin (r + 1)) c) ≤ 2 ^ (r + 2) - 2 := fun c ↦ by
      rw [hu, ← cons_const_same c r]; by_cases huc : u 0 = c
      · rw [huc, sierpinskiGraph_succ_dist_cons]; have h := ih.2 c
        rw [Nat.pow_succ 2 (r + 1)]; omega
      · by_cases hopp : u 0 = c + 2
        · rw [hopp, SimpleGraph.dist_comm, dist_sierpinskiGraph_cycleGraph_four_cons_add_two,
            isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj
              (cycleGraph_four_adj_add_one c),
            isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj
              (cycleGraph_four_adj_add_three c)]
          have hm : min (((cycleGraph 4).sierpinskiGraph r).dist (Function.const (Fin r) (c + 1))
                (Fin.tail u)) (((cycleGraph 4).sierpinskiGraph r).dist (Function.const (Fin r)
                (c + 3)) (Fin.tail u)) ≤ 2 ^ r - 1 := by
            simpa [SimpleGraph.dist_comm] using ih.1 c
          rw [Nat.pow_succ 2 (r + 1), Nat.pow_succ 2 r]; omega
        · have hadj := cycleGraph_four_adj_of_ne_of_ne_add_two huc
            fun h ↦ hopp (cycleGraph_four_opp_add_two h)
          rw [isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj hconn hadj,
            isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hadj]
          have h := ih.2 c; rw [Nat.pow_succ 2 (r + 1), Nat.pow_succ 2 r]; omega
    refine ⟨fun a ↦ ?_, hconst_le⟩; by_cases h1 : u 0 = a + 1
    · refine (min_le_left _ _).trans ?_; rw [hu, h1, ← cons_const_same (a + 1) r,
        sierpinskiGraph_succ_dist_cons]; have h := ih.2 (a + 1); omega
    · by_cases h3 : u 0 = a + 3
      · refine (min_le_right _ _).trans ?_; rw [hu, h3, ← cons_const_same (a + 3) r,
          sierpinskiGraph_succ_dist_cons]; have h := ih.2 (a + 3); omega
      · have hadj1 : (cycleGraph 4).Adj (u 0) (a + 1) := by
          generalize hu0 : u 0 = d at h1 h3; revert h1 h3; fin_cases a <;> fin_cases d <;> decide
        have hadj3 : (cycleGraph 4).Adj (u 0) (a + 3) := by
          generalize hu0 : u 0 = d at h1 h3; revert h1 h3; fin_cases a <;> fin_cases d <;> decide
        rw [hu, ← cons_const_same (a + 1) r, ← cons_const_same (a + 3) r,
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj hconn hadj1,
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj hconn hadj3,
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hadj1,
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hadj3]
        have hm := ih.1 a; rw [Nat.pow_succ 2 r]; omega

/-- Eccentricity bound to every constant corner: `dist x (const c) ≤ 2 ^ (r + 1) - 2`. -/
theorem dist_sierpinskiGraph_cycleGraph_four_const_le (r : ℕ) (x : Fin r → Fin 4) (c : Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).dist x (Function.const (Fin r) c) ≤ 2 ^ (r + 1) - 2 :=
  (min_dist_const_adj_and_const_le r x).2 c
private lemma min_dist_const_adj_le (r : ℕ) (u : Fin r → Fin 4) (a : Fin 4) :
    min (((cycleGraph 4).sierpinskiGraph r).dist u (Function.const (Fin r) (a + 1)))
      (((cycleGraph 4).sierpinskiGraph r).dist u (Function.const (Fin r) (a + 3))) ≤ 2 ^ r - 1 :=
  (min_dist_const_adj_and_const_le r u).1 a
private lemma dist_const_snoc_aux :
    ∀ (n : ℕ) (a b c : Fin 4), (cycleGraph 4).Adj c a → (cycleGraph 4).Adj c b →
      ((cycleGraph 4).sierpinskiGraph (n + 1)).dist (Function.const (Fin (n + 1)) c)
        (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) a) b) = 2 ^ (n + 1) - 1
  | 0, a, b, c, _, hcb => by
    have h0 : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 0) a) b =
        Function.const (Fin 1) b := by ext i; fin_cases i; rfl
    rw [h0, isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hcb]
  | n + 1, a, b, c, hca, hcb => by
    have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
    rw [← cons_const_same c (n + 1), ← cons_snoc_const a b n,
      isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj
        (connected_cycleGraph_add_one (n := 3)) hca,
      isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hca,
      dist_const_snoc_aux n a b c hca hcb, Nat.pow_succ 2 (n + 1)]; omega

/-- Exact distance from `const c` to any of the four corners `0^{n+1}`, `1^{n+1}`, `2^n 0`,
`3^n 1` in an adjacent block (`(cycleGraph 4).Adj c (w 0)`). -/
theorem dist_const_snoc_corner (n : ℕ) (c : Fin 4) (w : Fin (n + 1) → Fin 4)
    (hw : w = Function.const (Fin (n + 1)) 0 ∨ w = Function.const (Fin (n + 1)) 1 ∨
      w = Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) 2) 0 ∨
      w = Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) 3) 1)
    (hadj : (cycleGraph 4).Adj c (w 0)) :
    ((cycleGraph 4).sierpinskiGraph (n + 1)).dist (Function.const (Fin (n + 1)) c) w =
      2 ^ (n + 1) - 1 := by
  have hsnoc : ∀ a b : Fin 4, (cycleGraph 4).Adj c
      ((Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) a) b) 0) →
      (c.val % 2 ≠ a.val % 2 → (cycleGraph 4).Adj c b) →
      ((cycleGraph 4).sierpinskiGraph (n + 1)).dist (Function.const (Fin (n + 1)) c)
        (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) a) b) = 2 ^ (n + 1) - 1 := by
    intro a b ha hpar; cases n with
    | zero =>
      have h0 : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 0) a) b =
          Function.const (Fin 1) b := by ext i; fin_cases i; rfl
      rw [h0] at ha ⊢; exact isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj ha
    | succ m =>
      have hw0 : (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 1)) a) b) 0 = a := by
        change Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 1)) a) b
          (0 : Fin (m + 1)).castSucc = a; simp
      rw [hw0] at ha; exact dist_const_snoc_aux (m + 1) a b c ha
        (hpar (by revert ha; fin_cases c <;> fin_cases a <;> decide))
  rcases hw with rfl | rfl | rfl | rfl <;>
    try exact isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hadj
  · exact hsnoc 2 0 hadj (fun hp ↦ by revert hp; fin_cases c <;> decide)
  · exact hsnoc 3 1 hadj (fun hp ↦ by revert hp; fin_cases c <;> decide)

/-- Eccentricity bound to corner-type words `Fin.snoc (const a) b` with `b = a ∨ b = a + 2`. -/
theorem dist_sierpinskiGraph_cycleGraph_four_corner_le :
    ∀ (n : ℕ) (x : Fin (n + 1) → Fin 4) {a b : Fin 4}, b = a ∨ b = a + 2 →
      ((cycleGraph 4).sierpinskiGraph (n + 1)).dist x
          (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin n) a) b) ≤ 2 ^ (n + 2) - 2
  | 0, x, a, b, _ => by
    have hb : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 0) a) b =
        Function.const (Fin 1) b := by ext i; fin_cases i; rfl
    rw [hb]; exact dist_sierpinskiGraph_cycleGraph_four_const_le 1 x b
  | n + 1, x, a, b, hab => by
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
    have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
    rw [hx, ← cons_snoc_const a b n]; by_cases hxa : x 0 = a
    · rw [hxa, sierpinskiGraph_succ_dist_cons]
      have h := dist_sierpinskiGraph_cycleGraph_four_corner_le n (Fin.tail x) hab
      rw [Nat.pow_succ 2 (n + 2)]; omega
    · by_cases hopp : x 0 = a + 2
      · rw [hopp, SimpleGraph.dist_comm, dist_sierpinskiGraph_cycleGraph_four_cons_add_two]
        have hd1 := dist_const_snoc_aux n a b (a + 1) (cycleGraph_four_adj_add_one a).symm
          (cycleGraph_four_adj_add_one_of_eq_or_add_two hab)
        have hd3 := dist_const_snoc_aux n a b (a + 3) (cycleGraph_four_adj_add_three a).symm
          (cycleGraph_four_adj_add_three_of_eq_or_add_two hab)
        rw [SimpleGraph.dist_comm] at hd1 hd3; rw [hd1, hd3]
        have hm : min (((cycleGraph 4).sierpinskiGraph (n + 1)).dist (Function.const (Fin (n + 1))
            (a + 1)) (Fin.tail x)) (((cycleGraph 4).sierpinskiGraph (n + 1)).dist
            (Function.const (Fin (n + 1)) (a + 3)) (Fin.tail x)) ≤ 2 ^ (n + 1) - 1 := by
          simpa [SimpleGraph.dist_comm] using min_dist_const_adj_le (n + 1) (Fin.tail x) a
        rw [Nat.pow_succ 2 (n + 2), Nat.pow_succ 2 (n + 1)]; omega
      · have hadj := cycleGraph_four_adj_of_ne_of_ne_add_two hxa
          fun h ↦ hopp (cycleGraph_four_opp_add_two h)
        have hxb : (cycleGraph 4).Adj (x 0) b := by
          rcases hab with rfl | rfl
          · exact hadj
          · generalize hx0 : x 0 = d at hxa hopp; revert hxa hopp
            fin_cases a <;> fin_cases d <;> decide
        rw [isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj hconn hadj,
          dist_const_snoc_aux n a b (x 0) hadj hxb]
        have h := dist_sierpinskiGraph_cycleGraph_four_const_le (n + 1) (Fin.tail x) a
        rw [Nat.pow_succ 2 (n + 2), Nat.pow_succ 2 (n + 1)]; omega
private lemma sum_dist_const_adj_le : ∀ (n : ℕ) (u : Fin (n + 1) → Fin 4) (a : Fin 4),
    ((cycleGraph 4).sierpinskiGraph (n + 1)).dist u (Function.const (Fin (n + 1)) (a + 1)) +
      ((cycleGraph 4).sierpinskiGraph (n + 1)).dist u (Function.const (Fin (n + 1)) (a + 3)) ≤
        3 * 2 ^ (n + 1) - 4
  | 0, u, a => by
    rw [← squareDist_eq_dist, ← squareDist_eq_dist]
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    rw [hu]; generalize hu0 : u 0 = d; fin_cases a <;> fin_cases d <;> decide
  | n + 1, u, a => by
    have ih := sum_dist_const_adj_le n (Fin.tail u) a
    have hpow : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
    have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
    have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    have hbr : ∀ c c' : Fin 4, u 0 = c → ((cycleGraph 4).sierpinskiGraph (n + 2)).dist u
        (Function.const (Fin (n + 2)) c) + ((cycleGraph 4).sierpinskiGraph (n + 2)).dist u
        (Function.const (Fin (n + 2)) c') ≤ 3 * 2 ^ (n + 2) - 4 := fun c c' huc ↦ by
      have h1 : ((cycleGraph 4).sierpinskiGraph (n + 2)).dist u (Function.const (Fin (n + 2)) c) ≤
          2 ^ (n + 2) - 2 := by
        rw [hu, huc, ← cons_const_same c (n + 1), sierpinskiGraph_succ_dist_cons]
        exact dist_sierpinskiGraph_cycleGraph_four_const_le (n + 1) (Fin.tail u) c
      have h2 := dist_sierpinskiGraph_cycleGraph_four_const_le (n + 2) u c'
      rw [Nat.pow_succ 2 (n + 2)] at h2; rw [Nat.pow_succ 2 (n + 1)] at h1 h2 ⊢; omega
    by_cases h1 : u 0 = a + 1
    · exact hbr (a + 1) (a + 3) h1
    · by_cases h3 : u 0 = a + 3
      · rw [add_comm]; exact hbr (a + 3) (a + 1) h3
      · have hadj1 : (cycleGraph 4).Adj (u 0) (a + 1) := by
          generalize hu0 : u 0 = d at h1 h3; revert h1 h3; fin_cases a <;> fin_cases d <;> decide
        have hadj3 : (cycleGraph 4).Adj (u 0) (a + 3) := by
          generalize hu0 : u 0 = d at h1 h3; revert h1 h3; fin_cases a <;> fin_cases d <;> decide
        rw [hu, ← cons_const_same (a + 1) (n + 1), ← cons_const_same (a + 3) (n + 1),
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj hconn hadj1,
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj hconn hadj3,
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hadj1,
          isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj hadj3,
          Nat.pow_succ 2 (n + 1)]; omega
private lemma dist_sierpinskiGraph_cycleGraph_four_le_step {n D : ℕ}
    (hD_le : D ≤ 5 * 2 ^ (n + 1) - 4) (hsame : ∀ u w : Fin (n + 1) → Fin 4,
      ((cycleGraph 4).sierpinskiGraph (n + 1)).dist u w ≤ D) (x y : Fin (n + 2) → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph (n + 2)).dist x y ≤ 5 * 2 ^ (n + 1) - 4 := by
  have hpow : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
  have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
  have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
  by_cases h1 : x 0 = y 0
  · rw [hx, hy, h1, sierpinskiGraph_succ_dist_cons]; exact (hsame _ _).trans hD_le
  · by_cases hopp : y 0 = x 0 + 2
    · rw [hx, hy, hopp, dist_sierpinskiGraph_cycleGraph_four_cons_add_two]
      have hu := sum_dist_const_adj_le n (Fin.tail x) (x 0)
      have hw := sum_dist_const_adj_le n (Fin.tail y) (x 0)
      rw [SimpleGraph.dist_comm (u := Function.const (Fin (n + 1)) (x 0 + 1)) (v := Fin.tail y),
        SimpleGraph.dist_comm (u := Function.const (Fin (n + 1)) (x 0 + 3)) (v := Fin.tail y)]
      omega
    · have hadj := cycleGraph_four_adj_of_ne_of_ne_add_two h1 hopp
      rw [hx, hy, isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj
        (connected_cycleGraph_add_one (n := 3)) hadj]
      have hux := dist_sierpinskiGraph_cycleGraph_four_const_le (n + 1) (Fin.tail x) (y 0)
      have hwy := dist_sierpinskiGraph_cycleGraph_four_const_le (n + 1) (Fin.tail y) (x 0)
      rw [SimpleGraph.dist_comm (u := Function.const (Fin (n + 1)) (x 0)) (v := Fin.tail y)]
      rw [Nat.pow_succ 2 (n + 1)] at hux hwy; omega

/-- Global diameter bound for `(cycleGraph 4).sierpinskiGraph r` when `2 ≤ r`:
`dist x y ≤ 5 * 2 ^ (r - 1) - 4`. -/
theorem dist_sierpinskiGraph_cycleGraph_four_le {r : ℕ} (hr : 2 ≤ r) (x y : Fin r → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph r).dist x y ≤ 5 * 2 ^ (r - 1) - 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]; clear hr
  induction n with
  | zero =>
    refine dist_sierpinskiGraph_cycleGraph_four_le_step (D := 2) (by decide) (fun u w ↦ ?_) x y
    have hw : w = Function.const (Fin 1) (w 0) := by ext i; fin_cases i; rfl
    rw [hw]; exact dist_sierpinskiGraph_cycleGraph_four_const_le 1 u (w 0)
  | succ n ih =>
    have hpow : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
    exact dist_sierpinskiGraph_cycleGraph_four_le_step (D := 5 * 2 ^ (n + 1) - 4)
      (by rw [Nat.pow_succ 2 (n + 1)]; omega) ih x y

/-- Witness showing `2 ^ (r + 1) - 2` fails as a global diameter bound at `r = 3`. -/
theorem dist_sierpinskiGraph_cycleGraph_four_three_counterexample :
    ((cycleGraph 4).sierpinskiGraph 3).dist ![0, 1, 3] ![2, 3, 1] = 16 := by
  rw [← squareDist_eq_dist]; decide

/-- Distance between `Fin.snoc (const a) (a + 2)` and `const a` in $S_{C_4}^{n+1}$ is `2`. -/
theorem dist_snoc_add_two_const (n : ℕ) (a : Fin 4) :
    ((cycleGraph 4).sierpinskiGraph (n + 1)).dist (Fin.snoc (α := fun _ ↦ Fin 4)
      (Function.const (Fin n) a) (a + 2)) (Function.const (Fin (n + 1)) a) = 2 := by
  induction n with
  | zero =>
    rw [← squareDist_eq_dist]
    have h1 : Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 0) a) (a + 2) = ![a + 2] := by
      ext i; fin_cases i; rfl
    have h2 : Function.const (Fin 1) a = ![a] := by ext i; fin_cases i; rfl
    rw [h1, h2]; fin_cases a <;> decide
  | succ n ih =>
    rw [← cons_snoc_const, ← cons_const_same a (n + 1), sierpinskiGraph_succ_dist_cons, ih]

/-- Abstract block-separation lemma for `Fin.cons (a + 2) x'`. -/
theorem dist_block_opposite_lt_of_head_ne {k : ℕ} (hk : 1 ≤ k) (a : Fin 4) (x' : Fin k → Fin 4)
    (h1 : ((cycleGraph 4).sierpinskiGraph k).dist (Function.const (Fin k) (a + 1)) x' = 2 ^ k - 1)
    (h3 : ((cycleGraph 4).sierpinskiGraph k).dist (Function.const (Fin k) (a + 3)) x' = 2 ^ k - 1)
    (hmax : ∀ y : Fin k → Fin 4, ((cycleGraph 4).sierpinskiGraph k).dist y x' ≤ 2 ^ (k + 1) - 2)
    {u v : Fin (k + 1) → Fin 4} (hu : u 0 = a) (hv : v 0 ≠ a) :
    ((cycleGraph 4).sierpinskiGraph (k + 1)).dist v (Fin.cons (a + 2) x') ≤ 3 * 2 ^ k - 2 ∧
      3 * 2 ^ k - 1 ≤ ((cycleGraph 4).sierpinskiGraph (k + 1)).dist u (Fin.cons (a + 2) x') ∧
      ((cycleGraph 4).sierpinskiGraph (k + 1)).dist v (Fin.cons (a + 2) x') <
        ((cycleGraph 4).sierpinskiGraph (k + 1)).dist u (Fin.cons (a + 2) x') := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have hle_v : ((cycleGraph 4).sierpinskiGraph (k + 1)).dist v (Fin.cons (a + 2) x') ≤
      3 * 2 ^ k - 2 := by
    conv_lhs => rw [(Fin.cons_self_tail v).symm]
    by_cases hv2 : v 0 = a + 2
    · rw [hv2, sierpinskiGraph_succ_dist_cons]; have hm := hmax (Fin.tail v)
      rw [Nat.pow_succ 2 k] at hm; omega
    · have hadj := cycleGraph_four_adj_of_ne_of_ne_add_two hv2 fun h ↦ hv (add_right_cancel h).symm
      rw [isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_adj
        (connected_cycleGraph_add_one (n := 3)) hadj]
      have htail := dist_sierpinskiGraph_cycleGraph_four_const_le k (Fin.tail v) (a + 2)
      have hv13 : v 0 = a + 1 ∨ v 0 = a + 3 := by
        generalize hv0 : v 0 = d at hv hv2; revert hv hv2; fin_cases a <;> fin_cases d <;> decide
      have hdv : ((cycleGraph 4).sierpinskiGraph k).dist (Function.const (Fin k) (v 0)) x' =
          2 ^ k - 1 := by rcases hv13 with heq | heq <;> rw [heq] <;> assumption
      rw [hdv]; rw [Nat.pow_succ 2 k] at htail; omega
  have hge_u : 3 * 2 ^ k - 1 ≤
      ((cycleGraph 4).sierpinskiGraph (k + 1)).dist u (Fin.cons (a + 2) x') := by
    have hu_eq : u = Fin.cons a (Fin.tail u) := by rw [← hu, Fin.cons_self_tail]
    rw [hu_eq, dist_sierpinskiGraph_cycleGraph_four_cons_add_two, h1, h3, Nat.pow_succ 2 k]; omega
  exact ⟨hle_v, hge_u, by omega⟩
private lemma snoc_const_head_zero {a b : Fin 4} :
    (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 0) a) b) 0 = b := Fin.snoc_last _ _
private lemma snoc_const_head_succ {n : ℕ} {a b : Fin 4} :
    (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) a) b) 0 = a := by
  change Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) a) b
    (0 : Fin (n + 1)).castSucc = a; simp
private lemma const_head_succ {n : ℕ} {a : Fin 4} : (Function.const (Fin (n + 1)) a) 0 = a := rfl
private lemma dist_corner_sep_aux (m : ℕ) (a : Fin 4) (x' : Fin (m + 1) → Fin 4)
    (hx' : x' = Function.const (Fin (m + 1)) 0 ∨ x' = Function.const (Fin (m + 1)) 1 ∨
      x' = Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin m) 2) 0 ∨
      x' = Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin m) 3) 1)
    (hadj1 : (cycleGraph 4).Adj (a + 1) (x' 0)) (hadj3 : (cycleGraph 4).Adj (a + 3) (x' 0))
    (hmax : ∀ y : Fin (m + 1) → Fin 4,
      ((cycleGraph 4).sierpinskiGraph (m + 1)).dist y x' ≤ 2 ^ (m + 2) - 2)
    {u v : Fin (m + 2) → Fin 4} (hu : u 0 = a) (hv : v 0 ≠ a) :
    ((cycleGraph 4).sierpinskiGraph (m + 2)).dist v (Fin.cons (a + 2) x') ≤
        3 * 2 ^ (m + 1) - 2 ∧
      3 * 2 ^ (m + 1) - 1 ≤
        ((cycleGraph 4).sierpinskiGraph (m + 2)).dist u (Fin.cons (a + 2) x') ∧
      ((cycleGraph 4).sierpinskiGraph (m + 2)).dist v (Fin.cons (a + 2) x') <
        ((cycleGraph 4).sierpinskiGraph (m + 2)).dist u (Fin.cons (a + 2) x') :=
  dist_block_opposite_lt_of_head_ne (Nat.succ_pos m) a x'
    (dist_const_snoc_corner m (a + 1) x' hx' hadj1)
    (dist_const_snoc_corner m (a + 3) x' hx' hadj3) hmax hu hv
private lemma fin4_cases_eq (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
private lemma adj_snoc_const_head (m : ℕ) {p a b : Fin 4}
    (h0 : (cycleGraph 4).Adj p b) (hs : (cycleGraph 4).Adj p a) :
    (cycleGraph 4).Adj p (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin m) a) b 0) := by
  cases m with
  | zero => rw [snoc_const_head_zero]; exact h0
  | succ _ => rw [snoc_const_head_succ]; exact hs

/-- Block-separation lemma for the extreme-corner witnesses `{2^k 0, 3^k 1, 0^{k+1}, 1^{k+1}}`. -/
theorem dist_corner_block_sep {k : ℕ} (hk : 1 ≤ k) {u v : Fin (k + 1) → Fin 4} (huv : u 0 ≠ v 0) :
    let x : Fin (k + 1) → Fin 4 :=
      if u 0 = 0 then Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin k) 2) 0
      else if u 0 = 1 then Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin k) 3) 1
      else if u 0 = 2 then Function.const (Fin (k + 1)) 0 else Function.const (Fin (k + 1)) 1
    ((cycleGraph 4).sierpinskiGraph (k + 1)).dist v x ≤ 3 * 2 ^ k - 2 ∧
      3 * 2 ^ k - 1 ≤ ((cycleGraph 4).sierpinskiGraph (k + 1)).dist u x ∧
      ((cycleGraph 4).sierpinskiGraph (k + 1)).dist v x <
        ((cycleGraph 4).sierpinskiGraph (k + 1)).dist u x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; dsimp only
  have h10 : (1 : Fin 4) ≠ 0 := (by decide); have h20 : (2 : Fin 4) ≠ 0 := (by decide)
  have h21 : (2 : Fin 4) ≠ 1 := (by decide); have h30 : (3 : Fin 4) ≠ 0 := (by decide)
  have h31 : (3 : Fin 4) ≠ 1 := (by decide); have h32 : (3 : Fin 4) ≠ 2 := (by decide)
  rcases fin4_cases_eq (u 0) with hu0 | hu0 | hu0 | hu0
  · simp only [hu0, ite_true]; rw [← cons_snoc_const 2 0 m]
    exact dist_corner_sep_aux m 0 _ (Or.inr (Or.inr (Or.inl rfl)))
      (adj_snoc_const_head m (by decide) (by decide))
      (adj_snoc_const_head m (by decide) (by decide))
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_corner_le m y (Or.inr rfl)) hu0 (hu0 ▸ huv).symm
  · simp only [hu0, ite_true, ite_false, h10]; rw [← cons_snoc_const 3 1 m]
    exact dist_corner_sep_aux m 1 _ (Or.inr (Or.inr (Or.inr rfl)))
      (adj_snoc_const_head m (by decide) (by decide))
      (adj_snoc_const_head m (by decide) (by decide))
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_corner_le m y (Or.inr rfl)) hu0 (hu0 ▸ huv).symm
  · simp only [hu0, ite_true, ite_false, h20, h21]; rw [← cons_const_same 0 (m + 1)]
    exact dist_corner_sep_aux m 2 _ (Or.inl rfl)
      (by rw [const_head_succ]; decide) (by rw [const_head_succ]; decide)
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_const_le (m + 1) y 0) hu0 (hu0 ▸ huv).symm
  · simp only [hu0, ite_false, h30, h31, h32]; rw [← cons_const_same 1 (m + 1)]
    exact dist_corner_sep_aux m 3 _ (Or.inr (Or.inl rfl))
      (by rw [const_head_succ]; decide) (by rw [const_head_succ]; decide)
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_const_le (m + 1) y 1) hu0 (hu0 ▸ huv).symm

/-- Block-separation lemma for the core witnesses `{2 0^{m+1}, 3 1^{m+1}, 0 2^m 0, 1 3^m 1}`. -/
theorem dist_core_block_sep (m : ℕ) {u v : Fin (m + 2) → Fin 4} (huv : u 0 ≠ v 0) :
    let x : Fin (m + 2) → Fin 4 :=
      if u 0 = 0 then Fin.cons 2 (Function.const (Fin (m + 1)) 0)
      else if u 0 = 1 then Fin.cons 3 (Function.const (Fin (m + 1)) 1)
      else if u 0 = 2 then Fin.cons 0 (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin m) 2) 0)
      else Fin.cons 1 (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin m) 3) 1)
    ((cycleGraph 4).sierpinskiGraph (m + 2)).dist v x ≤ 3 * 2 ^ (m + 1) - 2 ∧
      3 * 2 ^ (m + 1) - 1 ≤ ((cycleGraph 4).sierpinskiGraph (m + 2)).dist u x ∧
      ((cycleGraph 4).sierpinskiGraph (m + 2)).dist v x <
        ((cycleGraph 4).sierpinskiGraph (m + 2)).dist u x := by
  dsimp only; have h10 : (1 : Fin 4) ≠ 0 := (by decide); have h20 : (2 : Fin 4) ≠ 0 := (by decide)
  have h21 : (2 : Fin 4) ≠ 1 := (by decide); have h30 : (3 : Fin 4) ≠ 0 := (by decide)
  have h31 : (3 : Fin 4) ≠ 1 := (by decide); have h32 : (3 : Fin 4) ≠ 2 := (by decide)
  rcases fin4_cases_eq (u 0) with hu0 | hu0 | hu0 | hu0
  · simp only [hu0, ite_true]; exact dist_corner_sep_aux m 0 _ (Or.inl rfl)
      (by rw [const_head_succ]; decide) (by rw [const_head_succ]; decide)
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_const_le (m + 1) y 0) hu0 (hu0 ▸ huv).symm
  · simp only [hu0, ite_true, ite_false, h10]; exact dist_corner_sep_aux m 1 _ (Or.inr (Or.inl rfl))
      (by rw [const_head_succ]; decide) (by rw [const_head_succ]; decide)
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_const_le (m + 1) y 1) hu0 (hu0 ▸ huv).symm
  · simp only [hu0, ite_true, ite_false, h20, h21]
    exact dist_corner_sep_aux m 2 _ (Or.inr (Or.inr (Or.inl rfl)))
      (adj_snoc_const_head m (by decide) (by decide))
      (adj_snoc_const_head m (by decide) (by decide))
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_corner_le m y (Or.inr rfl)) hu0 (hu0 ▸ huv).symm
  · simp only [hu0, ite_false, h30, h31, h32]
    exact dist_corner_sep_aux m 3 _ (Or.inr (Or.inr (Or.inr rfl)))
      (adj_snoc_const_head m (by decide) (by decide))
      (adj_snoc_const_head m (by decide) (by decide))
      (fun y ↦ dist_sierpinskiGraph_cycleGraph_four_corner_le m y (Or.inr rfl)) hu0 (hu0 ▸ huv).symm

/-- Opposite-block twin-separation lemma for `k = m + 2 ≥ 2`: `Fin.cons (a + 2) w` separates
`Fin.cons a (const c)` from `Fin.cons a (snoc (const c) (c + 2))` by `+2`. -/
theorem dist_cons_const_add_two_eq_of_opposite (m : ℕ) (a c : Fin 4)
    (hc : c = a + 1 ∨ c = a + 3) (w : Fin (m + 2) → Fin 4)
    (hw1 : ((cycleGraph 4).sierpinskiGraph (m + 2)).dist (Function.const (Fin (m + 2)) (a + 1)) w =
      2 ^ (m + 2) - 1)
    (hw3 : ((cycleGraph 4).sierpinskiGraph (m + 2)).dist (Function.const (Fin (m + 2)) (a + 3)) w =
      2 ^ (m + 2) - 1) :
    ((cycleGraph 4).sierpinskiGraph (m + 3)).dist
        (Fin.cons a (Function.const (Fin (m + 2)) c)) (Fin.cons (a + 2) w) + 2 =
      ((cycleGraph 4).sierpinskiGraph (m + 3)).dist
        (Fin.cons a (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 1)) c) (c + 2)))
        (Fin.cons (a + 2) w) := by
  let G := (cycleGraph 4).sierpinskiGraph (m + 2); let K : Fin 4 → _ := Function.const (Fin (m + 2))
  let Kc := K c; let Kc' := K (c + 2)
  let Tc : Fin (m + 2) → Fin 4 := Fin.snoc (Function.const (Fin (m + 1)) c) (c + 2)
  have hwc : G.dist Kc w = 2 ^ (m + 2) - 1 := by rcases hc with rfl | rfl <;> assumption
  have hwc' : G.dist Kc' w = 2 ^ (m + 2) - 1 := by
    rcases hc with rfl | rfl
    · simpa [Kc', show a + 1 + 2 = a + 3 by fin_cases a <;> rfl] using hw3
    · simpa [Kc', show a + 3 + 2 = a + 1 by fin_cases a <;> rfl] using hw1
  have hcc' : G.dist Kc Kc' = 2 ^ (m + 3) - 2 := by
    have hn : (cycleGraph 4).neighborSet c = {c + 1, c + 3} := by
      rw [cycleGraph_neighborSet]; ext v; fin_cases c <;> fin_cases v <;> decide
    exact isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_common_neighbors
      (by fin_cases c <;> decide) ⟨c + 1, by simp [hn]⟩ (by intro v hv; rcases (hn ▸ hv :
        v ∈ ({c + 1, c + 3} : Set _)) with rfl | rfl <;> fin_cases c <;> decide)
  have hTcKc : G.dist Tc Kc = 2 := dist_snoc_add_two_const (m + 1) c
  have htri : G.dist Kc Kc' ≤ G.dist Tc Kc + G.dist Tc Kc' := by
    rw [SimpleGraph.dist_comm (u := Tc)]
    exact ((connected_cycleGraph_add_one (n := 3)).sierpinskiGraph (m + 2)).dist_triangle
  have hpow2 : 8 ≤ 2 ^ (m + 3) :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hTcKc' : 2 ≤ G.dist Tc Kc' := by omega
  have hmin : ∀ A : Fin (m + 2) → Fin 4, min (G.dist A (K (a + 1)) + G.dist (K (a + 1)) w)
        (G.dist A (K (a + 3)) + G.dist (K (a + 3)) w) =
      min (G.dist A Kc + G.dist Kc w) (G.dist A Kc' + G.dist Kc' w) := fun A ↦ by
    rcases hc with rfl | rfl
    · simp [Kc, Kc', K, show a + 1 + 2 = a + 3 by fin_cases a <;> rfl]
    · simp [Kc, Kc', K, show a + 3 + 2 = a + 1 by fin_cases a <;> rfl, min_comm]
  rw [dist_sierpinskiGraph_cycleGraph_four_cons_add_two,
    dist_sierpinskiGraph_cycleGraph_four_cons_add_two]
  change 2 ^ (m + 3) + min (G.dist Kc (K (a + 1)) + G.dist (K (a + 1)) w)
      (G.dist Kc (K (a + 3)) + G.dist (K (a + 3)) w) + 2 = 2 ^ (m + 3) + min
    (G.dist Tc (K (a + 1)) + G.dist (K (a + 1)) w) (G.dist Tc (K (a + 3)) + G.dist (K (a + 3)) w)
  rw [hmin Kc, hmin Tc, SimpleGraph.dist_self, zero_add, hwc, hwc', hcc', hTcKc]; omega
/-- Erratum counterexample refuting `d(0 1^{k-1} 1, x) + 2 = d(0 1^{k-1} 3, x)` for all
`x ∈ V_2(S_{C_4}^{k+1})` at `x = 2 3^k` (`k = m + 2 ≥ 2`). -/
theorem dist_sierpinskiGraph_cycleGraph_four_cons_all_three_eq (m : ℕ) :
    ((cycleGraph 4).sierpinskiGraph (m + 3)).dist (Fin.cons 0 (Function.const (Fin (m + 2)) 1))
        (Fin.cons 2 (Function.const (Fin (m + 2)) 3)) =
      ((cycleGraph 4).sierpinskiGraph (m + 3)).dist
        (Fin.cons 0 (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 1)) 1) 3))
        (Fin.cons 2 (Function.const (Fin (m + 2)) 3)) := by
  let G := (cycleGraph 4).sierpinskiGraph (m + 2); let G1 := (cycleGraph 4).sierpinskiGraph (m + 1)
  let K1 : Fin (m + 2) → Fin 4 := Function.const _ 1
  let K3 : Fin (m + 2) → Fin 4 := Function.const _ 3
  let T1 : Fin (m + 2) → Fin 4 := Fin.snoc (Function.const (Fin (m + 1)) 1) 3
  have h13 : G.dist K1 K3 = 2 ^ (m + 3) - 2 := by
    have hn : (cycleGraph 4).neighborSet (1 : Fin 4) = {2, 0} := by
      rw [cycleGraph_neighborSet]; ext v; fin_cases v <;> decide
    exact isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_common_neighbors (by decide)
      ⟨2, by simp [hn]⟩ (by intro v hv; fin_cases v <;> revert hv <;> decide)
  have hT1K1 : G.dist T1 K1 = 2 := dist_snoc_add_two_const (m + 1) 1
  have hT1K3 : G.dist T1 K3 = 2 ^ (m + 3) - 2 := by
    let T1' := Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin m) 1) 3
    let K1' : Fin 4 → _ := Function.const (Fin (m + 1))
    have hd : G.dist T1 K3 = 2 ^ (m + 2) + min (G1.dist T1' (K1' 2) + G1.dist (K1' 2) (K1' 3))
        (G1.dist T1' (K1' 0) + G1.dist (K1' 0) (K1' 3)) := by
      change ((cycleGraph 4).sierpinskiGraph ((m + 1) + 1)).dist T1 K3 = _
      rw [show T1 = Fin.cons (1 : Fin 4) T1' from (cons_snoc_const (1 : Fin 4) 3 m).symm,
        show K3 = Fin.cons (1 + 2 : Fin 4) (K1' 3) from by
          simpa using (cons_const_same (3 : Fin 4) (m + 1)).symm,
        dist_sierpinskiGraph_cycleGraph_four_cons_add_two]; rfl
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
    rw [hd, isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj (by decide :
        (cycleGraph 4).Adj 2 3), isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj
        (by decide : (cycleGraph 4).Adj 0 3),
      SimpleGraph.dist_comm (u := T1') (v := K1' 2), dist_const_snoc_aux m 1 3 2 (by decide)
        (by decide), SimpleGraph.dist_comm (u := T1') (v := K1' 0), dist_const_snoc_aux m 1 3 0
        (by decide) (by decide), Nat.pow_succ 2 (m + 2), Nat.pow_succ 2 (m + 1)]; omega
  rw [show (2 : Fin 4) = 0 + 2 by rfl, dist_sierpinskiGraph_cycleGraph_four_cons_add_two,
    dist_sierpinskiGraph_cycleGraph_four_cons_add_two]
  change 2 ^ (m + 3) + min (G.dist K1 K1 + G.dist K1 K3) (G.dist K1 K3 + G.dist K3 K3) =
    2 ^ (m + 3) + min (G.dist T1 K1 + G.dist K1 K3) (G.dist T1 K3 + G.dist K3 K3)
  rw [SimpleGraph.dist_self, SimpleGraph.dist_self, zero_add, add_zero, h13, hT1K1, hT1K3]
  have hpow : 4 ≤ 2 ^ (m + 3) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  omega
/-- Concrete `k = 3` (`r = 4`) counterexample witness `![2, 3, 3, 3]` for the line-285 erratum. -/
theorem dist_sierpinskiGraph_cycleGraph_four_four_witness_eq :
    ((cycleGraph 4).sierpinskiGraph 4).dist ![0, 1, 1, 1] ![2, 3, 3, 3] =
      ((cycleGraph 4).sierpinskiGraph 4).dist ![0, 1, 1, 3] ![2, 3, 3, 3] := by
  have h1 : (![0, 1, 1, 1] : Fin 4 → Fin 4) = Fin.cons 0 (Function.const (Fin 3) 1) := by
    ext i; fin_cases i <;> rfl
  have h2 : (![2, 3, 3, 3] : Fin 4 → Fin 4) = Fin.cons 2 (Function.const (Fin 3) 3) := by
    ext i; fin_cases i <;> rfl
  have h3 : (![0, 1, 1, 3] : Fin 4 → Fin 4) = Fin.cons 0 (Fin.snoc (α := fun _ ↦ Fin 4)
      (Function.const (Fin 2) 1) 3) := by ext i; fin_cases i <;> rfl
  rw [h1, h2, h3]; exact dist_sierpinskiGraph_cycleGraph_four_cons_all_three_eq 1
end Distances
/-! ### 4. Symmetry, Core Resolving Sets, and Inductive Metric Generator Proof -/
section MetricGeneratorProof

/-- The involutive permutation of `Fin 4` swapping `0 ↔ 1` and `2 ↔ 3`. -/
def flipFin4 : Fin 4 ≃ Fin 4 where
  toFun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  invFun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl
/-- Definitional characterization of `SimpleGraph.flipFin4`. -/
theorem flipFin4_def (a : Fin 4) :
    flipFin4 a = match a with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 := by fin_cases a <;> rfl
@[simp] theorem flipFin4_zero : flipFin4 0 = 1 := rfl
@[simp] theorem flipFin4_one : flipFin4 1 = 0 := rfl
@[simp] theorem flipFin4_two : flipFin4 2 = 3 := rfl
@[simp] theorem flipFin4_three : flipFin4 3 = 2 := rfl
@[simp] theorem flipFin4_symm : flipFin4.symm = flipFin4 := by ext a; fin_cases a <;> rfl
@[simp] theorem flipFin4_flipFin4 (a : Fin 4) : flipFin4 (flipFin4 a) = a := by
  fin_cases a <;> rfl
/-- Graph automorphism of `cycleGraph 4` induced by `SimpleGraph.flipFin4`. -/
def flipCycle4Iso : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := flipFin4
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide
/-- Definitional expansion of `SimpleGraph.flipCycle4Iso`. -/
theorem flipCycle4Iso_def (a : Fin 4) : flipCycle4Iso a = flipFin4 a := rfl
@[simp] theorem flipCycle4Iso_apply (a : Fin 4) : flipCycle4Iso a = flipFin4 a := rfl
/-- Graph automorphism of `(cycleGraph 4).sierpinskiGraph r` swapping `0 ↔ 1` and `2 ↔ 3`. -/
def flipSquareIso (r : ℕ) : (cycleGraph 4).sierpinskiGraph r ≃g (cycleGraph 4).sierpinskiGraph r :=
  flipCycle4Iso.sierpinskiGraphCongr r
/-- Definitional expansion of `SimpleGraph.flipSquareIso`. -/
theorem flipSquareIso_def (r : ℕ) : flipSquareIso r = flipCycle4Iso.sierpinskiGraphCongr r := rfl
@[simp] theorem flipSquareIso_apply (r : ℕ) (x : Fin r → Fin 4) (i : Fin r) :
    flipSquareIso r x i = flipFin4 (x i) := rfl
@[simp] theorem flipSquareIso_symm_apply (r : ℕ) (x : Fin r → Fin 4) (i : Fin r) :
    (flipSquareIso r).symm x i = flipFin4 (x i) := by
  change flipCycle4Iso.symm (x i) = flipFin4 (x i); rfl
@[simp] theorem flipSquareIso_flipSquareIso (r : ℕ) (x : Fin r → Fin 4) :
    flipSquareIso r (flipSquareIso r x) = x := by ext i; simp
private lemma flipSquareIso_snoc (r : ℕ) (u : Fin r → Fin 4) (a : Fin 4) :
    flipSquareIso (r + 1) (Fin.snoc (α := fun _ ↦ Fin 4) u a) =
      Fin.snoc (α := fun _ ↦ Fin 4) (flipSquareIso r u) (flipFin4 a) := by
  ext i; cases i using Fin.lastCases <;> simp
private lemma flipSquareIso_const (r : ℕ) (a : Fin 4) :
    flipSquareIso r (Function.const (Fin r) a) = Function.const (Fin r) (flipFin4 a) := by
  ext i; simp
private lemma flipSquareIso_tail (r : ℕ) (x : Fin (r + 1) → Fin 4) :
    Fin.tail (flipSquareIso (r + 1) x) = flipSquareIso r (Fin.tail x) := by ext i; simp [Fin.tail]
private lemma flipSquareIso_cornerWord (a b c : Fin 4) (n : ℕ) :
    flipSquareIso (n + 2) (squareCornerWord a b c n) =
      squareCornerWord (flipFin4 a) (flipFin4 b) (flipFin4 c) n := by
  ext i; cases i using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.lastCases <;> simp [Fin.succ_last, squareCornerWord_succ]

/-- `SimpleGraph.flipSquareIso r` maps `squareResolvingSet r` onto itself for every `1 ≤ r`. -/
theorem flipSquareIso_mem_squareResolvingSet_iff {r : ℕ} (hr : 1 ≤ r) (x : Fin r → Fin 4) :
    flipSquareIso r x ∈ squareResolvingSet r ↔ x ∈ squareResolvingSet r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩; induction m with
  | zero =>
    change flipSquareIso 1 x ∈ squareResolvingSet 1 ↔ x ∈ squareResolvingSet 1
    rw [squareResolvingSet_one]
    have hm : ∀ y : Fin 1 → Fin 4, (y ∈ ({fun _ ↦ 0, fun _ ↦ 1} : Finset (Fin 1 → Fin 4))) ↔
        (y 0 = 0 ∨ y 0 = 1) := fun y ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (congrFun h0 0)) (fun h1 ↦ Or.inr (congrFun h1 0)),
        fun h ↦ h.elim (fun h0 ↦ Or.inl (funext fun i ↦ (Subsingleton.elim i 0) ▸ h0))
          (fun h1 ↦ Or.inr (funext fun i ↦ (Subsingleton.elim i 0) ▸ h1))⟩
    rw [hm, hm, flipSquareIso_apply]; generalize hx0 : x 0 = a; fin_cases a <;> decide
  | succ m ih => cases m with
    | zero =>
      change flipSquareIso 2 x ∈ squareResolvingSet 2 ↔ x ∈ squareResolvingSet 2
      rw [squareResolvingSet_two]
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      have hfx : flipSquareIso 2 x = ![flipFin4 (x 0), flipFin4 (x 1)] := by
        ext i; fin_cases i <;> simp
      rw [hfx]; conv_rhs => rw [hx]
      have hm : ∀ a b : Fin 4, (![a, b] ∈ ({![0, 0], ![1, 1], ![2, 0], ![3, 1]} :
          Finset (Fin 2 → Fin 4))) ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨
          (a = 3 ∧ b = 1) := fun _ _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two]; rfl
      rw [hm, hm]; generalize hx0 : x 0 = a; generalize hx1 : x 1 = b
      fin_cases a <;> fin_cases b <;> decide
    | succ n =>
      change flipSquareIso (n + 3) x ∈ squareResolvingSet (n + 3) ↔ x ∈ squareResolvingSet (n + 3)
      have ht : Fin.tail (flipSquareIso (n + 3) x) ∈ squareResolvingSet (n + 2) ↔
          Fin.tail x ∈ squareResolvingSet (n + 2) := by
        rw [flipSquareIso_tail]; exact ih (by omega) _
      rw [mem_squareResolvingSet_succ_succ_iff (n + 1) (flipSquareIso (n + 3) x),
        mem_squareResolvingSet_succ_succ_iff (n + 1) x, ht]; refine and_congr Iff.rfl ?_
      have hne : ∀ a b c : Fin 4, (flipSquareIso (n + 3) x ≠ squareCornerWord (flipFin4 a)
          (flipFin4 b) (flipFin4 c) (n + 1)) ↔ (x ≠ squareCornerWord a b c (n + 1)) := by
        intro a b c; rw [← flipSquareIso_cornerWord a b c (n + 1), ne_eq, ne_eq,
          (flipSquareIso (n + 3)).injective.eq_iff]
      have h0 := hne 0 1 1; have h0' := hne 0 3 1; have h1 := hne 1 0 0; have h1' := hne 1 2 0
      have h2 := hne 2 1 1; have h2' := hne 2 3 1; have h3 := hne 3 0 0; have h3' := hne 3 2 0
      simp only [flipFin4_zero, flipFin4_one, flipFin4_two, flipFin4_three]
        at h0 h0' h1 h1' h2 h2' h3 h3'
      rw [flipSquareIso_apply]; generalize hx0 : x 0 = a
      fin_cases a <;> simp [h0, h0', h1, h1', h2, h2', h3, h3']
/-- The core resolving set `squareResolvingSet k \ {0^k, 1^k, 2^{k-1} 0, 3^{k-1} 1}`. -/
def squareCoreResolvingSet : (k : ℕ) → Finset (Fin k → Fin 4)
  | 0 | 1 => ∅
  | n + 2 => squareResolvingSet (n + 2) \
      {Function.const (Fin (n + 2)) 0, Function.const (Fin (n + 2)) 1,
       Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 2) 0,
       Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 3) 1}
/-- Definitional expansion of `SimpleGraph.squareCoreResolvingSet`. -/
theorem squareCoreResolvingSet_def (k : ℕ) : squareCoreResolvingSet k = match k with
    | 0 | 1 => ∅
    | n + 2 => squareResolvingSet (n + 2) \
        {Function.const (Fin (n + 2)) 0, Function.const (Fin (n + 2)) 1,
         Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 2) 0,
         Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 3) 1} := by
  cases k with | zero => rfl | succ k => cases k <;> rfl
@[simp] theorem squareCoreResolvingSet_zero : squareCoreResolvingSet 0 = ∅ := rfl
@[simp] theorem squareCoreResolvingSet_one : squareCoreResolvingSet 1 = ∅ := rfl
/-- Explicit enumeration of `SimpleGraph.squareCoreResolvingSet 3`. -/
theorem squareCoreResolvingSet_three :
    squareCoreResolvingSet 3 = {![0, 2, 0], ![1, 3, 1], ![2, 0, 0], ![3, 1, 1]} := by
  rw [squareCoreResolvingSet_def 3]; dsimp only; rw [squareResolvingSet_three]
  have hc : ∀ a : Fin 4, Function.const (Fin 3) a = ![a, a, a] := fun _ ↦ by
    ext i; fin_cases i <;> rfl
  have hs : ∀ a b : Fin 4, Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 2) a) b =
      ![a, a, b] := fun _ _ ↦ by ext i; fin_cases i <;> rfl
  rw [hc 0, hc 1, hs 2 0, hs 3 1]; ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun ⟨hx, _⟩ ↦ by rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl <;> refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    first | exact absurd (congrFun heq 0) (by decide) | exact absurd (congrFun heq 1) (by decide)
@[simp] theorem mem_squareCoreResolvingSet_iff (n : ℕ) (x : Fin (n + 2) → Fin 4) :
    x ∈ squareCoreResolvingSet (n + 2) ↔ x ∈ squareResolvingSet (n + 2) ∧
      x ≠ Function.const (Fin (n + 2)) 0 ∧ x ≠ Function.const (Fin (n + 2)) 1 ∧
      x ≠ Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 2) 0 ∧
      x ≠ Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 3) 1 := by
  rw [squareCoreResolvingSet_def (n + 2)]; simp [Finset.mem_sdiff, not_or, and_assoc]
/-- `squareCoreResolvingSet k` is a subset of `squareResolvingSet k` for all `k`. -/
theorem squareCoreResolvingSet_subset_squareResolvingSet (k : ℕ) :
    squareCoreResolvingSet k ⊆ squareResolvingSet k := by
  cases k with | zero => simp | succ k => cases k with
    | zero => simp | succ n => intro x hx; exact ((mem_squareCoreResolvingSet_iff n x).mp hx).1
/-- `SimpleGraph.flipSquareIso (n + 2)` maps `squareCoreResolvingSet (n + 2)` onto itself. -/
theorem flipSquareIso_mem_squareCoreResolvingSet_iff (n : ℕ) (x : Fin (n + 2) → Fin 4) :
    flipSquareIso (n + 2) x ∈ squareCoreResolvingSet (n + 2) ↔
      x ∈ squareCoreResolvingSet (n + 2) := by
  rw [mem_squareCoreResolvingSet_iff, mem_squareCoreResolvingSet_iff,
    flipSquareIso_mem_squareResolvingSet_iff (by omega)]
  have hneq : ∀ u v : Fin (n + 2) → Fin 4, flipSquareIso (n + 2) v = u →
      (flipSquareIso (n + 2) x ≠ u ↔ x ≠ v) := fun u v huv ↦ by
    rw [← huv, ne_eq, ne_eq, (flipSquareIso (n + 2)).injective.eq_iff]
  rw [hneq _ (Function.const (Fin (n + 2)) 1) (by rw [flipSquareIso_const]; rfl),
    hneq _ (Function.const (Fin (n + 2)) 0) (by rw [flipSquareIso_const]; rfl),
    hneq _ (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 3) 1)
      (by rw [flipSquareIso_snoc, flipSquareIso_const]; rfl),
    hneq _ (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) 2) 0)
      (by rw [flipSquareIso_snoc, flipSquareIso_const]; rfl)]; tauto

/-- Prefixing `a : Fin 4` onto any element of `squareCoreResolvingSet (n + 2)` stays in the core. -/
theorem cons_mem_squareCoreResolvingSet (n : ℕ) (a : Fin 4) {y : Fin (n + 2) → Fin 4}
    (hy : y ∈ squareCoreResolvingSet (n + 2)) : Fin.cons a y ∈ squareCoreResolvingSet (n + 3) := by
  obtain ⟨hyR, hy0, hy1, hy2, hy3⟩ := (mem_squareCoreResolvingSet_iff n y).mp hy
  have hne : ∀ b c : Fin 4, Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 1)) b) c ≠ y →
      Fin.cons a y ≠ squareCornerWord a b c (n + 1) :=
    fun _ _ h heq ↦ h (by simpa using (congrArg Fin.tail heq).symm)
  have hyR3 : Fin.cons a y ∈ squareResolvingSet (n + 3) := by
    rw [mem_squareResolvingSet_succ_succ_iff]; refine ⟨by simpa using hyR, ?_⟩; fin_cases a
    · exact Or.inl ⟨rfl, hne 1 1 (by rw [snoc_const_same]; exact hy1.symm), hne 3 1 hy3.symm⟩
    · exact Or.inr (Or.inl ⟨rfl, hne 0 0 (by rw [snoc_const_same]; exact hy0.symm),
        hne 2 0 hy2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hne 1 1 (by rw [snoc_const_same]; exact hy1.symm),
        hne 3 1 hy3.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hne 0 0 (by rw [snoc_const_same]; exact hy0.symm),
        hne 2 0 hy2.symm⟩))
  rw [mem_squareCoreResolvingSet_iff]; refine ⟨hyR3, ?_, ?_, ?_, ?_⟩
  · intro h; apply hy0; rw [← cons_const_same (0 : Fin 4) (n + 2)] at h; exact (Fin.cons_inj.mp h).2
  · intro h; apply hy1; rw [← cons_const_same (1 : Fin 4) (n + 2)] at h; exact (Fin.cons_inj.mp h).2
  · intro h; apply hy2; rw [← cons_snoc_const (2 : Fin 4) 0 (n + 1)] at h
    exact (Fin.cons_inj.mp h).2
  · intro h; apply hy3; rw [← cons_snoc_const (3 : Fin 4) 1 (n + 1)] at h
    exact (Fin.cons_inj.mp h).2
private lemma core_witnesses_mem_squareCoreResolvingSet (m : ℕ) :
    Fin.cons 2 (Function.const (Fin (m + 3)) 0) ∈ squareCoreResolvingSet (m + 1 + 3) ∧
      Fin.cons 3 (Function.const (Fin (m + 3)) 1) ∈ squareCoreResolvingSet (m + 1 + 3) ∧
      Fin.cons 0 (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 2) 0) ∈
        squareCoreResolvingSet (m + 1 + 3) ∧
      Fin.cons 1 (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 3) 1) ∈
        squareCoreResolvingSet (m + 1 + 3) := by
  have hne0 : ∀ {x y : Fin (m + 1 + 3) → Fin 4}, x 0 ≠ y 0 → x ≠ y := fun h e ↦ h (congrFun e 0)
  have hne1 : ∀ {x y : Fin (m + 1 + 3) → Fin 4}, x 1 ≠ y 1 → x ≠ y := fun h e ↦ h (congrFun e 1)
  have hl : ∀ b c : Fin 4, Fin.cons (α := fun _ ↦ Fin 4) b (Function.const (Fin (m + 3)) c)
      (Fin.last (m + 3)) = c := fun _ _ ↦ by rw [← Fin.succ_last, Fin.cons_succ]; rfl
  have hls : ∀ b c d : Fin 4, Fin.cons (α := fun _ ↦ Fin 4) b (Fin.snoc (α := fun _ ↦ Fin 4)
      (Function.const (Fin (m + 2)) c) d) (Fin.last (m + 3)) = d := fun _ _ _ ↦ by
    rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have hs : ∀ c d : Fin 4, (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 3)) c) d) 1 =
      c := fun _ _ ↦ by exact Fin.snoc_castSucc _ _ (1 : Fin (m + 3))
  have hc : ∀ b c d : Fin 4, Fin.cons (α := fun _ ↦ Fin 4) b (Fin.snoc (α := fun _ ↦ Fin 4)
      (Function.const (Fin (m + 2)) c) d) 1 = c := fun _ _ _ ↦ by
    change Fin.cons _ _ (0 : Fin (m + 3)).succ = _; rw [Fin.cons_succ]; exact snoc_const_head_succ
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [mem_squareCoreResolvingSet_iff, mem_squareResolvingSet_succ_succ_iff]
  · exact ⟨⟨by simpa using const_zero_mem_squareResolvingSet (by omega : 1 ≤ m + 3), Or.inr (Or.inr
        (Or.inl ⟨rfl, ne_squareCornerWord_of_last_ne (by rw [hl]; decide),
          ne_squareCornerWord_of_last_ne (by rw [hl]; decide)⟩))⟩,
      hne0 (by change (2 : Fin 4) ≠ 0; decide), hne0 (by change (2 : Fin 4) ≠ 1; decide),
      hne1 (by rw [hs]; change (0 : Fin 4) ≠ 2; decide), hne0 (by change (2 : Fin 4) ≠ 3; decide)⟩
  · exact ⟨⟨by simpa using const_one_mem_squareResolvingSet (by omega : 1 ≤ m + 3), Or.inr (Or.inr
        (Or.inr ⟨rfl, ne_squareCornerWord_of_last_ne (by rw [hl]; decide),
          ne_squareCornerWord_of_last_ne (by rw [hl]; decide)⟩))⟩,
      hne0 (by change (3 : Fin 4) ≠ 0; decide), hne0 (by change (3 : Fin 4) ≠ 1; decide),
      hne0 (by change (3 : Fin 4) ≠ 2; decide), hne1 (by rw [hs]; change (1 : Fin 4) ≠ 3; decide)⟩
  · exact ⟨⟨by simpa using snoc_const_two_zero_mem_squareResolvingSet (m + 1), Or.inl ⟨rfl,
        ne_squareCornerWord_of_last_ne (by rw [hls]; decide),
        ne_squareCornerWord_of_last_ne (by rw [hls]; decide)⟩⟩,
      hne1 (by rw [hc]; change (2 : Fin 4) ≠ 0; decide), hne0 (by change (0 : Fin 4) ≠ 1; decide),
      hne0 (by change (0 : Fin 4) ≠ 2; decide), hne0 (by change (0 : Fin 4) ≠ 3; decide)⟩
  · exact ⟨⟨by simpa using snoc_const_three_one_mem_squareResolvingSet (m + 1), Or.inr (Or.inl ⟨rfl,
        ne_squareCornerWord_of_last_ne (by rw [hls]; decide),
        ne_squareCornerWord_of_last_ne (by rw [hls]; decide)⟩)⟩,
      hne0 (by change (1 : Fin 4) ≠ 0; decide), hne1 (by rw [hc]; change (3 : Fin 4) ≠ 1; decide),
      hne0 (by change (1 : Fin 4) ≠ 2; decide), hne0 (by change (1 : Fin 4) ≠ 3; decide)⟩
private def sig2 (v : Fin 2 → Fin 4) : ℕ × ℕ × ℕ × ℕ :=
  (squareDist 2 ![0, 0] v, squareDist 2 ![1, 1] v, squareDist 2 ![2, 0] v, squareDist 2 ![3, 1] v)
private def decodeSig2 : ℕ × ℕ × ℕ × ℕ → Fin 4 × Fin 4
  | (0, 3, 6, 3) => (0, 0) | (1, 2, 5, 4) => (0, 1) | (2, 3, 6, 3) => (0, 2)
  | (1, 4, 5, 2) => (0, 3) | (2, 1, 4, 5) => (1, 0) | (3, 0, 3, 6) => (1, 1)
  | (4, 1, 2, 5) => (1, 2) | (3, 2, 3, 6) => (1, 3) | (6, 3, 0, 3) => (2, 0)
  | (5, 2, 1, 4) => (2, 1) | (6, 3, 2, 3) => (2, 2) | (5, 4, 1, 2) => (2, 3)
  | (2, 5, 4, 1) => (3, 0) | (3, 6, 3, 0) => (3, 1) | (4, 5, 2, 1) => (3, 2) | _ => (3, 3)
private lemma decodeSig2_sig2 : ∀ a b : Fin 4, decodeSig2 (sig2 ![a, b]) = (a, b) := by decide
private lemma sig2_injective {u v : Fin 2 → Fin 4} (h : sig2 u = sig2 v) : u = v := by
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hu, hv] at h ⊢
  obtain ⟨h0, h1⟩ := Prod.mk.inj ((decodeSig2_sig2 (u 0) (u 1)).symm.trans
    ((congrArg decodeSig2 h).trans (decodeSig2_sig2 (v 0) (v 1))))
  rw [h0, h1]
private def sig3 (v : Fin 3 → Fin 4) : ℕ × ℕ × ℕ × ℕ :=
  (squareDist 3 ![0, 2, 0] v, squareDist 3 ![1, 3, 1] v,
   squareDist 3 ![2, 0, 0] v, squareDist 3 ![3, 1, 1] v)
private def normCorner3 : Fin 4 × Fin 4 × Fin 4 → Fin 4 × Fin 4 × Fin 4
  | (0, 0, 2) => (0, 0, 0) | (1, 1, 3) => (1, 1, 1)
  | (2, 2, 2) => (2, 2, 0) | (3, 3, 3) => (3, 3, 1) | t => t
private def decodeSig3 : ℕ × ℕ × ℕ × ℕ → Fin 4 × Fin 4 × Fin 4
  | (0, 7, 14, 7) => (0, 2, 0)  | (1, 6, 13, 8) => (0, 2, 1)  | (1, 8, 13, 6) => (0, 2, 3)
  | (2, 5, 12, 9) => (0, 1, 2)  | (2, 7, 14, 7) => (0, 2, 2)  | (2, 9, 12, 5) => (0, 3, 2)
  | (3, 4, 11, 10) => (0, 1, 1) | (3, 6, 13, 10) => (0, 1, 3) | (3, 10, 11, 4) => (0, 3, 3)
  | (3, 10, 13, 6) => (0, 3, 1) | (4, 3, 10, 11) => (1, 0, 0) | (4, 5, 12, 9) => (0, 1, 0)
  | (4, 9, 12, 5) => (0, 3, 0)  | (4, 11, 10, 3) => (3, 0, 0) | (5, 2, 9, 12) => (1, 0, 3)
  | (5, 4, 9, 12) => (1, 0, 1)  | (5, 6, 13, 8) => (0, 0, 1)  | (5, 8, 13, 6) => (0, 0, 3)
  | (5, 12, 9, 2) => (3, 0, 1)  | (5, 12, 9, 4) => (3, 0, 3)  | (6, 1, 8, 13) => (1, 3, 0)
  | (6, 3, 10, 13) => (1, 0, 2) | (6, 5, 8, 13) => (1, 1, 0)  | (6, 7, 14, 7) => (0, 0, 0)
  | (6, 13, 8, 1) => (3, 1, 0)  | (6, 13, 8, 5) => (3, 3, 0)  | (6, 13, 10, 3) => (3, 0, 2)
  | (7, 0, 7, 14) => (1, 3, 1)  | (7, 2, 7, 14) => (1, 3, 3)  | (7, 6, 7, 14) => (1, 1, 1)
  | (7, 14, 7, 0) => (3, 1, 1)  | (7, 14, 7, 2) => (3, 1, 3)  | (7, 14, 7, 6) => (3, 3, 1)
  | (8, 1, 6, 13) => (1, 3, 2)  | (8, 5, 6, 13) => (1, 1, 2)  | (8, 13, 6, 1) => (3, 1, 2)
  | (8, 13, 6, 5) => (3, 3, 2)  | (9, 2, 5, 12) => (1, 2, 3)  | (9, 4, 5, 12) => (1, 2, 1)
  | (9, 12, 5, 2) => (3, 2, 1)  | (9, 12, 5, 4) => (3, 2, 3)  | (10, 3, 4, 11) => (1, 2, 2)
  | (10, 3, 6, 13) => (1, 2, 0) | (10, 11, 4, 3) => (3, 2, 2) | (10, 13, 6, 3) => (3, 2, 0)
  | (11, 4, 3, 10) => (2, 1, 1) | (11, 10, 3, 4) => (2, 3, 3) | (12, 5, 2, 9) => (2, 1, 0)
  | (12, 5, 4, 9) => (2, 1, 2)  | (12, 9, 2, 5) => (2, 3, 0)  | (12, 9, 4, 5) => (2, 3, 2)
  | (13, 6, 1, 8) => (2, 0, 1)  | (13, 6, 3, 10) => (2, 1, 3) | (13, 6, 5, 8) => (2, 2, 1)
  | (13, 8, 1, 6) => (2, 0, 3)  | (13, 8, 5, 6) => (2, 2, 3)  | (13, 10, 3, 6) => (2, 3, 1)
  | (14, 7, 0, 7) => (2, 0, 0)  | (14, 7, 2, 7) => (2, 0, 2)  | _ => (2, 2, 0)
private lemma decodeSig3_sig3 :
    ∀ a b c : Fin 4, decodeSig3 (sig3 ![a, b, c]) = normCorner3 (a, b, c) := by decide
private lemma normCorner3_eq_of_sig3_eq {u v : Fin 3 → Fin 4} (h : sig3 u = sig3 v) :
    normCorner3 (u 0, u 1, u 2) = normCorner3 (v 0, v 1, v 2) := by
  have hu : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hu, hv] at h; exact (decodeSig3_sig3 (u 0) (u 1) (u 2)).symm.trans
    ((congrArg decodeSig3 h).trans (decodeSig3_sig3 (v 0) (v 1) (v 2)))
private lemma normCorner3_beq_0 : ∀ a b c : Fin 4, (normCorner3 (a, b, c) == (0, 0, 0)) =
    ((a, b, c) == (0, 0, 0) || (a, b, c) == (0, 0, 2)) := by decide
private lemma normCorner3_beq_1 : ∀ a b c : Fin 4, (normCorner3 (a, b, c) == (1, 1, 1)) =
    ((a, b, c) == (1, 1, 1) || (a, b, c) == (1, 1, 3)) := by decide
private lemma normCorner3_beq_2 : ∀ a b c : Fin 4, (normCorner3 (a, b, c) == (2, 2, 0)) =
    ((a, b, c) == (2, 2, 0) || (a, b, c) == (2, 2, 2)) := by decide
private lemma normCorner3_beq_3 : ∀ a b c : Fin 4, (normCorner3 (a, b, c) == (3, 3, 1)) =
    ((a, b, c) == (3, 3, 1) || (a, b, c) == (3, 3, 3)) := by decide
private lemma normCorner3_bne_self : ∀ a b c : Fin 4, (normCorner3 (a, b, c) != (a, b, c)) =
    ((a, b, c) == (0, 0, 2) || (a, b, c) == (1, 1, 3) ||
     (a, b, c) == (2, 2, 2) || (a, b, c) == (3, 3, 3)) := by decide
private lemma corner_pair_aux {u v : Fin 3 → Fin 4} {t₀ t₁ : Fin 4 × Fin 4 × Fin 4}
    (hu : u = ![u 0, u 1, u 2]) (hv : v = ![v 0, v 1, v 2])
    (hne : (u 0, u 1, u 2) ≠ (v 0, v 1, v 2))
    (h1 : (u 0, u 1, u 2) = t₀ ∨ (u 0, u 1, u 2) = t₁)
    (h2 : (v 0, v 1, v 2) = t₀ ∨ (v 0, v 1, v 2) = t₁) :
    ({u, v} : Set (Fin 3 → Fin 4)) = {![t₀.1, t₀.2.1, t₀.2.2], ![t₁.1, t₁.2.1, t₁.2.2]} := by
  have hmk : ∀ w : Fin 3 → Fin 4, ∀ t : Fin 4 × Fin 4 × Fin 4, w = ![w 0, w 1, w 2] →
      (w 0, w 1, w 2) = t → w = ![t.1, t.2.1, t.2.2] := by
    intro w t hw ht; obtain ⟨h1, h23⟩ := Prod.mk.inj ht; obtain ⟨h2, h3⟩ := Prod.mk.inj h23
    rw [hw, h1, h2, h3]
  rcases h1 with hu0 | hu1 <;> rcases h2 with hv0 | hv1
  · exact absurd (hu0.trans hv0.symm) hne
  · rw [hmk u t₀ hu hu0, hmk v t₁ hv hv1]
  · rw [hmk u t₁ hu hu1, hmk v t₀ hv hv0, Set.pair_comm]
  · exact absurd (hu1.trans hv1.symm) hne
private lemma corner_pair_of_ne_of_normCorner3_eq {u v : Fin 3 → Fin 4} (hne : u ≠ v)
    (heq : normCorner3 (u 0, u 1, u 2) = normCorner3 (v 0, v 1, v 2)) :
    ({u, v} : Set (Fin 3 → Fin 4)) =
      {Function.const (Fin 3) 0, Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 2) 0) 2} ∨
    ({u, v} : Set (Fin 3 → Fin 4)) =
      {Function.const (Fin 3) 1, Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 2) 1) 3} ∨
    ({u, v} : Set (Fin 3 → Fin 4)) =
      {Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 2) 2) 0, Function.const (Fin 3) 2} ∨
    ({u, v} : Set (Fin 3 → Fin 4)) =
      {Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 2) 3) 1, Function.const (Fin 3) 3} := by
  have hu : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  have htne : (u 0, u 1, u 2) ≠ (v 0, v 1, v 2) := fun h ↦ by
    obtain ⟨h1, h23⟩ := Prod.mk.inj h; obtain ⟨h2, h3⟩ := Prod.mk.inj h23
    exact hne (by rw [hu, hv, h1, h2, h3])
  have hc3 : ∀ a : Fin 4, Function.const (Fin 3) a = ![a, a, a] := fun _ ↦ by
    ext i; fin_cases i <;> rfl
  have hs2 : ∀ a b : Fin 4, Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin 2) a) b =
      ![a, a, b] := fun _ _ ↦ by ext i; fin_cases i <;> rfl
  rw [hc3 0, hs2 0 2, hc3 1, hs2 1 3, hs2 2 0, hc3 2, hs2 3 1, hc3 3]
  have hb : ∀ t : Fin 4 × Fin 4 × Fin 4, normCorner3 t ≠ t → normCorner3 t = (0, 0, 0) ∨
      normCorner3 t = (1, 1, 1) ∨ normCorner3 t = (2, 2, 0) ∨ normCorner3 t = (3, 3, 1) := by
    intro ⟨a, b, c⟩ ht
    have h2 : ((a, b, c) == (0, 0, 2) || (a, b, c) == (1, 1, 3) || (a, b, c) == (2, 2, 2) ||
        (a, b, c) == (3, 3, 3)) = true := by
      rw [← normCorner3_bne_self a b c]; simp [bne_iff_ne, ht]
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with ((h | h) | h) | h <;> rw [h] <;> decide
  have hc : normCorner3 (u 0, u 1, u 2) = (0, 0, 0) ∨ normCorner3 (u 0, u 1, u 2) = (1, 1, 1) ∨
      normCorner3 (u 0, u 1, u 2) = (2, 2, 0) ∨ normCorner3 (u 0, u 1, u 2) = (3, 3, 1) := by
    by_cases h1 : normCorner3 (u 0, u 1, u 2) = (u 0, u 1, u 2)
    · by_cases h2 : normCorner3 (v 0, v 1, v 2) = (v 0, v 1, v 2)
      · exact absurd (h1.symm.trans (heq.trans h2)) htne
      · rw [heq]; exact hb _ h2
    · exact hb _ h1
  have hdec : ∀ (r₀ r₁ : Fin 4 × Fin 4 × Fin 4), (∀ a b c, (normCorner3 (a, b, c) == r₀) =
        ((a, b, c) == r₀ || (a, b, c) == r₁)) → ∀ t, normCorner3 t = r₀ → t = r₀ ∨ t = r₁ :=
    fun r₀ r₁ hP ⟨a, b, c⟩ ht ↦ by
      have h1 := hP a b c; rw [ht, beq_self_eq_true] at h1
      simpa [Bool.or_eq_true, beq_iff_eq] using h1.symm
  rcases hc with h0 | h1 | h2 | h3
  · exact Or.inl (corner_pair_aux hu hv htne
      (hdec _ _ normCorner3_beq_0 _ h0) (hdec _ _ normCorner3_beq_0 _ (heq.symm.trans h0)))
  · exact Or.inr (Or.inl (corner_pair_aux hu hv htne
      (hdec _ _ normCorner3_beq_1 _ h1) (hdec _ _ normCorner3_beq_1 _ (heq.symm.trans h1))))
  · exact Or.inr (Or.inr (Or.inl (corner_pair_aux hu hv htne
      (hdec _ _ normCorner3_beq_2 _ h2) (hdec _ _ normCorner3_beq_2 _ (heq.symm.trans h2)))))
  · exact Or.inr (Or.inr (Or.inr (corner_pair_aux hu hv htne
      (hdec _ _ normCorner3_beq_3 _ h3) (hdec _ _ normCorner3_beq_3 _ (heq.symm.trans h3)))))
private lemma pair_eq_pair_iff {α : Type*} {u v a b : α} (huv : u ≠ v) :
    ({u, v} : Set α) = {a, b} ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Set.pair_comm _ _]⟩
  rcases h ▸ Set.mem_insert u {v} with rfl | rfl <;>
    rcases h ▸ Set.mem_insert_of_mem u rfl with rfl | rfl <;>
    first | exact (huv rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
private lemma core_ind_head_eq_zero_or_two (m : ℕ) (a : Fin 4) (ha : a = 0 ∨ a = 2)
    {u' v' : Fin (m + 3) → Fin 4} (hne' : u' ≠ v')
    (hdist : ∀ w ∈ squareCoreResolvingSet (m + 1 + 3),
      ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist (Fin.cons a u') w =
        ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist (Fin.cons a v') w)
    (hih : ({u', v'} : Set (Fin (m + 3) → Fin 4)) = {Function.const (Fin (m + 3)) 0,
          Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 0) 2} ∨
        ({u', v'} : Set (Fin (m + 3) → Fin 4)) = {Function.const (Fin (m + 3)) 1,
          Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 1) 3} ∨
        ({u', v'} : Set (Fin (m + 3) → Fin 4)) =
          {Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 2) 0,
           Function.const (Fin (m + 3)) 2} ∨
        ({u', v'} : Set (Fin (m + 3) → Fin 4)) =
          {Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 3) 1,
           Function.const (Fin (m + 3)) 3}) :
    ({Fin.cons a u', Fin.cons a v'} : Set (Fin (m + 1 + 3) → Fin 4)) =
      {Function.const (Fin (m + 1 + 3)) 0,
       Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 3)) 0) 2} ∨
    ({Fin.cons a u', Fin.cons a v'} : Set (Fin (m + 1 + 3) → Fin 4)) =
      {Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 3)) 2) 0,
       Function.const (Fin (m + 1 + 3)) 2} := by
  obtain ⟨h20_mem, -, h020_mem, -⟩ := core_witnesses_mem_squareCoreResolvingSet m
  have hw20 := hdist _ h20_mem; have hw020 := hdist _ h020_mem
  let G3 := (cycleGraph 4).sierpinskiGraph (m + 3)
  let G4 := (cycleGraph 4).sierpinskiGraph (m + 1 + 3)
  let K : Fin 4 → Fin (m + 3) → Fin 4 := Function.const (Fin (m + 3))
  have hpos : ∀ b : Fin 4, 0 < G4.dist (Fin.cons b u') (Fin.cons b v') := fun b ↦
    ((connected_cycleGraph_add_one (n := 3)).sierpinskiGraph (m + 1 + 3)).pos_dist_of_ne
      fun h ↦ hne' (Fin.cons_right_injective (α := fun _ ↦ Fin 4) b h)
  have hadj : ∀ x y : Fin 4, (cycleGraph 4).Adj x y → G3.dist (K x) (K y) = 2 ^ (m + 3) - 1 :=
    fun _ _ h ↦ isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj h
  have hd23 : G3.dist (K 3) (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 2) 0) =
      2 ^ (m + 3) - 1 := dist_const_snoc_aux (m + 2) 2 0 3 (by decide) (by decide)
  have hd21 : G3.dist (K 1) (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 2) 0) =
      2 ^ (m + 3) - 1 := dist_const_snoc_aux (m + 2) 2 0 1 (by decide) (by decide)
  have hopp : ∀ (a₀ a₂ c c₂ : Fin 4), a₂ = a₀ + 2 → c₂ = c + 2 → (c = a₀ + 1 ∨ c = a₀ + 3) →
      ∀ w : Fin (m + 3) → Fin 4, G3.dist (K (a₀ + 1)) w = 2 ^ (m + 3) - 1 →
      G3.dist (K (a₀ + 3)) w = 2 ^ (m + 3) - 1 → G4.dist (Fin.cons a₀ (K c)) (Fin.cons a₂ w) ≠
        G4.dist (Fin.cons a₀ (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) c) c₂))
          (Fin.cons a₂ w) := by
    rintro a₀ a₂ c c₂ rfl rfl hc w h1w h3w heq
    have hs := dist_cons_const_add_two_eq_of_opposite (m + 1) a₀ c hc w h1w h3w
    change G4.dist (Fin.cons a₀ (K c)) (Fin.cons (a₀ + 2) w) + 2 = G4.dist (Fin.cons a₀ (Fin.snoc
      (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) c) (c + 2))) (Fin.cons (a₀ + 2) w) at hs
    omega
  rcases ha with rfl | rfl <;> rcases hih with hpair | hpair | hpair | hpair
  · left; rw [← Set.image_pair (Fin.cons 0), hpair, Set.image_pair, cons_const_same,
      cons_snoc_const]
  · rcases (pair_eq_pair_iff hne').mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hopp 0 2 1 3
      rfl rfl (Or.inl rfl) _ (hadj 1 0 (by decide)) (hadj 3 0 (by decide))
      (by first | exact hw20 | exact hw20.symm)).elim
  · rcases (pair_eq_pair_iff hne').mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [SimpleGraph.dist_self] at hw020 <;> have hp := hpos 0
    · rw [SimpleGraph.dist_comm, ← hw020] at hp; exact (Nat.lt_irrefl _ hp).elim
    · rw [← hw020] at hp; exact (Nat.lt_irrefl _ hp).elim
  · rcases (pair_eq_pair_iff hne').mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hopp 0 2 3 1
      rfl rfl (Or.inr rfl) _ (hadj 1 0 (by decide)) (hadj 3 0 (by decide))
      (by first | exact hw20 | exact hw20.symm)).elim
  · rcases (pair_eq_pair_iff hne').mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [SimpleGraph.dist_self] at hw20 <;> have hp := hpos 2
    · rw [SimpleGraph.dist_comm, ← hw20] at hp; exact (Nat.lt_irrefl _ hp).elim
    · rw [← hw20] at hp; exact (Nat.lt_irrefl _ hp).elim
  · rcases (pair_eq_pair_iff hne').mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hopp 2 0 1 3
      rfl rfl (Or.inr rfl) _ hd23 hd21 (by first | exact hw020 | exact hw020.symm)).elim
  · right; rw [← Set.image_pair (Fin.cons 2), hpair, Set.image_pair, cons_snoc_const,
      cons_const_same]
  · rcases (pair_eq_pair_iff hne').mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hopp 2 0 3 1
      rfl rfl (Or.inl rfl) _ hd23 hd21 (by first | exact hw020 | exact hw020.symm)).elim
private lemma dist_core_block_sep_step (m : ℕ) {u v : Fin (m + 1 + 3) → Fin 4} (huv : u 0 ≠ v 0) :
    let x : Fin (m + 1 + 3) → Fin 4 :=
      if u 0 = 0 then Fin.cons 2 (Function.const (Fin (m + 3)) 0)
      else if u 0 = 1 then Fin.cons 3 (Function.const (Fin (m + 3)) 1)
      else if u 0 = 2 then
        Fin.cons 0 (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 2) 0)
      else Fin.cons 1 (Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (m + 2)) 3) 1)
    ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist v x <
      ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist u x := (dist_core_block_sep (m + 2) huv).2.2
private lemma tail_dist_eq (m : ℕ) {x y : Fin (m + 1 + 3) → Fin 4} {a : Fin 4} (hx0 : x 0 = a)
    (hy0 : y 0 = a) (hxy : ∀ w ∈ squareCoreResolvingSet (m + 1 + 3),
      ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist x w =
        ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist y w) :
    ∀ z ∈ squareCoreResolvingSet (m + 3), ((cycleGraph 4).sierpinskiGraph (m + 3)).dist
      (Fin.tail x) z = ((cycleGraph 4).sierpinskiGraph (m + 3)).dist (Fin.tail y) z := fun z hz ↦ by
  have hcons := hxy (Fin.cons a z) (cons_mem_squareCoreResolvingSet (m + 1) a hz)
  have hx' : x = Fin.cons a (Fin.tail x) := by rw [← hx0, Fin.cons_self_tail]
  have hy' : y = Fin.cons a (Fin.tail y) := by rw [← hy0, Fin.cons_self_tail]
  rw [hx', hy', SimpleGraph.dist_comm (u := Fin.cons a (Fin.tail x)),
    SimpleGraph.dist_comm (u := Fin.cons a (Fin.tail y)), sierpinskiGraph_succ_dist_cons,
    sierpinskiGraph_succ_dist_cons, SimpleGraph.dist_comm (u := z),
    SimpleGraph.dist_comm (u := z)] at hcons; exact hcons
private lemma dist_flipSquareIso_eq (m : ℕ) {u v : Fin (m + 1 + 3) → Fin 4}
    (hdist : ∀ w ∈ squareCoreResolvingSet (m + 1 + 3),
      ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist u w =
        ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist v w) :
    ∀ w ∈ squareCoreResolvingSet (m + 1 + 3),
      ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist (flipSquareIso (m + 1 + 3) u) w =
        ((cycleGraph 4).sierpinskiGraph (m + 1 + 3)).dist (flipSquareIso (m + 1 + 3) v) w := by
  intro w hw; let ψ := flipSquareIso (m + 1 + 3)
  have hw' : ψ.symm w ∈ squareCoreResolvingSet (m + 1 + 3) := by
    have hs : ψ.symm w = ψ w := by ext i; simp [ψ]
    rw [hs]; exact (flipSquareIso_mem_squareCoreResolvingSet_iff (m + 2) w).mpr hw
  have hd := hdist (ψ.symm w) hw'
  rw [← ψ.dist_eq u (ψ.symm w), ← ψ.dist_eq v (ψ.symm w), ψ.apply_symm_apply] at hd; exact hd

/-- Any two distinct vertices in $S_{C_4}^k$ (`k = n + 3 ≥ 3`) with identical distances to all
elements of `squareCoreResolvingSet k` must form one of the four corner twin pairs. -/
theorem eq_corner_twin_pair_of_forall_dist_eq_squareCoreResolvingSet (n : ℕ)
    {u v : Fin (n + 3) → Fin 4} (hne : u ≠ v)
    (hdist : ∀ w ∈ squareCoreResolvingSet (n + 3),
      ((cycleGraph 4).sierpinskiGraph (n + 3)).dist u w =
        ((cycleGraph 4).sierpinskiGraph (n + 3)).dist v w) :
    ({u, v} : Set (Fin (n + 3) → Fin 4)) = {Function.const (Fin (n + 3)) 0,
        Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 2)) 0) 2} ∨
      ({u, v} : Set (Fin (n + 3) → Fin 4)) = {Function.const (Fin (n + 3)) 1,
        Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 2)) 1) 3} ∨
      ({u, v} : Set (Fin (n + 3) → Fin 4)) =
        {Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 2)) 2) 0,
         Function.const (Fin (n + 3)) 2} ∨
      ({u, v} : Set (Fin (n + 3) → Fin 4)) =
        {Fin.snoc (α := fun _ ↦ Fin 4) (Function.const (Fin (n + 2)) 3) 1,
         Function.const (Fin (n + 3)) 3} := by
  induction n with
  | zero =>
    have hm : ∀ w ∈ ({![0, 2, 0], ![1, 3, 1], ![2, 0, 0], ![3, 1, 1]} : Finset _),
        ((cycleGraph 4).sierpinskiGraph 3).dist w u =
          ((cycleGraph 4).sierpinskiGraph 3).dist w v := fun w hw ↦ by
      rw [SimpleGraph.dist_comm (u := w) (v := u), SimpleGraph.dist_comm (u := w) (v := v)]
      exact hdist w (squareCoreResolvingSet_three.symm ▸ hw)
    have hsig : sig3 u = sig3 v := by
      simp only [sig3, squareDist_eq_dist]; exact Prod.ext (hm _ (by simp))
        (Prod.ext (hm _ (by simp)) (Prod.ext (hm _ (by simp)) (hm _ (by simp))))
    exact corner_pair_of_ne_of_normCorner3_eq hne (normCorner3_eq_of_sig3_eq hsig)
  | succ m ih =>
    have hhead : u 0 = v 0 := by
      by_contra huv0; obtain ⟨h20, h31, h020, h131⟩ := core_witnesses_mem_squareCoreResolvingSet m
      have hsep := dist_core_block_sep_step m huv0; dsimp only at hsep
      split_ifs at hsep with hc0 hc1 hc2 <;> [have hd := hdist _ h20; have hd := hdist _ h31;
          have hd := hdist _ h020; have hd := hdist _ h131] <;> omega
    have hu_eq : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    have hv_eq : v = Fin.cons (u 0) (Fin.tail v) := by rw [hhead, Fin.cons_self_tail]
    have hne_tail : Fin.tail u ≠ Fin.tail v := fun heq ↦ hne (by rw [hu_eq, hv_eq, heq])
    by_cases ha02 : u 0 = 0 ∨ u 0 = 2
    · rw [hu_eq, hv_eq]; rcases core_ind_head_eq_zero_or_two m (u 0) ha02 hne_tail
          (by rw [← hu_eq, ← hv_eq]; exact hdist)
          (ih hne_tail (tail_dist_eq m rfl hhead.symm hdist)) with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr (Or.inl hp))
    · have ha13 : flipFin4 (u 0) = 0 ∨ flipFin4 (u 0) = 2 := by
        generalize hu0 : u 0 = d at ha02 ⊢; revert ha02; fin_cases d <;> decide
      let ψ := flipSquareIso (m + 1 + 3); have hdist_flip := dist_flipSquareIso_eq m hdist
      have hne_flip : ψ u ≠ ψ v := fun h ↦ hne (ψ.injective h)
      have hne_tail_flip : Fin.tail (ψ u) ≠ Fin.tail (ψ v) := fun heq ↦ hne_flip (by
        calc ψ u = Fin.cons (ψ u 0) (Fin.tail (ψ u)) := (Fin.cons_self_tail _).symm
          _ = Fin.cons (ψ v 0) (Fin.tail (ψ v)) := by simp [ψ, hhead, heq]
          _ = ψ v := Fin.cons_self_tail _)
      have hpu0 : ψ u 0 = flipFin4 (u 0) := rfl
      have hpv0 : ψ v 0 = flipFin4 (u 0) := by simp [ψ, hhead]
      have hpu' : Fin.cons (flipFin4 (u 0)) (Fin.tail (ψ u)) = ψ u := by
        rw [← hpu0]; exact Fin.cons_self_tail (ψ u)
      have hpv' : Fin.cons (flipFin4 (u 0)) (Fin.tail (ψ v)) = ψ v := by
        rw [← hpv0]; exact Fin.cons_self_tail (ψ v)
      have hcore_flip := core_ind_head_eq_zero_or_two m (flipFin4 (u 0)) ha13 hne_tail_flip
        (by rw [hpu', hpv']; exact hdist_flip)
        (ih hne_tail_flip (tail_dist_eq m rfl hpv0 hdist_flip))
      rw [hpu', hpv'] at hcore_flip
      rw [show ({u, v} : Set (Fin (m + 1 + 3) → Fin 4)) = ψ '' ({ψ u, ψ v} : Set _) from by
        rw [Set.image_pair, flipSquareIso_flipSquareIso, flipSquareIso_flipSquareIso]]
      rcases hcore_flip with hp | hp
      · right; left; rw [hp, Set.image_pair, flipSquareIso_const, flipSquareIso_snoc,
          flipSquareIso_const]; rfl
      · right; right; right; rw [hp, Set.image_pair, flipSquareIso_snoc, flipSquareIso_const]; rfl
private lemma not_forall_dist_eq_of_mem_pair {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} {u v c c' : V} (hne : u ≠ v) (hc : c ∈ S)
    (hpair : ({u, v} : Set V) = {c, c'}) (hdist : ∀ w ∈ S, G.dist u w = G.dist v w) : False := by
  have hd := hdist c hc
  rcases (pair_eq_pair_iff hne).mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [dist_self] at hd
  · exact (hconn.pos_dist_of_ne hne.symm).ne hd
  · exact (hconn.pos_dist_of_ne hne).ne' hd
/-- For every `r ≥ 1`, `squareResolvingSet r` is a metric generator of
`(cycleGraph 4).sierpinskiGraph r`. -/
theorem isMetricGenerator_squareResolvingSet {r : ℕ} (hr : 1 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).IsMetricGenerator
      (squareResolvingSet r : Set (Fin r → Fin 4)) := by
  have hconn : ∀ k, ((cycleGraph 4).sierpinskiGraph k).Connected :=
    fun k ↦ (connected_cycleGraph_add_one (n := 3)).sierpinskiGraph k
  rw [(hconn r).isMetricGenerator_iff_dist]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩; cases k with
  | zero =>
    intro u v huv; by_contra hnot; push Not at hnot
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    have h0 := hnot (fun _ ↦ 0) (by rw [squareResolvingSet_one]; simp)
    have h1 := hnot (fun _ ↦ 1) (by rw [squareResolvingSet_one]; simp)
    rw [← squareDist_eq_dist, ← squareDist_eq_dist, hu, hv] at h0 h1
    have hdec : ∀ a b : Fin 4, squareDist 1 (fun _ ↦ 0) ![a] = squareDist 1 (fun _ ↦ 0) ![b] →
        squareDist 1 (fun _ ↦ 1) ![a] = squareDist 1 (fun _ ↦ 1) ![b] → a = b := by decide
    exact huv (by rw [hu, hv, hdec (u 0) (v 0) h0 h1])
  | succ k => cases k with
    | zero =>
      intro u v huv; by_contra hnot; push Not at hnot
      have hm : ∀ w ∈ ({![0, 0], ![1, 1], ![2, 0], ![3, 1]} : Finset _),
          ((cycleGraph 4).sierpinskiGraph 2).dist w u = ((cycleGraph 4).sierpinskiGraph 2).dist
            w v := fun w hw ↦ hnot w (by rw [Finset.mem_coe, squareResolvingSet_two]; exact hw)
      have hsig : sig2 u = sig2 v := by
        simp only [sig2, squareDist_eq_dist]; exact Prod.ext (hm _ (by simp))
          (Prod.ext (hm _ (by simp)) (Prod.ext (hm _ (by simp)) (hm _ (by simp))))
      exact huv (sig2_injective hsig)
    | succ n =>
      intro u v huv; by_contra hnot; push Not at hnot
      have heq' : ∀ w ∈ squareResolvingSet (n + 3),
          ((cycleGraph 4).sierpinskiGraph (n + 3)).dist u w =
            ((cycleGraph 4).sierpinskiGraph (n + 3)).dist v w := fun w hw ↦ by
        rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := v)]; exact hnot w hw
      have hcore : ∀ w ∈ squareCoreResolvingSet (n + 3),
          ((cycleGraph 4).sierpinskiGraph (n + 3)).dist u w =
            ((cycleGraph 4).sierpinskiGraph (n + 3)).dist v w :=
        fun w hw ↦ heq' w (squareCoreResolvingSet_subset_squareResolvingSet (n + 3) hw)
      have nf : ∀ {c c'}, c ∈ squareResolvingSet (n + 3) →
          ({u, v} : Set (Fin (n + 3) → Fin 4)) = {c, c'} → False :=
        fun hc hp ↦ not_forall_dist_eq_of_mem_pair (hconn (n + 3)) huv hc hp heq'
      rcases eq_corner_twin_pair_of_forall_dist_eq_squareCoreResolvingSet n huv hcore with
          hp | hp | hp | hp
      · exact nf (const_zero_mem_squareResolvingSet (by omega)) hp
      · exact nf (const_one_mem_squareResolvingSet (by omega)) hp
      · exact nf (snoc_const_two_zero_mem_squareResolvingSet (n + 1)) hp
      · exact nf (snoc_const_three_one_mem_squareResolvingSet (n + 1)) hp
/-- For every `r ≥ 1`, `squareResolvingSet r` is an edge metric generator of
`(cycleGraph 4).sierpinskiGraph r`. -/
theorem isEdgeMetricGenerator_squareResolvingSet {r : ℕ} (hr : 1 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).IsEdgeMetricGenerator
      (squareResolvingSet r : Set (Fin r → Fin 4)) :=
  ((connected_cycleGraph_add_one (n := 3)).sierpinskiGraph r).isEdgeMetricGenerator_of_isBipartite
    (isBipartite_cycleGraph_four.sierpinskiGraph r) (isMetricGenerator_squareResolvingSet hr)
/-- Upper bound `dim(S_{C_4}^r) ≤ 4 * (2 + 4 ^ (r - 2)) / 3` for every `2 ≤ r`. -/
theorem metricDim_sierpinskiGraph_cycleGraph_four_le {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).metricDim ≤ 4 * (2 + 4 ^ (r - 2)) / 3 :=
  (metricDim_le_of_isMetricGenerator (isMetricGenerator_squareResolvingSet (by omega))).trans_eq
    (card_squareResolvingSet hr)
/-- Upper bound `dim_E(S_{C_4}^r) ≤ 4 * (2 + 4 ^ (r - 2)) / 3` for every `2 ≤ r`. -/
theorem edgeMetricDim_sierpinskiGraph_cycleGraph_four_le {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).edgeMetricDim ≤ 4 * (2 + 4 ^ (r - 2)) / 3 :=
  (edgeMetricDim_le_of_isEdgeMetricGenerator
    (isEdgeMetricGenerator_squareResolvingSet (by omega))).trans_eq (card_squareResolvingSet hr)
end MetricGeneratorProof
end Papers.arxiv_2404_00771
