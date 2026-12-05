module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.StepRecurrence

/-!
# Telescoping Window Sums and Contiguous Word-Count Expansions

This module derives the telescoping window-sum decompositions and contiguous link-word count
expansions for the first and second Zagreb connection indices $ZC_1(PC_n)$ and $ZC_2(PC_n)$ of
polyomino chains under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_12389.zc1Chain_eq_take_two_add_sum_g1_getD`,
  `Papers.arxiv_2405_12389.zc1Chain_eq_take_two_add_sum_g1`,
  `Papers.arxiv_2405_12389.zc1Chain_ofFn`: telescoping window expansions of $ZC_1(PC_n)$
  ($n \ge 4$).
* `Papers.arxiv_2405_12389.zc2Chain_eq_take_three_add_sum_g2_getD`,
  `Papers.arxiv_2405_12389.zc2Chain_eq_take_three_add_sum_g2`,
  `Papers.arxiv_2405_12389.zc2Chain_ofFn`: telescoping window expansions of $ZC_2(PC_n)$
  ($n \ge 5$).
* `Papers.arxiv_2405_12389.tripleCount`, `Papers.arxiv_2405_12389.quadCount`,
  `Papers.arxiv_2405_12389.zc1Chain_eq_take_two_add_tripleCount`,
  `Papers.arxiv_2405_12389.zc2Chain_eq_take_three_add_quadCount`: contiguous link-word count
  expansions (Eqs. `\label{szc}` and `\label{szc1}`).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Proof of Theorem `\label{t12}` (`L494–499`), Eq. `\label{szc}` (`L497`):
    `tripleCount`, `zc1Chain_eq_take_two_add_tripleCount`.
  * Section 2, Proof of Theorem `\label{t13}` (`L586–592`), Eq. `\label{szc1}` (`L590`):
    `quadCount`, `zc2Chain_eq_take_three_add_quadCount`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### Telescoping Window Sums and Contiguous Word-Count Expansions -/

private lemma exists_eq_append_two_of_two_le_length {α : Type*} (xs : List α)
    (h : 2 ≤ xs.length) : ∃ pre a b, xs = pre ++ [a, b] := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ys b _ =>
    induction ys using List.reverseRecOn with
    | nil => simp at h
    | append_singleton pre a _ => exact ⟨pre, a, b, by simp⟩

private lemma exists_eq_append_three_of_three_le_length {α : Type*} (xs : List α)
    (h : 3 ≤ xs.length) : ∃ pre a b c, xs = pre ++ [a, b, c] := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ys c _ =>
    obtain ⟨pre, a, b, rfl⟩ := exists_eq_append_two_of_two_le_length ys (by simp at h; omega)
    exact ⟨pre, a, b, c, by simp⟩

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- Telescoping window expansion of $ZC_1(PC_n)$ using default-indexed link access ($n \ge 4$). -/
theorem zc1Chain_eq_take_two_add_sum_g1_getD (links : List LinkType) (h : 2 ≤ links.length) :
    zc1Chain links =
      zc1Chain (links.take 2) +
        ∑ j ∈ Finset.range (links.length - 2),
          g1 (links.getD j .one) (links.getD (j + 1) .one) (links.getD (j + 2) .one) := by
  induction links using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ls c ih =>
    by_cases hls : 2 ≤ ls.length
    · obtain ⟨pre, a, b, rfl⟩ := exists_eq_append_two_of_two_le_length ls hls
      have htake : (pre ++ [a, b] ++ [c]).take 2 = (pre ++ [a, b]).take 2 := by
        rw [List.take_append_of_le_length (by simp)]
      have hstep : pre ++ [a, b] ++ [c] = pre ++ [a, b, c] := by simp
      have hsub1 : (pre ++ [a, b]).length - 2 = pre.length := by simp
      have hsub2 : (pre ++ [a, b] ++ [c]).length - 2 = pre.length + 1 := by simp
      rw [hstep, zc1Chain_append, ← hstep, ih hls, htake, hsub1, hsub2,
        Finset.sum_range_succ, ← Nat.add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [list_getD_append_left (pre ++ [a, b]) [c] .one (by simp; omega),
          list_getD_append_left (pre ++ [a, b]) [c] .one (by simp; omega),
          list_getD_append_left (pre ++ [a, b]) [c] .one (by simp; omega)]
      · rw [hstep, list_getD_append_right pre [a, b, c] .one (by simp),
          list_getD_append_right pre [a, b, c] .one (by simp),
          list_getD_append_right pre [a, b, c] .one (by simp)]
        simp
    · have hlen1 : (ls ++ [c]).length = 2 := by simp at h ⊢; omega
      rw [List.take_of_length_le (by omega), hlen1]
      simp

private lemma list_ofFn_getD_lt {k : ℕ} (f : Fin k → LinkType) (i : ℕ) (hi : i < k) :
    (List.ofFn f).getD i .one = f ⟨i, hi⟩ := by
  have hlen : (List.ofFn f).length = k := List.length_ofFn
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < (List.ofFn f).length)]

/-- Telescoping window expansion of $ZC_1(PC_n)$ over `Fin (links.length - 2)` ($n \ge 4$). -/
theorem zc1Chain_eq_take_two_add_sum_g1 (links : List LinkType) (h : 2 ≤ links.length) :
    zc1Chain links =
      zc1Chain (links.take 2) +
        ∑ j : Fin (links.length - 2),
          g1 (links[j.1]'(by omega)) (links[j.1 + 1]'(by omega))
            (links[j.1 + 2]'(by omega)) := by
  rw [zc1Chain_eq_take_two_add_sum_g1_getD links h, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.1 < links.length),
    List.getElem?_eq_getElem (by omega : j.1 + 1 < links.length),
    List.getElem?_eq_getElem (by omega : j.1 + 2 < links.length)]

/-- Telescoping window expansion of $ZC_1$ on `List.ofFn f` ($k \ge 2$). -/
theorem zc1Chain_ofFn {k : ℕ} (hk : 2 ≤ k) (f : Fin k → LinkType) :
    zc1Chain (List.ofFn f) =
      zc1Chain [f ⟨0, by omega⟩, f ⟨1, by omega⟩] +
        ∑ j : Fin (k - 2),
          g1 (f ⟨j.1, by omega⟩) (f ⟨j.1 + 1, by omega⟩) (f ⟨j.1 + 2, by omega⟩) := by
  have hlen : (List.ofFn f).length = k := List.length_ofFn
  rw [zc1Chain_eq_take_two_add_sum_g1_getD (List.ofFn f) (by omega), hlen,
    ← Fin.sum_univ_eq_sum_range]
  have htake : (List.ofFn f).take 2 = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
    apply List.ext_getElem
    · simp [hlen, hk]
    · intro i hi1 _
      simp only [List.length_take, hlen, Nat.min_eq_left hk] at hi1
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  rw [htake]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [list_ofFn_getD_lt f j.1 (by omega), list_ofFn_getD_lt f (j.1 + 1) (by omega),
    list_ofFn_getD_lt f (j.1 + 2) (by omega)]

/-- Telescoping window expansion of $ZC_2(PC_n)$ using default-indexed link access ($n \ge 5$). -/
theorem zc2Chain_eq_take_three_add_sum_g2_getD (links : List LinkType) (h : 3 ≤ links.length) :
    zc2Chain links =
      zc2Chain (links.take 3) +
        ∑ j ∈ Finset.range (links.length - 3),
          g2 (links.getD j .one) (links.getD (j + 1) .one)
            (links.getD (j + 2) .one) (links.getD (j + 3) .one) := by
  induction links using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ls d ih =>
    by_cases hls : 3 ≤ ls.length
    · obtain ⟨pre, a, b, c, rfl⟩ := exists_eq_append_three_of_three_le_length ls hls
      have htake : (pre ++ [a, b, c] ++ [d]).take 3 = (pre ++ [a, b, c]).take 3 := by
        rw [List.take_append_of_le_length (by simp)]
      have hstep : pre ++ [a, b, c] ++ [d] = pre ++ [a, b, c, d] := by simp
      have hsub1 : (pre ++ [a, b, c]).length - 3 = pre.length := by simp
      have hsub2 : (pre ++ [a, b, c] ++ [d]).length - 3 = pre.length + 1 := by simp
      rw [hstep, zc2Chain_append, ← hstep, ih hls, htake, hsub1, hsub2,
        Finset.sum_range_succ, ← Nat.add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [list_getD_append_left (pre ++ [a, b, c]) [d] .one (by simp; omega),
          list_getD_append_left (pre ++ [a, b, c]) [d] .one (by simp; omega),
          list_getD_append_left (pre ++ [a, b, c]) [d] .one (by simp; omega),
          list_getD_append_left (pre ++ [a, b, c]) [d] .one (by simp; omega)]
      · rw [hstep, list_getD_append_right pre [a, b, c, d] .one (by simp),
          list_getD_append_right pre [a, b, c, d] .one (by simp),
          list_getD_append_right pre [a, b, c, d] .one (by simp),
          list_getD_append_right pre [a, b, c, d] .one (by simp)]
        simp
    · have hlen1 : (ls ++ [d]).length = 3 := by simp at h ⊢; omega
      rw [List.take_of_length_le (by omega), hlen1]
      simp

/-- Telescoping window expansion of $ZC_2(PC_n)$ over `Fin (links.length - 3)` ($n \ge 5$). -/
theorem zc2Chain_eq_take_three_add_sum_g2 (links : List LinkType) (h : 3 ≤ links.length) :
    zc2Chain links =
      zc2Chain (links.take 3) +
        ∑ j : Fin (links.length - 3),
          g2 (links[j.1]'(by omega)) (links[j.1 + 1]'(by omega))
            (links[j.1 + 2]'(by omega)) (links[j.1 + 3]'(by omega)) := by
  rw [zc2Chain_eq_take_three_add_sum_g2_getD links h, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.1 < links.length),
    List.getElem?_eq_getElem (by omega : j.1 + 1 < links.length),
    List.getElem?_eq_getElem (by omega : j.1 + 2 < links.length),
    List.getElem?_eq_getElem (by omega : j.1 + 3 < links.length)]

/-- Telescoping window expansion of $ZC_2$ on `List.ofFn f` ($k \ge 3$). -/
theorem zc2Chain_ofFn {k : ℕ} (hk : 3 ≤ k) (f : Fin k → LinkType) :
    zc2Chain (List.ofFn f) =
      zc2Chain [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩] +
        ∑ j : Fin (k - 3),
          g2 (f ⟨j.1, by omega⟩) (f ⟨j.1 + 1, by omega⟩)
            (f ⟨j.1 + 2, by omega⟩) (f ⟨j.1 + 3, by omega⟩) := by
  have hlen : (List.ofFn f).length = k := List.length_ofFn
  rw [zc2Chain_eq_take_three_add_sum_g2_getD (List.ofFn f) (by omega), hlen,
    ← Fin.sum_univ_eq_sum_range]
  have htake :
      (List.ofFn f).take 3 = [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩] := by
    apply List.ext_getElem
    · simp [hlen, hk]
    · intro i hi1 _
      simp only [List.length_take, hlen, Nat.min_eq_left hk] at hi1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp
  rw [htake]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [list_ofFn_getD_lt f j.1 (by omega), list_ofFn_getD_lt f (j.1 + 1) (by omega),
    list_ofFn_getD_lt f (j.1 + 2) (by omega), list_ofFn_getD_lt f (j.1 + 3) (by omega)]

/-- Number of contiguous 3-link windows `(a, b, c)` in `links` ($X_{a,b,c}$). -/
def tripleCount (links : List LinkType) (a b c : LinkType) : ℕ :=
  ((Finset.range (links.length - 2)).filter fun j ↦
    links.getD j .one = a ∧ links.getD (j + 1) .one = b ∧ links.getD (j + 2) .one = c).card

/-- Unfolding lemma for `tripleCount`. -/
theorem tripleCount_def (links : List LinkType) (a b c : LinkType) :
    tripleCount links a b c =
      ((Finset.range (links.length - 2)).filter fun j ↦
        links.getD j .one = a ∧ links.getD (j + 1) .one = b ∧
          links.getD (j + 2) .one = c).card := by
  unfold tripleCount; rfl

/-- Number of contiguous 4-link windows `(a, b, c, d)` in `links` ($X_{a,b,c,d}$). -/
def quadCount (links : List LinkType) (a b c d : LinkType) : ℕ :=
  ((Finset.range (links.length - 3)).filter fun j ↦
    links.getD j .one = a ∧ links.getD (j + 1) .one = b ∧
      links.getD (j + 2) .one = c ∧ links.getD (j + 3) .one = d).card

/-- Unfolding lemma for `quadCount`. -/
theorem quadCount_def (links : List LinkType) (a b c d : LinkType) :
    quadCount links a b c d =
      ((Finset.range (links.length - 3)).filter fun j ↦
        links.getD j .one = a ∧ links.getD (j + 1) .one = b ∧
          links.getD (j + 2) .one = c ∧ links.getD (j + 3) .one = d).card := by
  unfold quadCount; rfl

private lemma sum_linkType (f : LinkType → ℕ) : (∑ a : LinkType, f a) = f .one + f .two := by
  have huniv : (Finset.univ : Finset LinkType) = {.one, .two} := by
    ext x; cases x <;> simp
  rw [huniv, Finset.sum_pair (by decide)]

private lemma g1_eq_sum_triple (a b c : LinkType) :
    g1 a b c =
      ∑ x : LinkType × LinkType × LinkType,
        g1 x.1 x.2.1 x.2.2 * (if a = x.1 ∧ b = x.2.1 ∧ c = x.2.2 then 1 else 0) := by
  simp only [Fintype.sum_prod_type, sum_linkType]
  cases a <;> cases b <;> cases c <;> simp

private lemma g2_eq_sum_quad (a b c d : LinkType) :
    g2 a b c d =
      ∑ x : LinkType × LinkType × LinkType × LinkType,
        g2 x.1 x.2.1 x.2.2.1 x.2.2.2 *
          (if a = x.1 ∧ b = x.2.1 ∧ c = x.2.2.1 ∧ d = x.2.2.2 then 1 else 0) := by
  simp only [Fintype.sum_prod_type, sum_linkType]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- Contiguous 3-link word-count expansion for $ZC_1(PC_n)$ ($n \ge 4$). -/
theorem zc1Chain_eq_take_two_add_tripleCount (links : List LinkType) (h : 2 ≤ links.length) :
    zc1Chain links =
      zc1Chain (links.take 2) +
        ∑ x : LinkType × LinkType × LinkType,
          g1 x.1 x.2.1 x.2.2 * tripleCount links x.1 x.2.1 x.2.2 := by
  rw [zc1Chain_eq_take_two_add_sum_g1_getD links h]
  refine congrArg (zc1Chain (links.take 2) + ·) ?_
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ g1_eq_sum_triple _ _ _) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, tripleCount_def]

/-- Contiguous 4-link word-count expansion for $ZC_2(PC_n)$ ($n \ge 5$). -/
theorem zc2Chain_eq_take_three_add_quadCount (links : List LinkType) (h : 3 ≤ links.length) :
    zc2Chain links =
      zc2Chain (links.take 3) +
        ∑ x : LinkType × LinkType × LinkType × LinkType,
          g2 x.1 x.2.1 x.2.2.1 x.2.2.2 * quadCount links x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [zc2Chain_eq_take_three_add_sum_g2_getD links h]
  refine congrArg (zc2Chain (links.take 3) + ·) ?_
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ g2_eq_sum_quad _ _ _ _) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, quadCount_def]

end Papers.arxiv_2405_12389
