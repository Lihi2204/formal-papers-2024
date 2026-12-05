module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyros Angelopoulos, Christoph Dürr, Alex
   Elenter, Georgii Melidi, "Scenario-Based Robust Optimization of Tree Structures",
   arXiv:2408.11422, https://arxiv.org/abs/2408.11422. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11422.FairnessBSTDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fairness BST Bounds: Gap-Tree Embedding and Lemma 12 with Tightness

This module formalizes the gap-tree embedding, Lemma 12 (`\label{lemma:smallest.alpha}`,
`main.tex:612-621`), and its exact tightness on the worst-case string `1 0^a 1^{b-1}`
(`main.tex:620`) for Angelopoulos, Dürr, Elenter, and Melidi (`arXiv:2408.11422`).

## Main results

* `exists_zero_subRegret_tree`: every subinterval admits a zero-regret BST for either scenario.
* `optBSTCostNat_zeroFreq`, `optBSTCostNat_oneFreq`: exact optimal scenario costs `OPT(a), OPT(b)`.
* `exists_zero_oneRegret_tree_le`: **Lemma 12**, constructing a
  zero-`1`-regret BST with `0`-regret at most `a * ⌊log₂(b + 2)⌋`.
* `lemma12_sharp_lower_bound`: exact tightness on `1 0^a 1^{b-1}` (`main.tex:620`).
-/

public section

namespace Papers.arxiv_2408_11422

open Finset
open Cslib.DataStructure.SearchTree
open Cslib.Algorithms.Lean.OptimalBST

/-! ## Gap-Tree Embedding, Selective Extra Leaves, and Lemma 12 -/

/-- Depth (number of internal ancestors) of the external gap `g` (`i ≤ g ≤ j`) in an
`IsBST i j t`. -/
private def nilDepth (g : ℕ) : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node r l rTree => 1 + if g < r then nilDepth g l else nilDepth g rTree

/-- Embed a BST `T` on ranks `1, …, b` into `(lo, hi]` by sending rank `q` to `pos q` and placing
an optimal complete BST in each of the `b + 1` external gaps. -/
private def embedGapBST (pos : ℕ → ℕ) (b lo hi : ℕ) (i : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil =>
    buildCompleteBST (if i = 0 then lo else pos i) (if i = b then hi else pos (i + 1) - 1)
  | .node q l r =>
    .node (pos q) (embedGapBST pos b lo hi i l) (embedGapBST pos b lo hi q r)

private theorem embedGapBST_spec (pos : ℕ → ℕ) (b lo hi : ℕ)
    (hlo_hi : lo ≤ hi)
    (hpos_lo : ∀ q, 1 ≤ q → q ≤ b → lo < pos q)
    (hpos_hi : ∀ q, 1 ≤ q → q ≤ b → pos q ≤ hi)
    (hpos_mono : ∀ q₁ q₂, 1 ≤ q₁ → q₁ < q₂ → q₂ ≤ b → pos q₁ < pos q₂) :
    ∀ {i j : ℕ} {T : BinaryTree ℕ}, IsBST i j T → j ≤ b →
      let gLo (g : ℕ) := if g = 0 then lo else pos g
      let gHi (g : ℕ) := if g = b then hi else pos (g + 1) - 1
      IsBST (gLo i) (gHi j) (embedGapBST pos b lo hi i T) ∧
      (∀ q, i < q → q ≤ j → searchVisits (pos q) (embedGapBST pos b lo hi i T) = searchVisits q T) ∧
      (∀ g x, i ≤ g → g ≤ j → gLo g < x → x ≤ gHi g →
        searchVisits x (embedGapBST pos b lo hi i T) =
          nilDepth g T + searchVisits x (buildCompleteBST (gLo g) (gHi g))) := by
  intro i j T hT hjb
  induction hT with
  | nil a =>
    dsimp only [embedGapBST, nilDepth]
    have hgle : (if a = 0 then lo else pos a) ≤ (if a = b then hi else pos (a + 1) - 1) := by
      by_cases ha0 : a = 0 <;> by_cases hab : a = b
      · subst ha0; simp only [↓reduceIte, hab.symm, hlo_hi]
      · subst ha0; simp only [↓reduceIte, hab, zero_add]
        have := hpos_lo 1 (by omega) (by omega); omega
      · subst hab; simp only [↓reduceIte, ha0]
        exact hpos_hi a (by omega) le_rfl
      · simp only [ha0, hab, ↓reduceIte]
        have := hpos_mono a (a + 1) (by omega) (by omega) (by omega); omega
    refine ⟨buildCompleteBST_isBST hgle, fun q h1 h2 => by omega, fun g x hg1 hg2 hx1 hx2 => ?_⟩
    have hga : g = a := by omega
    subst hga
    simp
  | @node i j q l r hiq hqj hl hr ihl ihr =>
    dsimp only [embedGapBST]
    obtain ⟨hbl, hvl, hgl⟩ := ihl (by omega)
    obtain ⟨hbr, hvr, hgr⟩ := ihr hjb
    have hq_lo : (if i = 0 then lo else pos i) < pos q := by
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]; exact hpos_lo q (by omega) (by omega)
      · simp only [hi0, ↓reduceIte]; exact hpos_mono i q (by omega) hiq (by omega)
    have hq_hi : pos q ≤ (if j = b then hi else pos (j + 1) - 1) := by
      by_cases hjb' : j = b
      · simp only [hjb', ↓reduceIte]; exact hpos_hi q (by omega) (by omega)
      · simp only [hjb', ↓reduceIte]
        have := hpos_mono q (j + 1) (by omega) (by omega) (by omega); omega
    have hbl' : IsBST (if i = 0 then lo else pos i) (pos q - 1) (embedGapBST pos b lo hi i l) := by
      have hne : q - 1 ≠ b := by omega
      have hadd : q - 1 + 1 = q := by omega
      simpa [hne, hadd] using hbl
    have hbr' : IsBST (pos q) (if j = b then hi else pos (j + 1) - 1)
        (embedGapBST pos b lo hi q r) := by
      have hne : q ≠ 0 := by omega
      simpa [hne] using hbr
    refine ⟨.node hq_lo hq_hi hbl' hbr', fun p hp1 hp2 => ?_, fun g x hg1 hg2 hx1 hx2 => ?_⟩
    · simp only [searchVisits]
      by_cases hpq : p < q
      · have hlt : pos p < pos q := hpos_mono p q (by omega) hpq (by omega)
        simp only [ite_eq_left hlt, ite_eq_left hpq, hvl p hp1 (by omega)]
      · by_cases hqp : q < p
        · have hgt : pos q < pos p := hpos_mono q p (by omega) hqp (by omega)
          simp only [ite_eq_right (by omega : ¬ pos p < pos q), ite_eq_left hgt,
            ite_eq_right hpq, ite_eq_left hqp, hvr p hqp hp2]
        · have heq : p = q := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte]
    · simp only [searchVisits, nilDepth]
      by_cases hgq : g < q
      · have hxlt : x < pos q := by
          have hgne : g ≠ b := by omega
          simp only [hgne, ↓reduceIte] at hx2
          by_cases hgp1 : g + 1 = q
          · rw [hgp1] at hx2; omega
          · have := hpos_mono (g + 1) q (by omega) (by omega) (by omega); omega
        simp only [ite_eq_left hxlt, ite_eq_left hgq]
        have h1 := hgl g x hg1 (by omega) hx1 hx2
        dsimp only at h1 ⊢; omega
      · have hxgt : pos q < x := by
          have hgne : g ≠ 0 := by omega
          simp only [hgne, ↓reduceIte] at hx1
          by_cases hqg : q = g
          · rw [← hqg] at hx1; exact hx1
          · have := hpos_mono q g (by omega) (by omega) (by omega); omega
        simp only [ite_eq_right (by omega : ¬ x < pos q), ite_eq_left hxgt, ite_eq_right hgq]
        have h1 := hgr g x (by omega) hg2 hx1 hx2
        dsimp only at h1 ⊢; omega

/-- Number of slots `u ∈ [start, start + len)` with `extra u = true`. -/
private def countExtra (extra : ℕ → Bool) (start len : ℕ) : ℕ :=
  ∑ u ∈ range len, if extra (start + u) then 1 else 0

private theorem countExtra_le (extra : ℕ → Bool) (start len : ℕ) :
    countExtra extra start len ≤ len := by
  unfold countExtra
  calc
    ∑ u ∈ range len, (if extra (start + u) then 1 else 0)
        ≤ ∑ _u ∈ range len, 1 := Finset.sum_le_sum fun u _ => by split_ifs <;> omega
    _ = len := by simp

private theorem countExtra_add (extra : ℕ → Bool) (start a b : ℕ) :
    countExtra extra start (a + b) = countExtra extra start a + countExtra extra (start + a) b := by
  unfold countExtra
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun u _ => by rw [Nat.add_assoc]

/-- Perfect binary tree of height `h` on `2^h - 1` base keys with optional extra leaf attached at
each of the `2^h` bottom slots where `extra u = true`. -/
private def buildExtraLeavesTree (extra : ℕ → Bool) : ℕ → ℕ → ℕ → BinaryTree ℕ
  | 0, start, lo => if extra start then .node (lo + 1) .nil .nil else .nil
  | h + 1, start, lo =>
    let leftK := (2 ^ h - 1) + countExtra extra start (2 ^ h)
    let r := lo + leftK + 1
    .node r (buildExtraLeavesTree extra h start lo)
      (buildExtraLeavesTree extra h (start + 2 ^ h) r)

private theorem buildExtraLeavesTree_spec (extra : ℕ → Bool) :
    ∀ h start lo : ℕ,
      let hi := lo + (2 ^ h - 1) + countExtra extra start (2 ^ h)
      let T := buildExtraLeavesTree extra h start lo
      IsBST lo hi T ∧
      (∑ x ∈ Ioc lo hi, searchVisits x T =
        uniformOptBSTCost (2 ^ h - 1 + countExtra extra start (2 ^ h))) ∧
      (∀ g, lo ≤ g → g ≤ hi → nilDepth g T ≤ h + 1) ∧
      (∀ v, v < 2 ^ h → extra (start + v) = false →
        nilDepth (lo + v + countExtra extra start v) T = h) := by
  intro h
  induction h with
  | zero =>
    intro start lo
    dsimp only [buildExtraLeavesTree, countExtra]
    simp only [pow_zero, range_one, sum_singleton, add_zero, Nat.sub_self]
    by_cases he : extra start = true
    · simp only [he, ↓reduceIte]
      refine ⟨.node (by omega) (by omega) (.nil lo) (.nil (lo + 1)), ?_, ?_, ?_⟩
      · have hio : Ioc lo (lo + 0 + 1) = {lo + 1} := by
          ext x; simp only [mem_Ioc, mem_singleton]; omega
        have hu1 : uniformOptBSTCost 1 = 1 := by decide
        rw [hio, Finset.sum_singleton]
        simp [searchVisits, hu1]
      · intro g hg1 hg2
        simp [nilDepth]
      · intro v hv hfalse
        have hv0 : v = 0 := by omega
        subst hv0
        simp [he] at hfalse
    · simp only [he]
      refine ⟨.nil lo, by simp [uniformOptBSTCost_zero], fun g _ _ => by simp [nilDepth],
        fun v _ _ => by simp [nilDepth]⟩
  | succ h ih =>
    intro start lo
    dsimp only [buildExtraLeavesTree]
    set leftK := (2 ^ h - 1) + countExtra extra start (2 ^ h)
    set rightK := (2 ^ h - 1) + countExtra extra (start + 2 ^ h) (2 ^ h)
    set r := lo + leftK + 1
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
    have hce_split : countExtra extra start (2 ^ (h + 1)) =
        countExtra extra start (2 ^ h) + countExtra extra (start + 2 ^ h) (2 ^ h) := by
      rw [hpow]; exact countExtra_add extra start (2 ^ h) (2 ^ h)
    have hhi_eq : lo + (2 ^ (h + 1) - 1) + countExtra extra start (2 ^ (h + 1)) = r + rightK := by
      omega
    obtain ⟨hbl, hcl, hdl, hel⟩ := ih start lo
    obtain ⟨hbr, hcr, hdr, her⟩ := ih (start + 2 ^ h) r
    have hbl' : IsBST lo (r - 1) (buildExtraLeavesTree extra h start lo) := by
      have : r - 1 = lo + (2 ^ h - 1) + countExtra extra start (2 ^ h) := by omega
      rwa [this]
    have hbr' : IsBST r (lo + (2 ^ (h + 1) - 1) + countExtra extra start (2 ^ (h + 1)))
        (buildExtraLeavesTree extra h (start + 2 ^ h) r) := by
      simpa [hhi_eq, rightK, Nat.add_assoc] using hbr
    refine ⟨.node (by omega) (by omega) hbl' hbr', ?_, ?_, ?_⟩
    · -- Cost sum
      have hhi_ge : r ≤ lo + (2 ^ (h + 1) - 1) + countExtra extra start (2 ^ (h + 1)) := by omega
      have hpart : Ioc lo (r + rightK) = Ioc lo (r - 1) ∪ ({r} ∪ Ioc r (r + rightK)) := by
        ext x; simp only [mem_Ioc, mem_union, mem_singleton]; omega
      have hdisj1 : Disjoint (Ioc lo (r - 1)) ({r} ∪ Ioc r (r + rightK)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_Ioc, mem_union, mem_singleton] at hx1 hx2; omega
      have hdisj2 : Disjoint ({r} : Finset ℕ) (Ioc r (r + rightK)) := by
        rw [Finset.disjoint_singleton_left, mem_Ioc]; omega
      rw [hhi_eq, hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hsum_l :
          ∑ x ∈ Ioc lo (r - 1), searchVisits x
              (.node r (buildExtraLeavesTree extra h start lo)
                (buildExtraLeavesTree extra h (start + 2 ^ h) r)) =
            leftK +
              ∑ x ∈ Ioc lo (r - 1), searchVisits x (buildExtraLeavesTree extra h start lo) := by
        have h1 : ∀ x ∈ Ioc lo (r - 1),
            searchVisits x (.node r (buildExtraLeavesTree extra h start lo)
              (buildExtraLeavesTree extra h (start + 2 ^ h) r)) =
              1 + searchVisits x (buildExtraLeavesTree extra h start lo) := by
          intro x hx; rw [mem_Ioc] at hx
          simp only [searchVisits, ite_eq_left (by omega : x < r)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
          smul_eq_mul, mul_one]
        congr 1; omega
      have hsum_r :
          ∑ x ∈ Ioc r (r + rightK), searchVisits x
              (.node r (buildExtraLeavesTree extra h start lo)
                (buildExtraLeavesTree extra h (start + 2 ^ h) r)) =
            rightK +
              ∑ x ∈ Ioc r (r + rightK),
                searchVisits x (buildExtraLeavesTree extra h (start + 2 ^ h) r) := by
        have h1 : ∀ x ∈ Ioc r (r + rightK),
            searchVisits x (.node r (buildExtraLeavesTree extra h start lo)
              (buildExtraLeavesTree extra h (start + 2 ^ h) r)) =
              1 + searchVisits x (buildExtraLeavesTree extra h (start + 2 ^ h) r) := by
          intro x hx; rw [mem_Ioc] at hx
          simp only [searchVisits, ite_eq_right (by omega : ¬ x < r),
            ite_eq_left (by omega : r < x)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
          smul_eq_mul, mul_one]
        congr 1; omega
      have hroot :
          searchVisits r (.node r (buildExtraLeavesTree extra h start lo)
            (buildExtraLeavesTree extra h (start + 2 ^ h) r)) = 1 := by simp [searchVisits]
      rw [hsum_l, hsum_r, hroot]
      have hcl' : ∑ x ∈ Ioc lo (r - 1), searchVisits x (buildExtraLeavesTree extra h start lo) =
          uniformOptBSTCost leftK := by
        simpa [show r - 1 = lo + (2 ^ h - 1) + countExtra extra start (2 ^ h) by omega,
          leftK] using hcl
      have hcr' : ∑ x ∈ Ioc r (r + rightK),
          searchVisits x (buildExtraLeavesTree extra h (start + 2 ^ h) r) =
          uniformOptBSTCost rightK := by
        simpa [rightK, Nat.add_assoc] using hcr
      rw [hcl', hcr']
      set c1 := countExtra extra start (2 ^ h)
      set c2 := countExtra extra (start + 2 ^ h) (2 ^ h)
      have hc1_le : c1 ≤ 2 ^ h := countExtra_le extra start (2 ^ h)
      have hc2_le : c2 ≤ 2 ^ h := countExtra_le extra (start + 2 ^ h) (2 ^ h)
      have h1 := uniformOptBSTCost_base_add h c1 hc1_le
      have h2 := uniformOptBSTCost_base_add h c2 hc2_le
      have h3 := uniformOptBSTCost_base_add (h + 1) (c1 + c2) (by omega)
      rw [hce_split]
      have hmul1 : h * 2 ^ h + h * 2 ^ h + 2 ^ (h + 1) = (h + 1) * 2 ^ (h + 1) := by
        rw [hpow]; ring
      have hmul2 : c1 * (h + 1) + c2 * (h + 1) + (c1 + c2) = (c1 + c2) * (h + 1 + 1) := by ring
      change leftK + uniformOptBSTCost (2 ^ h - 1 + c1) +
        (1 + (rightK + uniformOptBSTCost (2 ^ h - 1 + c2))) =
        uniformOptBSTCost (2 ^ (h + 1) - 1 + (c1 + c2))
      omega
    · -- All gap depths `≤ h + 2`
      intro g hg1 hg2
      simp only [nilDepth]
      by_cases hgr : g < r
      · rw [ite_eq_left hgr]
        have := hdl g hg1 (by omega); omega
      · rw [ite_eq_right hgr]
        have := hdr g (by omega) (by omega); omega
    · -- Empty slot gap depth `= h + 1`
      intro v hv hfalse
      simp only [nilDepth]
      by_cases hvh : v < 2 ^ h
      · have hce_le : countExtra extra start v ≤ countExtra extra start (2 ^ h) := by
          have : countExtra extra start (2 ^ h) =
              countExtra extra start v + countExtra extra (start + v) (2 ^ h - v) := by
            rw [← countExtra_add, Nat.add_sub_cancel' hvh.le]
          omega
        have hlt_r : lo + v + countExtra extra start v < r := by omega
        rw [ite_eq_left hlt_r, hel v hvh hfalse]; omega
      · set v' := v - 2 ^ h
        have hv_eq : v = 2 ^ h + v' := by omega
        have hge_r : ¬ lo + v + countExtra extra start v < r := by
          have hce_ge : countExtra extra start (2 ^ h) ≤ countExtra extra start v := by
            rw [hv_eq, countExtra_add]; omega
          omega
        rw [ite_eq_right hge_r]
        have hce_v : countExtra extra start v =
            countExtra extra start (2 ^ h) + countExtra extra (start + 2 ^ h) v' := by
          rw [hv_eq]; exact countExtra_add extra start (2 ^ h) v'
        have harg : lo + v + countExtra extra start v =
            r + v' + countExtra extra (start + 2 ^ h) v' := by omega
        rw [harg]
        have hfalse' : extra (start + 2 ^ h + v') = false := by
          rwa [Nat.add_assoc, ← hv_eq]
        rw [her v' (by omega) hfalse']; omega

/-- Sorted positions of all scenario-`b` keys in `(lo, hi]` for binary string `s`. -/
private def scenarioPosList (b : Bool) (s : List Bool) (lo hi : ℕ) : List ℕ :=
  ((Ioc lo hi).filter fun x => s.getD (x - 1) (!b) = b).sort (· ≤ ·)

private theorem scenarioPosList_spec (b : Bool) (s : List Bool) (lo hi : ℕ) :
    let L := scenarioPosList b s lo hi
    L.length = subCount b s lo hi ∧
    (∀ x, x ∈ L ↔ lo < x ∧ x ≤ hi ∧ s.getD (x - 1) (!b) = b) ∧
    L.Pairwise (· < ·) := by
  dsimp only [scenarioPosList]
  rw [subCount_eq_card]
  set S := (Ioc lo hi).filter fun x => s.getD (x - 1) (!b) = b
  refine ⟨Finset.length_sort (· ≤ ·), fun x => ?_, ?_⟩
  · rw [Finset.mem_sort, mem_filter, mem_Ioc]; tauto
  · have hnd := Finset.sort_nodup S (· ≤ ·)
    have hle := Finset.pairwise_sort S (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

/-- Partition of the complementary-scenario keys `(!b)` in `(lo, hi]` into the `m + 1` gaps
determined by `scenarioPosList b s lo hi`. -/
private theorem subCost_embedGapBST (b : Bool) (s : List Bool) {lo hi : ℕ}
    (hlo_hi : lo ≤ hi) (hhi_len : hi ≤ s.length)
    {T : BinaryTree ℕ} (hT : IsBST 0 (subCount b s lo hi) T) :
    let L := scenarioPosList b s lo hi
    let m := subCount b s lo hi
    let pos (q : ℕ) := L.getD (q - 1) 0
    let gLo (g : ℕ) := if g = 0 then lo else pos g
    let gHi (g : ℕ) := if g = m then hi else pos (g + 1) - 1
    let tree := embedGapBST pos m lo hi 0 T
    IsBST lo hi tree ∧
    (subCost b s lo hi tree = ∑ q ∈ Ioc 0 m, searchVisits q T) ∧
    (subCost (!b) s lo hi tree =
      ∑ g ∈ range (m + 1), (uniformOptBSTCost (gHi g - gLo g) + (gHi g - gLo g) * nilDepth g T)) ∧
    (∑ g ∈ range (m + 1), (gHi g - gLo g) = subCount (!b) s lo hi) := by
  dsimp only
  set L := scenarioPosList b s lo hi with hL_def
  set m := subCount b s lo hi with hm_def
  set pos : ℕ → ℕ := fun q => L.getD (q - 1) 0
  set gLo : ℕ → ℕ := fun g => if g = 0 then lo else pos g
  set gHi : ℕ → ℕ := fun g => if g = m then hi else pos (g + 1) - 1
  obtain ⟨hlen, hmem, hpair⟩ := scenarioPosList_spec b s lo hi
  rw [← hL_def, ← hm_def] at hlen
  rw [← hL_def] at hmem hpair
  have hpos_get : ∀ (q : ℕ) (_h1 : 1 ≤ q) (_h2 : q ≤ m), pos q = L[q - 1]'(by omega) := by
    intro q h1 h2
    dsimp only [pos]
    exact list_getD_eq_getElem L (q - 1) 0 (by omega)
  have hpos_mem : ∀ q, 1 ≤ q → q ≤ m →
      lo < pos q ∧ pos q ≤ hi ∧ s.getD (pos q - 1) (!b) = b := by
    intro q h1 h2
    rw [hpos_get q h1 h2]
    exact (hmem _).1 (List.getElem_mem _)
  have hpos_mono : ∀ q₁ q₂, 1 ≤ q₁ → q₁ < q₂ → q₂ ≤ m → pos q₁ < pos q₂ := by
    intro q₁ q₂ h1 hlt h2
    rw [hpos_get q₁ h1 (by omega), hpos_get q₂ (by omega) h2]
    exact List.pairwise_iff_getElem.1 hpair (q₁ - 1) (q₂ - 1) (by omega) (by omega) (by omega)
  obtain ⟨hbst, hvpos, hvgap⟩ := embedGapBST_spec pos m lo hi hlo_hi
    (fun q h1 h2 => (hpos_mem q h1 h2).1)
    (fun q h1 h2 => (hpos_mem q h1 h2).2.1)
    hpos_mono hT le_rfl
  have hbst' : IsBST lo hi (embedGapBST pos m lo hi 0 T) := by simpa using hbst
  -- First: `subCost b` equals `∑ q ∈ Ioc 0 m, searchVisits q T`.
  have hcost_b : subCost b s lo hi (embedGapBST pos m lo hi 0 T) =
      ∑ q ∈ Ioc 0 m, searchVisits q T := by
    rw [subCost_eq_sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun q _ => pos q)
      (fun q hq => by
        rw [mem_Ioc] at hq
        have hm := hpos_mem q (by omega) hq.2
        exact mem_filter.2 ⟨mem_Ioc.2 ⟨hm.1, hm.2.1⟩, hm.2.2⟩)
      (fun q1 hq1 q2 hq2 heq => by
        rw [mem_Ioc] at hq1 hq2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (hpos_mono q1 q2 (by omega) hlt hq2.2)) heq
        · exact (ne_of_gt (hpos_mono q2 q1 (by omega) hgt hq1.2)) heq)
      (fun x hx => by
        rw [mem_filter, mem_Ioc] at hx
        have hxin : x ∈ L := (hmem x).2 ⟨hx.1.1, hx.1.2, hx.2⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hxin
        refine ⟨idx + 1, mem_Ioc.2 ⟨Nat.succ_pos _, by omega⟩, ?_⟩
        rw [hpos_get (idx + 1) (by omega) (by omega)]
        simpa using hget)
      (fun q hq => by
        rw [mem_Ioc] at hq
        exact (hvpos q hq.1 hq.2).symm)
  -- Second: the `m + 1` gaps partition the `(!b)`-keys in `(lo, hi]`.
  have hgap_le : ∀ g, g ≤ m → gLo g ≤ gHi g := by
    intro g hg
    dsimp only [gLo, gHi]
    by_cases hg0 : g = 0 <;> by_cases hgm : g = m
    · rw [ite_eq_left hg0, ite_eq_left hgm]; exact hlo_hi
    · rw [ite_eq_left hg0, ite_eq_right hgm]
      have := (hpos_mem 1 (by omega) (by omega)).1; rw [hg0, zero_add]; omega
    · rw [ite_eq_right hg0, ite_eq_left hgm]
      exact (hpos_mem g (by omega) hg).2.1
    · rw [ite_eq_right hg0, ite_eq_right hgm]
      have := hpos_mono g (g + 1) (by omega) (by omega) (by omega); omega
  have hgap_disj :
      Set.PairwiseDisjoint (↑(range (m + 1)) : Set ℕ) (fun g => Ioc (gLo g) (gHi g)) := by
    intro g1 hg1 g2 hg2 hne
    rw [mem_coe, mem_range] at hg1 hg2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_Ioc] at hx1 hx2
    wlog hlt : g1 < g2 generalizing g1 g2
    · exact this hg2 hg1 hne.symm hx2 hx1 (by omega)
    have h1 : x < pos (g1 + 1) := by
      have : g1 ≠ m := by omega
      simp only [gHi, this, ↓reduceIte] at hx1; omega
    have h2 : pos g2 < x := by
      have : g2 ≠ 0 := by omega
      simp only [gLo, this, ↓reduceIte] at hx2; exact hx2.1
    by_cases heq : g1 + 1 = g2
    · rw [heq] at h1; omega
    · have := hpos_mono (g1 + 1) g2 (by omega) (by omega) (by omega); omega
  have hgap_biUnion :
      (range (m + 1)).biUnion (fun g => Ioc (gLo g) (gHi g)) =
        (Ioc lo hi).filter fun x => s.getD (x - 1) (!(!b)) = !b := by
    ext x
    simp only [mem_biUnion, mem_range, mem_Ioc, mem_filter]
    constructor
    · rintro ⟨g, hg, hx1, hx2⟩
      have hxlo : lo < x := by
        by_cases hg0 : g = 0
        · simpa [gLo, hg0] using hx1
        · simp only [gLo, hg0, ↓reduceIte] at hx1
          have := (hpos_mem g (by omega) (by omega)).1; omega
      have hxhi : x ≤ hi := by
        by_cases hgm : g = m
        · simpa [gHi, hgm] using hx2
        · simp only [gHi, hgm, ↓reduceIte] at hx2
          have := (hpos_mem (g + 1) (by omega) (by omega)).2.1; omega
      have hnotb : s.getD (x - 1) (!b) ≠ b := by
        intro hb
        have hxin : x ∈ L := (hmem x).2 ⟨hxlo, hxhi, hb⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hxin
        have hxp : x = pos (idx + 1) := by
          rw [hpos_get (idx + 1) (by omega) (by omega)]; simpa using hget.symm
        by_cases hle : idx + 1 ≤ g
        · have hg0 : g ≠ 0 := by omega
          simp only [gLo, hg0, ↓reduceIte] at hx1
          by_cases heq : idx + 1 = g
          · rw [heq] at hxp; omega
          · have := hpos_mono (idx + 1) g (by omega) (by omega) (by omega); omega
        · have hgm : g ≠ m := by omega
          simp only [gHi, hgm, ↓reduceIte] at hx2
          by_cases heq : g + 1 = idx + 1
          · rw [← heq] at hxp; omega
          · have := hpos_mono (g + 1) (idx + 1) (by omega) (by omega) (by omega); omega
      refine ⟨⟨hxlo, hxhi⟩, ?_⟩
      rw [list_getD_eq_getElem _ _ _ (by omega : x - 1 < s.length)] at hnotb ⊢
      cases hsx : s[x - 1] <;> cases b <;> simp_all
    · rintro ⟨⟨hxlo, hxhi⟩, hnb⟩
      have hnotb : ∀ q, 1 ≤ q → q ≤ m → x ≠ pos q := by
        intro q h1 h2 heq
        have h1' := (hpos_mem q h1 h2).2.2
        rw [← heq, list_getD_eq_getElem _ _ _ (by omega : x - 1 < s.length)] at h1'
        rw [list_getD_eq_getElem _ _ _ (by omega : x - 1 < s.length)] at hnb
        cases b <;> simp_all
      -- Let `g` be the number of elements in `L` strictly less than `x`.
      set g := ((Ioc 0 m).filter fun q => pos q < x).card
      have hgle : g ≤ m := by
        calc g ≤ (Ioc 0 m).card := card_filter_le _ _
          _ = m := by simp
      have hflt_eq : (Ioc 0 m).filter (fun q => pos q < x) = Ioc 0 g := by
        have hdown : ∀ q₁ q₂, 1 ≤ q₁ → q₁ < q₂ → q₂ ≤ m → pos q₂ < x → pos q₁ < x :=
          fun q₁ q₂ h1 hlt h2 hlt2 => lt_trans (hpos_mono q₁ q₂ h1 hlt h2) hlt2
        -- Standard downward-closed subset of `Ioc 0 m` of size `g` equals `Ioc 0 g`.
        have hsub : Ioc 0 g ⊆ (Ioc 0 m).filter (fun q => pos q < x) := by
          intro q hq
          rw [mem_Ioc] at hq
          by_contra hnot
          have hsub' : (Ioc 0 m).filter (fun r => pos r < x) ⊆ Ioc 0 (q - 1) := by
            intro r hr
            rw [mem_filter, mem_Ioc] at hr
            rw [mem_Ioc]
            refine ⟨hr.1.1, ?_⟩
            by_contra hge
            by_cases hrq : r = q
            · subst hrq; exact hnot (mem_filter.2 ⟨mem_Ioc.2 ⟨hq.1, by omega⟩, hr.2⟩)
            · exact hnot (mem_filter.2 ⟨mem_Ioc.2 ⟨hq.1, by omega⟩,
                hdown q r (by omega) (by omega) hr.1.2 hr.2⟩)
          have hc := card_le_card hsub'
          rw [Nat.card_Ioc] at hc
          omega
        exact (Finset.eq_of_subset_of_card_le hsub (by simp [g])).symm
      refine ⟨g, by omega, ?_, ?_⟩
      · by_cases hg0 : g = 0
        · simp [gLo, hg0, hxlo]
        · simp only [gLo, hg0, ↓reduceIte]
          have hmem_g : g ∈ (Ioc 0 m).filter (fun q => pos q < x) := by
            rw [hflt_eq, mem_Ioc]; omega
          exact (mem_filter.1 hmem_g).2
      · by_cases hgm : g = m
        · simp [gHi, hgm, hxhi]
        · simp only [gHi, hgm, ↓reduceIte]
          have hnot_gp1 : g + 1 ∉ (Ioc 0 m).filter (fun q => pos q < x) := by
            rw [hflt_eq, mem_Ioc]; omega
          have hge : x ≤ pos (g + 1) := by
            by_contra hlt
            exact hnot_gp1 (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩)
          have hne := hnotb (g + 1) (by omega) (by omega)
          omega
  -- Third: sum over the partition of gaps gives both `subCost (!b)` and `subCount (!b)`.
  have hcost_nb : subCost (!b) s lo hi (embedGapBST pos m lo hi 0 T) =
      ∑ g ∈ range (m + 1),
        (uniformOptBSTCost (gHi g - gLo g) + (gHi g - gLo g) * nilDepth g T) := by
    rw [subCost_eq_sum, ← Finset.sum_filter, ← hgap_biUnion, Finset.sum_biUnion hgap_disj]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [mem_range] at hg
    have hcongr : ∀ x ∈ Ioc (gLo g) (gHi g),
        searchVisits x (embedGapBST pos m lo hi 0 T) =
          nilDepth g T + searchVisits x (buildCompleteBST (gLo g) (gHi g)) := by
      intro x hx
      rw [mem_Ioc] at hx
      exact hvgap g x (Nat.zero_le g) (by omega) hx.1 hx.2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
      smul_eq_mul, buildCompleteBST_cost (hgap_le g (by omega))]
    omega
  have hcnt_nb : ∑ g ∈ range (m + 1), (gHi g - gLo g) = subCount (!b) s lo hi := by
    rw [subCount_eq_card, ← hgap_biUnion, Finset.card_biUnion hgap_disj]
    refine Finset.sum_congr rfl fun g _ => (Nat.card_Ioc _ _).symm
  exact ⟨hbst', hcost_b, hcost_nb, hcnt_nb⟩

/-- For every scenario `b ∈ {false, true}` and every subinterval `(lo, hi]` of `s`, there exists a
valid BST on `(lo, hi]` with zero scenario-`b` regret. -/
theorem exists_zero_subRegret_tree (b : Bool) (s : List Bool) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ s.length) :
    ∃ t : BinaryTree ℕ, IsBST lo hi t ∧ subRegret b s lo hi t = 0 := by
  let m := subCount b s lo hi
  let T := buildCompleteBST 0 m
  have hT := buildCompleteBST_isBST (Nat.zero_le m)
  obtain ⟨hbst, hcost, _, _⟩ := subCost_embedGapBST b s hlo hhi hT
  refine ⟨_, hbst, ?_⟩
  rw [subRegret_eq_sub, hcost, buildCompleteBST_cost (Nat.zero_le m), Nat.sub_zero, Nat.sub_self]

/-- On any binary string `s`, `optBSTCostNat (zeroFreq s) = OPT(a)`. -/
theorem optBSTCostNat_zeroFreq (s : List Bool) :
    optBSTCostNat (zeroFreq s) = uniformOptBSTCost (countZeros s) := by
  apply le_antisymm
  · obtain ⟨t, ht, hreg⟩ := exists_zero_subRegret_tree false s (Nat.zero_le _) le_rfl
    rw [subRegret_false_full, zeroRegret_eq_sub] at hreg
    have hle := uniformOptBSTCost_le_zeroCost s ht
    have hopt := optBSTCostNat_le_bstCostNat (zeroFreq s) ht
    change optBSTCostNat (zeroFreq s) ≤ zeroCost s t at hopt
    omega
  · rw [← bstCostNat_optBSTTreeNat (zeroFreq s)]
    exact uniformOptBSTCost_le_zeroCost s (isBST_optBSTTreeNat (zeroFreq s))

/-- On any binary string `s`, `optBSTCostNat (oneFreq s) = OPT(b)`. -/
theorem optBSTCostNat_oneFreq (s : List Bool) :
    optBSTCostNat (oneFreq s) = uniformOptBSTCost (countOnes s) := by
  apply le_antisymm
  · obtain ⟨t, ht, hreg⟩ := exists_zero_subRegret_tree true s (Nat.zero_le _) le_rfl
    rw [subRegret_true_full, oneRegret_eq_sub] at hreg
    have hle := uniformOptBSTCost_le_oneCost s ht
    have hopt := optBSTCostNat_le_bstCostNat (oneFreq s) ht
    change optBSTCostNat (oneFreq s) ≤ oneCost s t at hopt
    omega
  · rw [← bstCostNat_optBSTTreeNat (oneFreq s)]
    exact uniformOptBSTCost_le_oneCost s (isBST_optBSTTreeNat (oneFreq s))

/-- **Lemma 12** (`\label{lemma:smallest.alpha}`, `main.tex:612-621`): for every binary string `s`
with `a = countZeros s` and `b = countOnes s`, there exists a BST with zero `1`-regret and
`0`-regret at most `a * ⌊log₂(b + 2)⌋`. -/
theorem exists_zero_oneRegret_tree_le (s : List Bool) :
    ∃ t : BinaryTree ℕ, IsBST 0 s.length t ∧
      oneRegret s t = 0 ∧
      zeroRegret s t ≤ countZeros s * Nat.log 2 (countOnes s + 2) := by
  set a := countZeros s with ha_def
  set b := countOnes s with hb_def
  by_cases hb0 : b = 0
  · -- All keys are `0`-keys: `buildCompleteBST` has `0`-regret `0` and `1`-regret `0`.
    refine ⟨buildCompleteBST 0 s.length, buildCompleteBST_isBST (Nat.zero_le _), ?_, ?_⟩
    · have h1 : oneCost s (buildCompleteBST 0 s.length) = 0 := by
        rw [← subCost_true_full, subCost_eq_sum]
        refine Finset.sum_eq_zero fun x hx => ?_
        split_ifs with hsx
        · exfalso
          have hpos : 0 < subCount true s 0 s.length :=
            Finset.card_pos.2 ⟨x, mem_filter.2 ⟨hx, hsx⟩⟩
          rw [subCount_true_full] at hpos; omega
        · rfl
      rw [oneRegret_eq_sub, h1, ← hb_def, hb0, uniformOptBSTCost_zero]
    · have hlen : s.length = a := by have := countZeros_add_countOnes s; omega
      have h0 : zeroCost s (buildCompleteBST 0 s.length) = uniformOptBSTCost a := by
        rw [← subCost_false_full, subCost_eq_sum]
        have hall : ∀ x ∈ Ioc 0 s.length, s.getD (x - 1) true = false := by
          intro x hx
          by_contra hne
          have ht : s.getD (x - 1) false = true := by
            rw [mem_Ioc] at hx
            rw [list_getD_eq_getElem _ _ _ (by omega : x - 1 < s.length)] at hne ⊢
            cases hval : s[x - 1] <;> simp_all
          have hpos : 0 < subCount true s 0 s.length :=
            Finset.card_pos.2 ⟨x, mem_filter.2 ⟨hx, ht⟩⟩
          rw [subCount_true_full] at hpos; omega
        simp only [Bool.not_false]
        rw [Finset.sum_congr rfl fun x hx => ite_eq_left (hall x hx),
          buildCompleteBST_cost (Nat.zero_le _), Nat.sub_zero, hlen]
      rw [zeroRegret_eq_sub, ← ha_def, h0, Nat.sub_self]; exact Nat.zero_le _
  · -- `b ≥ 1`: let `d = ⌈log₂(b + 1)⌉ ≥ 1`, `h = d - 1`, `N = 2^h - 1`, `r = b - N ∈ [1, 2^h]`.
    set d := Nat.clog 2 (b + 1)
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) (b + 1)
      rw [show Nat.clog 2 (b + 1) = 0 from hd0, pow_zero] at hle
      omega
    set h := d - 1
    have hd_eq : h + 1 = d := by omega
    have hble : b + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (b + 1)
    have hbgt : 2 ^ h < b + 1 := by
      by_contra hge
      have hc : d ≤ h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
      omega
    have hpow_d : 2 ^ d = 2 ^ h + 2 ^ h := by rw [← hd_eq]; ring
    have hpow_h_pos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
    set N := 2 ^ h - 1
    set r := b - N
    have hb_eq : b = N + r := by omega
    have hr_bounds : 1 ≤ r ∧ r ≤ 2 ^ h := by omega
    set L := scenarioPosList true s 0 s.length
    set pos : ℕ → ℕ := fun q => L.getD (q - 1) 0
    set gLo : ℕ → ℕ := fun g => if g = 0 then 0 else pos g
    set gHi : ℕ → ℕ := fun g => if g = b then s.length else pos (g + 1) - 1
    set gapSz : ℕ → ℕ := fun g => gHi g - gLo g
    by_cases hcase : b ≤ 2 ^ d - 3
    · -- Case 2: `2^h ≤ b ≤ 2^d - 3`, so `r ≤ N - 1` and `⌊log₂(b + 2)⌋ = h = d - 1`.
      have hlog : Nat.log 2 (b + 2) = h := by
        refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2 ⟨by omega, ?_⟩
        rw [hd_eq]; omega
      -- Pick a gap `gStar ∈ range (b + 1)` maximizing `gapSz`.
      have hne_g : (range (b + 1)).Nonempty := ⟨0, mem_range.2 (Nat.succ_pos b)⟩
      obtain ⟨gStar, hgStar_mem, hgStar_max⟩ := exists_max_image (range (b + 1)) gapSz hne_g
      have hgStar_le : gStar ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hgStar_mem)
      -- Choose empty slot `j = max (gStar - r) ((gStar + 1) / 2)` and `k = gStar - j`.
      let j := max (gStar - r) ((gStar + 1) / 2)
      let k := gStar - j
      have hj_le_N : j ≤ N := by
        refine max_le (by omega) ?_
        have : r ≤ N - 1 := by omega
        omega
      have hj_le_g : j ≤ gStar := max_le (by omega) (by omega)
      have hk_le_j : k ≤ j := by
        have : (gStar + 1) / 2 ≤ j := le_max_right _ _
        omega
      have hk_le_r : k ≤ r := by
        have : gStar - r ≤ j := le_max_left _ _
        omega
      have hrk_le : j + (r - k) ≤ N := by
        have h1 : 2 * j ≤ N + gStar - r := by
          by_cases hcmp : gStar - r ≤ (gStar + 1) / 2
          · have hj_eq : j = (gStar + 1) / 2 := max_eq_right hcmp
            have : r ≤ N - 1 := by omega
            omega
          · have hj_eq : j = gStar - r := max_eq_left (by omega)
            omega
        omega
      let extra : ℕ → Bool := fun u => decide (u < k ∨ (j < u ∧ u ≤ j + (r - k)))
      have hextra_cnt : countExtra extra 0 (2 ^ h) = r := by
        unfold countExtra
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : ((range (2 ^ h)).filter fun u => extra (0 + u) = true) =
            range k ∪ Ioc j (j + (r - k)) := by
          ext u
          simp only [mem_filter, mem_range, zero_add, extra, decide_eq_true_eq, mem_union, mem_Ioc]
          omega
        rw [hfilt, Finset.card_union_of_disjoint]
        · rw [card_range, Nat.card_Ioc]; omega
        · rw [Finset.disjoint_left]
          intro u hu1 hu2
          rw [mem_range] at hu1; rw [mem_Ioc] at hu2; omega
      have hextra_j : countExtra extra 0 j = k := by
        unfold countExtra
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : ((range j).filter fun u => extra (0 + u) = true) = range k := by
          ext u
          simp only [mem_filter, mem_range, zero_add, extra, decide_eq_true_eq]
          omega
        rw [hfilt, card_range]
      have hextra_false : extra (0 + j) = false := by
        simp only [zero_add, extra, decide_eq_false_iff_not]; omega
      let T := buildExtraLeavesTree extra h 0 0
      obtain ⟨hT_bst, hT_cost, hT_dle, hT_empty⟩ := buildExtraLeavesTree_spec extra h 0 0
      have hT_bst' : IsBST 0 (subCount true s 0 s.length) T := by
        rw [subCount_true_full]
        simpa [hextra_cnt, N, ← hb_eq] using hT_bst
      obtain ⟨hbst, hcost1, hcost0, hcnt0⟩ :=
        subCost_embedGapBST true s (Nat.zero_le _) le_rfl hT_bst'
      dsimp only at hbst hcost1 hcost0 hcnt0
      rw [subCount_true_full, ← hb_def] at hbst hcost1 hcost0 hcnt0
      rw [Bool.not_true, subCount_false_full, ← ha_def] at hcnt0
      rw [Bool.not_true] at hcost0
      have ha_eq : ∑ g ∈ range (b + 1), gapSz g = a := hcnt0
      refine ⟨embedGapBST pos b 0 s.length 0 T, hbst, ?_, ?_⟩
      · rw [oneRegret_eq_sub, ← subCost_true_full, ← hb_def]
        have hT_cost' : ∑ q ∈ Ioc 0 b, searchVisits q T = uniformOptBSTCost b := by
          rw [hb_eq, ← hextra_cnt]
          simpa [T, N, Nat.zero_add] using hT_cost
        rw [hcost1, hT_cost', Nat.sub_self]
      · have hgStar_depth : nilDepth gStar T = h := by
          have h1 := hT_empty j (by omega) hextra_false
          rw [hextra_j, zero_add, show j + k = gStar by omega] at h1
          exact h1
        have hdepth_le : ∀ g ∈ range (b + 1), nilDepth g T ≤ h + 1 := fun g hg =>
          hT_dle g (Nat.zero_le _) (by rw [hextra_cnt]; have := mem_range.1 hg; omega)
        have hsum_depth :
            ∑ g ∈ range (b + 1), gapSz g * nilDepth g T ≤
              a * h + (a - gapSz gStar) := by
          have h1 :
              ∑ g ∈ range (b + 1), gapSz g * nilDepth g T =
                gapSz gStar * nilDepth gStar T +
                ∑ g ∈ (range (b + 1)).erase gStar, gapSz g * nilDepth g T :=
            (Finset.add_sum_erase _ _ hgStar_mem).symm
          have h2 :
              ∑ g ∈ (range (b + 1)).erase gStar, gapSz g * nilDepth g T ≤
                ∑ g ∈ (range (b + 1)).erase gStar, (gapSz g * h + gapSz g) := by
            refine Finset.sum_le_sum fun g hg => ?_
            have hdg := hdepth_le g (mem_of_mem_erase hg)
            calc
              gapSz g * nilDepth g T ≤ gapSz g * (h + 1) := Nat.mul_le_mul_left _ hdg
              _ = gapSz g * h + gapSz g := by ring
          rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
          have herase :
              gapSz gStar + ∑ g ∈ (range (b + 1)).erase gStar, gapSz g = a := by
            rw [Finset.add_sum_erase _ _ hgStar_mem, ha_eq]
          rw [h1, hgStar_depth]
          have hmul : gapSz gStar * h + (∑ g ∈ (range (b + 1)).erase gStar, gapSz g) * h =
              a * h := by
            rw [← Nat.add_mul, herase]
          omega
        have hsuper := uniformOptBSTCost_sum_ge (range (b + 1)) gapSz gStar hgStar_mem hgStar_max
        rw [ha_eq] at hsuper
        have hc0 : zeroCost s (embedGapBST pos b 0 s.length 0 T) =
            (∑ g ∈ range (b + 1), uniformOptBSTCost (gapSz g)) +
              ∑ g ∈ range (b + 1), gapSz g * nilDepth g T := by
          rw [← subCost_false_full, hcost0, Finset.sum_add_distrib]
        rw [zeroRegret_eq_sub, ← ha_def, hc0, hlog]
        omega
    · -- Case 1: `b = 2^d - 2` or `b = 2^d - 1`, so `⌊log₂(b + 2)⌋ = d = h + 1`.
      have hlog : Nat.log 2 (b + 2) = d := by
        refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2 ⟨by omega, ?_⟩
        have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        have h2d : 2 ≤ 2 ^ d := by
          have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
          simpa using this
        omega
      let extra : ℕ → Bool := fun u => decide (u < r)
      have hextra_cnt : countExtra extra 0 (2 ^ h) = r := by
        unfold countExtra
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : ((range (2 ^ h)).filter fun u => extra (0 + u) = true) = range r := by
          ext u
          simp only [mem_filter, mem_range, zero_add, extra, decide_eq_true_eq]
          omega
        rw [hfilt, card_range]
      let T := buildExtraLeavesTree extra h 0 0
      obtain ⟨hT_bst, hT_cost, hT_dle, _⟩ := buildExtraLeavesTree_spec extra h 0 0
      have hT_bst' : IsBST 0 (subCount true s 0 s.length) T := by
        rw [subCount_true_full]
        simpa [hextra_cnt, N, ← hb_eq] using hT_bst
      obtain ⟨hbst, hcost1, hcost0, hcnt0⟩ :=
        subCost_embedGapBST true s (Nat.zero_le _) le_rfl hT_bst'
      dsimp only at hbst hcost1 hcost0 hcnt0
      rw [subCount_true_full, ← hb_def] at hbst hcost1 hcost0 hcnt0
      rw [Bool.not_true, subCount_false_full, ← ha_def] at hcnt0
      rw [Bool.not_true] at hcost0
      have ha_eq : ∑ g ∈ range (b + 1), gapSz g = a := hcnt0
      refine ⟨embedGapBST pos b 0 s.length 0 T, hbst, ?_, ?_⟩
      · rw [oneRegret_eq_sub, ← subCost_true_full, ← hb_def]
        have hT_cost' : ∑ q ∈ Ioc 0 b, searchVisits q T = uniformOptBSTCost b := by
          rw [hb_eq, ← hextra_cnt]
          simpa [T, N, Nat.zero_add] using hT_cost
        rw [hcost1, hT_cost', Nat.sub_self]
      · have hne_g : (range (b + 1)).Nonempty := ⟨0, mem_range.2 (Nat.succ_pos b)⟩
        obtain ⟨gStar, hgStar_mem, hgStar_max⟩ := exists_max_image (range (b + 1)) gapSz hne_g
        have hsuper := uniformOptBSTCost_sum_ge (range (b + 1)) gapSz gStar hgStar_mem hgStar_max
        rw [ha_eq] at hsuper
        have hsum_depth : ∑ g ∈ range (b + 1), gapSz g * nilDepth g T ≤ a * d := by
          calc
            ∑ g ∈ range (b + 1), gapSz g * nilDepth g T
                ≤ ∑ g ∈ range (b + 1), gapSz g * d := by
                  refine Finset.sum_le_sum fun g hg => Nat.mul_le_mul_left _ ?_
                  have hle_d : nilDepth g T ≤ h + 1 :=
                    hT_dle g (Nat.zero_le _) (by rw [hextra_cnt]; have := mem_range.1 hg; omega)
                  omega
            _ = (∑ g ∈ range (b + 1), gapSz g) * d := (Finset.sum_mul _ _ _).symm
            _ = a * d := by rw [ha_eq]
        have hc0 : zeroCost s (embedGapBST pos b 0 s.length 0 T) =
            (∑ g ∈ range (b + 1), uniformOptBSTCost (gapSz g)) +
              ∑ g ∈ range (b + 1), gapSz g * nilDepth g T := by
          rw [← subCost_false_full, hcost0, Finset.sum_add_distrib]
        rw [zeroRegret_eq_sub, ← ha_def, hc0, hlog]
        omega

/-! ## Sharpness of Lemma 12 on `1 0^a 1^{b-1}` (`main.tex:620`) -/

/-- If the leftmost key `lo + 1` of an `IsBST lo hi t` lies strictly above level `c`, then fewer
than `2^(c - 1)` keys lie at exact level `c` (because the empty left subtree of `lo + 1` removes
at least one slot at level `c`). -/
private theorem card_searchVisits_eq_lt_of_leftmost_shallow {lo hi c : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hlo : lo < hi) (hlt : searchVisits (lo + 1) t < c) :
    ((Ioc lo hi).filter fun x => searchVisits x t = c).card < 2 ^ (c - 1) := by
  induction ht generalizing c with
  | nil _ => omega
  | @node lo_i hi_i r l rTree hlo_r hr_hi hl hr ihl _ =>
    have hc2 : 2 ≤ c := by
      have h1 := (searchVisits_bounds_of_isBST (.node hlo_r hr_hi hl hr)
        (by omega : lo_i < lo_i + 1) (by omega : lo_i + 1 ≤ hi_i)).1
      omega
    have hsub : ((Ioc lo_i hi_i).filter fun x => searchVisits x (.node r l rTree) = c) ⊆
        ((Ioc lo_i (r - 1)).filter fun x => searchVisits x l = c - 1) ∪
        ((Ioc r hi_i).filter fun x => searchVisits x rTree = c - 1) := by
      intro x hx
      simp only [mem_filter, mem_Ioc, mem_union] at hx ⊢
      by_cases hxr : x < r
      · left
        simp only [searchVisits, ite_eq_left hxr] at hx
        exact ⟨⟨hx.1.1, by omega⟩, by omega⟩
      · by_cases hrx : r < x
        · right
          simp only [searchVisits, ite_eq_right hxr, ite_eq_left hrx] at hx
          exact ⟨⟨hrx, hx.1.2⟩, by omega⟩
        · simp only [searchVisits, ite_eq_right hxr, ite_eq_right hrx] at hx
          omega
    have hcard_le := (card_le_card hsub).trans (card_union_le _ _)
    have hpow : 2 ^ (c - 1) = 2 ^ (c - 2) + 2 ^ (c - 2) := by
      have : c - 1 = (c - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    have hr_cap := card_searchVisits_eq_le hr (c - 1)
    rw [ite_eq_right (by omega : c - 1 ≠ 0)] at hr_cap
    have hcsub : c - 1 - 1 = c - 2 := by omega
    rw [hcsub] at hr_cap
    by_cases hreq : r = lo_i + 1
    · have hl_empty : Ioc lo_i (r - 1) = ∅ := by
        rw [hreq, Nat.add_sub_cancel, Ioc_self]
      rw [hl_empty, filter_empty, card_empty, zero_add] at hcard_le
      have hpos : 1 ≤ 2 ^ (c - 2) := Nat.one_le_pow (c - 2) 2 (by decide)
      omega
    · have hlt' : searchVisits (lo_i + 1) l < c - 1 := by
        simp only [searchVisits, ite_eq_left (by omega : lo_i + 1 < r)] at hlt
        omega
      have hl_lt := ihl (by omega) hlt'
      rw [hcsub] at hl_lt
      omega

/-- Descend a BST along the unique path to a contiguous key interval `(p, q]` until reaching the
first node `r₀ ∈ (p, q]`; every key in `(p, q]` inherits an additive depth shift equal to
`searchVisits r₀ t - 1`. -/
private theorem exists_interval_subtree {lo hi p q : ℕ} {t : BinaryTree ℕ}
    (ht : IsBST lo hi t) (hlo : lo ≤ p) (hpq : p < q) (hhi : q ≤ hi) :
    ∃ (lo' hi' r₀ shift : ℕ) (u : BinaryTree ℕ),
      IsBST lo' hi' u ∧ lo' ≤ p ∧ q ≤ hi' ∧ p < r₀ ∧ r₀ ≤ q ∧
      searchVisits r₀ t = shift + 1 ∧
      ∀ x, p < x → x ≤ q → searchVisits x t = shift + searchVisits x u := by
  induction ht with
  | nil _ => omega
  | @node lo_i hi_i r l rTree hlo_r hr_hi hl hr ihl ihr =>
    by_cases hrp : r ≤ p
    · obtain ⟨lo', hi', r₀, shift, u, hu, h1, h2, h3, h4, hr0, hvis⟩ := ihr hrp hhi
      refine ⟨lo', hi', r₀, shift + 1, u, hu, h1, h2, h3, h4, ?_, fun x hx1 hx2 => ?_⟩
      · simp only [searchVisits, ite_eq_right (by omega : ¬ r₀ < r),
          ite_eq_left (by omega : r < r₀), hr0]; omega
      · simp only [searchVisits, ite_eq_right (by omega : ¬ x < r),
          ite_eq_left (by omega : r < x), hvis x hx1 hx2]; omega
    · by_cases hqr : q < r
      · obtain ⟨lo', hi', r₀, shift, u, hu, h1, h2, h3, h4, hr0, hvis⟩ := ihl hlo (by omega)
        refine ⟨lo', hi', r₀, shift + 1, u, hu, h1, h2, h3, h4, ?_, fun x hx1 hx2 => ?_⟩
        · simp only [searchVisits, ite_eq_left (by omega : r₀ < r), hr0]; omega
        · simp only [searchVisits, ite_eq_left (by omega : x < r), hvis x hx1 hx2]; omega
      · refine ⟨lo_i, hi_i, r, 0, .node r l rTree, .node hlo_r hr_hi hl hr, hlo, hhi,
          by omega, by omega, by simp [searchVisits], fun _ _ _ => by simp⟩

/-- **Sharpness of Lemma 12** (`main.tex:620`): for all `a : ℕ` and `b ≥ 1`, every BST for
`s = 1 0^a 1^{b-1}` with zero `1`-regret has `0`-regret at least `a * ⌊log₂(b + 2)⌋`. -/
theorem lemma12_sharp_lower_bound (a b : ℕ) (hb : 1 ≤ b) :
    let s : List Bool := true :: (List.replicate a false ++ List.replicate (b - 1) true)
    ∀ t : BinaryTree ℕ, IsBST 0 s.length t → oneRegret s t = 0 →
      a * Nat.log 2 (b + 2) ≤ zeroRegret s t := by
  intro s t ht h1reg
  by_cases ha0 : a = 0
  · subst ha0; simp
  have hlen : s.length = a + b := by simp [s]; omega
  have ha_cnt : countZeros s = a := by
    simp [countZeros_eq_count, s, List.count_append, List.count_replicate]
  have hb_cnt : countOnes s = b := by
    simp [countOnes_eq_count, s, List.count_append, List.count_replicate]; omega
  have hget_zero : ∀ x, 1 < x → x ≤ a + 1 → s.getD (x - 1) true = false := by
    intro x hx1 hx2
    rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; omega)]
    have hidx : s[x - 1]'(by rw [hlen]; omega) = s[(x - 2) + 1]'(by rw [hlen]; omega) := by
      congr 1; omega
    rw [hidx]
    simp [s, List.getElem_append_left (show x - 2 < (List.replicate a false).length by simp; omega)]
  have hget_one_1 : s.getD 0 false = true := by simp [s]
  have hget_one_hi : ∀ x, a + 1 < x → x ≤ a + b → s.getD (x - 1) false = true := by
    intro x hx1 hx2
    rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; omega)]
    have hidx : s[x - 1]'(by rw [hlen]; omega) = s[(x - 2) + 1]'(by rw [hlen]; omega) := by
      congr 1; omega
    rw [hidx]
    simp [s, List.getElem_append_right
      (show (List.replicate a false).length ≤ x - 2 by simp; omega)]
  set S1 : Finset ℕ := (Ioc 0 s.length).filter fun x => s.getD (x - 1) false = true
  have hS1_card : S1.card = b := by
    rw [← hb_cnt, ← subCount_true_full s]; rfl
  have hS1_cost : ∑ x ∈ S1, searchVisits x t = uniformOptBSTCost S1.card := by
    have h1 := uniformOptBSTCost_le_oneCost s ht
    rw [oneRegret_eq_sub, hb_cnt] at h1reg
    rw [hb_cnt] at h1
    have hcost_eq : oneCost s t = ∑ x ∈ S1, searchVisits x t := by
      rw [← subCost_true_full, subCost_eq_sum]; simp only [Bool.not_true]
      rw [← Finset.sum_filter]
    rw [hS1_card, ← hcost_eq]; omega
  have hS1_cap : ∀ u, (S1.filter fun x => searchVisits x t ≤ u).card ≤ 2 ^ u - 1 := fun u =>
    (card_le_card (fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨(mem_filter.1 hx.1).1, hx.2⟩)).trans
      (card_searchVisits_le_two_pow_sub_one ht u)
  obtain ⟨hfull, hmax1⟩ := (sum_eq_uniformOptBSTCost_iff S1 (fun x => searchVisits x t) hS1_cap).1
    hS1_cost
  rw [hS1_card] at hfull hmax1
  set c := Nat.clog 2 (b + 1)
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have := Nat.le_pow_clog (by decide : 1 < 2) (b + 1)
    rw [show Nat.clog 2 (b + 1) = 0 by omega, pow_zero] at this; omega
  -- Every `0`-key (`x ∈ Ioc 1 (a + 1)`) has depth `≥ c` since levels `≤ c - 1` are full of `1`s.
  have hzero_ge_c : ∀ x, 1 < x → x ≤ a + 1 → c ≤ searchVisits x t := by
    intro x hx1 hx2
    by_contra hlt
    have hmem_all : x ∈ (Ioc 0 s.length).filter fun y => searchVisits y t ≤ c - 1 :=
      mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by rw [hlen]; omega⟩, by omega⟩
    have hnot_S1 : x ∉ S1.filter fun y => searchVisits y t ≤ c - 1 := by
      intro hmem
      have h1 := (mem_filter.1 (mem_filter.1 hmem).1).2
      have h0 := hget_zero x hx1 hx2
      rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; omega)] at h1 h0
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hsub : insert x (S1.filter fun y => searchVisits y t ≤ c - 1) ⊆
        (Ioc 0 s.length).filter fun y => searchVisits y t ≤ c - 1 := by
      intro y hy
      rw [mem_insert] at hy
      rcases hy with rfl | hy
      · exact hmem_all
      · rw [mem_filter] at hy ⊢; exact ⟨(mem_filter.1 hy.1).1, hy.2⟩
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hnot_S1, hfull (c - 1) (by omega)] at hcard
    have hcap := card_searchVisits_le_two_pow_sub_one ht (c - 1)
    omega
  -- Extract the unique subtree containing all `0`-keys `Ioc 1 (a + 1)`.
  obtain ⟨lo', hi', r₀, shift, u, hu, hlo', hhi', hr0_1, hr0_2, hr0_vis, hu_vis⟩ :=
    exists_interval_subtree ht (Nat.zero_le 1) (by omega : 1 < a + 1) (by rw [hlen]; omega)
  have hzc_ge : uniformOptBSTCost a + a * shift ≤ zeroCost s t := by
    have hzc_eq : zeroCost s t = ∑ x ∈ Ioc 1 (a + 1), searchVisits x t := by
      rw [← subCost_false_full, subCost_eq_sum]; simp only [Bool.not_false]
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hfx⟩
        by_contra hnot
        have hx_cases : x = 1 ∨ a + 1 < x := by omega
        rcases hx_cases with rfl | hgt
        · rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; omega)] at hfx
          simp [s] at hfx
        · have h1 := hget_one_hi x hgt (by rw [hlen] at hx2; exact hx2)
          rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; omega)] at h1 hfx
          rw [h1] at hfx; exact Bool.false_ne_true hfx.symm
      · rintro ⟨hx1, hx2⟩
        exact ⟨⟨by omega, by rw [hlen]; omega⟩, hget_zero x hx1 hx2⟩
    rw [hzc_eq]
    have hsum_u : ∑ x ∈ Ioc 1 (a + 1), searchVisits x t =
        a * shift + ∑ x ∈ Ioc 1 (a + 1), searchVisits x u := by
      rw [Finset.sum_congr rfl fun x hx => hu_vis x (mem_Ioc.1 hx).1 (mem_Ioc.1 hx).2,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
      have : a + 1 - 1 = a := by omega
      rw [this]
    have hu_opt : uniformOptBSTCost a ≤ ∑ x ∈ Ioc 1 (a + 1), searchVisits x u := by
      have hcard : (Ioc 1 (a + 1)).card = a := by rw [Nat.card_Ioc]; omega
      conv_lhs => rw [← hcard]
      refine uniformOptBSTCost_le_of_cumcap (Ioc 1 (a + 1)) (fun x => searchVisits x u) fun k => ?_
      have hsub : ((Ioc 1 (a + 1)).filter fun x => searchVisits x u ≤ k) ⊆
          ((Ioc lo' hi').filter fun x => searchVisits x u ≤ k) := by
        intro x hx; rw [mem_filter, mem_Ioc] at hx ⊢
        exact ⟨⟨by omega, by omega⟩, hx.2⟩
      exact (card_le_card hsub).trans (card_searchVisits_le_two_pow_sub_one hu k)
    omega
  -- Show `Nat.log 2 (b + 2) ≤ shift`.
  have hshift_ge : Nat.log 2 (b + 2) ≤ shift := by
    have hshift_cm1 : c - 1 ≤ shift := by
      have := hzero_ge_c r₀ hr0_1 hr0_2; omega
    by_cases hcase : b ≤ 2 ^ c - 3
    · have hlog : Nat.log 2 (b + 2) = c - 1 := by
        have hgt : 2 ^ (c - 1) < b + 1 := by
          by_contra hge
          have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega : b + 1 ≤ 2 ^ (c - 1))
          omega
        refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2 ⟨by omega, ?_⟩
        rw [Nat.sub_add_cancel hc_pos]; omega
      rw [hlog]; exact hshift_cm1
    · have hble : b + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (b + 1)
      have hlog : Nat.log 2 (b + 2) = c := by
        refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2 ⟨by omega, ?_⟩
        have hpow2 : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
        have h2c : 2 ≤ 2 ^ c := by
          have : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc_pos
          simpa using this
        omega
      rw [hlog]
      by_contra hlt_c
      have hvis_r0 : searchVisits r₀ t = c := by omega
      -- Count of `1`-keys at exact level `c` is `b - (2^(c - 1) - 1)`.
      have h1_at_c : (S1.filter fun x => searchVisits x t = c).card = b - (2 ^ (c - 1) - 1) := by
        have hdisj : Disjoint (S1.filter fun x => searchVisits x t ≤ c - 1)
            (S1.filter fun x => searchVisits x t = c) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_filter] at hx1 hx2; omega
        have hunion : (S1.filter fun x => searchVisits x t ≤ c - 1) ∪
            (S1.filter fun x => searchVisits x t = c) = S1 := by
          ext x; simp only [mem_union, mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro hx
            have hle := hmax1 x hx
            by_cases heq : searchVisits x t = c
            · exact Or.inr ⟨hx, heq⟩
            · exact Or.inl ⟨hx, by omega⟩
        have hc_eq := congrArg Finset.card hunion
        rw [card_union_of_disjoint hdisj, hfull (c - 1) (by omega), hS1_card] at hc_eq
        omega
      have hr0_not_S1 : r₀ ∉ S1.filter fun x => searchVisits x t = c := by
        intro hmem
        have h1 := (mem_filter.1 (mem_filter.1 hmem).1).2
        have h0 := hget_zero r₀ hr0_1 hr0_2
        rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; omega)] at h1 h0
        rw [h0] at h1; exact Bool.false_ne_true h1
      have hsub_c : insert r₀ (S1.filter fun x => searchVisits x t = c) ⊆
          (Ioc 0 s.length).filter fun x => searchVisits x t = c := by
        intro x hx; rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by rw [hlen]; omega⟩, hvis_r0⟩
        · rw [mem_filter] at hx ⊢; exact ⟨(mem_filter.1 hx.1).1, hx.2⟩
      have hcnt_c := card_le_card hsub_c
      rw [card_insert_of_notMem hr0_not_S1, h1_at_c] at hcnt_c
      have hpow_c : 2 ^ c = 2 ^ (c - 1) + 2 ^ (c - 1) := by
        have : c = (c - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        omega
      have hpos_cm1 : 1 ≤ 2 ^ (c - 1) := Nat.one_le_pow (c - 1) 2 (by decide)
      by_cases hbfull : b = 2 ^ c - 1
      · have hcap_c := card_searchVisits_eq_le ht c
        rw [ite_eq_right (by omega : c ≠ 0)] at hcap_c
        omega
      · -- `b = 2^c - 2`: examine key `1 ∈ S1` (`searchVisits 1 t ≤ c`).
        have h1_mem : 1 ∈ S1 := mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by rw [hlen]; omega⟩, hget_one_1⟩
        have h1_le_c : searchVisits 1 t ≤ c := hmax1 1 h1_mem
        by_cases h1_eq_c : searchVisits 1 t = c
        · -- Both `1` and `r₀` have depth `c`; by BST separation there is a `0`-key `z ∈ (1, r₀)`
          -- at depth `< c`, contradicting `hzero_ge_c`!
          have hsep := (bstLevelVec_isBSTLevelVector ht).sep
            (i := ⟨0, by rw [hlen]; omega⟩) (j := ⟨r₀ - 1, by rw [hlen]; omega⟩)
            (by simp [Fin.lt_def]; omega)
            (by
              simp only [bstLevelVec_eq_searchVisits, zero_add,
                show r₀ - 1 + 1 = r₀ by omega, h1_eq_c, hvis_r0])
          obtain ⟨z, hz1, hz2, hzlt⟩ := hsep
          simp only [Fin.lt_def, bstLevelVec_eq_searchVisits, zero_add] at hz1 hz2 hzlt
          have hge := hzero_ge_c (z.1 + 1) (by omega) (by omega)
          omega
        · -- `searchVisits 1 t < c`: leftmost key is shallow, so fewer than `2^(c - 1)` keys at `c`.
          have hlt_cap := card_searchVisits_eq_lt_of_leftmost_shallow ht
            (by rw [hlen]; omega) (by simpa using lt_of_le_of_ne h1_le_c h1_eq_c)
          omega
  rw [zeroRegret_eq_sub, ha_cnt]
  have hmul : a * Nat.log 2 (b + 2) ≤ a * shift := Nat.mul_le_mul_left a hshift_ge
  omega


end Papers.arxiv_2408_11422
