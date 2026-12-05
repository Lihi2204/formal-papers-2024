module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02834.PadicOrder
public import Papers.arxiv_2404_02834.ZigZag

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional-Part Weight Formulas, Height Bounds, and $p$-adic Zig-Zag Bridge

This module establishes the fractional-part weight formulas, block decomposition, and sharp
height bounds for the combinatorial zig-zag construction of Long and Yang, *Hodge numbers of
hypergeometric data* (`arXiv:2404.02834`), together with exact bridge identities identifying
the `List`-based zig-zag functions of `PadicOrder` with the `Multiset`-based zig-zag functions
of `ZigZag`:

1. **Fractional-part weights**: `fracWeight`, `fracWeightInt`, integrality
   (`fracWeight_eq_fracWeightInt`), nonnegativity, and prefix-count identity
   (`fracWeightInt_eq_card_filter`).
2. **Block decomposition of zig-zag heights**: `zigZagBetaHeights_zigZagList_eq_sum_range`,
   `zigZagAlphaStartHeights_zigZagList_eq_sum_range`, `zigZagHodgeMultiset_eq_sum_beta_range`,
   and `zigZagHodgeMultiset_eq_sum_alpha_range`.
3. **Sharp height and Hodge-Tate bounds**: $0 \le \Phi(k) \le r + s - 1$,
   $0 \le w \le r + s - 2$ for $w \in HT(HD)$, $0 \in HT(HD)$, and multiplicity $1$ at $0$ when
   some $q_j = 1$.
4. **Bridge to `PadicOrder`**: `alphaList_coe_eq_alphaMultiset`, `betaList_coe_eq_betaMultiset`,
   `sortedCombinedList_eq_map_combinedList`, and
   `taggedZigZagHeight_sortedCombinedList_eq_zigZagHeight`.

## Main declarations

* `Papers.«arxiv-2404.02834».fracWeight`, `Papers.«arxiv-2404.02834».fracWeightInt`
* `Papers.«arxiv-2404.02834».fracWeight_eq_fracWeightInt`,
  `Papers.«arxiv-2404.02834».fracWeightInt_eq_card_filter`
* `Papers.«arxiv-2404.02834».zigZagBetaHeights_zigZagList_eq_sum_range`,
  `Papers.«arxiv-2404.02834».zigZagAlphaStartHeights_zigZagList_eq_sum_range`
* `Papers.«arxiv-2404.02834».zigZagHodgeMultiset_eq_sum_beta_range`,
  `Papers.«arxiv-2404.02834».zigZagHodgeMultiset_eq_sum_alpha_range`
* `Papers.«arxiv-2404.02834».zigZagHeight_combinedList_nonneg`,
  `Papers.«arxiv-2404.02834».mem_zigZagHodgeMultiset_le`,
  `Papers.«arxiv-2404.02834».zigZagHeight_combinedList_le`,
  `Papers.«arxiv-2404.02834».count_zero_zigZagHodgeMultiset_eq_one`
* `Papers.«arxiv-2404.02834».alphaList_coe_eq_alphaMultiset`,
  `Papers.«arxiv-2404.02834».betaList_coe_eq_betaMultiset`,
  `Papers.«arxiv-2404.02834».sortedCombinedList_eq_map_combinedList`,
  `Papers.«arxiv-2404.02834».taggedZigZagHeight_sortedCombinedList_eq_zigZagHeight`

## Source correspondence

Formalized from `Hodge-arxiv.tex` (`arXiv:2404.02834`):
* `eq:wt-mu`, `prop:wt-Phi`, `eq: w(t) 1`, `eq: Hodge polynomial 1`:
  `fracWeight`, `fracWeightInt`, `fracWeight_eq_fracWeightInt`, `fracWeightInt_eq_card_filter`,
  `zigZagHodgeMultiset_eq_sum_beta_range`, `zigZagHodgeMultiset_eq_sum_alpha_range`.
* Height range and zero-weight multiplicity: `zigZagHeight_combinedList_nonneg`,
  `mem_zigZagHodgeMultiset_nonneg`, `mem_zigZagHodgeMultiset_le`,
  `zigZagHeight_combinedList_le`, `zero_mem_zigZagHodgeMultiset`,
  `count_zero_zigZagHodgeMultiset_eq_one`.

-/

public section

namespace Papers.arxiv_2404_02834

open Finset

/-! ### 1. Fractional-part weight formula -/

/-- Fractional-part weight `w(t) = ∑ i, {-p_i t} + ∑ j, {q_j t}` at `t : ℚ`. -/
def fracWeight {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (t : ℚ) : ℚ :=
  (∑ i : Fin r, Int.fract (-(p i : ℚ) * t)) + ∑ j : Fin s, Int.fract ((q j : ℚ) * t)

/-- Definitional unfolding of `fracWeight`. -/
theorem fracWeight_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (t : ℚ) :
    fracWeight p q t =
      (∑ i : Fin r, Int.fract (-(p i : ℚ) * t)) + ∑ j : Fin s, Int.fract ((q j : ℚ) * t) := by
  rfl

/-- Integer-valued floor expression `- ∑ i, ⌊-p_i t⌋ - ∑ j, ⌊q_j t⌋` for `w(t)`. -/
def fracWeightInt {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (t : ℚ) : ℤ :=
  -(∑ i : Fin r, ⌊-(p i : ℚ) * t⌋) - ∑ j : Fin s, ⌊(q j : ℚ) * t⌋

/-- Definitional unfolding of `fracWeightInt`. -/
theorem fracWeightInt_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (t : ℚ) :
    fracWeightInt p q t = -(∑ i : Fin r, ⌊-(p i : ℚ) * t⌋) - ∑ j : Fin s, ⌊(q j : ℚ) * t⌋ := by
  rfl

theorem fracWeight_nonneg {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (t : ℚ) :
    0 ≤ fracWeight p q t := by
  rw [fracWeight_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _)

theorem fracWeight_eq_fracWeightInt {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) (t : ℚ) :
    fracWeight p q t = (fracWeightInt p q t : ℚ) := by
  have hsum_q : (∑ i : Fin r, (p i : ℚ)) = ∑ j : Fin s, (q j : ℚ) := by exact_mod_cast h_sum
  simp only [fracWeight_def, fracWeightInt_def, Int.fract, Finset.sum_sub_distrib]; push_cast
  have h1 : (∑ i : Fin r, -(p i : ℚ) * t) = -((∑ i : Fin r, (p i : ℚ)) * t) := by
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have h2 : (∑ j : Fin s, (q j : ℚ) * t) = (∑ j : Fin s, (q j : ℚ)) * t :=
    (Finset.sum_mul Finset.univ (fun j ↦ (q j : ℚ)) t).symm
  rw [h1, h2, hsum_q]; ring

theorem fracWeightInt_nonneg {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) (t : ℚ) : 0 ≤ fracWeightInt p q t := by
  exact_mod_cast (fracWeight_eq_fracWeightInt h_sum t ▸ fracWeight_nonneg p q t :
    (0 : ℚ) ≤ fracWeightInt p q t)

@[simp] theorem fracWeightInt_one {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) : fracWeightInt p q 1 = 0 := by
  have h1 : fracWeight p q 1 = 0 := by
    simp only [fracWeight_def, mul_one]
    have hi : ∀ i : Fin r, Int.fract (-(p i : ℚ)) = 0 := fun i ↦ by
      change Int.fract ((-((p i : ℤ) : ℚ))) = 0; rw [← Int.cast_neg, Int.fract_intCast]
    have hj : ∀ j : Fin s, Int.fract ((q j : ℚ)) = 0 := fun j ↦ by
      change Int.fract (((q j : ℤ) : ℚ)) = 0; exact Int.fract_intCast _
    simp [hi, hj]
  exact_mod_cast (fracWeight_eq_fracWeightInt h_sum 1).symm.trans h1

theorem fracWeightInt_pos_of_exists_one {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) (hq1 : ∃ j : Fin s, q j = 1)
    {t : ℚ} (ht0 : 0 < t) (ht1 : t < 1) : 1 ≤ fracWeightInt p q t := by
  rcases hq1 with ⟨j₀, hj₀⟩
  have hfract_pos : 0 < Int.fract ((q j₀ : ℚ) * t) := by
    rw [hj₀, Nat.cast_one, one_mul, Int.fract_eq_self.2 ⟨ht0.le, ht1⟩]; exact ht0
  have hj_le := Finset.single_le_sum (f := fun j : Fin s ↦ Int.fract ((q j : ℚ) * t))
    (fun _ _ ↦ Int.fract_nonneg _) (Finset.mem_univ j₀)
  have hi_nn : 0 ≤ ∑ i : Fin r, Int.fract (-(p i : ℚ) * t) :=
    Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
  have hpos : (0 : ℚ) < (fracWeightInt p q t : ℚ) := by
    rw [← fracWeight_eq_fracWeightInt h_sum, fracWeight_def]; linarith
  exact Int.add_one_le_of_lt (by exact_mod_cast hpos)

theorem fracWeightInt_eq_card_filter {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) {t : ℚ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    fracWeightInt p q t =
      (r : ℤ) + (((alphaMultiset p).filter (· < t)).card : ℤ) -
        (((betaMultiset q).filter (· ≤ t)).card : ℤ) := by
  have ha : (((alphaMultiset p).filter (· < t)).card : ℤ) =
      ∑ i : Fin r, (-⌊-(p i : ℚ) * t⌋ - 1) := by
    rw [card_alphaMultiset_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ count_filter_lt_unitFractions (p i) (hp i) ht0 ht1
  have hb : (((betaMultiset q).filter (· ≤ t)).card : ℤ) = ∑ j : Fin s, ⌊(q j : ℚ) * t⌋ := by
    rw [card_betaMultiset_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ count_filter_le_unitFractions (q j) (hq j) ht0 ht1
  rw [ha, hb, fracWeightInt_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_neg_distrib]
  omega

/-! ### 2. Block decomposition of zig-zag heights -/

private theorem mem_finset_sum_multiset {α ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (x : α) : x ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem multiset_range_succ_eq_zero_cons (k : ℕ) :
    Multiset.range (k + 1) = 0 ::ₘ (Multiset.range k).map (· + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [Multiset.range_succ, ih, Multiset.cons_swap]
    rw [Multiset.range_succ, Multiset.map_cons]

private theorem zigZagList_peel_min {α β : Multiset ℚ} (hne : (α + β).toFinset.Nonempty) :
    let t := (α + β).toFinset.min' hne
    zigZagList α β = List.replicate (β.count t) ⟨t, .beta⟩ ++
      List.replicate (α.count t) ⟨t, .alpha⟩ ++
      zigZagList (α.filter (t < ·)) (β.filter (t < ·)) := by
  intro t; set α' := α.filter (t < ·); set β' := β.filter (t < ·)
  have ht_le_α : ∀ a ∈ α, t ≤ a := fun a ha ↦
    Finset.min'_le _ a (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl ha)))
  have ht_le_β : ∀ b ∈ β, t ≤ b := fun b hb ↦
    Finset.min'_le _ b (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr hb)))
  have hsplit (m : Multiset ℚ) (hm : ∀ x ∈ m, t ≤ x) :
      m = Multiset.replicate (m.count t) t + m.filter (t < ·) := by
    ext x; simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · have hx : x ∉ m := fun h ↦ absurd (hm x h) (not_le_of_gt hlt)
      simp [Multiset.count_eq_zero.2 hx, not_lt_of_gt hlt, hlt.ne']
    · simp
    · simp [hgt, hgt.ne]
  have hperm : List.Perm (zigZagList α β)
      (List.replicate (β.count t) ⟨t, .beta⟩ ++
        List.replicate (α.count t) ⟨t, .alpha⟩ ++ zigZagList α' β') := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.coe_add, coe_zigZagList,
      coe_zigZagList]
    have hm1 : ((List.replicate (β.count t) (⟨t, .beta⟩ : DatumItem) : List DatumItem) :
        Multiset DatumItem) = (Multiset.replicate (β.count t) t).map fun b ↦ ⟨b, .beta⟩ := by
      simp [Multiset.coe_replicate]
    have hm2 : ((List.replicate (α.count t) (⟨t, .alpha⟩ : DatumItem) : List DatumItem) :
        Multiset DatumItem) = (Multiset.replicate (α.count t) t).map fun a ↦ ⟨a, .alpha⟩ := by
      simp [Multiset.coe_replicate]
    rw [hm1, hm2, taggedMultiset_def, taggedMultiset_def]
    conv_lhs => rw [hsplit α ht_le_α, hsplit β ht_le_β, Multiset.map_add, Multiset.map_add]
    abel
  have hmem_gt : ∀ y ∈ zigZagList α' β', t < y.val := by
    intro y hy; rw [mem_zigZagList, mem_taggedMultiset_iff] at hy
    rcases hy with ⟨_, ha⟩ | ⟨_, hb⟩
    · exact (Multiset.mem_filter.1 ha).2
    · exact (Multiset.mem_filter.1 hb).2
  have hpair : (List.replicate (β.count t) (⟨t, .beta⟩ : DatumItem) ++
      List.replicate (α.count t) (⟨t, .alpha⟩ : DatumItem) ++
      zigZagList α' β').Pairwise (· ≤ ·) := by
    rw [List.append_assoc, List.pairwise_append]
    refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), zigZagList_pairwise_le _ _, ?_⟩
      intro x hx y hy; rw [(List.mem_replicate.1 hx).2]; exact Or.inl (hmem_gt y hy)
    · intro x hx y hy; rw [(List.mem_replicate.1 hx).2]
      rcases List.mem_append.1 hy with hy1 | hy2
      · rw [(List.mem_replicate.1 hy1).2]; exact DatumItem.beta_le_alpha t
      · exact Or.inl (hmem_gt y hy2)
  exact hperm.eq_of_pairwise' (zigZagList_pairwise_le _ _) hpair

private theorem zigZagBetaHeights_replicate_beta (init : ℤ) (m : ℕ) (t : ℚ) :
    (zigZagBetaHeights init (List.replicate m ⟨t, .beta⟩) : Multiset ℤ) =
      (Multiset.range m).map fun l : ℕ ↦ (init - m) + (l : ℤ) := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, zigZagBetaHeights_cons_beta, ← Multiset.cons_coe, ih (init - 1),
      Multiset.range_succ, Multiset.map_cons]
    congr 1
    · omega
    · refine Multiset.map_congr rfl fun l _ ↦ ?_; omega

private theorem zigZagAlphaStartHeights_replicate_alpha (init : ℤ) (k : ℕ) (t : ℚ) :
    (zigZagAlphaStartHeights init (List.replicate k ⟨t, .alpha⟩) : Multiset ℤ) =
      (Multiset.range k).map fun l : ℕ ↦ init + (l : ℤ) := by
  induction k generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, zigZagAlphaStartHeights_cons_alpha, ← Multiset.cons_coe, ih (init + 1),
      multiset_range_succ_eq_zero_cons, Multiset.map_cons, Multiset.map_map]
    congr 1
    · omega
    · refine Multiset.map_congr rfl fun l _ ↦ ?_; dsimp only [Function.comp_apply]; omega

private theorem zigZagBetaHeights_replicate_alpha (init : ℤ) (k : ℕ) (t : ℚ) :
    zigZagBetaHeights init (List.replicate k ⟨t, .alpha⟩) = [] := by
  induction k generalizing init with
  | zero => simp | succ k ih => rw [List.replicate_succ, zigZagBetaHeights_cons_alpha, ih]

private theorem zigZagAlphaStartHeights_replicate_beta (init : ℤ) (m : ℕ) (t : ℚ) :
    zigZagAlphaStartHeights init (List.replicate m ⟨t, .beta⟩) = [] := by
  induction m generalizing init with
  | zero => simp | succ m ih => rw [List.replicate_succ, zigZagAlphaStartHeights_cons_beta, ih]

private theorem zigZagHeight_replicate_beta (init : ℤ) (m : ℕ) (t : ℚ) :
    zigZagHeight init (List.replicate m ⟨t, .beta⟩) m = init - m := by
  have h := zigZagHeight_end init (List.replicate m (⟨t, .beta⟩ : DatumItem))
  have h1 : (List.replicate m (⟨t, .beta⟩ : DatumItem)).countP (·.kind == .alpha) = 0 := by
    rw [List.countP_replicate]; simp [show (DatumKind.beta == DatumKind.alpha) = false from rfl]
  have h2 : (List.replicate m (⟨t, .beta⟩ : DatumItem)).countP (·.kind == .beta) = m := by
    rw [List.countP_replicate]; simp
  rw [List.length_replicate, h1, h2] at h; omega

private theorem zigZagHeight_replicate_alpha (init : ℤ) (k : ℕ) (t : ℚ) :
    zigZagHeight init (List.replicate k ⟨t, .alpha⟩) k = init + k := by
  have h := zigZagHeight_end init (List.replicate k (⟨t, .alpha⟩ : DatumItem))
  have h1 : (List.replicate k (⟨t, .alpha⟩ : DatumItem)).countP (·.kind == .alpha) = k := by
    rw [List.countP_replicate]; simp
  have h2 : (List.replicate k (⟨t, .alpha⟩ : DatumItem)).countP (·.kind == .beta) = 0 := by
    rw [List.countP_replicate]; simp [show (DatumKind.alpha == DatumKind.beta) = false from rfl]
  rw [List.length_replicate, h1, h2] at h; omega

private theorem filter_split_min_of (m : Multiset ℚ) {t : ℚ} (hm : ∀ x ∈ m, t ≤ x)
    (P : ℚ → Prop) [DecidablePred P] (hPt : P t) :
    (m.filter P).card = m.count t + ((m.filter (t < ·)).filter P).card := by
  have hsplit : m.filter P = Multiset.replicate (m.count t) t + (m.filter (t < ·)).filter P := by
    ext x; simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · have hx : x ∉ m := fun h ↦ absurd (hm x h) (not_le_of_gt hlt)
      simp [Multiset.count_eq_zero.2 hx, not_lt_of_gt hlt, hlt.ne']
    · simp [hPt]
    · simp [hgt, hgt.ne]
  rw [hsplit, Multiset.card_add, Multiset.card_replicate]

private theorem zigZagHeights_zigZagList_eq_sum_range_aux :
    ∀ (n : ℕ) (init : ℤ) (α β : Multiset ℚ), (α + β).card = n →
      (zigZagBetaHeights init (zigZagList α β) : Multiset ℤ) =
        (∑ t ∈ β.toFinset, (Multiset.range (β.count t)).map
          fun l : ℕ ↦ (init + ((α.filter (· < t)).card : ℤ) - ((β.filter (· ≤ t)).card : ℤ)) +
            (l : ℤ)) ∧
      (zigZagAlphaStartHeights init (zigZagList α β) : Multiset ℤ) =
        ∑ t ∈ α.toFinset, (Multiset.range (α.count t)).map
          fun l : ℕ ↦ (init + ((α.filter (· < t)).card : ℤ) - ((β.filter (· ≤ t)).card : ℤ)) +
            (l : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro init α β hcard
    by_cases hne : (α + β).toFinset.Nonempty
    · set t := (α + β).toFinset.min' hne
      set α' := α.filter (t < ·); set β' := β.filter (t < ·)
      have ht_le_α : ∀ a ∈ α, t ≤ a := fun a ha ↦
        Finset.min'_le _ a (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl ha)))
      have ht_le_β : ∀ b ∈ β, t ≤ b := fun b hb ↦
        Finset.min'_le _ b (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr hb)))
      have hpeel := zigZagList_peel_min hne; dsimp only at hpeel
      have hmid1 : zigZagHeight init (List.replicate (β.count t) (⟨t, .beta⟩ : DatumItem))
          (List.replicate (β.count t) (⟨t, .beta⟩ : DatumItem)).length =
          init - (β.count t : ℤ) := by
        simpa [List.length_replicate] using zigZagHeight_replicate_beta init (β.count t) t
      have hmid2 : zigZagHeight (init - (β.count t : ℤ))
          (List.replicate (α.count t) (⟨t, .alpha⟩ : DatumItem))
          (List.replicate (α.count t) (⟨t, .alpha⟩ : DatumItem)).length =
          init - (β.count t : ℤ) + (α.count t : ℤ) := by
        simpa [List.length_replicate] using
          zigZagHeight_replicate_alpha (init - (β.count t : ℤ)) (α.count t) t
      have hht : zigZagHeight init
          (List.replicate (β.count t) (⟨t, .beta⟩ : DatumItem) ++
            List.replicate (α.count t) (⟨t, .alpha⟩ : DatumItem))
          (List.replicate (β.count t) (⟨t, .beta⟩ : DatumItem) ++
            List.replicate (α.count t) (⟨t, .alpha⟩ : DatumItem)).length =
          init - (β.count t : ℤ) + (α.count t : ℤ) := by
        rw [List.length_append, zigZagHeight_append_right, hmid1, hmid2]
      have ht_mem : t ∈ α + β := Multiset.mem_toFinset.1 (Finset.min'_mem _ hne)
      have hcard_lt : (α' + β').card < n := by
        rw [← hcard, Multiset.card_add, Multiset.card_add]
        dsimp only [α', β']
        have h1 := Multiset.card_le_card (Multiset.filter_le (t < ·) α)
        have h2 := Multiset.card_le_card (Multiset.filter_le (t < ·) β)
        rcases Multiset.mem_add.1 ht_mem with htα | htβ
        · have hlt := Multiset.card_lt_card (lt_iff_le_and_ne.2 ⟨Multiset.filter_le (t < ·) α,
            fun heq ↦ lt_irrefl t (Multiset.mem_filter.1 (heq.symm ▸ htα)).2⟩)
          omega
        · have hlt := Multiset.card_lt_card (lt_iff_le_and_ne.2 ⟨Multiset.filter_le (t < ·) β,
            fun heq ↦ lt_irrefl t (Multiset.mem_filter.1 (heq.symm ▸ htβ)).2⟩)
          omega
      rcases ih (α' + β').card hcard_lt (init - (β.count t : ℤ) + (α.count t : ℤ)) α' β' rfl with
        ⟨hIH_β, hIH_α⟩
      have hα_lt_t : α.filter (· < t) = 0 := Multiset.filter_eq_nil.2 fun a ha hlt ↦
        absurd (ht_le_α a ha) (not_le_of_gt (by simpa using hlt))
      have hβ_le_t : (β.filter (· ≤ t)).card = β.count t := by
        have heq : β.filter (· ≤ t) = β.filter (t = ·) :=
          Multiset.filter_congr fun b hb ↦
            ⟨fun hbt ↦ (le_antisymm hbt (ht_le_β b hb)).symm, fun h ↦ h.symm.le⟩
        rw [heq, Multiset.filter_eq]; simp
      have hsum_step (m : Multiset ℚ) (hm : m = α' ∨ m = β') :
          (∑ s ∈ m.toFinset, (Multiset.range (m.count s)).map fun l : ℕ ↦
            (init - (β.count t : ℤ) + (α.count t : ℤ) +
              ((α'.filter (· < s)).card : ℤ) - ((β'.filter (· ≤ s)).card : ℤ)) + (l : ℤ)) =
          ∑ s ∈ m.toFinset, (Multiset.range (m.count s)).map fun l : ℕ ↦
            (init + ((α.filter (· < s)).card : ℤ) - ((β.filter (· ≤ s)).card : ℤ)) +
              (l : ℤ) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hts : t < s := by
          rcases hm with rfl | rfl <;> exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hs)).2
        have hα_s := filter_split_min_of α ht_le_α (· < s) hts
        have hβ_s := filter_split_min_of β ht_le_β (· ≤ s) hts.le
        exact Multiset.map_congr rfl fun l _ ↦ by dsimp only [α', β']; omega
      have hfold (m m' : Multiset ℚ) (hm' : m' = m.filter (t < ·)) (hle : ∀ x ∈ m, t ≤ x) :
          ((Multiset.range (m.count t)).map fun l : ℕ ↦ (init - (β.count t : ℤ)) + (l : ℤ)) +
            (∑ s ∈ m'.toFinset, (Multiset.range (m'.count s)).map fun l : ℕ ↦
              (init + ((α.filter (· < s)).card : ℤ) - ((β.filter (· ≤ s)).card : ℤ)) +
                (l : ℤ)) =
          ∑ s ∈ m.toFinset, (Multiset.range (m.count s)).map fun l : ℕ ↦
            (init + ((α.filter (· < s)).card : ℤ) - ((β.filter (· ≤ s)).card : ℤ)) +
              (l : ℤ) := by
        subst hm'
        have hcnt_congr :
            (∑ s ∈ (m.filter (t < ·)).toFinset, (Multiset.range ((m.filter (t < ·)).count s)).map
              fun l : ℕ ↦ (init + ((α.filter (· < s)).card : ℤ) -
                ((β.filter (· ≤ s)).card : ℤ)) + (l : ℤ)) =
            ∑ s ∈ (m.filter (t < ·)).toFinset, (Multiset.range (m.count s)).map fun l : ℕ ↦
              (init + ((α.filter (· < s)).card : ℤ) - ((β.filter (· ≤ s)).card : ℤ)) +
                (l : ℤ) := Finset.sum_congr rfl fun s hs ↦ by
          rw [Multiset.count_filter_of_pos (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hs)).2]
        rw [hcnt_congr]
        by_cases htm : t ∈ m
        · have ht_not : t ∉ (m.filter (t < ·)).toFinset := by simp
          have hfin : m.toFinset = insert t (m.filter (t < ·)).toFinset := by
            ext s; simp only [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_filter]
            exact ⟨fun hs ↦ (eq_or_lt_of_le (hle s hs)).imp Eq.symm (fun hgt ↦ ⟨hs, hgt⟩),
              fun h ↦ h.elim (fun heq ↦ heq ▸ htm) fun h' ↦ h'.1⟩
          rw [hfin, Finset.sum_insert ht_not, hα_lt_t, Multiset.card_zero, Nat.cast_zero,
            add_zero, hβ_le_t]
        · have hcnt0 : m.count t = 0 := Multiset.count_eq_zero.2 htm
          have hfin : m.toFinset = (m.filter (t < ·)).toFinset := by
            ext s; simp only [Multiset.mem_toFinset, Multiset.mem_filter]
            exact ⟨fun hs ↦ ⟨hs, lt_of_le_of_ne (hle s hs) (fun heq ↦ htm (heq ▸ hs))⟩,
              fun h ↦ h.1⟩
          rw [hfin, hcnt0, Multiset.range_zero, Multiset.map_zero, zero_add]
      refine ⟨?_, ?_⟩
      · rw [hpeel, zigZagBetaHeights_append, zigZagBetaHeights_append, hht]
        simp only [← Multiset.coe_add]
        rw [zigZagBetaHeights_replicate_beta, zigZagBetaHeights_replicate_alpha, Multiset.coe_nil,
          add_zero, hIH_β, hsum_step β' (Or.inr rfl)]
        exact hfold β β' rfl ht_le_β
      · rw [hpeel, zigZagAlphaStartHeights_append, zigZagAlphaStartHeights_append, hht, hmid1]
        simp only [← Multiset.coe_add]
        rw [zigZagAlphaStartHeights_replicate_beta, Multiset.coe_nil, zero_add,
          zigZagAlphaStartHeights_replicate_alpha, hIH_α, hsum_step α' (Or.inl rfl)]
        exact hfold α α' rfl ht_le_α
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hab0 : α + β = 0 := by
        by_contra h; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
        have : x ∈ (α + β).toFinset := Multiset.mem_toFinset.2 hx; rw [hne] at this; simp at this
      have hcard0 : α.card + β.card = 0 := by rw [← Multiset.card_add, hab0, Multiset.card_zero]
      have hα0 : α = 0 := Multiset.card_eq_zero.1 (by omega)
      have hβ0 : β = 0 := Multiset.card_eq_zero.1 (by omega)
      subst hα0; subst hβ0
      simp [zigZagList_def, taggedMultiset_def]

/-- Block decomposition of `.beta` zig-zag heights by distinct elements of `β`. -/
theorem zigZagBetaHeights_zigZagList_eq_sum_range (init : ℤ) (α β : Multiset ℚ) :
    (zigZagBetaHeights init (zigZagList α β) : Multiset ℤ) =
      ∑ t ∈ β.toFinset, (Multiset.range (β.count t)).map
        fun l : ℕ ↦ (init + ((α.filter (· < t)).card : ℤ) - ((β.filter (· ≤ t)).card : ℤ)) +
          (l : ℤ) :=
  (zigZagHeights_zigZagList_eq_sum_range_aux _ init α β rfl).1

/-- Block decomposition of `.alpha` start zig-zag heights by distinct elements of `α`. -/
theorem zigZagAlphaStartHeights_zigZagList_eq_sum_range (init : ℤ) (α β : Multiset ℚ) :
    (zigZagAlphaStartHeights init (zigZagList α β) : Multiset ℤ) =
      ∑ t ∈ α.toFinset, (Multiset.range (α.count t)).map
        fun l : ℕ ↦ (init + ((α.filter (· < t)).card : ℤ) - ((β.filter (· ≤ t)).card : ℤ)) +
          (l : ℤ) :=
  (zigZagHeights_zigZagList_eq_sum_range_aux _ init α β rfl).2

/-- Fractional-part block formula for `zigZagHodgeMultiset` over distinct `b ∈ β`. -/
theorem zigZagHodgeMultiset_eq_sum_beta_range {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    zigZagHodgeMultiset p q =
      ∑ t ∈ (betaMultiset q).toFinset, (Multiset.range ((betaMultiset q).count t)).map
        fun l : ℕ ↦ fracWeightInt p q t + (l : ℤ) := by
  rw [zigZagHodgeMultiset_def, combinedList_def, zigZagBetaHeights_zigZagList_eq_sum_range]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_ioc := mem_Ioc_of_mem_betaMultiset (Multiset.mem_toFinset.1 ht)
  rw [fracWeightInt_eq_card_filter hp hq ht_ioc.1 ht_ioc.2]

/-- Fractional-part block formula for `zigZagHodgeMultiset` over distinct `a ∈ α`. -/
theorem zigZagHodgeMultiset_eq_sum_alpha_range {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) :
    zigZagHodgeMultiset p q =
      ∑ t ∈ (alphaMultiset p).toFinset, (Multiset.range ((alphaMultiset p).count t)).map
        fun l : ℕ ↦ fracWeightInt p q t + (l : ℤ) := by
  rw [zigZagHodgeMultiset_eq_alphaStartHeights h_sum, combinedList_def,
    zigZagAlphaStartHeights_zigZagList_eq_sum_range]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_ioc := mem_Ioc_of_mem_alphaMultiset (Multiset.mem_toFinset.1 ht)
  rw [fracWeightInt_eq_card_filter hp hq ht_ioc.1 ht_ioc.2]

/-! ### 3. Sharp height bounds and zero-weight multiplicity -/

private theorem countP_take_alpha_ge_filter {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    {k : ℕ} (hk0 : 0 < k) (hk : k ≤ (combinedList p q).length) :
    ((alphaMultiset p).filter (· < (combinedList p q)[k - 1].val)).card ≤
      ((combinedList p q).take k).countP (·.kind == .alpha) := by
  set xs := combinedList p q; set t := xs[k - 1].val
  have hcount_all : ((alphaMultiset p).filter (· < t)).card =
      xs.countP (fun x ↦ x.kind == .alpha && decide (x.val < t)) := by
    have h := zigZagList_countP_kind_and (alphaMultiset p) (betaMultiset q) .alpha
      (fun a ↦ decide (a < t))
    simp only [decide_eq_true_eq] at h
    rw [← combinedList_def] at h
    exact h.symm
  rw [hcount_all]; conv_lhs => rw [← List.take_append_drop k xs]
  rw [List.countP_append]
  have hdrop : (xs.drop k).countP (fun x ↦ x.kind == .alpha && decide (x.val < t)) = 0 := by
    rw [List.countP_eq_zero]; intro y hy
    rcases List.mem_iff_getElem.1 hy with ⟨j, hj, rfl⟩
    rw [List.getElem_drop]
    have hkj : k + j < xs.length := by rw [List.length_drop] at hj; omega
    have hmono : t ≤ xs[k + j].val :=
      combinedList_val_monotone p q (by omega : k - 1 < xs.length) hkj (by omega)
    simp [not_lt_of_ge hmono]
  rw [hdrop, add_zero]
  exact List.countP_mono_left fun x _ hx ↦ (Bool.and_eq_true_iff.1 hx).1

private theorem countP_take_beta_le_filter {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    {k : ℕ} (hk0 : 0 < k) (hk : k ≤ (combinedList p q).length) :
    ((combinedList p q).take k).countP (·.kind == .beta) ≤
      ((betaMultiset q).filter (· ≤ (combinedList p q)[k - 1].val)).card := by
  set xs := combinedList p q; set t := xs[k - 1].val
  have hcount_all : ((betaMultiset q).filter (· ≤ t)).card =
      xs.countP (fun x ↦ x.kind == .beta && decide (x.val ≤ t)) := by
    have h := zigZagList_countP_kind_and (alphaMultiset p) (betaMultiset q) .beta
      (fun b ↦ decide (b ≤ t))
    simp only [decide_eq_true_eq] at h
    rw [← combinedList_def] at h
    exact h.symm
  rw [hcount_all]; conv_rhs => rw [← List.take_append_drop k xs]
  rw [List.countP_append]; refine le_trans ?_ (Nat.le_add_right _ _)
  have htake : (xs.take k).countP (·.kind == .beta) =
      (xs.take k).countP (fun x ↦ x.kind == .beta && decide (x.val ≤ t)) := by
    refine List.countP_congr fun x hx ↦ ?_
    rcases List.mem_iff_getElem.1 hx with ⟨i, hi, rfl⟩; rw [List.getElem_take]
    rw [List.length_take] at hi
    have hi_lt : i < xs.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have hik : i < k := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hle : xs[i].val ≤ t :=
      combinedList_val_monotone p q hi_lt (by omega : k - 1 < xs.length) (by omega)
    simp [hle]
  rw [htake]

/-- Every height `Φ(k)` along `combinedList p q` is nonnegative. -/
theorem zigZagHeight_combinedList_nonneg {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    (k : ℕ) : 0 ≤ zigZagHeight (r : ℤ) (combinedList p q) k := by
  by_cases hk : k ≤ (combinedList p q).length
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · set t := (combinedList p q)[k - 1].val
      have ht_ioc := combinedList_mem_Ioc
        (List.getElem_mem (by omega : k - 1 < (combinedList p q).length))
      have hα := countP_take_alpha_ge_filter hk0 hk (p := p) (q := q)
      have hβ := countP_take_beta_le_filter hk0 hk (p := p) (q := q)
      have hfw := fracWeightInt_eq_card_filter hp hq ht_ioc.1 ht_ioc.2
      have hfw_nn := fracWeightInt_nonneg h_sum t
      rw [zigZagHeight_eq_init_add_count_sub]; dsimp only [t] at hfw hfw_nn; omega
  · rw [zigZagHeight_eq_init_add_count_sub, List.take_of_length_le (le_of_not_ge hk),
      ← zigZagHeight_end, zigZagHeight_combinedList_end h_sum]; omega

/-- Every Hodge-Tate weight in `HT(HD)` is nonnegative. -/
theorem mem_zigZagHodgeMultiset_nonneg {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    {w : ℤ} (hw : w ∈ zigZagHodgeMultiset p q) : 0 ≤ w := by
  rw [zigZagHodgeMultiset_def, Multiset.mem_coe, zigZagBetaHeights_eq_map_finRange,
    List.mem_map] at hw
  rcases hw with ⟨i, _, rfl⟩; exact zigZagHeight_combinedList_nonneg hp hq h_sum (i.1 + 1)

private theorem fract_add_isInt_le_one (y : ℚ) :
    Int.fract y + (if y = (⌊y⌋ : ℚ) then (1 : ℚ) else 0) ≤ 1 := by
  split_ifs with hy
  · rw [hy, Int.fract_intCast, zero_add]
  · rw [add_zero]; exact (Int.fract_lt_one y).le

/-- Upper bound `w ≤ r + s - 2` for every `w ∈ HT(HD)` when `0 < r`. -/
theorem mem_zigZagHodgeMultiset_le {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hr : 0 < r) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    {w : ℤ} (hw : w ∈ zigZagHodgeMultiset p q) : w ≤ (r : ℤ) + (s : ℤ) - 2 := by
  rw [zigZagHodgeMultiset_eq_sum_beta_range hp hq, mem_finset_sum_multiset] at hw
  rcases hw with ⟨t, ht, hwt⟩; rcases Multiset.mem_map.1 hwt with ⟨l, hl, rfl⟩
  rw [Multiset.mem_range] at hl
  have ht_ioc := mem_Ioc_of_mem_betaMultiset (Multiset.mem_toFinset.1 ht)
  rcases eq_or_lt_of_le ht_ioc.2 with rfl | ht1
  · rw [fracWeightInt_one p q h_sum]; rw [count_betaMultiset_one hq] at hl; omega
  · have hsum_lt :
        (fracWeightInt p q t : ℚ) + ((betaMultiset q).count t : ℚ) < (r : ℚ) + (s : ℚ) := by
      rw [← fracWeight_eq_fracWeightInt h_sum, fracWeight_def,
        count_betaMultiset_of_Ioc hq ht_ioc.1 ht1.le, Finset.card_filter]; push_cast
      have hi_lt : (∑ i : Fin r, Int.fract (-(p i : ℚ) * t)) < (r : ℚ) := by
        rw [show (r : ℚ) = ∑ _i : Fin r, (1 : ℚ) by simp]
        exact Finset.sum_lt_sum (fun i _ ↦ (Int.fract_lt_one _).le)
          ⟨⟨0, hr⟩, Finset.mem_univ _, Int.fract_lt_one _⟩
      have hj_le : (∑ j : Fin s, Int.fract ((q j : ℚ) * t)) +
          (∑ k : Fin s, if t * (q k : ℚ) = (⌊t * (q k : ℚ)⌋ : ℚ) then (1 : ℚ) else 0) ≤
            (s : ℚ) := by
        rw [← Finset.sum_add_distrib, show (s : ℚ) = ∑ _j : Fin s, (1 : ℚ) by simp]
        exact Finset.sum_le_sum fun j _ ↦ by
          rw [mul_comm (q j : ℚ) t]; exact fract_add_isInt_le_one (t * (q j : ℚ))
      linarith
    have hint_lt : fracWeightInt p q t + ((betaMultiset q).count t : ℤ) < (r : ℤ) + (s : ℤ) := by
      exact_mod_cast hsum_lt
    omega

/-- Upper bound `0 ≤ Φ(k) ≤ r + s - 1` for every index `k` when `0 < r` and `0 < s`. -/
theorem zigZagHeight_combinedList_le {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hr : 0 < r) (hs : 0 < s) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) (k : ℕ) :
    zigZagHeight (r : ℤ) (combinedList p q) k ≤ (r : ℤ) + (s : ℤ) - 1 := by
  by_cases hk : k ≤ (combinedList p q).length
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zigZagHeight_zero]; omega
    · have hk_pred : k - 1 < (combinedList p q).length := by omega
      cases hkind : (combinedList p q)[k - 1].kind with
      | beta =>
        have hmem : zigZagHeight (r : ℤ) (combinedList p q) k ∈ zigZagHodgeMultiset p q := by
          rw [zigZagHodgeMultiset_def, Multiset.mem_coe, zigZagBetaHeights_eq_map_finRange,
            List.mem_map]
          refine ⟨⟨k - 1, hk_pred⟩, by simp [List.mem_filter, hkind], ?_⟩
          exact congrArg (zigZagHeight (r : ℤ) (combinedList p q)) (by dsimp; omega)
        have hle := mem_zigZagHodgeMultiset_le hr hp hq h_sum hmem; omega
      | alpha =>
        have hsucc := zigZagHeight_succ (r : ℤ) (combinedList p q) hk_pred
        rw [show (k - 1) + 1 = k by omega, hkind, DatumKind.step_alpha] at hsucc
        have hmem : zigZagHeight (r : ℤ) (combinedList p q) (k - 1) ∈
            (zigZagAlphaStartHeights (r : ℤ) (combinedList p q) : Multiset ℤ) := by
          rw [Multiset.mem_coe, zigZagAlphaStartHeights_eq_map_finRange, List.mem_map]
          exact ⟨⟨k - 1, hk_pred⟩, by simp [List.mem_filter, hkind], rfl⟩
        rw [← zigZagHodgeMultiset_eq_alphaStartHeights h_sum] at hmem
        have hle := mem_zigZagHodgeMultiset_le hr hp hq h_sum hmem; omega
  · rw [zigZagHeight_eq_init_add_count_sub, List.take_of_length_le (le_of_not_ge hk),
      ← zigZagHeight_end, zigZagHeight_combinedList_end h_sum]; omega

theorem zero_mem_zigZagHodgeMultiset {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hs : 0 < s) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) : 0 ∈ zigZagHodgeMultiset p q := by
  rw [zigZagHodgeMultiset_eq_sum_beta_range hp hq, mem_finset_sum_multiset]
  refine ⟨1, Multiset.mem_toFinset.2 (mem_betaMultiset.2 ⟨⟨0, hs⟩,
    one_mem_unitFractions_iff.2 (hq ⟨0, hs⟩)⟩), Multiset.mem_map.2 ⟨0,
      Multiset.mem_range.2 (by rw [count_betaMultiset_one hq]; exact hs),
      by rw [fracWeightInt_one p q h_sum, Nat.cast_zero, add_zero]⟩⟩

theorem count_zero_zigZagHodgeMultiset_eq_one {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hs : 0 < s) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) (hq1 : ∃ j : Fin s, q j = 1) :
    zigZagHodgeCount p q 0 = 1 := by
  rw [zigZagHodgeCount_def, zigZagHodgeMultiset_eq_sum_beta_range hp hq]
  have hcount : ∀ t ∈ (betaMultiset q).toFinset,
      ((Multiset.range ((betaMultiset q).count t)).map
        fun l : ℕ ↦ fracWeightInt p q t + (l : ℤ)).count 0 = if t = 1 then 1 else 0 := by
    intro t ht; have ht_ioc := mem_Ioc_of_mem_betaMultiset (Multiset.mem_toFinset.1 ht)
    rcases eq_or_lt_of_le ht_ioc.2 with rfl | ht1
    · simp only [↓reduceIte, fracWeightInt_one p q h_sum, count_betaMultiset_one hq, zero_add]
      have hcast : ((Multiset.range s).map fun l : ℕ ↦ (l : ℤ)).count ((0 : ℕ) : ℤ) =
          (Multiset.range s).count 0 :=
        Multiset.count_map_eq_count' (Nat.cast : ℕ → ℤ) (Multiset.range s) Nat.cast_injective 0
      rw [Nat.cast_zero] at hcast
      rw [hcast]
      exact Multiset.count_eq_one_of_mem (Multiset.nodup_range s) (Multiset.mem_range.2 hs)
    · simp only [ht1.ne, ↓reduceIte, Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨l, _, hl⟩
      have hpos := fracWeightInt_pos_of_exists_one h_sum hq1 ht_ioc.1 ht1; omega
  have hsum_count :
      (∑ t ∈ (betaMultiset q).toFinset, (Multiset.range ((betaMultiset q).count t)).map
        fun l : ℕ ↦ fracWeightInt p q t + (l : ℤ)).count 0 =
      ∑ t ∈ (betaMultiset q).toFinset,
        ((Multiset.range ((betaMultiset q).count t)).map
          fun l : ℕ ↦ fracWeightInt p q t + (l : ℤ)).count 0 := by
    clear * -; induction (betaMultiset q).toFinset using Finset.induction with
    | empty => simp | insert t u htu ih => simp [Finset.sum_insert htu, ih]
  rw [hsum_count, Finset.sum_congr rfl hcount, Finset.sum_ite_eq']
  have h1mem : (1 : ℚ) ∈ (betaMultiset q).toFinset :=
    Multiset.mem_toFinset.2 (mem_betaMultiset.2 ⟨⟨0, hs⟩, one_mem_unitFractions_iff.2 (hq ⟨0, hs⟩)⟩)
  simp [h1mem]

/-! ### 4. Bridge between `PadicOrder` list constructions and `ZigZag` multiset constructions -/

private theorem gammaBlock_coe_eq_unitFractions (n : ℕ) :
    (gammaBlock n : Multiset ℚ) = unitFractions n := by
  have hnat : (((List.range n).map (· + 1) : List ℕ) : Multiset ℕ) = (Finset.Icc 1 n).val := by
    refine (Multiset.Nodup.ext ?_ (Finset.Icc 1 n).nodup).2 ?_
    · exact Multiset.coe_nodup.2 (List.nodup_range.map (fun _ _ h ↦ by omega))
    · intro k
      simp only [Multiset.mem_coe, List.mem_map, List.mem_range, Finset.mem_val, Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨hk1, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
  rw [gammaBlock_def, unitFractions_def, ← hnat, Multiset.map_coe, List.map_map]
  rfl

private theorem flatMap_coe_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = (l.map fun x ↦ (f x : Multiset β)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ← Multiset.coe_add, ih]

/-- The list `alphaList p` from `PadicOrder` has underlying multiset `alphaMultiset p`. -/
theorem alphaList_coe_eq_alphaMultiset {r : ℕ} (p : Fin r → ℕ) :
    (alphaList p : Multiset ℚ) = alphaMultiset p := by
  rw [alphaList_def, alphaMultiset_def, flatMap_coe_eq_sum, Fin.sum_univ_def]
  congr 1
  exact List.map_congr_left fun i _ ↦ gammaBlock_coe_eq_unitFractions (p i)

/-- The list `betaList q` from `PadicOrder` has underlying multiset `betaMultiset q`. -/
theorem betaList_coe_eq_betaMultiset {s : ℕ} (q : Fin s → ℕ) :
    (betaList q : Multiset ℚ) = betaMultiset q := by
  rw [betaList_def, betaMultiset_def, flatMap_coe_eq_sum, Fin.sum_univ_def]
  congr 1
  exact List.map_congr_left fun j _ ↦ gammaBlock_coe_eq_unitFractions (q j)

/-- `sortedCombinedList (alphaList p) (betaList q)` from `PadicOrder` coincides with
`combinedList p q` after encoding `DatumKind` as `Bool`. -/
theorem sortedCombinedList_eq_map_combinedList {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    sortedCombinedList (alphaList p) (betaList q) =
      (combinedList p q).map (fun x ↦ (x.val, x.kind.toBool)) := by
  have hperm : (sortedCombinedList (alphaList p) (betaList q)).Perm
      ((combinedList p q).map (fun x ↦ (x.val, x.kind.toBool))) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((sortedCombinedList (alphaList p) (betaList q) : List (ℚ × Bool)) :
        Multiset (ℚ × Bool)) =
        (alphaMultiset p).map (·, true) + (betaMultiset q).map (·, false) := by
      rw [Multiset.coe_eq_coe.2 (sortedCombinedList_perm (alphaList p) (betaList q)),
        ← Multiset.coe_add, ← Multiset.map_coe, ← Multiset.map_coe,
        alphaList_coe_eq_alphaMultiset, betaList_coe_eq_betaMultiset]
    have h2 : (((combinedList p q).map (fun x ↦ (x.val, x.kind.toBool)) : List (ℚ × Bool)) :
        Multiset (ℚ × Bool)) =
        (alphaMultiset p).map (·, true) + (betaMultiset q).map (·, false) := by
      rw [← Multiset.map_coe, combinedList_def, coe_zigZagList, taggedMultiset_def,
        Multiset.map_add, Multiset.map_map, Multiset.map_map]
      rfl
    rw [h1, h2]
  have hpair_rhs :
      ((combinedList p q).map (fun x ↦ (x.val, x.kind.toBool))).Pairwise zigZagRel := by
    rw [List.pairwise_map]
    refine (combinedList_pairwise_le p q).imp fun {a b} hab ↦ ?_
    rw [DatumItem.le_iff] at hab
    rw [zigZagRel_iff]
    exact hab
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Std.Antisymm.antisymm _ _ h1 h2)
    (sortedCombinedList_pairwise (alphaList p) (betaList q)) hpair_rhs

private theorem taggedZigZagHeight_map_eq_zigZagHeight (init : ℤ) (xs : List DatumItem) (k : ℕ) :
    taggedZigZagHeight init (xs.map fun x ↦ (x.val, x.kind.toBool)) k =
      zigZagHeight init xs k := by
  rw [taggedZigZagHeight_eq_add_countP, zigZagHeight_eq_init_add_count_sub, ← List.map_take,
    List.countP_map, List.countP_map]
  have hα : (xs.take k).countP ((fun x : ℚ × Bool ↦ x.2) ∘ fun x ↦ (x.val, x.kind.toBool)) =
      (xs.take k).countP (·.kind == .alpha) :=
    List.countP_congr fun x _ ↦ by rcases x with ⟨_, k⟩; cases k <;> simp
  have hβ : (xs.take k).countP ((fun x : ℚ × Bool ↦ !x.2) ∘ fun x ↦ (x.val, x.kind.toBool)) =
      (xs.take k).countP (·.kind == .beta) :=
    List.countP_congr fun x _ ↦ by rcases x with ⟨_, k⟩; cases k <;> simp
  rw [hα, hβ]

/-- The tagged zig-zag height `taggedZigZagHeight` from `PadicOrder` agrees identically with
`zigZagHeight` along `combinedList p q`. -/
theorem taggedZigZagHeight_sortedCombinedList_eq_zigZagHeight {r s : ℕ} (init : ℤ)
    (p : Fin r → ℕ) (q : Fin s → ℕ) (k : ℕ) :
    taggedZigZagHeight init (sortedCombinedList (alphaList p) (betaList q)) k =
      zigZagHeight init (combinedList p q) k := by
  rw [sortedCombinedList_eq_map_combinedList p q]
  exact taggedZigZagHeight_map_eq_zigZagHeight init (combinedList p q) k

end Papers.arxiv_2404_02834
