module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, Andrey Kupavskii,
   "Intersection Problems and a Correlation Inequality for Integer Sequences", arXiv:2408.08221,
   https://arxiv.org/abs/2408.08221, DOI: https://doi.org/10.1137/24m168550x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08221.Defs
public import Papers.arxiv_2408_08221.Correlation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Papers.arxiv_2408_08221.ClassicalBounds

/-!
# Extremal Sub-Alphabet $\vec{t}$-Intersecting Word Families

This module formalizes the sub-alphabet extremal bound for $\vec{t}$-intersecting families of
integer sequences (`0 ≤ t_i < s` for all `i ∈ [s]`) and its sharpness from the Introduction and
Section 2 of Peter Frankl and Andrey Kupavskii (*Intersection Problems and a Correlation Inequality
for Integer Sequences*, `arXiv:2408.08221`, CC BY 4.0). All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2408_08221.pMax_single_le_zpow`,
  `Papers.arxiv_2408_08221.pMax_single_eq_zpow`: single-letter extremal density for `0 ≤ t < s`.
- `Papers.arxiv_2408_08221.pMax_le_zpow_prefix_mul_keepSuffix`,
  `Papers.arxiv_2408_08221.pMax_le_zpow_neg_sum`: iterated suffix splitting chain and full
  sub-alphabet density bound.
- `Papers.arxiv_2408_08221.eq_empty_of_lt_sum_of_isWordTIntersecting`,
  `Papers.arxiv_2408_08221.card_div_pow_le_zpow_neg_sum_of_isWordTIntersecting`,
  `Papers.arxiv_2408_08221.card_le_pow_sub_sum_of_isWordTIntersecting`: emptiness above `n`,
  normalized density bound, and main cardinality bound `#ℱ ≤ s ^ (n - ∑ i, t i)`.
- `Papers.arxiv_2408_08221.blockCoords`, `Papers.arxiv_2408_08221.fixedBlockFamily`,
  `Papers.arxiv_2408_08221.isWordTIntersecting_fixedBlockFamily`,
  `Papers.arxiv_2408_08221.card_fixedBlockFamily`,
  `Papers.arxiv_2408_08221.maxTupleTInterCard_eq_pow_sub_sum`,
  `Papers.arxiv_2408_08221.pMax_eq_zpow_neg_sum`: disjoint-block coordinate-fixing construction
  and exact extremal values.
- `Papers.arxiv_2408_08221.exists_main_theorem_witness`: non-vacuity and hypothesis-sharpness
  witness on `Fin 5 → Fin 3`.

## Source correspondence

From `main.tex`:

- Line 113 (`ℱ ≠ ∅ ⟹ ∑ t_i ≤ n`): `eq_empty_of_lt_sum_of_isWordTIntersecting`.
- Lines 117–122 (`\label{thmmain}`, `\eqref{eq4}`):
  `card_div_pow_le_zpow_neg_sum_of_isWordTIntersecting`,
  `card_le_pow_sub_sum_of_isWordTIntersecting`, `blockCoords`, `fixedBlockFamily`,
  `isWordTIntersecting_fixedBlockFamily`, `card_fixedBlockFamily`,
  `maxTupleTInterCard_eq_pow_sub_sum`, `pMax_eq_zpow_neg_sum`.
- Lines 184–186 (single-letter density and iterated `\eqref{eq6}` chain):
  `pMax_single_le_zpow`, `pMax_single_eq_zpow`, `pMax_le_zpow_prefix_mul_keepSuffix`,
  `pMax_le_zpow_neg_sum`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_08221

open Finset

/-! ### 1. Single-letter extremal density for `0 ≤ t < s` -/

section SingleLetter

/-- Single-letter extremal density upper bound: for `1 ≤ s`, `0 ≤ t < s`, and `i : Fin s`,
`pMax n s (Pi.single i t) ≤ (s : ℝ) ^ (-(t : ℤ))`. -/
theorem pMax_single_le_zpow {n s t : ℕ} (hs : 1 ≤ s) (hts : t < s) (i : Fin s) :
    pMax n s (Pi.single i t) ≤ (s : ℝ) ^ (-(t : ℤ)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Pi.single_zero, pMax_zero n hs]; simp
  · obtain ⟨ℱ, hℱw, hℱeq⟩ := exists_maxTupleTInterCard n s (Pi.single i t)
    have hℱt : IsTupleTIntersecting t (ℱ : Set (Fin n → Fin s)) := by
      simpa only [Finset.sum_pi_single', mem_univ, ↓reduceIte] using hℱw.isTupleTIntersecting_sum
    rw [pMax_def, ← hℱeq]
    exact card_div_pow_le_inv_pow_of_isTupleTIntersecting ht hts hℱt

/-- Exact single-letter extremal density for all `0 ≤ t < s` with `t ≤ n`:
`pMax n s (Pi.single i t) = (s : ℝ) ^ (-(t : ℤ))`. -/
theorem pMax_single_eq_zpow {n s t : ℕ} (hs : 1 ≤ s) (hts : t < s) (htn : t ≤ n) (i : Fin s) :
    pMax n s (Pi.single i t) = (s : ℝ) ^ (-(t : ℤ)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Pi.single_zero, pMax_zero n hs]; simp
  · exact pMax_single_eq_inv_pow ht hts htn i

end SingleLetter

/-! ### 2. Iterated suffix splitting chain -/

section SuffixChain

private lemma pMax_keepSuffix_le_single_mul_keepSuffix_succ {n s r : ℕ} (hs : 1 ≤ s)
    (hrs : r < s) (t : Fin s → ℕ) :
    pMax n s (keepSuffix r t) ≤
      pMax n s (Pi.single ⟨r, hrs⟩ (t ⟨r, hrs⟩)) * pMax n s (keepSuffix (r + 1) t) := by
  by_cases hrlt : r + 1 < s
  · have hsplit := pMax_le_pMax_keepPrefix_mul_keepSuffix (n := n) (Nat.succ_pos r) hrlt
      (keepSuffix r t)
    have hpref : keepPrefix (r + 1) (keepSuffix r t) = Pi.single ⟨r, hrs⟩ (t ⟨r, hrs⟩) := by
      ext j; by_cases hj : j = ⟨r, hrs⟩
      · subst hj; simp
      · have hjv : j.val ≠ r := fun h ↦ hj (Fin.ext h)
        by_cases hjlt : j.val < r + 1
        · simp [hj, hjlt, show ¬ r ≤ j.val by omega]
        · simp [hj, hjlt]
    have hsuff : keepSuffix (r + 1) (keepSuffix r t) = keepSuffix (r + 1) t := by
      ext j; by_cases hjge : r + 1 ≤ j.val <;> simp [hjge, show r + 1 ≤ j.val → r ≤ j.val by omega]
    rwa [hpref, hsuff] at hsplit
  · have hrs_eq : r + 1 = s := by omega
    have hsingle : keepSuffix r t = Pi.single ⟨r, hrs⟩ (t ⟨r, hrs⟩) := by
      ext j; by_cases hj : j = ⟨r, hrs⟩
      · subst hj; simp
      · have hjv : j.val ≠ r := fun h ↦ hj (Fin.ext h)
        simp [hj, show ¬ r ≤ j.val by have := j.isLt; omega]
    rw [hsingle, hrs_eq, keepSuffix_self, pMax_zero n hs, mul_one]

/-- **Iterated suffix splitting bound**: for `1 ≤ s`, `r ≤ s`, and `t : Fin s → ℕ` satisfying
`t i < s` for all `i` with `i.val < r`,
`pMax n s t ≤ s ^ (-(∑_{i < r} t_i)) * pMax n s (keepSuffix r t)`. -/
theorem pMax_le_zpow_prefix_mul_keepSuffix {n s r : ℕ} (hs : 1 ≤ s) (hrs : r ≤ s)
    {t : Fin s → ℕ} (hts : ∀ i : Fin s, i.val < r → t i < s) :
    pMax n s t ≤
      (s : ℝ) ^ (-(∑ i ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < r), (t i : ℤ))) *
        pMax n s (keepSuffix r t) := by
  induction r with
  | zero =>
    have hem : Finset.univ.filter (fun j : Fin s ↦ j.val < 0) = ∅ := by ext j; simp
    rw [hem, Finset.sum_empty, neg_zero, zpow_zero, keepSuffix_zero, one_mul]
  | succ r ih =>
    have hrs_lt : r < s := hrs
    have ih_step := ih (Nat.le_of_succ_le hrs) (fun i hi ↦ hts i (Nat.lt_succ_of_lt hi))
    have hsingle := pMax_single_le_zpow (n := n) hs (hts ⟨r, hrs_lt⟩ (Nat.lt_succ_self r))
      ⟨r, hrs_lt⟩
    have hs_pos : (0 : ℝ) < s := by positivity
    have hstep : pMax n s (keepSuffix r t) ≤
        (s : ℝ) ^ (-(t ⟨r, hrs_lt⟩ : ℤ)) * pMax n s (keepSuffix (r + 1) t) :=
      (pMax_keepSuffix_le_single_mul_keepSuffix_succ (n := n) hs hrs_lt t).trans
        (mul_le_mul_of_nonneg_right hsingle (pMax_nonneg _ _ _))
    have hfilt : Finset.univ.filter (fun j : Fin s ↦ j.val < r + 1) =
        insert ⟨r, hrs_lt⟩ (Finset.univ.filter (fun j : Fin s ↦ j.val < r)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Fin.ext_iff, true_and]
      omega
    have hnot : (⟨r, hrs_lt⟩ : Fin s) ∉ Finset.univ.filter (fun j : Fin s ↦ j.val < r) := by simp
    set S : ℤ := ∑ i ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < r), (t i : ℤ)
    calc pMax n s t ≤ (s : ℝ) ^ (-S) * pMax n s (keepSuffix r t) := ih_step
      _ ≤ (s : ℝ) ^ (-S) * ((s : ℝ) ^ (-(t ⟨r, hrs_lt⟩ : ℤ)) * pMax n s (keepSuffix (r + 1) t)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((s : ℝ) ^ (-(t ⟨r, hrs_lt⟩ : ℤ)) * (s : ℝ) ^ (-S)) * pMax n s (keepSuffix (r + 1) t) :=
          by rw [← mul_assoc, mul_comm ((s : ℝ) ^ (-(t ⟨r, hrs_lt⟩ : ℤ)))]
      _ = (s : ℝ) ^ (-(∑ i ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < r + 1), (t i : ℤ))) *
            pMax n s (keepSuffix (r + 1) t) := by
          rw [← zpow_add₀ hs_pos.ne', ← neg_add, hfilt, Finset.sum_insert hnot]

/-- **Sub-alphabet extremal density bound**: for `1 ≤ s` and `t : Fin s → ℕ` with `t i < s` for
all `i : Fin s`, `pMax n s t ≤ (s : ℝ) ^ (-(∑ i : Fin s, (t i : ℤ)))`. -/
theorem pMax_le_zpow_neg_sum {n s : ℕ} (hs : 1 ≤ s) {t : Fin s → ℕ}
    (hts : ∀ i : Fin s, t i < s) :
    pMax n s t ≤ (s : ℝ) ^ (-(∑ i : Fin s, (t i : ℤ))) := by
  have h := pMax_le_zpow_prefix_mul_keepSuffix (n := n) hs le_rfl (fun i _ ↦ hts i)
  have hall : Finset.univ.filter (fun j : Fin s ↦ j.val < s) = Finset.univ := by ext j; simp
  rwa [hall, keepSuffix_self, pMax_zero n hs, mul_one] at h

end SuffixChain

/-! ### 3. Main sub-alphabet bound and exact extremal value -/

section MainBoundAndSharpness

/-- When `n < ∑ i, t i`, any `t`-intersecting word family `ℱ : Finset (Fin n → Fin s)` is
empty. -/
theorem eq_empty_of_lt_sum_of_isWordTIntersecting {n s : ℕ} {t : Fin s → ℕ}
    (htn : n < ∑ i : Fin s, t i) {ℱ : Finset (Fin n → Fin s)}
    (hℱ : IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    ℱ = ∅ := by
  by_contra hne
  have hle := hℱ.sum_le_card (Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
  rw [Fintype.card_fin] at hle; omega

/-- Normalized density bound for `t`-intersecting word families over alphabets of size `2 ≤ s`
when `t i < s` for all `i : Fin s`: `(#ℱ : ℝ) / (s : ℝ) ^ n ≤ (s : ℝ) ^ (-(∑ i, (t i : ℤ)))`. -/
theorem card_div_pow_le_zpow_neg_sum_of_isWordTIntersecting {n s : ℕ} (hs : 2 ≤ s)
    {t : Fin s → ℕ} (hts : ∀ i : Fin s, t i < s) {ℱ : Finset (Fin n → Fin s)}
    (hℱ : IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    (#ℱ : ℝ) / (s : ℝ) ^ n ≤ (s : ℝ) ^ (-(∑ i : Fin s, (t i : ℤ))) :=
  (card_div_pow_le_pMax hℱ).trans (pMax_le_zpow_neg_sum (by omega) hts)

/-- **Sub-alphabet intersection bound for word families**: if `2 ≤ s`, `∑ i, t i ≤ n`,
`t i < s` for all `i : Fin s`, and `ℱ : Finset (Fin n → Fin s)` is `t`-intersecting, then
`#ℱ ≤ s ^ (n - ∑ i, t i)`. -/
theorem card_le_pow_sub_sum_of_isWordTIntersecting {n s : ℕ} (hs : 2 ≤ s)
    {t : Fin s → ℕ} (htn : ∑ i : Fin s, t i ≤ n) (hts : ∀ i : Fin s, t i < s)
    {ℱ : Finset (Fin n → Fin s)} (hℱ : IsWordTIntersecting t (ℱ : Set (Fin n → Fin s))) :
    #ℱ ≤ s ^ (n - ∑ i : Fin s, t i) := by
  have hs_pos : (0 : ℝ) < s := by positivity
  have hdens := card_div_pow_le_zpow_neg_sum_of_isWordTIntersecting hs hts hℱ
  rw [div_le_iff₀ (pow_pos hs_pos n)] at hdens
  set T := ∑ i : Fin s, t i
  have hpow : (s : ℝ) ^ (-(T : ℤ)) * (s : ℝ) ^ n = (s : ℝ) ^ (n - T) := by
    rw [show (s : ℝ) ^ n = (s : ℝ) ^ T * (s : ℝ) ^ (n - T) by
      rw [← pow_add, Nat.add_sub_of_le htn], zpow_neg, zpow_natCast,
      inv_mul_cancel_left₀ (pow_ne_zero T hs_pos.ne')]
  rw [show (∑ i : Fin s, (t i : ℤ)) = (T : ℤ) by simp [T]] at hdens
  exact_mod_cast (hdens.trans_eq hpow)

private def prefixThresholdSum {s : ℕ} (t : Fin s → ℕ) (i : Fin s) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), t j

private lemma prefixThresholdSum_add_le_of_lt {s : ℕ} (t : Fin s → ℕ) {i i' : Fin s}
    (h : i < i') : prefixThresholdSum t i + t i ≤ prefixThresholdSum t i' := by
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < i') := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.elim (fun hji ↦ hji ▸ h) (fun hjlt ↦ hjlt.trans h)
  rw [add_comm, show t i + prefixThresholdSum t i =
    ∑ j ∈ insert i (Finset.univ.filter (· < i)), t j from (Finset.sum_insert hnot).symm]
  exact Finset.sum_le_sum_of_subset hsub

private lemma prefixThresholdSum_add_le_sum {s : ℕ} (t : Fin s → ℕ) (i : Fin s) :
    prefixThresholdSum t i + t i ≤ ∑ j : Fin s, t j := by
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [add_comm, show t i + prefixThresholdSum t i =
    ∑ j ∈ insert i (Finset.univ.filter (· < i)), t j from (Finset.sum_insert hnot).symm]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The `i`-th contiguous coordinate block `[∑_{j < i} t_j, ∑_{j < i} t_j + t_i)` inside `Fin n`
associated with a threshold vector `t : Fin s → ℕ`. -/
def blockCoords (n : ℕ) {s : ℕ} (t : Fin s → ℕ) (i : Fin s) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦
    (∑ j ∈ Finset.univ.filter (· < i), t j) ≤ k.val ∧
      k.val < (∑ j ∈ Finset.univ.filter (· < i), t j) + t i

/-- Definitional unfolding of `blockCoords`. -/
theorem blockCoords_def (n : ℕ) {s : ℕ} (t : Fin s → ℕ) (i : Fin s) :
    blockCoords n t i =
      Finset.univ.filter fun k : Fin n ↦
        (∑ j ∈ Finset.univ.filter (· < i), t j) ≤ k.val ∧
          k.val < (∑ j ∈ Finset.univ.filter (· < i), t j) + t i := rfl

/-- Membership characterization for `blockCoords`. -/
@[simp, grind =] theorem mem_blockCoords {n s : ℕ} {t : Fin s → ℕ} {i : Fin s} {k : Fin n} :
    k ∈ blockCoords n t i ↔
      (∑ j ∈ Finset.univ.filter (· < i), t j) ≤ k.val ∧
        k.val < (∑ j ∈ Finset.univ.filter (· < i), t j) + t i := by
  simp [blockCoords_def]

private lemma pairwiseDisjoint_blockCoords (n : ℕ) {s : ℕ} (t : Fin s → ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin s)) (blockCoords n t) := by
  intro i _ i' _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro k hki hki'; rw [mem_blockCoords] at hki hki'
  change prefixThresholdSum t i ≤ k.val ∧ k.val < prefixThresholdSum t i + t i at hki
  change prefixThresholdSum t i' ≤ k.val ∧ k.val < prefixThresholdSum t i' + t i' at hki'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := prefixThresholdSum_add_le_of_lt t hlt; omega
  · have := prefixThresholdSum_add_le_of_lt t hgt; omega

private lemma card_blockCoords {n s : ℕ} {t : Fin s → ℕ} (htn : ∑ j : Fin s, t j ≤ n)
    (i : Fin s) : #(blockCoords n t i) = t i := by
  have hbound : prefixThresholdSum t i + t i ≤ n :=
    (prefixThresholdSum_add_le_sum t i).trans htn
  let f : Fin (t i) → Fin n := fun m ↦ ⟨prefixThresholdSum t i + m.val, by omega⟩
  have heq : blockCoords n t i = (Finset.univ : Finset (Fin (t i))).image f := by
    ext k; simp only [mem_blockCoords, Finset.mem_image, Finset.mem_univ, true_and]
    change (prefixThresholdSum t i ≤ k.val ∧ k.val < prefixThresholdSum t i + t i) ↔
      ∃ m : Fin (t i), f m = k
    exact ⟨fun ⟨hle, hlt⟩ ↦ ⟨⟨k.val - prefixThresholdSum t i, by omega⟩,
      Fin.ext (by dsimp [f]; omega)⟩, fun ⟨m, hm⟩ ↦ hm ▸ ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩⟩
  rw [heq, Finset.card_image_of_injective Finset.univ (fun _ _ h ↦
    Fin.ext (by simpa [f] using Fin.ext_iff.mp h)), Finset.card_univ, Fintype.card_fin]

private lemma biUnion_blockCoords {n s : ℕ} {t : Fin s → ℕ} (htn : ∑ j : Fin s, t j ≤ n) :
    (Finset.univ : Finset (Fin s)).biUnion (blockCoords n t) =
      Finset.univ.filter (fun k : Fin n ↦ k.val < ∑ j : Fin s, t j) := by
  set T := ∑ j : Fin s, t j
  have hsub : (Finset.univ : Finset (Fin s)).biUnion (blockCoords n t) ⊆
      Finset.univ.filter (fun k : Fin n ↦ k.val < T) := fun k hk ↦ by
    obtain ⟨i, _, hki⟩ := Finset.mem_biUnion.mp hk
    rw [mem_blockCoords] at hki
    have hi_le := prefixThresholdSum_add_le_sum t i
    change prefixThresholdSum t i ≤ k.val ∧ k.val < prefixThresholdSum t i + t i at hki
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
  have hcard_lhs : #((Finset.univ : Finset (Fin s)).biUnion (blockCoords n t)) = T := by
    rw [Finset.card_biUnion (fun i _ i' _ hne ↦
      pairwiseDisjoint_blockCoords n t trivial trivial hne)]
    exact Finset.sum_congr rfl fun i _ ↦ card_blockCoords htn i
  have hcard_rhs : #(Finset.univ.filter (fun k : Fin n ↦ k.val < T)) = T := by
    let g : Fin T → Fin n := fun m ↦ ⟨m.val, by omega⟩
    have hg : Function.Injective g := fun _ _ h ↦ Fin.ext (by simpa [g] using Fin.ext_iff.mp h)
    have heq : Finset.univ.filter (fun k : Fin n ↦ k.val < T) =
        (Finset.univ : Finset (Fin T)).image g := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
    rw [heq, Finset.card_image_of_injective Finset.univ hg, Finset.card_univ, Fintype.card_fin]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lhs, hcard_rhs])

/-- The extremal coordinate-fixing word family in `Fin n → Fin s` whose members fix every
coordinate in `blockCoords n t i` to letter `i` and vary freely on the remaining coordinates. -/
def fixedBlockFamily (n : ℕ) {s : ℕ} (t : Fin s → ℕ) : Finset (Fin n → Fin s) :=
  Finset.univ.filter fun y ↦ ∀ i : Fin s, ∀ k ∈ blockCoords n t i, y k = i

/-- Definitional unfolding of `fixedBlockFamily`. -/
theorem fixedBlockFamily_def (n : ℕ) {s : ℕ} (t : Fin s → ℕ) :
    fixedBlockFamily n t =
      Finset.univ.filter fun y ↦ ∀ i : Fin s, ∀ k ∈ blockCoords n t i, y k = i := rfl

/-- Membership characterization for `fixedBlockFamily`. -/
@[simp, grind =] theorem mem_fixedBlockFamily {n s : ℕ} {t : Fin s → ℕ} {y : Fin n → Fin s} :
    y ∈ fixedBlockFamily n t ↔ ∀ i : Fin s, ∀ k ∈ blockCoords n t i, y k = i := by
  simp [fixedBlockFamily_def]

/-- Whenever `∑ i, t i ≤ n`, `fixedBlockFamily n t` is `t`-intersecting. -/
theorem isWordTIntersecting_fixedBlockFamily {n s : ℕ} {t : Fin s → ℕ}
    (htn : ∑ i : Fin s, t i ≤ n) :
    IsWordTIntersecting t (fixedBlockFamily n t : Set (Fin n → Fin s)) := by
  rw [isWordTIntersecting_iff]; intro y hy z hz a
  rw [mem_coe, mem_fixedBlockFamily] at hy hz; rw [← card_blockCoords htn a]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_inter.mpr ⟨mem_coordLetterSet.mpr (hy a k hk), mem_coordLetterSet.mpr (hz a k hk)⟩

/-- Whenever `∑ i, t i ≤ n`, `#(fixedBlockFamily n t) = s ^ (n - ∑ i, t i)`. -/
theorem card_fixedBlockFamily {n s : ℕ} {t : Fin s → ℕ} (htn : ∑ i : Fin s, t i ≤ n) :
    #(fixedBlockFamily n t) = s ^ (n - ∑ i : Fin s, t i) := by
  classical
  set T := ∑ i : Fin s, t i
  have hex : ∀ (k : Fin n), k.val < T → ∃ i : Fin s, k ∈ blockCoords n t i := fun k hk ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp
      ((biUnion_blockCoords htn).symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    exact ⟨i, hi⟩
  let buildWord : (Fin (n - T) → Fin s) → (Fin n → Fin s) := fun g k ↦
    if hk : k.val < T then (hex k hk).choose else g ⟨k.val - T, by omega⟩
  have hbuild_mem : ∀ g : Fin (n - T) → Fin s, buildWord g ∈ fixedBlockFamily n t := fun g ↦ by
    rw [mem_fixedBlockFamily]; intro i k hki
    have hmem : k ∈ Finset.univ.filter (fun m : Fin n ↦ m.val < T) := by
      rw [← biUnion_blockCoords htn]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hki⟩
    have hkT : k.val < T := (Finset.mem_filter.mp hmem).2
    simp only [buildWord, hkT, ↓reduceDIte]
    by_contra hne
    exact Finset.disjoint_left.mp (pairwiseDisjoint_blockCoords n t trivial trivial hne)
      (hex k hkT).choose_spec hki
  let e : fixedBlockFamily n t ≃ (Fin (n - T) → Fin s) :=
    ⟨fun y m ↦ y.1 ⟨T + m.val, by omega⟩,
     fun g ↦ ⟨buildWord g, hbuild_mem g⟩,
     fun y ↦ Subtype.ext (funext fun k ↦ by
       by_cases hk : k.val < T
       · simp only [buildWord, hk, ↓reduceDIte]
         exact ((mem_fixedBlockFamily.mp y.2) _ k (hex k hk).choose_spec).symm
       · simp only [buildWord, hk, ↓reduceDIte]
         exact congrArg y.1 (Fin.ext (by dsimp; omega))),
     fun g ↦ funext fun m ↦ by
       have hnot : ¬ T + m.val < T := by omega
       simp only [buildWord, hnot, ↓reduceDIte]
       exact congrArg g (Fin.ext (by dsimp; omega))⟩
  have hcard := Fintype.card_congr e
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard

/-- Exact extremal cardinality of `t`-intersecting word families in `Fin n → Fin s` for `2 ≤ s`,
`∑ i, t i ≤ n`, and `∀ i, t i < s`: `maxTupleTInterCard n s t = s ^ (n - ∑ i, t i)`. -/
theorem maxTupleTInterCard_eq_pow_sub_sum {n s : ℕ} (hs : 2 ≤ s) {t : Fin s → ℕ}
    (htn : ∑ i : Fin s, t i ≤ n) (hts : ∀ i : Fin s, t i < s) :
    maxTupleTInterCard n s t = s ^ (n - ∑ i : Fin s, t i) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, heq⟩ := exists_maxTupleTInterCard n s t
    exact heq ▸ card_le_pow_sub_sum_of_isWordTIntersecting hs htn hts hℱ
  · rw [← card_fixedBlockFamily htn]
    exact card_le_maxTupleTInterCard (isWordTIntersecting_fixedBlockFamily htn)

/-- Exact extremal density `pMax n s t = (s : ℝ) ^ (-(∑ i, (t i : ℤ)))` for `2 ≤ s`,
`∑ i, t i ≤ n`, and `∀ i, t i < s`. -/
theorem pMax_eq_zpow_neg_sum {n s : ℕ} (hs : 2 ≤ s) {t : Fin s → ℕ}
    (htn : ∑ i : Fin s, t i ≤ n) (hts : ∀ i : Fin s, t i < s) :
    pMax n s t = (s : ℝ) ^ (-(∑ i : Fin s, (t i : ℤ))) := by
  have hs_pos : (0 : ℝ) < s := by positivity
  rw [pMax_def, maxTupleTInterCard_eq_pow_sub_sum hs htn hts, Nat.cast_pow]
  set T := ∑ i : Fin s, t i
  rw [show (∑ i : Fin s, (t i : ℤ)) = (T : ℤ) by simp [T],
    show (s : ℝ) ^ n = (s : ℝ) ^ (n - T) * (s : ℝ) ^ T by rw [← pow_add, Nat.sub_add_cancel htn],
    zpow_neg, zpow_natCast, div_mul_cancel_left₀ (pow_ne_zero (n - T) hs_pos.ne'), inv_eq_one_div]

end MainBoundAndSharpness

/-! ### 4. Non-vacuity and hypothesis-sharpness witness -/

section Witnesses

/-- Concrete non-vacuity and hypothesis-sharpness witness on `Fin 5 → Fin 3`:
- At `s = 3, n = 5, t = ![2, 1, 1]`, all hypotheses (`2 ≤ 3`, `∑ i, t i = 4 ≤ 5`, and
  `∀ i, t i < 3`) hold jointly on the nontrivial space `Fin 5 → Fin 3`, and `fixedBlockFamily`
  attains the exact extremal bound `maxTupleTInterCard 5 3 ![2, 1, 1] = 3 ^ (5 - 4) = 3` and
  `pMax 5 3 ![2, 1, 1] = 3 ^ (-4)`.
- Dropping `∀ i, t i < s` at `s = 3, n = 5, t' = ![3, 0, 0]` (`∑ i, t' i = 3 ≤ 5`, `t' 0 = 3`),
  the Hamming-ball family `{y : Fin 5 → Fin 3 | 4 ≤ #{j | y j = 0}}` is `![3, 0, 0]`-intersecting
  of cardinality `11 > 3 ^ (5 - 3) = 9`, strictly exceeding `s ^ (n - ∑ i, t' i)`. -/
theorem exists_main_theorem_witness :
    let t : Fin 3 → ℕ := ![2, 1, 1]
    let ℱ : Finset (Fin 5 → Fin 3) := fixedBlockFamily 5 t
    let t' : Fin 3 → ℕ := ![3, 0, 0]
    let ℱ' : Finset (Fin 5 → Fin 3) :=
      Finset.univ.filter (fun y : Fin 5 → Fin 3 ↦ 4 ≤ #(Finset.univ.filter fun j ↦ y j = 0))
    Nontrivial (Fin 5 → Fin 3) ∧
      ∑ i : Fin 3, t i = 4 ∧ ∑ i : Fin 3, t i ≤ 5 ∧ (∀ i : Fin 3, t i < 3) ∧
      IsWordTIntersecting t (ℱ : Set (Fin 5 → Fin 3)) ∧
      #ℱ = 3 ∧ maxTupleTInterCard 5 3 t = 3 ∧ pMax 5 3 t = (3 : ℝ) ^ (-(4 : ℤ)) ∧
      ∑ i : Fin 3, t' i = 3 ∧ ∑ i : Fin 3, t' i ≤ 5 ∧ ¬ (∀ i : Fin 3, t' i < 3) ∧
      IsWordTIntersecting t' (ℱ' : Set (Fin 5 → Fin 3)) ∧
      #ℱ' = 11 ∧ 3 ^ (5 - ∑ i : Fin 3, t' i) < #ℱ' := by
  dsimp only
  let t : Fin 3 → ℕ := ![2, 1, 1]; let ℱ : Finset (Fin 5 → Fin 3) := fixedBlockFamily 5 t
  let t' : Fin 3 → ℕ := ![3, 0, 0]
  let ℱ' : Finset (Fin 5 → Fin 3) :=
    Finset.univ.filter (fun y : Fin 5 → Fin 3 ↦ 4 ≤ #(Finset.univ.filter fun j ↦ y j = 0))
  have ht_sum : ∑ i : Fin 3, t i = 4 := by decide
  have ht_le : ∑ i : Fin 3, t i ≤ 5 := by omega
  have ht_lt : ∀ i : Fin 3, t i < 3 := fun i ↦ by fin_cases i <;> decide
  have hℱ_card : #ℱ = 3 := by rw [card_fixedBlockFamily ht_le, ht_sum]; norm_num
  have hmax : maxTupleTInterCard 5 3 t = 3 := by
    rw [maxTupleTInterCard_eq_pow_sub_sum (by omega) ht_le ht_lt, ht_sum]; norm_num
  have hpmax : pMax 5 3 t = (3 : ℝ) ^ (-(4 : ℤ)) := by
    rw [pMax_eq_zpow_neg_sum (by omega) ht_le ht_lt,
      show (∑ i : Fin 3, (t i : ℤ)) = 4 by exact_mod_cast ht_sum]; norm_num
  have ht'_sum : ∑ i : Fin 3, t' i = 3 := by decide
  have ht'_le : ∑ i : Fin 3, t' i ≤ 5 := by omega
  have ht'_not_lt : ¬ (∀ i : Fin 3, t' i < 3) := fun h ↦ absurd (h 0) (by decide)
  have hℱ'_int : IsWordTIntersecting t' (ℱ' : Set (Fin 5 → Fin 3)) := by
    rw [isWordTIntersecting_iff]; intro y hy z hz a; fin_cases a
    · rw [mem_coe, Finset.mem_filter] at hy hz
      have hy0 : 4 ≤ #(coordLetterSet y 0) := by
        rw [show coordLetterSet y 0 = Finset.univ.filter (fun j ↦ y j = 0) by ext j; simp]
        exact hy.2
      have hz0 : 4 ≤ #(coordLetterSet z 0) := by
        rw [show coordLetterSet z 0 = Finset.univ.filter (fun j ↦ z j = 0) by ext j; simp]
        exact hz.2
      have hunion : #(coordLetterSet y 0 ∪ coordLetterSet z 0) ≤ 5 := by
        simpa using (coordLetterSet y 0 ∪ coordLetterSet z 0).card_le_univ
      have hadd := Finset.card_union_add_card_inter (coordLetterSet y 0) (coordLetterSet z 0)
      change 3 ≤ #(coordLetterSet y 0 ∩ coordLetterSet z 0); omega
    · simp [t']
    · simp [t']
  have hℱ'_card : #ℱ' = 11 := by decide
  have hℱ'_gt : 3 ^ (5 - ∑ i : Fin 3, t' i) < #ℱ' := by rw [ht'_sum, hℱ'_card]; norm_num
  exact ⟨inferInstance, ht_sum, ht_le, ht_lt, isWordTIntersecting_fixedBlockFamily ht_le, hℱ_card,
    hmax, hpmax, ht'_sum, ht'_le, ht'_not_lt, hℱ'_int, hℱ'_card, hℱ'_gt⟩

end Witnesses

end Papers.arxiv_2408_08221
