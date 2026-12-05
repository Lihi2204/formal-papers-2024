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

public import Papers.arxiv_2404_02834.ZigZag
public import Papers.arxiv_2404_02834.ZigZagWeights

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Derived Primitive Hypergeometric Data, V-Ditch Cancellation, and Worked Examples

This module formalizes the derived primitive hypergeometric datum $HD^{\mathrm{red}}$, V-ditch
cancellation, minimal-height normalization, and worked examples for Long and Yang, *Hodge numbers
of hypergeometric data* (`arXiv:2404.02834`):

1. **Derived primitive datum $HD^{\mathrm{red}}$ and V-ditch decomposition**: `reducedAlpha`,
   `reducedBeta`, `reducedZigZagHodgeMultiset`, `zigZagBetaHeights_cons_pair`, and
   `zigZagHodgeMultiset_eq_reduced_add_ditches`.
2. **Normalization**: `normalizeMultiset`, `normalizedReducedHodgeMultiset`, and shift invariance
   (`normalizeMultiset_map_add`, `normalizedReducedHodgeMultiset_eq_of_init`).
3. **Worked examples**: `[3, -1, -1, -1]`, `[4, 4, 2, -3, -6, -1]`, and `[5, -2, -2, -1]`.

## Main declarations

* `Papers.«arxiv-2404.02834».reducedAlpha`, `Papers.«arxiv-2404.02834».reducedBeta`,
  `Papers.«arxiv-2404.02834».reducedZigZagHodgeMultiset`
* `Papers.«arxiv-2404.02834».zigZagBetaHeights_cons_pair`,
  `Papers.«arxiv-2404.02834».zigZagHodgeMultiset_eq_reduced_add_ditches`
* `Papers.«arxiv-2404.02834».normalizeMultiset`,
  `Papers.«arxiv-2404.02834».normalizedReducedHodgeMultiset`
* `Papers.«arxiv-2404.02834».example3111_hodgeMultiset`,
  `Papers.«arxiv-2404.02834».example3111_reducedAlpha`,
  `Papers.«arxiv-2404.02834».example3111_reducedBeta`,
  `Papers.«arxiv-2404.02834».example3111_normalizedReduced`
* `Papers.«arxiv-2404.02834».example442361_hodgeCount`,
  `Papers.«arxiv-2404.02834».example442361_normalizedReduced`,
  `Papers.«arxiv-2404.02834».example5221_hodgeCount`

## Source correspondence

Formalized from `Hodge-arxiv.tex` (`arXiv:2404.02834`):
* `HD^{red}`: `reducedAlpha`, `reducedBeta`, `reducedZigZagHodgeMultiset`, `normalizeMultiset`,
  `normalizedReducedHodgeMultiset`, `zigZagBetaHeights_cons_pair`,
  `zigZagHodgeMultiset_eq_reduced_add_ditches`.
* Examples `[3,-1,-1,-1]`, `[4,4,2,-3,-6,-1]`, `[5,-2,-2,-1]`: `example3111_*`,
  `example442361_*`, `example5221_*`.
-/

public section

namespace Papers.arxiv_2404_02834

open Finset

/-! ### 1. Derived primitive datum $HD^{\mathrm{red}}$, V-ditch cancellation, and normalization -/

/-- Numerator multiset of the derived primitive hypergeometric datum `HD^{red}`. -/
def reducedAlpha {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) : Multiset ℚ :=
  alphaMultiset p - betaMultiset q

/-- Denominator multiset of the derived primitive hypergeometric datum `HD^{red}`. -/
def reducedBeta {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) : Multiset ℚ :=
  betaMultiset q - alphaMultiset p

/-- Definitional unfolding of `reducedAlpha`. -/
theorem reducedAlpha_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    reducedAlpha p q = alphaMultiset p - betaMultiset q := by rfl

/-- Definitional unfolding of `reducedBeta`. -/
theorem reducedBeta_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    reducedBeta p q = betaMultiset q - alphaMultiset p := by rfl

theorem reducedAlpha_add_inter {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    reducedAlpha p q + (alphaMultiset p ∩ betaMultiset q) = alphaMultiset p := by
  ext x
  simp only [reducedAlpha_def, Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
  omega

theorem reducedBeta_add_inter {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    reducedBeta p q + (alphaMultiset p ∩ betaMultiset q) = betaMultiset q := by
  ext x
  simp only [reducedBeta_def, Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
  omega

theorem disjoint_reducedAlpha_reducedBeta {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    Disjoint (reducedAlpha p q) (reducedBeta p q) := by
  rw [Multiset.disjoint_iff_ne]; intro x hxa y hxb rfl
  rw [reducedAlpha_def] at hxa; rw [reducedBeta_def] at hxb
  have h1 := Multiset.mem_sub.1 hxa; have h2 := Multiset.mem_sub.1 hxb; omega

theorem card_reducedAlpha_eq_card_reducedBeta {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) :
    (reducedAlpha p q).card = (reducedBeta p q).card := by
  have ha := congrArg Multiset.card (reducedAlpha_add_inter p q)
  have hb := congrArg Multiset.card (reducedBeta_add_inter p q)
  rw [Multiset.card_add, card_alphaMultiset] at ha
  rw [Multiset.card_add, card_betaMultiset] at hb; omega

/-- Raw Hodge-Tate multiset of `HD^{red}` starting at height `r`. -/
def reducedZigZagHodgeMultiset {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) : Multiset ℤ :=
  (zigZagBetaHeights (r : ℤ) (zigZagList (reducedAlpha p q) (reducedBeta p q)) : Multiset ℤ)

/-- Definitional unfolding of `reducedZigZagHodgeMultiset`. -/
theorem reducedZigZagHodgeMultiset_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    reducedZigZagHodgeMultiset p q =
      (zigZagBetaHeights (r : ℤ) (zigZagList (reducedAlpha p q) (reducedBeta p q)) : Multiset ℤ) :=
  by rfl

/-- Adding a matched pair `(x, .beta), (x, .alpha)` to `(α, β)` inserts a single V-ditch height
`init + #{a ∈ α | a < x} - #{b ∈ β | b ≤ x} - 1` into `zigZagBetaHeights`. -/
theorem zigZagBetaHeights_cons_pair (init : ℤ) (α β : Multiset ℚ) (x : ℚ) :
    (zigZagBetaHeights init (zigZagList (x ::ₘ α) (x ::ₘ β)) : Multiset ℤ) =
      (init + ((α.filter (· < x)).card : ℤ) - ((β.filter (· ≤ x)).card : ℤ) - 1) ::ₘ
        (zigZagBetaHeights init (zigZagList α β) : Multiset ℤ) := by
  set xs := zigZagList α β
  set l₁ := xs.filter fun y ↦ y ≤ (⟨x, .beta⟩ : DatumItem)
  set l₂ := xs.filter fun y ↦ (⟨x, .beta⟩ : DatumItem) < y
  have hxs_split : xs = l₁ ++ l₂ := by
    have hsplit : ∀ l : List DatumItem, l.Pairwise (· ≤ ·) →
        l = (l.filter fun y ↦ decide (y ≤ (⟨x, .beta⟩ : DatumItem))) ++
          (l.filter fun y ↦ decide ((⟨x, .beta⟩ : DatumItem) < y)) := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ihl =>
        rw [List.pairwise_cons] at hl
        by_cases ha : a ≤ (⟨x, .beta⟩ : DatumItem)
        · have hnot : ¬ (⟨x, .beta⟩ : DatumItem) < a := not_lt_of_ge ha
          simp only [List.filter_cons, decide_eq_true ha, decide_eq_false hnot, ↓reduceIte,
            Bool.false_eq_true, List.cons_append]
          exact congrArg (a :: ·) (ihl hl.2)
        · have hlt : (⟨x, .beta⟩ : DatumItem) < a := lt_of_not_ge ha
          have hl1 : (l.filter fun y ↦ decide (y ≤ (⟨x, .beta⟩ : DatumItem))) = [] :=
            List.filter_eq_nil_iff.2 fun y hy hle ↦
              ha (le_trans (hl.1 y hy) (of_decide_eq_true hle))
          have hl2 : (l.filter fun y ↦ decide ((⟨x, .beta⟩ : DatumItem) < y)) = l :=
            List.filter_eq_self.2 fun y hy ↦ decide_eq_true (lt_of_lt_of_le hlt (hl.1 y hy))
          simp [ha, hlt, hl1, hl2]
    exact hsplit xs (zigZagList_pairwise_le α β)
  have hL'_eq : zigZagList (x ::ₘ α) (x ::ₘ β) = l₁ ++ [⟨x, .beta⟩, ⟨x, .alpha⟩] ++ l₂ := by
    have hperm : List.Perm (zigZagList (x ::ₘ α) (x ::ₘ β))
        (l₁ ++ [⟨x, .beta⟩, ⟨x, .alpha⟩] ++ l₂) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.coe_add, coe_zigZagList]
      have h12 : (l₁ : Multiset DatumItem) + (l₂ : Multiset DatumItem) =
          (xs : Multiset DatumItem) := by
        rw [Multiset.coe_add, ← hxs_split]
      have hmid : (([⟨x, .beta⟩, ⟨x, .alpha⟩] : List DatumItem) : Multiset DatumItem) =
          ⟨x, .alpha⟩ ::ₘ ⟨x, .beta⟩ ::ₘ 0 := Multiset.coe_eq_coe.2 (List.Perm.swap _ _ [])
      rw [add_assoc, add_comm (([⟨x, .beta⟩, ⟨x, .alpha⟩] : List DatumItem) : Multiset DatumItem),
        ← add_assoc, h12, coe_zigZagList, hmid, taggedMultiset_def, taggedMultiset_def,
        Multiset.map_cons, Multiset.map_cons]
      simp only [← Multiset.singleton_add, add_zero]
      abel
    have hpair : (l₁ ++ [(⟨x, .beta⟩ : DatumItem), ⟨x, .alpha⟩] ++ l₂).Pairwise (· ≤ ·) := by
      rw [List.append_assoc, List.pairwise_append]
      refine ⟨(zigZagList_pairwise_le α β).sublist List.filter_sublist, ?_, ?_⟩
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons]
        refine ⟨?_, ?_, (zigZagList_pairwise_le α β).sublist List.filter_sublist⟩
        · intro y hy; rcases List.mem_cons.1 hy with rfl | hy2
          · exact DatumItem.beta_le_alpha x
          · exact (of_decide_eq_true (List.mem_filter.1 hy2).2).le
        · intro y hy
          rcases of_decide_eq_true (List.mem_filter.1 hy).2 with hxlt | ⟨hxeq, hklt⟩
          · exact Or.inl hxlt
          · refine Or.inr ⟨hxeq, ?_⟩
            cases hyk : y.kind
            · rw [hyk] at hklt; exact absurd hklt DatumKind.not_alpha_lt_beta
            · exact le_rfl
      · intro y hy z hz
        have hyle : y ≤ (⟨x, .beta⟩ : DatumItem) := of_decide_eq_true (List.mem_filter.1 hy).2
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact hyle
        · rcases List.mem_cons.1 hz' with rfl | hz2
          · exact hyle.trans (DatumItem.beta_le_alpha x)
          · exact hyle.trans (of_decide_eq_true (List.mem_filter.1 hz2).2).le
    exact hperm.eq_of_pairwise' (zigZagList_pairwise_le _ _) hpair
  have hl1_height : zigZagHeight init l₁ l₁.length =
      init + ((α.filter (· < x)).card : ℤ) - ((β.filter (· ≤ x)).card : ℤ) := by
    rw [zigZagHeight_end]
    have hl1_α : l₁.countP (·.kind == .alpha) = (α.filter (· < x)).card := by
      have h1 : l₁.countP (·.kind == .alpha) =
          xs.countP (fun y ↦ y.kind == .alpha && decide (y.val < x)) := by
        rw [show l₁ = xs.filter fun y ↦ decide (y ≤ (⟨x, .beta⟩ : DatumItem)) from rfl,
          List.countP_filter]
        refine List.countP_congr fun y _ ↦ ?_
        rcases y with ⟨v, k⟩; cases k <;> simp [DatumItem.le_iff]
      rw [h1]
      have h := zigZagList_countP_kind_and α β .alpha (fun a ↦ decide (a < x))
      simp only [decide_eq_true_eq] at h; exact h
    have hl1_β : l₁.countP (·.kind == .beta) = (β.filter (· ≤ x)).card := by
      have h1 : l₁.countP (·.kind == .beta) =
          xs.countP (fun y ↦ y.kind == .beta && decide (y.val ≤ x)) := by
        rw [show l₁ = xs.filter fun y ↦ decide (y ≤ (⟨x, .beta⟩ : DatumItem)) from rfl,
          List.countP_filter]
        refine List.countP_congr fun y _ ↦ ?_
        rcases y with ⟨v, k⟩; cases k
        · simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, DatumItem.le_iff,
            DatumKind.beta_le, and_true]
          exact le_iff_lt_or_eq.symm
        · simp [show (DatumKind.alpha == DatumKind.beta) = false from rfl]
      rw [h1]
      have h := zigZagList_countP_kind_and α β .beta (fun b ↦ decide (b ≤ x))
      simp only [decide_eq_true_eq] at h; exact h
    rw [hl1_α, hl1_β]
  rw [hL'_eq, List.append_assoc, zigZagBetaHeights_append, zigZagBetaHeights_append]
  have hxs_bh : zigZagBetaHeights init xs =
      zigZagBetaHeights init l₁ ++ zigZagBetaHeights (zigZagHeight init l₁ l₁.length) l₂ := by
    conv_lhs => rw [hxs_split, zigZagBetaHeights_append]
  have hmid_h : zigZagHeight (zigZagHeight init l₁ l₁.length) [⟨x, .beta⟩, ⟨x, .alpha⟩]
      ([⟨x, .beta⟩, ⟨x, .alpha⟩] : List DatumItem).length = zigZagHeight init l₁ l₁.length := by
    simp only [List.length_cons, List.length_nil, zero_add]
    rw [zigZagHeight_cons_succ, zigZagHeight_cons_succ, zigZagHeight_zero]
    simp only [DatumKind.step_beta, DatumKind.step_alpha]; omega
  have hmid_bh : zigZagBetaHeights (zigZagHeight init l₁ l₁.length) [⟨x, .beta⟩, ⟨x, .alpha⟩] =
      [zigZagHeight init l₁ l₁.length - 1] := by
    simp only [zigZagBetaHeights_cons_beta, zigZagBetaHeights_cons_alpha, zigZagBetaHeights_nil]
  rw [hxs_bh, hmid_h, hmid_bh, hl1_height]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
  abel

private theorem zigZagBetaHeights_add_common (init : ℤ) (α β c : Multiset ℚ) :
    ∃ ditches : Multiset ℤ, ditches.card = c.card ∧
      (zigZagBetaHeights init (zigZagList (α + c) (β + c)) : Multiset ℤ) =
        (zigZagBetaHeights init (zigZagList α β) : Multiset ℤ) + ditches := by
  induction c using Multiset.induction with
  | empty => exact ⟨0, rfl, by simp⟩
  | cons x c ih =>
    rcases ih with ⟨ditches, hcard, heq⟩
    have hcons := zigZagBetaHeights_cons_pair init (α + c) (β + c) x
    rw [Multiset.add_cons, Multiset.add_cons, hcons, heq]
    set d := init + (((α + c).filter (· < x)).card : ℤ) -
      (((β + c).filter (· ≤ x)).card : ℤ) - 1
    refine ⟨d ::ₘ ditches, by simp [hcard], ?_⟩
    rw [← Multiset.singleton_add, ← Multiset.singleton_add]; abel

/-- V-ditch decomposition: `zigZagHodgeMultiset p q` equals `reducedZigZagHodgeMultiset p q`
plus a multiset of V-ditch heights of cardinality `(alphaMultiset p ∩ betaMultiset q).card`. -/
theorem zigZagHodgeMultiset_eq_reduced_add_ditches {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    ∃ ditches : Multiset ℤ,
      ditches.card = (alphaMultiset p ∩ betaMultiset q).card ∧
      zigZagHodgeMultiset p q = reducedZigZagHodgeMultiset p q + ditches := by
  obtain ⟨ditches, hcard, heq⟩ :=
    zigZagBetaHeights_add_common (r : ℤ) (reducedAlpha p q) (reducedBeta p q)
      (alphaMultiset p ∩ betaMultiset q)
  rw [reducedAlpha_add_inter, reducedBeta_add_inter] at heq
  rw [zigZagHodgeMultiset_def, combinedList_def, reducedZigZagHodgeMultiset_def]
  exact ⟨ditches, hcard, heq⟩

/-- Normalize a multiset of integers by subtracting its minimum element. -/
def normalizeMultiset (m : Multiset ℤ) : Multiset ℤ :=
  if h : m.toFinset.Nonempty then m.map (· - m.toFinset.min' h) else 0

/-- Definitional unfolding of `normalizeMultiset`. -/
theorem normalizeMultiset_def (m : Multiset ℤ) :
    normalizeMultiset m = if h : m.toFinset.Nonempty then m.map (· - m.toFinset.min' h) else 0 :=
  by rfl

@[simp] theorem normalizeMultiset_zero : normalizeMultiset 0 = 0 := by simp [normalizeMultiset]

@[simp]
theorem card_normalizeMultiset (m : Multiset ℤ) : (normalizeMultiset m).card = m.card := by
  by_cases h : m.toFinset.Nonempty
  · simp [normalizeMultiset, h]
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have hm0 : m = 0 := by
      by_contra hne; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have : x ∈ m.toFinset := Multiset.mem_toFinset.2 hx; rw [h] at this; simp at this
    subst hm0; simp

theorem mem_normalizeMultiset_nonneg {m : Multiset ℤ} {x : ℤ} (hx : x ∈ normalizeMultiset m) :
    0 ≤ x := by
  rw [normalizeMultiset_def] at hx; split_ifs at hx with h
  · rcases Multiset.mem_map.1 hx with ⟨y, hy, rfl⟩
    have hmin := Finset.min'_le _ _ (Multiset.mem_toFinset.2 hy); omega
  · simp at hx

theorem zero_mem_normalizeMultiset {m : Multiset ℤ} (hm : m ≠ 0) : 0 ∈ normalizeMultiset m := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
  have hne : m.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.2 hx⟩
  simp only [normalizeMultiset_def, hne, ↓reduceDIte]
  exact Multiset.mem_map.2
    ⟨m.toFinset.min' hne, Multiset.mem_toFinset.1 (Finset.min'_mem _ hne), sub_self _⟩

@[simp]
theorem normalizeMultiset_map_add (m : Multiset ℤ) (c : ℤ) :
    normalizeMultiset (m.map (· + c)) = normalizeMultiset m := by
  by_cases h : m.toFinset.Nonempty
  · have himg : (m.map (· + c)).toFinset = m.toFinset.image (· + c) := by
      ext y; simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_image]
    have hc : (m.map (· + c)).toFinset.Nonempty := by rw [himg]; exact h.image _
    simp only [normalizeMultiset_def, hc, h, ↓reduceDIte, Multiset.map_map]
    have hmono : Monotone (fun x : ℤ ↦ x + c) := fun _ _ hab ↦ Int.add_le_add_right hab c
    have hmin : (m.map (· + c)).toFinset.min' hc = m.toFinset.min' h + c := by
      simp_rw [himg]; exact (Monotone.map_finset_min' hmono h).symm
    rw [hmin]
    refine Multiset.map_congr rfl fun x _ ↦ ?_
    dsimp only [Function.comp_apply]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have hm0 : m = 0 := by
      by_contra hne; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have : x ∈ m.toFinset := Multiset.mem_toFinset.2 hx; rw [h] at this; simp at this
    subst hm0; simp

/-- Normalized Hodge numbers of `HD^{red}`, shifted so the minimal Hodge number is `0`. -/
def normalizedReducedHodgeMultiset {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) : Multiset ℤ :=
  normalizeMultiset (reducedZigZagHodgeMultiset p q)

/-- Definitional unfolding of `normalizedReducedHodgeMultiset`. -/
theorem normalizedReducedHodgeMultiset_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    normalizedReducedHodgeMultiset p q = normalizeMultiset (reducedZigZagHodgeMultiset p q) := by
  rfl

theorem normalizedReducedHodgeMultiset_eq_of_init {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ)
    (init : ℤ) :
    normalizeMultiset
        (zigZagBetaHeights init (zigZagList (reducedAlpha p q) (reducedBeta p q)) : Multiset ℤ) =
      normalizedReducedHodgeMultiset p q := by
  have hshift : zigZagBetaHeights init (zigZagList (reducedAlpha p q) (reducedBeta p q)) =
      (zigZagBetaHeights (r : ℤ) (zigZagList (reducedAlpha p q) (reducedBeta p q))).map
        (· + (init - (r : ℤ))) := by
    have heq : init = (r : ℤ) + (init - (r : ℤ)) := by omega
    conv_lhs => rw [heq]; exact zigZagBetaHeights_shift (r : ℤ) (init - (r : ℤ)) _
  rw [hshift, ← Multiset.map_coe, normalizeMultiset_map_add, normalizedReducedHodgeMultiset_def,
    reducedZigZagHodgeMultiset_def]

/-! ### 2. Worked examples -/

private theorem multiset_add_sub_add_right {α : Type*} [DecidableEq α] (a b c : Multiset α) :
    (a + c) - (b + c) = a - b := by
  ext x; simp only [Multiset.count_sub, Multiset.count_add]; omega

private theorem multiset_sub_eq_self_of_disjoint {α : Type*} [DecidableEq α]
    {a b : Multiset α} (h : Disjoint a b) : a - b = a := by
  ext x; simp only [Multiset.count_sub]
  by_cases hx : x ∈ a
  · rw [Multiset.count_eq_zero.2 (Multiset.disjoint_left.1 h hx)]; omega
  · rw [Multiset.count_eq_zero.2 hx]; omega

private theorem unitFractions_1 : unitFractions 1 = ({1} : Multiset ℚ) := by
  simp [unitFractions_def]

private theorem unitFractions_2 : unitFractions 2 = ({1 / 2, 1} : Multiset ℚ) := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  simp [unitFractions_def, h]

private theorem unitFractions_3 : unitFractions 3 = ({1 / 3, 2 / 3, 1} : Multiset ℚ) := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  simp [unitFractions_def, h]

private theorem unitFractions_4 : unitFractions 4 = ({1 / 4, 1 / 2, 3 / 4, 1} : Multiset ℚ) := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  simp [unitFractions_def, h]; norm_num

private theorem unitFractions_6 :
    unitFractions 6 = ({1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1} : Multiset ℚ) := by
  have h : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  simp [unitFractions_def, h]; norm_num

private theorem alphaMultiset_442 :
    alphaMultiset ![4, 4, 2] =
      ({1 / 4, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 3 / 4, 3 / 4, 1, 1, 1} : Multiset ℚ) := by
  simp only [alphaMultiset_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    unitFractions_4, unitFractions_2, Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

private theorem betaMultiset_361 :
    betaMultiset ![3, 6, 1] =
      ({1 / 6, 1 / 3, 1 / 3, 1 / 2, 2 / 3, 2 / 3, 5 / 6, 1, 1, 1} : Multiset ℚ) := by
  simp only [betaMultiset_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    unitFractions_3, unitFractions_6, unitFractions_1, Multiset.insert_eq_cons,
    ← Multiset.singleton_add]
  abel

/-- For `Γ = [3, -1, -1, -1]`, `HT(HD) = {0, 1, 2}`. -/
theorem example3111_hodgeMultiset :
    zigZagHodgeMultiset ![3] ![1, 1, 1] = ({2, 1, 0} : Multiset ℤ) := by
  have hp : ∀ i : Fin 1, 0 < (![3] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; decide
  have hq : ∀ j : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  rw [zigZagHodgeMultiset_eq_sum_beta_range hp hq]
  have hb : betaMultiset ![1, 1, 1] = ({1, 1, 1} : Multiset ℚ) := by
    simp [betaMultiset_def, Fin.sum_univ_three, unitFractions_1]
  rw [hb]
  have ht : ({1, 1, 1} : Multiset ℚ).toFinset = {1} := by ext x; simp
  rw [ht, Finset.sum_singleton]
  have hc : ({1, 1, 1} : Multiset ℚ).count 1 = 3 := by simp
  rw [hc, fracWeightInt_one _ _ (by simp [Fin.sum_univ_three])]
  simp [Multiset.range_succ]

/-- For `Γ = [3, -1, -1, -1]`, `α^{red} = {1/3, 2/3}`. -/
theorem example3111_reducedAlpha :
    reducedAlpha ![3] ![1, 1, 1] = ({1 / 3, 2 / 3} : Multiset ℚ) := by
  have ha : alphaMultiset ![3] = ({1 / 3, 2 / 3, 1} : Multiset ℚ) := by
    simp [alphaMultiset_def, unitFractions_3]
  have hb : betaMultiset ![1, 1, 1] = ({1, 1, 1} : Multiset ℚ) := by
    simp [betaMultiset_def, Fin.sum_univ_three, unitFractions_1]
  rw [reducedAlpha_def, ha, hb]
  rw [show ({1 / 3, 2 / 3, 1} : Multiset ℚ) = ({1 / 3, 2 / 3} : Multiset ℚ) + {1} by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel,
    show ({1, 1, 1} : Multiset ℚ) = ({1, 1} : Multiset ℚ) + {1} by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel,
    multiset_add_sub_add_right]
  refine multiset_sub_eq_self_of_disjoint ?_
  rw [Multiset.disjoint_left]; intro x hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl <;> norm_num

/-- For `Γ = [3, -1, -1, -1]`, `β^{red} = {1, 1}`. -/
theorem example3111_reducedBeta :
    reducedBeta ![3] ![1, 1, 1] = ({1, 1} : Multiset ℚ) := by
  have ha : alphaMultiset ![3] = ({1 / 3, 2 / 3, 1} : Multiset ℚ) := by
    simp [alphaMultiset_def, unitFractions_3]
  have hb : betaMultiset ![1, 1, 1] = ({1, 1, 1} : Multiset ℚ) := by
    simp [betaMultiset_def, Fin.sum_univ_three, unitFractions_1]
  rw [reducedBeta_def, ha, hb]
  rw [show ({1 / 3, 2 / 3, 1} : Multiset ℚ) = ({1 / 3, 2 / 3} : Multiset ℚ) + {1} by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel,
    show ({1, 1, 1} : Multiset ℚ) = ({1, 1} : Multiset ℚ) + {1} by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel,
    multiset_add_sub_add_right]
  refine multiset_sub_eq_self_of_disjoint ?_
  rw [Multiset.disjoint_left]; intro x hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx ⊢
  subst hx; norm_num

/-- For `Γ = [3, -1, -1, -1]`, the normalized reduced Hodge numbers are `{0, 1}`. -/
theorem example3111_normalizedReduced :
    normalizedReducedHodgeMultiset ![3] ![1, 1, 1] = ({1, 0} : Multiset ℤ) := by
  rw [normalizedReducedHodgeMultiset_def, reducedZigZagHodgeMultiset_def,
    example3111_reducedAlpha, example3111_reducedBeta, zigZagBetaHeights_zigZagList_eq_sum_range]
  have ht : ({1, 1} : Multiset ℚ).toFinset = {1} := by ext x; simp
  have hc : ({1, 1} : Multiset ℚ).count 1 = 2 := by simp
  have h1 : (({1 / 3, 2 / 3} : Multiset ℚ).filter (· < 1)).card = 2 := by
    rw [Multiset.insert_eq_cons, Multiset.filter_cons_of_pos _ (by norm_num),
      Multiset.filter_singleton]
    simp [show (2 / 3 : ℚ) < 1 by norm_num]
  have h2 : (({1, 1} : Multiset ℚ).filter (· ≤ 1)).card = 2 := by
    rw [Multiset.insert_eq_cons, Multiset.filter_cons_of_pos (p := (· ≤ 1)) _ le_rfl,
      Multiset.filter_singleton]
    simp
  rw [ht, Finset.sum_singleton, hc, h1, h2]
  have hm : ((Multiset.range 2).map fun l : ℕ ↦ ((1 : ℤ) + (2 : ℕ) - (2 : ℕ)) + (l : ℤ)) =
      ({2, 1} : Multiset ℤ) := by
    simp [Multiset.range_succ]
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, hm, normalizeMultiset_def]
  split_ifs with h
  · have hmin : ({(2 : ℤ), 1} : Multiset ℤ).toFinset.min' h = 1 := by
      rw [Finset.min'_eq_iff]; simp
    rw [hmin]; simp
  · simp at h

/-- For `Γ = [4, 4, 2, -3, -6, -1]`, `HT(HD)` has multiplicities `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 4`,
`3 ↦ 3`. -/
theorem example442361_hodgeCount :
    zigZagHodgeCount ![4, 4, 2] ![3, 6, 1] 0 = 1 ∧
      zigZagHodgeCount ![4, 4, 2] ![3, 6, 1] 1 = 2 ∧
      zigZagHodgeCount ![4, 4, 2] ![3, 6, 1] 2 = 4 ∧
      zigZagHodgeCount ![4, 4, 2] ![3, 6, 1] 3 = 3 := by
  have hp : ∀ i : Fin 3, 0 < (![4, 4, 2] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hq : ∀ j : Fin 3, 0 < (![3, 6, 1] : Fin 3 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  have hlist : zigZagHodgeMultiset ![4, 4, 2] ![3, 6, 1] =
      ({2, 3, 2, 1, 3, 2, 3, 2, 1, 0} : Multiset ℤ) := by
    rw [zigZagHodgeMultiset_eq_sum_beta_range hp hq, betaMultiset_361]
    have htoFin : ({1 / 6, 1 / 3, 1 / 3, 1 / 2, 2 / 3, 2 / 3, 5 / 6, 1, 1, 1} :
        Multiset ℚ).toFinset = {1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1} := by
      ext x; simp
    rw [htoFin]
    simp [fracWeightInt_def, Fin.sum_univ_three]; norm_num
    simp only [← Multiset.singleton_add]; abel
  rw [zigZagHodgeCount_def, zigZagHodgeCount_def, zigZagHodgeCount_def, zigZagHodgeCount_def, hlist]
  exact ⟨by simp, by simp, by simp, by simp⟩

/-- For `Γ = [4, 4, 2, -3, -6, -1]`, the normalized reduced Hodge numbers consist of three `0`s
and three `1`s. -/
theorem example442361_normalizedReduced :
    (normalizedReducedHodgeMultiset ![4, 4, 2] ![3, 6, 1]).count 0 = 3 ∧
      (normalizedReducedHodgeMultiset ![4, 4, 2] ![3, 6, 1]).count 1 = 3 := by
  have hsplitα : ({1 / 4, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 3 / 4, 3 / 4, 1, 1, 1} : Multiset ℚ) =
      {1 / 4, 1 / 4, 1 / 2, 1 / 2, 3 / 4, 3 / 4} + {1 / 2, 1, 1, 1} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hsplitβ : ({1 / 6, 1 / 3, 1 / 3, 1 / 2, 2 / 3, 2 / 3, 5 / 6, 1, 1, 1} : Multiset ℚ) =
      {1 / 6, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 5 / 6} + {1 / 2, 1, 1, 1} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hα : reducedAlpha ![4, 4, 2] ![3, 6, 1] =
      ({1 / 4, 1 / 4, 1 / 2, 1 / 2, 3 / 4, 3 / 4} : Multiset ℚ) := by
    rw [reducedAlpha_def, alphaMultiset_442, betaMultiset_361, hsplitα, hsplitβ,
      multiset_add_sub_add_right]
    refine multiset_sub_eq_self_of_disjoint ?_
    rw [Multiset.disjoint_left]; intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hβ : reducedBeta ![4, 4, 2] ![3, 6, 1] =
      ({1 / 6, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 5 / 6} : Multiset ℚ) := by
    rw [reducedBeta_def, alphaMultiset_442, betaMultiset_361, hsplitα, hsplitβ,
      multiset_add_sub_add_right]
    refine multiset_sub_eq_self_of_disjoint ?_
    rw [Multiset.disjoint_left]; intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hraw : reducedZigZagHodgeMultiset ![4, 4, 2] ![3, 6, 1] =
      ({2, 3, 2, 3, 2, 3} : Multiset ℤ) := by
    rw [reducedZigZagHodgeMultiset_def, hα, hβ, zigZagBetaHeights_zigZagList_eq_sum_range]
    have htoFin : ({1 / 6, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 5 / 6} : Multiset ℚ).toFinset =
        {1 / 6, 1 / 3, 2 / 3, 5 / 6} := by ext x; simp
    rw [htoFin, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton]
    simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton,
      Multiset.count_cons, Multiset.count_singleton]
    norm_num
    simp only [← Multiset.singleton_add]; abel
  rw [normalizedReducedHodgeMultiset_def, hraw, normalizeMultiset_def]
  split_ifs with h
  · have hmin : ({(2 : ℤ), 3, 2, 3, 2, 3} : Multiset ℤ).toFinset.min' h = 2 := by
      rw [Finset.min'_eq_iff]; simp
    rw [hmin]; simp
  · simp at h

/-- For `Γ = [5, -2, -2, -1]`, `HT(HD)` has multiplicities `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 2`. -/
theorem example5221_hodgeCount :
    zigZagHodgeCount ![5] ![2, 2, 1] 0 = 1 ∧
      zigZagHodgeCount ![5] ![2, 2, 1] 1 = 2 ∧
      zigZagHodgeCount ![5] ![2, 2, 1] 2 = 2 := by
  have hp : ∀ i : Fin 1, 0 < (![5] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; decide
  have hq : ∀ j : Fin 3, 0 < (![2, 2, 1] : Fin 3 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  have hlist : zigZagHodgeMultiset ![5] ![2, 2, 1] = ({2, 1, 2, 1, 0} : Multiset ℤ) := by
    rw [zigZagHodgeMultiset_eq_sum_beta_range hp hq]
    have hb : betaMultiset ![2, 2, 1] = ({1 / 2, 1 / 2, 1, 1, 1} : Multiset ℚ) := by
      simp only [betaMultiset_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        unitFractions_2, unitFractions_1, Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    rw [hb]
    have htoFin : ({1 / 2, 1 / 2, 1, 1, 1} : Multiset ℚ).toFinset = {1 / 2, 1} := by
      ext x; simp
    rw [htoFin, Finset.sum_insert (by norm_num), Finset.sum_singleton]
    have hcnt : ({1 / 2, 1 / 2, 1, 1, 1} : Multiset ℚ).count (1 / 2) = 2 ∧
        ({1 / 2, 1 / 2, 1, 1, 1} : Multiset ℚ).count 1 = 3 := by
      exact ⟨by simp, by simp⟩
    rw [hcnt.1, hcnt.2]
    simp [fracWeightInt_def, Fin.sum_univ_three]; norm_num
  rw [zigZagHodgeCount_def, zigZagHodgeCount_def, zigZagHodgeCount_def, hlist]
  exact ⟨by simp, by simp, by simp⟩

end Papers.arxiv_2404_02834
