module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07994.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Capacity Constructors, Admissible Swaps, and Well-Definedness

This module formalizes Section 3.1 and Appendix A (Theorem 3.4 / `tw:well`) of Boczek, Józefiak,
Kaluszka, and Okolewski (`arXiv:2404.07994v1`): reusable capacity constructors on chains and
four-set diamonds, uniqueness of monotone reorderings, adjacent level-set swap induction for
admissible permutations, and the complete characterization of well-definedness of `choquetOp` for
`n = 2`, `n = 3`, and `n ≥ 4`.

## Main declarations

- `card_upperSet`, `upperSet_nonempty`: cardinality and nonemptiness of `upperSet σ i`.
- `capacityOfChain`, `capacityOfChain_upperSet`, `capacityOfChain_upperSet_id`: capacity realizing
  any antitone sequence starting at `1` along all upper-set chains.
- `capacityOfFour`, `capacityOfFour_apply_A₀`, `capacityOfFour_apply_A₁`,
  `capacityOfFour_apply_A₂`, `capacityOfFour_apply_A₁₂`: capacity realizing arbitrary values on a
  four-set diamond `A₀ ⊆ A₁, A₂`, `A₁ ∪ A₂ = A₁₂`.
- `comp_eq_of_isAdmissiblePerm`: any two admissible permutations induce the same sorted tuple.
- `isAdmissiblePerm_mul_swap`, `upperSet_mul_swap_of_ne`, `nextUpperSet_mul_swap_of_ne`,
  `choquetOp_mul_swap_eq`, `pair_eq_of_choquetOp_mul_swap_eq`, `admissiblePerm_swap_induction`:
  adjacent transposition theory for admissible permutations.
- `WD2`, `WD3`, `WDn` and `wellDefined_two_iff`, `wellDefined_three_iff`,
  `wellDefined_ge_four_iff`: Theorem 3.4 (`tw:well`).

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Section 3.1 (`sec:wd`, `tw:well`, `WD2`, `WD3`, `WDn`): `WD2`, `WD3`, `WDn`,
    `wellDefined_two_iff`, `wellDefined_three_iff`, `wellDefined_ge_four_iff`.
  - Appendix A (`cc4`): `comp_eq_of_isAdmissiblePerm`, `choquetOp_mul_swap_eq`,
    `pair_eq_of_choquetOp_mul_swap_eq`, `admissiblePerm_swap_induction`, `capacityOfFour`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07994

section CapacityConstructors

/-- The upper set `upperSet σ i` has cardinality `n - i.val`. -/
lemma card_upperSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (upperSet σ i).card = n - i.val := by
  rw [upperSet_def, Finset.card_image_of_injective _ σ.injective, Fin.card_Ici]

/-- Every upper set `upperSet σ i` is nonempty. -/
lemma upperSet_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (upperSet σ i).Nonempty :=
  ⟨σ i, mem_upperSet_iff.mpr (by simp)⟩

/-- Capacity constructed from an antitone sequence `b : Fin n → unitInterval` with `b 0 = 1`,
assigning `b (n - |s|)` to every nonempty subset `s` and `0` to `∅`. -/
def capacityOfChain {n : ℕ} (hn : 0 < n) (b : Fin n → unitInterval)
    (hb0 : b ⟨0, hn⟩ = 1) (hanti : Antitone b) : Capacity n where
  toFun s := if h : s.Nonempty then b ⟨n - s.card, by have := h.card_pos; omega⟩ else 0
  map_empty' := by simp
  map_univ' := by
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    split_ifs
    convert hb0 using 2; ext; simp
  mono' s t hst := by
    dsimp only
    split_ifs with hs ht ht
    · apply hanti
      have hcard : s.card ≤ t.card := Finset.card_le_card hst
      change n - t.card ≤ n - s.card
      omega
    · exact absurd (hs.mono hst) ht
    · exact (b _).2.1
    · exact le_rfl

/-- Evaluation of `capacityOfChain` on any nonempty subset. -/
lemma capacityOfChain_apply_of_nonempty {n : ℕ} (hn : 0 < n) (b : Fin n → unitInterval)
    (hb0 : b ⟨0, hn⟩ = 1) (hanti : Antitone b) {s : Finset (Fin n)} (hs : s.Nonempty) :
    capacityOfChain hn b hb0 hanti s = b ⟨n - s.card, by have := hs.card_pos; omega⟩ := by
  change (if h : s.Nonempty then b ⟨n - s.card, _⟩ else 0) = _
  split_ifs; rfl

/-- `capacityOfChain` hits `b i` on every upper set `upperSet σ i`. -/
@[simp]
lemma capacityOfChain_upperSet {n : ℕ} (hn : 0 < n) (b : Fin n → unitInterval)
    (hb0 : b ⟨0, hn⟩ = 1) (hanti : Antitone b) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    capacityOfChain hn b hb0 hanti (upperSet σ i) = b i := by
  rw [capacityOfChain_apply_of_nonempty hn b hb0 hanti (upperSet_nonempty σ i)]
  congr 1; ext; simp only [card_upperSet]; omega

/-- `capacityOfChain` hits `b i` on the canonical upper set `upperSet 1 i`. -/
lemma capacityOfChain_upperSet_id {n : ℕ} (hn : 0 < n) (b : Fin n → unitInterval)
    (hb0 : b ⟨0, hn⟩ = 1) (hanti : Antitone b) (i : Fin n) :
    capacityOfChain hn b hb0 hanti (upperSet 1 i) = b i :=
  capacityOfChain_upperSet hn b hb0 hanti 1 i

private lemma diamond_not_sub_right {n : ℕ} {A₁ A₂ A₁₂ : Finset (Fin n)}
    (h12 : A₁ ∪ A₂ = A₁₂) (hne2 : A₁₂ ≠ A₂) : ¬ A₁ ⊆ A₂ :=
  fun h ↦ hne2 (by rw [← h12, Finset.union_eq_right.mpr h])

private lemma diamond_not_sub_left {n : ℕ} {A₁ A₂ A₁₂ : Finset (Fin n)}
    (h12 : A₁ ∪ A₂ = A₁₂) (hne1 : A₁₂ ≠ A₁) : ¬ A₂ ⊆ A₁ :=
  fun h ↦ hne1 (by rw [← h12, Finset.union_eq_left.mpr h])

/-- Capacity realizing prescribed values `b₂, c, d, b₁` on a four-set diamond
`A₀ ⊆ A₁, A₂`, `A₁ ∪ A₂ = A₁₂` with `A₁₂ ≠ A₁`, `A₁₂ ≠ A₂`, and `b₂ ≤ c, d ≤ b₁`. -/
def capacityOfFour {n : ℕ} (A₀ A₁ A₂ A₁₂ : Finset (Fin n))
    (h12 : A₁ ∪ A₂ = A₁₂) (hne1 : A₁₂ ≠ A₁) (hne2 : A₁₂ ≠ A₂) (b₂ c d b₁ : unitInterval)
    (hb₂c : b₂ ≤ c) (hcb₁ : c ≤ b₁) (hb₂d : b₂ ≤ d) (hdb₁ : d ≤ b₁)
    (hA0 : A₀ = ∅ → b₂ = 0) : Capacity n where
  toFun s :=
    if s = Finset.univ then 1 else if A₁₂ ⊆ s then b₁ else if A₁ ⊆ s then c
    else if A₂ ⊆ s then d else if A₀ ⊆ s then b₂ else 0
  map_empty' := by
    have h1ne : A₁ ≠ ∅ := fun h ↦ diamond_not_sub_right h12 hne2 (h ▸ Finset.empty_subset A₂)
    have h2ne : A₂ ≠ ∅ := fun h ↦ diamond_not_sub_left h12 hne1 (h ▸ Finset.empty_subset A₁)
    have h12ne : A₁₂ ≠ ∅ := fun h ↦
      h1ne (Finset.subset_empty.mp (h ▸ (h12 ▸ Finset.subset_union_left)))
    split_ifs with h0 h1 h2 h3 h4
    · exact absurd (Finset.subset_empty.mp (h0 ▸ Finset.subset_univ A₁)) h1ne
    · exact absurd (Finset.subset_empty.mp h1) h12ne
    · exact absurd (Finset.subset_empty.mp h2) h1ne
    · exact absurd (Finset.subset_empty.mp h3) h2ne
    · exact hA0 (Finset.subset_empty.mp h4)
    · rfl
  map_univ' := by simp
  mono' s t hst := by
    have huniv : s = Finset.univ → t = Finset.univ := fun hs ↦
      Finset.eq_univ_iff_forall.mpr fun x ↦ hst (hs ▸ Finset.mem_univ x)
    dsimp only
    split_ifs <;> first
      | exact le_rfl | exact b₁.2.1 | exact b₁.2.2 | exact c.2.1 | exact c.2.2
      | exact d.2.1 | exact d.2.2 | exact b₂.2.1 | exact b₂.2.2
      | exact (0 : unitInterval).2.2 | exact hcb₁ | exact hdb₁ | exact hb₂c
      | exact hb₂d | exact hb₂c.trans hcb₁
      | exact absurd (huniv ‹_›) ‹_›
      | exact absurd (Finset.Subset.trans ‹_› hst) ‹_›
      | exact absurd (h12 ▸ Finset.union_subset ‹A₁ ⊆ t› (Finset.Subset.trans ‹A₂ ⊆ s› hst)) ‹_›

section CapacityOfFourAPI

variable {n : ℕ} {A₀ A₁ A₂ A₁₂ : Finset (Fin n)}
  {h12 : A₁ ∪ A₂ = A₁₂} {hne1 : A₁₂ ≠ A₁} {hne2 : A₁₂ ≠ A₂}
  {b₂ c d b₁ : unitInterval} {hb₂c : b₂ ≤ c} {hcb₁ : c ≤ b₁} {hb₂d : b₂ ≤ d} {hdb₁ : d ≤ b₁}
  {hA0 : A₀ = ∅ → b₂ = 0}

/-- Evaluation of `capacityOfFour` at an arbitrary subset `s`. -/
lemma capacityOfFour_apply (s : Finset (Fin n)) :
    capacityOfFour A₀ A₁ A₂ A₁₂ h12 hne1 hne2 b₂ c d b₁ hb₂c hcb₁ hb₂d hdb₁ hA0 s =
      if s = Finset.univ then 1 else if A₁₂ ⊆ s then b₁ else if A₁ ⊆ s then c
      else if A₂ ⊆ s then d else if A₀ ⊆ s then b₂ else 0 := by rfl

/-- `capacityOfFour` evaluates to `b₁` on `A₁₂` when `A₁₂ = univ → b₁ = 1`. -/
lemma capacityOfFour_apply_A₁₂ (hA12 : A₁₂ = Finset.univ → b₁ = 1) :
    capacityOfFour A₀ A₁ A₂ A₁₂ h12 hne1 hne2 b₂ c d b₁ hb₂c hcb₁ hb₂d hdb₁ hA0 A₁₂ = b₁ := by
  rw [capacityOfFour_apply]
  split_ifs with h1 h2
  · exact (hA12 h1).symm
  · rfl
  all_goals exact absurd (Finset.Subset.refl A₁₂) h2

/-- `capacityOfFour` evaluates to `c` on `A₁`. -/
@[simp]
lemma capacityOfFour_apply_A₁ :
    capacityOfFour A₀ A₁ A₂ A₁₂ h12 hne1 hne2 b₂ c d b₁ hb₂c hcb₁ hb₂d hdb₁ hA0 A₁ = c := by
  rw [capacityOfFour_apply]
  split_ifs with h1 h2 h3
  · exact absurd (h1 ▸ Finset.subset_univ A₂) (diamond_not_sub_left h12 hne1)
  · exact absurd (Finset.Subset.antisymm h2 (h12 ▸ Finset.subset_union_left)) hne1
  · rfl
  all_goals exact absurd (Finset.Subset.refl A₁) h3

/-- `capacityOfFour` evaluates to `d` on `A₂`. -/
@[simp]
lemma capacityOfFour_apply_A₂ :
    capacityOfFour A₀ A₁ A₂ A₁₂ h12 hne1 hne2 b₂ c d b₁ hb₂c hcb₁ hb₂d hdb₁ hA0 A₂ = d := by
  rw [capacityOfFour_apply]
  split_ifs with h1 h2 h3 h4
  · exact absurd (h1 ▸ Finset.subset_univ A₁) (diamond_not_sub_right h12 hne2)
  · exact absurd (Finset.Subset.antisymm h2 (h12 ▸ Finset.subset_union_right)) hne2
  · exact absurd h3 (diamond_not_sub_right h12 hne2)
  · rfl
  all_goals exact absurd (Finset.Subset.refl A₂) h4

/-- `capacityOfFour` evaluates to `b₂` on `A₀` when `A₀ ⊆ A₁` and `A₀ ⊆ A₂`. -/
lemma capacityOfFour_apply_A₀ (h01 : A₀ ⊆ A₁) (h02 : A₀ ⊆ A₂) :
    capacityOfFour A₀ A₁ A₂ A₁₂ h12 hne1 hne2 b₂ c d b₁ hb₂c hcb₁ hb₂d hdb₁ hA0 A₀ = b₂ := by
  rw [capacityOfFour_apply]
  split_ifs with h1 h2 h3 h4 h5
  · exact absurd ((h1 ▸ Finset.subset_univ A₁).trans h02) (diamond_not_sub_right h12 hne2)
  · exact absurd (((h12 ▸ Finset.subset_union_left).trans h2).trans h02)
      (diamond_not_sub_right h12 hne2)
  · exact absurd (h3.trans h02) (diamond_not_sub_right h12 hne2)
  · exact absurd (h4.trans h01) (diamond_not_sub_left h12 hne1)
  · rfl
  · exact absurd (Finset.Subset.refl A₀) h5

end CapacityOfFourAPI

end CapacityConstructors

section AdmissibleSwaps

variable {U : Type*}

private lemma comp_le_of_isAdmissiblePerm {leA : LinearOrder U} {K : Set U} {n : ℕ}
    {X : Fin n → K} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hσ₁ : IsAdmissiblePerm leA X σ₁) (hσ₂ : IsAdmissiblePerm leA X σ₂) (i : Fin n) :
    leA.le (X (σ₁ i)).1 (X (σ₂ i)).1 := by
  let S₁ : Finset (Fin n) := (Finset.Ici i).image σ₁
  let S₂ : Finset (Fin n) := (Finset.Iic i).image σ₂
  have hcard1 : S₁.card = n - i.val := by
    rw [Finset.card_image_of_injective _ σ₁.injective, Fin.card_Ici]
  have hcard2 : S₂.card = i.val + 1 := by
    rw [Finset.card_image_of_injective _ σ₂.injective, Fin.card_Iic]
  have hunion : (S₁ ∪ S₂).card ≤ n := (Finset.card_le_univ _).trans_eq (by simp)
  have hinter_pos : 0 < (S₁ ∩ S₂).card := by
    have := Finset.card_union_add_card_inter S₁ S₂; omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hk
  obtain ⟨b, hb, hkb⟩ := Finset.mem_image.mp hk.1
  obtain ⟨a, ha, hka⟩ := Finset.mem_image.mp hk.2
  have h1 : leA.le (X (σ₁ i)).1 (X k).1 :=
    hkb ▸ (isAdmissiblePerm_iff.mp hσ₁) (Finset.mem_Ici.mp hb)
  have h2 : leA.le (X k).1 (X (σ₂ i)).1 :=
    hka ▸ (isAdmissiblePerm_iff.mp hσ₂) (Finset.mem_Iic.mp ha)
  exact leA.le_trans _ _ _ h1 h2

/-- Any two admissible permutations of the same tuple produce the same sorted sequence. -/
theorem comp_eq_of_isAdmissiblePerm {leA : LinearOrder U} {K : Set U} {n : ℕ}
    {X : Fin n → K} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hσ₁ : IsAdmissiblePerm leA X σ₁) (hσ₂ : IsAdmissiblePerm leA X σ₂) :
    ∀ i : Fin n, X (σ₁ i) = X (σ₂ i) := fun i ↦
  Subtype.ext (leA.le_antisymm _ _
    (comp_le_of_isAdmissiblePerm hσ₁ hσ₂ i)
    (comp_le_of_isAdmissiblePerm hσ₂ hσ₁ i))

/-- Applying an adjacent swap on a level set leaves `X ∘ σ` pointwise unchanged. -/
lemma apply_mul_swap_eq {K : Set U} {n : ℕ} {X : Fin n → K} (σ : Equiv.Perm (Fin n))
    (k : Fin n) (hk : k.val + 1 < n) (heq : X (σ k) = X (σ ⟨k.val + 1, hk⟩)) (i : Fin n) :
    X ((σ * Equiv.swap k ⟨k.val + 1, hk⟩) i) = X (σ i) := by
  rw [Equiv.Perm.mul_apply]
  by_cases hik : i = k
  · subst hik; rw [Equiv.swap_apply_left]; exact heq.symm
  · by_cases hik1 : i = ⟨k.val + 1, hk⟩
    · subst hik1; rw [Equiv.swap_apply_right]; exact heq
    · rw [Equiv.swap_apply_of_ne_of_ne hik hik1]

/-- Swapping two adjacent equal entries preserves admissibility of a permutation. -/
lemma isAdmissiblePerm_mul_swap {leA : LinearOrder U} {K : Set U} {n : ℕ}
    {X : Fin n → K} {σ : Equiv.Perm (Fin n)} (hσ : IsAdmissiblePerm leA X σ)
    (k : Fin n) (hk : k.val + 1 < n) (heq : X (σ k) = X (σ ⟨k.val + 1, hk⟩)) :
    IsAdmissiblePerm leA X (σ * Equiv.swap k ⟨k.val + 1, hk⟩) :=
  isAdmissiblePerm_iff.mpr fun i j hij ↦ by
    rw [apply_mul_swap_eq σ k hk heq i, apply_mul_swap_eq σ k hk heq j]
    exact isAdmissiblePerm_iff.mp hσ hij

/-- An adjacent swap of equal entries leaves `prevVal` unchanged at every index. -/
lemma prevVal_mul_swap {K : Set U} {n : ℕ} (zeroK : K) (X : Fin n → K)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.val + 1 < n)
    (heq : X (σ k) = X (σ ⟨k.val + 1, hk⟩)) (i : Fin n) :
    prevVal zeroK X (σ * Equiv.swap k ⟨k.val + 1, hk⟩) i = prevVal zeroK X σ i := by
  rw [prevVal_def, prevVal_def]
  split_ifs
  · rfl
  · exact apply_mul_swap_eq σ k hk heq ⟨i.val - 1, by omega⟩

/-- At `⟨k.val + 1, hk⟩`, `prevVal` equals `X (σ k)`. -/
lemma prevVal_succ_val {K : Set U} {n : ℕ} (zeroK : K) (X : Fin n → K)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.val + 1 < n) :
    prevVal zeroK X σ ⟨k.val + 1, hk⟩ = X (σ k) := by
  rw [prevVal_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta]

private lemma symm_mul_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b x : Fin n) :
    (σ * Equiv.swap a b).symm x = Equiv.swap a b (σ.symm x) := by
  change (σ * Equiv.swap a b)⁻¹ x = Equiv.swap a b (σ⁻¹ x)
  rw [mul_inv_rev, Equiv.Perm.mul_apply]; rfl

private lemma mem_upperSet_one {n : ℕ} {i a : Fin n} :
    a ∈ upperSet (1 : Equiv.Perm (Fin n)) i ↔ i.val ≤ a.val := by
  rw [mem_upperSet_iff]; rfl

private lemma mem_upperSet_one_mul_swap {n : ℕ} {k k₁ i a : Fin n} :
    a ∈ upperSet ((1 : Equiv.Perm (Fin n)) * Equiv.swap k k₁) i ↔
      i.val ≤ (Equiv.swap k k₁ a).val := by
  rw [mem_upperSet_iff, symm_mul_swap]; rfl

/-- An adjacent transposition `(k, k + 1)` leaves `upperSet σ i` unchanged for `i ≠ k + 1`. -/
lemma upperSet_mul_swap_of_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.val + 1 < n)
    {i : Fin n} (hi : i ≠ ⟨k.val + 1, hk⟩) :
    upperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) i = upperSet σ i := by
  ext a
  simp only [mem_upperSet_iff, symm_mul_swap, Fin.le_def]
  have hival : i.val ≠ k.val + 1 := fun h ↦ hi (Fin.ext h)
  by_cases h1 : σ.symm a = k
  · rw [h1, Equiv.swap_apply_left]; simp only; omega
  · by_cases h2 : σ.symm a = ⟨k.val + 1, hk⟩
    · rw [h2, Equiv.swap_apply_right]; simp only; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- An adjacent transposition `(k, k + 1)` leaves `nextUpperSet σ i` unchanged for `i ≠ k`. -/
lemma nextUpperSet_mul_swap_of_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (hk : k.val + 1 < n) {i : Fin n} (hi : i ≠ k) :
    nextUpperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) i = nextUpperSet σ i := by
  ext a
  simp only [mem_nextUpperSet_iff, symm_mul_swap, Fin.lt_def]
  have hival : i.val ≠ k.val := fun h ↦ hi (Fin.ext h)
  by_cases h1 : σ.symm a = k
  · rw [h1, Equiv.swap_apply_left]; simp only; omega
  · by_cases h2 : σ.symm a = ⟨k.val + 1, hk⟩
    · rw [h2, Equiv.swap_apply_right]; simp only; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- If the two adjacent summands at `k` and `k + 1` have the same sum before and after swapping
equal adjacent entries, then `choquetOp` is unchanged by the adjacent transposition. -/
lemma choquetOp_mul_swap_eq [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.val + 1 < n)
    (heq : X (σ k) = X (σ ⟨k.val + 1, hk⟩))
    (hpair :
      (L (X (σ k)) (prevVal zeroK X σ k)
          (μ (upperSet σ k)) (μ (upperSet σ ⟨k.val + 1, hk⟩)) : U) +
        (L (X (σ k)) (X (σ k))
          (μ (upperSet σ ⟨k.val + 1, hk⟩)) (μ (nextUpperSet σ ⟨k.val + 1, hk⟩)) : U) =
      (L (X (σ k)) (prevVal zeroK X σ k)
          (μ (upperSet σ k))
          (μ (upperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) ⟨k.val + 1, hk⟩)) : U) +
        (L (X (σ k)) (X (σ k))
          (μ (upperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) ⟨k.val + 1, hk⟩))
          (μ (nextUpperSet σ ⟨k.val + 1, hk⟩)) : U)) :
    choquetOp zeroK hn L X μ σ =
      choquetOp zeroK hn L X μ (σ * Equiv.swap k ⟨k.val + 1, hk⟩) := by
  have hkk₁ : k ≠ ⟨k.val + 1, hk⟩ := by simp [Fin.ext_iff]
  rw [choquetOp_def, choquetOp_def]
  apply finSum_eq_of_eq_off_two (by omega : 2 ≤ n) hkk₁
  · intro i hik hik₁
    rw [apply_mul_swap_eq σ k hk heq i, prevVal_mul_swap zeroK X σ k hk heq i,
      upperSet_mul_swap_of_ne σ k hk hik₁, nextUpperSet_mul_swap_of_ne σ k hk hik]
  · simp only [apply_mul_swap_eq σ k hk heq, prevVal_mul_swap zeroK X σ k hk heq,
      prevVal_succ_val, upperSet_mul_swap_of_ne σ k hk hkk₁,
      nextUpperSet_mul_swap_of_ne σ k hk hkk₁.symm,
      nextUpperSet_eq_upperSet_succ _ k hk, ← heq]
    exact hpair

/-- Under cancellation, equality of `choquetOp` across an adjacent equal-value transposition
implies equality of the two affected summands. -/
lemma pair_eq_of_choquetOp_mul_swap_eq [AddCommSemigroup U] (hcancel : HasAddCancel U)
    {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.val + 1 < n)
    (heq : X (σ k) = X (σ ⟨k.val + 1, hk⟩))
    (hC : choquetOp zeroK hn L X μ σ =
      choquetOp zeroK hn L X μ (σ * Equiv.swap k ⟨k.val + 1, hk⟩)) :
    (L (X (σ k)) (prevVal zeroK X σ k)
        (μ (upperSet σ k)) (μ (upperSet σ ⟨k.val + 1, hk⟩)) : U) +
      (L (X (σ k)) (X (σ k))
        (μ (upperSet σ ⟨k.val + 1, hk⟩)) (μ (nextUpperSet σ ⟨k.val + 1, hk⟩)) : U) =
    (L (X (σ k)) (prevVal zeroK X σ k)
        (μ (upperSet σ k))
        (μ (upperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) ⟨k.val + 1, hk⟩)) : U) +
      (L (X (σ k)) (X (σ k))
        (μ (upperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) ⟨k.val + 1, hk⟩))
        (μ (nextUpperSet σ ⟨k.val + 1, hk⟩)) : U) := by
  have hkk₁ : k ≠ ⟨k.val + 1, hk⟩ := by simp [Fin.ext_iff]
  rw [choquetOp_def, choquetOp_def] at hC
  have hpair := add_eq_add_of_finSum_eq_of_eq_off_two hcancel (by omega : 2 ≤ n) hkk₁
    (fun i hik hik₁ ↦ by
      rw [apply_mul_swap_eq σ k hk heq i, prevVal_mul_swap zeroK X σ k hk heq i,
        upperSet_mul_swap_of_ne σ k hk hik₁, nextUpperSet_mul_swap_of_ne σ k hk hik]) hC
  simpa only [apply_mul_swap_eq σ k hk heq, prevVal_mul_swap zeroK X σ k hk heq,
    prevVal_succ_val, upperSet_mul_swap_of_ne σ k hk hkk₁,
    nextUpperSet_mul_swap_of_ne σ k hk hkk₁.symm,
    nextUpperSet_eq_upperSet_succ _ k hk, ← heq] using hpair

private lemma perm_eq_one_of_strictMono {n : ℕ} (π : Equiv.Perm (Fin n))
    (hstrict : StrictMono π) : π = 1 := by
  have hle : ∀ (ρ : Equiv.Perm (Fin n)), StrictMono ρ → ∀ i : Fin n, i ≤ ρ i := by
    intro ρ hρ i
    suffices ∀ (v : ℕ) (hv : v < n), v ≤ (ρ ⟨v, hv⟩).val from this i.val i.isLt
    intro v
    induction v with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.lt_of_succ_lt hm)
      have h2 : (ρ ⟨m, Nat.lt_of_succ_lt hm⟩).val < (ρ ⟨m + 1, hm⟩).val :=
        hρ (by simp [Fin.lt_def])
      omega
  have hstrict_symm : StrictMono π.symm := fun a b hab ↦ by
    by_contra hnot
    exact not_lt_of_ge (by simpa using hstrict.monotone (not_lt.mp hnot)) hab
  ext i
  exact le_antisymm (by simpa using hle π.symm hstrict_symm (π i)) (hle π hstrict i)

private lemma exists_adj_inversion {n : ℕ} (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) (hinv : π j < π i) :
    ∃ (k : Fin n) (hk : k.val + 1 < n), π ⟨k.val + 1, hk⟩ < π k := by
  by_contra hno
  have hstep : ∀ (k : Fin n) (hk : k.val + 1 < n), π k ≤ π ⟨k.val + 1, hk⟩ := fun k hk ↦ by
    by_contra hlt; exact hno ⟨k, hk, not_le.mp hlt⟩
  have hmono : ∀ (d : ℕ) (a : Fin n) (ha : a.val + d < n), π a ≤ π ⟨a.val + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a _; exact le_rfl
    | succ m ih =>
      intro a ha
      exact (ih a (by omega)).trans (hstep ⟨a.val + m, by omega⟩ ha)
  have hilt : i.val < j.val := hij
  have hle := hmono (j.val - i.val) i (by omega)
  have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := by ext; dsimp; omega
  rw [hj] at hle
  exact not_lt_of_ge hle hinv

private def invFinset {n : ℕ} (σ σ₂ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ₂.symm (σ p.2) < σ₂.symm (σ p.1)

private lemma mem_invFinset {n : ℕ} {σ σ₂ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ invFinset σ σ₂ ↔ p.1 < p.2 ∧ σ₂.symm (σ p.2) < σ₂.symm (σ p.1) := by
  simp [invFinset]

private lemma invFinset_card_swap_lt {n : ℕ} (σ σ₂ : Equiv.Perm (Fin n))
    (k : Fin n) (hk : k.val + 1 < n)
    (hinv : σ₂.symm (σ ⟨k.val + 1, hk⟩) < σ₂.symm (σ k)) :
    (invFinset (σ * Equiv.swap k ⟨k.val + 1, hk⟩) σ₂).card < (invFinset σ σ₂).card := by
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap k k₁
  let φ : Fin n × Fin n → Fin n × Fin n := fun p ↦ (s p.1, s p.2)
  have hφ_inj : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext (s.injective h.1) (s.injective h.2)
  have hsub : (invFinset (σ * s) σ₂).image φ ⊆ invFinset σ σ₂ := by
    intro q hq
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
    rw [mem_invFinset] at hij ⊢
    refine ⟨?_, by simpa [φ, Equiv.Perm.mul_apply] using hij.2⟩
    have hnot : ¬ (i = k ∧ j = k₁) := by
      rintro ⟨hi, hj⟩
      have h2 := hij.2
      rw [hi, hj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h2
      have hsk : s k = k₁ := Equiv.swap_apply_left k k₁
      have hsk₁ : s k₁ = k := Equiv.swap_apply_right k k₁
      rw [hsk, hsk₁] at h2
      exact lt_asymm hinv h2
    have hilt : i.val < j.val := hij.1
    have hnot' : ¬ (i.val = k.val ∧ j.val = k.val + 1) :=
      fun ⟨hi, hj⟩ ↦ hnot ⟨Fin.ext hi, Fin.ext hj⟩
    dsimp only [φ, s]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff, k₁] at * <;> omega
  have hmem : (k, k₁) ∈ invFinset σ σ₂ := mem_invFinset.mpr ⟨by simp [k₁, Fin.lt_def], hinv⟩
  have hnotmem : (k, k₁) ∉ (invFinset (σ * s) σ₂).image φ := by
    intro h
    obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp h
    simp only [φ, Prod.mk.injEq] at heq
    have hi : i = k₁ := by simpa [s] using congrArg s heq.1
    have hj : j = k := by simpa [s] using congrArg s heq.2
    rw [mem_invFinset, hi, hj] at hij
    have : k.val + 1 < k.val := hij.1
    omega
  calc
    (invFinset (σ * s) σ₂).card = ((invFinset (σ * s) σ₂).image φ).card :=
      (Finset.card_image_of_injective _ hφ_inj).symm
    _ < (invFinset σ σ₂).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnotmem (h ▸ hmem)⟩)

/-- Adjacent-swap induction: any property of admissible permutations preserved by adjacent swaps
of equal entries transfers between any two admissible permutations for `X`. -/
theorem admissiblePerm_swap_induction {leA : LinearOrder U} {K : Set U} {n : ℕ}
    {X : Fin n → K} (P : Equiv.Perm (Fin n) → Prop)
    (hstep : ∀ (σ : Equiv.Perm (Fin n)) (k : Fin n) (hk : k.val + 1 < n),
      IsAdmissiblePerm leA X σ → X (σ k) = X (σ ⟨k.val + 1, hk⟩) →
        P σ → P (σ * Equiv.swap k ⟨k.val + 1, hk⟩))
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hσ₁ : IsAdmissiblePerm leA X σ₁) (hσ₂ : IsAdmissiblePerm leA X σ₂)
    (hP₁ : P σ₁) : P σ₂ := by
  suffices ∀ (m : ℕ) (σ : Equiv.Perm (Fin n)),
      (invFinset σ σ₂).card = m → IsAdmissiblePerm leA X σ → P σ → P σ₂ from
    this (invFinset σ₁ σ₂).card σ₁ rfl hσ₁ hP₁
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro σ hm hσ hP
    by_cases hempty : (invFinset σ σ₂).Nonempty
    · obtain ⟨⟨i, j⟩, hij⟩ := hempty
      rw [mem_invFinset] at hij
      let π : Equiv.Perm (Fin n) := σ₂⁻¹ * σ
      obtain ⟨k, hk, hkinv⟩ := exists_adj_inversion π hij.1 hij.2
      let k₁ : Fin n := ⟨k.val + 1, hk⟩
      have hXeq : X (σ k) = X (σ k₁) := by
        have h1 : leA.le (X (σ k)).1 (X (σ k₁)).1 :=
          isAdmissiblePerm_iff.mp hσ (by simp [k₁, Fin.le_def])
        have h2 : leA.le (X (σ k₁)).1 (X (σ k)).1 := by
          simpa [π, Equiv.Perm.mul_apply] using isAdmissiblePerm_iff.mp hσ₂ (le_of_lt hkinv)
        exact Subtype.ext (leA.le_antisymm _ _ h1 h2)
      have hlt : (invFinset (σ * Equiv.swap k k₁) σ₂).card < m :=
        hm ▸ invFinset_card_swap_lt σ σ₂ k hk hkinv
      exact ih _ hlt (σ * Equiv.swap k k₁) rfl
        (isAdmissiblePerm_mul_swap hσ k hk hXeq) (hstep σ k hk hσ hXeq hP)
    · have hstrict : StrictMono (σ₂⁻¹ * σ) := fun i j hij ↦ by
        by_contra hnot
        have hlt : (σ₂⁻¹ * σ) j < (σ₂⁻¹ * σ) i :=
          lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ ne_of_lt hij ((σ₂⁻¹ * σ).injective h).symm
        exact hempty ⟨(i, j), mem_invFinset.mpr ⟨hij, hlt⟩⟩
      have heq : σ = σ₂ := (inv_mul_eq_one.mp (perm_eq_one_of_strictMono _ hstrict)).symm
      exact heq ▸ hP

end AdmissibleSwaps

section WellDefinednessConditions

variable {U : Type*}

/-- Well-definedness condition `(WD2)` for `n = 2`. -/
def WD2 [AddCommSemigroup U] {K : Set U} (zeroK : K)
    (L : K → K → unitInterval → unitInterval → K) : Prop :=
  ∀ (x : K) (c d : unitInterval),
    (L x zeroK 1 c : U) + (L x x c 0 : U) = (L x zeroK 1 d : U) + (L x x d 0 : U)

/-- Definitional unfolding of `WD2`. -/
@[simp, grind =]
lemma wd2_iff [AddCommSemigroup U] {K : Set U} {zeroK : K}
    {L : K → K → unitInterval → unitInterval → K} :
    WD2 zeroK L ↔
      ∀ (x : K) (c d : unitInterval),
        (L x zeroK 1 c : U) + (L x x c 0 : U) = (L x zeroK 1 d : U) + (L x x d 0 : U) :=
  Iff.rfl

/-- Well-definedness condition `(WD3)` for `n = 3`. -/
def WD3 [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U} (zeroK : K)
    (L : K → K → unitInterval → unitInterval → K) : Prop :=
  (∀ (x : K) (b c d : unitInterval), b ≤ c → b ≤ d →
    (L x zeroK 1 c : U) + (L x x c b : U) = (L x zeroK 1 d : U) + (L x x d b : U)) ∧
  (∀ (x₁ x₂ : K), leA.le x₂.1 x₁.1 → ∀ (b c d : unitInterval), c ≤ b → d ≤ b →
    (L x₁ x₂ b c : U) + (L x₁ x₁ c 0 : U) = (L x₁ x₂ b d : U) + (L x₁ x₁ d 0 : U))

/-- Definitional unfolding of `WD3`. -/
@[simp, grind =]
lemma wd3_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U} {zeroK : K}
    {L : K → K → unitInterval → unitInterval → K} :
    WD3 leA zeroK L ↔
      (∀ (x : K) (b c d : unitInterval), b ≤ c → b ≤ d →
        (L x zeroK 1 c : U) + (L x x c b : U) = (L x zeroK 1 d : U) + (L x x d b : U)) ∧
      (∀ (x₁ x₂ : K), leA.le x₂.1 x₁.1 → ∀ (b c d : unitInterval), c ≤ b → d ≤ b →
        (L x₁ x₂ b c : U) + (L x₁ x₁ c 0 : U) = (L x₁ x₂ b d : U) + (L x₁ x₁ d 0 : U)) :=
  Iff.rfl

/-- Well-definedness condition `(WDn)` for `n ≥ 4`. -/
def WDn [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U}
    (L : K → K → unitInterval → unitInterval → K) : Prop :=
  ∀ (x₁ x₂ : K), leA.le x₂.1 x₁.1 → ∀ (b₁ b₂ c d : unitInterval),
    b₂ ≤ c → c ≤ b₁ → b₂ ≤ d → d ≤ b₁ →
    (L x₁ x₂ b₁ c : U) + (L x₁ x₁ c b₂ : U) = (L x₁ x₂ b₁ d : U) + (L x₁ x₁ d b₂ : U)

/-- Definitional unfolding of `WDn`. -/
@[simp, grind =]
lemma wdn_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {L : K → K → unitInterval → unitInterval → K} :
    WDn leA L ↔
      ∀ (x₁ x₂ : K), leA.le x₂.1 x₁.1 → ∀ (b₁ b₂ c d : unitInterval),
        b₂ ≤ c → c ≤ b₁ → b₂ ≤ d → d ≤ b₁ →
        (L x₁ x₂ b₁ c : U) + (L x₁ x₁ c b₂ : U) = (L x₁ x₂ b₁ d : U) + (L x₁ x₁ d b₂ : U) :=
  Iff.rfl

/-- Characterization of well-definedness of `choquetOp` for `n = 2`. -/
theorem wellDefined_two_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {zeroK : K} {L : K → K → unitInterval → unitInterval → K} :
    WellDefined leA zeroK (by decide : 0 < 2) L ↔ WD2 zeroK L := by
  constructor
  · intro hWD x c d
    let X : Fin 2 → K := fun _ ↦ x
    let μ : Capacity 2 := capacityOfFour ∅ {1} {0} Finset.univ
      (by decide) (by decide) (by decide) 0 c d 1 c.2.1 c.2.2 d.2.1 d.2.2 (fun _ ↦ rfl)
    have h1 : IsAdmissiblePerm leA X 1 := isAdmissiblePerm_iff.mpr fun _ _ _ ↦ leA.le_refl _
    have h2 : IsAdmissiblePerm leA X (Equiv.swap 0 1) :=
      isAdmissiblePerm_iff.mpr fun _ _ _ ↦ leA.le_refl _
    have hC := wellDefined_iff.mp hWD X μ 1 (Equiv.swap 0 1) h1 h2
    rw [choquetOp_two, choquetOp_two] at hC
    simpa [X, μ] using hC
  · intro hWD2
    refine wellDefined_iff.mpr fun X μ σ₁ σ₂ hσ₁ hσ₂ ↦ ?_
    refine admissiblePerm_swap_induction
      (fun σ ↦ choquetOp zeroK (by decide : 0 < 2) L X μ σ₁ =
        choquetOp zeroK (by decide : 0 < 2) L X μ σ)
      (fun σ k hk _ heq hP ↦ ?_) hσ₁ hσ₂ rfl
    rw [hP]
    apply choquetOp_mul_swap_eq zeroK (by decide : 0 < 2) L X μ σ k hk heq
    have hk0 : k = 0 := by ext; omega
    subst hk0
    have h0 : prevVal zeroK X σ (0 : Fin 2) = zeroK := prevVal_zero (by decide) zeroK X σ
    have hup0 : upperSet σ (0 : Fin 2) = Finset.univ := upperSet_zero (by decide) σ
    have hnext1 : nextUpperSet σ (1 : Fin 2) = ∅ := nextUpperSet_last σ
    have h1eq : (⟨(0 : Fin 2).val + 1, hk⟩ : Fin 2) = 1 := rfl
    rw [h1eq, h0, hup0, hnext1, μ.map_univ, μ.map_empty]
    exact hWD2 (X (σ 0)) _ _

/-- Characterization of well-definedness of `choquetOp` for `n = 3`. -/
theorem wellDefined_three_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hcancel : HasAddCancel U) {L : K → K → unitInterval → unitInterval → K} :
    WellDefined leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 3) L ↔
      WD3 leA ⟨zeroK, hK.zero_mem⟩ L := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  constructor
  · intro hWD
    refine ⟨?_, ?_⟩
    · intro x b c d hbc hbd
      let X : Fin 3 → K := fun i ↦ if i.val < 2 then x else oK
      have h1 : IsAdmissiblePerm leA X 1 := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [X, Fin.le_def] at hij ⊢
        all_goals first | exact leA.le_refl _ | exact (hK.le_admissible hadm x.2).2 | omega
      have hX01 : X ((1 : Equiv.Perm (Fin 3)) 0) = X ((1 : Equiv.Perm (Fin 3)) 1) := rfl
      have h2 := isAdmissiblePerm_mul_swap h1 0 (by decide) hX01
      let μ : Capacity 3 := capacityOfFour {2} {1, 2} {0, 2} Finset.univ
        (by decide) (by decide) (by decide) b c d 1 hbc c.2.2 hbd d.2.2
        (fun h ↦ absurd h (by decide))
      have hpair := pair_eq_of_choquetOp_mul_swap_eq hcancel zK (by decide : 0 < 3) L X μ 1 0
        (by decide) hX01 (wellDefined_iff.mp hWD X μ 1 (1 * Equiv.swap 0 1) h1 h2)
      have hu0 : upperSet (1 : Equiv.Perm (Fin 3)) 0 = Finset.univ := upperSet_zero (by decide) 1
      have hu1 : upperSet (1 : Equiv.Perm (Fin 3)) 1 = {1, 2} := by
        ext i; simp only [mem_upperSet_one, Finset.mem_insert, Finset.mem_singleton]
        fin_cases i <;> decide
      have hu1' : upperSet ((1 : Equiv.Perm (Fin 3)) * Equiv.swap 0 1) 1 = {0, 2} := by
        ext i; simp only [mem_upperSet_one_mul_swap, Finset.mem_insert, Finset.mem_singleton]
        fin_cases i <;> decide
      have hnext1 : nextUpperSet (1 : Equiv.Perm (Fin 3)) 1 = {2} := by
        rw [nextUpperSet_eq_upperSet_succ 1 1 (by decide)]
        ext i; simp only [mem_upperSet_one, Finset.mem_singleton]; fin_cases i <;> decide
      have h0 : prevVal zK X 1 (0 : Fin 3) = zK := prevVal_zero (by decide) zK X 1
      have h1eq : (⟨(0 : Fin 3).val + 1, by decide⟩ : Fin 3) = 1 := rfl
      have hμ2 : μ {2} = b := capacityOfFour_apply_A₀ (by decide) (by decide)
      rw [h1eq, h0, hu0, hu1, hu1', hnext1, μ.map_univ, hμ2] at hpair
      simpa [X, μ, zK] using hpair
    · intro x₁ x₂ hx b c d hcb hdb
      let X : Fin 3 → K := fun i ↦ if i.val = 0 then x₂ else x₁
      have h1 : IsAdmissiblePerm leA X 1 := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [X, Fin.le_def] at hij ⊢
        all_goals first | exact leA.le_refl _ | exact hx | omega
      have hX12 : X ((1 : Equiv.Perm (Fin 3)) 1) = X ((1 : Equiv.Perm (Fin 3)) 2) := rfl
      have h2 := isAdmissiblePerm_mul_swap h1 1 (by decide) hX12
      let μ : Capacity 3 := capacityOfFour ∅ {2} {1} {1, 2}
        (by decide) (by decide) (by decide) 0 c d b c.2.1 hcb d.2.1 hdb (fun _ ↦ rfl)
      have hpair := pair_eq_of_choquetOp_mul_swap_eq hcancel zK (by decide : 0 < 3) L X μ 1 1
        (by decide) hX12 (wellDefined_iff.mp hWD X μ 1 (1 * Equiv.swap 1 2) h1 h2)
      have hu1 : upperSet (1 : Equiv.Perm (Fin 3)) 1 = {1, 2} := by
        ext i; simp only [mem_upperSet_one, Finset.mem_insert, Finset.mem_singleton]
        fin_cases i <;> decide
      have hu2 : upperSet (1 : Equiv.Perm (Fin 3)) 2 = {2} := by
        ext i; simp only [mem_upperSet_one, Finset.mem_singleton]; fin_cases i <;> decide
      have hu2' : upperSet ((1 : Equiv.Perm (Fin 3)) * Equiv.swap 1 2) 2 = {1} := by
        ext i; simp only [mem_upperSet_one_mul_swap, Finset.mem_singleton]; fin_cases i <;> decide
      have hnext2 : nextUpperSet (1 : Equiv.Perm (Fin 3)) (2 : Fin 3) = ∅ := nextUpperSet_last 1
      have hprev : prevVal zK X 1 (1 : Fin 3) = x₂ := prevVal_succ_val zK X 1 0 (by decide)
      have h2eq : (⟨(1 : Fin 3).val + 1, by decide⟩ : Fin 3) = 2 := rfl
      have hμ12 : μ {1, 2} = b := capacityOfFour_apply_A₁₂ (fun h ↦ absurd h (by decide))
      rw [h2eq, hprev, hu1, hu2, hu2', hnext2, μ.map_empty, hμ12] at hpair
      simpa [X, μ] using hpair
  · intro hWD3
    refine wellDefined_iff.mpr fun X μ σ₁ σ₂ hσ₁ hσ₂ ↦ ?_
    refine admissiblePerm_swap_induction
      (fun σ ↦ choquetOp zK (by decide : 0 < 3) L X μ σ₁ =
        choquetOp zK (by decide : 0 < 3) L X μ σ)
      (fun σ k hk hσ heq hP ↦ ?_) hσ₁ hσ₂ rfl
    rw [hP]
    apply choquetOp_mul_swap_eq zK (by decide : 0 < 3) L X μ σ k hk heq
    have hk_cases : k = 0 ∨ k = 1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp at hk
    rcases hk_cases with rfl | rfl
    · have h0 : prevVal zK X σ (0 : Fin 3) = zK := prevVal_zero (by decide) zK X σ
      have hup0 : upperSet σ (0 : Fin 3) = Finset.univ := upperSet_zero (by decide) σ
      have h1eq : (⟨(0 : Fin 3).val + 1, hk⟩ : Fin 3) = 1 := rfl
      rw [h1eq, h0, hup0, μ.map_univ]
      have hbc : μ (nextUpperSet σ 1) ≤ μ (upperSet σ 1) :=
        μ.mono (nextUpperSet_subset_upperSet σ 1)
      have hbd : μ (nextUpperSet σ 1) ≤ μ (upperSet (σ * Equiv.swap 0 1) 1) := by
        rw [← nextUpperSet_mul_swap_of_ne σ 0 (by decide) (by decide : (1 : Fin 3) ≠ 0)]
        exact μ.mono (nextUpperSet_subset_upperSet _ 1)
      exact hWD3.1 (X (σ 0)) _ _ _ hbc hbd
    · have hprev : prevVal zK X σ (1 : Fin 3) = X (σ 0) :=
        prevVal_succ_val zK X σ 0 (by decide)
      have hnext2 : nextUpperSet σ (2 : Fin 3) = ∅ := nextUpperSet_last σ
      have h2eq : (⟨(1 : Fin 3).val + 1, hk⟩ : Fin 3) = 2 := rfl
      rw [h2eq, hprev, hnext2, μ.map_empty]
      have hle : leA.le (X (σ 0)).1 (X (σ 1)).1 := isAdmissiblePerm_iff.mp hσ (by decide)
      have hcb : μ (upperSet σ 2) ≤ μ (upperSet σ 1) :=
        μ.mono (upperSet_subset_of_le σ (by decide))
      have hdb : μ (upperSet (σ * Equiv.swap 1 2) 2) ≤ μ (upperSet σ 1) := by
        rw [← upperSet_mul_swap_of_ne σ 1 (by decide) (by decide : (1 : Fin 3) ≠ 2)]
        exact μ.mono (upperSet_subset_of_le _ (by decide))
      exact hWD3.2 (X (σ 1)) (X (σ 0)) hle _ _ _ hcb hdb

/-- Characterization of well-definedness of `choquetOp` for `n ≥ 4`. -/
theorem wellDefined_ge_four_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hcancel : HasAddCancel U) {n : ℕ} (hn : 4 ≤ n)
    {L : K → K → unitInterval → unitInterval → K} :
    WellDefined leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n) L ↔ WDn leA L := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  constructor
  · intro hWD x₁ x₂ hx b₁ b₂ c d hb₂c hcb₁ hb₂d hdb₁
    let X : Fin n → K := fun i ↦ if i.val = 0 then x₂ else if i.val ≤ 2 then x₁ else oK
    have h1 : IsAdmissiblePerm leA X 1 := isAdmissiblePerm_iff.mpr fun i j hij ↦ by
      have hij' : i.val ≤ j.val := hij
      change leA.le (X i).1 (X j).1
      dsimp only [X]
      split_ifs <;> first
        | exact leA.le_refl _
        | exact hx
        | exact (hK.le_admissible hadm x₂.2).2
        | exact (hK.le_admissible hadm x₁.2).2
        | omega
    let k : Fin n := ⟨1, by omega⟩
    have hkval : k.val = 1 := rfl
    have hk : k.val + 1 < n := by omega
    let k₁ : Fin n := ⟨k.val + 1, hk⟩
    let k₂ : Fin n := ⟨3, by omega⟩
    have hX12 : X ((1 : Equiv.Perm (Fin n)) k) = X ((1 : Equiv.Perm (Fin n)) k₁) := by
      simp [X, k, k₁]
    let σ₂ : Equiv.Perm (Fin n) := 1 * Equiv.swap k k₁
    have h2 : IsAdmissiblePerm leA X σ₂ := isAdmissiblePerm_mul_swap h1 k hk hX12
    let A₀ : Finset (Fin n) := upperSet 1 k₂
    let A₁ : Finset (Fin n) := upperSet 1 k₁
    let A₂ : Finset (Fin n) := upperSet σ₂ k₁
    let A₁₂ : Finset (Fin n) := upperSet 1 k
    have h01 : A₀ ⊆ A₁ := upperSet_subset_of_le 1 (by simp [k, k₁, k₂, Fin.le_def])
    have hnext : nextUpperSet (1 : Equiv.Perm (Fin n)) k₁ = A₀ :=
      nextUpperSet_eq_upperSet_succ 1 k₁ (by simp [k₁, hkval]; omega)
    have h02 : A₀ ⊆ A₂ := by
      rw [← hnext, ← nextUpperSet_mul_swap_of_ne 1 k hk (by simp [k, k₁, Fin.ext_iff])]
      exact nextUpperSet_subset_upperSet σ₂ k₁
    have h12 : A₁ ∪ A₂ = A₁₂ := by
      ext i
      simp only [A₁, A₂, A₁₂, σ₂, Finset.mem_union, mem_upperSet_one, mem_upperSet_one_mul_swap]
      simp only [Equiv.swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff, k, k₁] at * <;> omega
    have hne1 : A₁₂ ≠ A₁ := fun h ↦ by
      have hmem : k ∈ A₁ := h ▸ mem_upperSet_one.mpr le_rfl
      have : 2 ≤ 1 := mem_upperSet_one.mp hmem
      omega
    have hne2 : A₁₂ ≠ A₂ := fun h ↦ by
      have hmem : k₁ ∈ A₂ := h ▸ mem_upperSet_one.mpr (by simp [k, k₁])
      simp [A₂, σ₂, k, k₁] at hmem
    have hA0 : A₀ = ∅ → b₂ = 0 := fun h ↦
      absurd (h ▸ mem_upperSet_one.mpr (le_rfl : k₂.val ≤ k₂.val)) (Finset.notMem_empty k₂)
    have hA12 : A₁₂ = Finset.univ → b₁ = 1 := fun h ↦ by
      have hmem : (⟨0, by omega⟩ : Fin n) ∈ A₁₂ := h ▸ Finset.mem_univ _
      have : 1 ≤ 0 := mem_upperSet_one.mp hmem
      omega
    let μ : Capacity n := capacityOfFour A₀ A₁ A₂ A₁₂ h12 hne1 hne2
      b₂ c d b₁ hb₂c hcb₁ hb₂d hdb₁ hA0
    have hpair := pair_eq_of_choquetOp_mul_swap_eq hcancel zK (by omega : 0 < n) L X μ 1 k hk
      hX12 (wellDefined_iff.mp hWD X μ 1 σ₂ h1 h2)
    have hprev : prevVal zK X 1 k = x₂ := by
      simpa [X, k] using prevVal_succ_val zK X 1 ⟨0, by omega⟩ (by dsimp only; omega)
    have hXk : X ((1 : Equiv.Perm (Fin n)) k) = x₁ := by simp [X, k]
    have hμ0 : μ A₀ = b₂ := capacityOfFour_apply_A₀ h01 h02
    have hμ12 : μ A₁₂ = b₁ := capacityOfFour_apply_A₁₂ hA12
    change (L (X ((1 : Equiv.Perm (Fin n)) k)) (prevVal zK X 1 k) (μ A₁₂) (μ A₁) : U) +
        (L (X ((1 : Equiv.Perm (Fin n)) k)) (X ((1 : Equiv.Perm (Fin n)) k))
          (μ A₁) (μ (nextUpperSet 1 k₁)) : U) =
      (L (X ((1 : Equiv.Perm (Fin n)) k)) (prevVal zK X 1 k) (μ A₁₂) (μ A₂) : U) +
        (L (X ((1 : Equiv.Perm (Fin n)) k)) (X ((1 : Equiv.Perm (Fin n)) k))
          (μ A₂) (μ (nextUpperSet 1 k₁)) : U) at hpair
    rw [hprev, hXk, hnext, hμ0, hμ12] at hpair
    simpa [μ] using hpair
  · intro hWDn
    refine wellDefined_iff.mpr fun X μ σ₁ σ₂ hσ₁ hσ₂ ↦ ?_
    refine admissiblePerm_swap_induction
      (fun σ ↦ choquetOp zK (by omega : 0 < n) L X μ σ₁ =
        choquetOp zK (by omega : 0 < n) L X μ σ)
      (fun σ k hk hσ heq hP ↦ ?_) hσ₁ hσ₂ rfl
    rw [hP]
    apply choquetOp_mul_swap_eq zK (by omega : 0 < n) L X μ σ k hk heq
    have hprev_le : leA.le (prevVal zK X σ k).1 (X (σ k)).1 := by
      rw [prevVal_def]
      split_ifs
      · exact (hK.le_admissible hadm (X (σ k)).2).1
      · exact isAdmissiblePerm_iff.mp hσ (by simp [Fin.le_def])
    have hb₂c : μ (nextUpperSet σ ⟨k.val + 1, hk⟩) ≤ μ (upperSet σ ⟨k.val + 1, hk⟩) :=
      μ.mono (nextUpperSet_subset_upperSet σ ⟨k.val + 1, hk⟩)
    have hcb₁ : μ (upperSet σ ⟨k.val + 1, hk⟩) ≤ μ (upperSet σ k) :=
      μ.mono (upperSet_subset_of_le σ (by simp [Fin.le_def]))
    have hb₂d : μ (nextUpperSet σ ⟨k.val + 1, hk⟩) ≤
        μ (upperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) ⟨k.val + 1, hk⟩) := by
      rw [← nextUpperSet_mul_swap_of_ne σ k hk (by simp [Fin.ext_iff])]
      exact μ.mono (nextUpperSet_subset_upperSet _ ⟨k.val + 1, hk⟩)
    have hdb₁ : μ (upperSet (σ * Equiv.swap k ⟨k.val + 1, hk⟩) ⟨k.val + 1, hk⟩) ≤
        μ (upperSet σ k) := by
      rw [← upperSet_mul_swap_of_ne σ k hk (by simp [Fin.ext_iff])]
      exact μ.mono (upperSet_subset_of_le _ (by simp [Fin.le_def]))
    exact hWDn (X (σ k)) (prevVal zK X σ k) hprev_le _ _ _ _ hb₂c hcb₁ hb₂d hdb₁

end WellDefinednessConditions

end Papers.arxiv_2404_07994
