module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, "Structure of non-trivial
   intersecting families", arXiv:2412.07974, https://arxiv.org/abs/2412.07974, DOI:
   https://doi.org/10.1090/proc/17238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07974.Families
public import PaperLib.Combinatorics.SetFamily.CrossIntersectingSum

/-!
# Preliminaries: Theorem 1.1, Corollary 2.1, Lemma 2.2, and Minimal Common Intersection Bridge

This module formalizes the preliminary tools from Sections 1 and 2.1 of Andrey Kupavskii,
*Structure of non-trivial intersecting families* (`arXiv:2412.07974`):

- **Theorem 1.1** (`thm1_kupavskii_zakharov`, `thm1_kupavskii_zakharov_nat`): specialization of
  the Kupavskii–Zakharov diversity upper bound to `Fin n`.
- **Corollary 2.1** (`cor_crossIntersecting_le`, `cor_crossIntersecting_sub_add`, and `Fin n`
  specializations): two-family cross-intersecting sum bounds with strictness conditions.
- **Lemma 2.2** (`lem_minimal_transversal_two`, with `card_familyF2`, `card_familyT2`,
  `isMinimalTransversalFamily_familyT2`): exact maximization of `#ℱ + #ℋ` over minimal
  `2`-transversal `s`-uniform families `ℋ` and their maximal cross-intersecting `(k - 1)`-uniform
  partners `ℱ`.
- **Minimal common intersection bridge**: reduction from `IsMinimalCommonInter` to
  `IsMinimalTransversalFamily 2` via removing `commonInter`, yielding `#ℳ ≤ k - t + 1` and the
  unique-missing-element property.
-/

namespace Papers.arxiv_2412_07974

open Finset

private lemma card_filter_not_disjoint_powersetCard {α : Type*} [DecidableEq α]
    {U T : Finset α} (hTU : T ⊆ U) (r : ℕ) :
    #((U.powersetCard r).filter fun G ↦ ¬ Disjoint G T) = (#U).choose r - (#U - #T).choose r := by
  have hpart := card_filter_add_card_filter_not (s := U.powersetCard r) (fun G ↦ ¬ Disjoint G T)
  have hdisj : (U.powersetCard r).filter (fun G ↦ ¬ ¬ Disjoint G T) = (U \ T).powersetCard r := by
    ext G
    simp only [mem_filter, not_not, mem_powersetCard, subset_sdiff]
    tauto
  rw [hdisj, card_powersetCard, card_powersetCard, card_sdiff_of_subset hTU] at hpart
  omega

private lemma card_eq_sum_min_hit {m s : ℕ} {u : Fin s → Fin m}
    {ℱ : Finset (Finset (Fin m))} (hℱ : ∀ F ∈ ℱ, ∃ r : Fin s, u r ∈ F) :
    #ℱ = ∑ r : Fin s, #(ℱ.filter fun F ↦ u r ∈ F ∧ ∀ q : Fin s, q < r → u q ∉ F) := by
  let P : Fin s → Finset (Finset (Fin m)) := fun r ↦
    ℱ.filter fun F ↦ u r ∈ F ∧ ∀ q : Fin s, q < r → u q ∉ F
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin s)) : Set (Fin s)) P := by
    intro r₁ _ r₂ _ hne
    change Disjoint (P r₁) (P r₂)
    rw [Finset.disjoint_left]
    intro F hF₁ hF₂
    obtain ⟨_, hr₁, hmin₁⟩ := mem_filter.mp hF₁
    obtain ⟨_, hr₂, hmin₂⟩ := mem_filter.mp hF₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin₂ r₁ hlt hr₁
    · exact hmin₁ r₂ hgt hr₂
  have hunion : Finset.univ.biUnion P = ℱ := by
    ext F
    simp only [mem_biUnion, mem_univ, true_and, P, mem_filter]
    constructor
    · rintro ⟨_, hF, _, _⟩; exact hF
    · intro hF
      let S : Finset (Fin s) := Finset.univ.filter fun r ↦ u r ∈ F
      have hSne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hℱ F hF
        exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
      refine ⟨S.min' hSne, hF, (mem_filter.mp (min'_mem S hSne)).2, fun q hq huq ↦ ?_⟩
      exact not_le_of_gt hq (min'_le S q (mem_filter.mpr ⟨mem_univ q, huq⟩))
  conv_lhs => rw [← hunion]
  rw [card_biUnion hdisj]

private def lem2Bound (m k s z : ℕ) : ℕ :=
  ∑ r ∈ Finset.range s,
    ((m - 1 - r).choose (k - 2) -
      (if r < z - 1 then m - s - 1 else m - s - 1 - (r + 2 - z)).choose (k - 2))

private lemma lem2Bound_two (m k s : ℕ) :
    lem2Bound m k s 2 =
      ∑ r ∈ Finset.range s,
        ((m - 1 - r).choose (k - 2) - (m - s - 1 - r).choose (k - 2)) := by
  unfold lem2Bound
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hr
  · have hr0 : r = 0 := by omega
    subst hr0; simp
  · congr 2

private lemma lem2Bound_step {m k s z : ℕ} (hk : 4 ≤ k) (_hs : 1 ≤ s) (hks : k + s ≤ m)
    (hz3 : 3 ≤ z) (hzs : z ≤ s + 1) :
    lem2Bound m k s z + 2 ≤ lem2Bound m k s (z - 1) := by
  unfold lem2Bound
  let t : ℕ → ℕ → ℕ := fun w r ↦
    (m - 1 - r).choose (k - 2) -
      (if r < w - 1 then m - s - 1 else m - s - 1 - (r + 2 - w)).choose (k - 2)
  change (∑ r ∈ Finset.range s, t z r) + 2 ≤ ∑ r ∈ Finset.range s, t (z - 1) r
  have hmem : z - 2 ∈ Finset.range s := mem_range.mpr (by omega)
  have hle : ∀ r ∈ Finset.range s, t z r ≤ t (z - 1) r := by
    intro r _
    dsimp only [t]
    refine Nat.sub_le_sub_left ?_ _
    refine Nat.choose_le_choose (k - 2) ?_
    split_ifs <;> omega
  have hstrict : t z (z - 2) + 2 ≤ t (z - 1) (z - 2) := by
    dsimp only [t]
    rw [ite_eq_left (by omega : z - 2 < z - 1), ite_eq_right (by omega : ¬ z - 2 < z - 1 - 1)]
    have hidx : m - s - 1 - (z - 2 + 2 - (z - 1)) = m - s - 2 := by omega
    rw [hidx]
    have htop : (m - s - 1).choose (k - 2) ≤ (m - 1 - (z - 2)).choose (k - 2) :=
      Nat.choose_le_choose (k - 2) (by omega)
    have hpas : (m - s - 1).choose (k - 2) =
        (m - s - 2).choose (k - 3) + (m - s - 2).choose (k - 2) := by
      have h := Nat.choose_succ_succ (m - s - 2) (k - 3)
      rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
        show m - s - 2 + 1 = m - s - 1 by omega,
        show k - 3 + 1 = k - 2 by omega] at h
    have hge2 : 2 ≤ (m - s - 2).choose (k - 3) := by
      calc 2 ≤ k - 2 := by omega
        _ = (k - 2).choose (k - 3) := by
          rw [Nat.choose_symm_of_eq_add (by omega : k - 2 = (k - 3) + 1), Nat.choose_one_right]
        _ ≤ (m - s - 2).choose (k - 3) := Nat.choose_le_choose (k - 3) (by omega)
    omega
  have hsum_er : ∑ r ∈ (Finset.range s).erase (z - 2), t z r ≤
      ∑ r ∈ (Finset.range s).erase (z - 2), t (z - 1) r :=
    Finset.sum_le_sum fun r hr ↦ hle r (mem_of_mem_erase hr)
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ (t (z - 1)) hmem]
  omega

private lemma lem2Bound_add_le {m k s z : ℕ} (hk : 4 ≤ k) (hs : 1 ≤ s) (hks : k + s ≤ m)
    (hz2 : 2 ≤ z) (hzs : z ≤ s + 1) :
    lem2Bound m k s z + z ≤ lem2Bound m k s 2 + 2 ∧
      (3 ≤ z → lem2Bound m k s z + z < lem2Bound m k s 2 + 2) := by
  induction hd : z - 2 generalizing z with
  | zero =>
    have hz : z = 2 := by omega
    subst hz
    exact ⟨le_rfl, fun h ↦ by omega⟩
  | succ d ih =>
    have hstep := lem2Bound_step hk hs hks (by omega : 3 ≤ z) hzs
    have hprev := ih (z := z - 1) (by omega) (by omega) (by omega)
    exact ⟨by omega, fun _ ↦ by omega⟩

private lemma exists_equiv_pair_disjoint {m s : ℕ} {H₁ H₂ A B : Finset (Fin m)}
    (hH₁ : #H₁ = s) (hH₂ : #H₂ = s) (hHdisj : Disjoint H₁ H₂)
    (hA : #A = s) (hB : #B = s) (hABdisj : Disjoint A B) :
    ∃ e : Fin m ≃ Fin m,
      H₁.map e.toEmbedding = A ∧ H₂.map e.toEmbedding = B := by
  set C₁ : Finset (Fin m) := Finset.univ \ (H₁ ∪ H₂)
  set C₂ : Finset (Fin m) := Finset.univ \ (A ∪ B)
  have hC₁ : #C₁ = m - (s + s) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hHdisj, hH₁, hH₂]
  have hC₂ : #C₂ = m - (s + s) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hABdisj, hA, hB]
  let e₁ : {x : Fin m // x ∈ H₁} ≃ {y : Fin m // y ∈ A} :=
    Fintype.equivOfCardEq (by simp [hH₁, hA])
  let e₂ : {x : Fin m // x ∈ H₂} ≃ {y : Fin m // y ∈ B} :=
    Fintype.equivOfCardEq (by simp [hH₂, hB])
  let e₃ : {x : Fin m // x ∈ C₁} ≃ {y : Fin m // y ∈ C₂} :=
    Fintype.equivOfCardEq (by simp [hC₁, hC₂])
  let f : Fin m → Fin m := fun x ↦
    if h1 : x ∈ H₁ then (e₁ ⟨x, h1⟩).1
    else if h2 : x ∈ H₂ then (e₂ ⟨x, h2⟩).1
    else (e₃ ⟨x, mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩⟩).1
  let g : Fin m → Fin m := fun y ↦
    if h1 : y ∈ A then (e₁.symm ⟨y, h1⟩).1
    else if h2 : y ∈ B then (e₂.symm ⟨y, h2⟩).1
    else (e₃.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, by simp [h1, h2]⟩⟩).1
  have hgf : Function.LeftInverse g f := by
    intro x
    dsimp only [f, g]
    by_cases h1 : x ∈ H₁
    · rw [dite_eq_left h1, dite_eq_left (e₁ ⟨x, h1⟩).2]
      exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, h1⟩)
    · rw [dite_eq_right h1]
      by_cases h2 : x ∈ H₂
      · rw [dite_eq_left h2]
        have hmemB : (e₂ ⟨x, h2⟩).1 ∈ B := (e₂ ⟨x, h2⟩).2
        have hnotA : (e₂ ⟨x, h2⟩).1 ∉ A := Finset.disjoint_right.mp hABdisj hmemB
        rw [dite_eq_right hnotA, dite_eq_left hmemB]
        exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, h2⟩)
      · rw [dite_eq_right h2]
        have hmemC₂ : (e₃ ⟨x, mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩⟩).1 ∈ C₂ :=
          (e₃ ⟨x, mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩⟩).2
        have hnotAB : (e₃ ⟨x, mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩⟩).1 ∉ A ∪ B :=
          (mem_sdiff.mp hmemC₂).2
        have hnotA : (e₃ ⟨x, mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩⟩).1 ∉ A :=
          fun h ↦ hnotAB (mem_union_left B h)
        have hnotB : (e₃ ⟨x, mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩⟩).1 ∉ B :=
          fun h ↦ hnotAB (mem_union_right A h)
        rw [dite_eq_right hnotA, dite_eq_right hnotB]
        exact congrArg Subtype.val (e₃.symm_apply_apply _)
  have hfg : Function.RightInverse g f := by
    intro y
    dsimp only [f, g]
    by_cases h1 : y ∈ A
    · rw [dite_eq_left h1, dite_eq_left (e₁.symm ⟨y, h1⟩).2]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, h1⟩)
    · rw [dite_eq_right h1]
      by_cases h2 : y ∈ B
      · rw [dite_eq_left h2]
        have hmemH₂ : (e₂.symm ⟨y, h2⟩).1 ∈ H₂ := (e₂.symm ⟨y, h2⟩).2
        have hnotH₁ : (e₂.symm ⟨y, h2⟩).1 ∉ H₁ := Finset.disjoint_right.mp hHdisj hmemH₂
        rw [dite_eq_right hnotH₁, dite_eq_left hmemH₂]
        exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, h2⟩)
      · rw [dite_eq_right h2]
        have hmemC₁ : (e₃.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, by simp [h1, h2]⟩⟩).1 ∈ C₁ :=
          (e₃.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, by simp [h1, h2]⟩⟩).2
        have hnotH₁₂ : (e₃.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, by simp [h1, h2]⟩⟩).1 ∉ H₁ ∪ H₂ :=
          (mem_sdiff.mp hmemC₁).2
        have hnotH₁ : (e₃.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, by simp [h1, h2]⟩⟩).1 ∉ H₁ :=
          fun h ↦ hnotH₁₂ (mem_union_left H₂ h)
        have hnotH₂ : (e₃.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, by simp [h1, h2]⟩⟩).1 ∉ H₂ :=
          fun h ↦ hnotH₁₂ (mem_union_right H₁ h)
        rw [dite_eq_right hnotH₁, dite_eq_right hnotH₂]
        exact congrArg Subtype.val (e₃.apply_symm_apply _)
  refine ⟨⟨f, g, hgf, hfg⟩, ?_, ?_⟩
  · ext y
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp only [f]; rw [dite_eq_left hx]; exact (e₁ ⟨x, hx⟩).2
    · intro hy
      refine ⟨g y, ?_, hfg y⟩
      dsimp only [g]; rw [dite_eq_left hy]; exact (e₁.symm ⟨y, hy⟩).2
  · ext y
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∉ H₁ := Finset.disjoint_right.mp hHdisj hx
      dsimp only [f]; rw [dite_eq_right hx1, dite_eq_left hx]; exact (e₂ ⟨x, hx⟩).2
    · intro hy
      have hy1 : y ∉ A := Finset.disjoint_right.mp hABdisj hy
      refine ⟨g y, ?_, hfg y⟩
      dsimp only [g]; rw [dite_eq_right hy1, dite_eq_left hy]; exact (e₂.symm ⟨y, hy⟩).2

@[expose] public section

/-! ### Theorem 1.1 (Kupavskii–Zakharov diversity bound) -/

/-- Theorem 1.1 (Kupavskii–Zakharov): if `2k < n`, `3 ≤ u ≤ k` is real, and `ℱ ⊆ ([n] choose k)`
is intersecting with `γ(ℱ) ≥ Ring.choose (n - u - 1) (n - k - 1)`, then `#ℱ` is bounded by
`(n - 1).choose (k - 1) + Ring.choose (n - u - 1) (n - k - 1) - Ring.choose (n - u - 1) (k - 1)`. -/
theorem thm1_kupavskii_zakharov {n k : ℕ} (h2k : 2 * k < n) {u : ℝ} (hu3 : 3 ≤ u) (huk : u ≤ k)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : Ring.choose ((n : ℝ) - u - 1) (n - k - 1) ≤ (ℱ.diversity : ℝ)) :
    (#ℱ : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) +
      Ring.choose ((n : ℝ) - u - 1) (n - k - 1) -
      Ring.choose ((n : ℝ) - u - 1) (k - 1) := by
  simpa only [Fintype.card_fin] using
    Finset.card_le_of_diversity_ge (α := Fin n) (k := k) (by simpa using h2k)
      hu3 huk hsz hinter (by simpa using hdiv)

/-- Integer-parameter form of Theorem 1.1 (Kupavskii–Zakharov) on `Fin n`. -/
theorem thm1_kupavskii_zakharov_nat {n k u : ℕ} (hu : 3 ≤ u) (huk : u ≤ k) (h2k : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : (n - u - 1).choose (n - k - 1) ≤ ℱ.diversity) :
    #ℱ ≤ (n - 1).choose (k - 1) + (n - u - 1).choose (n - k - 1) -
      (n - u - 1).choose (k - 1) := by
  simpa only [Fintype.card_fin] using
    Finset.card_le_of_diversity_ge_nat (α := Fin n) hu huk (by simpa using h2k)
      hsz hinter (by simpa using hdiv)

/-! ### Corollary 2.1 (Cross-intersecting sum bounds) -/

/-- First part of Corollary 2.1: for cross-intersecting families `𝒜 ⊆ Y.powersetCard a` and
`ℬ ⊆ Y.powersetCard b` with `1 ≤ a, b`, `a + b < #Y`, and
`a ≤ b → #ℬ ≤ (#Y - b - 1 + a).choose (a - 1)`, we have `#𝒜 + #ℬ ≤ (#Y).choose a`, with strict
inequality whenever `ℬ.Nonempty`. -/
theorem cor_crossIntersecting_le {α : Type*} [DecidableEq α] {Y : Finset α} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < #Y)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ)
    (hhi : a ≤ b → #ℬ ≤ (#Y - b - 1 + a).choose (a - 1)) :
    #𝒜 + #ℬ ≤ (#Y).choose a ∧ (ℬ.Nonempty → #𝒜 + #ℬ < (#Y).choose a) := by
  refine Finset.card_add_card_le_choose_of_crossIntersecting ha hb hab h𝒜 hℬ hcross fun hle ↦ ?_
  simpa only [show #Y - (b + 1 - a) = #Y - b - 1 + a by omega] using hhi hle

/-- Second part of Corollary 2.1: for cross-intersecting families `𝒜 ⊆ Y.powersetCard a` and
`ℬ ⊆ Y.powersetCard b` with `1 ≤ b < a`, `a + b < #Y`, `1 ≤ j ≤ b`, and
`(#Y - j).choose (b - j) ≤ #ℬ`, we have
`#𝒜 + #ℬ ≤ (#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j)`, with strict inequality
when `(#Y - j).choose (b - j) < #ℬ` unless `b = a - 1`, `j = 1`, and `#ℬ = (#Y).choose b`. -/
theorem cor_crossIntersecting_sub_add {α : Type*} [DecidableEq α] {Y : Finset α} {a b j : ℕ}
    (hb : 1 ≤ b) (hba : b < a) (hab : a + b < #Y) (hj1 : 1 ≤ j) (hjb : j ≤ b)
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard a) (hℬ : ℬ ⊆ Y.powersetCard b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ)
    (hℬ_lo : (#Y - j).choose (b - j) ≤ #ℬ) :
    #𝒜 + #ℬ ≤ (#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j) ∧
      ((#Y - j).choose (b - j) < #ℬ →
        ¬ (b = a - 1 ∧ j = 1 ∧ #ℬ = (#Y).choose b) →
        #𝒜 + #ℬ < (#Y).choose a - (#Y - j).choose a + (#Y - j).choose (b - j)) := by
  have h := Finset.card_add_card_le_choose_sub_add_of_crossIntersecting
    (by omega : 1 ≤ a) hb hab (by omega : b + 1 ≤ a + j) hjb h𝒜 hℬ hcross hℬ_lo
    (fun hle ↦ by omega)
  refine ⟨h.1, fun hlt hnot ↦ h.2 hlt ?_⟩
  rintro ⟨hja, hBeq⟩
  apply hnot
  have hba1 : b = a - 1 := by omega
  have hj_eq : j = 1 := by omega
  refine ⟨hba1, hj_eq, ?_⟩
  simpa only [show #Y + a - b - 1 = #Y by omega, show a - 1 = b by omega] using hBeq

/-- `Fin n` specialization of the first part of Corollary 2.1. -/
theorem cor_crossIntersecting_le_fin {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized a)
    (hℬ : (ℬ : Set (Finset (Fin n))).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) ℬ)
    (hhi : a ≤ b → #ℬ ≤ (n - b - 1 + a).choose (a - 1)) :
    #𝒜 + #ℬ ≤ n.choose a ∧ (ℬ.Nonempty → #𝒜 + #ℬ < n.choose a) := by
  have h := cor_crossIntersecting_le (Y := (Finset.univ : Finset (Fin n))) ha hb
    (by simpa using hab)
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, h𝒜 hA⟩)
    (fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hℬ hB⟩)
    hcross (by simpa using hhi)
  simpa using h

/-- `Fin n` specialization of the second part of Corollary 2.1. -/
theorem cor_crossIntersecting_sub_add_fin {n a b j : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hab : a + b < n) (hj1 : 1 ≤ j) (hjb : j ≤ b)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized a)
    (hℬ : (ℬ : Set (Finset (Fin n))).Sized b)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) ℬ)
    (hℬ_lo : (n - j).choose (b - j) ≤ #ℬ) :
    #𝒜 + #ℬ ≤ n.choose a - (n - j).choose a + (n - j).choose (b - j) ∧
      ((n - j).choose (b - j) < #ℬ →
        ¬ (b = a - 1 ∧ j = 1 ∧ #ℬ = n.choose b) →
        #𝒜 + #ℬ < n.choose a - (n - j).choose a + (n - j).choose (b - j)) := by
  have h := cor_crossIntersecting_sub_add (Y := (Finset.univ : Finset (Fin n))) hb hba
    (by simpa using hab) hj1 hjb
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, h𝒜 hA⟩)
    (fun B hB ↦ mem_powersetCard.mpr ⟨subset_univ B, hℬ hB⟩)
    hcross (by simpa using hℬ_lo)
  simpa using h

/-! ### Lemma 2.2 (Extremal size of minimal `2`-transversal families and their partners) -/

/-- Exact cardinality of `𝒯_2^s`: `#(familyT2 m s) = 2` whenever `1 ≤ s` and `2 * s ≤ m`. -/
lemma card_familyT2 {m s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s ≤ m) :
    #(familyT2 m s) = 2 := by
  rw [familyT2_def]
  refine card_pair fun hEq ↦ ?_
  have h0 : (⟨0, by omega⟩ : Fin m) ∈ finIcc m 1 s := by rw [mem_finIcc]; dsimp; omega
  rw [hEq, mem_finIcc] at h0
  dsimp at h0; omega

/-- Every set in `𝒯_2^s` has cardinality `s`. -/
lemma sized_familyT2 {m s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s ≤ m) :
    (familyT2 m s : Set (Finset (Fin m))).Sized s := by
  intro A hA
  rw [mem_coe, familyT2_def, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl
  · rw [card_finIcc (by omega) (by omega) (by omega)]; omega
  · rw [card_finIcc (by omega) (by omega) h2s]; omega

/-- `𝒯_2^s` is a minimal family with transversal number `2`. -/
lemma isMinimalTransversalFamily_familyT2 {m s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s ≤ m) :
    (familyT2 m s).IsMinimalTransversalFamily 2 := by
  set A := finIcc m 1 s
  set B := finIcc m (s + 1) (2 * s)
  have hdisj : Disjoint A B := disjoint_finIcc_of_lt (by omega)
  have hxA : (⟨0, by omega⟩ : Fin m) ∈ A := by rw [mem_finIcc]; dsimp; omega
  have hxB : (⟨s, by omega⟩ : Fin m) ∈ B := by rw [mem_finIcc]; dsimp; omega
  have hAB : A ≠ B := fun h ↦ Finset.disjoint_left.mp hdisj hxA (h ▸ hxA)
  rw [Finset.isMinimalTransversalFamily_iff]
  refine ⟨le_antisymm ?_ ?_, fun ℱ' hℱ' ↦ ?_⟩
  · have htr : (familyT2 m s).IsTransversal {⟨0, by omega⟩, ⟨s, by omega⟩} := by
      intro E hE
      rw [familyT2_def, mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact ⟨⟨0, by omega⟩, mem_inter.mpr ⟨mem_insert_self _ _, hxA⟩⟩
      · exact ⟨⟨s, by omega⟩, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hxB⟩⟩
    exact htr.transversalNum_le.trans (by exact_mod_cast card_le_two)
  · rw [Finset.le_transversalNum_iff]
    intro T hT
    obtain ⟨a, ha⟩ := hT A (by rw [familyT2_def]; exact mem_insert_self _ _)
    obtain ⟨b, hb⟩ := hT B (by rw [familyT2_def]; exact mem_insert_of_mem (mem_singleton_self _))
    rw [mem_inter] at ha hb
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj ha.2 (h ▸ hb.2)
    have hsub : {a, b} ⊆ T := by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact hb.1
    have hcard : 2 ≤ #T := by
      calc 2 = #({a, b} : Finset (Fin m)) := (card_pair hab).symm
        _ ≤ #T := card_le_card hsub
    exact_mod_cast hcard
  · have hcard_lt : #ℱ' < 2 := by
      have := card_lt_card hℱ'
      rwa [card_familyT2 hs h2s] at this
    interval_cases h : #ℱ'
    · rw [card_eq_zero.mp h, Finset.transversalNum_empty]; decide
    · obtain ⟨E, rfl⟩ := card_eq_one.mp h
      have hEmem : E ∈ familyT2 m s := hℱ'.1 (mem_singleton_self E)
      have hEne : E.Nonempty := by
        rw [familyT2_def, mem_insert, mem_singleton] at hEmem
        rcases hEmem with rfl | rfl
        · exact ⟨⟨0, by omega⟩, hxA⟩
        · exact ⟨⟨s, by omega⟩, hxB⟩
      obtain ⟨x, hxE⟩ := hEne
      have htr : ({E} : Finset (Finset (Fin m))).IsTransversal {x} := by
        intro F hF; rw [mem_singleton.mp hF]
        exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hxE⟩⟩
      exact lt_of_le_of_lt htr.transversalNum_le (by simp)

/-- `maxCrossIntersecting` commutes with ground-set bijections. -/
lemma maxCrossIntersecting_map_equiv {m r : ℕ} (e : Fin m ≃ Fin m)
    (ℋ : Finset (Finset (Fin m))) :
    maxCrossIntersecting m r (ℋ.map e.finsetCongr.toEmbedding) =
      (maxCrossIntersecting m r ℋ).map e.finsetCongr.toEmbedding := by
  ext F
  simp only [mem_maxCrossIntersecting, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨hcard, hhit⟩
    refine ⟨F.map e.symm.toEmbedding, ⟨by rw [card_map]; exact hcard, ?_⟩, ?_⟩
    · intro H hH hdisj
      apply hhit (H.map e.toEmbedding) ⟨H, hH, rfl⟩
      rw [Finset.disjoint_left] at hdisj ⊢
      intro y hyF hyH
      obtain ⟨x, hxH, rfl⟩ := mem_map.mp hyH
      exact hdisj (mem_map.mpr ⟨e x, hyF, e.symm_apply_apply x⟩) hxH
    · ext y; simp
  · rintro ⟨A, ⟨hcard, hhit⟩, rfl⟩
    refine ⟨by rw [card_map]; exact hcard, ?_⟩
    rintro _ ⟨H, hH, rfl⟩ hdisj
    exact hhit H hH (by simpa [disjoint_map] using hdisj)

/-- Exact size formula for `ℱ_2^s` (paper equation `eqfs`). -/
lemma card_familyF2 {m k s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s ≤ m) (hk : 2 ≤ k) :
    #(familyF2 m k s) =
      ∑ r ∈ Finset.range s,
        ((m - 1 - r).choose (k - 2) - (m - s - 1 - r).choose (k - 2)) := by
  let u : Fin s → Fin m := fun r ↦ ⟨r.val, by omega⟩
  set B := finIcc m (s + 1) (2 * s)
  have hhit : ∀ F ∈ familyF2 m k s, ∃ r : Fin s, u r ∈ F := by
    intro F hF
    rw [familyF2_def, mem_maxCrossIntersecting] at hF
    have h1 := hF.2 (finIcc m 1 s) (by rw [familyT2_def]; exact mem_insert_self _ _)
    obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp h1
    obtain ⟨hxF, hxA⟩ := mem_inter.mp hx
    rw [mem_finIcc] at hxA
    exact ⟨⟨x.val, by omega⟩, by simpa [u] using hxF⟩
  rw [card_eq_sum_min_hit hhit, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set U := finIcc m (r.val + 2) m
  have hUcard : #U = m - 1 - r.val := by
    rw [card_finIcc (by omega) (by omega) le_rfl]; omega
  have hBU : B ⊆ U := finIcc_subset_finIcc (by omega) (by omega)
  have hBcard : #B = s := by
    rw [card_finIcc (by omega) (by omega) h2s]; omega
  have hbij : #((familyF2 m k s).filter fun F ↦ u r ∈ F ∧ ∀ q : Fin s, q < r → u q ∉ F) =
      #((U.powersetCard (k - 2)).filter fun G ↦ ¬ Disjoint G B) := by
    refine card_bij (fun F _ ↦ F.erase (u r)) ?_ ?_ ?_
    · intro F hF
      obtain ⟨hFmem, hur, hmin⟩ := mem_filter.mp hF
      rw [familyF2_def, mem_maxCrossIntersecting] at hFmem
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨hxne, hxF⟩ := mem_erase.mp hx
        rw [mem_finIcc]
        have hxlt := x.isLt
        by_contra hnot
        have hxr : x.val < r.val := by
          have : x.val ≠ r.val := fun hv ↦ hxne (Fin.ext hv)
          omega
        exact hmin ⟨x.val, by omega⟩ (Fin.mk_lt_mk.mpr hxr) (by simpa [u] using hxF)
      · rw [card_erase_of_mem hur, hFmem.1]; omega
      · intro hdisj
        have hFB := hFmem.2 B (by rw [familyT2_def]; exact mem_insert_of_mem (mem_singleton_self _))
        apply hFB
        rw [← insert_erase hur, disjoint_insert_left]
        refine ⟨?_, hdisj⟩
        rw [mem_finIcc]; dsimp [u]; omega
    · intro F₁ hF₁ F₂ hF₂ hEq
      have h1 := (mem_filter.mp hF₁).2.1
      have h2 := (mem_filter.mp hF₂).2.1
      rw [← insert_erase h1, ← insert_erase h2, hEq]
    · intro G hG
      obtain ⟨hGp, hGB⟩ := mem_filter.mp hG
      obtain ⟨hGU, hGcard⟩ := mem_powersetCard.mp hGp
      have hurG : u r ∉ G := fun h ↦ by
        have := hGU h; rw [mem_finIcc] at this; dsimp [u] at this; omega
      refine ⟨insert (u r) G, mem_filter.mpr ⟨?_, mem_insert_self _ _, ?_⟩, erase_insert hurG⟩
      · rw [familyF2_def, mem_maxCrossIntersecting]
        refine ⟨by rw [card_insert_of_notMem hurG, hGcard]; omega, fun H hH ↦ ?_⟩
        rw [familyT2_def, mem_insert, mem_singleton] at hH
        rcases hH with rfl | rfl
        · intro hdisj
          exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _)
            (by rw [mem_finIcc]; dsimp [u]; omega)
        · exact fun hdisj ↦ hGB (disjoint_insert_left.mp hdisj).2
      · intro q hq hmem
        rcases mem_insert.mp hmem with heq | hqG
        · have hval : q.val = r.val := by
            have := congrArg Fin.val heq
            simpa [u] using this
          exact (ne_of_lt hq) (Fin.ext hval)
        · have := hGU hqG; rw [mem_finIcc] at this; dsimp [u] at this
          exact not_le_of_gt (Fin.lt_def.mp hq) (by omega)
  rw [hbij, card_filter_not_disjoint_powersetCard hBU, hUcard, hBcard]
  congr 2; omega

/-- Lemma 2.2: for `k ≥ 4`, `1 ≤ s`, `2 * s ≤ m`, `k + s ≤ m`, any `s`-uniform family `ℋ` on
`Fin m` that is minimal with transversal number `2`, and its maximal cross-intersecting
`(k - 1)`-uniform partner `ℱ = maxCrossIntersecting m (k - 1) ℋ`, we have
`#ℱ + #ℋ ≤ #(familyF2 m k s) + #(familyT2 m s)`, with equality implying that `ℋ` is isomorphic to
`familyT2 m s` and `ℱ` is isomorphic to `familyF2 m k s`. -/
theorem lem_minimal_transversal_two {m k s : ℕ} (hk : 4 ≤ k) (hs : 1 ≤ s) (h2s : 2 * s ≤ m)
    (hks : k + s ≤ m) {ℋ : Finset (Finset (Fin m))}
    (hsz : (ℋ : Set (Finset (Fin m))).Sized s)
    (hmin : ℋ.IsMinimalTransversalFamily 2) :
    #(maxCrossIntersecting m (k - 1) ℋ) + #ℋ ≤ #(familyF2 m k s) + #(familyT2 m s) ∧
      (#(maxCrossIntersecting m (k - 1) ℋ) + #ℋ = #(familyF2 m k s) + #(familyT2 m s) →
        Finset.FamilyIsomorphic ℋ (familyT2 m s) ∧
          Finset.FamilyIsomorphic (maxCrossIntersecting m (k - 1) ℋ) (familyF2 m k s)) := by
  set ℱ := maxCrossIntersecting m (k - 1) ℋ
  set z := #ℋ
  have htau2 : ℋ.transversalNum = 2 := (Finset.isMinimalTransversalFamily_iff.mp hmin).1
  have hz2 : 2 ≤ z := by
    by_contra hlt
    have hle1 : z ≤ 1 := by omega
    interval_cases hz : z
    · rw [card_eq_zero.mp hz, Finset.transversalNum_empty] at htau2
      exact absurd htau2 (by decide)
    · obtain ⟨H, rfl⟩ := card_eq_one.mp hz
      have hHcard : #H = s := hsz (mem_singleton_self H)
      obtain ⟨x, hxH⟩ := card_pos.mp (by omega : 0 < #H)
      have htr : ({H} : Finset (Finset (Fin m))).IsTransversal {x} := by
        intro E hE; rw [mem_singleton.mp hE]
        exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hxH⟩⟩
      have hle : ({H} : Finset (Finset (Fin m))).transversalNum ≤ 1 := by
        simpa using htr.transversalNum_le
      rw [htau2] at hle
      exact absurd hle (by decide)
  have hzs : z ≤ s + 1 :=
    Finset.card_le_add_one_of_isMinimalTransversalFamily_two (fun H hH ↦ (hsz hH).le) hmin
  -- Step 1: enumerate `ℋ` and choose unique missing elements `p a`
  let eH : Fin z ≃ {H : Finset (Fin m) // H ∈ ℋ} := (Fintype.equivFinOfCardEq (by simp [z])).symm
  let H : Fin z → Finset (Fin m) := fun a ↦ (eH a).1
  have hHmem : ∀ a : Fin z, H a ∈ ℋ := fun a ↦ (eH a).2
  have hHinj : Function.Injective H := fun a b hab ↦ eH.injective (Subtype.ext hab)
  have hHsurj : ∀ X ∈ ℋ, ∃ a : Fin z, H a = X := fun X hX ↦
    ⟨eH.symm ⟨X, hX⟩, congrArg Subtype.val (eH.apply_symm_apply ⟨X, hX⟩)⟩
  have hp_ex : ∀ a : Fin z, ∃ x : Fin m, x ∉ H a ∧ ∀ b : Fin z, b ≠ a → x ∈ H b := by
    intro a
    obtain ⟨x, hxa, hxb⟩ := Finset.exists_notMem_forall_mem_of_isMinimalTransversalFamily_two
      hmin (hHmem a)
    exact ⟨x, hxa, fun b hba ↦ hxb (H b) (hHmem b) (fun h ↦ hba (hHinj h))⟩
  let p : Fin z → Fin m := fun a ↦ Classical.choose (hp_ex a)
  have hp_not : ∀ a : Fin z, p a ∉ H a := fun a ↦ (Classical.choose_spec (hp_ex a)).1
  have hp_mem : ∀ a b : Fin z, b ≠ a → p a ∈ H b :=
    fun a b hba ↦ (Classical.choose_spec (hp_ex a)).2 b hba
  have hpinj : Function.Injective p := by
    intro a b hab
    by_contra hne
    exact hp_not a (hab ▸ hp_mem b a hne)
  -- Step 2: order `H 0` starting with `p 1, ..., p (z - 1)` followed by `H 0 \ I`
  let a₀ : Fin z := ⟨0, by omega⟩
  let I : Finset (Fin m) := (Finset.univ.erase a₀).image p
  have hIsub : I ⊆ H a₀ := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact hp_mem b a₀ (mem_erase.mp hb).1.symm
  have hIcard : #I = z - 1 := by
    rw [card_image_of_injective _ hpinj, card_erase_of_mem (mem_univ a₀), card_univ,
      Fintype.card_fin]
  set J : Finset (Fin m) := H a₀ \ I
  have hJcard : #J = s - (z - 1) := by
    rw [card_sdiff_of_subset hIsub, hsz (hHmem a₀), hIcard]
  let eJ : Fin (s - (z - 1)) ≃ {x : Fin m // x ∈ J} :=
    (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
  let u : Fin s → Fin m := fun r ↦
    if hr : r.val < z - 1 then p ⟨r.val + 1, by omega⟩
    else (eJ ⟨r.val - (z - 1), by omega⟩).1
  have hu_mem : ∀ r : Fin s, u r ∈ H a₀ := by
    intro r; dsimp only [u]
    split_ifs with hr
    · exact hp_mem ⟨r.val + 1, by omega⟩ a₀
        (by intro h; have := congrArg Fin.val h; dsimp [a₀] at this; omega)
    · exact (mem_sdiff.mp (eJ ⟨r.val - (z - 1), by omega⟩).2).1
  have hu_inj : Function.Injective u := by
    intro r₁ r₂ heq
    dsimp only [u] at heq
    split_ifs at heq with h1 h2
    · have := hpinj heq
      have hv := congrArg Fin.val this
      dsimp at hv
      exact Fin.ext (by omega)
    · exfalso
      have hmemI : p ⟨r₁.val + 1, by omega⟩ ∈ I := mem_image.mpr
        ⟨⟨r₁.val + 1, by omega⟩, mem_erase.mpr
          ⟨by intro h; have := congrArg Fin.val h; dsimp [a₀] at this; omega, mem_univ _⟩, rfl⟩
      exact (mem_sdiff.mp (eJ ⟨r₂.val - (z - 1), by omega⟩).2).2 (heq ▸ hmemI)
    · exfalso
      have hmemI : p ⟨r₂.val + 1, by omega⟩ ∈ I := mem_image.mpr
        ⟨⟨r₂.val + 1, by omega⟩, mem_erase.mpr
          ⟨by intro h; have := congrArg Fin.val h; dsimp [a₀] at this; omega, mem_univ _⟩, rfl⟩
      exact (mem_sdiff.mp (eJ ⟨r₁.val - (z - 1), by omega⟩).2).2 (heq.symm ▸ hmemI)
    · have := eJ.injective (Subtype.ext heq)
      have hv := congrArg Fin.val this
      dsimp at hv
      exact Fin.ext (by omega)
  have hu_surj : ∀ x ∈ H a₀, ∃ r : Fin s, u r = x := by
    intro x hx
    by_cases hxI : x ∈ I
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hxI
      have hb0 : 0 < b.val := by
        have hne := (mem_erase.mp hb).1
        by_contra hle; exact hne (Fin.ext (by dsimp [a₀]; omega))
      refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
      dsimp only [u]; rw [dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · have hxJ : x ∈ J := mem_sdiff.mpr ⟨hx, hxI⟩
      let idx := eJ.symm ⟨x, hxJ⟩
      refine ⟨⟨z - 1 + idx.val, by omega⟩, ?_⟩
      dsimp only [u]; rw [dite_eq_right (by omega)]
      have hsub : z - 1 + idx.val - (z - 1) = idx.val := by omega
      have hidx : (⟨z - 1 + idx.val - (z - 1), by omega⟩ : Fin (s - (z - 1))) = idx :=
        Fin.ext hsub
      rw [hidx]; exact congrArg Subtype.val (eJ.apply_symm_apply ⟨x, hxJ⟩)
  -- Step 3: partition `ℱ` by minimum hit in `u` and bound each slice (`eqfz3`)
  have hℱ_hit : ∀ F ∈ ℱ, ∃ r : Fin s, u r ∈ F := by
    intro F hF
    have h0 := (mem_maxCrossIntersecting.mp hF).2 (H a₀) (hHmem a₀)
    obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp h0
    obtain ⟨hxF, hxH⟩ := mem_inter.mp hx
    obtain ⟨r, rfl⟩ := hu_surj x hxH
    exact ⟨r, hxF⟩
  have hℱ_le : #ℱ ≤ lem2Bound m k s z := by
    rw [card_eq_sum_min_hit hℱ_hit, lem2Bound, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    set Pref : Finset (Fin m) := (Finset.univ.filter (· ≤ r)).image u
    set U : Finset (Fin m) := Finset.univ \ Pref
    have hPref_card : #Pref = r.val + 1 := by
      rw [card_image_of_injective _ hu_inj]
      have hfilt : (Finset.univ.filter fun q : Fin s ↦ q ≤ r) = Finset.Iic r := by
        ext q; simp
      rw [hfilt, Fin.card_Iic]
    have hUcard : #U = m - 1 - r.val := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hPref_card]; omega
    -- Choose a set `H b` missing `u r`
    have hb_ex : ∃ b : Fin z, u r ∉ H b ∧
        ∀ hr : r.val < z - 1, b = ⟨r.val + 1, by omega⟩ := by
      by_cases hr : r.val < z - 1
      · refine ⟨⟨r.val + 1, by omega⟩, ?_, fun _ ↦ rfl⟩
        dsimp only [u]; rw [dite_eq_left hr]; exact hp_not _
      · have hnot_tr : ¬ ℋ.IsTransversal {u r} := by
          intro htr
          have hle : ℋ.transversalNum ≤ 1 := by simpa using htr.transversalNum_le
          rw [htau2] at hle; exact absurd hle (by decide)
        rw [Finset.isTransversal_iff] at hnot_tr
        push Not at hnot_tr
        obtain ⟨X, hX, hXdisj⟩ := hnot_tr
        obtain ⟨b, rfl⟩ := hHsurj X hX
        refine ⟨b, ?_, fun h ↦ absurd h hr⟩
        intro hurB
        exact absurd (⟨u r, mem_inter.mpr ⟨mem_singleton_self _, hurB⟩⟩ :
          ({u r} ∩ H b).Nonempty) (by simp [hXdisj])
    obtain ⟨b, hurB, hb_eq⟩ := hb_ex
    set T : Finset (Fin m) := H b \ Pref
    have hTU : T ⊆ U := fun x hx ↦
      mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    have hslice_le : #(ℱ.filter fun F ↦ u r ∈ F ∧ ∀ q : Fin s, q < r → u q ∉ F) ≤
        (#U).choose (k - 2) - (#U - #T).choose (k - 2) := by
      rw [← card_filter_not_disjoint_powersetCard hTU (k - 2)]
      refine card_le_card_of_injOn (fun F ↦ F.erase (u r)) ?_ ?_
      · intro F hF
        obtain ⟨hFmem, hurF, hminF⟩ := mem_filter.mp (mem_coe.mp hF)
        obtain ⟨hFcard, hFhit⟩ := mem_maxCrossIntersecting.mp hFmem
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩)
        · intro x hx
          obtain ⟨hxne, hxF⟩ := mem_erase.mp hx
          refine mem_sdiff.mpr ⟨mem_univ x, fun hxP ↦ ?_⟩
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hxP
          have hqle : q ≤ r := (mem_filter.mp hq).2
          rcases eq_or_lt_of_le hqle with rfl | hqlt
          · exact hxne rfl
          · exact hminF q hqlt hxF
        · rw [card_erase_of_mem hurF, hFcard]; omega
        · intro hdisj
          obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp (hFhit (H b) (hHmem b))
          obtain ⟨hxF, hxB⟩ := mem_inter.mp hx
          have hxne : x ≠ u r := fun h ↦ hurB (h ▸ hxB)
          have hxnotP : x ∉ Pref := by
            intro hxP
            obtain ⟨q, hq, rfl⟩ := mem_image.mp hxP
            have hqle : q ≤ r := (mem_filter.mp hq).2
            rcases eq_or_lt_of_le hqle with rfl | hqlt
            · exact hxne rfl
            · exact hminF q hqlt hxF
          exact Finset.disjoint_left.mp hdisj (mem_erase.mpr ⟨hxne, hxF⟩)
            (mem_sdiff.mpr ⟨hxB, hxnotP⟩)
      · intro F₁ hF₁ F₂ hF₂ hEq
        have h1 := (mem_filter.mp (mem_coe.mp hF₁)).2.1
        have h2 := (mem_filter.mp (mem_coe.mp hF₂)).2.1
        dsimp only at hEq
        rw [← insert_erase h1, ← insert_erase h2, hEq]
    refine hslice_le.trans ?_
    rw [hUcard]
    refine Nat.sub_le_sub_left (Nat.choose_le_choose (k - 2) ?_) _
    have hTcard_eq : #T = s - #(H b ∩ Pref) := by
      rw [card_sdiff, inter_comm, hsz (hHmem b)]
    split_ifs with hr
    · have hbval : b = ⟨r.val + 1, by omega⟩ := hb_eq hr
      have hsub_inter : (Finset.univ.filter fun q : Fin s ↦ q < r).image u ⊆ H b ∩ Pref := by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
        have hqlt : q < r := (mem_filter.mp hq).2
        have hq' : q.val < z - 1 := by omega
        refine mem_inter.mpr ⟨?_, mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ q, hqlt.le⟩, rfl⟩⟩
        dsimp only [u]; rw [dite_eq_left hq']
        apply hp_mem _ b
        rw [hbval]; intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        exact ne_of_lt (Fin.lt_def.mp hqlt) (by omega)
      have hcard_lt : #((Finset.univ.filter fun q : Fin s ↦ q < r).image u) = r.val := by
        rw [card_image_of_injective _ hu_inj]
        have hfilt : (Finset.univ.filter fun q : Fin s ↦ q < r) = Finset.Iio r := by
          ext q; simp
        rw [hfilt, Fin.card_Iio]
      have hle_inter : r.val ≤ #(H b ∩ Pref) := hcard_lt ▸ card_le_card hsub_inter
      omega
    · have hbne : b ≠ a₀ := fun h ↦ hurB (h ▸ hu_mem r)
      have hsub_inter : I.erase (p b) ⊆ H b ∩ Pref := by
        intro x hx
        obtain ⟨hne, hxI⟩ := mem_erase.mp hx
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hxI
        have hcb : c ≠ b := fun h ↦ hne (congrArg p h)
        have hc0 : 0 < c.val := by
          have hcne := (mem_erase.mp hc).1
          by_contra hle; exact hcne (Fin.ext (by dsimp [a₀]; omega))
        refine mem_inter.mpr ⟨hp_mem c b hcb.symm, ?_⟩
        refine mem_image.mpr ⟨⟨c.val - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · exact Fin.le_def.mpr (by dsimp; omega)
        · dsimp only [u]; rw [dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
      have hpbI : p b ∈ I := mem_image.mpr ⟨b, mem_erase.mpr ⟨hbne, mem_univ b⟩, rfl⟩
      have hle_inter : z - 2 ≤ #(H b ∩ Pref) := by
        have := card_le_card hsub_inter
        rw [card_erase_of_mem hpbI, hIcard] at this
        omega
      omega
  -- Step 4: combine `hℱ_le` with monotonicity of `lem2Bound`
  have hmon := lem2Bound_add_le hk hs hks hz2 hzs
  have hF2 : #(familyF2 m k s) = lem2Bound m k s 2 := by
    rw [lem2Bound_two, card_familyF2 hs h2s (by omega)]
  have hT2 : #(familyT2 m s) = 2 := card_familyT2 hs h2s
  refine ⟨by omega, fun hEq ↦ ?_⟩
  have hz_eq : #ℋ = 2 := by
    by_contra hne
    have hlt := hmon.2 (by omega : 3 ≤ z)
    omega
  -- Step 5: uniqueness when `#ℋ = 2`
  obtain ⟨H₁, H₂, hHne, hℋ_eq⟩ := card_eq_two.mp hz_eq
  have hH₁card : #H₁ = s := hsz (by rw [hℋ_eq]; exact mem_insert_self _ _)
  have hH₂card : #H₂ = s := hsz (by rw [hℋ_eq]; exact mem_insert_of_mem (mem_singleton_self _))
  have hHdisj : Disjoint H₁ H₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have htr : ℋ.IsTransversal {x} := by
      intro E hE
      rw [hℋ_eq, mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hx1⟩⟩
      · exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hx2⟩⟩
    have hle : ℋ.transversalNum ≤ 1 := by simpa using htr.transversalNum_le
    rw [htau2] at hle
    exact absurd hle (by decide)
  have hAcard : #(finIcc m 1 s) = s := by
    rw [card_finIcc (by omega) (by omega) (by omega)]; omega
  have hBcard : #(finIcc m (s + 1) (2 * s)) = s := by
    rw [card_finIcc (by omega) (by omega) h2s]; omega
  obtain ⟨e, he1, he2⟩ := exists_equiv_pair_disjoint hH₁card hH₂card hHdisj
    hAcard hBcard (disjoint_finIcc_of_lt (by omega))
  have hmapH : ℋ.map e.finsetCongr.toEmbedding = familyT2 m s := by
    rw [hℋ_eq, familyT2_def]
    ext X
    simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨Y, rfl | rfl, rfl⟩
      · exact Or.inl he1
      · exact Or.inr he2
    · rintro (rfl | rfl)
      · exact ⟨H₁, Or.inl rfl, he1⟩
      · exact ⟨H₂, Or.inr rfl, he2⟩
  refine ⟨Finset.familyIsomorphic_iff.mpr ⟨e, hmapH⟩,
    Finset.familyIsomorphic_iff.mpr ⟨e, ?_⟩⟩
  rw [← maxCrossIntersecting_map_equiv e ℋ, hmapH, familyF2_def]

/-! ### Bridge between `IsMinimalCommonInter` and `IsMinimalTransversalFamily 2` -/

/-- Removing the common intersection `C = commonInter n ℳ` is injective on `ℳ`. -/
lemma card_image_sdiff_commonInter {n : ℕ} (ℳ : Finset (Finset (Fin n))) :
    #(ℳ.image (· \ commonInter n ℳ)) = #ℳ := by
  refine card_image_of_injOn fun M₁ hM₁ M₂ hM₂ hEq ↦ ?_
  have h1 := commonInter_subset_of_mem (mem_coe.mp hM₁)
  have h2 := commonInter_subset_of_mem (mem_coe.mp hM₂)
  rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, hEq]

/-- Removing `commonInter n ℳ` from a `k`-uniform family yields a `(k - t)`-uniform family. -/
lemma sized_image_sdiff_commonInter {n k : ℕ} {ℳ : Finset (Finset (Fin n))}
    (hsz : (ℳ : Set (Finset (Fin n))).Sized k) :
    ((ℳ.image (· \ commonInter n ℳ)) : Set (Finset (Fin n))).Sized (k - #(commonInter n ℳ)) := by
  intro A hA
  obtain ⟨M, hM, rfl⟩ := mem_image.mp (mem_coe.mp hA)
  rw [card_sdiff_of_subset (commonInter_subset_of_mem hM), hsz hM]

/-- If `k ≤ n` and `#(commonInter n ℳ) < k`, then `ℳ` is nonempty. -/
lemma nonempty_of_card_commonInter_lt {n k : ℕ} (hkn : k ≤ n) {ℳ : Finset (Finset (Fin n))}
    (ht : #(commonInter n ℳ) < k) :
    ℳ.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h, commonInter_empty, card_univ, Fintype.card_fin] at ht
  omega

/-- Unique-missing-element property (paper equation `eqil`): for each `M ∈ ℳ` in a family
minimal w.r.t. common intersection, there is `j : Fin n` with `j ∉ M` and `j ∈ M'` for all
`M' ∈ ℳ \ {M}`. -/
lemma exists_unique_missing_of_isMinimalCommonInter {n : ℕ} {ℳ : Finset (Finset (Fin n))}
    (hmin : IsMinimalCommonInter n ℳ) {M : Finset (Fin n)} (hM : M ∈ ℳ) :
    ∃ j : Fin n, j ∉ M ∧ ∀ M' ∈ ℳ, M' ≠ M → j ∈ M' := by
  have hlt := (isMinimalCommonInter_iff.mp hmin) M hM
  have hsub : commonInter n ℳ ⊆ commonInter n (ℳ.erase M) := commonInter_anti (erase_subset M ℳ)
  have hne : (commonInter n (ℳ.erase M) \ commonInter n ℳ).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub]; omega
  obtain ⟨j, hj⟩ := hne
  obtain ⟨hj_er, hj_ci⟩ := mem_sdiff.mp hj
  have hall : ∀ M' ∈ ℳ, M' ≠ M → j ∈ M' := fun M' hM' hne' ↦
    mem_commonInter.mp hj_er M' (mem_erase.mpr ⟨hne', hM'⟩)
  refine ⟨j, fun hjM ↦ hj_ci (mem_commonInter.mpr fun M' hM' ↦ ?_), hall⟩
  by_cases hEq : M' = M
  · exact hEq ▸ hjM
  · exact hall M' hM' hEq

/-- Removing the common intersection from a nonempty `k`-uniform family `ℳ` that is minimal w.r.t.
common intersection with `#(commonInter n ℳ) < k` produces a minimal `2`-transversal family. -/
lemma isMinimalTransversalFamily_two_sdiff_commonInter {n k : ℕ} {ℳ : Finset (Finset (Fin n))}
    (hℳ : ℳ.Nonempty) (hsz : (ℳ : Set (Finset (Fin n))).Sized k)
    (hmin : IsMinimalCommonInter n ℳ) (ht : #(commonInter n ℳ) < k) :
    (ℳ.image (· \ commonInter n ℳ)).IsMinimalTransversalFamily 2 := by
  set C := commonInter n ℳ
  set ℳ' := ℳ.image (· \ C)
  have hsz' : (ℳ' : Set (Finset (Fin n))).Sized (k - #C) := sized_image_sdiff_commonInter hsz
  have h0 : ∅ ∉ ℳ' := by
    intro h0mem
    have := hsz' h0mem
    rw [card_empty] at this
    omega
  rw [Finset.isMinimalTransversalFamily_iff]
  refine ⟨le_antisymm ?_ ?_, fun 𝒩 h𝒩 ↦ ?_⟩
  · obtain ⟨M₀, hM₀⟩ := hℳ
    obtain ⟨x, hxM₀, hxall⟩ := exists_unique_missing_of_isMinimalCommonInter hmin hM₀
    have hxC : x ∉ C := fun h ↦ hxM₀ (mem_commonInter.mp h M₀ hM₀)
    have hM₀ne : (M₀ \ C).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (commonInter_subset_of_mem hM₀), hsz hM₀]
      exact Nat.sub_pos_of_lt ht
    obtain ⟨y, hy⟩ := hM₀ne
    have htr : ℳ'.IsTransversal {x, y} := by
      intro A hA
      obtain ⟨M, hM, rfl⟩ := mem_image.mp hA
      by_cases hEq : M = M₀
      · subst hEq
        exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self y), hy⟩⟩
      · exact ⟨x, mem_inter.mpr ⟨mem_insert_self x {y}, mem_sdiff.mpr ⟨hxall M hM hEq, hxC⟩⟩⟩
    exact htr.transversalNum_le.trans (by exact_mod_cast card_le_two)
  · by_contra hlt
    have hle1 : ℳ'.transversalNum ≤ 1 := by
      have hlt2 : ℳ'.transversalNum < 2 := not_le.mp hlt
      simpa using hlt2
    have hne' : ℳ'.Nonempty := hℳ.image _
    have hge1 : 1 ≤ ℳ'.transversalNum := by
      rw [Finset.le_transversalNum_iff]
      intro T hT
      obtain ⟨A, hA⟩ := hne'
      obtain ⟨z, hz⟩ := hT A hA
      have : 1 ≤ #T := card_pos.mpr ⟨z, (mem_inter.mp hz).1⟩
      exact_mod_cast this
    have h1 : ℳ'.transversalNum = 1 := le_antisymm hle1 hge1
    obtain ⟨z, hz⟩ := (Finset.transversalNum_eq_one_iff hne' h0).mp h1
    have hzC : z ∈ C := mem_commonInter.mpr fun M hM ↦
      (mem_sdiff.mp (hz (mem_coe.mpr (mem_image_of_mem _ hM)))).1
    obtain ⟨M₀, hM₀⟩ := hℳ
    exact (mem_sdiff.mp (hz (mem_coe.mpr (mem_image_of_mem _ hM₀)))).2 hzC
  · obtain ⟨A₀, hA₀mem, hA₀not⟩ := exists_of_ssubset h𝒩
    obtain ⟨M₀, hM₀, rfl⟩ := mem_image.mp hA₀mem
    obtain ⟨x, hxM₀, hxall⟩ := exists_unique_missing_of_isMinimalCommonInter hmin hM₀
    have hxC : x ∉ C := fun h ↦ hxM₀ (mem_commonInter.mp h M₀ hM₀)
    have htr : 𝒩.IsTransversal {x} := by
      intro A hA
      obtain ⟨M, hM, rfl⟩ := mem_image.mp (h𝒩.1 hA)
      have hne : M ≠ M₀ := fun hEq ↦ hA₀not (hEq ▸ hA)
      exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, mem_sdiff.mpr ⟨hxall M hM hne, hxC⟩⟩⟩
    exact lt_of_le_of_lt htr.transversalNum_le (by simp)

/-- Any `k`-uniform family `ℳ` that is minimal w.r.t. common intersection with
`t = #(commonInter n ℳ) < k` satisfies `#ℳ ≤ k - t + 1`. -/
lemma card_le_sub_add_one_of_isMinimalCommonInter {n k : ℕ} {ℳ : Finset (Finset (Fin n))}
    (hsz : (ℳ : Set (Finset (Fin n))).Sized k)
    (hmin : IsMinimalCommonInter n ℳ) (ht : #(commonInter n ℳ) < k) :
    #ℳ ≤ k - #(commonInter n ℳ) + 1 := by
  rcases ℳ.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [← card_image_sdiff_commonInter ℳ]
    exact Finset.card_le_add_one_of_isMinimalTransversalFamily_two
      (fun A hA ↦ (sized_image_sdiff_commonInter hsz hA).le)
      (isMinimalTransversalFamily_two_sdiff_commonInter hne hsz hmin ht)

end

end Papers.arxiv_2412_07974
