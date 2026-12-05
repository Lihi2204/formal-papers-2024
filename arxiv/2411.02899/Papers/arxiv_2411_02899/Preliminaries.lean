module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, "Codes with restricted
   overlaps: expandability, constructions, and bounds", arXiv:2411.02899 (v1),
   https://arxiv.org/abs/2411.02899, DOI: https://doi.org/10.1007/s12190-025-02441-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02899.Defs

/-!
# Partition Families, Construction 1, and Iterative Decompositions

This module formalizes Construction 1 (`fimmelCode`), Propositions 1 and 2, iterative word
decompositions $(p_m(w))_{m \ge 0}$, and Example 1 from Section 2 of Lidija Stanovnik,
*"Codes with restricted overlaps: expandability, constructions, and bounds"* (`arXiv:2411.02899v1`),
building on the core definitions in `Papers.arxiv-2411.02899.Defs` under standard Lean axioms.

## Main declarations

- `LRFamily.lrExtendedSet`, `LRFamily.not_isProperPrefix_and_isProperSuffix_lrExtendedSet`,
  `proposition_z`: structural overlap exclusion on the extended word set of `F : LRFamily α k`
  (Proposition 1).
- `fimmelCode`, `isNonOverlappingCode_fimmelCode`, `proposition_unique_index`,
  `LRFamily.unique_split`: Construction 1 and unique-index decomposition (Proposition 2).
- `initDecomp`, `decompStep`, `decompIter`, `pSeq`, `terminalDecomp`,
  `LRFamily.terminalDecomp_of_mem_L`, `LRFamily.terminalDecomp_of_mem_R`: iterative word
  decompositions $(p_m(w))_{m \ge 0}$ and block preservation.
- `exampleLRFamily`, `pSeq_exampleLRFamily_zero`, `decompIter_exampleLRFamily_one`,
  `pSeq_exampleLRFamily_one`, `pSeq_exampleLRFamily_one_ne_printed`,
  `decompStep_decompIter_exampleLRFamily_one`: Example 1 and explicit correction of the misprint
  in `arXiv:2411.02899v1`.

## Source correspondence

- Section 2 (lines 98--131): `LRFamily.lrExtendedSet`, `proposition_z`,
  `fimmelCode`, `isNonOverlappingCode_fimmelCode`,
  `proposition_unique_index`, `initDecomp`, `decompStep`,
  `decompIter`, `pSeq`, `terminalDecomp`, `exampleLRFamily`.

## Formalization Notes

In Example 1 (Section 2, line 129 of `arXiv:2411.02899v1`), replacing the two $\mathrm{lr}$ pairs
in $p_0(02122) = \mathrm{lrlrr}$ corresponding to $02 \in L_2$ and $12 \in R_2$ with $\mathrm{l}$
and $\mathrm{r}$ yields the three-block decomposition $(02)(12)(2)$ with tag sequence
$p_1(02122) = \mathrm{lrr}$ (`[false, true, true]`), misprinted as $\mathrm{lrrr}$ in the source
(`pSeq_exampleLRFamily_one_ne_printed`).
-/

public section

namespace Papers.arxiv_2411_02899

/-! ### 1. Extended word set, Proposition 1, Construction 1, and Proposition 2 -/

section LRFamilyStructure
variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The general level-`k` extended word set associated with `F : LRFamily α k`, consisting of all
words in `F.L i ∪ F.R i` (`1 ≤ i ≤ k`) and all concatenations `F.L i ++ F.R j` (`1 ≤ i, j ≤ k`). -/
def LRFamily.lrExtendedSet (F : LRFamily α k) : Finset (List α) :=
  (Finset.Icc 1 k).biUnion (fun i ↦ F.L i ∪ F.R i) ∪
    ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).biUnion (fun p ↦ wordSetMul (F.L p.1) (F.R p.2)))
lemma LRFamily.mem_lrExtendedSet_of_mem_L (F : LRFamily α k) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) {w : List α} (hw : w ∈ F.L i) : w ∈ F.lrExtendedSet :=
  Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, Finset.mem_union_left _ hw⟩)
lemma LRFamily.mem_lrExtendedSet_of_mem_R (F : LRFamily α k) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) {w : List α} (hw : w ∈ F.R i) : w ∈ F.lrExtendedSet :=
  Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, Finset.mem_union_right _ hw⟩)

lemma LRFamily.mem_lrExtendedSet_of_mem_wordSetMul (F : LRFamily α k) {i j : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k)
    {w : List α} (hw : w ∈ wordSetMul (F.L i) (F.R j)) : w ∈ F.lrExtendedSet :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨(i, j),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩⟩, hw⟩)

/-- Every word `w ∈ F.lrExtendedSet` of length at least `2` decomposes as `w = l ++ r` with
`l ∈ F.L i` (`1 ≤ i ≤ k`) and `r ∈ F.R j` (`1 ≤ j ≤ k`). -/
lemma LRFamily.exists_decomp_of_mem_lrExtendedSet (F : LRFamily α k) {w : List α}
    (hw : w ∈ F.lrExtendedSet) (hlen : 2 ≤ w.length) :
    ∃ i ∈ Finset.Icc 1 k, ∃ j ∈ Finset.Icc 1 k,
      ∃ l ∈ F.L i, ∃ r ∈ F.R j, l ++ r = w := by
  rcases Finset.mem_union.mp hw with h₁ | h₂
  · rcases Finset.mem_biUnion.mp h₁ with ⟨i, hi, hw_i⟩; rw [Finset.mem_Icc] at hi
    have hlen_i : w.length = i := F.length_of_mem_union hi.1 hi.2 hw_i
    rw [F.union_succ i (by omega) hi.2, Finset.mem_biUnion] at hw_i
    rcases hw_i with ⟨j, hj, hw_mul⟩; rw [Finset.mem_Icc] at hj
    rcases mem_wordSetMul.mp hw_mul with ⟨l, hl, r, hr, rfl⟩
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩,
      i - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, l, hl, r, hr, rfl⟩
  · rcases Finset.mem_biUnion.mp h₂ with ⟨⟨i, j⟩, hij, hw_mul⟩; rw [Finset.mem_product] at hij
    rcases mem_wordSetMul.mp hw_mul with ⟨l, hl, r, hr, rfl⟩
    exact ⟨i, hij.1, j, hij.2, l, hl, r, hr, rfl⟩

private def IsAdmissiblePrefix (F : LRFamily α k) (y u : List α) : Prop :=
  (u ∈ F.lrExtendedSet ∧ y <+: u ∧ y ≠ u) ∨ (∃ i ∈ Finset.Icc 1 k, u ∈ F.L i ∧ y <+: u)
private def IsAdmissibleSuffix (F : LRFamily α k) (y v : List α) : Prop :=
  (v ∈ F.lrExtendedSet ∧ y <:+ v ∧ y ≠ v) ∨ (∃ j ∈ Finset.Icc 1 k, v ∈ F.R j ∧ y <:+ v)

private lemma IsAdmissiblePrefix.mem_lrExtendedSet {F : LRFamily α k} {y u : List α}
    (h : IsAdmissiblePrefix F y u) : u ∈ F.lrExtendedSet := by
  rcases h with ⟨hu, _, _⟩ | ⟨i, hi, hu, _⟩; · exact hu
  rw [Finset.mem_Icc] at hi; exact F.mem_lrExtendedSet_of_mem_L hi.1 hi.2 hu
private lemma IsAdmissiblePrefix.isPrefix {F : LRFamily α k} {y u : List α}
    (h : IsAdmissiblePrefix F y u) : y <+: u := by
  rcases h with ⟨_, hpre, _⟩ | ⟨_, _, _, hpre⟩ <;> exact hpre
private lemma IsAdmissibleSuffix.mem_lrExtendedSet {F : LRFamily α k} {y v : List α}
    (h : IsAdmissibleSuffix F y v) : v ∈ F.lrExtendedSet := by
  rcases h with ⟨hv, _, _⟩ | ⟨j, hj, hv, _⟩; · exact hv
  rw [Finset.mem_Icc] at hj; exact F.mem_lrExtendedSet_of_mem_R hj.1 hj.2 hv
private lemma IsAdmissibleSuffix.isSuffix {F : LRFamily α k} {y v : List α}
    (h : IsAdmissibleSuffix F y v) : y <:+ v := by
  rcases h with ⟨_, hsuf, _⟩ | ⟨_, _, _, hsuf⟩ <;> exact hsuf

/-- Core joint-induction theorem for `F : LRFamily α k`: no nonempty word `y` can be simultaneously
an admissible prefix of `u` and an admissible suffix of `v`. -/
private theorem not_isAdmissiblePrefix_and_isAdmissibleSuffix (F : LRFamily α k) :
    ∀ n, ∀ u v y : List α, u.length + v.length = n → y ≠ [] →
      IsAdmissiblePrefix F y u → IsAdmissibleSuffix F y v → False := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v y hsum hy hpre_u hsuf_v
    have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy
    have hu_ext := hpre_u.mem_lrExtendedSet; have hv_ext := hsuf_v.mem_lrExtendedSet
    have hpre := hpre_u.isPrefix; have hsuf := hsuf_v.isSuffix
    by_cases hyu : y = u
    · by_cases hyv : y = v
      · rcases hpre_u with ⟨_, _, hne⟩ | ⟨i, hi, huL, _⟩; · exact hne hyu
        rcases hsuf_v with ⟨_, _, hne⟩ | ⟨j, hj, hvR, _⟩; · exact hne hyv
        rw [Finset.mem_Icc] at hi hj; subst hyu
        have hij : i = j :=
          (F.length_of_mem_L hi.1 hi.2 huL).symm.trans (F.length_of_mem_R hj.1 hj.2 (hyv ▸ hvR))
        subst hij; exact Finset.disjoint_left.mp (F.disjoint_L_R i hi.1 hi.2) huL (hyv ▸ hvR)
      · have hlt_v : y.length < v.length :=
          lt_of_le_of_ne hsuf.length_le (fun hlen ↦ hyv (hsuf.eq_of_length hlen))
        obtain ⟨i_v, hi_v, j_v, hj_v, l_v, hl_v, r_v, hr_v, hv_eq⟩ :=
          F.exists_decomp_of_mem_lrExtendedSet hv_ext (by omega)
        rw [Finset.mem_Icc] at hi_v hj_v
        have hl_v_len := F.length_of_mem_L hi_v.1 hi_v.2 hl_v
        have hr_v_len := F.length_of_mem_R hj_v.1 hj_v.2 hr_v
        by_cases hle : y.length ≤ r_v.length
        · have hsuf_r : y <:+ r_v := by
            rcases hsuf with ⟨s, hs⟩
            have hdrop : (l_v ++ r_v).drop ((l_v ++ r_v).length - y.length) = y := by
              rw [hv_eq, ← hs, List.length_append, Nat.add_sub_cancel_right, List.drop_left]
            have hsub : (l_v ++ r_v).length - y.length = l_v.length + (r_v.length - y.length) := by
              rw [List.length_append]; omega
            rw [hsub, ← List.drop_drop, List.drop_left] at hdrop; rw [← hdrop]
            exact List.drop_suffix _ _
          exact ih (u.length + r_v.length) (by rw [← hsum, ← hv_eq, List.length_append]; omega)
            u r_v y rfl hy hpre_u (Or.inr ⟨j_v, Finset.mem_Icc.mpr hj_v, hr_v, hsuf_r⟩)
        · push Not at hle; let z := y.take (y.length - r_v.length)
          have hz_len : z.length = y.length - r_v.length := List.length_take_of_le (by omega)
          have hz_ne : z ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hy_eq : z ++ r_v = y := by
            have hdrop_y : y.drop (y.length - r_v.length) = r_v := by
              rcases hsuf with ⟨s, hs⟩
              have h1 : (s ++ y).drop (s.length + (y.length - r_v.length)) =
                  y.drop (y.length - r_v.length) := by rw [← List.drop_drop, List.drop_left]
              have hlen_eq : s.length + (y.length - r_v.length) = l_v.length := by
                have := congrArg List.length (hs.trans hv_eq.symm)
                rw [List.length_append, List.length_append] at this; omega
              rw [← h1, hlen_eq, hs, ← hv_eq, List.drop_left]
            simpa only [z, hdrop_y] using List.take_append_drop (y.length - r_v.length) y
          have hz_suf : z <:+ l_v := by
            rcases hsuf with ⟨s, hs⟩
            exact ⟨s, List.append_cancel_right (by rw [List.append_assoc, hy_eq, hs, hv_eq])⟩
          have hz_ne_lv : z ≠ l_v := by
            intro h; have := congrArg List.length h
            have : v.length = l_v.length + r_v.length := by rw [← hv_eq, List.length_append]
            omega
          have hz_pre_u : z <+: u := (List.prefix_append z r_v).trans (hy_eq.symm ▸ hpre)
          have hz_ne_u : z ≠ u := by
            intro h; have := congrArg List.length h; have := hpre.length_le; omega
          exact ih (u.length + l_v.length) (by rw [← hsum, ← hv_eq, List.length_append]; omega)
            u l_v z rfl hz_ne (Or.inl ⟨hu_ext, hz_pre_u, hz_ne_u⟩)
            (Or.inl ⟨F.mem_lrExtendedSet_of_mem_L hi_v.1 hi_v.2 hl_v, hz_suf, hz_ne_lv⟩)
    · have hlt_u : y.length < u.length :=
        lt_of_le_of_ne hpre.length_le (fun hlen ↦ hyu (hpre.eq_of_length hlen))
      obtain ⟨i_u, hi_u, j_u, hj_u, l_u, hl_u, r_u, hr_u, hu_eq⟩ :=
        F.exists_decomp_of_mem_lrExtendedSet hu_ext (by omega)
      rw [Finset.mem_Icc] at hi_u hj_u
      have hl_u_len := F.length_of_mem_L hi_u.1 hi_u.2 hl_u
      have hr_u_len := F.length_of_mem_R hj_u.1 hj_u.2 hr_u
      by_cases hle : y.length ≤ l_u.length
      · have hpre_l : y <+: l_u := by
          have htake : (l_u ++ r_u).take y.length = y := by
            rw [hu_eq]; rcases hpre with ⟨t, rfl⟩; exact List.take_left
          rw [List.take_append_of_le_length hle] at htake; rw [← htake]; exact List.take_prefix _ _
        exact ih (l_u.length + v.length) (by rw [← hsum, ← hu_eq, List.length_append]; omega)
          l_u v y rfl hy (Or.inr ⟨i_u, Finset.mem_Icc.mpr hi_u, hl_u, hpre_l⟩) hsuf_v
      · push Not at hle; let z := y.drop l_u.length
        have hz_len : z.length = y.length - l_u.length := List.length_drop
        have hz_ne : z ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hy_eq : l_u ++ z = y := by
          have htake_y : y.take l_u.length = l_u := by
            have h1 : u.take l_u.length = l_u := by rw [← hu_eq, List.take_left]
            rcases hpre with ⟨t, rfl⟩
            rw [List.take_append_of_le_length (by omega)] at h1; exact h1
          simpa only [z, htake_y] using List.take_append_drop l_u.length y
        have hz_pre : z <+: r_u := by
          rcases hpre with ⟨t, ht⟩
          exact ⟨t, List.append_cancel_left (by rw [← List.append_assoc, hy_eq, ht, hu_eq])⟩
        have hz_ne_ru : z ≠ r_u := by
          intro h; have := congrArg List.length h
          have : u.length = l_u.length + r_u.length := by rw [← hu_eq, List.length_append]
          omega
        have hz_suf_v : z <:+ v := (List.suffix_append l_u z).trans (hy_eq.symm ▸ hsuf)
        have hz_ne_v : z ≠ v := by
          intro h; have := congrArg List.length h; have := hsuf.length_le; omega
        exact ih (r_u.length + v.length) (by rw [← hsum, ← hu_eq, List.length_append]; omega)
          r_u v z rfl hz_ne
          (Or.inl ⟨F.mem_lrExtendedSet_of_mem_R hj_u.1 hj_u.2 hr_u, hz_pre, hz_ne_ru⟩)
          (Or.inl ⟨hv_ext, hz_suf_v, hz_ne_v⟩)

/-- No nonempty proper prefix of any word `u ∈ F.lrExtendedSet` occurs as a nonempty proper suffix
of any word `v ∈ F.lrExtendedSet`. -/
theorem LRFamily.not_isProperPrefix_and_isProperSuffix_lrExtendedSet (F : LRFamily α k)
    {u v y : List α} (hu : u ∈ F.lrExtendedSet) (hv : v ∈ F.lrExtendedSet)
    (hy : y ≠ []) (hpre : y <+: u) (hne_u : y ≠ u) (hsuf : y <:+ v) (hne_v : y ≠ v) : False :=
  not_isAdmissiblePrefix_and_isAdmissibleSuffix F (u.length + v.length) u v y rfl hy
    (Or.inl ⟨hu, hpre, hne_u⟩) (Or.inl ⟨hv, hsuf, hne_v⟩)

/-- No word `x ∈ F.L i` (`1 ≤ i ≤ k`) occurs as a proper suffix of any word
`v ∈ F.lrExtendedSet`. -/
theorem LRFamily.not_mem_L_isProperSuffix_lrExtendedSet (F : LRFamily α k) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) {x v : List α} (hx : x ∈ F.L i)
    (hv : v ∈ F.lrExtendedSet) (hsuf : x <:+ v) (hne : x ≠ v) : False :=
  not_isAdmissiblePrefix_and_isAdmissibleSuffix F (x.length + v.length) x v x rfl
    (List.ne_nil_of_length_pos (by have := F.length_of_mem_L hi₁ hi₂ hx; omega))
    (Or.inr ⟨i, Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, hx, List.prefix_rfl⟩) (Or.inl ⟨hv, hsuf, hne⟩)

/-- No word `x ∈ F.R j` (`1 ≤ j ≤ k`) occurs as a proper prefix of any word
`u ∈ F.lrExtendedSet`. -/
theorem LRFamily.not_mem_R_isProperPrefix_lrExtendedSet (F : LRFamily α k) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) {x u : List α} (hx : x ∈ F.R j)
    (hu : u ∈ F.lrExtendedSet) (hpre : x <+: u) (hne : x ≠ u) : False :=
  not_isAdmissiblePrefix_and_isAdmissibleSuffix F (u.length + x.length) u x x rfl
    (List.ne_nil_of_length_pos (by have := F.length_of_mem_R hj₁ hj₂ hx; omega))
    (Or.inl ⟨hu, hpre, hne⟩) (Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩, hx, List.suffix_rfl⟩)

/-- No word `x ∈ F.L i` (`1 ≤ i ≤ k`) is a prefix of any word `v ∈ F.R j` (`1 ≤ j ≤ k`), nor is any
`v ∈ F.R j` a suffix of `u ∈ F.L i`. -/
theorem LRFamily.not_prefix_and_suffix_L_R (F : LRFamily α k) {i j : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k)
    {u v y : List α} (hu : u ∈ F.L i) (hv : v ∈ F.R j)
    (hy : y ≠ []) (hpre : y <+: u) (hsuf : y <:+ v) : False :=
  not_isAdmissiblePrefix_and_isAdmissibleSuffix F (u.length + v.length) u v y rfl hy
    (Or.inr ⟨i, Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, hu, hpre⟩)
    (Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩, hv, hsuf⟩)

/-- For `1 ≤ i ≤ k` and `w ∈ F.L i`, the first letter `[w[0]]` belongs to `F.L 1`. -/
lemma LRFamily.first_letter_mem_L_one_of_mem_L (F : LRFamily α k) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) {w : List α} (hw : w ∈ F.L i)
    (hw_pos : 0 < w.length := by have := F.length_of_mem_L hi₁ hi₂ hw; omega) :
    [w[0]] ∈ F.L 1 := by
  have h1 : [w[0]] ∈ F.L 1 ∪ F.R 1 := by
    rw [F.union_one (hi₁.trans hi₂), List.mem_wordsOfLength]; rfl
  rcases Finset.mem_union.mp h1 with hL | hR; · exact hL
  exfalso
  have hpre : [w[0]] <+: w := by
    rcases w with _ | ⟨a, rest⟩; · simp at hw_pos
    exact ⟨rest, rfl⟩
  exact F.not_prefix_and_suffix_L_R hi₁ hi₂ le_rfl (hi₁.trans hi₂) hw hR
    (List.cons_ne_nil _ _) hpre List.suffix_rfl

/-- For `1 ≤ j ≤ k` and `w ∈ F.R j`, the last letter `[w[w.length - 1]]` belongs to `F.R 1`. -/
lemma LRFamily.last_letter_mem_R_one_of_mem_R (F : LRFamily α k) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) {w : List α} (hw : w ∈ F.R j)
    (hw_pos : 0 < w.length := by have := F.length_of_mem_R hj₁ hj₂ hw; omega) :
    [w[w.length - 1]] ∈ F.R 1 := by
  have h1 : [w[w.length - 1]] ∈ F.L 1 ∪ F.R 1 := by
    rw [F.union_one (hj₁.trans hj₂), List.mem_wordsOfLength]; rfl
  rcases Finset.mem_union.mp h1 with hL | hR
  · exfalso
    have hsuf : [w[w.length - 1]] <:+ w := by
      refine ⟨w.take (w.length - 1), ?_⟩
      have hdrop : w.drop (w.length - 1) = [w[w.length - 1]] := by
        rw [List.drop_eq_getElem_cons (by omega), Nat.sub_add_cancel hw_pos, List.drop_length]
      rw [← hdrop, List.take_append_drop]
    exact F.not_prefix_and_suffix_L_R le_rfl (hj₁.trans hj₂) hj₁ hj₂ hL hw
      (List.cons_ne_nil _ _) List.prefix_rfl hsuf
  · exact hR

/-- The Fimmel--Stanovnik non-overlapping block code $C = \bigcup_{i \in [n - 1]} L_i R_{n - i}$
of block length `n` constructed from `F : LRFamily α (n - 1)`. -/
def fimmelCode (n : ℕ) (F : LRFamily α (n - 1)) : Finset (List α) :=
  (Finset.Icc 1 (n - 1)).biUnion (fun i ↦ wordSetMul (F.L i) (F.R (n - i)))
lemma fimmelCode_def (n : ℕ) (F : LRFamily α (n - 1)) :
    fimmelCode n F =
      (Finset.Icc 1 (n - 1)).biUnion (fun i ↦ wordSetMul (F.L i) (F.R (n - i))) := by rfl
lemma fimmelCode_subset_lrExtendedSet (n : ℕ) (F : LRFamily α (n - 1)) :
    fimmelCode n F ⊆ F.lrExtendedSet := by
  intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨i, hi, hw_i⟩; rw [Finset.mem_Icc] at hi
  exact F.mem_lrExtendedSet_of_mem_wordSetMul hi.1 hi.2 (by omega) (by omega) hw_i

/-- Every codeword in `fimmelCode n F` has length `n`. -/
lemma length_of_mem_fimmelCode {n : ℕ} {F : LRFamily α (n - 1)} {w : List α}
    (hw : w ∈ fimmelCode n F) : w.length = n := by
  rcases Finset.mem_biUnion.mp hw with ⟨i, hi, hw_i⟩; rw [Finset.mem_Icc] at hi
  have hlen := length_of_mem_wordSetMul
    (fun u hu ↦ F.length_of_mem_L hi.1 hi.2 hu)
    (fun v hv ↦ F.length_of_mem_R (by omega) (by omega) hv) hw_i
  omega

/-- The extended word set $X = \bigcup_{i \in [n - 1]} (L_i \cup R_i) \cup C$ of Proposition 1. -/
def fimmelExtendedSet (n : ℕ) (F : LRFamily α (n - 1)) : Finset (List α) :=
  (Finset.Icc 1 (n - 1)).biUnion (fun i ↦ F.L i ∪ F.R i) ∪ fimmelCode n F
lemma fimmelExtendedSet_subset_lrExtendedSet (n : ℕ) (F : LRFamily α (n - 1)) :
    fimmelExtendedSet n F ⊆ F.lrExtendedSet :=
  Finset.union_subset Finset.subset_union_left (fimmelCode_subset_lrExtendedSet n F)

/-- Proposition 1: no proper prefix in `fimmelExtendedSet n F` occurs as a proper suffix in
`fimmelExtendedSet n F`. -/
theorem proposition_z (n : ℕ) (F : LRFamily α (n - 1)) (x : List α) :
    ¬ (IsProperPrefixIn x (fimmelExtendedSet n F) ∧
        IsProperSuffixIn x (fimmelExtendedSet n F)) := by
  rw [isProperPrefixIn_iff, isProperSuffixIn_iff]
  rintro ⟨⟨hx, u, hu, hpre, hne_u⟩, ⟨_, v, hv, hsuf, hne_v⟩⟩
  exact F.not_isProperPrefix_and_isProperSuffix_lrExtendedSet
    (fimmelExtendedSet_subset_lrExtendedSet n F hu)
    (fimmelExtendedSet_subset_lrExtendedSet n F hv) hx hpre hne_u hsuf hne_v

/-- Construction 1: `fimmelCode n F` is a non-overlapping block code of length `n`. -/
theorem isNonOverlappingCode_fimmelCode (n : ℕ) (F : LRFamily α (n - 1)) :
    IsNonOverlappingCode n (fimmelCode n F) := by
  rw [isNonOverlappingCode_iff, isOverlapFreeCode_iff_not_hasDirectedOverlap]
  refine ⟨fun w hw ↦ length_of_mem_fimmelCode hw, fun t ht₁ ht₂ u hu v hv hdir ↦ ?_⟩
  rw [hasDirectedOverlap_iff_exists_append_of_one_le ht₁] at hdir
  rcases hdir with ⟨p, s₁, s₂, hp_len, rfl, rfl⟩
  have hu_len : (p ++ s₁).length = n := length_of_mem_fimmelCode hu
  have hv_len : (s₂ ++ p).length = n := length_of_mem_fimmelCode hv
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hp_ne_u : p ≠ p ++ s₁ := by
    intro h; have := congrArg List.length h; rw [List.length_append] at this hu_len; omega
  have hp_ne_v : p ≠ s₂ ++ p := by
    intro h; have := congrArg List.length h; rw [List.length_append] at this hv_len; omega
  exact F.not_isProperPrefix_and_isProperSuffix_lrExtendedSet
    (fimmelCode_subset_lrExtendedSet n F hu) (fimmelCode_subset_lrExtendedSet n F hv)
    hp_ne ⟨s₁, rfl⟩ hp_ne_u ⟨s₂, rfl⟩ hp_ne_v

/-- General unique-factorization lemma for `F : LRFamily α k`: if `l₁ ++ r₁ = l₂ ++ r₂` with
`l₁ ∈ F.L i₁`, `r₁ ∈ F.R j₁`, `l₂ ∈ F.L i₂`, `r₂ ∈ F.R j₂` (`1 ≤ i₁, j₁, i₂, j₂ ≤ k`), then
`i₁ = i₂`, `j₁ = j₂`, `l₁ = l₂`, and `r₁ = r₂`. -/
theorem LRFamily.unique_split (F : LRFamily α k) {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hi₁' : i₁ ≤ k) (hj₁ : 1 ≤ j₁) (hj₁' : j₁ ≤ k)
    (hi₂ : 1 ≤ i₂) (hi₂' : i₂ ≤ k) (hj₂ : 1 ≤ j₂) (hj₂' : j₂ ≤ k)
    {l₁ r₁ l₂ r₂ : List α} (hl₁ : l₁ ∈ F.L i₁) (hr₁ : r₁ ∈ F.R j₁)
    (hl₂ : l₂ ∈ F.L i₂) (hr₂ : r₂ ∈ F.R j₂) (heq : l₁ ++ r₁ = l₂ ++ r₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂ ∧ r₁ = r₂ := by
  have hlen_l₁ := F.length_of_mem_L hi₁ hi₁' hl₁; have hlen_r₁ := F.length_of_mem_R hj₁ hj₁' hr₁
  have hlen_l₂ := F.length_of_mem_L hi₂ hi₂' hl₂; have hlen_r₂ := F.length_of_mem_R hj₂ hj₂' hr₂
  have hnot_lt : ∀ {a₁ b₁ a₂ b₂ : ℕ} {u₁ v₁ u₂ v₂ : List α},
      1 ≤ a₁ → a₁ ≤ k → 1 ≤ b₁ → b₁ ≤ k → 1 ≤ a₂ → a₂ ≤ k → 1 ≤ b₂ → b₂ ≤ k →
      u₁ ∈ F.L a₁ → v₁ ∈ F.R b₁ → u₂ ∈ F.L a₂ → v₂ ∈ F.R b₂ →
      u₁.length = a₁ → v₁.length = b₁ → u₂.length = a₂ → v₂.length = b₂ →
      u₁ ++ v₁ = u₂ ++ v₂ → a₁ < a₂ → False := by
    intro a₁ b₁ a₂ b₂ u₁ v₁ u₂ v₂ ha₁ ha₁' hb₁ hb₁' ha₂ ha₂' hb₂ hb₂'
      hu₁ hv₁ hu₂ hv₂ hlu₁ hlv₁ hlu₂ hlv₂ h_eq hlt
    let y := u₂.drop a₁
    have hy_len : y.length = a₂ - a₁ := by simp [y, hlu₂]
    have hu₁_eq : u₂.take a₁ = u₁ := by
      have h1 : (u₁ ++ v₁).take a₁ = u₁ := by rw [← hlu₁, List.take_left]
      have h2 : (u₂ ++ v₂).take a₁ = u₂.take a₁ := List.take_append_of_le_length (by omega)
      rw [← h2, ← h_eq, h1]
    have hu₂_eq : u₁ ++ y = u₂ := by simpa only [y, hu₁_eq] using List.take_append_drop a₁ u₂
    have hv₁_eq : y ++ v₂ = v₁ :=
      List.append_cancel_left (by rw [← List.append_assoc, hu₂_eq, h_eq])
    have hy_ne_v₁ : y ≠ v₁ := by
      intro h; have := congrArg List.length h; rw [← hv₁_eq, List.length_append] at this; omega
    exact F.not_isProperPrefix_and_isProperSuffix_lrExtendedSet
      (F.mem_lrExtendedSet_of_mem_R hb₁ hb₁' hv₁) (F.mem_lrExtendedSet_of_mem_L ha₂ ha₂' hu₂)
      (List.ne_nil_of_length_pos (by omega)) ⟨v₂, hv₁_eq⟩ hy_ne_v₁ ⟨u₁, hu₂_eq⟩
      (by intro h; have := congrArg List.length h; omega)
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso; exact hnot_lt hi₁ hi₁' hj₁ hj₁' hi₂ hi₂' hj₂ hj₂'
        hl₁ hr₁ hl₂ hr₂ hlen_l₁ hlen_r₁ hlen_l₂ hlen_r₂ heq hlt
    · rfl
    · exfalso; exact hnot_lt hi₂ hi₂' hj₂ hj₂' hi₁ hi₁' hj₁ hj₁'
        hl₂ hr₂ hl₁ hr₁ hlen_l₂ hlen_r₂ hlen_l₁ hlen_r₁ heq.symm hgt
  subst hi_eq
  have h1 : (l₁ ++ r₁).take i₁ = l₁ := by rw [← hlen_l₁, List.take_left]
  have h2 : (l₂ ++ r₂).take i₁ = l₂ := by rw [← hlen_l₂, List.take_left]
  have hl_eq : l₁ = l₂ := h1.symm.trans ((congrArg (List.take i₁) heq).trans h2)
  subst hl_eq; have hr_eq : r₁ = r₂ := List.append_cancel_left heq; subst hr_eq
  exact ⟨rfl, hlen_r₁.symm.trans hlen_r₂, rfl, rfl⟩

/-- Proposition 2: for every codeword `w ∈ fimmelCode n F`, there exists a unique index
`i ∈ [1, n - 1]` such that `w ∈ wordSetMul (F.L i) (F.R (n - i))`. -/
theorem proposition_unique_index {n : ℕ} {F : LRFamily α (n - 1)} {w : List α}
    (hw : w ∈ fimmelCode n F) :
    ∃! i, i ∈ Finset.Icc 1 (n - 1) ∧ w ∈ wordSetMul (F.L i) (F.R (n - i)) := by
  rcases Finset.mem_biUnion.mp hw with ⟨i, hi, hw_i⟩
  refine ⟨i, ⟨hi, hw_i⟩, fun i' ⟨hi', hw_i'⟩ ↦ ?_⟩
  rw [Finset.mem_Icc] at hi hi'
  rcases mem_wordSetMul.mp hw_i with ⟨l₁, hl₁, r₁, hr₁, rfl⟩
  rcases mem_wordSetMul.mp hw_i' with ⟨l₂, hl₂, r₂, hr₂, heq⟩
  exact (F.unique_split hi'.1 hi'.2 (by omega) (by omega)
    hi.1 hi.2 (by omega) (by omega) hl₂ hr₂ hl₁ hr₁ heq).1

end LRFamilyStructure

/-! ### 5. Sequence of decompositions `(p_m(w))_{m ≥ 0}` and Example 1 -/

section Decompositions
variable {α : Type*}

private lemma length_le_flatten_of_mem {d : List (Bool × List α)} {p : Bool × List α}
    (hp : p ∈ d) : p.2.length ≤ ((d.map Prod.snd).flatten).length := by
  induction d with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hp with rfl | hmem; · omega
    have := ih hmem; omega

variable [Fintype α] [DecidableEq α] {k : ℕ}

/-- Initial decomposition `p_0(w)` of a word `w : List α` with respect to `F : LRFamily α k`:
each letter `a` is tagged with `false` (`l`) if `[a] ∈ F.L 1` and `true` (`r`) if `[a] ∉ F.L 1`. -/
def initDecomp (F : LRFamily α k) (w : List α) : List (Bool × List α) :=
  w.map (fun a ↦ (decide ([a] ∉ F.L 1), [a]))
lemma initDecomp_def (F : LRFamily α k) (w : List α) :
    initDecomp F w = w.map (fun a ↦ (decide ([a] ∉ F.L 1), [a])) := by rfl
@[simp, grind =] lemma initDecomp_nil (F : LRFamily α k) : initDecomp F [] = [] := by rfl
@[simp, grind =] lemma initDecomp_cons (F : LRFamily α k) (a : α) (w : List α) :
    initDecomp F (a :: w) = (decide ([a] ∉ F.L 1), [a]) :: initDecomp F w := by rfl
@[simp] lemma initDecomp_append (F : LRFamily α k) (u v : List α) :
    initDecomp F (u ++ v) = initDecomp F u ++ initDecomp F v := List.map_append
@[simp, grind =] lemma length_initDecomp (F : LRFamily α k) (w : List α) :
    (initDecomp F w).length = w.length := List.length_map _
@[simp, grind =] lemma flatten_map_snd_initDecomp (F : LRFamily α k) (w : List α) :
    ((initDecomp F w).map Prod.snd).flatten = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [initDecomp_cons, ih]

/-- One step of the Fimmel--Stanovnik decomposition reduction: scans a tagged decomposition left to
right, merging each adjacent pair `(false, u), (true, v)` with `u.length + v.length ≤ k` into
`(false, u ++ v)` if `u ++ v ∈ F.L (u.length + v.length)` and `(true, u ++ v)` otherwise. -/
@[expose] def decompStep (F : LRFamily α k) : List (Bool × List α) → List (Bool × List α)
  | [] => []
  | [x] => [x]
  | (false, u) :: (true, v) :: rest =>
    if u.length + v.length ≤ k then
      (decide (u ++ v ∉ F.L (u.length + v.length)), u ++ v) :: decompStep F rest
    else
      (false, u) :: decompStep F ((true, v) :: rest)
  | x :: y :: rest => x :: decompStep F (y :: rest)

@[simp, grind =] lemma decompStep_nil (F : LRFamily α k) : decompStep F [] = [] := by rfl
@[simp, grind =] lemma decompStep_singleton (F : LRFamily α k) (x : Bool × List α) :
    decompStep F [x] = [x] := by rfl
@[simp] lemma decompStep_true_cons (F : LRFamily α k) (u : List α)
    (rest : List (Bool × List α)) :
    decompStep F ((true, u) :: rest) = (true, u) :: decompStep F rest := by
  rcases rest with _ | ⟨⟨b, v⟩, rest⟩; · rfl
  cases b <;> rfl
@[simp] lemma decompStep_false_false_cons (F : LRFamily α k) (u v : List α)
    (rest : List (Bool × List α)) :
    decompStep F ((false, u) :: (false, v) :: rest) =
      (false, u) :: decompStep F ((false, v) :: rest) := by rfl
lemma decompStep_false_true_cons (F : LRFamily α k) (u v : List α)
    (rest : List (Bool × List α)) :
    decompStep F ((false, u) :: (true, v) :: rest) =
      if u.length + v.length ≤ k then
        (decide (u ++ v ∉ F.L (u.length + v.length)), u ++ v) :: decompStep F rest
      else
        (false, u) :: decompStep F ((true, v) :: rest) := by rfl

private lemma decompStep_cons_cons_of_ne (F : LRFamily α k) (x y : Bool × List α)
    (rest : List (Bool × List α)) (hne : ∀ u v, x = (false, u) → y = (true, v) → False) :
    decompStep F (x :: y :: rest) = x :: decompStep F (y :: rest) := by
  rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
  cases bx <;> cases by_ <;> try rfl
  exact False.elim (hne ux uy rfl rfl)

/-- The `m`-th iterate of `decompStep F` applied to `initDecomp F w`. -/
def decompIter (F : LRFamily α k) (m : ℕ) (w : List α) : List (Bool × List α) :=
  (decompStep F)^[m] (initDecomp F w)
lemma decompIter_def (F : LRFamily α k) (m : ℕ) (w : List α) :
    decompIter F m w = (decompStep F)^[m] (initDecomp F w) := by rfl
@[simp, grind =] lemma decompIter_zero (F : LRFamily α k) (w : List α) :
    decompIter F 0 w = initDecomp F w := by rfl
lemma decompIter_succ (F : LRFamily α k) (m : ℕ) (w : List α) :
    decompIter F (m + 1) w = decompStep F (decompIter F m w) :=
  Function.iterate_succ_apply' (decompStep F) m (initDecomp F w)

/-- The binary word `p_m(w) ∈ {l, r}^*` (with `false` for `l` and `true` for `r`) at stage `m`. -/
def pSeq (F : LRFamily α k) (m : ℕ) (w : List α) : List Bool := (decompIter F m w).map Prod.fst
lemma pSeq_def (F : LRFamily α k) (m : ℕ) (w : List α) :
    pSeq F m w = (decompIter F m w).map Prod.fst := by rfl

/-- The terminal decomposition of `w` obtained after `w.length` steps of `decompStep F`. -/
def terminalDecomp (F : LRFamily α k) (w : List α) : List (Bool × List α) :=
  decompIter F w.length w
lemma terminalDecomp_def (F : LRFamily α k) (w : List α) :
    terminalDecomp F w = decompIter F w.length w := by rfl

/-- `decompStep F` preserves the underlying concatenated word `(d.map Prod.snd).flatten`. -/
@[simp, grind =] lemma flatten_decompStep (F : LRFamily α k) (d : List (Bool × List α)) :
    ((decompStep F d).map Prod.snd).flatten = (d.map Prod.snd).flatten := by
  induction d using decompStep.induct (k := k) with
  | case1 => rfl
  | case2 x => rfl
  | case3 u v rest hle ih =>
    simp only [decompStep_false_true_cons, hle, ↓reduceIte, List.map_cons, List.flatten_cons, ih,
      List.append_assoc]
  | case4 u v rest hgt ih =>
    simp only [decompStep_false_true_cons, hgt, ↓reduceIte, List.map_cons, List.flatten_cons, ih]
  | case5 x y rest hne ih =>
    simp only [decompStep_cons_cons_of_ne F x y rest hne, List.map_cons, List.flatten_cons, ih]

@[simp, grind =] lemma flatten_decompIter (F : LRFamily α k) (m : ℕ) (w : List α) :
    ((decompIter F m w).map Prod.snd).flatten = w := by
  induction m with
  | zero => exact flatten_map_snd_initDecomp F w
  | succ m ih => rw [decompIter_succ, flatten_decompStep, ih]
@[simp, grind =] lemma flatten_terminalDecomp (F : LRFamily α k) (w : List α) :
    ((terminalDecomp F w).map Prod.snd).flatten = w := flatten_decompIter F w.length w

/-- A tagged decomposition `d` is valid for `F : LRFamily α k` if every pair `(b, u) ∈ d` has
`u ∈ F.L i` when `b = false` and `u ∈ F.R i` when `b = true`, for some `1 ≤ i ≤ k`. -/
@[expose] def IsValidDecomp (F : LRFamily α k) (d : List (Bool × List α)) : Prop :=
  ∀ p ∈ d, ∃ i ∈ Finset.Icc 1 k, if p.1 then p.2 ∈ F.R i else p.2 ∈ F.L i
lemma isValidDecomp_def (F : LRFamily α k) (d : List (Bool × List α)) :
    IsValidDecomp F d =
      (∀ p ∈ d, ∃ i ∈ Finset.Icc 1 k, if p.1 then p.2 ∈ F.R i else p.2 ∈ F.L i) := by rfl
@[simp] lemma isValidDecomp_nil (F : LRFamily α k) : IsValidDecomp F [] :=
  fun _ h ↦ False.elim (List.not_mem_nil h)
@[simp] lemma isValidDecomp_cons_iff {F : LRFamily α k} {p : Bool × List α}
    {d : List (Bool × List α)} :
    IsValidDecomp F (p :: d) ↔
      (∃ i ∈ Finset.Icc 1 k, if p.1 then p.2 ∈ F.R i else p.2 ∈ F.L i) ∧
        IsValidDecomp F d := by
  simp only [IsValidDecomp, List.mem_cons, forall_eq_or_imp]

lemma IsValidDecomp.length_pos {F : LRFamily α k} {d : List (Bool × List α)}
    (hd : IsValidDecomp F d) {p : Bool × List α} (hp : p ∈ d) :
    1 ≤ p.2.length ∧ p.2.length ≤ k := by
  rcases hd p hp with ⟨i, hi, hmem⟩; rw [Finset.mem_Icc] at hi
  rcases p with ⟨b, u⟩; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    have hlen := F.length_of_mem_L hi.1 hi.2 hmem; dsimp only at hlen ⊢; omega
  · simp only [↓reduceIte] at hmem
    have hlen := F.length_of_mem_R hi.1 hi.2 hmem; dsimp only at hlen ⊢; omega

/-- For `1 ≤ k`, `initDecomp F w` is a valid decomposition of `w`. -/
lemma isValidDecomp_initDecomp (F : LRFamily α k) (hk : 1 ≤ k) (w : List α) :
    IsValidDecomp F (initDecomp F w) := by
  intro p hp
  rw [initDecomp_def, List.mem_map] at hp; rcases hp with ⟨a, _, rfl⟩
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
  have ha : [a] ∈ F.L 1 ∪ F.R 1 := by rw [F.union_one hk, List.mem_wordsOfLength]; rfl
  by_cases hL : [a] ∈ F.L 1
  · simp [hL]
  · rcases Finset.mem_union.mp ha with h | hR; · exact False.elim (hL h)
    simp [hL, hR]

/-- `decompStep F` preserves `IsValidDecomp F`. -/
lemma IsValidDecomp.of_decompStep {F : LRFamily α k} {d : List (Bool × List α)}
    (hd : IsValidDecomp F d) : IsValidDecomp F (decompStep F d) := by
  induction d using decompStep.induct (k := k) with
  | case1 => exact isValidDecomp_nil F
  | case2 x => exact hd
  | case3 u v rest hle ih =>
    simp only [decompStep_false_true_cons, hle, ↓reduceIte, isValidDecomp_cons_iff]
    rw [isValidDecomp_cons_iff, isValidDecomp_cons_iff] at hd
    rcases hd with ⟨⟨i, hi, hu⟩, ⟨j, hj, hv⟩, hrest⟩
    rw [Finset.mem_Icc] at hi hj
    simp only [Bool.false_eq_true, ↓reduceIte] at hu; simp only [↓reduceIte] at hv
    have hi_len := F.length_of_mem_L hi.1 hi.2 hu; have hj_len := F.length_of_mem_R hj.1 hj.2 hv
    refine ⟨⟨u.length + v.length, Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩, ih hrest⟩
    have huv : u ++ v ∈ F.L (u.length + v.length) ∪ F.R (u.length + v.length) := by
      rw [F.union_succ (u.length + v.length) (by omega) hle, Finset.mem_biUnion]
      refine ⟨i, Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, ?_⟩
      have hsub : u.length + v.length - i = j := by omega
      rw [hsub]; exact mem_wordSetMul.mpr ⟨u, hu, v, hv, rfl⟩
    by_cases hL : u ++ v ∈ F.L (u.length + v.length)
    · simp [hL]
    · rcases Finset.mem_union.mp huv with h | hR; · exact False.elim (hL h)
      simp [hL, hR]
  | case4 u v rest hgt ih =>
    simp only [decompStep_false_true_cons, hgt, ↓reduceIte, isValidDecomp_cons_iff]
    rw [isValidDecomp_cons_iff] at hd; exact ⟨hd.1, ih hd.2⟩
  | case5 x y rest hne ih =>
    rw [decompStep_cons_cons_of_ne F x y rest hne, isValidDecomp_cons_iff]
    rw [isValidDecomp_cons_iff] at hd; exact ⟨hd.1, ih hd.2⟩

lemma isValidDecomp_decompIter (F : LRFamily α k) (hk : 1 ≤ k) (m : ℕ) (w : List α) :
    IsValidDecomp F (decompIter F m w) := by
  induction m with
  | zero => exact isValidDecomp_initDecomp F hk w
  | succ m ih => rw [decompIter_succ]; exact ih.of_decompStep
lemma isValidDecomp_terminalDecomp (F : LRFamily α k) (hk : 1 ≤ k) (w : List α) :
    IsValidDecomp F (terminalDecomp F w) := isValidDecomp_decompIter F hk w.length w

/-- `decompStep F` never increases the length of a decomposition, and strictly decreases it whenever
`decompStep F d ≠ d`. -/
lemma length_decompStep_le (F : LRFamily α k) (d : List (Bool × List α)) :
    (decompStep F d).length ≤ d.length := by
  induction d using decompStep.induct (k := k) with
  | case1 => rfl
  | case2 x => rfl
  | case3 u v rest hle ih =>
    simp only [decompStep_false_true_cons, hle, ↓reduceIte, List.length_cons]; omega
  | case4 u v rest hgt ih =>
    simp only [decompStep_false_true_cons, hgt, ↓reduceIte, List.length_cons]
    exact Nat.succ_le_succ ih
  | case5 x y rest hne ih =>
    rw [decompStep_cons_cons_of_ne F x y rest hne, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ ih

lemma length_decompStep_lt_of_ne (F : LRFamily α k) {d : List (Bool × List α)}
    (hne : decompStep F d ≠ d) : (decompStep F d).length < d.length := by
  induction d using decompStep.induct (k := k) with
  | case1 => exact False.elim (hne rfl)
  | case2 x => exact False.elim (hne rfl)
  | case3 u v rest hle _ =>
    simp only [decompStep_false_true_cons, hle, ↓reduceIte, List.length_cons]
    have := length_decompStep_le F rest; omega
  | case4 u v rest hgt ih =>
    simp only [decompStep_false_true_cons, hgt, ↓reduceIte, List.length_cons]
    have hne' : decompStep F ((true, v) :: rest) ≠ (true, v) :: rest := by
      intro h; apply hne; simp only [decompStep_false_true_cons, hgt, ↓reduceIte, h]
    exact Nat.succ_lt_succ (ih hne')
  | case5 x y rest hne_xy ih =>
    have hstep := decompStep_cons_cons_of_ne F x y rest hne_xy
    rw [hstep, List.length_cons, List.length_cons]
    have hne' : decompStep F (y :: rest) ≠ y :: rest := by intro h; apply hne; rw [hstep, h]
    exact Nat.succ_lt_succ (ih hne')

/-- Iterating `decompStep F` at least `d.length` times always reaches a fixed point of
`decompStep F`. -/
lemma decompStep_iterate_eq_self (F : LRFamily α k) (d : List (Bool × List α)) :
    ∀ m, d.length ≤ m → decompStep F ((decompStep F)^[m] d) = (decompStep F)^[m] d := by
  intro m; induction m generalizing d with
  | zero =>
    intro hlen; have hd : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hd; rfl
  | succ m ih =>
    intro hlen; rw [Function.iterate_succ_apply]
    by_cases hfix : decompStep F d = d
    · have hiter : (decompStep F)^[m] (decompStep F d) = d := by
        rw [hfix]; exact Function.iterate_fixed hfix m
      rw [hiter, hfix]
    · have hlt := length_decompStep_lt_of_ne F hfix; exact ih (decompStep F d) (by omega)

/-- `terminalDecomp F w` is a fixed point of `decompStep F`. -/
@[simp] lemma decompStep_terminalDecomp (F : LRFamily α k) (w : List α) :
    decompStep F (terminalDecomp F w) = terminalDecomp F w := by
  rw [terminalDecomp_def, decompIter_def]
  exact decompStep_iterate_eq_self F (initDecomp F w) w.length (by simp)

/-- For any `m ≥ w.length`, `decompIter F m w = terminalDecomp F w`. -/
lemma decompIter_eq_terminalDecomp_of_le (F : LRFamily α k) (w : List α) {m : ℕ}
    (hm : w.length ≤ m) : decompIter F m w = terminalDecomp F w := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => rfl
  | succ r ih => rw [← Nat.add_assoc, decompIter_succ, ih (by omega), decompStep_terminalDecomp]

private lemma all_false_of_fixed_of_flatten_le {F : LRFamily α k}
    {d : List (Bool × List α)} (hfix : decompStep F d = d)
    (hlen : ((d.map Prod.snd).flatten).length ≤ k) :
    ∀ u rest, d = (false, u) :: rest → ∀ p ∈ d, p.1 = false := by
  induction d using decompStep.induct (k := k) with
  | case1 => intros; contradiction
  | case2 x =>
    rintro u rest h p hp; injection h with hx _; subst hx
    rcases List.mem_singleton.mp hp with rfl; rfl
  | case3 u v rest hle _ =>
    exfalso; simp only [decompStep_false_true_cons, hle, ↓reduceIte] at hfix
    have hlen_eq := congrArg List.length hfix; simp only [List.length_cons] at hlen_eq
    have := length_decompStep_le F rest; omega
  | case4 u v rest hgt _ =>
    exfalso; simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen; omega
  | case5 x y rest hne ih =>
    rintro u rest' h p hp; injection h with hx _; subst hx
    rcases y with ⟨by_, uy⟩; cases by_
    · have hstep : decompStep F ((false, u) :: (false, uy) :: rest) =
          (false, u) :: decompStep F ((false, uy) :: rest) := rfl
      rw [hstep] at hfix; injection hfix with _ hfix'
      have hlen' : ((((false, uy) :: rest).map Prod.snd).flatten).length ≤ k := by
        simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen ⊢; omega
      rcases List.mem_cons.mp hp with rfl | hp'; · rfl
      exact ih hfix' hlen' uy rest rfl p hp'
    · exact False.elim (hne u uy rfl rfl)

/-- Every valid fixed point `d` of `decompStep F` whose flattened word `w` belongs to
`F.L i ∪ F.R i` (`1 ≤ i ≤ k`) is a singleton `[(b, w)]`. -/
lemma eq_singleton_of_isValidDecomp_of_fixed {F : LRFamily α k} {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) {w : List α} (hw : w ∈ F.L i ∪ F.R i)
    {d : List (Bool × List α)} (hval : IsValidDecomp F d)
    (hflat : (d.map Prod.snd).flatten = w) (hfix : decompStep F d = d) :
    ∃ b, d = [(b, w)] := by
  have hw_len : w.length = i := F.length_of_mem_union hi₁ hi₂ hw
  have hw_ext : w ∈ F.lrExtendedSet := by
    rcases Finset.mem_union.mp hw with hL | hR
    · exact F.mem_lrExtendedSet_of_mem_L hi₁ hi₂ hL
    · exact F.mem_lrExtendedSet_of_mem_R hi₁ hi₂ hR
  rcases d with _ | ⟨⟨b₁, u₁⟩, rest⟩
  · exfalso; simp only [List.map_nil, List.flatten_nil] at hflat
    rw [← hflat, List.length_nil] at hw_len; omega
  · rcases rest with _ | ⟨p₂, rest'⟩
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at hflat
      subst hflat; exact ⟨b₁, rfl⟩
    · exfalso
      have hu₁_pos : 1 ≤ u₁.length := (hval.length_pos List.mem_cons_self).1
      have hp₂_pos : 1 ≤ p₂.2.length :=
        (hval.length_pos (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have hu₁_lt : u₁.length < w.length := by
        rw [← hflat]; simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      have hu₁_pre : u₁ <+: w := by
        rw [← hflat]; simp only [List.map_cons, List.flatten_cons]; exact List.prefix_append u₁ _
      have hb₁ : b₁ = false := by
        cases b₁; · rfl
        exfalso; rcases hval (true, u₁) List.mem_cons_self with ⟨m, hm, hu₁_R⟩
        rw [Finset.mem_Icc] at hm; simp only [↓reduceIte] at hu₁_R
        exact F.not_mem_R_isProperPrefix_lrExtendedSet hm.1 hm.2 hu₁_R hw_ext hu₁_pre
          (fun h ↦ lt_irrefl _ (h ▸ hu₁_lt))
      subst hb₁
      have hall_false := all_false_of_fixed_of_flatten_le hfix (by rw [hflat, hw_len]; exact hi₂)
        u₁ (p₂ :: rest') rfl
      let q := (p₂ :: rest').getLast (List.cons_ne_nil p₂ rest')
      have hq_mem_tail : q ∈ p₂ :: rest' := List.getLast_mem (List.cons_ne_nil p₂ rest')
      have hq_mem : q ∈ (false, u₁) :: p₂ :: rest' := List.mem_cons_of_mem _ hq_mem_tail
      have hq_false : q.1 = false := hall_false q hq_mem
      rcases hval q hq_mem with ⟨m, hm, hq_L⟩
      rw [Finset.mem_Icc] at hm; simp only [hq_false, Bool.false_eq_true, ↓reduceIte] at hq_L
      have hq_suf_tail : q.2 <:+ (((p₂ :: rest').map Prod.snd).flatten) := by
        have hdrop := List.dropLast_append_getLast (List.cons_ne_nil p₂ rest')
        change (p₂ :: rest').dropLast ++ [q] = p₂ :: rest' at hdrop
        rw [← hdrop, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        exact List.suffix_append _ q.2
      have hq_suf : q.2 <:+ w := by
        rw [← hflat, List.map_cons, List.flatten_cons]
        exact hq_suf_tail.trans (List.suffix_append u₁ _)
      have hq_lt : q.2.length < w.length := by
        have hle := length_le_flatten_of_mem hq_mem_tail
        have hw_split : w.length = u₁.length + ((p₂ :: rest').map Prod.snd).flatten.length := by
          rw [← hflat, List.map_cons, List.flatten_cons, List.length_append]
        omega
      exact F.not_mem_L_isProperSuffix_lrExtendedSet hm.1 hm.2 hq_L hw_ext hq_suf
        (fun h ↦ lt_irrefl _ (h ▸ hq_lt))

/-- Block-preservation theorem for `F.L i`: for every `1 ≤ i ≤ k` and `u ∈ F.L i`, the terminal
decomposition of `u` is `[(false, u)]`. -/
theorem LRFamily.terminalDecomp_of_mem_L (F : LRFamily α k) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) {u : List α} (hu : u ∈ F.L i) :
    terminalDecomp F u = [(false, u)] := by
  have hval := isValidDecomp_terminalDecomp F (hi₁.trans hi₂) u
  obtain ⟨b, hb⟩ := eq_singleton_of_isValidDecomp_of_fixed hi₁ hi₂ (Finset.mem_union_left _ hu)
    hval (flatten_terminalDecomp F u) (decompStep_terminalDecomp F u)
  rw [hb] at hval ⊢
  rcases hval (b, u) List.mem_cons_self with ⟨m, hm, hmem⟩; rw [Finset.mem_Icc] at hm
  cases b; · rfl
  simp only [↓reduceIte] at hmem
  have him : i = m := (F.length_of_mem_L hi₁ hi₂ hu).symm.trans (F.length_of_mem_R hm.1 hm.2 hmem)
  subst him; exact False.elim (Finset.disjoint_left.mp (F.disjoint_L_R i hi₁ hi₂) hu hmem)

/-- Block-preservation theorem for `F.R i`: for every `1 ≤ i ≤ k` and `v ∈ F.R i`, the terminal
decomposition of `v` is `[(true, v)]`. -/
theorem LRFamily.terminalDecomp_of_mem_R (F : LRFamily α k) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) {v : List α} (hv : v ∈ F.R i) :
    terminalDecomp F v = [(true, v)] := by
  have hval := isValidDecomp_terminalDecomp F (hi₁.trans hi₂) v
  obtain ⟨b, hb⟩ := eq_singleton_of_isValidDecomp_of_fixed hi₁ hi₂ (Finset.mem_union_right _ hv)
    hval (flatten_terminalDecomp F v) (decompStep_terminalDecomp F v)
  rw [hb] at hval ⊢
  rcases hval (b, v) List.mem_cons_self with ⟨m, hm, hmem⟩; rw [Finset.mem_Icc] at hm
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    have him : i = m := (F.length_of_mem_R hi₁ hi₂ hv).symm.trans (F.length_of_mem_L hm.1 hm.2 hmem)
    subst him; exact False.elim (Finset.disjoint_left.mp (F.disjoint_L_R i hi₁ hi₂) hmem hv)
  · rfl

/-! #### Example 1: Partition family on `Fin 3` (`k = 2`) and decomposition of `02122` -/

/-- The left sets `L_1 = {[0], [1]}`, `L_2 = {[0, 2]}` of Example 1 over `Fin 3`. -/
@[expose] def exampleL : ℕ → Finset (List (Fin 3))
  | 1 => {[0], [1]}
  | 2 => {[0, 2]}
  | _ => ∅

/-- The right sets `R_1 = {[2]}`, `R_2 = {[1, 2]}` of Example 1 over `Fin 3`. -/
@[expose] def exampleR : ℕ → Finset (List (Fin 3))
  | 1 => {[2]}
  | 2 => {[1, 2]}
  | _ => ∅

/-- The concrete `LRFamily (Fin 3) 2` from Example 1 (`L_1 = {0, 1}`, `R_1 = {2}`, `L_2 = {02}`,
`R_2 = {12}`). -/
@[expose] def exampleLRFamily : LRFamily (Fin 3) 2 where
  L := exampleL
  R := exampleR
  L_one_nonempty _ := ⟨[0], by decide⟩
  R_one_nonempty _ := ⟨[2], by decide⟩
  union_one _ := by decide
  disjoint_L_R i hi₁ hi₂ := by
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> decide
  union_succ i hi₁ hi₂ := by
    have : i = 2 := by omega
    subst this; decide

/-- In Example 1, `p_0(02122) = lrlrr` (`[false, true, false, true, true]`). -/
theorem pSeq_exampleLRFamily_zero :
    pSeq exampleLRFamily 0 ([0, 2, 1, 2, 2] : List (Fin 3)) =
      [false, true, false, true, true] := by decide

/-- In Example 1, after one step of merging `02 ∈ L_2` (`l`) and `12 ∈ R_2` (`r`), the decomposition
of `02122` is `[(false, [0, 2]), (true, [1, 2]), (true, [2])]`. -/
theorem decompIter_exampleLRFamily_one :
    decompIter exampleLRFamily 1 ([0, 2, 1, 2, 2] : List (Fin 3)) =
      [(false, [0, 2]), (true, [1, 2]), (true, [2])] := by decide

/-- In Example 1, the binary tag sequence at stage `1` is `p_1(02122) = lrr`
(`[false, true, true]`), corresponding to the three blocks `(02)(12)(2)` (misprinted as `lrrr` in
line 129 of `arXiv:2411.02899v1`). -/
theorem pSeq_exampleLRFamily_one :
    pSeq exampleLRFamily 1 ([0, 2, 1, 2, 2] : List (Fin 3)) = [false, true, true] := by decide

/-- Explicit refutation of the misprinted value $p_1(02122) = \mathrm{lrrr}$
(`[false, true, true, true]`) in Example 1 (line 129 of `arXiv:2411.02899v1`). -/
theorem pSeq_exampleLRFamily_one_ne_printed :
    pSeq exampleLRFamily 1 ([0, 2, 1, 2, 2] : List (Fin 3)) ≠
      [false, true, true, true] := by decide

/-- In Example 1, the unique `lr` in `p_1(02122)` corresponds to `0212` of length `4 > k = 2`, so
the decomposition stabilizes at stage `1`. -/
theorem decompStep_decompIter_exampleLRFamily_one :
    decompStep exampleLRFamily
        (decompIter exampleLRFamily 1 ([0, 2, 1, 2, 2] : List (Fin 3))) =
      decompIter exampleLRFamily 1 ([0, 2, 1, 2, 2] : List (Fin 3)) := by decide

end Decompositions

end Papers.arxiv_2411_02899
