module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14634.BaseCase
public import Papers.arxiv_2411_14634.Bounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Propagation, Extremal `2`-Cover, and Peeling Helpers for Cases 4 and 5

This module factors out the shared combinatorial primitives used across Cases 4, 5 (`s = 3`),
and 5.2.2 (`s ≥ 4`) of Section 2 of Chakravarty and Mubayi:
* Degree-2 matching propagation (`covered_sdiff_of_deg_two_matching` and
  `step_matching_deg_two_sdiff`).
* External degree-2 contradiction at `2`-cover equality
  (`false_of_twoCover_eq_external_deg_two`).
* Degree counting, neighborhood slicing, and the iterative matching/peeling induction
  (`card_ge_of_min_deg_two`, `exists_x1_deg2_slice`, `min_deg_two_of_uncov_sdiff`,
  `case52_induction`).

## Source correspondence
* Case 4 and Case 5 degree-2 propagation (`scover.tex`, lines
  489–499, 559–570, 610–612): `exists_x1_deg2_slice`, `covered_sdiff_of_deg_two_matching`,
  `step_matching_deg_two_sdiff`.
* Extremal `2`-cover contradiction (`scover.tex`, lines 539–540, 573–576, 644, 655):
  `false_of_twoCover_eq_external_deg_two`.
* Case 5.2.2 iterative matching/peeling induction (`scover.tex`, lines 608–655):
  `case52_induction`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

universe u

section LargeMaxLineAux

variable {V : Type u} [DecidableEq V]

/-- **Degree-2 matching propagation lemma**: if every `(k + 1)`-subset of `Q` is covered,
`B ∈ L` with `B ⊆ Q`, `x₁ ∉ Q`, and `B' ⊆ B` has `k < B'.card` vertices `p ∈ B'` of degree `2`
each joined to `x₁` by a line `X_p ∈ L \ {B}`, then every `k`-subset of `Q \ (B ∪ {x₁})` is
covered. -/
theorem covered_sdiff_of_deg_two_matching {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {k : ℕ} {Q B B' : Finset V}
    (hcov : ∀ S ⊆ Q, S.card = k + 1 → ∃ A ∈ L, 2 ≤ (S ∩ A).card)
    (hBL : B ∈ L) (hBQ : B ⊆ Q) (hB'B : B' ⊆ B) (hB'_card : k < B'.card)
    {x₁ : V} (hx₁Q : x₁ ∉ Q)
    (hdeg2 : ∀ p ∈ B', lineDegree L p = 2)
    (hconn : ∀ p ∈ B', ∃ A ∈ L, A ≠ B ∧ p ∈ A ∧ x₁ ∈ A) :
    ∀ U ⊆ Q \ (B ∪ {x₁}), U.card = k → ∃ A ∈ L, 2 ≤ (U ∩ A).card := by
  classical
  intro U hUQ hUcard
  by_contra huncov
  push Not at huncov
  have hdisj_BU : Disjoint B U := by
    rw [Finset.disjoint_left]
    intro x hxB hxU
    exact (Finset.mem_sdiff.mp (hUQ hxU)).2 (Finset.mem_union.mpr (Or.inl hxB))
  have hex_hit : ∀ p : B', ∃ u : U, ∃ A ∈ L, A ≠ B ∧ p.1 ∈ A ∧ x₁ ∈ A ∧ u.1 ∈ A := by
    intro p
    have hpB : p.1 ∈ B := hB'B p.2
    have hpU : p.1 ∉ U := Finset.disjoint_left.mp hdisj_BU hpB
    have hinsQ : insert p.1 U ⊆ Q :=
      Finset.insert_subset (hBQ hpB) (hUQ.trans Finset.sdiff_subset)
    have hins_card : (insert p.1 U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hpU, hUcard]
    obtain ⟨A, hAL, h2⟩ := hcov (insert p.1 U) hinsQ hins_card
    obtain ⟨y, hy, z, hz, hyz, hyA, hzA⟩ := two_le_card_inter_iff.mp h2
    have hnot_both_U : ¬ (y ∈ U ∧ z ∈ U) := by
      rintro ⟨hyU, hzU⟩
      exact Nat.not_le_of_gt (huncov A hAL)
        (two_le_card_inter_iff.mpr ⟨y, hyU, z, hzU, hyz, hyA, hzA⟩)
    simp only [Finset.mem_insert] at hy hz
    have hpu : ∃ u ∈ U, p.1 ∈ A ∧ u ∈ A := by
      rcases hy with rfl | hyU
      · rcases hz with rfl | hzU
        · exact absurd rfl hyz
        · exact ⟨z, hzU, hyA, hzA⟩
      · rcases hz with rfl | hzU
        · exact ⟨y, hyU, hzA, hyA⟩
        · exact absurd ⟨hyU, hzU⟩ hnot_both_U
    rcases hpu with ⟨u, huU, hpA, huA⟩
    have hAneB : A ≠ B := fun h ↦ Finset.disjoint_left.mp hdisj_BU (h ▸ huA) huU
    obtain ⟨Xp, hXpL, hXp_ne, hpXp, hx₁Xp⟩ := hconn p.1 p.2
    have hpair_sub : ({B, Xp} : Finset (Finset V)) ⊆ lineNbhd L p.1 := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact mem_lineNbhd.mpr ⟨hBL, hpB⟩
      · exact mem_lineNbhd.mpr ⟨hXpL, hpXp⟩
    have hpair_eq : ({B, Xp} : Finset (Finset V)) = lineNbhd L p.1 :=
      Finset.eq_of_subset_of_card_le hpair_sub (by
        rw [Finset.card_pair hXp_ne.symm, ← lineDegree_def, hdeg2 p.1 p.2])
    have hA_nbhd : A ∈ lineNbhd L p.1 := mem_lineNbhd.mpr ⟨hAL, hpA⟩
    rw [← hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hA_nbhd
    have hAXp : A = Xp := hA_nbhd.resolve_left hAneB
    exact ⟨⟨u, huU⟩, Xp, hXpL, hXp_ne, hpXp, hx₁Xp, hAXp ▸ huA⟩
  choose f hf using hex_hit
  have hcard_lt : Fintype.card U < Fintype.card B' := by
    rw [Fintype.card_coe, Fintype.card_coe, hUcard]
    exact hB'_card
  obtain ⟨p₁, p₂, hpne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  obtain ⟨X₁, hX₁L, hX₁_ne, hp₁X₁, hx₁X₁, huX₁⟩ := hf p₁
  obtain ⟨X₂, hX₂L, _, hp₂X₂, hx₂X₂, huX₂⟩ := hf p₂
  have huX₂' : (f p₁).1 ∈ X₂ := hfeq ▸ huX₂
  have hx₁_ne_u : x₁ ≠ (f p₁).1 := fun h ↦ hx₁Q (h ▸ (Finset.mem_sdiff.mp (hUQ (f p₁).2)).1)
  have hXeq : X₁ = X₂ :=
    eq_of_mem_of_mem_of_pairwise_inter_le_one hlin hX₁L hX₂L hx₁_ne_u hx₁X₁ huX₁ hx₂X₂ huX₂'
  have hp₁₂ : p₁.1 ≠ p₂.1 := fun h ↦ hpne (Subtype.ext h)
  have hBeq : X₁ = B :=
    eq_of_mem_of_mem_of_pairwise_inter_le_one hlin hX₁L hBL hp₁₂ hp₁X₁ (hXeq ▸ hp₂X₂)
      (hB'B p₁.2) (hB'B p₂.2)
  exact hX₁_ne hBeq

/-- **External degree-2 contradiction at `2`-cover equality**: if `Q` (`|Q| ≥ 3`) has every pair
covered, `D ⊆ L` consists of lines disjoint from `Q` with `|L| ≤ |Q| + |D|`, every line in `L`
meets `Q` in at most `|Q| - 1` points, and `x₁ ∉ Q ∪ D.biUnion id` has degree at least `2`,
then `False`. -/
theorem false_of_twoCover_eq_external_deg_two {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {Q : Finset V} {D : Finset (Finset V)}
    (hQ3 : 3 ≤ Q.card)
    (hcov : ∀ S ⊆ Q, S.card = 2 → ∃ A ∈ L, 2 ≤ (S ∩ A).card)
    (hDL : D ⊆ L) (hD_disj : ∀ A ∈ D, Disjoint A Q)
    (hL_le : L.card ≤ Q.card + D.card)
    (hmaxQ : ∀ A ∈ L, (A ∩ Q).card ≤ Q.card - 1)
    {x₁ : V} (hx₁_not_Q : x₁ ∉ Q) (hx₁_not_D : x₁ ∉ D.biUnion id)
    (hx₁_deg : 2 ≤ lineDegree L x₁) :
    False := by
  let L' := restrictCover L Q
  have hL'_scov : IsSCover 2 Q L' := isSCover_restrictCover hlin hcov
  have hL'_max : ∀ B ∈ L', B.card ≤ Q.card - 1 := by
    intro B hB
    rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
    exact hmaxQ A hAL
  have hQ_le_L' : Q.card ≤ L'.card := twoCover_card_ge hQ3 rfl hL'_scov hL'_max
  have hL'_add_le : L'.card + D.card ≤ L.card := restrictCover_card_add_le hlin hDL hD_disj
  have hL'_eq : L'.card = Q.card := by omega
  have hpart_eq : (L.filter fun A ↦ 2 ≤ (A ∩ Q).card).card + D.card = L.card := by
    have hrc := restrictCover_card hlin Q
    dsimp only [L'] at hL'_eq
    omega
  have hdisj_FD : Disjoint (L.filter fun A ↦ 2 ≤ (A ∩ Q).card) D := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have h2 := (Finset.mem_filter.mp hA1).2
    have h0 : A ∩ Q = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hD_disj A hA2)
    rw [h0] at h2
    simp at h2
  have hunion_eq : (L.filter fun A ↦ 2 ≤ (A ∩ Q).card) ∪ D = L := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · exact (Finset.mem_filter.mp hA).1
      · exact hDL hA
    · rw [Finset.card_union_of_disjoint hdisj_FD, hpart_eq]
  have hmem_L' : ∀ A ∈ L, A ∉ D → A ∩ Q ∈ L' := by
    intro A hAL hAD
    have hmem_u : A ∈ (L.filter fun B ↦ 2 ≤ (B ∩ Q).card) ∪ D := hunion_eq.symm ▸ hAL
    have h2 : 2 ≤ (A ∩ Q).card :=
      (Finset.mem_filter.mp ((Finset.mem_union.mp hmem_u).resolve_right hAD)).2
    exact mem_restrictCover.mpr ⟨⟨A, hAL, rfl⟩, h2⟩
  obtain ⟨A, B, hAnb, hBnb, hAB⟩ := Finset.one_lt_card_iff.mp hx₁_deg
  obtain ⟨hAL, hx₁A⟩ := mem_lineNbhd.mp hAnb
  obtain ⟨hBL, hx₁B⟩ := mem_lineNbhd.mp hBnb
  have hAD : A ∉ D := fun h ↦ hx₁_not_D (Finset.mem_biUnion.mpr ⟨A, h, hx₁A⟩)
  have hBD : B ∉ D := fun h ↦ hx₁_not_D (Finset.mem_biUnion.mpr ⟨B, h, hx₁B⟩)
  have hAQ_L' : A ∩ Q ∈ L' := hmem_L' A hAL hAD
  have hBQ_L' : B ∩ Q ∈ L' := hmem_L' B hBL hBD
  have hAQ_ne_BQ : A ∩ Q ≠ B ∩ Q := by
    intro heq
    have hA_set : A ∈ ({C ∈ L | 2 ≤ (C ∩ Q).card} : Set (Finset V)) :=
      ⟨hAL, (mem_restrictCover.mp hAQ_L').2⟩
    have hB_set : B ∈ ({C ∈ L | 2 ≤ (C ∩ Q).card} : Set (Finset V)) :=
      ⟨hBL, (mem_restrictCover.mp hBQ_L').2⟩
    exact hAB (injOn_inter_of_pairwise_inter_le_one hlin Q hA_set hB_set heq)
  have hinter1 := twoCover_eq_imp_pairwise_inter hQ3 rfl hL'_scov hL'_max hL'_eq
    (A ∩ Q) hAQ_L' (B ∩ Q) hBQ_L' hAQ_ne_BQ
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((A ∩ Q) ∩ (B ∩ Q)).card)
  simp only [Finset.mem_inter] at hz
  have hx₁_ne_z : x₁ ≠ z := fun h ↦ hx₁_not_Q (h ▸ hz.1.2)
  exact hAB (eq_of_mem_of_mem_of_pairwise_inter_le_one hlin hAL hBL hx₁_ne_z
    hx₁A hz.1.1 hx₁B hz.2.1)

/-- If every vertex of `B ∈ L` has degree at least `2` and `D ⊆ L` consists of lines disjoint
from `B`, then `L.card ≥ B.card + 1 + D.card` and `L.card ≥ B.card + H.card + 1` where `H` is
the set of vertices in `B` of degree at least `3`. -/
theorem card_ge_of_min_deg_two {L D : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ C ∈ L, A ≠ C → (A ∩ C).card ≤ 1)
    {B : Finset V} (hBL : B ∈ L) (hB_ne : B.Nonempty) (hd2 : ∀ w ∈ B, 2 ≤ lineDegree L w)
    (hDL : D ⊆ L) (hD_disj : ∀ C ∈ D, Disjoint C B) :
    B.card + 1 + D.card ≤ L.card ∧
      B.card + (B.filter fun w ↦ 3 ≤ lineDegree L w).card + 1 ≤ L.card := by
  let S : Finset (Finset V) := B.biUnion fun w ↦ (lineNbhd L w).erase B
  have hB_not_S : B ∉ S := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨w, _, hw⟩
    exact (Finset.ne_of_mem_erase hw) rfl
  have hS_card : S.card = ∑ w ∈ B, (lineDegree L w - 1) := by
    rw [Finset.card_biUnion (pairwiseDisjoint_lineNbhd_erase hlin hBL)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.card_erase_of_mem (mem_lineNbhd.mpr ⟨hBL, hw⟩), lineDegree_def]
  have hinsert_sub : insert B S ⊆ L := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hBL
    · rcases Finset.mem_biUnion.mp hC with ⟨w, _, hw⟩
      exact (mem_lineNbhd.mp (Finset.mem_of_mem_erase hw)).1
  have hinsert_card : (insert B S).card = 1 + ∑ w ∈ B, (lineDegree L w - 1) := by
    rw [Finset.card_insert_of_notMem hB_not_S, hS_card, add_comm]
  have hsum1 : B.card ≤ ∑ w ∈ B, (lineDegree L w - 1) := by
    calc Finset.card B = ∑ _ ∈ B, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ w ∈ B, (lineDegree L w - 1) := Finset.sum_le_sum fun w hw ↦ by
          have := hd2 w hw; omega
  have hdisj_D : Disjoint (insert B S) D := by
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    have hdisj := hD_disj C hC2
    rw [Finset.disjoint_left] at hdisj
    rcases Finset.mem_insert.mp hC1 with hCB | hC1
    · subst hCB
      rcases hB_ne with ⟨w, hw⟩
      exact hdisj hw hw
    · rcases Finset.mem_biUnion.mp hC1 with ⟨w, hwB, hwC⟩
      exact hdisj (mem_lineNbhd.mp (Finset.mem_of_mem_erase hwC)).2 hwB
  have hpart1 : B.card + 1 + D.card ≤ L.card := by
    have hunion_sub : insert B S ∪ D ⊆ L := Finset.union_subset hinsert_sub hDL
    have hcard_u := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_D, hinsert_card] at hcard_u
    omega
  let H := B.filter fun w ↦ 3 ≤ lineDegree L w
  have hsum2 : B.card + H.card ≤ ∑ w ∈ B, (lineDegree L w - 1) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not B (fun w ↦ 3 ≤ lineDegree L w)
      (fun w ↦ lineDegree L w - 1)
    have h1 : 2 * H.card ≤ ∑ w ∈ H, (lineDegree L w - 1) := by
      calc 2 * H.card = ∑ _ ∈ H, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ H, (lineDegree L w - 1) := Finset.sum_le_sum fun w hw ↦ by
            have := (Finset.mem_filter.mp hw).2; omega
    have h2 : (B.filter fun w ↦ ¬ 3 ≤ lineDegree L w).card ≤
        ∑ w ∈ B.filter fun w ↦ ¬ 3 ≤ lineDegree L w, (lineDegree L w - 1) := by
      calc (B.filter fun w ↦ ¬ 3 ≤ lineDegree L w).card
          = ∑ _ ∈ B.filter fun w ↦ ¬ 3 ≤ lineDegree L w, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ w ∈ B.filter fun w ↦ ¬ 3 ≤ lineDegree L w, (lineDegree L w - 1) :=
              Finset.sum_le_sum fun w hw ↦ by
                have := hd2 w (Finset.mem_filter.mp hw).1; omega
    have hcard_split : H.card + (B.filter fun w ↦ ¬ 3 ≤ lineDegree L w).card = B.card := by
      have hs := Finset.sum_filter_add_sum_filter_not B (fun w ↦ 3 ≤ lineDegree L w) (fun _ ↦ 1)
      simpa using hs
    dsimp only [H] at h1 hcard_split ⊢
    omega
  have hpart2 : B.card + H.card + 1 ≤ L.card := by
    have hcard_i := Finset.card_le_card hinsert_sub
    rw [hinsert_card] at hcard_i
    omega
  exact ⟨hpart1, hpart2⟩

/-- When `A₁ ∈ L` has minimum degree at least `2` and `X \ A₁` contains an uncovered `(s - 1)`-set,
pigeonhole produces `x₁ ∈ X \ A₁` and `B'_{x₁} ⊆ A₁` of degree-`2` vertices joined to `x₁` such
that `A₁.card ≤ (B'_{x₁}.card + H.card) * (s - 1)` and `2 ≤ lineDegree L x₁` (when
`2 ≤ B'_{x₁}.card`). -/
theorem exists_x1_deg2_slice {s : ℕ} (hs : 3 ≤ s) {X : Finset V} {L : Finset (Finset V)}
    (hL : IsSCover s X L) {A₁ : Finset V} (hA₁ : A₁ ∈ L)
    (hd2 : ∀ w ∈ A₁, 2 ≤ lineDegree L w)
    (huncov : ∃ S₀ ⊆ X \ A₁, S₀.card = s - 1 ∧ ∀ A ∈ L, ¬ 2 ≤ (S₀ ∩ A).card) :
    ∃ x₁ ∈ X \ A₁, ∃ B' ⊆ A₁,
      A₁.card ≤ (B'.card + (A₁.filter fun w ↦ 3 ≤ lineDegree L w).card) * (s - 1) ∧
      (2 ≤ B'.card → 2 ≤ lineDegree L x₁) ∧
      (∀ p ∈ B', lineDegree L p = 2) ∧
      (∀ p ∈ B', ∃ A ∈ L, A ≠ A₁ ∧ p ∈ A ∧ x₁ ∈ A) := by
  classical
  obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_uncov⟩ := huncov
  let Bx : V → Finset V := fun x ↦ A₁.filter fun p ↦ IsCoveredPair L p x
  have hA₁_cov : A₁ ⊆ S₀.biUnion Bx := by
    intro p hpA₁
    have hpS₀ : p ∉ S₀ := fun h ↦ (Finset.mem_sdiff.mp (hS₀_sub h)).2 hpA₁
    have hinsX : insert p S₀ ⊆ X :=
      Finset.insert_subset (hL.1 A₁ hA₁ hpA₁) (hS₀_sub.trans Finset.sdiff_subset)
    have hins_card : (insert p S₀).card = s := by
      rw [Finset.card_insert_of_notMem hpS₀, hS₀_card]
      omega
    obtain ⟨A, hAL, h2⟩ := hL.2.2 (insert p S₀) hinsX hins_card
    obtain ⟨y, hy, z, hz, hyz, hyA, hzA⟩ := two_le_card_inter_iff.mp h2
    have hnot_both : ¬ (y ∈ S₀ ∧ z ∈ S₀) := by
      rintro ⟨hyS, hzS⟩
      exact hS₀_uncov A hAL (two_le_card_inter_iff.mpr ⟨y, hyS, z, hzS, hyz, hyA, hzA⟩)
    simp only [Finset.mem_insert] at hy hz
    rw [Finset.mem_biUnion]
    rcases hy with rfl | hyS
    · rcases hz with rfl | hzS
      · exact absurd rfl hyz
      · exact ⟨z, hzS, Finset.mem_filter.mpr ⟨hpA₁, ⟨A, hAL, hyA, hzA⟩⟩⟩
    · rcases hz with rfl | hzS
      · exact ⟨y, hyS, Finset.mem_filter.mpr ⟨hpA₁, ⟨A, hAL, hzA, hyA⟩⟩⟩
      · exact absurd ⟨hyS, hzS⟩ hnot_both
  have hsum_le : A₁.card ≤ ∑ x ∈ S₀, (Bx x).card :=
    (Finset.card_le_card hA₁_cov).trans Finset.card_biUnion_le
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₁, hx₁S₀, hx₁_max⟩ := Finset.exists_max_image S₀ (fun x ↦ (Bx x).card) hS₀_ne
  have hBx₁_ge : A₁.card ≤ (Bx x₁).card * (s - 1) := by
    calc Finset.card A₁ ≤ ∑ x ∈ S₀, (Bx x).card := hsum_le
      _ ≤ ∑ _ ∈ S₀, (Bx x₁).card := Finset.sum_le_sum fun x hx ↦ hx₁_max x hx
      _ = S₀.card * (Bx x₁).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = (Bx x₁).card * (s - 1) := by rw [hS₀_card, mul_comm]
  have hx₁_diff : x₁ ∈ X \ A₁ := hS₀_sub hx₁S₀
  have hx₁_not_A₁ : x₁ ∉ A₁ := (Finset.mem_sdiff.mp hx₁_diff).2
  let B' := (Bx x₁).filter fun p ↦ lineDegree L p = 2
  let H := A₁.filter fun w ↦ 3 ≤ lineDegree L w
  have hBx_sub : Bx x₁ ⊆ B' ∪ H := by
    intro p hp
    have hpA₁ : p ∈ A₁ := (Finset.mem_filter.mp hp).1
    have hd := hd2 p hpA₁
    by_cases h2 : lineDegree L p = 2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, h2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpA₁, by omega⟩))
  have hBx_card : (Bx x₁).card ≤ B'.card + H.card :=
    (Finset.card_le_card hBx_sub).trans (Finset.card_union_le _ _)
  have hconn : ∀ p ∈ B', ∃ A ∈ L, A ≠ A₁ ∧ p ∈ A ∧ x₁ ∈ A := by
    intro p hp
    have hpBx : p ∈ Bx x₁ := (Finset.mem_filter.mp hp).1
    obtain ⟨A, hAL, hpA, hx₁A⟩ := (Finset.mem_filter.mp hpBx).2
    exact ⟨A, hAL, fun h ↦ hx₁_not_A₁ (h ▸ hx₁A), hpA, hx₁A⟩
  have hdeg_x₁ : 2 ≤ B'.card → 2 ≤ lineDegree L x₁ := by
    intro hB'2
    obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂⟩ := Finset.one_lt_card_iff.mp hB'2
    obtain ⟨C₁, hC₁L, hC₁_ne, hp₁C₁, hx₁C₁⟩ := hconn p₁ hp₁
    obtain ⟨C₂, hC₂L, _, hp₂C₂, hx₁C₂⟩ := hconn p₂ hp₂
    have hp₁A₁ : p₁ ∈ A₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
    have hp₂A₁ : p₂ ∈ A₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
    have hCne : C₁ ≠ C₂ := by
      intro h
      have hC₁A₁ : C₁ = A₁ := eq_of_mem_of_mem_of_pairwise_inter_le_one hL.2.1 hC₁L hA₁ hp₁₂
        hp₁C₁ (h ▸ hp₂C₂) hp₁A₁ hp₂A₁
      exact hC₁_ne hC₁A₁
    have hsub_nbhd : ({C₁, C₂} : Finset (Finset V)) ⊆ lineNbhd L x₁ := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact mem_lineNbhd.mpr ⟨hC₁L, hx₁C₁⟩
      · exact mem_lineNbhd.mpr ⟨hC₂L, hx₁C₂⟩
    calc 2 = ({C₁, C₂} : Finset (Finset V)).card := (Finset.card_pair hCne).symm
      _ ≤ (lineNbhd L x₁).card := Finset.card_le_card hsub_nbhd
  have hB'_sub_A₁ : B' ⊆ A₁ := fun p hp ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  refine ⟨x₁, hx₁_diff, B', hB'_sub_A₁, ?_, hdeg_x₁, ?_, hconn⟩
  · exact le_trans hBx₁_ge (Nat.mul_le_mul_right _ hBx_card)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

/-- If `B ∈ L` (`B ⊆ X`) and there is an uncovered `(s - 1)`-subset of `X \ B`, then every vertex
of `B` has degree at least `2`. -/
theorem min_deg_two_of_uncov_sdiff {s : ℕ} (hs : 2 ≤ s) {X : Finset V}
    {L : Finset (Finset V)} (hL : IsSCover s X L) {B : Finset V} (hBL : B ∈ L) (hBX : B ⊆ X)
    (huncov : ∃ S₀ ⊆ X \ B, S₀.card = s - 1 ∧ ∀ A ∈ L, ¬ 2 ≤ (S₀ ∩ A).card) :
    ∀ w ∈ B, 2 ≤ lineDegree L w := by
  intro w hwB
  by_contra hlt2
  have hdeg1 : lineDegree L w = 1 := by
    have hpos : 1 ≤ lineDegree L w := Finset.card_pos.mpr ⟨B, mem_lineNbhd.mpr ⟨hBL, hwB⟩⟩
    omega
  have hnbhd_eq : lineNbhd L w = {B} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_lineNbhd.mpr ⟨hBL, hwB⟩))
      (by rw [Finset.card_singleton, ← lineDegree_def, hdeg1])).symm
  obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_uncov⟩ := huncov
  have hwS₀ : w ∉ S₀ := fun h ↦ (Finset.mem_sdiff.mp (hS₀_sub h)).2 hwB
  have hinsX : insert w S₀ ⊆ X := Finset.insert_subset (hBX hwB) (hS₀_sub.trans Finset.sdiff_subset)
  have hins_card : (insert w S₀).card = s := by
    rw [Finset.card_insert_of_notMem hwS₀, hS₀_card]
    omega
  obtain ⟨A, hAL, h2⟩ := hL.2.2 (insert w S₀) hinsX hins_card
  obtain ⟨y, hy, z, hz, hyz, hyA, hzA⟩ := two_le_card_inter_iff.mp h2
  have hnot_both : ¬ (y ∈ S₀ ∧ z ∈ S₀) := by
    rintro ⟨hyS, hzS⟩
    exact hS₀_uncov A hAL (two_le_card_inter_iff.mpr ⟨y, hyS, z, hzS, hyz, hyA, hzA⟩)
  simp only [Finset.mem_insert] at hy hz
  have hwu : ∃ u ∈ S₀, w ∈ A ∧ u ∈ A := by
    rcases hy with rfl | hyS
    · rcases hz with rfl | hzS
      · exact absurd rfl hyz
      · exact ⟨z, hzS, hyA, hzA⟩
    · rcases hz with rfl | hzS
      · exact ⟨y, hyS, hzA, hyA⟩
      · exact absurd ⟨hyS, hzS⟩ hnot_both
  rcases hwu with ⟨u, huS₀, hwA, huA⟩
  have hA_nbhd : A ∈ lineNbhd L w := mem_lineNbhd.mpr ⟨hAL, hwA⟩
  rw [hnbhd_eq, Finset.mem_singleton] at hA_nbhd
  exact (Finset.mem_sdiff.mp (hS₀_sub huS₀)).2 (hA_nbhd ▸ huA)

/-- Matching and degree-2 propagation step for Case 5.2.2 (`scover.tex` lines 610–612): given a
large degree-`2` slice `B'_{x₁}` joined to `x₁` via distinct lines `Xv v` and a line `B_k ⊆ Q` of
minimum degree `2`, maximum degree `≤ s`, and at most `s - 1` vertices of degree `≥ 3`, all
`(s - (k + 1))`-subsets of `Q \ (B_k ∪ {x₁})` are covered. -/
theorem step_matching_deg_two_sdiff {s k : ℕ} (hs : 4 ≤ s) (hk : 1 ≤ k) (hks : k < s - 2)
    {L : Finset (Finset V)} (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {Q B_k B'x₁ : Finset V} {x₁ : V} (hx₁Q : x₁ ∉ Q)
    (hB'x₁_card : 2 * s ^ 2 < B'x₁.card)
    (Xv : V → Finset V) (hXv_mem : ∀ v ∈ B'x₁, Xv v ∈ L) (hXv_x₁ : ∀ v ∈ B'x₁, x₁ ∈ Xv v)
    (hXv_inj : (B'x₁ : Set V).InjOn Xv)
    (hBkL : B_k ∈ L) (hBkQ : B_k ⊆ Q)
    (hcov_Q : ∀ S ⊆ Q, S.card = s - k → ∃ A ∈ L, 2 ≤ (S ∩ A).card)
    (hd2_Bk : ∀ w ∈ B_k, 2 ≤ lineDegree L w)
    (hH_Bk : (B_k.filter fun w ↦ 3 ≤ lineDegree L w).card ≤ s - 1)
    (hmax_deg_Bk : ∀ w ∈ B_k, lineDegree L w ≤ s)
    (hdisj_small : (B'x₁.filter fun v ↦ Disjoint (Xv v) B_k).card ≤ s - 1) :
    ∀ U ⊆ Q \ (B_k ∪ {x₁}), U.card = s - (k + 1) → ∃ A ∈ L, 2 ≤ (U ∩ A).card := by
  classical
  let Good := B'x₁.filter fun v ↦ ¬ Disjoint (Xv v) B_k
  have hGood_card : B'x₁.card - (s - 1) ≤ Good.card := by
    have hsum := Finset.sum_filter_add_sum_filter_not B'x₁
      (fun v ↦ Disjoint (Xv v) B_k) (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    dsimp only [Good]
    omega
  have hex_hit : ∀ v : Good, ∃ b ∈ B_k, b ∈ Xv v.1 := by
    intro v
    have hnd := (Finset.mem_filter.mp v.2).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨b, hbv, hbk⟩
    exact ⟨b, hbk, hbv⟩
  choose h_sub hh_Bk hh_Xv using hex_hit
  let h : V → V := fun v ↦ if hv : v ∈ Good then h_sub ⟨v, hv⟩ else x₁
  have hh_mem_Bk : ∀ v ∈ Good, h v ∈ B_k := fun v hv ↦ by simp [h, hv, hh_Bk]
  have hh_mem_Xv : ∀ v ∈ Good, h v ∈ Xv v := fun v hv ↦ by
    have heq : h v = h_sub ⟨v, hv⟩ := dite_eq_left hv
    rw [heq]
    exact hh_Xv ⟨v, hv⟩
  have hex_rep : ∀ b : Good.image h, ∃ v ∈ Good, h v = b.1 :=
    fun b ↦ Finset.mem_image.mp b.2
  choose g hg_Good hgh using hex_rep
  let Good' : Finset V := (Good.image h).attach.image g
  have hGood'_sub : Good' ⊆ Good := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
    exact hg_Good b
  have hh_inj : (Good' : Set V).InjOn h := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases Finset.mem_image.mp hv₁ with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨b₂, _, rfl⟩
    have hb : b₁ = b₂ := Subtype.ext (by rw [← hgh b₁, ← hgh b₂, heq])
    rw [hb]
  have hGood'_card : (Good.image h).card = Good'.card := by
    rw [← Finset.card_attach (s := Good.image h), Finset.card_image_of_injOn]
    intro b₁ _ b₂ _ heq
    exact Subtype.ext (by rw [← hgh b₁, ← hgh b₂, heq])
  have hfiber_le : ∀ b ∈ Good.image h, (Good.filter fun v ↦ h v = b).card ≤ s := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v₀, hv₀, rfl⟩
    have hbBk : h v₀ ∈ B_k := hh_mem_Bk v₀ hv₀
    have himg_sub : (Good.filter fun v ↦ h v = h v₀).image Xv ⊆ lineNbhd L (h v₀) := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
      have hvG : v ∈ Good := (Finset.mem_filter.mp hv).1
      have hveq : h v = h v₀ := (Finset.mem_filter.mp hv).2
      exact mem_lineNbhd.mpr ⟨hXv_mem v (Finset.mem_filter.mp hvG).1, hveq ▸ hh_mem_Xv v hvG⟩
    calc (Good.filter fun v ↦ h v = h v₀).card
        = ((Good.filter fun v ↦ h v = h v₀).image Xv).card := by
            rw [Finset.card_image_of_injOn]
            exact hXv_inj.mono fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      _ ≤ (lineNbhd L (h v₀)).card := Finset.card_le_card himg_sub
      _ ≤ s := hmax_deg_Bk (h v₀) hbBk
  have hGood_le_Good' : Good.card ≤ Good'.card * s := by
    have hpart : Good = (Good.image h).biUnion fun b ↦ Good.filter fun v ↦ h v = b := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hv ↦ ⟨h v, ⟨v, hv, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
    calc Good.card = ((Good.image h).biUnion fun b ↦ Good.filter fun v ↦ h v = b).card := by
            rw [← hpart]
      _ ≤ ∑ b ∈ Good.image h, (Good.filter fun v ↦ h v = b).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Good.image h, s := Finset.sum_le_sum hfiber_le
      _ = Good'.card * s := by rw [Finset.sum_const, smul_eq_mul, hGood'_card]
  let Good'' := Good'.filter fun v ↦ lineDegree L (h v) = 2
  have hGood''_card : Good'.card - (s - 1) ≤ Good''.card := by
    let Bad := Good'.filter fun v ↦ ¬ lineDegree L (h v) = 2
    have himg_H : Bad.image h ⊆ B_k.filter fun w ↦ 3 ≤ lineDegree L w := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      have hvG' : v ∈ Good' := (Finset.mem_filter.mp hv).1
      have hne2 : lineDegree L (h v) ≠ 2 := (Finset.mem_filter.mp hv).2
      have hBk_v : h v ∈ B_k := hh_mem_Bk v (hGood'_sub hvG')
      have h2 := hd2_Bk (h v) hBk_v
      exact Finset.mem_filter.mpr ⟨hBk_v, by omega⟩
    have hBad_le : Bad.card ≤ s - 1 := by
      rw [← Finset.card_image_of_injOn (hh_inj.mono (Finset.filter_subset _ _))]
      exact (Finset.card_le_card himg_H).trans hH_Bk
    have hsum := Finset.sum_filter_add_sum_filter_not Good'
      (fun v ↦ lineDegree L (h v) = 2) (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    dsimp only [Good'', Bad] at hBad_le ⊢
    omega
  let B' := Good''.image h
  have hB'_card : s - (k + 1) < B'.card := by
    have hinj'' : (Good'' : Set V).InjOn h := hh_inj.mono (Finset.filter_subset _ _)
    rw [Finset.card_image_of_injOn hinj'']
    have h1 : 2 * s ^ 2 + 1 - (s - 1) ≤ Good'.card * s := by omega
    have h2 : 2 * s - 1 ≤ Good'.card := by
      by_contra hlt
      have : Good'.card ≤ 2 * s - 2 := by omega
      have : Good'.card * s ≤ (2 * s - 2) * s := Nat.mul_le_mul_right s this
      have : (2 * s - 2) * s + 2 * s = 2 * s ^ 2 := by
        zify [show 2 ≤ 2 * s by omega]; ring
      omega
    omega
  refine covered_sdiff_of_deg_two_matching hlin ?_ hBkL hBkQ ?_ hB'_card hx₁Q ?_ ?_
  · intro S hS hScard
    have : s - (k + 1) + 1 = s - k := by omega
    rw [this] at hScard
    exact hcov_Q S hS hScard
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    have hvG' := (Finset.mem_filter.mp hv).1
    exact hh_mem_Bk _ (hGood'_sub hvG')
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    have hvG' := (Finset.mem_filter.mp hv).1
    have hvB'x₁ := (Finset.mem_filter.mp (hGood'_sub hvG')).1
    refine ⟨Xv v, hXv_mem v hvB'x₁, ?_, hh_mem_Xv v (hGood'_sub hvG'), hXv_x₁ v hvB'x₁⟩
    intro heq
    exact hx₁Q (hBkQ (heq ▸ hXv_x₁ v hvB'x₁))

/-- Iterative matching/peeling induction for Case 5.2.2 (`scover.tex` lines 608–655): starting
from `D = {A₁}` (`k = 1`) and inducting up to `k = s - 2`, if `D` consists of `k` pairwise
disjoint lines of size `ℓ` in `X \ {x₁}` containing `A₁` and every `(s - k)`-subset of
`X \ (D.biUnion id ∪ {x₁})` is covered, then `ℓ + s - 1 + r ≤ L.card`. -/
theorem case52_induction {s n₀ n ℓ r : ℕ} (hs : 4 ≤ s)
    (hind : ∀ s', 2 ≤ s' → s' ≤ s - 1 → IndHyp.{u} s' n₀)
    (hn_ge_sn0 : s * n₀ + s ≤ n)
    {X : Finset V} (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    (hqr : n - 1 = (s - 1) * ℓ + r) (hr : r = 0 ∨ r = 1) (hℓ_ge3 : 3 ≤ ℓ)
    {A₁ B'x₁ : Finset V} (hA₁L : A₁ ∈ L) (hA₁_card : A₁.card = ℓ)
    (hd2_A₁ : ∀ w ∈ A₁, 2 ≤ lineDegree L w)
    {x₁ : V} (hx₁X : x₁ ∈ X) (hx₁_deg2 : 2 ≤ lineDegree L x₁)
    (hB'x₁_card : 2 * s ^ 2 < B'x₁.card)
    (Xv : V → Finset V) (hXv_mem : ∀ v ∈ B'x₁, Xv v ∈ L) (hXv_x₁ : ∀ v ∈ B'x₁, x₁ ∈ Xv v)
    (hXv_inj : (B'x₁ : Set V).InjOn Xv) :
    ∀ k, 1 ≤ k → k ≤ s - 2 →
      ∀ D : Finset (Finset V), D ⊆ L → D.card = k → A₁ ∈ D →
        (D : Set (Finset V)).PairwiseDisjoint id →
        (∀ B ∈ D, B.card = ℓ) →
        (∀ B ∈ D, Disjoint B {x₁}) →
        (∀ S ⊆ X \ (D.biUnion id ∪ {x₁}), S.card = s - k → ∃ A ∈ L, 2 ≤ (S ∩ A).card) →
        ℓ + s - 1 + r ≤ L.card := by
  classical
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hline_le_ell : ∀ A ∈ L, A.card ≤ ℓ := by
    intro A hAL
    have h1 := (le_div_iff₀ hs1_pos).mp (hmax A hAL)
    have hcast : ((A.card * (s - 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)]; exact h1
    have hnat : A.card * (s - 1) ≤ n - 1 := by exact_mod_cast hcast
    by_contra hgt
    have h1' : (ℓ + 1) * (s - 1) ≤ A.card * (s - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2' : (ℓ + 1) * (s - 1) = (s - 1) * ℓ + (s - 1) := by ring
    omega
  have hQ_props : ∀ k, k ≤ s - 2 → ∀ D : Finset (Finset V),
      D ⊆ L → D.card = k → (D : Set (Finset V)).PairwiseDisjoint id →
      (∀ B ∈ D, B.card = ℓ) → (∀ B ∈ D, Disjoint B {x₁}) →
      let Q := X \ (D.biUnion id ∪ {x₁})
      Q.card = (s - k - 1) * ℓ + r ∧ (∀ B ∈ D, Disjoint B Q) ∧
        x₁ ∉ Q ∧ x₁ ∉ D.biUnion id := by
    intro k hk D hDL hDcard hDdisj hBcard hBx₁ Q
    have hD_biUnion_card : (D.biUnion id).card = k * ℓ := by
      rw [Finset.card_biUnion hDdisj, ← hDcard]
      simp_rw [id_eq]
      rw [Finset.sum_congr rfl fun B hB ↦ hBcard B hB, Finset.sum_const, smul_eq_mul]
    have hD_sub_X : D.biUnion id ∪ {x₁} ⊆ X := by
      refine Finset.union_subset ?_ (Finset.singleton_subset_iff.mpr hx₁X)
      intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨B, hBD, hzB⟩
      exact hL.1 B (hDL hBD) hzB
    have hD_disj_x₁ : Disjoint (D.biUnion id) {x₁} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz1 with ⟨B, hBD, hzB⟩
      exact Finset.disjoint_left.mp (hBx₁ B hBD) hzB hz2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : Q.card = n - (k * ℓ + 1) := by
        rw [Finset.card_sdiff_of_subset hD_sub_X, Finset.card_union_of_disjoint hD_disj_x₁,
          hD_biUnion_card, Finset.card_singleton, hn]
      have hmul : (s - 1) * ℓ = (s - k - 1) * ℓ + k * ℓ := by
        have hsk1 : s - 1 = (s - k - 1) + k := by omega
        rw [hsk1, Nat.add_mul]
      omega
    · intro B hBD; rw [Finset.disjoint_left]; intro z hzB hzQ
      exact (Finset.mem_sdiff.mp hzQ).2
        (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨B, hBD, hzB⟩)))
    · exact fun h ↦ (Finset.mem_sdiff.mp h).2
        (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self x₁)))
    · exact fun h ↦ Finset.disjoint_left.mp hD_disj_x₁ h (Finset.mem_singleton_self x₁)
  have hback : ∀ d, d ≤ s - 3 →
      ∀ D : Finset (Finset V), D ⊆ L → D.card = s - 2 - d → A₁ ∈ D →
        (D : Set (Finset V)).PairwiseDisjoint id →
        (∀ B ∈ D, B.card = ℓ) →
        (∀ B ∈ D, Disjoint B {x₁}) →
        (∀ S ⊆ X \ (D.biUnion id ∪ {x₁}), S.card = s - (s - 2 - d) → ∃ A ∈ L, 2 ≤ (S ∩ A).card) →
        ℓ + s - 1 + r ≤ L.card := by
    intro d hd
    induction d with
    | zero =>
      intro D hDL hDcard hA₁D hDdisj hBcard hBx₁ hcov
      simp only [Nat.sub_zero] at hDcard hcov
      let Q := X \ (D.biUnion id ∪ {x₁})
      obtain ⟨hQ_card0, hD_disj_Q, hx₁_not_Q, hx₁_not_D⟩ :=
        hQ_props (s - 2) le_rfl D hDL hDcard hDdisj hBcard hBx₁
      have hQ_card : Q.card = ℓ + r := by
        have h1 : s - (s - 2) - 1 = 1 := by omega
        change (X \ (D.biUnion id ∪ {x₁})).card = (s - (s - 2) - 1) * ℓ + r at hQ_card0
        rw [h1, one_mul] at hQ_card0
        exact hQ_card0
      have hsk2 : s - (s - 2) = 2 := by omega
      rw [hsk2] at hcov
      rcases hr with rfl | rfl
      · by_cases hQL : Q ∈ L
        · let D' := insert Q (D.erase A₁)
          have hQ_not_D : Q ∉ D := fun h ↦ by
            have := hD_disj_Q Q h; rw [Finset.disjoint_self_iff_empty] at this
            rw [this, Finset.card_empty] at hQ_card; omega
          have hD'_card : D'.card = s - 2 := by
            dsimp only [D']
            rw [Finset.card_insert_of_notMem (fun h ↦ hQ_not_D (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hA₁D, hDcard]; omega
          have hD'_disj : ∀ C ∈ D', Disjoint C A₁ := by
            intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC
            · exact (hD_disj_Q A₁ hA₁D).symm
            · exact hDdisj (Finset.mem_of_mem_erase hC) hA₁D (Finset.ne_of_mem_erase hC)
          have hL_ge := (card_ge_of_min_deg_two hL.2.1 hA₁L (Finset.card_pos.mp (by omega))
            hd2_A₁ (Finset.insert_subset hQL ((Finset.erase_subset _ _).trans hDL)) hD'_disj).1
          rw [hA₁_card, hD'_card] at hL_ge
          omega
        · by_contra hL_lt
          exact false_of_twoCover_eq_external_deg_two hL.2.1 (by rw [hQ_card]; omega)
            hcov hDL hD_disj_Q (by rw [hQ_card, hDcard]; omega)
            (fun A hAL ↦ by
              change (A ∩ Q).card ≤ Q.card - 1
              have hle_l := hline_le_ell A hAL
              have hle_a := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := Q))
              by_cases heq : (A ∩ Q).card = ℓ
              · have hAQ : A ∩ Q = Q :=
                  Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                have hA_eq : A = Q := (Finset.eq_of_subset_of_card_le
                  (fun z hz ↦ by
                    have hz' : z ∈ A ∩ Q := hAQ.symm ▸ hz
                    exact (Finset.mem_inter.mp hz').1)
                  (by omega)).symm
                exact absurd (hA_eq ▸ hAL) hQL
              · omega)
            hx₁_not_Q hx₁_not_D hx₁_deg2
      · by_contra hL_lt
        exact false_of_twoCover_eq_external_deg_two hL.2.1 (by rw [hQ_card]; omega)
          hcov hDL hD_disj_Q (by rw [hQ_card, hDcard]; omega)
          (fun A hAL ↦ by
            change (A ∩ Q).card ≤ Q.card - 1
            have hle_l := hline_le_ell A hAL
            have hle_a := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := Q))
            omega)
          hx₁_not_Q hx₁_not_D hx₁_deg2
    | succ d ih_d =>
      intro D hDL hDcard hA₁D hDdisj hBcard hBx₁ hcov
      let k := s - 2 - (d + 1)
      have hk1 : 1 ≤ k := by omega
      have hks : k < s - 2 := by omega
      have hk_eq : k + 1 = s - 2 - d := by omega
      let Q := X \ (D.biUnion id ∪ {x₁})
      obtain ⟨hQ_card, hD_disj_Q, hx₁_not_Q, _⟩ :=
        hQ_props k (by omega) D hDL hDcard hDdisj hBcard hBx₁
      by_cases hex_ell : ∃ Bk ∈ L, ℓ ≤ (Bk ∩ Q).card
      · obtain ⟨Bk, hBkL, hBkQ_card⟩ := hex_ell
        have hBk_le := hline_le_ell Bk hBkL
        have hBk_sub_Q : Bk ⊆ Q := by
          have heq : Bk ∩ Q = Bk :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          rw [← heq]; exact Finset.inter_subset_right
        have hBk_card : Bk.card = ℓ := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Bk) (s₂ := Q)); omega
        have hBk_not_D : Bk ∉ D := fun h ↦ by
          have h0 := hD_disj_Q Bk h; rw [Finset.disjoint_left] at h0
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < Bk.card)
          exact h0 hz (hBk_sub_Q hz)
        have hQ'_biUnion : (insert Bk D).biUnion id = Bk ∪ D.biUnion id := by
          ext z; simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq, Finset.mem_union]
          exact ⟨fun ⟨B, hB, hz⟩ ↦ hB.elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr ⟨B, h, hz⟩),
            fun hz ↦ hz.elim (fun h ↦ ⟨Bk, Or.inl rfl, h⟩) (fun ⟨B, hB, h⟩ ↦ ⟨B, Or.inr hB, h⟩)⟩
        have hstep_ih :
            (∀ S ⊆ X \ ((insert Bk D).biUnion id ∪ {x₁}), S.card = s - (k + 1) →
              ∃ A ∈ L, 2 ≤ (S ∩ A).card) → ℓ + s - 1 + r ≤ L.card := by
          intro hcov'
          refine ih_d (by omega) (insert Bk D) (Finset.insert_subset hBkL hDL)
            (by rw [Finset.card_insert_of_notMem hBk_not_D, hDcard, hk_eq])
            (Finset.mem_insert_of_mem hA₁D) ?_ ?_ ?_ (by rw [← hk_eq]; exact hcov')
          · rw [Finset.coe_insert]
            exact hDdisj.insert fun B hBD _ ↦ (hD_disj_Q B hBD).symm.mono_left hBk_sub_Q
          · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB
            · exact hBk_card
            · exact hBcard B hB
          · intro B hB; rcases Finset.mem_insert.mp hB with rfl | hB
            · exact Finset.disjoint_singleton_right.mpr fun h ↦ hx₁_not_Q (hBk_sub_Q h)
            · exact hBx₁ B hB
        by_cases hmin_deg2 : ∀ w ∈ Bk, 2 ≤ lineDegree L w
        · by_cases hH_gt : s ≤ (Bk.filter fun w ↦ 3 ≤ lineDegree L w).card
          · have hL_ge := (card_ge_of_min_deg_two hL.2.1 hBkL (Finset.card_pos.mp (by omega))
              hmin_deg2 (Finset.empty_subset L) (by simp)).2; omega
          by_cases hmax_deg : ∃ w₀ ∈ Bk, s + 1 ≤ lineDegree L w₀
          · obtain ⟨w₀, hw₀Bk, hdw₀⟩ := hmax_deg
            let S := Bk.biUnion fun w ↦ (lineNbhd L w).erase Bk
            have hBk_not_S : Bk ∉ S := fun hmem ↦ by
              rcases Finset.mem_biUnion.mp hmem with ⟨w, _, hw⟩
              exact (Finset.ne_of_mem_erase hw) rfl
            have hS_card : S.card = ∑ w ∈ Bk, (lineDegree L w - 1) := by
              rw [Finset.card_biUnion (pairwiseDisjoint_lineNbhd_erase hL.2.1 hBkL)]
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [Finset.card_erase_of_mem (mem_lineNbhd.mpr ⟨hBkL, hw⟩)]; rfl
            have hsum_ge : (Bk.card - 1) + s ≤ ∑ w ∈ Bk, (lineDegree L w - 1) := by
              rw [← Finset.add_sum_erase Bk _ hw₀Bk]
              have hrest : (Bk.erase w₀).card ≤ ∑ w ∈ Bk.erase w₀, (lineDegree L w - 1) := by
                calc (Bk.erase w₀).card = ∑ _ ∈ Bk.erase w₀, 1 := by
                        rw [Finset.sum_const, smul_eq_mul, mul_one]
                  _ ≤ ∑ w ∈ Bk.erase w₀, (lineDegree L w - 1) := Finset.sum_le_sum fun w hw ↦ by
                      have := hmin_deg2 w (Finset.mem_of_mem_erase hw); omega
              rw [Finset.card_erase_of_mem hw₀Bk] at hrest; omega
            have hins_sub : insert Bk S ⊆ L := fun C hC ↦ by
              rcases Finset.mem_insert.mp hC with rfl | hC
              · exact hBkL
              · rcases Finset.mem_biUnion.mp hC with ⟨w, _, hw⟩
                exact (mem_lineNbhd.mp (Finset.mem_of_mem_erase hw)).1
            have hcard_i := Finset.card_le_card hins_sub
            rw [Finset.card_insert_of_notMem hBk_not_S, hS_card] at hcard_i; omega
          by_cases hdisj_gt : s ≤ (B'x₁.filter fun v ↦ Disjoint (Xv v) Bk).card
          · let Ddisj := (B'x₁.filter fun v ↦ Disjoint (Xv v) Bk).image Xv
            have hDdisj_card : s ≤ Ddisj.card := by
              rw [Finset.card_image_of_injOn (hXv_inj.mono (Finset.filter_subset _ _))]
              exact hdisj_gt
            have hDdisj_sub : Ddisj ⊆ L := fun C hC ↦ by
              rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
              exact hXv_mem v (Finset.mem_filter.mp hv).1
            have hDdisj_Bk : ∀ C ∈ Ddisj, Disjoint C Bk := fun C hC ↦ by
              rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
            have hL_ge := (card_ge_of_min_deg_two hL.2.1 hBkL (Finset.card_pos.mp (by omega))
              hmin_deg2 hDdisj_sub hDdisj_Bk).1
            omega
          push Not at hH_gt hmax_deg hdisj_gt
          have hprop := step_matching_deg_two_sdiff hs hk1 hks hL.2.1 hx₁_not_Q hB'x₁_card
            Xv hXv_mem hXv_x₁ hXv_inj hBkL hBk_sub_Q hcov hmin_deg2 (by omega)
            (fun w hw ↦ by have := hmax_deg w hw; omega) (by omega)
          have hQ'_eq : X \ ((insert Bk D).biUnion id ∪ {x₁}) = Q \ (Bk ∪ {x₁}) := by
            rw [hQ'_biUnion]; ext z; simp only [Q, Finset.mem_sdiff, Finset.mem_union, not_or]
            exact ⟨fun ⟨hzX, ⟨hzBk, hzD⟩, hzx⟩ ↦ ⟨⟨hzX, hzD, hzx⟩, hzBk, hzx⟩,
              fun ⟨⟨hzX, hzD, hzx⟩, hzBk, _⟩ ↦ ⟨hzX, ⟨hzBk, hzD⟩, hzx⟩⟩
          exact hstep_ih (by rw [hQ'_eq]; exact hprop)
        · push Not at hmin_deg2
          obtain ⟨w, hwBk, hdw_lt2⟩ := hmin_deg2
          have hdw1 : lineDegree L w = 1 := by
            have : 1 ≤ lineDegree L w := Finset.card_pos.mpr ⟨Bk, mem_lineNbhd.mpr ⟨hBkL, hwBk⟩⟩
            omega
          have hnbhd_w : lineNbhd L w = {Bk} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.singleton_subset_iff.mpr (mem_lineNbhd.mpr ⟨hBkL, hwBk⟩))
              (by rw [Finset.card_singleton, ← lineDegree_def, hdw1])).symm
          have hQ'_eq : X \ ((insert Bk D).biUnion id ∪ {x₁}) = Q \ Bk := by
            rw [hQ'_biUnion]; ext z; simp only [Q, Finset.mem_sdiff, Finset.mem_union, not_or]
            exact ⟨fun ⟨hzX, ⟨hzBk, hzD⟩, hzx⟩ ↦ ⟨⟨hzX, hzD, hzx⟩, hzBk⟩,
              fun ⟨⟨hzX, hzD, hzx⟩, hzBk⟩ ↦ ⟨hzX, ⟨hzBk, hzD⟩, hzx⟩⟩
          refine hstep_ih (by
            rw [hQ'_eq]; intro U hUQ hUcard
            have hwU : w ∉ U := fun h ↦ (Finset.mem_sdiff.mp (hUQ h)).2 hwBk
            have hinsQ : insert w U ⊆ Q :=
              Finset.insert_subset (hBk_sub_Q hwBk) (hUQ.trans Finset.sdiff_subset)
            obtain ⟨A, hAL, h2⟩ :=
              hcov (insert w U) hinsQ (by rw [Finset.card_insert_of_notMem hwU, hUcard]; omega)
            have hw_not_A : w ∉ A := fun hwA ↦ by
              have hA_nbhd : A ∈ lineNbhd L w := mem_lineNbhd.mpr ⟨hAL, hwA⟩
              rw [hnbhd_w, Finset.mem_singleton] at hA_nbhd; subst hA_nbhd
              obtain ⟨y, hy, z, hz, hyz, hyB, hzB⟩ := two_le_card_inter_iff.mp h2
              simp only [Finset.mem_insert] at hy hz
              rcases hy with rfl | hyU <;> rcases hz with rfl | hzU
              · exact hyz rfl
              · exact (Finset.mem_sdiff.mp (hUQ hzU)).2 hzB
              · exact (Finset.mem_sdiff.mp (hUQ hyU)).2 hyB
              · exact (Finset.mem_sdiff.mp (hUQ hyU)).2 hyB
            have heq_inter : insert w U ∩ A = U ∩ A := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hz, hzA⟩ ↦ ⟨hz.resolve_left (fun h ↦ hw_not_A (h ▸ hzA)), hzA⟩,
                fun ⟨hzU, hzA⟩ ↦ ⟨Or.inr hzU, hzA⟩⟩
            rw [heq_inter] at h2; exact ⟨A, hAL, h2⟩)
      · push Not at hex_ell
        have hQ_large : n₀ ≤ Q.card := by
          have h2 : 2 ≤ s - k - 1 := by omega
          have hmul1 : 2 * ℓ ≤ Q.card := by
            have : 2 * ℓ ≤ (s - k - 1) * ℓ := Nat.mul_le_mul_right ℓ h2
            dsimp only [Q] at hQ_card ⊢
            omega
          have hmul2 : (s - 1) * Q.card ≥ 2 * ((s - 1) * ℓ) := by
            calc 2 * ((s - 1) * ℓ) = (s - 1) * (2 * ℓ) := by ring
              _ ≤ (s - 1) * Q.card := Nat.mul_le_mul_left _ hmul1
          have hmul3 : n₀ * (s - 1) ≤ Q.card * (s - 1) := by
            have hs1_eq : (s - 1) + 1 = s := by omega
            have hn_le : n ≤ (s - 1) * ℓ + 2 := by omega
            nlinarith
          exact Nat.le_of_mul_le_mul_right hmul3 (by omega)
        have hcard_le := restrictCover_card_add_le hL.2.1 hDL hD_disj_Q
        rw [hDcard] at hcard_le
        have hsk_ge3 : 3 ≤ s - k := by omega
        have hsk_pos : (0 : ℝ) < ((s - k : ℕ) : ℝ) - 1 := by
          have : (3 : ℝ) ≤ ((s - k : ℕ) : ℝ) := by exact_mod_cast hsk_ge3
          linarith
        have hsk_sub : ((s - k : ℕ) : ℝ) - 1 = ((s - k - 1 : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ s - k)]; ring
        have hQ_real : (Q.card : ℝ) = ((s - k - 1 : ℕ) : ℝ) * (ℓ : ℝ) + (r : ℝ) := by
          have hcast : (Q.card : ℝ) = (((s - k - 1) * ℓ + r : ℕ) : ℝ) := by exact_mod_cast hQ_card
          push_cast at hcast; exact hcast
        have hcast_k : ((s - k - 1 : ℕ) : ℝ) + (k : ℝ) = (s : ℝ) - 1 := by
          push_cast [Nat.cast_sub (by omega : k ≤ s), Nat.cast_sub (by omega : 1 ≤ s - k),
            Nat.cast_sub (by omega : 1 ≤ s)]; ring
        have hcard_r : ((restrictCover L Q).card : ℝ) + (k : ℝ) ≤ (L.card : ℝ) := by
          exact_mod_cast hcard_le
        have hle_ell_real : ∀ A ∈ L, ((A ∩ Q).card : ℝ) ≤ (ℓ : ℝ) - 1 := by
          intro A hAL
          have hcast : (((A ∩ Q).card + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hex_ell A hAL
          push_cast at hcast; linarith
        have hsk1_pos : (0 : ℝ) < ((s - k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < s - k - 1 by omega)
        rcases hr with rfl | rfl
        · have hmax_Q : ∀ B ∈ restrictCover L Q,
              (B.card : ℝ) ≤ ((Q.card : ℝ) - 1) / (((s - k : ℕ) : ℝ) - 1) := by
            intro B hB; rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
            rw [hsk_sub, le_div_iff₀ (by rw [← hsk_sub]; exact hsk_pos), hQ_real]
            have hsk1_real : (2 : ℝ) ≤ ((s - k - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 ≤ s - k - 1 by omega)
            nlinarith [hle_ell_real A hAL, hsk1_real]
          have hind_Q := (hind (s - k) (by omega) (by omega)).1 hQ_large rfl
            (isSCover_restrictCover hL.2.1 hcov) hmax_Q
          rw [hsk_sub, hQ_real] at hind_Q
          have hdiv_eq : (((s - k - 1 : ℕ) : ℝ) * (ℓ : ℝ) + (0 : ℕ) - 1) /
              ((s - k - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 / ((s - k - 1 : ℕ) : ℝ) := by
            push_cast; field_simp [ne_of_gt hsk1_pos]; ring
          rw [hdiv_eq] at hind_Q
          have hfrac_lt1 : 1 / ((s - k - 1 : ℕ) : ℝ) < 1 := by
            rw [div_lt_one hsk1_pos]; exact_mod_cast (show 1 < s - k - 1 by omega)
          have hreal_bound : ((ℓ + s - 2 : ℕ) : ℝ) < (L.card : ℝ) := by
            have hcast_l : ((ℓ + s - 2 : ℕ) : ℝ) = (ℓ : ℝ) + (s : ℝ) - 2 := by
              push_cast [Nat.cast_sub (by omega : 2 ≤ ℓ + s)]; ring
            linarith
          have hnat_gt : ℓ + s - 2 < L.card := by exact_mod_cast hreal_bound
          omega
        · have hmax_Q : ∀ B ∈ restrictCover L Q,
              (B.card : ℝ) ≤ ((Q.card : ℝ) - 1) / (((s - k : ℕ) : ℝ) - 1) - 1 := by
            intro B hB; rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
            have hq : ((Q.card : ℝ) - 1) / (((s - k : ℕ) : ℝ) - 1) = (ℓ : ℝ) := by
              rw [hsk_sub, hQ_real]; push_cast
              field_simp [ne_of_gt hsk1_pos]; ring
            linarith [hle_ell_real A hAL]
          have hind_Q := (hind (s - k) (by omega) (by omega)).2 hsk_ge3 hQ_large rfl
            (isSCover_restrictCover hL.2.1 hcov) hmax_Q
          rw [hsk_sub, hQ_real] at hind_Q
          have hq : (((s - k - 1 : ℕ) : ℝ) * (ℓ : ℝ) + (1 : ℕ) - 1) /
              ((s - k - 1 : ℕ) : ℝ) = (ℓ : ℝ) := by
            push_cast; field_simp [ne_of_gt hsk1_pos]; ring
          rw [hq] at hind_Q
          have hreal_bound : ((ℓ + s - 1 : ℕ) : ℝ) < (L.card : ℝ) := by
            have hcast_l : ((ℓ + s - 1 : ℕ) : ℝ) = (ℓ : ℝ) + (s : ℝ) - 1 := by
              push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ + s)]; ring
            linarith
          have hnat_gt : ℓ + s - 1 < L.card := by exact_mod_cast hreal_bound
          omega
  intro k hk1 hks
  have h1 := hback (s - 2 - k) (by omega)
  have h2 : s - 2 - (s - 2 - k) = k := by omega
  rw [h2] at h1
  exact h1

end LargeMaxLineAux

end Papers.arxiv_2411_14634
