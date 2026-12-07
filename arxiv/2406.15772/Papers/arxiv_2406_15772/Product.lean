module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15772.Basic

/-!
# Center and Radius of Binary and Finite Products of Subsets

This module formalizes Section 4 of Badra and Singh, *Center and radius of a subset of metric
space* (`arXiv:2406.15772v2`), characterizing `subsetCenter`, `subsetRadius`, and
`subsetSemiRadius` for binary Cartesian products `A ×ˢ B` (under the standard supremum product
metric on `X × Y`) and finite `Fintype`-indexed products `Set.univ.pi A` (under the supremum
metric on `∀ i, X i`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.infEDist_frontier_prod`: for `(a, b) ∈ A ×ˢ B`,
  `infEDist (a, b) (frontier (A ×ˢ B)) = min (infEDist a (frontier A)) (infEDist b (frontier B))`.
- `Papers.arxiv_2406_15772.subsetSemiRadius_prod`: semi-radius of a binary product.
- `Papers.arxiv_2406_15772.subsetCenter_prod_of_isClopen`,
  `Papers.arxiv_2406_15772.subsetRadius_prod_of_isClopen`,
  `Papers.arxiv_2406_15772.subsetCenter_prod_eq_empty_of_isClopen_left`,
  `Papers.arxiv_2406_15772.subsetRadius_prod_eq_top_of_isClopen_left`,
  `Papers.arxiv_2406_15772.subsetCenter_prod_eq_empty_of_isClopen_right`,
  `Papers.arxiv_2406_15772.subsetRadius_prod_eq_top_of_isClopen_right`,
  `Papers.arxiv_2406_15772.subsetCenter_prod_eq_empty_of_empty`,
  `Papers.arxiv_2406_15772.subsetRadius_prod_eq_top_of_empty`: center and radius of binary
  products in clopen and empty-center cases.
- `Papers.arxiv_2406_15772.subsetCenter_prod_of_subsetRadius_le`: center of `A ×ˢ B` when
  `subsetRadius A ≤ subsetRadius B`.
- `Papers.arxiv_2406_15772.subsetCenter_prod_of_subsetRadius_eq`,
  `Papers.arxiv_2406_15772.subsetCenter_prod_of_subsetRadius_eq_zero`,
  `Papers.arxiv_2406_15772.subsetCenter_prod_of_subsetRadius_ge`: equal-radius, zero-radius,
  and reversed-inequality specializations for `subsetCenter (A ×ˢ B)`.
- `Papers.arxiv_2406_15772.subsetRadius_prod_eq_min`,
  `Papers.arxiv_2406_15772.subsetRadius_prod_eq_min_of_lt_semiRadius`,
  `Papers.arxiv_2406_15772.subsetCenter_image_homeomorph_prod`,
  `Papers.arxiv_2406_15772.subsetRadius_image_homeomorph_prod`: minimum formulas for
  `subsetRadius (A ×ˢ B)` and transfer to `L²`/Euclidean product metrics.
- `Papers.arxiv_2406_15772.subsetCenter_univ_pi`,
  `Papers.arxiv_2406_15772.subsetRadius_univ_pi`: center and radius of finite Cartesian
  products `Set.univ.pi A`.

## Source correspondence

- `arXiv:2406.15772v2`, Section 4 (`\label{3.45}`, remark at line 479,
  corollary at line 489, continuation at line 493, finite-product theorem at line 544).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Frontier Distance and Center of Binary Products -/

section BinaryProduct

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma infEDist_closure_prod_frontier {A : Set X} (B : Set Y) {a : X} (b : Y)
    (ha : a ∈ A) :
    infEDist (a, b) (closure A ×ˢ frontier B) = infEDist b (frontier B) := by
  simp [infEDist_prod, infEDist_zero_of_mem (subset_closure ha)]

private lemma infEDist_frontier_prod_closure (A : Set X) {B : Set Y} (a : X) {b : Y}
    (hb : b ∈ B) :
    infEDist (a, b) (frontier A ×ˢ closure B) = infEDist a (frontier A) := by
  simp [infEDist_prod, infEDist_zero_of_mem (subset_closure hb)]

/-- Product boundary distance identity: for every `(a, b) ∈ A ×ˢ B`,
`infEDist (a, b) (frontier (A ×ˢ B)) = min (infEDist a (frontier A)) (infEDist b (frontier B))`. -/
theorem infEDist_frontier_prod {A : Set X} {B : Set Y} {a : X} {b : Y}
    (ha : a ∈ A) (hb : b ∈ B) :
    infEDist (a, b) (frontier (A ×ˢ B)) =
      min (infEDist a (frontier A)) (infEDist b (frontier B)) := by
  rw [frontier_prod_eq, infEDist_union, infEDist_frontier_prod_closure A a hb,
    infEDist_closure_prod_frontier B b ha]
  exact min_comm _ _

/-- The semi-radius of a binary product satisfies
`subsetSemiRadius (A ×ˢ B) = min (subsetSemiRadius A) (subsetSemiRadius B)`. -/
theorem subsetSemiRadius_prod (A : Set X) (B : Set Y) :
    subsetSemiRadius (A ×ˢ B) = min (subsetSemiRadius A) (subsetSemiRadius B) := by
  refine le_antisymm ?_ ?_
  · rw [subsetSemiRadius_le_iff]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [infEDist_frontier_prod ha hb]
    exact min_le_min (infEDist_le_subsetSemiRadius ha) (infEDist_le_subsetSemiRadius hb)
  · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ min (subsetSemiRadius A) (subsetSemiRadius B))
      with h0 | _
    · rw [← h0]; exact bot_le
    · refine le_of_forall_lt fun r hr ↦ ?_
      rw [lt_min_iff] at hr
      have hr1 : ∃ a ∈ A, r < infEDist a (frontier A) := by
        by_contra h
        push Not at h
        exact (subsetSemiRadius_le_iff.mpr h).not_gt hr.1
      have hr2 : ∃ b ∈ B, r < infEDist b (frontier B) := by
        by_contra h
        push Not at h
        exact (subsetSemiRadius_le_iff.mpr h).not_gt hr.2
      obtain ⟨a, ha, ha_gt⟩ := hr1
      obtain ⟨b, hb, hb_gt⟩ := hr2
      have hmem : (a, b) ∈ A ×ˢ B := ⟨ha, hb⟩
      refine (lt_min ha_gt hb_gt).trans_le ?_
      rw [← infEDist_frontier_prod ha hb]
      exact infEDist_le_subsetSemiRadius hmem

/-- If `A` and `B` are clopen, then `subsetCenter (A ×ˢ B) = A ×ˢ B`. -/
theorem subsetCenter_prod_of_isClopen {A : Set X} {B : Set Y}
    (hA : IsClopen A) (hB : IsClopen B) :
    subsetCenter (A ×ˢ B) = A ×ˢ B := by
  exact subsetCenter_of_isClopen (hA.prod hB)

/-- If `A` and `B` are clopen, then `subsetRadius (A ×ˢ B) = ⊤`. -/
theorem subsetRadius_prod_of_isClopen {A : Set X} {B : Set Y}
    (hA : IsClopen A) (hB : IsClopen B) :
    subsetRadius (A ×ˢ B) = ⊤ := by
  exact subsetRadius_of_isClopen (hA.prod hB)

/-- If `A` is clopen and `subsetCenter B = ∅`, then `subsetCenter (A ×ˢ B) = ∅`. -/
theorem subsetCenter_prod_eq_empty_of_isClopen_left {A : Set X} {B : Set Y}
    (hA : IsClopen A) (hB : subsetCenter B = ∅) :
    subsetCenter (A ×ˢ B) = ∅ := by
  have hfrA : frontier A = ∅ := isClopen_iff_frontier_eq_empty.mp hA
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hmem
  obtain ⟨⟨ha, hb⟩, hmax⟩ := mem_subsetCenter_iff.mp hmem
  have hb_cent : b ∈ subsetCenter B := by
    rw [mem_subsetCenter_iff]
    refine ⟨hb, fun b' hb' ↦ ?_⟩
    have h := hmax (a, b') ⟨ha, hb'⟩
    rw [infEDist_frontier_prod ha hb, infEDist_frontier_prod ha hb', hfrA, infEDist_empty,
      min_top_left, min_top_left] at h
    exact h
  rw [hB] at hb_cent
  exact notMem_empty b hb_cent

/-- If `A` is clopen and `subsetCenter B = ∅`, then `subsetRadius (A ×ˢ B) = ⊤`. -/
theorem subsetRadius_prod_eq_top_of_isClopen_left {A : Set X} {B : Set Y}
    (hA : IsClopen A) (hB : subsetCenter B = ∅) :
    subsetRadius (A ×ˢ B) = ⊤ := by
  exact subsetRadius_eq_top_of_center_empty (subsetCenter_prod_eq_empty_of_isClopen_left hA hB)

/-- If `subsetCenter A = ∅` and `B` is clopen, then `subsetCenter (A ×ˢ B) = ∅`. -/
theorem subsetCenter_prod_eq_empty_of_isClopen_right {A : Set X} {B : Set Y}
    (hA : subsetCenter A = ∅) (hB : IsClopen B) :
    subsetCenter (A ×ˢ B) = ∅ := by
  have hfrB : frontier B = ∅ := isClopen_iff_frontier_eq_empty.mp hB
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hmem
  obtain ⟨⟨ha, hb⟩, hmax⟩ := mem_subsetCenter_iff.mp hmem
  have ha_cent : a ∈ subsetCenter A := by
    rw [mem_subsetCenter_iff]
    refine ⟨ha, fun a' ha' ↦ ?_⟩
    have h := hmax (a', b) ⟨ha', hb⟩
    rw [infEDist_frontier_prod ha hb, infEDist_frontier_prod ha' hb, hfrB, infEDist_empty,
      min_top_right, min_top_right] at h
    exact h
  rw [hA] at ha_cent
  exact notMem_empty a ha_cent

/-- If `subsetCenter A = ∅` and `B` is clopen, then `subsetRadius (A ×ˢ B) = ⊤`. -/
theorem subsetRadius_prod_eq_top_of_isClopen_right {A : Set X} {B : Set Y}
    (hA : subsetCenter A = ∅) (hB : IsClopen B) :
    subsetRadius (A ×ˢ B) = ⊤ := by
  exact subsetRadius_eq_top_of_center_empty (subsetCenter_prod_eq_empty_of_isClopen_right hA hB)

/-- If `subsetCenter A = ∅` and `subsetCenter B = ∅`, then `subsetCenter (A ×ˢ B) = ∅`. -/
theorem subsetCenter_prod_eq_empty_of_empty {A : Set X} {B : Set Y}
    (hA : subsetCenter A = ∅) (hB : subsetCenter B = ∅) :
    subsetCenter (A ×ˢ B) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hmem
  obtain ⟨⟨ha, hb⟩, hmax⟩ := mem_subsetCenter_iff.mp hmem
  have ha_not : a ∉ subsetCenter A := hA ▸ notMem_empty a
  have hb_not : b ∉ subsetCenter B := hB ▸ notMem_empty b
  simp only [mem_subsetCenter_iff, ha, hb, true_and, not_forall, not_le] at ha_not hb_not
  obtain ⟨a', ha', ha'_gt⟩ := ha_not
  obtain ⟨b', hb', hb'_gt⟩ := hb_not
  have h := hmax (a', b') ⟨ha', hb'⟩
  rw [infEDist_frontier_prod ha hb, infEDist_frontier_prod ha' hb'] at h
  have hlt : min (infEDist a (frontier A)) (infEDist b (frontier B)) <
      min (infEDist a' (frontier A)) (infEDist b' (frontier B)) :=
    lt_min ((min_le_left _ _).trans_lt ha'_gt) ((min_le_right _ _).trans_lt hb'_gt)
  exact hlt.not_ge h

/-- If `subsetCenter A = ∅` and `subsetCenter B = ∅`, then `subsetRadius (A ×ˢ B) = ⊤`. -/
theorem subsetRadius_prod_eq_top_of_empty {A : Set X} {B : Set Y}
    (hA : subsetCenter A = ∅) (hB : subsetCenter B = ∅) :
    subsetRadius (A ×ˢ B) = ⊤ := by
  exact subsetRadius_eq_top_of_center_empty (subsetCenter_prod_eq_empty_of_empty hA hB)

/-- If `subsetRadius A ≤ subsetRadius B`, then
`subsetCenter (A ×ˢ B) = subsetCenter A ×ˢ {b ∈ B | subsetRadius A ≤ infEDist b (frontier B)}`. -/
theorem subsetCenter_prod_of_subsetRadius_le {A : Set X} {B : Set Y}
    (hle : subsetRadius A ≤ subsetRadius B) :
    subsetCenter (A ×ˢ B) =
      subsetCenter A ×ˢ {b ∈ B | subsetRadius A ≤ infEDist b (frontier B)} := by
  let B_hat : Set Y := {b ∈ B | subsetRadius A ≤ infEDist b (frontier B)}
  change subsetCenter (A ×ˢ B) = subsetCenter A ×ˢ B_hat
  by_cases hA_top : subsetRadius A = ⊤
  · have hB_top : subsetRadius B = ⊤ := top_unique (hA_top ▸ hle)
    by_cases hAclop : IsClopen A
    · by_cases hBclop : IsClopen B
      · have hBh : B_hat = B := by
          ext b
          simp [B_hat, hA_top, isClopen_iff_frontier_eq_empty.mp hBclop]
        rw [subsetCenter_prod_of_isClopen hAclop hBclop, subsetCenter_of_isClopen hAclop, hBh]
      · have hBcent : subsetCenter B = ∅ := by
          by_contra hne
          exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hBclop).mp
            (nonempty_iff_ne_empty.mpr hne) hB_top
        have hBh : B_hat = ∅ := by
          ext b
          simp only [B_hat, mem_ofPred_eq, hA_top, top_le_iff, mem_empty_iff_false, iff_false,
            not_and]
          intro _ htop
          have hfrB : (frontier B).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
            hBclop (isClopen_iff_frontier_eq_empty.mpr h)
          exact infEDist_ne_top hfrB htop
        rw [subsetCenter_prod_eq_empty_of_isClopen_left hAclop hBcent, hBh, prod_empty]
    · have hAcent : subsetCenter A = ∅ := by
        by_contra hne
        exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hAclop).mp
          (nonempty_iff_ne_empty.mpr hne) hA_top
      by_cases hBclop : IsClopen B
      · rw [subsetCenter_prod_eq_empty_of_isClopen_right hAcent hBclop, hAcent, empty_prod]
      · have hBcent : subsetCenter B = ∅ := by
          by_contra hne
          exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hBclop).mp
            (nonempty_iff_ne_empty.mpr hne) hB_top
        rw [subsetCenter_prod_eq_empty_of_empty hAcent hBcent, hAcent, empty_prod]
  · have hAclop : ¬ IsClopen A := fun hcl ↦ hA_top (subsetRadius_of_isClopen hcl)
    have hAne : (subsetCenter A).Nonempty :=
      (subsetCenter_nonempty_iff_subsetRadius_ne_top hAclop).mpr hA_top
    by_cases hBh_ne : B_hat.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hAne
      have ha₀A : a₀ ∈ A := subsetCenter_subset A ha₀
      obtain ⟨b₀, hb₀B, hb₀_ge⟩ := hBh_ne
      have hval_base : infEDist (a₀, b₀) (frontier (A ×ˢ B)) = subsetRadius A := by
        rw [infEDist_frontier_prod ha₀A hb₀B, ← subsetRadius_eq_infEDist_of_mem ha₀,
          min_eq_left hb₀_ge]
      have hub : ∀ p ∈ A ×ˢ B, infEDist p (frontier (A ×ˢ B)) ≤ subsetRadius A := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        rw [infEDist_frontier_prod ha hb]
        exact (min_le_left _ _).trans (infEDist_le_subsetRadius ha)
      ext ⟨a, b⟩
      rw [mem_subsetCenter_iff, mem_prod]
      constructor
      · rintro ⟨hp_mem, hp_max⟩
        have hp_eq : infEDist (a, b) (frontier (A ×ˢ B)) = subsetRadius A :=
          le_antisymm (hub (a, b) hp_mem) (hval_base ▸ hp_max (a₀, b₀) ⟨ha₀A, hb₀B⟩)
        rw [infEDist_frontier_prod hp_mem.1 hp_mem.2] at hp_eq
        have ha_ge : subsetRadius A ≤ infEDist a (frontier A) :=
          hp_eq ▸ min_le_left _ _
        have hb_ge : subsetRadius A ≤ infEDist b (frontier B) :=
          hp_eq ▸ min_le_right _ _
        have ha_eq : infEDist a (frontier A) = subsetRadius A :=
          le_antisymm (infEDist_le_subsetRadius hp_mem.1) ha_ge
        exact ⟨mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hp_mem.1, ha_eq⟩, ⟨hp_mem.2, hb_ge⟩⟩
      · rintro ⟨ha_cent, ⟨hbB, hb_ge⟩⟩
        have haA : a ∈ A := subsetCenter_subset A ha_cent
        refine ⟨⟨haA, hbB⟩, fun q hq ↦ ?_⟩
        rw [infEDist_frontier_prod haA hbB, ← subsetRadius_eq_infEDist_of_mem ha_cent,
          min_eq_left hb_ge]
        exact hub q hq
    · have hBh_empty : B_hat = ∅ := not_nonempty_iff_eq_empty.mp hBh_ne
      rw [hBh_empty, prod_empty, eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hp
      obtain ⟨⟨ha, hb⟩, hmax⟩ := mem_subsetCenter_iff.mp hp
      have hb_lt : infEDist b (frontier B) < subsetRadius A := by
        by_contra hge
        push Not at hge
        exact hBh_ne ⟨b, hb, hge⟩
      have hB_cent_empty : subsetCenter B = ∅ := by
        rcases (subsetCenter B).eq_empty_or_nonempty with hemp | ⟨c, hc⟩
        · exact hemp
        · exfalso
          apply hBh_ne
          refine ⟨c, subsetCenter_subset B hc, hle.trans ?_⟩
          rw [subsetRadius_eq_infEDist_of_mem hc]
      have hb_nmax := infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty hB_cent_empty hb
      obtain ⟨a₀, ha₀⟩ := hAne
      have ha₀A : a₀ ∈ A := subsetCenter_subset A ha₀
      have hex_b' : ∃ b' ∈ B, infEDist b (frontier B) < infEDist b' (frontier B) := by
        by_contra h
        push Not at h
        exact (subsetSemiRadius_le_iff.mpr h).not_gt hb_nmax
      obtain ⟨b', hb', hb'_gt⟩ := hex_b'
      have h1 := hmax (a₀, b') ⟨ha₀A, hb'⟩
      rw [infEDist_frontier_prod ha hb, infEDist_frontier_prod ha₀A hb',
        ← subsetRadius_eq_infEDist_of_mem ha₀] at h1
      have hleft : min (infEDist a (frontier A)) (infEDist b (frontier B)) ≤
          infEDist b (frontier B) := min_le_right _ _
      have hright : infEDist b (frontier B) < min (subsetRadius A) (infEDist b' (frontier B)) :=
        lt_min hb_lt hb'_gt
      exact (hleft.trans_lt hright).not_ge h1

/-- If `subsetRadius A = subsetRadius B`, then
`subsetCenter (A ×ˢ B) = subsetCenter A ×ˢ subsetCenter B`. -/
theorem subsetCenter_prod_of_subsetRadius_eq {A : Set X} {B : Set Y}
    (heq : subsetRadius A = subsetRadius B) :
    subsetCenter (A ×ˢ B) = subsetCenter A ×ˢ subsetCenter B := by
  rw [subsetCenter_prod_of_subsetRadius_le heq.le]
  congr 1
  ext b
  rw [mem_subsetCenter_iff_eq_subsetRadius, heq]
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨hb, hge⟩ ↦ ⟨hb, le_antisymm (infEDist_le_subsetRadius hb) hge⟩,
    fun ⟨hb, h⟩ ↦ ⟨hb, h.ge⟩⟩

/-- If `subsetRadius A = 0`, then `subsetCenter (A ×ˢ B) = A ×ˢ B`. -/
theorem subsetCenter_prod_of_subsetRadius_eq_zero {A : Set X} {B : Set Y}
    (hzero : subsetRadius A = 0) :
    subsetCenter (A ×ˢ B) = A ×ˢ B := by
  rw [subsetCenter_prod_of_subsetRadius_le (hzero ▸ bot_le), hzero]
  have hA : subsetCenter A = A := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact subsetCenter_of_interior_eq_empty
        ((interior_eq_empty_iff_subsetRadius_eq_zero hne).mpr hzero)
  rw [hA]
  ext ⟨a, b⟩
  simp

/-- If `subsetRadius B ≤ subsetRadius A`, then
`subsetCenter (A ×ˢ B) = {a ∈ A | subsetRadius B ≤ infEDist a (frontier A)} ×ˢ subsetCenter B`. -/
theorem subsetCenter_prod_of_subsetRadius_ge {A : Set X} {B : Set Y}
    (hge : subsetRadius B ≤ subsetRadius A) :
    subsetCenter (A ×ˢ B) =
      {a ∈ A | subsetRadius B ≤ infEDist a (frontier A)} ×ˢ subsetCenter B := by
  let e : X × Y ≃ᵢ Y × X :=
    { toEquiv := Equiv.prodComm X Y
      isometry_toFun := fun p q ↦ by simp [Prod.edist_eq, max_comm] }
  have himg : e '' (A ×ˢ B) = B ×ˢ A := image_swap_prod A B
  have hcent := image_subsetCenter e (A ×ˢ B)
  rw [himg, subsetCenter_prod_of_subsetRadius_le hge] at hcent
  ext ⟨a, b⟩
  have hiff : e (a, b) ∈ e '' subsetCenter (A ×ˢ B) ↔ (a, b) ∈ subsetCenter (A ×ˢ B) :=
    e.injective.mem_set_image
  rw [← hiff, hcent]
  exact and_comm

/-- If `subsetRadius A` and `subsetRadius B` are either both finite (`≠ ⊤`) or both infinite
(`= ⊤`), then `subsetRadius (A ×ˢ B) = min (subsetRadius A) (subsetRadius B)`. -/
theorem subsetRadius_prod_eq_min {A : Set X} {B : Set Y}
    (h : (subsetRadius A ≠ ⊤ ∧ subsetRadius B ≠ ⊤) ∨
      (subsetRadius A = ⊤ ∧ subsetRadius B = ⊤)) :
    subsetRadius (A ×ˢ B) = min (subsetRadius A) (subsetRadius B) := by
  rcases h with ⟨hAfin, hBfin⟩ | ⟨hAtop, hBtop⟩
  · rcases le_total (subsetRadius A) (subsetRadius B) with hle | hge
    · have hAclop : ¬ IsClopen A := fun hcl ↦ hAfin (subsetRadius_of_isClopen hcl)
      have hBclop : ¬ IsClopen B := fun hcl ↦ hBfin (subsetRadius_of_isClopen hcl)
      obtain ⟨a, ha⟩ := (subsetCenter_nonempty_iff_subsetRadius_ne_top hAclop).mpr hAfin
      obtain ⟨b, hb⟩ := (subsetCenter_nonempty_iff_subsetRadius_ne_top hBclop).mpr hBfin
      have haA : a ∈ A := subsetCenter_subset A ha
      have hbB : b ∈ B := subsetCenter_subset B hb
      have hb_hat : subsetRadius A ≤ infEDist b (frontier B) := by
        rw [← subsetRadius_eq_infEDist_of_mem hb]
        exact hle
      have hab : (a, b) ∈ subsetCenter (A ×ˢ B) := by
        rw [subsetCenter_prod_of_subsetRadius_le hle]
        exact ⟨ha, ⟨hbB, hb_hat⟩⟩
      rw [subsetRadius_eq_infEDist_of_mem hab, infEDist_frontier_prod haA hbB,
        ← subsetRadius_eq_infEDist_of_mem ha, min_eq_left hb_hat, min_eq_left hle]
    · have hAclop : ¬ IsClopen A := fun hcl ↦ hAfin (subsetRadius_of_isClopen hcl)
      have hBclop : ¬ IsClopen B := fun hcl ↦ hBfin (subsetRadius_of_isClopen hcl)
      obtain ⟨a, ha⟩ := (subsetCenter_nonempty_iff_subsetRadius_ne_top hAclop).mpr hAfin
      obtain ⟨b, hb⟩ := (subsetCenter_nonempty_iff_subsetRadius_ne_top hBclop).mpr hBfin
      have haA : a ∈ A := subsetCenter_subset A ha
      have hbB : b ∈ B := subsetCenter_subset B hb
      have ha_hat : subsetRadius B ≤ infEDist a (frontier A) := by
        rw [← subsetRadius_eq_infEDist_of_mem ha]
        exact hge
      have hab : (a, b) ∈ subsetCenter (A ×ˢ B) := by
        rw [subsetCenter_prod_of_subsetRadius_ge hge]
        exact ⟨⟨haA, ha_hat⟩, hb⟩
      rw [subsetRadius_eq_infEDist_of_mem hab, infEDist_frontier_prod haA hbB,
        ← subsetRadius_eq_infEDist_of_mem hb, min_eq_right ha_hat, min_eq_right hge]
  · rw [hAtop, hBtop, min_self]
    have hcent := subsetCenter_prod_of_subsetRadius_eq (hAtop.trans hBtop.symm)
    by_cases hAclop : IsClopen A
    · by_cases hBclop : IsClopen B
      · exact subsetRadius_prod_of_isClopen hAclop hBclop
      · have hBemp : subsetCenter B = ∅ := by
          by_contra hne
          exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hBclop).mp
            (nonempty_iff_ne_empty.mpr hne) hBtop
        exact subsetRadius_prod_eq_top_of_isClopen_left hAclop hBemp
    · have hAemp : subsetCenter A = ∅ := by
        by_contra hne
        exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hAclop).mp
          (nonempty_iff_ne_empty.mpr hne) hAtop
      rw [hAemp, empty_prod] at hcent
      exact subsetRadius_eq_top_of_center_empty hcent

/-- If `subsetRadius A < subsetSemiRadius B` or `subsetRadius B < subsetSemiRadius A`, then
`subsetRadius (A ×ˢ B) = min (subsetRadius A) (subsetRadius B)`. -/
theorem subsetRadius_prod_eq_min_of_lt_semiRadius {A : Set X} {B : Set Y}
    (h : subsetRadius A < subsetSemiRadius B ∨ subsetRadius B < subsetSemiRadius A) :
    subsetRadius (A ×ˢ B) = min (subsetRadius A) (subsetRadius B) := by
  rcases h with hAB | hBA
  · have hle : subsetRadius A ≤ subsetRadius B :=
      hAB.le.trans (subsetSemiRadius_le_subsetRadius B)
    have hAfin : subsetRadius A ≠ ⊤ := ne_top_of_lt hAB
    have hAclop : ¬ IsClopen A := fun hcl ↦ hAfin (subsetRadius_of_isClopen hcl)
    obtain ⟨a, ha⟩ := (subsetCenter_nonempty_iff_subsetRadius_ne_top hAclop).mpr hAfin
    have haA : a ∈ A := subsetCenter_subset A ha
    have hex_b : ∃ b ∈ B, subsetRadius A < infEDist b (frontier B) := by
      by_contra hno
      push Not at hno
      exact (subsetSemiRadius_le_iff.mpr hno).not_gt hAB
    obtain ⟨b, hb, hb_gt⟩ := hex_b
    have hab : (a, b) ∈ subsetCenter (A ×ˢ B) := by
      rw [subsetCenter_prod_of_subsetRadius_le hle]
      exact ⟨ha, ⟨hb, hb_gt.le⟩⟩
    rw [subsetRadius_eq_infEDist_of_mem hab, infEDist_frontier_prod haA hb,
      ← subsetRadius_eq_infEDist_of_mem ha, min_eq_left hb_gt.le, min_eq_left hle]
  · have hge : subsetRadius B ≤ subsetRadius A :=
      hBA.le.trans (subsetSemiRadius_le_subsetRadius A)
    have hBfin : subsetRadius B ≠ ⊤ := ne_top_of_lt hBA
    have hBclop : ¬ IsClopen B := fun hcl ↦ hBfin (subsetRadius_of_isClopen hcl)
    obtain ⟨b, hb⟩ := (subsetCenter_nonempty_iff_subsetRadius_ne_top hBclop).mpr hBfin
    have hbB : b ∈ B := subsetCenter_subset B hb
    have hex_a : ∃ a ∈ A, subsetRadius B < infEDist a (frontier A) := by
      by_contra hno
      push Not at hno
      exact (subsetSemiRadius_le_iff.mpr hno).not_gt hBA
    obtain ⟨a, ha, ha_gt⟩ := hex_a
    have hab : (a, b) ∈ subsetCenter (A ×ˢ B) := by
      rw [subsetCenter_prod_of_subsetRadius_ge hge]
      exact ⟨⟨ha, ha_gt.le⟩, hb⟩
    rw [subsetRadius_eq_infEDist_of_mem hab, infEDist_frontier_prod ha hbB,
      ← subsetRadius_eq_infEDist_of_mem hb, min_eq_right ha_gt.le, min_eq_right hge]

private lemma infEDist_frontier_image_homeomorph_prod {Z : Type*} [PseudoMetricSpace Z]
    (Φ : X × Y ≃ₜ Z) (hge : ∀ p q : X × Y, edist p q ≤ edist (Φ p) (Φ q))
    (hfst : ∀ a x : X, ∀ b : Y, edist (Φ (a, b)) (Φ (x, b)) = edist a x)
    (hsnd : ∀ a : X, ∀ b y : Y, edist (Φ (a, b)) (Φ (a, y)) = edist b y)
    {A : Set X} {B : Set Y} {a : X} {b : Y} (ha : a ∈ A) (hb : b ∈ B) :
    infEDist (Φ (a, b)) (frontier (Φ '' (A ×ˢ B))) =
      infEDist (a, b) (frontier (A ×ˢ B)) := by
  rw [← Φ.image_frontier]
  refine le_antisymm ?_ ?_
  · rw [infEDist_frontier_prod ha hb]
    refine le_min ?_ ?_
    · rw [le_infEDist]
      intro x hx
      have hxb : (x, b) ∈ frontier (A ×ˢ B) := by
        rw [frontier_prod_eq]
        exact Or.inr ⟨hx, subset_closure hb⟩
      exact (infEDist_le_edist_of_mem (mem_image_of_mem Φ hxb)).trans_eq (hfst a x b)
    · rw [le_infEDist]
      intro y hy
      have hay : (a, y) ∈ frontier (A ×ˢ B) := by
        rw [frontier_prod_eq]
        exact Or.inl ⟨subset_closure ha, hy⟩
      exact (infEDist_le_edist_of_mem (mem_image_of_mem Φ hay)).trans_eq (hsnd a b y)
  · rw [le_infEDist]
    rintro _ ⟨q, hq, rfl⟩
    exact (infEDist_le_edist_of_mem hq).trans (hge (a, b) q)

/-- If `Φ : X × Y ≃ₜ Z` dominates the supremum product `edist` while preserving distances along
horizontal and vertical slices (as holds for `L²`/Euclidean products), then `Φ` preserves centers
of Cartesian products `A ×ˢ B`. -/
theorem subsetCenter_image_homeomorph_prod {Z : Type*} [PseudoMetricSpace Z]
    (Φ : X × Y ≃ₜ Z) (hge : ∀ p q : X × Y, edist p q ≤ edist (Φ p) (Φ q))
    (hfst : ∀ a x : X, ∀ b : Y, edist (Φ (a, b)) (Φ (x, b)) = edist a x)
    (hsnd : ∀ a : X, ∀ b y : Y, edist (Φ (a, b)) (Φ (a, y)) = edist b y)
    (A : Set X) (B : Set Y) :
    subsetCenter (Φ '' (A ×ˢ B)) = Φ '' subsetCenter (A ×ˢ B) := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hmax⟩ := mem_subsetCenter_iff.mp hz
    refine ⟨(a, b), mem_subsetCenter_iff.mpr ⟨⟨ha, hb⟩, fun ⟨a', b'⟩ ⟨ha', hb'⟩ ↦ ?_⟩, rfl⟩
    rw [← infEDist_frontier_image_homeomorph_prod Φ hge hfst hsnd ha hb,
      ← infEDist_frontier_image_homeomorph_prod Φ hge hfst hsnd ha' hb']
    exact hmax (Φ (a', b')) ⟨(a', b'), ⟨ha', hb'⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨⟨ha, hb⟩, hmax⟩ := mem_subsetCenter_iff.mp hab
    refine mem_subsetCenter_iff.mpr ⟨⟨(a, b), ⟨ha, hb⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩
    rw [infEDist_frontier_image_homeomorph_prod Φ hge hfst hsnd ha hb,
      infEDist_frontier_image_homeomorph_prod Φ hge hfst hsnd ha' hb']
    exact hmax (a', b') ⟨ha', hb'⟩

/-- Under the hypotheses of `subsetCenter_image_homeomorph_prod`, `Φ` preserves `subsetRadius` on
Cartesian products `A ×ˢ B`. -/
theorem subsetRadius_image_homeomorph_prod {Z : Type*} [PseudoMetricSpace Z]
    (Φ : X × Y ≃ₜ Z) (hge : ∀ p q : X × Y, edist p q ≤ edist (Φ p) (Φ q))
    (hfst : ∀ a x : X, ∀ b : Y, edist (Φ (a, b)) (Φ (x, b)) = edist a x)
    (hsnd : ∀ a : X, ∀ b y : Y, edist (Φ (a, b)) (Φ (a, y)) = edist b y)
    (A : Set X) (B : Set Y) :
    subsetRadius (Φ '' (A ×ˢ B)) = subsetRadius (A ×ˢ B) := by
  rcases (subsetCenter (A ×ˢ B)).eq_empty_or_nonempty with hemp | ⟨⟨a, b⟩, hab⟩
  · have hemp' : subsetCenter (Φ '' (A ×ˢ B)) = ∅ := by
      rw [subsetCenter_image_homeomorph_prod Φ hge hfst hsnd, hemp, image_empty]
    rw [subsetRadius_eq_top_of_center_empty hemp, subsetRadius_eq_top_of_center_empty hemp']
  · have hab' : Φ (a, b) ∈ subsetCenter (Φ '' (A ×ˢ B)) := by
      rw [subsetCenter_image_homeomorph_prod Φ hge hfst hsnd]
      exact ⟨(a, b), hab, rfl⟩
    obtain ⟨ha, hb⟩ := subsetCenter_subset (A ×ˢ B) hab
    rw [subsetRadius_eq_infEDist_of_mem hab', subsetRadius_eq_infEDist_of_mem hab,
      infEDist_frontier_image_homeomorph_prod Φ hge hfst hsnd ha hb]

end BinaryProduct

/-! ### Finite `Fintype`-Indexed Products -/

section FiniteProduct

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- For a family of subsets `A : ∀ i, Set (X i)` indexed by a nonempty finite type `ι`, let
`r_min = ⨅ j : ι, subsetRadius (A j)` and
`A_hat i = {a ∈ A i | r_min ≤ infEDist a (frontier (A i))}`. Then
`subsetCenter (Set.univ.pi A) = Set.univ.pi A_hat`. -/
theorem subsetCenter_univ_pi [Nonempty ι] (A : ∀ i, Set (X i)) :
    subsetCenter (Set.univ.pi A) =
      Set.univ.pi (fun i ↦ {a ∈ A i | (⨅ j : ι, subsetRadius (A j)) ≤
        infEDist a (frontier (A i))}) := by
  let r_min : ℝ≥0∞ := ⨅ j : ι, subsetRadius (A j)
  let A_hat : ∀ i, Set (X i) := fun i ↦ {a ∈ A i | r_min ≤ infEDist a (frontier (A i))}
  change subsetCenter (Set.univ.pi A) = Set.univ.pi A_hat
  by_cases h_all_ne : ∀ i, (A i).Nonempty
  · by_cases hr_top : r_min = ⊤
    · have hrad_top : ∀ i, subsetRadius (A i) = ⊤ := fun i ↦
        top_unique (hr_top ▸ iInf_le (fun j ↦ subsetRadius (A j)) i)
      by_cases h_all_clop : ∀ i, IsClopen (A i)
      · have hpi_clop : IsClopen (Set.univ.pi A) :=
          ⟨isClosed_set_pi fun i _ ↦ (h_all_clop i).1,
            isOpen_set_pi finite_univ fun i _ ↦ (h_all_clop i).2⟩
        have hAh_eq : Set.univ.pi A_hat = Set.univ.pi A := by
          ext x
          simp only [Set.mem_pi, mem_univ, forall_true_left, A_hat, mem_ofPred_eq]
          refine forall_congr' fun i ↦ ?_
          have hfr : frontier (A i) = ∅ := isClopen_iff_frontier_eq_empty.mp (h_all_clop i)
          simp [hfr]
        rw [subsetCenter_of_isClopen hpi_clop, hAh_eq]
      · push Not at h_all_clop
        obtain ⟨i₀, hi₀_nclop⟩ := h_all_clop
        have hAh_i₀ : A_hat i₀ = ∅ := by
          ext a
          simp only [A_hat, mem_ofPred_eq, hr_top, top_le_iff, mem_empty_iff_false, iff_false,
            not_and]
          intro _ htop
          have hfr : (frontier (A i₀)).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
            hi₀_nclop (isClopen_iff_frontier_eq_empty.mpr h)
          exact infEDist_ne_top hfr htop
        have hpi_Ah_emp : Set.univ.pi A_hat = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro x hx
          have hxi₀ := hx i₀ (mem_univ i₀)
          rw [hAh_i₀] at hxi₀
          exact notMem_empty _ hxi₀
        rw [hpi_Ah_emp, eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxA, hmax⟩ := mem_subsetCenter_iff.mp hx
        have hx_fin : infEDist x (frontier (Set.univ.pi A)) < ⊤ := by
          rw [infEDist_frontier_univ_pi hxA]
          refine (iInf_le _ i₀).trans_lt ?_
          have hfr : (frontier (A i₀)).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
            hi₀_nclop (isClopen_iff_frontier_eq_empty.mpr h)
          exact (infEDist_ne_top hfr).lt_top
        have hex_coord : ∀ j : ι, ∃ yj ∈ A j,
            infEDist x (frontier (Set.univ.pi A)) < infEDist yj (frontier (A j)) := by
          intro j
          by_cases hj_clop : IsClopen (A j)
          · obtain ⟨yj, hyj⟩ := h_all_ne j
            have hfr : frontier (A j) = ∅ := isClopen_iff_frontier_eq_empty.mp hj_clop
            exact ⟨yj, hyj, by simp [hfr, hx_fin]⟩
          · have hj_emp : subsetCenter (A j) = ∅ := by
              by_contra hne
              exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hj_clop).mp
                (nonempty_iff_ne_empty.mpr hne) (hrad_top j)
            have hx_le : infEDist x (frontier (Set.univ.pi A)) ≤
                infEDist (x j) (frontier (A j)) := by
              rw [infEDist_frontier_univ_pi hxA]
              exact iInf_le _ j
            have hj_lt := infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty hj_emp
              (hxA j (mem_univ j))
            by_contra hno
            push Not at hno
            exact (hx_le.trans_lt hj_lt).not_ge (subsetSemiRadius_le_iff.mpr hno)
        choose y hyA hy_gt using hex_coord
        have hy_pi : y ∈ Set.univ.pi A := fun j _ ↦ hyA j
        have h_strict : infEDist x (frontier (Set.univ.pi A)) <
            infEDist y (frontier (Set.univ.pi A)) := by
          rw [infEDist_frontier_univ_pi hy_pi]
          have ⟨jmin, hjmin⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
            (fun j ↦ infEDist (y j) (frontier (A j)))
          have hinf_eq : (⨅ j : ι, infEDist (y j) (frontier (A j))) =
              infEDist (y jmin) (frontier (A jmin)) := by
            rw [← Finset.inf_univ_eq_iInf, hjmin.2]
          rw [hinf_eq]
          exact hy_gt jmin
        exact h_strict.not_ge (hmax y hy_pi)
    · have ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
        (fun j ↦ subsetRadius (A j))
      have hr_eq : r_min = subsetRadius (A i₀) := by
        dsimp [r_min]
        rw [← Finset.inf_univ_eq_iInf, hi₀_eq]
      have hub : ∀ x ∈ Set.univ.pi A,
          infEDist x (frontier (Set.univ.pi A)) ≤ r_min := by
        intro x hx
        rw [infEDist_frontier_univ_pi hx, hr_eq]
        exact (iInf_le _ i₀).trans (infEDist_le_subsetRadius (hx i₀ (mem_univ i₀)))
      by_cases hAh_all : ∀ i, (A_hat i).Nonempty
      · choose x₀ hx₀ using hAh_all
        have hx₀_pi : x₀ ∈ Set.univ.pi A := fun i _ ↦ (hx₀ i).1
        have hx₀_val : infEDist x₀ (frontier (Set.univ.pi A)) = r_min := by
          refine le_antisymm (hub x₀ hx₀_pi) ?_
          rw [infEDist_frontier_univ_pi hx₀_pi]
          exact le_iInf fun i ↦ (hx₀ i).2
        ext x
        rw [mem_subsetCenter_iff]
        constructor
        · rintro ⟨hx_pi, hx_max⟩
          have hx_eq : infEDist x (frontier (Set.univ.pi A)) = r_min :=
            le_antisymm (hub x hx_pi) (hx₀_val ▸ hx_max x₀ hx₀_pi)
          rw [infEDist_frontier_univ_pi hx_pi] at hx_eq
          intro i _
          exact ⟨hx_pi i (mem_univ i), hx_eq ▸ iInf_le _ i⟩
        · intro hx_hat
          have hx_pi : x ∈ Set.univ.pi A := fun i _ ↦ (hx_hat i (mem_univ i)).1
          refine ⟨hx_pi, fun y hy ↦ ?_⟩
          have hx_ge : r_min ≤ infEDist x (frontier (Set.univ.pi A)) := by
            rw [infEDist_frontier_univ_pi hx_pi]
            exact le_iInf fun i ↦ (hx_hat i (mem_univ i)).2
          exact (hub y hy).trans hx_ge
      · push Not at hAh_all
        obtain ⟨j₀, hj₀_emp⟩ := hAh_all
        have hpi_emp : Set.univ.pi A_hat = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro x hx
          have h := hx j₀ (mem_univ j₀)
          rw [hj₀_emp] at h
          exact notMem_empty _ h
        rw [hpi_emp, eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hx_pi, hmax⟩ := mem_subsetCenter_iff.mp hx
        let d₀ := infEDist x (frontier (Set.univ.pi A))
        have hd₀_lt_rmin : d₀ < r_min := by
          have hle : d₀ ≤ infEDist (x j₀) (frontier (A j₀)) := by
            dsimp [d₀]
            rw [infEDist_frontier_univ_pi hx_pi]
            exact iInf_le _ j₀
          have hlt : infEDist (x j₀) (frontier (A j₀)) < r_min := by
            by_contra hge
            push Not at hge
            have hx_hat : x j₀ ∈ A_hat j₀ := ⟨hx_pi j₀ (mem_univ j₀), hge⟩
            rw [hj₀_emp] at hx_hat
            exact notMem_empty _ hx_hat
          exact hle.trans_lt hlt
        have hex_coord : ∀ j : ι, ∃ yj ∈ A j, d₀ < infEDist yj (frontier (A j)) := by
          intro j
          by_cases hj_cent : (subsetCenter (A j)).Nonempty
          · obtain ⟨cj, hcj⟩ := hj_cent
            refine ⟨cj, subsetCenter_subset (A j) hcj, hd₀_lt_rmin.trans_le ?_⟩
            rw [← subsetRadius_eq_infEDist_of_mem hcj]
            exact iInf_le (fun k ↦ subsetRadius (A k)) j
          · have hj_emp' : subsetCenter (A j) = ∅ := not_nonempty_iff_eq_empty.mp hj_cent
            have hd₀_le_j : d₀ ≤ infEDist (x j) (frontier (A j)) := by
              dsimp [d₀]
              rw [infEDist_frontier_univ_pi hx_pi]
              exact iInf_le _ j
            have hj_lt := infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty hj_emp'
              (hx_pi j (mem_univ j))
            by_contra hno
            push Not at hno
            exact (hd₀_le_j.trans_lt hj_lt).not_ge (subsetSemiRadius_le_iff.mpr hno)
        choose y hyA hy_gt using hex_coord
        have hy_pi : y ∈ Set.univ.pi A := fun j _ ↦ hyA j
        have h_strict : d₀ < infEDist y (frontier (Set.univ.pi A)) := by
          rw [infEDist_frontier_univ_pi hy_pi]
          have ⟨jmin, hjmin⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
            (fun j ↦ infEDist (y j) (frontier (A j)))
          have hinf_eq : (⨅ j : ι, infEDist (y j) (frontier (A j))) =
              infEDist (y jmin) (frontier (A jmin)) := by
            rw [← Finset.inf_univ_eq_iInf, hjmin.2]
          rw [hinf_eq]
          exact hy_gt jmin
        exact h_strict.not_ge (hmax y hy_pi)
  · push Not at h_all_ne
    obtain ⟨i₀, hi₀_emp⟩ := h_all_ne
    have hpi_emp : Set.univ.pi A = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have h := hx i₀ (mem_univ i₀)
      rw [hi₀_emp] at h
      exact notMem_empty _ h
    have hpi_Ah_emp : Set.univ.pi A_hat = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have h := (hx i₀ (mem_univ i₀)).1
      rw [hi₀_emp] at h
      exact notMem_empty _ h
    rw [hpi_emp, subsetCenter_empty, hpi_Ah_emp]

/-- For a family of subsets `A : ∀ i, Set (X i)` indexed by a nonempty finite type `ι`, if the
radii `subsetRadius (A i)` are either all finite (`≠ ⊤`) or all infinite (`= ⊤`), then
`subsetRadius (Set.univ.pi A) = ⨅ i : ι, subsetRadius (A i)`. -/
theorem subsetRadius_univ_pi [Nonempty ι] (A : ∀ i, Set (X i))
    (h : (∀ i, subsetRadius (A i) ≠ ⊤) ∨ (∀ i, subsetRadius (A i) = ⊤)) :
    subsetRadius (Set.univ.pi A) = ⨅ i : ι, subsetRadius (A i) := by
  let r_min : ℝ≥0∞ := ⨅ i : ι, subsetRadius (A i)
  rcases h with hfin | htop
  · have hcent_ne : ∀ i, (subsetCenter (A i)).Nonempty := fun i ↦ by
      have hnclop : ¬ IsClopen (A i) := fun hcl ↦ hfin i (subsetRadius_of_isClopen hcl)
      exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hnclop).mpr (hfin i)
    choose c hc using hcent_ne
    have hc_hat : c ∈ subsetCenter (Set.univ.pi A) := by
      rw [subsetCenter_univ_pi A]
      intro i _
      refine ⟨subsetCenter_subset (A i) (hc i), ?_⟩
      rw [← subsetRadius_eq_infEDist_of_mem (hc i)]
      exact iInf_le (fun j ↦ subsetRadius (A j)) i
    have hc_pi : c ∈ Set.univ.pi A := fun i _ ↦ subsetCenter_subset (A i) (hc i)
    rw [subsetRadius_eq_infEDist_of_mem hc_hat, infEDist_frontier_univ_pi hc_pi]
    refine iInf_congr fun i ↦ ?_
    exact (subsetRadius_eq_infEDist_of_mem (hc i)).symm
  · have hr_top : r_min = ⊤ := by simp [r_min, htop]
    rw [show (⨅ i : ι, subsetRadius (A i)) = ⊤ from hr_top]
    by_cases h_all_clop : ∀ i, IsClopen (A i)
    · have hpi_clop : IsClopen (Set.univ.pi A) :=
        ⟨isClosed_set_pi fun i _ ↦ (h_all_clop i).1,
          isOpen_set_pi finite_univ fun i _ ↦ (h_all_clop i).2⟩
      exact subsetRadius_of_isClopen hpi_clop
    · push Not at h_all_clop
      obtain ⟨i₀, hi₀_nclop⟩ := h_all_clop
      have hcent_emp : subsetCenter (Set.univ.pi A) = ∅ := by
        rw [subsetCenter_univ_pi A, eq_empty_iff_forall_notMem]
        intro x hx
        have hxi₀ := hx i₀ (mem_univ i₀)
        have hle_i₀ : r_min ≤ infEDist (x i₀) (frontier (A i₀)) := hxi₀.2
        rw [hr_top] at hle_i₀
        have hfr : (frontier (A i₀)).Nonempty := nonempty_iff_ne_empty.mpr fun hf ↦
          hi₀_nclop (isClopen_iff_frontier_eq_empty.mpr hf)
        exact infEDist_ne_top hfr (top_unique hle_i₀)
      exact subsetRadius_eq_top_of_center_empty hcent_emp

end FiniteProduct

end Papers.arxiv_2406_15772
