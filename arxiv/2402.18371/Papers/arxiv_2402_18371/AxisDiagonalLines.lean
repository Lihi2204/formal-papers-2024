module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Paul Großkopf, Benoît Loridant,
and Wolfgang Steiner, "Intersecting the Twin dragon with rational lines", arXiv:2402.18371 (v1),
https://arxiv.org/abs/2402.18371v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_18371.VerticalLines

/-!
# Horizontal and Diagonal Segment Intersections with the Knuth Twin Dragon

This module formalizes Theorem 3.2 of Section 3 of Shigeki Akiyama, Paul Großkopf, Benoît Loridant,
and Wolfgang Steiner, *Intersecting the Twin dragon with rational lines* (`arXiv:2402.18371v1`):

1. **Four affine/similarity identities**: For `-8/15 < r < 2/15`, the four exact equations
   relating `K ∩ Δ_{0,1,r/2}`, `K ∩ Δ_{1,1,-r}`, and `K ∩ Δ_{1,-1,r/2}` to `K ∩ Δ_{1,0,r}`.
2. **Closed segment and boundary characterizations**: When `r = vertLineParam a` with
   `¬ EndsInAltZeroOne a`, all three intersections `K ∩ Δ_{0,1,r/2}`, `K ∩ Δ_{1,1,-r}`, and
   `K ∩ Δ_{1,-1,r/2}` are closed line segments whose 2D boundary intersections `∂K ∩ Δ` and
   1D relative boundaries `∂(K ∩ Δ)` equal their exact endpoint pairs. At the gluing points of
   overlapping translates, both `(0, 0)` / `(0, 0, 0)` and `(1, 1)` / `(1, 1, 1)` digit prefixes
   are ruled out using Figure 1 unreachability lemmas.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2402_18371`:

* `smul_twinDragon_inter_planarLine_horiz`, `smul_twinDragon_inter_planarLine_antiDiag`,
  `smul_twinDragon_inter_planarLine_diag`, `smul_cube_twinDragon_inter_planarLine_diag`,
  `twinDragonBase_smul_antiDiag_line`, `twinDragonBase_smul_antiDiag_line_ne`.
* `not_hasFiniteRun_boundaryAutomatonAlpha_one_one_g4`,
  `not_hasFiniteRun_boundaryAutomatonAlpha_one_one_one_g3`.
* `twinDragon_inter_planarLine_horiz_vert`, `twinDragon_inter_planarLine_horiz_vert_eq_segment`,
  `frontier_twinDragon_inter_planarLine_horiz_vert`,
  `frontier_subtype_twinDragon_inter_planarLine_horiz_vert`.
* `twinDragon_inter_planarLine_antiDiag_vert`, `frontier_twinDragon_inter_planarLine_antiDiag_vert`,
  `frontier_subtype_twinDragon_inter_planarLine_antiDiag_vert`.
* `twinDragon_inter_planarLine_diag_vert`, `frontier_twinDragon_inter_planarLine_diag_vert`,
  `frontier_subtype_twinDragon_inter_planarLine_diag_vert`.

## Source correspondence

* `arXiv:2402.18371v1`, Section 3, Theorem 3.2 (lines 303–393).

## Formalization notes

None for theorem statements (see `Papers/arxiv_2402_18371/README.md` and
`twinDragonBase_smul_antiDiag_line` / `twinDragonBase_smul_antiDiag_line_ne` for a sign note in the
proof display at `twindragon.tex:331`).
-/

public section

namespace Papers.arxiv_2402_18371

open Computability
open scoped Pointwise Topology

/-! ### Section 1: Four Similarity Identities for `-8/15 < r < 2/15` -/

private lemma complex_smul_eq_mul (c z : ℂ) : (c • z : ℂ) = c * z := rfl

/-- Multiplying the anti-diagonal line `Δ_{1, 1, -r}` by `α = -1 + i` yields the vertical line
`Δ_{1, 0, r}` for every `r : ℝ`. -/
theorem twinDragonBase_smul_antiDiag_line (r : ℝ) :
    twinDragonBase • planarLine 1 1 (-r) = planarLine 1 0 r := by
  ext w; rw [Set.mem_smul_set]; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_planarLine_iff, one_mul, one_mul] at hz
    rw [mem_planarLine_iff, one_mul, zero_mul, add_zero, complex_smul_eq_mul, twinDragonBase_def]
    simp; linarith
  · intro hw
    rw [mem_planarLine_iff, one_mul, zero_mul, add_zero] at hw
    refine ⟨w / twinDragonBase, ?_, mul_div_cancel₀ w twinDragonBase_ne_zero⟩
    rw [mem_planarLine_iff, one_mul, one_mul, div_eq_mul_inv, inv_twinDragonBase]
    simp; linarith

/-- For every nonzero parameter `r ≠ 0`, multiplying the anti-diagonal line `Δ_{1, 1, -r}` by
`α = -1 + i` yields `Δ_{1, 0, r}` and is strictly distinct from `Δ_{1, 0, -r}`. -/
theorem twinDragonBase_smul_antiDiag_line_ne {r : ℝ} (hr : r ≠ 0) :
    twinDragonBase • planarLine 1 1 (-r) ≠ planarLine 1 0 (-r) := by
  rw [twinDragonBase_smul_antiDiag_line]
  intro heq
  have hmem : (r : ℂ) ∈ planarLine 1 0 r := by simp [mem_planarLine_iff]
  rw [heq, mem_planarLine_iff] at hmem
  simp only [Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, add_zero] at hmem
  exact hr (by linarith)

private lemma twinDragonBase_smul_horiz_line (r : ℝ) :
    twinDragonBase • planarLine 0 1 (r / 2) = planarLine 1 1 (-r) := by
  ext w; rw [Set.mem_smul_set]; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_planarLine_iff, zero_mul, one_mul, zero_add] at hz
    rw [mem_planarLine_iff, one_mul, one_mul, complex_smul_eq_mul, twinDragonBase_def]
    simp; linarith
  · intro hw
    rw [mem_planarLine_iff, one_mul, one_mul] at hw
    refine ⟨w / twinDragonBase, ?_, mul_div_cancel₀ w twinDragonBase_ne_zero⟩
    rw [mem_planarLine_iff, zero_mul, one_mul, zero_add, div_eq_mul_inv, inv_twinDragonBase]
    simp; linarith

private lemma twinDragonBase_smul_diag_line (r : ℝ) :
    twinDragonBase • planarLine 1 (-1) (r / 2) = planarLine 0 1 (r / 2) := by
  ext w; rw [Set.mem_smul_set]; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_planarLine_iff, one_mul, neg_one_mul] at hz
    rw [mem_planarLine_iff, zero_mul, one_mul, zero_add, complex_smul_eq_mul, twinDragonBase_def]
    simp; linarith
  · intro hw
    rw [mem_planarLine_iff, zero_mul, one_mul, zero_add] at hw
    refine ⟨w / twinDragonBase, ?_, mul_div_cancel₀ w twinDragonBase_ne_zero⟩
    rw [mem_planarLine_iff, one_mul, neg_one_mul, div_eq_mul_inv, inv_twinDragonBase]
    simp; linarith

private lemma smul_inter_line {c : ℂ} (hc : c ≠ 0) (A B C : Set ℂ) (hAB : c • A = B) :
    c • (A ∩ C) = B ∩ (c • C) := by
  ext w; simp only [Set.mem_smul_set, Set.mem_inter_iff]; constructor
  · rintro ⟨z, ⟨hzA, hzC⟩, rfl⟩; exact ⟨hAB ▸ ⟨z, hzA, rfl⟩, ⟨z, hzC, rfl⟩⟩
  · rintro ⟨hwB, z, hzC, rfl⟩
    have hzA : z ∈ A := by
      rcases Set.mem_smul_set.mp (hAB.symm ▸ hwB) with ⟨z', hz'A, hz'eq⟩
      exact (mul_left_cancel₀ hc hz'eq) ▸ hz'A
    exact ⟨z, ⟨hzA, hzC⟩, rfl⟩

private lemma set_union_add_singleton (S : Set ℂ) (a : ℂ) :
    S ∪ (S + ({a} : Set ℂ)) = S + ({0, a} : Set ℂ) := by
  ext z
  simp only [Set.mem_union, Set.add_singleton, Set.mem_image, Set.mem_add,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hz | ⟨w, hw, rfl⟩)
    · exact ⟨z, hz, 0, Or.inl rfl, add_zero z⟩
    · exact ⟨w, hw, a, Or.inr rfl, rfl⟩
  · rintro ⟨w, hw, u, rfl | rfl, rfl⟩
    · exact Or.inl (by simpa using hw)
    · exact Or.inr ⟨w, hw, rfl⟩

private lemma set_smul_add_distrib (c : ℂ) (S T : Set ℂ) :
    c • (S + T) = c • S + c • T := by
  ext z; simp only [Set.mem_smul_set, Set.mem_add]; constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨c • u, ⟨u, hu, rfl⟩, c • v, ⟨v, hv, rfl⟩, (smul_add c u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, smul_add c u v⟩

private lemma twinDragon_add_one_disjoint_vert {r : ℝ} (hr : r < 2 / 15) :
    Disjoint (twinDragon + ({1} : Set ℂ)) (planarLine 1 0 r) :=
  Set.disjoint_left.mpr fun z hz1 hzL ↦ by
    rw [Set.add_singleton, Set.mem_image] at hz1; rcases hz1 with ⟨w, hw, rfl⟩
    rw [mem_planarLine_iff, one_mul, zero_mul, add_zero] at hzL
    have hre := (re_mem_Icc_of_mem_twinDragon hw).1; simp at hzL; linarith

private lemma twinDragon_add_alpha_disjoint_vert {r : ℝ} (hr : -8 / 15 < r) :
    Disjoint (twinDragon + ({twinDragonBase} : Set ℂ)) (planarLine 1 0 r) :=
  Set.disjoint_left.mpr fun z hz1 hzL ↦ by
    rw [Set.add_singleton, Set.mem_image] at hz1; rcases hz1 with ⟨w, hw, rfl⟩
    rw [mem_planarLine_iff, one_mul, zero_mul, add_zero] at hzL
    have hre := (re_mem_Icc_of_mem_twinDragon hw).2; simp [twinDragonBase_re] at hzL; linarith

private lemma twinDragon_add_I_inter_vert (r : ℝ) :
    (twinDragon + ({Complex.I} : Set ℂ)) ∩ planarLine 1 0 r =
      (twinDragon ∩ planarLine 1 0 r) + ({Complex.I} : Set ℂ) := by
  ext z; simp only [Set.mem_inter_iff, Set.add_singleton, Set.mem_image, mem_planarLine_iff,
    one_mul, zero_mul, add_zero]; constructor
  · rintro ⟨⟨w, hw, rfl⟩, hre⟩; exact ⟨w, ⟨hw, by simpa using hre⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hre⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by simpa using hre⟩

private lemma twinDragon_add_one_inter_horiz (r : ℝ) :
    (twinDragon + ({1} : Set ℂ)) ∩ planarLine 0 1 (r / 2) =
      (twinDragon ∩ planarLine 0 1 (r / 2)) + ({1} : Set ℂ) := by
  ext z; simp only [Set.mem_inter_iff, Set.add_singleton, Set.mem_image, mem_planarLine_iff,
    zero_mul, one_mul, zero_add]; constructor
  · rintro ⟨⟨w, hw, rfl⟩, him⟩; exact ⟨w, ⟨hw, by simpa using him⟩, rfl⟩
  · rintro ⟨w, ⟨hw, him⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by simpa using him⟩

private lemma alpha_sq_smul_twinDragon :
    (twinDragonBase ^ 2) • twinDragon =
      twinDragon ∪ (twinDragon + ({1} : Set ℂ)) ∪
        (twinDragon + ({twinDragonBase} : Set ℂ)) ∪ (twinDragon + ({Complex.I} : Set ℂ)) := by
  rw [pow_two, mul_smul, twinDragonBase_smul_twinDragon, Set.smul_set_union,
    twinDragonBase_smul_twinDragon]
  have h1 : twinDragonBase • (twinDragon + ({1} : Set ℂ)) =
      (twinDragon + ({twinDragonBase} : Set ℂ)) ∪ (twinDragon + ({Complex.I} : Set ℂ)) := by
    have heq : twinDragonBase • (twinDragon + ({1} : Set ℂ)) =
        (twinDragonBase • twinDragon) + ({twinDragonBase} : Set ℂ) := by
      ext z; simp only [Set.mem_smul_set, Set.add_singleton, Set.mem_image]; constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨twinDragonBase • u, ⟨u, hu, rfl⟩, by simp [smul_eq_mul, mul_add]⟩
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u + 1, ⟨u, hu, rfl⟩, by simp [smul_eq_mul, mul_add]⟩
    rw [heq, twinDragonBase_smul_twinDragon, Set.union_add]
    congr 1; ext z; simp only [Set.add_singleton, Set.mem_image]; constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by rw [twinDragonBase_def]; ring⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u + 1, ⟨u, hu, rfl⟩, by rw [twinDragonBase_def]; ring⟩
  rw [h1, ← Set.union_assoc]

/-- For all `r < 2 / 15`, multiplying `K ∩ Δ_{1, 1, -r}` by `α = -1 + i` yields `K ∩ Δ_{1, 0, r}`.
-/
theorem smul_twinDragon_inter_planarLine_antiDiag {r : ℝ} (hr : r < 2 / 15) :
    twinDragonBase • (twinDragon ∩ planarLine 1 1 (-r)) = twinDragon ∩ planarLine 1 0 r := by
  rw [smul_inter_line twinDragonBase_ne_zero _ _ _ twinDragonBase_smul_twinDragon,
    twinDragonBase_smul_antiDiag_line r, Set.union_inter_distrib_right,
    (twinDragon_add_one_disjoint_vert hr).inter_eq, Set.union_empty]

/-- For `-8 / 15 < r < 2 / 15`, `-2i (K ∩ Δ_{0, 1, r/2}) = (K ∩ Δ_{1, 0, r}) + {0, i}`. -/
theorem smul_twinDragon_inter_planarLine_horiz {r : ℝ} (hr1 : -8 / 15 < r) (hr2 : r < 2 / 15) :
    (-2 * Complex.I) • (twinDragon ∩ planarLine 0 1 (r / 2)) =
      (twinDragon ∩ planarLine 1 0 r) + ({0, Complex.I} : Set ℂ) := by
  have hsq : (-2 * Complex.I) = twinDragonBase ^ 2 := twinDragonBase_sq.symm
  have hline : (twinDragonBase ^ 2) • planarLine 0 1 (r / 2) = planarLine 1 0 r := by
    rw [pow_two, mul_smul, twinDragonBase_smul_horiz_line r, twinDragonBase_smul_antiDiag_line r]
  rw [hsq, smul_inter_line (pow_ne_zero 2 twinDragonBase_ne_zero) _ _ _ alpha_sq_smul_twinDragon,
    hline, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
    Set.union_inter_distrib_right, (twinDragon_add_one_disjoint_vert hr2).inter_eq,
    (twinDragon_add_alpha_disjoint_vert hr1).inter_eq, Set.union_empty, Set.union_empty,
    twinDragon_add_I_inter_vert r, set_union_add_singleton]

/-- For all `r : ℝ`, `(-1 + i) (K ∩ Δ_{1, -1, r/2}) = (K ∩ Δ_{0, 1, r/2}) + {0, 1}`. -/
theorem smul_twinDragon_inter_planarLine_diag (r : ℝ) :
    twinDragonBase • (twinDragon ∩ planarLine 1 (-1) (r / 2)) =
      (twinDragon ∩ planarLine 0 1 (r / 2)) + ({0, 1} : Set ℂ) := by
  rw [smul_inter_line twinDragonBase_ne_zero _ _ _ twinDragonBase_smul_twinDragon,
    twinDragonBase_smul_diag_line r, Set.union_inter_distrib_right,
    twinDragon_add_one_inter_horiz r, set_union_add_singleton]

/-- For `-8 / 15 < r < 2 / 15`,
`2(1 + i) (K ∩ Δ_{1, -1, r/2}) = (K ∩ Δ_{1, 0, r}) + {-2i, -i, 0, i}`. -/
theorem smul_cube_twinDragon_inter_planarLine_diag {r : ℝ} (hr1 : -8 / 15 < r) (hr2 : r < 2 / 15) :
    (2 * (1 + Complex.I)) • (twinDragon ∩ planarLine 1 (-1) (r / 2)) =
      (twinDragon ∩ planarLine 1 0 r) +
        ({-2 * Complex.I, -Complex.I, 0, Complex.I} : Set ℂ) := by
  have hcube : (2 * (1 + Complex.I) : ℂ) = (-2 * Complex.I) * twinDragonBase := by
    rw [← twinDragonBase_sq, show twinDragonBase ^ 2 * twinDragonBase = twinDragonBase ^ 3 by ring,
      twinDragonBase_pow_three]; ring
  rw [hcube, mul_smul, smul_twinDragon_inter_planarLine_diag r,
    set_smul_add_distrib, smul_twinDragon_inter_planarLine_horiz hr1 hr2, add_assoc]
  congr 1
  ext z; simp only [Set.mem_add, Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨w, hw, rfl⟩, rfl⟩
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simp [smul_eq_mul])))
    · exact Or.inl (by simp [smul_eq_mul])
    · exact Or.inr (Or.inr (Or.inr (by simp [smul_eq_mul])))
    · exact Or.inr (Or.inl (by simp [smul_eq_mul]; ring))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, -2 * Complex.I, ⟨1, Or.inr rfl, by simp [smul_eq_mul]⟩, by ring⟩
    · exact ⟨Complex.I, Or.inr rfl, -2 * Complex.I, ⟨1, Or.inr rfl, by simp [smul_eq_mul]⟩,
        by ring⟩
    · exact ⟨0, Or.inl rfl, 0, ⟨0, Or.inl rfl, by simp [smul_eq_mul]⟩, by ring⟩
    · exact ⟨Complex.I, Or.inr rfl, 0, ⟨0, Or.inl rfl, by simp [smul_eq_mul]⟩, by ring⟩

/-! ### Section 2: Gluing-Point Unreachability and Topological Line-Boundary Helpers -/

/-- State `g_4` (`3`) is unreachable by `[1, 1]` in `boundaryAutomatonAlpha`. -/
theorem not_hasFiniteRun_boundaryAutomatonAlpha_one_one_g4 (g₀ : Fin 6) :
    ¬ boundaryAutomatonAlpha.HasFiniteRun g₀ 3 [1, 1] := by
  have hdec : ∀ q : Fin 6, boundaryAlphaPathBool q [1, 1] 3 = false := by decide
  rw [hasFiniteRun_boundaryAutomatonAlpha_iff, hdec g₀]; exact Bool.false_ne_true

/-- State `g_3` (`2`) is unreachable by `[1, 1, 1]` in `boundaryAutomatonAlpha`. -/
theorem not_hasFiniteRun_boundaryAutomatonAlpha_one_one_one_g3 (g₀ : Fin 6) :
    ¬ boundaryAutomatonAlpha.HasFiniteRun g₀ 2 [1, 1, 1] := by
  have hdec : ∀ q : Fin 6, boundaryAlphaPathBool q [1, 1, 1] 2 = false := by decide
  rw [hasFiniteRun_boundaryAutomatonAlpha_iff, hdec g₀]; exact Bool.false_ne_true

private lemma smul_interior_twinDragon (c : ℂ) (hc : c ≠ 0) :
    c • interior twinDragon = interior (c • twinDragon) := by
  have heq : ∀ S : Set ℂ, (Homeomorph.mulLeft₀ c hc) '' S = c • S := fun S ↦ by
    ext z
    simp only [Set.mem_image, Set.mem_smul_set, Homeomorph.coe_mulLeft₀, smul_eq_mul]
  rw [← heq, ← heq, ((Homeomorph.mulLeft₀ c hc).image_interior twinDragon).symm]

private lemma mem_interior_twinDragon_of_alpha_mem {z : ℂ}
    (hz : twinDragonBase * z ∈ interior twinDragon) : z ∈ interior twinDragon := by
  have hsub : interior twinDragon ⊆ interior (twinDragonBase • twinDragon) :=
    interior_mono (twinDragonBase_smul_twinDragon ▸ Set.subset_union_left)
  have hz' : twinDragonBase • z ∈ twinDragonBase • interior twinDragon :=
    (smul_interior_twinDragon twinDragonBase twinDragonBase_ne_zero).symm ▸ hsub hz
  rcases Set.mem_smul_set.mp hz' with ⟨w, hw, hwz⟩
  exact (mul_left_cancel₀ twinDragonBase_ne_zero hwz) ▸ hw

private lemma mem_interior_twinDragon_of_alpha_add_one_mem {z : ℂ}
    (hz : twinDragonBase * z ∈ interior (twinDragon + ({1} : Set ℂ))) :
    z ∈ interior twinDragon := by
  have hsub : interior (twinDragon + ({1} : Set ℂ)) ⊆ interior (twinDragonBase • twinDragon) :=
    interior_mono (twinDragonBase_smul_twinDragon ▸ Set.subset_union_right)
  have hz' : twinDragonBase • z ∈ twinDragonBase • interior twinDragon :=
    (smul_interior_twinDragon twinDragonBase twinDragonBase_ne_zero).symm ▸ hsub hz
  rcases Set.mem_smul_set.mp hz' with ⟨w, hw, hwz⟩
  exact (mul_left_cancel₀ twinDragonBase_ne_zero hwz) ▸ hw

private lemma mem_interior_twinDragon_of_alpha_sq_mem {z : ℂ}
    (hz : twinDragonBase ^ 2 * z ∈
      interior twinDragon ∪ interior (twinDragon + ({Complex.I} : Set ℂ))) :
    z ∈ interior twinDragon := by
  have hsub : interior twinDragon ∪ interior (twinDragon + ({Complex.I} : Set ℂ)) ⊆
      interior ((twinDragonBase ^ 2) • twinDragon) := by
    rw [alpha_sq_smul_twinDragon]
    exact Set.union_subset
      (interior_mono (Set.subset_union_left.trans (Set.subset_union_left.trans
        Set.subset_union_left)))
      (interior_mono Set.subset_union_right)
  have hz' : (twinDragonBase ^ 2) • z ∈ (twinDragonBase ^ 2) • interior twinDragon :=
    (smul_interior_twinDragon (twinDragonBase ^ 2)
      (pow_ne_zero 2 twinDragonBase_ne_zero)).symm ▸ hsub hz
  rcases Set.mem_smul_set.mp hz' with ⟨w, hw, hwz⟩
  exact (mul_left_cancel₀ (pow_ne_zero 2 twinDragonBase_ne_zero) hwz) ▸ hw

private lemma mem_interior_twinDragon_of_vert_Ioo {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a)
    {y : ℝ} (hy : y ∈ Set.Ioo (vertLineParam a - 2 / 5) (vertLineParam a + 3 / 5)) :
    (vertLineParam a : ℂ) + (y : ℂ) * Complex.I ∈ interior twinDragon := by
  have hmem : (vertLineParam a : ℂ) + (y : ℂ) * Complex.I ∈
      twinDragon ∩ planarLine 1 0 (vertLineParam a) := by
    rw [twinDragon_inter_planarLine_vert ha]
    exact ⟨by simp, by simpa using Set.Ioo_subset_Icc_self hy⟩
  by_contra hnot
  have hfr : (vertLineParam a : ℂ) + (y : ℂ) * Complex.I ∈
      frontier twinDragon ∩ planarLine 1 0 (vertLineParam a) :=
    ⟨isClosed_twinDragon.frontier_eq ▸ ⟨hmem.1, hnot⟩, hmem.2⟩
  rw [frontier_twinDragon_inter_planarLine_vert ha] at hfr
  rcases hfr with h | h <;> have him := congr_arg Complex.im h <;> simp at him <;>
    linarith [hy.1, hy.2]

private lemma frontier_twinDragon_inter_line_of_Icc_interior {p q c u v : ℝ} {L : ℝ → ℂ}
    (hL_cont : Continuous L) (hL_inj : Function.Injective L) (huv : u < v)
    (hL_line : ∀ t : ℝ, L t ∈ planarLine p q c)
    (hseg : twinDragon ∩ planarLine p q c = L '' Set.Icc u v)
    (hinterior : ∀ t ∈ Set.Ioo u v, L t ∈ interior twinDragon) :
    frontier twinDragon ∩ planarLine p q c = {L u, L v} := by
  ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw_fr, hw_L⟩
    have hw_in : w ∈ L '' Set.Icc u v := hseg ▸ ⟨isClosed_twinDragon.frontier_subset hw_fr, hw_L⟩
    rcases hw_in with ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | htu
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le ht.2 with rfl | htv
      · exact Or.inr rfl
      · exfalso
        rw [isClosed_twinDragon.frontier_eq] at hw_fr
        exact hw_fr.2 (hinterior t ⟨htu, htv⟩)
  · intro hw
    have hwKL : w ∈ twinDragon ∩ planarLine p q c := by
      rw [hseg]
      rcases hw with rfl | rfl
      · exact ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
      · exact ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩
    refine ⟨isClosed_twinDragon.frontier_eq ▸ ⟨hwKL.1, fun hint ↦ ?_⟩, hwKL.2⟩
    have hopen : IsOpen (L ⁻¹' interior twinDragon) := isOpen_interior.preimage hL_cont
    rcases hw with rfl | rfl
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u hint
      have hmem : L (u - ε / 2) ∈ twinDragon ∩ planarLine p q c :=
        ⟨interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left,
          abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε)), hL_line _⟩
      rw [hseg] at hmem; rcases hmem with ⟨t, ht, hteq⟩
      have heq := hL_inj hteq; linarith [ht.1]
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen v hint
      have hmem : L (v + ε / 2) ∈ twinDragon ∩ planarLine p q c :=
        ⟨interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hε)]; exact half_lt_self hε)), hL_line _⟩
      rw [hseg] at hmem; rcases hmem with ⟨t, ht, hteq⟩
      have heq := hL_inj hteq; linarith [ht.2]

private lemma alphaCoding_two_step (d : ℕ → Fin 2) :
    twinDragonBase ^ 2 * alphaCoding d =
      ((d 0 : ℕ) : ℂ) * twinDragonBase + ((d 1 : ℕ) : ℂ) +
        alphaCoding (fun k ↦ d (k + 2)) := by
  have h1 := alphaCoding_cons d
  have h2 := alphaCoding_cons (fun k ↦ d (k + 1))
  have hα := twinDragonBase_ne_zero
  calc twinDragonBase ^ 2 * alphaCoding d
      = twinDragonBase * (twinDragonBase * alphaCoding d) := by ring
    _ = twinDragonBase * (((d 0 : ℕ) : ℂ) + alphaCoding (fun k ↦ d (k + 1))) := by
        rw [h1, mul_add, mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hα]
    _ = ((d 0 : ℕ) : ℂ) * twinDragonBase + twinDragonBase * alphaCoding (fun k ↦ d (k + 1)) := by
        ring
    _ = ((d 0 : ℕ) : ℂ) * twinDragonBase + ((d 1 : ℕ) : ℂ) + alphaCoding (fun k ↦ d (k + 2)) := by
        rw [h2, mul_add, mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hα]; ring

private lemma alpha_sq_prefix_impossible {r : ℝ} (hr1 : -8 / 15 < r) (hr2 : r < 2 / 15)
    {d : ℕ → Fin 2} {y : ℝ}
    (heq : twinDragonBase ^ 2 * alphaCoding d = (r : ℂ) + (y : ℂ) * Complex.I) :
    (d 0 = 0 ∧ d 1 = 0 ∧ alphaCoding (fun k ↦ d (k + 2)) = (r : ℂ) + (y : ℂ) * Complex.I) ∨
    (d 0 = 1 ∧ d 1 = 1 ∧
      alphaCoding (fun k ↦ d (k + 2)) = (r : ℂ) + ((y - 1 : ℝ) : ℂ) * Complex.I) := by
  have h2 := alphaCoding_two_step d
  rw [heq] at h2
  have hmem : alphaCoding (fun k ↦ d (k + 2)) ∈ twinDragon := by
    rw [← range_alphaCoding]; exact ⟨_, rfl⟩
  have hre := re_mem_Icc_of_mem_twinDragon hmem
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hfin2 (d 0) with h0 | h0 <;> rcases hfin2 (d 1) with h1 | h1
  · left; refine ⟨h0, h1, ?_⟩
    rw [h0, h1] at h2
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_mul, add_zero,
      zero_add] at h2
    linear_combination -h2
  · exfalso
    have hsub : alphaCoding (fun k ↦ d (k + 2)) =
        (r : ℂ) + (y : ℂ) * Complex.I - 1 := by
      rw [h0, h1] at h2
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_mul, zero_add,
        Nat.one_mod, Nat.cast_one] at h2
      linear_combination -h2
    have hre_val := congr_arg Complex.re hsub
    simp at hre_val; linarith [hre.1]
  · exfalso
    have hsub : alphaCoding (fun k ↦ d (k + 2)) =
        (r : ℂ) + (y : ℂ) * Complex.I - twinDragonBase := by
      rw [h0, h1] at h2
      simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one, one_mul, Nat.zero_mod,
        Nat.cast_zero, add_zero] at h2
      linear_combination -h2
    have hre_val := congr_arg Complex.re hsub
    simp [twinDragonBase_re] at hre_val; linarith [hre.2]
  · right; refine ⟨h0, h1, ?_⟩
    rw [h0, h1] at h2
    simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one, one_mul] at h2
    have hsub : alphaCoding (fun k ↦ d (k + 2)) =
        (r : ℂ) + (y : ℂ) * Complex.I - (twinDragonBase + 1) := by
      linear_combination -h2
    rw [hsub]
    apply Complex.ext <;> simp [twinDragonBase_def]

/-! ### Section 3: Theorem 3.2 — Horizontal Line `Δ_{0,1,r/2}` -/

private noncomputable def horizMap (r x : ℝ) : ℂ :=
  (x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I

private lemma horizMap_continuous (r : ℝ) : Continuous (horizMap r) :=
  Complex.continuous_ofReal.add continuous_const

private lemma horizMap_injective (r : ℝ) : Function.Injective (horizMap r) := fun x₁ x₂ h ↦ by
  simpa [horizMap] using congr_arg Complex.re h

private lemma horizMap_mem_line (r x : ℝ) : horizMap r x ∈ planarLine 0 1 (r / 2) := by
  simp [horizMap]

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω` and `r = vertLineParam a`,
`K ∩ Δ_{0, 1, r/2}` equals `{z : ℂ | z.im = r / 2 ∧ z.re ∈ [-4/5 - r/2, 1/5 - r/2]}`. -/
theorem twinDragon_inter_planarLine_horiz_vert {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 0 1 (vertLineParam a / 2) =
      {z : ℂ | z.im = vertLineParam a / 2 ∧
        z.re ∈ Set.Icc (-4 / 5 - vertLineParam a / 2) (1 / 5 - vertLineParam a / 2)} := by
  let r := vertLineParam a
  obtain ⟨hr1, hr2⟩ := vertLineParam_mem_Ioo ha
  have hsmul := smul_twinDragon_inter_planarLine_horiz hr1 hr2
  rw [twinDragon_inter_planarLine_vert ha] at hsmul
  ext z
  have hiff : z ∈ twinDragon ∩ planarLine 0 1 (r / 2) ↔
      (-2 * Complex.I) • z ∈ (-2 * Complex.I) • (twinDragon ∩ planarLine 0 1 (r / 2)) := by
    constructor
    · exact fun hz ↦ ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hweq⟩
      exact (mul_left_cancel₀ (by norm_num [Complex.ext_iff] : (-2 * Complex.I : ℂ) ≠ 0) hweq) ▸ hw
  rw [hiff, hsmul, Set.mem_add]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
    complex_smul_eq_mul]
  constructor
  · rintro ⟨u, ⟨hu_re, hu_im⟩, v, hv, huv⟩
    have hz_re : (-2 * Complex.I * z).re = 2 * z.im := by simp
    have hz_im : (-2 * Complex.I * z).im = -2 * z.re := by simp
    rcases hv with rfl | rfl
    · have h1 := congr_arg Complex.re huv; have h2 := congr_arg Complex.im huv
      rw [hz_re] at h1; rw [hz_im] at h2; simp only [add_zero] at h1 h2
      refine ⟨by linarith, ⟨by linarith [hu_im.2], by linarith [hu_im.1]⟩⟩
    · have h1 := congr_arg Complex.re huv; have h2 := congr_arg Complex.im huv
      rw [hz_re] at h1; rw [hz_im] at h2; simp only [Complex.add_re, Complex.I_re, add_zero,
        Complex.add_im, Complex.I_im] at h1 h2
      refine ⟨by linarith, ⟨by linarith [hu_im.2], by linarith [hu_im.1]⟩⟩
  · rintro ⟨hz_im, hz_re1, hz_re2⟩
    by_cases hmid : -2 * z.re ≤ r + 3 / 5
    · refine ⟨-2 * Complex.I * z, ⟨by simp [hz_im]; ring, ?_⟩, 0, Or.inl rfl, by ring⟩
      simp; constructor <;> linarith
    · refine ⟨-2 * Complex.I * z - Complex.I, ⟨by simp [hz_im]; ring, ?_⟩,
        Complex.I, Or.inr rfl, by ring⟩
      simp; constructor <;> linarith

/-- Closed-segment characterization of `K ∩ Δ_{0, 1, vertLineParam a / 2}` for `a : ℕ → Fin 2`
not ending in `(01)^ω`. -/
theorem twinDragon_inter_planarLine_horiz_vert_eq_segment {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 0 1 (vertLineParam a / 2) =
      segment ℝ
        (((-4 / 5 - vertLineParam a / 2 : ℝ) : ℂ) +
          ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I)
        (((1 / 5 - vertLineParam a / 2 : ℝ) : ℂ) +
          ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I) := by
  have hseg : horizMap (vertLineParam a) '' Set.Icc (-4 / 5 - vertLineParam a / 2)
        (1 / 5 - vertLineParam a / 2) =
      segment ℝ
        (((-4 / 5 - vertLineParam a / 2 : ℝ) : ℂ) +
          ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I)
        (((1 / 5 - vertLineParam a / 2 : ℝ) : ℂ) +
          ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I) :=
    (segment_eq_Icc_map (L := horizMap (vertLineParam a))
      (a := -4 / 5 - vertLineParam a / 2) (b := 1 / 5 - vertLineParam a / 2) (by linarith)
      (fun t ↦ by
        dsimp only [horizMap]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring)
      rfl rfl).symm
  rw [twinDragon_inter_planarLine_horiz_vert ha, ← hseg]
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨him, hre⟩
    exact ⟨z.re, hre, Complex.ext (by simp [horizMap]) (by simp [horizMap, him])⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simp [horizMap], by simpa [horizMap] using hx⟩

private lemma frontier_horiz_gluing_not_mem {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    horizMap (vertLineParam a) (-3 / 10 - vertLineParam a / 2) ∉ frontier twinDragon := by
  intro hfr
  let r := vertLineParam a
  obtain ⟨hr1, hr2⟩ := vertLineParam_mem_Ioo ha
  rw [frontier_twinDragon_eq_image_alpha] at hfr
  rcases hfr with ⟨d, hd, hdz⟩
  obtain ⟨r_seq, _, hr_path⟩ :=
    (NBA.mem_language_iff_of_accept_eq_univ boundaryAutomatonAlpha_accept d).mp hd
  have hsq_eq : twinDragonBase ^ 2 * alphaCoding d =
      (r : ℂ) + ((r + 3 / 5 : ℝ) : ℂ) * Complex.I := by
    rw [hdz, twinDragonBase_sq]; apply Complex.ext <;> simp [horizMap] <;> ring
  rcases alpha_sq_prefix_impossible hr1 hr2 hsq_eq with ⟨hd0, hd1, htail⟩ | ⟨hd0, hd1, htail⟩
  · have hstep : boundaryAutomatonAlpha.IsInfiniteRun (fun k ↦ d (k + 2))
        (fun k ↦ r_seq (k + 2)) := fun k ↦ by simpa using hr_path (k + 2)
    have hbd := boundary_path_vert_endpoints ha hstep (by rw [htail]; simp)
    rcases hbd with ⟨hr2_eq, _⟩ | ⟨_, hbad⟩
    · have hw2 : List.ofFn (fun i : Fin 2 ↦ d i) = [0, 0] := by
        simp [List.ofFn_succ, hd0, hd1]
      have hp : boundaryAutomatonAlpha.HasFiniteRun (r_seq 0) 2 [0, 0] := by
        rw [← hw2, ← hr2_eq]; exact hr_path.hasFiniteRun_ofFn_zero 2
      exact not_hasFiniteRun_boundaryAutomatonAlpha_zero_zero_g3 (r_seq 0) hp
    · have him := congr_arg Complex.im (htail.symm.trans hbad)
      simp at him; linarith
  · have hstep : boundaryAutomatonAlpha.IsInfiniteRun (fun k ↦ d (k + 2))
        (fun k ↦ r_seq (k + 2)) := fun k ↦ by simpa using hr_path (k + 2)
    have hbd := boundary_path_vert_endpoints ha hstep (by rw [htail]; simp)
    rcases hbd with ⟨_, hbad⟩ | ⟨hr2_eq, _⟩
    · have him := congr_arg Complex.im (htail.symm.trans hbad)
      simp at him; linarith
    · have hw2 : List.ofFn (fun i : Fin 2 ↦ d i) = [1, 1] := by
        simp [List.ofFn_succ, hd0, hd1]
      have hp : boundaryAutomatonAlpha.HasFiniteRun (r_seq 0) 3 [1, 1] := by
        rw [← hw2, ← hr2_eq]; exact hr_path.hasFiniteRun_ofFn_zero 2
      exact not_hasFiniteRun_boundaryAutomatonAlpha_one_one_g4 (r_seq 0) hp

private lemma interior_horiz_of_Ioo {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) {x : ℝ}
    (hx : x ∈ Set.Ioo (-4 / 5 - vertLineParam a / 2) (1 / 5 - vertLineParam a / 2)) :
    horizMap (vertLineParam a) x ∈ interior twinDragon := by
  let r := vertLineParam a
  rcases lt_trichotomy x (-3 / 10 - r / 2) with hlt | heq | hgt
  · have him : -2 * x - 1 ∈ Set.Ioo (r - 2 / 5) (r + 3 / 5) := by
      dsimp only [r] at hlt ⊢; exact ⟨by linarith, by linarith [hx.1]⟩
    have hint := mem_interior_twinDragon_of_vert_Ioo ha him
    have hint_tr : ((r : ℂ) + ((-2 * x - 1 : ℝ) : ℂ) * Complex.I) + Complex.I ∈
        interior (twinDragon + ({Complex.I} : Set ℂ)) := by
      have himg :
          twinDragon + ({Complex.I} : Set ℂ) = Homeomorph.addRight Complex.I '' twinDragon :=
        Set.add_singleton
      rw [himg, ← (Homeomorph.addRight Complex.I).image_interior]
      exact ⟨_, hint, rfl⟩
    have heq' : twinDragonBase ^ 2 * horizMap r x =
        ((r : ℂ) + ((-2 * x - 1 : ℝ) : ℂ) * Complex.I) + Complex.I := by
      rw [twinDragonBase_sq]
      apply Complex.ext
      · simp [horizMap]; ring
      · simp [horizMap]
    exact mem_interior_twinDragon_of_alpha_sq_mem (Or.inr (heq'.symm ▸ hint_tr))
  · have hmem : horizMap r x ∈ twinDragon := by
      have hkl : horizMap r x ∈ twinDragon ∩ planarLine 0 1 (r / 2) := by
        rw [twinDragon_inter_planarLine_horiz_vert ha]
        exact ⟨by simp [horizMap]; rfl, by simp [horizMap]; constructor <;> linarith [hx.1, hx.2]⟩
      exact hkl.1
    by_contra hnot
    exact frontier_horiz_gluing_not_mem ha
      (heq ▸ isClosed_twinDragon.frontier_eq ▸ ⟨hmem, hnot⟩)
  · have him : -2 * x ∈ Set.Ioo (r - 2 / 5) (r + 3 / 5) := by
      dsimp only [r] at hgt ⊢; exact ⟨by linarith [hx.2], by linarith⟩
    have hint := mem_interior_twinDragon_of_vert_Ioo ha him
    have heq' : twinDragonBase ^ 2 * horizMap r x = (r : ℂ) + ((-2 * x : ℝ) : ℂ) * Complex.I := by
      rw [twinDragonBase_sq]
      apply Complex.ext
      · simp [horizMap]; ring
      · simp [horizMap]
    exact mem_interior_twinDragon_of_alpha_sq_mem (Or.inl (heq'.symm ▸ hint))

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `∂K ∩ Δ_{0, 1, vertLineParam a / 2}` equals the
two horizontal segment endpoints. -/
theorem frontier_twinDragon_inter_planarLine_horiz_vert {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    frontier twinDragon ∩ planarLine 0 1 (vertLineParam a / 2) =
      {((-4 / 5 - vertLineParam a / 2 : ℝ) : ℂ) + ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I,
       ((1 / 5 - vertLineParam a / 2 : ℝ) : ℂ) + ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I} := by
  refine frontier_twinDragon_inter_line_of_Icc_interior (horizMap_continuous (vertLineParam a))
    (horizMap_injective (vertLineParam a)) (by linarith) (horizMap_mem_line (vertLineParam a)) ?_
    (fun x hx ↦ interior_horiz_of_Ioo ha hx)
  rw [twinDragon_inter_planarLine_horiz_vert ha]
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨him, hre⟩
    exact ⟨z.re, hre, Complex.ext (by simp [horizMap]) (by simp [horizMap, him])⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simp [horizMap], by simpa [horizMap] using hx⟩

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, the relative 1D boundary of `K ∩ Δ_{0, 1, r/2}`
inside `Δ_{0, 1, r/2}` (`r = vertLineParam a`) equals its two endpoints. -/
theorem frontier_subtype_twinDragon_inter_planarLine_horiz_vert {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    Subtype.val '' frontier {z : planarLine 0 1 (vertLineParam a / 2) | (z : ℂ) ∈ twinDragon} =
      {((-4 / 5 - vertLineParam a / 2 : ℝ) : ℂ) + ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I,
       ((1 / 5 - vertLineParam a / 2 : ℝ) : ℂ) + ((vertLineParam a / 2 : ℝ) : ℂ) * Complex.I} := by
  let e : ℝ ≃ₜ planarLine 0 1 (vertLineParam a / 2) :=
    { toFun := fun x ↦ ⟨horizMap (vertLineParam a) x, horizMap_mem_line (vertLineParam a) x⟩
      invFun := fun z ↦ (z : ℂ).re
      left_inv := fun x ↦ by simp [horizMap]
      right_inv := fun ⟨z, hz⟩ ↦ by
        rw [mem_planarLine_iff, zero_mul, one_mul, zero_add] at hz
        exact Subtype.ext (Complex.ext (by simp [horizMap]) (by simp [horizMap, hz]))
      continuous_toFun := (horizMap_continuous (vertLineParam a)).subtype_mk fun x ↦
        horizMap_mem_line (vertLineParam a) x
      continuous_invFun := Complex.continuous_re.comp continuous_subtype_val }
  refine frontier_subtype_of_homeomorph_Icc e (by linarith) ?_
  ext x
  have hmem : (e x : ℂ) ∈ twinDragon ↔
      (e x : ℂ) ∈ twinDragon ∩ planarLine 0 1 (vertLineParam a / 2) :=
    ⟨fun h ↦ ⟨h, (e x).prop⟩, fun h ↦ h.1⟩
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hmem, twinDragon_inter_planarLine_horiz_vert ha]
  simp [e, horizMap]

/-! ### Section 4: Theorem 3.2 — Anti-Diagonal Line `Δ_{1,1,-r}` -/

private noncomputable def antiDiagMap (r t : ℝ) : ℂ :=
  -(r : ℂ) * Complex.I + (t : ℂ) * ((1 - Complex.I) / 2)

private lemma antiDiagMap_continuous (r : ℝ) : Continuous (antiDiagMap r) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma antiDiagMap_injective (r : ℝ) : Function.Injective (antiDiagMap r) := fun t₁ t₂ h ↦ by
  have hre := congr_arg Complex.re h
  simp [antiDiagMap] at hre; linarith

private lemma antiDiagMap_mem_line (r t : ℝ) : antiDiagMap r t ∈ planarLine 1 1 (-r) := by
  simp [antiDiagMap]; ring

private lemma twinDragonBase_mul_antiDiagMap (r t : ℝ) :
    twinDragonBase * antiDiagMap r t = (r : ℂ) + ((r + t : ℝ) : ℂ) * Complex.I := by
  rw [twinDragonBase_def]; apply Complex.ext <;> simp [antiDiagMap] <;> ring

private lemma antiDiagMap_left_ep (r : ℝ) :
    antiDiagMap r (-2 / 5) = ((-1 / 5 : ℝ) : ℂ) + ((1 / 5 - r : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [antiDiagMap] <;> ring

private lemma antiDiagMap_right_ep (r : ℝ) :
    antiDiagMap r (3 / 5) = ((3 / 10 : ℝ) : ℂ) - ((3 / 10 + r : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [antiDiagMap] <;> ring

private lemma twinDragon_inter_antiDiag_eq_image {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 1 1 (-vertLineParam a) =
      antiDiagMap (vertLineParam a) '' Set.Icc (-2 / 5) (3 / 5) := by
  let r := vertLineParam a
  obtain ⟨_, hr2⟩ := vertLineParam_mem_Ioo ha
  have hsmul := smul_twinDragon_inter_planarLine_antiDiag hr2
  rw [twinDragon_inter_planarLine_vert ha] at hsmul
  ext z
  have hiff : z ∈ twinDragon ∩ planarLine 1 1 (-r) ↔
      twinDragonBase • z ∈ twinDragonBase • (twinDragon ∩ planarLine 1 1 (-r)) := by
    constructor
    · exact fun hz ↦ ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hweq⟩
      exact (mul_left_cancel₀ twinDragonBase_ne_zero hweq) ▸ hw
  rw [hiff, hsmul]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image, complex_smul_eq_mul]
  constructor
  · rintro ⟨hz_re, hz_im⟩
    refine ⟨(twinDragonBase * z).im - r, ⟨by linarith [hz_im.1], by linarith [hz_im.2]⟩, ?_⟩
    apply mul_left_cancel₀ twinDragonBase_ne_zero
    rw [twinDragonBase_mul_antiDiagMap]
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      exact hz_re.symm
    · simp; ring
  · rintro ⟨t, ht, rfl⟩
    rw [twinDragonBase_mul_antiDiagMap]
    exact ⟨by simp, by simp; constructor <;> linarith [ht.1, ht.2]⟩

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `K ∩ Δ_{1, 1, -vertLineParam a}` is the closed
segment from `-1/5 + (1/5 - r)i` to `3/10 - (3/10 + r)i` (`r = vertLineParam a`). -/
theorem twinDragon_inter_planarLine_antiDiag_vert {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 1 1 (-vertLineParam a) =
      segment ℝ
        (((-1 / 5 : ℝ) : ℂ) + ((1 / 5 - vertLineParam a : ℝ) : ℂ) * Complex.I)
        (((3 / 10 : ℝ) : ℂ) - ((3 / 10 + vertLineParam a : ℝ) : ℂ) * Complex.I) := by
  let r := vertLineParam a
  rw [twinDragon_inter_antiDiag_eq_image ha]
  refine (segment_eq_Icc_map (L := antiDiagMap r) (a := -2 / 5) (b := 3 / 5) (by norm_num)
    (fun t ↦ by
      dsimp only [antiDiagMap]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring)
    (antiDiagMap_left_ep r) (antiDiagMap_right_ep r)).symm

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `∂K ∩ Δ_{1, 1, -vertLineParam a}` equals the two
anti-diagonal segment endpoints. -/
theorem frontier_twinDragon_inter_planarLine_antiDiag_vert {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    frontier twinDragon ∩ planarLine 1 1 (-vertLineParam a) =
      {((-1 / 5 : ℝ) : ℂ) + ((1 / 5 - vertLineParam a : ℝ) : ℂ) * Complex.I,
       ((3 / 10 : ℝ) : ℂ) - ((3 / 10 + vertLineParam a : ℝ) : ℂ) * Complex.I} := by
  let r := vertLineParam a
  rw [← antiDiagMap_left_ep r, ← antiDiagMap_right_ep r]
  refine frontier_twinDragon_inter_line_of_Icc_interior (antiDiagMap_continuous r)
    (antiDiagMap_injective r) (by norm_num) (antiDiagMap_mem_line r)
    (twinDragon_inter_antiDiag_eq_image ha) fun t ht ↦ ?_
  refine mem_interior_twinDragon_of_alpha_mem ?_
  rw [twinDragonBase_mul_antiDiagMap]
  exact mem_interior_twinDragon_of_vert_Ioo ha ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, the relative 1D boundary of `K ∩ Δ_{1, 1, -r}`
inside `Δ_{1, 1, -r}` (`r = vertLineParam a`) equals its two endpoints. -/
theorem frontier_subtype_twinDragon_inter_planarLine_antiDiag_vert {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    Subtype.val '' frontier {z : planarLine 1 1 (-vertLineParam a) | (z : ℂ) ∈ twinDragon} =
      {((-1 / 5 : ℝ) : ℂ) + ((1 / 5 - vertLineParam a : ℝ) : ℂ) * Complex.I,
       ((3 / 10 : ℝ) : ℂ) - ((3 / 10 + vertLineParam a : ℝ) : ℂ) * Complex.I} := by
  let r := vertLineParam a
  let e : ℝ ≃ₜ planarLine 1 1 (-r) :=
    { toFun := fun t ↦ ⟨antiDiagMap r t, antiDiagMap_mem_line r t⟩
      invFun := fun z ↦ 2 * (z : ℂ).re
      left_inv := fun t ↦ by simp [antiDiagMap]; ring
      right_inv := fun ⟨z, hz⟩ ↦ by
        rw [mem_planarLine_iff, one_mul, one_mul] at hz
        exact Subtype.ext (Complex.ext
          (by simp [antiDiagMap]; ring) (by simp [antiDiagMap]; linarith))
      continuous_toFun := (antiDiagMap_continuous r).subtype_mk fun t ↦ antiDiagMap_mem_line r t
      continuous_invFun :=
        continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val) }
  rw [← antiDiagMap_left_ep r, ← antiDiagMap_right_ep r]
  refine frontier_subtype_of_homeomorph_Icc e (by norm_num) ?_
  ext t
  have hmem : (e t : ℂ) ∈ twinDragon ↔ (e t : ℂ) ∈ twinDragon ∩ planarLine 1 1 (-r) :=
    ⟨fun h ↦ ⟨h, (e t).prop⟩, fun h ↦ h.1⟩
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hmem, twinDragon_inter_antiDiag_eq_image ha]
  simp only [Set.mem_image, e]
  exact ⟨fun ⟨s, hs, hseq⟩ ↦ (antiDiagMap_injective r hseq) ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩

/-! ### Section 5: Theorem 3.2 — Diagonal Line `Δ_{1,-1,r/2}` -/

private noncomputable def diagMap (r t : ℝ) : ℂ :=
  ((r / 2 + t : ℝ) : ℂ) + (t : ℂ) * Complex.I

private lemma diagMap_continuous (r : ℝ) : Continuous (diagMap r) :=
  (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add
    (Complex.continuous_ofReal.mul continuous_const)

private lemma diagMap_injective (r : ℝ) : Function.Injective (diagMap r) := fun t₁ t₂ h ↦ by
  simpa [diagMap] using congr_arg Complex.im h

private lemma diagMap_mem_line (r t : ℝ) : diagMap r t ∈ planarLine 1 (-1) (r / 2) := by
  simp [diagMap]

private lemma twinDragonBase_mul_diagMap (r t : ℝ) :
    twinDragonBase * diagMap r t = horizMap r (-2 * t - r / 2) := by
  rw [twinDragonBase_def]
  apply Complex.ext
  · simp [diagMap, horizMap]; ring
  · simp [diagMap, horizMap]

private lemma diagMap_left_ep (r : ℝ) :
    diagMap r (-3 / 5) = ((-3 / 5 + r / 2 : ℝ) : ℂ) - ((3 / 5 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [diagMap]; ring
  · simp [diagMap]; ring

private lemma diagMap_right_ep (r : ℝ) :
    diagMap r (2 / 5) = ((2 / 5 + r / 2 : ℝ) : ℂ) + ((2 / 5 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [diagMap]; ring
  · simp [diagMap]

private lemma twinDragon_inter_diag_eq_image {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 1 (-1) (vertLineParam a / 2) =
      diagMap (vertLineParam a) '' Set.Icc (-3 / 5) (2 / 5) := by
  let r := vertLineParam a
  have hsmul := smul_twinDragon_inter_planarLine_diag r
  rw [twinDragon_inter_planarLine_horiz_vert ha] at hsmul
  ext z
  have hiff : z ∈ twinDragon ∩ planarLine 1 (-1) (r / 2) ↔
      twinDragonBase • z ∈ twinDragonBase • (twinDragon ∩ planarLine 1 (-1) (r / 2)) := by
    constructor
    · exact fun hz ↦ ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hweq⟩
      exact (mul_left_cancel₀ twinDragonBase_ne_zero hweq) ▸ hw
  rw [hiff, hsmul, Set.mem_add]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_image, complex_smul_eq_mul]
  constructor
  · rintro ⟨u, ⟨hu_im, hu_re⟩, v, hv, huv⟩
    rcases hv with rfl | rfl
    · have h1 := congr_arg Complex.re huv; have h2 := congr_arg Complex.im huv
      rw [twinDragonBase_def] at h1 h2; simp at h1 h2
      have hre' : z.re = r / 2 + z.im := by dsimp only [r]; linarith
      have him' : z.im ∈ Set.Icc (-3 / 5 : ℝ) (2 / 5) :=
        ⟨by linarith [hu_re.1, hu_re.2], by linarith [hu_re.1, hu_re.2]⟩
      refine ⟨z.im, him', Complex.ext ?_ (by simp [diagMap])⟩
      simp only [diagMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      dsimp only [r] at hre' ⊢; exact hre'.symm
    · have h1 := congr_arg Complex.re huv; have h2 := congr_arg Complex.im huv
      rw [twinDragonBase_def] at h1 h2; simp at h1 h2
      have hre' : z.re = r / 2 + z.im := by dsimp only [r]; linarith
      have him' : z.im ∈ Set.Icc (-3 / 5 : ℝ) (2 / 5) :=
        ⟨by linarith [hu_re.1, hu_re.2], by linarith [hu_re.1, hu_re.2]⟩
      refine ⟨z.im, him', Complex.ext ?_ (by simp [diagMap])⟩
      simp only [diagMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
      dsimp only [r] at hre' ⊢; exact hre'.symm
  · rintro ⟨t, ht, rfl⟩
    rw [twinDragonBase_mul_diagMap]
    by_cases hmid : -2 * t - r / 2 ≤ 1 / 5 - r / 2
    · refine ⟨horizMap (vertLineParam a) (-2 * t - vertLineParam a / 2),
        ⟨by simp [horizMap], ?_⟩, 0, Or.inl rfl, ?_⟩
      · simp [horizMap]; constructor <;> linarith [ht.1, ht.2]
      · simp [horizMap]
    · refine ⟨horizMap (vertLineParam a) (-2 * t - vertLineParam a / 2 - 1),
        ⟨by simp [horizMap], ?_⟩, 1, Or.inr rfl, ?_⟩
      · simp [horizMap]; constructor <;> linarith [ht.1, ht.2]
      · apply Complex.ext <;> simp [horizMap]

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `K ∩ Δ_{1, -1, vertLineParam a / 2}` is the closed
segment from `-3/5 + r/2 - 3/5 i` to `2/5 + r/2 + 2/5 i` (`r = vertLineParam a`). -/
theorem twinDragon_inter_planarLine_diag_vert {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    twinDragon ∩ planarLine 1 (-1) (vertLineParam a / 2) =
      segment ℝ
        (((-3 / 5 + vertLineParam a / 2 : ℝ) : ℂ) - ((3 / 5 : ℝ) : ℂ) * Complex.I)
        (((2 / 5 + vertLineParam a / 2 : ℝ) : ℂ) + ((2 / 5 : ℝ) : ℂ) * Complex.I) := by
  let r := vertLineParam a
  rw [twinDragon_inter_diag_eq_image ha]
  refine (segment_eq_Icc_map (L := diagMap r) (a := -3 / 5) (b := 2 / 5) (by norm_num)
    (fun t ↦ by dsimp only [diagMap]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring)
    (diagMap_left_ep r) (diagMap_right_ep r)).symm

private lemma frontier_diag_gluing_not_mem {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) :
    diagMap (vertLineParam a) (-1 / 10) ∉ frontier twinDragon := by
  intro hfr
  let r := vertLineParam a
  obtain ⟨hr1, hr2⟩ := vertLineParam_mem_Ioo ha
  rw [frontier_twinDragon_eq_image_alpha] at hfr
  rcases hfr with ⟨d, hd, hdz⟩
  obtain ⟨r_seq, _, hr_path⟩ :=
    (NBA.mem_language_iff_of_accept_eq_univ boundaryAutomatonAlpha_accept d).mp hd
  have h1 := alphaCoding_cons d
  have hmul1 : twinDragonBase * alphaCoding d =
      ((d 0 : ℕ) : ℂ) + alphaCoding (fun k ↦ d (k + 1)) := by
    rw [h1, mul_add, mul_div_cancel₀ _ twinDragonBase_ne_zero,
      mul_div_cancel₀ _ twinDragonBase_ne_zero]
  have hmul1' : twinDragonBase * alphaCoding d = horizMap r (1 / 5 - r / 2) := by
    rw [hdz, twinDragonBase_mul_diagMap]; congr 1; ring
  rw [hmul1'] at hmul1
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hfin2 (d 0) with hd0 | hd0
  · have htail1 : alphaCoding (fun k ↦ d (k + 1)) = horizMap r (1 / 5 - r / 2) := by
      rw [hd0] at hmul1
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add] at hmul1
      exact hmul1.symm
    have hsq_eq : twinDragonBase ^ 2 * alphaCoding (fun k ↦ d (k + 1)) =
        (r : ℂ) + ((r - 2 / 5 : ℝ) : ℂ) * Complex.I := by
      rw [htail1, twinDragonBase_sq]
      apply Complex.ext
      · simp [horizMap]; ring
      · simp [horizMap]; ring
    rcases alpha_sq_prefix_impossible hr1 hr2 hsq_eq with ⟨hd1, hd2, htail3⟩ | ⟨_, _, htail3⟩
    · have hstep : boundaryAutomatonAlpha.IsInfiniteRun (fun k ↦ d (k + 1 + 2))
          (fun k ↦ r_seq (k + 1 + 2)) := fun k ↦ by simpa using hr_path (k + 1 + 2)
      have hbd := boundary_path_vert_endpoints ha hstep (by rw [htail3]; simp)
      rcases hbd with ⟨_, hbad⟩ | ⟨hr3_eq, _⟩
      · have him := congr_arg Complex.im (htail3.symm.trans hbad); simp at him; linarith
      · have hw3 : List.ofFn (fun i : Fin 3 ↦ d i) = [0, 0, 0] := by
          simp [List.ofFn_succ, hd0, hd1, hd2]
        have hp : boundaryAutomatonAlpha.HasFiniteRun (r_seq 0) 3 [0, 0, 0] := by
          rw [← hw3, ← hr3_eq]; exact hr_path.hasFiniteRun_ofFn_zero 3
        exact not_hasFiniteRun_boundaryAutomatonAlpha_zero_zero_zero_g4 (r_seq 0) hp
    · have hmemK : alphaCoding (fun k ↦ d (k + 1 + 2)) ∈ twinDragon := by
        rw [← range_alphaCoding]; exact ⟨_, rfl⟩
      have hkl : alphaCoding (fun k ↦ d (k + 1 + 2)) ∈ twinDragon ∩ planarLine 1 0 r :=
        ⟨hmemK, by rw [htail3]; dsimp only [r]; simp⟩
      dsimp only [r] at hkl
      rw [twinDragon_inter_planarLine_vert ha] at hkl
      have him := hkl.2.1; rw [htail3] at him; simp at him; linarith
  · have htail1 : alphaCoding (fun k ↦ d (k + 1)) = horizMap r (-4 / 5 - r / 2) := by
      rw [hd0] at hmul1
      simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one] at hmul1
      have hsub : alphaCoding (fun k ↦ d (k + 1)) = horizMap r (1 / 5 - r / 2) - 1 := by
        linear_combination -hmul1
      rw [hsub]
      apply Complex.ext
      · simp [horizMap]; ring
      · simp [horizMap]
    have hsq_eq : twinDragonBase ^ 2 * alphaCoding (fun k ↦ d (k + 1)) =
        (r : ℂ) + ((r + 8 / 5 : ℝ) : ℂ) * Complex.I := by
      rw [htail1, twinDragonBase_sq]
      apply Complex.ext
      · simp [horizMap]; ring
      · simp [horizMap]; ring
    rcases alpha_sq_prefix_impossible hr1 hr2 hsq_eq with ⟨_, _, htail3⟩ | ⟨hd1, hd2, htail3⟩
    · have hmemK : alphaCoding (fun k ↦ d (k + 1 + 2)) ∈ twinDragon := by
        rw [← range_alphaCoding]; exact ⟨_, rfl⟩
      have hkl : alphaCoding (fun k ↦ d (k + 1 + 2)) ∈ twinDragon ∩ planarLine 1 0 r :=
        ⟨hmemK, by rw [htail3]; dsimp only [r]; simp⟩
      dsimp only [r] at hkl
      rw [twinDragon_inter_planarLine_vert ha] at hkl
      have him := hkl.2.2; rw [htail3] at him; simp at him; linarith
    · have hstep : boundaryAutomatonAlpha.IsInfiniteRun (fun k ↦ d (k + 1 + 2))
          (fun k ↦ r_seq (k + 1 + 2)) := fun k ↦ by simpa using hr_path (k + 1 + 2)
      have hbd := boundary_path_vert_endpoints ha hstep (by rw [htail3]; simp)
      rcases hbd with ⟨hr3_eq, _⟩ | ⟨_, hbad⟩
      · have hw3 : List.ofFn (fun i : Fin 3 ↦ d i) = [1, 1, 1] := by
          simp [List.ofFn_succ, hd0, hd1, hd2]
        have hp : boundaryAutomatonAlpha.HasFiniteRun (r_seq 0) 2 [1, 1, 1] := by
          rw [← hw3, ← hr3_eq]; exact hr_path.hasFiniteRun_ofFn_zero 3
        exact not_hasFiniteRun_boundaryAutomatonAlpha_one_one_one_g3 (r_seq 0) hp
      · have him := congr_arg Complex.im (htail3.symm.trans hbad); simp at him; linarith

private lemma interior_diag_of_Ioo {a : ℕ → Fin 2} (ha : ¬ EndsInAltZeroOne a) {t : ℝ}
    (ht : t ∈ Set.Ioo (-3 / 5 : ℝ) (2 / 5)) :
    diagMap (vertLineParam a) t ∈ interior twinDragon := by
  let r := vertLineParam a
  rcases lt_trichotomy t (-1 / 10 : ℝ) with hlt | heq | hgt
  · have hx : -2 * t - r / 2 - 1 ∈ Set.Ioo (-4 / 5 - r / 2) (1 / 5 - r / 2) :=
      ⟨by linarith, by linarith [ht.1]⟩
    have hint := interior_horiz_of_Ioo ha hx
    have hint_tr : horizMap r (-2 * t - r / 2 - 1) + 1 ∈ interior (twinDragon + ({1} : Set ℂ)) := by
      have himg : twinDragon + ({1} : Set ℂ) = Homeomorph.addRight 1 '' twinDragon :=
        Set.add_singleton
      rw [himg, ← (Homeomorph.addRight 1).image_interior]
      exact ⟨_, hint, rfl⟩
    have heq' : twinDragonBase * diagMap r t = horizMap r (-2 * t - r / 2 - 1) + 1 := by
      rw [twinDragonBase_mul_diagMap]
      apply Complex.ext <;> simp [horizMap]
    exact mem_interior_twinDragon_of_alpha_add_one_mem (heq'.symm ▸ hint_tr)
  · have hmem : diagMap r t ∈ twinDragon := by
      have hkl : diagMap r t ∈ twinDragon ∩ planarLine 1 (-1) (r / 2) := by
        rw [twinDragon_inter_diag_eq_image ha]
        exact ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
      exact hkl.1
    by_contra hnot
    exact frontier_diag_gluing_not_mem ha
      (heq ▸ isClosed_twinDragon.frontier_eq ▸ ⟨hmem, hnot⟩)
  · have hx : -2 * t - r / 2 ∈ Set.Ioo (-4 / 5 - r / 2) (1 / 5 - r / 2) :=
      ⟨by linarith [ht.2], by linarith⟩
    have hint := interior_horiz_of_Ioo ha hx
    exact mem_interior_twinDragon_of_alpha_mem ((twinDragonBase_mul_diagMap r t).symm ▸ hint)

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, `∂K ∩ Δ_{1, -1, vertLineParam a / 2}` equals the
two diagonal segment endpoints. -/
theorem frontier_twinDragon_inter_planarLine_diag_vert {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    frontier twinDragon ∩ planarLine 1 (-1) (vertLineParam a / 2) =
      {((-3 / 5 + vertLineParam a / 2 : ℝ) : ℂ) - ((3 / 5 : ℝ) : ℂ) * Complex.I,
       ((2 / 5 + vertLineParam a / 2 : ℝ) : ℂ) + ((2 / 5 : ℝ) : ℂ) * Complex.I} := by
  let r := vertLineParam a
  rw [← diagMap_left_ep r, ← diagMap_right_ep r]
  exact frontier_twinDragon_inter_line_of_Icc_interior (diagMap_continuous r)
    (diagMap_injective r) (by norm_num) (diagMap_mem_line r)
    (twinDragon_inter_diag_eq_image ha) fun t ht ↦ interior_diag_of_Ioo ha ht

/-- For `a : ℕ → Fin 2` not ending in `(01)^ω`, the relative 1D boundary of `K ∩ Δ_{1, -1, r/2}`
inside `Δ_{1, -1, r/2}` (`r = vertLineParam a`) equals its two endpoints. -/
theorem frontier_subtype_twinDragon_inter_planarLine_diag_vert {a : ℕ → Fin 2}
    (ha : ¬ EndsInAltZeroOne a) :
    Subtype.val '' frontier {z : planarLine 1 (-1) (vertLineParam a / 2) | (z : ℂ) ∈ twinDragon} =
      {((-3 / 5 + vertLineParam a / 2 : ℝ) : ℂ) - ((3 / 5 : ℝ) : ℂ) * Complex.I,
       ((2 / 5 + vertLineParam a / 2 : ℝ) : ℂ) + ((2 / 5 : ℝ) : ℂ) * Complex.I} := by
  let r := vertLineParam a
  let e : ℝ ≃ₜ planarLine 1 (-1) (r / 2) :=
    { toFun := fun t ↦ ⟨diagMap r t, diagMap_mem_line r t⟩
      invFun := fun z ↦ (z : ℂ).im
      left_inv := fun t ↦ by simp [diagMap]
      right_inv := fun ⟨z, hz⟩ ↦ by
        rw [mem_planarLine_iff, one_mul, neg_one_mul] at hz
        exact Subtype.ext (Complex.ext (by simp [diagMap]; linarith) (by simp [diagMap]))
      continuous_toFun := (diagMap_continuous r).subtype_mk fun t ↦ diagMap_mem_line r t
      continuous_invFun := Complex.continuous_im.comp continuous_subtype_val }
  rw [← diagMap_left_ep r, ← diagMap_right_ep r]
  refine frontier_subtype_of_homeomorph_Icc e (by norm_num) ?_
  ext t
  have hmem : (e t : ℂ) ∈ twinDragon ↔ (e t : ℂ) ∈ twinDragon ∩ planarLine 1 (-1) (r / 2) :=
    ⟨fun h ↦ ⟨h, (e t).prop⟩, fun h ↦ h.1⟩
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hmem]
  dsimp only [r]
  rw [twinDragon_inter_diag_eq_image ha]
  simp only [Set.mem_image, e]
  exact ⟨fun ⟨s, hs, hseq⟩ ↦ (diagMap_injective r hseq) ▸ hs, fun ht ↦ ⟨t, ht, rfl⟩⟩

end Papers.arxiv_2402_18371
