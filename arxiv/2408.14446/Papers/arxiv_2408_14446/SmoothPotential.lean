module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.EulerLagrange

/-!
# Literal Smooth-Solution Refutation and Convex-Array Additive Potentials

This module formalizes in Lean with standard axioms the structural properties of Definition 3.14
(`Definition_smooth_solution`, `eq_rectangle_condition_2`) in Section 3.4 of Gorin–Kenyon
(`arXiv:2408.14446`):

1. **Refutation of unrestricted `eq_rectangle_condition_2`**:
   `not_isLiteralSmoothELSolution_of_exists_false` proves that whenever `r ≠ 0` and `I` has at
   least one `false` entry, no `HeightFun` satisfies `IsLiteralSmoothELSolution`.
2. **Chordal-bipartite additive decomposition and `HasAdditiveELPotential` for convex arrays**:
   `exists_additive_decomp_of_horiz_convex` proves that any real matrix additive on active `2 × 2`
   subrectangles of a horizontally convex `0/1` array decomposes as `α u + β v`, and
   `IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray` deduces `HasAdditiveELPotential`
   for every repaired smooth EL solution on a convex array.

## Main declarations

* `Papers.arxiv_2408_14446.not_isLiteralSmoothELSolution_of_exists_false`: refutation of literal
  `eq_rectangle_condition_2` when `I` has a zero entry and `r ≠ 0`.
* `Papers.arxiv_2408_14446.exists_additive_decomp_of_horiz_convex`: combinatorial `α u + β v`
  decomposition on horizontally convex `0/1` arrays.
* `Papers.arxiv_2408_14446.IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray`: additive
  potential theorem for smooth EL solutions on convex arrays.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{Definition_smooth_solution}`, `\label{eq_rectangle_condition_2}`:
  `not_isLiteralSmoothELSolution_of_exists_false`,
  `IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray`.

## Formalization Notes

In `Definition_smooth_solution` (`6v_perm4.tex:544-548`), `eq_rectangle_condition_2` cannot hold
literally when `r ≠ 0` and `I u₀ v₀ = false` for some cell; restricting to rectangles with positive
quadrant limits (`IsSmoothELSolution`) yields `HasAdditiveELPotential` automatically whenever
`IsConvexArray I`.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 3. Refutation of Literal `eq_rectangle_condition_2` and Convex-Array Potentials -/

/-- **Counterexample to literal `Definition_smooth_solution` (`eq_rectangle_condition_2`,
`6v_perm4.tex:544-548`)**: whenever `r ≠ 0` and `I u₀ v₀ = false` for at least one cell `(u₀, v₀)`,
NO `h : HeightFun` satisfies `IsLiteralSmoothELSolution x y I r c C h` (because at the midpoint of
`cellIoo x y u₀ v₀`, `g = 0` forces `Real.log 0 = 0`, while one of the four subrectangles
covering `[δ, 1 - δ]²` has positive integral `∫ g > 0`). -/
theorem not_isLiteralSmoothELSolution_of_exists_false {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) {r : ℝ} (hr : r ≠ 0) (c C : ℝ)
    (hfalse : ∃ u₀ v₀, I u₀ v₀ = false) (h : HeightFun) :
    ¬ IsLiteralSmoothELSolution x y I r c C h := by
  rintro ⟨_, g, gCell, hg, hel⟩
  obtain ⟨u₀, v₀, hI0⟩ := hfalse
  let s₀ := (x u₀.castSucc + x u₀.succ) / 2
  let t₀ := (y v₀.castSucc + y v₀.succ) / 2
  have hs₀_cell : s₀ ∈ Set.Ioo (x u₀.castSucc) (x u₀.succ) := by
    have hlt := x.strictMono u₀.castSucc_lt_succ
    dsimp [s₀]; exact ⟨by linarith, by linarith⟩
  have ht₀_cell : t₀ ∈ Set.Ioo (y v₀.castSucc) (y v₀.succ) := by
    have hlt := y.strictMono v₀.castSucc_lt_succ
    dsimp [t₀]; exact ⟨by linarith, by linarith⟩
  have hs₀_Ioo : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (x.mem_Icc_zero_one u₀.castSucc).1 hs₀_cell.1,
     lt_of_lt_of_le hs₀_cell.2 (x.mem_Icc_zero_one u₀.succ).2⟩
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (y.mem_Icc_zero_one v₀.castSucc).1 ht₀_cell.1,
     lt_of_lt_of_le ht₀_cell.2 (y.mem_Icc_zero_one v₀.succ).2⟩
  -- All 4 quadrant limits at `(s₀, t₀)` equal `gCell u₀ v₀ s₀ t₀ = 0`.
  have hleft_x : x.leftCellIdx s₀ hs₀_Ioo.1 hs₀_Ioo.2.le = u₀ := by
    obtain ⟨h1, h2⟩ := x.mem_leftCellIdx hs₀_Ioo.1 hs₀_Ioo.2.le
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, hs₀_cell.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [hs₀_cell.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  have hright_x : x.rightCellIdx s₀ hs₀_Ioo.1.le hs₀_Ioo.2 = u₀ := by
    obtain ⟨h1, h2⟩ := x.mem_rightCellIdx hs₀_Ioo.1.le hs₀_Ioo.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, hs₀_cell.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [hs₀_cell.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  have hleft_y : y.leftCellIdx t₀ ht₀_Ioo.1 ht₀_Ioo.2.le = v₀ := by
    obtain ⟨h1, h2⟩ := y.mem_leftCellIdx ht₀_Ioo.1 ht₀_Ioo.2.le
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, ht₀_cell.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [ht₀_cell.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  have hright_y : y.rightCellIdx t₀ ht₀_Ioo.1.le ht₀_Ioo.2 = v₀ := by
    obtain ⟨h1, h2⟩ := y.mem_rightCellIdx ht₀_Ioo.1.le ht₀_Ioo.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h2, ht₀_cell.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [ht₀_cell.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  have hg0_val : gCell u₀ v₀ s₀ t₀ = 0 :=
    hg.2.2.2.2.2.1 u₀ v₀ hI0 (s₀, t₀) ⟨⟨hs₀_cell.1.le, hs₀_cell.2.le⟩,
      ⟨ht₀_cell.1.le, ht₀_cell.2.le⟩⟩
  have hqLL : quadLimLL g s₀ t₀ = 0 := by
    rw [hg.quadLimLL_eq hs₀_Ioo ht₀_Ioo, hleft_x, hleft_y, hg0_val]
  have hqRR : quadLimRR g s₀ t₀ = 0 := by
    rw [hg.quadLimRR_eq hs₀_Ioo ht₀_Ioo, hright_x, hright_y, hg0_val]
  have hqLR : quadLimLR g s₀ t₀ = 0 := by
    rw [hg.quadLimLR_eq hs₀_Ioo ht₀_Ioo, hleft_x, hright_y, hg0_val]
  have hqRL : quadLimRL g s₀ t₀ = 0 := by
    rw [hg.quadLimRL_eq hs₀_Ioo ht₀_Ioo, hright_x, hleft_y, hg0_val]
  -- Pick `δ ∈ (0, 1/8)` smaller than `s₀, 1 - s₀, t₀, 1 - t₀`.
  let δ := min (1 / 8 : ℝ) (min (min (s₀ / 2) ((1 - s₀) / 2)) (min (t₀ / 2) ((1 - t₀) / 2)))
  have hδ_pos : 0 < δ := lt_min (by norm_num)
    (lt_min (lt_min (half_pos hs₀_Ioo.1) (half_pos (sub_pos.mpr hs₀_Ioo.2)))
      (lt_min (half_pos ht₀_Ioo.1) (half_pos (sub_pos.mpr ht₀_Ioo.2))))
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_s1 : δ < s₀ := (min_le_right _ _).trans_lt
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hs₀_Ioo.1))
  have hδ_s2 : s₀ < 1 - δ := by
    have h1 : δ ≤ (1 - s₀) / 2 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith [hs₀_Ioo.2]
  have hδ_t1 : δ < t₀ := (min_le_right _ _).trans_lt
    (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ht₀_Ioo.1))
  have hδ_t2 : t₀ < 1 - δ := by
    have h1 : δ ≤ (1 - t₀) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [ht₀_Ioo.2]
  -- Each of the 4 subrectangles of `[δ, 1 - δ]²` around `(s₀, t₀)` gets integral `0` from `hel`.
  have hint_zero : ∀ {a₁ a₂ b₁ b₂ : ℝ}, 0 < a₁ → a₁ ≤ a₂ → a₂ < 1 → 0 < b₁ → b₁ ≤ b₂ → b₂ < 1 →
      (quadLimLL g a₁ b₁ * quadLimRR g a₂ b₂) / (quadLimLR g a₁ b₂ * quadLimRL g a₂ b₁) = 0 →
      h.toPermuton.toMeasure.real (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) = 0 := by
    intro a₁ a₂ b₁ b₂ ha1 ha12 ha2 hb1 hb12 hb2 hquot0
    have h1 := hel ha1 ha12 ha2 hb1 hb12 hb2
    rw [hquot0, Real.log_zero, zero_sub, neg_eq_zero, mul_eq_zero, mul_eq_zero] at h1
    have hint0 : (∫ t in b₁..b₂, ∫ s in a₁..a₂, g (s, t)) = 0 := by
      rcases h1 with (h2 | hr0) | hi
      · norm_num at h2
      · exact absurd hr0 hr
      · exact hi
    rw [hg.toMeasure_eq_withDensity, measureReal_def,
      withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
      ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
      ENNReal.toReal_ofReal
        (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hg.1 p),
      setIntegral_rect_indep hg.integrable ha1.le ha12 ha2.le hb1.le hb12 hb2.le, hint0]
  have hr1 : h.toPermuton.toMeasure.real (Set.Icc δ s₀ ×ˢ Set.Icc δ t₀) = 0 :=
    hint_zero hδ_pos hδ_s1.le hs₀_Ioo.2 hδ_pos hδ_t1.le ht₀_Ioo.2 (by rw [hqRR]; simp)
  have hr2 : h.toPermuton.toMeasure.real (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc t₀ (1 - δ)) = 0 :=
    hint_zero hs₀_Ioo.1 hδ_s2.le (by linarith) ht₀_Ioo.1 hδ_t2.le (by linarith) (by rw [hqLL]; simp)
  have hr3 : h.toPermuton.toMeasure.real (Set.Icc δ s₀ ×ˢ Set.Icc t₀ (1 - δ)) = 0 :=
    hint_zero hδ_pos hδ_s1.le hs₀_Ioo.2 ht₀_Ioo.1 hδ_t2.le (by linarith) (by rw [hqRL]; simp)
  have hr4 : h.toPermuton.toMeasure.real (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc δ t₀) = 0 :=
    hint_zero hs₀_Ioo.1 hδ_s2.le (by linarith) hδ_pos hδ_t1.le ht₀_Ioo.2 (by rw [hqLR]; simp)
  have hbox0 : h.toPermuton.toMeasure.real (Set.Icc δ (1 - δ) ×ˢ Set.Icc δ (1 - δ)) = 0 := by
    have hcov : Set.Icc δ (1 - δ) ×ˢ Set.Icc δ (1 - δ) ⊆
        ((Set.Icc δ s₀ ×ˢ Set.Icc δ t₀) ∪ (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc t₀ (1 - δ))) ∪
        ((Set.Icc δ s₀ ×ˢ Set.Icc t₀ (1 - δ)) ∪ (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc δ t₀)) := by
      rintro ⟨s, t⟩ ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
      rcases le_total s s₀ with hs | hs <;> rcases le_total t t₀ with ht | ht
      · exact Or.inl (Or.inl ⟨⟨hs1, hs⟩, ⟨ht1, ht⟩⟩)
      · exact Or.inr (Or.inl ⟨⟨hs1, hs⟩, ⟨ht, ht2⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨hs, hs2⟩, ⟨ht1, ht⟩⟩)
      · exact Or.inl (Or.inr ⟨⟨hs, hs2⟩, ⟨ht, ht2⟩⟩)
    refine le_antisymm ?_ measureReal_nonneg
    calc h.toPermuton.toMeasure.real (Set.Icc δ (1 - δ) ×ˢ Set.Icc δ (1 - δ))
        ≤ h.toPermuton.toMeasure.real
            (((Set.Icc δ s₀ ×ˢ Set.Icc δ t₀) ∪ (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc t₀ (1 - δ))) ∪
             ((Set.Icc δ s₀ ×ˢ Set.Icc t₀ (1 - δ)) ∪ (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc δ t₀))) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ (h.toPermuton.toMeasure.real (Set.Icc δ s₀ ×ˢ Set.Icc δ t₀) +
           h.toPermuton.toMeasure.real (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc t₀ (1 - δ))) +
          (h.toPermuton.toMeasure.real (Set.Icc δ s₀ ×ˢ Set.Icc t₀ (1 - δ)) +
           h.toPermuton.toMeasure.real (Set.Icc s₀ (1 - δ) ×ˢ Set.Icc δ t₀)) :=
          (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
            (measureReal_union_le _ _))
      _ = 0 := by rw [hr1, hr2, hr3, hr4]; ring
  -- On the other hand, `[0, 1]² \ [δ, 1 - δ]²` is covered by 4 boundary strips of mass `δ` each,
  -- so `μ_h([δ, 1 - δ]²) ≥ 1 - 4 * δ ≥ 1 / 2`!
  have hbox_lb : 1 / 2 ≤ h.toPermuton.toMeasure.real (Set.Icc δ (1 - δ) ×ˢ Set.Icc δ (1 - δ)) := by
    have hcov_sq : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        (Set.Icc δ (1 - δ) ×ˢ Set.Icc δ (1 - δ)) ∪
        (((Set.Icc 0 δ ×ˢ Set.Icc 0 1) ∪ (Set.Icc (1 - δ) 1 ×ˢ Set.Icc 0 1)) ∪
         ((Set.Icc 0 1 ×ˢ Set.Icc 0 δ) ∪ (Set.Icc 0 1 ×ˢ Set.Icc (1 - δ) 1))) := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
      by_cases hs_lo : s < δ
      · exact Or.inr (Or.inl (Or.inl ⟨⟨hs0, hs_lo.le⟩, ⟨ht0, ht1⟩⟩))
      · by_cases hs_hi : 1 - δ < s
        · exact Or.inr (Or.inl (Or.inr ⟨⟨hs_hi.le, hs1⟩, ⟨ht0, ht1⟩⟩))
        · by_cases ht_lo : t < δ
          · exact Or.inr (Or.inr (Or.inl ⟨⟨hs0, hs1⟩, ⟨ht0, ht_lo.le⟩⟩))
          · by_cases ht_hi : 1 - δ < t
            · exact Or.inr (Or.inr (Or.inr ⟨⟨hs0, hs1⟩, ⟨ht_hi.le, ht1⟩⟩))
            · exact Or.inl ⟨⟨le_of_not_gt hs_lo, le_of_not_gt hs_hi⟩,
                ⟨le_of_not_gt ht_lo, le_of_not_gt ht_hi⟩⟩
    have hsq1 : h.toPermuton.toMeasure.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
      rw [h.measureReal_Icc_one_prod_zero_toPermuton ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
        h.zero_left 1 ⟨zero_le_one, le_rfl⟩]
    have hm1 := h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_fst le_rfl hδ_pos.le (by linarith)
    have hm2 : h.toPermuton.toMeasure.real (Set.Icc (1 - δ) 1 ×ˢ Set.Icc 0 1) = 1 - (1 - δ) :=
      h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_fst (by linarith) (by linarith) le_rfl
    have hm3 := h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_snd le_rfl hδ_pos.le (by linarith)
    have hm4 : h.toPermuton.toMeasure.real (Set.Icc 0 1 ×ˢ Set.Icc (1 - δ) 1) = 1 - (1 - δ) :=
      h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_snd (by linarith) (by linarith) le_rfl
    have hub := (measureReal_mono (μ := h.toPermuton.toMeasure) hcov_sq (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
          (measureReal_union_le _ _)))))
    rw [hsq1, hm1, hm2, hm3, hm4] at hub
    linarith
  linarith

/-- Finite combinatorial chordal-bipartite decomposition: on any horizontally convex array `I`,
any real matrix `M` satisfying `M u₁ v₁ + M u₂ v₂ = M u₁ v₂ + M u₂ v₁` on every active `2 × 2`
subrectangle decomposes as `M u v = α u + β v` on `{ (u, v) | I u v = true }`. -/
theorem exists_additive_decomp_of_horiz_convex {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (hhoriz : ∀ (u : Fin k) {v₁ v₂ v₃ : Fin l},
      v₁ ≤ v₂ → v₂ ≤ v₃ → I u v₁ = true → I u v₃ = true → I u v₂ = true)
    (M : Matrix (Fin k) (Fin l) ℝ)
    (hrect : ∀ u₁ u₂ v₁ v₂, I u₁ v₁ = true → I u₁ v₂ = true →
      I u₂ v₂ = true → I u₂ v₁ = true → M u₁ v₁ + M u₂ v₂ = M u₁ v₂ + M u₂ v₁) :
    ∃ (α : Fin k → ℝ) (β : Fin l → ℝ), ∀ u v, I u v = true → M u v = α u + β v := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, fun _ ↦ 0, fun u ↦ Fin.elim0 u⟩
  | succ k ih =>
    let I' : Matrix (Fin k) (Fin l) Bool := Matrix.of fun u v ↦ I u.castSucc v
    let M' : Matrix (Fin k) (Fin l) ℝ := Matrix.of fun u v ↦ M u.castSucc v
    obtain ⟨α₀, β₀, h₀⟩ := ih I'
      (fun u _ _ _ h1 h2 ha hb ↦ hhoriz u.castSucc h1 h2 ha hb) M'
      (fun u₁ u₂ v₁ v₂ h1 h2 h3 h4 ↦ hrect u₁.castSucc u₂.castSucc v₁ v₂ h1 h2 h3 h4)
    let u_last : Fin (k + 1) := Fin.last k
    -- Adjacency and walk-connectivity of columns in the first `k` rows.
    let Adj : Fin l → Fin l → Prop := fun v w ↦
      ∃ u : Fin k, I u.castSucc v = true ∧ I u.castSucc w = true
    have hAdj_symm : ∀ {v w}, Adj v w → Adj w v := fun ⟨u, h1, h2⟩ ↦ ⟨u, h2, h1⟩
    -- Key chordal-bipartite walk lemma by strong induction on walk length `n`:
    -- if `v` and `w` are active in `u_last` and connected by an `n`-step `Adj`-walk, then
    -- `M u_last v - β₀ v = M u_last w - β₀ w`.
    have hwalk_eq : ∀ (n : ℕ), ∀ (c : Fin (n + 1) → Fin l),
        (∀ i : Fin n, Adj (c i.castSucc) (c i.succ)) →
        I u_last (c 0) = true → I u_last (c (Fin.last n)) = true →
        M u_last (c 0) - β₀ (c 0) = M u_last (c (Fin.last n)) - β₀ (c (Fin.last n)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro c hc h0 hlast
        have h1step : ∀ {v w : Fin l}, Adj v w → I u_last v = true → I u_last w = true →
            M u_last v - β₀ v = M u_last w - β₀ w := by
          rintro v w ⟨u, huv, huw⟩ hlv hlw
          have hr := hrect u.castSucc u_last v w huv huw hlw hlv
          have h1 := h₀ u v huv; have h2 := h₀ u w huw
          dsimp [M'] at h1 h2
          linarith
        rcases eq_or_ne (c 0) (c (Fin.last n)) with heq | hne
        · rw [heq]
        rcases n with _ | n₁
        · exact absurd rfl hne
        rcases n₁ with _ | n₂
        · exact h1step (hc 0) h0 hlast
        -- Walk length `m := n₂ + 2 ≥ 2`. Reduce `c (Fin.last m) < c 0` to `c 0 < c (Fin.last m)` by
        -- reversing `c`.
        let m := n₂ + 2
        have hm_def : m = n₂ + 2 := rfl
        have hwlog : ∀ (d : Fin (m + 1) → Fin l),
            (∀ i : Fin m, Adj (d i.castSucc) (d i.succ)) →
            I u_last (d 0) = true → I u_last (d (Fin.last m)) = true →
            d 0 < d (Fin.last m) →
            M u_last (d 0) - β₀ (d 0) = M u_last (d (Fin.last m)) - β₀ (d (Fin.last m)) := by
          intro d hd hd0 hdm hlt_vw
          set v := d 0; set w := d (Fin.last m)
          by_cases hmid : ∃ j : Fin (m + 1), 0 < j.val ∧ j.val < m ∧ v ≤ d j ∧ d j ≤ w
          · obtain ⟨j, hj0, hjm, hvj, hjw⟩ := hmid
            have hIj : I u_last (d j) = true := hhoriz u_last hvj hjw hd0 hdm
            -- Split `d` at `j` into prefix (`j.val < m`) and suffix (`m - j.val < m`).
            let d₁ : Fin (j.val + 1) → Fin l := fun i ↦ d ⟨i.val, by omega⟩
            have hd₁ : ∀ i : Fin j.val, Adj (d₁ i.castSucc) (d₁ i.succ) := fun i ↦ by
              let i' : Fin m := ⟨i.val, i.isLt.trans hjm⟩
              exact hd i'
            have heq1 := ihn j.val hjm d₁ hd₁ hd0 hIj
            let d₂ : Fin ((m - j.val) + 1) → Fin l := fun i ↦ d ⟨j.val + i.val, by omega⟩
            have hd₂ : ∀ i : Fin (m - j.val), Adj (d₂ i.castSucc) (d₂ i.succ) := fun i ↦ by
              let i' : Fin m := ⟨j.val + i.val, by omega⟩
              have hc1 : d₂ i.castSucc = d i'.castSucc :=
                congrArg d (Fin.ext (by dsimp [i']))
              have hc2 : d₂ i.succ = d i'.succ := congrArg d (Fin.ext (by dsimp [i']; omega))
              rw [hc1, hc2]; exact hd i'
            have hd₂0 : d₂ 0 = d j := congrArg d (Fin.ext (by simp))
            have hd₂last : d₂ (Fin.last (m - j.val)) = w :=
              congrArg d (Fin.ext (by change j.val + (m - j.val) = m; omega))
            have heq2 := ihn (m - j.val) (by omega) d₂ hd₂ (hd₂0 ▸ hIj) (hd₂last ▸ hdm)
            have hd₁last : d₁ (Fin.last j.val) = d j := congrArg d (Fin.ext rfl)
            rw [hd₁last] at heq1
            rw [hd₂0, hd₂last] at heq2
            exact heq1.trans heq2
          · push Not at hmid
            -- No interior vertex `d j` (`0 < j < m`) lies in `[v, w]`.
            let j1 : Fin (m + 1) := ⟨1, by omega⟩
            have hj1_val : j1.val = 1 := rfl
            have hj1_out : ¬ (v ≤ d j1 ∧ d j1 ≤ w) := fun h ↦
              absurd h.2 (not_le.mpr (hmid j1 zero_lt_one (by omega) h.1))
            by_cases hw_lt_1 : w < d j1
            · -- Step 0 (`d 0 = v` to `d 1 > w`) straddles `w`!
              obtain ⟨u₀, hu₀_v, hu₀_1⟩ := hd 0
              have hu₀_w : I u₀.castSucc w = true :=
                hhoriz u₀.castSucc hlt_vw.le hw_lt_1.le hu₀_v hu₀_1
              exact h1step ⟨u₀, hu₀_v, hu₀_w⟩ hd0 hdm
            · have h1_lt_v : d j1 < v := by
                by_contra hge
                exact hj1_out ⟨le_of_not_gt hge, le_of_not_gt hw_lt_1⟩
              -- Find the smallest `k_idx ∈ {1, …, m}` with `w ≤ d k_idx`.
              let S_ge := Finset.univ.filter fun q : Fin (m + 1) ↦ 1 ≤ q.val ∧ w ≤ d q
              have hS_ne : S_ge.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨by rw [Fin.val_last]; omega, le_rfl⟩⟩⟩
              set q₀ := S_ge.min' hS_ne
              obtain ⟨hq₀_ge1, hq₀_w⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_ge hS_ne)).2
              have hq₀_gt1 : 1 < q₀.val := by
                by_contra hle1
                have heq1 : q₀ = j1 := Fin.ext (by omega)
                change w ≤ d q₀ at hq₀_w
                rw [heq1] at hq₀_w
                exact not_lt_of_ge hq₀_w (h1_lt_v.trans hlt_vw)
              let prev_step : Fin m := ⟨q₀.val - 1, by omega⟩
              have hprev_succ : prev_step.succ = q₀ := Fin.ext (by dsimp [prev_step]; omega)
              have hprev_not : prev_step.castSucc ∉ S_ge := fun hm ↦ by
                have hle := Finset.min'_le S_ge _ hm
                change q₀.val ≤ q₀.val - 1 at hle; omega
              have hprev_lt_w : d prev_step.castSucc < w := by
                by_contra hge
                exact hprev_not (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, ⟨by dsimp [prev_step]; omega, le_of_not_gt hge⟩⟩)
              have hprev_lt_v : d prev_step.castSucc < v := by
                by_contra hge
                have hle_w := hmid prev_step.castSucc (by dsimp [prev_step]; omega)
                  (by dsimp [prev_step]; omega) (le_of_not_gt hge)
                exact not_lt_of_ge (le_of_lt hprev_lt_w) hle_w
              obtain ⟨u_p, hu_p1, hu_p2⟩ := hd prev_step
              rw [hprev_succ] at hu_p2
              have huv : I u_p.castSucc v = true :=
                hhoriz u_p.castSucc hprev_lt_v.le (hlt_vw.le.trans hq₀_w) hu_p1 hu_p2
              have huw : I u_p.castSucc w = true :=
                hhoriz u_p.castSucc (hprev_lt_v.trans hlt_vw).le hq₀_w hu_p1 hu_p2
              exact h1step ⟨u_p, huv, huw⟩ hd0 hdm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hwlog c hc h0 hlast hlt
        · let crev : Fin (m + 1) → Fin l := fun i ↦ c i.rev
          have hcrev : ∀ i : Fin m, Adj (crev i.castSucc) (crev i.succ) := fun i ↦ by
            dsimp [crev]
            rw [Fin.rev_castSucc, Fin.rev_succ]
            exact hAdj_symm (hc i.rev)
          have hcrev0 : crev 0 = c (Fin.last m) := by simp [crev]
          have hcrevm : crev (Fin.last m) = c 0 := by simp [crev]
          have heq_rev := hwlog crev hcrev (hcrev0.symm ▸ hlast) (hcrevm.symm ▸ h0)
            (by rw [hcrev0, hcrevm]; exact hgt)
          rw [hcrev0, hcrevm] at heq_rev
          exact heq_rev.symm
    -- Define `Conn v w` as existence of an `Adj`-walk from `v` to `w`.
    let Conn : Fin l → Fin l → Prop := fun v w ↦
      ∃ (n : ℕ) (c : Fin (n + 1) → Fin l),
        (∀ i : Fin n, Adj (c i.castSucc) (c i.succ)) ∧ c 0 = v ∧ c (Fin.last n) = w
    have hConn_refl : ∀ v, Conn v v := fun v ↦ ⟨0, fun _ ↦ v, Fin.elim0, rfl, rfl⟩
    have hConn_symm : ∀ {v w}, Conn v w → Conn w v := by
      rintro v w ⟨n, c, hc, rfl, rfl⟩
      refine ⟨n, fun i ↦ c i.rev, fun i ↦ ?_, by simp, by simp⟩
      dsimp only
      rw [Fin.rev_castSucc, Fin.rev_succ]; exact hAdj_symm (hc i.rev)
    have hConn_trans : ∀ {v₁ v₂ v₃}, Conn v₁ v₂ → Conn v₂ v₃ → Conn v₁ v₃ := by
      rintro v₁ v₂ v₃ ⟨n₁, c₁, hc₁, rfl, h12⟩ ⟨n₂, c₂, hc₂, rfl, rfl⟩
      refine ⟨n₁ + n₂, fun i ↦ if h : i.val ≤ n₁ then c₁ ⟨i.val, Nat.lt_succ_of_le h⟩
        else c₂ ⟨i.val - n₁, by omega⟩, fun i ↦ ?_, by simp, ?_⟩
      · by_cases hlt : i.val < n₁
        · have h1 : i.castSucc.val ≤ n₁ := by rw [Fin.val_castSucc]; omega
          have h2 : i.succ.val ≤ n₁ := by rw [Fin.val_succ]; omega
          simp only [h1, h2, ↓reduceDIte]
          exact hc₁ ⟨i.val, hlt⟩
        · by_cases heq : i.val = n₁
          · have h1 : i.castSucc.val ≤ n₁ := by rw [Fin.val_castSucc]; omega
            have h2 : ¬ i.succ.val ≤ n₁ := by rw [Fin.val_succ]; omega
            simp only [h1, h2, ↓reduceDIte]
            let j₀ : Fin n₂ := ⟨0, by omega⟩
            have hc1_eq : c₁ ⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ = c₂ j₀.castSucc := by
              rw [show c₁ ⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ = c₁ (Fin.last n₁) from
                congrArg c₁ (Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; exact heq)), h12]
              exact congrArg c₂ (Fin.ext (by dsimp [j₀]))
            have hc2_eq : c₂ ⟨i.succ.val - n₁, by omega⟩ = c₂ j₀.succ :=
              congrArg c₂ (Fin.ext (by dsimp [j₀]; omega))
            rw [hc1_eq, hc2_eq]
            exact hc₂ j₀
          · have h1 : ¬ i.castSucc.val ≤ n₁ := by rw [Fin.val_castSucc]; omega
            have h2 : ¬ i.succ.val ≤ n₁ := by rw [Fin.val_succ]; omega
            simp only [h1, h2, ↓reduceDIte]
            let j : Fin n₂ := ⟨i.val - n₁, by omega⟩
            have hc1_eq : c₂ ⟨i.castSucc.val - n₁, by omega⟩ = c₂ j.castSucc :=
              congrArg c₂ (Fin.ext (by dsimp [j]))
            have hc2_eq : c₂ ⟨i.succ.val - n₁, by omega⟩ = c₂ j.succ :=
              congrArg c₂ (Fin.ext (by dsimp [j]; omega))
            rw [hc1_eq, hc2_eq]
            exact hc₂ j
      · have hn : ¬ (Fin.last (n₁ + n₂)).val ≤ n₁ ∨ n₂ = 0 := by rw [Fin.val_last]; omega
        rcases hn with hnot | rfl
        · simp only [hnot, ↓reduceDIte]
          exact congrArg c₂ (Fin.ext (by simp))
        · simp only [Fin.val_last, Nat.add_zero, le_rfl, ↓reduceDIte]
          exact h12
    -- Adjust `(α₀, β₀)` on `Conn`-components meeting `u_last`.
    by_cases hex_last : ∃ v₀ : Fin l, I u_last v₀ = true
    · obtain ⟨v_base, hv_base⟩ := hex_last
      let α_last := M u_last v_base - β₀ v_base
      let δ_col : Fin l → ℝ := fun v ↦
        if h : ∃ w : Fin l, I u_last w = true ∧ Conn w v then
          (M u_last (Classical.choose h) - β₀ (Classical.choose h)) - α_last
        else 0
      have hδ_col_eq : ∀ {v w : Fin l}, I u_last w = true → Conn w v →
          δ_col v = (M u_last w - β₀ w) - α_last := by
        intro v w hlw hcwv
        have hex : ∃ w' : Fin l, I u_last w' = true ∧ Conn w' v := ⟨w, hlw, hcwv⟩
        dsimp only [δ_col]; simp only [hex, ↓reduceDIte]
        obtain ⟨hlw', hcw'v⟩ := Classical.choose_spec hex
        obtain ⟨n, c, hc, hc0, hclast⟩ := hConn_trans hcw'v (hConn_symm hcwv)
        have hwalk := hwalk_eq n c hc (hc0.symm ▸ hlw') (hclast.symm ▸ hlw)
        rw [hc0, hclast] at hwalk; rw [hwalk]
      have hδ_col_conn : ∀ {v₁ v₂ : Fin l}, Conn v₁ v₂ → δ_col v₁ = δ_col v₂ := by
        intro v₁ v₂ hc12
        by_cases h1 : ∃ w : Fin l, I u_last w = true ∧ Conn w v₁
        · obtain ⟨w, hlw, hcw1⟩ := h1
          rw [hδ_col_eq hlw hcw1, hδ_col_eq hlw (hConn_trans hcw1 hc12)]
        · have h2 : ¬ ∃ w : Fin l, I u_last w = true ∧ Conn w v₂ := fun ⟨w, hlw, hcw2⟩ ↦
            h1 ⟨w, hlw, hConn_trans hcw2 (hConn_symm hc12)⟩
          dsimp only [δ_col]; simp only [h1, h2, ↓reduceDIte]
      let δ_row : Fin k → ℝ := fun u ↦
        if h : ∃ v : Fin l, I u.castSucc v = true then δ_col (Classical.choose h) else 0
      refine ⟨Fin.snoc (fun u ↦ α₀ u - δ_row u) α_last, fun v ↦ β₀ v + δ_col v, fun u v huv ↦ ?_⟩
      refine Fin.lastCases ?_ (fun u' huv' ↦ ?_) u huv
      · intro hlv
        dsimp only
        rw [Fin.snoc_last, hδ_col_eq hlv (hConn_refl v)]
        ring
      · rw [Fin.snoc_castSucc]
        have hex_u' : ∃ w : Fin l, I u'.castSucc w = true := ⟨v, huv'⟩
        have hδ_r : δ_row u' = δ_col v := by
          dsimp only [δ_row]; simp only [hex_u', ↓reduceDIte]
          have hw := Classical.choose_spec hex_u'
          exact hδ_col_conn ⟨1, fun i ↦ if i = 0 then Classical.choose hex_u' else v,
            fun i ↦ by fin_cases i; exact ⟨u', hw, huv'⟩, rfl, by simp⟩
        have h0_eq := h₀ u' v huv'
        dsimp [M'] at h0_eq
        rw [hδ_r, h0_eq]; ring
    · push Not at hex_last
      refine ⟨Fin.snoc α₀ 0, β₀, fun u v huv ↦ ?_⟩
      refine Fin.lastCases ?_ (fun u' huv' ↦ ?_) u huv
      · intro hlv; exact absurd hlv (hex_last v)
      · rw [Fin.snoc_castSucc]; exact h₀ u' v huv'

/-- **Additive potential theorem for convex arrays**: for any `IsConvexArray I` and `0 < c`, every
repaired smooth EL solution `IsSmoothELSolution x y I r c C h` (`h` represented by `(g, gCell)`)
satisfies `HasAdditiveELPotential x y I r g`. -/
theorem IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray {k l : ℕ}
    {x : UnitGrid k} {y : UnitGrid l} {I : Matrix (Fin k) (Fin l) Bool}
    (hI : IsConvexArray I) {r c C : ℝ} (hc : 0 < c) {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0) :
    HasAdditiveELPotential x y I r g := by
  classical
  -- Step 1: Identify `q(s, t) := s * t - ∫_0^t ∫_0^s (1 - g(a, b))` with `t - h s t` on `[0, 1]²`,
  -- and define `L(s, t) := log(g(s, t)) - 2 * r * q(s, t)`.
  let q : ℝ → ℝ → ℝ := fun s t ↦ s * t - ∫ b in (0 : ℝ)..t, ∫ a in (0 : ℝ)..s, (1 - g (a, b))
  have h1mg_int : Integrable (fun p : ℝ × ℝ ↦ 1 - g p) Permuton.indep.toMeasure :=
    (integrable_const 1).sub hg.integrable
  have hq_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      q s t = (Permuton.indep.toMeasure.withDensity fun p ↦ ENNReal.ofReal (g p)).real
        (Set.Icc 0 s ×ˢ Set.Icc 0 t) := by
    intro s hs t ht
    dsimp only [q]
    rw [← setIntegral_rect_indep h1mg_int le_rfl hs.1 hs.2 le_rfl ht.1 ht.2,
      integral_sub (integrableOn_const (hs := measure_ne_top _ _)) hg.integrable.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]
    have hvol : Permuton.indep.toMeasure.real (Set.Icc 0 s ×ˢ Set.Icc 0 t) = s * t := by
      rw [measureReal_def, Permuton.indep_def, Measure.prod_prod, unitUniformMeasure_def,
        Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl hs.2),
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl ht.2),
        Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hs.1, ENNReal.toReal_ofReal ht.1]
    have hwd : (Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p))).real
        (Set.Icc 0 s ×ˢ Set.Icc 0 t) =
        ∫ p in Set.Icc 0 s ×ˢ Set.Icc 0 t, g p ∂Permuton.indep.toMeasure := by
      rw [measureReal_def, withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
        ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
        ENNReal.toReal_ofReal
          (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hg.1 p)]
    rw [hvol, hwd]; ring
  have hq_height : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      q s t = t - h s t := by
    intro s hs t ht
    rw [hq_eq s hs t ht, ← hg.toMeasure_eq_withDensity,
      h.measureReal_rect_toPermuton le_rfl hs.1 hs.2 le_rfl ht.1 ht.2,
      h.apply_zero_right, h.apply_zero_right, h.zero_left t ht]
    ring
  let L : ℝ → ℝ → ℝ := fun s t ↦ Real.log (g (s, t)) - 2 * r * q s t
  -- At any `(s, t) ∈ openCellDomain x y I`, all 4 quadrant limits equal `g (s, t) ≥ c > 0`.
  have hopen_quad : ∀ {s t : ℝ}, (s, t) ∈ openCellDomain x y I →
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ c ≤ g (s, t) ∧ g (s, t) ≤ C ∧
      quadLimLL g s t = g (s, t) ∧ quadLimRR g s t = g (s, t) ∧
      quadLimLR g s t = g (s, t) ∧ quadLimRL g s t = g (s, t) := by
    intro s t hst
    rw [mem_openCellDomain] at hst
    obtain ⟨u, v, hIuv, hcond⟩ := hst
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (x.mem_Icc_zero_one u.castSucc).1 hcond.1.1,
       lt_of_lt_of_le hcond.1.2 (x.mem_Icc_zero_one u.succ).2⟩
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (y.mem_Icc_zero_one v.castSucc).1 hcond.2.1,
       lt_of_lt_of_le hcond.2.2 (y.mem_Icc_zero_one v.succ).2⟩
    have hlx : x.leftCellIdx s hs_oo.1 hs_oo.2.le = u := by
      obtain ⟨h1, h2⟩ := x.mem_leftCellIdx hs_oo.1 hs_oo.2.le
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, hcond.1.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [hcond.1.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    have hrx : x.rightCellIdx s hs_oo.1.le hs_oo.2 = u := by
      obtain ⟨h1, h2⟩ := x.mem_rightCellIdx hs_oo.1.le hs_oo.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, hcond.1.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [hcond.1.2, h1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    have hly : y.leftCellIdx t ht_oo.1 ht_oo.2.le = v := by
      obtain ⟨h1, h2⟩ := y.mem_leftCellIdx ht_oo.1 ht_oo.2.le
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, hcond.2.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [hcond.2.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    have hry : y.rightCellIdx t ht_oo.1.le ht_oo.2 = v := by
      obtain ⟨h1, h2⟩ := y.mem_rightCellIdx ht_oo.1.le ht_oo.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [h2, hcond.2.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [hcond.2.2, h1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    have hg_eq := hg.2.2.2.2.1 u v (s, t) hcond
    obtain ⟨hc_le, hC_ge⟩ := hg.2.2.2.2.2.2 u v hIuv (s, t) (cellIoo_subset_cellIcc x y u v hcond)
    exact ⟨hs_oo, ht_oo, hg_eq ▸ hc_le, hg_eq ▸ hC_ge,
      by rw [hg.quadLimLL_eq hs_oo ht_oo, hlx, hly, ← hg_eq],
      by rw [hg.quadLimRR_eq hs_oo ht_oo, hrx, hry, ← hg_eq],
      by rw [hg.quadLimLR_eq hs_oo ht_oo, hlx, hry, ← hg_eq],
      by rw [hg.quadLimRL_eq hs_oo ht_oo, hrx, hly, ← hg_eq]⟩
  -- `L` satisfies `L s₁ t₁ + L s₂ t₂ = L s₁ t₂ + L s₂ t₁` for ALLunordered active 4-corners!
  have hL_rect_ord : ∀ {s₁ s₂ t₁ t₂ : ℝ}, s₁ ≤ s₂ → t₁ ≤ t₂ →
      (s₁, t₁) ∈ openCellDomain x y I → (s₁, t₂) ∈ openCellDomain x y I →
      (s₂, t₂) ∈ openCellDomain x y I → (s₂, t₁) ∈ openCellDomain x y I →
      L s₁ t₁ + L s₂ t₂ = L s₁ t₂ + L s₂ t₁ := by
    intro s₁ s₂ t₁ t₂ hs12 ht12 hm11 hm12 hm22 hm21
    obtain ⟨hs1, ht1, hc11, _, hLL11, _, _, _⟩ := hopen_quad hm11
    obtain ⟨_, ht2, hc12, _, _, _, hLR12, _⟩ := hopen_quad hm12
    obtain ⟨hs2, _, hc22, _, _, hRR22, _, _⟩ := hopen_quad hm22
    obtain ⟨_, _, hc21, _, _, _, _, hRL21⟩ := hopen_quad hm21
    have hp11 := hc.trans_le hc11; have hp12 := hc.trans_le hc12
    have hp22 := hc.trans_le hc22; have hp21 := hc.trans_le hc21
    have heq := hel hs1.1 hs12 hs2.2 ht1.1 ht12 ht2.2
      (hLL11 ▸ hp11) (hRR22 ▸ hp22) (hLR12 ▸ hp12) (hRL21 ▸ hp21)
    rw [hLL11, hRR22, hLR12, hRL21,
      Real.log_div (mul_pos hp11 hp22).ne' (mul_pos hp12 hp21).ne',
      Real.log_mul hp11.ne' hp22.ne', Real.log_mul hp12.ne' hp21.ne',
      ← setIntegral_rect_indep hg.integrable hs1.1.le hs12 hs2.2.le ht1.1.le ht12 ht2.2.le] at heq
    have hint_rect : ∫ p in Set.Icc s₁ s₂ ×ˢ Set.Icc t₁ t₂, g p ∂Permuton.indep.toMeasure =
        q s₁ t₁ + q s₂ t₂ - q s₁ t₂ - q s₂ t₁ := by
      have h1 : ∫ p in Set.Icc s₁ s₂ ×ˢ Set.Icc t₁ t₂, g p ∂Permuton.indep.toMeasure =
          h.toPermuton.toMeasure.real (Set.Icc s₁ s₂ ×ˢ Set.Icc t₁ t₂) := by
        rw [hg.toMeasure_eq_withDensity, measureReal_def,
          withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
          ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
          ENNReal.toReal_ofReal
            (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hg.1 p)]
      rw [h1, h.measureReal_rect_toPermuton hs1.1.le hs12 hs2.2.le ht1.1.le ht12 ht2.2.le,
        hq_height s₁ ⟨hs1.1.le, hs1.2.le⟩ t₁ ⟨ht1.1.le, ht1.2.le⟩,
        hq_height s₂ ⟨hs2.1.le, hs2.2.le⟩ t₂ ⟨ht2.1.le, ht2.2.le⟩,
        hq_height s₁ ⟨hs1.1.le, hs1.2.le⟩ t₂ ⟨ht2.1.le, ht2.2.le⟩,
        hq_height s₂ ⟨hs2.1.le, hs2.2.le⟩ t₁ ⟨ht1.1.le, ht1.2.le⟩]
      ring
    rw [hint_rect] at heq
    dsimp only [L]
    linarith
  have hL_rect : ∀ {s₁ s₂ t₁ t₂ : ℝ},
      (s₁, t₁) ∈ openCellDomain x y I → (s₁, t₂) ∈ openCellDomain x y I →
      (s₂, t₂) ∈ openCellDomain x y I → (s₂, t₁) ∈ openCellDomain x y I →
      L s₁ t₁ + L s₂ t₂ = L s₁ t₂ + L s₂ t₁ := by
    intro s₁ s₂ t₁ t₂ hm11 hm12 hm22 hm21
    rcases le_total s₁ s₂ with hs | hs <;> rcases le_total t₁ t₂ with ht | ht
    · exact hL_rect_ord hs ht hm11 hm12 hm22 hm21
    · linarith [hL_rect_ord hs ht hm12 hm11 hm21 hm22]
    · linarith [hL_rect_ord hs ht hm21 hm22 hm12 hm11]
    · linarith [hL_rect_ord hs ht hm22 hm21 hm11 hm12]
  -- Step 2: Apply `exists_additive_decomp_of_horiz_convex` at the cell midpoints `(x̄ u, ȳ v)`.
  let xmid : Fin k → ℝ := fun u ↦ (x u.castSucc + x u.succ) / 2
  let ymid : Fin l → ℝ := fun v ↦ (y v.castSucc + y v.succ) / 2
  have hxmid_mem : ∀ u : Fin k, xmid u ∈ Set.Ioo (x u.castSucc) (x u.succ) := fun u ↦ by
    have hlt := x.strictMono u.castSucc_lt_succ; dsimp [xmid]; exact ⟨by linarith, by linarith⟩
  have hymid_mem : ∀ v : Fin l, ymid v ∈ Set.Ioo (y v.castSucc) (y v.succ) := fun v ↦ by
    have hlt := y.strictMono v.castSucc_lt_succ; dsimp [ymid]; exact ⟨by linarith, by linarith⟩
  have hcell_dom : ∀ {u : Fin k} {v : Fin l} {s t : ℝ}, I u v = true →
      s ∈ Set.Ioo (x u.castSucc) (x u.succ) → t ∈ Set.Ioo (y v.castSucc) (y v.succ) →
      (s, t) ∈ openCellDomain x y I :=
    fun hIuv hs ht ↦ mem_openCellDomain.mpr ⟨_, _, hIuv, hs, ht⟩
  let M_mid : Matrix (Fin k) (Fin l) ℝ := Matrix.of fun u v ↦ L (xmid u) (ymid v)
  obtain ⟨α, β, hαβ⟩ := exists_additive_decomp_of_horiz_convex I
    (fun _ _ _ _ h1 h2 ha hb ↦ hI.col_mem_of_le h1 h2 ha hb) M_mid
    (fun u₁ u₂ v₁ v₂ h11 h12 h22 h21 ↦ hL_rect
      (hcell_dom h11 (hxmid_mem u₁) (hymid_mem v₁))
      (hcell_dom h12 (hxmid_mem u₁) (hymid_mem v₂))
      (hcell_dom h22 (hxmid_mem u₂) (hymid_mem v₂))
      (hcell_dom h21 (hxmid_mem u₂) (hymid_mem v₁)))
  -- Step 3: Construct piecewise-continuous bounded measurable `f₁, f₂ : ℝ → ℝ`.
  let f₁ : ℝ → ℝ := fun s ↦ ∑ u : Fin k,
    (Set.Ioo (x u.castSucc) (x u.succ)).indicator (fun s ↦
      if hv : ∃ v : Fin l, I u v = true then
        let v₀ := Classical.choose hv
        α u + (L s (ymid v₀) - L (xmid u) (ymid v₀))
      else 0) s
  let f₂ : ℝ → ℝ := fun t ↦ ∑ v : Fin l,
    (Set.Ioo (y v.castSucc) (y v.succ)).indicator (fun t ↦
      if hu : ∃ u : Fin k, I u v = true then
        let u₀ := Classical.choose hu
        β v + (L (xmid u₀) t - L (xmid u₀) (ymid v))
      else 0) t
  have hf₁_eq_cont : ∀ (u : Fin k) (s : ℝ), s ∈ Set.Ioo (x u.castSucc) (x u.succ) →
      (if hv : ∃ v : Fin l, I u v = true then
        let v₀ := Classical.choose hv
        α u + (L s (ymid v₀) - L (xmid u) (ymid v₀))
      else 0) =
      if hv : ∃ v : Fin l, I u v = true then
        let v₀ := Classical.choose hv
        α u + ((Real.log (gCell u v₀ s (ymid v₀)) - 2 * r * (ymid v₀ - h s (ymid v₀))) -
               L (xmid u) (ymid v₀))
      else 0 := by
    intro u s hs
    split_ifs with hv
    · set v₀ := Classical.choose hv
      have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(x.mem_Icc_zero_one u.castSucc).1.trans hs.1.le,
         hs.2.le.trans (x.mem_Icc_zero_one u.succ).2⟩
      have hy_cc : ymid v₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(y.mem_Icc_zero_one v₀.castSucc).1.trans (hymid_mem v₀).1.le,
         (hymid_mem v₀).2.le.trans (y.mem_Icc_zero_one v₀.succ).2⟩
      dsimp only [L]
      rw [hg.2.2.2.2.1 u v₀ (s, ymid v₀) ⟨hs, hymid_mem v₀⟩, hq_height s hs_cc (ymid v₀) hy_cc]
    · rfl
  have hf₂_eq_cont : ∀ (v : Fin l) (t : ℝ), t ∈ Set.Ioo (y v.castSucc) (y v.succ) →
      (if hu : ∃ u : Fin k, I u v = true then
        let u₀ := Classical.choose hu
        β v + (L (xmid u₀) t - L (xmid u₀) (ymid v))
      else 0) =
      if hu : ∃ u : Fin k, I u v = true then
        let u₀ := Classical.choose hu
        β v + ((Real.log (gCell u₀ v (xmid u₀) t) - 2 * r * (t - h (xmid u₀) t)) -
               L (xmid u₀) (ymid v))
      else 0 := by
    intro v t ht
    split_ifs with hu
    · set u₀ := Classical.choose hu
      have hx_cc : xmid u₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(x.mem_Icc_zero_one u₀.castSucc).1.trans (hxmid_mem u₀).1.le,
         (hxmid_mem u₀).2.le.trans (x.mem_Icc_zero_one u₀.succ).2⟩
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(y.mem_Icc_zero_one v.castSucc).1.trans ht.1.le,
         ht.2.le.trans (y.mem_Icc_zero_one v.succ).2⟩
      dsimp only [L]
      rw [hg.2.2.2.2.1 u₀ v (xmid u₀, t) ⟨hxmid_mem u₀, ht⟩, hq_height (xmid u₀) hx_cc t ht_cc]
    · rfl
  have hf₁_int : IntegrableOn f₁ (Set.Icc 0 1) := by
    refine Integrable.integrableOn (integrable_finsetSum _ fun u _ ↦ ?_)
    have hind_eq : (Set.Ioo (x u.castSucc) (x u.succ)).indicator (fun s ↦
        if hv : ∃ v : Fin l, I u v = true then
          let v₀ := Classical.choose hv
          α u + (L s (ymid v₀) - L (xmid u) (ymid v₀))
        else 0) =
        (Set.Ioo (x u.castSucc) (x u.succ)).indicator (fun s ↦
        if hv : ∃ v : Fin l, I u v = true then
          let v₀ := Classical.choose hv
          α u + ((Real.log (gCell u v₀ s (ymid v₀)) - 2 * r * (ymid v₀ - h s (ymid v₀))) -
                 L (xmid u) (ymid v₀))
        else 0) := by
      ext s
      by_cases hs : s ∈ Set.Ioo (x u.castSucc) (x u.succ)
      · simp only [hs, Set.indicator_of_mem]; exact hf₁_eq_cont u s hs
      · simp [hs]
    rw [hind_eq, ← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
    by_cases hv : ∃ v : Fin l, I u v = true
    · set v₀ := Classical.choose hv
      have hIv₀ : I u v₀ = true := Classical.choose_spec hv
      have hcont_on : ContinuousOn (fun s ↦ α u +
          ((Real.log (gCell u v₀ s (ymid v₀)) - 2 * r * (ymid v₀ - h s (ymid v₀))) -
            L (xmid u) (ymid v₀))) (Set.Icc (x u.castSucc) (x u.succ)) := by
        have hg_c : ContinuousOn (fun s ↦ gCell u v₀ s (ymid v₀))
            (Set.Icc (x u.castSucc) (x u.succ)) :=
          (hg.2.2.2.1 u v₀).comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, ⟨(hymid_mem v₀).1.le, (hymid_mem v₀).2.le⟩⟩
        have hlog_c : ContinuousOn (fun s ↦ Real.log (gCell u v₀ s (ymid v₀)))
            (Set.Icc (x u.castSucc) (x u.succ)) :=
          hg_c.log fun s hs ↦ (hc.trans_le
            (hg.2.2.2.2.2.2 u v₀ hIv₀ (s, ymid v₀)
              ⟨hs, ⟨(hymid_mem v₀).1.le, (hymid_mem v₀).2.le⟩⟩).1).ne'
        have hh_c : ContinuousOn (fun s ↦ h s (ymid v₀)) (Set.Icc (x u.castSucc) (x u.succ)) :=
          (h.continuous_uncurry.comp (continuous_id.prodMk continuous_const)).continuousOn
        exact continuousOn_const.add
          ((hlog_c.sub ((continuousOn_const.sub hh_c).const_mul (2 * r))).sub continuousOn_const)
      refine (hcont_on.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun s hs ↦ ?_) measurableSet_Ioo
      simp [hs, hv, v₀]
    · simp [hv]
  have hf₂_int : IntegrableOn f₂ (Set.Icc 0 1) := by
    refine Integrable.integrableOn (integrable_finsetSum _ fun v _ ↦ ?_)
    have hind_eq : (Set.Ioo (y v.castSucc) (y v.succ)).indicator (fun t ↦
        if hu : ∃ u : Fin k, I u v = true then
          let u₀ := Classical.choose hu
          β v + (L (xmid u₀) t - L (xmid u₀) (ymid v))
        else 0) =
        (Set.Ioo (y v.castSucc) (y v.succ)).indicator (fun t ↦
        if hu : ∃ u : Fin k, I u v = true then
          let u₀ := Classical.choose hu
          β v + ((Real.log (gCell u₀ v (xmid u₀) t) - 2 * r * (t - h (xmid u₀) t)) -
                 L (xmid u₀) (ymid v))
        else 0) := by
      ext t
      by_cases ht : t ∈ Set.Ioo (y v.castSucc) (y v.succ)
      · simp only [ht, Set.indicator_of_mem]; exact hf₂_eq_cont v t ht
      · simp [ht]
    rw [hind_eq, ← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
    by_cases hu : ∃ u : Fin k, I u v = true
    · set u₀ := Classical.choose hu
      have hIu₀ : I u₀ v = true := Classical.choose_spec hu
      have hcont_on : ContinuousOn (fun t ↦ β v +
          ((Real.log (gCell u₀ v (xmid u₀) t) - 2 * r * (t - h (xmid u₀) t)) -
            L (xmid u₀) (ymid v))) (Set.Icc (y v.castSucc) (y v.succ)) := by
        have hg_c : ContinuousOn (fun t ↦ gCell u₀ v (xmid u₀) t)
            (Set.Icc (y v.castSucc) (y v.succ)) :=
          (hg.2.2.2.1 u₀ v).comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨⟨(hxmid_mem u₀).1.le, (hxmid_mem u₀).2.le⟩, ht⟩
        have hlog_c : ContinuousOn (fun t ↦ Real.log (gCell u₀ v (xmid u₀) t))
            (Set.Icc (y v.castSucc) (y v.succ)) :=
          hg_c.log fun t ht ↦ (hc.trans_le
            (hg.2.2.2.2.2.2 u₀ v hIu₀ (xmid u₀, t)
              ⟨⟨(hxmid_mem u₀).1.le, (hxmid_mem u₀).2.le⟩, ht⟩).1).ne'
        have hh_c : ContinuousOn (fun t ↦ h (xmid u₀) t) (Set.Icc (y v.castSucc) (y v.succ)) :=
          (h.continuous_uncurry.comp (continuous_const.prodMk continuous_id)).continuousOn
        exact continuousOn_const.add
          ((hlog_c.sub ((continuousOn_id.sub hh_c).const_mul (2 * r))).sub continuousOn_const)
      refine (hcont_on.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      simp [ht, hu, u₀]
    · simp [hu]
  -- Step 4: Verify `Real.log (g (s, t)) = f₁ s + f₂ t + 2 * r * q s t` on `openCellDomain x y I`.
  refine ⟨f₁, f₂, fun s t hst ↦ ?_, hf₁_int, hf₂_int⟩
  rw [mem_openCellDomain] at hst
  obtain ⟨u, v, hIuv, hs_u, ht_v⟩ := hst
  have hv_ex : ∃ v' : Fin l, I u v' = true := ⟨v, hIuv⟩
  have hu_ex : ∃ u' : Fin k, I u' v = true := ⟨u, hIuv⟩
  set v₀ := Classical.choose hv_ex
  set u₀ := Classical.choose hu_ex
  have hIv₀ : I u v₀ = true := Classical.choose_spec hv_ex
  have hIu₀ : I u₀ v = true := Classical.choose_spec hu_ex
  have hf₁_val : f₁ s = α u + (L s (ymid v₀) - L (xmid u) (ymid v₀)) := by
    dsimp only [f₁]
    have huniq : ∀ u' : Fin k,
        (Set.Ioo (x u'.castSucc) (x u'.succ)).indicator (fun s ↦
          if hv : ∃ v : Fin l, I u' v = true then
            let v₀ := Classical.choose hv
            α u' + (L s (ymid v₀) - L (xmid u') (ymid v₀))
          else 0) s =
        if u' = u then α u + (L s (ymid v₀) - L (xmid u) (ymid v₀)) else 0 := fun u' ↦ by
      by_cases heq : u' = u
      · subst heq; simp [hs_u, hv_ex, v₀]
      · have hn : s ∉ Set.Ioo (x u'.castSucc) (x u'.succ) := fun hm ↦ by
          rcases lt_or_gt_of_ne heq with hlt | hlt
          · linarith [hm.2, hs_u.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [hs_u.2, hm.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        simp [heq, hn]
    simp_rw [huniq]; simp
  have hf₂_val : f₂ t = β v + (L (xmid u₀) t - L (xmid u₀) (ymid v)) := by
    dsimp only [f₂]
    have huniq : ∀ v' : Fin l,
        (Set.Ioo (y v'.castSucc) (y v'.succ)).indicator (fun t ↦
          if hu : ∃ u : Fin k, I u v' = true then
            let u₀ := Classical.choose hu
            β v' + (L (xmid u₀) t - L (xmid u₀) (ymid v'))
          else 0) t =
        if v' = v then β v + (L (xmid u₀) t - L (xmid u₀) (ymid v)) else 0 := fun v' ↦ by
      by_cases heq : v' = v
      · subst heq; simp [ht_v, hu_ex, u₀]
      · have hn : t ∉ Set.Ioo (y v'.castSucc) (y v'.succ) := fun hm ↦ by
          rcases lt_or_gt_of_ne heq with hlt | hlt
          · linarith [hm.2, ht_v.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [ht_v.2, hm.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        simp [heq, hn]
    simp_rw [huniq]; simp
  have hr_col := hL_rect
    (hcell_dom hIv₀ hs_u (hymid_mem v₀))
    (hcell_dom hIuv hs_u (hymid_mem v))
    (hcell_dom hIuv (hxmid_mem u) (hymid_mem v))
    (hcell_dom hIv₀ (hxmid_mem u) (hymid_mem v₀))
  have hr_row := hL_rect
    (hcell_dom hIu₀ (hxmid_mem u₀) ht_v)
    (hcell_dom hIu₀ (hxmid_mem u₀) (hymid_mem v))
    (hcell_dom hIuv (hxmid_mem u) (hymid_mem v))
    (hcell_dom hIuv (hxmid_mem u) ht_v)
  have hr_cell := hL_rect
    (hcell_dom hIuv hs_u ht_v)
    (hcell_dom hIuv hs_u (hymid_mem v))
    (hcell_dom hIuv (hxmid_mem u) (hymid_mem v))
    (hcell_dom hIuv (hxmid_mem u) ht_v)
  have hmid_ab : L (xmid u) (ymid v) = α u + β v := hαβ u v hIuv
  rw [hf₁_val, hf₂_val]
  dsimp only [L] at hr_col hr_row hr_cell hmid_ab ⊢
  dsimp only [q] at hr_col hr_row hr_cell hmid_ab ⊢
  linarith

end Papers.arxiv_2408_14446
end
