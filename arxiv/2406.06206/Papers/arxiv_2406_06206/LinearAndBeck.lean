module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, "A Lower Bound for the
   Number of Pinned Angles Determined by a Cartesian Product Set", arXiv:2406.06206,
   https://arxiv.org/abs/2406.06206, DOI: https://doi.org/10.1007/s00493-025-00135-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarIncidence.Beck
public import Papers.arxiv_2406_06206.AngleBridges

/-!
# Baseline Linear Angle Bounds, Extremal Sharpness, and Bipartite Beck Directions

Complete formalization of the general-point-set baseline linear angle bound, its collinear and
non-collinear sharpness constructions, and the bipartite Beck direction bound under standard Lean
axioms for Oliver Roche-Newton, *"A Lower Bound for the Number of Pinned Angles Determined by a
Cartesian Product Set"*, `arXiv:2406.06206v1` (`main.tex`,
Section 1 `lines 63–110` and Section 2 `lines 146–217`):

1. **Baseline linear pinned and unpinned angle bounds** (`linearAngleConst`,
   `exists_card_pinnedAngleSet_ge_linear_of_not_collinear`,
   `card_angleSet_ge_linear_of_not_collinear`): every finite non-collinear planar point set `P`
   contains a centre `q ∈ P` determining at least `linearAngleConst * P.card` distinct pinned
   angles, hence `|(angleSet P)| ≥ linearAngleConst * P.card`.
2. **Collinear and non-collinear sharpness constructions**
   (`exists_collinear_finset_card_eq_and_card_angleSet_le_two`, `symmetricTangentSet`,
   `card_symmetricTangentSet`, `not_collinear_symmetricTangentSet`,
   `card_angleSet_symmetricTangentSet_le`,
   `exists_not_collinear_card_eq_and_card_angleSet_le_linear`): collinear `n`-point sets determine
   at most `2` angles for every `n : ℕ`, while for every `n ≥ 3` the non-collinear `n`-point
   configuration placing `n - 2` points at `(tan ((k + 1) π / (4 n)), 0)` along the `x`-axis
   together with the symmetric pair `(0, ±1)` determines at most `14 * n` distinct angles.
3. **Bipartite Beck direction theorem and boundary guards**
   (`exists_card_directions_ge_bipartiteBeck`, `exists_const_bipartiteBeck_directions`,
   `not_exists_mem_empty_bipartiteBeck`, `vertical_slope_div_zero_collision`): for disjoint
   `N`-point planar sets `P, Q` (`1 ≤ N`) with at most `bipartiteBeckConst * N` collinear points
   in `Q`, some `p ∈ P` simultaneously determines at least `bipartiteBeckConst * N` guarded
   non-vertical slopes, full coordinate slopes, and spanned lines with `Q`, complemented by the
   `N = 0` empty-set guard witness and the vertical division-by-zero slope collision witness.

## Main declarations

- **Baseline linear angle bound**: `linearAngleConst`, `linearAngleConst_def`,
  `linearAngleConst_pos`, `exists_card_pinnedAngleSet_ge_linear_of_not_collinear`,
  `card_angleSet_ge_linear_of_not_collinear`,
  `exists_collinear_finset_card_eq_and_card_angleSet_le_two`.
- **Non-collinear linear-angle sharpness**: `symmetricTangentSet`, `symmetricTangentSet_def`,
  `card_symmetricTangentSet`, `not_collinear_symmetricTangentSet`,
  `card_angleSet_symmetricTangentSet_le`,
  `exists_not_collinear_card_eq_and_card_angleSet_le_linear`.
- **Bipartite Beck direction bounds and boundary witnesses**:
  `exists_card_directions_ge_bipartiteBeck`, `exists_const_bipartiteBeck_directions`,
  `not_exists_mem_empty_bipartiteBeck`, `vertical_slope_div_zero_collision`.

## Source correspondence

Corresponds to `arXiv:2406.06206v1` (`main.tex`):
- Section 1 (`lines 63–72`):
  `linearAngleConst`, `exists_card_pinnedAngleSet_ge_linear_of_not_collinear`,
  `card_angleSet_ge_linear_of_not_collinear`,
  `exists_collinear_finset_card_eq_and_card_angleSet_le_two`.
- Section 1 (`lines 73–110`, Figure 1 symmetric line-and-pair $O(n)$-angle configuration):
  `symmetricTangentSet`, `card_symmetricTangentSet`, `not_collinear_symmetricTangentSet`,
  `card_angleSet_symmetricTangentSet_le`,
  `exists_not_collinear_card_eq_and_card_angleSet_le_linear`.
- Section 2 (`lines 146–217`):
  `exists_card_directions_ge_bipartiteBeck`, `exists_const_bipartiteBeck_directions`,
  `not_exists_mem_empty_bipartiteBeck`, `vertical_slope_div_zero_collision`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06206

open EuclideanGeometry Finset AffineSubspace
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Baseline Linear Angle Bound and Collinear Sharpness -/

/-- Explicit constant `AffineSubspace.beckConst / 3 = 1 / (9 * 2 ^ 19)` in the baseline linear
lower bound on pinned and distinct angles for non-collinear finite planar point sets. -/
noncomputable def linearAngleConst : ℝ := AffineSubspace.beckConst / 3

/-- Definitional expansion of `linearAngleConst`. -/
theorem linearAngleConst_def : linearAngleConst = AffineSubspace.beckConst / 3 := by rfl

/-- Positivity of `linearAngleConst`. -/
theorem linearAngleConst_pos : 0 < linearAngleConst := by
  rw [linearAngleConst_def]
  exact div_pos AffineSubspace.beckConst_pos (by norm_num)

/-- Every finite non-collinear planar point set `P ⊆ EuclideanSpace ℝ (Fin 2)` contains a vertex
`q ∈ P` determining at least `linearAngleConst * P.card` distinct pinned angles. -/
theorem exists_card_pinnedAngleSet_ge_linear_of_not_collinear
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ q ∈ P, linearAngleConst * (P.card : ℝ) ≤ ((pinnedAngleSet P q).card : ℝ) := by
  classical
  rcases AffineSubspace.exists_line_or_planarPencilLines_ge_beck P with
    ⟨ℓ, hℓ_dim, hℓ_inc⟩ | ⟨q, hqP, hq_lines⟩
  · set T := P.filter (· ∈ ℓ)
    rw [AffineSubspace.pointLineIncidences_singleton_right] at hℓ_inc
    have hq_ex : ∃ q ∈ P, q ∉ ℓ := by
      by_contra hall
      push Not at hall
      have hvec : vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ≤ ℓ.direction := by
        rw [← direction_affineSpan]
        exact AffineSubspace.direction_le (affineSpan_le.mpr hall)
      exact hP (collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hvec).trans hℓ_dim.le))
    obtain ⟨q, hqP, hq_not_ℓ⟩ := hq_ex
    have hspan_le : affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ≤ ℓ :=
      affineSpan_le.mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hq_not_span : q ∉ affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun hmem ↦ hq_not_ℓ (hspan_le hmem)
    have hT_le : T.card ≤ 2 * (pinnedAngleSet P q).card + 1 :=
      card_le_two_mul_card_pinnedAngleSet_add_one_of_notMem_affineSpan
        (Finset.filter_subset _ _) hq_not_span
    have h1_le : 1 ≤ (pinnedAngleSet P q).card :=
      (pinnedAngleSet_nonempty_of_not_collinear hP q).card_pos
    have hT_real : (T.card : ℝ) ≤ 3 * ((pinnedAngleSet P q).card : ℝ) := by
      exact_mod_cast (by omega : T.card ≤ 3 * (pinnedAngleSet P q).card)
    exact ⟨q, hqP, by rw [linearAngleConst_def]; linarith⟩
  · have hL_le := card_planarPencilLines_le_two_mul_card_pinnedAngleSet_add_one q P
    have h1_le : 1 ≤ (pinnedAngleSet P q).card :=
      (pinnedAngleSet_nonempty_of_not_collinear hP q).card_pos
    have hL_real : ((planarPencilLines q P).card : ℝ) ≤
        3 * ((pinnedAngleSet P q).card : ℝ) := by
      exact_mod_cast (by omega : (planarPencilLines q P).card ≤ 3 * (pinnedAngleSet P q).card)
    exact ⟨q, hqP, by rw [linearAngleConst_def]; linarith⟩

/-- Every finite non-collinear planar point set `P ⊆ EuclideanSpace ℝ (Fin 2)` determines at least
`linearAngleConst * P.card` distinct angles. -/
theorem card_angleSet_ge_linear_of_not_collinear
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    linearAngleConst * (P.card : ℝ) ≤ ((angleSet P).card : ℝ) := by
  obtain ⟨q, hqP, hge⟩ := exists_card_pinnedAngleSet_ge_linear_of_not_collinear hP
  exact hge.trans (Nat.cast_le.mpr (card_pinnedAngleSet_le_card_angleSet hqP))

/-- Sharpness of the non-collinearity hypothesis in the baseline linear angle bound: for every
`n : ℕ`, there exists an `n`-element collinear subset `P ⊆ EuclideanSpace ℝ (Fin 2)` determining
at most `2` distinct angles. -/
theorem exists_collinear_finset_card_eq_and_card_angleSet_le_two (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (angleSet P).card ≤ 2 := by
  let emb : ℕ ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun k ↦ euclideanPair (k : ℝ) 0, fun a b h ↦
      Nat.cast_injective (euclideanPair_inj.mp h).1⟩
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range n).map emb
  have hcard : P.card = n := by rw [Finset.card_map, Finset.card_range]
  have hcol : Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨euclideanPair 0 0, euclideanPair 1 0, fun p hp ↦ ?_⟩
    rcases Finset.mem_map.mp hp with ⟨k, -, rfl⟩
    refine ⟨(k : ℝ), ?_⟩
    change euclideanPair (k : ℝ) 0 = (k : ℝ) • euclideanPair 1 0 + euclideanPair 0 0
    rw [euclideanPair_smul, euclideanPair_add]
    simp
  exact ⟨P, hcard, hcol, card_angleSet_le_two_of_collinear hcol⟩

/-! ### 2. Non-Collinear Linear-Angle Sharpness Construction -/

/-- Planar `n`-point configuration consisting of `(0, 1)`, `(0, -1)`, and the `n - 2` points
`(tan ((k + 1) * (π / (4 * n))), 0)` for `0 ≤ k < n - 2`, whose directions from `(0, ±1)` form an
arithmetic progression so that the entire non-collinear configuration determines $O(n)$ angles. -/
noncomputable def symmetricTangentSet (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  insert (euclideanPair 0 1) (insert (euclideanPair 0 (-1))
    ((Finset.range (n - 2)).image fun k ↦
      euclideanPair (Real.tan (((k + 1 : ℕ) : ℝ) * (Real.pi / (4 * (n : ℝ))))) 0))

/-- Definitional expansion of `symmetricTangentSet`. -/
theorem symmetricTangentSet_def (n : ℕ) :
    symmetricTangentSet n =
      insert (euclideanPair 0 1) (insert (euclideanPair 0 (-1))
        ((Finset.range (n - 2)).image fun k ↦
          euclideanPair (Real.tan (((k + 1 : ℕ) : ℝ) * (Real.pi / (4 * (n : ℝ))))) 0)) := by
  rfl

private lemma step_angle_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.pi / (4 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos Real.pi_pos (by positivity)

private lemma mul_step_angle_mem_Ioo {n k : ℕ} (hn : 3 ≤ n) (hk : k < n - 2) :
    (((k + 1 : ℕ) : ℝ) * (Real.pi / (4 * (n : ℝ)))) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hstep := step_angle_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hk_lt_n : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
  refine ⟨by linarith [mul_pos hk_pos hstep, Real.pi_pos], ?_⟩
  calc
    ((k + 1 : ℕ) : ℝ) * (Real.pi / (4 * (n : ℝ)))
      < (n : ℝ) * (Real.pi / (4 * (n : ℝ))) := mul_lt_mul_of_pos_right hk_lt_n hstep
    _ = Real.pi / 4 := by field_simp [hn_pos.ne']
    _ < Real.pi / 2 := by linarith [Real.pi_pos]

/-- For every `n ≥ 3`, `symmetricTangentSet n` has exact cardinality `n`. -/
theorem card_symmetricTangentSet {n : ℕ} (hn : 3 ≤ n) :
    (symmetricTangentSet n).card = n := by
  let θ₀ : ℝ := Real.pi / (4 * (n : ℝ))
  have hθ₀ : 0 < θ₀ := step_angle_pos hn
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    euclideanPair (Real.tan (((k + 1 : ℕ) : ℝ) * θ₀)) 0
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range (n - 2)).image f
  have hnotMem_pos : euclideanPair 0 1 ∉ insert (euclideanPair 0 (-1)) X := by
    rw [Finset.mem_insert]
    rintro (hEq | hx)
    · have := (euclideanPair_inj.mp hEq).2; norm_num at this
    · rcases Finset.mem_image.mp hx with ⟨k, -, hk_eq⟩
      have := (euclideanPair_inj.mp hk_eq).2; norm_num at this
  have hnotMem_neg : euclideanPair 0 (-1) ∉ X := by
    intro hx
    rcases Finset.mem_image.mp hx with ⟨k, -, hk_eq⟩
    have := (euclideanPair_inj.mp hk_eq).2; norm_num at this
  have hinj : Set.InjOn f (Finset.range (n - 2) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_lt : k₁ < n - 2 := Finset.mem_range.mp hk₁
    have hk₂_lt : k₂ < n - 2 := Finset.mem_range.mp hk₂
    have htan : Real.tan (((k₁ + 1 : ℕ) : ℝ) * θ₀) = Real.tan (((k₂ + 1 : ℕ) : ℝ) * θ₀) :=
      (euclideanPair_inj.mp heq).1
    have hmul_eq : ((k₁ + 1 : ℕ) : ℝ) * θ₀ = ((k₂ + 1 : ℕ) : ℝ) * θ₀ :=
      Real.strictMonoOn_tan.injOn (mul_step_angle_mem_Ioo hn hk₁_lt)
        (mul_step_angle_mem_Ioo hn hk₂_lt) htan
    have hcast_eq : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ hθ₀.ne' hmul_eq
    exact Nat.succ.inj (Nat.cast_injective hcast_eq)
  rw [symmetricTangentSet_def, Finset.card_insert_of_notMem hnotMem_pos,
    Finset.card_insert_of_notMem hnotMem_neg, Finset.card_image_of_injOn hinj, Finset.card_range]
  omega

/-- For every `n ≥ 3`, `symmetricTangentSet n` is not collinear. -/
theorem not_collinear_symmetricTangentSet {n : ℕ} (hn : 3 ≤ n) :
    ¬ Collinear ℝ (symmetricTangentSet n : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  let θ₀ : ℝ := Real.pi / (4 * (n : ℝ))
  let qPos := euclideanPair 0 1
  let qNeg := euclideanPair 0 (-1)
  let p₀ := euclideanPair (Real.tan (((0 + 1 : ℕ) : ℝ) * θ₀)) 0
  have hqPos_mem : qPos ∈ (symmetricTangentSet n : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [symmetricTangentSet_def]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hqNeg_mem : qNeg ∈ (symmetricTangentSet n : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [symmetricTangentSet_def]
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hp₀_mem : p₀ ∈ (symmetricTangentSet n : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [symmetricTangentSet_def]
    refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  rcases (collinear_iff_of_mem hqNeg_mem).mp hcol with ⟨v, hv⟩
  rcases hv qPos hqPos_mem with ⟨t₁, ht₁⟩
  rcases hv p₀ hp₀_mem with ⟨t₂, ht₂⟩
  have ht₁_y := congrArg (fun x ↦ x 1) ht₁
  simp only [qPos, qNeg, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    euclideanPair_apply_one] at ht₁_y
  have ht₁_x := congrArg (fun x ↦ x 0) ht₁
  simp only [qPos, qNeg, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    euclideanPair_apply_zero, add_zero] at ht₁_x
  have ht₁_ne : t₁ ≠ 0 := by intro h0; rw [h0, zero_mul, zero_add] at ht₁_y; norm_num at ht₁_y
  have hv0 : v 0 = 0 := (mul_eq_zero.mp ht₁_x.symm).resolve_left ht₁_ne
  have hp₀_x := congrArg (fun x ↦ x 0) ht₂
  simp only [p₀, qNeg, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    euclideanPair_apply_zero, hv0, mul_zero, add_zero] at hp₀_x
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ_mem := mul_step_angle_mem_Ioo (k := 0) hn (by omega)
  have htan_pos : 0 < Real.tan (((0 + 1 : ℕ) : ℝ) * θ₀) := by
    rw [← Real.tan_zero]
    exact Real.strictMonoOn_tan h0_mem hθ_mem (by simpa [θ₀] using step_angle_pos hn)
  linarith

private lemma angle_qpos_eq_abs_arctan_sub
    {x₁ y₁ x₂ y₂ : ℝ} (hy₁ : y₁ < 1) (hy₂ : y₂ < 1) :
    EuclideanGeometry.angle (euclideanPair x₁ y₁) (euclideanPair 0 1) (euclideanPair x₂ y₂) =
      |Real.arctan (x₁ / (1 - y₁)) - Real.arctan (x₂ / (1 - y₂))| := by
  have hswap :
      EuclideanGeometry.angle (euclideanPair x₁ y₁) (euclideanPair 0 1) (euclideanPair x₂ y₂) =
        EuclideanGeometry.angle (euclideanPair (1 - y₁) x₁) (euclideanPair 0 0)
          (euclideanPair (1 - y₂) x₂) := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, euclideanPair_vsub, euclideanPair_vsub,
      euclideanPair_vsub, euclideanPair_vsub, InnerProductGeometry.angle,
      InnerProductGeometry.angle, inner_euclideanPair, inner_euclideanPair, norm_euclideanPair,
      norm_euclideanPair, norm_euclideanPair, norm_euclideanPair]
    simp only [sub_zero]
    congr 1
    have h₁ : x₁ * x₂ + (y₁ - 1) * (y₂ - 1) = (1 - y₁) * (1 - y₂) + x₁ * x₂ := by ring
    have h₂ : x₁ ^ 2 + (y₁ - 1) ^ 2 = (1 - y₁) ^ 2 + x₁ ^ 2 := by ring
    have h₃ : x₂ ^ 2 + (y₂ - 1) ^ 2 = (1 - y₂) ^ 2 + x₂ ^ 2 := by ring
    rw [h₁, h₂, h₃]
  rw [hswap, angle_euclideanPair_eq_abs_arctan_sub_arctan (sub_pos.mpr hy₁) (sub_pos.mpr hy₂),
    sub_zero, sub_zero, sub_zero, sub_zero]

private lemma angle_qneg_eq_abs_arctan_sub
    {x₁ y₁ x₂ y₂ : ℝ} (hy₁ : -1 < y₁) (hy₂ : -1 < y₂) :
    EuclideanGeometry.angle (euclideanPair x₁ y₁) (euclideanPair 0 (-1)) (euclideanPair x₂ y₂) =
      |Real.arctan (x₁ / (y₁ + 1)) - Real.arctan (x₂ / (y₂ + 1))| := by
  have hy₁_pos : 0 < y₁ + 1 := by linarith
  have hy₂_pos : 0 < y₂ + 1 := by linarith
  have hswap :
      EuclideanGeometry.angle (euclideanPair x₁ y₁) (euclideanPair 0 (-1)) (euclideanPair x₂ y₂) =
        EuclideanGeometry.angle (euclideanPair (y₁ + 1) x₁) (euclideanPair 0 0)
          (euclideanPair (y₂ + 1) x₂) := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, euclideanPair_vsub, euclideanPair_vsub,
      euclideanPair_vsub, euclideanPair_vsub, InnerProductGeometry.angle,
      InnerProductGeometry.angle, inner_euclideanPair, inner_euclideanPair, norm_euclideanPair,
      norm_euclideanPair, norm_euclideanPair, norm_euclideanPair]
    simp only [sub_zero]
    congr 1
    have h₁ : x₁ * x₂ + (y₁ - -1) * (y₂ - -1) = (y₁ + 1) * (y₂ + 1) + x₁ * x₂ := by ring
    have h₂ : x₁ ^ 2 + (y₁ - -1) ^ 2 = (y₁ + 1) ^ 2 + x₁ ^ 2 := by ring
    have h₃ : x₂ ^ 2 + (y₂ - -1) ^ 2 = (y₂ + 1) ^ 2 + x₂ ^ 2 := by ring
    rw [h₁, h₂, h₃]
  rw [hswap, angle_euclideanPair_eq_abs_arctan_sub_arctan hy₁_pos hy₂_pos,
    sub_zero, sub_zero, sub_zero, sub_zero]

private lemma abs_sub_mul_mem_image_range {m₁ m₂ M : ℕ} {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hm₁ : m₁ < M) (hm₂ : m₂ < M) :
    |(m₁ : ℝ) * θ₀ - (m₂ : ℝ) * θ₀| ∈ (Finset.range M).image fun r : ℕ ↦ (r : ℝ) * θ₀ := by
  rcases le_or_gt m₂ m₁ with hle | hlt
  · have hsub : (m₁ : ℝ) * θ₀ - (m₂ : ℝ) * θ₀ = ((m₁ - m₂ : ℕ) : ℝ) * θ₀ := by
      rw [Nat.cast_sub hle, sub_mul]
    rw [hsub, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ₀)]
    exact Finset.mem_image.mpr ⟨m₁ - m₂, Finset.mem_range.mpr (by omega), rfl⟩
  · have hsub : (m₁ : ℝ) * θ₀ - (m₂ : ℝ) * θ₀ = -(((m₂ - m₁ : ℕ) : ℝ) * θ₀) := by
      rw [Nat.cast_sub hlt.le, sub_mul, neg_sub]
    rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ₀)]
    exact Finset.mem_image.mpr ⟨m₂ - m₁, Finset.mem_range.mpr (by omega), rfl⟩

private lemma card_pinnedAngleSet_symmetricTangentSet_qpos_le {n : ℕ} (hn : 3 ≤ n) :
    (pinnedAngleSet (symmetricTangentSet n) (euclideanPair 0 1)).card ≤ n - 1 := by
  let θ₀ : ℝ := Real.pi / (4 * (n : ℝ))
  have hθ₀_nn : 0 ≤ θ₀ := (step_angle_pos hn).le
  let G : Finset ℝ := (Finset.range (n - 1)).image fun r : ℕ ↦ (r : ℝ) * θ₀
  have hpoint : ∀ r ∈ symmetricTangentSet n, r ≠ euclideanPair 0 1 →
      r 1 < 1 ∧ ∃ m < n - 1, Real.arctan (r 0 / (1 - r 1)) = (m : ℝ) * θ₀ := by
    intro r hr hne
    rw [symmetricTangentSet_def, Finset.mem_insert, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrX
    · exact False.elim (hne rfl)
    · refine ⟨by simp, 0, by omega, ?_⟩
      simp
    · rcases Finset.mem_image.mp hrX with ⟨k, hk_mem, rfl⟩
      have hk_lt : k < n - 2 := Finset.mem_range.mp hk_mem
      have hIoo := mul_step_angle_mem_Ioo hn hk_lt
      refine ⟨by simp, k + 1, by omega, ?_⟩
      simp only [euclideanPair_apply_zero, euclideanPair_apply_one, sub_zero, div_one]
      exact Real.arctan_tan hIoo.1 hIoo.2
  have hsub : pinnedAngleSet (symmetricTangentSet n) (euclideanPair 0 1) ⊆ G := by
    intro θ hθ
    rcases mem_pinnedAngleSet_iff.mp hθ with ⟨r₁, hr₁, r₂, hr₂, hne₁, hne₂, -, rfl⟩
    obtain ⟨hy₁, m₁, hm₁, harctan₁⟩ := hpoint r₁ hr₁ hne₁
    obtain ⟨hy₂, m₂, hm₂, harctan₂⟩ := hpoint r₂ hr₂ hne₂
    have hang : EuclideanGeometry.angle r₁ (euclideanPair 0 1) r₂ =
        |Real.arctan (r₁ 0 / (1 - r₁ 1)) - Real.arctan (r₂ 0 / (1 - r₂ 1))| := by
      conv_lhs => rw [← euclideanPair_eta r₁, ← euclideanPair_eta r₂]
      exact angle_qpos_eq_abs_arctan_sub hy₁ hy₂
    rw [hang, harctan₁, harctan₂]
    exact abs_sub_mul_mem_image_range hθ₀_nn hm₁ hm₂
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

private lemma card_pinnedAngleSet_symmetricTangentSet_qneg_le {n : ℕ} (hn : 3 ≤ n) :
    (pinnedAngleSet (symmetricTangentSet n) (euclideanPair 0 (-1))).card ≤ n - 1 := by
  let θ₀ : ℝ := Real.pi / (4 * (n : ℝ))
  have hθ₀_nn : 0 ≤ θ₀ := (step_angle_pos hn).le
  let G : Finset ℝ := (Finset.range (n - 1)).image fun r : ℕ ↦ (r : ℝ) * θ₀
  have hpoint : ∀ r ∈ symmetricTangentSet n, r ≠ euclideanPair 0 (-1) →
      -1 < r 1 ∧ ∃ m < n - 1, Real.arctan (r 0 / (r 1 + 1)) = (m : ℝ) * θ₀ := by
    intro r hr hne
    rw [symmetricTangentSet_def, Finset.mem_insert, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrX
    · refine ⟨by simp, 0, by omega, ?_⟩
      simp
    · exact False.elim (hne rfl)
    · rcases Finset.mem_image.mp hrX with ⟨k, hk_mem, rfl⟩
      have hk_lt : k < n - 2 := Finset.mem_range.mp hk_mem
      have hIoo := mul_step_angle_mem_Ioo hn hk_lt
      refine ⟨by simp, k + 1, by omega, ?_⟩
      simp only [euclideanPair_apply_zero, euclideanPair_apply_one, zero_add, div_one]
      exact Real.arctan_tan hIoo.1 hIoo.2
  have hsub : pinnedAngleSet (symmetricTangentSet n) (euclideanPair 0 (-1)) ⊆ G := by
    intro θ hθ
    rcases mem_pinnedAngleSet_iff.mp hθ with ⟨r₁, hr₁, r₂, hr₂, hne₁, hne₂, -, rfl⟩
    obtain ⟨hy₁, m₁, hm₁, harctan₁⟩ := hpoint r₁ hr₁ hne₁
    obtain ⟨hy₂, m₂, hm₂, harctan₂⟩ := hpoint r₂ hr₂ hne₂
    have hang : EuclideanGeometry.angle r₁ (euclideanPair 0 (-1)) r₂ =
        |Real.arctan (r₁ 0 / (r₁ 1 + 1)) - Real.arctan (r₂ 0 / (r₂ 1 + 1))| := by
      conv_lhs => rw [← euclideanPair_eta r₁, ← euclideanPair_eta r₂]
      exact angle_qneg_eq_abs_arctan_sub hy₁ hy₂
    rw [hang, harctan₁, harctan₂]
    exact abs_sub_mul_mem_image_range hθ₀_nn hm₁ hm₂
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

private lemma card_pinnedAngleSet_symmetricTangentSet_xaxis_le (n : ℕ) (x₀ : ℝ) :
    (pinnedAngleSet (symmetricTangentSet n) (euclideanPair x₀ 0)).card ≤ 7 := by
  let p := euclideanPair x₀ 0
  let uPos := euclideanPair (-x₀) 1
  let uNeg := euclideanPair (-x₀) (-1)
  let ePos := euclideanPair 1 0
  let eNeg := euclideanPair (-1) 0
  let A_p : Finset ℝ :=
    {0,
     InnerProductGeometry.angle uPos uNeg,
     InnerProductGeometry.angle uPos ePos,
     InnerProductGeometry.angle uPos eNeg,
     InnerProductGeometry.angle uNeg ePos,
     InnerProductGeometry.angle uNeg eNeg,
     InnerProductGeometry.angle ePos eNeg}
  have huPos_ne : uPos ≠ 0 := fun h ↦ by
    rw [← euclideanPair_zero] at h; have := (euclideanPair_inj.mp h).2; norm_num at this
  have huNeg_ne : uNeg ≠ 0 := fun h ↦ by
    rw [← euclideanPair_zero] at h; have := (euclideanPair_inj.mp h).2; norm_num at this
  have hePos_ne : ePos ≠ 0 := fun h ↦ by
    rw [← euclideanPair_zero] at h; have := (euclideanPair_inj.mp h).1; norm_num at this
  have heNeg_ne : eNeg ≠ 0 := fun h ↦ by
    rw [← euclideanPair_zero] at h; have := (euclideanPair_inj.mp h).1; norm_num at this
  have hray : ∀ r ∈ symmetricTangentSet n, r ≠ p →
      ∃ u, (u = uPos ∨ u = uNeg ∨ u = ePos ∨ u = eNeg) ∧ ∃ c : ℝ, 0 < c ∧ r -ᵥ p = c • u := by
    intro r hr hne
    rw [symmetricTangentSet_def, Finset.mem_insert, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrX
    · refine ⟨uPos, Or.inl rfl, 1, zero_lt_one, ?_⟩
      dsimp only [p, uPos]
      rw [euclideanPair_vsub, one_smul, zero_sub, sub_zero]
    · refine ⟨uNeg, Or.inr (Or.inl rfl), 1, zero_lt_one, ?_⟩
      dsimp only [p, uNeg]
      rw [euclideanPair_vsub, one_smul, zero_sub, sub_zero]
    · rcases Finset.mem_image.mp hrX with ⟨k, -, rfl⟩
      set x := Real.tan (((k + 1 : ℕ) : ℝ) * (Real.pi / (4 * (n : ℝ))))
      have hx_ne : x ≠ x₀ := fun hEq ↦ hne (by rw [hEq])
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · refine ⟨eNeg, Or.inr (Or.inr (Or.inr rfl)), x₀ - x, sub_pos.mpr hlt, ?_⟩
        dsimp only [p, eNeg]
        rw [euclideanPair_vsub, euclideanPair_smul]
        congr 1 <;> ring
      · refine ⟨ePos, Or.inr (Or.inr (Or.inl rfl)), x - x₀, sub_pos.mpr hgt, ?_⟩
        dsimp only [p, ePos]
        rw [euclideanPair_vsub, euclideanPair_smul]
        congr 1 <;> ring
  have hsub : pinnedAngleSet (symmetricTangentSet n) p ⊆ A_p := by
    intro θ hθ
    rcases mem_pinnedAngleSet_iff.mp hθ with ⟨r₁, hr₁, r₂, hr₂, hne₁, hne₂, -, rfl⟩
    obtain ⟨u₁, hu₁, c₁, hc₁, hv₁⟩ := hray r₁ hr₁ hne₁
    obtain ⟨u₂, hu₂, c₂, hc₂, hv₂⟩ := hray r₂ hr₂ hne₂
    rw [EuclideanGeometry.angle, hv₁, hv₂,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hc₁,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hc₂]
    rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl | rfl
    · simp [A_p, InnerProductGeometry.angle_self huPos_ne]
    · simp [A_p]
    · simp [A_p]
    · simp [A_p]
    · rw [InnerProductGeometry.angle_comm]; simp [A_p]
    · simp [A_p, InnerProductGeometry.angle_self huNeg_ne]
    · simp [A_p]
    · simp [A_p]
    · rw [InnerProductGeometry.angle_comm]; simp [A_p]
    · rw [InnerProductGeometry.angle_comm]; simp [A_p]
    · simp [A_p, InnerProductGeometry.angle_self hePos_ne]
    · simp [A_p]
    · rw [InnerProductGeometry.angle_comm]; simp [A_p]
    · rw [InnerProductGeometry.angle_comm]; simp [A_p]
    · rw [InnerProductGeometry.angle_comm]; simp [A_p]
    · simp [A_p, InnerProductGeometry.angle_self heNeg_ne]
  have hA_card : A_p.card ≤ 7 := by
    dsimp only [A_p]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              (Finset.card_insert_le _ _) 1)) 1)) 1)) 1)) 1)
  exact (Finset.card_le_card hsub).trans hA_card

/-- For every `n ≥ 3`, the non-collinear `n`-point configuration `symmetricTangentSet n`
determines at most `14 * n` distinct angles, witnessing the general $O(n)$ optimality of the
baseline linear angle bound. -/
theorem card_angleSet_symmetricTangentSet_le {n : ℕ} (hn : 3 ≤ n) :
    (angleSet (symmetricTangentSet n)).card ≤ 14 * n := by
  let S := symmetricTangentSet n
  let X : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.range (n - 2)).image fun k ↦
      euclideanPair (Real.tan (((k + 1 : ℕ) : ℝ) * (Real.pi / (4 * (n : ℝ))))) 0
  have hS_eq : S = insert (euclideanPair 0 1) (insert (euclideanPair 0 (-1)) X) :=
    symmetricTangentSet_def n
  have hbi : angleSet S =
      pinnedAngleSet S (euclideanPair 0 1) ∪
        (pinnedAngleSet S (euclideanPair 0 (-1)) ∪ X.biUnion (pinnedAngleSet S)) := by
    rw [angleSet_def]
    conv_lhs =>
      enter [1]
      rw [hS_eq]
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
  have hqPos := card_pinnedAngleSet_symmetricTangentSet_qpos_le hn
  have hqNeg := card_pinnedAngleSet_symmetricTangentSet_qneg_le hn
  have hX_bi : (X.biUnion (pinnedAngleSet S)).card ≤ 7 * (n - 2) := by
    have hsum : ∑ p ∈ X, (pinnedAngleSet S p).card ≤ ∑ _p ∈ X, 7 := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
      exact card_pinnedAngleSet_symmetricTangentSet_xaxis_le n _
    have hX_card : X.card ≤ n - 2 := Finset.card_image_le.trans (by rw [Finset.card_range])
    calc
      (X.biUnion (pinnedAngleSet S)).card ≤ ∑ p ∈ X, (pinnedAngleSet S p).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ X, 7 := hsum
      _ = X.card * 7 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 7 * (n - 2) := by omega
  have hunion :
      (angleSet S).card ≤
        (pinnedAngleSet S (euclideanPair 0 1)).card +
          ((pinnedAngleSet S (euclideanPair 0 (-1))).card +
            (X.biUnion (pinnedAngleSet S)).card) := by
    rw [hbi]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  dsimp only [S] at hX_bi hunion
  omega

/-- Non-collinear linear-angle sharpness: for every `n ≥ 3`, there exists a non-collinear
`n`-point subset `P ⊆ EuclideanSpace ℝ (Fin 2)` determining at most `14 * n` distinct angles. -/
theorem exists_not_collinear_card_eq_and_card_angleSet_le_linear {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (angleSet P).card ≤ 14 * n :=
  ⟨symmetricTangentSet n, card_symmetricTangentSet hn, not_collinear_symmetricTangentSet hn,
    card_angleSet_symmetricTangentSet_le hn⟩

/-! ### 3. Bipartite Beck Direction Theorem and Boundary Guards -/

/-- **Bipartite Beck direction theorem**: if `P` and `Q` are disjoint `N`-point subsets of
`EuclideanSpace ℝ (Fin 2)` with `1 ≤ N` and every collinear subset of `Q` has cardinality at most
`AffineSubspace.bipartiteBeckConst * N`, then there exists `p ∈ P` whose guarded non-vertical
slope set, full coordinate slope image, and pencil `AffineSubspace.planarPencilLines p Q` all have
cardinality at least `AffineSubspace.bipartiteBeckConst * N`. -/
theorem exists_card_directions_ge_bipartiteBeck
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) {N : ℕ} (hN : 1 ≤ N)
    (hdisj : Disjoint P Q) (hP : P.card = N) (hQ : Q.card = N)
    (hcol : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ AffineSubspace.bipartiteBeckConst * (N : ℝ)) :
    ∃ p ∈ P,
      AffineSubspace.bipartiteBeckConst * (N : ℝ) ≤
        (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) ∧
      AffineSubspace.bipartiteBeckConst * (N : ℝ) ≤
        ((Q.image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) ∧
      AffineSubspace.bipartiteBeckConst * (N : ℝ) ≤
        ((AffineSubspace.planarPencilLines p Q).card : ℝ) := by
  obtain ⟨p, hpP, hslopes⟩ :=
    AffineSubspace.exists_card_slopes_ge_bipartiteBeck P Q hN hdisj hP.ge hQ.ge hcol
  have hsub_full :
      ((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)) ⊆
        Q.image fun q ↦ (p 1 - q 1) / (p 0 - q 0) :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hfull_ge : AffineSubspace.bipartiteBeckConst * (N : ℝ) ≤
      ((Q.image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) :=
    hslopes.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_full))
  have hlines_eq := AffineSubspace.card_slopes_eq_card_planarPencilLines_filter p Q
  have hlines_le :
      (AffineSubspace.planarPencilLines p (Q.filter fun q ↦ p 0 ≠ q 0)).card ≤
        (AffineSubspace.planarPencilLines p Q).card :=
    Finset.card_le_card (AffineSubspace.planarPencilLines_mono p (Finset.filter_subset _ _))
  have hlines_ge :
      AffineSubspace.bipartiteBeckConst * (N : ℝ) ≤
        ((AffineSubspace.planarPencilLines p Q).card : ℝ) :=
    hslopes.trans (Nat.cast_le.mpr (hlines_eq.trans_le hlines_le))
  exact ⟨p, hpP, hslopes, hfull_ge, hlines_ge⟩

/-- Existential-constant formulation of the bipartite Beck direction bound over all `1 ≤ N` and
disjoint `N`-point planar sets `P, Q`. -/
theorem exists_const_bipartiteBeck_directions :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P Q : Finset (EuclideanSpace ℝ (Fin 2))) (N : ℕ),
        1 ≤ N → Disjoint P Q → P.card = N → Q.card = N →
        (∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
          (T.card : ℝ) ≤ c * (N : ℝ)) →
        ∃ p ∈ P,
          c * (N : ℝ) ≤
            (((Q.filter fun q ↦ p 0 ≠ q 0).image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) ∧
          c * (N : ℝ) ≤ ((Q.image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) ∧
          c * (N : ℝ) ≤ ((AffineSubspace.planarPencilLines p Q).card : ℝ) :=
  ⟨AffineSubspace.bipartiteBeckConst, AffineSubspace.bipartiteBeckConst_pos,
    fun P Q N hN hdisj hP hQ hcol ↦
      exists_card_directions_ge_bipartiteBeck (N := N) P Q hN hdisj hP hQ hcol⟩

/-- Boundary witness at `N = 0` showing that `1 ≤ N` is indispensable in the bipartite Beck
direction bound: `P = ∅` and `Q = ∅` are disjoint `0`-element sets satisfying `|T| ≤ c * 0` for
every collinear `T ⊆ Q` and every `c : ℝ` (in particular every `c > 0`), yet no `p ∈ P` exists. -/
theorem not_exists_mem_empty_bipartiteBeck (c : ℝ) :
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := ∅
    let Q : Finset (EuclideanSpace ℝ (Fin 2)) := ∅
    Disjoint P Q ∧ P.card = 0 ∧ Q.card = 0 ∧
      (∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
        (T.card : ℝ) ≤ c * (0 : ℝ)) ∧
      ¬ ∃ p ∈ P, c * (0 : ℝ) ≤ ((Q.image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) := by
  refine ⟨Finset.disjoint_empty_left ∅, Finset.card_empty, Finset.card_empty, ?_, ?_⟩
  · rintro T hTQ -
    rw [Finset.subset_empty.mp hTQ, Finset.card_empty, Nat.cast_zero, mul_zero]
  · rintro ⟨p, hp, -⟩
    exact Finset.notMem_empty p hp

/-- Vertical-alignment division-by-zero collision witness: from `p = (0, 0)`, the points
`q₁ = (0, 1)` and `q₂ = (1, 0)` are both distinct from `p` and span distinct affine lines
`line[ℝ, p, q₁] ≠ line[ℝ, p, q₂]`, yet their unguarded coordinate slope expressions both evaluate
to `0` under `x / 0 = 0`, justifying the non-vertical guard `p 0 ≠ q 0`. -/
theorem vertical_slope_div_zero_collision :
    let p := euclideanPair 0 0
    let q₁ := euclideanPair 0 1
    let q₂ := euclideanPair 1 0
    q₁ ≠ p ∧ q₂ ≠ p ∧ line[ℝ, p, q₁] ≠ line[ℝ, p, q₂] ∧
      (p 1 - q₁ 1) / (p 0 - q₁ 0) = 0 ∧
      (p 1 - q₂ 1) / (p 0 - q₂ 0) = 0 ∧
      (p 1 - q₁ 1) / (p 0 - q₁ 0) = (p 1 - q₂ 1) / (p 0 - q₂ 0) := by
  classical
  intro p q₁ q₂
  have hq₁p : q₁ ≠ p := fun h ↦ by
    have := (euclideanPair_inj.mp h).2; norm_num at this
  have hq₂p : q₂ ≠ p := fun h ↦ by
    have := (euclideanPair_inj.mp h).1; norm_num at this
  have hline_ne : line[ℝ, p, q₁] ≠ line[ℝ, p, q₂] := by
    intro heq
    have hq₁_mem : q₁ ∈ line[ℝ, p, q₂] := heq ▸ right_mem_affineSpan_pair ℝ p q₁
    have hcol : Collinear ℝ ({q₁, p, q₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
      collinear_insert_of_mem_affineSpan_pair hq₁_mem
    have hsub :
        (rightIsoscelesWitness : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {q₁, p, q₂} := by
      intro x hx
      have hx' : x ∈ rightIsoscelesWitness := hx
      rw [rightIsoscelesWitness_def] at hx'
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rcases Finset.mem_insert.mp hx' with rfl | hx'
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · rw [Finset.mem_singleton.mp hx']
          exact Set.mem_insert _ _
    exact not_collinear_rightIsoscelesWitness (hcol.subset hsub)
  have hs₁ : (p 1 - q₁ 1) / (p 0 - q₁ 0) = 0 := by simp [p, q₁]
  have hs₂ : (p 1 - q₂ 1) / (p 0 - q₂ 0) = 0 := by simp [p, q₂]
  exact ⟨hq₁p, hq₂p, hline_ne, hs₁, hs₂, hs₁.trans hs₂.symm⟩

end Papers.arxiv_2406_06206
