module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.GaugeDuality

/-!
# Planar Non-Vacuity and Section 3 Discrepancy Witnesses

Explicit $\mathbb{R}^2$ witnesses complementing Section 3 of Rolf Schneider,
*"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`):

- Non-vacuity: `hyperbolaPseudoConeFinTwo` is both smooth and strictly convex inside
  `interior nonnegQuadrantFinTwo`, with non-convex quadratic gauge
  `not_convexOn_neg_half_sq_pseudoGauge_hyperbola` and Hessian index witness
  `hessian_sum_xi_ne_fderiv_hyperbolaPseudoConeFinTwo`.
- Counterexample `shiftedHyperbolaFinTwo`
  ($K = \{(x_0, x_1) \in \mathbb{R}^2 \mid x_0 \ge 0,\, x_1 \ge 0,\, (x_0 + 1)(x_1 + 1) \ge 2\}$):
  $K$ is a smooth, strictly convex `nonnegQuadrantFinTwo`-pseudo-cone inside `interior C`, yet:
  1. `copolar K` is **not** strictly convex inside `interior (polarCone C)` (contra line 216);
  2. `crucialDualMap K` is **not** surjective onto `innerFrontier (polarCone C) (copolar K)`
     (missing `(-1, -3)`, contra line 219);
  3. `-gradient ((1 / 2) * pseudoGauge K ^ 2)` is **not** surjective onto `interior (polarCone C)`
     (missing `(-1, -3)`, contra line 244).

## Main declarations

- `isSmoothInside_hyperbolaPseudoConeFinTwo`, `isStrictlyConvexInside_hyperbolaPseudoConeFinTwo`,
  `not_convexOn_neg_half_sq_pseudoGauge_hyperbola`,
  `hessian_sum_xi_ne_fderiv_hyperbolaPseudoConeFinTwo`.
- `shiftedHyperbolaFinTwo`, `shiftedHyperbolaFinTwo_def`, `mem_shiftedHyperbolaFinTwo`,
  `isCPseudoCone_shiftedHyperbolaFinTwo`, `isSmoothInside_shiftedHyperbolaFinTwo`,
  `isStrictlyConvexInside_shiftedHyperbolaFinTwo`.
- `not_isStrictlyConvexInside_copolar_shiftedHyperbolaFinTwo`,
  `notMem_range_crucialDualMap_shiftedHyperbolaFinTwo`,
  `not_surjOn_neg_gradient_half_sq_shiftedHyperbolaFinTwo`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- `\label{sec3}` (lines 215–266): non-vacuity and counterexample witnesses for lines 216, 219, 244,
  251, and 262.

## Formalization Notes

Documents the Section 3 dual strict-convexity, surjectivity, ray-concavity, and Hessian summation
index discrepancies at lines 216, 219, 244, 251, and 262.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Private coordinate helpers -/

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### Non-vacuity and Section 3 errata counterexamples (`ℝ^2`) -/

section PlanarGaugeWitnesses

private lemma hyperbola_param_curve_eq {a c : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_eq : K = {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ c ≤ (x 0 + a) * (x 1 + a)})
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ innerFrontier nonnegQuadrantFinTwo K) :
    (x 0 + a) * (x 1 + a) = c ∧ 0 < x 0 ∧ 0 < x 1 := by
  have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ K ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ c ≤ (y 0 + a) * (y 1 + a) := fun y ↦ by
    rw [hK_eq]; rfl
  obtain ⟨hx0, hx1⟩ := mem_interior_nonnegQuadrantFinTwo.mp hx.2
  have hxK : x ∈ K := by
    have hsub : K = closure K := by
      rw [hK_eq]
      let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
      let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
      exact ((isClosed_le (continuous_const (y := (0 : ℝ))) π₀.continuous).inter
        ((isClosed_le (continuous_const (y := (0 : ℝ))) π₁.continuous).inter
          (isClosed_le (continuous_const (y := c))
            ((π₀.continuous.add continuous_const).mul
              (π₁.continuous.add continuous_const))))).closure_eq.symm
    rw [hsub]; exact frontier_subset_closure hx.1
  refine ⟨le_antisymm ?_ ((hmem_iff x).mp hxK).2.2, hx0, hx1⟩
  by_contra hgt; push Not at hgt
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | 0 < y 0 ∧ 0 < y 1 ∧ c < (y 0 + a) * (y 1 + a)}
  have hS_open : IsOpen S := by
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    exact (isOpen_lt continuous_const π₀.continuous).inter
      ((isOpen_lt continuous_const π₁.continuous).inter
        (isOpen_lt continuous_const
          ((π₀.continuous.add continuous_const).mul (π₁.continuous.add continuous_const))))
  have hS_sub : S ⊆ K := fun y hy ↦ (hmem_iff y).mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
  exact hx.1.2 (interior_maximal hS_sub hS_open ⟨hx0, hx1, hgt⟩)

private lemma hyperbola_param_outerNormal_and_strict {a c : ℝ} (ha : 0 ≤ a) (hc : a ^ 2 < c)
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_eq : K = {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ c ≤ (x 0 + a) * (x 1 + a)})
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ innerFrontier nonnegQuadrantFinTwo K) :
    let w : EuclideanSpace ℝ (Fin 2) := vec2 (-(x 1 + a)) (-(x 0 + a))
    0 < ‖w‖ ∧
      IsPseudoOuterNormal K x (‖w‖⁻¹ • w) ∧
      ∀ z ∈ K, ⟪z, ‖w‖⁻¹ • w⟫ = ⟪x, ‖w‖⁻¹ • w⟫ → z = x := by
  have hc_pos : 0 < c := lt_of_le_of_lt (sq_nonneg a) hc
  have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ K ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ c ≤ (y 0 + a) * (y 1 + a) := fun y ↦ by
    rw [hK_eq]; rfl
  obtain ⟨hxeq, _, hx1⟩ := hyperbola_param_curve_eq hK_eq hx
  let w : EuclideanSpace ℝ (Fin 2) := vec2 (-(x 1 + a)) (-(x 0 + a))
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp only [vec2_zero, PiLp.zero_apply, w] at h0'; linarith
  have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hunit_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm.le), inv_mul_cancel₀ hw_norm.ne']
  have hnor_w : ∀ z ∈ K, ⟪z - x, w⟫ ≤ 0 ∧ (⟪z, w⟫ = ⟪x, w⟫ → z = x) := fun z hz ↦ by
    obtain ⟨hz0, hz1, hzmul⟩ := (hmem_iff z).mp hz
    set s₁ : ℝ := (x 1 + a) * (z 0 + a)
    set s₂ : ℝ := (x 0 + a) * (z 1 + a)
    have hs₁ : 0 ≤ s₁ := mul_nonneg (by linarith) (by linarith)
    have hs₂ : 0 ≤ s₂ := mul_nonneg (by linarith) (by linarith)
    have hdiff : (s₁ - s₂) ^ 2 = (s₁ + s₂) ^ 2 - 4 * c * ((z 0 + a) * (z 1 + a)) := by
      dsimp [s₁, s₂]; rw [← hxeq]; ring
    have hprod4 : (2 * c) ^ 2 ≤ 4 * c * ((z 0 + a) * (z 1 + a)) := by
      have hmul := mul_le_mul_of_nonneg_left hzmul (by positivity : 0 ≤ 4 * c); linarith
    have hsq : (2 * c) ^ 2 ≤ (s₁ + s₂) ^ 2 := by linarith [sq_nonneg (s₁ - s₂)]
    have hsum_pos : 0 < s₁ + s₂ + 2 * c := by linarith
    have hmul_nn : 0 ≤ (s₁ + s₂ - 2 * c) * (s₁ + s₂ + 2 * c) := by
      have hfactor : (s₁ + s₂ - 2 * c) * (s₁ + s₂ + 2 * c) = (s₁ + s₂) ^ 2 - (2 * c) ^ 2 := by ring
      linarith
    have hs_ge : 2 * c ≤ s₁ + s₂ := sub_nonneg.mp (nonneg_of_mul_nonneg_left hmul_nn hsum_pos)
    have hzw : ⟪z - x, w⟫ = 2 * c - (s₁ + s₂) := by
      rw [inner_fin_two]; simp only [PiLp.sub_apply, vec2_zero, vec2_one, w]
      dsimp [s₁, s₂]; linear_combination 2 * hxeq
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have h0 : ⟪z - x, w⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
    have hs_eq : s₁ + s₂ = 2 * c := by linarith
    have hprod_le : (s₁ - s₂) ^ 2 ≤ 0 := by
      rw [hdiff, hs_eq]; linarith
    have hs_diff : s₁ = s₂ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hprod_le (sq_nonneg _)))
    have hs₁_eq : s₁ = c := by linarith
    have hs₂_eq : s₂ = c := by linarith
    have hz0_eq : z 0 = x 0 := by
      have hprod0 : (x 1 + a) * (z 0 - x 0) = 0 := by
        dsimp [s₁] at hs₁_eq; linear_combination hs₁_eq - hxeq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left (by linarith))
    have hz1_eq : z 1 = x 1 := by
      have hprod1 : (x 0 + a) * (z 1 - x 1) = 0 := by
        dsimp [s₂] at hs₂_eq; linear_combination hs₂_eq - hxeq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod1).resolve_left (by linarith))
    ext i; fin_cases i <;> simp [hz0_eq, hz1_eq]
  refine ⟨hw_norm, ⟨hx.1, hunit_norm, fun z hz ↦ ?_⟩, fun z hz heq ↦ ?_⟩
  · rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw_norm.le) (hnor_w z hz).1
  · rw [real_inner_smul_right, real_inner_smul_right] at heq
    exact (hnor_w z hz).2 (mul_left_cancel₀ (inv_pos.mpr hw_norm).ne' heq)

private lemma hyperbola_param_unique_outerNormal {a c : ℝ} (ha : 0 ≤ a) (hc : a ^ 2 < c)
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_eq : K = {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ c ≤ (x 0 + a) * (x 1 + a)})
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ innerFrontier nonnegQuadrantFinTwo K) :
    ∃! u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, IsPseudoOuterNormal K x u.1 := by
  have hc_pos : 0 < c := lt_of_le_of_lt (sq_nonneg a) hc
  have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ K ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ c ≤ (y 0 + a) * (y 1 + a) := fun y ↦ by
    rw [hK_eq]; rfl
  obtain ⟨hxeq, hx0, hx1⟩ := hyperbola_param_curve_eq hK_eq hx
  obtain ⟨hw_norm, hnor_u₀, _⟩ := hyperbola_param_outerNormal_and_strict ha hc hK_eq hx
  let w : EuclideanSpace ℝ (Fin 2) := vec2 (-(x 1 + a)) (-(x 0 + a))
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr hnor_u₀.norm_eq_one⟩
  refine ⟨u₀, hnor_u₀, fun v hv ↦ ?_⟩
  set δ : ℝ := min (x 0 / 2) (x 1 * (x 0 + a) ^ 2 / (4 * c))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hx0) (div_pos (mul_pos hx1 (by positivity)) (by positivity))
  have hy_mem : ∀ h : ℝ, |h| < δ → vec2 (x 0 + h) (c / (x 0 + a + h) - a) ∈ K := fun h hh ↦ by
    have hh0 : |h| < x 0 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh1 : |h| < x 1 * (x 0 + a) ^ 2 / (4 * c) := lt_of_lt_of_le hh (min_le_right _ _)
    have hx0h_pos : 0 < x 0 + h := by linarith [(abs_lt.mp hh0).1]
    have hden_ge : (x 0 + a) / 2 < x 0 + a + h := by linarith [(abs_lt.mp hh0).1]
    have hden_pos : 0 < x 0 + a + h := by linarith
    have hdiff_eq : c / (x 0 + a + h) - a - x 1 =
        -(c * h) / ((x 0 + a) * (x 0 + a + h)) := by
      have h1 : x 1 + a = c / (x 0 + a) := by field_simp [(by linarith : x 0 + a ≠ 0)]; linarith
      calc c / (x 0 + a + h) - a - x 1 = c / (x 0 + a + h) - (x 1 + a) := by ring
        _ = c / (x 0 + a + h) - c / (x 0 + a) := by rw [h1]
        _ = -(c * h) / ((x 0 + a) * (x 0 + a + h)) := by
          field_simp [(by linarith : x 0 + a ≠ 0), hden_pos.ne']; ring
    have habs_diff : |c / (x 0 + a + h) - a - x 1| ≤ x 1 / 2 := by
      rw [hdiff_eq, abs_div, abs_neg, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (mul_pos (by linarith : 0 < x 0 + a) hden_pos),
        div_le_iff₀ (mul_pos (by linarith : 0 < x 0 + a) hden_pos)]
      have hh_bound : c * |h| < (x 1 / 2) * ((x 0 + a) * ((x 0 + a) / 2)) := by
        calc c * |h| < c * (x 1 * (x 0 + a) ^ 2 / (4 * c)) := mul_lt_mul_of_pos_left hh1 hc_pos
          _ = (x 1 / 2) * ((x 0 + a) * ((x 0 + a) / 2)) := by field_simp [hc_pos.ne']; ring
      exact hh_bound.le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hden_ge.le (by linarith)) (by positivity))
    rw [hmem_iff]
    simp only [vec2_zero, vec2_one]
    refine ⟨hx0h_pos.le, by linarith [(abs_le.mp habs_diff).1], ?_⟩
    rw [sub_add_cancel, show x 0 + h + a = x 0 + a + h by ring, mul_div_cancel₀ _ hden_pos.ne']
  have hlin : ∀ h : ℝ, |h| < δ →
      h * ((x 0 + a) * (x 0 + a + h) * v.1 0 - c * v.1 1) ≤ 0 := fun h hh ↦ by
    have hh0 : |h| < x 0 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
    have hden_pos : 0 < x 0 + a + h := by linarith [(abs_lt.mp hh0).1]
    have hineq := hv.inner_sub_le (hy_mem h hh)
    rw [inner_fin_two] at hineq
    have hdiff_eq : c / (x 0 + a + h) - a - x 1 =
        -(c * h) / ((x 0 + a) * (x 0 + a + h)) := by
      have h1 : x 1 + a = c / (x 0 + a) := by field_simp [(by linarith : x 0 + a ≠ 0)]; linarith
      calc c / (x 0 + a + h) - a - x 1 = c / (x 0 + a + h) - (x 1 + a) := by ring
        _ = c / (x 0 + a + h) - c / (x 0 + a) := by rw [h1]
        _ = -(c * h) / ((x 0 + a) * (x 0 + a + h)) := by
          field_simp [(by linarith : x 0 + a ≠ 0), hden_pos.ne']; ring
    simp only [PiLp.sub_apply, vec2_zero, vec2_one, show x 0 + h - x 0 = h by ring, hdiff_eq]
      at hineq
    have hmul := mul_le_mul_of_nonneg_right hineq
      (mul_pos (by linarith : 0 < x 0 + a) hden_pos).le
    rw [zero_mul] at hmul
    convert hmul using 1
    field_simp [(by linarith : x 0 + a ≠ 0), hden_pos.ne']; ring
  have hrel : (x 0 + a) ^ 2 * v.1 0 - c * v.1 1 = 0 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set h : ℝ := min (δ / 2) (ε / ((x 0 + a) * (|v.1 0| + 1)))
      have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (div_pos hε (by positivity))
      have hh_abs : |h| < δ := by
        rw [abs_of_pos hh_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hpos := div_nonpos_of_nonpos_of_nonneg (hlin h hh_abs) hh_pos.le
      rw [mul_div_cancel_left₀ _ hh_pos.ne'] at hpos
      have hh_bd : (x 0 + a) * h * (-v.1 0) ≤ ε := by
        have hle := min_le_right (δ / 2) (ε / ((x 0 + a) * (|v.1 0| + 1)))
        have h1 : h * ((x 0 + a) * (|v.1 0| + 1)) ≤ ε :=
          (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
            (div_mul_cancel₀ ε (by positivity))
        calc (x 0 + a) * h * (-v.1 0) ≤ (x 0 + a) * h * |v.1 0| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg (by linarith) hh_pos.le)
          _ ≤ h * ((x 0 + a) * (|v.1 0| + 1)) := by nlinarith [hh_pos, (by linarith : 0 < x 0 + a)]
          _ ≤ ε := h1
      linarith [show (x 0 + a) ^ 2 * v.1 0 - c * v.1 1 =
        ((x 0 + a) * (x 0 + a + h) * v.1 0 - c * v.1 1) + (x 0 + a) * h * (-v.1 0) by ring]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set t : ℝ := min (δ / 2) (ε / ((x 0 + a) * (|v.1 0| + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos hε (by positivity))
      have ht_abs : |-t| < δ := by
        rw [abs_neg, abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have hnonneg : 0 ≤ (x 0 + a) * (x 0 + a + -t) * v.1 0 - c * v.1 1 :=
        nonneg_of_mul_nonpos_right (hlin (-t) ht_abs) (neg_lt_zero.mpr ht_pos)
      have ht_bd : (x 0 + a) * t * (-v.1 0) ≤ ε := by
        have hle := min_le_right (δ / 2) (ε / ((x 0 + a) * (|v.1 0| + 1)))
        have h1 : t * ((x 0 + a) * (|v.1 0| + 1)) ≤ ε :=
          (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
            (div_mul_cancel₀ ε (by positivity))
        calc (x 0 + a) * t * (-v.1 0) ≤ (x 0 + a) * t * |v.1 0| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg (by linarith) ht_pos.le)
          _ ≤ t * ((x 0 + a) * (|v.1 0| + 1)) := by nlinarith [ht_pos, (by linarith : 0 < x 0 + a)]
          _ ≤ ε := h1
      linarith [show (x 0 + a) ^ 2 * v.1 0 - c * v.1 1 =
        ((x 0 + a) * (x 0 + a + -t) * v.1 0 - c * v.1 1) - (x 0 + a) * t * (-v.1 0) by ring]
  have hv_slope : (x 0 + a) * v.1 0 = (x 1 + a) * v.1 1 := by
    have hmul : (x 0 + a) * ((x 0 + a) * v.1 0) = (x 0 + a) * ((x 1 + a) * v.1 1) := by
      calc (x 0 + a) * ((x 0 + a) * v.1 0) = (x 0 + a) ^ 2 * v.1 0 := by ring
        _ = c * v.1 1 := by linarith
        _ = (x 0 + a) * ((x 1 + a) * v.1 1) := by rw [← hxeq]; ring
    exact mul_left_cancel₀ (by linarith) hmul
  have hv0_nonpos : v.1 0 ≤ 0 := by
    let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 (x 0 + 1) (x 1)
    have hz₀ : z₀ ∈ K := (hmem_iff z₀).mpr ⟨by simp only [vec2_zero, z₀]; linarith, hx1.le,
      by simp only [vec2_zero, vec2_one, z₀]; nlinarith⟩
    have hineq := hv.inner_sub_le hz₀
    rw [inner_fin_two] at hineq
    simp only [PiLp.sub_apply, vec2_zero, vec2_one, z₀, add_sub_cancel_left, sub_self] at hineq
    linarith
  have hv_norm : v.1 0 ^ 2 + v.1 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hv.norm_eq_one
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hu_norm : u₀.1 0 ^ 2 + u₀.1 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u₀.2)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hu_slope : (x 0 + a) * u₀.1 0 = (x 1 + a) * u₀.1 1 := by
    change (x 0 + a) * (‖w‖⁻¹ * -(x 1 + a)) = (x 1 + a) * (‖w‖⁻¹ * -(x 0 + a)); ring
  have hu0_nonpos : u₀.1 0 ≤ 0 := by
    change ‖w‖⁻¹ * -(x 1 + a) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw_norm.le) (by linarith)
  have hv0_sq : v.1 0 ^ 2 = u₀.1 0 ^ 2 := by
    have h1 : ((x 1 + a) ^ 2 + (x 0 + a) ^ 2) * v.1 0 ^ 2 = (x 1 + a) ^ 2 := by
      have hsq := congrArg (· ^ 2) hv_slope
      linear_combination hsq + (x 1 + a) ^ 2 * hv_norm
    have h2 : ((x 1 + a) ^ 2 + (x 0 + a) ^ 2) * u₀.1 0 ^ 2 = (x 1 + a) ^ 2 := by
      have hsq := congrArg (· ^ 2) hu_slope
      linear_combination hsq + (x 1 + a) ^ 2 * hu_norm
    have hsum_pos : 0 < (x 1 + a) ^ 2 + (x 0 + a) ^ 2 := by positivity
    exact mul_left_cancel₀ hsum_pos.ne' (h1.trans h2.symm)
  have hv0_eq : v.1 0 = u₀.1 0 := by nlinarith [sq_nonneg (v.1 0 - u₀.1 0)]
  have hv1_eq : v.1 1 = u₀.1 1 :=
    mul_left_cancel₀ (by linarith : x 1 + a ≠ 0) (by rw [← hv_slope, ← hu_slope, hv0_eq])
  ext i; fin_cases i <;> simp [hv0_eq, hv1_eq]

private lemma isSmooth_and_strictlyConvex_hyperbola_param {a c : ℝ} (ha : 0 ≤ a) (hc : a ^ 2 < c)
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_eq : K = {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ c ≤ (x 0 + a) * (x 1 + a)}) :
    IsSmoothInside nonnegQuadrantFinTwo K ∧ IsStrictlyConvexInside nonnegQuadrantFinTwo K :=
  ⟨fun _ hx ↦ hyperbola_param_unique_outerNormal ha hc hK_eq hx, fun x hx ↦ by
    let w : EuclideanSpace ℝ (Fin 2) := vec2 (-(x 1 + a)) (-(x 0 + a))
    obtain ⟨_, hnor, hstrict⟩ := hyperbola_param_outerNormal_and_strict ha hc hK_eq hx
    exact ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr hnor.norm_eq_one⟩, hnor, hstrict⟩⟩

/-- The smooth planar hyperbola `hyperbolaPseudoConeFinTwo` is smooth inside
`interior nonnegQuadrantFinTwo`. -/
theorem isSmoothInside_hyperbolaPseudoConeFinTwo :
    IsSmoothInside nonnegQuadrantFinTwo hyperbolaPseudoConeFinTwo := by
  refine (isSmooth_and_strictlyConvex_hyperbola_param (a := 0) (c := 1) le_rfl (by norm_num) ?_).1
  ext x; rw [mem_hyperbolaPseudoConeFinTwo]; simp only [Set.mem_ofPred_eq, add_zero]
  exact ⟨fun h ↦ ⟨h.1.le, h.2.1.le, h.2.2⟩, fun ⟨h0, h1, hmul⟩ ↦
    ⟨lt_of_le_of_ne h0 fun h ↦ by rw [← h, zero_mul] at hmul; linarith,
     lt_of_le_of_ne h1 fun h ↦ by rw [← h, mul_zero] at hmul; linarith, hmul⟩⟩

/-- The smooth planar hyperbola `hyperbolaPseudoConeFinTwo` is strictly convex inside
`interior nonnegQuadrantFinTwo`. -/
theorem isStrictlyConvexInside_hyperbolaPseudoConeFinTwo :
    IsStrictlyConvexInside nonnegQuadrantFinTwo hyperbolaPseudoConeFinTwo := by
  refine (isSmooth_and_strictlyConvex_hyperbola_param (a := 0) (c := 1) le_rfl (by norm_num) ?_).2
  ext x; rw [mem_hyperbolaPseudoConeFinTwo]; simp only [Set.mem_ofPred_eq, add_zero]
  exact ⟨fun h ↦ ⟨h.1.le, h.2.1.le, h.2.2⟩, fun ⟨h0, h1, hmul⟩ ↦
    ⟨lt_of_le_of_ne h0 fun h ↦ by rw [← h, zero_mul] at hmul; linarith,
     lt_of_le_of_ne h1 fun h ↦ by rw [← h, mul_zero] at hmul; linarith, hmul⟩⟩

/-- The shifted planar hyperbola pseudo-cone
$K = \{(x_0, x_1) \in \mathbb{R}^2 \mid x_0 \ge 0,\, x_1 \ge 0,\, (x_0 + 1)(x_1 + 1) \ge 2\}$. -/
@[expose] def shiftedHyperbolaFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2 ≤ (x 0 + 1) * (x 1 + 1)}

/-- Definitional unfolding of `shiftedHyperbolaFinTwo`. -/
theorem shiftedHyperbolaFinTwo_def :
    shiftedHyperbolaFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2 ≤ (x 0 + 1) * (x 1 + 1)} := rfl

/-- Coordinate membership criterion for `shiftedHyperbolaFinTwo`. -/
@[simp, grind =] theorem mem_shiftedHyperbolaFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shiftedHyperbolaFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2 ≤ (x 0 + 1) * (x 1 + 1) := Iff.rfl

/-- `shiftedHyperbolaFinTwo` is a `nonnegQuadrantFinTwo`-pseudo-cone. -/
theorem isCPseudoCone_shiftedHyperbolaFinTwo :
    IsCPseudoCone nonnegQuadrantFinTwo shiftedHyperbolaFinTwo := by
  let p : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  have hp : p ∈ shiftedHyperbolaFinTwo := by
    rw [mem_shiftedHyperbolaFinTwo]; simp only [vec2_zero, vec2_one, p]; norm_num
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hclosed : IsClosed shiftedHyperbolaFinTwo :=
    (isClosed_le (continuous_const (y := (0 : ℝ))) π₀.continuous).inter
      ((isClosed_le (continuous_const (y := (0 : ℝ))) π₁.continuous).inter
        (isClosed_le (continuous_const (y := (2 : ℝ)))
          ((π₀.continuous.add continuous_const).mul (π₁.continuous.add continuous_const))))
  have hconv : Convex ℝ shiftedHyperbolaFinTwo := by
    intro x hx y hy a b ha hb hab; rw [mem_shiftedHyperbolaFinTwo] at hx hy ⊢
    change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
      2 ≤ ((a * x 0 + b * y 0) + 1) * ((a * x 1 + b * y 1) + 1)
    have hx0' : 0 < x 0 + 1 := by linarith
    have hy0' : 0 < y 0 + 1 := by linarith
    have hcross_mul : ((x 0 + 1) * (y 0 + 1)) * 4 ≤
        ((x 0 + 1) * (y 0 + 1)) * ((x 0 + 1) * (y 1 + 1) + (y 0 + 1) * (x 1 + 1)) := by
      nlinarith [sq_nonneg ((x 0 + 1) - (y 0 + 1)),
        mul_le_mul_of_nonneg_left hy.2.2 (sq_nonneg (x 0 + 1)),
        mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg (y 0 + 1))]
    have hcross : 4 ≤ (x 0 + 1) * (y 1 + 1) + (y 0 + 1) * (x 1 + 1) :=
      le_of_mul_le_mul_left hcross_mul (mul_pos hx0' hy0')
    have heq0 : a * x 0 + b * y 0 + 1 = a * (x 0 + 1) + b * (y 0 + 1) := by
      calc a * x 0 + b * y 0 + 1 = a * x 0 + b * y 0 + (a + b) := by rw [hab]
        _ = a * (x 0 + 1) + b * (y 0 + 1) := by ring
    have heq1 : a * x 1 + b * y 1 + 1 = a * (x 1 + 1) + b * (y 1 + 1) := by
      calc a * x 1 + b * y 1 + 1 = a * x 1 + b * y 1 + (a + b) := by rw [hab]
        _ = a * (x 1 + 1) + b * (y 1 + 1) := by ring
    have hsq1 : (a + b) ^ 2 = 1 := by rw [hab]; ring
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by
      rw [heq0, heq1]
      nlinarith [mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg a),
        mul_le_mul_of_nonneg_left hy.2.2 (sq_nonneg b),
        mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)]⟩
  refine isCPseudoCone_iff.mpr ⟨isPseudoCone_iff.mpr ⟨⟨p, hp⟩, hclosed, hconv,
    fun h0 ↦ by have h2 := h0.2.2; change (2 : ℝ) ≤ (0 + 1) * (0 + 1) at h2; linarith,
    fun y hy r hr ↦ ?_⟩, ?_⟩
  · rw [mem_shiftedHyperbolaFinTwo] at hy ⊢
    have h0 : 0 ≤ r * y 0 := mul_nonneg (by linarith) hy.1
    have h1 : 0 ≤ r * y 1 := mul_nonneg (by linarith) hy.2.1
    have hmul : (y 0 + 1) * (y 1 + 1) ≤ (r * y 0 + 1) * (r * y 1 + 1) :=
      mul_le_mul (by nlinarith [hy.1]) (by nlinarith [hy.2.1]) (by linarith [hy.2.1])
        (by nlinarith [hy.1])
    exact ⟨h0, h1, hy.2.2.trans hmul⟩
  · ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone,
      mem_nonnegQuadrantFinTwo, mem_shiftedHyperbolaFinTwo]
    refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv x hx t ht ↦ ?_⟩
    · by_contra hneg; push Not at hneg
      have h0 := (hv p hp (-2 / v 0) (div_nonneg_of_nonpos (by norm_num) hneg.le)).1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, p] at h0
      rw [div_mul_cancel₀ _ hneg.ne] at h0; linarith
    · by_contra hneg; push Not at hneg
      have h1 := (hv p hp (-1 / v 1) (div_nonneg_of_nonpos (by norm_num) hneg.le)).2.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one, p] at h1
      rw [div_mul_cancel₀ _ hneg.ne] at h1; linarith
    · change 0 ≤ x 0 + t * v 0 ∧ 0 ≤ x 1 + t * v 1 ∧ 2 ≤ (x 0 + t * v 0 + 1) * (x 1 + t * v 1 + 1)
      have h0 : 0 ≤ x 0 + t * v 0 := add_nonneg hx.1 (mul_nonneg ht hv.1)
      have h1 : 0 ≤ x 1 + t * v 1 := add_nonneg hx.2.1 (mul_nonneg ht hv.2)
      have hmul : (x 0 + 1) * (x 1 + 1) ≤ (x 0 + t * v 0 + 1) * (x 1 + t * v 1 + 1) :=
        mul_le_mul (by nlinarith [hv.1]) (by nlinarith [hv.2]) (by linarith [hx.2.1])
          (by linarith [h0])
      exact ⟨h0, h1, hx.2.2.trans hmul⟩

/-- `shiftedHyperbolaFinTwo` is smooth inside `interior nonnegQuadrantFinTwo`. -/
theorem isSmoothInside_shiftedHyperbolaFinTwo :
    IsSmoothInside nonnegQuadrantFinTwo shiftedHyperbolaFinTwo :=
  (isSmooth_and_strictlyConvex_hyperbola_param (a := 1) (c := 2) zero_le_one (by norm_num)
    shiftedHyperbolaFinTwo_def).1

/-- `shiftedHyperbolaFinTwo` is strictly convex inside `interior nonnegQuadrantFinTwo`. -/
theorem isStrictlyConvexInside_shiftedHyperbolaFinTwo :
    IsStrictlyConvexInside nonnegQuadrantFinTwo shiftedHyperbolaFinTwo :=
  (isSmooth_and_strictlyConvex_hyperbola_param (a := 1) (c := 2) zero_le_one (by norm_num)
    shiftedHyperbolaFinTwo_def).2

private lemma mem_copolar_shiftedHyperbolaFinTwo_of_neg_one_le {t : ℝ} (ht : t ≤ -2) :
    vec2 (-1) t ∈ copolar shiftedHyperbolaFinTwo := by
  rw [mem_copolar]; intro y hy; rw [mem_shiftedHyperbolaFinTwo] at hy; rw [inner_fin_two]
  have hsq : 16 ≤ ((y 0 + 1) + 2 * (y 1 + 1)) ^ 2 := by
    nlinarith [sq_nonneg ((y 0 + 1) - 2 * (y 1 + 1)), hy.2.2]
  have hsum : 4 ≤ (y 0 + 1) + 2 * (y 1 + 1) := by nlinarith [hy.1, hy.2.1]
  have hbase : 1 ≤ y 0 + 2 * y 1 := by linarith
  simp only [vec2_zero, vec2_one]; nlinarith [hy.2.1]

/-- Although `shiftedHyperbolaFinTwo` is smooth and strictly convex inside
`interior nonnegQuadrantFinTwo`, its copolar set is **not** strictly convex inside
`interior (polarCone nonnegQuadrantFinTwo)`. -/
theorem not_isStrictlyConvexInside_copolar_shiftedHyperbolaFinTwo :
    ¬ IsStrictlyConvexInside (polarCone nonnegQuadrantFinTwo) (copolar shiftedHyperbolaFinTwo) := by
  intro hSc
  let u₃ : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-3)
  let u₂ : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-2)
  have hu₃_cop : u₃ ∈ copolar shiftedHyperbolaFinTwo :=
    mem_copolar_shiftedHyperbolaFinTwo_of_neg_one_le (by norm_num)
  have hu₂_cop : u₂ ∈ copolar shiftedHyperbolaFinTwo :=
    mem_copolar_shiftedHyperbolaFinTwo_of_neg_one_le (by norm_num)
  have hu₃_fr : u₃ ∈ frontier (copolar shiftedHyperbolaFinTwo) := by
    refine ⟨(isClosed_copolar shiftedHyperbolaFinTwo).closure_eq.symm ▸ hu₃_cop, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    let w : EuclideanSpace ℝ (Fin 2) := vec2 (-1 + δ / 2) (-3)
    have hw_mem : w ∈ copolar shiftedHyperbolaFinTwo := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(w - u₃) i‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [PiLp.sub_apply, vec2_zero, vec2_one, w, u₃, sub_self, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs,
          sq_abs]
        ring
      rw [hsum, Real.sqrt_sq (half_pos hδ).le]; exact half_lt_self hδ
    let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
    have hz₀ : z₀ ∈ shiftedHyperbolaFinTwo := by
      rw [mem_shiftedHyperbolaFinTwo]; simp only [vec2_zero, vec2_one, z₀]; norm_num
    have hle := mem_copolar.mp hw_mem z₀ hz₀
    rw [inner_fin_two] at hle
    simp only [vec2_zero, vec2_one, w, z₀] at hle; linarith
  have hu₃_in : u₃ ∈ innerFrontier (polarCone nonnegQuadrantFinTwo)
      (copolar shiftedHyperbolaFinTwo) :=
    ⟨hu₃_fr, mem_interior_polarCone_nonnegQuadrantFinTwo.mpr
      ⟨by simp only [vec2_zero, u₃]; norm_num, by simp only [vec2_one, u₃]; norm_num⟩⟩
  obtain ⟨v, hv_nor, hv_strict⟩ := hSc u₃ hu₃_in
  have hv1_zero : v.1 1 = 0 := by
    have hup := hv_nor.inner_sub_le (mem_copolar_shiftedHyperbolaFinTwo_of_neg_one_le (by norm_num :
      (-5 / 2 : ℝ) ≤ -2))
    have hum := hv_nor.inner_sub_le (mem_copolar_shiftedHyperbolaFinTwo_of_neg_one_le (by norm_num :
      (-7 / 2 : ℝ) ≤ -2))
    rw [inner_fin_two] at hup hum
    simp only [PiLp.sub_apply, vec2_zero, vec2_one, u₃, sub_self, zero_mul, zero_add] at hup hum
    linarith
  have heq : ⟪u₂, v.1⟫ = ⟪u₃, v.1⟫ := by
    rw [inner_fin_two, inner_fin_two, hv1_zero]
    simp only [vec2_zero, vec2_one, u₂, u₃, mul_zero, add_zero]
  have h_eq := hv_strict u₂ hu₂_cop heq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h_eq
  simp only [vec2_one, u₂, u₃] at h1; norm_num at h1

/-- The point `(-1, -3)` lies in
`innerFrontier (polarCone nonnegQuadrantFinTwo) (copolar shiftedHyperbolaFinTwo)` yet is not in the
image of `crucialDualMap shiftedHyperbolaFinTwo` on `innerFrontier nonnegQuadrantFinTwo
shiftedHyperbolaFinTwo`. -/
theorem notMem_range_crucialDualMap_shiftedHyperbolaFinTwo :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -3] ∉
      crucialDualMap shiftedHyperbolaFinTwo ''
        innerFrontier nonnegQuadrantFinTwo shiftedHyperbolaFinTwo := by
  rintro ⟨x, hx, heq⟩
  have hc := isCrucialPair_crucialDualMap interior_nonnegQuadrantFinTwo_nonempty
    isCPseudoCone_shiftedHyperbolaFinTwo hx
  rw [heq] at hc
  have hxK : x ∈ shiftedHyperbolaFinTwo :=
    isCPseudoCone_shiftedHyperbolaFinTwo.isClosed.closure_eq ▸ frontier_subset_closure hx.1
  obtain ⟨hx0, hx1⟩ := mem_interior_nonnegQuadrantFinTwo.mp hx.2
  have hsq : 16 ≤ ((x 0 + 1) + 2 * (x 1 + 1)) ^ 2 := by
    nlinarith [sq_nonneg ((x 0 + 1) - 2 * (x 1 + 1)), ((mem_shiftedHyperbolaFinTwo).mp hxK).2.2]
  have hsum : 4 ≤ (x 0 + 1) + 2 * (x 1 + 1) := by nlinarith
  have hinner := hc.2.1
  rw [inner_fin_two] at hinner
  change x 0 * (-1) + x 1 * (-3) = -1 at hinner
  linarith

/-- `-∇((1 / 2) * pseudoGauge shiftedHyperbolaFinTwo ^ 2)` fails to map
`interior nonnegQuadrantFinTwo` surjectively onto `interior (polarCone nonnegQuadrantFinTwo)`,
missing `(-1, -3)`. -/
theorem not_surjOn_neg_gradient_half_sq_shiftedHyperbolaFinTwo :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -3] ∉
      (fun y ↦ -gradient (fun z ↦ (1 / 2 : ℝ) * pseudoGauge shiftedHyperbolaFinTwo z ^ 2) y) ''
        interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨x, hx, heq⟩
  have hK := isCPseudoCone_shiftedHyperbolaFinTwo
  have hx_rad := interior_cone_subset_radialConeDomain hK hx
  obtain ⟨hr_pos, _, hy_fr⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone hx_rad
  set y : EuclideanSpace ℝ (Fin 2) := pseudoRadialFun shiftedHyperbolaFinTwo x • x
  have hy_in : y ∈ innerFrontier nonnegQuadrantFinTwo shiftedHyperbolaFinTwo :=
    ⟨hy_fr, smul_mem_interior_properCone hr_pos hx⟩
  have hcy := neg_gradient_half_sq_pseudoGauge_smul_pos salient_nonnegQuadrantFinTwo
    interior_nonnegQuadrantFinTwo_nonempty hK isSmoothInside_shiftedHyperbolaFinTwo hx hr_pos
  have hc := isCrucialPair_neg_gradient_half_sq_pseudoGauge salient_nonnegQuadrantFinTwo
    interior_nonnegQuadrantFinTwo_nonempty hK isSmoothInside_shiftedHyperbolaFinTwo hy_in
  dsimp only at heq
  rw [show y = pseudoRadialFun shiftedHyperbolaFinTwo x • x from rfl, hcy, heq] at hc
  set c : ℝ := pseudoRadialFun shiftedHyperbolaFinTwo x
  let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  have hz₀ : z₀ ∈ shiftedHyperbolaFinTwo := by
    rw [mem_shiftedHyperbolaFinTwo]; simp only [vec2_zero, vec2_one, z₀]; norm_num
  have hcop : c • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -3] ∈
      copolar shiftedHyperbolaFinTwo := (isCrucialPair_iff_mem_copolar hc.1).mp hc |>.1
  have hz₀_le := mem_copolar.mp hcop z₀ hz₀
  rw [real_inner_smul_left, inner_fin_two] at hz₀_le
  change c * ((-1 : ℝ) * 1 + (-3) * 0) ≤ -1 at hz₀_le
  have hc_ge : 1 ≤ c := by linarith
  have hyK : y ∈ shiftedHyperbolaFinTwo :=
    hK.isClosed.closure_eq ▸ frontier_subset_closure hy_in.1
  obtain ⟨hy0, hy1⟩ := mem_interior_nonnegQuadrantFinTwo.mp hy_in.2
  have hsq : 16 ≤ ((y 0 + 1) + 2 * (y 1 + 1)) ^ 2 := by
    nlinarith [sq_nonneg ((y 0 + 1) - 2 * (y 1 + 1)), ((mem_shiftedHyperbolaFinTwo).mp hyK).2.2]
  have hsum : 4 ≤ (y 0 + 1) + 2 * (y 1 + 1) := by nlinarith
  have hinner := hc.2.1
  rw [real_inner_smul_right, inner_fin_two] at hinner
  change c * (y 0 * (-1) + y 1 * (-3)) = -1 at hinner
  have hprod : c * (y 0 + 3 * y 1) = 1 := by linarith
  have hy_gt : 1 < y 0 + 3 * y 1 := by linarith
  nlinarith

/-- Even on the smooth, strictly convex `hyperbolaPseudoConeFinTwo`,
`-(1 / 2) * pseudoGauge K ^ 2` is not convex on `interior nonnegQuadrantFinTwo`. -/
theorem not_convexOn_neg_half_sq_pseudoGauge_hyperbola :
    ¬ ConvexOn ℝ (interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))))
      (fun x ↦ -(1 / 2 : ℝ) * pseudoGauge hyperbolaPseudoConeFinTwo x ^ 2) :=
  not_convexOn_neg_half_sq_pseudoGauge interior_nonnegQuadrantFinTwo_nonempty
    isCPseudoCone_hyperbolaPseudoConeFinTwo

/-- On `hyperbolaPseudoConeFinTwo` at `x = (1, 2) ∈ interior nonnegQuadrantFinTwo`, summing
`gaugeHessianMatrix b K x 0 j` against the unindexed factor `⟪x, b 0⟫` (rather than `⟪x, b j⟫`)
yields `1 / 2 ≠ 1 = (1 / 2) * fderiv (pseudoGauge K ^ 2) x (b 0)`. -/
theorem hessian_sum_xi_ne_fderiv_hyperbolaPseudoConeFinTwo :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
    ∑ j : Fin 2, gaugeHessianMatrix b hyperbolaPseudoConeFinTwo x 0 j * ⟪x, b 0⟫ ≠
      (1 / 2 : ℝ) * fderiv ℝ (fun y ↦ pseudoGauge hyperbolaPseudoConeFinTwo y ^ 2) x (b 0) := by
  intro b x
  have hx_int : x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_interior_nonnegQuadrantFinTwo.mpr ⟨by change (0 : ℝ) < 1; norm_num,
      by change (0 : ℝ) < 2; norm_num⟩
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hd1_fn : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun y ↦ π₀ y * π₁ y) z = π₁ z • π₀ + π₀ z • π₁ := fun z ↦ by
    refine HasFDerivAt.fderiv ?_
    convert π₀.hasFDerivAt.mul π₁.hasFDerivAt using 1
    ext w; simp [smul_eq_mul]; ring
  have hd1_ev : fderiv ℝ (fun y ↦ pseudoGauge hyperbolaPseudoConeFinTwo y ^ 2) =ᶠ[𝓝 x]
      fun z ↦ π₁ z • π₀ + π₀ z • π₁ := by
    filter_upwards [isOpen_interior.mem_nhds hx_int] with z hz
    have hsq_z : (fun y ↦ pseudoGauge hyperbolaPseudoConeFinTwo y ^ 2) =ᶠ[𝓝 z]
        fun y ↦ π₀ y * π₁ y := by
      filter_upwards [isOpen_interior.mem_nhds hz] with y hy
      obtain ⟨hy0, hy1⟩ := mem_interior_nonnegQuadrantFinTwo.mp hy
      rw [pseudoGauge_eq_neg_pseudoSupportFun_copolar salient_nonnegQuadrantFinTwo
        isCPseudoCone_hyperbolaPseudoConeFinTwo hy,
        pseudoSupportFun_copolar_hyperbolaPseudoConeFinTwo (interior_subset hy), neg_neg,
        Real.sq_sqrt (mul_pos hy0 hy1).le]
      rfl
    exact hsq_z.fderiv_eq.trans (hd1_fn z)
  have hd2 : fderiv ℝ (fderiv ℝ (fun y ↦ pseudoGauge hyperbolaPseudoConeFinTwo y ^ 2)) x =
      π₁.smulRight π₀ + π₀.smulRight π₁ :=
    hd1_ev.fderiv_eq.trans ((π₁.hasFDerivAt.smul_const π₀).add
      (π₀.hasFDerivAt.smul_const π₁)).fderiv
  have hb0 : b 0 = vec2 1 0 := by ext i; fin_cases i <;> simp [b, vec2]
  have hb1 : b 1 = vec2 0 1 := by ext i; fin_cases i <;> simp [b, vec2]
  have hx_b0 : ⟪x, b 0⟫ = 1 := by rw [hb0, inner_fin_two]; change 1 * 1 + 2 * 0 = (1 : ℝ); norm_num
  have hproj (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace.proj i v = v i := rfl
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 2 := rfl
  rw [Fin.sum_univ_two, gaugeHessianMatrix_apply, gaugeHessianMatrix_apply, hd2,
    hd1_ev.self_of_nhds, hx_b0, hb0, hb1]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    π₀, π₁, hproj, vec2_zero, vec2_one, hx0, hx1]
  norm_num

end PlanarGaugeWitnesses

end Papers.arxiv_2407_17320
