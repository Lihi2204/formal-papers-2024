module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2403_10678.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tube lower bound for AD-regular $N$-sets

This module formalizes Section 5 (`Proposition \ref{ADregcounter}` and the preceding AD-regularity
remark) of *On the $N$-set occupancy problem* (Demeter–Zhang, arXiv:2403.10678), using standard
Lean axioms:

* `HasRadiusCoveringBound`: the scale-by-scale $r$-neighborhood covering condition
  `Metric.externalCoveringNumber r.toNNReal (Metric.thickening r (⋃ q ∈ S', gridSquareIdx N q)) ≤
  ENNReal.ofReal (C₀ / r)` for all `r ∈ [1 / N, 1]`.
* `IsADRegular` and `hasRadiusCoveringBound_of_adRegular`: Ahlfors–David regularity at scales
  `r ∈ [1 / N, 1]` implies `HasRadiusCoveringBound` with an explicit constant `max 160 (160 / c₁)`.
* `adRegular_exists_tube_inter_ge_log`: Proposition `\ref{ADregcounter}`, proving that every
  $N$-set `S'` satisfying `HasRadiusCoveringBound N S' C₀` meets some tube `T ∈ tubeFamily N` in
  at least `c * Real.log N` squares for sufficiently large `N`.
* `isADRegular_exists_tube_inter_ge_log`: direct corollary for AD-regular $N$-sets.
-/

public section

namespace Papers.arxiv_2403_10678

/-! ### Covering and AD-regularity hypotheses -/

/-- The scale-by-scale ball-covering hypothesis: for every radius `r ∈ [1 / N, 1]`, the
`r`-thickening of the union of squares in `S'` has external `r`-covering number at most `C₀ / r`.
-/
def HasRadiusCoveringBound (N : ℕ) (S' : Finset (Fin (N ^ 2))) (C₀ : ℝ) : Prop :=
  ∀ r : ℝ, 1 / (N : ℝ) ≤ r → r ≤ 1 →
    Metric.externalCoveringNumber r.toNNReal
      (Metric.thickening r (⋃ q ∈ S', gridSquareIdx N q)) ≤ ENNReal.ofReal (C₀ / r)

/-- Definitional characterization of `HasRadiusCoveringBound`. -/
theorem hasRadiusCoveringBound_def (N : ℕ) (S' : Finset (Fin (N ^ 2))) (C₀ : ℝ) :
    HasRadiusCoveringBound N S' C₀ ↔
      ∀ r : ℝ, 1 / (N : ℝ) ≤ r → r ≤ 1 →
        Metric.externalCoveringNumber r.toNNReal
          (Metric.thickening r (⋃ q ∈ S', gridSquareIdx N q)) ≤ ENNReal.ofReal (C₀ / r) :=
  Iff.rfl

/-- Monotonicity of `HasRadiusCoveringBound` in the covering constant `C₀`. -/
theorem HasRadiusCoveringBound.mono {N : ℕ} {S' : Finset (Fin (N ^ 2))} {C₀ C₁ : ℝ}
    (h : HasRadiusCoveringBound N S' C₀) (hC : C₀ ≤ C₁) :
    HasRadiusCoveringBound N S' C₁ := by
  intro r hr1 hr2
  have hrpos : 0 ≤ r := le_trans (div_nonneg zero_le_one (Nat.cast_nonneg N)) hr1
  exact (h r hr1 hr2).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC hrpos))

/-- Ahlfors–David lower regularity at grid scales `r ∈ [1 / N, 1]`: for every `q ∈ S'`, at least
`c₁ * r * N` squares of `S'` intersect the `r`-thickening of `gridSquareIdx N q`. -/
def IsADRegular (N : ℕ) (S' : Finset (Fin (N ^ 2))) (c₁ : ℝ) : Prop :=
  ∀ q ∈ S', ∀ r : ℝ, 1 / (N : ℝ) ≤ r → r ≤ 1 →
    c₁ * r * (N : ℝ) ≤
      ((@Finset.filter _
        (fun p ↦ (gridSquareIdx N p ∩ Metric.thickening r (gridSquareIdx N q)).Nonempty)
        (Classical.decPred _) S').card : ℝ)

/-- Definitional characterization of `IsADRegular`. -/
theorem isADRegular_def (N : ℕ) (S' : Finset (Fin (N ^ 2))) (c₁ : ℝ) :
    IsADRegular N S' c₁ ↔
      ∀ q ∈ S', ∀ r : ℝ, 1 / (N : ℝ) ≤ r → r ≤ 1 →
        c₁ * r * (N : ℝ) ≤
          ((@Finset.filter _
            (fun p ↦ (gridSquareIdx N p ∩ Metric.thickening r (gridSquareIdx N q)).Nonempty)
            (Classical.decPred _) S').card : ℝ) :=
  Iff.rfl

/-! ### Grid square geometry helpers -/

private noncomputable def idxCenter (N : ℕ) (q : Fin (N ^ 2)) : EuclideanSpace ℝ (Fin 2) :=
  gridSquareCenter N (gridEquiv N q)

private lemma idxCenter_mem_gridSquareIdx (N : ℕ) (q : Fin (N ^ 2)) :
    idxCenter N q ∈ gridSquareIdx N q := by
  rw [gridSquareIdx_apply]
  exact gridSquareCenter_mem_gridSquare N (gridEquiv N q)

private lemma idxCenter_mem_unit (N : ℕ) (q : Fin (N ^ 2)) :
    0 ≤ idxCenter N q 0 ∧ idxCenter N q 0 ≤ 1 ∧
      0 ≤ idxCenter N q 1 ∧ idxCenter N q 1 ≤ 1 :=
  mem_unit_of_mem_gridSquare (gridSquareCenter_mem_gridSquare N (gridEquiv N q))

private lemma gridSquare_pos_N {N : ℕ} (q : Fin (N ^ 2)) : (0 : ℝ) < N :=
  Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (gridEquiv N q).1.isLt)

private lemma abs_sub_idxCenter_le {N : ℕ} {q : Fin (N ^ 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridSquareIdx N q) :
    |x 0 - idxCenter N q 0| ≤ 1 / (2 * (N : ℝ)) ∧
      |x 1 - idxCenter N q 1| ≤ 1 / (2 * (N : ℝ)) := by
  rw [gridSquareIdx_apply, mem_gridSquare] at hx
  have hNpos : (0 : ℝ) < N := gridSquare_pos_N q
  have hc0 : idxCenter N q 0 = (((gridEquiv N q).1 : ℝ) + 1 / 2) / N :=
    gridSquareCenter_apply_zero N (gridEquiv N q)
  have hc1 : idxCenter N q 1 = (((gridEquiv N q).2 : ℝ) + 1 / 2) / N :=
    gridSquareCenter_apply_one N (gridEquiv N q)
  constructor <;> rw [abs_sub_le_iff]
  · rw [hc0]
    have h1 : (((gridEquiv N q).1 : ℝ) + 1 / 2) / N - ((gridEquiv N q).1 : ℝ) / N =
        1 / (2 * (N : ℝ)) := by field_simp; ring
    have h2 : (((gridEquiv N q).1 : ℝ) + 1) / N - (((gridEquiv N q).1 : ℝ) + 1 / 2) / N =
        1 / (2 * (N : ℝ)) := by field_simp; ring
    exact ⟨by linarith [hx.2.1], by linarith [hx.1]⟩
  · rw [hc1]
    have h1 : (((gridEquiv N q).2 : ℝ) + 1 / 2) / N - ((gridEquiv N q).2 : ℝ) / N =
        1 / (2 * (N : ℝ)) := by field_simp; ring
    have h2 : (((gridEquiv N q).2 : ℝ) + 1) / N - (((gridEquiv N q).2 : ℝ) + 1 / 2) / N =
        1 / (2 * (N : ℝ)) := by field_simp; ring
    exact ⟨by linarith [hx.2.2.2], by linarith [hx.2.2.1]⟩

private lemma dist_idxCenter_le_of_mem {N : ℕ} {q : Fin (N ^ 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridSquareIdx N q) :
    dist x (idxCenter N q) ≤ 3 / (4 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := gridSquare_pos_N q
  obtain ⟨h0, h1⟩ := abs_sub_idxCenter_le hx
  have hsq : dist x (idxCenter N q) ^ 2 ≤ (3 / (4 * (N : ℝ))) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    have hs0 : dist (x 0) (idxCenter N q 0) ^ 2 ≤ (1 / (2 * (N : ℝ))) ^ 2 := by
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : dist (x 1) (idxCenter N q 1) ^ 2 ≤ (1 / (2 * (N : ℝ))) ^ 2 := by
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hnum : (1 / (2 * (N : ℝ))) ^ 2 + (1 / (2 * (N : ℝ))) ^ 2 ≤ (3 / (4 * (N : ℝ))) ^ 2 := by
      have hpos_inv : 0 ≤ 1 / ((N : ℝ) ^ 2) := by positivity
      calc (1 / (2 * (N : ℝ))) ^ 2 + (1 / (2 * (N : ℝ))) ^ 2
          = (1 / 2 : ℝ) * (1 / (N : ℝ) ^ 2) := by ring
        _ ≤ (9 / 16 : ℝ) * (1 / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos_inv
        _ = (3 / (4 * (N : ℝ))) ^ 2 := by ring
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma abs_coord_le_dist (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  have hsq : |x i - y i| ^ 2 ≤ dist x y ^ 2 := by
    rw [sq_abs, EuclideanSpace.dist_sq_eq]
    have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (x j) (y j))) (Finset.mem_univ i)
    simpa [Real.dist_eq] using hle
  exact le_of_sq_le_sq hsq dist_nonneg

private lemma idxCenter_dist_pos {N : ℕ} {q₁ q₂ : Fin (N ^ 2)} (hne : q₁ ≠ q₂) :
    0 < dist (idxCenter N q₁) (idxCenter N q₂) := by
  rw [dist_pos]
  intro heq
  exact hne ((gridEquiv N).injective (gridSquareCenter_injective N heq))

private lemma abs_nat_sub_ge_one {a b : ℕ} (hne : a ≠ b) : 1 ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma abs_idxCenter_sub_ge_inv {N : ℕ} {q₁ q₂ : Fin (N ^ 2)} :
    ((gridEquiv N q₁).1 ≠ (gridEquiv N q₂).1 →
      1 / (N : ℝ) ≤ |idxCenter N q₁ 0 - idxCenter N q₂ 0|) ∧
    ((gridEquiv N q₁).2 ≠ (gridEquiv N q₂).2 →
      1 / (N : ℝ) ≤ |idxCenter N q₁ 1 - idxCenter N q₂ 1|) := by
  have hNpos : (0 : ℝ) < N := gridSquare_pos_N q₁
  constructor
  · intro hne
    have hd : idxCenter N q₁ 0 - idxCenter N q₂ 0 =
        (((gridEquiv N q₁).1.1 : ℝ) - ((gridEquiv N q₂).1.1 : ℝ)) / N := by
      dsimp only [idxCenter]
      rw [gridSquareCenter_apply_zero, gridSquareCenter_apply_zero]
      ring
    rw [hd, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_nat_sub_ge_one (fun h ↦ hne (Fin.ext h))) hNpos.le
  · intro hne
    have hd : idxCenter N q₁ 1 - idxCenter N q₂ 1 =
        (((gridEquiv N q₁).2.1 : ℝ) - ((gridEquiv N q₂).2.1 : ℝ)) / N := by
      dsimp only [idxCenter]
      rw [gridSquareCenter_apply_one, gridSquareCenter_apply_one]
      ring
    rw [hd, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_nat_sub_ge_one (fun h ↦ hne (Fin.ext h))) hNpos.le

/-! ### Sixteen-ball box covering and AD-regularity implication -/

private noncomputable def sixteenBallCenters (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))).image fun ij ↦
    WithLp.toLp 2 ![c 0 + ((ij.1 : ℝ) - 3 / 2) * r, c 1 + ((ij.2 : ℝ) - 3 / 2) * r]

private lemma card_sixteenBallCenters_le (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (sixteenBallCenters c r).card ≤ 16 :=
  Finset.card_image_le.trans (by simp)

private lemma one_dim_four_grid {u r : ℝ} (hu : |u| ≤ 2 * r) :
    ∃ i : Fin 4, |u - ((i : ℝ) - 3 / 2) * r| ≤ r / 2 := by
  rw [abs_le] at hu
  by_cases h0 : u ≤ -r
  · refine ⟨0, ?_⟩
    norm_num [Fin.coe_ofNat_eq_mod]
    rw [abs_le]
    constructor <;> linarith
  · by_cases h1 : u ≤ 0
    · refine ⟨1, ?_⟩
      norm_num [Fin.coe_ofNat_eq_mod]
      rw [abs_le]
      constructor <;> linarith
    · by_cases h2 : u ≤ r
      · refine ⟨2, ?_⟩
        norm_num [Fin.coe_ofNat_eq_mod]
        rw [abs_le]
        constructor <;> linarith
      · refine ⟨3, ?_⟩
        norm_num [Fin.coe_ofNat_eq_mod]
        rw [abs_le]
        constructor <;> linarith

private lemma exists_mem_sixteenBallCenters_dist_le {c x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (h0 : |x 0 - c 0| ≤ 2 * r) (h1 : |x 1 - c 1| ≤ 2 * r) :
    ∃ y ∈ sixteenBallCenters c r, dist x y ≤ r := by
  obtain ⟨i, hi⟩ := one_dim_four_grid h0
  obtain ⟨j, hj⟩ := one_dim_four_grid h1
  let y : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![c 0 + ((i : ℝ) - 3 / 2) * r, c 1 + ((j : ℝ) - 3 / 2) * r]
  refine ⟨y, Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i,
    Finset.mem_univ j⟩, rfl⟩, ?_⟩
  have hsq : dist x y ^ 2 ≤ r ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    have hd0 : dist (x 0) (y 0) ^ 2 ≤ (r / 2) ^ 2 := by
      have hy0 : y 0 = c 0 + ((i : ℝ) - 3 / 2) * r := rfl
      rw [Real.dist_eq, hy0, show x 0 - (c 0 + ((i : ℝ) - 3 / 2) * r) =
        (x 0 - c 0) - ((i : ℝ) - 3 / 2) * r by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hd1 : dist (x 1) (y 1) ^ 2 ≤ (r / 2) ^ 2 := by
      have hy1 : y 1 = c 1 + ((j : ℝ) - 3 / 2) * r := rfl
      rw [Real.dist_eq, hy1, show x 1 - (c 1 + ((j : ℝ) - 3 / 2) * r) =
        (x 1 - c 1) - ((j : ℝ) - 3 / 2) * r by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hj 2
    nlinarith [sq_nonneg r]
  exact le_of_sq_le_sq hsq hr

private lemma externalCoveringNumber_le_ofReal_of_cover {A : Set (EuclideanSpace ℝ (Fin 2))}
    {r M : ℝ} (hr : 0 ≤ r) (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hB_cov : ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ r) (hB_card : (B.card : ℝ) ≤ M) :
    (Metric.externalCoveringNumber r.toNNReal A : ENNReal) ≤ ENNReal.ofReal M := by
  have hcov : Metric.IsCover r.toNNReal A (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    obtain ⟨y, hyB, hxy⟩ := hB_cov x hx
    refine Set.mem_iUnion₂.mpr ⟨y, hyB, ?_⟩
    simpa [Metric.mem_closedBall, Real.coe_toNNReal r hr] using hxy
  have hle : Metric.externalCoveringNumber r.toNNReal A ≤ (B.card : ℕ∞) :=
    hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard B)
  have henn : (Metric.externalCoveringNumber r.toNNReal A : ENNReal) ≤ (B.card : ENNReal) :=
    ENat.toENNReal_le_natCast.mpr hle
  refine henn.trans ?_
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · simp [h0]
  · exact (ENNReal.natCast_le_ofReal hpos.ne').mpr hB_card

/-- If `S'` is AD-regular with constant `c₁ > 0` and `S'.card ≤ N`, then `S'` satisfies
`HasRadiusCoveringBound N S' (max 160 (160 / c₁))`. -/
theorem hasRadiusCoveringBound_of_adRegular {N : ℕ} {S' : Finset (Fin (N ^ 2))}
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hS'_card : S'.card ≤ N) (hreg : IsADRegular N S' c₁) :
    HasRadiusCoveringBound N S' (max 160 (160 / c₁)) := by
  classical
  rw [hasRadiusCoveringBound_def]
  intro r hr_lb hr_ub
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hS'_empty : S' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS'_card)
    simp [hS'_empty]
  have hNpos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lb
  let A := Metric.thickening r (⋃ q ∈ S', gridSquareIdx N q)
  by_cases hsmall : r < 10 / (N : ℝ)
  · let B := S'.biUnion fun q ↦ sixteenBallCenters (idxCenter N q) r
    have hB_cov : ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ r := by
      intro x hxA
      rw [Metric.mem_thickening_iff] at hxA
      obtain ⟨z, hzU, hxz⟩ := hxA
      obtain ⟨q, hqS', hzq⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hzU
      have hzc : dist z (idxCenter N q) ≤ 3 / (4 * (N : ℝ)) := dist_idxCenter_le_of_mem hzq
      have h34 : 3 / (4 * (N : ℝ)) ≤ 3 / 4 * r := by
        calc 3 / (4 * (N : ℝ)) = 3 / 4 * (1 / (N : ℝ)) := by ring
          _ ≤ 3 / 4 * r := mul_le_mul_of_nonneg_left hr_lb (by norm_num)
      have hxc : dist x (idxCenter N q) ≤ 2 * r := by
        calc dist x (idxCenter N q) ≤ dist x z + dist z (idxCenter N q) := dist_triangle _ _ _
          _ ≤ r + 3 / (4 * (N : ℝ)) := by linarith
          _ ≤ r + 3 / 4 * r := by linarith
          _ ≤ 2 * r := by linarith
      obtain ⟨y, hyG, hxy⟩ := exists_mem_sixteenBallCenters_dist_le hr_pos.le
        ((abs_coord_le_dist x (idxCenter N q) 0).trans hxc)
        ((abs_coord_le_dist x (idxCenter N q) 1).trans hxc)
      exact ⟨y, Finset.mem_biUnion.mpr ⟨q, hqS', hyG⟩, hxy⟩
    have hB_card : (B.card : ℝ) ≤ max 160 (160 / c₁) / r := by
      have hcard_le : B.card ≤ ∑ _q ∈ S', 16 :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ card_sixteenBallCenters_le _ _)
      have hcard_nat : B.card ≤ 16 * N := by
        have h1 : B.card ≤ S'.card * 16 := by simpa [Finset.sum_const] using hcard_le
        exact h1.trans (Nat.mul_le_mul_right 16 hS'_card) |>.trans_eq (Nat.mul_comm _ _)
      have hN_le : (N : ℝ) ≤ 10 / r := by
        rw [le_div_iff₀ hr_pos]
        linarith [(lt_div_iff₀ hNpos_r).mp hsmall]
      calc (B.card : ℝ) ≤ 16 * (N : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ 16 * (10 / r) := mul_le_mul_of_nonneg_left hN_le (by norm_num)
        _ = 160 / r := by ring
        _ ≤ max 160 (160 / c₁) / r :=
            div_le_div_of_nonneg_right (le_max_left _ _) hr_pos.le
    exact externalCoveringNumber_le_ofReal_of_cover hr_pos.le B hB_cov hB_card
  · have hlarge : 10 / (N : ℝ) ≤ r := le_of_not_gt hsmall
    let F := S'.powerset.filter fun P ↦
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → r / 2 ≤ dist (idxCenter N p₁) (idxCenter N p₂)
    have hF_ne : F.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image F Finset.card hF_ne
    obtain ⟨hP_sub, hP_sep⟩ := Finset.mem_filter.mp hP_mem
    rw [Finset.mem_powerset] at hP_sub
    have hP_net : ∀ q ∈ S', ∃ p ∈ P, dist (idxCenter N q) (idxCenter N p) < r / 2 := by
      intro q hqS'
      by_contra! hfar
      have hq_not : q ∉ P := fun hqP ↦ by
        have := hfar q hqP
        rw [dist_self] at this
        linarith
      have hP'_mem : insert q P ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
          ⟨hqS', hP_sub⟩), ?_⟩
        intro p₁ hp₁ p₂ hp₂ hpne
        rcases Finset.mem_insert.mp hp₁ with rfl | hp₁P <;>
          rcases Finset.mem_insert.mp hp₂ with rfl | hp₂P
        · exact absurd rfl hpne
        · simpa [dist_comm] using hfar p₂ hp₂P
        · simpa [dist_comm] using hfar p₁ hp₁P
        · exact hP_sep p₁ hp₁P p₂ hp₂P hpne
      have hlt : P.card < (insert q P).card := by
        rw [Finset.card_insert_of_notMem hq_not]
        exact Nat.lt_succ_self _
      exact (lt_of_lt_of_le hlt (hP_max (insert q P) hP'_mem)).false
    let U : Fin (N ^ 2) → Finset (Fin (N ^ 2)) := fun p ↦
      @Finset.filter _
        (fun q ↦ (gridSquareIdx N q ∩ Metric.thickening (r / 10) (gridSquareIdx N p)).Nonempty)
        (Classical.decPred _) S'
    have hU_disj : Set.PairwiseDisjoint (P : Set (Fin (N ^ 2))) U := by
      intro p₁ hp₁ p₂ hp₂ hpne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      obtain ⟨_, ⟨x₁, hx₁q, hx₁t⟩⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨_, ⟨x₂, hx₂q, hx₂t⟩⟩ := Finset.mem_filter.mp hq₂
      rw [Metric.mem_thickening_iff] at hx₁t hx₂t
      obtain ⟨y₁, hy₁p, hxy₁⟩ := hx₁t
      obtain ⟨y₂, hy₂p, hxy₂⟩ := hx₂t
      have hd1 := dist_idxCenter_le_of_mem hy₁p
      have hd2 := dist_idxCenter_le_of_mem hx₁q
      have hd3 := dist_idxCenter_le_of_mem hx₂q
      have hd4 := dist_idxCenter_le_of_mem hy₂p
      have hxp1 : dist (idxCenter N p₁) x₁ < 3 / (4 * (N : ℝ)) + r / 10 := by
        rw [dist_comm y₁ (idxCenter N p₁)] at hd1
        rw [dist_comm x₁ y₁] at hxy₁
        exact (dist_triangle (idxCenter N p₁) y₁ x₁).trans_lt (add_lt_add_of_le_of_lt hd1 hxy₁)
      have hxp2 : dist x₂ (idxCenter N p₂) < r / 10 + 3 / (4 * (N : ℝ)) :=
        (dist_triangle x₂ y₂ (idxCenter N p₂)).trans_lt (add_lt_add_of_lt_of_le hxy₂ hd4)
      have hqx : dist x₁ x₂ ≤ 3 / (4 * (N : ℝ)) + 3 / (4 * (N : ℝ)) := by
        rw [dist_comm x₂ (idxCenter N q)] at hd3
        exact (dist_triangle x₁ (idxCenter N q) x₂).trans (add_le_add hd2 hd3)
      have htri : dist (idxCenter N p₁) (idxCenter N p₂) < r / 5 + 3 / (N : ℝ) := by
        have hsum : dist (idxCenter N p₁) (idxCenter N p₂) ≤
            dist (idxCenter N p₁) x₁ + dist x₁ x₂ + dist x₂ (idxCenter N p₂) :=
          (dist_triangle _ x₂ _).trans (add_le_add (dist_triangle _ x₁ _) le_rfl)
        have hsum_34 : 3 / (4 * (N : ℝ)) + (3 / (4 * (N : ℝ)) + 3 / (4 * (N : ℝ))) +
            3 / (4 * (N : ℝ)) = 3 / (N : ℝ) := by ring
        linarith
      have h3N : 3 / (N : ℝ) ≤ 3 / 10 * r := by
        calc 3 / (N : ℝ) = 3 / 10 * (10 / (N : ℝ)) := by ring
          _ ≤ 3 / 10 * r := mul_le_mul_of_nonneg_left hlarge (by norm_num)
      have hsep := hP_sep p₁ hp₁ p₂ hp₂ hpne
      linarith
    have hP_card_le : (P.card : ℝ) ≤ 10 / (c₁ * r) := by
      have hU_lb : ∀ p ∈ P, c₁ * (r / 10) * (N : ℝ) ≤ ((U p).card : ℝ) := fun p hpP ↦ by
        have hr10_lb : 1 / (N : ℝ) ≤ r / 10 := by
          rw [show 1 / (N : ℝ) = (10 / (N : ℝ)) / 10 by ring]
          exact div_le_div_of_nonneg_right hlarge (by norm_num)
        have hr10_ub : r / 10 ≤ 1 := by linarith
        simpa [U] using hreg p (hP_sub hpP) (r / 10) hr10_lb hr10_ub
      have hsub_S' : P.biUnion U ⊆ S' := by
        intro q hq
        obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
        exact (Finset.mem_filter.mp hqp).1
      have hsum_U : ∑ p ∈ P, ((U p).card : ℝ) ≤ (S'.card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion hU_disj).symm ▸ Finset.card_le_card hsub_S'
      have hsum_lb : (P.card : ℝ) * (c₁ * (r / 10) * (N : ℝ)) ≤ (N : ℝ) := by
        calc (P.card : ℝ) * (c₁ * (r / 10) * (N : ℝ))
            = ∑ _p ∈ P, (c₁ * (r / 10) * (N : ℝ)) := by simp [Finset.sum_const]
          _ ≤ ∑ p ∈ P, ((U p).card : ℝ) := Finset.sum_le_sum fun p hp ↦ hU_lb p hp
          _ ≤ (S'.card : ℝ) := hsum_U
          _ ≤ (N : ℝ) := by exact_mod_cast hS'_card
      rw [le_div_iff₀ (mul_pos hc₁ hr_pos)]
      have hN_mul : (P.card : ℝ) * (c₁ * r) * (N : ℝ) ≤ 10 * (N : ℝ) := by linarith
      exact le_of_mul_le_mul_right hN_mul hNpos_r
    let B := P.biUnion fun p ↦ sixteenBallCenters (idxCenter N p) r
    have hB_cov : ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ r := by
      intro x hxA
      rw [Metric.mem_thickening_iff] at hxA
      obtain ⟨z, hzU, hxz⟩ := hxA
      obtain ⟨q, hqS', hzq⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hzU
      obtain ⟨p, hpP, hqp⟩ := hP_net q hqS'
      have hzc : dist z (idxCenter N q) ≤ 3 / (4 * (N : ℝ)) := dist_idxCenter_le_of_mem hzq
      have hxp : dist x (idxCenter N p) ≤ 2 * r := by
        have h1N : 1 / (N : ℝ) ≤ r / 10 := by
          rw [show 1 / (N : ℝ) = (10 / (N : ℝ)) / 10 by ring]
          exact div_le_div_of_nonneg_right hlarge (by norm_num)
        have h34 : 3 / (4 * (N : ℝ)) ≤ 3 / 4 * (r / 10) := by
          rw [show 3 / (4 * (N : ℝ)) = 3 / 4 * (1 / (N : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left h1N (by norm_num)
        calc dist x (idxCenter N p)
            ≤ dist x z + dist z (idxCenter N p) := dist_triangle _ _ _
          _ ≤ dist x z + (dist z (idxCenter N q) + dist (idxCenter N q) (idxCenter N p)) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ ≤ r + (3 / (4 * (N : ℝ)) + r / 2) := by linarith
          _ ≤ r + (3 / 4 * (r / 10) + r / 2) := by linarith
          _ ≤ 2 * r := by linarith
      obtain ⟨y, hyG, hxy⟩ := exists_mem_sixteenBallCenters_dist_le hr_pos.le
        ((abs_coord_le_dist x (idxCenter N p) 0).trans hxp)
        ((abs_coord_le_dist x (idxCenter N p) 1).trans hxp)
      exact ⟨y, Finset.mem_biUnion.mpr ⟨p, hpP, hyG⟩, hxy⟩
    have hB_card : (B.card : ℝ) ≤ max 160 (160 / c₁) / r := by
      have hcard_le : B.card ≤ ∑ _p ∈ P, 16 :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ card_sixteenBallCenters_le _ _)
      have hcard_r : (B.card : ℝ) ≤ 16 * (P.card : ℝ) := by
        have h1 : B.card ≤ P.card * 16 := by simpa [Finset.sum_const] using hcard_le
        exact_mod_cast h1.trans_eq (Nat.mul_comm _ _)
      calc (B.card : ℝ) ≤ 16 * (P.card : ℝ) := hcard_r
        _ ≤ 16 * (10 / (c₁ * r)) := mul_le_mul_of_nonneg_left hP_card_le (by norm_num)
        _ = (160 / c₁) / r := by ring
        _ ≤ max 160 (160 / c₁) / r :=
            div_le_div_of_nonneg_right (le_max_right _ _) hr_pos.le
    exact externalCoveringNumber_le_ofReal_of_cover hr_pos.le B hB_cov hB_card

/-! ### Step 1: Covering balls to close center pairs via Cauchy–Schwarz -/

private lemma exists_finset_cover_of_hasRadiusCoveringBound {N : ℕ}
    {S' : Finset (Fin (N ^ 2))} {C₀ r : ℝ} (hC₀ : 0 < C₀)
    (hcov : HasRadiusCoveringBound N S' C₀) (hr1 : 1 / (N : ℝ) ≤ r) (hr2 : r ≤ 1) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)),
      (B.card : ℝ) ≤ C₀ / r ∧
      ∀ x ∈ Metric.thickening r (⋃ q ∈ S', gridSquareIdx N q), ∃ y ∈ B, dist x y ≤ r := by
  classical
  let A := Metric.thickening r (⋃ q ∈ S', gridSquareIdx N q)
  have hr_nonneg : 0 ≤ r := le_trans (div_nonneg zero_le_one (Nat.cast_nonneg N)) hr1
  have hbound : (Metric.externalCoveringNumber r.toNNReal A : ENNReal) ≤
      ENNReal.ofReal (C₀ / r) := hcov r hr1 hr2
  have hlt_top : Metric.externalCoveringNumber r.toNNReal A < ⊤ :=
    ENat.toENNReal_lt_top.mp (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)
  let m := (Metric.externalCoveringNumber r.toNNReal A).toNat
  have hm_eq : (m : ℕ∞) = Metric.externalCoveringNumber r.toNNReal A :=
    ENat.natCast_toNat_eq_self.mpr hlt_top.ne
  have hm_real : (m : ℝ) ≤ C₀ / r := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact div_nonneg hC₀.le hr_nonneg
    · rw [← hm_eq] at hbound
      exact (ENNReal.natCast_le_ofReal hpos.ne').mp (by simpa using hbound)
  have hex_cov : ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Metric.IsCover r.toNNReal A C ∧ C.encard < ((m + 1 : ℕ) : ℕ∞) := by
    by_contra! hnone
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ Metric.externalCoveringNumber r.toNNReal A := by
      simp only [Metric.externalCoveringNumber, le_iInf_iff]
      exact fun C hC ↦ hnone C hC
    rw [← hm_eq, ENat.natCast_le_natCast] at hle
    omega
  obtain ⟨C, hC_cov, hC_lt⟩ := hex_cov
  have hC_le : C.encard ≤ (m : ℕ∞) := by
    have hne := (lt_of_lt_of_le hC_lt (ENat.natCast_lt_top _).le).ne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hk, ENat.natCast_lt_natCast] at hC_lt
    rw [← hk, ENat.natCast_le_natCast]
    omega
  have hC_fin : C.Finite := Set.encard_lt_top_iff.mp (lt_of_le_of_lt hC_le (ENat.natCast_lt_top _))
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := hC_fin.toFinset
  have hB_card : B.card ≤ m := by
    rw [← ENat.natCast_le_natCast, ← Set.encard_coe_eq_coe_finsetCard B]
    simpa [B] using hC_le
  refine ⟨B, le_trans (by exact_mod_cast hB_card) hm_real, fun x hxA ↦ ?_⟩
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC_cov
  obtain ⟨y, hyC, hxy⟩ := Set.mem_iUnion₂.mp (hC_cov hxA)
  refine ⟨y, hC_fin.mem_toFinset.mpr hyC, ?_⟩
  simpa [Metric.mem_closedBall, Real.coe_toNNReal r hr_nonneg] using hxy

private lemma card_close_offDiag_ge_of_coveringBound {N : ℕ} (hN : 1 ≤ N)
    {S' : Finset (Fin (N ^ 2))} (hS' : S'.card = N) {C₁ r : ℝ} (hC₁ : 1 ≤ C₁)
    (hcov : HasRadiusCoveringBound N S' C₁)
    (hr_lb : 2 * C₁ / (N : ℝ) ≤ r) (hr_ub : r ≤ 1) :
    (1 / (2 * C₁)) * r * (N : ℝ) ^ 2 ≤
      ((S'.offDiag.filter fun p ↦
        dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * r).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hr1 : 1 / (N : ℝ) ≤ r :=
    (div_le_div_of_nonneg_right (by linarith) hNpos.le).trans hr_lb
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr1
  obtain ⟨B, hB_card, hB_cov⟩ :=
    exists_finset_cover_of_hasRadiusCoveringBound hC₁_pos hcov hr1 hr_ub
  have hcenter_cov : ∀ q ∈ S', ∃ y ∈ B, dist (idxCenter N q) y ≤ r := fun q hqS' ↦
    hB_cov (idxCenter N q) (Metric.self_subset_thickening hr_pos _
      (Set.mem_iUnion₂.mpr ⟨q, hqS', idxCenter_mem_gridSquareIdx N q⟩))
  let pick : Fin (N ^ 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦
    if hq : q ∈ S' then (hcenter_cov q hq).choose else 0
  have hpick_mem : ∀ q ∈ S', pick q ∈ B := fun q hq ↦ by
    simp only [pick, hq, ↓reduceDIte]
    exact (hcenter_cov q hq).choose_spec.1
  have hpick_dist : ∀ q ∈ S', dist (idxCenter N q) (pick q) ≤ r := fun q hq ↦ by
    simp only [pick, hq, ↓reduceDIte]
    exact (hcenter_cov q hq).choose_spec.2
  have hB_ne : B.Nonempty := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (hS'.symm ▸ hN)
    exact ⟨pick q, hpick_mem q hq⟩
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  let fib : EuclideanSpace ℝ (Fin 2) → Finset (Fin (N ^ 2)) :=
    fun y ↦ S'.filter fun q ↦ pick q = y
  have hsum_fib : (N : ℝ) = ∑ y ∈ B, ((fib y).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise
      (fun q hq ↦ hpick_mem q hq : (S' : Set (Fin (N ^ 2))).MapsTo pick B)
    rw [hS'] at hnat
    exact_mod_cast hnat
  have hcs : (N : ℝ) ^ 2 ≤ (B.card : ℝ) * ∑ y ∈ B, ((fib y).card : ℝ) ^ 2 := by
    rw [hsum_fib]
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := B) (f := fun y ↦ ((fib y).card : ℝ))
  have hsum_sq_lb : (1 / C₁) * r * (N : ℝ) ^ 2 ≤ ∑ y ∈ B, ((fib y).card : ℝ) ^ 2 := by
    have hdiv : (N : ℝ) ^ 2 / (B.card : ℝ) ≤ ∑ y ∈ B, ((fib y).card : ℝ) ^ 2 :=
      (div_le_iff₀' hB_pos).mpr hcs
    have hBC : (N : ℝ) ^ 2 / (C₁ / r) ≤ (N : ℝ) ^ 2 / (B.card : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hB_pos hB_card
    calc (1 / C₁) * r * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 / (C₁ / r) := by field_simp
      _ ≤ (N : ℝ) ^ 2 / (B.card : ℝ) := hBC
      _ ≤ ∑ y ∈ B, ((fib y).card : ℝ) ^ 2 := hdiv
  let Pclose := S'.offDiag.filter fun p ↦ dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * r
  have hsum_sq_ub : ∑ y ∈ B, ((fib y).card : ℝ) ^ 2 ≤ (Pclose.card : ℝ) + (N : ℝ) := by
    let P_all := S'.product S' |>.filter fun p ↦ dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * r
    have hfib_sub : ∀ y ∈ B, fib y ×ˢ fib y ⊆ P_all := by
      intro y _ p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hp1S', hp1eq⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2S', hp2eq⟩ := Finset.mem_filter.mp hp2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1S', hp2S'⟩, ?_⟩
      have hd1 : dist (idxCenter N p.1) y ≤ r := hp1eq ▸ hpick_dist p.1 hp1S'
      have hd2 : dist (idxCenter N p.2) y ≤ r := hp2eq ▸ hpick_dist p.2 hp2S'
      calc dist (idxCenter N p.1) (idxCenter N p.2)
          ≤ dist (idxCenter N p.1) y + dist y (idxCenter N p.2) := dist_triangle _ _ _
        _ ≤ r + r := by rw [dist_comm y]; linarith
        _ = 2 * r := by ring
    have hfib_disj : Set.PairwiseDisjoint (B : Set (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ fib y ×ˢ fib y) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      exact hne (h1.symm.trans h2)
    have hnat_sq : ∑ y ∈ B, (fib y).card ^ 2 ≤ P_all.card := by
      calc ∑ y ∈ B, (fib y).card ^ 2
          = ∑ y ∈ B, (fib y ×ˢ fib y).card :=
            Finset.sum_congr rfl fun y _ ↦ by rw [Finset.card_product, sq]
        _ = (B.biUnion fun y ↦ fib y ×ˢ fib y).card := (Finset.card_biUnion hfib_disj).symm
        _ ≤ P_all.card := Finset.card_le_card (Finset.biUnion_subset.mpr hfib_sub)
    have hP_all_sub : P_all ⊆ Pclose ∪ S'.diag := by
      intro p hp
      obtain ⟨hp_prod, hdist⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
      by_cases heq : p.1 = p.2
      · exact Finset.mem_union_right _ (Finset.mem_diag.mpr ⟨hp1, heq⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp1, hp2, heq⟩, hdist⟩)
    have hdiag_card : S'.diag.card = S'.card := by
      rw [Finset.diag, Finset.card_map]
    have hP_all_card : P_all.card ≤ Pclose.card + S'.card :=
      (Finset.card_le_card hP_all_sub).trans
        ((Finset.card_union_le _ _).trans_eq (by rw [hdiag_card]))
    exact_mod_cast hS' ▸ (hnat_sq.trans hP_all_card)
  have hN_le : (N : ℝ) ≤ (1 / (2 * C₁)) * r * (N : ℝ) ^ 2 := by
    have hmul : 2 * C₁ ≤ r * (N : ℝ) := (div_le_iff₀ hNpos).mp hr_lb
    calc (N : ℝ) = (1 / (2 * C₁)) * (2 * C₁) * (N : ℝ) := by field_simp
      _ ≤ (1 / (2 * C₁)) * (r * (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by positivity)) hNpos.le
      _ = (1 / (2 * C₁)) * r * (N : ℝ) ^ 2 := by ring
  have hdouble : (1 / C₁) * r * (N : ℝ) ^ 2 = 2 * ((1 / (2 * C₁)) * r * (N : ℝ) ^ 2) := by ring
  linarith

/-! ### Step 2: Dyadic summation of reciprocal center distances -/

private lemma geom_sum_two_filter_le {K : ℕ} {d : ℝ} (hd : 0 < d) :
    ∑ k ∈ (Finset.range (K + 1)).filter (fun k ↦ d ≤ 2 * (1 / 2 : ℝ) ^ k), (2 : ℝ) ^ k ≤
      4 / d := by
  let F := (Finset.range (K + 1)).filter (fun k ↦ d ≤ 2 * (1 / 2 : ℝ) ^ k)
  change ∑ k ∈ F, (2 : ℝ) ^ k ≤ 4 / d
  by_cases hne : F.Nonempty
  · let k₀ := F.max' hne
    have hF_sub : F ⊆ Finset.range (k₀ + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F k hk))
    have hsum_le : ∑ k ∈ F, (2 : ℝ) ^ k ≤ ∑ k ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun k _ _ ↦ by positivity
    have hgeom : ∑ k ∈ Finset.range (k₀ + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (k₀ + 1) - 1 := by
      linarith [geom_sum_mul (2 : ℝ) (k₀ + 1)]
    have hk₀_cond : d ≤ 2 * (1 / 2 : ℝ) ^ k₀ := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
    have hpow_le : (2 : ℝ) ^ k₀ ≤ 2 / d := by
      rw [one_div, inv_pow, ← div_eq_mul_inv] at hk₀_cond
      have hm : d * (2 : ℝ) ^ k₀ ≤ 2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k₀)).mp hk₀_cond
      exact (le_div_iff₀' hd).mpr hm
    have h2pow : (2 : ℝ) ^ (k₀ + 1) - 1 ≤ 2 * (2 : ℝ) ^ k₀ := by
      rw [pow_succ']
      linarith
    calc ∑ k ∈ F, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k₀ + 1) - 1 := hsum_le.trans_eq hgeom
      _ ≤ 2 * (2 : ℝ) ^ k₀ := h2pow
      _ ≤ 2 * (2 / d) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ = 4 / d := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

private lemma sum_inv_dist_offDiag_ge {N : ℕ} (hN : 1 ≤ N)
    {S' : Finset (Fin (N ^ 2))} (hS' : S'.card = N) {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (hN_sq : (4 * C₁) ^ 2 ≤ (N : ℝ)) (hcov : HasRadiusCoveringBound N S' C₁) :
    1 / (16 * C₁ * Real.log 2) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤
      ∑ p ∈ S'.offDiag, 1 / dist (idxCenter N p.1) (idxCenter N p.2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_ge : 2 ≤ (N : ℝ) / (2 * C₁) := by
    rw [le_div_iff₀ (by positivity)]
    have h4C : 4 * C₁ ≤ (4 * C₁) ^ 2 := by nlinarith
    linarith
  let K : ℕ := Nat.floor (Real.log ((N : ℝ) / (2 * C₁)) / Real.log 2)
  have hlog_ratio_ge : 1 ≤ Real.log ((N : ℝ) / (2 * C₁)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) hratio_ge
  have hK_pow_le : (2 : ℝ) ^ K ≤ (N : ℝ) / (2 * C₁) := by
    have hmul : (K : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) / (2 * C₁)) :=
      (le_div_iff₀ hlog2).mp (Nat.floor_le (by linarith))
    calc (2 : ℝ) ^ K = (Real.exp (Real.log 2)) ^ K := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp ((K : ℝ) * Real.log 2) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log ((N : ℝ) / (2 * C₁))) := Real.exp_le_exp.mpr hmul
      _ = (N : ℝ) / (2 * C₁) := Real.exp_log (by positivity)
  have hK_inv_ge : 2 * C₁ / (N : ℝ) ≤ (1 / 2 : ℝ) ^ K := by
    rw [one_div, inv_pow, div_le_iff₀ hNpos]
    have hposK : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hm : 2 * C₁ * (2 : ℝ) ^ K ≤ (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_pow_le (by positivity : 0 ≤ 2 * C₁)
      have hr : 2 * C₁ * ((N : ℝ) / (2 * C₁)) = (N : ℝ) := by field_simp
      linarith
    have hdiv : 2 * C₁ ≤ (N : ℝ) / (2 : ℝ) ^ K := (le_div_iff₀ hposK).mpr hm
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hk_bound : ∀ k ∈ Finset.range (K + 1),
      (1 / (2 * C₁)) * (N : ℝ) ^ 2 ≤
        (2 : ℝ) ^ k * ((S'.offDiag.filter fun p ↦
          dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * (1 / 2 : ℝ) ^ k).card : ℝ) := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hstep1 := card_close_offDiag_ge_of_coveringBound hN hS' hC₁ hcov
      (hK_inv_ge.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le))
      (pow_le_one₀ (by norm_num) (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ (2 : ℝ) ^ k)
    have hcancel : (2 : ℝ) ^ k * (1 / (2 * C₁) * (1 / 2 : ℝ) ^ k * (N : ℝ) ^ 2) =
        1 / (2 * C₁) * (N : ℝ) ^ 2 := by
      rw [show (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow]]
      field_simp
    linarith
  have hsum_k_lb : ((K + 1 : ℕ) : ℝ) * (1 / (2 * C₁) * (N : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k *
        ((S'.offDiag.filter fun p ↦
          dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * (1 / 2 : ℝ) ^ k).card : ℝ) := by
    calc ((K + 1 : ℕ) : ℝ) * (1 / (2 * C₁) * (N : ℝ) ^ 2)
        = ∑ _k ∈ Finset.range (K + 1), (1 / (2 * C₁) * (N : ℝ) ^ 2) := by
          simp [Finset.sum_const]
      _ ≤ _ := Finset.sum_le_sum hk_bound
  have hswap :
      (∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k *
        ((S'.offDiag.filter fun p ↦
          dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * (1 / 2 : ℝ) ^ k).card : ℝ)) =
        ∑ p ∈ S'.offDiag,
          ∑ k ∈ (Finset.range (K + 1)).filter
            (fun k ↦ dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * (1 / 2 : ℝ) ^ k),
            (2 : ℝ) ^ k := by
    have hterm : ∀ k ∈ Finset.range (K + 1),
        (2 : ℝ) ^ k * ((S'.offDiag.filter fun p ↦
          dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * (1 / 2 : ℝ) ^ k).card : ℝ) =
          ∑ p ∈ S'.offDiag,
            (if dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * (1 / 2 : ℝ) ^ k then
              (2 : ℝ) ^ k else 0) := by
      intro k _
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_filter _ _).symm
  have hsum_ub :
      (∑ p ∈ S'.offDiag,
        ∑ k ∈ (Finset.range (K + 1)).filter
          (fun k ↦ dist (idxCenter N p.1) (idxCenter N p.2) ≤ 2 * (1 / 2 : ℝ) ^ k),
          (2 : ℝ) ^ k) ≤
        4 * ∑ p ∈ S'.offDiag, 1 / dist (idxCenter N p.1) (idxCenter N p.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have h4 := geom_sum_two_filter_le (K := K) (idxCenter_dist_pos (Finset.mem_offDiag.mp hp).2.2)
    simpa [div_eq_mul_inv, one_div] using h4
  have hK_plus_lb : Real.log (N : ℝ) / (2 * Real.log 2) ≤ ((K + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log ((N : ℝ) / (2 * C₁)) / Real.log 2)
    have h2C_sq : (2 * C₁) ^ 2 ≤ (N : ℝ) := by nlinarith
    have hlog_sq : 2 * Real.log (2 * C₁) ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) h2C_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_ratio : Real.log (N : ℝ) / 2 ≤ Real.log ((N : ℝ) / (2 * C₁)) := by
      rw [Real.log_div hNpos.ne' (by positivity)]
      linarith
    have hdiv : Real.log (N : ℝ) / (2 * Real.log 2) ≤
        Real.log ((N : ℝ) / (2 * C₁)) / Real.log 2 := by
      rw [show Real.log (N : ℝ) / (2 * Real.log 2) = (Real.log (N : ℝ) / 2) / Real.log 2 by ring]
      exact div_le_div_of_nonneg_right hlog_ratio hlog2.le
    push_cast
    linarith
  have hcomb : (Real.log (N : ℝ) / (2 * Real.log 2)) * (1 / (2 * C₁) * (N : ℝ) ^ 2) ≤
      4 * ∑ p ∈ S'.offDiag, 1 / dist (idxCenter N p.1) (idxCenter N p.2) := by
    calc (Real.log (N : ℝ) / (2 * Real.log 2)) * (1 / (2 * C₁) * (N : ℝ) ^ 2)
        ≤ ((K + 1 : ℕ) : ℝ) * (1 / (2 * C₁) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_plus_lb (by positivity)
      _ ≤ _ := hsum_k_lb
      _ = _ := hswap
      _ ≤ 4 * ∑ p ∈ S'.offDiag, 1 / dist (idxCenter N p.1) (idxCenter N p.2) := hsum_ub
  have hrearr : (Real.log (N : ℝ) / (2 * Real.log 2)) * (1 / (2 * C₁) * (N : ℝ) ^ 2) / 4 =
      1 / (16 * C₁ * Real.log 2) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    field_simp; ring
  linarith

/-! ### Step 3: Finite `O(N^2)` line family and double-counting bounds -/

private def lineParams (N : ℕ) : Finset (Bool × ℤ × ℤ) :=
  (Finset.univ : Finset Bool) ×ˢ
    Finset.Icc (-10 * (N : ℤ)) (10 * (N : ℤ)) ×ˢ
    Finset.Icc (-10 * (N : ℤ)) (10 * (N : ℤ))

private noncomputable def lineSegA (N : ℕ) (L : Bool × ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  let β : ℝ := (L.2.2 : ℝ) / (4 * (N : ℝ))
  if L.1 then WithLp.toLp 2 ![β, 0] else WithLp.toLp 2 ![0, β]

private noncomputable def lineSegB (N : ℕ) (L : Bool × ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  let α : ℝ := (L.2.1 : ℝ) / (8 * (N : ℝ))
  let β : ℝ := (L.2.2 : ℝ) / (4 * (N : ℝ))
  if L.1 then WithLp.toLp 2 ![α + β, 1] else WithLp.toLp 2 ![1, α + β]

private noncomputable def lineTube (N : ℕ) (L : Bool × ℤ × ℤ) : Finset (Fin (N ^ 2)) :=
  tubeOfSegment N (lineSegA N L) (lineSegB N L)

private lemma card_Icc_int_le {a b : ℝ} (hab : b - a ≤ 9) :
    (Finset.Icc (Int.ceil a) (Int.floor b)).card ≤ 10 := by
  rw [Int.card_Icc]
  have ha : a ≤ (Int.ceil a : ℝ) := Int.le_ceil a
  have hb : (Int.floor b : ℝ) ≤ b := Int.floor_le b
  have hreal : ((Int.floor b + 1 - Int.ceil a : ℤ) : ℝ) ≤ 10 := by push_cast; linarith
  have hint : Int.floor b + 1 - Int.ceil a ≤ 10 := by exact_mod_cast hreal
  omega

private lemma eval_close_of_mem_lineTube {N : ℕ} {b : Bool} {u v : ℤ} {q : Fin (N ^ 2)}
    (hq : q ∈ lineTube N (b, u, v)) (hu_abs : |(u : ℝ) / (8 * (N : ℝ))| ≤ 5 / 4) :
    (if b then |((u : ℝ) / (8 * (N : ℝ))) * idxCenter N q 1 +
        (v : ℝ) / (4 * (N : ℝ)) - idxCenter N q 0|
      else |((u : ℝ) / (8 * (N : ℝ))) * idxCenter N q 0 +
        (v : ℝ) / (4 * (N : ℝ)) - idxCenter N q 1|) ≤ 9 / (8 * (N : ℝ)) := by
  obtain ⟨z, hzsq, hzseg⟩ := mem_tubeOfSegment.mp hq
  obtain ⟨h0, h1⟩ := abs_sub_idxCenter_le hzsq
  rw [segment_eq_image] at hzseg
  obtain ⟨t, _, htz⟩ := hzseg
  let α : ℝ := (u : ℝ) / (8 * (N : ℝ))
  let β : ℝ := (v : ℝ) / (4 * (N : ℝ))
  rcases b with _ | _
  · have hz0 : z 0 = t := by
      have := congrFun (congrArg WithLp.ofLp htz) 0
      simpa [lineSegA, lineSegB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
    have hz1 : z 1 = α * t + β := by
      have := congrFun (congrArg WithLp.ofLp htz) 1
      simp only [lineSegA, lineSegB, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      rw [← this]
      ring
    have hid : α * idxCenter N q 0 + β - idxCenter N q 1 =
        α * (idxCenter N q 0 - z 0) + (z 1 - idxCenter N q 1) := by
      rw [hz1, hz0]; ring
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hid]
    have htri := abs_add_le (α * (idxCenter N q 0 - z 0)) (z 1 - idxCenter N q 1)
    rw [abs_mul, abs_sub_comm (idxCenter N q 0) (z 0)] at htri
    have hmul : |α| * |z 0 - idxCenter N q 0| ≤ (5 / 4) * (1 / (2 * (N : ℝ))) :=
      mul_le_mul hu_abs h0 (abs_nonneg _) (by norm_num)
    have h98 : (5 / 4 : ℝ) * (1 / (2 * (N : ℝ))) + 1 / (2 * (N : ℝ)) = 9 / (8 * (N : ℝ)) := by
      ring
    linarith
  · have hz1 : z 1 = t := by
      have := congrFun (congrArg WithLp.ofLp htz) 1
      simpa [lineSegA, lineSegB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
    have hz0 : z 0 = α * t + β := by
      have := congrFun (congrArg WithLp.ofLp htz) 0
      simp only [lineSegA, lineSegB, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero] at this
      rw [← this]
      ring
    have hid : α * idxCenter N q 1 + β - idxCenter N q 0 =
        α * (idxCenter N q 1 - z 1) + (z 0 - idxCenter N q 0) := by
      rw [hz0, hz1]; ring
    simp only [↓reduceIte]
    rw [hid]
    have htri := abs_add_le (α * (idxCenter N q 1 - z 1)) (z 0 - idxCenter N q 0)
    rw [abs_mul, abs_sub_comm (idxCenter N q 1) (z 1)] at htri
    have hmul : |α| * |z 1 - idxCenter N q 1| ≤ (5 / 4) * (1 / (2 * (N : ℝ))) :=
      mul_le_mul hu_abs h1 (abs_nonneg _) (by norm_num)
    have h98 : (5 / 4 : ℝ) * (1 / (2 * (N : ℝ))) + 1 / (2 * (N : ℝ)) = 9 / (8 * (N : ℝ)) := by
      ring
    linarith

private lemma card_lineParams_hitting_square_le {N : ℕ} (hN : 1 ≤ N) (q : Fin (N ^ 2)) :
    ((lineParams N).filter (fun L ↦ q ∈ lineTube N L)).card ≤ 420 * N := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let xc := idxCenter N q 0
  let yc := idxCenter N q 1
  let uRange := Finset.Icc (-10 * (N : ℤ)) (10 * (N : ℤ))
  let vRange : Bool → ℤ → Finset ℤ := fun b u ↦
    let α : ℝ := (u : ℝ) / (8 * (N : ℝ))
    let mid : ℝ := if b then 4 * (N : ℝ) * (xc - α * yc) else 4 * (N : ℝ) * (yc - α * xc)
    Finset.Icc (Int.ceil (mid - 9 / 2)) (Int.floor (mid + 9 / 2))
  let cand : Finset (Bool × ℤ × ℤ) :=
    (Finset.univ : Finset Bool).biUnion fun b ↦
      uRange.biUnion fun u ↦ (vRange b u).image fun v ↦ (b, u, v)
  have hsub : (lineParams N).filter (fun L ↦ q ∈ lineTube N L) ⊆ cand := by
    rintro ⟨b, u, v⟩ hL
    obtain ⟨hL_mem, hq_mem⟩ := Finset.mem_filter.mp hL
    have hu_u : u ∈ uRange := (Finset.mem_product.mp (Finset.mem_product.mp hL_mem).2).1
    have hu_abs : |((u : ℝ) / (8 * (N : ℝ)))| ≤ 5 / 4 := by
      have hu_b := Finset.mem_Icc.mp hu_u
      have hu_r1 : (-10 * (N : ℝ)) ≤ (u : ℝ) := by exact_mod_cast hu_b.1
      have hu_r2 : (u : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast hu_b.2
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (N : ℝ)),
        div_le_iff₀ (by positivity), abs_le]
      constructor <;> linarith
    have hev := eval_close_of_mem_lineTube hq_mem hu_abs
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
      Finset.mem_biUnion.mpr ⟨u, hu_u, Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩⟩
    let α : ℝ := (u : ℝ) / (8 * (N : ℝ))
    let β : ℝ := (v : ℝ) / (4 * (N : ℝ))
    let mid : ℝ := if b then 4 * (N : ℝ) * (xc - α * yc) else 4 * (N : ℝ) * (yc - α * xc)
    have hmul4N : |(v : ℝ) - mid| ≤ 9 / 2 := by
      have h4pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
      rcases b with _ | _
      · simp only [Bool.false_eq_true, ↓reduceIte] at hev ⊢
        have hid : (v : ℝ) - 4 * (N : ℝ) * (yc - α * xc) =
            4 * (N : ℝ) * (α * xc + β - yc) := by
          dsimp only [β]; field_simp; ring
        dsimp only [mid]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hid, abs_mul, abs_of_pos h4pos]
        have := mul_le_mul_of_nonneg_left hev h4pos.le
        have hrhs : 4 * (N : ℝ) * (9 / (8 * (N : ℝ))) = 9 / 2 := by field_simp; ring
        linarith
      · simp only [↓reduceIte] at hev ⊢
        have hid : (v : ℝ) - 4 * (N : ℝ) * (xc - α * yc) =
            4 * (N : ℝ) * (α * yc + β - xc) := by
          dsimp only [β]; field_simp; ring
        change |(v : ℝ) - 4 * (N : ℝ) * (xc - α * yc)| ≤ 9 / 2
        rw [hid, abs_mul, abs_of_pos h4pos]
        have := mul_le_mul_of_nonneg_left hev h4pos.le
        have hrhs : 4 * (N : ℝ) * (9 / (8 * (N : ℝ))) = 9 / 2 := by field_simp; ring
        linarith
    rw [abs_le] at hmul4N
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hu_card : uRange.card ≤ 21 * N := by
    dsimp only [uRange]
    rw [Int.card_Icc]
    have hle : (10 * (N : ℤ) + 1 - (-10 * (N : ℤ))) ≤ 21 * (N : ℤ) := by omega
    omega
  calc ((lineParams N).filter (fun L ↦ q ∈ lineTube N L)).card
      ≤ cand.card := Finset.card_le_card hsub
    _ ≤ ∑ _b : Bool, (uRange.biUnion fun u ↦ (vRange _b u).image fun v ↦ (_b, u, v)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b : Bool, ∑ _u ∈ uRange, 10 := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ ↦
          Finset.card_image_le.trans (card_Icc_int_le (by ring_nf; norm_num)))
    _ ≤ 2 * (21 * N * 10) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
        nlinarith [hu_card]
    _ = 420 * N := by ring

private lemma mem_lineTube_of_eval {N : ℕ} (b : Bool) (u v : ℤ) (q : Fin (N ^ 2))
    (hdiff : (if b then |(u : ℝ) / (8 * (N : ℝ)) * idxCenter N q 1 +
        (v : ℝ) / (4 * (N : ℝ)) - idxCenter N q 0|
      else |(u : ℝ) / (8 * (N : ℝ)) * idxCenter N q 0 +
        (v : ℝ) / (4 * (N : ℝ)) - idxCenter N q 1|) ≤ 1 / (2 * (N : ℝ))) :
    q ∈ lineTube N (b, u, v) := by
  dsimp only [lineTube]
  rw [mem_tubeOfSegment]
  have hunit := idxCenter_mem_unit N q
  have hmemc := idxCenter_mem_gridSquareIdx N q
  rw [gridSquareIdx_apply, mem_gridSquare] at hmemc
  let α : ℝ := (u : ℝ) / (8 * (N : ℝ))
  let β : ℝ := (v : ℝ) / (4 * (N : ℝ))
  have hNpos : (0 : ℝ) < N := gridSquare_pos_N q
  rcases b with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![idxCenter N q 0, α * idxCenter N q 0 + β]
    refine ⟨z, ?_, ?_⟩
    · rw [gridSquareIdx_apply, mem_gridSquare]
      have hc1 : idxCenter N q 1 = (((gridEquiv N q).2 : ℝ) + 1 / 2) / N :=
        gridSquareCenter_apply_one N (gridEquiv N q)
      rw [abs_le] at hdiff
      refine ⟨hmemc.1, hmemc.2.1, ?_, ?_⟩
      · change ((gridEquiv N q).2 : ℝ) / N ≤ α * idxCenter N q 0 + β
        have h1 : (((gridEquiv N q).2 : ℝ) + 1 / 2) / N - 1 / (2 * (N : ℝ)) =
            ((gridEquiv N q).2 : ℝ) / N := by field_simp; ring
        linarith [hdiff.1, hc1]
      · change α * idxCenter N q 0 + β ≤ (((gridEquiv N q).2 : ℝ) + 1) / N
        have h2 : (((gridEquiv N q).2 : ℝ) + 1 / 2) / N + 1 / (2 * (N : ℝ)) =
            (((gridEquiv N q).2 : ℝ) + 1) / N := by field_simp; ring
        linarith [hdiff.2, hc1]
    · rw [segment_eq_image]
      refine ⟨idxCenter N q 0, ⟨hunit.1, hunit.2.1⟩, ?_⟩
      ext i
      fin_cases i
      · simp [lineSegA, lineSegB, z]
      · simp only [lineSegA, lineSegB, Bool.false_eq_true, ↓reduceIte, z, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
  · simp only [↓reduceIte] at hdiff
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![α * idxCenter N q 1 + β, idxCenter N q 1]
    refine ⟨z, ?_, ?_⟩
    · rw [gridSquareIdx_apply, mem_gridSquare]
      have hc0 : idxCenter N q 0 = (((gridEquiv N q).1 : ℝ) + 1 / 2) / N :=
        gridSquareCenter_apply_zero N (gridEquiv N q)
      rw [abs_le] at hdiff
      refine ⟨?_, ?_, hmemc.2.2.1, hmemc.2.2.2⟩
      · change ((gridEquiv N q).1 : ℝ) / N ≤ α * idxCenter N q 1 + β
        have h1 : (((gridEquiv N q).1 : ℝ) + 1 / 2) / N - 1 / (2 * (N : ℝ)) =
            ((gridEquiv N q).1 : ℝ) / N := by field_simp; ring
        linarith [hdiff.1, hc0]
      · change α * idxCenter N q 1 + β ≤ (((gridEquiv N q).1 : ℝ) + 1) / N
        have h2 : (((gridEquiv N q).1 : ℝ) + 1 / 2) / N + 1 / (2 * (N : ℝ)) =
            (((gridEquiv N q).1 : ℝ) + 1) / N := by field_simp; ring
        linarith [hdiff.2, hc0]
    · rw [segment_eq_image]
      refine ⟨idxCenter N q 1, ⟨hunit.2.2.1, hunit.2.2.2⟩, ?_⟩
      ext i
      fin_cases i
      · simp only [lineSegA, lineSegB, ↓reduceIte, z, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        ring
      · simp [lineSegA, lineSegB, z]

private lemma pair_tube_count_axis {N : ℕ} (hN : 1 ≤ N) (b : Bool) (q₁ q₂ : Fin (N ^ 2))
    (a₁ b₁ a₂ b₂ : ℝ)
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ 1) (hb₁ : 0 ≤ b₁ ∧ b₁ ≤ 1) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ 1)
    (hda_lb : 1 / (N : ℝ) ≤ |a₂ - a₁|) (hslope : |b₂ - b₁| ≤ |a₂ - a₁|)
    (heval₁ : ∀ u v : ℤ,
      |(u : ℝ) / (8 * (N : ℝ)) * a₁ + (v : ℝ) / (4 * (N : ℝ)) - b₁| ≤ 1 / (2 * (N : ℝ)) →
      q₁ ∈ lineTube N (b, u, v))
    (heval₂ : ∀ u v : ℤ,
      |(u : ℝ) / (8 * (N : ℝ)) * a₂ + (v : ℝ) / (4 * (N : ℝ)) - b₂| ≤ 1 / (2 * (N : ℝ)) →
      q₂ ∈ lineTube N (b, u, v)) :
    3 / |a₂ - a₁| ≤
      (((lineParams N).filter fun L ↦ q₁ ∈ lineTube N L ∧ q₂ ∈ lineTube N L).card : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hda_pos : 0 < |a₂ - a₁| := lt_of_lt_of_le (by positivity) hda_lb
  have hda_ne : a₂ - a₁ ≠ 0 := fun h ↦ by simp [h] at hda_pos
  have hda_le1 : |a₂ - a₁| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
  let α₀ : ℝ := (b₂ - b₁) / (a₂ - a₁)
  have hα₀_abs : |α₀| ≤ 1 := by rw [abs_div]; exact (div_le_one hda_pos).mpr hslope
  let uLo : ℤ := Int.ceil (8 * (N : ℝ) * α₀ - 2 / |a₂ - a₁|)
  let uHi : ℤ := Int.floor (8 * (N : ℝ) * α₀ + 2 / |a₂ - a₁|)
  let vOf : ℤ → ℤ := fun u ↦ Int.floor (4 * (N : ℝ) * (b₁ - (u : ℝ) / (8 * (N : ℝ)) * a₁))
  let f : ℤ → Bool × ℤ × ℤ := fun u ↦ (b, u, vOf u)
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
  have hf_mem : ∀ u ∈ Finset.Icc uLo uHi,
      f u ∈ (lineParams N).filter fun L ↦ q₁ ∈ lineTube N L ∧ q₂ ∈ lineTube N L := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
    have hu_r1 : 8 * (N : ℝ) * α₀ - 2 / |a₂ - a₁| ≤ (u : ℝ) := Int.ceil_le.mp hu1
    have hu_r2 : (u : ℝ) ≤ 8 * (N : ℝ) * α₀ + 2 / |a₂ - a₁| := Int.le_floor.mp hu2
    let α : ℝ := (u : ℝ) / (8 * (N : ℝ))
    have hα_close : |α - α₀| ≤ 1 / (4 * (N : ℝ) * |a₂ - a₁|) := by
      have hid : α - α₀ = ((u : ℝ) - 8 * (N : ℝ) * α₀) / (8 * (N : ℝ)) := by
        dsimp only [α]; field_simp
      rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (N : ℝ)),
        div_le_iff₀ (by positivity)]
      have h1 : |(u : ℝ) - 8 * (N : ℝ) * α₀| ≤ 2 / |a₂ - a₁| :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : 2 / |a₂ - a₁| = 1 / (4 * (N : ℝ) * |a₂ - a₁|) * (8 * (N : ℝ)) := by
        field_simp; ring
      linarith
    have hα_abs : |α| ≤ 5 / 4 := by
      have htri : |α| ≤ |α - α₀| + |α₀| := by
        calc |α| = |(α - α₀) + α₀| := by ring_nf
          _ ≤ |α - α₀| + |α₀| := abs_add_le _ _
      have hquarter : 1 / (4 * (N : ℝ) * |a₂ - a₁|) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : 1 ≤ (N : ℝ) * |a₂ - a₁| := by
          have := mul_le_mul_of_nonneg_left hda_lb hNpos.le
          simpa [hNpos.ne'] using this
        linarith
      linarith
    have hu_Icc : u ∈ Finset.Icc (-10 * (N : ℤ)) (10 * (N : ℤ)) := by
      have hmul : |(u : ℝ)| ≤ 10 * (N : ℝ) := by
        have hid : (u : ℝ) = α * (8 * (N : ℝ)) := by dsimp only [α]; field_simp
        rw [hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * (N : ℝ))]
        linarith [mul_le_mul_of_nonneg_right hα_abs (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ))]
      rw [abs_le] at hmul
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hmul.1, by exact_mod_cast hmul.2⟩
    let v := vOf u
    let β : ℝ := (v : ℝ) / (4 * (N : ℝ))
    have hv_close : |α * a₁ + β - b₁| ≤ 1 / (4 * (N : ℝ)) := by
      let z := 4 * (N : ℝ) * (b₁ - α * a₁)
      have hv_lo : z - 1 < (v : ℝ) := Int.sub_one_lt_floor z
      have hv_hi : (v : ℝ) ≤ z := Int.floor_le z
      have hid : α * a₁ + β - b₁ = ((v : ℝ) - z) / (4 * (N : ℝ)) := by
        dsimp only [β, z]; field_simp; ring
      rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (N : ℝ)),
        div_le_div_iff_of_pos_right (by positivity)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hv_Icc : v ∈ Finset.Icc (-10 * (N : ℤ)) (10 * (N : ℤ)) := by
      have hz_abs : |4 * (N : ℝ) * (b₁ - α * a₁)| ≤ 9 * (N : ℝ) := by
        have hba : |b₁ - α * a₁| ≤ 9 / 4 := by
          have hb1 : |b₁| ≤ 1 := abs_le.mpr ⟨by linarith [hb₁.1], hb₁.2⟩
          have ha1 : |a₁| ≤ 1 := abs_le.mpr ⟨by linarith [ha₁.1], ha₁.2⟩
          calc |b₁ - α * a₁| ≤ |b₁| + |α * a₁| := abs_sub _ _
            _ = |b₁| + |α| * |a₁| := by rw [abs_mul]
            _ ≤ 1 + (5 / 4) * 1 := by linarith [mul_le_mul hα_abs ha1 (abs_nonneg _) (by norm_num)]
            _ = 9 / 4 := by ring
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (N : ℝ))]
        have := mul_le_mul_of_nonneg_left hba (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ))
        linarith
      rw [abs_le] at hz_abs
      have hv_lo : -10 * (N : ℝ) ≤ (v : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith [Int.sub_one_lt_floor (4 * (N : ℝ) * (b₁ - α * a₁))]
      have hv_hi : (v : ℝ) ≤ 10 * (N : ℝ) :=
        le_trans (Int.floor_le (4 * (N : ℝ) * (b₁ - α * a₁))) (by linarith)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hv_lo, by exact_mod_cast hv_hi⟩
    have hq1_hit : q₁ ∈ lineTube N (f u) := by
      refine heval₁ u v (hv_close.trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hq2_hit : q₂ ∈ lineTube N (f u) := by
      refine heval₂ u v ?_
      have hid : α * a₂ + β - b₂ = (α * a₁ + β - b₁) + (α - α₀) * (a₂ - a₁) := by
        dsimp only [α₀]; field_simp [hda_ne]; ring
      have hdiff_slope : |(α - α₀) * (a₂ - a₁)| ≤ 1 / (4 * (N : ℝ)) := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_right hα_close (abs_nonneg (a₂ - a₁))
        have hrhs : 1 / (4 * (N : ℝ) * |a₂ - a₁|) * |a₂ - a₁| = 1 / (4 * (N : ℝ)) := by
          field_simp
        linarith
      calc |α * a₂ + β - b₂| ≤ |α * a₁ + β - b₁| + |(α - α₀) * (a₂ - a₁)| := by
            rw [hid]; exact abs_add_le _ _
        _ ≤ 1 / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) := add_le_add hv_close hdiff_slope
        _ = 1 / (2 * (N : ℝ)) := by ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ b,
      Finset.mem_product.mpr ⟨hu_Icc, hv_Icc⟩⟩, hq1_hit, hq2_hit⟩
  have hcard_le : (Finset.Icc uLo uHi).card ≤
      ((lineParams N).filter fun L ↦ q₁ ∈ lineTube N L ∧ q₂ ∈ lineTube N L).card := by
    rw [← Finset.card_image_of_injective (Finset.Icc uLo uHi) hf_inj]
    refine Finset.card_le_card fun L hL ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hL
    exact hf_mem u hu
  have hIcc_lb : 3 / |a₂ - a₁| ≤ ((Finset.Icc uLo uHi).card : ℝ) := by
    rw [Int.card_Icc]
    have hwidth : 3 / |a₂ - a₁| ≤ (uHi + 1 - uLo : ℝ) := by
      have huLo : (uLo : ℝ) < 8 * (N : ℝ) * α₀ - 2 / |a₂ - a₁| + 1 := Int.ceil_lt_add_one _
      have huHi : 8 * (N : ℝ) * α₀ + 2 / |a₂ - a₁| - 1 < (uHi : ℝ) := Int.sub_one_lt_floor _
      have h1_le : 1 ≤ 1 / |a₂ - a₁| := (one_le_div hda_pos).mpr hda_le1
      have h4_lt : 4 * (1 / |a₂ - a₁|) - 1 < (uHi : ℝ) + 1 - (uLo : ℝ) := by
        rw [show 4 * (1 / |a₂ - a₁|) = 2 / |a₂ - a₁| + 2 / |a₂ - a₁| by ring]
        linarith
      rw [show 3 / |a₂ - a₁| = 3 * (1 / |a₂ - a₁|) by ring]
      linarith
    have hnonneg : 0 ≤ uHi + 1 - uLo := by
      have hpos : (0 : ℝ) ≤ (uHi + 1 - uLo : ℝ) := le_trans (by positivity) hwidth
      exact_mod_cast hpos
    have htoNat : ((uHi + 1 - uLo).toNat : ℝ) = (uHi + 1 - uLo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [htoNat]
    exact_mod_cast hwidth
  exact hIcc_lb.trans (by exact_mod_cast hcard_le)

private lemma card_lineParams_hitting_pair_ge {N : ℕ} (hN : 1 ≤ N) {q₁ q₂ : Fin (N ^ 2)}
    (hne : q₁ ≠ q₂) :
    3 / dist (idxCenter N q₁) (idxCenter N q₂) ≤
      (((lineParams N).filter fun L ↦ q₁ ∈ lineTube N L ∧ q₂ ∈ lineTube N L).card : ℝ) := by
  have hp_ne : gridEquiv N q₁ ≠ gridEquiv N q₂ := fun h ↦ hne ((gridEquiv N).injective h)
  have hu1 := idxCenter_mem_unit N q₁
  have hu2 := idxCenter_mem_unit N q₂
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases haxis : |idxCenter N q₂ 1 - idxCenter N q₁ 1| ≤ |idxCenter N q₂ 0 - idxCenter N q₁ 0|
  · have hq0 : (gridEquiv N q₁).1 ≠ (gridEquiv N q₂).1 := by
      intro h0
      have h1 : (gridEquiv N q₁).2 ≠ (gridEquiv N q₂).2 := fun h2 ↦ hp_ne (Prod.ext h0 h2)
      have hzero : |idxCenter N q₂ 0 - idxCenter N q₁ 0| = 0 := by
        dsimp only [idxCenter]
        rw [gridSquareCenter_apply_zero, gridSquareCenter_apply_zero, h0, sub_self, abs_zero]
      have hge := (abs_idxCenter_sub_ge_inv (q₁ := q₁) (q₂ := q₂)).2 h1
      rw [abs_sub_comm] at haxis
      linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
    have hda_lb : 1 / (N : ℝ) ≤ |idxCenter N q₂ 0 - idxCenter N q₁ 0| := by
      rw [abs_sub_comm]
      exact (abs_idxCenter_sub_ge_inv (q₁ := q₁) (q₂ := q₂)).1 hq0
    have hcnt := pair_tube_count_axis hN false q₁ q₂
      (idxCenter N q₁ 0) (idxCenter N q₁ 1) (idxCenter N q₂ 0) (idxCenter N q₂ 1)
      ⟨hu1.1, hu1.2.1⟩ ⟨hu1.2.2.1, hu1.2.2.2⟩ ⟨hu2.1, hu2.2.1⟩ hda_lb haxis
      (fun u v h ↦ mem_lineTube_of_eval false u v q₁ (by simpa using h))
      (fun u v h ↦ mem_lineTube_of_eval false u v q₂ (by simpa using h))
    have hd_ge :
        |idxCenter N q₂ 0 - idxCenter N q₁ 0| ≤ dist (idxCenter N q₁) (idxCenter N q₂) := by
      rw [abs_sub_comm]
      exact abs_coord_le_dist _ _ 0
    have hda_pos : 0 < |idxCenter N q₂ 0 - idxCenter N q₁ 0| :=
      lt_of_lt_of_le (by positivity) hda_lb
    exact (div_le_div_of_nonneg_left (by norm_num) hda_pos hd_ge).trans hcnt
  · have haxis' : |idxCenter N q₂ 0 - idxCenter N q₁ 0| ≤ |idxCenter N q₂ 1 - idxCenter N q₁ 1| :=
      le_of_not_ge haxis
    have hq1 : (gridEquiv N q₁).2 ≠ (gridEquiv N q₂).2 := by
      intro h1
      have h0 : (gridEquiv N q₁).1 ≠ (gridEquiv N q₂).1 := fun h0 ↦ hp_ne (Prod.ext h0 h1)
      have hzero : |idxCenter N q₂ 1 - idxCenter N q₁ 1| = 0 := by
        dsimp only [idxCenter]
        rw [gridSquareCenter_apply_one, gridSquareCenter_apply_one, h1, sub_self, abs_zero]
      have hge := (abs_idxCenter_sub_ge_inv (q₁ := q₁) (q₂ := q₂)).1 h0
      rw [abs_sub_comm] at haxis'
      linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
    have hda_lb : 1 / (N : ℝ) ≤ |idxCenter N q₂ 1 - idxCenter N q₁ 1| := by
      rw [abs_sub_comm]
      exact (abs_idxCenter_sub_ge_inv (q₁ := q₁) (q₂ := q₂)).2 hq1
    have hcnt := pair_tube_count_axis hN true q₁ q₂
      (idxCenter N q₁ 1) (idxCenter N q₁ 0) (idxCenter N q₂ 1) (idxCenter N q₂ 0)
      ⟨hu1.2.2.1, hu1.2.2.2⟩ ⟨hu1.1, hu1.2.1⟩ ⟨hu2.2.2.1, hu2.2.2.2⟩ hda_lb haxis'
      (fun u v h ↦ mem_lineTube_of_eval true u v q₁ (by simpa using h))
      (fun u v h ↦ mem_lineTube_of_eval true u v q₂ (by simpa using h))
    have hd_ge :
        |idxCenter N q₂ 1 - idxCenter N q₁ 1| ≤ dist (idxCenter N q₁) (idxCenter N q₂) := by
      rw [abs_sub_comm]
      exact abs_coord_le_dist _ _ 1
    have hda_pos : 0 < |idxCenter N q₂ 1 - idxCenter N q₁ 1| :=
      lt_of_lt_of_le (by positivity) hda_lb
    exact (div_le_div_of_nonneg_left (by norm_num) hda_pos hd_ge).trans hcnt

/-! ### Step 4: Ball-covering tube lower bound -/

/-- Logarithmic tube-intersection lower bound under scale-by-scale ball covering: for every
`C₀ > 0`, there exist a constant `c > 0` and a threshold `N₀ ≥ 2` such that for all `N ≥ N₀` and
every `N`-element collection `S'` of grid squares satisfying `HasRadiusCoveringBound N S' C₀`, there
exists a tube `T ∈ tubeFamily N` intersecting `S'` in at least `c * Real.log N` squares. -/
theorem adRegular_exists_tube_inter_ge_log (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ S' : Finset (Fin (N ^ 2)), S'.card = N → HasRadiusCoveringBound N S' C₀ →
        ∃ T ∈ tubeFamily N, c * Real.log (N : ℝ) ≤ ((T ∩ S').card : ℝ) := by
  let C₁ : ℝ := max C₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₀_le : C₀ ≤ C₁ := le_max_left C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 1 / (2240 * C₁ * Real.log 2)
  have hc : 0 < c := by positivity
  let N₀ : ℕ := max 2 (Nat.ceil ((4 * C₁) ^ 2))
  have hN₀ : 2 ≤ N₀ := le_max_left 2 _
  refine ⟨c, hc, N₀, hN₀, fun N hN S' hS' hcov ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀.trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_sq : (4 * C₁) ^ 2 ≤ (N : ℝ) := by
    have hceil : Nat.ceil ((4 * C₁) ^ 2) ≤ N := (le_max_right 2 _).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hsum_inv := sum_inv_dist_offDiag_ge hN1 hS' hC₁ hN_sq (hcov.mono hC₀_le)
  let R : Fin (N ^ 2) → ℕ := fun q₁ ↦
    ∑ q₂ ∈ S'.erase q₁,
      ((lineParams N).filter fun L ↦ q₁ ∈ lineTube N L ∧ q₂ ∈ lineTube N L).card
  have hsum_R : 3 * (1 / (16 * C₁ * Real.log 2) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) ≤
      ∑ q₁ ∈ S', (R q₁ : ℝ) := by
    have hoff_eq : (∑ p ∈ S'.offDiag, 1 / dist (idxCenter N p.1) (idxCenter N p.2)) =
        ∑ q₁ ∈ S', ∑ q₂ ∈ S'.erase q₁, 1 / dist (idxCenter N q₁) (idxCenter N q₂) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p hp
        obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
        exact Finset.mem_sigma.mpr ⟨h1, Finset.mem_erase.mpr ⟨hne.symm, h2⟩⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨q₁, q₂⟩ hq
        obtain ⟨hq1, hq2e⟩ := Finset.mem_sigma.mp hq
        obtain ⟨hne, hq2⟩ := Finset.mem_erase.mp hq2e
        exact ⟨(q₁, q₂), Finset.mem_offDiag.mpr ⟨hq1, hq2, hne.symm⟩, rfl⟩
    calc 3 * (1 / (16 * C₁ * Real.log 2) * (N : ℝ) ^ 2 * Real.log (N : ℝ))
        ≤ 3 * ∑ p ∈ S'.offDiag, 1 / dist (idxCenter N p.1) (idxCenter N p.2) :=
          mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
      _ = ∑ q₁ ∈ S', ∑ q₂ ∈ S'.erase q₁, 3 / dist (idxCenter N q₁) (idxCenter N q₂) := by
          rw [hoff_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ ↦ by ring
      _ ≤ ∑ q₁ ∈ S', (R q₁ : ℝ) := by
          refine Finset.sum_le_sum fun q₁ _ ↦ ?_
          push_cast [R]
          exact Finset.sum_le_sum fun q₂ hq₂ ↦
            card_lineParams_hitting_pair_ge hN1 (Finset.mem_erase.mp hq₂).1.symm
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (hS'.symm ▸ hN1)
  have hex_q₁ : ∃ q₁ ∈ S',
      3 * (1 / (16 * C₁ * Real.log 2) * (N : ℝ) * Real.log (N : ℝ)) ≤ (R q₁ : ℝ) := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hS'ne hlt
    have hrhs_eq : (∑ _q₁ ∈ S', 3 * (1 / (16 * C₁ * Real.log 2) * (N : ℝ) * Real.log (N : ℝ))) =
        3 * (1 / (16 * C₁ * Real.log 2) * (N : ℝ) ^ 2 * Real.log (N : ℝ)) := by
      simp [Finset.sum_const, hS']
      ring
    linarith
  obtain ⟨q₁, _, hRq₁⟩ := hex_q₁
  let ℒ₁ := (lineParams N).filter fun L ↦ q₁ ∈ lineTube N L
  have hR_le_sum : (R q₁ : ℝ) ≤ ∑ L ∈ ℒ₁, ((lineTube N L ∩ S').card : ℝ) := by
    have hcomm : R q₁ = ∑ L ∈ ℒ₁, (lineTube N L ∩ S'.erase q₁).card := by
      dsimp only [R]
      have hterm : ∀ q₂ ∈ S'.erase q₁,
          ((lineParams N).filter fun L ↦ q₁ ∈ lineTube N L ∧ q₂ ∈ lineTube N L).card =
            ∑ L ∈ ℒ₁, (if q₂ ∈ lineTube N L then 1 else 0) := by
        intro q₂ _
        have heq : ((lineParams N).filter fun L ↦ q₁ ∈ lineTube N L ∧ q₂ ∈ lineTube N L) =
            ℒ₁.filter fun L ↦ q₂ ∈ lineTube N L := by
          ext L
          simp only [ℒ₁, Finset.mem_filter, and_assoc]
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      have heq2 : lineTube N L ∩ S'.erase q₁ =
          (S'.erase q₁).filter (fun q₂ ↦ q₂ ∈ lineTube N L) := by
        ext q₂
        simp [Finset.mem_inter, Finset.mem_filter, and_comm]
      rw [heq2, Finset.card_filter]
    have hnat : R q₁ ≤ ∑ L ∈ ℒ₁, (lineTube N L ∩ S').card := by
      rw [hcomm]
      exact Finset.sum_le_sum fun L _ ↦ Finset.card_le_card
        (Finset.inter_subset_inter Finset.Subset.rfl (Finset.erase_subset q₁ S'))
    exact_mod_cast hnat
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hRq₁_pos : 0 < (R q₁ : ℝ) :=
    lt_of_lt_of_le (by positivity) hRq₁
  have hℒ₁_ne : ℒ₁.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hR_le_sum
    linarith
  have hℒ₁_card : (ℒ₁.card : ℝ) ≤ 420 * (N : ℝ) := by
    exact_mod_cast card_lineParams_hitting_square_le hN1 q₁
  have hex_L : ∃ L ∈ ℒ₁, c * Real.log (N : ℝ) ≤ ((lineTube N L ∩ S').card : ℝ) := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hℒ₁_ne hlt
    have hrhs_le : ∑ _L ∈ ℒ₁, c * Real.log (N : ℝ) ≤
        420 * (N : ℝ) * (c * Real.log (N : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hℒ₁_card (by positivity)
    have hcalc : 420 * (N : ℝ) * (c * Real.log (N : ℝ)) =
        3 * (1 / (16 * C₁ * Real.log 2) * (N : ℝ) * Real.log (N : ℝ)) := by
      dsimp only [c]; field_simp; ring
    linarith
  obtain ⟨L, _, hL_bound⟩ := hex_L
  exact ⟨lineTube N L, tubeOfSegment_mem_tubeFamily N (lineSegA N L) (lineSegB N L), hL_bound⟩

/-- Logarithmic tube-intersection lower bound for AD-regular $N$-sets: every AD-regular $N$-set
`S'` with parameter `c₁ > 0` meets some tube `T ∈ tubeFamily N` in at least `c * Real.log N`
squares for sufficiently large `N`. -/
theorem isADRegular_exists_tube_inter_ge_log (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ S' : Finset (Fin (N ^ 2)), S'.card = N → IsADRegular N S' c₁ →
        ∃ T ∈ tubeFamily N, c * Real.log (N : ℝ) ≤ ((T ∩ S').card : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀, hthm⟩ :=
    adRegular_exists_tube_inter_ge_log (max 160 (160 / c₁)) (by positivity)
  refine ⟨c, hc, N₀, hN₀, fun N hN S' hS' hreg ↦ ?_⟩
  exact hthm N hN S' hS' (hasRadiusCoveringBound_of_adRegular hc₁ hS'.le hreg)

/-- Non-vacuity witness for `IsADRegular` and `HasRadiusCoveringBound`: for every `N ≥ 1`, a
horizontal row of `N` grid squares is AD-regular with parameter `1` and satisfies
`HasRadiusCoveringBound N S' 160`. -/
theorem exists_isADRegular_and_hasRadiusCoveringBound (N : ℕ) (hN : 1 ≤ N) :
    ∃ S' : Finset (Fin (N ^ 2)), S'.card = N ∧
      IsADRegular N S' 1 ∧ HasRadiusCoveringBound N S' 160 := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let j₀ : Fin N := ⟨0, hN⟩
  let f : Fin N → Fin (N ^ 2) := fun i ↦ (gridEquiv N).symm (i, j₀)
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    (Prod.ext_iff.mp ((gridEquiv N).symm.injective h)).1
  let S' : Finset (Fin (N ^ 2)) := Finset.univ.image f
  have hS'_card : S'.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hreg : IsADRegular N S' 1 := by
    intro q hq r hr1 hr2
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hq
    let k : ℕ := Nat.ceil (r * (N : ℝ)) - 1
    have hrN1 : 1 ≤ r * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hr1 hNpos.le
      rwa [one_div_mul_cancel hNpos.ne'] at this
    have hceil_pos : 1 ≤ Nat.ceil (r * (N : ℝ)) :=
      Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hrN1)
    have hk_add : k + 1 = Nat.ceil (r * (N : ℝ)) := Nat.sub_add_cancel hceil_pos
    have hk_lt : (k : ℝ) < r * (N : ℝ) := by
      have h1 : (Nat.ceil (r * (N : ℝ)) : ℝ) < r * (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have h2 : ((k : ℝ) + 1) = (Nat.ceil (r * (N : ℝ)) : ℝ) := by exact_mod_cast hk_add
      linarith
    have hrN_le : r * (N : ℝ) ≤ (k : ℝ) + 1 := by
      have h1 : r * (N : ℝ) ≤ (Nat.ceil (r * (N : ℝ)) : ℝ) := Nat.le_ceil _
      have h2 : ((k : ℝ) + 1) = (Nat.ceil (r * (N : ℝ)) : ℝ) := by exact_mod_cast hk_add
      linarith
    let lo : ℕ := i₀.val - k
    let hi : ℕ := min (N - 1) (i₀.val + k)
    let I : Finset ℕ := Finset.Icc lo hi
    let g : ℕ → Fin (N ^ 2) := fun i ↦ f ⟨min i (N - 1), by omega⟩
    have hg_inj : (I : Set ℕ).InjOn g := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ ≤ N - 1 := (Finset.mem_Icc.mp hi₁).2.trans (min_le_left _ _)
      have h2 : i₂ ≤ N - 1 := (Finset.mem_Icc.mp hi₂).2.trans (min_le_left _ _)
      have hfin := congrArg Fin.val (hf_inj heq)
      dsimp only at hfin
      omega
    have hg_sub : I.image g ⊆ S'.filter (fun p ↦
        (gridSquareIdx N p ∩ Metric.thickening r (gridSquareIdx N (f i₀))).Nonempty) := by
      intro p hp
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hp
      have hi_lo : lo ≤ i := (Finset.mem_Icc.mp hiI).1
      have hi_hi : i ≤ hi := (Finset.mem_Icc.mp hiI).2
      have hi_le : i ≤ N - 1 := hi_hi.trans (min_le_left _ _)
      have hi_ub : i ≤ i₀.val + k := hi_hi.trans (min_le_right _ _)
      have hpS' : g i ∈ S' :=
        Finset.mem_image.mpr ⟨⟨min i (N - 1), by omega⟩, Finset.mem_univ _, rfl⟩
      refine Finset.mem_filter.mpr
        ⟨hpS', idxCenter N (g i), idxCenter_mem_gridSquareIdx N (g i), ?_⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨idxCenter N (f i₀), idxCenter_mem_gridSquareIdx N (f i₀), ?_⟩
      have hmin_eq : min i (N - 1) = i := min_eq_left hi_le
      have h0_eq : idxCenter N (g i) 0 - idxCenter N (f i₀) 0 =
          ((i : ℝ) - (i₀.val : ℝ)) / N := by
        dsimp only [idxCenter, g, f]
        rw [gridSquareCenter_apply_zero, gridSquareCenter_apply_zero, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        dsimp only
        rw [hmin_eq]
        ring
      have h1_eq : idxCenter N (g i) 1 - idxCenter N (f i₀) 1 = 0 := by
        dsimp only [idxCenter, g, f]
        rw [gridSquareCenter_apply_one, gridSquareCenter_apply_one, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        ring
      have habs_diff : |((i : ℝ) - (i₀.val : ℝ))| ≤ (k : ℝ) := by
        have hk1 : (i₀.val : ℝ) - (k : ℝ) ≤ i := by
          have : i₀.val ≤ i + k := by dsimp [lo] at hi_lo; omega
          have hnat : (i₀.val : ℝ) ≤ (i : ℝ) + k := by exact_mod_cast this
          linarith
        have hk2 : (i : ℝ) ≤ (i₀.val : ℝ) + k := by exact_mod_cast hi_ub
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hd_lt : |idxCenter N (g i) 0 - idxCenter N (f i₀) 0| < r := by
        rw [h0_eq, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
        exact habs_diff.trans_lt hk_lt
      have hdist_eq : dist (idxCenter N (g i)) (idxCenter N (f i₀)) =
          |idxCenter N (g i) 0 - idxCenter N (f i₀) 0| := by
        have hsq : dist (idxCenter N (g i)) (idxCenter N (f i₀)) ^ 2 =
            |idxCenter N (g i) 0 - idxCenter N (f i₀) 0| ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h1_eq,
            abs_zero, sq_abs]
          ring
        rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (abs_nonneg _)]
      exact hdist_eq ▸ hd_lt
    have hI_lb : 1 * r * (N : ℝ) ≤ (I.card : ℝ) := by
      have hcard_eq : I.card = hi + 1 - lo := Nat.card_Icc lo hi
      by_cases h1 : N - 1 ≤ i₀.val + k <;> by_cases h2 : i₀.val ≤ k
      · have hN_eq : I.card = N := by
          rw [hcard_eq]
          dsimp only [lo, hi]
          omega
        rw [hN_eq]
        nlinarith
      · have hle : k + 1 ≤ I.card := by
          rw [hcard_eq]
          have : i₀.val ≤ N - 1 := Nat.le_pred_of_lt i₀.isLt
          dsimp only [lo, hi]
          omega
        have hle_r : (k : ℝ) + 1 ≤ (I.card : ℝ) := by exact_mod_cast hle
        linarith
      · have hle : k + 1 ≤ I.card := by
          rw [hcard_eq]
          dsimp only [lo, hi]
          omega
        have hle_r : (k : ℝ) + 1 ≤ (I.card : ℝ) := by exact_mod_cast hle
        linarith
      · have hle : k + 1 ≤ I.card := by
          rw [hcard_eq]
          dsimp only [lo, hi]
          omega
        have hle_r : (k : ℝ) + 1 ≤ (I.card : ℝ) := by exact_mod_cast hle
        linarith
    have hcard_trans : I.card ≤ (S'.filter (fun p ↦
        (gridSquareIdx N p ∩ Metric.thickening r (gridSquareIdx N (f i₀))).Nonempty)).card := by
      rw [← Finset.card_image_of_injOn hg_inj]
      exact Finset.card_le_card hg_sub
    exact hI_lb.trans (by exact_mod_cast hcard_trans)
  have hcov : HasRadiusCoveringBound N S' 160 := by
    have hraw := hasRadiusCoveringBound_of_adRegular one_pos hS'_card.le hreg
    simpa [div_one] using hraw
  exact ⟨S', hS'_card, hreg, hcov⟩

end Papers.arxiv_2403_10678
