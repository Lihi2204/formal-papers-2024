module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. N. Mikhailov, "Gromov-Hausdorff
   distances between normed spaces", arXiv:2407.01388, https://arxiv.org/abs/2407.01388v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_01388/README.md.
-/

public import Papers.arxiv_2407_01388.FiniteDimensional
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Metric Imbalance and Infinite-Distance Rigidity for Finite-Dimensional Normed Spaces

This module formalizes Section 4 ("Metric imbalance") of I. N. Mikhailov,
*"Gromov--Hausdorff distances between normed spaces"* (`arXiv:2407.01388`), in Lean with standard
axioms.

## Main declarations

- Triple distance ratio deviation:
  `Papers.arxiv_2407_01388.distRatioDev`,
  `Papers.arxiv_2407_01388.distRatioDev_def`,
  `Papers.arxiv_2407_01388.distRatioDev_nonneg`,
  `Papers.arxiv_2407_01388.distRatioDev_sub_right`,
  `Papers.arxiv_2407_01388.distRatioDev_smul`,
  `Papers.arxiv_2407_01388.distRatioDev_eq_zero_iff`.
- Uniform distance-ratio lower bound above equilateral dimension:
  `Papers.arxiv_2407_01388.two_le_natEquilateralDim_of_nontrivial`,
  `Papers.arxiv_2407_01388.exists_pos_distRatioDev_ge_of_gt_equilateralDim`.
- Metric imbalance and comparison with separation radii:
  `Papers.arxiv_2407_01388.metricImbalanceSet`,
  `Papers.arxiv_2407_01388.metricImbalance`,
  `Papers.arxiv_2407_01388.metricImbalance_nonneg`,
  `Papers.arxiv_2407_01388.metricImbalance_mono`,
  `Papers.arxiv_2407_01388.metricImbalance_pos_of_gt_equilateralDim`,
  `Papers.arxiv_2407_01388.sepRadius_sub_one_le_metricImbalance_and_le_two_mul_sepRadius_add_one`,
  `Papers.arxiv_2407_01388.metricImbalance_bounds`,
  `Papers.arxiv_2407_01388.tendsto_sepRadius_atTop`,
  `Papers.arxiv_2407_01388.tendsto_metricImbalance_atTop`.
- Gromov–Hausdorff lower bound from large equilateral subsets and general rigidity:
  `Papers.arxiv_2407_01388.ghEDist_lower_bound_of_equilateral_finset`,
  `Papers.arxiv_2407_01388.ghDist_lower_bound_of_equilateral_finset`,
  `Papers.arxiv_2407_01388.tendsto_mul_metricImbalance_div_two_add`,
  `Papers.arxiv_2407_01388.eventually_ghEDist_ge_quarter_diam`,
  `Papers.arxiv_2407_01388.nonempty_isometryEquiv_of_ghEDist_lt_top`,
  `Papers.arxiv_2407_01388.nonempty_isometryEquiv_of_ghEDist_lt_top_left`,
  `Papers.arxiv_2407_01388.ghEDist_eq_top_of_not_isometryEquiv`,
  `Papers.arxiv_2407_01388.ghEDist_lt_top_iff_nonempty_isometryEquiv`,
  `Papers.arxiv_2407_01388.ghEDist_cover_eq_top_of_not_isometryEquiv`.
- Domain-sharpness witnesses for $m \in \{1, 2\}$ and $\dim V = 0$, plus infinite-dimensional
  benchmarks:
  `Papers.arxiv_2407_01388.metricImbalanceSet_real_eq_empty_of_lt_three`,
  `Papers.arxiv_2407_01388.sSup_toEReal_metricImbalanceSet_real_lt`,
  `Papers.arxiv_2407_01388.sSup_toEReal_metricImbalanceSet_punit_eq_top`,
  `Papers.arxiv_2407_01388.ghEDist_boundedContinuous_euclideanSpace_eq_top`,
  `Papers.arxiv_2407_01388.ghEDist_lp_two_euclideanSpace_eq_top`.

## Source correspondence

In `main.tex` (Section 4, lines 222–293):
- Definition of $\varphi(x, y, z)$ (line 231): `distRatioDev`.
- Theorem `\label{theorem: first_ineq_normed}` (lines 229–241):
  `exists_pos_distRatioDev_ge_of_gt_equilateralDim`.
- Metric imbalance $c_m(V)$ (lines 243–244): `metricImbalanceSet`, `metricImbalance`,
  `metricImbalance_mono`, `metricImbalance_pos_of_gt_equilateralDim`.
- Theorem `\label{theorem: nicequantity}` (lines 246–264):
  `sepRadius_sub_one_le_metricImbalance_and_le_two_mul_sepRadius_add_one`, `metricImbalance_bounds`.
- Corollary `\label{theorem: bigsetsinfinitebehaviour}` (lines 267–273):
  `tendsto_sepRadius_atTop`, `tendsto_metricImbalance_atTop`.
- Theorem `\label{theorem: second_ineq}` (lines 275–281):
  `ghEDist_lower_bound_of_equilateral_finset`, `ghDist_lower_bound_of_equilateral_finset`.
- Asymptotic remark (line 283):
  `tendsto_mul_metricImbalance_div_two_add`, `eventually_ghEDist_ge_quarter_diam`.
- Theorem `\label{theorem: general}` (lines 286–292):
  `nonempty_isometryEquiv_of_ghEDist_lt_top`, `nonempty_isometryEquiv_of_ghEDist_lt_top_left`,
  `ghEDist_eq_top_of_not_isometryEquiv`, `ghEDist_lt_top_iff_nonempty_isometryEquiv`,
  `ghEDist_cover_eq_top_of_not_isometryEquiv`.

## Formalization Notes

None in Section 4 (`[Nontrivial V]` and `3 ≤ m` make explicit the standard non-degeneracy and
triple-index domain guards ensuring that the real infimum `sepRadius V m` and real supremum
`metricImbalance V m` are taken over nonempty bounded sets; all main rigidity theorems in this
section hold unconditionally for arbitrary finite-dimensional `Y`, including `dim Y = 0`).
-/

@[expose] public section

open Filter PaperLib Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2407_01388

/-! ### Triple Distance Ratio Deviation -/

section DistRatioDev

/-- Triple distance ratio deviation
$\varphi(x, y, z) = \left|\frac{\mathrm{dist}(x, z)}{\mathrm{dist}(y, z)} - 1\right|$
for points $x, y, z$ in a pseudometric space. -/
noncomputable def distRatioDev {X : Type*} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  |dist x z / dist y z - 1|

/-- Equational unfolding of `distRatioDev`. -/
theorem distRatioDev_def {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    distRatioDev x y z = |dist x z / dist y z - 1| :=
  rfl

/-- `distRatioDev` is always nonnegative. -/
theorem distRatioDev_nonneg {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    0 ≤ distRatioDev x y z :=
  abs_nonneg _

/-- Characterization of `distRatioDev x y z = 0` when `dist y z ≠ 0`. -/
theorem distRatioDev_eq_zero_iff_of_dist_ne_zero {X : Type*} [PseudoMetricSpace X]
    {x y z : X} (hyz : dist y z ≠ 0) :
    distRatioDev x y z = 0 ↔ dist x z = dist y z := by
  simp only [distRatioDev_def, abs_eq_zero, sub_eq_zero, div_eq_one_iff_eq hyz]

/-- In a metric space, when `y ≠ z`, `distRatioDev x y z = 0` if and only if
`dist x z = dist y z`. -/
theorem distRatioDev_eq_zero_iff {X : Type*} [MetricSpace X] {x y z : X} (hyz : y ≠ z) :
    distRatioDev x y z = 0 ↔ dist x z = dist y z :=
  distRatioDev_eq_zero_iff_of_dist_ne_zero (dist_ne_zero.mpr hyz)

/-- Translation invariance of `distRatioDev` under right subtraction in a seminormed group. -/
@[simp]
theorem distRatioDev_sub_right {V : Type*} [SeminormedAddCommGroup V] (x y z w : V) :
    distRatioDev (x - w) (y - w) (z - w) = distRatioDev x y z := by
  simp [distRatioDev_def]

/-- Translation invariance of `distRatioDev` under right addition in a seminormed group. -/
@[simp]
theorem distRatioDev_add_right {V : Type*} [SeminormedAddCommGroup V] (x y z w : V) :
    distRatioDev (x + w) (y + w) (z + w) = distRatioDev x y z := by
  simp [distRatioDev_def]

/-- Positive homothety invariance of `distRatioDev` in a real seminormed space. -/
@[simp]
theorem distRatioDev_smul {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} (hc : 0 < c) (x y z : V) :
    distRatioDev (c • x) (c • y) (c • z) = distRatioDev x y z := by
  simp only [distRatioDev_def, dist_smul₀, Real.norm_of_nonneg hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- Isometries preserve `distRatioDev`. -/
theorem distRatioDev_of_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (x y z : X) :
    distRatioDev (f x) (f y) (f z) = distRatioDev x y z := by
  simp [distRatioDev_def, hf.dist_eq]

end DistRatioDev

/-! ### Uniform Distance-Ratio Lower Bound Above Equilateral Dimension -/

section FirstInequality

/-- Every nontrivial finite-dimensional real normed space has equilateral dimension at least `2`.
-/
theorem two_le_natEquilateralDim_of_nontrivial
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] : 2 ≤ natEquilateralDim V := by
  classical
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let F : Finset V := {0, u}
  have hF_card : F.card = 2 := Finset.card_pair hu.symm
  have hF_eq : IsEquilateral (F : Set V) := by
    refine ⟨dist (0 : V) u, ?_⟩
    intro x hx y hy hxy
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact dist_comm _ _
    · exact absurd rfl hxy
  have hle := card_le_natEquilateralDim_of_lt_top
    (equilateralDim_lt_top_of_finiteDimensional V) hF_eq
  simpa only [hF_card] using hle

private lemma isEquilateral_range_of_pairwise_dist_eq
    {X : Type*} [PseudoMetricSpace X] {m : ℕ} (hm : 3 ≤ m) {w : Fin m → X}
    (hw : ∀ i j k : Fin m, i ≠ j → j ≠ k → k ≠ i → dist (w i) (w k) = dist (w j) (w k)) :
    IsEquilateral (Set.range w) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨dist (w i₀) (w i₁), ?_⟩
  have hi₀_eq : ∀ b : Fin m, b ≠ i₀ → dist (w i₀) (w b) = dist (w i₀) (w i₁) := by
    intro b hb
    by_cases hb1 : b = i₁
    · rw [hb1]
    · have h := hw b i₁ i₀ hb1 hi₀₁.symm hb.symm
      simpa only [dist_comm] using h
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  have hab : a ≠ b := fun h ↦ hne (congrArg w h)
  by_cases ha0 : a = i₀
  · rw [ha0]
    exact hi₀_eq b (ha0 ▸ hab.symm)
  · by_cases hb0 : b = i₀
    · rw [hb0, dist_comm]
      exact hi₀_eq a (hb0 ▸ hab)
    · have h := hw b i₀ a hb0 (Ne.symm ha0) hab
      rw [dist_comm (w a) (w b), h, dist_comm (w i₀) (w a)]
      rw [dist_comm (w a) (w i₀)]
      exact hi₀_eq a ha0

/-- Any `m`-point injective configuration in a finite-dimensional real normed space `V` with
`m > natEquilateralDim V` has a triple whose distance ratio deviates from `1` by at least a
uniform positive constant `c > 0` depending only on `V` and `m`. -/
theorem exists_pos_distRatioDev_ge_of_gt_equilateralDim
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (hm : natEquilateralDim V < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin m → V, Function.Injective v →
      ∃ i j k : Fin m, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ c ≤ distRatioDev (v i) (v j) (v k) := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have h1 : 1 ≤ natEquilateralDim V := one_le_natEquilateralDim_of_finiteDimensional V
    have hm2 : 2 ≤ m := by omega
    refine ⟨1, one_pos, fun v hv ↦ ?_⟩
    exfalso
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact h01 (hv (Subsingleton.elim _ _))
  · have h2 : 2 ≤ natEquilateralDim V := two_le_natEquilateralDim_of_nontrivial V
    have hm3 : 3 ≤ m := by omega
    by_contra hnot
    push Not at hnot
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 6)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
    have hε_le : ∀ n : ℕ, ε n ≤ 1 / 6 := fun n ↦ by
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 5 : ℕ) : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 5)
      refine h.congr fun n ↦ ?_
      dsimp only [ε]
      push_cast
      ring_nf
    choose v hv_inj hv_bound using fun n : ℕ ↦ hnot (ε n) (hε_pos n)
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let s : ℕ → ℝ := fun n ↦ dist (v n i₀) (v n i₁)
    have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ dist_pos.mpr ((hv_inj n).ne hi₀₁)
    let w : ℕ → Fin m → V := fun n i ↦ (s n)⁻¹ • (v n i - v n i₀)
    have hw_zero : ∀ n : ℕ, w n i₀ = 0 := fun n ↦ by simp [w]
    have hw_one : ∀ n : ℕ, ‖w n i₁‖ = 1 := fun n ↦ by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le), ← dist_eq_norm,
        dist_comm, inv_mul_cancel₀ (hs_pos n).ne']
    have hw_bound : ∀ n : ℕ, ∀ i j k : Fin m, i ≠ j → j ≠ k → k ≠ i →
        distRatioDev (w n i) (w n j) (w n k) < ε n := by
      intro n i j k hij hjk hki
      have hinv : distRatioDev (w n i) (w n j) (w n k) =
          distRatioDev (v n i) (v n j) (v n k) := by
        dsimp only [w]
        rw [distRatioDev_smul (inv_pos.mpr (hs_pos n)), distRatioDev_sub_right]
      rw [hinv]
      exact hv_bound n i j k hij hjk hki
    have hw_norm_sub_one : ∀ n : ℕ, ∀ i : Fin m, i ≠ i₀ → |‖w n i‖ - 1| ≤ ε n := by
      intro n i hi0
      by_cases hi1 : i = i₁
      · rw [hi1, hw_one n, sub_self, abs_zero]
        exact (hε_pos n).le
      · have hlt := hw_bound n i i₁ i₀ hi1 hi₀₁.symm hi0.symm
        have h1 : dist (w n i) (w n i₀) = ‖w n i‖ := by rw [hw_zero n, dist_zero_right]
        have h2 : dist (w n i₁) (w n i₀) = 1 := by
          rw [hw_zero n, dist_zero_right, hw_one n]
        rw [distRatioDev_def, h1, h2, div_one] at hlt
        exact hlt.le
    have hw_norm_le : ∀ n : ℕ, ∀ i : Fin m, ‖w n i‖ ≤ 2 := by
      intro n i
      by_cases hi0 : i = i₀
      · rw [hi0, hw_zero n, norm_zero]
        norm_num
      · have h1 := (abs_le.mp (hw_norm_sub_one n i hi0)).2
        linarith [hε_le n]
    have hw_dist_sub_one : ∀ n : ℕ, ∀ i j : Fin m, i ≠ j →
        |dist (w n i) (w n j) - 1| < 3 * ε n := by
      intro n i j hij
      by_cases hi0 : i = i₀
      · rw [hi0, hw_zero n, dist_zero_left]
        exact (hw_norm_sub_one n j (hi0 ▸ hij.symm)).trans_lt (by linarith [hε_pos n])
      · by_cases hj0 : j = i₀
        · rw [hj0, hw_zero n, dist_zero_right]
          exact (hw_norm_sub_one n i (hj0 ▸ hij)).trans_lt (by linarith [hε_pos n])
        · have hlt := hw_bound n j i₀ i hj0 (Ne.symm hi0) hij
          have h1 : dist (w n i₀) (w n i) = ‖w n i‖ := by rw [hw_zero n, dist_zero_left]
          have h2 : dist (w n j) (w n i) = dist (w n i) (w n j) := dist_comm _ _
          rw [distRatioDev_def, h1, h2] at hlt
          have hi_abs := hw_norm_sub_one n i hi0
          have hi_ge : 5 / 6 ≤ ‖w n i‖ := by linarith [(abs_le.mp hi_abs).1, hε_le n]
          have hi_le : ‖w n i‖ ≤ 1 + ε n := by linarith [(abs_le.mp hi_abs).2]
          have hi_pos : 0 < ‖w n i‖ := by linarith
          have hmul : |dist (w n i) (w n j) - ‖w n i‖| < ε n * ‖w n i‖ := by
            have heq : dist (w n i) (w n j) - ‖w n i‖ =
                (dist (w n i) (w n j) / ‖w n i‖ - 1) * ‖w n i‖ := by
              field_simp [hi_pos.ne']
            rw [heq, abs_mul, abs_of_pos hi_pos]
            exact mul_lt_mul_of_pos_right hlt hi_pos
          have hmul2 : ε n * ‖w n i‖ ≤ 2 * ε n := by
            have hlt2 : ‖w n i‖ ≤ 2 := hw_norm_le n i
            nlinarith [hε_pos n]
          have htri : |dist (w n i) (w n j) - 1| ≤
              |dist (w n i) (w n j) - ‖w n i‖| + |‖w n i‖ - 1| := by
            simpa only [sub_add_sub_cancel] using
              abs_add_le (dist (w n i) (w n j) - ‖w n i‖) (‖w n i‖ - 1)
          linarith
    have hw_dist_ge : ∀ n : ℕ, ∀ i j : Fin m, i ≠ j → (1 / 2 : ℝ) ≤ dist (w n i) (w n j) := by
      intro n i j hij
      have hlt := (abs_le.mp (hw_dist_sub_one n i j hij).le).1
      linarith [hε_le n]
    have hw_mem_ball : ∀ n : ℕ, w n ∈ Metric.closedBall (0 : Fin m → V) 2 := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr (hw_norm_le n)
    have _ : ProperSpace (Fin m → V) := FiniteDimensional.proper ℝ (Fin m → V)
    obtain ⟨wStar, -, φ, hφ, hwStar_lim⟩ :=
      tendsto_subseq_of_bounded Metric.isBounded_closedBall hw_mem_ball
    have hwStar_coord : ∀ i : Fin m,
        Filter.Tendsto (fun t ↦ w (φ t) i) Filter.atTop (nhds (wStar i)) := fun i ↦
      (continuous_apply i).continuousAt.tendsto.comp hwStar_lim
    have hwStar_dist_ge : ∀ i j : Fin m, i ≠ j → (1 / 2 : ℝ) ≤ dist (wStar i) (wStar j) := by
      intro i j hij
      have hdist_lim : Filter.Tendsto (fun t ↦ dist (w (φ t) i) (w (φ t) j))
          Filter.atTop (nhds (dist (wStar i) (wStar j))) :=
        (hwStar_coord i).dist (hwStar_coord j)
      exact ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun t ↦ hw_dist_ge (φ t) i j hij)
    have hwStar_inj : Function.Injective wStar := by
      intro i j hij
      by_contra hne
      have hd := hwStar_dist_ge i j hne
      rw [hij, dist_self] at hd
      linarith
    have hwStar_eq : ∀ i j k : Fin m, i ≠ j → j ≠ k → k ≠ i →
        dist (wStar i) (wStar k) = dist (wStar j) (wStar k) := by
      intro i j k hij hjk hki
      have hden_pos : 0 < dist (wStar j) (wStar k) :=
        lt_of_lt_of_le (by norm_num) (hwStar_dist_ge j k hjk)
      have hdiv_lim : Filter.Tendsto
          (fun t ↦ dist (w (φ t) i) (w (φ t) k) / dist (w (φ t) j) (w (φ t) k))
          Filter.atTop (nhds (dist (wStar i) (wStar k) / dist (wStar j) (wStar k))) :=
        ((hwStar_coord i).dist (hwStar_coord k)).div
          ((hwStar_coord j).dist (hwStar_coord k)) hden_pos.ne'
      have hratio_lim : Filter.Tendsto
          (fun t ↦ distRatioDev (w (φ t) i) (w (φ t) j) (w (φ t) k))
          Filter.atTop (nhds (distRatioDev (wStar i) (wStar j) (wStar k))) := by
        simpa only [distRatioDev_def] using (hdiv_lim.sub_const 1).abs
      have hεφ_lim : Filter.Tendsto (fun t ↦ ε (φ t)) Filter.atTop (nhds 0) :=
        hε_lim.comp hφ.tendsto_atTop
      have hle0 : distRatioDev (wStar i) (wStar j) (wStar k) ≤ 0 :=
        le_of_tendsto_of_tendsto' hratio_lim hεφ_lim fun t ↦
          (hw_bound (φ t) i j k hij hjk hki).le
      have heq0 : distRatioDev (wStar i) (wStar j) (wStar k) = 0 :=
        le_antisymm hle0 (distRatioDev_nonneg _ _ _)
      exact (distRatioDev_eq_zero_iff (hwStar_inj.ne hjk)).mp heq0
    have hEq_range : IsEquilateral (Set.range wStar) :=
      isEquilateral_range_of_pairwise_dist_eq hm3 hwStar_eq
    let F : Finset V := Finset.univ.image wStar
    have hF_eq : IsEquilateral (F : Set V) := by
      simpa only [F, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hEq_range
    have hF_card : F.card = m := by
      rw [Finset.card_image_of_injective _ hwStar_inj, Finset.card_fin]
    have hle := card_le_natEquilateralDim_of_lt_top
      (equilateralDim_lt_top_of_finiteDimensional V) hF_eq
    omega

end FirstInequality

/-! ### Metric Imbalance and Separation Radius Bounds -/

section MetricImbalance

/-- The set of uniform lower bounds on triple distance ratio deviations across all injective
`m`-point configurations in `V`. -/
def metricImbalanceSet (V : Type*) [PseudoMetricSpace V] (m : ℕ) : Set ℝ :=
  {c : ℝ | ∀ v : Fin m → V, Function.Injective v →
    ∃ i j k : Fin m, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ c ≤ distRatioDev (v i) (v j) (v k)}

/-- Equational unfolding of `metricImbalanceSet`. -/
theorem metricImbalanceSet_def (V : Type*) [PseudoMetricSpace V] (m : ℕ) :
    metricImbalanceSet V m =
      {c : ℝ | ∀ v : Fin m → V, Function.Injective v →
        ∃ i j k : Fin m, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ c ≤ distRatioDev (v i) (v j) (v k)} :=
  rfl

/-- Membership characterization for `metricImbalanceSet`. -/
@[simp, grind =]
theorem mem_metricImbalanceSet_iff {V : Type*} [PseudoMetricSpace V] {m : ℕ} {c : ℝ} :
    c ∈ metricImbalanceSet V m ↔
      ∀ v : Fin m → V, Function.Injective v →
        ∃ i j k : Fin m, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ c ≤ distRatioDev (v i) (v j) (v k) :=
  Iff.rfl

/-- Metric imbalance $c_m(V)$ of order `m` of a pseudometric space `V`. -/
noncomputable def metricImbalance (V : Type*) [PseudoMetricSpace V] (m : ℕ) : ℝ :=
  sSup (metricImbalanceSet V m)

/-- Equational unfolding of `metricImbalance`. -/
theorem metricImbalance_def (V : Type*) [PseudoMetricSpace V] (m : ℕ) :
    metricImbalance V m = sSup (metricImbalanceSet V m) :=
  rfl

/-- For `3 ≤ m`, `0` belongs to `metricImbalanceSet V m`. -/
theorem zero_mem_metricImbalanceSet (V : Type*) [PseudoMetricSpace V] {m : ℕ} (hm : 3 ≤ m) :
    (0 : ℝ) ∈ metricImbalanceSet V m := by
  intro v _
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_, distRatioDev_nonneg _ _ _⟩ <;>
    simp [Fin.ext_iff]

/-- For `3 ≤ m`, `metricImbalanceSet V m` is nonempty. -/
theorem nonempty_metricImbalanceSet (V : Type*) [PseudoMetricSpace V] {m : ℕ} (hm : 3 ≤ m) :
    (metricImbalanceSet V m).Nonempty :=
  ⟨0, zero_mem_metricImbalanceSet V hm⟩

/-- In any nontrivial real normed space, `metricImbalanceSet V m` is bounded above by `(m : ℝ) + 1`
for every `m : ℕ`. -/
theorem bddAbove_metricImbalanceSet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] (m : ℕ) : BddAbove (metricImbalanceSet V m) := by
  refine ⟨(m : ℝ) + 1, fun c hc ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let e : V := ‖u‖⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let v : Fin m → V := fun t ↦ (t.1 : ℝ) • e
  have hv_inj : Function.Injective v := by
    intro a b hab
    have hnorm : ‖((a.1 : ℝ) - (b.1 : ℝ)) • e‖ = 0 := by
      rw [sub_smul]
      change ‖v a - v b‖ = 0
      rw [hab, sub_self, norm_zero]
    rw [norm_smul, he_norm, mul_one, norm_eq_zero, sub_eq_zero] at hnorm
    exact Fin.ext (Nat.cast_injective hnorm)
  obtain ⟨i, j, k, -, hjk, -, hle⟩ := hc v hv_inj
  have hdist_eq : ∀ a b : Fin m, dist (v a) (v b) = |(a.1 : ℝ) - (b.1 : ℝ)| := fun a b ↦ by
    dsimp only [v]
    rw [dist_eq_norm, ← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
  have hjk_ge : (1 : ℝ) ≤ dist (v j) (v k) := by
    rw [hdist_eq j k]
    have hne : (j.1 : ℤ) ≠ (k.1 : ℤ) := fun h ↦ hjk (Fin.ext (Int.ofNat.inj h))
    have h1 : (1 : ℤ) ≤ |(j.1 : ℤ) - (k.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast h1
  have hik_le : dist (v i) (v k) ≤ m := by
    rw [hdist_eq i k, abs_le]
    have hi_lt : (i.1 : ℝ) < m := Nat.cast_lt.mpr i.2
    have hk_lt : (k.1 : ℝ) < m := Nat.cast_lt.mpr k.2
    have hi_nonneg : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
    have hk_nonneg : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    constructor <;> linarith
  have hratio_le : dist (v i) (v k) / dist (v j) (v k) ≤ m := by
    have hden_pos : 0 < dist (v j) (v k) := by linarith
    exact (div_le_iff₀ hden_pos).mpr
      (hik_le.trans (le_mul_of_one_le_right (Nat.cast_nonneg m) hjk_ge))
  have hdev_le : distRatioDev (v i) (v j) (v k) ≤ (m : ℝ) + 1 := by
    rw [distRatioDev_def, abs_le]
    have hratio_nonneg : 0 ≤ dist (v i) (v k) / dist (v j) (v k) :=
      div_nonneg dist_nonneg dist_nonneg
    constructor <;> linarith
  exact hle.trans hdev_le

/-- For `3 ≤ m`, `metricImbalance V m` is nonnegative. -/
theorem metricImbalance_nonneg (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m : ℕ} (hm : 3 ≤ m) : 0 ≤ metricImbalance V m :=
  le_csSup (bddAbove_metricImbalanceSet V m) (zero_mem_metricImbalanceSet V hm)

/-- Monotonicity of `metricImbalance V m` with respect to `m` (for `3 ≤ m₁`). -/
theorem metricImbalance_mono (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm : m₁ ≤ m₂) :
    metricImbalance V m₁ ≤ metricImbalance V m₂ := by
  refine csSup_le_csSup (bddAbove_metricImbalanceSet V m₂) (nonempty_metricImbalanceSet V hm₁) ?_
  intro c hc v hv
  have hv' : Function.Injective (v ∘ Fin.castLE hm) := hv.comp (Fin.castLE_injective hm)
  obtain ⟨i, j, k, hij, hjk, hki, hle⟩ := hc (v ∘ Fin.castLE hm) hv'
  refine ⟨Fin.castLE hm i, Fin.castLE hm j, Fin.castLE hm k,
    (Fin.castLE_injective hm).ne hij, (Fin.castLE_injective hm).ne hjk,
    (Fin.castLE_injective hm).ne hki, hle⟩

/-- In a nontrivial finite-dimensional real normed space, `0 < metricImbalance V m` whenever
`natEquilateralDim V < m`. -/
theorem metricImbalance_pos_of_gt_equilateralDim
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] {m : ℕ} (hm : natEquilateralDim V < m) :
    0 < metricImbalance V m := by
  obtain ⟨c, hc_pos, hc_mem⟩ := exists_pos_distRatioDev_ge_of_gt_equilateralDim V hm
  exact hc_pos.trans_le (le_csSup (bddAbove_metricImbalanceSet V m) hc_mem)

/-- Sharp comparison between metric imbalance $c_m(V)$ and separation radius $R_m(V)$ for
`3 ≤ m`: $R_m(V) - 1 \le c_m(V) \le 2 R_m(V) + 1$. -/
theorem sepRadius_sub_one_le_metricImbalance_and_le_two_mul_sepRadius_add_one
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {m : ℕ} (hm : 3 ≤ m) :
    sepRadius V m - 1 ≤ metricImbalance V m ∧
      metricImbalance V m ≤ 2 * sepRadius V m + 1 := by
  classical
  constructor
  · have hle : sepRadius V m ≤ metricImbalance V m + 1 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := metricImbalance V m + ε
      have ht_not_mem : t ∉ metricImbalanceSet V m := fun hmem ↦ by
        have hsup := le_csSup (bddAbove_metricImbalanceSet V m) hmem
        change t ≤ metricImbalance V m at hsup
        linarith
      rw [mem_metricImbalanceSet_iff] at ht_not_mem
      push Not at ht_not_mem
      obtain ⟨x, hx_inj, hx_bound⟩ := ht_not_mem
      let offPairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
      have hoff_ne : offPairs.Nonempty := by
        refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
        simp [offPairs, Fin.ext_iff]
      obtain ⟨⟨i₀, i₁⟩, hi₀₁_mem, hi₀₁_min⟩ :=
        offPairs.exists_min_image (fun p : Fin m × Fin m ↦ dist (x p.1) (x p.2)) hoff_ne
      have hi₀₁ : i₀ ≠ i₁ := (Finset.mem_filter.mp hi₀₁_mem).2
      let d : ℝ := dist (x i₀) (x i₁)
      have hd_pos : 0 < d := dist_pos.mpr (hx_inj.ne hi₀₁)
      have hd_min : ∀ i j : Fin m, i ≠ j → d ≤ dist (x i) (x j) := fun i j hij ↦
        hi₀₁_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      let z : Fin m → V := fun j ↦ d⁻¹ • (x j - x i₀)
      have hz_zero : z i₀ = 0 := by simp [z]
      have hz_one : ‖z i₁‖ = 1 := by
        dsimp only [z]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm,
          dist_comm, inv_mul_cancel₀ hd_pos.ne']
      have hz_sep : ∀ i j : Fin m, i ≠ j → 1 ≤ dist (z i) (z j) := fun i j hij ↦ by
        dsimp only [z]
        rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), dist_sub_right]
        have hle_d : d ≤ dist (x i) (x j) := hd_min i j hij
        calc
          (1 : ℝ) = d⁻¹ * d := (inv_mul_cancel₀ hd_pos.ne').symm
          _ ≤ d⁻¹ * dist (x i) (x j) := mul_le_mul_of_nonneg_left hle_d (inv_nonneg.mpr hd_pos.le)
      have hz_inj : Function.Injective z := fun i j hij ↦ by
        by_contra hne
        have h1 := hz_sep i j hne
        rw [hij, dist_self] at h1
        linarith
      have hz_bound : ∀ i j k : Fin m, i ≠ j → j ≠ k → k ≠ i →
          distRatioDev (z i) (z j) (z k) < t := by
        intro i j k hij hjk hki
        have hinv : distRatioDev (z i) (z j) (z k) = distRatioDev (x i) (x j) (x k) := by
          dsimp only [z]
          rw [distRatioDev_smul (inv_pos.mpr hd_pos), distRatioDev_sub_right]
        rw [hinv]
        exact hx_bound i j k hij hjk hki
      have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (metricImbalance_nonneg V hm) hε
      let P : Finset V := Finset.univ.image z
      have hP_card : P.card = m := by
        rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
      have hP_coe : (P : Set V) = Set.range z := by
        simp [P]
      have hP_ball : (P : Set V) ⊆ Metric.closedBall (0 : V) (t + 1) := by
        rw [hP_coe]
        rintro _ ⟨k, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hk0 : k = i₀
        · rw [hk0, hz_zero, norm_zero]
          linarith
        · by_cases hk1 : k = i₁
          · rw [hk1, hz_one]
            linarith
          · have hlt := hz_bound k i₁ i₀ hk1 hi₀₁.symm (Ne.symm hk0)
            have h1 : dist (z k) (z i₀) = ‖z k‖ := by rw [hz_zero, dist_zero_right]
            have h2 : dist (z i₁) (z i₀) = 1 := by rw [hz_zero, dist_zero_right, hz_one]
            rw [distRatioDev_def, h1, h2, div_one] at hlt
            linarith [(abs_lt.mp hlt).2]
      have hP_sep : Metric.IsSeparatedBy 1 (P : Set V) := by
        rw [hP_coe]
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact hz_sep i j fun h ↦ hne (congrArg z h)
      have hmem : t + 1 ∈ {r : ℝ | 0 < r ∧ ∃ Q : Finset V, Q.card = m ∧
          (Q : Set V) ⊆ Metric.closedBall (0 : V) r ∧ Metric.IsSeparatedBy 1 (Q : Set V)} :=
        ⟨by linarith, P, hP_card, hP_ball, hP_sep⟩
      have hcs := csInf_le (bddBelow_sepRadiusSet V m) hmem
      change sepRadius V m ≤ t + 1 at hcs
      linarith
    linarith
  · refine csSup_le (nonempty_metricImbalanceSet V hm) ?_
    intro c hc
    rcases le_or_gt c 1 with hc1 | hc1
    · linarith [sepRadius_nonneg V m]
    · have hc_le : (c + 1) / 2 ≤ sepRadius V m := by
        refine le_csInf (nonempty_sepRadiusSet V m) ?_
        rintro r ⟨_, P, hP_card, hP_ball, hP_sep⟩
        let e : Fin m ≃ P := (Fintype.equivFinOfCardEq (by simp [hP_card])).symm
        let a : Fin m → V := fun i ↦ (e i).1
        have ha_inj : Function.Injective a := fun i j hij ↦ e.injective (Subtype.ext hij)
        obtain ⟨i, j, k, -, hjk, hki, hc_dev⟩ := hc a ha_inj
        have hjk_ge : 1 ≤ dist (a j) (a k) := hP_sep (e j).2 (e k).2 (ha_inj.ne hjk)
        have hjk_pos : 0 < dist (a j) (a k) := by linarith
        have hratio_nonneg : 0 ≤ dist (a i) (a k) / dist (a j) (a k) :=
          div_nonneg dist_nonneg dist_nonneg
        have hratio_ge : c + 1 ≤ dist (a i) (a k) / dist (a j) (a k) := by
          rw [distRatioDev_def] at hc_dev
          rcases le_abs.mp hc_dev with hpos | hneg
          · linarith
          · exfalso; linarith
        have hik_ge : c + 1 ≤ dist (a i) (a k) := by
          have hmul : (c + 1) * dist (a j) (a k) ≤ dist (a i) (a k) :=
            (le_div_iff₀ hjk_pos).mp hratio_ge
          have hc1_nonneg : 0 ≤ c + 1 := by linarith
          linarith [le_mul_of_one_le_right hc1_nonneg hjk_ge]
        have hi_ball : dist (a i) 0 ≤ r := Metric.mem_closedBall.mp (hP_ball (e i).2)
        have hk_ball : dist (a k) 0 ≤ r := Metric.mem_closedBall.mp (hP_ball (e k).2)
        have hik_le : dist (a i) (a k) ≤ 2 * r := by
          have htri := dist_triangle (a i) 0 (a k)
          rw [dist_comm 0 (a k)] at htri
          linarith
        linarith
      linarith

/-- Comparison between metric imbalance $c_m(V)$ and separation radius $R_m(V)$ for `3 ≤ m`:
$R_m(V) - 2 \le c_m(V) \le 2 R_m(V) + 1$. -/
theorem metricImbalance_bounds
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {m : ℕ} (hm : 3 ≤ m) :
    sepRadius V m - 2 ≤ metricImbalance V m ∧
      metricImbalance V m ≤ 2 * sepRadius V m + 1 := by
  have h := sepRadius_sub_one_le_metricImbalance_and_le_two_mul_sepRadius_add_one V hm
  exact ⟨by linarith [h.1], h.2⟩

end MetricImbalance

/-! ### Boundary Witnesses for `m < 3` and Zero-Dimensional Spaces -/

section BoundaryWitnesses

/-- On `V = ℝ`, for `m < 3`, `metricImbalanceSet ℝ m` is empty because injective tuples of size
`m < 3` exist while pairwise distinct triples do not. -/
theorem metricImbalanceSet_real_eq_empty_of_lt_three {m : ℕ} (hm : m < 3) :
    metricImbalanceSet ℝ m = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false, mem_metricImbalanceSet_iff]
  intro hc
  let v : Fin m → ℝ := fun i ↦ (i.1 : ℝ)
  have hv_inj : Function.Injective v := fun i j hij ↦
    Fin.ext (Nat.cast_injective hij)
  obtain ⟨i, j, k, hij, hjk, hki, _⟩ := hc v hv_inj
  have hi : i.1 < 3 := lt_trans i.2 hm
  have hj : j.1 < 3 := lt_trans j.2 hm
  have hk : k.1 < 3 := lt_trans k.2 hm
  have h1 : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have h2 : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
  have h3 : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
  omega

/-- The separation radius $R_2(\mathbb{R})$ equals $1 / 2$. -/
theorem sepRadius_real_two : sepRadius ℝ 2 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let P : Finset ℝ := {-1 / 2, 1 / 2}
    have hP_card : P.card = 2 := Finset.card_pair (by norm_num)
    have hP_ball : (P : Set ℝ) ⊆ Metric.closedBall (0 : ℝ) (1 / 2) := by
      intro x hx
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [Metric.mem_closedBall]
    have hP_sep : Metric.IsSeparatedBy 1 (P : Set ℝ) := by
      intro x hx y hy hxy
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · simp [Real.dist_eq]; norm_num
      · simp [Real.dist_eq]; norm_num
      · exact absurd rfl hxy
    exact csInf_le (bddBelow_sepRadiusSet ℝ 2) ⟨by norm_num, P, hP_card, hP_ball, hP_sep⟩
  · refine le_csInf (nonempty_sepRadiusSet ℝ 2) ?_
    rintro r ⟨_, P, hP_card, hP_ball, hP_sep⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    have h1 : 1 ≤ dist x y := hP_sep hx hy hxy
    have hx_ball : dist x 0 ≤ r := Metric.mem_closedBall.mp (hP_ball hx)
    have hy_ball : dist y 0 ≤ r := Metric.mem_closedBall.mp (hP_ball hy)
    have htri : dist x y ≤ 2 * r := by
      have h := dist_triangle x 0 y
      rw [dist_comm 0 y] at h
      linarith
    linarith

/-- In extended reals $[-\infty, +\infty]$, for $m \in \{1, 2\}$ on $V = \mathbb{R}$, the
supremum defining $c_m(\mathbb{R})$ is $-\infty$, strictly less than $R_m(\mathbb{R}) - 2$. -/
theorem sSup_toEReal_metricImbalanceSet_real_lt {m : ℕ} (hm : m < 3) :
    sSup (Real.toEReal '' metricImbalanceSet ℝ m) < ((sepRadius ℝ m - 2 : ℝ) : EReal) := by
  rw [metricImbalanceSet_real_eq_empty_of_lt_three hm, Set.image_empty, sSup_empty]
  exact EReal.bot_lt_coe _

/-- In the zero-dimensional space `PUnit`, for every `m ≥ 2`, the defining set of
`sepRadius PUnit m` is empty. -/
theorem sepRadiusSet_punit_eq_empty {m : ℕ} (hm : 2 ≤ m) :
    {r : ℝ | 0 < r ∧ ∃ P : Finset PUnit, P.card = m ∧
      (P : Set PUnit) ⊆ Metric.closedBall (0 : PUnit) r ∧
      Metric.IsSeparatedBy 1 (P : Set PUnit)} = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and, not_exists]
  intro _ P hP_card _ _
  have hle : P.card ≤ Fintype.card PUnit := Finset.card_le_univ P
  rw [Fintype.card_punit] at hle
  omega

/-- In the zero-dimensional space `PUnit`, `metricImbalanceSet PUnit m = Set.univ` for every
`m ≥ 2`. -/
theorem metricImbalanceSet_punit_eq_univ {m : ℕ} (hm : 2 ≤ m) :
    metricImbalanceSet PUnit m = Set.univ := by
  ext c
  simp only [Set.mem_univ, iff_true, mem_metricImbalanceSet_iff]
  intro v hv
  exfalso
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact h01 (hv (Subsingleton.elim _ _))

/-- In extended reals $[-\infty, +\infty]$, on the zero-dimensional space `PUnit`, the supremum of
`metricImbalanceSet PUnit m` is $+\infty$ (`⊤`) for every `m ≥ 2`. -/
theorem sSup_toEReal_metricImbalanceSet_punit_eq_top {m : ℕ} (hm : 2 ≤ m) :
    sSup (Real.toEReal '' metricImbalanceSet PUnit m) = ⊤ := by
  rw [metricImbalanceSet_punit_eq_univ hm, eq_top_iff]
  refine le_of_forall_lt fun z hz ↦ ?_
  induction z with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_sSup ⟨0, Set.mem_univ 0, rfl⟩)
  | coe r =>
    have hlt : (r : EReal) < ((r + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    exact lt_of_lt_of_le hlt (le_sSup ⟨r + 1, Set.mem_univ _, rfl⟩)
  | top => exact absurd rfl hz.ne

end BoundaryWitnesses

/-! ### Divergence of Separation Radii and Metric Imbalance -/

section AsymptoticDivergence

/-- In any nontrivial finite-dimensional real normed space `V`, `sepRadius V m → ∞` as `m → ∞`. -/
theorem tendsto_sepRadius_atTop
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] :
    Filter.Tendsto (sepRadius V) Filter.atTop Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro C
  have hnot_bdd : ∃ m : ℕ, C ≤ sepRadius V m := by
    by_contra hnot
    push Not at hnot
    let r : ℝ := max C 0 + 1
    have hr_pos : 0 < r := by positivity
    have hcomp : IsCompact (Metric.closedBall (0 : V) r) := isCompact_closedBall (0 : V) r
    obtain ⟨F, hF_fin, hF_cov⟩ :=
      Metric.totallyBounded_iff.mp hcomp.totallyBounded (1 / 2 : ℝ) (by norm_num)
    let m : ℕ := hF_fin.toFinset.card + 1
    have hm_lt : sepRadius V m < r := (hnot m).trans_le (by dsimp [r]; linarith [le_max_left C 0])
    obtain ⟨P, hP_card, hP_ball, hP_sep⟩ :=
      exists_isSeparatedBy_subset_closedBall_of_lt m hm_lt
    have hchoose : ∀ x ∈ P, ∃ y ∈ hF_fin.toFinset, x ∈ Metric.ball y (1 / 2) := by
      intro x hx
      have hx_cov := hF_cov (hP_ball hx)
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨y, hyF, hy_ball⟩ := hx_cov
      exact ⟨y, hF_fin.mem_toFinset.mpr hyF, hy_ball⟩
    let f : P → hF_fin.toFinset := fun x ↦
      ⟨(hchoose x.1 x.2).choose, (hchoose x.1 x.2).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ hfx
      have hval : (hchoose x₁.1 x₁.2).choose = (hchoose x₂.1 x₂.2).choose :=
        congrArg Subtype.val hfx
      have h1 : (hchoose x₁.1 x₁.2).choose ∈ Metric.ball x₁.1 (1 / 2) := by
        rw [Metric.mem_ball, dist_comm]
        exact (hchoose x₁.1 x₁.2).choose_spec.2
      have h2 : (hchoose x₂.1 x₂.2).choose ∈ Metric.ball x₂.1 (1 / 2) := by
        rw [Metric.mem_ball, dist_comm]
        exact (hchoose x₂.1 x₂.2).choose_spec.2
      rw [← hval] at h2
      exact Subtype.ext (hP_sep.eq_of_mem_ball x₁.2 x₂.2 h1 h2 (by norm_num))
    have hcard_le : P.card ≤ hF_fin.toFinset.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
    omega
  obtain ⟨N, hN⟩ := hnot_bdd
  exact ⟨N, fun m hm ↦ hN.trans (sepRadius_mono hm)⟩

/-- In any nontrivial finite-dimensional real normed space `V`, `metricImbalance V m → ∞` as
`m → ∞`. -/
theorem tendsto_metricImbalance_atTop
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] :
    Filter.Tendsto (metricImbalance V) Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto (fun m ↦ sepRadius V m - 1) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_sepRadius_atTop V).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hsub
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  exact (sepRadius_sub_one_le_metricImbalance_and_le_two_mul_sepRadius_add_one V hm).1

end AsymptoticDivergence

/-! ### Gromov–Hausdorff Lower Bound from Equilateral Subsets -/

section SecondInequality

/-- Any finite subset `S` of a metric space with `2 ≤ S.card` has strictly positive diameter. -/
theorem diam_pos_of_two_le_card {X : Type*} [MetricSpace X]
    {S : Finset X} (hcard : 2 ≤ S.card) :
    0 < Metric.diam (S : Set X) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact (dist_pos.mpr hxy).trans_le (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy)

/-- In a finite equilateral subset `S` of a metric space, any two distinct points lie at distance
`Metric.diam (S : Set X)`. -/
theorem dist_eq_diam_of_isEquilateral_finset {X : Type*} [MetricSpace X]
    {S : Finset X} (hS : IsEquilateral (S : Set X)) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    dist x y = Metric.diam (S : Set X) := by
  obtain ⟨r, hr⟩ := hS
  have hr_eq : dist x y = r := hr x hx y hy hxy
  have hr_pos : 0 < r := hr_eq ▸ dist_pos.mpr hxy
  have hdiam_le : Metric.diam (S : Set X) ≤ r := by
    refine Metric.diam_le_of_forall_dist_le hr_pos.le fun a ha b hb ↦ ?_
    by_cases hab : a = b
    · rw [hab, dist_self]; exact hr_pos.le
    · exact (hr a ha b hb hab).le
  have hdiam_ge : r ≤ Metric.diam (S : Set X) :=
    hr_eq ▸ Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy
  exact hr_eq.trans (le_antisymm hdiam_le hdiam_ge).symm

/-- Extended Gromov–Hausdorff lower bound from an equilateral subset of `X` whose cardinality
exceeds the equilateral dimension of a nontrivial finite-dimensional normed space `Y`. -/
theorem ghEDist_lower_bound_of_equilateral_finset
    {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial Y]
    {S : Finset X} (hS : IsEquilateral (S : Set X))
    (hm : natEquilateralDim Y < S.card) :
    let d := Metric.diam (S : Set X)
    let c := metricImbalance Y S.card
    0 < (1 / 2 : ℝ) * min (d / 2) (d * c / (2 + c)) ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * min (d / 2) (d * c / (2 + c))) ≤ ghEDist X Y := by
  classical
  set m : ℕ := S.card
  set d : ℝ := Metric.diam (S : Set X)
  set c : ℝ := metricImbalance Y m
  have h2 : 2 ≤ natEquilateralDim Y := two_le_natEquilateralDim_of_nontrivial Y
  have hm3 : 3 ≤ m := by omega
  have hd_pos : 0 < d := diam_pos_of_two_le_card (by omega)
  have hc_pos : 0 < c := metricImbalance_pos_of_gt_equilateralDim Y hm
  have hc_nonneg : 0 ≤ c := hc_pos.le
  set B : ℝ := min (d / 2) (d * c / (2 + c))
  have hB_pos : 0 < B := lt_min (half_pos hd_pos) (div_pos (mul_pos hd_pos hc_pos) (by linarith))
  refine ⟨mul_pos (by norm_num) hB_pos, ?_⟩
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ?_
  have h2B : 2 * ENNReal.ofReal ((1 / 2 : ℝ) * B) = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    ring_nf
  rw [h2B, two_mul_ghEDist_eq_iInf_edistortion]
  refine le_iInf₂ fun R hR ↦ ?_
  by_cases hRtop : Metric.edistortion R = ⊤
  · rw [hRtop]; exact le_top
  · rw [← Metric.ofReal_distortion hRtop]
    refine ENNReal.ofReal_le_ofReal ?_
    set t : ℝ := Metric.distortion R
    have ht_nonneg : 0 ≤ t := Metric.distortion_nonneg R
    by_cases htd : d / 2 ≤ t
    · exact (min_le_left _ _).trans htd
    · push Not at htd
      let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [m])).symm
      let x : Fin m → X := fun i ↦ (e i).1
      have hx_inj : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
      have hx_dist : ∀ i j : Fin m, i ≠ j → dist (x i) (x j) = d := fun i j hij ↦
        dist_eq_diam_of_isEquilateral_finset hS (e i).2 (e j).2 (hx_inj.ne hij)
      let y : Fin m → Y := fun i ↦ (hR.1 (x i)).choose
      have hy_mem : ∀ i : Fin m, (x i, y i) ∈ R := fun i ↦ (hR.1 (x i)).choose_spec
      have hy_dist : ∀ i j : Fin m, i ≠ j →
          d - t ≤ dist (y i) (y j) ∧ dist (y i) (y j) ≤ d + t := fun i j hij ↦ by
        have habs := Metric.abs_dist_sub_le_distortion hRtop (hy_mem i) (hy_mem j)
        rw [hx_dist i j hij] at habs
        have h := abs_le.mp habs
        exact ⟨by linarith, by linarith⟩
      have hy_inj : Function.Injective y := fun i j hij ↦ by
        by_contra hne
        have hlow := (hy_dist i j hne).1
        rw [hij, dist_self] at hlow
        linarith
      have hdm_pos : 0 < d - t := by linarith
      have hdp_pos : 0 < d + t := by linarith
      have hy_dev : ∀ i j k : Fin m, i ≠ j → j ≠ k → k ≠ i →
          distRatioDev (y i) (y j) (y k) ≤ 2 * t / (d - t) := fun i j k _ hjk hki ↦ by
        have hik := hy_dist i k hki.symm
        have hjkd := hy_dist j k hjk
        have hden_pos : 0 < dist (y j) (y k) := by linarith
        have hupper : dist (y i) (y k) / dist (y j) (y k) - 1 ≤ 2 * t / (d - t) := by
          have h1 : dist (y i) (y k) / dist (y j) (y k) ≤ (d + t) / (d - t) :=
            div_le_div₀ hdp_pos.le hik.2 hdm_pos hjkd.1
          have h2 : (d + t) / (d - t) - 1 = 2 * t / (d - t) := by
            field_simp [hdm_pos.ne']
            ring
          linarith
        have hlower : -(2 * t / (d - t)) ≤ dist (y i) (y k) / dist (y j) (y k) - 1 := by
          have h1 : (d - t) / (d + t) ≤ dist (y i) (y k) / dist (y j) (y k) :=
            div_le_div₀ dist_nonneg hik.1 hden_pos hjkd.2
          have h2 : (d - t) / (d + t) - 1 = -(2 * t / (d + t)) := by
            field_simp [hdp_pos.ne']
            ring
          have h3 : 2 * t / (d + t) ≤ 2 * t / (d - t) := by
            have hle : d - t ≤ d + t := by linarith
            exact div_le_div_of_nonneg_left (by linarith) hdm_pos hle
          linarith
        rw [distRatioDev_def, abs_le]
        exact ⟨hlower, hupper⟩
      by_contra htB
      push Not at htB
      have htc : t < d * c / (2 + c) := lt_of_lt_of_le htB (min_le_right _ _)
      have h2c_pos : 0 < 2 + c := by linarith
      have hmul_lt : t * (2 + c) < d * c := (lt_div_iff₀ h2c_pos).mp htc
      have h2t_lt : 2 * t < c * (d - t) := by linarith
      have hdev_lt : 2 * t / (d - t) < c := (div_lt_iff₀ hdm_pos).mpr h2t_lt
      obtain ⟨c', hc'_mem, hc'_gt⟩ :=
        exists_lt_of_lt_csSup (nonempty_metricImbalanceSet Y hm3) hdev_lt
      obtain ⟨i, j, k, hij, hjk, hki, hle⟩ := hc'_mem y hy_inj
      have := hy_dev i j k hij hjk hki
      linarith

/-- Real-valued Gromov–Hausdorff lower bound from an equilateral subset of `X` whose cardinality
exceeds the equilateral dimension of a nontrivial finite-dimensional normed space `Y`. -/
theorem ghDist_lower_bound_of_equilateral_finset
    {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial Y]
    {S : Finset X} (hS : IsEquilateral (S : Set X))
    (hm : natEquilateralDim Y < S.card) (hfin : ghEDist X Y ≠ ⊤) :
    let d := Metric.diam (S : Set X)
    let c := metricImbalance Y S.card
    0 < (1 / 2 : ℝ) * min (d / 2) (d * c / (2 + c)) ∧
      (1 / 2 : ℝ) * min (d / 2) (d * c / (2 + c)) ≤ ghDist X Y := by
  have h := ghEDist_lower_bound_of_equilateral_finset hS hm
  refine ⟨h.1, ?_⟩
  rw [ghDist_def, ← ENNReal.toReal_ofReal h.1.le]
  exact ENNReal.toReal_mono hfin h.2

/-- Gromov–Hausdorff lower bound when the target metric space `Y` is a subsingleton (e.g. a
zero-dimensional normed space): any `m ≥ 2` equilateral subset of `X` forces
$\mathrm{diam}(S) / 2 \le \mathrm{ed}_{\mathrm{GH}}(X, Y)$. -/
theorem half_diam_le_ghEDist_of_subsingleton
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Subsingleton Y]
    {S : Finset X} (hS : IsEquilateral (S : Set X)) (hcard : 2 ≤ S.card) :
    ENNReal.ofReal (Metric.diam (S : Set X) / 2) ≤ ghEDist X Y := by
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ?_
  have h2d : 2 * ENNReal.ofReal (Metric.diam (S : Set X) / 2) =
      ENNReal.ofReal (Metric.diam (S : Set X)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    ring_nf
  rw [h2d, two_mul_ghEDist_eq_iInf_edistortion]
  refine le_iInf₂ fun R hR ↦ ?_
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨y₁, hy₁⟩ := hR.1 x₁
  obtain ⟨y₂, hy₂⟩ := hR.1 x₂
  have hy_eq : y₁ = y₂ := Subsingleton.elim y₁ y₂
  have hdx : dist x₁ x₂ = Metric.diam (S : Set X) :=
    dist_eq_diam_of_isEquilateral_finset hS hx₁ hx₂ hne
  have hed : ENNReal.ofReal (Metric.diam (S : Set X)) =
      edist (dist x₁ x₂) (dist y₁ y₂) := by
    rw [hdx, hy_eq, dist_self, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg Metric.diam_nonneg]
  rw [hed]
  exact Metric.edist_dist_le_edistortion hy₁ hy₂

/-- For any fixed $d \in \mathbb{R}$, $\frac{d c_m(Y)}{2 + c_m(Y)} \to d$ as $m \to \infty$
whenever $Y$ is a nontrivial finite-dimensional real normed space. -/
theorem tendsto_mul_metricImbalance_div_two_add
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial Y]
    (d : ℝ) :
    Filter.Tendsto (fun m ↦ d * metricImbalance Y m / (2 + metricImbalance Y m))
      Filter.atTop (nhds d) := by
  have h2c : Filter.Tendsto (fun m ↦ (2 : ℝ) + metricImbalance Y m) Filter.atTop Filter.atTop := by
    simpa only [add_comm] using
      (tendsto_metricImbalance_atTop Y).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
  have hdiv : Filter.Tendsto (fun m ↦ (2 * d) / (2 + metricImbalance Y m))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h2c
  have hsub : Filter.Tendsto (fun m ↦ d - (2 * d) / (2 + metricImbalance Y m))
      Filter.atTop (nhds d) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  have hpos : 0 < 2 + metricImbalance Y m := by linarith [metricImbalance_nonneg Y hm]
  field_simp [hpos.ne']
  ring

/-- For a nontrivial finite-dimensional real normed space `Y` and all sufficiently large `m`, any
`m`-element equilateral subset `S` of any metric space `X` satisfies
$\mathrm{ed}_{\mathrm{GH}}(X, Y) \ge \mathrm{diam}(S) / 4$. -/
theorem eventually_ghEDist_ge_quarter_diam
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial Y] :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ (X : Type*) [MetricSpace X] (S : Finset X),
        IsEquilateral (S : Set X) → S.card = m →
        ENNReal.ofReal (Metric.diam (S : Set X) / 4) ≤ ghEDist X Y := by
  have h2 : ∀ᶠ m : ℕ in Filter.atTop, 2 ≤ metricImbalance Y m :=
    (Filter.tendsto_atTop.mp (tendsto_metricImbalance_atTop Y)) 2
  have hgt : ∀ᶠ m : ℕ in Filter.atTop, natEquilateralDim Y + 1 ≤ m :=
    Filter.eventually_ge_atTop (natEquilateralDim Y + 1)
  filter_upwards [h2, hgt] with m hm2 hmgt X _ S hS hcard
  have hm_lt : natEquilateralDim Y < S.card := by omega
  have hlb := (ghEDist_lower_bound_of_equilateral_finset hS hm_lt).2
  set d : ℝ := Metric.diam (S : Set X)
  set c : ℝ := metricImbalance Y S.card
  have hc2 : 2 ≤ c := by simpa only [c, hcard] using hm2
  have hd_nonneg : 0 ≤ d := Metric.diam_nonneg
  have h2c_pos : 0 < 2 + c := by linarith
  have hmin : d / 2 ≤ d * c / (2 + c) := by
    rw [div_le_div_iff₀ zero_lt_two h2c_pos]
    nlinarith
  have hval : (1 / 2 : ℝ) * min (d / 2) (d * c / (2 + c)) = d / 4 := by
    rw [min_eq_left hmin]
    ring
  simpa only [hval] using hlb

end SecondInequality

/-! ### General Finite-Dimensional Rigidity and Infinite-Dimensional Benchmarks -/

section GeneralRigidity

/-- **General finite-dimensional Gromov–Hausdorff rigidity**: any real normed space `X` at
finite extended Gromov–Hausdorff distance from a finite-dimensional real normed space `Y` is
isometric to `Y`. -/
theorem nonempty_isometryEquiv_of_ghEDist_lt_top
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : ghEDist X Y < ⊤) : Nonempty (X ≃ᵢ Y) := by
  classical
  have hX_fin : FiniteDimensional ℝ X := by
    by_contra hX_inf
    rcases subsingleton_or_nontrivial Y with hY_sub | hY_nt
    · have _ := hY_sub
      let m : ℕ := 2
      obtain ⟨a, ha⟩ := exists_equilateralFamily_of_not_finiteDimensional hX_inf m
      have hnot : ∃ r : ℝ, ENNReal.ofReal r ≤ ghEDist X Y ∧ ghEDist X Y < ENNReal.ofReal r := by
        let d : ℝ≥0 := (ghEDist X Y).toNNReal
        have hd : (d : ℝ≥0∞) = ghEDist X Y := ENNReal.coe_toNNReal h.ne
        let r : ℝ := (d : ℝ) + 1
        have hr_pos : 0 < r := by positivity
        let b : Fin m → X := fun i ↦ (2 * r) • a i
        have hb : Metric.IsEquilateralFamily (2 * r) b := by
          refine Metric.isEquilateralFamily_iff.mpr ⟨by positivity, fun i j hij ↦ ?_⟩
          dsimp only [b]
          rw [dist_smul₀, Real.norm_of_nonneg (by positivity), ha.dist_eq hij, mul_one]
        let S : Finset X := Finset.univ.image b
        have hS_card : S.card = m := by
          rw [Finset.card_image_of_injective _ hb.injective, Finset.card_fin]
        have hS_eq : IsEquilateral (S : Set X) := by
          rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
          exact isEquilateral_of_isEquilateralSet hb.isEquilateralSet_range
        have hdiam : Metric.diam (S : Set X) = 2 * r := by
          have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
          have h1 := dist_eq_diam_of_isEquilateral_finset hS_eq
            (Finset.mem_image_of_mem b (Finset.mem_univ _))
            (Finset.mem_image_of_mem b (Finset.mem_univ _))
            (hb.injective.ne h01)
          rw [hb.dist_eq h01] at h1
          exact h1.symm
        have hlb := half_diam_le_ghEDist_of_subsingleton (Y := Y) hS_eq (by omega : 2 ≤ S.card)
        rw [hdiam, show (2 * r) / 2 = r by ring] at hlb
        refine ⟨r, hlb, ?_⟩
        rw [← hd, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp [r]; linarith)
      obtain ⟨r, hle, hlt⟩ := hnot
      exact absurd (hle.trans_lt hlt) (lt_irrefl _)
    · have _ := hY_nt
      let m : ℕ := natEquilateralDim Y + 1
      have hm : natEquilateralDim Y < m := Nat.lt_succ_self _
      have hc_pos : 0 < metricImbalance Y m :=
        metricImbalance_pos_of_gt_equilateralDim Y hm
      set c : ℝ := metricImbalance Y m
      obtain ⟨a, ha⟩ := exists_equilateralFamily_of_not_finiteDimensional hX_inf m
      let d : ℝ≥0 := (ghEDist X Y).toNNReal
      have hd : (d : ℝ≥0∞) = ghEDist X Y := ENNReal.coe_toNNReal h.ne
      let k : ℝ := (1 / 2 : ℝ) * min (1 / 2 : ℝ) (c / (2 + c))
      have hk_pos : 0 < k := by
        dsimp only [k]
        exact mul_pos (by norm_num) (lt_min (by norm_num) (div_pos hc_pos (by linarith)))
      let lam : ℝ := ((d : ℝ) + 1) / k
      have hlam_pos : 0 < lam := div_pos (by positivity) hk_pos
      let b : Fin m → X := fun i ↦ lam • a i
      have hb : Metric.IsEquilateralFamily lam b := by
        refine Metric.isEquilateralFamily_iff.mpr ⟨hlam_pos, fun i j hij ↦ ?_⟩
        dsimp only [b]
        rw [dist_smul₀, Real.norm_of_nonneg hlam_pos.le, ha.dist_eq hij, mul_one]
      let S : Finset X := Finset.univ.image b
      have hS_card : S.card = m := by
        rw [Finset.card_image_of_injective _ hb.injective, Finset.card_fin]
      have hS_eq : IsEquilateral (S : Set X) := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
        exact isEquilateral_of_isEquilateralSet hb.isEquilateralSet_range
      have h2 : 2 ≤ natEquilateralDim Y := two_le_natEquilateralDim_of_nontrivial Y
      have hdiam : Metric.diam (S : Set X) = lam := by
        have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        have h1 := dist_eq_diam_of_isEquilateral_finset hS_eq
          (Finset.mem_image_of_mem b (Finset.mem_univ _))
          (Finset.mem_image_of_mem b (Finset.mem_univ _))
          (hb.injective.ne h01)
        rw [hb.dist_eq h01] at h1
        exact h1.symm
      have hlb := (ghEDist_lower_bound_of_equilateral_finset hS_eq (hS_card.symm ▸ hm)).2
      rw [hS_card, hdiam] at hlb
      have hscale : (1 / 2 : ℝ) * min (lam / 2) (lam * c / (2 + c)) = lam * k := by
        have heq1 : lam / 2 = lam * (1 / 2 : ℝ) := by ring
        have heq2 : lam * c / (2 + c) = lam * (c / (2 + c)) := by ring
        rw [heq1, heq2, ← mul_min_of_nonneg _ _ hlam_pos.le]
        dsimp only [k]
        ring
      have hval : lam * k = (d : ℝ) + 1 := by
        dsimp only [lam]
        field_simp [hk_pos.ne']
      rw [hscale, hval] at hlb
      have hlt : ghEDist X Y < ENNReal.ofReal ((d : ℝ) + 1) := by
        rw [← hd, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      exact absurd (hlb.trans_lt hlt) (lt_irrefl _)
  exact nonempty_isometryEquiv_of_ghEDist_lt_top_finiteDimensional h

/-- Symmetric form of general finite-dimensional Gromov–Hausdorff rigidity when the left normed
space `X` is finite-dimensional. -/
theorem nonempty_isometryEquiv_of_ghEDist_lt_top_left
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : ghEDist X Y < ⊤) : Nonempty (X ≃ᵢ Y) :=
  let ⟨e⟩ := nonempty_isometryEquiv_of_ghEDist_lt_top (ghEDist_comm X Y ▸ h)
  ⟨e.symm⟩

/-- Contrapositive formulation: any real normed space `X` not isometric to a finite-dimensional
real normed space `Y` satisfies `ghEDist X Y = ⊤`. -/
theorem ghEDist_eq_top_of_not_isometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hne : ¬ Nonempty (X ≃ᵢ Y)) : ghEDist X Y = ⊤ := by
  by_contra htop
  exact hne (nonempty_isometryEquiv_of_ghEDist_lt_top (lt_top_iff_ne_top.mpr htop))

/-- Equivalence characterization: when `Y` is a finite-dimensional real normed space, a real
normed space `X` lies at finite extended Gromov–Hausdorff distance from `Y` if and only if
`X` is isometric to `Y`. -/
theorem ghEDist_lt_top_iff_nonempty_isometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] :
    ghEDist X Y < ⊤ ↔ Nonempty (X ≃ᵢ Y) :=
  ⟨nonempty_isometryEquiv_of_ghEDist_lt_top, fun ⟨e⟩ ↦ by
    rw [ghEDist_eq_zero_of_isometryEquiv e]
    exact ENNReal.zero_lt_top⟩

/-- General net rigidity: if `X` is an arbitrary real normed space and `Y` is a finite-dimensional
real normed space not isometric to `X`, then any $\varepsilon_1$-cover $\sigma_1 \subseteq X$ and
$\varepsilon_2$-cover $\sigma_2 \subseteq Y$ satisfy $\mathrm{ed}_{\mathrm{GH}}(\sigma_1, \sigma_2)
= \infty$. -/
theorem ghEDist_cover_eq_top_of_not_isometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hne : ¬ Nonempty (X ≃ᵢ Y))
    {ε₁ ε₂ : ℝ≥0} {σ₁ : Set X} {σ₂ : Set Y}
    (hσ₁ : Metric.IsCover ε₁ Set.univ σ₁) (hσ₂ : Metric.IsCover ε₂ Set.univ σ₂) :
    ghEDist σ₁ σ₂ = ⊤ := by
  by_contra hnt
  have hlt : ghEDist σ₁ σ₂ < ⊤ := lt_top_iff_ne_top.mpr hnt
  have h1 : ghEDist X σ₁ ≤ (ε₁ : ℝ≥0∞) := by
    rw [ghEDist_comm, ghEDist_def]
    exact hσ₁.correspondenceEGHDist_subtype_le
  have h2 : ghEDist σ₂ Y ≤ (ε₂ : ℝ≥0∞) := by
    rw [ghEDist_def]
    exact hσ₂.correspondenceEGHDist_subtype_le
  have hXY_lt : ghEDist X Y < ⊤ := by
    have htri : ghEDist X Y ≤ (ε₁ : ℝ≥0∞) + (ghEDist σ₁ σ₂ + (ε₂ : ℝ≥0∞)) := calc
      ghEDist X Y ≤ ghEDist X σ₁ + ghEDist σ₁ Y := ghEDist_triangle X σ₁ Y
      _ ≤ ghEDist X σ₁ + (ghEDist σ₁ σ₂ + ghEDist σ₂ Y) := by
          gcongr
          exact ghEDist_triangle σ₁ σ₂ Y
      _ ≤ (ε₁ : ℝ≥0∞) + (ghEDist σ₁ σ₂ + (ε₂ : ℝ≥0∞)) := by gcongr
    exact htri.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.coe_lt_top, ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.coe_lt_top⟩⟩)
  exact hne (nonempty_isometryEquiv_of_ghEDist_lt_top hXY_lt)

/-- Infinite-dimensional benchmark: the Banach space $\ell^\infty(\mathbb{N}) \cong C_b(\mathbb{N})$
lies at infinite extended Gromov–Hausdorff distance from `EuclideanSpace ℝ (Fin n)` for every
`n : ℕ`. -/
theorem ghEDist_boundedContinuous_euclideanSpace_eq_top (n : ℕ) :
    ghEDist (ℕ →ᵇ ℝ) (EuclideanSpace ℝ (Fin n)) = ⊤ := by
  classical
  refine ghEDist_eq_top_of_not_isometryEquiv ?_
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := Metric.exists_isEquilateralFamily_boundedContinuous_nat
  let m : ℕ := 2 ^ n + 1
  let f : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ e (a i.1)
  have hf : Metric.IsEquilateralFamily 1 f := by
    refine Metric.isEquilateralFamily_iff.mpr ⟨ha.pos, fun i j hij ↦ ?_⟩
    dsimp only [f]
    rw [e.dist_eq]
    exact ha.dist_eq (Fin.val_ne_of_ne hij)
  let F : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image f
  have hF_card : F.card = m := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hF_eq : IsEquilateral (F : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact isEquilateral_of_isEquilateralSet hf.isEquilateralSet_range
  have hle := card_finset_le_two_pow_finrank_of_isEquilateral hF_eq
  rw [hF_card, finrank_euclideanSpace_fin] at hle
  omega

/-- Hilbert-space benchmark: for every `n : ℕ`, the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N})$ lies at infinite extended Gromov–Hausdorff distance from
`EuclideanSpace ℝ (Fin n)`. -/
theorem ghEDist_lp_two_euclideanSpace_eq_top (n : ℕ) :
    ghEDist (lp (fun _ : ℕ ↦ ℝ) 2) (EuclideanSpace ℝ (Fin n)) = ⊤ := by
  classical
  refine ghEDist_eq_top_of_not_isometryEquiv ?_
  rintro ⟨e⟩
  let a : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  have ha : Metric.IsEquilateralFamily (Real.sqrt 2) a := by
    refine Metric.isEquilateralFamily_iff.mpr ⟨Real.sqrt_pos.mpr zero_lt_two, fun i j hij ↦ ?_⟩
    let g : ℕ → ℝ := fun k ↦ if k = i then (1 : ℝ) else if k = j then (-1 : ℝ) else 0
    have hsum : a i - a j = ∑ k ∈ ({i, j} : Finset ℕ), lp.single 2 k (g k) := by
      rw [Finset.sum_pair hij]
      have hi : g i = 1 := by simp [g]
      have hj : g j = -1 := by simp [g, hij.symm]
      rw [hi, hj, lp.single_neg, sub_eq_add_neg]
    have hnorm_sq : ‖a i - a j‖ ^ (2 : ℝ) = 2 := by
      rw [hsum]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hns := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) hp g ({i, j} : Finset ℕ)
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2] at hns
      rw [hns, Finset.sum_pair hij]
      simp [g, hij.symm]
      norm_num
    have hsq : ‖a i - a j‖ ^ 2 = 2 := by
      simpa only [Real.rpow_two] using hnorm_sq
    dsimp only
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (a i - a j)), hsq]
  let m : ℕ := 2 ^ n + 1
  let f : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ e (a i.1)
  have hf : Metric.IsEquilateralFamily (Real.sqrt 2) f := by
    refine Metric.isEquilateralFamily_iff.mpr ⟨ha.pos, fun i j hij ↦ ?_⟩
    dsimp only [f]
    rw [e.dist_eq]
    exact ha.dist_eq (Fin.val_ne_of_ne hij)
  let F : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image f
  have hF_card : F.card = m := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hF_eq : IsEquilateral (F : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact isEquilateral_of_isEquilateralSet hf.isEquilateralSet_range
  have hle := card_finset_le_two_pow_finrank_of_isEquilateral hF_eq
  rw [hF_card, finrank_euclideanSpace_fin] at hle
  omega

end GeneralRigidity

end Papers.arxiv_2407_01388
