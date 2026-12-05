module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatrice Bertolotti, Matteo Russo, Chris
   Schwiegelshohn, Sudarshan Shyam, "Simple and Optimal Sublinear Algorithms for Mean
   Estimation", arXiv:2406.05254, https://arxiv.org/abs/2406.05254. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_05254.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Geometric Median-of-Means and Fast Gradient Descent (`FastGD`)

Section 3 of Beatrice Bertolotti, Matteo Russo, Chris Schwiegelshohn, and Sudarshan Shyam,
*Simple and Optimal Sublinear Algorithms for Mean Estimation* (`arXiv:2406.05254`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2406_05254.geomMedianObj`, `Papers.arxiv_2406_05254.IsGeomMedian`,
  `Papers.arxiv_2406_05254.geomMedianGrad`: geometric median objective, minimizer predicate, and
  gradient (`main.tex:259,560`).
* `Papers.arxiv_2406_05254.coordMedian`, `Papers.arxiv_2406_05254.fastGDStep`,
  `Papers.arxiv_2406_05254.fastGD`: Algorithm 2 (`\label{alg:median}`, `main.tex:276-288`).
* `Papers.arxiv_2406_05254.fastGDTime`: arithmetic operation count model for Algorithm 1 +
  Algorithm 2 (`main.tex:298-300,544-550`).

## Main results

* `Papers.arxiv_2406_05254.lem_eventE`: high-probability bound for event `E`
  (`\label{lem:eventE}`, `main.tex:313-335`).
* `Papers.arxiv_2406_05254.lem_gradientnorm_part_a`,
  `Papers.arxiv_2406_05254.lem_gradientnorm_part_b`: large gradient norm and geometric
  contraction when far from `μ` (`\label{lem:gradientnorm}`, `main.tex:342-414`).
* `Papers.arxiv_2406_05254.lem_gd_ball`: staying inside the `11r`-ball once inside `10r`
  (`\label{lem:gd-ball}`, `main.tex:420-443`).
* `Papers.arxiv_2406_05254.lem_initialization`: coordinate-wise median initialization bound
  (`\label{lem:initialization}`, `main.tex:505-536`).
* `Papers.arxiv_2406_05254.thm_grad_descent`, `Papers.arxiv_2406_05254.fastGDTime_bound`:
  accuracy and running time of `MeanEstimate` with `FastGD` (`\label{thm:grad-descent}`,
  `main.tex:295-301,539-551`).
* `Papers.arxiv_2406_05254.exists_geomMedian`, `Papers.arxiv_2406_05254.cor_alg2`:
  existence and optimality of the geometric median-of-means estimator (`\label{cor:alg2}`,
  `main.tex:558-561`).
-/

public section

namespace Papers.arxiv_2406_05254

open scoped RealInnerProductSpace BigOperators ENNReal
open Finset

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Geometric median objective `∑_{p ∈ P} ‖p - c‖` (`main.tex:259,560`). -/
@[expose] noncomputable def geomMedianObj {m : ℕ} (P : Fin m → E) (c : E) : ℝ :=
  ∑ i, ‖P i - c‖

omit [InnerProductSpace ℝ E] in
/-- Explicit sum-of-distances formula for `geomMedianObj P c`. -/
theorem geomMedianObj_eq_sum_norm {m : ℕ} (P : Fin m → E) (c : E) :
    geomMedianObj P c = ∑ i, ‖P i - c‖ :=
  rfl

/-- `c` is a geometric median of `P` if it globally minimizes `geomMedianObj P` (`main.tex:560`). -/
@[expose] def IsGeomMedian {m : ℕ} (P : Fin m → E) (c : E) : Prop :=
  ∀ x, geomMedianObj P c ≤ geomMedianObj P x

/-- Gradient `∇(q) = ∑_{p ∈ P, p ≠ q} (q - p) / ‖q - p‖` of the geometric median objective
(`main.tex:259`). -/
noncomputable def geomMedianGrad {m : ℕ} (P : Fin m → E) (q : E) : E := by
  classical
  exact ∑ i, if P i = q then 0 else ‖q - P i‖⁻¹ • (q - P i)

/-- Orthogonal projection of `p` onto the affine line through `c` in direction `v`
(or `c` if `v = 0`). -/
noncomputable def lineProj (c v p : E) : E := by
  classical
  exact if v = 0 then c else c + (⟪p - c, v⟫ / ‖v‖ ^ 2) • v

/-- One iteration of Algorithm 2 (`\label{alg:median}`, `FastGD`): project all points in `P` onto
the line through `c` in direction `-∇(c)` and take the 1-dimensional median (`main.tex:280-284`). -/
noncomputable def fastGDStep {m : ℕ} (P : Fin m → E) (c : E) : E := by
  classical
  exact
    let v := -geomMedianGrad P c
    if v = 0 then c
    else
      let u := ‖v‖⁻¹ • v
      c + (Cslib.median fun i => ⟪P i - c, u⟫) • u

/-- Coordinate-wise median `c_0` of `m` points in `ℝ^d` (`main.tex:279,290`). -/
@[expose] noncomputable def coordMedian {d m : ℕ} (P : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d => Cslib.median fun i => P i k)

/-- Algorithm 2 (`\label{alg:median}`, `FastGD(P)`): start at the coordinate-wise median and
perform `T` line-search steps (`main.tex:276-288`). -/
@[expose] noncomputable def fastGD {d m : ℕ} (T : ℕ) (P : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (fastGDStep P)^[T] (coordMedian P)

/-- Arithmetic operation count for Algorithm 1 + Algorithm 2 (`main.tex:544-550`):
`m * s * d` for `m` empirical means of size `s`, `m * d` for coordinate-wise linear-time median,
and `T * (3 * m * d + m + d)` for `T` iterations of gradient, projections, 1D linear-time median,
and line update. -/
@[expose] def fastGDTime (m s T d : ℕ) : ℕ :=
  m * s * d + m * d + T * (3 * m * d + m + d)

end Definitions

section GeometryHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Key algebraic angle bound: if `‖w‖ ≤ r < ‖x‖`, then `x + w ≠ 0`, `0 < ⟪x + w, x⟫`, and
the cosine between `x + w` and `x` is at least `√(1 - (r / ‖x‖)^2)`. -/
private theorem unit_inner_add_ge_sqrt {x w : E} {r : ℝ} (hr : 0 ≤ r) (hw : ‖w‖ ≤ r)
    (hx : r < ‖x‖) :
    x + w ≠ 0 ∧ 0 < ⟪x + w, x⟫ ∧
      √(1 - (r / ‖x‖) ^ 2) ≤ ⟪‖x + w‖⁻¹ • (x + w), ‖x‖⁻¹ • x⟫ := by
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hr hx
  have hxw_pos : 0 < ‖x + w‖ := by
    have h1 : ‖x‖ - ‖w‖ ≤ ‖x + w‖ := by
      have := norm_sub_norm_le x (-w)
      simpa [sub_neg_eq_add, norm_neg] using this
    linarith
  have hxw_ne : x + w ≠ 0 := norm_pos_iff.mp hxw_pos
  have hcs : |⟪w, x⟫| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
  have hwx_ge : -(r * ‖x‖) ≤ ⟪w, x⟫ := by
    have h1 : -(‖w‖ * ‖x‖) ≤ ⟪w, x⟫ := neg_le_of_abs_le hcs
    nlinarith
  have hinner_pos : 0 < ⟪x + w, x⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    nlinarith
  refine ⟨hxw_ne, hinner_pos, ?_⟩
  have hid : (‖x‖ ^ 2 - r ^ 2) * ‖x + w‖ ^ 2 ≤ ⟪x + w, x⟫ ^ 2 := by
    have hnorm_sq : ‖x + w‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪w, x⟫ + ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm]
    have hlin : ⟪x + w, x⟫ = ‖x‖ ^ 2 + ⟪w, x⟫ := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    rw [hnorm_sq, hlin]
    have hdiff : (‖x‖ ^ 2 + ⟪w, x⟫) ^ 2 - (‖x‖ ^ 2 - r ^ 2) * (‖x‖ ^ 2 + 2 * ⟪w, x⟫ + ‖w‖ ^ 2) =
        (⟪w, x⟫ + r ^ 2) ^ 2 + (‖x‖ ^ 2 - r ^ 2) * (r ^ 2 - ‖w‖ ^ 2) := by ring
    have h1 : 0 ≤ ‖x‖ ^ 2 - r ^ 2 := by nlinarith
    have h2 : 0 ≤ r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    linarith [sq_nonneg (⟪w, x⟫ + r ^ 2), mul_nonneg h1 h2]
  have hcos_nonneg : 0 ≤ ⟪‖x + w‖⁻¹ • (x + w), ‖x‖⁻¹ • x⟫ := by
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    positivity
  have hsq : 1 - (r / ‖x‖) ^ 2 ≤ ⟪‖x + w‖⁻¹ • (x + w), ‖x‖⁻¹ • x⟫ ^ 2 := by
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hdenom : 0 < ‖x + w‖ ^ 2 * ‖x‖ ^ 2 := by positivity
    rw [div_pow, show (1 : ℝ) - r ^ 2 / ‖x‖ ^ 2 = (‖x‖ ^ 2 - r ^ 2) / ‖x‖ ^ 2 by field_simp,
      show (‖x + w‖⁻¹ * (‖x‖⁻¹ * ⟪x + w, x⟫)) ^ 2 =
        ⟪x + w, x⟫ ^ 2 / (‖x + w‖ ^ 2 * ‖x‖ ^ 2) by field_simp]
    rw [div_le_div_iff₀ (by positivity) hdenom]
    nlinarith
  calc √(1 - (r / ‖x‖) ^ 2) ≤ √(⟪‖x + w‖⁻¹ • (x + w), ‖x‖⁻¹ • x⟫ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ⟪‖x + w‖⁻¹ • (x + w), ‖x‖⁻¹ • x⟫ := Real.sqrt_sq hcos_nonneg

/-- Pythagorean distance to an orthogonal line projection: for any unit vector `u` (`‖u‖ = 1`),
`‖p - (c + ⟪p - c, u⟫ • u)‖ ^ 2 + ⟪p - c, u⟫ ^ 2 = ‖p - c‖ ^ 2`. -/
private theorem norm_sub_proj_sq_add {c u p : E} (hu : ‖u‖ = 1) :
    ‖p - (c + ⟪p - c, u⟫ • u)‖ ^ 2 + ⟪p - c, u⟫ ^ 2 = ‖p - c‖ ^ 2 := by
  have hrewrite : p - (c + ⟪p - c, u⟫ • u) = (p - c) - ⟪p - c, u⟫ • u := by abel
  rw [hrewrite, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
    inner_smul_right]
  ring

/-- Distance to a line projection never exceeds distance to the basepoint `c`. -/
private theorem norm_sub_lineProj_le {c u p : E} (hu : ‖u‖ = 1) :
    ‖p - (c + ⟪p - c, u⟫ • u)‖ ≤ ‖p - c‖ := by
  have h := norm_sub_proj_sq_add (c := c) (p := p) hu
  have hsq : ‖p - (c + ⟪p - c, u⟫ • u)‖ ^ 2 ≤ ‖p - c‖ ^ 2 := by nlinarith [sq_nonneg ⟪p - c, u⟫]
  nlinarith [norm_nonneg (p - (c + ⟪p - c, u⟫ • u)), norm_nonneg (p - c)]

/-- Closest-point optimality of orthogonal line projection: `c + ⟪p - c, u⟫ • u` minimizes
distance to `p` along the line `{c + t • u : t ∈ ℝ}`. -/
private theorem norm_sub_lineProj_le_any {c u p : E} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖p - (c + ⟪p - c, u⟫ • u)‖ ≤ ‖p - (c + t • u)‖ := by
  have h1 : p - (c + t • u) = (p - (c + ⟪p - c, u⟫ • u)) + (⟪p - c, u⟫ - t) • u := by
    rw [sub_smul]; abel
  have horth : ⟪p - (c + ⟪p - c, u⟫ • u), u⟫ = 0 := by
    have hr : p - (c + ⟪p - c, u⟫ • u) = (p - c) - ⟪p - c, u⟫ • u := by abel
    rw [hr, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
    simp
  have hsq : ‖p - (c + t • u)‖ ^ 2 =
      ‖p - (c + ⟪p - c, u⟫ • u)‖ ^ 2 + (⟪p - c, u⟫ - t) ^ 2 := by
    rw [h1, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  nlinarith [sq_nonneg (⟪p - c, u⟫ - t), norm_nonneg (p - (c + ⟪p - c, u⟫ • u)),
    norm_nonneg (p - (c + t • u))]

omit [InnerProductSpace ℝ E] in
/-- Under `EventE` with `m ≥ 1`, strictly more than half of `P` are good. -/
private theorem card_lt_two_mul_good {m : ℕ} (hm : 0 < m) {μ : E} {r : ℝ} {P : Fin m → E}
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    Fintype.card (Fin m) < 2 * (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card := by
  rw [Fintype.card_fin]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnat : (m : ℝ) < 2 * ((Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card : ℝ) := by
    linarith
  exact_mod_cast hnat

/-- Under `EventE` (`|G| ≥ (7/10) m`, `m ≥ 1`), the 1D median of projections of `P` onto any line
`c + ℝ • u` (`‖u‖ = 1`) lies within `r` of the projection of `μ`. -/
private theorem norm_median_proj_sub_le {m : ℕ} (hm : 0 < m) {μ c u : E} {r : ℝ} {P : Fin m → E}
    (hu : ‖u‖ = 1)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    ‖(c + (Cslib.median fun i => ⟪P i - c, u⟫) • u) - (c + ⟪μ - c, u⟫ • u)‖ ≤ r := by
  classical
  have hsub : (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r) ⊆
      (Finset.univ.filter fun i : Fin m => |⟪P i - c, u⟫ - ⟪μ - c, u⟫| ≤ r) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [← inner_sub_left, show (P i - c) - (μ - c) = P i - μ by abel]
    calc |⟪P i - μ, u⟫| ≤ ‖P i - μ‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ = ‖P i - μ‖ := by rw [hu, mul_one]
      _ ≤ r := hi
  have hcard : Fintype.card (Fin m) <
      2 * (Finset.univ.filter fun i : Fin m => |⟪P i - c, u⟫ - ⟪μ - c, u⟫| ≤ r).card := by
    have h1 := card_lt_two_mul_good hm hE
    have h2 := Finset.card_le_card hsub
    omega
  have hmed := Cslib.abs_median_sub_le (v := fun i : Fin m => ⟪P i - c, u⟫)
    (μ := ⟪μ - c, u⟫) (t := r) hcard
  have hdiff : (c + (Cslib.median fun i => ⟪P i - c, u⟫) • u) - (c + ⟪μ - c, u⟫ • u) =
      (Cslib.median (fun i => ⟪P i - c, u⟫) - ⟪μ - c, u⟫) • u := by
    rw [sub_smul]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, hu, mul_one]
  exact hmed

/-- Gradient decomposition into good (`‖P i - μ‖ ≤ r`) and bad (`r < ‖P i - μ‖`) sums. -/
private theorem grad_good_bad_bounds {m : ℕ} {μ q : E} {r : ℝ} {P : Fin m → E}
    [DecidableEq E] [DecidablePred fun i : Fin m => ‖P i - μ‖ ≤ r]
    (hr : 0 ≤ r) (hq : 10 * r ≤ ‖q - μ‖) (hne : q ≠ μ)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    let G := Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r
    let B := Finset.univ.filter fun i : Fin m => ¬(‖P i - μ‖ ≤ r)
    let gradG := ∑ i ∈ G, if P i = q then 0 else ‖q - P i‖⁻¹ • (q - P i)
    let gradB := ∑ i ∈ B, if P i = q then 0 else ‖q - P i‖⁻¹ • (q - P i)
    geomMedianGrad P q = gradG + gradB ∧
    ‖gradG‖ ≤ (G.card : ℝ) ∧
    (G.card : ℝ) * √(1 - (r / ‖q - μ‖) ^ 2) ≤ ⟪gradG, ‖q - μ‖⁻¹ • (q - μ)⟫ ∧
    (693 / 1000 : ℝ) * m ≤ ‖gradG‖ ∧
    ‖gradB‖ ≤ (3 / 10 : ℝ) * m := by
  intro G B gradG gradB
  have hsplit : geomMedianGrad P q = gradG + gradB := by
    unfold geomMedianGrad
    convert (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ‖P i - μ‖ ≤ r)
      (fun i => if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i))).symm using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have hD_pos : 0 < ‖q - μ‖ := norm_sub_pos_iff.mpr hne
  have hr_lt : r < ‖q - μ‖ := by linarith
  have hunit_norm : ‖‖q - μ‖⁻¹ • (q - μ)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD_pos.le),
      inv_mul_cancel₀ hD_pos.ne']
  have hterm_norm : ∀ i : Fin m,
      ‖if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i)‖ ≤ 1 := by
    intro i
    split_ifs with h
    · simp
    · have hne' : q - P i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hpos : 0 < ‖q - P i‖ := norm_pos_iff.mpr hne'
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
  have hgradG_le : ‖gradG‖ ≤ (G.card : ℝ) := by
    calc ‖gradG‖ ≤ ∑ i ∈ G, ‖if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i)‖ :=
          norm_sum_le G _
      _ ≤ ∑ _i ∈ G, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm_norm i
      _ = (G.card : ℝ) := by simp
  have hinner_G : (G.card : ℝ) * √(1 - (r / ‖q - μ‖) ^ 2) ≤
      ⟪gradG, ‖q - μ‖⁻¹ • (q - μ)⟫ := by
    dsimp only [gradG]
    rw [sum_inner]
    calc (G.card : ℝ) * √(1 - (r / ‖q - μ‖) ^ 2)
        = ∑ _i ∈ G, √(1 - (r / ‖q - μ‖) ^ 2) := by simp
      _ ≤ ∑ i ∈ G, ⟪if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i),
            ‖q - μ‖⁻¹ • (q - μ)⟫ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hgood : ‖P i - μ‖ ≤ r := (mem_filter.mp hi).2
          have hw : ‖μ - P i‖ ≤ r := by rwa [norm_sub_rev]
          have hkey := unit_inner_add_ge_sqrt (x := q - μ) (w := μ - P i) hr hw hr_lt
          have hadd : (q - μ) + (μ - P i) = q - P i := by abel
          have hne_pq : P i ≠ q := by
            intro heq
            apply hkey.1
            rw [hadd, heq, sub_self]
          simp only [hne_pq, ↓reduceIte]
          rw [← hadd]
          exact hkey.2.2
  have hsqrt_ge : (99 / 100 : ℝ) ≤ √(1 - (r / ‖q - μ‖) ^ 2) := by
    have hratio : r / ‖q - μ‖ ≤ 1 / 10 := by
      rw [div_le_iff₀ hD_pos]; linarith
    have hsq : (r / ‖q - μ‖) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hr hD_pos.le) hratio 2
    have hval : (99 / 100 : ℝ) ^ 2 ≤ 1 - (r / ‖q - μ‖) ^ 2 := by nlinarith
    calc (99 / 100 : ℝ) = √((99 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(1 - (r / ‖q - μ‖) ^ 2) := Real.sqrt_le_sqrt hval
  have hgradG_ge : (693 / 1000 : ℝ) * m ≤ ‖gradG‖ := by
    have h1 : ⟪gradG, ‖q - μ‖⁻¹ • (q - μ)⟫ ≤ ‖gradG‖ := by
      calc ⟪gradG, ‖q - μ‖⁻¹ • (q - μ)⟫
          ≤ |⟪gradG, ‖q - μ‖⁻¹ • (q - μ)⟫| := le_abs_self _
        _ ≤ ‖gradG‖ * ‖‖q - μ‖⁻¹ • (q - μ)‖ := abs_real_inner_le_norm _ _
        _ = ‖gradG‖ := by rw [hunit_norm, mul_one]
    have h2 : (693 / 1000 : ℝ) * m ≤ (G.card : ℝ) * √(1 - (r / ‖q - μ‖) ^ 2) := by
      calc (693 / 1000 : ℝ) * m = ((7 / 10 : ℝ) * m) * (99 / 100 : ℝ) := by ring
        _ ≤ (G.card : ℝ) * √(1 - (r / ‖q - μ‖) ^ 2) :=
            mul_le_mul hE hsqrt_ge (by norm_num) (Nat.cast_nonneg _)
    exact h2.trans (hinner_G.trans h1)
  have hB_card : (B.card : ℝ) ≤ (3 / 10 : ℝ) * m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin m => ‖P i - μ‖ ≤ r)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hsumR : (G.card : ℝ) + (B.card : ℝ) = (m : ℝ) := by exact_mod_cast hsum
    linarith
  have hgradB_le : ‖gradB‖ ≤ (3 / 10 : ℝ) * m := by
    calc ‖gradB‖ ≤ ∑ i ∈ B, ‖if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i)‖ :=
          norm_sum_le B _
      _ ≤ ∑ _i ∈ B, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm_norm i
      _ = (B.card : ℝ) := by simp
      _ ≤ (3 / 10 : ℝ) * m := hB_card
  exact ⟨hsplit, hgradG_le, hinner_G, hgradG_ge, hgradB_le⟩

end GeometryHelpers

section Section3Lemmas

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma `lem:eventE`** (`main.tex:313-335`): for `a = 1440`, `b = 50`, `s ≥ 1440 / ε`, and
`m ≥ 50 * log(δ⁻¹)`, event `E` (`goodCount ≥ (7 / 10) * m`) holds with probability at least
`1 - δ`. -/
theorem lem_eventE [Nonempty ι] (A : ι → E) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m s : ℕ} (hs : (1440 : ℝ) / ε ≤ s) (hm : 50 * Real.log δ⁻¹ ≤ m) :
    1 - δ ≤ ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)) m).toOuterMeasure
        {ω | EventE A ε (fun i => empiricalMean A (ω i))}).toReal := by
  classical
  have hs_pos : 0 < s := by
    have h1 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast h1
  set p := Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)
  let score : Fin m → (Fin s → ι) → ℝ :=
    fun _ S => if ‖empiricalMean A S - pointMean A‖ ≤ goodRadius A ε then 1 else 0
  have hscore_icc : ∀ (i : Fin m) (S : Fin s → ι),
      S ∈ p.support → score i S ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ S _
    dsimp only [score]
    split_ifs <;> norm_num
  have hbad : (p.toOuterMeasure {S | ¬ IsGammaGood A ε (1 / 11) (empiricalMean A S)}).toReal ≤
      1 / 10 := by
    have h1 := prob_not_isGammaGood_le A hs_pos hε (by norm_num : (0 : ℝ) < 1 / 11)
    refine h1.trans ?_
    have hse : (1440 : ℝ) ≤ (s : ℝ) * ε := (div_le_iff₀ hε).mp hs
    have hden : (0 : ℝ) < (s : ℝ) * ε * (1 / 11 : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    linarith
  have hgood_one : ∀ i : Fin m, (9 / 10 : ℝ) ≤ ∑ S : Fin s → ι, (p S).toReal * score i S := by
    intro i
    have hsum_eq : ∑ S : Fin s → ι, (p S).toReal * score i S =
        (p.toOuterMeasure {S | IsGammaGood A ε (1 / 11) (empiricalMean A S)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [score]
      simp only [Set.mem_ofPred_eq, isGammaGood_one_eleventh_iff]
    rw [hsum_eq]
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p
      {S | IsGammaGood A ε (1 / 11) (empiricalMean A S)}
    have heq : ({S | IsGammaGood A ε (1 / 11) (empiricalMean A S)} : Set (Fin s → ι))ᶜ =
        {S | ¬ IsGammaGood A ε (1 / 11) (empiricalMean A S)} := rfl
    rw [heq] at hcompl
    linarith
  have hmean : (9 / 10 : ℝ) * m ≤
      ∑ i : Fin m, ∑ S : Fin s → ι, (p S).toReal * score i S := by
    calc (9 / 10 : ℝ) * m = ∑ _i : Fin m, (9 / 10 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin m, ∑ S : Fin s → ι, (p S).toReal * score i S :=
          Finset.sum_le_sum fun i _ => hgood_one i
  have hchern := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (p := fun _ : Fin m => p)
    score hscore_icc (μ := (9 / 10 : ℝ) * m) (δ := (2 / 9 : ℝ)) hmean (by norm_num)
  have hcoeff : (1 - (2 / 9 : ℝ)) * ((9 / 10 : ℝ) * m) = (7 / 10 : ℝ) * m := by ring
  have hexp_eq : -((2 / 9 : ℝ) ^ 2 * ((9 / 10 : ℝ) * m) / 2) = -(m : ℝ) / 45 := by ring
  rw [hcoeff, hexp_eq, ← Cslib.Probability.PMF.iid_eq_pi] at hchern
  have hfail_sub : ({ω : Fin m → Fin s → ι | EventE A ε (fun i => empiricalMean A (ω i))})ᶜ ⊆
      {ω : Fin m → Fin s → ι | ∑ i : Fin m, score i (ω i) ≤ (7 / 10 : ℝ) * m} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, eventE_iff_card_filter_ge, not_le] at hω
    simp only [Set.mem_ofPred_eq]
    have hsum_card : ∑ i : Fin m, score i (ω i) =
        ((Finset.univ.filter fun j : Fin m =>
          ‖empiricalMean A (ω j) - pointMean A‖ ≤ goodRadius A ε).card : ℝ) := by
      dsimp only [score]
      rw [Finset.sum_boole]
    rw [hsum_card]
    exact hω.le
  have hfail_le : ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      ({ω | EventE A ε (fun i => empiricalMean A (ω i))})ᶜ).toReal ≤ δ := by
    calc ((Cslib.Probability.PMF.iid p m).toOuterMeasure
          ({ω | EventE A ε (fun i => empiricalMean A (ω i))})ᶜ).toReal
        ≤ ((Cslib.Probability.PMF.iid p m).toOuterMeasure
            {ω | ∑ i : Fin m, score i (ω i) ≤ (7 / 10 : ℝ) * m}).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.OuterMeasure.mono _ hfail_sub)
      _ ≤ Real.exp (-(m : ℝ) / 45) := hchern
      _ ≤ Real.exp (-Real.log δ⁻¹) := by
          apply Real.exp_le_exp.mpr
          have hlog : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ0 |>.mpr hδ1.le)
          linarith
      _ = δ := by rw [Real.log_inv, neg_neg, Real.exp_log hδ0]
  have htot := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid p m) {ω | EventE A ε (fun i => empiricalMean A (ω i))}
  linarith

/-- **Lemma `lem:gradientnorm` (a)** (`main.tex:342-352,358-395`): conditioned on event `E` (with
`m ≥ 1`), for any point `q` with `‖q - μ‖ > 10 r`, `‖∇(q)‖ > (3 / 10) * m`. -/
theorem lem_gradientnorm_part_a {m : ℕ} (hm : 0 < m) {μ q : E} {r : ℝ} {P : Fin m → E}
    (hr : 0 ≤ r) (hq : 10 * r < ‖q - μ‖)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    (3 / 10 : ℝ) * m < ‖geomMedianGrad P q‖ := by
  classical
  have hne : q ≠ μ := by
    intro h
    rw [h, sub_self, norm_zero] at hq
    linarith
  obtain ⟨hsplit, -, -, hG_ge, hB_le⟩ := grad_good_bad_bounds hr hq.le hne hE
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htri : ‖∑ i ∈ Finset.univ.filter (fun i : Fin m => ‖P i - μ‖ ≤ r),
        (if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i))‖ -
      ‖∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬(‖P i - μ‖ ≤ r)),
        (if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i))‖ ≤
      ‖geomMedianGrad P q‖ := by
    rw [hsplit]
    have := norm_sub_norm_le
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => ‖P i - μ‖ ≤ r),
        (if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i)))
      (-(∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬(‖P i - μ‖ ≤ r)),
        (if P i = q then (0 : E) else ‖q - P i‖⁻¹ • (q - P i))))
    simpa [sub_neg_eq_add, norm_neg] using this
  linarith

/-- **Lemma `lem:gradientnorm` (b)** (`main.tex:342-352,397-414`): conditioned on event `E` (with
`m ≥ 1`), if `‖c - μ‖ ≥ 10 r`, then one `FastGD` step contracts the distance to `μ` by at least
a `0.7` factor: `‖fastGDStep P c - μ‖ ≤ (7 / 10) * ‖c - μ‖`. -/
theorem lem_gradientnorm_part_b {m : ℕ} (hm : 0 < m) {μ c : E} {r : ℝ} {P : Fin m → E}
    (hr : 0 ≤ r) (hc : 10 * r ≤ ‖c - μ‖)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    ‖fastGDStep P c - μ‖ ≤ (7 / 10 : ℝ) * ‖c - μ‖ := by
  classical
  by_cases hcμ : c = μ
  · subst hcμ
    rw [sub_self, norm_zero] at hc ⊢
    have hr0 : r = 0 := by linarith
    subst hr0
    unfold fastGDStep
    dsimp only
    split_ifs with hv
    · simp
    · have hu : ‖‖-geomMedianGrad P c‖⁻¹ • (-geomMedianGrad P c)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hmed := norm_median_proj_sub_le (c := c) hm hu hE
      simpa using hmed
  · obtain ⟨hsplit, hG_le, hinner_G, hG_ge, hB_le⟩ := grad_good_bad_bounds hr hc hcμ hE
    set G := Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r
    set B := Finset.univ.filter fun i : Fin m => ¬(‖P i - μ‖ ≤ r)
    set gradG := ∑ i ∈ G, if P i = c then (0 : E) else ‖c - P i‖⁻¹ • (c - P i)
    set gradB := ∑ i ∈ B, if P i = c then (0 : E) else ‖c - P i‖⁻¹ • (c - P i)
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hD_pos : 0 < ‖c - μ‖ := norm_sub_pos_iff.mpr hcμ
    have hG_pos : 0 < ‖gradG‖ := by linarith
    have hB_lt_G : ‖gradB‖ < ‖gradG‖ := by linarith
    have hgrad_ne : geomMedianGrad P c ≠ 0 := by
      have htri := norm_sub_norm_le gradG (-gradB)
      rw [sub_neg_eq_add, norm_neg, ← hsplit] at htri
      exact norm_pos_iff.mp (by linarith)
    set v := -geomMedianGrad P c
    have hv_ne : v ≠ 0 := neg_ne_zero.mpr hgrad_ne
    set u := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hstep_eq : fastGDStep P c = c + (Cslib.median fun i => ⟪P i - c, u⟫) • u := by
      unfold fastGDStep
      simp only [v, hv_ne, ↓reduceIte, u]
    -- Step 1: ‖c_{j+1} - proj_L(μ)‖ ≤ r
    set projμ := c + ⟪μ - c, u⟫ • u
    have h1 : ‖fastGDStep P c - projμ‖ ≤ r := by
      rw [hstep_eq]
      exact norm_median_proj_sub_le hm hu_norm hE
    -- Step 2: let y be the projection of μ onto the line through c in direction u_G
    set uG := ‖gradG‖⁻¹ • (-gradG)
    have huG_norm : ‖uG‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hG_pos.le), norm_neg,
        inv_mul_cancel₀ hG_pos.ne']
    set t_y := ⟪μ - c, uG⟫
    set y := c + t_y • uG
    -- Show ‖y - μ‖ ≤ r
    have hcos_G : √(1 - (r / ‖c - μ‖) ^ 2) ≤ ⟪‖gradG‖⁻¹ • gradG, ‖c - μ‖⁻¹ • (c - μ)⟫ := by
      rw [inner_smul_left]
      simp only [conj_trivial]
      have h1' : (G.card : ℝ) * √(1 - (r / ‖c - μ‖) ^ 2) ≤ ⟪gradG, ‖c - μ‖⁻¹ • (c - μ)⟫ :=
        hinner_G
      have h2' : ‖gradG‖ * √(1 - (r / ‖c - μ‖) ^ 2) ≤ (G.card : ℝ) * √(1 - (r / ‖c - μ‖) ^ 2) :=
        mul_le_mul_of_nonneg_right hG_le (Real.sqrt_nonneg _)
      have h3' : ‖gradG‖ * √(1 - (r / ‖c - μ‖) ^ 2) ≤ ⟪gradG, ‖c - μ‖⁻¹ • (c - μ)⟫ :=
        h2'.trans h1'
      calc √(1 - (r / ‖c - μ‖) ^ 2)
          = ‖gradG‖⁻¹ * (‖gradG‖ * √(1 - (r / ‖c - μ‖) ^ 2)) := by field_simp
        _ ≤ ‖gradG‖⁻¹ * ⟪gradG, ‖c - μ‖⁻¹ • (c - μ)⟫ :=
            mul_le_mul_of_nonneg_left h3' (inv_nonneg.mpr hG_pos.le)
    have hy_mu : ‖y - μ‖ ≤ r := by
      have hpyth := norm_sub_proj_sq_add (c := c) (p := μ) huG_norm
      have hty_eq : t_y = ‖c - μ‖ * ⟪‖gradG‖⁻¹ • gradG, ‖c - μ‖⁻¹ • (c - μ)⟫ := by
        dsimp only [t_y, uG]
        rw [smul_neg, inner_neg_right, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_comm]
        simp only [conj_trivial]
        have hneg : μ - c = -(c - μ) := by abel
        rw [hneg, inner_neg_right]
        field_simp
      have hcos_nonneg : 0 ≤ ⟪‖gradG‖⁻¹ • gradG, ‖c - μ‖⁻¹ • (c - μ)⟫ :=
        (Real.sqrt_nonneg _).trans hcos_G
      have hcos_sq : 1 - (r / ‖c - μ‖) ^ 2 ≤ ⟪‖gradG‖⁻¹ • gradG, ‖c - μ‖⁻¹ • (c - μ)⟫ ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcos_G 2
        have hnn : 0 ≤ 1 - (r / ‖c - μ‖) ^ 2 := by
          have : r / ‖c - μ‖ ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
          nlinarith [div_nonneg hr hD_pos.le]
        rwa [Real.sq_sqrt hnn] at hsq
      have hty_sq : ‖c - μ‖ ^ 2 - r ^ 2 ≤ t_y ^ 2 := by
        rw [hty_eq, mul_pow]
        have hmul := mul_le_mul_of_nonneg_left hcos_sq (sq_nonneg ‖c - μ‖)
        have hsimp : ‖c - μ‖ ^ 2 * (1 - (r / ‖c - μ‖) ^ 2) = ‖c - μ‖ ^ 2 - r ^ 2 := by
          field_simp
        linarith
      have hnorm_rev : ‖μ - c‖ = ‖c - μ‖ := norm_sub_rev μ c
      have hy_sq : ‖y - μ‖ ^ 2 ≤ r ^ 2 := by
        rw [norm_sub_rev]
        nlinarith [hpyth, hnorm_rev]
      nlinarith [norm_nonneg (y - μ)]
    -- Step 3: project y onto line L (direction u); bound ‖y - proj_L(y)‖ ≤ (1/2) * ‖c - μ‖
    have hangle_G_grad := unit_inner_add_ge_sqrt (x := gradG) (w := gradB)
      (r := ‖gradB‖) (norm_nonneg _) le_rfl hB_lt_G
    have huGu_cos : √(1 - (‖gradB‖ / ‖gradG‖) ^ 2) ≤ ⟪u, uG⟫ := by
      have h1' := hangle_G_grad.2.2
      rw [← hsplit] at h1'
      have hu_eq : u = -(‖geomMedianGrad P c‖⁻¹ • geomMedianGrad P c) := by
        dsimp only [u, v]
        rw [norm_neg, smul_neg]
      have huG_eq : uG = -(‖gradG‖⁻¹ • gradG) := by
        dsimp only [uG]
        rw [smul_neg]
      rw [hu_eq, huG_eq, inner_neg_left, inner_neg_right, neg_neg]
      exact h1'
    set projy := c + ⟪y - c, u⟫ • u
    have hy_projy : ‖y - projy‖ ≤ (1 / 2 : ℝ) * ‖c - μ‖ := by
      have hpyth := norm_sub_proj_sq_add (c := c) (p := y) hu_norm
      have hyc : y - c = t_y • uG := by dsimp only [y]; abel
      have hyc_norm : ‖y - c‖ = |t_y| := by
        rw [hyc, norm_smul, Real.norm_eq_abs, huG_norm, mul_one]
      have hinner_yc : ⟪y - c, u⟫ = t_y * ⟪u, uG⟫ := by
        rw [hyc, inner_smul_left, real_inner_comm]
        simp only [conj_trivial]
      have hcos_sq : 1 - (‖gradB‖ / ‖gradG‖) ^ 2 ≤ ⟪u, uG⟫ ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) huGu_cos 2
        have hnn : 0 ≤ 1 - (‖gradB‖ / ‖gradG‖) ^ 2 := by
          have : ‖gradB‖ / ‖gradG‖ ≤ 1 := (div_le_one hG_pos).mpr hB_lt_G.le
          nlinarith [div_nonneg (norm_nonneg gradB) hG_pos.le]
        rwa [Real.sq_sqrt hnn] at hsq
      have hratio : ‖gradB‖ / ‖gradG‖ ≤ 1 / 2 := by
        rw [div_le_iff₀ hG_pos]
        linarith
      have hty_le : |t_y| ≤ ‖c - μ‖ := by
        dsimp only [t_y]
        calc |⟪μ - c, uG⟫| ≤ ‖μ - c‖ * ‖uG‖ := abs_real_inner_le_norm _ _
          _ = ‖c - μ‖ := by rw [huG_norm, mul_one, norm_sub_rev]
      have hprojy_sq : ‖y - projy‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖c - μ‖) ^ 2 := by
        have h1' : ‖y - projy‖ ^ 2 = t_y ^ 2 * (1 - ⟪u, uG⟫ ^ 2) := by
          have : ‖y - c‖ ^ 2 = t_y ^ 2 := by rw [hyc_norm, sq_abs]
          have : ⟪y - c, u⟫ ^ 2 = t_y ^ 2 * ⟪u, uG⟫ ^ 2 := by rw [hinner_yc, mul_pow]
          linarith
        rw [h1']
        have h2' : 1 - ⟪u, uG⟫ ^ 2 ≤ (‖gradB‖ / ‖gradG‖) ^ 2 := by linarith
        have h3' : (‖gradB‖ / ‖gradG‖) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hG_pos.le) hratio 2
        have h4' : t_y ^ 2 ≤ ‖c - μ‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hty_le 2
        calc t_y ^ 2 * (1 - ⟪u, uG⟫ ^ 2)
            ≤ t_y ^ 2 * (1 / 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (h2'.trans h3') (sq_nonneg _)
          _ ≤ ‖c - μ‖ ^ 2 * (1 / 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4' (by norm_num)
          _ = ((1 / 2 : ℝ) * ‖c - μ‖) ^ 2 := by ring
      nlinarith [norm_nonneg (y - projy)]
    -- Step 4: combine via closest-point optimality ‖projμ - μ‖ ≤ ‖projy - μ‖
    have hprojμ_le : ‖projμ - μ‖ ≤ ‖projy - μ‖ := by
      rw [norm_sub_rev projμ μ, norm_sub_rev projy μ]
      exact norm_sub_lineProj_le_any (c := c) (p := μ) hu_norm ⟪y - c, u⟫
    have hprojy_mu : ‖projy - μ‖ ≤ ‖projy - y‖ + ‖y - μ‖ := by
      have htri := norm_add_le (projy - y) (y - μ)
      simpa [sub_add_sub_cancel] using htri
    have htotal : ‖fastGDStep P c - μ‖ ≤ ‖fastGDStep P c - projμ‖ + ‖projμ - μ‖ := by
      have htri := norm_add_le (fastGDStep P c - projμ) (projμ - μ)
      simpa [sub_add_sub_cancel] using htri
    rw [norm_sub_rev projy y] at hprojy_mu
    linarith

/-- **Lemma `lem:gd-ball`** (`main.tex:420-443`): conditioned on event `E` (with `m ≥ 1`), if
`‖c - μ‖ ≤ 10 r`, then `‖fastGDStep P c - μ‖ ≤ 11 r`. -/
theorem lem_gd_ball {m : ℕ} (hm : 0 < m) {μ c : E} {r : ℝ} {P : Fin m → E}
    (hr : 0 ≤ r) (hc : ‖c - μ‖ ≤ 10 * r)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    ‖fastGDStep P c - μ‖ ≤ 11 * r := by
  unfold fastGDStep
  dsimp only
  split_ifs with hv
  · linarith
  · set v := -geomMedianGrad P c
    set u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    set projμ := c + ⟪μ - c, u⟫ • u
    have h1 : ‖(c + (Cslib.median fun i => ⟪P i - c, u⟫) • u) - projμ‖ ≤ r :=
      norm_median_proj_sub_le hm hu hE
    have h2 : ‖projμ - μ‖ ≤ ‖c - μ‖ := by
      rw [norm_sub_rev projμ μ, norm_sub_rev c μ]
      exact norm_sub_lineProj_le (c := c) (p := μ) hu
    have htri := norm_add_le ((c + (Cslib.median fun i => ⟪P i - c, u⟫) • u) - projμ) (projμ - μ)
    have hcancel : ((c + (Cslib.median fun i => ⟪P i - c, u⟫) • u) - projμ) + (projμ - μ) =
        (c + (Cslib.median fun i => ⟪P i - c, u⟫) • u) - μ := by abel
    rw [hcancel] at htri
    linarith

/-- **Lemma `lem:initialization`** (sharpened form, `main.tex:505-536`): conditioned on event `E`
(with `m ≥ 1`), the coordinate-wise median satisfies `‖coordMedian P - μ‖ ≤ √m * r`. -/
theorem lem_initialization_sqrt {d m : ℕ} (hm : 0 < m)
    {μ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {P : Fin m → EuclideanSpace ℝ (Fin d)}
    (hr : 0 ≤ r)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    ‖coordMedian P - μ‖ ≤ √(m : ℝ) * r := by
  classical
  set G := Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r
  have hcard_gt : Fintype.card (Fin m) < 2 * G.card := card_lt_two_mul_good hm hE
  have hG_nonempty : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, mul_zero, Fintype.card_fin] at hcard_gt
    omega
  have hcoord : ∀ k : Fin d,
      ((coordMedian P) k - μ k) ^ 2 ≤ ∑ i ∈ G, (P i k - μ k) ^ 2 := by
    intro k
    obtain ⟨i_max, hi_max, hmax⟩ := Finset.exists_max_image G (fun i => P i k) hG_nonempty
    obtain ⟨i_min, hi_min, hmin⟩ := Finset.exists_min_image G (fun i => P i k) hG_nonempty
    have hle_max : (coordMedian P) k ≤ P i_max k := by
      apply Cslib.median_le (v := fun i : Fin m => P i k) (b := P i_max k)
      have hsub : G ⊆ Finset.univ.filter (fun i : Fin m => P i k ≤ P i_max k) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, hmax i hi⟩
      have := Finset.card_le_card hsub
      omega
    have hmin_le : P i_min k ≤ (coordMedian P) k := by
      apply Cslib.le_median (v := fun i : Fin m => P i k) (a := P i_min k)
      have hsub : G ⊆ Finset.univ.filter (fun i : Fin m => P i_min k ≤ P i k) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, hmin i hi⟩
      have := Finset.card_le_card hsub
      omega
    have hex : ∃ i ∈ G, ((coordMedian P) k - μ k) ^ 2 ≤ (P i k - μ k) ^ 2 := by
      rcases le_or_gt (μ k) ((coordMedian P) k) with hge | hlt
      · exact ⟨i_max, hi_max, by nlinarith⟩
      · exact ⟨i_min, hi_min, by nlinarith⟩
    obtain ⟨i₀, hi₀, hsq⟩ := hex
    exact hsq.trans (Finset.single_le_sum (fun i _ => sq_nonneg (P i k - μ k)) hi₀)
  have hsq_sum : ‖coordMedian P - μ‖ ^ 2 ≤ (m : ℝ) * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin d, ‖(coordMedian P - μ) k‖ ^ 2
        = ∑ k : Fin d, ((coordMedian P) k - μ k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ k : Fin d, ∑ i ∈ G, (P i k - μ k) ^ 2 :=
          Finset.sum_le_sum fun k _ => hcoord k
      _ = ∑ i ∈ G, ∑ k : Fin d, (P i k - μ k) ^ 2 := Finset.sum_comm
      _ = ∑ i ∈ G, ‖P i - μ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i ∈ G, r ^ 2 := Finset.sum_le_sum fun i hi =>
          pow_le_pow_left₀ (norm_nonneg _) (mem_filter.mp hi).2 2
      _ = (G.card : ℝ) * r ^ 2 := by simp
      _ ≤ (m : ℝ) * r ^ 2 := by
          have hle : G.card ≤ m := by simpa using Finset.card_le_univ G
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (sq_nonneg r)
  have h1 : ‖coordMedian P - μ‖ ≤ √((m : ℝ) * r ^ 2) := by
    calc ‖coordMedian P - μ‖ = √(‖coordMedian P - μ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((m : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq_sum
  rwa [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hr] at h1

/-- **Lemma `lem:initialization`** (`main.tex:505-508`): conditioned on event `E` (with `m ≥ 1`),
the coordinate-wise median satisfies `‖coordMedian P - μ‖ ≤ m * r`. -/
theorem lem_initialization {d m : ℕ} (hm : 0 < m)
    {μ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {P : Fin m → EuclideanSpace ℝ (Fin d)}
    (hr : 0 ≤ r)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card) :
    ‖coordMedian P - μ‖ ≤ (m : ℝ) * r := by
  refine (lem_initialization_sqrt hm hr hE).trans ?_
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt : √(m : ℝ) ≤ (m : ℝ) := by
    have : √(m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  exact mul_le_mul_of_nonneg_right hsqrt hr

/-- Deterministic ball-persistence invariant: once an iterate lies within `11 r` of `μ`, every
subsequent `FastGD` iterate remains within `11 r` of `μ`. -/
theorem fastGDStep_iterate_le_eleven_of_le {m : ℕ} (hm : 0 < m) {μ : E} {r : ℝ} {P : Fin m → E}
    (hr : 0 ≤ r)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card)
    {c : E} (hc : ‖c - μ‖ ≤ 11 * r) :
    ∀ k : ℕ, ‖(fastGDStep P)^[k] c - μ‖ ≤ 11 * r := by
  intro k
  induction k generalizing c with
  | zero => simpa using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rcases le_or_gt ‖c - μ‖ (10 * r) with hle | hgt
    · exact lem_gd_ball hm hr hle hE
    · have hcon := lem_gradientnorm_part_b hm hr hgt.le hE
      linarith

/-- Deterministic convergence of `FastGD`: under event `E`, after `T` iterations with
`(7 / 10)^T * m ≤ 10` (in particular `T ≥ 3 * log m`), `‖fastGD T P - μ‖ ≤ 11 r`. -/
theorem fastGD_accuracy_of_eventE {d m : ℕ} (hm : 0 < m)
    {μ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {P : Fin m → EuclideanSpace ℝ (Fin d)}
    (hr : 0 ≤ r)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card)
    {T : ℕ} (hT : (7 / 10 : ℝ) ^ T * m ≤ 10) :
    ‖fastGD T P - μ‖ ≤ 11 * r := by
  have hmain : ∀ k : ℕ,
      ‖(fastGDStep P)^[k] (coordMedian P) - μ‖ ≤ 11 * r ∨
      ‖(fastGDStep P)^[k] (coordMedian P) - μ‖ ≤ (7 / 10 : ℝ) ^ k * (m * r) := by
    intro k
    induction k with
    | zero =>
      right
      simpa using lem_initialization hm hr hE
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hball | hfar
      · left
        have := fastGDStep_iterate_le_eleven_of_le hm hr hE hball 1
        simpa using this
      · rcases le_or_gt ‖(fastGDStep P)^[k] (coordMedian P) - μ‖ (10 * r) with hle | hgt
        · left
          exact lem_gd_ball hm hr hle hE
        · right
          have hcon := lem_gradientnorm_part_b hm hr hgt.le hE
          calc ‖fastGDStep P ((fastGDStep P)^[k] (coordMedian P)) - μ‖
              ≤ (7 / 10 : ℝ) * ‖(fastGDStep P)^[k] (coordMedian P) - μ‖ := hcon
            _ ≤ (7 / 10 : ℝ) * ((7 / 10 : ℝ) ^ k * (m * r)) :=
                mul_le_mul_of_nonneg_left hfar (by norm_num)
            _ = (7 / 10 : ℝ) ^ (k + 1) * (m * r) := by ring
  unfold fastGD
  rcases hmain T with hball | hfar
  · exact hball
  · calc ‖(fastGDStep P)^[T] (coordMedian P) - μ‖
        ≤ (7 / 10 : ℝ) ^ T * (m * r) := hfar
      _ = ((7 / 10 : ℝ) ^ T * m) * r := by ring
      _ ≤ 10 * r := mul_le_mul_of_nonneg_right hT hr
      _ ≤ 11 * r := by linarith

/-- Elementary exponential bound: if `3 * log m ≤ T`, then `(7 / 10) ^ T * m ≤ 10`. -/
private theorem seven_tenths_pow_mul_le_ten {m T : ℕ} (hm : 0 < m)
    (hT : 3 * Real.log m ≤ T) : (7 / 10 : ℝ) ^ T * m ≤ 10 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow3 : (7 / 10 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    have he : Real.exp 1 < (10 / 7 : ℝ) ^ 3 := by
      have h1 := Real.exp_one_lt_d9
      norm_num at h1 ⊢
      linarith
    have hcube : (7 / 10 : ℝ) ^ 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      have h1 : (7 / 10 : ℝ) ^ 3 = ((10 / 7 : ℝ) ^ 3)⁻¹ := by norm_num
      rw [h1]
      exact (inv_le_inv₀ (by positivity) (Real.exp_pos 1)).mpr he.le
    have h3 : (7 / 10 : ℝ) ^ 3 ≤ (Real.exp (-(1 / 3 : ℝ))) ^ 3 := by
      rw [← Real.exp_nat_mul]
      simpa [show (3 : ℕ) * (-(1 / 3 : ℝ)) = -1 by norm_num] using hcube
    have hle : (7 / 10 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      by_contra hlt
      push Not at hlt
      have hgt : (Real.exp (-(1 / 3 : ℝ))) ^ 3 < (7 / 10 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
      linarith
    exact hle
  have h1 : (7 / 10 : ℝ) ^ T ≤ Real.exp (-(T : ℝ) / 3) := by
    calc (7 / 10 : ℝ) ^ T
        ≤ (Real.exp (-(1 / 3 : ℝ))) ^ T := pow_le_pow_left₀ (by norm_num) hpow3 T
      _ = Real.exp ((T : ℕ) * (-(1 / 3 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(T : ℝ) / 3) := by ring_nf
  have h2 : Real.exp (-(T : ℝ) / 3) * m ≤ 1 := by
    calc Real.exp (-(T : ℝ) / 3) * m
        ≤ Real.exp (-Real.log m) * m := by
          gcongr
          linarith
      _ = (m : ℝ)⁻¹ * m := by rw [Real.exp_neg, Real.exp_log hm_pos]
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  nlinarith

/-- **Theorem `thm:grad-descent`** (general `δ ∈ (0, 1)` form, `main.tex:295-301,539-551`):
Algorithm 1 (`meanEstimatePMF`) run with Algorithm 2 (`fastGD`) outputs a `(1 + ε)`-approximate
Euclidean mean with probability at least `1 - δ` whenever `s ≥ 1440 / ε`, `m ≥ 50 * log δ⁻¹`,
and `T ≥ 3 * log m`. -/
theorem thm_grad_descent_general {d : ℕ} [Nonempty ι] (A : ι → EuclideanSpace ℝ (Fin d))
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m s T : ℕ} (hs : (1440 : ℝ) / ε ≤ s) (hm : 50 * Real.log δ⁻¹ ≤ m)
    (hT : 3 * Real.log m ≤ T) :
    1 - δ ≤ ((meanEstimatePMF A m s (fastGD T)).toOuterMeasure
      {c | IsApproxMean A ε c}).toReal := by
  have hm_pos : 0 < m := by
    have hlog : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv₀ hδ0 |>.mpr hδ1)
    have h1 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast h1
  refine (lem_eventE A hε hδ0 hδ1 hs hm).trans ?_
  refine meanEstimatePMF_prob_ge A m s (fastGD T) {P | EventE A ε P} {c | IsApproxMean A ε c} ?_
  intro P hE
  classical
  rw [Set.mem_ofPred_eq, eventE_iff_card_filter_ge] at hE
  apply isApproxMean_of_le_eleven_goodRadius A hε.le
  exact fastGD_accuracy_of_eventE hm_pos (goodRadius_nonneg A ε) hE
    (seven_tenths_pow_mul_le_ten hm_pos hT)

/-- **Theorem `thm:grad-descent`** (`main.tex:295-301`): Algorithm 1 (`meanEstimatePMF`) run with
Algorithm 2 (`fastGD`) outputs a `(1 + ε)`-approximate Euclidean mean with probability at least
`1 - δ` when `δ ∈ (0, 1/4]`, `s = ⌈1440 / ε⌉`, `m = ⌈50 * log δ⁻¹⌉`, and
`T ≥ 45 * log (log δ⁻¹)`. -/
theorem thm_grad_descent {d : ℕ} [Nonempty ι] (A : ι → EuclideanSpace ℝ (Fin d))
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {T : ℕ} (hT : 45 * Real.log (Real.log δ⁻¹) ≤ T) :
    1 - δ ≤ ((meanEstimatePMF A ⌈50 * Real.log δ⁻¹⌉₊ ⌈(1440 : ℝ) / ε⌉₊
      (fastGD T)).toOuterMeasure {c | IsApproxMean A ε c}).toReal := by
  have hδ1 : δ < 1 := by linarith
  set x := Real.log δ⁻¹
  have hx_ge : Real.log 4 ≤ x :=
    Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hδ0]; linarith)
  have hx_gt1 : 1 < x := by
    have h4 : (1 : ℝ) < Real.log 4 := by
      have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
    linarith
  have hlogx_ge : (3 / 10 : ℝ) ≤ Real.log x := by
    have he : Real.exp (3 / 10 : ℝ) ≤ Real.log 4 := by
      have h1 : Real.exp (3 / 10 : ℝ) ≤ 136 / 100 := by
        have := Real.exp_bound (x := (3 / 10 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
          pow_zero, div_one, zero_add, pow_one, Nat.cast_ofNat] at this
        have h2 := (abs_le.mp this).2
        norm_num at h2 ⊢
        linarith
      have h2 : (137 / 100 : ℝ) ≤ Real.log 4 := by
        have hexp1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
        have hexp_frac : Real.exp (37 / 100 : ℝ) ≤ 147 / 100 := by
          have := Real.exp_bound (x := (37 / 100 : ℝ)) (n := 3) (by norm_num) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
            pow_zero, div_one, zero_add, pow_one, Nat.cast_ofNat] at this
          have hb := (abs_le.mp this).2
          norm_num at hb ⊢
          linarith
        have hprod : Real.exp (137 / 100 : ℝ) < 4 := by
          rw [show (137 / 100 : ℝ) = 1 + 37 / 100 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos (37 / 100 : ℝ)]
        exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hprod).le
      linarith
    have hpos4 : 0 < Real.log 4 := lt_of_lt_of_le (Real.exp_pos _) he
    have hlog4 : (3 / 10 : ℝ) ≤ Real.log (Real.log 4) :=
      (Real.le_log_iff_exp_le hpos4).mpr he
    exact hlog4.trans (Real.log_le_log hpos4 hx_ge)
  set m := ⌈50 * x⌉₊
  have hm_le : (m : ℝ) ≤ 51 * x := by
    have h1 : (m : ℝ) < 50 * x + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hlogm : 3 * Real.log m ≤ 45 * Real.log x := by
    have hm_pos : (0 : ℝ) < m := by
      have : 50 * x ≤ (m : ℝ) := Nat.le_ceil _
      linarith
    have hlog51 : Real.log 51 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (271 / 100 : ℝ) ^ 4 ≤ Real.exp 4 := by
        calc (271 / 100 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      norm_num at h4 ⊢
      linarith
    have h1 : Real.log m ≤ Real.log (51 * x) := Real.log_le_log hm_pos hm_le
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith
  exact thm_grad_descent_general A hε hδ0 hδ1 (Nat.le_ceil _) (Nat.le_ceil _)
    (hlogm.trans hT)

/-- Running time bound of Theorem `thm:grad-descent` (`main.tex:298-300,544-550`):
for `ε ∈ (0, 1]`, `δ ∈ (0, 1/4]`, `d ≥ 1`, `s = ⌈1440 / ε⌉`, `m = ⌈50 * log δ⁻¹⌉`, and
`T = ⌈45 * log (log δ⁻¹)⌉`,
`fastGDTime m s T d ≤ 80000 * (ε⁻¹ + log (log δ⁻¹)) * log δ⁻¹ * d`. -/
theorem fastGDTime_bound {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {d : ℕ} (hd : 1 ≤ d) :
    (fastGDTime ⌈50 * Real.log δ⁻¹⌉₊ ⌈(1440 : ℝ) / ε⌉₊
      ⌈45 * Real.log (Real.log δ⁻¹)⌉₊ d : ℝ) ≤
      80000 * (ε⁻¹ + Real.log (Real.log δ⁻¹)) * Real.log δ⁻¹ * d := by
  set x := Real.log δ⁻¹
  have hx_ge1 : 1 ≤ x := by
    have h4 : (1 : ℝ) < Real.log 4 := by
      have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
    have hx4 : Real.log 4 ≤ x :=
      Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hδ0]; linarith)
    linarith
  have hlogx_pos : 0 < Real.log x := by
    have h4 : (1 : ℝ) < Real.log 4 := by
      have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
    have hx4 : Real.log 4 ≤ x :=
      Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hδ0]; linarith)
    exact Real.log_pos (by linarith)
  have hinv_ge1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
  have hm_le : (⌈50 * x⌉₊ : ℝ) ≤ 51 * x := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 50 * x by linarith)
    linarith
  have hs_le : (⌈(1440 : ℝ) / ε⌉₊ : ℝ) ≤ 1441 * ε⁻¹ := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1440 / ε by positivity)
    have hdiv : (1440 : ℝ) / ε = 1440 * ε⁻¹ := div_eq_mul_inv 1440 ε
    linarith
  have hT_le : (⌈45 * Real.log x⌉₊ : ℝ) ≤ 45 * Real.log x + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 45 * Real.log x by linarith)
    linarith
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm_ge1 : (1 : ℝ) ≤ ⌈50 * x⌉₊ := by
    have : 50 * x ≤ (⌈50 * x⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  unfold fastGDTime
  push_cast
  have hmd : (⌈50 * x⌉₊ : ℝ) + (d : ℝ) ≤ 2 * (⌈50 * x⌉₊ : ℝ) * d := by nlinarith
  have h1 : (⌈50 * x⌉₊ : ℝ) * (⌈(1440 : ℝ) / ε⌉₊ : ℝ) * d ≤
      (51 * x) * (1441 * ε⁻¹) * d := by
    gcongr
  have h2 : (⌈50 * x⌉₊ : ℝ) * d ≤ 51 * x * d := by gcongr
  have h3 : (⌈45 * Real.log x⌉₊ : ℝ) * (3 * (⌈50 * x⌉₊ : ℝ) * d + ⌈50 * x⌉₊ + d) ≤
      (45 * Real.log x + 1) * (5 * (51 * x) * d) := by
    have hinner : 3 * (⌈50 * x⌉₊ : ℝ) * d + ⌈50 * x⌉₊ + d ≤ 5 * (51 * x) * d := by
      have : (⌈50 * x⌉₊ : ℝ) * d ≤ (51 * x) * d := by gcongr
      nlinarith
    exact mul_le_mul hT_le hinner (by positivity) (by linarith)
  nlinarith

/-- Existence of a geometric median of any finite family of points in `ℝ^d`. -/
theorem exists_geomMedian {d m : ℕ} (P : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ c : EuclideanSpace ℝ (Fin d), IsGeomMedian P c := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨0, fun x => by simp [geomMedianObj]⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    set R : ℝ := 2 * (∑ i : Fin m, ‖P i‖) + 1
    have hR_nonneg : 0 ≤ R := by
      have : 0 ≤ ∑ i : Fin m, ‖P i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
      isCompact_closedBall 0 R
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
    have hcont : Continuous (geomMedianObj P) := by
      unfold geomMedianObj
      fun_prop
    obtain ⟨c, hc_mem, hc_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    refine ⟨c, fun x => ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hc_min hx
    · have h0_le : geomMedianObj P c ≤ geomMedianObj P 0 :=
        hc_min (Metric.mem_closedBall_self hR_nonneg)
      have h0_eq : geomMedianObj P 0 = ∑ i : Fin m, ‖P i‖ := by
        simp [geomMedianObj]
      have hx_gt : R < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
      let i₀ : Fin m := ⟨0, hm_pos⟩
      have hi₀_le : ‖P i₀‖ ≤ ∑ i : Fin m, ‖P i‖ :=
        Finset.single_le_sum (fun i _ => norm_nonneg (P i)) (mem_univ i₀)
      have hterm : ‖x‖ - ‖P i₀‖ ≤ ‖P i₀ - x‖ := by
        have := norm_sub_norm_le x (P i₀)
        rwa [norm_sub_rev] at this
      have hsum_ge : ‖P i₀ - x‖ ≤ geomMedianObj P x :=
        Finset.single_le_sum (fun i _ => norm_nonneg (P i - x)) (mem_univ i₀)
      linarith

/-- Deterministic accuracy of any geometric median under event `E` (`main.tex:556`):
if `m ≥ 1`, `|G| ≥ (7 / 10) * m`, and `c` is a geometric median of `P`, then `‖c - μ‖ ≤ 10 * r`.
This holds without assuming differentiability at `c` (handling co-located points directly). -/
theorem geomMedian_dist_le_of_eventE {m : ℕ} (hm : 0 < m) {μ c : E} {r : ℝ} {P : Fin m → E}
    (hr : 0 ≤ r)
    (hE : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r).card)
    (hmed : IsGeomMedian P c) :
    ‖c - μ‖ ≤ 10 * r := by
  classical
  by_contra hgt
  push Not at hgt
  have hD_pos : 0 < ‖c - μ‖ := by linarith
  have hne : c ≠ μ := norm_sub_pos_iff.mp hD_pos
  have hr_lt : r < ‖c - μ‖ := by linarith
  set G := Finset.univ.filter fun i : Fin m => ‖P i - μ‖ ≤ r
  set B := Finset.univ.filter fun i : Fin m => ¬(‖P i - μ‖ ≤ r)
  set v := ‖c - μ‖⁻¹ • (μ - c)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD_pos.le),
      norm_sub_rev μ c, inv_mul_cancel₀ hD_pos.ne']
  -- Choose a small step t > 0 so that every good point's distance decreases by at least (98/100) t
  set t : ℝ := (1 / 100 : ℝ) * ‖c - μ‖
  have ht_pos : 0 < t := by positivity
  have hgood_drop : ∀ i ∈ G, ‖P i - (c + t • v)‖ ≤ ‖P i - c‖ - (98 / 100 : ℝ) * t := by
    intro i hi
    have hgood : ‖P i - μ‖ ≤ r := (mem_filter.mp hi).2
    have hw : ‖μ - P i‖ ≤ r := by rwa [norm_sub_rev]
    have hkey := unit_inner_add_ge_sqrt (x := c - μ) (w := μ - P i) hr hw hr_lt
    have hadd : (c - μ) + (μ - P i) = c - P i := by abel
    have hcp_pos : 0 < ‖c - P i‖ := by
      have h1 : ‖c - μ‖ - ‖μ - P i‖ ≤ ‖c - P i‖ := by
        have := norm_sub_norm_le (c - μ) (P i - μ)
        simpa [sub_sub_sub_cancel_right, norm_sub_rev (P i) μ] using this
      linarith
    have hcp_ge : (9 / 10 : ℝ) * ‖c - μ‖ ≤ ‖c - P i‖ := by
      have h1 : ‖c - μ‖ - ‖μ - P i‖ ≤ ‖c - P i‖ := by
        have := norm_sub_norm_le (c - μ) (P i - μ)
        simpa [sub_sub_sub_cancel_right, norm_sub_rev (P i) μ] using this
      linarith
    have hsqrt_ge : (99 / 100 : ℝ) ≤ √(1 - (r / ‖c - μ‖) ^ 2) := by
      have hratio : r / ‖c - μ‖ ≤ 1 / 10 := by
        rw [div_le_iff₀ hD_pos]; linarith
      have hsq : (r / ‖c - μ‖) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hr hD_pos.le) hratio 2
      have hval : (99 / 100 : ℝ) ^ 2 ≤ 1 - (r / ‖c - μ‖) ^ 2 := by nlinarith
      calc (99 / 100 : ℝ) = √((99 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √(1 - (r / ‖c - μ‖) ^ 2) := Real.sqrt_le_sqrt hval
    have hcos : (99 / 100 : ℝ) * ‖c - P i‖ ≤ ⟪P i - c, v⟫ := by
      have h1 := hsqrt_ge.trans hkey.2.2
      rw [hadd, inner_smul_left, inner_smul_right] at h1
      simp only [conj_trivial] at h1
      have hinner_eq : ⟪P i - c, v⟫ = ‖c - μ‖⁻¹ * ⟪c - P i, c - μ⟫ := by
        dsimp only [v]
        rw [inner_smul_right, show P i - c = -(c - P i) by abel, show μ - c = -(c - μ) by abel,
          inner_neg_left, inner_neg_right, neg_neg]
      rw [hinner_eq]
      have h2 := mul_le_mul_of_nonneg_left h1 hcp_pos.le
      have hsimp : ‖c - P i‖ * (‖c - P i‖⁻¹ * (‖c - μ‖⁻¹ * ⟪c - P i, c - μ⟫)) =
          ‖c - μ‖⁻¹ * ⟪c - P i, c - μ⟫ := by field_simp
      linarith
    have ht_eq : t = (1 / 100 : ℝ) * ‖c - μ‖ := rfl
    have hsq_le : ‖P i - (c + t • v)‖ ^ 2 ≤ (‖P i - c‖ - (98 / 100 : ℝ) * t) ^ 2 := by
      have hsplit : P i - (c + t • v) = (P i - c) - t • v := by abel
      rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm,
        mul_one, inner_smul_right]
      have hrev : ‖P i - c‖ = ‖c - P i‖ := norm_sub_rev (P i) c
      rw [hrev]
      nlinarith
    have hrhs_nonneg : 0 ≤ ‖P i - c‖ - (98 / 100 : ℝ) * t := by
      rw [norm_sub_rev]
      nlinarith
    nlinarith [norm_nonneg (P i - (c + t • v))]
  have hbad_inc : ∀ i ∈ B, ‖P i - (c + t • v)‖ ≤ ‖P i - c‖ + t := by
    intro i _
    have hsplit : P i - (c + t • v) = (P i - c) + (-(t • v)) := by abel
    calc ‖P i - (c + t • v)‖ ≤ ‖P i - c‖ + ‖-(t • v)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖P i - c‖ + t := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm, mul_one]
  have hB_card : (B.card : ℝ) ≤ (3 / 10 : ℝ) * m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin m => ‖P i - μ‖ ≤ r)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hsumR : (G.card : ℝ) + (B.card : ℝ) = (m : ℝ) := by exact_mod_cast hsum
    linarith
  have hobj_lt : geomMedianObj P (c + t • v) < geomMedianObj P c := by
    unfold geomMedianObj
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ‖P i - μ‖ ≤ r),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ‖P i - μ‖ ≤ r)]
    have hG_sum : ∑ i ∈ G, ‖P i - (c + t • v)‖ ≤
        (∑ i ∈ G, ‖P i - c‖) - (G.card : ℝ) * ((98 / 100 : ℝ) * t) := by
      calc ∑ i ∈ G, ‖P i - (c + t • v)‖
          ≤ ∑ i ∈ G, (‖P i - c‖ - (98 / 100 : ℝ) * t) := Finset.sum_le_sum hgood_drop
        _ = (∑ i ∈ G, ‖P i - c‖) - (G.card : ℝ) * ((98 / 100 : ℝ) * t) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hB_sum : ∑ i ∈ B, ‖P i - (c + t • v)‖ ≤ (∑ i ∈ B, ‖P i - c‖) + (B.card : ℝ) * t := by
      calc ∑ i ∈ B, ‖P i - (c + t • v)‖
          ≤ ∑ i ∈ B, (‖P i - c‖ + t) := Finset.sum_le_sum hbad_inc
        _ = (∑ i ∈ B, ‖P i - c‖) + (B.card : ℝ) * t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    nlinarith
  linarith [hmed (c + t • v)]

/-- **Corollary `cor:alg2`** (`main.tex:558-561`): for `a = 1440`, `b = 50`, `s ≥ 1440 / ε`,
and `m ≥ 50 * log δ⁻¹`, any geometric median aggregation routine `gmed` (which exists by
`exists_geomMedian`) produces a `(1 + ε)`-approximate Euclidean mean with probability at least
`1 - δ`. -/
theorem cor_alg2 {d : ℕ} [Nonempty ι] (A : ι → EuclideanSpace ℝ (Fin d))
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m s : ℕ} (hs : (1440 : ℝ) / ε ≤ s) (hm : 50 * Real.log δ⁻¹ ≤ m)
    (gmed : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hgmed : ∀ P, IsGeomMedian P (gmed P)) :
    1 - δ ≤ ((meanEstimatePMF A m s gmed).toOuterMeasure {c | IsApproxMean A ε c}).toReal := by
  have hm_pos : 0 < m := by
    have hlog : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv₀ hδ0 |>.mpr hδ1)
    have h1 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast h1
  refine (lem_eventE A hε hδ0 hδ1 hs hm).trans ?_
  refine meanEstimatePMF_prob_ge A m s gmed {P | EventE A ε P} {c | IsApproxMean A ε c} ?_
  intro P hE
  classical
  rw [Set.mem_ofPred_eq, eventE_iff_card_filter_ge] at hE
  apply isApproxMean_of_le_eleven_goodRadius A hε.le
  have h10 := geomMedian_dist_le_of_eventE hm_pos (goodRadius_nonneg A ε) hE (hgmed P)
  linarith [goodRadius_nonneg A ε]

end Section3Lemmas

end Papers.arxiv_2406_05254
