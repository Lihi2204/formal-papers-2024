module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertMordukhovich

import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Exact Distance Penalization and Mordukhovich Subdifferential of the Distance Function

Formalization of exact Lipschitz distance penalization, the Mordukhovich normal-cone representation
via the distance function (Lemma 2, `\label{lemma4}`), and the convex distance subdifferential
inclusion (Theorem 4, `\label{teo2}`) for G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex
Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 2 (`main.tex` lines 289–292, 335–355).

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Exact distance penalization (`\cite[Lemma 2.1]{minami}`)**:
  `isLocalMin_add_mul_infDist_of_isLocalMinOn_lipschitzOnWith`,
  `isLocalMin_add_mul_infDist_of_isMinOn_lipschitzOnWith`.
- **Distance function subdifferential and normal-cone representation**:
  `hilbertMordukhovichSubdiffReal_infDist_subset_closedBall`,
  `zero_mem_hilbertFrechetSubdiffReal_infDist`, `zero_mem_hilbertMordukhovichSubdiffReal_infDist`,
  `hilbertMordukhovichNormalCone_eq_iUnion_smul_subdiff_infDist`,
  `hilbertMordukhovichSubdiffReal_infDist_subset_normalCone`,
  `hilbertMordukhovichSubdiffReal_infDist_subset`.

## Source correspondence

- `main.tex` lines 289–292 (`\cite[Lemma 2.1]{minami}`):
  `isLocalMin_add_mul_infDist_of_isLocalMinOn_lipschitzOnWith`,
  `isLocalMin_add_mul_infDist_of_isMinOn_lipschitzOnWith`.
- `main.tex` lines 337–342 (`\label{lemma4}`, Lemma 2):
  `hilbertMordukhovichNormalCone_eq_iUnion_smul_subdiff_infDist`.
- `main.tex` lines 346–355 (`\label{teo2}`, Theorem 4):
  `hilbertMordukhovichSubdiffReal_infDist_subset`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Exact Lipschitz distance penalization (`\cite[Lemma 2.1]{minami}`) -/

section ExactDistancePenalization

/-- **Exact Lipschitz distance penalization**: if `φ : E → ℝ` is `L`-Lipschitz on `Metric.ball x₀ r`
(`r > 0`) and `x₀ ∈ S` minimizes `φ` on `S ∩ Metric.ball x₀ r`, then `x₀` is an unconstrained
local minimizer of `x ↦ φ x + L * Metric.infDist x S`. -/
theorem isLocalMin_add_mul_infDist_of_isLocalMinOn_lipschitzOnWith {E : Type*}
    [PseudoMetricSpace E] {S : Set E} {φ : E → ℝ} {L : ℝ≥0} {x₀ : E} {r : ℝ}
    (hx₀ : x₀ ∈ S) (hr : 0 < r) (hLip : LipschitzOnWith L φ (Metric.ball x₀ r))
    (hmin : ∀ y ∈ S ∩ Metric.ball x₀ r, φ x₀ ≤ φ y) :
    IsLocalMin (fun x ↦ φ x + (L : ℝ) * Metric.infDist x S) x₀ := by
  have hS_ne : S.Nonempty := ⟨x₀, hx₀⟩
  have hinf0 : Metric.infDist x₀ S = 0 := Metric.infDist_zero_of_mem hx₀
  filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hr)] with x hx
  change φ x₀ + (L : ℝ) * Metric.infDist x₀ S ≤ φ x + (L : ℝ) * Metric.infDist x S
  rw [hinf0, mul_zero, add_zero]
  have hx_lt : dist x x₀ < r / 2 := Metric.mem_ball.mp hx
  have hx_ball : x ∈ Metric.ball x₀ r := Metric.mem_ball.mpr (hx_lt.trans (half_lt_self hr))
  set δ : ℝ := r / 2 - dist x x₀
  have hδ : 0 < δ := sub_pos.mpr hx_lt
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ' : ℝ := min δ (ε / ((L : ℝ) + 1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos hε (by positivity))
  obtain ⟨c', hc'S, hc'_lt⟩ :=
    (Metric.infDist_lt_iff (x := x) hS_ne).mp (lt_add_of_pos_right _ hδ')
  have hc'_x : dist c' x < dist x x₀ + δ' := by
    rw [dist_comm]
    linarith [Metric.infDist_le_dist_of_mem (x := x) hx₀]
  have hc'_ball : c' ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball]
    have htri := dist_triangle c' x x₀
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    dsimp [δ] at hδ'_le
    linarith
  have hφ_lip' : φ c' - φ x ≤ (L : ℝ) * dist x c' := by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hLip) c' hc'_ball x hx_ball
    rw [Real.dist_eq, dist_comm c' x] at hd
    exact (le_abs_self _).trans hd
  have hmul' : (L : ℝ) * dist x c' ≤ (L : ℝ) * (Metric.infDist x S + δ') :=
    mul_le_mul_of_nonneg_left hc'_lt.le L.coe_nonneg
  have hLδ' : (L : ℝ) * δ' ≤ ε := by
    calc (L : ℝ) * δ' ≤ ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ'.le (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  linarith [hmin c' ⟨hc'S, hc'_ball⟩]

/-- Global-minimizer specialization of `isLocalMin_add_mul_infDist_of_isLocalMinOn_lipschitzOnWith`.
-/
theorem isLocalMin_add_mul_infDist_of_isMinOn_lipschitzOnWith {E : Type*}
    [PseudoMetricSpace E] {S : Set E} {φ : E → ℝ} {L : ℝ≥0} {x₀ : E} {r : ℝ}
    (hx₀ : x₀ ∈ S) (hr : 0 < r) (hLip : LipschitzOnWith L φ (Metric.ball x₀ r))
    (hmin : ∀ y ∈ S, φ x₀ ≤ φ y) :
    IsLocalMin (fun x ↦ φ x + (L : ℝ) * Metric.infDist x S) x₀ :=
  isLocalMin_add_mul_infDist_of_isLocalMinOn_lipschitzOnWith hx₀ hr hLip fun y hy ↦ hmin y hy.1

end ExactDistancePenalization

/-! ### 2. Distance function subdifferential and normal-cone formula (Lemma 2 & Theorem 4) -/

section DistanceSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every Mordukhovich subgradient of `z ↦ Metric.infDist z Ω` lies in `Metric.closedBall 0 1`. -/
theorem hilbertMordukhovichSubdiffReal_infDist_subset_closedBall (Ω : Set H) (x : H) :
    hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x ⊆ Metric.closedBall 0 1 := by
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  have hLip : LipschitzOnWith 1 (fun z : H ↦ Metric.infDist z Ω) Set.univ := by
    refine (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).lipschitzOnWith
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := Ω)],
      by rw [dist_comm a b]
         linarith [Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := Ω)]⟩
  simpa only [NNReal.coe_one] using
    norm_le_of_mem_hilbertMordukhovichSubdiffReal Filter.univ_mem hLip hw

/-- At any `x ∈ Ω`, `0 ∈ hilbertFrechetSubdiffReal (fun z ↦ Metric.infDist z Ω) x`. -/
theorem zero_mem_hilbertFrechetSubdiffReal_infDist {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    (0 : H) ∈ hilbertFrechetSubdiffReal (fun z ↦ Metric.infDist z Ω) x := by
  refine zero_mem_hilbertFrechetSubdiffReal_of_isLocalMin (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Metric.infDist_zero_of_mem hx]
  exact Metric.infDist_nonneg

/-- At any `x ∈ Ω`, `0 ∈ hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x`. -/
theorem zero_mem_hilbertMordukhovichSubdiffReal_infDist {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    (0 : H) ∈ hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x :=
  hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal _ x
    (zero_mem_hilbertFrechetSubdiffReal_infDist hx)

private lemma norm_add_sub_le_of_norm_eq {u p d : H} {r t : ℝ} (hr : 0 < r)
    (hup : ‖u - p‖ = r) (hd : ‖d‖ = 1) (ht0 : 0 ≤ t) (htr : 2 * t ≤ r) :
    ‖u + t • d - p‖ ≤ r + ⟪r⁻¹ • (u - p), t • d⟫_ℝ + t ^ 2 / (2 * r) := by
  set e : H := r⁻¹ • (u - p)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hup, inv_mul_cancel₀ hr.ne']
  have he_inner : ⟪u - p, d⟫_ℝ = r * ⟪e, d⟫_ℝ := by
    dsimp [e]; rw [real_inner_smul_left]; field_simp [hr.ne']
  have hcs : |⟪e, d⟫_ℝ| ≤ 1 := by
    simpa [he_norm, hd] using abs_real_inner_le_norm e d
  have hrhs_nn : 0 ≤ r + ⟪e, t • d⟫_ℝ + t ^ 2 / (2 * r) := by
    rw [inner_smul_right]; have : -1 ≤ ⟪e, d⟫_ℝ := (abs_le.1 hcs).1
    have h1 : 0 ≤ r + t * ⟪e, d⟫_ℝ := by nlinarith
    positivity
  have hsq : ‖u + t • d - p‖ ^ 2 ≤ (r + ⟪e, t • d⟫_ℝ + t ^ 2 / (2 * r)) ^ 2 := by
    have h1 : u + t • d - p = (u - p) + t • d := by abel
    rw [h1, norm_add_sq_real, hup, inner_smul_right, he_inner, norm_smul,
      Real.norm_of_nonneg ht0, hd, mul_one, inner_smul_right]
    have hdiv : r * (t ^ 2 / (2 * r)) = t ^ 2 / 2 := by field_simp [hr.ne']
    nlinarith [sq_nonneg (⟪e, d⟫_ℝ * t + t ^ 2 / (2 * r))]
  nlinarith [norm_nonneg (u + t • d - p)]

private lemma mem_epsNormalSet_toDual_of_mem_frechetSubdiffReal_infDist [CompleteSpace H]
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ : IsClosed Ω) {u v : H}
    (hv : v ∈ hilbertFrechetSubdiffReal (fun z ↦ Metric.infDist z Ω) u) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ Ω, dist p u ≤ Metric.infDist u Ω + 2 * ε ∧
      InnerProductSpace.toDual ℝ H v ∈ epsNormalSet (3 * ε) Ω p := by
  by_cases huΩ : u ∈ Ω
  · refine ⟨u, huΩ, by simp [Metric.infDist_zero_of_mem huΩ, hε.le], ?_⟩
    rw [mem_epsNormalSet_iff_exists_pos]
    refine ⟨by positivity, huΩ, fun η hη ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv) (min (3 * ε) η) (by positivity))
    refine ⟨δ, hδ, fun y hyΩ hy_norm ↦ ?_⟩
    have htest := hball (y := y) (by rwa [dist_eq_norm])
    rw [Metric.infDist_zero_of_mem huΩ, Metric.infDist_zero_of_mem hyΩ, zero_add] at htest
    rw [InnerProductSpace.toDual_apply_apply]
    have hmin_le : min (3 * ε) η ≤ 3 * ε + η := by linarith [min_le_left (3 * ε) η]
    have hmul := mul_le_mul_of_nonneg_right hmin_le (norm_nonneg (y - u))
    linarith
  · have hinf_pos : 0 < Metric.infDist u Ω :=
      (hΩ.notMem_iff_infDist_pos hne).mp huΩ
    obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff.1
      ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 hv) (ε / 4) (by positivity))
    let δ₀ : ℝ := min 1 (min (ε / 4) (min (Metric.infDist u Ω / 2) (ρ₁ / 2)))
    have hδ₀ : 0 < δ₀ := lt_min zero_lt_one
      (lt_min (by positivity) (lt_min (half_pos hinf_pos) (half_pos hρ₁)))
    have hδ₀_one : δ₀ ≤ 1 := min_le_left _ _
    have hδ₀_ε : δ₀ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₀_inf : 2 * δ₀ ≤ Metric.infDist u Ω := by
      have h1 : δ₀ ≤ min (Metric.infDist u Ω / 2) (ρ₁ / 2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : min (Metric.infDist u Ω / 2) (ρ₁ / 2) ≤ Metric.infDist u Ω / 2 := min_le_left _ _
      linarith
    have hδ₀_ρ : δ₀ < ρ₁ :=
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
        (half_lt_self hρ₁)
    obtain ⟨c₀, hc₀Ω, hc₀_lt⟩ :=
      (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right _ (pow_pos hδ₀ 3))
    have hcont_dist : LowerSemicontinuous (fun c : Ω ↦ dist u (c : H)) :=
      (continuous_const.dist continuous_subtype_val).lowerSemicontinuous
    have hbd_dist : ∀ c : Ω, Metric.infDist u Ω ≤ dist u (c : H) :=
      fun c ↦ Metric.infDist_le_dist_of_mem c.2
    have : CompleteSpace Ω := hΩ.completeSpace_coe
    obtain ⟨p, hp_ineq, hp_dist, hp_min, _⟩ := exists_ekeland_two_param hcont_dist hbd_dist
      (pow_pos hδ₀ 3) hδ₀ (x₀ := ⟨c₀, hc₀Ω⟩) hc₀_lt.le
    have hratio : δ₀ ^ 3 / δ₀ = δ₀ ^ 2 := by field_simp [hδ₀.ne']
    have hδ₀_sq_le_δ₀ : δ₀ ^ 2 ≤ δ₀ := by nlinarith [hδ₀_one]
    have hp_ekel : ∀ y ∈ Ω, dist u p.1 ≤ dist u y + δ₀ * dist y p.1 := by
      intro y hyΩ
      by_cases hy_eq : (⟨y, hyΩ⟩ : Ω) = p
      · have hval : y = p.1 := congrArg Subtype.val hy_eq
        subst hval; simp
      · have h1 := (hp_min ⟨y, hyΩ⟩ hy_eq).le
        rw [hratio] at h1
        change dist u p.1 ≤ dist u y + δ₀ ^ 2 * dist y p.1 at h1
        have hmul : δ₀ ^ 2 * dist y p.1 ≤ δ₀ * dist y p.1 :=
          mul_le_mul_of_nonneg_right hδ₀_sq_le_δ₀ dist_nonneg
        linarith
    set r : ℝ := dist u p.1
    have hr_ge_inf : Metric.infDist u Ω ≤ r := Metric.infDist_le_dist_of_mem p.2
    have hr_pos : 0 < r := lt_of_lt_of_le hinf_pos hr_ge_inf
    have hr_lt : r < Metric.infDist u Ω + δ₀ ^ 3 := by
      rw [hratio] at hp_ineq
      have hnn : 0 ≤ δ₀ ^ 2 * dist p ⟨c₀, hc₀Ω⟩ := mul_nonneg (sq_nonneg δ₀) dist_nonneg
      linarith
    let e : H := r⁻¹ • (u - p.1)
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), ← dist_eq_norm,
        inv_mul_cancel₀ hr_pos.ne']
    have he_normal : ∀ y ∈ Ω, ‖y - p.1‖ < min r (2 * δ₀ * r) →
        ⟪e, y - p.1⟫_ℝ ≤ 2 * δ₀ * ‖y - p.1‖ := by
      intro y hyΩ hy_small
      have hy_le_r : ‖y - p.1‖ ≤ r := (lt_min_iff.1 hy_small).1.le
      have hy_le_2dr : ‖y - p.1‖ ≤ 2 * δ₀ * r := (lt_min_iff.1 hy_small).2.le
      have hy_dist : r - δ₀ * ‖y - p.1‖ ≤ ‖u - y‖ := by
        have h1 := hp_ekel y hyΩ
        simp only [dist_eq_norm] at h1
        linarith
      have hnonneg : 0 ≤ r - δ₀ * ‖y - p.1‖ := by nlinarith
      have hsq : (r - δ₀ * ‖y - p.1‖) ^ 2 ≤ ‖u - y‖ ^ 2 := by nlinarith
      have hnorm_expand : ‖u - y‖ ^ 2 = r ^ 2 - 2 * r * ⟪e, y - p.1⟫_ℝ + ‖y - p.1‖ ^ 2 := by
        have hsub : u - y = (u - p.1) - (y - p.1) := by abel
        rw [hsub, norm_sub_sq_real, ← dist_eq_norm u p.1]
        have he_in : ⟪u - p.1, y - p.1⟫_ℝ = r * ⟪e, y - p.1⟫_ℝ := by
          dsimp [e]; rw [real_inner_smul_left]; field_simp [hr_pos.ne']
        change r ^ 2 - 2 * ⟪u - p.1, y - p.1⟫_ℝ + ‖y - p.1‖ ^ 2 = _
        rw [he_in]; ring
      rw [hnorm_expand] at hsq
      have h2r : 2 * r * ⟪e, y - p.1⟫_ℝ ≤ 2 * r * (2 * δ₀ * ‖y - p.1‖) := by
        nlinarith [sq_nonneg (δ₀ * ‖y - p.1‖), norm_nonneg (y - p.1)]
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * r)).1 h2r
    have hve_norm : ‖v - e‖ ≤ 2 * δ₀ + ε / 4 := by
      by_cases hve0 : v - e = 0
      · rw [hve0, norm_zero]; positivity
      · have hve_pos : 0 < ‖v - e‖ := norm_pos_iff.2 hve0
        let d : H := ‖v - e‖⁻¹ • (v - e)
        have hd_norm : ‖d‖ = 1 := by
          dsimp [d]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hve_pos.le),
            inv_mul_cancel₀ hve_pos.ne']
        let t : ℝ := δ₀ ^ 2
        have ht_pos : 0 < t := sq_pos_of_pos hδ₀
        have ht_le_δ₀ : t ≤ δ₀ := hδ₀_sq_le_δ₀
        have htd_norm : ‖t • d‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hd_norm, mul_one]
        have h1 := hb₁ (y := u + t • d) (by
          rw [dist_eq_norm, add_sub_cancel_left, htd_norm]; exact ht_le_δ₀.trans_lt hδ₀_ρ)
        simp only [add_sub_cancel_left, htd_norm] at h1
        have hinf_le : Metric.infDist (u + t • d) Ω ≤ ‖u + t • d - p.1‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem p.2
        have h2 : ‖u + t • d - p.1‖ ≤ r + ⟪e, t • d⟫_ℝ + t ^ 2 / (2 * r) :=
          norm_add_sub_le_of_norm_eq hr_pos (dist_eq_norm u p.1).symm hd_norm
            ht_pos.le (by linarith)
        have hsq_div : t ^ 2 / (2 * r) ≤ (δ₀ / 4) * t := by
          rw [div_le_iff₀ (by positivity)]
          have ht_sq : t ^ 2 = δ₀ * (δ₀ * t) := by dsimp [t]; ring
          rw [ht_sq]
          nlinarith
        have hcube : δ₀ ^ 3 = δ₀ * t := by dsimp [t]; ring
        have hsub_t : ⟪v - e, t • d⟫_ℝ ≤ δ₀ * t + (δ₀ / 4) * t + (ε / 4) * t := by
          rw [inner_sub_left]; linarith
        have hinner_d : ⟪v - e, t • d⟫_ℝ = t * ‖v - e‖ := by
          dsimp [d]; rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hve_pos.ne']
        rw [hinner_d] at hsub_t
        rw [← mul_le_mul_iff_right₀ ht_pos]
        nlinarith
    refine ⟨p.1, p.2, ?_, ?_⟩
    · have hpu : dist p.1 u ≤ dist p.1 c₀ + dist c₀ u := dist_triangle p.1 c₀ u
      have hp_c0 : dist p.1 c₀ ≤ δ₀ := by simpa [Subtype.dist_eq, hratio] using hp_dist
      rw [dist_comm c₀ u] at hpu
      have hδ₀_cube_le : δ₀ ^ 3 ≤ ε := by nlinarith [hδ₀_one, hδ₀_ε, sq_nonneg δ₀]
      linarith
    · rw [mem_epsNormalSet_iff_exists_pos]
      refine ⟨by positivity, p.2, fun η hη ↦ ?_⟩
      refine ⟨min r (2 * δ₀ * r), by positivity, fun y hyΩ hy_lt ↦ ?_⟩
      rw [InnerProductSpace.toDual_apply_apply]
      have hsplit : ⟪v, y - p.1⟫_ℝ = ⟪v - e, y - p.1⟫_ℝ + ⟪e, y - p.1⟫_ℝ := by
        rw [← inner_add_left, sub_add_cancel]
      have hcs1 : ⟪v - e, y - p.1⟫_ℝ ≤ ‖v - e‖ * ‖y - p.1‖ := real_inner_le_norm _ _
      have h1 : ⟪v - e, y - p.1⟫_ℝ ≤ (2 * δ₀ + ε / 4) * ‖y - p.1‖ :=
        hcs1.trans (mul_le_mul_of_nonneg_right hve_norm (norm_nonneg _))
      have h2 := he_normal y hyΩ hy_lt
      nlinarith [norm_nonneg (y - p.1)]

/-- **Lemma 2 (`\label{lemma4}`, `main.tex` line 337)**: for any nonempty closed subset `Ω` of a
complete real Hilbert space `H` and any `x ∈ Ω`,
`hilbertMordukhovichNormalCone Ω x = ⋃ (lam : ℝ) (_ : 0 < lam),
  lam • hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x`. -/
theorem hilbertMordukhovichNormalCone_eq_iUnion_smul_subdiff_infDist [CompleteSpace H]
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ : IsClosed Ω) {x : H} (hx : x ∈ Ω) :
    hilbertMordukhovichNormalCone Ω x =
      ⋃ (lam : ℝ) (_ : 0 < lam),
        lam • hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x := by
  ext w; simp only [mem_iUnion, exists_prop]; constructor
  · intro hw
    by_cases hw0 : w = 0
    · subst hw0
      exact ⟨1, zero_lt_one, 0, zero_mem_hilbertMordukhovichSubdiffReal_infDist hx, smul_zero 1⟩
    · rcases mem_hilbertMordukhovichNormalCone_iff.1 hw with ⟨_, u, v, huΩ, hu, hv, hweak⟩
      obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
      let M : ℝ := max M₀ 0
      let lam : ℝ := M + 2
      have hlam_pos : 0 < lam := by dsimp [lam, M]; linarith [le_max_right M₀ 0]
      refine ⟨lam, hlam_pos, lam⁻¹ • w, ?_, smul_inv_smul₀ hlam_pos.ne' w⟩
      rw [mem_hilbertMordukhovichSubdiffReal_iff]
      refine ⟨u, fun n ↦ lam⁻¹ • v n, fun n ↦ ?_, hu, ?_, ?_⟩
      · rw [mem_hilbertFrechetSubdiffReal_iff_eventually]; intro ε hε
        let ε' : ℝ := min ε (1 / lam)
        have hε' : 0 < ε' := lt_min hε (div_pos zero_lt_one hlam_pos)
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
          (eventually_nhdsWithin_iff.1
            ((mem_hilbertFrechetNormalCone_iff_eventually.1 (hv n)).2 (lam * ε') (by positivity)))
        have hloc_min : IsLocalMin
            (fun z ↦ (-⟪v n, z - u n⟫_ℝ + (lam * ε') * ‖z - u n‖) + lam * Metric.infDist z Ω)
            (u n) := by
          have hLip : LipschitzOnWith (Real.toNNReal lam)
              (fun z ↦ -⟪v n, z - u n⟫_ℝ + (lam * ε') * ‖z - u n‖) (Metric.ball (u n) δ) := by
            refine LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_
            rw [Real.coe_toNNReal _ hlam_pos.le, Real.dist_eq, dist_eq_norm]
            have hvn_le : ‖v n‖ ≤ M := (hM₀ (v n) (mem_range_self n)).trans (le_max_left M₀ 0)
            have h1 : |⟪v n, b - a⟫_ℝ| ≤ M * ‖a - b‖ := by
              rw [norm_sub_rev a b]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right hvn_le (norm_nonneg _))
            have h2 : |‖a - u n‖ - ‖b - u n‖| ≤ ‖a - b‖ := by
              simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - u n) (b - u n)
            have hsplit : (-⟪v n, a - u n⟫_ℝ + (lam * ε') * ‖a - u n‖) -
                (-⟪v n, b - u n⟫_ℝ + (lam * ε') * ‖b - u n‖) =
                ⟪v n, b - a⟫_ℝ + (lam * ε') * (‖a - u n‖ - ‖b - u n‖) := by
              have hinner : ⟪v n, b - a⟫_ℝ = ⟪v n, b - u n⟫_ℝ - ⟪v n, a - u n⟫_ℝ := by
                have hba : (b - u n) - (a - u n) = b - a := by abel
                rw [← hba, inner_sub_right]
              rw [hinner]; ring
            have htri := abs_add_le (⟪v n, b - a⟫_ℝ) ((lam * ε') * (‖a - u n‖ - ‖b - u n‖))
            rw [hsplit]
            rw [abs_mul, abs_of_nonneg (mul_nonneg hlam_pos.le hε'.le)] at htri
            have hlam_eps : lam * ε' ≤ 1 :=
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam_pos.le).trans_eq
                (mul_div_cancel₀ 1 hlam_pos.ne')
            have hcoeff : M + lam * ε' ≤ lam := by dsimp [lam]; linarith
            have hmul2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hlam_pos.le hε'.le)
            nlinarith [norm_nonneg (a - b)]
          simpa only [Real.coe_toNNReal lam hlam_pos.le] using
            isLocalMin_add_mul_infDist_of_isLocalMinOn_lipschitzOnWith (huΩ n) hδ hLip
              fun y ⟨hyΩ, hy_ball⟩ ↦ by
                have hineq := hball hy_ball hyΩ
                simp only [sub_self, inner_zero_right, neg_zero, norm_zero, mul_zero, add_zero]
                linarith
        filter_upwards [hloc_min, Metric.ball_mem_nhds (u n) zero_lt_one] with y hy _
        change (-⟪v n, u n - u n⟫_ℝ + (lam * ε') * ‖u n - u n‖) + lam * Metric.infDist (u n) Ω ≤
          (-⟪v n, y - u n⟫_ℝ + (lam * ε') * ‖y - u n‖) + lam * Metric.infDist y Ω at hy
        rw [Metric.infDist_zero_of_mem (huΩ n), sub_self, inner_zero_right, neg_zero, norm_zero,
          mul_zero, add_zero, zero_add] at hy
        have hdiv := (div_le_div_iff_of_pos_right hlam_pos).2 hy
        have heq : (-⟪v n, y - u n⟫_ℝ + (lam * ε') * ‖y - u n‖ + lam * Metric.infDist y Ω) / lam =
            -(⟪lam⁻¹ • v n, y - u n⟫_ℝ - ε' * ‖y - u n‖) + Metric.infDist y Ω := by
          rw [real_inner_smul_left]; field_simp [hlam_pos.ne']; ring
        rw [mul_zero, zero_div, heq] at hdiv
        rw [Metric.infDist_zero_of_mem (huΩ n)]
        have hε'_le : ε' ≤ ε := min_le_left _ _
        nlinarith [norm_nonneg (y - u n)]
      · rw [Metric.infDist_zero_of_mem hx]
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦
          (Metric.infDist_zero_of_mem (huΩ n)).symm
      · exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ by
          simpa only [map_smul, smul_eq_mul] using
            (tendsto_const_nhds (x := lam⁻¹)).mul
              (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak L)
  · rintro ⟨lam, hlam, w₀, hw₀, rfl⟩
    refine smul_mem_hilbertMordukhovichNormalCone hlam.le ?_
    rw [mem_hilbertMordukhovichNormalCone_iff_toDual_of_isClosed hΩ, mem_mordukhovichNormalCone_iff]
    rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw₀ with ⟨u, v, hv, hu, _, hweak⟩
    have happrox : ∀ n : ℕ, ∃ p ∈ Ω, dist p (u n) ≤ Metric.infDist (u n) Ω + 2 / ((n : ℝ) + 1) ∧
        InnerProductSpace.toDual ℝ H (v n) ∈ epsNormalSet (3 / ((n : ℝ) + 1)) Ω p := fun n ↦
      mem_epsNormalSet_toDual_of_mem_frechetSubdiffReal_infDist hne hΩ (hv n) (by positivity)
    choose p hpΩ hp_dist hp_norm using happrox
    have hp_lim : Tendsto p atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu (ε / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 6)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hu_n : dist (u n) x < ε / 3 := hN₁ n ((le_max_left _ _).trans hn)
      have hinf_n : Metric.infDist (u n) Ω < ε / 3 :=
        (Metric.infDist_le_dist_of_mem hx).trans_lt hu_n
      have h2_n : 2 / ((n : ℝ) + 1) < ε / 3 := by
        have hle : (N₂ : ℝ) ≤ n := Nat.cast_le.2 ((le_max_right _ _).trans hn)
        have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by gcongr
        have h2eq : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
        linarith
      calc dist (p n) x ≤ dist (p n) (u n) + dist (u n) x := dist_triangle (p n) (u n) x
        _ < (ε / 3 + ε / 3) + ε / 3 := by linarith [hp_dist n]
        _ = ε := by ring
    have hweakDual : Tendsto
        (fun n ↦ WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H (v n))) atTop
        (𝓝 (WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H w₀))) := by
      rw [tendsto_iff_forall_eval_tendsto_topDualPairing]; intro z
      have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak (innerSL ℝ z)
      change Tendsto (fun n ↦ ⟪z, v n⟫_ℝ) atTop (𝓝 ⟪z, w₀⟫_ℝ) at hev
      have hw₀_eval :
          (topDualPairing ℝ H) (WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H w₀)) z =
            ⟪z, w₀⟫_ℝ :=
        (real_inner_comm w₀ z).symm
      rw [hw₀_eval]
      exact hev.congr fun n ↦ real_inner_comm (v n) z
    exact ⟨hx, p, fun n ↦ 3 / ((n : ℝ) + 1), fun n ↦ InnerProductSpace.toDual ℝ H (v n),
      fun _ ↦ by positivity,
      by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ),
      hpΩ, hp_lim, hp_norm, hweakDual⟩

/-- Every Mordukhovich subgradient of `z ↦ Metric.infDist z Ω` at `x ∈ Ω` belongs to
`hilbertMordukhovichNormalCone Ω x` for any nonempty closed subset `Ω` of a complete real Hilbert
space `H`. -/
theorem hilbertMordukhovichSubdiffReal_infDist_subset_normalCone [CompleteSpace H]
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ : IsClosed Ω) {x : H} (hx : x ∈ Ω) :
    hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x ⊆
      hilbertMordukhovichNormalCone Ω x := by
  intro w hw
  have hmem : w ∈ ⋃ (lam : ℝ) (_ : 0 < lam),
      lam • hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x := by
    simp only [mem_iUnion, exists_prop]
    exact ⟨1, zero_lt_one, w, hw, one_smul ℝ w⟩
  rwa [← hilbertMordukhovichNormalCone_eq_iUnion_smul_subdiff_infDist hne hΩ hx] at hmem

/-- **Theorem 4 (`\label{teo2}`, `main.tex` line 346)**: for any nonempty closed subset `Ω` of a
complete real Hilbert space `H` and any `x ∈ Ω`,
`hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x ⊆
  Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω x`.
(In the paper `Ω` is also assumed convex; the inclusion holds for every nonempty closed `Ω`.) -/
theorem hilbertMordukhovichSubdiffReal_infDist_subset [CompleteSpace H]
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ : IsClosed Ω) {x : H} (hx : x ∈ Ω) :
    hilbertMordukhovichSubdiffReal (fun z ↦ Metric.infDist z Ω) x ⊆
      Metric.closedBall 0 1 ∩ hilbertMordukhovichNormalCone Ω x :=
  subset_inter (hilbertMordukhovichSubdiffReal_infDist_subset_closedBall Ω x)
    (hilbertMordukhovichSubdiffReal_infDist_subset_normalCone hne hΩ hx)

end DistanceSubdifferential

end Papers.arxiv_2403_09922
