module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Prochno, Carsten Schütt, Mathias
   Sonnleitner, Elisabeth M. Werner, "Random approximation of convex bodies in Hausdorff
   metric", arXiv:2404.02870v1, https://arxiv.org/abs/2404.02870v1, DOI:
   https://doi.org/10.1007/s00208-025-03186-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RandomPolytope.GlasauerSchneider

import PaperLib.Geometry.RandomPolytope.HausdorffAttainment

/-!
# Random Boundary Approximation of Smooth Convex Bodies and Polytopes

Expected Hausdorff approximation rates for random polytopes spanned by $n$ independent uniform
boundary points on general convex bodies in finite-dimensional Euclidean spaces of dimension
$d \ge 2$:
* **Smooth $C^3_+$ convex bodies**: exact asymptotic limit
  $(n / \log n)^{2 / (d - 1)} \mathbb{E}[\delta_H(K, K_n)] \to c_K \in (0, \infty)$, higher
  $L^p$-moment convergence ($p \ge 1$), closed-form evaluation $c_{B_2^2} = \pi^2 / 2$ on the
  planar unit disk, and divergence of the smooth rescaling on full-dimensional polytopes.
* **Equal-radius triangle altitude**: for two boundary points at equal distance $\rho > 0$ from a
  vertex $v$ enclosing angle $\alpha \in (0, \pi)$, the altitude from $v$ to $\mathrm{aff}\{x, y\}$
  and $[x, y]$ equals $\rho \sqrt{1 + \cos \alpha} / \sqrt{2}$.
* **Full-dimensional convex polytopes**: Bárány's uniform lower tail bound and two-sided
  expected Hausdorff approximation rate $\mathbb{E}[\delta_H(Q, Q_n)] \asymp n^{-1 / (d - 1)}$
  (both for `Set E` and `ConvexBody E`), together with an active planar unit-square witness and
  the dimension-one sharpness witness on $[0, 1] \subseteq \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2404_02870.proposition_smooth_expected_hausdorffDist`
* `Papers.arxiv_2404_02870.proposition_smooth_rpow_hausdorffDist`
* `Papers.arxiv_2404_02870.proposition_smooth_unitBall_two`
* `Papers.arxiv_2404_02870.proposition_smooth_polytope_divergence`
* `Papers.arxiv_2404_02870.infDist_affineSpan_pair_eq_of_equal_dist`
* `Papers.arxiv_2404_02870.infDist_segment_eq_of_equal_dist`
* `Papers.arxiv_2404_02870.proposition_barany_polytope_lower_tail`
* `Papers.arxiv_2404_02870.proposition_barany_polytope_hausdorffDist`
* `Papers.arxiv_2404_02870.proposition_barany_convexBody_polytope_hausdorffDist`
* `Papers.arxiv_2404_02870.proposition_barany_unitSquare_witness`
* `Papers.arxiv_2404_02870.proposition_barany_dim_one_sharpness`

## Source correspondence

Source paper: `2024-04-03_convex-app-hausdorff.tex`:
* Proposition 1 (lines 109–116, proof lines 651–718):
  `proposition_smooth_expected_hausdorffDist`, `proposition_smooth_rpow_hausdorffDist`,
  `proposition_smooth_unitBall_two`, `proposition_smooth_polytope_divergence`.
* Equal-radius triangle altitude formula (Proof of Proposition 2, line 770):
  `infDist_affineSpan_pair_eq_of_equal_dist`, `infDist_segment_eq_of_equal_dist`.
* Proposition 2 (lines 151–156, proof lines 720–773):
  `proposition_barany_polytope_lower_tail`, `proposition_barany_polytope_hausdorffDist`,
  `proposition_barany_convexBody_polytope_hausdorffDist`, `proposition_barany_unitSquare_witness`,
  `proposition_barany_dim_one_sharpness`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2404_02870

/-! ### 1. Smooth `C³_+` convex bodies -/

section SmoothBodies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a `C³_+` convex body `K` in a finite-dimensional real inner product space of dimension
`d ≥ 2`, the uniform Glasauer–Schneider constant `c_K` is strictly positive, coincides with the
weighted constant at constant density `(μHE[d - 1] (frontier K)).toReal⁻¹`, and satisfies
`(n / log n) ^ (2 / (d - 1)) * E[δ_H(K, K_n)] → c_K` under uniform boundary sampling. -/
theorem proposition_smooth_expected_hausdorffDist
    (hdim : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E) (hK : K.IsC3Plus) :
    let cK := K.glasauerSchneiderUniformConst (hK.isC2Plus.isSmooth hdim)
    0 < cK ∧
    cK = K.glasauerSchneiderConst (hK.isC2Plus.isSmooth hdim)
      (fun _ : E ↦ ((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal)⁻¹) ∧
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure (K : Set E) n))
      atTop (𝓝 cK) :=
  ⟨hK.isC2Plus.glasauerSchneiderUniformConst_pos hdim,
    (hK.isC2Plus.glasauerSchneiderConst_const_eq_uniform hdim).symm,
    K.tendsto_integral_glasauer_schneider_uniform hdim hK⟩

/-- For a `C³_+` convex body `K` in dimension `d ≥ 2` and any `p ≥ 1`, under uniform boundary
sampling the rescaled `L^p`-moment `(n / log n) ^ (2 * p / (d - 1)) * E[δ_H(K, K_n) ^ p]`
converges to `c_K ^ p > 0`. -/
theorem proposition_smooth_rpow_hausdorffDist
    (hdim : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E) (hK : K.IsC3Plus) {p : ℝ} (hp : 1 ≤ p) :
    let cK := K.glasauerSchneiderUniformConst (hK.isC2Plus.isSmooth hdim)
    0 < cK ^ p ∧
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) * p / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) ^ p
          ∂(Convex.boundarySampleMeasure (K : Set E) n))
      atTop (𝓝 (cK ^ p)) :=
  ⟨Real.rpow_pos_of_pos (hK.isC2Plus.glasauerSchneiderUniformConst_pos hdim) p,
    K.tendsto_integral_rpow_glasauer_schneider_uniform hdim hK hp⟩

/-- Sharpness contrast for smooth boundary approximation: on any full-dimensional convex polytope
`Q ⊆ E` in dimension `d ≥ 2`, the smoothly rescaled expected Hausdorff distance
`(n / log n) ^ (2 / (d - 1)) * E[δ_H(Q, Q_n)]` diverges to `+∞`. -/
theorem proposition_smooth_polytope_divergence
    (hdim : 2 ≤ Module.finrank ℝ E) {Q : Set E} (hQ : Convex.IsPolytope Q)
    (hInt : (interior Q).Nonempty) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure Q n))
      atTop atTop :=
  ConvexBody.tendsto_integral_polytope_smooth_scale_atTop hdim hQ hInt

end SmoothBodies

/-- Active `C³_+` witness and concrete evaluation on the planar closed unit disk
`ConvexBody.unitBall 2`: it is of class `C³_+`, its uniform boundary measure is a probability
measure, its uniform Glasauer–Schneider constant equals `π ^ 2 / 2`, and
`(n / log n) ^ 2 * E[δ_H(B₂², K_n)] → π ^ 2 / 2` as `n → ∞`. -/
theorem proposition_smooth_unitBall_two :
    let K := ConvexBody.unitBall 2
    K.IsC3Plus ∧
    IsProbabilityMeasure (Convex.boundaryUniformMeasure (K : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    K.glasauerSchneiderUniformConst
        ((ConvexBody.isC2Plus_unitBall 2).isSmooth finrank_euclideanSpace_fin.ge) =
      Real.pi ^ 2 / 2 ∧
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ (2 : ℕ) *
        ∫ ω, Metric.hausdorffDist (K : Set (EuclideanSpace ℝ (Fin 2)))
          (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure (K : Set (EuclideanSpace ℝ (Fin 2))) n))
      atTop (𝓝 (Real.pi ^ 2 / 2)) := by
  dsimp only
  have hC3 : (ConvexBody.unitBall 2).IsC3Plus :=
    ConvexBody.glasauerSchneiderConst_unitBall_two_uniform.1
  obtain ⟨hpos, hfin⟩ :=
    hC3.isC2Plus.euclideanHausdorffMeasure_frontier_pos_and_lt_top finrank_euclideanSpace_fin.ge
  have hlim := (proposition_smooth_expected_hausdorffDist finrank_euclideanSpace_fin.ge
    (ConvexBody.unitBall 2) hC3).2.2
  rw [ConvexBody.glasauerSchneiderUniformConst_unitBall_two] at hlim
  refine ⟨hC3, Convex.isProbabilityMeasure_boundaryUniformMeasure hpos hfin,
    ConvexBody.glasauerSchneiderUniformConst_unitBall_two _, ?_⟩
  refine hlim.congr fun n ↦ ?_
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat,
    show (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-! ### 2. Equal-radius triangle altitude formula -/

section EqualRadiusAltitude

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma equal_dist_altitude_simplify {ρ α : ℝ} (hρ : 0 < ρ)
    (hα : α ∈ Set.Ioo 0 Real.pi) :
    ρ * ρ * Real.sin α / Real.sqrt (ρ ^ 2 + ρ ^ 2 - 2 * ρ * ρ * Real.cos α) =
      ρ * Real.sqrt (1 + Real.cos α) / Real.sqrt 2 := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hcos_sq_lt : Real.cos α ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsin]
  have hsub_pos : 0 < 1 - Real.cos α := by nlinarith
  have hadd_pos : 0 < 1 + Real.cos α := by nlinarith
  have hsin_eq : Real.sin α = Real.sqrt (1 - Real.cos α) * Real.sqrt (1 + Real.cos α) := by
    rw [← Real.sqrt_mul hsub_pos.le,
      show (1 - Real.cos α) * (1 + Real.cos α) = Real.sin α ^ 2 by linear_combination -hsc,
      Real.sqrt_sq hsin.le]
  have hden_eq : Real.sqrt (ρ ^ 2 + ρ ^ 2 - 2 * ρ * ρ * Real.cos α) =
      ρ * (Real.sqrt 2 * Real.sqrt (1 - Real.cos α)) := by
    rw [show ρ ^ 2 + ρ ^ 2 - 2 * ρ * ρ * Real.cos α = ρ ^ 2 * (2 * (1 - Real.cos α)) by ring,
      Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsin_eq, hden_eq]
  have hsqrt_sub_ne : Real.sqrt (1 - Real.cos α) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hsqrt_two_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hρ.ne', hsqrt_sub_ne, hsqrt_two_ne]

/-- Equal-radius triangle altitude to the affine line: if `x` and `y` lie at equal distance `ρ > 0`
from `v` in a real inner product space with angle `α ∈ (0, π)` (`⟪x - v, y - v⟫ = ρ ^ 2 * cos α`),
then `infDist v (affineSpan ℝ {x, y}) = ρ * √(1 + cos α) / √2`. -/
theorem infDist_affineSpan_pair_eq_of_equal_dist {v x y : E} {ρ α : ℝ} (hρ : 0 < ρ)
    (hx : ‖x - v‖ = ρ) (hy : ‖y - v‖ = ρ) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hinner : ⟪x - v, y - v⟫ = ρ ^ 2 * Real.cos α) :
    Metric.infDist v (affineSpan ℝ ({x, y} : Set E) : Set E) =
      ρ * Real.sqrt (1 + Real.cos α) / Real.sqrt 2 := by
  have h := Metric.infDist_affineSpan_pair_eq (hx.symm ▸ hρ) (hy.symm ▸ hρ) hα
    (by rw [hx, hy, ← sq]; exact hinner)
  rw [hx, hy] at h
  exact h.trans (equal_dist_altitude_simplify hρ hα)

/-- Equal-radius triangle altitude to the closed segment: if `x` and `y` lie at equal distance
`ρ > 0` from `v` with angle `α ∈ (0, π)` (`⟪x - v, y - v⟫ = ρ ^ 2 * cos α`), then the orthogonal
projection lies on `[x, y]` and `infDist v (segment ℝ x y) = ρ * √(1 + cos α) / √2`. -/
theorem infDist_segment_eq_of_equal_dist {v x y : E} {ρ α : ℝ} (hρ : 0 < ρ)
    (hx : ‖x - v‖ = ρ) (hy : ‖y - v‖ = ρ) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hinner : ⟪x - v, y - v⟫ = ρ ^ 2 * Real.cos α) :
    Metric.infDist v (segment ℝ x y) = ρ * Real.sqrt (1 + Real.cos α) / Real.sqrt 2 := by
  have hcos : ρ * Real.cos α ≤ ρ := by nlinarith [Real.cos_le_one α]
  have h := Metric.infDist_segment_eq_of_le_mul_cos (hx.symm ▸ hρ) (hy.symm ▸ hρ) hα
    (by rw [hx, hy, ← sq]; exact hinner) (by rw [hx, hy]; exact hcos) (by rw [hx, hy]; exact hcos)
  rw [hx, hy] at h
  exact h.trans (equal_dist_altitude_simplify hρ hα)

end EqualRadiusAltitude

/-! ### 3. Full-dimensional convex polytopes -/

section Polytopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform lower tail bound for random boundary approximation of a full-dimensional convex
polytope `Q ⊆ E` in dimension `d ≥ 2`: there exists `c₀ > 0` such that for all `n ≥ 1`,
`δ_H(Q, Q_n) ≥ c₀ * n ^ (-1 / (d - 1))` holds with probability at least `1 / 2`. -/
theorem proposition_barany_polytope_lower_tail
    (hdim : 2 ≤ Module.finrank ℝ E) {Q : Set E} (hQ : Convex.IsPolytope Q)
    (hInt : (interior Q).Nonempty) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (1 / 2) ≤
        Convex.boundarySampleMeasure Q n
          {ω | c₀ * (n : ℝ) ^ (-(1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ≤
            Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω)} :=
  hQ.exists_barany_hausdorffDist_lower_tail hdim hInt

/-- Two-sided expected Hausdorff approximation rate for a full-dimensional convex polytope
`Q ⊆ E` in dimension `d ≥ 2`: under independent uniform boundary sampling, there exist constants
`0 < c₁ ≤ c₂` depending only on `Q` such that
`c₁ * n ^ (-1 / (d - 1)) ≤ E[δ_H(Q, Q_n)] ≤ c₂ * n ^ (-1 / (d - 1))` for all `n ≥ 1`. -/
theorem proposition_barany_polytope_hausdorffDist
    (hdim : 2 ≤ Module.finrank ℝ E) {Q : Set E} (hQ : Convex.IsPolytope Q)
    (hInt : (interior Q).Nonempty) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ (-(1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ≤
        ∫ ω, Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure Q n) ∧
      ∫ ω, Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure Q n) ≤
        c₂ * (n : ℝ) ^ (-(1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) :=
  hQ.exists_barany_hausdorffDist_bounds hdim hInt

/-- Two-sided expected Hausdorff approximation rate for a full-dimensional polytopic convex body
`Q : ConvexBody E` in dimension `d ≥ 2`: under independent uniform boundary sampling, there exist
constants `0 < c₁ ≤ c₂` depending only on `Q` such that
`c₁ * n ^ (-1 / (d - 1)) ≤ E[δ_H(Q, Q_n)] ≤ c₂ * n ^ (-1 / (d - 1))` for all `n ≥ 1`. -/
theorem proposition_barany_convexBody_polytope_hausdorffDist
    (hdim : 2 ≤ Module.finrank ℝ E) (Q : ConvexBody E) (hQ : Convex.IsPolytope (Q : Set E))
    (hInt : (interior (Q : Set E)).Nonempty) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ (-(1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ≤
        ∫ ω, Metric.hausdorffDist (Q : Set E) (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure (Q : Set E) n) ∧
      ∫ ω, Metric.hausdorffDist (Q : Set E) (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure (Q : Set E) n) ≤
        c₂ * (n : ℝ) ^ (-(1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) :=
  proposition_barany_polytope_hausdorffDist hdim hQ hInt

end Polytopes

/-- Active planar polytope witness in `EuclideanSpace ℝ (Fin 2)`: there exists a full-dimensional
polytopic `ConvexBody` whose uniform boundary measure is a probability measure and whose expected
Hausdorff approximation error satisfies the two-sided `Θ(n⁻¹)` rate. -/
theorem proposition_barany_unitSquare_witness :
    ∃ Q : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      Convex.IsPolytope (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (interior (Q : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      IsProbabilityMeasure
        (Convex.boundaryUniformMeasure (Q : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ (-1 : ℝ) ≤
          ∫ ω, Metric.hausdorffDist (Q : Set (EuclideanSpace ℝ (Fin 2)))
            (Convex.randomBoundaryHull n ω)
            ∂(Convex.boundarySampleMeasure (Q : Set (EuclideanSpace ℝ (Fin 2))) n) ∧
        ∫ ω, Metric.hausdorffDist (Q : Set (EuclideanSpace ℝ (Fin 2)))
            (Convex.randomBoundaryHull n ω)
            ∂(Convex.boundarySampleMeasure (Q : Set (EuclideanSpace ℝ (Fin 2))) n) ≤
          c₂ * (n : ℝ) ^ (-1 : ℝ) := by
  obtain ⟨Q, hQ, hInt, hprob, hrate⟩ := Convex.exists_polytope_barany_rate_fin_two
  exact ⟨⟨Q, hQ.convex, hQ.isCompact, hInt.mono interior_subset⟩, hQ, hInt, hprob, hrate⟩

/-- Dimension-one sharpness witness on `[0, 1] ⊆ ℝ`: `[0, 1]` is a full-dimensional polytope in `ℝ`
whose uniform boundary measure is a probability measure, yet `E[δ_H([0, 1], K_3)] = 1 / 4` and no
polynomial lower bound `c₁ * n ^ (-p)` (`c₁ > 0`, `p > 0`) holds, showing that `2 ≤ finrank ℝ E`
is essential for the polynomial polytope rate. -/
theorem proposition_barany_dim_one_sharpness :
    Convex.IsPolytope (Set.Icc (0 : ℝ) 1) ∧
    (interior (Set.Icc (0 : ℝ) 1)).Nonempty ∧
    IsProbabilityMeasure (Convex.boundaryUniformMeasure (Set.Icc (0 : ℝ) 1)) ∧
    ∫ ω, Metric.hausdorffDist (Set.Icc (0 : ℝ) 1) (Convex.randomBoundaryHull 3 ω)
      ∂(Convex.boundarySampleMeasure (Set.Icc (0 : ℝ) 1) 3) = 1 / 4 ∧
    ¬ ∃ c₁ p : ℝ, 0 < c₁ ∧ 0 < p ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ (-p) ≤
        ∫ ω, Metric.hausdorffDist (Set.Icc (0 : ℝ) 1) (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure (Set.Icc (0 : ℝ) 1) n) := by
  have hpoly : Convex.IsPolytope (Set.Icc (0 : ℝ) 1) :=
    ⟨({0, 1} : Finset ℝ), by simp [convexHull_pair]⟩
  have hint : (interior (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩
  obtain ⟨hprob, h3, hnop⟩ := Convex.segment_zero_one_rate_and_no_polynomial_lower_bound
  exact ⟨hpoly, hint, hprob, h3, hnop⟩

end Papers.arxiv_2404_02870
