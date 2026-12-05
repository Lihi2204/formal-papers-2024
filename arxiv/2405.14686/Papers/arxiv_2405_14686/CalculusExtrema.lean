module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Harary, "Efficient algorithms for the
   sensitivities of the Pearson correlation coefficient and its statistical significance to
   online data", arXiv:2405.14686 (v1), https://arxiv.org/abs/2405.14686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14686.CalculusPartials

/-!
# Saddle Geometry, Boundary Extremality, and 8-Point Reduction for Updated PCC

Establishes extremum localization for the one-point updated Pearson correlation coefficient
`rNext x y : ℝ × ℝ → ℝ` over a rectangular feasible box
`\mathcal{F} = [\ell_x, u_x] \times [\ell_y, u_y]`:

1. **Saddle classification at the sample mean**: diagonal slices `rNext_diag_add_eq` and
   `rNext_diag_sub_eq` have strictly opposite second derivatives whenever `|r(D)| < 1`,
   complementing `hessianDet_rNext_at_mean_neg` to prove `not_isLocalMax_rNext_at_mean` and
   `not_isLocalMin_rNext_at_mean`.
2. **Boundary extremality (`prop:boundary`)**: `exists_isMaxOn_frontier_rNext`,
   `exists_isMinOn_frontier_rNext`, and strict containment on `\partial \mathcal{F}` when
   `|r(D)| < 1` (`isMaxOn_rNext_mem_frontier_of_abs_lt_one`,
   `isMinOn_rNext_mem_frontier_of_abs_lt_one`).
3. **8-point reduction (`lem:8point`)**: `exists_isMaxOn_candidates_rNext`,
   `exists_isMinOn_candidates_rNext`, and strict membership in `\mathcal{C} \cup \mathcal{I}_{n-1}`
   when `|r(D)| < 1`.

## Main declarations

* `Papers.«arxiv-2405.14686».not_isLocalMax_rNext_at_mean`,
  `Papers.«arxiv-2405.14686».not_isLocalMin_rNext_at_mean`: saddle point at the sample mean.
* `Papers.«arxiv-2405.14686».exists_isMaxOn_frontier_rNext`,
  `Papers.«arxiv-2405.14686».exists_isMinOn_frontier_rNext`,
  `Papers.«arxiv-2405.14686».isMaxOn_rNext_mem_frontier_of_abs_lt_one`,
  `Papers.«arxiv-2405.14686».isMinOn_rNext_mem_frontier_of_abs_lt_one`: `\label{prop:boundary}`.
* `Papers.«arxiv-2405.14686».exists_isMaxOn_candidates_rNext`,
  `Papers.«arxiv-2405.14686».exists_isMinOn_candidates_rNext`,
  `Papers.«arxiv-2405.14686».isMaxOn_rNext_mem_candidates_of_abs_lt_one`,
  `Papers.«arxiv-2405.14686».isMinOn_rNext_mem_candidates_of_abs_lt_one`: `\label{lem:8point}`.

## Source correspondence

From `main.tex` (`arXiv:2405.14686v1`):

* `\label{prop:boundary}`: `exists_isMaxOn_frontier_rNext`, `exists_isMinOn_frontier_rNext`,
  `isMaxOn_rNext_mem_frontier_of_abs_lt_one`, `isMinOn_rNext_mem_frontier_of_abs_lt_one`.
* `\label{lem:8point}`: `exists_isMaxOn_candidates_rNext`, `exists_isMinOn_candidates_rNext`,
  `isMaxOn_rNext_mem_candidates_of_abs_lt_one`, `isMinOn_rNext_mem_candidates_of_abs_lt_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti Set Topology

namespace Papers.arxiv_2405_14686

/-! ### 1. Diagonal Slices and Saddle Classification at the Sample Mean -/

section SaddlePoint

variable {ι : Type*} [Fintype ι]

/-- Along the positive standard-deviation diagonal through the sample mean, `rNext` simplifies to
the univariate rational function `(n * r + t^2) / (n + t^2)`. -/
theorem rNext_diag_add_eq {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (t : ℝ) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    let r := empiricalCorrelation x y
    rNext x y (sampleMean x + t * sampleStdDev x, sampleMean y + t * sampleStdDev y) =
      (n * r + t ^ 2) / (n + t ^ 2) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  set sx := sampleStdDev x
  set sy := sampleStdDev y
  set r := empiricalCorrelation x y
  have hn_pos : 0 < n := by positivity
  have hsx_pos : 0 < sx := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hsy_pos : 0 < sy := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  rw [rNext_eq_welford_formula hx hy]
  dsimp only
  have hdx : sampleMean x + t * sx - sampleMean x = t * sx := by ring
  have hdy : sampleMean y + t * sy - sampleMean y = t * sy := by ring
  rw [hdx, hdy, ← sampleStdDev_sq x, ← sampleStdDev_sq y]
  have hprod : (n * sx ^ 2 + (t * sx) ^ 2) * (n * sy ^ 2 + (t * sy) ^ 2) =
      (sx * sy * (n + t ^ 2)) ^ 2 := by
    ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  have hnum : n * r * sx * sy + (t * sx) * (t * sy) = sx * sy * (n * r + t ^ 2) := by ring
  rw [hnum]
  field_simp [hsx_pos.ne', hsy_pos.ne', (by positivity : n + t ^ 2 ≠ 0)]

/-- Symmetry under negating `y` and its new coordinate:
`rNext x (-y) (p.1, -p.2) = -rNext x y p`. -/
lemma rNext_neg_right (x y : ι → ℝ) (p : ℝ × ℝ) :
    rNext x (-y) (p.1, -p.2) = -rNext x y p := by
  rw [rNext_def, rNext_def]
  have hy' : appendOne (-y) (-p.2) = -(appendOne y p.2) := by
    ext o; cases o <;> simp
  rw [hy', empiricalCorrelation_neg_right]

/-- Along the negative standard-deviation diagonal through the sample mean, `rNext` simplifies to
the univariate rational function `(n * r - t^2) / (n + t^2)`. -/
theorem rNext_diag_sub_eq {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (t : ℝ) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    let r := empiricalCorrelation x y
    rNext x y (sampleMean x + t * sampleStdDev x, sampleMean y - t * sampleStdDev y) =
      (n * r - t ^ 2) / (n + t ^ 2) := by
  have hyneg : 0 < sampleVariance (-y) := by rw [sampleVariance_neg]; exact hy
  have h := rNext_diag_add_eq hx hyneg t
  have hmean_neg : sampleMean (-y) = -sampleMean y := by
    simp only [sampleMean_apply, Pi.neg_apply, Finset.sum_neg_distrib, neg_div]
  have hneg : -(sampleMean y - t * sampleStdDev y) =
      sampleMean (-y) + t * sampleStdDev (-y) := by
    rw [hmean_neg, sampleStdDev_neg]; ring
  have hr : rNext x y (sampleMean x + t * sampleStdDev x, sampleMean y - t * sampleStdDev y) =
      -rNext x (-y) (sampleMean x + t * sampleStdDev x,
        sampleMean (-y) + t * sampleStdDev (-y)) := by
    have h1 := rNext_neg_right x y
      (sampleMean x + t * sampleStdDev x, sampleMean y - t * sampleStdDev y)
    dsimp only at h1
    rw [hneg] at h1
    linarith
  rw [hr, h, empiricalCorrelation_neg_right]
  dsimp only
  ring

private lemma deriv_deriv_diag_add_at_zero {n r : ℝ} (hn : 0 < n) :
    deriv (deriv (fun t : ℝ ↦ (n * r + t ^ 2) / (n + t ^ 2))) 0 = 2 * (1 - r) / n := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (n * r + u ^ 2) / (n + u ^ 2))
      (2 * n * (1 - r) * t / (n + t ^ 2) ^ 2) t := by
    intro t
    have hnum : HasDerivAt (fun u : ℝ ↦ n * r + u ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add (n * r)).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ n + u ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add n).congr_deriv (by ring)
    have hdiv := hnum.div hden (by positivity : n + t ^ 2 ≠ 0)
    refine hdiv.congr_deriv ?_
    ring
  have hfun : deriv (fun t : ℝ ↦ (n * r + t ^ 2) / (n + t ^ 2)) =
      fun t : ℝ ↦ 2 * n * (1 - r) * t / (n + t ^ 2) ^ 2 := by
    ext t; exact (h1 t).deriv
  rw [hfun]
  have hnum0 : HasDerivAt (fun t : ℝ ↦ 2 * n * (1 - r) * t) (2 * n * (1 - r)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * n * (1 - r))).congr_deriv (mul_one _)
  have hquad0 : HasDerivAt (fun t : ℝ ↦ n + t ^ 2) 0 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).const_add n).congr_deriv (by norm_num)
  have hden0 : HasDerivAt (fun t : ℝ ↦ (n + t ^ 2) ^ 2) 0 0 :=
    (hquad0.pow 2).congr_deriv (by norm_num)
  have hdiv0 : HasDerivAt (fun t : ℝ ↦ 2 * n * (1 - r) * t / (n + t ^ 2) ^ 2)
      ((2 * n * (1 - r) * (n + 0 ^ 2) ^ 2 - 2 * n * (1 - r) * 0 * 0) /
        ((n + 0 ^ 2) ^ 2) ^ 2) 0 :=
    hnum0.div hden0 (by positivity : (n + (0 : ℝ) ^ 2) ^ 2 ≠ 0)
  rw [hdiv0.deriv]
  field_simp [hn.ne']
  ring

private lemma deriv_deriv_diag_sub_at_zero {n r : ℝ} (hn : 0 < n) :
    deriv (deriv (fun t : ℝ ↦ (n * r - t ^ 2) / (n + t ^ 2))) 0 = -(2 * (1 + r) / n) := by
  have heq : (fun t : ℝ ↦ (n * r - t ^ 2) / (n + t ^ 2)) =
      fun t : ℝ ↦ -((n * (-r) + t ^ 2) / (n + t ^ 2)) := by
    ext t; ring
  rw [heq]
  have hneg1 : deriv (fun t : ℝ ↦ -((n * (-r) + t ^ 2) / (n + t ^ 2))) =
      -(deriv (fun u : ℝ ↦ (n * (-r) + u ^ 2) / (n + u ^ 2))) := by
    ext t; exact deriv.neg
  rw [hneg1, deriv.neg, deriv_deriv_diag_add_at_zero hn]
  ring

/-- Second-order optimality condition at the sample mean: if `(\bar{x}_{n-1}, \bar{y}_{n-1})` is a
local maximum of `rNext x y`, then the Hessian determinant at `(\bar{x}_{n-1}, \bar{y}_{n-1})` is
nonnegative. -/
theorem hessianDet_rNext_at_mean_nonneg_of_isLocalMax {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (hmax : IsLocalMax (rNext x y) (sampleMean x, sampleMean y)) :
    let q₀ := (sampleMean x, sampleMean y)
    0 ≤ rNextPartialXX x y q₀ * rNextPartialYY x y q₀ - rNextPartialXY x y q₀ ^ 2 := by
  dsimp only
  set q₀ := (sampleMean x, sampleMean y)
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  set r := empiricalCorrelation x y
  have hn_pos : 0 < n := by positivity
  set w₁ : ℝ × ℝ := (sampleStdDev x, sampleStdDev y)
  set w₂ : ℝ × ℝ := (sampleStdDev x, -sampleStdDev y)
  have hdiff : ∀ᶠ p in 𝓝 q₀, DifferentiableAt ℝ (rNext x y) p :=
    Filter.Eventually.of_forall fun _ ↦
      ((contDiff_rNext hx hy).differentiable (by simp)).differentiableAt
  have hf'₁ : ContDiffAt ℝ 2 (rNext x y) (q₀ + (0 : ℝ) • w₁) := by
    simpa using contDiffAt_two_rNext hx hy q₀
  have hf'₂ : ContDiffAt ℝ 2 (rNext x y) (q₀ + (0 : ℝ) • w₂) := by
    simpa using contDiffAt_two_rNext hx hy q₀
  have hd₁ : 2 * (1 - r) / n ≤ 0 := by
    have hdiag := TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax hdiff hmax w₁
    have hline : deriv (deriv (fun t : ℝ ↦ rNext x y (q₀ + t • w₁))) 0 =
        fderiv ℝ (fderiv ℝ (rNext x y)) q₀ w₁ w₁ := by
      simpa [Function.comp_def] using hf'₁.deriv_deriv_comp_add_smul
    have hcomp : (fun t : ℝ ↦ rNext x y (q₀ + t • w₁)) =
        fun t : ℝ ↦ (n * r + t ^ 2) / (n + t ^ 2) := by
      ext t
      have hq : q₀ + t • w₁ =
          (sampleMean x + t * sampleStdDev x, sampleMean y + t * sampleStdDev y) := by
        ext <;> simp [q₀, w₁]
      rw [hq]; exact rNext_diag_add_eq hx hy t
    rw [← hline, hcomp, deriv_deriv_diag_add_at_zero hn_pos] at hdiag
    exact hdiag
  have hd₂ : -(2 * (1 + r) / n) ≤ 0 := by
    have hdiag := TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax hdiff hmax w₂
    have hline : deriv (deriv (fun t : ℝ ↦ rNext x y (q₀ + t • w₂))) 0 =
        fderiv ℝ (fderiv ℝ (rNext x y)) q₀ w₂ w₂ := by
      simpa [Function.comp_def] using hf'₂.deriv_deriv_comp_add_smul
    have hcomp : (fun t : ℝ ↦ rNext x y (q₀ + t • w₂)) =
        fun t : ℝ ↦ (n * r - t ^ 2) / (n + t ^ 2) := by
      ext t
      have hq : q₀ + t • w₂ =
          (sampleMean x + t * sampleStdDev x, sampleMean y - t * sampleStdDev y) := by
        ext <;> simp [q₀, w₂, sub_eq_add_neg]
      rw [hq]; exact rNext_diag_sub_eq hx hy t
    rw [← hline, hcomp, deriv_deriv_diag_sub_at_zero hn_pos] at hdiag
    exact hdiag
  have hprod : 0 ≤ (2 * (1 - r) / n) * (-(2 * (1 + r) / n)) :=
    mul_nonneg_of_nonpos_of_nonpos hd₁ hd₂
  have hident : (2 * (1 - r) / n) * (-(2 * (1 + r) / n)) =
      4 * sampleVariance x * sampleVariance y *
        ((r ^ 2 - 1) / (n ^ 2 * sampleVariance x * sampleVariance y)) := by
    field_simp [hn_pos.ne', hx.ne', hy.ne']
    ring
  rw [hessianDet_rNext_at_mean hx hy]
  change 0 ≤ (r ^ 2 - 1) / (n ^ 2 * sampleVariance x * sampleVariance y)
  rw [hident] at hprod
  exact nonneg_of_mul_nonneg_right hprod (by positivity)

/-- Second-order optimality condition at the sample mean for a local minimum: if
`(\bar{x}_{n-1}, \bar{y}_{n-1})` is a local minimum of `rNext x y`, then the Hessian determinant
at `(\bar{x}_{n-1}, \bar{y}_{n-1})` is nonnegative. -/
theorem hessianDet_rNext_at_mean_nonneg_of_isLocalMin {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (hmin : IsLocalMin (rNext x y) (sampleMean x, sampleMean y)) :
    let q₀ := (sampleMean x, sampleMean y)
    0 ≤ rNextPartialXX x y q₀ * rNextPartialYY x y q₀ - rNextPartialXY x y q₀ ^ 2 := by
  dsimp only
  set q₀ := (sampleMean x, sampleMean y)
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  set r := empiricalCorrelation x y
  have hn_pos : 0 < n := by positivity
  set w₁ : ℝ × ℝ := (sampleStdDev x, sampleStdDev y)
  set w₂ : ℝ × ℝ := (sampleStdDev x, -sampleStdDev y)
  have hdiff : ∀ᶠ p in 𝓝 q₀, DifferentiableAt ℝ (rNext x y) p :=
    Filter.Eventually.of_forall fun _ ↦
      ((contDiff_rNext hx hy).differentiable (by simp)).differentiableAt
  have hf'₁ : ContDiffAt ℝ 2 (rNext x y) (q₀ + (0 : ℝ) • w₁) := by
    simpa using contDiffAt_two_rNext hx hy q₀
  have hf'₂ : ContDiffAt ℝ 2 (rNext x y) (q₀ + (0 : ℝ) • w₂) := by
    simpa using contDiffAt_two_rNext hx hy q₀
  have hd₁ : 0 ≤ 2 * (1 - r) / n := by
    have hdiag := TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin hdiff hmin w₁
    have hline : deriv (deriv (fun t : ℝ ↦ rNext x y (q₀ + t • w₁))) 0 =
        fderiv ℝ (fderiv ℝ (rNext x y)) q₀ w₁ w₁ := by
      simpa [Function.comp_def] using hf'₁.deriv_deriv_comp_add_smul
    have hcomp : (fun t : ℝ ↦ rNext x y (q₀ + t • w₁)) =
        fun t : ℝ ↦ (n * r + t ^ 2) / (n + t ^ 2) := by
      ext t
      have hq : q₀ + t • w₁ =
          (sampleMean x + t * sampleStdDev x, sampleMean y + t * sampleStdDev y) := by
        ext <;> simp [q₀, w₁]
      rw [hq]; exact rNext_diag_add_eq hx hy t
    rw [← hline, hcomp, deriv_deriv_diag_add_at_zero hn_pos] at hdiag
    exact hdiag
  have hd₂ : 0 ≤ -(2 * (1 + r) / n) := by
    have hdiag := TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin hdiff hmin w₂
    have hline : deriv (deriv (fun t : ℝ ↦ rNext x y (q₀ + t • w₂))) 0 =
        fderiv ℝ (fderiv ℝ (rNext x y)) q₀ w₂ w₂ := by
      simpa [Function.comp_def] using hf'₂.deriv_deriv_comp_add_smul
    have hcomp : (fun t : ℝ ↦ rNext x y (q₀ + t • w₂)) =
        fun t : ℝ ↦ (n * r - t ^ 2) / (n + t ^ 2) := by
      ext t
      have hq : q₀ + t • w₂ =
          (sampleMean x + t * sampleStdDev x, sampleMean y - t * sampleStdDev y) := by
        ext <;> simp [q₀, w₂, sub_eq_add_neg]
      rw [hq]; exact rNext_diag_sub_eq hx hy t
    rw [← hline, hcomp, deriv_deriv_diag_sub_at_zero hn_pos] at hdiag
    exact hdiag
  have hprod : 0 ≤ (2 * (1 - r) / n) * (-(2 * (1 + r) / n)) := mul_nonneg hd₁ hd₂
  have hident : (2 * (1 - r) / n) * (-(2 * (1 + r) / n)) =
      4 * sampleVariance x * sampleVariance y *
        ((r ^ 2 - 1) / (n ^ 2 * sampleVariance x * sampleVariance y)) := by
    field_simp [hn_pos.ne', hx.ne', hy.ne']
    ring
  rw [hessianDet_rNext_at_mean hx hy]
  change 0 ≤ (r ^ 2 - 1) / (n ^ 2 * sampleVariance x * sampleVariance y)
  rw [hident] at hprod
  exact nonneg_of_mul_nonneg_right hprod (by positivity)

/-- When `|r(D)| < 1`, the sample mean `(\bar{x}_{n-1}, \bar{y}_{n-1})` is a saddle point and
cannot be a local maximum of `rNext x y`. -/
theorem not_isLocalMax_rNext_at_mean {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (hr : |empiricalCorrelation x y| < 1) :
    ¬ IsLocalMax (rNext x y) (sampleMean x, sampleMean y) := fun hmax ↦
  (hessianDet_rNext_at_mean_neg hx hy hr).not_ge
    (hessianDet_rNext_at_mean_nonneg_of_isLocalMax hx hy hmax)

/-- When `|r(D)| < 1`, the sample mean `(\bar{x}_{n-1}, \bar{y}_{n-1})` is a saddle point and
cannot be a local minimum of `rNext x y`. -/
theorem not_isLocalMin_rNext_at_mean {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (hr : |empiricalCorrelation x y| < 1) :
    ¬ IsLocalMin (rNext x y) (sampleMean x, sampleMean y) := fun hmin ↦
  (hessianDet_rNext_at_mean_neg hx hy hr).not_ge
    (hessianDet_rNext_at_mean_nonneg_of_isLocalMin hx hy hmin)

end SaddlePoint

/-! ### 2. Boundary and 8-Point Reduction Theorems (`prop:boundary`, `lem:8point`) -/

section BoundaryAndEightPoint

variable {ι : Type*} [Fintype ι]

/-- Any point `q ∈ F` that is a local maximum (or minimum) of `rNext x y` satisfies
`∂r_n / ∂x_n = 0` and `∂r_n / ∂y_n = 0`, hence lies in `blueLineX ∩ blueLineY`. -/
private lemma mem_blueLine_inter_of_isLocalMax {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F)
    (hmax : IsLocalMax (rNext x y) q) :
    q ∈ blueLineX x y F ∩ blueLineY x y F := by
  have hfx : IsLocalMax (fun t ↦ rNext x y (t, q.2)) q.1 :=
    IsLocalMax.comp_continuous (g := fun t : ℝ ↦ (t, q.2)) hmax (by fun_prop)
  have hfy : IsLocalMax (fun t ↦ rNext x y (q.1, t)) q.2 :=
    IsLocalMax.comp_continuous (g := fun t : ℝ ↦ (q.1, t)) hmax (by fun_prop)
  exact ⟨(mem_blueLineX_iff_deriv_eq_zero hx hy hq).mpr hfx.deriv_eq_zero,
    (mem_blueLineY_iff_deriv_eq_zero hx hy hq).mpr hfy.deriv_eq_zero⟩

private lemma mem_blueLine_inter_of_isLocalMin {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F)
    (hmin : IsLocalMin (rNext x y) q) :
    q ∈ blueLineX x y F ∩ blueLineY x y F := by
  have hfx : IsLocalMin (fun t ↦ rNext x y (t, q.2)) q.1 :=
    IsLocalMin.comp_continuous (g := fun t : ℝ ↦ (t, q.2)) hmin (by fun_prop)
  have hfy : IsLocalMin (fun t ↦ rNext x y (q.1, t)) q.2 :=
    IsLocalMin.comp_continuous (g := fun t : ℝ ↦ (q.1, t)) hmin (by fun_prop)
  exact ⟨(mem_blueLineX_iff_deriv_eq_zero hx hy hq).mpr hfx.deriv_eq_zero,
    (mem_blueLineY_iff_deriv_eq_zero hx hy hq).mpr hfy.deriv_eq_zero⟩

/-- When `|r(D)| < 1`, every global maximizer of `rNext x y` on `F` lies on `frontier F`. -/
theorem isMaxOn_rNext_mem_frontier_of_abs_lt_one {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hr : |empiricalCorrelation x y| < 1) {q : ℝ × ℝ}
    (hqF : q ∈ feasibleRegion lx ux ly uy)
    (hmax : IsMaxOn (rNext x y) (feasibleRegion lx ux ly uy) q) :
    q ∈ frontier (feasibleRegion lx ux ly uy) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  by_contra hnot
  rw [(isClosed_feasibleRegion lx ux ly uy).frontier_eq, mem_sdiff, not_and, not_not] at hnot
  have hq_int : q ∈ interior (feasibleRegion lx ux ly uy) := hnot hqF
  have hloc : IsLocalMax (rNext x y) q :=
    IsMaxOn.isLocalMax hmax (Filter.mem_of_superset (isOpen_interior.mem_nhds hq_int)
      interior_subset)
  have hmem := mem_blueLine_inter_of_isLocalMax hx hy hqF hloc
  rw [blueLineX_inter_blueLineY_eq_singleton hD hr, mem_singleton_iff] at hmem
  rw [hmem] at hloc
  exact not_isLocalMax_rNext_at_mean hx hy hr hloc

/-- When `|r(D)| < 1`, every global minimizer of `rNext x y` on `F` lies on `frontier F`. -/
theorem isMinOn_rNext_mem_frontier_of_abs_lt_one {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hr : |empiricalCorrelation x y| < 1) {q : ℝ × ℝ}
    (hqF : q ∈ feasibleRegion lx ux ly uy)
    (hmin : IsMinOn (rNext x y) (feasibleRegion lx ux ly uy) q) :
    q ∈ frontier (feasibleRegion lx ux ly uy) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  by_contra hnot
  rw [(isClosed_feasibleRegion lx ux ly uy).frontier_eq, mem_sdiff, not_and, not_not] at hnot
  have hq_int : q ∈ interior (feasibleRegion lx ux ly uy) := hnot hqF
  have hloc : IsLocalMin (rNext x y) q :=
    IsMinOn.isLocalMin hmin (Filter.mem_of_superset (isOpen_interior.mem_nhds hq_int)
      interior_subset)
  have hmem := mem_blueLine_inter_of_isLocalMin hx hy hqF hloc
  rw [blueLineX_inter_blueLineY_eq_singleton hD hr, mem_singleton_iff] at hmem
  rw [hmem] at hloc
  exact not_isLocalMin_rNext_at_mean hx hy hr hloc

/-- When `r(D) = ±1`, the BLUE line `blueLineX x y F` exits `F` at a boundary point lying in
`intersectionPoints x y lx ux ly uy`. -/
private lemma exists_mem_blueLineX_inter_frontier_of_abs_eq_one {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hr : empiricalCorrelation x y = 1 ∨ empiricalCorrelation x y = -1) :
    ∃ q ∈ blueLineX x y (feasibleRegion lx ux ly uy) ∩ frontier (feasibleRegion lx ux ly uy),
      q ∈ (intersectionPoints x y lx ux ly uy : Set (ℝ × ℝ)) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hmean := sampleMean_mem_interior_feasibleRegion hD hx hy
  rw [mem_interior_feasibleRegion] at hmean
  dsimp only at hmean
  rcases hmean with ⟨⟨hlx, hux⟩, ⟨hly, huy⟩⟩
  have hbx : olsSlope x y ≠ 0 := by
    intro h0
    have hr0 := (olsSlope_eq_zero_iff_empiricalCorrelation_eq_zero hx hy).mp h0
    rcases hr with h | h <;> linarith
  have hby : olsSlope y x ≠ 0 := by
    intro h0
    have hr0 := (olsSlope_eq_zero_iff_empiricalCorrelation_eq_zero hy hx).mp h0
    rw [empiricalCorrelation_comm] at hr0
    rcases hr with h | h <;> linarith
  set yAtUx : ℝ := olsIntercept x y + olsSlope x y * ux
  by_cases hy_le : ly ≤ yAtUx ∧ yAtUx ≤ uy
  · refine ⟨(ux, yAtUx), ⟨mem_blueLineX.mpr
        ⟨mem_feasibleRegion.mpr ⟨⟨by linarith, le_rfl⟩, hy_le⟩, rfl⟩, ?_⟩, ?_⟩
    · exact (mem_frontier_feasibleRegion_iff (by linarith) (by linarith)).mpr
        ⟨mem_feasibleRegion.mpr ⟨⟨by linarith, le_rfl⟩, hy_le⟩, Or.inr (Or.inl rfl)⟩
    · have hprod : olsSlope x y * olsSlope y x = 1 := by
        rw [olsSlope_mul_olsSlope_swap]
        rcases hr with h | h <;> simp [h]
      have hlineY : ux = olsIntercept y x + olsSlope y x * yAtUx := by
        rw [olsIntercept_def]
        have h1 : yAtUx - sampleMean y = olsSlope x y * (ux - sampleMean x) := by
          dsimp only [yAtUx]; rw [olsIntercept_def]; ring
        have h2 := congrArg (fun z ↦ olsSlope y x * z) h1
        rw [← mul_assoc, mul_comm (olsSlope y x) (olsSlope x y), hprod, one_mul] at h2
        linarith
      rw [eq_interYUpper_of_line hby (q := (ux, yAtUx)) rfl hlineY]
      exact interYUpper_mem_intersectionPoints hby lx ux ly uy
  · have hslope_sign : 0 < olsSlope x y ∨ olsSlope x y < 0 := (lt_or_gt_of_ne hbx).symm
    rcases hslope_sign with hpos | hneg
    · have hy_gt : uy < yAtUx := by
        have : sampleMean y < yAtUx := by
          have : yAtUx - sampleMean y = olsSlope x y * (ux - sampleMean x) := by
            dsimp only [yAtUx]; rw [olsIntercept_def]; ring
          nlinarith
        rcases not_and_or.mp hy_le with hlt | hgt
        · exfalso; linarith
        · exact not_le.mp hgt
      set q := interXUpper x y uy
      have hq2 : q.2 = uy := congrArg Prod.snd (interXUpper_def x y uy)
      have hqline : q.2 = olsIntercept x y + olsSlope x y * q.1 := by
        rw [hq2]; dsimp only [q]; rw [interXUpper_def]; field_simp [hbx]; ring
      have hq1_gt : sampleMean x < q.1 := by
        have : uy - sampleMean y = olsSlope x y * (q.1 - sampleMean x) := by
          rw [← hq2, hqline, olsIntercept_def]; ring
        nlinarith
      have hq1_lt : q.1 < ux := by
        have : yAtUx - uy = olsSlope x y * (ux - q.1) := by
          dsimp only [yAtUx]; linarith
        nlinarith
      have hqF : q ∈ feasibleRegion lx ux ly uy :=
        mem_feasibleRegion.mpr ⟨⟨by linarith, by linarith⟩,
          ⟨by rw [hq2]; linarith, by rw [hq2]⟩⟩
      refine ⟨q, ⟨mem_blueLineX.mpr ⟨hqF, hqline⟩, ?_⟩, ?_⟩
      · exact (mem_frontier_feasibleRegion_iff (by linarith) (by linarith)).mpr
          ⟨hqF, Or.inr (Or.inr (Or.inr hq2))⟩
      · exact interXUpper_mem_intersectionPoints hbx lx ux ly uy
    · have hy_lt : yAtUx < ly := by
        have : yAtUx < sampleMean y := by
          have : yAtUx - sampleMean y = olsSlope x y * (ux - sampleMean x) := by
            dsimp only [yAtUx]; rw [olsIntercept_def]; ring
          nlinarith
        rcases not_and_or.mp hy_le with hlt | hgt
        · exact not_le.mp hlt
        · exfalso; linarith
      set q := interXLower x y ly
      have hq2 : q.2 = ly := congrArg Prod.snd (interXLower_def x y ly)
      have hqline : q.2 = olsIntercept x y + olsSlope x y * q.1 := by
        rw [hq2]; dsimp only [q]; rw [interXLower_def]; field_simp [hbx]; ring
      have hq1_gt : sampleMean x < q.1 := by
        have : ly - sampleMean y = olsSlope x y * (q.1 - sampleMean x) := by
          rw [← hq2, hqline, olsIntercept_def]; ring
        nlinarith
      have hq1_lt : q.1 < ux := by
        have : ly - yAtUx = (-olsSlope x y) * (ux - q.1) := by
          dsimp only [yAtUx]; linarith
        nlinarith
      have hqF : q ∈ feasibleRegion lx ux ly uy :=
        mem_feasibleRegion.mpr ⟨⟨by linarith, by linarith⟩,
          ⟨by rw [hq2], by rw [hq2]; linarith⟩⟩
      refine ⟨q, ⟨mem_blueLineX.mpr ⟨hqF, hqline⟩, ?_⟩, ?_⟩
      · exact (mem_frontier_feasibleRegion_iff (by linarith) (by linarith)).mpr
          ⟨hqF, Or.inr (Or.inr (Or.inl hq2))⟩
      · exact interXLower_mem_intersectionPoints hbx lx ux ly uy

/-- Boundary extremality (maximum): for any dataset in `F` with positive variances, `rNext x y`
attains its global maximum on `F` at a boundary point `q ∈ frontier F`. -/
theorem exists_isMaxOn_frontier_rNext {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ frontier (feasibleRegion lx ux ly uy),
      IsMaxOn (rNext x y) (feasibleRegion lx ux ly uy) q := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hmean := sampleMean_mem_feasibleRegion hD
  have hne : (feasibleRegion lx ux ly uy).Nonempty := ⟨_, hmean⟩
  obtain ⟨q₀, hq₀F, hmax₀⟩ := (isCompact_feasibleRegion lx ux ly uy).exists_isMaxOn hne
    (continuous_rNext hx hy).continuousOn
  by_cases hlt : |empiricalCorrelation x y| < 1
  · exact ⟨q₀, isMaxOn_rNext_mem_frontier_of_abs_lt_one hD hx hy hlt hq₀F hmax₀, hmax₀⟩
  · have habs1 : |empiricalCorrelation x y| = 1 :=
      le_antisymm (abs_empiricalCorrelation_le_one x y) (not_lt.mp hlt)
    rcases abs_eq zero_le_one |>.mp habs1 with hr1 | hrn1
    · obtain ⟨q, ⟨hqBlue, hqFr⟩, _⟩ :=
        exists_mem_blueLineX_inter_frontier_of_abs_eq_one hD hx hy (Or.inl hr1)
      refine ⟨q, hqFr, fun p _ ↦ ?_⟩
      rw [rNext_eq_of_mem_blueLineX_of_abs_eq_one hx hy (Or.inl hr1) hqBlue, hr1]
      exact (abs_le.mp (abs_rNext_le_one x y p)).2
    · by_contra hno
      push Not at hno
      have hq₀_int : q₀ ∈ interior (feasibleRegion lx ux ly uy) := by
        by_contra hnot_int
        have hFr : q₀ ∈ frontier (feasibleRegion lx ux ly uy) := by
          rw [(isClosed_feasibleRegion lx ux ly uy).frontier_eq, mem_sdiff]
          exact ⟨hq₀F, hnot_int⟩
        exact hno q₀ hFr hmax₀
      have hloc : IsLocalMax (rNext x y) q₀ :=
        IsMaxOn.isLocalMax hmax₀
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hq₀_int) interior_subset)
      have hmem := mem_blueLine_inter_of_isLocalMax hx hy hq₀F hloc
      have hval : rNext x y q₀ = -1 := by
        rw [rNext_eq_of_mem_blueLineX_of_abs_eq_one hx hy (Or.inr hrn1) hmem.1, hrn1]
      have hmeanI := sampleMean_mem_interior_feasibleRegion hD hx hy
      rw [mem_interior_feasibleRegion] at hmeanI
      dsimp only at hmeanI
      have hsx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
      have hsy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
      have hnot_eq : rNext x y (lx, ly) ≠ -1 := by
        intro heq
        have hform := rNext_eq_welford_formula hx hy (lx, ly)
        rw [heq, hrn1] at hform
        dsimp only at hform
        set n : ℝ := (Fintype.card ι : ℝ) + 1
        have hn_pos : 0 < n := by positivity
        have hA : 0 < n * sampleVariance x + (lx - sampleMean x) ^ 2 := by positivity
        have hB : 0 < n * sampleVariance y + (ly - sampleMean y) ^ 2 := by positivity
        have hden_pos : 0 < Real.sqrt ((n * sampleVariance x + (lx - sampleMean x) ^ 2) *
            (n * sampleVariance y + (ly - sampleMean y) ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos hA hB)
        have heq_den := (div_eq_iff hden_pos.ne').mp hform.symm
        have hsq := congrArg (· ^ 2) heq_den
        rw [neg_one_mul, neg_sq, Real.sq_sqrt (mul_pos hA hB).le,
          ← sampleStdDev_sq x, ← sampleStdDev_sq y] at hsq
        have hdiff : (n * sampleStdDev x ^ 2 + (lx - sampleMean x) ^ 2) *
              (n * sampleStdDev y ^ 2 + (ly - sampleMean y) ^ 2) -
            (n * (-1) * sampleStdDev x * sampleStdDev y +
              (lx - sampleMean x) * (ly - sampleMean y)) ^ 2 =
            n * (sampleStdDev x * (ly - sampleMean y) +
              sampleStdDev y * (lx - sampleMean x)) ^ 2 := by
          ring
        have hzero : sampleStdDev x * (ly - sampleMean y) +
            sampleStdDev y * (lx - sampleMean x) = 0 := by
          have hmul0 : n * (sampleStdDev x * (ly - sampleMean y) +
              sampleStdDev y * (lx - sampleMean x)) ^ 2 = 0 := by linarith
          rcases mul_eq_zero.mp hmul0 with h0 | h0
          · exact absurd h0 hn_pos.ne'
          · exact sq_eq_zero_iff.mp h0
        nlinarith [hmeanI.1.1, hmeanI.2.1]
      have hcorner_gt : -1 < rNext x y (lx, ly) :=
        lt_of_le_of_ne (abs_le.mp (abs_rNext_le_one x y (lx, ly))).1 hnot_eq.symm
      have hcF : (lx, ly) ∈ feasibleRegion lx ux ly uy :=
        mem_feasibleRegion.mpr ⟨⟨le_rfl, by linarith [hmeanI.1.1, hmeanI.1.2]⟩,
          ⟨le_rfl, by linarith [hmeanI.2.1, hmeanI.2.2]⟩⟩
      have hle : rNext x y (lx, ly) ≤ rNext x y q₀ := hmax₀ hcF
      linarith

/-- Boundary extremality (minimum): for any dataset in `F` with positive variances, `rNext x y`
attains its global minimum on `F` at a boundary point `q ∈ frontier F`. -/
theorem exists_isMinOn_frontier_rNext {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ frontier (feasibleRegion lx ux ly uy),
      IsMinOn (rNext x y) (feasibleRegion lx ux ly uy) q := by
  have hDneg : ∀ i : ι, (x i, (-y) i) ∈ feasibleRegion lx ux (-uy) (-ly) := by
    intro i
    have hi := hD i
    rw [mem_feasibleRegion] at hi ⊢
    dsimp only [Pi.neg_apply] at hi ⊢
    exact ⟨hi.1, ⟨by linarith [hi.2.2], by linarith [hi.2.1]⟩⟩
  have hyneg : 0 < sampleVariance (-y) := by rw [sampleVariance_neg]; exact hy
  obtain ⟨q, hqFr, hmax⟩ := exists_isMaxOn_frontier_rNext hDneg hx hyneg
  have hflipFr : (q.1, -q.2) ∈ frontier (feasibleRegion lx ux ly uy) := by
    obtain ⟨i₀⟩ := nonempty_of_sampleVariance_pos hx
    have hD_le : lx ≤ ux ∧ ly ≤ uy := by
      have h := hD i₀
      rw [mem_feasibleRegion] at h
      exact ⟨h.1.1.trans h.1.2, h.2.1.trans h.2.2⟩
    rw [mem_frontier_feasibleRegion_iff hD_le.1 (by linarith [hD_le.2]), mem_feasibleRegion] at hqFr
    rw [mem_frontier_feasibleRegion_iff hD_le.1 hD_le.2, mem_feasibleRegion]
    dsimp only at hqFr ⊢
    refine ⟨⟨hqFr.1.1, ⟨by linarith [hqFr.1.2.2], by linarith [hqFr.1.2.1]⟩⟩, ?_⟩
    rcases hqFr.2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
  refine ⟨(q.1, -q.2), hflipFr, fun p hp ↦ ?_⟩
  have hp' : (p.1, -p.2) ∈ feasibleRegion lx ux (-uy) (-ly) := by
    rw [mem_feasibleRegion] at hp ⊢
    dsimp only at hp ⊢
    exact ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hle : rNext x (-y) (p.1, -p.2) ≤ rNext x (-y) q := hmax hp'
  have hq_eq := rNext_neg_right x y (q.1, -q.2)
  simp only [neg_neg] at hq_eq
  rw [rNext_neg_right x y p] at hle
  change rNext x y (q.1, -q.2) ≤ rNext x y p
  linarith

/-- Any boundary local extremum of `rNext x y` on `frontier F` lies in the 8-point set
`cornerPoints ∪ intersectionPoints`. -/
private lemma mem_candidates_of_isExtrOn_frontier {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    {q : ℝ × ℝ} (hqFr : q ∈ frontier (feasibleRegion lx ux ly uy))
    (hextr : IsMaxOn (rNext x y) (frontier (feasibleRegion lx ux ly uy)) q ∨
      IsMinOn (rNext x y) (frontier (feasibleRegion lx ux ly uy)) q) :
    q ∈ cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy := by
  have hmean := sampleMean_mem_interior_feasibleRegion hD hx hy
  rw [mem_interior_feasibleRegion] at hmean
  dsimp only at hmean
  have hle_x : lx ≤ ux := by linarith [hmean.1.1, hmean.1.2]
  have hle_y : ly ≤ uy := by linarith [hmean.2.1, hmean.2.2]
  have hedge := hqFr
  rw [frontier_feasibleRegion_eq_union_edges hle_x hle_y] at hedge
  have hslope0_meanY : olsSlope x y = 0 → olsIntercept x y = sampleMean y := by
    intro h0; rw [olsIntercept_def, h0, zero_mul, sub_zero]
  have hslope0_meanX : olsSlope y x = 0 → olsIntercept y x = sampleMean x := by
    intro h0; rw [olsIntercept_def, h0, zero_mul, sub_zero]
  have deriv_edge_x : ∀ {y₀ : ℝ}, q.2 = y₀ → q.1 ∈ Set.Ioo lx ux →
      Set.Icc lx ux ×ˢ {y₀} ⊆ frontier (feasibleRegion lx ux ly uy) →
      deriv (fun t ↦ rNext x y (t, y₀)) q.1 = 0 := by
    intro y₀ hqy hqIoo hsub
    have hq_eta : (q.1, y₀) = q := Prod.ext rfl hqy.symm
    have hnhds : Set.Icc lx ux ∈ 𝓝 q.1 := Icc_mem_nhds hqIoo.1 hqIoo.2
    rcases hextr with hmax | hmin
    · have hloc : IsLocalMax (fun t ↦ rNext x y (t, y₀)) q.1 := by
        refine Filter.eventually_of_mem hnhds fun t ht ↦ ?_
        have htFr : (t, y₀) ∈ frontier (feasibleRegion lx ux ly uy) := hsub ⟨ht, rfl⟩
        change rNext x y (t, y₀) ≤ rNext x y (q.1, y₀)
        rw [hq_eta]
        exact hmax htFr
      exact hloc.deriv_eq_zero
    · have hloc : IsLocalMin (fun t ↦ rNext x y (t, y₀)) q.1 := by
        refine Filter.eventually_of_mem hnhds fun t ht ↦ ?_
        have htFr : (t, y₀) ∈ frontier (feasibleRegion lx ux ly uy) := hsub ⟨ht, rfl⟩
        change rNext x y (q.1, y₀) ≤ rNext x y (t, y₀)
        rw [hq_eta]
        exact hmin htFr
      exact hloc.deriv_eq_zero
  have deriv_edge_y : ∀ {x₀ : ℝ}, q.1 = x₀ → q.2 ∈ Set.Ioo ly uy →
      {x₀} ×ˢ Set.Icc ly uy ⊆ frontier (feasibleRegion lx ux ly uy) →
      deriv (fun t ↦ rNext x y (x₀, t)) q.2 = 0 := by
    intro x₀ hqx hqIoo hsub
    have hq_eta : (x₀, q.2) = q := Prod.ext hqx.symm rfl
    have hnhds : Set.Icc ly uy ∈ 𝓝 q.2 := Icc_mem_nhds hqIoo.1 hqIoo.2
    rcases hextr with hmax | hmin
    · have hloc : IsLocalMax (fun t ↦ rNext x y (x₀, t)) q.2 := by
        refine Filter.eventually_of_mem hnhds fun t ht ↦ ?_
        have htFr : (x₀, t) ∈ frontier (feasibleRegion lx ux ly uy) := hsub ⟨rfl, ht⟩
        change rNext x y (x₀, t) ≤ rNext x y (x₀, q.2)
        rw [hq_eta]
        exact hmax htFr
      exact hloc.deriv_eq_zero
    · have hloc : IsLocalMin (fun t ↦ rNext x y (x₀, t)) q.2 := by
        refine Filter.eventually_of_mem hnhds fun t ht ↦ ?_
        have htFr : (x₀, t) ∈ frontier (feasibleRegion lx ux ly uy) := hsub ⟨rfl, ht⟩
        change rNext x y (x₀, q.2) ≤ rNext x y (x₀, t)
        rw [hq_eta]
        exact hmin htFr
      exact hloc.deriv_eq_zero
  rw [Finset.mem_union]
  rcases hedge with ((hqUY | hqLY) | hqUX) | hqLX
  · rw [upperYEdge_def, mem_prod, mem_Icc, mem_singleton_iff] at hqUY
    rcases hqUY.1.1.eq_or_lt with h1 | h1
    · left; have hq : q = (lx, uy) := Prod.ext h1.symm hqUY.2; rw [hq, cornerPoints_def]; simp
    · rcases hqUY.1.2.eq_or_lt with h2 | h2
      · left; have hq : q = (ux, uy) := Prod.ext h2 hqUY.2; rw [hq, cornerPoints_def]; simp
      · have hsub : Set.Icc lx ux ×ˢ {uy} ⊆ frontier (feasibleRegion lx ux ly uy) := by
          rw [← upperYEdge_def, frontier_feasibleRegion_eq_union_edges hle_x hle_y]
          intro p hp; exact Or.inl (Or.inl (Or.inl hp))
        have hd := deriv_edge_x hqUY.2 ⟨h1, h2⟩ hsub
        rw [← hqUY.2] at hd
        have hline := (deriv_rNext_fst_eq_zero_iff hx hy q).mp hd
        have hbx : olsSlope x y ≠ 0 := by
          intro h0
          rw [hslope0_meanY h0, h0, zero_mul, add_zero, hqUY.2] at hline
          linarith [hmean.2.2]
        right; rw [eq_interXUpper_of_line hbx hqUY.2 hline]
        exact interXUpper_mem_intersectionPoints hbx lx ux ly uy
  · rw [lowerYEdge_def, mem_prod, mem_Icc, mem_singleton_iff] at hqLY
    rcases hqLY.1.1.eq_or_lt with h1 | h1
    · left; have hq : q = (lx, ly) := Prod.ext h1.symm hqLY.2; rw [hq, cornerPoints_def]; simp
    · rcases hqLY.1.2.eq_or_lt with h2 | h2
      · left; have hq : q = (ux, ly) := Prod.ext h2 hqLY.2; rw [hq, cornerPoints_def]; simp
      · have hsub : Set.Icc lx ux ×ˢ {ly} ⊆ frontier (feasibleRegion lx ux ly uy) := by
          rw [← lowerYEdge_def, frontier_feasibleRegion_eq_union_edges hle_x hle_y]
          intro p hp; exact Or.inl (Or.inl (Or.inr hp))
        have hd := deriv_edge_x hqLY.2 ⟨h1, h2⟩ hsub
        rw [← hqLY.2] at hd
        have hline := (deriv_rNext_fst_eq_zero_iff hx hy q).mp hd
        have hbx : olsSlope x y ≠ 0 := by
          intro h0
          rw [hslope0_meanY h0, h0, zero_mul, add_zero, hqLY.2] at hline
          linarith [hmean.2.1]
        right; rw [eq_interXLower_of_line hbx hqLY.2 hline]
        exact interXLower_mem_intersectionPoints hbx lx ux ly uy
  · rw [upperXEdge_def, mem_prod, mem_singleton_iff, mem_Icc] at hqUX
    rcases hqUX.2.1.eq_or_lt with h1 | h1
    · left; have hq : q = (ux, ly) := Prod.ext hqUX.1 h1.symm; rw [hq, cornerPoints_def]; simp
    · rcases hqUX.2.2.eq_or_lt with h2 | h2
      · left; have hq : q = (ux, uy) := Prod.ext hqUX.1 h2; rw [hq, cornerPoints_def]; simp
      · have hsub : {ux} ×ˢ Set.Icc ly uy ⊆ frontier (feasibleRegion lx ux ly uy) := by
          rw [← upperXEdge_def, frontier_feasibleRegion_eq_union_edges hle_x hle_y]
          intro p hp; exact Or.inl (Or.inr hp)
        have hd := deriv_edge_y hqUX.1 ⟨h1, h2⟩ hsub
        rw [← hqUX.1] at hd
        have hline := (deriv_rNext_snd_eq_zero_iff hx hy q).mp hd
        have hby : olsSlope y x ≠ 0 := by
          intro h0
          rw [hslope0_meanX h0, h0, zero_mul, add_zero, hqUX.1] at hline
          linarith [hmean.1.2]
        right; rw [eq_interYUpper_of_line hby hqUX.1 hline]
        exact interYUpper_mem_intersectionPoints hby lx ux ly uy
  · rw [lowerXEdge_def, mem_prod, mem_singleton_iff, mem_Icc] at hqLX
    rcases hqLX.2.1.eq_or_lt with h1 | h1
    · left; have hq : q = (lx, ly) := Prod.ext hqLX.1 h1.symm; rw [hq, cornerPoints_def]; simp
    · rcases hqLX.2.2.eq_or_lt with h2 | h2
      · left; have hq : q = (lx, uy) := Prod.ext hqLX.1 h2; rw [hq, cornerPoints_def]; simp
      · have hsub : {lx} ×ˢ Set.Icc ly uy ⊆ frontier (feasibleRegion lx ux ly uy) := by
          rw [← lowerXEdge_def, frontier_feasibleRegion_eq_union_edges hle_x hle_y]
          intro p hp; exact Or.inr hp
        have hd := deriv_edge_y hqLX.1 ⟨h1, h2⟩ hsub
        rw [← hqLX.1] at hd
        have hline := (deriv_rNext_snd_eq_zero_iff hx hy q).mp hd
        have hby : olsSlope y x ≠ 0 := by
          intro h0
          rw [hslope0_meanX h0, h0, zero_mul, add_zero, hqLX.1] at hline
          linarith [hmean.1.1]
        right; rw [eq_interYLower_of_line hby hqLX.1 hline]
        exact interYLower_mem_intersectionPoints hby lx ux ly uy

/-- 8-point candidate reduction (maximum): there exists a feasible point in
`cornerPoints ∪ intersectionPoints` maximizing `rNext x y` on `F`. -/
theorem exists_isMaxOn_candidates_rNext {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ ((cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy : Finset (ℝ × ℝ)) :
        Set (ℝ × ℝ)) ∩ feasibleRegion lx ux ly uy,
      IsMaxOn (rNext x y) (feasibleRegion lx ux ly uy) q := by
  obtain ⟨q, hqFr, hmax⟩ := exists_isMaxOn_frontier_rNext hD hx hy
  have hqCand := mem_candidates_of_isExtrOn_frontier hD hx hy hqFr
    (Or.inl (hmax.of_subset frontier_feasibleRegion_subset))
  exact ⟨q, ⟨Finset.mem_coe.mpr hqCand, frontier_feasibleRegion_subset hqFr⟩, hmax⟩

/-- 8-point candidate reduction (minimum): there exists a feasible point in
`cornerPoints ∪ intersectionPoints` minimizing `rNext x y` on `F`. -/
theorem exists_isMinOn_candidates_rNext {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ∃ q ∈ ((cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy : Finset (ℝ × ℝ)) :
        Set (ℝ × ℝ)) ∩ feasibleRegion lx ux ly uy,
      IsMinOn (rNext x y) (feasibleRegion lx ux ly uy) q := by
  obtain ⟨q, hqFr, hmin⟩ := exists_isMinOn_frontier_rNext hD hx hy
  have hqCand := mem_candidates_of_isExtrOn_frontier hD hx hy hqFr
    (Or.inr (hmin.of_subset frontier_feasibleRegion_subset))
  exact ⟨q, ⟨Finset.mem_coe.mpr hqCand, frontier_feasibleRegion_subset hqFr⟩, hmin⟩

/-- When `|r(D)| < 1`, every global maximizer of `rNext x y` on `F` belongs to the 8-point
candidate set `cornerPoints ∪ intersectionPoints`. -/
theorem isMaxOn_rNext_mem_candidates_of_abs_lt_one {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hr : |empiricalCorrelation x y| < 1) {q : ℝ × ℝ}
    (hqF : q ∈ feasibleRegion lx ux ly uy)
    (hmax : IsMaxOn (rNext x y) (feasibleRegion lx ux ly uy) q) :
    q ∈ cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy := by
  have hqFr := isMaxOn_rNext_mem_frontier_of_abs_lt_one hD hx hy hr hqF hmax
  exact mem_candidates_of_isExtrOn_frontier hD hx hy hqFr
    (Or.inl (hmax.of_subset frontier_feasibleRegion_subset))

/-- When `|r(D)| < 1`, every global minimizer of `rNext x y` on `F` belongs to the 8-point
candidate set `cornerPoints ∪ intersectionPoints`. -/
theorem isMinOn_rNext_mem_candidates_of_abs_lt_one {x y : ι → ℝ} {lx ux ly uy : ℝ}
    (hD : ∀ i : ι, (x i, y i) ∈ feasibleRegion lx ux ly uy)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (hr : |empiricalCorrelation x y| < 1) {q : ℝ × ℝ}
    (hqF : q ∈ feasibleRegion lx ux ly uy)
    (hmin : IsMinOn (rNext x y) (feasibleRegion lx ux ly uy) q) :
    q ∈ cornerPoints lx ux ly uy ∪ intersectionPoints x y lx ux ly uy := by
  have hqFr := isMinOn_rNext_mem_frontier_of_abs_lt_one hD hx hy hr hqF hmin
  exact mem_candidates_of_isExtrOn_frontier hD hx hy hqFr
    (Or.inr (hmin.of_subset frontier_feasibleRegion_subset))

end BoundaryAndEightPoint

end Papers.arxiv_2405_14686
