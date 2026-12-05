module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19494.FrenetReductions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Planar Dual Curve Families with Nonconstant Dual Curvature

Formalizes Examples 7 and 8 in Section 4 (`curves-dual-space.tex`, lines 450–475) of Rafael López,
*Differential geometry of curves in dual space* (`arXiv:2411.19494v1`), proved under standard Lean
axioms:

1. **Planar dual curves with linear dual curvature $1/r + 2\varepsilon s$ (Example 7)**:
   `example7Curve` constructs the smooth arc-length planar dual curve family with circular real
   part of radius $r > 0$, proves its moving-frame expansion
   `dualPartCurve_example7Curve_eq_movingFrame`, computes the Euclidean Frenet curvature
   $(r |s^2 + a|)^{-1}$ of its dual part for general $a \in \mathbb{R}$, and establishes unit speed
   and Euclidean curvature $(9^{1/3} r \sigma^{2/3})^{-1}$ for the arc-length reparametrization
   `example7BetaArcLength` at $a = 0$.
2. **Planar dual curves with logarithmic-spiral real part and curvature
   $\frac{1}{s} + \frac{1}{s^2}\varepsilon$ (Example 8)**:
   `example8Curve` constructs the smooth arc-length planar dual curve family on $(0, \infty)$,
   computes its dual curvature $\frac{1}{s} + \frac{1}{s^2}\varepsilon$ and the log-spiral
   Euclidean curvature $|1 - a s|^{-1}$ of its dual part, and specializes $a = 0$ to the unit
   circle of radius $1$ and curvature $1$.
3. **Source discrepancy counterexamples**: compiling counterexamples
   `errata_example7_printed_not_arcLength`, `errata_example8_printed_not_arcLength`, and
   `errata_example8_curvature_counterexample` showing that the printed integration formulas for
   $\beta(s)$ in Examples 7 and 8 violate the velocity orthogonality condition
   $\langle \alpha'(s), \beta'(s)\rangle = 0$ required for arc-length dual curves, and that the
   corrected Example 8 curvature differs from $(1 + a s)^{-1}$.

## Main declarations

- `Papers.arxiv_2411_19494.example7Curve`,
  `Papers.arxiv_2411_19494.isArcLengthDualCurveOn_example7Curve`,
  `Papers.arxiv_2411_19494.dualCurvature_example7Curve`,
  `Papers.arxiv_2411_19494.dualPartCurve_example7Curve_eq_movingFrame`,
  `Papers.arxiv_2411_19494.frenetCurvature_dualPartCurve_example7Curve`,
  `Papers.arxiv_2411_19494.example7BetaArcLength`,
  `Papers.arxiv_2411_19494.norm_deriv_and_frenetCurvature_example7BetaArcLength`.
- `Papers.arxiv_2411_19494.example8Curve`,
  `Papers.arxiv_2411_19494.isArcLengthDualCurveOn_example8Curve`,
  `Papers.arxiv_2411_19494.dualCurvature_example8Curve`,
  `Papers.arxiv_2411_19494.frenetCurvature_dualPartCurve_example8Curve`,
  `Papers.arxiv_2411_19494.norm_and_frenetCurvature_dualPartCurve_example8Curve_zero`.
- `Papers.arxiv_2411_19494.example7PrintedBeta`,
  `Papers.arxiv_2411_19494.errata_example7_printed_not_arcLength`,
  `Papers.arxiv_2411_19494.example8PrintedBeta`,
  `Papers.arxiv_2411_19494.errata_example8_printed_not_arcLength`,
  `Papers.arxiv_2411_19494.errata_example8_curvature_counterexample`.

## Source correspondence

- Section 4, Example 7 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 450–462):
  `example7Curve`, `contDiff_example7Curve`, `isArcLengthDualCurveOn_example7Curve`,
  `dualCurvature_example7Curve`, `dualPartCurve_example7Curve_eq_movingFrame`,
  `frenetCurvature_dualPartCurve_example7Curve`, `example7BetaArcLength`,
  `norm_deriv_and_frenetCurvature_example7BetaArcLength`.
- Section 4, Example 8 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 464–474):
  `example8Curve`, `contDiffOn_example8Curve`, `isArcLengthDualCurveOn_example8Curve`,
  `dualCurvature_example8Curve`, `frenetCurvature_dualPartCurve_example8Curve`,
  `norm_and_frenetCurvature_dualPartCurve_example8Curve_zero`.

## Formalization Notes

1. In `curves-dual-space.tex` lines 456–457 (`arXiv:2411.19494v1`, Example 7), the printed formula
   for $\beta(s)$ writes $(r - s)\sin(s/r)$ instead of $-s\sin(s/r)$, adding an extraneous term
   $2 r^3(\sin(s/r), 0)$ (and flipping $-2r^2$ to $+2r^2$ on line 457); as proved in
   `errata_example7_printed_not_arcLength`, this breaks orthogonality
   $\langle \alpha'(0), \beta_{\mathrm{print}}'(0)\rangle = 2 r^2 \neq 0$ for every $r > 0$. In
   addition, the arc-length curvature $1 / (\sqrt[3]{9}\, r\, \sigma^{2/3})$ on line 461 holds for
   the $a = 0$ branch ($\int_0^u 2 w\,\mathrm{d}w = u^2$), whereas for general $a$ the Euclidean
   curvature of $\beta$ is $(r |s^2 + a|)^{-1}$.
2. In `curves-dual-space.tex` lines 469–473 (`arXiv:2411.19494v1`, Example 8), the printed formula
   for $\beta(s)$ subtracts $a \alpha(s)$ instead of adding $a J(\alpha(s))$ when integrating
   $a N_\alpha(s)$; as proved in `errata_example8_printed_not_arcLength`, this yields
   $\langle \alpha'(s), \beta_{\mathrm{print}}'(s)\rangle = -a \neq 0$ for every $a \neq 0$ and
   $s > 0$. With the corrected quadrature `example8Curve` satisfying
   $\beta'(s) = (-1/s + a) N_\alpha(s)$, the positive Euclidean curvature of $\beta$ is
   $|1 - a s|^{-1}$ rather than $(1 + a s)^{-1}$, as witnessed by
   `errata_example8_curvature_counterexample` at $a = 1$, $s = 2$.
-/

public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Planar Coordinate and Norm Helpers -/

private lemma hasDerivAt_vec2 {f₁ f₂ : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2)))
      (toLp 2 ![f₁', f₂']) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₁', f₂'] : EuclideanSpace ℝ (Fin 2)) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₁', f₂'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₁
  · exact h₂

private lemma contDiff_vec2 {k : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) :
    ContDiff ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2))) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂

private lemma contDiffOn_vec2 {k : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ} {I : Set ℝ}
    (h₁ : ContDiffOn ℝ k f₁ I) (h₂ : ContDiffOn ℝ k f₂ I) :
    ContDiffOn ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2))) I := by
  rw [contDiffOn_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂

private lemma euclidean_inner_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, b⟫ = ∑ i : Fin n, a.ofLp i * b.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_unit_vec2 (θ : ℝ) :
    ‖(toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma norm_normal_vec2 (θ : ℝ) :
    ‖(toLp 2 ![-Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-! ### 2. Planar Dual Curve Family with Dual Curvature $1/r + 2\varepsilon s$ -/

/-- Planar dual curve family with circular real part $\alpha(s) = r(\sin(s/r), -\cos(s/r))$ and
dual part $\beta(s) = (r(s^2 - 2r^2 + a)\cos(s/r) - 2r^2 s\sin(s/r),
r(s^2 - 2r^2 + a)\sin(s/r) + 2r^2 s\cos(s/r))$ realizing dual curvature $1/r + 2\varepsilon s$ for
$r > 0$. -/
noncomputable def example7Curve (r a s : ℝ) : DualSpace 2 :=
  dualVec (toLp 2 ![r * Real.sin (s / r), -r * Real.cos (s / r)])
    (toLp 2 ![r * (s ^ 2 - 2 * r ^ 2 + a) * Real.cos (s / r) - 2 * r ^ 2 * s * Real.sin (s / r),
      r * (s ^ 2 - 2 * r ^ 2 + a) * Real.sin (s / r) + 2 * r ^ 2 * s * Real.cos (s / r)])

lemma example7Curve_def (r a s : ℝ) :
    example7Curve r a s =
      dualVec (toLp 2 ![r * Real.sin (s / r), -r * Real.cos (s / r)])
        (toLp 2
          ![r * (s ^ 2 - 2 * r ^ 2 + a) * Real.cos (s / r) - 2 * r ^ 2 * s * Real.sin (s / r),
            r * (s ^ 2 - 2 * r ^ 2 + a) * Real.sin (s / r) +
              2 * r ^ 2 * s * Real.cos (s / r)]) := by rfl

@[simp, grind =] theorem realPartCurve_example7Curve (r a : ℝ) :
    realPartCurve (example7Curve r a) =
      fun s ↦ toLp 2 ![r * Real.sin (s / r), -r * Real.cos (s / r)] := by
  funext s; rw [realPartCurve_def, example7Curve_def, realPartVec_dualVec]

@[simp, grind =] theorem dualPartCurve_example7Curve (r a : ℝ) :
    dualPartCurve (example7Curve r a) = fun s ↦
      toLp 2 ![r * (s ^ 2 - 2 * r ^ 2 + a) * Real.cos (s / r) - 2 * r ^ 2 * s * Real.sin (s / r),
        r * (s ^ 2 - 2 * r ^ 2 + a) * Real.sin (s / r) + 2 * r ^ 2 * s * Real.cos (s / r)] := by
  funext s; rw [dualPartCurve_def, example7Curve_def, dualPartVec_dualVec]

theorem contDiff_example7Curve (r a : ℝ) : ContDiff ℝ ∞ (example7Curve r a) := by
  rw [funext (example7Curve_def r a), contDiff_dualVec_iff]
  have hcos : ContDiff ℝ ∞ (fun s ↦ Real.cos (s / r)) :=
    Real.contDiff_cos.comp (contDiff_id.div_const r)
  have hsin : ContDiff ℝ ∞ (fun s ↦ Real.sin (s / r)) :=
    Real.contDiff_sin.comp (contDiff_id.div_const r)
  have hp : ContDiff ℝ ∞ (fun s : ℝ ↦ r * (s ^ 2 - 2 * r ^ 2 + a)) :=
    contDiff_const.mul (((contDiff_id.pow 2).sub contDiff_const).add contDiff_const)
  refine ⟨contDiff_vec2 (contDiff_const.mul hsin) (contDiff_const.mul hcos), contDiff_vec2 ?_ ?_⟩
  · exact (hp.mul hcos).sub ((contDiff_const.mul contDiff_id).mul hsin)
  · exact (hp.mul hsin).add ((contDiff_const.mul contDiff_id).mul hcos)

private lemma deriv_realPartCurve_example7Curve {r : ℝ} (hr : r ≠ 0) (a s : ℝ) :
    deriv (realPartCurve (example7Curve r a)) s =
      toLp 2 ![Real.cos (s / r), Real.sin (s / r)] := by
  rw [realPartCurve_example7Curve]
  have h0 : HasDerivAt (fun t : ℝ ↦ r * Real.sin (t / r)) (Real.cos (s / r)) s := by
    refine (((Real.hasDerivAt_sin (s / r)).comp s ((hasDerivAt_id' s).div_const r)).const_mul
      r).congr_deriv ?_
    field_simp [hr]
  have h1 : HasDerivAt (fun t : ℝ ↦ -r * Real.cos (t / r)) (Real.sin (s / r)) s := by
    refine (((Real.hasDerivAt_cos (s / r)).comp s ((hasDerivAt_id' s).div_const r)).const_mul
      (-r)).congr_deriv ?_
    field_simp [hr]
  exact (hasDerivAt_vec2 h0 h1).deriv

private lemma hasDerivAt_dualPartCurve_example7Curve {r : ℝ} (hr : r ≠ 0) (a s : ℝ) :
    HasDerivAt (dualPartCurve (example7Curve r a))
      (toLp 2 ![-(s ^ 2 + a) * Real.sin (s / r), (s ^ 2 + a) * Real.cos (s / r)]) s := by
  rw [dualPartCurve_example7Curve]
  have hp : HasDerivAt (fun t : ℝ ↦ r * (t ^ 2 - 2 * r ^ 2 + a)) (2 * r * s) s := by
    refine (((((hasDerivAt_id' s).pow 2).sub_const (2 * r ^ 2)).add_const a).const_mul
      r).congr_deriv ?_
    ring
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t / r)) (-Real.sin (s / r) * (1 / r)) s := by
    refine ((Real.hasDerivAt_cos (s / r)).comp s ((hasDerivAt_id' s).div_const r)).congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t / r)) (Real.cos (s / r) * (1 / r)) s := by
    refine ((Real.hasDerivAt_sin (s / r)).comp s ((hasDerivAt_id' s).div_const r)).congr_deriv ?_
    ring
  have hq : HasDerivAt (fun t : ℝ ↦ 2 * r ^ 2 * t) (2 * r ^ 2) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2 * r ^ 2))
  have h0 := (hp.mul hcos).sub (hq.mul hsin)
  have h1 := (hp.mul hsin).add (hq.mul hcos)
  refine hasDerivAt_vec2 (h0.congr_deriv ?_) (h1.congr_deriv ?_)
  · field_simp [hr]; ring
  · field_simp [hr]; ring

private lemma deriv_dualPartCurve_example7Curve {r : ℝ} (hr : r ≠ 0) (a s : ℝ) :
    deriv (dualPartCurve (example7Curve r a)) s =
      toLp 2 ![-(s ^ 2 + a) * Real.sin (s / r), (s ^ 2 + a) * Real.cos (s / r)] :=
  (hasDerivAt_dualPartCurve_example7Curve hr a s).deriv

/-- Decomposition of the dual part of `example7Curve r a` in the orthogonal frame
$\{\alpha'(s), \alpha(s)\}$:
$\beta(s) = r(s^2 - 2r^2 + a)\alpha'(s) - 2 r s \alpha(s)$ for $r \neq 0$. -/
theorem dualPartCurve_example7Curve_eq_movingFrame {r : ℝ} (hr : r ≠ 0) (a s : ℝ) :
    dualPartCurve (example7Curve r a) s =
      (r * (s ^ 2 - 2 * r ^ 2 + a)) • deriv (realPartCurve (example7Curve r a)) s -
        (2 * r * s) • realPartCurve (example7Curve r a) s := by
  rw [deriv_realPartCurve_example7Curve hr, realPartCurve_example7Curve,
    dualPartCurve_example7Curve]
  ext i; fin_cases i <;> simp <;> ring

theorem isArcLengthDualCurveOn_example7Curve {r : ℝ} (hr : r ≠ 0) (a : ℝ) :
    IsArcLengthDualCurveOn (example7Curve r a) Set.univ := by
  rw [isArcLengthDualCurveOn_iff isOpen_univ]
  refine ⟨(contDiff_example7Curve r a).contDiffOn.of_le (by simp), fun s _ ↦ ⟨?_, ?_⟩⟩
  · rw [deriv_realPartCurve_example7Curve hr]; exact norm_unit_vec2 (s / r)
  · rw [deriv_realPartCurve_example7Curve hr, deriv_dualPartCurve_example7Curve hr,
      euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma deriv2_dualPartCurve_example7Curve {r : ℝ} (hr : r ≠ 0) (a s : ℝ) :
    deriv (deriv (dualPartCurve (example7Curve r a))) s =
      toLp 2 ![-2 * s * Real.sin (s / r) - ((s ^ 2 + a) / r) * Real.cos (s / r),
        2 * s * Real.cos (s / r) - ((s ^ 2 + a) / r) * Real.sin (s / r)] := by
  rw [funext (deriv_dualPartCurve_example7Curve hr a)]
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t / r)) (-Real.sin (s / r) * (1 / r)) s := by
    refine ((Real.hasDerivAt_cos (s / r)).comp s ((hasDerivAt_id' s).div_const r)).congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t / r)) (Real.cos (s / r) * (1 / r)) s := by
    refine ((Real.hasDerivAt_sin (s / r)).comp s ((hasDerivAt_id' s).div_const r)).congr_deriv ?_
    ring
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a) (2 * s) s := by
    refine (((hasDerivAt_id' s).pow 2).add_const a).congr_deriv ?_; ring
  have h0 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + a) * Real.sin (t / r))
      (-2 * s * Real.sin (s / r) - ((s ^ 2 + a) / r) * Real.cos (s / r)) s := by
    refine (hp.neg.mul hsin).congr_deriv ?_
    change -(2 * s) * Real.sin (s / r) + -(s ^ 2 + a) * (Real.cos (s / r) * (1 / r)) = _
    field_simp [hr]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + a) * Real.cos (t / r))
      (2 * s * Real.cos (s / r) - ((s ^ 2 + a) / r) * Real.sin (s / r)) s := by
    refine (hp.mul hcos).congr_deriv ?_
    change 2 * s * Real.cos (s / r) + (s ^ 2 + a) * (-Real.sin (s / r) * (1 / r)) = _
    field_simp [hr]; ring
  exact (hasDerivAt_vec2 h0 h1).deriv

theorem dualCurvature_example7Curve {r : ℝ} (hr : 0 < r) (a s : ℝ) :
    dualCurvature (example7Curve r a) s =
      TrivSqZeroExt.inl (1 / r) + TrivSqZeroExt.inr (2 * s) := by
  have hd2_real : deriv (deriv (realPartCurve (example7Curve r a))) s =
      toLp 2 ![-(1 / r) * Real.sin (s / r), (1 / r) * Real.cos (s / r)] := by
    rw [funext (deriv_realPartCurve_example7Curve hr.ne' a)]
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.cos (t / r)) (-(1 / r) * Real.sin (s / r)) s := by
      refine ((Real.hasDerivAt_cos (s / r)).comp s ((hasDerivAt_id' s).div_const r)).congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / r)) ((1 / r) * Real.cos (s / r)) s := by
      refine ((Real.hasDerivAt_sin (s / r)).comp s ((hasDerivAt_id' s).div_const r)).congr_deriv ?_
      ring
    exact (hasDerivAt_vec2 h0 h1).deriv
  rw [dualCurvature_def, deriv2_eq_dualVec isOpen_univ
      ((contDiff_example7Curve r a).contDiffOn.of_le (by simp)) (Set.mem_univ s),
    hd2_real, deriv2_dualPartCurve_example7Curve hr.ne' a s, dualNorm_dualVec]
  have hnorm :
      ‖(toLp 2 ![-(1 / r) * Real.sin (s / r), (1 / r) * Real.cos (s / r)] :
        EuclideanSpace ℝ (Fin 2))‖ = 1 / r := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    linear_combination (1 / r) ^ 2 * Real.sin_sq_add_cos_sq (s / r)
  have hinner :
      ⟪(toLp 2 ![-(1 / r) * Real.sin (s / r), (1 / r) * Real.cos (s / r)] :
          EuclideanSpace ℝ (Fin 2)),
        toLp 2 ![-2 * s * Real.sin (s / r) - ((s ^ 2 + a) / r) * Real.cos (s / r),
          2 * s * Real.cos (s / r) - ((s ^ 2 + a) / r) * Real.sin (s / r)]⟫ / (1 / r) =
      2 * s := by
    rw [euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnum : -(1 / r) * Real.sin (s / r) *
          (-2 * s * Real.sin (s / r) - ((s ^ 2 + a) / r) * Real.cos (s / r)) +
        (1 / r) * Real.cos (s / r) *
          (2 * s * Real.cos (s / r) - ((s ^ 2 + a) / r) * Real.sin (s / r)) =
        (2 * s) * (1 / r) := by
      linear_combination (2 * s / r) * Real.sin_sq_add_cos_sq (s / r)
    rw [hnum]; field_simp [hr.ne']
  rw [hnorm, hinner]

/-- For $r > 0$ and $s^2 + a \neq 0$, the dual part $\beta$ of `example7Curve r a` has Euclidean
Frenet curvature $(r |s^2 + a|)^{-1}$. -/
theorem frenetCurvature_dualPartCurve_example7Curve {r : ℝ} (hr : 0 < r) {a s : ℝ}
    (hsa : s ^ 2 + a ≠ 0) :
    frenetCurvature (dualPartCurve (example7Curve r a)) s = (r * |s ^ 2 + a|)⁻¹ := by
  have hd1 : deriv (dualPartCurve (example7Curve r a)) s =
      (s ^ 2 + a) • toLp 2 ![-Real.sin (s / r), Real.cos (s / r)] := by
    rw [deriv_dualPartCurve_example7Curve hr.ne' a s]
    ext i; fin_cases i
    · simp; ring
    · simp
  have hd2 : deriv (deriv (dualPartCurve (example7Curve r a))) s =
      (2 * s) • toLp 2 ![-Real.sin (s / r), Real.cos (s / r)] -
        ((s ^ 2 + a) / r) • toLp 2 ![Real.cos (s / r), Real.sin (s / r)] := by
    rw [deriv2_dualPartCurve_example7Curve hr.ne' a s]
    ext i; fin_cases i <;> simp
  have hnorm_d1 : ‖deriv (dualPartCurve (example7Curve r a)) s‖ = |s ^ 2 + a| := by
    rw [hd1, norm_smul, norm_normal_vec2, mul_one, Real.norm_eq_abs]
  have horth_uv :
      ⟪(toLp 2 ![Real.cos (s / r), Real.sin (s / r)] : EuclideanSpace ℝ (Fin 2)),
        toLp 2 ![-Real.sin (s / r), Real.cos (s / r)]⟫ = 0 := by
    rw [euclidean_inner_eq_sum, Fin.sum_univ_two]; simp; ring
  have hinner_d12 :
      ⟪deriv (deriv (dualPartCurve (example7Curve r a))) s,
        deriv (dualPartCurve (example7Curve r a)) s⟫ =
      (2 * s) * (s ^ 2 + a) := by
    rw [hd1, hd2, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_normal_vec2, one_pow, mul_one, real_inner_smul_left,
      real_inner_smul_right, horth_uv]
    ring
  have hacc : curveNormalAccel (dualPartCurve (example7Curve r a)) s =
      (-((s ^ 2 + a) / r)) • toLp 2 ![Real.cos (s / r), Real.sin (s / r)] := by
    rw [curveNormalAccel_def, hnorm_d1, sq_abs, hinner_d12, hd1, hd2, smul_smul, smul_smul]
    have hcoeff : ((s ^ 2 + a) ^ 2)⁻¹ * (2 * s * (s ^ 2 + a)) * (s ^ 2 + a) = 2 * s := by
      field_simp [hsa]
    rw [hcoeff]
    ext i; fin_cases i <;> simp
  have habs_ne : |s ^ 2 + a| ≠ 0 := abs_ne_zero.mpr hsa
  rw [frenetCurvature_def, hnorm_d1, hacc, norm_smul, norm_unit_vec2, mul_one,
    Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hr]
  field_simp [hr.ne', habs_ne]

/-- Arc-length reparametrization $\tilde{\beta}(\sigma) = \beta((3\sigma)^{1/3})$ of the dual part
of `example7Curve r 0` on $(0, \infty)$. -/
noncomputable def example7BetaArcLength (r σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  dualPartCurve (example7Curve r 0) ((3 * σ) ^ ((1 : ℝ) / 3))

lemma example7BetaArcLength_def (r σ : ℝ) :
    example7BetaArcLength r σ =
      dualPartCurve (example7Curve r 0) ((3 * σ) ^ ((1 : ℝ) / 3)) := by rfl

/-- For $r > 0$ and $\sigma > 0$, `example7BetaArcLength r` is unit-speed and has Euclidean Frenet
curvature $\frac{1}{9^{1/3} r \sigma^{2/3}}$. -/
theorem norm_deriv_and_frenetCurvature_example7BetaArcLength {r σ : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) :
    ‖deriv (example7BetaArcLength r) σ‖ = 1 ∧
      frenetCurvature (example7BetaArcLength r) σ =
        1 / ((9 : ℝ) ^ ((1 : ℝ) / 3) * r * σ ^ ((2 : ℝ) / 3)) := by
  let g : ℝ → ℝ := fun t ↦ (3 * t) ^ ((1 : ℝ) / 3)
  have hg_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g t := fun t ht ↦
    Real.rpow_pos_of_pos (mul_pos (by norm_num) (mem_Ioi.mp ht)) _
  have hg_has : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g ((g t) ^ (-2 : ℝ)) t := fun t ht ↦ by
    have ht3 : 3 * t ≠ 0 := (mul_pos (by norm_num) (mem_Ioi.mp ht)).ne'
    have h3 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 t := by
      simpa using (hasDerivAt_id' t).const_mul 3
    have hd := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl ht3)).comp t h3
    refine hd.congr_deriv ?_
    dsimp [g]
    rw [← Real.rpow_mul (mul_pos (by norm_num) (mem_Ioi.mp ht)).le]
    norm_num
    ring
  have hβ_contDiff : ContDiff ℝ ∞ (dualPartCurve (example7Curve r 0)) := by
    have h := (contDiff_dualVec_iff.mp (contDiff_example7Curve r 0)).2
    rwa [← dualPartCurve_example7Curve r 0] at h
  have h1_has : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (example7BetaArcLength r)
        (toLp 2 ![-Real.sin (g t / r), Real.cos (g t / r)]) t := fun t ht ↦ by
    have hβ_t : HasDerivAt (dualPartCurve (example7Curve r 0))
        (deriv (dualPartCurve (example7Curve r 0)) (g t)) (g t) :=
      ((hβ_contDiff.differentiable (by simp)).differentiableAt (x := g t)).hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ dualPartCurve (example7Curve r 0) (g x))
        ((g t) ^ (-2 : ℝ) • deriv (dualPartCurve (example7Curve r 0)) (g t)) t :=
      hβ_t.scomp t (hg_has t ht)
    refine hcomp.congr_deriv ?_
    rw [deriv_dualPartCurve_example7Curve hr.ne' 0 (g t)]
    have hg2 : (g t) ^ (-2 : ℝ) * (g t ^ 2 + 0) = 1 := by
      rw [add_zero, ← Real.rpow_natCast (g t) 2, ← Real.rpow_add (hg_pos t ht)]
      norm_num
    ext i; fin_cases i <;> dsimp
    · linear_combination (-Real.sin (g t / r)) * hg2
    · linear_combination (Real.cos (g t / r)) * hg2
  have hd1_ev : deriv (example7BetaArcLength r) =ᶠ[𝓝 σ]
      fun t ↦ toLp 2 ![-Real.sin (g t / r), Real.cos (g t / r)] :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hσ) fun t ht ↦ (h1_has t ht).deriv
  have hspd : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv (example7BetaArcLength r) t‖ = 1 := fun t ht ↦ by
    rw [(h1_has t ht).deriv]; exact norm_normal_vec2 (g t / r)
  have hd2_has : HasDerivAt (deriv (example7BetaArcLength r))
      (((g σ) ^ (-2 : ℝ) / r) • toLp 2 ![-Real.cos (g σ / r), -Real.sin (g σ / r)]) σ := by
    have hsin : HasDerivAt (fun t ↦ -Real.sin (g t / r))
        (-Real.cos (g σ / r) * ((g σ) ^ (-2 : ℝ) / r)) σ := by
      refine ((Real.hasDerivAt_sin (g σ / r)).comp σ
        ((hg_has σ hσ).div_const r)).neg.congr_deriv ?_
      change -(Real.cos (g σ / r) * (g σ ^ (-2 : ℝ) / r)) = _
      ring
    have hcos : HasDerivAt (fun t ↦ Real.cos (g t / r))
        (-Real.sin (g σ / r) * ((g σ) ^ (-2 : ℝ) / r)) σ := by
      refine ((Real.hasDerivAt_cos (g σ / r)).comp σ ((hg_has σ hσ).div_const r)).congr_deriv ?_
      change -Real.sin (g σ / r) * (g σ ^ (-2 : ℝ) / r) = _
      ring
    refine ((hasDerivAt_vec2 hsin hcos).congr_of_eventuallyEq hd1_ev).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  have hg_contDiffAt : ContDiffAt ℝ 2 g σ := by
    have h3 : ContDiffAt ℝ 2 (fun t : ℝ ↦ 3 * t) σ :=
      (contDiff_const.mul contDiff_id).contDiffAt
    exact (Real.contDiffAt_rpow_const (p := (1 : ℝ) / 3)
      (Or.inl (mul_pos (by norm_num) hσ).ne')).comp σ h3
  have hβ_at : ContDiffAt ℝ 2 (example7BetaArcLength r) σ :=
    ((hβ_contDiff.of_le (by norm_num)).contDiffAt (x := g σ)).comp σ hg_contDiffAt
  refine ⟨hspd σ hσ, ?_⟩
  rw [frenetCurvature_of_unitSpeed hβ_at (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hσ) hspd),
    hd2_has.deriv, norm_smul]
  have hnorm_vec :
      ‖(toLp 2 ![-Real.cos (g σ / r), -Real.sin (g σ / r)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hg_pos_σ := hg_pos σ hσ
  have hcoeff_pos : 0 < (g σ) ^ (-2 : ℝ) / r := div_pos (Real.rpow_pos_of_pos hg_pos_σ _) hr
  rw [hnorm_vec, mul_one, Real.norm_of_nonneg hcoeff_pos.le]
  have h9 : (9 : ℝ) ^ ((1 : ℝ) / 3) = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow_eq : (g σ) ^ (-2 : ℝ) = ((9 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ ((2 : ℝ) / 3))⁻¹ := by
    dsimp [g]
    rw [← Real.rpow_mul (mul_pos (by norm_num) hσ).le, Real.mul_rpow (by norm_num) hσ.le, h9,
      mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg hσ.le]
    norm_num
  rw [hpow_eq, div_eq_mul_inv, ← mul_inv]
  ring

/-- Printed dual-part candidate adding the term $2 r^3(\sin(s/r), 0)$ to the dual part of
`example7Curve r a`. -/
noncomputable def example7PrintedBeta (r a s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  dualPartCurve (example7Curve r a) s + toLp 2 ![2 * r ^ 3 * Real.sin (s / r), 0]

lemma example7PrintedBeta_def (r a s : ℝ) :
    example7PrintedBeta r a s =
      dualPartCurve (example7Curve r a) s + toLp 2 ![2 * r ^ 3 * Real.sin (s / r), 0] := by rfl

/-- For every $r > 0$ and $a \in \mathbb{R}$, the printed dual-part candidate `example7PrintedBeta`
has inner product $\langle \alpha'(0), \beta_{\mathrm{print}}'(0)\rangle = 2 r^2 \neq 0$ with the
real velocity at $s = 0$, so the resulting planar dual curve is not parametrized by arc length on
$\mathbb{R}$. -/
theorem errata_example7_printed_not_arcLength {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ⟪deriv (realPartCurve (example7Curve r a)) 0, deriv (example7PrintedBeta r a) 0⟫ =
      2 * r ^ 2 ∧
    ¬ IsArcLengthDualCurveOn
      (fun s ↦ dualVec (realPartCurve (example7Curve r a) s) (example7PrintedBeta r a s))
      Set.univ := by
  have hextra : HasDerivAt
      (fun s : ℝ ↦ (toLp 2 ![2 * r ^ 3 * Real.sin (s / r), 0] : EuclideanSpace ℝ (Fin 2)))
      (toLp 2 ![2 * r ^ 2, 0]) 0 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ 2 * r ^ 3 * Real.sin (s / r)) (2 * r ^ 2) 0 := by
      refine (((Real.hasDerivAt_sin ((0 : ℝ) / r)).comp 0
        ((hasDerivAt_id' (0 : ℝ)).div_const r)).const_mul (2 * r ^ 3)).congr_deriv ?_
      rw [zero_div, Real.cos_zero]
      field_simp [hr.ne']
    exact hasDerivAt_vec2 h0 (hasDerivAt_const 0 0)
  have hd_print : deriv (example7PrintedBeta r a) 0 = toLp 2 ![2 * r ^ 2, a] := by
    rw [funext (example7PrintedBeta_def r a)]
    refine ((hasDerivAt_dualPartCurve_example7Curve hr.ne' a 0).add hextra).congr_deriv ?_ |>.deriv
    ext i; fin_cases i <;> simp
  have hinner :
      ⟪deriv (realPartCurve (example7Curve r a)) 0, deriv (example7PrintedBeta r a) 0⟫ =
        2 * r ^ 2 := by
    rw [deriv_realPartCurve_example7Curve hr.ne' a 0, hd_print, euclidean_inner_eq_sum,
      Fin.sum_univ_two]
    simp
  refine ⟨hinner, fun harc ↦ ?_⟩
  have horth := (((isArcLengthDualCurveOn_iff isOpen_univ).mp harc).2 0 (Set.mem_univ 0)).2
  have hreal : realPartCurve
      (fun s ↦ dualVec (realPartCurve (example7Curve r a) s) (example7PrintedBeta r a s)) =
      realPartCurve (example7Curve r a) :=
    funext fun s ↦ by rw [realPartCurve_def, realPartVec_dualVec]
  have hdual : dualPartCurve
      (fun s ↦ dualVec (realPartCurve (example7Curve r a) s) (example7PrintedBeta r a s)) =
      example7PrintedBeta r a :=
    funext fun s ↦ by rw [dualPartCurve_def, dualPartVec_dualVec]
  rw [hreal, hdual, hinner] at horth
  nlinarith [sq_pos_of_pos hr]

/-! ### 3. Planar Dual Curve Family with Dual Curvature $\frac{1}{s} + \frac{1}{s^2}\varepsilon$ -/

/-- Planar dual curve family on $(0, \infty)$ with logarithmic-spiral real part
$\alpha(s) = \frac{s}{2}(\sin(\log s) + \cos(\log s), \sin(\log s) - \cos(\log s))$ and dual part
$\beta(s) = (-\cos(\log s) + \frac{a s}{2}(\cos(\log s) - \sin(\log s)),
-\sin(\log s) + \frac{a s}{2}(\cos(\log s) + \sin(\log s)))$ realizing dual curvature
$\frac{1}{s} + \frac{1}{s^2}\varepsilon$. -/
noncomputable def example8Curve (a s : ℝ) : DualSpace 2 :=
  dualVec
    (toLp 2 ![s / 2 * (Real.sin (Real.log s) + Real.cos (Real.log s)),
      s / 2 * (Real.sin (Real.log s) - Real.cos (Real.log s))])
    (toLp 2 ![-Real.cos (Real.log s) + a * s / 2 * (Real.cos (Real.log s) - Real.sin (Real.log s)),
      -Real.sin (Real.log s) + a * s / 2 * (Real.cos (Real.log s) + Real.sin (Real.log s))])

lemma example8Curve_def (a s : ℝ) :
    example8Curve a s =
      dualVec
        (toLp 2 ![s / 2 * (Real.sin (Real.log s) + Real.cos (Real.log s)),
          s / 2 * (Real.sin (Real.log s) - Real.cos (Real.log s))])
        (toLp 2
          ![-Real.cos (Real.log s) + a * s / 2 * (Real.cos (Real.log s) - Real.sin (Real.log s)),
            -Real.sin (Real.log s) +
              a * s / 2 * (Real.cos (Real.log s) + Real.sin (Real.log s))]) := by rfl

@[simp, grind =] theorem realPartCurve_example8Curve (a : ℝ) :
    realPartCurve (example8Curve a) = fun s ↦
      toLp 2 ![s / 2 * (Real.sin (Real.log s) + Real.cos (Real.log s)),
        s / 2 * (Real.sin (Real.log s) - Real.cos (Real.log s))] := by
  funext s; rw [realPartCurve_def, example8Curve_def, realPartVec_dualVec]

@[simp, grind =] theorem dualPartCurve_example8Curve (a : ℝ) :
    dualPartCurve (example8Curve a) = fun s ↦
      toLp 2
        ![-Real.cos (Real.log s) + a * s / 2 * (Real.cos (Real.log s) - Real.sin (Real.log s)),
          -Real.sin (Real.log s) +
            a * s / 2 * (Real.cos (Real.log s) + Real.sin (Real.log s))] := by
  funext s; rw [dualPartCurve_def, example8Curve_def, dualPartVec_dualVec]

theorem contDiffOn_example8Curve (a : ℝ) : ContDiffOn ℝ ∞ (example8Curve a) (Set.Ioi 0) := by
  rw [funext (example8Curve_def a), contDiffOn_dualVec_iff]
  have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
    contDiffOn_id.log fun _ hs ↦ (mem_Ioi.mp hs).ne'
  have hsin : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (Real.log s)) (Set.Ioi 0) :=
    Real.contDiff_sin.comp_contDiffOn hlog
  have hcos : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (Real.log s)) (Set.Ioi 0) :=
    Real.contDiff_cos.comp_contDiffOn hlog
  refine ⟨contDiffOn_vec2
      ((contDiffOn_id.div_const 2).mul (hsin.add hcos))
      ((contDiffOn_id.div_const 2).mul (hsin.sub hcos)),
    contDiffOn_vec2
      (hcos.neg.add (((contDiffOn_const.mul contDiffOn_id).div_const 2).mul (hcos.sub hsin)))
      (hsin.neg.add (((contDiffOn_const.mul contDiffOn_id).div_const 2).mul (hcos.add hsin)))⟩

private lemma deriv_realPartCurve_example8Curve (a : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (realPartCurve (example8Curve a)) s =
      toLp 2 ![Real.cos (Real.log s), Real.sin (Real.log s)] := by
  rw [realPartCurve_example8Curve]
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.log t)) (Real.cos (Real.log s) * s⁻¹) s :=
    (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have hcos : HasDerivAt (fun t ↦ Real.cos (Real.log t)) (-Real.sin (Real.log s) * s⁻¹) s :=
    (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have h0 := ((hasDerivAt_id' s).div_const 2).mul (hsin.add hcos)
  have h1 := ((hasDerivAt_id' s).div_const 2).mul (hsin.sub hcos)
  refine (hasDerivAt_vec2 (h0.congr_deriv ?_) (h1.congr_deriv ?_)).deriv
  · dsimp only [Pi.add_apply, Pi.sub_apply]; field_simp [hs.ne']; ring
  · dsimp only [Pi.add_apply, Pi.sub_apply]; field_simp [hs.ne']; ring

private lemma deriv_dualPartCurve_example8Curve (a : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (dualPartCurve (example8Curve a)) s =
      toLp 2 ![(a - s⁻¹) * (-Real.sin (Real.log s)), (a - s⁻¹) * Real.cos (Real.log s)] := by
  rw [dualPartCurve_example8Curve]
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.log t)) (Real.cos (Real.log s) * s⁻¹) s :=
    (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have hcos : HasDerivAt (fun t ↦ Real.cos (Real.log t)) (-Real.sin (Real.log s) * s⁻¹) s :=
    (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have has : HasDerivAt (fun t : ℝ ↦ a * t / 2) (a / 2) s := by
    refine (((hasDerivAt_id' s).const_mul a).div_const 2).congr_deriv ?_; ring
  have h0 := hcos.neg.add (has.mul (hcos.sub hsin))
  have h1 := hsin.neg.add (has.mul (hcos.add hsin))
  refine (hasDerivAt_vec2 (h0.congr_deriv ?_) (h1.congr_deriv ?_)).deriv
  · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; field_simp [hs.ne']; ring
  · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; field_simp [hs.ne']; ring

theorem isArcLengthDualCurveOn_example8Curve (a : ℝ) :
    IsArcLengthDualCurveOn (example8Curve a) (Set.Ioi 0) := by
  rw [isArcLengthDualCurveOn_iff isOpen_Ioi]
  refine ⟨(contDiffOn_example8Curve a).of_le (by simp), fun s hs ↦ ⟨?_, ?_⟩⟩
  · rw [deriv_realPartCurve_example8Curve a (mem_Ioi.mp hs)]
    exact norm_unit_vec2 (Real.log s)
  · rw [deriv_realPartCurve_example8Curve a (mem_Ioi.mp hs),
      deriv_dualPartCurve_example8Curve a (mem_Ioi.mp hs),
      euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp; ring

private lemma deriv2_dualPartCurve_example8Curve (a : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (dualPartCurve (example8Curve a))) s =
      toLp 2 ![s ^ (-2 : ℝ) * (-Real.sin (Real.log s)) - (a - s⁻¹) * s⁻¹ * Real.cos (Real.log s),
        s ^ (-2 : ℝ) * Real.cos (Real.log s) - (a - s⁻¹) * s⁻¹ * Real.sin (Real.log s)] := by
  have hev : deriv (dualPartCurve (example8Curve a)) =ᶠ[𝓝 s] fun t ↦
      toLp 2 ![(a - t⁻¹) * (-Real.sin (Real.log t)), (a - t⁻¹) * Real.cos (Real.log t)] :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦
      deriv_dualPartCurve_example8Curve a (mem_Ioi.mp ht)
  have hc : HasDerivAt (fun t : ℝ ↦ a - t⁻¹) (s ^ (-2 : ℝ)) s := by
    refine ((hasDerivAt_const s a).sub (hasDerivAt_inv hs.ne')).congr_deriv ?_
    rw [Real.rpow_neg hs.le, Real.rpow_two]; ring
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.log t)) (Real.cos (Real.log s) * s⁻¹) s :=
    (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have hcos : HasDerivAt (fun t ↦ Real.cos (Real.log t)) (-Real.sin (Real.log s) * s⁻¹) s :=
    (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have h0 : HasDerivAt (fun t : ℝ ↦ (a - t⁻¹) * (-Real.sin (Real.log t)))
      (s ^ (-2 : ℝ) * (-Real.sin (Real.log s)) - (a - s⁻¹) * s⁻¹ * Real.cos (Real.log s)) s := by
    refine (hc.mul hsin.neg).congr_deriv ?_
    change s ^ (-2 : ℝ) * (-Real.sin (Real.log s)) +
      (a - s⁻¹) * (-(Real.cos (Real.log s) * s⁻¹)) = _
    ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (a - t⁻¹) * Real.cos (Real.log t))
      (s ^ (-2 : ℝ) * Real.cos (Real.log s) - (a - s⁻¹) * s⁻¹ * Real.sin (Real.log s)) s := by
    refine (hc.mul hcos).congr_deriv ?_
    change s ^ (-2 : ℝ) * Real.cos (Real.log s) +
      (a - s⁻¹) * (-Real.sin (Real.log s) * s⁻¹) = _
    ring
  exact ((hasDerivAt_vec2 h0 h1).congr_of_eventuallyEq hev).deriv

theorem dualCurvature_example8Curve (a : ℝ) {s : ℝ} (hs : s ∈ Set.Ioi 0) :
    dualCurvature (example8Curve a) s =
      TrivSqZeroExt.inl (1 / s) + TrivSqZeroExt.inr (1 / s ^ 2) := by
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have hd2_real : deriv (deriv (realPartCurve (example8Curve a))) s =
      toLp 2 ![s⁻¹ * (-Real.sin (Real.log s)), s⁻¹ * Real.cos (Real.log s)] := by
    have hev : deriv (realPartCurve (example8Curve a)) =ᶠ[𝓝 s]
        fun t ↦ toLp 2 ![Real.cos (Real.log t), Real.sin (Real.log t)] :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦
        deriv_realPartCurve_example8Curve a (mem_Ioi.mp ht)
    have hcos : HasDerivAt (fun t ↦ Real.cos (Real.log t)) (s⁻¹ * (-Real.sin (Real.log s))) s := by
      have hc := (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs_pos.ne')
      refine hc.congr_deriv ?_; change -Real.sin (Real.log s) * s⁻¹ = _; ring
    have hsin : HasDerivAt (fun t ↦ Real.sin (Real.log t)) (s⁻¹ * Real.cos (Real.log s)) s := by
      have hsn := (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs_pos.ne')
      refine hsn.congr_deriv ?_; change Real.cos (Real.log s) * s⁻¹ = _; ring
    exact ((hasDerivAt_vec2 hcos hsin).congr_of_eventuallyEq hev).deriv
  rw [dualCurvature_def, deriv2_eq_dualVec isOpen_Ioi
      ((contDiffOn_example8Curve a).of_le (by simp)) hs,
    hd2_real, deriv2_dualPartCurve_example8Curve a hs_pos, dualNorm_dualVec]
  have hnorm :
      ‖(toLp 2 ![s⁻¹ * (-Real.sin (Real.log s)), s⁻¹ * Real.cos (Real.log s)] :
        EuclideanSpace ℝ (Fin 2))‖ = 1 / s := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    linear_combination (1 / s) ^ 2 * Real.sin_sq_add_cos_sq (Real.log s)
  have hinner :
      ⟪(toLp 2 ![s⁻¹ * (-Real.sin (Real.log s)), s⁻¹ * Real.cos (Real.log s)] :
          EuclideanSpace ℝ (Fin 2)),
        toLp 2 ![s ^ (-2 : ℝ) * (-Real.sin (Real.log s)) - (a - s⁻¹) * s⁻¹ * Real.cos (Real.log s),
          s ^ (-2 : ℝ) * Real.cos (Real.log s) - (a - s⁻¹) * s⁻¹ * Real.sin (Real.log s)]⟫ /
        (1 / s) = 1 / s ^ 2 := by
    rw [euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hrpow : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
      rw [Real.rpow_neg hs_pos.le, Real.rpow_two]
    have hnum : s⁻¹ * (-Real.sin (Real.log s)) *
          (s ^ (-2 : ℝ) * (-Real.sin (Real.log s)) - (a - s⁻¹) * s⁻¹ * Real.cos (Real.log s)) +
        s⁻¹ * Real.cos (Real.log s) *
          (s ^ (-2 : ℝ) * Real.cos (Real.log s) - (a - s⁻¹) * s⁻¹ * Real.sin (Real.log s)) =
        (1 / s ^ 2) * (1 / s) := by
      rw [hrpow]; field_simp [hs_pos.ne']
      linear_combination Real.sin_sq_add_cos_sq (Real.log s)
    rw [hnum]; field_simp [hs_pos.ne']
  rw [hnorm, hinner]

/-- For $s > 0$ with $a s \neq 1$, the dual part $\beta$ of `example8Curve a` has Euclidean Frenet
curvature $|1 - a s|^{-1}$. -/
theorem frenetCurvature_dualPartCurve_example8Curve (a : ℝ) {s : ℝ} (hs : 0 < s)
    (has : a * s ≠ 1) :
    frenetCurvature (dualPartCurve (example8Curve a)) s = |1 - a * s|⁻¹ := by
  have hd1 : deriv (dualPartCurve (example8Curve a)) s =
      (a - s⁻¹) • toLp 2 ![-Real.sin (Real.log s), Real.cos (Real.log s)] := by
    rw [deriv_dualPartCurve_example8Curve a hs]
    ext i; fin_cases i <;> simp
  have hd2 : deriv (deriv (dualPartCurve (example8Curve a))) s =
      s ^ (-2 : ℝ) • toLp 2 ![-Real.sin (Real.log s), Real.cos (Real.log s)] -
        ((a - s⁻¹) * s⁻¹) • toLp 2 ![Real.cos (Real.log s), Real.sin (Real.log s)] := by
    rw [deriv2_dualPartCurve_example8Curve a hs]
    ext i; fin_cases i <;> simp
  have hnorm_d1 : ‖deriv (dualPartCurve (example8Curve a)) s‖ = |a - s⁻¹| := by
    rw [hd1, norm_smul, norm_normal_vec2, mul_one, Real.norm_eq_abs]
  have horth_uv :
      ⟪(toLp 2 ![Real.cos (Real.log s), Real.sin (Real.log s)] : EuclideanSpace ℝ (Fin 2)),
        toLp 2 ![-Real.sin (Real.log s), Real.cos (Real.log s)]⟫ = 0 := by
    rw [euclidean_inner_eq_sum, Fin.sum_univ_two]; simp; ring
  have hinner_d12 :
      ⟪deriv (deriv (dualPartCurve (example8Curve a))) s,
        deriv (dualPartCurve (example8Curve a)) s⟫ =
      s ^ (-2 : ℝ) * (a - s⁻¹) := by
    rw [hd1, hd2, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_normal_vec2, one_pow, mul_one, real_inner_smul_left,
      real_inner_smul_right, horth_uv]
    ring
  have has_sub : a - s⁻¹ ≠ 0 := by
    intro h0
    have hmul := congrArg (· * s) h0
    simp only [sub_mul, zero_mul, inv_mul_cancel₀ hs.ne'] at hmul
    exact has (by linarith)
  have hacc : curveNormalAccel (dualPartCurve (example8Curve a)) s =
      (-((a - s⁻¹) * s⁻¹)) • toLp 2 ![Real.cos (Real.log s), Real.sin (Real.log s)] := by
    rw [curveNormalAccel_def, hnorm_d1, sq_abs, hinner_d12, hd1, hd2, smul_smul, smul_smul]
    have hcoeff :
        ((a - s⁻¹) ^ 2)⁻¹ * (s ^ (-2 : ℝ) * (a - s⁻¹)) = s ^ (-2 : ℝ) * (a - s⁻¹)⁻¹ := by
      field_simp [has_sub]
    rw [hcoeff, ← smul_smul, mul_assoc, inv_mul_cancel₀ has_sub, mul_one]
    ext i; fin_cases i <;> simp <;> ring
  rw [frenetCurvature_def, hnorm_d1, sq_abs, hacc, norm_smul, norm_unit_vec2, mul_one,
    Real.norm_eq_abs, abs_neg, abs_mul, abs_inv, abs_of_pos hs]
  have habs_eq : |a - s⁻¹| * s = |1 - a * s| := by
    calc |a - s⁻¹| * s
        = |a - s⁻¹| * |s| := by rw [abs_of_pos hs]
      _ = |(a - s⁻¹) * s| := (abs_mul _ _).symm
      _ = |a * s - 1| := by rw [sub_mul, inv_mul_cancel₀ hs.ne']
      _ = |1 - a * s| := abs_sub_comm _ _
  have habs_pos : 0 < |a - s⁻¹| := abs_pos.mpr has_sub
  rw [← sq_abs]
  calc (|a - s⁻¹| ^ 2)⁻¹ * (|a - s⁻¹| * s⁻¹)
      = (|a - s⁻¹| * s)⁻¹ := by field_simp [habs_pos.ne', hs.ne']
    _ = |1 - a * s|⁻¹ := by rw [habs_eq]

/-- At $a = 0$ and $s > 0$, the dual part of `example8Curve 0` lies on the unit circle of radius
$1$ and has constant Euclidean Frenet curvature $1$. -/
theorem norm_and_frenetCurvature_dualPartCurve_example8Curve_zero {s : ℝ} (hs : 0 < s) :
    ‖dualPartCurve (example8Curve 0) s‖ = 1 ∧
      frenetCurvature (dualPartCurve (example8Curve 0)) s = 1 := by
  refine ⟨?_, ?_⟩
  · rw [dualPartCurve_example8Curve]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  · rw [frenetCurvature_dualPartCurve_example8Curve 0 hs (by simp)]
    norm_num

/-- Printed dual-part candidate subtracting $a \alpha(s)$ instead of adding $a J(\alpha(s))$ in the
logarithmic-spiral construction. -/
noncomputable def example8PrintedBeta (a s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![-Real.cos (Real.log s) - a * s / 2 * (Real.cos (Real.log s) + Real.sin (Real.log s)),
    -Real.sin (Real.log s) - a * s / 2 * (Real.sin (Real.log s) - Real.cos (Real.log s))]

lemma example8PrintedBeta_def (a s : ℝ) :
    example8PrintedBeta a s =
      toLp 2
        ![-Real.cos (Real.log s) - a * s / 2 * (Real.cos (Real.log s) + Real.sin (Real.log s)),
          -Real.sin (Real.log s) -
            a * s / 2 * (Real.sin (Real.log s) - Real.cos (Real.log s))] := by rfl

/-- For every $a \neq 0$ and $s > 0$, the printed dual-part candidate `example8PrintedBeta`
satisfies $\langle \alpha'(s), \beta_{\mathrm{print}}'(s)\rangle = -a \neq 0$, so the resulting
planar dual curve is not parametrized by arc length on $(0, \infty)$. -/
theorem errata_example8_printed_not_arcLength {a : ℝ} (ha : a ≠ 0) {s : ℝ} (hs : 0 < s) :
    ⟪deriv (realPartCurve (example8Curve a)) s, deriv (example8PrintedBeta a) s⟫ = -a ∧
    ¬ IsArcLengthDualCurveOn
      (fun u ↦ dualVec (realPartCurve (example8Curve a) u) (example8PrintedBeta a u))
      (Set.Ioi 0) := by
  have hd_print : deriv (example8PrintedBeta a) s =
      toLp 2 ![s⁻¹ * Real.sin (Real.log s) - a * Real.cos (Real.log s),
        -s⁻¹ * Real.cos (Real.log s) - a * Real.sin (Real.log s)] := by
    rw [funext (example8PrintedBeta_def a)]
    have hsin : HasDerivAt (fun t ↦ Real.sin (Real.log t)) (Real.cos (Real.log s) * s⁻¹) s :=
      (Real.hasDerivAt_sin (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
    have hcos : HasDerivAt (fun t ↦ Real.cos (Real.log t)) (-Real.sin (Real.log s) * s⁻¹) s :=
      (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
    have has : HasDerivAt (fun t : ℝ ↦ a * t / 2) (a / 2) s := by
      refine (((hasDerivAt_id' s).const_mul a).div_const 2).congr_deriv ?_; ring
    have h0 := hcos.neg.sub (has.mul (hcos.add hsin))
    have h1 := hsin.neg.sub (has.mul (hsin.sub hcos))
    refine (hasDerivAt_vec2 (h0.congr_deriv ?_) (h1.congr_deriv ?_)).deriv
    · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; field_simp [hs.ne']; ring
    · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; field_simp [hs.ne']; ring
  have hinner :
      ⟪deriv (realPartCurve (example8Curve a)) s, deriv (example8PrintedBeta a) s⟫ = -a := by
    rw [deriv_realPartCurve_example8Curve a hs, hd_print, euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-a) * Real.cos_sq_add_sin_sq (Real.log s)
  refine ⟨hinner, fun harc ↦ ?_⟩
  have horth := (((isArcLengthDualCurveOn_iff isOpen_Ioi).mp harc).2 s hs).2
  have hreal : realPartCurve
      (fun u ↦ dualVec (realPartCurve (example8Curve a) u) (example8PrintedBeta a u)) =
      realPartCurve (example8Curve a) :=
    funext fun u ↦ by rw [realPartCurve_def, realPartVec_dualVec]
  have hdual : dualPartCurve
      (fun u ↦ dualVec (realPartCurve (example8Curve a) u) (example8PrintedBeta a u)) =
      example8PrintedBeta a :=
    funext fun u ↦ by rw [dualPartCurve_def, dualPartVec_dualVec]
  rw [hreal, hdual, hinner, neg_eq_zero] at horth
  exact ha horth

/-- At $a = 1$ and $s = 2$, the corrected curve `example8Curve 1` on $(0, \infty)$ has dual-part
Euclidean Frenet curvature $|1 - 1 \cdot 2|^{-1} = 1$, whereas the printed formula
$(1 + a s)^{-1}$ evaluates to $1 / 3 \neq 1$. -/
theorem errata_example8_curvature_counterexample :
    frenetCurvature (dualPartCurve (example8Curve 1)) 2 = 1 ∧
      frenetCurvature (dualPartCurve (example8Curve 1)) 2 ≠ (1 + 1 * (2 : ℝ))⁻¹ := by
  have hk : frenetCurvature (dualPartCurve (example8Curve 1)) 2 = 1 := by
    rw [frenetCurvature_dualPartCurve_example8Curve 1 (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hk, ?_⟩
  rw [hk]
  norm_num

end Papers.arxiv_2411_19494
