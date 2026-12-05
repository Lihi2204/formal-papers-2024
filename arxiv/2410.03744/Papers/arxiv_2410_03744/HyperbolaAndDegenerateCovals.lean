module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.OvalsAndTriangulation
public import Papers.arxiv_2410_03744.CovalsAndConics
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hyperbola and Degenerate Two-Pole Covals (§3.3)

Formalization of the hyperbola coval $p(a)\,p(b) = -L$ and the degenerate case $p(a)\,p(b) = 0$
from Section 3.3 of Petr Blaschke's *Coval description of the boundary of a numerical range and the
secondary values of a matrix* (`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.hyperbolaSlopePoly`,
  `Papers.arxiv_2410_03744.pedalCoord_slope_mul_eq_neg_iff`,
  `Papers.arxiv_2410_03744.hasDerivAt_hyperbolaSlopePoly`,
  `Papers.arxiv_2410_03744.hyperbola_singularSolution_elimination`,
  `Papers.arxiv_2410_03744.hyperbolaSingularQuadric`,
  `Papers.arxiv_2410_03744.hyperbola_singularSolution_quadric`,
  `Papers.arxiv_2410_03744.hyperbola_singularSolution_discriminant`,
  `Papers.arxiv_2410_03744.hyperbola_discriminant_pos`,
  `Papers.arxiv_2410_03744.hyperbola_degenerate_of_le`,
  `Papers.arxiv_2410_03744.neg_quarter_dist_sq_le_pedalCoord_mul`:
  slope differential equation, singular-solution elimination, quadric discriminant
  $16 L (\|a - b\|^2 - 4L)$, hyperbola regime $4L < \|a - b\|^2$, degenerate double-line and
  empty-locus regimes $\|a - b\|^2 \le 4L$, and the universal lower bound
  $-\|a - b\|^2 / 4 \le p(a)\,p(b)$.
- `Papers.arxiv_2410_03744.pedalCoord_mul_eq_zero_singular_elimination`,
  `Papers.arxiv_2410_03744.singularSolution_zero_strictly_larger_than_segment`,
  `Papers.arxiv_2410_03744.mem_segment_iff_forall_pedalCoord_mul_nonpos`:
  elimination of `m` from $p(a)\,p(b) = 0$ yielding collinearity (which strictly contains the
  segment $[a, b]$), and the exact envelope characterization of $[a, b]$ by $p(a)\,p(b) \le 0$
  on lines through $z$.

## Source correspondence

- `covalnumrange3rev.tex` §3.3 (`arXiv:2410.03744v1`, L923–929).

## Formalization Notes

None in the results formalized in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Filter

private theorem hasDerivAt_poly2_h (A B C m : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A * t ^ 2 + B * t + C) (2 * A * m + B) m := by
  have ht2 := ((hasDerivAt_id' m).pow 2).const_mul A
  have h := (ht2.add ((hasDerivAt_id' m).const_mul B)).add_const C
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private theorem quadratic_common_root_elim_h (A B C m : ℝ)
    (hf : A * m ^ 2 - B * m + C = 0) (hdf : 2 * A * m - B = 0) : B ^ 2 - 4 * A * C = 0 := by
  have hid : 4 * A * (A * m ^ 2 - B * m + C) = (2 * A * m - B) ^ 2 - (B ^ 2 - 4 * A * C) := by
    ring
  rw [hf, hdf] at hid
  linarith

private theorem complex_norm_sq_eq_h (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-! ### Hyperbola Coval `p(a) p(b) = -L` (§3.3) -/

/-- Differential equation polynomial for the hyperbola coval `p(a) p(b) = -L`. -/
def hyperbolaSlopePoly (a b : ℂ) (L x y m : ℝ) : ℝ :=
  ((x - a.re) * m - (y - a.im)) * ((x - b.re) * m - (y - b.im)) + L * (1 + m ^ 2)

/-- Definitional expansion of `hyperbolaSlopePoly`. -/
theorem hyperbolaSlopePoly_def (a b : ℂ) (L x y m : ℝ) :
    hyperbolaSlopePoly a b L x y m =
      ((x - a.re) * m - (y - a.im)) * ((x - b.re) * m - (y - b.im)) + L * (1 + m ^ 2) := by
  rfl

/-- Bridge between `hyperbolaSlopePoly` and `pedalCoord_slope a * pedalCoord_slope b = -L`. -/
theorem pedalCoord_slope_mul_eq_neg_iff (a b : ℂ) (L x y m : ℝ) :
    pedalCoord_slope a x y m * pedalCoord_slope b x y m = -L ↔
      hyperbolaSlopePoly a b L x y m = 0 := by
  have hpos : 0 < 1 + m ^ 2 := by positivity
  rw [pedalCoord_slope_def, pedalCoord_slope_def, hyperbolaSlopePoly_def,
    div_mul_div_comm, ← sq, Real.sq_sqrt hpos.le, div_eq_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Derivative of `m ↦ hyperbolaSlopePoly a b L x y m`. -/
theorem hasDerivAt_hyperbolaSlopePoly (a b : ℂ) (L x y m : ℝ) :
    HasDerivAt (fun t ↦ hyperbolaSlopePoly a b L x y t)
      (2 * m * ((x - a.re) * (x - b.re) + L) -
        (x - a.re) * (y - b.im) - (x - b.re) * (y - a.im)) m := by
  have h := hasDerivAt_poly2_h ((x - a.re) * (x - b.re) + L)
    (-((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im)))
    ((y - a.im) * (y - b.im) + L) m
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  rw [hyperbolaSlopePoly_def]
  ring

/-- Eliminating `m` from `hyperbolaSlopePoly` and its `m`-derivative yields the singular
conic equation. -/
theorem hyperbola_singularSolution_elimination {a b : ℂ} {L x y m : ℝ}
    (hf : hyperbolaSlopePoly a b L x y m = 0)
    (hdf : deriv (fun t ↦ hyperbolaSlopePoly a b L x y t) m = 0) :
    4 * ((x - a.re) * (x - b.re) + L) * ((y - a.im) * (y - b.im) + L) =
      ((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im)) ^ 2 := by
  rw [(hasDerivAt_hyperbolaSlopePoly a b L x y m).deriv] at hdf
  rw [hyperbolaSlopePoly_def] at hf
  have hq := quadratic_common_root_elim_h ((x - a.re) * (x - b.re) + L)
    ((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im))
    ((y - a.im) * (y - b.im) + L) m (by linarith) (by linarith)
  linarith

/-- Expanded singular quadric polynomial for the hyperbola coval `p(a) p(b) = -L`. -/
def hyperbolaSingularQuadric (a b : ℂ) (L x y : ℝ) : ℝ :=
  ((a.im - b.im) ^ 2 - 4 * L) * x ^ 2 -
    2 * (a.im - b.im) * (a.re - b.re) * x * y +
    ((a.re - b.re) ^ 2 - 4 * L) * y ^ 2 +
    2 * (2 * (a.re + b.re) * L + (a.im - b.im) * (a.re * b.im - a.im * b.re)) * x +
    2 * (2 * (a.im + b.im) * L - (a.re - b.re) * (a.re * b.im - a.im * b.re)) * y -
    4 * L ^ 2 - 4 * (a.re * b.re + a.im * b.im) * L + (a.re * b.im - a.im * b.re) ^ 2

/-- Definitional expansion of `hyperbolaSingularQuadric`. -/
theorem hyperbolaSingularQuadric_def (a b : ℂ) (L x y : ℝ) :
    hyperbolaSingularQuadric a b L x y =
      ((a.im - b.im) ^ 2 - 4 * L) * x ^ 2 -
        2 * (a.im - b.im) * (a.re - b.re) * x * y +
        ((a.re - b.re) ^ 2 - 4 * L) * y ^ 2 +
        2 * (2 * (a.re + b.re) * L + (a.im - b.im) * (a.re * b.im - a.im * b.re)) * x +
        2 * (2 * (a.im + b.im) * L - (a.re - b.re) * (a.re * b.im - a.im * b.re)) * y -
        4 * L ^ 2 - 4 * (a.re * b.re + a.im * b.im) * L + (a.re * b.im - a.im * b.re) ^ 2 := by
  rfl

/-- Algebraic identity equating the discriminant elimination to `-hyperbolaSingularQuadric`. -/
theorem hyperbola_singularSolution_quadric (a b : ℂ) (L x y : ℝ) :
    4 * ((x - a.re) * (x - b.re) + L) * ((y - a.im) * (y - b.im) + L) -
        ((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im)) ^ 2 =
      -hyperbolaSingularQuadric a b L x y := by
  rw [hyperbolaSingularQuadric_def]
  ring

/-- Centered form of `hyperbolaSingularQuadric` about the midpoint `(a + b) / 2`. -/
theorem hyperbolaSingularQuadric_centered (a b : ℂ) (L x y : ℝ) :
    let u := x - (a.re + b.re) / 2
    let v := y - (a.im + b.im) / 2
    hyperbolaSingularQuadric a b L x y =
      ((a.im - b.im) * u - (a.re - b.re) * v) ^ 2 -
        4 * L * (u ^ 2 + v ^ 2) - L * (4 * L - ‖a - b‖ ^ 2) := by
  intro u v
  rw [hyperbolaSingularQuadric_def, complex_norm_sq_eq_h]
  simp only [Complex.sub_re, Complex.sub_im]
  dsimp only [u, v]
  ring

/-- Exact quadratic discriminant `Bq^2 - 4 * Aq * Cq = 16 * L * (‖a - b‖^2 - 4 * L)` of
`hyperbolaSingularQuadric`. -/
theorem hyperbola_singularSolution_discriminant (a b : ℂ) (L : ℝ) :
    let Aq := (a.im - b.im) ^ 2 - 4 * L
    let Bq := -2 * (a.im - b.im) * (a.re - b.re)
    let Cq := (a.re - b.re) ^ 2 - 4 * L
    Bq ^ 2 - 4 * Aq * Cq = 16 * L * (‖a - b‖ ^ 2 - 4 * L) := by
  intro Aq Bq Cq
  rw [complex_norm_sq_eq_h]
  simp only [Complex.sub_re, Complex.sub_im]
  dsimp only [Aq, Bq, Cq]
  ring

/-- For `0 < L` and `4 * L < ‖a - b‖^2`, the quadric `hyperbolaSingularQuadric` has strictly
positive discriminant (a hyperbola). -/
theorem hyperbola_discriminant_pos {a b : ℂ} {L : ℝ}
    (hL : 0 < L) (hLt : 4 * L < ‖a - b‖ ^ 2) :
    let Aq := (a.im - b.im) ^ 2 - 4 * L
    let Bq := -2 * (a.im - b.im) * (a.re - b.re)
    let Cq := (a.re - b.re) ^ 2 - 4 * L
    0 < Bq ^ 2 - 4 * Aq * Cq := by
  intro Aq Bq Cq
  rw [hyperbola_singularSolution_discriminant a b L]
  have h1 : 0 < 16 * L := by positivity
  have h2 : 0 < ‖a - b‖ ^ 2 - 4 * L := sub_pos.mpr hLt
  exact mul_pos h1 h2

/-- When `0 < L` and `‖a - b‖^2 ≤ 4 * L`, the discriminant `Bq^2 - 4 * Aq * Cq` is nonpositive
(degenerate conic: a double perpendicular bisector when `4 * L = ‖a - b‖^2`, and empty over `ℝ`
when `‖a - b‖^2 < 4 * L`). -/
theorem hyperbola_degenerate_of_le {a b : ℂ} {L : ℝ}
    (hL : 0 < L) (hLe : ‖a - b‖ ^ 2 ≤ 4 * L) :
    let Aq := (a.im - b.im) ^ 2 - 4 * L
    let Bq := -2 * (a.im - b.im) * (a.re - b.re)
    let Cq := (a.re - b.re) ^ 2 - 4 * L
    Bq ^ 2 - 4 * Aq * Cq ≤ 0 ∧
      (4 * L = ‖a - b‖ ^ 2 → ∀ x y : ℝ,
        hyperbolaSingularQuadric a b L x y =
          -((a.re - b.re) * (x - (a.re + b.re) / 2) +
              (a.im - b.im) * (y - (a.im + b.im) / 2)) ^ 2) ∧
      (‖a - b‖ ^ 2 < 4 * L → ∀ x y : ℝ, hyperbolaSingularQuadric a b L x y < 0) := by
  intro Aq Bq Cq
  refine ⟨?_, ?_, ?_⟩
  · rw [hyperbola_singularSolution_discriminant a b L]
    have h1 : 0 ≤ 16 * L := by positivity
    have h2 : ‖a - b‖ ^ 2 - 4 * L ≤ 0 := sub_nonpos.mpr hLe
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  · intro heq x y
    rw [hyperbolaSingularQuadric_centered]
    have hLval : L = ‖a - b‖ ^ 2 / 4 := by linarith
    have hnorm : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
      rw [complex_norm_sq_eq_h]
      simp only [Complex.sub_re, Complex.sub_im]
    rw [← heq, sub_self, mul_zero, sub_zero, show 4 * L = ‖a - b‖ ^ 2 from heq, hnorm]
    ring
  · intro hlt x y
    rw [hyperbolaSingularQuadric_centered]
    set u := x - (a.re + b.re) / 2
    set v := y - (a.im + b.im) / 2
    have hcs : ((a.im - b.im) * u - (a.re - b.re) * v) ^ 2 ≤
        ‖a - b‖ ^ 2 * (u ^ 2 + v ^ 2) := by
      rw [complex_norm_sq_eq_h]
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg ((a.re - b.re) * u + (a.im - b.im) * v)]
    have hbound : ‖a - b‖ ^ 2 * (u ^ 2 + v ^ 2) ≤ 4 * L * (u ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_right hlt.le (by positivity)
    have hrem : 0 < L * (4 * L - ‖a - b‖ ^ 2) := mul_pos hL (sub_pos.mpr hlt)
    linarith

/-- Universal lower bound `-(‖a - b‖^2 / 4) ≤ p(a) * p(b)` for all lines `(p, θ)` and
poles `a, b ∈ ℂ`. -/
theorem neg_quarter_dist_sq_le_pedalCoord_mul (p θ : ℝ) (a b : ℂ) :
    -(‖a - b‖ ^ 2 / 4) ≤ pedalCoord p θ a * pedalCoord p θ b := by
  have hdiff : pedalCoord p θ a - pedalCoord p θ b =
      Real.cos θ * (a.im - b.im) - Real.sin θ * (a.re - b.re) := by
    rw [pedalCoord_def, pedalCoord_def]
    ring
  have hcs : (pedalCoord p θ a - pedalCoord p θ b) ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [hdiff, complex_norm_sq_eq_h]
    simp only [Complex.sub_re, Complex.sub_im]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsq : (Real.cos θ * (a.im - b.im) - Real.sin θ * (a.re - b.re)) ^ 2 +
        (Real.sin θ * (a.im - b.im) + Real.cos θ * (a.re - b.re)) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) := by
      ring
    rw [htrig, one_mul] at hsq
    nlinarith [sq_nonneg (Real.sin θ * (a.im - b.im) + Real.cos θ * (a.re - b.re))]
  have hsum : 0 ≤ (pedalCoord p θ a + pedalCoord p θ b) ^ 2 := sq_nonneg _
  nlinarith

/-- When `‖a - b‖^2 < 4 * L`, no line `(p, θ)` can satisfy `p(a) * p(b) = -L`. -/
theorem pedalCoord_mul_ne_neg_of_lt {p θ : ℝ} {a b : ℂ} {L : ℝ}
    (hLt : ‖a - b‖ ^ 2 < 4 * L) :
    pedalCoord p θ a * pedalCoord p θ b ≠ -L := by
  have hge := neg_quarter_dist_sq_le_pedalCoord_mul p θ a b
  linarith

/-! ### Degenerate Coval `p(a) p(b) = 0` vs Segment `[a, b]` (§3.3) -/

/-- Eliminating `m` from `ellipseSlopePoly a b 0 x y m = 0` (equivalently
`hyperbolaSlopePoly a b 0 x y m = 0`) and its `m`-derivative yields the squared determinant
equation `((x - a.re)(y - b.im) - (x - b.re)(y - a.im))^2 = 0`, which is equivalent to
collinearity of `a, b, (⟨x, y⟩ : ℂ)`. -/
theorem pedalCoord_mul_eq_zero_singular_elimination {a b : ℂ} {x y m : ℝ}
    (hf : ellipseSlopePoly a b 0 x y m = 0)
    (hdf : deriv (fun t ↦ ellipseSlopePoly a b 0 x y t) m = 0) :
    ((x - a.re) * (y - b.im) - (x - b.re) * (y - a.im)) ^ 2 = 0 ∧
      Collinear ℝ ({a, b, (⟨x, y⟩ : ℂ)} : Set ℂ) := by
  have helim := ellipse_singularSolution_elimination hf hdf
  have hsq : ((x - a.re) * (y - b.im) - (x - b.re) * (y - a.im)) ^ 2 = 0 := by
    linear_combination -helim
  refine ⟨hsq, ?_⟩
  rw [collinear_complex_iff_tripleAreaDet_eq_zero, tripleAreaDet_def]
  have hdet : (b.re - a.re) * (y - a.im) - (x - a.re) * (b.im - a.im) =
      (x - a.re) * (y - b.im) - (x - b.re) * (y - a.im) := by
    ring
  rw [hdet]
  exact sq_eq_zero_iff.mp hsq

/-- For `a ≠ b`, the algebraic singular-solution locus `Collinear ℝ {a, b, z}` of `p(a) p(b) = 0`
strictly contains the closed line segment `[a, b]`. -/
theorem singularSolution_zero_strictly_larger_than_segment {a b : ℂ} (hab : a ≠ b) :
    ∃ z : ℂ, Collinear ℝ ({a, b, z} : Set ℂ) ∧ z ∉ segment ℝ a b := by
  refine ⟨(2 : ℝ) • b - a, ?_, ?_⟩
  · rw [collinear_complex_iff_tripleAreaDet_eq_zero, tripleAreaDet_def]
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  · intro hmem
    rw [segment_eq_image] at hmem
    obtain ⟨t, ht, hteq⟩ := hmem
    have hdiff : (1 - t) • a + t • b - ((2 : ℝ) • b - a) = (2 - t) • (a - b) := by
      rw [sub_smul, one_smul, smul_sub]
      module
    have hzero : (2 - t) • (a - b) = 0 := by
      dsimp only at hteq
      have hsub : (1 - t) • a + t • b - ((2 : ℝ) • b - a) = 0 := by rw [hteq, sub_self]
      rw [← hdiff, hsub]
    rcases smul_eq_zero.mp hzero with ht2 | hab0
    · linarith [ht.2]
    · exact hab (sub_eq_zero.mp hab0)

private lemma pedalCoord_lineMap (p θ : ℝ) (a b : ℂ) (t : ℝ) :
    pedalCoord p θ ((1 - t) • a + t • b) =
      (1 - t) * pedalCoord p θ a + t * pedalCoord p θ b := by
  rw [pedalCoord_def, pedalCoord_def, pedalCoord_def]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private lemma pedalCoord_perp_eq_of_eq (z a d : ℂ) (hd : d ≠ 0) (t : ℝ)
    (hre : a.re - z.re = t * d.re) (him : a.im - z.im = t * d.im) :
    let θ := Complex.arg d + Real.pi / 2
    let p := Real.sin θ * z.re - Real.cos θ * z.im
    pedalCoord p θ z = 0 ∧ pedalCoord p θ a = -t * ‖d‖ := by
  intro θ p
  refine ⟨?_, ?_⟩
  · rw [pedalCoord_def]
    dsimp only [p]
    ring
  · have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hcos : Real.cos θ = -(d.im / ‖d‖) := by
      dsimp only [θ]
      rw [Real.cos_add_pi_div_two, Complex.sin_arg]
    have hsin : Real.sin θ = d.re / ‖d‖ := by
      dsimp only [θ]
      rw [Real.sin_add_pi_div_two, Complex.cos_arg hd]
    have hd_sq : d.im ^ 2 + d.re ^ 2 = ‖d‖ ^ 2 := by
      rw [complex_norm_sq_eq_h]
      ring
    rw [pedalCoord_def]
    dsimp only [p]
    rw [hcos, hsin]
    calc
      d.re / ‖d‖ * z.re - -(d.im / ‖d‖) * z.im + -(d.im / ‖d‖) * a.im - d.re / ‖d‖ * a.re
          = (-d.im * (a.im - z.im) - d.re * (a.re - z.re)) / ‖d‖ := by
        field_simp [hnorm_pos.ne']
        ring
      _ = (-t * (d.im ^ 2 + d.re ^ 2)) / ‖d‖ := by rw [hre, him]; ring
      _ = (-t * ‖d‖ ^ 2) / ‖d‖ := by rw [hd_sq]
      _ = -t * ‖d‖ := by field_simp [hnorm_pos.ne']

/-- Geometric characterization of the closed line segment `[a, b]` via the coval inequality
`p(a) p(b) ≤ 0`: a point `z ∈ ℂ` lies in `segment ℝ a b` if and only if every line through `z`
separates `a` and `b` in the sense `p(a) p(b) ≤ 0`. -/
theorem mem_segment_iff_forall_pedalCoord_mul_nonpos (a b z : ℂ) :
    z ∈ segment ℝ a b ↔
      ∀ p θ : ℝ, pedalCoord p θ z = 0 → pedalCoord p θ a * pedalCoord p θ b ≤ 0 := by
  constructor
  · intro hz p θ hz0
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [pedalCoord_lineMap] at hz0
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hb0 : pedalCoord p θ b = 0 := by linarith
      rw [hb0, mul_zero]
    · have h1mt : 0 < 1 - t := sub_pos.mpr ht1
      have hpa : pedalCoord p θ a = -(t / (1 - t)) * pedalCoord p θ b := by
        field_simp [h1mt.ne']
        linarith
      rw [hpa]
      have hfrac : 0 ≤ t / (1 - t) := div_nonneg ht.1 h1mt.le
      nlinarith [sq_nonneg (pedalCoord p θ b)]
  · intro hsep
    by_cases hab : a = b
    · subst hab
      by_cases hza : z = a
      · rw [hza]
        exact left_mem_segment ℝ a a
      · exfalso
        let d : ℂ := z - a
        have hd : d ≠ 0 := sub_ne_zero.mpr hza
        have hperp := pedalCoord_perp_eq_of_eq z a d hd (-1)
          (by simp only [d, Complex.sub_re]; ring) (by simp only [d, Complex.sub_im]; ring)
        have hle := hsep _ _ hperp.1
        rw [hperp.2] at hle
        have hpos : 0 < ‖d‖ * ‖d‖ := mul_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr hd)
        linarith
    · let d : ℂ := b - a
      have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      let θ₀ : ℝ := Complex.arg d
      let p₀ : ℝ := Real.sin θ₀ * z.re - Real.cos θ₀ * z.im
      have hz0 : pedalCoord p₀ θ₀ z = 0 := by
        rw [pedalCoord_def]
        dsimp only [p₀]
        ring
      have hpab_eq : pedalCoord p₀ θ₀ a = pedalCoord p₀ θ₀ b := by
        rw [pedalCoord_def, pedalCoord_def]
        have hsub : Real.cos θ₀ * (a.im - b.im) - Real.sin θ₀ * (a.re - b.re) = 0 := by
          dsimp only [θ₀]
          rw [Complex.cos_arg hd, Complex.sin_arg,
            show a.re - b.re = -d.re from by simp [d],
            show a.im - b.im = -d.im from by simp [d]]
          ring
        linarith
      have hpa0 : pedalCoord p₀ θ₀ a = 0 := by
        have hle := hsep p₀ θ₀ hz0
        rw [← hpab_eq] at hle
        nlinarith [sq_nonneg (pedalCoord p₀ θ₀ a)]
      have harea : tripleAreaDet a b z = 0 := by
        rw [tripleAreaDet_def]
        have hcalc : (b.re - a.re) * (z.im - a.im) - (z.re - a.re) * (b.im - a.im) =
            -(‖d‖ * pedalCoord p₀ θ₀ a) := by
          rw [pedalCoord_def]
          dsimp only [p₀, θ₀]
          rw [Complex.cos_arg hd, Complex.sin_arg]
          have hdre : d.re = b.re - a.re := rfl
          have hdim : d.im = b.im - a.im := rfl
          field_simp [hnorm_pos.ne']
          rw [hdre, hdim]
          ring
        rw [hcalc, hpa0, mul_zero, neg_zero]
      let t : ℝ := ((b.re - a.re) * (z.re - a.re) + (b.im - a.im) * (z.im - a.im)) / ‖d‖ ^ 2
      have hd_sq : ‖d‖ ^ 2 = (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 := by
        rw [complex_norm_sq_eq_h]
        rfl
      have hzeq : (1 - t) • a + t • b = z := by
        rw [tripleAreaDet_def] at harea
        have hd_ne : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := by
          rw [← hd_sq]
          exact pow_ne_zero 2 hnorm_pos.ne'
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          dsimp only [t]
          rw [hd_sq]
          field_simp [hd_ne]
          linear_combination (b.im - a.im) * harea
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          dsimp only [t]
          rw [hd_sq]
          field_simp [hd_ne]
          linear_combination -(b.re - a.re) * harea
      have hza_re : a.re - z.re = -t * d.re := by
        have := congrArg Complex.re hzeq
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at this
        simp only [d, Complex.sub_re]
        linarith
      have hza_im : a.im - z.im = -t * d.im := by
        have := congrArg Complex.im hzeq
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at this
        simp only [d, Complex.sub_im]
        linarith
      have hzb_re : b.re - z.re = (1 - t) * d.re := by
        have := congrArg Complex.re hzeq
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at this
        simp only [d, Complex.sub_re]
        linarith
      have hzb_im : b.im - z.im = (1 - t) * d.im := by
        have := congrArg Complex.im hzeq
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at this
        simp only [d, Complex.sub_im]
        linarith
      have ha1 := pedalCoord_perp_eq_of_eq z a d hd (-t) hza_re hza_im
      have hb1 := pedalCoord_perp_eq_of_eq z b d hd (1 - t) hzb_re hzb_im
      have hsep1 := hsep _ _ ha1.1
      rw [ha1.2, hb1.2] at hsep1
      have hprod_nonneg : 0 ≤ t * (1 - t) := by
        have hrew : (-(-t) * ‖d‖) * (-(1 - t) * ‖d‖) = -(t * (1 - t)) * ‖d‖ ^ 2 := by ring
        rw [hrew] at hsep1
        nlinarith [pow_pos hnorm_pos 2]
      have ht01 : 0 ≤ t ∧ t ≤ 1 := by
        by_contra hnot
        rcases lt_or_ge t 0 with hlt0 | hge0
        · have : 0 < 1 - t := by linarith
          nlinarith
        · have hgt1 : 1 < t := by
            by_contra hle1
            exact hnot ⟨hge0, not_lt.mp hle1⟩
          nlinarith
      rw [segment_eq_image]
      exact ⟨t, ht01, hzeq⟩

end Papers.arxiv_2410_03744
