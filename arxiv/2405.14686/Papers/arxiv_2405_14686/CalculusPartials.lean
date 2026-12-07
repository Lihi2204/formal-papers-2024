module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Harary, "Efficient algorithms for the
   sensitivities of the Pearson correlation coefficient and its statistical significance to
   online data", arXiv:2405.14686 (v3), https://arxiv.org/abs/2405.14686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14686.SampleDomain
public import TauCeti.Analysis.Calculus.DerivativeTest

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness, Partial Derivatives, BLUE Critical Lines, and Hessian of Updated PCC

Establishes the differential calculus of the one-point updated Pearson correlation coefficient
`rNext x y : ℝ × ℝ → ℝ` over `ℝ × ℝ`:

1. **Smoothness and partial derivatives**: `contDiff_rNext` (`C^\infty` on `ℝ × ℝ` whenever
   `0 < sampleVariance x` and `0 < sampleVariance y`), together with exact closed-form formulas
   for all five first and second partial derivatives `rNextPartialX`, `rNextPartialY`,
   `rNextPartialXX`, `rNextPartialYY`, and `rNextPartialXY`.
2. **Vanishing gradient on BLUE lines (`prop:grad0`)**: `deriv_rNext_fst_eq_zero_iff`,
   `deriv_rNext_snd_eq_zero_iff`, `mem_blueLineX_iff_deriv_eq_zero`, and
   `mem_blueLineY_iff_deriv_eq_zero`.
3. **Hessian at the sample mean**: closed-form Hessian entries and determinant
   `(r(D)^2 - 1) / (n^2 s_{x,n-1}^2 s_{y,n-1}^2)` at `(\bar{x}_{n-1}, \bar{y}_{n-1})`, and strict
   negativity of the determinant when `|r(D)| < 1`.

## Main declarations

* `Papers.«arxiv-2405.14686».contDiff_rNext`: `rNext x y` is `C^\infty` on `ℝ × ℝ`.
* `Papers.«arxiv-2405.14686».rNextPartialX`, `rNextPartialY`, `rNextPartialXX`,
  `rNextPartialYY`, `rNextPartialXY`: closed-form first and second partial derivatives.
* `Papers.«arxiv-2405.14686».deriv_rNext_fst_eq_zero_iff`,
  `Papers.«arxiv-2405.14686».deriv_rNext_snd_eq_zero_iff`: `\label{prop:grad0}`.
* `Papers.«arxiv-2405.14686».hessianDet_rNext_at_mean`,
  `Papers.«arxiv-2405.14686».hessianDet_rNext_at_mean_neg`: Hessian determinant at the sample mean.

## Source correspondence

From `main.tex` (`arXiv:2405.14686v3`):

* Eq. (19) (`main.tex` lines 419–423, `\label{sec:res}`): `hasDerivAt_rNext_fst`,
  `hasDerivAt_rNext_snd`, `hasDerivAt_deriv_rNext_fst`, `hasDerivAt_deriv_rNext_snd`,
  `hasDerivAt_mixed_rNext`.
* `\label{prop:grad0}`: `mem_blueLineX_iff_deriv_eq_zero`, `mem_blueLineY_iff_deriv_eq_zero`.
* Eq. (22) (`main.tex` line 472, `\label{prop:boundary}` proof): `hessianDet_rNext_at_mean`,
  `hessianDet_rNext_at_mean_neg`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti Set Topology

namespace Papers.arxiv_2405_14686

section PartialDefs

variable {ι : Type*} [Fintype ι]

/-- First partial derivative `∂r_n / ∂x_n` of `rNext x y` at `q = (x_n, y_n)`. -/
def rNextPartialX (x y : ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ) + 1
  let sx := sampleStdDev x
  let sy := sampleStdDev y
  let r := empiricalCorrelation x y
  let dx := q.1 - sampleMean x
  let dy := q.2 - sampleMean y
  n * sx * (sx * dy - r * sy * dx) /
    ((n * sx ^ 2 + dx ^ 2) ^ ((3 : ℝ) / 2) * (n * sy ^ 2 + dy ^ 2) ^ ((1 : ℝ) / 2))

/-- First partial derivative `∂r_n / ∂y_n` of `rNext x y` at `q = (x_n, y_n)`. -/
def rNextPartialY (x y : ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ) + 1
  let sx := sampleStdDev x
  let sy := sampleStdDev y
  let r := empiricalCorrelation x y
  let dx := q.1 - sampleMean x
  let dy := q.2 - sampleMean y
  n * sy * (sy * dx - r * sx * dy) /
    ((n * sx ^ 2 + dx ^ 2) ^ ((1 : ℝ) / 2) * (n * sy ^ 2 + dy ^ 2) ^ ((3 : ℝ) / 2))

/-- Second partial derivative `∂²r_n / ∂x_n²` of `rNext x y` at `q = (x_n, y_n)`. -/
def rNextPartialXX (x y : ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ) + 1
  let sx := sampleStdDev x
  let sy := sampleStdDev y
  let r := empiricalCorrelation x y
  let dx := q.1 - sampleMean x
  let dy := q.2 - sampleMean y
  n * sx * (2 * r * sy * dx ^ 2 - n * r * sx ^ 2 * sy - 3 * sx * dx * dy) /
    ((n * sx ^ 2 + dx ^ 2) ^ ((5 : ℝ) / 2) * (n * sy ^ 2 + dy ^ 2) ^ ((1 : ℝ) / 2))

/-- Second partial derivative `∂²r_n / ∂y_n²` of `rNext x y` at `q = (x_n, y_n)`. -/
def rNextPartialYY (x y : ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ) + 1
  let sx := sampleStdDev x
  let sy := sampleStdDev y
  let r := empiricalCorrelation x y
  let dx := q.1 - sampleMean x
  let dy := q.2 - sampleMean y
  n * sy * (2 * r * sx * dy ^ 2 - n * r * sx * sy ^ 2 - 3 * sy * dx * dy) /
    ((n * sx ^ 2 + dx ^ 2) ^ ((1 : ℝ) / 2) * (n * sy ^ 2 + dy ^ 2) ^ ((5 : ℝ) / 2))

/-- Mixed second partial derivative `∂²r_n / (∂x_n ∂y_n)` of `rNext x y` at `q = (x_n, y_n)`. -/
def rNextPartialXY (x y : ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ) + 1
  let sx := sampleStdDev x
  let sy := sampleStdDev y
  let r := empiricalCorrelation x y
  let dx := q.1 - sampleMean x
  let dy := q.2 - sampleMean y
  n * sx * sy * (n * sx * sy + r * dx * dy) /
    ((n * sx ^ 2 + dx ^ 2) ^ ((3 : ℝ) / 2) * (n * sy ^ 2 + dy ^ 2) ^ ((3 : ℝ) / 2))

lemma rNextPartialX_def (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNextPartialX x y q =
      ((Fintype.card ι : ℝ) + 1) * sampleStdDev x *
        (sampleStdDev x * (q.2 - sampleMean y) -
          empiricalCorrelation x y * sampleStdDev y * (q.1 - sampleMean x)) /
        ((((Fintype.card ι : ℝ) + 1) * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2) ^
            ((3 : ℝ) / 2) *
          (((Fintype.card ι : ℝ) + 1) * sampleStdDev y ^ 2 + (q.2 - sampleMean y) ^ 2) ^
            ((1 : ℝ) / 2)) := by
  rfl

lemma rNextPartialY_def (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNextPartialY x y q =
      ((Fintype.card ι : ℝ) + 1) * sampleStdDev y *
        (sampleStdDev y * (q.1 - sampleMean x) -
          empiricalCorrelation x y * sampleStdDev x * (q.2 - sampleMean y)) /
        ((((Fintype.card ι : ℝ) + 1) * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2) ^
            ((1 : ℝ) / 2) *
          (((Fintype.card ι : ℝ) + 1) * sampleStdDev y ^ 2 + (q.2 - sampleMean y) ^ 2) ^
            ((3 : ℝ) / 2)) := by
  rfl

lemma rNextPartialXX_def (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNextPartialXX x y q =
      ((Fintype.card ι : ℝ) + 1) * sampleStdDev x *
        (2 * empiricalCorrelation x y * sampleStdDev y * (q.1 - sampleMean x) ^ 2 -
          ((Fintype.card ι : ℝ) + 1) * empiricalCorrelation x y *
            sampleStdDev x ^ 2 * sampleStdDev y -
          3 * sampleStdDev x * (q.1 - sampleMean x) * (q.2 - sampleMean y)) /
        ((((Fintype.card ι : ℝ) + 1) * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2) ^
            ((5 : ℝ) / 2) *
          (((Fintype.card ι : ℝ) + 1) * sampleStdDev y ^ 2 + (q.2 - sampleMean y) ^ 2) ^
            ((1 : ℝ) / 2)) := by
  rfl

lemma rNextPartialYY_def (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNextPartialYY x y q =
      ((Fintype.card ι : ℝ) + 1) * sampleStdDev y *
        (2 * empiricalCorrelation x y * sampleStdDev x * (q.2 - sampleMean y) ^ 2 -
          ((Fintype.card ι : ℝ) + 1) * empiricalCorrelation x y *
            sampleStdDev x * sampleStdDev y ^ 2 -
          3 * sampleStdDev y * (q.1 - sampleMean x) * (q.2 - sampleMean y)) /
        ((((Fintype.card ι : ℝ) + 1) * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2) ^
            ((1 : ℝ) / 2) *
          (((Fintype.card ι : ℝ) + 1) * sampleStdDev y ^ 2 + (q.2 - sampleMean y) ^ 2) ^
            ((5 : ℝ) / 2)) := by
  rfl

lemma rNextPartialXY_def (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNextPartialXY x y q =
      ((Fintype.card ι : ℝ) + 1) * sampleStdDev x * sampleStdDev y *
        (((Fintype.card ι : ℝ) + 1) * sampleStdDev x * sampleStdDev y +
          empiricalCorrelation x y * (q.1 - sampleMean x) * (q.2 - sampleMean y)) /
        ((((Fintype.card ι : ℝ) + 1) * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2) ^
            ((3 : ℝ) / 2) *
          (((Fintype.card ι : ℝ) + 1) * sampleStdDev y ^ 2 + (q.2 - sampleMean y) ^ 2) ^
            ((3 : ℝ) / 2)) := by
  rfl

lemma rNextPartialYY_eq_swap (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNextPartialYY x y q = rNextPartialXX y x (q.2, q.1) := by
  rw [rNextPartialYY_def, rNextPartialXX_def, empiricalCorrelation_comm y x]
  dsimp only
  ring

end PartialDefs

/-! ### 1. Smoothness and All Five Partial Derivatives of `rNext` -/

section SmoothnessAndPartials

variable {ι : Type*} [Fintype ι]

private lemma rpow_one_half_eq_sqrt (a : ℝ) :
    a ^ ((1 : ℝ) / 2) = Real.sqrt a :=
  (Real.sqrt_eq_rpow a).symm

private lemma rpow_three_halves_eq {a : ℝ} (ha : 0 < a) :
    a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [h1, Real.rpow_add ha, Real.rpow_one, rpow_one_half_eq_sqrt a]

private lemma rpow_five_halves_eq {a : ℝ} (ha : 0 < a) :
    a ^ ((5 : ℝ) / 2) = a ^ 2 * Real.sqrt a := by
  have h1 : (5 : ℝ) / 2 = 2 + 1 / 2 := by norm_num
  rw [h1, Real.rpow_add ha, Real.rpow_two, rpow_one_half_eq_sqrt a]

private lemma stdDev_pos_pair {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) : 0 < sampleStdDev x ∧ 0 < sampleStdDev y :=
  ⟨(sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx,
    (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy⟩

/-- When `0 < sampleVariance x` and `0 < sampleVariance y`, `rNext x y` is `C^\infty` on `ℝ × ℝ`. -/
theorem contDiff_rNext {x y : ι → ℝ} (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    ContDiff ℝ (⊤ : ℕ∞) (rNext x y) := by
  have hfn : rNext x y = fun q : ℝ × ℝ ↦
      (((Fintype.card ι : ℝ) + 1) * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y +
          (q.1 - sampleMean x) * (q.2 - sampleMean y)) /
        Real.sqrt ((((Fintype.card ι : ℝ) + 1) * sampleVariance x + (q.1 - sampleMean x) ^ 2) *
          (((Fintype.card ι : ℝ) + 1) * sampleVariance y + (q.2 - sampleMean y) ^ 2)) := by
    ext q
    exact rNext_eq_welford_formula hx hy q
  rw [hfn]
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  have hden_pos : ∀ q : ℝ × ℝ,
      (((Fintype.card ι : ℝ) + 1) * sampleVariance x + (q.1 - sampleMean x) ^ 2) *
        (((Fintype.card ι : ℝ) + 1) * sampleVariance y + (q.2 - sampleMean y) ^ 2) ≠ 0 := by
    intro q
    positivity
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦
      ((Fintype.card ι : ℝ) + 1) * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y +
        (q.1 - sampleMean x) * (q.2 - sampleMean y)) := by
    fun_prop
  have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦
      Real.sqrt ((((Fintype.card ι : ℝ) + 1) * sampleVariance x + (q.1 - sampleMean x) ^ 2) *
        (((Fintype.card ι : ℝ) + 1) * sampleVariance y + (q.2 - sampleMean y) ^ 2))) :=
    ContDiff.sqrt (by fun_prop) hden_pos
  exact hnum.div hrad fun q ↦ Real.sqrt_ne_zero'.mpr (by positivity)

/-- `rNext x y` is continuous on `ℝ × ℝ` whenever `0 < sampleVariance x` and
`0 < sampleVariance y`. -/
theorem continuous_rNext {x y : ι → ℝ} (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    Continuous (rNext x y) :=
  (contDiff_rNext hx hy).continuous

/-- `rNext x y` is `C^2` at every point of `ℝ × ℝ`. -/
theorem contDiffAt_two_rNext {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    ContDiffAt ℝ 2 (rNext x y) q :=
  ((contDiff_rNext hx hy).of_le (by simp)).contDiffAt

/-- Helper derivative for `(c + a * t) / √(A₀ + t ^ 2)` used in the first partial derivatives
of `rNext`. -/
private lemma hasDerivAt_lin_div_sqrt_quad {A₀ c a t : ℝ} (hA₀ : 0 < A₀) :
    HasDerivAt (fun u : ℝ ↦ (c + a * u) / Real.sqrt (A₀ + u ^ 2))
      ((a * A₀ - c * t) / ((A₀ + t ^ 2) * Real.sqrt (A₀ + t ^ 2))) t := by
  have hrad_pos : 0 < A₀ + t ^ 2 := by positivity
  have hnum : HasDerivAt (fun u : ℝ ↦ c + a * u) a t :=
    (((hasDerivAt_id t).const_mul a).const_add c).congr_deriv (mul_one a)
  have hquad : HasDerivAt (fun u : ℝ ↦ A₀ + u ^ 2) (2 * t) t :=
    ((hasDerivAt_pow 2 t).const_add A₀).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (A₀ + u ^ 2))
      (2 * t / (2 * Real.sqrt (A₀ + t ^ 2))) t :=
    hquad.sqrt hrad_pos.ne'
  have hdiv := hnum.div hsqrt (Real.sqrt_ne_zero'.mpr hrad_pos)
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (A₀ + t ^ 2) ^ 2 = A₀ + t ^ 2 := Real.sq_sqrt hrad_pos.le
  have hsr_ne : Real.sqrt (A₀ + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hrad_pos
  field_simp [hsr_ne, hrad_pos.ne']
  rw [hsq]
  ring

/-- Symmetry identity `rNext x y (a, b) = rNext y x (b, a)`. -/
lemma rNext_swap (x y : ι → ℝ) (q : ℝ × ℝ) :
    rNext x y q = rNext y x (q.2, q.1) := by
  rw [rNext_def, rNext_def, empiricalCorrelation_comm]

/-- First partial derivative `∂r_n / ∂x_n` at `q`. -/
theorem hasDerivAt_rNext_fst {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    HasDerivAt (fun t ↦ rNext x y (t, q.2)) (rNextPartialX x y q) q.1 := by
  obtain ⟨hsx_pos, hsy_pos⟩ := stdDev_pos_pair hx hy
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  set dy := q.2 - sampleMean y
  have hn_pos : 0 < n := by positivity
  have hA₀ : 0 < n * sampleStdDev x ^ 2 := by positivity
  have hB : 0 < n * sampleStdDev y ^ 2 + dy ^ 2 := by positivity
  have hshift : HasDerivAt (fun t : ℝ ↦ t - sampleMean x) 1 q.1 :=
    (hasDerivAt_id q.1).sub_const (sampleMean x)
  have hbase := (hasDerivAt_lin_div_sqrt_quad
    (c := n * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y)
    (a := dy) (t := q.1 - sampleMean x) hA₀).comp q.1 hshift
  have hmul := hbase.div_const (Real.sqrt (n * sampleStdDev y ^ 2 + dy ^ 2))
  dsimp only [Function.comp_def] at hmul
  have hfun : (fun t : ℝ ↦
      ((n * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y +
          dy * (t - sampleMean x)) /
        Real.sqrt (n * sampleStdDev x ^ 2 + (t - sampleMean x) ^ 2)) /
        Real.sqrt (n * sampleStdDev y ^ 2 + dy ^ 2)) =
      fun t : ℝ ↦ rNext x y (t, q.2) := by
    ext t
    rw [rNext_eq_welford_formula hx hy (t, q.2)]
    dsimp only
    have hnnA : 0 ≤ n * sampleStdDev x ^ 2 + (t - sampleMean x) ^ 2 := by positivity
    rw [← sampleStdDev_sq x, ← sampleStdDev_sq y, Real.sqrt_mul hnnA, div_div,
      mul_comm dy (t - sampleMean x)]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  rw [rNextPartialX_def]
  have hA_pos : 0 < n * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2 := by positivity
  rw [rpow_three_halves_eq hA_pos, rpow_one_half_eq_sqrt _]
  dsimp only [n, dy]
  have hsA : Real.sqrt (n * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hA_pos
  have hsB : Real.sqrt (n * sampleStdDev y ^ 2 + dy ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hB
  field_simp [hsA, hsB, hA_pos.ne']

/-- First partial derivative `∂r_n / ∂y_n` at `q`. -/
theorem hasDerivAt_rNext_snd {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    HasDerivAt (fun t ↦ rNext x y (q.1, t)) (rNextPartialY x y q) q.2 := by
  have h := hasDerivAt_rNext_fst hy hx (q.2, q.1)
  have heq : (fun t ↦ rNext y x (t, q.1)) = fun t ↦ rNext x y (q.1, t) := by
    ext t; exact (rNext_swap x y (q.1, t)).symm
  rw [heq] at h
  refine h.congr_deriv ?_
  rw [rNextPartialX_def, rNextPartialY_def, empiricalCorrelation_comm y x]
  dsimp only
  ring

/-- Closed-form `deriv` identity for `∂r_n / ∂x_n` at `q`. -/
theorem deriv_rNext_fst_eq {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    deriv (fun t ↦ rNext x y (t, q.2)) q.1 = rNextPartialX x y q :=
  (hasDerivAt_rNext_fst hx hy q).deriv

/-- Closed-form `deriv` identity for `∂r_n / ∂y_n` at `q`. -/
theorem deriv_rNext_snd_eq {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    deriv (fun t ↦ rNext x y (q.1, t)) q.2 = rNextPartialY x y q :=
  (hasDerivAt_rNext_snd hx hy q).deriv

/-- Helper derivative for `(c - b * t) / ((A₀ + t^2) * √(A₀ + t^2))` for the second partial
derivatives `∂²r_n / ∂x_n²` and `∂²r_n / ∂y_n²`. -/
private lemma hasDerivAt_lin_div_pow_three_halves {A₀ c b t : ℝ} (hA₀ : 0 < A₀) :
    HasDerivAt (fun u : ℝ ↦ (c - b * u) / ((A₀ + u ^ 2) * Real.sqrt (A₀ + u ^ 2)))
      ((2 * b * t ^ 2 - b * A₀ - 3 * c * t) / ((A₀ + t ^ 2) ^ 2 * Real.sqrt (A₀ + t ^ 2))) t := by
  have hrad_pos : 0 < A₀ + t ^ 2 := by positivity
  have hsq : Real.sqrt (A₀ + t ^ 2) ^ 2 = A₀ + t ^ 2 := Real.sq_sqrt hrad_pos.le
  have hsr_ne : Real.sqrt (A₀ + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hrad_pos
  have hnum : HasDerivAt (fun u : ℝ ↦ c - b * u) (-b) t :=
    (((hasDerivAt_id t).const_mul b).const_sub c).congr_deriv (by ring)
  have hquad : HasDerivAt (fun u : ℝ ↦ A₀ + u ^ 2) (2 * t) t :=
    ((hasDerivAt_pow 2 t).const_add A₀).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (A₀ + u ^ 2))
      (2 * t / (2 * Real.sqrt (A₀ + t ^ 2))) t :=
    hquad.sqrt hrad_pos.ne'
  have hden : HasDerivAt (fun u : ℝ ↦ (A₀ + u ^ 2) * Real.sqrt (A₀ + u ^ 2))
      (2 * t * Real.sqrt (A₀ + t ^ 2) +
        (A₀ + t ^ 2) * (2 * t / (2 * Real.sqrt (A₀ + t ^ 2)))) t :=
    hquad.mul hsqrt
  have hden_simp : 2 * t * Real.sqrt (A₀ + t ^ 2) +
      (A₀ + t ^ 2) * (2 * t / (2 * Real.sqrt (A₀ + t ^ 2))) =
      3 * t * Real.sqrt (A₀ + t ^ 2) := by
    field_simp [hsr_ne]
    rw [hsq]
    ring
  have hden' : HasDerivAt (fun u : ℝ ↦ (A₀ + u ^ 2) * Real.sqrt (A₀ + u ^ 2))
      (3 * t * Real.sqrt (A₀ + t ^ 2)) t :=
    hden.congr_deriv hden_simp
  have hdiv := hnum.div hden' (mul_ne_zero hrad_pos.ne' hsr_ne)
  refine hdiv.congr_deriv ?_
  field_simp [hsr_ne, hrad_pos.ne']
  ring

/-- Second partial derivative `∂²r_n / ∂x_n²` at `q`. -/
theorem hasDerivAt_deriv_rNext_fst {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    HasDerivAt (fun t ↦ deriv (fun u ↦ rNext x y (u, q.2)) t)
      (rNextPartialXX x y q) q.1 := by
  obtain ⟨hsx_pos, hsy_pos⟩ := stdDev_pos_pair hx hy
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  set dy := q.2 - sampleMean y
  have hn_pos : 0 < n := by positivity
  have hA₀ : 0 < n * sampleStdDev x ^ 2 := by positivity
  have hB : 0 < n * sampleStdDev y ^ 2 + dy ^ 2 := by positivity
  have hshift : HasDerivAt (fun t : ℝ ↦ t - sampleMean x) 1 q.1 :=
    (hasDerivAt_id q.1).sub_const (sampleMean x)
  have hbase := (hasDerivAt_lin_div_pow_three_halves (A₀ := n * sampleStdDev x ^ 2)
    (c := sampleStdDev x * dy) (b := empiricalCorrelation x y * sampleStdDev y)
    (t := q.1 - sampleMean x) hA₀).comp q.1 hshift
  have hscale := (hbase.const_mul (n * sampleStdDev x)).div_const
    (Real.sqrt (n * sampleStdDev y ^ 2 + dy ^ 2))
  dsimp only [Function.comp_def] at hscale
  have hfun : (fun t : ℝ ↦ n * sampleStdDev x *
        ((sampleStdDev x * dy - empiricalCorrelation x y * sampleStdDev y * (t - sampleMean x)) /
          ((n * sampleStdDev x ^ 2 + (t - sampleMean x) ^ 2) *
            Real.sqrt (n * sampleStdDev x ^ 2 + (t - sampleMean x) ^ 2))) /
        Real.sqrt (n * sampleStdDev y ^ 2 + dy ^ 2)) =
      fun t : ℝ ↦ deriv (fun u ↦ rNext x y (u, q.2)) t := by
    ext t
    rw [deriv_rNext_fst_eq hx hy (t, q.2), rNextPartialX_def]
    have hAt : 0 < n * sampleStdDev x ^ 2 + (t - sampleMean x) ^ 2 := by positivity
    rw [rpow_three_halves_eq hAt, rpow_one_half_eq_sqrt _]
    have hsAt : Real.sqrt (n * sampleStdDev x ^ 2 + (t - sampleMean x) ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hAt
    have hsB : Real.sqrt (n * sampleStdDev y ^ 2 + dy ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hB
    dsimp only [n, dy] at hsAt hsB hAt ⊢
    field_simp [hsAt, hsB, hAt.ne']
  rw [hfun] at hscale
  refine hscale.congr_deriv ?_
  rw [rNextPartialXX_def]
  have hA_pos : 0 < n * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2 := by positivity
  rw [rpow_five_halves_eq hA_pos, rpow_one_half_eq_sqrt _]
  dsimp only [n, dy]
  have hsA : Real.sqrt (n * sampleStdDev x ^ 2 + (q.1 - sampleMean x) ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hA_pos
  have hsB : Real.sqrt (n * sampleStdDev y ^ 2 + dy ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hB
  field_simp [hsA, hsB, hA_pos.ne']

/-- Second partial derivative `∂²r_n / ∂y_n²` at `q`. -/
theorem hasDerivAt_deriv_rNext_snd {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    HasDerivAt (fun t ↦ deriv (fun u ↦ rNext x y (q.1, u)) t)
      (rNextPartialYY x y q) q.2 := by
  have h := hasDerivAt_deriv_rNext_fst hy hx (q.2, q.1)
  have heq : (fun t ↦ deriv (fun u ↦ rNext y x (u, q.1)) t) =
      fun t ↦ deriv (fun u ↦ rNext x y (q.1, u)) t := by
    ext t
    congr 1
    ext u
    exact (rNext_swap x y (q.1, u)).symm
  rw [heq] at h
  refine h.congr_deriv ?_
  rw [rNextPartialYY_eq_swap]

/-- Mixed second partial derivative `∂/∂y_n (∂r_n / ∂x_n)` at `q`. -/
theorem hasDerivAt_mixed_rNext {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    HasDerivAt (fun t ↦ deriv (fun u ↦ rNext x y (u, t)) q.1)
      (rNextPartialXY x y q) q.2 := by
  obtain ⟨hsx_pos, hsy_pos⟩ := stdDev_pos_pair hx hy
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  set dx := q.1 - sampleMean x
  have hn_pos : 0 < n := by positivity
  have hA : 0 < n * sampleStdDev x ^ 2 + dx ^ 2 := by positivity
  have hB₀ : 0 < n * sampleStdDev y ^ 2 := by positivity
  have hshift : HasDerivAt (fun t : ℝ ↦ t - sampleMean y) 1 q.2 :=
    (hasDerivAt_id q.2).sub_const (sampleMean y)
  have hbase := (hasDerivAt_lin_div_sqrt_quad (A₀ := n * sampleStdDev y ^ 2)
    (c := -(empiricalCorrelation x y * sampleStdDev y * dx))
    (a := sampleStdDev x) (t := q.2 - sampleMean y) hB₀).comp q.2 hshift
  have hscale := hbase.const_mul
    (n * sampleStdDev x / ((n * sampleStdDev x ^ 2 + dx ^ 2) *
      Real.sqrt (n * sampleStdDev x ^ 2 + dx ^ 2)))
  dsimp only [Function.comp_def] at hscale
  have hfun : (fun t : ℝ ↦ n * sampleStdDev x /
        ((n * sampleStdDev x ^ 2 + dx ^ 2) * Real.sqrt (n * sampleStdDev x ^ 2 + dx ^ 2)) *
        ((-(empiricalCorrelation x y * sampleStdDev y * dx) +
            sampleStdDev x * (t - sampleMean y)) /
          Real.sqrt (n * sampleStdDev y ^ 2 + (t - sampleMean y) ^ 2))) =
      fun t ↦ deriv (fun u ↦ rNext x y (u, t)) q.1 := by
    ext t
    rw [deriv_rNext_fst_eq hx hy (q.1, t), rNextPartialX_def]
    have hBt : 0 < n * sampleStdDev y ^ 2 + (t - sampleMean y) ^ 2 := by positivity
    rw [rpow_three_halves_eq hA, rpow_one_half_eq_sqrt _]
    have hsA : Real.sqrt (n * sampleStdDev x ^ 2 + dx ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hA
    have hsBt : Real.sqrt (n * sampleStdDev y ^ 2 + (t - sampleMean y) ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hBt
    dsimp only [n, dx] at hsA hsBt hA hBt ⊢
    field_simp [hsA, hsBt, hA.ne', hBt.ne']
    ring
  rw [hfun] at hscale
  refine hscale.congr_deriv ?_
  rw [rNextPartialXY_def]
  have hB : 0 < n * sampleStdDev y ^ 2 + (q.2 - sampleMean y) ^ 2 := by positivity
  rw [rpow_three_halves_eq hA, rpow_three_halves_eq hB]
  dsimp only [n, dx]
  have hsA : Real.sqrt (n * sampleStdDev x ^ 2 + dx ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hA
  have hsB : Real.sqrt (n * sampleStdDev y ^ 2 + (q.2 - sampleMean y) ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hB
  field_simp [hsA, hsB, hA.ne', hB.ne']
  ring

end SmoothnessAndPartials

/-! ### 2. Critical Lines and Hessian Determinant at the Sample Mean -/

section GradAndHessian

variable {ι : Type*} [Fintype ι]

/-- Vanishing of `∂r_n / ∂x_n` characterizes the regression line of `y` onto `x`. -/
theorem deriv_rNext_fst_eq_zero_iff {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    deriv (fun t ↦ rNext x y (t, q.2)) q.1 = 0 ↔
      q.2 = olsIntercept x y + olsSlope x y * q.1 := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hsx_pos, hsy_pos⟩ := stdDev_pos_pair hx hy
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  set sx := sampleStdDev x
  set sy := sampleStdDev y
  set r := empiricalCorrelation x y
  have hn_pos : 0 < n := by positivity
  have hA : 0 < n * sx ^ 2 + (q.1 - sampleMean x) ^ 2 := by positivity
  have hB : 0 < n * sy ^ 2 + (q.2 - sampleMean y) ^ 2 := by positivity
  have hden : (n * sx ^ 2 + (q.1 - sampleMean x) ^ 2) ^ ((3 : ℝ) / 2) *
      (n * sy ^ 2 + (q.2 - sampleMean y) ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 := by
    rw [rpow_three_halves_eq hA, rpow_one_half_eq_sqrt _]
    exact mul_ne_zero (mul_ne_zero hA.ne' (Real.sqrt_ne_zero'.mpr hA)) (Real.sqrt_ne_zero'.mpr hB)
  have hslope : olsSlope x y = r * sy / sx := by
    have hsx_ne : sampleStdDev x ≠ 0 := hsx_pos.ne'
    have hsy_ne : sampleStdDev y ≠ 0 := hsy_pos.ne'
    dsimp only [r, sx, sy]
    rw [olsSlope_def, empiricalCorrelation_def, ← sampleStdDev_sq x]
    field_simp [hsx_ne, hsy_ne]
  rw [deriv_rNext_fst_eq hx hy q, rNextPartialX_def]
  change n * sx * (sx * (q.2 - sampleMean y) - r * sy * (q.1 - sampleMean x)) /
      ((n * sx ^ 2 + (q.1 - sampleMean x) ^ 2) ^ ((3 : ℝ) / 2) *
        (n * sy ^ 2 + (q.2 - sampleMean y) ^ 2) ^ ((1 : ℝ) / 2)) = 0 ↔
    q.2 = olsIntercept x y + olsSlope x y * q.1
  rw [div_eq_zero_iff, mul_eq_zero]
  have hnsx : n * sx ≠ 0 := mul_ne_zero hn_pos.ne' hsx_pos.ne'
  rw [olsIntercept_def, hslope]
  constructor
  · rintro ((h0 | hnum) | hden0)
    · exact absurd h0 hnsx
    · have hlin : sx * (q.2 - sampleMean y) = r * sy * (q.1 - sampleMean x) := sub_eq_zero.mp hnum
      have : q.2 - sampleMean y = r * sy / sx * (q.1 - sampleMean x) := by
        field_simp [hsx_pos.ne']
        linarith
      linarith
    · exact absurd hden0 hden
  · intro hline
    refine Or.inl (Or.inr ?_)
    have hlin : q.2 - sampleMean y = r * sy / sx * (q.1 - sampleMean x) := by linarith
    have : sx * (q.2 - sampleMean y) = r * sy * (q.1 - sampleMean x) := by
      rw [hlin]
      field_simp [hsx_pos.ne']
    linarith

/-- Vanishing of `∂r_n / ∂y_n` characterizes the regression line of `x` onto `y`. -/
theorem deriv_rNext_snd_eq_zero_iff {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (q : ℝ × ℝ) :
    deriv (fun t ↦ rNext x y (q.1, t)) q.2 = 0 ↔
      q.1 = olsIntercept y x + olsSlope y x * q.2 := by
  have heq : (fun t ↦ rNext x y (q.1, t)) = fun t ↦ rNext y x (t, q.1) := by
    ext t; exact rNext_swap x y (q.1, t)
  rw [heq]
  exact deriv_rNext_fst_eq_zero_iff hy hx (q.2, q.1)

/-- For `q ∈ F`, `∂r_n / ∂x_n = 0` holds if and only if `q` lies on `blueLineX x y F`. -/
theorem mem_blueLineX_iff_deriv_eq_zero {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    q ∈ blueLineX x y F ↔ deriv (fun t ↦ rNext x y (t, q.2)) q.1 = 0 := by
  rw [mem_blueLineX, deriv_rNext_fst_eq_zero_iff hx hy q]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩

/-- For `q ∈ F`, `∂r_n / ∂y_n = 0` holds if and only if `q` lies on `blueLineY x y F`. -/
theorem mem_blueLineY_iff_deriv_eq_zero {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) {F : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ F) :
    q ∈ blueLineY x y F ↔ deriv (fun t ↦ rNext x y (q.1, t)) q.2 = 0 := by
  rw [mem_blueLineY, deriv_rNext_snd_eq_zero_iff hx hy q]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩

/-- Exact Hessian entry `H_{xx}` at the sample mean `(\bar{x}_{n-1}, \bar{y}_{n-1})`. -/
theorem hessian_xx_at_mean {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    rNextPartialXX x y (sampleMean x, sampleMean y) =
      -empiricalCorrelation x y / (n * sampleVariance x) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hsx_pos, hsy_pos⟩ := stdDev_pos_pair hx hy
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  have hn_pos : 0 < n := by positivity
  rw [rNextPartialXX_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub, add_zero]
  have hA : 0 < n * sampleStdDev x ^ 2 := by positivity
  have hB : 0 < n * sampleStdDev y ^ 2 := by positivity
  rw [rpow_five_halves_eq hA, rpow_one_half_eq_sqrt _,
    Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le,
    Real.sqrt_sq hsx_pos.le, Real.sqrt_sq hsy_pos.le, ← sampleStdDev_sq x]
  field_simp [hn_pos.ne', hsx_pos.ne', hsy_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  rw [Real.sq_sqrt hn_pos.le]
  dsimp only [n]
  ring

/-- Exact Hessian entry `H_{yy}` at the sample mean `(\bar{x}_{n-1}, \bar{y}_{n-1})`. -/
theorem hessian_yy_at_mean {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    rNextPartialYY x y (sampleMean x, sampleMean y) =
      -empiricalCorrelation x y / (n * sampleVariance y) := by
  rw [rNextPartialYY_eq_swap, hessian_xx_at_mean hy hx, empiricalCorrelation_comm y x]

/-- Exact Hessian entry `H_{xy}` at the sample mean `(\bar{x}_{n-1}, \bar{y}_{n-1})`. -/
theorem hessian_xy_at_mean {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    rNextPartialXY x y (sampleMean x, sampleMean y) =
      1 / (n * sampleStdDev x * sampleStdDev y) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  obtain ⟨hsx_pos, hsy_pos⟩ := stdDev_pos_pair hx hy
  set n : ℝ := (Fintype.card ι : ℝ) + 1
  have hn_pos : 0 < n := by positivity
  rw [rNextPartialXY_def]
  simp only [sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  have hA : 0 < n * sampleStdDev x ^ 2 := by positivity
  have hB : 0 < n * sampleStdDev y ^ 2 := by positivity
  rw [rpow_three_halves_eq hA, rpow_three_halves_eq hB,
    Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le,
    Real.sqrt_sq hsx_pos.le, Real.sqrt_sq hsy_pos.le]
  field_simp [hn_pos.ne', hsx_pos.ne', hsy_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  rw [Real.sq_sqrt hn_pos.le]
  dsimp only [n]
  ring

/-- Determinant of the Hessian matrix at the sample mean:
`\det(H_{r_n}(\bar{x}, \bar{y})) = (r_{n-1}^2 - 1) / (n^2 s_{x,n-1}^2 s_{y,n-1}^2)`. -/
theorem hessianDet_rNext_at_mean {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    let n : ℝ := (Fintype.card ι : ℝ) + 1
    let q₀ := (sampleMean x, sampleMean y)
    rNextPartialXX x y q₀ * rNextPartialYY x y q₀ - rNextPartialXY x y q₀ ^ 2 =
      (empiricalCorrelation x y ^ 2 - 1) /
        (n ^ 2 * sampleVariance x * sampleVariance y) := by
  dsimp only
  rw [hessian_xx_at_mean hx hy, hessian_yy_at_mean hx hy, hessian_xy_at_mean hx hy]
  rw [← sampleStdDev_sq x, ← sampleStdDev_sq y]
  obtain ⟨hsx_pos, hsy_pos⟩ := stdDev_pos_pair hx hy
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  field_simp [hn_pos.ne', hsx_pos.ne', hsy_pos.ne']

/-- When `|r(D)| < 1`, the Hessian determinant at the sample mean is strictly negative. -/
theorem hessianDet_rNext_at_mean_neg {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) (hr : |empiricalCorrelation x y| < 1) :
    let q₀ := (sampleMean x, sampleMean y)
    rNextPartialXX x y q₀ * rNextPartialYY x y q₀ - rNextPartialXY x y q₀ ^ 2 < 0 := by
  dsimp only
  rw [hessianDet_rNext_at_mean hx hy]
  have hr2 : empiricalCorrelation x y ^ 2 < 1 := by
    have := abs_lt.mp hr
    nlinarith
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  exact div_neg_of_neg_of_pos (sub_neg.mpr hr2) (by positivity)

end GradAndHessian

end Papers.arxiv_2405_14686
