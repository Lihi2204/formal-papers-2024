module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koya Sakakibara, "Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis", arXiv:2408.00212 (2024-07-31), https://arxiv.org/abs/2408.00212v1. Original
paper copyright (c) 2024 Koya Sakakibara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_00212/README.md. -/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Harmonic Fourier Series and Sup-Norm Maximum Principle on the Disk

This module formalizes the boundary Fourier parametrization, harmonic power/Fourier series
solution to the Dirichlet problem on the centered open disk `Metric.ball (0 : ℂ) ρ`, and the
equivalence between the disk supremum norm `diskSupNorm ρ h` and the restricted `L^∞` seminorm
`MeasureTheory.eLpNorm h ⊤ (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) ρ))`.

## Main declarations

- `circleBoundaryMap`, `circleBoundaryMap_coe`, `continuous_circleBoundaryMap`: periodic lift
  of boundary data `f` to `AddCircle (2 * Real.pi)` and its continuity on `Metric.sphere 0 ρ`.
- `diskBoundaryFourierCoeff`, `diskBoundaryFourierCoeff_def`, `diskBoundaryFourierCoeff_neg`:
  complex Fourier coefficients of `f` on `Metric.sphere 0 ρ` and Hermitian symmetry
  `c (-n) = star (c n)`.
- `boundarySupNorm`, `boundarySupNorm_def`, `boundarySupNorm_nonneg`, `abs_le_boundarySupNorm`,
  `norm_diskBoundaryFourierCoeff_le`, `norm_diskBoundaryFourierCoeff_le_boundarySupNorm`:
  boundary supremum norm and uniform coefficient bounds.
- `diskHarmonicSeriesℂ`, `diskHarmonicSeriesℂ_def`, `diskHarmonicSeries`,
  `diskHarmonicSeries_def`: holomorphic power series and its real-part harmonic extension on
  `Metric.closedBall 0 ρ`.
- `diskHarmonicSeries_eq_tsum_polar`, `continuousOn_diskHarmonicSeries`,
  `harmonicOnNhd_diskHarmonicSeries`, `eqOn_sphere_diskHarmonicSeries`,
  `eq_diskHarmonicSeries_of_dirichlet`, `hasSum_fourier_of_dirichlet`: polar `HasSum` Fourier
  series identity, continuity on `Metric.closedBall 0 ρ`, harmonicity on `Metric.ball 0 ρ`,
  boundary recovery on `Metric.sphere 0 ρ`, and uniqueness for the Dirichlet problem.
- `diskSupNorm`, `diskSupNorm_def`, `diskSupNorm_nonneg`,
  `bddAbove_abs_image_ball_of_continuousOn`, `abs_le_diskSupNorm`,
  `abs_le_diskSupNorm_of_continuousOn`, `diskSupNorm_le_iff`,
  `diskSupNorm_le_iff_of_continuousOn`, `diskSupNorm_eq_sSup_closedBall`,
  `diskSupNorm_le_of_harmonicContOnCl`, `eLpNorm_restrict_ball_eq_diskSupNorm`: disk supremum
  norm API, maximum principle bound on `diskSupNorm`, and equality with the restricted `L^∞`
  seminorm.

## Source correspondence

Corresponds to the planar disk Dirichlet problem and its Fourier-series / `L^∞` framework in
`main.tex`:
- Disk Dirichlet boundary-value problem (`\label{eq:BVP}`, lines 171–182): `Metric.ball (0 : ℂ) ρ`,
  `Metric.sphere (0 : ℂ) ρ`, and `eq_diskHarmonicSeries_of_dirichlet`.
- Exact Fourier series expansion of the harmonic solution (Section 4.2, lines 741–745):
  `diskBoundaryFourierCoeff`, `diskHarmonicSeries`, `diskHarmonicSeries_eq_tsum_polar`, and
  `hasSum_fourier_of_dirichlet`.
- Maximum-principle `L^∞` estimate (`\label{eq:error_bound}`, lines 826–831) and boundary
  Fourier coefficient bound (line 904): `diskSupNorm_le_of_harmonicContOnCl`,
  `eLpNorm_restrict_ball_eq_diskSupNorm`, and `norm_diskBoundaryFourierCoeff_le_boundarySupNorm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_00212

open Complex InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

/-- Positivity of `2 * π` for Fourier analysis on `AddCircle (2 * Real.pi)`. -/
local instance instTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ## Disk boundary Fourier parametrization and coefficients -/

/-- Parametrization of a boundary function `f : ℂ → ℝ` on the circle of radius `ρ` centered at `0`
as a periodic function lifted to `AddCircle (2 * Real.pi)`. -/
def circleBoundaryMap (ρ : ℝ) (f : ℂ → ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  Function.Periodic.lift
    (f := fun t : ℝ ↦ f ((ρ : ℂ) * Complex.exp (Complex.I * t)))
    (c := 2 * Real.pi)
    (fun t ↦ by
      have hexp : Complex.exp (Complex.I * ↑(t + 2 * Real.pi)) = Complex.exp (Complex.I * t) := by
        push_cast
        rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * Real.pi : ℂ),
          Complex.exp_two_pi_mul_I, mul_one]
      dsimp only
      rw [hexp])
    θ

/-- Evaluation of `circleBoundaryMap` on a real angle `t : ℝ`. -/
@[simp, grind =]
theorem circleBoundaryMap_coe (ρ : ℝ) (f : ℂ → ℝ) (t : ℝ) :
    circleBoundaryMap ρ f (t : AddCircle (2 * Real.pi)) =
      f ((ρ : ℂ) * Complex.exp (Complex.I * t)) :=
  rfl

private lemma rho_mul_exp_mem_sphere {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    (ρ : ℂ) * Complex.exp (Complex.I * t) ∈ Metric.sphere (0 : ℂ) ρ := by
  rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- If `0 < ρ` and `f` is continuous on `Metric.sphere 0 ρ`, then `circleBoundaryMap ρ f` is
continuous on `AddCircle (2 * Real.pi)`. -/
@[fun_prop]
theorem continuous_circleBoundaryMap {ρ : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (Metric.sphere 0 ρ)) :
    Continuous (circleBoundaryMap ρ f) := by
  refine continuous_coinduced_dom.mpr ?_
  have hcomp : Continuous (fun t : ℝ ↦ f ((ρ : ℂ) * Complex.exp (Complex.I * t))) :=
    hf.comp_continuous (by fun_prop) (rho_mul_exp_mem_sphere hρ)
  change Continuous (fun t : ℝ ↦ f ((ρ : ℂ) * Complex.exp (Complex.I * t)))
  exact hcomp

/-- The `n`-th complex Fourier coefficient of `f` on the circle `Metric.sphere 0 ρ` with respect to
the angular parametrization `θ ↦ f (ρ * exp (I * θ))`. -/
def diskBoundaryFourierCoeff (ρ : ℝ) (f : ℂ → ℝ) (n : ℤ) : ℂ :=
  fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) ↦ (circleBoundaryMap ρ f θ : ℂ)) n

/-- Unfolding identity for `diskBoundaryFourierCoeff`. -/
theorem diskBoundaryFourierCoeff_def (ρ : ℝ) (f : ℂ → ℝ) (n : ℤ) :
    diskBoundaryFourierCoeff ρ f n =
      fourierCoeff (T := 2 * Real.pi)
        (fun θ : AddCircle (2 * Real.pi) ↦ (circleBoundaryMap ρ f θ : ℂ)) n :=
  rfl

/-- Since `f` is real-valued, its boundary Fourier coefficients satisfy Hermitian symmetry
`c (-n) = star (c n)`. -/
theorem diskBoundaryFourierCoeff_neg (ρ : ℝ) (f : ℂ → ℝ) (n : ℤ) :
    diskBoundaryFourierCoeff ρ f (-n) = star (diskBoundaryFourierCoeff ρ f n) := by
  simp only [diskBoundaryFourierCoeff_def, fourierCoeff, neg_neg, smul_eq_mul]
  rw [Complex.star_def, ← integral_conj]
  refine congrArg (fun g : AddCircle (2 * Real.pi) → ℂ ↦
    ∫ θ, g θ ∂AddCircle.haarAddCircle) ?_
  ext θ
  rw [map_mul, Complex.conj_ofReal, ← _root_.fourier_neg, neg_neg]

/-- Supremum norm of `|f|` over the boundary circle `Metric.sphere 0 ρ`. -/
def boundarySupNorm (ρ : ℝ) (f : ℂ → ℝ) : ℝ :=
  sSup ((fun z ↦ |f z|) '' Metric.sphere 0 ρ)

/-- Unfolding identity for `boundarySupNorm`. -/
theorem boundarySupNorm_def (ρ : ℝ) (f : ℂ → ℝ) :
    boundarySupNorm ρ f = sSup ((fun z ↦ |f z|) '' Metric.sphere 0 ρ) :=
  rfl

/-- The boundary supremum norm `boundarySupNorm ρ f` is nonnegative. -/
theorem boundarySupNorm_nonneg (ρ : ℝ) (f : ℂ → ℝ) : 0 ≤ boundarySupNorm ρ f :=
  Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact abs_nonneg (f z))

/-- Any continuous function `f` on `Metric.sphere 0 ρ` satisfies `|f z| ≤ boundarySupNorm ρ f`
for all `z ∈ Metric.sphere 0 ρ`. -/
theorem abs_le_boundarySupNorm {ρ : ℝ} {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere 0 ρ))
    {z : ℂ} (hz : z ∈ Metric.sphere 0 ρ) :
    |f z| ≤ boundarySupNorm ρ f := by
  have hbdd : BddAbove ((fun w ↦ |f w|) '' Metric.sphere 0 ρ) :=
    ((isCompact_sphere (0 : ℂ) ρ).image_of_continuousOn hf.abs).bddAbove
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- Uniform bound on boundary Fourier coefficients when `|f z| ≤ M` on `Metric.sphere 0 ρ`. -/
theorem norm_diskBoundaryFourierCoeff_le {ρ M : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hf : ∀ z ∈ Metric.sphere 0 ρ, |f z| ≤ M) (n : ℤ) :
    ‖diskBoundaryFourierCoeff ρ f n‖ ≤ M := by
  rw [diskBoundaryFourierCoeff_def, fourierCoeff]
  by_cases hInt : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      fourier (-n) θ • (circleBoundaryMap ρ f θ : ℂ)) AddCircle.haarAddCircle
  · have hbound : ∀ θ : AddCircle (2 * Real.pi),
        ‖fourier (-n) θ • (circleBoundaryMap ρ f θ : ℂ)‖ ≤ M := by
      intro θ
      induction θ using QuotientAddGroup.induction_on with
      | H t =>
        rw [smul_eq_mul, norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul,
          circleBoundaryMap_coe, Complex.norm_real, Real.norm_eq_abs]
        exact hf _ (rho_mul_exp_mem_sphere hρ t)
    calc
      ‖∫ θ : AddCircle (2 * Real.pi),
          fourier (-n) θ • (circleBoundaryMap ρ f θ : ℂ) ∂AddCircle.haarAddCircle‖
        ≤ ∫ θ : AddCircle (2 * Real.pi),
            ‖fourier (-n) θ • (circleBoundaryMap ρ f θ : ℂ)‖ ∂AddCircle.haarAddCircle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (2 * Real.pi), M ∂AddCircle.haarAddCircle :=
          integral_mono hInt.norm (integrable_const M) hbound
      _ = M := by simp [measureReal_def]
  · rw [integral_undef hInt, norm_zero]
    exact hM

/-- Each boundary Fourier coefficient of a function continuous on `Metric.sphere 0 ρ` has norm at
most `boundarySupNorm ρ f`. -/
theorem norm_diskBoundaryFourierCoeff_le_boundarySupNorm {ρ : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (Metric.sphere 0 ρ)) (n : ℤ) :
    ‖diskBoundaryFourierCoeff ρ f n‖ ≤ boundarySupNorm ρ f :=
  norm_diskBoundaryFourierCoeff_le hρ (boundarySupNorm_nonneg ρ f)
    (fun _ hz ↦ abs_le_boundarySupNorm hf hz) n

/-! ## Harmonic Fourier series extension on the closed disk -/

/-- Complex power series `c 0 + ∑' k : ℕ, 2 * c (k + 1) * (z / ρ) ^ (k + 1)` associated with
symmetric Fourier coefficients `c : ℤ → ℂ`. -/
def diskHarmonicSeriesℂ (ρ : ℝ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  c 0 + ∑' k : ℕ, 2 * c (k + 1) * (z / ρ) ^ (k + 1)

/-- Unfolding identity for `diskHarmonicSeriesℂ`. -/
theorem diskHarmonicSeriesℂ_def (ρ : ℝ) (c : ℤ → ℂ) (z : ℂ) :
    diskHarmonicSeriesℂ ρ c z = c 0 + ∑' k : ℕ, 2 * c (k + 1) * (z / ρ) ^ (k + 1) :=
  rfl

/-- Real-valued harmonic Fourier series extension on `Metric.closedBall 0 ρ` built from the
boundary Fourier coefficients of `f`. -/
def diskHarmonicSeries (ρ : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (diskHarmonicSeriesℂ ρ (diskBoundaryFourierCoeff ρ f) z).re

/-- Unfolding identity for `diskHarmonicSeries`. -/
theorem diskHarmonicSeries_def (ρ : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    diskHarmonicSeries ρ f z = (diskHarmonicSeriesℂ ρ (diskBoundaryFourierCoeff ρ f) z).re :=
  rfl

private lemma summable_pos_coeffs {c : ℤ → ℂ} (hc : Summable (fun n : ℤ ↦ ‖c n‖)) :
    Summable (fun k : ℕ ↦ 2 * ‖c (k + 1)‖) := by
  have h1 : Summable (fun k : ℕ ↦ ‖c k‖) :=
    (summable_int_iff_summable_nat_and_neg.mp hc).1
  have h2 : Summable (fun k : ℕ ↦ ‖c (k + 1)‖) := by
    simpa [Int.cast_add, Int.cast_one] using (summable_nat_add_iff 1).mpr h1
  exact h2.mul_left 2

private lemma norm_series_term_le {ρ : ℝ} (hρ : 0 < ρ) (c : ℤ → ℂ) (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖2 * c (k + 1) * (z / ρ) ^ (k + 1)‖ ≤ 2 * ‖c (k + 1)‖ := by
  have hdiv : ‖z / (ρ : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact div_le_one_of_le₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hρ.le
  calc
    ‖2 * c (k + 1) * (z / ρ) ^ (k + 1)‖
      = ‖(2 : ℂ)‖ * ‖c (k + 1)‖ * ‖z / (ρ : ℂ)‖ ^ (k + 1) := by
        simp [norm_pow]
    _ ≤ 2 * ‖c (k + 1)‖ * 1 ^ (k + 1) := by
        gcongr
        norm_num
    _ = 2 * ‖c (k + 1)‖ := by simp

/-- Polar-coordinate `HasSum` Fourier series identity for `diskHarmonicSeries ρ f` on the closed
disk `r ∈ Set.Icc 0 ρ`. -/
theorem diskHarmonicSeries_eq_tsum_polar {ρ : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ)
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖))
    {r : ℝ} (hr : r ∈ Set.Icc 0 ρ) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n *
        (((r / ρ : ℝ) : ℂ) ^ n.natAbs) * Complex.exp (Complex.I * n * θ))
      ((diskHarmonicSeries ρ f (r * Complex.exp (Complex.I * θ)) : ℝ) : ℂ) := by
  let c := diskBoundaryFourierCoeff ρ f
  let z : ℂ := r * Complex.exp (Complex.I * θ)
  let g : ℤ → ℂ := fun n ↦
    c n * (((r / ρ : ℝ) : ℂ) ^ n.natAbs) * Complex.exp (Complex.I * n * θ)
  have hr_div : 0 ≤ r / ρ ∧ r / ρ ≤ 1 := ⟨div_nonneg hr.1 hρ.le, div_le_one_of_le₀ hr.2 hρ.le⟩
  have hpos_norm : Summable (fun k : ℕ ↦ ‖g (k + 1)‖) := by
    have hbase : Summable (fun k : ℕ ↦ ‖c (k + 1)‖) := by
      simpa [Int.cast_add, Int.cast_one] using
        (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hc).1
    refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hnat : ((k : ℤ) + 1).natAbs = k + 1 := by
      have : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
      omega
    have hexp : ∀ m : ℤ, ‖Complex.exp (Complex.I * m * θ)‖ = 1 := by
      intro m
      have harg : (Complex.I * (m : ℂ) * (θ : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, harg, Real.exp_zero]
    calc
      ‖g ((k : ℤ) + 1)‖
        = ‖c ((k : ℤ) + 1)‖ * (r / ρ) ^ (k + 1) := by
          simp only [g, hnat, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hr_div.1]
          rw [hexp ((k : ℤ) + 1), mul_one]
      _ ≤ ‖c ((k : ℤ) + 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr_div.1 hr_div.2) (norm_nonneg _)
      _ = ‖c ((k : ℤ) + 1)‖ := mul_one _
  have hpos : Summable (fun k : ℕ ↦ g (k + 1)) := hpos_norm.of_norm
  set m : ℂ := ∑' k : ℕ, g (k + 1)
  have hm_pos : HasSum (fun k : ℕ ↦ g (k + 1)) m := hpos.hasSum
  have hconj_fun : (fun k : ℕ ↦ g (-((k : ℤ) + 1))) = fun k : ℕ ↦ star (g (k + 1)) := by
    ext k
    have hnat1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    have hnat2 : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
    have hcneg : c (-((k : ℤ) + 1)) = star (c ((k : ℤ) + 1)) :=
      diskBoundaryFourierCoeff_neg ρ f ((k : ℤ) + 1)
    have hcexp : Complex.exp (Complex.I * (-((k : ℤ) + 1) : ℤ) * θ) =
        star (Complex.exp (Complex.I * ((k : ℤ) + 1 : ℤ) * θ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      push_cast
      simp [Complex.conj_I]
      ring
    simp only [g, hnat1, hnat2, hcneg, hcexp, Complex.star_def, map_mul, map_pow,
      Complex.conj_ofReal]
  have hm_neg : HasSum (fun k : ℕ ↦ g (-((k : ℤ) + 1))) (star m) := by
    rw [hconj_fun]
    simpa [Complex.star_def] using Complex.conjCLE.toContinuousLinearMap.hasSum hm_pos
  have hsum := hm_pos.of_add_one_of_neg_add_one hm_neg
  have hterm : ∀ k : ℕ, g (k + 1) = c (k + 1) * (z / ρ) ^ (k + 1) := by
    intro k
    have hnat1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    have hdiv : z / (ρ : ℂ) = ((r / ρ : ℝ) : ℂ) * Complex.exp (Complex.I * θ) := by
      simp only [z, Complex.ofReal_div]
      ring
    have hexp_pow : (Complex.exp (Complex.I * θ)) ^ (k + 1) =
        Complex.exp (Complex.I * ((k : ℤ) + 1 : ℤ) * θ) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [g, hnat1, hdiv, mul_pow, hexp_pow]
    ring
  have h2m : 2 * m = ∑' k : ℕ, 2 * c (k + 1) * (z / ρ) ^ (k + 1) := by
    simp only [m, hterm, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    ring
  have hc0_im : (c 0).im = 0 := by
    have h0 := diskBoundaryFourierCoeff_neg ρ f 0
    rw [neg_zero, Complex.star_def, Complex.ext_iff, Complex.conj_im] at h0
    linarith [h0.2]
  have htarget : m + g 0 + star m = ((diskHarmonicSeries ρ f z : ℝ) : ℂ) := by
    have hg0 : g 0 = c 0 := by simp [g]
    rw [hg0, diskHarmonicSeries_def, diskHarmonicSeriesℂ_def, ← h2m]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]
      calc
        m.re + (c 0).re + m.re = (c 0).re + (2 * m).re := by
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
          ring
        _ = (c 0 + 2 * m).re := by simp
    · simp [hc0_im]
  simpa only [htarget] using hsum

/-- When `0 < ρ` and the boundary Fourier coefficients are absolutely summable,
`diskHarmonicSeries ρ f` is continuous on `Metric.closedBall 0 ρ`. -/
theorem continuousOn_diskHarmonicSeries {ρ : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ)
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖)) :
    ContinuousOn (diskHarmonicSeries ρ f) (Metric.closedBall 0 ρ) := by
  let c := diskBoundaryFourierCoeff ρ f
  have htsum : ContinuousOn (fun z : ℂ ↦ ∑' k : ℕ, 2 * c (k + 1) * (z / ρ) ^ (k + 1))
      (Metric.closedBall 0 ρ) := by
    refine continuousOn_tsum (fun k ↦ (by fun_prop : Continuous fun z : ℂ ↦
      2 * c (k + 1) * (z / ρ) ^ (k + 1)).continuousOn) (summable_pos_coeffs hc) ?_
    intro k z hz
    exact norm_series_term_le hρ c k hz
  have hc_cont : ContinuousOn (diskHarmonicSeriesℂ ρ c) (Metric.closedBall 0 ρ) :=
    continuousOn_const.add htsum
  change ContinuousOn (Complex.re ∘ diskHarmonicSeriesℂ ρ c) (Metric.closedBall 0 ρ)
  exact Complex.continuous_re.comp_continuousOn hc_cont

/-- When `0 < ρ` and the boundary Fourier coefficients are absolutely summable,
`diskHarmonicSeries ρ f` is harmonic on `Metric.ball 0 ρ`. -/
theorem harmonicOnNhd_diskHarmonicSeries {ρ : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ)
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖)) :
    HarmonicOnNhd (diskHarmonicSeries ρ f) (Metric.ball 0 ρ) := by
  let c := diskBoundaryFourierCoeff ρ f
  have hdiff_sum : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' k : ℕ, 2 * c (k + 1) * (z / ρ) ^ (k + 1)) (Metric.ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_pos_coeffs hc) ?_
      isOpen_ball ?_
    · intro k
      exact ((differentiable_const (2 * c (k + 1))).mul
        (((differentiable_id.div_const (ρ : ℂ)).pow (k + 1)))).differentiableOn
    · intro k z hz
      exact norm_series_term_le hρ c k (Metric.ball_subset_closedBall hz)
  have hdiff : DifferentiableOn ℂ (diskHarmonicSeriesℂ ρ c) (Metric.ball 0 ρ) :=
    (differentiableOn_const (c 0)).add hdiff_sum
  have hana : AnalyticOnNhd ℂ (diskHarmonicSeriesℂ ρ c) (Metric.ball 0 ρ) :=
    hdiff.analyticOnNhd isOpen_ball
  intro z hz
  exact (hana z hz).harmonicAt_re

/-- When `0 < ρ`, `f` is continuous on `Metric.sphere 0 ρ`, and the boundary Fourier coefficients
are absolutely summable, `diskHarmonicSeries ρ f` agrees with `f` on `Metric.sphere 0 ρ`. -/
theorem eqOn_sphere_diskHarmonicSeries {ρ : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖)) :
    Set.EqOn (diskHarmonicSeries ρ f) f (Metric.sphere 0 ρ) := by
  intro z hz
  have hz_norm : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz_polar : (ρ : ℂ) * Complex.exp (Complex.I * z.arg) = z := by
    rw [← hz_norm, mul_comm Complex.I (z.arg : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have h1 := diskHarmonicSeries_eq_tsum_polar hρ hc ⟨hρ.le, le_rfl⟩ z.arg
  rw [hz_polar] at h1
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun θ ↦ (circleBoundaryMap ρ f θ : ℂ),
      Complex.continuous_ofReal.comp (continuous_circleBoundaryMap hρ hf)⟩
  have hF_summable : Summable (fourierCoeff F) := by
    refine Summable.of_norm ?_
    simpa [diskBoundaryFourierCoeff_def, F] using hc
  have h2 :=
    has_pointwise_sum_fourier_series_of_summable hF_summable (z.arg : AddCircle (2 * Real.pi))
  have hterm_eq : (fun n : ℤ ↦ fourierCoeff F n • fourier n (z.arg : AddCircle (2 * Real.pi))) =
      fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n *
        (((ρ / ρ : ℝ) : ℂ) ^ n.natAbs) * Complex.exp (Complex.I * n * z.arg) := by
    ext n
    have hexp : @fourier (2 * Real.pi) n (z.arg : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * n * z.arg) := by
      rw [_root_.fourier_coe_apply]
      congr 1
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      push_cast
      field_simp [h2pi]
    rw [smul_eq_mul, hexp, div_self hρ.ne', Complex.ofReal_one, one_pow, mul_one]
    rfl
  rw [hterm_eq] at h2
  have hval : F (z.arg : AddCircle (2 * Real.pi)) = (f z : ℂ) := by
    change (circleBoundaryMap ρ f (z.arg : AddCircle (2 * Real.pi)) : ℂ) = (f z : ℂ)
    rw [circleBoundaryMap_coe, hz_polar]
  rw [hval] at h2
  exact Complex.ofReal_inj.mp (h1.unique h2)

/-- Uniqueness of the Dirichlet problem on `Metric.closedBall 0 ρ`: any function `u` harmonic on
`Metric.ball 0 ρ`, continuous on `Metric.closedBall 0 ρ`, and equal to `f` on `Metric.sphere 0 ρ`
agrees with `diskHarmonicSeries ρ f` on all of `Metric.closedBall 0 ρ`. -/
theorem eq_diskHarmonicSeries_of_dirichlet {ρ : ℝ} {f u : ℂ → ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖))
    (hu_harm : HarmonicOnNhd u (Metric.ball 0 ρ))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 ρ))
    (hu_bdry : Set.EqOn u f (Metric.sphere 0 ρ)) :
    Set.EqOn u (diskHarmonicSeries ρ f) (Metric.closedBall 0 ρ) := by
  refine TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall 0 ρ)
    hu_cont (continuousOn_diskHarmonicSeries hρ hc) ?_ ?_ ?_
  · simpa only [interior_closedBall (0 : ℂ) hρ.ne'] using hu_harm
  · simpa only [interior_closedBall (0 : ℂ) hρ.ne'] using harmonicOnNhd_diskHarmonicSeries hρ hc
  · intro z hz
    have hzs : z ∈ Metric.sphere (0 : ℂ) ρ := by
      simpa only [frontier_closedBall (0 : ℂ) hρ.ne'] using hz
    exact (hu_bdry hzs).trans (eqOn_sphere_diskHarmonicSeries hρ hf hc hzs).symm

/-- Fourier series representation in polar coordinates for the unique solution `u` of the
Dirichlet problem on `Metric.closedBall 0 ρ`. -/
theorem hasSum_fourier_of_dirichlet {ρ : ℝ} {f u : ℂ → ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖))
    (hu_harm : HarmonicOnNhd u (Metric.ball 0 ρ))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 ρ))
    (hu_bdry : Set.EqOn u f (Metric.sphere 0 ρ))
    {r : ℝ} (hr : r ∈ Set.Icc 0 ρ) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ diskBoundaryFourierCoeff ρ f n *
        (((r / ρ : ℝ) : ℂ) ^ n.natAbs) * Complex.exp (Complex.I * n * θ))
      ((u (r * Complex.exp (Complex.I * θ)) : ℝ) : ℂ) := by
  have hz : (r : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.closedBall (0 : ℂ) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.1, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have heq := eq_diskHarmonicSeries_of_dirichlet hρ hf hc hu_harm hu_cont hu_bdry hz
  rw [heq]
  exact diskHarmonicSeries_eq_tsum_polar hρ hc hr θ

/-! ## Disk supremum norm, maximum principle, and L∞ equivalence -/

/-- Supremum norm of `|h|` on the open disk `Metric.ball (0 : ℂ) ρ`. -/
def diskSupNorm (ρ : ℝ) (h : ℂ → ℝ) : ℝ :=
  sSup ((fun z ↦ |h z|) '' Metric.ball 0 ρ)

/-- Unfolding identity for `diskSupNorm`. -/
theorem diskSupNorm_def (ρ : ℝ) (h : ℂ → ℝ) :
    diskSupNorm ρ h = sSup ((fun z ↦ |h z|) '' Metric.ball 0 ρ) :=
  rfl

/-- The disk supremum norm `diskSupNorm ρ h` is nonnegative. -/
theorem diskSupNorm_nonneg (ρ : ℝ) (h : ℂ → ℝ) : 0 ≤ diskSupNorm ρ h :=
  Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact abs_nonneg (h z))

/-- Continuity of `h` on `Metric.closedBall 0 ρ` implies boundedness above of `|h|` on
`Metric.ball 0 ρ`. -/
theorem bddAbove_abs_image_ball_of_continuousOn {ρ : ℝ} {h : ℂ → ℝ}
    (hcont : ContinuousOn h (Metric.closedBall 0 ρ)) :
    BddAbove ((fun z ↦ |h z|) '' Metric.ball 0 ρ) := by
  have hcomp : BddAbove ((fun z ↦ |h z|) '' Metric.closedBall 0 ρ) :=
    ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn hcont.abs).bddAbove
  exact hcomp.mono (Set.image_mono Metric.ball_subset_closedBall)

/-- Pointwise bound `|h z| ≤ diskSupNorm ρ h` on `Metric.ball 0 ρ` when `|h|` is bounded above on
the open disk. -/
theorem abs_le_diskSupNorm {ρ : ℝ} {h : ℂ → ℝ}
    (hbdd : BddAbove ((fun z ↦ |h z|) '' Metric.ball 0 ρ))
    {z : ℂ} (hz : z ∈ Metric.ball 0 ρ) :
    |h z| ≤ diskSupNorm ρ h :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Pointwise bound `|h z| ≤ diskSupNorm ρ h` on `Metric.ball 0 ρ` for `h` continuous on
`Metric.closedBall 0 ρ`. -/
theorem abs_le_diskSupNorm_of_continuousOn {ρ : ℝ} {h : ℂ → ℝ}
    (hcont : ContinuousOn h (Metric.closedBall 0 ρ))
    {z : ℂ} (hz : z ∈ Metric.ball 0 ρ) :
    |h z| ≤ diskSupNorm ρ h :=
  abs_le_diskSupNorm (bddAbove_abs_image_ball_of_continuousOn hcont) hz

/-- Characterization of `diskSupNorm ρ h ≤ M` on a positive-radius disk for bounded `|h|`. -/
theorem diskSupNorm_le_iff {ρ M : ℝ} {h : ℂ → ℝ} (hρ : 0 < ρ)
    (hbdd : BddAbove ((fun z ↦ |h z|) '' Metric.ball 0 ρ)) :
    diskSupNorm ρ h ≤ M ↔ ∀ z ∈ Metric.ball 0 ρ, |h z| ≤ M := by
  have hne : ((fun z ↦ |h z|) '' Metric.ball 0 ρ).Nonempty := ⟨|h 0|, 0, mem_ball_self hρ, rfl⟩
  rw [diskSupNorm_def, csSup_le_iff hbdd hne]
  simp

/-- Characterization of `diskSupNorm ρ h ≤ M` when `0 < ρ` and `h` is continuous on
`Metric.closedBall 0 ρ`. -/
theorem diskSupNorm_le_iff_of_continuousOn {ρ M : ℝ} {h : ℂ → ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn h (Metric.closedBall 0 ρ)) :
    diskSupNorm ρ h ≤ M ↔ ∀ z ∈ Metric.ball 0 ρ, |h z| ≤ M :=
  diskSupNorm_le_iff hρ (bddAbove_abs_image_ball_of_continuousOn hcont)

/-- For `0 < ρ` and `h` continuous on `Metric.closedBall 0 ρ`, the supremum of `|h|` over the open
disk equals its supremum over the closed disk. -/
theorem diskSupNorm_eq_sSup_closedBall {ρ : ℝ} {h : ℂ → ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn h (Metric.closedBall 0 ρ)) :
    diskSupNorm ρ h = sSup ((fun z ↦ |h z|) '' Metric.closedBall 0 ρ) := by
  have hbdd_ball := bddAbove_abs_image_ball_of_continuousOn hcont
  have hbdd_cl : BddAbove ((fun z ↦ |h z|) '' Metric.closedBall 0 ρ) :=
    ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn hcont.abs).bddAbove
  have hne_ball : ((fun z ↦ |h z|) '' Metric.ball 0 ρ).Nonempty :=
    ⟨|h 0|, 0, mem_ball_self hρ, rfl⟩
  have hne_cl : ((fun z ↦ |h z|) '' Metric.closedBall 0 ρ).Nonempty :=
    ⟨|h 0|, 0, mem_closedBall_self hρ.le, rfl⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup hbdd_cl hne_ball (Set.image_mono Metric.ball_subset_closedBall)
  · refine csSup_le hne_cl ?_
    rintro _ ⟨z, hz, rfl⟩
    have hcl_eq : closure (Metric.ball (0 : ℂ) ρ) = Metric.closedBall (0 : ℂ) ρ :=
      closure_ball (0 : ℂ) hρ.ne'
    have hcont_cl : ContinuousOn (fun w ↦ |h w|) (closure (Metric.ball (0 : ℂ) ρ)) := by
      simpa only [hcl_eq] using hcont.abs
    have hsub : (fun w ↦ |h w|) '' Metric.ball 0 ρ ⊆ Set.Iic (diskSupNorm ρ h) := by
      rintro _ ⟨w, hw, rfl⟩
      exact abs_le_diskSupNorm hbdd_ball hw
    have hmem : |h z| ∈ closure ((fun w ↦ |h w|) '' Metric.ball 0 ρ) :=
      hcont_cl.image_closure ⟨z, hcl_eq ▸ hz, rfl⟩
    exact (closure_minimal hsub isClosed_Iic) hmem

/-- **Maximum principle bound on `diskSupNorm`**: if `h` is harmonic on `Metric.ball 0 ρ` and
continuous on `Metric.closedBall 0 ρ` (`HarmonicContOnCl`), and `|h z| ≤ M` on `Metric.sphere 0 ρ`,
then `diskSupNorm ρ h ≤ M`. -/
theorem diskSupNorm_le_of_harmonicContOnCl {ρ M : ℝ} {h : ℂ → ℝ} (hρ : 0 < ρ)
    (hh : HarmonicContOnCl h (Metric.ball 0 ρ))
    (hbdry : ∀ z ∈ Metric.sphere 0 ρ, |h z| ≤ M) :
    diskSupNorm ρ h ≤ M := by
  have hcont : ContinuousOn h (Metric.closedBall 0 ρ) := hh.continuousOn_ball
  have hmax : ∀ ⦃z : ℂ⦄, z ∈ Metric.closedBall 0 ρ → |h z| ≤ M :=
    TauCeti.abs_le_of_harmonicOnNhd_of_abs_le_frontier (isCompact_closedBall 0 ρ) hcont
      (by simpa only [interior_closedBall (0 : ℂ) hρ.ne'] using hh.harmonicOnNhd)
      (fun z hz ↦ hbdry z (by simpa only [frontier_closedBall (0 : ℂ) hρ.ne'] using hz))
  exact (diskSupNorm_le_iff_of_continuousOn hρ hcont).2
    (fun z hz ↦ hmax (Metric.ball_subset_closedBall hz))

/-- Equivalence between the restricted `L^∞` seminorm `eLpNorm h ⊤ (volume.restrict (ball 0 ρ))`
and `ENNReal.ofReal (diskSupNorm ρ h)` when `0 < ρ` and `h` is continuous on `closedBall 0 ρ`. -/
theorem eLpNorm_restrict_ball_eq_diskSupNorm {ρ : ℝ} {h : ℂ → ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn h (Metric.closedBall 0 ρ)) :
    eLpNorm h ⊤ (volume.restrict (Metric.ball (0 : ℂ) ρ)) =
      ENNReal.ofReal (diskSupNorm ρ h) := by
  let μ : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) ρ)
  have hcont_ball : ContinuousOn h (Metric.ball 0 ρ) := hcont.mono Metric.ball_subset_closedBall
  have hmeas : AEStronglyMeasurable h μ := hcont_ball.aestronglyMeasurable isOpen_ball.measurableSet
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  set M := essSup (fun z ↦ ‖h z‖ₑ) μ
  have hM_le : M ≤ ENNReal.ofReal (diskSupNorm ρ h) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le_diskSupNorm_of_continuousOn hcont hz)
  refine le_antisymm hM_le ?_
  · have hM_lt_top : M < ⊤ := hM_le.trans_lt ENNReal.ofReal_lt_top
    let U : Set ℂ := {z ∈ Metric.ball 0 ρ | M < ‖h z‖ₑ}
    have hU_open : IsOpen U := by
      have hcont_enorm : ContinuousOn (fun z ↦ ‖h z‖ₑ) (Metric.ball 0 ρ) :=
        continuous_eNorm.comp_continuousOn hcont_ball
      exact hcont_enorm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have hU_zero : volume U = 0 := by
      have hle : volume U ≤ μ {z | M < ‖h z‖ₑ} := by
        calc
          volume U = volume (U ∩ Metric.ball (0 : ℂ) ρ) := by
            congr 1
            refine (Set.inter_eq_left.mpr fun z hz ↦ ?_).symm
            exact (Set.mem_sep_iff.mp hz).1
          _ = μ U := (Measure.restrict_apply hU_open.measurableSet).symm
          _ ≤ μ {z | M < ‖h z‖ₑ} := measure_mono fun z hz ↦ (Set.mem_sep_iff.mp hz).2
      exact le_bot_iff.mp (hle.trans (meas_essSup_lt (f := fun z ↦ ‖h z‖ₑ)).le)
    have hU_empty : U = ∅ := by
      by_contra hne
      obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact (IsOpen.measure_pos volume hU_open ⟨z, hz⟩).ne' hU_zero
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖h z‖ₑ ≤ M := by
      intro z hz
      by_contra hlt
      have hmem : z ∈ U := ⟨hz, not_le.mp hlt⟩
      rw [hU_empty] at hmem
      exact hmem
    have hreal : ∀ z ∈ Metric.ball (0 : ℂ) ρ, |h z| ≤ M.toReal := by
      intro z hz
      have hle := hpt z hz
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hM_lt_top.ne] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    have hsup : diskSupNorm ρ h ≤ M.toReal :=
      (diskSupNorm_le_iff_of_continuousOn hρ hcont).2 hreal
    calc
      ENNReal.ofReal (diskSupNorm ρ h) ≤ ENNReal.ofReal M.toReal :=
        ENNReal.ofReal_le_ofReal hsup
      _ = M := ENNReal.ofReal_toReal hM_lt_top.ne

end Papers.arxiv_2408_00212
