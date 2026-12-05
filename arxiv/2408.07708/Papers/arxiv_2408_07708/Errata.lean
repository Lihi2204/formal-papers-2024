module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A Zalik, "On the Hartree-Fock
   Eigenvalue Problem", arXiv:2408.07708, https://arxiv.org/abs/2408.07708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07708.Defs
public import Papers.arxiv_2408_07708.OrbitalRegularity
public import Papers.arxiv_2408_07708.LaplacianConvolution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.HarmonicAnalysis.ConvolutionVanishing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Non-Vacuity Witnesses and Core Hartree–Fock Source Discrepancies

This module establishes concrete non-vacuity witnesses for the Hartree–Fock and Poisson-extension
theorems alongside counterexamples (proved under standard Lean axioms) for Section 1–4
discrepancies in `f.tex` (`arXiv:2408.07708`):

1. Concrete `n = 2` closed-shell Gaussian witness `gaussianOrbitals2` satisfying
   `IsClosedShellOrbitals`, all `thm2b` hypotheses with `G = ∅`, and all `thm5` hypotheses.
2. Eq. (2) (`f.tex:212`, also Eq. (10) and the unnumbered display in Theorem 6(a)): missing
   factor `2` on `ε_a`.
3. Theorem 1 (`f.tex:197`): `ψ_a(x) → 0` as `‖x‖ → ∞` does not imply `ψ_a ∈ L¹(ℝ³)` or
   `h_τ ψ_a ∈ L¹(ℝ³)`.
4. Eq. (4) (`f.tex:230`): Cauchy–Schwarz without `|ψ| ≤ 1` fails to yield the `4π + 1` bound.
5. `s_{a, c, ν}` (`f.tex:438`): swapped conjugation order `T^*_{a, ν} T_{c, ν}`.
6. Theorem 4(c) (`f.tex:476`): `L²` convergence plus uniform convergence of convolutions with
   `w ∈ 𝓢` does not imply uniform `L^∞` boundedness `‖T_{a, ν}‖_u ≤ M_a`.

Poisson-kernel and `L²`-eigenvalue-ratio discrepancies (Theorem 4(a), Theorem 5(a),
Theorem 5(f), and Theorem 6(a)) are formalized in `Papers.arxiv_2408_07708.PoissonErrata`.

## Source correspondence

* `f.tex` (`arXiv:2408.07708`): lines `197`, `212`, `230`,
  `438`, `476`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Convolution ENNReal SchwartzMap

namespace Papers.arxiv_2408_07708

section GeneralHelpers

private lemma finrank_euclid3 : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin

private lemma euclid3_norm_sq (x : Euclid3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma integral_euclid3_prod3 (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ x : Euclid3, f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
      (∫ t : ℝ, f₀ t) * (∫ t : ℝ, f₁ t) * (∫ t : ℝ, f₂ t) := by
  let f : Fin 3 → ℝ → ℝ := ![f₀, f₁, f₂]
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have heq : (fun x : Euclid3 ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) =
      fun x : Euclid3 ↦ ∏ i : Fin 3, f i (e x i) := by ext x; rw [Fin.prod_univ_three]; rfl
  rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (fun y : Fin 3 → ℝ ↦ ∏ i : Fin 3, f i (y i)), integral_fintype_prod_volume_eq_prod f,
    Fin.prod_univ_three]; rfl

private lemma integral_euclid3_exp_neg_sq {a : ℝ} :
    ∫ x : Euclid3, Real.exp (-a * ‖x‖ ^ 2) = (Real.sqrt (Real.pi / a)) ^ 3 := by
  have heq : (fun x : Euclid3 ↦ Real.exp (-a * ‖x‖ ^ 2)) = fun x : Euclid3 ↦
      Real.exp (-a * x 0 ^ 2) * Real.exp (-a * x 1 ^ 2) * Real.exp (-a * x 2 ^ 2) := by
    ext x; rw [euclid3_norm_sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [heq]
  convert integral_euclid3_prod3 (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
    (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) using 1
  rw [integral_gaussian a]; ring

private lemma rpow_three_fourths_sq_mul_sqrt_cube {c : ℝ} (hc : 0 < c) :
    ((c / Real.pi) ^ (3 / 4 : ℝ)) ^ 2 * (Real.sqrt (Real.pi / c)) ^ 3 = 1 := by
  rw [sq, ← Real.rpow_add (by positivity), show (3 / 4 : ℝ) + 3 / 4 = 3 / 2 by norm_num,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num, ← Real.mul_rpow (by positivity) (by positivity),
    show (c / Real.pi) * (Real.pi / c) = 1 by field_simp [Real.pi_ne_zero, hc.ne'], Real.one_rpow]

private lemma integrable_t_sq_mul_exp_neg_two :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  refine (integrable_exp_neg_mul_sq one_pos).mono' hm (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
  have h1 : t ^ 2 ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
  calc t ^ 2 * Real.exp (-2 * t ^ 2) ≤ Real.exp (t ^ 2) * Real.exp (-2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1 * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma integral_t_sq_mul_exp_neg_two :
    ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) = (1 / 4 : ℝ) * Real.sqrt (Real.pi / 2) := by
  let F : ℝ → ℝ := fun t ↦ t * Real.exp (-2 * t ^ 2)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-2 * t ^ 2) - 4 * (t ^ 2 * Real.exp (-2 * t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F (g t) t := fun t ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ -2 * y ^ 2) (-2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-2 : ℝ)
    exact ((hasDerivAt_id' t).fun_mul ((Real.hasDerivAt_exp _).comp t hp)).congr_deriv
      (by dsimp only [g, Function.comp_def]; ring)
  have hint_g : Integrable g volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).sub (integrable_t_sq_mul_exp_neg_two.const_mul 4)
  have hR : Tendsto F atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop two_pos))
      ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦
        mul_nonneg (by linarith) (Real.exp_pos _).le)
      ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ by
        have hexp : 2 * R ^ 2 ≤ Real.exp (2 * R ^ 2) := by
          linarith [Real.add_one_le_exp (2 * R ^ 2)]
        have hR0 : R ≠ 0 := by linarith
        calc R * Real.exp (-2 * R ^ 2) = R / Real.exp (2 * R ^ 2) := by
              rw [show -2 * R ^ 2 = -(2 * R ^ 2) by ring, Real.exp_neg, div_eq_mul_inv]
          _ ≤ R / (2 * R ^ 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) hexp
          _ = (2 * R)⁻¹ := by field_simp [hR0])
  have hF_lim : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop (𝓝 0) := by
    simpa [F, two_mul] using hR.add hR
  have hint_zero : ∫ t : ℝ, g t = 0 := tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral hint_g tendsto_neg_atTop_atBot tendsto_id).congr fun R ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_g.intervalIntegrable)
    hF_lim
  have hsub : ∫ t : ℝ, g t =
      (∫ t : ℝ, Real.exp (-2 * t ^ 2)) - 4 * ∫ t : ℝ, t ^ 2 * Real.exp (-2 * t ^ 2) := by
    dsimp only [g]
    rw [integral_sub (integrable_exp_neg_mul_sq (by norm_num))
      (integrable_t_sq_mul_exp_neg_two.const_mul 4), integral_const_mul]
  rw [hint_zero, integral_gaussian (2 : ℝ)] at hsub; linarith

private lemma two_div_pi_lt_one : 2 / Real.pi < 1 :=
  (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])

private def coord0CLM : Euclid3 →L[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0

private lemma coord0_hasTemperateGrowth :
    Function.HasTemperateGrowth (fun x : Euclid3 ↦ (x 0 : ℂ)) :=
  (Complex.ofRealCLM.comp coord0CLM).hasTemperateGrowth

private lemma memLp_sub_left_two {g : Euclid3 → ℂ} (hg : MemLp g 2 volume) (x : Euclid3) :
    MemLp (fun y : Euclid3 ↦ g (x - y)) 2 volume :=
  hg.comp_measurePreserving (volume.measurePreserving_sub_left x)

private lemma integrable_norm_sq_of_memLp2 {f : Euclid3 → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun x : Euclid3 ↦ ‖f x‖ ^ 2) volume := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private def radialGaussianSchwartz (c a : ℝ) (ha : 0 < a) : 𝓢(Euclid3, ℂ) :=
  (c : ℂ) • SchwartzMap.gaussian (V := Euclid3) (b := (a : ℂ)) (by simpa using ha)

private lemma coe_radialGaussianSchwartz (c a : ℝ) (ha : 0 < a) :
    (radialGaussianSchwartz c a ha : Euclid3 → ℂ) =
      fun x : Euclid3 ↦ ((c * Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  ext x
  simp only [radialGaussianSchwartz, smul_apply, SchwartzMap.gaussian_apply, smul_eq_mul]
  rw [show -(a : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma integral_radialGaussian_sq {c : ℝ} (hc : 0 < c) :
    ∫ x : Euclid3,
      ‖(((2 * c / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-c * ‖x‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  have heq : (fun x : Euclid3 ↦
      ‖(((2 * c / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-c * ‖x‖ ^ 2) : ℝ) : ℂ)‖ ^ 2) =
      fun x ↦ ((2 * c / Real.pi) ^ (3 / 4 : ℝ)) ^ 2 * Real.exp (-(2 * c) * ‖x‖ ^ 2) := by
    ext x
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  rw [heq, integral_const_mul, integral_euclid3_exp_neg_sq,
    rpow_three_fourths_sq_mul_sqrt_cube (by positivity)]

end GeneralHelpers

section GaussianWitness

/-- Concrete isotropic Gaussian spin orbital `ψ₀(x) = (2/π)^{3/4} exp(-‖x‖²)` on `ℝ³`. -/
def gaussianOrbital0 (x : Euclid3) : ℂ :=
  (((2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)

theorem gaussianOrbital0_def :
    gaussianOrbital0 = fun x : Euclid3 ↦
      (((2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := (rfl)

@[simp]
theorem gaussianOrbital0_apply (x : Euclid3) :
    gaussianOrbital0 x = (((2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := (rfl)

/-- Concrete directional Gaussian spin orbital `ψ₁(x) = 2 (2/π)^{3/4} x₀ exp(-‖x‖²)` on `ℝ³`. -/
def gaussianOrbital1 (x : Euclid3) : ℂ :=
  (((2 * (2 / Real.pi) ^ (3 / 4 : ℝ) * x 0 * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ))

theorem gaussianOrbital1_def :
    gaussianOrbital1 = fun x : Euclid3 ↦
      (((2 * (2 / Real.pi) ^ (3 / 4 : ℝ) * x 0 * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)) := (rfl)

@[simp]
theorem gaussianOrbital1_apply (x : Euclid3) :
    gaussianOrbital1 x =
      (((2 * (2 / Real.pi) ^ (3 / 4 : ℝ) * x 0 * Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)) := (rfl)

/-- Two-orbital closed-shell Gaussian witness `(ψ₀, ψ₁)` on `ℝ³`. -/
def gaussianOrbitals2 : Fin 2 → Euclid3 → ℂ := ![gaussianOrbital0, gaussianOrbital1]

theorem gaussianOrbitals2_def : gaussianOrbitals2 = ![gaussianOrbital0, gaussianOrbital1] := (rfl)

@[simp]
theorem gaussianOrbitals2_zero : gaussianOrbitals2 0 = gaussianOrbital0 := (rfl)

@[simp]
theorem gaussianOrbitals2_one : gaussianOrbitals2 1 = gaussianOrbital1 := (rfl)

private def gaussianOrbital0Schwartz : 𝓢(Euclid3, ℂ) :=
  radialGaussianSchwartz ((2 / Real.pi) ^ (3 / 4 : ℝ)) 1 one_pos

private lemma coe_gaussianOrbital0Schwartz :
    (gaussianOrbital0Schwartz : Euclid3 → ℂ) = gaussianOrbital0 := by
  dsimp only [gaussianOrbital0Schwartz]; rw [coe_radialGaussianSchwartz, gaussianOrbital0_def]
  ext x; simp only [neg_one_mul]

private def gaussianOrbital1Schwartz : 𝓢(Euclid3, ℂ) :=
  (2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : Euclid3 ↦ (x 0 : ℂ)) gaussianOrbital0Schwartz

private lemma coe_gaussianOrbital1Schwartz :
    (gaussianOrbital1Schwartz : Euclid3 → ℂ) = gaussianOrbital1 := by
  ext x
  simp only [gaussianOrbital1Schwartz, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply coord0_hasTemperateGrowth, coe_gaussianOrbital0Schwartz,
    gaussianOrbital0_apply, gaussianOrbital1_apply]
  push_cast; ring

theorem gaussianOrbital0_memLp (p : ℝ≥0∞) : MemLp gaussianOrbital0 p volume :=
  coe_gaussianOrbital0Schwartz ▸ gaussianOrbital0Schwartz.memLp p volume

private lemma norm_gaussianOrbital0_le (x : Euclid3) : ‖gaussianOrbital0 x‖ ≤ 1 := by
  rw [gaussianOrbital0_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc : (2 / Real.pi) ^ (3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) two_div_pi_lt_one.le (by positivity)
  have he : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  exact (mul_le_mul hc he (by positivity) zero_le_one).trans_eq (mul_one 1)

private lemma norm_gaussianOrbital1_le (x : Euclid3) : ‖gaussianOrbital1 x‖ ≤ 1 := by
  rw [gaussianOrbital1_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos two_pos, abs_of_pos (by positivity : 0 < (2 / Real.pi) ^ (3 / 4 : ℝ)),
    abs_of_pos (Real.exp_pos _)]
  have hc : (2 / Real.pi) ^ (3 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) two_div_pi_lt_one.le (by positivity)
  have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h2x : 2 * |x 0| ≤ Real.exp (‖x‖ ^ 2) := calc
    2 * |x 0| ≤ 1 + x 0 ^ 2 := by rw [← sq_abs (x 0)]; nlinarith [sq_nonneg (|x 0| - 1)]
    _ ≤ Real.exp (x 0 ^ 2) := by linarith [Real.add_one_le_exp (x 0 ^ 2)]
    _ ≤ Real.exp (‖x‖ ^ 2) := Real.exp_le_exp.mpr <| by
        rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
  have hprod : 2 * |x 0| * Real.exp (-‖x‖ ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2x (Real.exp_pos _).le).trans_eq <| by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 2 * (2 / Real.pi) ^ (3 / 4 : ℝ) * |x 0| * Real.exp (-‖x‖ ^ 2)
      = (2 / Real.pi) ^ (3 / 4 : ℝ) * (2 * |x 0| * Real.exp (-‖x‖ ^ 2)) := by ring
    _ ≤ 1 * 1 := mul_le_mul hc hprod (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem integral_gaussianOrbital0_sq :
    ∫ x : Euclid3, ‖gaussianOrbital0 x‖ ^ 2 = 1 := by
  simpa [gaussianOrbital0_def] using integral_radialGaussian_sq one_pos

private lemma integral_gaussianOrbital1_sq :
    ∫ x : Euclid3, ‖gaussianOrbital1 x‖ ^ 2 = 1 := by
  have heq : (fun x : Euclid3 ↦ ‖gaussianOrbital1 x‖ ^ 2) = fun x ↦
      (4 * ((2 / Real.pi) ^ (3 / 4 : ℝ)) ^ 2) *
        ((x 0 ^ 2 * Real.exp (-2 * x 0 ^ 2)) * Real.exp (-2 * x 1 ^ 2) *
          Real.exp (-2 * x 2 ^ 2)) := by
    ext x
    rw [gaussianOrbital1_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      mul_pow, sq (Real.exp _), ← Real.exp_add, euclid3_norm_sq,
      show -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
        (-2 * x 0 ^ 2) + (-2 * x 1 ^ 2) + (-2 * x 2 ^ 2) by ring, Real.exp_add, Real.exp_add]
    ring
  rw [heq, integral_const_mul]
  have hprod := integral_euclid3_prod3 (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2))
    (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) (fun t : ℝ ↦ Real.exp (-2 * t ^ 2))
  dsimp only at hprod
  rw [hprod, integral_t_sq_mul_exp_neg_two, integral_gaussian (2 : ℝ)]
  calc 4 * ((2 / Real.pi) ^ (3 / 4 : ℝ)) ^ 2 *
        ((1 / 4 * Real.sqrt (Real.pi / 2)) * Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2))
      = ((2 / Real.pi) ^ (3 / 4 : ℝ)) ^ 2 * (Real.sqrt (Real.pi / 2)) ^ 3 := by ring
    _ = 1 := rpow_three_fourths_sq_mul_sqrt_cube two_pos

private lemma integral_star_gaussianOrbital0_mul_gaussianOrbital1 :
    ∫ x : Euclid3, star (gaussianOrbital0 x) * gaussianOrbital1 x = 0 := by
  let f : Euclid3 → ℂ := fun x ↦ star (gaussianOrbital0 x) * gaussianOrbital1 x
  have hodd : ∀ x : Euclid3, f (-x) = -f x := fun x ↦ by
    simp only [f, gaussianOrbital0_apply, gaussianOrbital1_apply, Complex.star_def,
      Complex.conj_ofReal, norm_neg, PiLp.neg_apply]; push_cast; ring
  have hneg : ∫ x : Euclid3, f x = -∫ x : Euclid3, f x :=
    (integral_neg_eq_self f volume).symm.trans
      ((integral_congr_ae (.of_forall hodd)).trans (integral_neg f))
  have hzero : (2 : ℂ) * ∫ x : Euclid3, f x = 0 := by
    rw [two_mul]; nth_rw 2 [hneg]; exact add_neg_cancel _
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

private lemma integral_star_gaussianOrbital1_mul_gaussianOrbital0 :
    ∫ x : Euclid3, star (gaussianOrbital1 x) * gaussianOrbital0 x = 0 := by
  have heq : (fun x : Euclid3 ↦ star (gaussianOrbital1 x) * gaussianOrbital0 x) =
      fun x ↦ star (gaussianOrbital0 x) * gaussianOrbital1 x := by
    ext x; simp only [gaussianOrbital0_apply, gaussianOrbital1_apply, Complex.star_def,
      Complex.conj_ofReal]; ring
  rw [heq]; exact integral_star_gaussianOrbital0_mul_gaussianOrbital1

theorem integral_star_self_sq {f : Euclid3 → ℂ} (hf : MemLp f 2 volume) :
    ∫ x : Euclid3, star (f x) * f x = (((∫ x : Euclid3, ‖f x‖ ^ 2 : ℝ)) : ℂ) := by
  have heq : (fun x : Euclid3 ↦ star (f x) * f x) =
      fun x ↦ Complex.ofRealCLM (‖f x‖ ^ 2) := by
    ext x; rw [Complex.star_def, Complex.conj_mul', Complex.ofRealCLM_apply, ← Complex.ofReal_pow]
  rw [heq, Complex.ofRealCLM.integral_comp_comm (integrable_norm_sq_of_memLp2 hf),
    Complex.ofRealCLM_apply]

/-- The concrete Gaussian pair `gaussianOrbitals2` satisfies all closed-shell standing
hypotheses (`IsClosedShellOrbitals`). -/
theorem isClosedShellOrbitals_gaussianOrbitals2 : IsClosedShellOrbitals gaussianOrbitals2 := by
  rw [isClosedShellOrbitals_iff]
  simp only [Fin.forall_fin_two, gaussianOrbitals2_zero, gaussianOrbitals2_one]
  have hmem0 : MemLp gaussianOrbital0 2 volume := gaussianOrbital0_memLp 2
  have hmem1 : MemLp gaussianOrbital1 2 volume :=
    coe_gaussianOrbital1Schwartz ▸ gaussianOrbital1Schwartz.memLp 2 volume
  refine ⟨⟨coe_gaussianOrbital0Schwartz ▸ gaussianOrbital0Schwartz.continuous,
      coe_gaussianOrbital1Schwartz ▸ gaussianOrbital1Schwartz.continuous⟩,
    ⟨norm_gaussianOrbital0_le, norm_gaussianOrbital1_le⟩, ⟨hmem0, hmem1⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · simp only [ite_true]
    rw [integral_star_self_sq hmem0, integral_gaussianOrbital0_sq, Complex.ofReal_one]
  · split_ifs with h; · exact absurd h (by decide)
    exact integral_star_gaussianOrbital0_mul_gaussianOrbital1
  · split_ifs with h; · exact absurd h (by decide)
    exact integral_star_gaussianOrbital1_mul_gaussianOrbital0
  · simp only [ite_true]
    rw [integral_star_self_sq hmem1, integral_gaussianOrbital1_sq, Complex.ofReal_one]

/-- Both `gaussianOrbital0` and `gaussianOrbital1` are real-analytic Schwartz functions (`G = ∅`),
satisfying all hypotheses and conclusions of Laplacian-convolution commutation (`thm2b`). -/
theorem gaussianOrbitals2_thm2b_hypotheses (w : 𝓢(Euclid3, ℂ)) :
    (∀ a : Fin 2, ContDiff ℝ ⊤ (gaussianOrbitals2 a)) ∧
      (∀ a : Fin 2, MemLp (gaussianOrbitals2 a) 1 volume) ∧
      (∀ a : Fin 2, MemLp (gaussianOrbitals2 a) 2 volume) ∧
      (∀ a : Fin 2, MemLp (gaussianOrbitals2 a) ∞ volume) ∧
      (∀ a : Fin 2, ∀ j : Fin 3, ∀ x ∉ (∅ : Set Euclid3),
        SecondPartialDifferentiableAt j (gaussianOrbitals2 a) x) ∧
      (∀ a : Fin 2, ∀ j : Fin 3, MemLp (partialDeriv2 j (gaussianOrbitals2 a)) 2 volume) ∧
      (∀ a : Fin 2, ∀ j : Fin 3, MemLp (partialDeriv2 j (gaussianOrbitals2 a)) ∞ volume) ∧
      (∀ a : Fin 2,
        (∀ j : Fin 3, ∀ x : Euclid3,
          SecondPartialDifferentiableAt j (gaussianOrbitals2 a ⋆ℂ (w : Euclid3 → ℂ)) x) ∧
        (∀ x : Euclid3, coordLaplacian (gaussianOrbitals2 a ⋆ℂ (w : Euclid3 → ℂ)) x =
          (gaussianOrbitals2 a ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) x) ∧
        UniformContinuous (coordLaplacian (gaussianOrbitals2 a) ⋆ℂ (w : Euclid3 → ℂ)) ∧
        Tendsto (coordLaplacian (gaussianOrbitals2 a) ⋆ℂ (w : Euclid3 → ℂ))
          (cocompact Euclid3) (𝓝 0) ∧
        UniformContinuous (gaussianOrbitals2 a ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) ∧
        Tendsto (gaussianOrbitals2 a ⋆ℂ coordLaplacian (w : Euclid3 → ℂ))
          (cocompact Euclid3) (𝓝 0) ∧
        (∀ x : Euclid3, (coordLaplacian (gaussianOrbitals2 a) ⋆ℂ (w : Euclid3 → ℂ)) x =
          (gaussianOrbitals2 a ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) x)) := by
  let p0 : Euclid3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : Euclid3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p2 : Euclid3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hnorm_cd : ContDiff ℝ ⊤ (fun x : Euclid3 ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : Euclid3 ↦ ‖x‖ ^ 2) = fun x : Euclid3 ↦
        (p0 x) ^ 2 + (p1 x) ^ 2 + (p2 x) ^ 2 := funext euclid3_norm_sq
    rw [heq]
    exact ((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).add (p2.contDiff.pow 2)
  have hexp_cd : ContDiff ℝ ⊤ (fun x : Euclid3 ↦ Real.exp (-‖x‖ ^ 2)) :=
    Real.contDiff_exp.comp hnorm_cd.neg
  have h0_cd : ContDiff ℝ ⊤ gaussianOrbital0 :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hexp_cd)
  have h1_cd : ContDiff ℝ ⊤ gaussianOrbital1 :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul coord0CLM.contDiff).mul hexp_cd))
  have h0 := schwartzMap_admissible gaussianOrbital0Schwartz
  have h1 := schwartzMap_admissible gaussianOrbital1Schwartz
  have h0_2b := schwartzMap_satisfies_thm2b isIsolatedPointSet_empty
    (fun j x _ ↦ h0.2.2.2.1 j x) h0.2.1 h0.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1 w
  have h1_2b := schwartzMap_satisfies_thm2b isIsolatedPointSet_empty
    (fun j x _ ↦ h1.2.2.2.1 j x) h1.2.1 h1.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 w
  rw [coe_gaussianOrbital0Schwartz] at h0 h0_2b; rw [coe_gaussianOrbital1Schwartz] at h1 h1_2b
  simp only [Fin.forall_fin_two, gaussianOrbitals2_zero, gaussianOrbitals2_one]
  exact ⟨⟨h0_cd, h1_cd⟩, ⟨h0.1, h1.1⟩, ⟨h0.2.1, h1.2.1⟩, ⟨h0.2.2.1, h1.2.2.1⟩,
    ⟨fun j x _ ↦ h0.2.2.2.1 j x, fun j x _ ↦ h1.2.2.2.1 j x⟩,
    ⟨h0.2.2.2.2.1, h1.2.2.2.2.1⟩, ⟨h0.2.2.2.2.2.1, h1.2.2.2.2.2.1⟩, ⟨h0_2b, h1_2b⟩⟩

end GaussianWitness

section Erratum1_ReducedEqFactorTwo

/-- Any closed-shell solution to the Hartree–Fock equations with at least one nonzero eigenvalue
`ε a ≠ 0` falsifies the literal unscaled reduced equation missing the factor `2` on `ε a`. -/
theorem not_isPaperReducedHartreeFockEq_of_isHartreeFockEq {n : ℕ} {Z : Fin n → ℝ}
    {ξ : Fin n → Euclid3} {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε) (hε : ∃ a : Fin n, ε a ≠ 0) :
    ¬ IsPaperReducedHartreeFockEq Z ξ ψ ε := by
  intro hpaper; obtain ⟨a, ha⟩ := hε
  rw [isPaperReducedHartreeFockEq_def] at hpaper
  have hred := (isHartreeFockEq_iff_isReducedHartreeFockEq Z ξ ψ ε).1 hhf
  have hzero_on : ∀ x ∈ nonsingularSet ξ, ψ a x = 0 := fun x hx ↦ by
    have h1 := (isReducedHartreeFockEq_iff Z ξ ψ ε).1 hred a x hx
    have h2 := hpaper a x hx
    have hdiff : (ε a : ℂ) * ψ a x = 0 := by
      calc (ε a : ℂ) * ψ a x
          = ((coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - (ε a : ℂ)) * ψ a x -
                2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x) -
              ((coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - 2 * (ε a : ℂ)) * ψ a x -
                2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x) := by ring
        _ = coordLaplacian (ψ a) x - coordLaplacian (ψ a) x := by rw [← h2, ← h1]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr ha)
  have hae : (fun x : Euclid3 ↦ ‖ψ a x‖ ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [ae_mem_nonsingularSet ξ] with x hx; simp [hzero_on x hx]
  have hint : ∫ x : Euclid3, ‖ψ a x‖ ^ 2 = 0 := by
    rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero]
  linarith [integral_norm_sq_eq_one_of_isClosedShellOrbitals hψ a]

/-- Explicit discrepancy on `gaussianOrbitals2` with `ε = ![-1, -2]` at `x = dirVec 0`: the
repaired `-2 * ε a` expression differs from the literal `-ε a` expression. -/
theorem eq2_discrepancy_gaussianOrbitals2 :
    let Z : Fin 2 → ℝ := fun _ ↦ 1
    let ξ : Fin 2 → Euclid3 := ![0, dirVec 1]
    let ε : Fin 2 → ℝ := ![(-1 : ℝ), (-2 : ℝ)]
    let x : Euclid3 := dirVec 0
    x ∈ nonsingularSet ξ ∧
      ((coulombPotential gaussianOrbitals2 x - (nuclearPotential Z ξ x : ℂ) - 2 * (ε 0 : ℂ)) *
          gaussianOrbitals2 0 x -
        2 * ∑ c : Fin 2, exchangeKernel gaussianOrbitals2 0 c x * gaussianOrbitals2 c x) ≠
      ((coulombPotential gaussianOrbitals2 x - (nuclearPotential Z ξ x : ℂ) - (ε 0 : ℂ)) *
          gaussianOrbitals2 0 x -
        2 * ∑ c : Fin 2, exchangeKernel gaussianOrbitals2 0 c x * gaussianOrbitals2 c x) := by
  intro Z ξ ε x
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩; fin_cases j
    · have hnorm : ‖dirVec (0 : Fin 3)‖ = 1 := norm_dirVec 0
      change (0 : Euclid3) = dirVec 0 at hj; rw [← hj, norm_zero] at hnorm; norm_num at hnorm
    · have hcoord := congrArg (fun v : Euclid3 ↦ v 0) hj
      change (dirVec 1 : Euclid3) 0 = (dirVec 0) 0 at hcoord
      rw [dirVec_apply, dirVec_apply] at hcoord; norm_num at hcoord
  · intro heq
    have hmul : (ε 0 : ℂ) * gaussianOrbitals2 0 x = 0 := by linear_combination -heq
    have hψ0 := (mul_eq_zero.mp hmul).resolve_left (by simp [ε])
    simp only [gaussianOrbitals2_zero, gaussianOrbital0_apply, Complex.ofReal_eq_zero] at hψ0
    exact (mul_pos (Real.rpow_pos_of_pos (div_pos two_pos Real.pi_pos) _)
      (Real.exp_pos _)).ne' hψ0

end Erratum1_ReducedEqFactorTwo

section Erratum2_DecayWithoutL1

/-- Inverse-quadratic orbital `ψ(x) = π⁻¹ (1 + ‖x‖²)⁻¹`: closed-shell normalized in `L²(ℝ³)`,
continuous, bounded by `1`, vanishing at infinity, yet neither `ψ` nor `h₀ ψ` lies in `L¹(ℝ³)`. -/
def invOneAddNormSqOrbital (x : Euclid3) : ℂ := ((Real.pi⁻¹ * (1 + ‖x‖ ^ 2)⁻¹ : ℝ) : ℂ)

theorem invOneAddNormSqOrbital_def :
    invOneAddNormSqOrbital = fun x : Euclid3 ↦ ((Real.pi⁻¹ * (1 + ‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) := (rfl)

@[simp]
theorem invOneAddNormSqOrbital_apply (x : Euclid3) :
    invOneAddNormSqOrbital x = ((Real.pi⁻¹ * (1 + ‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) := (rfl)

private lemma integral_one_add_norm_sq_neg_two :
    ∫ x : Euclid3, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = Real.pi ^ 2 := by
  have h := TauCeti.integral_rpow_neg_one_add_norm_sq (V := Euclid3) (r := 4)
    (by rw [finrank_euclid3]; norm_num)
  rw [finrank_euclid3, show (-(4 : ℝ) / 2) = -2 by norm_num,
    show ((4 : ℝ) - ((3 : ℕ) : ℝ)) / 2 = 1 / 2 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num,
    Real.Gamma_one_half_eq, show Real.Gamma (2 : ℝ) = 1 by simp, div_one,
    Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos] at h
  exact h.trans (by norm_num)

/-- `invOneAddNormSqOrbital` satisfies `IsClosedShellOrbitals` (`n = 1`). -/
theorem isClosedShellOrbitals_invOneAddNormSqOrbital :
    IsClosedShellOrbitals (fun _ : Fin 1 ↦ invOneAddNormSqOrbital) := by
  rw [isClosedShellOrbitals_iff]
  have hcont : Continuous invOneAddNormSqOrbital := Complex.continuous_ofReal.comp
    (continuous_const.mul (Continuous.inv₀ (continuous_const.add (continuous_norm.pow 2))
      fun _ ↦ by positivity))
  have hbd : ∀ x : Euclid3, ‖invOneAddNormSqOrbital x‖ ≤ 1 := fun x ↦ by
    rw [invOneAddNormSqOrbital_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])) (by positivity) zero_le_one).trans_eq
      (mul_one 1)
  have hint_pow : Integrable (fun x : Euclid3 ↦ (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := Euclid3) (μ := volume) (r := 4)
      (by rw [finrank_euclid3]; norm_num)).congr (.of_forall fun x ↦ by dsimp only; norm_num)
  have hsq_eq : ∀ x : Euclid3, ‖invOneAddNormSqOrbital x‖ ^ 2 =
      Real.pi⁻¹ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := fun x ↦ by
    rw [invOneAddNormSqOrbital_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← inv_pow]
  have hmem2 : MemLp invOneAddNormSqOrbital 2 volume :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 <|
      (hint_pow.const_mul (Real.pi⁻¹ ^ 2)).congr (.of_forall fun x ↦ (hsq_eq x).symm)
  refine ⟨fun _ ↦ hcont, fun _ ↦ hbd, fun _ ↦ hmem2, fun a b ↦ ?_⟩
  rw [Subsingleton.elim a b]; simp only [ite_true, integral_star_self_sq hmem2]
  simp_rw [hsq_eq]
  rw [integral_const_mul, integral_one_add_norm_sq_neg_two, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero), Complex.ofReal_one]

/-- `invOneAddNormSqOrbital x → 0` as `‖x‖ → ∞`. -/
theorem tendsto_cocompact_invOneAddNormSqOrbital :
    Tendsto invOneAddNormSqOrbital (cocompact Euclid3) (𝓝 0) := by
  have hden : Tendsto (fun x : Euclid3 ↦ (1 : ℝ) + ‖x‖ ^ 2) (cocompact Euclid3) atTop :=
    tendsto_atTop_add_const_left (cocompact Euclid3) (1 : ℝ)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (by simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden))

/-- Vanishing at infinity together with `IsClosedShellOrbitals` does not imply `L¹(ℝ³)`
integrability: `invOneAddNormSqOrbital` is a closed-shell counterexample. -/
theorem not_memLp_one_invOneAddNormSqOrbital : ¬ MemLp invOneAddNormSqOrbital 1 volume := by
  intro hmem
  have hint_rpow : IntegrableOn (fun x : Euclid3 ↦ (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2)) Set.univ
      volume := by
    refine ((memLp_one_iff_integrable.mp hmem).norm.const_mul Real.pi).integrableOn.congr_fun
      (fun x _ ↦ ?_) MeasurableSet.univ
    dsimp only
    rw [invOneAddNormSqOrbital_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul,
      show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  exact TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq (V := Euclid3) volume (r := 2)
    (by rw [finrank_euclid3]; norm_num) isOpen_univ (fun _ _ _ _ ↦ trivial)
    (ξ := dirVec 0) trivial (fun h0 ↦ by
      have hn := norm_dirVec 0; rw [h0, norm_zero] at hn; norm_num at hn) hint_rpow

/-- Moreover, `(coulombKernelShift 0 * invOneAddNormSqOrbital)` also fails to belong to `L¹(ℝ³)`. -/
theorem not_memLp_one_coulombKernelShift_mul_invOneAddNormSqOrbital :
    ¬ MemLp (fun x : Euclid3 ↦ (coulombKernelShift 0 x : ℂ) * invOneAddNormSqOrbital x)
        1 volume := by
  intro hmem
  have hint := (memLp_one_iff_integrable.mp hmem).integrableOn (s := (closedBall (0 : Euclid3) 1)ᶜ)
  have hcompl : IntegrableOn (fun x : Euclid3 ↦ ‖x‖ ^ (-3 : ℝ)) (closedBall (0 : Euclid3) 1)ᶜ
      volume := by
    refine (hint.norm.const_mul (2 * Real.pi)).mono'
      ((continuous_norm.measurable.pow_const (-3 : ℝ)).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hinv : (2 * ‖x‖ ^ 2)⁻¹ ≤ (1 + ‖x‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    have hpow : ‖x‖ ^ (-3 : ℝ) = ‖x‖⁻¹ * (‖x‖ ^ 2)⁻¹ := by
      rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
      field_simp [hx_pos.ne']
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), hpow, norm_mul,
      coulombKernelShift_def, sub_zero, coulombKernel_def, invOneAddNormSqOrbital_apply,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      Real.norm_of_nonneg (by positivity)]
    calc ‖x‖⁻¹ * (‖x‖ ^ 2)⁻¹ = (2 * Real.pi) * (‖x‖⁻¹ * (Real.pi⁻¹ * (2 * ‖x‖ ^ 2)⁻¹)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (2 * Real.pi) * (‖x‖⁻¹ * (Real.pi⁻¹ * (1 + ‖x‖ ^ 2)⁻¹)) := by gcongr
  have hiff := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := Euclid3) (mu := volume)
    (s := -3) one_pos).mp hcompl
  rw [finrank_euclid3] at hiff; norm_num at hiff

end Erratum2_DecayWithoutL1

section Erratum3_CauchySchwarzEq4

/-- Narrow `L²`-normalized radial Gaussian `ψ(x) = (100/π)^{3/4} exp(-50 ‖x‖²)` violating
`‖ψ x‖ ≤ 1` (`ψ 0 > 1`), showing that `L²`-normalization alone does not give the `4π + 1` bound. -/
def spikeNormalized50 (x : Euclid3) : ℂ :=
  (((100 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-50 * ‖x‖ ^ 2) : ℝ) : ℂ)

theorem spikeNormalized50_def :
    spikeNormalized50 = fun x : Euclid3 ↦
      (((100 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-50 * ‖x‖ ^ 2) : ℝ) : ℂ) := (rfl)

@[simp]
theorem spikeNormalized50_apply (x : Euclid3) :
    spikeNormalized50 x =
      (((100 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-50 * ‖x‖ ^ 2) : ℝ) : ℂ) := (rfl)

private def spikeNormalized50Schwartz : 𝓢(Euclid3, ℂ) :=
  radialGaussianSchwartz ((100 / Real.pi) ^ (3 / 4 : ℝ)) 50 (by norm_num)

private lemma coe_spikeNormalized50Schwartz :
    (spikeNormalized50Schwartz : Euclid3 → ℂ) = spikeNormalized50 := by
  dsimp only [spikeNormalized50Schwartz]; rw [coe_radialGaussianSchwartz, spikeNormalized50_def]

/-- `spikeNormalized50` is continuous, in `L²(ℝ³)`, and satisfies `∫ ‖ψ‖² = 1`, while
`h₀ ψ ∈ L²(ℝ³)`. -/
theorem spikeNormalized50_l2_and_coulomb_memLp :
    Continuous spikeNormalized50 ∧
      MemLp spikeNormalized50 2 volume ∧
      ∫ x : Euclid3, ‖spikeNormalized50 x‖ ^ 2 = 1 ∧
      MemLp (fun s : Euclid3 ↦ (coulombKernelShift 0 s : ℂ) * spikeNormalized50 s) 2 volume := by
  have hcont : Continuous spikeNormalized50 :=
    coe_spikeNormalized50Schwartz ▸ spikeNormalized50Schwartz.continuous
  have hmem2 : MemLp spikeNormalized50 2 volume :=
    coe_spikeNormalized50Schwartz ▸ spikeNormalized50Schwartz.memLp 2 volume
  have hsq : ∫ x : Euclid3, ‖spikeNormalized50 x‖ ^ 2 = 1 := by
    simpa [spikeNormalized50_def, show (2 : ℝ) * 50 = 100 by norm_num] using
      integral_radialGaussian_sq (by norm_num : (0 : ℝ) < 50)
  refine ⟨hcont, hmem2, hsq, ?_⟩
  let C : ℝ := (100 / Real.pi) ^ (3 / 4 : ℝ)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _
  let ψ_scaled : Euclid3 → ℂ := fun x ↦ (C⁻¹ : ℂ) * spikeNormalized50 x
  have hbd : ∀ x : Euclid3, ‖ψ_scaled x‖ ≤ 1 := fun x ↦ by
    rw [norm_mul, spikeNormalized50_apply, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hC_pos.le, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      inv_mul_cancel₀ hC_pos.ne', one_mul]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  have hkm : MemLp (fun s ↦ (C : ℂ) * ((coulombKernelShift 0 s : ℂ) * ψ_scaled s)) 2 volume :=
    MemLp.const_mul (memLp_two_coulombKernelShift_mul hbd (hmem2.const_mul (C⁻¹ : ℂ)) 0) (C : ℂ)
  have heq : (fun s : Euclid3 ↦ (C : ℂ) * ((coulombKernelShift 0 s : ℂ) * ψ_scaled s)) =
      fun s : Euclid3 ↦ (coulombKernelShift 0 s : ℂ) * spikeNormalized50 s := by
    ext s; dsimp only [ψ_scaled]; field_simp [Complex.ofReal_ne_zero.mpr hC_pos.ne']
  exact heq ▸ hkm

/-- Explicit counterexample to applying Cauchy–Schwarz without `‖ψ x‖ ≤ 1`: `∫_{B(0, 1)} h₀² ‖ψ‖²`
strictly exceeds both the `4π + 1` global bound and `(∫_{B(0, 1)} h₀²) * (∫_{B(0, 1)} ‖ψ‖²)`. -/
theorem eq4_cauchySchwarz_counterexample :
    (∫ s in ball (0 : Euclid3) 1, (coulombKernelShift 0 s) ^ 2) *
        (∫ s in ball (0 : Euclid3) 1, ‖spikeNormalized50 s‖ ^ 2) <
      ∫ s in ball (0 : Euclid3) 1,
        ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2 ∧
    4 * Real.pi + 1 < ∫ s : Euclid3, ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2 := by
  have hmem := spikeNormalized50_l2_and_coulomb_memLp
  have hsq_ker_int := integrable_norm_sq_of_memLp2 hmem.2.2.2
  have hsq_ψ_int := integrable_norm_sq_of_memLp2 hmem.2.1
  let r₀ : ℝ := 1 / 10
  let c₀ : ℝ := 100 * (100 / Real.pi) ^ (3 / 2 : ℝ) * (Real.exp 1)⁻¹
  have hlower_ae : ∀ᵐ s ∂(volume.restrict (ball (0 : Euclid3) r₀)),
      c₀ ≤ ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2 := by
    have h0_null : (volume.restrict (ball (0 : Euclid3) r₀)) ({0} : Set Euclid3) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) bot_le
    filter_upwards [ae_restrict_mem measurableSet_ball, compl_mem_ae_iff.mpr h0_null] with s hs hs0
    rw [mem_ball, dist_zero_right] at hs
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hker_gt : 10 ≤ coulombKernelShift 0 s := by
      rw [coulombKernelShift_def, sub_zero, coulombKernel_def, ← one_div]
      exact (le_div_iff₀ hs_pos).mpr (by dsimp only [r₀] at hs; linarith)
    have hexp_ge : (Real.exp 1)⁻¹ ≤ Real.exp (-100 * ‖s‖ ^ 2) := by
      rw [← Real.exp_neg]
      have hsq : ‖s‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs.le 2
      exact Real.exp_le_exp.mpr (by linarith)
    have hc_eq : (100 / Real.pi) ^ (3 / 2 : ℝ) = ((100 / Real.pi) ^ (3 / 4 : ℝ)) ^ 2 := by
      rw [sq, ← Real.rpow_add (by positivity)]; norm_num
    rw [norm_mul, spikeNormalized50_apply, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      sq (Real.exp _), ← Real.exp_add, show -50 * ‖s‖ ^ 2 + -50 * ‖s‖ ^ 2 = -100 * ‖s‖ ^ 2 by ring]
    have h1 : 10 ^ 2 ≤ coulombKernelShift 0 s ^ 2 := pow_le_pow_left₀ (by norm_num) hker_gt 2
    calc c₀ = 10 ^ 2 * (((100 / Real.pi) ^ (3 / 4 : ℝ)) ^ 2 * (Real.exp 1)⁻¹) := by
          rw [← hc_eq]; dsimp only [c₀]; ring
      _ ≤ coulombKernelShift 0 s ^ 2 *
            (((100 / Real.pi) ^ (3 / 4 : ℝ)) ^ 2 * Real.exp (-100 * ‖s‖ ^ 2)) := by gcongr
  have hvol_r0 : volume.real (ball (0 : Euclid3) r₀) = 4 * Real.pi / 3000 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    norm_num [r₀]; ring
  have hball_r0_ge : 400 / (3 * Real.sqrt Real.pi * Real.exp 1) ≤
      ∫ s in ball (0 : Euclid3) r₀, ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2 := by
    have hmono := setIntegral_mono_ae_restrict
      (integrableOn_const (hs := measure_ball_lt_top.ne)) hsq_ker_int.integrableOn hlower_ae
    rw [setIntegral_const, smul_eq_mul, hvol_r0] at hmono
    have h1000 : (100 / Real.pi) ^ (3 / 2 : ℝ) = 1000 * Real.pi ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr Real.pi_pos.le),
        Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le,
        show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpi_half : Real.pi * Real.pi ^ (-(3 / 2 : ℝ)) = (Real.sqrt Real.pi)⁻¹ := by
      calc Real.pi * Real.pi ^ (-(3 / 2 : ℝ))
          = Real.pi ^ (1 : ℝ) * Real.pi ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = Real.pi ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add Real.pi_pos _ _).symm
        _ = Real.pi ^ (-(1 / 2 : ℝ)) := by norm_num
        _ = (Real.sqrt Real.pi)⁻¹ := by rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    have hrhs : (4 * Real.pi / 3000) * c₀ = 400 / (3 * Real.sqrt Real.pi * Real.exp 1) := by
      dsimp only [c₀]; rw [h1000]
      calc (4 * Real.pi / 3000) * (100 * (1000 * Real.pi ^ (-(3 / 2 : ℝ))) * (Real.exp 1)⁻¹)
          = (400 / 3) * (Real.pi * Real.pi ^ (-(3 / 2 : ℝ))) * (Real.exp 1)⁻¹ := by ring
        _ = 400 / (3 * Real.sqrt Real.pi * Real.exp 1) := by rw [hpi_half]; ring
    exact hrhs ▸ hmono
  have hnum_gt : 22 < 400 / (3 * Real.sqrt Real.pi * Real.exp 1) := by
    have hsqrt_lt : Real.sqrt Real.pi < 2 :=
      Real.sqrt_sq zero_le_two ▸ Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
    have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hprod_lt : Real.sqrt Real.pi * Real.exp 1 < 6 := by nlinarith [Real.sqrt_nonneg Real.pi]
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hball1_gt : 22 < ∫ s in ball (0 : Euclid3) 1,
      ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2 := by
    have hsub : ball (0 : Euclid3) r₀ ≤ᵐ[volume] ball (0 : Euclid3) 1 :=
      Filter.Eventually.of_forall fun s (hs : s ∈ ball (0 : Euclid3) r₀) ↦
        ball_subset_ball (by norm_num [r₀]) hs
    have hmono : (∫ s in ball (0 : Euclid3) r₀,
        ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2) ≤
        ∫ s in ball (0 : Euclid3) 1,
          ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2 :=
      setIntegral_mono_set hsq_ker_int.integrableOn (.of_forall fun _ ↦ sq_nonneg _) hsub
    linarith
  have hfull_gt : 22 < ∫ s : Euclid3, ‖(coulombKernelShift 0 s : ℂ) * spikeNormalized50 s‖ ^ 2 :=
    lt_of_lt_of_le hball1_gt (setIntegral_le_integral hsq_ker_int (.of_forall fun _ ↦ sq_nonneg _))
  have hcs_lhs_lt :
      (∫ s in ball (0 : Euclid3) 1, (coulombKernelShift 0 s) ^ 2) *
          (∫ s in ball (0 : Euclid3) 1, ‖spikeNormalized50 s‖ ^ 2) < 4 * Real.pi + 1 := by
    have hker1 : ∫ s in ball (0 : Euclid3) 1, (coulombKernelShift 0 s) ^ 2 = 4 * Real.pi := by
      have heq : EqOn (fun s : Euclid3 ↦ (coulombKernelShift 0 s) ^ 2)
          (fun s : Euclid3 ↦ (coulombKernel s) ^ 2) (ball 0 1) := fun s _ ↦ by
        simp [coulombKernelShift_def]
      rw [setIntegral_congr_fun measurableSet_ball heq, integral_sq_coulombKernel_ball_one]
    have hpsi1 : ∫ s in ball (0 : Euclid3) 1, ‖spikeNormalized50 s‖ ^ 2 ≤ 1 :=
      (setIntegral_le_integral hsq_ψ_int (.of_forall fun _ ↦ sq_nonneg _)).trans_eq hmem.2.2.1
    rw [hker1]; nlinarith [Real.pi_pos]
  exact ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_lt_four]⟩

end Erratum3_CauchySchwarzEq4

section Erratum4_ExchangeIndices

/-- Approximate exchange kernel with swapped conjugation order `star (T a s) * T c s` instead of
`star (T c s) * T a s`. -/
def approxExchangeKernelPaper {n : ℕ} (T : Fin n → Euclid3 → ℂ) (a c : Fin n)
    (x : Euclid3) : ℂ :=
  ((fun s : Euclid3 ↦ star (T a s) * T c s) ⋆[ContinuousLinearMap.mul ℝ ℂ]
    (fun s : Euclid3 ↦ (coulombKernel s : ℂ))) x

theorem approxExchangeKernelPaper_def {n : ℕ} (T : Fin n → Euclid3 → ℂ) (a c : Fin n) :
    approxExchangeKernelPaper T a c = fun x : Euclid3 ↦
      ∫ s : Euclid3, star (T a s) * T c s * (coulombKernel (x - s) : ℂ) := (rfl)

@[simp]
theorem approxExchangeKernelPaper_apply {n : ℕ} (T : Fin n → Euclid3 → ℂ) (a c : Fin n)
    (x : Euclid3) :
    approxExchangeKernelPaper T a c x =
      ∫ s : Euclid3, star (T a s) * T c s * (coulombKernel (x - s) : ℂ) := (rfl)

/-- Complex two-orbital closed-shell witness `![gaussianOrbital0, I * gaussianOrbital1]`. -/
def complexGaussianOrbitals2 : Fin 2 → Euclid3 → ℂ :=
  ![gaussianOrbital0, fun x ↦ Complex.I * gaussianOrbital1 x]

theorem complexGaussianOrbitals2_def :
    complexGaussianOrbitals2 = ![gaussianOrbital0, fun x ↦ Complex.I * gaussianOrbital1 x] := (rfl)

@[simp]
theorem complexGaussianOrbitals2_zero : complexGaussianOrbitals2 0 = gaussianOrbital0 := (rfl)

@[simp]
theorem complexGaussianOrbitals2_one :
    complexGaussianOrbitals2 1 = fun x ↦ Complex.I * gaussianOrbital1 x := (rfl)

/-- `complexGaussianOrbitals2` satisfies `IsClosedShellOrbitals`. -/
theorem isClosedShellOrbitals_complexGaussianOrbitals2 :
    IsClosedShellOrbitals complexGaussianOrbitals2 := by
  have h2 := (isClosedShellOrbitals_iff gaussianOrbitals2).1 isClosedShellOrbitals_gaussianOrbitals2
  rw [isClosedShellOrbitals_iff]
  simp only [Fin.forall_fin_two, complexGaussianOrbitals2_zero, complexGaussianOrbitals2_one]
  refine ⟨⟨h2.1 0, continuous_const.mul (h2.1 1)⟩,
    ⟨h2.2.1 0, fun x ↦ by simpa [norm_mul, Complex.norm_I] using h2.2.1 1 x⟩,
    ⟨h2.2.2.1 0, (h2.2.2.1 1).const_mul Complex.I⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · simpa using h2.2.2.2 0 0
  · split_ifs with h; · exact absurd h (by decide)
    have heq : (fun x : Euclid3 ↦ star (gaussianOrbital0 x) * (Complex.I * gaussianOrbital1 x)) =
        fun x ↦ Complex.I * (star (gaussianOrbital0 x) * gaussianOrbital1 x) := by ext x; ring
    rw [heq, integral_const_mul, integral_star_gaussianOrbital0_mul_gaussianOrbital1, mul_zero]
  · split_ifs with h; · exact absurd h (by decide)
    have heq : (fun x : Euclid3 ↦ star (Complex.I * gaussianOrbital1 x) * gaussianOrbital0 x) =
        fun x ↦ (-Complex.I) * (star (gaussianOrbital1 x) * gaussianOrbital0 x) := by
      ext x; simp only [Complex.star_def, map_mul, Complex.conj_I]; ring
    rw [heq, integral_const_mul, integral_star_gaussianOrbital1_mul_gaussianOrbital0, mul_zero]
  · simp only [ite_true]
    have heq : (fun x : Euclid3 ↦
        star (Complex.I * gaussianOrbital1 x) * (Complex.I * gaussianOrbital1 x)) =
        fun x ↦ star (gaussianOrbital1 x) * gaussianOrbital1 x := by
      ext x; simp only [Complex.star_def, map_mul, Complex.conj_I]
      calc (-Complex.I * (starRingEnd ℂ) (gaussianOrbital1 x)) * (Complex.I * gaussianOrbital1 x)
          = -(Complex.I * Complex.I) *
              ((starRingEnd ℂ) (gaussianOrbital1 x) * gaussianOrbital1 x) := by ring
        _ = (starRingEnd ℂ) (gaussianOrbital1 x) * gaussianOrbital1 x := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
    rw [heq]; simpa using h2.2.2.2 1 1

/-- On `complexGaussianOrbitals2` at `a = 0, c = 1, x = dirVec 0`, `approxExchangeKernelPaper`
differs from `exchangeKernel` because the conjugated and unconjugated factors are swapped. -/
theorem exchangeKernel_swap_discrepancy :
    approxExchangeKernelPaper complexGaussianOrbitals2 0 1 (dirVec 0) ≠
      exchangeKernel complexGaussianOrbitals2 0 1 (dirVec 0) := by
  let g : Euclid3 → ℝ := fun s ↦
    2 * (2 / Real.pi) ^ (3 / 2 : ℝ) * s 0 * Real.exp (-2 * ‖s‖ ^ 2) * coulombKernel (dirVec 0 - s)
  have hint_c : Integrable (fun s : Euclid3 ↦
      star (gaussianOrbital0 s) * gaussianOrbital1 s * (coulombKernel (dirVec 0 - s) : ℂ))
      volume := by
    simpa using integrable_exchangeKernel_integrand
      isClosedShellOrbitals_gaussianOrbitals2 1 0 (dirVec 0)
  have hg_eq_c : (fun s : Euclid3 ↦
      star (gaussianOrbital0 s) * gaussianOrbital1 s * (coulombKernel (dirVec 0 - s) : ℂ)) =
      fun s ↦ Complex.ofRealCLM (g s) := by
    ext s
    have hc : ((2 / Real.pi) ^ (3 / 4 : ℝ)) * ((2 / Real.pi) ^ (3 / 4 : ℝ)) =
        (2 / Real.pi) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hexp : Real.exp (-‖s‖ ^ 2) * Real.exp (-‖s‖ ^ 2) = Real.exp (-2 * ‖s‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [gaussianOrbital0_apply, gaussianOrbital1_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.ofRealCLM_apply, g]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    calc (2 / Real.pi) ^ (3 / 4 : ℝ) * Real.exp (-‖s‖ ^ 2) *
          (2 * (2 / Real.pi) ^ (3 / 4 : ℝ) * s 0 * Real.exp (-‖s‖ ^ 2)) *
          coulombKernel (dirVec 0 - s)
        = 2 * ((2 / Real.pi) ^ (3 / 4 : ℝ) * (2 / Real.pi) ^ (3 / 4 : ℝ)) * s 0 *
            (Real.exp (-‖s‖ ^ 2) * Real.exp (-‖s‖ ^ 2)) * coulombKernel (dirVec 0 - s) := by ring
      _ = 2 * (2 / Real.pi) ^ (3 / 2 : ℝ) * s 0 * Real.exp (-2 * ‖s‖ ^ 2) *
            coulombKernel (dirVec 0 - s) := by rw [hc, hexp]
  have hint_g : Integrable g volume := by
    refine (Complex.reCLM.integrable_comp hint_c).congr (.of_forall fun s ↦ ?_)
    have hs := congrFun hg_eq_c s; dsimp only at hs ⊢
    rw [hs, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
  have hpap_eq : approxExchangeKernelPaper complexGaussianOrbitals2 0 1 (dirVec 0) =
      Complex.I * ((∫ s : Euclid3, g s : ℝ) : ℂ) := by
    rw [approxExchangeKernelPaper_apply]
    have hmul_eq : (fun s : Euclid3 ↦ star (complexGaussianOrbitals2 0 s) *
        complexGaussianOrbitals2 1 s * (coulombKernel (dirVec 0 - s) : ℂ)) =
        fun s ↦ Complex.I * (Complex.ofRealCLM (g s)) := by
      ext s; rw [← congrFun hg_eq_c s]
      simp only [complexGaussianOrbitals2_zero, complexGaussianOrbitals2_one]; ring
    rw [hmul_eq, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_g,
      Complex.ofRealCLM_apply]
  have hex_eq : exchangeKernel complexGaussianOrbitals2 0 1 (dirVec 0) =
      (-Complex.I) * ((∫ s : Euclid3, g s : ℝ) : ℂ) := by
    rw [exchangeKernel_def]
    have hmul_eq : (fun s : Euclid3 ↦ star (complexGaussianOrbitals2 1 s) *
        complexGaussianOrbitals2 0 s * (coulombKernel (dirVec 0 - s) : ℂ)) =
        fun s ↦ (-Complex.I) * (Complex.ofRealCLM (g s)) := by
      ext s; rw [← congrFun hg_eq_c s]
      simp only [complexGaussianOrbitals2_zero, complexGaussianOrbitals2_one, Complex.star_def,
        map_mul, Complex.conj_I, gaussianOrbital0_apply, gaussianOrbital1_apply,
        Complex.conj_ofReal]; ring
    rw [hmul_eq, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_g,
      Complex.ofRealCLM_apply]
  let σ : Euclid3 ≃ₗᵢ[ℝ] Euclid3 := {
    toFun := fun s ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then -s 0 else s j)
    invFun := fun s ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then -s 0 else s j)
    left_inv := fun s ↦ by ext j; fin_cases j <;> simp
    right_inv := fun s ↦ by ext j; fin_cases j <;> simp
    map_add' := fun x y ↦ by ext j; fin_cases j <;> simp; ring
    map_smul' := fun r x ↦ by ext j; fin_cases j <;> simp
    norm_map' := fun s ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), euclid3_norm_sq, euclid3_norm_sq]; norm_num }
  have hσ_mp : MeasurePreserving σ volume volume := σ.measurePreserving
  have hσ_int : ∫ s : Euclid3, g (σ s) = ∫ s : Euclid3, g s :=
    hσ_mp.integral_comp σ.toHomeomorph.measurableEmbedding g
  have hint_gσ : Integrable (fun s : Euclid3 ↦ g (σ s)) volume :=
    (hσ_mp.integrable_comp_emb σ.toHomeomorph.measurableEmbedding).mpr hint_g
  have hσ_apply0 : ∀ s : Euclid3, (σ s) 0 = -s 0 := fun s ↦ by simp [σ]
  have hσ_norm : ∀ s : Euclid3, ‖σ s‖ = ‖s‖ := fun s ↦ σ.norm_map s
  have hnorm_diff : ∀ s : Euclid3, ‖dirVec 0 - σ s‖ ^ 2 - ‖dirVec 0 - s‖ ^ 2 = 4 * s 0 :=
    fun s ↦ by
      simp only [euclid3_norm_sq, PiLp.sub_apply, dirVec_apply, σ, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; norm_num; ring
  have hsum_eq : ∀ s : Euclid3, g s + g (σ s) =
      2 * (2 / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-2 * ‖s‖ ^ 2) *
        (s 0 * (coulombKernel (dirVec 0 - s) - coulombKernel (dirVec 0 - σ s))) := fun s ↦ by
    dsimp only [g]; rw [hσ_apply0, hσ_norm]; ring
  have hsum_nonneg : ∀ᵐ s : Euclid3, 0 ≤ g s + g (σ s) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (dirVec 0)),
      compl_mem_ae_iff.mpr (measure_singleton (-(dirVec 0)))] with s hs1 hs2
    have hs1' : s ≠ dirVec 0 := by simpa using hs1
    have hs_ne1 : dirVec 0 - s ≠ 0 := sub_ne_zero.mpr hs1'.symm
    have hs_ne2 : dirVec 0 - σ s ≠ 0 := sub_ne_zero.mpr fun h ↦ hs2 <| by
      ext j; have hj := congrArg (fun v : Euclid3 ↦ v j) h
      fin_cases j <;> simp [σ, dirVec_apply] at hj ⊢ <;> linarith
    rw [hsum_eq s]; refine mul_nonneg (by positivity) ?_
    have hdiff := hnorm_diff s
    rcases lt_trichotomy (s 0) 0 with hlt | heq0 | hgt
    · have hk : coulombKernel (dirVec 0 - s) < coulombKernel (dirVec 0 - σ s) := by
        rw [coulombKernel_def, coulombKernel_def]
        exact inv_strictAnti₀ (norm_pos_iff.mpr hs_ne2) (by
          nlinarith [norm_nonneg (dirVec 0 - σ s), norm_nonneg (dirVec 0 - s)])
      exact mul_nonneg_of_nonpos_of_nonpos hlt.le (sub_nonpos.mpr hk.le)
    · simp [heq0]
    · have hk : coulombKernel (dirVec 0 - σ s) < coulombKernel (dirVec 0 - s) := by
        rw [coulombKernel_def, coulombKernel_def]
        exact inv_strictAnti₀ (norm_pos_iff.mpr hs_ne1) (by
          nlinarith [norm_nonneg (dirVec 0 - s), norm_nonneg (dirVec 0 - σ s)])
      exact mul_nonneg hgt.le (sub_nonneg.mpr hk.le)
  let B : Set Euclid3 := ball ((2 : ℕ) • dirVec 0) (1 / 2)
  let c₀ : ℝ := 2 * (2 / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-(25 / 2 : ℝ)) *
    ((3 / 2 : ℝ) * (24 / 105 : ℝ))
  have hB_lower : ∀ s ∈ B, c₀ ≤ g s + g (σ s) := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm] at hs
    have h2e : ‖(2 : ℕ) • dirVec 0‖ = 2 := by
      rw [two_smul, ← two_smul ℝ (dirVec 0), norm_smul, Real.norm_of_nonneg zero_le_two,
        norm_dirVec, mul_one]
    have hs_norm : ‖s‖ ≤ 5 / 2 := by
      have htri := norm_add_le (s - (2 : ℕ) • dirVec 0) ((2 : ℕ) • dirVec 0)
      rw [sub_add_cancel, h2e] at htri; linarith
    have hs0_lower : 3 / 2 ≤ s 0 := by
      have hp := PiLp.norm_apply_le (s - (2 : ℕ) • dirVec 0) 0
      have heq0 : (s - (2 : ℕ) • dirVec 0) 0 = s 0 - 2 := by
        simp only [PiLp.sub_apply, two_smul, PiLp.add_apply, dirVec_apply, ite_true]; ring
      rw [Real.norm_eq_abs, heq0] at hp; linarith [(abs_lt.mp (hp.trans_lt hs)).1]
    have ha_upper : ‖dirVec 0 - s‖ < 3 / 2 := by
      have hdiff : dirVec 0 - s = ((2 : ℕ) • dirVec 0 - s) - dirVec 0 := by rw [two_smul]; abel
      calc ‖dirVec 0 - s‖ = ‖((2 : ℕ) • dirVec 0 - s) - dirVec 0‖ := by rw [hdiff]
        _ ≤ ‖(2 : ℕ) • dirVec 0 - s‖ + ‖dirVec 0‖ := norm_sub_le _ _
        _ = ‖s - (2 : ℕ) • dirVec 0‖ + 1 := by rw [norm_sub_rev, norm_dirVec]
        _ < 3 / 2 := by linarith
    have hb_upper : ‖dirVec 0 - σ s‖ ≤ 7 / 2 := by
      calc ‖dirVec 0 - σ s‖ ≤ ‖dirVec 0‖ + ‖σ s‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ := by rw [norm_dirVec, hσ_norm]
        _ ≤ 7 / 2 := by linarith
    have ha_pos : 0 < ‖dirVec 0 - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := congrArg (fun v : Euclid3 ↦ v 0) h; simp [dirVec_apply] at this; linarith)
    have hb_pos : 0 < ‖dirVec 0 - σ s‖ := by
      have := hnorm_diff s; nlinarith [norm_nonneg (dirVec 0 - σ s)]
    have hk_diff : 24 / 105 ≤ coulombKernel (dirVec 0 - s) - coulombKernel (dirVec 0 - σ s) := by
      rw [coulombKernel_def, coulombKernel_def]
      have hid : ‖dirVec 0 - s‖⁻¹ - ‖dirVec 0 - σ s‖⁻¹ =
          (‖dirVec 0 - σ s‖ ^ 2 - ‖dirVec 0 - s‖ ^ 2) /
            (‖dirVec 0 - s‖ * ‖dirVec 0 - σ s‖ * (‖dirVec 0 - s‖ + ‖dirVec 0 - σ s‖)) := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hid, hnorm_diff s]
      have hden_le : ‖dirVec 0 - s‖ * ‖dirVec 0 - σ s‖ * (‖dirVec 0 - s‖ + ‖dirVec 0 - σ s‖) ≤
          (3 / 2 : ℝ) * (7 / 2 : ℝ) * 5 :=
        mul_le_mul (mul_le_mul ha_upper.le hb_upper (norm_nonneg _) (by positivity))
          (by linarith) (by positivity) (by positivity)
      calc (24 / 105 : ℝ) = 6 / ((3 / 2 : ℝ) * (7 / 2 : ℝ) * 5) := by norm_num
        _ ≤ (4 * s 0) / ((3 / 2 : ℝ) * (7 / 2 : ℝ) * 5) := by gcongr; linarith
        _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity) hden_le
    have hexp_ge : Real.exp (-(25 / 2 : ℝ)) ≤ Real.exp (-2 * ‖s‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hs_norm 2])
    rw [hsum_eq s]
    have hprod_ge : (3 / 2 : ℝ) * (24 / 105 : ℝ) ≤
        s 0 * (coulombKernel (dirVec 0 - s) - coulombKernel (dirVec 0 - σ s)) :=
      mul_le_mul hs0_lower hk_diff (by positivity) (by positivity)
    dsimp only [c₀]; gcongr
  have hint_sum := hint_g.add hint_gσ
  have hB_pos : 0 < volume.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hI_pos : 0 < ∫ s : Euclid3, g s := by
    have h1 : 0 < volume.real B * c₀ := mul_pos hB_pos (by positivity)
    have h2 : volume.real B * c₀ ≤ ∫ s in B, (g s + g (σ s)) := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hint_sum.integrableOn measurableSet_ball hB_lower
    have h3 : ∫ s in B, (g s + g (σ s)) ≤ ∫ s : Euclid3, (g s + g (σ s)) :=
      setIntegral_le_integral hint_sum hsum_nonneg
    have h4 : ∫ s : Euclid3, (g s + g (σ s)) = 2 * ∫ s : Euclid3, g s := by
      rw [integral_add hint_g hint_gσ, hσ_int, two_mul]
    linarith
  rw [hpap_eq, hex_eq]; intro heq
  have h2I : 2 * Complex.I * ((∫ s : Euclid3, g s : ℝ) : ℂ) = 0 := by linear_combination heq
  have hI0 := (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  exact hI_pos.ne' (Complex.ofReal_eq_zero.mp hI0)

end Erratum4_ExchangeIndices

section Erratum5_UnboundedLInfty

/-- Perturbed orbital sequence `T_ν(x) = ψ₀(x) + (ν + 1) exp(-(ν + 1)² ‖x‖²)` converging to `ψ₀`
in `L²(ℝ³)` (and hence giving uniform convergence `T_ν ⋆ℂ w → ψ₀ ⋆ℂ w` for `w ∈ L²`), yet
unbounded in `L^∞(ℝ³)`. -/
def spikeL2Approx (ν : ℕ) (x : Euclid3) : ℂ :=
  gaussianOrbital0 x + (((ν + 1 : ℝ) * Real.exp (-((ν + 1 : ℝ) ^ 2 * ‖x‖ ^ 2)) : ℝ) : ℂ)

theorem spikeL2Approx_def (ν : ℕ) :
    spikeL2Approx ν = fun x : Euclid3 ↦
      gaussianOrbital0 x + (((ν + 1 : ℝ) * Real.exp (-((ν + 1 : ℝ) ^ 2 * ‖x‖ ^ 2)) : ℝ) : ℂ) :=
  (rfl)

@[simp]
theorem spikeL2Approx_apply (ν : ℕ) (x : Euclid3) :
    spikeL2Approx ν x =
      gaussianOrbital0 x + (((ν + 1 : ℝ) * Real.exp (-((ν + 1 : ℝ) ^ 2 * ‖x‖ ^ 2)) : ℝ) : ℂ) :=
  (rfl)

private def spikeDiffSchwartz (ν : ℕ) : 𝓢(Euclid3, ℂ) :=
  radialGaussianSchwartz (ν + 1 : ℝ) ((ν + 1 : ℝ) ^ 2) (by positivity)

private lemma coe_spikeDiffSchwartz (ν : ℕ) :
    (spikeDiffSchwartz ν : Euclid3 → ℂ) = fun x ↦ spikeL2Approx ν x - gaussianOrbital0 x := by
  dsimp only [spikeDiffSchwartz]; rw [coe_radialGaussianSchwartz]
  ext x; rw [spikeL2Approx_apply, add_sub_cancel_left, neg_mul]

/-- Every `spikeL2Approx ν` is continuous and belongs to `L²(ℝ³) ∩ L^∞(ℝ³)`, converges to
`gaussianOrbital0` in `L²(ℝ³)` and gives uniform convergence `(spikeL2Approx ν ⋆ℂ w) →
(gaussianOrbital0 ⋆ℂ w)` for every `w ∈ L²(ℝ³)`, while `(eLpNorm (spikeL2Approx ν) ∞).toReal`
is unbounded. -/
theorem spikeL2Approx_counterexample :
    (∀ ν : ℕ, Continuous (spikeL2Approx ν) ∧
      MemLp (spikeL2Approx ν) 2 volume ∧ MemLp (spikeL2Approx ν) ∞ volume) ∧
      Tendsto (fun ν : ℕ ↦ (eLpNorm (spikeL2Approx ν - gaussianOrbital0) 2 volume).toReal)
        atTop (𝓝 0) ∧
      (∀ w : Euclid3 → ℂ, MemLp w 2 volume →
        TendstoUniformly (fun ν : ℕ ↦ spikeL2Approx ν ⋆ℂ w) (gaussianOrbital0 ⋆ℂ w) atTop) ∧
      ¬ ∃ M : ℝ, ∀ ν : ℕ, (eLpNorm (spikeL2Approx ν) ∞ volume).toReal ≤ M := by
  have hcont0 : Continuous gaussianOrbital0 :=
    coe_gaussianOrbital0Schwartz ▸ gaussianOrbital0Schwartz.continuous
  have hmem0_2 : MemLp gaussianOrbital0 2 volume := gaussianOrbital0_memLp 2
  have hmem0_top : MemLp gaussianOrbital0 ∞ volume := gaussianOrbital0_memLp ∞
  have hbasic : ∀ ν : ℕ, Continuous (spikeL2Approx ν) ∧
      MemLp (spikeL2Approx ν) 2 volume ∧ MemLp (spikeL2Approx ν) ∞ volume := fun ν ↦ by
    have heq : spikeL2Approx ν = fun x ↦
        gaussianOrbital0 x + (spikeL2Approx ν x - gaussianOrbital0 x) := by ext x; ring
    rw [heq]
    exact ⟨hcont0.add (coe_spikeDiffSchwartz ν ▸ (spikeDiffSchwartz ν).continuous),
      hmem0_2.add (coe_spikeDiffSchwartz ν ▸ (spikeDiffSchwartz ν).memLp 2 volume),
      hmem0_top.add (coe_spikeDiffSchwartz ν ▸ (spikeDiffSchwartz ν).memLp ∞ volume)⟩
  have hdiff_sq : ∀ ν : ℕ, ∫ x : Euclid3, ‖spikeL2Approx ν x - gaussianOrbital0 x‖ ^ 2 =
      (Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹ := fun ν ↦ by
    let k : ℝ := (ν : ℝ) + 1
    have hk_pos : 0 < k := by positivity
    have heq : (fun x : Euclid3 ↦ ‖spikeL2Approx ν x - gaussianOrbital0 x‖ ^ 2) = fun x ↦
        k ^ 2 * Real.exp (-(2 * k ^ 2) * ‖x‖ ^ 2) := by
      ext x
      rw [spikeL2Approx_apply, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le), mul_pow,
        sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    rw [heq, integral_const_mul, integral_euclid3_exp_neg_sq]
    have hsqrt : Real.sqrt (Real.pi / (2 * k ^ 2)) = Real.sqrt (Real.pi / 2) * k⁻¹ := by
      have hdiv : Real.pi / (2 * k ^ 2) = (Real.pi / 2) * (k⁻¹) ^ 2 := by
        field_simp [hk_pos.ne']
      rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hk_pos.le)]
    have hcube : (Real.sqrt (Real.pi / 2)) ^ 3 = (Real.pi / 2) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hsqrt, mul_pow, hcube]
    calc k ^ 2 * ((Real.pi / 2) ^ (3 / 2 : ℝ) * (k⁻¹) ^ 3)
        = (Real.pi / 2) ^ (3 / 2 : ℝ) * (k ^ 2 * (k⁻¹) ^ 3) := by ring
      _ = (Real.pi / 2) ^ (3 / 2 : ℝ) * k⁻¹ := by congr 1; field_simp [hk_pos.ne']
  have hsqrt_lim : Tendsto (fun ν : ℕ ↦ Real.sqrt ((Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun ν : ℕ ↦ (Real.pi / 2) ^ (3 / 2 : ℝ) * ((ν : ℝ) + 1)⁻¹) atTop
        (𝓝 ((Real.pi / 2) ^ (3 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    have h1' : Tendsto (fun ν : ℕ ↦ (Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using h1
    have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1'
    rwa [Real.sqrt_zero] at h2
  have hl2_lim : Tendsto
      (fun ν : ℕ ↦ (eLpNorm (spikeL2Approx ν - gaussianOrbital0) 2 volume).toReal)
      atTop (𝓝 0) := by
    have heq_norm : ∀ ν : ℕ, (eLpNorm (spikeL2Approx ν - gaussianOrbital0) 2 volume).toReal =
        Real.sqrt ((Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹) := fun ν ↦ by
      have hmem_d : MemLp (spikeL2Approx ν - gaussianOrbital0) 2 volume := by
        rw [Pi.sub_def, ← coe_spikeDiffSchwartz ν]; exact (spikeDiffSchwartz ν).memLp 2 volume
      have hint_d : Integrable (fun x : Euclid3 ↦ ‖spikeL2Approx ν x - gaussianOrbital0 x‖ ^ 2)
          volume := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply] using
          hmem_d.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmem_d.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
      simp only [ENNReal.toReal_ofNat]
      rw [← hdiff_sq ν, Real.sqrt_eq_rpow,
        ← ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
        ofReal_integral_eq_lintegral_ofReal hint_d (.of_forall fun _ ↦ sq_nonneg _)]
      congr 2; refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ofReal_norm]
    simpa [heq_norm] using hsqrt_lim
  have hunif : ∀ w : Euclid3 → ℂ, MemLp w 2 volume →
      TendstoUniformly (fun ν : ℕ ↦ spikeL2Approx ν ⋆ℂ w) (gaussianOrbital0 ⋆ℂ w) atTop := by
    intro w hw2
    let W : ℝ := Real.sqrt (∫ y : Euclid3, ‖w y‖ ^ 2)
    have hbound : ∀ (ν : ℕ) (x : Euclid3),
        dist ((gaussianOrbital0 ⋆ℂ w) x) ((spikeL2Approx ν ⋆ℂ w) x) ≤
          Real.sqrt ((Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹) * W := fun ν x ↦ by
      have hsub_eq : (gaussianOrbital0 ⋆ℂ w) x - (spikeL2Approx ν ⋆ℂ w) x =
          ∫ y : Euclid3, (gaussianOrbital0 y - spikeL2Approx ν y) * w (x - y) := by
        simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
        have hi0 : Integrable (fun y : Euclid3 ↦ gaussianOrbital0 y * w (x - y)) volume :=
          hmem0_2.integrable_mul (memLp_sub_left_two hw2 x)
        have hiν : Integrable (fun y : Euclid3 ↦ spikeL2Approx ν y * w (x - y)) volume :=
          (hbasic ν).2.1.integrable_mul (memLp_sub_left_two hw2 x)
        rw [← integral_sub hi0 hiν]; refine integral_congr_ae (.of_forall fun y ↦ ?_); ring
      rw [dist_eq_norm, hsub_eq]
      have hdiff_2 : MemLp (fun y : Euclid3 ↦ ‖spikeL2Approx ν y - gaussianOrbital0 y‖) 2 volume :=
        (coe_spikeDiffSchwartz ν ▸ (spikeDiffSchwartz ν).memLp 2 volume).norm
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        hdiff_2 (memLp_sub_left_two hw2 x).norm
      have hshift := integral_sub_left_eq_self (fun y : Euclid3 ↦ ‖w y‖ ^ 2) volume x
      have hcs' : (∫ y : Euclid3, ‖spikeL2Approx ν y - gaussianOrbital0 y‖ * ‖w (x - y)‖) ^ 2 ≤
          ((Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹) * ∫ y : Euclid3, ‖w y‖ ^ 2 := by
        simpa only [Real.norm_of_nonneg (norm_nonneg _), hshift, hdiff_sq ν] using hcs
      have hnorm_le : ‖∫ y : Euclid3, (gaussianOrbital0 y - spikeL2Approx ν y) * w (x - y)‖ ≤
          ∫ y : Euclid3, ‖spikeL2Approx ν y - gaussianOrbital0 y‖ * ‖w (x - y)‖ :=
        (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [norm_mul, norm_sub_rev])
      have hcs_sqrt : ∫ y : Euclid3, ‖spikeL2Approx ν y - gaussianOrbital0 y‖ * ‖w (x - y)‖ ≤
          Real.sqrt ((Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹) * W := by
        refine le_of_sq_le_sq ?_ (by positivity)
        calc (∫ y : Euclid3, ‖spikeL2Approx ν y - gaussianOrbital0 y‖ * ‖w (x - y)‖) ^ 2
            ≤ (Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹ * ∫ y : Euclid3, ‖w y‖ ^ 2 := hcs'
          _ = (Real.sqrt ((Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹) * W) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity),
                Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hnorm_le.trans hcs_sqrt
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    have hlim : Tendsto (fun ν : ℕ ↦
        Real.sqrt ((Real.pi / 2) ^ (3 / 2 : ℝ) * (ν + 1 : ℝ)⁻¹) * W) atTop (𝓝 0) := by
      simpa using hsqrt_lim.mul_const W
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with ν hν x
    exact (hbound ν x).trans_lt hν
  have hunbdd : ¬ ∃ M : ℝ, ∀ ν : ℕ, (eLpNorm (spikeL2Approx ν) ∞ volume).toReal ≤ M := by
    rintro ⟨M, hM⟩; obtain ⟨ν, hν⟩ := exists_nat_gt M
    have h0_gt : (ν + 1 : ℝ) < ‖spikeL2Approx ν 0‖ := by
      have hpos0 : 0 < (2 / Real.pi) ^ (3 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (div_pos two_pos Real.pi_pos) _
      simp only [spikeL2Approx_apply, gaussianOrbital0_apply, norm_zero, zero_pow two_ne_zero,
        neg_zero, mul_zero, Real.exp_zero, mul_one]
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have hpos_vol : 0 < volume {x : Euclid3 | (ν + 1 : ℝ) < ‖spikeL2Approx ν x‖} :=
      (isOpen_lt continuous_const (continuous_norm.comp (hbasic ν).1)).measure_pos volume ⟨0, h0_gt⟩
    have htop_ge : ENNReal.ofReal (ν + 1 : ℝ) ≤ eLpNorm (spikeL2Approx ν) ∞ volume := by
      by_contra hlt; push Not at hlt
      have hae : ∀ᵐ x : Euclid3, ‖spikeL2Approx ν x‖ ≤ (ν + 1 : ℝ) := by
        filter_upwards [ae_le_eLpNormEssSup (f := spikeL2Approx ν) (μ := volume)] with x hx
        rw [← eLpNorm_exponent_top (hbasic ν).1.aestronglyMeasurable] at hx
        have hx' := hx.trans_lt hlt; rw [← ofReal_norm] at hx'
        exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hx').le
      rw [ae_iff] at hae
      exact hpos_vol.ne' (measure_mono_null (fun x hx ↦ by simpa [not_le] using hx) hae)
    have h1 : (ν + 1 : ℝ) ≤ (eLpNorm (spikeL2Approx ν) ∞ volume).toReal := by
      simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ν + 1)] using
        ENNReal.toReal_mono (hbasic ν).2.2.eLpNorm_lt_top.ne htop_ge
    linarith [hM ν]
  exact ⟨hbasic, hl2_lim, hunif, hunbdd⟩

end Erratum5_UnboundedLInfty

end Papers.arxiv_2408_07708
