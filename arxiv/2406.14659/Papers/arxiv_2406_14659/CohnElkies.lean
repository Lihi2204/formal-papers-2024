module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.DensestLattice
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Integral
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Cohn–Elkies Linear Programming Bound for Sphere Packings

Formalization of Section 2.4 (Theorem 2.1) of Seewoo Lee, *Algebraic proof of modular
form inequalities for optimal sphere packings*, `arXiv:2406.14659`, establishing the Cohn–Elkies
linear programming upper bound for Euclidean sphere packings under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.14659».IsCohnElkiesFunction`,
  `Papers.«arxiv-2406.14659».isCohnElkiesFunction_def`,
  `Papers.«arxiv-2406.14659».isCohnElkiesFunction_iff`,
  `Papers.«arxiv-2406.14659».isCohnElkiesFunction_of_even`: admissible Schwartz test functions
  for the Cohn–Elkies linear programming bound and projection API.
- `Papers.«arxiv-2406.14659».exists_isCohnElkiesFunction`: explicit Gaussian-difference witness
  proving non-vacuity of `IsCohnElkiesFunction` in every positive dimension `d ≥ 1`.
- `Papers.«arxiv-2406.14659».cohnElkies_periodic_bound`: upper bound on the density of any
  periodic sphere packing `⋃ j, (x j +ᵥ L)` via Poisson summation.
- `Papers.«arxiv-2406.14659».cohnElkies_lattice_packingDensity_le`,
  `Papers.«arxiv-2406.14659».cohnElkies_lattice_bound`,
  `Papers.«arxiv-2406.14659».cohnElkies_lattice_bound_even`: upper bounds on lattice packing
  density `ZLattice.packingDensity` and canonical lattice packing density
  `ZLattice.canonicalPackingDensity`.
- `Papers.«arxiv-2406.14659».finite_inter_ball_of_isSpherePacking`,
  `Papers.«arxiv-2406.14659».thm_sphereLP`,
  `Papers.«arxiv-2406.14659».thm_sphereLP_even`: local finiteness of sphere packings in balls,
  the general Cohn–Elkies `limsup` density bound, and its even-dimensional specialization
  `d = 2 * m`.

## Source correspondence

Corresponds to Section 2.4 (Theorem 2.1) of `main.tex` (`arXiv:2406.14659v4`).
-/

public section

noncomputable section

open Complex EuclideanGeometry Filter MeasureTheory Metric Module Set Submodule
open scoped FourierTransform Pointwise Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2406_14659

/-! ### Admissible Cohn–Elkies Functions and Non-Vacuity -/

/-- An admissible Cohn–Elkies function in dimension `d` with sign-change radius `r > 0`:
a real-valued Schwartz function `f` on `ℝ^d` satisfying `f(0) = 𝓕 f(0) > 0`, `f(x) ≤ 0` for
`‖x‖ ≥ r`, and `𝓕 f(y) ∈ [0, ∞)` (real and nonnegative) for all `y ∈ ℝ^d`. -/
@[expose, nolint defsWithUnderscore]
def IsCohnElkiesFunction (d : ℕ) (r : ℝ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ) : Prop :=
  0 < r ∧ 0 < f 0 ∧
    𝓕 (f.postcompCLM Complex.ofRealCLM) 0 = (f 0 : ℂ) ∧
    (∀ x, r ≤ ‖x‖ → f x ≤ 0) ∧
    (∀ y, (𝓕 (f.postcompCLM Complex.ofRealCLM) y).im = 0 ∧
      0 ≤ (𝓕 (f.postcompCLM Complex.ofRealCLM) y).re)

/-- Definitional unfolding of `IsCohnElkiesFunction`. -/
theorem isCohnElkiesFunction_def (d : ℕ) (r : ℝ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ) :
    IsCohnElkiesFunction d r f =
      (0 < r ∧ 0 < f 0 ∧
        𝓕 (f.postcompCLM Complex.ofRealCLM) 0 = (f 0 : ℂ) ∧
        (∀ x, r ≤ ‖x‖ → f x ≤ 0) ∧
        (∀ y, (𝓕 (f.postcompCLM Complex.ofRealCLM) y).im = 0 ∧
          0 ≤ (𝓕 (f.postcompCLM Complex.ofRealCLM) y).re)) :=
  rfl

/-- Equivalence characterization of `IsCohnElkiesFunction`. -/
@[simp, grind =]
theorem isCohnElkiesFunction_iff {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} :
    IsCohnElkiesFunction d r f ↔
      0 < r ∧ 0 < f 0 ∧
        𝓕 (f.postcompCLM Complex.ofRealCLM) 0 = (f 0 : ℂ) ∧
        (∀ x, r ≤ ‖x‖ → f x ≤ 0) ∧
        (∀ y, (𝓕 (f.postcompCLM Complex.ofRealCLM) y).im = 0 ∧
          0 ≤ (𝓕 (f.postcompCLM Complex.ofRealCLM) y).re) :=
  Iff.rfl

/-- The sign-change radius `r` of an admissible Cohn–Elkies function is strictly positive. -/
theorem IsCohnElkiesFunction.radius_pos {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f) :
    0 < r := hf.1

/-- An admissible Cohn–Elkies function is strictly positive at the origin. -/
theorem IsCohnElkiesFunction.origin_pos {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f) :
    0 < f 0 := hf.2.1

/-- At the origin, the Fourier transform of an admissible Cohn–Elkies function equals `f 0`. -/
theorem IsCohnElkiesFunction.fourier_origin {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f) :
    𝓕 (f.postcompCLM Complex.ofRealCLM) 0 = (f 0 : ℂ) := hf.2.2.1

/-- An admissible Cohn–Elkies function is nonpositive outside the open ball of radius `r`. -/
theorem IsCohnElkiesFunction.nonpos_of_norm_ge {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : r ≤ ‖x‖) :
    f x ≤ 0 := hf.2.2.2.1 x hx

/-- The Fourier transform of an admissible Cohn–Elkies function is real-valued everywhere. -/
theorem IsCohnElkiesFunction.fourier_im_eq_zero {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    (y : EuclideanSpace ℝ (Fin d)) :
    (𝓕 (f.postcompCLM Complex.ofRealCLM) y).im = 0 := (hf.2.2.2.2 y).1

/-- The Fourier transform of an admissible Cohn–Elkies function has nonnegative real part. -/
theorem IsCohnElkiesFunction.fourier_re_nonneg {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (𝓕 (f.postcompCLM Complex.ofRealCLM) y).re := (hf.2.2.2.2 y).2

/-- An even real Schwartz function satisfying `0 < r`, `0 < f 0`, `𝓕 f 0 = f 0`, `f x ≤ 0` for
`‖x‖ ≥ r`, and `0 ≤ (𝓕 f y).re` everywhere has real-valued Fourier transform and hence satisfies
`IsCohnElkiesFunction d r f`. -/
theorem isCohnElkiesFunction_of_even {d : ℕ} {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hr : 0 < r) (hf0 : 0 < f 0)
    (hf_f0 : 𝓕 (f.postcompCLM Complex.ofRealCLM) 0 = (f 0 : ℂ))
    (hf_nonpos : ∀ x, r ≤ ‖x‖ → f x ≤ 0)
    (heven : ∀ x, f (-x) = f x)
    (hf_re : ∀ y, 0 ≤ (𝓕 (f.postcompCLM Complex.ofRealCLM) y).re) :
    IsCohnElkiesFunction d r f := by
  refine ⟨hr, hf0, hf_f0, hf_nonpos, fun y ↦ ⟨?_, hf_re y⟩⟩
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hconj : starRingEnd ℂ
      (∫ v : EuclideanSpace ℝ (Fin d),
        cexp (((-2 * π * ⟪v, y⟫ : ℝ) : ℂ) * I) • (f.postcompCLM Complex.ofRealCLM :
          EuclideanSpace ℝ (Fin d) → ℂ) v) =
      ∫ v : EuclideanSpace ℝ (Fin d),
        cexp (((-2 * π * ⟪v, y⟫ : ℝ) : ℂ) * I) • (f.postcompCLM Complex.ofRealCLM :
          EuclideanSpace ℝ (Fin d) → ℂ) v := by
    rw [← integral_conj]
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        starRingEnd ℂ (cexp (((-2 * π * ⟪x, y⟫ : ℝ) : ℂ) * I) •
          (f.postcompCLM Complex.ofRealCLM : EuclideanSpace ℝ (Fin d) → ℂ) x) =
          cexp (((-2 * π * ⟪-x, y⟫ : ℝ) : ℂ) * I) •
            (f.postcompCLM Complex.ofRealCLM : EuclideanSpace ℝ (Fin d) → ℂ) (-x) := by
      rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
      simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, heven x,
        Complex.conj_ofReal, inner_neg_left, mul_neg, map_mul, Complex.conj_I]
      push_cast
      ring_nf
    simp_rw [hpt]
    exact integral_neg_eq_self (fun v : EuclideanSpace ℝ (Fin d) ↦
      cexp (((-2 * π * ⟪v, y⟫ : ℝ) : ℂ) * I) • (f.postcompCLM Complex.ofRealCLM :
        EuclideanSpace ℝ (Fin d) → ℂ) v) volume
  exact Complex.conj_eq_iff_im.mp hconj

private def realGaussian {d : ℕ} {b : ℝ} (hb : 0 < b) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ :=
  (SchwartzMap.gaussian (show 0 < (b : ℂ).re from hb)).postcompCLM Complex.reCLM

private lemma realGaussian_apply {d : ℕ} {b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin d)) :
    realGaussian hb x = Real.exp (-b * ‖x‖ ^ 2) := by
  simp only [realGaussian, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    Complex.reCLM_apply]
  have h : -(b : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_re]

private lemma postcompCLM_realGaussian {d : ℕ} {b : ℝ} (hb : 0 < b) :
    (realGaussian hb : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ).postcompCLM
      Complex.ofRealCLM = SchwartzMap.gaussian (show 0 < (b : ℂ).re from hb) := by
  ext x
  simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, realGaussian_apply hb x,
    SchwartzMap.gaussian_apply]
  push_cast
  ring_nf

private lemma fourier_realGaussian_pi_div_sq {d : ℕ} (k : ℕ) (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((realGaussian (show 0 < Real.pi / ((k : ℝ) ^ 2) by positivity)).postcompCLM
      Complex.ofRealCLM) y =
      (((k : ℝ) ^ d * Real.exp (-((k : ℝ) ^ 2) * Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < Real.pi / ((k : ℝ) ^ 2) := by positivity
  rw [postcompCLM_realGaussian hb, SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian,
    fourier_gaussian_innerProductSpace (show 0 < ((Real.pi / ((k : ℝ) ^ 2) : ℝ) : ℂ).re from hb),
    finrank_euclideanSpace_fin]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hbase : (Real.pi : ℂ) / ((Real.pi / ((k : ℝ) ^ 2) : ℝ) : ℂ) =
      (((k : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hcpow : (((k : ℝ) ^ 2 : ℝ) : ℂ) ^ ((d : ℂ) / 2) = (((k : ℝ) ^ d : ℝ) : ℂ) := by
    have h1 : (((k : ℝ) ^ 2 : ℝ) : ℂ) ^ ((d : ℂ) / 2) =
        ((((k : ℝ) ^ 2) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    rw [h1]
    congr 1
    rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg k),
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hexp : -(Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 / ((Real.pi / ((k : ℝ) ^ 2) : ℝ) : ℂ) =
      ((-((k : ℝ) ^ 2) * Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hbase, hcpow, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- Non-vacuity of `IsCohnElkiesFunction`: in every positive dimension `d ≥ 1`, there exist a
radius `r > 0` and a real Schwartz function `f` satisfying `IsCohnElkiesFunction d r f`. -/
theorem exists_isCohnElkiesFunction (d : ℕ) (_hd : 0 < d) :
    ∃ r > 0, ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ, IsCohnElkiesFunction d r f := by
  have hb1 : 0 < Real.pi / ((2 : ℕ) : ℝ) ^ 2 := by positivity
  have hb2 : 0 < Real.pi / ((4 : ℕ) : ℝ) ^ 2 := by positivity
  let f₁ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ := realGaussian hb1
  let f₂ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ := realGaussian hb2
  let c : ℝ := (2 : ℝ) ^ d + 1
  let f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ := c • f₁ - f₂
  let r : ℝ := 4 * c
  have hc_pos : 0 < c := by positivity
  have hr_pos : 0 < r := by positivity
  have hf_apply (x : EuclideanSpace ℝ (Fin d)) :
      f x = c * Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2) -
        Real.exp (-(Real.pi / 16) * ‖x‖ ^ 2) := by
    simp only [f, f₁, f₂, sub_apply, smul_apply, smul_eq_mul,
      realGaussian_apply hb1, realGaussian_apply hb2]
    norm_num
  have hf0 : f 0 = (2 : ℝ) ^ d := by
    rw [hf_apply 0]
    simp [c]
  have hF_apply (y : EuclideanSpace ℝ (Fin d)) :
      𝓕 (f.postcompCLM Complex.ofRealCLM) y =
        ((c * (2 : ℝ) ^ d * Real.exp (-4 * Real.pi * ‖y‖ ^ 2) -
          (4 : ℝ) ^ d * Real.exp (-16 * Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
    have hcomp : f.postcompCLM Complex.ofRealCLM =
        (c : ℂ) • (f₁.postcompCLM Complex.ofRealCLM) + -(f₂.postcompCLM Complex.ofRealCLM) := by
      ext x
      simp [f, Complex.ofRealCLM_apply, sub_eq_add_neg, Complex.real_smul]
    rw [hcomp, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      FourierTransform.fourier_smul, add_apply, neg_apply, smul_apply,
      fourier_realGaussian_pi_div_sq 2 (by norm_num) y,
      fourier_realGaussian_pi_div_sq 4 (by norm_num) y]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    push_cast
    ring_nf
  refine ⟨r, hr_pos, f, hr_pos, hf0 ▸ (by positivity), ?_, ?_, ?_⟩
  · rw [hF_apply 0, hf0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    congr 1
    have h24 : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by
      rw [← mul_pow]
      norm_num
    dsimp only [c]
    linarith
  · intro x hx
    rw [hf_apply x, sub_nonpos]
    have hsplit : Real.exp (-(Real.pi / 16) * ‖x‖ ^ 2) =
        Real.exp ((3 * Real.pi / 16) * ‖x‖ ^ 2) *
          Real.exp (-(Real.pi / 4) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1c : 1 ≤ c := by dsimp only [c]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
    have hx_sq : 16 * c ≤ ‖x‖ ^ 2 := by
      have h1 : 4 * c ≤ ‖x‖ := hx
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have harg : c ≤ (3 * Real.pi / 16) * ‖x‖ ^ 2 := by nlinarith
    linarith [Real.add_one_le_exp ((3 * Real.pi / 16) * ‖x‖ ^ 2)]
  · intro y
    rw [hF_apply y, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hexp_le : Real.exp (-16 * Real.pi * ‖y‖ ^ 2) ≤
        Real.exp (-4 * Real.pi * ‖y‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hnonneg : 0 ≤ Real.pi * ‖y‖ ^ 2 := by positivity
      linarith
    have h24 : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by
      rw [← mul_pow]
      norm_num
    have hrew : c * (2 : ℝ) ^ d * Real.exp (-4 * Real.pi * ‖y‖ ^ 2) -
          (4 : ℝ) ^ d * Real.exp (-16 * Real.pi * ‖y‖ ^ 2) =
        (4 : ℝ) ^ d * (Real.exp (-4 * Real.pi * ‖y‖ ^ 2) -
          Real.exp (-16 * Real.pi * ‖y‖ ^ 2)) +
          (2 : ℝ) ^ d * Real.exp (-4 * Real.pi * ‖y‖ ^ 2) := by
      dsimp only [c]
      rw [add_mul, one_mul, mul_assoc, h24]
      ring
    rw [hrew]
    positivity

/-! ### Periodic and Lattice Cohn–Elkies Bounds -/

private lemma volume_real_ball_zero {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) =
      ρ ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (by positivity)]

private def dilateSchwartz {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)) f

private lemma dilateSchwartz_apply {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dilateSchwartz hc f x = f (c • x) := rfl

private lemma fourier_dilateSchwartz {d : ℕ} {c : ℝ} (hc : 0 < c)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((dilateSchwartz hc.ne' f).postcompCLM Complex.ofRealCLM :
      EuclideanSpace ℝ (Fin d) → ℂ) y =
      (((c ^ d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (f.postcompCLM Complex.ofRealCLM) (c⁻¹ • y) := by
  have hfun : ((dilateSchwartz hc.ne' f).postcompCLM Complex.ofRealCLM :
      EuclideanSpace ℝ (Fin d) → ℂ) =
      fun x ↦ (f.postcompCLM Complex.ofRealCLM : EuclideanSpace ℝ (Fin d) → ℂ) (c • x) := by
    ext x
    simp [dilateSchwartz_apply]
  rw [hfun, TauCeti.fourier_comp_smul, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hc d), Complex.real_smul, SchwartzMap.fourier_coe]

private lemma sum_cexp_inner_sub_eq_normSq {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin N, ∑ k : Fin N, cexp (2 * π * I * ⟪x j - x k, m⟫)) =
      (Complex.normSq (∑ j : Fin N, cexp (2 * π * I * ⟪x j, m⟫)) : ℂ) := by
  have hterm (j k : Fin N) :
      cexp (2 * π * I * ⟪x j - x k, m⟫) =
        cexp (2 * π * I * ⟪x j, m⟫) * star (cexp (2 * π * I * ⟪x k, m⟫)) := by
    rw [inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Complex.star_def]
  rw [← map_sum (starRingEnd ℂ), Complex.mul_conj]

/-- **Periodic Cohn–Elkies linear programming bound**: for any discrete full-rank lattice
`L ≤ ℝ^d` (`d ≥ 1`) and any finite family of pairwise distinct coset translates `x : Fin N → ℝ^d`
whose union `⋃ j, (x j +ᵥ L)` is a sphere packing of radius `ρ > 0`, if `f` is an admissible
Cohn–Elkies function with sign-change radius `r`, then
`N * vol(B(0, ρ)) / covolume(L) ≤ (r / 2)^d * (√π^d / Γ(d / 2 + 1))`. -/
theorem cohnElkies_periodic_bound {d : ℕ} (hd : 0 < d) {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hx : Pairwise fun j k ↦ x j - x k ∉ L) {ρ : ℝ}
    (hP : IsSpherePacking ρ (⋃ j, (x j +ᵥ (L : Set (EuclideanSpace ℝ (Fin d)))))) :
    (N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) / ZLattice.covolume L ≤
      (r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
  rcases hf with ⟨hr, hf0, hf_f0, hf_nonpos, hf_f_nonneg⟩
  have hρ : 0 < ρ := hP.pos
  have hrhs_nonneg : 0 ≤ (r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hrhs_nonneg
  let c : ℝ := r / (2 * ρ)
  have hc : 0 < c := by positivity
  let f₁ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ := dilateSchwartz hc.ne' f
  let g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := f₁.postcompCLM Complex.ofRealCLM
  have hf₁_zero : f₁ 0 = f 0 := by simp [f₁, dilateSchwartz_apply]
  have hf₁_nonpos : ∀ y, 2 * ρ ≤ ‖y‖ → f₁ y ≤ 0 := by
    intro y hy
    rw [dilateSchwartz_apply]
    refine hf_nonpos (c • y) ?_
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    calc r = c * (2 * ρ) := by dsimp only [c]; field_simp
      _ ≤ c * ‖y‖ := by gcongr
  have hL_sum (j k : Fin N) : Summable fun ℓ : L ↦ f₁ (x j - x k + (ℓ : _)) :=
    ZLattice.summable_poisson_left L f₁ (x j - x k)
  have hR_sum (j k : Fin N) :
      Summable fun m : ZLattice.dual L ↦
        𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
          cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫) :=
    ZLattice.summable_poisson_right L g (x j - x k)
  have hPoisson (j k : Fin N) :
      ((∑' ℓ : L, f₁ (x j - x k + (ℓ : _)) : ℝ) : ℂ) =
        (ZLattice.covolume L : ℂ)⁻¹ *
          ∑' m : ZLattice.dual L,
            𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
              cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫) := by
    have hmap : (∑' ℓ : L, g (x j - x k + (ℓ : _))) =
        ((∑' ℓ : L, f₁ (x j - x k + (ℓ : _)) : ℝ) : ℂ) := by
      simpa [g] using (Complex.ofRealCLM.map_tsum (hL_sum j k)).symm
    rw [← hmap]
    exact SchwartzMap.tsum_eq_tsum_dual_fourier g L (x j - x k)
  have hLHS_le :
      (∑ j : Fin N, ∑ k : Fin N, ∑' ℓ : L, f₁ (x j - x k + (ℓ : _))) ≤
        (N : ℝ) * f 0 := by
    have hjk (j k : Fin N) :
        (∑' ℓ : L, f₁ (x j - x k + (ℓ : _))) ≤ if j = k then f 0 else 0 := by
      let bound : L → ℝ := fun ℓ ↦ if j = k ∧ ℓ = 0 then f 0 else 0
      have hbound_sum : Summable bound := by
        refine summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ ↦ ?_
        have hℓ0 : ℓ ≠ 0 := by simpa using hℓ
        simp [bound, hℓ0]
      have hterm_le (ℓ : L) : f₁ (x j - x k + (ℓ : _)) ≤ bound ℓ := by
        by_cases hjk0 : j = k ∧ ℓ = 0
        · rcases hjk0 with ⟨rfl, rfl⟩
          simp [bound, hf₁_zero]
        · simp only [bound, hjk0, ↓reduceIte]
          refine hf₁_nonpos _ ?_
          have hne : x j + (ℓ : EuclideanSpace ℝ (Fin d)) ≠ x k := by
            intro heq
            have hmem : x j - x k ∈ L := by
              have hsub : x j - x k = ((-ℓ : L) : EuclideanSpace ℝ (Fin d)) := by
                rw [Submodule.coe_neg, ← heq]
                abel
              rw [hsub]
              exact (-ℓ).2
            by_cases hjk_eq : j = k
            · subst hjk_eq
              have hℓ0 : (ℓ : EuclideanSpace ℝ (Fin d)) = 0 := by
                simpa using heq
              exact hjk0 ⟨rfl, Subtype.ext hℓ0⟩
            · exact hx hjk_eq hmem
          have hm1 : x j + (ℓ : EuclideanSpace ℝ (Fin d)) ∈
              ⋃ i, (x i +ᵥ (L : Set (EuclideanSpace ℝ (Fin d)))) :=
            Set.mem_iUnion.mpr ⟨j, ⟨ℓ, ℓ.2, rfl⟩⟩
          have hm2 : x k ∈ ⋃ i, (x i +ᵥ (L : Set (EuclideanSpace ℝ (Fin d)))) :=
            Set.mem_iUnion.mpr ⟨k, ⟨0, L.zero_mem, add_zero _⟩⟩
          have hdist := hP.dist_le hm1 hm2 hne
          rw [dist_eq_norm] at hdist
          have hrew : x j + (ℓ : EuclideanSpace ℝ (Fin d)) - x k =
              x j - x k + (ℓ : EuclideanSpace ℝ (Fin d)) := by abel
          rwa [hrew] at hdist
      have htsum_bound : (∑' ℓ : L, bound ℓ) = if j = k then f 0 else 0 := by
        by_cases hjk_eq : j = k
        · subst hjk_eq
          simp [bound]
        · simp [bound, hjk_eq]
      exact (Summable.tsum_le_tsum hterm_le (hL_sum j k) hbound_sum).trans_eq htsum_bound
    calc (∑ j : Fin N, ∑ k : Fin N, ∑' ℓ : L, f₁ (x j - x k + (ℓ : _)))
        ≤ ∑ j : Fin N, ∑ k : Fin N, (if j = k then f 0 else 0) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hjk j k
      _ = (N : ℝ) * f 0 := by simp
  let u : ZLattice.dual L → ℂ := fun m ↦
    𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
      (Complex.normSq (∑ j : Fin N, cexp (2 * π * I * ⟪x j, (m : EuclideanSpace ℝ (Fin d))⟫)) : ℂ)
  have hu_eq (m : ZLattice.dual L) :
      u m = ∑ j : Fin N, ∑ k : Fin N,
        𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
          cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫) := by
    simp_rw [← Finset.mul_sum, sum_cexp_inner_sub_eq_normSq]
    rfl
  have hu_sum : Summable u := by
    have hsum_pair : Summable fun m : ZLattice.dual L ↦
        ∑ j : Fin N, ∑ k : Fin N,
          𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
            cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫) :=
      summable_sum fun j _ ↦ summable_sum fun k _ ↦ hR_sum j k
    exact hsum_pair.congr fun m ↦ (hu_eq m).symm
  have hRHS_eq :
      ((∑ j : Fin N, ∑ k : Fin N, ∑' ℓ : L, f₁ (x j - x k + (ℓ : _)) : ℝ) : ℂ) =
        (ZLattice.covolume L : ℂ)⁻¹ * ∑' m : ZLattice.dual L, u m := by
    simp_rw [Complex.ofReal_sum, hPoisson, ← Finset.mul_sum]
    congr 1
    have hswap1 :
        (∑ j : Fin N, ∑ k : Fin N, ∑' m : ZLattice.dual L,
          𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
            cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫)) =
        ∑ j : Fin N, ∑' m : ZLattice.dual L, ∑ k : Fin N,
          𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
            cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫) := by
      congr 1 with j
      exact (Summable.tsum_finsetSum fun k _ ↦ hR_sum j k).symm
    have hswap2 :
        (∑ j : Fin N, ∑' m : ZLattice.dual L, ∑ k : Fin N,
          𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
            cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫)) =
        ∑' m : ZLattice.dual L, ∑ j : Fin N, ∑ k : Fin N,
          𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m *
            cexp (2 * π * I * ⟪x j - x k, (m : EuclideanSpace ℝ (Fin d))⟫) :=
      (Summable.tsum_finsetSum fun j _ ↦ summable_sum fun k _ ↦ hR_sum j k).symm
    rw [hswap1, hswap2]
    exact tsum_congr fun m ↦ (hu_eq m).symm
  have hu_re_nonneg (m : ZLattice.dual L) : 0 ≤ (u m).re := by
    dsimp only [u]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hg_re : 0 ≤ (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) m).re := by
      rw [fourier_dilateSchwartz hc f m, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_nonneg (by positivity) (hf_f_nonneg _).2
    exact mul_nonneg hg_re (Complex.normSq_nonneg _)
  have hu_zero_re : (u 0).re = (c ^ d)⁻¹ * f 0 * (N : ℝ) ^ 2 := by
    have hg0 : 𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) 0 = (((c ^ d)⁻¹ * f 0 : ℝ) : ℂ) := by
      rw [fourier_dilateSchwartz hc f 0, smul_zero, hf_f0]
      push_cast
      rfl
    have hS0 : (∑ _j : Fin N, cexp (2 * π * I * ⟪x _j, (0 : EuclideanSpace ℝ (Fin d))⟫)) =
        (N : ℂ) := by
      simp
    have hnsq : Complex.normSq (N : ℂ) = (N : ℝ) ^ 2 := by
      rw [← Complex.ofReal_natCast, Complex.normSq_ofReal, sq]
    dsimp only [u]
    rw [Submodule.coe_zero, hg0, hS0, hnsq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hRHS_re_ge :
      (ZLattice.covolume L)⁻¹ * ((c ^ d)⁻¹ * f 0 * (N : ℝ) ^ 2) ≤
        (∑ j : Fin N, ∑ k : Fin N, ∑' ℓ : L, f₁ (x j - x k + (ℓ : _))) := by
    have hre_eq := congrArg Complex.re hRHS_eq
    rw [Complex.ofReal_re] at hre_eq
    have hcov_re : ((ZLattice.covolume L : ℂ)⁻¹ * ∑' m : ZLattice.dual L, u m).re =
        (ZLattice.covolume L)⁻¹ * ∑' m : ZLattice.dual L, (u m).re := by
      have hinv : (ZLattice.covolume L : ℂ)⁻¹ = (((ZLattice.covolume L)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.reCLM_apply, Complex.reCLM.map_tsum hu_sum]
      rfl
    rw [hre_eq, hcov_re]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (ZLattice.covolume_pos L volume).le)
    rw [← hu_zero_re]
    exact (Complex.reCLM.summable hu_sum).le_tsum 0 fun m _ ↦ hu_re_nonneg m
  have hcombined : (ZLattice.covolume L)⁻¹ * ((c ^ d)⁻¹ * f 0 * (N : ℝ) ^ 2) ≤ (N : ℝ) * f 0 :=
    hRHS_re_ge.trans hLHS_le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hcd_pos : 0 < c ^ d := pow_pos hc d
  have hdiv_le : (N : ℝ) / ZLattice.covolume L ≤ c ^ d := by
    rw [div_le_iff₀ hcov_pos]
    have hmul_le : (N : ℝ) * ((N : ℝ) * f 0) ≤
        (c ^ d * ZLattice.covolume L) * ((N : ℝ) * f 0) := by
      have h1 : (N : ℝ) * ((N : ℝ) * f 0) =
          (c ^ d * ZLattice.covolume L) *
            ((ZLattice.covolume L)⁻¹ * ((c ^ d)⁻¹ * f 0 * (N : ℝ) ^ 2)) := by
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hcombined (mul_pos hcd_pos hcov_pos).le
    exact le_of_mul_le_mul_right hmul_le (mul_pos hN_pos hf0)
  rw [volume_real_ball_zero hd hρ.le]
  calc (N : ℝ) * (ρ ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))) / ZLattice.covolume L
      = ((N : ℝ) / ZLattice.covolume L) *
          (ρ ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))) := by ring
    _ ≤ c ^ d * (ρ ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))) := by gcongr
    _ = (r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
        dsimp only [c]
        have hcr : (r / (2 * ρ)) ^ d * ρ ^ d = (r / 2) ^ d := by
          rw [← mul_pow]
          congr 1
          field_simp
        rw [← mul_assoc, hcr]

/-- **Lattice sphere-packing density bound**: for any discrete full-rank lattice `L ≤ ℝ^d`
(`d ≥ 1`) that forms a sphere packing of radius `ρ`, and any admissible Cohn–Elkies function `f`
with sign-change radius `r`,
`ZLattice.packingDensity ρ L ≤ (r / 2)^d * (√π^d / Γ(d / 2 + 1))`. -/
theorem cohnElkies_lattice_packingDensity_le {d : ℕ} (hd : 0 < d) {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    {ρ : ℝ} (hP : IsSpherePacking ρ (L : Set (EuclideanSpace ℝ (Fin d)))) :
    ZLattice.packingDensity ρ L ≤
      (r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
  have hP' : IsSpherePacking ρ
      (⋃ _j : Fin 1, ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ (L : Set (EuclideanSpace ℝ (Fin d))))) := by
    simpa [Set.iUnion_const] using hP
  have hper := cohnElkies_periodic_bound hd hf L (fun _ : Fin 1 ↦ 0)
    (fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk) hP'
  simpa [ZLattice.packingDensity_def] using hper

/-- **Canonical lattice Cohn–Elkies bound**: for any discrete full-rank lattice `L ≤ ℝ^d`
(`d ≥ 1`) and any admissible Cohn–Elkies function `f` with sign-change radius `r`,
`ZLattice.canonicalPackingDensity L ≤ (r / 2)^d * (√π^d / Γ(d / 2 + 1))`. -/
theorem cohnElkies_lattice_bound {d : ℕ} (hd : 0 < d) {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.canonicalPackingDensity L ≤
      (r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h⟩
  rw [ZLattice.canonicalPackingDensity_def]
  exact cohnElkies_lattice_packingDensity_le hd hf L (ZLattice.isSpherePacking_minNorm_div_two L)

private lemma even_dim_ball_factor (m : ℕ) :
    √Real.pi ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1) =
      Real.pi ^ m / (Nat.factorial m : ℝ) := by
  congr 1
  · rw [pow_mul, Real.sq_sqrt Real.pi_nonneg]
  · have hhalf : (((2 * m : ℕ) : ℝ) / 2 + 1) = (m : ℝ) + 1 := by
      push_cast
      ring
    rw [hhalf, Real.Gamma_nat_eq_factorial]

/-- **Canonical lattice Cohn–Elkies bound in even dimensions `d = 2 * m` (`m ≥ 1`)**:
for any discrete full-rank lattice `L ≤ ℝ^(2m)` and any admissible Cohn–Elkies function `f` with
sign-change radius `r`, `ZLattice.canonicalPackingDensity L ≤ (r / 2)^(2m) * (π^m / m!)`. -/
theorem cohnElkies_lattice_bound_even {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin (2 * m))) ℝ} (hf : IsCohnElkiesFunction (2 * m) r f)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * m)))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.canonicalPackingDensity L ≤
      (r / 2) ^ (2 * m) * (Real.pi ^ m / (Nat.factorial m : ℝ)) := by
  have hmain := cohnElkies_lattice_bound (by omega : 0 < 2 * m) hf L
  rwa [even_dim_ball_factor m] at hmain

/-! ### General Euclidean Sphere Packings and Even-Dimension Corollary -/

/-- Every radius-`ρ` sphere packing in `ℝ^d` intersects every bounded ball in a finite set. -/
theorem finite_inter_ball_of_isSpherePacking {d : ℕ} {ρ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSpherePacking ρ S) (R : ℝ) :
    (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).Finite := by
  by_contra hinf
  let u := Set.Infinite.natEmbedding _ hinf
  have hmem : ∀ n, (u n : EuclideanSpace ℝ (Fin d)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun n ↦
    Metric.ball_subset_closedBall (u n).2.2
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq ρ hS.pos
  have hdist_lt : dist ((u (φ N) : EuclideanSpace ℝ (Fin d)))
      ((u (φ (N + 1)) : EuclideanSpace ℝ (Fin d))) < ρ :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : (u (φ N) : EuclideanSpace ℝ (Fin d)) ≠
      (u (φ (N + 1)) : EuclideanSpace ℝ (Fin d)) := by
    intro heq
    have hinj := u.injective (Subtype.ext heq)
    have hlt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
    omega
  have hdist_ge : 2 * ρ ≤ dist ((u (φ N) : EuclideanSpace ℝ (Fin d)))
      ((u (φ (N + 1)) : EuclideanSpace ℝ (Fin d))) :=
    hS.dist_le (u (φ N)).2.1 (u (φ (N + 1))).2.1 hne
  linarith [hS.pos]

private def openCube {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i - v i| < M}

private lemma mem_openCube_iff {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)} {M : ℝ} :
    x ∈ openCube v M ↔ ∀ i, |x i - v i| < M := Iff.rfl

private lemma mem_openCube_comm {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    x ∈ openCube v M ↔ v ∈ openCube x M := by
  simp only [mem_openCube_iff, abs_sub_comm]

private lemma measurableSet_openCube {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    MeasurableSet (openCube v M) := by
  have hEq : openCube v M =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i - v i| < M} := by
    ext x
    simp [openCube]
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_lt
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).abs.measurable
    measurable_const

private lemma volume_real_openCube {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : 0 < M) :
    volume.real (openCube v M) = (2 * M) ^ d := by
  have hpre : MeasurableEquiv.toLp 2 (Fin d → ℝ) ⁻¹' openCube v M =
      Set.univ.pi (fun i : Fin d ↦ Set.Ioo (v i - M) (v i + M)) := by
    ext w
    simp only [openCube, Set.mem_preimage, MeasurableEquiv.coe_toLp, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, Set.mem_Ioo, true_implies]
    refine forall_congr' fun i ↦ ?_
    rw [abs_sub_lt_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hvol : volume (openCube v M) = ENNReal.ofReal ((2 * M) ^ d) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_openCube v M).nullMeasurableSet]
    change volume (MeasurableEquiv.toLp 2 (Fin d → ℝ) ⁻¹' openCube v M) = _
    rw [hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp_rw [Real.volume_Ioo]
    simp [show ∀ i : Fin d, v i + M - (v i - M) = 2 * M by intro; ring,
      ENNReal.ofReal_mul zero_le_two, mul_pow, ENNReal.ofReal_pow hM.le]
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]

private lemma openCube_subset_ball {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM : 0 < M) :
    openCube v M ⊆ Metric.ball v (√(d : ℝ) * M) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq_lt (i : Fin d) : ‖x i - v i‖ ^ 2 < M ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    obtain ⟨h1, h2⟩ := abs_lt.mp (hx i)
    exact sq_lt_sq' (by linarith) h2
  have hlt : (∑ i : Fin d, ‖x i - v i‖ ^ 2) < (d : ℝ) * M ^ 2 := by
    calc (∑ i : Fin d, ‖x i - v i‖ ^ 2)
        < ∑ _i : Fin d, M ^ 2 :=
          Finset.sum_lt_sum (fun i _ ↦ (hsq_lt i).le)
            ⟨⟨0, hd⟩, Finset.mem_univ _, hsq_lt ⟨0, hd⟩⟩
      _ = (d : ℝ) * M ^ 2 := by simp
  have hrhs : √(d : ℝ) * M = √((d : ℝ) * M ^ 2) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM.le]
  rw [hrhs]
  exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlt

private lemma periodic_cube_ncard_bound {d : ℕ} (hd : 0 < d) {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    {ρ : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSpherePacking ρ S)
    (v : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : 0 < M) :
    (S ∩ openCube v M).Finite ∧
      ((S ∩ openCube v M).ncard : ℝ) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) ≤
        ((r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))) * (2 * M + 2 * ρ) ^ d := by
  have hsub_ball : S ∩ openCube v M ⊆
      S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (‖v‖ + √(d : ℝ) * M) := by
    intro x ⟨hxS, hxQ⟩
    refine ⟨hxS, Metric.mem_ball.mpr ?_⟩
    have hxv : dist x v < √(d : ℝ) * M := Metric.mem_ball.mp (openCube_subset_ball hd v hM hxQ)
    calc dist x 0 ≤ dist x v + dist v 0 := dist_triangle x v 0
      _ < √(d : ℝ) * M + ‖v‖ := by rw [dist_zero_right]; linarith
      _ = ‖v‖ + √(d : ℝ) * M := add_comm _ _
  have hfin : (S ∩ openCube v M).Finite :=
    (finite_inter_ball_of_isSpherePacking hS _).subset hsub_ball
  refine ⟨hfin, ?_⟩
  let N : ℕ := (S ∩ openCube v M).ncard
  have hcard : Fintype.card hfin.toFinset = N := by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset, hfin.coe_toFinset]
  let e : Fin N ≃ hfin.toFinset := (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ (e j : EuclideanSpace ℝ (Fin d))
  have hx_mem (j : Fin N) : x j ∈ S ∩ openCube v M := hfin.mem_toFinset.mp (e j).2
  have hx_inj : Function.Injective x := fun j k h ↦ e.injective (Subtype.ext h)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range b)
  have hUni := ZLattice.isUnimodular_span_orthonormalBasis b
  have hL₀_disc : DiscreteTopology L₀ := hUni.isIntegral.discreteTopology
  have hL₀_lat : IsZLattice ℝ L₀ := ⟨hUni.span_eq_top⟩
  let s : ℝ := 2 * M + 2 * ρ
  have hs_pos : 0 < s := by linarith [hS.pos]
  have hs_ne : NeZero s := ⟨hs_pos.ne'⟩
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := s • L₀
  have hL_disc : DiscreteTopology L := inferInstance
  have hL_lat : IsZLattice ℝ L := inferInstance
  have hcoord_diff (j k : Fin N) (i : Fin d) : |x j i - x k i| < 2 * M := by
    have hj := (hx_mem j).2 i
    have hk := (hx_mem k).2 i
    calc |x j i - x k i| = |(x j i - v i) - (x k i - v i)| := by ring_nf
      _ ≤ |x j i - v i| + |x k i - v i| := abs_sub _ _
      _ < M + M := add_lt_add hj hk
      _ = 2 * M := by ring
  have hL₀_coord (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ L₀) (i : Fin d) :
      ∃ m : ℤ, z i = (m : ℝ) := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    refine ⟨c i, ?_⟩
    simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hx_coset : Pairwise fun j k ↦ x j - x k ∉ L := by
    intro j k hjk hmem
    change x j - x k ∈ ((s • L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) at hmem
    rw [Submodule.coe_pointwise_smul, Set.mem_smul_set] at hmem
    rcases hmem with ⟨z, hzL₀, hzx⟩
    have hzeq : z = 0 := by
      ext i
      obtain ⟨m, hm⟩ := hL₀_coord z hzL₀ i
      have hcoord : s * (m : ℝ) = x j i - x k i := by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) hzx
        simpa [hm] using this
      have habs : |(m : ℝ)| < 1 := by
        have hlt : s * |(m : ℝ)| < s * 1 := by
          rw [mul_one, ← abs_of_pos hs_pos, ← abs_mul, hcoord, abs_of_pos hs_pos]
          linarith [hcoord_diff j k i, hS.pos]
        exact lt_of_mul_lt_mul_left hlt hs_pos.le
      have hm0 : m = 0 := by
        obtain ⟨h1, h2⟩ := abs_lt.mp habs
        have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
        have h2' : m < (1 : ℤ) := by exact_mod_cast h2
        omega
      simp [hm, hm0]
    have hdiff0 : x j - x k = 0 := by rw [← hzx, hzeq, smul_zero]
    exact hjk (hx_inj (sub_eq_zero.mp hdiff0))
  have hP' : IsSpherePacking ρ (⋃ j, (x j +ᵥ (L : Set (EuclideanSpace ℝ (Fin d))))) := by
    refine ⟨hS.pos, fun p hp q hq hpq ↦ ?_⟩
    rcases Set.mem_iUnion.mp hp with ⟨j, ℓ₁, hℓ₁, rfl⟩
    rcases Set.mem_iUnion.mp hq with ⟨k, ℓ₂, hℓ₂, rfl⟩
    have hℓ_mem : ℓ₁ - ℓ₂ ∈ L := L.sub_mem hℓ₁ hℓ₂
    by_cases hℓ0 : ℓ₁ - ℓ₂ = 0
    · have hℓeq : ℓ₁ = ℓ₂ := sub_eq_zero.mp hℓ0
      subst hℓeq
      have hxne : x j ≠ x k := fun h ↦ hpq (by simp [h])
      simpa [dist_add_right] using hS.dist_le (hx_mem j).1 (hx_mem k).1 hxne
    · change ℓ₁ - ℓ₂ ∈ ((s • L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) at hℓ_mem
      rw [Submodule.coe_pointwise_smul, Set.mem_smul_set] at hℓ_mem
      rcases hℓ_mem with ⟨z, hzL₀, hzx⟩
      have hz0 : z ≠ 0 := fun h ↦ hℓ0 (by rw [← hzx, h, smul_zero])
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, z i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hz0 (PiLp.ext h)
      obtain ⟨m, hm⟩ := hL₀_coord z hzL₀ i₀
      have hm0 : m ≠ 0 := fun h ↦ hi₀ (by simp [hm, h])
      have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
        rcases lt_trichotomy m 0 with hm_lt | rfl | hm_gt
        · rw [abs_of_neg (Int.cast_lt_zero.mpr hm_lt)]
          exact_mod_cast (by omega : (1 : ℤ) ≤ -m)
        · exact absurd rfl hm0
        · rw [abs_of_pos (Int.cast_pos.mpr hm_gt)]
          exact_mod_cast (by omega : (1 : ℤ) ≤ m)
      have hcoord_ℓ : (ℓ₁ - ℓ₂) i₀ = s * (m : ℝ) := by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i₀) hzx
        simpa [hm] using this.symm
      have hdiff_coord : (x j + ℓ₁ - (x k + ℓ₂)) i₀ =
          (ℓ₁ - ℓ₂) i₀ + (x j i₀ - x k i₀) := by
        simp only [PiLp.sub_apply, PiLp.add_apply]
        ring
      have h2ρ_le : 2 * ρ ≤ |(x j + ℓ₁ - (x k + ℓ₂)) i₀| := by
        rw [hdiff_coord, hcoord_ℓ]
        have htri := abs_sub_abs_le_abs_sub (s * (m : ℝ)) (-(x j i₀ - x k i₀))
        rw [sub_neg_eq_add, abs_neg] at htri
        have hsm : s ≤ |s * (m : ℝ)| := by
          rw [abs_mul, abs_of_pos hs_pos]
          exact le_mul_of_one_le_right hs_pos.le hm_abs
        linarith [hcoord_diff j k i₀]
      change 2 * ρ ≤ dist (x j + ℓ₁) (x k + ℓ₂)
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using
        h2ρ_le.trans (PiLp.norm_apply_le (x j + ℓ₁ - (x k + ℓ₂)) i₀)
  have hbound := cohnElkies_periodic_bound hd hf L x hx_coset hP'
  have hcov : ZLattice.covolume L = s ^ d := by
    rw [ZLattice.covolume_smul L₀ volume, finrank_euclideanSpace_fin, abs_of_pos hs_pos,
      hUni.covolume_eq_one, mul_one]
  rw [hcov, div_le_iff₀ (pow_pos hs_pos d)] at hbound
  exact hbound

/-- Cohn–Elkies linear programming bound for general sphere packings: for any radius-`ρ` sphere
packing `S ⊆ ℝ^d` (`d ≥ 1`) and any admissible Cohn–Elkies function `f` with sign-change radius
`r > 0`, `S ∩ B(0, R)` is finite for all `R > 0` and the upper packing density satisfies
`limsup_{R → ∞} |S ∩ B(0, R)| * vol(B(0, ρ)) / vol(B(0, R)) ≤ (r / 2)^d * (√π^d / Γ(d / 2 + 1))`. -/
theorem thm_sphereLP {d : ℕ} (hd : 0 < d) {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ} (hf : IsCohnElkiesFunction d r f)
    {ρ : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSpherePacking ρ S) :
    (∀ R > 0, (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).Finite) ∧
      Filter.limsup
        (fun R : ℝ ↦ ((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) /
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
        Filter.atTop ≤
        (r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
  refine ⟨fun R _ ↦ finite_inter_ball_of_isSpherePacking hS R, ?_⟩
  let C : ℝ := (r / 2) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))
  let ω : ℝ := √Real.pi ^ d / Real.Gamma (d / 2 + 1)
  have hω_pos : 0 < ω := by positivity
  have hC_nonneg : 0 ≤ C := by have := hf.1; positivity
  let u : ℝ → ℝ := fun R ↦
    ((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) /
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
  have hu_nonneg : ∀ R : ℝ, 0 ≤ u R := fun R ↦ by positivity
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_le Filter.atTop hu_nonneg
  have hR_bound (R : ℝ) (hR : 0 < R) :
      u R ≤ C * (1 + ρ / Real.sqrt R) ^ d * (1 + Real.sqrt d / Real.sqrt R) ^ d := by
    let M : ℝ := Real.sqrt R
    have hM_pos : 0 < M := Real.sqrt_pos.mpr hR
    have hT_fin : (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).Finite :=
      finite_inter_ball_of_isSpherePacking hS R
    let F : Finset (EuclideanSpace ℝ (Fin d)) := hT_fin.toFinset
    let B : Set (EuclideanSpace ℝ (Fin d)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + Real.sqrt d * M)
    let vρ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)
    have hvρ_nonneg : 0 ≤ vρ := MeasureTheory.measureReal_nonneg
    have hB_meas : MeasurableSet B := measurableSet_ball
    have hB_fin : volume B < ⊤ := measure_ball_lt_top
    have hint (x : EuclideanSpace ℝ (Fin d)) :
        IntegrableOn (fun v ↦ (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) B volume := by
      refine IntegrableOn.of_bound hB_fin ?_ 1 ?_
      · exact (measurable_const.indicator (measurableSet_openCube x M)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun v ↦ ?_
        by_cases hv : v ∈ openCube x M <;> simp [hv]
    have hsum_int :
        (∫ v in B, ∑ x ∈ F, (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) =
          ((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) * (2 * M) ^ d := by
      rw [integral_finsetSum F fun x _ ↦ hint x]
      have hterm (x : EuclideanSpace ℝ (Fin d)) (hxF : x ∈ F) :
          (∫ v in B, (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) = (2 * M) ^ d := by
        rw [MeasureTheory.setIntegral_indicator (measurableSet_openCube x M)]
        have hsub : openCube x M ⊆ B := by
          intro v hv
          rw [Metric.mem_ball, dist_zero_right]
          have hvx : dist v x < Real.sqrt d * M :=
            Metric.mem_ball.mp (openCube_subset_ball hd x hM_pos hv)
          have hxR : ‖x‖ < R := by
            simpa [F, hT_fin.mem_toFinset] using (hT_fin.mem_toFinset.mp hxF).2
          calc ‖v‖ = dist v 0 := (dist_zero_right v).symm
            _ ≤ dist v x + dist x 0 := dist_triangle v x 0
            _ < Real.sqrt d * M + R := by rw [dist_zero_right]; linarith
            _ = R + Real.sqrt d * M := add_comm _ _
        rw [Set.inter_eq_right.mpr hsub, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
          volume_real_openCube x hM_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset,
        hT_fin.coe_toFinset]
    have hpt_le (v : EuclideanSpace ℝ (Fin d)) :
        (∑ x ∈ F, (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) * vρ ≤
          C * (2 * M + 2 * ρ) ^ d := by
      obtain ⟨hSQ_fin, hSQ_bound⟩ := periodic_cube_ncard_bound hd hf hS v hM_pos
      have hcard_le :
          (∑ x ∈ F, (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) ≤
            ((S ∩ openCube v M).ncard : ℝ) := by
        classical
        let Fv : Finset (EuclideanSpace ℝ (Fin d)) := F.filter (fun x ↦ x ∈ openCube v M)
        have hsum_card :
            (∑ x ∈ F, (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) = (Fv.card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mem_openCube_comm v x M]
          by_cases hx : v ∈ openCube x M <;> simp [hx]
        rw [hsum_card, ← Set.ncard_coe_finset Fv]
        refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun x hx ↦ ?_) hSQ_fin)
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        exact ⟨(hT_fin.mem_toFinset.mp hx'.1).1, hx'.2⟩
      calc (∑ x ∈ F, (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) * vρ
          ≤ ((S ∩ openCube v M).ncard : ℝ) * vρ :=
            mul_le_mul_of_nonneg_right hcard_le hvρ_nonneg
        _ ≤ C * (2 * M + 2 * ρ) ^ d := hSQ_bound
    have hint_le :
        ((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) *
            (2 * M) ^ d * vρ ≤
          C * (2 * M + 2 * ρ) ^ d * volume.real B := by
      have hint_sum : IntegrableOn
          (fun v ↦ (∑ x ∈ F, (openCube x M).indicator (fun _ ↦ (1 : ℝ)) v) * vρ) B volume :=
        (integrable_finsetSum F fun x _ ↦ hint x).mul_const vρ
      have hmono := MeasureTheory.setIntegral_mono_on hint_sum
        (integrableOn_const hB_fin.ne) hB_meas fun v _ ↦ hpt_le v
      rw [MeasureTheory.integral_mul_const, hsum_int, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm (volume.real B) _] at hmono
      exact hmono
    have hB_vol : volume.real B = (R + Real.sqrt d * M) ^ d * ω :=
      volume_real_ball_zero hd (by positivity)
    have hR_vol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) = R ^ d * ω :=
      volume_real_ball_zero hd hR.le
    rw [hB_vol] at hint_le
    dsimp only [u, vρ]
    rw [hR_vol]
    have hdenom_pos : 0 < (2 * M) ^ d * (R ^ d * ω) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hmul_le :
        (((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)) * (2 * M) ^ d ≤
          (C * (1 + ρ / M) ^ d * (1 + Real.sqrt d / M) ^ d * (R ^ d * ω)) * (2 * M) ^ d := by
      calc (((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)) * (2 * M) ^ d
          = ((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ) *
              (2 * M) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) := by
            ring
        _ ≤ C * (2 * M + 2 * ρ) ^ d * ((R + Real.sqrt d * M) ^ d * ω) := hint_le
        _ = (C * (1 + ρ / M) ^ d * (1 + Real.sqrt d / M) ^ d * (R ^ d * ω)) * (2 * M) ^ d := by
            have h1 : (2 * M + 2 * ρ) ^ d = (1 + ρ / M) ^ d * (2 * M) ^ d := by
              rw [← mul_pow]
              congr 1
              field_simp
            have h2 : (R + Real.sqrt d * M) ^ d = (1 + Real.sqrt d / M) ^ d * R ^ d := by
              rw [← mul_pow]
              congr 1
              have hM_sq : M * M = R := Real.mul_self_sqrt hR.le
              have hMM : M * (Real.sqrt d * M) = Real.sqrt d * R := by
                rw [mul_comm M, mul_assoc, hM_sq]
              field_simp
              linarith
            rw [h1, h2]
            ring
    exact le_of_mul_le_mul_right hmul_le (pow_pos (by positivity) d)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend : Filter.Tendsto
      (fun R : ℝ ↦ C * (1 + ρ / Real.sqrt R) ^ d * (1 + Real.sqrt d / Real.sqrt R) ^ d)
      Filter.atTop (𝓝 (C * (1 + 0) ^ d * (1 + 0) ^ d)) := by
    refine ((tendsto_const_nhds.mul
      ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        Real.tendsto_sqrt_atTop)).pow d)).mul
      ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        Real.tendsto_sqrt_atTop)).pow d))
  have hlim : Filter.Tendsto
      (fun R : ℝ ↦ C * (1 + ρ / Real.sqrt R) ^ d * (1 + Real.sqrt d / Real.sqrt R) ^ d)
      Filter.atTop (𝓝 C) := by
    simpa using htend
  have hev_lt : ∀ᶠ R : ℝ in Filter.atTop,
      C * (1 + ρ / Real.sqrt R) ^ d * (1 + Real.sqrt d / Real.sqrt R) ^ d < C + ε :=
    (tendsto_order.1 hlim).2 (C + ε) (by linarith)
  have hev_le : ∀ᶠ R : ℝ in Filter.atTop, u R ≤ C + ε := by
    filter_upwards [Filter.eventually_gt_atTop 0, hev_lt] with R hR hlt
    exact (hR_bound R hR).trans hlt.le
  exact Filter.limsup_le_of_le hcobdd hev_le

/-- **Cohn–Elkies linear programming bound in even dimensions `d = 2 * m` (`m ≥ 1`)**:
for any radius-`ρ` sphere packing `S ⊆ ℝ^(2m)` and any admissible Cohn–Elkies function `f` with
sign-change radius `r`, `S ∩ B(0, R)` is finite for all `R > 0` and
`limsup_{R → ∞} |S ∩ B(0, R)| * vol(B(0, ρ)) / vol(B(0, R)) ≤ (r / 2)^(2m) * (π^m / m!)`. -/
theorem thm_sphereLP_even {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    {f : SchwartzMap (EuclideanSpace ℝ (Fin (2 * m))) ℝ} (hf : IsCohnElkiesFunction (2 * m) r f)
    {ρ : ℝ} {S : Set (EuclideanSpace ℝ (Fin (2 * m)))} (hS : IsSpherePacking ρ S) :
    (∀ R > 0, (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * m))) R).Finite) ∧
      Filter.limsup
        (fun R : ℝ ↦ ((S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * m))) R).ncard : ℝ) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * m))) ρ) /
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * m))) R))
        Filter.atTop ≤
        (r / 2) ^ (2 * m) * (Real.pi ^ m / (Nat.factorial m : ℝ)) := by
  have hmain := thm_sphereLP (by omega : 0 < 2 * m) hf hS
  rwa [even_dim_ball_factor m] at hmain

end Papers.arxiv_2406_14659

end
